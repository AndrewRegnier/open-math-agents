import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1803,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2450 0x504a001d902000e932af1098613bfd5c4a0f708eeb2c1f7d906bff1ec8afd02fa90eba7f301e2f0c0b1c576ebd8cadb3682b3f3b520b4d2abd30ae6f0e3f10a93cee79f09c9e7b4a503b19aa2b50398cd91b701b9d4b3a97692e6bd58000901b201f0b39b03000e01b20183b561deeb2ac79308000701b201cdcb02001101b2019301001a01b201d801000608d1019f2afd098613d09a9e869308f5f4d3bcfd06c5b3b4d7b102fcd1c6beff01e4b0f78c9977d0beb18736b09cadc920d09181df0af085d5f50a9c9d89db09d1f789f903b489d8c9039ba7d8d301baf1ef8d76f780f154000a139101db01000e0df80190fdc961deeb2aeb9f1ecf9712afc10bd7b712000914ab010801b5019f01001a01b501c701000505f001bd02000ea72b85098613db9daf9efb08faf689eb9506c989e58aa902fea7adf98701e5b19bc8d17893d7cacf36cee1ff8120e2bae5e70af693cccd0aa1fbf68309d7ac98b103b5fed281039d8eddbb01bbdaeca577b9e7e93b828dad5c000502e50188a18f03000d01b90191cf8161deeb2b83a71ecf9712b8a30cb0a10692e102e4a501d6c91b000601b601210ea703001a01b601bc01020300060cc30110a902000eb72b95098613f1a3d1d0cb0984f8f6c7c506d0b6c5f0990381d2fced9701e7b1e4c1c1799a89fddf378beda1f121878eadf70b82afb9fd0aadb9ced309e296b5a103b9e8c4f103a0dce78b01bdace6d571d3bf833bc48edd5d00050382019e9ba503000d01ac0192f1f156d1e72bb3b712ccf30cb0a10699d102e4a501d8b918000801af01b701001a01af01a801020000109702000ec52ba30986098ddbb5d8af06d6eddac9ab0384c991f2e501e992a4aba37a8fd68abd37c1a790b321a797bd850b8d87e9d70ab7bfcc9909ebd3aec303bd9599b303a3f18fc101bee4c1df72c1e1a93bfdeff75c0005109101ac85fd03000e01d60180b361deeb2bddc51ecf9712def90cb0a1069fd314000501d6018b01000801d601c501001a01d601960102000009050c3713030101100816020e0b0e00000006040f17190b0d1b1411081701010e26000a0fee010ecb2ba909860991bcbebb8106d9cebeefc50385e9bfbeab01e9f2bfd8cd7ac288fdd337d89badbd21b4f6e88b0b91d2a2d90abbe6ddb709efdb99ad03beccf4bd03a59eb38f01bfb39fd172f182a73c96d0b953000501af01b4dbe103000e01af01bdbd61deeb2befcb1ecf9712e6d70cb0a106a29d02e4a501dae51a000801af01cb01001a01af018f0100050487018b02000ecf2bad09860993fd99d28d06dbb9d789810386d4b39baf01eab2d1f6e97ae3d5cab737e7be969921be8bda8f0b94d99e850abed693cb09f2b5e0c903bfc7b19903a691f5c301bfe7de9d7390c2fb3ca790e556000501ac01b99bed03000e01ac01e69961deeb2bfbcf1ecf9712ebeb0e000b01ac01a101000801ac01cf01001a01ac018a010006048701d12baf098609959dc79dd306dcafa395df038789ed89f101ead2db85f77af4bbf0e937ef8fcac721c2d693910b969cdbdb0ac08deed509f3e3849703c084cfc703a6cbd6dd01c081fdc373a0a3a53cafb0fb52000501ac01bbbbf303000d01ac0194fac761deeb2c81d11ecf9712eeb50f000b01ac01bf01000801ac01d101001a01ac0187010006048701d52bb309860997dea2b4df06de9abbaf9b0387f4e0e6f501eb92eda4937b9688bdcd37feb2b3a321cbeb85950b99a3d7870ac2fda4e909f6bdcbb303c0ff8ca303a7bf999101c0b6bc8f73bfe3f93cbff1a752000501af01bffbff03000e01af01a3a361deeb2c8dd51ecf9712f3c90e000a01af01dbfb02000801af01d501001a01af018301010000108102000ed72bb509860998fed080a506df9087bbf90388aa9ad5b701ebb2f6b3a17ba6eee3ff388683e7d121d0b5be970b9ae794dd0ac4b4fff309f7eaef8103c1bcaad103a7f8faab01c0d0dbb573cfc4a33cc891bd5c000501ac01c29c8503000d01ac0195b7d161deeb2c93d71ecf9712f6930f000a01ac01dc9902000801ac01d701001901ac01108002000603ff01e12bbf0986099fa0b3fa8306e3dc83fbcf038ab5bbfe8101ecd3a3fee77bfaeea3f938ac9aedb721e7a9dba10ba2b8c98b0acbcbc7a509fecda18703c3eec2b703aa99e0ad01c1d3f7f3749ea5f54e000901a601cdbca303000d01a601969db761deeb2cb1e11ecf971383850f000a01a601ddaf02000601a601200ee103001a01a601f501000507d9010eed2bcb098606e99dccc883038cf697958d01ee93dad9bb7cdfd48aa538da83a7cb2282e8b1ad0babcdbb8f0ad499e9e10a86dcf6db03c6ddf8cb03acf4a7c901c2f1b3d774fce7f149000901ad01dafcc703000e01ad0197cb61deeb2cd5ed1ecf971392c10e000a01ad01dee302000801ad01ed01001a01ad01e701010000010700810fe102000ef32bd1098606ebfeb0ee9d038e96c4e0d301eef3f686e57d9286fdbb38f0f7c4d52290c7dcb30bb097f4910ad8c0faff0a8ae4e1c503c895d3d503aea1cb9701c3c091c975ac88ef56000901a601e1dcd903000d01a60197d4d561deeb2ce7f31ecf97139a9f0f000a01a601dfbd02000801a601f301001a01a601e001000503ec010ef92bd7098606eedf9594b7038fb6f2ac9901efd491b48f7dc4b9f0d13987ebe1df229ea787b90bb4e2ad930adce88c9d0a8eecccaf03c9cdaedf03afceeee501c48eefbb75dba9ed49000901a301e8bceb03000d01a3019891df61deeb2cf9f91ecf9713a1fd0f000a01a301e09702000601a3011f0ef903001a01a301d9010100000fc702000f8b2be90986039397fb8eeb01f1f4e3bc8d7edbd2ca9339ccc8b8fd22c7c588cb0bc2c1d8990ae9ddbff70a9b848ced03cdf4bffd03b3d6d9cf01c5fb899176e98ce74c000901a301fcdda108b3939907000a01a301c8fd61deeb2db08b1ecf9713b9970cb0a111000801a301a501000801a3018b01001a01a301c6010200000fc502000f8d2beb09860393cdb4fdad01f294eccb9b7eecb8f0c539d499edab22cc8fc1cd0bc48595ef0aeb959b810a9cb1b0bb03ceb1deab03b490bae901c695a8b776f8ed914c0008019a0110fefda708b48dad080009019a0199ddab61deeb2db68d1ecf9713bbe10cb1d5120007019a01e2c3020006019a011e0f8d03001a019a01c401020000000f9d2bfb098601f495b5c48b7ff2eba3d53a91a5909b22f0e389dd0bd0a1839f0af6d2f3d10aa79bcdab03d29bd19b03b7dec4b901c7e7a2e777f6efe13ae686af1adcf7a11190fdd708bd81bd03e8da9702a59cc1019b809b61deeb2de69d1ecf9713d0b10994b9068feb02e4a501d5e36ffd32f31ec51d0f9d0a9709cd0983038101e701a5694d372321150f0b07050301130fb30101019d003f0101000100
      (by decide) ⟨901, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block0 (.nil))
      26 2019 0x1107183e0505040d061804160c000000130103311d0c0208240918010c1d000b0ae301ad2a8b09861ed596cf87cf12b38dc984c908aec0aceae7069184c381c302e4eae4a3cd01d68cefaefb7092f7a4e532fcfc858b1ecafdcfed0a98ff9acf09cab5c2a10984e29c9b0398e7968b0381cbb48901e7ad9f9f6fbf86833ae686af2186bba91084c7c766000d01bb0187f58b61deeb2894ad09000601bb010af9f503001101bb01ad01001a01bb01f90100050c8f01e502000db92a9709861ef0deba85d312c3d2a2e9e508b682beb08b0696c68bcdf702e7abbfbad901d7cda689cf70f7dd8b9133aae4bf9f1ee6bca5f90aa2948cd309d383e4dd098cf1f1ef039bd6cc9f0384a5fba501b0b7b2fb70a3a0b73ae7e6a962000501d3018584d103000d01d30188ef9f61deeb28b8b909000701d30183e102001101d301b901001a01d301e401020000120d050414170523080114041e10020110160008038501e102000dbb2a9909861ef5aab6c5a912c6b3878fff08b7a2ebfbd10697bbd7dad502e7e0f9a99b01d7edaf98dd7188c3b1c333b2b5f3cd1eeb86defb0aa3d7caa909d4bbbfe7098e9f95bd039c93eacd0384dfdcbf01b0d1d2a170b3fa953af0c68b62000501b80187b68303000e01b80183cd61deeb28bebb08000701b80185b302001101b801bb01001a01b801e00100060beb01c52aa309861f8ca6a583d712d496fccf8108bdc4cff5af069c87d49aab02e9ec9ad1e501d98ddce4a371dcc2f1bd33d8ccf9b31f81fafc850aaba8fed709dbd28799099581c7c3039ec682b3038780c2c101b1d4eedf7187baeb3b9ca4f55e000501cd0193acfd03000d01cd0189e9b361deeb28dcc509000701cd018dcd02001101cd01c501001a01cd01cf010100001602070c065b310103010a10000704d10111c302000dcd2aab09861f9ed69782af12df9a8de7e908c2c686a3c7069fde84cda302ebc2828bed01da8e81a0db729fdc8b8533f792caeb1f94a4e08d0ab1b6f5af09e1b0f3c1099ab6d5fb03a0bafbeb0388e7c7a901b2bdebf771caa1e33bbfa3fd63000501bb019cf2c503000e01bb01baeb61deeb28f4cd08000701bb01949502001101bb01cd01001a01bb01c201000501bb01b902000dd32ab109861facba8cc1b112e7bcbadab708c6a78f869906a2bee8f3bd02ece2afd7b301daee9cce8572d28efe9b348e86e7f51fa2848b930ab681aeb109e5d884df099ebec0e503a1f2d6f5038a94eaf701b38cc9e971fcaefd3bd9c3a362000501b501a486db03000d01b5018af7f561deeb2986d309000701b501998b02000f01b501220dd303001a01b501b80102000011af02000dd92ab7098612efdee7cd8508ca8897e8eb06a59fcd99d702ee82dda2f901dbceb7fbaf7384c1f1b134a4fb84ff1fafe3b6990abacbe7b309e9ff95fd09a2c6abcf03a3aab1ff038bc28ec501b3dba7db72aebc973bf3e2c962000501da01ab9af103000e01da01b4ff61deeb2998d908000701da019e8102001101da01d901001a01da01ae010200000a011b4a18140404080a01020c0000000f041701440102160102181008010e24000a08bc010ddf2abd098612f88194bfd308cde9a0cbbd06a880b1bff102efa38aeebf01dcaed3a8d973b6f4e4c734bbefa2891fbdc2e19f0abf96a0b509eea6a79b09a6ce96b903a4e28d89038cefb29301b4aa85cd72e0c9b13c8e81ef59000501b201b2af8703000d01b2018bf28961deeb29aadf09000701b201a2f702001101b201df01001a01b201a501010000000df12acf09861390e89b97bd08d98cbaf3b306b0a2deb2bf02f38493d19101decfa5b0d774ce8dbe893580cbf9a71fe6e0e2b10accf5cbbb09fb9bdaf509b2e5d6f703a9899ea70390f79cfd01b6969fa373f6f0ff5b000901b501c7ebc903000e01b501a9a761deeb29e0f108000701b501b1d902001101b501f101001a01b5018901010000118102000df72ad5098613998ac88a8b08dcedc3d68506b383c2d8d902f4a4c19cd701dfafc0de817580c0b19f3597c096b11ff4c08db70ad1c084bd09ffc2ec9309b6edc1e103aac0f9b10392a4c0cb01b6e4fd9574a8fe995e000901b501ceffdf03000d01b5018de6b161deeb29f2f709000701b501b6cf02001101b501f701001901b50111800102000010fb02000dfb2ad90986139ecc90d6bf08dfae9eed9106b4eedaf29502f58fb4f9db01dfefd2fc9d75a28cfe8335a6e2ff8d1ffdd4ffbb0ad4c6ffe90a82b2a2a709b9c888fd03abbbb68d03939882ff01b799bbe174cab1d55f000901b201d3e2c303000e01b2018f8d61deeb29fefb08000701b201b9f302001101b201fb01001a01b201fa01000502e7010dfd2adb098613a1acf4fcd908e0ceccb8d706b5e4a6fef302f5c4eee89d01e08fdc8bab75b2f3a4b535aeb4b3bb20829fb8bd0ad68abdbf0a83e9fdb109baf5accb03abf8d4bb0393d1e49901b7b3db8774db8bb355000901b501d693f503000d01b5018ea3bb61deeb2a84fd09000701b501bbc502001001b5010dfd02001a01b501f70101000010e702000e892ae7098613b1f1cee1f508e890ddfdfb06bba5efcba702f885c9ffa901e1d092e5ff7697d98ae135dc9cedcf209dde8ec90adf9fafc30a8cb89fed09c385829f03aee88acf0396acabb501b8d196eb75bfa5e73ae686af1adcf7a110e4bca108b3939903e8da9702a59cc1018f9dcf61deeb2aa9891ecf9712afc10bc5b1068feb02e4a501d5e36ffd32f31ec5210e890a9709cd0983038101e701a5694d372321150f0b070503011310e6010201b800310101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block1 (.nil))
      30 2543 0x107008113e902000cbd299b09861cd3f89399ff1198e1d8a99907e8acb3e49705ddcb9db8b302cdb9bbf6dd01c888f0e0eb68e696bef52fd1ad90fb1ccab4d6fd09c3bc9cff08fa85d5f108b8fad28b02fe81f1fb02e8a8f0d901e59addfd5f000901ba01e0e7ab03000901ba01fb84e703000501ba0180fb70cab725c3bd1ecf9716c28b0e0008139d01d701000601ba01b11ec5220cbd06001a01ba01e801000508d601df02000cc1299f09861cdd908c99ab119ea3a0f5cd07eaed8efba305dfb6b5d1ef02cea4afd3e101c8c982ff876987e38bd92fe0cff9d71cd3c9c98109c6c398ab08fcf58c8508bbd599a702fefcaed702e99cb38d01e5e49c815a000901b701eba7c703000901b701fcd0b303000501b701a9d770eec325cfc11ecf9716c9a70e0008139801e301000601b701c51ec5220cc106001a01b701de01000602f101c729a509861ceaf481d8ad11a6c5cde89b07eece97ddf505e29799f88902cfc4dd9fa701c9a99eacb169ba95feef2ff7c496e11ce1a8f48709cb8dd1ad09819c9da308bfdd84910380b489e102eac9d6db01e6d2b9877dff9f5900060ad101fb87f103000a01ba0181e502000501ba01e6e171a4d525e1c71ecf9716d4910e000701ba01b7b502000501ba013ee31ec5220cc707001a01ba01cf01000504aa01cb02000cc929a709861cefbffe988311a9a6b28eb507efeec5a9bb05e38ce684e702cffa978de901c9c9a7bbbf69cafca5a12fff95cb8f1ce5f3ad8909ccd18f830982d3f8ad08c18aa7df0380f1a88f02eb83b7f501e6f798895a000901b70180a7ff03000801b70104ffe7cb02a59cc17ffb8f71b6db25e7c91ecf9716d7df17000701b8019ee902000b01b801c901001a01b801ca0100050dbd010ccd29ab09861cf8d7f797af11aee7fadae907f2afa0c0c705e4f7fe9ea302d0e58aeaed01ca89b9d9db69ecc8f285308eb8b3eb1cef889f8d09cfd88aaf0985c3aec108c3e4eefb0381ebe4eb02ebf6faa901e7c0d68d57000901b8018ae89b03000901b80181b39703000601b801a3eb71dae725f3cd1ecf9716defb0e000701b8019fed02000b01b801cd01001a01b801c10100050dba010cd329b109861d86bbecd6b111b78aa7cdb707f690a9a39905e7d8e2c4bd02d285b8b6b301cae9d587856a9efbe59b30a5acd0f51cfce7ca9309d4a2c3b10989eabfdf08c7ecd9e50383a3bff502eda49df701e8aef39357000901bb019ac8c503000901bb0183e4c903000601bb01e0f57290f92685d31ecf9716e9e50e000801bb01b301000b01bb01d301001a01bb01b30101000013af02000cd529b309861d8b87e9968711b9eb8bf3d107f7b0d6eedf05e8ceaed19b02d2baf2a4f501cb89de96936aafe28bcd30acfe85a31d81b2839509d5e68187098ba29ae908c999fdb30383e0dea302edddff9101e8d3d29560000901bb019fe8d303000901bb0184caaf03000501bb0180f5a372a2ff268bd51ecf9716edb30f000701bb01a1f502000b01bb01d501001a01bb01ae0102000013a102000cdb29b909861d98ebded58911c28db8e69f07fb91dfd1b105ebaf92f7b502d3db9ff0bb01cbe9f9c3bd6ae294fee330c3f2a2ad1d8f91ae9b09dab0ba89098fc9ac8708cda1e89d038598b9ad02ef8ba2df01e9c1ef9b7dff9f63000503b20121afc8fd04000801e6010586fbe104000501e60181b2ad72d991269ddb1ecf9716f89d0f000701e301a3bb02000901e301220cdb03001a01e301a0010200002c060b1f0b121405180c010106050e0000000202040203010101071354034e034217061a122a000a0bd2010ce529c309861dafe7cd93b711cff1aea5a10881b3c3cb8f05effb8fb78b02d5e6c1998501cd8aa78f836bb694bedd30ea89a8931da685cba509e281eeb70996dff3b908d4849aa30387cad19302f1ac88e101ddcdd2876ae5e7cb3ae686af1fd49e8163001101cc0182989356d1e726bbe5178aa30c000701cc01a68502000b01cc01e501001901cc0113890101000008030510251312062e1901010c1300070a870112df02000cf929d709861ddddfaa909311ebb999a3a5088df78bbecb05f99388b6b702d9fd83ea9901cfcb82a68f6cde93bed131b6b7b3df1dd3ee85b909f1a4d79309a58d829d08e1c8feaf038caf80df02f5edd4e501e0a899a36c8ce8f75f000501b80185df8503001101b80183e3df56d1e726f7f917aeaf0c000701b801ab9902000b01b801f901001a01b801de01000501b801d302000cff29dd09861debc39fcf9511f3dbc695f30891d894a19d05fbf3ecdcd102db9db1b5df01d0ab9dd3b96d90c6b1e731cdabd0e91de1cdb0bf09f5ef909509a9b493bb08e5d0e999038de6dbe902f79af8b301e19095856cbef6915e000501b80194cc9303001201b801a0e956d1e72789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801d201000501b801cb02000d8329e109861df4db98cec111f99d8ee2a7089498efb8a905fddf84f68d02dc88a592e301d0ebaff1d56db292fecb31dcceb9c51deae2a2c309f8f68bc109aca3c9cf08e8abb0b5038ee198c502f88ebae701e1d5bcf16ce0a9cd5e000501b8019ebfc703001201b801c9c556d1e727968317c0b50b000701b801ade302000b01b8018301001a01b801ca0102000012c702000d8529e309861df9a7958e9711fbfdf388c10895b99d83ef05fed4d182eb02dcbddf81a501d18bb980e36dc2f9a4fd31e49fedf31defacdbc509fab9c99709addba4d908e9d8d483038f9eb6f302f8c89c8101e1f890e76cf183ab64000501b501a3b9a103001101b50184ddf356d1e7279c8517c4830c000701b501aea502000b01b5018501001a01b501c601000504a2010d9d29fb09861eb0b6eb8a9f129d87a6d2f908a4bdc08eb70689d7e29bd302e1bf95afbd01d48ca6b68b6f8cc4f1d532bff0e29b1ea6aa87dd0a8ce3ad9f09bef7e9d108f9f7ffab0394fda39b02fdfdaab901e597ffef6eb9b8935b000501b501deedd903001201b501d29b56d1e727e49d17efab0b000701b501b4bd02000b01b5019d01001a01b5019701010000000da129ff09861eb9cee489cb12a2c8ef9fad08a6fe9ba5c3068bc2fab58f02e2aa898cc101d4ccb8d4a76fae91beb932cf93caf71eafbef9e10a8feaa8cb09c1e79fe508fcd2c6c70395f7dff702fef0eced01e5dda7db6edaebcf61000501b801e8e18d03001101b80186faf756d1e727f0a117f6c70c000701b801b5c102000b01b801a101001a01b8018f01010000128d02000da32a8109861ebe9ae0c9a112a5a9d3c5c708a89ec8f189068cb8c6c1ed02e2dfc2fb8301d4ecc1e3b56fbef7e4eb32d6e4ffa51eb489b2e30a91ade6a109c39efaef08fdffea950396b4fea502ffaace8701e5fffbd16eebc5ad3ae686af20eddae71084c7c708b3939903e8da9702a59cc101878fa556d1e727f6a317fa950cb0a1068feb03b68301d5e36ffd32f31ec5210da30a9709cd0983038101e701a5694d372321150f0b0705030113128c010201bb00390101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block2 (.nil))
      26 2138 0x1070081168f02000bdb28b909861af2edbeea891091dba5d99f0bc3c19af6cd07aafaf9eeb105b0c98cc8b503ebeb88fcef02b8fea8cfbb01bbe5b1fcbd62af81e5e32cdb988bad1ae9f4ed9b08f8d1cf8908b3dbe78707f6d0819d02e6c9a2ad02d29ad5df01d792ae9b61e5b7f56f000501de01ccbda703000901de01d488e102a59cc1779bad69d691239cdb1ecf9715919d16000701de0199f102000501de013ac71ec5240bdb07001901de01168e01020000090805080c065b051a1201040c13000501e00101070081000015e502000be728c509861b8eb5a9e88d10a29fffbebb0bcfa991f5e107b2bd8bb3d505b68ad594e903efe385fccb02bbbf83e6c701bda5e8d7916393e7cc8f2d8980c5c11b85b3c3a70981e6c18d08bcaa89c307fedfd6f102e9b8d8c102d4f59cfb01d8eee8a762c9d2a97100050fc601edf0e303000901d601d8ebc502a59cc17895c16ac2b523c0e71ecf9715a6f116000701d6019d9502000601d601831ec5240be706001a01d601e401020000101615082d02171c040d02010212000909b60115bd02000bf328d109861ba9fd94e69110b2e4d9a3d70bdb9188f4f507b9ff9cf8f905bbcc9de19d02bdffdefdd301bee69fb1e563f8cdb2bb2db6e8ffd51ba0f299b3098afbb39108c4f8abff0886efacc502eca88ed502d7cfe49701dacba2b361000901c0018fa49f03000901c001ddcea903000501c0018fd56baed923e4f31ecf9715bcc50e000701c001a0b902000601c001bf1ec5230bf306001a01c001bc0102000015a302000bfb28d909861bbcad86e4e910bde7eabcbf0be38182f4ad07bf80d3a79105bfa2ce949502bfd5c6b7db01bfe6c3ee9d64bbe6cc832dd5aed18d1bb39bfdbb099189a9e908cad798a7088ca4bafd02ee9d888d02d9b6e8ff01dbde9ebb66000901d101a5c6c703000901d101e0e5c102a59cc179e18d6bf6f123fcfb1ecf9715cafd16000701d101a2d102000501d1013be71ec5230bfb07001901d10115a2010200000a0401162f01027d370d0a11000a0ca3010c8728e509861bd7f4f1e2ed10ceacc4a1db0beee8f9f3c107c6c2e4ecb505c4e496e0c902c296a1cee701c1a6fac8f165a0ccb2af2e83978ba11bcedad3c7099a9e9bed08d3a5bae30894b490d102f18cbea102dc91b09b01ddbad8c75d000901bd01c6fa8303000901bd01e5c8a502a59cc17adba16ce39524a1871ecf9715e0d116000701bd01a5f502000601bd01a31ec5230c8706001a01bd01fd01000607e2018d28eb09861be5d8e7a1ef10d6cef194a90bf4dcf5b38b07caa3edcf8705c7c4fb86e302c3b6cf9aad01c28795f69b65d2ffa5c52e9a8ba8ab1bdcb9fecd099ee8d4ef08d7cccc810898bbfbbb02f2c499ab02ddbed3e901dea8f5cd5c000901d201d7d3e103000901d201e7f9d703000501d20198ab6d99a724b38d1ecf9715ebbb0e000701d201a7c702000601d201c11ec5230c8d06001a01d201eb010100002c072b020504291407010a100008039601e102000c9128ef09861beef0e0a19b10dc90b9e0dd0bf8d4f2b2e707cce4c8e69305c9b093a09f02c4a1c2f7b101c2c7a894b765f4cbf2a92ea9ae91871be5cef0d109a1efd09b08dabc8295089b96c2d702f3bed68702deb2969d01def2b3d160000901c001e2e4f503000901c001e9c5a303000501c001c1876dbdb324bf911ecf9715f2d70e000701c001a8d302000601c001d51ec5230c9106001a01c001e00102000014cf02000c9728f509861bfcd4d5e09d10e4b2e6d3ab0bfec8edf2b107d0c5d1c8e505cc90f7c6b902c5c1f0c2f701c3a7c3c1e166a6fee5bf2ec0a2ae911bf3ae9bd709a6ba899d08dee393b3089f9eadc102f4f6b19102dfdfb9eb01dfe0d0d766000801d60121f3bed304000901d601ebf6d502a59cc17bfe916df3c524d1971ecf9715fdc116000701d601aaa502000501d6013cf31ec5230c9707001a01d601ce010200001f021b081018100305300a0806010e14000705ff0114b902000c9f28fd09861c8f84c7def510efb5f7ec930c86b8e7f1e907d5c787f6fd05cfe7a7f9b102c797d7fcff01c4a7e7fe9966ea97ff872edee7ffc91c85d7ffdf09acc7fff508e4c1ffdb08a4d3bbf902f6ebaac902e1c6bed301e0f3ccdf61000901bd0189e0fb03000901bd01ef8ded03000501bd01cfc96ebbdd24e99f1ecf97168bf90e000701bd01acbd02000601bd019b1ec5230c9f06001a01bd01b801000504ba010ca3298109861c989cc0dea110f4f7c0b8c70c8ab0e4f1c507d887e38e8905d1d2c092ed02c882cbda8301c4e7fa9cb5678be4cbeb2eee8ae8a51c8eecf1e309afcefba108e7b1b5ef08a7ae839502f7e5e7a502e2ba818701e1bd8ae35d000901bd0194f28f03000901bd01f0d9b902a59cc17cf8a56edfe924f5a31ecf9716939516000701bd01adc902000601bd01af1ec5230ca306001a01bd01ad01010000000cab298909861caaccb2dcf910fffad1d1af0c92a0def0fd07dd8999bca105d5a8f0c5e502c9d8b3948b01c5e89ed8ed67cefde5b32f8cd0b9dd1ca196d5eb09b5dcf1f908ed90a29708ace391cd02f9dae0dd02e4a185ef01e2d086eb7dff9ff73ae686af22ab94b76f000901c001f3f0d103000501c001c9dd6fa881258dab1ecf9716a1cd0e000701c001afe102000601c001d71ec5230cab06001a01c0019701010000148d02000caf298d09861cb3e4abdca51185bc9a9de30c9698dbf0d907dfc9f4d3ad05d79488dfa102cac3a6f18f01c6a8b0f78967f0cab2972f9bf3a2b91caaabc7ef09b8e3eda508efffd8ab08afbdd8e902fad59db902e594c8a301e399c4ef67a2f0e13ae686af20bc86c91084c7c708b3939904f5bc9d02a59cc17df2b96fcc8d2599af1ecf9716a8e90cb0a1068feb03b0ed01d5e36ffd3deb1ec5230caf0a9709cd0983038101e701a5694d372321150f0b0705030113148c010201c300310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block3 (.nil))
      26 2906 0x1000602b60119dba2b2b4f30fb6e1b7ecc50b82c5ccbb9f0781cf99b1ab180006029e0103d69799beb5060006029801029a8df5d8d306000602920101809dcce2bd060005028c013bebd783a50500190287010509fe010a0282010509fe010501fd0101c1fee283050006108e0192f4989b018ac8a1b97dff9ff75dbea6d75896db8d5096e5e344c7a4f340d4f6813ae686af30fc88892e988b9329ffdffd1f94e29d1db29eaf1db0eb9f1bdba0a541003101bd013801001b01bd01189b010d040401020d032502020202030907090303011114054d91e7979ed90b9927f709860592a0bda49702ab9ab390b901b3c38589ef5e84d1f2f12adf99cbbf19d2dc93d908c69edbf30884ada9bd07c9f9ea8f02d6e4b8bf02c3a8ce8501cdd5eed964000501d401c7a4f31f94e29d12d9a1ab099eb5b704b9e9bb02c2bd8f71fbbf6bbf8521d6991ecf97149a8f26000701d40187eb02000501d40137fd1ec51f0b9907001901d4010c8d010300000007000601d90119e986a7f3f50fbf83e4df930b88b9c7fae90785b0a293fd059581a1cab103d89397fea324000601b501029ba58eb29506000601af010180e2a9b9db06000501a9013c8be092b305006501a401270b9f03001a039101ff010c87024dbb92f7dbdf0b9f27fd098602acbae0dbff01b4a3a0b7995eb784e6872af68de8c919e0bbbedf08cae994f50888d4badb07ce81d4f902d89c93c902c4d5f1d301cec48bdf7dff9ff744ec83f51fa5bbfb12e3a3fd09a3af9104bc9aed02c3e9f972b8c96bf8d321e89f1ecf9714a4f975000701ed0189bd02000601ed019b1ec51e0b9f06001a039101ff010300001f1c010b0d0a0e0513090f180217130009039201dd020003000601d90119fbb699f2cd0fca86f5f7fb0b90a9c1faa1078ab1d8c2950598d7d1fda903dae395fe8b24000601b501029ceed9feed06000601af010181bdfaae8306000501a9013cb6c1d19b05006501a401270ba703001a03a101dc010bf3024df2a2cdd7e70ba72885098602ae90c8968701b5a3c4f3d15efa9dffcf2b94d3ba8119f2e5a2e708d0f78bcd088eb3a78307d3b6e3b102da918d8102c6bcf6bb01cfd787e74a000501fd019d82cd1fbbdea312f0d29509a9fc8904bfb28502c5d0b1738a816cc5bb2280a71ecf9714b3b126000701fd018bd502000601fd01c31ec51e0ba706001a039b01ee01000509c2018c1c0a0e13020101011c1403150d00090b990117cb020004000601e8011a84ce92f1f90fcfc8bec4af0b94a1bef9fd078cf2b3d9a1059ac2ea96e503dc8b94fdff02aefbbbf38b029dd3bfe59930000601b8010181ebe2e89706000501b2013ccbf2b0cf05001901ad01050690010a01a801050690010501a30101c4b6d5a905003d019e012a0bab03001a038c01ca010005038c018deab8d5eb0bab2889098601b5e3d791ed5f9beaccb32ba3f6a2dd19fbfa94eb08d3fe86f90891a2dd9707d691aacd02db8bc9dd02c7b0b8ef01d0a0c5eb3e000501ee01b5c1f91fc6efb712f7a9a109ada2c504c0fdd102c6c3cd73b2dd6cebef228cab1ecf9714bacd26000701ee018ce102000601ee01d71ec51d0bab06001a038c01e501040000031a18181811070f07040d030202020115000b0ecd010601d9011a899a8fb1cf0fd2a9a2eac90b969dbdb9eb078e92e1a4e7059bb8b6a3c303dcdf94bdf902afb0f5e1cd029e85f2d8af30000601a901018282d785a106000501a3013cd6cae0a9050065019e01270bad03001a039b01c1010be7024e9bceae94ed0bad288b098601b683e0a0fb5facd0f2e52babc7d78b1a80c4cded08d5c1c4cf0892dab8a107d7bece9b02dbc8e88b02c7ea9a8901d0c5a4ed440005039b01c1e1cf1fccb88112fad4e709aef5e304c1e3b702c6fd9b73c78b6cff892292ad1ecf9714be9b26000701fd018da702000601fd01e11ec51d0bad06001a039b01e00103000017a9020009000601ff011a96fe84f0d10fdacbcfdd970b9c91b8f9b50791f3ea87b9059e999ac9dd03dedb92fde702b0d1a3ad93029f9d8bb1f130000601cf010182c7b3dcbf06000501c9013cf6d3efb705001901c40106f1fadfc105000a01bf0102a5fe9feb05000501ba0101c5c1a58101b0b2938d0195c9af89018d8a88937dff9ff75f97b59d59e3bfaf200039019e012f01001b019e0117a8010bd5024ec4fa8ed1f30bb32891098601b6e3fbcea55fdf83e5fb2bc2bbf4951a8ea3f8f308da8bfdd1089781c9bf07dbc6b98502dd80c39502c997bdd701d1b3c1f37dff9ff745e6c0d11fdd91df1384d7b909b3efbd04c494e902c8aa857484956db8d722a4b31ecf9714c98570000701d8018ef902000501d80138ff1ec51d0bb307001901d8010bd40104000001070081000bbf289d09861ab2c5efeed50feb90a9c2b30ba7f9aff8c90799b5fbccdd05a3dae3969103e2d38ffdc302b391fec49f02a1cbbce4f501b8a4b2a8f90183d0ed8afb60c3e9cca73db6e68dd32bf0a4aea91aa9e2ceff08e3a0efd5089fcfebfb07e3d68ed902dfeff9a902cbf284f301d38ffbff7f000501e201affed51ffec59b1398dcdd09bde2f104c8f7cd02cb83d974fea96eabf322c8bf1ecf9714ded926000701e201929d02000601e201bb1ec5270bbf06001a01e201f701010000400730180a0f03090801010101010e14000706d00116d102000bc928a709861ac9c1dead830ff8f49f81b50bb1e5a8b7ef079fd7dfc6bb05a8a6dfd5e703e5f78dbda502b59d9fece902a3c7bba4e301b9c4dff4bf6197e98ca12c96bbb48f1ac0d6ec8908eaf2a48308a6e6b3ad07eab8c0df02e2a2918f02ce92eaf501d4c7d7896d000501c901ed9d83209ab08d13a9b6bb09c6838704ccf4cb02cda3df75e48f6f8bf522e6c91ecf9714f0df26000701c90194fb02000601c901ed1ec5250bc906001a01c901d001020000000bcb28a909861ace8ddaecd90ffbd583a7cf0bb3e1a6f7dd07a0f88d928105a99cabe2c503e6cb8cfd9f02b5d2d9dbab02a3f9ee97f901b9e4e983cd61a8cfb2d32c9e8ce8bd1ac5a1a58b08ecb5e1d908a89e8eb707ebe5e4ad02e2dfafbd02cecccc8f01d4ecb68b7dff9ff746f9bcd9209ff8d713ace28109c7d6a504cddab102cdddad75f8bd6f9f8f22eccb1ecf9714f4ad019a000701c90195c102000501c90139f71ec5250bcb07001a01c901c90100050586010bcf28ad09861ad7a5d3ec85108196cbf4830bb7d9a3f7b907a3b8e8a98d05ab87c3fc8103e7f38bfd9302b6bdcdb8af02a4ded3fea501baa4fba1e961ca9bffb72cadafd1991aceb6978f08efbcdd8508ab8dc4cb07eec0abc902e3d9ec9902cfc08ec301d5b5f48f69000501cc0191fc8520ab89eb13b3b98d09cafce104cfa5fd02ced0c976a1996fc5c322f8cf1ecf9714fbc926000701cc0196cd02000601cc018b1ec5250bcf06001a01cc01b90101000016b302000bd128af09861adbf1d0abdb1083f7b09a9d0bb9d5a2b7a707a4d995f4d305abfd9088df03e8c78bbd8d02b6f387a6f102a59186f1bb01bac584b0f761db82a5e92cb58185c71ad380d09108f1809adb08acc59fd507efedcf9702e4978ac702cff9efdd01d5dad3917dff9ff7479e9bdb20b0d2b513b6e4d309cccfff04d08be302cf8a9776b5c76fd8dd22fed11ecf9714ff97019d000701f101979302000601f101951ec5250bd106001a01f101b201020000130e1012182f2203010c0a000000100404013018150201131702100404051024000a01d0010bd528b309861ae589c9ab871089b8f8e6d10bbdcd9fb78307a799f18bdf05ade8a8a29b03e9ef8abd8102b7ddfb83f502a5f5ecd7e701bb8596cf9361fccef2cd2cc4a3eea31adc95c29508f487968708afb4d5e907f2c896b302e591c7a302d0edb29101d6a4919561b3aadb3ae686af20bbe3c91084c7c708b3939904d1d7af02a59cc176dea3699fff238ad51ecf971586b30cb0a1068feb03989f01d5e36ffd3aa91ec5250bd50a9709cd0983038101e701a5694d372321150f0b070503011316a3010101c6002b0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block4 (.nil))
      20 2464 0x8180210160a090c02310d010402040110000609d3017305272115010a030b1a020a0c010e0f000909bf011b85020004000601dd0118c3d7a5ffdd0edbe7c9ffeb0ac1c9fdfff112000c01cb0103c0c3a9fffb06000601c501028d8ee5fffd06000601bf017aa9d1a2f305000501ba01398af2dd8b05001901b5010509bc014c01b0012801001b01b0011b84010dc50249cb85f1ff970ad727b5098606d8a3b8f4a504f3f7edfff9029db6bdd1b701aba0d897a159daa1ffff28e39b8bd118bbc3ba970893ebe8dd07d4feebf3079da3d38102c6ffced102b4b6c6ab01c499af9757000501d601b38fdd1ddd879311eb84a508e7fad9049fca9502b3d0816cdbd166c5ab208fd71ecf9713a3810cb0a106b6ab02f5e501e0a36ffd35b31ce7200ad73b001a038601c2010005038601df020003000601d80118d1bb9bbedf0ee489f6f2b90ac7bdf9bfbb12000c01c60103c2bfa8bfe906000601c001028ea5fed9bf06000601ba017aeeadfa9105000501b50139aafbec9905006501b001270add03001a038601de010db90249f4b1d2bc9d0add27bb098606dc84c1d6f704f6d8d2a693029ed6eb9cfd01ac80f3c4cb5a8cd4f39528fa8fa8db18c9a2e59d0898b6a1df07d9a5fd9107a1abbdeb02c8b7a9db02b5e3e9f901c587cc9d7dff9ff741d7eedf1dede0f111f586f708ecf4b304a1fbc702b4fceb6d98db66fef920a1dd1ecf9713adeb0181000701d601f7b702000601d601d11ce7200add06001a038601af010400001aaf020009000601d80118e3eb8dbdb70eef8d888ba10acfadf3bef312000c01c60103c58fa6bfd106000601c001028fefcaa69706000601ba017bc9feeeb905000501b50139d5ddab8105006501b0012701001b01b0011aae010d9d024aabc1a8b8a50ae527c3098606e185f8858f04faaf82d98b02a0acd2d78501ad819881835acfee8cdd2998d4fa9318dbccc9a5089ec498b707df84e9b907a6e0cca302caaca39302b7caeee101c69ac8a557000502940188edb71e8483991282b58f08f3c1ab04a592df02b6e3a36dea9367cbe120b9e51ecf9713bca3260007029401f9cf02000502940135f91ce7200ae50700190294010d01000511d501693c07360b03180d09030a00000017010101010e0a2b0511040318130204101f000a03d8010601f101198d96edfabd0f87f48ee38b0ae189e5fdd112000c01df0103cb83a1ff9b06000601d9010293b594b2dd06000601d3017d9894f49305000501ce013ab5f8d8ab05001901c9010503da010a01c4010503da010501bf0101bdb1cfad05000603da018fb6849504003d01b0012c0af703001a04b701c7010ce5024ba7c4c9efb70af727d5098606eca992ad850582d1afcbd902a48ddbb9d701afa1ea89815be786e69f29ddb1d1b11984eacab708aca3c3bd07ebfa9d9307b2f88ce102ced3b4b102bbd2d9cb01c8e59fb77dff9ff742f78abd1eb690b312a0bd850982aeb904aca6f502bae9e16fa1b168f8cb20eff71ecf9713dce10181000603870102fec503000503870136d31ec5200af707001a04b101e30100050ab001020327212409050b0304050c000000010404011818030c095a1d190c07140a1f00080ab201131d141010110911280a0a0b000c0ddc010602ce0119a492dcb8eb0f95d884a28d0aeaf5debcf706f2caf6a6e318000602b60103cea79fbefd06000602b0010295b192f2cb06000602aa017e8ada85c505000502a5013aebb2c6ed05001902a0010506f0010a029b01050aa1010502960101bedef2fb0500060aa10190b9a0d301889f9ba17dff9ff75bf5f1ef56d9d7955096e5e343b4a8eb3fcaa6a93ae686af30938af12db5898b29ffdffd1ed1fba51cf39d871cf1ecf71b9febed1adcf7a11999b9cb12b196e311abc4d11084c7c70d90ebd90cb1b1830bba8ec509d0cefd098acecf08b393990690b2a105e3ec9b75002901aa014301001b01aa011991010cc9024becb895aac10b8127df098605879dac8baf02a698fce2a101b0c297d4c75cbb86a6992a83c8d797199bdee7c108b3f4f7eb07f390e4c507b9dabee702d185cc9702bdf3bfcd01ca9cfac17dff9ff743b4a8eb1ed1fba512b196e3098acecf04b0a3f302bd89e770879769d8cd218e811ecf9713eee77c000701d30181a302000601d301851ec51f0b8106001a02fd01c801000502fd010601d80119c4a6c3f6c50fa8fdc2adc30af8d9d3fbf906fbadb5b7cd18000601c00103d2f39bfed306000601ba01029891f798e506000601b4017fab87d18b05000501af013bb69d94e305006501aa01270b8f03001a038201cb010cab024cccf3cbe3cf0b8f27ed0986058dd4c0e4c102a98f91e7ef01b2a2d7bea95db0d2b2f72ab982c5d919bbe7f6cf08becda7c507fd96e28b07c397b88902d4b2a0d902c187e88301cc9e93cf50000501d8018a86c51ef8f7ab12c8c7cd099695a104b5ecbd02c09d897195d96adf8321b88f1ecf9714888926000701d801858d02000601d801cb1ec51f0b8f06001a038201a5010300000006000601dd0119cdbebcf5f10faebf8af9f70afcd1d0fbd506fdee90ced918000601c50103d49b9afec706000601bf010298f6dcff9106000601b9017fd8f08b9f05000501b4013bcbcdf49705001901af010503b1014c01aa01280b9303001a03d201b7010c9f024ce8bbb6e1d30b9327f10986058fbfd8fdfd02a9fa85c4f301b2e2e9dcc55dd29effdb2ac8a5aeb519c4fce8d308c1d4a2f1088086989f07c5f1ffa502d5acddb502c1fbaab701cce7d1d350000503e101a2c5f11f8488bf12cf9ed90999bbdd04b7b88902c190a571beb56b85b721c4931ecf97148fa526000802a8019901000602a801df1ec51f0b9306001a03e1019b010300001614090c1b180308010b01010c12000516011f0518051318100701181701050c06021011000903bc0118af0200040006028d0119d28ab9b5c70fb19fefa0910afecdcfbbc306ff8ebe9a9f18000601f50103d4ef9abec106000601ef010299a98ff2a706000601e9017fefe4a8a905000501e4013bd6a6a3f105001901df0106f1fadfc105000a01da0102a5fe9feb05000501d50101c1b9ba9701b0b2938d0192bfd9cf018a96e0b57dff9ff75d9cf39b57f79ab920003901b9012f01001b01b90118ae010504020301013504050210070210060210054cf69faca0d50b9527f309860590b5a58adb02aaafbfb3b501b382f2ebd35de385a68d2acff6e2e319c9c7a1d508c397e0c70881bdf3a907c79fa2f302d5e9fbe302c2b58bd101cd8cb0d57dff9ff744aee5c71f89d18912d2ca9f099b8efb04b89def02c1c9f371d2e36b98d121ca951ecf971492f30cb0a1068feb0386df01d5e36ffd37e91ec51f0b950a9709cd0983038101e701a5694d372321150f0b07050301130c97010401bd001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0x10e90200051d01db020705050619210316261818010c0510d91200052301cb0100050601bf0100051d01ab020a01062f113913090f0302010c0510a90203000010991800051e019102050f0914151b160d0d250403020101011005020000108d19000506018b0100050601850201000010830700050601f70100050601e90100053801e30246061410081815030917100215020e050fe11400051901dd02080c2f1a071808100c09030f09010e050fdb020300000fc91a00050601c7020100000fb502010900430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block6 (.nil))
      36 211 0x12e30212052e0411060139040902010c0512df0203000012d51900050601cd0100050601c901000506019b01000506019302010000128f0700051e01fd020a010203011404300a0e110328010b01101300056201e70100051f01e3021031040314150601040404010b010e0511e11400052101d30100052101c502221a17010c0c0e050203180810031501100511c30203000011bb1c00050601b10100051c01a9020e2e05171701190f08010d0402060e05020000118d0201000011831d00050601fd0201000010fb02010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block7 (.nil))
      36 279 0x15a702010000158302050f0a18230d0e20020c06070c05158102020d0e01841e15200405040c010c0514ff2b00054501f1022e0c0b01130624030a010a0514ef1000054f01e5023a0213051204060d040201300e030701100514e30219180f08012907280701030607060201100514e10205000014d33100051f01bd021602012f200a040315030c0c03160e0514b90203000014b11a000506019b0201000014910700051f01ed021a07030c0c0f08012d0309092a0d0e0513eb1400053d01e30100050601d30100050601cf0100050601c50100050601b70100050601b30201000013a5024f052708011107130114010403010e0513a302030000138d020d052a1e17250b01020b030104040e05023200450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block8 (.nil))
      36 413 0x1999020e0a171405210c020702101a0a0d0e05199502070f1021121903031816040b08040e0504000018d12b00050601bd0100053401b50214061b073011190d1001020c0a010e0518b1020404100a170128010718170d010a0101100518af0205000018a10201000018850201000017e10202192d14040101122b01010301070e0517dd4e00051d01cf0204040215031107140411050215110a0d0507120517cb1800051901c702181401030f393c010102010403010e0517c30203000017ad1a00054001fd02020a120611070b0d11070f2104120102100516fb1600051f01d5026e05040118181206040d0501011701180d090102140516d10203000016cd2000050601bf0100050601b70201000016a9021a090130180909020313061802050501040601011405020000169302290402011808090601181503180e09010c060502140516910203000015e9021101062807010f090e03072c040b0a010201120515e702200116037610220e120401010a010e0515e50205000015c102040e140a153328070108050403020102100515bd0203018900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block5 (.nil))
      14 1559 0x403010119392545010315020224240c0106051300071a010403010114021a14772b05070604020203010401141500051001450315024719253703030a0b001010e6010601d80117b9f08f89c906000601d2010a86c2ab848d06000c01cc0103acebb981af06000601c6010281a6ef80e906000601c00174fab2bac705000501bb0136ca97c5ff05006501b6012701001b01b6011ecb010fb50246add0ad9cdb0a9b26f909860e89908985df06b2d8e199f104d8b08381f50290f2f5ddfb01a3dec6d1fd55e2a580a326fe90e8ed17b28a8bdb07e683aec907a9f7bfc706f4d5a6dd02b8d2bfed02a6f1e29f01bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108b6b9d50487dca102a68fdd67f8ed62859f1edb9b1ecf9712b6dd08b09306929f02e5b101d6b769cf33871ce7210a9b019d001901f0010fa50200050dd0010601f50117d5b7fa87cd06000601ef010a92aaa283a106000c01e90103b0e3b6818b06000601e3010283d5a0b3ed06000601dd017683ebe98305000501d801378aa9e49b05001901d3010503c3010a01ce010506d4010501c90101b2c7b2bd05000606d401879ca0a57fc5a48708003d01b6012d0aa703001a03ab01e3010ef3024780a7ee96e70aa7278509860e99d4e2eafb06ba9af2df9504ddf1cbcea90293b3d0f58701a59efdacd156c78ae6cf27abf9a38117cdc8e1e707ef98a0cd07b2c5e28306fce4fcb102bbc1f68102a9cca9bb01bda7c6e75c000501f5018d97cd1cd7b9a3119aef9508c0ad89048cbf8502a8e9b168f38162f8bb1effa71ecf9712ccb108b9ff068feb02e8d52f000601f501c31ce7210aa706001a03ab01f101030000031402190217011503180b1407050514000b0788011dd3020004000601dd0117da83f6c7a306000601d7010a94a6a0c38f06000c01d10103b1b7b5c18506000601cb01028487d3a78306000601c501769ae0868d05000501c00137958293f505001901bb01050391014c01b601280aa903001a03b201d2010eed02478e8be3d5e90aa9278709860e9cb5c7919506bbbba0aadb04dee797db870293e98ae3c901a5bf86bbdf56d7f18d8127b3cad7af17d2939ae907f0dbdea307b3fdbd8d06fe929fff02bbff94af02aa868ad501bdcca5e95c000503c70199b7a31cdd81ed119e9adb08c280a7048da4eb02a9a2ff6987af638bd51f85a91ecf9712cfff08bbd1068feb02e99b2f000601fc01cd1ce7210aa906001a03c701e9010400001da3020009000602930117e7e7ec86a5060006028d010a9a9a9c82d906000c02870103b3b3b480f306000602810102859eec80c506000601fb0176dfbcddab05000501f60137b58ba38305001901f1010503f4010a01ec0102a5fe9feb05000501e70101b3d2829501b0b2938d0188859dbd0180a8a68f7dff9ff756c992e151d3e9db20003901cb012f01001b01cb011da2010d0406110f0110070402020908020803020105040701160547b7b7c492ef0aaf278d09860ea4d7f483e306bf9ca98dad04e1c7fc81a1029589b8af8f01a69fa1e989578aa4809727cabef4b917dff2c5ef07f5a697a507b8a4ceab07829a8ae902bdb6efb902abb3aea301bebac2ef7dff9ff73fbe96a51ceddbcb11a89dad08c6fa81048fd69d02aacfe969c4b963c5a31f97af1ecf9712dae908c0c7068feb02eaed01d5e369cf33eb1ce7210aaf01b200190288010ed101040000230f06023015050e06041802020801070401120000000a0e011d031801181805130b0a020101102d000a038f010601dd0118b5f3b0c0db0ed3c59d8d9d0abbd682c0a712000c01cb0103bec7abc08d06000601c501028bf7cda6bb06000601bf0179e4f4cbd505000501ba0138eae9cdfd05001901b50106f1fadfc105004c01b0012801001b01b0011bab010dd90249a1da91c2910ad127af098606d4c2b091d304f19789d9df029c969085f101aac0bce9f759a7ef8ce928cca6eec718ade48f91088fa1afdb07d0d7dad507999be89702c5c7f3c702b389a2dd01c3ab92917dff9ff7418eb0db1dccadb511e181d308e380ff049d98e302b2a3976c9ec7668bdd1ffdd11ecf971398970cb0a106b2dd02f49301dfa56ffd35951ce7200ad10a9709cd0983038101e701a5694d372321150f0b07050301130dd5010301b400130101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1303,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 240 0x10e90200052101db022522012b052d030307040303010f000501c80110d90200052901cb0100050601bf0100052301ab0219010429010d0d170115031803010c060102120510a90203000010991e00052001930201050501090c15040318482f01070d0421101205020000108d1b000506018b0100050601850201000010830700050601f70100050601e90100053a01e3020e11140517010a0e1503230c01030d0910050fe11600051901dd0271062a060d230e0b1503100701010e050fdb020300000fc91a00050601c7020100000fb7020608170919180219301001020202010110050fb502031e00430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1303,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block11 (.nil))
      36 240 0x12e3026b0a270c250a01041416020903090202100512df1700051901d702052f0f0a0f020601180a240101010e0512d50203000012cd1a00050601c901000506019b01000506019302010000128f0700051c01fd020e0a18182e02080c1f06020605030e1100056a01e70100052501e5020c0d1811010618150201230b0209010603040101140511e11a00052101d30100052101c50270030518181103190315031805070c01100511c30203000011bb1c00050601b30100051e01a902190205293004021603180909040101011005020000118d0201000011831f00050601fd0201000010fb02010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1303,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block12 (.nil))
      36 282 0x15a7020100001583020e0c021c08351f16130205010c051581021017197816190d01140904030c0514ff2a00054501f102080501180c24111806190a0602030301100514ef1600054b01e5020d0a280a012d1803100818010c0514e3021c182207010307121901090c03010e0514e10205000014d32b00052101bd0239080928010601370207010103010102100514b90203000014b11c000506019b0201000014910700052101ed020102040b0d0c2411071808100b0b0201100513eb1600053d01e30100050601d50100050601cf0100050601c50100050601b70100050601b30201000013a5020c0113010417011c111b220c01020e0513a302030000138d0234130230040714180306030408010e05023200450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block13 (.nil))
      36 442 0x19990202030202080e01011818112c0b021004020112051995020c07010501181106011818040e0203011a070f01140504000018d13500050601bf0100052e01b5020404090106182a1c0108101902170e0518b1023132141f0207010502080a0518af0205000018a10201000018870201000017e3022f07020d0b0612151308181305010e0517e1026b07180618181601010e0307210107060101120517dd5f00053201d1020e020604021602172a18072805010102100517cf0216041305170212050217161b020709030301120517cb0205000017c702060c02040c050317012f010f091c05070801120517c30203000017af5000053e01fd02160402180e220a0b0101012f030e06010101120516fb1800051b01d70210091f1106191107180e0a0902090302100516d10203000016cf1c00050601bf0100050601b90201000016a902502c030115010207110303030b050e05020000169302040e6004010118061202110401010e0516910203000015e90208050b0a190d2519180214030c0515e7021102031a172b1d0e0506090e01010e0515e50205000015c1020f02071204020a1a243009010d020e0515bd02037500450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block10 (.cons rankEight1155Head1229component_11Block9 (.cons rankEight1155Head1229component_11Block14 (.nil))))
      21 1991 0x80c8201e0cbeaf2b8df4aeecea692f50c00060c880142ae9784eaf90600060c8801168fb2aca3d30e89908985df06b2d8e199f104d8b08381f50290f2f5ddfb01a3dec6d1fd50f2e7d59126fe90e8ed168884fff93300050c870107adacaad30500060c8201a6f1e29f0400050c820176ebaced0400560c8201d50100050fa401ed020200080bff01e2d3e3d389fb4bc6cbf183a90c00060c850142fc95bea2bd0600060c850116a9b1ea8bbf0e99d4e2eafb0c000701d401ddf1cbcea90293b3d0f58701a59efdacd151d1f0dfb527abf9a38116a1fbebbd2000050c840107b5fecebf0500060bff01a9cca9bb04005f0bff01ec010200001ddd020800080bfc01e2ffe2b8c2954bd5a0e896870c00060c82014389959d96b30600060c820116addcb4b2910e9cb5c791950c000701d101dee797db870293e98ae3c901a5bf86bbdf51e1dcf6bb27b3cad7af16a6a4fdb32000050c810107b7b6ff910500060bfc01aa868ad504005f0bfc01dc010200000500080bff01e483dee8eae34c819fcdcea10c00060c850143b094b9f2950600060c850116badc93a6870ea4d7f483e30c000701d101e1c7fc81a1029589b8af8f01a69fa1e9895291a1bbcd27cabef4b916b3a0b3952000050c840107bbe091870500060bff01abb3aea304005f0bff01ab01000608da01d127af098601e9efcaa5a69d4dfac3b78cdf49a1da91c291458d9087a4eb18b5f3b0c0db1784b082b6f90ed3c59d8d9d30000701d401f19789d9df029c969085f101aac0bce9f7549ed0c3b328cca6eec716fcdbe3eb088fa1afdb07d49ecbf902c5c7f3c702b389a2dd01c3ab929139000501d4018eb0db1dccadb511e181d308e380ff049d98e302b2a3976c9ec7668bdd1ffdd11ecf971398970cb0a106b2dd02f49301dfa56ffd35951ce7260ad13b001a01d401b3010100001b8d02000ad727b5098601eaf3c6d5ceeb4ea6c29cc4f949cb85f1ff9745b48fa480cd18c3d7a5ffdd1791afe1aaef0edbe7c9ffeb3a000701d401f3f7edfff9029db6bdd1b701aba0d897a154ce9588c528e39b8bd11789d799cd0893ebe8dd07d8c7ddef02c6ffced102b4b6c6ab01c499af9739000501d401b38fdd1ddd879311eb84a508e7fad9049fca9502b3d0816cdbd166c5ab208fd71ecf9713a3810cb0a106b6ab02f5e501e0a36ffd35b31ce7260ad73b001901d4011b8c02000501d401e702000add27bb098601ebf7c385f7b94ed2c181fd9349f4b1d2bc9d45db8ec0dcaf18d1bb9bbedf179eafc09ee50ee489f6f2b909b9dee5c9cb04f6d8d2a693029ed6eb9cfd01ac80f3c4cb54fdd9cdd728fa8fa8db1796d2cfaf0898b6a1df07dcf0efe502c8b7a9db02b5e3e9f901c587cc9d7dff9ff741d7eedf1dede0f111f586f708ecf4b304a1fbc702b4fceb6d98db66fef920a1dd1ecf9713adeb0cb0a1068feb02f7b701d5e36ffd35d11ce7260add01b400190290011ae6010204000907d201cf020301300547011b07010903030c0f002607dc011ed502000a9b26f9098601ee8ee4dd9bad4fafcc9f898f4acbefb7fbe146add0ad9cdb18eecfe7fecb17b9f08f89c90ef5c9beb2ad06e3febfa2c304fcc394e68f02a1aa958bc101adccbfeda755e2a580a329aacc93f717b28a8bdb08a28f9dcb07e683aec902b8d2bfed6b000601d101bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108b6b9d50487dca102a68fdd67f8ed62859f1edb9b1ecf9712b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b44001901d1011ed401020000000aa72785098601f0a6cfdbcfc1508ceff3efeb4ba3c498ecc54780a7ee96e7198bec88a49717d5b7fa87cd0f878dd1e2c138000701d10182af9ba0eb02a3fe9883a501af98c1cee356c78ae6cf29db95dbf317cdc8e1e708abeadf9707ef98a0cd02bbc1f6812f000701d101a7c6e703000501d1018d97cd1cd7b9a3119aef9508c0ad89048cbf8502a8e9b168f38162f8bb1effa71ecf9712ccb108b9ff068feb02e8d52f000601d101c31ce7260aa706001a01d101eb01010000000aa92787098601f0d5a1c682ef509cb5ecd6a54bb292a8ffab478e8be3d5e91990dbb8aab917da83f6c7a30f8a83d4ffef37000701d40183abf1d5a502a4b6edeccb01afbac1f4ad56d7f18d8129e3a1fd9d17d2939ae908adb9ffb907f0dbdea302bbff94af2f000601d401bdcca5e904000501d40199b7a31cdd81ed119e9adb08c280a7048da4eb02a9a2ff6987af638bd51f85a91ecf9712cfff08bbd1068feb02e99b2f000601d401cd1ce7260aa906001a01d401db010100001dab02000aaf278d098601f1e197859cf950cb87d789d34bddfcd9b7dd47b7b7c492ef199fa9c8bd9f17e7e7ec86a50f92e5ded7f90a82caae84b10586a1f4f2d302a5e0efa8bd01b0a0c2e58b578aa4809729fbc6e19b17dff2c5ef08b2a7e09f07f5a697a502bdb6efb902b7d8839101bebac2ef7dff9ff73fbe96a51ceddbcb11a89dad08c6fa81048fd69d02aacfe969c4b963c5a31f97af1ecf9712dae908c0c7068feb02eaed01d5e369cf33eb1ce7260aaf0a9709cd0983038101e701a5694d372321150f0b07050301131daa010200001bb3020a1c0618043e061a0b08010101010e050200001b8b020b03030e110a261106171c0c0a010e051b87021d01052c05180e0802300c0101030104020112051b85020500001ae5020100001ab50201000019cd020107010201011a0e09031004025c1c2e0e020404020116050202c700270101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2314 0x10c302000ea72b83098613d7add0e28108f994def2af06c7e4c5cbab02fddc9fd0e501e58492fda377fc89f8bd36c484c2b320dc82db850af480f3d70a9ff9e29909d7ac98b103b5a8cbb3039d8eddbb01bbb5fbdf77a2abeb3b828dad5d000502db0184f3fd03000d01b20191b2b361cbd12b83a71ec99512b8a30bddff0692e102e3df01d6c91b000601af01210ea703001a01af01c20100060cf101b72b93098613edafc8d4f1098395cfc9bf06cf8fedc6fb0381879ac39501e784a9c1f37982a1f7ed378183e5832180cf89b50b809aade70aabb59a8909e296b5a103b991de8303a0dce78b01bd87ccef71d3bf833bc48e57000608e6019e9ba503000d01a90192d58356d1e72bb3b712ccf30cb0a1069911000502df01d8b902000801ac01b701001a01ac01ad01000608e901c52ba10986098bf6b295dd06d5c5e0c3910383fce6879f01e8e4bd9df979f7d6f7a737b6b393a921a0d1f1ff0b8af0d0d50ab5b99afb09ebd3aec303bcbddea903a3f18fc101bebf83ed799cbcd13bfdeff752000510c901a8d1e703000d01b30193e3a961cbd12bddc51ec99512def90cb0a1069fd315000501b3018b01000801b301c501001a01b3019b01000808e901109502000ecb2ba70986098fd6dcb6b306d8a5ffc1bf03859cf4929101e9c4c5d7d77aa9fff78937cda2f0a721aeaec3b10b8fba96bb0ab9dfbff509efdb99ad03bdf595a703a59eb38f01bf8dd2a372f182a73c96d0b957000501d401b4dbe103000e01d401a0a761cbd12befcb1ec99512e6d70e000a01d401dae502000801d401cb01001a01d4019401020000110202020f150b021701130401181819100000001036170641030b0509010a24000b04b601cf2bab0986099296f8cc9706da90e9c0b3038687d2eedd01ea84cba8eb7acbc5f6f537dcc2d8fb21b7c1cefd0b92c0c4ff0abcceadf109f2b5e0c903beefb9fb03a691f5c301bfc286c77390c2fb3ca790e552000501af01b99bed03000e01af01c8fb61cbd12bfbcf1ec99512ebeb0e000b01af01a101000801af01cf01001a01af018f01010000108d02000ed12bad09860993b786d78906db869ebfed0386bd829d8301eaa4ce91b57adca8f6eb37e492cda521bc8b94e30b9483dca10abe85e4ef09f3e3849703bfaccca503a6cbd6dd01bfdca0d973a0a3a53cafb0fb5c000501af01bbbbf303000d01af0194dda561cbd12c81d11ec99512eeb50f000b01af01bf01000801af01d101001a01af018c01020000108902000ed52bb109860995f7a2eced06dcf188bee10387a7e0f9cf01eae4d3e2c97afdeef6d737f3b2b5f921c59ea0af0b978a8ae50ac0f4d2eb09f6bdcbb303c0a6f0f903a7bf999101c090d4fd73bfe3f93cbff1a75c000501d801bffbff03000e01d80185f961cbd12c8dd51ec99512f3c90e000a01d801dbfb02000801d801d501001a01d801880102000014060c0c2321012e05020a0304060e0000000a010517011813040c0d350d010302011028000a0bdc010ed72bb30986099797b0f7df06dde6bdbe9b0387dd90a7f501eb84d6cb937b8ed1f6cd37fb82aaa321c9e7e6950b98cda2870ac2ac89e909f7eaef8103c0e483a303a7f8faab01c0aaef8f73cfc4a34f000901ac01c29c8503000e01ac019aa361cbd12c93d71ec99512f6930e000a01ac01dc9902000801ac01d701001901ac01108501010000000ee12bbd0986099db7f7ae9906e2b1c6bbbd0389e7fd8fb301eca4e4d6857be2c0f69b38a191eff521e0d7c3930ba09d96b10ac9c19cdf09fecda18703c395def503aa99e0ad01c1adf1e9749ea5f556000901ad01cdbca303000d01ad0195fff561cbd12cb1e11ec9951383850f000a01ad01ddaf02000601ad01200ee103001a01ad01f9010009059c01ed02000eed2bc9098606e7f284b899038ca899a59701ede4f5c9c17cc792f5df38cef1a9f121fc90e5f70ba9b0a1fd0ad28de6d30a86dcf6db03c684ccf103acf4a7c901c2cb8ed574fce7f14c000901a601dafcc703000d01a60196f9f161cbd12cd5ed1ec9951392c10f000a01a601dee302000801a601ed01001a01a601ec01000502cf010ef32bcf098606ead2a3b6c7038dc8a7b08901eec4fe839f7cf9bbf5c138e5e186ef2289edb7a90badf9e7e30ad6b48bcd0a8ae4e1c503c7bc83ef03aea1cb9701c399dd8b75ac88ef49000901a901e1dcd903000e01a901b6ef61cbd12ce7f31ec995139a9f0e000a01a901dfbd02000801a901f301001a01a901e5010100000fdf02000ef92bd5098606edb2c2b4f5038ee8b5bafb01efa586bcfd7dabe4f5a338fcd0e3ed2297ca88db0bb2c3adc90adadab0c70a8eecccaf03c8f3baed03afceeee501c3e8abc175dba9ed52000901a001e8bceb03000d01a00197f3ed61cbd12cf9f91ec99513a1fd0f000a01a001e09702000601a0011f0ef903001a01a001de0100050581010f8b2be709860392c8dfdbd101f1c59fea977ec2dff4c939c19ffae722c0dffcf10bc09ffefb0ae7cd9fb50a9b848ced03cd99dfe703b3d6d9cf01c5d496e376e98ce743000901a701fcdda108b1bffb07000a01a701aae761cbd12db08b1ec99513b9970cb0a111000801a701a501000801a7018b01001a01a701cb01010000010700810fc902000f8d2be909860392fe8f89f701f1e5a2d2e17ed3c2f4bf39c8efef9122c5a9c2d70bc1e3969d0ae984d6b30a9cb1b0bb03cdd6f29103b490bae901c5eeb0f576f8ed91500008019d0110fefda708b2b9f7080009019d0199bf9161cbd12db68d1ec99513bbe10cb1d5120007019d01e2c3020006019d011e0f8d03001a019d01c8010005019d01b902000f9d2bf9098601f3e5b997b17fd9daf3ef3a85ef91e122e9f5f1870bcdfcd0ad0af4c08ea3280007019d01c084e1030007019d01c0828577f6efe1070009019d0190fdd708bbaca707000a019d01e1e161cbd12de69d1ec99513d0b10994b9110011019d019d01001a019d01b8010200000fb702000f9f2bfb098601f485bbfffb7feabdf3e53a8dbf868b22eebfb6ed0bcfbfe7cf0af5f7c5a106f0cdbbf303d1fd978b02a5c4bed101c7da9c975d9984cf3adabfdd1ad7d79311939ddd08bcbacd03e7fa9502a4e2f3019af68b61cbd12dec9f1ec99513d2fb0995d3068ed102e3df01d5b96fe732e91ebf1d0f9f0a9509cd0983038101e701a5694d372321150f0b07050301130fb6010201a000370101000100
      (by decide) ⟨915, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block16 (.nil))
      32 2401 0x129302000da329ff09861eb89c8bad9312a1ddd3cea508a6cdbda3cb068b9f9befb702e299e9e19901d4c2d9878f6fa983fdd132cceac4df1eae8cdcb90a8faef49309c1afb59d08fdffea950395e591df02ffaace8701e5fffbd16ed5e1f73adabfdd20eddae767001101b50186f4df56d1e727f6a317fa950cb0a1068ed103b68315000b0aa401a301001901b801129202000602f301ad2a8909861ecf93b89fbd12afbeeec68b08acee83da85068feaa4ecd902e4a4d6c8d701d5e2e792816ffcf2fd9f32f2fa8ab11ec4fcb9b70a96fee8bd09c8c4c8930984e29c9b039896edb10381cbb48901e7ad9f9f6fa992993adabfdd2186bba91081b465000e14ad0187dab161cbd12894ad09000601bb010af9f503001101bb01ad01001a01bb01ff01000504ab01eb02000db92a9509861eead5ee8f8912c080a8bc9f08b4aed89bb10695aae2e9b502e6e4f2debb01d7a2f885bd70e1c4fce333a0d9c4ad1ee0b5dc9b0aa091f48909d1919287098cf1f1ef039b85dbad0384a5fba501b094de81708d98f53adc9fab62000501b80181f1a303000e01b801d4ad61cbd128b8b908000701b80183e102001101b801b901001a01b801ea01000608e601bb2a9709861eefa0f78cab12c2e0c7bacd08b5cee6a6a30696a097e8ef02e79aa28ce101d7c2faee8770f2a7fcd933a8a9b8d71ee4ffa2810aa1d58bab09d2c8c985098e9f95bd039bc2edd70384dfdcbf01b0aef893709defaf3ae4fdb15e000501b80184a29903000d01b80188e8d761cbd128bebb09000701b80185b302001101b801bb01001a01b801e701000608e001c52aa109861f8698a3fed512d0c1e2b2b308bbefacdcdd069aeba0e69102e9a58ef49f01d8e388f8f971c696fca733ceb8fea91efbeefeff0aa9a4ffd509d9dddbfb099581c7c3039df4c9a9038780c2c101b1b1faed70f19fd13b90d3cf5e000501bb019096e703000d01bb0189cea961cbd128dcc509000701bb018dcd02001101bb01c501001a01bb01d501000508da01c902000dcd2aa909861f98c4c7f3dd12dbc2deabeb08c0efe588a5069ec0f4e3f902eafaccadb701d9e3949ba17289a2fbff33ecf8cfd11f8e9596970aafb1dcdd09dfbbb7f3099ab6d5fb039fe992d10388e7c7a901b29ae3b571b3f9b93bb3cbe762000501d10199dabf03000e01d1019fd161cbd128f4cd08000701d101949502001101d101cd01001a01d101c8010200001a23251203010118140b060207040e1400070bc80111bf02000dd32aaf09861fa6a5e2ebc312e3e3bba6f508c4d08fa8fb06a1a193e2a702ec9adab8a901dac39cd4ff72bbcbfbe13483e8accf1f9bf1e7c90ab3fba2c309e3e1dced099ebec0e503a1a0c9cf038a94eaf701b2e9b1eb71e5fce73bcde5f963000501b501a0eda103000d01b5018adccf61cbd12986d309000701b501998b02000f01b501220dd303001a01b501be01000501b501b502000dd92ab5098612ec8498a1ff08c8b0b9c9d106a481b2e0d502edbae8c39b01dba3a58edd72edf4fbc3349ad889cd1fa9ceb8fb0ab8c4e8a909e88881e709a2c6abcf03a2d880cd038bc28ec501b3b880a1729880953be8808b5c000501b501a8808303000e01b50199cd61cbd12998d908000701b5019e8102001101b501d901001a01b501b40102000011ab02000ddf2abb098612f4a4f59d8908cc90e3eaa706a6e1d1df8302eedaf6ce8d01dc83adc8bb73a09dfba534b1c7e6cb1fb7ab8aad0abd8eae8f09ecaea6e109a6ce96b903a48fb7cb038cefb29301b486ced772ca83c33c829a9d62000501b201af92e503000d01b2018bd6cb61cbd129aadf09000701b201a2f702001101b201df01001a01b201aa010006049901f12acd0986138d878c8ea708d7b1e2cca906af82aeda8d02f2bba0eee301dea3c6f5d574b798facb34f696fdc51fe0c0fec30acaeaffc109f9a195cf09b2e5d6f703a8b5dcc50390f79cfd01b5f2b9f973e08dcd54000901b201c4cb8b03000e01b2018dc561cbd129e0f108000701b201b1d902001101b201f101001a01b2018f0100050499010df72ad309861395a7e989b108db928cecff06b1e2cdd8bb02f3dbaef9d501df83cfafb374e9c1faad358d86dac31fee9dcff50acfb4c5a709fdc7bac909b6edc1e103a9ed93c30392a4c0cb01b6c188af749290fb55000901b501cbdded03000e01b501cac361cbd129f2f708000701b501b6cf02001101b501f701001a01b5018501010000118102000dfb2ad70986139ae8a7868d08ddd2a982e306b3cdb7d7af02f4c68dd6a101dfc3d580c7758b87fa99359ca6c3971ff7b0dbc10ad2baf3eb0a80b6a8c509b9c888fd03aae7b89703939882ff01b6f5bcd374b3bdef5e000901b201d0bfd903000d01b2018df39761cbd129fefb09000701b201b9f302001101b201fb01001901b201118002000505f3010dfd2ad90986139dc8c684bb08def2b78dd506b4c2ecd6e902f4fbbd84c701dfe3d7e991759beafa8f35a3f6b7c11ffbfaa1a70ad3fe8b8d0a81eddfc309baf5accb03aba4cac10393d1e49901b78fd6e574c494a955000901b201d2f0cf03000d01b2018e87c161cbd12a84fd09000701b201bbc502001001b2010dfd02001a01b201fd01010000000e892ae5098613ae89fffacf08e6b38bcf8106ba83aad3c502f7bbd99aab01e1a3e8dccd7680bcf9d335d1d5f1bd2097b3c48b0add9196d90a8abaa9b709c385829f03ae93b8bd0396acabb501b8acf3d175a89b855b000901da01e1969303000e01da0181bd61cbd12aa98908000701da01c5b102001101da018901001a01da01eb010100001b041d18180f0318060a090508040c0110000000131d05122821260305030a24000a02ee010e932aef098613bbeb9af2b508ecd3d285bb06beceb3d0e702f9c6c681e901e2c3f6e7bf76d4abf9a135f7e5b78f20aea3a1890ae4e18b830a91cfbcad09c9e7b4a503b0c5948f0398cd91b701b9aff6ab75fbcba73adabfdd59000501b501ed8ae103000d01b5018fe78f61cbd12ac7931ec99512abf30bcdcb068ed115000501b501b901000801b5019301001a01b501dd0101000010cd02000e9f2afb098613ccacd4e8c908f494a6c6e706c48ef1cdc302fc86e297cd01e48487dafb77b8fdf8e536a5c4f18b20c9dcc3ed0aedf496cf0a9a9c86a109d1f789f903b3b4828b039ba7d8d301bacd939776dfd2833ae18cd51ad7d79310fbb0a508b1bffb03e7fa9502a4e2f30190e18b61cbd12aeb9f1ec99512adfb0bd7b7068fa902e3df01d5d16fe732e91ebf210e9f0a9509cd0983038101e701a5694d372321150f0b070503011310cc010201b8003d0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block17 (.nil))
      26 2122 0x1070081000cc729a309861ce59eeeaaf711a392c299e107ed88b5aecf05e1869688cb02cf82e78fc501c981d7bcc369a5ba819d2fee8eddd31cdbd5d1e509c99cc5f708ffb9d3f908bfdd849102ffe8c6d302eac9d6db01e6a590e57de6bf5f00060aa601fb87f103000a01ba01849f02000501ba01cdd371a4d525e1c71ec99516d4910e000801ba01a701000b01ba01c701001a01ba01d70101000013d302000cc929a509861ce9e9f7a89911a5f2e1988f07eea8c3b9c105e1fbcb888502cfb896bdeb01c9a1daa58d69b69d81932ff5ded1fd1ce09f97cb09cadfdd990980f18af708c18aa7df0380a5d8fd02eb83b7f501e6c9e8cb60000901ba0180a7ff03000801ba0104fee9f102a4e2f37fe1fd71b6db25e7c91ec99516d7df17000701bb019ee902000b01bb01c901001a01bb01d201000501bb01c902000ccd29a909861cf38089a2dd11abb39f94eb07f0e8dfcfa505e3e6b586f902d0a2f59ab701c9e1dff6a169d7e380ff3084febad11ce9b2a39709cde68bdd0983dff8f308c3e4eefb03819ffdd102ebf6faa901e79398975a000901bb018ae89b03000901bb0180b59503000601bb018ad171dae725f3cd1ec99516defb0e000701bb019fed02000b01bb01cd01001a01bb01c80102000013bb02000cd329af09861d80e1a49ac311b3d3fc8ff507f4c989effb05e6c6d485a702d1c383a5a901cac1e8afff6a8a8c80e1309bee97cf1cf78ef4c909d2afd1c30988869ded08c7ecd9e50382d7b4cf02eda49df701e8819fc960000901b8019ac8c503000901b80182e68b03000601b801c7cf7290f92685d31ec99516e9e50e000801b801b301000b01b801d301001a01b801ba0100050df3010cd529b109861d85acad97e511b6b49b8ea307f5e997faed05e7bc8984e102d1f8b2d3cf01cae1eb98c96a9aef80d730a3be8bf91cfbd8baaf09d3f2e8e50989bdd4eb08c999fdb3038394c6f902edddff9101e8a5f7af57000901d2019fe8d303000901d20183cbdd03000501d20180dbf972a2ff268bd51ec99516edb30f000701d201a1f502000b01d201d501001a01d201b501010000201218080220030201120613050c0c011016000b04c901db29b709861d938dc88fcb11bed4f889ad07f9c9c29bc305ea9ca8838f02d398c0dec101cbc1f3d2a76acd9880b930baade8f71d89b58be109d8bcaecb098de3f9e508cda1e89d0384cbfdf702ef8ba2df01e993fee17de6bf59000502ed0121afc8fd04000801b8010585fcd304000601b80198f772d991269ddb1ec99516f89d0e000701b501a3bb02000901b501220cdb03001a01b501a701000601b501e529c109861daa84f581f511ccb693819307ffea88d1fd05eee7b180b102d5a3adc5ff01cce281dd996ba187808730e0bdaec91da0a4e8df09e08ca2f50994f98cdb08d4849aa30386fdd9c902f1ac88e101ddcdd2876ad0e9f13adabfdd1fd49e8162001101b50181fec956d1e726bbe5178aa30c000701b501a68502000b01b501e501001901b501139101010000000cf929d509861dd7f3cee6c911e7f8c8f0df088cab95bef105f7fdc2faf502d9b98794fb01cfa29df2fd6cc8e4ffa331acdcb9ed1dce84a2db09efac8bc909a3a3b2c708e1c8feaf038be190ed02f5edd4e501e0a899a36bf7cab562000501dc0185df8503001101dc0183c9ed56d1e726f7f917aeaf0c000701dc01ab9902000b01dc01f901001a01dc01e501010000540a09050b080202012a060210070e000000018a1e18100830061002010a23000a04eb010cff29db09861de5d4e9deaf11f099a5ebe908908bbfdfc705fadde1f9a302dad9959fed01d082a6acdb6cfb8dff8531c3cc96eb1ddbe0f48d09f3f5d1af09a7c9d7c108e5d0e999038d98c7eb02f79af8b301e19095856ca9cde35b000501b80194cc9303001201b80186eb56d1e72789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801d901000504eb01d102000d8329df09861deeeafbd8f311f5d9e3e8c50892cbdbf5ab05fcc8cbf89702dbc3f3fcb901d0c2abfdef6d9cd3fef131d2ebffbf1de4f3ffd909f6fbfff309aab8c5bd08e8abb0b5038e92ecbf02f88ebae701e1d5bcf16ccafad75e000501d2019ebfc703001201d201afbf56d1e727968317c0b50b000701d201ade302000b01d2018301001a01d201d001020000091412050127020204010612180501060b021218000701e20112cd02000d8529e109861df3b684d69511f8ba82e6f30893ebea809d05fdbe80f7d102dbf9a3aadf01d0e2aee6b96dadb6fee731dabbf3e91de9bdc5bf09f8bf979509abeffcbb08e9d8d483038ecffee902f8c89c8101e1f890e76cdbd1915f000501e101a3b9a103001101e10184c3e956d1e7279c8517c4830c000701e101aea502000b01e1018501001a01e101cc01020000330108180c1f04310301020f03010e000000160318021e120e0702011812010515041028000a02f4010d9d29f909861eaabaf0b5ad1299bcf6d39b08a2ed9382f50688befcf18902e0f9dbd6a701d3e2d0cdb16ef6dafdef32b5fae7e11ea0b08b870a8ae5aead09bd8990a308f9f7ffab0394addae102fdfdaab901e597ffef6ea3dec95b000501b801deedd903001201b801b7e156d1e727e49d17efab0b000701b801b4bd02000b01b8019d01001a01b8019d01010000129702000da129fd09861eb3d182aff1129efdb4cff708a5adaf98d9068aa9e6effd02e1e4bab2f301d4a2d69ec56f98a0fddb32c59ad0b51ea9c396d30a8debdcf109bff7fe9f08fcd2c6c70395a7ffb502fef0eced01e5dda7db6ec58bbd3adabfdd20e8e18d1081b4a508b1bffb03e7fa9502a4e2f30186e0b556d1e727f0a117f6c70cb0a1068ed103b5c101d5b96fe732e91ebf210da10a9509cd0983038101e701a5694d372321150f0b07050301131296010201bb002f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block18 (.nil))
      26 2138 0xbf328cf09861ba4cdf59de310afc8acded50bd8eac4c3cf07b8c3e5e59b05bac2e49fc702bdc1a1f78901bec0e1949f63e4fc84c12dadf2c7ef1b9bc4dea9098996f4e308c3a1cecd0886efacc502ebe0c4ef02d7cfe49701daa0a9a95e000901eb0188e3ad03000901eb01dcd7ab02a4e2f378f7ef6baed923e4f31ec99515bcc516000701eb01a0b902000601eb01bf1ebf230bf306001a01eb01c50101000036180909182b03020c0c230201051300060b96011b01020615030b1b01091815031815041011000a118e010bfb28d709861bb6fa9992eb10bac9a8d88d0be0d8f8bef707bdc49e90e305be98b89daf02bf96dfb0a101bfc0ecb6c764a88884992dccb299971badeaf5c1098fa3d1eb08c8ffaac5088ca4bafd02edd58e9702d9b6e8ff01dbb388c15d000901c0019f81a503000901c001dfedf302a4e2f379c9976bf6f123fcfb1ec99515cafd16000701c001a2d102000501c0013be71ebf230bfb07001a01c001ab01010000158702000c8728e309861bd2bccf82b710cb8ae2cea10becbec6b7f307c584f2d28f05c3d8f69a8b02c1d6fbc68501c180fdaa83658cda83dd2dfa91d3931bc9a498a50998b6ddb708d1cbf4b90894b490d102f0c3fc9302dc91b09b01dd8f97a566000901d801c0ae9903000901d801e4cfdf02a4e2f37ac3936ce39524a1871ec99515e0d116000701d801a5f502000601d801a31ebf230c8706001901d801158601020000081810080414481c130118120804100310170008039601f502000c8d28e909861be09de9fa9d10d3abbfc9ab0bf2b1adb4b107c8e59cf2e505c6b99598b902c2f789d0f701c1e185e3e165bf8383bf2e9181b0911bd780e9d7099d80a39d08d5f299b30898bbfbbb02f1fbb39102ddbed3e901ddfd9ed760000901c001d184d303000901c001e780d503000501c00180916d99a724b38d1ec99515ebbb0e000701c001a7c702000601c001c11ebf230c8d06001a01c001f4010005039601e902000c9128ed09861be9b3fbf4e110d8ebfdc6870bf6a8c7b28507cba5b988c905c8a3ff97ad02c3e1e8adc301c2a18bb4f565e0c983ab2ea0a198e51be093f5a309a086d1e108d8e187af089b96c2d702f2f5d7e502deb2969d01dec6cea360000901d601dc93cf03000901d601e8cbf903000501d601a8e56dbdb324bf911ec99515f2d70e000701d601a8d302000601d601d51ebf230c9106001a01d601e80102000018080118061c0d0118180202080d0e14000704e50114d702000c9728f309861bf79596ecc710e18cdac1910bfc9baeaec307cf85e3a99f05cb849e95db02c581f6b8b501c38193eed36692f2838d2eb790f5e31bedf0c6d509a4d097c708dd87aca9089f9eadc102f4ad8ee302dfdfb9eb01dfb4d5d561000801c00121ecea8904000901c001eafcef02a4e2f37be5e36df3c524d1971ec99515fdc116000701c001aaa502000501c0013cf31ebf230c9707001a01c001d60102000014c102000c9f28fb09861c89c1bae1cf10ec8dd6bac90c8489e2a9eb07d4869bd4e705ced9f293c302c6d7b3f1cd01c4819f90fb66d5fe82e52ed5d0c78b1c8096dded09aadcf4cf08e2e588a108a4d3bbf902f6a1d88b02e1c6bed301e0c7b4ed66000901bd0183888103000901bd01ee93b703000501bd01b78b6ebbdd24e99f1ec995168bf90e000701bd01acbd02000601bd019b1ebf230c9f06001a01bd01c001000507dc010ca328ff09861c92d7ccdc9310f1ce94b7a50c8880fca7bf07d6c6b7eacb05d0c4dc92b702c7c292ce9901c4c1a4e28f66f7c482d12ee4f0afdf1c89a9e9b909ade3a39308e5d3f69d08a7ae839502f79bfcdf02e2ba818701e190e4b95d000901eb018e96fd03000901eb01efdedb02a4e2f37cdfdf6edfe924f5a31ec99516939516000701eb01adc902000601eb01af1ebf230ca306001a01eb01b50101000008120b0d1701210e0d0b011b020e050110000000093d013403100719060d01050c26000705fc01010700810000000cab298709861ca583f0d19b10fccf90b0dd0c8fefb0a2e707dbc6f0969305d49ab0909f02c997d087b101c5c1b084b767bad082a92f83b081871c9bd080d109b3f0809b08ebb1d29508ace391cd02f990c68702e4a185ef01e2a3c3d164000802fa0122a4b4f504000901c001f2f5a303000501c001b1876fa881258dab1ec99516a1cd0e000701c001afe102000601c001d71ebf230cab06001a01c0019f01010000149502000caf298b09861cae9a82cbdf11828fceadb90c93e6caa0bb07de878cabf705d6859a8f9302ca82aee3fd01c681b5d5cb67dc9682952f92cfe9db1ca4e38c9d09b6f6aedf08eea0c09108afbdd8e902fa8aeadb02e594c8a301e2ecf39d678ecbd36a000501ba01bc86c903000901ba01f4c0c702a4e2f37dd9db6fcc8d2599af1ec99516a8e916000701ba01b0ed02000501ba013deb1ebf230caf07001901ba01149402000501ba01f102000cbd299909861ccea7c1b8cd1195b1a7a1fb07e6e7eef89505dcbb8d8ba902ccf7faa88701c7e1c9b1d168d1cb81cf2fc7ff98811cc4e5f4e709c1ccd1cd08f8a4c18308b8fad28b02fdb6eb8102e8a8f0d901e4edd9e75a000901ba01e0e7ab03000901ba01fa888502a4e2f37ee88170cab725c3bd1ec99516c28b16000701ba01b4d702000601ba01b11ebf220cbd06001a01ba01f00102000013e702000cc1299d09861cd7bdd3b391119af1e59ed707e9a88b8df905dea5f78a9d02cde2d984d301c8a1cf82e568f39181bb2fd79f80d51ccdf980b309c4d3809108fb93aeff08bbd599a702feb18fd502e99cb38d01e5b789b37de6bfb53adabfdd20eba7c71081b4a508b1bffb04fbd3a902a4e2f37f90d570eec325cfc11ec99516c9a70cb0a1068ed103b5e301d5b96fe73ec51ebf220cc10a9509cd0983038101e701a5694d372321150f0b070503011313e6010201bd00310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block19 (.nil))
      24 2528 0x1000601d90119ffbfb2809b0fccbfd199dd0b9288f0ede7078bbfeadd930599bff0b39f03dbadd0a4cd24000601b501029d9bb095fb06000601af010181d2a1c49506000501a9013cbffecabd05006501a401270bab03001a03bd01d5010bf3024dfebe9680d10bab2887098602aebff8f4b101b5bffbdfb75f899087a92b9bb5ec8719f6ed8dd108d2a4af9b088fd6939507d691aacd02dac7b18702c7b0b8ef01cff7d0d14a000503b701a7f09b1fc0d5f512f3cd9309ada2c504c08ca302c6c3cd739c876cebef228cab1ec99514bacd2600070299018ce1020006029901d71ebf1e0bab06001a03b701ea010300000103060d023415011a2b030101010e14000908f50117cd02000400060283011a848abafdbd0fcf9ff0988b0b9484bdecd1078cdff8e885059ab5a5b2d903dc81bfa49b02aef5a8a2d7029dcdd995dd30000601d3010181e991a19306000501cd013ccad4edab05001901c8010503a0010a01c3010503a0010501be0101c4d9a99f05000606a60194ddaf95018cbfe6cd7de6bfb55ed2d89959b49eb1508785b9190039019e01300bad03001a038a01cc010be7024e8c9fb0f8b70bad2889098601b5dffec8815f99f3879f2ba385e0b119fbb6d3b708d3e7c6bd08918dca9307d7bece9b02db84c3b102c7ea9a8901d09ca8b744000501ec01b48dbd1fc69db312f6f88509aef5e304c0f1f502c6fd9b73b0b16cff892292ad1ec99514be9b26000701ec018da702000601ec01e11ebf1d0bad06001a038a01e6010403000708f4010601ed011a91ebd5f5a30fd7c0cd93950b99f7a4e98f0790c0a388db059d95c4b18703ddfd8ca38502b095b6adc9029ee4d4958330000601bd010182ade0b88d06000501b7013cead7d5f505001901b201050386010a01ad01050386010501a80101c5c1a5810500050386013d019e012b0bb303001a03d401b3010bdb024eb5c381dfe90bb3288f098601b6c08781df5fcc9c87812bb9f5bdaf1a8993a4e908d8b18ca30895b3ef8d07dbc6b98502dcbbfaaf02c997bdd701d18aafe97de6bfb545d8e5a31fd6f3ed1380f8db09b3efbd04c3a2eb02c8aa8573edaf6db8d722a4b31ec99514c9856f000702b6018ef902000502b60138ff1ebf1d0bb307001902b6010bd901030000000bbf289b09861aadae8be4ef0fe8828789a90ba5dcf2e28b079880f7ca8705a2d682ade303e1f4a6a0d902b2d5d2c3ad02a192ca93cf01b88097f59b0183b6fee68160b0ee86c53daadda7892be7d4f7ab1aa4ccc7cd08e1c497ef089e80b98107e3d68ed906f0cdbbf302dfaae8ab02cbf284f302a5c4bed101d2e6becd01c7919cc501b08fbf970196c99ab7018e9ecb9f7de6bfb55fe8e2a35ac281ab508785b946a294ef42b0b4973adabfdd3298b3bd2fb4eeb529f7bfe71ff8a0e11e9680b91e8ed28b1cb9a8d31ad7d7931994bff11394fa87128d99ef1081b4a50dd88e850cf792bd09bde2f104c884d702cb83d974e7ab6eabf322c8bf1ec99514ded90288000701e801929d02000601e801bb1ebf3e0bbf06001901e801178101010000120613180c020a74033f06050c13000a04ff01db02000bc928a509861ac4a5b8d7990ff5e3a2818f0bafc6f3dc9d079ea1be80c105a7a18bab8503e597d19edf02b4e0bfaaeb02a38e9792b901b9a0a6808d0184a9adb6f76184dd86932c8de4bcfd1abbbca4cb08e9948c9908a595cbf707eab8c0df02e1dcc3fd02ce92eaf501d49df5cb72000501cc01dfa7992094869713a5d0c109c6838704cc80f102cda3df75ccfd6f8bf522e6c91ec99514f0df26000701cc0194fb02000601cc01ed1ebf260bc906001a01cc01da0102000016d302000bcb28a709861ac8f0c1d4bb0ff8c3c0ffbd0bb1c2c0db87079fc1cc8bb305a896c0aabf03e5ebc09ead02b595eed99102a3c0c0929b01b9c0a8e8d76195c086892c95b4b1a71ac085eab108ead7a3bb08a6cd82f507ebe5e4ad02e299d6a702cecccc8f01d4c2cdb17de6bfb546ebc4bb2099cdd513a8fbb309c7d6a504cce6c302cdddad75e1a76f9f8f22eccb1ec99514f4ad019d000701cd0195c102000501cd0139f71ebf250bcb07001a01cd01d20102030008059c01cf28ab09861ad286d3ceff0ffe83fefc990bb5b9dad8db07a281e8a19705aa81aaa9b303e7939e9dc902b680cdb5dd02a4a59291df01ba80aeb9eb61b78685f52ca4d499fb1ac998f5fd08edddd1ff08a9bbf0f107eec0abc902e393fafb02cfc08ec301d58bfcfd68000501e00183feff20a4dcd113afd19709cafce104ceb1e702ced0c97689fb6fc5c322f8cf1ec99514fbc926000701e00196cd02000601e0018b1ebf250bcf06001a01e001c3010100000730180e0802181005040a10000901f20116bd02000bd128ad09861ad6d1dccca11080e49dfac70bb7b5a7d7c507a3a1f6ac8905aaf6dfa8ed03e7e78d9d9702b6b5fce48302a4d7bb91c101baa0b1a2b561c7e985eb2caca48ea51acde2bbe308efa0e9a108aaf3a7ef07efedcf9702e3d18da502cff9efdd01d5b0d4e37de6bfb547909ca120aaa48f13b2fc8909cccfff04cf97b902cf8a97769ea56fd8dd22fed11ec99514ff970198000701ef01979302000601ef01951ebf250bd106001a01ef01bc01020000132b02031c11030d030501030c000000062b03040e1a0a10200e0a010c22000a0582010bd528b109861adfe7eec6e51086a4dbf7a30bbbacc1d59907a5e292c1ed05ace1c9a7e103e98eeb9cb302b7a0dbc0cf02a5bc8d918501bae0b6f3c961e9af85d72cbbc3f6f91ad6f5c7af08f2a797e508ade295eb07f2c896b302e4cbb1f902d0edb29101d5fa84af61a099a16d000501c701b5b38b03000901c701d0e2dd02a4e2f376c6f9699fff238ad51ec9951586b316000701c701989f02000601c701a91ebf250bd506001a01c701ad010103000701e9010bdb28b709861aedc989becb108ec5b8f2ad0bc19fa8d1d707a9c2bce2c305afc1e8a68f03eb8ab89b9d02b8c0e9cbc101bbc0bfada7629bd885b92cd2b3d3f71ae4d298e108f6f0ddcb08b288bae507f6d0819d02e682e8f702d29ad5df01d6e88be161d29ccf67000501eb01c689c503000901eb01d393d303000501eb0183f769d691239cdb1ec99515919d0e000701eb0199f102000501eb013ac71ebf240bdb07001901eb01169701010000041404291719020d230e06060c0000003a3c131e090a050130010a21000701ce01010700810000000be728c309861b898bbfae97109f86f2e8c10bcd84f6cad307b18391a3ef05b582a6a2eb03ef81d298f102bb8185e1a501bd80d0a0e36380aa84fd2d80938df31b808bbbc5098083e99708bad584d907fedfd6f102e8f1d6f302d4f59cfb01d8c49ac562b6a3ab3adabfdd20e7b6b91081b4a508b1bffb04d7f5bf02a4e2f377fdf36ac2b523c0e71ec99515a6f10cb0a1068ed1039d9501d5b96fe73b831ebf240be70a9509cd0983038101e701a5694d372321150f0b070503011315ed010101c700270101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block20 (.nil))
      28 3535 0xf0f161a082518031a0e07020c0d000909df011bbb020004000601e70118b18d9dfba10ed0d4dee3c70ab9cee8a2c512000c01d50103bdefcdb69706000601cf01028bc2fba0c106000601c90179ccfdebef05000501c40138dfd4a9e705001901bf01050395010a01ba010509de010501b50101b89f94eb05003d01b0012a0ad103001a038b01ba010ddf024993a7d9f1e30ad127ad098606d39af0f38904f09c9fcbed029bdea5d18301aa9efcfdb55996a98aeb28c4a9f9a518a8ffc8e3088dd598a107cf97e8ef07999be89702c587f8a502b389a2dd01c384e1e356000501db0181cba11dc6c58f11ddc38908e380ff049caeb902b2a3976c89a5668bdd1ffdd11ec9951398970cb0a106b2dd02f49301dfa56fe735951ce7200ad13b001a038b01dd010400001b93020009000601dd0118beeeb8f3870ed8f5bbded10abfc1cf9f8312000c01cb0103bfeb9ab58106000601c501028cd9f69fe706000601bf017a91cd82e905000501ba0138ffd792b105001901b50105038b014c01b0012801001b01b0011b92010dcd0249bccbaad9950ad727b3098606d6fb9b93df04f2fcbeca9b029cfeb3dbf501aaff85b79359c8d28acd28db99d6a318b6dc9a9508929ede8707d3be8de9079da3d38102c6bfafa302b4b6c6ab01c3f2e99557000501db01a6a3871dd79bc911e7c3df08e7fad9049edfaf02b3d0816cc6a366c5ab208fd71ec99513a3810cb0a106b6ab02f5e501e0a36fe735b31ce7200ad73b001a038b01c9010400001aed020009000601dd0118cccfd3eaed0ee19698d9db0ac5b4b69bc112000c01cb0103c1e6e7b3eb06000601c501028df0f19f8d06000601bf017ad69c99e305000501ba01399fd9fafb05001901b5010503be014c01b001280add03001a048301ec010db90249e5eefbc0c70add27b9098606dadbc5b4b504f5dcddc8c9029e9ec1e6e701abdf8df0f159fafb8aaf28f289b3a118c4b8ebc70896e8a3ed07d7e4b2e307a1abbdeb02c7f6e6a102b5e3e9f901c4e0f0c7560005049401cafaed1de7f28311f1c4b508ecf4b304a190a502b4fceb6d83a166fef920a1dd1ec99513adeb26000702d301f7b702000602d301d11ce7200add06001a049401b6010400001005010413021b18131b02090c05040e0416000718012404141404171602010a0e18020a020901011213000c1dc8010602b30118defbf7dff50eec9794d3930acda2ea96e912000c02a10103c4b6a3b2a3060006029b01028fba959e950600060295017bb1db8ddb05000502900139cab386b3050019028b010509e0010a0286010509e0010502810101baf9dc8705000609e0018dae828d0185c4d40800051bce0159faaff154fd92c9508785b941fbeff53ea8c9ad3adabfdd2f8fabaf2cc1c6d729f7bfe71dfe8ffb1ca9dbc31ca2e6e91adac48134003101c1013801001b01c1011abb0106040201010310101007020f11070902020412054a9cf3e79fdf0ae527c1098606dfdbfddffd04f9b2b1c6b1029ff3ff9fff01acdf9993995abe878a872990c984c918d6df82df089cf580f507ddc28edb07a6e0cca302c9ebafc902b7caeee101c5f3cfdf7de6bfb541fbeff51dfe8ffb11feeffd08f3c1ab04a4a6ed02b6e3a36dd4c967cbe120b9e51ec99513bca30193000701ce01f9cf02000501ce0135f91ce7200ae507001901ce010d9d02000509c4010601d30119889fc8c7a70f84f9abc4b10adefb9f8ca312000c01c10103caa98aaee106000601bb010292ff869c8706000601b5017cffc8d2c905006a01b001260af703001a038601d3010cf9024b98ded9d5f50af727d3098606eafcfcc1ff0581d38ec1bb02a3d4a9c0d501aeffb2c0b35bd58289ad29d5989bc318fff4f6f508aad1d2a707eab4fdc907b2f88ce102ce91d4c302bbd2d9cb01c8bde5f57de6bfb542e9f7a71eb093a9129cf1ff0982aeb904abb9cf02bae9e16f8bc368f8cb20eff71ec99513dce10181000601d60102fec503000501d60136d31ebf200af707001a038001e901030000199f020009000601d801199f96f5b9d10f92dac6bc970ae8e5a086b506f19dc2f8b918000601c00103cdccb5ace706000601ba010294fad39af106000601b4017df1f7a3bf05000501af013adfeaeeb705006501aa012701001b01aa01199e010cd3024bddc4e0acf30b8127dd098605869e97bedd02a5df96a89301b09fc0cba55ca8f188fb29fba7e1951996e4d3f308b2a1c6d107f1ca90bf07b9dabee702d0c3b09502bdf3bfcd01c9f59cf351000503c601a789d11ecbf8df12adc8b9098acecf04afb5e902bd89e76ff19569d8cd218e811ec99513eee7260007028d0181a3020006028d01851ebf1f0b8106001a03c601cf010005108b0107008100040006029d0119bfa4b4a6bf0fa5fc9fb0d90af6c6bafe9b06f9fea5c4d718000602850103d297beaa8906000601ff010297daf2999f06000601f9017f9285aeb105000501f4013baac6e2b905001901ef010503c2010a01ea010503c2010501e50101c0d1beb505000603c20191d4a7870189ccbe08000506c4015cd8c7b357c7f9bb508785b943fcd6bf409b94e73adabfdd30c6e2ad1c003501b901330b8f03001a03a501d701020205010130050415020409020f000510a3014cbded9cf3bd0b8f27eb0986058cd48abaf302a8d4e1ec9d01b1ffd4a7ab5d9ea688b52ab0d78fbb19b6e7bcbd08bcf7e9bf07fbce91b107c397b88902d3efb0bb02c187e88301cbf683bd7de6bfb543fcd6bf1ef2ed9112c4f4d7099695a104b4fda702c09d8970ffbb6adf8321b88f1ec99514888976000701ec01858d02000601ec01cb1ebf1f0b8f06001a039601ab0100050396010601f10119c8bac6a1830fabbcddadb50afabdd4fbef06fcbec1dabb18000601d90103d3bf9ca9a506000601d3010298bfc498e306000601cd017fbfe4e8ad05000501c8013bbff3a89505001901c301050396010a01be01050396010501b90101c196e6a10500060ce5019288dbab04003d01aa012c0b9303001a038701c3010ca3024cd9afd2e3890b9327ef0986058ebef4b9e702a9bfc0c8e901b2bfd9f8bf5dbfec88a12abff6f88f19bffac88908bffe988307febcffad07c5f1ffa502d4e9d58f02c1fbaab701ccbfb38950000501dd019591831efdfc8d12cbcabb0999bbdd04b6c8cb02c190a571a88f6b85b721c4931ec995148fa526000801dd019901000601dd01df1ebf1f0b9306001a038701a1010300000006000601e20119cd85cf9ea50fae9cfcabe30afcb9a1fad906fddecfe5ad18000601ca0103d4938ba8f306000601c4010298f1ed98c506000601be017fd6d4c5ab05000501b9013bcac9cb8305001901b40106f0cdbb04000b01af0102a5c4be04004301aa01290b9503001a038101b9010c9f024ce790eddaef0b9527f10986058fb4a9b9a102a9f4eff78f01b2dfdce1895dd0cf88972ac7c6ecb919c4c48def08c1c1afa507fff4b6ab07c79fa2f302d5a6e7b902c2b58bd101cce48aef50000501d701a1aea51f83c3cb12cef5ad099b8efb04b7ae9d02c1c9f371bcb96b98d121ca951ec9951492f326000701d70186df02000601d701e91ebf1f0b9506001a0381019c0103000018a7020009000601d90119d69be198e90fb3ddbaa8bf0b80b0bbf8ad07809eebfb9118000601c10103d5bae9a88f06000601bb010299d6bf988906000601b501018084b3ffa706000501af013bdff690df05006501aa01270b9903001a03ad01a6010c97024d82d3a3cabb0b9927f5098605919f93b89502aadfced3db01b39fe2b29d5df29588832ad6e6d58d19cdd799bb08c4c7dde90882e3a4a707c9f9ea8f02d6a18c8d02c3a8ce8501cdadbabb500005028301b9e8e91f8ed2c712d5cb91099eb5b704b8f9c102c2bd8f71e58d6bbf8521d6991ec995149a8f26000702830187eb02000502830137fd1ebf1f0b9907001a03a70193010400002102151c2a0102031813050d060104011016000703a901188b020004000601ed0119e3fcfc90cf0fbbfe97a3c90b86a3a2f4eb0783ff969be70593ffb2b6c303d7b6b6a6f924000601c901029aedba97af06000601c3010180c98396a106000501bd013bfff8f9a905001901b8010503ab010a01b3010503ab010501ae0101c2e6dde505000503ab013d01a4012b01001b01a401188a010c87024dabf6f4b1ed0b9f27fb098602abffdcdecd01b3ffeaebfb5ea4be87e52aedd6b28b19dbb3eaed08c991a3cf088789c9a107ce81d4f902d7d8c38b02c4d5f1d301ce9bc1ed7de6bfb544dec0cf1f9fa98112dfcbe709a3af9104bbaab702c3e9f972a28b6bf8d321e89f1ec99514a4f976000702a50189bd02000602a5019b1ebf1e0b9f06001902a5010c85010400000153040801263a2f013017030604050502011219000903c30117e70200040006029a0119f6a9a085d70fc6ff939d810b8e91d6f0930788ffcec7af0597d586b4ab03da85f2a5b124000601f601029cb6de96b706000601f0010181a4c28a9906000501ea013caad284e105001901e50106f0cdbbf305000a01e00102a5c4bed105000501db0101c3f1adbd01b08fbf9701948ee0df018bf5c5877de6bfb55ea0d4eb5984fdb3508785b9458fb5d741a5e4bf3adabfdd30003501b3013201001b01b30117e6010103010601051b0b0a040f080f01100110054de2fbe091850ba72883098602add59a97e501b4fff68ea35ee7ca87bd2b8c9683b319edda828508cf9e80d7088ce7a59907d3b6e3b102d9cd8cb302c6bcf6bb01cfaea1857de6bfb5458fb5d71fb5c6f912ecf7af09a9fc8904bec0ff02c5d0b172f3b36cc5bb2280a71ec99514b3b10cb0a1068ed1038bd501d5b96fe738c31ebf1e0ba70a9509cd0983038101e701a5694d372321150f0b07050301130bf3010401b7002f0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 258 0x10ef0200053301e102051810042c1603010111081811030401100510df020402070d050c350619180c0106040101100504000010cf2e00050601c50100050601af01000506019f010005390197020a0601101d03300a1d080a0305060101100510950203000010910213011b110310111818180804010802022d00052401108f02000506018b02010000108902080b0430070c37010f08010c0103080110050200000ffd1f00052301ef020802021b10070114790201210b040c07050112050fed1800052b01e70100050601e10100050601cd0100051f01cb02040907270508147810071c070e010e050fc9020300000fbb020100000fb902012200430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block22 (.nil))
      35 236 0x12e90200051c01dd022912062c01021504090f0d0902010e1100054e01d50100054e01d10223290701062304021515071701010e0512cf0217211c29060104110311130105050101100512cd0205000012a10212033718060d020101010a0e16020d090102120502000012994900050601950201000012830700050601ed0100051d01eb02330a1f1e011914040f0207010c0511e91200052901d90100050601cb0100052301c102440418180f04020313050f0c050702030401120511bf0203000011b71e00050601ad0100050601910100050601890201000011830201000010ff02010f00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block23 (.nil))
      36 241 0x15b1020a0d190f0801090f1113090219020b0506011205020000158b1c00052101f902192f190a0409010e0a18050905020301100514f51600051f01ed0100051f01db02070423021730012904030d0404040e0514d70203000014c51a00050601056c0114a302201c100134030e08021703170c0514a10215041b080c042906170211070c010804100504000014992b00050601f50100050601e90100051f01db020e0301180a13102001300c0606010e0513d91400052d01d70100050601cd0100050601bf0100050601b90201000013ab02103f05141a151f0a0c010a0513a902030000139502011e00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block24 (.nil))
      36 354 0x19a50200051f01dd02370e0117020118300c0c040725010e0518db0203000018c91a00050601bf0100050601ad020100001891021d1f0e07110a110712061808050506011005188b1c00051901ed0215040201160209231c0b0d1a0f080e0517e91400052101db0201000017d302050a05041633160101270801020a0904100517cf1c00051b01b902090115317107020e0a0a0d010f070201100517b70203000017871c00052101df02181503112b0504020130020c03020402100516dd1600051f01d70201000016c9022c0507161504020118180e0406010e0516c71a00051901c1021307100811060514111f171702010e0516bf0203000016b3022102490c0507130c11020a010b010e05020000169d0212040618073b031b17010c0d0c05169b0203000015f3021818170118070a010501131c01130501100515f10264131917011817010f06031a040707010301120504000015c902017800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1301,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 240 0x10ef0200052d01e102120d170127080b24021503010c0510df020b0603170401113b1421030901030e0504000010cf2800050601c50100050601b101000506019f010005330197020618042c010e0c0133080a040c05109502030000109302040204060b664f192e0a10090f010e05020000108f2e000506018b020100001089021603110710055e0503060f010c050200000ffd1b00051f01ef020602040d0819170b2923060601010e050fed1400052d01e90100050601e10100050601cd0100052101cb027417120a0113160704141404090a040210050fc9020300000fbb020100000fb902012400430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1301,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block26 (.nil))
      35 252 0x12e90200051e01dd021517080c0b1311060619071505070801101300054e01d50100054e01d1020f303503021b0b07060b050102040101100512cf02130a010e0c0b0d04130124170d0907020601120512cd0205000012a10206050318300c0c04080b1b070d030e05020000129949000506019502010000120600067301ed0100051d01eb020c010c071108241b300c010d0c0511e91200052501d90100050601cb0100051f01c1021408040430142c170401051003010e0511bf1400051f01b70100051f01af02060e130b101424181311040106020e0511ad0203000011931a000506018901000506018302010000118102010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1301,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block27 (.nil))
      36 233 0x15b1020d07045a1107041c07010c030c05020000158b1600052101f9020a0c180207113015031c050803010202100514f51600052101ed0100052101db02040d070e0608141815033009010c0201100514d70203000014c51c0005060105680114a3021325150e22030e091b0e08010c0514a1021e1307170d180507171b040307090e0504000014992900050601f50100050601eb0100051d01db020a0d191c1a020f012f0313040c0513d91200052d01d70100050601cd0100050601bf0100050601b90201000013ab0214261b0803101a0912040a0513a902030000139502011e00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1301,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block28 (.nil))
      36 368 0x19a50200051c01dd0206242801980610040610010a0518db0203000018cb1700050601c10100050601ad02010000189102120606141e18071b0c021a04030e01011005188b1c00051d01ed021707170514080906011719030d0501010101120517e91800051d01db0201000017d30216031206262f2201030d08010c0517cf1800051901b902040101040532302b2e07601c13020e0517b70203000017870201000016e1020e3506181627090202020e0501010e0516dd3300051901d902051605050130170118180a0a01040e0516d71400051901c9020104152d1e110501011802080e010e0516c71400051b01c1020e0806180b140719081819020e070101100516bf0203000016b3020d070204040f03022c0418181a07010b03011205020000169d0211031a17260d160a031112030c05169b0203000015f3021505060a0e161a130401131d10010701100515f102151f3008101107160202070607030e0504000015cb02017a00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block21 (.cons rankEight1155Head1229component_11Block25 (.nil)))
      21 2150 0x709980101ecd4a6c8bff94ef1b7c2ead34a91b9e6e6dd1300060ae50118db93a2a29f06000708f901e9f1fafaf906ded6dae6b704f8d0d3d3d3029fc7c8f7bd01acc4c5ae8b1d0005099001298a9cda9b050005099501089bd2c59f05000509900105099f010501d401420ae4012601001c09ae018b010100001ee7020800070ae10101edb1a5cdabb54f90b799e3e74aaecacac4891300060c9a0118e4ee98ec830600070ac201efdbdbdab506e1a9d89dbb04fac99ec8e702a0b8c889e901ad88ab9fbf1d00050ad901299aaeef8f0500050ade01089eefe3830500050ad901050ae3010501d101420ae3012601001c0ae301e6010200000500070cb80101efc8a2dbede94fedb69ecfa34b85fcf5dc8d1300060dec011981fefcc9af0600060c99010f8198fdf8e906000701d40180b2ffa8a302a38bc5c0ed01aed3dcf3db1100050cb00129cae5adeb0500050cb00108a8c7bcaf0500050cab01050cb5010501d4015f0cb501fd010100001ded020800070de80101eff6e29ea3c74ffcf68a8bed4b94c5a7cae31300060fc2011986ecb7eea10600060dc9010f848deea8c706000701d10181afa4e2ed02a3c4858a8301aef5cfecb51100050de00129d2eeb8a50500050de50108aa968ba10500050de001050def010501d101420fc1012601001c0e8b01ec010200000500070ff00101f182a0e5c4e150abb5ccc1cb4bc09ebd96e513000611a9011995b4e9dcf70600060fd1010f8cecbfb7e109fed2e2c5d90584a49592cb02a4edc3e5c501afdba8d6c31e00050fe80129eb89d7d30500050fed0108af81f7f70500050fe801060ff201b6ddd2b90400420ff2012601001c0ff201bb010100001bc10203074716020112030a1315020c051bbd020300001b991e00050601f3020100001ac3021a0a07101d060e110403150318021401010112051abf02170218040a07015e0b04252505070e051abd0205000019db020139001301011410bc010601ec0117ac8c99cac706000601e6010a80ceafc4c306000c01e00103aaefbac1c106000601da0102808fd6a7a706000601d40174b5d5e3a905000501cf0136aa8eb6f105001901ca010509c9010a01c5010509c9010501c00101b0b2938d05000509c9013d01b6012b01001b01b6011f81010fc3024684a4ccdfd50a9726f309860e80eddc939106aef7d8b79f04d5cf9edbdb028fd2c892b501a2feaba4d355aff28d8d26e79ccbe317a4aae0d507e1b8f5c707a5d0aea906f1fadfc102b79ae4e302a5fe9feb01badcefd554f0849b3e9efac71ca5ac8910fce79f08b393990485aaef02a59cc167bbe361deeb1ecf971ec99512afc108acef068feb02e4a501d5e369cf32f31ce7210a97019d001a038901c0010300000006000601d80117b5a2abc58b06000601d2010a84c5c9c29706000c01cc0103ac9798c0dd06000601c6010280f4a8a6eb06000601c00174e3b59da505000501bb0136bfbafccd05006501b6012701001b01b6011edd010fb502469fe782cfa10a9b26f709860e86ae9a8fed06b1b7f4cd8304d7ba88dacf0290bda6ef8101a3beb0f5e755d1b88cf926f6bcb4b717adbdeca107e4bfa48b07a8bf9ca506f4d5a6dd02b89589b702a6f1e29f01bba69fa15591b18f3eb7b58b1cb0bb851183bd8308b6b9d50486f69302a68fdd67e4b762859f1edb9b1ec99512b6dd08b09306929f02e5b101d6b769cf33871ce7210a9b019d001901ed010fae010300000a030308021602131c0118151b020c0701031219000a06dd01f5020003000601d30117d0e4e1b4d706000601cd010a90ab97bb9306000c01c70103b08eb2beb106000601c1010283a29ea5b706000601bb0175ecd3cb9905006a01b601260aa703001a03aa01f4010f8b0246f2aea49e850aa7278309860e96efd4868106b8f8c98eaf04dcfac6d7ab0292fdc384e501a4fec1e9a356b68a8cbd27a49beeb317c8f78f8507edd2afd707b18be69906fce4fcb102bb83f7b302a9cca9bb01bd82ae855c000503aa0180e4d71cd1e7f91197beaf08c0ad89048bd7ff02a8e9b168deb362f8bb1effa71ec99512ccb108b9ff068ed102e8d52f000601f401c31ce7210aa706001a03aa01fa01000506e2010601f90117d5afeab1f906000601f3010a92a6e4b9fd06000c01ed0103b0e2a1bdff06000601e7010283d4c7a59906000601e1017683c3a89705000501dc01378a96f0cf05001901d70106f0cdbbf305000a01d20102a5c4bed105000501cd0101b2ea86b301b08fbf9701879bf1f17fde84c97de6bfb556868ea51b003901b6012e0aa903001a03b801e3010ef30247808fbf95eb0aa9278509860e99cff384af06ba98d799a104ddeffbd6e50293b2f2b38b01a59ec4d1ed56c6ed8cb327abebe2dd17cdc0d4eb07ef95c6f907b2c39d9706fe929fff02bbc189dd02aa868ad501bda785eb5c00050282018d81f91cd7afb7119ae9a108c280a7048cbdd102a9a2ff68f2dd638bd51f85a91ec99512cfff08bbd1068ed102e99b2f0006028201cd1ce7210aa906001a03b801f10103000006060231271e031b0a02050302010e140005120102042f031a11060f161a07040c0d000b0395011db3020004000601d80117e39185a9df06000601d2010a9899cbb6bb06000c01cc0103b2ddeebce906000601c6010284ebc2a4bf06000601c00176c892bf9105000501bb0137aa99d99905006501b6012701001b01b6011db2010ee10247a9b38ffd9d0aaf278b09860ea1f0cfffb906bdf981b9f704e0d09ad5930294d380bdfd01a5fecd8bcb56f9968c9527c2dbbfdb17db9da69d07f3df8cdf07b6e9c29107829a8ae902bcf8c0db02abb3aea301be958d9d7de6bfb53fb1d9df1ce885f111a4e9f708c6fa81048eeec702aacfe969afdb63c5a31f97af1ec99512dae908c0c7068ed102eaed01d5b969cf33eb1ce7210aaf0a9509cd0983038101e701a5694d372321150f0b07050301130ed9010401ba00130101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1813,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2434 0x6049a019f2af7098613c4d1c2adb508f0d3ccdabb06c1c5ebb9e702faf199c8e901e3aaa8f8bf7789fd88a1369095f88f20bcf3c8890ae9d198830a9699ffad09d1f789f903b288d58f039ba7d8d301ba83dbab76b0f4a73ae18cd558000501b501f4d9e103000e01b501a88f61a59d2aeb9f1ebd9112adfb0bd7b7068fa902e2d301d5d11a000801b5019f01001a01b501d7010005049401cd02000ea72aff098613cfce93e88d08f5d28980e306c59a86cdaf02fcc68380a101e4aa81e6c777cceed49936aec9c99720cf92c5c10aefdbc1eb0a9bf5bac509d7ac98b103b3fcbe97039d8eddbb01baec9ad376f3b3ef3b828dad5c000611e4019901000e0deb0190f99761a59d2b83a71ebd9112b8a30bddff0692e102e2d301d6c91b000601af01210ea703001a01af01cc010006048e01b72b8f098613e5c7b6ddbd08ffcf81cdb306ccc2bcf4bf02ffefd5ef9101e6a9b3c2d778d2d1ec8936ebb0eba720f3d0c0b10afbf095bb0aa7acb0f509e296b5a103b7e490a703a0dce78b01bcbd99a371d3bf833bc48edd58000502dc019e9ba503000d01ad01929ba756d1e72bb3b712ccf30cb0a10699d102e2d301d8b918000801b001b701001a01b001b701000a08bc01c52b9d09860988acab90b906d2f5ecb6dd0382e48eb09301e888ef83a579c7d8d0fb37a0cb99952193c6dbf30b86c29ed10ab1acb8bf09ebd3aec303bb8ee89503a3f18fc101bdf4888978ece29d3bfdeff7520005109f01a1e9bb03000e01af01a99561a59d2bddc51ebd9112def90bf6cd11000801af018b01000801af01c501001a01af01a50100050487019f02000ecb2ba30986098c8b98ad9706d5d580e5b3038483ddb9dd01e8e8d1d5eb79f9ede9f537b7b1f5fb21a19df9fd0b8b89fdff0ab5d184f109efdb99ad03bcc5d6fb03a59eb38f01bec2b7c772f182a73c96d055000602d801b4dbe103000d01ac0193e5fb61a59d2befcb1ebd9112e6d70bfbc312000701ac01dae502000801ac01cb01001a01ac019e0100050dd6010ecf2ba70986098ecab6c0ab06d7bf8eaf970384ee9295b901e9a8be8cef7a9ba6cff137c6cbdebf21aaadb8d90b8e8f92f30ab8bee2bd09f2b5e0c903bdbfcbbf03a691f5c301bef6d79b7390c2fb3ca790e553000501ac01b99bed03000e01ac018ebf61a59d2bfbcf1ebd9112ebeb0bfee711000801ac01a101000801ac01cf01001a01ac0199010006078b01d12ba90986098fea85c9f506d8b49594890385a3acc3a701e9c8b4a8b17aac8382ef37ce98d2e121aef598870b8fd1ddad0ab9f5d1a309f3e3849703bdfcc5e103a6cbd6dd01bf90e78573a0a3a54e000901af01bbbbf303000e01af01a2e161a59d2c81d11ebd9112eeb50c80b911000801af01bf01000801af01d101001a01af019701010000109302000ed52bad09860992a9a3dd8906da9ea2dded03868de19f8301ea88a0dfb57acdbbe8eb37ddb2bba521b884d6e30b92d6f2a10abce3aeef09f6bdcbb303bef6baa503a7bf999101bfc586d973bfe3f958000901d601bffbff03000e01d601cba561a59d2c8dd51ebd9112f3c90c83dd11000701d601dbfb02000801d601d501001a01d6019201020000660f010212350b042218020f04040e00000009041201064619010e1b040102010e26000a0be0010ed72baf09860993c8f2e6d306db93a9c2df0386c2fbccf101eaa896faf77ade989be937e4ffafc721bcccb6910b9499bcdb0abe9a9dd509f7eaef8103bfb3b4c703a7f8faab01bfdf96c373cfc4a34f000901b001c29c8503000d01b00194dfc761a59d2c93d71ebd9112f6930c85af12000701b001dc9902000801b001d701001a01b0018f01000a01b001e12bb909860999e6fe96c506dfdccbbb990388ccffb29701ebc7e684c17bb1e69adf388afff4f121d3b392f70b9be6b0fd0ac5acc7d309fecda18703c1e497f103aa99e0ad01c0e1e5d5749ea5f54e000901aa01cdbca303000d01aa0195c4f161a59d2cb1e11ebd911383850c8dc912000701aa01ddaf02000601aa01200ee103001901aa011083010104000605a201000eed2bc5098606e59af498c5038b8c9dc5ab01ed87aba9cd7c9690ccd338b8cdaebd21eee1cf8b0ba4f5efd90acdf5e0b70a86dcf6db03c4d1f5bd03acf4a7c901c1fec4d174fce7f14a000901a601dafcc703000e01a601bebd61a59d2cd5ed1ebd911392c10e000a01a601dee302000801a601ed01001a01a601f501000506b9010ef32bcb098606e7fa88c79b038cabeccef501ede78dfc937cc8a5e5cd38cfb48ba321fcb8ed950ba9bdcf870ad29aace90a8ae4e1c503c688e4a303aea1cb9701c2ccf48f75ac88ef49000901a901e1dcd903000d01a90196fba361a59d2ce7f31ebd91139a9f0f000a01a901dfbd02000801a901f301001a01a901ef010100000fe902000ef92bd1098606ead99cf5f1038dcbbbd8bf01eec6f0ced97cfabafec738e69ae889228a908b9f0bae85aeb50ad6bef99b0a8eecccaf03c7bfd38903afceeee501c39ba3cd75dba9ed52000901a901e8bceb03000d01a90197b88961a59d2cf9f91ebd9113a1fd0f000a01a901e09702000701a9010ef902001a01a901e8010200000fd502000f8b2be3098606f2f6da81f30391aaa8f59d01f0e698c6ab7e90fac9b539aacefebb22b395e5bd0bbbdcccbf0ae3acdeb13a000601a701cbe49fbb04000701a70186b28776e98ce707000901a701fcdda108ae99bf07000901a70198eebb61a59d2db08b1ebd9113b9970cb0a112000801a701a501000601a7011f0f8b03001a01a701d401020000010700810fd302000f8d2be509860391dfc3a38b01f1868ee1ed7ea1d6fcb339b29bf2dd22b7ddc4eb0bbd9f96f90ae4e3cd97380006019a01cca199dd040006019a01c5a0c1f176f8ed91080008019a0110fefda708af938b080009019a019982dd61a59d2db68d1ebd9113bbe10cb1d5120007019a01e2c3020006019a011e0f8d03001a019a01d201020000000f9d2bf5098601f385c0bdfd7fa7ba94a339ef8394ed22dc9bbfdb0bc9b3eac90af09ac3c72b0007019a0188ebed030006019a01c6f1c0c15ce895c9080009019a0190fdd708b881fb07000a019a01a4ed61a59d2de69d1ebd9113d0b10994b9110011019a019d01001a019a01c1010005019a010f9f2bf7098601f3a5b6d9bf7fb896c7a139f6d0898f22e0e39f890bcaf6b5830af1d1b2ad06edf2f4d703d0c5e68f02a4d0fc9d01c78bd0ab5cf4ae833ac3b2b91acd96f711939ddd08b98fe903e6ba9102a3efd7019ab98f61a59d2dec9f1ebd9113d2fb0995d3068c9d02e2d301d4e56fbb32d51eb31d0f9f0a9109cd0983038101e701a5694d372321150f0b07050301130fbf01010197003d0101000100
      (by decide) ⟨906, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block31 (.nil))
      31 2416 0x90b1d21091b0102222006010c0d000707cd0112a302000da129f909861ea7d5befcbd1297e6bfb18b08a28bd6ff850687f7bfe5d902e0d99cffd701d3cf91b3816eecbffc9f32b1a8dbb11e9dcbd0b70a89eec5bd09bc99bb9308fcd2c6c7039488beb102fef0eced01e5dda7db6e99cb993ac3b2b920e8e18d67001201b501abb156d1e727f0a117f6c70b000701b501b5c102000b01b501a101001a01b501a20100060ef201a329fb09861eac9ee0f4f7129ac5d3dfe108a3aba688cf0688ecc6cacb02e18eb7adc501d3ef87cec36efd9caf9d32b8f5cfd31ea293afe50a8bb18ff709bdd0a9f908fdffea950394c5b8d302ffaace8701afca97ab6eaa9b8b5a00080dba011101b80186bfd356d1e727f6a317fa950cb0a1068c9d03b68315000b0c8401a301001a01bb019f01010000128d02000dad2a8509861ec38d8acf9912a8a1b9c98f08a9c9b1b8c1068db5e8c38502e398bb92eb01d58ed6d88d6fd0eaae9332def694fd1eb8fa8ccb0a92fe849909c4e2d3f70984e29c9b0396f69bfd0381cbb48901e7ad9f9f6efdaac53ac3b2b92186bba90ffb8de170000d01bb0187a4fd61a59d2894ad09000601bb010af9f503001101bb01ad01001901bb01128c02000507d901f702000db92a9109861edec4d6a1f512b8dcb3e19308b1878bf1fd0692f491a0b102e5d7d9a5ff01d6ce9bfd9970b594e087338cc3cec91ed4a8c8df0a9c8dc2f509cdabecdb098cf1f1ef0399e3f9c90384a5fba501afcfb48d6fe189f13ac591af62000501bc01fbcac703000e01bc019ec961a59d28b8b908000701bc0183e102001101bc01b901001a01bc0109109501000dbb2a9309861ee38df89aaf12bbbbc88fe908b2a6dafbc70693e99885a302e68cf3d3ed01d6ee9298db70c5f19385339490c2eb1ed8f0a88d0a9dd08daf09cee2dbc1098e9f95bd039aa0f3eb0384dfdcbf01afe9c3f76ff1d9e33acdebfd1acd96f70ffdfac568000d01e80188b2eb61a59d28bebb09000701e80185b302001101e801bb01001a01e801f3010100000708080116032a0e3f01030108090301100000000b0903010117171a150201031510140a0201122c000a0fe9010dc52a9d09861ef9fca1f4d112c997adf99708b8c4e6abb90698b2b9fddd02e896f7b99301d88de1a2a57199bf91fb33ba9188951eefd784f30aa59d81d109d5f585bf099581c7c3039cd1d795038780c2c101b0ec938970c4e99d3af9b1835f000501bb0189eabb03000e01bb01989561a59d28dcc508000701bb018dcd02001101bb01c501001a01bb01e10100050a8701d502000dcd2aa509861f8ca1a9d6b912d493ffb3ef08bdc3a2d1e1069c86d591a502e9ebe0f0cb01d98dba90ad71dcb0ddf333d8c4d99d1f81f682ab0aaba7abb909dbd0c0d7099ab6d5fb039ec5c09d0388e7c7a901b1d4d2b17187a8e53b9c9bbb62000501bf0193aab303000d01bf0189e99d61a59d28f4cd09000701bf01949502001101bf01cd01001a01bf01d401000904af01cb02000dd32aab09861f99fd8fbfe712dcb1bcbff108c1a28feebf069ee5e9bffb02eb8baffa9501d9ed9ce2f3728ec5f6ed33efabb6831f8fcda0b50aafef8ae709dff58d89099ebec0e5039ffcaf83038a94eaf701b2a381ef71b998bb3bb6aba562000501bb019abaad03000e01bb01a68361a59d2986d308000701bb01998b02001101bb01d301001a01bb01ca01000501bb01c102000dd92ab109861fa7d8f5a99512e4cef9cbf308c580fd8b9d06a1c4fdeed102ecaaff83df01daccffb5b972c0db8fe734869292e91f9da4bebf0ab4b6ea9509e499d9bb09a2c6abcf03a1b39de9038bc28ec501b2f1b1ad71eb88913bd0bb8f62000501b501a1caa703000d01b5018ae2e961a59d2998d909000701b5019e8102000f01b501220dd903001a01b501c00102000011b702000ddf2ab7098612ececb6d7f508c8dfeaa7fb06a4a4929da702edcace8da901dbace287ff72f2f0a8e1349cf8efcf1faafbdcc90ab8fec9c309e8bea5ed09a6ce96b903a2ea8ccf038cefb29301b3bfe0eb729cf7e73beacaf962000501b901a8daa103000d01b9018b9fcf61a59d29aadf09000701b901a2f702001101b901df01001a01b901b6010008078701119b02000df12ac909861385c4edfbfb08d3fcb1fe9506acc1cfa9a902f1a9bbaa8701ddcc89ffd17489aff3cf34e1ad86811fd481b6e70ac6d5e7cd09f5ac8b8309b2e5d6f703a78ed9810390f79cfd01b5aaefa573b2c6e959000901b201be8a8f03000d01b2018cd68161a59d29e0f109000701b201b1d902001101b201f101001a01b2019a0100050787010df72acf0986138de2ab87fd08d7db9f9af306afa0e3d7ff02f2c98ab3d101deabecd29774bbc58cc934f893e2e71fe1d8d4f10acb9dc6fb09f9d0d7b509b6edc1e103a8c5c7e70392a4c0cb01b5f99ee373e4b6bf55000901b201c59a8903000e01b20192e761a59d29f2f708000701b201b6cf02001101b201f701001a01b2019101010000000dfb2ad309861393a0d3e5a908da9abdae8706b18af1a1e302f3b3bf8fad01deebd9899b74dcfdf2c53587adcbab1feae893cd0acea2dbef09fcbeb58109b9c888fd03a9bfbcab03939882ff01b6adbeb77485d6a35b000901b501c9fa8503000e01b501bbab61a59d29fefb08000701b501b9f302001101b501fb01001a01b5018b01010000118902000dfd2ad509861395ffe893ff08dbba8cb7d106b1fff886d502f3e8d9bd9b01df8bcfa4dd74eddaa5c3358efabfcd1fefaff2fb0acfe5a6a909fdf5a3e709baf5accb03a9fcb6cd0393d1e49901b6c7cea17496a6955e000901b501ccaa8303000d01b5018dcfcd61a59d2a84fd09000701b501bbc502001001b5010dfd02001901b50111880102000010f702000e892ae1098613a6bae2ac8308e2f7e6f18d06b7bea0e48102f6a7f7d0af01e0cb94c9e975d284d7b735bcc7f999208adeaf8f0ad8f4e5850a86bebccb09c385829f03acea94990396acabb501b7e4ad9d74fa85c15f000901b901dac9f703000d01b9018ec99961a59d2aa98909000701b901c5b102001101b9018901001a01b901f6010200000107008110e902000e932aeb098613b496c895b108e995f2a0ff06bc87c2dcbb02f8b1fbb5d501e1eae3d3b376a5d2d6ad35e2c8bec320a1c58bf50ae0c1d9a70a8dd0e6c909c9e7b4a503af9af7c30398cd91b701b8e6fcaf75cd94fb3ac3b2b91acd96f710e6b9ed08ae99bf03e6ba9102a3efd7018faec361a59d2ac7931ebd9112a4d70bcdcb068c9d02e2d301d4e56fbb32d51eb3210e930a9109cd0983038101e701a5694d372321150f0b070503011310e8010201bc003b0101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block32 (.nil))
      27 2129 0x1804052b082704050c0c1b160c0000001a031d20121007141c01060604070101102100071601010302012a1603650b0d301701010e0f000b04c201c1299909861ccc98e1e6dd11948eedf0eb07e69e83b3a505dc84f9faf902ccdfabe6b701c7d2e78aa168c9ececff2fc4bd8ed11cc2d7ef9709c0f2cfdd08f7cff4f308bbd599a702fd9ad1d102e99cb38d01e4dce49756000901ba01eba7c703000901ba01f9d99502a3efd77eded170eec325cfc11ebd9116c9a716000701ba01b50100060ee0013ec51eb3220cc107001a01ba01f501000505fa01e702000cc7299f09861cd9f4c7d08b119cacaafced07e9fcf0d08305dee48ea9cf02cdfefaf08101c8b2c9dce768fc8285f92fdba3ebb71cd0af8da109c5baaf8b08fbf4c1a508bfdd849102fed1c0b702eac9d6db01e5cac0a17db4fe5d00060aa201fb87f103000a01bb01899302000501bb019bb771a4d525e1c71ebd9116d4910e000801bb01a701000b01bb01c701001a01bb01060bd801070081000cc929a109861cdebde9c8c5119f8bbfabc307eb9cbfd9cd05dfd9958ec102ceb4959def01c8d2bff8a9698cdeb8f72fe2f0dfd91cd4f6eccf09c6fcf9c508fdabb08b08c18aa7df02ff8ebad902eb83b7f501e5ef89cf5b000901cd0180a7ff03000901cd01fceebd03000501cd01afd971b6db25e7c91ebd9116d7df0e000701cd019ee902000b01cd01c901001a01cd01e101010000061a1e0d0a121306150213070c12000a0ee2010ccd29a509861ce7d0adb9b911a4c9e888ef07eddbddece105e1c3a2d8a502cf9ec9f9cb01c992acafad69ae979ef32ff28ac89d1cde86abab09ca828eb90980998dd708c3e4eefb038088af9d02ebf6faa901e6b89cab57000901b7018ae89b03000801b70104feb903000505e5017fd89d71dae725f3cd1ebd9116defb0f000701b8019fed02000b01b801cd01001a01b801d701000605e301d329ab09861cf5ac93a2e711ace7a594f107f1bacb89bf05e4a2b786fb02d0be99839501c9f28f81f369e0acb7ed3088f1a5831cebddc9b509cec9ede70984bdda8908c7ecd9e50381bf9e8302eda49df701e7a5f8b556000901bb019ac8c503000901bb0180e98f03000601bb0195837290f92685d31ebd9116e9e50e000801bb01b301000b01bb01d301001a01bb01c90101000013c502000cd529ad09861cf9f5b59ba111afc6b9c3c707f2da9a938905e597bdebed02d0f3b3b18301ca92859db569f188eaeb3090be99a51cf0a5a8e309d08cb8a10985f4c8ef08c999fdb30381fc98a502edddff9101e7cac1e360000901bb019fe8d303000901bb0181ceb903000601bb01a9a572a2ff268bd51ebd9116edb30e000701bb01a1f502000b01bb01d501001a01bb01c40102000013b702000cdb29b309861d87d19b84cf11b7e3f6cfc907f6b987afe705e7f6d29ac302d29382bacd01caf1e7effb6aa39e83e530a7a4f68b1cfdfcc6ed09d4d497cf098a9995a108cda1e89d0383b3878b02ef8ba2df01e8b89ded7db4fe63000502ed0121afc8fd04000801b8010583feb704000501b80180e68b72d991269ddb1ebd9116f89d0f000701b501a3bb02000901b501220cdb03001a01b501b601000508f6010ce529bd09861d9ebfc4def111c5bfdcb8f707fcd792dfd905ecbff492fd02d49d869ff301cc91b6f9c56af6ec82db30cda5bbb51d94e3a3d309dca18bf10991abbf9f08d4849aa30385e3eab502f1ac88e101ddcdd2876aa6eebd3ac3b2b91fd49e8163001101b50181cbb556d1e726bbe5178aa30c000701b501a68502000b01b501e501001901b501139f01010000000cf929d109861dcc9c9893b511e0f7a88bd3088993a9bfbd05f5d2b883f102d8b18deabf01ced0d58cd96c9e8880c73199a6c6891dc2b0dd9f09ebbaf4b5099fd0939b08e1c8feaf038ac5b18902f5edd4e501e0a899a36bcd8db162000501b80185df8503001201b801968956d1e726f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801f30101000012e702000cff29d709861dd9f7fdfce311e994e597d5088cf296dc9b05f8b1ccb2c702d9d0dcf48901cfb0b7df9f6cd09d99c131b08da2ef1dd087fba909f082d3e309a3f4dfcd08e5d0e999038bfc9fef02f79af8b301e19095856bfefd8764000501ce0194cc9303001201ce01d2ef56d1e72789ff17b9990b000701ce01acdf02000a01ce010cff02001a01ce01e601020000010517041719170112011d100702130009038601df02000d8329db09861de38ac1edd711eed38df581088fb1b4efaf05fa9bd9fcab02dabb91cfe501cff0a496a36cf1d5ffbd31bfa78bb31dd997ba8509f387e8d709a6e2bd9908e8abb0b5038cf694b302f88ebae701e1d5bcf16ca09ceb5e000501b8019ebfc703001101b80183fbb356d1e727968317c0b50c000701b801ade302000b01b8018301001a01b801de0102000012db02000d8529dd09861de7d3e3e69111f1b2a2a3d70890d183f8f905fb90e0e19d02daf0abfdd301d0909ab1e56d82b2b2bb31c6f3ffd51ddddf99b309f4cab39109a899abff08e9d8d483038db38ed502f8c89c8101e1f890e76cb0ecdd64000501ce01a3b9a103001101ce01848fd556d1e7279c8517c4830c000701ce01aea502000b01ce018501001a01ce01da0102000010213b04060201041418060f03010e14000701bd0112ab02000d9d29f509861e9ec2fb8bc91292a896d3df089fccb8ebf106868db29bf502dfeee8a3fb01d38fa4fbfd6ecb8796a332a28ef2ed1e94bc91db0a86e9b0c909b9abddc708f9f7ffab03938ec9ed02fdfdaab901e597ffef6df8abb53ac3b2b920deedd90ffb8de108ae99bf03e6ba9102a3efd7018682ed56d1e727e49d17efab0cb0a1068c9d03b4bd01d4e56fbb32d51eb3210d9d0a9109cd0983038101e701a5694d372321150f0b070503011312aa010201b6002f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block33 (.nil))
      21 1853 0x181e11010513180c010a0a000603f401140604183e22150e0505030b000c03e4010bfb28d309861bac94bdeeef10b48ca58fa90bdc88e3d48b07bacbb3e48705bc848cafe302be9991a1ad01bef5bdc79b6480caf4c52dbab9a9ab1ba388e5cd098bd8a1ef08c5cfcf81088ca4bafd02ecc59aab02d9b6e8ff01dadcdccd5d000901fd0191f6e103000901fd01ddfed702a3efd77999ab6bf6f123fcfb1ebd9115cafd16000701fd01a2d102000501fd013be71eb3230bfb07001a01fd01bd0101000023191304310b32010401051000050291010a011b18052701020117190c080102021011000716016f124f0501120701180c0701030d000d03bc018728df09861bc7cc89c1cb10c4c79fa7ad0be7e9dfc0d707c2898e9dc305c1c2b58d8f02c0d8afb4c101c0b582eca764e4f5a6b92de886e2f71bbeb7a1e10994e7e0cb08ce98e7e50894b490d102efb2f7f702dc91b09b01dcb894e15c000901e701b396c503000901e701e2ded303000501e70192f76ce39524a1871ebd9115e0d10e000701e701a5f502000601e701a31eb3230c8706001a01e70197010100000a10042a05012d0205141407090a0114000603bc01021816022a1007251109000e03bc018d28e509861bd5a7efaaf910cce4dcb3af0bedda9db6fd07c5e7fbbaa105c4a1c9bbe502c1f7febe8b01c194e5beed65978abfb32dfeedbfdd1bcc8ebfeb0999afbff908d2bdb4970898bbfbbb02f0e9e6dd02ddbed3e901dda5f0eb5c000901d501c3e6b703000901d501e58ed103000501d501cfdd6d99a724b38d1ebd9115ebbb0e000701d501a7c702000601d501c11eb3230c8d06001901d501158501010000100818063f041a030e0a150101020e15000b01e7019128e909861bdebab39bed10d2a38590db0bf1cff1b0c107c8a799cdb505c68bd785c902c2e2b399e701c1d4d1f5f165b8c3a5af2e8e87a8a11bd59dfec7099cb4d4ed08d5ab91e3089b96c2d702f1e3dba102deb2969d01ddef83c75c000901e701cef18303000901e701e6d9a502a3efd77af8a16dbdb324bf911ebd9115f2d716000701e701a8d302000601e701d51eb3230c9106001a01e701f90101000018120a1319111f11070c0103030202021000000011071f1119260a20040b01010c26000a08f9010c9728ef09861bec9699859b10dac0c29cdd0bf7c0afa6e707cc8686ea9305c8eaebb49f02c48282a3b101c2b4b4c8b765ead8bea92ea4ee85871be2f59cd109a0fcb49b08d9cfde95089f9eadc102f39aca8702dfdfb9eb01dedcdfd15d000901c001dfc0f503000901c001e989a302a3efd77bb5876df3c524d1971ebd9115fdc116000701c001aaa502000501c0013cf31eb3230c9707001a01c001e701000504be01d102000c9f28f709861bfebba0e78310e5bd93d7b50bffabd799ef07d184c390bb05ccbf86c7e702c5d6ebdae901c3b48db6bf66adca8aa12ec3a1d68f1bf5949a8909a786de8308dfab99ad08a4d3bbf902f58eb38f02e1c6bed301dfef858960000801bd0121f5d68d04000901bd01ec9ecb03000501bd01868f6ebbdd24e99f1ebd91168bf90e000701bd01acbd02000601bd019b1eb3230c9f06001a01bd01d001000604be01a328fb09861c87cde4d7f710eafbbcb4e10c83a1ab93b307d3c3e1a3cf05cea99491cb02c6c1a0b6c501c3f3f9edc366cf82f09d2ed2bbbed31bfea3d8e509aa8bf2f708e298f6f908a7ae839502f688a7d302e2ba818701e0b897e55c000901c10180e0d903000901c101ede99f03000501c101aed36edfe924f5a31ebd911693950e000701c101adc902000601c101af1eb3230ca306001a01c101c50101000001070081000cab298309861c99f2ecb9df10f5f88defb90c8b8cd386bb07d8c29dc9f705d1fdafa59302c89689edfd01c4f3d2dbcb6791f4bc952ef0ef8fdb1c90c2d69d09b0969cdf08e7f4b29108ace391cd02f7fc90db02e4a185ef01e1cabd9d67000802f7012296f5f104000901c001f0fec702a3efd77cffdb6fa881258dab1ebd9116a1cd16000701c001afe102000601c001d71eb3230cab06001a01c001af0101000014a502000caf298709861ca385b0aad310fbb6b6cce50c8f82a6ffff07db81bbdd8b05d3e7bceef702c980bec9d901c5b3bf92cf67b3ada2912f8088f89f1c99d294f909b39bb1d308eae28fdd08afbdd8e902f8f6859f02e594c8a301e293cff966e681b76a000501b701bc86c903000901b701f2c99b02a3efd77da89f6fcc8d2599af1ebd9116a8e916000701b701b0ed02000501b7013deb1eb3230caf07001901b70114a401020000000cbd299509861cc3869df5e9118ed0c593bf07e3dee5a09105da9aecb19502cbf4f78adb01c792fad39d68a8b487832fb5a3a68d1cb9c8b0bb09bdedbae908f4e297a708b8fad28b02fca0dd8d02e8a8f0d901e493d1bb7db4feb13ac3b2b920e0e7ab0ffb8de108ae99bf04f88ec102a3efd77eb68d70cab725c3bd1ebd9116c28b0cb0a1068c9d03b4d701d4e56fbb3eb11eb3220cbd0a9109cd0983038101e701a5694d372321150f0b070503011313ff010101bb00270101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block34 (.nil))
      21 1913 0x6e0a2e02051115010301140418190e0f000907870117970200040006028e011aa2fec3d1a30fe1e5c297950ba1a3f8b58f079596efc4db05a0ccc0dd8703e0b6d2e78502b1dcfac1c902a0a0e4f18301b7b7e38ddf018383a29c8d608af6fb813d92cbd9f546001901c80106edf2f4d705000a01c30102a4d0fc9d05000501be0101c7919cc501afca97ab01968df9cb018e9ecb9f7db4feb15fc387c75ac281ab20003901a2012f01001b01a20117960104070d03090d0a05040426050105010210054ee8fbcaf3e90bbf289709862bd6b689af1a9aa0b8e908de8ae8a3089ae1d38d07e3d68ed902dea0c6af02cbf284f301d293c3e949000501e80186c1a31febd7ed138db4db09bde2f104c69eeb02cb83d974b9af6eabf322c8bf1ebd9114ded926000701e801929d02000601e801bb1eb31b0bbf06001901e8010bcb01040000080460183f212a1b0603060307030e15000808dc01ef02000bc928a109861ab9ecedabc50fefc1a880c30bab8a8aa4f9079bb4faf4cd05a595e2d5c103e3d8d8e1d302b3e6fea6ef02a29bceede501b8d7b297a90183f5a3ec8b60dec4f9f72bfcb6ced91ab18795cf08e5d7dcc508a1f3fd8b07eab8c0df02e0d1a9d902ce92eaf501d3cab2cf72000501d201c3bbc52087b2ab139e84cd09c6838704ca99bd02cda3df759ed96f8bf522e6c91ebd9114f0df26000701d20194fb02000601d201ed1eb3260bc906001a01d201ee0102000016e702000bcb28a309861abeb68fa3ff0ff2a0bcaf990bad84f4a1db079cd4c9fe9705a68ae9bab303e4aca6e0c902b49c98d4dd02a2cde486df01b8f7a8b2eb01848c8ac8f160efa1acf52c8483c2fb1ab5cef4fd08e79aa6ff08a3aaebf107ebe5e4ad02e18ea3fb02cecccc8f01d3eefbfd7db4feb146cfd3ff208cf7d113a1ae9709c7d6a504cafee702cdddad75b2fb6f9f8f22eccb1ebd9114f4ad01a3000701f70195c102000501f70139f71eb3260bcb07001a01f701e6010200000f040a121a291d021c080106010202140005059e010e01070203120316011814040106123110000c08b401cf28a709861ac7c8d394f30ff7dee58cc50bb0fac89b9f079f93e891ab05a7f4f7849703e5d3c2deb502b586cdb0b902a3b28eb8d301b9b794e9ef6190da92f12c939dabbf1abedeb3d908ea9fbbf308a698c9bd07eec0abc902e28898bf02cfc08ec301d4b88ed960c886d76c000501df0198829d03000901df01ccc9bb03000501df01dbbf68e9ed22f8cf1ebd9114fbc90e000701df0196cd02000601df018b1eb3250bcf06001a01df010508a8010919171e050b030e0a0c0e170c0d000b06d501d128a909861acc91f58dad0ffabdf9bb9b0bb2f5b2988107a0b3b79af505a8e9fde98903e6a790ddab02b5bbe7dea702a3e4a3d1cd01b9d78b85b161a1b6c5ef2c9aea9fe11ac3a6938708ebe286ad08a7cfb8a307efedcf9702e2c592e102cff9efdd01d4dcd88760d8d6c96c000501c8019dc7c303000901c801cdaee502a3efd775efe168fbf322fed11ebd9114ff9716000701c801979302000601c801951eb3250bd106001a01c801cf01000506c9010b28ad09861ad5a4b8fea10ffffca298c70bb6eb8691c507a2f2d5ae8905aad48bb2ed03e7ceacdb9702b6a69cba8302a4c8ce83c101ba96f7bcb561c2efabeb2caa8488a51accb5d1e308eee79ba108aabd95ef07f2c896b302e3bf87a502d0edb29101d5a5eae360f9f6ad6c000501e001a8d28f03000901e001cef9b903000501e00198a5699fff238ad51ebd911586b30e000701e001989f02000601e001a91eb3250bd506001a01e001c10101000007011802171911021d090f0c0a01010115000a03aa0116ab02000bdb28b309861ae3809ee7cf108899dfa4c90bbcdbc487eb07a6d1c2cae705adb39fe1c303e9c996d7f902b7c5ebc3cd01baf6da8efb61f584c4e52cc0eae58b1ada8cefed08f3aefacf08aee1e2a107f6d0819d02e4f5f68b02d29ad5df01d693c6ed61abe6836b000501ca01b9a28103000901ca01d1a9b702a3efd776d58b69d691239cdb1ebd9115919d16000701ca0199f102000501ca013ac71eb3240bdb07001a01ca01aa0102000001070081168102000be728bf09861afeb7eabaab1098d4d9bccd0bc8bcbff4b707ae8f9d84a305b2f1c8beef03edbeead1bd02ba8589d6e101bcb69fb48762d9aef6d92ceeb89ed71af5bbac8108fcbeb9ab08b7aafb8507fedfd6f102e7e3d3d702d4f59cfb01d7eeff81628fc5af74000501d701dac1e503000901d701d689b302a3efd777ced76ac2b523c0e71ebd9115a6f116000701d7019d9502000601d701831eb3240be706001901d701168001020000100305061213052f01041319060609041017000a01c4010bf328cb09861b99efb68d8710a98fd3d4d10bd49dbbe18307b5ccf7bddf05b8aff19c9b02bcc4a7e9f501bdf5e4d99363bdd9a8cd2d9c85d8a31b90e9e8950985cdf88708bff493e90886efacc502ead1b1a302d7cfe49701d9cab7957db4feb13ac3b2b920fbe1c90ffb8de108ae99bf04dae9af02a3efd778c8a36baed923e4f31ebd9115bcc50cb0a1068c9d03a0b901d4e56fbb3bbf1eb3230bf30a9109cd0983038101e701a5694d372321150f0b070503011315d7010101ba00230101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block35 (.nil))
      23 3040 0x1d0a0c2410070f0a1802020e06010e00061ea5010a0414400e0e0a1c0a0404030c0d000c21940106029d0119959fa7bb9d0f8cdfcaf0ab0ae4c4a399b106eec2dc9be518000602850103cc96e188bb06000601ff0102948dd3ebbd06000601f9017dc0b1dfb305000501f4013ac8dbbdcb05001901ef010506f4010a01ea010506f4010501e50101bedef2fb0500060da1018fe48ef501889f9ba17db4feb15bbfdaf956d9d7954fe7c4e5438ccb9d3fcaa6a93ac3b2b92ff6daa729003501b9013301001b01b90119b701040b0c021016010401012c010102010110054bbfddf6b1d70b8127d9098605849feea5b902a4ebc9b3f701afda92b8e15c84c6cebf29eae5f591198cf0acd708aefae49d07eebce8b307b9dabee702cfbef89102bdf3bfcd01c9a5e1d760000501da018ccb9d1ebff3d312a6abe5098acecf04add9d502bd89e76fc59169d8cd218e811ebd9113eee726000701da0181a302000601da01851eb31f0b8106001a038401db010303000603ac0118ef020004000601d80119b5a09586b30f9ff9d9b7850af2a08982df06f7a085deeb18000601c00103d0e08380f506000601ba010296ece89a9306000601b4017ee080e8fd05000501af013b9399fde505006501aa01270b8f03001a03bf01ee010cbd024c9fe0bf93990b8f27e70986058ad39de7d702a7e081f4f901b1b9cdf9af5cf9cdb3b12aa080a2ff19ace6c89908b9ccedb307f8bceffd07c397b88902d2e9cfff02c187e88301cba5e399500005029501e1f6b31ee6d8dd12bdceeb099695a104b39efb02c09d8970d2ff6adf8321b88f1ebd91148889260007029501858d020006029501cb1eb31f0b8f06001a03bf01b701040000101c10142103210f060707050c0000001b011a16190117010e0628020106020225000806b1010107008100000007000601ec0119beb2d8f7a70fa5b88294b10af695dcfca306f9dfa3f1ff18000601d40103d2879efee106000601ce010297d192cc8706000601c8017f8dcea2c905000501c3013ba8be909105001901be01050391010a01b9010506ad010501b40101c196e6a105000506ad013d01aa012b0b9303001a038201db010caf024cbb988ae5f50b9327eb0986058cbdabb1bb02a8cab6d0d501b1f9bab0b35d9b8699ad2aaf9a8bc319b5f686f508bcd282a707fbaacdc907c5f1ffa502d3e3c4c302c1fbaab701cbeef5f57db4feb143faa7a71ef1e3a912c4a1ff0999bbdd04b4e9cf02c190a570fbc36b85b721c4931ebd91148fa57b000801d8019901000601d801df1eb31f0b9306001a038201ad0100050aff010601dd0119c2fbfaefe10fa89796c3870af890c6f98506fafef2fbc918000601c50103d2daecfdd706000601bf01029883a7e58106000601b9017fa4b4ffaf05000501b4013bb39099a705001901af0105039c014c01aa01280b9503001a049101d1010cab024cc8f3f0cfa30b9527ed0986058db2b296ad02a8ffd0fec301b299b0cbf55dabe2ccab2ab6e6ffe519babde6a308be94cce107fce1bcaf07c79fa2f302d4a0bee502c2b58bd101cc93bfa350000504910186bfe11ef7a8cf12c7cbc9099b8efb04b5cef902c1c9f3718fe56b98d121ca951ebd911492f326000702e70186df02000602e701e91eb31f0b9506001a049101a80103000005110601040f05185a1a0418160803101016000a0493010602d20119cc8ebee0d50fadd5bfa0b30afc869af2c906fdbe918edd18000602ba0103d48288fbc306000602b4010298e7d296f506000602ae017fd282b8fb05000502a9013bc8b4abd305001902a401050494010a029f010504940105029a0101c1fee2830500070494019dcced018ac8a1b90800050494018799d15896db8d0700050494019ef0d540d4f681070005049401df99cf2e988b9307000504940182b39b1db29eaf1d9fc2c91bdba0a50f0009049401ce9edd11d1abe90ffb8de10da5cce70cccb1cb0bb3aeb309dfebc3099eb5b708ae99bf069a8a9f05f0b9a305a984cb2f002901aa01440b9903001a03ec01bd010c9f024ce4abbca1ff0b9927f10986058f9cbfe09102a9ea85da9f01b2d99d82f95dcd9bb2a72ac680e8a919c3cda4ff08c199e1d507ffcf99fb07c9f9ea8f02d59ab3a902c3a8ce8501ccdcd1ff50000503ec019ef0d51f82b39b12ce9edd099eb5b704b799cd02c2bd8f71b8a96bbf8521d6991ebd91149a8f26000702c20187eb02000502c20137fd1eb31f0b9907001a03ec019e010300000218053e010101020e0a16020507080301011218000a0fde010602ab0119d9eaa4ca830fb5f2fcacb50b81f6d8e8ef07819cfeabbb18000602930103d5fcf2f8a5060006028d010299fe91e1e3060006028701018096b6cfad0600050281013be8aac79505001901fc010509c3010a01f7010509c3010501f20101c2e6dde501afca97ab0192ebfcab018b92c2ff7db4feb15db989a758c5fc8b4fe7c4e544c3ba8340f7c9f73ac3b2b930f9a9b92eb0ebd529e6ffbb1f93838d1dc1fed91daf98ef1bea8db31acd96f7198accbd54003101aa013a01001b01aa0118a1010c91024d8dbeedde890b9f27f709860591fbd48ee702ab89d4e3e901b3b8ffd5bf5dffb0cba12adce7c58f19d1a4c38908c5e1c1830883f3e6ad07ce81d4f902d6d1a28f02c4d5f1d301cdcaae8951000501d401c3ba831f93838d12d89bbb09a3af9104b9c9cb02c3e9f971f58f6bf8d321e89f1ebd9114a4f926000701d40189bd02000601d4019b1eb31f0b9f06001901d4010c9002000502f8010601d90119ec8facabeb0fc0efcde78d0b89e280dbf707869bbad1e30595cfefa2af03d8cbaaf3fd24000601b501029bc6e6c5cb06000601af010180f1d1c2c506000501a9013c92f2ebed05006501a401270ba703001a02f801fd010c87024dc4ae8583c10ba727ff098602acdebe9ba101b4b8d8c3c75ec2a297992afb9b969719e3c3c0c108cbebeaeb0889cfa1c507d3b6e3b102d8c58b9702c6bcf6bb01cedcd3c17db4feb144f49beb1fa998a512e5c1e309a9fc8904bcdef302c5d0b172c6976cc5bb2280a71ebd9114b3b175000701d4018bd502000601d401c31eb31e0ba706001a02f801fe010300000006000601d90119f5a1f09cdf0fc6adf6c4b90b8dd7d4d5bb0788dad8e4f70597b9fcec9303d9f2c6f1e924000601b501029cab90f7bf06000601af0101819f9efc9106000501a9013ca896fe9905006501a401270bab03001a038501eb010bfb024ddfe5d0d69d0bab2883098602adc8f2f6fd01b4f8c4facb5ee3dafd952b8ab4fedb19ecd2ff9d08cef0ffdf088cbcff9107d691aacd02d9beffdb02c7b0b8ef01cfa5e69d4a000501e1018cccdf1fb4a2f112ec94f709ada2c504bea9c702c6c3cd72eedb6cebef228cab1ebd9114bacd26000701e1018ce102000601e101d71eb31e0bab06001a038501f50103000017e3020009000601e30119f9eb9295990fc98d8af38f0b8fd2bed29d0789faa7eec10598af83d18503dac694f0df24000601bf01029cdda690b906000601b9010181b685d8f706000501b3013cb2e987af05001901ae0105039d010a01a90102a4d0fc9d05004201a401290bad03001a039801e2010bf3024dedc1b6bfcb0bad2885098602adfe8da4eb01b598bb968d5ef4b7b0932b9281f2fd19f19adecb08d0b3ca99088df3edf707d7bece9b02d9fbf9fd02c7ea9a8901cfcaafcb4a000501f40198e5991fb9e89712efbec109aef5e304bf8ef102c6fd9b7382fd6cff892292ad1ebd9114be9b26000701f4018da702000601f401e11eb31e0bad06001a039201f1010400000d0101021b1818700e080a1718020e14000903810117c9020004000601de011a87c6f7fec70fd1aac7ff910b95c2fcc8c3078dd9958b9f059b8e97ffdb03dcc0feedc102af9ddcaeb5029df3e5dba730000601ae010181fab9efa906000501a8013cd2dfa2f105001901a30106edf2f4d705004c019e012801001b019e0117c8010be7024e96d4e7fbd50bb3288b098601b5f89de8d35fa6ccc98d2ba8e8cfe319fef1fcd508d4fba9c7089298baa907dbc6b98502dbb2e8e302c997bdd701d0b88bd57db4feb145bdaec71fcab88912f9bb9f09b3efbd04c1beef02c8aa8573bfe36db8d722a4b31ebd9114c9850cb0a1068c9d038ef901d4e56fbb38ff1eb31d0bb30a9109cd0983038101e701a5694d372321150f0b07050301130be4010401a200250101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block36 (.nil))
      18 2145 0x1120704110f018202181602020b0c0f000603da0168060a161504011319040a0e1602020c040103031415000518011a060202150330080b04012e1006010201011213000d17b7011e87020004000601d80117cc87d287a506000601d2010a8ea7eca7d906000c01cc0103afb7f9b7f306000601c6010282eeafa1c506000601c00175d589ecab05000501bb0136f4c0aa8305006501b6012701001b01b6011e86010f8b0246e496f695ef0aa9278109860e9484caeae306b7d3c4f6ad04dc81c3cea10292c6c1d28f01a4ddc0fe8956a4e58b97279cadf9b917c49bc8ef07ec8998a507afceddab06fe929fff02bac4f4b902aa868ad501bcdcc5ef7db4feb13ef497a51ccc8acb119486ad08c280a7048aef9d02a9a2ff68c9b9638bd51f85a91ebd9112cfff08bbd1068c9d02e99b01910006028901cd1ce7210aa90600190289010f83010400000133010c08030f0703182501050614000614011703180504190e070102174603010e0f000b09fd011dd5020004000601dd0117d9e3b7f0d306000601d7010a9498aa9dff06000c01d10103b1b2e3b4d506000601cb01028484eeecb306000601c5017699be82dd05000501c0013794b6c5c505001901bb010506ab014c01b6012801001b01b6011dd4010eed02478daaa7d1f90aaf278709860e9ca287f6e506bbb2b2938b04dee0d7fcf70293e690dbd901a5bda3d0cf56d6faa49127b394d69f17d1f2e6f907f0d0f7d307b3f3a9dd07829a8ae902bbfbe39f02abb3aea301bdcaa1f97db4feb13f98e0d31cdcdabd119e838b08c6fa81048d9f9b02aacfe969869f63c5a31f97af1ebd9112dae908c0c7068c9d02eaed01d4e569cf33eb1ce7210aaf019d001901e7010eea010400000a4714052009091203020a11000a06d6010601d80118a7c0f8f0ad06000601d2010ab5c0b3e78106000c01cc0103bcc091a2ab06000601c601028ad9d794cd06000601c001799d90aca305000501bb0138c9a9e1bb05006501b601270ad103001a03a701d7010df10248f6c2ead1870ad127a909860ecaf3e2909b06d0cbf2b5f504eea6cbb089029aeed0e7a701a9dbfda4b158f39d86ef28b4b08ee1189fb6bc87088abce9ad07cc9885a307999be89702c48881e102b389a2dd01c2b881877db4feb140e880ad1dbaf4c311d6c5f508e380ff049ad9e502b2a3976bdee1668bdd1ffdd11ebd911398970cb0a106b2dd02f49301dfa56fbb35951ce7210ad1019c001a03a101eb0100050dc4010601f60118b59cded9db0ed3919f9c9d0abbb0f1dda712000c01e40103bebafb9f8d06000601de01028bf096dfbb06000601d80179e1c4c2d505000501d30138e99ffcfd05001901ce010503d2010a01c9010503d2010501c40101b98790cd05000603d2018bbfc2c3018497b0b709003d01b0012d0ad703001a03e601af010dd902499fd69c8d910ad727af098606d4aadfd2d304f185dfdedf029c8e9ff0f101aabbdff6f759a5b29fe928cb96ebc718ad8dda91088f84c8db07d0bcd1d5079da3d38102c5bef0c702b4b6c6ab01c3a5dd9156000503e6018cc9db1dcbc4b511e0c2d308e7fad9049d89e302b3d0816c9bc766c5ab208fd71ebd9113a38126000702b601f5e502000602b601b31ce7200ad706001a03e601d7010300001301040f0819181302022a0601021601101600051201130e0a18052b1503290502010c0d000b09fe011b890200040006028a0118c2f8c4c3890edbaedca89f0ac1a1afd3cd12000c01f80103c0b5e59bef06000601f201028d86d6aaa906000601ec017aa5f8d98705000501e70139899698bf05001901e2010503b8010a01dd010503b8010501d80101b9ef8caf05000503b801018c8df2810184e1d1fd7db4feb15994bcf554be91a14fe7c4e541b193893dfaaee53ac3b2b926003501b0013201001b01b0011b88010dc50249c8e9cdc99b0add27b5098606d889ccefb104f3e4f48db5029dadeefabb01ab9bc2c9bd59d7c7b8e328e1fdc8ad18bae4f89b0893cca88907d4e19e8707a1abbdeb02c6f5dfad02b5e3e9f901c493b99b57000501ea01b193891ddc94a711eabfb108ecf4b3049fb9e102b4fceb6cd8ad66fef920a1dd1ebd9113adeb26000701ea01f7b702000601ea01d11ce7200add06001a039a01c4010400001ad7020009000601ec0118d59dcca4f10ee6abade2f70ac98cd7c6d512000c01da0103c3849d97c706000601d401028ecfab8e9106000601ce017b8193cc9f05000501c90139b3debd9705001901c4010503ad010a01bf010503ad010501ba0101baf9dc8701afca97ab0a003d01b0012b01001b01b0011ad6010dad0249ffd8e4eed30ae527bd098606dd888995d904f7b98fa0fd029f82d8b1f301ac9b9bb7c55a9ab984db2980b199b518cd83f5d30899d6d1f107dabcd99f07a6e0cca302c8e9c8b502b7caeee101c5a5ded37db4feb141e1f4f11df2a9bf11f7e5d908f3c1ab04a2cf8902b6e3a36da9b567cbe120b9e51ebd9113bca30182000701f301f9cf02000501f30135f91eb3200ae507001901f3010dab010400001f1c010513080e13070a0e310c13000a0394010601e20118feb0fde0fb0eff83e586fd0adade91a9c712000c01d00103c8f4db8ded06000601ca01029292e9eedb06000601c4017cceb08fb505000501bf013a93c18fdd05001901ba0106edf2f4d705000a01b50102a4d0fc9d05004201b0012901001b01b00119ed010cf9024afb92f9a2f10af727cf098606e8a4d0ebf304ffd6ccacff02a2e1c5ced101aebac3af975bb0f8cfc929c4e5afe718f689cff108a7adeffb07e7aabeb507b2f88ce102cd8e94e702bbd2d9cb01c7eef2f17db4feb142cfd0fb1ea499951295dbf30982aeb904a9df8302bae9e16edfe768f8cb20eff71ebd9113dce10cb0a1068c9d02fec501d4e56fbb36d31eb3200af70a9109cd0983038101e701a5694d372321150f0b07050301130cf6010301b4001b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 262 0x10f90200053a01eb0214041305180e0801010f051c03010c09100510e91600051901db020c0107130113207513091c0804090e0510d91400052901cf0100050601bb0100052301a902021d13030217011601190a05090f02050201120510a70203000010a11e000506019d010005060199010005060195020100001093020203040414180f09162f030c01010a0110050200001087021106030726032e01180c190a01020e0510853200051701f90206130107302a0501170116030c050ff71200053101f10100050601eb0100050601d70100052501d5020f020402190f0405040c0701172804040117010114050fd3020300000fc3020100000fc102012800430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block38 (.nil))
      35 290 0x12f70200050601eb0100051f01e1021a06181c2b050f051708100203010e0512df1400051b01dd0100054701ad0217034e260614030613010a0512ab0203000012a70206031305010f090f09482a0630041302100512a502082a2027011716020e0407010c0512a30205000012a30201000012470006019e01fb02212908022a0302011813051202011000055201f90100051901f7021b0918090f041f0c0118180e0a010e0511f51400053901e5021622041817010f021c0c0f0206050b01100502000011d71900052101cd02011008070d1c151b1803090205020301100511cb1600052501c30100050601b90100051f019d020e030e0d0711147b191b090606010e05119b0203000011951a000506018f02010000118b02010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block39 (.nil))
      36 343 0x15c10273011c130516020e0a070b1d01020b0c1005020000159b021d0104021c121a12030312200c09010110051599020502030116031a140278281c043d000601af01158902040c0106010a0e182f0f0a17010d050401021500063701fd021a05040107113a0c0101170118020a0b0101120514fb1800053f01eb021c0e0a17011811010a0c0817030b091100054b0102000014d50500050601c90100051f01b3021f09060e4106250c020c030106010e0514b10203000014a90201000014832000053301f9020e0c210f18110403171108020a0307010101120513f70202011737011601190f090d0803010e0504000013eb2e00053601e502090117210906072c0a06040d00063601e30100051701db0212040c1929010717013002170c0513d91200051f01cd0100051f01c9023b0b060b04091817010c0a0101010e0513c70203000013b90201000013a302012200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block40 (.nil))
      36 411 0x19bd021c020514291a05180e03010203020e0519bb020512020530150217020711030f050101100519b90205000018f5021208060217031e0c1b180201240a0201100518f34500054201e1021303062808181511210116030c0518df0206170742181202060b010a010c0504000018d70201000018c3020e0a16471512020c080806010c0518c13d00051901a702030201091b1e66150201320a020b0e0518a50203000018831a00050601f10100050601e70201000017cd0204051914011b11040a0c1d020a0b0101100517cb02030000179b020d030802070b4c02140319020f010304100517993700051d01f3020f061b17012d03130517010d010602010101120516ef1800053501ed0100053501dd02060f050e051c0f210d2301020b050304100502000016d502080a34312a130101040301030c0516d12a00052101c50201000016af02100701161c0c0c113403020c03010601100516ad0203000016850215051e101c1106013011040101020e0516830203000015dd021d1906170b1f030102120718020c06020102120515d902035400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1297,2,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block41 (.nil))
      22 1279 0x1fc502000a9526ed098601eaec8dc8e1d34ea484c2f5f149c8dba8f59f45db80fbf8a318c2f3e2fcb5179eaafed2e10edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d954fdc98dab28e1f5d3891796ce8fa30893caddb507dcefafe102b5e3ade56b000601d101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b1bffb0482f9f902a4e2f366fee561cbd11ec9951ebd9112abf308ab9d068ed102e3df01d5b969cf32e91ce7260a9544001a01d101c401000604f6019726ef098601eb9aa8c682e14eb3b897abcb49d798a1cce545e8dce1e1d118c7ddb5eef717a2f4a0cb9b0ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c3558ea5c0a928e9f8b1d3179b95eed108959889f707deb1fa9b02b6a0a88766000701d10193b1d154ced0df3e86bb9b1c9a9af510f6909308b393990483dfa302a59cc167938761deeb1ecf971ebd9112afc108acef068feb02e4a501d5e369cf32f31ce7260a9743001a01d101b101000604f6019b26f3098601ebf6dec0c4fd4ed29fc096ff49f49292fbf1468494adb4ad18d1b0dbd3fb17ac86e4bc8f0ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9755afdea6a528f9fdeee717a4a5adad0898b2e2fb07e1b78f8f02b79a9ccb66000601d401badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b6b9d50485a9f702a68fdd67bbcb62859f1edb9b1ebd9112b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b44001901d4011f8b010100001ea102000aa726ff098601ee8c80b08bd14faed5bad99b4acaffe7899546d6bb90acc118eeaacd838717c7beb08eeb0ef5b394ced13b000701d101fcbbdc9a9b02a1a6e48bf501adcabc8793569488d89929aa8ea6a317bfd3e9c108a282ee8707eac6cdeb02ba87fa972f000701d101b7fcc103000501d101e7feeb1cc6c5a51190dce308c0ad89048a89f302a8e9b168b59762f8bb1effa71ebd9112ccb108b9ff068c9d02e8d52f000601d101c31ce7260aa706001a01d101a001020000000aa92781098601eeba9badacdf4fbe898f8ef54ad9bcdfe0db46e496f695ef18f3949ff5c917cc87d287a50ef8a5dff9df37000601d10104fdb79ffdf502a1def7a1fb01adec94adfd56a4e58b9729b29184ed17c49bc8ef08a3d09ac907ec8998a502bac4f4b930000601d101bcdcc5ef7db4feb13ef497a51ccc8acb119486ad08c280a7048aef9d02a9a2ff68c9b9638bd51f85a91ebd9112cfff08bbd1068c9d02e99b38000601d101cd1ce7260aa906001901d1011e8f01010000000aaf2787098601efc4eca590894feca48cb0834b84f3c9e7ad478daaa7d1f91981d198cd8f17d9e3b7f0d30f80fdc1fb8909f6e5f4cec10580a9eba98302a387b0e48d01aed19da2bb56d6faa49129ca99a0cb17d1f2e6f908a8b8a08f07f0d0f7d302bbfbe39f02b4e9b9a101bdcaa1f97db4feb13f98e0d31cdcdabd119e838b08e9b4eb048d9f9b02aacfe969869f63c5a31f97af1ebd9112dae908c0c7068c9d02eaed01d4e569cf33eb1ce7260aaf0a9109cd0983038101e701a5694d372321150f0b07050301131ddd010100001bdf021507111e012a03071414061003040e051bdb020300001bb7020100001b8f0202111e2a010303090d0101180213030110051b8d021e0402080d1b180e073102030b04040310051b8b020500001add0201000019f5021a0802151b1e0b0402190c0c020c0308100519f1020302c500290101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1297,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 283 0x10f90200053a01eb020c0805071117190f0916021b08080501100510e91600051901db02080506240c01302d1305010101010e0510d91400052901cf0100050601bb0100052301a902360b060f09190429010101180b11121100056a0110a70203000010a108000506019d01000506019901000506019502010000109302140411072d020117010d080601050c0201011205020000108702040f0c100503040f0b0b1f1813010302100510853600051d01f902072906011811071813050c0107010101010112050ff71800052b01f10100050601eb0100050601d7020100000fd50238130515070d06012e05090108040e050fd31a00051701c502140414270504581c17051c150c050fc3020300000fc302011a00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1297,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block43 (.nil))
      35 284 0x12f70200050601eb0100051d01e3020d0301310d030858181a27100c0512df1200051f01df0100054d01af020e1c420303140f0a0c01070105020e0512ab0203000012a7020f0302050b0e18183014140503010e0512a5022009031c18180a0a04042804090d0201100512a30205000012a30201000012914e00054c01fb02051e1e0d210228080c0d0a0511f91000051901f7020c0d1c030a20021a1a17010414010e0511f51400053501e502061208123e09012e0203060109030201100502000011d71900051d01cd02231e27021b1b0c05020101010c0511cb1200052501c30100050601bb0100051f019d02030c1623170101011819050c06020e05119b0203000011951a000506018f02010000118b02010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1297,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block44 (.nil))
      36 364 0x15c302080402111e300b0d140f060205020e0515c10210020c02220e041411060d0a0217010207070801142b00052d019d021b0104140c0b012c030112061d050c010101120515990201041505061817190c0c1a070f010e05040000158b020a0e1404181615040c0d180207040606104000052f01ff020a1a1818041201012b05030809010301100514fb1600053b01ed020b1e1b11122a0806070d02010c0502000014d51500050601c90100052101b3026b0c011c0f051404150201060c1e0217100514b10203000014a90201000014852200053101f90201302803051107150601120101010e0513f7020c020612172c1a0201180202050a0501100504000013eb2c00053801e5020b0d0d2b101005021913050208070701100513e31600051701db02050418231e031408130503160c0513d91200052101cd0100052101c9020a030c0c170118170122200301010101100513c70203000013bb0201000013a302012400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1297,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block45 (.nil))
      36 438 0x19bf021208062b051712060111150a02140201100519bb0213170402190a0e1106120501091009070603120519b90205000018f50206080d100a012d02310208084100054a01f30100054a01e1020a060a0e1817120b141a0e0602010e0518df020a080409050a43043302070701010403100504000018d70201000018c50208090502280815031f2b0e0206010e0518c14500051d01a9020a0e130f0a0418110402011e120210050101120518a50203000018831e00050601f10100050601e90201000017cf02710402170a0f2a170807110210070e0517cb02030000179d021c0f1a03181404160101111e010a070205011205179b020502110717012b051507130102130103100517990205000016f50202132c202e0502070b0103010c0516ef6300053701ed0100053701dd0271060118182b0302040b0917010207070801120502000016d5020a081e4112081c0a010804030c0516d12c00052101c70201000016b1020209101b011808090631020f01040201100516ad02030000168502060e06170104080b0529020d0c180217100516830203000015dd0218100f0b04172007010803010c0515d902035000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block46 (.nil))
      22 1966 0xa9526ed098601dec48c88d3874a96d9adc6ad45db80fbf8a3428797e88f97179eaafed2e11682b2cdafdd0df8ccff988706ab97ae96c904d2eeffddad028eb2ba87c301a29ea2eaf550c3a38fff26d0aceee515fb89ca9707dcefafe107a98398dd02b5e3ade502a5c4bed101b9eee8a376ebaced3dfaa2e11c94d5cf10f2e6c908b1bffb0482f9f902a4e2f366fee561cbd11ec9951ebd9112abf308ab9d068ed102e3df01d5b969cf32e91ce7260a9501b2001a01d401c5010100001fb302000a9726ef098601deeff0f79fdd4aa5a5d2b59f45e8dce1e1d1429497c7838d17a2f4a0cb9b1686dd97d6af0dfbac93c6dd06acb6fda09304d3e486c29f028ee7d4b5b101a2be9986b750d38fa78526d7f9e38715ffb2dc8d07deb1fa9b07aabbc9af02b6a0a88702a5fe9feb01ba93b1d17a000501d40186bb9b1c9a9af510f6909308b393990483dfa302a59cc167938761deeb1ecf971ebd9112afc108acef068feb02e4a501d5e369cf32f31ce7260a973b001a01d401b2010200001f8d02000a9b26f3098601dfc7bad4b9894ac2be9c9383468494adb4ad42ae9784eaf917ac86e4bc8f168fb2aca3d30e80eabca48906aef69bb3a704d5ce948c83028fd289918d01a2fe85bdbb50f2e7d59126e793cbcb168884fff907e1b78f8f07adacaad302b79a9ccb02a6f1e29f01badcc4ad76ebaced3e9eec8f1ca5a5c110fce3a708b6b9d50485a9f702a68fdd67bbcb62859f1edb9b1ebd9112b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b01ba001901d1011f8c02000604f901a726ff098601e1ce97ec858d4b9a87f9acaf46d6bb90acc142fc95bea2bd17c7beb08eeb16a9b1ea8bbf0e91a5b6bc8d30000701d401db8cbce9af029291a7a4a101a4bdcae2c751d1f0dfb52794e1859716a1fbebbd07eac6cdeb07b5fecebf02ba87fa9702a9cca9bb01bcb7fcc139000501d401e7feeb1cc6c5a51190dce308c0ad89048a89f302a8e9b168b59762f8bb1effa71ebd9112ccb108b9ff068c9d02e8d52f000601d401c31ce7260aa706001a01d401a1010100001e9102000aa92781098601e1f9fcdad1e34ba8d49e9ba146e496f695ef4389959d96b317cc87d287a516addcb4b2910e9484caeae33a000701d401dc81c3cea10292c6c1d28f01a4ddc0fe8951e1dcf6bb279cadf9b916a6a4fdb307ec8998a507b7b6ff9102bac4f4b902aa868ad501bcdcc5ef7db4feb13ef497a51ccc8acb119486ad08c280a7048aef9d02a9a2ff68c9b9638bd51f85a91ebd9112cfff08bbd1068c9d02e99b6d000601d401cd1ce7260aa906001901d4011e01000506ca011ddf02000aaf2787098601e2fdaba6b7e54bd4b98ce7f7478daaa7d1f943b094b9f29517d9e3b7f0d316badc93a6870e9ca287f6e535000701d101dee0d7fcf70293e690dbd901a5bda3d0cf5291a1bbcd27b394d69f16b3a0b39507f0d0f7d307bbe0918702bbfbe39f02abb3aea301bdcaa1f97db4feb13f98e0d31cdcdabd119e838b08c6fa81048d9f9b02aacfe969869f63c5a31f97af1ebd9112dae908c0c7068c9d02eaed01d4e569cf33eb1ce7260aaf79001901d1011d01000506ca01000ad127a9098601e8e5ddfecf9b4dccc9ffc58948f6c2ead187458d9087a4eb18a7c0f8f0ad1784b082b6f90ecaf3e2909b32000701d101eea6cbb089029aeed0e7a701a9dbfda4b1549ed0c3b328b4b08ee116fcdbe3eb088abce9ad07d49ecbf902c48881e102b389a2dd01c2b881877db4feb140e880ad1dbaf4c311d6c5f508e380ff049ad9e502b2a3976bdee1668bdd1ffdd11ebd911398970cb0a106b2dd02f49301dfa56fbb35951ce7260ad179001a01d101df01010000000ad727af098601e9e98ccab59d4df8aeee91df499fd69c8d9145b48fa480cd18b59cded9db1791afe1aaef0ed3919f9c9d37000701d401f185dfdedf029c8e9ff0f101aabbdff6f754ce9588c528cb96ebc71789d799cd088f84c8db07d8c7ddef02c5bef0c702b4b6c6ab01c3a5dd9139000501d4018cc9db1dcbc4b511e0c2d308e7fad9049d89e302b3d0816c9bc766c5ab208fd71ebd9113a38126000701d401f5e502000601d401b31ce7260ad706001a01d401b7010100001b9102000add27b5098601eaecbb969b9f4ea493dcdeb549c8e9cdc99b45db8ec0dcaf18c2f8c4c389179eafc09ee50edbaedca89f3a000701d401f3e4f48db5029dadeefabb01ab9bc2c9bd54fdd9cdd728e1fdc8ad1796d2cfaf0893cca88907dcf0efe502c6f5dfad02b5e3e9f901c493b99b39000501d401b193891ddc94a711eabfb108ecf4b3049fb9e102b4fceb6cd8ad66fef920a1dd1ebd9113adeb26000701d401f7b702000601d401d11ce7260add06001901d4011b90010200001adf02000ae527bd098601ec9bced0cdf74edec4f099fd49ffd8e4eed3468f8dbcac8718d59dcca4f117afd9e9b9ad0ee6abade2f709b495e1bcbd04f7b98fa0fd029f82d8b1f301ac9b9bb7c555bd8aa9ef2980b199b517a7f797870899d6d1f107e2d2b2ad02c8e9c8b502b7caeee101c5a5ded37db4feb141e1f4f11df2a9bf11f7e5d908f3c1ab04a2cf8902b6e3a36da9b567cbe120b9e51ebd9113bca30cb0a1068c9d02f9cf01d4e56fbb35f91eb3260ae50a9109cd0983038101e701a5694d372321150f0b07050301131ade0102000019f5021501060a0d0125060412060130020e09100519f1020301f300290101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block48 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block15 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1229component_11Block30 (.cons rankEight1155Head1229component_11Block29 (.nil))))))
      23 1943 0x1f8d02000a9726f3098601dfc7eec290914ac2cfc0dadb4684a4ccdfd5429497c7838d17ac8c99cac71686dd97d6af0e80eddc939106aef7d8b79f04d5cf9edbdb028fd2c892b501a2feaba4d350d38fa78526e79ccbe315ffb2dc8d07e1b8f5c707aabbc9af02b79ae4e302a5fe9feb01badcefd575000501d1019efac71ca5ac8910fce79f08b393990485aaef02a59cc167bbe361deeb1ecf971ec99512afc108acef068feb02e4a501d5e369cf32f31ce7260a973b001901d1011f8c02000603a5019b26f7098601e09fdae8b8ed4adff3cdbdcf469fe782cfa142ae9784eaf917b5a2abc58b168fb2aca3d30e86ae9a8fed06b1b7f4cd8304d7ba88dacf0290bda6ef8101a3beb0f5e750f2e7d59126f6bcb4b7168884fff907e4bfa48b07adacaad302b89589b702a6f1e29f01bba69fa176ebaced3eb7b58b1cb0bb851183bd8308b6b9d50486f69302a68fdd67e4b762859f1edb9b1ec99512b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b01b0001901d4011ee702000503a501ff02000aa72783098601e2a79fdbb3814bb7dff3e6ab46f2aea49e8542fc95bea2bd17d0e4e1b4d716a9b1ea8bbf0e96efd4868134000701d101dcfac6d7ab0292fdc384e501a4fec1e9a351d1f0dfb527a49beeb316a1fbebbd07edd2afd707b5fecebf02bb83f7b302a9cca9bb01bd82ae8539000501d10180e4d71cd1e7f91197beaf08c0ad89048bd7ff02a8e9b168deb362f8bb1effa71ec99512ccb108b9ff068ed102e8d52f000601d101c31ce7260aa706001a01d101fe01000608a101a92785098601e2d395eec7af4bc6b1fa97e547808fbf95eb4389959d96b317d5afeab1f916addcb4b2910e99cff384af30000701d401ddeffbd6e50293b2f2b38b01a59ec4d1ed51e1dcf6bb27abebe2dd16a6a4fdb307ef95c6f907b7b6ff9102bbc189dd02aa868ad501bda785eb39000501d4018d81f91cd7afb7119ae9a108c280a7048cbdd102a9a2ff68f2dd638bd51f85a91ec99512cfff08bbd1068ed102e99b2f000601d401cd1ce7260aa906001a01d401ed010100001dbd02000aaf278b098601e3d6f8a884b94bf2a88dac9347a9b38ffd9d43b094b9f29517e39185a9df16badc93a6870ea1f0cfffb93a000701d401e0d09ad5930294d380bdfd01a5fecd8bcb5291a1bbcd27c2dbbfdb16b3a0b39507f3df8cdf07bbe0918702bcf8c0db02abb3aea301be958d9d7de6bfb53fb1d9df1ce885f111a4e9f708c6fa81048eeec702aacfe969afdb63c5a31f97af1ec99512dae908c0c7068ed102eaed01d5b969cf33eb1ce7260aaf79001901d4011dbc02000501d401c302000ad127ad098601e9c1d0eddec74deb9af9f4ed4993a7d9f1e3458d9087a4eb18b18d9dfba11784b082b6f90ed0d4dee3c734000701d401f09c9fcbed029bdea5d18301aa9efcfdb5549ed0c3b328c4a9f9a516fcdbe3eb088dd598a107d49ecbf902c587f8a502b389a2dd01c384e1e339000501d40181cba11dc6c58f11ddc38908e380ff049caeb902b2a3976c89a5668bdd1ffdd11ec9951398970cb0a106b2dd02f49301dfa56fe735951ce7260ad13b001a01d401c2010200001b9b02000ad727b3098601eac5b3a79bd14e97918d899b49bccbaad99545b48fa480cd18beeeb8f3871791afe1aaef0ed8f5bbded13a000701d401f2fcbeca9b029cfeb3dbf501aaff85b79354ce9588c528db99d6a31789d799cd08929ede8707d8c7ddef02c6bfafa302b4b6c6ab01c3f2e99539000501d401a6a3871dd79bc911e7c3df08e7fad9049edfaf02b3d0816cc6a366c5ab208fd71ec99513a3810cb0a106b6ab02f5e501e0a36fe735b31ce7260ad73b001901d4011b9a010200001af502000add27b9098601ebc995e0d8db4ec387a09dc949e5eefbc0c745db8ec0dcaf18cccfd3eaed179eafc09ee50ee19698d9db3b000701d101f5dcddc8c9029e9ec1e6e701abdf8df0f154fdd9cdd728f289b3a11796d2cfaf0896e8a3ed07dcf0efe502c7f6e6a102b5e3e9f901c4e0f0c739000501d101cafaed1de7f28311f1c4b508ecf4b304a190a502b4fceb6d83a166fef920a1dd1ec99513adeb26000701d101f7b702000601d101d11ce7260add06001a01d101f401020000000ae527c1098601ecf8eeadaa934efdcfb9e3b14a9cf3e79fdf468f8dbcac8718defbf7dff517afd9e9b9ad0eec9794d39337000601d10104f9b2b1c6b1029ff3ff9fff01acdf99939955bd8aa9ef2990c984c917a7f79787089cf580f507e2d2b2ad02c9ebafc902b7caeee101c5f3cfdf7de6bfb541fbeff51dfe8ffb11feeffd08f3c1ab04a4a6ed02b6e3a36dd4c967cbe120b9e51ec99513bca365000701d101f9cf02000501d10135f91ce7260ae507001901d1011ac302000501d1010af727d3098601f08495d9e1b15081b1f3a0bb4b98ded9d5f547848b92bfad19889fc8c7a717d6d986958f0f84f9abc4b109b7f18eeff10581d38ec1bb02a3d4a9c0d501aeffb2c0b356cbd7f9a529d5989bc317cee9b8ad08aad1d2a707efcde88f02ce91d4c302bbd2d9cb01c8bde5f57de6bfb542e9f7a71eb093a9129cf1ff0982aeb904abb9cf02bae9e16f8bc368f8cb20eff71ec99513dce10cb0a1068ed102fec501d5b96fe736d31ebf260af70a9509cd0983038101e701a5694d372321150f0b070503011319db010101ce00310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1873,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1700 0x107008110a702000ed12ba30986098ab6c3f69706d4b98792b30383bcebfcdd01e8be8dcaeb79e3ca94f537ada1dafb219b949cfd0b8986deff0ab3ddb3f109f3e3849703bbf4bbfb03a6cbd6dd01be9fd0c773a0a3a557000901da01bbbbf303000e01da01cafb60ebcf2c81d11eab8b12eeb50c80b911000801da01bf01000801da01d101001a01da01a6010200001e09041d0c0507181701052202071207100000001f03022424090a0202010a2606100102102a000b079101d52ba70986098cf4a585b306d6a28a8cbf0384a6e1d79101e8fdd49ad77a84ef948937bcb2c3a721a49ea8b10b8c8a8dbb0ab6c9b8f509f6bdcbb303bcede8a703a7bf999101bed3d1a373bfe3f94e000901ac01bffbff03000d01ac0193f3a760ebcf2c8dd51eab8b12f3c90c83dd12000701ac01dbfb02000801ac01d501001a01ac01a101000601ac01d72ba90986098e9395cd8106d796cbc9c50384dbdcc4ab01e99db7c2cd7a95c1d3d337c3faf7bd21a8e3ae8b0b8dcbe4d90ab7ffbbb709f7eaef8103bdaabebd03a7f8faab01beedd1d173cfc4a34e000901ac01c29c8503000e01ac0187bd60ebcf2c93d71eab8b12f6930c85af11000701ac01dc9902000801ac01d701001a01ac019f01000505df010ee12bb309860994adc8b38706dbdd92fae30386e4c2e6ad01eabca88a9b7ae8de91c537e9e4fcab21bfbccacd0b959498ef0abf8dc88109fecda18703bfd9edab03aa99e0ad01bfefd3b7749ea5f54f000901c101cdbca303000d01c10194ecab60ebcf2cb1e11eab8b1383850c8dc912000701c101ddaf02000801c101e101001a01c1019301010000141c03090f18120401020a10000702f901108502000eed2bbf0986099be6ebe0db06e1989be9870389a2a3f5c901ebfafbf9df7bcccd8f81389797b5af21dadaece90b9e9ea4a30ac7d1d78d3b000601a601c2c5f2af04000701a6018bd5cb74fce7f107000901a601dafcc703000d01a60195e5af60ebcf2cd5ed1eab8b1392c10c97b512000701a601dee302000601a601200eed03001901a601108401020000000ef32bc5098606e3f5e0a099038ac194bd9701ecdaa5f1c17bfec4cddf38adf0d1f121e8a9fdf70ba2e3a9fd0acbf3ded338000601cc01c3fbf4f104000601cc01c1d9d6d575ac88ef08000901cc01e1dcd903000e01cc01a1f160ebcf2ce7f31eab8b139a9f0c9cab11000701cc01dfbd02000801cc01f301001a01cc01fd01010000061206170e1719040c3e0a000000721e0a0d0106120b0b021818100921000b04a3010ef92bcb098606e6d3a4d7ab038be08584e501edb9cfe9a37cb0bc8cbd38c4c9eeb321f5f98f850ba7a8afd70ad095e69931000601a601c5b1f7b304000601a601c2a7d7df75dba9ed08000901a601e8bceb03000d01a60196deb360ebcf2cf9f91eab8b13a1fd0ca1a112000701a601e09702000701a6010ef902001a01a601f701000505e7010f8b2bdd098606eeebf1fce1038fbcd6dbcf01efd7cdd0c97dc6a2c8d73988d5c3f9229ee6c2af0bb4f7c0e50adcfbfceb31000601ad01c9d3fef904000701ad0191dafd76e98ce707000901ad01fcdda108a99fe507000a01ad0193f960ebcf2db08b1eab8b13b9970989cf11000701ad01e2a502000801ad018b01001a01ad01e301010000010700810fe102000f8d2bdf098606efe0b3b9e7038ff1d1c8e901eff7b0f8bf7dd6f588a139909df88f22a3abc8890bb6b998830adeb1ffad3e000601ca01ca90d58f04000601ca01c4abdbab76f8ed07000903940110fefda708aa98e908000901ca0198a88f60ebcf2db68d1eab8b13bbe1098ae912000f01ca011f0f8d03001a01ca01e00102000004040111071304010632102a05020e00000013031123072304022c0b060408010e26000b01ca019d2bef0986039399a8b2b901f1f5cbb7ef7edc8984f139cce199bf22c7d3f5d90bc2c6d1f30ae9e293bd2a000601ca01cdf686bf04000601ca01c5fbde9b5cb19af308000901ca0190fdd708b382b907000a01ca01c9bf60ebcf2de69d1eab8b13d0b10994b911001101ca019d01001a01ca01cf010100000e171702051327081e0513010c000000060e0a0d0618060d04120532120105011026000a01a7010f9f2bf109860393cea39fd301f295aedfe57eecdbc4bb39d4a9cdd522cc98fbb30bc488a9910aeb9895ff06e9eb89ed03ceb2dcd502a3a3d8cf01c695dec95cbdac913aa0dec31abdb6cd11939ddd08b48fd303e49a8b02a2c2ed0199ddd560ebcf2dec9f1eab8b13d2fb0995d30688cf02e18101d3e76ef932b71ea11e0f9f0a8b09cd0983038101e701a5694d372321150f0b07050301130fcd0101019d00250101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1747,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block49 (.nil))
      32 2312 0x402120a0509180513120501120618061201121300070ed00111dd02000dd32aa509861f87c092be9d12d1a6bea5ab08bc9d90d6e5069b8cea8cb902e9b4b09cf701d8ec9cf7e171cafcefbf33d0d084911efd96b5d70aa9dce79d09da9295b3099ebec0e5039e868791038a94eaf701b1b9b9f570f681f93b9393a763000501bb0190edff03000d01bb0189d49160ebcf2986d309000701bb01998b02001101bb01d301001a01bb01dc01000501bb01d302000dd92aab09861f9593e8d1f712d9bf8bcae108bff9e2adcf069deaaec3cb02ead3a0e4c501d9cbc6efc371fcf4ae9d33e7a9a0d31f8ae5c6e50aaea1ecf709deb49cf909a2c6abcf039fbc89d3038bc28ec501b287baff71a7d48b3bad936100060bae0197f9dd03000e01bb0190d360ebcf2998d908000701bb019e8102001101bb01d901001a01bb01d201000504a601c902000ddf2ab109861fa2e7bee5d112e1d7d8f09708c3d6b484b906a0c7f2fadd02ebf291ac9301daaaf0e7a572aeebecfb33fe82bd951f98b4d7f30ab2e6f2d109e2d6a4bf09a6ce96b903a0f28c95038cefb29301b2d5bc8971d9a69d3bc7948362000501b6019f85bb03000d01b6018acd9560ebcf29aadf09000701b601a2f702000f01b601220ddf03001a01b601c801000a04a001f12ac3098612faa1c0e0b908ceeca988f706a8e0c0a09302efcee382fd01dcc8eececb73c4d2a99534c28e92db1fc1a28b9d0ac0b683df09efbcbb9109b2e5d6f703a59493db0390f79cfd01b4bfbfa772ee9cd354000a0ead01a8d502000e01b50182db60ebcf29e0f108000701b501b1d902001101b501f101001a01b501ab0101000011a302000df72ac909861382ba8e85ef08d2c8fadfe106abbe84d7a502f0edd3cacb01dda898c6ad73f6c9e7f334d8e7af9d1fcef19cab0ac4fb89b909f3dec2d709b6edc1e103a6ca969d0392a4c0cb01b58dc0b1739feee55e000901b501bbb4b303000e01b501bf9d60ebcf29f2f708000701b501b6cf02001101b501f701001a01b501a201020000119d02000dfb2acd09861387f596f49308d586dbeefd06ada787d1b102f1d7c9a4ff01dde7df96997497eee78734e7f897c91fd7fba7df0ac7feb7f509f6cac7db09b9c888fd03a7c3c2c903939882ff01b5c1c18d73c0faf15e000901b601c091c703000e01b601e7c960ebcf29fefb08000701b601b9f302001101b601fb01001a01b6019c0102030006049a01000dfd2acf0986138ad2dbaba508d6a5ccb6cb06ae9bc98eb702f28cc4929901de87c2be8f74a8c1a6d134efc0cbdf1fdcc0adb90ac9c08f9309f880ca9d09baf5accb03a88098df0393d1e49901b5dbc1bb73d1c0f756000901b201c2c09103000d01b2018cfbdf60ebcf2a84fd09000701b201bbc502001001b2010dfd02001a01b2019901000601b201892adb0986139b83f5f69108dddeefe49f06b3d6d1fcdb02f4caa5a1b501dfc696add3758cb0a48d359cf384e31ff7decfd50ad2ca9ac70a80c4d9a909c385829f03aaec9de30396acabb501b6f7c3cf74b4e59b54000908db01d0d7cd03000d01b2018df4e360ebcf2aa9891eab8b1299ed0bc5b112000707af01d3e702000801b2018901001901b201118702000604cb01932ae5098613a8d7cc89eb08e3f9a2caa506b89d99adf902f6d38bc3b701e0e586f5a175dfcce1ff35c2dd89d1208eb7ec970ada92cedd0a87d2e5f309c9e7b4a503ad9bccd10398cd91b701b7f9c5b57587c3b93aafcbd158000501b901dcc0bf03000d01b9018ed9d160ebcf2ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b9019301001a01b901f9010100000107008110e902000e9f2af1098613b988e6d4d708ebb2c5f7f906bdd8a29c9d02f990ecd2d301e2a3dae4e576c3bbdfbb35f08fc2d520a9d68eb30ae39cda910a9096f4ff09d1f789f903b087d1d5039ba7d8d301b995c7c975eae7dd3ae18cd566000501e001ead7fb03000d01e0018fd2d560ebcf2aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d11b000801e0019f01001a01e001e801020000030301030110020601181167181701210f01120000000106110710201302030b190c18010e2a000a0790010ea72af9098613c3fef8b19f08f0ae8896b106c1aaa890b502fae4d887bb01e3a2e884bd778685dde3368eb193ad20bbeaa59b0ae9a3b7890a95eeff8709d7ac98b103b1faaaad039d8eddbb01b9fdc98176acfff53b828dad590005049001f492a303000d01b20190a3ad60ebcf2b83a71eab8b12b8a30bddff0692e102e18101d6c91b000801b201a701001a01b201dd01000601b201b72b89098613d9eb9beaaf08faa58cd3a106c8ceb3f8e502fe8caef18b01e5a182c3ed788b99dab336caf4b4dd20e092d2eb0af5b0f0f90aa19f939709e296b5a103b5dfdbdd03a0dce78b01bbcdcbf177b1b0a53bc48edd58000501b2018786f303000d01b20191c4dd60ebcf2bb3b71eab8b12ccf30cb0a10699d102e18101d8b91b000801b201b701001a01b201c701000601b201c52b97098613ecf9faecad0982fda0c8c306cefdfea48f0380ff8aedc101e6ffb9dba778ffdb97b936ffefa1f720fff5fae10afffcd3cb0aab99a4e509ebd3aec303b988b6f703a3f18fc101bd83ceb378a59acf3bfdeff71abdb6cd1197ccf960000d01ac0192d1f760ebcf2bddc51eab8b12def90bf6cd12000801ac018b01000601ac01210ec503001a01ac01b501010000000ecb2b9d09860986d9f29fad06d1dbc2dba103829dfbb58f01e7dee3d38979b1d2d6973796c8beb9218dc58bef0b84c1d9a50aafbbacab09efdb99ad03babeb9b903a59eb38f01bdd1cfbd72f182a755000901c701b4dbe103000e01c7018eb960ebcf2befcb1eab8b12e6d70bfbc311000701c701dae502000801c701cb01001a01c701ad01010000650b0730052a0118010f0603160101011016000701b40110a902000ecf2ba10986098997d3aec906d3c4c5d5ad038387f18fc301e89eaaa2f579d2f7d5ab37a5d9a6e52196cf97a30b87c587e10ab2a7b1af09f2b5e0c903bbb7e5e503a691f5c301be85d0997390c2fb3aa0dec31abdb6cd10b99bed08a99fe503e49a8b02a2c2ed0193b6e560ebcf2bfbcf1eab8b12ebeb0bfee70688cf02e18101dba16ef932b71ea1200ecf0a8b09cd0983038101e701a5694d372321150f0b070503011310a8010201ad00390101000100
      (by decide) ⟨873, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block50 (.nil))
      29 2482 0xcd329a509861ce49cb9ef9d11a2c4a2dcab07ece4ecefe505e0ec8bc9b902cef6f9cff701c8fac8fce169a1dd8abf2fecb5f9911cdad3c8d709c8f1989d08ff90f4b308c7ecd9e502ffdafc9102eda49df701e69cfdd758000901ba019ac8c503000901ba01fdedd503000501ba01c9917290f92685d31eab8b16e9e50e000801ba01b301000b01ba01d301001a01ba01df0101000013db02000cd529a709861ce8e381a0bb11a5a1e793bd07ee83ddb7b305e1e0cd86bf02cfabf4bd9101c99aaca4d769b2afca892ff3feada71cdf98ceb109cab2efbb0980c6f6f508c999fdb3038097d2a702edddff9101e6c1b1b160000901ba019fe8d303000801ba0104fed2c302a2c2ed7fdda772a2ff268bd51eab8b16edb317000701bb01a1f502000b01bb01d501001a01bb01da0102000013cd02000cdb29ad09861cf6b6d7b49511adbab4b8f307f1e0af8e9d05e4be91bdd102d0cae584df01c9f9d69cb969e4a788e7308ad7c9e91cece7dfbf09cef7f5950984e8febb08cda1e89d0381cdd4e902ef8ba2df01e7aeccbf7ceadc63000503840121afc8fd04000801b8010581818d04000601b80199e972d991269ddb1eab8b16f89d0e000701b501a3bb02000a08e2010cdb02001a01b501cc010006038101e529b709861d8d97bcaaab11bb8e8acccd07f7fae1f4a305e984d8eeef02d2d3cba6e101cb98c6e4876ab7c3c6d930b0c1ced71d83c0fc8109d6c0a9ab098bf78b8508d4849aa30383fd83d702f1ac88e101ddcdd28769e7f5af3aa0dec31fd49e8162001101cc0180fed756d1e726bbe5178aa30c000701cc01a68502000b01cc01e501001a01cc01b5010100000527020d2703240b050c03061100080ee401138902000cf929cb09861dbad98696d711d6b5b6f4810884afc7c0af05f291e7d1ab02d6e597eae501cdd6a7f3a36bddfcc2bd30fc95d8b31db0f3b58509e5d191d7099a93a49908e1c8feaf0388dbe1b302f5edd4e501e0a899a36b8db1eb5f000501b50185df8503001101b50182c8b356d1e726f7f917aeaf0c000701b501ab9902000b01b501f901001901b501138802000508d7010cff29d109861dc8acdcaab111dece8499b708888c99979905f4efac88bd02d88488b2b301ceb5d1eb856c8ff4819b3192eef4f51dbec2c69309ea9697b1099eb5abdf08e5d0e999038a91e3f502f79af8b301e19095856bbf83fd5b000501b50194cc9303001201b50184f556d1e72789ff17b9990b000701b501acdf02000a01b5010cff02001a01b501fb01000608da018329d509861dd1b9eb8ced11e4898d87db088ac9faa6b505f6d8af82c902d8edfe8ce701cef598baf16cb19980af31a1ffdda11dc7ccd1c709ed99c5ed09a1a1b0e308e8abb0b5038b8b90a102f88ebae701e1d5bcf16be090895a000501bc019ebfc703001201bc01ada156d1e727968317c0b50b000701bc01ade302000b01bc018301001a01bc01f3010100000107008112ef02000d8529d709861dd680b2be8b11e6e6d1beed088be8eaee8305f7ccf0bfcf02d9a2f8fa8101cf94fbe2e76cc1ebbff931a9c891b71dcc91d7a109eedb9d8b09a2d7b3a508e9d8d483038bc7e6b702f8c89c8101e1f890e76bf0d68f68000501b801a3b9a103001101b80183c1b756d1e7279c8517c4830cb0a10688cf03aea515000901bb01210d8503001a01bb01ee01000501bb01bf02000d9d29ef09861e8ccf8b8cf31287c986d4c5089adbb1c9ab0682c3829c9702de9ebb98b901d292a3c1ef6e89c9baf13284ad83bf1e82ce9bd90a80efb3f309b3dfd1bd08f9f7ffab03919ff0bf02fdfdaab901e597ffef6db79ed75e000501bb01deedd903001201bb01b3bf60ebcf27e49d08000701bb01ece502001101bb019d01001a01bb01be01000501bb01b702000da129f309861e95dc99efaf128d848fc2e9089d9992d8c70684ac8596a302df88b0f2ed01d2d1ea91db6eaaeeba853293bdebeb1e8bd8a78d0a83f2e2af09b6cbd6c108fcd2c6c70392999ceb02fef0eced01e5dda7db6dd8aae35e000501bb01e8e18d03001201bb01dbeb60ebcf27f0a108000701bb01f08902001101bb01a101001a01bb01b60102000012b302000da329f509861e9aa2e1a0cd128fe1d3f9fb089eb883a0950685a0c6d3a902dfbdabe08701d2f1cdb9d16ebbc0f9cf329b86a0811e909dace70a85b4b9cd09b881d98308fdffea950392d5f38102ffaace8701e5fffbd16de8f0e93aa0dec320eddae76c001101b80185f08160ebcf27f6a309000701b801f1db02001101b801a301001a01b801b201000507cb010dad29ff09861eb183c696e3129db5aa8dd508a4d2b6869b0689e78e84c702e1c692828901d490be819f6f8eddb7c132c0f0a4ef1ea6f6c9a90a8cfcede309bf8fe5cd0984e29c9b039585a1ef0381cbb48901aee29bc96ebbcf873aa0dec35f000501b801f1d3fb03000d01b80186d4ef60ebcf2894ad09000601b8010af9f503001101b801ad01001a01b8019f01010000000db92a8b09861eccaaf2be9712ade6c4d8c108ac8bd9b3ef068fa296f2eb02e483f391a501d5cf91f0e36ff2ccb4fd32eea2ddf31ec294ebc50a9686f99709c7d3f4d9098cf1f1ef0397f1a6f30384a5fba501aee7b59f6f9ef3ab3aa2bcb565000501d101f290bd03000e01d101cdf360ebcf28b8b908000701d10183e102001101d101b901001a01d101890101000066122a06111a0518180e050301020e14000701cf01128702000dbb2a8d09861ed0f1b9efb512b0c4898fd308adaac9fbbd069096d8aff102e4b8edfebf01d5eef598d970839ef4c732f5eb92891ec6d9f19f0a97c8d0b509c989f79b098e9f95bd0398adfd890384dfdcbf01af81b5cd6fafb9b13aab91ef1abdb6cd0ff4bf876b000d01cf0187e28960ebcf28bebb09000701cf0185b302001101cf01bb01001901cf011286010200001a0a1408180c08300c1410010c13000702fb0111f502000dc52a9709861ee7d29ee5cb12be97dfa3ad08b3c4fce1c30694dd9fe18f02e6c1d4a0c101d78de5e0a770d6bbb2b9339bd596f71eddb38de10a9f9184cb09d09883e5099581c7c3039addabf7038780c2c101b083b7b3708297cf3ad6bd9163000501bb0180a7f903000d01bb0188c6f760ebcf28dcc509000701bb018dcd02001101bb01c501001a01bb01f40102000011e702000dcd2a9f09861ef9ecbcaac312c98df0fff508b8c0befffb0698afa5d5a702e895bfd5a901d88cf2ffff719985b0e133b9f6e7cf1eefc7a4c90aa597e1c309d5f08ded099ab6d5fb039cd084cf0388e7c7a901b0ebb8eb70c4afe73af992f91abdb6cd1089e2a108a99fe503e49a8b02a2c2ed018997cf60ebcf28f4cd1eab8b1299ed0b94950688cf02e18101d3e76ef932b71ea1220dcd0a8b09cd0983038101e701a5694d372321150f0b070503011311e6010201be00390101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block51 (.nil))
      23 1784 0x2a0618260502031e12030c0103060e0000000f0f1e10052c0f091f0c050601010e21000b04d8019728e909861bdbd7dcaa9910d0ce9de68f0bf0b7f0db9d07c7c6bc8bc105c5c4dfa28502c2c29483eb01c1c1a5cf8d65aeb297932e89b9dbfd1bd2bc9dcb099bbedf9908d4bca8f7089f9eadc102f1bee2fd02dfdfb9eb01ddd8eecb5c000901bd01cbc39703000901bd01e69bf102a2c2ed7aebfd6df3c524d1971eab8b15fdc116000701bd01aaa502000501bd013cf31ea1230c9707001901bd01158101010000000c9f28f109861bedf1f9ef9110dbc4afc2d70bf89ec6c1f507ccc1fea9f905c996e5969d02c495ffb8d301c2c0b2eee565f0fc95bb2ea7dbacd51be4d0b4b309a1c5bc9108da94b2ff08a4d3bbf902f3b1bbd502e1c6bed301deeabdb364000901c401e1cb9f03000901c401e9afa903000501c401bcd56ebbdd24e99f1eab8b168bf90e000701c401acbd02000601c4019b1ea1230c9f06001a01c401e9010100000107008114df02000ca328f509861bf6ff88d1cd10e0ffb8b0fb0bfc91f1b5a107ceffdfb99505caffe890a902c4fff5938701c2fff9bed16692a194cf2eb6ec95811beddabfe709a4c8eacd08dd80b88308a7ae839502f4aae88102e2ba818701dfb3a4e76a000909c301eccfa303000901d701eaf98502a2c2ed7be5816edfe924f5a31eab8b16939516000701d701adc902000601d701af1ea1230ca306001a01d701de0102000001020101191818720102031d0112160315000c06b801ab28fd09861c8999a696c510ebf5ca8dc30c83f8c79bf907d3fba1d7cd05ced1ee84c102c6d3e0c7ef01c3ff86dea966d4eb92f72ed58de5d91bffeed6cf09aacfc7c508e2d8c28b08ace391cd02f69dc0d902e4a185ef01e0c4f3cf5c00080397012282d703000a039701ee8cbd03000501da01b5d96fa881258dab1eab8b16a1cd0e000701da01afe102000601da01d71ea1230cab06001a01da01c7010100001208150d04130118120531020a03060201011218000704df0114bd02000caf298109861c92a6b4f98110f1b0d2fbe70c87ebf28fa507d6b982e6e905d0baf0fecd02c7bdd6a2a301c4becdae9566f690928b2ee49ece851c88f8e28309add2f68108e5c4c78f08afbdd8e902f796ed8502e594c8a301e18ddb8366a9928d65000501bd01bc86c903000901bd01efd69902a2c2ed7cde856fcc8d2599af1eab8b16a8e916000701bd01b001000607e2013deb1ea1230caf07001a01bd01bc01000507e2010cbd298f09861cb294a8d1d31184bfb1fde50c95bfc8a2ff07df9196dc8b05d6eabba9f702cab0b29ed901c69d84c5cf67ead1cf912f9999bb9f1ca8dc89f909b89ed8d308efbed8dd08b8fad28b02fabfc89f02e8a8f0d901e38cc4f95d000901ba01e0e7ab03000901ba01f5989b02a2c2ed7deb9f70cab725c3bd1eab8b16c28b16000701ba019bdd02000901ba01230cbd03001a01ba019701010000148d02000cc1299309861cbba1b7b48f1189fabaec8907e1cef7eba705d8d3bea48302cb9aa7f98d01c6dccb95bb688bf6cea52fa8aaa3cb1cb1e695ad09bba2878f08f2aadde108bbd599a702fbb8f4cb02e99cb38d01e3d5acad60000901e101eba7c703000901e101f6e1f703000501e10193cb70eec325cfc11eab8b16c9a70e000701e1019ce102000b01e101c101001901e101148c020005039b010a0543140411220b0207020c0000000104170512050415171702180f0801011020000a04c8010cc7299909861cc8f58dc7e91192938891bf07e5abc9c29105dbb182db9502ccb998c0db01c7bbf58d9d68bdee8d832fbf83c08d1cbfb5a6bb09bfe78ce908f6cce5a708bfdd849102fceef78d02eac9d6db01e4c2c7bb57000801ba0120fb87f104000a01ba0190c102000501ba01d08d71a4d525e1c71eab8b16d4910e000801ba01a701000b01ba01c701001a01ba01fd0101000013f902000cc9299b09861ccdbbd4f9871194f0ccc8d107e6caba89df05dca5c4989b02ccee93adf501c7dbd8b59368cec0cccd2fc6cbf4a31cc3faac9509c1a8e48708f882e7e908c18aa7df02fdabcda302eb83b7f501e4e6fb9560000901d00180a7ff03000901d001f9f5af02a2c2ed7ee4a371b6db25e7c91eab8b16d7df16000701d0019ee902000b01d001c901001a01d001f8010200001a0501030613170130170124030a0e14000701bf0113ef02000ccd299f09861cd6c8e3dbc3119aabd5b6f507e9889b98fb05de8ec792a702cdd88988a901c89b9f84ff68efe5cbe12fd5dcdccf1ccd84b7c909c4ac92c308faeeeced08c3e4eefb02fea4f9cf02ebf6faa901e5afe2c97ceadceb3aa0dec3218ae89b0ff1d3fb08a99fe504fbbf8b02a2c2ed7f8ccf71dae725f3cd1eab8b16defb0cb0a10688cf039fed01d3e76ef932b71ea1220ccd0a8b09cd0983038101e701a5694d372321150f0b070503011313ee010201b800290101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block52 (.nil))
      25 2122 0x1070081000bcb289d09861aaedec3dba50fe8ebf5b6e30ba6a8c1cbd90798b186eaad05a2f9a792a103e28dc0c3f302b2e5d7ce8f02a1a1d9f5c501b889e7e2890183bdeed8ab60b5f3a7973dadf7f6832be9fa9db91aa5fcc4ef08e1feeca5089eb7c9ab07ebe5e4ad02dfbd98b902cecccc8f01d2f1c1ef5fede3e13aa0dec31ff9f6cb0185000901d201c8a39d02a2c2ed74edb968c5e122eccb1eab8b14f4ad16000701d20195c102000501d20139f71ea1270bcb07001901d2011785020005058301f702000bcf28a109861ab7ebd2bde10feea6fea5870baa9becbf85079aeee7f9c905a4e2aa8cad03e3b3f9bfd702b3cfcda8c302a285c8f38101b8c9aeb1f50183eba191af60d798a6ab2bf98b85e51aaf86d0a308e5829ae108a1a3ceaf07eec0abc902e0b6c4e502cfc08ec301d3baa9a3608eefed76000501e80184facf03000901e801c9ecf903000501e80195e568e9ed22f8cf1eab8b14fbc90e000701e80196cd02000601e8018b1ea1260bcf06001a01e801f601020000060d031901066d0502130101010113000808ad0116ef02000bd128a309861abcb299eeff0ff184c2dc990bac95c1f8db079c8dd8c19705a5d6ebc9b303e48795fdc902b484c895dd02a2b7c0b1df01b8e991d9eb018481faadf160e7eae5f52c80d3b9fb1ab3cbd5fd08e6c3f1ff08a2d9d0f107efedcf9702e0f39afb02cff9efdd01d3dedcfd609fb5f377000501c9018abcd103000901c901cad1e703000501c901a9fb68fbf322fed11eab8b14ff970e000701c901979302000601c901951ea1260bd106001a01c901ee010006039501d528a709861ac5bfa8d1bb0ff6bfcbcabd0bb088ecec87079ecbb9d0b305a7bfeec3bf03e5adcef9ad02b4eebdf09102a39bafaf9b01b9a8d8a9d761898fe5892c8fe4a2a71abcd5e1b108e9c7a0bb08a5c5d5f507f2c896b302e1ecc7a702d0edb29101d4a7c4b160c0c1ff6c000501cc0195c0d503000901cc01cc9bc302a2c2ed75d2a7699fff238ad51eab8b1586b316000701cc01989f02000601cc01a91ea1250bd506001a01cc01df01000509fd01c902000bdb28ad09861ad392fee5950ffed898eff30bb5f5ed998907a2a88ba79d05aa9db2fad103e7a7a4b38302b68daeb7df02a4b195ebb501ba8882a1b961bb87a3e72ca6bdbee91acaa4f2bf08ee8ca69508a9e7ddbb07f6d0819d02e3a2c9e902d29ad5df01d594dfbf60f2949170000501c301a686db03000901c301ceca8d02a2c2ed768ee969d691239cdb1eab8b15919d16000701c30199f102000501c3013ac71ea1250bdb07001a01c301c801020000000be728b909861aeebaab8cc9108f89b3badf0bc1cfedf38d07a9e1aed4f105afd8bbe8f503eb9acfa6af02b8cb8fc6fb01bbc6d690fd629ef6a1a32cd3eff7ed1ae5c394db08f796b1c908b2abecc707fedfd6f102e68eceed02d4f59cfb01d6ef95db61d5b8b56d000501ed01c792e703000901ed01d3a7a102a2c2ed7787ed6ac2b523c0e71eab8b15a6f116000701ed019d9502000601ed01831ea1240be706001901ed01169d01010000041701180410045a0e102e0807090215000506ee010e09010f031c1106110a35140c0d000a0587010bf328c509861b89e1d7b3fd109fbace85cb0bcda9eecd9107b19ad282c505b593c4d79903ef8dfa99db02bb88f0d69701bd85aa80c16382e59edf2d81a2b0f11b80e1b6f70980a0bcfd08baeffbd30886efacc502e8fad3f102d7cfe49701d8c9cbf763000901d601e89ef303000901d601d884b503000501d60180f16baed923e4f31eab8b15bcc50e000701d601a0b902000601d601bf1ea1240bf306001a01d601f301010000190421093418010217010213010313000803ac0115d902000bfb28cd09861b9bfbf4f8f510aab0dfe2930bd590c4b3e907b69694a0fd05b8e5cacbb102bcdcdc8aff01be84b7a09963c5af9d872d9fc481c91b92f5cddf0986a799f508c0c885db088ca4bafd02eaedacc902d9b6e8ff01d9db9adf61000801c40120fea6fb04000901c401db97ed02a2c2ed78d1c96bf6f123fcfb1eab8b15cafd16000701c401a2d102000501c4013be71ea1230bfb07001a01c401d8010200000107008115b302000c8728d909861bb7a3a1a0a910bae1faacff0be0eac58ded07bdcfb7ced105bea0d3b9d502bf9abd9a9b01bfc38b8fdd64a99e9ac32dccf6bacd1bae93effb098fb1a5a908c98c94e70894b490d102edd9b1cd02dc91b09b01dbb5d0fb6a000901e7019fb38703000901e701dff58102a2c2ed79cacd6ce39524a1871eab8b15e0d116000701e701a5f502000601e701a31ea1230c8706001a01e701b201020000140413052d01020e1c0d090602010e000000110701022e022807010f0613140d0e26000b01e5018d28df09861bc4f6f7b48310c2fac7d2b50be6d7c5baef07c1ac89a5bb05c0fe97f0e702c0b9ade1e901c0a2b587bf64db95d9a12de3cfd78f1bbbe381890993f6ab8308cdae9cad0898bbfbbb02ef8fb48f02ddbed3e901dca2ec895c000901e501aff98d03000901e501e2a3cb03000501e501878f6d99a724b38d1eab8b15ebbb0e000701e501a7c702000601e501c11ea1230c8d06001a01e5019f0101000016020e0c39070304050d0718030f0601100000000f0c1b19050606202a230a24000a01c4010c9128e309861bce848696bf10c8b5d0c0d90beacaf0ae9b07c3e9eab4d705c2e79aeaf302c1a3a3bc9d01c0e1fbd7ab64fcbad8b52df2e0bfbb1bc4ed8cbd0996f9d9bf08d09aa1b1089b96c2d702f088e0bb02deb2969d01dcebd3bd7ceadceb3aa0dec321bafd910ff1d3fb08a99fe504e3eda702a2c2ed7aafbb6dbdb324bf911eab8b15f2d70cb0a10688cf03a8d301d3e76ef93cd51ea1230c910a8b09cd0983038101e701a5694d372321150f0b07050301131593010101ba00290101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block53 (.nil))
      21 2615 0x1f091a191513220a07060a0b000a03b0010601dd0119b3edbca9fb0f9f8ebde5fd0af1d3beb6c706f6efa7dcf318000601c50103d0c6bfbced06000601bf010296ddbfd7db06000601b9017ed985d6b505000501b4013b8ffa8edd05001901af010506b0014c01aa01280b9503001a03ab01f501000503ab019bc8b4fdf10b9527e70986058aafbfa1ff02a7cfe2c9d101b1afeeac975cf4bff2c92a9dd79ce719abb4aaf108b991b8fb07f88585b507c79fa2f302d2d781e702c2b58bd101cb9acdf14a0005028101de99fb1ee5809512bcccf3099b8efb04b3808302c1c9f370cce76b98d121ca951eab8b1492f326000702810186df020006028101e91ea11f0b9506001a03ab01ba01030000050c051006030158140c0d0105060e0000001a060103110401021701050d0b130f09181929000b10a4010601d80119bcfacb8cb70fa4c9c6d4a10af5c6e9a9f306f9ad88ec8f18000601c00103d1ecf8b8d106000601ba010297c1aed59706000601b4017f86b88fb905000501af013ba591d48105006501aa01270b9903001a03aa01e1010cbd024cb6efe1a5a50b9927eb0986058c98c29c8b02a8b9d8a48501b1efb4fc835d95e4f1dd2aace8859319b4beb6a508bc94e7b707faf18ab907c9f9ea8f02d3d0ae9302c3a8ce8501cbe3b5a57ceadceb43f6bcb71ef0849912c39c8f099eb5b704b4c9df02c2bd8f70f5936bbf8521d6991eab8b149a8f7b000702800187eb02000502800137fd1ea11f0b9907001a03aa01b00103000018c5020009000602820119cacea1a0910face293f9d70afbb3e9d6f506fd89dac2f918000601ea0103d3e6cdf2a706000601e4010298d79591b106000601de017fcac3e4ff05000501d9013bc4f4fbf705001901d4010503a8010a01cf010503a8010501ca0101c2e6dde505000606bb01929582c9018b92c2ff09000506bb0181dedd58c5fc8b4fb8a3e70b003901aa01300b9f03001a039201c4010ca3024cdfeae3e0b30b9f27f10986058ef686d39d02a9d8c8ebd301b2cedef3e55dc7dcb0bb2ac3c1a1d519c28dc7b308c0d9ed9107ff9391ff07ce81d4f902d586b0d502c4d5f1d301ccd0d0b350000501e8019af0911f80ca9f12cd92f909a3af9104b6f8a902c3e9f971b1d56bf8d321e89f1eab8b14a4f926000701e80189bd02000601e8019b1ea11f0b9f06001a038c01a2010400000006000601ed0119dce8bee5890fb7d8a5d69f0b839abfbdcd0782859ce1b10592c88cc7b503d6b3bfe9ef24000601c901029a9ef38ca906000601c3010180a5a8d78706000501bd013befa486bf05001901b801050393010a01b301050393010501ae0101c3f1adbd0500050393013d01a4012b0ba703001a03b1019f010c91024d96b9bcaf9b0ba727f9098602abacb4a0bb01b3cdec93bd5e8aa6aee32ae1e2f2ad19d4a1de9b08c6e0ca890884eb9c8707d3b6e3b102d6f989ad02c6bcf6bb01cde29f9b4a000503b101cbb5891f96d2a712dab1b109a9fc8904ba8be102c5d0b17282ad6cc5bb2280a71eab8b14b3b1260007028d018bd5020006028d01c31ea11e0ba706001a03b1018f0103000001070081188d02000d0006028b0119e5f5cdc7c50fbd93aec4c30b878deab0f90784c2fdf0cd0594b18fc1c103d7d9f8e5d324000601e701029b82e289e506000601e1010180d2db908b06000501db013c84bbcbe305001901d601050a91010a01d101050a91010501cc0101c4b6d5a90500060a910193b184dd018ca7868b7ceadceb5de5838159a4be874fb8a3e744e3d7c541bcf1e33aa0dec325003501a401320bab03001a038e018c010005038e01b1e0e8d6cf0bab27fd098602ac96a9faef01b48db2e3a95eabcbadf72af0f3dad919ddabe9cf08c9e3f8c50887d7a18b07d691aacd02d7f2b5d902c7b0b8ef01ceab86cf44000501ea01e3d7c51fa1d6ab12e180cd09ada2c504bbd5bd02c6c3cd72aad96cebef228cab1eab8b14bacd26000701ea018ce102000601ea01d71ea11e0bab06001a038e0186010400001a071b1616020d25051f020b11000b0aa6010601d90119eabc94f8e30fbff0f2fbd50b8987bfeacf0785e1eeb89b0595a5d0fec703d8ad95a3c524000601b501029bb4d9c8c306000601af010180e9b4accd06000501a9013c8f87aeb505006501a4012701001b01a4011883010c87024dbfb4beeaa90bad27ff098602accba4e88901b4ad968b9f5ebc9dedc12af8bc8eef19e1f0efa908cba5cfe308898da3cd07d7bece9b02d8af8bef02c7ea9a8901cecfbaa97ceadceb44efe8e31fa798ad12e4a89b09aef5e304bcbaab02c6fd9b72beef6cff892292ad1eab8b14be9b7600070286018da7020006028601e11ea11e0bad0600190286010c810103000010090b0e054002010e0a170d0101080116000616011101090926011814031405031212060201011213000a06fc010601d90119f88feb8cbd0fc889c0a18b0b8ef4c097d10789bec08f8505988395b5d903daa6eadd9b24000601b501029ccac084dd06000601af010181adc0829306000501a9013caeead6ab05006501a401270bb303001a03c901e9010bfb024de8afc1a5b70bb32885098602adea95afd701b58cc083815eee95ac9f2b8f95abb119efc080b708cfead5bd088dafab9307dbc6b98502d9e58eb102c997bdd701cfbcd5b74a000503dc01949cbd1fb7deb312ee9f8509b3efbd04bee8f502c8aa8572fbb16db8d722a4b31eab8b14c98526000702a5018ef902000502a50138ff1ea11e0bb307001a03dc01f40103000008050c070517191304012d050a0d1300061401080211103c011a17010c020603020e0f000903d80117b70200040006029a011a93b797b3f10fd8badaebf70b9acec0f1d50790f7e3bcd9059dbe9ea3fd03de9a95d0c702b0a7f6bef3029ef68cfd9101b6cb93f2c50182b5d7ad9f3c000501de013ceeb1a69705001901d90106e9eb89ed05000a01d40102a3a3d8cf05000501cf0101c7919cc501aee29bc90195b588a9018e9ecb9f7ceadceb5f8abfbd1c003901b7012e0bbf03001a03b301b6010102030106000512010604020423010204172201020402010101010429100c0920054ebaa5c69bd30bbf289109865fd284a9db2bbcc7e4b51a8adea2d308d8f4e0f10895f3ba9f07e3d68ed902dcd193b502cbf284f301d1978bd37ceadceb45dd83f11fd8eabf13828cd909bde2f104c3c68902cb83d973f4b56eabf322c8bf1eab8b14ded97d000701fc01929d02000601fc01bb1ea11c0bbf06001901fc010bdb01040000041c0243051102051d08070201020e0000000910090a0c10011c340d09040c25000a01db010bc9289b09861aaa97fcaa870fe68eb0ffd10ba4aeec928307979296a2df05a284e5d59b03e1baa4868102b2b0dce0f502a0efe2b6e701b7ea84ba930183a795bbe960a5a0e7cd3da3ac93b12be2b1e9a31aa1b7bf9508e0bd9587089d81c6e907eab8c0df02df80c2a302ce92eaf501d2cd8e955fdd9ddb3aa0dec31ff4b4c90ff1d3fb08a99fe504c7beaf02a2c2ed74d9a368b3db22e6c91eab8b14f0df0cb0a10688cf0394fb01d3e76ef939ed1ea1270bc90a8b09cd0983038101e701a5694d372321150f0b0705030113178d010101d100210101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block54 (.nil))
      21 2312 0x35050e180c07370e040202010c000b139c010601d80118998ec19fff06000601d2010aafaae58ddb06000c01cc0103bab8f784c906000601c6010289bbe182df06000601c00178d5ac8cf105000501bb0138a7e9f4f905006501b6012701001b01b6011c85010e890248cbabc3dffd0ad127a309860ec2a2a7939906ccd5b4da9704ebb68d86b30299c791c8dd01a8f7bddeeb58becb80f5289cb9aefb189188e8fd0885d8a2ff07c7d8aff107999be89702c2c88ffb02b389a2dd01c1c4effd5d000501db01c1cfff1da9bbd111cc8a9708e380ff04989ae702b2a3976b9efb668bdd1ffdd11eab8b13989708dcb90688cf02f4932f0006058101951ce7210ad106001901db010e820200050ffd01dd020003000601dd0118a6e297b3d906000601d7010ab597e5badd06000c01d10103bcb2ccbe9f06000601cb01028ad1c7bef906000601c5017999b7e2b705000501c00138c7cd9cef05001901bb01051090014c01b601280ad703001a03a601dc010df10248f4a6c69b8b0ad727a909860ecabaf4b8cf06d0b286b18104ee93d1bdc5029ae68290ab01a9d6e7d6cd58f0c2bfd328b392cbbd189ed7fa8b088a9da8d907cbfab7b7079da3d38102c3fe92bd02b4b6c6ab01c2b28b8b7ceadceb40e683d91dba81d711d6818108e7fad9049ac9b102b3d0816bdbbd66c5ab208fd71eab8b13a3810cb0a106b6ab02f5e501e0a36ef935b31ea1210ad7019c001a03a001ee010400000502100a18160216010928020a090301101600090ce8011bb5020004000601d80118b4b5edc7b30ed2d3c1de850abb84e5e7df12000c01c60103beaca1f7f506000601c001028be7adfb9306000601ba0179ddc3b7fd05000501b50138e7b0c4e505006501b001270add03001a03cb01b4010ddf02499da1c8d6990add27af098606d48ed887eb04f0f195f4d7029c84f2d7f901aab691ceaf59a2b9feb128c9ebe7ff18aca78b99088ee2aeb307d09cbefd07a1abbdeb02c5b494ff02b5e3e9f901c39fa699560005029b018ab7b31dcac7dd11dff7eb08ecf4b3049cf7fb02b4fceb6c97ff66fef920a1dd1eab8b13adeb260007029b01f7b7020006029b01d11ea1200add06001a03cb01da01040000110603150316110918230b020606010c100000007104163401171414090c0b0225000809b8011f010418051102101d02161b0c0a0201101100050901010700810400070997010601d80118c6d08b8cab0eddc9d3bacd0ac2ebbbceb712000c01c60103c0f993efbd06000601c001028daf8bf68b06000601ba017ab8a8aa8505000501b5013991dfcfad05006501b0012701001b01b0011b81010dc50249d3f0a1a5810ae527b7098606d98a9aa6a304f4c39be8ef029dd8de8ce101abb59eee8759e583fcd928e88db8d718bebba2810894e98bab07d5f4c98507a6e0cca302c7a6edd702b7caeee101c4b0f5817ceadceb41bafcab1de0cfe511ed96a308f3c1ab04a08bb302b6e3a36ce8d767cbe120b9e51eab8b13bca30182000701ce01f9cf02000501ce0135f91ea1200ae507001a02fe01c001000502fe010601d30118efcb8dc7b90ef693bbaaef0ad4b2bcd5bd12000c01c10103c6e6949cbf06000601bb010290f0bfaad906000601b5017c84cbaad705006a01b0012601001b01b0011a95010d9d024acee1a8d6ab0af727c9098606e4a08faae104fcdbe98ea502a1b5afe3cb01add39cd5ad5afaeab8f329ac998e9d18e7a8d5ab08a2b89cb907e2dadfd707b2f88ce102cbc8f59d02bbd2d9cb01c6f8c6ab57000501d301a897b91e92a1f7128afae10982aeb904a7979102bae9e16e9e9d68f8cb20eff71eab8b13dce126000601d30102fec503000501d30136d31ea1200af707001901d3010d8a0200050a9a010601d8011986abf2bdcf0f83e791bec90ade92e7f5eb12000c01c60103ca86a2d1f906000601c0010292ea94e4af06000601ba017cf689b9a105000501b5013aa684b4a905006501b001270b8103001a03e301dd010cf9024b9383d7b8ed0b8127d3098606eabac290e70581a2b0bfc302a3be9685cd01aef28d9cfb5bce86f6e529d283938b18fe81f1ed08aa80d0cf07e9e8eca107b9dabee702cdf8a48b02bdf3bfcd01c8aec8ed7ceadceb42e4edcf1eadec81129bc0e7098acecf04ab8fb702bd89e76f838b69d8cd218e811eab8b13eee70181000702b30181a302000602b301851ea1200b8106001a03ee01ee010300001b02051c0f240c110702080f0c12000a03f0010602b30119a699e696a10f96f5f0c0c70aebe6be89c506f392d68689180006029b0103ceccea83970600060295010295c7d99bc1060006028f017e94fa80ef050005028a013af096e6e70500190285010503f0010a0280010503f0010501fb0101c0d1beb505000503f0010190c4ffd90189ccbeef7ceadceb5bfdaead57c7f9bb4fb8a3e743b9e6a1409b94e73aa0dec33096fff32deeeaa529ce9ef91ed4ba8f1d97fde91cf499c51bc2bfe342003101bb013801001b01bb0119930104010405010d091b090501110d030905010212054bf2cdb2c2e30b8f27e109860587d1faeaed02a6b0f2828301b0d0c4b4b55cc2c8b3eb2a86fe80a5199de599e308b4ccb3a107f3e2fdef07c397b88902d1a0ffa502c187e88301caadb2e362000501ff01b9e6a11ed4ba8f12b2d689099695a104b0d1b902c09d897090a56adf8321b88f1eab8b14888926000701ff01858d02000601ff01cb1ea11f0b8f06001a03a901c9010300001e060809011804271d170d0507010e14000a0398010601ec0119afa6f4f8dd0f9cb0f9aeeb0aefd9e8fcf106f5d0b795a518000601d40103cff3a2fefb06000601ce010296abc898fd06000601c8017ec2acb9f305000501c3013b85aeac8b05001901be0106e9eb89ed05000a01b90102a3a3d8cf05000501b40101c196e6a101aee29bc90a003d01aa012b01001b01aa0118ff010cc1024c8df4deea970b9327e509860589bafde4f902a79ae7dcb701b1908b84a15ce3edb2ff2a968ee8d119a6efa59708b7cfe1dd07f6cf82f307c5f1ffa502d29aabd102c1fbaab701caf69a977ceadceb43d288dd1edfbe9312b9a5a50999bbdd04b29b9502c190a570b8d16b85b721c4931eab8b148fa50cb0a10688cf03869901d3e76ef937df1ea11f0b930a8b09cd0983038101e701a5694d372321150f0b07050301130cbf010301ae00210101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block55 (.nil))
      16 1864 0x6080218181714040115030513020a09020212000603c3010806081505160101181401030e0a0a0e0c02040402011617000c0aba010601d8011790c9e3dafb06000601d20109f4e8e1cbc706000c01cc0103a6f8a0c3ed06000701c601fde1e0a8db05000601c00173acb7b5b505000501bb0135ea88e5dd05006501b601270a9503001a03a501f50110850245b1ddab90f10a9526e709860df0aca29cfd06a7b783f5f304d08ee0deff028d92abfcd101a1be9ab19754cba08dc926b9bd91e71788f1bdf107d8a5e9fb079d83e4b506f0cdbbf302b4abf6e702a5c4bed101b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308b1bffb0480c98302a4e2f366c1e761cbd11ec9951eab8b12abf308ab9d068ed102e3df01d5b969cf32e91ce7210a95019c001a03a501fa010300000e060604140330010e052b0a0c04040202011218000a03af010601d801179590ab8c9906000601d20109f6e2b7859d06000c01cc0103a7cbbd81df06000701c601fe93d7e7b905000601c00173c390d1f705000501bb0135f4d4c8af05006501b601270a9703001a03b401e1010ff70245bfb181a4cb0a9726e909860df389e6d48f06a8d5f4bdc104d183a29c85028dc7a6e9eb01a1ddfdd98d54dbf2cd9326c185c5fd178db6c3cb07d9e7c199079eb9e6f706f1fadfc102b4e8ccfd02a5fe9feb01b9a594cb549cc3c53de1dc991c89c19710ec8dc108b393990481adf102a59cc166d5fd61deeb1ecf971eab8b12afc108acef068feb02e4a501d5e369cf32f31ce7210a97019c001a03b401f0010300000c190101020c2215032c01040c0000000642036310042d01020118010c22000a03e4010601dd01179e9db9eed506000601d70109fad5e1f8c906000c01d10103a8f1f5fdc306000701cb01fef7c6e4f505000601c50173f0c38afb05000501c0013689ec8dd305001901bb0105078a014c01b6012801001b01b6011fbb010fe10245dad8adcbff0a9b26ed09860df8c4efc2b306ab93d5ccdd04d2eca59691028eb19cc49f01a29dc4a8f954fd97cca726d096aea91796c0ceff07dceaefd507a1a5ebfb06f4d5a6dd02b5e1f9a902a6f1e29f01b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b6b9d50482f7cd02a68fdd66fea962859f1edb9b1eab8b12b6dd08b09306929f02e5b101d6b769cf33871ce7210a9b019d001a03e301dd010300001204021701021a2d0d0801032c050e00000014040317042a14070313141809010e0000280006160103030a170b0e300e050426030402030f0006079801140817031303010d02071b131f170e0f000e0a99010601d80117b9c4e6968906000601d2010a86afe2d2cd06000c01cc0103ace5a0f0ef06000601c6010281a393dda906000601c00174f8dab68705000501bb0136c9b2ddbf05006501b601270aa703001a03cb01cd010fb50246acceb2c29b0aa726f909860e88f68a8d9f06b2ccf8fab104d8a7ae84b50290eefdd3bb01a3dc9898bd55e186c9e326fdc8e7ad17b1def19b07e5f4fb8907a9e9fb8706fce4fcb102b8cdfead02a9cca9bb01bbc8b29b5c000503cb01c2e6891cb5d1a71186cab108c0ad890487d4e102a8e9b167f7ad62f8bb1effa71eab8b12ccb108b9ff0688cf02e8d52f0006029501c31ce7210aa706001a03cb01a6010300001406042d16110723120c020b0c12000a03e301bd020003000602810117be8badc7a706000601fb010a88a9b88ca306000c01f50103adb8bdaee106000601ef010281d58b9c8706000601e901758fb3d2c905000501e40136d3fec09105001901df0106e9eb89ed05000a01da0102a3a3d8cf05000501d50101b2ea86b301aee29bc9018696edaf7fde84c97ceadceb55b1b9fb51a4c8dd4fb8a3e723003901b601300aa903001a03ba01bc010f9f0246baa288d5f50aa926fb09860e8bd3cec4b106b3ebe9c1ff04d99befc1bb0291a3f8c0d501a3fbfbc0b355f1d989ad2785919bc317b6a3f6f507e7b6d2a707ab9ffdc906fe929fff02b98ad4c302aa868ad501bbece5f55c0005028401cef7a71cbb93a91189f1ff08c280a70488b9cf02a9a2ff688bc3638bd51f85a91eab8b12cfff08bbd10688cf02e99b2f0006028401cd1ce7210aa906001a03ba019e010400001401031817170a20150902010c120005160103011a13060118180e0a0c0c021303011011000b0395011e89020004000601d80117cbdf83db8106000601d2010a8e96b8b9a506000c01cc0103afb292e8b706000601c6010282eaf1d8a106000601c00175d3bfa88f05000501bb0136f3e1e88705006501b6012701001b01b6011e88010f8b0246e39d8b91830aaf278109860e93ec9be9e706b7c8bb98e904dbf9b3f8cd0292c2e988a301a4dba5b89556a3d0c88b279beab88517c3f3888307ebfbd88107afc2858f07829a8ae902bac0d78502abb3aea301bcda81837ceadceb3ef3ab811ccbd9af1193e8e908c6fa81048ae89902aacfe968c88563c5a31f97af1eab8b12dae908c0c70688cf02eaed01d3e769cf33eb1ce7210aaf0a8b09cd0983038101e701a5694d372321150f0b07050301130f84010401ba00150101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 353 0x118b0200050601fb0100053301eb021415020b071c2f01030202150c0510e91200054501df0207111108140107142a06250a01010e0502000010cb1700050601b90100050601b10100056701ab021504190f091107080e01310d0e000601c701120510a90400051b01a90238041823060501011719030603090301100510a71600055001a502132a0407117a1917140302010c0510a302061405110b20050501190f1501010a22000601af0110a10200050601950201000010870208010414281905011801150204060e02100510850203000010812200052001f9022d0318110502080907170118180d04030302121500053901e5020100000fe3020f010810190b0c07013018030c03060110050fe1020300000fd3020203011b182f19150f0104020301010110050200000fd10270040418130401100107181818041003010112050fcf020c0103042b01191b27090c01020108011005046500430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block57 (.nil))
      35 290 0x138d02181817012c0102011519020d010301050101120513891900052301ff0100050601f70100051d01f302130120080f0d0320191713070c0512f11200052901c10100050601bb0100052301b70218030110140c18070a020203300e03040202120512b50203000012a31e000506018d02010000128902070b0101180f0916025c2f05041403090c01120512871e00051b01f7020d0e060c0c040c1d02011818030b0605100511f51600051d01e90100051d01df020b0f02150348101f0409030a0c0511dd1200052d01d50100050601cb0100052701af02020302010203010101500d0301580601015c13050401160511ad0203000011a522000506019f02010000119d02110819131309010e0801111f19010e05119b02031c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block58 (.nil))
      36 308 0x15dd021f11041301180e1f031503180d050403100515d91700051d01b7020f03040204120217010e0a13042e03160201120515b50203000015a302040302120c10020214781a1812070e2e00051a019702100d0510061b1915071413050408010503041205020000158502040d04130817052803310d0801030e0502000014ef3100055301e3021a071f0c0c0c19030102012e02190e0514e11400051701cb0210080e0504191404030c09010c0514c91200051d01c1021a0406120204172806020112060f090d0903120514bd02030000149b1e00050601910201000014810205010102011716030272330514120601100502000013fd1f00052101f302140401180414240502091410080d0903100513ef0203000013e31c00050601df0100050601d10201000013b902010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block59 (.nil))
      36 360 0x19e302010000199902040212060e09012d150617010d01080310051995020300001985020718181e050606010a0e17010c0b0101100519833800051901fb02140a100212111e071818030b0a010e0518f71400053d01e7021a05032e2b08012d03020a010a0210000501980118cb0200050601a5020100001893020e1805031919110403041416021206011005189102030000188902121205041b1101170433020606080201100518870203000017ef021a220b150c0417330209010b0c4b00054201bb02180204220f180518041319020a0a0201100517b9026e1a38090b0102310d0209010c0517b702050000179302040529080e060d260118020b05073c00055e01178b021107072801180a0e300414010c0517891300051f01fb0100051f01f3020e041b0304103404060a1c0c010c0e0516ef0203000016e51a00050601cd0201000016a10201000015f9020412042c061107180f0b0b0209010e05021f00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1291,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 373 0x118b0200050601fd0100054a01eb02140b1f121008110501012b05030e0206100510e91600055001e102490708090315041b17050c090c0510df02051a1818062a100304010901070403012300066f01cb0100050601b90100050601b10100056301ab02252906160b23040505100a0510a91000051d01a902230123010b0a03181601010c240308060701120510a71800055201a502071a042b05112a090408030607010e0510a30203020107181818110706250e0a010104100504000010a12c0005060195020100001087020215040b1e0414073009020503040101100510850203000010812200052001f902020102010113030211070c0c730426140f01121500053901e5020100000fe302781202041107041418290304060305060219000548010fe1020300000fd3026c08300f05080b38050306100c050200000fd1020c081025120d0810181404080305050410050fcf020f0602161c030c0c11071814030108010d0101011405044900430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1291,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block61 (.nil))
      35 306 0x138d020e0e0c1013010e1f03062a090e020e0513891500052301ff0100050601f70100051d01f3021001072336020213310106010c0512f11200052701c30100050601bb0100052101b702030a3004140b0903190b080401170101100512b50203000012a31c000506018d020100001289021a1107150372060b290113010c0512871800051b01f9020c11030c240c210102141b0109030508100511f51600051701eb0215032b071811031b161801030c0511e91200051701df0214080c050b172a07141c09100c0511dd1200051b01d50100053401cd02391004162b01051102070a0511cb1000051901af02170418011830180b1008050106020e0511ad0203000011a51a000506019f02010000119d021105110504110704250403180b1d050101021205119b02032000450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1291,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block62 (.nil))
      36 354 0x15dd020d042e1d220e080f0a0b04010c0515d91300051901b7020c0d0607060c18140414340612010e0515b50203000015a5020a0104171d14025c1605010e1111170210050200001599021b03022b011703020b1a231206010e051597020a081e14010316190111071802070903030112050400001587021002200a0e451b0b0a0201010c05158502060e06180414180c161a0c02070d0201100504000014ef018800054f01e302120d14032a0601280c0f05010c0514e11200051701cd0204021f0f020a0e181805090b0c0514c91200051b01c1021506011810081811040d210509090304100514bd02030000149b1c000506019102010000148102080b2a1311180c0c1008020601100e0502000013fd1d00053a01f3021705200b0e140301181404090c020101100513ef1600051901e50217011a10241301150304141008010e0513e30203000013df1a00050601d10201000013b902010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1229component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,2,true⟩,⟨1291,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block63 (.nil))
      36 386 0x19e502120a02220c23111818040c0101040201100519e31700051b019b020e0804020a060719290103021921010f10051995020300001987020e0d1401041806120711300214030e0519832f00051d01fb02040e040214010317141a02010a0e21010609120518f71800053901e902130716091b0b161904180207050b0e0502000018cb1700050601a502010000189302051503021701250b2c0b11010c05189102030000188b020405020e34200413011a10070c0518870203000017ef0215050202022808150318072b070d02014600064601bd02110102020212061446110f0f06020e0517b9020d0501040216133601160c040a090f01100517b702050000179302191f181f0d01020104141a07070303034000056301178b02140e0c2f041b18020808020103010e0517891500052001fb0100052001f50204120215031802018a0418100806130e0516ef0203000016e51b00050601cf0201000016a30201000015f90211183008100a0d1902070102040701011005022100450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,true⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block56 (.cons rankEight1155Head1229component_11Block60 (.nil)))
      25 1850 0x70dbc0101e7fb87ea8d9f4da982ce84b548d58dbf839b1300060fba01189caf9581890600060d9d010ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd1e00050db40128a1edfead0500050db9010886e2e6890500050db401050dc3010501d101420fb9012601001c0e8301a701000601d1019526e7098601e8d6d0cb92db4dc7c5c3dbc948f1e595e2c745b1ddab90f118a5f787a0ed1790c9e3dafb0ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef154cba08dc928b1e0c1a11788f1bdf10889f9d9ed07d8a5e9fb02b4abf6e766000701d10180e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308b1bffb0480c98302a4e2f366c1e761cbd11ec9951eab8b12abf308ab9d068ed102e3df01d5b969cf32e91ce7260a9543001a01d101ff01000601d1019726e9098601e984b4fbd5b94dd6e6fec79349809181929d45bfb181a4cb18aadb80b0df179590ab8c990ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb54dbf2cd9328b9d9e2db178db6c3cb088bc593df07d9e7c19902b4e8ccfd66000701d101a594cb549cc3c53de1dc991c89c19710ec8dc108b393990481adf102a59cc166d5fd61deeb1ecf971eab8b12afc108acef068feb02e4a501d5e369cf32f31ce7260a9743001a01d101eb01000604f6019b26ed098601e9dffddcdaf54df5a9f49ea7499ce8d7f1c945dad8adcbff18b4a2f2d0c3179e9db9eed50ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff54fd97cca728c9cca5cf1796c0ceff088edc87c307dceaefd502b5e1f9a966000601d401b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b6b9d50482f7cd02a68fdd66fea962859f1edb9b1eab8b12b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b44001901d4011f01000503a5011ed702000aa726f9098601ebf2d7ffeba94ed0f2d5a3e349f2efdc8fcd46acceb2c29b18d0fac9afef17b9c4e696890ee3e392b6a935000701d101f6cbdbbce3029ed0fb84ad01abfdb09c9b55e186c9e328f9a3eeab17b1def19b0898a0e2ef07e5f4fb8902b8cdfead2f000701d101c8b29b03000501d101c2e6891cb5d1a71186cab10b000501d10187d4e102a8e9b167f7ad62f8bb1effa71eab8b12ccb108b9ff0688cf02e8d51f000601d101c31ce7260aa706001a01d101d601020000000aa926fb098601eca0bcb0ae874ee094908fad4a819bc7bfa346baa288d5f518d5dec2bfe117be8badc7a70ee6d2a7f38737000701d101f7c68da6ad029f88cbeec301ac9ee0dbf555f1d989ad29819d8fe517b6a3f6f50899ec9ce107e7b6d2a702b98ad4c32f000601d101bbece5f504000501d101cef7a71cbb93a91189f1ff0b000501d10188b9cf02a9a2ff688bc3638bd51f85a91eab8b12cfff08bbd10688cf02e99b1f000601d101cd1ce7260aa906001a01d101c501010000000aaf2781098601eda9e9c1f6a14f8df8c0d28b4aac9f89cea546e39d8b918318e48aadefb717cbdf83db810eef9fe8a9a109eb88b6ab9904fab5a2e38b02a0afbead8501ad82f29b8356a3d0c88b299988f49317c3f38883089ececab707ebfbd88102bac0d78502b1fcc7f901bcda81837ceadceb3ef3ab811ccbd9af1193e8e908defeb3048ae89902aacfe968c88563c5a31f97af1eab8b12dae908c0c70688cf02eaed01d3e769cf33eb1ce7260aaf01b70019049a011e91010100001c8d0208020203173c0d12063e0a0e080224260c08020114051c892100051f01e3020100001bbb020603072f01180e030601300216010e051bb7020300001b89020e08050118040e0613161e0129080e051b8702100402020215031826031e011a0a090410051b8502101b072c040a0c1a0e0a020b08040e050600001a9d020160001e01011055011406020202021a13040d0237031303010e0106051400063001010303010302780b0803040c04040201101100051a0108063505151702010116020e05110402010102031415000801010803d30106029d011787bcd4f8bf06000602970109f0f5b6d89b06000c02910103a5d1e7c889060007028b01fcfdf1ab9f05000602850172ff84fcb105000502800135d4f1a0b905001901fb0106e9eb89ed05000a01f60102a3a3d8cf05000501f10101afca97ab01aee29bc90183dee9877db4feb17ceadceb53eaf1b34fe7c4e54fb8a3e73dbda8bf3ac3b2b93aa0dec32bf4f8ad29e6ffbb29ce9ef91bf8fb911acd96f71abdb6cd47003101b6013701001b01b601209d01108f024596b5fee9bd0a9126e309860deaf199aed906a4f9a2e6d704cea5dde4f3028ca8b6a29d01a0fed3e1ab54a9fb8eb526aaaca9bb16ffe7b2bd07d5a2bbbf079a97dfb106edf2f4d702b3b2cabb02a4d0fc9d01b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708ae99bf03feffa702a3efd76699bb61a59d1ebd911eab8b12a4d708a7f9068c9d02e2d301d4e569cf32d51ce7210a910a8b09cd0983038101e701a5694d372321150f0b0705030113108e010301ba00070101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1229component_11Block65 (.cons rankEight1155Head1229component_11Block64 (.nil)))
      25 2142 0x20a902000a9126e3098601dce993dfd3d949cddbf59bf34596b5fee9bd41ed98aaa7ab1787bcd4f8bf15f9ddb8e2b90deaf199aed906a4f9a2e6d704cea5dde4f3028ca8b6a29d01a0fed3e1ab50a3cae1f326aaaca9bb15f2b7a6ab07d5a2bbbf07a692b7b902b3b2cabb02a4d0fc9d01b8b7f9bd75000501d401bda8bf1bf8fb9110e296d708ae99bf03feffa702a3efd76699bb61a59d1ebd911eab8b12a4d708a7f9068c9d02e2d301d4e569cf32d51ce7260a913b001a01d401a801020000208102000a9526e7098601ddc0a9cf95fd49eae39ab1ff45b1ddab90f1428797e88f971790c9e3dafb1682b2cdafdd0df0aca29cfd06a7b783f5f304d08ee0deff028d92abfcd101a1be9ab19750c3a38fff26b9bd91e715fb89ca9707d8a5e9fb07a98398dd02b4abf6e702a5c4bed101b980e0f17a000501d401d5cafb1c83ff9510e8e5f308b1bffb0480c98302a4e2f366c1e761cbd11ec9951eab8b12abf308ab9d068ed102e3df01d5b969cf32e91ce7260a953b001901d401208002000501d401ed02000a9726e9098601ddebf4c6f78f49f9a6ecfd8545bfb181a4cb429497c7838d179590ab8c991686dd97d6af0df389e6d48f06a8d5f4bdc104d183a29c85028dc7a6e9eb01a1ddfdd98d50d38fa78526c185c5fd15ffb2dc8d07d9e7c19907aabbc9af02b4e8ccfd02a5fe9feb01b9a594cb74000501d401e1dc991c89c19710ec8dc108b393990481adf102a59cc166d5fd61deeb1ecf971eab8b12afc108acef068feb02e4a501d5e369cf32f31ce7260a973b001a01d401ec010200001fc702000a9b26ed098601dec38ab6b9b34a96ae92939145dad8adcbff42ae9784eaf9179e9db9eed5168fb2aca3d30df8c4efc2b306ab93d5ccdd04d2eca59691028eb19cc49f01a29dc4a8f950f2e7d59126d096aea9168884fff907dceaefd507adacaad302b5e1f9a902a6f1e29f01b9edfbff76ebaced3df9fed51c94c59b10f2dcdd08b6b9d50482f7cd02a68fdd66fea962859f1edb9b1eab8b12b6dd08b09306929f02e5b101d6b769cf33871ce7260a9b01ba001901d1011fc602000604f901a726f9098601e0c8cc85809f4aedc481d5b546acceb2c29b42fc95bea2bd17b9c4e6968916a9b1ea8bbf0e88f68a8d9f30000701d401d8a7ae84b50290eefdd3bb01a3dc9898bd55e186c9e326fdc8e7ad17b1def19b07e5f4fb8907b5fecebf02b8cdfead02a9cca9bb01bbc8b29b39000501d401c2e6891cb5d1a71186cab108c0ad890487d4e102a8e9b167f7ad62f8bb1effa71eab8b12ccb108b9ff0688cf02e8d52f000601d401c31ce7260aa706001a01d401d7010100001ec702000aa926fb098601e0f496fce1b14afc87d4a0bb46baa288d5f54389959d96b317be8badc7a716addcb4b2910e8bd3cec4b13a000701d401d99befc1bb0291a3f8c0d501a3fbfbc0b355f1d989ad2785919bc317b6a3f6f507e7b6d2a707b7b6ff9102b98ad4c302aa868ad501bbece5f539000501d401cef7a71cbb93a91189f1ff08c280a70488b9cf02a9a2ff688bc3638bd51f85a91eab8b12cfff08bbd10688cf02e99b2f000601d401cd1ce7260aa906001a01d401c6010200001e9302000aaf2781098601e1f6f7e484e74ba7d2cc81cd46e39d8b918343b094b9f29517cbdf83db8116badc93a6870e93ec9be9e73a000701d101dbf9b3f8cd0292c2e988a301a4dba5b89556a3d0c88b279beab88517c3f3888307ebfbd88107bbe0918702bac0d78502abb3aea301bcda81837ceadceb3ef3ab811ccbd9af1193e8e908c6fa81048ae89902aacfe968c88563c5a31f97af1eab8b12dae908c0c70688cf02eaed01d3e769cf33eb1ce7260aaf79001901d1011e9202000604f901d127a3098601e7dbf1d7f8994d9ed0c7fdb348cbabc3dffd458d9087a4eb18998ec19fff1784b082b6f90ec2a2a7939930000701d401ebb68d86b30299c791c8dd01a8f7bddeeb549ed0c3b3289cb9aefb16fcdbe3eb0885d8a2ff07d49ecbf902c2c88ffb02b389a2dd01c1c4effd39000501d401c1cfff1da9bbd111cc8a9708e380ff04989ae702b2a3976b9efb668bdd1ffdd11eab8b13989708dcb90688cf02f4932f000603a801951ce7260ad106001901d4011c8d010100001be502000ad727a9098601e8ded2bf9bcf4dca9bbfdec548f4a6c69b8b45b48fa480cd18a6e297b3d91791afe1aaef0ecabaf4b8cf3b000701d401ee93d1bdc5029ae68290ab01a9d6e7d6cd54ce9588c528b392cbbd1789d799cd088a9da8d907d8c7ddef02c3fe92bd02b4b6c6ab01c2b28b8b7ceadceb40e683d91dba81d711d6818108e7fad9049ac9b102b3d0816bdbbd66c5ab208fd71eab8b13a3810cb0a106b6ab02f5e501e0a36ef935b31ea1260ad779001a01d401e4010200001bbd02000add27af098601e9e1b3a6bf854df5e6b7bfd7499da1c8d69945db8ec0dcaf18b4b5edc7b3179eafc09ee50ed2d3c1de853a000701d101f0f195f4d7029c84f2d7f901aab691ceaf54fdd9cdd728c9ebe7ff1796d2cfaf088ee2aeb307dcf0efe502c5b494ff02b5e3e9f901c39fa69939000501d1018ab7b31dcac7dd11dff7eb08ecf4b3049cf7fb02b4fceb6c97ff66fef920a1dd1eab8b13adeb26000701d101f7b702000601d101d11ea1260add06001a01d101bc01020000000ae527b7098601eb8fdf85c3cd4eaff581ebef49d3f0a1a581468f8dbcac8718c6d08b8cab17afd9e9b9ad0eddc9d3bacd09aeccddafaf04f4c39be8ef029dd8de8ce101abb59eee8755bd8aa9ef28e88db8d717a7f797870894e98bab07e2d2b2ad02c7a6edd702b7caeee101c4b0f5817ceadceb41bafcab1de0cfe511ed96a308f3c1ab04a08bb302b6e3a36ce8d767cbe120b9e51eab8b13bca30cb0a10688cf02f9cf01d3e76ef935f91ea1260ae50a8b09cd0983038101e701a5694d372321150f0b07050301131b89010100001a9d020101da002f0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1229component_11Block67 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1229component_11Block66 (.cons (rankEight1155Head1229component_11Block48 hcut03 hcut04) (.cons rankEight1155Head1229component_11Block47 (.cons rankEight1155Head1229component_11Block42 (.cons rankEight1155Head1229component_11Block37 (.nil))))))))
      21 1462 0x1a0612150b1a17010c0c0e0c0605010604011213000703bb011fbb020004000601dd01179eaafed2e106000601d70109fadbc8c88506000c01d10103a8f3edc2d706000701cb01fef8dba88105000601c50173f186ccaf05000501c001368a8bcea705001901bb010503da014c01b601280a9503001a04a201ba010fe10245db80fbf8a30a9526ed09860df8ccff988706ab97ae96c904d2eeffddad028eb2ba87c301a29ea2eaf554fdc98dab26d0aceee51796ce8fa307dcefafe107a1aa89af06f0cdbbf302b5e3ade502a5c4bed101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b1bffb0482f9f902a4e2f366fee561cbd11ec9951ebd9112abf308ab9d068ed102e3df01d5b969cf32e91ce7210a95019c001a04b101dd0104000014042b072a0103170108240101030e0000003018150204080305020102270c120326000907d7011404020402020b0d1a14041815031602020c040103031617000c0ba9010602b40117a2f4a0cb9b06000602ae0109fcd6b2c4e706000c02a80103a9c7bbc1cd06000702a201ffaaf0c0fb050006029c017487eda9950500050297013694ddd7bd0500190292010503e8010a028d010503e8010502880101b0b2938d05000607b70184fbc8837dff9ff77db4feb154ced0df5096e5e314000507b70186bb9b3ae686af07000507b701a9988129ffdffd07000507b7019a9af51adcf7a11acd96f71acbf4e71999b9cb13003101c501390a9703001a03af01a701030702150f01020c0209100717010801100545e8dce1e1d10a9726ef09860dfbac93c6dd06acb6fda09304d3e486c29f028ee7d4b5b101a2be9986b7558ea5c0a926d7f9e387179b95eed107deb1fa9b07a2e0f89506f1fadfc102b6a0a88702a5fe9feb01ba93b1d154ced0df3e86bb9b1c9a9af510f6909308b393990483dfa302a59cc167938761deeb1ecf971ebd9112afc108acef068feb02e4a501d5e369cf32f31ce7210a9701ab001a03a001d3010300001f83020009000601ec0117ac86e4bc8f06000601e6010a80cc86beab06000c01e00103aaeed7bfb906000601da0102808f9af2ef06000601d40174b5bae2e105000501cf0136aa81e9e905001901ca010503cf010a01c5010503cf010501c00101b0f7baf905000503cf013d01b6012b01001b01b6011f82010fc302468494adb4ad0a9b26f309860e80eabca48906aef69bb3a704d5ce948c83028fd289918d01a2fe85bdbb55afdea6a526e793cbcb17a4a5adad07e1b78f8f07a5ced5e106f4d5a6dd02b79a9ccb02a6f1e29f01badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b6b9d50485a9f702a68fdd67bbcb62859f1edb9b1ebd9112b6dd08b09306929f02e5b101d6b769cf33871ce7210a9b019d001a049b01c1010400000a06020202020214014109171c06050106030101140000000f03030f2f0a130101030f081c090c01102e000a03f0010602b80117c7beb08eeb06000602b2010a8cad82aaf706000c02ac0103aee4abb8fd06000602a6010282bc9a88cb06000602a00175bea38fc5050005029b0136e9eea0ed05001902960106edf2f4d705000a02910102a4d0fc9d050005028c0101b2c7b2bd01afca97ab0186ccc6d37fc5a4877db4feb155d3cfef5194e8b34fe7c4e53ee7feeb3bc2bbbf3ac3b2b92ceeecf12ac1e1ad29e6ffbb1cc6c5a51b86f8911af5daf71acd96f719c1879b4f003101c9013901001b01c9011e9701070601020e0f0a01050109040201100f030d0101140546d6bb90acc10aa726ff09860e91a5b6bc8d06b6b3f5ece304db8cbce9af029291a7a4a101a4bdcae2c7569488d8992794e1859717bfd3e9c107eac6cdeb07ae97eec506fce4fcb102ba87fa9702a9cca9bb01bcb7fcc17db4feb13ee7feeb1cc6c5a51190dce308c0ad89048a89f302a8e9b168b59762f8bb1effa71ebd9112ccb108b9ff068c9d02e8d501d4e569cf33c31ce7210aa70a9109cd0983038101e701a5694d372321150f0b07050301130f8b010301cd00210101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1229component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1229,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1229component_11Block67 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1309 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1229,1,false)] 1281 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1229component_11_closed hcut01 hcut02 hcut03 hcut04)
