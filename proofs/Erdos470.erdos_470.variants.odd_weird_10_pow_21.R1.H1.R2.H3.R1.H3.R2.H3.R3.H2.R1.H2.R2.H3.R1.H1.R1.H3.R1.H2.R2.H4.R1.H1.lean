import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1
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
  private theorem rankEight1155Head1213component_15Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2339 0x10f302000ed52b8b098613c9f69293d908f38793f1d706c3a7b0dbf302fbd7dbfb9d01e3e7eab0ab77aa999fb5369ee8c8bb20c5d8abbd0aecc88ebf0aaa95cd8109e5f8bbc303b8dcc4ab03a1fdbec101bcf0e6b771ffa8a959000901b601a4bccf03000e01b601c3ab5ed8c32c8dd51e86ff12f3c90c83dd11000701b601dbfb02000801b601d501001a01b601f201000810b101000ed72b8d098613cccbf5d5c308f4a2c18fcd06c499a79cc102fc8bc0afef01e486f3b6a977babcbaf736a69bbdd920ca90becf0aee85bfc50aabc9f6fb09e7a3beb103b998d2a903a2b6bfbb01bd8ac7ed728eeeb356000901b501a6d8f503000d01b50192d7a95ed8c32c93d71e86ff12f6930c85af12000701b501dc9902000801b501d701001a01b501ef010005038701e302000ee12b97098613d9f8e79ed508faaba3a59b06c8d2f7dfc702fe8eb6b78901e5a2a0d49f788becc4c136cb9a87ef20e0a99ea90af5b8b4e30ab2cfc8dd09edfaccd703bbc5989f03a4d3c49d01be8baefb72dccce558000901d201b1e6b303000d01d20193bb9f5ed8c32cb1e11e86ff1383850f000a01d201ddaf02000601d201210ee103001a01d201e2010200000d01011c0a340a1206180f0a0c0000001f030812120c2d25081701010c22000a1297010eed2ba309860981cfb2d8df06cdfebee39b0380c590f2f501e6dcd6f89378edbfe9cd36f7cbc7a320fafa91950afea8db870abb89c4b937000601af01beadec9304000701af01a5f7bf73b9f1a107000901af01bf90970891cde107000a01af01b3935ed8c32cd5ed1e86ff1392c10e000a02de01dee302000801af01ed01001a01af01d3010005048a01cd02000ef32ba909860985a1bab2c106d0d4a2a5850381e0be90eb01e7b9f28a8d799ea9bc93378de4a6fd2188a2cacb0b82e0ee990abfa6c2a73a000601af01bfe2968d04000601af01bff39be173e8c3bf08000901af01c5e589089289db07000901af0194ef8d5ed8c32ce7f31e86ff139a9f0c9cab12000701af01dfbd02000801af01f301001a01af01cc010005048a01c502000ef92baf09860988f3c28ca306d3aa85e6ef0382fbebaee101e8978d9c8779cf938ed937a3fd86d72195cb84810b879981ab0ac3c3c0953a000601ac01c196c08704000601ac01c0c0c083749795dd08000901ac01ccb9fb0895adb107000901ac0195ab875ed8c32cf9f91e86ff13a1fd0c9bd112000701ac01e09702000701ac010ef902001a01ac01c401000605ad018b2bc109860993e9d999c906dbabb0acad0386cdf388c301eaaeded1f57ae1d086ab37e6c7a5e521bdc4b0a30b94c1bae10ad09ab9df36000701af01b3bdf503000701af01a8ace95ad78cb107000901af01e0b8d1089f98b307000a01af01def55ed8c32db08b1e86ff13b9970989cf11001101af018b01001a01af01af0101000010ad02000f8d2bc3098609958586b7bf06dc9da6ecfb038781d7bd9501eacde7d7f37af1f3a1ed37edfa9b8321c1fcc3b50b95feebe70ad1cee3d940000601a901c5efcbf304000601a901c2c28e9f5ae38f9708000901a901e2d4f708a0a4a507000901a90196f2f35ed8c32db68d1e86ff13bbe1098ae912000f01a901200f8d03001a01a901ac01000501a9019b02000f9d2bd3098606e3acdaf1eb038a9ffae2a501ecc6b087e37bf48cfdfd38a991c4f321e5bddcc50ba1e9f4970adcf1b3a934000601a901c9d0bbe304000701a9019099cf5bc3a5c707000901a901f4b7a708a983b507000a01a90192e35ed8c32de69d1e86ff13d0b10994b911001101a9019d01001a01a9019a01020000109902000f9f2bd5098606e49ed1b2b9038ad3df96f701ece5b98de17c84b099bf38b0c4ba9121e9f5efd70ba3a7a59d0adea5dda33a000601a601ca8cc9e104000601a601c4a9fb855bcfa8ad08000801a60110f6d3cd08aa8fa708000901a60198a6e15ed8c32dec9f1e86ff13d2fb0995d312001101a6019f01001901a601109802000508d9010fb52beb098606ee83e8f993038f8dafd9fd01efbb9ccfcb7db7b3c8953981f4c3db229adfc29d0bb3cac0df0aede5aae131000601a001cfa1e3cb04000601a001c6c5aad75cd3c78f08000901a0018f8aef08b6928d07000a01a00182cb5ed8c32eaeb51e86ff13efa909a2f111000f01a0011f0fb503001a01a001ff01010000000fbb2bf109860390a8dcf7f301f098b7e1c57de89d9adb39988da3b522a887fbd30bb882d3f10af282a8cf31000601a301d0d68dc504000701a30192cef95cf7cfc107000901a30195dfe108b9b5e307000901a3019abec55ed8c32ec0bb1e86ff13f78709a6bf12001101a301bb01001a01a301f9010100000ff102000fc32bf909860391f7eecabb01f194dbf9bd7ea9aa88e339b5d8f8ad22b9e8c89b0bbdf898890af7d3d0b734000601a101d2c6c5bd04000601a101c7f9d4d15da7dad908000901a1019ed0f908bde5ab07000a01a1018ebd5ed8c32ed8c31e86ff1481af09aba711000f01a1011e0fc303001a01a101f001000903d501eb02000fc92bff098601f1f1f78bb77eda93dba939cbf1d88722c79181d10bc2b0ab9b0afbf0cea5280006019d01d3faefb7040007019d01c6f8f35dcbe38b070009019d01a5a5eb08c1898107000a019d01cab75ed8c32eeac91e86ff14898d09aef5110011019d01c901001a019d01ea010005019d01e702000fcd2c83098601f2b08997b37efada92ad39dad7c2c322d081a7f50bc5ab8da70afed9a299280006019701d4f38bb3040006019701c8fabbdf5de3e8d708000801970111a9deb708c3a0e50800090197019bf2b35ed8c32ef6cd1e86ff148ea109b1a912000f0197011d0fcd03001a019701e6010200000fe502000fcf2c8509867f8afdadef39e28ab7e122d4b9bb870bc6e8bead0b808dcc93280006019b01d5af99b1040007019b01949d955defebbd07000d019b01c4acd703000a019b0186b15ed8c32efccf1e86ff1490eb09b2c3110011019b01cf01001a019b01e401020000010700810fe102000fd32c8909867fabc3e4f339f0f0a29d22dda9e1ab0bc9e3a0b90b82f6a08706d6b8e4c903d6a7b5ad029ce8a1c301c9c7e0815e87f18938fba0a719f29aa90fc4c2ff08c6c4bb03d9bacf029c89c9019caead5ed8c32f88d31e86ff1495ff09b4f70681b302dddd01d1eb6df531fb1dfd1c0fd309ff09bd0983038101e701a5694d372321150f0b07050301130fe00102019e003d0101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block0 (.nil))
      30 2336 0x12b302000dd92a8f09861ebccff38ecb12a4aff8a2ad08a7e79fb2c3068c8ffdb68f02e2cd8abbc101d4e1b9bda76fb991f5b932d493e3f71eb2bf88e10a90eaadcb09d2e9a3f509938d8a9f039bcde1a70386af83b501b0b3cea370a0ebff5f000901b80184d8c903000d01b80188eca75ed8c32998d909000701b8019e8102001101b801d901001a01b801b201000508f4010ddf2a9509861ec9fce4d7dd12acb1a2e7eb08abb9a78ca5068ee5e0f7f902e3e8b7d9b701d5bed4cfa16fe9fbc7ff32eaacc3d11ebfe7c2970a95a2c0dd09d786a1e309978e92e9039d828ba10387da86a301b180f2c570d283895b000901bb018bdbef03000d01bb0189a8a15ed8c329aadf09000701bb01a2f702001101bb01df01001a01bb01a701010000128902000df12aa709861ef283b9b39312c4b5a2b8a508b6afbe99cb0696e78bbdb702e7babfb39901d7d6a6858f70fcb8bfd133acf6e2df1ee7e0eeb90aa2cafa9309e3dd9bad09a391acc703a19f898f038bdb8eed01b2e8dfab71e5c8a764000a11dc01e5e102000d01bb018adc8f5ed8c329e0f109000701bb01b1d902001101bb01f101001901bb01128802000508fd01ff02000df72aad09861effb0aafca512ccb6ccfde308ba81c5f3ad0699bceeffa102e8d5ecd18f01d8b3c1978971ada2929733c38fc2b91ef589a7ef0aa7838da509e7fa999b09a792b59103a2d3b389038d8691db01b3b683cd7296dfb15e000901bc01a7e98703000e01bc0198895ed8c329f2f708000701bc01b6cf02001101bc01f701001a01bc01fe010203000601bc01000dfb2ab109861f88a3cc82b112d1e29481b708bcb8a0af99069ba0dc80bd02e9bdb5bab301d8f1d3a38571cde8c99b33d1f5acf51efdf9ce930aa9fdefb109eae2ed8f09a9e8baed03a3cbcf85038df893cf01b3e9c6b972b7c48d5c000901bf01acc0cb03000e01bf01c0855ed8c329fefb08000701bf01b9f302001101bf01fb01001a01bf01050ee5010107008111f502000dfd2ab309861f8cdd9cc5b712d4b7f7c3a108bdd3cdcd8f069c92d2c18b02e9f199ef8501d990dca98371de8be4dd33d9a8a2931f82b1e1a50aabbba0b709ec97978909ab93bddb03a487dd83038eb194c901b483a7ef72c7f6bb63000907d801aeecad03000d01cb018bd4835ed8c32a84fd1e86ff1284990bbbc512000707d801d1eb02000601cb01220dfd03001a01cb01f4010200000609091037090f012f01041004010e14000802ff01e102000e892abf098612e4baccce9d08c4f7dd80d306a1be99c4df02eca7f4aaf101dacb92ccf772bfdf89e93485d9e1c71f9d82d4910ab4abc6db09f4d192e509b395ceef03a6f0b0f70391879aa501b59df0b373aaa4cf39a5ccf35c000501b201bcf2f903000d01b2018ccbf75ed8c32aa9891e86ff1291cd0bc5b10685ef02dddd01d3871b000801b2018901001a01b201e001000607c201932ac9098612f1e7be97af08cb80bf96a106a5f7ea87e502eeaaeab28b01dbe6bfeaed73918f93b334aad8abdd1fb39bb3eb0abbdebbf909fbd6e4c709b9ecdd9503a99cf6ed0393a49f8701b69ed7c173fca0b539cea98158000502ff01c8cde303000d01cd018dafed5ed8c32ac7931e86ff129ebf0bcdcb068a9502dddd01d49d1b000802ff019301001a01ca01d10101000009010321120e210117010f090c080302150008038f0111bf02000e9f2ad509861381ea93a2ab08d2a4cec9e506aba3b18bb902f0e1c4edf701dda0f68ee173f2e2b8bf34d789eb911fcdeca6d70ac4cee29d0a8490e0a309c1eeeea903ac85cae10395faa4e301b7b9a0856edbc49b39ff97c519f29aa90fe8c0cd65000e01b201a7e155c1b72aeb9f12adfb0c9bd1068fa902dddd01d5d117000601b501200e9f03001a01b501be0102000011b302000ea72add0986138cc1a1a9d308d79283c1bd06aeeb8b8df102f2b0d6c0bf01de9d9aa6d974b3efa6c734f4d5c0891fdfccf39f0acac4a6b50a89e2888b09c79af9e103adf682d90397dea8cb01b8a0a5dd75a098813a9fe19d62000501dc01e083b703000d01dc018ef7d95ed8c32b83a71e86ff12b8a30c9bd10692e102dddd01d6c91b000801dc01a701001a01dc01b20102000027190619140301191a1301030c0000002b1706081017011102040130031005011026000a0787010eb72aed098613a1efbdb8a308e0ecedb0ed06b5fabf92e102f5cef9e5cf01e095e2d6c975b68982d735afece9f920838e8caf0ad6afaee50a9584d7db09d1f390d103b1d6f2c9039ba6b09b01b9eeb18d70968d9355000901b50183949503000d01b5019097c95ed8c32bb3b71e86ff12ccf30beb8f12000701b501d8b902000801b501b701001a01b5019b01010000118902000ec52afb098613b4c7f6858908e9acaa82a706bc97fcd78302f8b9b8d68d01e1efa280bb76a7ffc3a535e3d19ecb20a29792ad0ae0dd868f0a9ef2fdb109dba0a4d303b4fbd4bb039eb5b6f101bba2db877182f7d95e000901b20192da9f03000e01b201a3bb5ed8c32bddc51e86ff12def90bf6cd11000801b2018b01000801b201c501001901b201118802000602e701cb2b81098613bcc9a0cac708ecfeb1dc8906beede098ed02f9d4e5f48301e2ccbd92b576d8e995eb35f9e9fea520afbfcbe30ae59599a10aa38ffb9f09dfa1ad9d03b6affeb5039fe0b9df01bbefffa971b1c9f754000901b50199af9103000d01b50191dfb55ed8c32befcb1e86ff12e6d70bfbc312000701b501dae502000801b501cb01001a01b501ff0101000010fb02000ecf2b85098613c1f4e7ce9b08efb58c97f506c0d1cd9a8902fabcaedda701e38acf9eb176f9afccef3688cfe8e120b8aff2870ae88ffbad0aa5f8cf9309e1f7b2f903b7a89ab103a0d2bbd301bca3c29571d0d68b5e000901b2019de7dd03000e01b20187b15ed8c32bfbcf1e86ff12ebeb0bfee711000801b201a101000801b201cf01001a01b201fa01020000000ed12b87098613c4cacb908508f0d0b9b5eb06c1c3c3dad702faf09391f901e3a9d8a4af7789d2e8b1369082ddff20bce885990ae9cdacb30aa7acf98d09e3a2b5e703b7e4a8af03a18bbccd01bcbda3cb71e09c9538fba0a719f29aa910a084830891cde103d9bacf029c89c901929baf5ed8c32c81d11e86ff12eeb50c80b90681b302dddd01dbbf6df531fb1dfd210ed109ff09bd0983038101e701a5694d372321150f0b070503011310f7010101b500390101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block1 (.nil))
      30 2464 0x14d302000cd5298b09861c96f4b0c5bf10f492d0a9d90c89e8ddf99b07d7d9f5fbd705d1b0f08df302c7f3a7a99d01c4dee4b2ab6786fdddb52eebf3aabb1c8dc599bd09af9788bf08f5ebd38108baf5cdc302fccec6ab02e8fcc4c101d8cadca767e6f0a338fba0a71ef8b1e16d001001b4017ec5ab55c1b7268bd516edb30c000701b401a1f502000a0a99010cd502001a01b401d201000514e6010cdb299109861ca4a1a28ed110fc93faef9707dbabfdd5b905d486d3cfdd02c98ed4c79301c5bbffc4a567b7e7affb2f828c8a951c9aedd2f309b3cf9bd108fa88d0ef08bef6d68d02fe82f0a502eaa7c7af01d9b1aae9689887ad5b000501b40187868f03001101b40181a555c1b7269ddb16f89d0b000701b401a3bb02000b01b401db01001a01b401c301000508e5010ce5299b09861cbac1b4ddef1189c0ecb8a907e1b4dfeb8705d8c0a492e302cb91cacead01c6d7ace29b688997b9c52fa78ad4ab1cb186b2cd09bb8290ef09818ea2d108c5cde4b30380afb69b02ecc4cc9101dadcadd768ea83935b000501b7019fbdb103001001b7017fe59b55c1b726bbe5178aa30c000701b801a68502000b01b801e501001901b80114a902000504bd01f902000cf929af09861ce781d9fcab11a49acfcacd07edc6a496a305e1b3c598ef02cf97b6dce101c98e879e8769abf7ccd92ff187e8d71cddb7f28109c9e7fbab098f99c69508d2fc80ff038588c28702f0fed5d501ddb2b3b36a8dfadf5e000501cc01d0abf503001201cc01ad8755c1b726f7f917aeaf0b000701cc01ab9902000b01cc01f901001a01cc01f80102000015050a46040b1921080203030c12000807b301eb02000cff29b509861cf4aecbc5bd11ac9bfa908b07f198abf08505e489a8dad902d0b2e3fad701c9eba2b08169dce19f9f3087a0c8b11ceae0abb709cea08ebd0993b6c48308d6fd89c90386bcec8102f2a9d8c301de9981f56abf91e95e000501b901df80a303001101b90181e98155c1b72789ff17b9990c000701b901acdf02000a01b9010cff02001a01b9010b0bff018329b909861cfda1eccbc911b1c7c193df07f3cf86abf105e5ed95dbf502d19aace3fb01caa9b4bbfd69fda7d6a3309686b2ed1cf3d0d1db09d19af0c909969f97f708d9d38fa50387b587fd02f39bdab701deddb6a16adff6c55a000501b801e8e39703001201b80190fd55c1b727968317c0b50b000701b801ade302000b01b8018301001a01b801e10101000013dd02000d8529bb09861d81dbbd8ecf11b49da4d5c907f4eab3c9e705e6df8c9cc302d1ce9198cd01cac8bdc1fb6a8dcaf1e5309db9a88b1cf888e4ed09d2d8a1cf0997d3c1f108dafe92930387f195fb02f3d4dbb101deffd0b76af0a8f338fba0a71fedd4d16c001101b90182a4fb55c1b7279c8517c4830c9bd10681b303aea515000901bc01210d8503001a01bc01dc01000a098e019d29d309861db78f83b39711d4a2ceebc10883b2d2b0ef05f1b69aa3eb02d6bbc690a501cdbdaa89e36bd0f1bbfd30f69ca6f31dadaacac509e4b8ee9709a8c7b9a908eb82b4bb038dc2bde302f980e6e951000601b801b5859b03001a01b80194e35ed8c327e49d08000701b801ece502001101b8019d01001a01b801a70100050c85010da129d709861dc082a4b9a311d9ce95ef950885e9acecdb05f39a87a58702d7a38ef9c901cdfbbc95df6bf1b7f38131858291af1db69af0e909e7b3d0a309abb08d9d08edd8ba97038ebad9df02f9f2e8dd01aaf1e0f56cd5e9f738fba0a75f000501d101c4c2ff03000e01d101bcdf5ed8c327f0a108000701d101f08902001101d101a101001a01d1019f010100001706010c1d0730200c04020a0c010e14000704c901139b02000da329d909861dc4bbf4fca911dca3f9b0ff088784da8ad105f48bfde5d502d7d6f3ae9b01ce9ac59bdd6c81db8ec3318cb586cd1dbad383fb09e8f181a909ace4b79708ef83bd85038ef6e7dd02faabe9d701aafc87f16ce69ca538fed7fb63000501bb01c5baf303000d01bb0184d0dd5ed8c327f6a309000701bb01f1db02001101bb01a301001a01bb019a01020000138702000dad29e309861ddadc87cbc711e9d0eafa91088d8dbca09f05f8c5cea8db02d9d9e9b5b501cfb5f2b9d36cd38b988d31b1b3d0e31dd0ebe3d509f0a3f6c709b3ea88f908f5dacbab0391a3add302fcc8eeb901abfceeff6db8988b39a9cfd568000501bb01d195dd03000d01bb0185b4d35ed8c32894ad09000601bb010af9f503001101bb01ad01001901bb0113860102000012ef02000db929ef09861df5b5eaddeb11f9d3c0858d0894b1cbd3e305fdf195acaf02dc90c3f1a101d0f0a8ddc76db4debd9931dde590971debbcd6c109f9949ceb09bca484d508fddcdcbf03948c81c702ff9ef49501ad97b7c36e9ac69f39dd92c169000501d301df9ca903000e01d301acc75ed8c328b8b908000701d30183e102001101d301b901001a01d301ee010200000e06040c070518042a01013006060c011016000705f30112eb02000dbb29f109861df9efbba0f111fca9a3c6f70895ccf8f1d905fee38becfd02dcc4a8a5f301d18fb1e3c56dc581d8db31e59885b51deff4e9d309fad1cdf109bdd8aecf08ff87dfad0394c88fc502ffd7f58f01adb198f96eaaf8cd39e5ddd363000501bc01e1c88b03000d01bc0186c0c55ed8c328bebb09000701bc0185b302001101bc01bb01001a01bc01ea010203000601bc01000dc529fb09861e908fcdf08f1289d6959089089bd5db87a706839cdcb08302dec79ead8d01d2aadf81bb6e96b1e2a5328a96cfcb1e868dc9ad0a8284c38f09c4de80b10985deedd30396f4d5bb0381f4f9f101aeb280876efcf4b33a90d5ad60000501bf01eda2f503000e01bf01a4bb5ed8c328dcc508000701bf018dcd02001101bf01c501001a01bf01d7010100000107008112c902000dcd2a8309861ea1f68ffca71294ada397b108a0c38ffeff0686e4b6b2bb02e096afffd501d3a78399b36ed7bed0ad32a7e2a4c31e97ee95f50a87fa87a709caafa899098b8af98b0398e58db30383d8fdd901af9985df6fbebdeb3ab381f56c000501b801f6d1fd03000d01b80187f4b35ed8c328f4cd09000701b801949502001101b801cd01001a01b801c801020000000dd32a8909861eafa381c5b9129caecddcef08a49597d8e10689ba99f4a502e1b1dd9dcb01d4849eabad6f88a8a2f332bdfb849d1ea596cfab0a8cb29ab909cecca687098f8c81d5039a99b7ad03858480c701afe6aa816fefd4f53acce3ab19f29aa90ffdd5a30891cde103d9bacf029c89c90188b0ad5ed8c32986d31e86ff1284990b998b0681b302dddd01d1eb6df531fb1dfd220dd309ff09bd0983038101e701a5694d372321150f0b070503011312bd010101bb00390101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block2 (.nil))
      25 2096 0xc9128c709861affccfeddf31099ae98ebc50bc8fcb6a89f07aeb7f482ab05b38fb2f99703edd4928db502ba92d1abb901bcbeb0e6ef62ddd0b5f12cf0b098bf1af6d08ed908fcf084f308c5f8c0cd088dbeeca702ecd2eaef02d9eaa48d01dae4f3a964000901bd019395ad03000901bd01de95ab03000501bd019def6dbdb324bf911e86ff15f2d70e000701bd01a8d302000601bd01d51dfd240c9106001a01bd019d01010000000c9728cd09861b8cf9f0a78510a1afc3b1830bced8e6feb907b289fbdc8d05b5e596bb8102bbadfec9af01bd9bcbf8e9638eba88b72d86c8f8991b83f8c88f0981a8988508ca95bebb0891bff4f102ee8794e902db95a6fb01dbd18cbf63000801dc0121a3c7db04000901dc01e0c18d029c89c979d9e96df3c524d1971e86ff15fdc116000701dc01aaa502000501dc013cf31dfd230c9707001901dc011601000609e101040202140518185a161f050c1e020e0005088a010604db01000015f102000c9f28d509861b9ee0b2b39d10ac86d1b8ab0bd6a9a7f1b107b6f7b0d3e505b9acf0bdb902bcfd909bf701be97f090e163cfc6f6bf2da494cd911b95d994d709879ddc9d08cfe6e6a30896ec80a902eff7cce102dcf9aae301dce1ae8763000901d501dcbe8903000901d501e3d0e503000501d501a9e16ebbdd24e99f1e86ff168bf90e000701d501acbd02000601d5019b1dfd230c9f06001a01d501f0010200006e08021810081d13180c0c040f0613000c04d901a328d909861ba7d3d3b9a910b1b298bbff0bda91c8aaed07b9ae8b8fd105bb90ddbed502bde4d9859b01bed6829cdd63f08dadc32db2fab7cd1b9ec9bafb098a98bea908d2cfba970899c2868502f0efe8dd02ddebacd701dda9beeb5c000901c001e6ece503000901c001e598d1029c89c97ad1dd6edfe924f5a31e86ff16939516000701c001adc902000601c001af1dfd230ca306001a01c001e30101000015cb02000cab28e109861bb9ba95c5c110bc89a6c3a70be1e2899de507be9bc087a905bed8b7c18d02bfb3ead7e301bfd2a6b4d564b19a9bcb2dd0c68cc51bb0aa87c309908e82c108d8a0e1ff089eee91bd02f2e0a0d502dfcfb0bf01deb9e0b366000801c4011ffbca9d04000901c401e8a8a903000501c401a1d56fa881258dab1e86ff16a1cd0e000701c401af01000604f0013dd71dfd230cab07001a01c401ca010203000604f00115bf02000caf28e509861bc2adb6cbcd10c1b4edc6fb0be5caa9d7a107c0d29ac39505c0bca4c2a902c09bb3c18701c090b8c0d164d1e0d2cf2ddfabf7811bb99aade7099388e4cd08db89b5f308a1c4979902f3d8bcd102e0c1b2b301df81f19761000901d50185f8f903000901d501e9f095029c89c97bc9d16fcc8d2599af1e86ff16a8e916000701d501988f02000b01d501af01001a01d501be010200000b0c01170104142f2e03130302010e14000b01d701bd28f309861be1c0eaa0f710d48da693e10bf2f79ba0b307c991d794cf05c6d9e286cb02c385f2b1c501c1e9f7eac365c3d7939d2e9390abd31bd8a3b3e5099db6bbf708e4f7dbc908aaf1ab9b02f6fd9ec302e3d0b98901e0feabf55c000901d701aa9cbb03000901d701efabcf03000501d701d5c370cab725c3bd1e86ff16c28b0e000701d7019bdd02000b01d701bd01001a01d70195010100001d2b170106110105060c010f09210f011016000b039701c128f709861beab48ba78310d9b8ed97b50bf6dfbbd9ef07cbc8b1d0bb05c8bdcf87e702c3edbb9ae901c2a889f6bf65e49dcaa12ea1f6968f1be193da8909a0b19e8308e7e0afbd08adc7b0f702f7f5babf02e4c2bafd01e1c6bcd95c000901c401b4cb9703000901c401f0f3bb029c89c97cfdbf70eec325cfc11e86ff16c9a716000701c4019ce102000b01c401c101001901c4011589010100000107008114f902000cc728fd09861bf7e0fcf09510e1ba97dcf30bfcbbecb08907cf9ab9aa9d05cb93b2c9d102c588e8b8df01c385a588b96695879ce72eb88ef5e91beebc93bf09a4e9b19508ebfdadab08b1c8b9c102f9a9e4b902e5edbdeb01e2b2d5ef6b000901d301c491a103000901d301f39f9d03000501d301b9b971a4d525e1c71e86ff16d4910e000801d301a701000b01d301c701001a01d301f8010200002e1704190c0b05142c0103010c12000a04c1010cc928ff09861bfc9acdb39b10e48ffb9edd0bfeaffccce707d0b5e6c89305cc85a98a9f02c5bcccedb101c3a4ae8eb766a5aab8a92ebfc1eb871bf2f4a6d109a6a6e29b08edb1d7a508b2f3bcaf02f9e5f2b702e6a6bee501e2d6dea15d000901c001c9a8cf03000901c001f4839303000501c001cdb771b6db25e7c91e86ff16d7df0e000701c0019ee902000b01c001c901001a01c001f30101000014e902000ccd298309861c858deeb9a710e9bbc2a2b10c82989d86a307d2ecc183ff05cde9968bbb02c6a495d6d501c3e2c09ab366c5f0efad2ecea7d5c31bfbe4ccf509a9a1c4a708f09aab9908b5c9c28b02fade8eb302e798c0d901e39eef857a888eaf38fba0a720d3d7ab72000801c00104f5caff029c89c97df5b371dae725f3cd1e86ff16defb17000701bd019fed02000901bd01230ccd03001a01bd01e80102000014d902000cd3298909861c92bae082b910f1bcece7ef0c87f4cddcbd07d6bec8dde105d0bef9cda502c7bfc2f4cb01c4bfdbacad66f6dac1f32ee4c0b59d1c898d86ab09add9d7b908f4b7a98708b9cacad502fc92b8ad02e8c3c3c701d8a8c29167d6bdf538fba0a71ef3c0a70fc4c2ff0891cde103d9bacf029c89c97eb1ad55c1b72685d316e9e50c9bd10681b303a1b301d1eb6df531fb1dfd220cd309ff09bd0983038101e701a5694d372321150f0b070503011314d8010201c0002f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block3 (.nil))
      23 2508 0x107008118ab020008000601ed0119e3ebfcb3a10fbbf3fdebc70b869bfebac50783fac4eb890593fbffa3ed03d7b3ffbe9724000601c901029aebffd8c106000601c3010180c8aeb3ef06000501bd013bffd1b1e705001401b80107dedd889d0500050387010a01ae01050387010501a90101c692ceb90500050387013d019f012b0bcb03001a03b901aa010c97024dabc3f599e30bcb2881098602abfe96f98301b3fef495b55ea3fff2eb2aedba91a519dba2f0e308c98bd0a10894d1849f02dc9b81b502ca9f82df01d0f6cdd345000503b901d299f11fd3f4bf12ff92d909f9bac70f0005029a01c9b19d73e2b56de5df22eccb1e86ff14f4ad120007029a0195c1020005029a0139f71dfd1d0bcb07001a03b9019501000506c20106029f0119ecdf9db9ad0fc19fc4ef9b0b8a849ef4810786b19fa6f50595dfeca58903d8d6dfd1ab24000601fb01029bcdd2fdcd06000601f5010180f4dff3a306000501ef013c94ace0bb05001401ea0107e1b38df905000509cf010a01e0010509cf010501db0101c6d782e505000609cf0195d1b195018df581ff09000509cf019cc2995aa7c78b4dd6cefb45ea9fbd429d80f738fba0a731f0bb872fa780d528d884e51fdeebb31e8d97d91df6d6d12f0031019f01370bcf03001a038a0199010005038a01c69dd8ac870bcf2885098602ace5dfe2a701b4bd86a1b15ec4c6a9ef2afc9ffbe119e493978708cc86b2ad0897b9d89302dd939db102cb9184d301d1bedeb73f000501eb01ea9fbd1fdeebb31385da8509fcf29b0f000601eb01a2f9748ab16e8bd322f8cf1e86ff14fbc911000701eb0196cd02000601eb018b1dfd1d0bcf06001a0389018c010300000a12060e1706151b191803161100080bc1011891020004000601d90119f198edfcb30fc3f5a8b1850b8bf8af90df0787ccccc4eb0596d1e2e5d703d9a88fdaf502ad99c496f9029bfebcd09330000601a90101818af8d2fd06000501a3013c9edab7e5050065019e012701001b019e011890010c8d024dd3cac9f5990bd12887098601b4dc8fa7af5ed4e9c5b12b83d2f0ff19e8cbaa9908cdc3e3b30898ee828d07e2de90e702ddcfabaf02cbca85cd01d1e2e6e97a888eaf45f6a2a31fe4a6ed1388fddb09fece8559000501d401cadbe7749eaf6e9ecd22fed11e86ff14ff9712000701d401979302000601d401951dfd1d0bd106001901d4010c88010400000007000601d90119fa8c8f82bf0fc9a0efb4d90b8fe0cfca9b078a83a780d70598b5cfe6f303dacaefee8902ae818d809d029ce08ff59f30000601a9010181b7aa92b106000501a3013cb3b5e6b9050065019e01270bd503001a03b701ff010c87024deea4ad87bd0bd5288b098601b59aa1b3ab5ef5affcb52b92b8dbbb19f1bbd0bd08d0bec5bf089bd6d68107e5b496c302dec7c7ab02ccbc87c101d2aaf7cd44000503c2018ea7ef1fef9de1138fc5870a8285d90f0005029901cbcdc374c6ab6ec4c1238ad51e86ff1586b3120007029901989f020006029901a91dfd1d0bd506001a03c201ff0103000012090910081d2a012f0115020112000c03dc01e702000300060294011a87b980cbd10fd1a299fa970b95bd80a0b5078dd5aedab9059b8bb3a8dd03dcbf808ae702af9cba9e93029df2ccecf101b5f7bcc5a50181f9f4b1bf3c000501d8013cd2beecb705001901d30106d6b8e4c905000a01ce01029ce8a1c305000501c90101c8a49fe901aaf1e0f50196ebf9d9018f87cdcb7a888eaf5ffef0ad5b84ebc74dd6cefb24003901a901300bdb03001a03ad01e6010904040101111f010504040309100709070112054e96ab81e2f30bdb289109865fa699cefb2ba8d1bb9519fee489f308d4f6d8d1089ff3d3ef07e9b59f8d02dffbf1a502cde78aaf01d39790e34f0005028401b2b0a11fffd08f1399b0890a8799970f0005028401ccf88d7582a56efdaf239cdb1e86ff15919d12000702840199f10200050284013ac71dfd1c0bdb0700190284010bf3010400000d070005010101090e012c04541d05022e041601140f000605c3010104021002063e0a065a4236010e000010000801e601b702000be7289d09861aa292e3ddf50fe1a4ef85930ba0f5e1cce90794f9be8dfd05a0b6faacb103e0a7a0c4a302b1d394d9ff02a097c6dc9501b7b1f2e9990182ff88efdb6087ecf4872bd582fac91a99b4fcdf08dde6fef508a8adcfcb07f1b7b0a102e2e4c59902d0bd908b01d4efc38f7a888eaf46fac18520a0b4eb13ad868d0a91c0930186000501e001cfcda175fa996ac2b523c0e71e86ff15a6f112000701e0019d9502000601e001831dfd260be706001a01e001b60102000005012a0609030a0229330a0d0c12000703c201178902000bf328a909861abcecc6f0990ff1a7c4908f0bacaec2f99d079c9dcdc1c105a5e2c1b08503e48fc0fddf02b489ef95eb02a2bcc0cbb901b8eca98d8d60e9c099932c81b4b9fd1ab485efcb08e6d7a59908b0e7cba707f9b9c1b502e5cd998d02d39395e701d6c7f5bb7a888eaf47c2d1e920c199c713c0dc910a9be78f0596ebd502d2a2b576f28d6baed923e4f31e86ff15bcc50198000701cc01a0b902000601cc01bf1dfd250bf306001901cc0117880102000016eb02000bfb28b109861aced388fcb10ffbfed297b70bb3ff83ec9507a18b82b99905a9aa9bb2bd03e6d581a48702b5d980e8b302a3ffe795d101b9e8cda58561aacd879b2c9f808ef51ac5e6bc9308eccce9b108b6b8f38f07fee5cced02e7bdd18502d4f799cf01d7d8978373000901ef01d787af03000901ef01d5ca99029c89c977c2856bf6f123fcfb1e86ff15cafd16000701ef01a2d102000501ef013be71dfd250bfb07001a01ef01ea010200000e0a1809010e2f011622040108040e00000012040302060d0203182c04030f29010d1028000b01df018728bd09861ae9acec8ed5108c81a7a2b30bbfb7e598c907a8af91ecdd05aed5e2b69103eabda1ddc302b88fdba49f01bba383c8f9628ca0aca72ccbb1cea91ae0b7aeff08f5bd8fd508bef2eeeb0886e7de8102eaa6a4f902d7cd9fab01d9b0c9af62000801df0120f7ec8b04000901df01daa1dd03000501df01b9f96ce39524a1871e86ff15e0d10e000701df01a5f502000601df01a31dfd240c8706001a01df01bf0101000015050202120615020f0305021701181818011218000a01ca010c8d28c309861af6d9ddd7e7109482d1e7f10bc59495eee307ac8199c6bf05b1abc5f7fb03ecb1b1faa102b9ab88c29501bc809edaf362bd89feed2ce1caae831aeddfe8b508f9f5a2e708c38fecd9088ae8e6cb02ebdacef302d8f8a29901da9ce2c57a888eaf38fba0a721889eb90fc4c2ff0891cde104dccdbf029c89c978f5f36d99a724b38d1e86ff15ebbb0c9bd10681b303a7c701d1eb6df53cc11dfd240c8d09ff09bd0983038101e701a5694d372321150f0b070503011316ab010101c000250101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block4 (.nil))
      21 2882 0x1ac3020004000602950118e79eadddf90ef1929bb8af0ad0e8b895fd12000c02830103c5cdbdb1ff06000601fd01029094f1d19906000601f7017bdaf9bc9705000501f20139ddd2a4cf05001401ed0107b9a8b89505000503bb010a01e3010503bb010501de0101bed4f1d105000703bb01ccc6c101889888837a888eaf5bb0dbb556d590df4dd6cefb18003901be01300b9303001a03aa01c20107040601101a02040505030201100e010105040814054ab5db8999eb0b9327c9098606e1fcd2a5a104fb868992e502a0d49bb78b01ad98f6eded5adca5f0b3299ea8bedd18defed8eb089fd4f2f907ed97edc702cf87f9ed02bde2e88701c984e2db64000501ec0181cbc91ebaf3e712a3abf1098a91cd04acfea102bcf9956fb2ed69d38721c4931e86ff148fa526000801ec019901000601ec01df1dfd1f0b9306001a039701a1010400000006000601f10118ebd7fea0ff0ef3e7fefa990ad2dcc8b2db12000c01df0103c69eedbbc906000601d9010290c5dba3df06000601d3017bf1929bf105000501ce0139e7fffbf905001401c90107bad3bb8305000506ed010a01bf010513a3010501ba0101bef78be705000613a3018fe6a7f704003d01ab012c0b9503001a03a901b701000503a901c387fae2fd0b9527cb098606e397ffc39704fbf7ffd3b302a187ffebdd01adb7fff3eb5aecc98bf529a5dbb3fb18e3b6ebfd08a192a3ff07eecc97c102cfc487eb02be9be98101c9a8eb8d4b000501fe018dceaf1ec0afa112a6cfc7098be28b04ade29702bdb2836fc6eb69e68121ca951e86ff1492f326000701fe0186df02000601fe01e91dfd1f0b9506001a03a9019b01030000140602100a10080612120302011c140c010902011400000012090118230c01050d05191107010e2c000a13b3010601d30118f4cb9fa78b0ef993c5fded0ad6c4e8ec9712000c01c10103c7c1cdcedd06000601bb010291a7aec8eb06000601b5017c9dc3dba505000501b00139fcdbaacd05006001ab01260b9903001a03b001a1010d9d024adde1ddf5a10b9927cf098606e5ced9ff8304fddbecd4cf02a1efc8d58101adf691ffe75b8d8fc2f929b4c19eb718eca792a108a48d868b07f1b4ebb502d0bca3e702bf8deaf501c9f0fbf1510005028501a5d3fb1ecba69512ad96f3098f838704afaa8302bea3df6feee76a8bf521d6991e86ff149a8f26000702850187eb02000502850137fd1dfd1f0b9907001a03aa01900103000034072814070c0c1e010d040111000610a40112020c1605190a0452020a0a02010e000a0cb6011a81020004000601dd011981f890f09d0f8194f0c3ab0adca199c2b106e9a0e1d8e518000601c50103c9b5ddebbb06000601bf010292b9ebc0bd06000601b9017ce08dfab305000501b4013a9be4b0cb05001401af0107c1aac9a90500050cb6014c01a5012801001b01a5011a80010d83024b85e8b2d0d70b9f27d509860580b1d096b902a38af5f2f701aed3ad91e15bbdf995bf29cad9fe9118f9cfcbd708a8c5999d07f5d1e9a302d1f0cde102c0b8ede301cadd95874c000501d101c9dcad1edbd8c312b781f50993f4c104b1d5e502bfcea970aae16ac4e321e89f1e86ff14a4f926000701d10189bd02000601d1019b1dfd1e0b9f06001901d1010d800104000019d702000a000601d3011993ded2fcb50f8bebfecad30ae3f1dab5a906ee8e96d0bd18000601bb0103cbfb9e91e306000601b5010293fd928ad506000601af017db8f0f99b05000501aa013ac59b8df305006001a501260ba703001a02ff01d6010cf9024bbb9bf8f59f0ba727dd09860583f9aa98f102a4da87c5bf01afcfd1a9d95bff8683c729e8a5d389198bb0989f08aebaddb507fba3918b02d3e185d902c29cf1cb01cbedb6cf7a888eaf43f9e7c51ef1c6ab12c490cd099ab6b904b4e5bd02c1b1e170fad96b90cb2280a71e86ff14b3b176000701da018bd502000601da01c31dfd1e0ba706001a02ff01eb01000502ff0107008119c3020007000601d801199cd1f482c10f9197c5cea70ae7d9faeee506f0c4f18ca918000601c00103cd9dfea4f706000601ba010294dee5afe106000601b4017de5a2b8cf05000501af013ad9f6bcc705001401aa0107c9acdabd05004c01a501270bab03001a03a901c201000503a901d5f5dc87c30bab27e109860585dd979a8d02a5c1d0aee301b08de3b5d55c9fccbacb29f78bbdc51994a0bec308b1b5bfc107fe8be4ff02d4d9a1d502c38ef3bf01ccb5c7b345000502840191ed911efcbd9f12cad7f9099dd7b504b6ada902c2a3bd71a2d56bb6bf228cab1e86ff14bacd2600070284018ce1020006028401d71dfd1e0bab06001a03a901e101000503a9010201010201010117019106083a020c0604011213000516010d0307021c0d07110718181c120101011011000a038e01b9020003000601d30119a18bc4c5c70f93eda990910ae9ce8b8bc306f1e09eaa9f18000601bb0103cdefaeaec106000601b50102958fcf82a706000601af017dfbbb98a905000501aa013ae4a493f105006001a501260bad03001a03b901b8010ce5024be3a2cdd0d50bad27e309860586cf8ddadb02a5f5b4e3b501b0acecbbd35cafefd68d29febeb2e31998d8d1d508b2f2f0c707ffc08ef902d595afd302c3c7f4b901ccd9cfe54b000503cc019deff71f81f8d912cdfbcf099fa7f304b7919f02c2dcab71b6d36bc9b92292ad1e86ff14be9b2600070294018da7020006029401e11dfd1e0bad06001a03cc01dc010400000103150103190c0c1817190510040e14000903da01199b020004000602910119aeb8b68ed90f9beed3d5cf0aefaabbe1dd06f5b2a6848118000601f90103cfe3becb9f06000601f3010296a28bf9f906000601ed017ebe85b7b705000501e8013b83ad99ef05001401e30107ced8e5f506d6b8e4c90a000a01d901029ce8a1c305000501d40101c2f894b101aaf1e0f50192e8dda1018b9efca37a888eaf5db7819558cdf1ff20003901b8012f01001b01b801199a010904070907100d01020702020201050d0d03100114054c8ba9a2ac8b0bb327e909860589a4f19cc502a790e281ab01b18a87cdcd5ce0d9a8d32a94d792bd19a6818b8b08b7ab83d90883dd8ce702d6c9d9cd02c4f2f7a701cdc5e8fb7a888eaf44c1f8a91f92ab8712d7e6d109a499ad04b9bd8102c486f571f2cd6c82a722a4b31e86ff14c985018a000701f4018ef902000501f40138ff1dfd1e0bb307001a039901cd01040000210301041827051824010810000510013018130103010f09180a0b040c0d000a05e8010601d30119c99299a0fd0fabf1a8e0cb0afae39d8e9106fcd6b5b7c518000601bb0103d3cbdf84db06000601b5010298c785e99d06000601af017fc399f5d305000501aa013bc1bfa5eb05006001a501260bbf03001a02f401e1010cbd024cdbb6cbe2f70bbf27f50986058ed0b8a09902a9c7bcbd9701b2c4bdf1c15dc2accddf2ac188d1f119c0d1fdf708c09ba9fd088c9788c302d9b2adc102c7c8fd8301cf9e9ba74b000501cf018a898d1fb38fe312ebbcd509adfca104be94c502c6dc8972eac16cf48322c8bf1e86ff14ded926000701cf01929d02000601cf01bb1dfd1e0bbf06001a02ee01b001000502ee010601d40119dfb2abf09b0fb99e9aa9dd0b84a7ee9de70782df97cd9305938a88e39f03d6e2cfb4cd24000601b001029abb9685fb06000601aa010180b295d49506000501a4013bf5a3dabd050060019f012601001b019f0118b3010c9f024d9e9783d0d10bc927ff098602abcab2c4b101b3dfeb8fb75e93dcd7a92ae6879c8719d6eaddd108c7ce9f9b08939cdaa502dbdef3b702c9e681e501d0d2c5a17a888eaf45c6978b1fceb98512fbef8309f7dedd0596ebd502c8f8af73ceb76dd2e522e6c91e86ff14f0df0c9bd10681b30394fb01d1eb6df539ed1dfd1d0bc909ff09bd0983038101e701a5694d372321150f0b07050301130c99010301a300250101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block5 (.nil))
      21 3208 0x173c010e0802130513011b0e09030e000614830114010401043a0c01011301011b052b0110000013000a03a801f7020003000601dd0116f6f6b1b9b506000601d70109e9e9cc86a906000c01d10103a3a399ace306000701cb01fbc8a8e7d505000601c50172acc18c9b05000501c00135aeafb8f305001401bb0106f1959de105000503a8014c01b101280aa703001a03b701f60110bf0244e4e394ac9f0aa726dd09860de0fa9dd5d306a0b7c7d5bd04cafe89f1f1028ae7ed9cbf01a08b8eaad953edb8a2c7268eeb848916efa6cf9f07cfe29ab507a18e948b02b5da86d902a5dcb4cb01b9e99dcf7a888eaf3df8b4c51c93e9ab10f2a5cd08b297b90482eabd02a4fae166fbd961d3cb1effa71e86ff12ccb108b9ff0681b302e8d5018b0006028601c31cb7200aa706001a03b701bb010400001e0d01043018040f0401140416020e0815000d03b701e3020003000601ec0116fbb081fcbb06000601e60109ebdddca38706000c01e00103a3f4c9b6ad06000701da01fbf992ba9b05000601d40172c2d9ebf505000501cf0135b8dd909d05001401ca0106f2c0a0cf05000503b7010a01c0010503b7010501bb0101b0c086c305000503b7013d01b1012b0aa903001a03c001e20110b30244f29085f5b10aa926df09860de3d08197bd06a1d2f4f3b304cbf080b2bf028b9bd1d19101a0aa97b0d753fddbbe8926969df9a716f3dee2b107d19fcbbb07a2c2be8502b69694d702a695b5c501ba8da681570005028f0184b7ab1c99a4e510f5c9a308b3e7f70483ceb302a5b3cf678fd761e6c51f85a91e86ff12cfff08bb280005059101e99b01d1eb689f33cd1cb7200aa90e001a03c001b1010400001a05031a2f010a040504270a020310010102121800090d8c0120a7020004000601f5011788dcf3c5cd06000601ef0109f1ba8cf9a106000c01e90103a5e8d9d38b06000701e301fd8bcfb1ed05000601dd017385a48b8305000501d80135d7e6969b05001401d30106f6c1a99905000509bf010a01c9010509bf010501c40101b1a6d58505000609bf0185c4bfb57ed2bcdf08003d01b1012d01001b01b10120a601109502459a96dad0e70aaf26e509860debd1abdcfb06a5a4fccd9504cec5e3f4a9028cb6feef8701a187b2c2d154aec590cf26acb6d9811781879be707d5d7decd07a6dfbbf302b7cabed102a7c0b8b301baf9bf977a888eaf3ea8bfdd1ca9d79310ffb4a508b8d9b10485fa9502a6de9967cbd1629fb31f97af1e86ff12dae90c9bd1069ea302eaed01d9db6df533eb1cb7200aaf0198001901d1011093010400001dfd02000a000601d30117d4b0ccb9b306000601cd010a91f0a0e1df06000c01c70103b0d08af5f506000601c1010283c9d3ad9306000601bb0175fec8e5fd05000501b6013787eee2e505006001b101260ad103001a039901fc010f8b0246fd91e5ac990ad1278709860e9983c7bc8506b9f5fdc9eb04ddd6c2bed70293a7a9edf901a597cca8af56c39be4b127aa98a1ff17ccc1e19907eeeba0b307bed9858d02bfc8acaf02af89c8cd01bfdecde97a888eaf3ff4efa31d86c9ed11b792db08d4b1cf04939ceb02aea4e76a9faf64e1cd1ffdd11e86ff1398970182000701e801f49302000601e801951dfd200ad106001a039901fe010400001f010f0c3a1d2202090b01020c12000509010107008104000506c7010601d30117e1ddbe82c506000601cd010a97ccd1b7f906000c01c70103b2c49b92d306000601c1010284dc90a4e506000601bb0176c193858b05000501b60137a6f7e8e305006001b101260ad703001a03b501cd010eed0247a598ba87cf0ad7278d09860ea184f281c306bdc885a3cd04e0aca680c10294c2d78bef01a5f4e7baa956f485b6f727c0b181d917d9ea9acf07f3a3b3c507c2f682fb02c0fcd6a902b0b4cbbb01c0cae6ff57000503b50198f7d51d96fc9b11c0fddd08d9a3890495c8cd02afcfb16adba9659abb208fd71e86ff13a381260007028401f5e5020006028401b31dfd200ad706001a03b501e6010300001da1020009000602860117ef8aafcbd70600060280010a9da9828e9306000c01fa0103b4b8abafb106000601f4010285eecd9cb706000601ee017783dda49905000501e90137c680eee105001401e40107959eeafb05000503cd010a01da010506d9010501d50101b7b9aeff05000606d9018a95808f018384b3ed7a888eaf57f68bdb53b1acd14dd6cefb40bd80873d938fd521003501b1013101001b01b1011da0010ed10247cd9f8ee3850add279309860ea9869cc78106c19a8cfdaf04e38289c2ab0295de84a9e501a6d282cca357a4ef89bd27d6c9e1b317e792d48507f7dbc6d707c79380e902c2b180a302b1dfcea901c1b7809558000501f301bd80871da7aec911cae8df08de94c30497f4af02b0f9fb6b97a365d3a920a1dd1e86ff13adeb26000701f301f7b702000601f301d11dfd200add06001a03a401d00104000005040e0702193e0a150b060603020e1400090e93011ce7020004000601dd011880f0f1d7ef06000601d7010aa4f9c3818b06000c01d10103b6fdebd5d906000601cb010287b1f3e6cf06000601c50177dcc0a38105000501c00137efb7cc8905001401bb01079acaf6b3050005038c014c01b1012801001b01b1011ce6010eb7024882d2d587cd0ae5279b09860eb3ddaacea906c687c1f58704e6c9e3c4e30297ad95fcad01a7cea6e49b57e5fbf7c527f495b6ab17f8f3a0cd07fdd18aef07cce4a8d102c4a1b89b02b3c3d29101c2c7a1dd7a888eaf40ed8b9f1dbd9cb111d7f7b708e4d6bb049b848702b2ddb36be79b669f9120b9e51e86ff13bca30183000704ba01f9cf02000503930135f91dfd200ae50700190393010eb3010400001bed02000af727ad098618a8f7c6b3a50ecbe1aa9ee30ab68ed583d922000c02ff0103bcda9cabf306000602f901028ae9aacdc506000602f30179a49f80ab05000502ee0138ccd2de8305001402e90107a6ce909105000504ba010a02df010507bd010502da0101baf6839d05000607bd018ce3f2cd0185c282a77a888eaf59cb9ab154fbbbd34dd6cefb41d9a4b53ea7abdf38fba0a72ef6d0ef2cc0d68d28d884e51deeb3bb1ca993f11c93fda91ada80bb19f29aa918b4e9a311f5b8bd10ff8bf70fc4c2ff0ce696870c91d1d50b8cafed09b1a9e308f3aae90891cde105fcbdbf05d583fd0596ebd504a287ad0485f0c703d9bacf02c7d19b02b6dd91029c89c90191000601da0162cfe55ed8c35a94fd55c1b70c000601ce011cc0bd13dce1128499118d8b0e8bb30cf0db0c9bd108fbcf08999707e38506c9cb0681b305d9d904d99104a5c904899b30000c01a701590af703001a038201eb0148fae6d399ef0b27ad098606d0fdd982ad04eecb8e8aa1029aff9dd68f01a9e5f89a8958f8b8ef9728b6dfd5b918a0ecccef088af9c4a507d9bba29b02c8beb68902b7c4dadb01c58bed9f7a888eaf41d9a4b51deeb3bb11f5b8bd08f3aae904a287ad02b6dd916d9b8967c9db20eff71e86ff13dce178000601db0102fec503000501db0136d31dfd1f0af707001a038601f6010300001bad020009000601dd0118bf97d982c30ed98e9be7f50abfd3a693af12000c01cb0103bff18cdbe506000601c501028cddbaeaa306000601bf017a939adeed05000501ba013980b792d505001401b50107ada59eb70500050383014c01ab012801001b01ab011bac010dd90249bdc78b87c90b8127b7098606d786bb97fb04f384decda7029d8293dda901ab81a5b7ff59c9e8f8e128dbde9fcf18b785acc90892acb9c307e0c0f3fd02caeafbff02b9e1dfbd01c6c0979952000503c00195b2b31e89dcdd1285eaeb08fbbd9f04a5fafb02b8f9b76dfeff68a8bd218e811e86ff13eee726000702950181a3020006029501851dfd1f0b8106001a03c001d60104000000060006029a0118deab8cd7ed0eebe6d4b4db0acd8097dcc112000c02880103c4aadd9eeb060006028201028fb39eac8d06000601fc017baec7fce305000501f70139c8f6f5fb05001401f20107b6d2b2b906d6b8e4c90a000a01e801029ce8a1c305000501e30101be90bda501aaf1e0f5018f9983d50187e799bf7a888eaf5b8ff6d956b684cb4dd6cefb42e9c5fd3fb094b738fba0a72fddd6c72da2b39528d884e51eaffcf31ce7ac9944003101ab013601001b01ab011ad9010dad024a9b81a687c70b8f27c5098606dfc5f7e9b504f9a29c91c9029fecd2cde701acdae4e1f15abbdfb9af298fc2d4a118d68eb2c7089cda90ed07eaaf99d302ce8fddf102bcf0e69301c8bcd1f77a888eaf42e9c5fd1eaffcf3129ce4c50986f0d104abb6b502bc87b96f8af169ad9321b88f1e86ff1488890c9bd10681b303858d01d1eb6df537cb1dfd1f0b8f09ff09bd0983038101e701a5694d372321150f0b07050301130dac010301af00270101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,2,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 205 0x10fd0200050601fb0100050601f50100052101f3021d052b04030f1a04032d020d09020101100510f10203000010e51c00052201d7020b060304210f040f051106011813050d07130005520102000010cf0500050601c70100050601b10100050601af01000506019d01000506019b0201000010830700050601fb0100050601f30100052501ed026f010404140407111503170130030c040102010214050feb020300000fe92000050601e7020100000fe30238300d020a01013401080c010c050fe102031a00430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,2,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block7 (.nil))
      36 274 0x12f10200055701ed023117111d02190913010b08010c0512eb1200051b01db0202310402110556230118180408090301100512d91600051f01cb0201040e1e0e1b0301010101181803011002010101140512c90203000012c12000050601b50100050601ab01000506010501980112810200055b01fb02021d1826030401010127050102010c050206120511f91800051d01f70224181814040e0302021b0e02080301080c01120511f51800051b01e502012a0501180e03040101300104090804100511e11600051f01d50100051f01c10219012806021f28190d01050401010e0511bf0203000011b51a000518019f02020b130148160d14060c0a05020000118b02010000118302011b00450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,2,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block8 (.nil))
      36 301 0x15cf0201000015c3021501050f060f36060118181103020102100515c11d00051b019902050312080f211712060118020c0404031005159702030000158f02020f28111001050101181b1401010e05158b2f00051901fd021f011c1319040f21100a0f0106010e0514fb1400051b01f7020a18041319110b141008020208060502100514f50203000014ed1c00050601dd0100050601d70100050601c70201000014ad0700050601fd0100053c01ef02011a1412084a1e0d03020b0d180d0903100513eb1600051b01e5021203051a0c071d04111b15070d010601100513e31600051f01e10100051f01ab020608040716392a1a0a03060201010e0513a91400051f01a302010000139f0204031826730b0117041012030b010e05139b02030000138902012200450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,2,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block9 (.nil))
      36 471 0x19c90210080224050601060c0629072c020201100519c70203000019bf02150904170101011804141502011101040218020a06040201180519bb020e0810080215030c0c110601150306120d050601140519b90205000019a102021a03110531010903091b02100303011005199d6e00053501e7021a0f1b2d0102170c0d020b0304050e0502000018b91700051f01b1020502171b1404180b0d1701090f010e0518af14000523019f020100001897021201060e04061804250401160311080d0b01120518910203000018850201000017ed020d06100f28060216022f010216010e0517e90203000017bb020e081a17280404161b020c0703010e0517b9020a1e060c181106011305180606010804100517b702050000178d0205050201011818120402601602061217010d0b0114051789018a00053901ef0100053901c5020403021001071730010f0918020b01040403120502000016b1020207121818080c0301181803090d0e0516ad0203000016a302010000168f0201000015f50269271301042f0104141404040e070e0515f302021c30180c0c0a0d010d010307010e0515f10205000015e902170b0b1c0230200907010a0515e7020301031602042c2605011e1004030e0515e50205019000450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,2,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block10 (.nil))
      35 2179 0xa9526cb098601e1b2fdb0bf834b90ff90958147c593d1efbf17ecb19ba59516ceefdcddff0ea7b790aff32c000701ce01e2bd85bad10295bed3f7df01a6bf98e1b952dafbaaf527d28bfee916c7ada2fd07f6e8e69507c2b9e0ff02b1bd88eb2f000701ce01a4d28d03000501ce018c9baf1be2d2a110d4e4c708a3c38b03fbe79702a0fb8365c7eb60a9811ec9951e86ff12abf308ab9d0681b302e3df2f000601ce01e91cb7250a9506001a01ce01c50101000022af02000a9726cd098601e1dfaab7dff14b9fe3bd9ffb47d39dc189c517f189eb839716d3a9ada1850eaa9fc09bc134000701d201e3b595b3eb0295f5a180a501a6dffa99e352eb9ec6b727d9f2b6f316cbe5b68f07f8b0be9707c3f7928502b1f996e92f000601d201b7c8dabf04000501d201989e951be88ddb10d8889d08a593c903fccb8d02a1b3f165dbe960bbfb1ecf971e86ff12afc108acef0681b302e4a52f000501d20132f31cb7250a9707001a01d201ae01000609cc019b26d1098602f9b2dcf58dab01e2b884c6a1cd4bbdac97b5ef47efb19fbdd117fabb8abf9b16dc9ccea7910eaff09ff2dd31000701cb01e5a5b5a69f0296e2bb91b101a7a1bd8ab7538be4fdbb27e9bfa78716d4d5dcb307fbbfee9b07c6f1f49102b2f1b2e52f000601cb01b890eba304000501cb01b0a3e11bf384cf10decfc908caa48b03fe92f902a2a5cd6683e560e1ef1edb9b1e86ff12b6dd08b0930681b302e5b12f000601cb01871cb7260a9b06001901cb012201000701cb01a726dd098601e4c292f1e6e14c9686a5f7cb48c3ecbad9f51896cee8f3a716f6f6b1b9b50ec0e2bef8b12a000701cb01eaf694fdbb0299aa89c4d501a8e685dcb353edb8a2c72898a5f7c316efa6cf9f0884edfea707cfe29ab502b5da86d92f000601cb01b9e99dcf7a888eaf3df8b4c51c93e9ab10f2a5cd14000501cb0182eabd02abc48366fbd963ec811effa71e86ff12ccb108b9ff0681b302e8d51f000601cb01c31cb7250aa706001901cb01218102000601cb01a926df098601e4eebff987cf4ca4ead382c548d1f6a9f3fb189ba7b8d1a916fbb081fcbb0ec3caeee3ff2a000701cb01ebeea4f6d50299e0d6cd9b01a986e794dd53fddbbe8928a08cafcd16f3dee2b10886b5d6a907d19fcbbb02b69694d72f000701cb018da68103000501cb0184b7ab1c99a4e510f5c9a30b000501cb0183ceb303000501cb018fd763ec811f85a91e86ff12cfff08bb100005039601e99b01d1eb689f33cd1cb7250aa90e001a01cb01ed01000601cb01af26e5098601e5f3c78eea994cd197daa3b348fc93f7c28d18a9b1a7ebaf1788dcf3c5cd0ecc83fea6e92a000701cb01eed6d4e2a3029b84bde6ed01a9e98bbddb54aec590cf28b7bfd7eb1781879be7088b8cdeaf07d5d7decd02b7cabed102aca7ef8101baf9bf977a888eaf3ea8bfdd1ca9d79310ffb4a508caa48b0485fa9502abc48367cbd163ec811f97af1e86ff12dae90c9bd1069ea302eaed01d9db6df533eb1cb7250aaf79001901cb0120b101010000000ad12787098601ebe5c58a98e74eccc1d8ddcd4aebbbd9fcf318f993f3a9d117d4b0ccb9b30efbf2abcc9732000601ce0104fed0e3eedd02a2a4dbf89301ae9683fba556c39be4b129bc8d919517ccc1e19908a5cfb6d107eeeba0b302bfc8acaf02af89c8cd01bfdecde97a888eaf3ff4efa31d86c9ed11b792db08d4b1cf04939ceb02aea4e76a9faf64e1cd1ffdd11e86ff13989765000701ce01f49302000601ce01951dfd250ad106001901ce011e85010100001dd702000ad7278d098601eceacc9ffbb14ef8eedffebb4b95d9a7cb8519879de2c3d717e1ddbe82c50f84abbb8f8135000701cb0181b993daab02a3c8c391e501aef8a8a4a356f485b6f729d3c0b9b317d9ea9acf08aaa6bed707f3a3b3c502c0fcd6a902b0b4cbbb01c0cae6ff7a888eaf4098f7d51d96fc9b11c0fddd08d9a3890495c8cd02afcfb16adba9659abb208fd71e86ff13a38164000701cc01f5e502000601cc01b31dfd250ad706001a01cc01d601020000000add2793098601edefd3b5ddfb4fa59be79fa94bbff6f599971995a7d1dddd17ef8aafcbd70f8ce4cad1eb31000701cf0184a1c3c5f902a4ecaaabb701afdacccda157a4ef89bd29eaf3e1d117e792d48508aefdc6dd07f7dbc6d702c2b180a302b1dfcea901c1b7809539000601cf01bd80871da7aec911cae8df08de94c30497f4af02b0f9fb6b97a365d3a920a1dd1e86ff13adeb26000701cf01f7b702000601cf01d11dfd250add06001901cf011da9010100001cef02000ae5279b098601efa187d2e1b34fe0ad9bcb914bf89eb281af19a88a90d5e51880f0f1d7ef0f98868a80a335000701d501888283aae102a6c6decdcf01b0ddd2aec957e5fbf7c52a8a8dc1f917f8f3a0cd08b59ca6e507fdd18aef02c4a1b89b02b3c3d29101c2c7a1dd39000501d50140ed8b9f1dbd9cb111d7f7b708e4d6bb049b848702b2ddb36be79b669f9120b9e51e86ff13bca327000601d50102f9cf03000501d50135f91dfd250ae507001901d5011cee010200001bf3020100001bb502000b8127b7098601f48dfeb8adb751afaa92e4bd4dbda8c6ee8319e9e2ecfa8118bf97d982c30fbfbba7e2e709c3d787c7d1059593e2cbcd02acc395c5a301b4a8a6c39559c9e8f8e12af7a7d38518b785acc908cb87f7810892acb9c302caeafbff02b9e1dfbd01c6c097990180da9da54295b2b31e89dcdd1285eaeb08fbbd9f04a5fafb02b8f9b76dfeff68a8bd218e811e86ff13eee70c9bd10681b30381a301d1eb6df537851dfd250b8109ff09bd0983038101e701a5694d372321150f0b07050301131bb4010200001ae101dd00050601c9020100001abf023b01131c0a1d0a2605060a051abd020300001aa702041b0f0c12062d031a0b010604010e050200001a870203030518023f1e1d0a0204030101010110051a83021103021405010f09181828060b040b0110051a810205000019dd02016400450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1279,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block6 (.nil))
      17 2047 0x4060202010500050a90011814042d02012b0516030a00060aac010314021505165c1b0201180e090102171011000c0a96011201d80109c7bfa8818d06000c01d2010397eab880af06000701cc01f4d9bb99e905000601c6016f9d83d1c705000501c10133f3f994ff05006501bc012701001b01bc01249501129d0242f4bb9887db0a8326b9098616a6e98882c90db0f29eb4df068acb99baf104bafbb4e6f50283c3dde8fb019bdbebbefd51c8beb3a32589d6c5ed169fb3f6db07b591a7c90787e0a0f706d98eeaa502ada08afd029ddaa3b701b4e086cb5294b1c53ca082991bb1bb9710b7a3c10894eedd03f4e3f1029cfba56493fd5efeb71e93831e86ff128bb5089cbb0683e702dee901d2bf689f328f1cb7220a8301a3001901f701128a010300006e0502010e0c14040e060d0f1814041602011219000906e90123c9020004001201dd0109cd9bd8d7a706000c01d7010399dec89d8d06000701d101f5ebf891bb05000601cb016fdfcdf0d505000501c6013493829afd05001901c101050397014c01bc01280a8903001a039c01c80111e902439cc1ece3910a8926bf098616b495f9cbdb0db8f3c8fa9d068e9da194d304bdd198a8df0284df8b86f1019cb986d0f751f9a885e9259fefa5c716acdcb09107b9c9badb078bfd9ee506dd8ff2ef02aed4b4f7029f85a6a501b5cc9fe152c5c8cf3cc48acb1bc1edc510c18ec30899e09703f78fd3029ea5ef64cff75fb7a51ea5891e86ff12969f08a1b10687b502e0bb01d3bd689f32ad1cb7220a8901a2001a039c01e40104000023b1020009001201e20109cf8fe8f48506000c01dc01039aaff8a6d706000701d601f69ce1e48105000601d0016ff5e6d0af05000501cb01349daff2a705001901c60105078c010a01c10105078c014201bc012901001b01bc0123b00111db0243a9eedeaca30a8b26c1098616b8cfca8ee10dbbc9acbc87068fb8ceb2c904bec38ee9ad028592efbbc3019cd88fd6f55289cba1ab25a7a29ae516b194c3a307bb86ebe1078db1c8df06debaf5dd02af90c2f5029fbea79f01b5f0a89352d5fafd3cd08db11bc7a8ff10c4b299089bb0d503f7f3c9029ededd64e3f55fca9f1eab8b1e86ff1299ed08a3830688cf02e18101d3e7689f32b71cb7220a8b01a3001a03c301d8010400001801010101011701191d050b033c0109021600070786012006020301010315030f0504160218300a0c02011415000e0d92010601d80116c5fcbbd7f306000601d20109d4ec99ca9f06000c01cc01039ca488c3b506000701c601f7af9edbd305000601c00170b8b0efbd05000501bb0134bcb8f8a505006501b601270a9103001a03c801e70111bd0243d1f5b387d90a9126c709860dc3cad781c506938ad68cab04c198f2ab970286ae9cd9b9019db5aae8ef52bab4f3f125bdbafabf16bebcfcd907bfbefef30791cec6cd06e2bbfea702b0c4ecef02a0e9aa8d01b6dcc1a9538792873cf495e31bd7dbad10ce9d9b08a0a28f03fa9fab02a089a7659fef60838d1ebd911e86ff12a4d708a7f9068c9d02e2d301d4e5689f32d51cb7210a91019c001a03c301b3010300006806093102060d031503131d060606040216000503c30117031c0a0e170118030b0a18060e040f000c06cf010601e70116ceefdcddff06000601e10109d8d4ba83db06000c01db01039dc6e8d6c906000701d501f890f280df05000601cf0170e4e2aef105000501ca0134d194a6f905001401c50106e592848306d6b8e4c90a000a01bb01029ce8a1c305000501b60101adea80e705003d01b1012a0a9503001a03a201b901119f0243eccf9699fd0a9526cb09860dc8f69e85990695c1b0c89704c2fcdfacb3028795e5c2dd019df3bcf4eb52dafbaaf525cca0e4fb16c7ada2fd07c2b9e0ff0794b79ac102b1bd88eb02a1dbac8101b7a4d28d57000501f1018c9baf1be2d2a110d4e4c708a3c38b03fbe79702a0fb8365c7eb60a9811ec9951e86ff12abf308ab9d0681b302e3df2f000601f101e91cb7200a9506001a03a2019c0103000008060104031a3e05191207030804070104011218000503a001010700810000000022a302000c000601d30116d3a9ada18506000601cd0109dac8caa0b906000c01c701039e9898e09306000701c101f8c1dbd3a505000601bb0170fafb8ecb05000501b60134dbc1fea305006001b1012601001b01b10122a201119b0243f9fc87e38f0a9726cd09860dcbcc81c7830696dcdde68d04c3eed5ed810287c9c9f7af019e92c5fae952eb9ec6b725d3d3da9916cbe5b68f07c3f792850795ebc4bb02b1f996e902a294acfb01b7c8dabf58000501e801989e951be88ddb10d8889d08a593c903fccb8d02a1b3f165dbe960bbfb1ecf971e86ff12afc108acef0681b302e4a52f000501e80132f31cb7200a9707001901e8011191010400000504141d0824041304011e0c020202011017000a0386010601d30116dc9ccea79106000601cd0109deb0ead9f506000c01c701039fbaf8f3a706000701c101f9a3aef8b105000601bb0171a7accdff05000501b60134f09dacf705006001b1012601001b01b10121f5011183024494d5eaf5b30a9b26d109860dd0f7c8cad7069993b8a1f904c5d2c2ee9d0288b192e0d3019ed0d886e5538be4fdbb25e2b9c4d516d4d5dcb307c6f1f4910798d498af02b2f1b2e502a386aeef01b890eba37a888eaf3db0a3e11bf384cf10decfc908a8b4c503fe92f902a2a5cd6683e560e1ef1edb9b1e86ff12b6dd08b0930681b302e5b101d1eb689f33871cb7200a9b09ff09bd0983038101e701a5694d372321150f0b070503011310fa010301b500190101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1279,1,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 197 0x10fd0200050601fb0100050601f50100051f01f30201141c12020e0d013002040a01080e0510f10203000010e51a00052001d702010101011818110403644202020707030501120502000010cf1b00050601c70100050601b30100050601af01000506019d01000506019b0201000010830700050601fd0100050601f30100051d01ed02021107181103017605390f010c050feb020300000fe91800050601e7020100000fe3020b0409042506192f01170103080a030110050fe102031e00430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1279,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block13 (.nil))
      36 277 0x12f302061002180c12270346030a0512f11100051b01ef020702020101140c0226783004050b0401100512eb1600051501db023710092d0211220a05080a0512d91000051b01cb02101014180a0e120519120501050e0501100512c90203000012c11c00050601b50100050601ab01000506010501920112810200054f01fb021408030d0b1d1301112b0e170c0511f91200051701f702020c0a33160230050e0401010c0511f51200051b01e50201080418180a1f012903020701090f01100511e11600051f01d50100051f01c302130903010b200332181f020806020e0511bf0203000011b71a00051e019f0233010c050403161a2907030601040a011005020000118b02010000118302012100450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1279,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block14 (.nil))
      36 331 0x15cf0201000015c3020c131d08130c051711071b170c0515c102030000159b02101010041804140b0c010c241204010210051599021a180c0b01040f050d0a01141f090a031005159702050000158f02051907111318051817010901070102051005158b6400051701fd020801042c4c1505080c0101010c0514fb1200051901f9020c080a021404180b0d18330805090e0514f50203000014ed1a00050601dd0100050601d70100050601c70201000014af0700050601fd0100053801ef02100114170504141502191c0507050301100513eb1600051701e5020602292518150106140216010c0513e31200051f01e10100051f01ab0218020f0917200a3703070b0101020e0513a91400051f01a302010000139f02080d05154a0201181c05070106020e05139b02030000138b02221e080a26080f01220e041004010e05138902033500450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1279,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block15 (.nil))
      36 481 0x19c9027101040215030b0c010b0c0118121e1002050101140519c70203000019bf02121e041404140c0a1a0315010c0519bb021410081d011701150318180207010a020201120519b90205000019a1020e0a18180a0509040d071817010314021005199d6400053101e902050614011b2e2d070703050106010e0502000018bb1700051b01b102190324181907030b28170a0518af1000052101a1020100001897023a3205070e080216020a0d190207010f100518910203000018870201000017ed020e06100503182d0e0a031b0508020601100517e90203000017bd020102191b15020c0a0d0e1a1402010e0517b902170c080b010c0c110403043507090e0517b702050000178f02360217010e170f101c1008010c05178d021101060d1d05012f2f0209010c030e0517890205000016f1020c02111f0b200419100206190c0516ef01aa00053301c50264122d050b0d170117010f0c060b0401100502000016b1022c110c01140417051301180505090501100516ad0203000016a302010000168f0201000015f50220181106012b0401160e0e0f05030e0515f3020b081e0e220b0b1307100809060a0e0515f10205000015e9020e0b25060f01021101031a320c0515e702022b0f0206122427090d0a0515e50205018e00450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1279,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block16 (.nil))
      35 3061 0x22c702000a9526cb098602e4a3d2dce1cf01d5e29884bac947a0ddac93c343eccf9699fd16ceefdcddff15b9bed085bd0dc8f69e8535000816d501c2fcdfacb3028795e5c2dd019df3bcf4eb52dafbaaf525cca0e4fb16c7ada2fd07c2b9e0ff0794b79ac102b1bd88eb02a1dbac8101b7a4d28d39000501d2018c9baf1be2d2a110d4e4c708a3c38b03fbe79702a0fb8365c7eb60a9811ec9951e86ff12abf308ab9d0681b302e3df2f000601d201e91cb7260a9506001a01d201c601000609f4019726cd098602e4e9e09ddef501d68ca091ec9347aee085f9b143f9fc87e38f16d3a9ada18515bddaee89cf0dcbcc81c78331000701d501c3eed5ed810287c9c9f7af019e92c5fae952eb9ec6b725d3d3da9916cbe5b68f07c3f792850795ebc4bb02b1f996e902a294acfb01b7c8dabf39000501d501989e951be88ddb10d8889d08a593c903fccb8d02a1b3f165dbe960bbfb1ecf971e86ff12afc108acef0681b302e4a52f000501d50132f31cb7260a9707001a01d501af01010000228302000a9b26d1098602e5f5fb9fd9c101d6e0b0accfa747cae5b9c58d4494d5eaf5b316dc9ccea79115c693aa91f30dd0f7c8cad73b000701d501c5d2c2ee9d0288b192e0d3019ed0d886e5538be4fdbb25e2b9c4d516d4d5dcb307c6f1f4910798d498af02b2f1b2e502a386aeef01b890eba339000501d501b0a3e11bf384cf10decfc908a8b4c503fe92f902a2a5cd6683e560e1ef1edb9b1e86ff12b6dd08b0930681b302e5b12f000601d501871cb7260a9b06001901d5012201000501d501218302000aa726dd098602e99acca5c9a501d8dce0fcf8e3489ef5d4a8a144e4e394ac9f16f6f6b1b9b515dfbcdeaadf0de0fa9dd5d336000701d501cafe89f1f1028ae7ed9cbf01a08b8eaad953edb8a2c7268eeb848916efa6cf9f07cfe29ab507a18e948b02b5da86d902a5dcb4cb01b9e99dcf7a888eaf3df8b4c51c93e9ab10f2a5cd08b297b90482eabd02a4fae166fbd961d3cb1effa71e86ff12ccb108b9ff0681b302e8d56d000601d501c31cb7260aa706001901d501218202000501d501ef02000aa926df098602e9e0d9e6c6cb01d986e98aaaad48acf8ae8e8f44f29085f5b116fbb081fcbb15e3d8fcaef10de3d08197bd35000701d501cbf080b2bf028b9bd1d19101a0aa97b0d753fddbbe8926969df9a716f3dee2b107d19fcbbb07a2c2be8502b69694d702a695b5c501ba8da68139000501d50184b7ab1c99a4e510f5c9a308b3e7f70483ceb302a5b3cf678fd761e6c51f85a91e86ff12cfff08bb28000503a301e99b01d1eb689f33cd1cb7260aa90e001a01d501ee0102000020b302000aaf26e5098602ebb382a9bebd01da8581b2bf8b48d780bbbfd9459a96dad0e71788dcf3c5cd15f0add6bba70debd1abdcfb3b000701ce01cec5e3f4a9028cb6feef8701a187b2c2d154aec590cf26acb6d9811781879be707d5d7decd07a6dfbbf302b7cabed102a7c0b8b301baf9bf977a888eaf3ea8bfdd1ca9d79310ffb4a508b8d9b10485fa9502a6de9967cbd1629fb31f97af1e86ff12dae90c9bd1069ea302eaed01d9db6df533eb1cb7260aaf79001901ce0120b2010200001e8702000ad12787098601dfd08b9689f54ac5aeb283a746fd91e5ac9917d4b0ccb9b316b88dd581d90e9983c7bc8535000701cb01ddd6c2bed70293a7a9edf901a597cca8af56c39be4b127aa98a1ff17ccc1e19907eeeba0b307bed9858d02bfc8acaf02af89c8cd01bfdecde97a888eaf3ff4efa31d86c9ed11b792db08d4b1cf04939ceb02aea4e76a9faf64e1cd1ffdd11e86ff13989764000701cb01f49302000601cb01951dfd250ad106001901cb011e86020006039901d7278d098601e0cea3be9ed34aefb6bfb4f147a598ba87cf17e1ddbe82c516c4e2af8e8f0ea184f281c32a000701ce01e0aca680c10294c2d78bef01a5f4e7baa956f485b6f727c0b181d917d9ea9acf07f3a3b3c507c2f682fb02c0fcd6a902b0b4cbbb01c0cae6ff39000501ce0198f7d51d96fc9b11c0fddd08d9a3890495c8cd02afcfb16adba9659abb208fd71e86ff13a38126000701ce01f5e502000601ce01b31dfd250ad706001a01ce01d7010100001dab02000add2793098601e1ccbbe6b3b14b99becce6bb47cd9f8ee38517ef8aafcbd716d1b7899ac50ea9869cc78134000701cb01e38289c2ab0295de84a9e501a6d282cca357a4ef89bd27d6c9e1b317e792d48507f7dbc6d707c79380e902c2b180a302b1dfcea901c1b7809539000501cb01bd80871da7aec911cae8df08de94c30497f4af02b0f9fb6b97a365d3a920a1dd1e86ff13adeb26000701cb01f7b702000601cb01d11dfd250add06001901cb011daa0200050399010ae5279b098601e2f4dc9bf9d94bd1c9b3fdf34882d2d587cd1880f0f1d7ef16e2a881ab8d0eb3ddaacea92b000701ce01e6c9e3c4e30297ad95fcad01a7cea6e49b57e5fbf7c527f495b6ab17f8f3a0cd07fdd18aef07cce4a8d102c4a1b89b02b3c3d29101c2c7a1dd7a888eaf40ed8b9f1dbd9cb111d7f7b708e4d6bb049b848702b2ddb36be79b669f9120b9e51e86ff13bca364000701ce01f9cf02000501ce0135f91dfd250ae507001901ce011cef010100001bf502000af727ad098601e5efa594b7f34ccfe1dc92d148fae6d399ef18a8f7c6b3a51788a68fd0af0ecbe1aa9ee335000701cb01eecb8e8aa1029aff9dd68f01a9e5f89a8958f8b8ef9728b6dfd5b918a0ecccef088af9c4a507d9bba29b02c8beb68902b7c4dadb01c58bed9f7a888eaf41d9a4b51deeb3bb11f5b8bd09b1a9e34d000501cb01b6dd916d9b8967c9db20eff71e86ff13dce112000601cb0102fec503000501cb0136d31dfd250af707001a01cb01f401000604e4018127b7098601e7c1cdd7afe54d95ef9d8ff749bdc78b87c918bf97d982c3179db3a5e5890ed98e9be7f52a000701cb01f384decda7029d8293dda901ab81a5b7ff59c9e8f8e128dbde9fcf18b785acc90892acb9c307e0c0f3fd02caeafbff02b9e1dfbd01c6c0979939000501cb0195b2b31e89dcdd1285eaeb09b9f4f50f000501cb01b8f9b76dfeff68a8bd218e811e86ff13eee712000701cb0181a302000601cb01851dfd250b8106001901cb011bb501010000000b8f27c5098601e9e886b58aeb4df88291d8f94a9b81a687c718deab8cd7ed17baf8f882870eebe6d4b4db32000701ce01f9a29c91c9029fecd2cde701acdae4e1f15abbdfb9af16000601ce01d68eb2c7089cda90ed07eaaf99d302ce8fddf102bcf0e69301c8bcd1f77a888eaf42e9c5fd1eaffcf3129ce4c509c5f7db31000601ce0187b96f8af169ad9321b88f1e86ff14888911000701ce01858d02000601ce01cb1dfd250b8f06001a01ce01e1010005039901cb02000b9327c9098601eabc96cfedff4e9487c5a4d54ab5db8999eb18e79eadddf917c3b1b48aab0ef1929bb8af2e000801cb01868992e502a0d49bb78b01ad98f6eded5adca5f0b315000601cb01defed8eb089fd4f2f907ed97edc702cf87f9ed02bde2e88701c984e2db1d000501cb0181cbc91ebaf3e712a3abf109c9afaf0f000501cb01bcf9956fb2ed69d38721c4931e86ff148fa512000801cb019901000601cb01df1dfd250b9306001a01cb01ca01020000000b9527cb098601eae69edd9fc94ea28a9f8ac34ac387fae2fd18ebd7fea0ff17c7cdd28ebd0ef3e7fefa9931000601e60104fbf7ffd3b302a187ffebdd01adb7fff3eb5aecc98bf517000601e601e3b6ebfd08a192a3ff07eecc97c102cfc487eb02be9be98101c9a8eb8d1d000501e6018dceaf1ec0afa112a6cfc709cb8b990f000501e601bdb2836fc6eb69e68121ca951e86ff1492f312000701e60186df02000501e60137e91dfd250b9507001a01e601bf010100001aa902010203011404110207107e112110060110050200001a8902000b9f27d5098601ecb8c7a097bb4ee897e087e94b85e8b2d0d71981f890f09d17dcdae8a3970f8194f0c3ab0984def093b30580b1d096b902a38af5f2f701aed3ad91e15bbdf995bf3189baa4c118f9cfcbd708a8c5999d07f5d1e9a302d1f0cde102c0b8ede301cadd95877a888eaf43c9dcad1edbd8c312b781f509d3d6ab04f4d1bf02bfcea970aae16ac4e321e89f1e86ff14a4f90c9bd10681b30389bd01d1eb6df5389b1dfd250b9f09ff09bd0983038101e701a5694d372321150f0b07050301131a880102000019dd020101ef00450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1805 0xc080505110718051032010f090507050501010114000000180104371b05041e1805070b24000d0dda010ef32ba709860983b9e9abc306cfaab3d38f038193a38ec101e78bc8a2a7798687b0b93782e0b8f72181d3bbe10b80c6becb0abd99d2f537000601af01bf88c6a704000601af01bfcce7a373e8c3bf08000901af01c5e5890890b99107000901af0194d1a75ec5c92ce7f31e80fd139a9f0c9cab12000701af01dfbd02000801af01f301001a01af01d10101000010cb02000ef92bad098609878b93e0e906d1ffd2e0cd0382aeb1a0a301e7e8d0e09579b6e7a08b3798f4e085218ef9a0830b84fde0810ac1b5e4bf40000601af01c0bccc9504000601af01c099fc89749795dd08000901af01ccb9fb0893dc9307000901af01958d955ec5c92cf9f91e80fd13a1fd08fee512001001af010ef902001a01af01ca0102000010b502000f8b2bbf09860991ff9380db06d9ffb089870385ffdbd5c901e9ffea99df7ac986ef8137dbb1d5af21b6eacce90b92a3c4a30ace8a999d40000601b301c4d8dddf04000701b30181babb5ac4f99307000901b301e0b8d1089dc59907000a01b301c0df5ec5c92db08b1e80fd13b9970989cf11001101b3018b01001a01b301b401000806e10110b302000f8d2bc1098609939aa192bd06daf18fe2f10386b3b5dbbf01ea9eed83d97ad9a6e9c737e2e38d8921bba1ee9f0b93e0cfb50acfbe9f8b3b000601a601c594dfd904000601a601c29b96dd5ad0f9c508000901a601e2d4f7089ed0ef07000901a60196d4d95ec5c92db68d1e80fd13bbe1098ae912000f01a601200f8d03001a01a601b201000606d5019d2bd1098606e1ff8db1c10389d1868aef01ec9783d3a97bdba6bdf7389deecad921dedbf9cf0b9fc9a8c50adadecdfb30000601a601c8f4efa904000601a601c3e8f8ed5bb0fcd508000901a601f4b7a708a7ae9f07000901a60197f4a95ec5c92de69d1e80fd13d0b10994b912001101a6019d01001a01a6019f0100060891019f2bd3098606e2f0ed8bab038a84e090e501ecb686bda37bebc6b8bd38a5a082b321e3939b850ba186b3d70adc92d3e930000601bf01c9b0f1a304000601bf01c482d58f5bbcfd8708000801bf0110f6d3cd08a8b9f508000901bf019888a35ec5c92dec9f1e80fd13d2fb0995d312001101bf019f01001a01bf019d010100000103011a36181102470115036012000905b901108502000fb52be9098606ecd489e7b9038ebdbed1f701ef8ba5cae17d9ea5fcbf38f6bfe7912293f38ad70bb1a6ae9d0aebcf94a335000601a301cec586e104000701a3019dcc855cc181ad07000901a3018f8aef08b4baa707000901a30199e3e15ec5c92eaeb51e80fd13efa909a2f112000f01a3011f0fb503001901a3011084010200000fff02000fbb2bef0986038fd8cce3d901efe8ae88cf7dcf85ec91398cd48e9f22a198eef90bb5ddcfd30aefeba5ed35000601a701cff98ccf04000601a701c6eae0eb5ce582c308000901a70195dfe108b7dda907000a01a7019fcf5ec5c92ec0bb1e80fd13f78709a6bf11001101a701bb01001a01a701fe01020000010700810ff702000fc32bf709860391a7b4fbb101f0e4b9b0b77e9085d6a939aa99ed8722b2f5f4d10bbbd1fc9b0af5bbbda5380006019a01d1e994b7040006019a01c7d1d1f35d95848b080008019a01119ed0f908bc8c81080009019a019aefb75ec5c92ed8c31e80fd1481af09aba712000f019a011e0fc303001a019a01f601020000000fc92bfd098601f1c1c1eea57ec0e5c5fb39c0ae949522c09bd8f30bc0899dd10af9d7ceef2b000601c801d39d9aa504000701c8019ee6d95db985a107000d01c801bfaf8303000a01c801aba55ec5c92eeac91e80fd14898d09aef511001101c801c901001a01c801ef01010000110e0a1201291c0101010f08011d070a01021200000043042c04240808151014050601010e2a000a03cf010fcd2c81098601f1ffc7c2997ee1a5bb8739cf9183c922c98a9bdf0bc383b3f50afcbfdacb250007019a01959e99030007019a01d29f9d5dd1868507000d019a01c1c6af03000a019a01d3995ec5c92ef6cd1e80fd148ea109b1a9110011019a01cd01001a019a01eb010006019a01cf2c83098601f29ecaac937ef1c5b5cd39d6c2bba322cdc1bd950bc4c0bf870afdf3e0b9240006019401d4d1a093040006019401c8ebfbbf5ddd86b708000d019401c2d2850300090194019be7935ec5c92efccf1e80fd1490eb09b2c312000f0194011d0fcf03001a019401e90100050194010fd32c8709867f9285aad939e5a5aad722d6b080810bc7bad5ab0b80dbec9506d58de1db03d5c9a487029cafa0c901c99fb4835df5879b38efecf519ed82fb0fc1b4fd08c4e9b103d8dbed029bd0db019c8f875ec5c92f88d31e80fd1495ff09b4f706809902dd9701d1c16ddf31f11df71c0fd309fd09bd0983038101e701a5694d372321150f0b07050301130fe501010191002f0101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block18 (.nil))
      34 2477 0x8040a141e120b07060c0c180f0405011011000715c301128502000df72aab09861ef9969ed8ef12c8da92b5a908b8a8fcde8706989e8691e302e88dd49fad01d88898f99b7196ca82c533b8e7bbab1eeef1a3cd0aa4fb8bef09e5fee7d109a792b59103a1ffcd9b038d8691db01b3928ee771fff2935f000a10f301c701000e09f3018afc9b5ec5c929f2f709000701b801b6cf02001101b801f701001901b801128402000502f3010dfb2aaf09861f8287dbdb9312ce84d0d0a508badf9981cb069a81c5c5b702e8f588ab9901d8c69ecd8f71b789f7d133c7caaadf1ef7dfe6b90aa7f5a29309e8e6f3ad09a9e8baed03a2f7d18f038df893cf01b3c5c7ab72a0d0a75b000908bb01a99de103000e01bb01a48f5ec5c929fefb1e80fd1280cb0bb9f306809914000501bb01c101000801bb01fb01001a01bb01fd010005049f01fb02000dfd2ab109861f86c0ba9ca512d0d9efdde308bbfaa793ad069af3a59fa102e9a8e2b18f01d8e5a1b78971c7a9f29733cefbe2b91efc9787ef0aa9b2ada509ea9af99b09ab93bddb03a3b3d389038eb194c901b3dfa3cd72b0ffb138f4deaf62000501b201abc98703000d01b2018bb8895ec5c92a84fd1e80fd1282910bbbc50680db02dd9701d1d31b000601b201220dfd03001a01b201fa01000605ce01892abd098612e0d9aaaed708c39cfbfdf906a09de3ba9d02ebdefed4d301da9fb2b2e572a8e9d1bb33fba4b0d51f96e2d0b30ab2a0f09109f2d39caf09b395ceef03a69bdee50391879aa501b4f9cd99739399ed39a5ccf358000501b201b9cceb03000d01b2018cafe55ec5c92aa9891e80fd1291cd0bc5b10685ef02dd9701d3871b000801b2018901001a01b201e701000605ce01932ac7098612ee83c5f28d08c9a4c2d6e306a4d6c1fbaf02ede1c0f2a101dbbac0c4c772fa89b69934a09bc7971facf6f7c10ab9d2a7eb09f9d7b9d509b9ecdd9503a8c7e8c70393a49f8701b5fa9ac373e5859f39cea98158000501b501c5a5a903000d01b5018d93c75ec5c92ac7931e80fd129ebf0bcdcb068a9502dd9701d49d1b000801b5019301001a01b501d7010005078001c502000e9f2ad3098612fe8380c38108d0c797c1af06aa818096ab02f097dd95e501dcf4d1c0a373dbc995bd34ccc495b31fc7c2c0850ac2c0ead70a828fdce909c1eeeea903abaff4a30395faa4e301b794c48f74c79fdb39ff97c55c000501b501d3a98d03000e01b5018ba35ec5c92aeb9f1e80fd12adfb0c9bd1068fa902dd9701d5d11a000801b5019f01001a01b501c40102000011b902000ea72adb09861388d7fcf8f908d5b3d088b706adc7fefdd302f1e6c5adbd01ddf0dce88b749cc8ffd534ea89f49b1fd99fc5dd0ac8b5979f0a87dff4a109c79af9e103ad9ffc8b0397dea8cb01b7fbb5977588dc833a9fe19d62000501b201dcd6a503000d01b2018edb8b5ec5c92b83a71e80fd12b8a30c9bd10692e102dd9701d6c91b000801b201a701001a01b201b801000605cb01b72aeb0986139e81f5e4e908df8cc196c706b4d5fccca302f58495dced01dfe8f3b7db759ec8d48535a595b1eb1ffcd9d18d0ad49df0af0a9380a39109d1f390d103b1808bdb039ba6b09b01b9c997a770968d9354000901b20183949503000d01b2018ffadb5ec5c92bb3b71e80fd12ccf30beb8f12000701b201d8b902000801b201b701001a01b201a101000601b201c52af9098613b0d6cfc39b08e7caa492f506baf29ac18902f7ee8c86a701e1c2879db17690a8adef35d8efb7e1209bdcbb870adec9bead0a9ceccc9309dba0a4d303b4a499b1039eb5b6f101bafd9d957182f7d954000901b20192da9f03000e01b20186b15ec5c92bddc51e80fd12def90bf6cd11000801b2018b01000801b201c501001a01b2018d0100050a91010ecb2aff098613b8d6acebd508eb9bcec89b06bdc7b9cec702f9899a988901e29f8fdb9f76c1889dc135ef83deef20a9829fa90ae380dfe30aa188dddd09dfa1ad9d03b5d89f9f039fe0b9df01bbcab1fb71b1c9f755000901b50199af9103000e01b501c29f5ec5c92befcb1e80fd12e6d70bfbc311000701b501dae502000801b501cb01001a01b5018501010000118102000ecf2b83098613be80eb86d108edd1eaebdf06bfaaf9829b02f9f0cea3f501e2dd95af9376e1c892cd35fde6cea320b1f0e2950ae5faf6870aa3f0e9b909e1f7b2f903b6d0a39303a0d2bbd301bbfdeabf71d0d68b5e000901b2019de7dd03000e01b201ea935ec5c92bfbcf1e80fd12ebeb0bfee711000801b201a101000801b201cf01001901b201118002000602e701d12b85098613c0d68a948f08eeecf8fdc106c09cd8dc8502faa4a8a9eb01e2fc98998d76f1e88d9336859885fd20b6a883cb0ae7b881990aa5a4efa709e3a2b5e703b78ca58d03a18bbccd01bc97c6e171e09c9554000901b501a0848303000d01b50191fe8d5ec5c92c81d11e80fd12eeb50c80b912000801b501bf01000801b501d101001a01b501fd0101000010f902000ed52b89098613c680c8af8b08f1a395a18506c280988fd902fb8bdcb5d701e3ba9ded817792a8829f3693faf5b120bf96c6b70aeab297bd0aa88cfb8309e5f8bbc303b884a98103a1fdbec101bccaffa571ffa8a95e000901b201a4bccf03000e01b201a6815ec5c92c8dd51e80fd12f3c90c83dd11000701b201dbfb02000801b201d501001a01b201f801020000000ed72b8b098613c8d5e7bcc908f2bea3b2e706c2f1f7e9c302fbbfb6bbcd01e3d9a0d6fb77a2c7fce5369bacad8b20c3cde7ed0aebefa2cf0aa9c180f109e7a3beb103b8c0aafb03a2b6bfbb01bce4dbc7728eeeb35b000901b901a6d8f503000d01b90192b9fb5ec5c92c93d71e80fd12f6930c85af12000701b901dc9902000801b901d701001a01b901f5010100000107008110e902000ee12b95098613d68082ffff08f8c5ea8bd106c7aad6aad502fdc1f8d99b01e4f4aee8dd77f3e7e1c336c0a3c3cd20d9e28efb0af3a0daa90ab0c59e974a000601d801baecb4dd04000601d801bde5a8f172dccce508000901d801b1e6b303000d01d801939ddd5ec5c92cb1e11e80fd1383850c8dc912000701d801ddaf02000601d801210ee103001a01d801e80102000003011917010f5d100d071806100e0c0110000000190119130103131b0101311005040e28000a01b3010eed2ba1098608ffe8bef69d06ccd594c5d102fff894fcdf01e6aebfe4b978d5a7c0e736eccc91e920f4add7bf0afc8f9d950ab8fdc1ab06d58de1db03bdd4c0b9029cafa0c901beffd2bd73b9f1a138efecf519ed82fb10bf9097088ffda303d8dbed029bd0db019495b95ec5c92cd5ed1e80fd1392c10c9bd106809902dd9701dee36ddf31f11df7200eed09fd09bd0983038101e701a5694d372321150f0b070503011310d9010101a9003b0101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block19 (.nil))
      24 1955 0xd9d29d109861db19d81e5c511d0de9ad6c30881e580becd05f09fb3c7c102d5f78094ef01cd9499d9a96bbbabf7f730ecb6f0d91da7bac3cf09e2be96c509a6d8dffb08eb82b4bb038cf2f5a902f980e6e953000601bb019fabd103001901bb0183faa95ec5c927e49d09000701bb01ece502001101bb019d01001a01bb01af010005068401a702000da129d509861dba8ebee7e911d688d8f1bf08849b9ce29105f282f2fb9502d6deb4a0db01cdd29fad9d6bdbebed8330fb99e08d1db0a986bb09e5b8ace909a9c0ebd708edd8ba97038deaf99d02f9f2e8dd01aacfc6df6cc089e538efecf562000501d101c1b4fd03000e01d101a29d5ec5c927f0a108000701d101f08902001101d101a101001a01d101a601020000070217012907171405180e080112000906a90113a302000da329d709861dbec79da8fb11d8ddf7fefd0885b6aaf3f305f2f4d2d4ff02d7928ea6d101cdf1a297976bec8be7c93182cb97e71db4e0a7f109e6f5b7fb09aaf4f1c508ef83bd85038ea6fb9702faabe9d701aad9ebd36cd0b8ef38f3a3f163000501bc01c2acd903000d01bc0184b6975ec5c927f6a309000701bc01f1db02001101bc01a301001a01bc01a2010203000801bc01ad29e109861dd4e2f5eed511e68893c2b3088bbdf1ccdd05f7adb1969102d994d0c49f01cf8cb0a8f96cbdabcca731a7c2aea91dcaf4ceff09eea6efd509b1f98eeb08f5dacbab0390d384f902fcc8eeb901abdab8fd6da2a4a1399e92ff5e000501bc01ce859703000d01bc018599f95ec5c92894ad09000601bc010af9f503001101bc01ad01001901bc01138d010104000609f001000db929ed09861defb7acf5c111f687ce93a70892e0c6b7a905fcd7efb18d02dbcaece7e301d0c6c1a4d56d9eebabcb31d3eafcc51de5c097c309f795b2c109bab1b1ff08fddcdcbf0393bb90d502ff9ef49501acf4e2c96e84bedd39d1cbc360000501e001dc88fb03000e01e00191d55ec5c928b8b908000701e00183e102001101e001b901001a01e001f50101000013051206041418151b03020110030e0000000206112225060218120915010c24000b03b101bb29ef09861df3f08bb6d311f8dceda0e50893fbd4c98b05fdc9cf8af702dbfec6edd901d0e5c48ecf6daf8ba69131db9cb49f1de9f7b8f909f8d2bdd309bbe5b7ed08ff87dfad0393f792cf02ffd7f58f01ad8ebeeb6e94ede739da94f95e000501d101deb4a103000d01d10186a5cf5ec5c928bebb09000701d10185b302001101d101bb01001a01d101f1010100000106062a260305121707020c0b0213000801e10112df02000dc529f909861e8a8be3fcad12868788e49b089a839ba1f5068282adcc8902de81898ba701d280d2a0b16e80ab8aef328093cae11e808be0870a8083f5ad09c2e9d5930985deedd30396a39cb10381f4f9f101ae8f8c956ee6d9993a85848763000501e001ea8cdf03000e01e00189b15ec5c928dcc508000701e0018dcd02001101e001c501001a01e001de01020000040c0318150e0821012a051a0c00000014100c03031503270102360f03010e24000b01e801cd2a8109861e9beede80f51290dc859a93089eefd3e8fd0685c9acb3b102dfcff1a2ff01d2fcddc8996ec1aaf587329dd9a9c91e91e8e5df0a85f8a1f509c8b9eccb098b8af98b039893a4990383d8fdd901aef5fd9d6fa895c13aa7a9df5e000501e801f3b9f703000d01e80187d9995ec5c928f4cd09000701e801949502001101e801cd01001a01e801cf010100001a070d0e1818150101180f0a0311040110000000060e18050f2115020118061e030105020101122c000a05f4010dd32a8709861ea998f9c4ab1298dbe2c2cd08a2c0fe9ea306889ecbc0ef02e0eaffb4e101d3d9e686876ef28ae4d932b3edd0d71e9f8eca810a8aafc3ab09ccd5fe95098f8c81d50399c7aa8703858480c701afc392836fd9a2df3ac1868119ed82fb0ffabbe967000e01bb0195875ec5c92986d308000701bb01998b02001101bb01d301001a01bb01c30101000012b902000dd92a8d09861eb6c39587e112a0dbbfeb8708a692a8d3c9068af3eacead02e2868dc6c301d4b6eec3f56fa2ead4ab32ca81f7e51eacb4aea30a8ee6e4e109d0f28fdf09938d8a9f039afbaff50386af83b501b090a6e9708aaffd64000901bf0181bddb03000d01bf0188d0f55ec5c92998d909000701bf019e8102001101bf01d901001a01bf01b8010200000107008112af02000ddf2a9309861ec3edb0cb9712a8db9d93c108a9e3d388ef068dc989dbeb02e3a19bd8a501d593f781e36fd3cac3fd32e0969ef31eb9da92c50a939e869709d58ea1a909978e92e9039cafb5e30387da86a301b0ddbbcf70bbbd9b68000901bb0188bfcd03000d01bb01898ce35ec5c929aadf09000701bb01a2f702001101bb01df01001a01bb01ae01020000128f02000df12aa509861eebec8395b912c0dab58cef08b4d7d2a8e10695c8e784a502e6f2c68dcb01d7ab90bbad70e5ea92f333a2d3949d1ee1cbbfab0aa0c3eab909e1e2d68709a391acc703a0cbc7ad038bdb8eed01b2c4fa8171cee4f538efecf519ed82fb109dc5a3088ffda303d8dbed029bd0db018ac0ad5ec5c929e0f11e80fd1280cb0bb1d906809902dd9701d1c16ddf31f11df7220df109fd09bd0983038101e701a5694d372321150f0b0705030113128e010201be002d0101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block20 (.nil))
      24 2176 0x11b02130529020506121817010d000a01d6019f02000cbd28f109861bdbf9c9aee510d0e2c5cfa30bf0c6b1dd9907c7cfd9e9ed05c5cbc1efe102c2c59df8cf01c1c391fbc965afadfdd72e89f1fef91bd2ddffaf099bc9ffe508e396c6db08aaf1ab9b02f6b297c902e3d0b98901e0d1a7df60000901d601aa9cbb03000901d601eeaeed03000501d601bcc970cab725c3bd1e80fd16c28b0e000701d6019bdd02000b01d601bd01001a01d6019e010200000a020e3e210123070602041002011300080b9501159302000cc128f509861be4eb86b18910d68d83ea9f0bf4adf0b9cd07ca85f68db105c7af81a3b502c3acd284bb01c28197cfbd65cfedf2e32e98d4eead1bdbccc29b099ec4968908e5fed2b708adc7b0f702f7aa9bbd02e4c2bafd01e199aa8b61000901e501b4cb9703000901e501eff6b1029bd0db7ce4bd70eec325cfc11e80fd16c9a716000701e5019ce102000b01e501c101001a01e50192010200001f1a15172201050205060a000000110104032807191107051311040314051024000b09af01c728fb09861bf295a1f4bf10de8ce192d90bfa898ec49b07cdd7a0c2d705ca84a0b0f302c4c7e0969d01c2dea08dab6680cde2b52eaee995bb1be8f2a6bd09a2fbb7bf08ea9ae48108b1c8b9c102f8dea1ab02e5edbdeb01e285adcd5c000901c001c491a103000901c001f2a1d703000501c001a0ab71a4d525e1c71e80fd16d4910e000801c001a701000b01c001c701001901c001158102000509a601fd02000cc928fd09861bf6ce80b5d110e0e280a0970bfbfcedf2b507cef2aed4b905caf6808add02c4fbba9c9301c2fda2f7a56690eddcfb2eb69acd951beda9c7f309a4b8c2d108ebcee9ef08b2f3bcaf02f99aa3a502e6a6bee501e2a9aee360000901bd01c9a8cf03000901bd01f385b903000501bd01b4a571b6db25e7c91e80fd16d7df0e000701bd019ee902000b01bd01c901001a01bd01fc010006039401cd298109861bffbfbdb7f510e68cbebb930bffe4accee907d1a8caf7fd05ccd9bfbeb102c5e2eea7ff01c3bba8cb9966b1add2872ec4fdbcc91bf6988adf09a7b2d8f508eeb6f5cb08b5c9c28b02fa92a79902e798c0d901e2f1b18f79efd78d38efecf520d3d7ab68000801da0104f4ccfd029bd0db7ddc9971dae725f3cd1e80fd16defb17000701d7019fed02000901d701230ccd03001a01d701f1010100000d1e18084034060e3002130201010e0000001700070985010014e102000cd3298709861c8ce9d8fbab10ee8c9be3cd0c85bfcad9b707d4f9f5ada305cfaedecbef02c6fdfcb9e101c498b1898766e28dc1d92edb91e3d71c83bdef8109abe9faab08f2d3879508b9cacad502fbc6ad8702e8c3c3c701d8a8c29167c1dddf66000501ba01f3c0a703001101ba01988755c1b72685d316e9e50b000801ba01b301000b01ba01d301001a01ba01e00100050ab3010cd5298909861c91a2b7bcbd10f0e1baf18b0c87b3aa87d107d69583bf8505d0a0bea5d902c7b1d6bfd701c4b7b3f38166f2adbc9f2ee2c39bb11c87f590b709ada785bd08f4878d8308baf5cdc302fc82af8102e8fcc4c101d8cadca767d28ce938efecf51ef8b1e169001101ba01ac8155c1b7268bd516edb30b000701ba01a1f502000b01ba01d501001a01ba01db01010000000cdb298f09861c9eccd2fff310f8e19899c50c8d8ec8929f07d9e6adf4ab05d2f5ddb39702c8cce4d1b901c594bcb0ef67a38dabf12ef8d7c2bf1c959af4d909b1dea6f308f8a39ecd08bef6d68d02fdb6b4ef02eaa7c7af01d9b1aae968839a8767000501de0187868f03001001de017ee7ef55c1b7269ddb16f89d0c000701de01a3bb02000901de01220cdb03001a01de01cb0101000010151e0402100610011b180303130e0000000505050c0718185a141f1b0c020b0e26000a079c010ce5299909861cb4e8abc5cd11868bb3dcfb07dfedf4cd9505d7aebbf4a902cacfa6ef8701c6afcac2d167f4ad90cf2f9dced9811cabaf9be709b98fdecd08ffa7bbf308c5cde4b302ffe2bed102ecc4cc9101dadcadd768d585b95b000501b7019fbdb103001001b7017fcbd155c1b726bbe5178aa30c000701b801a68502000b01b801e501001a01b801b101010000148102000cf929ad09861ce19fdcd18111a0dfeae3e707ebfd81fee905e09ff8f6cd02ced4abaaa301c8e5e6e6956996ecda8b2fe7bd86851cd7d7ea8309c7f2ce81098daff6bf08d2fc80ff0384bad29502f0fed5d501ddb2b3b369f8dc9d64000501b801d0abf503001201b801939555c1b726f7f917aeaf0b000701b801ab9902000b01b801f901001901b80114800102000013f302000cff29b309861ceec9f894b711a8dfc88ca107efceacb48f05e2f598848b02cfefb9bc8501c9c2efa48369c7ccc9dd2ffdd1ad931ce4fdcea509cca9efb70991cc888908d6fd89c90385eed88302f2a9d8c301de9981f56aa9e9bb65000501b901df80a303001201b901cf8355c1b72789ff17b9990b000701b901acdf02000a01b9010cff02001a01b901f20102000001070081000d8329b709861cf7bbb596db11ae8a86a79d07f284c8d7d305e4d8d7b7df02d0d6edc7f101ca80f4f7f769e88cbee9308cb49cc71cedec919109cfa485db0994b493e508d9d38fa50386e6dbf702f39bdab701deddb6a16acac7cf65000501b801e8e39703001101b80181f6f755c1b727968317c0b50c000701b801ade302000b01b8018301001a01b801e90101000013e502000d8529b909861cfbf493d7ed11b0dfa5b4db07f39fd6e9b505e5cab791c902d18ac7cde701ca9ff7e1f169f8acb9af3093e5d4a11cf2a3b2c709d0e190ed0995e899d308dafe92930387a2ddf102f3d4dbb101deffd0b76adaf6d938efecf51fedd4d10fc1b4fd088ffda303d8dbed029bd0db01828af155c1b7279c8517c4830c9bd106809903aea501d1c16ddf31f11df7210d8509fd09bd0983038101e701a5694d372321150f0b070503011313e4010201bb002d0101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block21 (.nil))
      24 2004 0x1a020218380d0102240e12050c000b08a0010be7289b09861a9cf1e9bddf0fde918c8bb90b9ed5ad9abb0793c1f9edf7059fb0aed99303dfc78f88e902b195fdf9fd029fddefb8bf01b78d98afcb0182e4eceb915ff4cfe8953d84b2e5992bcca4a3db1a9495e29d08dc87a0df08a6d8cae107f1b7b0a102e29dc3cb02d0bd908b01d4c4f5ad79efd78d46eca78f2099fac113a996a70a8fbcb90595e6ff02cfcda175e2cb6ac2b523c0e71e80fd15a6f1019f000701e4019d9502000601e401831df7270be706001a01e401c101010000140313060e09051f08350312010101011016000706b201179302000bf328a709861ab7c6a0c4cb0fee90c6dcad0baa8be9afd7079ae4ced8c305a4daecf48f03e3aecde59d02b3cc9a9dc102a282aed6ab01b8c7a9aba760d68fc7b92bf8ccf1f71aaee1aae108e4f5e3cb08af90edf507f9b9c1b502e585cfa702d39395e701d69cfcb16d000901c901bad8d503000901c901d1c3c3029bd0db76daa76baed923e4f31e80fd15bcc516000701c901a0b902000601c901bf1df7250bf306001901c9011792020005038f010bfb28af09861ac9a99ac9930ff8e5c392a50bb1dae6e8bf079fd1879fcb05a8a1ebdbb703e5f3ccf89502b59b82b59902a3c5ae94f301b9c3b4d38f61978fb1d12c9692d0df1ac0beb0b908eaea909308b4e185ad07fee5cced02e6f5d78f02d4f799cf01d7ad818969000901c601d0c28d03000901c601d4d2cb029bd0db77aa8f6bf6f123fcfb1e80fd15cafd16000701c601a2d102000501c6013be71df7250bfb07001a01c601f50101000016cb02000c8728bb09861ae3fdd1cfff1088e4fde3990bbd91a2fddb07a6f3dc8a9705adcca9f6b303e9db8bd4c902b7d19ed8dd01bafdc5ceeb61f8cf90f52cc2bb9efb1adb89f8fd08f3d8d2ff08bd99a8c10886e7de8102e9dde2eb02d7cd9fab01d985888d6c00090b8001f1a0a103000901c301d9a99703000501c301a1eb6ce39524a1871e80fd15e0d10e000701c301a5f502000601c301a31df7240c8706001a01c301ca0100060886018d28c109861af1a7ed93b51090e4db8bd30bc2ecc188a907aac586bfbd05b0a1c983f103ebceeb82e302b8ecaceabf01bbdace8cd962a9af80c72cd8cfc6891ae8afdd9f08f88ff4b508c1b5ba8b088ae8e6cb02eb91e8d902d8f8a29901d9f18bcf62000901d90181cfab03000901d901dbd4bd029bd0db78ddd96d99a724b38d1e80fd15ebbb16000701d901a7c702000601d901c11df7240c8d06001a01d901b5010100000c0105302004072e0714030211000c01d9019128c509861afa99aa95d910968f99a6cf0bc6d3ffe4dd07acfba2e38105b28588b7c503ecf1aacc9f02b9d3e0f6ab01bc98d3e0cd62c9eef5d32ce7b2b5bd1af19ea08b08fb8a8ad908c49dc5e7088dbeeca702ec89eccd02d9eaa48d01dab98dfb62000901d3018cc48703000901d301dd9c8103000501d30185cd6dbdb324bf911e80fd15f2d70e000701d301a8d302000601d301d51df7240c9106001a01d301a701010000051e060c21130c08180a040b0c12000a07d5010c9728cb09861b87c3c5d98f109e8ef6cf890bccaf9defab07b0cccd98a705b4daa7c58302baeeef888d01bcf5dc9ebb62facee5a52cfdc6dccb1afec484ad08ffc1ac8f08c8b9d7b10891bff4f102edbdf2bb02db95a6fb01dba591bd5d000801bd01219cf39104000901bd01dfc7a7029bd0db79c1bb6df3c524d1971e80fd15fdc116000701bd01aaa502000501bd013cf31df7230c9707001901bd01169302000604d4019f28d309861b99a6bfddd710a8e3f385810bd3fe9ba89307b5b985dfaf05b8a1a6acab02bcbdd79fe501bdf1e7c6a363bbcecfbd2d9b8cbbb31b90a18a850985b5d8d708ce89eee90896ec80a902efadfaa302dcf9aae301dcb596955c000901da01dcbe8903000901da01e2d6af03000501da0191a36ebbdd24e99f1e80fd168bf90e000701da01acbd02000601da019b1df7230c9f06001a01da01f9010100001b030606242d06030f091a0a0306010101011218000704bf0115ed02000ca328d709861ba297fcdffb10ae8eb19ffd0bd7e5da84c707b7efa282f305ba84e5dfff02bda58babd101beafed9a9763dc8ec4c92da9efaae71b998fccf10988afeefb08d0f1fac50899c2868502f0a5fe9702ddebacd701dcfd98c161000901bd01e6ece503000901bd01e49df3029bd0db7ab9976edfe924f5a31e80fd16939516000701bd01adc902000501bd013daf1df7230ca307001a01bd01ec01020000000cab28df09861bb3faf6e4c310b8e3add5f50bdfb4d7bdaf07bcdbdac9fb05bdcbe4c7a702bef3f3c3a901bfabf8c1ff649d8eaee12dc7b589cf1baaecd2c9098ea49bc308d6c291fd089eee91bd02f29685ff02dfcfb0bf01de8d9d9963000801bd011ffbca9d04000901bd01e7acfb03000501bd0188ff6fa881258dab1e80fd16a1cd0e000701bd01978b02000b01bd01ab01001a01bd01d301000501bd010caf28e309861bbcecb3e6e710be8debf0f10be39c9699e307bf91f6edbf05bfafa3fafb02bfdba7cf9501bfe9fe95f364bdcea3ed2dd697f9831bb3db95b509919eb1e708d9aa9dd908a1c4979902f38e89f302e0c1b2b301ded59fc579efd78d38efecf52085f8f90fc1b4fd088ffda304e8f4bf029bd0db7bb0f36fcc8d2599af1e80fd16a8e90c9bd106809903988f01d1c16ddf31f11df7230caf09fd09bd0983038101e701a5694d372321150f0b070503011315c7010101ba002f0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block22 (.nil))
      22 2943 0x1000601ce011997cbd69bc30f8e93e6f6f50ae5c580b0af06ef94d1d8fb18000601b60103ccc1d5bae506000601b0010294a7b3a3a306000601aa017dcc8bd5ed05006501a501250bab03001a039501cf010cf9024bc6e382d2c90bab27df09860584dbf7d2a702a586f0c8a901afeac3c4ff5c8d918be129eed99ccf198f9bf7c908afded2c307fcbf9afd02d49588ff02c38ef3bf01cc8cd2994b000501f001849bb31ef6a3dd12c6fbeb099dd7b504b5bbfb02c2a3bd718bff6bb6bf228cab1e80fd14bacd26000701f0018ce102000601f001d71df71e0bab06001a039501e7010300003e0901151a2c1805120802100412000c179b010601dd01199c84b4dcd50f90e98684b30ae7b8dfdec906f0afdfeadd18000601c50103cd92f59fc306000601bf010294d89392f506000601b9017de29ffcfb05000501b4013ad8c28fd305001401af0107cad7ddab05000502fd014c01a501280bad03001a03b201c5010ce5024bd48d9e95ff0bad27e109860585cdd7ac9102a5bacace9f01b089c6aef95c9db186a729f68ad4a91993d398ff08b19bddd507fdf3a0eb02d4d18af902c3c7f4b901ccb0d3af4b000503c501909be51efbde8b12ca9eed099fa7f304b69fdd02c2dcab719ff96bc9b92292ad1e80fd14be9b260007028d018da7020006028d01e11df71e0bad06001a03c501e2010300000006000602a50119a9aed0a08b0f98e8e3aced0aed93fde99706f4818aa083180006028d0103cf86d4cddd0600060287010295eab2e1eb0600060281017ea4dcf2a505000501fc013af7c4f9cd05001401f70107ced8e5f505000506fd010a01ed010506fd010501e80101c2f894b105000606fd0192cbabe3018b9efca379efd78d5da4a7bf58cdf1ff4dc788f144b49cfb40fdb1bb38efecf530eeb9a12eb4fee12d003501b8013401001b01b80119a70109040401010a131b0202020f041502020202030114054bfc8bf0e0a10bb327e709860588a2f6b9cf02a6d5d8e08101b0e6ceece75cce90f5f92a8c9efbb719a0f8fda108b5d2ff8b08828fb2b502d68590e702c4f2f7a701cd9cd6f15f000501f601b49cfb1f8c8d9512d487f309a499ad04b8cb8302c486f571dbe76c82a722a4b31e80fd14c98526000701f6018ef902000501f60138ff1df71e0bb307001a039b01d3010300000e082f02130b24020419040907050e0000001406071005113711190609100c24000a038f010601d30119c48387a6f70fa8e89dfde10af8cab9feb306fba3df8acf18000601bb0103d2ee93aa9106000601b50102988ef1ffd706000601af017fa9d6dcf905000501aa013bb5cacdc105006001a501260bbf03001a03f301ed010cbd024ccc8995f4e50bbf27f30986058dcdb4d4cb02a98bf583c501b2a0dfe8c35dafd0d59d2ab8c7c9d319bbc4c5e508bec1c1f7088ac7d5c902d8ed9cc302c7c8fd8301cef4ddf579efd78d44fc9fa71faceba912e7d9ff09adfca104bda1cf02c6dc8972d3c36cf48322c8bf1e80fd14ded976000702ce01929d02000602ce01bb1df71e0bbf06001a048401b6010300000501021a041416323b0b021818020d0504011218000a078a010602ce0119da9edfecd10fb692b9c1970b828d96e5b50781aba5e3b90592869395dd03d684b2a1e724000602aa01029a82d1adf106000602a401018098bca0bf060005029e013be9a4d3b705001402990107ddb285af0500050a80010a028f01050da20105028a0101c5f0b4a30500050da2010194e6a2d9018dabdc9979efd78d5ed8adad59f8f4ed4dc788f145b8a1a141fae6e138efecf531cce0f32f8ec9b328cff2af1fc88f8f1dfdd1cf1de1a0c51ca2ac8519ed82fb18aff7e912f8898911fecac90fc1b4fd0dc3bdab5a002d01b6013d0bc903001a038d01bf0145040403100c04100304020202020114090303020301040418054d8edc9fc5f30bc927fd098602ab8eb7a19301b3bbedfaa55e80f0b9fb2addbee09519d1d8ecf308c5f2f9d10891cbf2ef02db99a6a502c9e681e501d0a8e3e35c000501d701b8a1a11fc88f8f12f8898909f5e0970f000501d701c8f8af73b7a56dd2e522e6c91e80fd14f0df12000701d70194fb02000601d701ed1df71d0bc906001a02f6019f010005069501b7020003000601d90119ded7beade30fb8e7d8ced50b8480f693cf0782c6b3f59b0592f7f2efc703d6d5d286c524000601b501029ab3b19dc306000601af010180aed0c7cd06000501a9013bf3d0a1b505001401a40107dedd889d05004c019f01270bcb03001a039f01b6010c9f024d9c86bb89a90bcb27ff098602abc291a78901b3daf0e49f5e9190b4c12ae4f097ef19d6908ea908c7b084e30892fff8dd02dbd5a89f02ca9f82df01d0cce4f9450005028001c4a1d31fcdc9bd12fbac8b09f7bbd50f0005028001c9b19d73cb9f6de5df22eccb1e80fd14f4ad12000702800195c102000502800139f71df71d0bcb07001a039f019b0104000012022e060423010818180d070412000506ac01090c031b0519240103020513181701011011000a0698010601d90119e7c8fbb0870fbe9296e9d10b87e8b4f0830784fcd098df0594dbb2a39b03d7f891d08124000601b501029b94f0fce706000601af010180daf995e906000501a9013c88a7bdb105001401a40107e1b38df905004c019f01270bcf03001a02fb01a5010c97024db6daf290950bcf2883098602aca9c5b2f501b498f6b8935eb1d0a9cd2af3d387a319defed19508caaa9b870895e884b902dccdac9302cb9184d301d194e7a545000501dc01dca2b71fd8be991381f28f09faf2d10f000601dc01a2f973f3936e8bd322f8cf1e80fd14fbc911000701dc0196cd02000601dc018b1df71d0bcf06001a02fb019201030000189d020009000601de0119ec81d9f1990fc0e7b5f78f0b89dc949e9d078697deaac10595cd91fd8503d8c9b1b4df24000601ba01029bc5d0ecb906000601b4010180f18dbcf706000501ae013c92d38baf05001401a90107e2de90e705000503a2014c019f01280bd103001a03b1019c010c91024dc4858dd3cb0bd12885098602acdd9fb8eb01b4b7f9a28d5ec1f0a4932afb84befd19e3b5f2cb08cbe7a69908979c8aa702dd89ae8d02cbca85cd01d1b8e8bb79efd78d45e8a2e91fddf8c71385959109fcce8f590005029201cadbe774878d6e9ecd22fed11e80fd14ff971200070292019793020006029201951df71d0bd106001a03ab018e0104000018021208020a39050414250801030e000000060709032e02060f0615301305010e26000a0699010601ed0119f4f396f3bd0fc691f4928b0b8dc3d2fad10788cdface850597b0d1b0d903d9ebf0fe9b02adc4d3c4d7029ca790cbdd30000601bd0101819db68b9306000501b7013ca7aaa7ab05001401b20107e5b496c3050005039c010a01a80105039c010501a30101c7bdd1a701aacfc6df0a003d0199012b01001b019901188b010c87024dded9c4dab70bd52889098601b4f5fef6815ee2b0999f2b89e7aeb119eca4b5b708cee1bcbd089a84968302de81b28102ccbc87c101d280eae740000501f90180a3cd1fe8eda3138bdb950a80858b0f000501f901cbcdc374af816ec4c1238ad51e80fd1586b312000701f901989f02000601f901a91df71c0bd506001901f9010c850103000001180c091b0e0535040f020102010e15000903800117f3020004000601e3011a829db2b6f30fce91d1bac50b939ef1859f078c9fa583ab059a85f0be9703dbdfd0acb502aedfe1d6b9029db9b09ad301b5d387b3ef0181dff380bd3c000501a7013cc6ad91a505001901a20106d58de1db05000a019d01029cafa0c90500420198012901001b01980117f2010bfb024e86d897a4d90bdb288f09865f939088f12b9ffbd5bf19f9ca99d908d398ddf3089ea0a7cd07e9b59f8d02dfb5b7ef02cde78aaf01d2eceea979efd78d46a4a4e31ff99cad1395c49b0a8597c50595e6ff02ccf88d74eaef6efdaf239cdb1e80fd15919d0c9bd10680990399f101d1c16ddf3ac71df71c0bdb09fd09bd0983038101e701a5694d372321150f0b07050301130bf90104019c00230101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block23 (.nil))
      20 2441 0x8021a0f170a111b04160513020d000714010e0701020f0503191235190216010e0f000c1ad0010602b90118a488bcfdef0ec8ebbe98a90ab483d0ff8b12000c02a70103bc819affd906000602a101028ab3f6cccf060006029b01798bfbdd8105000502960138c1a8d68905001402910107a6ce909105000503f7010a0287010503f7010502820101baf6839d05000603f7018cc7dbe70185c2820800050f900159b9a39354fbbbd34dc788f141cc919f3ea7abdf38efecf52eed9ecd2cc0d68d28cff2af1de8b6b11ca993f11c8eabfb1ada80bb19ed82fb18aff7e93c003101ba013a0af703001a03c701fb01040303040d0b050f11100f0604040301100548ec99b6f9cd0af727ab098606cfd3e28b8704edcebfb2e3029ac6cbaead01a9c3fa829b58e6d299c528aed3f4ab189bff92cd0889aab0ef07d7f682d102c7fcd69b02b7c4dadb01c4e4b3dd79efd78d41cc919f1de8b6b111f1edb708f3aae904a19a8702b6dd916d859b67c9db20eff71e80fd13dce1018b0006028d0102fec5030005028d0136d31df71f0af707001a03b801fd01030000090112440703184e401a03010a0b0e14000a03bc010601fa0118baa495c3c90ed695d9dbdf0abdc6ade68d12000c01e80103bf97b9f7af06000601e201028ca7d5fae906000601dc0179fae1a0c705000501d70138f582dbff05001401d20107ada59eb705000509ca010a01c8010509ca010501c30101bca1868b05000609ca018dc8a9910186bc96d179efd78d5a8b8ec511003901ab012e01001b01ab011bbb010ddf0249aeecc0cadb0b8127b5098606d5dba8e3f104f2879df3f5029cc98dcbfb01aadf8893fd59b7f1fea328d3cb8aed18b293b9db0890dbe8c907defa9ff702caa8dffd02b9e1dfbd01c698b9cb52000501ea018893991e83da9712829cc108fbbd9f04a58cf102b8f9b76de8fd68a8bd218e811e80fd13eee726000701ea0181a302000601ea01851df71f0b8106001a039501dd01000509ea01040103020b2401181302032f03100402011212000a10a1010601d30118d9b1ab8bc70ee8eab3ba910acaf0c9a9c312000c01c10103c3d098b8c106000601bb01028efcf588a706000601b5017b95efb2a905000501b00139bdb3fdf105006001ab01260b8f03001a039501e7010db9024a8c9481a2d50b8f27c3098606de998be09f04f8a3bbe8db029fb383f5b501acb89bf9d35aa9d1d88d2987a590e318d196a3d5089b87b6c707e8e6c8f902cdccedd302bcf0e69301c894c1e551000501ea01dc95f71ea9f2d9129991cf0986f0d104aac79f02bc87b96ef4d369ad9321b88f1e80fd14888926000701ea01858d02000601ea01cb1df71f0b8f06001a039501b3010300002709182a0105112401130a1000090d94011ad1020004000601d80118e2a2e88deb0eee94f1d58d0aced88885f712000c01c60103c4f2d881fd06000601c001028fdeb4e7cb06000601ba017bc29880c505000501b50139d28b99ed05001401b00107b9a8b89505004c01ab01270b9303001a03c001d0010dad024aa6e8b8a9c10b9327c7098606e0cfa883e304fa86fb9caf02a09ab881a101acf6a1cdc75aca91cd99299688809718da84e6c1089e81cceb07ebced4d502cec4f1c702bde2e88701c8dcc49179efd78d42f496db1eb4e7b5129fd7d3098a91cd04ac8ee302bcf9956f9cc769d38721c4931e80fd148fa57c000802950199010006029501df1df71f0b9306001a03c001a80104000000060006029a0118e6dbc6cefd0ef0ea90e2cb0ad0cbe7b49112000c02880103c5c3f7e6db06000602820102908f94d79d06000601fc017bd8aca7d305000501f70139dcb6e7eb05001401f20107bad3bb8306d58de1db0a000a01e801029cafa0c905000501e30101bef78be701aacfc6df018fc9c3e50188b0bfa579efd78d5baee5a956e4d6e94dc788f14380978d3fd2aecd38efecf52fedebf72dbaeab728cff2af1ebaa1e31cf6f2a344003101ab01360b9503001a02fc01c5010da3024ab492d3ecf70b9527c9098606e1eab695c504faf8daf69902a0ce92879701ad95a4b7c15adab1c7df299db9b7f118debc87f7089fbed7fd07ed82dac302cf80f3c102be9be98101c980c5a751000501d10180978d1ebaa1e312a2fad5098be28b04acf2c502bdb2836fb0c169e68121ca951e80fd1492f326000701d10186df02000601d101e91df71f0b9506001a02fc01a2010300001aaf020009000601d30118efcd83d1a10ef694cefdc70ad4b3a690c512000c01c10103c6e6b7b09706000601bb010290f0d4b6c106000601b5017c84d4f5ef05000501b00139f18e83e705006001ab01260b9903001a039101ae010005039101cee78af3e30b9927cd098606e4a0d2b98904fcdc9aa9ed02a1b5c6938301add3aa8bb55afaf1bceb29ac9ca7a518e7aacae308a2b8eea107efeae69f02cff8f7b502bf8deaf501c9c8c7d34b000501e6019897f11ec596bf12a9c0d9098f838704aeba8902bea3df6fd8b56a8bf521d6991e80fd149a8f26000701e60187eb02000501e60137fd1df71f0b9907001a03910197010400006b0706161109130518102003150113000603a3010107008100001a8f02000a000601ce0118fcf79f94d70efe94aca6810ada8ec49b9312000c01bc0103c8da96deb106000601b601029282f485b706000601b0017cc791eb9905006501ab012501001b01ab011a8e010d9d024af6e5ddbe850b9f27d3098606e7f1fceeaf04ffb1b9b7ab02a2d0d4a4e501aeb0b2c9a35babd1acbd29c2b0ceb318f4d0af8508a6f08fd707f486f7e902d1acfda302c0b8ede301cab4cb95520005029401bc99871ed5c5c912b3a9df0993f4c104b0e5af02bfcea97094a36ac4e321e89f1e80fd14a4f926000702940189bd0200060294019b1df71f0b9f0600190294010d87010400000f020c1003180e0a0c3c0d0902010e0000000a131408070a05031304191805140e2700071c01340e010201021817191818050c07020c060301011415000a02fa010601d301198eda99999f0f88e9a8dbf90ae1ddc1d3fb06ecdeb5b5b718000601bb0103cb9f95f1a906000601b5010293c5f3c3ff06000601af017d9fe387d105000501aa013ab9bfa5d905006001a5012601001b01a50119e3010cf9024bac8ecbcbdd0ba727db09860582f8b89ed302a49fbcbcbd01afacbdf18b5becd196d529dff6ad9b1986adb4dd08ace4bc9f07f9d78fa102d39d858b02c29cf1cb01cbc4cfed79efd78d43ec9acf1eebaf8112c0b5e7099ab6b904b3f4b702c1b1e170e48b6b90cb2280a71e80fd14b3b10c9bd1068099038bd501d1c16ddf38c31df71e0ba709fd09bd0983038101e701a5694d372321150f0b07050301130cf1010301a9001f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block24 (.nil))
      18 2051 0xe0101030102020c0c1331022d0110020a110007078301140203011749010c26010c0604030e0f000b03b401218d020004000601d30116f2aaf8d09f06000601cd0109e7edeac6fb06000c01c70103a2cfa3c2a906000701c101fb95fbdaff05000601bb017295cfc0d105000501b60135a3d8a6d905006001b1012601001b01b101218c0110d10244d780e9f0dd0aa726db09860dde99e1fcf9069f97acc4b704ca88cba9d3028ab2b9c1bd019feb88f48b53dcd3f3d526879ac09b16eadcd9dd07ce9ef39f079fd498a102b59c888b02a5dcb4cb01b9c484ed580005028a01ec81cf1c8e988110eef4e708b297b9048283b702a4fae166e78b61d3cb1effa71e80fd12ccb108b9ff06809902e8d52f0006028a01c31cb7200aa706001a03bb01c6010400000f01011a1601012c011704131101010202020203141a000512010c0e1c1418170122020b08120c0d000c13c4010601dd0116f6e3d791b106000601d70109e9e1c9f59506000c01d10103a3a0c3a78706000701cb01fbc6dbcad105000601c50172abe3e7df05000501c00135ae83f4d705001401bb0106f2c0a0cf05000503bc014c01b101280aa903001a03bc01f70110bf0244e4ab85b4930aa926dd09860de0ef818ab706a0b2bad69904cafaab83bd028ae693c7b301a08a8bde8553ecf3ee9b268ecbf7f516ef93fb9307cfdbfeb107a1889e8f02b5d88a8502a695b5c501b9e8868379efd78d3df882811c93d2af10f297e908b3e7f70482e79902a5b3cf66fb8561e6c51f85a91e80fd12cfff08bb01840005059701e99b01d1c1689f33cd1cb7200aa90e001a03bc01bb01030000060b0432012905112f050203011200070d9801130202021305141206041601340b04040201121300090d800120bd020004000601dd0117848df2d4e706000601d70109efbce7ffe306000c01d10103a594a2d5a106000701cb01fcd8fb99c705000601c50172eea0dd8905000501c00135cd86ded105001401bb0106f6c1a999050005038c014c01b1012801001b01b10120bc0110a102458ca9d7feb50aaf26e309860de8eedeb2f106a483e58bbf04cdcfca90fb028c81a1d99501a0e7949bf3549dd3dded26a4e09f8316fcb9dfb507d4939fe707a5a4afd902b78c8ff302a7c0b8b301bad489c579efd78d3e9c83971ca481b910fc80ef08b8d9b1048592bf02a6de9967b6f3629fb31f97af1e80fd12dae90c9bd1069ea302eaed01d9db6ddf33eb1cb7200aaf0198001901db01109e010400001e8f02000a000601dd0117cfd2b9a89906000601d7010a8fecbd919d06000c01d10103aff9bf85df06000601cb01028395d983b906000601c50175e6f9f5f705000501c00136fcec8caf05001401bb01078d9cd9e70500050389014c01b1012801001b01b1011e8e010f8b0246eef7abf8cb0ad1278509860e9697ef988f06b8d0d5b9c104dcdda588850292f09cbdeb01a4f6c4a58d56b1f3819327a2a8d1fd17c7e597cb07eda1dd9907bd9993a702bf88b18d02af89c8cd01bfb89dbb79efd78d3fe889e91d80e1c711b3d49108d4b1cf0492b2c102aea4e76a8a8d64e1cd1ffdd11e80fd1398970183000701d801f49302000601d801951df7200ad106001901d8010f8702000509ea010601dd0117dcfcd4ebcf06000601d7010a95c7db9beb06000c01d10103b1ed9eb3f906000601cb010284a7f8d2af06000601c50176a9b6eba105000501c001379beef6a905001401bb0107919de2b106d58de1db0a004c01b101280ad703001a03c701df010ef3024796f5fec2ed0ad7278b09860e9e97ccc0c906bca1ffeee704dfb2c495c302948baacfcd01a5d3cce2fb56e2d2f0e527b8bcf98b17d58afbed07f1d8fecf07c1b5a4f102c0bcb6fb02b0b4cbbb01c0a4a0fd5700050296018c8aff1d9190d111bdbd9708d9a3890494dde702afcfb16ac5fb659abb208fd71e80fd13a381260007029601f5e5020006029601b31df7200ad706001a03c701ef0103000003071e3018051019040b070211000603c701330b04031a31160a0f1306190c0d00072301060802170106032601151b180c0301040302121300050901010700810400070394010601d30117eaa6f0af8506000601cd010a9ba2f9a6b906000c01c70103b3e0fde29306000601c1010285ba98a1a506000601bb0176ebf3e0cb05000501b60137baf1e0a305006001b1012601001b01b1011db1010ee10247bef4d18d8f0add279109860ea697a9e98306bff3aaa48d04e287e3a3810295a6b8e1af01a6b0d5a0e95793b2e0b727ced1a09917e2b0e08f07f690a08507c5d1b6bb02c1f0bce902b1dfcea901c190a4bf58000501e901b08c951da1bfdb11c7a69d08de94c30497898d02b0f9fb6b81e965d3a920a1dd1e80fd13adeb26000701e901f7b702000601e901d11df7200add06001a039a01d8010300001a18050c1f1602360805020102010e1400090389011cf7020004000601d30117fc89eab3cd06000601cd010aa2f1f6dfa106000c01c70103b6a5fcf58b06000601c1010286fd97dfed06000601bb0177c4c4fd8305000501b60137e4a0989b05006001b1012601001b01b1011cf6010ec50247f49dbf9ae70ae5279909860eb0eca69efb06c4dfe2eb9504e5cee28aa90296f5a0f98701a7ace0c8d157d4b2cacf27ec96ff8117f48de5e707fc84cccd07cba1cdf302c3e0c4d102b3c3d29101c2a0a99779efd78d40e08ddd1db7a99311d4b2a508e4d6bb049a989502b2ddb36bd1d1669f9120b9e51e80fd13bca30c9bd106809902f9cf01d1c16ddf35f91df7200ae509fd09bd0983038101e701a5694d372321150f0b07050301130ebb010401b5001b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,2,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 322 0x11830201000011810800050601fb0100050601f90100056001eb02083e0614192c0604050904040c0510e91200056a01db0214200709181502010710260801010101100502000010d5020504181301041817191e06072600056f01d302040d160816181b0414180d03040f000801ad0110cd0200050601b70100053801b5021203020513014901010118180f040204100510b31600051701a302041b11130512021b01390f010c0510a11200051f019f02010000108702210211330515170411060e0605010e0510850203000010812000051f01f902130209141c10150614051804080d0e050ff71400054a01f3020100000fef02191817010e0a040d0717191302040e050fed0208050710172118070908180d0703010110050400000fed0234110601041415030c1f040115040e050feb020300000fe702014d00430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,2,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block26 (.nil))
      36 270 0x12f9021b0122040a07261b1701020a0b020e0512f71500053501f50218032c1d14011b0b030a020a010108010101121500053301e102041814181008100601012c04030c0901100512df1600055301d30211080f0a181004160201032b110104081200061801c702040c08144208011004010418020b0b01100502000012bd1900052301b102140812060e0a181103030130030108050404120512af1800051f0193020100001287020e060c10083018180d05030102010e0512850203000012812000050601fd0100051f01eb0211100701301502010a12140413020e0511e90203000011db1a00050601c90100050601bd0100050601a501000506019102010000118902010900450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,2,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block27 (.nil))
      36 361 0x15d90200050601cd0201000015a3021c0f09260a0b0a02012c110801030e05159f1a00051d01970212040412040417010c1d040228090d05060112051593020300001587021e1125210c0201181602110403010e051585021a0404061e0e2d03181404020b010303040112050400001581020f030a041418181103030115022703040202120514ff0203000014f56800052e01e5020b04032f0b0e260632030a0514e3020b0f1a1503301403120b090506010e0514e10205000014df2900050601cf0201000014b5020c062f11080b1e1e030b0a020c0502000014851b00053801f70228040b0d110b2c20040901010e00051901f50100051901ed02100c010b30141404180a22030e00053a01eb0100052101e90100050601b30201000013ab020f0e240c280301172d050a0513a91600051901a7021504031e260103181706100201010e0513a302030000139102083f052c012a0501030202150c05138f02032d00450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,2,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block28 (.nil))
      36 327 0x19d50201000019cb02640e0202020e0405011804290312020301180316140519c70203000019ad2700053301f302030217130602100671050e0c071310071200063301c5022d1a29052318060305070a0518c10203000018bd1600051e01ab0264140e070318042a02180810020b0a02100502000018a3020100001891020a0604041e13051418180a0c02020b0a0101120502000017f7020f08021f1118131a1902020c07020101100517f54e00051901c70203220e0306010c025e24330b05060e0517c30203000017990211051703171f0b0615290b010c0517932b00052901fb0100050601cf0100050601bb0201000016ad020b0409120304173d0c1b15010c0516a9020300001699022215030628010110081b14020c0516950203000015ff0201000015f102060f0a1305141801033c010103010601100515ed02035200450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,2,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block29 (.nil))
      35 2398 0xa9526c9098601e0d8e8ff9f9b4af2f8aab58947a8c4e3f3b717e2eca1a6bd16caaca685fd0ea1dac7978b2c000701ce01e0c8ed87d90294cfd4bdd701a5fccca58152cab4a4df27c29eadb116c2ebacf707f3d2efbd07c0f98efd02b0fff6c12f000601ce01b6fffaa779efd78d3cfffe8d1bdd8ae310d1b9d508a3c38b03fb81c502a0fb8365b3c160a9811ec9951e80fd12abf308ab9d06809902e3df38000601ce01e91cb7250a9506001a01ce01dd0101000022c702000a9726cb098601e18584a7d6f94b81d6e2c7d347b6c982aded17e7c380e4cf16cee584c78f0ea4c1e6efc934000701d501e1c0ccfac30295868bdacd01a69da0cffb52dad49fa527ca81d68b16c7a2cead07f599f7cf07c2b69a8f02b1bbf8bb2f000701d501a3fbbd03000501d5018bfebf1be2c59110d4dcd708a593c903fbe5a702a1b3f165c7bb60bbfb1ecf971e80fd12afc108acef06809902e4a52f000501d50132f31cb7250a9707001a01d5010506bc01229902000a9b26cf098602f89be29ea08301e1ddbaf8c6b54b9f93d2ece747d2d1bfa2d917f0f0bfe0f316d7d6c1c9b30eaa90a6a0c536000701cb01e3b08ce0970295f2fa94b901a6dec9a5ef52fb9494b127d9c8a7bf16d091919907f8a887f307c5b0b0b302b2b3fcaf2f000601cb01b7ebfde904000501cb01a3ffa31bedb9ed10dba2db08c6ece303fdaceb02aacc9b65efaf63c4891edb9b1e80fd12b6dd08b09306809902e5b12f000601cb01871cb7260a9b06001901cb01229802000604e701a726db098601e3e6deeb94e94bf7caa3dca348a6eaf6819d188cf8fcd5df16f2aaf8d09f0ebafbe4b3b92a000701ce01e8fecc91930298b9c5c1fd01a8a2c3a7cb53dcd3f3d528889c9bdb16eadcd9dd0881d2b8df07ce9ef39f02b59c888b2f000701ce01c484ed03000501ce01ec81cf1c8e988110eef4e70b000601ce0183b702000501ce01e78b63c4891effa71e80fd12ccb108b9ff06809902e8d517000601ce01c31cb7250aa706001a01ce010504e701218302000aa926dd098601e492fa93ccc74c86a8dbeeed48b4ef94bbd31891cfdc93f116f6e3d791b10ebde3848bf72f000701ce01e9f6ac83fd0298effcdef301a8c397d2c553ecf3ee9b288fffc4b516ef93fb93088399c0f107cfdbfeb102b5d88a852f000601ce01b9e8868379efd78d3df882811c93d2af10f297e914000501ce0182e79902aacc9b66fb8563c4891f85a91e80fd12cfff08bb180005039901e99b01d1c1689f33cd1cb7250aa90e001901ce0121820102000020c702000aaf26e3098601e597cc8cf3e14cb2c484a6cb48defbefeaf5189fd3facea717848df2d4e70ec698e395b135000701cb01ecddcbdcbb029a93a2b5d501a9a594d3b3549dd3dded28a7a9bec316fcb9dfb50887eed9a707d4939fe702b78c8ff302abafdf8901bad489c579efd78d3e9c83971ca481b910fc80ef08c6ece3048592bf02aacc9b67b6f363c4891f97af1e80fd12dae90c9bd1069ea302eaed01d9db6ddf33eb1cb7250aaf79001901cb0120c602000604e901d12785098601eb879cbca79f4ead89bee2b54acdc3f5cc8b18ef96d1eed917cfd2b9a8990ef5f3fdf5cf2a000701ce01fcd1a9fcc502a1b0cda1ab01add0aeadcd56b1f3819329abc1f2bd17c7e597cb08a2a6e3d907eda1dd9902bf88b18d02af89c8cd01bfb89dbb79efd78d3fe889e91d80e1c711b3d49108d4b1cf0492b2c102aea4e76a8a8d64e1cd1ffdd11e80fd13989764000701cf01f49302000601cf01951df7250ad106001901cf011e97010100001de902000ad7278b098601ec8beeb5ceb94ed9a4e79a934af7d0d0fbad18fd9af0a98f17dcfcd4ebcf0efea9dcff8935000601cf0104ffb8c9d58302a2d3f2f88d01aeb2abaebb56e2d2f0e529c2ebeccb17d58afbed08a6fbfc8f07f1d8fecf02c0bcb6fb02b0b4cbbb01c0a4a0fd3a000601cf018c8aff1d9190d111bdbd9708d9a3890494dde702afcfb16ac5fb659abb208fd71e80fd13a38126000701cf01f5e502000601cf01b31df7250ad706001a01cf01e8010200001dbb02000add2791098601ed90c0aef5d34f85c08fd1f14ba1ddacaacf198b9f8ee3c517eaa6f0af850f86dfbc88c334000701cc01829fe9adc102a3f798ceef01af94a8afa95793b2e0b729da95e6d917e2b0e08f08abd194c507f690a08502c1f0bce902b1dfcea901c190a4bf39000601cc01b08c951da1bfdb11c7a69d08de94c30497898d02b0f9fb6b81e965d3a920a1dd1e80fd13adeb26000701cc01f7b702000601cc01d11df7250add06001901cc011dba01020000000ae52799098601eec1add0d4cb4fc0b9f09c994bd9eea694a7199dfa8cdc8d17fc89eab3cd0f91fcbaeabb32000701cc0185fee8f8e902a5d0f5c2c701b096f9db9157d4b2cacf29f9a389c117f48de5e708b1edb58d07fc84cccd02c3e0c4d102b3c3d29101c2a0a99739000501cc0140e08ddd1db7a99311d4b2a508e4d6bb049a989502b2ddb36bd1d1669f9120b9e51e80fd13bca327000701cc01f9cf02000501cc0135f91df7250ae507001a01cc01ff01000501cc010af727ab098601f1cfa3bcca9950c58be9c3b34cd894b8a28d19c886e88baf18a488bcfdef0fab9dd886e92b000701cc018eb4c882a302a9bae6c6ed01b2bcf0dddb58e6d299c52abfa0f7eb189bff92cd08bfecfeaf0889aab0ef02c7fcd69b02b7c4dadb01c4e4b3dd39000501cc0141cc919f1de8b6b111f1edb708f3aae904a19a8702b6dd916d859b67c9db20eff71e80fd13dce127000601cc0102fec503000501cc0136d31df7250af707001901cc011c8301010000000b8127b5098601f3acac86e0ef518ee482a0a54d9ea9d0c69b19dfb8c5c28918baa495c3c90fb9a1f6c19f09bfef97fcd905938ba7c0b502abcafad7bb01b3e096b4bd59b7f1fea32ae691c3ad18b293b9db08c7d0a7890890dbe8c902caa8dffd02b9e1dfbd01c698b9cb0180a6dfcd428893991e83da9712829cc108fbbd9f04a58cf102b8f9b76de8fd68a8bd218e811e80fd13eee70c9bd10680990381a301d1c16ddf37851df7250b8109fd09bd0983038101e701a5694d372321150f0b07050301131bc3010100001aef021033011d0118111f0901030506010e051ae901e700051701d7020c10081e1114072c060a06070c051ad5020300001acd1800050601b5020100001a95020a0809080e1b1617180201180c02030810051a930206020a0f031e461a060704080c051a8f0205000019eb020f02020501170841132a010901010e0519e5020108050f2222240204160a010b010e05045800450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1277,1,true⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block25 (.nil))
      18 2355 0x110103010101012d160414041502022c040112000a078c0124e5020004001201ec0109c1e2f7aaf306000c01e6010395f6a7e3d106000701e001f3c6fea29705000601da016edab9b2b905000501d50133d4f08f8105001901d0010503d9010a01cb01050e81010501c60101aaf1e0f505000514c2013d01bc012b09ff03001a03ca01e40112b50242ccb4c3aca509ff26b309861699bc96b9b70da8f0f3efa10686f991e18f04b8a5d1a58b0282a8b0cb85019afed0ad835197d4e0dd24f3bde69316928bbda507b0d994b70783c3a38906d6b8e4c902abebe183029ce8a1c301b3f3edb551e39abb3bfbf9e71ba188e910adb8bf0891cde103f2b88f029c89c963d8835ed8c31e86ff1e80fd1284990899970681b302dddd01d1eb689f31fb1cb72209ff01a2001a03ca01b201000506fd0102060402010118140303460e080213050111000603ca0104040118181404162d04010c060402011011000e17a8011201dd0109c5cab687a706000c01d701039798e7ad8d06000701d101f4a8be81bb05000601cb016f86e280d505000501c60133e9c7aafd05001901c1010503b3014c01bc012801001b01bc0124af01129d0242e788fab3910a8326b7098616a2add3bbdb0dae9bb28a9d0689afae84d304ba8990d8df02838fe4d6f1019bbcd680f751b894d5e92582a0d5c7169afa809107b3d3aadb0786abaee506d98eeaa502ace3e4f7029ddaa3b701b4bbefe15283f8cf3c93facb1babfdc510b3fec30894eedd03f3ffd3029cfba563fff75efeb71e93831e80fd128bb5089cbb0683e702dee901d2bf689f328f1cb7220a8301a3001901f7011297010300000f06010201010413130a18150314191504031219000a06f501e3020003001201dd0109cba5d491f506000c01d70103998cc6dba706000701d101f5baddd0b105000601cb016fc99ef5ff05000501c6013488ca94f705001901c1010503b0014c01bc01280a8903001a03b001e20111f502438f87ccfdb30a8926bd098616afd7eeff910db69b8fb2d7068d80d8b9f904bcdeafe69d0284aaf2e8d3019c99debee551e8f4c5bb2598b4fcd516a89fe4b307b88acc91078ac7c0af06dd8ff2ef02ae97eae5029f85a6a501b5a7f3a352b585ed3cb7fbe11bbcaccf10bde7c90899e09703f6aaf9029ea5ef64bbe55fb7a51ea5891e80fd12969f08a1b10687b502e0bb01d3bd689f32ad1cb7220a8901a2001a03b001f10104000014060401010202130203121e180b0d090f191218000a06f6011201dd0109cd99b3c08f06000c01d7010399dde6c08506000701d101f5ebbdc08305000601cb016fdfb39d8d05000501c6013492f5e2f505001901c1010503c5014c01bc01280a8b03001a03ca01c90111e902439cb1e8c0e90a8b26bf098616b490cdc0a30db8f0aec095068e9be6cbdb04bdd08fc0870284decceec9019cb8e1a8df51f994c081259fe6b4af16acd785e907b9c7d7a3078bfbc69d06debaf5dd02aed3ecdf029fbea79f01b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb089bb0d503f78edb029ededd64cfdf5fca9f1eab8b1e80fd1299ed08a3830688cf02e18101d3e7689f32b71cb7220a8b01a2001a03c401e40103000018040e0c150512170509271602010e14000516011a0404011603131a014005050d07040f000b09fb012381020004000601e20116c1bae983d906000601dc0109d2f4d1cadd06000c01d601039bd1c5ee9f06000701d001f6fddd8ef905000601ca0170a1f092b705000501c50134b1f8ccef05001901c0010503b1010a01bb010506c1014201b6012901001b01b60123800111c30243c4b0bb8b8b0a9126c509860dc0f08be8cf0691ed91818104c0a5aecdc50285f9db80ab019d95e9e6cd52a9f4afd325b5fadbbd16b9fcea8b07bdfef8d9079097d7e706e2bbfea702b087f2cd02a0e9aa8d01b6b7f7fb52f6c2953ce7fda91bd2968710caf3d108a0a28f03f9ba8102a089a7658bcd60838d1ebd911e80fd12a4d708a7f9068c9d02e2d301d4e5689f32d51cb7210a91019d001a03a701c0010400001a02020101010101270a121d0f06041501021801141a000a09cb010601dd0116caaca685fd06000601d70109d6dc90a79106000c01d101039cf485b7db06000701cb01f7df9cee9d05000601c50170ce98e0d305000501c00134c6cfe8eb05001401bb0106e59284830500050390014c01b101280a9503001a03a401d10111ad0243df84f291f70a9526c909860dc69aca83cb0694a3ada4c504c288ee81990286e18f8c97019dd3efbac152cab4a4df25c4ddcaf116c2ebacf707c0f98efd0792ffe3c302b0fff6c102a1dbac8101b6fffaa779efd78d3cfffe8d1bdd8ae310d1b9d508a3c38b03fb81c502a0fb8365b3c160a9811ec9951e80fd12abf308ab9d06809902e3df018b000601f301e91cb7200a9506001a03a401a8010300000107008122bb02000d000601f10116cee584c78f06000601eb0109d8cfefd5ab06000c01e501039dc5a59cb906000701df01f88ffcddef05000601d90170e4ad87e105000501d40134d0fbb6e905001401cf0106e6bd86f106d58de1db0a000a01c501029cafa0c905000501c00101ae8c9afd01aacfc6df0182f58f870f003d01b1012c0a9703001a039701ba01119f0243ecaf8dd5ad0a9726cb09860dc8efe991890695bebbb6a704c2facddb83028794e9928d019df2f2a4bb52dad49fa525cc8f82cb16c7a2cead07c2b69a8f0794b3e9b102b1bbf8bb02a294acfb01b7a3fbbd57000501e6018bfebf1be2c59110d4dcd708a593c903fbe5a702a1b3f165c7bb60bbfb1ecf971e80fd12afc108acef06809902e4a52f000501e60132f31cb7200a9707001a0397019d0104000003011c0e070101011501320e0a16020110160009038401228d020004000601ce0116d7d6c1c9b306000601c80109dcb7aeb1df06000c01c201039ee7e4e5f506000701bc01f8f1bcbd9305000601b6017190d5d5fd05006501b1012501001b01b101228c01119b02448783c4dc990a9b26cf09860dce9aa7ac850697f4d7d9eb04c4de8d8ed70287fc9d9df9019eb0f7f8af52fb9494b125daf1f1ff16d091919907c5b0b0b307979bf58d02b2b3fcaf02a386aeef01b7ebfde979efd78d3da3ffa31bedb9ed10dba2db08a8b4c503fdaceb02a2a5cd65efaf60e1ef1edb9b1e80fd12b6dd08b09306809902e5b101d1c1689f33871cb7200a9b09fd09bd0983038101e701a5694d372321150f0b07050301131186010401b5001b0101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1277,1,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 331 0x11830201000011810800050601fb0100050601f90100055c01eb020c0c080c2654070310010a0510e91000056801dd02070611010f3602013004050703020301100502000010d50205360104081d07110724040701010e0510d3022d05110b080c2903041a05020f010e0504000010cd4200050601b70100053901b502080301050005018c010c0c18330e050102100510b30c00051801a30206061d0f01950f0504181602010c0510a11300052001a10201000010870203032c01a0080401180904030304020e0510850203000010812100051f01f902130607100811021d1502010b39050e050ff71400055201f3020100000fef020b0d0429140301031103043c0108030110050fed0208040c0b010d0b185c180414041803010503080514050400000fed020d0c0c1714050728190709010501010110050feb020300000fe902015500430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1277,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block32 (.nil))
      36 285 0x12f90234120554010b040a03070d0005018401f70100053501f5020e0620070b062d0318080e0407010706011300074d01e3021f0118242001010101250a05050d0102100512df1600054f01d30203130504182207071404110b050c0103101300051a01c702080c1818180a080219030b0b020306080701120502000012bd1b00051d01b102090f010424243005110101010c0512af02030000129302010000128902060c0719300a091008011c1404010e051287020e1818220c010d08041804050f010e0512850205000012814a00050601ff0100052101eb021507042024110402012e020a02050305100511e90203000011db1c00050601c90100050601bd0100050601a501000506019102010000118902010900450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1277,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block33 (.nil))
      36 367 0x15d90200050601cd0201000015a3020a0b030c4d030f2e070304020c05159f1800051d019702110203020a21050425052d0302090903030112051593020300001587020b07181a3102010b0d1614070c05158502040e080d23021c2c0301050906010e0504000015810215070f09063b06012f05080406010101100514ff0203000014f56000053801e5021208061813211f2004010209030601010102120514e302710318040b0d29010303100107180910100514e10205000014e13300050601d10201000014b70219181e120b080414040c0d03060703030102120502000014852100053601f7021536190e0901220e040804090c0513f51200051901ed02080e11252d01021401031a0a04090e0513eb1400052301e90100050601b30201000013ab02710129310b090e02041418010c0513a91800051701a7020a0e1813113c11020d0107090c0513a302030000139102010f090a0d2a041b0610051203010e05138f02032d00450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1277,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block34 (.nil))
      36 359 0x19d70201000019cd02060303020a090518300a020a021809010609120519c70203000019af2500054601f5020b23010217010f09151b181701010e0518f302050304120c2a1107161c070c01030e0504000018c702071e0609090e2117021809100c0518c10203000018bd4100051e01ab020b16040b0d2d01010a000701d70102100502000018a302010000189102150106041113085a08070f010c0502000017f9020601111c030c220218160402060c0201100517f53700051701c702080e1e16121b0419210802060c0517c3020300001799020c021104010218111c030e0a1a070e02100517932d00052b01fb0100050601cf0100050601bb0201000016ad020209131416050960070f02390f010e0516a90203000016990219103606010a0d220d0101010c0516950203000015ff0201000015f302052d041811010524170b01030c0515f102022e021305110601220e020709050101100515ed02056500450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1277,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block35 (.nil))
      35 3253 0x22df02000a9526c9098602e3dcaaeed0ed01d5b7b3a8e3db4792bbe2f6c943df84f291f716caaca685fd15b9bed085bd0dc69aca83cb36000801d20188ee81990286e18f8c97019dd3efbac152cab4a4df25c4ddcaf116c2ebacf707c0f98efd0792ffe3c302b0fff6c102a1dbac8101b6fffa37000516cb013cfffe8d1bdd8ae310d1b9d508a3c38b03fb81c502a0fb8365b3c160a9811ec9951e80fd12abf308ab9d06809902e3df30000601d201e91cb7260a9506001a01d201de01000606ce019726cb098602e4a2aaabc0df01d5e1b380c0b947a0bbd5c09343ecaf8dd5ad16cee584c78f15bddaee89cf0dc8efe9918931000701d201c2facddb83028794e9928d019df2f2a4bb52dad49fa525cc8f82cb16c7a2cead07c2b69a8f0794b3e9b102b1bbf8bb02a294acfb01b7a3fbbd39000501d2018bfebf1be2c59110d4dcd708a593c903fbe5a702a1b3f165c7bb60bbfb1ecf971e80fd12afc108acef06809902e4a52f000501d20132f31cb7260a9707001a01d201c701000609e0019b26cf098602e5aea9a5a0c301d6b5b2aff9f547bcbbbad3a7448783c4dc9916d7d6c1c9b315c693aa91f30dce9aa7ac8531000701d501c4de8d8ed70287fc9d9df9019eb0f7f8af52fb9494b125daf1f1ff16d091919907c5b0b0b307979bf58d02b2b3fcaf02a386aeef01b7ebfde939000501d501a3ffa31bedb9ed10dba2db08a8b4c503fdaceb02a2a5cd65efaf60e1ef1edb9b1e80fd12b6dd08b09306809902e5b12f000601d501871cb7260a9b06001901d501229901010000219902000aa726db098602e8d2a692bfef01d8b1b0bea6a94890baea8ce344d780e9f0dd16f2aaf8d09f15dfbcdeaadf0dde99e1fcf93c000801d50188cba9d3028ab2b9c1bd019feb88f48b53dcd3f3d526879ac09b16eadcd9dd07ce9ef39f079fd498a102b59c888b02a5dcb4cb01b9c484ed38000501d501ec81cf1c8e988110eef4e708b297b9048283b702a4fae166e78b61d3cb1effa71e80fd12ccb108b9ff06809902e8d52f000601d501c31cb7260aa706001a01d5010504ee01218502000aa926dd098602e998a5cfafe101d8dbb0968387489ebadcd6ad44e4ab85b49316f6e3d791b115e3d8fcaef10de0ef818ab736000701cb01cafaab83bd028ae693c7b301a08a8bde8553ecf3ee9b268ecbf7f516ef93fb9307cfdbfeb107a1889e8f02b5d88a8502a695b5c501b9e8868379efd78d3df882811c93d2af10f297e908b3e7f70482e79902a5b3cf66fb8561e6c51f85a91e80fd12cfff08bb660005039901e99b01d1c1689f33cd1cb7260aa90e001901cb012184020006039901af26e3098601d9d9af9d99a148c8bab4b38b458ca9d7feb517848df2d4e715f0add6bba70de8eedeb2f12a000701ce01cdcfca90fb028c81a1d99501a0e7949bf3549dd3dded26a4e09f8316fcb9dfb507d4939fe707a5a4afd902b78c8ff302a7c0b8b301bad489c579efd78d3e9c83971ca481b910fc80ef08b8d9b1048592bf02a6de9967b6f3629fb31f97af1e80fd12dae90c9bd1069ea302eaed01d9db6ddf33eb1cb7250aaf79001901ce0120c7010100001e9902000ad12785098601dfa3a9f0c1df4ab6b8d095f546eef7abf8cb17cfd2b9a89916b88dd581d90e9697ef988f35000701cb01dcdda588850292f09cbdeb01a4f6c4a58d56b1f3819327a2a8d1fd17c7e597cb07eda1dd9907bd9993a702bf88b18d02af89c8cd01bfb89dbb79efd78d3fe889e91d80e1c711b3d49108d4b1cf0492b2c102aea4e76a8a8d64e1cd1ffdd11e80fd13989764000701cb01f49302000601cb01951df7250ad106001901cb011e980200050880010ad7278b098601e0a1a8f7d7f94ae0b8a7f2d34796f5fec2ed17dcfcd4ebcf16c4e2af8e8f0e9e97ccc0c92b000701cb01dfb2c495c302948baacfcd01a5d3cce2fb56e2d2f0e527b8bcf98b17d58afbed07f1d8fecf07c1b5a4f102c0bcb6fb02b0b4cbbb01c0a4a0fd39000501cb018c8aff1d9190d111bdbd9708d9a3890494dde702afcfb16ac5fb659abb208fd71e80fd13a38126000701cb01f5e502000601cb01b31df7250ad706001a01cb01e90100050ee4010add2791098601e19fa7feee934b8ab7ffcfb147bef4d18d8f17eaa6f0af8516d1b7899ac50ea697a9e9832b000701ce01e287e3a3810295a6b8e1af01a6b0d5a0e95793b2e0b727ced1a09917e2b0e08f07f690a08507c5d1b6bb02c1f0bce902b1dfcea901c190a4bf39000501ce01b08c951da1bfdb11c7a69d08de94c30497898d02b0f9fb6b81e965d3a920a1dd1e80fd13adeb26000701ce01f7b702000601ce01d11df7250add06001a01ce01bb010100001d8102000ae52799098601e2c7a6dde18b4bc2b7c9f5d947f49dbf9ae717fc89eab3cd16e2a881ab8d0eb0eca69efb34000701ce01e5cee28aa90296f5a0f98701a7ace0c8d157d4b2cacf27ec96ff8117f48de5e707fc84cccd07cba1cdf302c3e0c4d102b3c3d29101c2a0a99779efd78d40e08ddd1db7a99311d4b2a508e4d6bb049a989502b2ddb36bd1d1669f9120b9e51e80fd13bca364000701ce01f9cf02000501ce0135f91df7250ae507001901ce011d80010200001c8502000af727ab098601e5c1a3f3a3d94cc0b6d18bf348ec99b6f9cd18a488bcfdef1788a68fd0af0ec8ebbe98a935000701ce01edcebfb2e3029ac6cbaead01a9c3fa829b58e6d299c528aed3f4ab189bff92cd0889aab0ef07d7f682d102c7fcd69b02b7c4dadb01c4e4b3dd79efd78d41cc919f1de8b6b111f1edb709afb9a94d000501ce01b6dd916d859b67c9db20eff71e80fd13dce112000601ce0102fec503000501ce0136d31df7250af707001901ce011c84010200001bc502000b8127b5098601e793a2a9f3af4d86b68dfbe549aeecc0cadb18baa495c3c9179db3a5e5890ed695d9dbdf35000701cb01f2879df3f5029cc98dcbfb01aadf8893fd59b7f1fea328d3cb8aed18b293b9db0890dbe8c907defa9ff702caa8dffd02b9e1dfbd01c698b9cb39000501cb018893991e83da9712829cc109b882df0f000501cb01b8f9b76de8fd68a8bd218e811e80fd13eee712000701cb0181a302000601cb01851df7250b8106001901cb011bc40200060399018f27c3098601e9b9a08ffcc14de8b5affeeb4a8c9481a2d518d9b1ab8bc717baf8f882870ee8eab3ba912a000701ce01f8a3bbe8db029fb383f5b501acb89bf9d35aa9d1d88d16000601ce01d196a3d5089b87b6c707e8e6c8f902cdccedd302bcf0e69301c894c1e51d000501ce01dc95f71ea9f2d9129991cf09c483910f000601ce0187b96ef4d369ad9321b88f1e80fd14888911000701ce01858d02000601ce01cb1df7250b8f06001a01ce01ef010005039901d902000b9327c7098601ea8d9fbfb5fd4e84b59591ff4aa6e8b8a9c118e2a2e88deb17c3b1b48aab0eee94f1d58d2e000801cb0186fb9caf02a09ab881a101acf6a1cdc75aca91cd9915000601cb01da84e6c1089e81cceb07ebced4d502cec4f1c702bde2e88701c8dcc49179efd78d42f496db1eb4e7b5129fd7d309c7ba8d31000501cb01bcf9956f9cc769d38721c4931e80fd148fa512000801cb019901000601cb01df1df7250b9306001a01cb01d801020000000b9527c9098601eab79f9792db4e92b587dbc94ab492d3ecf718e6dbc6cefd17c7cdd28ebd0ef0ea90e2cb31000701ce01faf8daf69902a0ce92879701ad95a4b7c15adab1c7df16000601ce01debc87f7089fbed7fd07ed82dac302cf80f3c102be9be98101c980c5a71d000501ce0180978d1ebaa1e312a2fad509c995cb0f000501ce01bdb2836fb0c169e68121ca951e80fd1492f312000701ce0186df02000601ce01e91df7250b9506001a01ce01cd010100001ab702000b9927cd098601eb8b9ec6cc974eaeb4eceedd4acee78af3e318efcd83d1a117d0868e96e10ef694cefdc734000601fd0104fcdc9aa9ed02a1b5c6938301add3aa8bb55afaf1bceb17000501fd0118e7aacae308a2b8eea107efeae69f02cff8f7b502bf8deaf501c9c8c7d31e000501fd019897f11ec596bf12a9c0d909ccccc70f000501fd01bea3df6fd8b56a8bf521d6991e80fd149a8f12000701fd0187eb02000501fd0137fd1df7250b9907001901fd011ab6010200001a950234280709090403180b0f0a0501070e051a93021a02020218301102050c0b01110907010607010114051a8f02050000000ba727db098601edb19cacd5a94f90b48ef1e34bac8ecbcbdd198eda99999f17edcbe0b3df0f88e9a8dbf90982f7acb6990582f8b89ed302a49fbcbcbd01afacbdf18b5becd196d530ffd181c31986adb4dd08ace4bc9f07f9d78fa102d39d858b02c29cf1cb01cbc4cfed79efd78d43ec9acf1eebaf8112c0b5e709d8ccf904f4d1bf02c1b1e170e48b6b90cb2280a71e80fd14b3b10c9bd1068099038bd501d1c16ddf38c31df7250ba709fd09bd0983038101e701a5694d372321150f0b070503011319eb0101028100450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block31 (.cons rankEight1155Head1213component_15Block30 (.cons rankEight1155Head1213component_15Block36 (.nil))))
      12 1673 0x24f502000808bd0102dddab0d1828701d1e9b6e3e7d145f8bcf6cd9b14000608bc013fa1989187e506000608bc01158b8885d7f70da8f0f3efa10686f991e18f04b8a5d1a58b0282a8b0cb85019afed0ad8324000508b60124f3bde69305000508b6010508bb010783c3a38905000608b6019ce8a1c304000508b60173e1eecd04003908b6012701001c08b601f401000508b601bf01000808b60102dee6afcae1eb01d2bdb693a18d4694bcdbe0af14000608b5013fbac1c5a0d106000608b5011593c0c1e09b0dae9bb28a9d0689afae84d304ba8990d8df02838fe4d6f1019bbcd680f724000508af012582a0d5c705000508af010508b4010786abaee505000608af019ddaa3b704000508af0173e1eecd04003908af012701001c08af01be0100050bd401f10202000808ac01d3bbb59ab7a746bebcb3bd8d0c000608b2013fe0bfd3c5f306000608b20115a0959becd10db69b8fb2d7068d80d8b9f904bcdeafe69d0284aaf2e8d3019c99debee524000508ac012598b4fcd505000508ac010508b101078ac7c0af05000608ac019f85a6a504000508ac0173e1eecd04005608ac01f00102000005000808af01d3e5b4f2948546ccbca686d70c000608b5013fed94add2a906000608b50115a4b1b9f0e30db8f0aec095068e9be6cbdb04bdd08fc0870284decceec9019cb8e1a8df24000508af01259fe6b4af05000508af010508b401078bfbc69d05000608af019fbea79f04000508af0173e1eecd04005608af01d70101000005000708b20102e2d0abf4f18901d4e3b3f9aa9f46f6bbfde3b514000608b1010608b70115b18693fd990dc0f08be8cf0982f7acb69904c0a5aecdc50285f9db80ab019d95e9e6cd24000508b10125b5fadbbd05000508b1010508b601079097d7e705000608b101a0e9aa8d04000508b10173e1eecd04005608b1018d010103001208b10124f3020009ff26b3098601dcf2bcc2ba9149d0e9c0e8db468e9694f0e542ccb4c3aca517afb286faf71699bc96b9b70e82eaeac9e106afeadefecf04d6a3ce98cb028ff8f4ffc501a395acccc35197d4e0dd26ecd9edd316928bbda507e2c595f707b0d994b702abebe1836b000601d401b3f3edb551e39abb3bfbf9e71ba188e910adb8bf0891cde103f2b88f029c89c963d8835ed8c31e86ff1e80fd1284990899970681b302dddd01d1eb689f31fb1cb72609ff44001a01d401f20102000024bd02000a8326b7098601ddcaf393a9cd49eea6b18def46aa9ed1e5d142e788fab39117b8dfc5f79b16a2add3bbdb0e88b9a9fadd06b2b1aaac9304d8938dfe9f0290e5e3b9b101a3d6d5a2b751b894d5e926fca0bf87169afa809107e5d3a69b07b3d3aadb02ace3e4f770000601d101b4bbefe15283f8cf3c93facb1babfdc510b3fec30894eedd03f3ffd3029cfba563fff75efeb71e93831e80fd128bb5089cbb0683e702dee901d2bf689f328f1cb7260a8344001901d10124bc02000504f9010a8926bd098601decfc58cd0e74a9ac1d9c5cd46d4abad94f3438f87ccfdb317c6e3e4b1d116afd7eeff910e90ef89849706b69b9bb0b904dafaadd6dd02928989909301a4b8d2a3a551e8f4c5bb2793cab99516a89fe4b307eaa8bed107b88acc9102ae97eae567000701d401a7f3a352b585ed3cb7fbe11bbcaccf10bde7c90899e09703f6aaf9029ea5ef64bbe55fb7a51ea5891e80fd12969f08a1b10687b502e0bb01d3bd689f32ad1cb7260a8943001a01d401ef0101000023d702000a8b26bf098601defbe0b588c54aa9a091d89746e2afcbcfa9439cb1e8c0e917cbbac3efe316b490cdc0a30e93d6a8dcd506b7bec1879b04dbf28dc9c70292bfc0ad8901a4d9a6ce9f51f994c081279bade1ef16acd785e907ebefc6e307b9c7d7a302aed3ecdf70000601d401b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb089bb0d503f78edb029ededd64cfdf5fca9f1eab8b1e80fd1299ed08a3830688cf02e18101d3e7689f32b71cb7260a8b44001a01d401d601020000238d02000a9126c5098601e080b2aeafdf4ad5bbba8ff5478cbca6fecb43c4b0bb8b8b17d9bee2aa9916c1bae983d90e9c8c87e68f06bba8b28bc104ded9ada2850293e2e683eb01a5bba3cf8d52a9f4afd327b2d7dbfd16b9fcea8b07f0c4df9907bdfef8d902b087f2cd02abafdf8901b6b7f7fb52f6c2953ce7fda91bd2968710caf3d108a0a28f03f9ba8102a089a7658bcd60838d1ebd911e80fd12a4d708a7f9068c9d02e2d301d4e5689f32d51cb7260a9109fd09bd0983038101e701a5694d372321150f0b0705030113238c010201d700150101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1913,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2217 0xef92b9b098613d28695f8d108f6dff2d9df06c68287a89b02fcf5a69df501e4c6b0c59377dbdcbccd36b5aa84a320d3999c950af188b4870aaebaabb93e000601af01ba93b99304000601af01bdbf98bf58b78bb708000801af0110ccb9fb0885818508000901af019380935d9aff2cf9f91dcaeb13a1fd08fee512000f01af01210ef903001a01af01fd01000504b001e702000f8b2bad09860981c09ba0fd06cdf3adcbb10380c0898aff01e6d9d2a09978ebf49d8736f6ef81c920fac2cddf0afe9699f50abaf7f4cb3a000701af01a7fc9903000701af01a3b59d59a1cc8507000d01af018ed8af03000a01af01b1995d9aff2db08b1dcaeb13b9970989cf11001101af018b01001a01af01e601000501af01e502000f8d2baf09860982d991c5ab06cee3c088970380f385ecb901e6f89d8def78fbf6eef136fe938fbf20fef1efd90affd0cff30abca9b5cd3a000601d201bee391ef04000601d201bfbce38b59adb6e308000d01d2018fe28903000901d20194c4ef5d9aff2db68d1dcaeb13bbe1098ae912001101d2018d01001a01d201e4010005089f011515061b1701170f0709130c000000022e1a0e07021801290205010c1c000b0dbe019d2bbf0986098ca0c3e89b06d5e4d3eec703848aebf88901e8ecf3fb9f79fc8bfdc137b8b3feef21a1ebffa90b8ba3ffe30ac7b5bddd36000701af01bcbf9f03000701af0187d1fb5a8c8cd307000d01af0198afd903000a01af01e29f5d9aff2de69d1dcaeb13d0b10994b911001101af019d01001a01af01d101000502d501cf02000f9f2bc10986098db9ba8cc906d6d4e6abad0384bde8d9c301e98bbee8f57a8c8ecfab37bfd88ce521a69ba1a30b8cdeb5e10ac8e6fedf3a000601a601c2f7d4f504000601a601c1a0ffe95a97f7b108000d01a60199b9b303000901a60195f5f55d9aff2dec9f1dcaeb13d2fb0995d312000f01a601200f9f03001a01a601ce01000602cf01b52bd7098606e0a6b1c88f0388eec589c101ebdbf69fa77bbcabd3b9388fe5a5f721d6a396e10b9ce187cb0ad887c9f530000601a901c882c3a704000601a901c3b7f8a35b9a8dbb08000d01a901a5a49103000901a90197cea75d9aff2eaeb51dcaeb13efa909a2f112000a01a9019901000601a901b501001a01a901b501000502cf01af02000fbb2bdd098606e2f6e8fec1038a87bbadef01ecb7d6e8a97becb3c8f738a5d1cfd921e3b0fccf0ba190a9c50adc9c8cfb34000601a601c9b484a904000701a6018481ed5bbdcdd507000d01a601a8c19f03000a01a60189a95d9aff2ec0bb1dcaeb13f78709a6bf11000a01a6019d01000601a601bb01001a01a601ae01000606c801c32be5098606e6b7b2f1d9038bd3aeb3d701edb2829f817cacbe909f38c2e287b121f4ee84b70ba6fa81bd0ae1e2918330000601a901cba0db8104000601a901c4e9b9a55becf8cd08000d01a901ace88703000901a90198d8815d9aff2ed8c31dcaeb1481af09aba712000a01a901d501000601a901c301001a01a901a501010000109f02000fc92beb098606e987eaa88b038ceca4d88501ee8de2e8837cdcc685dd38d8ceb1932281fbeaa50baba9a3b70ae5f6d4893a000601a901ccd29c8304000701a901b5c2ef5c90b8e707000d01a901b0859503000a01a90193835d9aff2eeac91dcaeb14898d09aef511000901a9016cff02000601a901c901001a01a9019e01000501a9019b02000fcd2bef098606eae88fa1d7038dd29e9af901eecaf8c3af7cfccba9b138e796ccff228adaae990bae9e8fb30ae8d9d68d34000601a901cdc8c7af04000601a901c5e89ecb5ca88ea308000d01a901b298c903000a01a901baaf5d9aff2ef6cd1dcaeb148ea109b1a911000a01a9019b01000601a901cd01001a01a9019a01020000109902000fcf2bf1098606ebd8a1debd038e859afcb301eee9c3b1857d8ccdfb9b38eebadaf5228f89d0930bafd8c5b10aea8b978f3a000701a70183dd8503000701a70181ccb95cb3f98107000d01a701b3a2a303000a01a701ce855d9aff2efccf1dcaeb1490eb09b2c311000a01a701a931971dc11f0fcf08001a01a701980102000001070081109502000fd32bf50986038eeb94bfa701efa6d98cb17dacd39eef38fd82f6e12297e894870bb2cdb1ad0aecee999338000601a001cefa88b104000601a001c6b4a8955ccbcebd08000d01a001b5b5d703000901a00199f5b15d9aff2f88d31dcaeb1495ff09b4f712000a01a001c501000601a001d301001a01a0019401020000000fdb2bfd09860390b787c58f01f0a184c3897decdde697399a93aeb922a9a59bef0bb8b789a50af2b49d9b31000601c601d0e6df8904000701c60199dfcd5cfaf9b507000d01c601b9dcbf03000a01c601c4895d9aff2fa0db1dcaeb14a0a709b9df11000901c6016dfd31971dc11e0fdb09001a01c6018b010100001f0401051001150a100360010c0000000101051201030218121c0111011f050112011228000a03c4010fe12c83098601f0fce58c8b7e9ce5dbd539afffd89b22b6b381dd0bbce6ab9f0af6c8e0a1250006019401d298a08b0298ae97ff01c7e5e9975d9eb9cf120005019401beb0dd030005019401bcf9cd03d286fb0700050194019aff8b5d9aff2fb2e11dcaeb14a88509bdad12000a019401a731971dc11d0fe10800190194011085020006019401eb2c8d09867eecf2f4e739d4b49de922cc9fabbf0bc48ab9950afdc0a5ab1e0007018f01c08cb902998cedef01c8e4cebd5dd9cfa5110005018f01c6fead030005018f01c2aa8f03d3a4ab070006018f01e1b95d9aff2fd0eb1dcaeb14b4f709c3af11000a018f01ed31971dc11c0feb08001a018f01fb010005018f010fed2c8f098639dbd8abdf22d0cecdb90bc5c4ef930afef1e6ad06c98ac7fd03d4fba28f0299b0ae8901c8fdfcab5de5ba8338899eb319ca9bbb0fa5b6eb08c3b3e903d3dfad0297d0fd019bf58f5d9aff2fd6ed1dcaeb14b7c109c4c905f5af02d8a101cec76efb31971dc11b0fed09eb09bd0983038101e701a5694d372321150f0b07050301130ff90101018c00370101000100
      (by decide) ⟨956, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block38 (.nil))
      33 2608 0x50aa9010df72a9909861ec1abb09a8912a79a83a99f08a98bea9eb1068d88d6b8b502e383f8dfbb01d582aeecbd6fcab0f5e332dbfefbad1eb798fd9b0a92b2ff8909d4a8a9b709a792b591039c8db8bd038d8691db01b0cef3d170b29b8538dca78d5f000501bb0187969303000e01bb0181bd5d9aff29f2f71dcaeb11fab30bb6cf05fe9102d8a101d0f91a000801bb01f701001a01bb01c10101000012bb02000dfb2a9d09861eca8ce8fa8512acbaf2968308abbdd6e78d068ee8fbb28102e3e9f2a2af01d5bfc4c7e96feab699b732eac797991ebff7c18f0a95a7eb8509d78babbb09a9e8baed039d83e3e9038df893cf01b181cfad70d2be9138eccbf968000501b8018be4a703000e01b801a8e95d9aff29fefb1dcaeb11ffc70bb9f305ffed14000501b801b501000801b801fb01001a01b801ba0100050d8b010dfd2a9f09861ecebdc5aa8312af8ba9ccb508acd6cd8bbb068fd98deee702e49cef83e901d5de8fb5bf6ffab8eba132f1eba58f1ec4a6e3890a96e2a18309d8bcecbd09ab93bddb039dbef9bf038eb194c901b19afd9b70e2cfd738f4deaf5f000501d5018e8bb103000d01d50189bcbf5d9aff2a84fd1dcaeb1282910bbbc50680db02d8a101d1d31b000701d5010dfd02001a01d501b7010100000f0206120716021214080101180e0a1503011218000713ed0112a302000e892aab09861ee8e1efc9f712beedf692e108b3ec92e5cf0694f9fcdbcb02e6cedbccc501d795d0c7c370dac8d69d339dc3f8d31edec2aee50a9fc0e4f709e0e5f2c909b395ceef03a0a1fbc30391879aa501b2b390af71c3b8fb39a5ccf363000501bb019bf5ed03000d01bb018ab2c35d9aff2aa9891dcaeb1291cd0bc5b10685ef02d8a101d3871b000801bb018901001a01bb01a201020000129302000e932ab509861efed5bdb9ed12cc808ba2db08b9e8e29bb50699aad98bc902e8cdcbb3e701d8aec6ebf171aad5efaf33c1f8bea11ef4aed8c70aa6e4f2ed09e7ddb7d309b9ecdd9503a2c9e7f10393a49f8701b3b1f5d5729490d939cea98168000501b501a7b902000e05d5018b94f15d9aff2ac7931dcaeb129ebf0bcdcb12000701b501d49d02000601b501220e9303001901b501129202000501b501ff02000e9f2ac1098612dbe2d7e98708c0fea7f5c9069ecbc7f8ad02eaffb7fcc301d9e687fdf5728ae5daab33edd191e51f8ecaa4a30aafc3b6e109f086bddf09c1eeeea903a5ace9f50395faa4e301b4ca88e972f4f9fd39ff97c55c000501b501b5a3db03000e01b5018af55d9aff2aeb9f1dcaeb12adfb0bd7b711000701b501d5d102000801b5019f01001a01b501fe01000505d901f302000ea72ac9098612e6a4b5c2cf08c5e281878106a28c91ebc502eccbab82ab01dae0b3b4cd72caf0a1d3348ae1c9bd1fa087ac8b0ab5ad8ed909f5ccc1e709c79af9e103a799c0cd0397dea8cb01b5afc0a173b5c0953a9fe19d5c000501b601bec002000e078b018cd9cd5d9aff2b83a71dcaeb12b8a30bddff12000701b601d6c902000801b601a701001a01b601f201000802eb01000eb72ad9098612fba7f0f5df08cfa9b3a9f106a98da5d1f502efe3918dfb01dcd58aa1fd73cb85b0a334c582b8ed1fc381bbdb0ac180bec90a80d8c9f73e000601b501aaf2edfd04000601b501b6faaf9170968d9308000901b50183949503000d01b5018df6fd5d9aff2bb3b71dcaeb12ccf30beb8f12000701b501d8b902000801b501b701001a01b501d901000505d501c502000ec52ae70986138ddaf4f2bd08d7d7efa8b306af9ea6fbbf02f2c7fab89101deab96a1d774bb97ed8934f7ff9aa71fe1cca9b10acb99b8bb0a8ab3918540000601b901ae9185d704000701b901abf0937182f7d907000901b90192da9f03000e01b90180d75d9aff2bddc51dcaeb12def90bf6cd11000801b9018b01000801b901c501001a01b901c4010200000107008111bd02000ecb2aed09861395cc9b95d308dba2d295bd06b1eedeb1f102f3e0f0dcbf01df86f6ead974eb9fe2c7358debc4891feeda8f9f0acfc8dab50a8ec7d48b4a000601b501afc2c6d904000601b501b8f7f9dd71b1c9f708000901b50199af9103000e01b501bbd95d9aff2befcb1dcaeb12e6d70bfbc311000701b501dae502000801b501cb01001a01b501bc0102000011b702000ecf2af10986139aed8a82b708ddd4bede9906b3cf83abbd02f4c6ea9fb301dfc48cc685758ba5869b359cb3dff51ff7b8d3930ad2bdc6b10a91aad68f46000701b201b8f28503000701b201aad5b971d0d68b07000901b2019de7dd03000e01b201e3855d9aff2bfbcf1dcaeb12ebeb0bfee711000801b201a101000801b201cf01001a01b201b601000602e701d12af30986139dbdc1b8e908deedb582c706b4bf95e8a302f4f9e780ed01dfe2d7b3db759ba7d88535a3d7edeb1ffbe7f58d0ad3f7fcaf0a92dc97913c000601b501b0f487db04000701b501c483a771e09c9507000901b501a0848303000d01b5018ff6db5d9aff2c81d11dcaeb12eeb50c80b912000801b501bf01000801b501d101001a01b501b30101000011af02000ed52af7098613a2deb0a5cd08e19fa1cba306b69fbae1ef02f5dfe0c3e101e09fed8f8775bbacfbd935b2a089d72084c6b9810ad6ece8ab0a95bf999546000601b201b1eab38704000601b201b9f6df8371ffa8a908000901b201a4bccf03000e01b2019e875d9aff2c8dd51dcaeb12f3c90c83dd11000701b201dbfb02000801b201d501001a01b201ae01020000000ed72af9098613a5aee7dbff08e2b897efd106b78fcd9ed502f692dda59b01e0beb7fcdd75cbafcdc335b9c497cd2088f5dafb0ad8a79ea90a96f0da9743000601b201b2a5c8dd04000601b201ba908cf1728eeeb308000901b201a6d8f503000d01b20190b1dd5d9aff2c93d71dcaeb12f6930c85af12000701b201dc9902000801b201d701001a01b201ab01000601b201e12b83098613b2c0fcebf908e8b4e7a5b706bbc0a9ced302f891cd8cbd01e1d7aea18b769bbce6d535ddf8dd9b209ee284dd0adfcbac9f0a9de89fa13c000601b201b4cdb58b04000601b201bb8ef29757a98acf08000901b201b1e6b303000d01b20191948b5d9aff2cb1e11dcaeb13838508f0ad12001101b201e101001a01b2019d01000601b201ed2b8f098613c2a3c9b2a508efcaacffcb06c0e198bbb702fac3b9d59901e38eefb38f76fbccd1d13689d1b0df20b8fdd0b90ae8a9f0930aa691a5ad3c000601b201b7b0b78f04000701b201a785ab57f08b8307000901b201bf90970881a8f507000a01b2018a8f5d9aff2cd5ed1dcaeb1392c108f7c911001101b201ed01001a01b2018d01000501b2010ef32b95098613ca94efd5bb08f3958fecd506c3b1cff1e902fbdcaff9c701e3eacffc9177abd4c78f369fbddac120c68bb6a70aecd9928d0aaaa5e8b306c98ac7fd03b8e1f8910298ae97ff01bcf38ef55893cb9d38899eb319beb0dd10c5e5890881e3f703d286fb0297d0fd0192c5915d9aff2ce7f31dcaeb139a9f08fb9705f5af02d8a101cec76c9931971dc1210ef309eb09bd0983038101e701a5694d372321150f0b07050301131185010101af00410101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block39 (.nil))
      29 2188 0xd8329a509861cc3a1c2bafd118ee0f4d6cb07e3e69de1c505daa0a6f29902cbf7b4cb9701c794b993c168a997ebdf2fb5d0d3f11cb9e3cbf709bdf6c3fd0983f0eec308d9d38fa50381a5cfc102f39bdab753000601bb018aa1a903001a01bb018cc15d9aff27968308000701bb01d7bb02001101bb018301001a01bb01b30101000014af02000d8529a709861cc7d29eeafb1191b1ac8cfd07e4ff9485f305db90b9aeff02ccaab1acd101c7b384819768b99abdc92fbcf4e1e71cbe92edf109bfb0f9fb0985a2afc508dafe92930381e0e59702f3d4dbb15b000501f601699ab2ef04001901f60180a0975d9aff279c8509000701f601d98d02001101f6018501001901f60114ae01020000060c24132a05010c0c1b0c0a0c0000000c0d23122802060b080512060c04080110270007140107011c1003017d13301101070c0d000a11f3010d9d29bf09861cfc9af3aae311b0f6c599d507f3aa9fba9b05e5d29788c702d18e8abe8901caa286a59f69f9ba93c13094a688ef1cf2ca85a909d0ee81e30995f4bbdd08eb82b4bb0387a6e99f02f980e6e952000601bf01dc85b703001a01bf018c9f5d9aff27e49d08000701bf01ece502001101bf019d01001a01bf01f5010100000107008113ed02000da129c309861d84fcac8adf11b697b486b907f5dc8c82f705e7b2bc829302d1f48480fd01cadf9c80cb6a99bfb79530a2eea4db1cfba8c99d09d3e2eddf0998d7bde108edd8ba9703889d94cb02f9f2e8dd01a89bdb996afca8c36800090bee01a5b6eb03000e01bb01b3cb5d9aff27f0a108000701bb01f08902001101bb01a101001a01bb01ec01000501bb01e902000da329c509861d89ad88badd11b8e7ebbceb07f6f582a7a505e8a2cebef902d2a780e2b701cafde6eea16aa9c288ff30aa92b2d11cffd7eb9709d59da3dd099a88fee308ef83bd850388d8aaa102faabe9d701a8a5edc56b8cba89388ccf9762000501bb01a6acef03000d01bb0182c7a15d9aff27f6a309000701bb01f1db02001101bb01a301001a01bb01e801000501bb01d302000dad29cf09861d9fa0d6aad311c5fa80cce507fcf1d1dd8b05ecd3aaeef702d4a5f0c9d901cc96dd92cf6af9cfa29130cec6f89f1d95c494f909dcc1b1d309a180c3ed08f5dacbab038b8096cf02fcc8eeb901a9a4d2eb6bdd91e738b6f0f962000501bb01b1f0a103000d01bb0183a9cf5d9aff2894ad09000601bb010af9f503001101bb01ad01001a01bb01d201000501bb01b902000db929db09861db9c580cac711d5dccd939108848797b79f05f1f499dbdb02d6d7dd92b501cdce9ea4d36bd9df8d8d30fa9fcbe31dafdfe0d509e59ff5c709a9a9c9f908fddcdcbf038de398d302ff9ef49501aabce5ff6cbdfb8b38e9ccd562000501bb01bfdadd03000e01bb019fd35d9aff28b8b908000701bb0183e102001101bb01b901001a01bb01b801000501bb01b502000dbb29dd09861dbdf5dcfac511d8ad84c9c30885a08ddbcd05f2e4ac98c102d78ad9f3ef01cdece992a96be9e1def73181c3d9d91db48f82cf09e6daabc509aadb8afb08ff87dfad038e9eaea902ffd7f58f01aad693ed6cce8cd138f286cf62000501bb01c281e703000d01bb0184b3a95d9aff28bebb09000701bb0185b302001101bb01bb01001a01bb01b401000501bb01a102000dc529e709861dd3e9aaeabb11e5bf99d9bd088b9cdd91b305f79588c8bf02d989c9db9101cf85dfb6d76cb9eef88931a5f89fa71dc9fbacb109edfeb9bb09b1d2d0850985deedd30390c69ad70381f4f9f101abd4f9936d9ee4af399ca8b162000501bb01cdc59903000e01bb0195d75d9aff28dcc508000701bb018dcd02001101bb01c501001a01bb01a001020000139102000dcd29ef09861de5ac9caab311f080f7b385089080b6a2eb05fad5d2bbd702dad5bce0f901d0808aedaf6cf9f9bfb131c388d6ff1ddbb8b49909f3e891b309b798d48d098b8af98b0392b2f1af0383d8fdd901acbab0cb6ddfaac739be909968000501d101d6e1c103000d01d10185e4af5d9aff28f4cd09000701d101949502001101d101cd01001a01d101900102000015070719121e0a1c0406240507010e14000704c201138502000dd329f509861df2beb1baad11f7f29dd69b0893cb998ff505fda689f28902dbeeb385a701d0dbebb6b16daa81b4ef31d8f580e11de8c69a8709f897b3ad09bbad9793098f8c81d50393e4b2b103858480c701ad86ba956e8fdf9939d7be8763000501bb01ddd6df03000e01bb019fb15d9aff2986d308000701bb01998b02001101bb01d301001901bb0113840102000012f902000dd929fb09861dffd0c6caa711ffe3c3f9b1089795fbfcff05fff6c1a8bb02dd87a9a9d501d1b7cbffb36dda89aaad31eee1aac31df5d3fff509fcc6d5a709bfc1da9909938d8a9f039595f3b30386af83b501add2c3df6ec093eb65000901b801e4cbfd03000d01b80186dab35d9aff2998d909000701b8019e8102001101b801d901001a01b801f80100050387010ddf2a8109861e8ce2dbdaa11287d4ea9cc7089ae0deea890682c6f8deed02dea09fce8301d293acc8b56e8a919feb3284cdd4a51e82e1e5e30a80f5f7a109c3d69d9f09978e92e90396c7b4b50387da86a301ae9ecda96ef0c8bd38899eb319beb0dd0febc19b67000d01cf018795b55d9aff29aadf1dcaeb11e08d0ba2f705f5af02d8a101cec71b000801cf01df01001a01cf01ed0101000012011101361503261d0201030c12000701c00112cd02000df12a9309861eb4999b8a8f129fa8dd868908a5c187b1a7068ab89f828302e1eb82bb8d01d4a6cea3bb6f9aa980a532c692d1cb1eaa8b97ad0a8e83dd8f09d093e6b109a391acc7039adbf7bb038bdb8eed01b082ea877081e6b338c3efeb19beb0dd1080a0f50881a8f503d286fb0297d0fd0188c6bb5d9aff29e0f11dcaeb11f2d50bb1d905fbc702d8a101d09f6c9931971dc1220df109eb09bd0983038101e701a5694d372321150f0b070503011312cc010201b900330101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block40 (.nil))
      26 2051 0xcaf28d109861b8ba39adbd110a0aedcea970bcdfce6f0b507b1cfb5eab905b5ba9ef8dd02bb9abcce9301bd8ff195a56388a8fefb2d83e48b951b82a2b9f30980e0e8d108c9d1c3ef08a1c4979902edf0c1a502e0c1b2b301dbc3c0e35e000901e90185f8f903000901e901e09bb90297d0fd79d2a56fcc8d2599af1dcaeb16a8e916000701e901988f02000b01e901af01001901e901169f01010000040c0602100c2c170712180302070b0210000000140a18170116160301181b09020b28000c01e901bd28df09861ba9f8a1abc310b2e1e0e6f50bdb8efc80af07b9fdf1e8fb05bbcba0a2a702bdffa5f8a901bee5fd94ff63f8bbbbe12db6e0eccf1ba0eda7c9098af9e2c308d3ac8afd08aaf1ab9b02f18ed8ff02e3d0b98901ddbc82995c000901e901aa9cbb03000901e901e5cb020005088a017adbff70cab725c3bd1dcaeb16c28b0f000701e9019bdd02000b01e901bd01001a01e901f301010000011201051701131a0219110a130101011000000010030715080769130503181e100327000c03a401c128e309861bb2d9da8bbf10b882cfd3d90bdeefcb979b07bcafdeb1d705bdabc59bf302bee59fbb9d01bfa392f0ab6498c0dfb52dc5a988bb1ba9cbebbd098deecebf08d68f8d8108adc7b0f702f28584ab02e4c2bafd01de8382cd5c000901bd01b4cb9703000901bd01e790d703000501bd0183ab70eec325cfc11dcaeb16c9a70e000701bd019ce102000b01bd01c101001a01bd01e701000603a401c728e909861bbfebef9bb910bff3f5f6ef0be4c0c1f9bd07bffac19ee105bffbfcd2a502bffe95dfcb01bffef3b9ad64c8c8d4f32ddb95b29d1bb6d9d1ab09929df0b908daa3d08708b1c8b9c102f3b6c5ad02e5edbdeb01deedc39b5c000901e701c491a103000901e701e9b7e103000501e701bead71a4d525e1c71dcaeb16d4910e000801e701a701000b01e701c701001a01e701d501010000290f12160810070118030d02061200051201090513121e131607150306080a010e0f000a0c8d010cc928eb09861bc49ccbcbb710c2c4adada10be6b0e9c4f307c193b7c38f05c0ec8f8f8b02c0b192c18501c09dbea78364d8cba6dd2de2b9c0931bbb88f3a50993d8a6b708dbd5918908b2f3bcaf02f3f1db8302e6a6bee501df9183b55d000901bd01c9a8cf03000901bd01ea9a8f03000501bd01d28371b6db25e7c91dcaeb16d7df0e000701bd019ee902000b01bd01c901001a01bd01cf01010000000ccd28ef09861bccfe84abb310c7e59c9a850bea91b8dbdf07c3c5a48beb05c2ccb488d702c1978c83f901c0dad482af64f8d0cab12df181dbff1bc3e7b7990996cd92b308deb8938d08b5c9c28b02f4e886af02e798c0d901dfd883e97893e5db38899eb320d3d7ab6f000801c00104ebdeeb0297d0fd7bf9af71dae725f3cd1dcaeb16defb17000701bd019fed02000901bd01230ccd03001a01bd01c30101000015b302000cd328f509861bda9099bbad10cfd6c2bd9b0befe2afbe8107c79086f8f505c59cebbf8902c2b082a8a701c1b6b4cbb165a8d8bfef2e86ee85e11bd0f59d87099afcb4ad08e2ccd69308b9cacad502f699c7b102e8c3c3c701d8a8c2916686fc996a000501bd01f3c0a703001101bd01b4b155c1b72685d316e9e50b000801bd01b301000b01bd01d301001a01bd01b20102000015ad02000cd528f709861bdec0f5ebab10d2a6f9f3cd0bf1d2d789b707c8a8fd9da305c68cfdfbef02c2e2ff89e101c1d4ffb98765b8db91d92e8e9293d71bd5a4bf81099cb6eaab08e3fe979508baf5cdc302f6d4dd8702e8fcc4c101d8cadca766978ddf38899eb31ef8b1e172001001ba017cc88755c1b7268bd516edb30c000701ba01a1f502000b01ba01d501001a01ba01ac010006038b01db28fd09861bebd38afba510da98a096e30bf7a3cdebd907cbf3e08aad05c8ddb5b2a102c3fbf5ae8f01c2b0e0828965e8e387972ea3febdb91be2b2a4ef09a0e68ca508e892da9b08bef6d68d02f8869e8902eaa7c7af01d9b1aae966c7c2b160000501d10187868f03001101d101838955c1b7269ddb16f89d0b000701d101a3bb02000b01d101db01001a01d1019b0101000002010d421002010f082f01020c120007038a01158102000ce5298709861c81c6d8eb9b10e7aab5a6dd0c80d593e4e707d1f0afc09305cd8e91e29f02c5fae595b101c3c9d6a6b766b8f0a0a92ec8b383871bf89eced109a88a9a9b08ef8a9fa508c5cde4b302faae8ab702ecc4cc9101dadcadd767989a8f65000501b4019fbdb103001001b4017de5b755c1b726bbe5178aa30c9bd105f5af03a68515000b01b701e501001901b70115800200050387010cf9299b09861cadadf4cb871181cedfc6d107dde9ceabdf05d5efcac29b02c9f8c4e3f501c5fbc2ef9367d98ad2cd2f919c8ea31ca3f7a29509b6d2b68708fcf9a9b908d2fc80ff02fefde39302f0fed5d501ddb2b3b368b9c9cb38899eb31fd0abf563001101d001aa935d9aff26f7f908000701d001cfa102001101d001f901001a01d001cb010100001410082a0a0e05181b020c0305010e14000701bf0114bd02000cff29a109861cbac089db811189c085e9e707e1b4b198e905d8c081f8cd02cb91bb88a301c6d7a3b895688992c88b2fa788b8851cb185888309bb81d88109818decbf08d6fd89c90380afa49502f2a9d8c301a89bdb9968e9fe9d38899eb319beb0dd0fa5b6eb0881a8f503d286fb0297d0fd7fe5955d9aff2789ff1dcaeb11e08d0ad49705f5af02d8a101cec76c9931971dc1220cff09eb09bd0983038101e701a5694d372321150f0b070503011314bc010201b8002d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block41 (.nil))
      26 2347 0xa0f050c0c080c0418163202020c050410000606dc010b0c0104022709043d05012d02030e000a10c80118df0200040006028d0119d3a4f2fca50fb1fcc4fde30aff8fe890d906ffb8cdf3ad0590d496ffa103d585a2daf324000601e9010299b6aeb6c506000601e3017ff5e6c7ab05000501de013bd98ddd8305001901d9010503b0010a01d4010503b0010501cf0101c8a49fe901a89bdb990194be83cd018f87cdcb7893e5db5ebedfb15b84ebc720003901b3012f0bdb03001a039401de010d0417030d0e0204050202030603171110054cf9eed8f4ef0bdb27fd098602aabdc4d18f01b38ba997895de7ba92972ad1f7c2b919cae1a7ef08c3cb8da5088fb2999b07e9b59f8d02dabbb38902cde78aaf01cff0b89f5ebedfb15d000501e101bfcabb03000901e101bff8ad0297d0fd73988969d691239cdb1dcaeb15919d16000701e10199f102000501e1013ac71dc11e0bdb07001a02ff01af0104000018ab020009000601e30119edc99d9c990fc1df91c48f0b8ab1d5d59d0786ce93cdc10595f585ec8503d8e5f1f1df02acefb199eb029bd6ddf7b930000601b3010180f8f0c1f706000501ad013c96a3b8af05001901a80106c98ac7fd05000a01a3010298ae97ff050042019e012901001b019e0118aa010c97024dc8dbd7d4cb0be72889098601b4c2eaa98d5ec7c9fd932afdd095fd19e4fcf3cb08cca9d1990897db9fa707f1b7b0a102dd9eb58d02d0bd908b01d1c5b9bb4500090be001dfedc703000901f101c4c6c10297d0fd748e8d6ac2b523c0e71dcaeb15a6f116000701f1019d9502000601f101831dc11d0be706001901f1010c95010400000f02021e16021d0526180c0305020201101700090a800117f902000bf3289509861a87edc7bc8d0fd1c1de8abb0b95d3c399e1078de3d9a7d5059b95f4d8e903dcc6c188cb02afa19de2c7029df78db8ad01b5faabbb910181fbfabcc35fa7d9e88f3cd3b993db2ba9a8e9c119ff98bfa708d588958d08a084a5b307f9b9c1b502e081b79102d39395e701d39abad778000901ec018090d303000901ec01c994d503000501ec0184916baed923e4f31dcaeb15bcc50e000701ec01a0b902000601ec01bf1dc1270bf306001a01ec01f8010c87020d040304040b0120050402020c061109060212050bfb0205000017d902000bfb289d09861a99b0b8fc850fdc83bbe4830b9d94e1c7b90792c7b2b98d059ed6becc8103df86f5ed9302b0ed90e8af029fb7ad8ea501b6f4d6f1e90182d3abe3cb5fe7e4afb72bc6b9a1991a90d5c78f08daf1ed8508a5caa9bb07fee5cced02e1ee8de902d4f799cf01d4a8bbbf0192000901cc0195d2db03000901cc01cc9e8d0297d0fd75d2e96bf6f123fcfb1dcaeb15cafd16000701cc01a2d102000501cc013be71dc1260bfb07001a01cc01d801000501cc01ab02000c8728a909861ab3d4e39bf90febe688aaaf0ba8b6cf8bfd0799dcf893a105a3f7adb8e503e2e7c583ff02b39efdb18b02a1d7dccf9901b8ac9883ed60c7f49ab32bf291f4dd1aaaf192eb08e3d0b0f908adf3afc70886e7de8102e4d18fed02d7cd9fab01d5fdbcdb6c000901cc01b5f5e703000901cc01d0eca10297d0fd76c8ed6ce39524a1871dcaeb15e0d116000701cc01a5f502000601cc01a31dc1250c8706001a01cc01aa01020000179502000c8d28af09861ac0e6f8abf30ff3d7aecdc50bae87c5ee9f079da7db80ab05a6c7e4ef9703e4d7eccfb502b4b7f3d5b902a2e7f4afd301b987f8ccef60f7fc8ff12c87fe9ebf1ab7fef8d908e7ffd2f308b287f2cd088ae8e6cb02e682d0ef02d8f8a29901d6e7fda972000901c701c687ad03000901c701d393ab03000501c70183ef6d99a724b38d1dcaeb15ebbb0e000701c701a7c702000601c701c11dc1250c8d06001a01c701940102000001070081000c9128b309861ac9c8b18bef0ff8f89dbaa90bb1e895858b079fd9c7c98705a8a889e8e303e5f88781d902b59ded98ad01b9c58ea89b619881b3c52c96c6baab1ac0ddbccd08eaf4beef08b4eaf4d1088dbeeca702e6f8fc9b02d9eaa48d01d7aefddd6d000901c601d0e8b103000901c601d4d88703000501c601ab9b6dbdb324bf911dcaeb15f2d70e000701c601a8d302000601c601d51dc1240c9106001901c60117850101000016f102000c9728b909861ad6dac69be91080e9c3ddbf0bb7b98be7ad07a3a4aab69105aaf8c19f9503e7e8aecd8f02b6b6e3bcdb01baa0eef19d61c889a9832cacb2e48d1acdeba2bb08efa3e0e908b8ffb7d70891bff4f102e8aabd9d02db95a6fb01d899beab6d000801de0120e0f9f704000901de01d6ff910297d0fd77e69d6df3c524d1971dcaeb15fdc116000701de01aaa502000501de013cf31dc1240c9707001a01de01f0010200001e0618111d021305180f021c03010e000016000803cb01d502000c9f28c109861ae89db7dbe1108baba1b7870bbefaaa958507a88883c7c905aeb98b92ad03eaa8e3b1d702b882d6c2c301bb9b9aa7f5628893f0ab2cc9c39be51adfa8aaa308f58db8e108bec5bbdf0896ec80a902ea9793f502dcf9aae301d9a7bf9366000901ed01dcbe8903000901ed01da88c903000501ed01b4f56ebbdd24e99f1dcaeb168bf90e000701ed0193ff02000b01ed019f01001a01ed01d4010200001a1020030118080b041918030d0305011000000001010629012b0517190f06040c26000a03a2010ca328c509861af0fef0bbdd1090cc90a3eb0bc2daf9abf107aab9f090a505b099b08bf903ebc8fde3fb02b8e8d085b701bbd8b083a162a89993ff2cd88bb7d11ae886ee9708f882a4dd08c1a8bde30899c2868502eb8dbfa102ddebacd701d9eebfc763000901d801e6ece503000901d801dbcda50297d0fd78dca16edfe924f5a31dcaeb16939516000701d801958302000901d801240ca303001a01d801c7010100001112100912060c1d06190b0d02030e061016000701c50116ad02000cab28cd09861b82c1e1fbd5109b8dedfdb30bca9c97d9c907af9dc9a1dd05b3d9f9ff9102bab4c38b9f01bcd2dbb9f962e8a3dba72cf59befa91af9c3f5ff08fdebfcd508c6eec1eb089eee91bd02ecfa95f902dfcfb0bf01dafcc0af7893e5db38899eb31ffbca9d0fa5b6eb0881a8f504ded6dd0297d0fd79aaf96fa881258dab1dcaeb16a1cd0c9bd105f5af03978b01cec76c9931971dc1230cab09eb09bd0983038101e701a5694d372321150f0b070503011316ac010201be002d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block42 (.nil))
      20 3188 0x1000601d30118cfef9fdce10ee38fc69e870ac6e6c4ba8512000c01c10103c2a296e8d706000601bb01028e94c0f28106000601b5017ae6b4e2af05000501b00139a7a194a705006001ab012601001b01ab011b8f010dcd0249efcddf96a30b9f27c1098606dbccf1b0c904f6afecdfad029ec4a5e5c301abf5e3bcf55a86eafbab28f7bca0e518c7d7ada30897f2b9e107e5e4fadf02cccca8f502c0b8ede301c7c7b29352000501d101c2bbb11e9e9aff129290990993f4c104a8f1c902bfcea96ec9f56ac4e321e89f1dcaeb14a4f926000701d10189bd02000601d1019b1dc11f0b9f06001a02fc01c7010300001ae3020009000601d30118e1b2919cd90eedd1a3f7cf0acea7e2e7dd12000c01c10103c4e2cbcd9f06000601bb01028fd4e0c7f906000601b5017bbde689b705000501b00139d084fbef05006001ab01260ba703001a039601e2010db9024aa496b3d68b0ba727c9098606e0b0cac28104f9f0b6d2c502a09098ebab01acf08ef3cd5ac6f5c2d32994ccd8bd18d994b58b089ddc91d907ebaafee702ceb8ffcd02c29cf1cb01c8d5b2fb7893e5db42f1e6a91eb3dd87129f84d1099ab6b904abfb8102c1b1e16f98cd6b90cb2280a71dcaeb14b3b17c000701eb018bd502000601eb01c31dc11f0ba706001a039601b1010400004404051102182d03110718020a05070110000018000806c801cd020003000601d30118ea93c9fcd50ef2f292e4b30ad288b1fec912000c01c10103c682e5ffc306000601bb010290b4f0b2f506000601b5017be9bedcfb05000501b00139e4b6efd305006001ab01260bab03001a03b801cc010dad024abebaddf5ff0bab27cd098606e2e2b78add04fbd0dbcc9102a0f692ae9f01adada4cef95ae6fae6a729a394f4a918e1f2f8ff08a0d0fdd507ee8e80eb02cfafaaf902c38ef3bf01c99cb3af51000503b80189bbe51ebebe8b12a5beed099dd7b504adbfdd02c2a3bd6fbff96bb6bf228cab1dcaeb14bacd260007028d018ce1020006028d01d71dc11f0bab06001a03b801a6010400000006000602920118eec4a6acd30ef5c2ca9ae50ad3f8d9c9ff12000c02800103c6d2f398d506000601fa010290e4f8a8b306000601f4017bffab86dd05000501ef0139eecfe9c505001401ea0107cad7ddab0500050a94010a01e001050a94010501db0101c291c5ef0500060d99018ff6e4eb018ad5d6bd7893e5db5bcbcbe7589f9fe14cbb92974395a6c340db97a538899eb32ffcf6f92e9cc7bf2d003501ab01340bad03001a039001c1010da1024acbccf385f90bad27cf098606e3fbadaf8b04fcc0ee88f702a1a98f8fd901adcbefbccf5af6fdb89129aab9829f18e6a29af908a28bb3d307efbfc1ed02cfeac0cf02c3c7f4b901c9bff3c951000501e50195a6c31ec3eecd12a8dbfb099fa7f304aea28b02c2dcab6fd3cf6bc9b92292ad1dcaeb14be9b26000701e5018da702000601e501e11dc11f0bad06001a038a01a0010300002413181705060c0224010b01110008039e011aa1020004000601d30118fbd6bbbccd0efdb3f0bdfb0ad9c9d0aca106e7c6909c9518000601bb0103c8c39ae48b06000601b5010291f59088ed06000601af017cc0f0848305000501aa013a8d9ad79b05006001a5012601001b01a5011aa0010d9d024af383b2b5e70bb327d5098604ff91a5bfa902a2c285b48701aea7d085d15ba785adcf29c0a5ac8118f3b080e708a6bad5cd07f3d484f302d19c81d102c4f2f7a701caaab4974c000501fb01b8e6dd1ed4809312b2b3a509d1a0fb0f000501fb01c486f5708ed16c82a722a4b31dcaeb14c98512000701fb018ef902000501fb0138ff1dc11e0bb307001901fb010d9001040000121008060b0f10290f0a180d0b010e1500051201040b10031e4001011a0a030a0c000a09ef0119e3020004000601d3011995fae5dcc10f8d96bd84a70ae4ebbdf0e506eedbd5f6a918000601bb0103cca3e9faf706000601b501029495bfc9e106000601af017dc3f9fecf05000501aa013acab0b2c705006001a501260bbf03001a03b401e2010cf9024bc1f0b195c30bbf27e109860584b294ac8d02a4f3f1fce301afdf9197d55c879598cb29ebfdffc5198dcbccc308af9999c107fbfd8aff02d3ff83d502c7c8fd8301cbffb5b37893e5db43ffe7911ef4a39f12c5e1f909dbb3a75f0005028f01c6dc897184d56cf48322c8bf1dcaeb14ded9120007028f01929d020006028f01bb1dc11e0bbf06001a03b401f10104000013011a02181018050313031a020c0407150006160112020802140d0f1830180408070104011011000c10a4010601e20119abeeb3ccb70f9aa8d294a10aee9d83e9f306f4d8a5ac8f18000601ca0103cfb4abf8d106000601c401029685e7959706000601be017eb197cfb905000501b9013afdad948105001401b40107ddb285af0500050385010a01aa01050385014201a501290bc903001a039d01b1010cdb024c83cb9ae5a50bc927eb09860588e2f0dc8b02a6f2e1e48501b0f887bc835cd7a2b1dd2a90b2c59319a3b7f6a508b6bda7b70882f4d08902d6a6f08302c9e681e501cdb0f6b54b0005039d01bafce71f8f95e912d5f3bf09e3eda10f000501f801c8f8af71e7836dd2e522e6c91dcaeb14f0df12000701f80194fb02000601f801ed1dc11e0bc906001a039d01d80103000019a9020009000601fa0119b09f8ffcb50f9cf989cad30af08dabb5a906f5f19bd0bd18000601e20103d084b991e306000601dc010296b5ef8ad506000601d6017ec783f99b05000501d1013b87c68df305001401cc0107dedd889d05000503c2010a01c2010506bf010501bd0101c692ceb905000606bf0192f394dd018dc493bb7893e5db5dbdd38111003901a5012e0bcb03001a03a501a8010cd5024c90ddaff59f0bcb27ed09860589d38398f102a7a5dec5bf01b196d2a9d95ce7a583c72a97d6d38919a7e7989f08b7f7ddb50884a6918b02d6e285d902ca9f82df01cdd4b6cf4b0005028001c6e7c51f94c6ab12d990cd09e5c5d30f0005028001c9b19d71fad96de5df22eccb1dcaeb14f4ad12000702800195c102000502800139f71dc11e0bcb07001a03a501d40104000002040c381304012e0f06010301010e000000010e221813021108140b070d0c24000a09db010601dd0119b980c8dcb10fa299f8b7b70af3edfacc9506f8a388999918000601c50103d1a4d3c48706000601bf01029795fef5d106000601b9017ef2dcccdf05000501b4013b9bf881d705001401af0107e1b38df905000502fd014c01a501280bcf03001a03960195010ccd024cab81da95930bcf27f10986058bb3a892bd02a88bd888b301b1d3e885855d87aaa79b2aa69eeef519b0c5dc9308baecc9b1088789938f02d7d8b18502cb9184d301ce9bb7834b000501f101debd811f9fa7af12dfcae909e8f6b70f000601f101a2f972a2856e8bd322f8cf1dcaeb14fbc911000701f10196cd02000601f1018b1dc11e0bcf06001a039601ca0100050396010601f60119bdb1a58caf0fa4eaafede90af5dea297cb06f9bbfebdc718000601de0103d1f4e0dd9906000601d8010297c686eb8f06000601d2017f88c8f6c105000501cd013ba690fbc905001401c80107e2de90e70500050396010a01be01050396010501b90101c6f99cfb050007039601bf9ea7018e8db9a108003d01a5012d01001b01a501198b010cc7024cb893efa58d0bd127f30986058ca3bacfa302a8bed4e9ed01b1f2b2f2db5d97acf9852aadc2fceb19b4f4fe8d08bca6ffaf0888bad49102d893c6db02cbca85cd01cebef79d7893e5db44eaa7df1fa4d7f112e2e7f709eacee9058cbcf902cadbe772b5db6e9ecd22fed11dcaeb14ff97770007029d019793020006029d01951dc11e0bd106001a03c101c501000503c1010602a20119c692ddecab0faa8b9edacd0af9bef1aeb706fbedeb86a3058e83dfc8ef03d394fb8fbd24000601fe010298a696d68b06000601f8017fb4a1ca8505000501f3013bbac2efad05001901ee0106c98ac7fd05000a01e9010298ae97ff05000501e40101c7bdd1a701a89bdb990193f1fa83018ebea7e57893e5db5e8eaadf5ad699a94cbb92974581fd9b42bf9b8d38899eb331a5fe812fbfb7f72886ccc91fafb8f51e9cdde31dc9fee71cbfd4e14c003101a4013801001b01a40118f9010cbd024cd2b899c5810bd527f7098602a9a4ceace101b2afc8ce875db7b29cd92abc8b98d719bdd3c28108bf9bebab088b9dd69507e5b496c302d989f28702ccbc87c101cf85f7d15e8eaadf38899eb31fafb8f50fa5b6eb0881a8f504bdd1a30297d0fd72dd87699fff238ad51dcaeb1586b30c9bd105f5af03989f01cec76c993aa91dc11e0bd509eb09bd0983038101e701a5694d372321150f0b07050301130cbc010301a800250101000100
      (by decide) ⟨719, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block43 (.nil))
      18 2219 0x15090419130618180513140c04010b0f00090e85011e970200040006029f0117d0eaa8ed9b0600060299010a90adc8aee706000c02930103b08f988fcd060006028d010283a2dba2fb06000602870175ecefa79505000502820136ffcdc5bd05001401fd01079acaf6b305000503e8010a01f3010503e8010501ee0101b8c297d705000607a40188e5f1f30183e690f57893e5db5786d48f53efc4f94cbb92973feba48b3dc0dd9d38899eb32dccd0d12bf7b0a72d003501be013401001b01be011e960106010a0c0e2210080805040106010e0546f2befac7d10ae5278709860e96f2fef4dd06b8fa8b929304dcfbd4fc9f0292fe83dbb101a4fee8d0b756b69eb6a927a4a58d8717c8fcd4d107edd49c9b07bdc99da502bf98b4b702b3c3d29101bfc1eca17893e5db3feba48b1d829c8511b4c48308e4d6bb0492cd9302b2ddb36a8fb7669f9120b9e51dcaeb13bca308eced05f5af02f9cf0199000501fa0135f91dc1200ae507001901fa010f8b010400000403011a3c040302020160480515120516000a03bf011d91020004000601e20117f8a0e89d8906000601dc010aa1a0acd5cd06000c01d60103b5e08ef1ef06000601d0010286d3a2c4a906000601ca0177b1be9f8705000501c50137dbae8ebf05001401c00107a6ce909105000503bc010a01b6010503bc014201b1012901001b01b1011d90010ecb0247e8e2b8d79b0af7279909860eaec6f1de9f06c3dab3d9b104e4ecfb9fb50296c8e6c8bb01a7928aabbd57c6b696e327e5ea8aad17f0a6869b07fae2828907ca86e6b702c3acf7bd02b7c4dadb01c281ae8b7893e5db40d5e4d91db2d0d711d1ca8108f3aae90499c2b102b6dd916bc0bd67c9db20eff71dcaeb13dce10183000602a30102fec503000502a30136d31dc1200af707001a03d401c8010400000713181608100101181a070301080314000506f401110703060e17040b0d01301803090b0210000b06e0010601fa01188e94b68cff06000601f4010aaad1f2cedb06000c01ee0103b8f0d0efc906000601e8010288c3ca8fdf06000601e201789edbeff105000501dd01388eaaeff905001401d80107ada59eb705000503c3010a01ce01050d86010501c90101bca1868b0500060d86018bc8f3f70186bc96d17893e5db58e8c9e311003901b1012e01001b01b1011ccb010ea70248aabda2a6fd0b8127a309860ebbd986ee9906c9d7838f9704e99dd7cfb30298c7d6afdd01a8ab80cfeb5896c3aff5288a9ecffb188692affd0882868fff07d0feabc102c5d4e3eb02b9e1dfbd01c3b2ef8d58000501f50190faaf1dcdc3a111e1dbc708fbbd9f049dae9702b8f9b76ca2eb68a8bd218e811dcaeb13eee726000701f50181a302000601f501851dc1200b8106001901f5010ea501030000110814040130150318040c08020a0b0216000a03a0011bf1020004000601dd0118ace9bcdcf10ece8c8aeaf70ab7e487ded512000c01cb0103bda1ad9fc706000601c501028b9481c69106000601bf0179b7d2949f05000501ba0138d5d9c59705001401b50107b6d2b2b905000509c3014c01ab01280b8f03001a039301f0010dfb024986bcb696d30b8f27b1098606d285bf8dd904efaed8f8fd029bacbfd9f301aa818ccfc55986d5ecdb28bd9bb1b518a4dd9dd3088c9f89f107dad8f2cf02c8f2fbc502bcf0e69301c5abb0c351000501e801e3e5c11df396ef11f8a7a90986f0d104a2ded902bc87b96dacc569ad9321b88f1dcaeb14888926000701e801858d02000601e801cb1dc11f0b8f06001a039301f8010400001d0d1101300e0504010c0b01180216011016000a0395010601d30118b5caf5bced0ed3acf9d7db0abbc4d6f5c112000c01c10103bec1c7d1eb06000601bb01028bf491b18d06000601b50179e3aae7e305000501b00138ea8bb8fb05006001ab01260b9303001a039501d7010005039501a0e0e0b6c70b9327b5098606d4b7abd6b504f18efdf2c9029c92b99ce701aabea2aaf159a6db90af28cbe3cda118adbbe1c7088f93f5ed07ddbbf4d302c9e9a6f102bde2e88701c5f2b0f77893e5db41fbbafd1dfdf7f311fee1c5098a91cd04a4a3b502bcf9956dd3f169d38721c4931dcaeb148fa576000801ea019901000601ea01df1dc11f0b9306001a039501eb010300001404010515031817062b18020606070101021218000a0391010601d30118b9fbd1eceb0ed5fdb18e8d0abdb4fec0f712000c01c10103bf91d4eafd06000601bb01028ca499a6cb06000601b50179f99791c505000501b00138f4a4b2ed05006001ab01260b9503001a03d801cb010df10249adf2f5c6c10b9527b7098606d5d0a1fae304f1ff90afaf029cc5b5fea101aadced98c759b6dde29928d387db9718b1eb83c10890ceabeb07deedb5d502caa4bcc702be9be98101c695f19151000503e30187a5db1e83a8b51281fed3098be28b04a585e302bdb2836de7c769e68121ca951dcaeb1492f326000702ad0186df02000602ad01e91dc11f0b9506001a03e301e50103000015090f013716030e0a26060101030e14000a03d2010602a50118c2dd8acce70edb9e9ffaf10ac195cdd7e312000c02930103c0b1ef9da1060006028d01028d84a991c70600060287017aa4efe5890500050282013988d6a6d105001401fd0107bda9c0df06c98ac7fd0a000a01f3010298ae97ff05000501ee0101bfbbc09301a89bdb99018df99a9f0188e1ade97893e5db5aaa9cab5783e2fd4cbb9297429efb973fe995b138899eb32fa8b3b52dcb8fa32886ccc91e8e89b91d81a0ff44003101b6013601001b01b6011bb3010407100217120302100a13040c0549c8979fe6b50b9927bb098606d8828ec3bf04f3dfb5a8fb029dabafc19501ab9a82f3f359d6e385ed28e1cff78318bac9c7b50893c397e707e1d0b7d902cb9ae7f302bf8deaf501c6dcf1c57893e5db429efb971e8e89b91288b8ef098f838704a6cabf02bea3df6e8ef36a8bf521d6991dcaeb149a8f0c9bd105f5af0387eb01cec76c9937fd1dc11f0b9909eb09bd0983038101e701a5694d372321150f0b07050301130dd9010301ba001d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block44 (.nil))
      19 2203 0x6404060404014915010a0c0217030c01070512000618011402030102140501180e0703090c03300c0d1213000e03f1011201e70109caf28fc89906000c01e1010398fbafedb306000701db01f5b0b6a88505000601d5016fc4c79deb05000501d0013486b2a7c305001401cb0106e9938ccd05000506f5010a01c1010506f5010501bc0101aed0cfa905003d01b7012a01001b01b70123ed0111f902438c9eecf9af0a9b26bd098616aedfcefde50db5d2fc98a3068cdff2d0ed04bcc6a9b2e102849ffbc5cf019c9396f6c951e5bce2d72596ed89f916a7a7ecaf07b7e2cee5078aa1b7db02ae8b92c902a386aeef01b5a0a4df5e000502a801b5b6f51bbb98fb10bd8efd08a8b4c503f695ed02a2a5cd64b7c960e1ef1edb9b1dcaeb12b6dd0c9bd106929f02e5b101d6b76c9933871cb7210a9b3b001a03d901f60103000008020403141b02022e0f092404040302100000002109041a5d0810032e050c0a2500082a0115060401011a010510151e0a0b1b180110110005120109241e541f02022c02020f0b0c0d001013f5010601d30116c983f99dd906000601cd0109d693fd8cdd06000c01c701039cdbff849f06000701c101f7d0e5e8f905000601bb0170c7d198b705000501b60134c3c882ef05006001b101260aa703001a03bc01df0111bd0243db8bebd98b0aa726c909860dc5b5c8decf0693f5b8ab8104c1e7989fc50286d1e88eab019dcad888cd52c5cccdd325c2c5ddbd16c1c3b88b07c0c192d90792cabde702b0ee94cd02a5dcb4cb01b6f5a5fb7893e5db3cfcb7a91bdbbc8710d0bdd108b297b903fae48102a4fae165adcd61d3cb1effa71dcaeb12ccb10c9bd10699bb02e8d501d8b36c9933c31dc1200aa70197001a03bc01af0103000022c90200090006028d0116cdb4d5cdd706000602870109d884a4d89306000c028101039dac8c9db106000701fb01f880eddeb705000601f50170ddbdc29905000501f00134cde0fce105001401eb0106f2c0a0cf05000503d4010a01e1010503d4010501dc0101b0c086c305000603d40182ed928f7e8996f908000503d401a2c5db509d8ecd07000503d40188a2873aead7c107000503d401cf868503003501b101330aa903001a03d401c80111a50243e89e80e9850aa926cb09860dc88680958106958eaecfaf04c2d7aadcab028784e4efe5019de9a2f6a352d5cf9fbd25c9e9ebb316c5f2da8507c1fbc8d70793fbfee902b1a9aaa302a695b5c501b798e69557000503e50188a2871be0ecc910d3dadf08b3e7f703fbc6af02a5b3cf65c1a361e6c51f85a91dcaeb12cfff0c9bd1069ad502e99b01d8dd6c9933cd1dc1200aa93b001a03e501a4010400000a0601040e0f1601192d2707030313000a0a910122870200040006029e0116dac6eaddd106000602980109ddd59bbab506000c029201039f9cb3e8e7060007028c01f99185bef1050006028601719f82bfbf05000502810134ecabeab705001401fc0106f6c1a99905000503cd010a01f2010503cd010501ed0101b1a6d58501a89bdb990183b99bd97ed2bcdf7893e5db53d2faad50cbe0eb4cbb92973dabe2a13b8cf1d738899eb32be8b3f333003501c2013301001b01c2012286010707040a020f01120c0110011002060205021205448fd4c098f30aaf26d109860dcff7a6b8970698d991bcb904c5a7e292dd02889ddb9493019ec583bfa55385d794fb25dfd6959516d380bff307c6aaead1079890c1ef02b2daeba502a7c0b8b301b883a6e37893e5db3dabe2a11bf0fe8f10ddb28908b8d9b103fdedb902a6de9965fca5629fb31f97af1dcaeb12dae90c9bd1069ea302eaed01d9db6c9933eb1dc1200aaf01a9001901e0011183020005039101bd020003000601e20117a5838d8daf06000601dc0109fdcabcbccb06000c01d60103a9ee94949906000701d001ffc28c8c8f05000601ca017492b485c105000501c5013699d482c905001401c001078d9cd9e706c98ac7fd0a000a01b6010298ae97ff05004201b101290ad103001a038701bc010fe10245ef89a7a88d0ad126f309860dfcced4d4e906ad80eca6c704d49a9c9ca3028f80a48ced01a2ccfc87db559684848526dbbc81eb179da4818d07df8c80af07afda939102bac8dbdb02af89c8cd01bcdeea9d7893e5db3ef4f8df1cccb6f11194a0f708d4b1cf048af5c702aea4e768cadb64e1cd1ffdd11dcaeb13989708dcb905f5af02f493018b000601d601951dc1200ad106001a038701de010400001f89020009000601d80117b295a29da906000601d2010a839bb39eed06000c01cc0103abdebbdfcf06000601c6010280d2a3ecc906000601c00174d3f982e705000501bb0136b89ef09f05001401b60107919de2b105004c01b1012701001b01b1011f88010fc9024696bfe6d7fb0ad726f909860e84bffaf7ff06b0cbcf93d104d6ead3d2d50290999ab19b01a3a8dcd0dd55c68bf9c326f1a8abcd17aab1e6fb07e3bba2a907b3eed69702bbfa9cdd02b0b4cbbb01bdc9aaeb58000501ff0198b8f91cdcc8b7119df8a108d9a389048d9cd102afcfb16985dd659abb208fd71dcaeb13a38108e1af05f5af02f5e52f000601ff01b31dc1200ad706001a03b001c40104000004213e1501010218030504020a011300061401050f0219011206092715031a12050e0f000b038b011ed7020004000601d30117bfa7b7ada306000601cd010a88ecaa818f06000c01c70103adcee3ab8506000601c1010281e2bbcd8306000601bb017595be808d05000501b60136d6e9ddf505006001b1012601001b01b1011ed6010fb50246bdf6a687e90add26ff09860e8cb1a19b9506b496b280db04d9bb8b89870291b290d5c901a484bd99df55f693ef81278794d5af17b7bfcce907e7eac4a307b883999d02bdabdddf02b1dfcea901beb3ebb97893e5db3fbbf9931cecd9fd11a7cfcb08de94c3048fc3db02b0f9fb69c0df65d3a920a1dd1dcaeb13adeb08e6a505f5af02f7b701cec76c9935d11dc1200add09eb09bd0983038101e701a5694d372321150f0b07050301130fab010401b5001b0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block45 (.nil))
      18 1946 0x1a0102021b022d19021305240602020310000b03b3011201e20109b4aeb4bf9106000c01dc010391ba91bfdb06000701d601f0efd7a69d05000601d0016dbeb3a8d305000501cb01338c86f0eb05001901c6010503b3010a01c1010506f3014201bc012901001b01bc0126af01139b0241eec4efb9f70a8326a5098615fa96fabdfd0d968de38bcb05feb4e79cc504b284cbd99901ffbca2b4970199a494d2c150a59d8cdf24bfbbe2f115f2f0d4f707a6a5c6fd06f9cfabc306d98eeaa502a8c58ec1029ddaa3b701b1f6a2a750eff8a93ba7b68d1afad2e31096b1d50894eedd03ecf9c5029cfba562cbc15efeb71e93831dcaeb128bb5089cbb0683e702dee901d2bf689f328f1cb7220a8301a3001901f2011397010300000a040302162d051402021814040c07061017000a03be011201dd0109b9ffaba1b306000c01d7010393aab98b9106000701d101f1ffef86d705000601cb016dfff8a5f905000501c60133aad1dec105001901c1010503c0014c01bc01280a8903001a049301d90112f1024295fbaee9e50a8926ab09861687a98fcdf70d9dff89aee10681ffca89cf04b4d5838fcb0280d598d8c50199fff59bc350d5a5829d24d5a88cd315fffebae507aad4e8f706fde3eec906dd8ff2ef02a9f6cfc3029f85a6a501b2e0e2f551a0acfb3bcaf6a71b8ae4a910a088ff0899e09703efa0cf029ea5ef6386c35fb7a51ea5891dcaeb12969f08a1b10687b502e0bb01d3bd689f32ad1cb7220a8901a2001a049301ec0103000009280701032e150320080403011200070bc9010e0a481301042606110902010c0d000c0ee2011202b00109bbefd2ece906000c02aa010393fac6a4a306000702a401f2aff6fc95050006029e016e95e4cfdb05000502990133b4ead8b30500190294010507c6010a028f010507c60105028a0101acbefdf905000507c6017ff0e29d7b9ad9fb7893e5db51b0bec14eb3f3b74cbb92973bd6e18539bfd4d320000507c701d0a0df2988f3a92886ccc91b9094eb1a91a6bd19c9e0b919beb0dd18d291ff1883fadf10a3a68d0fd7978b0fa5b6eb2f002d01bc013c01001b01bc0125bd0112df0242a38dc3f9df0a8b26ad0986168bd9ebfdf50da0cfc0e593068398c0adfd04b5c595ccb102818895b9ff019a9ec0899950e5a7d48724dccc9ac91684addcdf07ac8f9ef506ff95afcb06debaf5dd02aab1e599029fbea79f01b384a38f51b0bec13bd6e1851b9094eb10a3a68d089bb0d503f082fd029ededd639a995fca9f1eab8b1dcaeb1299ed08a3830688cf02e18101d3e7689f32b71cb7220a8b01a3001a03be01de010300001004020218260315220e0809050d0e14000618010403021813051305160215031606080c011212000907b0010703a601ed020003001201d30109c1c0c9cf8b06000c01cd010395eaedefd906000701c701f3c08edccf05000601c1016ed7a9cd8105000501bc0133d3b5c68905006001b701260a9103001a03e001ec0112c30242cac483a9cd0a9126b309861698ec818def0da8c0e788a90686e3a39b8704b895cd82e30282a18bdead019afaa0d29b5195afc9c524f2b8c4ab1691bbc2cd07b0bec0ef0783a9f2d102abe3a69b02a0e9aa8d01b3eee3dd7893e5db3bfaa19f1ba0a6b110acfdb708a0a28f03f2aa8702a089a763d59b60838d1ebd911dcaeb12a4d70c9bd1068c9d02e2d301d4e56c9932d51cb7210a91019d001a03e001b601040000040103010117010f091701181404150807080401141a000a048e01b90200030012028d0109c5a198e5f706000c02870103978b88a1fd060007028101f4a09ec7cb05000601fb016f8382a0c505000501f60133e7e7b9ed05001401f10106e592848306c98ac7fd0a000a01e7010298ae97ff05000501e20101adea80e701a89bdb990180efc7c37c94eea57893e5db5281969f4f81d1e94cbb92973c91f6db39f8d5cd38899eb32afac2c133003501b701330a9503001a03d401b801000503d401e4e8adc9c10a9526b7098616a1cdb9edeb0dade1d5f58d0689958fe3e304b9f5f1fcaf02838785a1a1019bb7b6adc751b5b4ed99258180e097169a9a86c107b3b3aceb07868cf4d502acd9d1c702a1dbac8101b4b5e491570005029d0191f6db1bab87b510b3b7d308a3c38b03f3eee302a0fb8363fcc760a9811ec9951dcaeb12abf30c9bd1068ed102e3df01d5b96c9932e91cb7210a953b001a03d4019c0104000008020402042f050216120611150a1204020112180005140112020215350a13131205010711010e0f00051201061f0329070512171a0c0c010c0d000509010107008104000a039001249f020004001201d30109c791c0b1ad06000c01cd010397db95bb8f06000701c701f4d0a6bd8905000601c1016f98eecaa705000501bc0133f280b3df05006001b7012601001b01b701249e01129d0242f1fac2d9bb0a9726b9098616a5fe969de90db0b28dabbf068aae86889104bae684b9950283ba8282db019bd6819b9d51c5b7bf832588a4ee8d169ec9a8bb07b4ede2e90787beb5d702ad94e79d02a294acfb01b4d9a4ab7893e5db3c9de1b91bb0b7f710b6d4e108a593c903f4d19102a1b3f164909d60bbfb1ecf971dcaeb12afc10c9bd1068feb02e4a501d5e36c9932f31cb7210a9709eb09bd0983038101e701a5694d372321150f0b0705030113128f010401bb00150101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,2,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 214 0x11a1021502010d0f181205011204023c0309011005119f0203000011911d00050601890201000011810700050601e90100050601e70100051c01d3021a09012f120609281809040a010f0006760110d10200050601b70100050601b10100052101a902080e030118181502140203181c0d0701100510a71600052d01a101000506019d01000506019b0100052101970213040110202d1a01090f020a090101021005109502030000108f020100001089020d06100627040826071a0e0308010e050200000ffd020100000ffb02014000430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block47 (.nil))
      35 291 0x138902200418181008110401020e1d110109010101120513851900054d01fd0100050601f10100054701d10217012905061004131d180e0b0c0512cf022e061901541a3a0b02010a010c0512cd2300055701c502201417110812050130030c0306010e0512c30203000012bf1a00050601bb0100053801a702140f09140117041701181511020103010301120512a50210101c2c01120303032f010d04010601100512a30205000012950201000012833900050601f50100051f01dd020c0105321503070b06240c1102060e0511db1400052101c90100052101bf0208101b14051804111b08040c03011401100511bd0203000011b91c00050601b70100050601b10201000011af021b0711311b050c0c171009010c0511ad02031a00450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block48 (.nil))
      35 326 0x15d90200051b01d502010f10190214019113060414010c0502000015c91600052101b70271051a04140f09100401030c0c100819100515b51600051f01b10201000015a102020f0918290610082804030101010e05159f02030000158502382811030d0f180d03090a0515812f00051f01d10100051f01c102110106180f2b0c022716020106030e0514bd0203000014b70201000014b302100901120628110b042e02070a050201100514b13500054601f9020401020119480f013c0c081824180c031501120513f7021a0a1404130510190417120c020404010b01120504000013f1021401190a1408041d0e420a0513ef4100051901ed0204040b0f13311c120213060201010e0513eb1400052b01d70100050601bd0100050601b90201000013a502052701082f010a070717011601020e0513a302030000139502012200430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block49 (.nil))
      36 401 0x19af02010000199b020f0202041022181103030f070f0c020b0104030414050200001993021006021a13052c04120a081a04070e0519910203000018ff0201000018e50201221418110103011006160816010e0518e10208190710031402542418131106070e0518df0205000018b102101004221441190c0b020a0518af7e00051901ff021c0101040a1017150a11191a16010e0517fb1400051901df026e180a10070130041417011701010e0517dd1400051d01b102010000179b021808120c122903300c0b01010c05179902030000178b0203011818780f040511071404020208060601120517893500052101f50201000016db02101a0710082d01020e040614060c0a01100516d71c00053501cd021e06040c08280602110401011918020b04081400054e0116b1021b06011a071001141c17190d01050105100516ad0203000016a50212290d04170111071521050105080e0516a30203000015f90208100404140a0a04183018020a0101030701120502000015ed021e051206194714070b0407010c05026000450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block50 (.nil))
      36 2413 0x229302000aaf26d1098602f3a484c295c701dee2b5f4c0914aa0e7a6eadb46daaab7eee517c8e3bda4f716dac6eaddd10e9288beafe136000701ce01dbadbfbacb0292a0a8bdc501a4c6cbbec35385d794fb2796f3bfd316d380bff307eafdbff707c6aaead102b2daeba502a7c0b8b301b883a6e37893e5db3dabe2a11bf0fe8f10ddb28908b8d9b103fdedb902a6de9965fca5629fb31f97af1dcaeb12dae90c9bd1069ea302eaed01d9db6c9933eb1dc1260aaf79001901ce01229202000501ce01c702000ad126f3098601e4bd8196eaef4c94ab87cea548c29bda989b1896899e888917a5838d8daf0ec0b8deeb9f2e000701ce01eae89fceb50299a3dfe9bb01a8e29ff2bd55968484852897b2a1ad179da4818d0884d6ed8907df8c80af02bac8dbdb02af89c8cd01bcdeea9d7cdb84bd3ef4f8df1cccb6f11194a0f708d4b1cf048af5c702aea4e768cadb64e1cd1ffdd11dcaeb13989708dcb905f5af02f4936d000601ce01951dc1250ad106001a01ce01c6010200001f9302000ad726f9098601e5bdf7efdbe94cbfa7fac9a348eb91c9d49d18a3db98c6df17b295a29da90ec8d0a8aab934000701ce01edc5b88e93029ac2bcb4fd01a9c1bdeccb55c68bf9c328ae88d0db17aab1e6fb08899ba9df07e3bba2a902bbfa9cdd02b0b4cbbb01bdc9aaeb39000501ce0198b8f91cdcc8b7119df8a108d9a389048d9cd102afcfb16985dd659abb208fd71dcaeb13a38108e1af05f5af02f5e52f000601ce01b31dc1250ad706001901ce011f9202000501ce01e102000add26ff098601e6beeec8cce34ceaa4edc4a1499487b9909f18b1ad9385b517bfa7b7ada30ed0e7f1e9d32e000701ce01f0a2d0cdf1029be19980bf01aaa0dbe6d955f693ef8128c4df808917b7bfcce9088ddfe6b507e7eac4a302bdabdddf02b1dfcea901beb3ebb939000501ce01bbf9931cecd9fd11a7cfcb08de94c3048fc3db02b0f9fb69c0df65d3a920a1dd1dcaeb13adeb08e6a505f5af02f7b72f000601ce01d11dc1250add06001a01ce01e0010200001ea102000ae52787098601e7eae294b8db4da3cbb1bdc949cacfa38af718c3c58bd8fd17d0eaa8ed9b0edbdcd3e8cb34000701cb01f3f49bf899029db4e9e59701ab9fd989c156b69eb6a928e2fce9f117c8fcd4d10893e5e1fd07edd49c9b02bf98b4b702b3c3d29101bfc1eca17cdb84bd3feba48b1d829c8511b4c48308e4d6bb0492cd9302b2ddb36a8fb7669f9120b9e51dcaeb13bca308eced05f5af02f9cf6d000501cb0135f91dc1250ae507001901cb011ea002000504e7010af72799098601eaedc69f8bc94ea4c28aaec34ac5b0f1befd18ecbafb94ff17f8a0e89d890ef4a3b0a6992b000601ce0104fc8be5b7b302a190ffc7dd01adbdb2f7eb57c6b696e329a6fff7fb17f0a6869b08a1b397ff07fae2828902c3acf7bd02b7c4dadb01c281ae8b7cdb84bd40d5e4d91db2d0d711d1ca8108f3aae90499c2b102b6dd916bc0bd67c9db20eff71dcaeb13dce165000601ce0102fec503000501ce0136d31dc1250af707001901ce011d99010100001cd502000b8127a3098601ecc4b6ddf2bf4eec929fa6954b89cad5f8ab198398f1fdb9188e94b68cff0f81f5aae4ef35000701ce0180d1e3cca502a399c4c5cb01aedc8fc3ad5896c3aff529cce59c9d188692affd08a8fad2b90882868fff02c5d4e3eb02b9e1dfbd01c3b2ef8d39000501ce0190faaf1dcdc3a111e1dbc708fbbd9f049dae9702b8f9b76ca2eb68a8bd218e811dcaeb13eee726000701ce0181a302000601ce01851dc1250b8106001901ce011cd4010200001bf902000b8f27b1098601eef1a182cfb14fd0b5d69abb4be988afaf8519a382e58fd718ace9bcdcf10f9581d6a38135000701cb018780c7b6ab02a68bf1f5e501b0baaae0a35986d5ecdb2a81d9b5b318a4dd9dd308b3c58ad7088c9f89f102c8f2fbc502bcf0e69301c5abb0c339000501cb01e3e5c11df396ef11f8a7a90986f0d104a2ded902bc87b96dacc569ad9321b88f1dcaeb14888926000701cb01858d02000601cb01cb1dc1250b8f06001a01cb01f801020000000b9327b5098601efc79ae8c5ad4fed88f8978f4c84aca4acb119ac8ee1b9bb18b5caf5bced0f9abc87a2bd31000701cb0188e9ad8bbf02a6f5daa89101b0f9e9b1d759a6db90af2a90e8aaa718adbbe1c708b6c888bb088f93f5ed02c9e9a6f102bde2e88701c5f2b0f77cdb84bd41fbbafd1dfdf7f311fee1c5098a91cd04a4a3b502bcf9956dd3f169d38721c4931dcaeb148fa564000801cb019901000601cb01df1dc1250b9306001a01cb01df01000601cb019527b7098601eff297dbc0ab4ffbb2c995b94c91fe9eeb8719b0d4dfcead18b9fbd1eceb0f9d999fe29b2a000701cb0189dddff68902a7aacec1a701b199c8dab159b6dde2992a98afe4e118b1eb83c108b889c7ad0890ceabeb02caa4bcc702be9be98101c695f19139000501cb0187a5db1e83a8b51281fed3098be28b04a585e302bdb2836de7c769e68121ca951dcaeb1492f326000701cb0186df02000601cb01e91dc1250b9506001a01cb01d301000601cb019927bb098601f0c891c1b6a7509885eb928d4cada293e8b319b9e0dbf89118c2dd8acce70fa2d3d0e1d72a000701cb018bc6c5cb9d02a894b6f3d301b1d987abe559d6e385ed2aa7bed9d518bac9c7b508bb8cc5910893c397e702cb9ae7f302bf8deaf501c6dcf1c539000501cb019efb971e8e89b91288b8ef098f838704a6cabf02bea3df6e8ef36a8bf521d6991dcaeb149a8f26000701cb0187eb02000501cb0137fd1dc1250b9907001a01cb01bb01010000000b9f27c1098601f1c9889aa7a150c382de8d8b4cd69883a4b519c7b2d6b6e718cfef9fdce10faaeb9aa0f1099dead9b689058ea3de8afb02a9b393bf9501b2b8a5a5f35a86eafbab2abe95898318c7d7ada308bfd181e70897f2b9e102cccca8f502c0b8ede301c7c7b2937cdb84bd42c2bbb11e9e9aff129290990993f4c104a8f1c902bfcea96ec9f56ac4e321e89f1dcaeb14a4f90c9bd105f5af0389bd01cec76c99389b1dc1250b9f09eb09bd0983038101e701a5694d372321150f0b07050301131b97010100001ae901d200051f01d3020503051a110202020d057f3002170e051acf020300001ac9020100001aa702260e11010101201015032c04020b0b0110051aa10203000019e90203020e0801130618170f0a1409090a01100519e502041901042b05291f0208030103080e0519e30205000019b9023f05021008020b0d04101c181a100601100519b502100715061811070f08011817010c010a0101120519b30205019700450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1259,1,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 261 0x11a1020d02031a130302130104070e034103051005119f0203000011911d00050601890201000011810700051d01eb021812040005230111061d0d080c0510e90900056001e70100053101d5026c081c180c0b050d07181304010b01050701120510d302190310241104171c21020a040c0504000010d12c00050601b90100050601b10100052301a90206060104111b110301760103011404181801120510a71800053101a101000506019d01000506019b010005250197020c10030104100415030b0a03183003010c0304021405109502030000108f020100001089020b010503043d0a120601131c01090f0110050200000fff020100000ffd02014600430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1259,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block52 (.nil))
      35 299 0x138902020a321206071001140418090b050e0513851500055501fd0100050601f10100054f01d1020a09010f0913091008183b0706010e0512cf020b0109021918186a0c16040b0313020e100512cd2900055301c50208101332110c1a160203100102010101100512c30203000012bf1c00050601bb0100053201a702130d0f1a052f02170f0b18010c0512a5020c050f052e0211051a041d0109030201100512a30205000012950201000012833300050601f50100052501dd020103010425010204110106181818020e06010101140511db1a00052101c90100052101bf02130b1a18181102052f04070601021000052d01bd0203000011b90700050601b70100050601b10201000011af02100503042d1801020b0c051428030501100511ad02031e00450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1259,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block53 (.nil))
      35 353 0x15db02080a0d0421170117052c0a060f00055301d90100053401d502121f0714082916190602050601090e0502000015c91700051e01b7020301131b0401a80e0c080608010c0515b51300051f01b10201000015a102122a140b09040c0506013d0308010e05159f02030000158502090b0e170514040b0d15240c01030e0515813300052301d10100052301c102161804040f32030b0904130702050c020101120514bd0203000014b70201000014b302111f170118041103180a0b02010a020401050102140514b13d00054001fb0218170518150f120d01090b090c0513f7020c0b070248182208050103060d030e0504000013f102340c170d181303040509020401020e0513ef3b00051901ed020704020f0a1404146e08221f0d010e0513eb1400052f01d70100050601bd0100050601b90201000013a5020b09011c040816081a010318181202030101120513a302030000139502012600430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1259,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block54 (.nil))
      36 403 0x19af02010000199d02010303180a10166018131f0c0a16000602df01199302050204290102120671051a141a030e0519910203000019810201000018e502180303021104031829190618030d01010601120518e102103d1b1c0202050703060a0518df0205000018b1020506020c18040a0a181404300a080403100518af6200051b01ff021817011818110403042c030708030301100517fb1600051901df0225130518061210030401180b010d0e0517dd1400052301b102010000179b022002080418020413011305180a0a04180a0f1205179902030000178b0212230318250a01140301180208020c01100517893900051f01f70201000016db021802240803240c150f10070804030e0516d71a00053701cd020b0c061417010a1f06010c0c1a0707070101120502000016b3021904140712052a06010b2401090702050101120516ad0203000016a50270010718180c170a0318180a07060101100516a30203000015f9020c11142b051301043207080106010e0502000015ed0212320b1f12102207020e0a05027700450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1213component_15Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,2,true⟩,⟨1259,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block55 (.nil))
      36 2905 0xaaf26d1098602e5dbd3c6c88101d6d0cbddc4e747c5c3f4c1cd448fd4c098f316dac6eaddd115f0add6bba70dcff7a6b89733000701cb01c5a7e292dd02889ddb9493019ec583bfa55385d794fb25dfd6959516d380bff307c6aaead107a383c6a702b2daeba502a7c0b8b301b883a6e37893e5db3dabe2a11bf0fe8f10ddb28908b8d9b103fdedb902a6de9965fca5629fb31f97af1dcaeb12dae90c9bd1069ea302eaed01d9db6c9933eb1dc1260aaf79001901cb0122010007039d01d126f3098601dc90be9eb89949b094dfbdb345ef89a7a88d17a5838d8daf16b88dd581d90dfcced4d4e92a000701d201d49a9c9ca3028f80a48ced01a2ccfc87db559684848526dbbc81eb179da4818d07df8c80af07baf0f6d902bac8dbdb02af89c8cd01bcdeea9d7893e5db3ef4f8df1cccb6f11194a0f708d4b1cf048af5c702aea4e768cadb64e1cd1ffdd11dcaeb13989708dcb905f5af02f4936d000601d201951dc1250ad106001a01d201c701000601d201d726f9098602f0bfeba598d901dd8cd9fcdbcf49d9c8d49ec54696bfe6d7fb17b295a29da916c4e2af8e8f0e84bffaf7ff31000701d201d6ead3d2d50290999ab19b01a3a8dcd0dd55c68bf9c326f1a8abcd17aab1e6fb07e3bba2a907bf8be18f02bbfa9cdd02b0b4cbbb01bdc9aaeb39000501d20198b8f91cdcc8b7119df8a108d9a389048d9cd102afcfb16985dd659abb208fd71dcaeb13a38108e1af05f5af02f5e52f000601d201b31dc1260ad706001901d2011f9302000601d201dd26ff098602f28eeeecfeb301de88f5daff854a82fcc8ffd746bdf6a687e917bfa7b7ada316d1b7899ac50e8cb1a19b9531000701d201d9bb8b89870291b290d5c901a484bd99df55f693ef81278794d5af17b7bfcce907e7eac4a307c3a6cbc502bdabdddf02b1dfcea901beb3ebb939000501d201bbf9931cecd9fd11a7cfcb08de94c3048fc3db02b0f9fb69c0df65d3a920a1dd1dcaeb13adeb08e6a505f5af02f7b72f000601d201d11dc1260add06001a01d201e101000509d2010ae52787098602f4a2f3ccdbab01dfaec5ae83cd4aba978fabef46f2befac7d117d0eaa8ed9b16e2a881ab8d0e96f2fef4dd32000701ce01dcfbd4fc9f0292fe83dbb101a4fee8d0b756b69eb6a927a4a58d8717c8fcd4d107edd49c9b07c8f5848d02bf98b4b702b3c3d29101bfc1eca17893e5db3feba48b1d829c8511b4c48308e4d6bb0492cd9302b2ddb36a8fb7669f9120b9e51dcaeb13bca308eced05f5af02f9cf6d000501ce0135f91dc1260ae507001901ce011ea1010100001d9b02000af72799098601e2a398c8edef4bb6b2edcfa547e8e2b8d79b17f8a0e89d891788a68fd0af0eaec6f1de9f35000701ce01e4ecfb9fb50296c8e6c8bb01a7928aabbd57c6b696e327e5ea8aad17f0a6869b07fae2828907d5c5c3af02c3acf7bd02b7c4dadb01c281ae8b7893e5db40d5e4d91db2d0d711d1ca8108f3aae90499c2b102b6dd916bc0bd67c9db20eff71dcaeb13dce164000601ce0102fec503000501ce0136d31dc1250af707001901ce011d9a010200001cd502000b8127a3098601e3f29c90d3c94bfbb485c6c348aabda2a6fd188e94b68cff179db3a5e5890ebbd986ee9935000701cb01e99dd7cfb30298c7d6afdd01a8ab80cfeb5896c3aff5288a9ecffb188692affd0882868fff07dcc7ca8902c5d4e3eb02b9e1dfbd01c3b2ef8d39000501cb0190faaf1dcdc3a111e1dbc709a6ff990f000501cb01b8f9b76ca2eb68a8bd218e811dcaeb13eee712000701cb0181a302000601cb01851dc1250b8106001901cb011cd40200060399018f27b1098601e69487c1fbc74cdc82c0d3ed4986bcb696d318ace9bcdcf117baf8f882870ece8c8aeaf72a000701ce01efaed8f8fd029bacbfd9f301aa818ccfc55986d5ecdb16000601ce01a4dd9dd3088c9f89f107e6b0ed8702c8f2fbc502bcf0e69301c5abb0c31d000501ce01e3e5c11df396ef11f8a7a909b2e9f70f000601ce0187b96dacc569ad9321b88f1dcaeb14888911000701ce01858d02000601ce01cb1dc1250b8f06001a01ce01f901000504e401e102000b9327b5098601e6e6efabbdeb4cf7cfe3e9f949a0e0e0b6c718b5caf5bced17c3b1b48aab0ed3acf9d7db2e000801cb018efdf2c9029c92b99ce701aabea2aaf159a6db90af15000601cb01adbbe1c7088f93f5ed07e99889ab02c9e9a6f102bde2e88701c5f2b0f77893e5db41fbbafd1dfdf7f311fee1c509b69adb31000501cb01bcf9956dd3f169d38721c4931dcaeb148fa512000801cb019901000601cb01df1dc1250b9306001a01cb01e001020000000b9527b7098601e790a3a09efd4d85b6b5b4ff49adf2f5c6c118b9fbd1eceb17c7cdd28ebd0ed5fdb18e8d31000701cb01f1ff90afaf029cc5b5fea101aadced98c759b6dde29916000601cb01b1eb83c10890ceabeb07eacbd7bd02caa4bcc702be9be98101c695f1911d000501cb0187a5db1e83a8b51281fed309b7f38d0f000501cb01bdb2836de7c769e68121ca951dcaeb1492f312000701cb0186df02000601cb01e91dc1250b9506001a01cb01d301010000000b9927bb098601e7e38b89e1a14da183d8cb8b49c8979fe6b518c2dd8acce717d0868e96e10edb9e9ffaf131000701ce01f3dfb5a8fb029dabafc19501ab9a82f3f359d6e385ed16000601ce01bac9c7b50893c397e707edb2f3e102cb9ae7f302bf8deaf501c6dcf1c51d000501ce019efb971e8e89b91288b8ef09bba3f10f000501ce01bea3df6e8ef36a8bf521d6991dcaeb149a8f12000701ce0187eb02000501ce0137fd1dc1250b9907001a01ce01bb010100001b9902000b9f27c1098601e8dfa6e884d74dcab7cdac9d49efcddf96a318cfef9fdce117dcdae8a3970ee38fc69e8734000701ce01f6afecdfad029ec4a5e5c301abf5e3bcf55a86eafbab16000601ce01c7d7ada30897f2b9e107f1cdde9702cccca8f502c0b8ede301c7c7b2931d000501ce01c2bbb11e9e9aff1292909909c0ad870f000501ce01bfcea96ec9f56ac4e321e89f1dcaeb14a4f912000701ce0189bd02000601ce019b1dc1250b9f06001901ce011b9802000501ce01eb02000ba727c9098601ea84f6bb899f4e81d293d8b54aa496b3d68b18e1b2919cd917edcbe0b3df0eedd1a3f7cf2e000701ef01f9f0b6d2c502a09098ebab01acf08ef3cd5ac6f5c2d316000601ef01d994b58b089ddc91d907f79c96df02ceb8ffcd02c29cf1cb01c8d5b2fb7893e5db42f1e6a91eb3dd87129f84d109c78ecf04f4d1bf02c1b1e16f98cd6b90cb2280a71dcaeb14b3b148000701ef018bd502000601ef01c31dc1250ba706001a01ef010503bd011ad3026a04041e0c0c181701181404030f060110051acf020300001ac9020100001aa902000bb327d5098601ebfdadf7d08b4ed4b9fd9ad94af383b2b5e718fbd6bbbccd1886f594cccb0efdb3f0bdfb50000601ce0104ff91a5bfa902a2c285b48701aea7d085d15ba785adcf17000501ce0118f3b080e708a6bad5cd07ffd1ebcb02d19c81d102c4f2f7a701caaab4971e000501ce01b8e6dd1ed4809312b2b3a509d1a0fb0f000501ce01c486f5708ed16c82a722a4b31dcaeb14c98512000701ce018ef902000501ce0138ff1dc1250bb307001901ce011aa802000501ce01eb02000bbf27e1098601edf5e5b496f74fa7a1e6dcfd4bc1f0b195c31995fae5dcc118a09ec8e5b70f8d96bd84a708f2d3caefaf0584b294ac8d02a4f3f1fce301afdf9197d55c879598cb30a79dc6d5198dcbccc308af9999c1088887c0b702d3ff83d502c7c8fd8301cbffb5b37893e5db43ffe7911ef4a39f12c5e1f909dbb3a7058cbcf902c6dc897184d56cf48322c8bf1dcaeb14ded90c9bd105f5af03929d01cec76c9939bb1dc1250bbf09eb09bd0983038101e701a5694d372321150f0b070503011319ea0102000019b902190217061723071508010b0e02080609100519b502110701030810183b0b0221010e010e0519b3020501f900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,true⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block46 (.cons rankEight1155Head1213component_15Block51 (.nil)))
      21 2693 0x279902030007138a0101d6b083babdc347bad6be94c14485a9c1cfff13000614d70116d78deb9ad506000712eb01cdeed9f6b30697e0eed8dd04c4cfc8d2910287f5cfc89f019eacfcc4f91d000513820125d9f98aa9050006138701c5989bd5040005138201051391010501db011514dc010501db01ead2bb03000501db0190bf60dfb905001b13a0012601001c13a0019801000501db01fb01000814fc0102e5ed80cbde9701d6db80adb8c147c9808f92eb4492fbbc8ed51a000616ae0116dbd3e9afc706000714d601d0cbf2b6910698ffcba49f04c5c3fbbcdb0288aac3e1b5019eccdbedd31d000514ed0125e1c0c4e305000614f201c6d9dac704000514ed010514f7010501d4011514f7010501d401ebb4e903000501d401a49560dfb905003814f7010506d10126bf02000a8326a5098601d7b0fa93aebd47e5d3b18fbf44ae9fb18c8141eec4efb9f716e4dfe5d9ab15fa96fabdfd0dd686a3b5cd069bbd84bba304c7ace191ef028994ac93e1019f8c9abf8750a59d8cdf25f0cfb9d715f2f0d4f707c9dcd8ab07a6a5c6fd02a8c58ec16b000601d401b1f6a2a750eff8a93ba7b68d1afad2e31096b1d514000501d401ecf9c502a29eab62cbc160dfb91e93831dcaeb128bb5089cbb0683e702dee901d2bf689f328f1cb7260a832b001a13a301be01000501d401e902000a8926ab098601d8b1f0ec9fb74890d0a48abd44d795a0c8834295fbaee9e516f2b1e098811687a98fcdf70dde9decf4e7069f999a9de904ca89f9d1cd028ab388dfa3019febb8b99550d5a5829d2687a5e98515fffebae507cea1958107aad4e8f702a9f6cfc36a000601d401b2e0e2f551a0acfb3bcaf6a71b8ae4a910a088ff14000501d401efa0cf03000501d40186c360dfb91ea5891dcaeb12969f08a1b10687b502e0bb01d3bd689f32ad1cb7260a8923001a01d401e80102000025cd02000a8b26ad098601d8dceddf9ab5489ef9f588e744e4e79b86d942a38dc3f9df16f6f7deacf3168bd9ebfdf50de0fb85b4c506a0b7f6e9ab04cafeacbc97028ae7fcf8b901a08b97e1ef50e5a7d487268eeda3bf1684addcdf07cfe2d3f307ac8f9ef502aab1e59970000701d50184a38f51b0bec13bd6e1851b9094eb10a3a68d13000503aa01f082fd03000503aa019a9960dfb91eab8b1dcaeb1299ed08a3830688cf02e18101d3e7689f32b71cb7260a8b23001901d50125cc02000501d501fb02000a9126b3098602eaf1d28892f901d9dde4b88baf48c9f6e883e5458ddd8ac2db1784c9d8ebc91698ec818def0de992cef3df35000701d501cddbc4fbf5028c86d9c3fb01a0eab5dbfd5195afc9c526a5c3d2ed1691bbc2cd07d4a790c907b0bec0ef02abe3a69b2f000601d501b3eee3dd7893e5db3bfaa19f1ba0a6b110acfdb708c8a9a903f2aa8702aaffd163d59b60dfb91ebd911dcaeb12a4d70c9bd1068c9d02e2d301d4e56c9932d51cb7260a9144001a01d501fa01000501d501c702000a9526b7098602ec80f2b2829d01dab3de9e81ab48e6ca8a80b945a980ffc087178dd5d595ad16a1cdb9edeb0deeccfff39b35000701d501cfc4aad189028cf0c1f6a701a1a9f4adb151b5b4ed9926b4d2c7e1169a9a86c107d7aa8ead07b3b3aceb02acd9d1c72f000701d501b5e49103000501d50191f6db1bab87b510b3b7d30b000501d501f3eee302a29eab63fcc760dfb91ec9951dcaeb12abf30c9bd1068ed102e3df01d5b96c9932e91cb7260a952b001a01d501c60102000024ad02000a9726b9098602ecc8c2c6f9ef01dadedb90fca948f4f3dafee345b6d2f9fedd17929bd3aa9f16a5fe969de90df1aa98b2f93b000701d501d0b8ddbbd3028da5b68fbd01a1c9d3d68b51c5b7bf8326bc9a829b169ec9a8bb07d8ebcd9f07b4ede2e902ad94e79d02a2ff8ab901b4d9a4ab39000501d5019de1b91bb0b7f710b6d4e108a899f303f4d19102a29eab64909d60dfb91ecf971dcaeb12afc10c9bd1068feb02e4a501d5e36c9932f31cb7260a973b001901d50124ac0102000023fb02000a9b26bd098602edd7e2f0e99301dbb4d4f6f2a54991c6fcfbb745d1f6eefc89179ba7cfd48316aedfcefde50df6e4c9b2b53c000701cb01d2a1c390e7028e8f9ec1e901a28992a7bf51e5bce2d726cba8f78f16a7a7ecaf07dbeecb8307b7e2cee502ae8b92c902a386aeef01b5a0a4df39000501cb01b5b6f51bbb98fb10bd8efd08a8b4c503f695ed02a2a5cd64b7c960e1ef1edb9b1dcaeb12b6dd0c9bd106929f02e5b101d6b76c9933871cb7260a9b3b001901cb0123fa02000503a0010aa726c9098601ddb6c2a8d49949e7c0e2f1b346a3e2cdf48d17b6cbc4d1af16c983f99dd90e8793dcb0e92b000701d501d7dbf490a30290ccd7d8ed01a3c7ce9bdb52c5cccdd326f8d5d5eb16c1c3b88b07e4f7c4af07c0c192d902b0ee94cd02a5dcb4cb01b6f5a5fb7893e5db3cfcb7a91bdbbc8710d0bdd108b297b903fae48102a4fae165adcd61d3cb1effa71dcaeb12ccb10c9bd10699bb02e8d501d8b36c9933c31dc1250aa779001a01d501eb0101000022d502000aa926cb098602f1cd9483aed101dde1bf9bcf9749f5eab3efdd46b1b4c8b2e317bb91c2e6a116cdb4d5cdd70e89f0f4f0c7099dead9b68904d8d0a6faed029181cbf28301a3e7adc4b552d5cf9fbd27809d90a516c5f2da8507e6b983a107c1fbc8d702b1a9aaa302a695b5c501b798e6957893e5db3d88a2871be0ecc910d3dadf08b3e7f703fbc6af02a5b3cf65c1a361e6c51f85a91dcaeb12cfff0c9bd1069ad502e99b01d8dd6c9933cd1dc1260aa901bb001902d50122d401020400160101104b0108020402020201031319064134020e000614011a01041d09030b010b2104390d030e0f00051801140204020102010101190113030e241412231213000601010a06dc011201ec0109aeddbddcef06000c01e601038fc9e9f4a506000701e001efdfbfc5e305000601da016cfceeabad05000501d50132edbc839505001901d00106c98ac7fd05000a01cb010298ae97ff05000501c60101aacfc6df01a89bdb990a003d01bc012b01001b01bc01278902000503b201c78eb08a8909fd269f098615ed84e5ae830d8e9cbce8b505faea84afbb04afb494a2e701fea3ac8fe90198c8b489bf4ff59597a124a9cfb98f15e5e2ef8907a1f6a58306f5bae8bd06d58de1db02a793cdbf029cafa0c901b18be1d950bfc3d73b83f5f31aeac19d108cdaab088ffda303ead2bb029bd0db6290bf5ec5c91e80fd1dcaeb1280cb0897c506809902dd9701d1c1689f31f11cb72209fd019c001a03b201c4010300001a1505185f1402031813040306050102030101010102161c000903990126eb020004001201d80109b0cde5a8a506000c01d201039099f78db706000701cc01f08fc7bba105000601c6016d92dad58f05000501c10132f7d4fd8705006501bc012701001b01bc0126ea0113c70241d4a0c59a8309ff26a1098615f1b5c1de810d90ecf49ee705fc82fad3e904b0a4a6dfcd01fed6a8f1a30198e6fef795508597e98b24b0f3c78515ea92918307a3b0db8106f6eca9bf06d6b8e4c902a7cee395029ce8a1c301b1afa1f350cfd59d3b8fe0d11aeff1df108ff7b90891cde103ebb4e9029c89c962a4955ed8c31e86ff1dcaeb1284990899970681b302dddd01d1eb689f31fb1cb72209ff09eb09bd0983038101e701a5694d372321150f0b070503011313b5010401c000090101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1213component_15Block57 (.cons rankEight1155Head1213component_15Block56 (.nil)))
      21 2160 0x279b020009fd269f098602d89eb5f0a39301cec5b9f6c8a544ecbdfcedb741c78eb08a893f94c3b6fbaf15ed84e5ae831586ebe7d3e50d8e9cbce8b505faea84afbb04afb494a2e701fea3ac8fe90198c8b489bf4ff59597a124a9cfb98f15e5e2ef8907a1f6a58306fff9a4e502a793cdbf029cafa0c901b18be1d97c000501d80183f5f31aeac19d108cdaab088ffda303ead2bb029bd0db6290bf5ec5c91e80fd1dcaeb1280cb0897c506809902dd9701d1c1689f31f11cb72709fd3b001901d801279a0200050efd0109ff26a1098602d8e3b7889ab101ceeeedeba9b744faa4ceb8bd41d4a0c59a833fa1989187e515f1b5c1de81158b8885d7f70d90ecf49ee705fc82fad3e904b0a4a6dfcd01fed6a8f1a30198e6fef795508597e98b24b0f3c78515ea92918307a3b0db810781acf2f702a7cee395029ce8a1c301b1afa1f378000501d8018fe0d11aeff1df108ff7b90891cde103ebb4e9029c89c962a4955ed8c31e86ff1dcaeb1284990899970681b302dddd01d1eb689f31fb1cb72709ff3b001a01d8010706da018326a5098602d9edb9b888ed01cfc1d5d4ebdb4595f1f1cec941eec4efb9f73fbac1c5a0d115fa96fabdfd1593c0c1e09b0d968de38bcb05feb4e79cc504b284cbd99901ffbca2b4970199a494d2c150a59d8cdf24bfbbe2f115f2f0d4f707a6a5c6fd0784948f9b02a8c58ec1029ddaa3b701b1f6a2a777000501d801a7b68d1afad2e31096b1d50894eedd03ecf9c5029cfba562cbc15efeb71e93831dcaeb128bb5089cbb0683e702dee901d2bf689f328f1cb7270a833b001901d80126bf02000601d8018926ab098602dbbcbcffeec701d0bdf1b38f9145bfa5e6afdb4295fbaee9e53fe0bfd3c5f31687a98fcdf715a0959becd10d9dff89aee10681ffca89cf04b4d5838fcb0280d598d8c50199fff59bc350d5a5829d24d5a88cd315fffebae507aad4e8f70788aef9d102a9f6cfc3029f85a6a501b2e0e2f577000501d801caf6a71b8ae4a910a088ff0899e09703efa0cf029ea5ef6386c35fb7a51ea5891dcaeb12969f08a1b10687b502e0bb01d3bd689f32ad1cb7270a893b001a01d801e901000601d8018b26ad098602dc81be97e5e501d0e7a5a7f0a345cd8cb7fae142a38dc3f9df3fed94add2a9168bd9ebfdf515a4b1b9f0e30da0cfc0e593068398c0adfd04b5c595ccb102818895b9ff019a9ec0899950e5a7d48724dccc9ac91684addcdf07ac8f9ef50789e2c7e302aab1e599029fbea79f01b384a38f73e1eecd3bd6e1851b9094eb10a3a68d089bb0d503f082fd029ededd639a995fca9f1eab8b1dcaeb1299ed08a3830688cf02e18101d3e7689f32b71cb7270a8b01b7001901d20125cd02000601d2019126b3098602ddd0c1dfcbbf01d1e3c18693d945f6c0acdbf342cac483a9cd1698ec818def15b18693fd990da8c0e788a931000701d201b895cd82e30282a18bdead019afaa0d29b5195afc9c524f2b8c4ab1691bbc2cd07b0bec0ef078dfdb29902abe3a69b02a0e9aa8d01b3eee3dd7893e5db3bfaa19f1ba0a6b110acfdb708a0a28f03f2aa8702a089a763d59b60838d1ebd911dcaeb12a4d70c9bd1068c9d02e2d301d4e56c9932d51cb7260a9179001a01d201fb01000601d2019526b7098602dedac48fb9fb01d2b6a8efd5fd46928dcff1ff42e4e8adc9c116a1cdb9edeb15b9bed085bd0dade1d5f58d31000701d201b9f5f1fcaf02838785a1a1019bb7b6adc751b5b4ed99258180e097169a9a86c107b3b3aceb0790e4cebd02acd9d1c702a1dbac8101b4b5e49139000501d20191f6db1bab87b510b3b7d308a3c38b03f3eee302a0fb8363fcc760a9811ec9951dcaeb12abf30c9bd1068ed102e3df01d5b96c9932e91cb7260a953b001a01d201c701000601d2019726b9098602df9fc5a7b19901d2dfdce4b78f469ff4a1bd8542f1fac2d9bb16a5fe969de915bddaee89cf0db0b28dabbf31000701d201bae684b9950283ba8282db019bd6819b9d51c5b7bf832588a4ee8d169ec9a8bb07b4ede2e90792989ccf02ad94e79d02a294acfb01b4d9a4ab39000501d2019de1b91bb0b7f710b6d4e108a593c903f4d19102a1b3f164909d60bbfb1ecf971dcaeb12afc10c9bd1068feb02e4a501d5e36c9932f31cb7260a973b001901d20124ad02000504f9010a9b26bd098602e0a9c7d79fd501d3b2c4cdf9b346bbc1c4d391438c9eecf9af16aedfcefde515c693aa91f30db5d2fc98a332000701d501bcc6a9b2e102849ffbc5cf019c9396f6c951e5bce2d72596ed89f916a7a7ecaf07b7e2cee50794ffb8f302ae8b92c902a386aeef01b5a0a4df39000501d501b5b6f51bbb98fb10bd8efd08a8b4c503f695ed02a2a5cd64b7c960e1ef1edb9b1dcaeb12b6dd0c9bd106929f02e5b101d6b76c9933871cb7260a9b3b001901d50123fb0101000022ed02000aa726c9098602e3c7cee6eb8901d5aafc8ac09f478ea9ae95b543db8bebd98b16c983f99dd915dfbcdeaadf0dc5b5c8decf3c000701d201c1e7989fc50286d1e88eab019dcad888cd52c5cccdd325c2c5ddbd16c1c3b88b07c0c192d9079db58ddf02b0ee94cd02a5dcb4cb01b6f5a5fb7893e5db3cfcb7a91bdbbc8710d0bdd108b297b903fae48102a4fae165adcd61d3cb1effa71dcaeb12ccb10c9bd10699bb02e8d501d8b36c9933c31dc1260aa779001a01d201ec01020000000aa926cb098602e48ccffee2a701d5d4afffa1b1479c8fffe0bb43e89e80e98516cdb4d5cdd715e3d8fcaef10dc88680958108f2d3caefaf04c2d7aadcab028784e4efe5019de9a2f6a352d5cf9fbd25c9e9ebb316c5f2da8507c1fbc8d7079ee8dbf102b1a9aaa302a695b5c501b798e6957893e5db3d88a2871be0ecc910d3dadf08b3e7f703fbc6af02a5b3cf65c1a361e6c51f85a91dcaeb12cfff0c9bd1069ad502e99b01d8dd6c9933cd1dc1260aa909eb09bd0983038101e701a5694d372321150f0b070503011322d5010101d500270101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1213component_15Block59 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1213component_15Block58 (.cons rankEight1155Head1213component_15Block37 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1213component_15Block12 (.cons rankEight1155Head1213component_15Block11 (.cons rankEight1155Head1213component_15Block17 (.nil))))))))))
      20 1323 0x806e301d2e7cf8bfcaf46a2c583fee50c000606e9013fbac1c5a0d106000606e9011593c0c1e09b0db0f29eb4df068acb99baf104bafbb4e6f50283c3dde8fb019bdbebbefd24000506e3012589d6c5ed05000506e3010506e8010787e0a0f705000606e3019ddaa3b704000506e30173e1eecd04005606e301a301000508b401d70202000706e00102e0ff81d6f1eb01d3e5e7b4918d46cccd91b0af14000606df013fe0bfd3c5f306000606df0115a0959becd10db8f3c8fa9d068e9da194d304bdd198a8df0284df8b86f1019cb986d0f724000506d901259fefa5c705000506d9010506de01078bfd9ee505000606d9019f85a6a504000506d90173e1eecd04003906d9012701001c06d901d60102000023bf07000906d901d48fefc1c2d746dacfeb969d0c000606df013fed94add2a906000606df0115a4b1b9f0e30dbbc9acbc87068fb8ceb2c904bec38ee9ad028592efbbc3019cd88fd6f524000506d90125a7a29ae505000506d9010506de01078db1c8df05000606d9019fbea79f04000506d90173e1eecd04005606d901be01000b06d90102e397b7dae78301d58e87e9d7b54784d7f8c7e714000606d8010606de0115b18693fd990dc3cad781c50984def093b304c198f2ab970286ae9cd9b9019db5aae8ef24000506d80125bdbafabf05000506d8010506dd010791cec6cd05000606d801a0e9aa8d04000506d80173e1eecd04005606d801f501001206d80124a302000a8326b9098601dea3e7ef97a54a8bf7fab2b746c6bae9858942f4bb9887db17c293cdd78316a6e98882c90e8e8be1e7b506b4f9db80bb04da83f5f7e70291d39eaae901a498abe6bf51c8beb3a3278bf2868f169fb3f6db07e8e3ce8307b591a7c902ada08afd6b000601d101b4e086cb5294b1c53ca082991bb1bb9710b7a3c10894eedd03f4e3f1029cfba56493fd5efeb71e93831e86ff128bb5089cbb0683e702dee901d2bf689f328f1cb7260a8344001901d10124a202000603a5018926bf098601dfa8ef84f9ef4ab8a581d3a546f0d8b6d39b439cc1ece39117d09dbcf18916b495f9cbdb0e96c4f1aa9f06b8e590cdb104dceca5e3b50292f785c4bb01a4fad08fbd51f9a885e927a3a5aead16acdcb09107edbad68907b9c9badb02aed4b4f766000701d401cc9fe152c5c8cf3cc48acb1bc1edc510c18ec30899e09703f78fd3029ea5ef64cff75fb7a51ea5891e86ff12969f08a1b10687b502e0bb01d3bd689f32ad1cb7260a8943001a01d401d50101000023bd02000a8b26c1098601dfd59c8c9add4ac789aede9f46fee2a5eda143a9eedeaca317d4f68ccf8b16b8cfca8ee10e99ada195ed06ba88f7e78304dde4b5dccf0293add2cd8101a59bb1c7e75289cba1ab27ab8be6b716b194c3a307ef82ae8b07bb86ebe102af90c2f570000601d101b5f0a89352d5fafd3cd08db11bc7a8ff10c4b299089bb0d503f7f3c9029ededd64e3f55fca9f1eab8b1e86ff1299ed08a3830688cf02e18101d3e7689f32b71cb7260a8b44001901d10123bc01020000000a9126c7098601e0daa3a1fda74af3b6b5ff8d47a8fff3bbb343d1f5b387d917e2fffbe99116c5fcbbd7f30ea1e6b0d8d706bdf4adb3f904e0cce5c89d0294d1b9e6d301a5fdd5f0e552bab4f3f127c2bf8ed516bebcfcd907f3d9b69107bfbefef302b0c4ecef02aca7ef8101b6dcc1a9538792873cf495e31bd7dbad10ce9d9b08a0a28f03fa9fab02a089a7659fef60838d1ebd911e86ff12a4d708a7f9068c9d02e2d301d4e5689f32d51cb7260a9109ff09bd0983038101e701a5694d372321150f0b070503011322f3010101d500290101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1213component_15_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1213,1,false⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1213component_15Block59 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1285 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1233 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1213component_15_closed hcut01 hcut02 hcut03 hcut04)
