import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2_H4_R1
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
  private theorem rankEight1155Head1259component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2235 0xda32aff0986148f9886dc810992c58ed8af06dab2d7c9ab03869784f2e501ea8de9aba37ad0b18abd37dedc90b321b8eabd850b92f8e9d70a9d8989cf099a88fee303b4add8c50388d8aaa101ebceccc77780e9cd56000501b301d9be8303001201b30189c558e0c127f6a317fa950b000811d901c901000601b301af20e5200da306001a01b301c10100080b8101000dad2b890986149eac94a8ef0999b6fdcce106dfb9b1b8a50388bcff99cb01ebbe998fad7bace2bef33888dba89d21d283cbab0b9babeeb90aa4e3a7c109a180c3ed03b6f6b7eb038b8096cf01ed808dc977dabde340d5e4d923f4b0cd5e001101af0191f6eb58e0c12894ad188c9b0c000701af01d3a702000501af0142e120e5200dad07001a01af01b301000601af01b92b95098614b0c4a4d1f309a1d99ca59d06e5c1b6f0d1038b9ddee1df01ed91ec87b97c9bd0fde738bb8dc4e921f0a1dcbf0ba5b5f4950aae82e4fd09a9a9c9f903ba80f6ff038de398d301eed58ee578c6899754000501af018c94b303001101af0192f9ff58e0c128b8b918a1ef0c000701af01d6cb02000b01af01b901001a01af01a30100060cbc01bb2b97098614b3c8a7ae8909a389cc89a706e6c2e2ba83038bd8c4838d01edb58f9bbb7cae8e88a538c3c0c9cb21f5a6dfad0ba78cf58f0aafc884c709aadb8afb03bac2d6ed038e9eaea901eef8ceff78d880b554000501ac01919dc903001201ac018fed58e0c128bebb18a5bd0b000701ac01d701000a089b01200dbb03001a01ac01a1010100000f9502000dc52ba1098609a9fbbafdd906ebc9bca8fd038dfebea9f301eee5beffc57d8abfbcdb38edbfe1b5228ebfedd30bafbff9f10ab7a2a2b909b1d2d08503bd8bb6930390c69ad701f0aa908179b1d4cb58000501c601aacbb703001101c60193fd9358e0c128dcc518b7c30c000701c601bee502000b01c601c501001a01c6019401020000130403041430160119060f021301030101011218000708a1010f8b02000dcd2ba9098609afbcfa8e8106efceeacec5038fe9d3afab01eff2cbcfcd7dd4b3e6d3398f8bf4bd22a2d3f98b0bb69bfdd90abdb7a0e109b798d48d03bf92b5cb0392b2f1af01f1b890e979f9b1c353000501a901bef08f03001101a90194d4cb58e0c128f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a9018a01000602d501d32baf098609b3ce89ba9f06f2d2edaadb03919a8393b501f0dcb58bd37e8beb868d39a8a582e322b1e381d50bbba180c70ac286ffbf09bbad979303c0d7d5950393e4b2b101f2a2d1b77aaf979d4e000501ac01ce8bd103001201ac01969558e0c12986d318d0e50b000701ac01c2b302000b01ac01d301001901ac010f83020005089101fd02000dd92bb5098609b7df98e6bd06f5d6f086f10392cab2f7bf01f1c69ec7d97ec3a2a5c739c1be918922c0f28a9f0bc0a683b50ac6d6de9d09bfc1da9903c29cf4df039595f3b301f38d92857ae4fcf752000501a901dda79303001101a90195d7df58e0c12998d918dbcf0c000701a901c3f902000b01a901d901001a01a901fc01000602d401df2bbb098609bbf0a892db06f8daf2e3870393fae2dbc901f2b08883df7efad9c58139dad79faf22d08192e90bc5ab86a30acba6bcfb09c3d69d9f03c3e294a90396c7b4b501f3f7d2d37b9ae2d140d5e4d922ecc2d511d1ca815a000d01ab019699a958e0c129aadf18e6b90c000701ab01c5bf02000901ab011f0ddf03001a01ab01f501010000010700810ee102000df12bcd09860781e6faf7c903988bf287e701f4edc4b7f10180a0ffa3af3aa6a2caa122fdaeacc70bd4ba8eed0ad995d99509d093e6b103c8b1f387039adbf7bb01f6b794bd7cbc93df4199b581239a959b11e482e963000d01a40197de8758e0c129e0f11986f70c000701a401ca9102000b01a401f101001a01a401e001000505ad010df72bd309860784eafdd3df0399bca1ebf101f5d7adf3f70180d8b6c2e93abfbbd8c7238cbdb5910bd9bf91db0adde5b7f309d4a8a9b703c9f792d1039c8db8bd01f7a1d58b7cf1f9b941b5cbe723a9b0dd11ebdabf56000e01ce019fd158e0c129f2f71991e10b000701ce01cbd702000b01ce01f701001a01ce01d9010100001f1d040e061712072907050b0812000512010e030402191818122c09011206010e0f000a068e010dfb2bd709860786edd4e6c3039ab1ecaecd01f69df49bfb0180fdb0d7e53ad0a1e28b2396c7baed0bdced93cf0ae0eff78709d78babbb03cafad2ad039d83e3e901f7e8d5bf7d95e7f541c8b0ab23b3c38911f0eaa356000e019f01cbad58e0c129fefb1998fd0b0007019f01ccdb020009019f011e0dfb03001a019f01d501000503d5010dfd2bd909860787ef80aff5039aecd1cffb01f6c197affd01818fede2a33ad8d4e6ed239bccbddb0bdec494c90ae2b596d1320006019c01cbbcb29b01f88c95d97da7df9341d1e2cd23b8cc9f11f3b29519000d019c0198e19b58e0c12a84fd199ccb0c0007019c01cd9d020009019c011d0dfd03001a019c01d3010100000ec702000e892be50986039dcdb1988f01f894eaa8890181fedca1973b8b8783b923b9eaceef0be8ce9aa50aebd4d48d350006019901cec6f1af01f9e196f57e93aac7428a909923d783a31282e1c119000d019a0199e4af58e0c12aa98919b29f0c0007019a01d0a902000b019a018901001a019a01c601020000000e932bef0986039ff3abbef501f9c59a8c930182db8dd5cd3bb5869ba323d383dd950bf1819f870af3aef1ff320006018e01d18fd0d501fb92d7f7090006018e01b98bc323f0b191128fc8fb0b000d018e019ad1d558e0c12ac79319c4a50c0007018e01d2f3020009018e011c0e9303001a018e01bb010005018e010e9f2bfb09860183c9fc94c13be7b8b7ef23f1a1eea90bfb8ba4e30afcceafbb07ca86e6b703d49a8fe901fce7d993018aca8ed142f1b98f248ee895129ef8a7099ec59f0499c2b102c2c1b7019bd4e958e0c12aeb9f19d9f90cd6f706c9cb03d5ff01e5c3789d36d320e51a0e9f0af709eb0983038101e701a5694d372321150f0b07050301130eaf0101018b003b0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block0 (.nil))
      28 2212 0x50ed2010cc72aa309861fdbc98ffeeb1383df89cc8d08d393f8dce306abf58399af02f186d2f4a101ddb79892c773feb7a89934dcb0b5971fd183b9c10ac5d6bdeb09d697dd8308daa3d087039cdd9f8102f3b6c5ad01f7d1c5e757000601b901a4c18925c2d4a314a19db10aceadef05ae8c8513000601b9019c8171a4d525e1c720eff716d4910e000801b901b501000601b901e320e5220cc706001a01b901cf01000605ea01c92aa509861fe0cfe9ede51386e38ca8a308d4c4a8c0ed06acf6aee2e102f1c1b895cf01dddabba6c97490f4b2d734e4e3b9f91fd688bcaf0ac7adbee509d7dcfccd08dbd59189039d9efeef02f3f1db8301f7f8ffa956000601bc01b0abe725c8d1ad14a4babf0ad086a105aef9ab13000601bc01b1ef71b6db25e7c920eff716d7df0e000701bc01b7fb02000501bc013eed20e5220cc907001a01bc01cb01000505ea01c502000ccd2aa909861feadd9dcbd9138ceb91e0cf08d7a588898106aef985f5c502f2b782d8ab01dea181cecd74b5eec7d334f5c9c3bd1fe092c28b0acadbc0d909dae7bbe108deb8938d039ea2becb02f4e886af01f8c7f2ad5a000601bc01c881a325d4cbc114aaf4db0ad3b78505b0d3f713000501bc0189ddcb71dae725f3cd20eff716defb0f000701bc01b98702000601bc018120e5220ccd06001a01bc01c40102000010bb02000cd32aaf09861ff9f1ab98c71395f799f59108dbb697b59f06b1fd88d1db02f3e7b2bcb501df8aeb8ad374eda5e78d358ee2d1e31fefa1cad50acfe0c3c709dfb79abf08e2ccd693039fe7de9502f699c7b101f9be9ef360000601b901ebc1bd25e6c2df14b4cc850ad8c09b05b39be913000601b9019f957290f92685d320eff716e9e50e000701b901bad902000601b9019f20e5220cd306001a01b901ba01000604a701d52ab109861ffef88587c11398fb9cd1a708dce6c799a906b2feb49b8d02f4a297dde301dfae8e9ed574ffe2f1cb359795d6c51ff4a6cdc30ad1b7c4c109e0fcba8908e3fe979503a0a9be8302f6d4dd8701f9e5d8b556000501b9014af7ac9b25ecbfe914b7e9930ada98cd05b4898f14000601b901b58372a2ff268bd520eff716edb30e000701b901bb9f02000601b901a920e5220cd506001a01b901b70100050c96010cdb2ab70986208e8c92d4af13a287a4e5e908e0f7d6c5c706b682b6f7a302f5d2c7c1ed01e097f7dadb75b79a918535b0aee4eb2083b5d68d0ad6bcc7af09e5cc98e708e892da9b03a1eeddcd02f8869e8901fadc84fb018aca8ed14b9aecb525feb78714c1c0bd0adfa1e305b6d18170000501b5018af6cd72d991269ddb20eff716f89d0f000701b501bcf102000601b501c720e5220cdb06001a01b501ad01010000109d02000ce52ac1098613b19bb2b2d708e7e9c5b9f906bb8990e69d02f7f8c1e8d301e1c8a7bee57693cbc5bb35daadfcd5209ccee4b30adeefcc9109eda6b6d908ef8a9fa503a4b7bcf302faae8ab701fca1a4c572d4f9ab40d5e4d92484e0d366000907d001f4fb9303000507d0018be3f373b3af26bbe520eff7178aa30f000701ae01bfcf02000501ae013ff920e5210ce507001901ae01109c01020000000cf92ad5098613cfc3cdccb308f5cda3a2dd06c596c4c49102fcc4b6b69f01e4a98786f977ccaeaea736aeacaca920cf8180ff0aefd5d5d509fcdaf2bd44000601b101a9c8fbbf04000601b101b6b1c79b04000901b1019ba0ab03000901b101a8bbbd018dbebf7faa9358e0c126f7f917aeaf13000701b101c58b02000601b101dd20e5200cf906001a01b101fd010100000ff502000cff2adb098613d8cfd5e0f508f9deb2cefb06c89ac7a0a702fdf4e69aa901e592f0c2ff7883e5cde136c7c5bacf20de9089c90af4dad8c30a81aad19b46000601b101ab8e9b8904000601b101a4ddb48904000901b101a681bd03000901b101aa809b018e80897fe59558e0c12789ff17b99913000701b201c6dd02000501b20140fb20e5200cff07001a01b201f4010200000fef02000d832adf098613ded7db99a108fcbf92978f06ca9d9eb38b02feeab0dd8501e5d9b6eb8378a8dfe2dd36d8abc49320e89a8fa50af888dab70a84b590af46000701e10191dae503000701e101908fe503000901e101ad97c903000a01e10183af018eabe501808cc158e0c127968317c0b513000701e101c7e902000601e1018f20e5200d8306001a01e101ee01020000010604010d1a0916035e15043103140210000000090518300c0a2a010705040903020101102a000701df01010700810000000d852ae1098613e1dbddf5b708fdefc1fb9906cb9ec9fcbd02ffa595feb301e5fcd9ff8578bb9ced9b36e0dec8f520ed9f92930af9dfdbb10a85faaff907ca86e6b703acd3bad302c3acf7bd01a5a9bdd35897f2852e98da9b17b0e2cf0cccc79305f0c3ab03abc4f9018ec1d30180a09758e0c1279c8517c4830181000701db01c8af02000501db01419920e5200d8507001a01db01eb01010000120904050602220c250301171a0c0c14000501db010203010921011d1602191812060d000d01db019d2af9098614868bfec7bf098eb3ffac9106d7aed4ed950384e6d58edb01e9a3ffef9d7a98f9eb8337c5c3828d21a9dbb4bb0b8df3e6e90a98b9aaf10995f4bbdd03b2e8b8fb0387a6e99f01eae48bf976cb83f354000501db01c9acbd03001201db01c7fb58e0c127e49d17efab0b000701db01cef702000601db019120e5200d9d06001a01db01c901010000301301041718011502013007020a05011000000014050c0d2b06090e0132110104010e28000a01b6010da12afd0986148c9483ffeb099194def4a506d9b1abfff90385dc9fd1b701e9eac697a17abdf3ffff37d6a98bd121b3e5ba970b91a1e8dd0a9bc3ea850998d7bde103b3ebf8d703889d94cb01ebab8cad76eef2af40d5e4d923d48dc111d1ca81099ec59f0499c2b102c2c1b70190f3d758e0c127f0a117f6c70cd6f706c9cb03d08301e5c3789d42a520e5200da10af709eb0983038101e701a5694d372321150f0b07050301130fc3010101ac002f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block1 (.nil))
      31 2310 0x129302000be729c309861de987b6b18b11f29e8783ed08918283998305fbb4d7d6cf02db80d6b38101d09a80d1e76d87c3b0f931c99ed0b71ddf92b0a109f586908b098c9bf1a30897db9fa7038489a5e102dd9eb58d01e8ebfd875b000501bc0145ecbde923a3e0c31386a89109fd9b8f05858de502dcaaa7018182e16bc0bd23c0e720eff715a6f128000701bc019d9502000601bc01831dc1220be706001901bc01129202000501bc01f702000bf329cf09861e87afd1cae71284b697acf10899a4a1f1bf0681bcdd8efb02dde1b5fb9501d1edd3c9f36df6b1efed31fbd0ed831dfdb0c1b509ff9095e70995bbaedf08a084a5b3038793e4f502e081b79101ead8d6935a000601bc01b3be9d23c7ceff1399d6e50a87adbb058a9dc902df8cb3018285f56bc0bd23e4f320eff715bcc527000701bc01a0b902000601bc01bf1dc1220bf306001a01bc01f601000501bc01e502000bfb29d709861e9bcab986cf1290c6a29dc9089ee5e181e70685c28bb4c302dfcccb80cd01d2fae099fb6ec0a699e5329d9d808b1e91c4cced0a85ec99cf099bd0ad8708a5caa9bb03899ae4ad02e1ee8de901ebf6bc9b5a000501d80146e2e99523dfc3a713a6cb9d0a8e8f83058dd2e102e0f8bb0182ddad6bf6f123fcfb20eff715cafd28000701d801a2d102000501d8013be71dc1220bfb07001a01d801e401020000110e040105131502191502012e0b080202020101141a000801d201cb02000c8729e309861eb9f2d4a0ab12a2deb2c6cd08a787ffdaa3068bca90ecef02e2adaac8e101d4ceb392876faf94d8d932cfcf9cd71eafe2de810a8ff69fab09a4efeac308adf3afc7038ca5a3c102e4d18fed01ede395a75a000601d201a9e9c92483b1e313b9f9f10a98a1af0592e2c502e3dac70183e0c16ce39524a18720eff715e0d127000701d201a5f502000601d201a31dc1220c8706001a01d201ca0102000016031917050e060f04042c0317040e14000807bc01bf02000c8d29e909861ec986e1ed9912abeabadb8f08ab998f86c1068ece93c98502e3dddaaceb01d5b89cce8d6fe6cbf89332e8e8aafd1ebef1e6cb0a94fba29909a9bfc9a108b287f2cd038deac38b02e682d0ef01eed9c1ed5a000601b901cda9e32495a98113c3d19b0a9daac50595aab702e58bcd0184a28b6d99a724b38d20eff715ebbb27000701b901a7c702000601b901c11dc1220c8d06001a01b901be01000608f8019129ed09861ed39495cb8d12b1f2c093bb08adf9eeced50690d0eadbe902e4d3a4efc701d5fee2f691708bc68d8f32f9ceb4c11ec8fbeca70a98a9a48d09acca88b508b4eaf4d1038eee82e702e6f8fc9b01efa8b4f156000501b90147e4ff9f24a1a39513ca8bb70aa0dba90597858302e681d10184cde76dbdb324bf9120eff715f2d728000701b901a8d302000601b901d520e5220c9106001a01b901b501000602f6019729f309861ee2a8a397fb12bafec8a7fd08b28afdfaf30693d4edb7ff02e683d4d3d101d6e8ccb29770c2fdacc93392e7c2e71ed88af4f10a9daea6fb09b199e79308b8ffb7d70390b3a2b102e8aabd9d01f09ee1b756000601bd0188bfb924b39ab313d3e2e10aa5e4bf0599ccf502e7b2d701858fb16df3c524d19720eff715fdc127000701bd01aaa502000501bd013cf320e5220c9707001a01bd01a90101000001070081000c9f29fb09861ef6c38ad3e312c78ed398d508b7ccbd8b9b0697da9bddc702e7eee9d98901d7f5d9829f718cf1d6c133b4b3d5ef1eec9f80a90aa48aaae309b7aee5bb08bec5bbdf0392baa1e902ea9793f501f1bcc7bf61000601b901b7eab124cb8edb13e0d7990aacc687059d828d02e99edf0185e6e96ebbdd24e99f20eff7168bf927000701b901acbd02000601b9019b20e5220c9f06001a01b9019901000507eb010ca329ff09861f80d0beb1d712cd96d8d18108baad9cd3af0699dcf2f0ab02e8e4b49be501d8bc9faaa371b1ebebbd33c599dfb31ef6a986850aa7b8acd709bab9a4cf08c1a8bde30393bde1c502eb8dbfa101f28bbac357000601d401cfbfed24d788ef13e791b50aaff6eb059edcd902ea94e3018692c56edfe924f5a320eff716939527000701d401adc902000601d401af20e5220ca306001a01d401910101000006020d0101012a0618180e150805180115000804df01118302000cab2a8709861f94eba5edbf12d9a6e3c1d908bfeedbe3d7069de2a195f302eacfc9a19d01d9c9abfaab71fbe095b533e6e5f2bb1f8abd91bd0aae94b0bf09c0cea2f708c6eec1eb0395c4e0fd02ecfa95f901f3a9a0cb5b000501bc0148feeae524eefd9713f485ed0ab6d8b305a291f102ec80eb0186e9fd6fa881258dab20eff716a1cd28000701bc01afe102000601bc01d720e5220cab06001901bc0111820102000010fb02000caf2a8b09861f9ef8d9cbb312dfaee8fa8508c2cfbbabeb069fe4f8a8d702ebc593e3f901da8ff2a2af72a0daaab133f7cbfbff1f94c797990ab1c2b2b309c3d8e28b08c9d1c3ef0396c8a0d902edf0c1a501f3f893cf61000601b90196c0a124faf7ab13fac0890aba899705a3ecbd02ecf6ef018795d96fcc8d2599af20eff716a8e927000701b901b0ed02000501b9013deb20e5220caf07001a01b901fa01020000000cbd2a9909861fc2a7ced48912f4cafbff9f08cca289e8b106a6eea9aab502eee0d8cdbb01dc86e8aebd73a285f3e334b2b19dad1fb7eaab9b0abda3b98909cebdbf9108d3ac8afd039a94bfdb02f18ed8ff01f68ca69d5d000501e90149e9abb325a4e2f114918beb0ac5f3f505a9e9c702f093fd0188aedb70cab725c3bd20eff716c28b28000701e901b4d702000601e901b120e5220cbd06001a01e901e101010000190118100e250201011912010e040603020112000000130305150318120c0a06021803150f0a102c000a01c0010cc12a9d09861fccb582b1fd12fad381b7cb08cf82e9b0c506a8f180bd9902efd6a3909701dccdaed6c173c78088df34c397a6f11fc1f4b0f70ac0d1bafd09d1c7fea508d68f8d81039b97ffb702f28584ab01f6db99a1018aca8ed14a8180ef25b0dd851497c6870ac9a4d905abc49302c2c1b70188dab770eec325cfc120eff716c9a70cd6f706c9cb03b5e301e5c3789d3ec520e5220cc10af709eb0983038101e701a5694d372321150f0b070503011310d9010101b600350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block2 (.nil))
      26 2220 0xb9f28fb09861cb3969396e311858da58dd50c95f79ac0cf07dfb4cb869b05d784b784c702cabc99828901c6a48f819f67eeacb7c12f9af1a4ef1ca9ddc9a909b8c9ede308d4df80bb07e5e4fadf02f1caaae902cccca8f501dddfe6bf64e5dd9142c2bbb121ccc9db1292909909c0ad8704e6af8d02cbdddf7aefe96bc0bd21e89f20eff714a4f9099cb705f5af0389bd0192000601bd019b1dc1230b9f06001a01bd01d301000601bd01a7298309861cc7b0fad2cb11919daffead0c9ecbebb5d707e4f68a96c305db89e5aa8f02cca7ae87c101c7b19bd1a768b8a0e1b92fbcbdb7f71cbdf1d4e109bfa5f1cb08daf3fee307ebaafee702f3d1aaa102ceb8ffcd01defdccc765adba8942f1e6a921e4be83129f84d109c78ecf04e9e4a502cdc9e77bc7a16bc0bd2280a720eff714b3b109a2ff05f5af038bd50190000601be01c31dc1230ba706001a01be01bb0100051093010bab298709861cd1beaeb0bf1197a5b5b6d90ca2f693f09b07e7d6e9ded705dd8cbcbcf302cd9cf8ca9d01c7f7e1f9ab68dd9af6b52fcda3c1bb1cc7fbdabd09c2d3f3bf08ddfebdf707ee8e80eb02f4d4e9fd02cfafaaf901dfccbfcb5d000601c10189bbe521f0b89712a5beed09cabfb304ebbef102cebfeb7bf2fd6bc0bd228cab20eff714bacd09a6a305f5af038ce12f000601c101d71dc1230bab06001a01c101050ed50113ab02000bad298909861cd6c5889fb9119aa9b892ef0ca58ba88dbd07e98799c2e105de8de886a502cdd7ddebcb01c89b858dad68efd880f32fd5d6c69d1ccd80ddab09c4aaf4b908dfc3ddc107efbfc1ed02f596c9eb02cfeac0cf01dff3f98d61000601c50195a6c321f6b5a112a8dbfb09cc97e504ecac9702cefaed7c88eb6bc0bd2292ad20eff714be9b09a7f505f5af038da72f000601c501e11dc1230bad06001a01c501aa010203000603ab01139902000bb3298f09861ce5d995eca711a3b5c0a7b10cabcae4e5a307ed98a8eeff05e191eae2bb02cf888dcfd501c984eec9b369a78fa0ad2feeefd4c31cdc8fe5f509c9aff7a708e493bc9f07f3d484f302f6dbe9b502d19c81d101e0eaa5d361000601e601b8e6dd2288acbf12b2b3a509d1a0fb04eef48902d0abf37ccab56bc0bd22a4b320eff714c98509aceb05f5af038ef92f000501e60138ff1dc1230bb307001901e6011398010200001e261815231c010901020a00000014140912050118031301013c020801021025000b039b01bf299b09861d8481b1868311b5cdd0d0b50cb8c9de94ef07f5bac7c7bb05e799f09ae702d1e8ed97e901cad8c1c1bf6a95fddfa130a1a1f18f1cfaadf78909d3b9fd8308edb2f9db07fbfd8aff02f9e6a8c902d3ff83d501e2d6fedf5c000501c50143ffe79122ac9afb12c5e1f909dbb3a704f483ed02d38dff7dcdc96bc0bd22c8bf20eff714ded909b6d705f5af03929d30000601c501bb1dc1230bbf06001a01c501f7010103000603bb0112dd02000bc929a509861d9da2f2b0e511c4e1de9da30cc3b3c3a79907fcacb6bbed05eca0ca89e102d48ee7becf01cc88f1a5c96af2af93d730cba188f91d93c785af09dbed81e508f58d97cd0882f4d08902fcaf87ef02d6a6f08301e49c9ea961000601d001bafce722ca8cad12d5f3bf09e3eda104f8a6ab02d5b5897ebaef6bc0bd22e6c920eff714f0df09bef105f5af0394fb2f000601d001ed1dc1230bc906001a01d001dc010200001a07020112110c01131c19131c0213000c06d401cb29a709861da2a9cc9fdf11c7e5e0f9b907fddce69ff705eda1f5d39302d4c9ccdffd01ccac94b9cb6b84ec9e9530d3d48ddb1d98cc889d09ddc482df08f6d2b7970884a6918b02fcf0e7dd02d6e285d901e4c3d7eb56000601e401c6e7c522d089b712d990cd09e5c5d304f993d102d5f08b7ed0dd6bc0bd22eccb20eff714f4ad09c0c305f5af0395c12f000501e40139f71dc1220bcb07001a01e401d7010100001e03020f0703481812130204021200050584010e03390415100815031814050c0d000701d401010700810000000bcf29ab09861dacb6fffdd311cdede6b1e50880bdc5e88b05efa4cce5f702d5bf97a2d901ccf2dae1cf6ba9e6b39130e4ba979f1da2d68df909e0f284d308f9dcf6ab088789938f02fdf4a7b902d7d8b18501e592caef5e000601d101debd8122dc83cb12dfcae909e8f6b704faee9d02d6e68f7efcb96bc0bd22f8cf20eff714fbc909c3e705f5af0396cd2f000601d1018b1dc1220bcf06001a01d101cd0101000010040102261f061512091716030113000803a00112c902000bd129ad09861db1bdd9eccd11d0f1e98dfb0881edf5cc9505f0a5f8afa902d5f9fcc48701cd95fdf5d16bbca3bdcf30eced9c811da7db90e709e2c985cd08fba295f50888bad49102feb687a702d893c6db01e5ba84b15b000501bb0144eaa7df22e280d512e2e7f709eacee904fbdbc302d7a1917f92a772b5db22fed120eff714ff9727000701bb01979302000601bb01951dc1220bd106001a01bb01c80102000012bf02000bd529b109861dbbcb8dcac111d6f9eec6a70884ced594a905f2a8cfc28d02d6efc786e301cddcc49dd56be19dd2cb30fdd3a5c51db1e596c309e5f787c108feacd589088b9dd69502ffb9c78302d989f28701e688f7b560000601e40181fd9b22edfae912e9a29309edffcd04fdb68f02d897957fbe8372dd87238ad520eff71586b326000701e401989f01cec76c993aa91dc1220bd50e001a01e401be01020000021818110b11023105020b0103010101100000000907030e401806121403010e07040e28000a01bf010bdb29b709861dcadf9b97af11e085f6dae90888dfe4c0c705f5acd29ea302d89ff6eaed01cec6add9db6c98d4f2853196ecb3eb1dc0f49f8d09eafc8aaf0982fcb3e7088fb2999b0380fee6cd02dabbb38901e6ffa3fb018aca8ed145a5bdb522fff28712f2f9bd09f388e304fffe8102d9c89b7fffcd739889239cdb20eff715919d0cd6f706c9cb0399f101e5c3789d3ac71dc1220bdb0af709eb0983038101e701a5694d372321150f0b070503011312af010101b5002b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xfcb02211306021701090f070f0119180d08020101121600051801c502030602020101075c5d1b24240d06050110050200000fc31900050601b50100050601a50100050601a3010005060197020100000f8d02080205061c26171916010d050103030110050f8b020300000f852200050601ff0100050601f70100052101e3020d02051008481844030157110708010110050ee1020300000edb1c00052201d702341319040e06181402010118140403040a06010114050200000ed51d00050601c70100050601bd020100000eb102010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block4 (.nil))
      36 188 0x11b90200050601ad0100051d019d021617011f060e0927181601020c05119b02030000119502010000118502422f15030104011702300e202f040e0511830203000010fd3700050601e30100051c01dd02062224030908040201141b0e0b01100005520110d10200050601cf0100050601c70100050601bd0100050601b90100050601af02010000109f0700050601ff0100050601f70100050601f1020100000fed020d01080c1b3218180903010901020e05021900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1399,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block5 (.nil))
      35 273 0x13e90200050601d70100050601bf0100050601b30100050601ad02010000139b0700052001fb02150403120419012b02021101051a0d020208140006018501df0100056501db0213050113062309150502111f0f0a0e0512d91400054601d1020c02090112042f16021b180e0a010e0512cf021b071503240902310d05020101010101100504000012cb020d120204180e100b0601320901090301100512c90203000012c10201000012b30223070a081701180f02060116021806070b01120502000012956700050601f90100050601e70201000011cd02021210071130180c0c02020806030301100511cb0203000011c102010403181601161202062a0403170101100511bf02033900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1399,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xfcb0206010d0a01182702070e220907010602101400051401c702083428150b030501010b03010c050200000fc31500051f01b7022f0d0c070a0601041415010217020e050fb51400052901a70100050601a3010005060197020100000f8d020601010101010c34641a35160c050f8b020300000f851e00050601ff0100050601f70100052101e3020d060201042d1704140e0e110601150410050ee1020300000edb1c00051601d7020d130516320b2e1008050200000ed51100050601c90100050601bd020100000eb102010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1399,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block7 (.nil))
      36 232 0x11b90200050601ad0100051f019d02050217081d080411041b180b06080e05119b020300001195020100001185020d091a130301012a0603070706020e0511833300053d01fd0100050601e30100053701dd0208110d0a02250b150101191109070a020301120502000010d3020123191d04031701170e04080c0510d10203000010cf3200050601c70100050601bd0100050601bb0100050601b101000506019f0201000010810700050601f70100050601f1020100000fef020c0e18160f2201181104030f0105020210050fed020403031306162048030b010201010e05042e00450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1399,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block8 (.nil))
      35 314 0x13eb0200050601d70100050601bf0100050601b30100050601ad02010000139d021f1808100f08191001070d0308010e05139b1a00052f01fb020116031802080a0471150a11070612011013000501a001e1020d05100c47030625130208010c0512df1200051f01db020e0f020106121818130202090f16030212020102140512d91a00054801d102120704031205010d1820020110082a07100512cf020c0804181812052a0718020708080e0504000012cb0204022f010b0d11130b011503050b06010101120512c90203000012c10201000012b3020b01050b061d02012e0101181206090106070101140502000012956b00050601f90100050601e90201000011cd020f0801181813050b06050230090d0201100511cb0203000011c1022226210202131e02140101010c0511bf02033500450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2105 0x10700810fc902000db92b830986148efca8c7d90992b8c0fdd706daa9b897f3038692eaff9d01ea8ba6ccab7acf8883b537de8fa4bb21b8bcafbd0b92e9babf0a9cfafcf709a9a9c9f903b4a8fefd038de398d301eed58ee576ffc5c55d000501af018c94b303001201af0187fd58e0c128b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01c801000609e301bb2b8509861491fbaca09b0993e6cea5f506dba98ee0890386ccefb7a701eaae8fd4b17ae1a6d6ef37e6b4bee121bdb98c870b94bdd9ad0a9ebdd7d509aadb8afb03b4e9f2c7038e9eaea901eef8ceff77919f9f54000501b201919dc903001101b201919dc758e0c128bebb18a5bd0c000701b201bc9b02000b01b201bb01001a01b201c5010005078801b902000dc52b8f098614a0f6bedae5099acd90ef8b06e0a7bfc8f70388ef85cfd901ebdc9cfccf7bbcbff891388feec29f21d6a8daf90b9ce2f3d30aa68b9dab09b1d2d08503b7aeb4b90390c69ad701f0aa908177e9dfe158000501b201aacbb703001201b20189b958e0c128dcc518b7c30b000701b201bee502000b01b201c501001a01b201b801000501b201af02000dcd2b97098614acf2cdbced09a085c6908306e4a699e9cf038ad797b08101ece7c19ce77c85bac5f938b183abb721ea9bcda10ba3b3ef8b0aac9688a309b798d48d03b9b282e10392b2f1af01f1b890e978b0c6c958000501ac01bef08f03001101ac0192dfe158e0c128f4cd18c5fb0c000701ac01c0ed02000901ac01200dcd03001a01ac01ae010200000fa702000dd32b9d098609a48fee88dd06e7a59dc291038c85a4d89f01edcffcb4f97cbc96c0a738c9f2faa921f991e2ff0ba8b0cbd50ab0de98bd09bbad979303baf4ddbf0393e4b2b101f2a2d1b778e5d3d758000501cf01ce8bd103001201cf01a0bf58e0c12986d318d0e50b000701cf01c2b302000b01cf01d301001a01cf01a601020000150807080e192f011f1e030701020e00000040171d020c08061701190a22000a0acf010dd92ba3098609a89a9681b706eaa4a19ad3038db3b280bd01eeb8b7cd8b7cf2f2bad538e2e2c99b228887f8dd0badada89f0ab5a6a8d709bfc1da9903bcb7b89d039595f3b301f38d9285799ae0e54f000501a901dda79303001101a90193e19d58e0c12998d918dbcf0c000701a901c3f902000b01a901d901001a01a9019f01010000000ddf2ba9098609aca4bdfa9106eda3a4f395038ee1bfa8db01efa0f2e59d7da9ceb58338fbd2988d2296fe8ebb0bb2aa84e90ab9eeb8f109c3d69d9f03bdfa92fb0396c7b4b501f3f7d2d379cfedf33feba48b22ecc2d511b4c48361000d01ac0194a1fb58e0c129aadf18e6b90c000701ac01c5bf02000b01ac01df01001a01ac0197010100000f8302000df12bbb098609b8c3b5e49f06f6a0affcdb0392ebe7a1b501f1daa4add37ecde2a48d39c6a184e322c3e0cfd50bc1a09ac70ac7c6e9bf09d093e6b103c2c2a395039adbf7bb01f6b794bd7aef959d40ae8583239a959b11c6debb64000d01a40195e49558e0c129e0f11986f70c000701a401ca9102000901a4011f0df103001901a4010f820200050589010df72bc1098609bccddddcf906f99fb3d59d039499f4c9d301f2c2dfc5e57f84be9ebb39df90d3d522d2d6e5b30bc69cf7910acc8ef9d937000601a101c484fdf301f7a1d58b7ba4a2ab40c9edb523a9b0dd11cea9bd19000e01a101a4f358e0c129f2f71991e10b000701a101cbd702000901a1011e0df703001a01a101fb01000506c701f702000dfb2bc5098606fb9ee0e5c903958dfdb9e701f388b1d5f17fa8fbc5af39efdb88a122dcd09ec70bc9c5b4ed0acf94af9534000701a10186e58701f7e8d5bf7bc7d5df40dcb38123b3c38911d3b0e918000e01a101d08758e0c129fefb1998fd0b000701a101ccdb02000b01a101fb01001a01a101f601000501a101f502000dfd2bc7098606fc9eb7addf0395c881f1f101f3ab9addf77fbb9a98e939f880a2c722e1ccfb910bcb99d3db0ad0d789f334000601a201c5c7d8d101f88c95d97bd9afb940e5d5e723b8cc9f11d5f4bf19000d01a30196e5d158e0c12a84fd199ccb0c000701a301cd9d02000a01a3010dfd02001a01a301f4010200000ee702000e892bd3098607829cbedee30398a49cc2ad01f4fc918e9b0180a8d28dc53aa9dfc0ab22ffb9a6cd0bd5938cef0ad9e7aaa73b000601a001c8cd8e8d01f9e196f509000601a0019da6cb23d783a311e58ac30b000d01a00197e78d58e0c12aa98919b29f0c000601a00103d0a903000b01a0018901001a01a001e601000503fc010e932bdd098607879aefc7d1039ac6b2dadf01f6aa9eb6b9018183ebaee73ad399c3e92398a8f5bf0bddb8a7950ae1b4effd32000601c201cb91cfff01fb92d7f709000501c20141cbd4c923f0b19111f1dcf10c000d01c20198d2ff58e0c12ac79319c4a50c001201c2011d0e9303001a01c201db010100000d03021805265f36180c0b020c0000003d22060201040d0c110c0e0302010e24000a02bb010e9f2be90986039da2cdab9b01f7fb94e6dd0181f1a3a3c33b84f8e1cd23b695a0fb0be7b1e0a90aeac590b12c0006019701ce9785bb01fce7d99309000601970183a5ad248ee8951280f2f50b000d01970199d4bb58e0c12aeb9f19d9f90c0014019a019f01001a019a01cf010100000ec702000ea72bf1098601f986b986f50182ba9df1ab3ba68dcae523ca8893a30bee82dbe10af0cffba907bdc99da503d09ad3e301fdf5d9fb0188e5f1f342a8b0c524a38ced128b81cd098fa9dd0492cd9302beaea5019aaae36a8fb72b83a720b9e513bca30cd6f706bee102f9cf01e2c976d735f920af1c0ea70ae509eb0983038101e701a5694d372321150f0b07050301130ec60102019d00390101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block10 (.nil))
      32 2754 0x118d02000cbd2a8709861f8eb3c6929b12d5b8c3d7dd08be8e87bf93069cbdc19d9f02ea84d7eab101d99cb4d9b771e49bcda933dc8cc6871f8487c3d10aac82c19b09bed383b308d3ac8afd0394f1819102f18ed8ff01f2f780d75b000501b90149e9abb324e7aed314918beb0ac5f3f505a186d514000601b901ce9170cab725c3bd20b9e516c28b0e000701b901b4d702000601b901b120af220cbd06001a01b9018c01000607aa01c12a8b09861f98b0a7e3f712dbb6cb88e108c0eaa28fcf069ebceeadcb02eaf8e0dac501d9e286e9c37288d8f49d33ecd6fad31f8e80fce50aafaafef709c1d8b8ef08d68f8d810395f2e8a502f28584ab01f3c4f1e356000601bc018180ef24f3958f1497c6870ac9a4d905a2deb913000501bc0186f9a570eec325cfc120b9e516c9a70f000701bc01b5e302000601bc01c520af220cc106001901bc01118502000504b501fb02000cc72a9109861fa7abba9ec112e4b3d692a708c4f4ca88a906a1bbf2868d02eca6ee82e301dacac281d572bfb4eecb3485c6c9c51f9cf792c30ab4a7dbc109c6a0c98908daa3d0870397b5c38302f3b6c5ad01f4b9dbb55a000601bc01a4c1892584eee914a19db10aceadef05a5a28f13000601bc01ba8371a4d525e1c720b9e516d4910e000801bc01b501000601bc01e320af220cc706001a01bc01fa0102000010f702000cc92a9309861faca9eb87af12e7b2d9eae908c6a2d7b0c706a2bbc8cea302ece0f2baed01daedab89db72d1d3c285348debe3eb1fa1f3ef8d0ab5fbfaaf09c7e3a3e708dbd591890397f6b6cd02f3f1db8301f4e0d3fb60000601bd01b0abe7258ae28714a4babf0ad086a105a68e8113000601bd01cfcd71b6db25e7c920b9e516d7df0e000701bd01b7fb02000501bd013eed20af220cc907001a01bd01f60102000001070081000ccd2a9709861fb6a6ccd98b12edb0e19bed08c8fef2818306a4baf5decf02edd4fbab8101dbb2fd99e772f690e8f9349eb698b71fabeda8a10ab9a4b88b09cae8d9a308deb8938d0398f89de102f4e886af01f5aec58761000601bc01c881a32596c8c314aaf4db0ad3b78505a7e5e513000501bc0187fae171dae725f3cd20b9e516defb0f000701bc01b98702000601bc018120af220ccd06001a01bc01ef01000502f501e502000cd32a9d09861fc5a1df93d512f6adeca5b308cd8999f9dd06a7b9f9b79102ef8388d39f01dc9bb8b1f973acece3a734b7a5e7a91fbae3bdff0abea194d509cfb0e9bd08e2ccd693039abaf8bf02f699c7b101f6a3aed95a000601b901ebc1bd25a8a29d14b4cc850ad8c09b05aaa9bb13000601b901bbbf7290f92685d320b9e516e9e50e000701b901bad902000601b9019f20af220cd306001a01b901e401000602f501d52a9f09861fcaa08ffcc312f9aceffdf508ceb7a7a1fb06a8b9cfffa702efbd8d8ba901dcbea1b9ff73bf8bb6e134bfcb81cf1fbfe09ac90abff5b3c309d0f3c49b08e3fe9795039afbec8902f6d4dd8701f6caa79f56000501bc014af7ac9b25ae95bb14b7e9930ada98cd05ab95ad14000501bc0188d18972a2ff268bd520b9e516edb30f000701bc01bb9f02000601bc01a920af220cd506001a01bc01e101000507af01d702000cdb2aa509861fd99ba2b78d1382a9fb87bb08d2c1cf9ad506abb8d3d7e902f0eb9ab3c701dda6dcd29173f5e7b18f34d8bad0c11fced6b0a70ac4f2908d09d5bbd4b508e892da9b039cbec6e702f8869e8901f7bf90f10188e5f1f34b9aecb525bfef9514c1c0bd0adfa1e305add98373000601b80191e772d991269ddb20b9e516f89d0e000701b801bcf102000601b801c720af220cdb06001a01b801d601000507a5010ce52aaf09861ff29396c3b31391a58dc28508d9a891e3eb06b0b784c0d702f38db0cbf901ded4e9faaf74d180d2b13581f4d3ff1fe7c5ff990acd97aab309dd899a8b08ef8a9fa5039f8388d902faae8ab701f981ebcf71988e815b0006079f01b3f902000801b20105b1f4bd04000501b20189fdd973b3af26bbe520b9e5178aa30f000701b201bfcf02000501b2013ff920af220ce507001a01b201c501000601b201f92ac3098613af9bb2b79908e6f596f69706bab3e692b302f7d1dcfcdd01e1b184caeb7687b394f535d4e8dafb2099a59cfd0adde1deff09eca4a5b708fcf9a9b903a48c8cbd02fefde39301e5e588a572c98f853feba48b248184dd5c0009038c01fcd2df030005038c018bd5bd74e7eb26f7f920b9e517aeaf0f000701ae01c58b02000601ae01dd20af210cf906001a01ae01a501000505ea010cff2ac9098613b898bdc0df08eaffbeeef106bdb2e9eaf502f8ffeaa4fb01e299bfe2fd76be8f8fa335edd8a9ed20a89bb2db0ae2debbc909f0ecb5d107bdc99da503a5cee79b02bf98b4b701a4ddb4895786d48f2dccd0d116ffd2b70cb7e7b905e6ec8103a4c2d1018c969b7fe59558e0c12789ff17b99979000701db01c6dd02000501db0140fb20af200cff07001a01db019b010100001805070408180f040401181b01021201100000000706030513052f55232a0a1104010e28000a08aa010d832acd098613be96c4f1e308eddbd9bfad06bfb296fba102f9f3f3958f01e2df91f38976e2ccb69735fea2deb920b294ebef0ae686f9a509f3f1eb8d0983f0eec303a6d0ceaf0381a5cfc101e796c9a773a1cfc755000501b20183b5e303001201b201c1af58e0c127968317c0b50b000701b201c7e902000601b2018f20af200d8306001a01b2019501010000109302000d852acf098613c195c8caa508ef89e6e7cb06c0b1edc3b702faadf7cd9901e381fafb8f76f4eb89d13686c7f8df20b791c8b90ae7db989309f5b4c5eb0985a2afc503a791c1f90381e0e59701e7ba89c173b3a9a15e000501af0188e6a503001101af018cd6f958e0c1279c8517c4830c000701af01c8af02000501af01419920af200d8507001901af01109202000505c2010d9d2ae7098613e589f4f0bd08ffb386cab306ccadfca5bf02ffe6acee9101e6a3e7dbd778cfdaf38936ea86b4a720f2ea9fb10afbce8abb0a87d586d30995f4bbdd03ad9cacf10387a6e99f01eae48bf97587ddd955000501af01c9acbd03001101af018ed9f158e0c127e49d17efab0c000701af01cef702000501af01429120af200d9d07001a01af01ef01010000000da12aeb098613eb87fca1c109828fa19aef06ceada9b5eb0380dab5dea501e6e9b9ebe378f49899fd36fad0e8f320fce3d8c50afef6c8970a8adabc8f0998d7bde103ae9e948503889d94cb01ebab8cad75ab918d3feba48b23d48d62001301b201858558e0c127f0a117f6c70b000801b2018301000b01b201a101001a01b201e9010100000fe702000da32aed098613ee86fffa830983bdaec38d06cfacfffe81038194ba96af01e78ca2f3e97986b6edb73782f683992181e0b58f0b80cae7850a8c9d96ed099a88fee303aedf87cf0388d8aaa101ebceccc775bceae75e000501b201d4afc103001101b2018f9acf58e0c127f6a317fa950c000701b201d0c902000b01b201a301001a01b201e6010200000fd902000dad2af7098613fd8292b4cd098aa3f18ca306d4abb0e6ef0383b6d0aee101e8bab09c8779e1d08ed937acb086d7219ad084810b88f081ab0a93eadcc309a180c3ed03b1a3c9c1038b8096cf01ed808dc97695aba93feba48b21edddaf11b4c483098fa9dd0492cd9302beaea5019086c158e0c12894ad188c9b0cd6f706bee103b8cd01e2c976d735f920af200dad0ae509eb0983038101e701a5694d372321150f0b07050301130fd8010201b5003d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block11 (.nil))
      31 2602 0x2001240c030e09013a270a0b000a1282010bcf299909861cfc8cc98af911b0edf8d3af0cb597d696fd07f3a6ab9aa105e5cfa89be502d18ce3de8b01caa1a29eed69f985dfb330948e9fdd1cf2bbdfeb09d0e99ff908eafe8581088789938f02f8ffacab02d7d8b18501e2999acd5d000601c101debd8122a2ece112dfcae909e8f6b704f2d8d702d6e68f7dabab72a28522f8cf20b9e514fbc926000701c10196cd02000601c1018b1dc1230bcf06001901c10113830101000012ff02000bd1299b09861d818af9f3e711b3ecfcabf10cb7a9a1fae307f4d4b8c2bf05e6cefee3fb02d1c6e8969501cac48ba6f36a8ba4b2ed309cb3ba831cf7b8bcb509d2bdbee708ecc0dfdf0888bad49102f9c09ff502d893c6db01e2c0939367000501be0144eaa7df22a8dfff12e2e7f709eacee904f3c4c902d7a1917dc0f56a8fb722fed120b9e514ff9727000701be01979302000601be01951dc1230bd106001a01be01fe0100050d98010bd5299f09861d8b87dbc5c311b9eb83dcf50cbbccb9c2af07f7b0d392fb05e8ceabf4a702d2baf186a901cb89ddb6ff6aafe1d9e130acfdeecf1d81b1f5c909d5e5fcc308efc6959b088b9dd69502fac2878902d989f28701e38e849f5d000601b80181fd9b22b4c6bb12e9a29309edffcd04f59cad02d897957dec896a8fb7238ad520b9e51586b326000701b801989f02000601b801a91dc1230bd506001a01b801f301000601b801db29a509861d9a82ee808d11c2e88ee6bb07fbbafb8bd505ebcdafcce902d3e8feaec701cbf298cf916ae6bdd48f30c5edbdc11d90a88ba709dae2d98d08f48ea5b5088fb2999b02fc84e1e702dabbb38901e482edf156000601b801a5bdb522c6a09512f2f9bd09f388e304f7e08302d9c89b7eace76a8fb7239cdb20b9e515919d26000701b80199f102000501b8013ac71dc1220bdb07001a01b801e301000507ad010be729b109861db7f992f5a111d4e2a4f9c70883cfcafd8905f1cbb6fded02d6c598ff8301cdc38effb56bd3f5c8eb30f7ccdba51dae94b6e309e4dc92a108fd9ec5e90897db9fa702ff8a97a302dd9eb58d01e5ecc19557000501bf0145ecbde922e9d3c91386a89109fd9b8f04fce7af02dcaaa77faea36ac2b523c0e720b9e515a6f127000701c0019d9502000601c001831dc1220be706001a01c001c5010103000604b80112a902000bf329bd09861dd5efb7eab511e6dcbb8cd3088be49aeebd05f7c9beaef102d9a1b3cfbf01cf9485afd96cc1adbdc731a9abf9891dcc80e29f09eed5cbb50986aee69d08a084a5b303828fccdf02e081b79101e7d694b95b000601bc01b3be9d238d86fd1399d6e50a87adbb0581eedb02df8cb30180afdf6baed923e4f320b9e515bcc527000701bc01a0b902000601bc01bf20af220bf306001a01bc01a801020000129702000bfb29c509861de9e8fb8ded11f2d8c9eedb08919cd08fb505fbc898cfc902db89c5afe701d09fa9cff16d8aa88baf31cac0e2a11ddff3d4c709f5a6c6ed098cb9d19508a5caa9bb0384939b8702e1ee8de901e8f1f6d160000501bc0146e2e99523a4d3f513a6cb9d0a8e8f8305859ea302e0f8bb018186876bf6f123fcfb20b9e515cafd28000701bc01a2d102000501bc013be720af220bfb07001901bc0112960102000011fb02000c8729d109861e87dfa083811284d2e081e70899b1a080e90681c6a080cd02dde5e080a301d1f0a080956df7e0808b31fca080851dfde0808309ffa080810995c9f1c908adf3afc7038798d0c302e4d18fed01eadbc9f561000601bd01a9e9c923c887a913b9f9f10a98a1af058aa5cf13000601bd0187c36ce39524a18720b9e515e0d10e000701bd01a5f502000601bd01a320af220c8706001a01bd01fa0102000001070081000c8d29d709861e96dab2bdcb128dcfeb8bad089dbbc7f9c30684c5a3d98f02df93eda8c101d2d8db98a76eaebbfab932958fcef71e8cd695e10a849cdccb099a9281e308b287f2cd0388dbaba102e682d0ef01ebd0b3c761000601b901cda9e323d9e18313c3d19b0a9daac5058ce9a513000601b901c8a16d99a724b38d20b9e515ebbb0e000701b901a7c702000601b901c120af220c8d06001a01b901ed0100060699019129db09861ea0d7948fa71293cdf2bcb108a097e2c9ff0686c4d0e9bb02e087f698d501d39eada8b36ed2f9a1ad32a5da83c31e96cfcef50a87c59aa7099d97b79f08b4eaf4d10389dd92b502e6f8fc9b01ec9ea4d356000501bc0147e4ff9f23e5c7bf13ca8bb70aa0dba9058ec18914000501bc0182f3b56dbdb324bf9120b9e515f2d70f000701bc01a8d302000601bc01d520af220c9106001a01bc01e50101000011d902000c9729e109861eafd2a6c9f1129ccafdc5f708a4a28ac2d90689c3d4c1fd02e1b683c0f301d486e8c0c56f89d59bdb32bec9d2b51ea5c5e4d30a8cc1f6f109a1dfc7b908b8ffb7d7038b9fed9302e8aabd9d01ed938ea560000601b90188bfb923f7a19913d3e2e10aa5e4bf059184df13000501b90183b4936df3c524d19720b9e515fdc10f000701b901aaa502000501b9013cf320af220c9707001a01b901d801020000000c9f29e909861ec3cbe9eda912a8c78ca7ff08a9dabfe3d1068dc2aee2d502e39e95a19b01d5928ce0dd6fd2cfe9c332dfdebbcd1eb9b8d6fb0a9392f2a909a7eab2b108bec5bbdf038da3bbbb02ea9793f501eeaef0bd5d000601eb01b7eab1248eee9113e0d7990aacc6870594b4a713000601eb018abb6ebbdd24e99f20b9e5168bf90e000701eb01acbd02000601eb019b20af220c9f06001a01eb01c7010100001808020d012b051817040102060304020202120000001604011814032e0201200f01030909020101122e000a04b2010ca329ed09861ecdc8cbbf8512aec593d98308acb6dab48d068fc1dbf38102e4929e91af01d5d7def0e96ff78d90b732f0a8f0991ec3b2908f0a96bbb08509aaefe7ed08c1a8bde3038ea5a2cf02eb8dbfa101eefce1c957000601b901cfbfed249ad4cd13e791b50aaff6eb05968c8b13000501b90184b5cf6edfe924f5a320b9e51693950f000701b901adc902000601b901af20af220ca306001a01b901bf01000601b901ab29f509861ee1c28ee2bd12bac1a2bb8b08b1ef8fd5850693c0b693d902e5faaff1d701d6e383918170c087de9f3391bdd9b11ed7a582b70a9d8cabbd09b0fad2e508c6eec1eb0390a8f0f702ecfa95f901f098c3e156000501b90148feeae524b2a1c513f485ed0ab6d8b30599bbd314000601b9018bf76fa881258dab20b9e516a1cd0e000701b901afe102000601b901d720af220cab06001a01b901af01000501b9010caf29f909861eebbef0b49912c0bfa9ec8f08b4cbaaa5c10695bfe3a48502e6eeb8e1eb01d7a8d5a18d70e4c5859333a2888dfd1ee19ebbcb0aa0b4e99909b48088a108c9d1c3ef0391aad88b02edf0c1a501f0e6b4ed0188e5f1f34996c0a124be888113fac0890aba8997059b93b702beaea50185b78b6fcc8d2599af20b9e516a8e90cd6f706bee103b0ed01e2c976d73deb20af220caf0ae509eb0983038101e701a5694d372321150f0b070503011311a7010101b6003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block12 (.nil))
      25 2213 0x14c502000b8f28d909861bdcc0aeefb910d18d82c2ef0bf0e4dd9dbd07c7e38192e105c5d9d696a503faf6f4b4bf02c2cbd5dbcb01c1c7809dad65b1b0f0f32e8ae7d69d1bd3a4cdab099be1c4b908baa7adc107dad8f2cf02e8e2b9eb02c8f2fbc501d8bb898d62b28fe341e3e5c120e685a111f8a7a909b2e9f704d7dc9702c885cf77f8eb6a8fb721b88f20b9e5148889098fa705f5af03858d019b000601d901cb1dc1240b8f06001a01d901c4010200000c05070131162e0301091b0d0c12000a11a8010b9328dd09861be6bd90c19510d78b89f3f30bf587f4e58907cabf9be39d05c7d983a6d103fcada6f78302c3bfdecbdf01c28cd2adb965d5ee97e72e9bb28ae91bdd9e86bf099f8a829508bdace2fd07ddbbf4d302e9e4a0ff02c9e9a6f101d988fa9962d5c39741fbbafd20f1ebdd11fee1c509b69adb04d9b3fb02c8fbd378a3ff6a8fb721c49320b9e5148fa50992cb0191000501e0019901000601e001df1dc1240b9306001a01e001b70101000019052e021813020316060f02030208020c011218000704d90114b102000b9528df09861bebbbc1aa8310da8a8dccb50bf799c0c8ef07cbeda98bbb05c8d8d9eee703fd88c098a502c3f9e383e901c2afbbb5bf65e88ceba12ea3d7a58f1be29ae38909a0dea18308beefbddb07deedb5d502eaa594c902caa4bcc701d9aff2df62e79cf14287a5db20f7defb1281fed309b7f38d04da9fed02c9b6d578b9c96a8fb721ca9520b9e51492f309949d05f5af0386df019b000601bd01e91dc1240b9506001a01bd01b001000609ad019928e309861bf5b8a2fbdf10e08894fdb90bfbbcd890bb07cec9c3dbf705cad886ff9302c4edebf3fd01c2f58dc5cb668cca92952eb4a1d9db1bec949c9d09a486dedf08c1f4f39707e1d0b7d902eba6fbdd02cb9ae7f301d9fde3eb638ad0a5429efb972183c5b71288b8ef09bba3f104dbf7d102caacd978e4dd6a8fb721d69920b9e5149a8f0997c105f5af0387eb0190000501c20137fd1dc1230b9907001a01c201a30101000001070081000b9f28e909861c84b3b5b6a910e985a086ff0c81f1bbbbed07d2d3ebd4d105cdd78ad7d502c69bf99c9b01c3ddc8dddd66c3a68cc32ecd91a8cd1bfb8ab1fb09a983bba908c6bd83b107e5e4fadf02ece9d6bb02cccca8f501daf2cdbd67000601d501c2bbb121959f911292909909c0ad8704debba702cbdddf79a5bb6a8fb721e89f20b9e514a4f9099cb705f5af0389bd2f000601d5019b1dc1230b9f06001901d501148f0101000002020201100a23780d32150212000909aa01f702000ba728f109861c98acf8d9e110f581aee9870c8ab7eacb8507d88ca0f5c905d1d5e4f8ad02c8848afcc301c4e8ecfdf5678ca0daab2eeea691e51c8efda4a309afd4b6e108ccc7eea907ebaafee702eeeda4e302ceb8ffcd01dc8eafd560000501d70142f1e6a921acec89129f84d109c78ecf04e1eaef02cdc9e779fbe36a8fb72280a720b9e514b3b109a2ff05f5af038bd530000601d701c31dc1230ba706001a01d701f6010200000a090d1a151a2e010402080705010e14000807d301eb02000bab28f509861ca2a9daabbd10faffb69a8b0c8edb8292d107dae8bbc68505d3d59288d902c8f893ecd701c5aebf8e8167b0de819f2efef0c6b11c98f6ddb709b2fcf4bd08cfcda3e507ee8e80eb02efef8bf702cfafaaf901dcdca0e160000601c10189bbe521b8d2c512a5beed09cabfb304e3c2d302cebfeb7aa6f76a8fb7228cab20b9e514bacd09a6a305f5af038ce12f000601c101d71dc1230bab06001a01c101ea01000501c101e502000bad28f709861ca7a88b94ab10fdfeb9f2cd0c90eccdf6b707dc96c8eea305d4d4e8d0ef02c9b298a4e101c5d1a8968767c2fcd4d92f8795e0d71c9df3ba8109b4d193ab08d18ffec307efbfc1ed02f0afffc102cfeac0cf01dd8399a760000601c10195a6c321bec5e312a8dbfb09cc97e504e4aec502cefaed7abcc16a8fb72292ad20b9e514be9b09a7f505f5af038da701cec76c9938e11dc1230bad3b001a01c101e40102000013d302000bb328fd09861cb6a39dcef51186fbc4fc930c97a1b1a1e907e0a0f0e6fd05d7d3eca9b102cae0a5ccff01c6b9e3ae9967f9d8cf872fa085afc91cace9cfdf09b9cdeff508d5d88edd07f3d484f302f1f2da9f02d19c81d101ddf882f966000601be01b8e6dd21d09fbd12b2b3a509d1a0fb04e6f29b02d0abf37afd9f708ed122a4b320b9e514c98526000701be018ef901e2c96c9938ff1dc1230bb30e001a01be01d201000504d1010bbf298909861cd499c2c4891198f5db8f9f0ca48af7f8cd07e8b5c0d8b105ddd1f3dab502cdbcc09dbb01c88ad9debd68e790c3e32fd1e4cdad1ccad5fb9b09c3c7a98908dee8af9107fbfd8aff02f4f88fdb02d3ff83d501dfe1d69d5d000501be0143ffe79121f3d2f112c5e1f909dbb3a704ebf9c702d38dff7bfedb7184d522c8bf20b9e514ded927000701be01929d02000601be01bb1dc1230bbf06001a01be01af01010000000bc9299309861ced91b6d0af11a7f0edc9e90caee2f2ebcb07ef9c83a1c705e2d0a4c3a302cfded6b5ed01c9b8e786db69c2a9e5852ffb9ed0eb1ce3c5ca8d09cbecc3af08e6b5f4e70882f4d08902f7bcd1cd02d6a6f08301e1a4b0fb63000601d501bafce72291938712d5f3bf09e3eda104f0958102d5b5897ceacd71e78322e6c920b9e514f0df26000701d50194fb02000601d501ed1dc1230bc906001a01d5019301010000140505302d021904110215050c12000701c601138f02000bcb299509861cf28fe7b99d11aaeff1a2ab0cb0f4becfb107f0ca90c9e505e3cffb8bb902d098daedf701c9dbd08ee169d4c8b8bf3083c3eb911ce8c2a6d709cdc0e29d08e7f8cfc50884a6918b02f7fdc59702d6e285d901e1cba9c10188e5f1f344c6e7c5229786a512d990cd09e5c5d304f180f302d5f08b7d809771fad922eccb20b9e514f4ad0cd6f706bee10395c101e2c976d739f71dc1230bcb0ae509eb0983038101e701a5694d372321150f0b0705030113138e010201bf002b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 167 0xfeb0200050601e90100050601db0100051f01cb0268071d04180c240e0a10081206010e050fc9020300000fc71a00050601bb0100050601b10100050601a90100051e01a102120502011c2c110501012b01070e070110050200000f99020100000f851f00050601fd0100050601f90100050601f70100050601e90100050601dd020100000ed10205041809070104030e1a0b1301020e050200000ec902011f00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block14 (.nil))
      36 156 0x11db0200050601cb0100051c01c302111817011818071b0c010904010c0e0502000011b31700050601ab01000506018f0201000011870700050601fd0100050601f90100050601f10100050601e70100050601e30100050601d90100050601c90100050601a701000506019f02010000109902030503020119170117610e02070f2f08010312050200001095020100000ff102012900450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1381,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block15 (.nil))
      35 217 0x14930200053c01fb0215330e0211020a031701180511010101100513f71600051b01ed021305021611060330161a020a03020107100513eb1600053301e70100050601d50100050601b3010005060197020100001391021e03010e060a141314020601320f05031005138f1c00051d018702070b0401191305184106010f020202010201120513850203000013811e00050601f70100050601e70100050601c90100050601ab0201000012990700050601fd0201000011f1021b0534390f150201140102020c0511ef0203000011e702012000450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1381,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xfeb0200050601e90100050601db0100051d01cb020d01051f1311380f0c0111080c050fc9020300000fc91800050601bb0100050601b10100050601a90100052001a1021c0103140430070a040306020e1703090f0112050200000f9b020100000f852100050601fd0100050601f90100050601f70100050601e90100050601df020100000ed1021c031904080c25040403060e041701090a02020214050200000ec902012500430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1381,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block17 (.nil))
      36 192 0x11db0200050601cb0100051e01c302080a1d022f160f0c0b0d0801040308110006018a0111b30200050601ab01000506018f0201000011890700050601fd0100050601f90100051f01f302670c0518180e16080418110717020e0510f11400052f01e70100050601e50100050601d90100050601c90100051d01a90220291b1105012d03120103040c0510a702030000109f02010000109902030231701905020f09170102070d020110050200001095020100000ff102013e00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1381,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block18 (.nil))
      35 257 0x14950206172a06011106191001010401020e0514931500051d01fb02130421170116180101180d080c0703020301120513f71800051901ef020e18180d026908020d01102009100e0513eb1400052f01e90100050601d70100050601b301000506019702010000139102070317010d4f1309050d06010c05138f1800051b01870206150201180e0a5f0b0d190710030e09100513850203000013811c00050601f70100050601e70100050601c90201000012ad02010e150c19110501012f010b05010404100512ab0203000012992200050601ff0201000011f10273051808100b0d17012907020d0502010101120511ef0203000011e902012600450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block13 (.cons rankEight1155Head1259component_07Block16 (.cons rankEight1155Head1259component_07Block19 (.nil))))
      15 600 0x77401fb020e0305321c1310091703070106090e11000d7601020c0218300b0c01181205030f0601011011000a740122250118180a07070c0c150c020c01011011002472019f0100051e01f902172708020e040612030201320b0a0101100502000014c90201000014bb0206190c03320202150624020901010e0514b93200051901b502060e090117012d020123030f070d0e0514b10203000014a7021b000b03d5010e03cb01159b02000af728c109861ba0d3e5859110ad98d69cd70bd791cfeff507b7b9e1aff905b9ddc7b49d03f2b0c5a5a702bd93a0bad302ab83c396b101bea593bce563d6c187bb2da7a99ad51b97cbf6b30987eed29108a886ecd907ca86e6b702e2d7cef302c3acf7bd01d4e7e2c560dddbab40d5e4d9209f9eb911d1ca81099ec59f04cdcdbf02c2c1b775f5f36a8fb720eff720b9e513dce108fbcf05f5af02fec501a1000501f30136d31dc1250af707001901f301159a010200006e0503022d02010e06041701170113120109010114000000060a04013c140d031803150f05050e2d000a01ca010b8128cb09861bb9cbd991b710bc93e8d7a10be1e9cae2f307bea0a3f98f05bedbf89d8b03f5f8c3cbd102bfb5b6d38501bfd3a0e58364b1daa8dd2dd0e39e931bb0bbc5a5099093ecb708afd4b2af07d0feabc102e59c90e502c5d4e3eb01d6aabda361b69bed4190faaf20bcdecf11e1dbc709a6ff9904d1e8f902c4e8c176e1e56a8fb7218e8120b9e513eee70983e905f5af0381a301cec76c9937851dc1240b810ae509eb0983038101e701a5694d372321150f0b070503011314f5010101c0000d0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1800 0xfbf02000dcd2b8f0986149de78cb6a5099997cbbbcb06dfa2aee7b70388b2c3e99901ebb7f5bf8f7ba9bdc5d138879bfcdf21d190e4b90b9b85cc930aa4c099eb09b798d48d03b6eaddf90392b2f1af01f1b890e977d7a5a159000501b201bef08f03001101b20191f2f958e0c128f4cd18c5fb0c000701b201c0ed02000b01b201cd01001a01b201be01000506d801b702000dd32b95098614a6ddc3bafb099d9ef08f9506e29f96bea90389dfd0858701ec9fe39cd17bdff0f6cf389ff9938121dffbf1e70b9ffed0cd0aa984f8f509bbad979303b8aca8a70393e4b2b101f2a2d1b7788c8aff58000501a901ce8bd103001201a901b3a758e0c12986d318d0e50b000701a901c2b302000901a901200dd303001a01a901b601000606cd01d92b9b098609a1a694e2df06e59bfe959b038b8cdca0f501ed87d0fa937c96a4a7cd38b8d6a9a321eee6ff950ba4f7d5870aadc9d7ff09bfc1da9903b9edf2d5039595f3b301f38d928578c0f0dd4e000501a901dda79303001101a90192f3d558e0c12998d918dbcf0c000701a901c3f902000b01a901d901001a01a901af01000601a901df2ba1098609a5adb9b6a906e898e5ec8d038cb9e8bce301edefbed7d57cccd7d8cb38d1b3bfc521fdd28cc30ba9f0d9c10ab28eb78909c3d69d9f03bbafbd830396c7b4b501f3f7d2d378f5d6bb3fbbf99322ecc2d511a7cfcb5a000d01a90193b48358e0c129aadf18e6b90c000701a901c5bf02000b01a901df01001a01a901a70100050c89010df12bb3098609b1c3a7b18706f18f9cf0e30390c18d90ad01f0a787f09b7deff1ebc5399bcb82ab22aa93b4cd0bb8dbe6ef0abfdcd4a709d093e6b103bff49c8d039adbf7bb01f6b794bd7a9487d53ffea8cb239a959b11b9dcc35b000d01ab0194f58d58e0c129e0f11986f70c000701ab01ca9102000901ab011f0df103001a01ab019101010000010700810f8b02000df72bb9098609b5cacc84d106f48c84c7d50391ee99ac9b01f18ef5cddd7ea6a59cc339b4a898cd22b8fec1fb0bbdd4eba90ac4a1b3b144000601a701c1b5e6bb01f7a1d58b7ac8edb34099fcad23a9b0dd11c1a1f519000e01a701b5bb58e0c129f2f71991e10b000701a701cbd702000b01a701f701001a01a7018a010200000f8702000dfb2bbd098609b8a4e4bcad06f689f4aca10392e1cc948f01f1d4948c897ecac7bd9739c4e6a7b922c2f0caef0bc0faeea50ac7a4c88d40000701a401b6edaf01f7e8d5bf7aec86c740acb49923b3c38911c6a5c118000e01a401e0af58e0c129fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a4018601000502c6010dfd2bbf098609b9d1f0d89b06f788ec9ec703939ba5c88901f1f6e3ab9f7edcd8cdc139cd85aeef22c7e9cfa90bc2cdefe30ac8e692bb37000601a101c2f7b0e901f88c95d97afdd39140b5d08f23b8cc9f11c8e7a719000d01a20195f5e958e0c12a84fd199ccb0c000601a20103cd9d03000901a2011e0dfd03001901a2010f8302000502c201f702000e892bcb098606fd82bbccab0395f5bdffe501f3c6bee6a37fc9bfafbd39febfdbb322e5bfea850bccbff8d70ad1efd0cf34000601a001c5fac5c50290aff6c309000501a00140ecf7d323d783a311d7f28b0c000d01a00196f6c558e0c12aa98919b29f0c001401a0018901001a01a001f601020000000e932bd509860781fd9387e9039895fd83c701f4f3cb82910180a495818f3aa7db80c122fe9d80a70bd4df808d0ad9b7c4b5380006019d01c8bd96e701fb92d7f7090006019d019b83a123f0b19111e4bb890b000d019d0197e1e758e0c12ac79319c4a50c001401a0019301001a01a001eb010100000edf02000e9f2be10986039af095bba301f6c3a6bd95018190fbe38b3ad995ad85239bf39b830bded189810ae2c182c935000601cd01cbc0abc301fce7d99309000601cd01d2aae5248ee89511f3c5ed0b000d01cd0198e2c369c0df2aeb9f09001a01cd019f01001a01cd01de010200003f0403011918060c0611060118050e020201091014000000040a02033011110e1818100304020e2c000b01c701a72be90986039cd6fb8b8b01f7cde3b9ed0181d9c0a4b33afa91cadd23afd7aceb0be59d8ef90ae8c7ac812b000601bb01cdc2b9ab01fdf5d9fb09000501bb0141f79abd24a38ced11fdcd850c000d01bb0199b8ab69c0df2b83a709001801bb011d0ea703001a01bb01d5010100001705010130180c030206191302160501100000000b1f0a1f19181304011602010c26000a0198010eb72bf909860182eac9a7833bbc8a868d23d79fd0bb0bf2b59ae90af4d3fef107b883999d03d1c6d4fb028091dbcb018880babb42c0f9ed24cbd69d1291dbb50988c895048fc3db02bcc29d019ae3fb69c0df2bb3b720a1dd13adeb0cd6f706b9f902f7b701e1a175ff35d120971b0eb70add09eb0983038101e701a5694d372321150f0b07050301130ec50101018e00330101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block21 (.nil))
      28 2095 0x10eb02000cdb2a9d09861fc1daf0c6c512f49cf6ddc308cc8d9387cd06a6defcf4c102eed9dbd7ef01dc82d0cea9739feda2f734b1b1d5d91fb79de6cf0abd89f7c509cea68bad08e892da9b039a8cd98f02f8869e8901f687cf896fec98a75f000501d50193afef03000901d501a9dccb03000501d50188ac8f72d991269ddb20a1dd16f89d0f000810a001f101000601d501c72097220cdb06001a01d501ea01020000060f042a0b200504010119131109010101011700080ac10110d902000ce52aa709861fdac0a5effb13838cfd8ffd08d2eed092f306abd9d4afff02f0fa9adbd101ddafdcea9773fac2f4c934daccfae71fcffafcf10ac5a8fefb09d5edff9308ef8a9fa5039ccfaab102faae8ab701f7c999b770c497995f000501b301af83d103000801b30105adf4f504000501b3018997b173b3af26bbe520a1dd178aa30f000701b301bfcf02000501b3013ff92097220ce507001a01b301d801020000000cf92abb098613a0ed89f4f108e0b1caa9bf06b5cf83a6fb02f5bb98e39501e089f5a1f375afee97ed35ad83c5832081b5a9b50ad5e78de709e4fde6df08fcf9a9b903a1d4ccf502fefde39301faccae93018880babb5c0005039201e6ab9503000901b501fcd2df03000501b5018aedf574e7eb26f7f920a1dd17aeaf0f000701b201c58b02000601b201dd2097210cf906001a01b201b7010005038f01af02000cff2ac1098613a9e3c0f9c708e4b8eefd8906b8cbeafded02f6e8a4ff8301e0f1e2ffb575e6a1c8eb35c5e0dba52090a0b6e30adae092a109e9c2c5e909818decbf03a39697a30380afa49501e6cfc8f372a8fadb5800050ab401f8d4df03001201dd01aea358e0c12789ff17b9990b000701dd01c6dd02000501dd0140fb2097200cff07001a01dd01ae01020000400811070e0a17011701300a03040404100000000724050f1a0d1918020f06022500060bde010707aa0100000d832ac5098613afdd90a7ab08e79387b4e506bac9dae2b902f7dbd7e6f701e1b781bde1768ac3e9bf35d69eea91209a92bfd70ade86959d09ecc5dac50983f0eec303a4979e970381a5cfc101e796c9a772cc93ef57000501b20183b5e303001201b201d99758e0c127968317c0b50b000701b201c7e902000601b2018f2097200d8306001a01b201a70101000010a502000d852ac7098613b2d9f7fe9d08e8c093d0d306bbc8d2d4df02f895b19af101e1d9d0dcf7769cd4f9e935debdf1c7209f8bc4910adfd996db09ee87a4f30985a2afc503a4d7e1d10381e0e59701e7ba89c172dde0b93fbbf9932388e6a566001101b2018beed158e0c1279c8517c4830c000701b201c8af02000501b20141992097200d8507001a01b201a401020000108102000d9d2adf098613d6b3d490f508f8dda69efb06c7bbf1b0a702fdc9e28aa901e4f987d2ff77f6a2bde136c1b2cacf20dab7f9c90af3bda8c30a809aa19b0995f4bbdd03aade8b890387a6e99f01eae48bf974b0f7b15e000501b201c593ff03001101b2018df08958e0c127e49d17efab0c000701b201b4bd02000b01b2019d01001901b2011080010200000ffb02000da12ae3098613dcada3bed908fbb7bed6d706c9b9e194f302febd94f29d01e5bea691ab789ac4deb536d1f0d9bb20e4aa82bd0af6e3abbf0a839db5f70998d7bde103abdf91fd03889d94cb01ebab8cad74d490c55f000501df01cfa6ab03001201df019afd58e0c127f0a117f6c70b000701df01b5c102000b01df01a101001a01df01fa01000505f30101010101180f215e1403171b08050d100000001a04032b1a150318110702040607020101021226000b05e501a32ae5098613dfaa8b95cb08fce4caf2c506cab8d9879902fef6eea69701e5e0f5b0c178acd5eedf36da8fe0f120e9a386f70af8b6acfd0a84df80a5099a88fee303ac9fd5b70388d8aaa101ebceccc774e5dd8f54000501b301d4afc103001101b3018eb0b758e0c127f6a317fa950c000701b301b68302000b01b301a301001a01b301f70101000001070081000dad2aef098613ee9a91c8850983c687fdeb06cfb3b0c2d7038197ada9f901e78e81ccaf7987abc0b13783ab85ff2182809d990b80d5b4b30a8ca6f48b09a180c3ed03aee2a6d9038b8096cf01ed808dc975bddc813fbbf99321edddaf67001101af018f9bd958e0c12894ad188c9b0c000701af01b8cd02000b01af01ad01001a01af01e901000504b2010db92afb0986148086ffd1b1098bd4d1a4ff06d5acfff0bb0383f1c5e1d501e8dddd87b379f492a2ad37b4e5b2c3219fd6b7f50b8ac7bda70a95b0b29f09a9a9c9f903b1e5bbb5038de398d301eed58ee576a7a7bd55000501b2018c94b303001201b2019cb558e0c128b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201d9010100000fd702000dbb2afd0986148383e7a8a3098d81ddc0ed06d6abf7e2e10384ab9f95cf01e980aca6c97a86a3b2d737bd84b9f921a4cfbcaf0b8c9abee50a96f1fccd09aadb8afb03b2a5feef038e9eaea901eef8ceff76b8f4875e000501d101919dc903001101d10190b1ef58e0c128bebb18a5bd0c000701d101bc9b02000b01d101bb01001a01d101d60102000003060827010c0568080000001602170116052c01140101030c1e000a01b6010dc52b8709861491f3eddadd0993e39acc9306dba6cf9e9f0386cbde99b101eaadb8c2b77ae0f984a937e69fdf8721bdacd2d10b94b9c69b0a9eb9f0b309b1d2d08503b4e8d0910390c69ad701f0aa90817790f2f93fbbf99322aacbb711a7cfcb0988c895048fc3db02bcc29d01919d9158e0c128dcc518b7c30cd6f706b9f903bee501e1a175ff35d12097200dc50add09eb0983038101e701a5694d372321150f0b07050301130fc9010101ac002f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block22 (.nil))
      26 2295 0xc9129d309861e8a9fccadcf128692facec9089a88cf80e7068286a8efc302de82efd5cd01d281dcccfb6e80f3c6e53280b4c38b1e809fc1ed0a808ac0cf0996abcc8708b4eaf4d10387b999ad02e6f8fc9b01eaef8f9b58000501d20147e4ff9f23cb82a713ca8bb70aa0dba9058adbe114000601d20192ad6dbdb324bf9120a1dd15f2d70e000701d201a8d302000601d201d52097220c9106001a01d201fb0101000006021801156f2101020e340303010e14000806af01ef02000c9729d909861e998fd2e089128f89b1d39f089e8ff3d4b106858390c6b502dfaffbf1bb01d2e9caaabd6eb7a6f7e3329991d9ad1e8f8acf9b0a8583c589099af0ab9108b8ffb7d70388fae3db02e8aabd9d01ebe3a29d5a000601e90188bfb923dccef113d3e2e10aa5e4bf058d9dc713000501e90182d2db6df3c524d19720a1dd15fdc10f000701e901aaa502000501e9013cf32097220c9707001a01e901ee010200000a0d07041216030118160101100818020a030406140000000f380c070b060802021c120318010e2c000b0c9b019f29e109861eacfab0ce81129afcd0aee708a3c4a4c3e90688fef08fcd02e196e1c1a301d3f487a7956effebb98b32ba8df7851ea2eee1830a8bcfcb8109a0f6d4c908bec5bbdf038afcf1c302ea9793f501ecfe90f556000601bc01b7eab123f48aa913e0d7990aacc6870590cacf13000601bc01a8c36ebbdd24e99f20a1dd168bf90e000701bc01acbd02000601bc019b2097220c9f06001a01bc01dd01000507bc01d502000ca329e509861eb6efdfc4fd12a0f69fdccb08a69ebcfbc5068afcdff49902e28a94a99701d4b9a5e5c16fa48dd9df32cacc85f11eace0e9f70a8ef5cdfd09a3f9e9a508c1a8bde3038bfdf8b702eb8dbfa101edcbc8a15a000601bc01cfbfed23ffe88513e791b50aaff6eb0592a19313000501bc0183d3b76edfe924f5a320a1dd1693950f000701bc01adc902000601bc01af2097220ca306001a01bc01d401000507bc01c502000cab29ed09861ecadabdb2f512ace9beb89308abd2edeafd068ef8bfbdb102e3f0f9f8ff01d5c3e2e2996fecd29b8732ebc8a3c91ec0c4fbdf0a95c1d3f509aa8092dd08c6eec1eb038e80869f02ecfa95f901eee6b6f95a000501ce0148feeae52497a3bd13f485ed0ab6d8b30595ce9b14000601ce01a99f6fa881258dab20a1dd16a1cd0e000701ce01afe102000601ce01d72097220cab06001a01ce01c4010200000e280218192f0106090a0a10000707d60111bd02000caf29f109861ed4cfeca9f112b2e38de5f708aead86a2d90690f6afa1fd02e4e4ace0f301d68981a0c57090f4bbdb32fc86b2b51ecab784d30a98e7d6f109ad83a7b908c9d1c3ef038f818d9302edf0c1a501efb3eea55b000601b90196c0a124a3819913fac0890aba89970597a4df13000501b90184d4936fcc8d2599af20a1dd16a8e90f000701b901b0ed02000501b9013deb2097220caf07001a01b901bc0100050acb010cbd29ff09861ef7aad0caa312c7cce3c69508b7e8dbe5db0697eef6c28702e7f89eccc901d7fbabfadf718fecae8133b5dfe6af1eed86a3e90aa4ace1a309b7ceaffb08d3ac8afd0392c4e5a902f18ed8ff01f1c2efff57000501bd0149e9abb324cc899b14918beb0ac5f3f5059d93cd14000501bd0185eaa970cab725c3bd20a1dd16c28b0f000701bd01b4d702000601bd01b12097220cbd06001a01bd01a10101000001070081000cc12a8309861f819fffc19f12cdc6b2f3f908bac2f49db70699ece6a6d302e8ebd1b4bd01d8c0cab98b71b48eced533c69df59b1ef6f8acdd0aa7d2e49f09bad1c4d708d68f8d810393c5ec9d02f28584ab01f290a7ab61000a01bc01d7e6f703000901bc019eea9103000601bc01959d70eec325cfc120a1dd16c9a70e000701bc01b5e302000601bc01c52097220cc106001a01bc019901010000118f02000cc72a8909861f909085f3d912d6bce9f8cf08beca98f181069ce9cdfdc502ea98ddd0ab01d9a8b896cd71eac1ffd333defb8bbd1f85e3ba8b0aaccbe8d909bf96a3e108daa3d087039587b6cb02f3b6c5ad01f384baad60000a01bc01e9b3c103000901bc01a1abf703000601bc01d5cb71a4d525e1c720a1dd16d4910e000801bc01b501000601bc01e32097220cc706001a01bc018e01020000118b02000cc92a8b09861f958addaf9712d9b9d1cfc108bff7a58cef069de8c5efeb02ead2b784a501d9cb87b5e371fcd38ffd33e79a92f31f8adcbec50aae9eea9709c0d7ee8f08dbd591890395c7fa8502f3f1db8301f3ab968360000a01e701efa2af03000901e701a2979903000501e70186eb8571b6db25e7c920a1dd16d7df0f000701e701b7fb02000501e7013eed2097220cc907001a01e7018a01020000020c07051829020518110702060d0301100000000110010f0a182d0201111c030c070402102a000a04b6010ccd2a8f09861f9f808ca69312dfb3a0fda508c2d1bdc4cb069fe6b5d4b702ebc5e9ec9901da90a5f48f72a0f5b0d133f7d8a1df1f94cec7b90ab1c4ed9309c3db82eb08deb8938d0396c980f902f4e886af01f3f8cdaf018880babb3fbbf99324fb808b64000901bb01a3eddd03000601bb0195f971dae725f3cd20a1dd16defb0e000701bb01b98702000601bb01812097220ccd06001901bb0111830101000010f902000cd32a9509861fadf092d8cd12e8a9d881fb08c6d8e2989506a2e39daba902ecf2f6888701daf893d1d172d7a8e1cf3490b5b8811fa3b9d4e70ab6bdf1cd09c89fe1f508e2ccd69303988acba702f699c7b101f4ece0b16fa5e5ff3fbbf99322fda0876d000901bb01a6afc303000601bb01d6a77290f92685d320a1dd16e9e50e000701bb01bad902000601bb019f2097220cd306001a01bb01f80102000010f502000cd52a9709861fb2eaea948b12eba6bfd8ed08c885eeb48306a3e2959dcf02edaccfbc8101db9ae2f0e772e9b9f1f93498d4bfb71fa8b2d9a10ab890f38b09c9e1aca308e3fe97950398cb8ee102f6d4dd8701f593bc876fb7b2c93fbbf9932382e48111a7cfcb0988c89505a79ae502bcc29d0187ebe172a2ff268bd520a1dd16edb30cd6f706b9f903bb9f01e1a175ff3fa92097220cd50add09eb0983038101e701a5694d372321150f0b070503011310f4010201be00310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block23 (.nil))
      27 2151 0xbbf298109861cbef9caa6e1118c95dfe4870c9afd9fec8507e2cfda8ac905d9b1f5a1ad02cbc59e83c301c6f6abcef56899b5a9ab2faebb92e51cb5bd8ba309bcbf83e108d8aae3a907fbfd8aff02f2e3cbe302d3ff83d501debbe0d55e000501e80143ffe79121dac18912c5e1f909dbb3a704e8adef02d38dff7ba2e37184d522c8bf20a1dd14ded927000701e801929d02000601e801bb1dc1230bbf06001a01e801c901010000160c310104191201120302011f120e00000063142a130c0e040504151b1302010e26000b01d801c9298b09861cd7deffd097119b85e696c10ca5cda4b4d307e9b19795ef05deacccdceb02cde5dd87a501c8a3b7eae368f48afafd2fd7d6b7f31cce9aa1c509c4de8b9708dff2d78f0882f4d08902f5a69d8502d6a6f08301dffdab835c000601d801bafce721f7ebaf12d5f3bf09e3eda104ecc69902d5b5897c8e8571e78322e6c920a1dd14f0df26000701d80194fb02000601d801ed1dc1230bc906001a01d801050ca3011a0701320f090f03030201152d0401021011000b07d901cb298d09861cdcd9d78bd5119e82cdedb30ca7dda5a9c907eadea3b1dd05dfabc4cf9102ce9fb6bb9f01c8c68789f969869c8ba72fdff5bfa91cd393a5ff09c6b18cd508e1b4a1bd0884a6918b02f5e6e0bf02d6e285d901e0a486d95c000601c101c6e7c521fdda9d12d990cd09e5c5d304edb1bb02d5f08b7ca3bf69c0df22eccb20a1dd14f4ad26000701c10195c102000501c10139f71dc1230bcb07001a01c101a701010000139d02000bcf299109861ce6cf8682d111a3fc9d9b970cabfda793b507edb8bbe9b905e1a9b4b3dd02cf92e9a39301c98ba5c8a569aabeabfb2ff0b3ce951cdd85aef309c9d78fd108e4b7b699088789938f02f6e7e7b302d7d8b18501e0f1be8566000601be01debd812289b7f912dfcae909e8f6b704ef87ff02d6e68f7cceb369c0df22f8cf20a1dd14fbc926000701be0196cd02000601be018b1dc1230bcf06001a01be019c01020000000bd1299309861cebc9ddbe8f11a6f984f2890cae8da888ab07eee5c885a705e2a8aca68302cfccc2d78d01c9adf4e7bb69bccfbca52ff8d2d5cb1ce1feb3ad09cbaa918f08e5f980c70888bad49102f7a8aaed02d893c6db01e19899db63000501c50144eaa7df228fa6e712e2e7f709eacee904eff3a102d7a1917ce3ed69c0df22fed120a1dd14ff9727000701c501979302000601c501951dc1230bd106001a01c501970101030006068f01138d02000bd5299709861cf5bf8cb58b11acf2d49fed0cb2ada9f29707f1bfe0bd8305e4a69c8acf02d0bff5bf8101c9f393a5e769e0f1dcf9308990e4b71cebf0bca109ced0948b08e8fc95a3088b9dd69502f8a9b1e102d989f28701e1e5d18761000601c10181fd9b229b84c312e9a29309edffcd04f1c9e502d897957d8ee169c0df238ad520a1dd1586b326000701c101989f02000601c101a91dc1230bd506001901c101138c0102000012fd02000bdb299d09861d84af92e7c511b5e98ba4c30cb8ddacd0f907f5c78590cd05e7a383e1c102d1ed81daef01cadb8183a96a97a58df730a1edfad91cfadbc9cf09d3c998c508edc0f4ad088fb2999b02f9eafc8f02dabbb38901e2d9e48967000601ce01a5bdb522acd18d12f2f9bd09f388e304f48bcb02d9c89b7dcf8f69d691239cdb20a1dd15919d26000701ce0199f102000501ce013ac72097230bdb07001a01ce01fc0102000015031047040233060f02010111000b05ff010be729a909861da28f9fccb911c7d5f9adef07fdd5ceb7e105ed9cd38fa502d4c79a92cb01ccaadcbead6b848beff330d3a8a79d1d98b1e4ab09ddbba1b908f6cab2c10897db9fa702fcee90eb02dd9eb58d01e4c28a8d57000501bb0145ecbde922cfeaa11386a89109fd9b8f04f98f9702bcc29d7ecfeb6ac2b523c0e720a1dd15a6f127000701bb019d9502000601bb01832097220be706001a01bb01dd0101000012c102000bf329b509861dbfefacb1ad11d9c2e7b79b0885e497def505f396a2bd8902d7a1b2caa701cdfab7f9b16bf0f2d1ef3184e2d3e11db687ff8709e7adaaad08ffd3f0d508a084a5b302fff1a5c702e081b79101e6aab09160000601bc01b3be9d22f383b51399d6e50a87adbb04fe92e302bcc29d7fd0c76baed923e4f320a1dd15bcc526000701bd01a0b902000601bd01bf2097220bf306001a01bd01c00102000001070081000bfb29bd09861dd3da8a9fa511e5b68692e3088b98c8cead05f7928286a102d988989a8f01cf84f4f6896cb9b7939731a5def1b91dc9ec90ef09edf9b0a50985da9a8d08a5caa9bb0381f3b3af02e1ee8de901e7c59ee961000501b90146e2e995238abeed13a6cb9d0a8e8f830581bfeb14000501b90180a6af6bf6f123fcfb20a1dd15cafd0f000701b901a2d102000501b9013be72097220bfb07001a01b901ad0100050388010c8729c909861df1ba97849911f7a2f49c8f0893a791f5c105fd8bd1b48502dbe2b0d1eb01d0d4d0b18d6da69df59331d7999dfd1de7c2abcb09f7ebb999098ee3d8a108adf3afc70384f6c88b02e4d18fed01e9adc4ed57000601cf01a9e9c923add88113b9f9f10a98a1af0586c3b713000601cf01a78b6ce39524a18720a1dd15e0d10e000701cf01a5f502000601cf01a32097220c8706001a01cf0191010100001e2f05220203021b220c01020c12000a01c0010c8d29cf09861e80aa9db6d3128099aba0e50897aeb6c98b068088b98af702dd8fbcedd901d1bcbe8ecf6ddcd1a69131eff6b49f1df6adb8f909fce4bdd30993a8b7ab08b287f2cd0386b892b902e682d0ef01eaa1d7ef018880babb47cda9e323bfa4cb13c3d19b0a9daac50589859d02bcc29d0181e7b96d99a724b38d20a1dd15ebbb0cd6f706b9f903a7c701e1a175ff3cc12097220c8d0add09eb0983038101e701a5694d372321150f0b07050301131283010101b6002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,1,true⟩],1381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block24 (.nil))
      26 2417 0xe05021b151b150214031603030903090111000905ab01168302000400060293011adfe8eab1fb1086a5a69dfd0bbbacf6dec707a5e2b4a4f305ace1e289ff03e98efcf4ed02b7a0e6e1d102a5bc97dfdb01bae0bdd4970185b2d0ceb53c000501d7013ea094c6dd05001901d20107b883999d05000a01cd0102bdabdddf05000501c80101bfc1eca101beb3ebb9019597b0950188e5f11300060bb4013d01af012e01001b01af0116820109040403100d03100201020406010508030f0108050201011805509fbabf95f10ae528a7098661e9b2cac92cbbc5c4e71ad6f6c2f108f2a7c0fb0894a3d19307bdc99da502dc8bf0b102bf98b4b701d0edc3b75ef7cd993feba48b1fd2c4b311b4c483098fa9dd04c2d2f502bcc29d73ddb161adaf20b9e520a1dd13bca308eced05f5af02f9cf018a000501e80135f91dc11c0ae507001901e8010b810104000014123a200d0201180b0a02020c13000a01ee01bb02000af728b909861b8cb8fdc9a910a188cbabff0bcebcfefaed07b1f8a29fd105b5d8998ed503efbeffd3cf02bba88bb59b02a9a5e698c901bd9886ecdd0187919796e7638cccddc32d85dd87cd1b83b7eafb098192cea908a1f1eeb107ca86e6b702e0d0cfbb02c3acf7bd01d3c9fcbd6095feb340d5e4d92087aa9111d1ca81099ec59f04ca98a702c2c1b7759ebb69c0df20eff720a1dd13dce108fbcf05f5af02fec501a6000501e80136d31dc1260af707001a01e801ba01000503c40101011304011816025e1513091611060401121200090eac01159502000b8128c309861ba59eb2f2df10aff8d1deb90bd98d83c3bb07b8d9dfaaf705bad2f0ca9303f384abebe902bdc8cab8fd02abb5e78dbf01bec59388cb63e7a2af952daef8acdb1b9c95819d0989b1d5df08a9b9e29707d0feabc102e393a0dd02c5d4e3eb01d58bc6eb60edfda54190faaf20a4d4b711e1dbc709a6ff9904ceb0d102c4e8c17689dd69c0df218e8120a1dd13eee70983e905f5af0381a301a1000601dc01851dc1250b8106001901dc01159401020000090b011b29071403010e0420160114000907f301e302000b8f28d109861bc7f997939110c4e2a7bed70be7fd89f5f507c295b4edf905c1cbb7ea9d03f7ff83a7a702c0dcbca4d301c0b7bde2e564e69aa1bb2de8d1e0d51bbee4a0b30994f6e09108b484ead907dad8f2cf02e6d6f8f302c8f2fbc501d79ac8c561e995ab41e3e5c120cddcb911f8a7a909b2e9f704d49fbf02c885cf779ff369c0df21b88f20a1dd148889098fa705f5af03858d019a000601ca01cb1dc1240b8f06001a01ca01e2010200000107008114d502000b9328d509861bd1eec68a8d10cadbf6ecbb0bec9d8bdfe107c4efcda5d505c3c9a7cee903f9b4aecacb02c1cfef8cc701c0fcdca191658abcc28f2df98fefc11bc8d6a9a709989ce38d08b787ffb507ddbbf4d302e7d7ffe702c9e9a6f101d7e7fff1628caebf41fbbafd20d9ba9511fee1c509b69adb04d5f68302c8fbd377cae769c0df21c49320a1dd148fa50992cb019e000501c4019901000601c401df1dc1240b9306001a01c401d401000606a4019528d709861bd6e99dc5cb10cdd8dec3ad0beead8cd4d707c69cd9c1c305c4c89fc18f03fa8f849c9d02c289c8c0c101c19fabc0a7659ccdd2b92e81aef6f71bcdcfade10999efe4cb08b8c9c9e307deedb5d502e898c3a102caa4bcc701d88edbc762000601c70187a5db20dfa9831281fed309b7f38d04d6e1a502c9b6d577e0a169c0df21ca9520a1dd1492f309949d05f5af0386df01cec76c9937e91dc1240b953b001a01c701cd0101000014c102000b9928db09861be0deccbcc710d3d2adf1910bf2cd8ebec307c8f6f1f99f05c6c68fa5db03fbc4afbfc102c2fcfba8b501c1e4c9fed365c0eff38d2e91ed85e31bd7c1b6d5099d95e7c708bbccdebf07e1d0b7d902e999ca9502cb9ae7f301d8dc92f36c000601c1019efb9720eb86df1288b8ef09bba3f104d8b7e902caacd9788b956e8ef321d69920a1dd149a8f26000701c10187eb02000501c10137fd1dc1240b9907001a01c101c00102000014ad02000b9f28e109861befced2ef8110dcc8e4f5e70bf8fd919da507ccfe96cce905c9c2f6fccd02c4aa87c4a301c2ccb7dc9565f7a3a48b2eaaca9c851be6acc48309a28eec8108c091bdc907e5e4fadf02eadb94c302cccca8f501d9d0a5f566000601d801c2bbb120fcd3a91292909909c0ad8704daf9cf02cbdddf78cbc36ec9f521e89f20a1dd14a4f926000701d80189bd02000601d8019b1dc1230b9f06001a01d801ac0102000002020101012f0184080f091d020a0d0e15000704d501149302000ba728e909861c83b9b0dcf910e8bc83d1af0c81bd94f0fd07d2b2c7bca105cdbed6c5e502c690ed948b01c3d6f4d8ed66bfe7e5b32ecbc6b9dd1bfa90d5eb09a8daf1f908c697e78107ebaafee702ecdda2ab02ceb8ffcd01daeb94cd61000501be0142f1e6a921948ee1129f84d109c78ecf04dea6d702cdc9e779a1ab6f98cd2280a720a1dd14b3b127000701be018bd501e1a16c9938c31dc1230ba70e001a01be019201020000000bab28ed09861c8daedfd3f510eeb5d2ff930c85dd96dae907d58cdff3fd05cfbcc6aab102c7849ffbff01c49c93979966e48a86872edc84c8c91c8482dedf09ac80f4f508c99afbdd07ee8e80eb02eddea99f02cfafaaf901dbb8cbf963000601be0189bbe5219fecbd12a5beed09cabfb304dffd9b02cebfeb79cc9f6fbff9228cab20a1dd14bacd26000701be018ce102000601be01d71dc1230bab06001901be0114850200050396010bad28ef09861c92a9b78fb310f1b2bad6850c87ed97cfdf07d6b9ec8feb05d0bbbe9cd702c7bdf9aff901c4bee2b6af66f69b96b12ee4a3cfff1c88fbe39909add3f6b308cadcc68b07efbfc1ed02ee9eecd902cfeac0cf01dbdfa7cf5d000601d80195a6c321a5dbab12a8dbfb09cc97e504e0e8bd02cefaed79e1d96fd3cf2292ad20a1dd14be9b26000701d8018da702000601d801e11dc1230bad06001a01d801ff0101000013190a0d010c180902010e0a181104041016000a01c5010bb328f509861ca199bdc1ed10faa8f1dadb0c8e9d9aaec107dac190e3b505d3b8a5f3c902c8eb85cbe701c5a6d093f167accec7af2efd80e6a11c97e6f0c709b2ccfaed08cfa1a59507f3d484f302efe0b78702d19c81d101dcd3bad1018880babb43b8e6dd21b7a7f512b2b3a509d1a0fb04e3aaa302d0abf37aa287708ed122a4b320a1dd14c9850cd6f706b9f9038ef901e1a175ff38ff1dc1230bb30add09eb0983038101e701a5694d372321150f0b070503011313ed010101bb002b0101000100
      (by decide) ⟨690, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 203 0xffb02030304032f0104080c170910180d0b01101400052c01eb0100050601db0100050601d90100052001cb0224040c071118110402013003010c0601010112050200000fc11b00050601b90100050601b10100050601a90100050601930100051f018d02094021481005035f012f120601010e050f8b020300000f89020100000f852000050601f90100050601ed0100050601df020100000ed702040f260b31032b01040c01030502010110050200000ec702321c0c1904030c0c17040c0a0c05022f00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block26 (.nil))
      36 250 0x11df02190c0d18180c0507271607030f0007680111d70200050601c70100051f01bf020c262a02052e02020901050601010e0511bd1400052101a301000521019d0213030102181818110304230d140201021005119b0203000011911c000506018d02010000118502021830040d04020c230f020801010e0502000010fb1d00050601f70100050601ed0100052301db02323902060402110811060409020305010101120510d90203000010bb1e00050601b10100053101ab020306033118271d0319010a0510a90203030203010101012e027613041704061f070401140504000010a7020100001083020100000ffd02013a00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1373,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block27 (.nil))
      35 250 0x1495020d071d2f0133040505080a0514930203000014890201000014831d00052301f1020f0607121d011e11090f01180c0302060101120513ef1800053501cd0100053501b102120a0f03041901181302022b13010803100502000013ab020506072c1606182907080e030c0513a902030000139f30000506019b02010000138f0700050601ff0100051f01e1020501170b0a051206110d120c24010e0512df0203000012c31a00050601af01000506019502010000128702030801020101011913170654221a0f091405120512850203000011fd0201000011f102031f17190709030202010e2001160103100511ef02034100450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1373,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xffb021a0b15281302031814030406020303060101121600053701ed02120c150518070c6401010a050feb1000055d01db0100050601d90100051c01cb021b051c100b0a04033009070302040e050200000fc11700050601b90100050601b10100050601ab01000506019501000523018d020e1001012424130227050304030a0301070112050f8b020300000f89020100000f872400050601f90100050601ed0100050601e1020100000ed702040d06011c0e02040a061e011918091010050200000ec7021d030c0c0b09080f190201011821030b01011205023500430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1373,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block29 (.nil))
      36 246 0x11e102191f17190705080102011c1d0b010202100502000011d91a00050601c70100051d01bf02180b250b0c150201013613010c0511bd1200052101a501000521019d02270206190d0b062802140415031503011005119b0203000011911c000506018d02010000118702040201010101261b0371083d0f010e0502000010fb1d00050601f70100050601ed0100052101db0208121428010b30110708010706010101100510d90203000010bb1c00050601b10100052d01ab020a0b040356060102190a25020c0510a90218084d030601052c0306070701010e0504000010a7020100001083020100000ffd02013600450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1373,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block30 (.nil))
      35 292 0x1497020c0b030a0d16031815031524070302041005149302030000148b0201000014832300051f01f1021a2907160210010105330b0404040e0513ef1400053701cd0100053701b102080207171f0d0c301107090107050201100502000013ab02033707010e025f071217190216010e0513a92c00052901a101000506019b020100001391021c0d0b080f2901060118180a0603020201011205138f0203000013812400051f01e10212320c0c0c0b11081106030214010e0512df1400051d01c30100051d01b1020a19181710060b10171207010c0512af0203000012950201000012870201030101011847010a0e300b0d16024a1601120512850203000011ff0201000011f1020f09073c050818181104010416010e0511ef02035600450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block25 (.cons rankEight1155Head1259component_07Block28 (.cons rankEight1155Head1259component_07Block31 (.nil))))
      19 284 0x1687020e331508061203012e0409010e10000c01b70104010401011e0c0402166212054201071011000a01b5010304050204141701086e171b1810080110000b01b50145011a18180d040103030d081a010909030101021415000a01af011107160a090730071122050601030e0f000e01b301c501000501ad01b101002201b30116870203010f030c12330213061a1303010e0516831500051901bf023b0c0f0814051515150a260406010e0515bd020300001599020e04030201300e140c02181105021702100515972f00051901e7021104020d17031c170403181a15020e0514e31400051d01d902481602110103010101110625030201030301120514d70203000014d11e00050601c30201000014af02010900250101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1858 0xdcd2b8909861492bebbd1af0994858fbca106dbbfbec5e50386d785948b01eab49cd8ed7ae4bfe5b337e7eeb9dd21bea8d5eb0b94e2f1f90a9edfe78109b798d48d03b4f5a2ab0392b2f1af01f1b890e97794aca356000501d901bef08f03001201d901a1ab58e0c128f4cd18c5fb0b000701d901c0ed02000b01d901cd01001a01d901cb0100050bc90105100d3c090101011818050e0201010110000501e901071929150404321003060a0b000b01db01d32b8f0986149baff3d2b109988a91d3ff06debad19bbb038883b0c6d501eb9bd0aab37b9ad4dfad3880bde5c321cd8bbcf50b99d994a70aa3a2819f09bbad979303b6b680b50393e4b2b101f2a2d1b777c8f4bd54000501db01ce8bd103001101db0191e1b558e0c12986d318d0e50c000701db01c2b302000b01db01d301001a01db01c3010100001802015a06180214050211060c000000091d120501030f110a010101090f181206011228000a0ed2010dd92b95098614a4a1abd3b3099c8f93ebdd06e1b5e3f1910389afdbf99f01ec8383fbf97bd0e9d9a738998d91a921dbeea3ff0b9ecfb6d50aa7e49bbd09bfc1da9903b7f6debf039595f3b301f38d928577fdbcd755000501b001dda79303001201b001a1bf58e0c12998d918dbcf0b000701b001c3f902000901b001200dd903001a01b001bb0100080ada010fb502000ddf2b9b098609a0949683bb06e4b0f6c6e7038adc87abe901eceab7cdbf7c86fed3a138b1dcbd8f21ead18b890ba3c5d9830aaca6b5db09c3d69d9f03b9b7bcc90396c7b4b501f3f7d2d378b284f13f98b8f922ecc2d5119df8a15f000d01d40192e1c958e0c129aadf18e6b90c000701d401c5bf02000901d4011f0ddf03001a01d401b401020000050f030916063a0119180309090101021000000006131d280101012a0a01100101020e2800050101060980010000000df12bad098609aca39ccad506eda2aec7e9038ee189c3c701efa0d2c2917da9bdc18f38fbcac0c12296f9c0a70bb2a8c08d0ab9ed84b53a000601a701bdf9d6e701f6b794bd79cfddbf3fdac3a1239a959b11affb8919000e01a701a1e758e0c129e0f11986f70b000701a701ca9102000b01a701f101001a01a7019d010100000f9702000df72bb3098609b0a89ee2b306f09dc19dbf03908db4f69101f0888693d77ddfd2bb89399499eca722a5dca7b10bb79ee2bb0abeaf9ed340000601a701bfbab4f101f7a1d58b7a84a5d93ff687c723a9b0dd11b7bc9f19000d01a70194e1f158e0c129f2f71991e10c000701a701cbd702000b01a701f701001a01a70196010200000f9302000dfb2bb7098609b380f5c7c706f29aa381a3039180a797ed01f0ccfdf4db7e83e0b78539a4cedeeb22afc8ec8d0bbac2f9af0ac1b0dae740000701a401baf3cd01f7e8d5bf7aa7ab954088b58b23b3c38911bcbd8318000e01a4018ccd58e0c129fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a4019201000503e5010dfd2bb9098609b4ada0fa9106f398d3f3950391b9e0a8db01f0efb9e59d7e95e7b58339ace9988d22b4bf8ebb0bbc9584e90ac2f1b8f1370006019e01c0fb92fb01f88c95d97ab8edf34091cbed23b8cc9f11befdb519000d019f0195a1fb58e0c12a84fd199ccb0c0006019f0103cd9d03000a03e4010dfd02001a019f018f01010000000e892bc5098606f98ef99ec1039492b78def01f2bea188a97f8291a8f739de87efd922d284dccf0bc681c9c50acbf5edad37000601a201c3fccf8f028f97c98909000601a201c8d4b923d783a311cdffe10b000d01a20196a28f58e0c12aa98919b29f0c001401a2018901001901a2010f81010100000ef702000e932bcf098606fe86edd7fb0396b1d4e29501f3eaccbaf37fdcb49eed3a878c8e8322ead488b50bce9c82e70ad3b9c3df3b000601a001c6bdebf501fb92d7f709000501a00140f6c6a323f0b19111dac1db0c000d01a001978cf558e0c12ac79319c4a50c001402c7019301001a01a301f601000503e5010e9f2bdb09860783fd9383a703998aabc7a901f5b9b3ddff0180c8de92e13ab8aae5cf238899d6c90bd888c7c30adcbdf89b32000601a401c9bfa88901fce7d99309000601a401adceef248ee89511e9c4870b000e01a4018d896985dd2aeb9f08001801a4011e0e9f03001a01a401e9010103000701a401e102000ea72be30986039af0908ae101f6c3a3a087018190fa8ad93ad994cad7239bf2e0810bded0f5ab0ae2c0f0c32f0006019e01cbc0a5c101fdf5d9fb090005019e0141d2a9f724a38ced11f3c5cf0c000d019e0198e2c16985dd2b83a7090018019e011d0ea703001a019e01e001020000010700810ed102000eb72bf3098601f8d782a4970182a1b1fac93b9ae894e723c3a4f2f10bebe1d0fb0aeec6e19307b3eed69703cfc2a0b1028091dbcb0187b4b0f1429be08724cbd69d1287c8df0983beff048d9cd102bb9197019a8db16985dd2bb3b7208fd713a3810cd6f706b6ab02f5e501e0a375bd35b320851c0eb70ad709eb0983038101e701a5694d372321150f0b07050301130ed0010201a100330101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block33 (.nil))
      26 2240 0x1810082108040102042a0f090c00061201100317061424400c0502020101020e0f000a0da7010cd52a9109861fa1a2ede5e112e0e1dbbd8708c3a0e3e1c906a0a0c994ad02ebe0a1a0c301daa093f9f572a99cdeab33fbbbcde51f96f0c8a30ab2a5c2e109c4b3daa908e3fe97950396e6c8e302f6d4dd8701f48aabd56ef9889b5b000501b801ef98c303000901b801a49eef03000601b8019fe372a2ff268bd5208fd716edb30e00081096019f01000601b801a92085220cd506001901b801118302000511c5010cdb2a9709861fb08acb928f12e9d393be8908c7a5e5f9a706a39bdbea8302ed8cccd38d01db87c7cbbb72dfb1d8a534948af9cb1fa5d3afad0ab79be58f09c8f5f4c708e892da9b0398a7a6ed02f8869e8901f4fdfddb6fadd0b55b000504ad01ffdb8d03000901bc01a6dfa103000501bc0187dfed72d991269ddb208fd716f89d0f0008108d01f101000601bc01c72085220cdb06001a01bc01f9010103000607a301000ce52aa109861fc8e291b1b112f8baf0eab708ce83bef69906a893d0a3bd02efabeaa7b301dcb3f2fe8573b9d4ce9b34bd8f97f51fbea2db930abfb69eb109d0b9caf908ef8a9fa5039ae8c3d302faae8ab701f6bedbe570859e8b5c000501bc019b9f0200090da50105aaf59f04000501bc0188cad373b3af26bbe5208fd7178aa30f000701bc01bfcf02000501bc013ff92085220ce507001a01bc01e70101000010c702000cf92ab509861ffa919deff513968aabc39308dbbef0effd06b283b996b102f3eaa5cfff01df8cc9e39974ee9aba87358f97d4c91fefc1b2df0acfeb90f509dfc0f7dd08fcf9a9b9039feafd9f02fefde39301f9c097f90187b4b0f165000502e401d2a702000a05e401fcd2df03000601b501a09f74e7eb26f7f9208fd717aeaf0e000701b201c58b02000601b201dd2085220cf906001a01b201c601000505e101bd02000cff2abb0986139efbe3c49508dfc3f387db06b4fecbec8702f596d182c901dff3fdb4df75a4afb48135a7e780af1ffea499e90ad4e1b3a309e48391fb09818decbf03a1abdba90380afa49501e6cfc8f371e981d15800050ab401f8d4df03001101af018ae0a958e0c12789ff17b9990c000701af01c6dd02000501af0140fb2085200cff07001a01af01bc0100060ab401832abf098613a4f288efc108e29cc9ecef06b6fbadcfeb02f689c3a4a501e0b8f595e375c8bdaffd35b89bf2f3208890dec50ad885ca9709e784ce8f0983f0eec303a2ac9a850381a5cfc101e796c9a7728c878d54000501ca0183b5e303001201ca018b8558e0c127968317c0b50b000701ca01c7e902000601ca018f2085200d8306001a01ca01b5010100001b061407090f2d032e0c090201010114000904c40110b302000d852ac1098613a7ed9bc59708e3c8f59fb906b7f9dec1dd02f6c2fcb59301e0dbb186a575dac4adfb35c0b6ac95208d8780f30ad9d7d5d109e8c5ac990985a2afc503a2ecb9b30381e0e59701e7ba89c1729dc9eb3f98b8f92388e6a561001101b6018ba0b358e0c1279c8517c4830c000701b601c8af02000501b60141992085200d8507001a01b601b20102000001070081108f02000d9d2ad9098613cbb2fbc99f08f3dcfdfeb106c3e6a998b502fbf4a9ffbb01e3f8ffccbd77b39895e336a2f3dbad20c8929d9b0aedb0df8909face95910995f4bbdd03a8efb1db0387a6e99f01eae48bf973efead362000501b201c593ff03001201b201a0db58e0c127e49d17efab0b000701b201b4bd02000b01b2019d01001a01b2018e01020000108902000da12add098613d1a9a0f4cb08f6b5d4e3c506c5e38afc9902fce79ca19701e4bdf7adc177d7a691df36b3a8cdf120d1fee1f70af0d4f5fd09fdcfd1a50998d7bde103a9eff0b703889d94cb01ebab8cad7492f08f5e000501db01cfa6ab03001201db01cbb758e0c127f0a117f6c70b000701db01b5c102000b01db01a101001a01db0188010200000a09141709240201010b240d0c010e0000000a020201180a0d010512553c181602011028000a078c010da32adf098613d4a4b3caa108f7e280968f06c6e1bbee8b02fda0d5b28501e4e0b39e8377e9ad8fdd36bbc3879320d6f584a50af2a781b709ff90afaf099a88fee303aab08fe50388d8aaa101ebceccc774a4b2ed55000501c601d4afc103001101c6018de0e558e0c127f6a317fa950c000701c601b68302000b01c601a301001901c60110850101000009091b07340119120a080b020c13000705c7010ff702000dad2ae9098613e38c90f6cf08febfd9938106cbd9b0a7c502ffbff386ab01e68cded0cd78c3d085d336e4c7a5bd20efc4b08b0afac1bad90a86d485e109a180c3ed03acf1accb038b8096cf01ed808dc974fc80c33f98b8f921edddaf61001101b2018ecbcb58e0c12894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201f6010200000fe702000db92af5098613f4ef80f8d30986c9ddc2bd06d1cfd5d2f1038298c9ebbf01e7dbc5f3d979aff9f9c73795e5fd89218d89fe9f0b84adffb50a8fd8ba9d09a9a9c9f903aff2e8df038de398d301eed58ee575e590f75e000501af018c94b303001201af01cbdf58e0c128b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01e601020000000dbb2af7098613f7ea93cea90987f688f58706d2ce86c4e30382d282fcad01e7fe81e49b79c280f7c5379e80b6ab219280a0cd0b86808aef0a919998a709aadb8afb03b0b3888d038e9eaea901eef8ceff75f6d3d55b000501af01919dc903001101af018fe18d58e0c128bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af01e301000501af010dc52b8109861486d1f0fad7098ed3e1f1f906d7c5fafe9d0384f1a0d0d301e9aaad96e57a9ca3edbb37c784d4d521aacfccb30b8e9ac4910a98dceed909b1d2d08503b2f4a4f30390c69ad701f0aa908176cea1ab3f98b8f922aacbb7119df8a10983beff048d9cd102bb91970190cbf358e0c128dcc518b7c30cd6f706b6ab03bee501e0a375bd35b32085200dc50ad709eb0983038101e701a5694d372321150f0b07050301130fd5010101ac00310101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block34 (.nil))
      33 2683 0x12d302000bf329af09861dafafa3e6c711cfcfc8d7910881a495b39f05efefedc7db02d5e1b1e6b501cd879df0d36bb4c6c18d30e9abd7e31da5cdb4d509e1ef91c708facfd8bf08a084a5b302fe9ac89502e081b79101e5a9c4f35b000601bb01b3be9d22dfc0df1399d6e50a87adbb04fbade913000501bb0189956baed923e4f3208fd715bcc50e000701bb01a0b902000601bb01bf2085220bf306001a01bb01d20102000012bf02000bfb29b709861dc38ef5ccaf11dbbc93ade90886d5c2fdc705f3e9b18fa302d7c796a9ed01ce918db2db6bfce2b985318a95bceb1db9a6be8d09e8b7bfaf0980d2d0e708a5caa9bb03809bc5cd02e1ee8de901e6c3dcfb60000501d70146e2e99522f6ef8713a6cb9d0a8e8f8304fed98102bb91977fdecd6bf6f123fcfb208fd715cafd27000701d801a2d102000501d8013be72085220bfb07001a01d801be01020000450318181817011701140301021102041000000019000705f3010012a302000c8729c309861de0deb0a58b11ed9f83afed088edfc7ad8305f9dfd6bacf02da9fed8f8101cfdff4d5e76ce98cacf931bbb494b71dd6ec8ca109f2a4848b0989d785a308adf3afc703839d81e102e4d18fed01e8ab81875c000601b901a9e9c92399f4c313b9f9f10a98a1af0583d9e513000501b90180dee16ce39524a187208fd715e0d10f000701b901a5f502000601b901a32085220c8706001a01b901a20100060bdb018d29c909861defc68dd1b911f690bbb0ef0892e4c9c4e105fcdae990a502dbcc98c1cb01d0c7a8a7ad6d9fa1a6f331d483c09d1de5cef3ab09f79aa6b9098e999fc108b287f2cd0384dddfeb02e682d0ef01e99ed38d56000601bc01cda9e323abb7a113c3d19b0a9daac505869a9713000601bc019eeb6d99a724b38d208fd715ebbb0e000701bc01a7c702000601bc01c12085220c8d06001a01bc019501010000128d02000c9129cd09861df9b5f6c4ad11fc86e0dc9b0895bda0a9f505fed7caf48902dcbf8ae3a701d18ca088b16dc3afa2ef31e4b8b2e11defbbb88709fabebdad09919adbd508b4eaf4d10385de9ec702e6f8fc9b01e9ebdf9160000501bc0147e4ff9f23b78eb513ca8bb70aa0dba90587efe314000501bc0181c9c76dbdb324bf91208fd715f2d70f000701bc01a8d302000601bc01d52085220c9106001901bc01128c02000505ee01ff02000c9729d309861e889dd3f0db1284f898dd9d0899c2a2c1d30681d2ddc9df02ddebb695f101d1f3d3d9f76df9c49ce931fd87dec71dfe9e9f9109ffb4dfdb0995dcf5f308b8ffb7d703879efcd102e8aabd9d01eadfb1975a000601bd0188bfb923c8d19313d3e2e10aa5e4bf058ab09513000601bd0189d16df3c524d197208fd715fdc10e000701bd01aaa502000501bd013cf32085220c9707001a01bd01fe010203000808e3019f29db09861e9bfda5d6c31290e4e3b3f5089ef3d08bfb0685cca191a702dfd19ad9a901d2fdc39bff6ec1e094e1329df1c3cf1e91f7a8c90a85fd8dc3099bdfee9b08bec5bbdf03899ffa8902ea9793f501ebf9c99f56000601b901b7eab123dfffbb13e0d7990aacc687058ddbad13000501b90182df896ebbdd24e99f208fd7168bf90f000701b901acbd02000601b9019b2085220c9f06001a01b901ed0100050d94010ca329df09861ea5ed8ec9b71296db88dfa108a1cca6f18f0687c982f58b02e0c48cfb8501d3c2bafd836ee5ee90dd32aea6b6931e9be3eda50a89a1a4b7099ee1aaaf08c1a8bde3038aa0b8e502eb8dbfa101ecc6d5a357000501bc0148cfbfed23ebd6cf13e791b50aaff6eb058fb0f914000601bc0189e56edfe924f5a3208fd71693950e000701bc01adc902000601bc01af2085220ca306001a01bc01e501000508e701d502000cab29e709861eb9cce0af9f12a2c7d3b5f908a6fdd4bbb7068bc2c6bcd302e2a9f1bebd01d4ccaabf8b6fae8a88d532cf909b9b1eafbcf6dd0a8fe9d29f09a4e4a2d708c6eec1eb038ca1b69d02ecfa95f901ede0edab5a000a01bc018384f703000901bc0192dc9103000501bc0183df9d6fa881258dab208fd716a1cd0f000701bc01afe102000601bc01d72085220cab06001a01bc01d401000501bc01cd02000caf29eb09861ec3bcc9a29312a8bdf8e1a508a9d6aba0cb068dbfa8a0b702e39ce3e09901d591a2a08f6fd29884d132dfc58ddf1eb9a9bbb90a938de99309a7e5deeb08c9d1c3ef038da1f4f902edf0c1a501eeadf9af5a000a01bc018edc8b03000901bc0194b1dd03000501bc018489f96fcc8d2599af208fd716a8e90f000701bc01b0ed02000501bc013deb2085220caf07001a01bc01cc0102000011b102000cbd29f909861ee683f8b4a912bd9bfbb8ff08b38cdb82d10694b3febdd502e6aef3d69b01d782c5b3dd70d0c8f6c33398fe9ecd1edbe5abfb0a9eccb9a909b2aaf1b108d3ac8afd0390e3d0bb02f18ed8ff01f0bbe3bd60000a01b901b7cd9103000901b9019a9da703000601b9019fbb70cab725c3bd208fd716c28b0e000701b901b4d702000601b901b12085220cbd06001a01b901b001000605ef01c129fd09861eeff3e1a79d12c392a0e4ab08b5e5b1e7e50696b0e0a1b902e7a1e5f7f701d7c7bd94e170f4d6f2bf33a9b391911ee5d1f0d70aa1f0d09d09b5acadc508d68f8d810391e48f9702f28584ab01f188efc156000a01bd01c3a4a503000901bd019bf2f303000501bd0185ca9770eec325cfc1208fd716c9a70f000701bd01b5e302000601bd01c52085220cc106001a01bd01a901000a01bd01c72a8309861efedbbed3cb12cc83d8e5ad08b9eab3ffc30699abf2f78f02e8ce91aac101d8aef0e6a771aaebecb933c282bcf71ef4b4d7e10aa6e6f2cb09b9eec7e308daa3d0870393a4eda102f3b6c5ad01f1fcc1c756000a01bd01d4e78303000901bd019eb3a503000601bd018aa171a4d525e1c7208fd716d4910e000801bd01b501000601bd01e32085220cc706001a01bd019d0101000001070081000cc92a8509861f83d3b38d8512cefeebbb8308bb96dfb28d069aaaa3e98102e987cabbaf01d8d1acd6e971bcf2eab733ca9cf6991ef9aafa8f0aa8b8fe8509bbafa5ed08dbd591890393e58ccf02f3f1db8301f2a387c961000a01bc01dad2cd03000901bc019f9e8b03000601bc019fcf71b6db25e7c9208fd716d7df0e000701bc01b7fb02000501bc013eed2085220cc907001a01bc019901010000119302000ccd2a8909861f8dc39bfff912d4f590e6af08bdefb697a1069ca785cce502e9fabcdd8b01d996a4b7ed71e180e6b333dad1e8dd1f8397beeb0aabdd94f909beb0e28108deb8938d0394e5cbab02f4e886af01f2f093cd0187b4b0f13f98b8f924e6a9e16d000901b801a0f3d703000501b80186caab71dae725f3cd208fd716defb0f000701b801b98702000601b801812085220ccd06001a01b8019201020000000cd32a8f09861f9caaf9aca712dde6c8e7b108c1f4b8aeff069fa298a2bb02eba6e88fd501d9fdd889b3729795e0ad33f3a194c31f91faa5f50ab0d3b7a709c2f2fc9f08e2ccd6930396a6a9b502f699c7b101f3e3e5d36ee7c5bd3f98b8f922e9d7d5119df8a10983beff05a3b48902bb919701878ab57290f92685d3208fd716e9e50cd6f706b6ab03bad901e0a375bd3f9f2085220cd30ad709eb0983038101e701a5694d372321150f0b07050301131187010101bb003f0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block35 (.nil))
      30 2706 0x107008114e502000b9528d109861bc7abc2daa110c4b3db9cc70be7dbe5ddc507c2809dea8905c1bbf3deed03f7f3f79f9702c0d5b4ce8301c0b39fc8b564e3fe9feb2de7d0d4a51bbe96e5e30994dcf7a108b3ed92e907deedb5d502e6cf86a302caa4bcc701d795ea956b000601df0187a5db20cd80c91281fed309b7f38d04d492af02c9b6d5779da36de7c721ca95208fd71492f326000701df0186df02000601df01e91dc1240b9506001a01df01e4010200003e0f2b0c0c0b0107020330020903070415000812b30114d702000b9928d509861bd19babcd9510caaa80c7f30bebf9b7a18907c4d8f4cf9d05c3b8d5c2d103f9a8bd8b8302c1c8a6efdf01c0f897a9b965888c9be72df885c6e91bc883aabf0998818e9508b6eecefd07e1d0b7d902e7cfc4ff02cb9ae7f301d7e2f69967000601c1019efb9720d8d7dd1288b8ef09bba3f104d5e7fb02caacd977c7ff6e8ef321d699208fd7149a8f26000701c10187eb02000501c10137fd1dc1240b9907001a01c101d601000505fe01c302000b9f28db09861be08388f9c310d39bb8c8f50bf2a5f1c6af07c8ddf6e6fb05c6b3e898a702c2f4d2a2a901c1dfcafaff65bea195e12e90d4f2cf1bd6e691c9099cf7b0c308bbb0e99b07e5e4fadf02e990a38902cccca8f501d8d6c89f60000601be01c2bbb120ea9abb1292909909c0ad8704d8a8ad02cbdddf7888896ec9f521e89f208fd714a4f926000701be0189bd01e0a36c99389b1dc1230b9f0e001a01be01c201000605fe01a728e309861bf3e2dadfab10df88839fcd0bfae194cdb707ce8fa4b1a305caadabdfef02c4dab6e5e101c2e9babd876686bd8dd92eb1bed7d71beabf9b8109a3bfdeab08c1b3e1c307ebaafee702eb91a0c102ceb8ffcd01d9f0e0a75c000501be0142f1e6a92181c8e3129f84d109c78ecf04dbd3c502cdc9e778ddc16f98cd2280a7208fd714b3b127000701be018bd502000601be01c31dc1230ba706001a01be01a701010000000bab28e709861bfdd2c3d29f10e4fea8caf90bfefee690fb07d0e7fb96b705ccaa8dc3d302c5cda987bd01c3aeb29e8b66aacb89d52ec1f3ca9b1bf4abdfdd09a6e3f59f08c4b59dd707ee8e80eb02ec91df9d02cfafaaf901dabdecab63000601c10189bbe5218d9ff712a5beed09cabfb304dda99102cebfeb79889d6fbff9228cab208fd714bacd26000701c1018ce102000601c101d71dc1230bab06001a01c1019b01010000149502000bad28e909861c82cab88bd910e7f9bba0cf0c818dcef2dd07d294a6c98105cda8beb5c502c686e298ab01c3d0ee8ecd66bcd287d32eca8e83bd1bf9a2828b09a8b680d908c5f5fbe107efbfc1ed02ecd1fecb02cfeac0cf01dae4b2ad66000601c10195a6c321938bc112a8dbfb09cc97e504de93f702cefaed799dcb6fd3cf2292ad208fd714be9b26000701c1018da702000601c101e11dc1230bad06001a01c1019401020000148302000bb328ef09861c91b295b88710f0eaf3a1d10c87ba89988307d699a8e0df05d0a3d18b9b02c7b38dcaf501c4b8a1e09366f2e781cd2ee2ddafa31c8884e99509adaca38708cab895ff07f3d484f302ee92dcd502d19c81d101dbd884b366000601be01b8e6dd21a4ce9f12b2b3a509d1a0fb04e0d4a902d0abf379ddd5708ed122a4b3208fd714c98526000701be018ef902000501be0138ff1dc1230bb307001901be01148202000602ff01bf28fb09861caf81d090e31182cde3a3d50c9492fde2cf07dea3ad909b05d699f6b6c702ca8be4b08901c68789839f67df90f5c12f93fc86ef1ca5cab7a909b798e7e308d3bccabb07fbfd8aff02f19498e902d3ff83d501ddbfa8bf5c000501c10143ffe79121c7d3db12c5e1f909dbb3a704e5d58d02d38dff7adde97184d522c8bf208fd714ded927000701c101929d02000601c101bb1dc1230bbf06001a01c101dd01000502ff01c102000bc9298509861cc7d996b0851191b5c0d0830c9edd89cbb907e581868d8d05db91eaf08102ccab8284af01c7b3b4b5e968b9b3ebb72fbd80a5991cbe99e38f09bfb3a18508db80a0ed0882f4d08902f3d5b5cf02d6a6f08301df8086c960000601be01bafce721e4edcd12d5f3bf09e3eda104e9eb8b02d5b5897bc8cf6985dd22e6c9208fd714f0df26000701be0194fb02000601be01ed1dc1230bc906001a01be01c001000604c401cb298709861cccd18ae9bf1194b0d3a5d90ca0ebf2ad9b07e6adb1bfd705dc909be1f302cce4bb959d01c7d5f0a6ab68cbbae9b52fc59adebb1cc39085bd09c185acbf08dcc0fef70884a6918b02f495d4fd02d6e285d901dfa6cccb5c000601c101c6e7c521ead99712d990cd09e5c5d304ead5f102d5f08b7bddfd6985dd22eccb208fd714f4ad26000701c10195c102000501c10139f71dc1230bcb07001a01c101bb01000506b001b102000bcf298b09861cd6c0f3dcb3119aa6f8d1850ca589c3f0df07e98688a4eb05de8cfdc5d702cdd7adb6f901c89ae887af68efc8e5b12fd5cfd0ff1cccfcca9909c4a9c3b308dfc2bb8b088789938f02f59693d902d7d8b18501dff3d8cf60000601c501debd8121f6b0ab12dfcae909e8f6b704ecabbd02d6e68f7c88d96985dd22f8cf208fd714fbc926000701c50196cd02000601c5018b2085230bcf06001a01c501b0010200000107008113ab02000bd1298d09861cdbb8e895ed119da28ba6db0ca798acd2c107eab2b3d7b505df8baeb7c902ce90e6c7e701c8bda3f7f16981cfe3af2fddea8aa11cd1f2ecc709c5fbceed08e18399950888bad49102f5d6b38702d893c6db01e09a9ed16a000501be0144eaa7df21fc9bf512e2e7f709eacee904ed96a302d7a1917c9e876985dd22fed1208fd714ff9727000701be01979302000601be01952085230bd106001a01be01aa01000504ff010bd5299109861ce5a8d188e111a398b0d2870cabb5fe968507ed8b8abcc905e188909bad02cf83d8e9c301c9829bd8f569a5dddfab2fee9efce51cdbdfb1a309c99fe5e108e484d5a9088b9dd69502f6d6f1e302d989f28701e0e7aad55d000601ec0181fd9b2287f38912e9a29309edffcd04eeebef02bb91977cc8e3699fff238ad5208fd71586b326000701ec01989f02000601ec01a92085230bd506001a01ec019f0101000015010101230c1e1304140c0b010d0b14000514010d0d01181407151503181b0f030201011011000a039a010bdb299709861cf490aeb58f11ac89e8d3890cb1e2b8bbab07f1908cd4a705e483a2f18302d0b0849c8d01c9e9cfaabb69dbf2d9a53086eea8cb1ceac298ad09ce96888f08e8c6efc7088fb2999b02f897cfed02dabbb38901e1dafcdb5d000601d501a5bdb52299b5e712f2f9bd09f388e304f1aca102bb91977d88ed69d691239cdb208fd715919d26000701d50199f102000501d5013ac72085230bdb07001901d501138f010100001302011a091523020201012e030c030404021219000701c00112f102000be729a309861d91dfe98deb11bdecd8d58d07f99a9183e305e9f9c89caf02d388db81a101cbb8b6cdc76ac89ccd9930b88d80971d8887e6c109d882cceb08f1cba4830897db9fa702fb998c8102dd9eb58d01e3c2a0e70187b4b0f145ecbde922bcbba31386a89109fd9b8f04f6ad8502bb91977e89816ac2b523c0e7208fd715a6f10cd6f706b6ab039d9501e0a375bd3b832085220be70ad709eb0983038101e701a5694d372321150f0b070503011312f0010201b900350101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 261 0x108702130518077a030b19180c010307021100064501f9021701186404102e05090205060c050ff71200056501e90100050601e50100050601d70100050601cd0100056b01c5020103100814050f1a370d080201010e1100051c01bd02410706040c021701181501010118180d02040402141700053301b7021b1702181809080403180a0e0f02050310050fb5020300000f9f02020704060e1806121601012f0d010b0110050200000f99340005060195010005060191020100000f830700050601f90100050601eb020100000ee302090108072e02180f020601090126170210050ee1020300000ed3023408090f100815171b0108110c050ed102033500430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block37 (.nil))
      36 252 0x11f10202060101020311065e010241071854090301120511ef1900053701e90100050601d70100050601cf0100050601b30100050601ab0100053801a1020205030e222e02150201170d09040e05119f14000519019d021103181c21020a1b2402050202020e05119b0203000011951a00050601057f01118702031f091902231915020e0b010c0502000010fb1600051f01eb020e0705093c0311010617191107010e0510e91400052d01c90100050601bf0100050601b90201000010b5020c010c0c071001047219011812091501100510b31c000519019102101a0730150318120204120501010e05108f02030000108b02011c00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block38 (.nil))
      35 170 0x14ab02000506019f0100050601990201000014850700050601e10100050601c50100050601bf0100050601b30100050601ad0100050601a3020100001393021d04011307380d0201300d0503010102100502000012f30210120d0d18041219012f031003040e0512f13200052501d50100050601c10100051f01a5021305181105010d042003040a07010e0512a30203000012971a000506018f02010000128102010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1367,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block36 (.nil))
      15 1432 0x1404200f1819070502070101010d000903e10116bf02000400060293011abd8e8691c90ff1bbd0bddf0bacbcf0ac8d079ca6dee1f105a5e99ae9f503e494a5b9af24000601ef0102a2bfb088e906000601e901018485c4b2c706000501e3013dcfb0fdff05001901de010503e0010a01d9010503e0010501d40101beb3ebb905000603e00193d5e5e7018880babb09000509f2013d01bb012e0add03001a03d601be01150301060110050b10030204010102030f1109020201010218054fb7aa92b4db0add2899098602b48cf4f5fb01b8ee92f9fd60eabad8a32c81ec90ed1ab4a7a3db08e6e2b6c90889d8c8d107b883999d02d8c8989b02bdabdddf01cedec1dd5dfcb5933fbbf9931fa9bcb111a7cfcb0988c89504bce48702bb919772c79b60e59720a1dd208fd713adeb08e6a505f5af02f7b701950006029b01d11dc11e0add06001a03b9019f010400001b031630020b0c010e1d050209010108030112000000010101032e0215330a0a1201090129000b06c1010601f2011ad0edd7f7b10ffda89b94b70bb4f893b39507a1d88cac9905a9e2deb1bd03e6fdb1918702b5f2d9b9b302a49883f0d130000601c2010184e881e1df06000501bc013dfdabbed705001901b70107b3eed69705000a01b20102bbfa9cdd05000501ad0101bfc1eca101bdc9aaeb0194c3f6ff0f003d019e012c01001b019e01169b010b8f024ff2c987e6930ae528a1098601b9f882bc8561b2d6d09b2ca2d5f5f51ac880ad9308edaae4b1088fdbc0f907bdc99da502dac995d302bf98b4b701cff8d9e55ec2c08b3feba48b1fc0ead911b4c483098fa9dd04c08f9f02beaea5739cd36985dd20b9e5208fd713bca308eced05f5af02f9cf79000501d20135f91dc11d0ae507001901d2010b8d0103000015d302000af728b309861afda4effcbb1097fcc397bd0bc7fdc2a38707ade792f3b305b2d496b2bf03eda9ebb6ad02b9f7dbd19102a7ffc0ba9b01bcae9db0d70186c5cbebf562d595be892cecc3f9a71af4a8e2b108fc8dcbbb089da28fd307ca86e6b702df8baff102c3acf7bd01d2d3cff75fe098d940d5e4d91ff5b2f311d1ca81099ec59f04c7d0b502c2c1b774dcf16985dd20eff7208fd713dce108fbcf05f5af02fec501ad000501cc0136d31dc1260af707001a01cc01d20102000015ad02000b8128bd09861b95fcb69bdd10a6e4a0c3eb0bd2c7ce8bf107b4c4ebf0a505b7cc8aebf903f0ed9a83fb02bc96f9a5b702aa8ea99bfd01bddac8e3a163afb8b3ff2d95c897d11b8cf88e970984a884dd08a4e5e68507d0feabc102e1ccccd702c5d4e3eb01d494ae8160b7e6af4190faaf2092cce511e1dbc709a6ff9904cbe6b302c4e8c175c7d76985dd218e81208fd713eee70983e905f5af0381a301cec76c9937851dc1250b8101b2001901dc0115ac010200001a0a1d132b0201020a0d160c0d030e15000a0392010b8f28cb09861bb8c3e5adf310bbc2a39bc50be1afabb89f07bdfb9bd2ab05bec0e1899703f5e58ebdb502bfa9899bb901bfcbebf6ef64ade9a5f12dcf81a8bf1bafb3fed9098fe6d4f308afaaf8cb07dad8f2cf02e58ea89902c8f2fbc501d6a2988f63000601c701e3e5c120bbbdeb11f8a7a909b2e9f704d1d1fd02c885cf76dd996dacc521b88f208fd714888926000701c701858d02000601c701cb1dc1240b8f06001a01c701f90101000014eb02000b9328cf09861bc2b3cea0e710c1b8c8c6f10be5ccfcfbe307c0d3f2b7bf05c0bdc2ecfb03f799d4a9a102c09bfbbd9501c090e3d7f364d1f7a1ed2ddfb69b831bb9a0c3b509938aebe708b2acb4df07ddbbf4d302e68ee6f502c9e9a6f101d6efa4930187b4b0f141fbbafd20c794ff11fee1c509b69adb04d3a7c902c8fbd37787f56dd3f121c493208fd7148fa50cd6f706b6ab03869901e0a36c9937df1dc1240b930ad709eb0983038101e701a5694d372321150f0b070503011314ea010201ca00190101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1367,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 275 0x1087021104030d0b1005033018210304091100066201f9020a1814041807100126060d0404080e050ff71400056201e90100050601e50100050601d90100050601cd0100057901c5020601130514270c190b090409020501040202121500051701bf02070204060113191801a114020a03010e050200000fb70223141404110402092502010d0b010e050fb5020300000fa1020d2110050b14170f0901180612010e050f9f021008040f092504033306060105040e050400000f995a0005060195010005060193020100000f850700050601f90100050601eb020100000ee302180301302b0527080105060607010e050ee1020300000ed30202050c2418140417121208060c050ed102033300430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1367,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block41 (.nil))
      36 262 0x11f10220160217010a0e130201012a0702110101010102140511ef1b00053901e90100050601d70100050601cf0100050601b30100050601ad0100054201a102060b0303011701180a0e13050c0438011005119f16000521019d022f0116020d0a011816010118150302080603020201011605119b0203000011952200050601057d011187020a180a04180f1809062a02070f010e0502000010fd1800051f01eb021f1305230b02111e01070d0103010e0510e91400052b01c90100050601bf0100050601b90201000010b502110504080c3f0d111f09070502020e0510b31a0005170191020705050409122b1c151b01190c05108f02030000108b02011a00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1367,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block42 (.nil))
      35 207 0x14ad02000506019f01000506010501ac0114870200050601e10100050601c50100050601bf0100050601b50100051f01af020c0e1206410402012c030c0601070e0513ad0203000013a302010000139302471918171204030e0a110601020701070701120502000012f302050c080f080118160101181805050c03100512f10203000012d55500050601c30100052e01a7021516074135020f02030201020c0512a5020c040101182f1603181809100c0512a302050000129929000506018f02010000128302010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block40 (.cons rankEight1155Head1259component_07Block39 (.cons rankEight1155Head1259component_07Block43 (.nil))))
      21 261 0x16c3020e080501250801012a060b0d012109030314000c01b8011105020a0e15010c0e1711051d07010b03011213001301b4010a0c021e100220400208060104040e0f000e01b201e902020c40110f1a15010c0703050c0514e7020314000501a101153c1b06020b1101210b03020c0d000801a501c701002601a50116c3021a0218090c03121c01171703050703020701120516bf0203000016a1021e042b150802120419011a0b0b010e0502000015d70201000015b13b00051d01fd0211150a15022a0714081313070c0514fb1200052701ef0100050601e70201000014db020204011a1618620e07030a1c0c0a0c01100514d70203000014c502012400270101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,true⟩],1721,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2209 0xdb92aef098613e9d7829ff50981bee9dffb06cdf2abb5a70380bfcdf5a901e6d9aedfff78ebe1d0e136f6e6c7cf20fabdc4c90afe94c1c30a8a80c29b09a9a9c9f903ae809689038de398d301eed58ee575a2fab156000501b2018c94b303001101b2018efb8958e0c128b8b918a1ef0c000701b201bbd902000b01b201b901001a01b201f30100050f8f01f102000dbb2af1098613ecd0bff4af0982eab4a9a106cef095a6e50380f8e6e38b01e6fbd7a1ed78fddebcb336fefcb2dd20ffb184eb0affe5d6f90a8bc0b48109aadb8afb03aec091ab038e9eaea901eef8ceff75b4b3a358000501b201919dc903001201b20190ab58e0c128bebb18a5bd0b000701b201bc9b02000b01b201bb01001a01b201f001000501b201e302000dc52afb098613fbaff49ad10989c4a997df06d3e5a6de9b038396e387f501e8a7a1eb9379d7ced6cd37a7e9caa32197f2c6950b87fbc2870a92ffecff09b1d2d08503b0fff9d50390c69ad701f0aa9081768bcfdd58000501b201aacbb703001101b2018ffad558e0c128dcc518b7c30c000701b201bee502000b01b201c501001a01b201e201000501b201d902000dcd2b830986148795eaecb9098ef2d3bcf706d7dccea4930384fbc6befd01e9b0c3f2cb7a9fc2859537c8c0f6db21abc0c79d0b8ec097df0a98ffb49709b798d48d03b2ffe6dd0392b2f1af01f1b890e976d1b3a558000501b201bef08f03001101b20190cfdd58e0c128f4cd18c5fb0c000701b201c0ed02000b01b201cd01001a01b201d801000502e801d102000dd32b890986149082a3e9e70992f5b398e906dad68bf8cd0386a79188a301ea97bdb8957ad5b8c88b37e182b88521ba9b88830b93b3d8810a9dbf89c909bbad979303b4bfd8c30393e4b2b101f2a2d1b77785ddfb58000501b601ce8bd103001201b6018fc358e0c12986d318d0e50b000701b601c2b302000b01b601d301001a01b601d0010203000705ad01c902000dd92b8f09861498eedce7950996f892f4db06ddcfc9cd870387d2dbd1c901eafeb6fddf7b8baf8b8137f9c3f9af21c8f5c8e90b98a798a30aa1fedefb09bfc1da9903b5ffcaa9039595f3b301f38d928577ba88d158000501ac01dda79303001101ac0191cfa958e0c12998d918dbcf0c000701ac01c3f902000901ac01200dd903001a01ac01c801000501ac01c102000ddf2b950986099afaf2d0cd06e0c987a1c10388fea69aef01ebe5b0c3a97bc1a5cdf7389285bad921d7d089cf0b9d9ad8c50aa6beb4ad09c3d69d9f03b7bfbc8f0396c7b4b501f3f7d2d377eeb3a73ef4f8df22ecc2d51194a0f75e000d01a701928f8f58e0c129aadf18e6b90c000701a701c5bf02000901a7011f0ddf03001a01a701c0010200000fab02000df12ba7098609a78391e4a306e9b5c09eef038d8185f6e101ee9a9d94877ce38996d938dbc9fed72283dfcc810babf599ab0ab3fdb4c340000601a401bbff91c101f6b794bd798bb3a93fb6ddf7239a959b11a699cf19000d01a40193cec158e0c129e0f11986f70c000601a40103ca9103000b01a401f101001a01a401aa01000506e4010df72bad098609ab85f1c09506ecaefdf3a9038eacd0c08701ef8196d9d17d98ffd9cf38f48bc0812292ba8ce70bb0e8d9cd0ab8bd89f537000601ab01bdbf83a701f7a1d58b79bfddff3fd292e123a9b0dd11add6c919000e01ab018ea758e0c129f2f71991e10b001401ab01f701001a01ab01a301000806e3010f9f02000dfb2bb1098609addd86d2e106eeaad1d6a5038f9f829bcb01efc5e7ddad7dbcf9b0f33984b7969d229ca18dab0bb48b84b90abbbcedc13b000701a801bef9eb01f7e8d5bf79e2cfe33fe4b5fd23b3c38911b2d4c518000e01a901b8eb58e0c129fefb1998fd0b001401a901fb01001a01a9019e010203000605b801000dfd2bb3098609af88d19c8706efa8bbc7e3038fd89b89ad01efe8909f9b7dcef69cc5398ccd81ab22a194cdcd0bb5dc99ef0abcfcdfa738000601c701befef58d028c98f9bb090005048c013fedc7cb23b8cc9f11b593c30c000d01c60194ce8d58e0c12a84fd199ccb0c001302ec010dfd02001a01c6019b01010000181414393802100101020a00000003062d031107181d1102020e050201011024000a06c8010e892bbf098606f59bb6f0d70392afb09bf901f1b683aaaf7ebae3a2b139bdd083ff22bec9cf990bbfc39ab30ac5fc8a8b31000602c501c1fed8d901f9e196f57adcde810d000901a601c48db703000d01a60195cdd958e0c12aa98919b29f0c0014058e018901001a01a6018d010100000f8302000e932bc9098606fa90c8a88d0394cdacc0e301f2e1cdf3d57f94d3bccb39e6bd9bc522d78b90c30bc7d985c10acdbbc38909e7ddb7d303c4bec18303a2c9e7f101c1f69bef7bb3fabb52000903e501d0c8ad03000d01a00196b88358e0c12ac79319c4a50c001401a3019301001901a3010f8202000602cd019f2bd50986078083c3d1810397a4c1d3af01f4afc0fee9018080c0c2b73a97c09e9922f4c0928f0bd1c086850ad6baeded31000601aa01c7bea4cf01fce7d99309000601aa0188f2f9248ee89511dfc2a10b000d01aa0197b7cf68cadb2aeb9f09001a01aa019f01001a01aa01f501010000010700810eed02000ea72bdd09860783faeb96f9039989a58ab701f5b8e386a10180c8b3f0ff3ab897cad123888e93970bd884dbdd0adcbab58507afda939103c9be91d701fdf5d9fb0186e8a7a741adb9b124a38ced11e9be995f000d019b01988cd768cadb2b83a7090018019b011e0ea703001a019b01ec01020000000eb72bed098601f7cba795910181d89ace8f3af9c6a3c123afaa95a70be58e878d0ae8b9c3b50a80d8c9f703cdbdebe703aaf2edfd01c5e3d2e37dedfabf3ef4f8df1cccb6f111fdb68908feb5e9048af5c702b9e0910199b6e768cadb2bb3b71ffdd11398970cd6f706b2dd02f49301dfa574fb35951ff31d0eb70ad109eb0983038101e701a5694d372321150f0b07050301130edb010100000ecd02122709200c0c010601010a050ecb020301b3003f0101000100
      (by decide) ⟨860, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block45 (.nil))
      26 2275 0xcc929ff09861ef29c88eaf312c4c485a6c508b6b699d7ab0696ec81e29702e7bcddf2b901d7d7d1f7ef70fd92c4f133ad9fd9bf1ee7f9b5d90aa2d391f309b686ddcb08dbd591890392829f9902f3f1db8301f19af98f58000a01bc01c682eb03000901bc019ca4fd03000601bc01d49971b6db25e7c91ffdd116d7df0e000701bc01b7fb02000501bc013eed1ff3220cc907001a01bc01a901000504af01a302000ccd2a8309861efc86abd9df12cab780cfb908b98daee9f70698e7d5c59302e8af8fcdfd01d89ca2fbcb71a18c9c9533bdcbafdb1ef1e0b69d0aa5f5bcdf09b986c19708deb8938d03938295dd02f4e886af01f1e7d9eb5a000907a50124d1d3b704000901bb019df9d103000501bb0185fedd71dae725f3cd1ffdd116defb0f000701bb01b98702000601bb01811ff3220ccd06001a01bb01a201020000119702000cd32a8909861f8ae5e0808112d3a3b9cce708bd908ec5e9069be19399cd02e9dada97a301d9839cc19571d782df8b33d68cf1851f80baf7830aaae8fd8109bdc696c908e2ccd6930394c287c302f699c7b101f2daeaf56ea9a4fb64000501b801d68fa303000901b801a0b8cf03000601b801bec37290f92685d31ffdd116e9e50e000701b801bad902000601b8019f1ff3220cd306001a01b80196010005109f010cd52a8b09861f8fdaf1b7b712d69cf7a1a108bebbd98f8f069cdefd8b8b02ea93f3858501d9a5c5838371e8ffcadd33dea2dc931f85aeb7a50aacba92b709bf8688af08e3fe979503958282e502f6d4dd8701f3819ba36ebadded5b000501bb01dbcd8503000901bb01a1a2f903000501bb0186d3e572a2ff268bd51ffdd116edb30f000701bb01bb9f02000601bb01a91ff3220cd506001a01bb019301010000118902000cdb2a9109861f9ebaa5ddd912df89b09ecf08c2beb8eb81069fd8badfc502ebbfbdceab01da8cbec8cd729ef68dd333f6e49dbd1f9488f88b0ab1add2d909c3c5dde108e892da9b0396c1f4cb02f8869e8901f3f4acad6eef88c364000504b201ec86ab03000901bb01a3e1f703000601bb0193cb72d991269ddb1ffdd116f89d0e000701bb01bcf102000601bb01c71ff3220cdb06001901bb01118802000501bb01f702000ce52a9b09861fb783fcf2e712ede8e4c4f108c998add9bf06a4cdcc96fb02edddb9f39501dbb88991f372f8e6a7ed349fd1b5831faccab9b50ab9c3bde709cb8596df08ef8a9fa5039981dcf502faae8ab701f5b49e936fc6a4fd5e000501bc0187bb9503000901bc01a7f5c903000501bc0187fdf573b3af26bbe51ffdd1178aa30f000701bc01bfcf02000501bc013ff91ff3220ce507001a01bc01f601000501bc01d502000cf92aaf09861fe897ab9d83138ba7cd91b508d6cc97b6bb06aeb7ef85e702f299b2bce901de8f9ea4bf74acc6dca134f1abe48f1fddcdbc890ac9ef948309da8488db08fcf9a9b9039e81adc902fefde39301f8b481df0186e8a7a75f000502ed01bea4e903000801bb0105b09ced04000501bb0189d2c974e7eb26f7f91ffdd117aeaf0f000701b801c58b02000601b801dd1ff3220cf906001a01b801d401000501b801cb02000cff2ab509861ff6f6dfc3a5139494868ee308dacef792ad06b1b1acdaa102f3c4fd868f01def697ea8974e2bd9f973589eda5b91feca7fcef0acee2d4a509dec3de8d09818decbf039fc19faf0380afa49501e6cfc8f371a988c73ef4f8df22f8d4df66001201b20192af58e0c12789ff17b9990b000701b201c6dd02000501b20140fb1ff3210cff07001a01b201ca0102000010c502000d832ab90986139a8781b7d708dda68ca4f906b3ad80bd9d02f4b7aee1d301dfbae8ede57586b6f6bb359a98fbd51ff68efdb30ad284ff9109e1c3c1d90983f0eec303a0c195f30381a5cfc101e796c9a771cbfaab5e000501d70183b5e303001201d701bcf358e0c127968317c0b50b000701d701c7e902000601d7018f1ff3200d8306001a01d701c4010200000b030301191620110118180c03040204100000001419110601030e5b36370a24000b038c01852abb0986139d80bf8c9108ded1d6ee9f06b4aaeaaedb02f4f0c7cfb501dfdd91afd37598b3e28d35a2aee6e31ffb82bdd50ad3d694c709e383b3bf0985a2afc503a18191950381e0e59701e7ba89c171ddb39d3ef4f8df2388e6a55c001101af018ad29558e0c1279c8517c4830c000701af01c8af02000501af0141991ff3200d8507001a01af01c101010000000d9d2ad3098613c0b2a381c908eedcd5dde706c090e180c302fa9ef1f4cd01e2f8f7c5fb76f08dede53684b4ec8b20b5ecc0ed0ae7a495cf09f58289870995f4bbdd03a780d8ad0387a6e99f01eae48bf973aeddf55b000501dd01c593ff03001201dd01d1ad58e0c127e49d17efab0b000701dd01b4bd02000b01dd019d01001a01dd019b01010000120a0509181847010601050703010114000514010c182f0114020218100a0c05010202011011000a049e010da12ad7098613c6a59eaabd08f1b3eaf0b306c28cb4e3bf02fb91a3d09101e3bdc8c9d7779487c5893694e0c2a720bfd3c1b10aeac6c0bb09f881ecd30998d7bde103a880cef103889d94cb01ebab8cad73d1cfd955000501b201cfa6ab03001101b2018cfbf158e0c127f0a117f6c70c000701b201b5c102000b01b201a101001a01b2019501010000109302000da32ad9098613c99edbfef708f2dfb5b9d906c38a9ed4fd02fbcabcbdf301e3dff18bc577a684b0db369cf6adb520c4c781d30aec97d5f109f9c1deb9099a88fee303a8c0ca930388d8aaa101ebceccc773e388cb5e000501b601d4afc103001201b601919358e0c127f6a317fa950b000701b601b68302000b01b601a301001a01b601920102000001070081108502000dad2ae3098613d7fe90a59908f9b9aaa89706c7ffb08cb302fde8b8e2dd01e58bbbd4eb77fff4caf536c5e3c4fb20dd88c2fd0af4adc0ff0a818197b709a180c3ed03ab80b2bd038b8096cf01ed808dc974baa5853ef4f8df21edddaf1194a0f708feb5e9048af5c702b9e091018dfbbd58e0c12894ad188c9b0cd6f706b2dd03b8cd01dfa574fb35951ff3200dad0ad109eb0983038101e701a5694d372321150f0b07050301131084010201b900330101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block46 (.nil))
      29 2126 0x12d102000bfb29b109861db2c3e0f9b911d1c2a0c8ef088292bdace105f0c0e098a502d68694b9cb01cd9da5efad6bc08ddef330eecc889d1da8e0ebab09e2f5ceb908fbcb87c108a5caa9bb02fec3d7eb02e1ee8de901e5c29b8d5b000501d30146e2e99522e39fa113a6cb9d0a8e8f8304fbf29702b9e0917f96eb6bf6f123fcfb1ffdd115cafd27000701d401a2d102000501d4013be71ff3220bfb07001a01d401d001020000060f1d16012d010201052b140102011400090af70112b502000c8729bd09861dd082c9c5fd11e39b92c3cb088a97fce4c505f6b3dbc19902d8dda9cc9701ceeb98fac16cabfae4df319fcf8af11dc695ecf709ecdccefd0984cab2a508adf3afc70381c3bbb702e4d18fed01e7a8bda15b000601bc01a9e9c92386918513b9f9f10a98a1af0580f09313000601bc0196b76ce39524a1871ffdd115e0d10e000701bc01a5f502000601bc01a31ff3220c8706001a01bc01b40102000012a702000c8d29c309861ddee1fdec9f11ec87cbc0f9088e9adcc0b705f9ad9995d302da88f495bd01cfd292c08b6ce1f1a7d531b890cc9b1dd4f0addd09f1d08f9f09898a87d708b287f2cd038383ad9d02e682d0ef01e89bceab60000601e501cda9e32397c9f713c3d19b0a9daac50583af9113000501e50180d69d6d99a724b38d1ffdd115ebbb0f000701e501a7c702000601e501c11ff3220c8d06001a01e501a6010200000e0f08190c090201081018070b030202100000000d0107151701032d1206090f180127000c0caf019129c709861de8cca0db8b11f1fac6e9ed0890f1f1d38305fba8ecf8cf02dafba5f18101d096e3c3e76d85eafef931c8bca2b71dded7aea109f4f2ba8b098c89eba308b4eaf4d1038483a3e102e6f8fc9b01e8e8af8756000502f70147e4ff9f23a39ac313ca8bb70aa0dba9058583e514000601bb0180e16dbdb324bf911ffdd115f2d70e000701bb01a8d302000601bb01d51ff3220c9106001a01bb019d01010000129102000c9729cd09861df7abd581ad11fae6ffe79b0894f4d1aef505fea2aacd8902dca6f0baa701d0fddd89b16dbbe1c1ef31e0fde3e11dedb1ef8709f9e5faad0990c9c0d508b8ffb7d70385c395c702e8aabd9d01e9dbc0916a9dfa9f64000501bc01b4d3b503000901bc0187c2e303000501bc0181c0c76df3c524d1971ffdd115fdc10f000701bc01aaa502000501bc013cf31ff3220c9707001901bc01129002000501bc01ff02000c9f29d509861e8b809adf851286ccf6b983089aa2fbd48d068299d2938102de8bd3f1af01d286ff90e96e83d4f0b73281d590991e80fff08f0a80aad0850996c987ed08bec5bbdf0387c382cf02ea9793f501eaf581c95a000a01bc01cbf4cd03000901bc018aec8b03000601bc0195cf6ebbdd24e99f1ffdd1168bf90e000701bc01acbd02000601bc019b1ff3220c9f06001a01bc01fe0102000011f702000ca329d909861e94eabdcdf1128cbff1e1f7089cfa90e6d9068495a5f5fd02defe85ccf301d2cbd094c56ea7cec7db329280e6b51e8ae6f0d30a83ccfaf10999c8ebb908c1a8bde30388c2f99302eb8dbfa101ebc1e2a560000a01b901d7c59903000901b9018cc0df03000501b90182c0936edfe924f5a31ffdd11693950f000701b901adc902000601b901af1ff3220ca306001a01b901f601000604de01ab29e109861ea8bf83abc91298a5e8b3df08a2a8bb8bf106888ccdbbf502e0e2e983fb01d3d4f29bfd6eefc1f6a332b2d892ed1e9eb4f1db0a8a91d0c9099fc8b2d108c6eec1eb038ac2e69b02ecfa95f901ecdba3dd56000a01e901eee6b103000901e9018fea8703000601e901959b6fa881258dab1ffdd116a1cd0e000701e901afe102000601e901d71ff3220cab06001a01e901e50101000010050201100813052f012e040a0304020202120000007503181601010b0d1803140114041801102c000b04da01af29e509861eb2a9a69ab5129e98e3dcd308a4ffd09ebd068a88a19ef102e1d59adfbf01d499c39fd96f93bbcdc732c383e9891ea89bf29f0a8db3fbb509a2c8969d08c9d1c3ef038bc2dcdf02edf0c1a501eda884b956000901bc0123fab6fd04000901bc0191bedb03000501bc0183bfdf6fcc8d2599af1ffdd116a8e90f000701bc01b0ed02000501bc013deb1ff3220caf07001a01bc01dd0101000011c102000cbd29f309861ed4dda09eaf12b2eb93abe908aeb0da9fc70690f986b9a302e4e5c8dfed01d689deecdb7091a5bf8532fc9cd6eb1ecac4b48d0a98ec91af09ad87b2e708d3ac8afd038f82bbcd02f18ed8ff01efb4d6fb60000a01b901a3918703000901b90197a78103000601b901d4cd70cab725c3bd1ffdd116c28b0e000701b901b4d702000601b901b11ff3220cbd06001a01b901c001020000000cc129f709861edec7c38d9b12b8de8ed4dd08b187efb2930692f4da9c9f02e5d7fabbb101d6ceaff0b770b59f96a9338cc8ad871ed4abb4d10a9c8ebc9b09b08796b308d68f8d81039082b29102f28584ab01f081b7d75d000a01e501aee1d303000901e50198fbd503000501e50184ff9170eec325cfc11ffdd116c9a70f000701e501b5e302000601e501c51ff3220cc106001a01e501b9010100001b03161901180907050101050e210e08100000001f04010315182408030105112f040e28000a01c0010cc729fd09861eeda6f7b3bd12c1cac7d28b08b58acf8e850695ee97f0d902e783c584d701d7b5a9b68170eb95d99f33a589eeb11ee385f5b70aa181fcbd09b4c6ebe508daa3d0870391c2a3f702f3b6c5ad01f0f4c8e10186e8a7a73ef4f8df24c09ac51194a0f708feb5e9059bbad302b9e0910185bef771a4d525e1c71ffdd116d4910cd6f706b2dd03b7b501dfa574fb3ee31ff3220cc70ad109eb0983038101e701a5694d372321150f0b070503011311ad010101b600310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block47 (.nil))
      27 2515 0x14d902000b9f28d509861bd0b7bf848510c9ee8c9c830bebced1efb907c4bdd7818d05c3a4d9b48103f99a9ba59302c1bf9d80af01c0f2de99e965859f87b72df6dfc9991bc79fdf8f0997dff58508b6d094ed07e5e4fadf02e7c5b1cf02cccca8f501d7dceac967000601e801c2bbb120d7e1cd1292909909c0ad8704d5d78b02cbdddf77c4cf6ec9f521e89f1ffdd114a4f926000701e80189bd02000601e8019b1dc1240b9f06001a01e801d8010005119601011b05121917130516030d04020204100000000d0d03172804040712120b140c20000a13ea010ba728dd09861be48c84e1dd10d5d482edeb0bf48594a9f107c9ec81a6a505c79c80f9f902c3a480b7b701c1fc80a1a165cd92b5ff2e97b6f5d11bdaede097099ea4cadd08bccfdc8507ebaafee702e9c59ed702ceb8ffcd01d8f6ac815d000501d90142f1e6a920ef82e5129f84d109c78ecf04d980b302cdc9e77899d76f98cd2280a71ffdd114b3b127000701d9018bd502000601d901c31dc1230ba706001a01d901bd010100001c0101180b070643051b020e03010101101600070dd50114b102000bab28e109861bedf6a7d0c910dbc6fe96df0bf8a0b5c78d07ccc396b8f105c997d4dcf502c496b292fb01c2c0d1a4fd65f18c8da32ea7e2cbed1be4d4e0db09a1c6f5c908bfcfbfd107ee8e80eb02eac5959b02cfafaaf901d9c38cdd61000601c10189bbe520fad3b112a5beed09cabfb304dad58702cebfeb78c49b6fbff9228cab1ffdd114bacd26000701c1018ce102000601c101d71dc1230bab06001a01c101b00102000014ab02000bad28e309861bf2ebb987ff10dec0bbeb990bfaae8695db07cdeee1829705ca95beceb302c4cfcb80dd01c2e2f9e6eb668388f8f52eaff8b6fb1be9c8a0fd09a3988aff08c18fb1b707efbfc1ed02eb8590bd02cfeac0cf01d9e9bd8b66000601be0195a6c32180bbd712a8dbfb09cc97e504dbbfb102cefaed78d9bd6fd3cf2292ad1ffdd114be9b26000701be018da702000601be01e11dc1230bad06001a01be01aa010006038301b328e909861c81caedaea110e7acf4e8c70c80d6f881c507d1f1c0de8905cd8efca2ed02c5fb95ca8301c3c9f3acb566b8ffbbeb2ec8b9f8a51bf8a2e1e309a88bcba108c5cf86e907f3d484f302ecc582a302d19c81d101dadcce955c000601c501b8e6dd2191f4c912b2b3a509d1a0fb04ddfeaf02d0abf37999a3708ed122a4b31ffdd114c98526000701c5018ef902000501c50138ff1dc1230bb307001901c501149701010400060ad60113f302000bbf28f509861c9f89d5fae510f985e6e3a30c8da8dbd99907d9f78095ed05d381f7cbe102c8d2aadccf01c597e6b7c967a4ecc1d72ef9bcfaf91c95d7e3af09b1f2cbe508ceceb1cd07fbfd8aff02efc4e5ef02d3ff83d501dcc2f0a961000501be0143ffe79121b4e6ad12c5e1f909dbb3a704e2fcab02d38dff7a98ef7184d522c8bf1ffdd114ded927000701be01929d02000601be01bb1dc1230bbf06001a01be01f201000605fe01c928ff09861cb7d3ad8ff31187e59b89c50c97eceee29f07e0d0f584ab05d7f789839702caf0a781b901c6c3b180ef67fedcdbf12fa2aa92bf1cae99a4d909ba88b6f308d68deacb0882f4d08902f284ce9902d6a6f08301de82e28f5c000601be01bafce721d1efeb12d5f3bf09e3eda104e78ffd13000501be01839968cadb22e6c91ffdd114f0df0e000701be0194fb02000601be01ed1ff3230bc906001a01be01d501010000000bcb298109861cbcc8bec7a9118aded8ddff0c99fabfb0ed07e1fcbfcdd105d8f4f2f4d502cba9bfef9b01c6e5d9c2dd6890d9c7c32faabffdcd1cb38ce4fb09bbd9cca908d7cddcb10884a6918b02f2c4c9bb02d6e285d901dea992bd63000601c101c6e7c521d7d89112d990cd09e5c5d304e7faa713000501c10198bb68cadb22eccb1ffdd114f4ad0e000701c10195c102000501c10139f71ff3230bcb07001a01c101cf0101000013c502000bcf298509861cc6b2e1b6951190d1d486f30c9e95e0ce8907e4d3d4e09d05daf0c6d7d102cc9bf1cadf01c7aaaac6b968b4d39ee72fbaebd3e91cbcf3e5bf09befbf79508dacdbffd088789938f02f3c4bfff02d7d8b18501def5f39966000601c101debd8121e3a8dd12dfcae909e8f6b704e9cefb13000501c101c2ff68e9ed22f8cf1ffdd114fbc90e000701c10196cd02000601c1018b1ff3230bcf06001a01c101c40102000013bf02000bd1298709861ccba7f2edcb1193cb91dbad0ca0a3b19cd707e5ff9fa9c305dbeeb0c98f02ccd58ab8c101c7ccd388a768c6d08ab92fc381bef71cc1e7a5e109c0cd8ccb08dc8db1e30888bad49102f484bba102d893c6db01df9ca3c766000501be0144eaa7df21e9918312e2e7f709eacee904eab9a502b9e0917bd8a168fbf322fed11ffdd114ff9727000701be01979302000601be01951ff3230bd106001a01be01be010005068a010bd5298b09861cd59295dcb71199be8d84a10ca4bed2b9f307e8d6b4bc8f05ddea84ac8b02cdc7bc948501c891a48c8368eac9e1dd2fd3ad95931ccbcea6a509c3efb7b708df8d95af088b9dd69502f584b1e502d989f28701dfe984a35d000601d50181fd9b21f4e1cf12e9a29309edffcd04ec8df913000501d50182e5699fff238ad51ffdd11586b30e000701d501989f02000601d501a91ff3230bd506001a01d501b301010000091408080c30320f020302010c12000704bd0113a302000bdb299109861ce3f1ca82d911a2aac681cf0caae7c4a5dd07ecd994988105e0e3c280c502cef386ddab01c8f89dd1cd69a0c0a4d32febeed6bd1cdaa8e78b09c8e2f7d908e3cceae1088fb2999b02f6c4a3cb02dabbb38901e0dc95ad61000601bc01a5bdb522869ac112f2f9bd09f388e304eeccf702b9e0917cc2cb69d691239cdb1ffdd115919d26000701bc0199f102000501bc013ac71ff3230bdb07001a01bc01a20102000001070081000be7299d09861d81b0b2cf9d11b483b7fcab07f4ded3cfe505e6d6bda9b902d1ca9beff701cac690dce16a8cadaabf309cf1d9911cf7dde8d709d2c9f89d08eccc95c50897db9fa702f9c4879702dd9eb58d01e2c2b7c161000501bb0145ecbde922a98ca51386a89109fd9b8f04f3caf302b9e0917dc2976ac2b523c0e71ffdd115a6f127000701bb019d9502000601bb01831ff3220be706001901bb0113830101000012e502000bf329a909861d9eef9b9be111c5dca9f78707fce49387c905ecc9b8d2ad02d4a1b182c301cc9483e7f56af89ab0ab30cdf4dbe51d9592eaa309dcb0f8e108f5cbc0a908a084a5b302fcc3eae302e081b79101e4a8d9d50186e8a7a746b3be9d22cbfe891399d6e50a87adbb04f8c8ef02b9e0917ec1e36baed923e4f31ffdd115bcc50cd6f706b2dd03a0b901dfa574fb3bbf1ff3220bf30ad109eb0983038101e701a5694d372321150f0b070503011312e4010201bf00330101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 218 0x108702040d06011602430201010d0c110403150301120510851900053b01f50100050601f30100050601e50100050601db0100050601d30100052301cb0215071107130518110202030b0d180c03020812050fc91800052901c30100050601ad0100050601a50100051d01a102130501024913280b0b0305080c050f9f020300000f9d020100000f8f020d0403090f13010e0e1302032c110405010212050200000f853800050601f70100052101ef021c01060114132116010f02071603180110050eed020300000edd020100000ecf02012400450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block49 (.nil))
      36 184 0x11f90200050601e90100051e01df021e052b06171503011107180c01040701101300052201c30100050601bb0100051c01b102020104021930740319180d0801030e0502000011ad1700050601a50100050601990100050601055601118b0200050601f90100050601d70100050601cd0100050601c70100051e01c3020802010b0e1404110771063105070b02101300051a019f020100001099020109030404341c24250406020c05020000109502011d00450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block50 (.nil))
      36 249 0x14c102210110042e1b0203180610040b090201100502000014b502190102160218290402011104032504040103120514b10203000014af02010000149b3d00051f01f7020f0c011817010e040204111e19190e0513f51400053301d90100050601d30100050601c70100050601c10100050601b70201000013a7021e064113051e0e010a010a0513a3020300001387021a0e0e061719130203140311160b0e0513852f00052501e70100050601d50100051f01b702130b0516031701070f19310216010e0512b50203000012a91a00051c01a1020502290304082222140c010901020e05020000129302010000128102011f00450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block48 (.nil))
      22 2025 0x16f5020004000601d9011a9fbecbb8ed0fdfd8e0bbdb0b9fe3fbe1c107949cdab2b5059ff2f5bec903dff6d3f5eb24000601b501029ffab2ad8d06000601af010182f1e8abe306000501a9013d8ab99cfb05006501a401270ad703001a03b701f4010bbf024edebbe2aac70ad7288d098602b1b49e90e701b79fabd6f15ffe90e4af2bd0cdb9a11a96e1d5c708dcf5f1ed0880d4949507b3eed69702d5c6dc8702bbfa9cdd01ccf79dd15d93a4df3f98b8f91f86b6f5119df8a10983beff04b7e3a302b9e09171c78760af85208fd71ffdd113a38108e1af05f5af02f5e57e0006029301b31dc11e0ad706001a03b701ba01040300060bc101000100060294011aae9dffdf8f0fe8c599b9890ba68cedcdab07989fba8ea705a2ecb3938303e284a4c4b924000601f00102a19c95f5ef06000601ea010183bbacefe106000501e4013dace1dee905001901df0107afda939105000a01da0102bac8dbdb05000501d50101beb3ebb901bcdeea9d019382eac1018880babb14000509ca015dc7cfb556c68df755e5a4d344ce8fc93fbbf9933ef4f8df3180f8eb2daae8e920003501a401340add03001a02fb01d9010bad024f8ad9ff9dad0add2893098602b2dfe8da8d01b886a59cbb60b487a7a52be98efacb1aa5bc96ad08e1e9b28f088593e9c707b883999d02d786cded02bdabdddf01cdeaaedb5dc7cfb53fbbf9931f97efe711a7cfcb0988c89504baa2a102bcc29d7286ed68cadb20a1dd1ffdd113adeb08e6a505f5af02f7b77e000601d701d11dc11e0add06001a02f501ac0103000016b7020009000601d9011ac1f2c5bce70ff4ab908af10baec3b087e3079dcde4b3bf05a6e3dad8fb03e4ebe5ada102b4c4cc919502a2f3f081c730000601a90101849db2f58906000501a3013ddac2b6d1050065019e012701001b019e0116b6010b9f024fc5d7d0b6b50ae5289b098601b98fc7a3f360fbfad5ed2c89e6a7831ab98a97b508e8ae87e7088b93b0df07bdc99da502d986baf502bf98b4b701cf83f0935e8db2fd3feba48b1faf90ff11b4c483098fa9dd04bdcbc902beaea572dbf568cadb20b9e51ffdd113bca308eced05f5af02f9cf01cec76c9935f91dc11d0ae50185001901ea010b9b01040000062f0d270102080b010101010c13000a06ee010af728ad09861aee90e2afcd108ef0bb82fb0bc1be85cba107a9d683c79505afd093d6a903eb94d7998b02b8c7abed8702a6d99adbed01bbc4b3f4d10185fa80c183629dde9ecf3ec1bbfc9b2cd3aaeb811ae599d9e708f788c8cd0898d2b0f507ca86e6b702ddc690a702c3acf7bd01d1dda3b15faab2ff40d5e4d91fe3bbd511d1ca81099ec59f04c588c302c2c1b7749ba76bc0bd20eff71ffdd113dce1019f000601cc0102fec503000501cc0136d31dc1270af707001a01cc01eb0101000015c502000b8128b709861b86dab9c4db109dcfefa99d0bcc8298d4a707b0aff8b5d305b4c5a58ddf03eed6889c8d02bae5a891f102a8e6ebaabb01bceffebdf762f7ceb8e92cfc9882c71afddb9b9108ff9eb3db08a091e9f307d0feabc102e085f8d102c5d4e3eb01d39d95976081cfb94190faaf2080c59311e1dbc709a6ff9904c99c9502c4e8c17585d16ca2eb218e811ffdd113eee7019d000701df0181a302000601df01851dc1250b8106001a01df01c4010200001a02181a181005031818140201020e14000903b601159102000b8f28c509861ba98eb3c8d510b2a29ef8b30bdae1ccfac907b9e182b6dd05bbb68aa89103f3cb99d3c302bdf5d6929f01bee09a8af963f5b8aaa72db5b0f0a91ba083dcff098ad6c9d508aad186bd07dad8f2cf02e3c5d7bf02c8f2fbc501d5a9e7d967000601cb01e3e5c120a99f9d11f8a7a909b2e9f704cf84bb02c885cf769abf6dacc521b88f1ffdd114888926000701cb01858d02000601cb01cb1dc1240b8f06001a01cb01900102000001070081158302000b9328c909861bb2f8d6b7c110b8959aa1a70bdefcee97e507bcb897c9a905bdb1de8b8d03f4fefa87f702bee887ede301bfa4eb8ed56499b281cb2dc5dcc6c51ba9eaddc3098df8f4c108add0ea8907ddbbf4d302e4c5ce8302c9e9a6f101d5f6c8b570000501e70141fbbafd20b4efe911fee1c509b69adb04d0d98f02c8fbd376c5836dd3f121c4931ffdd1148fa527000801e7019901000601e701df1dc1240b9306001901e70115820102000022221016021007013c01020603010e0000001d223e010c290a0a0821000b01dd0128cb09861bb7ede7eef710bb8ed7f5e10be18abee6b307bde3e292cf05beafc7fccb03f5d8eaa29102bfa1a0dbc501bfc793d0c364abaeed9d2dcdf2b1d31baede9de5098fca89f708af90dbef07deedb5d502e585c9a502caa4bcc701d69cf8e361000601de0187a5db20bad88f1281fed309b7f38d04d1c3b902c9b6d576daa56de7c721ca951ffdd11492f326000701de0186df01dfa56c9937e91dc1240b950e001a01de01fb010100000f081a170f0a1305150102170104080d1016000a01cb010b9928cf09861bc1d88adde310c181d39ed50be5a5e083cf07c0baf7a59b05c0ab9bdfc703f78ccad6c502c093d2b78901c08be4d49f64cfa8c4c12dde9e87ef1bb8c59ea90992ecb4e308b290bfbb07e1d0b7d902e685bfe902cb9ae7f301d6e9d9bf0186e8a7a7429efb9720c6a8db1288b8ef09bba3f104d3988d02caacd97784e96e8ef321d6991ffdd1149a8f0cd6f706b2dd0387eb01dfa574fb37fd1dc1240b990ad109eb0983038101e701a5694d372321150f0b070503011314ed010101c100230101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1361,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 235 0x10870217030720082a062d04020e0503010e0510851500053901f50100050601f30100050601e50100050601db0100050601d30100052101cb026d01030631130c0f0218180d0405010210050fc91600052901c30100050601ad0100050601a5020100000fa1020d02351e100213052c0201020c050f9f1800051b019f021a101701181601011811050101070e0410050f9d020300000f91021305140418121903010106230703060e010112050200000f853600050601f70100052301ef020702030103010101190b0d7810050f34070212050eed020300000edd020100000ecf02012600450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1361,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block53 (.nil))
      36 207 0x11f90200050601e90100053101e1020a02011701181c29032107090c0f00053901c502051b330202013010050201010c0511c30203000011bd1800052201b1021f0901060d0c1806121302031811050b0b030101140502000011ad1d00050601a501000506019b01000506019702010000118b0700050601f90100050601d70100050601cd0100050601c70100051c01c3020f08050a06202a05010c2d0806020e1100051e019f02010000109902111b1c150201181401030306080204021005020000109502012100450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1361,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block54 (.nil))
      36 271 0x14c3020c170e1814190101010612130502071013000501e40114b50219040114100e2c043907050101020e0514b10203000014af02010000149b2100051d01f7021002110c250d2705042010010c0513f51200052501d90100050601d30100051f01c902230904172e02010810180d0a01010e0513c71400052701c30100050601b70201000013a702160306170206110118171504130e0f01100513a302030000138702025c040b1202110204010f0702010e0513853500052501e90100050601d50100051f01b7021a1e220e060d1d1602090c0201010e0512b50203000012ab1a00051e01a10203184419440403183d0b02070a0401011005020000129302010000128302012100450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block52 (.cons rankEight1155Head1259component_07Block51 (.nil)))
      22 139 0x16f90200050601057b0116bb0200051f01ef02030802161a120a2901021a0a0c010e0515ed1400051f01c902010000159502361002302e010104070d2e0101010e0515930203000015850201000014ff020e0901180e3206191907060401040201100502000014f1020e0502050e0a411f0612120501010e0514ef0203000014dd020159002b0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block57 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block44 (.cons rankEight1155Head1259component_07Block32 (.cons rankEight1155Head1259component_07Block20 (.cons hcut04 (.cons rankEight1155Head1259component_07Block3 (.cons rankEight1155Head1259component_07Block6 (.cons rankEight1155Head1259component_07Block9 (.nil))))))))
      21 978 0x73b018b01000d3b0115120d180e0a0e030403160217110801101100163901b90201000014890700050601fd0201000013f7020f0b0224050601111e190b0d18010e0513f502031c001007d50114b502000b8128dd09861be7b1cf96bd10d7d0fca78b0bf5b9eb89d107cadefea98505c7f0a9b7d903fcbdf9839b02c3caaa8dd701c292ffd58165d9989a9f2e9cf3ddb11bde929eb7099fb0dfbd08bdd0a6e507d0feabc102e9f08cf702c5d4e3eb01d99087e162d8e0cf4190faaf20f2f5c511e1dbc709a6ff9904d9c7d302c4e8c178a7f763aa83218e8120eff713eee70983e905f5af0381a3019b000601c001851dc1240b8106001a01c001b401020000148702000b8f28eb09861c8ae0c49f9310eced8faca50c84cdf8d6bf07d4b1cce5cb05cef9dab9b702c6e5eef79901c489f5e18f66dac3e3d12ed7d8fedf1c81b5b2b909ab91e69308c8b583eb07dad8f2cf02edbcabf902c8f2fbc501dba49aaf63d6a3a141e3e5c1219ce18b11f8a7a909b2e9f704dfc4dd02c885cf79c0f96bc0bd21b88f20eff7148889098fa705f5af03858d019a000601bd01cb1dc1230b8f06001901bd01148602000504c1010b9328ef09861c94edf7fd8710f2f594e4d10c88f8a1918307d792acaddf05d0fcb1cc9b02c7dbb9b9f501c4d0bc899366ffbdf8cd2ee8bf88a31c8bbfb89509aebfe88708cbbfc2ff07ddbbf4d302eebfebd502c9e9a6f101dbf38db363fa91dd41fbbafd21a8db9f11fee1c509b69adb04e19fa902c8fbd379ecd56bc0bd21c49320eff7148fa50992cb018b000501c4019901000601c401df1dc1230b9306001a01c401f9010100000107008113f302000b9528f109861c99f4d1ec8110f5f997c0e70c8b8db5aea507d8c2dc91e905d1fddd95cd02c8969edba301c4f3df9d956791fb838b2ef0f28d851c90c4bb8309b096e98108cd84e2c907deedb5d502ef81cbc302caa4bcc701dc9ac6f5648c88fb4287a5db21aed8a91281fed309b7f38d04e28ccf02c9b6d57a82c36bc0bd21ca9520eff71492f309949d05f5af0386df019e000601c001e91dc1230b9506001a01c001f20102000013e702000b9928f509861ca48285c9f510fc819cf9930c8fb7dde8e907dba3bbd9fd05d480b4a8b102c98be99dff01c5baa5c59967b6f598872f81d896c91c9acec0df09b3c4eaf508d08fa1dd07e1d0b7d902f0858b9f02cb9ae7f301dce9b9f964aff7b7429efb9721bad2bd1288b8ef09bba3f104e3e79b02caacd97aae9f6bc0bd21d69920eff7149a8f0997c105f5af0387eb01cec76c9937fd1dc1230b990af709eb0983038101e701a5694d372321150f0b070503011313e6010201c300270101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2166 0x120a0e150201111f01020a0d0c00000006020103021b1301016c240c1d1807011021000a1381010df72b8b09861483b6818d85098d98c6a8eb06d6bcd5d9d70384b2ece2f901e984f4bbaf7a88d5b1b137be8fc4ff21a5a2f6990b8cb6a7b30a978bbf8b09d4a8a9b703b2aebfd9039c8db8bd01ba93f6dd76bb9d813e86d29f59000501b501f696b703000e01b501b4d965fca529f2f708000701b501b6cf02001101b501f701001a01b501ed01000502e701e902000dfb2b8f09861489968ea891098fe792929f06d8b284e2db0385a2b0dbb501e9c7ea83d37aabdc8e8d37ce86fae321aeeac9d50b8fce98c70a9a81d7bf09d78babbb03b3ab9d95039d83e3e901bac9b18976dd9f9d3e98bb835c000501b201fb84bb03000e01b201de9565fca529fefb08000701b201b9f302001101b201fb01001a01b201e80100050897010dfd2b910986148c8694f5d709918eb886f906d9acdca79d0385da92d7d301e9e9a4e7e57abd9fbcbb37d682d5d521b3ceb3b30b919a91910a9bbce3d909d8bcecbd03b3e9cbf3039dbef9bf01bae48e9f76eea0ab3ea1afb51bf0fe8f10fdbbbd61000d01af0190f2f365fca52a84fd09000701af01bbc502000f01af01210dfd03001a01af01e5010100000fd702000e892b9d09860998fa9bc39506df8ce9c2a90388a8dec18701ebb285c0d17ba6b3d2cf3885e8f78121d0a5ade70b9ae1e4cd0aa49facf509e0e5f2c903b6dfe4a703a0a1fbc301bc84bda377d4a6ff3ed6e9e15c000501af018c85c903000d01af0191efa765fca52aa98909000701af01c5b102001101af018901001a01af01d601000501af01cb02000e932ba70986099fbed98ad706e3f29f98f3038abfc8ae9d01ecd9abb5ab7bfe84bab538add3bdbb21e898bebd0ba2ddbfbf0aabc6e9f709e7ddb7d303b997cdfd03a2c9e7f101bd8a8f9178a9acc53f83afdb56000501af019898d303000d01af0192d6fd65fca52ac79309000701af01cdcb02001101af019301001a01af01ca01000501af01bd02000e9f2bb3098609a7aabcc6f306e9d2acb3ff038d8e9497d101eea28c8e977ce798d0c938ddb9dee72284efb8f10baca592fb0ab4a9b39309f086bddf03bc8de6b103a5ace9f501beaabe95798fb39952000901af01a6e2df03000d01af0193d3b165fca52aeb9f09000701af01d7b702001101af019f01001a01af01bc01000501af01b302000ea72bbb098609acc7d499db06edbd8ac687038eed9c88c901efa7f79edf7dada68a8138fda8caaf2297fedfe90bb2d4f5a30aba95e3fb09f5ccc1e703be87a1a903a799c0cd01bf95b2ed79d3b7d152000901a901b0bee703000d01a90194a6a965fca52b83a709000701a901ddff02000f01a901200ea703001a01a901b201000503f601a102000eb72bcb098606f592c6ea970392ababeab901f1b3cdbfef7eb9c0fcf139bd86a1bf22be9dadd90bbfb4b9f30ac5eec5cb0a80d8c9f703c1fa979903aaf2edfd01c0eb9c9d7adbc0c13dabe2a150000501a601c3f6f703000d01a60195cc9965fca52bb3b71f97af12dae90beb8f069ea302eaed01d9db1b000801a601b701001a01a601a001020000000ec52bd9098606fbedabc9e50395b1d9d08b01f39de8fced7fb498c1b339f4e89ddd22dfd891eb0bcac885f90ad08c9b810a8ab3918503c5aedeab03ae9185d701c2a6a8b77bd2c8a33db9a5b153000501a701d4f88503000d01a70196ddab65fca52bddc51f97af12def90bf6cd069fd315000501a7018b01000601a7011f0ec503001a01a7019101010000010700810f8b02000ecb2bdf09860396d8ffc4e501f48299a9a37fe8e2ccbd3a8cdbaeb322ee83cf850bcfabefd70ad4bdbfcf0a8ec7d48b03c6e9eac503afc2c6d901c2f6bff97c85cbcd3dd2d39f54000501a401dc9d8b03000e01a4019bc565fca52befcb1f97af12e6d70bfbc306a29d02eaed01dae51a000801a401cb01001a01a4018a01000501a4018702000ecf2be309860397c8c3bda101f4c58ef1c701808be9a9993a9cd2e49722f7cba2c10bd2c3e0eb0ad7b3d8830a91aad68f03c7e6c88103b0b8f28501c3abfaa57ca7cde93de3c7934b000501a401e18b8f03000e01a401c58165fca52bfbcf1f97af12ebeb0bfee706a3f914000501a401a101000801a401cf01001a01a4018601000501a4018502000ed12be50986039880a5b9bf01f4e6c9d5d901809dacd7c73aa4cebf8922fcaf8c9f0bd48fd9b50ad8eee49d0a92dc979103c8a4f6df03b0f487db01c3c6d7bb7cb8cef73dec818d4b000501a401e3c29103000d01a40197d9df65fca52c81d11f97af12eeb50c80b906a4e715000501a401bf01000801a401d101001a01a4018401000502c2018102000ed52be909860398efe9b1fb01f5a9bf9dfd0180c0b3b4a33ab4c5f4ed2385f6dfdb0bd7a7cac90adbe4fcd10a95bf999503c9a1d49b03b1eab38701c3fc91e77cdad1933dfcf5814b0005019e01e8b09503000e019e01839b65fca52c8dd51f97af12f3c90c83dd06a6c302eaed01dbfb1a0006019e011e0ed5030019019e010f80010200000eff02000ed72beb098601f5cafa828f0180d1f6e2d13abcc1cfdf238adac9b90bd8f3c3930adda088eb0a96f0da9703c9e082f903b2a5c8dd01c496eefd7cebd2a13e85aefb4c000501c101eae79703000e01c10197f965fca52c93d71f97af12f6930c85af06a7b102eaed01dc991a000601be011d0ed703001a01be01fe010200000f03290205051318230805030f040102100000000a01290e260202280602040c03060e28000a0199010ee12bf509860181a9c7cab73ae4ac969923a2cdda8f0be0ef9e850ae4c7c5ed0a9de89fa103cc97eccf03b4cdb58b01c59cc0eb7789bd833eafd0dd1bf0fe8f1181ada508e1d79703fdedb902b1f4ef0198ffcf58e0c12cb1e11383850cd6f706abd702eaed01ddaf728533eb1f8d1b0ee10aaf09eb0983038101e701a5694d372321150f0b07050301130ef30101018f00370101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block58 (.nil))
      25 2023 0x119902000d852a9909861f9f9ab8f9b912dfc388c8ef08c2d8d5ace1069febd898a502ebc89cb9cb01da91ddefad72a1d5def333f884889d1f94e8ebab0ab1cdceb909c3e387c10985a2afc50396cbd7eb0381e0e59701f3fa9b8d0183b99b5f000510c2012388e6a504000801bf0105a3f29704000501bf018796eb75d48f279c851f97af17c4830f000701bc01aea502000901bc01220d8503001901bc0111980102040007098801f102000d9d2ab109861fd8dbbd88b1138283d7ebb708d2b09ca59906ababf2cebd02f0e5b48cb301dda39fa18573f3fe8b9b34d7d0caf51fce96e0930ac4dcf5b109d5a899f90995f4bbdd039cb888d30387a6e99f01eae48bf970bdeb8b5e000501df01c593ff03001201df018fd358e0c127e49d17efab0b000701df01b4bd02000b0ac7019d01001a01df01f001020000303e0501040f06011d0b03081100050bfc0105110717010315080d0101011817010c08010201011616000b05ed01a12ab509861387e3e586c308d4fee88ecd06ada1a1d7c102f1d4f884ef01dde694e9a9749784e7f734e7c880d91fd7deb3cf0ac7f4e6c509d89eb2ad0998d7bde1039db4e68f03889d94cb01ebab8cad70dfeda754000501b201cfa6ab03001201b201b98f58e0c127f0a117f6c70b000701b201b5c102000b01b201a101001a01b201e90101000010e702000da32ab70986138ad3ebd48908d6a68e83a706ae9bf99c8302f28cda818d01de87cfcdbb74a8c896a534efc3dbcb1fdcc29dad0ac9c0df8f09d9d9bec7099a88fee3039df394ed0388d8aaa101ebceccc770f0eeb55e000501b201d4afc103001101b20189cded58e0c127f6a317fa950c000701b201b68302000b01b201a301001a01b201e601000501b201d702000dad2ac109861399848cd7e708dceacbcae906b381aef2cd02f4a3c3eea301dfaef5c295758098fe8b3597aea2851ff4b5ae830ad1bcba8109e180fbc909a180c3ed03a0aafec3038b8096cf01ed808dc971c5f3fb3dabe2a121edddaf60001101b2018ab5c358e0c12894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201d6010005068401c502000db92acd098613aaa4b4a98b08e4d6af878506b8e1bc8dd902f6f28fd7d701e0f7d69b8175e9ad949f35c794c3b120918ca8b70adb848dbd09e9e3c4e509a9a9c9f903a3a196f7038de398d301eed58ee572abfacf58000501d7018c94b303001201d701b1f758e0c128b8b918a1ef0b000701d701bbd902000b01d701b901001a01d701c4010200000c090404072e2b25070416040c000000090105043918040101300c0403060e24000b068501bb2acf098613ad94baf6d108e5fdd4fbdf06b9dc93d29b02f7a9f1d3f501e19990ff9375faf0c2cd35cf909ea32095f092950adcd0868709eb9ed0ff09aadb8afb03a3dfc5d5038e9eaea901eef8ceff72bcfbdd54000501b601919dc903001101b6018bc6d558e0c128bebb18a5bd0c000701b601bc9b02000b01b601bb01001a01b601c1010100000107008110b302000dc52ad9098613bbc4dbfaaf08ecc292c3a106bec1c9a8e502f9c0dbc18b01e2c0b6f3ed76d2c1aab335f6fae4dd20ade3a2eb0ae4cbe0f909f2c68e8109b1d2d08503a697afab0390c69ad701f0aa9081739281a362000501c201aacbb703001101c2018caeab58e0c128dcc518b7c30cd6f7069ea303bee515000901c501200dc503001a01c501b2010200000e18021f174a1405080e0007038e0110a702000dcd2ae1098613c784f6b0c708f1dfaa968906c2aca7baed02fb9fe3b28301e3c6a284b57798cee3eb3696e9d0a520c0f2c9e30aeafbc3a109f8b2bee909b798d48d03a890eaa30392b2f1af01f1b890e973d685db59000501b501bef0020013038d0181a365fca528f4cd08000701b501949502001101b501cd01001a01b501a601020000109f02000dd32ae7098613cfd58a999908f5d59bf49706c59cae88b302fcc789a6dd01e4aad2b0eb77cd98eef536aedce0fb20cf9e86fd0aefdfacff09fce3e3b709bbad979303a9cbf6bd0393e4b2b101f2a2d1b7748989853dabe2a122ce8bd166001201d801bfbd65fca52986d308000701d801998b02001101d801d301001a01d8019e010200000b2b2307160501350c0405010c0000000e0b370705071205191802170c22000a049d010dd92aed098613d8a59e81eb08f9cb8dd2a506c88cb4d5f902fdeeaf9bb701e58f82dda17881e2f9ff36c6cff1d120ddc9c4970af4c396dd0a8195888509bfc1da9903ab8782d7039595f3b34c000601b201bc8caf03001901b2018dfdd765fca52998d909000701b2019e8102001101b201d901001a01b2019501000601b201df2af3098613e0f5b1eabd08fdc0ffb0b306cafcbba3bf02ff95d5909101e5f3b389d778b6ad858936dec382a720ebf581b10af9a780bb0a85c6acd309c3d69d9f03acc28ef10396c7b4b501b883a6e374ef8fd93dabe2a158000501b201ddb28903000d01b2018ebbf165fca529aadf09000701b201a2f702001101b201df01001901b201108d02000501b2010df12b85098613fae5eda4b30989a2d4cadd06d3cccf8c9103838bc6ee9f01e8a0c48ef979d48ba6a737a69cb4a92196f7b8ff0b87d2bdd50a92da9abd09d093e6b103b0f3b3bf039adbf7bb01b9c3df9b768899d73debf5891bf0fe8f10eef1b108e1d79703fdedb902b1f4ef018ff6bf65fca529e0f11f97af12dae90bb1d9069ea302eaed01d9db728533eb1f8d210df10aaf09eb0983038101e701a5694d372321150f0b07050301130ff5010101af002f0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block59 (.nil))
      26 2257 0x160407161c191205011501021813050f000909c00112c302000caf29c309861dd191b4eecb11e3f0ecc2ad088abef792c305f6d0a4968f02d8eaa7dbc101cef2fe9da76cb08595b931a1bcc3f71dc7a4a8e109ed8c8dcb0984f5fae308c9d1c3ef0381d1fea102edf0c1a501e7b198c75b000a01e90187ba8303000901e9018188a503000501e901809ba16fcc8d2599af1f97af16a8e90f000701e901b0ed02000501e9013d0100050fcd01af01001a01e901c201000503a90118160101042704010a0e15060c00070dea010d0b022d042a040a1013020315040e0f000501010601bf010000000cbd29d109861df2d7acccd111f8819ae1970893d280c3b905fdab88f5dd02dbf0d5c19301d0dd99daa56daadcd9fb31d99ec0951de8df8cf309f89fd9d1098f93d09908d3ac8afd038586c5b302f18ed8ff01e9b790855a000a01c001af91f903000901c00186ddff03000601c001acb370cab725c3bd1f97af16c28b0e000701c001b4d702000601c001b11f8d220cbd06001a01c001050f9d0101070081129b02000cc129d509861dfca297f9e511fde1a7fca30896a0ccaced05ffa0b7fee102dce099b9cf01d1a08fa2c96dcde3b6d731e995f5f91df2a6e0af09fbb7cae5099289e8cd08d68f8d81038683a2ef02f28584ab01ea81fba95f000a01bc01babdad03000901bc0188adab03000501bc0181d5ef70eec325cfc11f97af16c9a70f000701bc01b5e302000601bc01c51f8d220cc106001a01bc019a01000501bc018f02000cc729db09861e8ad2b8fdc31286b1bbe4f5089a96be8afb068290becca702de87bfaea901d284bfceff6e82adc1e132818986cf1e80d29dc90a809bb4c30996bb8d9b08daa3d0870387beaf8902f3b6c5ad01eaf29c9f5a000a01bc01cbbe02000a07c9018ae4ad03000601bc01948971a4d525e1c71f97af16d4910e000801bc01b501000601bc01e31f8d220cc706001a01bc018e01020000128b02000cc929dd09861e8fb7eed48d1289a1c2b2bb089bbde3ffd506838b9690e902debfa1aac701d2a5fab3916e93f0f08f328984e1c11e85b687a70a81e7ad8d0997f699b508dbd591890387fcdde702f3f1db8301eb97d1f160000a01b901d1949503000901b9018bcc8303000601b901a8e771b6db25e7c91f97af16d7df0e000701b901b7fb02000501b9013eed1f8d220cc907001a01b9018a0100050ca1010ccd29e109861e9982da81a1128f81cfcdc7089e8cafe989068580c599ed02dfaee5a38301d2e8effbb56eb6f7cceb3298fc97a51e8efddae30a84ff9ea1099aecb1e908deb8938d0388f9bba302f4e886af01ebe2bd9557000a0ae801dcbfc903000901e4018d9baf03000501e40182d2a371dae725f3cd1f97af16defb0f000701e401b98702000601e401811f8d220ccd06001901e40112810101000070081c0d1f46020d0303030101010e0000001105051818180b0d131d03030f0102011029000b068e01d329e709861ea7b2fb84ff1297d1e3b69908a282a1c7970687f0cbe7b302e0d68b97dd01d3cda0a7eb6eebc1d7f532b0efa7fb1e9da997fd0a89e387ff099f9dd6b708e2ccd693038ab4c7bd02f699c7b101ecd2de8b6bc8c2855a000501b80182a9b303000901b8018fd2b103000601b80190bd7290f92685d31f97af16e9e50e000701b801bad902000601b8019f1f8d220cd306001a01b801f501000601b801d529e909861eac98b0dbc9129ac1ea83df08a3a9c7bbf10688eba3abf502e18ded93fb01d3eedb8bfd6efd8586a332b8eb82ed1ea28d81db0a8baf80c909a0d8e2d108e3fe9795038af2f69b02f6d4dd8701ecf893dd6bd9c3935a000501b80187d9f503000901b80190ba8703000601b801a59b72a2ff268bd51f97af16edb30e000701b801bb9f02000601b801a91f8d220cd506001a01b801f101000604d701db29ef09861ebac8d1dfa712a391fdecb108a79fb999ff068bdba9f9bb02e2b59388d501d4d38bb8b36fb1cf91ad32d0de93c31eb0b8bef50a9092eaa709a58a879f08e892da9b038cae82b502f8869e8901ede8b4d36c8cc6bd5a000501bc0197ebbb03000901bc0192f18903000501bc0183e3b572d991269ddb1f97af16f89d0f000701bc01bcf102000601bc01c71f8d220cdb06001a01bc01e501000504d801d302000ce529f909861ed2c3de909912b1c29ef08f08ade3f6e1c10690c0dfd08502e4cbfcf5eb01d5fab1ad8d70899ff99332f8c8d9fd1ec8abcfcb0a988ec59909acb1c4a108ef8a9fa5038ee5ec8b02faae8ab701efa3c0ed5a000a01e301b2de8503000901e30196f7b703000501e30184cb8b73b3af26bbe51f97af178aa30f000701e301bfcf02000501e3013ff91f8d220ce507001a01e301d201020000100d01030316320a0e13051803130201100000000b0c0205360c11201c0d04090c26000a04b5010cf92a8d09861f82b9f6f1fd12cea2e0f7cb08baecf1f0c5069a8bcafd9902e8f9d0d09701d8c8fd96c171b8c1c8df33c89de6f11ef891f0f70aa885fafd09bb80bea508fcf9a9b90393d5bfb702fefde39301f299d9a157000a01b901e8c39903000901b9019f849303000601b9019ab774e7eb26f7f91f97af17aeaf0e000701b901ab9902000b01b901f901001a01b901ad01010000000cff2a9309861f90ea97f5db12d6f2f4e09d08bee2e3ced3069cfbd1cadf02eaa0f6c4f101d9adadc2f771ed8bd3e933e090f7c71f86bdae910aace9e4db09bfb1e2f309818decbf039590cbd10380afa49501f389fa975d000901bc0122f8d4df04000901bc01a1bb9503000501bc0186d8d1759dfd2789ff1f97af17b9990f000701bc01acdf02000a01bc010cff02001a01bc01a301010000119d02000d832a9709861f9ab583a2ef12dcd381fba908c1b1afb887069ef180d3e302eb90babdad01d9f0a38b9b729092b0c533f088adab1f908581cd0ab081d5ef09c2a7fba70983f0eec303968da98d0381a5cfc101f3d4e5bb0183b99bd93dabe2a12383b5e310ddb28908e1d79705a38ac102b1f4ef0187828d75c2892796831f97af17c0b50cd6f7069ea303ade301d9db728533eb1f8d220d830aaf09eb0983038101e701a5694d372321150f0b0705030113119c010201bf00310101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block60 (.nil))
      29 2423 0xbcf28e309861beb8da4b2eb10d9eeafb88d0bf785d8def707cbe0dbb0e305c8cfbabdaf02c3f5c990a101c2acf8d6c765e6e3e4992ea38ab9971be1ecd5c109a0cef1eb08bee1b183088789938f02eaa0bb8102d7d8b18501d9ad89e762e5f8e962000501e701f7a8a303000a01e701988502000501e701b88168e9ed22f8cf1f97af14fbc90e000701e70196cd02000601e7018b1f8d230bcf06001a01e701bf01010000360f2e052a061206150a0c020312000512010612010229061611140d190f09010e0f000a0997010bd128e509861beff2da89b510dcdeb685d30bf98ccb96a907cd8881a5bd05c9ca9281f102c4adab8cbf01c2ceb3bad965f8a792c72eab8694891be6d0bf9f09a29aeab508c09cbd9d0888bad49102eadee9df02d893c6db01d9d2bfb962f6f9f73dabe2a120fcfdfd69000901c001daffdb03000501c001ccdf68fbf322fed11f97af14ff970e000701c001979302000601c001951f8d230bd106001a01c001b90101000014ad02000bd528e909861bf9bdc5b6c910e2bec3a0df0bfd9ab0858d07cfd6cd8ef105cbbfc18af502c59cef84fb01c391a982fd669badefa32ebafdc9ed1bf09892db09a5b2dbc908c392d5d1088b9dd69502ebdbc79b02d989f28701da9daadd6398fc936a000501c00188a9b103000901c001dccf8702b1f4ef78f69b699fff238ad51f97af1586b316000701c001989f02000601c001a91f8d230bd506001a01c001ac01020000149b02000bdb28ef09861c87ede6baa710eb8ed789b10c83af87aba307d3ccbeecff05ceafc7d8bb02c6c494f9d501c3f5d9afb366cff7faad2ed2f0dac31bfec3cff509aa96c5a708c7c3fa9f088fb2999b02ed96d3b502dabbb38901db8dcbd363cbffbd6a000501c00199aabf03000901c001df868902b1f4ef79b4b569d691239cdb1f97af15919d16000701c00199f102000501c0013ac71f8d230bdb07001901c001149a020005038401f902000be728fb09861ca4cea8c1e310fcaefedad50c8fd8b5f7cf07dbb8a2a99b05d48fd4f3c702c992e0e38901c5beba889f67b98c90c12f82d6fbef1c9b9acaa909b3de98e308d0a6c3bb0897db9fa702f08cebe902dd9eb58d01dcee8dbf64b2869164000501c401bbacdb03000901c401e3f48d02b1f4ef7ab0e96ac2b523c0e71f97af15a6f116000701c4019d9502000601c401831f8d230be706001a01c401f80100080acd0113d702000bf3298709861cc1aeeac99f118dcfa6abf90c9c81e4c3fb07e3a485e5b705d9efe28ed302cbe1acccbd01c7879ae18b68a2a0a6d52fb2bd9d9b1cb7f1c4dd09bda5ec9f08d9898cd708a084a5b302f383849d02e081b79101dececfab65988ce565000501c001ddaef703000901c001e8e29102b1f4ef7bad9d6baed923e4f31f97af15bcc516000701c001a0b902000601c001bf1f8d230bf306001a01c001d60102000013c102000bfb298f09861cd4c4c1a3c711998fc0e2910ca49daea1c307e8c19db89f05dddac0a0db02cdc0b4bdb501c88d85f1d368e8ade08d2fd2ac88e31ccb80ebd509c3d5cec708def5bdbf08a5caa9bb02f4fcbf9502e1ee8de901dfe4a5f365dc919d3dabe2a121f485df72000901cd01ec80e903000501cd0180956bf6f123fcfb1f97af15cafd0e000701cd01a2d102000501cd013be71f8d230bfb07001a01cd01c001020000100e05170248160d0411040d0c12000a0ab2010c87299b09861cf1a583ab8311aaafe8b3b507f0ad80f4bb05e3bacdbbe702d08f80a6e901c9d5e6cabf69d1c1f6a1308292aa8f1ce7d7e68909cd9da28308e7d886db08adf3afc702f7f2d7c902e4d18fed01e1c4e7df66c297f15b000501ba019687fb03000901ba01f0eeed02b1f4ef7cfcc96ce39524a1871f97af15e0d116000701ba01a5f502000601ba01a31f8d220c8706001a01ba01a101010000139302000c8d29a109861cffd5a4aee111b2fffc9c8707f4a2f2d2c905e6aad489ad02d1b6a69bc301caba96f6f56a868c81ab309a85bae51cf683a3a309d2818be108ec89aba908b287f2cd02f9ade3e302e682d0ef01e2b588d566f59b9b64000501d001a7898903000901d001f3a5ef03000501d001bae36d99a724b38d1f97af15ebbb0e000701d001a7c702000601d001c11f8d220c8d06001a01d00192010200000817011c120101171b030f0101030e14000707a901138902000c9129a509861d89a08fdbf511b8e089b79307f6f1bebbfd05e8a08392b102d2a5ea93ff01cafd8cbf996aa992de8730a9fcf0c91cffcaf6df09d598fcf508eeffc3dd08b4eaf4d102faaac19f02e6f8fc9b01e2fff3f967979db75f000501b701b2b4bd03000901b701f4f59b02b1f4ef7de49f6dbdb324bf911f97af15f2d716000701b701a8d302000601b701d51f8d220c9106001901b701138801020000000c9729ab09861d97d0b0dfd311c1b09d9fe507fae7b09a8b05eb9089dff702d3cd9088d901cbe1bcebcf6adddce99130c1f0819f1d8df6b3f909d9fce6d308f3b0e8ab08b8ffb7d702fbe5cdb902e8aabd9d01e3f094ef67caa0e162000501bb01c3b5cb03000901bb01f7ac9d03000501bb01a2b96df3c524d1971f97af15fdc10e000701bb01aaa502000501bb013cf31f8d220c9707001a01bb01f90101000012e702000c9f29b309861daae687b9fb11ccf0b7d5fd088084c7ecf305eefae7f1ff02d5ac97f9d101cce7a7fc976ba3eaa2c930e1deece71da185daf109e0acc8fb08f99d999308bec5bbdf02fddf88b102ea9793f501e585ebb760000a01bc01da8cb303000901bc01facaf502b1f4ef7ef5b16ebbdd24e99f1f97af168bf916000701bc01acbd02000601bc019b1f8d220c9f06001a01bc01e6010203000801bc01a329b709861db4b0f2e78f11d2d0c4f1890882d393d6a705f0f096fb8302d69bdbf28d01cdaa9dc4bb6bc6f0ffa530f1d6a2cb1daacdaead09e3c4ba8f08fc93b1c708c1a8bde302fedbe5ed02eb8dbfa101e5d0d6db56000a01bc01e5b7e703000901bc01fc9aa103000501bc019eed6edfe924f5a31f97af1693950e000701bc01adc902000601bc01af1f8d220ca306001a01bc01dd0101000001070081000cab29bf09861dc7c6c9c1b711de90dfa7a10887f0aba98f05f4daf58d8b02d7fae3e38501ceb088d5836c8cfeb8dd3191c58e931dbddcd5a509e9f49cb70981ffe2af08c6eec1eb0380d5a0e502ecfa95f901e6e6ada30183b99bd93dabe2a122fc8ecf10ddb28908e1d79704ffb8f902b1f4ef7ff1e56fa881258dab1f97af16a1cd0cd6f7069ea303afe101d9db72853dd71f8d220cab0aaf09eb0983038101e701a5694d372321150f0b070503011312cb010101bf00370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block61 (.nil))
      23 2347 0x200d084f17011a1204010a0b000501010607c8018f28a309861ad1dfeee0ab0ffdecdc86cd0bb5a98af2b707a1f79e9aa305a9f9c9acef03e78dd8fbbd02b5fd8a88e102a4a1e8ca8b01b9fe9fd2870184ecbb968561b5f898d93dffb59bad2ca493dcd71ac8f29e8108edd0dfab088ffeaac307dad8f2cf079890c1ef02dad4e3c102c8f2fbc502b2daeba501cfffd5a701c5abb0c301b883a6e30194c8f3e5018cfab4f901910005029c015ec5d5a959d9c4cd53d2faad45aac78d41e3e5c13dabe2a131c2fbf72efe91d31fc1f1e312f4aad509b2e9f704c0a2c502c885cf73a0c16dacc521b88f1f97af148889430007028001858d020006028001cb1f8d340b8f06001a028001a101010000051503180b0308620e06042b040105080b011200000009120a130215181e140114050c00002a000c0587010b9328a709861adbaada8dbf1083cce9a1d90bb9b6efe19b07a4c5ea83d705abeef8b5f303e8bcfacb8902b6ecce819d02a58afce09f01bac1959aab01859ca1b7b161d8fef5b52cb48b92bb1ad2b9f1bd08f0e8d0bf0892f4c2f707ddbbf4d302dbd1c0fd02c9e9a6f101d0cac0cb6f000601d001c3c0991fcd9d9712fb91c109b69adb04c1f1f102c8fbd373c9fd6dd3f121c4931f97af148fa526000801d0019901000601d001df1f8d260b9306001a01d001910100060583019528a909861ae0908fe4891086bcefef9f0bbbbde298cd07a5ed8ff8b105ace9cffab503e994cbb2ef02b7a4affdbb02a5bfc6eba901bae2cffebd0185b494c88761eac2a3e32cbc86edad1ad79ddb9b08f2b4c9890894afcf9107deedb5d502dc8fefdb02caa4bcc701d0eff69d6e000601cd01cffcdf1fd2f2f112fec4f709b7f38d04c2d9c702c9b6d573dedb6de7c721ca951f97af1492f326000701cd0186df02000601cd01e91f8d260b9506001901cd01168902000506bb01fb02000b9928ad09861ae9dafb919d108c9cfd8aab0bbfcbc787b107a8bbdbe1e505aedeff83b903eac3ed82bb02b893f3f5f702a6a8db81bd01bba5c5c6e1628dc980bf2ccbfea3911ae0e5aed708f5ccba9d0897a5e7c507e1d0b7d902dd8ccd9702cb9ae7f301d1bae1c16c000501e60145e8f5eb1fde9ea51385abe309bba3f104c4a8f302caacd97488976e8ef321d6991f97af149a8f27000701e60187eb02000501e60137fd1f8d250b9907001a01e601fa01020000030435080e025f140131030c0a030e14000509010107008104000507ed010b9f28b309861af88b9c94fb1094ed90f2fd0bc5e09eadc707acb1cdbff305b1cf85d0ff03eccadfb9ed02b9bb99ead102a7c6b9a2db01bc89f5f39762c2938bc92ce3f1b3e71aef90ebf108fab0a3fb089bd78c9307e5e4fadf02dec7d9b102cccca8f501d2ab82b769000501c401468eabbd1fef9fb3138fc68509c0ad8704c6dff502cbdddf74c6b16ec9f521e89f1f97af14a4f927000701c40189bd02000601c4019b1f8d250b9f06001a01c401e301000601c401a728bb09861b8ba0f2efa310a0adaba9950bcdfbe88b8f07b1cee592db05b5b9e3e38703efa9a2d98502bb9aa1dbc901bd8fe183df6388a0c5812d83e09faf1b82a092e90980e086a308a1c3bcfb07ebaafee702e0c194a902ceb8ffcd01d3c0d8ff62000501c40142f1e6a92085f69b129f84d10c000501c401c9fecd03000501c40199a96680f52280a71f97af14b3b10e000701c4018bd502000601c401c31f8d240ba706001a01c401c501000509a1010bab28bf09861b94ebde9cb710a68db8c4a10bd289ccf9f307b49db0fc8f05b7af92ec8b03f0d8c4a8d102bc89e5d48501bdd2d6cc8363aba7a1dd2d93d7d5931b8be7e6a50983f7f7b708a4b9d5af07ee8e80eb02e1bdf1e502cfafaaf901d48bc4a363000601c70189bbe52091a1cf12a5beed0b000501c701cbcdf903000501c701c2e566a581228cab1f97af14bacd0e000701c7018ce102000601c701d71f8d240bab06001a01c701b70101000015b102000bad28c109861b99d193f38110a8fdbf91e70bd490bfb1a507b5c4d6f0e905b8a9eab0cd03f1b09590b702bcc1c7d0a301bdf491b09563bcead08b2d9bd3b0851b90cbd0830985c3f08108a5f4e1c907efbfc1ed02e1fca0c302cfeac0cf01d4b0f9f50183b99bd94395a6c32096f7a912a8dbfb7d000501c301ccb5cf02b1f4ef75d7c366b7872292ad1f97af14be9b16000701c3018da702000601c301e11f8d240bad06001a01c301b001000604d901b328c709861ba881b4f6df10b1cdd2fab90bdaa596d7bb07b9bac8cef705bb99f0fe9303f3b787c7e902bde8edc4fd01bed8c1dccb63f1b4db952db3c6c0db1b9ef78d9d098aa7d9df08aaa6869707f3d484f302e3b7acdd02d19c81d101d5a19aeb60f7e9a566000501d601a7f8b703000901d601ceecd102b1f4ef7695dd66ed9922a4b31f97af14c98516000701d6018ef902000501d60138ff1f8d240bb307001901d601159b01010000200216042c1b0116150513060c13000904c40114f302000bbf28d309861bc4e1f6fe9b10c2edfacbdd0be6cec5a3e707c1a6ac8b9305c0f9fe999f02c0b7b9aeb101c0a1a2b5b764dac8f1a92de3ace2871bbbce87d10993efad9b08b388cfb307fbfd8aff02e6adc59102d3ff83d501d781dcd761ddeff965000501c001c9fad303000901c001d3dad503000501c001929167d9bd22c8bf1f97af14ded90e000701c001929d02000601c001bb1f8d230bbf06001a01c001f20102000014d302000bc928dd09861bdcdd83af8d10d19e9bcfbb0bf0f181b8e107c7eae9d2d505c5dfb3efe902c2cea39bc701c1c8c8aa9165b299d98f2e8b97a8c11bd3c198a7099beb888d08bab08cb50882f4d08902e8e5aee702d6a6f08301d8bce8f162b2f5bf6a000501bd01e6a79503000901bd01d7e18302b1f4ef77f9e768b3db22e6c91f97af14f0df16000701bd0194fb02000601bd01ed1f8d230bc906001a01bd01d201020000000bcb28df09861be1c2b985d710d48ea29d810bf2f7f3f09307c9928fc7af05c6da8bb4ab02c3868597e501c1ea838ea365c3dd87bd2e939383b31bd8a58285099db780d708bbeb98cf0884a6918b02e9a3ddc502d6e285d901d8e29ec362c3f6cd3dabe2a120ebfcef10ddb28908e1d79704d8c8d902b1f4ef788ec568c5e122eccb1f97af14f4ad0cd6f7069ea30395c101d9db728539f71f8d230bcb0aaf09eb0983038101e701a5694d372321150f0b070503011314cb010101c0002b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,2,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0x10990215070103010201060a1c342c100108020101120502000010910212151d233d010605108f2700056901f70100051e01ef02041b0f060725071814040d03040102021200057b010feb0200050601e90100050601d90100050601cd0100050601bf0100050601b50100050601a301000506019301000521018d020517180111040219110601030e05020110050f8b020300000f891c0005060187010005060183020100000f81020100000ef50202042e050414112f070d0103060101011005022100430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block63 (.nil))
      35 241 0x128d0201000012850800051a01f90214120203111d0201320b0b010e00062601f50100050601e90100050601d50100051a01b1021a0310091d31181c08010a020c0502000011a515000506019f02010000119b0700053501f30201010b131914042d032a06010c0510f11200055d01ed021a0201040712022c0418300a030701041200062a01e90100050601d90100050601c70201000010c3021209052c1813030101170c0d0d020901100502000010b5022c011b0117010e07010101181a110501100510b33400051b01a902040c0503180c0c1e122b080509020204100510a70203000010a102011e00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block64 (.nil))
      37 310 0x14c30200052001bd021d01061809030b0118170115270101030404120502000014b102010000149f2100050601fb0100051d01db02151b12040229041b18080d040c0513d91200052101c50100052101a50224151a12070f0503191404020c080201100513a302030000139502010000138d021a0f340101020d020a1805140c0513893300052701fd0100050601eb0201000012e102011e1102051701110601260a0c040801100512df1c00051d01cf020903020101041416021854230110080c1d08120512cd1800051901c5020f041702042b01082818020708080e0512c31400054601a7021307181304011816012803060c0d0e0512a502131f121e1103010304100411070d060101041205040000129f022805020116022e0218150c0f18010e05129d02030000129102014900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1327,2,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block65 (.nil))
      35 281 0x18c5020207121c0204066a4e1501010c0518c10203000018a50201000018870201000017df0201090104190101842213130c0e04070e05173800053a01178b0274021a18181107290502020709020203100517891700051f01df0212040618060f1b11040316021502010208020904140516dd1a00051d01a5020e041e110617130103032303090102140201120516a302030000169502100203310618150b101105020c010b011005020000168f3600050601ff0100052101e7020501010f2116620c0903151b020c0407100515e50203000015cb1c00050601bb0100050601b502010000159f0700052201f7020303010101230186090c01021817011108100514f50203000014d70201000014cf02012500430101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1327,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0x10990217011a3b09080a0a1b06070701010e05020000109102120b031843052505041406010c05108f2900051701f902380d061c1602010e0a2309050c050ff71200056501f1020203010202020113050612175d150403120618090e0216050200000feb1f00050601e90100050601d90100050601cd0100050601bf0100050601b50100050601a30100050601930100051d018d020f0a1b11060f0802172e06160c050f8b020300000f89180005060187010005060183020100000f81020100000ef70246011917011712040318110208060209010201011405022500430101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1327,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block67 (.nil))
      35 280 0x128d0201000012850800052001f9020e0d22011815010101200f03070205070101121500052a01f50100050601e90100050601d50100053701b10214021704123007181802070903020101100502000011a702180705550205170112060d0407010e0511a502030000119f02010000119b3800053b01f302031d04140d0407290904090603010e0510f11400056301ed022408061701042502020101181b02050702030301141700052c01e90100050601d90100050601c70201000010c50202040501194102184c0114042c23020b0401120502000010b5021b1d0b0c011811060114170503090c01100510b33600051b01a902200413011e0d0511020201012e010b10100510a70203000010a102011e00430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1327,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block68 (.nil))
      37 304 0x14c30200051c01bd022f0118071108020d3102070c03010e0502000014b102010000149f1d00050601fd0100051d01db020f0218132d071923050107010c0513d91200052101c50100052101a502010615137f0c0c01180414020a040801100513a302030000139702010000138d020302015f552401341103090906010e0513893500052401fd0100050601eb0201000012e102018a2918251802020c020302020c0512df1900051b01cf02041b17190d0602031816021101020104100512cd1600051901c5021b0419142d0715030711031103020e0512c31400054701a70207040102280827211107110403010e0512a502018c04180b0b021503181503020701020903011205040000129f0203020105270302187725170b02010e05129d02030000129102014a00470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block69 (.nil))
      35 323 0x18c50201010117167b1602170b0b0607080403100518c10203000018a50201000018870201000017df021c291d02110506141a1303010c05173900053001178d0205060c025706010829030e0601020e0517891500051701e102034f040c01390a05040201010c0516dd1200051b01a70211011e3b06010614011a030602080304100516a3020300001697020a0b0311030418180f080f031f0a070502011205169502010203010102010101012f012c0201011a161c0a020402010160280206011e05040000168f5900050601ff0100053201e902220804022e13060b0422040c08010e0515e7020104010218152c12071c041006010e0515e50205000015cb2d00050601bd0100050601b502010000159f0700052101f70216032f01180a080302250c020e070101100514f50203000014d70201000014d102012400430101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block70 (.cons rankEight1155Head1259component_07Block66 (.cons rankEight1155Head1259component_07Block62 (.nil))))
      19 1794 0x52803263a120303021204010c0d000909f50118bf020004000602980119bd97eee4b50fa4db8fa2d30af5d3afbda906f9b586f8bd18000602800103d1f18fe9e306000601fa010297c3eff2d506000601f4017f87ca919b05000501ef013ba5d5e5f305001901ea010503be010a01e5010503be010601e001bcdeea9d04000703be018cabbb0186e8a7a708000501cc015ab6b2f755e5a4d353d2faad42a7f2933ef4f8df3dabe2a118003501b801320ad103001a03a501be010202033904070204080704040b090e054cb7c7ccad9f0ad127e50986058c9eafe0f102a8bcacfdbf01b1f181b1d95d96cffbc72aad98db8919b4dbd09f08bc9ec5b507e2d6b09d07afda939102cbc7badf02bac8dbdb01c6f7d6b95d000601ed01a7f2931e9290fd128af0cb08feb5e904a794db02b9e0916e9ddf65fca51ffdd11f97af13989708dcb9069ea302f4932f000601ed01951dc11f0ad106001a0398019f010400000006000601f20119cbc88fe8930fadaba38ba50afbe886e3bf06fdaaf8d6cb18000601da0103d3f882a19506000601d4010298e1ce93f306000601ce017fcfa3c39d05000501c9013bc790ca8505001901c401050ce2010a01bf01050ce2010601ba01bdc9aaeb0400060ce2018edcc2fd04003e01ab012c0ad703001a0380019f010c91024ce2d8afb8b90ad727eb0986058f8eb6aeb702a9e3d2f29901b2d5b1de8f5dcb9a86d12ac58bebdf19c3878db908c182af9307e787d4eb07b3eed69702cd82c6f902bbfa9cdd01c7e7f7af50000601d501cda7e51ea3928b12958aed0983beff04a9cbdd02bb91976edbf965fca5208fd71f97af13a38108e1af069ea302f5e52f000601d501b31dc11f0ad706001a0380018f0100050cfc010601da0119d9f8b0ebf10fb5fbb6f3f70b81fcde89d50781a0eab4d918000601c20103d5fef4d8c706000601bc010299ffacb59106000601b601018096fcf59f06000501b0013be8cbae9705006601ab012701001b01ab011881010c87024d8de992c3d30add27f109860591febcfbfd02ab8af8e6f301b3b9e28ac55dffe491db2adcfefcb519d1b2cad308c5e698f107ebb8f9b907b883999d02cebdd39302bdabdddf01c8d898a551000501f10142f2ddb71eb49399129fa58f0988c89504ac82df02bcc29d6f9a9365fca520a1dd1f97af13adeb08e6a5069ea302f7b701d9db6c9935d11dc11f0add3c001901f1010c80010300003e08021305111f13020317011813020201011219000a06ad010601da0119ed8e87c6990fc1bbd1aa8f0b8a98a7e79d0786be8287c118000601c20103d8ddb7f7df06000601bc01029bd1d4e1b906000601b6010180f6c9b7f706000501b0013c9599deaf05006601ab01270ae503001a039b01d9010bf3024dc7aa96d2cb0ae527f909860595e99b8e8502acea80d7eb01b4bfcd9b8d5ec5f1cb932afcede7fd19e4c1f1cb08cc95fb9907f1a5aaa107bdc99da502d0b78e8b02bf98b4b701c9edeeed50000501f00143a4cfcf1ecaea8112acf2e7098fa9dd04afa1b702beaea56fed8b6a8fb720b9e51f97af13bca30cd6f706bee102f9cf01e2c9728535f91dc11f0ae53c001a039501ec01030000010418090c0d0e15011a17010e0b13000a0395011787020004000601da011a989eead1b30fdbac8ce4850b9cd6add9df07929fd7a1eb059eb9aef6d703def28f9df524000601b601029faaefc59306000601b0010182cdd5cdfd06000501aa013cf9ca8ae505006601a5012701001b01a5011786010bc9024ec8dcbff4990af7288b098602b0dff2b5f901b6ecdea0af5fe3cfecb12bc4c799ff1a8fc4a99908dac1b8b307feb9988b07ca86e6b702d4e8b2d902c3acf7bd01ccbed1cf4b000603cb0194f0c51efdedab12cbc1cd099ec59f04b6c6bd02c2c1b771a7d96bc0bd20eff71f97af13dce10cd6f7069ea302fec501d9db728536d31dc11e0af73b001a03cb01c30104000022012707330e0a1503020a0308020e14000a03ba01060299011ab099f782a50fe9dcade7e30ba6f8e9eed90798e494e9ad05a39ee4cda103e2a8a3a4f302b2f6dca38f02a1b1e1fcc530000601e9010183c595a1ab06000501e3013db1ac878305001901de01079890c1ef05000a01d90102b2daeba505000601d401c3b2ef8d01b883a6e301938de7cb018bc8f3f713000501c0015dcecdc758e8c9e353d2faad44d39fa34190faaf3dabe2a118003501ac013201001b01ac0116db010406042907020404101101010d040e054f90cde586ef0b812895098601b89484958960bba0d4972becb1e0b91aa7b7b9ef08e2bd93a50885e0d58d07d0feabc102d7a09caf02c5d4e3eb01cdf9dde90183b99bd944d39fa31f9a99ed12dcc2db09a6ff9904bacceb02c4e8c1728faf6ca2eb218e811f97af13eee70cd6f706cfcd0381a301e795728537851f8d1d0b810aaf09eb0983038101e701a5694d372321150f0b07050301130bad010301b0001d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2173 0xdf72b85098613f7eab78ec30987f69986cd06d2ce92afc10382d288acef01e7fe8581a979c282cff7379e8198d9219280dbcf0b86809ec50a9199aaad09d4a8a9b703b0b38e8f039c8db8bd01b9a898ab75f6d5a73de2ddb95a000501b901ecb0e103000d01b9018fe18f65c1a329f2f709000701b901b6cf02001101b901f701001a01b901fb01000909f801f702000dfb2b89098613fdc79aa797098ac3a39db906d4c2b3b7dd0383c18bdf9301e8c0d3eca579e4f587fb37adefb295219bc2eaf30b8996a3d10a948dea9909d78babbb03b1afa3b3039d83e3e901b9ddb3df7698c3eb3df4bbf55c000501b201f19bfd03000e01b2018ab365c1a329fefb08000701b201b9f302001101b201fb01001a01b201f60100050799010dfd2b8b09861480b5cbf3c1098be9e8a8ef06d5bcc3fbeb0383f8cdb8a501e8e1fba1e379f6aea3fd37b5e6bef321a0a3f2c50b8ae1a6970a95c88a8f09d8bcecbd03b1edae85039dbef9bf01b9f881b976a9bb8d3dfdab5800050b800110f3d1cb04000d01af01909f8565c1a32a84fd09000701af01bbc502000f01af01210dfd03001a01af01f301000504b801e502000e892b9709860993d186edb306db99a794bf0386c5d7cf9101eaa9e7e2d77adf85cc8937e5b18ba721bceaa0b10b94a3b5bb0a9ea5c9d309e0e5f2c903b4e1edf103a0a1fbc301bb97d3d5778f86d93eb2c6c756000501af0182939f03000d01af01919af165c1a32aa98909000701af01c5b102001101af018901001a01af01e40100050dce01d902000e932ba10986099a91e0a6c106dffbf9e9850388dba08ceb01ebd0acee8d7bb6a3d893388d84cafd21d4cfc6cb0b9c9ac2990aa5c8e9a109e7ddb7d303b798a38b03a2c9e7f101bc9cd89777e3db833edef25500060dbd018e9fa503000e01da01828b65c1a32ac79308000701da01cdcb02001101da019301001a01da01d801020000170b0814210117191802030e04020e000000280101010505131602100818120616021801122a000a0dac010e9f2bad098609a1f8feeb8506e5d8dd81d9038ba8aaa3d701ed9899af817c9efb809f38bccf97b121f195f4b70ba5dcd1bd0aaea6a8e509f086bddf03ba8ce2f703a5ace9f501bdbcaab378c9a6cf4f000901af019ce0f903000d01af0192fdf765c1a32aeb9f09000701af01d7b702001101af019f01001a01af01c9010100000fc102000ea72bb5098609a7939398dd06e9c19f9291038d86b1889f01ee9db784f97ce4dff0a738dcabcaa922849a92ff0bac88dbd50ab48fa8bd09f5ccc1e703bc858dbf03a799c0cd01bea6e19b798d83d758000901a601a6b7b103000d01a60193d0bf65c1a32b83a709000701a601ddff02000f01a601200ea703001a01a601c001000602d301b72bc5098606f192a3b3810390c2bed1af01f0a7f2b0e97df0a9d0b7399be4b09922aaa2d08f0bb8e0f0850abfe1a7ed0a80d8c9f703bff5e2cf03aaf2edfd01bffbceeb7a94bde73d88a2874c000501ad01b9e4a103000d01ad0194f5cf65c1a32bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b000801ad01b701001a01ad01ad010103000706c8019f02000ec52bd3098606f7e9978fe30393c78ac1ad01f29186a79b7eeaba94c539d3a689ab22cbca85cd0bc3ee81ef0ac9f987a70a8ab3918503c3a8ad8d03ae9185d701c1b5eee17b8b80d53db9a5b150000501a601cadbc303000e01a601868d65c1a32bddc51f85a912def90bf6cd069fd314000501a6018b01000801a601c501001a01a6019e01020000000ecb2bd9098606fad7c8dc8d0394edcfcce301f2f4fcc7d57f9ee5e8cb39eb8bafc522d9ed9cc30bc8cf89c10acea7e7890a8ec7d48b03c4e2cd8303afc2c6d901c285d7ef7bbde6bb3dd2d39f53000501a001d1fcad03000e01a001c48365c1a32befcb1f85a912e6d70bfbc306a29d02e99b01dae51a000601a0011f0ecb03001a01a0019701000601a001cf2bdd09860395dcd2ff8701f3b7cbb2d17fc1d8a0cf39faf9c98122e3afabe70bcbe58ecd0ad19ca6f50a91aad68f03c5dee2a703b0b8f28501c2baf3a37bdfd4ff3de3c79346000501a001d6e7c903000d01a00196eda765c1a32bfbcf1f85a912ebeb0bfee706a3f915000501a001a101000801a001cf01001a01a0019301010000000ed12bdf098603969494d89901f3d8f2e88f7fd391bcd13a82f0d5df22e890b3b90bcdb091930ad2d6c6eb0a92dc979103c69cecf903b0f487db01c2d5c0fd7bf0cca13dec818d4d000501b501d99d9703000e01b50181f965c1a32c81d11f85a912eeb50c80b906a4e714000501b501bf01000801b501d101001a01b5019101010000362c1f2c02050a020b020a1000070484010f8d02000ed52be30986039783988abd01f49bc1d38b7ff683f4d53a92deef9b22f1d2c2dd0bd0c6969f0ad5cb86d70a95bf999503c799829d03b1eab38701c38adcb17c92bae53dfcf5814b000501a801de88b303000e01a801ab9d65c1a32c8dd51f85a912f3c90c83dd06a6c302e99b01dbfb1a000801a801d501001a01a8018c01020000010700810f8b02000ed72be509860397bad9e3cf01f4bce988c9018087bd90d73a9ad5fbf922f6b3caaf0bd29198e50ad785a6cd0a96f0da9703c7d78cef03b2a5c8dd01c3a5aa8b7ca3b2873e85aefb550005019e01e0be8103000d019e0197bfef65c1a32c93d71f85a912f6930c85af06a7b102e99b01dc991b0006019b011e0ed703001a019b018a010200000f8102000ee12bef098601f5e3ae93ff0180dedb9ce13ac2a9bbcf238e98f0c90bda88a5c30adea8c69b0a9de89fa103ca8dc28903b4cdb58b01c4aaaecd7789bd833eafd0dd1be0ecc91181ada508dcce8103fbc6af02b0c3e90198a78958e0c12cb1e11383850cd6f706abd702e99b01ddaf71c333cd1efb1c0ee10aa909eb0983038101e701a5694d372321150f0b07050301130f80010200000ef5020b11100b05101c030108030401010e050ef3020301b7003b0101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block72 (.nil))
      26 2168 0x130202062a0116021501010729010f040511000908fe0111ad02000d832a9109861f88ada1c5e912d1e7fac3bf08bcbaf1f091069ba2d3c19502e9bea5fadb01d8f296e39d71ce8bf78333d285b68d1efe83a0bb0aaa818ae909bce6eef10983f0eec30394a2a4fb0381a5cfc101f2c7e2fd5b000a01b90183b5e303000a01b90183e702000601b901b3fb75c2892796831f85a917c0b50e000701b901ade302000b01b9018301001a01b901ac01000602f101852a9309861f8d8ff49aaf12d4d6ac8fe908bde1b6fbc7069c9ce485a302e9f5e7d3ed01d993be98db71dfc5938533d9fcc2eb1f82e4a88d0aabcc8daf09bea18ee70985a2afc50394e0afcd0381e0e59701f2ed82fb0182ed925a000510b0012388e6a504000801bb0105a0eb8104000501bb0186c8cd75d48f279c851f85a917c4830f000701b801aea502000901b801220d8503001a01b801a901010000118102000d9d2aab09861fc6afd490f712f782ffa3e108cdaff484cf06a7d6aab6cb02ef8ffc81c501dca3979ac373b0f3e39d34b991dbd31fbbf183e50abed0abf709cfdc8def0995f4bbdd039ac9afa50387a6e99f01eae48bf96ffcdead64000501b501c593ff03001201b501c0a558e0c127e49d17efab0b000701b501b4bd02000b01b5019d01001901b501118001020000000da12aaf09861fcff4f9ba8312fcdfe2bcb508cffcfe9bbb06a9cacbbee702effeffb3e901dce5e685bf73d3e69ba134c8fff58f1fc5b393890ac1e6b18309d2d0cddb0998d7bde1039bc5c4c903889d94cb01ebab8cad709eccf162000501b801cfa6ab03001201b801e9c958e0c127f0a117f6c70b000701b801b5c102000b01b801a101001a01b801f90100050ad901f702000da32ab109861fd4d7cc8ec912ffce9488df08d1a3c3a6f106aac4dc82f502f0b6c18cfb01dd878dbafd73e59fb7a334d0f781ed1fca949adb0ac3b1b3c909d48aedd1099a88fee3039c83cf9b0388d8aaa101ebceccc770afc4935e000501b201d4afc103001101b20188fe9b58e0c127f6a317fa950c000701b201b68302000b06bd01a301001a01b201f60100050ad601e702000dad2abb0986138df68c86b108d7e49cdfff06afa7aed7bb02f2cc89cad501deadd2c6b374bcbdc3ad34f8cac1c31fe1f9c0f50acba8c0a709dbae8d9f09a180c3ed039eba84b5038b8096cf01ed808dc9718498bd3d88a28721edddaf60001101e30189e5b558e0c12894ad188c9b0c000701e301b8cd02000b01e301ad01001a01e301e6010200001803030f05041806120c07010103041418031501140000000a010301011206180315111b04100817012e000d03a501b92ac70986139f8cb5d0ad08dfcbbba4c306b58491f08f02f59993e1c101dff5bf87a775a594ebb935a8958df71ffebfeee10ad4eacfcb09e48bcce309a9a9c9f903a1aec4a1038de398d301eed58ee571e9e48954000501cc018c94b303001201cc01e1a158e0c128b8b918a1ef0b000701cc01bbd902000b01cc01b901001a01cc01d301010000010511060104140f04020101191c020f0316000901da0110d102000dbb2ac9098613a1fae79cd708e0f280aff906b5fea2b49d02f5d0d5bad301e096e6bce575b6ce87bb35b08c9ad52083a0f6b30ad6b5d29109e5c5ecd909aadb8afb03a1eccef3038e9eaea901eef8ceff71fadbab59000501d901919d02001204bd018af5f358e0c128bebb18a5bd0cd6f7069ad503bc14000a01dc01200dbb03001a01dc01d001020000191404400415220a0b020a00000009030c010302140319050d1e090f10140c011226000a08bd010dc52ad3098613b0a2df9aa908e7b2d9e98706bae0f588e302f7e69df8ad01e1bdabc89b768dec93c535d7dfdaab209b869ccd0adeacdeef09ece98ca709b1d2d08503a4a3848d0390c69ad701f0aa908172cfafd555000501b201aacbb703001101b2018bdd8d65c1a328dcc509000701b2018dcd02001101b201c501001a01b201c101000601b201cd2adb098613bbdca5cbd108ecccee96df06bec9b7999b02f9c4a4dcf501e2c2c99e9376d3d183cd35f7bc8da320ae8abb950ae4d8e98709f2d28bff09b798d48d03a69baed50392b2f1af01f1b890e973938cdd3d88a28722bef08f5c001201b201afd565c1a328f4cd08000701b201949502001101b201cd01001a01b201b501000505d2010dd32ae1098613c4a7bab0cf08f0c0bdb98106c1b7e8e5c502faeae9e8ab01e3a6bfbecd7787fcd7d3368fa1b3bd20bcadd28b0ae9b9f0d909f780ebe109bbad979303a7d5cecb0393e4b2b14c000601b501c5f2c303001901b5018cedcb65c1a32986d309000701b501998b02001101b501d301001a01b501ad0101000010a502000dd92ae7098613ccf2cf95cd08f4b48cdba306c4a69ab1ef02fc91aef3e101e48ab5df8777bca8abd936a786d9d720cad0e9810aee9af8ab09fbafcbc309bfc1da9903a98feec1039595f3b355000501b50173f8d8a904001a01b501abc165c1a32998d908000701b5019e8102001101b501d901001a01b501a401020000109d02000ddf2aed098613d5bde3facb08f8a7dbfdc506c794cbfe9902fdb7f3ff9701e4eeabffc177f0d3ffdf36beebfff120d8f3fff70af2fbfffd09ffdeaba509c3d69d9f03aaca8eb70396c7b4b501b798e69574abbe8f3d88a28762000501b601d3dadf03000d01b6018de9b765c1a329aadf09000701b601a2f702001101b601df01001a01b6019c0102000001070081000df12aff098613ef9fa2a9c5098482c9e4ab06cfdfe0e3970381abc3a1b901e79a8ee0ef798dd6fbf137869bf2bf2183ddc4d90b819f96f30a8ceacacb09d093e6b103aef8ee99039adbf7bb01b8d8af9d75c3efc13dc88fdf1be0ecc910e58ff708dcce8103fbc6af02b0c3e9018fa39965c1a329e0f11f85a912cfff0bb1d9069ad502e99b01d8dd71c333cd1efb210df10aa909eb0983038101e701a5694d372321150f0b07050301131083010101b900310101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block73 (.nil))
      24 2072 0x17030612120104010f1c02020133090903011200000070012e092a0501180e0703030c070125000d09a701af29bd09861dbffe91e6ed11d9cbd7bddb0885e89c90b505f3999d94c902d7a2dedae701cdfb9f9cf16bf1a8deaf3184fb9fa11db696dfc709e7b29fed08ffd8b29508c9d1c3ef02fff2e68702edf0c1a501e6aba3d156000a0c9f01f3940200090ae20104fe95a302b0c3e97fd1876fcc8d2599af1f85a916a8e917000701bc01b0ed02000501bc013deb1efb220caf07001a01bc01d501000502f901b702000cbd29cb09861de1b0d4b6d711edd0b2d481088ef5ffe0af05f9f090f1ab02daa7aacae501cfe4b393a36cebb9a2bd31bcbcf8b31dd7be958509f2bfb1d70989f091cf08d3ac8afd0383a5b0c502f18ed8ff01e8b083c35a000a01bd019ad5ef03000901bd0183e7d903000501bd0180e1c570cab725c3bd1f85a916c28b0f000701bd01b4d702000601bd01b11efb220cbd06001a01bd01b6010203000807eb01c129cf09861deaf5f9dfe311f3ad95ecd50891c389f79b05fbe4b1f9c702db96adfd8901d0a781fe9f6d8eabdac131ccab91ef1de180a4a909f5d5b6e3098ce4d1bb08d68f8d810384a1c5e902f28584ab01e8fac3bf56000a01bc01a5fadb03000901bc0185b68d03000601bc018ae970eec325cfc11f85a916c9a70e000701bc01b5e302000601bc01c51efb220cc106001a01bc01ad0101000012a102000cc729d509861df99df1ddb511fbf8aad1d30895b6d999bd05fed2e3c5f102dcbcf388bf01d18af89ed96dc2d7aec731e490b8891defa3bb9f09fab6beb5099193b19d08daa3d0870385dbe5df02f3b6c5ad01e9eaa3b960000a01d201b6f1fd03000901d20187ebdb03000601d201c8df71a4d525e1c71f85a916d4910e000801d201b501000601d201e31efb220cc706001a01d201a0010200000b0805183f0301040105132d010313000809a801129d02000cc929d709861dfe80c4b1fb11fee6dc9dfd0896dd9ea4f305ffccf489ff02dcf4b4e1d101d1ac9fd4976dd490cac931ec87c4e71df484c2f109fc81c0fb0992cdd19308dbd59189038699f0b102f3f1db8301ea8fc3b75b000a01bc01bcc402000a03a00188d2f503000501bc0181ddb171b6db25e7c91f85a916d7df0f000701bc01b7fb02000501bc013eed1efb220cc907001a01bc019c01020000129502000ccd29db09861e87c5e9db871284c3bfb6d10899aaa8bbdf0681c195929b02dde3b893f501d1eeeebf936df78382cd31fbf5dea31dfdc6d29509ff97c6870995c290ff08deb8938d03879685d502f4e886af01eada83b360000904dd0123c7e99f04000901e4018aa1a903000601e40186d571dae725f3cd1f85a916defb0e000701e401b98702000601e401811efb220ccd06001a01e40194010200001a010624060e0302020219250b010e00000016090104480c080319130513010102021028000a0980010cd329e109861e95ede1d8d9128d8ed49bcf089d9df7de810684afc6dec502df89fd9fab01d2d2e4dfcd6eabaed6d33293db84bd1e8be9e98b0a83f8cdd90999f0f0e108e2ccd6930388d0a5cb02f699c7b101ebc9e3ad6b8aa1c35b000501bc0182a9b303000901bc018cd6f703000601bc01c4cb7290f92685d31f85a916e9e50e000701bc01bad902000601bc019f1efb220cd306001a01bc018701000a01bc01d529e309861e9ad0b4ad9f128ffd85e7f9089ec4bce9b70685a9d7a2d302dfc1bef8bd01d2f48c958b6ebce7f2d5329bd2919b1e90caf0dd0a85c3d09f099bab90d708e3fe979503898eb09d02f6d4dd8701ebef83ab6b9b98e55a000501bd0187d9f503000901bd018dbe9103000501bd0182d99d72a2ff268bd51f85a916edb30f000701bd01bb9f02000601bd01a91efb220cd506001901bd0112830101000001070081000cdb29e909861ea8f8acaaf11298c89accf708a2b88c8bd906889888eefd02e0e88483f301d3d882b5c56ef193c6db32b3b7b7b51e9eee87d30a8aa4d7f1099fd9f0b908e892da9b038ac8d09302f8869e8901ecdee3a562000a01bc0197ebbb03000901bc018ff3df03000601bc01979372d991269ddb1f85a916f89d0e000701bc01bcf102000501bc013fc71efb220cdb07001a01bc01f70101000011e502000ce529f309861ec0e5c9d1cf12a6f092cac908a8f8e5c4e7068cfadbc3c302e2fdccc1cd01d4fec7c0fb6fc8b1d2e532db8af78b1eb6d3aded0a929be4cf09a6fd908708ef8a9fa5038cff85ad02faae8ab701ee99839b60000a01d301b2de8503000901d30193f7e103000501d30183fead73b3af26bbe51f85a9178aa30f000701d301a68502000b01d301e501001a01d301e4010200000101020201061410060192240c10090e15000702fa0111bf02000cf92a8709861ef0c0849f8b12c3c082c5ed08b5fa98b7830696c080eccf02e7a8ddbd8101d7cbd1d7e770f6edeaf933aab1f6b71ee69dfaa10aa289fe8b09b5c3cfa308fcf9a9b90391ebefe102fefde39301f18dc3875b000a01b901e8c39903000901b9019bffe503000501b90185cce174e7eb26f7f91f85a917aeaf0f000701b901ab9902000b01b901f901001a01b901be01020000000cff2a8d09861efee7fc9cdd12cc8b97aaeb08b9ede7d9a50699aeb2b8f902e8cfa2c8b701d8afc7f8a171ab99beff33c2979cd11ef4c191970aa6eb85dd09b9f2af8509818decbf0393a68fd70380afa49501f1fda3810182ed928f3d88a28722f8d4df10d3dadf08dcce81059eb5b302b0c3e901868ad7759dfd2789ff1f85a917b9990cd6f7069ad503acdf01d8dd71c333cd1efb220cff0aa909eb0983038101e701a5694d372321150f0b070503011311b3010101bc002f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block74 (.nil))
      29 2275 0x14d102000bd128df09861bdfe1e4e19310d387bcbaa50bf297cfe0bf07c8d4ecf7cb05c6ad9493b702c2f1cefd9901c1dde2cb8f65bda7b9d12e909dc8df1bd6c4f8b9099ceca89308bba6d5eb0888bad49102e98cf1f902d893c6db01d8d4c4af62bdd9a165000501c001e9f38b03000901c001d8a2dd03000501c00186f968fbf322fed11f85a914ff970e000701c001979302000601c001951efb230bd106001a01c001d001000501c001c502000bd528e309861be9a78a8a9f10d8e49fd2f90bf6a384a8fb07cba1f78eb705c8a1b59bd302c3e0d2afbd01c2a0b1b68b65e099f1d52ea08be29b1be08787dd09a082ad9f08be9b95d7088b9dd69502ea89879d02d989f28701d99f84ab62dfc7e53d88a28720f597f76c000901c001d9f19103000501c001b09d699fff238ad51f85a91586b30e000701c001989f02000601c001a91efb230bd506001a01c001c401000501c001b302000bdb28e909861bf7cf8287f110e1afb4b7f70bfcb49395d507cf95c6b0d905cb8fe6e7fd02c58797baf301c384a7d6c56694c5c5db2eb7f188b51beeaa9ed309a4e3b4f108c2c9f5b9088fb2999b02ebc3a79302dabbb38901da8ee4a56392adcb64000501c001868f9903000901c001dca6df02b0c3e978ee9369d691239cdb1f85a915919d16000701c00199f102000501c0013ac71efb230bdb07001a01c001b201020000148f02000be728f509861c949ef2839510f2c5de81f30c88d6b0ef8907d6fce4f59d05d0ecca80d102c7d4a1d1df01c4cc9497b966fd9cede72ee7bbd4e91c8af0ccbf09aea5c49508cba7b4fd0897db9fa702eeb7e6ff02dd9eb58d01dbeea49963f7f9976a000501c401a7fddd03000901c401e191fb02b0c3e979e9ff6ac2b523c0e71f85a915a6f116000701c4019d9502000601c401831efb230be706001901c401148e02000901c401ed02000bf3298109861cb0eee1feb91183dc87cbef0c94f8cec8bd07dee483b9e105d6c9ad99a502caa1abe8cb01c69480d8ad67e5f495f32f9786a19d1ca7b6faab09b7e7d3b908d484f4c108a084a5b302f1aca6eb02e081b79101ddcde48d64ddc4e364000501c401c9eca103000901c401e5fd9702b0c3e97ae5eb6baed923e4f31f85a915bcc516000701c401a0b902000601c401bf1efb230bf306001a01c401ec01000802fe0113d702000bfb298909861cc3f9acd0d1118f95cdfd970c9d8fb7d9b507e3fe97e7b905dab1efa9dd02cbffb2cd9301c7999eaea568abd985fb2fb6e2d4951cbabb98f309be93ddd108d9edf49908a5caa9bb02f3a4d1b302e1ee8de901dee2e48565a1a1eb3d88a28721e0b5f96d000901ba01e999ff02b0c3e97bb8b36bf6f123fcfb1f85a915cafd16000701ba01a2d102000501ba013be71efb230bfb07001a01ba01d60102000013b702000c87299509861ce0c99ccbf511a0abf7c79307ebe5b6abfd05e08ed2c2b102ceccbce3ff01c8e18aef996994b0ae872fe6ada0c91cd781c6df09c7d5ecf508e2cbb3dd08adf3afc702f699919f02e4d18fed01e0c2a3f96686edb764000501bb0182a4bd03000901bb01ee859b03000501bb01b49f6ce39524a1871f85a915e0d10e000701bb01a5f502000601bb01a31efb220c8706001a01bb01b60102000001070081000c8d299b09861ceef194c9c711a8f78cac9107efd985ce9f05e2fd848edb02cff381efb501c9c5818fd369c8dc828d2ffe92c6e31ce5a4ddd509ccb6f4c708e6fa93bf08b287f2cd02f7d3b19502e682d0ef01e1b283f366b9d39d65000501b701939bdf03000901b701f0bae902b0c3e97cf2956d99a724b38d1f85a915ebbb16000701b701a7c702000601b701c11efb220c8d06001a01b701a701010000000c91299f09861cf8b6b9f2d311aed3efc4e507f2a68fe58b05e4f1a596f702d0e285a1d901ca87cffacf69ebceba91308e80e09f1ceee6ecf909cfccf9d308e9eed3ab08b4eaf4d102f8cfc6b902e6f8fc9b01e1fcc3ef66dbc1e161000501d2019ec0cb03000901d201f2899d03000501d2019bb96dbdb324bf911f85a915f2d70e000701d201a8d302000601d201d51efb220c9106001a01d2019d0101000002011a2f011101010419090b040c0c011016000703a101138f02000c9729a509861d86deb1f0a511b79f84a9e307f699df87ad05e7dfd6e3a102d288caad8f01caebc69b896a9ffa8e9730a5e686b91cfd8a83ef09d4ae81a508ee9db38d08b8ffb7d702fa89e6af02e8aabd9d01e2eca3e9678ea7c75f000501bb01afb7ed03000901bb01f4beeb02b0c3e97dd9af6df3c524d1971f85a915fdc116000701bb01aaa502000501bb013cf31efb220c9707001901bb01138e0102000012fb02000c9f29ad09861d99e8fcc2bd11c2d8cadb8b07fbb3f3b58505ebc898f3d902d3e6d191d701cbf0e3f1816ae5defe9f30c5c2b9b11d908ea2b709dada8bbd08f486b2e508bec5bbdf02fc8290f702ea9793f501e481a3e161000a01e601c681c503000901e601f7dbd303000501e601abf76ebbdd24e99f1f85a9168bf90e000701e601acbd02000601e6019b1efb220c9f06001a01e601fa01020000172e040118100503121e031005010e0000000801190611011817190e0901120325000501d4010a0394010ca329b109861da3aea1ebc911c8b5adf3df07fe80fdcbf105edbcb9fbf502d4d5d4c3fb01ccb3b2dbfd6b88d1b6a330d5b0d2ed1d99d0b1db09ddf090c908f6faf2d108c1a8bde302fcfea69b02eb8dbfa101e4cbe3dd57000a01d501d1a6b103000901d501f9aa8702b0c3e97ed59b6edfe924f5a31f85a916939516000701d501adc902000601d501af1efb220ca306001a01d501f1010100000504012f2103070501300c050202010101011218000701c00112df02000cab29b909861db6b8ecbde111d3eef4a58708839b91f9c905f1a4fc8cad02d6b3dba8c301cdb8d0b1f56bceb6a6ab30f58d85e51dacd4d0a309e49c9ae108fce3f2a908c6eec1eb02fef6d0e302ecfa95f901e5e0e3d50182ed928f3d88a28722e7f08910d3dadf08dcce8104fcc6ef02b0c3e97fa7e36fa881258dab1f85a916a1cd0cd6f7069ad503afe101d8dd71c33dd71efb220cab0aa909eb0983038101e701a5694d372321150f0b070503011312de010201b900330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block75 (.nil))
      24 2170 0x50fae010b9528a309861ad0d2b4f8df0ffd97ecc8b90bb4ecbba1bb07a1d0d4a0f705a9dda4989303e6f9beb5e902b5f09c8afd02a495d8d3bf01b9f6c486cb0184e6f9e09161b1f2f1953dfcec82992ca2a8cadb1ac7e5939d08eda1dbdf088fd3989707deedb5d502dac6b2dd02caa4bcc701cff784eb74000601f801a7d6f91fc0cab712f3c6a109b7f38d04c08ad102c9b6d5739bdd6de7c721ca951f85a91492f326000701f80186df02000601f801e91efb270b9506001a01f801a50100050beb01090c0d0511022d110802180d0c0d00050f980106123613200e09100501040c0c000b0a80019928a709861ada97daa1eb1082f4cfe18d0bb8f7efe9f707a49ddeb7e305abd1c5a0af03e8a7facdfd02b6df9fbda102a4feaffbcb01bab992f1c7018596c4acc561d4e5a9992cb296e4971ad1a7a2c108f0b7e0eb0892c7d88307e1d0b7d902dbc2c88102cb9ae7f301d0c1c4e76e000601cd01c0c1cd1fcbefa312faa99509bba3f104c1d98502caacd973c5816e8ef321d6991f85a9149a8f26000701cd0187eb02000501cd0137fd1efb260b9907001901cd01169502000504e201ff02000b9f28ad09861ae8bfd29fbd108bbfe4c68b0bbf88fed6d107a891adda8505aebff6ecd903eaadd4f29b02b885e4c8d702a69bb2f7dd01bb9d899281628990fd9f2cc9fc8ab11adfcab9b708f598e8bd0896f6b7e507e5e4fadf02dcfce7f702cccca8f501d1b1a4e10182ed928f45e5e1cb1fdce6c51384bdc309c0ad8704c48ed302cbdddf7482f76ec9f521e89f1f85a914a4f90198000701cc0189bd02000601cc019b1efb250b9f06001a01cc01fe0102000015e102000ba728b509861afbca9cf1d51096f9aaf7b30bc79fe7e7c907adabc287dd05b2a8b8fd9103ed8acda2c302b9e3ebad9f02a7ece1c7f501bca2a6e7f962cef5eda72ce9d8bda91af2ced7ff08fbc4f2d5089cdfb7bd07ebaafee702def592bf02ceb8ffcd01d2c6a4d95fda90d776000501c901f3b09d03000901c901c7abbb03000501c901d5bf6680f52280a71f85a914b3b10e000701c9018bd502000601c901c31efb250ba706001a01c901e001020000000bab28b909861b858fc29ae1109cd68e90870bcbab9cb08507aff8cc9ec905b49cda85ad03eeb989bad702bad2eedfc302a8d5b8f08101bce4f5d2f562f1e8a5ab2cf9c6d6e51afc90e7a308fedaf7e1089fd3f7a907ee8e80eb02dff1a7e302cfafaaf901d390e4d55ffbff9b3d88a2871ffed5897b000901c601c8f9ef02b0c3e974fee366a581228cab1f85a914bacd16000701c6018ce102000601c601d71efb250bab06001a01c601d10101000015cb02000bad28bb09861b89f294efa7109fc4bfdcb10bcdb0f6d4a307b19f91a9ff05b596eac9bb03ef90a7c6e102bb8ab0b8d501bd869d88b36383a1c1ad2d81bde3c31b80f1eef50980a5faa708a18e979f07efbfc1ed02e0afb2b502cfeac0cf01d3b684d3608cf6bd70000501dc0184a7bf03000901dc01c9e18903000501dc0193b566b7872292ad1f85a914be9b0e000701dc018da702000601dc01e11efb240bad06001a01dc01ca01000501dc011b0106121701161108040c03070d0008078a0115b502000bb328c109861b989a8cecf910a88fd4c1af0bd3c285c0fd07b592e0cca105b8859c95e503f19681eaff02bcb0f5c48b01bdea93a8ed63b7cd95b32d99a389dd1b8f9585eb09858781f908a5bcf78107f3d484f302e1e9d2ab02d19c81d101d4a5e4cd60bfdca36b000501ef01959ee103000901ef01cc96d702b0c3e975d1ab66ed9922a4b31f85a914c98516000701ef018ef902000501ef0138ff1efb240bb307001a01ef01b4010200002e0218170118050c02020201151b0d06020201011400000005223003260f0a0615040a28000b059a01bf28cd09861bb4e9fce89d10b9a5fe8bab0bdfe4a39ab107bcf9ff90e505bde1ffaeb903f5a1b6b3bb02befdffdaf701bfb1ffe9e164a0a4bdbf2dc8edd6911babdbb3d7098ec9919d08ae9ab6c507fbfd8aff02e4de929702d3ff83d501d685a4c161a5a7ef66000501c001b78da503000901c001d181f302b0c3e976cd9767d9bd22c8bf1f85a914ded916000701c001929d02000601c001bb1efb240bbf06001901c001158b0101000014eb02000bc928d709861bccd79a8efb10c7cdf688fd0bea80e6cfc707c3bad8c9f305c2c4d282ff02c193c898d101c0d8c4f59764f7c2c9c92df0c195e71bc3c0d9f10996c09dfb08b5bdd6930882f4d08902e794c7b102d6a6f08301d7bfc4b761f9fc996b000501ed01d3a9b303000a01ed0185f502000501ed01b4b168b3db22e6c91f85a914f0df0e000701ed0194fb02000601ed01ed1efb230bc906001a01ed01ea0102000003022f1924090201090f04090b12000501ed010410051817041d0a04011916160301011011000701eb01010700810000000bcb28d909861bd1b9ece3c110cabca7d5a70bec86c0f3e507c4e19dd5a905c3bee2c78d02c1cb89f1e301c0f9ecaad56588fbe5cb2df8b8a2c51bc8a1e1c309988ba0c108b6f7f6890884a6918b02e7d2d28302d6e285d901d7e4e4b5628af3bb68000501e701d8fbe903000901e701d5ed8f03000501e701c98368c5e122eccb1f85a914f4ad0e000701e70195c102000501e70139f71efb230bcb07001a01e701e30101000001090f0b0d540b0104030c0203010e0000000c05042a062708190907160702020e26000a01c4010bcf28dd09861bdaff928ccd10d0998aedfb0bf091f5bca107c7aea7ec9505c5b383cfa902c2ba8da48701c1bcbb95d165abee9dcf2e88a6bc811bd1e3f0e7099ba1a5cd08b9ecb5f5088789938f02e8cee7a702d7d8b18501d8afa4b162ace1ff3d88a28720e4a0d510d3dadf08dcce8104d7bbc302b0c3e977f2a768e9ed22f8cf1f85a914fbc90cd6f7069ad50396cd01d8dd71c33a8b1efb230bcf0aa909eb0983038101e701a5694d372321150f0b070503011314d7010101ba00270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block76 (.nil))
      21 2369 0xa06090f080214041304181504180c01060104011415000803a201e1020003000601d90119aeb8babe930f9beed6a5a50aefaabdd1bf12000c01c70103cfe3bf9b9506000601c1010296a28ca9f306000601bb017ebe85cd9d05000501b6013b83ada48505006601b101270ad103001a03a701e0010cbd024c8ba9afbab90ad127df098606f5b2a79ccb0589a4f28cb702a790e2b49901b18a87ec8f5ce0d9b8d12a94d799df19a6818fb908b7ab859307de96daeb07afda939102ca87c8f902bac8dbdb01c684c5af56000601f60181c1e51e80d88b1280b4ed08feb5e904a4d5dd02b9e0916dddf965c1a31ffdd11f85a913989708dcb9069ad502f49301d8dd6c9935951dc1200ad13b001a03a101b00100050dae010818011402031219050e0a180805010a0111000807900118c1020004000601de0119bce0b2bbe50fa4b9eb8aa30af5bbccbe9906f9a5f6beed18000601c60103d1e999bfb306000601c0010297bf8fa68506000601ba017f85b5bfeb05000501b5013ba4d4d9c305001901b00105039a014d01ab01280ad703001a03ef01c0010ca3024cb6a197b3af0ad727e50986058c93a3d8e102a8b7a7bfcf01b1edfe8cc95d95858cd72aacbcbff919b4a4a6af08bc8c8ce507e2c5bacd07b3eed69702cbc1e8ef02bbfa9cdd01c6f4a5a950000603ef01a6e1e31e91cfad128ac99b0983beff04a78bab02bb91976e9bef6985dd208fd71f85a913a3810cd6f706b6ab02f5e501e0a371c335b31dc11f0ad73b001a03ef01a0010400000f09020f25301206260505010c12000a03f5010602b30119cb88aab9b70fad84ffefa10afbccdbaaf306fd99c5e18f180006029b0103d3eef3e3d10600060295010298dc92a297060006028f017fcce5b2b9050005028a013bc5fc8f810500190285010506f9010a028001050dae010601fb01beb3ebb90400060dae018ed9df99018880babb09000501e7015ae7d3ed56c68df753a2c5db42cc81e13fbbf9933d88a2872fc8cab32daae8e92bcf86851ea2c6cf1cecd9fd1cc593851be0ecc91b99d8bf1a95ea831294ddc911a7cfcb10d3dadf48002d01ab013c01001b01ab0118a1010c91024ce198ffaca50add27eb0986058f81d5a58b02a9ddeccb8501b2d1f4ad835dc9b0e0dd2ac4a1e69319c2c7bda508c0ed94b707e6f49aaf07b883999d02ccfc88e502bdabdddf01c7e485a351000601f101cc81e11ea2c6cf1294ddc90988c89504a9c0f902bcc29d6ed9e569c0df20a1dd1f85a913adeb0cd6f706b9f902f7b701e1a171c335d11dc11f0add3b001901f1010c90010300001902011501021a18130203180f09021201041219000a09b8010601da0119de92f58bcf0fb8bec6a0c90b83e3c4bbeb0782b3da8ee718000601c20103d6cbec93f906000601bc01029aadc0f2af06000601b6010180abfacba106000501b0013bf2b0d6a905006601ab01270ae503001a038801f9010c87024d9ab8dfa2ed0ae527f309860592ea97b5c302abbbf3afcd01b3d79282fb5e8f95d0e52ae3fe998b19d5cbdbed08c7999ecf07ecdd9a8707bdc99da502cef4b3ad02bf98b4b701c8f9859b50000501dd0142fdd7891eb990a712a2a3b1098fa9dd04acdde102beaea56facad6a8fb720b9e51f85a913bca30cd6f706bee102f9cf01e2c971c335f91dc11f0ae53c001a038201fc0103000017a5020009000601df011a898add84c50fd2a084cfc30b9696f181f9078e8ec7f5cd059bb5ac9ac103dcdcfb80d324000601bb01029e84c9e6e506000601b5010182828aa38b06000501af013cd6a6f6e305001901aa0105039c014d01a5012801001b01a50117a4010bd5024e9ba0978dcf0af72885098602afafc2d1ef01b682f4e4a95fac98ccf72babae8bd91a80b5a0cf08d5bcb5c507f9e9b9ad07ca86e6b702d3a3938f02c3acf7bd01cbc8a5894b000501f70143edb7831eebf68d12c0e0bb099ec59f04b3fecb02c2c1b770e68f6bc0bd20eff71f85a913dce10cd6f706c9cb02fec501e5c371c336d31efb1e0af73c001a039c01d2010400001a07020512170219131d15150302010115000a039c0116f9020004000601df011aa0f7faaba30fe0c7fccd950ba0b3b4b78f0794cfa1aedb05a097feef8703e09191bd8524000601bb0102a08aa48b8306000601b5010182f984e28d06000501af013d8de8cff505001901aa01050399014d01a501280b8103001a03d201f8010bbf024ee2e7ef81e90b81288f098602b1c58b8fc901b7a9b9efdf6083b6d9812bd381cbaf1a989ac6e908ddb3c2a308818cd8fb07d0feabc102d5d9c8a902c5d4e3eb01cd82c4ff4a0005028d0144abc1d51f88929b12d1d7dd09a6ff9904b882cd02c4e8c171cda96ca2eb218e811f85a913eee727000702ad0181a302000602ad01851efb1e0b8106001a03c101bc01040000200412281904060101010e22020c08031016000a03d101060298011ac2aabcfb8d0ff4ccd7e3bb0baedbacb4e1079ddd84fed505a6eef2cbe903e4f3e491cb02b4c9d6ffc702a2f8d5d7ad01b992cde69101849fc9edc360fdc79d8f3ddbc4ccdb46001901d2010503d1010a01cd0102b1a9aaa305000601c801c5abb0c301b798e6950193f2f5e3018cfab4f913000501b4015e8ef9bf59d9c4cd53a2c5db4582b6fb41e3e5c13d88a28731a6a7a12efe91d32bcf8685240035019401350b8f03001a039801bd010b9f024fc6ffb6f1a70b8f289d09862c8ac3a4c11ab9c1fca708e8c0d48d088ba4b8b507dad8f2cf02d98c92e702c8f2fbc501cf87a4f139000602840182b6fb1fafd39512e9b1f309b2e9f704bdd58302c885cf72dde76dacc521b88f1f85a9148889260007028401858d020006028401cb1efb1b0b8f0600190284010b9e010300001c1423010b0d0f0413220d090213000512010f08131905180f090326160801010e0f000a01fe010b9328a109861acbefe2a4990ffaa9bafc8f0bb2e6e0fd9d07a0aa8f95c105a8e393d48503e6a2a0a9df02b5b8dab1eb02a3e1acffb901b9d59cd18d0184cf94b9f761a0b9d5933df1def0af2c9ab1bdfd1ac3848bcb08ebd6d999088e98f8a107ddbbf4d30793fbfee902da88a88b02c9e9a6f101cfd1e4ed0182ed928f459ba1cf1fbaf88112f094e709b69adb04bfa3b702c8fbd373878b6dd3f121c4931f85a9148fa50cd6f7069ad503869901d8dd71c337df1efb280b930aa909eb0983038101e701a5694d372321150f0b070503011316ad010b9902090402020c0624020401e20005010101100a02020c050101011805030d00210101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,2,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0x109f020100001087022507072a0202030a0e1c0d0501020e0510851b00052301ff0100052301f90228070114040b0d14040f09180f0b0f02050112050ff71800054901f70100050601e70100050601db0100051a01cb020d1f0611011335180a030b010c050200000fc31500050601b10100051d01a10210011f10080c2418170113060c050f9f1200052b0199010005060195010005060193020100000f8f02050f010e0e111f15030927030d090e050f8d1a00051b018d0272021c0f090f1a06011810060203150110050f8b020300000f83020100000ef702012400430101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,2,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block78 (.nil))
      36 260 0x129702010000128b02232a040c200303191602020a150007019e011287020a1f0c0c2b0202010921060c0c010e0512851500051901fb020305010111470404042c0c0902020e0511f91400051b01e70100051b01c102121843170606060f070f0a0511bf1000051d01b70100051d01af02010c014463181809141104010c0511ad0203000011ad0201000011831e00050601fd0100050601f90100050601e90100054f01d7020201071404064001090e1a0c010c0e1100053301d3020e1d19060e06041107181b1104010e0510d10203000010c502150204041810080908071818080104090102120502000010b93400050601af0201000010a702010900450101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1259component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block79 (.nil))
      36 294 0x14d50200050601c90100050601b50201000014930700053901f1022418111f170513011812040101010e0513ef1400051a01db020302190184130f02140103260703010e0513d91500051f01bb0100051f01ab021504021f110129041304041503190e0513a90203000013a1020100001391021201061615055e180206062715010e05138f3300053501ff0100054f01f50213051406092204011719180705010b01101300053101e1021705110727091816150a0d070c0512df1200053d01d90212071602150201171002061207121201010b120502000012b91b00052301b102040d01040218182b05290402010e03020204120512af0203000012a302010000129f02120f0102181701111a05140413040103090903011405129d02033f00450101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,true⟩,⟨1321,2,true⟩],1361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block80 (.nil))
      36 361 0x18e7021101011109340f08013c010103010601100518e11700051b01c7021e0111011d0115030e042b0105030102100518c10203000018a7021106160311052b061918110103020101100518a53100051701ff022b0e1a130402173403080a010c05171100051f01170100064e01fd020402011811060f0813072306061a0e0516fb1400051901c302271719080c032a070202080504040e0516bf0203000016b102030318100406750f09122d09012800071c01a9020100001699020b010618182010182203010307010e0502000016831d00050601e50100050601d50100050601cf0201000015b9020e0901183e05010102010e1c060d0a02100515b502030000158f020d04010812130301012f192507020102100502000014ef0201000014e902242f012d01010b0e260901010c0514e70207110619021402303e08020624061603100504000014db021c0106190710010c0c181701180d040103041205027f00450101000100
      (by decide) ⟨680, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1321,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0x109f020100001087026b20051107101c0103180b0d0b040901100510851d00052101ff0100052101f9022f01270812040401010110190703150110050ff71600055101f70100050601e70100050601db0100051e01cd0204020404030b306d080c3d050207010110050200000fc31900050601b10100052101a1020d061904142d032f01040d020101020210050f9f1600052b019b010005060195010005060193020100000f8f02181011330c0c140301090b0301010e050f8d1a00051b018d020d0a29031f301105010103090503040110050f8b020300000f83020100000ef702012400430101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1321,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block82 (.nil))
      36 276 0x129702010000128b0205140f0c011503170114040615060f0119000501aa011287020c0f030c0a04130515331a0f03030101100512851700051d01fb021a0518380a06010c0c150302090501050102120511f91800051f01e70100051f01c102760a400a070402181801090807010e0511bf1400051d01b70100051d01af021403300d1607340306030d030c0511ad0203000011ad0201000011831e00050601fd0100050601f90100050601e90100055101d70218082a020c0c11020518180207070108101300053301d30213050b0d131a03170118050b01080e0510d10203000010c5026b06172018110202032d0309020402030104120502000010b93400050601af0201000010a702010900450101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1321,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block83 (.nil))
      36 295 0x14d50200050601c90100050601b70201000014930700053601f1020b013c0e08050b171912040101010e0513ef1400051701db020e67030301060a05031812070c0513d91200052101bb0100052101ab02141c01180610010117011802080a0401100513a90203000013a1020100001393020308100b210415010211240d06010e05138f3500053501ff0100054b01f50206040601181205010a020c581f3109070801121500052b01e3020c1d030a0e1204530f010a0512df1000053301d9020c0b0111060d23191a07020607010e0502000012b90201000012b1020b1515030301082a040a01080c0512af2e00051501a502080c041a151b37010f1a0a0512a30203000012a102018c041206140f060704141806030609011005129d02032e00450101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,2,true⟩,⟨1321,1,true⟩],1361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1259component_07Block84 (.nil))
      36 408 0x18e7020e0f03120401012905021701320705040403120518e11900051b01c70212040212060b0b2b04270c0207080701100518c10203000018a7020c1305021205011818180a0e02150101100518a53100051d01ff020219010d08030a0d01111609210706110005230117010005230117ab0201000016fd02222618181829060102090105010317000501a7010516fb0300051b01c30201161901182e02070e06070602030301100516bf1600052f01b3021a1c0c0d010c1d01050115031a07010f1200062f01ab021419171804151d01160101010c0516a902030000169b02122105220c0218171207020705070301100502000016833000050601e50100050601d70100050601cf0201000015b902110104022f15040a02170d1809010807100515b50203000015910207010201010101124d01020f074818281f130502140502000014ef0201000014e90207030101190a0a0412045a1d0102182a0601120514e702290205181808100a0608042c020707070101120504000014db020a02120408111917191802070e020e0502018700450101000100
      (by decide) ⟨680, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block86 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut03 (.cons rankEight1155Head1259component_07Block71 (.cons (rankEight1155Head1259component_07Block57 hcut04) (.cons rankEight1155Head1259component_07Block56 (.cons rankEight1155Head1259component_07Block55 (.cons rankEight1155Head1259component_07Block77 (.cons rankEight1155Head1259component_07Block81 (.cons rankEight1155Head1259component_07Block85 (.nil)))))))))
      28 593 0x1ab1020517011901180d11120e0a0216010e051aad02080408050e0b12062e1802120609010706021229000d3a011ab10201010401011817011501026e081a16040c06020314051aad0216061812060e0a0e0304012c060d0a0210051aab02053200082f0122021501450202240811010105060e0f00051801140701020e222b020102180c09050e0404011213000c04c1010601d80118ddabbda0ed0eeb9a8b93db0accc9bee9c112000c01c60103c498bfcdeb06000601c001028fa8a6958d06000601ba017ba9cbc3e305000501b50139c6cdf4fb05006501b0012701001b01b0011aa9010d9d024a9882b7e2c70aaf27bd098606dfa390dab504f988d986c9029fe185c8e701acd3e9def15ab88cdcaf298deec1a118d58f8dc7089cafd9ed07c5b8bc95079890c1ef02c1e8948702b2daeba501c18ba5d157e29cdf40aeb79b1da0def511c6ec9308e1d7970496fba302b1f4ef6aff8765c1a31f97af1f85a912dae908c0c7069ea302eaed01d9db6c9933eb1dc1200aaf0aa909eb0983038101e701a5694d372321150f0b07050301130d94010301b4000a01b50116f90201000016df020e26182901030201060c1e0f08020e0516dd0203000016bb2100052101f102011d19071e040103181b021102010201100515ed1600051f01c90201000015950219041b102a0704030a0b2a0105040e051593020300001587020e32191502010f0205190b0601080e0515853300052f01ff02190402180c0c0d040711071809020d01100502000014f1020d1930180d05051b020e04030c0514ef0203000014dd02013200370101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1259component_07Block87 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1259component_07Block86 hcut03 hcut04) (.nil))))
      5 6 0x70101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1259component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1259,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1259component_07Block87 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H3_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false),(1319,1,false)] 1321 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1401 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1259,1,false)] 1303 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1259component_07_closed hcut01 hcut02 hcut03 hcut04)
