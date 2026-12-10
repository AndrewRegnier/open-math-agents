import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1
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
  private theorem rankEight1155Head1289component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2230 0xfb102000da12b8109861498c0d482a30996e39ac6ed06ddc09c80e10387cbde97cf01eafa9ef4c97b8996a4d737f8c4a7f921c8a8feaf0b988dd4e50a839db5f709b4dcb4fb03abdf91fd0391c9bca90280d2d7cb55000a01b301d4fa9d03000901b3019bc6cd03000601b3019afd77d0e327f0a120a1dd17f6c70e000701b301b5c102000b01b301a101001a01b301b001000602e901a32b830986149bc6c597a9099894b6dc8706dec29787e3038886e7c9ad01eb9dd7df9b7b9bdedcc53880fcc1ab21cdb18dcd0b99e5d9ef0a84df80a509b69293b103ac9fd5b703928686bb0280f9b3a150000a01b601dabe9703000901b6019caba703000501b6018eb0b777e2e927f6a320a1dd17fa950f000701b601b68302000b01b601a301001a01b601ad01000502df01a102000dad2b8d098614aae3fb80c7099f8ac3c68906e3cbfeaaed038aae96c28301eccef3f4b57bf8c8f3eb38ab95c0a521e6d9d9e30ba29df3a10a8ca6f48b09bd9eebbf03aee2a6d90394b4f9950282bafdcf018b9fa2f95900050af301f691f903000801ac0105a0a2e904000501ac018f9bd978bd872894ad20a1dd188c9b0f000701a901b8cd02000901a901210dad03001a01a901a001000605b101b92b99098609a7b1ecc5a506e9d7e0d4f9038d90ceecb701eea3c8f4a17ce7fbc2ff38dde6d8d122858ab5970bacae91dd0a95b0b29f09c5e1a28303b1e5bbb50397a0b68101f4ad86e776a7a7bd4e000501ac01f493a103001201ac019cb55aef9b28b8b918a1ef0b000701ac01bbd902000b01ac01b901001a01ac0191010100000f8f02000dbb2b9b098609a8e388dabf06ead9dbdbfb038dcbd89e9501eec781def37cfac3faed38e69ef283228a92c4b50bae8696e70a96f1fccd09c79780b903b2a5feef0397dd809301f4d1b3a576b8f48740fdc3c122f9abf360001101ac0190b1ef5aef9b28bebb18a5bd0c000701ac01bc9b02000b01ac01bb01001a01ac018e010200000f8302000dc52ba5098609afd995c4c106efe3c2ff85038ff38796eb01eff89df48d7dd7ae92933990b7f0fd22a3bb90cb0bb6beb0990a9eb9f0b309cea3d8c703b4e8d091039a8bf2ed01f68791db7790f2f958000501b00193a78d03001201b0019d915aef9b28dcc518b7c30b000701b001bee502000b01b001c501001901b0010f820200080896010ef902000dcd2bad098609b59e8699a906f3ebaf9b8d0391dfacdde301f186819ed57ea1cff1cb39b298d6c522b7dbcdc30bbd9ec4c10aa4c099eb09d3fad29f03b6eaddf9039bfe9bb501f798c3d377d7a5a153000501a901a889d503001101a90191f2f95aef9b28f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a901f801000602d501d32bb3098609b9b1dad8f706f6f1a0b093039390c8f2fd01f1f0abdecb7ed9a9999539cbc1a2db22c6f3fb9d0bc2a6d3df0aa984f8f509d89bedc103b8aca8a7039db3f9eb01f885c98d788c8aff4e000501ac01b7d3cb03001201ac01b3a75aef9b2986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac01f101000509a701eb02000dd92bb9098609bdc5af98c506f9f791c5990394c1e5889701f2dad69ec17f9182c0df39e4e9eef122d68ca8f70bc7aee2fd0aadc9d7ff09dcbd88e303b9edf2d5039ee9d8a101f8f2cec778c0f0dd52000501a901c79dc103001101a90192f3d55aef9b2998d918dbcf0c000701a901c3f902000b01a901d901001a01a901ea0100050996010ddf2bbf098609c1d983d89306fcfd82da9f0395f3819db101f3c580deb77fc8dbe8a939fe92bb8722e5a4d6d10bccb6f29b0ab28eb78909e0dea48503bbafbd8303a09fb6d701f9dfd48178f5d6bb40fdc3c123d6e7b757001101c10193b4835aef9b29aadf18e6b90c000701c101c5bf02000901c1011f0ddf03001a01c101e3010100001401010101183a05060101014201020101021218000707d8010ecf02000df12bd1098607868ed699b1039a86d5dcff01f684809e990180efe7df873aca8c9fc92392eddfdf0bdbcf9ff50abfdcd4a709edc1f5eb03bff49c8d03a4c0d1f901fca6e4af7a9487d54e000501a70185c59903001101a70194f58d5aef9b29e0f11986f70c000701a701ca9102000b01a701f101001a01a701ce010200000ec902000df72bd70986078994c7aeb7039bb7f1f29901f6eeaade8f0181a7c186d13ae3b4ebdf23a2868db90be0d7af930ac4a1b3b109f1e3918d03c1b5e6bb03a5f6b0af01fd93e9e97ac8edb353000501a801958f8f03001201a801b5bb5aef9b29f2f71991e10b000701a801cbd702000b01a801f701001a01a801c80102000001070081000dfb2bdb0986078b98bdbcbb039cae84d5d501f7b59cb3b30181ccd1f6ad3af4a59ec323ac96abf50be487b9a70ac7a4c88d09f4cecdf903c2b6edaf03a6efc4d301fddcc2e57aec86c754000501a4019fc0b303001201a401e0af5aef9b29fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a401c301000501a4010dfd2bdd0986078c9ab8c3bd039ce98e87b301f7d8d59e850181df9aae9b3afcddb7f523b19ebb930be5dfbeb10ac8e692bb09f684acaf03c2f7b0e903a7ac8ee501fe80efa37afdd39140fdc3c124a4d985520011019e0195f5e95aef9b2a84fd199ccb0c0006019e0103cd9d030009019e011e0dfd03001a019e01c101010000000e892be90986039fcbc6b1e701f9adaa9df10182ceccfdaf3bafaed0a123cfcf96c70befefdced0ad1efd0cf09fec6e2f303c5fac5c503aa97cbd101c2f8cac37be79ecd40fdc3c14e0005019b01dcb5a903000d019b0196f6c55aef9b2aa98919b29f0c0012019b011d0e8903001a019b01b5010100000eab02000e932bf3098601fadec6b38b0183abb794d53bd9c7cf9b23e8f7e2dd0bf8a7f69f0ad9b7c4b50a85d3bb8103c8bd96e703acc6beab01c3d189e37cbf9dbf419b83a11dc4d8ef11e4bb8909a49bf7049c8cd902c487cf0197e1e75aef9b2ac79319c4a50cfdcd06b9f902f7b701e1a175ff35d120971c0e930add0a890983038101e701a5694d372321150f0b07050301130eaa0102019e003b0101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block0 (.nil))
      33 2666 0xcab2a8b09861fa7febeee9712e4e5bfa8c108c58b9ce3ef06a1ccbfe2eb02ecaeb4a1a501dacf85e0e372c1e4c4fd3486d0cdf31f9dc9fbc50ab4c3a99709aa8092dd08e0f9f289038e80869f02f5d3a68301eee6b6f96cc5eab75c000501b80197a3bd03000901b80195ce9b03000601b801a99f6fa881258dab20a1dd16a1cd0e000701b801afe102000601b801d72097220cab06001a01b801eb01000604ac01af2a8f09861fb2928db4ab12eaf1a1d2cd08c7edd58ea306a3d0b5f0ef02eda4c784e101db95f7b68772e6f5b4d93497c180d71fa7da9a810ab7f3b3ab09ad83a7b908e3e5aef5038f818d9302f6ccbaa701efb3eea56ce983cb5a000501bb01a3819903000901bb0197a4df03000501bb0184d4936fcc8d2599af20a1dd16a8e90f000701bb01b0ed02000501bb013deb2097220caf07001a01bb01e301000505e601cb02000cbd2a9d09861fd5d6e0a9f113809ab9e5f708d1c69aa2d906aade93a1fd02f0c288e0f301dd8e85a0c573e8f0bbdb34d2cab2b51fcb9384d30ac3dbd6f109b7ceaffb08edddc3ef0392c4e5a902f9f4c1a501f1c2efff6de49bd15e000501b901cc899b03000901b9019d93cd03000501b90185eaa970cab725c3bd20a1dd16c28b0f000701b901b4d702000601b901b12097220cbd06001a01b901ca010005109e010cc12aa109861fdfeaaef0851386a69c908308d4a8d2cd8d06ace289b08102f1b89bc4af01ddd4f6f5e9748e81abb734e3bae5991fd5a3a38f0ac78be18509bad1c4d708f0c980db0393c5ec9d02faedd5c901f290a7ab57000a01b901d7e602000a0ee5019eea9103000601b901959d70eec325cfc120a1dd16c9a70e000701b901b5e302000601b901c52097220cc106001a01b901c301000601b901c72aa709861fef87e4d9a3138fb7efcf9508d8bca78cdb06afe7fac58702f2e9b7d9c901debfa1b5df74c5dad38134fce3b1af1fe4bbd0e90acc93f0a309bf96a3e108f4ea9bfd039587b6cb02fca3b3ff01f384baad56000a01b901e9b3c103000901b901a1abf703000601b901d5cb71a4d525e1c720a1dd16d4910e000801b901b501000601b901e32097220cc706001a01b901b9010006069c01c92aa909861ff491cbfcad1392bde0e49b08d9edc3a1f506b0e9f5cc8902f3a4c18ba701dee2daa0b174d8a38aef35859bcae11fe9c3e0870acdebf5ad09c0d7ee8f08f69ffab30395c7fa8502fcdffe9101f3ab968356000a01bc01efa2af03000901bc01a2970200060f8a0186eb8571b6db25e7c920a1dd16d7df0f000701bc01b7fb02000501bc013eed2097220cc907001a01bc01050f8a0110af02000ccd2aad09861ffea59ac2c11398c9c38ea708dccffbcca906b2edebda8d02f49ad3eee301dfa9cbf5d574fdb3facb35968bfdc51ff3d3fec30ad19bffc109c3db82eb08f98bb79f0396c980f902fdd992b501f3f8cdaf5b000a0dce01fb808b03000901bc01a3eddd03000601bc0195f971dae725f3cd20a1dd16defb0e000701bc01b98702000601bc01812097220ccd06001a01bc01ae0102000010a502000cd32ab30986208dc2d0abdf13a1db96cdb908e0e3d08bf706b5f3dcef9302f5cbf083fd01e093f6b5cb75b58da29535afb4c9db2082ecac9d0ad6a48edf09c89fe1f508fdacd2c103988acba702ff8ef0eb01f4ece0b160000a01eb018cccd503000901eb01a6afc303000601eb01d6a77290f92685d320a1dd16e9e50e000701eb01bad902000601eb019f2097220cd306001a01eb01a4010200002f0118040f02010113160b1203010e000000050d0105060f1b181815031008080b032700080ab1010605dd010000000cd52ab509862092ccb7cee913a4e187e2bf08e294eca19106b6f5d7f69502f686f9b5db01e0b7afa09d75c7d5da8335b7ece38d2087f4bbbb0ad7fc93e909c9e1aca308fee2b0f70398cb8ee102ffcbbafd01f593bc875a000a01b90192bbc303000901b901a79ae503000501b90187ebe172a2ff268bd520a1dd16edb30f000701b901bb9f02000601b901a92097220cd506001a01b901a101000601b901db2abb098620a1e9edb88713adf2dba1d108e6a8c0e0df06b9fbc98b9b02f7b895caf501e1a1d9e09375ffaf81cd35d195afa320978ce9950add84a38709cea68bad098383cc99039a8cd98f03818199b301f687cf8956000a01b301a4888d03000901b301a9dccb03000501b30188ac8f72d991269ddb20a1dd16f89d0f000701b301bcf102000601b301c72097220cdb06001a01b3019701000601b301e52ac5098613bd90918aef08ed9ecdcae106bf85b0aea502f9dfc4c3cb01e2d2f5f5ad76dc9998f335fbaeae9d20b0b5b5ab0ae5bcbcb909d5edff93098a90a4a7039ccfaab10383b08c8d01f7c999b750000907bb0125c1b2b304000901b201adf4f503000501b2018997b173b3af26bbe520a1dd178aa30f000701b201bfcf02000501b2013ff92097210ce507001901b201108702000507bb010cf92ad9098613dbcafcddab08fb8ae79ee506c998fef4b902feaea2b4f701e5b5ae9fe17895edc7bf36cfe0ac9120e386cdd70af6acef9d09e4fde6df0998a9d4c303a1d4ccf503888df1c101faccae9371f494fd55000501b901e6ab9503000901b901b6a5c903000501b9018aedf574e7eb26f7f920a1dd17aeaf0f000701b901c58b02000601b901dd2097210cf906001a01b901e9010103000701b901e102000cff2adf098613e4dcd09cbd08ff9ebbdeb306cc9ef089bf02ffdfbeca9101e69fd8dfd778cdc6ef8936e988f8a720f29efbb10afbb4febb09e9c2c5e9099ccaefe503a39697a30389c3cff701fbc0c19572a8fadb40fdc3c123f6f78360000901b901b8e7af03000601b901aea3759dfd2789ff20a1dd17b9990e000701b901c6dd02000501b90140fb2097210cff07001a01b901e001020000010700810fdb02000d832ae3098613eae8b2c6c9098280f488e706cea2e697c30380d5d1adcd01e6e6cab4fb78f2d7dee536f9f9ab8b20fcaf99ed0afee588cf09ecc5dac5099fb6acd103a4979e97038abce49b01fc8df8c172cc93ef62000501b20181fef703000901b201babdf303000601b201d99775c28927968320a1dd17c0b50e000701b201c7e902000601b2018f2097210d8306001a01b201da01020000000d852ae5098613edeea3dbcf0983b2909e8106cfa4e19ec5038190dadfab01e78a839fcd7985a096d33782b1c4bd2181b7a98b0b80bd8dd909ee87a4f309a0ec8b8703a4d7e1d1038af9aead01fcb4d49772dde0b95b000501e50187c2f103000901e501bba99503000501e5018beed175d48f279c8520a1dd17c4830f000701e501c8af02000501e50141992097210d8507001a01e501d7010100002201010c0c1503062501010201092e050c1600051601440207130b0d0513120104011818021402011213000a01ba010d9d2afd09861492b4f1d897099480e29cb906dbbca5f2dd0386d5cbb49301eab3ad9fa57ae485b4fb37e7d3f59521be98dff30b94ddcad10a809aa19b09b1f0f88f03aade8b890390d0a885028085a09f018b9fa2f940fdc3c124c9f2a911dcb5a909a49bf70599fd9902c487cf018df08977acd727e49d20a1dd17efab0cfdcd06b9f903cef701e1a175ff35d12097210d9d0add0a890983038101e701a5694d372321150f0b07050301130fb5010101b000390101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block1 (.nil))
      25 2141 0x107008112ad02000bd129b109861dc3c597c3d511dbdcdaf5b30886e4a9a9dd05f3f49ea79102d7cc8de39f01ce9488a1f96bfea8f3a7318aefd7a91db9dccdff09e8c9c4d508e5f980c708a187d98b02f7a8aaed02e0ad9dd901e19899db5f000601d301bc9fc5228fa6e7139c88cd0a88cdd304eff3a102c487cf7ce3ed6c82c522fed120a1dd14ff9726000701d301979302000601d301952097220bd106001a01d301ac010200003f060d06110103022d061610000506c201070b9a010012a302000bd529b509861dcdd8e689e911e1e8bd9fbf0889c6e1d49105f5f894b59502d8c2a0c6db01cedaf9f79d6ca3b9e383319be08a8d1dc3ececbb09ebf9cee908e8fc95a308a3f395f702f8a9b1e102e1a6b1fd01e1e5d1875c000601bb01d4bd99229b84c313a2d6c10a8c88df04f1c9e513000501bb018ee16c82c5238ad520a1dd1586b30e000701bb01989f02000601bb01a92097220bd506001a01bb01a201020000129502000bdb29bb09861ddcf69bf38711eafa90ded1088ddab693df05f8fe85ca9b02d9f3bcdbf501cfc5a4b7936cdb938acd31b588d6a31dd3859a9509f181de8708edc0f4ad08a894b19902f9eafc8f02e2dc90b301e2d9e48960000501cf0146f8e9d722acd18d13accbaf0a91a1b104f48bcb02c487cf7dcf8f6c82c5239cdb20a1dd15919d27000701cf0199f102000501cf013ac72097220bdb07001901cf011294010200001407025707031602061101190c13000801d301f902000be729c709861dfbb187c5c311fd9db7dcf5089681df92fb05ff89e7f4a702dcd5f586a901d199f9b6ff6dcac5d9e131e7d9eecf1df1b5f5c909fb91fcc308f6cab2c108b0d6e7dd02fcee90eb02e5c7cd9f01e4c28a8d5a000501d30147c1c2d322cfeaa108000901d301f98f9702c487cf7ecfeb6c82c523c0e720a1dd15a6f116000701d3019d9502000601d301832097220be706001a01d301f8010200000502111f0d0c040f04011817010211061016000701e10111dd02000bf329d309861e99ebf397ff128fc0dedb99089ea9889297068595ca9eb302dfb8adb0dd01d2eeceb6eb6eb9f8a8f5329aab86fb1e8fe6d0fd0a85a29aff08ffd3f0d508b9999ea102fff1a5c702e8b38a8b01e6aab091018b9fa2f9488a9bcf22f383b568000801df0104fe92e302c487cf7fd0c76c82c523e4f320a1dd15bcc517000701e001a0b902000601e001bf2097220bf306001a01e001dc010200001b0f0c3704011e120310030101010e000000162614030910300f081621000d039c010bfb29db09861eae9390a4a7129bd8a3afb108a3edf8e6ff06899db6babb02e1a4d2f7d501d3fcb1e1b36f849a88ad32bc8becc31ea4878df50a8c82afa70985da9a8d08bef097f90381f3b3af02eaa5b2d301e7c59ee9699fbcc75b000501b8018abeed03000901b80181bfeb03000501b80180a6af6c82c523fcfb20a1dd15cafd0f000701b801a2d102000501b8013be72097220bfb07001a01b801cb01000604d8018729e709861ecccdfbf6e312adfbcaadd508ac95a1e69b068fa998e4c702e4878ba28901d5d186e19f6ff3ccd7c132eedd84ef1ec2b7e9a90a9692cde3098ee3d8a108c7b2cebd0384f6c88b02ed90efbf01e9adc4ed6a8988835a000501e401add88103000901e40186c3b703000601e401a78b6ce39524a18720a1dd15e0d10e000701e401a5f502000601e401a32097220c8706001a01e401b101000501e40117010a0d19150101191312010502010201120000000d031a13042c0509241803010c22000a07aa010c8d29ed09861edbebb1e08112b78d9dece708b0a8f6a5e90692af89f9cd02e5b8a7b7a301d6bbb1a19570aba5ff8b338885d1851ed1d097830a9b9add810993a8b7ab08cbd3e9df0386b892b902eec6cdf501eaa1d7ef6abdede15b000501bc01bfa4cb03000901bc0189859d03000501bc0181e7b96d99a724b38d20a1dd15ebbb0f000701bc01a7c702000601bc01c12097220c8d06001a01bc01a501000a02f4019129f109861ee5ff80a69512bd998096f308b38baed09d0694b38087d102e6aeba9adf01d782a2f6b970d0b6eee73398f683e91edbe0b5bf0a9ecae7950996abcc8708cebfa6cb0387b999ad02efbfe29901eaef8f9b6ae186f55a000501b801cb82a703000901b8018adbe103000601b80192ad6dbdb324bf9120a1dd15f2d70e000701b801a8d302000601b801d52097220c9106001a01b8019d01010000000c9729f709861ef59cb68fb312c6aad3d68508b79f838feb0697b8f19cd702e7dfd6aff901d7eccdb6af71889096b133b29ecfff1eeaf8e3990aa3d2f6b3099af0ab9108d2e0c1ed0388fae3db02f0f5c0cf01ebe3a29d6b95ecd361000501bc01dccef103000901bc018d9dc703000501bc0182d2db6df3c524d19720a1dd15fdc10f000701bc01aaa502000501bc013cf32097220c9707001a01bc01910101000001070081000c9f29ff09861f89c3d39bdb12d2c298aa9d08bce3f3e4d3069bc0ddb8df02e9cbfbf6f101d8fab0e0f771d2b1f5e933d3ffb5c71eff99a0910aaab38adb09a0f6d4c908d8b7bbc5038afcf1c302f2e7e99701ecfe90f56bdc9efb65000501bb01f48aa903000901bb0190cacf03000601bb01a8c36ebbdd24e99f20a1dd168bf90e000701bb01acbd02000601bb019b2097220c9f06001901bb0111810101000010fb02000ca32a8309861f93d7a1e1ef12d8cdfad4a908bfc6ac8f87069dc4d3c6e302eac28edaad01d9c1a2b69b71f7c2e5c533e4efe8ab1f89a9becd0aade394ef09a3f9e9a508dba2f8b1038bfdf8b702f3e0fdbb01edcbc8a16bffb88f40fdc3c123ffe88511dcb5a909a49bf70592a19302c487cf0183d3b76edfe924f5a320a1dd1693950cfdcd06b9f903adc901e1a175ff3daf2097220ca30add0a890983038101e701a5694d372321150f0b070503011310fa010201bf00310101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,1,true⟩],1399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block2 (.nil))
      28 2694 0x1070081000af728d709861bdf8bf0999310d2d3f6c2a50bf1f2e6f8bf07c8bdb5efcb05c69bfcebb703fba6a2a89502c2e9e7a59901c1d98ae38f65baeda1d12e8f8ee0df1bd5efa0b9099ccfe09308a1f1eeb107e195c08d02e0d0cfbb02cb8795af01d3c9fcbd018df0e4cb46c3a9bf2087aa91139dffd70a89cf890682bac902dfdbb1759ebb6e88af62cfe520eff720a1dd13dce108fbcf06b9f902fec501a0000501ea0136d31e9b250af707001a01ea01b50101000009071651010a250d010c0a000000110a0e071a0118130416030927010e22000b03ae018128e109861bf8bcf4c8c510e1f1acabc30bfce39fd5f907cfb3c2d9cd05cba5e48ec103fef6b59cd302c591969def01c38aa6f8a96697d7b8f72eb9a7dfd91bef97eccf09a587f9c508a9b9e29707e8a2989b02e393a0dd02cdb6888901d58bc6eb62000507fd014783ecf920a4d4b713afcca109c3afe304ceb0d102ccc79b7689dd6eed89218e8120a1dd13eee727000701bd0181a302000601bd01851e9b240b8106001901bd01149302000603a7018f28ef09861c9c81c7be8b10f79ac4beed0c8c80d5bf9707d98c87ee8305d2b3c1bfcf02c8aed7fa8101c582b4e2e76799d2bff92ef4b191b71c92d0d7a109b0f09d8b08b484ead907f29aad9502e6d6f8f302d0de8f8701d79ac8c561e995ab43acb69b20cddcb912af839309cfbecd04d49fbf02cfee95779ff36c82c521b88f20a1dd1488890187000701ea01858d02000601ea01cb1e9b230b8f06001a01ea01e5010100000f030118018e0e081c0b1a060302010e0000001a09191818140103030c0915031503011029000a1285010b9328f309861ca69596849f10fda6a6e8f90c90add2cafb07dbeec098b705d4b7b7cdd302c9a4eaddbd01c5c9a6b88b67bee3afd52f85a1c49b1c9ce0f5dd09b4a0a79f08b787ffb507f585ea8102e7d7ffe702d1d7a3ab01d7e7fff1628caebf43c4d3ef20d9ba9512b5d18709d2f9d904d5f68302d0e78177cae76c82c521c49320a1dd148fa50188000801bd019901000601bd01df1e9b230b9306001a01bd01d90100060694019528f509861cab9efda7a91180ac97fdff0c92c49190ed07dd9fdcadd105d5b9b2d4d502c9dff48f9b01c5ecdfa2dd67d1abe7c32f8dd9ddcd1ca1e984fb09b5f8aca908b8c9c9e307f6bbc8b702e898c3a102d293edbd01d88edbc7629dfb8943d0e2d920dfa98312b8f88109d4d79f04d6e1a502d1a3b777e0a16c82c521ca9520a1dd1492f30187000704d70186df01e1a16ee337e91e9b230b950e001a01d801d301010000190515160406011213020201181a1601101600070ef10113c702000b9928f909861cb5b2cbedbd1186b7faa88b0c96f18e9cd107e08294d88505d7bda8e2d902cad686f2d701c6b3d0f88167f6bcd79f2f9eca90b11cabf9a3b709b9a8b6bd08bbccdebf07f9a785a302e999ca9502d38d81e101d8dc92f362c1949d43e980ad20eb86df12bfc5f509d892ab04d8b7e902d29ca3788b956c82c521d69920a1dd149a8f0cfdcd06de850387eb01eb8d75ff37fd1e9b230b9901a1001a01c101c60102000013b502000b9f28ff09861cc4d081d6db118fc9cde79d0c9db4c9eea707e495e997d305dac399f7df02cc87a387f101c79dfbb7f768ae95fee92fb7f2dcc71cbb91d19109beb0c5db08c091bdc907fdc8a0c502eadb94c302d4c2e09701d9d0a5f566000601be018daceb20fcd3a912c9bae309ddaafd04daf9cf02d3d1c578cbc36c82c521e89f20a1dd14a4f90cfdcd06e1d30389bd01ec8b75ff389b1e9b230b9f3b001a01be01b401000604bd01a7298709861cd8f79ee383119be192bbb50ca68ec485ef07e9dad9ecbb05decb8693e702cdf3c8cee901c8abdee2bf68f8b7dea12fd9d3c28f1ccfb28e8909c590da8308c697e78108839f9a9d02ecdda2ab02d6b588df01daeb94cd5c000601be01bde89321948ee112d6d6cb09e4a19504dea6d702d5c39d79a1ab6c82c52280a720a1dd14b3b126000701be018bd502000601be01c31e9b230ba706001a01be019d01000608f501ab298b09861ce38aeda99711a1ecf4e5c10caabbc191d307ecbd9296ef05e0cefca1eb02cee9dbb2a501c8f2d0b7e3699dc8cdfd2feac3f4f31cd9c2acc509c8c0e49708c99afbdd08868ad78902eddea99f02d7ae9d8301dbb8cbf95c000601c101d685e7219fecbd12dda4bf09e7dca104dffd9b02d6bc8979cc9f6c82c5228cab20a1dd14bacd26000701c1018ce102000601c101d71e9b230bab06001a01c1019101010000138d02000bad298d09861ce894d4cca111a4f2e5fac70cacd1ffd7c507edeeaeac8905e1d0f7a8ed02cfa4e4e48301c99689a2b569b09185eb2ff2fc8ea51cdecabbe309ca98e9a108cadcc68b0887c0b5bf02ee9eecd902d7eae79501dbdfa7cf66000501be0144e294d121a5dbab12e0cbb909e9b9e704e0e8bd02c487cf79e1d96c82c52292ad20a1dd14be9b27000701be018da702000601be01e11e9b230bad06001901be01138c02000604be01b3299309861cf7b28ab5bf11ae84b9b9d90cb395bba99b07f28282ebd705e4d6e8bdf302d0d680f99d01ca80b3e2ab69e7eaadb5308ca4dabb1cede2e9bd09cfa0f8bf08cfa1a595088be1d0e102efe0b78702d9a0c5cb01dcd3bad15c000601c10186c18f21b7a7f512eac0a709eed2b904e3aaa302c487cf7aa2876c82c522a4b320a1dd14c98526000701c1018ef902000501c10138ff1e9b230bb307001a01c101fb0101000012db02000bbf299f09861d95ecf687fb11c0a7e0b7fd0cc09cb2ccc707faa9abeaf305eae2cae7ff02d3b8b9a3d101cbd588e2976ad79cfcc930bef5f2e71d8c93c4f109d9b196fb08d8aae3a90894a487a502f2e3cbe302dc8c82b701debbe0d566000501bf0145cf9a8b21dac18912feaa8309f983dd04e8adef02c487cf7ba2e36c82c522c8bf20a1dd14ded927000701bf01929d02000601bf01bb2097230bbf06001a01bf01da010200000107008112c102000bc929a909861daf9dfab7ad11cfc596a19b08819fb8d4f505efecb28b8902d5dfe89ca701cd86a4f7b16bb48793ef30e98ef1e11da5bc918709e1e9b0ad08dff2d78f089bb0dfb302f5a69d8502debaf59101dffdab8364000601b8018be49d21f7ebaf138eece50a81d7bb04ecc69913000501b8018e856c82c522e6c920a1dd14f0df0e000701b80194fb02000601b801ed2097220bc906001a01b801c001020000000bcb29ab09861db4a7e1dab711d2cb87b6a10882d0d4ea8f05f0eead928b02d69af1ce8501cda9dde2836bc6cfcbdd30f1c78b931daac4a0a509e3c1b5b708e1b4a1bd089ce6bde902f5e6e0bf02def7bfa301e0a486d95d000601b80197f38721fdda9d139293df0a83b58104edb1bb13000501b801a3bf6c82c522eccb20a1dd14f4ad0e000701b80195c102000501b80139f72097220bcb07001a01b801bb01000501b8010bcf29af09861dbebbb0a0cb11d8d6e9e0ad0885b38d94c305f2f2a3a08f02d79184b1c101cdf0cfb7a76bebe0bbb93182b7bdf71db4d4bee109e6f1bfcb08e4b7b699089fd1fad502f6e7e7b302dff0d3c701e0f1be85018b9fa2f946b090db2289b7f91398e1d30a86f08d04ef87ff02c487cf7cceb36c82c522f8cf20a1dd14fbc90cfdcd06b9f90396cd01e1a175ff3a8b2097220bcf0add0a890983038101e701a5694d372321150f0b070503011312b1010101b500350101000100
      (by decide) ⟨699, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0xfdd020503030201010627020191100404240c0110050fdb020300000fd91e00051c01b90213020501203f012c030b040803010e050200000fb31700050601af0100050601a3010005060193010005060191020100000f850700052101fb0208020103191204026c1d07090f2e020110050ef91600053101f30100050601ed0100050601e50100052501d10215080202130404062208090803020119180c0b0214050ecf020300000ecb2000050601c50100050601c30100050601b7020100000ead02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block4 (.nil))
      36 211 0x11a9021504010131181001020201010514111408010201140502000011a1021b01180b0c080d04090a0202191719011005119f02030000119502010000118502150e1914040e1c03150618190c0511830203000010fd5600050601ed0100050601e70100050601cd0100050601c50100050601bb0100050601b90100050601b10100050601a70100051e01a30215020301014f0b041a180903010406021005020000109b02010000108b1f00050601eb020100000fe30201032b04032a050117020e1d03030e050fe102031c00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1373,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block5 (.nil))
      36 240 0x13dd02090c0318121e1441040106010c0502000013d71600051f01cb0213040b0f17170215021813060d0c0e0513c70203000013b91a00050601a101000506019502010000138f0700050601ff0100050601dd0100050601c30100050601bf0100050601b50100050601af0201000012a5021601060e0616020b0d13020201181d110201120512a30203000012970201000011fb020208020101010119081e0901750201111d021603140511f94300051d01df021a1602180e0a0a0e160211070401030d0301120511dd0203000011cf021a051d17051411120d160f0a01010e0502000011b502013600450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1373,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xfdd021f0b09181302013101020e010402010110050fdb020300000fd91d00051e01b9020c14120a1e0b0732070401030501010110050200000fb31900050601b10100050601a3010005060193010005060191020100000f850700052301fb02110404020c0d0c0a2d02010101182b02030112050ef91800052f01f30100050601ed0100050601e50100052301d102080c0806250513180203181803010c07010112050ecf1800051f01cb0100051f01c7021b012b2e050126070301041103010e050ec5020300000ec31a00050601b7020100000ead02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1373,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block7 (.nil))
      36 226 0x11a90203033711011d011811060a0d01020e0502000011a1021003170e17111e010107080930010e05119f020300001195020100001185020304060125060302187830060a050202100511830203000010fd5200050601ed0100050601e70100050601cd0100050601c70100050601bb0100050601b90100050601b10100050601a70100053101a502061e240204270202131b03190c0510a3026b060601181818130203040f051701090e021205040000109b02010000108b3200050601eb020100000fe30206071804130116170927160203010e050fe102031c00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1373,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block8 (.nil))
      36 289 0x13dd020a0702100d2e1801010c0b011809010c0214000601fc0113d70200052101cb0203020101171906125e0f201704090c04100513c70203000013b91c00050601a101000506019502010000138f0700050601ff0100050601df0100051d01c502251c170406011404150219010c0512c31200051f01bf010005060105019a0112b1020908402e25070107080512af0203000012a70201820d230e0c053706060d0a0512a502061002240a022b02020118110709010704010102140512a30205000012970201000011fb020a1a1609110d04062a04030215020e0511f95d00051901e1020f032f0b0e1501010f06041809100e0511dd0203000011cf0206010c010919260405011108180904040701120502000011b502013600450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2095 0xfad02000dad2b870986149fb48999950999f4e1a2db06dfe6d8b3870388d1cb8bc901ebcac6d3df7bb39ef581388bd3efaf21d3e5c2e90b9bf796a30a86d485e109bd9eebbf03acf1accb0394b4f9950281aab4ad018ad1b1ab5a00050b8901e1f3df03000801da0105a0a2e904000501da018ecbcb78bd872894ad208fd7188c9b0f000701d701b8cd02000901d701210dad03001a01d701ac010200000b0e04132a20041c140510040c00000028011f062307180c1f05060d05010e24000b0cac01b92b93098614b1cd93d68109a297b7beaf06e5ef86c7ab038bb2bd94e501ed9ea4d9a37ca2939cbd38be88deb321f2859f850ba681dfd70a8fd8ba9d09c5e1a28303aff2e8df0397a0b68101f4ad86e775e590f754000501b201f493a103001201b201cbdf5aef9b28b8b918a1ef0b000701b201bbd902000b01b201b901001a01b2019d010100000f9b02000dbb2b95098614b4d1aae09309a3c7f0c2fd06e6f0b8f5b1038beda5c0ff01edc1c9da997cb4d1a38738c6bc9bc921f78ac3df0ba7d8ebf50a919998a709c79780b903b0b3888d0397dd809301f4d1b3a575f6d3d540d9978322f9abf366001101ac018fe18d5aef9b28bebb18a5bd0c000701ac01bc9b02000901ac01200dbb03001a01ac019a01000501ac018f02000dc52b9f098609aaba8dda8306ebf7b4dbcf038e93af9e8101eef282dee77d9187c3f938f0bdcdb72290a4fba10bb08ca98b0a98dceed909cea3d8c703b2f4a4f3039a8bf2ed01f68791db76cea1ab52000501ac0193a702001209c30190cbf35aef9b28dcc518b7c30c000701ac01bee502000b01ac01c501001a01ac018e010200000f8502000dcd2ba7098609affbf1ecbb06effcfe93e7038ffed0cee901efff96e2bf7ddaffdea139928bc28f22a4ba8e890bb6e8da830a9edfe78109d3fad29f03b4f5a2ab039bfe9bb501f798c3d37794aca358000501a901a889d503001201a901a1ab5aef9b28f4cd18c5fb0b000701a901c0ed02000b01a901cd01001901a9010f8402000605a501d32bad098609b48d9cfaa506f381959df90391af89d3b701f0e985e5a17e92b9f1ff39aba5f9d122b3c9fc970bbbedfedd0aa3a2819f09d89bedc103b6b680b5039db3f9eb01f885c98d77c8f4bd4e000501a901b7d3cb03001101a90191e1b55aef9b2986d318d0e50c000701a901c2b302000b01a901d301001a01a901fd0100050ad4010dd92bb3098609b89ec8888f06f685aca88b0392dfc2d88501f1d2f4e8837ec9f485dd39c4c0b19322c2d9eaa50bc0f3a3b70aa7e49bbd09dcbd88e303b7f6debf039ee9d8a101f8f2cec777fdbcd74f000501ac01c79dc103001201ac01a1bf5aef9b2998d918dbcf0b000701ac01c3f902000b01ac01d901001a01ac01f501000505c501ef02000ddf2bb9098609bcaff395f906f989c3b29d03948ffbdcd301f2bce3eae57f81ae99bb39dddae8d522d1e9d8b30bc5f8c8910aaca6b5db09e0dea48503b9b7bcc903a09fb6d701f9dfd48178b284f140d9978323d6e7b75a001101a70192e1c95aef9b29aadf18e6b90c000701a701c5bf02000901a7011f0ddf03001a01a701ee01000505c001db02000df12bcb098607829688d0d30398a1a6eabd01f4fab0f38b0180a7dcd4d53aa9aa8f9b22ff99a2dd0bd588b69f0ab9ed84b509edc1f5eb03bdf9d6e703a4c0d1f901fca6e4af79cfddbf4d000501a40185c59903001201a401a1e75aef9b29e0f11986f70b000701a401ca9102000b01a401f101001a01a401da01000505bd010df72bd1098607859a9fdae50399d1dfef8b01f5e49ff5ed0180df96e8b33ac2c4c6dd238ea990eb0bda8ddaf90abeaf9ed309f1e3918d03bfbab4f103a5f6b0af01fd93e9e97a84a5d94a0005049601958f8f03001101ce0194e1f15aef9b29f2f71991e10c000701ce01cbd702000b01ce01f701001a01ce01d30101000007120f4c03021915011703010c000000170728020606121102180417021107011026000a06a0010dfb2bd5098607879d84b6f1039ac7b0c7bf01f6aae9f7d901818492f5c73ad3abc1892398b3da9f0bddbbf3b50ac1b0dae709f4cecdf903c0baf3cd03a6efc4d341000601a701a7ab9503001a01a7018ccd5aef9b29fefb1998fd0b000701a701ccdb02000b01a701fb01001a01a701cf010100000ecd02000dfd2bd7098607889eb6e4f7039b8298f3d901f6ce8ef8cf018196d0fc913adbdefe9f239db8fef90bdf92ffd30ac2f1b8f109f684acaf03c0fb92fb03a7ac8ee501c28bc5897ab8edf340d997831db4968d5b001101a10195a1fb5aef9b2a84fd199ccb0cfdcd06b6ab03cd9d15000a01a4010dfd02001a01a401cc010200000ec102000e892be30986039de38afcf501f8a1ecfe93018285c5a3cd3b8e93eda323bbd8db950be99dc9870acbf5edad09fec6e2f303c3fccf8f03aa97cbd101ffdafa977ba1fea740d9978324c3ecf111d2c0bb59000d019b0196a28f6bc68f2aa989090007019b01c5b102000f019b011e0e8903001a019b01c001020000000e932bed098601f9d2a682e10182e1fbc4bf3bb8959f9123d4f392d70bf1d1869d0ad3b9c3df0a85d3bb8103c6bdebf503acc6beab01c2e3d2e97bf9cbfd40f6c6a3480005018f01dac1db03000d018f01978cf56bc68f2ac793090007018f01cdcb02000f018f011d0e9303001a018f01b5010005018f010e9f2bf909863beaca8e9523f392eef30bfbdbcfd10adcbdf89b0a8e95f1c503c9bfa88903afb1fb9701c488eccd7ce2dcb141adceef1db4968d11e9c487099f83a50499decb02c2d2ad01988d896bc68f2aeb9f208fd713a3810bd7b706b6ab02f5e501e0a375bd35b320851b0e9f0ad70a890983038101e701a5694d372321150f0b07050301130ea90101018c00390101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block10 (.nil))
      26 2322 0xcc72aa109861fdd9e90a1a91384def093ff08d3ce84b7d106ac9fd086d502f19a81bd9b01ddc2e7a4dd7484c2a5c334df92bfcd1fd2d7f2fb0ac69da6a909b9eec7e308f4ea9bfd0393a4eda102fca3b3ff01f1fcc1c758000a01b901d4e78303000901b9019eb3a503000601b9018aa171a4d525e1c7208fd716d4910e000801b901b501000601b901e32085220cc706001a01b901c701000601b901c92aa309861fe2a58c87c71387e3879e9108d4febdbc9f06ada182b4db02f1d4e9e9b501dde68ca5d3749780ac8d34e7c5fce31fd7dd97d50ac7f4b2c709bbafa5ed08f69ffab30393e58ccf02fcdffe9101f2a387c956000a01b901dad2cd03000901b9019f9e8b03000601b9019fcf71b6db25e7c9208fd716d7df0e000701b901b7fb02000501b9013eed2085220cc907001a01b901c30100050af1010ccd2aa709861fecb383d483138debb5b2b508d7dfafc5bb06afa3e790e702f2cabac1e901deacd6a7bf74bbfcb9a134f8acf78f1fe1e7e1890acba2cb8309beb0e28108f98bb79f0394e5cbab02fdd992b501f2f093cd57000a01d401e6a9e103000901d401a0f3d703000501d40186caab71dae725f3cd208fd716defb0f000701d401b98702000601d401812085220ccd06001a01d401bd0101000011021d3f0405120e0b0202010a07040415000807ec0110b302000cd32aad09861ffbc7f786dd1396f7fad0eb08dbf0dad3a506b2a7fe9af902f3faf3c6b701df96c5aaa174f3b6ccff3591c7aed11ff0f7cf970ad0a7efdd09c2f2fc9f08fdacd2c10396a6a9b502ff8ef0eb01f3e3e5d35b000a01b901f7ecbf03000901b901a3b48903000601b9018ab57290f92685d3208fd716e9e50e000701b901bad902000601b9019f2085220cd306001a01b901b20100050ef5010cd52aaf09862080cef2ecfb1399fc91dafd08dda193d7f306b3a9b0c8ff02f4b5dbf2d101dfb9eaab977585f4d3c93599faebe71ff5fcf3f10ad1fefbfb09c4b3daa908fee2b0f70396e6c8e302ffcbbafd01f48aabd557000a0acc01fdd88903000901bd01a49eef03000601bd019fe372a2ff268bd5208fd716edb30e000701bd01bb9f02000601bd01a92085220cd506001a01bd01af010008039201000cdb2ab50986208fe3e69fd513a388d6f9b308e1b2bee5dd06b6adc7d39102f5e694f79f01e0a3d9adf975bdaee7a735b395a3a920858ce1ff0ad784a0d509c8f5f4c7098383cc990398a7a6ed03818199b301f4fdfddb58000a01d5018f9ae703000901d501a6dfa103000501d50187dfed72d991269ddb208fd716f89d0f000701d501bcf102000601d501c72085220cdb06001a01d501a5010100000e25050922050c2402170a0000000107051305213f1206190a1e000b039a01e52abf098613b29dcaac8d08e8a4dbfce306bbb4c3b9af02f88c9ed4a101e1d492b2c77699e5889935dd96d597209ea799c10adfb7ddeb09d0b9caf9098a90a4a7039ae8c3d30383b08c8d01f6bedbe550000907ba0125acb4d904000901b901aaf59f03000501b90188cad373b3af26bbe5208fd7178aa30f000701b901bfcf02000501b9013ff92085210ce507001901b90110950101040007068001f702000cf92ad3098613d0c7b191c108f68996aaef06c5c2bb85eb02fcd8b28ea501e4b584bbe377d2d1c9fd36b199b8f320d0dc88c50af09ed89709dfc0f7dd0998a9d4c3039feafd9f03888df1c101f9c097f971b4b9b758000501e001d2dbe303000901e001b3a19b03000601e001a09f74e7eb26f7f9208fd717aeaf0e000701e001c58b02000601e001dd2085210cf906001a01e001f6010200000405181218060f04161a0203090208061000000016010401011912011a03170118181603102a000a08ca010cff2ad9098613d9d3f6aff708fa9ac1b8d906c8c6d28ffd02fe88eb92f301e59ef3bec5788a8bdddb36cab3f0b520dfebf6d30af5a3fcf109e48391fb099ccaefe503a1abdba90389c3cff701fab3e9ff71e981d155000501b201e39ec503000901b201b5e102000605d7018ae0a9759dfd2789ff208fd717b9990f000701b201c6dd02000501b20140fb2085210cff07001a01b201ed01010000000d832add098613dfdca4c49b08fcfbb3c1f506cac9b6ec8902fefebbeba701e5e5bdc0b178af87eaef36db9aeae120e9f6c0870af8d295ad09e784ce8f099fb6acd103a2ac9a85038abce49b01fb80f683728c878d5b000501b501eea0b103000901b501b7b79903000601b5018b8575c289279683208fd717c0b50e000701b501c7e902000601b5018f2085210d8306001a01b501e7010100000fe502000d852adf098613e2e0bbcead08feabecc6c306cbcae99a8f02ffb9a497c101e688e2c1a778c1c5f1b936e3cea7f720eefbe4e10afaa9a1cb09e8c5ac9909a0ec8b8703a2ecb9b3038af9aead01fba7bc85729dc9eb40d9978323f3e1a766000901ba01b8a1ff03000501ba018ba0b375d48f279c85208fd717c4830f000701ba01c8af02000501ba0141992085210d8507001a01ba01e401000902f001c302000d9d2af70986148792d0c885098ef198fdeb06d7dbc5c2d70384fb88a9f901e9b09eccaf7a9faec0b137c8b885ff21abbb9d990b8ebeb4b309face959109b1f0f88f03a8efb1db0390d0a88501fef6849d54000a01b601b5ecaf03000901b60199fd9903000601b601a0db77acd727e49d208fd717efab0e000701b601b4bd02000b01b6019d01001a01b601c2010200000fbd02000da12afb0986148d9afedca90991d28b878706d9deaa9ee30385f0d982ad01e9f6e8ce9b7ac4aacdc537d99f80ab21b5c5e6cd0b91ecccef09fdcfd1a509b4dcb4fb03a9eff0b70391c9bca901ffc390a15a000a01ba01c0ee9b03000901ba019bc6cd03000601ba01cbb777d0e327f0a1208fd717f6c70e000701ba01b5c102000b01ba01a101001a01ba01bc01020000010700810fbb02000da32afd098614909f95e6bb099382c48bd506dadfdccce90386abc1aec701ea9a8dcf917ad6e8d48f37e1d2bdc121bacb8ba70b93c3d98d09ff90afaf09b69293b103aab08fe503928686bb01ffe9d6a3018ad1b1ab40d9978324c6af9111d2c0bb099f83a5059caba702c2d2ad018de0e577e2e927f6a3208fd717fa950cfdcd06b6ab03b68301e0a375bd35b32085210da30ad70a890983038101e701a5694d372321150f0b07050301130fba010201bd00310101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block11 (.nil))
      26 1990 0x1b191a120b0e04112d0204060c000000030f0101030c23021d13080d031701191021000e0fcb010bfb29d509861e9d95aff4b51291c08392d3089f9d8d88bd0685ead6b0f102dfdf84adbf01d385e981d96ec68cabc7329feeab891e938f809f0a86afd5b50980d2d0e708bef097f903809bc5cd02eaa5b2d301e6c3dcfb68e4cd9540d9978322f6ef8763000801cd0104fed98102c2d2ad7fdecd6bf6f123fcfb208fd715cafd17000701ce01a2d102000501ce013be72085220bfb07001a01ce01db0101000018350c081449036004080c010c12000b039e018729e109861ebbbf96d9e912a3d98dcfbf08a7bfe3a491068bf384c59502e2bff6b6db01d4d9c7879d6fb580d38332d2a39a8d1eb1aedcbb0a90ba9ee90989d785a308c7b2cebd03839d81e102ed90efbf01e8ab818769cdddc95a000501b80199f4c303000901b80183d9e503000501b80180dee16ce39524a187208fd715e0d10f000701b801a5f502000601b801a32085220c8706001a01b801c1010006039e018d29e709861ecad48a8cc312ace5d2edf508abd18eb1fb068ef79bcfa702e3f0afbba901d5c3b689ff6fecbae6e132ebbdd1cf1ec0becac90a95bfc3c3098e999fc108cbd3e9df0384dddfeb02eec6cdf501e99ed38d6a82a5e35a000501e601abb7a103000901e601869a9703000601e6019eeb6d99a724b38d208fd715ebbb0e000701e601a7c702000601e601c12085220c8d06001a01e601b501010000300206090828020202010101320a030701021200000002280403191303010727030c0b020e2a000b08fa019129eb09861ed4e281d8ff12b2ee81829908aeb280bb970690fa80abb302e4e68093dd01d68a808beb7091b6f3f532fca4cbfb1ecac993fd0a98eddbff09919adbd508cebfa6cb0385de9ec702efbfe29901e9ebdf916aa5ab9f5a000501b801b78eb503000901b80187efe303000501b80181c9c76dbdb324bf91208fd715f2d70f000701b801a8d302000601b801d52085220c9106001a01b801ad01000601b8019729f109861ee3f6f58bd912bbfac6a0cf08b2c3abc9810693fe97b5c502e696b998ab01d6f3ef8ecd70c8f187d33395bf83bd1ed9d9828b0a9df380d90995dcf5f308d2e0c1ed03879efcd102f0f5c0cf01eadfb1976ad9f3b95a000501b801c8d19303000901b8018ab09503000601b80189d16df3c524d197208fd715fdc10e000701b801aaa502000501b8013cf32085220c9707001a01b801a101000601b8019f29f909861ef892e4a4d112c88ba2c99708b8858fdbb9069883e0eddd02e881dac99301d8818392a57192e9a1fb33b78cf8951eedee94f30aa4cfb1d1099bdfee9b08d8b7bbc503899ffa8902f2e7e99701ebf9c99f6b9ffeb15a000501b801dfffbb03000901b8018ddbad03000501b80182df896ebbdd24e99f208fd7168bf90f000701b801acbd02000601b8019b2085220c9f06001a01b8019101000507f1010ca329fd09861f82a0dbf18d12ce93d0ddbb08bae681e4d5069a86c5c9e902e8f7aba1c701d8c7cd949171b7e5af8f33c7f3f2c11ef7f8dea70aa7fdca8d099ee1aaaf08dba2f8b1038aa0b8e502f3e0fdbb01ecc6d5a36bc383ed40d9978323ebd6cf63000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001901bb01118902000504d201fb02000cab2a8509861f96bccb8a8512daa4ad868308c0a7e5f78d069e8c8f828102eae2ccd2af01d9d4e197e97281ddc9b733e9c1e7991f8c8df18f0aaed9fb8509a4e4a2d708e0f9f289038ca1b69d02f5d3a68301ede0edab6c898ee55e000501bb018384f703000901bb0192dc9103000501bb0183df9d6fa881258dab208fd716a1cd0f000701bb01afe102000601bb01d72085220cab06001a01bb01fa0102000010f302000caf2a8909861fa0cac2d6c112e0acdb9aa708c388d880a906a08ef3de8d02ebd89daae301da9bab99d572a6d9d6cb33faa8e1c51f9698bac30ab28893c109a7e5deeb08e3e5aef5038da1f4f902f6ccbaa701eeadf9af6cac94a164000501dc018edc8b03000901dc0194b1dd03000501dc018489f96fcc8d2599af208fd716a8e90f000701dc01b0ed02000501dc013deb2085220caf07001a01dc01f201020000040914291706012b140505010c000000460d05081830120630010a20000a03a6010cbd2a9709861fc3fba5a29312f5c9fce1a508ccdbe7a0cb06a798d4a0b702eef3f7e09901dc92aea08f73a88c84d134b5918ddf1fb9bdbbb90abde9e99309b2aaf1b108edddc3ef0390e3d0bb02f9f4c1a501f0bbe3bd6da6e7b35b000501e701b7cd9103000901e7019a9da703000601e7019fbb70cab725c3bd208fd716c28b0e000701e701b4d702000601e701b12085220cbd06001a01e701d901010000101a0a0d010f04050f2104090b12000512010502011d0e2213050f061b0e0a010e0f000701c401010700810000000cc12a9b09861fce899ceecf12fbd2aaf5c908cfbcd9a9e706a99bb8fcc302efe9c8b8cd01dcd8f8a1fb73cd8891e534c5f8888b1fc3c884ed0ac19881cf09b5acadc508f0c980db0391e48f9702faedd5c901f188efc1018ad1b1ab40d9978324c3a4a511d2c0bb099f83a5059bf2f302c2d2ad0185ca9770eec325cfc1208fd716c9a70cfdcd06b6ab03b5e301e0a375bd3ec52085220cc10ad70a890983038101e701a5694d372321150f0b070503011310d1010101bd002b0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block12 (.nil))
      21 2044 0xbad298709861cd885d3e1a3119b9cff87950ca5dded858f07e9bbdcd4db05deb4aaad8702cde99ef1c901c8a5c5dddf68f598ab812fd896d9af1ccec0e8e909c4eaf8a308c5f5fbe10887c0b5bf02ecd1fecb02d7eae79501dae4b2ad5e000501d70144e294d121938bc112e0cbb909e9b9e704de93f714000501d7019dcb6bc68f2292ad208fd714be9b0e000701d7018da702000601d701e11e9b230bad06001a01d7019f0101000044041413080c3d1205030c05050113000804f801138f02000bb3298d09861ce79ac793fd11a4a9c4a5cb0cac9dd5ad9107edcd87e2c505e1b8c1b79902cf99d7f69701c98fb4e0c169acd2bedf2ff1b190f11cddd0d6f709c9f09cfd08cab895ff088be1d0e102ee92dcd502d9a0c5cb01dbd884b361000601be0186c18f21a4ce9f12eac0a709eed2b904e0d4a902c2d2ad79ddd56bc68f22a4b3208fd714c98526000701be018ef902000501be0138ff2085230bb307001901be01138e01020000000bbf299909861d85c4adf9b111b6c2cee2b70cb99da5fd9507f5efddfe9905e7c0efcbbd02d1fac9ffb301cae392e6856a9bc6e69b30a3e5fff51cfbf0b39309d3fae6b108d3bccabb0894a487a502f19498e902dc8c82b701ddbfa8bf64000501bf0145cf9a8b21c7d3db12feaa8309f983dd04e5d58d02c2d2ad7adde96bc68f22c8bf208fd714ded927000701bf01929d02000601bf01bb2085230bbf06001a01bf01ed0100080bc30112d302000bc929a309861d9ee798f8c711c5d7c2959107fce1fb959f05ecc7ebb1db02d4a0d3dcb501cc93cbead36af7fd878d30cde7b1e31d958aead509dcaea3c708db80a0ed089bb0dfb302f3d5b5cf02debaf59101df8086c95b000601f4018be49d21e4edcd138eece50a81d7bb04e9eb8b13000501f401c8cf6bc68f22e6c9208fd714f0df0e000701f40194fb02000601f401ed2085220bc906001a01f401d20102000011111a111f171403270207030c0000001b101d18080e020e0a2a061921000801f80107010101051317181204033c09040e0f000b01e201cb29a509861da3ee94dee511c8dbd99fa307fe92b499ed05edc99ddfe102d4dbbc88cf01ccb6f0ebc96b8abb8dd730d69aeef91d9a908faf09de85afe508dcc0fef7089ce6bde902f495d4fd02def7bfa301dfa6cccb56000601e20197f38721ead997139293df0a83b58104ead5f102c2d2ad7bddfd6bc68f22eccb208fd714f4ad26000701e20195c102000501e20139f72085220bcb07001a01e201cd010100001e06120c07131d04011818040907040110000000040114011a300115230b01050c26000b04f601cf29a909861dadfc8caba111cee487b3c70880f3a6a38905efcc82bbed02d5d18ce18301ccfdbaedb56bafb79aeb30e781e9a51da49ad8e309e1b3c8a108dfc2bb8b089fd1fad502f59693d902dff0d3c701dff3d8cf56000601bb01b090db21f6b0ab1398e1d30a86f08d04ecabbd13000501bb0188d96bc68f22f8cf208fd714fbc90e000701bb0196cd02000601bb018b2085220bcf06001a01bb01c30101000012bf02000bd129ab09861db3838891bf11d1e89ebdd90882a3dfa7d705f0cdb4e9f302d68bf58d9d01cda0dfeeab6bc1f5a1b530efb5a6bb1da99ffdbd09e38ad4bf08e183999508a187d98b02f5d6b38702e0ad9dd901e09a9ed160000601d701bc9fc521fc9bf5139c88cd0a88cdd304ed96a313000501d7019e876bc68f22fed1208fd714ff970e000701d701979302000601d701952085220bd106001a01d701be010200003e0505160215032b04011502011d070701010301141a000701e50112b502000bd529af09861dbd90ffddfb11d7f0ccd1fd088584d1b0f305f2d099c5ff02d781c5e5d101cde7a9f0976be6f1aec931809ca0e71db3aac6f109e6b8ecfb08e484d5a908a3f395f702f6d6f1e302e1a6b1fd01e0e7aad55b000601e401d4bd992287f38913a2d6c10a8c88df04eeebef02c2d2ad7cc8e36bc68f238ad5208fd71586b326000701e401989f02000601e401a92085220bd506001a01e401b4010200001202180a211c0116022508040c000000030102021404031219561a070315270309011228000a04b2010bdb29b509861dcca5f390d511e0fd91f0b3088995fcbedd05f5d4b0d09102d8b1feea9f01ced198f2f96c9eabc2a73199b6d8a91dc2bab4ff09ebbe91d508e8c6efc708a894b19902f897cfed02e2dc90b301e1dafcdb57000501b80146f8e9d72299b5e713accbaf0c000501b801f1aca102c2d2ad7d88ed6bc68f239cdb208fd715919d16000701b80199f102000501b8013ac72085220bdb07001a01b801a501000502f3010be729c109861deacfd9f68911f3969cad9f0891b8d2dab105fbdcdee4b502db92f0f3bb01d0a4f6f8bd6d8d9fe9e331cbebc7ad1de0da919b09f5c8db8908f1cba48308b0d6e7dd02fb998c8102e5c7cd9f01e3c2a0e7018ad1b1ab47c1c2d322bcbba364000901bb01f6ad8502c2d2ad7e89816bc68f23c0e7208fd715a6f116000701bb019d9502000601bb01832085220be706001901bb0112890101000001070081000bf329cd09861e88f9c0dbbd1285afa6ea8b0899dba8f6850681e58cf8d902ddf3e2fcd701d1f8d4fe816dfc94919f31fea0b6b11dfef9edb709ffd3a4bd08facfd8bf08b9999ea102fe9ac89502e8b38a8b01e5a9c4f3689ec29d40d9978322dfc0df11d2c0bb099f83a504fbade902c2d2ad7f89956bc68f23e4f3208fd715bcc50cfdcd06b6ab03a0b901e0a375bd3bbf2085220bf30ad70a890983038101e701a5694d372321150f0b070503011311ed010101bf00290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xfc502080d041b1723090203180f070e040102020412050fc31900051d01bf0100051d01bd021305010b2a291a01170104150c050fbb020300000faf1800051a019f02280c11341b130908010401070c050200000f9d150005060191020100000f870700050601ff0100050601f70100050601f10100050601dd0100050601d50100051e01d102242c042108010d0d041803050d02010110050200000ecf1900050601c10100050601b7020100000eab02010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block14 (.nil))
      36 262 0x11af021809222e06010a2406090a020c0502000011a316000506019302010000118b0700050601fd0100050601f50100054901db0203010e0a45030e1d0505070b0e000701ad0110d5020b010d0219172f012b050a0305061100053f01d3020203030f0a1c1415032e0e0108010102100504000010c91900050601c70100050601bf0100052101b5023c271a0401012e010101031003010101100510b30203000010b11c00050601a70201000010970209010e073316022f010c010202050102101900052f01f902111f13150e03080402151b0104150e050ff7020300000fef02372909081f17010a0304040201010e050200000fe9020100000fe702013800450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block15 (.nil))
      35 312 0x13df0200050601cb0100050601b50100050601a90100050601a30201000013910207020f1e04181102020201111f02130201011205138f1e00056c01f10100050601d50100054701d10218050616330603080403162e01040e0512cf020e0318011a0418172312050404060101100504000012c7021d071813042a0710110b03010d0c0e3c00053b01c10201000012b7021a0a30100f0506063002020d06020e0512b50203000012a9021d060112040204350806191804050404040101021405020000128b0201000011f102040e19044918111505060a0511ef5100054e01df02390a18051601012f01182c0101010101100511dd021d06111f010f0904050804021916020c010a0101140504000011c5020c0205070e0a1818111f1205010908050201120511c30203000011b902015100450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1367,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block13 (.nil))
      23 2002 0xadd28b709861b8deefbe7f310a1f5e3f1c50bcf8afe9a9f07b2a9f39cab05b5fccbfb9703efd8ffb3b502bbb8d189b902a9b5b2ebd301bda1fdb8ef018798a2dfbd6391e6a3f13f8ba9e8a52d888bcabf1b84edacd90981cf8ef30889d8c8d107cedaf4cf02d8c8989b02c4f3d1c501cedec1dd018b9fa2f944f4eb9f1fa9bcb112e5d7b709ec8fa905f491e302d7d5d172c79b6c82c560e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16ee335d11e9b280add01b9001a01cd01ad01000601cd01e528bf09861ba28aeb80eb10ae86c09a8d0bd7e089a4f707b7ebd7aee305ba8295b3af03f2cad8b6fd02bda3f2baa102ab939bbacb01beaf91bcc763dbdebe992da9d9bf971b9982bfc10988abbfeb088fdbc0f907d4b1eea702dac995d302c6e5fa8d01cff8d9e5018c878fe145a89df71fc0ead912f3d9cf09f3bb9105f8c5db02d9d5f9739cd36cd38d61adaf20b9e5208fd713bca308eced06b6ab02f9cf01a0000501c70135f91e9b260ae507001901c701158d02000506a8010af728d109861bcfc9c598f910c9ac8ff5af0beb9fc29cfd07c49fd8d8a105c38edad1e503f98ac0deff02c1b59dc88b01c0ecdec4ed65828cf9b32df5a8e5dd1bc6b289eb0997bbadf9089da28fd307e195c08d02df8baff102cb8795af01d2d3cff7018df0e4cb469beffd1ff5b2f313939ec50a83fddb0682bac902de96d374dcf16e88af62cfe520eff7208fd713dce108fbcf06b6ab02fec5019b000501c60136d31e9b250af707001a01c601cb0101000014a902000b8128db09861be8ecb0988f10d8c183a8890bf689f08aab07cb91f5efa705c895d6b88303fcd8d083b902c3dba7a58d01c29d97c9bb65dec39aa52e9faa97cb1bdfccc1ad099feeeb8f08a4e5e68507e8a2989b02e1ccccd702cdb6888901d494ae8160b7e6af42d7ceb52092cce51297f2bd09c3afe304cbe6b302c2d2ad75c7d763aa83218e81208fd713eee70983e906b6ab0381a301e0a36ee337851e9b240b8101ac001901c50114a8010200000107008113fb02000b8f28e909861c8c9d92e3e110eddea4ef870c859ee3bd8507d4e5858fc905cf9fb6faad02c6f781dac301c4949acff566dff5c8ab2eda92c3e51c82f1c2a309abd0c0e108afaaf8cb07f29aad9502e58ea89902d0de8f8701d6a2988f6b000601d601b6888520bbbdeb13bda58d09cfbecd04d1d1fd02cfee9576dd996ffa8721b88f208fd71488890cfdcd06d88303858d01e9bb75bd37cb1e9b230b8f3b001a01d601fa0102000005040118111a05240b01131a03010e14000a0984010b9328ed09861c96ab8ab09d10f3e6d383ab0c89c9a982b107d7c5f798e505d1a29bd6b902c7ecd2b2f701c4dae4d1e16784f1d5bf2eeaf9be911c8cfc8bd709aefed99d08b2acb4df07f585ea8102e68ee6f502d1d7a3ab01d6efa4935d000601be01cfe1b120c794ff13c4a69909d2f9d904d3a7c902d0e7817787f56bc68f21c493208fd7148fa50cfdcd06dab703869901ea8f75bd37df1e9b230b933b001a01be01ed01000507bf010b9528ef09861c9bb28696bb10f6eaea8dbd0c8bdecbe58707d8f6b09db305d2a3ce84bf02c8a7badf9101c4fe89d2d76797afdc892ef3acfba71c9281b0b109b0d5e5bb08b3ed92e907f6bbc8b702e6cf86a302d293edbd01d795ea955d000601c101dcce8720cd80c913c7e6df09d4d79f04d492af02d1a3b7779da36bc68f21ca95208fd71492f30cfdcd06dbd10386df01eab975bd37e91e9b230b953b001a01c101e70101000013db02000b9928f309861ca5bffde2f710fcf398a1e10c908991aab307dbd7a2a6cf05d4a6b2e0cb02c99d8bb7c501c5c4d3d4c367bcabe99d2f8493f5d31c9c8bf9e509b483fdf708b6eecefd07f9a785a302e7cfc4ff02d38d81e101d7e2f69966000501c10147f6a7b320d8d7dd13cee7eb09d892ab04d5e7fb02d29ca377c7ff6bc68f21d699208fd7149a8f0cfdcd06de850387eb01eb8d75bd37fd1e9b230b993c001a01c101da01000501c101c902000b9f28f909861cb4d4f195d11185ffddc0970c96c8f9d2b507dfe8cdb4b905d7aac9eadd02cacdc4bc9301c6aec2d7a567f3e5fcfb2f9daead951cab9be7f309b989a2d108bbb0e99b07fdc8a0c502e990a38902d4c2e09701d8d6c89f60000501c101489cedb520ea9abb13d9a9bd09ddaafd04d8a8ad02d3d1c57888896bc68f21e89f208fd714a4f927000701c10189bd02000601c1019b1e9b230b9f06001a01c101c80102000013b102000ba7298109861cc8f0e0aec9119290b9e8df0c9f9e84dd8d07e5aab1c6f105dbb093a2f502ccb8e5ecfb01c7bbd6dafd68bdde97a32fbefca1ed1cbfb0fadb09bfe5d3c908c1b3e1c308839f9a9d02eb91a0c102d6b588df01d9f0e0a766000601be01bde8932181c8e312d6d6cb09e4a19504dbd3c502c2d2ad78ddc16bc68f2280a7208fd714b3b126000701be018bd502000601be01c31e9b230ba706001a01be01b001020000000bab298509861cd2fed7fb85119898e7fd830ca3c8caa2b907e88ba3d08d05ddb2f7ff8102cdaeb6c5af01c882a0dce968e2daa4b72fcfe39c991cc9bbc48f09c393ec8508c4b59dd708868ad78902ec91df9d02d7ae9d8301dabdecab018ad1b1ab44d685e7218d9ff712dda4bf09e7dca104dda99102c2d2ad79889d6bc68f228cab208fd714bacd0cfdcd06b6ab038ce101e0a375bd38d71e9b230bab0ad70a890983038101e701a5694d372321150f0b070503011313a5010101c1002b0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xfc5020e041b043b0804012405071103010101010112050fc31900052301bf0100052301bd02060b0401012d0418080b020317011813020412050fbb020300000faf1e000518019f02115c04141601010907090c000542010f9d020005060191020100000f870700050601ff0100050601f90100050601f10100050601dd0100050601d50100051801d10210051b641835010805020a050200000ecf1300050601c30100050601b7020100000eab02010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1367,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block18 (.nil))
      36 288 0x11b1020f0c01181601011606080b05080c18090f14000601f40111a302000506019502010000118d0700050601fd0100050601f50100054b01db020c11030610020c3b1921070501010101100502000010d502072c030e0b0d0405012a021706010e0510d302030c26200504060118170102070802020202120504000010cb4600050601c70100050601bf0100051f01b5020e0b490b0b01150b080801090f010e0510b31400052101b30201000010a90206130c0801044503300d030104010102100510a7020300001099023514020b0a023e10082c00053501f902110406012f01180707070201300b060810050ff7020300000fef0214051f0d23160101181301030a080105010112050200000fe9020100000fe702013e00450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1367,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block19 (.nil))
      35 326 0x13df0200050601cd0100050601b50100050601a90100050601a30201000013910212060a2519130430060506010103010101011205138f1e00052101f10100056001d7026a0d01420c0c02010219180a07060101100512d51600055e01d1021b0b0e1701100217060c0d1703170e0512cf0230081e04041b11060102070c02020e0504000012c702400b1817011917010202050c01033900063501c10201000012b702260f190719150305020906130005520112b50203000012a9021f171901101906191802040308080e05020000128d0201000011f10204011406161a0b0802020118181002030202120511ef3b00054801df0206050617022a0618111f160101010e0511dd021203010101141c0a09050b0d181802070d010101140504000011c5020b06042e03010118170e130820010e0511c30203000011b902014b00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block17 (.cons rankEight1155Head1289component_07Block16 (.cons rankEight1155Head1289component_07Block20 (.nil))))
      17 141 0x770019301001370010d010a0e080e2b04020b0e180a0b01031011000a72010f0b0501042b012a051801120602080c0102121300276a0115b10201000015910800050601cf0201000014ad0201000013ff02010101010118011815035f070c0419190c0d120513fd2400051501f102100274151722021202010a0513ef0203000013eb020118001f0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2227 0xfc702000da32af709861484f7e6b5cd098df0d1bba306d6fda291ef0384d09b93e101e996c3bf877a91f2cbd937c2a8b9d721a7e589810b8da1d8ab09f9c1deb909b69293b103a8c0ca9303928686bb01fed9f9a555000a01b301c6af9103000901b3019caba703000601b301919377e2e927f6a31ffdd117fa950e000701b301b68302000b01b301a301001a01b301c6010006089501ad2b81098614948497b1e30994defeffad06dc81b2bba10386f4ffd58f01eac699b3897aedf4f69737ec929eb921c0f1abef0b95d0b9a50a818197b709bd9eebbf03ab80b2bd0394b4f995028099eb8b018a83bfdd5500050add01e1f3df03000801b20105a0a2e904000501b2018dfbbd78bd872894ad1ffdd1188c9b0f000701af01b8cd02000901af01210dad03001a01af01b901000601af01b92b8d098614a69385ad97099cfd82b7b906e286acb9dd0389d4abbd9301ec9980bea57bdcaaf5fb389eaae49521df8088f30b9fd5add10a8a80c29b09c5e1a28303ae8096890397a0b68101f4ad86e775a2fab154000501af01f493a103001101af018efb895aef9b28b8b918a1ef0c000701af01bbd902000b01af01b901001a01af01a901010000000dbb2b8f098614a995c2acb5099eacd8abbb06e387968ee7038a8ef2e3e901ecbc91d5bf7beedecba138a6d9c58f21e482c3890ba1abc1830a8bc0b48109c79780b903aec091ab0397dd809301f4d1b3a575b4b3a340b4eac522f9abf363001201ac0190ab5aef9b28bebb18a5bd0b000701ac01bc9b02000901ac01200dbb03001a01ac01a7010100000f9b02000dc52b99098609a59b85efc506e88ba6b899038cb3d7a59701edebe7c9c17ccae0f5df38d0c3a9f121fd8ee5f70ba9daa1fd0a92ffecff09cea3d8c703b0fff9d5039a8bf2ed01f68791db768bcfdd58000501ac0193a78d03001101ac018ffad55aef9b28dcc518b7c30c000701ac01bee502000b01ac01c501001a01ac019a01000501ac019102000dcd2ba1098609aad9ddbfcd06ec8ecd8cc1038e9df4bfef01eef8aca6a97d94afcaf738f1feadd9229198cecf0bb0b2efc50a98ffb49709d3fad29f03b2ffe6dd039bfe9bb501f798c3d376d1b3a552000501ac01a889d503001101ac0190cfdd5aef9b28f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac0190010200000f8902000dd32ba7098609aee8df9bd306ef918a8bdf038fcdcab3f101efe1dfebf77dcbcacae9398b8ad0c722a09ffd910bb5b5a9db0a9dbf89c909d89bedc103b4bfd8c3039db3f9eb01f885c98d7785ddfb58000501a901b7d3cb03001201a9018fc35aef9b2986d318d0e50b000701a901c2b302000b01a901d301001a01a9018801000602d501d92bad098609b2f7e0f7d906f293c78afd0390fda0a7f301f0cb93b1c57e82e5cadb39a496f3b522afa7abd30bbab7e3f10aa1fedefb09dcbd88e303b5ffcaa9039ee9d8a101f8f2cec777ba88d14e000501ac01c79dc103001101ac0191cfa95aef9b2998d918dbcf0c000701ac01c3f902000b01ac01d901001901ac010f8102000502cf01fb02000ddf2bb3098609b786e2d3df06f596848a9b0392acf69bf501f1b4c6f7937eba80cacd39bda396a322beaeda950bbfba9e870aa6beb4ad09e0dea48503b7bfbc8f03a09fb6d701f9dfd48177eeb3a740b4eac523d6e7b75a001101a301928f8f5aef9b29aadf18e6b90c000701a301c5bf02000b03f401df01001a01a301fa01000509a9010df12bc5098606fe9dbb87f50396bbf7f7fb01f3f0e1c7fd7fdfd1caa33a88c7feed22ebc4e5db0bcec1ccc90ab3fdb4c309edc1f5eb03bbff91c103a4c0d1f901fca6e4af798bb3a949000502ce0185c59903001101a70193cec15aef9b29e0f11986f70c000701a701ca9102000b01a701f101001a01a701e501000505c401df02000df72bcb098607819ff887930397ebcdebfd01f4da958dcb018096ecca953aa1d4a1db22facc949d0bd3c486df0ab8bd89f509f1e3918d03bdbf83a703a5f6b0af440005049a0179bfddff040008049a011201a7018ea75aef9b29f2f71991e10cfdcd06b2dd03cbd714000a049d010df702001a01aa01de01000501aa01db02000dfb2bcf09860783a1cbb1a70398e0dcb9a901f5a0b7bbff0180bbd3f4e13ab2b1e3cf2384d188c90bd6f0adc30abbbcedc109f4cecdf903bebef9eb03a6efc4d301fddcc2e579e2cfe34d000501aa019fc0b303001201aa01b8eb6b89d929fefb08000701aa01b9f302001101aa01fb01001a01aa01da010005049701d902000dfd2bd109860784a2b586b103999ba3dfff01f5c3c8d3990180ce87ca873abae0c4c92389d3c2df0bd8c6c0f50abcfcdfa709f684acaf03befef58d03a7ac8ee501fe80efa379f488d540b4eac524a4d98555001101c90194ce8d6b89d92a84fd09000701c901bbc502000f01c9011f0dfd03001a01c901d801020000021807480f1f010b020903010c000000110d051306183018060a080512020e24000a03ea010e892bdd0986039bfacfc88301f796afdeb50181bcbdc9eb3aecf98aa523a7e29fe30be2cbb5a10ac5fc8a8b09fec6e2f303c1fed8d903aa97cbd101c19ebfcf7adcde8140b4eac548000501a401c8cbcd03000d01a40195cdd96b89d92aa98909000701a401c5b102001101a4018901001a01a401cb010100000ec102000e932be70986039e9fb489b101f8c685d2b7018298bff4a93b96e2ef8723c0eec2d10beafa969b0acdbbc3890a85d3bb8103c4bec18303acc6beab01c1f69bef7bb3fabb40d289a5510005019e01d0c8ad03000d019e0196b8836b89d92ac793090007019e01cdcb02000f019e011e0e9303001a019e01c0010200000eb502000e9f2bf3098601fa98ecddd3018386f5f48d3bc8fbb4e323defd9fd50bf4ff8ac70ad6baeded0a8e95f1c503c7bea4cf03afb1fb9701c39ad8eb7c9ccfe74188f2f91da3d3ab11dfc2a10999ead30497b0bd02c19d8b0197b7cf6b89d92aeb9f1ffdd11398970bd7b706b2dd02f49301dfa574fb35951ff31d0e9f0ad10a890983038101e701a5694d372321150f0b07050301130eb4010201a1003b0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block22 (.nil))
      25 1943 0xccd2aa109861fdac0ece5c513838da7d6c308d2eee3becd06abd9e2c7c102f0faa194ef01ddafe0d9a973fac4f7f734dacdf0d91fcffbc3cf0ac5a996c509b986c19708f98bb79f03938295dd02fdd992b501f1e7d9eb58000a01e901d1d3b703000901e9019df9d103000501e90185fedd71dae725f3cd1ffdd116defb0f000701e901b98702000601e901811ff3220ccd06001a01e901cb010100000b0504050f09182b030218150e07010201010101140000000f1b082212061502010e221105032b000c058501d32aa709861fe9cd9de1db138c94ded49d08d6fde59ad306aedc9fc6df02f2a9f788f101de99949ef774b1dff7e934f3da93c71fdf82f2910acaabd0db09bdc696c908fdacd2c10394c287c302ff8ef0eb01f2daeaf556000a01bd01e38ca903000901bd01a0b8cf03000601bd01bec37290f92685d31ffdd116e9e50e000701bd01bad902000601bd019f1ff3220cd306001a01bd01c101000a04ff01d52aa909861feed1ae8b8d138f979bd3bb08d8adbb8ed506afdd899be902f2e4beafc701debca5b69174c493cd8f34fc88f4c11fe485aca70acc81e48d09bf8688af08fee2b0f703958282e502ffcbbafd01f3819ba356000a01e701e8f4cf03000901e701a1a2f903000501e70186d3e572a2ff268bd51ffdd116edb30f000701e701bb9f02000601e701a91ff3220cd506001a01e701bd0101000004140612410403270804010f020213000609a401110502022d040311091102151a0d0c011011000b01e101db2aaf09861ffddddf87a313989ed2d19508dcbcbceadb06b2dfc69b8702f49494a3c901dfa5d8fbdf74fbaecd8135959597af1ff38cdae90ad1849ea309c3c5dde1098383cc990396c1f4cb03818199b301f3f4acad56000a098a01faadc103000901db01a3e1f703000601db0193cb72d991269ddb1ffdd116f89d0e000701db01bcf102000601db01c71ff3220cdb06001a01db01b30101000023010629091414121e021610000507ad010d0b3d0e15011a160e0603020c000d098a010ce52ab9098613a7ab83cdab08e3aaeaaee506b7e3d6c4b902f6b8f8e4f701e0d5aeefe175d7b0f7bf35befefc91208c98fdd70ad9b2ff9d09cb8596df098a90a4a7039981dcf50383b08c8d01f5b49e9351000907af012597b6ff04000901b601a7f5c903000501b60187fdf573b3af26bbe51ffdd1178aa30f000701b601bfcf02000501b6013ff91ff3210ce507001a01b601a301000507af01070081000cf92acd098613c5c3e5c5d708f187c5b6f906c1ebf7979d02fb82c1e7d301e3b4dad7e5778fb5ccbb3692d2c5d520beb1c3b30aea90c19109da8488db0998a9d4c3039e81adc903888df1c101f8b481df70f4ddf159000501b501d2dbe303000901b501b09ced03000501b50189d2c974e7eb26f7f91ffdd117aeaf0f000701b501c58b02000601b501dd1ff3210cf906001901b5011083020005049c01fb02000cff2ad3098613cecb9cc3b108f596c792ff06c4eeb496bb02fcb297dbd501e49e8e9db377c6d0ccad36abdee8c320cdb8f1f50aef92fba709dec3de8d099ccaefe5039fc19faf0389c3cff701f9a792e971a988c758000501b501e39ec503000901b501b2dbeb03000601b50192af759dfd2789ff1ffdd117b9990e000701b501c6dd02000501b50140fb1ff3210cff07001a01b501fa010200000ff502000d832ad7098613d4d096c1ed08f7f5f2fb8306c6f087c0cf02fda7a6a98101e4e4b0cbe777ebb7f6f936bcbcaab720d7bde6a10af2bfa28b09e1c3c1d9099fb6acd103a0c195f3038abce49b01f9f3f3c571cbfaab5e000501b201eea0b103000901b201b4b0bf03000601b201bcf375c2892796831ffdd117c0b50e000701b201c7e902000601b2018f1ff3210d8306001a01b201f401020000000d852ad9098613d7d2d3c18b08f9a5c8ef8506c7f0f195d902fde1edcfd701e587c1e38177fdebcc9f36c4eb8bb120dcc0a0b70af495b5bd09e383b3bf09a0ec8b8703a1819195038af9aead01fa9aa3f371ddb39d40b4eac523f3e1a763000901dd01b59ae903000501dd018ad29575d48f279c851ffdd117c4830f000701dd01c8af02000501dd0141991ff3210d8507001a01dd01f1010100000f0505302e010f0419021b010c0000000e01070b0f1818182f010c20000501db011001000b01db019d2af1098613fbf0afb7f30989e1cfdf9d06d3fae592d10383a0c59fdf01e8ad8ff9b979dad7cbe737a99c96e92198dddabf0b889f9e9509f582898709b1f0f88f03a780d8ad0390d0a88501fde6e89b50000a01db01b5ecaf03000901db01bf96e103000601db01d1ad77acd727e49d1ffdd117efab0e000701db01b4bd02000b01db019d01001a01db01cf010100000119181714011c051303090d0c0000000305150b280612350703040401010e24000a01ba010da12af509861481f5a9b6af098cc0fbc7a106d5fcb8bce5038495d3ed8b01e8f3b2a7ed79ffbef6b337b9f9d8dd21a2e2ceeb0b8bcbc4f909f881ecd309b4dcb4fb03a880cef10391c9bca901feb3c8f7018a83bfdd40b4eac524c0ee9b11c8cbcd0999ead3059bc6cd02c19d8b018cfbf177d0e327f0a11ffdd117f6c70cfdcd06b2dd03b5c101dfa574fb35951ff3210da10ad10a890983038101e701a5694d372321150f0b07050301130fc9010101b000290101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block23 (.nil))
      34 2716 0xbdb29af09861dbbd5caaea311d7809382950884d1c2e9db05f2aadbd68702d6f0c0f8c901cddd8daedf6be1c3fa8130fde4daaf1db1efcfe909e5fac5a308e3cceae108a894b19902f6c4a3cb02e2dc90b301e0dc95ad6692cfc35c000501ba01869ac103000901ba01eeccf702c19d8b7cc2cb6b89d9239cdb1ffdd115919d16000701ba0199f102000501ba013ac71ff3220bdb07001a01ba01b701010000129b02000be729bb09861dd9eeaca6cf11e98f80fdc9088cefc6a1e705f8afd5d4c302d9cfece0cd01cfaff4b9fb6ccff9f9e531affda08b1dcffeaced09efffb9cf08eccc95c508b0d6e7dd02f9c4879702e5c7cd9f01e2c2b7c166fba4ef64000501ba01a98ca503000901ba01f3caf302c19d8b7dc2976b89d923c0e71ffdd115a6f116000701ba019d9502000601ba01831ff3220be706001901ba01129a02000501ba01ff02000bf329c709861df8878e9efb11fb9deef8fd08958dc9d9f305feb4cfd2ff02dcaf98c8d101d182dbc5976dbeaff9c931e295e5e71dee8d89f109fa84adfb08f5cbc0a908b9999ea102fcc3eae302e8b38a8b01e4a8d9d567e3fa9b5e000501ba01cbfe8903000901ba01f8c8ef02c19d8b7ec1e36baed923e4f31ffdd115bcc516000701ba01a0b902000601ba01bf1ff3220bf306001a01ba01fe01000501ba01ed02000bfb29cf09861e8c97cfc4c31287a7e2f5f5089acca1a9fb0682b7f6a7a702de99b5e3a901d28fa0a1ff6e87fecee13283d0e9cf1e8296f2c90a80dcfbc308fbcb87c108bef097f902fec3d7eb02eaa5b2d301e5c29b8d68a9dde340b4eac522e39fa166000801ba0104fbf29702c19d8b7f96eb6bf6f123fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01ec010005069e01d302000c8729db09861eaab0b1bcef1299b6d0f1a908a2eaa4e2870688bcf0a5e302e0f8e1cbad01d3e287ad9b6ef6b4cec532b5e9afab1ea0a5cfcd0a8ae1efef0984cab2a508c7b2cebd0381c3bbb702ed90efbf01e7a8bda16992b38f5e000501b80186918503000901b80180f09303000601b80196b76ce39524a1871ffdd115e0d10e000701b801a5f502000601b801a31ff3220c8706001a01b801d201000607d9018d29e109861eb9bce2b98512a2be87ef8308a6f9a6be8d068bbfada58102e2a8b7bfaf01d4cbbaf2e96fadcfceb732cef5d2991eafacfe8f0a8fe4aa8509898a87d708cbd3e9df038383ad9d02eec6cdf501e89bceab69c6dde55a000501f00197c9f703000901f00183af9103000501f00180d69d6d99a724b38d1ffdd115ebbb0f000701f001a7c702000601f001c11ff3220c8d06001a01f001c50101000006180e0617012d0101012d0302030705020201010101160000001b081910160a0c050210250c0902012e00070dac010707a70100000c9129e509861ec3c5838be912a8c381edbf08a9d8d2a691068dc180cf9502e39dc68cdb01d591dda19d6fd2b6f98332dfd3948d1eb9b1f2bb0a9390d0e9098c89eba308cebfa6cb038483a3e102efbfe29901e8e8af8769e9cfc95d000501bb01a39ac303000901bb018583e503000601bb0180e16dbdb324bf911ffdd115f2d70e000701bb01a8d302000601bb01d51ff3220c9106001a01bb01bd0100050bd601b102000c9729eb09861ed2d1b487ff12b1cab8eb9908ade7d482970690c3bdceb302e4cd9c80dd01d5fb90e6eb7089d1f8f532f8dfb6fb1ec8b9a0fd0a98938aff0990c9c0d508d2e0c1ed0385c395c702f0f5c0cf01e9dbc0916a9dfa9f5e000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001a01bb01b001000501bb01a102000c9f29f309861ee6e1f5adc712bdd4ace89108b3a6abd29f0694c6e4a2db02e6b7b99bb501d787d5c3d370d3a0ce8d339a9abae31edcc389d50a9eebd8c70996c987ed08d8b7bbc50387c382cf02f2e7e99701eaf581c96ae3dde75e000501bb01cbf4cd03000901bb018aec8b03000601bb0195cf6ebbdd24e99f1ffdd1168bf90e000701bb01acbd02000601bb019b1ff3220c9f06001a01bb01a001020000119902000ca329f709861ef0ea9680ab12c3d9a6e6cd08b685d7baa30696c8b7ccef02e7acc7e8e101d7cdf7f28770f887f8d933aaf7fcd71ee6c7fe810aa297ffab0999c8ebb908dba2f8b10388c2f99302f3e0fdbb01ebc1e2a56b86cfcb64000501b801d7c59903000901b8018cc0df03000501b80182c0936edfe924f5a31ffdd11693950f000701b801adc902000601b801af1ff3220ca306001a01b8019801000605ec01ab29ff09861f84fad7a5f312cfe39ae3c508bbc4af8aab069acbdea19702e996e583b901d8dabcceef71c1d6cdf133ccb380bf1efad1e6d90aa8f0ccf3099fc8b2d108e0f9f289038ac2e69b02f5d3a68301ecdba3dd6bccb3935a000501bc01eee6b103000901bc018fea8703000601bc01959b6fa881258dab1ffdd116a1cd0e000701bc01afe102000601bc01d71ff3220cab06001a01bc018901000a01bc01af2a8309861f8f82f7f8d712d5e894e28108bea3daf2af069ccdb1cbab02ea8bf3d0e501d9a0defda371e6bdf8bd33dd90c2b31f84d6db850aac9cf3d709a2c8969d08e3e5aef5038bc2dcdf02f6ccbaa701eda884b96befa4f740b4eac523fab6fd62000901bc0191bedb03000501bc0183bfdf6fcc8d2599af1ffdd116a8e90f000701bc01b0ed02000501bc013deb1ff3220caf07001901bc0111810101000001070081000cbd2a9109861fb29fea9ab512eaf9bfdcd308c7f1b49ebd06a3d3959ef102eda5e6dfbf01db96d79fd972e7a7cdc73497d7e9891fa7e7f29f0ab7f7fbb509ad87b2e708edddc3ef038f82bbcd02f9f4c1a501efb4d6fb6ce9b39566000501bc01a3918703000901bc0197a78103000601bc01d4cd70cab725c3bd1ffdd116c28b0e000701bc01b4d702000601bc01b11ff3220cbd06001a01bc01e70101000010e102000cc12a9509861fbca88aed9912f0feb9db8f08cad0e086c106a5d4e8c98502ee9af5aceb01dbdcf9ce8d738c8ef89334a8b5aafd1fb1ece6cb0abba4a29909b08796b308f0c980db039082b29102faedd5c901f081b7d760000a01b901aee1d303000901b90198fbd503000501b90184ff9170eec325cfc11ffdd116c9a70f000701b901b5e302000601b901c51ff3220cc106001a01b901e0010005038d010cc72a9b09861fcbb4bbe9af12fa85f0d8e908cedfe1e2c706a8d7a5c8a302efcacba0ed01dcc6ad93db73c3a9f88534c1c1cdeb1fc0f4958d0ac0a6dcaf09b4c6ebe508f4ea9bfd0391c2a3f702fca3b3ff01f0f4c8e157000a01d401c09ac503000901d4019bbad303000601d401bef771a4d525e1c71ffdd116d4910e000801d401b501000601d401e31ff3220cc706001a01d401d501010000110718160a0704052f0b0403020203011016000701c10110d302000cc92a9d09861fd0b8cc92e112fd88add88708d08fb7d6c906a9d88f9dad02f08592c7c301dce9beaaf573d5ddcdab34c9f0aee51fc5f6cfa30ac1fcefe109b686ddcb08f69ffab30392829f9902fcdffe9101f19af98f018a83bfdd40b4eac524c682eb11c8cbcd0999ead3059ca4fd02c19d8b0185d49971b6db25e7c91ffdd116d7df0cfdcd06b2dd03b7fb01dfa574fb3eed1ff3220cc90ad10a890983038101e701a5694d372321150f0b070503011310d2010201ba003d0101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block24 (.nil))
      24 2371 0xc08071b1728070101151a03110401011011000701e90113fd02000b9528e909861c8bc58f85cd10eda9bc9cfb0c84f986b9a107d4cd848d9505cf8de9b4a902c6ef81af8701c48fb482d166ddb3d0cf2ed98099811c8299dbe709abb39ecd08af90dbef07f6bbc8b702e585c9a502d293edbd01d69cf8e361000501e80147b4a8a120bad88f13bce88909d4d79f04d1c3b902d1a3b776daa56b89d921ca951ffdd11492f30cfdcd06dbd10386df01eab974fb37e91e9b230b953c001a01e801fc0102000011020308080a17171a2f010d06010203100000000118051641070218030c060425000c0e80019928ed09861c95cdafd8b110f3aeb69bb70c89a194b89507d7acaff59905d18fbcdebd02c7e48ffcb301c4d5d6b18567829afb9b2ee9dddaf51c8c9ed09309aedfc5b108b290bfbb07f9a785a302e685bfe902d38d81e101d6e9d9bf5c000501be0143e980ad20c6a8db12bfc5f509d892ab04d3988d14000501be0184e96b89d921d6991ffdd1149a8f0e000701be0187eb02000501be0137fd1e9b230b9907001a01be01ef01010000000b9f28f309861ca4d9e0d4c710fcb5ed99910c8fdda9b6c307dbbbb1d19f05d491f9dddb02c993e5f0b501c5bf89f6d367b9b5fb8d2f82e9fde31c9ba5fed509b3e1ffc708b6d094ed07fdc8a0c502e7c5b1cf02d4c2e09701d7dceac963000601c5018daceb20d7e1cd12c9bae309ddaafd04d5d78b02c19d8b77c4cf6b89d921e89f1ffdd114a4f926000701c50189bd02000601c5019b1e9b230b9f06001a01c501dd01010300060df70113c502000ba728fb09861cb8eaa1fa8f1188bfe196890c98adc5b4ab07e0fa89a1a705d895a0b28302cafe838b8d01c6cbced3bb688384d0a52fa4a581cb1cafafe7ad09babacd8f08bccfdc8508839f9a9d02e9c59ed702d6b588df01d8f6ac8161000601c101bde89320ef82e512d6d6cb09e4a19504d980b313000501c10199d76b89d92280a71ffdd114b3b10e000701c1018bd502000601c101c31ff3230ba706001a01c101c40102000013b902000bab28ff09861cc2f2c2ccf3118ec4db94c50c9cd5d3b39f07e3d9b589ab05da96f3dc9702cbf391d8b901c791f181ef68a7ebfaf12fb582c3bf1cb9b4dbd909bde6f3f308bfcfbfd108868ad78902eac5959b02d7ae9d8301d9c38cdd66000601be01d685e720fad3b112dda4bf09e7dca104dad58713000501be01c49b6b89d9228cab1ffdd114bacd0e000701be018ce102000601be01d71ff3230bab06001a01be01b801000604d501ad298109861cc7f6d2f6a51191c79893e30c9ee9dab2d907e5898afdad05db97ddb1a102ccadd8ff8f01c7b582998968ba9fd0972fbdb1a4b91cbeb795ef09bfbd87a508c18fb1b70887c0b5bf02eb8590bd02d7eae79501d9e9bd8b5c000501d60144e294d12180bbd712e0cbb909e9b9e704dbbfb102c19d8b78d9bd6b89d92292ad1ffdd114be9b27000701d6018da702000601d601e11ff3230bad06001a01d601b3010100001f0112071a0a030c1205014104040e14000b06a801b3298709861cd78383f2bb119acecf91bd0ca5a5efb18707e9988cd9b305de9a9ab0bf02cdddaef39101c89eb5ded768f1bad0892fd6bdc7a71ccdbec4b109c4bfc1bb08c5cf86e9088be1d0e102ecc582a302d9a0c5cb01dadcce955c000601c10186c18f2191f4c912eac0a709eed2b904ddfeaf02c19d8b7999a36b89d922a4b31ffdd114c98526000701c1018ef902000501c10138ff1ff3230bb307001a01c101a101010000138102000bbf299309861cf59be5eae711acddbd8cf10cb29e99ade307f1b69091bf05e49f94aefb02d0bcdadb9501c9f19ce9f369dff0cfed3088d68d831cebcda1b509cec4b5e708ceceb1cd0894a487a502efc4e5ef02dc8c82b701dcc2f0a966000501be0145cf9a8b21b4e6ad12feaa8309f983dd04e2fcab02c19d8b7a98ef6b89d922c8bf1ffdd114ded927000701be01929d02000601be01bb1ff3230bbf06001901be01138002000507db010bc9299d09861d8eb0b7b9e111bbe9ee89870cbd82bcab8507f8a4bdd5c905e9a3a4d8ad02d2e1bf9cc301cba0f2ddf56abbf2faab30b2bff1e51d84d9c4a309d6f396e108d68deacb089bb0dfb302f284ce9902debaf59101de82e28f5d000601c1018be49d21d1efeb138eece50b000601c1018ffd02000501c10183996b89d922e6c91ffdd114f0df0e000701c10194fb02000601c101ed1ff3230bc906001a01c101e501000503a301e102000bcb299f09861d93b4c7e39311beecab88a50cbf96c3aabf07f9d493c9cb05eaa48eadb702d39c86c39901cbc483f58f6acea6cfd130baeed2df1d89dbfeb909d8c9aa9308d7cddcb1089ce6bde902f2c4c9bb02def7bfa301dea992bd60000601e20197f38721d7d891139293df0b000501e201e7faa703000501e20198bb6b89d922eccb1ffdd114f4ad0e000701e20195c102000501e20139f71ff3230bcb07001a01e201e0010200000510010119151605151a0c08040e0b01100000000f01300508100939120804010c26000a04b9010bcf29a309861d9dbce8b5f711c4f1a586e107fcb3bfb1cf05eca5e1d7cb02d4919590c501cc8aa6a3c36af38dfa9d30cbcc94d31d93e0f2e509dbf5d0f708dacdbffd089fd1fad502f3c4bfff02dff0d3c701def5f39957000601bb01b090db21e3a8dd1398e1d30b000501bb01e9cefb03000501bb01c2ff6b89d922f8cf1ffdd114fbc90e000701bb0196cd02000601bb018b1ff3220bcf06001a01bb01d50101000012d102000bd129a509861da2c0f8dfa911c7f3e285ff07fde395a5d105eda6cbacd502d4cbdcb79b01ccadb7badd6b85c1cfc330d3faf5cd1d98e3acfb09ddcbe4a908dc8db1e308a187d98b02f484bba102e0ad9dd901df9ca3c760000601bf01bc9fc521e99183139c880a000601bf01eab9a502c19d8b7bd8a16b89d922fed11ffdd114ff9716000701bf01979302000601bf01951ff3220bd106001a01bf01d0010200000107008112c702000bd529a909861dacc999b28d11cdf8dc84bb0880c2c18dd505efa89ed6e902d5c0eb84c701ccf3d9e9916baaa8fa8f30e4d8b7c11da2e8a1a709e0f88b8d08df8d95af08a3f395f702f584b1e502e1a6b1fd01dfe984a3018a83bfdd46d4bd9921f4e1cf11c8cbcd0999ead304ec8df902c19d8b7c82e56b89d9238ad51ffdd11586b30cfdcd06b2dd03989f01dfa574fb3aa91ff3220bd50ad10a890983038101e701a5694d372321150f0b070503011312c6010201c2002f0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xfd10214300701210e01182104040105020e1200051e01cb0215040201121a0301210802020101011814040d04070116050200000fc91f00050601bb0100050601ab0100050601a901000506019d01000506019301000506018b020100000f830700050601fd0100050601e70100050601e10100050601dd0100050601db0100051e01cd0210131914042707011915060c0502010210050200000ec3020100000eb502012100430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block26 (.nil))
      36 294 0x11bf022017010e0a070a060110140b010d0b01130005018d0111b30200050601a301000506019b01000506018b020100001185020702160235110201390805030c0511831800051b01eb021a0801170211070f140a03180c1f0204100510e91600052501e30100050601d90100051f01d50208061106390f01011404180f06040e0510d31400053701cd0201000010c302020104142e130403181304010d040404101900053701c1020406140409080302013f030103040e0510bf0203000010b7024107180f0918090107020201022f010d030102020202163200051601a5021014184531020a030105020102010e0502000010870217141b100c110202010101181811020610051085020300000ffd3200050601f7020100000ff302010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block27 (.nil))
      35 194 0x13f302030106120408122f01300d0802020e0502000013e11800051f01c9024804290219110402161a010e07040e0513c71400052901bd0100050601b70201000013a50203010a110317011602110601300c05020204120513a30203000013832400050601e90100050601e30100052201d902030501011817190f040218022501010305010101140502000012d31d00050601c90100050601bb01000506019d0201000012810700050601ef0100050601d50201000011c902010900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1361,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xfd102130c011814181702030a040a110403090f01121600051c01cd020b060403141c230a020112110a0309080501010114050200000fc91d00050601bb0100050601ab0100050601a901000506019d01000506019301000506018b020100000f830700050601fd0100050601e70100050601e10100050601dd0100050601db0100051c01cd021405230531070e0a150c020c01010e050200000ec3020100000eb702011f00430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1361,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block29 (.nil))
      36 299 0x11c102160517020d0a2a01040101182503010401010101140511bf0215080201170118181302032307060910100504000011b33300050601a301000506019b01000506018d02010000118502150401021f0f16041107130518190e0511831a00051901eb0211020301015306051802130401190e0510e91400052501e30100050601d90100051f01d50212184601010d1e04030a090201010e0510d31400053501cf0201000010c3020c175104140401170a040b1300072f01c10219070b252d031816020d010304020101100510bf0203000010b70204072c2011121e0c020607012900061401a5020605010b380675011a1011100c050200001087020a0217020b11121503012e1602040e051085020300000ffd2e00050601f7020100000ff502010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1361,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block30 (.nil))
      35 191 0x13f30203030a0e10070b1b0406010c2105070e01140006700113e10200051b01c902081d2406101a181812070a0513c71000052901bd0100050601b70201000013a5022208100e1502011618010115031802080807120513a30203000013832400050601e90100050601e30100052001d90204140e0a17010a2102031818020703040801120502000012d51b00050601c90100050601bb01000506019d0201000012810700050601ef0100050601d50201000011c902010900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block25 (.cons rankEight1155Head1289component_07Block28 (.nil)))
      18 1485 0x15e10200050601c90201000015a90700051f01e70213050216231d030106151d1501010e0514e30203000014c31a00050601930201000014870201000013ff021d0708060a17011811020203181601030d020701140513fd0203002900200ced010601dd011aefc59582bf108fdcd9b4d90bc28badca9b07aa879d80d705aff49de6f303ebaeb9ee8902b8d7df809d02a6e8d5f59f01bbce9fb3ab0186818492b13c000501a1013ec4dfe6b9050069019c01280ad703001a02f901dd010af70250cecfbf87bd0ad728ab098662a2f1fcb52cd5d6dbbb1ae6cdd0bd08f7c4c5bf0880d4949507cab9d9ad02d5c6dc8702c3bdf38f01ccf79dd1018ad1b1ab44a7df9b1f86b6f512d0d49309e18dcd05f0eae902d4d59571c7876bc68f60af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36ee335b31e9b1d0ad70182001901dd010aee01030000000add28b109861afed1c5fed51098e490b2b30bc8c7c2c8c907ae969edcdd05b2f6dae69103edc2c0edc302ba87b4f49f02a88ea6f4f501bcb7d2f8f90186cca8fafb62da8cfca73ee7f0fdd32ceee2fea91af5d4feff08fcc6ffd5088593e9c707cedaf4cf07c698be8b02d786cded02c4f3d1c501cdeaaedb018b9fa2f944ce8fc91f97efe712db8ff109e6cbaf05f491e302d694c77286ed6c82c560e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16ee335d11e9b290add01c4001a01da01c5010ae50205000804f9010ae528b909861b92e287a49d10a4ee84afab0bd197dec6b107b3d4f6ace505b6fa81bab903f0b2ca97bb02bbf1d28ef702a9eb92f4bd01bdc497d5e10187b0da86b363a3dbd1bf2d909e82911b89dee7d709839fcd9d088b93b0df07d4b1eea702d986baf502c6e5fa8d01cf83f093018c878fe14581a5b11faf90ff12e98a9909edf38705f8c5db02d893df72dbf56cd38d61adaf20b9e51ffdd113bca308eced06b2dd02f9cf01a7000501dc0135f91e9b270ae507001901dc0115a50101000003022f19180b030a0c0b010206110e15000706940114e302000af728cb09861bc0879a98df10c084a9a8b90be4cc9dc1bb07c081fbc0f705c081b8b89303f6eedf95e902c080d3eafd01c080b2a6cb64c9acd1952ddbc2eadb1bb6f4f39d0992a6fbdf0898d2b0f507e195c08d02ddc690a702cb8795af01d1dda3b15faab2ff429b84a31fe3bbd51287afdb09badc8504c588c302c19d8b749ba762cfe520eff71ffdd113dce108fbcf06b2dd02fec5019b000501c60136d31e9b240af707001a01c601e20102000014bf02000b8128d509861bd99bebe7d910cf90daa4cf0befb0c0bedd07c6f0a9858105c585c8e1c503fabaeaea9f02c2a5b8acab01c1b0889acd65a5aefbd32e85accfbd1bd081968b099ad5dcd908a091e9f307e8a2989b02e085f8d102cdb6888901d39d95976081cfb942d7ceb52080c5931297f2bd09c3afe304c99c9502c19d8b7585d163aa83218e811ffdd113eee70983e906b2dd0381a301dfa56ee337851e9b240b8101ac001a01c201be0102000001070081000b8f28e309861bfcb8de89b710e4a2859fa10bfebcf1baf307d0be82b18f05cc8bacb58b02c5bfabbb8501c3a680bd8366a698d0dd2ebff3f6931bf392ada509a6b0e4b708aad186bd07f29aad9502e3c5d7bf02d0de8f8701d5a9e7d967000601c1018df7f320a99f9d13b2acab09cfbecd04cf84bb02cfee95769abf6b89d921b88f1ffdd11488890cfdcd06d88303858d01e9bb74fb37cb1e9b230b8f3b001a01c1018f01010000148302000b9328e709861c86c0fedc9b10eaa6ff9ddd0c82e4ffb9e707d39dae999305ce8cffdf9f02c6b4ba88b101c3eca2ebb766cafffba92ed0d1b8871bfd97a1d109a9dd8b9b08add0ea8907f585ea8102e4c5ce8302d1d7a3ab01d5f6c8b5018a83bfdd47a7c2e720b4efe913b9a9bf09d2f9d904d0d98f02d0e78176c5836b89d921c4931ffdd1148fa50cfdcd06dab703869901ea8f74fb37df1e9b230b930ad10a890983038101e701a5694d372321150f0b07050301131482010201c4001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block33 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block21 (.cons hcut04 (.cons rankEight1155Head1289component_07Block3 (.cons rankEight1155Head1289component_07Block6 (.cons rankEight1155Head1289component_07Block9 (.nil))))))
      16 289 0xf3a0117011701171702110204072c070c03011011001b3e01fb0100050601b9020100001497021501050712151b11040117010225010502020101140502000013e9020125001201e00114f702000ae528c509861bb1b3ceddb910b79efc84ef0bdea8b483bd07bc82b8b0e105bd8aa9aca503f4e2e6d6bf02bed692e5cb02acbba480d901bf9a8ba3ad6493e1aaf32dc394fc9d1ba8a697ab098db7b2b90894a3d19307d4b1eea702dc8bf0b102c6e5fa8d01d0edc3b7018c878fe145cf96bd1fd2c4b312fea98509f9839b05f8c5db02db989373ddb16cd38d61adaf20b9e520a1dd13bca308eced06b9f902f9cf01e1a16ee335f91e9b260ae50add0a890983038101e701a5694d372321150f0b070503011314f6010201ce00130101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1621 0x5130401800c30030d06030a00000016031d050d062f010606240310061d000c07c201d92b8b09861494ac9cb2890994f198c5a706dc8edee6830386fb88978d01eac9eba7bb7aefe8fca537ed8195cb21c1b3f3ad0b95e6d18f0a8195888509dcbd88e303ab8782d7039ee9d8a14b000601b301bc8caf03001901b3018dfdd768b3a72998d909000701b3019e8102000f01b301210dd903001a01b301c901010300060eaa010fc302000ddf2b9109860998f38587a106df87c7fce50388a6acad8b01ebb0cde7ed7ba5d3b6b33885bd98dd21d08b8eeb0b9ad984f90a85c6acd309e0dea48503acc28ef103a09fb6d74a000501ac0174ef8fd904001901ac018ebbf168b3a729aadf09000701ac01a2f702001101ac01df01001a01ac01c201020000000df12ba3098609a4f8cacd8f06e7f283c18b038ca898ef8501ede4f5a9837cc792e4dd38cef1a29321fc90e1a50ba9b0a0b70a92da9abd09edc1f5eb03b0f3b3bf03a4c0d1f94c000601af018899d703001901af018ff6bf68b3a729e0f109000701af01b1d902001101af01f101001a01af01ab010100000fa502000df72ba9098609a8fab78f8906eaeaecd7ed038dd3bd858301eecbd7e9b57cfcfd9eeb38e7ada5a5228ae7fce30baea2d4a10a978bbf8b09f1e3918d03b2aebfd903a5f6b0af4f000601d801bb9d8103001a01d801b4d968b3a729f2f708000701d801b6cf02001101d801f701001a01d801a401020000040516020a0e131408012b0b12010e0000001f0f08041a0c0c1003030131051102011028000b01d601fb2bad098609abd0ffbb8506ece68891d9038ec5d593d701ef9099bf817da0eef09f38f7d5a7b12294cce4b70bb1c4a1bd0a9a81d7bf09f4cecdf903b3ab9d9503a6efc4d345000601d601dd9f9d03001a01d601de9568b3a729fefb08000701d601b9f302001101d601fb01001a01d6019f010100000903052b06180f090f090c05071200051201210206290205010c1603040130190e0f000a05d5010dfd2baf098609acfca3d18306ede3d5eecf038efee19b8101efb2baa9e77db2e7d8f938ffe9a8b72299bf98a10bb395888b0a9bbce3d909f684acaf03b3e9cbf303a7ac8ee546000501ac0176eea0ab04001901ac0190f2f368b3a72a84fd09000701ac01bbc502001001ac010dfd02001a01ac019d01000601ac01892bbb098609b4fffcd4f706f3d5a89c930391d5a9c6fd01f0ffffaacb7e9ebccd9539b0e1aedb22b6edcf9d0bbcf9efdf0aa49facf509fec6e2f303b6dfe4a703aa97cbd101bcb4cbb177d4a6ff3ee6eebb52000501a60190b5b303000d01a60191efa768b3a72aa98909000701a601c5b102000f01a601200e8903001a01a6018f01010000000e932bc5098606f8c9acece10393f2e5ebcf01f2aba3c0c97ef898d8d739d9c5b3f922cfa9d2af0bc58df0e50aabc6e9f70a85d3bb8103b997cdfd03acc6beab01bd8a8f9178a9acc53f83afdb53000501a9019898d303000d01a90192d6fd68b3a72ac79309000701a901cdcb02001101a9019301001901a9010f8302000502fe01f702000e9f2bd1098606febaff9aa50396c9ae97cb01f3f8e8c1ad7fe3edccf33a8abdba9d22ecd889ab0bcef2d8b90ab4a9b3930a8e95f1c503bc8de6b103afb1fb9701beaabe95798fb3993fb8ea8750000501d501a6e2df03000d01d50193d3b168b3a72aeb9f09000701d501d7b702001101d5019f01001a01d501f60102000010020205080a0c1206111004400c0101100000000d0403051811071810100f070d050613102a000a02eb010ea72bd909860782b1b68dfd0398addeb4f301f581ebecc50180abd0efdb3aab8dbeb52380a1d8d30bd5b5f2f10aba95e3fb0a93eceb9d03be87a1a903b1a4a3df01bf95b2ed79d3b7d13fdcbbcf4e0005019e01b0bee703000d019e0194a6a968b3a72b83a7090007019e01ddff02000f019e011f0ea703001a019e01ed010100000edd02000eb72be9098601f793f2c2f50181bb97b5ab3aecadc6e523a7b4f7a30be2bca7e10ac5eec5cb0a9f9adecd03c1fa979903b588f4ef01c0eb9c9d7adbc0c140a3dedf1cc683d511c3f6f708fcb4ad048a80c302b999f50195cc9968b3a72bb3b71f97af12dae90beb8f069ea302eaed01d9db728533eb1f8d1d0eb70aaf0a890983038101e701a5694d372321150f0b07050301130edc01020000010700810ecf02100311101d030f010d0305040202030110050ecb020301c0002f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block34 (.nil))
      32 2638 0x119902000cd32a8509861f83eba3e5a512cf8d95bce308bb9da184ad069aaf8794a102e989e0ac8f01d8d2d3b48971bdca959733cac4cfb91ef9c2e2ef0aa8c0f6a5099f9dd6b708fdacd2c1038ab4c7bd02ff8ef0eb01ecd2de8b5b000a01bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc019801000501bc019502000cd52a8709861f88dfa8b5f312d285fed3c508bcc8c59aab069bacd4f19702e9c2ecb3b901d8f4f49eef71cfc2fdf133d2d8d0bf1efeb596d90aaa91dcf309a0d8e2d108fee2b0f7038af2f69b02ffcbbafd01ecf893dd5a000b08d9019601000a07a30190ba8703000601bc01a59b72a2ff268bd51f97af16edb30e0008108a019f01000601bc01a91f8d220cd506001a01bc01050cf901118b02000cdb2a8d09861f97bbb6a7dd12daf0ba97eb08c0cab1dca5069ea5be87f902eaee90c9b701d9dbd6dfa17285adb7ff33eb94d3d11f8d8cb2970aaf8490dd09a58a879f098383cc99038cae82b503818199b301ede8b4d35b000a01bc018497bf03000901bc0192f18903000501bc0183e3b572d991269ddb1f97af16f89d0f00080ffd01f101000601bc01c71f8d220cdb06001901bc01118a02000501bc01f902000ce52a9709861fafffcdbae312e9ccc889d508c7a2e6ca9b06a399c2d8c702ed8bccee8901db86faf59f72df89c3c13493f8d8ef1fa5c8b5a90ab79891e309acb1c4a1098a90a4a7038ee5ec8b0383b08c8d01efa3c0ed5a000a079401a0c48103000901bc0196f7b703000501bc0184cb8b73b3af26bbe51f97af178aa30f000701bc01bfcf02000501bc013ff91f8d220ce507001a01bc01f801000501bc01d702000cf92aab09861fe187fbe0ef138784e3eda908d4d3d0a68706ad81cbf9e302f1c6c5b7ad01ddddc3a19b7492c1dac534e5c0e3ab1fd6c0bbcd0ac7c093ef09bb80bea50998a9d4c30393d5bfb703888df1c101f299d9a15a000a01bc01d2dbe303000901bc019f849303000601bc019ab774e7eb26f7f91f97af17aeaf0e000701bc01ab9902000b01bc01f901001a01bc01d60102000010cd02000cff2ab109861fefe489d2d9138fef9fb1cf08d8d5bce88106affab590c502f2f1e9cdab01dec4a5e1cd74c8ac94d334fdfce6bd1fe597d78b0accb2c7d909bfb1e2f3099ccaefe5039590cbd10389c3cff701f389fa9760000a01b301e39ec503000901b301a1bb9503000501b30186d8d1759dfd2789ff1f97af17b9990f000701b301acdf02000901b301220cff03001a01b301cc01000602e901832ab509861395e0f1df9308dbac8593fd06b1f5d0cab102f3e481dbff01df88e7b79974ec9de687358ea4e8c91feefcbedf0acfd494f509c2a7fba7099fb6acd103968da98d038abce49b01f3d4e5bb50000a01b601eea0b103000a01b6018ac102000601b601828d75c2892796831f97af17c0b50e000701b601ade302000b01b6018301001a01b601c50101000010c302000d852ab709861398d9daf5f508dcd7a9a9fb06b2f39ea7a702f49d8de3a901dfab88a1ff74fe96cee13596b8e9cf1ff3eef2c90ad1a4fbc309c3e387c109a0ec8b870396cbd7eb038af9aead01f3fa9b8d5a000501b301050bc401f3e1a703000901b301a3f29703000501b3018796eb75d48f279c851f97af17c4830f000701b301aea502000b01b3018501001a01b301c201000607b1019d2acf098613bc83c9878d08ecdedbb1e306bed6c382af02f9ca9ebba101e2c692a3c776d5c0b79935f8a8f69720aecbe0c10ae4eecaeb09d5a899f909b1f0f88f039cb888d30390d0a88501f7bb9ee550000a01b301b5ecaf03000901b301adce9f03000601b3018fd377acd727e49d1f97af17efab0e000701b301b4bd02000b01b3019d01001a01b3019d0100060a9101a12ad3098613c1f59bb4d108efb5a3dddf06c0d1debc9b02fabcb6c9f501e38ad3f99376f9b288cd3688d0f8a320b8b0c8950ae890988709d89eb2ad09b4dcb4fb039db4e68f0391c9bca901f8868a8950000a01ba01c0ee9b03000901ba01af9dcb03000601ba01b98f77d0e327f0a11f97af17f6c70e000701ba01b5c102000b01ba01a101001a01ba01970101000001070081109502000da32ad5098613c4ee84cbb308f0e0c7f3dd06c1cfac999102faf5c2d19f01e3acf4e3f9778baaf1a73690e4f9a920bda2fbff0ae9e0fed509d9d9bec709b69293b1039df394ed03928686bb01f8abbfdb5e000a01df01c6af9103000901df01b085a103000501df0189cded77e2e927f6a31f97af17fa950f000701df01b68302000b01df01a301001a01df0194010200001a0102130618270402031611010b1006100000000a02010301121f11040b103018010e28000a08b1010dad2adf098613d3ca92bd9d08f7b8fce1d306c6c3b0e9df02fd92fef5f101e4d898f9f777e586fce936b9c8fec720d5deff910af1f4ffdb09e180fbc909bd9eebbf03a0aafec30394b4f99501f9e6cbf50186ca9155000504960124e1f3df04000801b50105b48bcf04000501b5018ab5c378bd872894ad1f97af188c9b0f000701b201b8cd02000b05c501ad01001901b201108502000502e101f502000db92aeb098613e59f89c5e908ffbcd5e5c706ccb58397a302ffe9c7a1ed01e6a5ddfadb78d0dbf18536eac184eb20f38db68d0afbd9e7af09e9e3c4e509c5e1a28303a3a196f70397a0b68101f4ad86e772abfacf58000501af01f493a103001201af01b1f75aef9b28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01f401000602e101bb2aed098613e897f2dccb0980e7f9fbc506cdb2d0f4990380a2d3a99701e6c7fee5c178e2d4d9df36f2d585f120f7ffe9f70afdaacdfd09eb9ed0ff09c79780b903a3dfc5d50397dd809301f4d1b3a572bcfbdd3ee6eebb22f9abf35c001101b2018bc6d55aef9b28bebb18a5bd0c000701b201bc9b02000b01b201bb01001a01b201f1010100000fe502000dc52af7098613f6f480ceb50987c0aee9bb06d2a6d5c4e70382c08fcde901e7f3a2fbbf79bcb0e5a1379bb98b8f2190bbed890b85becf8309f2c68e8109cea3d8c703a697afab039a8bf2ed01bcb4cbb1739281a33ee6eebb1cc68365001201af018caeab5aef9b28dcc518b7c30cfdcd069ea303bee515000901b201200dc503001a01b201e401020000000dcd2aff09861482d7a5a9bd098cedbfc1b306d69d8cb8bf0384a4bfeb9101e8fca6a6d77a8494888937bc898fa721a485bcb10b8c81e9bb09f8b2bee909d3fad29f03a890eaa3039bfe9bb501f798c3d373d685db5b000501b201a889d503001201b20181a368b3a728f4cd08000701b201949502001101b201cd01001a01b201d901000501b2010dd32b850986148bc1e0ede30990efac83ad06d995f5cfa10385cfe4818f01e9e388e7897ab9fec29737d4c592b921b2dcd7ef0b90f49da509fce3e3b709d89bedc103a9cbf6bd039db3f9eb01f885c98d748989853ee6eebb23b7d3cb1190b5b308fcb4ad048a80c302b999f5018dbfbd68b3a72986d31f97af12dae90b998b069ea302eaed01d9db728533eb1f8d210dd30aaf0a890983038101e701a5694d372321150f0b07050301130fd1010101af003d0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block35 (.nil))
      31 2505 0x12e702000bf329a509861d98a9c5c88511c1e5dcf88307faffd8e58d05eba1f4a88102d3d59dccaf01cbe6abade96ae0a2f3b730c3849d991d8ecfab8f09da9ab98508d9898cd708b9999ea102f383849d02e8b38a8b01dececfab65988ce55f000501be01ddaef703000901be01e8e29102b999f57bad9d6baed923e4f31f97af15bcc516000701be01a0b902000601be01bf1f8d220bf306001a01be01e601020300060aa50112d302000bfb29ad09861dabf9d88abd11cdc981d38b0880ace9bd8505ef98ab9bd902d5b9cde9d701ccefaed9816ba886969f30e3d4a1b11da298fab709e0ddd3bd08def5bdbf08bef097f902f4fcbf9502eaa5b2d301dfe4a5f365dc919d3ee6eebb21f485df67000901ba01ec80e903000501ba0180956bf6f123fcfb1f97af15cafd0e000701ba01a2d102000501ba013be71f8d220bfb07001a01ba01d201000501ba01b702000c8729b909861dc9b1f3ee9111df9df8dbd70888b0c2c0f905f589fdc99d02d8909695d301cebcf3d9e56c93db8abb3194cca7d51dbfc7b1b309eac2bb9108e7d886db08c7b2cebd02f7f2d7c902ed90efbf01e1c4e7df66c297f15e000501ba019687fb03000901ba01f0eeed02b999f57cfcc96ce39524a1871f97af15e0d116000701ba01a5f502000601ba01a31f8d220c8706001a01ba01b60102000012a902000c8d29bf09861dd88e81dffb11e888b49ffd088cb2af82f305f882e6dfff02d9bbbaabd101cfa3d69a976cc9c5c4c931ad88aae71dce9eccf109efb4eefb08ec89aba908cbd3e9df02f9ade3e302eec6cdf501e2b588d566f59b9b64000501b701a7898903000901b701f3a5ef03000501b701bae36d99a724b38d1f97af15ebbb0e000701b701a7c702000601b701c11f8d220c8d06001a01b701a80100060bf6019129c309861de1f68b819711edfa86cdc1088f88f7aeef05f9fe8299eb02daadd2baa501cfe897efe36cedb795fd31bdb0acf31dd883b4c509f2d6bc9708eeffc3dd08cebfa6cb02faaac19f02efbfe29901e2fff3f967979db75a000501b701b2b4bd03000901b701f4f59b02b999f57de49f6dbdb324bf911f97af15f2d716000701b701a8d302000601b701d51f8d220c9106001a01b7019f0100050ef2010c9729c909861df0d298f38111f6e4c291e708938ae3f0e905fcf6ebb0cd02dbd8f6d0a301d0cefab0956da3a1d08b31d5ecb0851de6dad08309f7c8f08108f3b0e8ab08d2e0c1ed02fbe5cdb902f0f5c0cf01e3f094ef67caa0e15b000501ba01c3b5cb03000901ba01f7ac9d03000501ba01a2b96df3c524d1971f97af15fdc10e000701ba01aaa502000501ba013cf31f8d220c9707001a01ba019101010000128102000c9f29d109861e84a2abb5b91282c7e6ecef0898b7f4c8e10680eda2a4a502ddbda6edcb01d1d7fddbad6deb84f2f331f6bcb49d1dfaa49fab09fe8c8ab908f99d999308d8b7bbc502fddf88b102f2e7e99701e585ebb7688ea59964000501cb01da8cb303000901cb01facaf502b999f57ef5b16ebbdd24e99f1f97af168bf916000701cb01acbd02000601cb019b1f8d220c9f06001901cb01128001020000301120150308101305190a11000a0bf4010ca329d509861e8e8ab4d6d51288b9b99ab3089b8ebcf4dd0682e8bdde9102deafbefc9f01d29cbfb0f96e8ef6c4a73286e4b6a91e848986ff0a81add7d508fc93b1c708dba2f8b102fedbe5ed02f3e0fdbb01e5d0d6db68b0a7b55b000501bb01e5b7e703000901bb01fc9aa103000501bb019eed6edfe924f5a31f97af1693950e000701bb01adc902000601bb01af1f8d220ca306001a01bb01f701000a07bc01ab29dd09861ea1dac7998d12949cddf5bb08a0bbcdccd50686def4d1e902e093ef99c701d3a5c2dc916ed6d9e78f32a7b4bac11e97d2d6a70a87f0f28d0981ffe2af08e0f9f2890380d5a0e502f5d3a68301e6e6ada368f4abed3ee6eebb22fc8ecf62000801ba0104ffb8f902b999f57ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001a01bb01e70101000011df02000caf29e109861eabc2d0baa9129a8eb0a2ff08a39295f8d10688da908bd502e18687a89b01d3ea84b1dd6efacbb8c332b7dcbccd1ea1b7bdfb0a8b92bfa90984f5fae308e3e5aef50381d1fea102f6ccbaa701e7b198c76996ae8964000501d10187ba8303000901d1018188a503000501d101809ba16fcc8d2599af1f97af16a8e90f000701d101b0ed02000501d1013deb1f8d220caf07001a01d101de010200001616211101030210090c0c1005040e14000707af0111c302000cbd29ef09861ecdeef0eecb12aedc90c2ad08acc19392c3068fc9b0968f02e495dbdbc101d5d9ea9da76ff89995b932f0e8c3f71ec3d8a8e10a96c88dcb098f93d09908edddc3ef038586c5b302f9f4c1a501e9b790856a8db5eb5f000501bc01af91f903000901bc0186ddff03000601bc01acb370cab725c3bd1f97af16c28b0e000701bc01b4d702000601bc01b11f8d220cbd06001a01bc01c20102000011bb02000cc129f309861ed7d6fa8fe712b4cde2eff108af97dbbebf0691c4cbcffb02e587f3ea9501d69eabf2f3709c8ae6ed338190c6831ecdbd90b50a99e9dae7099289e8cd08f0c980db038683a2ef02faedd5c901ea81fba960000a01b901babdad03000901b90188adab03000501b90181d5ef70eec325cfc11f97af16c9a70f000701b901b5e302000601b901c51f8d220cc106001a01b901ba01020000000cc729f909861ee6b38881d112bdb89eb49708b399c880b90694bdb4e6dd02e6b398809301d7858eb3a570d1f5a0fb3399ccc9951edc94abf30a9edc8ed10996bb8d9b08f4ea9bfd0387beaf8902fca3b3ff01eaf29c9f5d000a01bd01cbbebb03000901bd018ae4ad03000601bd01948971a4d525e1c71f97af16d4910e000801bd01b501000601bd01e31f8d220cc706001a01bd01af01000a01bd01c929fb09861eeba78cd29f12c0b187caf908b4c4ec96b70695bb82c3d302e6eca487bd01d7a7af9e8b70e3ee89d533a1e0ca9b1ee186dfdd0aa0acf59f0997f699b508f69ffab30387fcdde702fcdffe9101eb97d1f156000a01bd01d1949503000901bd018bcc8303000601bd01a8e771b6db25e7c91f97af16d7df0e000701bd01b7fb02000501bd013eed1f8d220cc907001a01bd01ab0101000001070081000ccd29ff09861ef58f95f3bb12c6a2d9f8bd08b79bb4c2b30697b69dfdbf02e7debc969101d7ebf0f3d77187dfdb8933b288cca71eeaebc7b10aa3cec2bb099aecb1e908f98bb79f0388f9bba302fdd992b501ebe2bd950186ca91a33ee6eebb23dcbfc91190b5b308fcb4ad058d9baf02b999f50182d2a371dae725f3cd1f97af16defb0cfdcd069ea303b98701d9db72853f811f8d220ccd0aaf0a890983038101e701a5694d372321150f0b070503011311a3010101c0003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block36 (.nil))
      28 2322 0x14db02000b9f28d109861bcaa0838eb910c6939bbbef0be8fbb898bd07c2e5e9c9e105c286b3e9a503f8a992ddbf02c0f7a398cb01c0c7c8a8ad64eed0c5f32decbbf19d1bc18aaaab0995d8e3b9089bd78c9307fdc8a0c502dec7d9b102d4c2e09701d2ab82b75fcdde993ee6eebb1fef9fb373000901c001c6dff502b999f574c6b168b3a721e89f1f97af14a4f9099cb7069ea30389bd1f000601c0019b1f8d240b9f06001a01c001da0102000014c102000ba728d909861bddf095d0f110d1f6c096f70bf1b089a2d507c892faa1d905c5fceadcfd02c2dbd3b5f301c1d0cbd3c565b6b3e8db2e8d8bf5b51bd4d3f9d3099c9bfdf108a1c3bcfb08839f9a9d02e0c194a902d6b588df01d3c0d8ff6091e2d16a000501bd0185f69b03000901bd01c9fecd03000501bd0199a968b3a72280a71f97af14b3b109a2ff069ea3038bd517000601bd01c31f8d230ba706001a01bd01070cbc01ab28dd09861be7d89ef28d10d7e892c4bb0bf5cab1e7e107cae9c2cdd505c7f88696e902c3cdebc4c701c2958da99165daa5ba8f2e9db3f7c11bdeb8e1a7099fbdcb8d08a4b9d5af08868ad78902e1bdf1e502d7ae9d8301d48bc4a360b3e4ed60000501c00191a1cf03000901c001cbcdf903000501c001c2e568b3a7228cab1f97af14bacd09a6a3069ea3038ce117000601c001d71f8d230bab06001a01c001b30101000014ad02000bad28df09861beccca3c2db10dae0fbdb9d0bf7d7c68aa707cc94e6e3d305c8f5d3f3df02c486f7cbf101c2b7ae93f765ec9ea2e92ea5c7f8c71be3ab959109a18eb1db08a5f4e1c90887c0b5bf02e1fca0c302d7eae79501d4b0f9f560c4e5fb6a000501bd0196f7a903000901bd01ccb5cf02b999f575d7c368b3a72292ad1f97af14be9b09a7f5069ea3038da71f000601bd01e11f8d230bad06001a01bd01ac01000609bf01b328e509861bfba8b1b4c510e3cbb79fc30bfdff82f1f907d096d3a5cd05cbeebd8ac102c5b29be1ef01c39e90d4a966a288dcf72ebe83fbd91bf282b0cf09a680e5c508aaa68697088be1d0e102e3b7acdd02d9a0c5cb01d5a19aeb60f7e9a560000501da01a7f8b703000901da01ceecd102b999f57695dd68b3a722a4b31f97af14c98509aceb069ea3038ef91f000501da0138ff1f8d230bb307001901da011499010100000305140417011d2a0118020a050814000601da0101070081000013f502000bbf28f109861c98e0cd989910f5a0aea88f0c8acdfcc19d07d89aaca9c105d1e08fb88502c888e48deb01c4ebd5d58d678dddd1932eeefc81fd1c8fb0e7cb09afe5cd9908b388cfb30894a487a502e6adc59102dc8c82b701d781dcd761ddeff96b000501d501c9fad303000901d501d3dad503000501d501929168b3a722c8bf1f97af14ded909b6d7069ea303929d17000601d501bb1f8d230bbf06001a01d501f40102000010114407160218120606060705010e14000b09b001c928fb09861cb1a4e4ab9f1183fcbc99f90c958fe1edfb07def2e197b705d6d49488d302caa6a0b2bd01c696f9eb8b67e7b9dcd52f97e0879b1ca7eceadd09b7f9ce9f08bab08cb5089bb0dfb302e8e5aee702debaf59101d8bce8f162b2f5bf60000501bd01e6a79503000901bd01d7e18302b999f577f9e768b3db22e6c91f97af14f0df09bef1069ea30394fb1f000601bd01ed1f8d230bc906001a01bd01d7010006069001cb28fd09861cb698e8fbed1186f5a5b0db0c979cf690c107e09e85adb505d7d1e1e5c902cadfacb9e701c6b99ad5f167f9b2c5af2f9ff488a11cacdf9ec709b9cab4ed08bbeb98cf089ce6bde902e9a3ddc502def7bfa301d8e29ec362c3f6cd60000501d601ebfcef03000901d601d8c8d903000501d6018ec568c5e122eccb1f97af14f4ad09c0c3069ea30395c117000501d60139f71f8d230bcb07001a01d601d1010100000505141b2a020209120e091702010e140007069e0113c702000bcf298109861cc080f29d89118ce6f7de9f0c9bb79ed5cd07e2f4cdd9b105d9ccfd9fb502cbd1c4c8bb01c6fddcabbd689da496e32fb09c8aad1cb6c4869b09bcec828908bee1b183089fd1fad502eaa0bb8102dff0d3c701d9ad89e762e5f8e965000501c001f7a8a303000a01c001988502000501c001b88168e9ed22f8cf1f97af14fbc909c3e7069ea30396cd17000601c0018b1f8d230bcf06001a01c001c60102000013c102000bd1298309861cc4f4f6edd7118fdfe0f5810c9dc4b2f89307e49ff1efaf05dacacafcab02cc8ad0cfe501c79ffd96a368af9cffbd2fb8b08bb31cbbb6ba8509bebce8d708c09cbd9d08a187d98b02eadee9df02e0ad9dd901d9d2bfb962f6f9f73ee6eebb20fcfdfd72000901bd01daffdb03000501bd01ccdf68fbf322fed11f97af14ff9709c5b9069ea303979317000601bd01951f8d230bd106001a01bd01c001020000000bd5298709861ccedd808ef31195d1b3a2c50ca1dedbbd9f07e6f6ba9bab05dcc5e6b69702ccfce8deb901c7e4beebef68d38ed0f12fc8d88dbf1cc59ba1d909c1deb5f308c392d5d108a3f395f702ebdbc79b02e1a6b1fd01da9daadd6398fc9367000501bd0188a9b103000901bd01dccf8702b999f578f69b699fff238ad51f97af1586b309c8dd069ea303989f1f000601bd01a91f8d230bd506001a01bd01b5010005039a010bdb298d09861cddb98e80dd119ebbeee6eb0ca88698a4f107eaf8a6dda505dfbecfccf902cea88cf4b701c8cba1aca16988f98aff2fe19490d11cd3f2bd9709c6d0e9dd08c7c3fa9f08a894b19902ed96d3b502e2dc90b301db8dcbd363cbffbd61000501dd0199aabf03000901dd01df868902b999f579b4b569d691239cdb1f97af15919d16000701dd0199f102000501dd013ac71f8d230bdb07001a01dd01a501010000023054140d18011d020c07010c000000060c0f0120110403133810060c22000a01be010be7299909861cfaf1a9e4b111b090e5efb707f2fbffe19905e5b0a1fabd02d0fed5a0b301ca98e6ad8569f4cdff9b30928c96f51cf1a0f49309d0b5d1b108d0a6c3bb08b0d6e7dd02f08cebe902e5c7cd9f01dcee8dbf64b286913ee6eebb21bbacdb1190b5b308fcb4ad04e3f48d02b999f57ab0e96ac2b523c0e71f97af15a6f10cfdcd069ea3039d9501d9db72853b831f8d220be70aaf0a890983038101e701a5694d372321150f0b07050301131385010101b4002f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,true⟩],1361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block37 (.nil))
      23 2450 0x516170318050e0202012c040d080301100000000c0201061b181301011902181813010103011227000a1493010602b8011a8af2cec6d70fd3ab95c4810b96faa1d593078ecde6f0af18000602a00103dcfe8b9cb1060006029a01029e98b9f7b706000602940101828b8ed999060005028e013cdac2cbe10500190289010509ff010a028401050d91010601ff01c19ebfcf01bcb4cbb1018e8cabbb018a83bfdd13000501eb015ab6b2f757eafa8155d28aff42a7f29340b4eac53ee6eebb2faee3e92e81959f2cee85e11e9290fd1da3d3ab2c003401c7013701001b01c7011793010704020202110d02010d030302020202010101010d04020717011a054ea0d7ebd4850ad128830986059be3dcc1ab02afc4ccfae501b68fc7e3a35fb2e8d2bd2baeafc8b31a829cc58508d689c1d707e2d6b09d07c698be8b02cbc7badf02c28894d901c6f7d6b96a000601dc01a7f2931e9290fd128af0cb09bcc7950f000501dc01cad99d6e9ddf6b89d95ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951e9b200ad12a001a038401c90103000001070081000a000601dd011a99cedcb8c10fdc95d188a70b9da1debce50792cfd3b2a9059edcc5d88d03df8b9fbef724000601b901029fb9f9a5e106000601b3010182d4c2e2cf06000501ad013cfce3b6c705006901a801280ad703001a039b01f7010bbf024eccec95a9c30ad72889098602b0eff190e301b6f6aaa3d55fe8d38ccb2bc6ebcbc51a90f3e0c308dafbf5c107e787d4eb07cab9d9ad02cd82c6f902c3bdf38f01c7e7f7af4a000504f70142cda7e51ea3928b12958aed09c1f3b305dae79102cc93eb6edbf96bc68f60af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31e9b1f0ad73f001a039701bb010300000e05010202181303022c190813020a08010201011900080f860116dd020004000601d9011aa8aaeaaaab0fe5808ccccd0ba3c99ba4b70796d1bff4a305a1d5aeeeef03e198b3e1bd24000601b50102a0dbb8d48b06000601af0101839df6ec8506000501a9013d9f84a1ad05006501a401270add03001a038101dc010bb3024ef980beff810add288f098602b29b95a6e101b7dd8ce487609ebdc6d92bdfa7ced71a9fcafc8108dfeea9ab07ebb8f9b907cedaf4cf02cebdd39302c4f3d1c501c8d898a55b9cb9cb42f2ddb71eb49399129fa58f09a49bf704ac82df02b999f56f9a9368b3a720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11e9b1e0add018a001a02fc01ae0104000016b9020009000601df011abbfafcece30ff0e3b1a7d50babfdecaecf079bfed0cc9b05a5cbe5e2c703e3ffa48fc502b3ffc5c48902a2b2e2bcc330000601af010183ffe6f8cd06000501a9013dccdadab505001901a401050392014d019f012801001b019f0116b8010b9f024fb3f0f6c6a90ae52897098601b8e6908f9f60e6a0e9c12bfff7d2ef1ab394cba908e6b1c3e307f1a5aaa107d4b1eea702d0b78e8b02c6e5fa8d01c9edeeed45000605a001a4cfcf1ecaea8112acf2e709ab928f04afa1b702c5f9a76fed8b6cd38d20b9e51f97af13bca30cfdcd06bee102f9cf01e2c9728535f91f8d1d0ae53b001901f7010b9c010400000522061701020101181404010c000015000803c301ef02000af728a909861ae88fa6c2a1108ba2e3f4c70bbef4a2e5c507a88496928905aeb6a1a6ed03eaa6e0f79702b881b2868302a697a0c7c101bb9ab7d0b50185dc8394ef6287e097eb3eb3bd9ae72cc9abdca51adf9a9de308f588dfa107feb9988b07e195c08d07ae86f8f502d4e8b2d902cb8795af02ba82a8a701ccbed1cf5cf9c881429b84a31efdedab1287afdb0191000501cc01b6c6bd02b999f571a7d968b3a720eff71f97af13dce10cfdcd06c9cb02fec501e5c3728536d31f8d290af72b001a01cc01ee0102000015c702000b8128b309861b80d3bdd5a71099fef1e6b10bc9b68892a307aedccaffff05b3aaa5f7bb03ede7adb0e102ba9eeeaad502a8a4b4ea8701bcc5dbe6b362e1bca3ad2cf28fe1c31af7d6a0f508fd9ce0a70885e0d58d07e8a2989b02d7a09caf02cdb6888901cdf9dde95dcecdc742d7ceb51f9a99ed1297f2bd0182000501dd01bacceb02b999f5728faf68b3a7218e811f97af13eee70cfdcd06cfcd0381a301e795728537851f8d250b812b001a01dd01c6010200001006020e2218182f010d070103010e14000801e1019302000b8f28c109861ba2ffde89c910aeccd285df0bd89296848d07b88bc899f105ba99c681f503f2dbb281af02bdaec2ddfb01beb5c1d1fd63df8a80a32dab9be8ed1b99f78bdb0988d2aec9088ffeaac307f29aad9502dad4e3c102d0de8f8701cfffd5a766000601e101acb69b1fc1f1e312af83930b000501e101c0a2c503000501e101a0c168b3a721b88f1f97af148889098fa7069ea303858d17000601e101cb1f8d240b8f06001a01e101920102000002011a17190a0405020201180e09031501011218000701df01158502000b9328c509861bace7e7aae510b4bea4b3a30bdcacbec99907bae290c5ed05bc94e1bbe103f48eea98b302bea0daeccf01befa83a7c96482fbd1d72dbbc3eaf91ba3dbf3af098bf3fbe50892f4c2f707f585ea8102dbd1c0fd02d1d7a3ab01d0cac0cb67000601de01c4d3ef1fcd9d9712b5d1870b000501de01c1f1f103000501de01c9fd68b3a721c4931f97af148fa50992cb11000501de019901000601de01df1f8d240b9306001901de01158401020000010219011008052204020219181601021017000b01f6019528c709861bb1dbebfbb310b7b78dca850bdeb9d2ebdf07bc8db4dbeb05bd92af98d703f4e8c6a3f502bed9e6f3f901bf9ca492af6494f4bab12dc3d7ebff1ba8cea799098dc4e2b30894afcf9107f6bbc8b702dc8fefdb02d293edbd01d0eff69d62000601f601d0e2d91fd2f2f112b8f8810b000501f601c2d9c702b999f573dedb68b3a721ca951f97af1492f309949d069ea30386df1f000601f601e91f8d240b9506001a01f601fd010100000f0a0e0406152e0203130203180d0309100000006e080101140413030101300e0a1205010e010505142e000a01cb010b9928cb09861bbbc3f59ccf10bda8dff7c90be2d3fbb0eb07bee3fd87e705bf8dcad2c303f69bfebaf902bfcbff82cd01bfe0e5e7fb64b8e68be52dd3ffee8b1bb2b38eed0990e6afcf0897a5e7c507f9a785a302dd8ccd9702d38d81e101d1bae1c10186ca91a343e980ad1fde9ea512bfc5f508fcb4ad04c4a8f302b999f574889768b3a721d6991f97af149a8f0997c1069ea30387eb01d9db728537fd1f8d240b990aaf0a890983038101e701a5694d372321150f0b070503011314ef010101c100250101000100
      (by decide) ⟨680, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 250 0x108902021e05142f191510030302040c1000053901f70100050601f50100050601e70100050601db0100050601d30100053c01cb02020602030201180101990e3d1f120206021300084101c5020a11012807050c09000543011817011910050fc3020300000fad0e00050601a70100053c01a102040202021f0f047917051e0a040d09010101121500051c019f022102011c0f01030110040416010130090301040814050200000f91020100000f852300050601f90100052001ef020e050403042c0f120802051711080d06050112050200000edf020100000ed10214091f0f0814040118300f020204010110050ecf02033800450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block39 (.nil))
      36 219 0x11fb02120306190f0801131d04290116050e0511f91500052501e90100050601e10100051f01c50203020b0915070f200133090a01020e0511c31400052701bd0100050601b10100053c01af02010121090629050218180e0701010101100511ad1600051b01a702040330181104012b060d040302010102100511a502030000119b1c000506019702010000118d0700050601fb0100050601d90100050601cf0100050601c90100050601c501000506019f01000506019902010000109702090802030210081c0c08182e1a010e05109502031c00450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block40 (.nil))
      36 238 0x14c50200050601b70100050601b102010000149d0700054e01f90205010115020101a1041b110104100b0e0513f7021004061815270b0a0c03180d05030103100513f50205000013db020e03070f032e08170117270901010e0513d94300051f01d50100051f01c90213060118112f07190413010213040e0513c70203000013c51a00050601b90100050601a90201000013890207020e071b1814010339040401040102100502000012e91f00052101d7021c090f15031701110402010810181801100512d50203000012b91c00050601ab0100050601a301000506019502010000128302010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1327,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 240 0x1089020202495e150516130907070305100007018b01f70100050601f50100050601e70100050601db0100050601d30100053b01cd020b060301031020230805120611040c040408121500053d01c50206010301183015032a0511010501010110050fc3020300000fad1c00050601a70100053201a102180104020f0a231a04040339070910000616019f0234141c0d04010302010d0b210f0110000528010f91020100000f850800050601f90100051c01ef020f0303031c18111e1911030d0c040e050200000edf020100000ed10215030103181518030d040601111e1107010112050ecf02033600450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1327,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block42 (.nil))
      36 230 0x11fb02290b01010c0c17011404180212050e0511f91500051b01eb02161a1817050d040219150201040d0404100511e91600051b01e10100051b01c50243111b05230b050114010a0511c31000052301bd0100050601b30100053401af02010401010e150b722018141d0c0511ad1200051701a702060d0221142e012b160601020c0511a502030000119b18000506019702010000118d0700050601fb0100050601d90100050601cf0100050601c90100050601c501000506019f0100050601990201000010970273310413050b08030101180b050a16011005109502031e00450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1327,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block43 (.nil))
      36 239 0x14c50200050601b70100050601b102010000149d0700054b01f90211010402290301160104480a0e010e0513f702011707130508030d71360a0708010e0513f50205000013db0201480b0a0201070e0316010102170e0513d94000052101d50100052101cb0212110b1a181101360307040201040301100513c70203000013c51c00050601b90100050601a90201000013890211040713191712020202012b050908010403120502000012eb2100052101d70222081e0a0e18140103101d030a020904100512d50203000012b91c00050601ab0100050601a301000506019502010000128302010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block38 (.cons rankEight1155Head1289component_07Block41 (.nil)))
      24 244 0x1799022e1a11050218130401161307020b010402020216000601cc0116fd021a110106410501011206111504070e0516fb1500051b01e1020201011a12661e0f03120204180d0804100516dd0203000016bd1c00052101f3023e0a30120413040102150201111d0201100515f11600052301cb020100001597020f041c19190e0319060e070f010107020101120515931e00051b0189020502020118411d02470f36161308010310051585020300001581020e08100a1707270213050118021004010101120514ff0203000014f3020304011307170118120612020417010d01040601140502000014df02015700310101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block45 (.cons rankEight1155Head1289component_07Block44 (.nil)))
      24 234 0x179902071f0711020610600f370c0d01010e0502000016fd02040402020218181217070a0c01191108100516fb2d00051f01e1020e080907180a0c02600a080501180a0e090d0201140516dd0203000016bd2000051d01f302372f12050217010d030502020c0515f11200051f01cb0201000015970205022f05120208020b14061909100e0515931a00051d0189023a3706010b0b021302032d0201090a0201031205158502030000158102241702010a0e0b06040201181a080c010101120514ff0203000014f3021e020c0c040c20110601300205020808100502000014df020155002f0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2071 0xff302000dc52af1098613ebafd5e4930982a1a6fefd06cebac7a1b10380e0b7d4ff01e6ed87e69978f68a978736fbbee7c920fda5d7df0aff8cc7f509ece98ca709cea3d8c703a4a3848d039a8bf2ed01f68791db72cfafd53ec2c1fd2393a78d61001101b2018bdd8d67f6f128dcc509000701b2018dcd02001101b201c501001a01b201f201000607a101cd2af9098613f78c9293cb0987cbab94c506d2aedbb1990382c3e3dc9701e7f5bbeac179bdc3f4df379bfbfaf12190e3fcf70b85cbfefd09f2d28bff09d3fad29f03a69baed5039bfe9bb54b000601b201938cdd03001a01b201afd567f6f128f4cd08000701b201949502001101b201cd01001a01b201e701000601b201d32aff098613fff1bfb795098bcaeea4db06d5a5eabd870383eea4e1c901e8dbe2eddf79f38f9b8137b4a9e9af219fb2d8e90b8abbc8a309f780ebe109d89bedc103a7d5cecb039db3f9eb4b000601b201c5f2c303001901b2018cedcb67f6f12986d309000701b201998b02001101b201d301001a01b201df01010000000dd92b8509861488d6ecdadf098fcab1b4f106d89cf9c8f5038598e5e6fb01e9c289f0fd7aa8dac1a337ccd7d7ed21ae81b4db0b8fab91c909fbafcbc309dcbd88e303a98feec1039ee9d8a152000501dc0173f8d8a904001a01dc01abc167f6f12998d908000701dc019e8102001101dc01d901001a01dc01d70101000078141c0a0d16031813040102030a0406100000000e1d150102301102052f01010c26000a0f92010ddf2b8b09861491bc99fea90993c9f4c58706db9488d4e30386c3a6ecad01eaa8b0f49b7adea5e7c537e585c6ab21bcd090cd0b949adaef09ffdeaba509e0dea48503aaca8eb703a09fb6d74c000501af0174abbe8f04001901af018de9b767f6f129aadf09000701af01a2f702000f01af01210ddf03001a01af01cf01000502db01b902000df12b9d0986099fc8bdf5c906e3f9b5f8ad038ac2e9fcc301ecdba5fdf57bff87daab38ae8f91e521e8bca4a30ba2e9b6e10a8ceacacb09edc1f5eb03aef8ee9903a4c0d1f949000601ac01c3efc103001a01ac01a39967f6f129e0f108000701ac01b1d902001101ac01f101001a01ac01b801020000000df72ba3098609a3c88185df06e6f0c5849b038bedab81f501edc1cd81937cb4d380cd38c6bd80a321f78b80950ba7d980870a9199aaad09f1e3918d03b0b38e8f03a5f6b0af4c000501af0175f6d5a704001901af018fe18f67f6f129f2f709000701af01b6cf02001101af01f701001a01af01b1010100000fad02000dfb2ba7098609a69d8390c306e8eacf8c8f038cdf8185c101ee85e783a77cd8afefb938d6dbc9f72280ea92e10baaf8dbcb0a948dea9909f4cecdf903b1afa3b303a6efc4d34f000601af0198c3eb03001a01af018ab367f6f129fefb08000701af01b9f302001101af01fb01001a01af01ac01000502e201ab02000dfd2ba9098609a7c7c495f506e9e7d49089038d97ec87a701eea7f484b17cea9ea6ef38deeaeee12285d9dc870bacc8c9ad0a95c88a8f09f684acaf03b1edae8503a7ac8ee549000501b30176a9bb8d04001901b301909f8567f6f12a84fd09000701b301bbc502001001b3010dfd02001a01b301aa01000807ea010f9d02000e892bb5098609afc6cab6a106efd5f2a7e5038fecee928b01eff4c28aed7dd5b4f3b3398fc6cbdd22a2f793eb0bb6a7dbf90a9ea5c9d309fec6e2f303b4e1edf103aa97cbd101bbc7c5f7778f86d93ec2c1fd57000501a90186c0c503000d01a901919af167f6f12aa98909000701a901c5b102000f01a901200e8903001a01a9019c01000501a9019102000e932bbf098606f4c78bbbc7039289859b8901f19f83909f7eaedd88c139b89383ef22bba582a90bbeb780e30aa5c8e9a10a85d3bb8103b798a38b03acc6beab01bc9cd89777e3db833edef2dd50000501a9018e9fa503000e01a901828b67f6f12ac79308000701a901cdcb02001101a9019301001a01a90190010200000f8302000e9f2bcb098606fab5a9d3a30394de87a5ed01f2ebd196db7f99f3d58539e8eee0eb22d8c2ba8d0bc89693af0aaea6a8e50a8e95f1c503ba8ce2f703afb1fb9701bdbcaab378c9a6cf3f948e9156000501a9019ce0f903000d01a90192fdf767f6f12aeb9f09000701a901d7b702001101a9019f01001901a9010f8202000501a901fb02000ea72bd3098606fea9bde38b0396c1b3ad8501f3f4859b837fe1adb2dd3a89abf49322ec80dfa50bced5cab70ab48fa8bd0a93eceb9d03bc858dbf03b1a4a3df01bea6e19b798d83d73fb7cb8950000501a401a6b7b103000d01a40193d0bf67f6f12b83a709000701a401ddff02000f01a4011f0ea703001a01a401fa01000501a401e902000eb72be30986039a888bbbb501f684eda3d30180f0a0ee8d3acaa69ae32392fda9d50bdbd4b8c70abfe1a7ed0a9f9adecd03bff5e2cf03b588f4ef01bffbceeb7a94bde73ffec4f94b0005019801b9e4a103000d01980194f5cf67f6f12bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b00060198011e0eb703001a019801e8010200000edb02000ec52bf109860181eda5f2873b83919cc923b58aaadf0be783b8f50ac9f987a70aa992f3c703c3a8ad8d03b8b0fbed01c1b5eee17b8b80d53ef4daeb1cb5c0f311cadbc308f79bdb0487d2b502b7e4d30196868d67f6f12bddc51f85a912def90bf6cd069fd302e99b01da8b71c333cd1efb1c0ec50aa90a890983038101e701a5694d372321150f0b07050301130eda0102019b000630010ed5021014140b01101f06030106020c050ed1020b04050c0c04030d10140b010d02010110050ecf020500000107008130003d0101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block47 (.nil))
      28 2460 0x11b502000ccd29f909861ee39cff84fd12bbc4cc9ccb08b2aae8bbc50693ec99b49902e68ea2e99701d6eefba5c170c6a899df3394a9c5f11ed8ffa9f70a9dd58dfd0995c290ff08f98bb79f03879685d502fdd992b501eada83b35b000a01b901c7e99f03000901b9018aa1a903000601b90186d571dae725f3cd1f85a916defb0e000701b901b98702000601b901811efb220ccd06001a01b901b401000606b001d329ff09861ef1f0cac0a312c4a9f9c09508b6aaabcbdb0696e3a8c08702e7b8e3eec901d7d5a2a8df70fbf3c08133acd7b4af1ee7ce85e90aa2c4d7a30999f0f0e108fdacd2c10388d0a5cb02ff8ef0eb01ebc9e3ad56000a01e901d8e002000a12a4018cd6f703000601e901c4cb7290f92685d31f85a916e9e50e000701e901bad902000601e9019f1efb220cd306001a01e901a901010000130402270a280304011008160104150110000000130302181404181201030212060513061201122c000a0dd4010cd52a8109861ef6e1e3d48512c7a188cc8308b7d4ecd18d0697e0adc48102e7f1cef0af01d7f7afa9e9718de1f7b733b4e6d9991eecbdcf8f0aa494c585099bab90d708fee2b0f703898eb09d02ffcbbafd01ebef83ab57000a01d201deb2f703000901d2018dbe9103000501d20182d99d72a2ff268bd51f85a916edb30f000810bb019f01000601d201a91efb220cd506001a01d201a50101000005180b070145010111260d0301020e1400070c8301119b02000cdb2a8709861f85b5af8fab12d086b5efcd08bbd4afe1a3069ad7bccfef02e99c8ff5e101d8ddd6ad8771c3ad9dd933cd94c7d71efb8cab810aa9848eab099fd9f0b9098383cc99038ac8d09303818199b301ecdee3a55b000a02f501efaa9903000901bc018ff3df03000601bc01979372d991269ddb1f85a916f89d0e0008109b01f101000601bc01c71efb220cdb06001a01bc019a01020000118902000ce52a9109861f9debacf29512deda81aaf308c2a8f4fc9d069fc8d5e3d102ebb8a6fedf01da8897b2b9729cd5b2e733f5e0ffe91f93ba99bf0ab193b39509a6fd9087098a90a4a7038cff85ad0383b08c8d01ee99839b60000a07a5018bc602000a05ef0193f7e103000501b90183fead73b3af26bbe51f85a9178aa30f000701b901bfcf02000501b9013ff91efb220ce507001901b90111880200050bfa010cf92aa509861fced7a8b7e912fc8198a1bf08cfd1ffb29106a9ab888b9502eff0d590db01dcdd99bd9d73cfa5dd8334c6f9f08d1fc495f6bb0ac1b1fce909b5c3cfa30998a9d4c30391ebefe103888df1c101f18dc38757000a01bd01d2dbe303000901bd019bffe503000501bd0185cce174e7eb26f7f91f85a917aeaf0f000701bd01ab9902000b01bd01f901001a01bd01e501000802f601000cff2aab09861fddaaf3f38f1384e6c5c58908d3d1c2c2a706aca297978302f19b96968d01ddc3c0c0bb7484f183a534dfa7decb1fd2e4d2ad0ac6a1c68f09b9f2af85099ccaefe50393a68fd70389c3cff701f1fda38158000b0ab7019ec502000901b9019eb5b303000601b9018ad7759dfd2789ff1f85a917b9990e000701b901acdf02000a01b9010cff02001a01b901db01010000000d832aaf09861fe78da69ad3138ad4e3dce508d6a6c4cd8b06ae9ca19ef702f28cec99d901de87dac2cf74a8cdf29134efc6a89f1fdcc3e4f90ac9c1a1d309bce6eef1099fb6acd10394a2a4fb038abce49b01f2c7e2fd5d000a01c001eea0b103000a01c00183e702000601c001b3fb75c2892796831f85a917c0b50e000701c001ade302000b01c0018301001a01c001d5010009069101d302000d852ab109861febfebfaeb5138dcbf2e8d308d7d185d2bd06af99a6a2f102f2c5d79bbf01dea9e7c3d974babca9c734f7d5cd891fe1b3ae9f0acb918fb509bea18ee709a0ec8b870394e0afcd038af9aead01f2ed82fb5a000a07be01f3e1a703000901b601a0eb8103000501b60186c8cd75d48f279c851f85a917c4830f000701b601aea502000901b601220d8503001a01b601d20102000010ad02000d9d2ac9098613b0e1a7f6fb08e7cf92939506baf5e2d2a902f7efdbb18701e1c383d0d17690e9c2cf35d98d8781209bee9de70adecfb4cd09cfdc8def09b1f0f88f039ac9afa50390d0a88501f6ac82e35a000a01ba01b5ecaf03000901ba01aac1b903000601ba01c0a577acd727e49d1f85a917efab0e000701ba01b4bd02000b01ba019d01001a01ba01ac0102030007039b01a702000da12acd098613b6cfc68ed708eaa4949df906bcefecda9d02f8e1b1b4d301e2879dd2e576b4c6b1bb35e9abd0d520a5cdb0b30ae1ef909109d2d0cddb09b4dcb4fb039bc5c4c90391c9bca901f6f6c2df54000a01e101c0ee9b03000a01e1018fed02000601e101e9c977d0e327f0a11f85a917f6c70e000701e101b5c102000b01e101a101001a01e101a60102000005100818120608070401010201181701060f0301140000002504370d05060c06280305010c2a000a05d9010da32acf098613b9c6d59ac508ebced5a3ab06bdecf1de9702f99a9cb6b901e2a9aad3ef76c6b4e8f135f1baf5bf20aabcf9d90ae3befdf309d48aedd109b69293b1039c83cf9b03928686bb01f79be2dd51000a01ba01c6af9103000901ba01acf78703000501ba0188fe9b77e2e927f6a31f85a917fa950f000701ba01b68302000b01ba01a301001a01ba01a30101000001070081109502000dad2ad9098613c89aa0d5eb08f2a39abea506c2de8af1f902fbb6b3bfb701e3d3ebd9a1779fdcfdff369a87add120c2eae8970aebcea2dd09dbae8d9f09bd9eebbf039eba84b50394b4f99501f8d682d35e000901b30124e1f3df04000901b301b0fb8903000501b30189e5b578bd872894ad1f85a9188c9b0f000701b301b8cd02000b01b301ad01001a01b3019401000502e5010db92ae5098613d9e4fb9cff08faa2a0ded106c8cca989d502fe8bb5ca9b01e5a0b9dfdd788af3cac336cae38acd20e0889ffb0af5adb5a909e48bcce309c5e1a28303a1aec4a10397a0b68101fab5c2c70185fc9fd53ec2c1fd23e389c15e000801b50105a4ff8504000601b501e1a179a9ab28b8b91f85a918a1ef0e000701b201bbd902000901b201210db903001a01b2018301010000108102000dbb2ae7098613dcdc8aa8ed08fbcce1e48306c9c9ae8dcf02fec4a0cc8101e5c2c6e0e7789ce281f936d2f2afb720e4f7e9a10af6fda38b09e5c5ecd909c79780b903a1eccef30397dd809301f4d1b3a571fadbab3ec2c1fd22f9abf31186c0c508f79bdb0487d2b502b7e4d3018af5f35aef9b28bebb18a5bd0cfdcd069ad503bc9b01d8dd71c333cd1efb200dbb0aa90a890983038101e701a5694d372321150f0b07050301131080010201b500350101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block48 (.nil))
      27 2117 0x70c3a2c06121501020c010c0c0000001301040201112d0f10033c0b011d000d0ddd018729b309861db8a38ed19711d4fbbbfdc10883db83feef05f1d3e9a9eb02d6c981aaa501cdc5b3ffe36bd58f85fd30f892bcf31daebea4c509e4ea8c9708e2cbb3dd08c7b2cebd02f699919f02ed90efbf01e0c2a3f96686edb75a000501b70182a4bd03000901b701ee859b03000501b701b49f6ce39524a1871f85a915e0d10e000701b701a5f502000601b701a31efb220c8706001a01b701c901010000000c8d29b909861dc6f6da8cbd11dde0e9a18b0887dac78f8505f4caf8b5d902d7f3c2afd701ceabdb83816c8adaac9f3190c0abb11dbd8d80b709e9d9d5bd08e6fa93bf08cbd3e9df02f7d3b19502eec6cdf501e1b283f366b9d39d61000501ba01939bdf03000901ba01f0bae902b7e4d37cf2956d99a724b38d1f85a915ebbb16000701ba01a7c702000601ba01c11efb220c8d06001a01ba01bb0101000012b302000c9129bd09861dd0d98cb48111e3cf87b8e7088aafc999e905f6c582bdcd02d8e598b3a301ceeff585956caeb79b8b31a0def5851dc6ec938309ecf9b18108e9eed3ab08cebfa6cb02f8cfc6b902efbfe29901e1fcc3ef66dbc1e164000501ce019ec0cb03000901ce01f2899d03000501ce019bb96dbdb324bf911f85a915f2d70e000701ce01a8d302000601ce01d51efb220c9106001a01ce01b2010200000e013302060d0514012e1b030c12000704c40112a502000c9729c309861ddfacd7efa711ecb4b4dcb1088eaf8ca9ff05f9bc91c9bb02da8fd9b8d501cfd69c88b36ce482c1ad31b98ce3c31dd5baeef509f1e8faa708ee9db38d08d2e0c1ed02fa89e6af02f0f5c0cf01e2eca3e9678ea7c75f000501ba01afb7ed03000901ba01f4beeb02b7e4d37dd9af6df3c524d1971f85a915fdc116000701ba01aaa502000501ba013cf31efb220c9707001a01ba01a401000501ba019302000c9f29cb09861df2f1bcbeaf11f890f18be90893d990bfc705fdb0a5d9a302dbf385bfed01d0ded08cdb6dabbc9f8531d9c9f6eb1de8f9948d09f8a8b1af08f486b2e508d8b7bbc502fc8290f702f2e7e99701e481a3e167d284cf5e000501ba01c681c503000901ba01f7dbd303000501ba01abf76ebbdd24e99f1f85a9168bf90e000701ba01acbd02000601ba019b1efb220c9f06001a01ba019201020000128b02000ca329cf09861dfcd3eee5f311fdff8fa3c50896ae92caab05ffaaafe19702dce4dbc3b901d1a2ea8eef6dcf998df131e9e8c0bf1df2d8a6d909fbc88cf308f6faf2d108dba2f8b102fcfea69b02f3e0fdbb01e4cbe3dd67f3f39364000501d001d1a6b103000901d001f9aa8702b7e4d37ed59b6edfe924f5a31f85a916939516000701d001adc902000601d001af1efb220ca306001901d001128a010200000101101637021918020c050202020e15000807ec01f902000cab29d709861e9098d3b4fb1289dbcbd2fd089bd896dff306839ec3f0ff02dec887cad101d2ab9e93976e96d2ebc9328aa5d3e71e8696cbf10a8287c3fb08fce3f2a908e0f9f28902fef6d0e302f5d3a68301e5e0e3d568b7d09b5e000501ba01e7f08903000901ba01fcc6ef03000501ba01a7e36fa881258dab1f85a916a1cd0e000701ba01afe102000601ba01d71efb220cab06001a01ba01f80102000011f102000caf29db09861e99fb85dcbf128fc9e9ead9089ead98ead7068598cdf8f302dfb9ddce9d01d2efb895ab6ebaafdab5329ac49dbb1e8ff5debd0a85a79fbf08ffd8b29508e3e5aef502fff2e68702f6ccbaa701e6aba3d168d9bedf3ec2c1fd22f394f56c000801b80104fe95a302b7e4d37fd1876fcc8d2599af1f85a916a8e917000701b901b0ed02000501b9013deb1efb220caf07001a01b901f001000506b4010cbd29e909861ebc93b5e6ed12a48bd3bddb08a7d6e090b5068c83f194c902e2c7cadae701d4de939cf16fb7b4deaf32d3af9fa11eb282dfc70a90d69fed0989f091cf08edddc3ef0383a5b0c502f9f4c1a501e8b083c357000a01e9019ad5ef03000901e90183e7d903000501e90180e1c570cab725c3bd1f85a916c28b0f000701e901b4d702000601e901b11efb220cbd06001a01e901d3010100003005120513100202020101011811070d08020101140000000f0102010b0f27112b03151404010e2c000a04d2010cc129ed09861ec5f5e88eb112a9f9f1d5b708aaabe29b99068dfdfb9cbd02e3b9a0deb301d5a2ad9f856fdb91cd9b32e3cde8f51ebbe1f2930a93f5fbb1098ce4d1bb08f0c980db0384a1c5e902faedd5c901e8fac3bf57000a01bc01a5fadb03000901bc0185b68d03000601bc018ae970eec325cfc11f85a916c9a70e000701bc01b5e302000601bc01c51efb220cc106001a01bc01cb0101000011c102000cc729f309861ed4c9b3c9d712b2df9ef98108aeaba5abaf0690f58aa8ab02e4e3e1e3e501d688d4a2a37090dcf3bd32fbfbd7b31ecab0ce850a98e5c4d7099193b19d08f4ea9bfd0385dbe5df02fca3b3ff01e9eaa3b960000a01d601b6f1fd03000901d60187ebdb03000601d601c8df71a4d525e1c71f85a916d4910e000801d601b501000601d601e31efb220cc706001a01d601c0010200000a0e03020112060414120610051b061218011218000701c10111bd02000cc929f509861ed9baccddb912b5d6ae84ef08afd5e6b0e10691f28faca502e59ccce5cb01d6aae1a3ad70a2cbaaf333848afc9d1ecfa097ab0a9ab5b2b90992cdd19308f69ffab3038699f0b102fcdffe9101ea8fc3b70185fc9fd53ec2c1fd23bcc4b31186c0c508f79bdb0588d2f502b7e4d30181ddb171b6db25e7c91f85a916d7df0cfdcd069ad503b7fb01d8dd71c33eed1efb220cc90aa90a890983038101e701a5694d372321150f0b070503011311bc010201ba002f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block49 (.nil))
      26 2493 0x6040201020a0c47021444096d0c0e0000000f0c040301012f10090e060102010e092e0201011427000b07ea01a728d309861bcde9d79cb710c8a5e7c4a10beabfc9f9f307c3e2d1fc8f05c2e1f7ec8b03f8eac3a8d102c1a0f0d48501c0e0c3cc8364fbdaa1dd2df2b4d5931bc4d2e6a50996f0f7b7089cdfb7bd08839f9a9d02def592bf02d6b588df01d2c6a4d95fda90d766000501c001f3b09d03000901c001c7abbb03000501c001d5bf67f6f12280a71f85a914b3b109a2ff069ad5038bd517000601c001c31efb240ba706001a01c001d70101000014cb02000bab28d709861bd7cc89c3fb10ce9485dbfd0beed7baf8c707c6b7d486f305c4dc81f3ff02c292c6d7d101c1a4ddce97659fb790c92e82d39ee71bceb1f8f1099a90d2fb089fd3f7a908868ad78902dff1a7e302d7ae9d8301d390e4d55ffbff9b3ec2c1fd1ffed58972000901c001c8f9ef02b7e4d374fee367f6f1228cab1f85a914bacd09a6a3069ad5038ce11f000601c001d71efb230bab06001a01c001050c9e0114c502000bad28d909861bdcbda2d7dd10d18b94e7eb0bf0e3b3b7f107c7e2958ca505c5d986f7f902c2cbb1d9b701c1c6eacfa165b1a5c7ff2e8ae2c3d11bd3a1c297099be0c0dd08a18e979f0887c0b5bf02e0afb2b502d7eae79501d3b684d3608cf6bd65000501d40184a7bf03000901d401c9e18903000501d40193b567f6f12292ad1f85a914be9b09a7f5069ad5038da717000601d401e11efb230bad06001a01d401c40102000009040332185f130f0d120a1711000803910114b102000bb328df09861beb90ee938310d9f0c28bb50bf7879cf5ef07cbe1d89cbb05c8d09683e702c3f5f2dee901c2ad91d2bf65e6f0eea12ea390b28f1be1f09e8909a0d08a8308a5bcf781088be1d0e102e1e9d2ab02d9a0c5cb01d4a5e4cd60bfdca365000501bd01959ee103000901bd01cc96d702b7e4d375d1ab67f6f122a4b31f85a914c98509aceb069ad5038ef91f000501bd0138ff1efb230bb307001a01bd01b00100050f95010bbf28eb09861c88b88589cf10ebbb9cd2c90c83ceeff1eb07d3e0debce705cebeb49bc302c6caf4e9cd01c3f9dfd8fb66d287bae52ed3ec8f8b1bff8dd5ed09aaaf9ccf08ae9ab6c50894a487a502e4de929702dc8c82b701d685a4c161a5a7ef61000501d301b78da503000901d301d181f302b7e4d376cd9767f6f122c8bf1f85a914ded909b6d7069ad503929d1f000601d301bb1efb230bbf06001901d301148b010100002101021533050e03024601020c13000b099101c928f509861ca0ee82ecb910fa8ee88def0c8e8acaaebd07dab5a3d7e105d3afcdafa502c8e78bf2cb01c5a4a0dead67abafcff32efcb8c79d1c97bbc4ab09b2bec1b908b5bdd693089bb0dfb302e794c7b102debaf59101d7bfc4b761f9fc9960000501bd01d3a9b303000a01bd0185f502000501bd01b4b168b3db22e6c91f85a914f0df09bef1069ad50394fb17000601bd01ed1efb230bc906001a01bd01ed01000601bd01cb28f709861ca5df9c809b10fd85f799dd0c9096c2ede707dbdfe4dd9305d4acd2b39f02c99ff6f4b101c5c6addfb767bd9e87a92f84c7ec871c9cab8dd109b48eaf9b08b6f7f689089ce6bde902e7d2d28302def7bfa301d7e4e4b5628af3bb60000501bd01d8fbe903000901bd01d5ed8f03000501bd01c98368c5e122eccb1f85a914f4ad09c0c3069ad50395c117000501bd0139f71efb230bcb07001a01bd01e701010000000bcf28fb09861cafc1cea7df1182f495b1b90c94aeb3ecbb07deb4e6e7f705d6a6dcbb9302ca91ccf7fd01c68ac7e1cb67e0faf6952f94e6b5db1ca68aa09d09b7ae8adf08b9ecb5f5089fd1fad502e8cee7a702dff0d3c701d8afa4b162ace1ff67000501c001e4a0d503000901c001d7bbc302b7e4d377f2a768e9ed22f8cf1f85a914fbc909c3e7069ad50396cd1f000601c0018b1efb230bcf06001a01c001db0101000013d702000bd128fd09861cb4b2e7bbc11185eba4bda70c96baacabe507dfdfa7eda905d7a3e1bf8d02cacab7f9e301c6acd4e2d567f2e9adcb2f9cf5dac51caaf9e9c309b8fdf8c108bba6d5eb08a187d98b02e98cf1f902e0ad9dd901d8d4c4af62bdd9a16a000501c001e9f38b03000901c001d8a2dd03000501c00186f968fbf322fed11f85a914ff9709c5b9069ad503979317000601c001951efb230bd106001a01c001d601000501c001cb02000bd5298109861cbe9599e385118bd9c2d5830c9ad29daab907e2b4a9f88d05d99debc78102cbbc8dfdaf01c6f0eee4e96896c69cb72fad94a4991cb4d8fc8f09bc9dd48508be9b95d708a3f395f702ea89879d02e1a6b1fd01d99f84ab62dfc7e53ec2c1fd20f597f76c000901c001d9f19103000501c001b09d699fff238ad51f85a91586b309c8dd069ad503989f17000601c001a91efb230bd506001a01c001ca0102000013bb02000bdb298709861ccce8e59eab1194beeff8cd0ca0f686e8b707e6b3ed88a305dc94fad2ef02cce6cf82e101c7d795e88768cc91c2d92fc5c292d71cc3a7d88109c18d9dab08c2c9f5b908a894b19902ebc3a79302e2dc90b301da8ee4a56392adcb6a000501d701868f9903000901d701dca6df02b7e4d378ee9369d691239cdb1f85a915919d09cdd3069ad50399f11f000501d7013ac71efb230bdb07001a01d701ba010200001004161a1811060114040f090e0802011016000a04b8010be7299309861cea8ffc94f711a689cabfe10cadbdd9e4b307eeb2f3a8cf05e28398eacb02cfbbd18dc501c9a3e3eec369b7a88f9d2ff69defd31ce0c58fe509caecaff708cba7b4fd08b0d6e7dd02eeb7e6ff02e5c7cd9f01dbeea49963f7f99761000501ba01a7fddd03000901ba01e191fb02b7e4d379e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601ba01831efb230be706001901ba0113990101000012fb02000bf3299f09861d87b7938bc311b7d4a586f507f6b1f9c8fb05e7f1b782a702d290d398a901caf0b1f4ff6aa2bedbe130a6f9cccf1cfde2c7c909d4cbc2c308d484f4c108b9999ea102f1aca6eb02e8b38a8b01ddcde48d64ddc4e365000501ba01c9eca103000901ba01e5fd9702b7e4d37ae5eb6baed923e4f31f85a915bcc516000701ba01a0b902000601ba01bf1efb220bf306001a01ba01fa0102000012e702000bfb29a709861d9afbf7dacb11c3b0e1b6ad07fbdbfddec305ebe5cb928f02d3f3ff9fc101cbf8e5f9a76ae9f8b9b930c7b6dff71d91a0ece109db8af9cb08d9edf49908bef097f902f3a4d1b302eaa5b2d301dee2e48565a1a1eb3ec2c1fd21e0b5f91186c0c508f79bdb04e999ff02b7e4d37bb8b36bf6f123fcfb1f85a915cafd0cfdcd069ad503a2d101d8dd71c33be71efb220bfb0aa90a890983038101e701a5694d372321150f0b070503011312e6010201bd00310101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,2,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 186 0x10830200050601f50100050601e90100050601e10100050601d90100051c01d1021537270204021d0f1202040302010e050200000fbb1700050601b30100050601af0100050601ad01000521019f021c181301090807181005030f0107010110050f9d020300000f93020100000f852200050601fd0100050601eb0100050601dd020100000ed7020a033305135d142008290a050ed5020300000ed30204051815070c0701111f11040210040104011205023200450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,2,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block51 (.nil))
      36 301 0x11f30200050601d70100052001cf02731b150401270206011818020b04030201021400064901c30100052301bf02122118090804010101160213050211010104120511bd1800053d01b70100050601ad0201000011a9020503071813030206110154241810080c010c1205020000119d02090a0a01044810041e0a020b0c05119b02030000118b3800050601e90100051d01df021d0610050c240413020205450c0510dd1200052301d70100052301d5021f18180f0206191104020d02030401010101120510d31800051f01af0201000010a902050802436918130501180c0605020e0510a71a00053701a502320327021e011701090404020301010110050200001097020f02071038160101180f0503010e0201020203011405109502030000108502013a00450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block52 (.nil))
      36 230 0x14b50226290d1302031613060d01010a010e0514b102030000148f1b00051f01f102030401451b1901111305050101010e0513ef0203000013eb1a00050601df0100050601d90100050601cf0100050601bd02010000139d02030809070c0c1873050e220216010e05139b1a00054a01fd0100050601e90100051c01cd021a03071827080c3c0509030501030e0502000012bf1700050601b50100052201a7020f0101010101120a1301018f2d07090c01100512a502030000129502010000128d0201000011fb020f010103090c0318167a200e0f090201100511f902034000450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block50 (.nil))
      28 2888 0x18e5020004000601db0119a8e1f1fabf0f98baddfcd90aecf38ca29b12000c01c90103cefbd9b68906000601c3010295e3e8ed9f06000601bd017ea1de9ab105000501b8013af692aeb905006801b3012801001b01b30118e4010cbd024bfaa5d5efbd0aaf27db098606f3ec93b8d7058893c9fef302a6cedbe89d01b0e2b78bab5ccbf8a4b52a8b9fb3bb19a0acb8bd08b5b9bdbf07c5b8bc9507ae86f8f502c1e8948702ba82a8a701c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd6b000501dd01c0fd956aff8768b3a75dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6ee333eb1e9b210aaf2a001901dd010cb2010400000007000601e20119fbe69dcac10fcaa3dec6a70b90be8cd6e5078abee594a918000601ca0103daea849cf706000601c401029cf2e8f7e106000601be010181bfe9f0cf06000501b8013cb7b1b4c705001901b30105038f015001ae01290ad103001a03bd01b1010bdb024df3b2d8dfc30ad127fd09860598e19fc28d02ae94f786e301b5a6949dd55efbcdd2cb2b95a3a5c519f39596c308d18787c107de96daeb07c698be8b02ca87c8f902c28894d901c684c5af5000060aad0181c1e51e80d88b1280b4ed09b789b305d7c09702c999eb6dddf96b89d95ff8f31ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951e9b200ad13e001a03b901d80100090d9101060290011a8ab9e985e70fd3898be9f10b96e1f694e3078ebea8a4bf18000601f80103dcf5fcdca106000601f201029e93caeac706000601ec01018288f3bc8906000501e6013cd9beb5d105001901e1010503d3010a01dc010506ea010501d70101c28bc58905000606ea018e89f68b018ad1b1ab09000506ea015ab4ee87589cc2a708000506ea01a6e1e340d9978307000506ea01adfcd903003501aa013301001b01aa011795010bcb024e9fadbb91b50ad728830986059bd8aecdfb02afbfb88c9501b68cbba0f35fb198f8ed2badd194831a81e3f2b508d5f6d0e707e2c5bacd07cab9d9ad02cbc1e8ef02c3bdf38f01c6f4a5a95ab4ee8742a6e1e31e91cfad128ac99b61000501f701a78bab03000501f7019bef67f6f1208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31efb1f0ad723001a039b01ca010300000e0604161a1008080b020201161703020c090101141a000a0397010601de011a998db4c18d0fdbeeb98dbb0b9d85dfd2e10792bdebb4d5059ecfbdd9e903df81f59bcb24000601ba01029fb4acddad06000601b4010182d1fd87c306000501ae013cfbcbb6db05001901a901050397014c01a401280add03001a03d501f9010bbf024ecba89dc3a70add2889098602b0e9f991c701b6f2e2a4915fe6e49f8f2bc5ff82c11a90b2cea708dae69a8d07e6f49aaf07cedaf4cf02ccfc88e502c4f3d1c501c7e485a35ae7d3ed42cc81e11ea2c6cf1294ddc95a000505aa01a9c0f902b7e4d36ed9e567f6f120a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1e0add2b001a03d601bc01000506bd01010101011d1316601a1107160416010f000b0ee70106029c011aacd29990950fe7caf5bcf30ba5b5c1d0890797e7efca9d05a2c3d1e9d103e1e795f08324000601f80102a18ad9f6b506000601f2010183b3b4c1bb06000501ec013da987b89305001901e70107a9e5ddd305000a01e20102b8ccc9f105000601dd01c489fcbb01bbc7c5f7018fc49681018c878fe113000501c9015babb0f5599095d555a0c2d942fdd78941adfe1300050cc6012fec87ab2ed7dacb2cd48ac71eb990a71ddadcc714003101a501360ae503001a02f901d5010bab024f85f6cbb0bf0ae52891098602b2cda598df01b7fb96a8b960ae9dfce72be6bc95e91aa3f0f3bf08e1a5d19507ecdd9a8707d4b1eea702cef4b3ad02c6e5fa8d01c8f9859b4a000604bb01fdd7891eb990a712a2a3b109ab928f04acdde102c5f9a76facad6cd38d20b9e51f85a913bca30cfdcd06bee102f9cf01e2c971c335f91efb1e0ae53b001a02e701aa010300000006000601d9011ad8ccfbc2871081fafda7d10bb8a0fe8a8307a3e6b8fadf05aba8ff8d9b03e88affae8102b6cce8a8f502a4ecffcee701baae8bb29301858ed1a3e961ceffefcd3e8faebbb14600650193012701001b0193011689010b8f025089e6f2c6950af728a309862cafc5e1a31acfdd879508eff4ad8707f9e9b9ad07e195c08d02d3a3938f02cb8795af01cbc8a5895cc3e2a7429b84a31eebf68d1287afdb4a000501d401b3fecb02b7e4d370e68f67f6f120eff71f85a913dce10cfdcd06c9cb02fec501e5c371c336d31efb1b0af72b001901d4010b8401030400070594010b8128ad09861af182f9a4f11090cec8e2f70bc2dcd8c6d507aabafe95d905b09a98a0fd03ebc9c897c702b8e8ffb1f302a6f8f88e9101bbd8ccb7c5018688b6cc9f62a8a884db2cd89299b51ae88af5d308f883d1f108818cd8fb07e8a2989b02d5d9c8a902cdb6888901cd82c4ff6f000501cd0142d7ceb51f88929b1297f2bd0c000501cd01b882cd02b7e4d371cda967f6f1218e811f85a913eee70983e9069ad50381a31f000601cd01851efb260b8106001a01cd01e10101000015ad02000b8f28bb09861b939ba9af9f10a590b2b5f90bd1b0a481fb07b3e4c5bbb705b785bbbcd303f0bae1aba902bbf6ecbebd02a9f08799ff01bdc7a7bf8b63a5ad88d52d90fd9b9b1b8a97f6dd0983b2d29f088ba4b8b507f29aad9502d98c92e702d0de8f8701cf87a4f10185fc9fd543acb69b1fafd39512af83930183000501df01bdd58302b7e4d372dde767f6f121b88f1f85a9148889098fa7069ad503858d1f000601df01cb1efb250b8f06001a01df01ac010200001b020106121818150101191206020c0604011218000b0587019328bf09861b9cfddbd6e310aafed0cdd50bd5c89580cf07b6b9c7c69b05b8ffc5c4c703f1edb1d5c502bce8c2c28901be8bc1c19f63c989f7c12da19be4ef1b93f789a90986d2ade3088e98f8a107f585ea8102da88a88b02d1d7a3ab01cfd1e4ed5eb0e88366000501e001baf88103000901e001bfa3b703000501e001878b67f6f121c4931f85a9148fa50992cb11000501e0019901000601e001df1efb240b9306001a01e0019d010100000a180e324e15021a0129370e22010e00000017000601cc010000159702000b9528c109861ba1eef4eac510adf5dfd9c30bd7d48dbff907b7e488cbcd05b9fccac8c103f2c6d9ead302bda1adc3ef01beadcec2a963daf8aef72da9ab89d91b98e6d2cf0988a29bc5088fd3989707f6bbc8b702dac6b2dd02d293edbd01cff784eb5ec1dfa56d000501ca01c0cab703000901ca01c08ad103000501ca019bdd67f6f121ca951f85a91492f309949d069ad50386df17000601ca01e91efb240b9506001a01ca01960102000001070081158902000b9928c509861babd1a7928910b3e3fdf19f0bdbebfebecd07bab98ad6b105bbf6d4d0b503f3f9aa94ef02be9383c7bb01bef1e8c4bd63fed59de32db9c9d3ad1ba2c5e59b098bc1f7890892c7d88307f9a785a302dbc2c88102d38d81e101d0c1c4e75ee3cde974000501dd01cbefa303000901dd01c1d98502b7e4d373c58167f6f121d6991f85a9149a8f0997c1069ad50387eb1f000501dd0137fd1efb240b9907001901dd011588010200001422050f0201191304191809030902021017000a01ca010b9f28cb09861bbaa4f2cdaf10bcc9ab94e90be28fe7fccb07beb8cde6c705beede3dca303f685a2d49902bfbdc4cced01bfd88fc7db64b4a0c4852dd1f7c1eb1bb194c18d0990b1c0af0896f6b7e507fdc8a0c502dcfce7f702d4c2e09701d1b1a4e15f96b3cf3ec2c1fd1fdce6c51186c0c508f79bdb04c48ed302b7e4d37482f767f6f121e89f1f85a914a4f9099cb7069ad50389bd01d8dd71c3389b1efb240b9f0aa90a890983038101e701a5694d372321150f0b070503011314f3010101c000310101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1321,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 180 0x10830200050601f50100050601e90100050601e10100050601d90100051c01d1020d04270408180b0c0139070305011000057a010fbb0200050601b30100050601af0100050601ad0100051d019f02060d0c1c700f0903013413020c050f9d020300000f93020100000f851e00050601fd0100050601eb0100050601dd020100000ed702071408271605010c350502020c050ed5020300000ed302113605080b1205012c040104080d0e05023000450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1321,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block55 (.nil))
      36 289 0x11f30200050601d70100051a01cf021a16670e021306160e0401080c0f00054301c30100051f01bf020a0e5304070105141703021101030e0511bd1400053d01b70100050601ad0201000011a9020d06073f1c0101022e03090205060102180005019601119d021601140504201d020101032c07160e05119b02030000118b1b00050601e90100051f01df0213011d0e0b290718180b090102020e0510dd1400052101d90100052101d50207071305301601071211061303020101100510d31600051f01af0201000010a90207072325130202130518050d07010e0510a71a00053301a5020a020a0101180f091619121f09020d011005020000109702140104070a0e180b09181c15031503011005109502030000108502013600450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1321,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block56 (.nil))
      36 229 0x14b5020c0d010a0b1a0118111f061b0f010e0514b102030000148f1b00051f01f1023619010f090a0d17021a050908010e0513ef0203000013eb1a00050601df0100050601d90100050601cf0100050601bd02010000139d021a052a04030a1f031422110203010e05139b1a00054901ff0100050601eb0100051e01cd02480c0c0e2101181403010207010a0401100502000012bf1900050601b50100051f01a7021024080f0130111e0109010602070e0512a502030000129702010000128d0201000011fd02120e0a081a120a150201300902050801100511f902033d00450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block54 (.cons rankEight1155Head1289component_07Block53 (.nil)))
      31 282 0x18eb0200050601b702010000179b02241815022a0403151910040302020e0517991a00051b01ff0212040118020b060716180229090c0407100516fb1600051d01db0213052b04022e0316130403020f0103020101120516d702030000168d1e00050601e50100050601b10201000015a102100901181106012906010e041b02010202080c011405159f02030000159b023004041a11191e0f050103010c051599020b010218180e180a1204270902010e05159702050000158d0207010118010e0a0e060430420402181217081205158b6700051701f7020e0c2634030e0322020c08030c0514f50203000014db02120a17011104032d03181a0b0102040101010101140502000014cf0201000014c902013c003b0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block58 (.cons rankEight1155Head1289component_07Block57 (.nil)))
      31 285 0x18eb0200050601b702010000179b020b071103018e120101143b0a0517991700051f01ff0204010302230e1204027104030a23020102100502140516fb1a00051d01db020d06012f011602120501110105011a100601120516d702030000168d1e00050601e50100050601b10201000015a102110105011205013a0b020b0e1a08060203041205159f02030000159b020104022f191716020c17060205020e051599021917150f0604020b0e2109070c05159702050000158d02010617010e2260120501111d120107011005158b6300051f01f702040201020101020130312f2b07302d130a080e01140514f50203000014dd020b0c012708052b1205021701020709050101120502000014cf0201000014c9020142003b0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 1970 0xdd32afd098613fc81b4a4fb0989e9af859506d480bc8ca90383a38fd78701e8aed69ad179dbbfb8cf37a9cbb1812198fa83e70b88a8d6cd09f58ac3ef09d89bedc103a783c1a5039db3f9eb4d000601b501afc0ad03001901b5018cd2a567e2df2986d309000701b501998b02001101b501d301001a01b501e301000507a401dd02000dd92b8309861484e587bdd1098de88f84df06d6f782bf9b0384cdafd6f501e994e9b4937a9180adcd37c1f4c3a321a7c5f5950b8d97a78709f9b8b7ad09dcbd88e303a8bdbd8f039ee9d8a14f000501b50173e29ca704001a01b501908f67e2df2998d908000701b5019e8102001101b501d901001a01b501dc010005079e01d502000ddf2b890986148dc8dad6a70991e6ef84a906d9edc8f28d0385f7cfd6e301e9fafccdd57ac6c1a2cb37da9dd5c521b691e6c30b9285f7c109fde6aaeb09e0dea48503a9f7b8f903a09fb6d74f000501ac017494f8a104001901ac018dcdf967e2df29aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01d401000508c1010df12b9b0986099de38f838706e2d19c8ae30389f6afd6ad01ecadb69a9b7be78481c538a3998cab21e1f5bacd0ba0d1e8ef0a8af085a509edc1f5eb03aea5acb703a4c0d1f946000601e201ad8c8f03001a01e20187b767e2df29e0f108000701e201b1d902001101e201f101001a01e201bd010100001316021701181401010101080d031305030f040119000609e40116010415181872010301010f150c020e08011213000a09e0010df72ba1098609a1e1ef82d106e5c7e2bdd5038ba0cfd69b01ed93c9b3dd7c9cc4f6c338bbc29ecd21f0c1abfb0ba5c0b9a90a8f9df8e309f1e3918d03afdfa8a103a5f6b0af46000501ac0175dfe88904001a01ac01c5a167e2df29f2f708000701ac01b6cf02001101ac01f701001a01ac01b501010000000dfb2ba5098609a4b6af82ad06e7c1bc8aa1038c928fd68f01edd7d69a897cc09aef9738cbddd5b921fa9eccef0ba8dfc4a50a9291f0b709f4cecdf903b0dba5bd03a6efc4d34c000601af0181d08503001901af018feebd67e2df29fefb09000701af01b9f302001101af01fb01001a01af01b1010100000faf02000dfd2ba7098609a5e0cf829b06e8bea8f0c7038ccaefd68901edf9dccd9f7cd285ebc138d3ebb0ef21ff8d9da90baaaf89e30a93cbeca109f684acaf03b199a48b03a7ac8ee54f000601af0192c48303001a01af01838b67e2df2a84fd08000701af01bbc502001001af010dfd02001a01af01ae01000501af01a102000e892bb3098609adde8f81af06eeabb5d6ab038f9fafd5e501efc68380a37dbd87d5bd3984bdd5b3229ca580850bb48caad70a9ca7d39d09fec6e2f303b48d9bdf03aa97cbd101bba399b976f7fbf73eb6b39356000501a9018399cb03000d01a90190fedf67e2df2aa98909000701a901c5b102000f01a901200e8903001a01a901a0010200000f9502000e932bbd098606f39bd5d5e90391bb8fd5c701f0f0a380917e969ec38f39ad829ec122b4ce92a70bbc9a868d0aa3c9beaf0a85d3bb8103b6c394e503acc6beab01bbf89b9977ccbfed3ed2deb356000501a6018af6eb03000d01a60191e5e567e2df2ac79309000701a601cdcb02001101a6019301001a01a6019401020000000e9f2bc9098606f988e2bbcd03948fcfd5a301f2bcc9b3957f81a0ad8b39ddd4c38522d1e5f5830bc5f7a7810aaca5a5ab0a8e95f1c503b9b78cb903afb1fb9701bd97cebd78b1f7e13f87efbf53000501a90199b5d703000d01a90192e1b967e2df2aeb9f09000701a901d7b702001101a9019f01001901a9010f8702000502fc01ff02000ea72bd1098606fcfc95d4e50395f2cfd58b01f3c4e2ffed7fc8cc9eb339fe8bb0dd22e5a0b6eb0bccb5bcf90ab28d94d30a93eceb9d03bbaf86f103b1a4a3df01be81f0d578f5c7d93faba5c750000501d301a38a9f03000d01d30193b3f167e2df2b83a709000501d301b10bddff0699bb07000501d301b301000601d3011f0ea703001a01d301fe0102000019120b0e04011813010101011f0c0b07030402020101160000002b2b0201010415120501110501020e2e000a03f4010eb72be109860399b8cfd4db01f5d596999d0180d7a481833abef98c8d238c95babb0bd9b1e8e90abddcf3a30a9f9adecd03bf9efbe103b588f4ef01bfd6b58579fce7c93ff291d7480005019e01b6b3af03000d019e0194d8e167e2df2bb3b71effa712ccf30beb8f0699d102e8d501d8b91b0006019e011e0eb703001a019e01ed010100000edf02000ec52bef098601f7c3c2ffb70181d490e7a93af7d98c8723ae9bedd10be4decf9b0ac7f2d6890aa992f3c703c2d0f28303b8b0fbed01c190b0ef7af393bb3ef4daeb4b0005019801c7a7ad03000d01980195e98367e2df2bddc51effa712def90bf6cd069fd31500050198018b0100060198011d0ec503001a019801de010200000ed902000ecb2bf50986018289d1dca73b90829ea923bce7deff0be9cd9fd50acca0c9c70aadb48ee903c48aeded03b9e6daa301c1e08ac17ba5efb53f8ed6851caffffd11cec6e308f5be950486eddb02b7a89d0196a6ed67e2df2befcb1effa712e6d70bfbc306a29d02e8d501dae571ad33c31ef51c0ecb0aa70a890983038101e701a5694d372321150f0b07050301130ed801020000010700810ed5020301041854280d0407010a050201b1003b0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block60 (.nil))
      30 2522 0x11af02000cd329fd09861eebf2acdecd12c0de9aebfb08b4d9af8e950695ca88f9a902e6f38fda8701d7abbccfd170e681a3cf33a2ddd6811ee1d1e6e70aa0c5f7cd09988cceef08fdacd2c10388849aa502ff8ef0eb01eb9c8fe35b000a01bd01d1eb02000a119f018bd8b903000601bd01aba57290f92685d31effa716e9e50e000701bd01bad902000601bd019f1ef5220cd306001a01bd01ae01000814c301000cd529ff09861ef0e2ccde8b12c3d4e19eed08b683cf8e830696c6f5dfcf02e7abefda8101d7cdc382e770f7ec9ff933aaebb1b71ee6c0b7a10aa295bd8b0999c6cad908fee2b0f70388c298f302ffcbbafd01ebc1a8c558000a01bc01d7bcb903000901bc018cbfbf03000601bc01bff372a2ff268bd51effa716edb30e00080fe2019f01000601bc01a91ef5220cd506001a01bc01050bc20111a102000cdb2a8509861effb3acdcc512ccb8b4b7c308ba82af8dcd0699bdbc92c102e8d68fd9ef01d8b3d69ca971adad94f733c394c3d91ef58ca8cf0aa7848dc5099df4be97098383cc990389fc94dd03818199b301ecb0f2eb5b000a02f201e8b0b703000901b9018ef4d103000501b90182fddd72d991269ddb1effa716f89d0f00080ffd01f101000601b901c71ef5220cdb06001a01b901a001000505e7010ce52a8f09861f97e4ccd9fb12db8994b5fd08c0d5cf8cf3069eaddc91ff02eaf1efd9d101d9ddf69c977286c482c933ebd98ce71f8db5baf10aaf91e8fb09a596a9a9098a90a4a7038cb28de30383b08c8d01edeaeed557000a079a0184c78903000901b90192f7ef03000501b90183e4e373b3af26bbe51effa7178aa30f000701b901bfcf02000501b9013ff91ef5220ce507001901b901118d02000601b901f92aa309861fc8c78cd4e712f8aad4b2f108cdfc8f8bbf06a88e9c90fb02efa9afd99501dcb2b69bf373b8f1dded34bce29f831fbe87dfb50abfad9fe709b3d9ffcd0998a9d4c303919dffef03888df1c101f0dee6a956000a01b901d2dbe303000901b9019afeab03000601b901b2ef74e7eb26f7f91effa717aeaf0e000701b901ab9902000b01b901f901001a01b901eb01000504ae010cff2aa909861fd797ecd3a113818ea7cbc708d1faef8b8906ab84e2c3ed02f0d3cfd98301dd98c9b5b573eeb2d2eb34d58bb1a51fccd3d0e30ac49bf0a109b887f38b099ccaefe50392d7fbd90389c3cff701f1ceb0cf57000a01bc01e39ec503000901bc019db3bd03000501bc0185f0d9759dfd2789ff1effa717b9990f000701bc01acdf02000a01bc010cff02001a01bc01e10101000010db02000d832aad09861fe0f8acd29d1386fbb4b1ab08d4cfaf8ae506acfebc90b902f1c58fd8f701dddcd69be1749288cbbf34e5a6e8911fd6b0f1d70ac7bafb9d09bafbeadf099fb6acd10393d3f8f5038abce49b01f298e29360000a01b901eea0b103000a01b90181c902000601b90199f575c2892796831effa717c0b50e000701b901ade302000b01b9018301001a01b901da01000605d901852aaf09861fe5e8ccd1db1389f1fae49d08d5f9cf8ad306adfba8f6df02f1fdefd8f101ddfedccef774a3f3c7e934edb4c3c71fdb9fc2910ac98ac0db09bcb5e6c909a0ec8b87039491f7c3038af9aead01f2bdfaf556000a05d301f3e1a703000901b3019fe8cf03000501b30186aec375d48f279c851effa717c4830f000701b301aea502000901b301220d8503001a01b301d701000601b3019d2ac7098613ad80c7c6f508e5f4cf88fb06b9d5c2c2a702f7a6efd8a901e197a9b4ff75f9f79be135ced98ccf2095cf87c90adcc582c309cdedb4c109b1f0f88f0399f9e6eb0390d0a88501f5fca48d50000a01b301b5ecaf03000901b301a9bd9703000601b301a5eb77acd727e49d1effa717efab0e000701b301b4bd02000b01b3019d01001a01b301b101000604a001a12acb098613b2edd4acd908e8c98f88d706bbcf9c8ef302f898afd89d01e1dbb69bab769dcd94b535def4c3bb209faca8bd0adfe48dbf09d0e1ac9509b4dcb4fb039af5e4870391c9bca901f6c6d5d150000a01ba01c0ee9b03000a01ba018ba302000601ba01cf8777d0e327f0a11effa717f6c70e000701ba01b5c102000b01ba01a101001a01ba01ab010103000607c40110a902000da32acd098613b5e49adfcb08e9f3af88c506bccc88f59902f8d18fd89701e1fdbccec176afb890df35e7829ef120a49af8f70ae1b3d2fd09d29ba7ff09b69293b1039bb3e2d503928686bb01f6ebeeb355000901b30124c6af9104000901b301abf2a903000501b30188e3d577e2e927f6a31effa717fa950f000701b301b68302000b01b301a301001a01b301a801000507c3010dad2ad7098613c4b4fade8508f0c6cf87eb06c1bca8f4d702faecefd7f901e3a7dcceaf7788cefeb1368fc6e7ff20bcc48b990ae9c1aeb309d9bd939109bd9eebbf039de9dbdb0394b4f99501f8a5ea9d51000a01b301bca1bb03000901b301aff5c703000501b30189cadb78bd872894ad1effa7188c9b0f000701b301b8cd02000b01b301ad01001a01b3019901010000000db92ae3098613d5fca18fb108f8c48f86ff06c7a9b5dabb02fdc1afd7d501e4f48381b377f3d0e8ad36c0998cc320d9dbedf50af39ecfa709e298fa8d09c5e1a28303a0ddd3af0397a0b68101fa84fee90185e2a45b000603a401dc928f03000801da0105b4dfeb04000601da01c6af79a9ab28b8b91effa718a1ef0e000701d701bbd902000b03a401b901001a01d701870101000015030218360e011b0f031203050113000601d701062d06141c05130c0c190a0b000a04bc010dbb2ae5098613d8f2e7c2a308f9eeaf86ed06c8a6a2c0e102fdfa8fd7cf01e59689b4c97885bbe4d736c8a6e7f920decabeaf0af4ee94e509e3d2f5f709c79780b903a19bd1fd0397dd80934c000503830171e4d0c50400190383018adafd5aef9b28bebb18a5bd0cfdcd0699bb03bc9b15000901cd01200dbb03001901cd0110850101000007022a1e0f050427030a0803040202021017000702f3010ff702000dc52aef098613e7c3c7c0dd0980c1cf869306cd96c2c09f038095efd7b101e6c0a9b4b778ded2d2a936f0ebb18720f6f3d0d10afcfbf09b09eaf4e18909cea3d8c703a3d1cb83039a8bf2ed01f68791db72b994bb3eb6b3932393a78d61001101b9018bc28367e2df28dcc509000701b9018dcd02001101b901c501001a01b901f601020000010700810fed02000dcd2af7098613f39de18ca50985eacf85cb06d189f5d9b70381f8efd79901e7c8c3818f79a5fec3d13791a29edf218aae92b90b83ba869309f0dcd0b109d3fad29f03a5c9c5bb039bfe9bb501bba399b972fce4b33eb6b3931caffffd118399cb08f5be950486eddb02b7a89d018c94bb67e2df28f4cd1effa712ccb10b94950699bb02e8d501d8b371ad33c31ef5210dcd0aa70a890983038101e701a5694d372321150f0b07050301130fec010201bc00390101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block61 (.nil))
      31 2529 0xbf3299d09861d81e6acf7ad11b4a3e7e19b07f4edaf94f505e6e1a2cb8902d1cf8fdca701cac989b7b16a8df2d3ef309dcbb1e11cf893d18709d2dbf0ad08d2ae978f08b9999ea102f0e4dd8502e8b38a8b01dda2eb8364ca828d5c000501b701c3abaf03000901b701e5869902b7a89d7ace856baed923e4f31effa715bcc516000701b701a0b902000601b701bf1ef5220bf306001901b70113810200050ef1010bfb29a509861d95a7acf5a511bffe81ace307fa96af94ad05ead4d5e4a102d3b28fdc8f01cbd1a384896ad59ec59730be829fb91d8bce92ef09d99a86a508d89686b708bef097f902f2dcd7bd02eaa5b2d301deb7ce8b658dd2855b000501ba01d9f0d703000901ba01e8a2b102b7a89d7ba0bd6bf6f123fcfb1effa715cafd16000701ba01a2d102000501ba013be71ef5220bfb07001a01ba01ed010005038901d102000c8729b109861db2c8ecf29911d1c5a7de8f088293ef93c105f0c1e2ca8502d686cfdbeb01cd9dc9b78d6bc0a0af9330eed4c3fd1da8e5f5cb09e2f7a79908e0f1edb308c7b2cebd02f5d0cf9102ed90efbf01e096e2d765f389f93eb6b39321fbd8d366000901cf01ed8cd503000501cf019c916ce39524a1871effa715e0d10e000701cf01a5f502000601cf01a31ef5220c8706001a01cf01d001020000160701181305062503021206052c0e14000a11ef010c8d29b709861dc199ccf0d311daa8faf6e5088692cf938b05f3b8a8fcf702d7b0efdbd901ce83dcd0cf6bf5e1a4913186fdd69f1db7b1e6f909e7e5f7d308e59fe0f108cbd3e9df02f78acafb02eec6cdf501e186acfd66a5e5f35b000501ba018cccd103000901ba01efc1e702b7a89d7cd9fb6d99a724b38d1effa715ebbb16000701ba01a7c702000601ba01c11ef5220c8d06001a01ba01c10101000012b902000c9129bb09861dcafa8cefcf11e09687dcc90888e78f92e705f5b282c9c302d8a2afdbcd01cec7e9b6fb6c99b79ce53197998d8b1dc18f87ed09eb8582cf08e893d8c508cebfa6cb02f886c89702efbfe29901e1d0dec166c7cdef64000501d20197efa503000901d201f18ff303000501d20183976dbdb324bf911effa715f2d70e000701d201a8d302000601d201d51ef5220c9106001a01d201b801020000200202061218272612030a0901010101101600070be70112ab02000c9729c109861dd9caecee8911e8f9daf59f088ce5ef92b105f8a8c8fcb502d9cccfdbbb01cfadfcd0bd6ccef891e331afc29fad1dcfdaf99b09eff3d38908ecc1cc8308d2e0c1ed02f9c0c48102f0f5c0cf01e2c0a8e766faa9e95f000501ba01a8e3a303000901ba01f3c58502b7a89d7dc1816df3c524d1971effa715fdc116000701ba01aaa502000501ba013cf31ef5220c9707001a01ba01aa01000501ba019902000c9f29c909861ded8becec8111f4d3f4c0e708928eef91e905fc9bfc95cd02dbafcfdba301d0b6969d956d96a4838b31cff98d851de395bb8309f6b1e98108f2a9bbab08d8b7bbc502fbb8beb902f2e7e99701e3d58bef67bdf9e15e000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90e000701ba01acbd02000601ba019b1ef5220c9f06001a01ba019801020000129102000ca329cd09861df6ecaceafd11fac181a6cb0894e3af91c505fe95d5e29902dca18fdb9701d0faa383c16db9f9fbdf31e094c3f11decf2dbf709f9d0f3fd08f59db2ff08dba2f8b102fcb4bbd502f3e0fdbb01e49fbdb367dfe1dd64000501ba01cacb9f03000901ba01f8afa902b7a89d7ebcd56edfe924f5a31effa716939516000701ba01adc902000601ba01af1ef5220ca306001901ba01129002000501ba01ff02000cab29d509861e8aadace8f512869b9af293089a8caf90fd06828988fbb102de848fdaff01d282bcd0996e81a5ed873280cbb1c91e80ad9ddf0a808f89f508fb85a2a708e0f9f28902feacb68d02f5d3a68301e5b4a0bb68a3b1d55e000501ba01e190c703000901ba01fbcbc103000501ba018f8d6fa881258dab1effa716a1cd0e000701ba01afe102000601ba01d71ef5220cab06001a01ba01fe01000507bb01f702000caf29d909861e948dece7f1128c88a7d7f7089ce0ef90d9068482e2c7fd02def5cfdaf301d2c6c9b6c56ea4fbe5db3290e6e8b51e8a8abed30a83ae94f108fdf999fb08e3e5aef502ffa8b3a902f6ccbaa701e5fed1ff68c599d13eb6b39322ecb39b66000801bc0104fd99cd02b7a89d7fb8a96fcc8d2599af1effa716a8e917000701bd01b0ed02000501bd013deb1ef5220caf07001a01bd01f60102000001070081000cbd29e709861eb69fcce4a312a0c694bc9508a688cf8fdb068aecdc948702e282efdac901d4b4f69cdf6fa1e8cc8132c9c6e8af1eac90f1e90a8edafba309888efce108edddc3ef0382daa9cb02f9f4c1a501e882ffad61000a01b90193ecc103000901b90182eaf703000601b901c8cb70cab725c3bd1effa716c28b0e000701b901b4d702000601b901b11ef5220cbd06001a01b901d901000601b901c129eb09861ec0808ce39f12a6b3a1a1f908a8dd8f8fb7068ce6b5e0d302e2f4afdabd01d4f983838b6fc5bec4d532d9e29f9b1eb5ee92dd0a91fa869f098b82f4b508f0c980db0383d6a6e702faedd5c901e8cdb0f156000a01b9019f8f9503000901b90184b98303000501b90180f1e770eec325cfc11effa716c9a70f000701b901b5e302000601b901c51ef5220cc106001a01b901d101010000000cc729f109861eced0ece1d912af96f4bacf08acdbef8f81068fdcfc93c502e49ecfdaab01d5df969ccd6ffaffb9d332f28bb1bd1ec4ba848b0a96e8d6d9098fb0e7f308f4ea9bfd038590a2d102fca3b3ff01e9bcfb975d000a01d201b0839303000901d20186ee9503000601d201afd171a4d525e1c71effa716d4910e000801d201b501000601d201e31ef5220cc706001a01d201c501010000130b0c061a1206160107390405010e14000702fd0111c302000cc929f309861ed3c18ce19712b28dbaedc108ae868f8eef0690d9e8f9eb02e4d7afdaa501d6819ccfe3708ceab5fd32fa998cf31ec9a8d4c50a98b89c970990eae3dd08f69ffab30385cea19f02fcdffe9101e9e293f95b000a01bc01b5d4bd03000901bc0187d59b03000601bc01c49f71b6db25e7c91effa716d7df0e000701bc01b7fb02000501bc013eed1ef5220cc907001a01bc01c20102000011bb02000ccd29f709861edda1cce09312b7fac7d3a508b0dacf8ecb0692d3c2c6b702e5c8efda9901d6c5a9b68f70b0c0aed1338ab4c3df1ed385f5b90a9bd7a7930993dedbb108f98bb79f0386ca9ebb02fdd992b501eaacc5bd0185e2a4bb3eb6b39323c0f791118399cb08f5be950589a3a702b7a89d0181edbb71dae725f3cd1effa716defb0cfdcd0699bb03b98701d8b371ad3f811ef5220ccd0aa70a890983038101e701a5694d372321150f0b070503011311ba010201bf003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block62 (.nil))
      23 2237 0x7010228080e5e2202161c0c0602020110110009089301060bdd01a728d109861bc8bced8af910c58af4d3af0be89a8a96fd07c2a7ef9aa105c1d8fc9be503f888d8dcff02c0e2cfde8b01c0bb969eed64e891dfb32de9c29fdd1bbfa7dfeb09958d9ff9089b93b5d308839f9a9d02deb191f102d6b588df01d29dbdf75fc7cad966000501c001ed98f303000901c001c6bab503000501c001bef167e2df2280a71effa714b3b109a2ff0699bb038bd517000601c001c31ef5240ba706001a01c001df0101000014d302000bab28d509861bd29dad89f510caf881b9930becb193a8e907c4fcaf99fd05c3d2d5e8b102c1d48fddff01c0ffa38599658be7d8872df9ddd6c91bc98580df0998acaaf5089e87ada708868ad78902dfad8f8d02d7ae9d8301d2e7efbb5fe9b2d56a000501c001f8bbc703000a01c00188c102000501c001e88d67e2df228cab1effa714bacd09a6a30699bb038ce117000601c001d71ef5230bab06001a01c001d20102000014cd02000bad28d709861bd78dcd89b310cdeec7ec850beebcd7f1df07c6a6cf99eb05c4cfc2ced702c28cefddf901c1a1a9b8af659dd2d4b12e81ebb1ff1bcdf3d1990999fbf0b3089fc1a9910887c0b5bf02dfeb8ddb02d7eae79501d38d889d5ffaa6d33eb6b3931ffe8cf172000901da01c8efc702b7a89d74fcdb67e2df2292ad1effa714be9b09a7f50699bb038da71f000601da01e11ef5230bad06001a01da01cc0102000006011a1d13110401020c0903180212010316000a01da01b902000bb328dd09861be5dead87ed10d6d29b84db0bf4dfa5ccc107caa5af99b505c7c68981c902c3b78fdde701c287bcd1f165d393c9af2e9a94c4a11bdcbfc2c7099eeac0ed08a3ef9ccf088be1d0e102e1a589c502d9a0c5cb01d3fcd2c360ad82cd64000501da018f80ef03000901da01cba4d902b7a89d75bac567e2df22a4b31effa714c98509aceb0699bb038ef91f000501da0138ff1ef5230bb307001a01da01b801020000731d1206181102040111070f0b0210020216000905a401149302000bbf28e909861c82ffed84e110e899c1b6870c81a4c1828507d2a2ef98c905cdb395e7ad02c68bcfddc301c3d3e384f566be95b3ab2ecae6e8e51bf9d7a5a309a8c7e1e108accb83cb0894a487a502e499819902dc8c82b701d5dbe78f6192bac165000501da01b0e8eb03000901da01d08efd02b7a89d76b69967e2df22c8bf1effa714ded909b6d70699bb03929d1f000601da01bb1ef5230bbf06001901da011492010200000e312904020105120118021401020e00000018000609c601000013f502000bc928f309861c9bb18d829710f6eaa1b4c10c8bde97eed307d8f68f97ef05d2a3b5e6eb02c8a7afdda501c4fe8384e36797aca0fd2ef3abb1f31c9280b7c509b0d5bd9708b3eceedd089bb0dfb302e6cefa9f02debaf59101d795e2f961e6feb767000501d401ccffbd03000a01d401929b02000501d4019d9f68b3db22e6c91effa714f0df09bef10699bb0394fb17000601d401ed1ef5230bc906001a01d401f40102000010031b19163305150a0209020c12000701f60113ef02000bcb28f509861ca0a1ad81d510f9e0e7e7b30c8de9dcb7c907daa0af97dd05d3a0a2cd9102c8e08fdd9f01c5a089b7f967a9979da72efbb98da91c96ef87ff09b2a582d508b5a6eac7089ce6bde902e78cf8ed02def7bfa301d7bafbdb61f7f2b565000501f501d2d0e703000901f501d4f9a103000501f501b1ed68c5e122eccb1effa714f4ad09c0c30699bb0395c117000501f50139f71ef5230bcb07001a01f501ee0102000002030103010101045204040101173d060401011845061501180000003f050301120204180f1c0401051313110c011234000a07bf010bcf28f909861caa81ed80d110ffcdf4cd970c9280e5c9b507dcf4ef97b905d599fc99dd02c9d1cfdd9301c5e4969ea567cced95fb2f8bd4c4951ca0cca8f309b5c48dd108b89ae29b089fd1fad502e888f68902dff0d3c701d885ad9f6299dab161000501bd01ddf3bb03000901bd01d6c7ad03000501bd01db8968e9ed22f8cf1effa714fbc909c3e70699bb0396cd17000601bd018b1ef5230bcf06001a01bd01e301000601bd01d128fb09861caef28d808f1182c4bb80890c948caa92ab07de9f8f97a705d696e9808302ca8aafdd8d01c6869cd1bb67ded892a52f93e29fcb1ca5baf9ad09b793d38f08b9d4de8508a187d98b02e8c6f4d702e0ad9dd901d8aac68162aaceaf60000501bd01e3c4e503000901bd01d7aeb302b7a89d77efd768fbf322fed11effa714ff9709c5b90699bb0397931f000601bd01951ef5230bd106001a01bd01dd01000601bd01d528ff09861cb8d2ccff8b1188b1c7e5ed0c98a3b3a49707e0f3cf978305d890c2cccf02cafbefdd8101c6caa9b7e76882ae8af92fa3fdd6b71caf989aa109bab2de8b08bcc8d5d908a3f395f702e9c2f1f302e1a6b1fd01d8f4f7c562ccb6ab60000501bd01eee7b903000901bd01d8fcbf03000501bd0198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601bd01a91ef5230bd506001a01bd01d101010000000bdb298509861cc7a3acfdc51191959afec30c9ec680fef907e4f2af96cd05db8788ffc102cca68fdcef01c7b0bcd1a968b7eefff72fbca6e8d91cbde48bcf09bfa1aec508c0f6c99708a894b19902eafceddd02e2dc90b301d9e4c1eb62ff92a53eb6b39320ffdbb76f000901c401dbb1d102b7a89d78d6dd69d691239cdb1effa715919d09cdd30699bb0399f11f000501c4013ac71ef5230bdb07001a01c401c1010100000107008113a102000be7299109861ce4c4ecfab911a2dcc1afef0cab8b9cb4bd07ecefef95e105e0f495e5a502cefacfdccb01c8fce384ad69a2f0e9f32fecf98d9d1cdafbeeab09c8fecfb908c9d2b09308b0d6e7dd02edf0e5b102e5c7cd9f01dbc3d6b763e4ca993eb6b39321a1c3b3118399cb08f5be9504e09bf502b7a89d79d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d9501d8b371ad3b831ef5230be70aa70a890983038101e701a5694d372321150f0b070503011313a0010201c7002b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block63 (.nil))
      26 2574 0x17bd020004000601dd0119f6e28da18f0fc7a1a1c7890b8eaa85d7ab07898f8fa0a718000601c50103da8e81f2b906000601bf01029cbbcdf7ef06000601b9010181a6ddcde106000501b3013cabd6ace905006901ae01280ad103001a03bd01bc010be7024de4a6a7e3ad0ad127fb09860597e0b5ed8302addaafe08d01b5838386bb5ee999fda52b8cf4c4cb19ee92dcad08cfb0f48f07dcd6e98507c698be8b02c9c7cdd702c28894d901c5de958150000501f60141f4dcab1dfaefe511fcf6a309b59fbd05d6b39902c8da856dc8d76b89d95ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef5200ad13f001a03ce01de010400000006000602a9011a85b2ed9fc90fd084f4dfdf0b94ccd3b28d078d8def9ff118000602910103dc99c6bbaf060006028b01029ddc90d6e90600060285010181efd984c706000501ff013ccddcdfff05001901fa0107a8afff9d05000a01f50102b88fffdf05000501f00101c28bc58901bba399b9018deeb1e5018ad1b1ab14000506a8015aa3aba9589cc2a7558ffff74299f58d40d997833eb6b3932fa4e5f72e9b90b920003501bf01340ad703001a0393019f01040611100f040204040112090405010203010202030116054e9098c7dedb0ad728810986059ad6fc9ff502af84cfdffb01b5e9969ffd5f9edaf2a32ba59dd6ed19fcdecddb08d49fc4c907e184dcc307cab9d9ad02cb81c9c102c3bdf38f01c6cddfa75aa3aba94299f58d1e8be3e3128788d575000501d401a6a0c503000501d40186c167e2df208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad723001a02f801cf01000502f8010601d9011a9483cd9e830fd8e8c7f8b50b9aefa18cef07918ccf9fbb059dcdc2d2e703dea58b84a524000601b501029efcd3b5e306000601af010182b8d4bbad06000501a9013cefe3939505006501a4012701001b01a4011783010bc9024ebc8ae7da890add2887098602b0aeefdfe901b6cfa9b9bf5fd49be7a12bbdc6e98f1a8baabf8908d98e958307e5b2d08107cedaf4cf02ccbbc5ab02c4f3d1c501c7bda9cd5ad687a342bf8def1e9cd7e112919b875b000504e901a8d5d702b7a89d6ec4ab67e2df20a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51e0add2b001a02fa01c1010300000006000601da011aa7c4cd9bfb0fe4c2e1c3fd0ba39db3b0c70796b5cf9ef305a1c0f5ebff03e189e6baed24000601b60102a0d2d789db06000601b001018399f984b506000501aa013d9d96acdd05006601a501270ae503001a039401df010bb3024ef6cde7d3f10ae5288f098602b291efdfd101b7d7c38697609bc7d8c92bddfdd6e71a9ee580f108dfccaafb07eb9abfa907d4b1eea702ceb3bfe302c6e5fa8d01c8d28cd54a000604f201f0d9c71eb39d89129ede9f09ab928f04abf1ef02c5f9a76f96e36cd38d20b9e51effa713bca30cfdcd06bee102f9cf01e2c971ad35f91ef51e0ae53b001a038701af010300001a090f080d0d2d02012e020c070613000a0387011693020004000601d9011ad3b6ed97a90ffeeddb8dff0bb6859cc0ed07a2b1ef9dd105aaa4c984d503e7acb495cf02b690cfdf9b02a4b49fa6c901ba89fcd2dd0184f4eba8e73c0005019d013e83a9c69f0500650198012701001b0198011692010b8f024ffaa4c7c5fb0af728a1098661bc8ab7c32ca6f98dcd1acac8d4fb08ee989ca907f8a499e307e195c08d02d2e1b3a102cb8795af01cba0ebc75cb1eb89429b84a31ee5f9831287afdb4f000501eb01b391a502b7a89d70d0a167e2df20eff71effa713dce10cfdcd06c9cb02fec501e5c371ad36d31ef51c0af72b001901eb010b89010400000c0119180e06046e0919131902030e000017000801e901eb02000b8128ab09861aebe88d94df108dbebb8cb90bc0bef3adbb07a9858f9cf705af94e9849303eaeaa6b9e902b8acafdefd02a6bfe3efbf01bbb49cd2cb0185eeb984916295a1a5952ccfbdd6db1ae2f1e79d08f6a5f7df07ffc684f507e8a2989b02d597aca702cdb6888901ccdae7b10185e2a4bb42d7ceb51f828fd51297f2bd0183000501e201b794c302b7a89d71b7a767e2df218e811effa713eee70983e90699bb0381a31f000601e201851ef5260b8106001a01e201ea010200000e181812190312081305030b0a010e14000803b601b502000b8f28b909861b8df9ed919110a1fca7f0d70bcf8fd3abf507b2acef9bf905b5fee2d09d03efdac6b9a702bbb9cfded302a9b6aaa2b101bda2c9b8e563928e8bbb2d889dd6d51b84f89ab30981d2de910889dbe7db07f29aad9502d8c9a2c902d0de8f8701cedf94df5dfcdaf170000501d001a9c8fb03000901d001bce5ed03000501d001c7c967e2df21b88f1effa7148889098fa70699bb03858d17000601d001cb1ef5250b8f06001a01d001b401000903b001a702000b9328bd09861b97daad908d10a7e9b4d6bb0bd3a6dcbde107b581af9bd505b7f8bc9ce903f18cf494cb02bcab8fdec702aaa1ac8cad01bde6d69f9163b5e4848f2d98b98dc11b8ed5bba70984f1e98d088ccfdfaf07f585ea8102d9c59fe502d1d7a3ab01cfa9c6a35e9ec2ed70000501e001b4ebcf03000901e001beb3f902b7a89d72f0e567e2df21c4931effa7148fa50992cb19000501e0019901000601e001df1ef5250b9306001a01e001a6010200002002021602151b1304011607100303090c011218000703b401159f02000b9528bf09861b9ccacd8fcb10aadffb89ad0bd5b2a186d707b6abcf9bc305b8f5a9838f03f1e68b829d02bce3efdec101be88dcd2a763c7cf80b92da0c6e8f71b93c48be10986c1aecb088e89db9907f6bbc8b702da839eb302d293edbd01cfcedf855eafb6eb6b000501ca01babcf903000901ca01bf9aff03000501ca0185b367e2df21ca951effa71492f309949d0699bb0386df17000601ca01e91ef5240b9506001a01ca019e0102000001070081159102000b9928c309861ba6ab8d8ec710b0cd87ef910bd9c9aa98c307b9808f9b9f05baef82cfdb03f398b8ddc102bdd5afdeb501becce9b8d363eba4f98d2db0e29fe31b9da1acd50989e0b9c70890fdd2ed07f9a785a302daff9bcf02d38d81e101d09990c95ed19ee774000501e901c5dfcd03000901e901c0e98b03000501e901aecf67e2df21d6991effa7149a8f0997c10699bb0387eb17000501e90137fd1ef5240b9907001901e90115900102000007021814021466272e0107040c000000140c1c18151a011b060f0c0d0c23000a01ca010b9f28c909861bb4fbed8d8110b9b0db87e70bdfebf7f3a507bcfeef9ae905bde5c982cd03f5a3fda6b702beffcfdea301bfb2fcd29564a0e5ee8b2dc98bb2851babed9e83098ecf8a810895abc6ab07fdc8a0c502dcb997b902d4c2e09701d188daef5f83fae13eb6b3931fd6d3cb118399cb08f5be9504c39e9d02b7a89d73ecb967e2df21e89f1effa714a4f9099cb70699bb0389bd01d8b371ad389b1ef5240b9f0aa70a890983038101e701a5694d372321150f0b070503011314fb010101c0002b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,2,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 217 0x1087021005020110300701160128080d010b1200075e01f90201052c17090e02072e140a050ff71000051901ef0219061810081501010a23030110090e050fed020300000fe71a00050601df0100050601d70100050601bf0100051e01b90217300d0309181811040302050606050110050200000fb31900050601b10100050601a3010005060197010005060189020100000f810700051c01ef021b09290204011502350d060414020e050200000ee11700050601db020100000ed70205010514141408341001120801010e050ed502031c00450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,2,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block65 (.nil))
      36 206 0x11f90200052501dd0208020202011104031701187104020f0402041819140511db1a00052501d50100050601c90100051f01c5020c0a030118440410081a0a0b01010e0511c31400052901bd0100050601b10100052301af02481106011818130518130510010301010102120511ad0203000011a30201000011912400050601ed0100050601e30100050601dd0100050601d90100050601b30100050601ad0100051f01ab02010601042c041d080616190217020e0510a902030000109b02010000108b02012200450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block66 (.nil))
      36 292 0x14bd02271e03191106012d0304090504010101100514b9020300001497021a09191102050e0a1503162601050304100514933200054701f9021a07033018070b020103301304020e0513f7020e1a2604060908060116270c0c0513f50205000013f30205020101220e0e0a6017011106190d020901120513ef4200054501e7020203010202010111021d0f035a1a0402041404250b01160502000013e11f00050601d50100050601c50201000013a502320f050a0c18064602010a0513a30203000013851c00050601f10100050601d30100052101c5021a02181806050a03181404020a030307100512c31600051d01bb0100051d01af02490c0705060b34010208050c0c0512ab02030000129d18000506019302010000128302010900450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1319,2,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block67 (.nil))
      31 335 0x1999020f030104171109012f1201030317030a020405021405191a00054a0118f5021e041a1104021207110433020a0203010304120518f30203000017c11f00050601a50201000017890700050601e302010000169702123002171e09030b29090a0516951600051f01ef020e22110205120611040304130111070a0c010101140515ed1a00051901b9020e0a0e1c141b1f180404050a01010e0515b51400051901ab020612322b020219140102140203010e0515a91400051901a30209190e0a14041103191b060705070e05159f02030000159502120603013007110908011e1502010c060601120515930203000014ff021a0301051306180f0702150201300c0105030301140502000014e502190a12120204270202011602240d0e0514e3020106121e01140411050118011206020f0701120514e10205000014d70201000014d10201018b003b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1319,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 227 0x1087021409141e2a060d0c140d070701010e1200056601f9020a0f1c010425060f2b0b04010c050ff71200051d01ef020c05070a230201042505010118171105020212050fed020300000fe71e00050601df0100050601d70100050601bf0100052001b90232041004041314030131030602080202010112050200000fb31b00050601b10100050601a3010005060197010005060189020100000f810700051e01ef02150518150f080407112f0108010b040110050200000ee11900050601db020100000ed7020205180b09080808151f130513060e050ed502031c00450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1319,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block69 (.nil))
      36 198 0x11f90200052301dd02020505010112110d17011818230602020301120511db1800052501d50100050601c90100051f01c5022f010414082101061020020807080e0511c31400052301bd0100050601b10100051d01af02230316024845030a081c0d0e0c0511ad0203000011a30201000011911e00050601ed0100050601e30100050601dd0100050601d90100050601b30100050601ad0100051f01ab021207020f0e182f050b07021719010e0510a902030000109b02010000108b02012200450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1319,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block70 (.nil))
      36 296 0x14bd020e18180e0a1501130301021909100e0514b9020300001497020705252417010a0d01111001060203020101120514933200054b01f9020f081b020a0e180e09012c0411050201100513f7020c0c1516070c0c1501011f0e04090709100513f50205000013f302200501220b030a07040339030a010101100513ef4600054501e7021905021807101911010501140103170109080701140502000013e11d00050601d50100050601c50201000013a50218190c0b13130406311103050c0513a30203000013851e00050601f10100050601d30100051f01c50217032a11011706041b17010215020e0512c31400051f01bb0100051f01af020d13042d051701140b11090d02010e0512ab02030000129d1a000506019302010000128302010900450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block71 (.nil))
      31 332 0x1999020e07030202111e011206111d010111040508060107011605191c00054e0118f702030201011815030a08040278111c0102020e0603140518f30203000017c12100050601a50201000017890700050601e5020100001697021937160f0202110e170910010c0516951800051b01ef021502031a300a0d010a0d011206170101100515ed1600051701b902152313032f071421060108010c0515b51200051701ab021b41372b0313052c5f0502010c0515a91200051901a3020705440204600a0b022a100c03010e05159f020300001595020401140611062f011801120612040201100515930203000014ff02310b0d2b0201010118150203070701040202120502000014e502060252000501010118451a013b0d302a060a08050101160514e3020b011816021204093e0303070e010e0514e10205000014d70201000014d1020134003b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,1,true⟩],1779,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1973 0xdf72b9509860996fd82effd06ddd39396b10387d4abcfff01eaffb3e3997b8bf0ba8737f9e1d4c921c987b2df0b98ad90f50a83b9cfa709f1e3918d03abe8c58d03a5f6b0af47000601b301d6d8d503001a01b3019e8d66e9f329f2f708000701b301b6cf02001101b301f701001a01b301d101010000010700810fcd02000dfb2b9909860999ceb6ada906dfcac9ff8d0388c4e7b9e301ebc2f1a2d57baf9cedcb3889ea9ac521d2d9a9c30b9bc8b8c10a86aa95eb09f4cecdf903ace3b1f903a6efc4d353000501d50174f899a104001a01d501c6f966e9f329fefb08000701d501b9f302001101d501fb01001a01d501cc0102000017040617180160172a0a021003010e00000009061801950d06131f0a050623000c01d8010dfd2b9b0986099af7908bff06e0c6a5b3bb0388fd85aed501ebe4d082b37bc0f387ad3891eebdc321d7c2a4f50b9d968ca70a87e2b98d09f684acaf03ada0e8af03a7ac8ee546000601d80188f9c703001901d8018edbaf66e9f32a84fd09000701d801bbc502001001d8010dfd02001a01d801c9010100004305290106180512010524070e0601010102120000002b10071306110733100103020c28000b09b801892ba7098609a2ebaac48306e6acc9edcf038bceb8ec8101edaf88c0e77caaf8a1f938c2888fb721f4b889a10ba6e8838b0a90b48cd909fec6e2f303b091aef303aa97cbd101b9c98ec575edbbab3dedda9752000501ac01efafef03000d01ac018fd5f366e9f32aa98909000701ac01c5b102001101ac018901001a01ac01bb01000601ac01932bb1098609a9b6eb9db106eb9792f3b5038de7ceb4bb01eed7e29fbd7d83a7a2e338ea9dbead228cc4f29b0baeeca6890a97cdbd830a85d3bb8103b2c4bf8103acc6beab01ba9dada576c19ce93e89e4b71c8efab910f7848f5a000d01a60190bc8166e9f32ac79309000701a601cdcb02000f01a601200e9303001a01a601af0100060599019f2bbd098606f0fdb7adc90390b981f1e701f0a29addf17dedacbdaf399ab790a122a9bad6c70bb8be9ced0aa09f90cf0a8e95f1c503b5b585c503afb1fb9701bbbba6f977a5decd3ebeb7d34c000501a90185b28b03000d01a90191b6c566e9f32aeb9f1edb9b12b6dd0bd7b706929f15000501a901b701000801a9019f01001a01a901a1010100000f9902000ea72bc5098606f4eca4ff81039299f9c5af01f1a995dce97eb485a4b739bac89c9922bcdec48f0bbef4ec850aa6809dd70a93eceb9d03b7aadf9d03b1a4a3df01bca4cdb177e8dfe53ee1c4bb56000501a9018efbb303000d01a90192889d66e9f32b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000801a901a701001a01a90198010200000f8702000eb72bd5098606fcca80a1f10395dbe8ecbf01f3b78bdad97fc1b6f2c739faeab48922e3a69f9f0bcbe28ab50ab1c2b7e70a9f9adecd03bb9692cd03b588f4ef01bdf79aa178eee2953fa7de8b56000501a101a28e8303000d01a10193abcd66e9f32bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b000601a1011f0eb703001901a1010f8602000507ce010ec52be309860398e5ba9edd01f5a3a2f8eb0180bd92a6f53ab388a8fb238584fefd0bd781d4ff0abbccaed52c0006019b01bec48fc7040007019b01afbdc379e4849f3ef4daeb0b0005019b01b2eea903000e019b01bac766e9f32bddc51edb9b12def90bf6cd069fd3140005019b018b010006019b011e0ec503001a019b01f701000602e201cb2be9098601f688bf98850180f294f49b3acb9591f52393bff1930bdbead0b10abff598bb25000601c701bffcb2e904000601c701bffebaad7a96a5913f8ed6850c000501c701ba85a703000d01c70194f7e966e9f32befcb1edb9b12e6d70bfbc306a29d02e5b101dae51b000801c701cb01001a01c701f10101000040021201061830050c0204020c0000001312010d0f011303011911070c05050101011228000a04ed010ecf2bed098601f6cbfcd7c1018195c1a7df3adb9dd7f1239d91e7f70bdf85f7fd0ac2e5deff260006019b01c0f79fd5040007019b01b38dc97ab7e5dd3f9ffdc10b0005019b01bee9fb03000e019b01a0d566e9f32bfbcf1edb9b12ebeb0bfee706a3f9140005019b01a1010008019b01cf01001a019b01ed01010000000ed12bef098601f6eddbb79f0181a797c1c13ae3a1faef23a1fae3a90be0d3cbe30ac49e82a12c0006019801c1b4d68b040006019801c0cdb7977ac8c6833fa8d19f0c0005019801c19ca503000e019801b58b66e9f32c81d11edb9b12eeb50c80b906a4e7140005019801bf0100060198011d0ed103001a019801eb010100000ee702000ed52bf309860181cac3f5853af3aac0eb23abccda8d0be3eef3af0ac78ec8e5290007019801afc2f7030007019801828ab37aea86cf3fb9f8db0b0005019801c680f903000e019801ddf766e9f32c8dd51edb9b12f3c90c83dd110007019801dbfb020008019801d501001a019801e6010200000ee502000ed72bf509860181dc9a8ee73afbaee3e923b0b5d5bf0be5bcc7950ac8c6ec87079fedc8d903c2ecf9ad02b5a4c2f301c19cb4817afae6f53fc2ccb91c8efab911c8b3a308eb8cf1048291bf02b4bdd90195f2ad66e9f32c93d71edb9b12f6930c85af06929f02e5b101dc9970a933871ed11c0ed70a9b0a890983038101e701a5694d372321150f0b07050301130ee40102019b00330101000100
      (by decide) ⟨889, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block73 (.nil))
      33 2503 0xce52a8309861ef3bc8bc8df12c5a486f8b908b6e1ebf0f706978c82a89302e7cba3fafd01d7e0af96cb7181dbe19533afa9dadb1ee999839d0aa388abdf099aadc0f5098a90a4a70388e4c0a70383b08c8d01ebd5f3b158000a01b901dacbd503000901b9018cf8c303000501b90182cba773b3af26bbe51edb9b178aa30abeed06929f03a68518000b01b901e501001a01b901af01000516fe010cf92a9709861fa3e5e682db12e2a3bd9b9d08c3f8eda3d306a0e194b3df02ebfdcf8bf101dab1e2d3f772b2b9e2e933ffd4b8c71f99b2d5910ab390f1db09a8e0a1c90998a9d4c3038dcae0c303888df1c101eec6b9f557000a01bd01d2dbe303000901bd018be8c503000601bd0197c366e9f326f7f91edb9b17aeaf0acfa106929f03ab9917000b01bd01f901001a01bd018b0100090a88010cff2a9d09861fb2a5c1948d12eafcf3f2bb08c7f2fabfd506a3d4a6d0e902eda6a8eac701db96fef39172e7bcb08f3497e1a1c11fa7edc7a70ab7f9ed8d09ad898baf099ccaefe5038f8383e50389c3cff701efb582a357000a01bc01e39ec503000901bc018e96d303000601bc01d4e566e9f32789ff1edb9b17b9990ad49706929f03acdf17000a01bc010cff02001901bc01118102000505e201fb02000d832aa109861fbbfad39fd912f0e398accf08cac4adfd8106a5cbddb9c502ee96e4d4ab01dbdabcb2cd738ae8e3d334a7e9e7bd1fb1bfbe8b0abb9594d909aff9d1f3099fb6acd1038ffdf0d1038abce49b01effedd975a000a01b901eea0b103000901b9018fe08703000501b90184fdd166e9f32796831edb9b17c0b50ad7bb06929f03ade318000b01b9018301001a01b901fa01000602f301852aa309861fc0e59ca5bf12f3d6aac9d908cbed87dbd706a6c7b8edf302eecf82c99d01dbfc9b92ab739cbefdb534afee8abb1fb6a8b9bd0abce2e8bf09b1b1f59509a0ec8b870390bba787038af9aead01f0a3cad156000a05d601f3e1a703000901ba0190c4e103000501ba0185928766e9f3279c851edb9b17c4830ad98d06929f03aea518000901ba01220d8503001a01ba01f7010103000708d701d102000d9d2abb09861396bc85a6d108dbd5bccbdf06b29481e29b02f3f1e9c3f501df918c8f9374f0c9b2cd3590a1aea31ff09482950ad086d68709c2d59cad09b1f0f88f03969cb48f0390d0a88501f3ddec8954000a01b301e8eaef03000901b301a3a3cb03000601b301878f77acd727e49d1edb9b17efab0e000701b301b4bd02000b01b3019d01001a01b301d001000602e901a12abf0986139ca2a9e0e508dea6f0898b06b48bb8caf702f4e2a5add901dfd4c9cecf7593f5e69135a0a9f49f1ff9e5f8f90ad3a1fdd309c5c5e2f109b4dcb4fb039797a0fb0391c9bca901f4a7c6fd50000a01b601f3aedb03000901b601a4efe703000601b601affb77d0e327f0a11edb9b17f6c70e000701b601b5c102000b01b601a101001a01b601c901000508d501c702000da32ac10986139f95bbfdef08dfcfc9e7e106b58793ffa502f59ac3a2cb01dff6a8aead75a5cbfff335a8ae979d1ffecef4ab0ad4efd1b909c6fe869309b69293b10397d4d7b103928686bb01f4ccb4b754000901b30122f8d0d104000901b301a5d5f503000501b30187c4b177e2e927f6a31edb9b17fa950f000701b301b68302000b01b301a301001a01b301c601000605ed01ad2acb098613add5978fa108e69b8ac18f06b9f1dd858b02f7b3d8eb8501e19f828d8375fdfb80dd35d0c3c6932096dbdda50adcf3f4b709ce97b6bd09bd9eebbf039a87e7bf0394b4f99501f684d7d90184c6c154000504ba012392fa9f04000801b60105a9d4bb04000501b60188aabf78bd872894ad1edb9b188c9b0cfdcd06929f03b8cd18000b01b601ad01001a01b601b70101030006038101000db92ad7098613bf8884bddd08ee8fa4f99306bfd881bf9f02fa858ca8b101e2e9bacbb776e8809ba93680dd988720b3d1c1d10ae6c5eb9b09d6e98a8909c5e1a283039cf8ae830397a0b6814d000601cb01cfafbb03001a01cb01a58366e9f328b8b908000701cb0183e102001101cb01b901001a01cb01a5010100002c1c1612040101010101162d03030e14000709f60110a302000dbb2ad9098613c1fb96dae708efb7fed7e906c0d3dcf3cd02fabdaa9da301e38b99ab9576f9d6b58b3688e1bb8520b8babd830ae893bf8109d8a1adab09c79780b9039db5e4b90397dd809350000501b90170e08fe104001901b90189b9b966e9f328bebb09000701b90185b302001101b901bb01001a01b901a20102000001070081109502000dc52ae3098613d0baf1ec9908f683bfb19706c5bea5f9b302fcd6bfe5dd01e4b3f389eb77d285b5f536b0f6e9fb20d0c7a5fd0af097e1ff09dfbaddd509cea3d8c7039fe8f4c7039a8bf2ed59000601b201b3f19f03001a01b2019fc766e9f328dcc508000701b2018dcd02001101b201c501001a01b2019401000605d101cd2aeb098613dc87bae0c108fba6a6abef06c9ad93caeb02feb7b7b9a501e5baee88e37898de9cfd36d187f5f320e3eb93c50af6ceb19709e59beadd09d3fad29f03a1dece9f039bfe9bb54b000501b50171f6f2b704001901b5018af19f66e9f328f4cd09000701b501949502001101b501cd01001a01b5018901010000108102000dd32af1098613e4e0f1b7df08ffa0b3c7f106cca0a5e7f502ffe09197fb01e6a08aa7fd78cde0eaa336e994deed20f2a685db0afbb7acc909e9c4d4c309d89bedc103a396f1c1039db3f9eb55000601b501a993a903001a01b501aec166e9f32986d308000701b501998b02001101b501d301001901b501108002000501b501f902000dd92af7098613edbaa88efd09839ac0e3f306cf93b884ff038188eaf6d101e785a6c7977982e3b7c93781a1c7e72180e0f7f10b80a0a7fb09ededbea909dcbd88e303a4cf94e3039ee9d8a14f000501b50172dbb49b04001901b5018bebe366e9f32998d909000701b5019e8102001101b501d901001a01b501f8010200000ff102000ddf2afd098613f693dee69b098794cdfff506d286caa2890382b1c4d5a701e7eac2e6b179b7e684ef3799aeb0e1218f9bea870b8589a3ad09f296a88f09e0dea48503a687b88503a09fb6d755000501b201738dd58d04001901b2018ca98566e9f329aadf09000701b201a2f702001101b201df01001a01b201f001020000000df12b8f09861490a082ebf5099382f5d3fb06dae080f9a70386abd1f1a901ea9a97c3ff7ad6edece137e1d4ebcf21baccc0c90b93c495c309ff90e5c109edc1f5eb03aab0a1eb03a4c0d1f901b9c98ec574a4b7e33dedda971c8efab910efafef08eb8cf1048291bf02b4bdd9018de0eb66e9f329e0f11edb9b12b6dd0bb1d906929f02e5b101d6b770a933871ed1210df10a9b0a890983038101e701a5694d372321150f0b07050301130fd9010101b5003f0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block74 (.nil))
      26 2126 0xc9f29bd09861dcaaa8efded11dfe688fedb0888d1a6ffb505f5a282ffc902d89b8cffe701cec3bafff16c9792dbaf31969492a11dc0bfa4c709eaeab6ed08e7fbeecf08d8b7bbc502f7fecfc502f2e7e99701e1cbfcc366c5b8cd5c000501ba019792ef03000901ba01f182d903000501ba0180c56ebbdd24e99f1edb9b168bf90e000701ba01acbd02000601ba019b1ed1220c9f06001a01ba01bf0101000012b702000ca329c109861dd3ffa189b911e5ccadb8ef088ba2dabce105f799b9e8a502d98bc8e9cb01cf86f8bfad6cbabf8ef331a69cd89d1dca919bab09ee85deb908eaecb59308dba2f8b102f8f9bcb102f3e0fdbb01e295d7b766e6f99964000501d201a2a8b303000901d201f2cef503000501d201a9b16edfe924f5a31edb9b1693950e000701d201adc902000601d201af1ed1220ca306001a01d201b60102000013021407182b020201260801010c080515000806c40112a502000cab29c909861de7a9c5a0d111f198f6ad970890c5c1b7b905fb88a7b9dd02daecc0bd9301d08df3bea56d8197f5fb31c6ade4951dddb588f309f4bcadd108f0cdc29b08e0f9f28902faef968902f5d3a68301e3a98d9f67a9fab15f000501bb01b8d3bb03000901bb01f5e7ad02b4bdd97dfb896fa881258dab1edb9b16a1cd16000701bb01afe102000601bb01d71ed1220cab06001a01bb01a40102000001070081000caf29cd09861df0fed7ac9d11f6ff9ae7ab089396f4f4e505fcffdea2b902dbdcfca6f701d0d1b0fde16da4c4a9bf31d6b6aa911de786ffd709f7d7d59d08f3be88df08e3e5aef502fbea82f502f6ccbaa701e3f2e89367cbbafd65000501bb01c3e8ff03000901bb01f7b3c902b4bdd97ea3f56fcc8d2599af1edb9b16a8e916000701bb01b0ed02000501bb013deb1ed1220caf07001901bb01129b0101000011ff02000cbd29db09861e92e8d6d4e7128ba59ab2f1089cb3e98bbf0683e1de90fb02dee6cdd99501d2bdc89bf36ea09fdded328ed49f831e88e5dfb50a82f79fe708fdc7ffcd08edddc3ef02ff97ffef02f9f4c1a501e5f4e6a961000a01e401eaf4ad03000901e401fcfeab03000501e401b2ef70cab725c3bd1edb9b16c28b0e000701e401b4d702000601e401b11ed1220cbd06001a01e401fe010200001d1306130b0c061104032d030d02040610000000050e040147040f04012d041701010e28000b01ea01c129df09861e9cbde8e0b312918bbeed85089f859cc8eb0685d994f9d702dfd789c2f901d38185dbaf6ec3cc91b1329edce4ff1e92b7d6990a8692c7b30980b8c69108f0c980db038092ecdb02faedd5c901e6bec19d56000901ea0122f689f104000801ea0104fecac702b4bdd97fdbdb70eec325cfc11edb9b16c9a717000701eb01b5e302000601eb01c51ed1220cc106001a01eb01f501010000720501040c060218050d060f04051818031203011400000012010b0f03181711081818030c040303102e000b03a401c729e509861eaafdc3f1e51299e4f5c4a308a2ffa9e4ed0688cca796e102e0ffe3a1cf01d3e6a1fac96ef8ceded732b6e9cdf91ea0f2c8af0a8afbc2e50984e1aff708f4ea9bfd0381cb8ffd02fca3b3ff01e7ad89cb56000a01b90186ea9703000901b90180fcf103000601b90198fd71a4d525e1c71edb9b16d4910e000801b901b501000601b901e31ed1220cc706001a01b901e901000603a401c929e709861eafe88cf7cb129cd887e1ad08a4a883c3c30689c882cb8f02e1b88196c101d48880daa76f8aa4f8b932beedf0f71ea5dbc3e10a8cc996cb098699d39908f69ffab3038288c6b302fcdffe9101e7d1f78556000a01eb018cb4f903000901eb0181e2ff03000601eb01adb371b6db25e7c91edb9b16d7df0e000701eb01b7fb02000501eb013eed1ed1220cc907001a01eb01e501010000240f09110611080f0402031718010301080d1200000002010101020118031418600f0603011e2a01122e000a0682010ccd29eb09861eb9bd9f839712a2beac9bc108a6f9b780ef068bbfb9b3eb02e2a8bd80a501d4cbbe99e36fadd1abfd32cef6b6f31eafadbac50a8fe4be9709898a99dd08f98bb79f038383b39f02fdd992b501e89bd1f957000a01b90197cabd03000901b90183af9b03000501b90180d69f71dae725f3cd1edb9b16defb0f000701b901b98702000601b901811ed1220ccd06001a01b901dd01000601b901d329f109861ec7fcfa94c912ab97e2f2df08aaf3c49cf1068eb2cbd0f502e3d196defb01d5b0dab8fd6fe2d3f9a332e7839fed1ebde8acdb0a94cdb9c9098db383c308fdacd2c10384bbd6c102ff8ef0eb01e98a9aa756000a01b901a8aae303000901b90185e1c503000601b90193c17290f92685d31edb9b16e9e50e000701b901bad902000601b9019f1ed1220cd306001a01b901d101010000000cd529f309861ecce7c39aaf12ae8af58fe908ac9c9dfbc7068faea785a302e489b4d3ed01d5d2b998db6ff4aa938532ef87c2eb1ec2d1a88d0a969b8daf098eeba6e508fee2b0f70384f98cf702ffcbbafd01e9af87e15d000a01d001adf5c503000901d00186c7d303000601d001a7f772a2ff268bd51edb9b16edb30cfdcd06929f03bb9f17000501d0013fa91ed1220cd507001a01d001cd010100000f0504062a041412054603010c12000701c10111c302000cdb29f909861edba79eabe112b6e4abe78708b096ab97c90692a1b9a2ad02e5b28eb2c301d6b7d5b7f570a9ace0ab338794abe51ed18c9aa30a9b8488e109939490cb098383cc990386b1b09903818199b301ea9dd08f0184c6c19f3dedda9723bed5eb10efafef08eb8cf10588f9fd02b4bdd90181e59972d991269ddb1edb9b16f89d0ab6d306929f03a3bb01d6b770a933871ed1220cdb0a9b0a890983038101e701a5694d372321150f0b070503011311c2010201ba002d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block75 (.nil))
      31 2607 0xbb328d109861bc5afa6c4e910c39cb0dcbf0be6efd9d4ad07c1bbb9879105c189baf49503f7cff39c8f02c0bebdd7db01c0a5bece9d64dce3ec832de4adb18d1bbc9b9dbb09948989e9089a9cfea3088be1d0e102de89d4e102d9a0c5cb01d285e6875fbce8c93dedda971fe9cdc370000901bd01c5f8e502b4bdd974b1e166ed9922a4b31edb9b14c98509aceb06929f038ef91f000501bd0138ff1ed1240bb307001a01bd01e90100060ad801bf28dd09861be2aedce7cd10d4cf9e8afb0bf3a6a7e3a107c9afd3bf9505c6efdfaea902c38ff1958701c1eff78cd165c6e986cf2e94c783811bd99181e7099ddb80cd08a2eed1ef0894a487a502e0fa9ba502dc8c82b701d3e2f6e360a1aaad60000501c0018b8e8f03000901c001caddb902b4bdd975aca567d9bd22c8bf1edb9b14ded909b6d706929f03929d1f000601c001bb1ed1230bbf06001a01c001c10101000014a302000bc928e709861bfac3ca84cb10e38ef99cad0bfdd3e8efd707cffb9498c305cbdaa8b48f02c5a986ddc101c398d0eba7669f9887b92ebcdcb1f71bf19deae109a5dfa3cb08aa888299089bb0dfb302e3adabb302debaf59101d59b9a8560f58beb6a000501c401a783f903000901c401cedbff03000501c40192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601c401ed1ed1230bc906001a01c401a201000901c4019d02000bcb28e909861bffae938ab110e6828bb9b70bffdcf5f29507d1a3edf79905ccd683e8bd02c5e1a4d2b301c3baafcb8566b0eea19b2ec4e0d4f51bf686e69309a7acf7b108abc0a5bb089ce6bde902e3eae1e902def7bfa301d5c087bf6185ec9164000501c401accedb03000901c401cfc28d03000501c401a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c117000501c40139f71ed1230bcb07001a01c4019c0100080c8901149102000bcf28ed09861c8983a595fd10ebe8aff3cb0c83ef8ff79107d3f5a1b4c505cecdbad19902c6d1e0bc9701c3fded8ac166d49ad4df2ed4e99af11bffd8dcf709aac89efd08aeb0ebff089fd1fad502e4e5ced502dff0d3c701d689e2b361a7acdd65000501c001b7e49f03000a01c0018ea902000501c001cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601c0018b1ed1230bcf06001a01c0019001020000148b02000bd128ef09861c8dedee9be310eedbc290d50c85f89cf9cf07d59dfb939b05cfc99685c702c789feb18901c49fcbea9f66e5f0eec12edcedbdef1c84c1d8a909ac95f2e308afe98fa108a187d98b02e5a3858b02e0ad9dd901d6aecfed61b88d836a000501c001bdaf8103000901c001d1f4b702b4bdd976e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601c001951ed1230bd106001901c001148a0102000013ff02000bd528f309861c97c380a7af10f4c1e6cae90c8a8ab6fecb07d7efaed0c705d1c0cceea302c7faba9aed01c4e389a9db67899da2852eecf683eb1c8e93cf8d09afb19aaf08b2d9d5e508a3f395f702e69df1f702e1a6b1fd01d6f8aae161d9cdcf6b000501d301c8c4c503000901d301d3c0d303000501d3018cf7699fff238ad51edb9b1586b309c8dd06929f03989f17000601d301a91ed1230bd506001a01d301fe0102000008100317186113052c0a12010c12000a0994010bdb28f909861ca682dbb8e110fd9b9da2870c90a5de868507dbe9bbecc905d4b3df8bad02c9a393f9c301c5c8a5c8f567be9fefab2f8582ece51c9ccec1a309b49a95e108b782bfcb08a894b19902e7d6959902e2dc90b301d7e6f38f628beec161000501bd01d9a4eb03000901bd01d5f2fd02b4bdd977ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501bd013ac71ed1230bdb07001a01bd01ed010005098e010be7298509861cc38291dbc5118ece8ad0c30c9cdcac94f907e3ddd6a4cd05da9a83c5c102cbf4c7b6ef01c792de87a968a8a589f72fb59cbed91cb9c4a5cf09bdec8cc508bfd4939708b0d6e7dd02eac6dbdd02e5c7cd9f01d9c483eb62f0b0a53dedda9720fae5b769000901c101dad7d102b4bdd978c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d951f000601c101831ed1230be706001a01c101cb010103000704b5010bf3299109861ce081c7fea911a080f7feff0ca992faa3ed07ebd1f0dcd105e080a7ffd502cec5faf49b01c8dd96c5dd6992aaa4c32fe5b690cd1cd6ba89fb09c7be83a908c8a5e6e308b9999ea102edb7a2a102e8b38a8b01dba194c763d4f28961000501ba019ca68303000901ba01dfbca502b4bdd979bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601ba01bf1ed1230bf306001a01ba01ab01010000139702000bfb299909861cf3abec95c111abcdc0f3a707f0f4d7d7a905e3ef95d18d02d0a6f2c7e301c9e491c4d569d9838bcb3085c79cc51ce9ddf7c309cdf4d2c108ce86f3eb08bef097f902efacfbf902eaa5b2d301dcb4caaf6497f3a164000501ba01b2d18b03000901ba01e2d4dd02b4bdd97a90f96bf6f123fcfb1edb9b15cafd09e7f306929f03a2d11f000501ba013be71ed1220bfb07001901ba0113960102000012f902000c8729a509861d90aba2b8a511bd80aea1e307f8e8f28fad05e9d5ba8ba102d2f8a6858f01cbaeca83896ac388a69730b5e0eeb91d86d3dbef09d7c6c9a508d6d8c7b708c7b2cebd02f29dc2bd02ed90efbf01de91db8b64fcb58565000501bb01d491d703000901bb01e7b9b103000501bb018bbd6ce39524a1871edb9b15e0d109f1df06929f03a5f517000601bb01a31ed1220c8706001a01bb01f80102000001070081000c8d29ab09861d9eeafdc9d711c5d9e4f98107fce2ffabaf05ecc8cca8ab02d4a0ffe3e501cc93e6a2a36af88af3bd30cdedd7b31d958ece8509dcafc4d708db81b19d08cbd3e9df02f3d5e5df02eec6cdf501df80a3b965aed5f765000501e101e4f1fd03000901e101e9ebdb03000501e101c8df6d99a724b38d1edb9b15ebbb09f6d506929f03a7c717000601e101c11ed1220c8d06001a01e101e90101000029021818170122040412010605010e0000003e05030101281704051205161b190e26000a02f5010c9129af09861da8c08fd5a311cbc089b39507ffb4b2e8db05eec083918702d591bbcdc901ccd7a3e1df6b9bb7a78130ddf69daf1d9ee0c4e909dfcaeca308ddf1f7e108cebfa6cb02f4d0d2cb02efbfe29901dfc9fead65d096c33dedda9721f087c163000901b701ebb7f702b4bdd97bf1cb6dbdb324bf911edb9b15f2d709f9f906929f03a8d31f000601b701d51ed1220c9106001a01b701df01000501b7010c9729b509861db6ffeae6d511d499c08ab30883aec084dd05f1b395ae9102d6ba95ac9f01cdbcc080f96bd0b9f4a730f68386a91dad9bb6ff09e4b3e7d508e29ae1c708d2e0c1ed02f688f5ed02f0f5c0cf01e0b8c6db6682b7b53dedda972280e7e710efafef08eb8cf104edeaa102b4bdd97caeed6df3c524d1971edb9b15fdc10cfdcd06929f03aaa501d6b770a93cf31ed1220c970a9b0a890983038101e701a5694d372321150f0b070503011312d1010101b400390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block76 (.nil))
      25 2370 0x10302144c050f1a020c010a01010e000000060314090d052c04340c06040c1f000a06b4010601ed011a88f385e2df0fd291e9eeb90b968cddf3bb078e888d9af718000601d50103dcd9c9fbe906000601cf01029e82c5fdbf06000601c90101828194969106000501c3013cd5efe89905001901be01050392010a01b901050392010501b40101c489fcbb0500050392013d01aa012b01001b01aa01179b010bcf024e9ad991a89d0ae528830986059bb0cdfa9302afadaf88fd01b681cfb8cb5fabc1ff952bab86dcdb1a809dd19d08d5b4c5df07e28a9ef507d4b1eea702cbae8aa702c6e5fa8d01c6e8b9b15aafbcff41adfee91e8fe9d511e9d19161000501e901a6eac302b4bdd96e95a766e9f320b9e51edb9b13bca30cfdcd06bee102f9cf01e2c970a935f91ed11f0ae52b001a038801cd010300000006000601ee011ab4b29796f50fec9e8df4930ba8ded389e90799f6b4eefd05a48a84d1b103e2f4f183a302b3a7bca4ff02a1dfddb59530000601be010183da87c6db06000501b8013dbb8c87b305001901b3010503a2010a01ae0102b5a4c2f305000601a901c6d18ce901b9c98ec509003e019f012b0af703001a039201cb010ba7024f9d96c5c4df0af72895098601b8b1a4969960cac9e7872bf3ad97c91aabcea7df08e3efb7f507ef84dca707e195c08d02cfd6f48d02cb8795af01c9b492bb0184c6c19f429b84a31ec28ac71287afdb55000501f301ae81c102b4bdd96fcd8d66e9f320eff71edb9b13dce108fbcf06929f02fec51f000501f30136d31ed11d0af707001a038601a5010300000d030a18173116020e0901021201010315000b0ebb010601de011accc784b3f30ffadde985c50bb38c94969f07a0c1f5c8ab05a8f4cdd79703e6aedc87b502b5c0d1edb902a3e8eab7d301b9d9fdf4ef0184d2c7d3bd61a2f8e7f13df3a9fca5460019019801079fedc8d905004c0193012801001b01930116a1010b93024fe5d58d9bd90b81289f09862c9bc2c6bf1ac3db90d908ebf3daf307f69e8cd107e8a2989b02d28a849b02cdb6888901caecb5dd5c9a81933dedda971ede80b146000901d301b2808702b4bdd970b39b66e9f3218e811edb9b13eee70983e906929f0381a31f000601d301851ed11b0b8106001901d3010b900103000001070081000b8f28ad09861aeeb183dcbd108f83e8d18b0bc1cbefa7d107a9dee9df8505afd6cdc5d903eb99a58d9b02b8caa39fd702a6dbfcd4dd01bbc69593810185fba1b293629ed49c9f2cd3e0bbb11ae5b9f0b708f793a5bd0880a883bf07f29aad9502d5b8819502d0de8f8701cceeb3f35d8fa39d7e000501cc01858bdf03000901cc01b7cae903000501cc01c29566e9f321b88f1edb9b148889098fa706929f03858d17000601cc01cb1ed1260b8f06001a01cc01e9010005039501db02000b9328b109861af88695e8891094ea8d8b9f0bc5de89accd07acb09d9cb105b1ce84aeb503ecca838eef02b9badf89bb02a7c681efa901bc89d2d2bd62c280cfe32ce3e981ad1aef8be79b08faaecd89088398ca8307f585ea8102d6b2ee8102d1d7a3ab01cdb88ee75db0e3e970000501c90190a1a303000a01c901978502000501c901eb8166e9f321c4931edb9b148fa50992cb11000501c9019901000601c901df1ed1250b9306001a01c901da01020000000b9528b309861afcf0deedef1097dd9fa8a90bc7e796af8b07add8f6fb8705b2c9dfe2e303eda2b28fd902b9f2fcfead02a7fb84bccf01bcabb1b29b62d3d6e9c52cebeda4ab1af3f4e2cd08fbfca0ef0884d0eda507f6bbc8b702d6f0a4b702d293edbd01cddcfca15dc1c48f73000501cc0195ec8503000901cc01b9fd9302b4bdd971ffb766e9f321ca951edb9b1492f309949d06929f0386df1f000601cc01e91ed1250b9506001a01cc01d30101000015c502000b9928b709861b86c5f0f9bb109dc3c3e2bd0bcbf9b0b48707b0aaaab8b305b4c196cbbf03eed39091ad02bae3b8e89102a8e589d79b01bceeeef1d762f7839d892cfbf5eaa71afdc6d9b108ff97c8bb0887c1b3e907f9a785a302d7eb91a302d38d81e101cea6d7955de384db76000501c601a181c903000901c601bbc9af03000501c601a8a366e9f321d6991edb9b149a8f0997c106929f0387eb17000501c60137fd1ed1250b9907001a01c601c40102000015af02000b9f28bd09861b9585cc8aed10a69cfab9db0bd294d7bbc107b4a4b7d4b505b7b4a8e8c903f0dc9d93eb02bc8c92c6e701bdd48b90f163ac85eaaf2d9482d3a11b8c81cbc7098480c3ed088bea9dcf07fdc8a0c502d9a3b4c502d4c2e09701cf959fc35e95a5cd70000501db01b1e1ef03000901db01bdfbd902b4bdd972e5c566e9f321e89f1edb9b14a4f9099cb706929f0389bd1f000601db019b1ed1240b9f06001a01db01ae01020000032807012704020305121b0411020e14000b03bd01a728c509861ba8aff0a28510b1e9c3ae830bdab98bc5b907b9c79ecf8d05bba396ba8103f3bdd9979302bded8a9aaf01bedb868fe963f2ded1b72db493df991b9fa5b98f098ab793850891cbaad708839f9a9d02db998e9d02d6b588df01d0a8d5ab5ed8a6e566000501e001c88cf703000901e001c1949103000501e001b79d66e9f32280a71edb9b14b3b109a2ff06929f038bd517000601e001c31ed1240ba706001a01e00191010100000e06023116170301041202130401021402011218000701de01158502000bab28c909861bb28582add110b7cfe7e8970bdecba5cab507bc98d28cb905bd9acda2dd03f4eeb798e702beddc6849301bf9ec3cfa564968b84fb2dc49ca5951ba8f7aff3098dd2bad10894bbf19b08868ad78902dc93fb8902d7ae9d8301d0f2b09f5ef9e7b16b000501dd01d3a2bb03000901dd01c2e0ad03000501dd01e08966e9f3228cab1edb9b14bacd09a6a306929f038ce117000601dd01d71ed1240bab06001901dd011584010200000f05040c0c172905031813050e0703011017000a01ca010bad28cb09861bb6efcbb3b710bac2fa85a10be0d4b2ccf307bdc1abeb8f05be96a8d78b03f5c6e699d102bf95e3f98501bfc0a2af8364a7e19edd2dcca0c8931bade0aba5098fa08eb70895f494bd0887c0b5bf02dcd1b1bf02d7eae79501d1979dd95f8ac7d73dedda971fd8ed9d10efafef08eb8cf104c3c6bb02b4bdd973f4bf66e9f32292ad1edb9b14be9b09a7f506929f038da701d6b770a938e11ed1240bad0a9b0a890983038101e701a5694d372321150f0b070503011314fd010101c000290101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0x10830200050601fb0100050601f30100050601db0100050601d30100054f01cf02022e04090c041c18170b050702010e050fcd020300000fcd021b040c081206130203180e0a020b07030101122e00051601bd02041301041017322f040d040204020e050200000fb11700050601a301000506019b020100000f890700050601f90100050601f30100051e01ef0274041314091817011c1404090406010110050200000eed1900050601e9020100000ee702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block78 (.nil))
      35 280 0x11ed026e0301041a1804140f04052b0103010d0705121600051c01e90100051c01e1020e0303011b3b01050b14180d0b010e0502000011d51700050601d10100051f01c5021c181104020115030e0d0f0303010e0511c30203000011b31a000506018f0201000011850211091008301501011d120e0408010e0511831a00052901fd0100050601fb0100052301d302080401100a30130504100413050c07020301120510d11800052b01cd0100050601c90100050601bb0201000010a902100102013018080d1b16011207010e0510a71a00051b01a502400818100809080401021105021b1501100510a31600051d0197021302020513050c0c15030f090414110718011205109502030000108b02012000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1289component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block79 (.nil))
      36 290 0x14a1020e05040f1e03210906010c3507010e05149f1500051c01950203010202100801181303020190180c0c011005149302030000148f0201000014832300052301f102030104022801060118171917010e07010201120513ef1800051d01cf0201000013af020303011006110929071c121b0c0513ad0203000013991e00050601fb0100053501ed020403060127090e09011434190c0512eb1200054501e302040618040f050e3a1204040604010b01100502000012d51900050601c30100050601b90201000012a702082f011404040d070f2001030d050301100512a51c000519019f021003020316150205181c2c0c09040e05129d0203000012810201000011f90272062c040f09100106011020020b090101011205023600450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,true⟩,⟨1307,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block80 (.nil))
      36 327 0x19bf021a0405011217071514060f21030c0704100519bb020102021a16020e0802482d031503180c010107010201160519b90205000018810201000017e302032d060e5e1d010202021204021a0c0b100517e15300051901c7021134022e030e0a100602021501010e0517c30203000017a1020103032a0402026a1e140404021815010201120502000016d10201000016a7021d061740030402191604070305060101100516a34f00051b01ef020e070110020816161504120918120601100515ed1600053301df0100050601d70100050601c90100050601b30201000015970218230409011815020104141701031501100515931c00051b01890221011004041a290403181602030b040710051585020300001581020315041029080718110702020d050102100514ff0203000014ed3700050601c50201000014a702010900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1307,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0x10830200050601fb0100050601f30100050601db0100050601d30100054a01cf026b0602050a22041712010618180b0109030112050fcd020300000fcd0212081c134d03060305080a2a00051501bd020402240c018e021d1d0c0102010c050200000fb11600050601a301000506019b020100000f890700050601f90100050601f30100051e01ef0234040411031712040e0d21030405020210050200000eed1900050601e9020100000ee702010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1307,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block82 (.nil))
      35 278 0x11ed020d01051f060c06481809090302020e1200052001e90100052001e10219140415020118170114040713070a020301120502000011d51b00050601d10100051f01c5020901181a180b06181a05030d08010e0511c30203000011b31a000506018f020100001185020d0b020f0918140f0b1a0b0d18010e0511831a00052501fd0100050601fb0100051f01d30218180606080f0b010118130403170e0510d11400052d01cd0100050601c90100050601bb0201000010a90201020201011404181731481305110b15100510a71c00051b01a5023427100d0c0819010101181b010d0701100510a31600051d0197020402040303140518133545031404180a0c031205109502030000108b02012000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1307,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block83 (.nil))
      36 277 0x14a102070103031719185e15040512020e1a091005149f170005170195020e300c1d02041911110706020c05149302030000148f0201000014831e00051901f1021401251c061e0215080513ef0e00051f01cf0201000013af020c0d0105051012090130301403020e0513ad02030000139b2000050601fb0100053901ed020517021817017811041b020e01040301100512eb1600054501e3020b01181a041114061504110702070f01100502000012d51900050601c30100050601b90201000012a7020a0201052b01185c0e0818160b011401100512a51c000517019f02190c380430180206090403010c05129d0203000012810201000011f90214011606230c0c06072f03070f010e05023000450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,2,true⟩,⟨1307,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block84 (.nil))
      36 333 0x19bf0207040d121905014204021109080a01010201120519bb0212040404021613040217130612041b0908010403140519b90205000018810201000017e3021b130302120704101506121f02130301100517e15300051d01c7020a060d24165e160501181701020f03020201120517c30203000017a102020111072e1301041901110907010609100502000016d10201000016a7020d041902151b41010602110102010101100516a35100051901ef020c06081e181713040142010303010e0515ed1400053501df0100050601d70100050601c90100050601b302010000159702042b01290102030118180307060302010102120515931e0005210189027204021818181301010318110709010702010101010216051585020300001581020703031137581a052d01051105010e0514ff0203000014ed3b00050601c70201000014a702010900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1289component_07Block77 (.cons rankEight1155Head1289component_07Block81 (.cons rankEight1155Head1289component_07Block85 (.nil))))
      18 1915 0x19ef021a04025d030a07040102180901040202030102011700142b0119ef020803030101170113071503150330020c03040202140519eb0203000019e302012300081901060502030e1f1a014a0c0203010103011011000a06c3010601db0118f38badaf850ef8a0b4e9830ad5f2caa6b912000c01c90103c7a698e29306000601c301029196f5a1a506000601bd017c9686e0cb05000501b80139f99ce0a305006801b301280aa703001a038c01e9010005038c01d9a2888d8f0aa727c5098606e59aafa48d04fdb5bca38102a1de8fe1af01adebd6a0e95b87d1e0b729b282a09918eae7e08f08a3cda08507b5b9d9d707a8afff9d02bcbdf39d02b88fffdf01bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf048e8d9102bbd4d7699c9d67e2df5cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b36ee333c31e9b210aa70193001a038c01f40103000019dd020009000601db0118f7f5f6b4eb0efb93c7868d0ad7fbd7a8f712000c01c90103c7fec7e2fd06000601c3010291cbf7eecb06000601bd017cae93c9c505000501b8013a84bcaaed05006801b301280aa903001a04c401dc010cf9024ae7e1e39ec10aa927c7098606e6c38982e304feb197d7af02a296add6a101ae8db580c75b99a7fa9929ba86c39718efd0dbc108a59af3eb07b6f1fcf907a9e5ddd302bcfba9d302b8ccc9f101be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf098797916a000504d701bc91f969b0d367f6f15d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd70a933cd1e9b210aa92a001a04d701ee010400000e070102141c2d01020e051d0d0504031016000514011402041903131a1b2a01070908060e0f000c0de5010602f9011986b5d1c69d0f83ecfdddab0ade96feb0b112000c02e70103ca87d4e5bb06000602e1010292eaffd6bd06000602db017cf6ba84b305000502d6013aa69b8acb05001902d101079fedc8d905000a02cc0102b5a4c2f305000502c70101bcb4cbb101b9c98ec50188bad7e90186ca91a30184c6c19f56eb94fd55d28aff54acefab3fd78fb13ee6eebb3dedda972dbe9da32cee85e12c97c0b51cf986ff1cc683d51c8efab91ba5ab951af59d871ac1a6d311af84991190b5b310efafef0cb3f0db0c9e81c90c86b4bd098cb98708fcb4ad08eb8cf105e581b305dae79105cfe5a50491a5c9048a80c3048291bf02bdc9df02b999f502b4bdd9019d002401c6014901001b01c60119b701050404132207010511090402090101020101010214054b93a0f4d2d70aaf27cd098606eabd969ee50581a4a9f4b902a3bf87b4f701aef2d19fe15bceaac7bf29d293ac9118fe8bcdd708aa83ef9d07bb9ae6df07ae86f8f502beb3ccf502ba82a8a701bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb98705cfe5a502bdc9df69edf568b3a75dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1e9b210aaf01ad001901d7010cdb0103000017fd02000a000601d90119d8c9aba8e30fb592b3cbd50b81b1dbdacf0780f18be89b18000601c10103d5e5f3f3c506000601bb010299f0abf8c306000601b50101809093fccd06000501af013be5b3feb505006501aa01270ad103001a039701fc010c87024d89dc81faa90ad127ef09860591dbbbeec702aafb83f88901b3b09bfb9f5dfae3fdc12adadbfeef19d083ffa908c5abffe307d3d7bea107c698be8b02c6c7ea8b02c28894d901c3f7f2ed5987fa8341a7fbcf1dd7fe8111e7fee760000501ed019eedb702b4bdd96cc98b66e9f31ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed11f0ad12b001a039701fe01040000132c061a01182d17020101010c12000a039d01df020003000601d90119e78986ba950fbdebeaa2f30b87cd82e2890784eb99849d18000601c10103d7ef80f68306000601bb01029b8fb3e0b506000601b5010180d8bab7bb06000501af013c8792de9305006501aa01270ad703001a039d01de010bf3024db59b93aebf0ad727f509860594cece8bd102aca3ddd6df01b495b89ab95eafe6cae72af2e8e7e919debef1bf08ca94fb9507d880a88707cab9d9ad02c8808dad02c3bdf38f01c4e6bb9b59ba9af541cce9891de8dea711f285b160000501f301a19fe103000501f30186ad66e9f3208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed11f0ad723001a039d01ef010400000f1e1b0118150313051a0c020202010102011218000903880117c1020004000601d90119f5c8e1cbc70fc6c5a0fa910b8de8a9e9c30788e5a6a09f18000601c10103d9f88df8c106000601bb01029caebbc8a706000601b5010181a0e0f2a906000501af013ca8f1bdf105006501aa012701001b01aa0117c0010be7024de0daa4e2d50add27fb09860597c1e0a8db02adccb7b5b501b4fad4b9d35ee4e9988d2b8af5d0e319ecf9e3d508cefdf6c707dca991ed07cedaf4cf02c9b8b0cf02c4f3d1c501c5d583c959ecbbe741f1d6c31df9becd11fc8bfb08eb8cf104a3d28b02b4bdd96dc3cf66e9f320a1dd1edb9b13adeb08e6a506b9f902f7b701e1a170a935d11ed11f0add0a9b0a890983038101e701a5694d372321150f0b07050301130be0010401ae001b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1289component_07Block87 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankEight1155Head1289component_07Block86 (.cons rankEight1155Head1289component_07Block59 (.cons rankEight1155Head1289component_07Block46 (.cons (rankEight1155Head1289component_07Block33 hcut04) (.cons rankEight1155Head1289component_07Block32 (.cons rankEight1155Head1289component_07Block31 (.cons rankEight1155Head1289component_07Block72 (.cons rankEight1155Head1289component_07Block68 (.cons rankEight1155Head1289component_07Block64 (.nil)))))))))))))
      32 777 0x1040102010f366318012c030102110103021213000903ea011993020004000602a10119959d8dabb70f8cdea1cda10ae4c3aaa4f312000c028f0103cc96b8e1d106000602890102948dbbd4970600060283017dc0a6e0b905000501fe013ac8d6ad8105001901f90107a8afff9d05000a01f40102b88fffdf05000501ef0101bbc7c5f701bba399b901898bad9b0185fc9fd50185e2a4bb579ebfd755a0c2d9558ffff73ffce1f33ec2c1fd3eb6b39331003801c6013301001b01c60119920105040402010d11170202020210010b070d02010114054bbfd7a882a50aa927d3098606eec28fa38f05849fb5ef8b02a4ebafe18501afda8387835c84bec6dd29eae2a093198cee93a508aefa86b707bfcfbcbd07a9e5ddd302bfefe9bf02b8ccc9f101bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf67f6f15d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6ee333cd1e9b210aa901ad001a03a101c901040000100d01090f4305181a0c070101020e14000a0390010601db0119a3ededa9f10f95c1f4e5f70aeae5f7ffd512000c01c90103cea1fdaac706000601c3010295adfeb39106000601bd017e89a2979f05000501b8013aeadce09705006801b3012801001b01b30118ef010cbd024bebc9c7fdd30aaf27d9098606f2c0efa2d9058795fca1fd02a695cfe0f301b0c096a0c55cb9ffbbdb2a838bb2b5199bba84d308b3e8d6f107c3fdaffb07ae86f8f502c1a9e5a902ba82a8a701c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c305d6b39902c0befb6aeaa968b3a75dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6ee333eb1e9b210aaf0aa70a890983038101e701a5694d372321150f0b07050301130cb70101b6000d750115e30200050601c90201000015ab02411f1513010105160d0707010c0515a91800051901e7020d08030106121858120e300603100e0514e30203000014c31a00050601930100050601870201000014810204010101010f090a0d195c0e0e16230d0201120513fd020320003d0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1289component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1289,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1289component_07Block87 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H3_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1297,1,false)] 1299 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1375 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1289,1,false)] 1293 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1289component_07_closed hcut01 hcut02 hcut03 hcut04)
