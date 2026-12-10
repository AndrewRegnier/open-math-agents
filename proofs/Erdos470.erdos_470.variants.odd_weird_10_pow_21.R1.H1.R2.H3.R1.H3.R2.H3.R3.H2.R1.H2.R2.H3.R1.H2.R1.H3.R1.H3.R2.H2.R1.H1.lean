import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1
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
  private theorem rankEight1155Head1301component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1451,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2299 0xeeb02000cd52b8f098614c9a68091e509acfa80888b06ede28085f7038efe8082d901efb28081cf7db2c9939138ffdbb79f2299b6edf90bb392a4d30a8fb2d5d50989bdd4eb03afe69cc7038394c6f902838a919155000601b601b7a7e527a0c8b5158f8aed0b87f3b305cde5e313000501b6018fc7c7739c87268bd5228cab16edb30f000701b601bb9f02000601b601a92281210cd506001a01b601ea01000509f201e302000cdb2b95098614d385cdf5cb09b1b18c92c506f181efa7990390bb84869701f0a3b5d0c17dedfdcedf399adc80f122a9d0e6f70bb8c5ccfd0a9498b3db098de3f9e503b1b2e6c90384cbfdf7028484f0df54000501db014ddbffcb27b394fb15998bc30b8d929d05d0b9ed14000601db018bc9739c87269ddb228cab16f89d0e000701db01bcf102000601db01c72281210cdb06001a01db01e20102000010030102250e0c1f02121c1a03010e0000000e0802030b0c0b11690902020c24000a0cbf010ce52b9f098614e3a4fa9bf509b8e2a0a3fb06f6b6fe89a70392f68ae1a901f1e0b9d3ff7ed0ffdce139c7dcfbcf22c4d1b0c90bc1c5e5c30a9c97a5e50994f98cdb03b487e1f70386fdd9c90285d1bae10194c395834e9991f527d294c515a9e1fd0b95f0a305d4f0d36a000501ad0190fcf773b3af26bbe5228cab178aa30f000701ad01bfcf02000501ad013ff92281210ce507001a01ad01d5010005048a010cf92bb3098609c7c4c8c6e70781a19bcdc30397ec9897cd01f4dac1dafb01809783f8e53aa1def18b22fad2c3ed0bd3c696cf0aac9589f909a3a3b2c703b9b1d8d3038be190ed0288eacee578b0bb8b50000501b001ead4b303000901b00191f1a103000501b00192dfd374e7eb26f7f9228cab17aeaf0f000701b001c58b02000601b001dd2281200cf906001a01b001bb010005048a01b502000cff2bb9098609cbfbd4d1a10784c18aeee50399a99c9b8b01f5cbf7a9ed0180d2b8b4b33abcdfbadd238aecbceb0bd8f9bef90ab0fae7ff09a7c9d7c103bafea2d5038d98c7eb0289e5aeb378e8a0dd45a7f09b25fc98f55b000901ad0194a29703000601ad01a3d5759dfd2789ff228cab17b9990e000701ad01c6dd02000501ad0140fb2281200cff07001a01ad01b401020000000d832bbd098609cef5dcd89d0786d6aaafd1039aa79ef2df01f697c5deb90180fa8686e73acedfebe92395d38dbf0bdcc6af950ab493fc8309aab8c5bd03bc86d481038e92ecbf028ab798e7798db9e956000501ad0187f1a103000901ad0195edbb03000601ad01d18175c289279683228cab17c0b50e000701ad01c7e902000601ad018f2281200d8306001a01ad01af01000608a001852bbf098609d0b2e0dbdb0787e0fa9087039ae6a09ec901f6bdacf8df01818decf0813ad7e084af239b86b5e90bdeace7a30ab5e0c68509abeffcbb03bccaecd7038ecffee9028ae08e8179a086af4f000501aa018dddb703000901aa0196d38d03000501aa0193e7d775d48f279c85228cab17c4830f000701aa01c8af02000501aa0141992281200d8507001a01aa01ad010100000e9102000d9d2bd709860794e0b7958f03a0dab0acc101fa8383b4a70182fbbedeb93bc3e2aaf723dbee99e10bf3fa88cb0ac8f7be9d09bd8990a303c2fd94df0394addae1028ecb8cb97aff9cf753000501aa01d3efbf03000901aa01a096e503000501aa0195f7df77acd727e49d228cab17efab0f000701aa01cef702000601aa019122811f0d9d06001a01aa019001000501aa018d02000da12bdb09860796f5d6d5fb03a1d8b3849501faced1e8f30183a38cb0ed3bd5e2dc8323e6d4eab50bf7c6f8e70acc90d2a109bff7fe9f03c485c68b0395a7ffb501f397ffd37ba4b6834d000501aa01dfc7eb03000901aa01a1e28903000601aa01a58b77d0e327f0a1228cab17f6c70e000801aa018301000601aa01a522811f0da106001a01aa018c010200000e8b02000da32bdd0986079880a6b6b103a297b4afff01faf4b983990183b6f39a873bdee2f4c923ec8892df0bf9adb0f50acddd9ca309c1afb59d03c4c9dee10395e591df01f3bcd7b97bb782c945a7f09b26e5b48112f3cd9309f3b4cd05a2c7db02d9d4950196bbe177e2e927f6a3228cab17fa957b000701a701d0c902000601a701af22811f0da306001901a7010e8a010200000dff02000dad2be70986079db5b598bf03a4d2bb8b9101fcb1bd86d7018499f5a8893c8be3efa7248788dcb10c82adc9bb0ad5dc8ead3c000601ce01c79eda8f04000601ce01c38d94ab04000801ce0118eab3bb04000901ce01c687ad0197ad8f0187dab15bdbbf2894ad188c9b14000701ce01d3a702000501ce0142e122811e0dad07001a01ce01fe01020000011707181813051813050705020104061000000002131f050a090a060201020101012f050e07122c000a04ed010db92bf3098603a7ccc3928d01fe94a8a4bb018590de9fa53cc1e582cb24a7bccead0c8d949a8f0adfa7cab92c0007019e01b7ee93030007019e0194de81030009019e0180dc8f03000a019e019fb90198b5930188d4ad5bdbbf28b8b918a1ef130007019e01d6cb020006019e019d22811d0db906001a019e01f1010006019e01bb2bf5098603a88bc4bdf701feba8fbee10185a4c588bf3ccae59b9124aceff6d70c8efad29d0ae0f494bb2b0006019801cafc86e9040006019801b0aef89304000901980184b89d030009019801c9e3bb0198cbe90188e8d75bdbbf28bebb18a5bd140007019801d791020006019801a722811d0dbb06001a019801ef010006019801c52bff098601fff793c29f018687c796c13cf7e695ef24c7f0c0a90c97faeae30ae8f386c5250006019201cdd18297040006019201b1b1faed0400090192019784e3030009019201ccb7c50199bd970189cea95bdbbf28dcc518b7c3140007019201d9ef02000501920143d922811c0dc507001a019201e50100050192010dcd2c8709860186d6e2bba93d9be6f88724ddbde1d10c9f94cb9b0aefa5aecd088fd6939503cfe1e4ef02dac7b18701b29ae3b55ec281df31c1878119a5f59b0dc0a4e906a6c4b103cec7cd019a97ef018a9fd15bdbbf28f4cd18c5fb0d8d8906e8ef03dc8701ee877cd9448122811b0dcd0bab0a950983038101e701a5694d372321150f0b07050301130ddd0101018f00350101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1451,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block0 (.nil))
      32 2389 0xfe302000c872ac1098620d1d2c0abb113cacb8d80b708f3ade3809906c3c3d9d5bd02fbe4cbd5b301e3efc7808577ae9f8c9b36a0d3f9f520c6e5c9930aecf798b109d1888f8708d1cbf4b9039b82daad02f0c3fc9301f6ceb69b5b000601bc01dab2b725aee5a7148d828f0ac3e2d105aba0e113000508f10188d3ad6ce39524a187228cab15e0d109f1df068ed103a5f518000601bc01a31ebf220c8706001a01bc01e20100050bee01d902000c8d2ac7098620e1f1ecd1db13d4aadae49d08f7e4ef8ad306c6e3c8f6df02fda1cfd8f101e4e0fccef777e9d3c7e936bbd4c3c720d6ffc2910af2aac0db09d5eded8d08d5f299b3039ccfa4af02f1fbb39101f7c995e95a000501bd0149ff8a9d25c1b1ed149782e50ac981bb05adf4eb02f180b3018997af739c8724b38d228cab15ebbb28000701bd01a7c701d5b96fe73cc11ebf220c8d0e001a01bd01d8010203000801bd01912acb098620ecdc8a95f713daeab9a6e108fadef791cf06c8f8e8b7cb02fe9fd2b0c501e5accb83c37891a19a9d36cdd4f4d320e1e692e50af5f7b0f709d987819108d8e187af039dd7d5db02f2f5d7e501f89b809d56000601bd0197c4e125cde4f1149dd8c90accc0d705afd7c702f1faaf0189c4db739c8724bf91228cab15f2d727000701bd01a8d302000601bd01d51ebf220c9106001a01bd01d10101030006038b01000c972ad1098620fcfbb6bca113e4ca878ac708ff96839c8906cc98d7d8ed02ffdcd6b48301e69e80d2b578ccd5d5eb36e8d5bea520f2808be30afbaad9a109ddecdf9708dd87aca9039fa49fdd02f4ad8ee301f995dfeb58000601ce01bc9cc725e0b1b714a7d99f0ad1dfc105b2abd102f3b1a9018a88dd739c8724d197228cab15fdc127000701ce01aaa502000501ce013cf31ebf220c9707001a01ce01c701010000172e011a09060402010119180c0a01021016000805ea01bb02000c9f2ad9098613f1c9c48fcf09858a93aa8106d0c396dac50381d8dbe3ab01e7b59dbbcd799bf0fad3378cd6a0bd2187cdad8b0b82c4b9d909e49f879f08e2e588a103a1b582b502f6a1d88b01fab9b4d354000501ba014aed91cf25f997bf14b584e70ad8ddf905b5f18902f5a5a1018ae3b5739c8724e99f228cab168bf928000701ba01acbd02000601ba019b1ebf210c9f06001a01ba01ba01020000010700810fb502000ca32add098613f889a2d2930988849bb0fd06d2d8b69bb10382d6debaff01e880ebf09979c3becd87379ed6d1c92192b3fddf0b8691a9f509e7b89ba308e5d3f69d03a2bdb3e102f79bfcdf01fb8b9f875e000601b30185cc932685cac314bbdacb0adc9d9505b7d3e502f69f9d018b90e1739c8724f5a3228cab16939527000701b301adc902000601b301af1ebf210ca306001a01b301b4010006079c01ab2ae50986148588dfd79b098df8abbef506d782f59d890384d2e3eaa701e99888d9b17a92d9f1ef37c2d7b3e121a8819f870b8dab8aad09edeac3ab08ebb1d29503a4ce96b902f990c68701fcaef3ef50000601b301b6c19b269eb0cb14c986930ae39bcd05bb999d13000501b3018bebb9739c87258dab228cab16a1cd0f000701b301afe102000601b301d71ebf210cab06001a01b301a7010006079c01af2ae90986148bc8be99df0990f2b3c5f106d99894ddf50385d0e6c1fb01e9e3d78dfd7abaa7c4a337d4d7e4ed21b2e7efdb0b90f7fac909f183d7af08eea0c09103a5d6c7e502fa8aeadb01fd80dea350000501ca014bcefbdf26aae3cf14cfdbf70ae6dae905bcfbf914000501ca018c98e5739c872599af228cab16a8e90f000701ca01b0ed02000501ca013deb1ebf210caf07001a01ca01a1010100001012100a3d012a06040808050c12000707b0010f8d02000cbd2af7098614a2a7c982cd099b9dcfdea306e0e2c380ef038989eff4e101ebeca9c6877bc4f7a4d93893d990d721d8cf8a810b9dc583ab09fc9bddbd08f8a4c18303a9b3f4bf02fdb6eb8101ff9f92d955000601b601a4c8cd26d6969d14e788950af2f88b05c395bb13000601b601b7bf739c8725c3bd228cab16c28b0e000701b601b4d702000601b601b11ebf210cbd06001a01b6018c010200000f8702000cc12afb098614a8e7a7c591099e97d7e59f06e2f7e2c1db038a87f2ccb501ecb7f7fad37becc4f78d38a5d9c1e321e3b5dad50ba191f3c709ffb4f1c108fb93aeff03aabca5eb02feb18fd501fff0fd8d5a000601b601bd839126e2c9a114edddf90af6b7a705c4f89713000501b6018de4eb739c8725cfc1228cab16c9a70f000701b601b5e302000601b601c51ebf210cc106001901b6010f86010200000eff02000cc72b81098614b2c6f5a8f709a2cee3efd906e697d1e2fd038bc4f6cff301eda9adc9c57ca7f9b2db38c0da8bb521f3cfd3d30ba6c59bf10a849acfc708ffb9d3f903ac88efed02ffe8c6d30280ebdcdb5b000601b301e1daf726f595e714f7decf0afbd69105c7cca113000601b301a8ed739c8725e1c7228cab16d4910e000801b301b501000601b301e31ebf210cc706001a01b301fe01020000000cc92b83098614b5e6e4ca9909a48be7f39706e7a2a1c3b3038c83f7fbdd01edcf94e3eb7cbbe09bf538c9daa3fb21f982fbfd0ba8abd3ff0a85e799c90980f18af703accd88c30380a5d8fd028194d1f557000501b3014cedf89926fbafa914fb89c10afdb5df05c8bdcf14000601b301bfc3739c8725e7c9228cab16d7df0e000701b301b7fb02000501b3013eed1ebf210cc907001a01b301fb0100050390010ccd2b87098614bca6c38cdd09a785effa9306e9b7c1849f038d81fad3b101ee9ae398b77ce3adeea938dbdad5872283e9ccd10babf8c49b0a8980adcd0983dff8f303add5b9ef03819ffdd10281e6bca951000601dd0186b2dd2787e2ad1581dfa50b80f4fb05caa0ab13000501dd018eecef739c8725f3cd228cab16defb0f000701dd01b98702000601dd01812281210ccd06001a01dd01f501010000155505041d1701020e0303010112000512011a0556030a0101082811040102010e0f000a01ba010cd32b8d098614c68690f0c309abbcfc84cd06ecd7b0a5c1038ebefed6ef01ef8c98e7a97d9ee2a9f738f6db9ed9229483c5cf0bb1abecc50a8de68bd30988869ded03afa283f10382d7b4cf0282e19bf70194c395834dab8ac3279aaef3158bdffb0b8693e505ccf4b502d9d495018fb0f1739c872685d3228cab16e9e50d8d8906e8ef03bad901ee877cd93f9f2281210cd30bab0a950983038101e701a5694d372321150f0b07050301130eed010101b000370101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1451,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xf810200050601fd0100050601f70100051a01ef0222021719181104290304100c0c0f00052201ed0100050601e50100051c01d7020102190407361f160104090a01020e050200000ebd1700050601b50100050601b10100050601af01000506019301000506018d01000506018b020100000e810700052001f3021206013018090802020101011e0d040e0a0212050200000df11b00050601e7020100000ddf02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1451,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block2 (.nil))
      36 264 0x10d50230090c0102151802012c06170c0510d31300052701cd0100050601c90100053c01c1020b0601181304191727090d0203050102100510bf1600051b01b5020d080d1002150217021719100806060d100510b302030000109d0201000010870203310211072e13040e0209030c3000051801f9023001240302040101081111010305130410050200000fe51900050601d90100050601d30100050601c90100053c01bd02150403260a0f1a0102010101011503180c0d12050fbb1800051901b70215031f0f151601051929030201020e050fb51400052301a90100050601a3020100000f8f020c03031f160217390d0318010c050f8d020300000f8902012000450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block1 (.nil))
      26 2189 0xbad29e709861eddfca7ecbb12b8b0fea7bd08b0f3ade3b30692e5d4e2bf02e5d18fa19101d6caa2e0d770b38c8e89338bcba9a71ed3e0b2b10a9bf5bbbb0989928cad08918dca93038386848f02db84c3b101e89d9c890194ddaf954db4b4832397e98d158ea5bb0b87bea506a7d2d7038285ad0180d78f73b0b166b7872292ad228cab14be9b09a7f5068ed1038da70191000601bf01e11ebf230bad06001a01bf019301010000118702000bb329ed09861eee9bd492e512c290cc8ba308b5aab9eded069685c483e102e78e93a4cf01d7bbd8afc970eec0c9d733a6cbf2f91ee3faabaf0aa1a8e3e5098df7eab30895b3ef8d0384d2ce9102dcbbfaaf01e997fbd70195abfdcb4ddda99d23aab5d31599b9e50b8daabb06aafdc90383d1b301819b9173edaf66ed9922a4b3228cab14c98509aceb068ed1038ef90199000501bf0138ff1ebf230bb307001901bf01118602000504cf01ed02000bbf29f909861f8edaacdfb912d5cfe7d2ef08be98d282e1069cc5a2c6a502ea889babcb01d99ec3cdad71e5a9c0f333dccd869d1f84ae9dab0aac8fb4b90997c3a6bf089e80b9810387ebe29502dfaae8ab01eb8dbaf30196c99ab74eaf93d123cfcedf15afe2b90b9982e706b1d3ad0386e9bf0182a39574e7ab67d9bd22c8bf228cab14ded909b6d7068ed103929d0193000601bf01bb1ebf230bbf06001a01bf01ec010200000107008110d702000bc92a8309861fa9e3f6c9ff12e5ef93f99908c5c9e6949706a1fab1a8b302ecc3a286dd01dadbc7d0eb72c8abcef53489ce80fb1f9faee6fd0ab58fccff099fc298c908a595cbf7038ac0ddc302e1dcc3fd01ecda84f56bcbeafb46dfa79923eecea913a5d0c10a8dcedf058fe6cf7c000601d10194c368b3db22e6c9228cab14f0df09bef1068ed10394fb17000601d101ed1ebf220bc906001a01d101d60102000004031244070203180e0a0c020a010e14000804cb01d302000bcb2a8509861faf9985ac8d12e98f839abb08c786ea97d506a3858188e902ed82a3b2c701db81aeeb9172dc92b88f3492ce99c11fa4e28fa70ab6f6858d09a18ee2cb08a6cd82f5038b84f69902e299d6a701ed82fa8f6bdeb7c146ebc4bb23f4e7eb13a8fbb30a8faead0590d7fd72000601bb01ab9968c5e122eccb228cab14f4ad09c0c3068ed10395c117000501bb0139f71ebf220bcb07001a01bb01d201000501bb01cb02000bcf2a8909861fba83a2f0a912efcee1dcff08ca80f29ed106a59aa0c9d502ee80a68a9b01dbccfd9fdd7383e08ac334a4cecacd1fafc8dffb0abac2f5a909a4a7f6cf08a9bbf0f1038c8da7c502e393fafb01edd4e4c36c83d0cd4783feff24819aef13afd1970a92edc90592bad972000601bb01d8c568e9ed22f8cf228cab14fbc909c3e7068ed10396cd17000601bb018b1ebf220bcf06001a01bb01ca0102000010c702000bd12a8b09861fbfb8b1d2b712f2eed0fea108cbbdf6a28f06a6a4f0aa8b02eebfa7b68501dbf2e4ba837397c6f3dd34adcee3931fb4fc88a50abca9adb709a5f4c0d108aaf3a7ef038cd1c09b02e3d18da501edfdd9dd6c969d9347909ca12487b4b113b2fc890a94cd970593ac8778000501d50183ef9b68fbf322fed1228cab14ff9709c5b9068ed103979318000601d501951ebf220bd106001a01d501c601020000130201010c1c2001130203181811020203011218000801d301bf02000bd52a8f09861fcaa2cf96d312f9aeafc0e508ceb7fea98b06a8ba8feaf702efbdaa8dd901dcbeb2eecf73bf94c69134bfcf949f1fbfe2d8f90abff69dd309a98dd4d508ade295eb038dd9f1c702e4cbb1f901eecfc4916cbbb69f47a8d6e52493e7b513b9d1ed0a988cb305958ee372000601d3019cc7699fff238ad5228cab1586b309c8dd068ed103989f17000601d301a91ebf220bd506001a01d301be01020000060f1d170b0e0c05040201090f180c0d1016000703960110b302000bdb2a9509861fdac1fbbcfd13838dfda4cb08d2ef8ab3c506abd9ff8c9902f0faae919701ddafe8bdc173fac981df34dacfddf11fcffcd1f70ac5a9c5fd09adf3b2db08b288bae5038fa6bbc902e682e8f701efcaa3df6cf39bf147cdaecb24a6b3fb13c3d2c30a9dab9d0597e2ed73000501b90184e0c969d691239cdb228cab15919d09cdd3068ed10399f118000501b9013ac71ebf220bdb07001a01b901b201020000000be72aa109861ffb80d489d11396cd98ec9708dbdda2c8b906b299ddcedd02f3f4b6989301df92d3dba574f1b1f8fb3590d0f1951ff0b0c3f30ad09096d109b7beeee708bad584d90392bfcfcd02e8f1d6f301f1bfe2fb5d000601dd0196de9724cbcd8713d7d3ef0aa7e8f1059d8b8113000501dd0185e8cd6ac2b523c0e7228cab15a6f109d7bf068ed1039d9518000601dd01831ebf220be706001a01dd019b01010000181353121b0c04060800000003010130150305070a022e16041e000d01e501f32aad0986209bbfacd6a513aa8cb4b3e308e4cbbaddad06b8d9bc91a102f6eebe9f8f01e0f5bef98975e89af09735c6d284b92090e4b5ef0adaf6e7a509c18aaaf308c3a1cecd0395d8e3d102ebe0c4ef01f3b5a29756000501e50148e08de324f0e69313ebd59b0ab2a6c505a2b39514000501e50186f0d16baed923e4f3228cab15bcc509e1ab068ed103a0b918000601e501bf1ebf220bf306001901e50110850101000004060403022d031557140a1e1d10010310000000151b0909280e0a0e1814010201010e29000a01c0010bfb2ab5098620b193e7dedd13b78bf1b8eb08eabfcaeba506bd83fb92f902f8eac3ceb701e28cdbe2a176b7b694ff35ead2e6d120a6b1d7970ae290c7dd09c7bcd2fb08c8ffaac50397e9c6a902edd58e9701f4d8f6ff0194c39583499182eb2589cc9b13f980e30ab9a4fd05a5f8cd02d9d4950187cba96bf6f123fcfb228cab15cafd09e7f3068ed103a2d101d5b96fe73be71ebf220bfb0bab0a950983038101e701a5694d372321150f0b07050301130ff7010101b6002b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1451,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xf810200050601fd0100050601f90100051e01ef021904150610082504041b0a17030b0101101300052601ed0100050601e50100052001d702100118182d010116030d080307020d01010112050200000ebd1b00050601b70100050601b10100050601af01000506019301000506018f01000506018b020100000e810700052401f30204010101030103020119140f0d58200c0c180907070216050200000df11f00050601e7020100000ddf02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1451,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block5 (.nil))
      36 267 0x10d50216030327210a0717081d070903010e0510d31500052501cd0100050601c90100053c01c1020a09092f082701012707010315020e0510bf1400051d01b502170822170113020219180208070202010201120510b302030000109f0201000010870210031f290403110501011008150309103500061801f9021a0302190d181c0f10150c070601010110050200000fe51900050601db0100050601d30100050601c90100053a01bd02190102150318220603021b1a0f080e050fbb1400051b01b7021506010d0b300d04020419181001060210050fb51600052301ab0100050601a3020100000f8f021d1444041f1502030a0408010c050f8d020300000f8902012000450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1447,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2467 0xef502000cd32b89098614bee68bf29f09a8979185b106eaa283fbb5038db2b0acbb01eeb7e9e7bd7cf2c9dae338e2d086ad2287fcea9b0bada9ce890a8a9dc7ef0988869ded03ae89eda50382d7b4cf028285f4e355000601b701ab8ac3278cc48f158bdffb0b8693e505caf7b913000501b7018efea572f3b32685d32280a716e9e50f000701b701bad902000601b7019f21f5210cd306001a01b701f401000906ff010cd52b8b098614c284e8b4a909a9d3d2af8706ebaca2e6e3038df19bbaad01eeddc3d69b7d86a9c5c538ebcd88ab228dae9ecd0baf8fb4ef0a8be9c9d90989bdd4eb03aecdedf3038394c6f90282aedbc551000601b301b7a7e52792dbb9158f8aed0b87f3b305cbe8bf13000601b30194f372f3b3268bd52280a716edb30e000701b301bb9f02000601b301a921f5210cd506001a01b301f101000506f9010cdb2b91098614cbe0fdfac709ae8996ac8906eecaffa8ed038faddce48301efced1a2b57dc1c985eb3986c48ea5229dc2bbe30bb4c0e9a10a90cdcf97098de3f9e503b099efdd0384cbfdf70283a98feb51000501b6014ddbffcb27a5a1b715998bc30b8d929d05cebbd114000501b6018fd8dd72f3b3269ddb2280a716f89d0f000701b601bcf102000601b601c721f5210cdb06001a01b601e9010100000edd02000ce52b9b098614dbfaccc4f909b5b7dcfcb706f3fe99c1d30391e7f4a9bd01f18b92cc8b7ea4a89bd539b3b5989b22b8b9c1dd0bbdbdeb9f0a98c9d8a90994f98cdb03b2edf2e30386fdd9c90284f591d501948ee0df4e9991f527c4968915a9e1fd0b95f0a305d2f0ef73000501af0190c9e373b3af26bbe52280a7178aa30f000701af01bfcf02000501af013ff921f5210ce507001a01af01dc01000501af01c302000cf92baf098609c494ea9d9306fee4cdf39f0396dca3b4b101f484959fb77fe9e6c7a93a8d97ac8722eea7cdd10bcfb7ef9b0aa8c1eacd09a3a3b2c703b895f8ef038be190ed02888d95a97885fe8752000501b001dda7cf03000901b00191f1a103000601b001abef74e7eb26f7f92280a717aeaf0e000701b001c58b02000601b001dd21f5200cf906001a01b001c201000506e301bb02000cff2bb5098609c8caae9a95078283aab5a9039898e4de8701f4f5a2ebd10180a58687cf3aa88eb28122febbeae70bd4e9a3cd0aada5f08b09a7c9d7c103b9e1fad9038d98c7eb028987c9cf78bdd08153000501b101eee5f903000901b10194a29703000501b10192efd9759dfd2789ff2280a717b9990f000701b101c6dd02000501b10140fb21f5200cff07001a01b101ba0102030006048501000d832bb9098609cbc3b0edc1078497e88c85039996baf9eb01f5c0d6c98d0180ccc5dd933aba88b5fd23899ed3cb0bd8b4f1990ab0bdf3df09aab8c5bd03bae9fbf5038e92ecbf0289d9979378e2dbfd458fb5d725faba9559000901ad0195edbb03000601ad019cf575c2892796832280a717c0b50e000701ad01c7e902000601ad018f21f5200d8306001a01ad01b501000601ad01852bbb098609ccfff297970785a286f7b30399d5a687dd01f5e6b0b7eb0180e0a5c7f53ac385b7fb238ed087fd0bda9ad7ff0ab289f5c909abeffcbb03bbadfcc3038ecffee9028a81fdf578f5a1fb4f000501a70180a4a303000901a70196d38d03000501a70193b3c375d48f279c852280a717c4830f000701a701c8af02000501a701419921f5200d8507001a01a701b301000606ee019d2bd3098607929cf8ffdb039fc7abaeb501f9aae6e8d30182cda3c98d3baee1cfe323cfa0fcd50befe0a9c70ac59a8bc109bd8990a303c1de83eb0394addae1028debcf8d7ad3e9e349000501ae01c69dcb03000901ae01a096e503000601ae01c2eb77acd727e49d2280a717efab0e000701ae01cef702000601ae019121f51f0d9d06001a01ae019701000503ff010700810e9302000da12bd709860794b1b6d6b703a0c581ca9901f9f69ac68f0182f4e39ed13bc0dbd3df23da83e5b90bf3abf7930ac8b28f9509bff7fe9f03c2e685870395a7ffb501f397ffd37af8f5df51000501aa01d1f1e703000901aa01a1e28903000501aa0195f08777d0e327f0a12280a717f6c70f000801aa018301000601aa01a521f51f0da106001a01aa0192010200000e9102000da32bd909860795bbd5c1e503a183ecd88b01fa9bf4b4ed018388c389b33bc9d8d5dd23dfb599eb0bf591ddf90ac9fe90ff09c1afb59d03c3aa85d50395e591df01f3bcd7b97b8bbbdd53000501a701d7dbf503000901a701a2c7db03000601a70186d577e2e927f6a32280a717fa950e000701a701d0c902000601a701af21f51f0da306001a01a7019001020000000dad2be30986079aeeefdacb03a3be849dc501fbd8b5dec30183eba29f9d3bf6c9dfd323faac9fe50bfe8edff70ad1fa9a9109c8c4c89303c5fe88db039896edb101f4f48eb77be899d3458fb5d726f4eebb12ecf7af09eff5b105a6c3f502d8da990196f7db78bd872894ad2280a7188c9b78000701c801d3a702000501c80142e121f51f0dad07001901c8010e8501010000010901010130210a052d0a05090101021000000009100114055e1901070b05020c27000a0594010db92bef098603a6b786f0f101fdbad0f6f70184e1e19fe93cacb7ebc7249ad4da910c88f1c8db0adbc2a58d2c0007019e01968caf030007019e0194de81030009019e01f7f2db030009019e01c7fe8d0197ffaf0188d4ad5bdbbf28b8b918a1ef140007019e01d6cb020006019e019d21f51d0db906001a019e01f7010006019e01bb2bf1098603a6f5f1fee301fde0aae5d50184f5c18acb3cb5b4edc524a0868ec30c8ad7afc10add8ea6f72b0006019e01c9da8cfd040006019e01b0aef893040008019e0118fbcdc1040009019e01c8c1f7019895fd0188e8d75bdbbf28bebb18a5bd140007019e01d791020006019e01a721f51d0dbb06001a019e01f5010006019e01c52bfb098603a9b089c49d01ff9cec8fab0185d8a0a0b53ce2a5f7bb24bafd94bd0c93d4b1bf0ae58ab0892b0006019801ccae9083040006019801b1b1faed0400090198018e93bf030009019801cb9589019987830189cea95bdbbf28dcc518b7c3140007019801d9ef02000501980143d921f51d0dc507001a019801eb01010000000dcd2c8309860280b3d3caa30186a79fcbbd3d8699ffb324d0c2e6850c9aebccd70aebbab7b1088ce7a59903cebe92bb02d9cd8cb301b29ae3b55ea0d4eb31afcaf5199cfed70dbbc2fd06a4a7e503cda4b10199e1bb018a9fd15bdbbf28f4cd18c5fb0d8d8906e6bb03dc8701edb37cad448121f51c0dcd0ba70a950983038101e701a5694d372321150f0b07050301130de3010100000ddd02060b0e03141a0111080704020301070110050dd9020301b6003d0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1447,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block7 (.nil))
      31 2556 0x502f6010bf32aa90986209090aac2e913a3a3b38ebf08e1bed1b59106b6b6bbda9502f5ea9b91db01e0a690a49d75bed1d68335b3dfa78d2085b997bb0ad79387e909bddcf08f08c3a1cecd0394c9d08502ebe0c4ef01f2dfb08357000501b90148e08de324e3e4af13ebd59b0ab2a6c505a0c59914000501b90186c1856baed923e4f32280a715bcc509e1ab068ed103a0b918000601b901bf1ebf220bf306001901b901108d02000504b3010bfb2ab1098620a5dd93a68113b09ea596e708e7b0d6dbe906badfb787cd02f7e5c7c9a301e1bcf7df95768dd1818b35d7d3af85209afee9830adeaaa38109c48cf7b708c8ffaac50396d9d2bd02edd58e9701f482cb8b57000601bd019182eb24fcc1d713f980e30ab9a4fd05a489b113000507cc01879bbd6bf6f123fcfb2280a715cafd09e7f3068ed103a2d118000501bd013be71ebf220bfb07001a01bd01ff01000a01bd01872abd098620c690b0bae513c3d6d0a3a308f09bded5ed06c19cf08be102fadeca9ccf01e39f92f7c977849081d7368dc1baf920bba7a3af0ae98d8be509cdd582b308d1cbf4b90399f1d69102f0c3fc9301f5f7b3d756000601bd01dab2b725a1cdd3148d828f0ac3e2d105a9afd502efc9b90188a39172f3b324a1872280a715e0d127000701bd01a5f501d5b96fe73ca31ebf220c870e001a01bd01e901000804d501000c8d2ac3098620d6a9ff859713cdb2e5e9c108f4d1a2d2ef06c4bbcccdeb02fc9b8bc6a501e490a0c3e377bfafc1fd36a8b8c0f320cbbbc0c50aeebec09709d2b987f108d5f299b3039bbdd7fb02f1fbb39101f6f1e7fd58000501b90149ff8a9d25b493d1149782e50ac981bb05ac82e702f180b30188e6fb72f3b324b38d2280a715ebbb28000701b901a7c702000601b901c11ebf220c8d06001a01b901df01000606b501912ac7098620e190b3b6e313d3f09eedd508f7caa5a69b06c6d08aa4c702fd98e1e28901e4dbd4a19f77e6ef97c136bab2c4ef20d69ea9a90af28a8de309d5d18bc508d8e187af039cc5d99702f2f5d7e501f7c3b5c156000601df0197c4e125c0c2a5149dd8c90accc0d705ade4f302f1faaf0189949772f3b324bf912280a715f2d727000701df01a8d302000601df01d51ebf220c9106001a01df01d901000506af010401010b04691b1304090006100104161708136a0d013c0b01010c0d000b03a301972acd098620f1aa82819513ddccb4b3f308fbffe9a39d06c9eee6e6d102fed5a38bdf01e5cce1edb978a28ed7e736d5a9cae920e6b2c6bf0af7bbc29509dab5918308dd87aca9039e91db8102f4ad8ee301f8bde9e756000601ba01bc9cc725d388a314a7d99f0ad1dfc105b0b88502f3b1a90189d88172f3b324d1972280a715fdc127000701ba01aaa502000501ba013cf31ebf220c9707001a01ba01cf01010000010700810fc302000c9f2ad5098613eac7a6bc9b0981f1eec9f506ce97e294890380d0cfc3a701e6e3c9a8b178f18e82ef36f99dd2e120fbf898870afed2ddad09e0e598ab08e2e588a103a0a1ddb902f6a1d88b01f9e184ef5e000501e3014aed91cf25ebe5cb14b584e70ad8ddf905b3fc9d14000601e301b2b972f3b324e99f2280a7168bf90e000701e301acbd02000601e3019b1ebf210c9f06001a01e301c20102000015020116073b010202020106101a071001011200000003050a0e0c0c2f01180b150a03020101102c000a0bab010ca32ad9098613f184dfc0af0984eaf19da106d0ac9feae50381cea5df8b01e7aefd85ed7998cdd8b3378b97d6dd2186db80eb0b829eaaf909e3fd9bff08e5d3f69d03a1a9ded502f79bfcdf01fab2d2b351000601b30185cc9325f8949f14bbdacb0adc9d9505b5dea913000501b3018adfd572f3b324f5a32280a71693950f000701b301adc902000601b301af1ebf210ca306001a01b301bb01010000000cab2ae1098613fdffd1c8d7098adcf6c3f906d4d59b989d0383c9d296d301e8c5e4c0e579e7cd83bb37af8bded5219ca0d2b30b89b5c69109eaada3a708ebb1d29503a3b9e18d02f990c68701fbd5edbb57000601b601b6c19b2690f1c714c986930ae39bcd05b9a2c113000601b601ba8d72f3b3258dab2280a716a1cd0e000701b601afe102000601b601d71ebf210cab06001a01b601af01000502e901a902000caf2ae509861484bd8acceb098dd5f997a506d6e9d8eef90384c7a8b2b701e991989ea17a8f8cd8ff37c185e2d121a783bb970b8d8193dd09edc5a6fb08eea0c09103a4c1e2a902fa8aeadb01fca7baff54000501b3014bcefbdf269da09b14cfdbf70ae6dae905bb84cd14000501b3018be7a972f3b32599af2280a716a8e90f000701b301b0ed02000501b3013deb1ebf210caf07001a01b301a801000602e901bd2af30986149b94929bb10997fdc2baff06deb1b0debb0387ff9693d501eb998da5b37b99abc4ad37fff0f0c321ccdda9f50b99c9e3a709f8d9b3e108f8a4c18303a89de6cb02fdb6eb8101fec58aad50000601b601a4c8cd26c8c3c114e788950af2f88b05c19bf713000601b60185cb72f3b325c3bd2280a716c28b0e000701b601b4d702000601b601b11ebf210cbd06001a01b6019301000502e9018f02000cc12af7098614a1d1cb9fc5099af6c58eab06e0c5eeb5970388fcecafb901ebe4c182ef7bc0eb99f13891eaf4bf21d7c092d90b9d95b0f309fbf1b7b508fb93aeff03a9a5e7e702feb18fd501ff96d7f154000601b301bd839126d4f29514edddf90af6b7a705c2fe8313000601b301b2e772f3b325cfc12280a716c9a70e000701b301b5e302000601b301c51ebf210cc106001a01b3018e010005049f010cc72afd098614abade0e5e3099fac898bad06e3e4caf7a1038ab9add98f01ecd5cecf897bfc8ada9738ace1fab921e7d4afef0ba2c6e5a50a80d5bcf308ffb9d3f903aaf1e9d102ffe8c6d30280918c9751000601b601e1daf726e7b89314f7decf0afbd69105c5d19513000501b6018df6d172f3b325e1c72280a716d4910f000801b601b501000601b601e321f5210cc706001a01b60185010100000f8302000cc92aff098614aeccbda7ed09a0e8cab58306e4eee9e2cf038af898e78101ecfba8bde77c8feac4f938b5defcb721ed85e4a10ba4accc8b0a82a1bedd0980f18af703abb5ea9f0380a5d8fd0280b9f2f95a000501b6014cedf89926edcfbd14fb89c10afdb5df05c6c29b14000601b6018d9f72f3b325e7c92280a716d7df0e000701b601b7fb02000501b6013eed21f5210cc907001901b6010f82010200000efd02000ccd2b83098614b589f6ac8109a3e1cd88af06e783a7b9ab038bf5ef82e501edc6dc9ba37cb7aa9abd38c7d980b321f7e8cd850ba7f899d70a85b9c2b10983dff8f303acbdebbb03819ffdd102818bc0bd01948ee0df4d86b2dd26f9fe911581dfa50b80f4fb05c8a4a702d8da99018ebabb72f3b325f3cd2280a716defb0d8d8906e6bb03b98701edb37cad3f8121f5210ccd0ba70a950983038101e701a5694d372321150f0b07050301130efc010201ba003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1447,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xf850200050601ff0100050601f70100050601f30100050601eb0100050601dd0100050601c30100050601bd0100050601b70100050601b5010005060199010005210195021f020348090a0201010b0e150309080810050e93020300000e91020100000e872200051e01f90205010d2421060206240a09060104060210050200000df71900050601ed0100050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1447,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block9 (.nil))
      37 191 0x10d502160612060e09010b240118160707030205010101141800052c01d10100050601c90100050601bd0100052001a5021d070b0d0c0c04250401011911070d0506130006380110010005660110810200050601eb0100050601e10100050601db0100052001d102170b0101111f0c0c11050119130401021601121500051c01c30100051c01bd020f22300b080201010a23030d010c0e050200000fb11700050601ab01000506019501000506018f020100000f8702010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block8 (.nil))
      24 1986 0xbab29e109861ecddcfbc69112aed1b0c3d708acbca1d8f9068fc5e5c19d02e4948b9dd301d5d8ed91e56ff7d7d2bb32f0cadfd51ec3c6b9b30a96c293910984acaea7088fd693950381b9ba8d02dac7b18701e7a2bcbb0194c395834d8bbee923859cc7158391910b81d28f06a6c4b10380b9a70180938d739c8766a581228cab2280a714bacd09a6a3068ed1038ce10191000601c001d71ebf230bab06001a01c001a101000a06a101ad29e309861ed39095def712b1f08d85e108adf8e382cf0690d084accb02e4d2f6abc501d5fec780c3708bb7bd9d32f9c7e1d31ec8f7ede50a98a7f9f70985f8b09108918dca930381fdbadb02db84c3b101e7cba39d0194ddaf954d998bdf238bb3f11586ebf70b83cae906a7d2d70380fd910180a9db73b0b166b7872292ad2280a714be9b09a7f5068ed1038da7018f000601bc01e11ebf230bad06001a01bc019d01000609b901b329e909861ee3a9e4a9a912bbcca2cbff08b2aea6ffd10693eee0eed502e68fb7d59b01d6efd4ccdd70c6d6fdc33394bee7cd1ed98c8afb0a9dd9aea9098adcb5cf0895b3ef8d0383c9bcc502dcbbfaaf01e8c5d7c30195abfdcb4dc1f2c1239df9ef1591fca90b89b4f706aafdc90382c8cf0180edc573edaf66ed9922a4b32280a714c98509aceb068ed1038ef9018f000501bb0138ff1ebf230bb307001901bb01118f0200050aee01f502000bbf29f509861f83dd81be8d12cf84cdd8bb08bb99aef9d5069aac99f2e902e988baa8c701d8d1efe59171bd95fe8f33caacf3c11ef9b4c5a70aa8bc978d0994a4c0cb089e80b9810386e1c09902dfaae8ab01eabac08f6ac991c146a294ef23c385eb1394fa870a84f0d90589c9fd72000501ea0181f59967d9bd22c8bf2280a714ded909b6d7068ed103929d18000601ea01bb1ebf220bbf06001a01ea01f401020000160119130302180f0402020118090b040d01070414000000080b020318182e0101181102050c0c01102e000b039c01c929ff09861f9edd84ba8b12df9e9ca2ed08c2c7f5ca83069fdfb48bcf02ebc2d1ee8101da8eb18ee7729ff593f933f79dfdb71f94abcba10ab1b9998b099ca0c9dd08a595cbf70389b5c39f02e1dcc3fd01ec86c1f96ba5efb746dfa79923e1fabd13a5d0c10a8dcedf058dff9b6e000601bc01e69f68b3db22e6c92280a714f0df09bef1068ed10394fb17000601bc01ed1ebf220bc906001a01bc01df01000a039c01cb2a8109861fa4909ed2f112e2bcf8e4f708c484b6f3d906a0e9d2f6fd02ec81bcfbf301dab48afdc572b3d4fedb34809affb51f99dcffd30ab39efff1099deccbc708a6cd82f50389f9c3ed02e299d6a701ecafa8db6bb8b5b546ebc4bb23e891e713a8fbb30a8faead058ef0a16e000501e00182fced68c5e122eccb2280a714f4ad09c0c3068ed10395c118000501e00139f71ebf220bcb07001a01e001db01010000690804034006020c2d0c030216010e0000000c061a14052f271f010101010c24000b069101cf2a8509861faef6d384bd12e8fab1e98b08c6fdb9c78506a2fe90cdd902ecff9397d701daffbedb8172db94d49f34929583b11fa4bfe8b70ab6eacdbd09a184cf9b08a9bbf0f1038b81c58902e393fafb01ed80f69f6bddc1b14783feff23f4c0bb13afd1970a92edc90590d2ad6e000601bc01aa8968e9ed22f8cf2280a714fbc909c3e7068ed10396cd17000601bc018b1ebf220bcf06001a01bc01d30101000001070081000bd12a8709861fb4a9ed9da312ec998eab9508c8b9faf0db06a488afb98702edbdfea5c901dba598c9df72eef4bf81349b9285af1fa9f19ce90ab8d0b4a309a2d0d18508aaf3a7ef038bc5c5d702e3d18da501eda9dd816bf087af47909ca123fad7e513b2fc890a94cd970591c3b379000601b801c0d768fbf322fed12280a714ff9709c5b9068ed103979317000601b801951ebf220bd106001a01b801cf01000601b801d52a8b09861fbf90a1ceef12f2d6c7afa908cbb2fdc48706a69ced8fe302eebbd4c1ad01dbf0cca79b7396b494c534ad8c89ab1fb4d485cd0abc9c81ef09a5e8d4d908ade295eb038ccdc6f302e4cbb1f901edfbaac56c9593ab47a8d6e5248786b913b9d1ed0a988cb30593a5bf6e000501b90183edf3699fff238ad52280a71586b309c8dd068ed103989f18000601b901a91ebf220bd506001a01b901c7010005039e010bdb2a9109861fcfa9f099a112fcb2dcf5c708cfe8c1c18906a9bbc9d1ed02eff895eb8301dce1d9f3b573d1d3d4eb34c8838fa51fc4e8a2e30ac1cdb6a109aaccda9708b288bae5038e99c8dd02e682e8f701eef5deeb57000501e50147cdaecb2499ccb713c3d2c30a9dab9d0595f8d114000501e50184b1dd69d691239cdb2280a715919d09cdd3068ed10399f118000501e5013ac71ebf220bdb07001a01e501bb0101000010030416191c0c09400602040c0000000402030201021817010c0c630312054102011228000a01c0010be72a9d09861fefdd8dae85138feb88828308d8d3c9bb8d06aff982d68102f2f198beaf01dec3f58be974c892d5b734fdf19b991fe590dd8f0accb09f8509b494e59308bad584d90391b1ccb102e8f1d6f301f0eac7b701948ee0df4896de9724bed8b313d7d3ef0aa7e8f1059b9ef502d8da990185b9b16ac2b523c0e72280a715a6f109d7bf068ed1039d9501d5b96fe73b831ebf220be70ba70a950983038101e701a5694d372321150f0b070503011310a3010101b600270101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1447,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 157 0xf850200050601ff0100050601f70100050601f30100050601eb0100050601df0100050601c50100050601bd0100050601b70100050601b501000506019901000523019502150401010f0a181c0d040201101f0e04070112050e93020300000e93020100000e872400051a01f902010c030a180b25161c070f010c050200000df71500050601ed0100050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1447,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block12 (.nil))
      37 247 0x10d50202071703760b0903010101010c1000052b01d10100050601c90100050601bd0100051f01a702018d14031c150101191a070103040106011005020000108f0201000010812000053901ed020b0601141c127409190b130a08010e050feb1400051a01e302019008030d2905021817010a0905010e050fe11500053b01db0100055501d10248120618100105010118110707020b0101010101141700053301c5020107141c0d1d1e080907100701010e050fc3020300000fbf02080a040e193702010218160208010b01030112050200000fb13400050601ab010005060197010005060191020100000f8702010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block11 (.cons rankEight1155Head1301component_02Block10 (.cons rankEight1155Head1301component_02Block13 (.nil))))
      14 126 0xd63019301000b6301e30202041d021817015c13020502060c0618090c0301141700055f01df021b02030a0c02200f010d040741050201100510dd02031800164a0111a502000506019f0201000011910700050601f70201000010e102070f0c090c0d21020219180d02020503100502000010dd02012100190101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1439,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2071 0x182f030610021818180315010c0000000201050301020c0e17017818180b0a0306110123000c079d010cf92ba7098614edc297bc8509bdb5adc9eb06f9ebb2bed70394bcb9edf901f2d7bca8af7f8fabe4b139e488a1ff22d5d1e1990bc79ba0b30aa19babf509a3a3b2c703b5deb9a7038be190ed0286d2a2b10193a5f8974f93b6c927e5d6d515cb8ef10ba7acaf05d7d5c36a000501af0191c4a774e7eb26f7f921e89f17aeaf0f000701af01c58b02000601af01dd21dd210cf906001a01af01cf01000502db01c902000cff2bad098609c1e7e1abfd06fd87e9c2b10395f7f5e3ff01f3c7f9ef997fcaa1ae8739feeca0c922e5dac6df0bccc8ecf50aa5fc80a309a7c9d7c103b7a9aae1038d98c7eb0287cc808777e8aec952000501ac01d4808103000901ac0194a29703000601ac0187e1759dfd2789ff21e89f17b9990e000701ac01c6dd02000501ac0140fb21dd200cff07001a01ac01c801000602dc01832bb1098609c4ded9988906ff9ae3c4ed0396f4f3888301f492f89eb57ff1c589eb3a90d9caa522f0b5dfe30bd091f5a10aa991e39709aab8c5bd03b8b0cbdd038e92ecbf02889d93eb788da0a54e000501b001dfcbfd03000901b00195edbb03000601b001b4dd75c28927968321e89f17c0b50e000701b001c7e902000601b0018f21dd200d8306001a01b001c301000504bc01c102000d852bb3098609c69a958e8f0780a4a0c68b0397b3b1da8501f4b8b7b68301808596f7dd3a99d09f9322f5e3aca50bd1f6b9b70aaadcd4d109abeffcbb03b8f49c9b038ecffee90288c5dddd789fd99344dec0cf25e5b1fb5b000901ad0196d38d03000501ad0192cb9b75d48f279c8521e89f17c4830f000701ad01c8af02000501ad01419921dd200d8507001a01ad01c001000604b6019d2bcb098609d7e3e496d7078d95fcd4f3039da1a1b29d01f7faadd1ab0181f0ed9eb53b84e099bb23b686c2bd0be7acebbf0abddfa68909bd8990a303bf9fe2830394addae1028cacd4b579fd83bb4f000501df01aaf9e303000901df01a096e503000501df0194d98377acd727e49d21e89f17efab0f000701df01cef702000601df019121dd200d9d06001a01df01a301010000180105230d181401111d030113040102100000001502280603180a062100060af401300c080202011407000b06fe01a12bcf098609dadadc82e3078fa8f6d7af039e9e9ed6a101f8c5ac80c701829890fa993b96cdc39723c0e1dbc10beaf5f3eb0ac0f588fd09bff7fe9f03c0a782ff0395a7ffb5028cfde8997aa1f5974f000501aa01b6c5df03000901aa01a1e28903000601aa0185ff77d0e327f0a121e89f17f6c70e000801aa018301000601aa01a521dd200da106001a01aa019f01000502d1019d02000da32bd109860790b2b3d8cd039edcdda8a301f8eaeb98950182abe2e88b3b9fc4988523c68fa8830becdab8810ac2bffab709c1afb59d03c0ead3bd0395e591df01f3bcd7b97ab4ae854d000501a701bcabdd03000901a701a2c7db03000501a701959cbd77e2e927f6a321e89f17fa950f000701a701d0c902000601a701af21dd1f0da306001a01a7019c01020000000dad2bdb09860795e1e4dee303a19596c2ad01faa6a78e9b01838dfc8dc53bcc95c0ab23e0f3a6cd0bf5d18cef0acab6b1d909c8c4c89303c3bce5f3039896edb101f4f48eb77b90caab44dec0cf26d9a9d312dfcbe709e8f6f905a6c3f502d6e6a101968cf378bd872894ad21e89f188c9b78000701a701d3a702000501a70142e121dd1f0dad07001a01a70191010100000e8502000db92be70986079c9ad2e69703a48c8eaeb901fc87a29bef018483e7a0f13c81ddbdbf248184f1d90c80aca5f30ad3f7dab53b000601a701c6d2c8e704000701a70194de8103000901a701e69ff303000a01a701bbb5019793e70188d4ad5bdbbf28b8b918a1ef13000701a701d6cb02000601a7019d21dd1e0db906001a01a70184010200000e8302000dbb2be90986079da48fe7b503a4cacd80bb01fcace1b3bd018497b98ee33c8ad492ad2486b2be9b0c8290ea890ad5c2cbef3b000601d001c79699a504000601d001b0aef89304000901d001e9f88903000901d001c5feef0197aaa50188e8d75bdbbf28bebb18a5bd14000701d001d79102000601d001a721dd1e0dbb06001901d0010e820102000001040505012a0a621e03032f0d0d0e000000130202180118180b050302010101101b050c09020101162f000a03f5010dc52bf3098603a783869ac501fde89da9c30184f9d2b49d3cb7a5bad324a196bce50c8b87bef70addb983912c0006019801c9e8abdb040006019801b1b1faed04000801980118fcb0f7040009019801c8d09101989adb0189cea95bdbbf28dcc518b7c3140007019801d9ef02000501980143d921dd1d0dc507001a019801f701010000000dcd2bfb098601fefe9a87fb0185c899ebe53cdb808e8b24b6cceeed0c9299cfcf0ae3e4c8f92c0006019b01cbf6edd3040007019b019ae3b5030009019b018b91cf030009019b01caddf90198f4d3018a9fd15bdbbf28f4cd18c5fb140007019b01dc87020006019b018121dd1c0dcd06001a019b01ef010100000de902000dd32c81098601ffeed7cee50186838fb5bb3cf5e48cd524c6d5d4b30c97c79c910ae8c59da7088789c9a103cdc1df8d02d7d8c38b01b2e9b1eb5dddfb83318cd2dd19969a910db1ffa5069feecd03cca8a70199b88d018adccf5bdbbf2986d318d0e50d8d8906e1d303ddd901ec8b7bd5449f21dd1c0dd30b9f0a950983038101e701a5694d372321150f0b07050301130de8010200000de30201021201101408020101250402010201010112050ddf020301bb00330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1439,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block15 (.nil))
      32 2681 0xc8d2abb098620bf9aa3ec8f13bfc2fbf48908eeaa89e3a706bfebd3fc8302fa8e83a18d01e2eee8adbb76eae7b6a5368280bbcb20b4b3bdad0ae6e6bf8f09cbcfbdb908d5f299b303999abf9302f1fbb39101f5c38ca558000501bc0149ff8a9d2599d799149782e50ac981bb05a89edf02f180b30188869372a28b24b38d21e89f15ebbb28000701bc01a7c702000601bc01c11ebf220c8d06001a01bc01ef01000504b101e902000c912abf098620c9f985f8bb13c5fbe9fbbd08f1a181cfb306c1fecdfebf02fb8b80c59101e3b9e6dcd777928b92893693ede5a720bf8ed6b10aeaafc7bb09cee5a0ad08d8e187af039aa1e08f02f2f5d7e501f694a0895a000601bc0197c4e125a5fd8d149dd8c90accc0d705a9ffcb13000601bc01b38f72a28b24bf9121e89f15f2d70e000701bc01a8d302000601bc01d51ebf220c9106001a01bc01e801000504ab01df02000c972ac5098620da87998afd13cfd18f86cb08f5d3b5b1c506c59b85829902fcc6bcbb9701e4aaa4a3c177cd80dbdf36aed1e3f120cf97bbf70aefdd93fd09d3c5f4db08dd87aca9039becd1c902f4ad8ee301f78dfddf5a000601b901bc9cc725b8b5fb14a7d99f0ad1dfc105acd0ed13000501b90188f6c972a28b24d19721e89f15fdc10f000701b901aaa502000501b9013cf31ebf220c9707001a01b901de01000604a5019f2acd098620efc4dda3d513dcc2eb95b308fbc1a589dd06c9c0f9879102fec0b7839f01e5c0a181f9789bc893a736d2acb7a920e4cdedff0af6efa4d509d9f1bac308e2e588a1039dfb93c102f6a1d88b01f8b0a5a756000501b6014aed91cf25d181e314b584e70ad8ddf905b092c514000601b601d0c172a28b24e99f21e89f168bf90e000701b601acbd02000601b6019b1ebf220c9f06001a01b601d1010005049f01cb02000ca32ad1098613e2fbd99ce708feb89cf5e906cbd3f389cd02ffbdb4a7a301e68b9fb19578c2ebef8b36e499e18520efa987830afab8ad8109dd879db708e5d3f69d039f82b4bd02f79bfcdf01f981b98b54000601b60185cc9325dda7d714bbdacb0adc9d9505b1f3b113000501b60189fdbd72a28b24f5a321e89f1693950f000701b601adc902000601b601af1ebf210ca306001a01b601ca010200000fbf02000cab2ad9098613efedb5abcf0984a68cce8106cff9e78ec50381b7aeefab01e7a19c8fcd7991b3a6d33787f4b4bd2184dfb98b0b81cabdd909e3b2e39f08ebb1d29503a190f6b502f990c68701faa3e0d35a000601b301b6c19b25f5f3bf14c986930ae39bcd05b5b58913000501b3018ad7b572a28b258dab21e89f16a1cd0f000701b301afe102000601b301d71ebf210cab06001a01b301be01000604b301af2add098613f6a6a3b38309879d84ba8d06d28ce191810382b4ac93af01e7ec9abee979b8d782b73799e1de99218fbad28f0b8593c68509e6c8c69308eea0c09103a29897b102fa8aeadb01faf4f4b750000501b6014bcefbdf268299b314cfdbf70ae6dae905b795f514000501b6018b84b172a28b2599af21e89f16a8e90f000701b601b0ed02000501b6013deb1ebf210caf07001a01b601b701000504b301a302000cbd2aeb0986148ceda4ccf90991bda7f4b706d9cf8c99d30385e9e2d1bd01e9f2d4e48b7ac29483d537d8a0b09b21b4f9e9dd0b91d3a39f09f1d4e0a908f8a4c18303a5f1cae302fdb6eb8101fd90f9d554000601ca01a4c8cd26ad9e8914e788950af2f88b05bda8ef13000601ca01a1e372a28b25c3bd21e89f16c28b0e000701ca01b4d702000601ca01b121dd210cbd06001a01ca01a2010200000d07066c1e1816150301010111000804c7010f9d02000cc12aef09861493a692d4ad0994b49fe0c306dbe2869c8f0386e6dff5c101eabdd393a77ae9b7dfb937ea8dd9f721bfd582e10b959cabcb09f4eac39d08fb93aeff03a6f8ebdf02feb18fd501fde28db955000601b301bd839126b9c3fd14edddf90af6b7a705bf89db13000501b3018ccedf72a28b25cfc121e89f16c9a70f000701b301b5e302000601b301c521dd210cc106001a01b3019c01000605fc01c72af50986149cfbb7dfbb0998e6d3c2d506defebd9fe90388a29bebc701ebae90da917ba4ada98f3884f1d8c121cfdde8a70b9ac9f88d09f9cb97cb08ffb9d3f903a8c3dd9902ffe8c6d301fedbeb8f50000601b601e1daf726cbfceb14f7decf0afbd69105c1dafd13000601b601929972a28b25e1c721e89f16d4910e000801b601b501000601b601e321dd210cc706001a01b601930100050393019102000cc92af7098614a097eee395099aa28fb8db06e087faa1870388e0dabdc901ebd3cff1df7bb7ff9781388de8adaf21d58bb4e90b9caebca309fb9689850980f18af703a987add70380a5d8fd01ff84b58154000501dd014cedf89926d28fe514fb89c10afdb5df05c2cbb314000601dd01a8d772a28b25e7c921e89f16d7df0e000701dd01b7fb02000501dd013eed21dd210cc907001a01dd01900102000002033020040304020229050309060406100000003318181304011d0712060a030c26000a0789010ccd2afb098614a6d0dceac9099d9987a4e706e29af4a3c30389ddd7e1cd01ec9ecea0fb7bdfa2f2e5389fd5d78b21dfe6cded0b9ff7c4cf09feabebf90983dff8f303aa8eced303819ffdd101ffd5c8e551000601b60186b2dd26deb5d91581dfa50b80f4fb05c4ac9f13000501b6018dd5d372a28b25f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001a01b6018b010100000f8302000cd32b81098614b0a681f5d709a1cbbb86f906e5b7aba79d038b9993d7d301ed8f8be7e57c9a98bcbb38bab9d5d521efefb3b30ba5a591910a838cc0a70988869ded03abd9c08d0382d7b4cf0280cfa6bb5a000601b301ab8ac326f0eec7158bdffb0b8693e505c6fdc113000601b301998d72a28b2685d321e89f16e9e50e000701b301bad902000601b3019f21dd210cd306001901b3010f8201020000000cd52b83098614b3c2b8f9b109a386f6fcff06e6c0e8a8bb038bd7d2a9d501edb4caffb37cadeaaaad38c3b0aac321f59cfff50ba789d5a70a84d7b1e10989bdd4eb03ac9d90cb038394c6f90280f7f0ad58000601b301b7a7e526f781c1158f8aed0b87f3b305c7edf713000601b301afcb72a2ff268bd521e89f16edb30e000701b301bb9f02000601b301a921dd210cd506001a01b301ff01000601b301db2b89098614bd97de84bf09a7b9aadf9106e9dd9fac95038d938e9fdb01eea588c69d7ce8dff48338de94a98d2285a5e5bb0bacb7a1e90a89b8868f098de3f9e503ade882850384cbfdf70281f1ce8350000501b3014ddbffcb2789baaf15998bc30b8d929d05cabf9914000501b3018ef38572d991269ddb21e89f16f89d0f000701b301bcf102000601b301c721dd210cdb06001a01b301f701000501b3010ce52b93098614cda5f1978109aee2d6adaf06ef8cd0b2ab038fcbc7b9e501efe0c4bca37dcaf999bd398ae5d1b322a089e4850bb5adf6d70a91aebdb10994f98cdb03b0ba94bb0386fdd9c90283bcbfbd0193a5f8974e9991f527a8999115a9e1fd0b95f0a305cef1a702d6e6a1018fe3bb73b3af26bbe521e89f178aa30d8d8906e1d303bfcf01ec8b7bd53ff921dd210ce50b9f0a950983038101e701a5694d372321150f0b07050301130ee9010101b0003d0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1439,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block16 (.nil))
      28 2473 0x11b502000bab29d909861eb888c0bdd912a1d1f3becf08a6c891cb81068b9ba6bfc502e29885eeab01d4c1d0a8cd6fa8bcadd332ccc9fdbd1eadf9988b0a8fa8b2d908fdfa869f088fd6939502ffa8d7b502dac7b18701e5fee7d30194c395834cd4f7f122ecb6bf14f4a0d90af9ecc706a6c4b102fea99f7fb8b5739c8766a581228cab21e89f14bacd09a6a3068ed1038ce10193000601bb01d71ebf230bab06001a01bb01070f8e01ad29db09861ebdb7f1c3ef12a4eeaac2a908a883cdc187068ca4e3c0e302e2d6c4c0ad01d4e78fc09b6fbc8e9bc532d5c0d2ab1eb3a6e4cd0a918cf6ef08ffc4f7d908918dca9302ffeca7f302db84c3b101e6a7b1c50194ddaf954ce2bb9722f2c9b914f7f8ef0afbe3f106a7d2d702feecd97fcef373b0b166b7872292ad21e89f14be9b09a7f5068ed1038da7018e000601bf01e11ebf230bad06001a01bf01af0101000011a302000bb329e109861ecdc684d6b112aec3cfcdb708acb681a399068fc19ac4bd02e49280b6b301d5d7cd87856ff783e59b32f0a4d0f51ec3afca930a96bac3b10984a5cc870895b3ef8d0381b799ad02dcbbfaaf01e7a18f9b0195abfdcb4d8b8589238582a7158381b10b81c9ef06aafdc90380b787018092ad73edaf66ed9922a4b321e89f14c98509aceb068ed1038ef90199000501b80138ff1ebf230bb307001a01b801a20100060c9401bf29ed09861eede2aafbb512c1ee99e3d308b59ae8e7bd0695fa88cbf102e788f8a2bf01d7b8c894d970eceef8c733a5ecce891ee3c1959f0aa195dcb5098de6f4e3089e80b9810384ccfca102dfaae8ab01e994cac769fddc8946a294ef23a9f4831394fa870a84f0d90585fea56e000501e4018199a167d9bd22c8bf21e89f14ded909b6d7068ed103929d18000601e401bb1ebf220bbf06001901e401118701010000481602180c0c1106012605050805081500050c950116050e0a141408162e030a0c02020e000c0c9501c929f709861f88cfa09aa312d1fcacf69508bcc494b5db069ba9b9d28702e9c1b1bcc901d8f4848adf71cf889e8133d2bdf6af1efea593e90aaa8cb1a30995ddac8508a595cbf703879f8ed702e1dcc3fd01eadfbc816ad9f8af46dfa79923c8d2e513a5d0c10a8dcedf058ab0b36e000601b80189d768b3db22e6c921e89f14f0df09bef1068ed10394fb17000601b801ed1ebf220bc906001a01b801f10100050c96010bcb29f909861f8dfed1a0b912d598e3f9ef08bdffd0abe1069cb2f6d3a502e9fff08ecb01d999c3a2ad71e2da8bf333dbb4cb9d1f83d2e0ab0aabf0f5b90997a89dbf08a6cd82f50387e2df9502e299d6a701eb8885f36aecb19d46ebc4bb23cee5df13a8fbb30a8faead058ba0e96f000601bb01a09568c5e122eccb21e89f14f4ad09c0c3068ed10395c117000501bb0139f71ebf220bcb07001a01bb01ed0101000010e502000bcf29fd09861f98ddb3ace512dbd1d281a308c0f6c897ed069ec5f0d5e102eafcedb2cf01d9e4c1d1c97289fde7d733eda1f4f91f8eadf9af0aafb9fde5099abe80b308a9bbf0f10388ea809102e393fafb01ebd999d76b91a2f94783feff23db8bd313afd1970a92edc9058d81d578000601bb01cd9168e9ed22f8cf21e89f14fbc909c3e7068ed10396cd17000601bb018b1ebf220bcf06001a01bb01e4010005038d01e102000bd129ff09861f9e8ce4b2fb12deee8984fd08c2b2848df3069fcfadd6ff02ebbbac84d101da8a80e997729dcfd5c933f698c9e71f93dbc5f10ab19ec1fb099c88f1ed08aaf3a7ef0389add0cf02e3d18da501ec81e3c96ba3dbe747909ca123e19ecd13b2fc890a94cd97058df28b72000501d20182e3cf68fbf322fed121e89f14ff9709c5b9068ed103979318000601d201951ebf220bd106001a01d201e00102000002030c0c090f0a041506041b181913000806970110d902000bd52a8309861fa8ebc6bfa712e5a6f78cb108c5a8fbf9ff06a1e2a7d9bb02ecb8a9a8d501dad4ff98b372c4f3b1ad348885f3c31f9eb6def50ab4e7caa7099f9ed4e108ade295eb038ab4f1cb02e4cbb1f901ecd2f7ad5b000601bc01a8d6e523edc4c113b9d1ed0a988cb3058fd2f713000601bc0190cb699fff238ad521e89f1586b309c8dd068ed103989f17000601bc01a91ebf220bd506001a01bc01d801000501bc01cd02000bdb2a8909861fb8f9d9d1e912eefc9c97bf08c9dbafdc9106a4fededd9502edf3e59edb01dbc5bcdf9d72ffe8fb8334a2e9f28d1faebfc4bb0aba9596e909a3ffa98f08b288bae5038bffe38502e682e8f701edccd5835a000501bc0147cdaecb23fffdaf13c3d2c30a9dab9d0592a49914000501bc0183d48569d691239cdb21e89f15919d09cdd3068ed10399f118000501bc013ac71ebf220bdb07001a01bc01cc0102000010b502000be72a9509861fd995fff6ed1382a6e6addb08d2c097a0b506abb7cce4c902f0eadd8ae701dda6b7ecf173f5d48eaf34d8b1efa11fced18fc70ac4f0afed09adc0d1eb08bad584d9038f95c5f902e8f1d6f301efc090af60000601b90196de9724a4ef8b13d7d3ef0aa7e8f10597c6dd13000501b90184daf96ac2b523c0e721e89f15a6f109d7bf068ed1039d9518000601b901831ebf220be706001a01b901b401020000000bf32aa109861ff9b2a69bf11395d1b0c3f708dba4fee4d906b1f0baebfd02f3e1d4f6f301df87b2fac574ebbfa1db358df9ecb51feee2dad30acfcbc8f109b781fac708c3a1cecd0392aba8ed02ebe0c4ef01f1b3cbdb5d000501e50148e08de324c9e0e713ebd59b0ab2a6c5059ce9a102d6e6a10185e1ed6baed923e4f321e89f15bcc509e1ab068ed103a0b931000601e501bf1ebf220bf306001a01e5019d010100001b0329070e0f0c0202032e040a0504041000000009120328081817012d0101090e030e28000a02f9010bfb2aa90986208eefeab4c913a2c38cd2df08e192eebcf106b696aef0f502f5dbcfbefb01e09dafd8fd75ba86d9a335b1d4bfed2084998cdb0ad6ddd9c909bdadc0af08c8ffaac50394b9eae502edd58e9701f2d5f3a357000601b9019182eb24e2accf13f980e30ab9a4fd05a0aaf902ecdbc50186bbe572a28b23fcfb21e89f15cafd27000701b901a2d101d5b96fe73be71ebf220bfb0e001901b901108f02000501b9010c872ab5098620af8c90d9cd13b5edd6e8fb08e9f7d6819506bccf9cf8a902f8d2c7ab8701e1feaae6d176aff1eccf35e79cbd8120a4aad7e70ae1b8f2cd09c6eee98b08d1cbf4b90397cfcdd902f0c3fc9301f4c9aecf0193a5f89749dab2b725879eab148d828f0ac3e2d105a5cdbd02efc9b90187c2d972a28b24a18721e89f15e0d10d8d8906e1d303a5f501ec8b7bd53ca31ebf220c870b9f0a950983038101e701a5694d372321150f0b07050301130ff9010101b600330101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1439,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xf8d021422170118140607010a04010c050200000f1500056e010f810200050601f90100050601eb0100052001d1021d0c05070c15080501013009040402020301121500053001c90100050601c50100050601c30100050601a50100051e01a1020405080202030414151a160102182a0710050200000e9f190005060193010005060185020100000e830700052201f9020c2404073208030201010810150303060805010214050200000df11d00050601eb020100000de502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1439,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block18 (.nil))
      36 167 0x10e30200052101db021d05010c0d0727110204032f010e0704100510d90203000010cf1c00050601b701000506019f020100001091022d0185090501181b01080d0a050200000ffb1a00050601f10100050601eb0100050601e10100050601d30100050601cd0100050601c10100050601b90100050601a50100051f019f021503150205180c242f01060b07010e050f9d020300000f95020100000f9302012200470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1439,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xf8d024502011e11012c020101100206150c08070115000532010f01000574010f810200050601f90100050601eb0100052001d1020c0409041b140418140201010f0115080c10121500053001cb0100050601c50100050601c30100050601a50100051e01a10213020101011432151a0311070904040810050200000e9f190005060193010005060187020100000e850700051a01f90211154a011f1a0304050201010c050200000df11500050601eb020100000de502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1439,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block20 (.nil))
      36 176 0x10e30200052101db021203032d02190d04060f0a1107021403100510d90203000010cf1c00050601b70100050601a1020100001091020b062018040812080a390b0201020e050200000ffd1d00050601f10100050601eb0100050601e10100050601d30100050601cd0100050601c10100050601bb0100050601a501000525019f0211040402012c04180b070501120606121006010214050f9d020300000f95020100000f9302012800470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block17 (.cons rankEight1155Head1301component_02Block19 (.cons rankEight1155Head1301component_02Block21 (.nil))))
      18 376 0x11c10201020219170118581603060108101602020e0801141800207501f50211043002190d040401012a07090801030101010114170025730108018d01c1020a071d02390e2e01020c050106010e0511bf0203000011b71a00050601b30100050601a50201000011890700052001f302212c06010e0a11011e170d01070101010101120502000010ef0201000010e7020123001401010a01e0011f04151b0108180904022d020e06040101011213000701c30111bf02000ba729d509861eada9deb1ad129b9985b79b08a3d199def5068988acbd8902e19b88caa701d3f6d1f9b16f8198d1ef32badcd3e11ea39dff870a8bdfaaad08fae4a3ab088ce7a59902fea1b6b902d9cd8cb301e5add3ef01948ee0df4cb9f1a522e090cb14ecf0ad0af5fdf306a4a7e502fda2ab7f8bb972f3b36680f52280a721e89f14b3b109a2ff068ed1038bd501d5b96fe738c31ebf230ba70b9f0a950983038101e701a5694d372321150f0b070503011311be010201bc00090101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2582 0x10700810f8b02000cd52afd098614a8d0d5ad97099e8db2b7b906e2f09cb9dd038a84bbbd9301ecb5f0bea57bebbaf5fb38a59ae49521e39088f30ba185add109ffa9dfe70989bdd4eb03aab8cacd038394c6f901ffeedffb59000601b601b7a7e526e29e87158f8aed0b87f3b305c4f28113000501b6018de3cd72a2ff268bd521d69916edb30f000701b601bb9f02000601b601a921cb210cd506001a01b6018a010200000f8302000cdb2b83098614b2a0e68bf909a2bdba85b706e68af7aed3038bbf93acbd01eda5f2818b7ca69186d538bff0bd9b21f390a4dd0ba6b08c9f0a8487efa9098de3f9e503ac82cfe30384cbfdf70280e7fcd55a000501b6014ddbffcb26f4cd8915998bc30b8d929d05c7c1ef14000501b6018ea6e372d991269ddb21d69916f89d0f000701b601bcf102000601b601c721cb210cdb06001901b6010f82010200000ef502000ce52b8d098614c2a6acd4c709a9e2f1b28906ebb7b9c6ed038df6a5e68301eee0c9f0b57d87f5f7eb38eca9fca5228de5fde30bafa1ffa10a8bfa89970994f98cdb03aed3addd0386fdd9c90282b281eb5b000501b3014e9991f527939bb715a9e1fd0b95f0a305cbf1d114000501b3018f96dd73b3af26bbe521d699178aa30f000701b301bfcf02000501b3013ff921cb210ce507001a01b301f401000502e3010cf92ba1098614e2b1b9e5e309b8ade08bad06f690bdf7a10392e4cad98f01f1d5f9cf897ecbbfda9739c59cfab922c391afef0bc185e5a50a9bdebcf309a3a3b2c703b3f4e9d1038be190ed0285c68c9751000601b00193b6c927d0b89315cb8ef10ba7acaf05d4d19513000501b00190f6d174e7eb26f7f921d69917aeaf0f000701b001c58b02000601b001dd21cb210cf906001a01b001d901000505bc01d302000cff2ba7098609bcdde7d9ab06f9ab98ec9703949fa2c8b901f2c5fb91ef7f8695eaf139dff2d3bf22d391cbd90bc6b0c3f30aa0bcccb509a7c9d7c103b5beeee7038d98c7eb0286bfa8f10192d7a9e14fb88eaf27e2e79515d58fc70baccb9905d7a18367000601ac01b9e7759dfd2789ff21d69917b9990e000701ac01c6dd02000501ac0140fb21cb200cff07001a01ac01d201000602df01832bab098609bfd397b7ff06fbbd808fbb03959bdd92d501f390d1beb37fada4cbad39f1d6b9c322dde788f50bc9f7d8a70aa3d0d6e109aab8c5bd03b6c5c7cb038e92ecbf02879091ad77cd93c34e000501b301cbb9ab03000901b30195edbb03000601b301e6cb75c28927968321d69917c0b50e000701b301c7e902000601b3018f21cb200d8306001a01b301cd0101030007049001cb02000d852bad098609c18defa7a906fcc5f3e18d0395d9fab7e301f3b5fcd4d57fc0ebfbcb39fac8acc522e391e7c30bcbdba2c10aa59adbf709abeffcbb03b788f3fd038ecffee90287b8c5cb77dfc2c544b9e8e925d19c9d5a000901ad0196d38d03000501ad0191fcfd75d48f279c8521d69917c4830f000701ad01c8af02000501ad01419921cb200d8507001a01ad01ca0100060491019d2bc5098609d2ce8ddfa10789b0dfb4e5039bc4d9f58b01f6f682dfed0181abc4beb33ae59f90dd23a392d6eb0be1869cf90ab89399ff09bd8990a303bdb188d50394addae1028b9db8b379bbf6dd4f000501b00196bef503000901b001a096e503000601b00189d577acd727e49d21d69917efab0e000701b001cef702000601b0019121cb200d9d06001a01b001ad01000506d301a902000da12bc9098609d5c3bdbdf5078bc2c6d889039cc194bfa701f7c0d98cb10181d2d39eef3af782f6e123ade894870be4cdb1ad0abba7a4ab09bff7fe9f03beb7e1b90395a7ffb5028beea0ef79e0d4e153000501b401a284d903000901b401a1e28903000601b401b6b977d0e327f0a121d69917f6c70e000801b4018301000601b401a521cb200da106001a01b401a801020000010700810ea702000da32bcb098609d6fe95ad9f078ccbbaa9db039cffb1e4b501f7e684a2d30181e69acf8d3afff4e9e323b392f2d50be6b0fbc70abcf1a9c109c1afb59d03befb8deb0395e591df01f3bcd7b979f383e35d000501a701a7e7cb03000901a701a2c7db03000501a70194cceb77e2e927f6a321d69917fa950f000701a701d0c902000601a701af21cb200da306001a01a701a601020000000dad2bd509860791f7fcc1f5039fb6c49dfb01f9a0dc91fd0182c7ffc0a33bacaea8ed23cde8cbdb0befa2eec90ac4e3c3af09c8c4c89303c1cbebe5039896edb101f4f48eb77aceeeed44b9e8e926c4d68512d5cb9109e3d88f05a6c3f502d5afa70195bce578bd872894ad21d699188c9b78000701a401d3a702000501a40142e121cb1f0dad07001a01a4019b01000601a401b92be109860798adb2abe103a2abf3fccf01fb80df97c90183bdabe1d73be1d9daf923ede983af0bf9f8abe50ace9fe2b331000601a401c4dff69104000701a40194de8103000901a401d981e503000901a401c3c9b30196c3910188d4ad5bdbbf28b8b918a1ef14000701a401d6cb02000601a4019d21cb1e0db906001a01a4018d01000605a601bb2be309860799b6a5fdb303a2ea91a1dd01fba68aadeb0183d0f391f53beacbcdfb23f393e1fd0bfbdbf5ff0acfe9e7c931000601a101c5a3a2c304000601a101b0aef89304000901a101dcd7ff03000901a101c48cc90196d9c30188e8d75bdbbf28bebb18a5bd14000701a101d79102000601a101a721cb1e0dbb06001a01a1018b010100000e8102000dc52bed098603a5a1a3dba301fce0e29d950184b2d8838b3c97858d85248de9bb830c84cde9810ad7dc81b735000601a101c7f480bd04000601a101b1b1faed04000901a101ef878103000901a101c6dcb70197c9bd0189cea95bdbbf28dcc518b7c314000701a101d9ef02000501a10143d921cb1d0dc507001901a1010e80010200000df902000dcd2bf5098603a79a98efdb01fdf68ef69d018580f5c4833cbaccd98d24a394b5bb0c8bdc91e90ade84968f36000601c001ca81b28504000701c0019ae3b503000801c00118fddfe904000901c001c8e98f0198a385018a9fd15bdbbf28f4cd18c5fb14000701c001dc8702000601c0018121cb1d0dcd06001a01c001f8010200000824070507010104030405010c00000002023b0d0b0a01011404140c050d0e24000a02b1010dd32bfb098601fee690b9830185bbcbd4dd3cd5a2b29324b394d1a50c9186f0b70ae2e2a5d1260006019201cbcbb79b040006019201b2e9b1eb04000901920188e2b7030009019201cab2d10198e69b018adccf5bdbbf2986d318d0e5140007019201ddd90200060192019f21cb1c0dd306001a019201f10100050192010dd92c8109860185f6a1e5b73ceff88b9924c394ed8f0c96b1cf850ae7c0b5930882e3a4a703cd95bcb102d6a18c8d01b3b880a15dabf7d530f2b8cb1993e5850daaecc3069cc3db03cbfc930199a9b1018b99cd5bdbbf2998d918dbcf0d8d8906de8503dfab01eb8d7b9344bd21cb1b0dd90b990a950983038101e701a5694d372321150f0b07050301130deb0101018f003d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block23 (.nil))
      27 2144 0xff502000c912ab9098620b8c7c3e9dd13bbc4c2a5eb08ecc286eea506bec1c0e1f902f9c0d7cfb701e2c0b4c9a176d2c08dff35f6fa9dd120ade2f8970ae4cbd2dd09c9d4affb08d8e187af0398c6e5a902f2f5d7e501f590efff5b000601d40197c4e12592899b149dd8c90accc0d705a793cd13000501d40187eaa971e58d24bf9121d69915f2d70f000701d401a8d302000601d401d51ebf220c9106001a01d401f4010200001b0316160301180f0601010118180c0d101600080aeb01eb02000c972abf098620c8cd8ab2ab13c594d384cd08f0f28ebca306c1dc9bd6ef02fafbafbee101e3b0b68c87778d969ed93691cff6d720bde394810ae9f6b1ab09ceb2bfbd08dd87aca9039a90eabf02f4ad8ee301f68a8cd95a000601b901bc9cc725a4b89d14a7d99f0ad1dfc105a9e3bb13000501b90188adbf71e58d24d19721d69915fdc10f000701b901aaa502000501b9013cf31ebf220c9707001a01b901ea01020000000c9f2ac7098620ddff93939313d1ffbed8a508f6dcedf9cb06c5ffea9db702fcf4a4d39901e4c5e2e58f77dbb3dfd136b597c2df20d38e8eb90af184da9309d4dad49508e2e588a1039c9e9c8702f6a1d88b01f7abddd15d000501bc014aed91cf25bcf6f514b584e70ad8ddf905ada3a314000601bc01878771e58d24e99f21d699168bf90e000701bc01acbd02000601bc019b1ebf220c9f06001a01bc01dd010100000fd702000ca32acb098620e8d897c3c713d8b4f4c29108f9d29dd89f06c891d1c0db02fdf0df9db501e590b991d37882c2c08d36c6fba8e320dde3cbd50af4cbeec709d7eedec108e5d3f69d039da4f4eb02f79bfcdf01f7fcc68d60000601dd0185cc9325c996a114bbdacb0adc9d9505af839713000501dd0189b3eb71e58d24f5a321d6991693950f000701dd01adc902000601dd01af1ebf220ca306001a01dd01d601020000111007084303022f040905040212000501f301140b040d032a2601260a120501010e000c01e101ab2ad3098613e59fe095e908ffbcfd95c706ccb5a087a302ffe9d4b1ed01e6a5e5eadb78d0e0818536eac2f4eb20f38ec68d0afbda97af09de96f39908ebb1d295039fb2a6b302f990c68701f99e978550000601e101b6c19b25e1d4f914c986930ae39bcd05b2c2ff13000601e1018db371e58d258dab21d69916a1cd0e000701e101afe102000601e101d721cb210cab06001a01e101c90101000004020402020101022c1d6010030332150316000508fe0102010201010f385e0b040f4103020e0f000b098001af2ad7098613ebd595ffd50982b2acf49b06cec787aac70380e68efc8901e6f0bc979f78f7eee1c136fca6daef20fde483a90affa1abe309e1aafdc508eea0c09103a0b8ff9702fa8aeadb01f9eeffc150000501b3014bcefbdf25edf4a514cfdbf70ae6dae905b4a2f314000501b3018aba9771e58d2599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b301c301000601b301bd2ae5098614829092b28f098ccd93ffc106d685b0e685038499dbffeb01e8f5eab38d7a80e2b39337bac3fffd21a38f99cb0b8bdab39909ecb1a1df08f8a4c18303a490b5f502fdb6eb8101fc89ed9350000601b301a4c8cd2698e1ff14e788950af2f88b05bab2c913000501b3018bd6f571e58d25c3bd21d69916c28b0f000701b301b4d702000601b301b121cb210cbd06001a01b301ad01000604b601c12ae909861488c5c89bfb098fc2c3de9506d8979889a903859696ca8701e9c0c0dfd17aa7f193cf37cca7e68121ade4d6e70b8fa1c7cd09efc5ac8b08fb93aeff03a5978ed902feb18fd501fcdad5cf50000601cc01bd839126a581ab14edddf90af6b7a705bc92bd13000601cc0183d971e58d25cfc121d69916c9a70e000701cc01b5e302000601cc01c521cb210cc106001a01cc01a701000504b60111031206182d032907061101010e0e000704cf010f9f02000cc72aef0986149295d8fadd0993f2cbac9306dbb1f2fe9f0386d0eeb9b101eab0c2a2b77ae2c7a4a937e6fdbf8721bde4f2d10b94cca69b09f4a3bbcd08ffb9d3f903a6e193ef02ffe8c6d301fdd3f2a955000601b701e1daf726b7b0ad14f7decf0afbd69105bee2ab13000601b701c6ef71e58d25e1c721d69916d4910e000801b701b501000601b701e321cb210cc706001a01b7019e0102000001070081000cc92af109861495b0b3efd30995ada39bbd06dcbae6cff103878f8bdebf01ead5edb8d97af68ed4c737efefb28921c38fd19f0b96aff0b509f5edc0e30980f18af703a7a4c0a10380a5d8fd01fdfca6c75b000501b3014cedf89926bdc08314fb89c10afdb5df05bfd2a514000501b3018cdda171e58d25e7c921d69916d7df0f000701b301b7fb02000501b3013eed21cb210cc907001a01b3019b0100050397010ccd2af50986149be5e9d9bf0998a2d2fa9106decccdf39503888bc6a8db01eba0c3e59d7b9d9db5833881d3988d21cde58ebb0b99f784e909f981cb8f0983dff8f303a8ab998503819ffdd101fecd8f8351000601e40186b2dd26c9dfaf1581dfa50b80f4fb05c1b29913000601e4018a8571e58d25f3cd21d69916defb0e000701e401b98702000601e4018121cb210ccd06001a01e401950101000005010404190909060501860419150316010101120000002b030205131818181816020f01030402102d000a01ba010cd32afb098614a5b5fab8a1099cd2dac88f06e1e7a8e88b0389c69e988501ec90c5a8837bd7f3c5dd389ca8f19321dde5aaa50b9fa1e3b709fddfdad10988869ded03a9f59e9b0382d7b4cf01ffc6abdd0192d7a9e14dab8ac326dc8eb1158bdffb0b8693e505c4828702d5afa7018dcd9b7290f92685d321d69916e9e50d8d8906de8503bad901eb8d7b933f9f21cb210cd30b990a950983038101e701a5694d372321150f0b07050301130f8d010101b0002d0101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block24 (.nil))
      27 2473 0x5131f02010a0e1104010101300e08031000080c810111bf02000bad29d509861ead95d6afc9129b8d80cfdf08a3cbddaff1068984aaeff502e1999f8ffb01d3f5c5effd6f80cfa2a332babba6ed1ea389fddb0a8bd8d4c908fadeadaf08918dca9302fe9fb9e502db84c3b101e5acbca30194ddaf954cb9bee122dff9cf14ece2c90af5f6d706a7d2d702fda0af7f8ae573b0b166b7872292ad21d69914be9b09a7f5068ed1038da70193000601be01e11ebf230bad06001a01be01be0102000011b102000bb329db09861ebd9b9cf89712a4dd91aec108a7fbe4fdef068c9f85e4eb02e2d3f6ffa501d4e5c7b2e36fbba5b2fd32d590fff31eb38a99c50a9183b39708ffbcbcf10895b3ef8d02ffe9befb02dcbbfaaf01e6a5d8fd0195abfdcb4ce1f2ff22f2a8d114f7e5970afbd9c906aafdc902fee9f17fcdfb73edaf66ed9922a4b321d69914c98509aceb068ed1038ef90198000501b80138ff1ebf230bb307001a01b801b001000607a201bf29e709861edda6aa89b312b7fdb2ec8508b0dbf499eb0692d4bbced702e5c9a6ddf901d6c5cab8af70b0d1d4b1338abcb1ff1ed38ad1990a9bd8f0b30988f8dbf5089e80b9810382fdc9a702dfaae8ab01e89892b169c593ff46a294ef239786d51394fa870a84f0d90583a5c36e000501b80180d4a767d9bd22c8bf21d69914ded909b6d7068ed103929d18000601b801bb1ebf220bbf06001901b801119502000510d3010bc929f109861ef884f582b512c882f9b4d308b881abc6bd069880fde6f102e880b997bf01d880a2a7d97192b6c5c733b6f5f1891eede0aa9f0aa4cae3b50990eaf5e308a595cbf70385cea7a102e1dcc3fd01e9e297c76aa0ff8946dfa79923b5d58313a5d0c10a8dcedf0587d5a56f000601bb01c4a168b3db22e6c921d69914f0df09bef1068ed10394fb17000601bb01ed1ebf220bc906001a01bb01ff01000509b101fb02000bcb29f309861efdb1b79acf12cb9dd4a9c908b9bc83b5e7069989f1b8c302e8bed6bccd01d8a5cdbdfb71a5fdf5e533bfe7e48b1ef38b88ed0aa6aeadcf0992b4faf908a6cd82f5038691d3d302e299d6a701ea8acbe56ab3ae8b46ebc4bb23bbe4d913a8fbb30a8faead0588c59f72000501bb0181dad368c5e122eccb21d69914f4ad09c0c3068ed10395c118000501bb0139f71ebf220bcb07001a01bb01fa01000501bb01f302000bcf29f709861f888abbcb8312d1d38a93b508bcb1b394bb069b9bd8dbe702e9bb9186e901d8f0a3eabf71cd8cd6a133d1cbca8f1efde0c6890aa9f5c2830995c985a508a9bbf0f1038798acb702e393fafb01eadbb4a16ad88c8f4783feff23c8848513afd1970a92edc9058aa59372000601bc0187b768e9ed22f8cf21d69914fbc909c3e7068ed10396cd17000601bc018b1ebf220bcf06001a01bc01f20102000010ef02000bd129f909861f8db6fde39d12d4ede588ab08bdec8b83e5069ca4ccadb902e9f9aeabf701d995cf80e171e0d486bf33dabdbd911f838ba4d70aabd98c9d0997938abb08aaf3a7ef0387dbd8e902e3d18da501eb83e8bf60000601b901909ca123ce93db13b2fc890a94cd97058b958d13000601b9019de968fbf322fed121d69914ff9709c5b9068ed103979317000601b901951ebf220bd106001a01b901ee01000606bb01d529fd09861f98908293d112dba39af29708c0e1bae2b9069eb6b3d0dd02eaf5e8f69301d9e0a5ada57287e2e6fb33eca1a3951f8de0e1f30aafa0a0d1099aa794e708ade295eb0388e2b1cd02e4cbb1f901ebd4d0fb56000601e501a8d6e523dab38713b9d1ed0a988cb3058cf58113000501e50182cacd699fff238ad521d6991586b309c8dd068ed103989f18000601e501a91ebf220bd506001a01e501e50101000032061c1503131d180708040401010e000000020501042b1d54170d2b02030c02010a1028000b01e101db2a8309861fa895c8dc9f12e4f3abd0f908c591c2b0b706a1d18ec5d302ecb0c0e5bd01dad0a6f08b72c2b8f7d53486f6fc9b1f9de0fddd0ab4caff9f099f85a4a908b288bae5038aacb6e302e682e8f701eccdedd556000501e10147cdaecb23ece28913c3d2c30a9dab9d058fc4ef14000501e101838de369d691239cdb21d69915919d09cdd3068ed10399f118000501e1013ac71ebf220bdb07001a01e101d9010100000e080430380b1101040402020c0000000a03031a15030a07075a19171e190e24000a07aa010be72a8f09861fc8a0d5edbb12f893cd8ebd08cdf1d1ccb306a886c4afbf02efa5f0c49101dcb0a9f5d773b7e5998934bca2aea71fbde1b5b10abfa0bcbb09a8c1c3ad08bad584d9038dc0c18f02e8f1d6f301eec0a78957000601bc0196de972491c08d13d7d3ef0aa7e8f10594e4cb13000504b10184948f6ac2b523c0e721d69915a6f109d7bf068ed1039d9501d5b96fe73b831ebf220be724001a01bc01c101000502f501ab02000bf32a9b09861fe8abe2fed7138bb3eecc8108d6d1e0e8af06aebbfa99ab02f29ba0a2e501de90acfba374ad91babd34f1cde0b31fdde1ed850ac9f5f9d709b1fde2b108c3a1cecd0390d4cbbb02ebe0c4ef01f0b2e0bd5a000501b90148e08de324b69e9113ebd59b0ab2a6c5059a84a702eae7cd01859abb71e58d23e4f321d69915bcc528000701b901a0b902000601b901bf1ebf220bf306001a01b901aa01000502f5010bfb2aa309861ffdddebdfbf13989eda9fd908dcbcc0a5d706b2dfc8dff302f49495b79d01dfa5d9d4ab74fbaefbb5359595acbb1ff38ce7bd0ad184a2bf09b8a5f78908c8ffaac50392e1fd8302edd58e9701f1d4b1b557000601bc019182eb24cedce913f980e30ab9a4fd059dc48f02ecdbc50185f48371e58d23fcfb21d69915cafd27000701bc01a2d102000501bc013be71ebf220bfb07001a01bc019b01010000108702000c872aaf0986209de8f8f0db13abbefbdd9d08e59ccfc1d306b994fec9df02f789c595f101e185dcd9f775f0db9ce935cac0dec720938d9f910adbd9dfdb09c1e2968d08d1cbf4b90395f687af02f0c3fc9301f3c6eae960000601b901dab2b724f3baed148d828f0ac3e2d105a2e3eb13000501b90186faaf71e58d24a18721d69915e0d10f000701b901a5f502000601b901a31ebf220c8706001901b901108601020000000c8d2ab5098620adeebfb9a913b58f8cbbff08e9ccd78fd106bcafd9bed502f8c49d859b01e1f5de9cdd76abb1adc335e596b7cd20a38dbafb0ae184bea909c6c0a5cf08d5f299b30397c08cc502f1fbb39101f4c087c30192d7a9e149ff8a9d2585e9ef149782e50ac981bb05a5b3d902d5afa70187bdc571e58d24b38d21d69915ebbb0d8d8906de8503a7c701eb8d7b933cc11ebf220c8d0b990a950983038101e701a5694d372321150f0b07050301130ffb010101bd00350101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xf97020100000f8f02220f0a0e160101240902010502050c18000601b7010f8d02150a0202080b1a041814020101301401020212050f8b020300000f831f00050601f70100050601db0100050601d30100050601cf0100052101cd020713050729182f0706060102010f000564010ecb0200052b01af0100050601ab0100052501a9020c0a011704181008090602072706030c0a01010114050ea7020300000e9d20000506018f01000506018d020100000e830700050601f9020100000df3020d02041831131529030102020501010110050200000ded02012100430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block26 (.nil))
      36 228 0x10f10200050601e90100053601db021f1b1901180f0205012b1306020201011200061801c30204111b16020e1c0501161a0d06020202120005750110ad02000506010501980110890200050601fd0100050601f70100051f01ed0213071204022f01152c0f0b0203010e050feb1400056701df0100050601d90100053801cb021634210602071804110e02060e0005010101120200051801c5020909031c29030101010133040509030110050200000faf1900050601a9020100000fa1021e0506040215041818180e1407040317010112050f9f020300000f9d02012600470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1433,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xf99020100000f8f020b010106120e0a181501012f0209040a010112050200000f8d020d0402310a292a04180102010c050f8b020300000f853900050601f70100050601db0100050601d50100050601cf0100052701cd0204020301020101010119150116045e17030e0a0d0b1916050ecb1c00052501af0100050601ab0100051f01a9020c0d0204011847012901051207010e050ea7020300000e9d1a000506018f01000506018d020100000e830700050601fb020100000df302140133140410030207250702070c030110050200000ded02012100430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1433,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block28 (.nil))
      36 256 0x10f10200050601e90100053601dd02190718300d0202071010050a010603101200061801c5020303011f0d051509581d1b1602090e021200055f0110ad02000506019f0201000010890700050601fd0100050601f70100052301ed02070204050101101a1866150201180a15110112050feb1800056701df0100050601d90100053a01cb02080a03070c24111f2905010109090304101300051c01c50209050a0c021818181602150309030511000743010200000faf0500050601a9020100000fa10210081208370a070c0c1503020b04060210050f9f020300000f9f021d0311073014020101181601011001020202010114050f9d02033d00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block25 (.cons rankEight1155Head1301component_02Block27 (.nil)))
      19 730 0x11e3020602180717176d0606011701180c020b100511e11700053f01cf0100053f01c5021604010118110501012f190e0f09010204010102140502000011c1020d030307221c0a1106011817011401010102120511bf0203000011b33a00050601970201000011810700050601fd0201000010f50201090012010110058d010a0a030101140330191302031305090e01011213000703a80111e102000b9f29c709861e87de8786931284d2849da50899b0f6a4cb0681c681b4b702dde5d28c9901d1f097d48f6df7dbd0d131fc9e81df1dfddee7b909ff9fcd9308efd88995088789c9a102fac8838702d7d8c38b01e391ced10193a5f8974bdb9a9b22b58bf514d387930ae8bacd069feecd02f9ca957dee8772a28b65b8dd21e89f21d69914a4f9099cb7068ed10389bd0193000601be019b1ebf230b9f06001a01be01e00102000011cd02000ba729cf09861e9d908fe6fb1291bceff0fd089f9bd5e1f30685e9cffaff02dfdec7a0d101d385c4ad976ec5f991c9329fe5cde71e9389e1f10a86adf5fb08f6809ded088ce7a59902fcd5b4cf02d9cd8cb301e4b39fc901948ee0df4c918ac322cdcacd14e1dffb0af093e506a4a7e502fbd6ed7ec7cf72f3b36680f52280a721d69914b3b109a2ff068ed1038bd50198000601e901c31ebf230ba706001a01e901cc0102000014021a1716011a1813020201070804030201120000004704140c0b02020105132d0201010e2a000a01c2010bab29d309861ea7e99497af1297f2a5dae908a29185c0c70687fbb79ea302e0db81eaed01d3d09ad9db6eed87f28532b1c9b3eb1e9ddf9f8d0a89f58aaf08f994a899088fd6939502fddc8db302dac7b18701e58488850194c395834cac82d722d9e9f914e98caf0af480b106a6c4b102fcdd997ef4b3739c8766a581228cab21d69914bacd09a6a3068ed1038ce101d5b96fe738d71ebf230bab0b990a950983038101e701a5694d372321150f0b070503011311c3010101b8000f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block31 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block22 (.cons rankEight1155Head1301component_02Block14 (.cons hcut01 (.cons rankEight1155Head1301component_02Block4 (.cons rankEight1155Head1301component_02Block3 (.cons rankEight1155Head1301component_02Block6 (.nil)))))))
      17 33 0x26260111970201000011890800050601ef0201000010d9020109001f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2176 0x171918200407041918090a060c0d000704c9010ee102000cf92b9d098614dafbd0d6f709b4fe81e1d906f3d3f09cfd0391d4d5f5f301f0ffcd93c57e9ea2a8db39b0d5b5b522b6e6b9d30bbcf7bdf10a988b9dc709a3a3b2c703b2d989ed038be190ed0284e8d2db55000501b3014f93b6c927c2a3e715cb8ef10ba7acaf05d2cea114000501b30190c2ed74e7eb26f7f921ca9517aeaf0f000701b301c58b02000601b301dd21bf210cf906001a01b301e001000505f1010cff2ba3098614e4c8a9989109b9acc1a29f06f6edb8b2db03938eeb8bb501f1efa6d3d37ed8e3be8d39cba1cae322c6e0f9d50bc2a0a8c70a9ce7d4c109a7c9d7c103b4a2c6eb038d98c7eb0285e1c48d0192a2f555000505eb0127d4cca104000901b001d59d9703000601b00185eb759dfd2789ff21ca9517b9990e000701b001c6dd02000501b00140fb21bf210cff07001a01b001d90101000001070081000d832ba7098609bca0ebcda306f8febdebef03948af999e101f2b9e2a9877effe4a1d939dcff83d722d1b2cf810bc5e69aab0a9ffacebd09aab8c5bd03b5a8efbf038e92ecbf0286b28fd977a2b5d759000501de01be829f03000901de0195edbb03000601de01b2bf75c28927968321ca9517c0b50e000701de01c7e902000601de018f21bf200d8306001a01de01d3010100006f0405180810270404011206170109020d16000516012d082801020201010613110402010c0507011213000b0dbb01852ba9098609bddb80e2e506fa8780c8b90394c980a0f701f2df8093e17f93a4d3bf39e5ede09122d6dbb9d70bc7c9939d0aa1c48bbb09abeffcbb03b5ec83e9038ecffee90286dab5bf77b4de9144a1aea525c3e38956000901b00196d38d03000501b00191c8e975d48f279c8521ca9517c4830f000701b001c8af02000501b001419921bf200d8507001a01b001d101000505b101b502000d9d2bc1098609cf94fee4fd0786eda19fb1039ab1d4f6ff01f69de694990180fda9a9873ad09eb5c92396c5b9df0bdcecbdf50ab4b5e7a309bd8990a303bc91f7e10394addae1028abdfb877990c3c953000501ad0188ed8103000901ad01a096e503000501ad0193d4e177acd727e49d21ca9517efab0f000701ad01cef702000601ad019121bf200d9d06001a01ad01b401000605a801a12bc5098609d289a990810788fea6d8c5039bade385ab01f6e8a1e9cd0181a4aa8cd33ae1fbeebd23a1978f8b0be0b2afd90ab7c8e19f09bff7fe9f03bd98a0b50395a7ffb5028b8ec6d379b594bd4f000501ad0194aed503000901ad01a1e28903000601ad0181b577d0e327f0a121ca9517f6c70e000801ad018301000601ad01a521bf200da106001a01ad01af01000601ad01a32bc7098609d3c3bea5c3078a86e9b58f039bebea8cc101f78dbfd4a70181b7eabeb93aeaeacaf723a6bff9e10be295a8cb0ab9929e9d09c1afb59d03bddbb4df0395e591df01f3bcd7b979c7bcf74f000501a7019a8fbf03000901a701a2c7db03000501a7019497df77e2e927f6a321ca9517fa950f000701a701d0c902000601a701af21bf200da306001a01a701ad010005099d010dad2bd10986078fb1b78481039ea28db0af01f8c7d4e9e9018299acb7b73b9794999923c18c8f8f0beb8485850ac181cf9309c8c4c89303c0ab9ab1039896edb101f4f48eb77aa3879944a1aea526b6f3d112cef5ad09e098f305a6c3f502d4b5ab019587b178bd872894ad21ca95188c9b72000701a701d3a702000501a70142e121bf1f0dad07001a01a701a101000502cb019502000db92bdd09860795e4c7afbd03a196b7dbb301faa787ea8501838eaee29b3bccacc3f523e1818f930bf5d5dab10acababd8735000601a401c3be94ad04000701a40194de8103000901a401d098b103000a01a401a88701968dad0188d4ad5bdbbf28b8b918a1ef13000701a401d6cb02000601a4019d21bf1e0db906001a01a4019401020000000dbb2bdf09860796ed8a8c8703a1d4bee2c901facca5d4df0183a1ef94813bd59ba0af23e6a9f9e90bf7b8d3a30acc83fa8538000601a701c481a8d704000601a701b0aef89304000901a701d3eda303000901a701c2eb850196a3d70188e8d75bdbbf28bebb18a5bd14000701a701d79102000601a701a721bf1e0dbb06001a01a70191010100000e8702000dc52be90986079c97d7daf903a48ae286b701fc86baeaa1018483b18cff3c81c4eed12480f68f970c80a7afdd0ad3f3aafb3b000601a101c6d18ea904000601a101b1b1faed04000901a101e695dd03000901a101c5b9fb019793a90189cea95bdbbf28dcc518b7c314000701a101d9ef02000501a10143d921bf1e0dc507001901a1010e8602000501a101ff02000dcd2bf1098603a682fea38f01fd9bb295890184d1b2d4973ca4ffe0b9249699b9ef0c87b393a50ada999ef32f000601a101c8dddfd104000701a1019ae3b503000901a101f4e9a503000901a101c7c5f30197ecd1018a9fd15bdbbf28f4cd18c5fb14000701a101dc8702000601a1018121bf1d0dcd06001a01a101fe010200000df902000dd32bf7098603a7bd93b8d101fe8b8bd59701858bf3e9c93cbfcbf5e724a693f9f10c8cdbfdfb0adef5d5ed35000601c201caa79ccf04000601c201b2e9b1eb04000801c20118ffe7fb04000901c201c98eed0198afcf018adccf5bdbbf2986d318d0e514000701c201ddd902000501c201449f21bf1d0dd307001a01c201f801020000140d3f1204012f010805050403010e00000009141f3e0202181507010b0303030e26000a019f010dd92bfd098601fefae595a50185c6b4fefb3cda988b9524b68eb9f30c9284e8d10ae3d28ce707fff4b6ab03cbf0d9cd02d5a6e7b901b3b880a15d8acae130e0fcbf198ae6d10da68ad7069aa78f03cad7e70198f2cd018b99cd5bdbbf2998d918dbcf0d8d8906dbd103dfab01eab97ae737e921bf1c0dd90b950a950983038101e701a5694d372321150f0b07050301130df10101019500330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block32 (.nil))
      30 2543 0xffd02000c912ab5098620acfbed8ac913b4caa7ecdf08e9adb582f106bc98e2cef502f8b9e780fb01e1efbde6fd76a88e8ba335e3d7eded20a29b8edb0ae0deafc909c69ebaaf08d8e187af0397b4e8e502f2f5d7e501f4b9a5a35b000601bc0197c4e12584e6cf149dd8c90accc0d705a5a0f913000601bc01b9e571bcb924bf9121ca9515f2d70e000701bc01a8d302000601bc01d51ebf220c9106001a01bc01fc01000501bc01f302000c972abb098620bcfbd5f79f13be9780adf908eddbf4c3b706bfb2aae4d302f9f3fc96bd01e2df97a78b76e2cfa0d535fea4839b20b295cedd0ae6879a9f09cafaf1a908dd87aca90398fea5e302f4ad8ee301f5b296d55a000601bc01bc9cc725978f8914a7d99f0ad1dfc105a7efef13000501bc0187fce371bcb924d19721ca9515fdc10f000701bc01aaa502000501bc013cf31ebf220c9707001a01bc01f201000501bc01e502000c9f2ac3098620d2a68cb2e713cafda184f108f3c4c999bf06c3d4b5d6fb02fbec98b39501e3f48ed1f377b0d0e7ed36a1def58320c7b8f9b50aed92fde709d1a0e5a108e2e588a1039b8af78b02f6a1d88b01f6d3aded5a000501bc014aed91cf25afc58114b584e70ad8ddf905abaeb714000501bc0188d68b71bcb924e99f21ca95168bf90f000701bc01acbd02000601bc019b1ebf220c9f06001a01bc01e4010200000fdf02000ca32ac7098620dcfba7d0cb13d1b0b1b0ad08f6b8f3c4c306c5e5bb908f02fce8a6c1c101e4becaa7a777d7d1cbb936b3bcadf720d28acee10af0d8efcb09d4b3df9d08e5d3f69d039c919fdf02f79bfcdf01f7a3f9b960000601b30185cc9325bbdffd14bbdacb0adc9d9505ad8ddb13000601b30182df71bcb924f5a321ca951693950e000701b301adc902000601b301af21bf220ca306001a01b301de01000607b501ab2acf098613de96d287a508fca1c89acb06ca87c682b702fee0c2de9901e5d3c1d28f78a5d392d136d6f79fdf20e7adf9b90af7e4d39309dad9d39508ebb1d295039e9df18702f990c68701f8c590d150000601b601b6c19b25d495f514c986930ae39bcd05b0cca313000501b60189dc8771bcb9258dab21ca9516a1cd0f000701b601afe102000601b601d721bf210cab06001a01b601d101000504cc01cb02000caf2ad3098613e4c9e2b2e108ff95f2c5cf06cc98cbbbcb02ffdcd0ecc501e69dfda7c378ccd3f69d36e8d4d8d320f1ffcee50afbaac4f709ddeccd9108eea0c091039fa499db02fa8aeadb01f995dc9d54000501e3014bcefbdf25e0b0f114cfdbf70ae6dae905b2abc714000501e3018a88db71bcb92599af21ca9516a8e90f000701e301b0ed02000501e3013deb21bf210caf07001a01e301ca0102000002020203161a16020b0802030922050a07040301140000000c061918181806150f0104010c0d0e2c000b05f901bd2ae1098613fafcdbcaf30989ad86dc9d06d3d49ec3d103838f829edf01e8a2ce92b979d596d2e737a6dbdfe921979db9bf0b87df939509e8eef88308f8a4c18303a2faa88102fdb6eb8101fbafe4e750000601b301a4c8cd268b8fa314e788950af2f88b05b8b98513000601b301a58171bcb925c3bd21ca9516c28b0e000701b301b4d702000601b301b121bf210cbd06001a01b301b501000608e201c12ae509861481afebf6af098ca1b187a106d5e5a3fce503848b90ad8b01e8ed89e7ed79fc97b6b337b8b998dd21a1ef8eeb0b8ba584f909ec81f1ff08fb93aeff03a480d0d502feb18fd501fc80b0b350000601b601bd83912697aa9f14edddf90af6b7a705ba98a913000501b6018bd1d571bcb925cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001a01b601af01000504c601a702000cc72aeb0986148afcc4b7c90990cff0c7e706d8feec92c30385c5a5c2cd01e9dce3a7fb7ab6d8cbe537d385ae8b21b1e9ceed0b90cdefcf09f0dea8f908ffb9d3f903a5ca8dd302ffe8c6d301fcf9a1e554000601b301e1daf726a9d2d914f7decf0afbd69105bce79f13000601b30194d371bcb925e1c721ca9516d4910e000801b301b501000601b301e321bf210cc706001a01b301a601000604c601c92aed0986148e968ccda709928a85dda906da87aeef8d038683acc9e301ea828192d57aca98fdcb37dbf48ac521b792b9c30b92b0e8c109f2a7e5f70980f18af703a68da1fd0380a5d8fd01fda1c7cb50000501dd014cedf89926afe09714fb89c10afdb5df05bdd6f114000601dd01aafd71bcb925e7c921ca9516d7df0e000701dd01b7fb02000501dd013eed21bf210cc907001a01dd01a301010000050101033e6e090a010401161307170210000000150108111c480c0b04090a030c26000a0789010ccd2af109861494c99cf8e30994feb088ad06dc98b4a8a10386ffbad88f01eaccbce8897af199e19737edd1c3b921c1e48eef0b95f6daa509f5badff30983dff8f303a793cad103819ffdd101fdf2939751000601b60186b2dd26bbfb931581dfa50b80f4fb05bfb69513000501b6018cd7d171dae725f3cd21ca9516defb0f000701b601b98702000601b6018121bf210ccd06001a01b6019d010100000f9502000cd32af70986149e95f5b9fd0999acefc8f306dfb1fcbdff0388b9cfedd101ebbc96a8977babdaf6c938889dd8e721d1decef10b9b9fc4fb09fa9796ed0988869ded03a8dd87cf0382d7b4cf01feeb84c95a000601b301ab8ac326cea3cd158bdffb0b8693e505c2858b13000601b3019acf7290f92685d321ca9516e9e50e000701b301bad902000601b3019f21bf210cd306001a01b3019401020000000cd52af9098614a1afbdcfdb099ae784deb506e0babf9ac90388f7d6f4e701ebe1b492f17bbf9ba8af38918cb5a121d787b9c70b9d82bded09fbe0d3eb0989bdd4eb03a9a09bf9038394c6f901ff93aaaf57000601b301b7a7e526d4b18b158f8aed0b87f3b305c2f4dd13000601b301b0f972a2ff268bd521ca9516edb30e000701b301bb9f02000601b301a921bf210cd506001a01b3019101000601b301db2aff098614aafc9690f5099f95c49efb06e3d487b0a7038ab1ec8aa901ecd18dd2ff7bf9dcbde138abd8cacf21e781f9c90ba2aba8c30a80bd8ae5098de3f9e503aae9d8f70384cbfdf702808c9be150000501b3014ddbffcb26e6d9c515998bc30b8d929d05c5c3d314000501b3018df3f772d991269ddb21ca9516f89d0f000701b301bcf102000601b301c721bf210cdb06001901b3010f8902000501b3010ce52b89098614bafbfefdcb09a6b8ae8ac506e8fed4ff99038ce88fae9701ee8ba2e8c17cdb9eb6df38d88298f12281ce8ef70bab9a84fd0a88acbbdb0994f98cdb03adb9bec90386fdd9c90281d5d8df0192a2f5bd4e9991f527859cfb15a9e1fd0b95f0a305c9f1ed02d4b5ab018ee3c973b3af26bbe521ca95178aa30d8d8906dbd103bfcf01eab97ae73ff921bf210ce50b950a950983038101e701a5694d372321150f0b07050301130efb010101b000390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block33 (.nil))
      29 2644 0xbab29cf09861e9cfef6d3931291b2c798a5089f96fdb9cb0685e697ddb702dfdcff939901d384cca58f6ec5ba9fd1329fc982df1e92f8ceb90a86a89a9308f5fb9495088fd6939502fcd3dc8702dac7b18701e4b29dd10194c395834c90df9b22cdb6f514e1d4930af08dcd06a6c4b102fbd5957ec787739c8766a581228cab21ca9514bacd09a6a3068ed1038ce10190000601be01d71ebf230bab06001a01be01cd0101000011c902000bad29d109861ea2a9c4a2851294cc8fae8308a0d192cf8d0686eedaba8102e09b869aaf01d3a9ea8fe96ed8fad1b732a8b7df991e98a1b98f0a888b938508f7c4d19308918dca9302fd96f0b102db84c3b101e4dac3b70194ddaf954c9e96bd22d3c4b314e5a9850af2839b06a7d2d702fc98937eddb173b0b166b7872292ad21ca9514be9b09a7f5068ed1038da70198000601ba01e11ebf230bad06001a01ba01c8010005038d01bb02000bb329d709861eb2a9ad8edb129e98e7ef9d08a4ffd28fd3068a88a2cfdf02e1d59baff101d499c3cff76f93bbe6e932c383f4c71ea89bf9910a8db3fddb08fca1888d0895b3ef8d02fee0adaf02dcbbfaaf01e5d3b4e968b1c6c745d8e5a322e5eced1380f8db09fab38504fca1eb02d4b5ab7fa0af66ed9922a4b321ca9514c98509aceb068ed1038ef9018e000501d30138ff1ebf220bb307001a01d301ba010200001405051816012a030101012718060401101600070c8501119f02000bbf29e309861ed2a8fee88712b1b298f1d108addcd190df0690bbb2fb9b02e4c9c5daf501d5f8f6d0937088be91cd32f89c9fa31ec890f9950a9885d3870985d9f681089e80b9810381f3a7ab02dfaae8ab01e7c597cd699fb9a346a294ef238abde11394fa870a84f0d90581bfd773000501bb0180a6ab67d9bd22c8bf21ca9514ded909b6d7068ed103929d18000601bb01bb1ebf220bbf06001a01bb019e01000501bb018902000bc929ed09861eecfe82f2c112c1b281dea708b4ffbafca90695e680ca8d02e6ffe8fee301d7b38be5d570ea808acb33a4c5edc51ee2dd8ec30aa0f4afc1098dc9a6f708a595cbf70384c38cfd02e1dcc3fd01e98ed4cb69fb83c546dfa79923a9819713a5d0c10a8dcedf0585edf172000601bb0195fd68b3db22e6c921ca9514f0df09bef1068ed10394fb17000601bb01ed1ebf220bc906001a01bb018801020000118502000bcb29ef09861ef2a8d0c1b312c4cbc9f48508b6b9d091eb0696eec3a6d702e7bdf085f901d7d8a9d0af70fdc0bcb133adb4c9ff1ee885f9990aa2d7a8b3098f92e3f508a6cd82f5038586a1a702e299d6a701e9b6fab16a8dabff46ebc4bb23af8ed513a8fbb30a8faead0586ddc378000601b901aca768c5e122eccb21ca9514f4ad09c0c3068ed10395c117000501b90139f71ebf220bcb07001901b901118401020000000bcf29f309861efcfdebdf9712cafeda9fc108b9adfabcef0698ffc8dfeb02e8b9fe94a501d8a2e5a5e371a4c19ffd33bf9282f31ef2d7cec50aa69d9a970992a5ddf108a9bbf0f103868cc9fb02e393fafb01ea87c5fd5e000601b90183feff23bba9d113afd1970a92edc90588bce713000601b901d8fb68e9ed22f8cf21ca9514fbc909c3e7068ed10396cd17000601b9018b1ebf220bcf06001a01b901fb0100050ca7010bd129f509861f82a8b9ae8912ce98a2b59f08bae88fd2b1069a888bbcb502e8f8859bbb01d8c88390bd71b881d1e333c880dfad1ef880b99b0aa88093890993ef9aef08aaf3a7ef0386cfdea502e3d18da501eaafebe357000601bc01909ca123c1b78f13b2fc890a94cd970589acb913000501bc0181efa568fbf322fed121ca9514ff9709c5b9068ed103979318000601bc01951ebf220bd106001a01bc01f7010005069d01ef02000bd529f909861f8cfdd4cbed12d4cbb2e0db08bddcb9fdb5069c9990f5c902e9f493a9e701d992bee5f171df82b5af33d9de98a11f82d28ec70aabc684ed09978294eb08ade295eb0387d686f902e4cbb1f901eb80b7af5a000601bc01a8d6e523cdd28b13b9d1ed0a988cb3058b8bdd13000601bc019bf9699fff238ad521ca951586b309c8dd068ed103989f17000601bc01a91ebf220bd506001a01bc01ee01000501bc01e302000bdb29ff09861f9cfdbdb8c312de988ba1f508c28af9bdfb069fb2d98ba702ebaea8bfa901da8298a5ff7299c3cae133f4aaadcf1f92cccec90ab0eeefc3099bdecbe508b288bae503899fc3f702e682e8f701ebf9a8e15a000501bc0147cdaecb23dffac513c3d2c30a9dab9d058ddad314000506b90182def769d691239cdb21ca9515919d09cdd3068ed10399f118000501bc013ac71ebf220bdb07001a01bc01e20102000010cb02000be72a8b09861fbcfd8f91ef12f1b1bca4a908cae7f8bf8706a5e5e9b6e302eea2d2eaad01dbe1cba69b738ec5f5c534a9c2d8ab1fb2c1cecd0abbc0c4ef09a597b9d908bad584d9038cb2bdf302e8f1d6f301edeb8bc560000601e90196de972484cbb913d7d3ef0aa7e8f10592f8bf02e7f9d90183e4f371bcb923c0e721ca9515a6f127000701e9019d9501d5b96fe73b831ebf220be70e001a01e901ca010200002003150416012c030101180e0c0a06030101010114000000040e22134d1e0d020318150317020e2c000a0691010bf32a9709861fdcfce0eb9b1384caeda6dd08d3c4f7c09306ac98f9e29f02f196fd95b101ddc0fea6b77483c8a0a934dedb83871fd2b6ced10ac6929a9b09aed0a7cd08c3a1cecd038fc5b7ef02ebe0c4ef01efdceea957000501bc0148e08de324a99cad13ebd59b0ab2a6c5059896ab02eae7cd0184eaef71bcb923e4f321ca9515bcc528000701bc01a0b902000601bc01bf1ebf220bf306001a01bc01b30101000010a502000bfb2a9f09861ff2a797a6e31391b18dfdd508d9adcc969b06b0bb84d4c702f38f99b28901ded5f5d19f74d1c9e7c1358295f4ef1fe7d9f9a90acd9dfde309b4f69bc508c8ffaac50391d2899702edd58e9701f0fe85c160000601d8019182eb24c1d2a513f980e30ab9a4fd059bd4f302ecdbc50185c49771bcb923fcfb21ca9515cafd27000701d801a2d102000501d8013be71ebf220bfb07001a01d801a40102000021031404160218130203090f1806060504010102141a000702fe01108f02000c872aab09862092a6e9808f13a4cabf808908e28acb97a706b6ee95808302f683c3dd8d01e0b5a8d1bb75c6cc92a535b7ae9fcb2087cef9ad0ad7efd38f09beaf89b908d1cbf4b90394e5839302f0c3fc9301f2efe8a55b000601bd01dab2b724e6a399148d828f0ac3e2d105a0f2df13000501bd0186ca9371bcb924a18721ca9515e0d10f000701bd01a5f502000601bd01a31ebf220c8706001a01bd018e0102000001070081000c8d2ab1098620a2a6d1ece513ae9797c1a308e6b98ad7ed06ba87dd95e102f7bdd8f2cf01e1a58291c976818da7d735d1fab4f92097c9b9af0add98bde509c38bc0b308d5f299b30396aec09102f1fbb39101f3e8d9d70192a2f5bd49ff8a9d24f8cbd3149782e50ac981bb05a3c1d502d4b5ab01878d9171bcb924b38d21ca9515ebbb0d8d8906dbd103a7c701eab97ae73cc11ebf220c8d0b950a950983038101e701a5694d372321150f0b07050301131083010101c000370101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0xf9f02041a1c14090b241005070b020c050200000f9716000506010577010f8b0200050601fd0100052501e30266020903010201303018070a020103011502010114050ee1020300000edb2000050601d50100052201d3020d0c07030e181815032e010d010402020101010114050200000eb51d00050601b10100050601af0100050601a3010005060195010005060193010005060189020100000e810700050601f9020100000df302111b0418140d0602020301011f0c120602041205021d00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block35 (.nil))
      36 165 0x10f90200050601f10100050601e50100050601cd0100051801b502055e0d0c01161d0e05030a0502000010a7020100001091021306030e1a201302310d060402020e05108f0203000010853200050601ff0100050601f50100050601e70100050601e10100050601d30100050601cd0100052001b702171817041811020101010101330e0302010212050200000fb11b00050601a9020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1429,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xf9f020d0c0804061218140101011921070106010112050200000f971c0005060195020100000f8b0700050601fd0100051d01e3020c0d212b0601181a0a0902020c050ee11200052101db0100053701d702030c0c1701290202031127080501010210050ed5020300000ed30215180304181008120630060201100e050200000eb73200050601b10100050601af0100050601a3010005060197010005060193010005060189020100000e810700050601fb020100000df302110404031827090b010103010402051418090f011405021f00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1429,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block37 (.nil))
      36 187 0x10fb0200050601f10100050601e50100050601cd0100051e01b5020c040d020145010217300109040407110006740110a7020100001091020d0404171c1812061107180e020502021005108f020300001087022d03060f1004041a120718010c051085020300000fff3a00050601f50100050601e70100050601e10100050601d30100050601cd0100051e01b70208100301180e0a18300a07100c02010110050200000fb11900050601a9020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block34 (.cons rankEight1155Head1301component_02Block36 (.nil)))
      21 689 0x11fd020302061207181854161c0a18090408020101120502000011ed1c00050601d90100050601cf0100050601cb0100050601bd0100051d01a102020501020203596714062e330c05119f02030000118b0201000011870201000010fd020126001601011004f9011f0301010c2309210202031813050c010a02120000000e03050202011503171719010810181202010202142b000a04be010b9929bd09861decffbc8d9111f4ccbdd4d708928bbef7f905fc99bf9c9d02dbaebfd2d301d0b5bfe4e56d95f6dfbb31cfe4c2d51de3898eb309f6adda9108e7e5efa70882e3a4a702f7f7a58d02d6a18c8d01e1c7c9bb0192d7a9e14b97ede92296bdc714c0d8910adeeb8f069cc3db02f6faa77cfe8d71e58d6582cb21d69921ca95149a8f0997c1068ed10387eb018f000501be0137fd1ebf230b9907001a01be01f90101000011eb02000b9f29c309861dfcffa4f9e711fe999695f10896b9feb8bf05ffb387b1fb02dce8d4e89501d1a599a4f36dd0b7f4ed31eab0d8831df383ceb509fbd6c4e708ecc2a6a1088789c9a102f9c0e28b02d7d8c38b01e2c0baed0193a5f8974bc093cf22a8e68114cbd6e70ae4cbf9069feecd02f8c3a17dc18b72a28b65b8dd21e89f21ca9514a4f9099cb7068ed10389bd0198000601be019b1ebf230b9f06001a01be01ea0102000011d702000ba729cb09861e92a9dbb5af128affb6ece9089ca2d38ec70683d592a4a302dee0f184ed01d2ba90cfdb6e9eb9bc85328debc9eb1e88a6f98d0a82e2a8af08f2e89a99088ce7a59902fbcdb3b302d9cd8cb301e3e1d28501948ee0df4bf5f0d722c19bf914daaaaf0aeca2b106a4a7e502facf997e9ab372f3b36680f52280a721ca9514b3b109a2ff068ed1038bd501d5b96fe738c31ebf230ba70b950a950983038101e701a5694d372321150f0b070503011311d6010201c1000f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block39 (.cons rankEight1155Head1301component_02Block38 (.nil)))
      21 109 0x11fd021e020a0d01120611071102020317011802070709140502000011ed1e00050601d90100050601d10100050601cb0100050601bd0100052101a102090d12180f084929050101181a0b0a021005119f02030000118b0201000011870201000010ff02012a00270101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2067 0xedd02000cff2ba1098614e0ebd8c1f709b7d3ee86d906f5cec895fd0392c6cfacf301f1c3fcb4c57ec28aa7db39c0f986b522c0c8d0d30bc0989af10a9afd98c709a7c9d7c103b3d4b2ed038d98c7eb0285b2d1db019288db59000506bc0127cdbee704000901dc01d49ba103000501dc0190ebed759dfd2789ff21c49317b9990f000701dc01c6dd02000501dc0140fb21b9210cff07001a01dc01dc01020000180304011c0b34040513180301010c0b0101120000001305032b0e1c03031a170111020329000e0e9f01832ba5098609bac7d5d7f506f7df9cda890393c2c79da701f28eaadeb17ee9848cef39d2d3a8e122cb98b2870bc3ddbbad0a9e8fcaab09aab8c5bd03b4dac3b9038e92ecbf0286838eef778d86e14e000501cb01b7a6d903000901cb01d5fa9d03000601cb0198b975c28927968321c49317c0b50e000701cb01c7e902000601cb018f21b9200d8306001a01cb01d701010000110b01193906030103011306080b020f08010301141a000701e5010ed502000d852ba7098609bc81c9c0c306f8e7c6fc8f039480c395c101f2b3c1f3a77efcc0ffb939dbc0b9f722d0c0a2e10bc5c08bcb0a9fd8e39d09abeffcbb03b59dcbdf038ecffee90286abadb9779fabf74495918325bd86bf5b000901e50196d38d03000501e50191aedf75d48f279c8521c49317c4830f000701e501c8af02000501e501419921b9200d8507001a01e501d40102000009040301170c260f04051813050e01030102020214000000350e1d090c03062601010101181305050d01020201011634000b0af0019d2bbf098609cdb8b7a7eb0785cbc294d70399e892b7f901f5f1d7eeaf0180e69bdeb13ac5de87ff23909eeb990bdadfceb30ab2c78df509bd8990a303bbc2afa70394addae1028a8e9cb178fae9ff4f000501b00182848703000901b001a096e503000601b001baa777acd727e49d21c49317efab0e000701b001cef702000601b0019121b9200d9d06001a01b001b701000506d201b302000da12bc3098609d0ac9ef9870787dc96d8e3039ae48aa8ad01f6bc86989b01818d95c3c53ad7b8aaab239aeecccd0bdea4eeef0ab5d9bfd909bff7fe9f03bcc8bff30395a7ffb5028aded9c5799fb4ab53000501b0018dc3d303000901b001a1e28903000601b001e6f377d0e327f0a121c49317f6c70e000801b0018301000601b001a521b9200da106001a01b001b201000501b001b102000da32bc5098609d1e692e1d50788e4c0fae9039ba286a0c701f6e19dad910181a0d2b68f3ae0a5bbc123a096bda70be087bf8d0ab7a2d8cb09c1afb59d03bd8bc8990395e591df01f3bcd7b979b1d9c153000501aa0193a3b903000901aa01a2c7db03000501aa0193fd9977e2e927f6a321c49317fa950f000701aa01d0c902000601aa01af21b9200da306001a01aa01b0010200000ea502000dad2bcf0986078e8e94a587039dd7f1f9c901f89b9195df01828282f3813b8cc791af23baddf0e90be8f4d0a30abf90d58509c8c4c89303bfdaf1d7039896edb101f4f48eb77a8d93af4495918326b082b712cbcabb09deb9a505a6c3f502d3f8ad0194ecd778bd872894ad21c493188c9b7b000701a401d3a702000501a40142e121b91f0dad07001a01a401a401000603ef01b92bdb09860794c091f1ab03a0cbd9cae501f9fa9c93a30182f6f0a2bd3bc1d5f8b323dacd95850bf3c4b1d70ac8c7eab131000601a401c2eda3bb04000701a40194de8103000901a401cbe3d703000901a401c1d7b10195f2bb0188d4ad5bdbbf28b8b918a1ef14000701a401d6cb02000601a4019d21b91e0db906001a01a4019701000605b301bb2bdd09860795c8bc93b103a189d5c2ff01fa9fb3a89901838aad95873bcac389c923dff585df0bf5a781f50aca9183a331000601a701c3b0abe104000601a701b0aef89304000901a701cfb7f503000901a701c29aa3019688e10188e8d75bdbbf28bebb18a5bd14000701a701d79102000601a701a721b91e0dbb06001a01a70195010100000e8b02000dc52be70986079af28fbdcf03a3bfc19c8101fbd9a790e70183ebddd1f93bf6e4dfb723fabcb9a10bfe94938b0ad1feffdd3b0006019e01c5ffd59f040006019e01b1b1faed040009019e01e1dd8b030009019e01c4e8dd0196f89f0189cea95bdbbf28dcc518b7c3140007019e01d9ef020005019e0143d921b91e0dc507001a019e018a01020000000dcd2bef098603a5b7b0fce901fcee83e4bf0184b9d19ca13c9a99a48f248fdbfc890c859ed4830ad8a3e3a532000601ca01c88bf6b704000701ca019ae3b503000901ca01f0ae8303000901ca01c6f4a50197d1b7018a9fd15bdbbf28f4cd18c5fb14000701ca01dc8702000601ca018121b91d0dcd06001901ca010e8101010000020348050c01030101010f1908190e000000110502360a02162615010101140202011029000a02bd010dd32bf5098603a6f1a4e5b701fdddc9a3a10184f487f3ff3cb4e0d7d1249fd3ce970c8ac6c4dd0adcffadfb2c0006019801c9d58fa9040006019801b2e9b1eb04000801980118fbaadd040009019801c8bcfb019894a9018adccf5bdbbf2986d318d0e5140007019801ddd9020005019801449f21b91d0dd307001a019801fb0100050198010dd92bfb098601fecd8ee2830185aebecbdd3ccfa88b9324afcba0a50c8feeb5b70ae1daf8d107febcffad03cb9ea89b02d4e9d58f01b3b880a15cf9f4a730d89eb91986a7b70da3d9e1069998e903ca85d10198d79b018b99cd5bdbbf2998d918dbcf0d8d8906dab703dfab01ea8f7ad137df21b91c0dd90b930a950983038101e701a5694d372321150f0b07050301130df501010195002f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block41 (.nil))
      30 2530 0x1e180f300202010101022f010f0401051011000805fd01f702000c972ab9098620b792fbd9d913bad89782cf08ec90e7c78106be9db2abc502f9b0a2c2ab01e2b6c7f4cd76cdabe1d335f4ce89bd20acaeec8b0ae48fced909c99f8a9f08dd87aca90398b583b502f4ad8ee301f5869bd35a000601bc01bc9cc72590babf14a7d99f0ad1dfc105a6f68913000501bc0187e4b571a88f24d19721c49315fdc10f000701bc01aaa502000501bc013cf31ebf220c9707001a01bc01f601000501bc01e902000c9f2ac1098620ccb9c982d113c7bc929b9708f1f8b6e9b906c2bedbb3dd02fba892a39301e3cba4c8a5779b9fabfb369882ce9520c1ceaef30aeb9a8fd109cfc3ede708e2e588a1039ac1a4cd02f6a1d88b01f6a795fb5a000501bc014aed91cf25a8ec8714b584e70ad8ddf905aab48114000601bc01bdcd71a88f24e99f21c493168bf90e000701bc01acbd02000601bc019b21b9220c9f06001a01bc01e8010200000fe302000ca32ac5098620d78cefd78d13cdee8fe7bb08f4ec9ebad506c4cfaff7e902fca48a93c701e495d2f29177c299918f36a9dcf0c120cc9e90a70aeedfb08d09d2d69fcb08e5d3f69d039bc7b59902f79bfcdf01f6f7d38f60000601b30185cc9325b584eb14bbdacb0adc9d9505ac92fd13000501b30188ea9971a88f24f5a321c4931693950f000701b301adc902000601b301af21b9220ca306001a01b301e201000602ff01ab2acd098613dad28b808308fad3eddd8d06c8f0d9808102fe9bf9f4af01e5aaafc5e978908cdbb736cd91b59920e1bdd38f0af5e9f18509d8fb839308ebb1d295039dd3d6b102f990c68701f898cdb750000601cc01b6c19b25cdb6b314c986930ae39bcd05afd0f513000601cc01c3b171a88f258dab21c49316a1cd0e000701cc01afe102000601cc01d721b9210cab06001a01cc01d501010000190417022d1204041915080e03030e1400080bbe01cf02000caf2ad1098613e18488cca708fdc7d5aea906cb81adc48d02ff97f1e4e301e5f4ddefd578b786c0cb36deebd7c520ec8db4c30af9af91c109dc8db4f708eea0c091039ed9e6fd02fa8aeadb01f8e98acb54000501b3014bcefbdf25d9cf9714cfdbf70ae6dae905b1aff114000501b30189effd71a88f2599af21c49316a8e90f000701b301b0ed02000501b3013deb21b9210caf07001a01b301ce01000602e901bd2adf098613f7b38097a50987dd808acb06d2bbd5b2b70382c9d5ae9901e7f980828f79bfb0e2d1379ce7cfdf2191a4c9b90b85e1c39309e78de39508f8a4c18303a2afa18702fdb6eb8101fb82e0d150000601b601a4c8cd2684a5f514e788950af2f88b05b7bca313000601b6018c8771a88f25c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601b901000502e901b302000cc12ae3098613fde4fde3c9098ad0e7dbe706d4cca9f6c30383c5cd9ecd01e8c3aeabfb79e6aac7e537aec1f28b219bf4aaed0b89a6e3cf09eaa094f908fb93aeff03a3b5b1d302feb18fd501fbd39de554000601b301bd83912690bed914edddf90af6b7a705b99b9f13000601b301b8d371a88f25cfc121c49316c9a70e000701b301b5e302000601b301c521b9210cc106001a01b301b201000602e901c72ae909861487affa95ff098efec395d106d7e5a8dcd50384ffc1879b01e9b2f3eadd7aa0e19fc337c989a5cd21abebfcfb0b8eced4a909eefbdfcf08ffb9d3f903a4fecac502ffe8c6d301fccbf9c350000601b601e1daf726a2e3ef14f7decf0afbd69105bbe9d913000501b6018bfbc571a88f25e1c721c49316d4910f000801b601b501000601b601e321b9210cc706001a01b601a901000502e901a702000cc92aeb0986148ac8f8fc910990b8b6fe9f06d8edd2fedb0385bdbcffb501e9d88affd37ab49e928d37d1f6b6e321b193edd50b90b1a4c709f0c4f8c10980f18af703a5c1d2eb0380a5d8fd01fcf4988d54000501b3014cedf89926a8f0a114fb89c10afdb5df05bcd99714000601b30191eb71b6db25e7c921c49316d7df0e000701b301b7fb02000501b3013eed21b9210cc907001a01b301a601000602e901cd2aef09861490faf6c8b50993ac9ecfbb06dafea7c2e70386b9b4efe901eaa2b9a9bf7adb97f7a137e3d0d98f21bbe3cf890b93f6c58309f3d7aaa50983dff8f303a6c7e3b703819ffdd101fdc4d5a150000601b60186b2dd26b589851581dfa50b80f4fb05beb89313000501b6018cbeb771dae725f3cd21c49316defb0f000701b601b98702000601b6018121b9210ccd06001a01b601a1010100000f9902000cd32af50986149ac5f2faeb0997d9fa89a506de97a6a8f90387f3a8d8b701eb91fee8a17b95ceceff37fe988cd121cbdba1970b999eb5dd09f8b2f4fb0988869ded03a890fca90382d7b4cf01febdb0ff5a000601b301ab8ac326c7ae9b158bdffb0b8693e505c186cd13000601b30181a97290f92685d321c49316e9e50e000701b301bad902000601b3019f21b9210cd306001a01b30198010006038301d52af70986149ddef1e0fd099993edf1f306df9fd0caff0388b1a4d0d101ebb795fd977ba98bc1c93887859de721d18391f10b9b8185fb09f9fc8ded0989bdd4eb03a8d484cf038394c6f901fee5cfc950000601d001b7a7e526cdbacd158f8aed0b87f3b305c1f68b13000601d00197cf72a2ff268bd521c49316edb30e000701d001bb9f02000601d001a921b9210cd506001a01d00195010100001305270108121803010101181701090604061218000704a4010f8d02000cdb2afd098614a7a9ee93b3099dc1c9abdd06e2b8cfb1910389eb98b99f01eca6dbbbf97be3c299a738a1ccd1a921e0fae3ff0ba0a8f6d509fed7d8c3098de3f9e503aa9d9dc10384cbfdf701ffdeaba755000501b3014ddbffcb26dfdfe315998bc30b8d929d05c4c4c514000501b3018ddac172d991269ddb21c49316f89d0f000701b301bcf102000601b301c721b9210cdb06001901b3010f8c02000502e9010ce52b87098614b7a6e8928d09a4e38cb6e306e7e2a2dbaf038ca18492a101ede0cfa4c77cc4f2d69938cdeea79721fbc297c10ba99687eb0a86c5d4fd0994f98cdb03acecc6ff0386fdd9c90281a7c49951000501b6014e9991f526fe9ddd15a9e1fd0b95f0a305c8f1fb14000501b6018ec9ff73b3af26bbe521c493178aa30f000701b601bfcf02000501b6013ff921b9210ce507001a01b601ff010100000ee502000cf92b9b098614d7a0dc8fc109b3a692ccef06f2b5c9afeb03918cdbc4a501f0d4b6f5e37e87d3cffd39a6b1d2f322b0d0fec50bbaf0aa970a96a1cdf109a3a3b2c703b28b99fb038be190ed0284b9f5fd019288dbab4495918327bb99d112cbcabb09deb9a505d1cce702d3f8ad0190a8fb74e7eb26f7f921c49317aeaf0d8d8906dab703c58b01ea8f7ad140dd21b9210cf90b930a950983038101e701a5694d372321150f0b07050301130ee4010201b900390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block42 (.nil))
      31 2755 0xbab29cd09861e97c9e7f185128e92d7f783089dd9f9b68d0684dbc7fd8102df9dfde7af01d2dee58ae96eb1d3b6b73296c8ea991e8dc5a68f0a84c1e28508f4aeca93088fd6939502fc8fc3b102dac7b18701e489a8b70194c395834c838dbd22c79db314ddf8850aee949b06a6c4b102fb91937eb0b1739c8766a581228cab21c49314bacd09a6a3068ed1038ce10190000601bb01d71ebf230bab06001a01bb01d101000604cb01ad29cf09861e9cf3bb9ba31291abd6dd95089f93ed9edb0685e3f29f8702dfdbf9dfc901d383fc9fdf6ec590a981329fb5fbaf1e92ed96e90a86a4b2a308f5f7e38508918dca9302fcd2cbd702db84c3b101e4b1c7810194ddaf954c90c2ab22cda9e514e1cca30af089bd06a7d2d702fbd4857ec6d773b0b166b7872292ad21c49314be9b09a7f5068ed1038da7018e000601d401e11ebf230bad06001a01d401cd010100000e0801012e021305181814020202021115000a0ee20111bf02000bb329d509861eacf0b599fd129af6d38fcb08a3c1c8d8c50688fcf1859902e195edc89701d3f3c1dec16effc780df32b9fdaef11ea2e4e8f70a8bcca2fd08fad3addb0895b3ef8d02fe9be4c902dcbbfaaf01e5aaa2df689eecf145d8e5a322dfcefb1380f8db09fab38504fbafed02d3f8ad7f89c966ed9922a4b321c49314c98509aceb068ed1038ef9018f000501bc0138ff1ebf220bb307001a01bc01be0102000001070081000bbf29e109861ecceaa997b112ae8ccbf4b708ac9cffcc99068faeeed1bd02e489d599b301d5d2ccdc856ff4b4b09b32ef8c95f51ec2d48d930a969c84b109848ac387089e80b9810381ae96ad02dfaae8ab01e79bda9b698ccbf546a294ef238499a71394fa870a84f0d90580cce179000601b8018fad67d9bd22c8bf21c49314ded909b6d7068ed103929d17000601b801bb1ebf220bbf06001a01b801a301000605e801c929eb09861ee7bac9eac712be89c5f39108b3bec2d79f0694d8c1fbdb02e6bfc0f2b501d78cc0c4d370d5e4ed8d339badebe31edd9bc0d50a9f8995c7098bf8bfc108a595cbf70383fdbfeb02e1dcc3fd01e8e4f38d69e885e346dfa79923a2d7a113a5d0c10a8dcedf0584fa976e000501bb0180feeb68b3db22e6c921c49314f0df09bef1068ed10394fb18000601bb01ed1ebf220bc906001a01bb018d01010000118902000bcb29ed09861eece49d94e512c1a2c4d9a308b4f8b6bfed0695e0ec9de102e6fdbceacf01d7b1d7d9c970e9a1dfd733a49afcf91ee2c3b1af0aa0ebe5e5098dc1d8b308a6cd82f50384c0c89102e299d6a701e98d91d769faaaf946ebc4bb23a8e3d313a8fbb30a8faead0585e9d578000601bc01959168c5e122eccb21c49314f4ad09c0c3068ed10395c117000501bc0139f71ebf220bcb07001a01bc018801020000118102000bcf29f109861ef7b7c3e9a112c7d4c2a5c708b7ec9e91890697f1c0e1ed02e7f9b4db8301d7fc8683b571909bc4eb33b5f59fa51eed9392e30aa4b186a10990d48a9708a9bbf0f10385c6d8dd02e393fafb01e9ddceeb60000601b90183feff23b4fcb713afd1970a92edc90587c8d113000601b901c1dd68e9ed22f8cf21c49314fbc909c3e7068ed10396cd17000601b9018b1ebf220bcf06001901b901118002000605ea01d129f309861efce19793bf12caedc18bd908b9a691f9d70698f9eb83f302e8b7b0d39d01d8a19d98ab71a3d8b7b533bee2b0bb1ef2bb83bd0aa693d6bf09929da38908aaf3a7ef038689e18302e3d18da501ea85edb556000601b901909ca123bb88e913b2fc890a94cd970588b88f13000501b90181d88368fbf322fed121c49314ff9709c5b9068ed103979318000601b901951ebf220bd106001a01b901fb01010000000bd529f709861f87b4bde7fb12d19fbed7fd08bc99f9caf3069b8abfc7ff02e9b3a8c3d101d8ebcbc29771cad29cc933d0bcd2e71efd8ae4f10aa9d8f6fb0995afd4ed08ade295eb03878ff1cf02e4cbb1f901ead6aac95d000601bc01a8d6e523c7a1cd13b9d1ed0a988cb3058a978b13000601bc0184cf699fff238ad521c4931586b309c8dd068ed103989f17000601bc01a91ebf220bd506001a01bc01f301000508fc01e702000bdb29fd09861f97b1b7e6d512daeabb8ab308c0c7d584dd069ea3beae9102eaed9cac9f01d9db9180f9728588f4a733eb8486a91f8d82b6ff0aaf80e7d5099a8b9fc308b288bae50388d98ac102e682e8f701ebcf86a75a000501bc0147cdaecb23d9c6e313c3d2c30a9dab9d058ce5c514000504cb0182c7c169d691239cdb21c49315919d09cdd3068ed10399f101d5b96fe73ac71ebf220bdb24001a01bc01e601000504cb01cf02000be72a8909861fb7ababe48912ee80b3ef9f08c9a38bf8b106a4d5bbfab502ede183fdbb01dbba9bfebd72f9f6a3e334a092edad1facf1db9b0ab9d0c98909a3c2b4ef08bad584d9038bebbca502e8f1d6f301edc0bde35a000601b90196de9723fe918f13d7d3ef0aa7e8f1059282b902e7f9d90183cda571a88f23c0e721c49315a6f127000701b9019d9501ea8f6fe73b831ebf220be70e001a01b901ce01000504cb010bf32a9509861fd7a59fe1bd138196acd48b08d1fec2ec8506ab87b9c6d902f0d4ebced701dd99a6fc8173eee3d39f34d5a1d4b11fcce0ffb70ac4a0aabd09acf9ca9b08c3a1cecd038efdee8902ebe0c4ef01efb1f59f57000501d60148e08de324a2dbbb13ebd59b0ab2a6c505979fad02eae7cd0184d38971a88f23e4f321c49315bcc528000701d601a0b902000601d601bf1ebf220bf306001a01d601b7010100000a1201011810200c0504010101182b0203011218000705f20110a902000bfb2a9d09861feccbed8ab5138dfaa7ecd308d7e6928ebd06afa8e2cef102f2ccdbafbf01deae83cfd974bcd79dc734f8d699891fe280c29f0acbaaebb509b39eade308c8ffaac503918a8fa102edd58e9701f0d2efc75b000601bc019182eb24bb8d8313f980e30ab9a4fd059adda513000501bc0185aca171a88f23fcfb21c49315cafd0f000701bc01a2d102000501bc013be71ebf220bfb07001a01bc01a801020000109302000c872aa90986208cc5e187e913a190a0d1bf08e0c1c9829106b5dae09b9502f5c0c380db01e08d8ecd9d75b1c4cd8335ade5808d2081efe6bb0ad5facce909bcd5c38f08d1cbf4b903949cc18502f0c3fc9301f2c4a78360000601b901dab2b724dfd7af148d828f0ac3e2d1059ffa9913000601b901b28571a88f24a18721c49315e0d10e000701b901a5f502000601b901a31ebf220c8706001a01b9019201000502f5010c8d2aaf0986209cc2db86c313aadb9d83f508e4efa4bbfb06b8f3df81a702f6fab6e9a901e0fcd48bff75ebfba4e135c8acb3cf2091e7b8c90adba2bdc309c1b18de508d5f299b30395e5d9f702f1fbb39101f3bd82e157000501bc0149ff8a9d24f1fcc5149782e50ac981bb05a2c8d314000501bc0186f4f771a88f24b38d21c49315ebbb0f000701bc01a7c702000601bc01c11ebf220c8d06001a01bc018701010000108102000c912ab3098620a79681daff13b18d9ad09908e7e38c8d9706bb84b3c5b302f7f6aed9dd01e1c782b5eb7692f589f535da86d5fb209cb799fd0adee7ddff09c4c3bfc908d8e187af0396ebeac302f2f5d7e501f48dbff5019288dbab4a97c4e124fe95a9149dd8c90accc0d705a4a7cf02d3f8ad0187a1c371a88f24bf9121c49315f2d70d8d8906dab703a8d301ea8f7ad13cd51ebf220c910b930a950983038101e701a5694d372321150f0b07050301131080010201bf003b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 207 0xfa302000506019b010005060105018c010f8f020902060f100633080724160704040e050f8d020300000f811b00050601e70100050601df0100054901d902396e25090f0b020208020a0d00053101d7021508040b193208010127140405080e050ed5020300000eb9021701180f0918100701161a0d0404030110050200000eb53200050601b30100050601a701000506019901000506019701000506018b020100000e83020100000dfd02013018090b01010101061d0a01010103140212050200000df702012900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block44 (.nil))
      36 175 0x10ff0200050601f50100050601e90100050601d10100050601b90100051f01ab0208040506190e33070c1c071207010e0510a90203000010951a00050601890201000010830700052101f902053227020203281105070c000501010110050ff70500052d01eb0100050601e50100050601d70100052101d10209080401012713090f0802020225180d10050fcf020300000fbb1c00050601b50100050601ab020100000fa902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1427,2,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block45 (.nil))
      21 149 0x1201000501820112810200054701f302060401020a1a54250401040101010e0502000011df02270a0e7818180e2101010a0511dd020206020201010f08280405551e03021925090201140504000011d54200050601cf0100052301c10204301b010e05060126030702090102030701120511bf0203000011a51e000506018f01000506018b02010000118302010900270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1427,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xfa302000506019b0100050601050196010f8f02201814140c0f0202012d03050701040810050f8d020300000f811d00050601e70100050601df0100055101d9020a0202030e3a78042a0b060a0c0f00053701d7021d030e221105021102020102290a0909030112050ed5020300000eb90211060114040b0d16170101010b0d0c0c091012050200000eb53800050601b30100050601a701000506019901000506019701000506018d020100000e83020100000dfd0218010c0c180c100d06011701061b0f0110050200000df702012700430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1427,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block47 (.nil))
      36 169 0x10ff0200050601f70100050601e90100050601d10100050601bb0100051d01ab020e02111f0e201a1802080e010c0510a902030000109518000506018b0201000010830700051f01f902202502071a2e1c040702020502010e050ff71400052b01eb0100050601e50100050601d70100051f01d1026f2118060a0e0a08180f090513010e050fcf020300000fbb1a00050601b50100050601ad020100000fa902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block48 (.nil))
      21 167 0x128d0201000012830800054901f302044a15121f010307010707010c0502000011df02070b07180f090f093018060b05010101100511dd0202010b261104620b06070110081802020510120504000011d54400050601d10100053a01c1021603181701180d0202260f01010905070202120511bf1800051701a7021e140314090d062e140502010c0511a502030000118f18000506018b02010000118302010900270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block50 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1427,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block40 (.cons (rankEight1155Head1301component_02Block31 hcut01) (.cons rankEight1155Head1301component_02Block30 (.cons rankEight1155Head1301component_02Block29 (.cons rankEight1155Head1301component_02Block49 (.cons rankEight1155Head1301component_02Block46 (.cons rankEight1155Head1301component_02Block43 (.nil))))))))
      23 922 0xb9529b709861ddcffd3a0bb11eaffe593bd0cdedba3d787088ddcffb7b305f8fff786bf02d9f4aabd9101cfc5e6a4d76cdbb5ca8931b598ada71dd38eceb109f184efbb08e389b8ad07fff4b6ab02f6ade88f02d5a6e7b901e0ced8890192a2f5bd4aefc8832284958d14b5d9bb0ad98aa5069aa78f02f5b1ad7cbb8f71bcb964debf21ca9521c4931492f309949d068ed10386df0196000601be01e91ebf240b9506001901be0112890101000011ff02000b9929bb09861de7d2f9f4f711f1b1e2dfe10890d0e788cf05fb90cbcacb02daf0a2adc501d09094cec36d82afaf9d31c6f2cfd31ddddeafe509f4ca8ff708e69bea910882e3a4a702f7b3f8db02d6a18c8d01e19f959d0192d7a9e14b8ab1df2290adf114bd81f70adcf4e9069cc3db02f6b7917ce7db71e58d6582cb21d69921c493149a8f0997c1068ed10387eb0199000501e50137fd1ebf230b9907001a01e501fe010200000107041918720a0f051404180d0702031000000003101b0217480c030a0b0c020c26000b0285019f29c109861df7cff3f3d111fafcdf92970894fec2c2b905fea9cab0dd02dcaa96969301d0ffda8da56dbce686fb31e1ba83951dedd681f309f9f280d108eaf7b4e7088789c9a102f8fd91cd02d7d8c38b01e297f0fb0193a5f8974bb2d0a922a2d38714c7fed10ae2d4cf069feecd02f7ffe77daacd72a28b65b8dd21e89f21c49314a4f9099cb7068ed10389bd018e00060285019b1ebf230b9f06001a028501ef0101000013020101191511041b022408040e0b0110000000080b01040c034f0101131d0c02010701012a00091a0129041b18180f040518080d0101010a0c02011213000a01c2010ba729c909861e8cf6c19cc91287e0daaadf089ae691e4f10682caf3b8f502dea285f6fb01d294b6e0fd6e8ad9d1a33284eec7ed1e82f5c4db0a80fcc1c908f19c98af088ce7a59902fb89b2e502d9cd8cb301e3b8eba301948ee0df4be8a3e122bb84cf14d6cfc90aeaa9d706a4a7e502fa8baf7e83e572f3b36680f52280a721c49314b3b109a2ff068ed1038bd501d5b96fe738c31ebf230ba70b930a950983038101e701a5694d372321150f0b070503011311db0101b700157e0111e3020e092f0315032f081001020510020e0511e11500053501cf0100053501c7020b080503011806083a18210404080e0502000011c1020e0b03183d08022e050b020204040e0511bf0203000011b33000050601970201000011810700050601fd0201000010f5020109002b0101000100
      (by decide) ⟨713, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2254 0xcf92b97098614cfeaf380d509aff6b4a39b06eff8fbd5c7038ffce6e18901effe8aba9f7ddab69ec13991ea8def22a4a688a90bb6e282e30a92ceaec509a3a3b2c703b0efba97038be190ed0283dcbcc152000a01b301ad85a503000901b301cfc9f303000501b3018ff59774e7eb26f7f921b88f17aeaf0f000812fa018b01000601b301dd21ad210cf906001a01b301eb01000508ca010cff2b9d098614d9b2b795c309b4a2c7cfcd06f390e7dcc10391b697efef01f0eda7f6a97e94d7faf739aca7fdd922b497fecf0bbc87ffc50a97a8a0d309a7c9d7c103b2b88af1038d98c7eb0284d4ecf70191d4a755000505be0127bfa3f304000901b501d297b503000601b501b7f1759dfd2789ff21b88f17b9990e000701b501c6dd02000501b50140fb21ad210cff07001a01b501e301000502e101df02000d832ba1098614dfe28fa3b709b795a9ed9906f5a0dab6bd0392b1e3a4b301f1b7bbc9857ebbc3e39b39bdfbf2f522bee3f8930bbfcbfdb10a9ab9c28709aab8c5bd03b3bdebad038e92ecbf0285a58d9b76e2a8f558000501ac01a9efcd03000901ac01d3f5e103000601ac01e4ad75c28927968321b88f17c0b50e000701ac01c7e902000601ac018f21ad210d8306001a01ac01de01000602dc01852ba3098609b8cedafbff06f6a8d3e3bb0392efc8fed501f1dcc5b2b37ecef9d7ad39c6e5edc322c489f4f50bc1adfca70a9c8292e109abeffcbb03b480dbcb038ecffee90285cd9dad76f4c7c34e000501b001afcdab03000901b001d4e4f703000501b00190facb75d48f279c8521b88f17c4830f000701b001c8af02000501b001419921ad200d8507001a01b001db01000508a501bf02000d9d2bbb098609c9ffa8adc707838883ffa30398d58db9ed01f599bba2db0180b880c9853ab0ddaceb2383d1ce8d0bd6c5efaf0aaee9db9909bd8990a303baa39eb30394addae10289aedf8578cfb6eb53000501ad01f4b29303000901ad01a096e503000601ad0185b377acd727e49d21b88f17efab0e000701ad01cef702000601ad019121ad200d9d06001a01ad01be01020000000da12bbf098609ccf28acb93078597f6d99f0399d0d8eeb101f5e3cef5b70180deecb1a93ac2b1a287238e9dc7d10bda89ed9b0ab1fafccd09bff7fe9f03bba8feef0395a7ffb50289feffa978f3f48743fcd6bf25ffedcf5e000901d901a1e28903000601d901b1ef77d0e327f0a121b88f17f6c70e000801d9018301000601d901a521ad200da106001a01d901b9010100000f0205011207041230013d090101010110000000661d1904080c04081304013018010e28000b09ad01a32bc1098609ceabbbd9f907869ff0869d039a8ebec8d301f688d8dee50180f2a2a5bb3acb9b9cd52393c3c4b30bdbebec910ab3c3cda709c1afb59d03bbebef8d0395e591df01f3bcd7b9798692d54f000501a70185cbad03000901a701a2c7db03000501a70193c88d77e2e927f6a321b88f17fa950f000701a701d0c902000601a701af21ad200da306001a01a701b701000601a701ad2bcb0986078bc7cee793039cc3bb8bfd01f7c289edcb0181d3afea953af7ad81db23ae81b49d0be4d5e6df0abbaee0e909c8c4c89303bebaa0a3039896edb101f4f48eb779e1abdb43fcd6bf26a2a08312c4f4d709dafa8905a6c3f502d2feb10194b7a378bd872894ad21b88f188c9b71000701a401d3a702000501a40142e121ad1f0dad07001a01a401ab01000601a401b92bd709860791f7a6f587039fb69da9c901f9a0c4e5df0182c7f3a3813baca8e1af23cde5a0e90befa1e0a30ac4e2c58531000601a401c1cbc1d704000701a40194de8103000901a401c2faa303000a01a401b6850195bcd70188d4ad5bdbbf28b8b918a1ef13000701a401d6cb02000601a4019d21ad1e0db906001a01a4019d01000603ed01bb2bd909860792ffa0a285039ff48383eb01f9c5cecf8d0182dba997933bb592dbfd23d38b9dcb0bf183df990ac6ab95df31000601a701c28eb1f504000601a701b0aef89304000901a701c6cd9903000901a701c0f8df0195d2f50188e8d75bdbbf28bebb18a5bd14000701a701d79102000601a701a721ad1e0dbb06001a01a7019b010100000e9102000dc52be309860798a6ff82fb03a2a8ffc79501fafeffddf30183bcb6dbed3be1a4c18323edc98db50bf9edd9e70ace96a9a13b000601a201c4dce38b04000601a201b1b1faed04000901a201d8ebe703000901a201c3c6a10196c28b0189cea95bdbbf28dcc518b7c314000701a201d9ef02000501a20143d921ad1e0dc507001a01a201900102000001070081000dcd2beb098603a4a096b09d01fc93a783ab01848a8eacb53c84ccabbb2482e180bd0c80f5d5bf0ad4b8ec89360006019e01c6e8a483040007019e019ae3b5030009019e01e7b7bf030009019e01c5d18901979b83018a9fd15bdbbf28f4cd18c5fb140007019e01dc87020005019e01448121ad1d0dcd07001a019e018701000602e001d32bf1098603a5d9c7bf8301fd82c4bfb50184c4b088eb3c9f8a9ba52492d2f6e30c869bd2a10ad992de972b000601c201c8b0f4dd04000601c201b2e9b1eb04000901c201f2b0a103000901c201c799970197dddd018adccf5bdbbf2986d318d0e514000701c201ddd902000901c2011d0dd303001901c2010e8101010000080d0101020d0c18061213040127090c0b02120000001911114002171d030d060a27000a02b7010dd92bf7098601fdf1e1fbbf0184fed1e5a13cb9c88b8f24a2c4ed890c8bc1cf830addecd0a5260006019801c9f9c5b7040006019801b3b880a104000801980118fda983040009019801c8e1a50198a0b7018b99cd5bdbbf2998d918dbcf140007019801dfab02000b019801d901001a019801fb0100050198010ddf2bfd098601fee0ffb7c90185b8f3c1d73cd485faf924b2b6e3af0c90e7cbe50ae2c6c2b307fbce91b103cbc2969102d3efb0bb01b486ced75cd8c7b330c6e2ad1988a1e50d9ef7f50696fc9d03caa9b30198e391018bd6cb5bdbbf29aadf18e6b90d8d8906d88303c5bf01e9bb7aa537cb21ad1c0ddf0b8f0a950983038101e701a5694d372321150f0b07050301130df50101019500370101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block51 (.nil))
      28 2411 0xfff02000c972ab5098620abc1c79ecd13b3dac4abfb08e8facdce9506bbf3c1b9a902f8a8ef9a8701e1e5a98fd176a2e4e3cf35e1a2968120a0e1a6e70ae0a0b7cd09c5e7bc8b08dd87aca90397a2bed902f4ad8ee301f4aea5cf5b000601b901bc9cc7258391ab14a7d99f0ad1dfc105a582bd13000501b90187b3d970ffbb24d19721b88f15fdc10f000701b901aaa502000501b9013cf321ad220c9707001a01b901fe010006038b019f2abd098620c0e0c2a2a513c0b9f4c7e308eee09289ad06c093a6eda102faa086838f01e2f9d0b58976f0bcb4973684ca80b920b5f999ef0ae7a8b3a509cc89fef308e2e588a10399adffd102f6a1d88b01f5cee69756000501d2014aed91cf259bba9314b584e70ad8ddf905a8bf9514000601d2018cd170ffbb24e99f21b88f168bf90e000701d201acbd02000601d2019b21ad220c9f06001a01d201f10101000016120816020e0f0c0419021815041300090dc001eb02000ca32ac1098620cbafffe49113c6e9ccd5d708f1d2f4a6f906c2a399c79d02fb9bd1b7d301e3c3e487e57797a89cbb36969df5d520c0c593b30aeaecb19109cf9ba0a708e5d3f69d039ab3e08d02f79bfcdf01f69f86bb5a000601b90185cc9325a7cec714bbdacb0adc9d9505aa9dc113000501b90188b98d70ffbb24f5a321b88f1693950f000701b901adc902000601b901af21ad220ca306001a01b901ea01000605ef01ab2ac9098620e0cefae7e913d3c8fcf1bf08f7b8b8e29106c6c2fefb9502fd92e8a0db01e4d88bad9d77e4ffed8336b9c5e08d20d5dd86bb0af1f4ace909d5bde38f08ebb1d295039cbfa18502f990c68701f7bfc78356000601b601b6c19b25bff7af14c986930ae39bcd05adda9913000601b601928570ffbb258dab21b88f16a1cd0e000701b601afe102000601b601d721ad220cab06001a01b601dd01000505e901d702000caf2acd098613d9f8d4ffb308faab9affdd06c8d2f1d59102fe8eb3d59f01e5a29efff9788bebd5a736cb99d5a920e0a8ffff0af5b8aad509d8cf84c308eea0c091039dc581c102fa8aeadb01f88fe7a754000501b6014bcefbdf25cc8be314cfdbf70ae6dae905afb8c514000501b60189bec170ffbb2599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601d601000505e901c102000cbd2adb098613f09fc9b0890984bcf2e7a706d08ac390830381befbcd8d01e7a5e3e1bb7993e582a53788ffafcb2185b2e9ad0b81e6a38f09e3cbb9b908f8a4c18303a199939302fdb6eb8101faa8d8a554000601ca01a4c8cd25f6d39914e788950af2f88b05b5c2df13000501ca018ada9370ffbb25c3bd21b88f16c28b0f000701ca01b4d702000601ca01b121ad210cbd06001a01ca01c001020000101b16021206782d031107010c12000807cb01bb02000cc12adf098613f6cfa1bdfd0987afd584f306d29ab5e9ff0382bac781d101e7eff7b49779bad0eac9379ad3a4e7218ffee2f10b85aaa0fb09e6dcdaed08fb93aeff03a29ef3cf02feb18fd501faf8f8c954000601b301bd83912682e7cd14edddf90af6b7a705b7a18b13000601b30186cf70ffbb25cfc121b88f16c9a70e000701b301b5e302000601b301c521ad210cc106001a01b301ba0100050ab7010cc72ae50986148096e5d2eb098bdbe8b1a506d5b2a1f0f90383f3f890b701e8df94f0a179f4f2c6ff37b59194d1219ff0d9970b8ad09ddd09ebb6ccfb08ffb9d3f903a3e7c4a902ffe8c6d301fbf1a8ff51000601b601e1daf72695869b14f7decf0afbd69105b9eecd13000601b601c9a971a4d525e1c721b88f16d4910e000801b601b501000601b601e321ad210cc706001a01b601b1010100000faf02000cc92ae709861483aed1d9e5098d9599c08b06d6ba9b9df70384b1ddead901e9849ed9cf7a88a8bb9137bdfb8f9f21a596d5f90b8cb29cd309ecff9dd50980f18af703a4aab4c70380a5d8fd01fc99b9915a000501b6014cedf899269b90b514fb89c10afdb5df05badde314000501b6018bdfc771b6db25e7c921b88f16d7df0f000701b601b7fb02000501b6013eed21ad210cc907001a01b601ae01000504e201a902000ccd2aeb09861489dea9e7d9099087fbddd706d8ca8df7f30385ada99f9d01e9ceb2acab7aaf94a3b537cfcf84bb21afe2cfbd0b8ff69abf09f090bf890983dff8f303a5b0958303819ffdd101fce9d9b554000601e00186b2dd26a7a4e91581dfa50b80f4fb05bcbc8f13000601e0018c8371dae725f3cd21b88f16defb0e000701e001b98702000601e0018121ad210ccd06001a01e001a8010200001203020654030121060c0c010b010e000000010404020302020a01250101902d0f0b021029000a05f2010cd32af109861493a5edfcc70994b48f8a8906dbe1f9feed0386e6daae8301eabdcfe8b57ae9b5ffeb37ea8cf4a521bfd4c5e30b959c97a109f4eab1970988869ded03a6f8e5dd0382d7b4cf01fde289eb51000601cc01ab8ac326b9c3b7158bdffb0b8693e505bf89d113000601cc01cedd7290f92685d321b88f16e9e50e000701cc01bad902000601cc019f21ad210cd306001a01cc019f010100001f030101180f06013119240304060e14000704a7010f9d02000cd52af309861496bdda83c10995edc098ef06dce9f3abeb0387a4c088a501eae2d9d1e37afcebf3fd37f2f6eef321c4fac2c50b96fe969709f6b381f10989bdd4eb03a7bbd5fb038394c6f901fe8a99fd55000601b601b7a7e526bfcdd1158f8aed0b87f3b305bff8e713000501b6018ce4fb72a2ff268bd521b88f16edb30f000701b601bb9f02000601b601a921ad210cd506001a01b6019c01000501b6019502000cdb2af9098614a0859e98af099a99d3c5a106e081dfb2e50388ddf1978b01ebd1f78ded7bb78dd0b3388db4dedd21d4ecb8eb0b9ca492f909fb8cf3ff098de3f9e503a984a6d50384cbfdf701ff82cab354000501b6014ddbffcb26d1ec9f15998bc30b8d929d05c2c6a914000501b6018da7d572d991269ddb21b88f16f89d0f000701b601bcf102000601b601c721ad210cdb06001a01b60194010200000f8702000ce52b83098614affcbabb9109a1b8c98f9f06e5a9be93db038b92eddab501ed8ba89cd37c989b958d38b9c6c3e321efaaa8d50ba58e8dc70a82f887c10994f98cdb03abd2d7eb0386fdd9c90280cb9b8d0191d4a7874e9991f526f09fa112c4f4d709dafa8905c6f29702d2feb1018e96eb73b3af26bbe521b88f178aa30d8d8906d88303bfcf01e9bb7aa53ff921ad210ce50b8f0a950983038101e701a5694d372321150f0b07050301130f86010201b900350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block52 (.nil))
      29 2604 0xbad29cb09861e9287a98ddf128aeae5bbb9089c99a2bdf70683cea1e99302dedde0e9fd01d2b8a0bfcb6e9dbbd895328db2b3db1e8884d29d0a82d6f0df08f2de86e908918dca9302fbca82a302db84c3b101e3dfce950194ddaf954bf59a8722c0f4c914da92df0aec968106a7d2d702facbe97e99a373b0b166b7872292ad21b88f14be9b09a7f5068ed1038da70190000601be01e11ebf230bad06001a01be01d701010300060c860111c902000bb329d109861ea1fec5b0c11294b2a9d0a708a0c5b5eaa90686e68df08d02e09791f8e301d3a7bdfbd56ed7ddb4cb32a7f0a3c51e97f6c8c30a87fcedc108f7b7f8f70895b3ef8d02fd92d2fd02dcbbfaaf01e4d7fecb67f9b9c545d8e5a322d393971380f8db09fab38504f9cbf102d2feb17edbfd66ed9922a4b321b88f14c98509aceb068ed1038ef9018f000501d00138ff1ebf220bb307001a01d001c8010200000316150510080f0405180c0e160113000808f60111ad02000bbf29dd09861ec1ecfdf68512a7c1b1fa8308a99ddcc38d068d95e5fe8102e389f496af01d585f8f3e96fcca0edb732dcec83991eb7dab58f0a92c8e7850980ebdd93089e80b9810380a3f4b102dfaae8ab01e6c8dfb768e6f19946a294ef22f7d0b31394fa870a84f0d904fee6f502d2feb17fe1b167d9bd22c8bf21b88f14ded909b6d7068ed103929d018f000601bc01bb1ebf220bbf06001a01bc01ac01000501bc019702000bc929e709861edcb3d7dad312b7b8ce9ce508b0bcd28d8b0692bdc4def702e5bef0d9d901d6bfaa82cf70adaeb2913388fde89f1ed298a4f90a9bb2e1d30988d6f0d508a595cbf70382f2a5c702e1dcc3fd01e891b0915a000601bc01dfa799239683b513a5d0c10a8dcedf058392e313000601bc01d0c768b3db22e6c921b88f14f0df09bef1068ed10394fb17000601bc01ed1ebf220bc906001a01bc019601020000119302000bcb29e909861ee1dbb6bbc912bad0baa3df08b1f6839bf10693c5be8bf502e5fcd6b3fb01d6e4b3ebfd70c0e4a6a33391e7e2ed1ed7bea1db0a9d94e0c9098a9fc1af08a6cd82f50383b595e502e299d6a701e8b9c0a360000501b90146ebc4bb239c8dcf13a8fbb30a8faead058481f914000501b90180e6e568c5e122eccb21b88f14f4ad09c0c3068ed10395c118000501b90139f71ebf220bcb07001a01b901920100050dbf010bcf29ed09861eecaaf3fdb512c18092b1d308b4e8e5b9bd0695d5b0e5f102e6f8a1e8bf01d7aec7bed970e7d08ec733a3bbd8891ee28a9b9f0aa0d8deb5098db0e2e308a9bbf0f10384baf6a102e393fafb01e989e0c757000601b90183feff23a8a28313afd1970a92edc90585e0a513000601b90193a168e9ed22f8cf21b88f14fbc909c3e7068ed10396cd17000601b9018b1ebf220bcf06001a01b901060dbf010bd129ef09861ef1d2d2deab12c497feb8cd08b6a296c8a30696ddaa92ef02e7b687c2e101d7d3d1a88770fb8682d933aca5d2d71ee7b098810aa2baddab098ef9b3bd08aaf3a7ef0384fde6bf02e3d18da501e9b1f0d957000601bc01909ca123aeac9d13b2fc890a94cd970586cfbb13000506990181a9bf68fbf322fed121b88f14ff9709c5b9068ed103979301d5b96fe73a951ebf220bd124001901bc0111850101000010fd02000bd529f309861efca290a09712cac7d6c6c108b994f8e5ef0698ed9ceceb02e8b1d2f7a501d89de4fae371a1f1eafd33bdf9c7f31ef1fc91c50aa5fedb9709928ad4f108ade295eb038683c6fb02e4cbb1f901ea8290fd61000601d201a8d6e523bac0d113b9d1ed0a988cb30588ade702e3d4eb0181d5fb70ffbb238ad521b88f1586b327000701d201989f02000601d201a91ebf220bd506001a01d201fc010200000e0401010b2548420608101817020e140008038b01f102000bdb29f909861f8c99acc2f912d48f9adbaf08bdc18c92a1069c8588f3e502e9eb84868b01d98d82b6ed71dc93c7b333d8b7b7dd1f81ee87eb0aaba4d7f90996e4c6ff08b288bae50387cc97d502e682e8f701eafac1b35a000501bd0147cdaecb23ccdf9f13c3d2c30a9dab9d058afba902e58be5018298d570ffbb239cdb21b88f15919d28000701bd0199f101e9bb6fe73ac71ebf220bdb0e001a01bd01f00102000001070081000be72a8509861fac87e588bd12e79ea3858b08c699b2eb8506a2b4e181d902ecdde6a3d701daebbdaf8172d0d7809f348db397b11fa1d1f4b70ab5f0d1bd09a098ab9b08bad584d9038addb98902e8f1d6f301eceba29f61000601ce0196de9723f19cbb13d7d3ef0aa7e8f1059096ad02e7f9d901839e8970ffbb23c0e721b88f15a6f127000701ce019d9502000601ce01831ebf220be706001a01ce01d7010100000a3e2b0e0d021005021a0a10000707ae0110c102000bf32a9109861fcbf69dce8112faadabaee708cef1d9c3e906a8e4b98fcd02efd0c8c1a301dcc9f8a79573c59ab98b34c2aef7851fc1b5e1830ac0bccb8109a9cc8fb708c3a1cecd038deedabd02ebe0c4ef01eedc838b5b000501bc0148e08de32495d9d713ebd59b0ab2a6c50595b1b114000601bc01a3bd70ffbb23e4f321b88f15bcc50e000701bc01a0b902000601bc01bf1ebf220bf306001a01bc01c001000501bc01b102000bfb2a9909861fe19598d1d913878cdbcacf08d4d79dff8106ad849ec3c502f1c7dfaaab01ddde9fcccd7492f289d334e5d6e1bd1fd6cdd48b0ac7c4c6d909afeed29f08c8ffaac5038ffa9bb502edd58e9701effcc3d35a000601bc019182eb24ae82bf13f980e30ab9a4fd0598ee8913000501bc0184fcb570ffbb23fcfb21b88f15cafd0f000701bc01a2d102000501bc013be71ebf220bfb07001a01bc01b001000501bc019b02000c872aa50986208183d1979d139a9be3f4ab08ddafc4d7e506b3b3f6d1b902f4bac1c7f701dfbcdac4e17587b5c2bf359ad2c1911ff6b1c0d70ad290c09d09b9a2b6bb08d1cbf4b903938bbce902f0c3fc9301f1eda4bf5a000601bc01dab2b724d2bfdb148d828f0ac3e2d1059e898d13000601bc0181e970ffbb24a18721b88f15e0d10e000701bc01a5f502000601bc01a31ebf220c8706001a01bc019a01020000109102000c8d2aab09862090faedb9ff13a3e3a8899908e1dbd8849706b6cbe2d8b302f5f3f2d6dd01e0abf880eb75c1d79ef535b590b0fb2086a3b6fd0ad7b6bcff09bdfca8c908d5f299b30394d48dc302f1fbb39101f2e5d4f560000501b90149ff8a9d24e4dea9149782e50ac981bb05a0d6cf14000601b901c4c370ffbb24b38d21b88f15ebbb0e000701b901a7c702000601b901c11ebf220c8d06001a01b9019001020000000c912aaf0986209bcaaafbeb13aa9380978d08e4cebaa1e306b8dbd5b2af02f6efbe8ba101e0f68bd3c775e8c3879935c6e4a6972090efb0c10adafabaeb09c18dc9fd08d8e187af0395d9edff02f2f5d7e501f3b5f5990191d4a7874a97c4e124f0f2dd149dd8c90accc0d705a2b4fb02d2feb10186f0ff70ffbb24bf9121b88f15f2d70d8d8906d88303a8d301e9bb7aa53cd51ebf220c910b8f0a950983038101e701a5694d372321150f0b07050301131089010101bc00370101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xfa102080718180a0d5f09014009040a020e050200000f9f020805010c0b0204350806310405080401010212050f9d020300000f97020100000f3a00065601ed0100050601e50100050601e10100050601dd0100050601bf0100050601bb0100051a01b902080401080b44163e040701010c050200000ead15000506019f01000506019d010005060193010005060189020100000e83020100000dfd02070a03010101011814010201030c0401040112050200000df702012900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block54 (.nil))
      37 192 0x10ff0200052101f3020b032617011814030127030612051000052101f10100052101d90100052101c302130f010712601204010d020701010101100510c10203000010b31c000506019d01000506019301000506018b0201000010810700050601f30100051b01ed023a0707291f24140f01190a050feb1000052d01df0100050601d90100050601c30100052101bd02050d371813020318170c08010102010110050fbb020300000fb31c00050601b1020100000fab02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1423,2,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block55 (.nil))
      24 144 0x129b02000506019702010000128d0700051c01fd026e0304020d1b21150e22030d09030e0502000011e91700052301df02150117040119130402110501120729010601120511dd1800052701d90100050601cb0100052101af020b0f012e0131191204040a0203040301100511ad0203000011991c000506019501000506018b020100001187020109002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1423,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xfa3020407070f2e04110105011227010f1100055d010f9f021c142b02032b0406110101010c050f9d020300000f97020100000f1e00065801ed0100050601e50100050601e10100050601dd0100050601c10100050601bb0100051c01b90224241103020118120705050702060e050200000ead17000506019f01000506019d010005060193010005060189020100000e83020100000dfd020c0102010114041502050c7f0115030b161012050200000df702012900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1423,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block57 (.nil))
      37 217 0x10ff0200055301f3020a041b22040a13020217170318010e0510f11400051701db0209112b055e010115010101010c0510d91200051d01c3020a010510091e12161a110501011005010102120510c10203000010b31e000506019d01000506019301000506018b0201000010810700050601f30100052301ed020d040521111815032e01010409030106010112050feb1800052d01df0100050601d90100050601c30100052101bd02010201020f0917011848290704240a1710050fbb020300000fb31c00050601b1020100000fab02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block58 (.nil))
      24 141 0x129d02000506019702010000120600067001fd020e080e101701220b033002070e020e0502000011e91700052101df021402062d120911070d1c0601020e0801100511dd1600052701db0100050601cb0100052101af023f21181103040d040718180909030301100511ad0203000011991c000506019501000506018d020100001187020109002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2057 0xd832b93098614c5d1d7add909aba590b7d706ecc5f2b9f3038eb785bd9d01ef87b6beab7d9ca2d1b538f5c9f6bb2293acadbd0bb18ee4bf0a8dcca58909aab8c5bd03af99b783038e92ecbf0282dc87b575cce0bb56000510ff01faeee303000901b501cce68f03000601b501ae8375c289279683218e8117c0b50e000701b501c7e902000601b5018f2183210d8306001a01b501f701000508ed01f502000d852b95098614c8e5c1e7bf09acdcd88c9106edccc0cd95038ef49daedb01efac91cf9d7dafc08b8338fea8e28d2298cbd4bb0bb2eec6e90a8f92f98f09abeffcbb03afdbd385038ecffee9028383e58375dee88d58000501b30180c5a503000901b301cdd49903000501b3018fc48575d48f279c85218e8117c4830f000701b301c8af02000501b30141992183210d8507001a01b301f401020300070ab901d702000d9d2bad098609bdf7b481c906fa9beab4ad0394d2bc80c301f2e4d799f57f96a1beab39e79aede522d7c3a8a30bc7ebe2e10aa1e2e9d709bd8990a303b5f6a39d0394addae10286e0c8ab77b7c3e552000501e001c4d3bd03000901e001a096e503000601e001cc9d77acd727e49d218e8117efab0e000701e001cef702000601e001912183200d9d06001a01e001d6010200001a010101011830050f010201180b0c010210010301021600000003055202090201181404050b010205011030000b01d401a12bb1098609c0e6c3aabd06fca986daf10395ccebe3bf01f3ae8dbbd97fbcdcb1c739f8d8c58922e281f69f0bcbaba7b50aa4f091e309bff7fe9f03b6fadba10395a7ffb50287b083c777dbd3894e000501d401d080c103000901d401a1e28903000501d40191f8a177d0e327f0a1218e8117f6c70f000801d4018301000601d401a52183200da106001a01d401d1010100001301010219093a1c0c2005010c00000006130e0a181712040101191107190e24000b05da01a32bb3098609c29e8afef706fdafd4ee9303968a83d4fd01f3d2e8cccb7fcff9eb953a81b7b0db22e7a19d9d0bcd8b89df0aa6b6e5e909c1afb59d03b7bcf7a30395e591df0287d7e19577eddadb4e000501ad01d5d78303000901ad01a2c7db03000601ad018ea377e2e927f6a3218e8117fa950e000701ad01d0c902000601ad01af2183200da306001a01ad01cf01000601ad01ad2bbd098609c9b3f1a5990782d0dbcebd0398bbfb8cb301f58ab0a1850180b08d8b9b3aad91caf52381bde0930bd5e9f5b10aae988a8709c8c4c89303ba8883ad039896edb101f4f48eb778c880f543a789d125f287cd57000809b60105a6c3f504000509b60192fcad78bd872894ad218e81188c9b0f000701a401d3a702000501a40142e12183200dad07001a01a401c3010006089501b92bc909860788f8b0c289039bab8ab5a701f6e6d386b10181a3bde4ef3ae1cad0e123a0f9ca870be0a8c3ad0ab7c082ab31000701a70195abb903000701a70194de8103000901a701a489ad03000a01a70181ab019480b90188d4ad5bdbbf28b8b918a1ef13000701a701d6cb02000601a7019d21831e0db906001a01a701b5010100000eb302000dbb2bcb09860789fefed5ab039be8a2a6e501f78bae97a30181b6db9ebd3aeaa9bcb323a698f1850be288a5d70ab986d6b13b000601da01bdd7c7bb04000601da01b0aef89304000901da01a7d7d703000901da01bcc3b1019496bb0188e8d75bdbbf28bebb18a5bd14000701da01d79102000501da0143a721831e0dbb07001a01da01b2010200000103020104030119187e080703111e06070705011400000011030511192e0302021306100806020b010201021432000a06d2010dc52bd50986078fa085b5d5039e9a99de9b01f8c2f5ebdd018296eebec33b9683d6cd23c0b5b3fb0beae791a90ac0e7facf32000601ab01c0a2d3c504000601ab01b1b1faed04000901ab01b9dfa903000901ab01bf8dcf019584c50189cea95bdbbf28dcc518b7c314000701ab01d9ef02000b01ab01c501001a01ab01a701010000010700810e9f02000dcd2bdd09860793babe82dd03a08ef9a49301f9d5e2afa50182e3e4a4fb3bb8ff859523d5b2cff30bf1e69ad10ac782cae73f000601a701c2abc3cd04000701a7019ae3b503000901a701c898d103000901a701c195e70195dccd018a9fd15bdbbf28f4cd18c5fb14000701a701c0ed02000b01a701cd01001a01a7019e010200000e9902000dd32be309860796cea8bcc303a1c6c0f8cd01fac3f3e1fb01839dbcd1e53bd39bc88b23e590c4ed0bf785c1cf0acbd6c6f93b0006019e01c3f297d3040006019e01b2e9b1eb040009019e01d383cf030009019e01c2dbf901969ed3018adccf5bdbbf2986d318d0e5140007019e01c2b3020009019e011e0dd303001a019e019801020000000dd92be9098603a2fe88cd8701fbb28594d10183d794fecf3bedb88b8123f4eeb9e70bfca4e8cd0ad0aac38b07f1ca90bf03c5b8ebd902d0c3b09501b3b880a15be3ea9d3089d08318ddeecd0d8ea1bb068f989303c4a28b0196e0d9018b99cd5bdbbf2998d918dbcf6f0007019e01c3f902000b019e01d901001a019e019101010000000ddf2bef098603a4b5d0a1c101fca096c7a7018490edabb93c87d4cdf72484ccaee10c81c48fcb0ad4febf9d09ecaea6e103c6ffbfdf03a48fb7cb01fc89a1ad7c8bbff743a789d12481a9ab12adc8b909cedce704afb5e902cfd3bf0197a2df5bdbbf29aadf18e6b90d8d8906cfcd03c5bf01e795798b378521831d0ddf0b810a950983038101e701a5694d372321150f0b07050301130e8b010100000df9021111070920100f010506010102020e050df7020301ba00330101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block60 (.nil))
      26 2210 0xcab2abb098620b7af93938713bae98bbed108ec98bfb3df06bea383ea9b02f9b2eabbf501e2b88cd79376ce92eacd35f4fcf6a320accafa950ae498fe8709c9a7b38108ebb1d2950398b7e6ab02f990c68701f587f0cd58000601b901b6c19b2590dae114c986930ae39bcd05a6fad713000501b90187e5ab6ff195258dab218e8116a1cd0f000701b901afe102000601b901d72183220cab06001a01b901f901010000000caf2abf098620c1f1a0d3db13c190e0b29d08ef87cedcd306c0b0a090df02faad9a9ef101e381c2f8f776f4cddde93686bacdc720b789c8910ae7d8c2db09ccb4db8d08eea0c0910399bc9eaf02fa8aeadb01f5d7abe95d000501b6014bcefbdf259cdfed14cfdbf70ae6dae905a8d6eb14000501b6018891af6ff1952599af218e8116a8e90f000701b601b0ed02000501b6013deb2183220caf07001a01b601f30100050af801dd02000cbd2acd098613d79bc9c6e708f98cc4abe906c7dec397cd02fdd9c1b9a301e582c0ef9577fb9bf18b36c3d2bf8520dbe4d9830af3f6f38109d7a3a7b708f8a4c183039d8be2bd02fdb6eb8101f7edbb8b54000601b601a4c8cd25c6f1d707000901b601aed9b103000601b601abbd70cab725c3bd218e8116c28b0e000701b601b4d702000601b601b12183210cbd06001a01b601dc0100050af801d702000cc12ad1098613ddc39ebab308fbfbd3d4dd06c9ebdfbe9102fed3f19c9f01e5cbf790f978a1d6e4a736d59096a920e6a3a6ff0af7b6b7d509dab0cfc308fb93aeff039e909ac102feb18fd501f8bcf6a754000506d9014cbd839125d2f6e308000901cf01b0b5c503000501cf0189d7c170eec325cfc1218e8116c9a70f000701cf01b5e302000601cf01c52183210cc106001a01cf01d6010200001f05081015020d0c0f040431040d0202030112180008058901cd02000cc72ad7098613e6fedde7e50980a2aad28b06ccffc9f7f703808bb8f0d901e6ba88c3cf78dbaf919136efacd99f20f6819bf90afcd5ded309df84cbd508ffb9d3f9039fd6eec702ffe8c6d301f9b48f9171aefb9f58000501e001e4feb503000901e001b2ffe303000601e00199c771a4d525e1c7218e8116d4910e000801e001b501000601e001e32183210cc706001a01e001cc010200002f181d06070202010119180c01080301100000000501180e0802031516171a0102140102102a000b01de01c92ad9098613ea92c8a1cb0981d9f2a6c506ce86988b990380c8d0e29701e6dee3d4c178eecccadf36f88bc4f120fba0c2f70afeb5c0fd09e0cb9fdb0980f18af703a0998ac90380a5d8fd01f9dbecdf71c182f154000501de01eb80fb03000901de01b3eded03000601de01afc971b6db25e7c9218e8116d7df0e000701de01b7fb02000501de013eed2183210cc907001a01de01c901010000160b0219120a2b1911070d05030101021000000010030227070509071308053018010e28000a0a90010ccd2add098613f0ba9d95970984c981cfb906d093b4b1dd0381c380c59301e7a899f6a5799587bdfb3789c99c952185df90f30b81f585d109e3d8c7e70983dff8f303a19dc2cd03819ffdd101faaba7fb71e5929543a789d125f786875d000901cc01b5ca8103000501cc018adbcd71dae725f3cd218e8116defb0f000701cc01b98702000601cc01812183210ccd06001a01cc01c3010100000e1653011811020a0703010304020e14000708c6010fbb02000cd32ae3098613f9f5dcc2c90988efd8cce706d3a79eebc30382fac899cd01e896aba8fb79cedfeae537a3e5df8b2195bd85ed0b8794accf09e8acc3f90988869ded03a2e496d30382d7b4cf01fba2c0e555000a01b301898dd903000901b301b8949f03000601b3019dd37290f92685d3218e8116e9e50e000701b301bad902000601b3019f2183210cd306001a01b301ba010005078b010cd52ae5098613fd89c6fcaf098aa7a0a1a106d4adecfee50383b7e08b8b01e8bb86b9ed79e1fda4b337acc4cadd219adcaceb0b88f48ef909e9f397ff0989bdd4eb03a3a6b2d5038394c6f901fbca9eb351000a01b6018f909f03000901b601b982a903000601b601b3d572a2ff268bd5218e8116edb30e000701b601bb9f02000601b601a92183210cd506001a01b601b7010100000faf02000cdb2aeb09861486c586a9e1098ecdf79ecf06d7c1d7b8cb0384efa7dfc501e9a997ecc37a9bd5d19d37c6e18dd321aabaa1e50b8e93b5f709eec79491098de3f9e503a4ed86db0384cbfdf701fcc1b79d5a000a01b601a197f103000901b601bbccc703000501b6018bf5db72d991269ddb218e8116f89d0f000701b601bcf102000601b601c72183210cdb06001a01b601ae01000501b601a102000ce52af509861496a89acadf0995e3ddc4f106dce2de98f50387a19f96fb01eae0dfc0fd7afbe8f1a337f2bba7ed21c4d6e4db0b96f2a1c909f6a8b8af0994f98cdb03a7b892e50386fdd9c901fe888ba354000a01b601bfa4cf03000901b601bff2f903000501b6018ce3e573b3af26bbe5218e81178aa30f000701b601bfcf02000501b6013ff92183210ce507001a01b601a0010200000f8502000cf92b89098614b5eec38cdb09a48faa91b506e7a4ebd9c9038c858e85e701edcfeee9f17cbc8fb1af38c9efdca121f98feac70ba8aff8ed0a85eb80eb09a3a3b2c703acceaaf9038be190ed028195b3af5a000901b60126fbbe8b04000901b601c8bfdd03000501b6018ebff974e7eb26f7f9218e8117aeaf0f000701b601c58b02000601b601dd2183210cf906001901b6010f84010200000efd02000cff2b8f098614bfaa82ba8d09a8b6818ee306eab8d693af038dbcd5daa101eebe809cc77cf5e7de9938e48c9f972288eddfc10badcf9feb0a8abefcfd09a7c9d7c103ae94feff038d98c7eb02828ccc9901909cf08943a789d1278dc5dd12adc8b909cedce705cb89fb02cfd3bf018f81ff759dfd2789ff218e8117b9990d8d8906cfcd03c6dd01e795798b40fb2183210cff0b810a950983038101e701a5694d372321150f0b07050301130efc010201ba00310101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block61 (.nil))
      25 2165 0x11a702000bd129e109861ecadfe3a4a512acecd595e308abd4a6dbad068ef9c787a102e3f1b7c98f01d5c487df896fece5ca9732ebd18ab91ec0ca9fef0a95c3b5a50983bbecf308aaf3a7ef038193f9d102e3d18da501e78bfc975b000601d001909ca12381e89313b2fc890a94cd970580a19502e2daef018086d16ff19522fed1218e8114ff9727000701d001979302000601d001951ebf220bd106001a01d001a60102000013011816012d03010e04330411000804d401119f02000bd529e509861ed5a1f0e4f912b394aa89af08aec3b684a1069186e3ade502e4ebe7ac8b01d68dbe80ed7093a0bdb332fd8ee1dd1ecb88edeb0a9982f9f90986c994ff08ade295eb038298b1d502e4cbb1f901e7dbb7b35b000601b901a8d6e5238ded9f13b9d1ed0a988cb30581fda902e3d4eb0180b2d56ff195238ad5218e811586b327000701b901989f02000601b901a91ebf220bd506001a01b9019e01000506a5010bdb29eb09861ee5858585f712bccfe9b6e108b2ea8d81cf06949acde7cb02e6a3af80c501d6fbcfb3c370ccf8ea9d3397aba4d31edae6e2e50a9ea2a0f7098b9d919108b288bae50383df85db02e682e8f701e8d2d09d57000501b90147cdaecb239ff4f113c3d2c30a9dab9d0584c7c714000501b90180f4db6ff195239cdb218e8115919d0f000701b90199f102000501b9013ac71ebf220bdb07001901b90111910200050e8b010be729f709861f84cbadc7f312cfc6e891c508bbb7bafcab069ac2a2db9702e992bea9b901d8d7f298ef71c0a9c3f133cbe4aabf1efaa2ccd90aa8e0eef30994c589b508bad584d90386ecade702e8f1d6f301eac181f157000601e10196de9723c4849513d7d3ef0aa7e8f10589dc8313000501e10181f8e76ff19523c0e7218e8115a6f10f000701e1019d9502000601e101831ebf220be706001a01e101f7010103000509c701091b092a041d110d070b0a000501e1011405311b01081612170118010c0d000a06aa010bf32a8309861fa491d689ef12e2bde6eca908c484e8f78706a0e9f7cee302ec81cdd2ad01dab494fe9b72b3da9dc534809db0ab1f99deb6cd0ab39fbcef099ded81d908c3a1cecd0389f9d5f302ebe0c4ef01ecafb3c557000501d20148e08de323e893b913ebd59b0ab2a6c5058ef0bf14000501d20182fcf36ff19523e4f3218e8115bcc50f000701d201a0b902000601d201bf1ebf220bf306001a01d201df01010000180e081a060f0318180a05070212000a07e601d102000bfb2a8b09861fb995f18b9712ef8d90d3c108c9e387c8ef06a584b09beb02edf6ad98a501dbc781c1e37380d083fd34a398def31faedbd2c50aba9ec69709a487d1f108c8ffaac5038c82c5fb02edd58e9701edcea9fd5a000601b9019182eb24809dd113f980e30ab9a4fd0592a8e713000501b90183d4fb6ff19523fcfb218e8115cafd0f000701b901a2d102000501b9013be72183220bfb07001a01b901d001000607e601872a9709861fd8dc99cd931382848faea508d2b0b5c3cb06abac858fb702f0e5bcc19901dda3a4a78f73f480ddd134d7d1e4df1fce97bcb90ac4dd949309adafca9508d1cbf4b9038f8fee8702f0c3fc9301efbcdbd156000601bc01dab2b724a4acf5148d828f0ac3e2d10597bda313000501bc0184d9876ff19524a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001a01bc01b9010005039f01af02000c8d2a9d09861fe8bfadee91138bbfcedbd708d6d78cc0f906aebfefc99d02f29d8495d301de91b5d9e574add98abb34f1eea7d51fddf5b1b30ac9fcbb9109b283c6a708d5f299b30390d6c28d02f1fbb39101f0b3f4bb5a000501e30149ff8a9d24b6b4c7149782e50ac981bb059a87c114000601e3019b8d6ff19524b38d218e8115ebbb0e000701e301a7c702000601e301c12183220c8d06001a01e301ae010200000f04030106560301012805021012000512010c16021818541a0a05100324030a0e0f000a0687010c912aa109861ff381bbaee51391e7a3cfa308d9c69be9ed06b0cd8befe102f397b3f8cf01dedaebfbc974d493fdd73583abfef91fe8b3ffaf0acdbbffe509b590eeb308d8e187af0391dafa9102f2f5d7e501f183afd757000601bc0197c4e124c2b9d3149dd8c90accc0d7059be3d513000501bc0185c7916ff19524bf91218e8115f2d70f000701bc01a8d302000601bc01d52183220c9106001a01bc01a701010000109d02000c972aa709862082e4cfcfe3139ba2e2fcd508ddecf2e79b06b3e0f6a9c702f4cefbcd8901dfc8fdae9f758decaac1359dc8c1ef1ff891f4a90ad2dba6e309b9e4eac508dd87aca90393a1ce9702f4ad8ee301f1fac8c160000601d201bc9cc724d4c1a514a7d99f0ad1dfc1059eadf313000601d20189976ff19524d197218e8115fdc10e000701d201aaa502000501d2013cf32183220c9707001a01d2019c010200001704032803050c0c0c0b072a18010e14000702fa01108f02000c9f2aaf09862097e8ead18b13a7f28ce3ed08e3cb91b98306b7fbaef6cf02f6c3db938101e0dbe9f1e775dae290f935c0c3f0b7208d8f90a10ad9dab08b09bfffbadd08e2e588a10395aabe9f02f6a1d88b01f399bef95b000501b9014aed91cf24eccbbd14b584e70ad8ddf905a1e69b14000501b90186e19f6ff19524e99f218e81168bf90f000701b901acbd02000601b9019b2183220c9f06001a01b9018e01020000000ca32ab3098620a2aaf891df13ae99e1d7b908e6baa0e1f706ba88cb9d9302f7be8af5fd01e1a5a093cb76819d849535d281c7db2097cdde9d0add99f4df09c38ce2e908e5d3f69d0396aef6a302f79bfcdf01f3e8fa9501909cf0894b85cc9324f8d0c914bbdacb0adc9d9505a3c2af02cfd3bf01878da36ff19524f5a3218e811693950d8d8906cfcd03adc901e795798b3daf2183220ca30b810a950983038101e701a5694d372321150f0b07050301131087010101bc002f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,2,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xfb10200050601a3020100000f870700050601ff0100050601f90100050601f70100054d01d9020d072c0c0906016a0d31060e04010e050ed71400056e01d302660d35060f0314030114041114070401101300051601d102250c072101020203290a090902020e1100052701c50100050601b70100050601b50100053401a9020202021901901104020d310b010c050200000ea10206020433186c09031e05230101010e050e9f020300000e992f0005060193020100000e8d020100000dfb02010f00430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block63 (.nil))
      36 264 0x10fb0200053101e3022906010e0a151b11072e020d0107031100073701d3020b2f0c5a15030803080510d10e00054101bb0100050601b10100051e01a902210311051909260101181506130101011005020000109f0201000010910202021b18180c0517201103050c05108f0203000010893600050601fd0100050601f50100050601df0100050601d9020100000fcf02180122240311062e030207030802010210050fcd1c00055301cb020d0718170112060b0b01012906010705010405010101161900051a01c502050218070b060b0d11041b160f010306010112050200000fbd02080401011930070c310301090305040410050fbb020300000fb902013800450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block64 (.nil))
      30 141 0x12cd0200050601c30100050601bd0100051c01b3020e16170c121a022c1401040102040e0502000012a317000506018d0201000012830700050601ff0100050601ef0100050601d30100050601bb0100050601b70100050601ad0100050601a90201000011a1021d05010124051c18020129040f02080101011205119f02030000119302012600390101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1409,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xfb10200050601a3020100000f870700050601ff0100050601f90100050601f70100054f01d9020a040106101c040c080c094803010e050ed71400057401d302070202020203180c0c0c0c581c041f1a0e02121500051601d1021329092d030201011623080403011000062901c50100050601b70100050601b50100053801a9020204040310160182181107180907090e050200000ea102341005300101011818020a010404020210050e9f020300000e9b330005060193020100000e8d020100000dfb02010f00430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1409,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block66 (.nil))
      36 262 0x10fb0200053701e3020d040106180b0b0217193905030202020101121500053f01d302070103031701112e450902020c0510d11200054901bb0100050601b10100052201a9021c100818180d0202060118110706030404020204160005018501109f020100001091021104050207071e043018180b050601021005108f0203000010892300050601fd0100050601f50100050601df0100050601d9020100000fcf02021701a901090b0621030d0a050fcd1700054501cd02140d2f110711171b070c03010c0f00051c01c70207040204061915020117017502010c1212090e0214050200000fbd021706250e2f171d0e02060a050fbb020300000fbb02013400450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block67 (.nil))
      30 181 0x12cf020920102906011107170b050107020e0512cd0203000012c31b00050601bd0100051c01b30215050210011608260440010b02020e0502000012a317000506018d0201000012830700050601ff0100050601ef0100050601d30100050601bb0100050601b70100051f01af021901020f0916190e0404103504030e0511ad1400052501a90201000011a1020e04071814030118130201011d0d0403130202021405119f02030000119302012800390101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block68 (.cons rankEight1155Head1301component_02Block65 (.cons rankEight1155Head1301component_02Block62 (.nil))))
      27 2283 0x107008112cb02000b8f299f09861d9d9d84b9bb11c4de9ca2bd0cc3b181f48707fcaae9f8b305ec9fb48bbf02d48ea3a89101cc88c8b1d76af299dd8930cb97aaa71d93c199b109dbeb88bb08d0a097ad07fbce91b102f08add8f02d3efb0bb01dceceb890191d4a78749cef98321bb948d1489f2bb0ac291a50696fc9d02ef90ad7ab08f70ffbb64a8ad21b88f218e81148889098fa7068ed103858d019d000601c101cb1ebf240b8f06001a01c101ca01000609a7019329a309861da7df91fa8f11cb85f196890cc7f1f5b4ab07ff99f9a1a705eeacd0b28302d588d38b8d01ccd1fed3bb6b98d4d0a530dcd581cb1d9dffe7ad09dfaacd8f08d3adbfb907febcffad02f18f959302d4e9d58f01ddbca6a5019288dbab49e9b7b721c7999914918f8f0ac5f5d1069998e902f094b97adc9371a88f64ccb921c493218e81148fa50992cb018e000501c4019901000601c401df1ebf240b9306001a01c401bf01000504f201bb02000b9529a509861dad8098dab911ce99dbcfef0cca92af94bd0880d1c0f5e105efb39ec5a502d5c5eafccb01ccf6d9e4ad6babf289f330e5b3ed9d1da39f8eab09e18aafb908d4f493bf07fff4b6ab02f1d1b19502d5a6e7b901dde483f30192a2f5bd49f6d6d121cd9bdf1494ddb90ac7e7e7069aa78f02f0d6bf7af29571bcb964debf21ca95218e811492f309949d068ed10386df0198000601ed01e91ebf240b9506001a01ed01ba0102000017010e071b0e0a0f04051404180d0a02100000001a0106020d030913051303560c010e28000a0edc010b9929a909861db7c2a69b8d11d4c1b0c3bb0cced3a2d4e10883c0d09ed505f1c0baebe902d6c09adfc701cdc09086916bd2acfd8f30f6f1c4c11daddddca709e4c9f48d08d881bbcb0882e3a4a702f2d5e99902d6a18c8d01deb3bf8f0192d7a9e14a91958521d9a0eb149bfa8d0acbcc93069cc3db02f1dacb7b9e9971e58d6582cb21d699218e81149a8f0997c1068ed10387eb0195000501c10137fd1ebf240b9907001a01c101af0100050d94010b9f29af09861dc7a5babc8b11ddfceff0ed0cd5b4cff5970887e7a79c8305f4d4a5a5cf02d7f7e2b48101ceaea1b8e76c8c85a9f931918e87b71dbdbbd1a109e9e99b8b08dcd5b7dd088789c9a102f49cbd9f02d7d8c38b01dfaad7f90193a5f8974ab8f2d321eba8bd14a6e58b0ad1a2d5069feecd02f3a0dd7be09f72a28b65b8dd21e89f218e8114a4f9099cb7068ed10389bd01d5b96fe7389b1ebf240b9f01a1001a01ba019f01010000128b02000ba729b709861ddca9d5bdb311eacc99d885088dc5c5edeb05f8eeddf2d702d9ecc1f9f901cfc18dfcaf6cd8fb90b131b489b5ff1dd2b8ed9909f0e8a4b308e2f087f5088ce7a59902f6a5ada702d9cd8cb301e0c9ceb1668a97ff458fb5d72283b2d512ecf7af09eff5b104ee99c302d8da997cb8a76ff1952280a7218e8114b3b1018b000701ba018bd502000601ba01c31ebf220ba706001a01ba018a01020000128102000bab29bb09861de6ebe2fe8711f0f3eecbd10890b4d596df05fafbfa999b02dae6f1dcf501d08ac49e936cffb683cd31c5c78da31ddcf7bb9509f4a7e98708e5fdb081088fd6939502f7a9e5ab02dac7b18701e19989cd66aea7a345a7f09b228fb7e112f3cd9309f3b4cd04eff5d702d9d4957ce4ab6ff195228cab218e8114bacd018b000701b7018ce102000601b701d71ebf220bab06001901b701128002000602f501ad29bd09861dec8ce9deb111f487d985b70891ec9ceb9905fc82c8acbd02dba489ceb301d0af9faf856d92d3bd9b31cea5f8f51de296e29309f687cbb108e7c4848708918dca9302f7ec81ad02db84c3b101e1c0e79b66c0aef545b48dbd2295baa712f6f88509f5949b04f0e3e102da91937cfaad6ff1952292ad218e8114be9b0181000701be018da702000601be01e11ebf220bad06001a01be01fb010103000605ec0111ed02000bb329c309861dfbeffdffaf11fdc398b2e9089692f3e8c705ff96b2e6a302dcdbd1a2ed01d19db0e1db6dccabea8531e8c2bbeb1df1f4d78d09fba6f2af08ec9880990895b3ef8d02f9b2d5b302dcbbfaaf01e2b8808566f6c5eb45d8e5a322a7c1f91380f8db09fab38504f3adff02dbc88d7dbcb36ff19522a4b3218e8114c9850186000701b8018ef902000501b80138ff1ebf220bb307001a01b801ec01020000000bbf29cf09861e9bb6a6c1ab1290ba978dcd089ee0a1e3a30685be87d9ef02dfcae0cbe101d2f9d3c7876ebfdcc3d9329cfbc1d71e91b0c1810a85e5c0ab08f5bff8bd089e80b98102fcbffdbf02dfaae8ab01e4a6b1d95d000601bb01a294ef22cbd19d1394fa870a84f0d904f8c2bb02deb6817ec0bf6ff19522c8bf218e8114ded926000701bb01929d02000601bb01bb1ebf220bbf06001a01bb01cf0101000011b902000bc929d909861eb5dbc8a2fd12a09dabaecb08a5f68889c5068adf8eba9902e1fcd8839701d4b19b9bc16f9fefe3df32c8d5dbf11eabcd83f70a8ec4abfd08fda19cdb08a595cbf702ff8b89c902e1dcc3fd01e5ed85df60000601bb01dfa79922e9ddfb13a5d0c10a8dcedf04fce8ed02e0e6f77faec96ff19522e6c9218e8114f0df26000701bb0194fb01e7956fe739ed1ebf220bc90e001a01bb01b80102000011b502000bcb29db09861ebafccf83a712a3b195e8b108a7adcfddff068be5dccdbb02e2b9eff4d501d4d5f6acb36fb38d9dad32d1b4c7c31eb0ecaaf50a90a48ea708fee7f0e108a6cd82f502ffcda5cb02e299d6a701e694e3ad60000501bc0146ebc4bb22efe0c113a8fbb30a8faead04fdd6f702e1a3f57fc4cb6ff19522eccb218e8114f4ad27000701bc0195c102000501bc0139f71ebf220bcb07001a01bc01b40102000001070081000bcf29df09861ec5bedcc3fb12a9d8eadbfd08aa9cdf86f3068df2f8f3ff02e3b49fd7d101d59facce976fd9c890c932e2f29ee71ebbaaf8f10a93e3d2fb0981f598ed08a9bbf0f10380d1ddcf02e393fafb01e6e49ec901909cf0894783feff22fbe5cd13afd1970a92edc904ffb38b02e29df17ff0cf6ff19522f8cf218e8114fbc90d8d8906cfcd0396cd01e795798b3a8b1ebf220bcf0b810a950983038101e701a5694d372321150f0b070503011311ab010101bf00330101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1953 0xee902000d9d2ba3098609b5a8cecfef06f3f38efeeb0391e2efc5a501f1888fdce37ea2ddc8fd39b2d989f322b8829fc50bbdabb5970a98b9aaf109bd8990a303b2e8b8fb0394addae10284f1eefd76cb83f353000501ac01a2c6db03000901ac01a096e503000601ac01c7fb77acd727e49d20eff717efab0e000701ac01cef702000601ac019120e5200d9d06001a01ac01e801000608d201a12ba7098609b89590b7db06f5feb6dc870392dcb092c901f1d183a4df7ec8f5c48139c486f0af22c2b7a9e90bc0e7e3a30a9bc3ea8509bff7fe9f03b3ebf8d70395a7ffb50285c0e28176eef2af4e000501d801ade9b703000901d801a1e28903000501d80190f3d777d0e327f0a120eff717f6c70f000801d8018301000601d801a520e5200da106001a01d801e30101000043050f1524140130030f020501020e0000002f1801300a0801020101012c040810011028000b0cb501a32ba9098609b9cbb1abd106f7848acad503939990b99b01f1f5bd88dd7edc81c1c339ccdde3cd22c7d1eefb0bc2c5faa90a9d8989cf09c1afb59d03b4add8c50395e591df0285e89bc37780e9cd4e000501c901b3bae503000901c901a2c7db03000601c90189c577e2e927f6a320eff717fa950e000701c901d0c902000601c901af20e5200da306001a01c901e1010100001a0101011335010f02020201011504081019121800070aed010ed502000dad2bb3098609c0dad5ef9f06fca0adf3db0395c8f1fab501f3abddfcd37fbbbdb58d39f890a3e322e1d6c8d50bcb9cedc70aa4e3a7c109c8c4c89303b6f6b7eb039896edb101f4f48eb777dabde342e9f7a725cfd1cb5b000806d00105a6c3f504000506d00191f6eb78bd872894ad20eff7188c9b0f000701ad01d3a702000501ad0142e120e5200dad07001a01ad01d401000502de01c702000db92bbf098609c9a09ba6e30782c2a58baf0398b5b3e2a101f586b8d4c70180ae85a6993aac99d7972380f5e7c10bd5d1f7eb0aae82e4fd3b000701b10180f6ff03000701b10194de8103000901b1018e81eb03000901b101b8edfd0192f9ff0188d4ad5bdbbf28b8b918a1ef14000701b101d6cb02000501b101439d20e51f0db907001a01b101c601020000010700810ec502000dbb2bc1098609cad6bc9ad90783c7f8f9fd0398f29488f301f5aaf2b8c50180c191a3db3ab4f0cab5238690acd30bd7b08ef10aafc884c745000601a701bac2d6ed04000601a701b0aef89304000901a70191ccf103000901a701b9afc701938fed0188e8d75bdbbf28bebb18a5bd14000701a701d701000a07fa011f0dbb03001a01a701c4010005059601b902000dc52bcb09860788e49ca383039ba1f5ca8d01f6e193acbb0181a0cd97a53ae0a38acb23a09586ad0be087828f0ab7a2a2b935000601a401bd8bb69304000601a401b1b1faed04000901a401a3c48f03000901a401bbf7b90193fd930189cea95bdbbf28dcc518b7c314000701a401bee502000b01a401c501001a01a401b801020000000dcd2bd30986078cfaebddbb039d94f6e4d501f7f2fabcb30181ecfd8dad3b82fed7c323b4ff9af50be6ffdea70abdb7a0e107eab4fdc903bf92b5cb02ce91d4c301b29ae3b55b90b9fb2fddf9e518b1f0a70d82aced0689d0d503bdfde10194d4cb018a6a000506c10128f4cd18c5fb06000701a401c0ed02000b01a401cd01001a01a401af01000605af01d32bd9098607908be7a9a5039ecb97d8cb01f8e0a7e8ad0182a6a185f33b9d83b19d23c4ceeaab0bec9aa3b90ac286ffbf09e3e1dced03c0d7d59503a1a0c9cf01faad92c97aaf979d49000501a701e1f0af03001201a70196955bdbbf2986d318d0e50b000701a701c2b302000b01a701d301001a01a701a9010100000ea302000dd92bdf098607939ce2f58f03a081b8ccc101f9cdd594a70182dfc4feb93bb7888af723d49eb9e10bf1b4e8cb0ac6d6de9d09e88881e703c29cf4df03a2d880cd01fb9b99fb7ae4fcf742e9f7a723f1cced5b001101a10195d7df5bdbbf2998d918dbcf0c000701a101c3f902000901a1011e0dd903001a01a101a2010200000e9d02000ddf2be5098603a1b7d9c0b701fabb82c0a1018398e8f6ff3bd18ce4d123e3ee89970bf6cfaddd0acba6bcfb09ecaea6e103c3e294a903a48fb7cb01fc89a1ad7b9ae2d14d000501c30181a9ab03001101c3019699a95bdbbf29aadf18e6b90c000701c301c5bf02000901c3011d0ddf03001a01c3019c010200000216011c18120506131717010112000513010e011606100701018f1918050c07010e10000a02c7010df12bf7098601fd838ac48f0184c4d4e0d13c9f9af1df2492dcf7b90c869efd930ad995d99509f9a195cf03c8b1f38703a8b5dcc501fed3b7c37cbc93df3e0005019201b0bee503001101920197de875bdbbf29e0f11986f70c0007019201ca910200090192011c0df103001a0192018901010000000df72bfd09860184fdf8d9973cb99fcbb924a2acc6ef0c8bb9c2a50adde5b7f309fdc7bac903c9f792d103a9ed93c301ffc1bef57cf1f9b942e9f7a724c09ba3129cf1ff09c5fee104abb9cf02cda2c901989fd15bdbbf29f2f71991e10d8d8906c9cb03cbd701e5c3789d36d320e51b0df70af70a950983038101e701a5694d372321150f0b07050301130e83010100000dff0201110d07044014010201101907010e050201ab00350101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block70 (.nil))
      27 2336 0x108902000caf2ab5098620a4acb4a8cd13afb49fb1fb08e780bce89506babc8abba902f7d5bef88701e1b3a5e1d17688cad1cf35d5adc8812099cec4e70addefc1cd09c3d8e28b08eea0c0910396c8a0d902fa8aeadb01f3f893cf6ef0e6815f000513a801faf7ab03000901b801a3ecbd03000501b8018795d96fcc8d2599af20eff716a8e90f000701b801b0ed02000501b8013deb20e5220caf07001901b80110880200060dd601bd2ac3098620c8f2abc7f713c5ab80c4e108f0fca393cf06c1e3d5c1cb02fafee186c501e3b2ba9dc3778e9ec09d36928deed320be88a8e50aea82e2f709cebdbf9108f8a4c183039a94bfdb02fdb6eb8101f68ca69d6feea8d35a000501c901a4e2f103000901c901a9e9c703000601c901aedb70cab725c3bd20eff716c28b0e000701c901b4d702000601c901b120e5220cbd06001a01c901f10101000004030e071a03187302031e2b0c120008069501eb02000cc12ac7098613cbccf7dcb508f3e8e4fbbb06c3eefd9ee702fbf8a1d3e901e3fbade5bf77b4b6bba136a3bbd58f20c8bdb3890aedbf918309d1c7fea508fb93aeff039b97ffb702feb18fd501f6db99a17092978f58000501dc01b0dd8503000901dc01abc49303000501dc0188dab770eec325cfc120eff716c9a70f000701dc01b5e302000601dc01c520e5210cc106001a01dc01ea0102000012262a010419050e050214030c00000005030101052a0114611703012f0d07061026000a1084010cc72acd098613d4ffeabff308f88bc7d79d06c6fff8ead102fdaec2c7df01e4e8db91b977eddab3e736bdc0aee920d88d82bf0af2d9d69509d697dd8308ffb9d3f9039cdd9f8102ffe8c6d301f7d1c5e770c7fce955000501b501c2d4a303000a01b5018c8502000601b5019c8171a4d525e1c720eff716d4910e000801b501b501000601b501e320e5210cc706001a01b501e1010100000fdf02000cc92acf098613d890e68bdd08f9c1e8cb9306c885ccd99f02fdeba2eeb101e58d94f5b77880e6b1a936c697a28720dda7c7d10af4b7ed9b09d7dcfccd0980f18af7039d9efeef0380a5d8fd01f7f8ffa970d9f4875e000501b501c8d1ad03000901b501aef9ab03000601b501b1ef71b6db25e7c920eff716d7df0e000701b501b7fb02000501b5013eed20e5210cc907001a01b501de010200000fd902000ccd2ad3098613deb2dda3b108fcaeaab2ff06ca90f4b6bb02fee4e3bbd501e5d688bdb378a6feacad36d7c588c320e7dcd1f50af7f49ba709dae7bbe10983dff8f3039ea2becb03819ffdd101f8c7f2ad70fde2c35e000501d001d4cbc103000901d001b0d3f703000501d00189ddcb71dae725f3cd20eff716defb0f000701d001b98702000601d0018120e5210ccd06001a01d001d80102000010020401062c181602181203030c0304050112180008038501cf02000cd32ad9098613e7e5d086ef0980d18d8ee106cda1f082a503809b84afcb01e6c3b5e9ad78e0a2a4f336f1c9e29d20f7aca1ab0afd8ee0b909dfb79abf0988869ded039fe7de950382d7b4cf01f9be9ef354000a01b701e6c2df03000901b701b39be903000601b7019f957290f92685d320eff716e9e50e000701b701bad902000601b7019f20e5210cd306001a01b701ce010008038501000cd52adb098613eaf6cbd2d9098287ae82d706cea7c3f0f30380d7e4d69d01e6e7efcdab78f3aea2b536faa0d5bb20fcc6e6bd0afeecf7bf09e0fcba890989bdd4eb03a0a9be83038394c6f901f9e5d8b552000a01ce01ecbfe903000901ce01b4898f03000601ce01b58372a2ff268bd520eff716edb30e000701ce01bb9f02000601ce01a920e5210cd506001a01ce01cb010100000304021911060d2101011917100405011016000708c7010fc302000cdb2ae1098613f4a9beb6970986aa90deb906d1b8bfbcdd03828e85ca9301e7d59cf9a579acd29afb3794a5af95218c96b5f30b8487bcd109e5cc98e7098de3f9e503a1eeddcd0384cbfdf701fadc84fb55000901ba0125feb78704000901ba01b6d18103000501ba018af6cd72d991269ddb20eff716f89d0f000701ba01bcf102000601ba01c720e5210cdb06001a01ba01c2010203000704a001b502000ce52aeb09861483fea8b1a9098db9b5a28706d6d4e2e5e30384bde78bad01e98bbded9b7a8c8e8ec537bfd7efab21a69b8fcd0b8cdeafef09eda6b6d90994f98cdb03a4b7bcf30386fdd9c901fca1a4c554000a01b3019ca8b903000901b301baf3bf03000501b3018be3f373b3af26bbe520eff7178aa30f000701b301bfcf02000501b3013ff920e5210ce507001a01b301b401000504a0010cf92aff098614a3a7fca7cd099bd7fea9a306e18da9b7ef03899daa8de101ebf7ffd5877bcb85f5d93896bcefd721daa4c3810b9e8c96ab09fcdaf2bd09a3a3b2c703a9c8fbbf038be190ed01ffabe3d951000a01b301d88b9d03000901b301c3b8bb03000501b3018dbebf74e7eb26f7f920eff717aeaf0f000701b301c58b02000601b301dd20e5210cf906001a01b30197010005049f010cff2b85098614acdaef8b8b099ffae1858506e49ea583d9038ad3cb81d701ece5ad81817c84a9ee9f38b0c1c9b121e9f492b70ba3a6dbbd0a81aad19b09a7c9d7c103ab8e9b89038d98c7eb0280a2909f51000a01ba01ea82bb03000901ba01c680ad03000601ba018089759dfd2789ff20eff717b9990e000701ba01c6dd02000501ba0140fb20e5210cff07001a01ba018f01010000010700810f8b02000d832b89098614b2fce6a2df09a2e7a2ecf106e6a9cce0f5038bcd8bcefb01edaea0c8fd7caac1e9a338c1efafed21f4a99cdb0ba6e389c90a84b590af09aab8c5bd03ac91dae5038e92ecbf0280f183a3018f99edaf42e9f7a726f5fccf6b000901b201c7daf903000601b201abe575c28927968320eff717c0b50e000701b201c7e902000601b2018f20e5210d8306001a01b2018a01020000000d852b8b098614b68de1eec909a49dc3e0e706e7afa0cfc3038c89ebf5cd01edd2daacfb7cbdcde6e538cac6a38b21f9c3e1ed0ba8c1a0cf0a85faaff909abeffcbb03acd3bad3038ecffee9028198bce574f3ed8b42e9f7a724def6b3129cf1ff09c5fee105c8c89f02cda2c9018ec1d375d48f279c8520eff717c4830d8d8906c9cb03c8af01e5c3789d419920e5210d850af70a950983038101e701a5694d372321150f0b07050301130f87010101b500330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block71 (.nil))
      32 2452 0x11c502000bcf29d509861ea9df94f6ad129985f2fa9b08a2d491abf50688acd0fe8902e0f1b0b9a701d3ddd0a2b16ef48bc8ef32b4e2ace11e9fd4ce870a8ac6efad08f9dcf6ab08a9bbf0f102fdf4a7b902e393fafb01e592caef5b000601e00183feff22dc83cb13afd1970a92edc904faee9d02cda2c97efcb96f8bc322f8cf20eff714fbc926000701e00196cd02000601e0018b1ebf220bcf06001a01e001050bfe0107050e0a15110914051815100106040f00051292010706251a18080a2004130a0b000a1284010bd129d709861eaefbb89fb3129c96eec68508a48ab29feb0689b2a4ecd702e1ae90dff901d4828a86af6f8797c6b132bdb99fff1ea4ef93990a8ca586b308fba295f508aaf3a7ef02feb687a702e3d18da501e5ba84b157000601b801909ca122e280d513b2fc890a94cd9704fbdbc313000501b80192a76f8bc322fed120eff714ff970e000701b801979302000601b801951ebf220bd106001a01b801bf01000601b801d529db09861eb9b3fef1bf12a2b8e5ddd908a6f6f487d7068bbdccc9f302e2a7d1ad9d01d4cafdceab6fadafc1b532cee786bb1eafa49dbd0a8fe1b4bf08feacd58908ade295eb02ffb9c78302e4cbb1f901e688f7b556000601b801a8d6e522edfae913b9d1ed0a988cb304fdb68f13000501b801be836f8bc3238ad520eff71586b30e000701b801989f02000601b801a91ebf220bd506001a01b801b701000510cc010bdb29e109861ec988e8ecd112abebd8c19708ab99d6e3b9068ecec895dd02e3ddf2a19301d5b8aafaa56fe6d3b9fb32e8ebe0951ebef3ecf30a94fbf9d10982fcb3e708b288bae50380fee6cd02e682e8f701e6ffa3fb57000501bb0147cdaecb22fff28713c3d2c30a9dab9d04fffe8102cda2c97fffcd6f8bc3239cdb20eff715919d27000701bc0199f102000501bc013ac71ebf220bdb07001a01bc01a901010000119102000be729ed09861ee8b2bce2f512bed1be889308b3df9c9afd0694f0bfadb102e6cab488ff01d79385d29970d99bab87339cf593c91ede938bdf0a9fb183f5098c9bf1a308bad584d9038489a5e102e8f1d6f301e8ebfd8760000601b90196de9723a3e0c313d7d3ef0aa7e8f105858de513000501b9018182e16f8bc323c0e720eff715a6f10f000701b9019d9502000601b9018320e5220be706001901b90111900200050abb010bf329f909861f87dc90d99912d1b7a3cf8f08bca4e1d2c1069b92b6c58502e9b6f5f0eb01d8ede0aa8d71cbe39c9333d0fec6fd1efdb2aacb0aa9e68e990995bbaedf08c3a1cecd038793e4f502ebe0c4ef01ead8d69357000501bd0148e08de323c7ceff13ebd59b0ab2a6c5058a9dc914000601bd0185f56f8bc323e4f320eff715bcc50e000701bd01a0b902000601bd01bf20e5220bf306001a01bd01f7010103000704b9010bfb2a8109861f9ccd9dfdb112ddfb91feb708c1fde5a299069fa985ffbd02eba9f78bb301d9ffc7ba85729893929b33f3da93f51f929cbf930ab0deeab1099bd0ad8708c8ffaac503899ae4ad02edd58e9701ebf6bc9b57000601c0019182eb23dfc3a713f980e30ab9a4fd058dd2e113000501c00182ddad6f8bc323fcfb20eff715cafd0f000701c001a2d102000501c0013be720e5220bfb07001a01c001e7010103000602fc0110d102000c872a8d09861fbbf6f1f3d512f0e0f7c5b308cac3aad9dd06a5cafd979102ee96b8f39f01dbdaa291f9738adb83a734a7e3c7a91fb1bbddff0abb93f4d509a4efeac308d1cbf4b9038ca5a3c102f0c3fc9301ede395a75b000601bc01dab2b72483b1e3148d828f0ac3e2d10592e2c513000501bc0183e0c16f8bc324a18720eff715e0d10f000701bc01a5f502000601bc01a320e5220c8706001a01bc01d001000504c901c502000c8d2a9309861fcbcbdbeee712fa93eaa8f108cee68db5bf06a8dbf8e2fb02efccd9e79501dcc7cfbdf373c3fefbed34c1e8a1831fc18badb50ac0aeb9e709a9bfc9a108d5f299b3038deac38b02f1fbb39101eed9c1ed5a000501bd0149ff8a9d2495a981149782e50ac981bb0595aab714000601bd01a28b6f8bc324b38d20eff715ebbb0e000701bd01a7c702000601bd01c120e5220c8d06001a01bd01c40102000001070081000c912a9709861fd684a2c0f31380b5e1c0c508d1d2cf9dab06aae7a0c09702f0c69ab4b901dd90c385ef73ea96f6f134d39687bf1fcbc0b7d90ac3eae7f309acca88b508d8e187af038eee82e702f2f5d7e501efa8b4f161000601d00197c4e124a1a395149dd8c90accc0d70597858313000501d00184cde76f8bc324bf9120eff715f2d70f000701d001a8d302000601d001d520e5220c9106001a01d001bd01010000261719050a040a1e0d06060d0c12000704db0110b302000c972a9d09861fe5d98cbc851389e8d4a48308d5f5b1f98d06adf89c8c8102f1fcbba8af01ddfdf0b1e974a3baefb734ed9ae1991fdb90878f0ac985ad8509b199e79308dd87aca90390b3a2b102f4ad8ee301f09ee1b75b000601bc01bc9cc724b39ab307000901bc0199ccf503000601bc018fb16f8bc324d19720eff715fdc10e000701bc01aaa502000501bc013cf320e5220c9707001a01bc01b20102000010a502000c9f2aa509861ffaca99e09d1396acc2d3ab08dbceb5c8e506b28eebc6b902f3efbcc2f701df8fd7c1e174efeae5bf358ff6ae911feffa9bd70acffe899d09b7aee5bb08e2e588a10392baa1e902f6a1d88b01f1bcc7bf60000501b9014aed91cf24cb8edb08000901b9019d828d03000501b90185e6e96f8bc324e99f20eff7168bf90f000701b901acbd02000601b9019b20e5220c9f06001a01b901a401020000000ca32aa90986208582e0b2a9139cceb9eaff08debaf7b0d106b49a93a3d502f4e8fd909b01dfd8cb89dd759682e0c335a1a494cd1ffaafa5fb0ad3bab7a909bab9a4cf08e5d3f69d0393bde1c502f79bfcdf01f28bbac3018f99edaf4b85cc9324d788ef6a000901e4019edcd903000601e40192c56f8bc324f5a320eff71693950e000701e401adc902000601e401af20e5220ca306001a01e4019d010100000c1c201813050c101301021303010e00000008010118180f090c080311200c0b01011028000a01bf010cab2ab109862099f3edd6c113a992a89aa708e493fb80a906b8b0e2de8d02f6dbfeaae301e0eab299d575e2b2d6cb35c3ffe1c5208f99bac30adab393c109c0cea2f708ebb1d2950395c4e0fd02f990c68701f3a9a0cb6eccf7c542e9f7a724eefd97129cf1ff09c5fee105a291f102cda2c90186e9fd6fa881258dab20eff716a1cd0d8d8906c9cb03afe101e5c3789d3dd720e5220cab0af70a950983038101e701a5694d372321150f0b0705030113108f010101b500370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 211 0xf99020005060191020100000f8d0222010d0c0f2a08020102012e0311050310050f8b020300000f892200050601eb0100050601e50100053701e302212304161702191305030c0101080e1100057201d7020805010111073b060401012d0411060210050ed51600052101c90100052101c702090414040f15031a1f15030b0802030110050ec5020300000ebb1c00050601b10100050601ab0100050601a501000506019d0100051e018b026b5509060205010a0c031b090407010110050200000e85020100000e8102012100430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block73 (.nil))
      36 263 0x10e90200051d01d3023e16180101051217021306010c0510d11200052301c70100050601bf0100051d01b502060b062b12021f1b181503010c0510b30203000010a718000506019f0201000010910219070f026c21031006021c0907050e05020000108b1d00050601f30100053701ed0217390a0202021908120c080d00067b01eb0100053f01e3021503180e181b0501230d010d0901010110050200000fe11900050601db0100052101d1020206020718305f0c0405040c0c1e050e10050fcf1600052301cd020100000fc502020602060118180a0707541f050c2404140112050fc3020300000fb70205131124074108010305050101010e050fb502033900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block74 (.nil))
      36 221 0x13930200050601eb0100050601df0100050601d90100051b01cf021f410202030604231b010a0512cd1000052b01bf0100050601a901000525019f021d01030101010e21010e1c0501181403011302041405129d02030000129902010000128b021008011305192605020201241902020202043900064801ed023e030105012e0217110107110724010103040301141700052c01d50100050601d10100050601c70100052001c302070a02030101082718190f1a06010c010b01120502000011b91b00050601ad0201000011930201000010f902010f00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1399,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 209 0xf9b020005060191020100000f8d021702041f181410011321130601020e050f8b020300000f892000050601eb0100050601e50100053301e302200d1c0e06020101140418090f010e1100057201d7022430100d041b1403040d07020c050ed51200052301c90100052301c7021916090b0d2c01031818040904030102010112050ec5020300000ebb1e00050601b10100050601ab0100050601a501000506019f01000520018b0219090c04180d18040501191107090705030112050200000e85020100000e8102012300430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1399,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block76 (.nil))
      36 304 0x10eb021d02230d150118031817011107010e0510e91500051b01d3020b07070705221a1601310b0902010101100510d11600052301c70100050601bf0100051d01b50201201011041b11040302080f0c0510b30203000010a718000506019f020100001091020f0b020612240c15032d03090b0201021005020000108b1f00050601f30100053501ed0202180821070b05051b1d0b0503010e050feb1400053d01e3020502180a39021b130e04040403010e050200000fe11700050601db020100000fd1021c0a0c170329020219021b0a02021600054d01cf0100051901cf02160624180c0a07071816010118010e050fcd1400051901c5020102010120285c08130c0d1407160e050fc3020300000fb7023d0b181816170102081011040e06070110050fb502033100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block77 (.nil))
      36 229 0x13950200050601eb0100050601df0100053a01db0222181602070a070a0b1b100d0005770112d90200051b01cf020101010d0b1816191603170308070503100512cd1600052701bf0100050601a901000521019f02010402040103011a46130748571b06011005129d02030000129902010000128b021907301e0703010403390903033000071601ed0208063030111d02020701060305010e1100052a01d50100050601d10100050601c70100051e01c3020e0e06121701480f0902050205080102100502000011b91900050601ad0201000011930201000010fb02010f00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block75 (.cons rankEight1155Head1301component_02Block72 (.nil)))
      26 2355 0x139102000b81298709861cde90b3b5c3119ef09eecf50ca8abccf2af07eb908e82fb05dfd08aa4a702ceb084d6a901c8d082e6ff698bb8a9e12fe2a59ecf1cd4c9c5c909c6edecc308bdd0a6e507f1ca90bf02e9f08cf702d0c3b09501d99087e101909cf08948b082cb20f2f5c513dec6c30aabb79d068f989302e8f7e578a7f76ff19563aa83218e8120eff713eee70983e9068ed10381a301d5b96fe737851ebf240b8101a5001901bd01139002000611b0018f299509861d82d6aad4ed11b4e6ffffdb0cb880b6edc107f58bf4aeb505e6f7d5aac902d1d9a6e4e701cacf97a2f16a918c98af309f85c5a11cf983a9c709d3818ded08c8b583eb07fbce91b102edbcabf902d3efb0bb01dba49aaf63d6a3a143fcd6bf219ce18b12c4f4d709dafa8904dfc4dd02d2feb179c0f96f8bc321b88f20eff71488890187000701c401858d02000601c401cb1ebf230b8f06001a01c401e7010103000701c401dd02000b93299909861d8d8ef1a6f911bb88f797af0cbcbd9ea2fd07f7f8b696a105e982fd87e502d2d2e7b28b01cb988aeaed6ab7a493b330b0b3abdd1d83b8b3eb09d6bdbbf908cbbfc2ff07febcffad02eebfebd502d4e9d58f01dbf38db363fa91dd4495918321a8db9f12cbcabb09deb9a504e19fa902d3f8ad79ecd56f8bc321c49320eff7148fa5018b000801c4019901000601c401df1ebf230b9306001a01c401dc010200000107008112d702000b95299b09861d92ab94cfff11be99f2e3990cbedbd1fddb07f9aed78a9705ea88d0f6b302d38fc7d8dd01cbbcc4ceeb6acab090f530b98a9efb1d88d2f8fd09d89bd2ff08cd84e2c907fff4b6ab02ef81cbc302d5a6e7b901dc9ac6f5648c88fb44a1aea521aed8a912cef5ad09e098f304e28ccf02d4b5ab7a82c36f8bc321ca9520eff71492f30195000701d50186df02000601d501e91ebf230b9506001a01d501d601000507dd010b310109020d17011812011d010d000c07f70199299f09861d9ce3dba28b11c4bbe9faed0cc398b9b39707fc9b98f28305ec93f8d3cf02d48988a68101cc85b896e76af0c88bf930cab885b71d938883a109dbd8818b08d08fa1dd0882e3a4a702f0858b9f02d6a18c8d01dce9b9f964aff7b744b9e8e921bad2bd12d5cb9109e3d88f04e3e79b02d5afa77aae9f6f8bc321d69920eff7149a8f0187000701bd0187eb02000501bd0137fd1ebf230b9907001a01bd01cb0100050cce010b9f29a509861dacb8c59d9d11cdeedcdeab0cc9f3d4c3b10880bdfbcde505efa4f49fb902d5bfa999f701ccf2e5c2e16ba9ec84bf30e4bcdf911da2d7d2d709e0f2c69d08d4df80bb088789c9a102f1caaae902d7d8c38b01dddfe6bf64e5dd9144dec0cf21ccc9db12dfcbe709e8f6f904e6af8d02d6e6a17aefe96f8bc321e89f20eff714a4f90188000701c00189bd02000601c0019b1ebf230b9f06001a01c001bb010005039101a702000ba729ad09861dc1a9d2c1b511dab2cb8dd30cd2eda3aea9088696ff9dbd05f3bbc3d9f102d7b2aab4bf01ce84ccd2d96bf69bfac7318798ac891db7c1e79f09e7eba2b508daf3fee3088ce7a59902f3d1aaa102d9cd8cb301defdccc765adba89458fb5d721e4be8312ecf7af09eff5b104e9e4a502d8da997bc7a16f8bc32280a720eff714b3b1018b000701d1018bd502000601d101c31ebf230ba706001a01d101a6010200000f0702010e2215030c0c0924150401021016000b03a301ab29b109861dcbe29993c111e0d4c2a5a7088983c185a905f5c6ebb78d02d8abeb81e301cecdc09ad56c9cb3f5cb3198c692c51dc1f6f1c309eba7d0c108ddfebdf7088fd6939502f4d4e9fd02dac7b18701dfccbfcb65d1a8c545a7f09b21f0b89712f3cd9309f3b4cd04ebbef102d9d4957bf2fd6f8bc3228cab20eff714bacd0181000701ba018ce102000601ba01d71ebf220bab06001a01ba019b01010000129702000bad29b309861dd0febcbcc711e3e5bdf191088ab9e1f99f05f6ccbfa5db02d8e8cba8b501cef1f9fed36cafbff38d31a19d85e31dc791b6d509ed85e7c708dfc3ddc108918dca9302f596c9eb02db84c3b101dff3f98d65e39fe345b48dbd21f6b5a112f6f88509f5949b04ecac9702da91937c88eb6f8bc32292ad20eff714be9b018b000701e9018da702000601e901e11ebf220bad06001a01e901960102000002040401090f01470112063c06040119183008050b01160000000e39011219030117120701030c0a0e2e000b01e901b329b909861de0d3a6b7d911ed98b0d4cf088edcc4d58105f9ddbaf1c502da9eec9cab01cfdfa7aacd6ce8e3ebd331bba1dfbd1dd6e1868b09f2a0acd908e493bc9f0895b3ef8d02f6dbe9b502dcbbfaaf01e0eaa5d3669985bd45d8e5a32288acbf1380f8db09fab38504eef48902dbc88d7ccab56f8bc322a4b320eff714c9850181000701ea018ef901e5c36fe738ff1ebf220bb30e001901ea011287010100001f05130102022b051305240c0d07040110000000070602010201010122020c0e6a14030114041819142f000a04b2010bbf29c509861dfffcfaadfd11fffe969bcb0897a28a8cc505ffffb2899902dd8bae849701d1ba8282c16ddbabdcdf31efab92f11df680a4f709fcd5b6fd08edb2f9db089e80b98102f9e6a8c902dfaae8ab01e2d6fedf57000601bb01a294ef22ac9afb1394fa870a84f0d904f483ed02deb6817dcdc96f8bc322c8bf20eff714ded926000701bb01929d02000601bb01bb1ebf220bbf06001a01bb01e90101000011d302000bc929cf09861e9a8aaafb9b128fd38096dd089eb1aed09306859bd5b29f02dfbb8fc5b101d2f0a2f6b76ebae7d0a9329addd3871e9084fed10a85acaa9b08f58d97cd08a595cbf702fcaf87ef02e1dcc3fd01e49c9ea960000601b801dfa79922ca8cad13a5d0c10a8dcedf04f8a6ab13000501b801baef6f8bc322e6c920eff714f0df0e000701b80194fb02000601b801ed1ebf220bc906001a01b801d201020000000bcb29d109861e9fa6cea4a11292e3fbe2c7089fe7cfc4890686a1a9a0ed02dff7efec8301d394dcdab56ecdf3cdeb32a3b4c6a51e959fc3e30a878ac1a108f6d2b79708a6cd82f502fcf0e7dd02e299d6a701e4c3d7eb018f99edaf46ebc4bb22d089b713a8fbb30a8faead04f993d102cda2c97ed0dd6f8bc322eccb20eff714f4ad0d8d8906c9cb0395c101e5c3789d39f71ebf220bcb0af70a950983038101e701a5694d372321150f0b070503011311cd010101bb00310101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2459 0xd832af709861491b0e7c29d0993c4ddccd306db90a2c0df0386c1c9eef101eaa7aca8f77adde0ade937e4e5fdc721bcbd98910b9494b2db09f3f1eb8d09aab8c5bd03a6d0ceaf038e92ecbf01fdc9fbe952000907850126b5efed04000901b501bec6eb03000601b501c1af75c28927968320b9e517c0b50e000701b501c7e902000601b5018f20af210d8306001a01b501ad01000504a001ab02000d852af909861494bccee1db0994f8d2acb506dc949aa0c90386fdc68ee701eacbaa88f17af0ccf2af37edaecba121c1cf93c70b95efdbed09f5b4c5eb09abeffcbb03a791c1f9038ecffee901fdf0f4af73b3a9a158000501b901a2b59903000901b901bfb2dd03000501b9018cd6f975d48f279c8520b9e517c4830f000701b901c8af02000501b901419920af210d8507001a01b901aa01020300060a83010f8b02000d9d2b91098614b9caa5dbc309a5e7cba9cd06e8c3b79ec1038ccd998def01edfb8f88a97cd2e3a8f738d495efd921ffa6dccf0baab7c9c50a87d586d309bd8990a303ad9cacf10394addae10281c49af77587ddd959000501b201e5969103000901b201c9c1b503000501b2018ed9f177acd727e49d20b9e517efab0f000701b201cef702000601b2019120af210d9d06001a01b2018a010006049701a12b95098614bfe1f49abf09a8cfb4e99106eacba6de95038dc591cddb01eec38ac89d7cf8bcb28338e5a78b8d2289cad3bb0badee9be90a8adabc8f09bff7fe9f03ae9e94850395a7ffb50282928c8375ab918d54000501b501f0a6a503000901b501a1e28903000601b501858577d0e327f0a120b9e517f6c70e000801b5018301000601b501a520af210da106001a01b50185010100000f8302000da32b97098614c2eddbb9fd09aa83a9c8f306ebcf9ebdff038e818dedd101eee788a8977d8ba8f6c938edefd8e7228edccef10bafc9c4fb0a8c9d96ed09c1afb59d03aedf87cf0395e591df0282b984c975bceae75e00050b8801f5eeaf03000901b001a2c7db03000501b0018f9acf77e2e927f6a320b9e517fa950f000701b001d0c902000501b00142af20af210da307001901b0010f8202000508ba01f702000dad2ba1098609b186f1a7dd06f0e2f59d910390acfb8d9f01f09afd87f97de9c7cda73998dadda922a8b6b7ff0bb89292d50a93eadcc309c8c4c89303b1a3c9c1039896edb10283fbdfa74e000a01ad0191d6e103000901ad01a6c3f503000501ad019086c178bd872894ad20b9e5188c9b0f000701ad01b8cd02000b01ad01ad01001a01ad01f601000608b101b92bad098609b9beade6a906f6fac3dc8d039394e4cce301f1f2efc7d57edad2e8cb39cc8eafc522c7a29cc30bc2b689c10a9cfafcf709d191928703b4a8fefd039b85dbad0285e5b2cb4a000a01ad01b3879d03000901ad01aba5e103000601ad0187fd79a9ab28b8b920b9e518a1ef0e000701ad01bbd902000b01ad01b901001a01ad01e701000601ad01bb2baf098609baf2a2c68b06f7febbbbf70393d0e0ecd901f296eda7cf7eedbfad9139d4d6fd9f22ccb497f90bc491b2d30a9ebdd7d509d2c8c98503b4e9f2c7039bc2edd702868cab91018dae828d41fbeff525b8cfa757000801ac0105ac8bb304000501ac01919dc779bbb128bebb20b9e518a5bd0f000701a901bc9b02000901a901200dbb03001a01a901e501000609ba01c52bb9098609c1f5eaa4f506fd92929b890395fcce8ca701f3cae287b17fcbde83ef39ffc281e122e68e81870bccda80ad0aa68b9dab09d9dddbfb03b7aeb4b9039df4c9a901f8acabff77e9dfe14e000501e001bd98c903001201e00189b95bdbbf28dcc518b7c30b000701e001bee502000b01e001c501001a01e001d901010000170d160208280f040401181503030903020204021400000011191e1810121f07020a080101010101102e00070a9601010700810000000dcd2bc1098609c7c5bda3fd0781a1f19ab10397ecbf8bff01f4dad987990180979096873aa1e4b8c922fad5eedf0bd3c7a4f50aac9688a309dfbbb7f303b9b282e1039fe992d101f9bf8b9778b0c6c957000501a701d293f103001101a70192dfe15bdbbf28f4cd18c5fb0c000701a701c0ed02000901a7011f0dcd03001a01a701cf01000503f201c902000dd32bc709860784add8b9ef0399a0b3ebe101f5c6d2a7870180cfd5e3d93abbbea1d7238a8be1810bd8d9a0ab0ab0de98bd09e3e1dced03baf4ddbf03a1a0c9cf01faad92c978e5d3d74d000501a701e1f0af03001201a701a0bf5bdbbf2986d318d0e50b000701a701c2b302000b01a701d301001a01a701c8010200000ec302000dd92bcd09860787b9bfd9ad039ad4a8cbc301f6b2cbc6f50181889bb1ab3ad5988ae52399c1d3a30bddeb9be10ab5a6a8d709e88881e703bcb7b89d03a2d880cd01fb9b99fb799ae0e541fbeff523f1cced5b001101a40193e19d5bdbbf2998d918dbcf0c000701a401c3f902000b01a401d901001a01a401c201000602c501df2bd30986078ac5a6f8eb039c889daba501f79ec4e6e30181c0e0fefd3aeef1f3f323a8f7c5c50be2fd97970ab9eeb8f109ecaea6e103bdfa92fb03a48fb7cb01fc89a1ad79cfedf349000501a10181a9ab03001101a10194a1fb5bdbbf29aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101bb010100000ea902000df12be5098603a0a3fbcacb01f9e2b0c6ad0182eab1e7f33bbbffaf9d23d7999cab0bf2b389b90ac7c6e9bf09f9a195cf03c2c2a39503a8b5dcc501fed3b7c37aef959d4d0005019e01b0bee5030011019e0195e4955bdbbf29e0f11986f70c0007019e01ca9102000b019e01f101001a019e01a801020000000df72beb098603a1d7f0aaad01facea9e69b0183a2f7b5c53bd5d998ab23e6cf8ecd0bf7c584ef0acc8ef9d909fdc7bac903c484fdf303a9ed93c301ffc1bef57ba4a2ab4a0005019801c09ba3030012019801a4f35bdbbf29f2f71991e10b0007019801cbd70200090198011d0df703001a019801a1010006019801fb2bef098601fb96a5a68f0183c8d0bed13be6eab3df23f0f385b90bfafbd7930acf94af950a80b6a8c503c586e58703aae7b89702808aeec17bc7d5df3d0005019801cad8f7030012019801d0875bdbbf29fefb1998fd0b0007019801ccdb02000b019801fb01001a0198019d0100050198010dfd2bf1098601fbbaa386890183dbbd83973befb381b923f68580ef0bfcd780a50ad0d789f30a81eddfc303c5c7d8d103aba4cac10280afc6a77bd9afb941fbeff524cff7e111feeffd09b6a2a304a4a6ed02c8fddb0196e5d15bdbbf2a84fd199ccb0d8d8906bee103cd9d01e2c976d735f920af1c0dfd0ae50a950983038101e701a5694d372321150f0b07050301130e9b01010195003d0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block80 (.nil))
      31 2481 0xc9f2a9309861fc5f9bbaed712f6e2bd9c8108cda19098af06a7cbbf89ab02ef8b85b2e501dca09ceba373afadcabd34b8b7d0b31fbbbafd850abebea9d709a7eab2b108e2e588a1038da3bbbb02f6a1d88b01eeaef0bd6caccab35c000501bb018eee9103000901bb0194b4a703000601bb018abb6ebbdd24e99f20b9e5168bf90e000701bb01acbd02000601bb019b20af220c9f06001a01bb01cd01000502f301c702000ca32a9709861fd0a0e8ecfb12fcfa8bdafd08d088f9d7f306a9d3aec8ff02f082fdf2d101dce898ab9773d586d3c934c9c8ebe71fc5def3f10ac1f4fbfb09aaefe7ed08e5d3f69d038ea5a2cf02f79bfcdf01eefce1c96ccffde75e000501b8019ad4cd03000901b801968c8b03000501b80184b5cf6edfe924f5a320b9e51693950f000701b801adc902000601b801af20af220ca306001a01b801c601000604ae01ab2a9f09861fe4efc3e9c31389a9a8d8f508d5d8ccd6fb06ade38dc8a702f1f2eef2a901ddf88faaff74a0b8e5e134ebeba2cf1fdaa6e1c90ac8e2a0c309b0fad2e508ebb1d2950390a8f0f702f990c68701f098c3e16d96e4cf5a000501bb01b2a1c503000901bb0199bbd303000601bb018bf76fa881258dab20b9e516a1cd0e000701bb01afe102000601bb01d720af220cab06001a01bb01b70101000010b102000caf2aa309861fef96f1a7e7138fc0f797f108d8c0b696bf06afeafd87fb02f2eae7b29501dec08aeaf374c691eeed34fcfcbe831fe4cad8b50acc98f2e709b48088a108eea0c0910391aad88b02fa8aeadb01f0e6b4ed6dba988364000501bb01be888103000901bb019b93b703000501bb0185b78b6fcc8d2599af20b9e516a8e90f000701bb01b0ed02000501bb013deb20af220caf07001a01bb01b001020000109902000cbd2ab109862093a0d0c1e513a593c9f4a308e2abe7b4ed06b786c3a6e102f68ecd91cf01e0bbfb8ac975ca89ced735b8f8ddf92088c8b8af0ad89892e509bed383b308f8a4c1830394f1819102fdb6eb8101f2f780d76eb68bf964000501b801e7aed303000901b801a186d503000601b801ce9170cab725c3bd20b9e516c28b0e000701b801b4d702000601b801b120af220cbd06001a01b8019801000607ac01c12ab50986209dc7fe808913abab98b39f08e593d0f4b106b98eb2e6b502f786c5d1bb01e183f6cabd75efe2d7e335ca89f9ad2092ecaf9b0adbcee58909c1d8b8ef08fb93aeff0395f2e8a502feb18fd501f3c4f1e36ed9bfad41fbeff524f3958f62000901b801a2deb903000501b80186f9a570eec325cfc120b9e516c9a70f000701b801b5e302000601b801c520af220cc106001a01b801910100060bf001c72abb098620ad83829dbf13b4cece91d908e9afaf93d706bc9a9a85f302f8babab19d01e1efefeaab76a8a8a5b535e3e3e2bb20a2a2a1bd0ae0e0e0bf09c6a0c98908ffb9d3f90397b5c38302ffe8c6d301f4b9dbb56f8eccbb5a000501d10184eee903000901d101a5a28f03000601d101ba8371a4d525e1c720b9e516d4910e000801d101b501000601d101e320af220cc706001a01d10187010100001b070148011601141602040118010e14000708ed01108502000cc92abd098620b296d8fcd113b7dab5b19708eae3a3f3b906bd9e91e5dd02f8f6b6d19301e293edcaa576bb94e9fb35ecacb09520a7b49cf30ae2bc89d109c7e3a3e70980f18af70397f6b6cd0380a5d8fd01f4e0d3fb6fa0a6955f000501b5018ae28703000901b501a68e8103000601b501cfcd71b6db25e7c920b9e516d7df0e000701b501b7fb02000501b5013eed20af220cc907001901b501108402000501b501ff02000ccd2ac1098613bdf283f09308edcb8db2fd06bfa681a5b102f9eeaf90ff01e2dbe98a9976e0edf38735fdbdcbc920b1d893df0ae5f2dbf509cae8d9a30983dff8f30398f89de103819ffdd101f5aec5876fc3d9c958000501b60196c8c303000901b601a7e5e503000501b60187fae171dae725f3cd20b9e516defb0f000701b601b98702000601b6018120af210ccd06001a01b601fe010005049f01f502000cd32ac7098613c795b9cecd08f1e6ebd2a306c2b1e8c4ef02fba2a3f0e101e3c7e2aa877799b3c0d9369797b4d720c18e86810aeb84d7ab09cfb0e9bd0988869ded039abaf8bf0382d7b4cf01f6a3aed954000a01b301a8a29d03000901b301aaa9bb03000601b301bbbf7290f92685d320b9e516e9e50e000701b301bad902000601b3019f20af210cd306001a01b301f401020000000cd52ac9098613caa1a0ee8b08f39ae0b28506c3b5e0a4d902fbdea090d701e3ebe08a8177aca0859f369fe082b120c6a081b70aece080bd09d0f3c49b0989bdd4eb039afbec89038394c6f901f6caa79f57000a01b601ae95bb03000901b601ab95ad03000501b60188d18972a2ff268bd520b9e516edb30f000701b601bb9f02000601b601a920af210cd506001a01b601f1010100000fe902000cdb2acf098613d3c4d6ccc508f7b6bed1ab06c6c1c7c49702fd9294f0b901e4d7d9a9ef77e4e5d2f136b9b9ebbf20d5d5f3d90af1f1fbf309d5bbd4b5098de3f9e5039cbec6e70384cbfdf701f7bf90f15a000a01b601bfef9503000901b601add98303000601b60191e772d991269ddb20b9e516f89d0e000701b601bcf102000601b601c720af210cdb06001a01b601e8010200000fd902000ce52ad9098613e2ffdae9fb08feba86b09506cbd59ea3a902ffbe82908701e68bce89d178c384a9cf36e4a4f08120efafdce70afabac9cd09dd899a8b0994f98cdb039f8388d90386fdd9c901f981ebcf5a000901dd0125ddafab04000901dd01b1f4bd03000501dd0189fdd973b3af26bbe520b9e5178aa30f000701dd01bfcf02000501dd013ff920af210ce507001a01dd01d80102000001032226080c01031619010307090501100000001a01040509141219184305010c26000a02ed010cf92aed09861481f5e3a4e7098cc195ede906d5fccbe1cd038495dccfa301e8f3b7c99579ffc1d78b37b9faf98521a2e3af830b8bcbe58109eca4a5b709a3a3b2c703a48c8cbd038be190ed01fc87a18b51000a01b30198afd703000901b301baabb103000501b3018bd5bd74e7eb26f7f920b9e517aeaf0f000701b301c58b02000601b301dd20af210cf906001a01b301bb01000501b3010cff2af30986148b999983a10990dcf48d8f06d988b3818b0385c9d1af8501e9dfb0e9837ab887a4dd37d3d4e29321b299a1a50b90dde0b709f0ecb5d109a7c9d7c103a5cee79b038d98c7eb01fcfc8add018dae828d41fbeff526aa89b111feeffd09b6a2a305bcef8702c8fddb018c969b759dfd2789ff20b9e517b9990d8d8906bee103c6dd01e2c976d740fb20af210cff0ae50a950983038101e701a5694d372321150f0b07050301130fb3010101b000390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block81 (.nil))
      26 2142 0xbcb29bf09861dedbf8092e311f4f2ccf1d508929ce8e29b05fca699d0c702dbb4a2f68901d0b8fbad9f6d97df8bc131d0ce90ef1de3c8bda909f6c2e9e308e7f8cfc508a6cd82f502f7fdc59702e299d6a701e1cba9c158000501d30146ebc4bb229786a513a8fbb30a8faead04f180f314000501d30180976dd4c922eccb20b9e514f4ad0e000701d30195c102000501d30139f720af220bcb07001a01d301fd010100000e05023201290401010b24020f04030315000806bb0111f502000bcf29c309861df7e6add18711fb8a9bb0d1089584d2a1df05feae89909b02dcac9bb5f501d180f6ed936dbdb894cd31e1dfaca31dedecb49509f9f9bc8708eafe858108a9bbf0f102f8ffacab02e393fafb01e2999acd5b000601e00183feff22a2ece113afd1970a92edc904f2d8d713000501e001abab6dd4c922f8cf20b9e514fbc90e000701e00196cd02000601e0018b20af220bcf06001a01e001f40102000012080818026014020f01040201040e00000010021e110a12182d080d0622000d06ac01d129c509861dfcfa84b09911fe9682d08f0896b8c781c105ffb280f08502dce897d5eb01d1a4f4cd8d6dd0a4d99331eaa7f9fd1df2feafcb09fbd4e59908ecc0dfdf08aaf3a7ef02f9c09ff502e3d18da501e2c0939356000601bb01909ca122a8dfff13b2fc890a94cd9704f3c4c913000501bb01c0f56dd4c922fed120b9e514ff970e000701bb01979302000601bb019520af220bd106001a01bb01050ad90111e702000bd529c909861e87a1b1eebd1284add18f8b0899a0b0c1850681b9f0afd902dde09095d701d1ecf08d816df5fde29f31fbb995b11dfda2a6b709ff8bb7bd08efc6959b08ade295eb02fac2878902e4cbb1f901e38e849f5b000601bb01a8d6e522b4c6bb13b9d1ed0a988cb304f59cad02c8fddb7dec896dd4c9238ad520b9e51586b326000701bb01989f02000601bb01a920af220bd506001a01bb01e60102000011d902000bdb29cf09861e96dcb68bf3128dd186edc5089dbc8ee0ab0684c5d7cf9702df9484f5b901d2d8e9acef6eaec3aff1329592febf1e8cd898d90a849db2f308f48ea5b508b288bae502fc84e1e702e682e8f701e482edf160000501e80147cdaecb22c6a09513c3d2c30a9dab9d04f7e08302c8fddb7eace76dd4c9239cdb20b9e515919d27000701e80199f102000501e8013ac720af220bdb07001a01e801d801020000200814180c1b02021d25060203010e0000000910041401041206034518050d0402260007098d010705fd0100000be729db09861eb5d2bec6df12a097f2aab908a5f3cb9ef7068adda68e9302e1fbeeb4fd01d4b0dbeccb6f9fcecb9532c8c6d0db1eabc3fd9d0a8ec1a9df08fd9ec5e908bad584d902ff8a97a302e8f1d6f301e5ecc19559000601ce0196de9722e9d3c913d7d3ef09b6a2a304fce7af02c8fddb7faea36dd4c923c0e720b9e515a6f126000701cf019d9502000601cf018320af220be706001a01cf01bd01010000530f0917012e0708080103010c12000a08fb010bf329e709861ed4c8c781cb12b2dedde7ad08aeab87ddc30690f4f4cd8f02e4e3d7f4c101d688ceaca77090d9e6b932fbfaa2f71ecaafe1e10a98e5a0cb0986aee69d08c3a1cecd03828fccdf02ebe0c4ef01e7d694b9018dae828d48e08de3238d86fd64000901b80181eedb03000501b80180afdf6dd4c923e4f320b9e515bcc50f000701b801a0b902000601b801bf20af220bf306001a01b801a301000501b8010bfb29ef09861ee997a1fe9312bf8dfae5a508b3fadadccb069584d3ccb702e6d3c8f49901d798c5ac8f70dc8bf8d1339e9cd9df1edef7cfb90a9fd2c593098cb9d19508c8ffaac50384939b8702edd58e9701e8f1f6d169edfbdf5b000501b801a4d3f503000901b801859ea303000501b8018186876dd4c923fcfb20b9e515cafd0f000701b801a2d102000501b8013be720af220bfb07001901b801119301010000000c8729fb09861f888daab8ff12d1d4e6a29908bcb2979b97069b9ca28bb302e9bbb2b3dd01d8f0b7ebeb71cd9793f533d1d0abfb1efde3b3fd0aa9f6bbff0995c9f1c908d1cbf4b9038798d0c302f0c3fc9301eadbc9f56ad895fb62000501bc01c887a903000901bc018aa5cf03000601bc0187c36dd4c924a18720b9e515e0d10e000701bc01a5f502000601bc01a320af220c8706001a01bc01fb01000a01bc018d2a8109861f97c8aed6b512daf89c80d308c0cdf5babd069ea889aaf102eaefa793bf01d9dcb18bd97285dce1c733ebaa95891f8d99a69f0aaf88b7b5099a9281e308d5f299b30388dbaba102f1fbb39101ebd0b3c76b8da3895a000501bc01d9e18303000901bc018ce9a503000601bc01c8a16dd4c924b38d20b9e515ebbb0e000701bc01a7c702000601bc01c120af220c8d06001a01bc01ef0101000001070081000c912a8509861fa1efdc94d912e18feabfcf08c3b5defa8106a0aff8eac502ebe79fd3ab01daa4accbcd72abb5ead333fcbbb0bd1f97bd9d8b0ab2bf89d9099d97b79f08d8e187af0389dd92b502f2f5d7e501ec9ea4d36bb0d6bd65000501d301e5c7bf03000901d3018ec18903000501d30182f3b56dd4c924bf9120b9e515f2d70f000701d301a8d302000601d301d520af220c9106001a01d301e7010100006b0a19021814040f08011610070318011016000701c00110dd02000c972a8b09861fb1aae0b28f12eab3a09e8908c7d1bd99a706a3bbe08a8302ed9b94b38d01db90a5ebbb72e3fbb8a534969599cb1fa6f38fad0ab7d1858f09a1dfc7b908dd87aca9038b9fed9302f4ad8ee301ed938ea56be5e3cb41fbeff523f7a19911feeffd09b6a2a3059184df02c8fddb0183b4936df3c524d19720b9e515fdc10d8d8906bee103aaa501e2c976d73cf320af220c970ae50a950983038101e701a5694d372321150f0b070503011310dc010201b9002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xfbd020301020a0708142f0203300c010403010101010114050200000fb51e00050601af0100050601ad01000525018d02100301030219180f1d020101280104030c0b010114050f8b020300000f87020100000f852600050601f90100050601e90100050601e70100050601db0100052001d102050d04031001051a0414173c01010602030112050200000ecb1b00050601c50100050601bd0100050601a90100050601a301000506019f020100000e9d02010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block83 (.nil))
      36 169 0x110100066101fd0100050601f10100053701eb02180e09010e0a542317141b040c0510e91200051a01df020206020218071401840506014403020e0510dd1500054301cf0100050601c90100050601b90100050601b301000506019b01000506019501000506018b02010000108702170213040929171918020a0504040e0510850203000010812000050601f70100050601f30100050601eb020100000fdb02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block84 (.nil))
      36 281 0x13cd0200050601a3010005060197020100001391020e0a161917100801010b29150c05138f02030000131d00066001f3021d0502220a2f02141f020a0d0c0512f11200054301dd0100051e01d30205100a1804141701141b010d05030301120005600112cd0200050601bd0100051f019f02040302010c0c17420427050202040e05129d0203000012850201000012812000053501f702161914070b0d1139020508080c0511f50203000011f302072e190a08040201151b090301010308100502000011e93000050601db0201000011c1021a041e1701300a1f0401130601010e0511bf021301050129062a05010111021c0e0408100504000011a70206190c07051101190202191814050e0511a502034700450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1381,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block82 (.nil))
      26 2371 0x120233100f13050c0b14050216010e000806a00113eb02000af728eb09861c9584c4f6ef10f382dcc7a90c8981f8fc8b07d798c1ac8705d180f497e302c7ddc0b9ad01c4d1d9ef9b678090ccc52ee8e4d1ab1c8bd5fdcd09aec7a9ef08a886ecd907eab4fdc902e2d7cef302ce91d4c301d4e7e2c5018f99edaf46f7f697209f9eb913acabef0a9190f10689d0d502e1e1d975f5f36f8bc362cfe520eff720b9e513dce108fbcf06bee102fec50199000501c40136d31ebf240af707001a01c401ea01000501c401cb02000b8128f509861caee6f6d2c91182bde0e4df0c9487c5918d07de9c898af105d694caf6f502ca89add8fb01c685cecefd67deafa3a32f93cfd5ed1ca5afe6db09b78ff7c908afd4b2af07f1ca90bf02e59c90e502d0c3b09501d6aabda301909cf08947b8e9e120bcdecf13be85c90a9ab3d7068f989302e4a5af76e1e56ff19563aa83218e8120b9e513eee70983e906bee10381a30198000601c401851ebf240b8106001a01c401050cd901139f02000b8f298309861cd2f0d5ecc7119890b3c1910ca3c2c9aec307e887baa99f05ddb09195db02cdad93b8b501c881beeed368e2a7838d2fcfcbf5e31cc9adc6d509c38f97c708baa7adc107fbce91b102e8e2b9eb02d3efb0bb01d8bb898d0191d4a7874893d8af20e685a113d6e9c70aa7b1990696fc9d02e7eac177f8eb70ffbb64a8ad21b88f20b9e5148889098fa706bee103858d0199000601be01cb1ebf240b8f06001a01be019e0100050fd1010b93298709861cdd9883aaeb119ea882808d0ca7f881b6f707eaefa3e8e305dfb880d5af02cea58bf8a101c8c9baaec76988808c992fe0dd91971cd3d1bdc109c6c5e9eb08bdace2fd07febcffad02e9e4a0ff02d4e9d58f01d988fa995d000601d601add3b320f1ebdd13ddf3eb09deb9a504d9b3fb02d3f8ad78a3ff6dd4c921c49320b9e5148fa526000801d6019901000601d601df1ebf230b9306001a01d601930101000076311d0708021a011811020202020e14000b06c00195298909861ce2abda89fd11a1b3e99fcb0caa92ddbb9107eca398c8c505e0bbf8b59902cee188989701c8edb88ec1699aecd0df2fe9a5def11cd8e3b8f709c8a192fd08beefbddb07fff4b6ab02eaa594c902d5a6e7b901d9aff2df5c000601be01bad0f520f7defb13e1b8fd09e098f304da9fed02d4b5ab78b9c96dd4c921ca9520b9e51492f326000701be0186df02000601be01e91ebf230b9506001a01be018d01010000000b99298d09861cecd387c8a111a7cbb7dec70caec895c3c507ef8b82888905e2c3e7f4ed02cfd980d88301c9b5b3ceb569c0c5d9eb2ffab6faa51ce387afe309cbd7e5a108c1f4f3970882e3a4a702eba6fbdd02d6a18c8d01d9fde3eb63000601d501d4cbf92183c5b713e8c3a109e3d88f04dbf7d102d5afa778e4dd6dd4c921d69920b9e5149a8f26000706c30187eb01e2c96fe737fd1ebf230b990e001901d5011381010100001a06010312024b0115031a170c13000703ae0112f102000b9f299309861cfc8e8be5d711b0eeedbd810cb598a9d09307f3a6e0a7af05e5cfcf94ab02d18cf5b7e501caa1aceea369f98ba7bd309490e3b31cf2bda28509d0e9e0d708c6bd83b1088789c9a102ece9d6bb02d7d8c38b01daf2cdbd61000501c10148fbc4bf21959f9113f392d709e8f6f904debba702d6e6a179a5bb6dd4c921e89f20b9e514a4f90d8d8906e1d30389bd01ec8b76d7389b1ebf230b9f3c001a01c101f001000504ee01db02000ba7299b09861d90dce6e29f11bd9e8abaf90cbe8399e0fb07f8f6b3a6b705e9dfae93d302d2fce6b7bd01cbb1a3ee8b6ac4bdb9d530b6b39a9b1d87858fdd09d7d7859f08ccc7eea9088ce7a59902eeeda4e302d9cd8cb301dc8eafd560000601ec01afbac721acec891481a79f09eff5b104e1eaef02d8da9979fbe36dd4c92280a720b9e514b3b10d8d8906e6bb038bd501edb376d738c31ebf230ba73b001a01ec01da010200000a070b01190c0c0e0a172e030d080202100000000c050702012a06180e0505300c0a0201102a000a07c2010bab299f09861d9b8494a0c311c3b5d8f9f50cc2b8d1e9af07fbde9ce5fb05ebe79dd3a702d3f4def7a901cbf99fadff6aea96c2e130c7c4b5cf1d91a986c909db8dd7c308cfcda3e5088fd6939502efef8bf702dac7b18701dcdca0e15d000501c10149c9b5cb21b8d2c51488b1c309f3b4cd04e3c2d302d9d4957aa6f76dd4c9228cab20b9e514bacd0d8d8906e8ef038ce101ee8776d738d71ebf230bab3c001a01c101cf0101000012cb02000bad29a109861da097eaffd511c6c1c099b30cc4d3adedc907fd9291c5dd05eceb95b39102d4b0db979f01cc9d9d8df96afd8387a730d08d83a91d96bb81ff09dce980d508d18ffec308918dca9302f0afffc102db84c3b101dd8399a766000601c101b48dbd21bec5e312f6f88509f5949b04e4aec513000501c101bcc16dd4c92292ad20b9e514be9b0e000701c1018da702000601c101e11ebf230bad06001a01c101ca0102000012bb02000bb329a709861dafd2ef9d8b11cfe4f5f7ed0ccba3c1fa970881adefe58305eff6fcd2cf02d5e4cff78101cd8996ade76bb5c8d4f930e9e6ecb71da5f0f4a109e1fafc8b08d5d88edd0895b3ef8d02f1f2da9f02dcbbfaaf01ddf882f966000501bc0145d8e5a321d09fbd1380f8db09fab38504e6f29b02c8fddb7afd9f6dd4c922a4b320b9e514c98527000701bc018ef902000501bc0138ff1ebf230bb307001a01bc01ba010203000601bc01000bbf29b309861dcec8f7d7f711e2abe1b4e10889e5aca3cf05f68ecb91cb02d8ccb9b6c501cee188edc36ca6d3f09d319d9abed31dc4dcd8e509ec9ef2f708dee8af91089e80b98102f4f88fdb02dfaae8ab01dfe1d69d58000601bf01a294ef21f3d2f11394fa870a84f0d904ebf9c702c8fddb7bfedb6dd4c922c8bf20b9e514ded926000701bf01929d02000601bf01bb1ebf220bbf06001a01bf019b0101000001070081128302000bc929bd09861de8aba9b3d111f1e6e5d2970890e8f482b905fba2a1f0dd02daf8a6d69301d094fdcda56d84f2c6fb31c885c3951ddeb6c1f309f4e7c0d108e6b5f4e708a595cbf702f7bcd1cd02e1dcc3fd01e1a4b0fb018dae828d46dfa7992291938713a5d0c10a8dcedf04f0958102c8fddb7ceacd6dd4c922e6c920b9e514f0df0d8d8906bee10394fb01e2c976d739ed20af220bc90ae50a950983038101e701a5694d372321150f0b07050301131282010201c200310101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1381,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xfbd02010104040101201101a6170c100c050200000fb51700050601af0100050601ad0100051d018d027c380c16121d0302080707010c050f8b020300000f87020100000f851e00050601f90100050601e90100050601e70100050601db0100051e01d10204020210011e0429071821030407010110050200000ecb1900050601c50100050601bd0100050601a90100050601a301000506019f020100000e9d02010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1381,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block87 (.nil))
      36 195 0x11970200050601fd0100055501f3020e0802290730040410160101100f00063401f10100051901eb020a08021a023a09051010100d04080e0510e91400051b01df0204070a0e17070f160201011928070101100510dd1600054501cf0100050601c90100050601bb0100050601b301000506019b01000506019501000506018b02010000108702010101010f210b7a0802170218030d09100510850203000010812200050601f70100050601f30100050601eb020100000fdb02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1381,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block88 (.nil))
      36 288 0x13cd0200050601a3010005060197020100001391021905022f0b05070c07020203301602011005138f02030000132100066001f3021d1504081113190201012d0d0f010e0512f11400054101dd0100051e01d3020a0502052120200116190a04040502110006620112cd0200050601bd0100051d019f0201040c0c431c1b0a060206010c05129d0203000012850201000012811e00053901f702070401010d0530075e1701181c120302100511f50203000011f3020e0c0e2e021601160714020709030301100502000011e93400050601db0201000011c1021f0a0c02290715190207070703010e0511bf020f040718172c04010d2c070502020e0504000011a7022207061917010d170901010118111f01100511a502034700450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2290 0xf9b02000d9d2b89098614aab5b0db8b099ef5adb58506e3bcbaf3d9038aa78f91d701eccad5f1817bf6acfe9f38aa94b9b121e68ca2b70ba2848bbd0a809aa19b09bd8990a303aade8b890394addae1028085a09f55000a01b301e19fc303000901b301c5b0ad03000501b3018df08977acd727e49d20a1dd17efab0f000701b301cef702000501b30142912097210d9d07001a01b3019a01000602e901a12b8d098614b0c8b49da709a1db8c8da906e5c2e6df8d038b9eaed9e301ed929c82d57c9bea8dcb38bb98fac521f0a8c9c30ba5b898c10a839db5f709bff7fe9f03abdf91fd0395a7ffb50280d2d7cb50000a01b601ecaebf03000a01b60186f102000601b6019afd77d0e327f0a120a1dd17f6c70e000701b601b5c102000b01b601a101001a01b60195010100000f9302000da32b8f098614b3d1f5feb509a38dfbb9bb06e6c5fcd4e7038bd9febde901edb5ff8bbf7caec8d5a138c3db9b8f21f5b6dd890ba7929f830a84df80a509c1afb59d03ac9fd5b70395e591df0280f9b3a15a000501ad01050bab01f1f5fd03000901ad01c7f29303000501ad018eb0b777e2e927f6a320a1dd17fa950f000701ad01b68302000901ad01210da303001a01ad01920100060cd301ad2b99098609aa8ca8969506ebd5eaa1a9038e848db28701eee8eeb7d17d8ca1bbcf38eea6be81228efdbee70bafd4bfcd0a8ca6f48b09c8c4c89303aee2a6d9039896edb10282bafdcf4a000a01b0018ddbb303000901b001a6c3f503000501b0018f9bd978bd872894ad20a1dd188c9b0f000701b001b8cd02000b01b001ad01001901b0010f85010100000ef702000db92ba5098609b2bdc49f8106f1e8ede3c50390e9ec8aab01f0bfc0eccd7dfcd8e9d339a1b481bd22add2b48b0bb9f0e6d90a95b0b29f09d191928703b1e5bbb5039b85dbad0284a3a3d355000a01b001af88a703000901b001aba5e103000601b0019cb579a9ab28b8b920a1dd18a1ef0e000701b001bbd902000b01b001b901001a01b001f601000501b001f502000dbb2ba7098609b3f0b3cb9306f2ec83d99f0391a5bbeeb101f0e3a3f5b77e8fb7b1a939a9f6a28722b2e0c7d10bbbcaed9b0a96f1fccd09d2c8c98503b2a5feef039bc2edd70284c9ffa9018cc599c541cafaed25b4cf5a000908c90105ac8bb304000501af0190b1ef79bbb128bebb20a1dd18a5bd0f000701ac01bc9b02000901ac01200dbb03001a01ac01f401000501ac01e902000dc52bb1098609baeee0a7ed06f7fbf1a5e10393cfcae2cf01f29693a1c97eed9097d739d4c1c4f922cca7a9af0bc48d8de50a9eb9f0b309d9dddbfb03b4e8d091039df4c9a901f8acabff7790f2f952000501ac01bd98c903001201ac019d915bdbbf28dcc518b7c30b000701ac01bee502000b01ac01c501001a01ac01e8010200000edf02000dcd2bb9098609c0ba9dd8b506fc88c8fcc90395be89f2e701f3a59fc4f17fb88ab6af39f6cac7a122e0dff7c70bcaf5a7ed0aa4c099eb09dfbbb7f303b6eaddf9039fe992d101f9bf8b9777d7a5a158000501db01d293f103001101db0191f2f95bdbbf28f4cd18c5fb0c000701db01c0ed02000b01db01cd01001a01db01de010200001d040315031805180d062f0409050602100000000504020201020201307812020301280218040102142e000a0ab2010dd32bbf098609c4d2ebdceb06ff928addd70396f0f99ef901f490c8dfaf7ff0a68db13a9091a8ff22f08ab2990bd083bbb30aa984f8f509e3e1dced03b8aca8a703a1a0c9cf01faad92c9788c8aff4f000501bd01e1f0af03001201bd01b3a75bdbbf2986d318d0e50b000701bd01c2b302000901bd011f0dd303001a01bd01d701010000120302191e24032e020f030405010e14000708f1010ed102000dd92bc5098607829bccbee50398a3e8cb8b01f4fbf1f9ed0180a8c1e4b33aa9d88add22ffb4eceb0bd591cef90aadc9d7ff09e88881e703b9edf2d503a2d880cd01fb9b99fb78c0f0dd41cafaed23f1cced56001101ab0192f3d55bdbbf2998d918dbcf0c000701ab01c3f902000b01ab01d901001a01ab01d001000901ab01cb02000ddf2bcb09860785a58e9ff30399d6d7f79d01f5e79b94ab0180e0ddbbb53ac39eecbb238edfa7bd0bda9fe2bf0ab28eb78909ecaea6e103bbafbd8303a48fb7cb01fc89a1ad78f5d6bb4d000501ab0181a9ab03001101ab0193b4835bdbbf29aadf18e6b90c000701ab01c5bf02000b01ab01df01001a01ab01ca01020000010700810eb702000df12bdd0986078ec1d3c39d039defa5fbd301f8a996e3e5018289b0c0bb3b8ff391d523bcded7b30be9ca9d910abfdcd4a709f9a195cf03bff49c8d03a8b5dcc501fed3b7c37a9487d5570005019e01b0bee5030011019e0194f58d5bdbbf29e0f11986f70c0007019e01ca91020009019e011e0df103001a019e01b601020000000df72be30986039fa295a7e501f994bffea30182c1cc97bd3ba9b9f3b323cc8992850beed8b0d70ac4a1b3b109fdc7bac903c1b5e6bb03a9ed93c301ffc1bef57ac8edb34a0005019e01c09ba3030012019e01b5bb5bdbbf29f2f71991e10b0007019e01cbd702000b019e01f701001a019e01af010006019e01fb2be7098603a099b4eff101f9dc868ff70182e789a6e93bbabeb4c723d6a5b9910bf28cbddb0ac7a4c88d0a80b6a8c503c2b6edaf03aae7b89702808aeec17aec86c7430005019e01cad8f7030012019e01e0af5bdbbf29fefb1998fd0b0007019e01ccdb02000b019e01fb01001a019e01ab010005019e010dfd2be9098603a0d584d3f701f9ffe998e10182f9e7eebf3bc380d59123dbb3ccd70bf3e6c49d0ac8e692bb0a81eddfc303c2f7b0e903aba4cac10280afc6a77afdd391440005019201cff7e103001101920195f5e95bdbbf2a84fd199ccb0d8d8906b9f903cd9d1500090195011d0dfd03001a019501a90100050195010e892bf509860183ea9f9cc33bf68e98cd23fa88c1fb0bfe82eba90ad1efd0cf0a8abaa9b703c5fac5c503ae93b8bd02828bd58b7be79ecd41cafaed24efb0dd11f1c4b509afa3eb04a190a502c789e30196f6c56d83a12aa98920a1dd13adeb0bc5b106b9f902f7b701e1a175ff35d120971c0e890add0a950983038101e701a5694d372321150f0b07050301130e9d01010192003b0101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block90 (.nil))
      32 2501 0x10cb02000cab2a9709861fcda6bfb98b12fb978cbbed08cfa1e2e18306a987d9becf02efe0cbcb8101dcd3c6f9e773ca9f88f934c4d3f8b71fc2e5c8a10ac0f7988b09aa8092dd08ebb1d295038e80869f02f990c68701eee6b6f96cc5eab75f000501b80197a3bd03000901b80195ce9b03000601b801a99f6fa881258dab20a1dd16a1cd0e000701b801afe102000601b801d72097220cab06001a01b801ca01000604ae01af2a9b09861fd7c69ad28f1381aa8ffe8908d287c1b9a706ab8e85aa8302f0d7eb938d01dd9b8d8bbb73efdc98a534d5d8b9cb1fcd81efad0ac4aba58f09ad83a7b908eea0c091038f818d9302fa8aeadb01efb3eea56ce983cb5a000501bb01a3819903000901bb0197a4df03000501bb0184d4936fcc8d2599af20a1dd16a8e90f000701bb01b0ed02000501bb013deb2097220caf07001a01bb01c301000504ae01ab02000cbd2aa909861ffbb599e9dd1396ecdca5eb08dbebcceea506b2a49ee1f902f3f999cfb701df95c2c9a174f2f28dff3591a89dd11ff0e4f8970ad0a1d2dd09b7ceaffb08f8a4c1830392c4e5a902fdb6eb8101f1c2efff6de49bd15e000501bb01cc899b03000901bb019d93cd03000501bb0185eaa970cab725c3bd20a1dd16c28b0f000701bb01b4d702000601bb01b12097220cbd06001a01bb01aa01000504ae01a502000cc12aad09862085d4f582e1139cffdfe88708ded1abc6c906b4aacacdad02f4f0b997c301dfdd88daf57598af9dab35a2acdee51ffb819fa30ad3d5dfe109bad1c4d708fb93aeff0393c5ec9d02feb18fd501f290a7ab6e87b4e55e000501b801d7e6f703000901b8019eea9103000601b801959d70eec325cfc120a1dd16c9a70e000701b801b5e302000601b801c52097220cc106001a01b801a401000605e401c72ab30986209584bde8a713a69ca58bb108e2e9f9caff06b7b48caebb02f6a3a8c3d501e0c8b1f5b375d0caf4ad35bbf3c0c3208aabd9f50ad8e3f3a709bf96a3e108ffb9d3f9039587b6cb02ffe8c6d301f384baad6ebc9ac35a000501bb01e9b3c103000901bb01a1abf703000601bb01d5cb71a4d525e1c720a1dd16d4910e000801bb01b501000601bb01e32097220cc706001a01bb019901010000109702000cc92ab50986209a94abb4e913a9a5e6ecbf08e49ce8f79106b8b7a2a49502f6def8a7db01e0ec94fe9d75e3a9bc8335c4b5e18d208fb9edbb0adabdf9e909c0d7ee8f0980f18af70395c7fa850380a5d8fd01f3ab96836ecde78d64000501bb01efa2af03000901bb01a2979903000501bb0186eb8571b6db25e7c920a1dd16d7df0f000701bb01b7fb02000501bb013eed2097220cc907001a01bb019601000501bb019102000ccd2ab9098620a4b486cded13afb8eaaedb08e782c7cfb506babdce8fc902f7d697efe701e1b3db8ff17688e6cbaf35d5baa2a12099d694c70addf286ed09c3db82eb0983dff8f30396c980f903819ffdd101f3f8cdaf6ef180a15e00050c8001fb808b03000901b601a3eddd03000601b60195f971dae725f3cd20a1dd16defb0e000701b601b98702000601b601812097220ccd06001a01b6019001020000108702000cd32abf098613b8d5afd28508eb9b95d3eb06bdc78ff0d702f989879bf901e29f84aaaf76c182a2b135ef8183ff20a980cf990ae3809ab309c89fe1f50988869ded03988acba70382d7b4cf01f4ece0b15a000a01b3018cccd503000901b301a6afc303000601b301d6a77290f92685d320a1dd16e9e50e000701b301bad902000601b3019f2097210cd306001a01b3018601020000000cd52ac1098613bbdef1b39308ecce84fffd06becaa5e6b102f9c4d6ffff01e2c2e7b39976d3e0ea8735f7c3a4c920ae8ee2df0ae4daa0f509c9e1aca30989bdd4eb0398cb8ee1038394c6f901f593bc8757000a01b30192bbc303000901b301a79ae503000501b30187ebe172a2ff268bd520a1dd16edb30f000701b301bb9f02000601b301a92097210cd506001901b30110830200050686010cdb2ac7098613c4fbb6d6bd08f0e6d384b306c1d3e7c7bf02faf7c6ac9101e3ae90cdd7778bfcc18936918a86a720bdb99db10ae9e8b4bb09cea68bad098de3f9e5039a8cd98f0384cbfdf701f687cf8951000a01ba01a4888d03000901ba01a9dccb03000501ba0188ac8f72d991269ddb20a1dd16f89d0f000701ba01bcf102000601ba01c72097210cdb06001a01ba01f9010103000701ba01eb02000ce52ad1098613d4aaffbc8308f7e4ffe18d06c6e3d5948102fda1d5a0af01e4e0fff9e977e9d5a7b736bbd5a99920d6ffff8f0af2aad58509d5edff930994f98cdb039ccfaab10386fdd9c901f7c999b754000a01ba01c1b2b303000901ba01adf4f503000501ba018997b173b3af26bbe520a1dd178aa30f000701ba01bfcf02000501ba013ff92097210ce507001a01ba01ea01020000010700810fcd02000cf92ae5098613f38a91878f0985e1d99ac106d183b0ad850381f5f388eb01e7c6ded28d79a586f4933790ebeefd218a8dc2cb0b83af969909e4fde6df09a3a3b2c703a1d4ccf5038be190ed01faccae935e000901df0125fc86ff04000901df01b6a5c903000501df018aedf574e7eb26f7f920a1dd17aeaf0f000701df01c58b02000601df01dd2097210cf906001a01df01cc01020000120612121e0f2f0a03070203060201140005039201090332031514040c1f04011105030e000b0392010cff2aeb098613fca6d6aab90989faa79ef706d48cf28e930383a8e2b4fd01e8b287eccb79dda2cb9537aab2d0db2199b7fd9d0b88bda9df09e9c2c5e909a7c9d7c103a39697a3038d98c7eb01fbc0c19551000a01b3018dd3c903000901b301b8e7af03000601b301aea3759dfd2789ff20a1dd17b9990e000701b301c6dd02000501b30140fb2097210cff07001a01b301c30100050391010d832aef09861482b9d9ecd5098ce085f79b06d6939df9c70384a081fd8901e8f9cdfe9f7a82dfdac137bbb791ef21a3d4a4a90b8bf1b6e309ecc5dac509aab8c5bd03a4979e97038e92ecbf01fc8df8c1018cc599c541cafaed2699b1a55e000901de01babdf303000601de01d99775c28927968320a1dd17c0b50e000701de01c7e902000601de018f2097210d8306001a01de01bd010100000e01040d241818200b02031202010301100000001202011811072d0201180e0713090e28000a01b9010d852af109861485c39bcde3098e92f5a3ad06d796b3efa10384dbd1e18f01e99db187897a95bea29737c3f9b2b921a8e2b7ef0b8dcbbda509ee87a4f309abeffcbb03a4d7e1d1038ecffee901fcb4d49772dde0b941cafaed249ec5db11f1c4b509afa3eb05bba99502c789e3018beed175d48f279c8520a1dd17c4830d8d8906b9f903c8af01e1a175ff41992097210d850add0a950983038101e701a5694d372321150f0b07050301130fbb010101af00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block91 (.nil))
      27 1930 0x11fd02000bd529c109861df0fcd6def511f6fe80ec93089396aef6fd05fcffaaf9b102dbdce4fcff01d0d1a2fe996da4bcff8731d6b2ffc91de784ffdf09f7d6fff508e8fc95a308ade295eb02f8a9b1e102e4cbb1f901e1e5d1875b000601d301a8d6e5229b84c313b9d1ed0b000501d301f1c9e503000501d3018ee16d83a1238ad520a1dd1586b30e000701d301989f02000601d301a92097220bd506001a01d301fc010200000203181718050d0202032c04100503011016000707cb0111ef02000bdb29c709861e80ac9fc4bb12809ac68fbd0897aefcfbb3068088ecdabf02dd8fd4a99101d1bccc98d76ddcd8d68931eff9e1a71df6afbab109fce593bb08edc0f4ad08b288bae502f9eafc8f02e682e8f701e2d9e489018cc599c547cdaecb22acd18d13c3d2c36c000501ba01f48bcb02c789e37dcf8f6d83a1239cdb20a1dd15919d16000701ba0199f102000501ba013ac72097220bdb07001a01ba01ee01000501ba01d302000be729d309861e9f8bb18fc71292d3d0d691089fe099849f06869bf09cdb02dff5b381b501d3939ecdd36ecd90848d32a387a4e31e9584afd50a8781bac708f6cab2c108bad584d902fcee90eb02e8f1d6f301e4c28a8d67efbee35e000501ba01cfeaa103000901ba01f98f9702c789e37ecfeb6d83a123c0e720a1dd15a6f116000701ba019d9502000601ba01832097220be706001a01ba01d20102000011b902000bf329df09861ebdeac2dad312a58cdb9ce508a891b58d8b068caef3def702e2db91d9d901d4e9f182cf6fbdc7b29132d694e89f1eb3d9a4f90a919de1d308ffd3f0d508c3a1cecd02fff1a5c702ebe0c4ef01e6aab09168d98a9f41cafaed22f383b56c000801b70104fe92e302c789e37fd0c76d83a123e4f320a1dd15bcc517000701b801a0b902000601b801bf2097220bf306001a01b801b801020000000bfb29e709861ed2a9f98cdb12b1b2e2a19d08addcf2bdd30690bbcbb5df02e4c9d0e9f101d5f8fda5f77088c1d0e932f89deac71ec891f3910a9885fbdb0985da9a8d08c8ffaac50381f3b3af02edd58e9701e7c59ee9699fbcc761000501b8018abeed03000901b80181bfeb03000501b80180a6af6d83a123fcfb20a1dd15cafd0f000701b801a2d102000501b8013be72097220bfb07001a01b801a7010006039e018729f309861ef1898ad7e712c3ebece7f108b68e8ec6bf0696cecef7fb02e7afafc29501d7cfcfdaf370f8f8feed33ababae831ee6e6e8b50aa2a2a2e7098ee3d8a108d1cbf4b90384f6c88b02f0c3fc9301e9adc4ed6a8988835a000501e601add88103000901e60186c3b703000601e601a78b6d83a124a18720a1dd15e0d10e000701e601a5f502000601e601a32097220c8706001a01e6018f01010000300c18180f0401010201180f09020a020a0112000000010f2126051d15020115010101010e2a000b068b018d29f909861f80b8d3bdad12cd88b28b9b08baa6dccaf50699d890d98902e8e29eeea701d8baf8f5b171b194d5ef33c4f28fe11ef691a3870aa7b0b6ad0993a8b7ab08d5f299b30386b892b902f1fbb39101eaa1d7ef6abdede15a000501b801bfa4cb03000901b80189859d03000501b80181e7b96d99a724b38d20a1dd15ebbb0f000701b801a7c702000601b801c12097220c8d06001901b8011183020005068b010c9129fd09861f8ad8aed6b112d39bb5cdb708bd8cbba399069bdebcc4bd02e9d9beb6b301d982bf878571d6d1e59b33d5f6d0f51f80adca930aaae4c3b10996abcc8708d8e187af0387b999ad02f2f5d7e501eaef8f9b6ae186f55b000501bc01cb82a703000901bc018adbe103000601bc0192ad6dbdb324bf9120a1dd15f2d70e000701bc01a8d302000601bc01d52097220c9106001a01bc01fb0101000001070081000c972a8309861f9a87f7bbf712dcb7faf0e108c1a589a7cf069ee7fea5cb02eb8cade2c501d9ede8a1c3728eedbc9d33efbdb2d31f8fd884e50aaff2d6f7099af0ab9108dd87aca90388fae3db02f4ad8ee301ebe3a29d6b95ecd365000501bb01dccef103000901bb018d9dc703000501bb0182d2db6df3c524d19720a1dd15fdc10f000701bb01aaa502000501bb013cf32097220c9707001a01bb01ef0101000010e102000c9f2a8b09861faec7adedff12e8de81f59908c6f0c6d89706a2f4d5fcb302ecfaecf2dd01dafcf4c4eb72d9e7daf53491c6b4fb1fa490d2fd0ab6daf0ff09a0f6d4c908e2e588a1038afcf1c302f6a1d88b01ecfe90f56bdc9efb64000501dc01f48aa903000901dc0190cacf03000601dc01a8c36ebbdd24e99f20a1dd168bf90e000701dc01acbd02000601dc019b2097220c9f06001a01dc01e00102000012171b1c13050210010401010c00000048140a130401230d17020a20000a01bf010ca32a8f09861fb8e789878312eef185b7b508c9d6a5b0bb06a4fb81e7e702edf28cbae901dbc4bad6bf72ffa4eaa134a2caf68f1faeacfa890aba8efe8309a3f9e9a508e5d3f69d038bfdf8b702f79bfcdf01edcbc8a16bffb88f41cafaed23ffe88511f1c4b509afa3eb0592a19302c789e30183d3b76edfe924f5a320a1dd1693950d8d8906b9f903adc901e1a175ff3daf2097220ca30add0a950983038101e701a5694d372321150f0b070503011310d9010101b5002d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block92 (.nil))
      27 2385 0x1f04300116020e030730021402010e0009039c01ad02000b9328ff09861cc7f1b681f31191c486e7c50c9ee7bbdc9f07e587d4c6ab05db96d7cd9702ccad9c97b901c7b4dddaef68ba8cc1f12fbda8ccbf1cbeb1fad909bfbba8f308b787ffb507febcffad02e7d7ffe702d4e9d58f01d7e7fff160000610f001f7fffb20d9ba9513cfa2f309deb9a504d5f68302d3f8ad77cae76d83a121c49320a1dd148fa50d8d8906dab703869901ea8f75ff37df1ebf230b933b001a01c501ac01020300060b830113a702000b95298109861ccd81a3ceb51194cdc8c8d30ca180c68fa907e6bac3f2bd05dc99edc2f102cce8ebfbbf01c7d8c0e3d968cceb89c72fc5eaed891cc3c08e9f09c195afb508b8c9c9e307fff4b6ab02e898c3a102d5a6e7b901d88edbc761000601d70184f3ed20dfa98313d2e5b509e098f304d6e1a502d4b5ab77e0a16d83a121ca9520a1dd1492f30d8d8906dbd10386df01eab975ff37e91ebf230b953b001a01d701a6010200001f0101011102051a18131720130413000801eb01139b02000b99298509861cd7a0fee7b9119ae0cc8aef0ca5b2daf5bd07e9a0a2cae105dea099aea502cde08bc3cb01c8a086f5ad68f2a898f32fd6efae9d1ccddcb5ab09c4c9bcb908bbccdebf0882e3a4a702e999ca9502d6a18c8d01d8dc92f361000503aa01489edbd120eb86df13d9eab909e3d88f04d8b7e902d5afa7788b956d83a121d69920a1dd149a8f0d8d8906de850387eb01eb8d75ff37fd1ebf230b993c001a01e9019a010200001012021206151b17140203210408031400050dd4010c050603012b04191719082404010e000c0dec019f298b09861ce6d0c7ccff11a3fd91ae990cabfdfa8edb07edb8f0cf9705e1a9db8fb302cf92faefdd01c98bb08feb69aac3eff52ff0b68ffb1cdd86effd09c9d7cfff08c091bdc9088789c9a102eadb94c302d7d8c38b01d9d0a5f562f5f9fb44dec0cf20fcd3a912dfcbe709e8f6f904daf9cf02c789e378cbc36d83a121e89f20a1dd14a4f90d8d8906e1d30389bd01ec8b75ff389b1ebf230b9f019c001901c101138902000502ff01f302000ba7299309861cfb8ffdff8711b0a398b2d10cb4e2a3db8307f384adffdf05e5b6b2e69b02d181b9fff501ca9abcb39369f5be8ecd3092bf92a31cf1bfbe9509d0bfea8708c697e781088ce7a59902ecdda2ab02d9cd8cb301daeb94cd60000601be018fb5d721948ee112ecf7af09eff5b104dea6d713000501be01a1ab6d83a12280a720a1dd14b3b10e000701be018bd502000601be01c31ebf230ba706001a01be01f201000602ff01ab299709861d85afd9988b11b6b69bf4ed0cb994b8c19707f5ea8cd88305e7bcded1cf02d1f8d9c88101cae282c4e76a9afb9df930a3c3d3b71cfbdbe5a109d3f3f78b08c99afbdd088fd6939502eddea99f02dac7b18701dbb8cbf95c000601c101a7f09b219fecbd12f3cd9309f3b4cd04dffd9b13000501c101cc9f6d83a1228cab20a1dd14bacd0e000701c1018ce102000601c101d71ebf230bab06001a01c101e701000505f601e302000bad299909861d8abfc6e4cd11b9bfddd5fb0cbbadc2f4a107f79cfc849505e8bff4c7a902d2b4a9ac8701cb85e5cdd16aadd9e5cf30ac85f4811d80e9f8e709d5cdfdcd08cadcc68b08918dca9302ee9eecd902db84c3b101dbdfa7cf60000601be01b48dbd21a5dbab12f6f88509f5949b04e0e8bd02c789e379e1d96d83a12292ad20a1dd14be9b26000702fd018da702000502fd0138e11ebf230bad07001a01be01e201000602fd01b3299f09861d99ef8fca9311c2dca2f9a50cc1f8e28dbf07fbb5ca88cb05ebc9b6a8b702d3e798d89901cbf18ee88f6ae5f5bcd130c5ccd5df1d9094b3b909dadc919308cfa1a5950895b3ef8d02efe0b78702dcbbfaaf01dcd3bad15c000501bf0145d8e5a321b7a7f51380f8db09fab38504e3aaa302c789e37aa2876d83a122a4b320a1dd14c9850d8d8906edd7038ef901efaf75ff38ff2097230bb33c001a01bf01d1010100000107008112b302000bbf29ab09861db8cea1959f11d595adbff90883e6e691b705f1dcb9ead302d6ccf7b0bd01cdc7e19d8b6bd6acead530f8da999b1daee9a8dd09e4f8b89f08d8aae3a9089e80b98102f2e3cbe302dfaae8ab01debbe0d564000601b801a294ef21dac1891394fa870a84f0d904e8adef02c789e37ba2e36d83a122c8bf20a1dd14ded926000701b801929d02000601b801bb2097220bbf06001a01b801b201020000000bc929b509861dd29dc593e911e4c4f6a5bf088ae592ee9105f6eca7b79502d8f786a4db01cefad0c99d6cb485d18331a3a5bc8d1dc8b08abb09edbad8e908dff2d78f08a595cbf702f5a69d8502e1dcc3fd01dffdab835d000601bb01dfa79921f7ebaf13a5d0c10a8dcedf04ecc69913000501bb018e856d83a122e6c920a1dd14f0df0e000701bb0194fb02000601bb01ed2097220bc906001a01bb019901010000129502000bcb29b709861dd7adb2e0ab11e7ceb886cd088c98829aa305f7efbdacef02d9b2d688e101cf9eb3d2876cc6e498d931abe7dcd71dcdbe9e8109ef94dfab08e1b4a1bd08a6cd82f502f5e6e0bf02e299d6a701e0a486d960000501bb0146ebc4bb21fdda9d13a8fbb30a8faead04edb1bb14000501bb01a3bf6d83a122eccb20a1dd14f4ad0e000701bb0195c102000501bb0139f72097220bcb07001a01bb019401020000128b02000bcf29bb09861de1cd8df9af11ede1bbc8e9088efde0f2c705f9f5e998a302daa9f5d0ed01cfe5f9e3db6ceca1a88531bcec9deb1dd7dac58d09f2c8ecaf08e4b7b69908a9bbf0f102f6e7e7b302e393fafb01e0f1be8560000601fc0183feff2289b7f913afd1970b000601fc0187ff02000501fc01ceb36d83a122f8cf20a1dd14fbc90e000701fc0196cd02000601fc018b2097220bcf06001a01fc018a0102000005140413030112020517250c04090b14000514010901010318153318060a05030c020a0110110007160101011c1107040266102c181205020e0f000a01bf010bd129bd09861de6dcfbc5f111f0eafda9f70890b0d09ed905faf8ff8dfd02dae5c5b4f301d089dcecc56cfeffefdb31c5aebeb51ddce8d8d309f4a2f2f108e5f980c708aaf3a7ef02f7a8aaed02e3d18da501e19899db018cc599c547909ca1228fa6e713b2fc8909afa3eb04eff3a102c789e37ce3ed6d83a122fed120a1dd14ff970d8d8906b9f903979301e1a175ff3a952097220bd10add0a950983038101e701a5694d372321150f0b07050301131285010101b5002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xfc50212011e2c151f06020d020e0c0c1000052001c10100052001bd02151b17012d1b040d0403050502070201010212050200000f9d1b0005060197010005060195020100000f870700050601f90100050601f70100050601eb0100050601e10100054101d902130402012e02180b0402020201012a070c010602030116050200000ed3020b08071c2c1103010314010318040c01060212050ed13600052101cb0100052101b902080201012b160771060110042a09010110050eb7020300000eb11c00050601ad0100050601ab020100000e9f02010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block94 (.nil))
      36 207 0x1191020100001185021f1d1c140f091816020d050302020e1800053d01fd0100051f01f30213040118112f011b1b0a080202040e0510f10203000010e31a00051e01db022d0310081107180c0b01260a050c0206100502000010cd1900050601c50100050601ad0100050601a701000506019d0100050601990100050601930100050601890201000010850700050601fb020100000fed0226020715041818180b130f031403010110050feb020300000fcf0202064657170c01071114041404010e050fcd02033700470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_02Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1373,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block95 (.nil))
      36 226 0x13bd0200051d01af02161e15020d23011f0b0506140c0513ad1200051f01a902010000139f02220c0818150119190c01010406010e05139b02030000138d02090716022a1e04121314030602010e0502000012f53600050601eb0100050601e50100050601d50100050601b501000506019d01000506019701000506018d02010000128902040d050218142f04010e1b070c06030410051287020d0804111f3002170213040a04040107100504000011ff3400051b01f102021817017809221f0c0b0a0511ef0203000011d51600050601bb0201000011ab02010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1373,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xfc7020b0505041b1711081601010e150a0c080701121600051c01c10100051c01bd02180e031b110c0d04063a010608010e050200000f9d170005060197010005060195020100000f870700050601f90100050601f70100050601eb0100050601e10100056701d90213060303160328080b0d290b0508070110050200000ed30224180c111b040414030807070c050ed12a00051b01cd020a0d0219102d040302012c051007010110050ecb1600051701b90229260614330e0301030201020c050eb7020300000eb11800050601ad0100050601ab020100000e9f02010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1373,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block97 (.nil))
      36 208 0x1191020100001185020202031008150312710a1428050b1700063901ff0100051d01f3020d0508180816162a021818010c0510f10203000010e31800051c01db02060f031031190302010c2d0d02010e0502000010cd1700050601c50100050601ad0100050601a701000506019d0100050601990100050601930100050601890201000010850700050601fd020100000fed02020c110c0a0101181105010118181106010112050feb020300000fcf0207030301181301042b020307112b0201010212050fcd02033d00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1373,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block98 (.nil))
      36 255 0x13bd0201000013b1021d0102120a130125041f0e06030a010f100513ad1d00051901ab020b1b181303323d0a0106111918010e0513a914000519019f020502250803741c0e0922010c02010e05139b02030000138d0203040202020110071918581002262110100502000012f73200050601eb0100050601e50100050601d50100050601b501000506019d01000506019701000506018d0201000012890214063b0d0b013c020608050201010e051287020116021802090b6d0704022d03120601100504000011ff3200052101f1020b16030217012906200f02020e020601100511ef0203000011d51c00050601bb0201000011ab02010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block100 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_02Block69 (.cons (rankEight1155Head1301component_02Block50 hcut01) (.cons rankEight1155Head1301component_02Block59 (.cons rankEight1155Head1301component_02Block56 (.cons rankEight1155Head1301component_02Block53 (.cons rankEight1155Head1301component_02Block78 (.cons rankEight1155Head1301component_02Block79 (.cons rankEight1155Head1301component_02Block86 (.cons rankEight1155Head1301component_02Block85 (.cons rankEight1155Head1301component_02Block89 (.nil)))))))))))
      25 1172 0x13ef0215300b160f0216190101050b08010e12000b210113ed020d0309012907110711071811040201021601120513eb02030000001e000b04eb019329b109861dcd82d9a1e111e1b4e8e1870cd7eeefb3850889afa3fdc905f5e6f8a0ad02d8bab6d4c301ced6a0e5f56ca0fef2ab319ad0f9e51dc396fca309ebdcfee108deadedd707febcffad02f4e4cf9d02d4e9d58f01dfd5fcab019288dbab4ac7a9b921f1eff714aadce10ad3aabf069998e902f3e8d77bf89d71a88f64ccb921c49321b88f148fa50992cb018e000501c1019901000601c101df1ebf240b9306001a01c1019901000601c1019529b309861dd2aab882d711e4ccd4e8810cda92988193088ae8d58caf05f6eef1cdab02d8f89caee501cefbaacfa36cb4b4e6bd31a3baf4b31dc8bcf98509edbefdd708dff6beb107fff4b6ab02f5a7bfbb02d5a6e7b901dffe8cbd0192a2f5bd4ad4d9bf21f7fa9114aeafd70ad59f89069aa78f02f4abb17c8ebb71bcb964debf21ca9521b88f1492f309949d068ed10386df0194000601bb01e91ebf240b9506001a01bb019301000603a4019929b709861ddcf9f5c4c311eafcacf5f5088ddbb7a9fb05f8fee4a7a702d9f3e7e3a901cfc5bea1ff6cdba0cee131b58ee9cf1dd388f2c909f182fbc308e387dfe50882e3a4a702f6ad9ff702d6a18c8d01e0ceace10192d7a9e14aefb9cb22848ec514b5d5c30ad9889d069cc3db02f5b0e57cbaf771e58d6582cb21d69921b88f149a8f0997c1068ed10387eb018e000501e90137fd1ebf230b9907001901e9011289010100000e05191b011716161c010c01040201010301120000001103011734170101090d1a1701010e2b000a04d1010b9f29bd09861decf191e7a511f4c3f18ae3089287cad6ad05fc96d0aea102dbad98f28f01d0b4dbde896d95c2ab9731cfccd9b91de2fae8ef09f6a8f8a508e7e1d1f3088789c9a102f7f5f0d102d7d8c38b01e1c6dd970193a5f8974b97c9dd2296ad9314c0cea50adee5fb069feecd02f6f8f37cfdd172a28b65b8dd21e89f21b88f14a4f9099cb7068ed10389bd018f000601bb019b1ebf230b9f06001a01bb01f901010000000ba729c509861e82908ceafd1281a3a1a6cb0897ed8f91c50680b6b5e29902dda4afdb9701d1c98383c16de399fbdf31f2f4c3f11df892dbf709fdb0f3fd08ee8494db088ce7a59902fa81b1c902d9cd8cb301e2e79ddf01948ee0df4bcd89f522aed5fb14cf99fd0ae6b8a306a4a7e502f983db7dd6c972f3b36680f52280a721b88f14b3b109a2ff068ed1038bd50195000601d401c31ebf230ba706001a01d401e501010000130401130f0e09241b16020c09040e14000701c30111dd02000bab29c909861e8cdfcaace91287d2f9b4bf089adff1af910682c6a8bc9502de9ffb8fdb01d29396d69d6e8a85e4833284c8b98d1e82ded5bb0a80f4f1e908f195b68f088fd6939502fb87928502dac7b18701e3b7be830194c395834be7ea8122baeaaf14d6bfe90aeaa1b706a6c4b102fa898f7e8385739c8766a581228cab21b88f14bacd09a6a3068ed1038ce101d5b96fe738d71ebf230bab0b8f0a950983038101e701a5694d372321150f0b070503011311dc010201bc002d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_02Block101 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1301component_02Block100 hcut01) (.cons rankEight1155Head1301component_02Block93 (.cons rankEight1155Head1301component_02Block96 (.cons rankEight1155Head1301component_02Block99 (.nil)))))
      14 767 0x1f1e01c90201000014890201000013e902010f000e06a20114c502000ae528d109861bd284dda28510cae99eae830beca6ccc5b907c4f5d3cf8d05c3cddfba8103f9b7c4979302c1d1f19aaf01c0fdf78fe9658b8dd1b72df9b4df991bc8ecb98f0998a493850894a3d19307ddc28edb02dc8bf0b102c9ebafc901d0edc3b7018dae828d45cf96bd1fd2c4b312fea98509f9839b05ffcfff02db989373ddb16dd4c961adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c96fe735f91ebf250ae501ab001a01c701c401000504cc010af728e309861c8093b7d2d710e6beee98810c8088aa919307d1bfbddcaf05cceaa4ddab048082e3b0b102c5eabf9ee501c3bff2dfa366b3e0d6bd2ec68984b31bf6ebe98509a7cecdd708a1f1eeb107eab4fdc902e0d0cfbb02ce91d4c301d3c9fcbd018f99edaf46c3a9bf2087aa91139dffd70a89cf890689d0d502dfdbb1759ebb6f8bc362cfe520eff720a1dd13dce108fbcf06b9f902fec5019b000501c40136d31ebf250af707001901c40114850101000013e502000b8128ed09861c99e2dbd1a110f5eeb6fdc70c8b85de90c507d8bdeab98905d1fa92a9ed02c894ce938301c4f2e28bb56791b9bceb2ef0d4a7a51c90b2cae309b090eea108a9b9e29707f1ca90bf02e393a0dd02d0c3b09501d58bc6eb01909cf0894783ecf920a4d4b713afcca10a92eaff068f989302e29d977689dd6ff19563aa83218e8120a1dd13eee70983e906b9f90381a301e1a16fe737851ebf240b8101ab001a01c101e40102000013b902000b8f28fb09861cbdd1dae8ef118bb183a5a90c9ab5a6f68b07e2a1f5ee8705d990abe1e302cbb5fccfad01c6ed97c99b6894cfb2c52faca48bab1cb495d3cd09bc879bef08b484ead907fbce91b102e6d6f8f302d3efb0bb01d79ac8c5018cc599c547de989720cddcb913c89def09dafa8904d49fbf02d2feb1779ff36d83a121b88f20a1dd1488890d8d8906d88303858d01e9bb75ff37cb1ebf230b8f0add0a950983038101e701a5694d372321150f0b070503011313b8010201c400190101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1301component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1301component_02Block101 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] 1453 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] 1369 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1301component_02_closed hcut01)
