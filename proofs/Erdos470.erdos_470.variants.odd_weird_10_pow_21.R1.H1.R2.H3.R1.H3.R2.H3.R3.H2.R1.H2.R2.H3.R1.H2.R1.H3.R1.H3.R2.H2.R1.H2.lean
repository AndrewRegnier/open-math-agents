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
  private theorem rankEight1155Head1301component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 539 0x1512010100000d83020107000902d1018902000cd52cb7098603bd96ffe191028b8de6a0d7018bf4f8ce893fccb6e9a72694a0f2b10cdc8afbbb0ba5b0ccad0989bdd4eb03e1e5c48f038394c6f902a189dc890183b2fba74db7a7e529a5faef158f8aed0b87f3b30583cbdd038293eb01a0978f72a2ff268bd52685d316edb370000701a201bb9f02000601a201a91ebf1e0cd506001a01a201880102030006029401bd098603bee9f5a0df028c8cace0b9018cb79dc4e73feac7cde926a6aafbbf0ce28ea9950baaddb283290006029401e3c9e68104000702940192d6e70183f19be9080005029401b9c3a1030012029401e38102000702940185d3020019029401d30100170294010d81020008029401091e0138090403302005070201011701170a080701121300081a010d8102010202021b4402010c011d1804040e05021400062d01090204020202010101170c0d090f090e420301020101160000000f0d036523011404030404020c27000a01a9010cdb2cbf098603bfb0c8f1e9028cb6def7bf018ccdb7e9a13ff4d3c78f26acb291890ce490db830bacc2e4a5098de3f9e503e496a1b70384cbfdf702a2c0c7a1018486898f4ddbffcb29c08a9715998bc30b8d929d0585fcd30383cae501a0fcb772d991269ddb268bd516f89d0d8d89068ed103bcf101d5b96fe73fc71ebf1e0cdb0cd50a950983038101e701a5694d372321150f0b07050301130cff0101019f000f0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 805 0x930010501fc010506018f01001c30010d9d020005060197020103000502f70101010005049c010100000d830206001606d1010ccd2ca5098607c8c5b3d38503b89fc682eb028892f6e88d018aaebe9e933ef29ca4fd25de90fccb0cca85d4990b95aeb8df0983dff8f303dcba92f503819ffdd1029defd8930181f8cafd4d86b2dd28ebb1951581dfa50b80f4fb0580b59503809ff3019eb3f571dae725f3cd25e7c916defb73000701ab01b98702000601ab01811ebf1f0ccd06001a01ab019b010100000d9502000cd32cab098607cc92c7a49b03b9f194e1f5028990d9a193018af0aee0cd3f9095a0a325f08ce0950cd084a0870b9ad781810988869ded03de9d80ab0382d7b4cf029ef7e6cd0182b6baa34dab8ac328feea8b158bdffb0b8693e50582e68b0381d6ed019effab7290f92685d325e7c916e9e57c000701ab01bad902000601ab019f1ebf1f0cd306001a01ab019401000501ab019302000cd52cad098607cdaca394cd03bab784aca30289bacfb495018b86a9cc8b3f9a92f48525f68bac830cd283e4810b9cb9eeb70989bdd4eb03dee8cfbd038394c6f9029fa5968b0182cb8a854db7a7e52985a7dd158f8aed0b87f3b30583cbdd038293eb019f98bd72a2ff268bd525e7c916edb376000701a501bb9f02000601a501a91ebf1f0cd506001a01a50192010200000d8d02000cdb2cb3098603bc88d38bad028ab8b1ed9b018bc89a8ec53fb88befab2688878fcd0cd882afef0ba1e2b6d9098de3f9e503e0cbbcf30384cbfdf702a0ada4c5018388f9ab4ddbffcb2998e0d315998bc30b8d929d0585fcd30383cae5019fe3f372d991269ddb25e7c916f89d760007019c01bcf1020006019c01c71ebf1e0cdb06001a019c018c01020000000ce52cbd0986028c8a80cca5018cb680a7fb3fea80929526a6808af30ce28083d10baad0d9e70994f98cdb03e3c5c8cd0386fdd9c902a29091fb0183f088954e9991f529b994ed15a9e1fd0b95f0a30589f8ed0385fbdb01a0e1cd73b3af26bbe525e7c9178aa30d8d89068ed103bfcf01d5b96fe73ff91ebf1d0ce50cc90a950983038101e701a5694d372321150f0b07050301130d810101019f00170101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 1006 0xda30200051e019f0211011707110672050218180506030a0110050200000d991900050601970202000605f2010100000d85020107001401010706f701a302000cc92c9f098607c4f8a081ef03b6cdf7a3e102879594af870189eccddbd93ed4a3a9d725cc9599810cc48788ab0b9085f0bd0980f18af703dad7a5bf0380a5d8fd029ce7c9d90181badbd74cedf89928d7f89f14fb89c10afdb5df04fee9f102ffa5f7019de8bf71b6db25e7c925e1c716d7df0aa7f1068ed103b7fb7f000501d3013eed1ebf1f0cc907001a01d301a201020000100b0d1303010d1d040208020a030201100000000103210c1701911a01120201010c27000a06c7010ccd2ca3098607c7aba6edcb03b7d9c09ac50287e8f3a9c3018a98bcb49d3ee89bbad325d890bce50cc885bef70b93cb83910983dff8f303dbeeabdb03819ffdd1029dc29a9d0181e3f4d34d86b2dd28e4f1bb1581dfa50b80f4fb0580b59503809ff3019e9adb71dae725f3cd25e1c716defb73000701a801b98702000601a801811ebf1f0ccd06001a01a8019d01000601a801d32ca9098607caf7f18f9503b9aaedccdb0288e6c1e19d018adaa2b9833f868fd48d25ea89b2bb0cce8390e90b98f2df8f0988869ded03ddd0f5850382d7b4cf029eca93830182a1da8d4dab8ac328f8a7a5158bdffb0b8693e50582e68b0381d6ed019ee6857290f92685d325e1c716e9e572000701a801bad902000601a8019f1ebf1f0cd306001a01a8019701010000000cd52cab098607cc91b4c58303b9f0d2888d028990b19ebb018af099e5a53f908bdccb25f08784ad0cd082ac8f0b9ad5a8b90989bdd4eb03de9cb893038394c6f9029ef7bba50182b6a6cb4db7a7e528fee3f3158f8aed0b87f3b30583cbdd038293eb019eff9372a2ff268bd525e1c716edb379000701a501bb9f02000601a501a91ebf1f0cd506001a01a50195010100000d8f02000cdb2cb1098603bbc1ffbaa3028a8dffd695018bb1ffea8b3fadfff6852681fffa830cd5fffe810b9ffd84b7098de3f9e503dfff81bd0384cbfdf7029fffb48b0182f48c854ddbffcb299299dd15998bc30b8d929d0585fcd30383cae5019fcabd72d991269ddb25e1c716f89d76000701a301bcf102000601a301c71ebf1e0cdb06001a01a3018e01020000010700810d8502000ce52cbb0986028bdfad88ab018c9fd4c7b53fdfeca0bb269ff493bd0cdffc86bf0ba8e9f3890994f98cdb03e2f8d1830386fdd9c902a1e1fdb50183db8abb4e9991f529b2c8e315a9e1fd0b95f0a30589f8ed0385fbdb01a0c88373b3af26bbe525e1c7178aa30d8d89068ed103bfcf01d5b96fe73ff91ebf1d0ce50cc70a950983038101e701a5694d372321150f0b07050301130d84010201a600170101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block1 (.cons rankEight1155Head1301component_01Block0 (.nil)))
      14 642 0xd9302000506019101002126010101000501cb010101000502ea010100000cff02060011059f010d9102000cd32caf098607cec7f3cea703bafde38ca90289e588a0ff018b9cc7afe13fa4a0b8cf25fc93bbc90cd486bec30b9e9fc4e50988869ded03dfb596f70382d7b4cf029fd38de10182dffacf4dab8ac3298befd7158bdffb0b8693e50582e68b0381d6ed019fb1f77290f92685d325f3cd16e9e577000701a501bad902000601a5019f1ebf1f0cd306001a01a5019001000501a5018f02000cd52cb1098603bbc3e8f4cf028a8f8bdfc9018bb2c999d73faea1a2f9268293fbaf0cd686d3e50ba082fab30989bdd4eb03e080fe91038394c6f902a080cbd70182f4d0f94db7a7e52992afb1158f8aed0b87f3b30583cbdd038293eb019fcb9172a2ff268bd525f3cd16edb370000701a501bb9f02000601a501a91ebf1e0cd506001a01a5018e010200000d8902000cdb2cb7098603bd95faadc1028b8d969ba7018bf4ced7b93fcca3e1f7269495bae10cdc8793cb0ba5ad9b9d098de3f9e503e1e4b3df0384cbfdf702a18985b90183b2d3f74ddbffcb29a5eebf15998bc30b8d929d0585fcd30383cae501a096df72d991269ddb25f3cd16f89d760007019c01bcf1020006019c01c71ebf1e0cdb060019019c010d8801020000000ce52cc10986028cdfa7d499018ce2d7e9873ffea7f5c926b297f9df0ce687fdf50bae9ea7a30994f98cdb03e4dfb7e10386fdd9c902a2ecbb8701849a83c94e9991f529c6ad8115a9e1fd0b95f0a30589f8ed0385fbdb01a194e173b3af26bbe525f3cd178aa30d8d89068ed103bfcf01d5b96fe73ff91ebf1d0ce50ccd0a950983038101e701a5694d372321150f0b07050301130cfd010101a000190101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1164 0xdad0200050601ab0100050601a50100051a019f021702032d320d150f0b01010c0c050200000d9d1500050601970202000608bd010101001101010b04ad01c72c97098607c09292aab703b4b6e5b6990285edd6ba8f018994f0aad13eacb387df25b49ed1b90cbc8a9b930b88fbcb9508ffb9d3f903d8a9998702ffe8c6d3029bb2a8d10180e8a9df4ce1daf728be85e714f7decf0afbd69104fe849f02fee8f9019d848771a4d525e1c725cfc116d4910aa69f75000501ab01b501000601ab01e31ebf1f0cc706001a01ab01ab01000506f701a902000cc92c99098607c1ab8cb0d903b4fca8c4d7028697b1f6810189aadd999f3eb6aaaeb125ba99b5b70cbe88bcbd0b8adda89b0980f18af703d8f4b8890380a5d8fd029bdfbb9f0180fcecb14cedf89928c4bfa914fb89c10afdb5df04fee9f102ffa5f7019d9d8971b6db25e7c925cfc116d7df0aa7f1068ed103b7fb7f000501ab013eed1ebf1f0cc907001a01ab01a8010200000da502000ccd2c9d098607c3dd80bd9d03b687aee1d30286eae8ede50189d6b6f6bb3eca98fbd525c68efdb30cc284ff910b8ea0e2a70983dff8f303da8af68d03819ffdd1029cb9e0bb0181a5f1d54d86b2dd2b8cd0c71581dfa50b80f4fb0580b59503809ff3019dcf8d71dae725f3cd25cfc116defb7c000701d701b98702000601d701811ebf1f0ccd06001a01d701a4010200000103012c05136f020b19170805020a0110000000060301011913010301018b050c0c1f0c06102b000a059e010cd32ca3098607c7a7eed08303b7d7f88d8d0287e7fba1bb018a97fdc2a53ee7feefcb25d7ffa9ad0cc7ffe38f0b93c5f9b90988869ded03dbecd3930382d7b4cf029dc198a50181e3b9cb4dab8ac32ba19399158bdffb0b8693e50582e68b0381d6ed019e9a937290f92685d325cfc116e9e573000701a801bad902000601a8019f1ebf1f0cd306001a01a8019d01000601a801d52ca5098607c8c0e8d6a503b89dbb9bcb028891d6ddad018aadeab0f33ef1f6969d25ddfa8dab0cc9fe84b90b95a7d6bf0989bdd4eb03dcb7f295038394c6f9029deeaaf345000601a201b7a7e52ba7fedf158f8aed0b87f3b30583cbdd038293eb019eb39572a2ff268bd525cfc116edb327000701a201bb9f02000601a201a91ebf1f0cd506001a01a2019b01010000000cdb2cab098603b9ee84c78502898ee99183018aefb0fcdd3f8fdc8a9325efeab9a50ccff8e8b70b9accedd1098de3f9e503de99cf9b0384cbfdf7029ef5e2dd46000501a5014ddbffcb2bbcc1b115998bc30b8d929d0585fcd30383cae5019efe9b72d991269ddb25cfc116f89d28000701a501bcf102000601a501c71ebf1e0cdb06001a01a50195010100000d8b02000ce52cb5098603bcc9d48fbb028adfb2bcbd018bdcd1a5e33fc1b0cbad268dd0ad9b0cd9f08f890ba3b5beef0994f98cdb03e191eaa50386fdd9c902a0d7bfe301a3f0bdc94e9991f52bdedb8f15a9e1fd0b95f0a30589f8ed0385fbdb019ffba573b3af26bbe525cfc1178aa30d8d89068ed103bfcf01d5b96fe73ff91ebf1e0ce50cc10a950983038101e701a5694d372321150f0b07050301130d8a010201a8001b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1339 0xdb70200050601b10100052401af02020301020401010117010a0e1106016908050101480116050200000dab1f00050601a30100050601a101000506019b020100000d91020109001e0b95010db702000cc12c8d098607ba95b08b8d03b1db95ede302849d8d8ed50188a7d081cb3dfadec6c52596b8ddc30cb292f4c10b8092f9f708fb93aeff03d5b0fdfd02feb18fd50299d0cbcb018081dcc54cbd83912ad5f49714edddf90af6b7a704fbd3a902fdb1ff019c86fd70eec325cfc125c3bd16c9a70aa1a9068ed103b5e30180000601a801c51ebf1f0cc106001a01a801b6010006078101c72c93098607bddf8bbedb03b3ab9cbfb5028599f7bfd30188e981d28d3e98baf6e325a8a3add50cb88be4c70b85b6b8c108ffb9d3f903d79292eb02ffe8c6d3029ad7d88d0180bf90e34ce1daf72aeab0a114f7decf0afbd69104fe849f02fee8f9019cd1eb71a4d525e1c725c3bd16d4910aa69f75000501d001b501000601d001e31ebf1f0cc706001a01d001af01010000040405151b150b040304410a01020e0000000d0403561b0c2209010101030c24000a0885010cc92c95098607bef7d4cff503b3f0c9affb0285c3c5cffd0188fee7c2a33ea2af86ed25ae9c9ddb0cba89b4c90b8797cdaf0980f18af703d7dd99e50380a5d8fd029b84dca30180d3cced4cedf8992af199cf14fb89c10afdb5df04fee9f102ffa5f7019ceae571b6db25e7c925c3bd16d7df0aa7f1068ed103b7fb7c000501ab013eed1ebf1f0cc907001a01ab01ad01000505b101a902000ccd2c99098607c1a8e6f2a903b4fba39187028696e1f0d10189aab3a2cf3eb697a78125ba8dfde70cbe84d4cd0b8ad9f78b0983dff8f303d8f3a7d903819ffdd1029bdee4cf0180fcc5814d86b2dd2afeecab1581dfa50b80f4fb0580b59503809ff3019d9cd971dae725f3cd25c3bd16defb76000701af01b98702000601af01811ebf1f0ccd06001a01af01a801000901af01a302000cd32c9f098607c4f2c2a5f703b6cba9e2d9028793cca1cf0189ebe4f3913ed3f3d79f25cbf8cdf90cc3fdc4d30b8ffdb5d50988869ded03dad4bcc70382d7b4cf029ce5f19149000601af01ab8ac32b93a8b5158bdffb0b8693e50582e68b0381d6ed019de7c77290f92685d325c3bd16e9e527000701af01bad902000601af019f1ebf1f0cd306001a01af01a201020000010700810da102000cd52ca1098607c68b8bb79103b790d6d39f0287bd9ab1f9018a81cae3a73edde7e7a925d1f1bdff0cc5fb94d50b91decac30989bdd4eb03db9fc3c1038394c6f9029d92f5a753000601a801b7a7e52b9a91e3158f8aed0b87f3b30583cbdd038293eb019e80c172a2ff268bd525c3bd16edb327000701a801bb9f02000601a801a91ebf1f0cd506001a01a801a001000502cd010cdb2ca7098607c9d4e6eadf03b8e0dda4f10288ba84e2f7018ac2fcb3e93efbc497c725e3dc8e910ccbf484db0b9782898d098de3f9e503dd80d8af0384cbfdf7029e9a81e946000501a5014ddbffcb2baecded15998bc30b8d929d0585fcd30383cae5019ecbaf72d991269ddb25c3bd16f89d28000701a501bcf102000601a501c71ebf1f0cdb06001a01a50199010100000d8f02000ce52cb1098603bbbbbdd7cf028a8a8bb4c9018baff9e4d73fad88e7f92681b8beaf0cd5e894e50b9fe7f1b30994f98cdb03dff7fb910386fdd9c9029ffb96d701a3bc89a54e9991f52bd0dcd315a9e1fd0b95f0a30589f8ed0385fbdb019fc89173b3af26bbe525c3bd178aa30d8d89068ed103bfcf01d5b96fe73ff91ebf1e0ce50cbd0a950983038101e701a5694d372321150f0b07050301130d8e010201a8001f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block3 (.cons rankEight1155Head1301component_01Block2 (.cons rankEight1155Head1301component_01Block4 (.nil))))
      17 108 0xdad0200050601ab0100050601a7010007480102022e091811060b1e01100607030e000648019d01000b48018d01001e4e010da30200051c019f02070a041b0c1c1803022804100f010e050200000d99170005060197010005060191020100000d85020109001f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1583,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1608 0xcbd2bfb09860a86c185eac707afb89df0a303aceb81f8ed0281a6cdfbdb0186e3bb90853da1c9b5eb24e0f8ed8d0ca0a8a4af0af0a8be9908f8a4c18303d08dbfb302fdb6eb810296bba6857ec9bfeb4ca4c8cd2a98bff914e788950af2f88b04fa888502fcb883019aa6b370cab725c3bd2599af16c28b0a9e85068ed103b4d70182000601ad01b11ebf200cbd06001a01ad01cb01010000000cc12bff09860a89ddc0999307b1e6d9df9f03adf4c088b10281f98cebb701878ed5fba93db59bb88724ecdda1d10ca49f8b9b0af3e6eecd08fb93aeff03d1a2a4ef02feb18fd5029794c9a97ef28a874cbd83912aa683ad14edddf90af6b7a704fbd3a902fdb1ff019ad7ef70eec325cfc12599af16c9a70aa1a9068ed103b5e30187000601b101c51ebf200cc106001a01b101c701000504b101c102000cc72c8509860a8ec897df8507b5acb3c5d903afc2dd9fd70282f4eb93810187cfbe9c9f3dd2d6bbb124feb3f0b70caa91a5bd0af984b79b08ffb9d3f903d381bd8902ffe8c6d302989abe9f4f000601a801e1daf72abaa8bb14f7decf0afbd69104fe849f02fee8f9019ba28971a4d525e1c72599af16d4910aa69f2a000501a801b501000601a801e31ebf200cc706001a01a801c001000605d601c92c87098607b6c3d1bd9703b087bca7b902839e8acaef0187e58bd1f13ddcbfbcbf2584a68ad90cac8cd8f30afae3cfb50980f18af703d3cbefe70380a5d8fd0298c78ff145000501d8014cedf8992ac18a9514fb89c10afdb5df04fee9f102ffa5f7019bbae771b6db25e7c92599af16d7df0aa7f1068ed103b7fb31000501d8013eed1ebf1f0cc907001a01d801bd01010000010303010301010a02150f1305541f04310c0b02140000000d0b0c1d150c08020119150316030e2c000a089c010ccd2c8b098607b8f28dac9303b190fab6fd0283f0c9bacb018890a6bd953df091bedb25908abf9d0cb083bfdf0afea1ffe90983dff8f303d4e0d5a303819ffdd10299a0b39546000601ab0186b2dd2acecdc91581dfa50b80f4fb0580b59503809ff3019beca371dae725f3cd2599af16defb27000701ab01b98702000601ab01811ebf1f0ccd06001a01ab01b901000503fe01b302000cd32c91098607bcb7e792cd03b2df97cea30284eca7e2950188d18ede8b3e8dccc28525a1e18e830cb5f5da810b83bfc8b70988869ded03d6bfedbd0382d7b4cf029aa6a88b49000601ab01ab8ac32ae2f2d7158bdffb0b8693e50582e68b0381d6ed019cb6bd7290f92685d32599af16e9e527000701ab01bad902000601ab019f1ebf1f0cd306001a01ab01b2010200000db102000cd52c93098607bdcf858a8b03b3a3f6d685028595c79a830188e6dc93dd3e97b5c39325a7d3a8a50cb7f18db70b859ee0d10989bdd4eb03d78aa09b038394c6f9029ad2f9dd4f000601a801b7a7e52ae9d4b1158f8aed0b87f3b30583cbdd038293eb019ccf9b72a2ff268bd52599af16edb327000701a801bb9f02000601a801a91ebf1f0cd506001a01a801b001000602cd01db2c99098607c194def0c503b4f293edab028691a5c1cd0189a7c4b4d33eb4f0c6bd25b9a9f78b0cbde3a7d90b8abca99f098de3f9e503d8e9b8b50384cbfdf7029bd8eed345000501a5014ddbffcb2afdf9bf15998bc30b8d929d0585fcd30383cae5019d99b572d991269ddb2599af16f89d28000701a501bcf102000601a501c71ebf1f0cdb06001a01a501a9010100000d9f02000ce52ca3098603b7c9ef94950287dfc2d8f3018a93c7c0ed3ee5fdcc8325d6e4fab50cc7cca8e70b9398a2a10994f98cdb03dbddb68b0386fdd9c9029db886ed4900050196014e9991f52b9fe28115a9e1fd0b95f0a30589f8ed0385fbdb019e958b73b3af26bbe52599af178aa3280007019601bfcf0200050196013ff91ebf1e0ce507001a0196019e01020000000cf92cb70986018bebcdd9a13fc897d78f2691db81890cdb9eab830ba4d094a509a3a3b2c703e1c5b1b7038be190ed02a0f6b7a101a284d2a74f93b6c92be3b38515cb8ef10ba7acaf06a0be93038addc701a08cb77dd9db26f7f92599af17aeaf0d8d89068ed103c58b01d5b96fe740dd1ebf1c0cf90caf0a950983038101e701a5694d372321150f0b07050301130d8901010000230711011d2803270405070506030101010112000000200201012e2c040c2105070f01020e01c000090d010d8302010400290101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block7 (.nil))
      23 112 0xdcd0200050601c90100050601c10100050601bf0100052201bb021103020131091b02010201062702070c0802010214050200000db31d00050601b10100050601ab01000506019f01000506018b020100000d850204030227030917100207101d030513011005021b002b0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block8 (.nil))
      23 118 0xdcd0200050601c90100050601c10100050601bf0100052201bb02481822030301040318100805020604010302010114050200000db51d00050601b10100050601ab0100050601a101000506018b020100000d8502370109041b0f091f0d0201011008210404010102030116050221002b0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1808 0xcaf2be9098609f880ff98f107a4e790bcf503a880aab2fb01feb3b384fd0185a182ada33cc998abed24abf580db0c8ed1d5c90ae0cfe4af08eea0c09103caeff6e502fa8aeadb0293a9c7a37d92f1ed4bcefbdf29dbd0cf14cfdbf70ae6dae904f4c0c702f98d910198c7e56fcc8d2599af258dab16a8e90a92c7068ed103b0ed0182000501b0013deb1ebf200caf07001a01b001e101000508ab01d102000cbd2bf709860a83a0f8c7a307ad878bcdef03abe0a897e10280d3b1db870186b7efafd93d8de195d724d5878d810c9cad84ab0aece694bd08f8a4c18303cef7b1bf02fdb6eb810295e19dd97ea0c7d74ca4c8cd2a8aed9d14e788950af2f88b04fa888502fcb8830199f4bf70cab725c3bd258dab16c28b0a9e85068ed103b4d70184000601b101b11ebf200cbd06001a01b101d001020300070cec010cc12bfb09860a86bcadc29f07afb4e5d2db03ace9b9ebb50281a5d5f3d30186e2fc9e8d3da1aceae324e0e7d9d50ca0a2c8c70af0a3b4c108fb93aeff03d08be6eb02feb18fd50296baa48d7ec984e34cbd83912a98aca114edddf90af6b7a704fbd3a902fdb1ff019aa5eb70eec325cfc1258dab16c9a70aa1a9068ed103b5e30181000601c901c51ebf200cc106001a01c901cb010100002201190c0c1d0606040101191815010315000808b6010dc502000cc72c8109860a8ba5bcfad907b2f9acd9fd03aeb794a8f30282a18c98c50187a3cfc3db3dbedeaab524f2b8ccd30ca692eef10af5bfa4c708ffb9d3f903d1eab6ed02ffe8c6d30297bfeddb50000601b101e1daf72aaccae714f7decf0afbd69104fe849f02fee8f9019aefed71a4d525e1c7258dab16d4910aa69f2a000501b101b501000601b101e31ebf200cc706001a01b101c401000505ac01c302000cc92c8309860a8cf397b89707b49099dcb303aefbdd92dd0282ca9ea4eb0187b995faf53dc8c494fb24f8a8f2fd0ca88dd0ff0af79df4c90980f18af703d2b4d1c30380a5d8fd0297ecb0f54f000501a8014cedf8992ab3aaa914fb89c10afdb5df04fee9f102ffa5f7019b88c371b6db25e7c9258dab16d7df0aa7f1068ed103b7fb31000501a8013eed1ebf200cc907001a01a801c201020000000ccd2c87098607b6bdf3e19f03b084eee6b102839cc2bdb70187e4a2e9a93ddc8fea87258489bfd10cac83959b0afadb94cd0983dff8f303d3c986ef03819ffdd10298c5b7a94c000601a80186b2dd2ac0e9ad1581dfa50b80f4fb0689a1ab03809ff3019bb9ef71dae725f3cd258dab16defb27000701a801b98702000601a801811ebf1f0ccd06001a01a801bd01010000000cd32c8d098607ba82bae8c103b1d2c9a3ef028497f8e2a90188a4f68ef73df9c1a9d92595dab2cf0cb1f3bbc50afff784d30988869ded03d5a7d6f10382d7b4cf0299cb80f74c000601ab01ab8ac32ad587f3158bdffb0b8693e50582e68b0381d6ed019c83f17290f92685d3258dab16e9e527000701ab01bad902000601ab019f1ebf1f0cd306001a01ab01b701000504ae01b502000cd52c8f098607bb99a7eaf703b297928dd90284c18aeecf0188babcc6913e83a7949f259bcad8f90cb3ee9dd30b81d5d4d50989bdd4eb03d5f1f1c7038394c6f90299f7c49149000601ab01b7a7e52adbe7b5158f8aed0b87f3b30583cbdd038293eb019c9cc772a2ff268bd5258dab16edb327000701ab01bb9f02000601ab01a91ebf1f0cd506001a01ab01b401000504a201af02000cdb2c95098607beddeef29903b3e4eccb970285bcc193c10188fb8febdf3ea0d8d3f125ad9bcbf70cb9dec3fd0b86f1c4db098de3f9e503d7d0c1c90384cbfdf7029afd8ddf49000501d8014ddbffcb2af085fb15998bc30b8d929d0585fcd30383cae5019ce6c972d991269ddb258dab16f89d28000701d801bcf102000601d801c71ebf1f0cdb06001a01d801ae010200000a07060202020123251701131b13030103011200000019050b49040301022607050e02030402102c000a02f8010ce52c9f098607c4d08ffea703b6bbd8dca902878a9bd0ff0189e6efffe13ed1d5e8cf25cacd8bc90cc3c4aec30b8fcad4e50994f98cdb03dac3c6f70386fdd9c9029cdbdde1460005019f014e9991f52b91e3c515a9e1fd0b95f0a30589f8ed0385fbdb019de1f773b3af26bbe5258dab178aa3280007019f01bfcf020005019f013ff91ebf1f0ce507001a019f01a3010100000d8f02000cf92cb30986028aa5d0cbfb018bbeb0a7e53fb3d0928b2685b08aed0cd79083cf0ba0fcf4f909a3a3b2c703e0a9d1d3038be190ed02a098fde501a1d09e834f93b6c92bd59ed915cb8ef10ba7acaf069ebb9f038addc7019fd8d37db18726f7f9258dab17aeaf0d8d89068ed103c58b01d5b96fe740dd1ebf1d0cf90cab0a950983038101e701a5694d372321150f0b07050301130d8e010200000d8902030c4e03041b100208050d8502070601012105170308091c050c050d83020500000107008101cc002b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block10 (.nil))
      25 115 0xde30200050601d10100050601cd0100052101c7020b2e0f08060a1106011816010117010110050dc5020300000dc31c00050601bf0100050601b90100050601b70100050601af0100051c01a5021b0203042635020317160c0807010e050200000d8f020100000d8902011f002f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block11 (.nil))
      25 119 0xde30200050601d30100050601cd0100051f01c7020d0407082701040a17041f2e01020e050dc5020300000dc51a00050601bf0100050601b90100050601b70100050601af0100052201a50218010d0b0c0c181001040101011810080908060214050200000d8f020100000d89020125002f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1571,2,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 109 0xdf302010118240c1601011e0c03110a010e050df1020300000ded1b00050601db0100050601d70100050601cf0100050601cd0100050601c90100050601c10100050601bf0100050601b90100050601ad010005060199010005060193020100000d8f02010900350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block13 (.nil))
      29 2123 0x506f101f102000cab2bdd098609eeaee0a7fd079dde82aeb103a4e4f5b7ff01fcbcc6bb9901849fdbe2873c8eb5acc92488d39adf0c82f188f50ad69884a308ebb1d29503c7b2d6e102f990c68702919eb4877c99bac94bb6c19b29b393c314c986930ae39bcd05f582e502f893950197b3e16fa881258dab24f5a316a1cd0a8fa3068ed103afe10184000601ad01d71ebf200cab06001a01ad01f001000602de01af2be1098609f1c88abbd907a08a98defd03a5edae93f301fd8eb5a5c50184caccd6db3ca1f4a7b52494ac97d30c86e487f10ad9d383c708eea0c09103c8c6abed02fa8aeadb0291f780db7cc1ddb54bcefbdf29c0c9e714cfdbf70ae6dae905f6f8a102f98d910197e4ed6fcc8d2599af24f5a316a8e90a92c7068ed103b0ed0180000501b1013deb1ebf200caf07001a01b101eb01000502df01db02000cbd2bef098609fce0de80db07a8a4e7898703a9caf4d5c901ffacf999df0185e0d7ef813ce690d5af24bda3cce90c94b6c4a30ae5e1c18508f8a4c18303cccb95d702fdb6eb810294ad8d814f000601ae01a4c8cd29efc7e514e788950af2f88b05fdd3b302fcb883019990d770cab725c3bd24f5a316c28b0a9e85068ed103b4d730000601ae01b11ebf200cbd06001a01ae01da010006049401c12bf3098609fffa8894b707aad0fdb9d303aad3adb1bd01fffee8848b01868bc8e3d53cf9cfd09b24c8fcc9dd0c98a9c39f0ae99cc0a908fb93aeff03cddeeae302feb18fd5029585d9d54b000601b101bd839129fcfe8914edddf90af6b7a705ffc8ef02fdb1ff0199c1e370eec325cfc124f5a316c9a70aa1a9068ed103b5e330000601b101c51ebf200cc106001a01b101d5010005049401cf02000cc72bf909860a84e087b28107ae939f82c503aca082bbab0280f9cea3cd0186cbf292d33d96ee88bd24dac2858b0c9e9681d90aeeb4ff9f08ffb9d3f903cfbcaab502ffe8c6d302968accd34f000601b501e1daf72a918fbf14f7decf0afbd6910682b98902fee8f9019a8bb571a4d525e1c724f5a316d4910aa69f2a000501b501b501000601b501e31ebf200cc706001a01b501ce010203000706e101cd02000cc92bfb09860a86acdcbbef07afa9aa9aeb03ace49ee9a50281a2c5d8e30186e1aaccfd3da0cdc5f324e0aec3c50ca08fc1970af092bef10980f18af703d08694fb0380a5d8fd0296b6f2fd4f000501ae014cedf8992a97ead114fb89c10afdb5df0683b3e702ffa5f7019aa3fb71b6db25e7c924f5a316d7df0aa7f1068ed103b7fb31000501ae013eed1ebf200cc907001a01ae01cc010006048401cd2bff09860a89c686cfcb07b1d5c0cbb703adecd7c5990281f4b4c38f01878c9bc1d13db48cc0df24ec87c0b90ca482c0930af3cdbe950983dff8f303d199ea8703819ffdd102978fbfd14b000601ab0186b2dd2aa5a0f51581dfa50b80f4fb0685a9a303809ff3019ad58771dae725f3cd24f5a316defb27000701ab01b98702000601ab01811ebf200ccd06001a01ab01c7010100000dc102000cd32c85098607b597e294a903afb9accf870282ef9ae2d10187ccc4f0cf3dd1aaf98124fdccfbe70ca9eefecd0af8e5fd8b0988869ded03d2f7a9d90382d7b4cf029894b2cf4f000601ab01ab8ac32ab9b2ab158bdffb0b8693e5068899bd0381d6ed019b9ed97290f92685d324f5a316e9e527000701ab01bad902000601ab019f1ebf1f0cd306001a01ab01c0010200000dbf02000cd52c87098607b6adedaccf03affdc8fd810283989297e70187e1fdaaf93ddb8ab6b72583b9baa10cabe8be8b0afac3bcdd0989bdd4eb03d3c1949f038394c6f90298c0d8f94f000601a801b7a7e52ac08dbd158f8aed0b87f3b30689949b038293eb019bb79f72a2ff268bd524f5a316edb327000701a801bb9f02000601a801a91ebf1f0cd506001a01a801be01000602d701db2c8d098607b9f08ef5c103b1ca9e86ef028492f8b7a90188a2a6d9f73df8a8eed92594fef5cf0cb1d4fcc50affdbfbd3098de3f9e503d59ed3f10384cbfdf70299c5cbf745000501af014ddbffcb2ad49ef315998bc30b8d929d068c84b50383cae5019c80f172d991269ddb24f5a316f89d28000701af01bcf102000601af01c71ebf1f0cdb06001a01af01b701010000010700810dad02000ce52c97098607bfdec6eeff03b49fabecd10285dfcdc19701898dc0fdc93ea986a1e725b29dadf10cbbb4b9fb0b88afb9ed0994f98cdb03d88fe8cf0386fdd9c9029ba38bc9530005019c014e9991f52af5e6cd15a9e1fd0b95f0a30690ea8b0385fbdb019cfbcf73b3af26bbe524f5a3178aa3280007019c01bfcf020005019c013ff91ebf1f0ce507001a019c01ac01020000000cf92cab09860288f8f7d4f3018ae3f5c4ed3f8ac1888325ecda9eb50ccef3b4e70b99d6b6a109a3a3b2c703ddf2928b038be190ed029ede8aed40000601960193b6c92bb8f68115cb8ef10ba7acaf069ab5b7038addc7019ef18b7cdfdf26f7f924f5a317aeaf270007019601c58b020006019601dd1ebf1d0cf906001a019601970100050196010cff2cb10986018ba49ef3eb3fa7dfc0a525fe9fd9e30cd4dff3a10b9eeef59709a7c9d7c103dfcfd1dd038d98c7eb029fe2fdeb340006019001b88eaf2bcd87b715d58fc70baccb99069da5d1038c94c1019fbadd7cdfdf2789ff24f5a317b999270007019001c6dd02000501900140fb1ebf1c0cff07001a019001910100050190010d832cb509863fbb9ebb912689f8d6d70cd8d2f29d0ba2a9f4bb09aab8c5bd03e0e3a6e9038e92ecbf02a0bbcabf01a0e7b5bb4fd0c8f32bdabddb15dbe5ab0bb08ab5069f9b8d038d8ebd019febe97cdfdf27968324f5a317c0b50d8d89068ed103c7e901d5b96fe7418f1ebf1b0d830ca30a950983038101e701a5694d372321150f0b07050301130d8d0101018d00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block14 (.nil))
      29 165 0xdf3026d04040101010a1c0a08240101010118180b02040302010218050df11f00053301ed0100050601dd0100050601d70100050601d10100052101cf02150101141b250802020140010501010110050dcd1600053701c90100050601c30100050601c10100050601b90100052501af02110e113805040201011b2003020301020201010214050dad020300000d99200005060193020100000d8f02010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1567,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2138 0x1010b040a157a14020101311501010f000901e2010df102000caf2bdd098609eeabd08d8d079ddbdcf08103a4e3f084af01fcbbf6b5e901849fb1ebb73c8ea2a5992488c7e38f0c82eda1850ad694d39308eea0c09103c7b1c6b102fa8aeadb02919dddb77c9993994bcefbdf29b386b314cfdbf70ae6dae905f580f502f98d910197b3b16fcc8d2599af24e99f16a8e90a92c7068ed103b0ed0185000501e2013deb1ebf200caf07001a01e201f001000503930102030101010201010f2116035c0f0d01121f130501160000001303020e012418160c21050c06030202102a000b038b01bd2beb098609f9c0d0ddb707a5f3d4e6d303a8c09af4bd01fed9dcf98b0185b58c8ed53cd2a8b59b24b1b1ecdd0c90bba49f0ae29f97a908f8a4c18303cbb587e302fdb6eb810293d384d54b000601b101a4c8cd29e1f58914e788950af2f88b05fbd9ef02fcb8830198dee370cab725c3bd24e99f16c28b0a9e85068ed103b4d730000601b101b11ebf200cbd06001a01b101df01000508fb01db02000cc12bef098609fcd8f5bdc307a89f89ad8f03a9c8a794c101ffabb18ca70185dfef86b93ce5e182f724bd8781e10c94ad80cb0ae5d9869d08fb93aeff03ccc8acdf02feb18fd50294abb4b94f000601da01bd839129efa6fd14edddf90af6b7a705fdcedb02fdb1ff01998fdf70eec325cfc124e99f16c9a70aa1a9068ed103b5e330000601da01c51ebf200cc106001a01da01da01000804bd01042923610b08050a0e130e030c011200000010030128142201020219240d0c1f000b04ce01c72bf509860a81bdaccdd507abe09896e903ab94b9c4c70280a5efa9910186a083ba8f3d82f5f7c124cec6e1a70c9a97cb8d0aeaefeccb08ffb9d3f903cea5a49902ffe8c6d30295affc8f4b000601ae01e1daf72a83b1eb14f7decf0afbd6910680bdfd02fee8f90199d99971a4d525e1c724e99f16d4910aa69f2a000501ae01b501000601ae01e31ebf200cc706001a01ae01d301000604c801c92bf709860a8389befddb07acf5f2ba8703abd8bfd4c90280ced9b2df0186b5b4f6813d8cd29eaf24d4b1abe90c9c90b9a30aeccce4850980f18af703ceeef6d70380a5d8fd0295dc94814b000501b5014cedf8992a8a8ae514fb89c10afdb5df0681b8b302ffa5f70199f1d771b6db25e7c924e99f16d7df0aa7f1068ed103b7fb31000501b5013eed1ebf200cc907001a01b501d1010009079501cd02000ccd2bfb09860a86a1e3dde707afa1a780c303ace0cbf4cd0281a0adc5fb0186e097ede53da08aec8b24e086c0ed0ca08295cf0af086d2f90983dff8f303d0829bd303819ffdd10296b4c3e54f000601e50186b2dd2a97bcd91581dfa50b80f4fb0683ad9f03809ff3019aa2d371dae725f3cd24e99f16defb27000701e501b98702000601e501811ebf200ccd06001a01e501cc0102000004030201030103010d0c130401018b02022c020f0205040101180000001c030201011918230503050b20050c020202010202021639000a0985010cd32c81098607b2e2b5ea9d03aeacdea4d302829aebe2e50187a0aca1bb3dbd9fe0d524f1c6a0b30ca5ece0910af59db9a70988869ded03d1df938d0382d7b4cf0297b98bbb46000601a801ab8ac32aabc7c7158bdffb0b8693e506869cc10381d6ed019aec8d7290f92685d324e99f16e9e527000701a801bad902000601a8019f1ebf1f0cd306001a01a801c501000506c0010cd52c83098607b3f8908dbb03aef0e4b4d50282c3d5ecb30187b5ddddad3dc6fc87c324f7b0eaf50ca7e5cea70af6fab0e10989bdd4eb03d2a8e5cb038394c6f90297e5a3ad46000601ab01b7a7e52ab2a0c1158f8aed0b87f3b3068796f7038293eb019b84cb72a2ff268bd524e99f16edb327000701ab01bb9f02000601ab01a91ebf1f0cd506001a01ab01c3010100000dbd02000cdb2c89098607b7b99ef79503b0bcf6e4db0283be94899d0187f5f291833de490fc8d2588f0cabb0cadd098e90afc91978f098de3f9e503d485dd850384cbfdf70298e9eb834f000501a8014ddbffcb2ac6abaf15998bc30b8d929d068a86990383cae5019bce8572d991269ddb24e99f16f89d28000701a801bcf102000601a801c71ebf1f0cdb06001a01a801bc01000602d101e52c93098607bda5e2a7ab03b39195b4e502858aa6b9a30188e0e9bcbd3e94debeb325a685bf850cb7acbfd70b84e1ecb10994f98cdb03d6f5f9bb0386fdd9c9029ac6e2bd45000501a9014e9991f52ae7e89115a9e1fd0b95f0a3068eeaa70385fbdb019cc8bb7cb78b26bbe524e99f178aa328000701a901bfcf02000501a9013ff91ebf1f0ce507001a01a901b101010000010700810d9d02000cf92ca7098603b8b9d2d4f90288a2cb99af018ab6d893b13ef5f9c2ff25e0afa8990ccae58db30b968396f509a3a3b2c703dcd6b2a7038be190ed029e80d1b14d0006019c0193b6c92baae1d515cb8ef10ba7acaf0698b2c3038addc7019ebda77cb78b26f7f924e99f17aeaf270007019c01c58b020006019c01dd1ebf1e0cf906001a019c019c01020000000cff2cad098602899d89b699018af6ecc7873f938eb7c925f1ef87df0cd0cfd7f50b9b99fda309a7c9d7c103deb3a9e1038d98c7eb029f859987400006019601b88eaf2bbeecc315d58fc70baccb99069ba1e5038c94c1019f86e17cb78b2789ff24e99f17b999270007019601c6dd02000501960140fb1ebf1d0cff07001a019601950100050196010d832cb10986018ba1cfbeeb3fa6c785a525fdc49ce30cd4c1b4a10b9ed3ec9709aab8c5bd03dfc6cedd038e92ecbf029fddc8eb01a0b381974fd0c8f32bcc9eb715dbe5ab0bb08ab5069d96d1038d8ebd019fb7dd7cb78b27968324e99f17c0b50d8d89068ed103c7e901d5b96fe7418f1ebf1c0d830c9f0a950983038101e701a5694d372321150f0b07050301130d9101010193002f0101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block16 (.nil))
      31 520 0xe810200050601f70100053301f3025d0f170d060b06310c0209020c050df1020300000de1020b0b0e160211371107020a0902020e2800052201db0100052201d50217021909030c180b08020330020c010204010102141700052601d30100050601cd0100052001c7021f020318162c01021b0b060a09030205010212050200000dc51b00050601bd0100050601b301000506019d010005060197020100000d93020109002c01010e02f3010e8102000ca32bd1098615c48cbdd5e709e4e2e1ece90796d9bf9ccd03a1cbcba4a301fac6f9fc9501839f89848b3bd3f8bc8523e5c8a4830bf7988c810acbe786b708e5d3f69d03c3f7d7bd02f79bfcdf028f94ce8b7ba0d2854b85cc93298af0d714bbdacb0adc9d9505efa2b102f69f9d0196a0bd6edfe924f5a324e99f1693950a88db068ed103adc9018b000601b101af1ebf210ca306001901b1010e800102000001070081000cab2bd9098609eb93abad81079bb0a8a9c503a3dbe3e4ab01fbeaa2a2cd0183f4cef3d33bfae9d7bd23fcf2ce8b0bfefbc4d90ad2dae49f08ebb1d29503c69ea1b502f990c6870290c5add37bf0fdbd4bb6c19b29a5d4bf14c986930ae39bcd05f38c8902f89395019782b56fa881258dab24e99f16a1cd0a8fa3068ed103afe101d5b96fe73dd71ebf200cab0c9f0a950983038101e701a5694d372321150f0b07050301130df5010101b5000d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block17 (.nil))
      31 189 0xe830200050601f70100053901f302010204020203485f05040f012e020f01080112050df11800055501e1021106192a160502010d2306030e021000065501dd0100052201d5021906011807050c0711140101011910070a0e0101141700053301d30100053301cf021c03261a0601010a0c0230010c050dcd020300000dc7020301062e030612481e122b0509100e050200000dc52e00050601bf0100050601b301000506019d010005060197020100000d93020109003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1559,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2263 0xe8102000cab2bd1098615c3fedcdfc709e4dcc1b7890796d4f49fed03a1c9c0bd8301fac5d9f1b501839eb596eb3bd3d2ada523e5b1b4e30bf790bca10acbe0a49708ebb1d29503c3f5b6dd02f990c687028f93a0eb56000601da01b6c19b298ad6b714c986930ae39bcd05ef9ed102f8939501969fdd6fa881258dab24d19716a1cd0a8fa3068ed103afe130000601da01d71ebf210cab06001901da010e80010200000e03081d290718090f12010202011801100000000301191817015d06090818042f020e29000b09f601af2bd5098609e7f2dbaff50798fee5928903a2d0f3e5a701fb96f8d6b10183c8fc94ef3be6fea0e123f0fefa870bfaffd3ad0acf97f2ab08eea0c09103c587fbb902fa8aeadb028feb96ef4b000501ae014bcefbdf2997ffcb14cfdbf70ae6dae905f1929d02f98d910196d0b96fcc8d2599af24d19716a8e90a92c7068ed103b0ed31000501ae013deb1ebf200caf07001a01ae01fb010006048d01bd2be3098609f380b696ef07a191b0a1eb03a6aae7b2a501fdb3a4b7e30184ddf4cdfd3caad7f4f32499ceacc50c88c4e4970adb9ac3f108f8a4c18303c988ebfb02fdb6eb8102929ef3fd4b000601b101a4c8cd29c6cfd114e788950af2f88b05f7e6e702fcb8830197fafb70cab725c3bd24d19716c28b0a9e85068ed103b4d730000601b101b11ebf200cbd06001a01b101e9010005048d01e502000cc12be7098609f696d08fdb07a3bba1948703a7b29adac901fe84c39cdf018588bbcc813cbe83e8af24a59bf1e90c8cb3fba30aded2928508fb93aeff03ca9bb0d702feb18fd50292f6ea814f000601ae01bd839129d3f8e514edddf90af6b7a705f9dab302fdb1ff0198abd770eec325cfc124d19716c9a70aa1a9068ed103b5e330000601ae01c51ebf200cc106001a01ae01e4010006048d01c72bed098609faf7f784fd07a6fa8abfb103a8fda7d6ff01fefeb1b4990185c8a689873cdb85d5c924b6d099df0c929addf50ae3e5c7a308ffb9d3f903cbf797e102ffe8c6d30293fadb874b000601ae01e1daf729e7f6c314f7decf0afbd69105fcc7e502fee8f90198f4e171a4d525e1c724d19716d4910aa69f2a000501ae01b501000601ae01e31ebf200cc706001a01ae01dd01000608e201c92bef098609fcc38481b307a88f82f8bf03a9c181ab9101ffa780e6d70185ddc9c8893ce4dbcfa724bcb6fcb10c9492a9bb0ae5c1aead0980f18af703ccc0ba8f0380a5d8fd0294a6d6894b000501b1014cedf89929eecb8d14fb89c10afdb5df05fdc1cb02ffa5f701998d8f71b6db25e7c924d19716d7df0aa7f1068ed103b7fb31000501b1013eed1ebf200cc907001a01b101db01000504b501d702000ccd2bf3098609ffd99dfa9f07aab8f3eadb03aac8b4d3b501fff89fcbd301868890c68d3cf887c2e324c884c1d50c9881c0c70ae8f8fcc10983dff8f303cdd2feeb03819ffdd10294fecc8d4f000601ae0186b2dd29fbf4a11581dfa50b80f4fb05ffb59703809ff30199bdeb71dae725f3cd24d19716defb27000701ae01b98702000601ae01811ebf200ccd06001a01ae01d601020000000cd32bf909860a84bac4efc107adf7dd968503ac93c1cfeb0280f28de38d0186c7fb83933d9589affd24d9b8e9cb0c9de8a3990aee8cb1df0988869ded03cfaee5f50382d7b4cf029682bd9352000601d601ab8ac32a8ff1ff158bdffb0b8693e50682a2c90381d6ed019a86f57290f92685d324d19716e9e527000701d601bad902000601d6019f1ebf200cd306001a01d601cf0101000013020c450d460103010101100005039701180c0e0a1503180e020305161a0c0205020201011415000b02ff01d52bfb098607af8cd5cf9303acd79ba3fd02819add95cb0186dd9ec2953d9edfa9db24df9fcc9d0c9fdfeedf0aefe898e90989bdd4eb03cff888a3038394c6f90296aeb89545000601ab01b7a7e52a96c6c9158f8aed0b87f3b306839caf038293eb019a9fa37be5e3268bd524d19716edb327000701ab01bb9f02000601ab01a91ebf1f0cd506001a01ab01cd010100000dc702000cdb2c81098607b2cbbefabd03aea2a8a0b3028294cbad8501879d88ff9b3dbbe196f524f0d3f4930ca5c6d1b10af4fbce87098de3f9e503d1d3efad0384cbfdf70297b2a99b4f000501d4014ddbffcb2aaac4a715998bc30b8d929d068689e10383cae5019ae8ad7be5e3269ddb24d19716f89d28000701d401bcf102000601d401c71ebf1f0cdb06001a01d401c6010200000102010102011811010618731d13180202021200000007030201160e0c2803410c010c28000a0589010ce52c8b098607b8b499988303b0f4e8c58d0283dfd8a9bb018887babaa53dec8ef7cb258dd5e1ad0caf9ccb8f0afdc6d1b90994f98cdb03d4c29b930386fdd9c902998e90a546000501a2014e9991f52acbeb9915a9e1fd0b95f0a3068aeadf0385fbdb019be2937be5e326bbe524d197178aa328000701a201bfcf02000501a2013ff91ebf1f0ce507001a01a201bb01000601a201f92c9f098603b699e98ec10286f5f2a2a70189dc9db0b93ecceab8f725c7d9bbe10cc2c8becb0b8edcd89d09a3a3b2c703da9ef2df038be190ed029cc5deb93f0006019c0193b6c92b8eb8fd15cb8ef10ba7acaf0694acdb038addc7019dd5df7be5e326f7f924d19717aeaf270007019c01c58b020006019c01dd1ebf1e0cf906001a019c01a5010005019c010cff2ca509860287efe0b9e1018a9c87edbf3ee9eca69125d98de3d70cc8afa19d0b93f08dbb09a7c9d7c103dbfad9e9038d98c7eb029dc9cfbf3a0006019c01b88eaf2ba2b6db15d58fc70baccb9906979a8d038c94c1019e9ee97be5e32789ff24d19717b999270007019c01c6dd020005019c0140fb1ebf1d0cff07001a019c019f010005019c010d832ca909860288c0ff9edd018ac6ceebc33efd9899cd25e4dba8fb0ccc9eb8a90b97a7dbcf09aab8c5bd03dd8d9ec5038e92ecbf029ea1c5c3019fca98cf4fd0c8f32bafdfef15dbe5ab0bb08ab506998dd9038d8ebd019ecfc57be5e327968324d19717c0b50d8d89068ed103c7e901d5b96fe7418f1ebf1d0d830c970a950983038101e701a5694d372321150f0b07050301130d9b0101019900330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1559,2,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 166 0xe9102000506018d020100000e810700051e01fd02030501020d1101450317014812066001101300054401eb0100050601e70100050601df0100050601dd0100050601d70100050601d10100052601cf02110202010101090f100826010e000526011816010d0a0102180800052001c70100052001bd0207111335050101181509060302010102030112050200000da71b00050601a1020100000d9d020109003d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 158 0xe9102000506018d020100000e830700052201fd020e07032e1a140201010d05061107090b02010101141700053c01eb0100050601e70100050601df0100050601dd0100050601d90100050601d10100051e01cf0233011f1e040403100503150305070409101300051c01c90100051c01bd022d4a011d031008050602040304010e050200000da71700050601a1020100000d9d020109003d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1553,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2402 0x10700810e8902000cab2bcb098615b9b187c9e109dff3b1fecf079390ad98cb039ffbe5ffc501f9caa3ccc30182dde1f19d3bb6a0edd323d3e0c1e50bf1a095f70ac6c4b49108ebb1d29503c296e6db02f990c687028e8dd79d5a000601b401b6c19b28f6b7f114c986930ae39bcd05ecacc702f893950195d5db6fa881258dab24bf9116a1cd0a8fa3068ed103afe130000601b401d71ebf210cab06001a01b4018801000604bb01af2bcf098615c0aba282ed09e38883ea830795b98babcf03a182d6ce8101fa9b9aaee701838893f3f93bc9c39db723dfa8aba10bf58db98b0ac9faa9dd08eea0c09103c3a8e39f02fa8aeadb028ee5a1f951000501d6014bcefbdf2983dabd14cfdbf70ae6dae905ee9f9b02f98d910196869f6fcc8d2599af24bf9116a8e90a92c7068ed103b0ed31000501d6013deb1ebf210caf07001901d6010e83010100000b0a041d182f01180a0e0802020d0e00000010010835080f1602280405190c25000b0a8001bd2bdd098609ee90a2a1f9079dc7d4ee9d03a4dae0e0d301fcb6ba86e501849cc2fdbb3c8cfbc4d52487e3dcb30c82cbf4910ad5f785a708f8a4c18303c7a7d78d02fdb6eb81029197e7bb4b000601b101a4c8cd29b293c714e788950af2f88b05f4f0c102fcb8830197b08d70cab725c3bd24bf9116c28b0a9e85068ed103b4d730000601b101b11ebf200cbd06001a01b101f101000502df01ed02000cc12be1098609f1a4f48dad079ff0b381a103a5e1d1af8f01fd87b0e9890184c6f580973ca09df4b92493abc5ef0c86b997a50ad9acfaf308fb93aeff03c8b9d3d102feb18fd50291efb2974f000601ae01bd839129bfb69314edddf90af6b7a705f6e39502fdb1ff0197e0d170eec325cfc124bf9116c9a70aa1a9068ed103b5e330000601ae01c51ebf200cc106001a01ae01ec010006049401c72be7098609f683eeeebb07a3adc09de703a7abfaa4e901fe80e2fcbf018586c084a13cbd91bc8f24a4d7a4890c8c9d8c830adebdeba508ffb9d3f903ca94ceb702ffe8c6d30292f2e2a14b000601b101e1daf729d3aa8514f7decf0afbd69105f9cf9302fee8f90198a9b771a4d525e1c724bf9116d4910aa69f2a000501b101b501000601b101e31ebf200cc706001a01b101e5010005049401e302000cc92be9098609f7ce97e49507a4c1efa7a903a7efb2cc8701fea99eadd101859bd985cf3cc6e2d48124aabb98e70c8e93ddcd0ae098e68b0980f18af703caddccd90380a5d8fd02939ec7cf4f000501b5014cedf89929d9fbab14fb89c10afdb5df05fac8bd02ffa5f70198c1d971b6db25e7c924bf9116d7df0aa7f1068ed103b7fb31000501b5013eed1ebf200cc907001a01b501e2010009079501df02000ccd2bed098609fae2e9cfc907a6eacdbaad03a8f6a39ac301fefa958ff50185c68b88ab3cda8583e524b68382a30c928180e10ae3cedbd70983dff8f303cbefc99d03819ffdd10293f692ab4f000601ae0186b2dd29e79df71581dfa50b80f4fb05fcbb9103809ff30198f29d7ba8e525f3cd24bf9116defb27000701ae01b98702000601ae01811ebf200ccd06001a01ae01de0100050af4010cd32bf3098609ffc1e4b0d707aaa7dad6f303aac0cc909d01fff3c7a3ab018685d68cb53cf6f8cbbb24c7aee0bd0c97e4f5bf0ae8dfcc890988869ded03cdcac4830382d7b4cf0294f9c2b54c000601b101ab8ac329fb91e9158bdffb0b8693e505ffa78f0381d6ed0199bb837ba8e52685d324bf9116e9e527000701b101bad902000601b1019f1ebf200cd306001a01b101d7010005038701d502000cd52bf509860a818c8da6b107abbc89e0b503ab8484b7bb02809c82d4bd01869aef8de33d80c9e3ad24cd92d59b0c99dbc7890aeabac6ef0989bdd4eb03ce93c2a5038394c6f90295a5a7e34f000601d601b7a7e52a81e38f158f8aed0b87f3b30680a0b9038293eb0199d3a57ba8e5268bd524bf9116edb327000701d601bb9f02000601d601a91ebf200cd506001a01d601d4010200001e04010115030909062b023a020e0101100000000203020110091303190176010b280a0d102a000a07ee010cdb2bfb098607aef996fcfb03acceadad95028195b4e7f30186daba91ed3d9dbdab8324debeb3b50c9fbfbbe70aefcbb7a1098de3f9e503cfeebd8b0384cbfdf70296a8d7ed46000501ab014ddbffcb2a95d78115998bc30b8d929d06838cb70383cae5019a9c8b7ba8e5269ddb24bf9116f89d28000701ab01bcf102000601ab01c71ebf1f0cdb06001a01ab01cd010100000dc302000ce52c85098607b4df82acc503af9fc6f1ab0282dfddddcd0187c4b798d33dcdd3a2bd24fbb1fb8b0ca990d3d90af8929d9f0994f98cdb03d2dbb4b50386fdd9c9029883d2d34f000501a9014e9991f52ab6edbf15a9e1fd0b95f0a30687eb890385fbdb019b95b57ba8e526bbe524bf91178aa328000701a901bfcf02000501a9013ff91ebf1f0ce507001a01a901c201000902ce01ad02000cf92c99098603b4c1f9f9d70285f4afc981018998b1a69f3eadff91b125b5998ab70cbcb383bd0b899fe99b09a3a3b2c703d8b5a389038be190ed029bb9c89f43000601a50193b6c92af99abb15cb8ef10ba7acaf0691a8ad038addc7019d88897ba8e526f7f924bf9117aeaf27000701a501c58b02000601a501dd1ebf1e0cf906001a01a501ac010200000da702000cff2c9f098603b68ca2efb10286ede1dcb70189d7fcaaa93ecaf2d98725c6c4e8d10cc296f89b0b8eb0d9cd09a7c9d7c103da909def038d98c7eb029cbcf8a949000601a301b88eaf2b8d8ead15d58fc70baccb99069494ab038c94c1019dd0ef7ba8e52789ff24bf9117b99927000701a301c6dd02000501a30140fb1ebf1e0cff07001a01a301a601000901a301a302000d832ca309860287bed8bedb018a82aead853ede9588eb25d28cd28d0cc6849baf0b91e6cf9909aab8c5bd03dba29ab3038e92ecbf029d94c3853d000601a301d0c8f32b9ab0f915dbe5ab0bb08ab5069686ff038d8ebd019e81b37ba8e527968324bf9117c0b50d8d89068ed103c7e930000601a3018f1ebf1d0d8306001a01a301a201020000010700810da102000d852ca509860287e793efed018a97c7aeb33ee7e6a0dd25d7f0c6eb0cc7faecf90b93c1c9ff09abeffcbb03dbeb98d5038ecffee9029dc0a8b3019efbca994fdce6952ba1829f15df909d0bb1ea83069780a9038dcbbb019e99d575d48f279c8524bf9117c4830ad98d068ed103aea501d5b96fe741991ebf1d0d850c910a950983038101e701a5694d372321150f0b07050301130da0010201a600370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xea5020005060199010005210195021f0202011701300e01020105070c350210050e93020300000e89020100000e852200052401f30215020101010e09190c1e01021b18020d020101020301161900054601ed0100050601e70100050601e50100050601df0100050601d90100050601d50100052801cf020601010101010d0c1104031602482c010101011806120d0803011a050200000dc32300050601ad0100050601a70100050601a3020100000da102010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xea502000506019b020100000e95020f04040d0e1008180d04020203170115030d01030202030118050e932400051f018b020a110106120e08020e0a14020131070a0501010114050e89020300000e852000051c01f3020e09250d0e0a120303160218090f00073a01ef0100050601e70100050601e50100050601df0100050601d90100050601d70100051c01cf02080503010601184e111002060a100e050200000dc51700052301af020904041b150315036017010b09041815030112050dad020300000da91e00050601a3020100000da102010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1555,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block18 (.cons rankEight1155Head1301component_01Block15 (.cons rankEight1155Head1301component_01Block12 (.cons rankEight1155Head1301component_01Block9 (.cons rankEight1155Head1301component_01Block6 (.cons rankEight1155Head1301component_01Block5 (.cons rankEight1155Head1301component_01Block21 (.cons rankEight1155Head1301component_01Block20 (.cons rankEight1155Head1301component_01Block19 (.nil))))))))))
      29 442 0xe9102000c9f2bc5098615af85e4dbcb09db99f3ccc5078fd7a1c999039eb3a6c49701f8d1fdc2c101829ee09cdf3b99ced2f123c2c8e4f70bebc2f6fd0ac1b9b9db08e2e588a103c0bde8c902f6a1d88b028d8bbedf7aa890f14aed91cf28e2dafb14b584e70ad8ddf905e9c3ed02f5a5a101958dc96ebbdd24e99f24d197168bf90a85b7068ed103acbd018b000601b6019b1ebf210c9f06001a01b60190010200000e8b02000ca32bc9098615b683b7b29f09deb08dc5b107928192bbb5039fbad9ecbb01f9a39ca7bd0182c9a79ae33bacfac6ad23ce96aa9b0befb28e890ac4f187ef08e5d3f69d03c1d0ada502f79bfcdf028de3b4e37ad08cad4b85cc9328f0848f14bbdacb0adc9d9505ebb7b902f69f9d0195bea56edfe924f5a324d1971693950a88db068ed103adc901d5b96fe73daf1ebf210ca30c970a950983038101e701a5694d372321150f0b07050301130e8a010201b9001065010db90200050601b10100052001af026a0e1818181204021821020201030202030112050200000dab1b00051f01a502160b070d020101181007011008010e050da3020300000da11a000506019b020100000d9102010900370101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1549,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2399 0xcab2bc7098615b2a7f9bb9d09dcd7fd83d30790e2d393df039ef2d4abf101f8f7ffb3f70182b2d582e93ba2d598c723c7fff5910bedaad1db0ac387948d08ebb1d29503c182b1af02f990c687028db4d0e953000601bb01b6c19b28e8f8ed14c986930ae39bcd05eab5eb02f893950195a4af6fa881258dab24b38d16a1cd0a8fa3068ed103afe130000601bb01d71ebf210cab06001a01bb018d0100080be5010e8902000caf2bcb098615b99feeb5f909dfebc9bbb707938acfbcd3039ff998bebd01f9c8dbbf8b0182dcf988d53bb5f19b9b23d3c3f6dd0bf196d29f0ac6bbf9a908eea0c09103c293fde302fa8aeadb028e8bfed556000501b5014bcefbdf28f6978914cfdbf70ae6dae905eca7ef02f98d910195d4e36fcc8d2599af24b38d16a8e90a92c7068ed103b0ed31000501b5013deb1ebf210caf07001901b5010e8801020400070aaa01f702000cbd2bd9098609eaf094fed5079b96c2cbe903a3d086ffc701fbe39de6910183f0f79d8f3bf993a4c123fbf1fca70bfed0d48d0ad2b4dbcb08f8a4c18303c691c99902fdb6eb810290bddf8f4f000601da01a4c8cd29a4c0eb14e788950af2f88b05f2f6fd02fcb8830196fe9970cab725c3bd24b38d16c28b0a9e85068ed103b4d730000601da01b11ebf200cbd06001a01da01f601020000230118181808070404010c2308010b06100000001711080f39151b020f02010202010e28000b079b01c12bdd098609ee83e1b6b9079dbebef4dd03a4d6cb929301fcb3f9f1a501849b9ba2fb3c8cafa7952487b5fdf30c82bcd4d10ad5e9c0e708fb93aeff03c7a395cd02feb18fd50291958cfb4b000601b101bd839129b1df8714edddf90af6b7a705f4e98102fdb1ff0197aecd70eec325cfc124b38d16c9a70aa1a9068ed103b5e330000601b101c51ebf200cc106001a01b101f1010005049001eb02000cc72be3098609f2e1948a8f07a0fab9b28b03a6a0b1ae8501fdad8482830184dad1abdd3ca999ab932498dc80a50c889ed5b70adaf8d8d108ffb9d3f903c8fdc89b02ffe8c6d302929891dd4f000601b101e1daf729c5ccb114f7decf0afbd69105f7d48702fee8f90197f79b71a4d525e1c724b38d16d4910aa69f2a000501b101b501000601b101e31ebf200cc706001a01b101ea010200000de902000cc92be5098609f4aafaa68107a28eb7c6c503a6e3d3b7ab01fdd5b287cd0184efe3aed33cb2e7acbd249ebe818b0c8a94d5d90adcd38b9f0980f18af703c9c6aeb50380a5d8fd0292c3e8d355000501ae014cedf89929cc9bbf14fb89c10afdb5df05f8cd8902ffa5f701988fb571b6db25e7c924b38d16d7df0aa7f1068ed103b7fb31000501ae013eed1ebf200cc907001a01ae01e801000605e801cd2be9098609f7bec6dde507a4b6b3efb903a7ea97c9f701fea68e92e101859a87b4bf3cc683af9124aa8282d70c8e80d69d0ae087f0bb0983dff8f303cad7fae903819ffdd102939b96bf4b000601b10186b2dd29d9b9db1581dfa50b80f4fb05fabf8d03809ff30198bfe97b809125f3cd24b38d16defb27000701b101b98702000601b101811ebf200ccd06001a01b101e301000509c801dd02000cd32bef098609fc9bf9b1bb07a7f2aeace703a9b3fde5e901ff9f98a3bf0185d9bdbda13ce2edb38f24bba885890c93e2d7830ae59788a50988869ded03ccb2adb70382d7b4cf02949e9ba14f000601da01ab8ac329eda785158bdffb0b8693e505fdaa930381d6ed019988b77b80912685d324b38d16e9e527000701da01bad902000601da019f1ebf200cd306001a01da01dc010200001701102f040216051f0a07010c000000210224010c1b13021818020a0403020101021228000a0991010cd52bf1098609fde5dfcdad07a986acc1a103a9f79fef8f01ffc7c6a9890185eecfc0973cecbbb4b924c18a85ef0c95d8d7a50ae6f1baf30989bdd4eb03ccfb93d1038394c6f90294c9f2974c000601af01b7a7e529f3f693158f8aed0b87f3b305fea395038293eb0199a0d17b8091268bd524b38d16edb327000701af01bb9f02000601af01a91ebf200cd506001a01af01d901010000010700810dd302000cdb2bf7098607acc2a6fecf03abc1868b810280c0d0b9e70186ae85c8f93d89a5b8b724d2b088a10c9bbad88b0aec80d2dd098de3f9e503ced5c69f0384cbfdf70295ccf6f953000501a8014ddbffcb2a87e3bd15998bc30b8d929d06818e9b0383cae50199e99f7b8091269ddb24b38d16f89d28000701a801bcf102000601a801c71ebf1f0cdb06001a01a801d201000506ad010ce52c81098607b2a69de4f103ae91b0b9bf02828ab6d5d9018797dfd7c73db9abbf8924ef9a8c9f0ca588d9b50af4c4cfe30994f98cdb03d1c1c5a10386fdd9c90297a7a9c746000501a2014e9991f52aa8ef8315a9e1fd0b95f0a30685eba50385fbdb019ae2a17b809126bbe524b38d178aa328000701a201bfcf02000501a2013ff91ebf1f0ce507001a01a201c701000601a201f92c95098603b3b28596bb02859e838dbd0188eb93f4e33e99b7ccad25a8ee949b0cb8a4dc890b85ccc9ef09a3a3b2c703d799c3a5038be190ed029adc8ee33f000601a20193b6c92aeb868f15cb8ef10ba7acaf068fa5b9038addc7019cd4a57b809126f7f924b38d17aeaf27000701a201c58b02000601a201dd1ebf1e0cf906001a01a201b101000501a2010cff2c9b098603b4fbebb2ad0286978d9e9b0189aac9fdc53eb6a1d0ab25ba9496cd0cbe86dcef0b8adbe1d909a7c9d7c103d8f3f5f3038d98c7eb029bdf93c540000601a201b88eaf2afef3b915d58fc70baccb99069290bf038c94c1019d9cf37b80912789ff24b38d17b99927000701a201c6dd02000501a20140fb1ebf1e0cff07001a01a201ab01010000000d832c9f098603b682afc4f90286e7e9a9af0189d4ee83b13ec9bdd2ff25c5d898990cc1f2ddb30b8e90c6f509aab8c5bd03da85c2a7038e92ecbf029cb6c1b1460006019f01d0c8f32b8c91d515dbe5ab0bb08ab5069482c3038d8ebd019dcda77b809127968324b38d17c0b50d8d89068ed103c7e9300006019f018f1ebf1e0d8306001a019f01a7010100000da502000d852ca1098602879097aef90189ea8086a73ed38bd4a925cbba98ff0cc3e8ddd50b8feaf9c309abeffcbb03dacea8c1038ecffee9029ce298a7019ec795f54fdce6952b92e0e315df909d0bb1ea830694fbc5038dcbbb019de5c175d48f279c8524b38d17c4830ad98d068ed103aea501d5b96fe741991ebf1d0d850c8d0a950983038101e701a5694d372321150f0b07050301130da4010201a200370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1549,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xea902000506019f01000506019901000506018f020100000e890700053701f90207040d017811040318180a020504020210050df71600055d01f3021926251101010221120d050203020e1100052c01eb0100050601e90100050601e50100050601dd0100053501db0239011a181106310c010401070c050200000dd5020c0b0d070518180f020403180414150410050dd3020300000dc93000050601b30100050601ad0100050601a9020100000da702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xeab02000506019f01000506019b01000506018f020100000e8b021906011f0722100104010101162f030110050e891c00051701f9020805040303470c0e182508040c050df71200056901f302040402190a3e181007010902020402020301121500053401ed0100050601e90100050601e50100050601dd0100053d01db0211040612042b081004010101191809040404030114050200000dd5020504060b0b33111f171203010101010110050dd3020300000dc93800050601b30100050601ad0100050601a9020100000da702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1543,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2685 0x609e9019f2bb509861592fcee8dfb09ceb8e0cc950786a9cfafa9039a92f5c48701f68bacf5d10180f3d4bdcf3acbec9c812393f490e70bdbfc85cd0ab3d1fe8b08e2e588a103bbf0d4d902f6a1d88b028aa9ffcf7987ba814aed91cf28ad93ab14b584e70ad8ddf905e1f0bd02f5a5a10193c9d96ebbdd24e99f24a187168bf90a85b7068ed103acbd0186000601b7019b1ebf210c9f06001a01b701a501000502eb01a102000ca32bb909861599f1aaeb8f09d1cae4f6c10788d0b8f985039b98f6fceb01f6dbe0fe8d01819de3c8933adefedafd239fb2b6cb0bdfe692990ab7858adf08e5d3f69d03bd81d8f502f79bfcdf028b81829355000601b40185cc9328baaaff14bbdacb0adc9d9505e3e1c902f69f9d0193f9f56edfe924f5a324a1871693950a88db068ed103adc930000601b401af1ebf210ca306001a01b401a0010006049c01ab2bc1098615a7daa4a5b709d7eeedcb99078d9e8c8cbd039da4f9eeb301f7fcc98f850181f281dd9b3b85a3d8f523b6af82930be7baabb10abdeba48708ebb1d29503bfa3e1ad02f990c687028caf879b51000601b701b6c19b28d4daa714c986930ae39bcd05e7c3e102f893950194daad6fa881258dab24a18716a1cd0a8fa3068ed103afe130000601b701d71ebf210cab06001a01b70195010100000e9102000caf2bc5098615aecee182cb09db80f1f5c5078fc4f5d699039eaafba79701f8ccfd97c101829c90e7df3b98b697f123c1eda7f70beba4b7fd0ac19eb0db08eea0c09103c0b4e5c902fa8aeadb028d8689df5b000501b1014bcefbdf28e1f1fb14cfdbf70ae6dae905e9b4ed02f98d9101958ac96fcc8d2599af24a18716a8e90a92c7068ed103b0ed31000501b1013deb1ebf210caf07001901b1010e900200050de601ff02000cbd2bd3098609e6808189df0797cce7989b03a28080adf501fae6b3b5930183afc5cccd3bdbb6f4a323ea87ac950bf8d7e4870acd919d8108f8a4c18303c4b0b4ab02fdb6eb81028fb6d2cd4f000601ae01a4c8cd299084e114e788950af2f88b05f080d702fcb8830196b3ab70cab725c3bd24a18716c28b0a9e85068ed103b4d730000601ae01b11ebf200cbd06001a01ae01fe01000609cc01c12bd7098609e99285b48b0799f3d0e1f703a38681e6d901fbb6e7bdcf0183d9d4d7913beec9b39f23f5c5d1f90bfcc1f0d30ad0c4a9d508fb93aeff03c5c1b8c702feb18fd502908dd5914b000601b101bd8391299d9cb514edddf90af6b7a705f1f1e302fdb1ff0196e3c770eec325cfc124a18716c9a70aa1a9068ed103b5e330000601b101c51ebf200cc106001a01b101f901000506ed01f302000cc72bdd098609eded8bf3cd079dadef90c103a4cf83fbef01fcafb5caa9018498eba6f73c8ba591d92486e38acf0c82a183c50ad5d0fcd308ffb9d3f903c79afef102ffe8c6d302919098f74f000601b201e1daf729b0fff314f7decf0afbd69105f4dbb502fee8f90197abf171a4d525e1c724a18716d4910aa69f2a000501b201b501000601b201e31ebf200cc706001a01b201f20100080ca001000cc92bdf098609efb68e88e3079ec1a3f5af03a59284d8a101fcd7cfcec70184adf2ec993c94eeb197248cc29dc10c849689eb0ad7aac2fd0980f18af703c7e3c0ff0380a5d8fd0291bbda994d000501ae014cedf89929b7cbdd14fb89c10afdb5df05f5d3fb02ffa5f70197c3ff71b6db25e7c924a18716d7df0aa7f1068ed103b7fb31000501ae013eed1ebf200cc907001a01ae01ef01000601ae01cd2be3098609f2c892b38f07a0e88dbf8b03a69886918501fda883d7830184d881f6dd3ca880f093249880c3a50c888096b70adaddcfd10983dff8f303c8f4c59b03819ffdd1029292dcdd4b000601ae0186b2dd29c4e3b11581dfa50b80f4fb05f7c58703809ff30197f49b7ac39325f3cd24a18716defb27000701ae01b98702000601ae01811ebf200ccd06001a01ae01eb01000601ae01d32be9098609f7a398f2d107a4a2abedd503a7e188a69b01fea0d1e3dd01859798c6c33cc4dccecd24a99dfbfb0c8ddfa9a90adfeaa2cf0988869ded03cace8bc50382d7b4cf029395a0c34b000601ae01ab8ac329d8c6ef158bdffb0b8693e505faaed90381d6ed0198bcc57ac3932685d324a18716e9e527000701ae01bad902000601ae019f1ebf200cd306001a01ae01e301010000000cd52beb098609f8ec9b87e707a5b5e0d2c303a8a48982cd01fec8ebe7fb0185aca08be53ccea5ee8b24aefd8eed0c8fd4afcf0ae1c3e8f90989bdd4eb03cb96cdd3038394c6f90293c0e1e552000601b101b7a7e529df92d9158f8aed0b87f3b305fba79f038293eb0198d4d37ac393268bd524a18716edb327000701b101bb9f02000601b101a91ebf200cd506001a01b101e1010100000ddb02000cdb2bf1098609fdc7a1c7a907a8efff818d03a9ed8b97e301ffc1b9f4d50185ebb6dbcb3ceb81ccc524c09ac7c30c95b3c2c10ae6d0bbf7098de3f9e503ccf093fd0384cbfdf70294c3a5cb55000501a8014ddbffcb29f2f69715998bc30b8d929d05fe90f10383cae501999cfd7ac393269ddb24a18716f89d28000701a801bcf102000601a801c71ebf200cdb06001a01a801da01000506dc010ce52bfb098607aed186f9b303acbc8ee5dd02818abc89eb0186d4dcb5f53d9aefe9fb24dcf6a5fd0c9efce1ff0aef909bc90994f98cdb03cfdadec30386fdd9c902969cebf546000501c1014e9991f52a93f1a915a9e1fd0b95f0a30682ebcf0385fbdb019a95c37ac39326bbe524a187178aa328000701c101bfcf02000501c1013ff91ebf1f0ce507001a01c101cf01010000011b30040709012d0511040103010e14000705a3010db902000cf92c8f098607ba9396e9ff03b1da9681d102849cc0b4970188a7a7eac93dfacca4e72596ade2f10cb28fa0fb0b808fdaed09a3a3b2c703d5aff3cf038be190ed0299cff8c94a000601a50193b6c92ad5e7cd15cb8ef10ba7acaf068ca18b038addc7019c86cf7ac39326f7f924a18717aeaf27000701a501c58b02000601a501dd1ebf1f0cf906001a01a501b801000501a501b302000cff2c95098603b3a39896e70285958ec0f10188e6bebaaf3e97a883a125a7cb9bc70cb7eeb3ed0b859cadeb09a7c9d7c103d789b9f9038d98c7eb029ad2bcaf43000601a501b88eaf2ae9cb8b15d58fc70baccb99068f8add038c94c1019ccef97ac3932789ff24a18717b99927000701a501c6dd02000501a50140fb1ebf1e0cff07001a01a501b2010200000daf02000d832c99098603b4a999cfcb0285e5c2c9ad018990cdc4f33eaabac29d25b389c1ab0cbbd8c0b90b88cfbabf09aab8c5bd03d89abe95038e92ecbf029ba9bef349000601a901d0c8f32af6e2df15dbe5ab0bb08ab50690fbe9038d8ebd019cff957ac39327968324a18717c0b50d8d89068ed103c7e930000601a9018f1ebf1e0d8306001a01a901ae01020000010700810dad02000d852c9b098603b4ec9aabfd02868ddccdcb0189a5d58a953eb483e1db25b8e8d49d0cbdcdc6df0b8aa980e909abeffcbb03d8e380a3038ecffee9029bd58095019df8c7bf4fdce6952afdaec915df909d0bb1ea830691f4af038dcbbb019d97a37ac393279c8524a18717c4830ad98d068ed103aea501d5b96fe741991ebf1e0d850c870a950983038101e701a5694d372321150f0b07050301130dac010201ac003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1543,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 135 0xeb30200050601a70100050601a1010005060197010005060193020100000e810700050601fb0100050601f30100050601f10100050601ed0100050601e50100050601e30100050601db0100050601d10100052101bb020810250c16021007012907120102030110050db9020300000db31c00050601af020100000dad02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1543,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 139 0xeb30200050601a70100050601a3010005060197010005060193020100000e810700050601fb0100050601f50100050601f10100050601ed0100050601e50100050601e30100050601dd0100050601d10100052501bb020407151b180b02040202220a05010d010702010214050db9020300000db52000050601b1020100000dad02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block25 (.cons rankEight1155Head1301component_01Block24 (.cons rankEight1155Head1301component_01Block23 (.cons rankEight1155Head1301component_01Block22 (.cons rankEight1155Head1301component_01Block26 (.cons rankEight1155Head1301component_01Block27 (.cons rankEight1155Head1301component_01Block28 (.nil))))))))
      16 1141 0xb0a01b3020103000705e901b102000c912bad098615859cc19dc709c898cc99890781deeb89ed03988899b38301f4eba8ebb501809feadceb3aa5df87a522fd85eae30bd4accea10aacf0829708d8e187af03b9d080dd02f2f5d7e50288fce6eb78b8dda54a97c4e12892f4b7149dd8c90accc0d705de90d102f1faaf0192e9dd6dbdb324bf9124b38d15f2d709f9f9068ed103a8d3018a000601b601d51ebf210c9106001a01b601b001000505e901a901000504b301b30986158fd0b0d5d109ccf5feecdf07859ae5c79b0399d1ffcef501f5e4b2fc930180dfa0e5cd3ac2c98ba3238eabed950bda8ecf870ab1ff9a813b000604b301bbaab3ab04000604b30189ffebcd78f4a5a308000504b301a6e1e103000904b301e0fbd703000604b301b2ab02000704b301b38d02001804b3011a01b301a801000502e9010c9f2bbb0986159dc09acb8909d39d97dca70789eade9983039bdf87f48d01f785eb92bb0181b3e8f1a53ae98190cb23a5b3f0ad0be1e6d08f0ab8e8e4b93e000604b601bdcdcc9304000604b6018baec7a579c3dacb08000504b601c19e9903000904b601e4dfdf03000604b601939302000704b601b38d02001804b6011a01b6019d0101030007038001a3010006038001b88fc5e509d6b0e4948b078c92dac1f7039ce5cc86d901f7d6c79dcf0181de8cf7913afc9d939f23b0f7f1f90be5d2d0d30abc9dc9d536000604d601bedf98c704000704d60185f59179ebb59f07000504d601cebcb503000904d601e6d1e303000604d601c3c702000704d601b38d02001904d6018d0100190380011104d60108038c01a302000c972bb709861596ce83aca509d08c98e5cb0787c4d6b9b7039ad9b2f79901f6b5d1e18f018189e7e3d13ad5f4fedf2399f9b2b90bddfde6930ab5b6e89508dd87aca903bcbcf88702f4ad8ee3028ad7e1d1799ca0df4abc9cc728b48af514a7d99f0ad1dfc105e2efa302f3b1a90193e3876df3c524d19724bf9115fdc109feef068ed103aaa5018a000501b6013cf31ebf210c9707001a01b601a2010200000e9902000c9f2bbf098615a4c2b89ebd09d6b5bcbcb3078c9692dfbf039ce794949101f7d7bfa5d70181decbe9893afcb9dea723b18985b10be5d8acbb0abca2d3ad08e2e588a103bee0f18f02f6a1d88b028c86f78979ebf0a74aed91cf28ced08d14b584e70ad8ddf905e6d4cb02f5a5a10194c48f6ebbdd24e99f24bf91168bf90a85b7068ed103acbd0190000601d6019b1ebf210c9f06001a01d601980102000021020108240e0e0f020e0005010101191601100403010101180b000701bb010e9302000ca32bc3098615abbcd2d7c909d9ca8ea7e7078ebef0f2c3039dee84e2cd01f8a8b687fb018288fdebe53b8fdc8e8b23bcd0eeed0be9c5cfcf0abfd8c8f908e5d3f69d03bff2edd302f79bfcdf028cdec1e57a93d88b4b85cc9328dbf2d914bbdacb0adc9d9505e8c79f02f69f9d0194f4d36edfe924f5a324bf911693950a88db068ed103adc901d5b96fe73daf1ebf210ca30c910a950983038101e701a5694d372321150f0b07050301130e92010201b400190101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1531,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2179 0xcbd2bc7098615b1ac9192fd09dc9fd99ff30790b9b0b0ff039edff38ad101f8ecded3970182ace2abc93b9ffe93e723c6b28bf10bece683fb0ac2ca9fed08f8a4c18303c0ee8acf02fdb6eb81028da8b9c953000601b101a4c8cd28e78ccd14e788950af2f88b05ea948b02fcb88301959dcf70cab725c3bd23fcfb16c28b0a9e85068ed103b4d730000601b101b11ebf210cbd06001a01b1018f010100000e8b02000cc12bcb098609dfaecdafaf0792ddf4bcab039fe4ef8fe501f9bcc2d6a30182d6c7bfbd3bb2fdcbb323d1e4fa850bf0cca8d70ac5f9fbb108fb93aeff03c1fdfebb02feb18fd5028dfee5bd55000601b101bd839128f4979114edddf90af6b7a705ec83a702fdb1ff0195cdbb70eec325cfc123fcfb16c9a70aa1a9068ed103b5e330000601b101c51ebf200cc106001a01b1018a01000501b1018302000cc72bd1098609e484fbc6c9079694dacdad03a1aca997c301fab498daf50183959f9dab3bcfbcdee523e2f19fa30bf6a5dfe10acb81c4d708ffb9d3f903c3d5ec9d02ffe8c6d3028f80a7ab4f000601b101e1daf72987e6f714f7decf0afbd69105eeea9102fee8f90196959d71a4d525e1c723fcfb16d4910aa69f2a000501b101b501000601b101e31ebf200cc706001a01b10182010200000e8102000cc92bd3098609e5ccb5cea70797a6fcd38303a1eee79a8d01fadc8adcbb0183aa91e7a53bd8fcbacb23e8cad6ad0bf898f28f0accd9b2b90980f18af703c49de6930380a5d8fd028fabbda555000501e0014cedf899298eac9914fb89c10afdb5df05efe1df02ffa5f70196ad9371b6db25e7c923fcfb16d7df0aa7f1068ed103b7fb31000501e0013eed1ebf200cc907001901e0010e8001020000052b29060a000517012d021202020301100000001a021a08100b1d0102010101011915010118011e000d039001cd2bd7098609e8dba9dde30799cbc0deaf03a2f3e39fa101fbabeedfc70183d3f6fb993bebfbf29723f3fdc4c10bfbff96eb0ad0898dfd0983dff8f303c5add9ff03819ffdd1029081e9994b000601ae0186b2dd299bb6dd1581dfa50b80f4fb05f1d0fb03809ff30196dcff79c99725f3cd23fcfb16defb27000701ae01b98702000601ae01811ebf200ccd06001a01ae01fb01000508c9010cd32bdd098609edb1d7f4fd079d82a6efb103a4bb9da6ff01fca3c4e499018492ced9873c88bb85c9248589e9df0c81d8cdf50ad590d7a30988869ded03c785c7e10382d7b4cf029183ab874c000601e201ab8ac329af86c3158bdffb0b8693e505f4b7e50381d6ed0197a4e179c9972685d323fcfb16e9e527000701e201bad902000601e2019f1ebf200cd306001a01e201f3010100001b0404161f230403012c110501030101010112000000020201180f1b060c0202030301141805140202011430000a08ad010cd52bdf098609eef991fcdb079e94c8f58703a4fddba9c901fccbb6e5df0184a7c1a3813c91fae1af248ae3a0e90c83cbe0a30ad6e8c5850989bdd4eb03c7cdc1d7038394c6f90291aec1814c000601b101b7a7e529b5cbe5158f8aed0b87f3b305f5afb3038293eb0197bcd779c997268bd523fcfb16edb327000701b101bb9f02000601b101a91ebf200cd506001a01b101f1010100000deb02000cdb2be5098609f3cfc093f507a1cbaf868903a6c595b1a701fdc38ceab10184e69980ef3caeb9f4e1249befc6870c89a597ad0adbf08eab098de3f9e503c9a5afb90384cbfdf70292b082ef55000501b5014ddbffcb29c99bcb15998bc30b8d929d05f8969d0383cae5019884b979c997269ddb23fcfb16f89d28000701b501bcf102000601b501c71ebf200cdb06001a01b501ea010203000706f001df02000ce52bef098609fbb4e2bacb07a7a6d9a2b703a991cbbe9901ff8ac6f28f0185ced5f2d13cddf8bfdf24b8aed9b90c92e4f3930ae4a7b3950994f98cdb03cc8d91870386fdd9c9029487f0d14f000501ab014e9991f529e9f5f515a9e1fd0b95f0a305fceca30385fbdb0198fc8779c99726bbe523fcfb178aa328000701ab01bfcf02000501ab013ff91ebf200ce507001a01ab01de010200000dc902000cf92c83098607b2ddaddb9303aeaab7d7fd028299bb81cb01879fcfd6953dbcf5d5db24f1ad809d0ca5e4aadf0af595fce909a3a3b2c703d1dcd4a3038be190ed0297b7cc954f000601a80193b6c92aabaac915cb8ef10ba7acaf068698af038addc7019aeba379c99726f7f923fcfb17aeaf27000701a801c58b02000601a801dd1ebf1f0cf906001a01a801c801020000000cff2c89098607b69493ec9503aff1f1dfdb02839191869d0187dea7b4833dd9b4e98d2582b9a5bb0cabbde1e90afa9dc68f09a7c9d7c103d3b4c285038d98c7eb0298b98e834c000601a201b88eaf2abefaaf15d58fc70baccb990688ff99038c94c1019bb38579c9972789ff23fcfb17b99927000701a201c6dd02000501a20140fb1ebf1f0cff07001a01a201c101010000000d832c8d098603b0f6ede4ef0283e0f589a90188888cc7f73decb4a0d9258dec93cf0cafa486c50afdcda1d309aab8c5bd03d4c4b5f1038e92ecbf02998fb9f746000601c601d0c8f32acc84f315dbe5ab0bb08ab5068aeeb5038d8ebd019be2f179c99727968323fcfb17c0b50d8d89068ed103c7e930000601c6018f1ebf1e0d8306001a01c601bd010100000f1e071a06290118150313060c00000008050857124a05600c0d0a20000a01ca010d852c8f098603b1b9abe7b9028488e78aef01889cff91f13df5f3fcbf2593c5cad90cb19798f30affa58fb509abeffcbb03d58cafe7038ecffee90299bacff1019cdbaad34fdce6952ad2ca9515df909d0bb1ea83068be683038dcbbb019bfae779c997279c8523fcfb17c4830ad98d068ed103aea501d5b96fe741991ebf1e0d850bfb0a950983038101e701a5694d372321150f0b07050301130dbb01010000010700810da302150201100b01041c0101011110080201020412050da1020301c000330101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1531,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xeb9020c050205021e2a181701150201110712000675010eb30200052501a902050101010218440718300c050403060f0249130614050ea7020300000ea320000506019101000506018b010005060183020100000e810700051a01fd020a08013610081701171918010c0f00051e01f50100051e01f3020a0d01240c0428020115140503021601101300053801eb0100050601df0100050601c90100050601c30100050601bf020100000dbd020d060619070d1c0e0102030201162f03010112050200000da302012300430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1531,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 236 0xeb9027e0d1d2f0118140408010f010f000501b8010eb30200051f01a902150405014204100402020316191a0e050ea7020300000ea31a000506019101000506018b010005060185020100000e810700051c01fd02141c20100b0303041721080407010e1100052201f50100052201f30222261c140e080101290708010703100005010101140200054301ed0100051d01e102151a05182503011f110e0c060c050ddf020300000dc91800050601c30100050601bf020100000dbd021f49110202030d22061101020c050200000da5020f070101111f2e011108130401190e050da302033000430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block33 (.cons rankEight1155Head1301component_01Block34 (.nil)))
      19 1496 0xedb020100000ed302150904010d24140416010c0d0920070110050ed11d00051b01cd020c07061f0435020502090f170113020410050ecb020318000504e0010a0caa010b06b001872b91098614d4e4cbc7c709b296b9cf8906f1cc9997ed0390dce8c58301f0b7d8a9b57df8ccdeeb399fc5e5a522acc3bce30bb9c194a10a95868c9708d1cbf4b903b1d7aedd02f0c3fc9302849ae8eb76a3bba549dab2b727b6beb7148d828f0ac3e2d105d0f6d102efc9b9019097dd6ce39524a18723fcfb15e0d109f1df068ed103a5f50185000601c901a31ebf210c8706001a01c901d9010100000802150617011868300d0d0f0c12000801cf01d102000c8d2b97098614df88fdfacd09b6ece7e6a306f582ffa8ef0392a4a2cce101f1afaeae877eb7a4bcd939bc84f8d722bdcfe2810bbf9acbab0a9a8dd5bd08d5f299b303b3af9cbf02f1fbb39102859caad976deaad749ff8a9d27ca8e9d149782e50ac981bb05d3ddbb02f180b30190dfbf6d99a724b38d23fcfb15ebbb09f6d5068ed103a7c70189000601cf01c11ebf210c8d06001a01cf01d00102000005183909010301191104010208090402010112180008069a01cb02000c912b9b098614e5f6ca9cd109b9fbdbf5df06f7a7c3b49b0393a99ed1f501f1ff92b1937ee189d0cd39cf84b0a322c982d0950bc380f0870a9dbdb18108d8e187af03b4bf90ab02f2f5d7e50285f2d6cd7785caa34a97c4e127d798e1149dd8c90accc0d705d5ccd702f1faaf01918fab6dbdb324bf9123fcfb15f2d709f9f9068ed103a8d30189000601b601d51ebf210c9106001a01b601ca010200000ec302000c972ba1098614f09afccfd709bed28a8cf906fadea9c59d0394f0d8d9d301f2f6e8b5e57f9fe1aebb39ebc3c3d522da8ef5b30bc8daa7910aa2c4faa708dd87aca903b696fe8d02f4ad8ee30286f498bb5a000601e301bc9cc727eae8c714a7d99f0ad1dfc105d8b3c102f3b1a90191d78d6df3c524d19723fcfb15fdc109feef068ed103aaa530000501e3013cf31ebf210c9707001a01e301c201020000090a02020114033111040101141d110401010101140000000c01131d181002010514041817020e2c000a05f1010c9f2ba9098614fdf69593df09c4eff2abf106ffa7b1dbf50396fad0e3fb01f496b0bbfd7ff3abd6a33a91c2b2ed22f0f4d1db0bd0a6f0c90aa9a4b1af08e2e588a103b8b6e5e502f6a1d88b0288a0f0a351000501b4014aed91cf2884fdcf14b584e70ad8ddf905dc91f902f5a5a10192b6e56ebbdd24e99f23fcfb168bf90a85b7068ed103acbd31000601b4019b1ebf210c9f06001a01b401b701000504b7010ca32bad09861584e3e1b5e309c7fee6bbad0781cbf5e7a10397ffcce98f01f4e694bf8901809d90ea973aa4c1eab922fca7bfef0bd48d95a50aacd48cf308e5d3f69d03b9c6d9d102f79bfcdf0288f79c9752000601cf0185cc932892889314bbdacb0adc9d9505de819502f69f9d0192e6d16edfe924f5a323fcfb1693950a88db068ed103adc930000601cf01af1ebf210ca306001a01cf01b101010000480c110c0201010211081501010113061016000702f0010ea702000cab2bb509861592bef9f9eb09ce9ccedaa5078694fdfdf9039a89c4f3b701f685dcc5a10180f0db91ff3acac0d9d123938d9c970bdbd9dedd0ab3b3c3fb08ebb1d29503bbe6c1a902f990c687028aa3f3ff56000601b401b6c19b28ac9d9b14c986930ae39bcd05e1dfcd02f893950193c6a96fa881258dab23fcfb16a1cd0a8fa3068ed103afe130000601b401d71ebf210cab06001a01b401a601020000000caf2bb909861599acc69bef09d1abc2e9e10788b9c289a5039b8ec0f8cb01f6d5c0c8ad01819ac0a5f33addc0919d239ec08aab0bdfc083b90ab6e39fbf08eea0c09103bcf6b59502fa8aeadb028afa9ff3019cdbaad34bcefbdf28b9a7df14cfdbf70ae6dae905e3cee902f98d910193f6956fcc8d2599af23fcfb16a8e90a92c7068ed103b0ed01d5b96fe73deb1ebf210caf0bfb0a950983038101e701a5694d372321150f0b07050301130ea1010101b700230101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1523,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2576 0xeb302000cab2bad09861584acdddce309c7e5e4e4ad0781b9c9f4a10397f7a1cc8f01f4e194948901809ac1b5973aa3a9afb922fbcc82ef0bd3eed6a50aacb983f308ebb1d29503b9bdd6d102f990c6870288f1e79756000601b701b6c19b28919f9314c986930ae39bcd05ddf29502f893950192e3d16fa881258dab23e4f316a1cd0a8fa3068ed103afe130000601b701d71ebf210cab06001a01b701b201000501b701ad02000caf2bb10986158b95df828709caf2ce8cc90783dccaabad0398fbc4d9c301f5b0c2e8f50180c48acfab3ab69c8ce52386f7a1a30bd7d2b5e10aafe6bed708eea0c09103baccea9d02fa8aeadb0289c7d9ab55000501b7014bcefbdf289ea0f714cfdbf70ae6dae905dfe09102f98d910193939d6fcc8d2599af23e4f316a8e90a92c7068ed103b0ed31000501b7013deb1ebf210caf07001a01b7010513ac010e9b02000cbd2bbf098615a385a3c4c509d5dfbed9ab078bd78bec97039ccabfc8b901f7c6a691ef0181d5caeaf13af8add3bf23aececbd90be4efc3f30abbc5ccb508f8a4c18303bec1eee702fdb6eb81028bf4a8f156000601b401a4c8cd28cbe79514e788950af2f88b05e6a18313000601b401b9e770cab725c3bd23e4f316c28b0a9e8511000511f501d701000601b401b11ebf210cbd06001a01b4019a01000608a701c12bc3098615a9eea4e9e909d8eca881c7078dfa8ca3a3039dcee2d5ed01f895d4e6db0181ff9485853b8ba0b0eb23b9f9ea8d0be8d3a3af0abef3879908fb93aeff03bfd182b302feb18fd5028cca9b8551000601ae01bd839128d8e8f914edddf90b000501ae01fbd3a903000501ae0194e9b370eec325cfc123e4f316c9a70aa1a9068ed103b5e318000601ae01c51ebf210cc106001a01ae019501000601ae01c72bc9098609ddbfc5fdf10791aeccf5f5039f9597a9fb01f98cdae5fd0182bdc1eca33ba7ccbced23cafad7db0beea8f2c90ac3f79faf08ffb9d3f903c1a7dfe502ffe8c6d3028dcb86a34b000601ae01e1daf728ecabcf14f7decf0b000601ae01849f02000601ae01b0e571a4d525e1c723e4f316d4910aa69f11000501ae01b501000601ae01e31ebf200cc706001a01ae018d01000606f301c92bcb098609df85fad1ff0792c08d91bb039fd7a8f0d501f9b4b290b30182d2a6b9ad3bb185ebc323d0d0a6f50bf09ae2a70ac5cdfce10980f18af703c1efa9cb0380a5d8fd028df5ffad4b000501b1014cedf89928f2ecc114fb89c10ab2a6c504fee9f114000601b101c8cb71b6db25e7c923e4f316d7df0aa7f1068ed103b7fb17000501b1013eed1ebf200cc907001a01b1018b010100000e8702000ccd2bcf098609e292e3fa9b0794e38dc8c703a0dbcbfe8901fa83e0e59f0182fbefd3c13bc3f8c8ef23dbfbc5a90bf3fec1e30ac8fbb7c50983dff8f303c2febd9703819ffdd1028ecbf1c155000601b10186b2dd28ffeea51581dfa50b00050cb40180b5950300050cb40195f89771dae725f3cd23e4f316defb0aab95068ed103b98718000601b101811ebf200ccd06001901b1010e860200050cb401ff02000cd32bd5098609e6e681f6c5079897ce9b9903a2a280d29701fafae6e4c10183ba9dbadf3be0a4d4f123ecfcb2f70bf9d490fd0acdffcfdb0988869ded03c4d59ac90382d7b4cf028fccdcdf4f000601b501ab8ac32993b0fb158bdffb0b8693e505f0bded0381d6ed0196bfc978f7ef2685d323e4f316e9e527000701b501bad902000601b5019f1ebf200cd306001a01b501fe0102030007049101fd02000cd52bd7098609e8acb6cad30799a98eb6df03a2e49298f101fba2be8ef70183cf8287e93be9de83c723f2d282910bfbc680db0acfd6ad8d0989bdd4eb03c59ce4af038394c6f9028ff7d5e94f000601ae01b7a7e52999f1ed158f8aed0b87f3b305f1b4eb038293eb0196d7af78f7ef268bd523e4f316edb327000701ae01bb9f02000601ae01a91ebf200cd506001a01ae01fc010006048b01db2bdd098609ecffd4c6fd079cddcf89b103a4aac6ecff01fc99c48e9901848dafef873c868a8fc92483d2efdf0c819bcff50ad4dac5a3098de3f9e503c6f3c1e10384cbfdf70290f8c1874b000501ae014ddbffcb29adb4c315998bc30b8d929d05f499e50383cae501979ee178f7ef269ddb23e4f316f89d28000701ae01bcf102000601ae01c71ebf200cdb06001a01ae01f50100050485010ce52be7098609f4dfdbebc307a2b590938f03a6f59ecec101fddff8e2a70184f5a6f0b93cb5a8f8f7249ffefbe10c8ad4fecb0add8c989d0994f98cdb03c9d9b2df0386fdd9c90292cf9eb94c000501af014e9991f529cdf8fd15a9e1fd0b95f0a305f8ecdb0385fbdb019895df78f7ef26bbe523e4f3178aa328000701af01bfcf02000501af013ff91ebf200ce507001a01af01e901000905d501d302000cf92bfb098607ade492a6cb03ac8ace91c50280ece28ac30186c594f39d3d93e6cbd324d8d793e50c9dc7dbf70aedefbe9109a3a3b2c703cfa594db038be190ed0295fcd99d49000601a80193b6c92a8f81f115cb8ef10ba7acaf068292c7038addc7019a83db78f7ef26f7f923e4f317aeaf27000701a801c58b02000601a801dd1ebf1f0cf906001a01a801d201020000000cff2c81098607b198d2f99d03add182e5d30281e3e889e5018783c2dabb3db092d7d524e9d881b30ca39dab910af2f3d6a709a7c9d7c103d0fbf28d038d98c7eb0296fdc4bb4c000601a801b88eaf2aa2c4c715d58fc70baccb990684f7c1038c94c1019acb8d78f7ef2789ff23e4f317b99927000701a801c6dd02000501a80140fb1ebf1f0cff07001a01a801cb01010000000d832c85098607b3bbd3b0a903aed5a5f3870282b396ded10187ad8bf4cf3dc385b58124f5839fe70ca7818acd0af6a1918b09aab8c5bd03d28b85d9038e92ecbf0297d3b6cf4c000601d601d0c8f32aafc6ab15dbe5ab0bb08ab50686e5bd038d8ebd019afad978f7ef27968323e4f317c0b50d8d89068ed103c7e930000601d6018f1ebf1f0d8306001a01d601c7010100000a010131021038090a0219030c00000013052325050b0301020218180c05020102010101142a000a02e2010d852c87098607b4cd93cbef03af97b7b9e10282daee89870187c1f0c1d93dccbee3d724fad8ef810ca8f2faab0af7f7eebd09abeffcbb03d2d2cfbf038ecffee90297feafd9460005019d014fdce6952ab6879d15df909d0bb1ea830687dcbb038dcbbb019b92bf78f7ef279c8523e4f317c4830ad98d068ed103aea5310005019d0141991ebf1f0d8507001a019d01c501010000010700810dad02000d9d2c9f09860189bba7ded13ebdef93df25bedca5b90cbfc9b7930b8c88cf9509bd8990a303d9adc5870394addae1029c81dcd1019bf2c28b50efc5ad28c9b1e713ebd59b0ab2a6c505a096e502eae7cd019db08778f7ef27e49d23e4f317efab0aece5068ed103b4bd01d5b96fe73bbf1ebf1c0d9d0bf30a950983038101e701a5694d372321150f0b07050301130dac010200000da902120f01150a010b0202011d0709040e050201b6003f0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1523,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 130 0xebf0200050601b30100050601af01000506019b01000506019701000506018f01000506018d010005060187020100000e810700050601fd0100050601f70100050601eb0100050601d30100050601cd0100050601c90100051c01c7020902011e471603090b03011404010e050200000dad020100000da902011f00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1523,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 168 0xebf0200050601b50100050601af01000506019d01000506019701000506018f01000506018d010005060189020100000e810700051d01ff020103020d05366117014007020c050dfd1200052501f70100050601eb0100051f01d5020c05062d330115030a0b031008010e050dd3020300000dcd1a00050601c90100051e01c70223090f0204020101031818090a02030110050200000dad020100000da902012100430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block37 (.cons rankEight1155Head1301component_01Block38 (.nil)))
      17 1251 0xef90200050601e70100050601df0100052001d9020102020201010d01b201010a320c010e050ed7020300000ecf020100000ec5022200190aad010705f201f902000bfb2afd098614b2c0ce9db309a2cbf581dd06e695c4df91038bc3fcab9f01eda8e499f97ca7d2fba738c0c8cfa921f3c595ff0ba6c1dcd50a8497c2c308c8ffaac503ac87ebc102edd58e970280eb8da774df9da9499182eb26f589e313f980e30ab9a4fd05c7cac502ecdbc5018ea8c16bf6f123fcfb23e4f315cafd09e7f3068ed103a2d10189000501b2013be71ebf210bfb07001a01b201f801000607a901872b89098614c6fbd28d9f09abf2b0fab106ecfec684b5038ed0e5d3bb01ef96f098bd7da4aec9e338f9a0e7ad2295c6f19b0bb1ecfb890a8e9ff2ef08d1cbf4b903afb5a6a502f0c3fc930282ece3e375d4adad49dab2b7279c8f8f148d828f0ac3e2d105cd94b902efc9b9018fb7a56ce39524a18723e4f315e0d109f1df068ed103a5f50185000601b501a31ebf210c8706001a01b501e5010100000edd02000c8d2b8f098614d19994859509b0c5cef6db06f0b386d7870390979aa7c901f08df697df7de2dcb1813995ccf3af22a6c7dee90bb7c2caa30a93a48b8508d5f299b303b18c83d702f1fbb3910283edcf81768ef5af49ff8a9d27afd1e5149782e50ac981bb05cff9b302f180b3018ffed76d99a724b38d23e4f315ebbb09f6d5068ed103a7c7018f000601d201c11ebf210c8d06001a01d201dc01020000130e3f0f0403010112060a0b0201050604040501141a000705de010ed702000c912b93098614d88295aab909b3d2b89ef706f2d6878e9303919bbdb4fd01f0dda4eccb7e8ca5cb9539a8bfd0db22b1f2fd9d0bbba6a9df0a96d1c5e908d8e187af03b29b97a302f2f5d7e50284c3c19555000601ba0197c4e127bcd3c9149dd8c90accc0d705d1e7af02f1faaf0190aea36dbdb324bf9123e4f315f2d709f9f9068ed103a8d330000601ba01d51ebf210c9106001a01ba01d601020000010700810ecf02000c972b99098614e29fd7a2af09b8a5d69ba106f68ac7e0e50392e1f2898b01f1d4aaebed7ecad3b2b339c4ebdcdd22c2f3eaeb0bc0fbf8f90a9bd5ddff08dd87aca903b3f1f4d502f4ad8ee30285c4acb35e000601b601bc9cc727d0969f14a7d99f0ad1dfc105d4cca902f3b1a90190f5d56df3c524d19723e4f315fdc109feef068ed103aaa530000501b6013cf31ebf210c9707001a01b601ce010200000ec302000c9f2ba1098614eff1d9ecf709bebfa8ebd906fad0c8cefd0394eab8a3f301f2f38895c57f9de5e6db39ead197b522d9caa7d30bc8c3b7f10aa2b0d3c708e2e588a103b6909bed02f6a1d88b0286f090db5a000501b3014aed91cf27ea99e714b584e70ad8ddf905d8a8a102f5a5a10191d4ed6ebbdd24e99f23e4f3168bf90a85b7068ed103acbd31000601b3019b1ebf210c9f06001a01b301c201020000000ca32ba5098614f6dadb929b09c1cc9293f506fcf3c986890395eedbb1a701f3c2b6eab17fc7af80ef39fdc3f4e122e4f5c6870bcca797ad0aa5de8eab08e5d3f69d03b79fafb902f79bfcdf0287c682ef019bf2c28b4b85cc9327f79bcb14bbdacb0adc9d9505da969d02f69f9d019284b96edfe924f5a323e4f31693950a88db068ed103adc901d5b96fe73daf1ebf210ca30bf30a950983038101e701a5694d372321150f0b07050301130ebd010101b6001f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block32 (.cons rankEight1155Head1301component_01Block29 (.cons rankEight1155Head1301component_01Block30 (.cons rankEight1155Head1301component_01Block31 (.cons rankEight1155Head1301component_01Block36 (.cons rankEight1155Head1301component_01Block35 (.nil)))))))
      14 587 0xedb0200055201d3020f080108020e163001181b1303010e050ed11400051b01cd0214070e190a2b0203181607020907010110050ecb020300000ec51c000c1e011e14010ec1020100000ebb0209000c049f010c8d2ba3098614f3f0dceae109c0a7cd8dcf06fbfaf4a3cb0395b7ef84c501f3a1c2cfc37fb690ce9d39f5d980d322e09be6e50bcadeccf70aa4ac859108d5f299b303b6e481db02f1fbb3910287a2b49d77d5bad349ff8a9d27f1e8f1149782e50ac981bb05d9b3c702f180b30191f0db6d99a724b38d24a18715ebbb09f6d5068ed103a7c70186000601b201c11ebf210c8d06001a01b201bf01000601b201912ba7098614fae599c7f509c3b9d1b7fb06fea1ddeda70396bdf0bda901f3f1f6d7ff7fe09fd8e13a88ebbfcf22ebda8cc90bcec8d9c30aa7df91e508d8e187af03b7f585f702f2f5d7e50287f9b6e177fd81cf4a97c4e127ff80c5149dd8c90accc0d705dba4d302f1faaf0192a0f76dbdb324bf9124a18715f2d709f9f9068ed103a8d30185000601b301d51ebf210c9106001a01b301b901000501b3010c972bad0986158593f4d3d309c894d7f7bd0781dbfc9bf1039886f2d2bf01f4eac4e4d901809fb6a8c73aa5c79e8922fcf7c59f0bd4a7ecb50aacebe4e308dd87aca903b9cecca102f4ad8ee30288fbfac778b8ac894abc9cc72892e48314a7d99f0ad1dfc105de8ea502f3b1a90192e9a16df3c524d19724a18715fdc109feef068ed103aaa501d5b96fe73cf31ebf210c970c870a950983038101e701a5694d372321150f0b07050301130eb1010101b000190101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1511,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2512 0xcbd2bb30986158dcaff8ef109cbff96efbf0784c3d584fb0399aab2a59501f5ccd1aff30180d2e7c9ed3abcf4f383238af9abb50bd8fde3e70ab0fecfa108f8a4c18303baffc58b02fdb6eb810289e68fed53000601bb01a4c8cd28a2ef8114e788950af2f88b05e0b4b713000601bb01a48b70cab725c3bd23c0e716c28b0a9e85110005129c01d701000601bb01b11ebf210cbd06001a01bb01ab01010000010700810ea702000cc12bb709861594ad8ff98509cf88effceb0786e4affdd7039aadcffef901f69bafffaf0180fc86edb13acfd4c8ff23969992990bdcdddbb30ab4a8d8f508fb93aeff03bc8dc8a702feb18fd5028abbabb15f000601cf01bd839128afe3d514edddf90af6b7a705e2a0c313000501cf0193d3a770eec325cfc123c0e716c9a70aa1a912000511fd01e301000601cf01c51ebf210cc106001a01cf01a60102000012060e2e1f02032c0102010e0104051400090fab010e9f02000cc72bbd0986159ec0a998a309d3d7b5d0ed078a95b8b2e1039bf2bcc5cf01f791bdf6c90181b9f5e2d73aebe489f923a788ecaf0be2adcee50ab9a7e7b308ffb9d3f903bde2cd9102ffe8c6d3028bbb94d756000601b701e1daf728c392d314f7decf0b000601b701849f02000601b7019a9171a4d525e1c723c0e716d4910aa69f11000501b701b501000601b701e31ebf210cc706001a01b7019e010200000e9d02000cc92bbf098615a1f1b1cdad09d59ca297c3078ba5e5ef8f039cb48bb2c101f7b8ed9ea70181cec5b4b93af593f4f723acd8dfe10be49dcacb0abafcec9d0980f18af703bea9cedf0380a5d8fd028be5e2b95b000501ae014cedf89928c9ccfd14fb89c10aa7e8f104fee9f114000601ae01b1df71b6db25e7c923c0e716d7df0aa7f1068ed103b7fb17000501ae013eed1ebf210cc907001a01ae019c010006089201cd2bc3098609d8a5fba4ef078dc6c0e7eb039db7a98ca501f887cbede30181f7e4d7fd3b87f3caf323b7f8c6c50be7fdc2970abea6f5f10983dff8f303bfb7d1fb03819ffdd1028cbafdfd4b000601ae0186b2dd28d6c1d11581dfa50b00050cad0180b5950300050cad0194e0fb71dae725f3cd23c0e716defb0aab95068ed103b98718000601ae01811ebf200ccd06001a01ae019701000601ae01d32bc9098609dcf4c0f8f10790f7c99cf5039efc95d2fb01f8fdd9e4fd0182b5d3cda33ba4838bed23c8e8a0db0bedcdb5c90ac3a684af0988869ded03c18cd6e50382d7b4cf028dbae7a34b000601ae01ab8ac328e9f0cf158bdffb0b8693e505eac6f90381d6ed0195a7e577fdf32685d323c0e716e9e527000701ae01bad902000601ae019f1ebf200cd306001a01ae018f01000601ae01d52bcb098609deb9adbfc7079287f6d9a3039fbde4bfed01f9a5898cdb0182caa39f853badb2f6eb23ceb8948d0befbdb1af0ac4fb89990989bdd4eb03c1d3d8b3038394c6f9028de5b5854b000601ae01b7a7e528f0aaf9158f8aed0b87f3b305ebbcff038293eb0195bfb377fdf3268bd523c0e716edb327000701ae01bb9f02000601ae01a91ebf200cd506001a01ae018d01000601ae01db2bd1098609e387f393c90795b8ff8ead03a182d186c301fa9b9783f50183889294ab3bc9c2b7e523dfa7eea30bf58da4e10ac9fa97d7098de3f9e503c3a8dd9d0384cbfdf7028ee59eab4b000501ae014ddbffcb2983d9f715998bc30b8d929d05ee9f910383cae50196869d77fdf3269ddb23c0e716f89d28000701ae01bcf102000601ae01c71ebf200cdb06001901ae010e850200050483010ce52bdb098609eae091f4f7079b8ae2bc9303a3cadba6fd01fbe083cacb0183efa0ad953bf8b1cedb23fbb7af9d0bfebd8fdf0ad2a3afe90994f98cdb03c68be5a30386fdd9c90290baa3954c000501ab014e9991f529a3fdc915a9e1fd0b95f0a305f2edaf0385fbdb0196fca377fdf326bbe523c0e7178aa30d8d2a0005089101bfcf02000506f5013ff91ebf200ce507001a01ac01f9010100000de302000cf92bef098607a6aea997df03a8daefe7f101fee9dcd7f70185bdbcdee93cd68ffcc724b3d6b1910c919ce5db0ae2f5e08d09a3a3b2c703cbd1f5af038be190ed0293e4ace94f000601a90193b6c929e4c4ed15cb8ef10ba7acaf05fc89eb038addc70198e8af77fdf326f7f923c0e717aeaf27000701a901c58b02000701a901dd1ebf1f0cf906001a01a901e201020000000cff2bf5098607a9dfb1cce903aa9fdcaec701ffdfeacf910185fbabd48f3cf29fbdc124c4c68ba70c96ecd98d0ae7f4eecb09a7c9d7c103cda6fa99038d98c7eb0294e4968f4c000601a901b88eaf29f7f3eb15d58fc70baccb9905feebfd038c94c10199af9977fdf32789ff23c0e717b99927000701a901c6dd02000601a90140fb1ebf1f0cff07001a01a901db01000601a901832bf9098607ac808cc5c503aba2fa88ab0280aec99ecd0186a4caf7d33d84ff93bd24cfe5f28b0c9accd0d90aeb9ef89f09aab8c5bd03ceb4fdb5038e92ecbf0295b9b1d345000601a901d0c8f32a84e8bf15dbe5ab0bb08ab50680d889038d8ebd0199deb577fdf327968323c0e717c0b527000701a901c7e902000701a9018f1ebf1f0d8306001a01a901d701000602f701852bfb098607ad90ba81f303abe4c8f59d0280d5f8c6ab0186b99ac9b53d8eaefebb24d5b5e5bd0c9cbcccbf0aecf3fd8909abeffcbb03cefbff83038ecffee90295e3ffb545000501cf014fdce6952a8ba2e915df909d0bb1ea830681ce8f038dcbbb0199f68377fdf3279c8523c0e717c4830d8d89078cfb03c8af01f7f30181ed41991ebf1f0d853e001a01ce01d50101000002020101020a0906300e010404011e1e060401021400000003041e12010523030401111f0c0b0101102e000a03d5010d9d2c9309860284aeb0a3930188b0d69ecd3dfeed82a32598f4ce950cb2fc9a870b80f0b78109bd8990a303d5d092ab0394addae10299e3a4cd3a0005019c0150efc5ad28a0bc8b080009019c01a096e5030006019c0191ab77fdf327e49d23c0e717efab0aece5068ed103b4bd17000b019c019d01001a019c01bb010006019c01a12c9709860284fd8ef2cf0188d9f5c2913e91ccd89f25a494b4f90cb6dc91d30b849ac0d509bff7fe9f03d6de95c70395a7ffb5029ab8c09139000601960187fff128acd2a7070009019601a1e289030006019601c0c777fdf327f0a1080007019601f089068ed103b5c10800090196011d0da103001a019601b70100050196010da32c9909860188eec593f33e9afcc39d25a9e4a8ab0cb8cc8db90b85efc5bf09c1afb59d03d7a597950395e591df029ae38df3019ad5a59f51949d9328b2ddb513d7d3ef0aa7e8f105a2c7db02e7f9d9019cd89577fdf327f6a323c0e715a6f10af1db068ed103b68301d5b96fe73b831ebf1c0da30be70a950983038101e701a5694d372321150f0b07050301130db50101019300390101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1511,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xed1023b0a02013018060b030201011615020201020a0d14050200000ec51e00050601c10100050601ad0100053801a90229071464152c061201070a050ea71000051d01a10201050302010127050415740302010130180112050e9f020300000e9d1e000506019901000506019101000506018f020100000e870700050601fb0100050601e30100050601dd0100050601d90100050601d70100051c01bd0234081f20040202360e01020101010e050200000db9020100000db702011f00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block42 (.nil))
      22 1811 0xf9902000bf32ae9098621c680ccfaa91490b3c7e2ff09938be6b8d106dae6c2cbd50386aecce89b01ea9bfaf1dd7ad7e4f8c337e28afccd21baecfdfb0b93ceffa909f3b49ccf08c3a1cecd03a6bc89c502ebe0c4ef01fdbdd2c3739c82cd48e08de326b480ef13ebd59b0ab2a6c505bea4d902eae7cd018cbac56baed923e4f323c0e715bcc509e1ab068ed103a0b90190000601e001bf1ebf220bf306001a01e001980102000019131b110404190a0b020102060b0514000507df01020105307b2d0e0a05070a030c0d00050101060aef010000000bfb2af10986149df7e9b7a709999f98d3a906dfa7f8bd8d0388b5889be301ebb9b890d57baaa3bfcb3887caa8c521d1accbc30b9b8eeec109fa88aff708c8ffaac503a8d88ffd02edd58e9701fee889cb73e9bec5499182eb26cdea9713f980e30ab9a4fd05c1fcf102ecdbc5018d98fd6bf6f123fcfb23c0e715cafd09e7f3068ed103a2d10189000501cb013be71ebf210bfb07001901cb010f8b0101000010141629070d0a010101150318190e15000804b301f902000c872afd098614b29e9bf5e309a2bca3fbad06e68a89a7a1038bbee1a98f01eda5d3ff897ca681aa9738bfe9aab921f38bffef0ba6aed5a50a8486ccf308d1cbf4b903ac8299d102f0c3fc930280e7dc9774ddd8b949dab2b726f4c893148d828f0ac3e2d105c7c1956c000601b301a6d16ce39524a18723c0e715e0d109f1df068ed103a5f517000601b301a31ebf210c8706001a01b301f80100050adc010c8d2b83098614bcb1b5958109a78ae9cfaf06e9bb91dcab038d83cdefe501ee9be1f6a37ce3f09fbd38dbf8ebb32283fbda850babfec8d70a8985dbb108d5f299b303add79ebb02f1fbb3910281e7c5bd51000501b30149ff8a9d2787f791149782e50ac981bb05caa3a714000501b3018eedbb6d99a724b38d23c0e715ebbb09f6d5068ed103a7c718000601b301c11ebf210c8d06001a01b301ef01010000000c912b87098614c393c5ff9509aa94c2dcdb06ebdbecd587038e86ebc9c901eeeac0c5df7d8d8fc38138eed8c1af228f9bc0e90bafdec0a30a8cafe58508d8e187af03aee5a1d702f2f5d7e50282bce18157000601ce0197c4e12794ebe5149dd8c90accc0d705cc8fb313000601ce019cd76dbdb324bf9123c0e715f2d709f9f9068ed103a8d317000601ce01d51ebf210c9106001a01ce01e901010000180504020a2403180f04052f011502021016000701dc010ee102000c972b8d098614cda6df9eb309aee388b0dd06ef8cf58a91038fcbd8909f01efe0cebcf97dcafeb8a7398ae882a922a08b9aff0bb5aeb3d50a91aef3c308dd87aca903b0baa6c102f4ad8ee30283bccaa755000601db01bc9cc727a89ae314a7d99f0ad1dfc105cef1c513000501db018fe3c16df3c524d19723c0e715fdc109feef068ed103aaa518000501db013cf31ebf210c9707001a01db01e001020000080a010301012d1b1821030b0a0c0301100000001e0810433202061101020a24000b01dd019f2b95098614daeb80f2db09b4f6bacbb506f3ceaafbc90391d293c3e701f0fe8bdbf17e9dbcffaf39b0a7aea122b6cae8c70bbceea2ed0a988386eb08e2e588a103b2d6acf902f6a1d88b0284e781af50000501dd014aed91cf27c2848b14b584e70ad8ddf905d2c9dd14000601dd01c1f96ebbdd24e99f23c0e7168bf90a85b7068ed103acbd17000601dd019b1ebf210c9f06001a01dd01d50101000068070403183002390b04080d0312000512014303100a182b030101060f0330010e0f000a04aa010ca32b99098614e1cd91dcef09b88093d8e106f5ef85f4a50392d5b19dcb01f1cceaabad7ec6dca2f339c387849d22c1eacfab0bc0ce9ab90a9bad90bf08e5d3f69d03b3e4b09502f79bfcdf0285bc9cf351000601ba0185cc9327cef8df14bbdacb0adc9d9505d4b5e913000501ba0190f1956edfe924f5a323c0e71693950a88db068ed103adc918000601ba01af1ebf210ca306001a01ba01cf01010000010700810ec502000cab2ba1098614ef91b3b19709be93c5f3b906fab0bbe5dd0394dbecd19301f2eaa7caa57f999ae9fb39e8c6b09522d8aa9cf30bc88e89d10aa281a3e708ebb1d29503b680b6cd02f990c6870286e6d3fb5e000601b601b6c19b27e8e28714c986930ae39bcd05d88e8113000601b601cfcd6fa881258dab23c0e716a1cd0a8fa3068ed103afe117000601b601d71ebf210cab06001a01b601c4010200000ebf02000caf2ba5098614f5f3c49bab09c19d9f80e506fcd196deb90395df8aaaf701f3b98699e17fc2ba8dbf39fba6869122e3ca83d70bcbee819d0aa5abadbb08eea0c09103b78eb9e902fa8aeadb0287bbefbf019ad5a59f4bcefbdf27f5d6db14cfdbf70ae6dae905d9fa8d02e7f9d90191fee96fcc8d2599af23c0e716a8e90a92c7068ed103b0ed01d5b96fe73deb1ebf210caf0be70a950983038101e701a5694d372321150f0b07050301130ebe010201b900290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1511,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xed1020c02032204211801120618090f010e050200000ec7020e03192304090f091817110701010e050ec52b00052701c10100050601ad0100053a01a902060b060f2a032102011911061502010210050ea71600051901a10204120d18081d04031c150d0608010e050e9f020300000e9f1a000506019901000506019101000506018f020100000e870700050601fb0100050601e50100050601dd0100050601d90100050601d70100052001bd020206102d0c1106010b0c011106010907080112050200000db9020100000db702012300430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block44 (.cons rankEight1155Head1301component_01Block43 (.cons rankEight1155Head1301component_01Block45 (.nil))))
      18 223 0xf9b020007019a011204022f1a1501010112041304030908060212130007019c0103260a2d01100317080216010c0d0016019b01250404031701181f0a0403180a04070b10011213000a0193010209290114040d0403010101131b03050804071300240193010f99020100000f8d026611010c0c1818160101181a0702010502021b000753010efb02090301018b0402011501030a050ef91200052101f10100050601eb020100000ee302061211433408040805080a050ee1020300000ed7023f0207180e0a180c08020101180b0a030e0703011405023400230101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1499,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2644 0xcbd2ba7098614f890dad99d09c29eef85d306fdb09e9ddf03968aa581f101f3d2fccdf77fd084a8e93a81bc92c722e7a48b910bcd8c83db0aa6b7d28d08f8a4c18303b7bd9baf02fdb6eb810287d7f6e952000601b601a4c8cd27f9f6ed14e788950af2f88b05dac7eb13000601b6018eaf70cab725c3bd239cdb16c28b0a9e8511000511e301d701000601b601b11ebf210cbd06001a01b601bd01000504a101b902000cc12bab098614feebfb88a109c5a5b7f88f06ffced3d88b03978cbda88501f4a18b98837ff8f9d5dd3a9488e19322f2b8baa50bd0e893b70aa9deaad108fb93aeff03b8ca8e9b02feb18fd50288acbbdd54000601b701bd83912886deb114edddf90af6b7a705dcb28713000501b70192bd9b70eec325cfc1239cdb16c9a70aa1a912000511ce01e301000601b701c51ebf210cc106001a01b701b8010200000eb102000cc72bb109861588f4ebcee709c9efa5a3e90782fca3efcd0398cfe1e1a301f596a187950180b6a9d98b3aaffbd78523839781830bd6b2ab810aaed8afb708ffb9d3f903ba9dbabd02ffe8c6d30289aba38b5b000601b401e1daf72899f9d714f7decf0afbd69105df91b11300050cab019383bd71a4d525e1c7239cdb16d4910aa69f12000501b401b501000601b401e31ebf210cc706001a01b401b001000602eb01c92bb30986158ca2bbe6a909cbb2c9dd8707848bbecce3039990edf4ad01f5bda8ac9b0180cae4afc53ab9a1feab2388e198cd0bd8a0b2ef0ab0abdbd90980f18af703bae3f3f30380a5d8fd0289d5c5c551000501b7014cedf89928a0adb914fb89c10afdb5df05e086bf02ffa5f701939af37783f725e7c9239cdb16d7df0aa7f1068ed103b7fb31000501b7013eed1ebf210cc907001a01b701ad01000505c801a902000ccd2bb709861592fddc95ad09ceb992cfc30786a9f4878f039a93869ac101f68bb6f6a70180f3d9dcb93acbeeccf72393f5c7e10bdbfcc2cb0ab3d2b49d0983dff8f303bbf0e6df03819ffdd1028aaa8ab955000601ae0186b2dd28ad94fd1581dfa50b80f4fb05e1f0db03809ff30193c9df7783f725f3cd239cdb16defb0aab95068ed103b98730000601ae01811ebf210ccd06001a01ae01a801000602e301d32bbd098609d382fffb9d0789d7c49ed1039bd6aad3df01f780cce5b90181b189dfe73ae7e1c2e923a4d48ebf0be1c6da950ab8ccb9830988869ded03bdc493810382d7b4cf028ba8f1e74b000601b501ab8ac328c0b0a3158bdffb0b8693e505e4d0850381d6ed019490817783f72685d3239cdb16e9e527000701b501bad902000601b5019f1ebf200cd306001a01b501a10100080dcb010e9f02000cd52bbf098609d4c6a4b4bb078ae6defbe7039c97b6e6e901f7a7d48abf0181c5c4b6a13af187ea8f23aa9ea6890be3b4e2830aba9fe5a50989bdd4eb03be8accb7038394c6f9028bd394a150000601ae01b7a7e528c6e485158f8aed0b87f3b305e5c593038293eb0194a7b77783f7268bd5239cdb16edb327000701ae01bb9f02000601ae01a91ebf200cd506001a01ae019e01000602e001db2bc5098609d99091e095078e94af93a9039ddadba08701f89ce9f9d1018282f4b9cf3b8cfae08123bafcece70be8fef9cd0abf99ea8b098de3f9e503bfddf8d90384cbfdf7028cd1fbcf4b000501b1014ddbffcb28d9ffab15998bc30b8d929d05e8a4bd0383cae50194edd97783f7269ddb239cdb16f89d0d8d2a0005099b01bcf102000507fa013fc71ebf200cdb07001a01b20197010100000e8b02000ce52bcf098609e0e0c7feab0793e0b4e59703a0a097ffb901f9e08eb2ef0182e999e9f13bbbbaa4bf23d6efe2d90bf2a5a0f30ac7bac7b50994f98cdb03c2be97e70386fdd9c9028ea5a7f155000501a9014e9991f528fa829515a9e1fd0b95f0a305ecee830385fbdb0195e2e77783f726bbe5239cdb178aa328000701a901bfcf02000601a9013ff91ebf200ce507001901a9010e8a02000502d5010cf92be30986079ef8c088f303a5ab91be9d01fce6d7a5ab0184b5e4cab53c98b9adbb248ed5cebd0c84f1efbf0ad7fc828909a3a3b2c703c7fed683038be190ed0291cc80b546000601ac0193b6c929ba87e915cb8ef10ba7acaf05f6818f038addc70197cd837783f726f7f9239cdb17aeaf27000701ac01c58b02000701ac01dd1ebf1f0cf906001a01ac01f3010100000ded02000cff2be9098607a2a690a0b503a6eeb5f7bb01fddbed94bd0184f394cde33cb4aca3ad249fb4959b0c8abc87890adcf686ef09a7c9d7c103c9d282a5038d98c7eb0292cae7e34f000601a901b88eaf29cda38f15d58fc70baccb9905f8e0b9038c94c1019893a57783f72789ff239cdb17b99927000701a901c6dd02000601a90140fb1ebf1f0cff07001a01a901ec01000507fb010d832bed098607a4c4c5dae103a7f0ce9dcf01fea9fbdec901859c89fad73cc6f8f1f924aac8c4af0c8e9896e50ae09cdfb309aab8c5bd03cadef591038e92ecbf02939facd746000601a901d0c8f327a986b107000901a90195edbb03000601a901c2917783f7279683239cdb17c0b50e000701a901c7e902000701a9018f1ebf1f0d8306001a01a901e701000601a901852bef098607a5d3e0b7f703a8b1dab0d901fed18383cf0185b0c4d1913cd09f999f24b092dbf90c90869ed30ae1f08bd509abeffcbb03cba5aec7038ecffee90293c9cf910199b888b34fdce69527af8ba752000901a20196d38d03000501a20198d9c77783f7279c85239cdb17c4830f000705a901c8af02000605a90141991ebf1f0d8507001a01a101e501000601a1019d2c87098603aebeec95d10282a5dac0970187a684dec93dbfeaf0e724f38cf6f10ca6aefcfb0af5d89eed09bd8990a303d1f2dfcf0394addae101f2ced0877f8882e747cdaecb27f7c6af4b000901a101a096e503000501a1019af2cf77acd727e49d239cdb17efab0aece5068ed103b4bd18000b01a1019d01001a01a101cb01010000000da12c8b098603afc184bbe50282f3e98aa30187cefa8bbd3dd2b7bfb324fea1a6850caa8b8cd70af8fef7b109bff7fe9f03d2ffd2bb0395a7ffb501f397ffd37faeb9b34a000501cd0183d09b03000901cd01a1e28903000601cd01a1bb77d0e327f0a108000701cd01f089068ed103b5c108000901cd011e0da103001a01cd01c70101000015030902011d01062414013f05030104100000000511141e1811030201010a0e11020506060b0101142e000a02bc010da32c8d098602839af0afa90187e3b4e1f73ddbdde6d92583ebbdcf0cabf994c50afad2a3d309c1afb59d03d3c68bf10395e591df01f3bcd7b97fc1d4d947cdaecb2889d59113c3d2c30a9dab9d05a2c7db02e58be5019bb8f177e2e927f6a3239cdb15919d0af1db068ed103b68301d5b96fe73ac71ebf1d0da37b001a019a01c501010000010700810dbb02000dad2c9709860188c9da92993e8a9dab97259fdeb3c10cb59fbbeb0b82f380fd09c8c4c89303d6a6aaff02e682e8f701c9c7a4db61d29ccf3392d89119d3c5eb0db7f9f506c19bc103d589fd019cadff0187dab15bdbbf2894ad188c9b0d8d890785df03d3a701f5f70180e942e123911b0dad0bdb0a950983038101e701a5694d372321150f0b07050301130dba0102019d003d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1499,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xed902661101040c1f181819180e0b0c050ed71300055301d30213020402192c0413020102230607110810050200000ebf1900050601b90100050601b30100050601af0100050601ab0100050601a30100051d01a1020a13010810304004010101020c050e9f020300000e99020100000e8d1e00050601f50100050601ed0100050601e90100050601e70100050601cd0100050601c9020100000dc70208070203010219181c142b020f070202010112050200000dbd02091810040418120102020127090c04010501010114050dbb02033c00430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block47 (.nil))
      27 1972 0xfc102000be72ad109862182aba4d4e113e7e6e2e6870980d1cfe8c906cda2a0f7ad03809b9acdc301e6c3c394f578e0a9a3ab36f1ccf8e520f7ae95a30afd8fb1e109dfb7e2d708bad584d9039fe7f69d02e8f1d6f301f9beadab71b3cee54896de9725e6c4f713d7d3ef0aa7e8f105b39c9173000501bb018a9f9d6ac2b523c0e7239cdb15a6f109d7bf068ed1039d9518000601bb01831ebf220be706001a01bb01c001000504d701ad02000bf32add098621a3f3c6bff513fbf8c3f3930989e5aabffd06d3fdc1a6b10383a1e3bfff01e8adeef39979db89aa8737a9b2e4c92198eba2df0b88a3e0f509e9abeca308c3a1cecd03a38ecee102ebe0c4ef01fbbbfc8772a6f2c948e08de3268cfbc313ebd59b0ab2a6c505b8dae572000501e2018babe16baed923e4f3239cdb15bcc509e1ab068ed103a0b918000601e201bf1ebf220bf306001a01e201ac0102000019220c060d16041d1305020a0a1200070688010d07012a0a2c19030f1507060c000b0ca4010bfb2ae5098621baa3dd87ad1489af84d19b098ff2bca4f506d8baac9b890385a6948ca701e9ca8c87b17aacf483ef37cecc81e121af9481870b8fdc80ad09eff99dab08c8ffaac503a5a8b4b902edd58e9701fce585ef72f3dfe1499182eb26a6cacb13f980e30ab9a4fd05bcaf9d6f000501ba018c89b96bf6f123fcfb239cdb15cafd09e7f3068ed103a2d118000501ba013be71ebf220bfb07001a01ba019f01010000010700810f8d02000c872af10986149dc0e5dea709998696fca906df95ccca8d0388acdcfee301ebb4b7e5d57ba7d48acb3886b1edc521d0d18ec30b9af0afc109f9eda6f708d1cbf4b903a8cf8cfd02f0c3fc9301fee2d4cb5e000601b601dab2b726cd8197148d828f0ac3e2d105c1edf113000601b60195fd6ce39524a187239cdb15e0d109f1df068ed103a5f517000601b601a31ebf210c8706001a01b6018c010200000f8302000c8d2af7098614a7c9d6a4ed099dd084a88306e2c39ce1cf0389f081b88101eca9cdd4e77be5848df938a2a4e3b721e1afd5a10ba0bac78b09fee7abdd08d5f299b303aaa2b99f02f1fbb39101ffe1bbf95a000501b60149ff8a9d26e09cbd149782e50ac981bb05c4cd9b14000501b6018ddc9f6d99a724b38d239cdb15ebbb09f6d5068ed103a7c718000601b601c11ebf210c8d06001901b6010f82010200000efd02000c912afb098614aea4f6d3f109a0d6cd9abf06e4e1d29bfb038af299de9501ecf7dc9ef37c8df9baed38b4f1b28321ecc484b50ba496d6e70a828e84a108d8e187af03abafac8b02f2f5d7e50280b680ed5b000601e70197c4e126ed8481149dd8c90accc0d705c6b7b713000601e7018b8b6dbdb324bf91239cdb15f2d709f9f9068ed103a8d317000601e701d51ebf210c9106001a01e701fc010200001401030f2106121601310d0504010114000504d001240403051818181003052b02010101050707010201021617000b069201972b81098614b8ade79ab709a5a0bac69906e88fa2b3bd038cb5be97b301edecf28e857ccba9be9b38d0e4a7f521fda2cb930ba9e0eeb10a8788898708dd87aca903ad82d8ad02f4ad8ee30281b4e89b50000601b301bc9cc727809fa714a7d99f0ad1dfc105c996e113000501b3018ed1ad6df3c524d197239cdb15fdc109feef068ed103aaa518000501b3013cf31ebf210c9707001a01b301f30100050692010c9f2b89098614c5e4a7f8bf09abadccab9106eccc8da895038eb9eee3db01ef898fa29d7d9d94988338f5fdc58d2293cba9bb0bb1998de90a8dd5ba8f08e2e588a103af9cbe8502f6a1d88b0282ddf28351000501b6014aed91cf2799eeaf14b584e70ad8ddf905cceb9914000601b601af856ebbdd24e99f239cdb168bf90a85b7068ed103acbd17000601b6019b1ebf210c9f06001a01b601e7010100000ee302000ca32b8d098614ccbfc8a7c309aeb4959dcd06eeeac2e2c1038fbc8789ef01efd79deca97dc689c4f73988ca93d9229edfd8cf0bb4f59dc50a90fc92d308e5d3f69d03b0a9b0f102f79bfcdf0283b2b6f75a000601ce0185cc9327a6d5f314bbdacb0adc9d9505ced5b513000501ce018fddf16edfe924f5a3239cdb1693950a88db068ed103adc918000601ce01af1ebf210ca306001a01ce01e20102000016010101011821031f052b02140403011016000701dc010ed702000cab2b95098614d9f68985cb09b4c1a782c506f3a7add7990391c0b7d69701f0f3bb80c17e97f49edf39ade3b0f122b588b6f70bbcadbcfd0a97c9c3db08ebb1d29503b2c396c902f990c6870284dbc0df55000601db01b6c19b27c0a4fb14c986930ae39bcd05d2a9ed13000601db01bbc96fa881258dab239cdb16a1cd0a8fa3068ed103afe117000601db01d71ebf210cab06001a01db01d601020000034a0f040203150c0a03010d0b020e00000017070620182823010a020c0d0c24000a01ba010caf2b99098614e0d1a9b4cf09b7c7eff58106f5c5e391c50392c2cffcab01f1c1c9cacd7ec0e9cbd339c0afffbd22c09ce68b0bc089ccd90a9af09c9f08eea0c09103b3d089b502fa8aeadb0285b085d30199b888b34bcefbdf27cd8cbf14cfdbf70ae6dae905d4948902e58be50190eab56fcc8d2599af239cdb16a8e90a92c7068ed103b0ed01d5b96fe73deb1ebf210caf0bdb0a950983038101e701a5694d372321150f0b07050301130ed1010101b0002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1499,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xed9023d010306083e0311062e010101100402010212050ed71900055b01d30202010108100710187204031817010508080412050200000ebf1b00050601bb0100050601b30100050601af0100050601ab0100050601a30100052301a10207040501010a0e151b581e0101180e08190212050e9f020300000e99020100000e8d2400050601f50100050601ef0100050601e90100050601e70100050601cd0100050601c9020100000dc7021d071d0c100105011819051201010e050200000dbd020d0202044701030d040501190b0c011910050dbb02033400430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block49 (.cons rankEight1155Head1301component_01Block48 (.nil)))
      21 104 0xfc30200050601af0100052401a1021f020a28011809060204020118080d050a080201010116050200000f8d020100000f852500050601ff0100052001f502170212051c180f02020202011518030d090312050200000ee9020100000ee302012300290101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1493,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 1703 0x513131a780218260b010a000000773429010101190f06010204080d0e1d000b01e701db2bbf098609d494a186bb078ac28795e7039c86e0ace901f79dd3b4bf0181c0a5cca13aeed6f48f23a8e7ac890be2f7e4830ab9e9d3a5098de3f9e503bdf8c6b70384cbfdf7028bc8aaa14b000501e7014ddbffcb28c5928515998bc30b8d929d05e5a7930383cae50194a1b776c6f9269ddb238ad516f89d28000701e701bcf102000701e701c71ebf200cdb06001a01e7019f01010000120302020202110804142610000607cd012f010c0703010218000000080b040106114502010f0a130515010101011d000c01db01e52bc9098609dbe0e3838507908b9df9d9039ecaf6abd701f8e093e7810182a696c89f3b9cfecfb123c4cbfcb70bec99a9bd0ac286939b0994f98cdb03c0d7b1890386fdd9c9028d9aea9f4b000501db014e9991f528e584bb15a9e1fd0b95f0a305e9eead0385fbdb0195968976c6f926bbe5238ad5178aa328000701db01bfcf02000601db013ff91ebf200ce507001901db010e9301010000105a12020c24020f030103010c000000130102050e0a30100302020a0e17010d070628000b05ec010cf92bdd098609eaf9e6fc99079b9dcbc1bd03a3d3a2a9b301fbe594cc850183f1f8c09b3bf9ce85f523fc959d930bfedcb4b10ad2bf938709a3a3b2c703c69586ad038be190ed0290bfea9b4c000601ac0193b6c926f6eacd07000901ac0191f1a103000501ac0196ffad76c6f926f7f9238ad517aeaf0f000701ac01c58b02000701ac01dd1ebf200cf906001a01ac01fb01000508d001f502000cff2be30986079ec9bfca9b03a595e2dbf501fcd9eeb7930184af898acd3c95b2d6a3248ceb9a950c84a3de870ad7b6d38109a7c9d7c103c7e7c6ab038d98c7eb0291be90cd49000601b001b88eaf2788f08b07000901b00194a29703000601b001c5ab76c6f92789ff238ad517b9990e000701b001c6dd02000601b00140fb1ebf1f0cff07001a01b001f401020000010700810df102000d832be7098607a0e6e2a5af03a697b8a8a101fda7d4fec70184d7e9bc993ca7f5e1972497f9edc10c87fdf9eb0adadbd2fd09aab8c5bd03c8f3f0ff038e92ecbf029292aa9953000601a901d0c8f32794f3df07000901a90195edbb03000501a90197f3ff76c6f9279683238ad517c0b50f000701a901c7e902000701a9018f1ebf1f0d8306001a01a901f00100050790010d852be9098607a1f5b3d2f903a6d8a38eb701fdcec8a2a10184ec99d4ff3cb197a6d1249dc197970c89eb87dd0adcae92fb09abeffcbb03c9ba86a9038ecffee90292bcb6ff0198e9b9fd4fdce695279af5c953000901da0196d38d03000501da01988ba976c6f9279c85238ad517c4830f000702fb01c8af02000602fb0141991ebf1f0d8507001a01d901ed01010000040b04010102190c0c12110a020118180e0102020101030118000000030203181813051003051813030e0a0101011234000b02f1019d2c81098603ace2a4d8bf0281a1afced90186e0dbfec73da0a9e88924e0998b9f0ca088aeb50af08c92e309bd8990a303d08486a10394addae101f2ced0877ec6f68943000501a101e38bc103000901a101a096e503000601a101a3a177acd727e49d238ad517efab0aece5068ed103b4bd01d5b96fe73aa91ebf1e0d9d23001a01a201d301010000000da12c85098603ade3faa4eb0281ef96968d018789bcb0933db2ecf2fd24eba7decb0ca3e2ca990af3b192df09bff7fe9f03d190b0f50395a7ffb501f397ffd37eed98fd4a000501d001ef8f9503000901d001a1e28903000601d001d1f577d0e327f0a1238ad517f6c70e000801d0018301000701d001a522ff1e0da106001a01d001cf010100003203180f060321090501090108030301100000000c0a04250c0b0d1203020d240e020306102a000a02c5010da32c87098603aea4e58b8102829689b9e701879decc8f93dbc8eb8b724f0ef88a10ca5cfd88b0af583d2dd09c1afb59d03d1d6c69f0395e591df01f3bcd7b97f80aab747a8d6e527f590ff13b9d1ed0a988cb305a2c7db02e3d4eb019ae99f77e2e927f6a3238ad517fa956c0007019c01d0c9020007019c01af22ff1e0da306001a019c01cd010100000dc302000dad2c9109860283d8c9eca9018883ddc4f73deab693d9258cd3d8cf0caef19dc50afda092d309c8c4c89303d4b5b0f102e4cbb1f901c8e082d561a099a132f8bdff19c6b3c50db188db06bdf0cf03d399d3019bddf10187dab15bdbbf2894ad188c9b0d8d8907829103d3a701f4f90180a742e122ff1c0dad0bd50a950983038101e701a5694d372321150f0b07050301130dc20102019f00250101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1493,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block52 (.nil))
      31 2406 0x3010301010a0e161565080f3a0d0102101100070ec8010f8d02000c8d2af10986149d95e6ece30998f2d1d4ad06df87a2a4a10388a69b9c8f01ebb0c3c4897ba5ce85973885badfb921d089d2ef0b9ad8c6a509f9d893f308d5f299b303a8c886d102f1fbb39101fedeb79755000501b60149ff8a9d26ccaf93149782e50ac981bb05c1e29514000601b60193d16d99a724b38d238ad515ebbb09f6d5068ed103a7c717000601b601c11ebf210c8d06001a01b6018c010200000f8702000c912af5098614a3edcefe9f099bf7d2b9b106e1a4c4ffb50389a7f0e8bb01ebfeaa8bbd7bceaeb6e33897fdeaad21db98a69b0b9eb2e28909fcfd93ef08d8e187af03a9d4b1a502f2f5d7e501ffb2d0e35a000601b30197c4e126d9908f149dd8c90accc0d705c3cbb913000501b3018dc2a56dbdb324bf91238ad515f2d709f9f9068ed103a8d318000601b301d51ebf210c9106001901b3010f86020006079101972afb098614adf1ab98b909a0bf93d0f706e4d0b98893038aeab19afd01ecf383f6cb7c8bbf819538b3e2badb21ebeea39d0ba3fa8bdf0a81f4d3e908dd87aca903aba6f1a302f4ad8ee30280b0f79550000601b701bc9cc726eca1c914a7d99f0ad1dfc105c6a9af13000601b70188a36df3c524d197238ad515fdc109feef068ed103aaa517000501b7013cf31ebf210c9707001a01b701fd01000a01b7019f2b83098614bba0fbbbb109a6c9959aff06e98afebebb038ceddcb3d501ee8ed185b37cdcffe4ad38d8e8d0c322828bc9f50babaec3a70a88bed3e108e2e588a103adbfc6cb02f6a1d88b0281d9aaad50000501b7014aed91cf2785e3c114b584e70ad8ddf905c9fbf714000501b7018ee5cb6ebbdd24e99f238ad5168bf90a85b7068ed103acbd18000601b7019b1ebf210c9f06001a01b701f101000801b701000ca32b87098614c1f8e3cced09a9ce96808306eba8a199cf038defb2808101eedcb7cce77d85e095f938ebabdbb7228d9a9da10baf88df8b0a8be3d3dd08e5d3f69d03aecbf19f02f79bfcdf0282adc3f952000601ba0185cc932792c4bd14bbdacb0adc9d9505cbe59b13000601ba01949f6edfe924f5a3238ad51693950a88db068ed103adc917000601ba01af1ebf210ca306001a01ba01eb01010000010700810ee102000cab2b8f098614cfa8b3efe509afd897ca8b06efe2e6cff7038ff2dd98d901eff884dbcf7dd7a0f9913990b1f19f22a3b7c3f90bb6bd96d30a92add3d508ebb1d29503b0e4c6c702f990c6870283d5f7915e000601b601b6c19b27ac86b514c986930ae39bcd05cfb7e313000501b6018ff1c76fa881258dab238ad516a1cd0a8fa3068ed103afe118000601b601d71ebf210cab06001a01b601e0010200000edb02000caf2b93098614d6809c81a109b2dd98af8f06f28089ab8b0390f4b2e58501f0c5eba3837e8081aadd39a2f4fc9322aec697a50bba97b2b70a95d2d3d108eea0c09103b1f0f19b02fa8aeadb0284aa90dd5a000501b3014bcefbdf27b8e7b114cfdbf70ae6dae905d1a18714000501b30190a09b6fcc8d2599af238ad516a8e90a92c7068ed103b0ed18000501b3013deb1ebf210caf07001a01b301da01020000000cbd2ba1098614edb3c8beb309bdaedb90dd06f9e6c2ea910394ba9eb09f01f2d6929cf97f8ed2d8a739e3dfe2a922d5b9baff0bc79393d50aa19493c308f8a4c18303b5dc86c102fdb6eb810286d0eaa757000601b301a4c8cd27e5bae314e788950af2f88b05d7d1c502e3d4eb0191c3c170cab725c3bd238ad516c28b0a9e85068ed103b4d730000601b301b11ebf210cbd06001a01b301c701000601b301c12ba5098614f48bb0cfef09c0b3dbf5e106fc83e5c5a50395bbf3fccb01f3a3f8e4ad7fb7b389f339f6a2ed9d22e0c88eab0bcaedafb90aa4b993bf08fb93aeff03b6e8b19502feb18fd50287a583f350000601b301bd839127f29bdf14edddf90af6b7a705d9bae902fdb1ff0191f29576c6f925cfc1238ad516c9a70aa1a9068ed103b5e330000601b301c51ebf210cc106001a01b301c1010006039b01c72bab098614fe8f8cea8909c4fb9d8da706ffafd9ce830396feb4af8d01f498d2cfbb7ff4c3d4a53a9287bdcb22f19e8bad0bd0b4d98f0aa9b0d3b908ffb9d3f903b8baf19302ffe8c6d30288a3aaa550000601e801e1daf72885ad9914f7decf0afbd69105dc98df02fee8f90192b89376c6f925e1c7238ad516d4910aa69f2a000501e801b501000601e801e31ebf210cc706001a01e801b90101000003030103011917090f0154220131120302021200000015020b1907062a03010131030f2800060101011402000b04d101c92bad09861581bb80f2e709c6bdddbfe90780beaafbcd0397bf9f95a301f4bfc5f395018088f3ed8b3a9ba9838522f6e5b5830bd2a1e7810aab8393b70980f18af703b98186bd0380a5d8fd0288cdb78b51000501b4014cedf899288bddd714fb89c10afdb5df05dd8db102ffa5f70192cfbd76c6f925e7c9238ad516d7df0aa7f1068ed103b7fb31000501b4013eed1ebf210cc907001a01b401b701000504d1010ccd2bb10986158892e984a309c9c2dea4ed0782dbcdd6e10398c0f4e1cf01f58dacbac90180b1d49ed73aadec8df92381f488af0bd5fc82e50aaea893b30983dff8f303ba8db19103819ffdd10289a1d0d752000601b70186b2dd2898bed31581dfa50b80f4fb05def6d503809ff30192fe9176c6f925f3cd238ad516defb0aab95068ed103b98730000601b701811ebf210ccd06001a01b701b1010100000eab02000cd32bb70986159296c59ebd09ce8a9fbcb3078687c1dfbf039a83b5949101f68286a5d70180eee4e9893ac9d0dea72392ca85b10bdbc3acbb0ab39fd3ad0988869ded03bbdff18f0382d7b4cf028a9ff7895b000601e601ab8ac328abd08d158bdffb0b8693e505e1d4cb0381d6ed0193c48f76c6f92685d3238ad516e9e527000701e601bad902000601e6019f1ebf210cd306001a01e601aa01020000100b0402010101111e10091101030101190c071a030116000000110e110c064001011818031002040e2e000a01bb010cd52bb909861595c2b9a79b09cfccdfeef5078796938d89039ac49ffaa701f6a8f9c9b10181839581ef3ad2f2a3e1239891af870bddb0baad0ab4f293ab0989bdd4eb03bca686b9038394c6f9028aca83ef0198e9b9fd4db7a7e528b280cb158f8aed0b87f3b305e2c99d038293eb0193dbb976c6f9268bd5238ad516edb30d8d89068ed103bb9f01d5b96fe73fa91ebf210cd50bd50a950983038101e701a5694d372321150f0b07050301130ea7010101b100350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1493,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 237 0xee10200050601dd0100050601c90100050601c30100050601bb0100051c01b9020804021603430201010a0b1b01190e1100052601b30100050601ab020100000ea902150201010118452c02020101060709010102121b00051801a10211095d01010117010a0704090704070112000572010e95021918080c0457020b0103040b01011100061601fd021b0510041818150101131e0d0a0f00072801f70100050601f10100050601ef0100051c01d502170d180f0929031c1d06010506020e1100051e01d1020100000dcf020501022a0c01185e13040318090e180210050200000dc502012100430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1493,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 278 0xee30211260802182a1318090101010c050ee1020300000edd1900050601c90100050601c30100050601bb0100051a01b9020401323029372d01190118490c0f00052401b30100050601ad020100000ea90219010401095601171306010904040404101900051a01a1020c050407281b050d040601250b090d01011300060189010e9502070612121e181818080107090c1000051c01fd0219040316221004090401010201013a0403010602141700053901f70100051b01f30236551d070904020101010a050df1020300000def1600051e01d5020501010c0c062a100104023107020709101300052001d1020100000dcf02012a0718130301011810070109080202030112050200000dc502012300430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block53 (.cons rankEight1155Head1301component_01Block54 (.nil)))
      23 1005 0xfe30219060903240f02040201300a02050401010212050fe11900053701cd0100050601b90100050601ab0202000606ed010100000f8f02080201010202011817011166311304011106010114050f8d020300000f892400050601ff0100050601f3020100000eed020109001401011807d20112050202010101093f0b04041b1a0f04020201011415000707a5010fe102000bdb2abf098620cffef1f48313c9cc9192b508f2f487e5bb06c399b0b0e702fbd1ada1e901e3e481c7bf77a89999a1369df4978f20c592c1890aecb0eb8309d0c9d4a508b288bae5039aedf1b702e682e8f701f6c1f7a17086d98f47cdaecb25acf38513c3d2c30a9dab9d05aafe9373000501bc0188ccb769d691239cdb238ad515919d09cdd3068ed10399f118000501bc013ac71ebf220bdb07001a01bc01e00102000001070081000be72acb098620f1b5facbaf13ddd3c9c6e908fc838a94c706c9f198c2a302fed6ae86ed01e5cdb59ddb78a2baae8536d5bdb7eb20e6bebb8d0af7bfbeaf09dab8d49908bad584d9039e92f1b302e8f1d6f301f8bec48570f9c1eb4896de9725d395f913d7d3ef0aa7e8f105b0b9ff79000501bb0189d8b36ac2b523c0e7238ad515a6f109d7bf068ed1039d9518000601bb01831ebf220be706001a01bb01cb01000502f301b702000bf32ad709862192ed83a2db13f1db81fb9d0985928cc3d306d0c980d3df0381dbaeebf101e7b6e8f3f7799cdbc2e9378d86d8c72187eab5910b82ce91db09e4a7d48d08c3a1cecd03a1b7f1af02ebe0c4ef01fabb90e971ecaac748e08de325f9b8ed13ebd59b0ab2a6c505b5f5eb72000501b8018ae4af6baed923e4f3238ad515bcc509e1ab068ed103a0b918000601b801bf1ebf220bf306001a01b801b601000502ee010bfb2adf098621a991deb2a313ff8ad29e95098b9c8e8ddb06d583c68a870383deda84c901e8d2b682df79ee9ca68137b28ceeaf219e87dbe90b8a82c9a309eaf1d48508c8ffaac503a3d0c6d702edd58e9701fbe3c48172b8f0af499182eb2692fae513f980e30ab9a4fd05b9c8b36f000501b6018bc1d76bf6f123fcfb238ad515cafd09e7f3068ed103a2d118000501b6013be71ebf220bfb07001a01b601a9010100000f9702000c872aeb09861493928ad2c90994ab90bce706dbdbae9bc30386e3dae9cd01eabbe9d8fb7ae8bdbae537e9d68f8b21bfb3d5ed0b95919ccf09f4e0d3f908d1cbf4b903a6f5c6d302f0c3fc9301fde090e50198e9b9fd49dab2b726b99dd9148d828f0ac3e2d105bf849f02e3d4eb018ccdd36ce39524a187238ad515e0d109f1df068ed103a5f501d5b96fe73ca31ebf210c870bd50a950983038101e701a5694d372321150f0b07050301130f96010201b900170101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block46 (.cons rankEight1155Head1301component_01Block41 (.cons rankEight1155Head1301component_01Block40 (.cons rankEight1155Head1301component_01Block39 (.cons rankEight1155Head1301component_01Block51 (.cons rankEight1155Head1301component_01Block50 (.nil)))))))
      23 214 0xfc30200050601af020100000fa10211080318141c15120207110709100e050200000f8f02010610380d090108110f090f0502010210050f8d020300000f853800050601ff0100051e01f50225041d0218181810080e03040309030d10050200000eeb1900054d01e5020100000500280183010efb02150a100207161a2e021e0b0502010e050ef91500052701e70100050601df020100000ed9021d1b181f08040222090701051001020110050ed71c00051701d10215090218110f2302191703190c050ecf020300000ec502011a00270101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1489,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2404 0xcc72ba7098614f6f5f8a6f509c1d8c2a8fb06fcfcd2e2a70395f2ebb8a901f3c4f3d4ff7fc8d4fbe139fe8faccf22e5a2e7c90bccb6a2c30aa5ebc0e508ffb9d3f903b7a3eaf702ffe8c6d30287c8d9e152000601b301e1daf727f7cfc514f7decf0afbd69105da9dd302fee8f9019285f7769ea525e1c722fed116d4910aa69f2a000501b301b501000601b301e31ebf210cc706001a01b301bf01000607ae01c92ba9098614faa0d9d0bb09c39ac081d506fe8af39ae90396b3c080c701f3ebd9cd917fdcfe968f3a87addbc122eae89da70bcea2df8d0aa7bdb8cb0980f18af703b7e9e8990380a5d8fd0287f2d88f50000501de014cedf89927fdfdeb14fb89c10afdb5df05db91fd02ffa5f701929d99769ea525e7c922fed116d7df0aa7f1068ed103b7fb31000501de013eed1ebf210cc907001a01de01bd0101000018081c051e1405181d06020c0c00000033030b080b250401181a0806020105011026000a0ce1010ccd2bad09861580f69ca3c709c69ebbb3890780a7b48bed0397b4e9918301f4b9a5bdb5018085d0caeb3a99eab9a522f5f388e30bd1fbd8a10aaae1a8970983dff8f303b8f5e2dd03819ffdd10288c6d4eb52000601b70186b2dd288adab71581dfa50b80f4fb05dcfad113000506f90192cbdd769ea525f3cd22fed116defb0aab95068ed103b98701d5b96fe73f811ebf210ccd24001a01b701b7010100000eb102000cd32bb30986158af6c0a09909cae4b4bd970783d295b5b30398f6e6e9dd01f5add7a5eb0180c2cc99f53ab5c5c5fb2386c3a9fd0bd7c18dff0aafd78fc90988869ded03bac7dac30382d7b4cf0289c4cff55b000601b401ab8ac3289de5a9158bdffb0b8693e505dfd7cf0381d6ed019391c3769ea52685d322fed116e9e527000701b401bad902000601b4019f1ebf210cd306001a01b401b001000506f7010cd52bb50986158ea1a1c9df09cca6b295f10784e0b5edf50399b7bbb1fb01f5d4bd9dfd0180d6f5b4a33abee3f4ed238c88dfdb0bd9adcac90ab1a987af0989bdd4eb03bb8dd7e5038394c6f90289eecea352000601b201b7a7e528a493cf158f8aed0b87f3b305e0cbf9038293eb0193a8e5769ea5268bd522fed116edb327000701b201bb9f02000601b201a91ebf210cd506001a01b201ad010008048e01000cdb2bbb098609d0ecab9fff07888b9797bb039af9b98ad501f6c8ef86b3018193f183ad3adabf81c3239cd980f50bdef380a70ab69eeee1098de3f9e503bcdfcfcb0384cbfdf7028aecc9ad4d000501ae014ddbffcb28b79ec115998bc30b8d929d05e3a8f70383cae50193eecb769ea5269ddb22fed116f89d28000701ae01bcf102000601ae01c71ebf200cdb06001a01ae01a501000601ae01e52bc5098609d8b69fdbc1078dd2b9b285039dbcdff3eb01f88aecdf8d0181f9bf87933b88d6ebfd23b8b48dcb0be891af990abeb8c5df0994f98cdb03bfbdc1f50386fdd9c9028cbec1934b000501ae014e9991f528d785ff15a9e1fd0b95f0a305e7eec90385fbdb0194e2f5769ea526bbe522fed1178aa328000701ae01bfcf02000501ae013ff91ebf200ce507001a01ae0199010005048b010cf92bd9098609e7ca88d2c50798e0fde79903a2c3adc69701fb8ee890c10183c4db8edf3be586c0f123efeaa6f70bface8cfd0aceebf3db09a3a3b2c703c4f9a6c9038be190ed028fe2b0df4c000601b50193b6c926e9bde907000901b50191f1a103000501b50196cbc9769ea526f7f922fed117aeaf0f000701b501c58b02000601b501dd1ebf200cf906001901b5010e81010104000706f901fb02000cff2bdf098609ec9081dcd3079c8bdf90df03a485ab9ef101fc8399f8f7018481d6dde93c80e1cdc72480bac8910c8093c2db0ad3e1db8d09a7c9d7c103c6cb9eaf038d98c7eb0290e0abe94f000601a801b88eaf26fbbd8f07000901a80194a29703000601a80191af769ea52789ff22fed117b9990e000701a801c6dd02000501a80140fb1ebf200cff07001a01a801fa01020000000d832be30986079ea8a081e303a586d4afad01fcd0e5e99b0184aaa992c53c939eabab248bc5b3cd0c83ecbbef0ad785cad909aab8c5bd03c7d798f3038e92ecbf0291b4a8c50198b585d94fd0c8f32787bcd359000901a70195edbb03000601a701bff3769ea527968322fed117c0b50e000701a701c7e902000601a7018f1ebf1f0d8306001a01a701f501010000000d852be50986079fb6c0baa503a5c7a8f7cb01fcf7cbe1ad0184bed2acf33c9cbcda9d24918ae9ab0c85d8f8b90ad8d7c2bf09abeffcbb03c89d9695038ecffee90291dea6f37cb6c09d50000501d1018dbcb503000901d10196d38d03000501d10197d795769ea5279c8522fed117c4830f000701d101c8af02000501d10141991ebf1f0d8507001a01d101f30101000006070b1306062a1503300f0301010104100000000c01030101150417011206482f011008171a122c000a05a1010d9d2bfd098603abcf9fdab30280c99383850186b2c0e99b3d8ba98cf524d3cbee930c9beecfb10aecaee08709bd8990a303cee4f5ad0394addae10295d6939b7e9bc2f544000501a401d5b9cd03000901a401a096e503000501a40199eead77acd727e49d22fed117efab0f000701a401cef702000601a4019122f31e0d9d06001a01a401d9010100000dd502000da12c81098603acd0c8eaef028196def3a90186db939df73d9de5ead924ded6d9cf0c9fc7c8c50aefd2cfd309bff7fe9f03cff0eff10395a7ffb501f397ffd37ec1d8d94d000501a801e1b99103000901a801a1e28903000601a8019cf177d0e327f0a122fed117f6c70e000801a8018301000601a801a522f31e0da106001a01a801d401020000010700810dd302000da32c83098603ad919db38d0281bdc4ebbb0186efbcb8a53da78499cb24e49c8fad0ca1b4858f0af1a4c7b909c1afb59d03d0b6ed930395e591df01f3bcd7b97ed4e3cb47909ca127e7b8f313b2fc890a94cd9705a2c7db02e2daef019ab49377e2e927f6a322fed117fa95790007019b01d0c9020006019b01af22f31e0da306001a019b01d2010005019b01c902000dad2c8d09860282ffc2c4950187d58abc8b3dd59c848524fff79c830caad2b4810af9be9eb708aaf3a7ef03d394dfbd02e3d18da501c89b96d160feecad32e781f319bdd2810dacbd9f06bbd48303d1f9b7019ba8bd0187dab15bdbbf2894ad188c9b0d8d8906ffdd03d3a701f4a57ffb42e122f31c0dad0bd10a950983038101e701a5694d372321150f0b07050301130dc8010200000dbd021b01010201180f0504010a050201aa00370101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1489,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block58 (.nil))
      27 2274 0x9021d18018f19090e0d070202010e000904d7010fd302000be72ac7098620e692b3efe313d6f1b8dcd508f8f9b1879b06c7d0bdc9c702fdd390ad8901e4fed6ce9f77f99b8ac136c2dde1ef20db9ed4a90af3dfc6e309d78ecac508bad584d9039d84ee9702e8f1d6f301f7e9a8c170d2e3ef4896de9725c6a1a513d7d3ef0aa7e8f105aecdf373000501b80189a9976ac2b523c0e722fed115a6f109d7bf068ed1039d9518000601b801831ebf220be706001a01b801d20100050f93010bf32ad309862187be818f9f13eaf280d5f9098285a39bb706cea6809cd30380d78bdebd01e6e7ba9f8b78f392a8d536fa93fb9b20fcbf96dd0afeeab29f09e0fa99a908c3a1cecd03a0a8dde302ebe0c4ef01f9e59ed571c5a59b48e08de325ecb78913ebd59b0ab2a6c505b487ef6f000501bc018ab4e36baed923e4f322fed115bcc509e1ab068ed103a0b918000601bc01bf1ebf220bf306001a01bc01bd01000506ab01b102000bfb2adb0986219ddb89f9c713f89d85fc9109888d99fe9f06d2df81fedb0382d9ddffb501e882d1ffd379c4b7928d379f8db6e32192d4edd50b869ca4c709e7c1f8c108c8ffaac503a2c0d2eb02edd58e9701fb8d988d5a000601dd019182eb2685f0a113f980e30ab9a4fd05b7d99713000501dd018b91eb6bf6f123fcfb22fed115cafd09e7f3068ed103a2d118000501dd013be71ebf220bfb07001a01dd01b0010200000c03041d0b034c062003060202040e00000022020315150d07040313013418010e26000b039201872ae70986148c9dcdf5b50991998c92bb06d9b4c4d1e70385ddd9b0e901e9ebb5d0bf7abeaeb0a137d6c3d08f21b3f5b0890b91a7908309f1adc7a508d1cbf4b903a5e4c2b702f0c3fc9301fd898ea150000601b301dab2b726ac8685148d828f0ac3e2d105bd939313000601b3019db76ce39524a18722fed115e0d109f1df068ed103a5f517000601b301a31ebf210c8706001a01b3019d0100060bf5018d2aed098614969df1f2870995df859cc906dcdfa5fbad03879fd789c301eadfe7b8f57afba9ffab37f29edce521c4c5d1a30b96ecc5e109f6a3aed708d5f299b303a7b6ba9d02f1fbb39101fe8789ab50000501df0149ff8a9d26bf90f7149782e50ac981bb05bff09114000501df018ce39d6d99a724b38d22fed115ebbb09f6d5068ed103a7c718000601df01c11ebf210c8d06001a01df01930101000012060b5203190118020f04040c0000001335180a0505010101012f010a02070401011228000a0bd0010c912af10986149cf3b4c5930998e380cdfd06defbe6ecb10388a18099ff01ebadb3a9997ba3fcb4873884dbbac921cfd0bcdf0b9ac5bef509f9c79ea308d8e187af03a8c2b4e102f2f5d7e501fedb868751000601b60197c4e126cbedc3149dd8c90accc0d705c1d8e513000601b60191e16dbdb324bf9122fed115f2d709f9f9068ed103a8d317000601b601d51ebf210c9106001a01b6018d010100000f8502000c972af7098614a6f3d8c1e5099da8f9d88b06e2a6c895f70389e2fdf2d901eca1e591cf7be0f8839138a0b6c79f21e0a0ddf90ba08af4d309febd85d508dd87aca903aa94acc702f4ad8ee301ffd981915a000601ba01bc9cc726def8b514a7d99f0ad1dfc105c4b5e313000501ba018dd7c76df3c524d19722fed115fdc109feef068ed103aaa518000501ba013cf31ebf210c9707001901ba010f8402000901ba01f902000c9f2aff098614b49edde7fd09a3b0f0baf306e6dfc9f7ff038be5d093d101edbcfcf2977cb29cecc938c5b082e721f6b6b4f10ba7bce6fb0a8584e4ed08e2e588a103acaca1cf02f6a1d88b028180fac954000501ba014aed91cf26f8b1cd14b584e70ad8ddf905c8878b14000601ba01b4cf6ebbdd24e99f22fed1168bf90a85b7068ed103acbd17000601ba019b1ebf210c9f06001a01ba01f801020000010700810ef302000ca32b83098614baf4a0bb8909a6b4ebeca706e8fc8ae983038ce6f9a48d01ee8ac8e2bb7cdaefa1a538d7ece0cb2281c1a0ad0bab95e08f0a88a8d4b908e5d3f69d03adb89c9302f79bfcdf0281d4f7a55e000601b60185cc9327858e9914bbdacb0adc9d9505c9efdf13000501b6018ee3936edfe924f5a322fed11693950a88db068ed103adc918000601b601af1ebf210ca306001a01b601f2010200000ee702000cab2b8b098614c89fa5e1a109acbce2cf8f06edb58ccb8b038ee9cbc58501efa5e0c3837dac948add38fce69c932297d6f7a50bb2c7d2b70a8ef0b3d108ebb1d29503afd0919b02f990c6870282fcf0dd5a000601d001b6c19b279ec7b114c986930ae39bcd05cdc18713000601d001c09b6fa881258dab22fed116a1cd0a8fa3068ed103afe117000601d001d71ebf210cab06001a01d001e60102000015070701180e0406181818151602010101011218000704a1010ee102000caf2b8f098614cef4e8b4ad09afc0de80c306efd1cdbc8f038feaf4d5c101eff3acb3a77dd4e6bfb9398fa2f9f722a2e1e2e10bb6a0cbcb0a9294a39d08eea0c09103b0dc8bdf02fa8aeadb0283d0edb955000501b3014bcefbdf27aba3fd14cfdbf70ae6dae905cfa9db02e2daef018feedf6fcc8d2599af22fed116a8e90a92c7068ed103b0ed31000501b3013deb1ebf210caf07001a01b301e001020000000cbd2b9d098614e6a091d79709ba8ecdedb906f7b5b0c7dd0393afc4cf9301f282f5fca57ee386f7fb39cff7c29522c9c7daf30bc397f3d10a9dd1e9e708f8a4c18303b4c5f8cd02fdb6eb810285f6e1fb57000601b301a4c8cd27d7e88714e788950af2f88b05d5d88102fcb883019191cd769ea525c3bd22fed116c28b0a9e85068ed103b4d730000601b301b11ebf210cbd06001a01b301cd01000501b3010cc12ba1098614ecf5d4aaa309bd92c99eed06f9d1f1b8e10394b0eddfcf01f2d0c1ecc97f8bd9acd739e2b49ff922d4d2c6af0bc6f0ece50aa0f5d9b308fb93aeff03b5d1f39102feb18fd50286caded70198b585d94cbd839127e4c4d314edddf90af6b7a705d7c0d502fdb1ff0191c091769ea525cfc122fed116c9a70aa1a9068ed103b5e301d5b96fe73ec51ebf210cc10bd10a950983038101e701a5694d372321150f0b07050301130ec7010101b000350101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1489,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 203 0xee30210010403181107062102070b2f020b0210050ee1020300000ecf1d00050601c90100050601c10100050601bf0100052301b90206050400054c01090401b0010101010f09180d0b0d00064c010eb10200050601af0100050601a701000506019b020100000e830700050601fb0100050601f70100050601f50100052201db0206020400060101012a06176d050707290c0c0114050200000dd71300051f01d5020b0a030b0c013f022327010201020e050dd3020300000dc9020100000dbd02012200430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1489,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xee3020602101804120f040201010101013211020412050ee1020300000ecf1f00050601c90100050601c10100050601bf0100052401b9020f0405010c0904300d0202040101013009040406010116050200000eb31f00050601af0100050601a701000506019b020100000e830700052501fd020718181814020101180f0204010107070406010114050dfb1a00054301f70100050601f50100051c01db021b07251308012e010607070203010e050200000dd71700052101d5020706190838030201010111032c05030110050dd3020300000dcb020100000dbd02012400430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block59 (.cons rankEight1155Head1301component_01Block60 (.nil)))
      27 505 0xff50203000502f101052501d50202060202030e040617011007015e171b1811050314050fd3020300000fbf2000050601b301000522019f020f040204020a010c021827020601162d02020101141700051e0195020100000f8f02170a0101071212062e02181605090b0210050200000f851f00050601f90100050601f3020100000ee9020109002701010e0382010bd52ab5098620b4918080c913b8f0cce6df08eba7c5e8f106bdd099ccf502f98d97a2fb01e2a1c194fd76c2a89da335efccbbed20a9adf0db0ae38fa5c909c8ad94af08ade295eb03988f86e502e4cbb1f901f4efb7a30198e9b9fd51cfe7e1258d80cf16a1b3c90bd4c5d706bdf0cf039787af0187d7e576c6f9699fff238ad522fed11586b309c8dd068ed103989f0190000601bb01a91ebf230bd506001a01bb01f3010100000fe902000bdb2abb098620c4e6e6d0a713c2f0f0e3b108efedbef2ff06c0fafaf6bb02facf94fbd501e395f2fdb376ffa3ecad368ba7c8c320b9fe91f50ae8d4dba709cda2fbe108b288bae50399e0fecb02e682e8f701f5edb2ad6fe0a2c347cdaecb25a08bc113c3d2c30a9dab9d05a993f702e2daef01889dcb69d691239cdb22fed115919d09cdd3068ed10399f101d5b96fe73ac71ebf220bdb0bd10a950983038101e701a5694d372321150f0b07050301130fe8010201be000d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block62 (.cons rankEight1155Head1301component_01Block61 (.nil)))
      27 166 0xff50200050601eb0100052101d50238162b01030a0b17070208060402010210050fd3020300000fc11c00050601b30100051a019f0219190238030a03161a090d030e00061a0195020100000f8f02072b106b080b06191011050b0c050200000f87020100000efb020f0f011f0e1c0e07023e040301040e050ef93400051b01f5026e031f1008171911071503080b02030110050ef3020300000ee902011e00350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1487,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2378 0xec302000cc72ba5098614f3a9ae85ab09c08794f6e506fbe38facb90395ad86fcf701f39b8497e17fb2ddcfbf39f493a49122dfa595d70bcab7879d0aa488f7bb08ffb9d3f903b6d8a7e902ffe8c6d302879bb1bf55000601b601e1daf727f0e0db14f7decf0afbd69105d9a01200060e9b0191ece97689fb25e1c722f8cf16d4910aa69f12000501b601b501000601b601e31ebf210cc706001a01b601c201000501b601c102000cc92ba7098614f6d3c5ffa509c1c8f1a2cb06fcf197aab70395edd0b69901f3c1e3ba8f7fc783aad139fdb087df22e4e9d1b90bcca39b930aa5dacb950980f18af703b79e99870380a5d8fd0287c5a8d154000501b6014cedf89927f78df514fb89c10afdb5df05da94a314000508b4019284877689fb25e7c922f8cf16d7df0aa7f1068ed103b7fb01d5b96fe73eed1ebf210cc924001a01b601c001000504a101bb02000ccd2bab098614fda7f5f39909c4cca9fa9706ff8da7a6b30396eee3a8dd01f48fa1feeb7fefcee0f53a8fe9cefb22eff2c8fd0bcffbc2ff0aa8fdf2c90983dff8f303b8a9fbc303819ffdd102889996f554000601b40186b2dd2883e8a91581dfa50b80f4fb05dbfccf03809ff30192b2c37689fb25f3cd22f8cf16defb27000701b401b98702000601b401811ebf210ccd06001a01b401ba0100050baf010cd32bb109861587a6bde18709c991befdc90782b7bfa0ad0398b0bfd4c301f583bfe5f50180acbff2ab3aabbff9e52380bffca30bd5bffee10aadf2edd70988869ded03b9fbcf9d0382d7b4cf028996fcab52000601b701ab8ac32896eff7158bdffb0b8693e505ded9910381d6ed0192f89d7689fb2685d322f8cf16e9e527000701b701bad902000601b7019f1ebf210cd306001a01b701b3010100000eb102000cd52bb30986158ad0d5db8109cad39ba9af0783c5c79eab0398f1898de501f5aa9f88a30180c0e5cdbd3ab4dcddb3238684b8850bd7ac92d70aafc4c1b10989bdd4eb03bac1c0bb038394c6f90289c0f3bd5b000601b101b7a7e5289d9d91158f8aed0b87f3b305dfcda7038293eb01938fbb7689fb268bd522f8cf16edb327000701b101bb9f02000601b101a91ebf210cd506001a01b101b001000501b101a902000cdb2bb9098609cf98b0ace10786efdf98a5039ab2e5b9cb01f69ebcefad0180fdd6def33ad0b3889d2396d1ebab0bdcf0ceb90ab4b9bcbf098de3f9e503bc9394950384cbfdf7028abed8f34f000501b1014ddbffcb28b0a4df15998bc30b8d929d05e2a9e90383cae50193d5957689fb269ddb22f8cf16f89d28000701b101bcf102000601b101c71ebf200cdb06001a01b101a801000501b1019d02000ce52bc3098609d6e0fe87df078cb6878e9b039cf5d4d7f501f7e0999b930181e393a6cd3afec2faa323b2a896950be68db2870abcd1df810994f98cdb03bef0caab0386fdd9c9028c90accd4f000501b1014e9991f528d086e115a9e1fd0b95f0a305e6eed70385fbdb0194c9ab7689fb26bbe522f8cf178aa328000701b101bfcf02000501b1013ff91ebf200ce507001a01b1019c010200000e8502000cf92bd7098609e5f299bddb0797c2d6fa8703a1fbb394c901fae3d1f2df0183ae8cb6813bdae2deaf23e9d4ebe90bf8c6f9a30acd82a48509a3a3b2c703c4abb6d7038be190ed028fb3d48101989aebc74f93b6c926e2e7b762000901d90191f1a103000601d901b1d77689fb26f7f922f8cf17aeaf0e000701d901c58b02000601d901dd1ebf200cf906001901d9010e84010200000b030119111f120401140512050d0c0110000000190302270e07180206021a1818010e29000a09a3010cff2bdd098609eab7aec18d079aeceef48103a3bd8fc0af01fbd7efd9e90183eafdc7b73bf6b9899923faa29f8f0bfe8bb5850ad1f79f9309a7c9d7c103c5fd8ab1038d98c7eb0290b1b9b77be7f7994783feff26f4e3d158000901aa0194a29703000501aa0196f7b17689fb2789ff22f8cf17b9990f000701aa01c6dd02000501aa0140fb1ebf200cff07001a01aa01fd01000507d901f902000d832be10986079d88feeffd03a4bea2b2f301fca5ae9ec5018493c8fddb3c88f2d0b52485ab96d30c81e3dcf10ad59ac6c709aab8c5bd03c788eced038e92ecbf029185a7db7c8e86b54d000501ae0180e18d03000901ae0195edbb03000601ae01a5ed7689fb27968322f8cf17c0b50e000701ae01c7e902000601ae018f1ebf1f0d8306001a01ae01f801020000010700810df702000d852be30986079e9786edfb03a4feebec9501fccc8dc0f30184a7eed8ed3c928fb483248aefd2b50c83cff0e70ad6ec9aa109abeffcbb03c7cede8b038ecffee90291af9eed7ca18e8357000501a70186dfeb03000901a70196d38d03000501a70197bd8b7689fb279c8522f8cf17c4830f000701a701c8af02000501a70141991ebf1f0d8507001a01a701f601020000000d9d2bfb098607abbfe6d5e303ab85dd9bad02809d84dd9b01869bb39ec53d80e8dfab24cda59fcd0c99e1dfef0aeac086d909bd8990a303ce95acf30394addae10295a6b4c57e85e9ab50000501a101ced0d303000901a101a096e503000501a10199d3f377acd727e49d22f8cf17efab0f000701a101cef702000601a1019122ed1f0d9d06001a01a101db01000601a101a12bff098603ac86f08df10280eac3a1f70186c3fed4e93d93a2a6c724d8ae97910c9dba87db0aede3ae8d09bff7fe9f03cfa18faf0395a7ffb501f397ffd37eabf8c743000501a101dace8f03000901a101a1e28903000601a10182af77d0e327f0a122f8cf17f6c70e000801a1018301000601a101a522ed1e0da106001a01a101d701000601a101a32c81098603acc7b9c793028191a2c4a50186d8a4affb3d9cbf8a9524ddf2d2f30c9fa69bd10aefb581e709c1afb59d03cfe780cd0395e591df01f3bcd7b97ebf80954783feff27e0cced13afd1970a92edc905a2c7db02e29df1019a99cd77e2e927f6a322f8cf17fa956b0007019801d0c9020006019801af22ed1e0da306001a019801d501010000000dad2c8b09860282d2fef08b0187bde0f7d53dcacefc9b24f9c8fddd0ca8c2ff9f0af7cda4a908a9bbf0f103d2c4b6e302e393fafb01c7f8e0cf60ee95f332dea3ed19b9a19f0daa97c106bac5dd03d1a9a9019b8de30187dab15bdbbf2894ad188c9b0d8d8906fec303d3a701f3fb7fe542e122ed1c0dad0bcf0a950983038101e701a5694d372321150f0b07050301130dcb010100000dbf02050201100d03050b383401030f020e050201b100390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1487,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block64 (.nil))
      33 2406 0xc0b032e02180906040e0f0b0d0a0305040101011400000040032b0703210f1503031f05060102011029000501010702f90100000bdb2ab9098620bf9ae0feb913bfc3a0cbef08eeaa9ab9e106bfebe099a502fa8e88e8cb01e2eeebd8ad76eae995f3368281a19d20b4b3faab0ae6e6d3b909cbcfcfbf08b288bae503999ac59502e682e8f701f5c38ff36fcd879d47cdaecb2599d7df13c3d2c30a9dab9d05a89ee971000501bb0188869569d691239cdb22f8cf15919d09cdd3068ed10399f118000501bb013ac71ebf220bdb07001a01bb01eb01000507a001d702000be72ac5098620e0c0d0c1fd13d3c0b0a7cb08f7b4c4c0c506c6c0908d9902fd91c1c09701e4d7a7a6c177e4cbb8df36b9adf6f120d5cee0f70af1efcafd09d5b9c5db08bad584d9039cbdecc902e8f1d6f301f7bedadf70bfb4f14896de9725bfe6fb13d7d3ef0aa7e8f105add7ed72000501bc018991c96ac2b523c0e722f8cf15a6f109d7bf068ed1039d9518000601bc01831ebf220be706001a01bc01d60100080e9d01000bf32ad109862181e6c085c113e7bdc083a70980beeec7a906cd94c0818d038094fa97e301e6bfe2f4d578deaddbcb36f0daccc520f6e9c7c30afcf8c2c109dfa3bbf708c3a1cecd039fe193fd02ebe0c4ef01f9baa5cb71b1e2c548e08de325e5f69713ebd59b0ab2a6c505b390f170000601c0019cfd6baed923e4f322f8cf15bcc509e1ab068ed103a0b917000601c001bf1ebf220bf306001a01c001c101010300060ce1010fb502000bfb2ad909862197ffdfdd9913f4e69feb8f0986c5dff6c106d1ccdff9850382979ffceb01e7dadffe8d79afc4c8933795cddafd218cfbb6cb0b84a9929909e5ea8adf08c8ffaac503a1f8d8f502edd58e9701fae282935b000601b6019182eb25ffaaff13f980e30ab9a4fd05b6e1c913000501b6018af9f56bf6f123fcfb22f8cf15cafd09e7f3068ed103a2d118000501b6013be71ebf220bfb07001a01b601b4010200000fa102000c872ae509861488e3afc6eb098fd089fda506d8a18fecf903859ad8d4b701e9c39bcca17aa9a6eaff37ccfab0d121ae969d970b8fb289dd09efd480fb08d1cbf4b903a59c80a902f0c3fc9301fcddccff5a000601b301dab2b726a5ba9b148d828f0ac3e2d105bc9acd13000601b30185a96ce39524a18722f8cf15e0d109f1df068ed103a5f517000601b301a31ebf210c8706001a01b301a001000602e9018d2aeb09861492e1f7b4d90994959f80d706dbcba7e6f30386dcb5809d01eab7b9b3ab7ae697fcb537e8d0dbbb21bee3d0bd0b94f6c5bf09f4c8fc8908d5f299b303a6edd48302f1fbb39101fddbb2b550000501b60149ff8a9d26b8c1e9149782e50ac981bb05bef78f14000601b601cb836d99a724b38d22f8cf15ebbb09f6d5068ed103a7c717000601b601c11ebf210c8d06001a01b60197010100000f9102000c912aef09861499b6a7a8cd099798d7d8a306dde7b7e2ef0387ddc7f2e101eb84f7f8877b8ee3b2d937fb8aa2d721c9ecc8810b98ceedab09f7eca3bd08d8e187af03a7f9b6bf02f2f5d7e501feafa0d95a000601b30197c4e126c59c9d149dd8c90accc0d705c0dfbb13000501b3018cf9bf6dbdb324bf9122f8cf15f2d709f9f9068ed103a8d318000601b301d51ebf210c9106001a01b3019001020000000c972af5098614a3b4ef96bb099bddecdbd506e191cfdce903899fa49ec701ebf995df917bcbd4c48f3896e0cdc121dab9fba70b9e93a98d09fce19ecb08dd87aca903a9cb8a9902f4ad8ee301ffad868f57000601b301bc9cc726d8a3eb14a7d99f0ad1dfc105c3bbfd13000501b3018dbf996df3c524d19722f8cf15fdc109feef068ed103aaa518000501b3013cf31ebf210c9707001901b3010f8702000601b3019f2afd098614b0ddcefea309a1e4de8aed06e5c9efd4e1038ba1ca83cf01ed9492e8c97c9cebb0d738bbd3dbf921f0cbeaaf0ba5c3f8e50a83a7edb308e2e588a103abe2cf9102f6a1d88b0280d4e2d750000501b3014aed91cf26f1d8d314b584e70ad8ddf905c78cd514000601b3019c916ebbdd24e99f22f8cf168bf90a85b7068ed103acbd17000601b3019b1ebf210c9f06001a01b301fb01000601b301a32b81098614b7b1fef29709a4e896e2b906e7e5ffd0dd038ca2dcf69301ede1d1ada57cc5b6e6fb38ce8da39521fbd4e1f30ba99ca0d10a86cb94e708e5d3f69d03aceeb1cd02f79bfcdf0281a8d0fb50000601b30185cc9326feb38714bbdacb0adc9d9505c8f58113000501b3018ecacd6edfe924f5a322f8cf1693950a88db068ed103adc918000601b301af1ebf210ca306001a01b301f50100050680010cab2b89098614c4daded9ff09aaef8891d106ec9e9fc8d5038ea582db9b01eefcceb6dd7d96cdd3c338f380b1cd2291e6d0fb0bb0ccf0a90a8d91e3cf08ebb1d29503af85f6c502f990c6870282d0adc351000601b601b6c19b2797e7ef14c986930ae39bcd05ccc5d913000601b601a7c56fa881258dab22f8cf16a1cd0a8fa3068ed103afe117000601b601d71ebf210cab06001a01b601e9010100000ee502000caf2b8d098614cbaf8ecdf309adf2c0e99d06eebaafc4d1038fa695cddf01efca8cfbb97dbf9989e73985b9f8e9229cefc8bf0bb4a598950a90b58b8308eea0c09103b091d98102fa8aeadb0283a49be75a000501ba014bcefbdf27a4c2a314cfdbf70ae6dae905ceae8502e29df1018fd6816fcc8d2599af22f8cf16a8e90a92c7068ed103b0ed31000501ba013deb1ebf210caf07001a01ba01e401020000010700810ed102000cbd2b9b098614e2d6b6a3c909b8bec79be706f69ce7b6c30392ea97decd01f1d9a7ebfb7ecda187e539c683b28b22c3ceeaed0bc19aa3cf0a9bf0d4f908f8a4c18303b3faf1d302fdb6eb810285c9dde55e000601dd01a4c8cd27d0fed914e788950af2f88b05d4db9f02fcb8830190f8d37689fb25c3bd22f8cf16c28b0a9e85068ed103b4d730000601dd01b11ebf210cbd06001a01dd01d0010200001f01171d2b05240902070f0211000612013c050d06160216021818031401010e0f000a01ba010cc12b9f098614e9aae697bd09bbc1fff3b306f8b8f7b2bf0393ebaad19101f2a6e6b0d77ef5ecbe8939d8bcf9a722ced7e2b10bc4f2cbbb0a9f93fcad08fb93aeff03b586d48f02feb18fd502869dcc8901989aebc74cbd839127ddd98d14edddf90af6b7a705d6c3cb02fdb1ff0191a78f7689fb25cfc122f8cf16c9a70aa1a9068ed103b5e301d5b96fe73ec51ebf210cc10bcf0a950983038101e701a5694d372321150f0b07050301130ecb010101b000390101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1487,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xee50200053501d3020702030f060318140460114807010e050ed1020300000ecd021302040c0f14141b04013c05070129000546010ec50200050601c10100050601bd0100050601b50100050601b30100050601ab01000506019d020100000e850700051c01ff0206021f2a1a1c0f06030c020801020e050200000dfb1700050601f70100050601dd0100050601d90100050601d70100050601cd020100000dc102010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1487,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xee70200052f01d3020605372e1503020a0e190a050ed1020300000ecd0238221d021f0e0208050f01040c050200000ec52a00050601c30100050601bd0100050601b50100050601b30100050601ab01000506019f020100000e870700051c01ff021301140f290d04400703020201010e050200000dfb1700051d01f90202021635151b1601011103050c050df7020300000ddd1800050601d90100050601d70100050601cd020100000dc102010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block65 (.cons rankEight1155Head1301component_01Block66 (.nil)))
      28 528 0x10810200053f01f9020908070e04064816190b040102020202010112050ff7020300000fed0206110c0b02182d01010129070d0106010101010114050200000fd93a00050601c30100050601b50100050601a3010005060199010005060193020100000f890700050601fd0100050601f7020100000eeb020109002f01010801dd01ff02000bd12aaf098620a3bb99b0eb13aef0a8ea8d08e6e1ccdee306baa5b8a3af02f7cb99caa101e1ad8facc77685acce9935d3f1af972098ddcfc10addc9efeb09c3b7acfd08aaf3a7ef0396bd8eff02e3d18da501f3f1bc990198b585d951a5e9b324f9f5dd1695f9eb0bcec5f506bbd4830395b5fd018791ff769ea568fbf322fed122f8cf14ff9709c5b9068ed10397930193000601dd01951ebf230bd106001a01dd01fe0102000001090202013018120401190c070202010f0202020301161c000701c4010ff702000bd52ab3098620aec7e99cd713b5c4d8de8108e9e585b6af06bcc1c89fab02f8ccacbce501e1facdf1a376adf884bd35e6aaf6b320a3e6c7850ae1a297d709c6dad4b108ade295eb0397c8f1bb02e4cbb1f901f4c5aabd0198e9b9fd51c1e3bf2586d091169dc9d70bd2c58906bdf0cf0396c1b10187c0bb76c6f9699fff238ad522f8cf1586b309c8dd068ed103989f01d5b96fe73aa91ebf230bd50bcf0a950983038101e701a5694d372321150f0b07050301130ff6010201bd00090101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block68 (.cons rankEight1155Head1301component_01Block67 (.nil)))
      28 157 0x10810200054a01f9021203010226022007110810180512010110050ff71600054c01ef02030d05370f040630120502010c050fed02040619131d060f03281101030405020110050400000fd92a00050601c30100051d01b7020d03075810090206110607130c050fb5020300000fa3180005060199010005060193020100000f890700050601fd0100050601f7020100000eeb02010900370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1483,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2456 0xcc72ba1098614ec9099c29709bce4ba92b906f9b088c0dd0394a1be869301f2c7a59da57f86eef6fb39e09b939522d3a9f1f30bc6b8d0d10aa0c3e4e708ffb9d3f903b5c1a1cd02ffe8c6d30286c0e0fb52000601b601e1daf727e3838714f7decf0afbd69105d7a58102fee8f90191bacd75e1a725e1c722eccb16d49127000801b601b501000601b601e31ebf210cc706001a01b601c901000507a001c702000cc92ba3098614efb99edcf909bea5d3e4b706fabddfc9d30394e1f1a1bd01f2edf7948b7f9b8dd3d539e9b4e09b22d8ecb9dd0bc8a4939f0aa294f0a90980f18af703b686fae30380a5d8fd0286eac9d554000501b3014cedf89927e9ae8914fb89c10afdb5df05d898ef02ffa5f70191d1e375e1a725e7c922eccb16d7df28000701b301b7fb02000501b3013eed1ebf210cc907001a01b301c601000604b601cd2ba7098614f68ba992bd09c1a88788b306fcd98ddbbf0395e2d7d89101f3bb9b81d77fc3cb8d8939fbe7faa722e3f1c9b10bcbfb98bb0aa5b787ad0983dff8f303b792ad8f03819ffdd10287be9b8950000601b40186b2dd27f6848d1581dfa50b80f4fb05da80cb03809ff30192808f75e1a725f3cd22eccb16defb27000701b401b98702000601b401811ebf210ccd06001a01b401c10100050cc4010cd32bad0986158086b8e2e309c5ebd3fead07808292f6a10397a3f1aa8f01f4af90e689018080a7a3973a97b4e1b922f4b9a0ef0bd1bde0a50aaaaaa9f30988869ded03b8e3b8d10382d7b4cf0288bbd59752000601cf01ab8ac328898593158bdffb0b8693e505dcdc950381d6ed0192c5d175e1a72685d322eccb16e9e527000701cf01bad902000601cf019f1ebf210cd306001a01cf01b901010000120b041b054102300c05020201010101101600070fed010eb702000cd52baf09861583afbdfdc509c7acedd0ab07818fe9ff970397e4a4c5b901f4d5e2dcef018094c5fff13aa0ceaebf22f9fbe8d90bd3a9a2f30aabfbb5b50989bdd4eb03b9a991e7038394c6f90288e5bdf156000601b401b7a7e5288fb095158f8aed0b87f3b305ddd083038293eb0192dce775e1a7268bd522eccb16edb327000701b401bb9f02000601b401a91ebf210cd506001a01b401b6010006049501db2bb50986158daacdcdeb09cbf0bac6a50784b8ef99f90399a5be97b701f5c9d8c1a10180d1a295ff3abc9b95d1238ac3c0970bd8ebeadd0ab0eed7fb098de3f9e503bafa9da90384cbfdf70289e2f7ff51000501b1014ddbffcb28a2b19b15998bc30b8d929d05e0abcd0383cae50193a2a975e1a7269ddb22eccb16f89d28000701b101bcf102000601b101c71ebf210cdb06001a01b101af010100000ea302000ce52bbf098609d3b6bae09b0789fda2c6c7039be7bea08901f78af2939f0181b6bbe5c13aea9b96ef23a690a7a90be285b7e30ab98491c50994f98cdb03bdd6db970386fdd9c9028bb483c10197e6b7a34e9991f528c288a515a9e1fd0b95f0a305e4eef36e000501b00194969775e1a726bbe522eccb178aa30f000701b001bfcf02000501b0013ff91ebf200ce507001a01b001a2010200000e8b02000cf92bd3098609e2c2bb9487079586899fe303a0ebbeb1ad01fa8da5b79b018380ef84c53bc69b99ab23dda9f5cd0bf4b8d1ef0ac9af84d909a3a3b2c703c38fd6f3038be190ed028ed69ac57b84a3ab59000501ad01d5bad303000901ad0191f1a103000501ad0195fdf375e1a726f7f922eccb17aeaf0f000701ad01c58b02000601ad01dd1ebf200cf906001a01ad018a0100050485010cff2bd9098609e786888a810798af8ebac503a2acd883ab01fb819b9bcd0183bdcb9ad33be1e880bd23edf1cd8b0bf9fb99d90acea2a79f09a7c9d7c103c4e0e2b5038d98c7eb028fd3d4d37bbda6bd50000501aa01e7b0d503000901aa0194a29703000601aa01c3b575e1a72789ff22eccb17b9990e000701aa01c6dd02000501aa0140fb1ebf200cff07001901aa010e8302000506c101ff02000d832bdd0986079acabcccb103a3adbeb9ff01fbcebf89990183e688d4873bf49b9ac923f8f6dcdf0bfdd29ef50ad1c4bea309aab8c5bd03c5ec94e1038e92ecbf0290a7a6877be3a8c94d000501ae01f3aa8103000901ae0195edbb03000501ae0196f1e175e1a727968322eccb17c0b50f000701ae01c7e902000601ae018f1ebf1f0d8306001a01ae01fe01000906b201fd02000d852bdf0986079bd893d5a703a3edf1d5a901fbf590ffff0183faa7b0e13bfdb4e7cf23feb9a4c90bffbde1c30ad395c9e509abeffcbb03c6b1edf7038ecffee90290d18ee17bf6a9cf46ebc4bb26f9a6d755000901a70196d38d03000501a7019788f775e1a7279c8522eccb17c4830f000701a701c8af02000501a70141991ebf1f0d8507001a01a701fc0100050697010d9d2bf7098607a8fca8c0af03a9f2d89da101ffc4e891c70185ed9889993cebe8849724c0d882c10c95c880eb0ae6e2d3fd09bd8990a303ccf69bff0394addae10294c6f7997ddab6974a000501a101c0fedf03000901a101a096e503000601a1019eff77acd727e49d22eccb17efab0e000701a101cef702000601a1019122e11f0d9d06001a01a101e101000601a101a12bfb098603aaf3bed3f50280928bff93018695d5c2cd3cfe9b9ea324cbdd92950c999f86870aea84eb8109bff7fe9f03ce81ceab0395a7ffb501f397ffd37e80b8a343000501a101ccf88b03000901a101a1e28903000601a101cdab77d0e327f0a122eccb17f6c70e000801a1018301000601a101a522e11e0da106001a01a101dd01010000000da32bfd098603abb3f1ef9f0280b8ddf5f90186a9f49fa73d87b4eba924d19fd9ff0c9b8ac8d50aebd5f6c309c1afb59d03cec7a7c10395e591df01f3bcd7b97e93b9a946ebc4bb27d2f4e113a8fbb30a8faead05a2c7db02e1a3f50199e4c177e2e927f6a322eccb17fa95720007019b01d0c9020006019b01af22e11e0da306001a019b01db010100000dd102000dad2c8709860281f9f7c7f701878f8deee93db5b4ecc724ececc1910ca4a495db0af3ebb08d2f0006019301d1a3e5af040006019301c7b3f4cb040009019301b0bfdb0da5cc85070005019301d0898d019ad8af0187dab15bdbbf2894ad188c9b140007019301d3a702000501930142e122e11c0dad07001a019301d001020000010700810dc502000db92c9309863deccebaeb258dfbf08d0cafa9a5af0afdd1f59908a6cd82f503d4c5fcb302e299d6a701b094de8160cce8ff32cce7e119c7a7af0de6b3c906b8a99103d3aa99019be3b30188d4ad5bdbbf28b8b918a1ef0d8d8906fc8f03d6cb01f3a77fb9439d22e11a0db90bcb0a950983038101e701a5694d372321150f0b07050301130dc40102019600390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1483,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block70 (.nil))
      27 1977 0x4051602150321080202020f220c0801030112000000230130180a09010102012d0101010309080101010101162d000a0f8c010bfb2ad50986218cc98ba4bd13edf8d3c98b0983b6ebe78506cfa89bedd9038192a3f7d701e78afbfb817985dfb49f3782cea3b12181c8c8b70b80c2edbd09e2baaf9b08c8ffaac503a0e8e58902edd58e9701fa8bd69f57000601b3019182eb25f2a0bb13f980e30ab9a4fd05b4f2ad13000501b3018aca896bf6f123fcfb22eccb15cafd09e7f3068ed103a2d118000501b3013be71ebf220bfb07001a01b301bb010006039401872ae109861481eef2e9d7098cbe85d2f906d5faa6a39d038494d79bd301e8f2e7c3e579ff97e0bb37b9e7f1d521a2d7f7b30b8bc7fd9109eca0f4a708d1cbf4b903a48afc8d02f0c3fc9301fc86cabb50000601e101dab2b72698a2c7148d828f0ac3e2d105baa9c113000501e1018bd58d6ce39524a18722eccb15e0d109f1df068ed103a5f518000601e101a31ebf210c8706001a01e101a701010000311b090906040b12180c0105040101011000000002020a2618242202020f05030c2600070a9001010700810000000c8d2ae70986148bea82b9fd099181d2c8f306d9a3abbdff0385d5f0edd101e9e6dda8977abbf3f6c937d5b4d8e721b39fcef10b918ac4fb09f19496ed08d5f299b303a5dc87cf02f1fbb39101fd8484c958000501b30149ff8a9d26aba3cd149782e50ac981bb05bd858b14000601b3019acf6d99a724b38d22eccb15ebbb09f6d5068ed103a7c717000601b301c11ebf210c8d06001a01b3019d0100050bf2010c912aeb09861492bc8cefc109948485ecef06dbbed9cfeb0386d6d7a4a501eab48195e37ae4b1affd37e7e7f2f321bea4dec50b94e1ca9709f4b6adf108d8e187af03a6e7b9fb02f2f5d7e501fdd7d5fd51000601b60197c4e126b7f9d1149dd8c90accc0d705beece713000501b6018cc8fb6dbdb324bf9122eccb15f2d709f9f9068ed103a8d318000601b601d51ebf210c9106001a01b60197010100000f8f02000c972af10986149cb79cbfe70998c7d2e2e906dee7deeacd038897f0f6a301eba7f6fa957ba18dc68b3883b4da8521ceecb6830b9aa4928109f9a9d0b708dd87aca903a8b8c5bd02f4ad8ee301fed5908b5a000601b601bc9cc726cafad714a7d99f0ad1dfc105c1c8b113000601b6018ebd6df3c524d19722eccb15fdc109feef068ed103aaa517000501b6013cf31ebf210c9707001a01b6018e010200000f8302000c9f2af9098614a9dbb1aaef099eccb9aae106e39ebb8ea5038a99bde3cb01ecc2bed5ad7bf288b8f338a89b8e9d21e4f6d5ab0ba1d29cb909ffedfebf08e2e588a103aacfaa9502f6a1d88b01fffcb2f35a000501b6014aed91cf26e4a6df14b584e70ad8ddf905c597e914000501b6018deb956ebbdd24e99f22eccb168bf90a85b7068ed103acbd18000601b6019b1ebf210c9f06001901b6010f8202000501b601fd02000ca32afd098614b0adbbe0b309a1ceeccedd06e5b9e9a091038b9aa49a9f01ed8fe2c2f97c9ac5f2a738bacea8a921effbe4ff0ba5a9a1d50a839095c308e5d3f69d03abdadcc102f79bfcdf0280d084a754000601b60185cc9326f0fce314bbdacb0adc9d9505c6ffc513000601b60199c16edfe924f5a322eccb1693950a88db068ed103adc917000601b601af1ebf210ca306001a01b601fc01000501b601f102000cab2b85098614bdd1d0cbbb09a7d3d396d506e9f0c5c3e9038d9bf187c701eeaaaa9e917cebc0e58f38dfb4dcc122868684a70bacd7ac8d0a89d4c3cb08ebb1d29503adf1c19902f990c6870281f7a78f54000601b601b6c19b278aa8eb14c986930ae39bcd05cacefd13000501b6018ef6996fa881258dab22eccb16a1cd0a8fa3068ed103afe118000601b601d71ebf210cab06001a01b601f0010200000eeb02000caf2b89098614c4a3db80ff09aad686bad106ec8bf3d5d5038e9cd7be9b01eef7ce8bdd7d93fe9ec338f1e7f6cd22918b93fb0bb0aeb1a90a8cf6dacf08eea0c09103aefcf3c502fa8aeadb0282caf8c35a000501cc014bcefbdf2796feef14cfdbf70ae6dae905ccb6d914000503b1018fa4c56fcc8d2599af22eccb16a8e90a92c7068ed103b0ed18000501cc013deb1ebf210caf07001a01cc01ea0102000009010704010101180c3a012d100d13000801e6010ed702000cbd2b97098614dbc2ffbcad09b59eb9f8c306f3ebd5948f0391dfbdfdc101f1868bcba77ea1d5a7b939b29b91f722b7dd8ae10bbd9f83cb0a98aeab9d08f8a4c18303b2e4e3df02fdb6eb810284efd5b955000601e501a4c8cd27c3abfd14e788950af2f88b05d2e1db02fcb8830190c6df75e1a725c3bd22eccb16c28b0a9e85068ed103b4d730000601e501b11ebf210cbd06001a01e501d601020000150402020116020513180f0403010118151404020101160000001302330c1f0518090c0101060e060e2e000a01ba010cc12b9b098614e29589f1f109b8a0ed9cbf06f68783a5fb0392e0a4b49501f1d3afb8f37eca92e0ed39c4ceac8322c2e29ab50bc0f688e70a9bd0c2a108fb93aeff03b3f0968b02feb18fd50285c3a6ed0197e6b7a34cbd839127d0828114edddf90af6b7a705d4c9b702e1a3f50190f58b75e1a725cfc122eccb16c9a70aa1a9068ed103b5e301d5b96fe73ec51ebf210cc10bcb0a950983038101e701a5694d372321150f0b07050301130ed1010101b0002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1483,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0xeed0200053b01d9021d1f11050b0a050f0202021b15030c0b010112050ed71800054901d30226181302020d0c11060406060101070110050200000ecb1900050601c90100050601c30100050601bb0100051f01b902392c0101011f06050105010c05080e050eb7020300000eb11a00050601a301000506018b020100000e850700050601ff0100050601fd0100050601e30100050601df0100050601dd0100050601d1020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block72 (.nil))
      29 155 0x108b0201000010870202041b1513087503161007030c010408100502000010812000050601f50100050601df0100053501cb020302070c0c11077713031b11070b0b0310050fc9020300000fbd02170f101701240b01020c0a010c2a00051801a901000518019f021d06381b0e24190803010a050200000f9913000506018f020100000f830700050601fd020100000ef302010900390101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1483,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xeed0200053501d9024b0805041d06160a08050a050ed71000054901d302070f0101070c01044701181806030d01010112050200000ecb1b00050601c90100050601c30100050601bb0100051d01b9020504071008110d0f031147090c050eb7020300000eb11800050601a501000506018d010005060185020100000e810700051d01ff0212210d0764040d05021830010c050dfd020300000de31800050601df0100050601dd0100050601d3020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block74 (.nil))
      29 184 0x108d020100001089021f010f0930040c0103010101191802070c04120502000010812200050601f50100050601df0100053701cb02160a10181c0d040102320f0202040e050fc9020300000fbd0208080502010e2218070a2f110a02030110050200000fa93200053101a1021e020e0a07102a02020318181102020410050f9f02041925031f0112061601010207100e050400000f992c0005060191020100000f850700050601ff020100000ef302010900390101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block69 (.cons rankEight1155Head1301component_01Block63 (.cons rankEight1155Head1301component_01Block57 (.cons rankEight1155Head1301component_01Block56 (.cons rankEight1155Head1301component_01Block55 (.nil))))))
      28 110 0xfe3021101181818140201191001010501020b0305030114050fe11b00053101cd0100050601b90100050601ab010005060199020100000f8f0215102310081302330309070203010e050f8d020300000f892000050601ff0100050601f3020100000eed02010900370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1481,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2536 0xecd02000cc72b9f098614e8c3cfa0cd09bb938ce0a306f896c58aef0393dbd9cae101f29db5e0877ef0f7cad939d69f8ad722cdaca0810bc4b9b5ab0a9ee19bbd08ffb9d3f903b4f5debf02ffe8c6d3028693b8d955000601b701e1daf727dc949d14f7decf0afbd69105d6a7bb02fee8f90191a1bf75ccfd25e1c722e6c916d49127000801b701b501000601b701e31ebf210cc706001a01b701cc01000914ed010cc92ba1098614ebec8b8be309bcd48585ad06f9a483d9a103949c81d78f01f2c48181897f8592e89739dfb78cb922d2ededef0bc6a4cfa50aa0b282f30980f18af703b5bbabd10380a5d8fd0286bd9a9751000501ba014cedf89927e2be9314fb89c10afdb5df05d79b9502ffa5f70191b8d175ccfd25e7c922e6c916d7df28000701ba01b7fb02000501ba013eed1ebf210cc907001a01ba01c9010103000613b6010ec502000ccd2ba5098614f2bd82e28f09bfd5f5cfc106fbbf80f68503959cd1efeb01f39197c38d7fadc9a39339f1e78ffd22ddf189cb0bc9fb83990aa3d3d1df0983dff8f303b6c6c5f503819ffdd1028790dd9355000601b60186b2dd27ef91ff1581dfa50b80f4fb05d982c903809ff30191e6f575ccfd25f3cd22e6c916defb27000701b601b98702000601b601811ebf210ccd06001a01b601c4010200000ebd02000cd32bab098614fcb6b6a3d109c498debedf06fee7bce19b0396ddca94f501f484f9a6937fea9afbcd3a8daf95a322eeb5f3950bcfbcd1870aa8c688810988869ded03b897adab0382d7b4cf02888e81cd5a000601b301ab8ac328828fe1158bdffb0b8693e505dbddd70381d6ed0192acab75ccfd2685d322e6c916e9e527000701b301bad902000601b3019f1ebf210cd306001a01b301bc01000602ea01d52bad098614ffdef28ee709c5d9d6e3e906fff4fbafcd03979df2a1a301f4abc4c7957ffeb6998b3a96c7978522f3f7c1830bd1a7eb810aaa96efb70989bdd4eb03b8dcfabd038394c6f90288b7e38b50000601b701b7a7e52888b9d7158f8aed0b87f3b305dcd1b1038293eb0192c3bd75ccfd268bd522e6c916edb327000701b701bb9f02000601b701a91ebf210cd506001a01b701b9010005049201b302000cdb2bb309861589d8a5d0a909ca9cbfd38707839db79ae30398deeac6ad01f59fa6aa9b0180bb87f1c53ab28f9cab2384bcaacd0bd6e9b8ef0aaf89a5d9098de3f9e503baade1f30384cbfdf70289b587c555000501ae014ddbffcb289bb7b915998bc30b8d929d05dfacbf0383cae5019388f375ccfd269ddb22e6c916f89d28000701ae01bcf102000601ae01c71ebf210cdb06001a01ae01b2010005048b010ce52bbd098609d1e1998cb90788e0f0a2dd039ba0b3849301f6e09ecfa50181a09084fb3ae087a59523a084aff30be081bad10ab79daae70994f98cdb03bd89e3cd0386fdd9c9028b85eefb0197cc9d914e9991f528bb898715a9e1fd0b95f0a305e3ef8165000501ad0193fccd75ccfd26bbe522e6c9178aa30f000701ad01bfcf02000501ad013ff91ebf200ce507001a01ad01a5010005048a010cf92bd1098609e0eacbff9d0793e7e2b2d103a0a3c3ffdf01f9e28f99b90182eaa0abe73bbbf7b6e923d794babf0bf2b1be950ac7c5b58309a3a3b2c703c2c1e781038be190ed028ea7bde77aef84e950000501b001cee4a103000901b00191f1a103000501b00195e48175ccfd26f7f922e6c917aeaf0f000701b001c58b02000601b001dd1ebf200cf906001a01b0018d010100000e8702000cff2bd7098609e5adb4eebb0797909e9de703a1e4bca4e901fad5f0fcbf0183a6f284a13bd7bfbc8f23e7d9a4890bf7f38c830accb7eba509a7c9d7c103c492ceb7038d98c7eb028fa4e2a17ba7fe8f59000501ad01e0d79703000901ad0194a29703000601ad01a9b775ccfd2789ff22e6c917b9990e000701ad01c6dd02000501ad0140fb1ebf200cff07001a01ad018601020000000d832bdb098609e8afa5b8cf0799ab9bbacb03a2e58cbdc501fba387bec30183cfa8bf9d3be9efbfd323f2dcbfe50bfbc9bff70acfd9ba9109aab8c5bd03c59de8db038e92ecbf028ff8a59d7bcdf9d356000501a701eccebb03000901a70195edbb03000601a701d7db75ccfd27968322e6c917c0b50e000702d101c7e902000502d101418f1ebf200d8307001901a7010e8102000604a201852bdd0986079ab8da88fd03a3a5b4c9f301fbc9d2dfc50183e3c3dcdb3bf387c1b523f89e8dd30bfdb4d9f10ad1aaa1c709abeffcbb03c5e3b5ed038ecffee90290a286db7be0f7b546dfa79926f2ca8d51000901aa0196d38d03000501aa0196eeed75d48f279c8522e6c917c4830ad98d068ed103aea501d5b96fe739ed1ebf1f0d8524001a01aa01ff01000505e801e502000d9d2bf5098607a7dac9b5d503a9a995de9b01ff98d9ebdd0185d68abec33ce1a7d6cd24bab1b3fb0c93bb91a90ae4f3facf09bd8990a303cca6d3c50394addae102949798c37dc4dccd4d000501d101ba95e503000901d101a096e503000601d10184c577acd727e49d22e6c917efab0e000701d101cef702000601d1019122db1f0d9d06001a01d101e4010200000d080101011306240c09084408040e0000001701010116162e0201022b0707120e26000b02f601a12bf9098607a9f5c6d2b903aaa9e5f6f701ffe5f0ade10185fec0f9bf3cf3d7da9124c5b4cfd70c9791c59d0ae895c9bb09bff7fe9f03cdb1ede90395a7ffb501f397ffd37dead89149000501a101c68d8903000901a101a1e28903000601a101b2e977d0e327f0a122e6c917f6c70e000801a1018301000601a101a522db1f0da106001a01a101df01010000000da32bfb098603aaea8e83a502808cbbcee3018692dc96fd3cfcefdbf324caf69dc50c98fcdf970ae9e6b0f109c1afb59d03cdf7bafb0395e591df01f3bcd7b97dfdd5f346dfa79927cc88db13a5d0c10a8dcedf05a2c7db02e0e6f70199c9fb77e2e927f6a322e6c917fa9572000701cc01d0c902000601cc01af22db1e0da306001a01cc01dd0101000015051810080c1f05270405050b03051400051401060d0401100223071e0302010b2518011011000a02c0010dad2c85098603adabd6c18b0281cdb3f3ed0186f7e4aab33daae7e4dd24e6bea2eb0ca294e0f90af1fab5ff2c0006019501d0d3bcd5040006019501c791bec9040009019501ac8ef90da3a6a7070005019501cfb8ff019abdd50187dab15bdbbf2894ad188c9b140007019501d3a702000501950142e122db1d0dad07001a019501d3010100000dc702000db92c9109860187f187dba73de1f7efa92587c7f5ff0cad97fcd50afbdfa2c308a595cbf703d3f58bc102e1dcc3fd01b094de8160bc92c532c489db19c2f2d50de482d306b79aeb03d2d9c3019bc8c10188d4ad5bdbbf28b8b918a1ef0d8d8906faf503d6cb01f2fd7fa3439d22db1b0db90bc90a950983038101e701a5694d372321150f0b07050301130dc60102000001070081019e00350101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block77 (.nil))
      28 2277 0x78180a0e270405181601010208040504011100050ef901140c02020b0d18180c0c0a0e21090201010101011415000a0d92010be72abf098620cfcba6b8cb13c9ad9788ad08f2e5feecc306c38f87d88f02fbccd4f9c101e3e199afa777a6dcc3b9369d9eb5f720c4df86e10aec9fd7cb09d0bab79d08bad584d9039ae8e7df02e8f1d6f301f6bef1b97085a7f74896de9725acb7fd13d7d3ef0aa7e8f105aaf5db6f000501bf0188cadf6ac2b523c0e722e6c915a6f109d7bf068ed1039d9518000601bf01831ebf220be706001a01bf01e1010103000610a6010fcd02000bf32acb098620f0dffce8a713dd9ffe8bb108fbebd0caff06c9dfffaebb02fecec5c3d501e5c8dcf5b3789ffff4ad36d4aec0c320e5e8d9f50af7a2f3a709da9fa3e108c3a1cecd039e8ab6cb02ebe0c4ef01f8b9baad70f79ac348e08de325d2b3c113ebd59b0ab2a6c505b0abf773000501bc0189d5cb6baed923e4f322e6c915bcc509e1ab068ed103a0b918000601bc01bf1ebf220bf306001a01bc01cc01000501bc01bf02000bfb2ad309862186ede1888f13eac1edb8890981efb1dfa706ce95f9e8830380cfe5f58d01e6e389f9bb78f0eceaa536f98ec7cb20fbef91ad0afecfdb8f09e0e2c1b908c8ffaac503a0a0eb9302edd58e9701f9e0c0a55a000601b6019182eb25ebdb9913f980e30ab9a4fd05b3fadf13000501b6018ab2936bf6f123fcfb22e6c915cafd09e7f3068ed103a2d118000501b6013be71ebf220bfb07001a01b601be010200000fab02000c872adf098613feb4d4bb8d098af583bde306d4e6f1beaf0383d1d6bfa101e8cacdbfc779ea909b9937b09ed297219cf8e4c10b89d2f6eb09eac7adfd08d1cbf4b903a3c2b9ff02f0c3fc9301fbdb89995a000601b301dab2b72691d6dd148d828f0ac3e2d105b9b0fb13000501b3018bbcff6ce39524a18722e6c915e0d109f1df068ed103a5f518000601b301a31ebf210c8706001a01b301aa0100050daf010c8d2ae509861488ae87fccf098fb7ecad8106d88fada9c5038592cee4ab01e9beafa2cd7aa6e1f3d337cbe6d7bd21adbdce8b0b8f94c4d909efb9e49f08d5f299b303a593a1b502f1fbb39101fcd8add351000501b30149ff8a9d26a4d4bf149782e50ac981bb05bc8c8914000601b30182b56d99a724b38d22e6c915ebbb09f6d5068ed103a7c717000601b301c11ebf210c8d06001a01b301a101000601b301912ae90986148efeffd2fb0992b9dcf79506daaaaac6a90386939efd8701ea8bc5e4d17acf98aecf37de96db8121b8c0e9e70b92eaf8cd09f2dbb38b08d8e187af03a69ebbd902f2f5d7e501fdabf0cf50000601b30197c4e126b1a8ab149dd8c90accc0d705bdf3bd13000601b301b0d96dbdb324bf9122e6c915f2d709f9f9068ed103a8d317000601b301d51ebf210c9106001a01b3019b01000601b301972aef09861498f8b394bd0996fcc5e6b306ddd2e6b1bf0387d497a29101eaffa7c7d77b8bea878937f9dee0a721c985d3b10b98acc6bb09f7cde9ad08dd87aca903a7efa38f02f4ad8ee301fea9958950000601b301bc9cc726c4a68d14a7d99f0ad1dfc105c0cecb13000501b3018cf68f6df3c524d19722e6c915fdc109feef068ed103aaa518000501b3013cf31ebf210c9707001a01b3019101000601b3019f2af7098614a69aa2c195099d80a6fadb06e288e0eb870389d5b7d3c901ec99d4cbdf7bdcd6fd81389ebee7af21df8c8ae90b9fd9aea309fe91878508e2e588a103aa85d7d702f6a1d88b01ffd09b8150000501b3014aed91cf26ddcde514b584e70ad8ddf905c49db314000501b3018dd2d76ebbdd24e99f22e6c9168bf90a85b7068ed103acbd18000601b3019b1ebf210c9f06001901b3010f8501010000000ca32afb098614aceb9a97c109a08297c4ef06e4a3de87eb038ad687eca501ece6eb8de37c858db7fd38b0eeeaf321ea8fa6c50ba3afe2970a81b2d5f108e5d3f69d03ab90f1fb02f79bfcdf0280a3ddfd58000601dd0185cc9326eaa1d114bbdacb0adc9d9505c684e713000601dd0180fb6edfe924f5a322e6c91693950a88db068ed103adc917000601dd01af1ebf210ca306001a01dd01ff010100004107130302081c07050711010c000000030530170113010102230e0b030823000e01e301ab2b83098614ba8d89c49909a685f8d99706e8d9d8c1b3038cd7a89ddd01ee819891eb7cd5faadf538d5cef1fb228095ddfd0baadcc9ff0a87f5f3c908ebb1d29503ada7a6c302f990c6870281cae3f550000601e301b6c19b2783c9a914c986930ae39bcd05c9d3cf13000501e3018eddc36fa881258dab22e6c916a1cd0a8fa3068ed103afe118000601e301d71ebf210cab06001a01e301f3010100001704270c170a090103010118080805100b0112000000301817010a0a030118081002080c0201102c000a04aa010caf2b87098614c0de819ac509a987e9a3ab06eaf4d5de97038dd7f8b6b901eeceaed3ef7cfeb0e8f138e7fef5bf228b98f9d90baeb2fdf30a8b97c2b508eea0c09103aeb2c0e702fa8aeadb02829ea6f151000501b6014bcefbdf27909d9514cfdbf70ae6dae905cbbb8314000501b6018f8be76fcc8d2599af22e6c916a8e90a92c7068ed103b0ed18000501b6013deb1ebf210caf07001a01b601ed010100000edb02000cbd2b95098614d7f9a488df09b3ceb3a6f106f2d38c82f503919a918cfb01f0dcbdbafd7e8befb7a339a8a781ed22b1e49adb0bbba1b3c90a96cd96af08f8a4c18303b299dce502fdb6eb810284c2d1a35a000601ba01a4c8cd27bcc2cf14e788950af2f88b05d1e4f913000601ba01ade575ccfd25c3bd22e6c916c28b0a9e85068ed103b4d717000601ba01b11ebf210cbd06001a01ba01da01020000010700810ed502000cc12b99098614deca9bdf8b09b6d0a3f18506f4ee899fd903929ae1a5d701f1a9d3fd817eb4a5f29f39bad785b122bce7b6b70bbef7e7bd0a99eee59b08fb93aeff03b3a4f78902feb18fd5028596949f0197cc9d914cbd839127c996bb14edddf90af6b7a705d3ccad02e0e6f70190dc8975ccfd25cfc122e6c916c9a70aa1a9068ed103b5e301d5b96fe73ec51ebf210cc10bc90a950983038101e701a5694d372321150f0b07050301130ed4010201bd00370101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1481,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xedb0200051b01d70219181f08021f131405050a050ed5020300000ecd1600050601cb0100050601c50100050601bf0100050601bb0100050601b30100050601a701000506018f010005060187010005060183020100000e810700050601e50100051e01e1021d025608060d0c1102020309040404041200061e01df0100051e01d50205030502190f0d390f111307020f00051e010200000dc9020100000dc7020301072037020318150c08030102010110050dc502032200430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block79 (.nil))
      32 207 0x109702090906301601010c0c1d0402040207120006019c01108f02000506018b0201000010850700054e01f902312a010303020f0106010a050ff71000053301e302402d02040204030b1e070208040102081200055d010fcf020514051818710502110716021610000545010fcd020300000fc10800050601ad0100050601a301000506019d010005060193010005060187020100000f81020100000ef502211b3f010104031c210618000501010618010eef02152f190601130201010129070d08030110050216003d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1481,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xedd0200052101d702030204020209101a187106010828110810050ed51600052701cf0100050601cb0100052101c702060d0804300d0702010134090301070110050e150005018b010ebf0200050601bb0100050601b50100050601a701000506018f010005060187010005060183020100000e810700050601e70100051c01e10218182d100209170103060707010f00071c01df0100051c01d502090b10142d1b080d1009010203010e050200000dc9020100000dc70215042b21030d04030301180709010e09080112050dc502033600430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block81 (.nil))
      32 242 0x10970212040201103813020101161407090404060215000501d1011091023f01050a110e0a1811071817011107011005108f02030000108d0201000010852300055401f9021206370903020201180a0e090108040310050ff71600053301e30204070306284802120303090404080e050200000fcf020c0d0103035c0201101e010101110501010112050fcd020300000fc13400050601ad0100050601a301000506019d010005060193010005060187020100000f81020100000ef5020a0718472e010108010107050101010110050200000ef10204041b0f01160a0d040301010111190709101205023b003d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1471,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2933 0xeeb02000cbd2b8b098614c688db86d909abbe928ed706ecd89eacf3038ebfb0da9d01ef8cb6e9ab7d9ef286b538f6e2b1bb229487eabd0bb1ada3bf0a8de7ae8908f8a4c18303afa2ba8302fdb6eb810282e1bcb555000601b601a4c8cd279ab3e914e788950af2f88b05ccf58f02fcb883018fb18374e7ab25c3bd22c8bf16c28b27000701b601b4d702000601b601b11ebf210cbd06001a01b601ea01000501b601e502000cc12b8f098614ccd3f5818d09aebdb597e306eef1a780af038fbf91dda101efd98ad1c77dc785c999398982c497229f81c2c10bb580c0eb0a918693fd08fb93aeff03b0acdbff02feb18fd50283b4b79954000601b601bd839127a6fcdd14edddf90af6b7a705cedafb02fdb1ff018fdeff74e7ab25cfc122c8bf16c9a727000701b601b5e302000601b601c51ebf210cc106001a01b601e401000504a301dd02000cc72b95098614d6c4dbf8db09b2fca9e5b506f296f3fdc90390fee3a1e701f0cc88adf17e83a2edaf39a4b2e0a122afb886c70bbabdaced0a95f4aceb08ffb9d3f903b1fc8ef902ffe8c6d30284b0efaf54000601b301e1daf727b9ea8b14f7decf0afbd69105d1b3dd02fee8f90190a3f974e7ab25e1c722c8bf16d49127000801b301b501000601b301e31ebf210cc706001a01b301dc01000604a301c92b97098614d9eaa8f5f509b4bbfba9fb06f3a3b8a7a70391bed3e3a901f0f2b2a1ff7e97accee139adc2e9cf22b4f4f2c90bbca6fbc30a97c3dfe50980f18af703b2c19ff70380a5d8fd0284daace150000501ba014cedf89927c08ec514fb89c10afdb5df05d2a6d302ffa5f70190baf774e7ab25e7c922c8bf16d7df28000701ba01b7fb02000501ba013eed1ebf210cc907001a01ba01d9010103000612f8010ed502000ccd2b9b098614e0b5c2f0a909b7bb9eb38706f5bcc0fae30392beb4e6ad01f1bf868a9b7ebfc091c539bfe2fcab22bfeecacd0bbffa98ef0a9ae2c5d90983dff8f303b3cbc1f303819ffdd10285ada7c555000601b60186b2dd27ccd7b91581dfa50b80f4fb05d48cbf13000501b60190e8f374e7ab25f3cd22c8bf16defb0f000701b601b98702000601b601811ebf210ccd06001a01b601d401000505cd01cd02000cd32ba1098614eaa6a9e7f709bbfa9380d906f8e28df7fd0393fe86aaf301f2b283e6c57efbddb5db39db9398b522d0a58ed30bc5b784f10a9fd0dec70988869ded03b59af4ed0382d7b4cf0286a9dfdb54000601b301ab8ac327dfc4e7158bdffb0b8693e505d6e5a113000601b301aded74e7ab2685d322c8bf16e9e50e000701b301bad902000601b3019f1ebf210cd306001a01b301cc01000605c701d52ba3098614edcbf6e59109bdb9e4c59f06f9eed2a1db0394bdf6ecb501f2d8addad37f8fe7978d39e4a3a1e322d5e1fad50bc7a0d3c70aa1a091c10989bdd4eb03b5e085eb038394c6f90286d39d8d50000601b301b7a7e527e5e9a1158f8aed0b87f3b305d7d812000605c10191c4eb74e7ab268bd522c8bf16edb30f000701b301bb9f02000601b301a91ebf210cd506001a01b301c901010000000cdb2ba9098614f7bcdddcdf09c1f8d992f106fd949f9ef50395fdc8b0fb01f3cbabb6fd7fcc84bba339ffd3bded22e698bedb0bccddbfc90aa68eaaaf098de3f9e503b7afb8e50384cbfdf70287cfd5a357000501b1014ddbffcb27f8d6cf15998bc30b8d929d05dab0f914000601b10189e574e7ab269ddb22c8bf16f89d0e000701b101bcf102000601b101c71ebf210cdb06001a01b101c1010005048e01b502000ce52bb3098609c9b6f0e9cf0782d2f4efcb0398bcfaf8c501f58afcfbc30180b0b5a29d3aada3ecd32381c8dae50bd5edc8f70aae9ba9910994f98cdb03ba898ddb0386fdd9c902899f889d0196c99ab74e9991f528988cf115a9e1fd0b95f0a305deefc768000501b00192fcdb74e7ab26bbe522c8bf178aa30f000701b001bfcf02000501b0013ff91ebf200ce507001a01b001b4010200000e9d02000cf92bc7098609d8b3a0978b078dd0a090f7039dbbe087d901f88aa084cf0181f996f0913b88c4ca9f23b8a992f90be88ddbd30abeb5a6d509a3a3b2c703bfbcb7c7038be190ed028cbdee917a84ec9f59000501ad01adb4a703000901ad0191f1a103000501ad0194e2c774e7eb26f7f922c8bf17aeaf0f000701ad01c58b02000601ad01dd22bd200cf906001a01ad019c01000502dd010cff2bcd098609dcf294e4dd0790f5ed8e91039efbb1cc9f01f8fd9de0f90182b5b494a73ba3f4e6a923c8dfd6ff0bedcac7d50ac3a3bfc309a7c9d7c103c18beac1038d98c7eb028dbaa6a77abdb4a950000501b001bf97e103000901b00194a29703000601b001a7c1759dfd2789ff22c8bf17b9990e000701b001c6dd02000501b00140fb22bd200cff07001a01b00195010100000e9102000d832bd1098609dff1b7ede907938ef5e1cd039ffb92cfa301f9c9f1c9950182ddc7d78b3bb694f98523d3d9af830bf19de5810ac6c2a5b709aab8c5bd03c2968cbd038e92ecbf028e8da18b7ae38f8559000501ad01cb84dd03000901ad0195edbb03000601ad01d5bd75c28927968322c8bf17c0b50e000701ad01c7e902000601ad018f22bd200d8306001a01ad019001000605ab01852bd3098609e1b189b2af07949bba8bab03a0bb8390e501f9f09bbda30182f1d1b8bd3bbfa582b323d9969b850bf387b3d70ac891d8b109abeffcbb03c2db9dbb038ecffee9028eb6debd7af5fcb346a294ef26d0fb9b57000901aa0196d38d03000501aa0195ecbb75d48f279c8522c8bf17c4830f000701aa01c8af02000501aa01419922bd200d8507001901aa010e8d020005059c01f302000d9d2beb098607a1b1ee809303a6b9c9a2fd01fdbc92aecb0184e2c6c9953cace5f2db249af0ab9d0c88fae3df0adbcabbe909bd8990a303c998e9a30394addae10292a8bf957cd89cdb4d000501aa0198898303000901aa01a096e503000601aa0180a377acd727e49d22c8bf17efab0e000701aa01cef702000601aa019122bd1f0d9d06001a01aa01f201000501aa01ef02000da12bef098607a3caf6d3cf03a7b9aaa68101fe88e696e701858ada8bf93cbf8685b724a5ea83a10c8cce818b0adee9a1dd09bff7fe9f03caa38b9f0395a7ffb501f397ffd37cfdf7b74d000501aa01a3f5ff03000901aa01a1e28903000601aa01ae9f77d0e327f0a122c8bf17f6c70e000801aa018301000601aa01a522bd1f0da106001a01aa01ee010200000ded02000da32bf1098607a4d7bafdad03a7f99ae7c301feaf908af501859ee3edab3cc8968ee524aba6efa30c8eb7cfe10ae0b8d4d709c1afb59d03cae89c9d0395e591df01f3bcd7b97d90e4e546a294ef27a9ecbd1394fa870a84f0d905a2c7db02deb6810198c59d77e2e927f6a322c8bf17fa957b0007019e01d0c9020006019e01af22bd1f0da306001a019e01ec01000503d8010dad2bfb098603aab8cdaf8d01ffeee1cfbb01868394d4a53cf5e6bdcb24c6d78bad0c97c7d98f0ae8c5d3b92c0006019b01cdc1f193040006019b01c5e5b0bf040009019b01969b8f0d97e9d1070005019b01cca8b90199b8930187dab15bdbbf2894ad188c9b140007019b01d3a7020005019b0142e122bd1d0dad07001a019b01e1010100000dd502000db92c8709860281d4dd888f0186fbcf9cd13dacc6f5df24e7c493b90ca2c1b1930af2a285952f0006019f01d0e0d787040007019f0194de81030009019f01aceb93030009019f01cfc695019ac2870188d4ad5bdbbf28b8b918a1ef140007019f01d6cb020006019f019d22bd1c0db906001a019f01d401020000010700810dd302000dbb2c8909860281fb86fc9d01878fd8fe833db5d6ff8d24ed80ffbb0ca4aaffe90af3f1b88f089e80b98103d1a5e88502dfaae8ab01b0aef8935fe8e2a33298b3bd19b0cde90dd88e8506b1d3ad03d08b8f019ad9850188e8d75bdbbf28bebb18a5bd0d8d8906f4f303d79101f1ab7eb543a722bd1c0dbb0bbf0a950983038101e701a5694d372321150f0b07050301130dd2010201a200430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1471,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block83 (.nil))
      31 2606 0x90f183b0105040201160d0f070604010401120000000a050a1818183a0d010c0801010101011027000703a201010700810000000bcf2a9d09861ff1c2b28bc51390f4d1a0c308d9928dd4cd06b0a6f0b5c102f38684c6ef01ded0b5f7a974ced999f73580eeaed91fe6f5b5cf0accfcbcc509b4d8bbd308a9bbf0f10391c893f102e393fafb01f0f88bf76dc29cd94783feff24c0def313afd1970a92edc9059bc4b576000601b801c0f168e9ed22f8cf22c8bf14fbc909c3e7068ed10396cd17000601b8018b1ebf220bcf06001a01b801a101010000000bd12a9f09861ff78187dc9b13949a9e9ddd08dad1df999306b1b3b4df9f02f3c5f588b101def6dfebb774e2e2fba93589feb8871fecb2a1d10acee68b9b09b6a7eecd08aaf3a7ef03928da4ef02e3d18da501f1a1c9a96dd58a8747909ca124c783ad13b2fc890a94cd97059cb7ab75000501e60185d7ef68fbf322fed122c8bf14ff9709c5b9068ed103979318000601e601951ebf220bd106001a01e6019d010100002d1b140201010e130802020101010b0d180d0b01140000001a053b0f181b0a0a041305010c2a000a12e0010bd52aa309862081feb2fdc7139ae5b8989108ddd182a29f06b3ccbdb2db02f4c5d68bb501dfc3b3d3d3758af6be8d359c9ecae31ff7abf9d50ad2b9a8c709b9c6d4c108ade295eb039397c6eb02e4cbb1f901f1f4c48d6dfae4e347a8d6e524d3cca113b9d1ed0a988cb3059e9d976f000601bb0185eb699fff238ad522c8bf1586b309c8dd068ed103989f17000601bb01a91ebf220bd506001a01bb019501010000108b02000bdb2aa909862092bab3efc913a4d69f8fdf08e28ff6eff106b6f28aaff502f685a7cffb01e0b6b1affd75c793e2a335b7cee6ed2087e2bddb0ad7f694c909beb4edaf08b288bae50394e6f9e502e682e8f701f2f0fca36eb3aced47cdaecb24e6b9cf13c3d2c30a9dab9d05a0f5f978000501bb0186cae569d691239cdb22c8bf15919d09cdd3068ed10399f118000501bb013ac71ebf220bdb07001901bb01108a02000501bb01f502000be72ab5098620b3b2b5d3cd13b8b7ecfefb08eb8de08b9506bdbda4aaa902f984cad98701e29cace8d176bfceaacf35eeaf9f8120a8cfc5e70ae2efeccd09c8919f8b08bad584d9039885dfd902e8f1d6f301f4e9eccf6fa4bd814896de97258c94ab13d7d3ef0aa7e8f105a6a7bd72000501bc0187d4d96ac2b523c0e722c8bf15a6f109d7bf068ed1039d9518000601bc01831ebf220be706001a01bc01f401000501bc01df02000bf32ac1098620d4aab7b7d113cc99baee9708f48bc9a6b906c488bea4dd02fc83ede29301e482a8a1a577b888f2fb36a58fd79520c9bccdf30aede9c4d109d1edd0e708c3a1cecd039ba4c5cd02ebe0c4ef01f6e2dcfb5a000501bc0148e08de325b1ef8713ebd59b0ab2a6c505abd98114000501bc0188decd6baed923e4f322c8bf15bcc509e1ab068ed103a0b918000601bc01bf1ebf220bf306001a01bc01de01000501bc01d102000bfb2ac9098620eaa58dfaa913d9afeee2ff08fa8a8fb8d106c8bacfcbd502fe83afe89b01e59bcff1dd7888aff8c336c9cffccd20dfaffdfb0af58fffa909d8ab9ccf08c8ffaac5039db989c502edd58e9701f888d2c35a000601bc019182eb25cb80ef13f980e30ab9a4fd05afa4d913000501bc0189bac56bf6f123fcfb22c8bf15cafd09e7f3068ed103a2d118000501bc013be71ebf220bfb07001a01bc01d001000501bc01bd02000c872ad50986218b9d8fdead13ed91bcd29b098387f8d3f506cf85e9c689038182d2f1a701e781cbaab17980eac0ef3780b0b4e121809d86870b8089d7ad09e287ceab08d1cbf4b903a0d7efb902f0c3fc9301fa81c2ef5a000601b601dab2b725f0dbcb148d828f0ac3e2d105b4d69d13000501b6018ac4b96ce39524a18722c8bf15e0d109f1df068ed103a5f518000601b601a31ebf220c8706001a01b601bc01000501b601b302000c8d2adb098613f782a3c9e90987c6eda1c706d2abb6c3a30382c2a4b5ed01e7f4c986db79bd87e585379be0d0eb2190d3ca8d0b85c6c3af09e6f5e79908d5f299b303a2a7a2b302f1fbb39101fafdfb8554000501b60149ff8a9d2683c8f9149782e50ac981bb05b7aeff14000601b60189b36d99a724b38d22c8bf15ebbb09f6d5068ed103a7c717000601b601c11ebf210c8d06001a01b601b2010005049f01ad02000c912adf098613fdcdbdc49d098ac690aad306d4c4bf96df0383c285b8f101e8c19ceef779e59ba7e937ae80e3c7219bcda2910b8999e0db09ea94cd8d08d8e187af03a3b1c4af02f2f5d7e501fbd0f5e954000601b30197c4e1269091ed149dd8c90accc0d705b994eb13000601b301b7af6dbdb324bf9122c8bf15f2d709f9f9068ed103a8d317000601b301d51ebf210c9106001a01b301ac010005078b010c972ae509861487bea4bbeb098f8584f8a506d7ea8c93f9038581d6fdb701e9b49acba17aa1b8cbff37c9b0ffd121ac83e6970b8ed6ccdd09ef82e5fb08dd87aca903a580f7a902f4ad8ee301fccdadff51000601b601bc9cc726a2ff9b14a7d99f0ad1dfc105bbedcd13000501b6018bfca96df3c524d19722c8bf15fdc109feef068ed103aaa518000501b6013cf31ebf210c9707001a01b601a3010100000f9702000c9f2aed09861494d4d8b0d3099583cb8abd06dc9c9dbaf10387819983bf01eacdc29bd97af1dfd1c737edf1a58921c1f7969f0b95fd87b509f5c0b1e308e2e588a103a795bba102f6a1d88b01fdf3a3c75a000501b6014aed91cf26bc918314b584e70ad8ddf905bfb9a514000501b6018cd8a16ebbdd24e99f22c8bf168bf90a85b7068ed103acbd18000601b6019b1ebf210c9f06001a01b6019601000501b6019102000ca32af10986149b9ff2ab87099882ee93c906deb5a68ead038880fa86c301eb9a9683f57b99f394ab388091b7e521ccf0eea30b99d0a4e109f8df97d708e5d3f69d03a89fdd9d02f79bfcdf01fec69eab54000601b60185cc9326c8d9f714bbdacb0adc9d9505c19f9113000601b601869d6edfe924f5a322c8bf1693950a88db068ed103adc917000601b601af1ebf210ca306001a01b60190010200000f8502000cab2af9098614a8b6a69fef099e81b4a5e106e2e7b7b5a5038a80bc8ccb01ecb3bdd4ad7bea9a99f338a4d1dd9d21e2e49eab0ba0f6dfb909ff9ce3bf08ebb1d29503aab4a19502f990c68701ffec93f35a000601b601b6c19b26e1ebdf14c986930ae39bcd05c4eae913000501b6018de29574e7ab258dab22c8bf16a1cd0a8fa3068ed103afe118000601b601d71ebf210cab06001901b6010f84010200000eff02000caf2afd098614af81c09aa309a180d7aeed06e580c088e1038b809d8fcf01ed8091bcc97c92addcd738b6f1eff921edddf6af0ba4c9fce50a82bbc9b308eea0c09103abbec39102fa8aeadb0280bf8ed70196c99ab74bcefbdf26eeb4d314cfdbf70ae6dae905c6d0d502deb681018e909174e7ab2599af22c8bf16a8e90a92c7068ed103b0ed01d5b96fe73deb1ebf210caf0bbf0a950983038101e701a5694d372321150f0b07050301130efe010201ba003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1471,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 145 0xeed0200050601e70100050601df0100050601db0100050601d50100050601cd0100050601cb0100050601c30100050601b701000506019d010005060197010005060191020100000e8f0700050601f50100050601ef0100050601ed0100050601e30100050601d7020100000dd502100f020201114a020101240a020109030505010214050dd302032200430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1471,2,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block85 (.nil))
      34 160 0x10af0200053401ab0211010e0a15010b0c031502010c2402171200063501a3021e051732181812030102050a02080e1100051f019f020100001097020901021b150201110502019016020d0b011005020000108d2000050601f50100050601e10100050601d30100050601bf0100050601b50100050601af0100050601a5010005060199010005060193010005060187020100000f8102010900410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1471,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0xeed0200050601e70100050601df0100050601db0100051f01d70204030b24190c05020201013117020e050ed5020300000ecf1a00050601cb0100050601c30100050601b701000506019f010005060197010005060193020100000e8f0700050601f50100050601f10100050601ed0100050601e30100050601d7020100000dd5026d0402050b05382b1d1007020c050dd302031a00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block87 (.nil))
      34 165 0x10af0200053a01ab020c01010e08023013021315140a0203011200063a01a302110b3015030e0701010129060a01030403020102141700051e019f020100001099020a0610210d1e02010218160101090d031005020000108d1f00050601f70100050601e10100050601d30100050601bf0100050601b50100050601af0100050601a5010005060199010005060193010005060187020100000f8102010900410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block76 (.cons rankEight1155Head1301component_01Block75 (.cons rankEight1155Head1301component_01Block73 (.cons rankEight1155Head1301component_01Block71 (.cons rankEight1155Head1301component_01Block82 (.cons rankEight1155Head1301component_01Block80 (.cons rankEight1155Head1301component_01Block78 (.nil))))))))
      20 1920 0x171b060319140418370206040103010f00050fdb013a0e07011a3e0718191702020c0d000b07dc01cb2aa3098620829b87c99f139af6d1abf908ddd8eae5b706b3d29b8ed302f4c8a3ccbd01dfc4fbe18b758bdfa6d5359cce9d9b1ff7c8c4dd0ad2c2ec9f09b9cf8fa908a6cd82f503939aafe302e299d6a701f1f69cd50197e6b7a350d289c724d3ed8915ff8e9f0bc2cac106b8a991039294a9018686e375e1a768c5e122eccb22e6c914f4ad09c0c3068ed10395c1018f000501c00139f71ebf230bcb07001a01c001950101000001070081000bcf2aa70986208da1f9d99313a1c7c982a508e0dadbafcb06b5ed98abb702f5c8f3e59901e09292a38f75b495e1d135aefea0df2082cbe0b90ad699a09309bcf0de954d0007069c01a5ca87030007069c01c9dfd1030006069c01edf59b24e0c0f51686da930bc6c7cd0f0006069c019f950186b58706000a069c01e6c9020018069c011a01bc018d010103000506ce010604e001e5b2e18d13a4f084edbb08e29bd3d4d506b6fad6f9e902f6899bf1c701e0b8ddc49175c8b0ff8f35b896a2c120888daea70ad884ba8d09bec1c5cb3b000606ce0194eb979904000606ce01f2f3c18f04000506ce0150fbeb8524e6eaeb168ac08d0bc8c69310000506ce0193e4cb0186cc9907000a06ce01e6c902001906ce01c901001d04e001108302000506ce01ad0986209deca4f18113abc0fcc3e708e59dc49ee906b995d496cd02f789ec8aa301e185f4869575f0e7ba8b35cac6a685209390ca830adbdaee8109c1e394b740000606ce0195f6b1bd04000706ce01c7848b6edabc8507000506ce01f3bed703000906ce01a2e4b103000501d50186fabd03000706ce01e6c902001906ce01c901001803a50182010200001605040301010a240218050e05161a1104041218000809bc01f702000bdb2ab3098620aeb6d088ef13b5bab085a908e9e0ad8e8706bcbe9081e302f8cae4afad01e1f9d5e99b76adb992c535e68eabab20a3d5b3cd0ae19cbbef09c6d5cad946000606b10197c798f304000706b101c4a8c56f93b5ab07000506b10186bcb903000906b101a5bfbf02e0e6f70187bff30b000706b101e6c902001906b101c901001804f901f601000f09bc010b01ee01cf2aa909862092e8a1cf8913a4f1e0fc9f08e29cb7dbb106b6fba0a9b502f689bd9ebb01e0b8f1c5bd75c8bbbce335b89b84ad2088909c9b0ad885b48909bec2b1ef08a9bbf0f10394ebbba502e393fafb01f2f3d6e301989aebc750fbf2a124e6ee8f168ac2890bc8c79706bac5dd0393e4ef0186cca57689fb68e9ed22f8cf22eccb14fbc909c3e7068ed10396cd018f000601ee018b1ebf230bcf06001a01ee0189010100002b051830090c03171602010803010106051600051601200219010e0a1817010b01020a16020216011213000a07c1010bd12aab09862098acd4fbd713a89ae6978108e3ddd1adaf06b888f7b2ab02f6c9f0b9e501e0dfc3bca375dcda99bd35c1b4d1b3208dd2e4850ad9f0f6d709c093bdb108aaf3a7ef0395b194bb02e3d18da501f39dbfbd0198b585d95189eabf24ed9991168ea8d70bcac68906bbd4830394aab10186e3bb769ea568fbf322fed122eccb14ff9709c5b9068ed10397930190000601bb01951ebf230bd106001901bb011085010100000fff02000bd52aaf098620a3b5bbd4f313aeecf0ccc508e6e084d1ab06baa4a5c49702f7cad6f0b901e1ace7a9ef768597d2f135d3e7ebbf2098d7f3d90addc7fbf309c3b5d4b508ade295eb0396bcc6e702e4cbb1f901f3f190f16eedcdbf47a8d6e524f9ef9513b9d1ed0a988cb305a3d98379000601b80191e7699fff238ad522eccb1586b309c8dd068ed103989f17000601b801a91ebf220bd506001a01b801fe01000504c3010bdb2ab5098620b482d5dadd13b8e8809ceb08eba3d1c7a506bdcdaadef902f98bf0c2b701e2a0dd8ea176c1f3e8ff35efb4d2d120a99fcb970ae38ac3dd09c8a8f6fb08b288bae503988dd2a902e682e8f701f4eecaff6fa6d0d147cdaecb258cf09b13c3d2c30a9dab9d05a6b4cd6f000501b80187d7a969d691239cdb22eccb15919d09cdd3068ed10399f118000501b8013ac71ebf220bdb07001a01b801f301010000000be72ac1098620d59d89e6b113ccde9fbdb708f4aaebb39906c49fb594bd02fc8ea3e6b301e488c8d78577bbac959b36a6cea0f520caaefa930aee8fd3b109d28fbc8708bad584d9039bafe9ad02e8f1d6f301f6e9bf9b7098d6f54896de9725b2f2a713d7d3ef0aa7e8f105abebe175000501d30188e2ad6ac2b523c0e722eccb15a6f109d7bf068ed1039d9518000601d301831ebf220be706001a01d301dd0101000019052c021a1701160b0f0802070403011016000701c0010fc902000bf32acd098620f6b7bdf28513e0d4bede8308fdb2859f8d06caf1bfca8102ff90d78aaf01e5f0b49fe978b4e4c1b736dde7ef9920ebbea98f0af994e38509dbf6819308c3a1cecd039ed280b102ebe0c4ef01f8e4b3b7718add9948e08de325d8f4b313ebd59b0ab2a6c505b1a2f502e1a3f50189edb16baed923e4f322eccb15bcc509e1ab068ed103a0b901d5b96fe73bbf1ebf220bf30bcb0a950983038101e701a5694d372321150f0b07050301130fc8010201b900210101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1459,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1909 0xec902000ce52ba7098614f1f9d5c9ed09bfb7a6f38306fba8c798cf039592b7d18101f38b87e3e77faaaedef939f0acc2b722dd818ea10bc9d5da8b0aa3b2c0dd0994f98cdb03b6bbc09f0386fdd9c902878a8cf90195abfdcb4e9991f527ee91bd15a9e1fd0b95f0a305d8f09b6e000501b00191e39f73edaf26bbe522a4b3178aa30f000701b001bfcf02000501b0013ff92299210ce507001a01b001c801000504b901af02000cf92bbb098609cea4859a8f07869ab7828b039a8c81de8501f6879ad2830180f1bedbdd3acaedfb932393a8b0a50bdbe2e5b70ab3bbc8d109a3a3b2c703bbe9989b038be190ed028aa5c1dd7985b59353000501d90185adfb03000901d90191f1a103000501d90193c79b74e7eb26f7f922a4b317aeaf0f000701d901c58b02000601d901dd2299200cf906001a01d901ae01020000090704040625030d3e1c0e0401020e0000001c0304040e07121b03161a181301020327000b0ccc010cff2bc1098609d2dea1bfb90789bccbe1dd039bca8b959301f6f9a0a6a50181ad9d8dfb3ae681cc9523a3cde0f30be199f5d10ab8a4d7e709a7c9d7c103bdb6f2cd038d98c7eb028ba0f7fb79bdc29550000501b00196feed03000901b00194a29703000601b0018bcd759dfd2789ff22a4b317b9990e000701b001c6dd02000501b00140fb2299200cff07001a01b001a7010100000ea302000d832bc5098609d5dab4add5078bd3aef6e9039cc8e6e4c701f7c5a489910181d586da8f3af88ed7c123aebc81a70be4e9ab8d0abbc08ccb09aab8c5bd03bec08499038e92ecbf028bf39c8f79e2f5c159000501b001a2dfb903000901b00195edbb03000601b001b99975c28927968322a4b317c0b50e000701b001c7e902000601b0018f2299200d8306001a01b001a201000501b001a102000d852bc7098609d798bde4e3078cdee0c1af039d8894cca101f7eba5fac70181e8fbc0993b81959d9723b3f391c10be6d185eb0abd8de6fd09abeffcbb03bf84ccff038ecffee9028c9cae9979f5cf9753000501aa01a8cfdf03000901aa0196d38d03000501aa0194cfff75d48f279c8522a4b317c4830f000701aa01c8af02000501aa0141992299200d8507001a01aa01a001000501aa018502000d9d2bdf09860799e7b3bff703a380baa8d901fbb3bccbcf0183d7f589913bede3e19f23f588d3f90bfcadc6d30ad0b2a3d509bd8990a303c5bbb6c70394addae102908a87917bd6839f4d000501aa01ef93a703000901aa01a096e503000501aa0196e1c777acd727e49d22a4b317efab0f000701aa01cef702000601aa019122991f0d9d06001a01aa0184010200000e8102000da12be30986079bfe96d58303a3ff95f88d01fbffc0aebb0183ffded5a53bfff0eccb23fff6f4ad0bfffcfc8f0ad3cdd8b909bff7fe9f03c6c4c8930395a7ffb501f397ffd37bfbb6cb45d8e5a326faf3f35b000901d701a1e28903000601d7018f9377d0e327f0a122a4b317f6c70e000801d7018301000601d701a522991f0da106001901d7010e80010200001d3118060c0201190b0f070a03010315000505bd011702180a0e18060e02022a050508050203031213000b05bb01a32be50986079d89c89fc903a4bec3dfe701fca5c29ff1018493d3bbaf3c88f7b2a12485ae84c70c81e4d6ed0ad59bb2eb09c1afb59d03c78990f90395e591df01f3bcd7b97c8e90a145d8e5a32780e4991380f8db09fab38505a2c7db02dbc88d0197a5f977e2e927f6a322a4b317fa9571000701a701d0c902000601a701af22991f0da306001a01a701fd010100000df302000dad2bef098607a2c2c094a703a6fba8e6a901fde3cbd6ff0184f79bb9e13cb6988ecf24a0c1d5c90c8aeb9cc30add9ff6e53b000601a101c9dffcf704000601a101c496ecb304000801a10118fbf6c304000901a101c8c7e5019897f70187dab15bdbbf2894ad188c9b14000701a101d3a702000501a10142e122991e0dad07001a01a101f2010200000de702000db92bfb098603a9f7bbd4c501ffc7d6ffc30185eed89e9d3cecbfb0d324c18cb6e50c95d9bcf70ae6f29591350006019e01ccfbb1db040007019e0194de81030009019e0192aef7030009019e01cbe2910199a0db0188d4ad5bdbbf28b8b918a1ef140007019e01d6cb020006019e019d22991d0db906001a019e01e601020000000dbb2bfd098603aab6e9bc9f01ffedd8f0f9018682cd84a73cf5c5f6a924c6c3c6ff0c97c197d50ae8bfefc332000601c601cdbffac104000601c601b0aef89304000901c601968dd503000901c601cca6c30199b7c10188e8d75bdbbf28bebb18a5bd14000701c601d79102000601c601a722991d0dbb06001a01c601e3010100006407040401010348290717100202050110000000040201020308290c0568050e0418250d102a000a019f010dc52c8709860281abe2a8870186e69582d93da2e6d2d724e1d798810ca0c7ddab0af0c4b3bd0895b3ef8d03d096e6bf02dcbbfaaf01b1b1faed5f84dbc731e3ff9919a8e7ab0dc9e8c106aafdc903cefcbd019aa9bf0189cea95bdbbf28dcc518b7c30d8d8906edd703d9ef01efaf7db143d922991c0dc50bb30a950983038101e701a5694d372321150f0b07050301130dd901010195002b0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1459,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block90 (.nil))
      31 2397 0x10700810fc302000c912ad309862183f3b7d49f13e8deee98f90981889ae8b706cdcaa4ddd30380adb3cdbd01e6ceb8c88b78e6859fd536f499d49b20f8f5e5dd0afdd1f79f09dff2eca908d8e187af039ffbcee302f2f5d7e501f9ca95d55f000601b60197c4e125e8aa89149dd8c90accc0d705b3bcef13000601b601a5e36dbdb324bf9122a4b315f2d709f9f9068ed103a8d317000601b601d51ebf220c9106001a01b601c2010200000fb902000c972ad9098613f2c5acb7ef0985c2b78de106d0ecb9bda50381ebbd84cb01e7c0be9cad79a1e3d1f3378fada59d21899b96ab0b838987b909e4dbfbbf08dd87aca903a1c9a99502f4ad8ee301fac5cbf35a000601b301bc9cc725fb83df14a7d99f0ad1dfc105b692e91300050782018aea956df3c524d19722a4b315fdc109feef068ed103aaa501d5b96fe73cf31ebf210c9724001a01b301b80100060ee6019f2ae1098613ffcdffb6b7098bbadcea9906d599ffe7bd0383e8f4a3b301e8d8c5e28579f1b6ea9b37b3c7bbf5219ef7d7930b8aa7f2b109eb92e58708e2e588a103a3dbccad02f6a1d88b01fbea949b50000501b3014aed91cf2693fba714b584e70ad8ddf905b9dae102f5a5a1018bc5ad73edaf24e99f22a4b3168bf928000701b301acbd02000601b3019b1ebf210c9f06001a01b301ab01000601b301a32ae50986148692a8f5db098eb6efd8b506d7b0e2fcc90384e7cff2e701e9a4c9c4f17a99a0b6af37c5d4c7a121a9e5f7c70b8df7a7ed09eeae99eb08e5d3f69d03a4e4ddf902f79bfcdf01fcbcb8af50000601b30185cc9326a0b78b14bbdacb0adc9d9505bbbedd02f69f9d018bf2f973edaf24f5a322a4b316939527000701b301adc902000601b301af1ebf210ca306001a01b301a501000601b301ab2aed098614939afbf4a30994af95b4ed06dbdea9a6e10386e58791cf01eabcd18ac97ae8f3ced737e9eeddf921bfc2b8af0b959692e509f4e583b308ebb1d29503a6f7819102f990c68701fde180d750000601b301b6c19b26b9aed314c986930ae39bcd05bf86d502f89395018cce9173edaf258dab22a4b316a1cd27000701b301afe102000601b301d71ebf210cab06001a01b301990100050dd9010caf2af109861499dfa5b3c70997aba8a38906ddf58cbbed0387e3e2e18301eb88d4edb57b90dd9aeb37fbfbe9a521cab0d8e30b98e5c8a109f880b89708eea0c09103a88092dd02fa8aeadb01feb3a4eb51000501b6014bcefbdf26c5eab714cfdbf70ae6dae905c0ead102f98d91018cfbdd73edaf2599af22a4b316a8e928000701b601b0ed02000501b6013deb1ebf210caf07001901b6010f93020005039101ff02000cbd2aff098614b0ceb6d18509a1ddeaa4eb06e5c4e7c5d7038b9fa3b6f901ed92e287af7c9c8ee5b138bba9d0ff21f0b2ca990ba5bbc3b30a83a0b0f508f8a4c18303abe090a702fdb6eb810280d3a3b154000601db01a4c8cd26f1bbd514e788950af2f88b05c788c313000601db019ba773edaf25c3bd22a4b316c28b0e000701db01b4d702000601db01b11ebf210cbd06001a01db01fe010200000302010202010116055c0436254c01191000000002121a031973050f01390a24000b039901c12b83098614b792e090a909a4d9fd938706e7dbcadae3038c9dff86ad01eddee5ea9b7cc3f8b1c538cdb6dcab21fba0eacd0ba98af8ef0a86bbe5d908fb93aeff03ace9a1f302feb18fd50281a5c7c550000601b601bd839126fdf7b914edddf90af6b7a705c8ecbf13000501b6018ec8f373edaf25cfc122a4b316c9a70f000701b601b5e302000601b601c51ebf210cc106001a01b601f9010005039901f102000cc72b89098614c0f99eaf9f09a99499b8b106eafddfbab5038ddc88bdbb01eed0ebbebd7cffd6e3e338e8caadad228bc69b9b0baec289890a8ba4f4ef08ffb9d3f903aeb6fca502ffe8c6d30282a0fde354000601e301e1daf72790d18f14f7decf0afbd69105cbc2b913000601e3018da573edaf25e1c722a4b316d4910e000801e301b501000601e301e31ebf210cc706001a01e301f00102000015023001200902020315031f0b040102100000000d03052a0618120201010101031513110c01122c000b05fc01c92b8b098614c49bb38ef109aad2a2efbf06ec899184fb038e9bb6a59501eef6edaff37d93cbc9ed38f1d0f3832290fdabb50bb0a9e3e70a8cf2cfa10980f18af703aefbc58b0380a5d8fd0282ca8fed50000501b6014cedf8992796ef8114fb89c10afdb5df05ccb4b714000601b601a48b73edaf25e7c922a4b316d7df0e000701b601b7fb02000501b6013eed1ebf210cc907001a01b601ed010100000ee902000ccd2b8f098614cadfdcce9509adceb5dddb06ee9ff49a87038f9a91f4c901efc2f192df7dbbb596813983ddfeaf229bebcbe90bb3f999a30a908e84850983dff8f303b084d6d703819ffdd102839cb4815a000601ba0186b2dd27a3aae51581dfa50b80f4fb05ce98b313000501ba018fd1d773edaf25f3cd22a4b316defb0f000701ba01b98702000601ba01811ebf210ccd06001a01ba01e801020000010700810ee102000cd32b95098614d4c69aed8b09b288d2838506f1c288f9d90390d89babd701f0b4f6e7817df793c89f399ef1cfb122ac90fcb70bb9b0a9bd0a94f7939b0988869ded03b1d2b1890382d7b4cf028497ea9f5e000601b301ab8ac327b684bb158bdffb0b8693e505d0eead13000601b301968973edaf2685d322a4b316e9e50e000701b301bad902000601b3019f1ebf210cd306001a01b301e001020000000cd52b97098614d7e8afccdd09b3c6dbba9306f2cdbac49f039197c993b101f0daf8d8b77e8b88aea939a7f8958722b1c88cd10bbb98849b0a96c4edcd0989bdd4eb03b296f9ef038394c6f90284c0fca957000601d901b7a7e527bca2ad158f8aed0b87f3b305d1e0ab13000601d901acef73edaf268bd522a4b316edb30e000701d901bb9f02000601d901a91ebf210cd506001a01d901dd0101000004163716010116020f0801190c00000010020f0e011e4824040305010c22000a01ba010cdb2b9d098614e1ceedebd309b880f7dfbd06f5efcfa3f10392d5d2cabf01f1ccfeacd97ec6e6e0c739c38be68922c1edbd9f0bc0cf94b50a9badfce3098de3f9e503b3e4d4a10384cbfdf70285bcb2c70195abfdcb4ddbffcb27cefc8315998bc30b8d929d05d4b6a502dbc88d0190f1a173edaf269ddb22a4b316f89d0d8d8906edd703bcf101efaf7db13fc71ebf210cdb0bb30a950983038101e701a5694d372321150f0b07050301130ed5010101b000350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1459,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xefb020d03020710041c2601021f180c02010202020202141800051e01f30100051e01ef02081106120c0c16151d18040902020404101300052c01e90100050601e10100050601df0100052001d70208010102011818130455120a0104350a0508121500052001c90100050601b10100051a01a9021615031408183021040a010d00065a010ea50200050601a1010005060187020100000e810700052201ff02130501090f4301020101010e0a2401060202010114050200000df51d00050601e70100050601e5020100000ddb02441b21210407080c11140b010c05021700430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1459,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block92 (.nil))
      36 226 0x10c70200051c01c3021104010112071602121e300d0a020e0502000010bb1700050601b70100050601af0201000010a5021c120202021b061002080e0101010e0510a302030000108d2000050601f70100050601e90100056501d5020f020202010101480e03010302011806100101150101010118050fd31e00051b01cb0201011f0e08061015030201013013020410050fc91600052101c502210101011206180e130602030101010116190115020216050fc3020300000fbb2200050601ad0100050601a701000506019b010005060195020100000f8102010900450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1459,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0xefb020118100804141302010101290403090703020301141800051c01f30100051c01ef020e0103012a211c151802010908081000063b01eb0100051f01e30213010103301f0a1f1403011001080e050ee1020300000edf1a00051c01d7021409190d0d250406161b090806020e1100052601cb0100050601b10100052001a90205040101020231701305070909280b03010114000532010ea50200050601a3010005060187020100000e810700052001ff02100504062931030201081f03040c070601021400052c010df50200050601e70100050601e5020100000ddb0212060107410c010403020110051c090701081205021d00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1459,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block94 (.nil))
      36 237 0x10c90200051e01c502190207100b0e15021918020706060103100502000010bd1900050601b90100050601b10201000010a502120701040211160f121701181601011006010101140510a302030000108d2600051f01f902301602250b0a0e10080f010503010e050ff71400052301e90100055501d502070f021804250401010d0c18050b0601010112050fd31800051901cb02170601310129130c0b0a03050f050e050fc91400051901c5020a0701030318060634380e0306020e050fc3020300000fbb1a00050601af0100050601a701000506019b010005060195020100000f8102010900450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block91 (.cons rankEight1155Head1301component_01Block93 (.nil)))
      27 2142 0x10dd0201040007099901db02000bbf2a8109861fa4d583a29112e2e69bc7d708c4979894f906a0f7b3ed9d02ec87ddb1d301dab7eb9de572b5d0c6bb34818dabd51f9aa1cdb30ab3b5ef91099e80f2a7089e80b981038a80a68d02dfaae8ab01ecb3b0bb0196c99ab74ee6bae923e8e0c715beed910ba0f68f06b1d3ad0388fda70182ff8d74e7ab67d9bd22c8bf22a4b314ded909b6d7068ed103929d0193000601b801bb1ebf230bbf06001a01b801da010006099501c92a8b09861fbff1dae9e712f39183a5f108cbcdc7a8bf06a6b0abe1fb02eec4c2b89501dbf5f4d4f3739998c4ed34aeae88831fb5b59eb50abcbcb4e709a685b6a108a595cbf7038cd7928b02e1dcc3fd01ee818aed6c97e28346dfa7992487f68113a5d0c10a8dcedf0593b5b76e000501e20183f18b68b3db22e6c922a4b314f0df09bef1068ed10394fb18000601e201ed1ebf220bc906001a01e201c501010000090b010f2314011a012c020f010c0e0000000305091d09012d021915020f08030e26000a0f8b010bcb2a8d09861fc5aad2dec512f6b39885c308cd8bd0dfcd06a7bbddacc102ef83f09fef01dc9bf6c6a973ad8daaf734b7b4cdd91fbaecaecf0abea48fc509a7d390d308a6cd82f5038d9bdaf102e299d6a701eeaa9cf76caabbd946ebc4bb248e93f313a8fbb30a8faead0594a7b56f000601b80187f168c5e122eccb22a4b314f4ad09c0c3068ed10395c117000501b80139f71ebf220bcb07001a01b801c101000601b801cf2a9109861fd09cc2c88112fcf7c1c4e708d087e3cde906a9d2c0c1cd02f082cbefa301dce7faa99573d4f6f78b34c9c1d9851fc5dacf830ac1f3c58109aaeec5b708a9bbf0f1038ea4ecbd02e393fafb01eefcc18b6ccfef854783feff249acfd713afd1970a92edc905968bb16e000601b801b5bd68e9ed22f8cf22a4b314fbc909c3e7068ed10396cd17000601b8018b1ebf220bcf06001a01b801b901000601b801d12a9309861fd5d5babcdf138099d6a4b908d1c5ed84f706aaddf28c9302f0c1f9d6fd01dd8dfc9acb73e8ebdd9534d2c89edb1fcb91df9d0ac3db9fdf09acbc9fe908aaf3a7ef038ee9b5a302e3d18da501efa5d3956ce2c8db47909ca124a0edc913b2fc890a94cd970596fdaf6e000601b801cca368fbf322fed122a4b314ff9709c5b9068ed103979317000601b801951ebf220bd106001a01b801b5010006068101d52a9709861fe0c7aaa69b1386ddffe3dd08d4c1fff39306acf4d5a19f02f1c0d5a6b101ddd9fffdb77490d5a9a934e4d5aa871fd5ffffd10ac7aad59b09afd7d4cd08ade295eb038ff2c6ef02e4cbb1f901eff7f7a96d87fc8747a8d6e524ada9ad13b9d1ed0a988cb30598e1ab6e000501d30184f9ef699fff238ad522a4b31586b309c8dd068ed103989f18000601d301a91ebf220bd506001a01d301ad010100001304011020020c020a0b0805181818011016000706800110a302000bdb2a9d09861ff0f29284b51390c4be82d308d8fc9c98bd06b096ea80f102f2fededdbf01decc85d1d974ccb3dbc734ffe8fb891fe6a5b09f0acce1e5b509b4c0e3e308b288bae50391c0a1a102e682e8f701f0f3adc76dc0898947cdaecb24c0838313c3d2c30a9dab9d059bb7a573000501b90185bea169d691239cdb22a4b315919d09cdd3068ed10399f118000501b9013ac71ebf220bdb07001a01b901a201000507d1010be72aa909862091c7e1c0e913a491bac0bf08e1f0d4e39106b6db93c09502f5faf1cbdb01e0b090fa9d75c3f0c08335b6909d8d2086f091bb0ad7d085e909be93828f08bad584d90394dbd68502e8f1d6f301f2ea9a8357000601bd0196de9724e5b6af13d7d3ef0aa7e8f105a0e39913000501bd0186c7856ac2b523c0e722a4b315a6f109d7bf068ed1039d9518000601bd01831ebf220be706001901bd01108b0101000001070081000bf32ab5098620b29db0fd9d13b7deb6feab08eae58dade506bd9fbcffb902f8f784b9f701e2949ca2e176bbada4bf35ecb7bf9120a7baf2d70ae2bea69d09c7e5a0bb08c3a1cecd0397f78ae902ebe0c4ef01f4e186bf62000501b90148e08de3258ae9db13ebd59b0ab2a6c505a68f8d14000501b90187cfe96baed923e4f322a4b315bcc509e1ab068ed103a0b918000601b901bf1ebf220bf306001a01b901f501010000000bfb2abd098620c88190d09513c4e789fcf308f0ddb38a9d06c1cd83a9d102faf4bbd8df01e3aca3e8b9778b80bce73690d1d5e920bd97b3bf0ae9dd919509ce9c8a8308c8ffaac5039a89ae8102edd58e9701f685cee75d000601d2019182eb25a3e1a313f980e30ab9a4fd05a9d78513000501d20188ab816bf6f123fcfb22a4b315cafd09e7f3068ed103a2d118000501d2013be71ebf220bfb07001a01d201e7010100001a030202035904020a1a220102010e14000801d001d302000c872ac9098620e8d6e08cc913d8b486badf08f9d1ebd4f106c891ace8f502fdf0cec6fb01e590af90fd7882bda1a336c6f8f7ed20dde294db0af4cbb1c909d7eea8af08d1cbf4b9039da4e2e502f0c3fc9301f7fcbba35a000601d001dab2b725c994cf148d828f0ac3e2d105af82f913000601d001b3e56ce39524a18722a4b315e0d109f1df068ed103a5f517000601d001a31ebf220c8706001a01d001d201020000060904010b0c1d14172c1d010c12000701c1010fc902000c8d2acf098620f981c7eae313e29ac4d9d508fe8c87fa9b06cbb3c1c8c702ffaed7fe8901e682b4e59f78be9bd3c136e28cc8ef20ee87c5a90afa82c1e309dcd7b7c508d5f299b3039ef2bd9702f1fbb39101f8f7f1c10195abfdcb49ff8a9d25dbeea5149782e50ac981bb05b1d8f302dbc88d0189f8976d99a724b38d22a4b315ebbb09f6d5068ed103a7c701d5b96fe73cc11ebf220c8d0bb30a950983038101e701a5694d372321150f0b07050301130fc8010201ba002f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1453,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2470 0xeeb02000cd32b8f098614c9d693afd509ad8ff1c49b06edf286bac7038f85a5ec8901efb6b0a79f7db4eed1c13980e0eaef229a86f3a90bb3acfbe30a8fcaadc50988869ded03afee8f970382d7b4cf02838eefc155000601b301ab8ac327a1a4a5158bdffb0b8693e505cdf2f313000601b301ca9773b0b12685d32292ad16e9e50e000701b301bad902000601b3019f2287210cd306001a01b301ea01000605cc01d52b91098614ccf6cc80c309aecd96f4cd06eefceed5c1038fc4b2a6ef01efdc9e97a97dc8d8f9f73989e2ced9229fbb95cf0bb593dcc50a91979bd30989bdd4eb03b0b2b3f1038394c6f90283b7ebf750000601b301b7a7e527a7bef3158f8aed0b87f3b305cee4b513000501b3018fe0f173b0b1268bd52292ad16edb30f000701b301bb9f02000601b301a92287210cd506001a01b301e701000508a3010cdb2b97098614d6d7f5f38d09b3858785e306f29da7a6af039181d7d7a101f0cde7e7c77e8497f39939a4e7fa9722afd7fcc10bbac7feeb0a95fde5fd098de3f9e503b1ffa1ff0384cbfdf70284b2e19951000501b6014ddbffcb27ba8edd15998bc30b8d929d05d1b8fb14000501b60190a4ff73b0b1269ddb2292ad16f89d0f000701b601bcf102000601b601c72287210cdb06001a01b601df010005049301d302000ce52ba1098614e6fa9187b309bab7c1f7dd06f7d3b0ad910393bd95fd9f01f28b8d97f97ee7abbda739d1f0eda922cadda7ff0bc3c9e2d50a9dfe8cc30994f98cdb03b4d4d9c10386fdd9c90285ffcfa70194ddaf954e9991f527d993e315a9e1fd0b95f0a305d5f0c56d000501b0019196c173b3af26bbe52292ad178aa30f000701b001bfcf02000501b0013ff92287210ce507001a01b001d2010200000eb902000cf92bb5098609c99cb7dbd10782bfc2bad50398b492c99b01f585d7f8dd0180add2d1c33aac82d3cd2380e7fefb0bd5cdaaa90aadfed9cf09a3a3b2c703b9ffc8c5038be190ed028999abc378c5d9cd45b48dbd25f1aae561000901ad0191f1a103000501ad0192f9c574e7eb26f7f92292ad17aeaf0f000701ad01c58b02000601ad01dd2287200cf906001a01ad01b801000502dd010cff2bbb098609cdd4a7ece70785dffb8bc30399f1b7f9cd01f5f7a1c8fb0180e991cae53ac787ff8b239184e5ed0bdb81cccf0ab2e5a3f909a7c9d7c103bbccb6d3038d98c7eb028a94a0e578fdc98b50000501b00182f2b303000901b00194a29703000601b001bdd3759dfd2789ff2292ad17b9990e000701b001c6dd02000501b00140fb2287200cff07001a01b001b101000505d701ad02000d832bbf098609d0cef2cdcb0787f5cbc1b7039aefd0ef9901f6c2fda98f018190e69bd13ad98bc6df239bedaab90bdecf8e930ab5ff809509aab8c5bd03bcd58087038e92ecbf028ae699d179a2e8df53000501ad018ecce703000901ad0195edbb03000501ad0193eb8775c2892796832292ad17c0b50f000701ad01c7e902000601ad018f2287200d8306001a01ad01ac0100050c97010d852bc1098609d28c97fdfd078980b3dcb1039baedda9ff01f6e8eb99990181a4d0c4873ae28daac923a1a1ccdf0be0b5eef50ab7cbeea309abeffcbb03bd99a4e1038ecffee9028b8f968779b5b8c950000501a70194ba8103000901a70196d38d03000501a7019481e175d48f279c852292ad17c4830f000701a701c8af02000501a70141992287200d8507001a01a701a901010000000d9d2bd90986079682969fe903a1a3f2ebc701faaf91da91018392cca98f3bcea2d8c123e294e8a70bf686f88d0acae697cb09bd8990a303c3ccdd990394addae1028efaeb8f7b94f6c150000501d301dad8b903000901d301a096e503000601d301929977acd727e49d2292ad17efab0e000701d301cef702000601d3019122871f0d9d06001a01d3018d010100002b0a0b0d060c040119170f0505010e0000000f0202051f24060c0301010a3a0401011028000b038101a12bdd0986079897e6d5dd03a2a28be19301fafaedbaa50183baa0f9fb3be0a6a09523ecfdacf30bf9d4b9d10acdfff3e709bff7fe9f03c4d5a6cd0395a7ffb501f397ffd37bba969549000501aa01e6b2ed03000901aa01a1e28903000601aa01bfcd77d0e327f0a12292ad17f6c70e000801aa018301000601aa01a522871f0da106001a01aa0189010100000e8702000da32bdf09860799a2cef0d703a2e1989bf901fba0dbaaaf0183ce8ba2b13be9a883ff23f2b1cf990bfbbb9ab30acfcce1f509c1afb59d03c599cba70395e591df01f3bcd7b97bcce5ff45b48dbd26eca08712f6f88509f5949b05a2c7db02da91930196d6a777e2e927f6a32292ad17fa957b000701d401d0c902000601d401af22871f0da306001901d4010e86010200000801031d3c0301031206060f0208110110000000160209091f18120102020112220e01030201122d000a069d010dad2be90986079ed8d7f7b903a59cd6c1f701fcde80dae10184b19eecbf3c96b0f791248db6fad70c84bcfe9d0ad7cd88bb32000601a101c7ef82e904000601a101c3afcaad04000801a10118eee49d04000901a101c6d7bb0197c7e90187dab15bdbbf2894ad188c9b14000701a101d3a702000501a10142e122871e0dad07001a01a101fb010100000def02000db92bf5098603a897a1a2db01fec193fb9d0185a89cdf833cccbbce8d24adf0c8bb0c8fa5c2e90ae19a9d8f35000701a10188df8503000701a10194de8103000901a1018590e903000901a101c9f08f0198d0850188d4ad5bdbbf28b8b918a1ef14000701a101d6cb02000601a1019d22871d0db906001a01a101ee01000501a101ed02000dbb2bf7098603a8d6adddc101fee781eba70185bc8787b93cd5bdb1f724b3a4eae10c918ca3cb0ae2e78b9d2f0006019b01cbcd83df040006019b01b0aef893040009019b0188edcb030009019b01cab49d0198e6df0188e8d75bdbbf28bebb18a5bd140007019b01d791020006019b01a722871d0dbb06001a019b01ec010005019b01e302000dc52c8109860280a4a79bd901869f9ad1c73d82c6a58924ceaa969f0c9a8e87b50aeae7b1e3290006019501cea2bba1040006019501b1b1faed0400090195019bbdb5030009019501cd88e30199d8a10189cea95bdbbf28dcc518b7c3140007019501d9ef02000501950143d922871c0dc507001a019501e2010200000ddb02000dcd2c8909860186eec3f39f3da6cdb4b124e3fb9fb70ca1a98abd0af19aea9b08918dca9303d0b3ce8902db84c3b101b29ae3b55ed2d89931c9e58719aab0bd0dc2d5df06a7d2d703cf999b019ab389018a9fd15bdbbf28f4cd18c5fb0d8d8906ea8903dc8701eeb17cef448122871b0dcd0bad0a950983038101e701a5694d372321150f0b07050301130dda0102019800370101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1453,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block97 (.nil))
      31 2579 0xbf32aaf098620a196ede08313adc0f586b508e691efb1bb06b9eafcace702f7b0cfe5e901e19d96a3bf75fcffbda135d08bb38f2096ba85890adce8d78309c2e188a508c3a1cecd0396a0adb702ebe0c4ef01f3e09ba158000501b90148e08de324f7a78513ebd59b0ab2a6c505a3aa9314000601b90188b76baed923e4f32292ad15bcc509e1ab068ed103a0b917000601b901bf1ebf220bf306001901b90110810200050f8e010bfb2ab7098620b6ef91fb8b13bac2d7c9ed08ec8784f38306be969d98cf02f9ad81d18101e2b4cde3e776cca8def935f492c2b720ac8b8ea10ae483da8b09c994c0dd08c8ffaac50398b1c09f02edd58e9701f5848cf957000601bc019182eb259091bd13f980e30ab9a4fd05a6f09b13000501bc0187e39f6bf6f123fcfb2292ad15cafd09e7f3068ed103a2d118000501bc013be71ebf220bfb07001a01bc01f301000506c601df02000c872ac3098620d7b3c8a3d713ce85abaf8108f4f6e595af06c4d78ebaab02fca7ccb1e501e497e184a377c3a6d1bd36aa9d99b320ccc4dc850aeeec9ed709d2e1d5b108d1cbf4b9039bcb9cbb02f0c3fc9301f6f9f7bd5a000601bc01dab2b725b5b191148d828f0ac3e2d105ac99a713000501bc0188ebbb6ce39524a1872292ad15e0d109f1df068ed103a5f518000601bc01a31ebf220c8706001a01bc01de01000506c001d502000c8d2ac9098620e7d5e3b7fd13d7e6d5a1cb08f9aed5a6c506c7f7c78b9902fde4f1e29701e589aad4c177fee5cadf36c5a2c4f120dce1c2f70af4a0c0fd09d7c89fdb08d5f299b3039d988ac902f1fbb39101f7f4ecdf5a000501e90149ff8a9d25c880fb149782e50ac981bb05aeeded14000507f00189afc96d99a724b38d2292ad15ebbb09f6d5068ed103a7c718000601e901c11ebf220c8d06001a01e901d4010200000403090f1e1d0a011a1701070c0301021000000006030d02181e15051318181402030e28000501010607c6010000000c912acd098620f2c1f5c5c113dea7c6c3a708fca9a087a906ca8d97c18d02fee38ad7e301e5d586b4d578a6ba9bcb36d7a68cc520e7ca87c30af7ee82c109dae1fbf708d8e187af039ea0d3fd02f2f5d7e501f8c6e5cb5a000601e50197c4e125d4b697149dd8c90accc0d705b0d0f102f1faaf0189dcfd73b0b124bf912292ad15f2d727000701e501a8d301d5b96fe73cd51ebf220c910e001a01e501cd0101000006183407230218080502020202040e000000130301033122050602060a20130501011028000a0eac010c972ad309862182e490d9e713e888f0b5f10980e19098bf06cdadd091fb0380a0b0889501e6c6d084f378e1f994ed36f2abb88320f7e6eeb50afda2a4e709dfc8c6a108dd87aca9039fedc28b02f4ad8ee301f9c1daed57000601b601bc9cc725e7868114a7d99f0ad1dfc105b3a5b702f3b1a9018aa18b73b0b124d1972292ad15fdc127000701b601aaa502000501b6013cf31ebf220c9707001a01b601c3010100000fb702000c9f2adb098613f58ad2f9a90986d6a5da8706d1d8f0fde303829ce1f3ad01e7de87c59b79b1a2b6c53796b2c7ab218db7f7cd0b84bda7ef09e5fbfed908e2e588a103a1fed4f302f6a1d88b01fae5ccc55a000501b6014aed91cf25fff0b914b584e70ad8ddf905b6ebbf02f5a5a1018afbf373b0b124e99f2292ad168bf928000701b601acbd02000601b6019b1ebf210c9f06001a01b601b601000501b601b102000ca32adf098613fbcbc49b850989d0f0baeb06d3eec1b3d703839afae8f901e8a9e3a5af79d8f787b137a8b68eff2198a0bc990b888ae9b309e995daf508e5d3f69d03a3879ea702f79bfcdf01fbb7c5b154000601b60185cc93268ca5d514bbdacb0adc9d9505b8cec302f69f9d018ba9a773b0b124f5a32292ad16939527000701b601adc902000601b601af1ebf210ca306001a01b601b0010200000fa502000cab2ae709861488cda6debd098fc685fcb306d899e29fbf038597acd49101e9c19ae5d77aa8a0a98937ccbd9ea721adf1c5b10b8fa5ecbb09efc993ad08ebb1d29503a598b18f02f990c68701fcdbb7895a000601ba01b6c19b26a5908d14c986930ae39bcd05bc94cb13000601ba01848f73b0b1258dab2292ad16a1cd0e000701ba01afe102000601ba01d71ebf210cab06001a01ba01a401000805d6010f9f02000caf2aeb0986148f8e9880990992c0d0dd9706daafb2d5b3038695c5c9dd01ea8cf6c5eb7acff4f9f537dec0e5fb21b8da89fd0b92f3adff09f2e2efc908eea0c09103a6a0fac302fa8aeadb01fdadaff555000501b3014bcefbdf26b1c5a914cfdbf70ae6dae905bdf7cf14000501b3018cb1c373b0b12599af2292ad16a8e90f000701b301b0ed02000501b3013deb1ebf210caf07001a01b3019e0100050790010cbd2af9098614a5f1a4b69b099cedd6aff506e1fb8c92890389cf9ce5a701ec95f7d6b17bdadd94ef389dcda0e121dec7fa870b9fc2d3ad09fdfcf2ab08f8a4c18303a9fefbb902fdb6eb8101ffcc96ef51000601b301a4c8cd26dcffcb14e788950af2f88b05c4929d13000601b301d0b973b0b125c3bd2292ad16c28b0e000701b301b4d702000601b301b11ebf210cbd06001a01b3018901010000000cc12afd098614acb295d7f7099fe8a190d906e490dcc7fd038acdb5daf301ece1d3b6c57c82b1e5db38afd0e8b521e9b0bed30ba39094f10a8196cec708fb93aeff03ab87c4ed02feb18fd502809e8fdb57000601b601bd839126e9b4e714edddf90af6b7a705c5f5a113000501b6018dfded73b0b125cfc12292ad16c9a70f000701b601b5e302000601b601c51ebf210cc106001901b6010f83010100000efb02000cc72b83098614b693bfcac109a4a091a1ef06e7b19598eb038c8adb8ba501edd39d86e37cbdf0defd38cad693f321f9cda5c50ba8c4b7970a85fd98f108ffb9d3f903acd4b2fb02ffe8c6d302819984fd5b000601ba01e1daf726fc84d114f7decf0afbd69105c8c9e713000601ba01c1fb73b0b125e1c72292ad16d4910e000801ba01b501000601ba01e31ebf210cc706001a01ba01fa01000901ba01f902000cc92b85098614b9b3f89baf09a5ddb6d2a106e8bbfdb3e5038cc9e7c68b01edf98af6ed7cd1db87b338d3d7f7dd21ff81c7eb0baaab97f90a87ca86ff0980f18af703ad98d7d50380a5d8fd0281c281b354000501ba014cedf89927829f9f14fb89c10afdb5df05c9bba914000501ba018ed8d573b0b125e7c92292ad16d7df0f000701ba01b7fb02000501ba013eed1ebf210cc907001a01ba01f801020000010700810ef302000ccd2b89098614bff4e9bd8b09a8d881b38506ead1cde9d9038dc880bbd701eec4e6d7817cf9afd89f38e5dbbfb12289ea8cb70badf8d9bd0a8ae3e39b0983dff8f303aea1a18903819ffdd1028293fa9f0194ddaf954d86b2dd278ed4bb1581dfa50b80f4fb05cb9ead02da9193018f868973b0b125f3cd2292ad16defb0d8d8906ea8903b98701eeb17cef3f811ebf210ccd0bad0a950983038101e701a5694d372321150f0b07050301130ef2010201bd003d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1453,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xefd0200050601f90100052501f5021402021918260102020201011910060e0302070114050ef3020300000eeb2000050601e90100050601e10100050601d30100050601bb0100050601b30100050601ad0100050601ab01000506018f020100000e8b020508070c07051807282a071201020101010112050200000e892100051c01fd0209120b32090f39030102020403010e050200000df11700050601ef0100050601e3020100000ddb02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1453,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block99 (.nil))
      36 150 0x10d10200050601c90100050601c50100050601bd0100050601b10100050601990201000010830700050601f50100050601e10100050601d70100053601cf020203181811076e03010201031305180d0a02121500051601c5020f030a1e0612060c450e020602040e050200000fb91700050601b30100050601a501000506019f01000506018b020100000f8502010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1453,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xefd0200053e01fb02020202024d040e02590760100502010110050ef91600051d01f5020b07060c06141c1501010130070a0401010212050ef3020300000eed1e00050601e90100050601e10100050601d50100050601bb0100050601b30100050601af0100050601ab01000506018f020100000e8b02011f12180c09023a0205030203010e050200000e891d00051e01fd020f040205182b050b010401370907010810050200000df11900050601ef0100050601e5020100000ddd02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1453,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block101 (.nil))
      36 165 0x10d10200050601c90100050601c50100050601bd0100050601b101000506019b0201000010830700050601f50100050601e10100050601d70100053601cf02050101081b3204051a180702040404010201121500051601c70215041b04131022021911100507040e050200000fb91700050601b30100050601a70100051b01a10213060c161a30180e06050a050f9f020300000f8b020100000f8502011e00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block98 (.cons rankEight1155Head1301component_01Block100 (.cons rankEight1155Head1301component_01Block102 (.nil))))
      20 1729 0x11850219040201301f08020601160217010d040404121600085b01eb021e081b2d021916010808020402020e0510e9020316000548010d05030130020a26181204020214020f001548011185021205012f19090d011219050d09020101100511830203000010e90201000010d50213020402012d03150330160110020701100510d302033a000e0dd5012201012b052f01042804150102010e0f000a0db8010bb329ef09861ef3d4cc87c312c5b2e0eaf508b6e8c3a4fb069790f5cea702e7cdc18ca901d7e1daa0ff7182b5afe133afd2b8cf1ee9b1bbc90aa390bec3098fc5c4e50895b3ef8d03859796f702dcbbfaaf01e9c18de10195abfdcb4deb84cb23b0d3c5159d98c30b8fa59d06aafdc9038495e50181b1f773edaf66ed9922a4b32292ad14c98509aceb068ed1038ef90190000501c00138ff1ebf230bb307001901c00111810101000001070081000bbf29fb09861f949982b08f12d8f5b4d08908bfd8a3c7a7069dd1e6f08302eac88bed8d01d9c4edc1bb71f9b3a2a533e5dd8fcb1f89eb89ad0aadf9838f099992d9b9089e80b9810388b0f39302dfaae8ab01ebb6f8a50196c99ab74ebcfdb723d5f39915b3c58f0b9affd106b1d3ad0387aeb90182ba9374e7ab67d9bd22c8bf2292ad14ded909b6d7068ed103929d019b000601d501bb1ebf230bbf06001a01d501e7010100001405110812092f0101380703010201010101121800070aa00110d302000bc92a8509861fafa7afd1f912e997cfe4af08c78adeb9a106a387eff6e502ed83ca938b01db8292f1ed72dcc6ecb33492e682dd1fa4f0b4eb0ab6fae6f909a192ffff08a595cbf7038b86aad502e1dcc3fd01ed83e6b36bdee8dd46dfa79923f4f89f13a5d0c10a8dcedf0590daa973000601bb01abd568b3db22e6c92292ad14f0df09bef1068ed10394fb17000601bb01ed1ebf220bc906001a01bb01d201000501bb01cf02000bcb2a8709861fb4ddb8d8db12ecb888b59d08c8c883e9d306a492d891df02edc2d6cdf101dba880e1f772f0b194e9349be7e6c71faaa4d7910ab8e1c7db09a2dfee8d08a6cd82f5038bcacfaf02e299d6a701edace2e96bf1b8c746ebc4bb23fb92ed13a8fbb30a8faead0591cbeb72000601bb01c2af68c5e122eccb2292ad14f4ad09c0c3068ed10395c117000501bb0139f71ebf220bcb07001a01bb01ce01000501bb01c702000bcf2a8b09861fbfc9cae69f12f2f8f9d6f908cbc2cecab706a6a8a8c7d302eec0efc3bd01dbf3dcc28b739885e5d534adebae9b1fb58d9bdd0abcaf899f09a5f9caa908a9bbf0f1038cd398e302e393fafb01edfedbd56c96d89b4783feff2487c88913afd1970a92edc90593aeef72000501bb0183efe368e9ed22f8cf2292ad14fbc909c3e7068ed10396cd18000601bb018b1ebf220bcf06001a01bb01c601000501bb01c302000bd12a8d09861fc4ffd3ed8112f699b2a7e708ccfff3fae906a7b390e2cd02eefffbfea301dc99cab29573abf08e8b34b6ed92851fbac1be830abe95ea8109a7c6b8b708aaf3a7ef038d97bdbd02e3d18da501eea7d88b6ca9a88547909ca1248de2d713b2fc890a94cd970594a0b172000601bb0186bd68fbf322fed12292ad14ff9709c5b9068ed103979317000601bb01951ebf220bd106001a01bb01c201000501bb01bb02000bd52a9109861fcfebe5fac512fcdaa3c9c308cffabedbcd06a9c8e198c102effe94f3ef01dce5a692a973d3c4def734c8f0d9d91fc5aa82cf0ac1e3abc509aae094d308ade295eb038ea086f102e4cbb1f901eef9d0f76ccec7d947a8d6e5249a97f313b9d1ed0a988cb3059683b572000601bb01b3f1699fff238ad52292ad1586b309c8dd068ed103989f17000601bb01a91ebf220bd506001a01bb01ba0102000010af02000bdb2a9709861fe08e818eeb1386bbcdbc8d08d4b2aeece306ace999e9af02f1bbbaa4a101ddd6efe2c7748f83d89934e3f685971fd5c6e9c10ac797cdeb09afc6defd08b288bae5038fecf4ff02e682e8f701eff4c6996d86b79747cdaecb24ace7dd13c3d2c30a9dab9d0598d7fb78000501b90184f7ff69d691239cdb2292ad15919d09cdd3068ed10399f118000501b9013ac71ebf220bdb07001a01b901ae01020000000be72aa309862080d2b7b7b71399fea1a1a108dda28f8f8f06b3aa8b8b8b02f4b685858501dfba838383758681cadd359a80dc931ff680b7a50ad28092b709b993f3d108bad584d9039386d19b02e8f1d6f301f1eab0dd0194ddaf954896de9724d287b113d7d3ef0aa7e8f1059e818702da91930186809b6ac2b523c0e72292ad15a6f109d7bf068ed1039d9501d5b96fe73b831ebf220be70bad0a950983038101e701a5694d372321150f0b07050301131097010101bc00250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1301component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_01Block103 (.cons rankEight1155Head1301component_01Block89 (.cons rankEight1155Head1301component_01Block88 (.cons rankEight1155Head1301component_01Block86 (.cons rankEight1155Head1301component_01Block84 (.cons rankEight1155Head1301component_01Block96 (.cons rankEight1155Head1301component_01Block95 (.nil))))))))
    15 414 0x10dd020104000a01ea01c92a9709861fe186b199c3138783eaa8f508d4d39986fb06ad81a3b8a702f1c6b382a901ddddb89aff7492bbf5e134e5be92cf1fd6bef1c90ac7bfd0c309afeaa2e508a595cbf7038ff8e0f702e1dcc3fd01effbd3e10197cc9d914ffec6cb24adf1c515e8aac30bb6d39d06b79aeb038ef3e50184fbf775ccfd68b3db22e6c922c8bf14f0df09bef1068ed10394fb018f000601ea01ed1ebf230bc906001a01ea01ad0101000017040e0d16100a0906040203181305021403120000000c010e24030c091003042f1702020e2a000a01c3010bcb2a9909861fe6c586ea99138aa9b7a68f08d692eacbc106ae8de7e28502f286a3c3eb01de83e28f8d74a6c5d79334eece9bfd1fdbfbddcb0ac9a99f9909b1b9d5df08a6cd82f50390bdf1f502e299d6a701f0a591930197e6b7a3508cb0b124b495ff15ec8d990bb8d08706b8a991038fb8df018592f575e1a768c5e122eccb22c8bf14f4ad09c0c3068ed10395c101d5b96fe739f71ebf230bcb0bbf0a950983038101e701a5694d372321150f0b070503011310a9010101b900150101000100
    (by decide) ⟨726, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1301component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1301component_01Block104

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2_H2_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] 1453 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1301component_01_closed
