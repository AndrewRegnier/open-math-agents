import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R2_H3_R1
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
  private theorem rankEight1155Head1283component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,1,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2098 0xfaf02000dad2b870986149ed5998eed0999c9d19e8306dfc788afcf0388c39b8a8101ebc1f6d2e77baedccff93889cd81b721d2c7e7a10b9bc2cd8b0a8ca6f48b09b7cbfd9503aee2a6d90392c3ff8701f1c2b2d175bddc8159000501c601c0abe703001101c6018f9bd95ab9892894ad188c9b0c000701c601b8cd02000b01c601ad01001a01c601ae01020000110c170113592301180b0d190c1200070b89010f9f02000db92b93098614b0edcea8f909a1ec80d8b706e5cf9a8dd3038ba4809dbd01ed95ccf88b7c9dccefd538bc80849b21f0e6b5dd0ba5cce79f0a95b0b29f09c089aa8103b1e5bbb50395ade3ab01f39bbbcd76a7a7bd59000501b601dfad8b03001201b6019cb55ab98928b8b918a1ef0b000701b601bbd902000b01b601b901001a01b6019e0100080ca8010f9d02000dbb2b95098614b3f1d797fb09a39cb3a29506e6d0c7dda9038bdee6b68701edb8f0d3d17cb08a9fcf38c4b39a8121f5ebc2e70ba7a3ebcd0a96f1fccd09c1be9c9303b2a5feef0395ea89b101f3bfd2b776b8f48759000501a901e4c2d103001101a90190b1ef5ab98928bebb18a5bd0c000701a901bc9b02000901a901200dbb03001a01a9019c01000603fe01c52b9f098609aa8eb092eb06ebd7abebd7038e84e5b0f901eee9a39daf7d8cbd8fb138eeb386ff228f8584990bafd781b30a9eb9f0b309c8c6d6ed03b4e8d091039897c7cf01f4f4c4c97790f2f940d6e7eb22feaeaf56001201a9019d915ab98928dcc518b7c30b000701a901bee502000b01a901c501001a01a9018f01010000000dcd2ba7098609afcffab9e306efdce2aaaf038feffe93a101eff6b28bc77dd6b2cf99398fffde9722a399b8c10bb6b392eb0aa4c099eb09ce9a9fb503b6eaddf9039a88dfe701f6859ff177d7a5a155000501ac019384c703001101ac0191f2f95ab98928f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001901ac010f8502000502d501ff02000dd32bad098609b3e19296fd06f2e0eb99b10391a0b0dcff01f0e09d9e997e8deadf8739a9999fc922b2a8dfdf0bbbb89ff50aa984f8f509d2b8f5eb03b8aca8a7039bbdd1f901f6f1e4af788c8aff52000501a901a2c59903001201a901b3a75ab9892986d318d0e50b000701a901c2b302000b01a901d301001a01a901fe01000602d501d92bb3098609b7f2a9f49706f5e4f488b30392d0e3a6dd01f1ca88b0eb7ec5a2eef539c2b2e0fb22c1b886fd0bc0bdacff0aadc9d7ff09d6d7cca103b9edf2d5039cf2c48b01f7dea8ed78c0f0dd4e000501ac01b285eb03001101ac0192f3d55ab9892998d918dbcf0c000701ac01c3f902000b01ac01d901001a01ac01f7010100000ef102000ddf2bb9098609bc83c1d1b106f8e8fcf7b503948195f0bb01f2b3f3c3bd7efcdafee339dbcca2ad22d0c7ae9b0bc5c2ba890ab28eb78909daf6a2d703bbafbd83039ea7b69d01f8caedab78f5d6bb58000501a401c1c6bd03001101a40193b4835ab98929aadf18e6b90c000701a401c5bf02000901a4011f0ddf03001a01a401f001000505ca010df12bcb09860781f597c4bb039892adcdd501f4f1b4fbb30180a383aead3aa798e6c322fdf5a3f50bd4d1e1a70abfdcd4a709e7d2a5f903bff49c8d03a2c68cd301fb90bae57a9487d54a000501d001f088b303001101d00194f58d5ab98929e0f11986f70c000701d001ca9102000b01d001f101001a01d001db010100000c0b032a062704041e0e0201080f0301100000001b07021b0f062a030201111f13060e28000a07df010df72bd109860784f9a0b3bd0399c2e097b301f5dba08e850180dabbbe9b3ac0b2a7f5238d84cb930bd9d6eeb10ac4a1b3b109ebf0fcaf03c1b5e6bb03a3fafee501fbfcffa37ac8edb340d6e7eb23ffc98552001201ab01b5bb5ab98929f2f71991e10b000701ab01cbd702000b01ab01f701001a01ab01d5010103000701ab01d102000dfb2bd509860786fbfbd2e9039ab8acc8c701f6a1e7c5910180ffb69e8f3ad198d3c123978ee5a70bdd84f78d0ac7a4c88d09eedae0d303c2b6edaf03a4f3caf101fcc5acf77aec86c74d000501ab0189f49103001201ab01e0af5ab98929fefb1998fd0b000701ab01ccdb02000b01ab01fb01001a01ab01d001020000010700810ecf02000dfd2bd709860787fda9a2bf039af392e19101f6c58ba0d7018191f3ce893ad9cbe9a7239c93f2b10bdedbfbbb0ac8e692bb09f08fd2e503c2f7b0e903a5aff0f701fce9c3e17afdd39140d6e7eb248f89d711d1ede363000d019e0195f5e95ab9892a84fd199ccb0c0006019e0103cd9d030009019e011e0dfd03001a019e01ce01000503de010e892be30986039dd3f7f4cd01f898e1c5fb018280e3ede53b8bfeec8b23bab2c0ed0be8e695cf0ad1efd0cf09f8ccffd103c5fac5c503a899d59b01c2c6e6f97be79ecd40ecf7d348000501b101d7f28b03000d01b10196f6c55ab9892aa98919b29f0c001201b1011d0e8903001a01b101c1010100001d13060f0207111b0102191d12020e14000702af010eb702000e932bed098601f9c9948fd90182dd96ddc73bb5fed98923d3cc829f0bf199abb50ad9b7c4b509ffd5baab03c8bd96e703aac793b901c3d189e37cbf9dbf419b83a1460005018f01e4bb8903000d018f0197e1e75ab9892ac79319c4a50c0012018f011c0e9303001a018f01b6010200000eab02000e9f2bf909863be8b1dbed23f1ead0db0bfba3c5c90ae2c182c90a8892e79703cbc0abc303adb0f7dd01c4f780af7da8e8fb41d2aae51db38ca511f3c5ed099ed7fd0499caf302c2c6c50198e2c35ab9892aeb9f19d9f90cf5ef06b9f902f7b701e1a175ff35d120971a0e9f0add0a830983038101e701a5694d372321150f0b07050301130eaa0102019200370101000100
      (by decide) ⟨854, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block0 (.nil))
      29 2336 0xcc72aa109861fdc89b891e1138485d4f18708d3a5bdedc906ac81f1d0ad02f18cbfa4c301ddbad995f57480a2c2ab34dd9ba9e51fd1c3cca30ac5ebeee109bf96a3e108efc2bfff039587b6cb02fac0ead501f384baad58000a01b901e9b3c103000901b901a1abf703000601b901d5cb71a4d525e1c720a1dd16d4910e000801b901b501000601b901e32097220cc706001a01b901c901000607f101c92aa309861fe1909ca08f138789dde08908d4d5f0b7a706ad839fa08302f1c7a5bd8d01ddddfcf1bb7492dff2a534e5cebfcb1fd6c8d9ad0ac7c2f38f09c0d7ee8f08f0f7b2910395c7fa8502fafd90db01f3ab968356000a01d601efa2af03000901d601a2979903000501d60186eb8571b6db25e7c920a1dd16d7df0f000701d601b7fb02000501d6013eed2097220cc907001a01d601c5010100000503010712182d0101012f050b02020202021218000704df0110bf02000ccd2aa709861feb9de4bceb138d91efbe8d08d7b6d5cae306af85fabfaf02f2bcf1eea101dea4c4a8c774b7dad29934f6b4eb971fe0d2f3c10acaf0fbeb09c3db82eb08f3e196b50396c980f902fbf5dce701f3f8cdaf5b000a0d9901fb808b03000901bc01a3eddd03000601bc0195f971dae725f3cd20a1dd16defb0e000701bc01b98702000601bc01812097220ccd06001a01bc01050ecf0110b502000cd32aad09861ffab290e7f513969e8a8b9308dbc7eda7fd06b28a83aeb102f3eda4b7ff01df8eafbb9974ef92e287358fceacc91fefe29adf0acff688f509c89fe1f508f7ffeceb03988acba702fdaacef901f4ece0b15b000a01bd018cccd503000901bd01a6afc303000601bd01d6a77290f92685d320a1dd16e9e50e000701bd01bad902000601bd019f2097220cd306001a01bd01b4010203000701e7010cd52aaf09861fffb8f4f6a31399a292fa9508dcf89ff1db06b38bb0fe8702f4a88ad0c901dfb1d396df7581d09281359881c2af1ff4e7a7e90ad1cd8da309c9e1aca308f9b4defd0398cb8ee102fde6f4ff01f593bc8757000a01e90192bbc303000901e901a79ae503000501e90187ebe172a2ff268bd520a1dd16edb30f000701e901bb9f02000601e901a92097220cd506001a01e901b101010000141c3d04010101280701020406030701010112000000041a460401180a070d1101010c2800070bd401010700810000000cdb2ab50986208ecda1a1ad13a2aeadc79b08e189b7cef506b68fb9ed8902f5d8bd9aa701e09bbea9b175b988a1ef35b19b83e12083f6cf870ad6d29aad09cea68bad08fdd3b5b3039a8cd98f02ff9be79101f687cf895e000a01b301a4888d03000901b301a9dccb03000501b30188ac8f72d991269ddb20a1dd16f89d0f000701b301bcf102000601b301c72097220cdb06001a01b301a7010005049a010ce52abf098613b1c2d9f2a508e7fbb4bfcb06bb969dfbb702f7febc959901e1cbf0f38f7695bb91d135db9af0df209d9090b90adf85b09309d5edff930984dbf08d039ccfaab10381c9a5af01f7c999b751000907840125c1b2b304000901b501adf4f503000501b5018997b173b3af26bbe520a1dd178aa30f000701b501bfcf02000501b5013ff92097210ce507001901b5011097020005049901f902000cf92ad3098613cfebb2c8b908f5dfaea0f706c5a3e6989302fccaba8afd01e4acd686cb77cea0f19536af9acadb20cfc3939d0aefebdbdf09e4fde6df0992ece5c103a1d4ccf50386a4a1eb01faccae9371f494fd58000501b201e6ab9503000901b201b6a5c903000501b2018aedf574e7eb26f7f920a1dd17aeaf0f000701b201c58b02000601b201dd2097210cf906001a01b201f801020000000cff2ad9098613d8f7cd95bf08f9f0c5fe9106c8a7ef879502fdfaecd4db01e596c1999d7885d9818336c8b48c8d20ded2babb0af4f0e8e909e9c2c5e909978bbbf703a39697a30387d993fd01fbc0c19572a8fadb40d6e7eb23f6f78363000901b201b8e7af03000601b201aea3759dfd2789ff20a1dd17b9990e000701b201c6dd02000501b20140fb2097210cff07001a01b201ef01000507b0010d832add098613deffdef3c308fcd1ab91cd06caaacaa6c102fef0b985ef01e5dd88d0a978aad3e0f736d99ab7d920e8dcd4cf0af89ef1c509ecc5dac50999f5a09b03a4979e970388d1e08901fc8df8c172cc93ef55000501b50181fef703000901b501babdf303000601b501d99775c28927968320a1dd17c0b50e000701b501c7e902000601b5018f2097210d8306001a01b501e9010100000fe702000d852adf098613e283e7e2c508fe81dddbab06cbabf7f69702ffab9f9eb901e680acabef78bd9190f136e1cdcdbf20ede1e1d90af9f5f5f309ee87a4f3099baa92ad03a4d7e1d103898e868f01fcb4d49772dde0b95e000501b60187c2f103000901b601bba99503000501b6018beed175d48f279c8520a1dd17c4830f000701b601c8af02000501b60141992097210d8507001a01b601e601000501b601c502000d9d2af709861486b4d296dd098ec6bcd09306d7bc9bb29f0384ece9c5b101e9a7d8f6b77a9af1d0a937c6b3d38721aa9efed10b8e8aaa9b0a809aa19b09aca4ec8503aade8b89038ee1ced7028085a09f54000a01b601c9f2a903000901b60196f0b303000501b6018df08977acd727e49d20a1dd17efab0f000701b601cef702000b01b6019d01001a01b601c4010200000fbf02000da12afb0986148cbce3f4e10991a7a1e3cf06d9bef6d1cb0385e2b5f6c501e9eea0adc37abfecb09d37d799fed321b4a998e50b91b8b2f70a839db5f709af8ed0a903abdf91fd038fda9ae30280d2d7cb5a000a01dd01d4fa9d03000901dd0198b8ef03000601dd019afd77d0e327f0a120a1dd17f6c70e000701dd01b5c102000b01dd01a101001a01dd01be01020000242f010b0c0c0a1b2401020a0c0000002d1b080e1a1305230d020c04030201011026000a01ba010da32afd0986148fc0ece3e30992d7d4adad06dac0a4a1a103869d9c8f8f01ea91c489897ad2a9e09737dfcd94b921b9aea5ef0b938fb7a50a84df80a509b0c3c2bb03ac9fd5b7039096c0e90280f9b3a1018acca7d340d6e7eb24dabe9711d1ede3099ed7fd05999d8d02c2c6c5018eb0b777e2e927f6a320a1dd17fa950cf5ef06b9f903b68301e1a175ff35d12097210da30add0a830983038101e701a5694d372321150f0b07050301130fbb010101b000330101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block1 (.nil))
      31 2270 0xbe729c109861de9c3f2e0c111f2c2aba0a7089192c29aa905fbc0e3e08d02db869688e301d09da6ebd56d89a0c4cb31ca8393c51ddfced8c309f59a9dc108f6cab2c108abd7d99f02fcee90eb02e3f2c8b501e4c28a8d58000601e40196f4f122cfeaa113b4e5d90a95c7c704f98f9702c2c6c57ecfeb6bc29723c0e720a1dd15a6f126000701e4019d9502000601e401832097220be706001901e401120100050ca2010501181827040518080b02010f08030f000601e4010512060a310b0b0f18150201010e0e000b01e601f329cd09861e87eccbb6d51284dae0bab30899b4f1d4dd0681c8f5be9102dde6fb9c9f01d1f0fd90f96df890e4a731fcb696a91dfdeda6ff09ffa4b7d508ffd3f0d508b495868b02fff1a5c702e6dcacd901e6aab09156000501e60147dfa2c522f383b508000801e60104fe92e302c2c6c57fd0c76bc29723e4f320a1dd15bcc517000701e701a0b902000601e701bf2097220bf306001a01e701ef010100000b12012d02111d1b13040d0101050514000514011009050e102a17191502040e020203011011000a0eeb010bfb29d509861e9c87dbf08d1290eb83f6bb089ef6bbfbd50685ceabfce902dfd293fec701d2fe8bff916ec286a48f329e82edc11e9281dba70a8680c98d0985da9a8d08b9e8ced30381f3b3af02e8cdc4f101e7c59ee95700050d8601488fc0fd238abeed08000901bb0181bfeb03000501bb0180a6af6bf6f123fcfb20a1dd15cafd0f000701bb01a2d102000501bb013be72097220bfb07001a01bb01dd0101000011c502000c8729e109861ebab0b4c6a112a383b990c708a798ebb689068bd6bddaed02e2b2f9928301d4d1e2a4b56fb0f6c3eb32d0b5f0a51eb0a0a9e30a908ae3a1098ee3d8a108c2a5fbbf0384f6c88b02ebb7a99501e9adc4ed6a89888364000501b801add88103000901b80186c3b703000601b801a78b6ce39524a18720a1dd15e0d10e000701b801a5f502000601b801a32097220c8706001a01b801c40100060a92018d29e709861ec9c4e0f1ab12ac8fd3ddcd08abaa8393a3068edac6c9ef02e3e3abdbe101d5bbcdb7876fe8aed3d932e9cfb1d71ebfafd1810a958ff0ab0993a8b7ab08c6c4d1f50386b892b902ecec9ba701eaa1d7ef6abdede15a000501b801bfa4cb03000901b80189859d03000501b80181e7b96d99a724b38d20a1dd15ebbb0f000701b801a7c702000601b801c12097220c8d06001a01b801b701000602f4019129eb09861ed3d2a98e8712b297e5bbd108ae8ae8a6df0690dda1e99b02e4d8f88cf501d68294ee93708da9b3cd32fab5dda31ec9b9eb950a98bdf9870996abcc8708c9aeb6990387b999ad02ede4e7b301eaef8f9b6ae186f55a000501bc01cb82a703000901bc018adbe103000601bc0192ad6dbdb324bf9120a1dd15f2d70e000701bc01a8d302000601bc01d52097220c9106001a01bc01af0101000001070081000c9729f109861ee2e6d5b99112bba48088d708b29c8083f90693e1aad89d02e689aad6d301d6ec8080e570c4e1c3bb3393cf9ed51ed8c992b30a9dc38691099af0ab9108cdcd8ccf0388fae3db02ef99d9c501ebe3a29d6b95ecd365000501b801dccef103000901b8018d9dc703000501b80182d2db6df3c524d19720a1dd15fdc10f000701b801aaa502000501b8013cf32097220c9707001a01b801a301000601b8019f29f909861ef781e5f2c912c7b4a3c4df08b7ddcaaaf10697e6e196f502e7f4c3b8fb01d7f98eeefd718ed783a333b59bf5ed1eecddc6db0aa49f97c909a0f6d4c908d3a0d597038afcf1c302f18af1dd01ecfe90f56bdc9efb5a000501b801f48aa903000901b80190cacf03000601b801a8c36ebbdd24e99f20a1dd168bf90e000701b801acbd02000601b8019b2097220c9f06001a01b8019301000507cc010ca329fd09861f818fae8fa512cdbcb5a2e308babeafbead0699e9bcb6a102e8ea8fea8f01d8bfd6a68971b3d1e39733c682a1b91ef6e7e0ef0aa7cda0a509a3f9e9a508d68ab9bb038bfdf8b702f283bde901edcbc8a16bffb88f40d6e7eb23ffe88563000901bb0192a19303000501bb0183d3b76edfe924f5a320a1dd1693950f000701bb01adc902000601bb01af2097220ca306001901bb01118b0101000010fd02000cab2a8509861f95aabec8dd12d9ccd8deeb08bffff9e5a5069deef2f4f902ead5a8ccb701d9cce594a171fdc7a2ff33e7cef8d11f8afc95970aaea9b1dd09aa8092dd08dbde8283038e80869f02f3f4d68101eee6b6f96cc5eab765000501bb0197a3bd03000901bb0195ce9b03000601bb01a99f6fa881258dab20a1dd16a1cd0e000701bb01afe102000601bb01d72097220cab06001a01bb01fc0102000010f502000caf2a8909861f9fb886e5b912dfd4eabcef08c2e0def8e1069ff1ce94a502ebcaf4fdcb01da93accbad72a2c282f333f8b5a49d1f9586afab0ab1d7bab909ad83a7b908dec7e6a7038f818d9302f4eda28d01efb3eea56ce983cb64000501b901a3819903000901b90197a4df03000501b90184d4936fcc8d2599af20a1dd16a8e90f000701b901b0ed02000501b9013deb2097220caf07001a01b901f401020000000cbd2a9709861fc2e7c3c9fb12f4f1a8c5fd08ccb3c0fcf306a6fb8dc1ff02eee6c0a9d101dc8aa6cc9773a3efd2c934b39bbce71fb8aa8af10abdb8d8fb09b7ceaffb08e8ba85a50392c4e5a902f893acb701f1c2efff5d000a01e501cc899b03000901e5019d93cd03000501e50185eaa970cab725c3bd20a1dd16c28b0f000701e501b4d702000601e501b12097220cbd06001a01e501db0101000006133011020301131d010d0105020301100000000316133407010513180c030801010e28000a01c0010cc12a9b09861fccf58be6d712faf9baa48108cf94a690af06a8fde8e1ab02efdc8cdae501dcd0ee83a373c8eab2bd34c481e8b31fc2b4a5850ac0e6e1d709bad1c4d708eba3e9c90393c5ec9d02f98bf8c301f290a7ab018acca7d340d6e7eb24d7e6f711d1ede3099ed7fd059eea9102c2c6c50186959d70eec325cfc120a1dd16c9a70cf5ef06b9f903b5e301e1a175ff3ec52097220cc10add0a830983038101e701a5694d372321150f0b070503011310d3010101b600350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block2 (.nil))
      25 2321 0xb9928f309861ca4bbb2b0bf10fca3d1b6d90c8fd0a7f09b07dbb38dded705d48bf0bcf302c99184ca9d01c5bdb5f9ab67b8c6f6b52f82b7c1bb1c9b87dabd09b3d7f3bf08bbccdebf07f4c8f5e102e999ca9502d1c2fccb01d8dc92f362c1949d43c0cc8f20eb86df12b4c3a709d2afb904d8b7e902d0d2e1788b956bc29721d69920a1dd149a8f0189000702fc0187eb01e1a16ea137fd1e89230b990e001a01be01dd01000601be019f28f909861cb3cfdedbc91185afec83df0c968ff1de8d07dfc4a5bbf105d78ff9abf502cac1b793fb01c6a7a18bfd67efff86a32f9bd182ed1caa9781db09b8dd80c908c091bdc907f8e7cc9702eadb94c302d2f7eedd01d9d0a5f55c000501be0143e4e2f920fcd3a912beb2a109d7c4ff04daf9cf02d2879778cbc370d7dd21e89f20a1dd14a4f90cf5ef06e1d30389bd01ec8b75ff389b1e89230b9f3c001a01be01cb01010000000ba7298109861cc7eaef95811191c08fbfe70c9ee4d49ba507e585efe2e905db95afeacd02ccaccff6a301c7b4affa9568b9f4c68b2fbd9dda851cbeabb68309bfb9928108c697e78107febb94df02ecdda2ab02d4e986f501daeb94cd63000601da019581b121948ee112cbc69909deb78704dea6d702d3f7df79a1ab6bc2972280a720a1dd14b3b126000701da018bd502000601da01c31e89230ba706001a01da01b30101000003010202020201183e081a4503064010041f1218000b01d601ab298509861cd1f8b7b1dd1197c8a19deb0ca38f85b9f107e7e6d4f6a505dd988b89f902cda29ca7b701c7faf7b1a168deefa5ff2fce8485d11cc8b5d09709c2e79add08c99afbdd0881a4f98302eddea99f02d5e1d38101dbb8cbf95c000601d601ad90cd219fecbd12d2909509e1f08b04dffd9b02d4f08379cc9f6bc297228cab20a1dd14bacd26000701d6018ce102000601d601d71e89230bab06001a01d601a701010000040708051817010b241801180e0b13000c039701ad298709861cd6ff9bc08b119accaa8ced0ca5a49e899707e99787c08305de99b8d9cf02cddd82c08101c89e9b8ce768f1acd5f92fd6b79bb71ccdbadda109c4be9f8b08cadcc68b0882d9eb9502ee9eecd902d69df98701dbdfa7cf5c000601c101b9989b21a5dbab12d5b59309e3cccd04e0e8bd02d5ac9579e1d96bc2972292ad20a1dd14be9b26000701c1018da702000601c101e11e89230bad06001a01c101a101010000139102000bb3298d09861ce693c7eb9511a3d8c4d9f30cabe3e7f78907eda89f9d9d05e19dc1c8d102cf8db589df01c988869fb969a8e4e5e72fefd0dce91cdcca84bf09c9c3ac9508cfa1a5950886f8c1cb02efe0b78702d7d2eb9901dcd3bad166000501d60144ddaf8521b7a7f512dfa48d09e8e29304e3aaa302d6e0cb7aa2876bc29722a4b320a1dd14c98527000701d6018ef902000501d60138ff1e89230bb307001901d6011390010200000403021834105f041942020418010e15000b01ea01bf299909861d84bca0c1a911b5f0f9f3ff0cb8e2fbd2ed07f5caced7d105e7a5d3a6d502d1ee9a9d9b01cadbdcc4dd6a97d585c330a283dfcd1cfae8d2fb09d3cdc6a908d8aae3a9088fb5eeb702f2e3cbe302dabccfbd01debbe0d55c000601e401a5dcd921dac18912f3828109f38d9f04e8adef02c2c6c57ba2e36bc29722c8bf20a1dd14ded926000701e401929d02000601e401bb1e89230bbf06001a01e401ef0101000046160d0f041415032a05010d08040e0000001a03070f080113040d0c171e130f09011028000a08e7010bc929a309861d9dde95898f11c585a69f8907fcbccbc8a705ecacb7b58302d49499988d01cc8c8f8ebb6af487f5a530cc83cccb1d948294ad09dc80dc8f08dff2d78f0896bea99102f5a69d8502dcea8ddb01dffdab8357000601bb01e282df21f7ebaf1383baf709fbdbe904ecc69913000501bb018e856bc29722e6c920a1dd14f0df0e000701bb0194fb02000601bb01ed2097220bc906001a01bb01d50101000012d102000bcb29a509861da2e4f997bd11c889af8e8b07fdecfe928505edade584d902d4ceffb0d701ccafb2ea816b86c5a59f30d4b6e2b11d9987a1b709ddd7e0bd08e1b4a1bd0897f39ba302f5e6e0bf02dda6b3e101e0a486d960000501b80145ee8aad21fdda9d1386dff509fdb8ab04edb1bb14000501b801a3bf6bc29722eccb20a1dd14f4ad0e000701b80195c102000501b80139f72097220bcb07001a01b801d001000505ed010bcf29a909861dacf2c1b49911ce91c0ec8f0880cde3a5c105efb0c0a48502d5c4cbe1eb01ccf5faa18d6babc0859330e59d8dfd1da391bbcb09e185e99908e4b7b699089adcffc702f6e7e7b302de9effed01e0f1be8557000601bf018699c92289b7f9138da9f10a80f1af04ef87ff13000501bf01ceb36bc29722f8cf20a1dd14fbc90e000701bf0196cd02000601bf018b2097220bcf06001a01bf01c5010100000107008112c102000bd129ab09861db1f9a5c2c711d195c9db910881fe95ef9f05f0b1edf3db02d5ffb1fab501cd999dfcd36bbdfdb58d30edd0a3e31da896c8d509e2dcedc708e5f980c7089c91f1d902f7a8aaed02dedba5f301e19899db64000601bb0192a197228fa6e71390ceef0a82cdf104eff3a102c2c6c57ce3ed6bc29722fed120a1dd14ff9726000701bb01979302000601bb01952097220bd106001a01bb01c001000501bb01b702000bd529af09861dbc86eddfa311d79ddbb9950884defb82db05f2b4c9938702d6f4feabc901cddfe5b3df6be2f8958130feb6cfaf1db2a0e2e909e68af6a308e8fc95a3089efbd5fd02f8a9b1e102dfd3f1ff01e1e5d1875a000601bb01aab0b3229b84c3139798eb0a8686f504f1c9e513000501bb018ee16bc297238ad520a1dd1586b30e000701bb01989f02000601bb01a92097220bd506001a01bb01b60102000012a902000bdb29b509861dcb9b9a8aad11e0a9f6869b0888f092dff505f5b8d2828902d8a5b0f5a701cec9d0c6b16c9ab0a4ef3197d090e11dc1b08a8709eb9083ad08edc0f4ad08a39aacb302f9eafc8f02e188e49101e2d9e489018acca7d346cec79d22acd18d13a187e50a8b9cbb04f48bcb02c2c6c57dcf8f6bc297239cdb20a1dd15919d0cf5ef06b9f90399f101e1a175ff3ac72097220bdb0add0a830983038101e701a5694d372321150f0b070503011312a8010201be002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 245 0xfc70200050601c10100051e01bf02020501025a09040f0941066e05040211000676010fb10200053a01a10219062a110402210d010101020a030206010112050f9f18000517019f020402110c13301916021502020c050f9d020300000f91180005060187020100000f810700050601f90100050601f30100050601dd0100055201d7020101011813050907045810101c1b150110050200000ed3021d05010514182108020242050102010110050ed12e00051901d102080a272a010202111e01010f02080e050ecf1400051c01c3020100000eb902050e01b10310230a0408010a050eb7020300000ead02011f00430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block4 (.nil))
      36 179 0x11b10200050601a501000506019502010000118d0700050601ff0100050601f70100050601dd0100052001d7020304021717020117051101010128080d0b01121500054b01cb0100050601c90100052101c1021c050310040430070a060130030e0404100510bf0203000010b71c00050601b30201000010a9020b0302240d2e020f1a03100106020301100502000010991f00050601fb0100050601f10100050601eb020100000fe902010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block5 (.nil))
      35 232 0x13e10200050601cf0100050601b70201000013ab020c040303012c3711070c0c0f02040301100513a91c00051701a502062f0d0c11040101072309170c0513a30203000013951800053f01f3020301030102181102051206290619090805010101140512f10203000012d902371106121305170117011818070402090201120502000012d33a00050601c90100050601c30100050601b90100050601ab02010000128f0700053601f3020508040231185e140a110f0c0d0803011200061801e102070a01031b171206140508101113010c100502000011c70201000011bb02012100450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1373,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 249 0xfc70200050601c10100051e01bf021b0b0e2e020f0819170103060408030110050200000fb11900053801a1020e1a0a0b05080b3d18050a0107020e050f9f14000519019f0206020514102331071108080302040e050f9d020300000f931a0005060189020100000f810700050601f90100050601f30100050601dd0100055201d7020a0101101b050a6a0f4210040c050200000ed30215041c1a190b0802010101180b0d040d070112050ed12c00051b01d102040d030f24012b0203121b03040d030510050ecf1600052101c3020100000eb90203011b131c01580c140f09110703110510050eb7020300000ead02012400430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1373,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block7 (.nil))
      36 222 0x11b30200051d01a702091917010a151115191603020c0511a502030000119702010000118f1e00050601ff0100050601f70100050601dd0100051a01d7021303570406191307070707020c0502000010cd1500050601c90100052101c1020c240d040301022a0709010603030102100510bf1600051f01b70201000010b50217130c10021019020203301107010e0510b30203000010ab021b01161307200905010114350c0510a9020d0601062a172b1b020a020e0c0504000010994500050601fb0100050601f10100050601eb020100000fe902010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1373,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block8 (.nil))
      35 246 0x13e10200050601cf0100050601b70201000013ab02040701021f10012f01151307030f0404100513a91c00051901a50207071701071113045d13211a16010e0513a30203000013951a00053701f3020e0e0b0d2f0f0a2f0102060503050301100512f11600053d01d9020a0705020b20191b192101080304100005670112d30200050601c90100052101c502661002181807110f0105031818160102100512c30203000012bb1c00050601ab02010000128f0700053401f302010d0c040c20110403181802070c0202101300051601e102191a0214025e0e010908360804010e0502000011c70201000011bb02011f00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block3 (.cons rankEight1155Head1283component_07Block6 (.nil)))
      16 1269 0x159502150601290706230202012b01180202010101120515930203000014d31f00050601af020100001481021101030249180e160501050e0b010e0502000013f50201000013ed021329430201021808090402030d020503100513eb02033a00180a870173320102180e0504010e0604160b0b0202011213000a0580010ae528bf09861ba18b87bb9310adb9eaf0a50bd7a9a7e2bf07b7c8eae1cb05b9e8cea5b703f2b8b7f69502bd98a3cb9902ab88a1c6f301bea895ad8f63d88b97d12da8858adf1b988386b909888182930894a3d19307cfe9de8d02dc8bf0b102c5a39faf01d0edc3b75ef7cd99418786a31fd2c4b311df81db09a5ca8504c2d2f502c4b78d73ddb16c92af20b9e520a1dd13bca30194000701c601f9cf02000501c60135f91e89250ae507001901c60115910101000014cf02000af728d109861bcec88cbcb110c8debad7b70beae885ac9507c3fcb1f99905c2f4e8f2bd03f8f881e48702c1a9bba8b301c0e5d6e58564feb3c79b2df3d1cef51bc5b0fc93099790a9b108a1f1eeb107dcc5e1af02e0d0cfbb02c9c1f5e501d3c9fcbd6095feb341f3cae12087aa9111fccec909b58ad704ca98a702c8d4af759ebb6dc6e520eff720a1dd13dce10198000601c30102fec503000501c30136d31e89240af707001a01c301ce01000506c6010b8128db09861be7ea81849710d7f2e782c10bf5d280b8d307caeeaee9ef05c7fbcd80eb03fcc68092f102c3cfbaa3a501c29689aee365dae6b6fd2e9dd1bbf31bdecabdc5099fc3bf9708a9b9e29707e3ce9c8902e393a0dd02cbefb48301d58bc6eb60edfda542aff0e720a4d4b7128d87bf09bdd9a104ceb0d102cb81897689dd6eab83218e8120a1dd13eee7018e000701eb0181a302000601eb01851e89240b8106001901eb0114ab010100000e0a3e0a0e0603011701180b02010a15000503ab0104011404305d1701030c0701041b11051011000a04dc010b8f28e909861c8b99bde8d910ed8fa58bcf0c84e6ace3dd07d4c190ee8105cf858caec502c6eb85cfab01c48d83afcd66dc9486d32ed8b7d4bd1c81ee998b09aba4ddd908b484ead907edc0bb8702e6d6f8f302cf95bead01d79ac8c561e995ab4384a68920cddcb912a48ab109c9e0ef04d49fbf02cea687779ff36fb7ad21b88f20a1dd1488890188000701c001858d02000601c001cb1e89230b8f06001a01c001fd0101000013f102000b9328ed09861c95a78685b510f397b6e9d30c8990de82a907d7a1f681bd05d187e7cdf102c7e0d280bf01c4d3cae6d967818ee6c72ee99e80891c8bf8b39f09aed2e6b508b787ffb507f0aa9fab02e7d7ffe702d08e8ab901d7e7fff1628caebf439cb5a520d9ba9512aad4ad09cd99f304d5f68302cf9eab77cae76fdfb921c49320a1dd148fa50191000801d8019901000601d801df1e89230b9306001a01d801f001020000130117011519170201051d0e020a0c011016000701c50113eb02000b9528ef09861c9aadea93e310f69bbfd8d50c8ba5f6d1cf07d8d2a8cb9b05d289959dc702c89bb8998901c4f6eec29f6793cc96c12ef1d195ef1c90fdc0a909b0a9eae308b8c9c9e307f1df91bd02e898c3a102d0cab0bf01d88edbc7629dfb8943a8bcf320dfa98312adf9ab09cef6b504d6e1a502cfdabd77e0a16ff3bf21ca9520a1dd1492f30cf5ef06b9f90386df01e1a16ea137e91e89230b950add0a830983038101e701a5694d372321150f0b070503011313ea010201be00190101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2342 0xda12af5098614819debfae3098c9999e6ad06d5dfa3fea1038488b3a28f01e8ebb8ae8979fba9db9737b887a9b921a1d198ef0b8b9b88a509fdcfd1a509af8ed0a903a9eff0b7038fda9ae301ffc390a152000a01ba01c0b99703000901ba0198b8ef03000601ba01cbb777d0e327f0a1208fd717f6c70e000701ba01b5c102000b01ba01a101001a01ba01cb01000908b701c902000da32af709861484a09be0e9098dc8e9dac706d6e089a0a30384c2f8c8ed01e98ec8abdb7a8ddce08537c0b5e5eb21a6d3bd8d0b8cf194af09ff90afaf09b0c3c2bb03aab08fe5039096c0e901ffe9d6a30189fee4b940b2d18124c5fa6000090dd00105999d8d04000501c9018de0e577e2e927f6a3208fd717fa950f000701c601b68302000901c601210da303001a01c601c801020000356c10020c0128070608040d0c12000713e3010fbb02000dad2b8109861493ac8adf870994b6f99fc906dbe483caad0386e7d38ac301eabe989ff57ae9dbf8ab37ea9e93e521bfdef2a30b959fd0e10a86d485e109b7cbfd9503acf1accb0392c3ff8701f1c2b2d174fc80c359000501af01c0abe703001101af018ecbcb5ab9892894ad188c9b0c000701af01b8cd02000b01af01ad01001a01af01ba01000606e701b92b8d098614a5baa9c3ab099cd4d8d8e506e1e8e396b90389c6f2f2f701ec90f891e17bd88e95bf389cb4fe9121ddeccbd70b9fa4999d0a8fd8ba9d09c089aa8103aff2e8df0395ade3ab01f39bbbcd75e590f754000501b201dfad8b03001201b201cbdf5ab98928b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201ab010100000fa902000dbb2b8f098614a8bcd9a9b1099e84a8ccff06e2e9c8b8bb038a81b899d501ecb4888fb37beac19aad38a4e3bac321e2eeeff50ba0faa5a70a919998a709c1be9c9303b0b3888d0395ea89b101f3bfd2b775f6d3d55e000501ad01e4c2d103001101ad018fe18d5ab98928bebb18a5bd0c000701ad01bc9b02000901ad01200dbb03001a01ad01a8010203000602d601000dc52b99098609a4f2b8928106e7edc2e2c5038ca692dbab01ede3d883cd7cc6c0b2d338cecbe8bd21fbfaa58b0ba9a8e1d90a98dceed909c8c6d6ed03b2f4a4f3039897c7cf01f4f4c4c976cea1ab40b2d18122feae570012099d0190cbf35ab98928dcc518b7c30c000701a901bee502000b01a901c501001a01a9019b010006048201cd2ba1098609aab0f7e2e906ebf0d7eacd038e90a7f6a301eef097fa957d908cc68b38f085da85229083b6830bb08192810a9edfe78109ce9a9fb503b4f5a2ab039a88dfe701f6859ff17794aca34e000501b0019384c703001201b001a1ab5ab98928f4cd18c5fb0b000701b001c0ed02000b01b001cd01001a01b0019101000805a5010f8b02000dd32ba7098609aebfe7bfb706eef387d0d3038fbff7eabd01efd9c7f38b7dc7a5d4d53989918f9b229f8aa2dd0bb583b69f0aa3a2819f09d2b8f5eb03b6b680b5039bbdd1f901f6f1e4af77c8f4bd53000501a901a2c59903001101a90191e1b55ab9892986d318d0e50c000701a901c2b302000b01a901d301001a01a9018a01000605a001d92bad098609b2ced79c8506f1f5b7b6d90390efc7ded701f0c2f7ec817dfebee39f39a29cc4b122ae918fb70bba85dabd0aa7e49bbd09d6d7cca103b7f6debf039cf2c48b01f7dea8ed77fdbcd74e000501a901b285eb03001201a901a1bf5ab9892998d918dbcf0b000701a901c3f902000b01a901d901001901a9010f8302000601a901df2bb3098609b6ddc6f8d306f4f7e79cdf03929f97d2f101f1aca7e4f77eb5d7f1e939bba7f9c722bd97fc910bbf87fedb0aaca6b5db09daf6a2d703b9b7bcc9039ea7b69d01f8caedab78b284f14e000501a301c1c6bd03001101a30192e1c95ab98929aadf18e6b90c000701a301c5bf02000901a3011f0ddf03001a01a301fb01000603f201f12bc5098606fdfef6cef10396ae87afbf01f3e8b7cfd97fdba39dc73a86ca998922eaacc29f0bce8eebb50ab9ed84b509e7d2a5f903bdf9d6e703a2c68cd301fb90bae579cfddbf48000501ab01f088b303001201ab01a1e75ab98929e0f11986f70b000701ab01ca9102000b01ab01f101001a01ab01e701010000010700810ee102000df72bcb0986078181a6b4f70397ddd7a3d901f4d1e7c8cf018092bcac913a9fd5ce9f22f9b3aef90bd3918fd30abeaf9ed309ebf0fcaf03bfbab4f103a3fafee501fbfcffa37a84a5d940b2d18123ffc9855f001101a40194e1f15ab98929f2f71991e10c000701a401cbd702000b01a401f701001a01a401e001000503ef010dfb2bcf0986078382f0f8fb0398d2e1f19501f59887c3f30180b7a2b5ed3ab0b2c7832383b7f7b50bd6bda7e70ac1b0dae709eedae0d303c0baf3cd03a4f3caf141000601a401a7ab9503001a01a4018ccd5ab98929fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a401db01000503e9010dfd2bd10986078483d69afd03998da797f301f5bb97c1c50180c9d5badb3ab8e183b52388ba9bd30bd893b3f10ac2f1b8f109f08fd2e503c0fb92fb03a5aff0f701c197f3837ab8edf340b2d1814e000501a701c7fee903000d01a70195a1fb5ab9892a84fd199ccb0c000601a70103cd9d03000a01a7010dfd02001a01a701d9010100000ecd02000e892bdd0986078a88b5e789039becc780a701f78df7b3b10181b887d7ef3aeaf7ede123a6c7f5870be297fcad0acbf5edad09f8ccffd103c3fccf8f03a899d59b01c1d9fdab7ba1fea740c8d4b9570005019e01cdffe103000d019e0196a28f5ab9892aa98919b29f0c0012019e011e0e8903001a019e01cc01020000000e932be70986039e91a1c1fd01f8bdc7a7cb01829486f0953b94e09bdb23bfd3aa9d0beac6b8df0ad3b9c3df09ffd5baab03c6bdebf503aac793b901c2e3d2e97bf9cbfd40f6c6a34e0005019801dac1db03000d019801978cf55ab9892ac79319c4a50c00120198011d0e9303001a019801c10100050198010e9f2bf3098601fa90a799b7018382b98da93bc6f7868723dde183d10bf4cb819b0adcbdf89b0a8892e79703c9bfa88903adb0f7dd01c488eccd7ce2dcb141adceef1da2d3af11e9c4870999c2b704979e9902c1928f01988d895ab9892aeb9f19d9f90cf5ef06b6ab02f5e501e0a375bd35b320851c0e9f0ad70a830983038101e701a5694d372321150f0b07050301130eb501010195003f0101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block11 (.nil))
      27 2392 0x1703220d18010e070101052b080a040410000000080b05481112081a061401010c21000b0df601bd2a9109861fb196cfbfb112eaa7968cb708c7cbfeb49906a3b7dcd9bd02ed99aa91b301db8f99a48572e3b1e89b3495f3ddf51fa6df85930ab7caacb109b2aaf1b108e8ba85a50390e3d0bb02f893acb701f0bbe3bd56000a01bc01b7cd9103000901bc019a9da703000601bc019fbb70cab725c3bd208fd716c28b0e000813c501d701000601bc01b12085220cbd06001a01bc01e901000502f901e302000cc12a9509861fbb9ec493c512f0abf5d8c308caab9e9ccd06a5b9a79dc102ee8eb4deef01dbd5b99fa9738897f1f734a6d0d6d91fb0e3cdcf0abaf6c4c509b5acadc508eba3e9c90391e48f9702f98bf8c301f188efc15a000a01bd01c3a402000a0fa1019bf2f303000501bd0185ca9770eec325cfc1208fd716c9a70f000701bd01b5e302000601bd01c52085220cc106001a01bd01e201020300070698010cc72a9b09861fcaaab391e312f9b3858ad508ceba8df99b06a8bbd783c702efbe84d38901dcbee9989f73bfb180c134bfdc8bef1fbfeabaa90abff8e8e309b9eec7e308efc2bfff0393a4eda102fac0ead501f1fcc1c757000a01bc01d4e78303000901bc019eb3a503000601bc018aa171a4d525e1c7208fd716d4910e000801bc01b501000601bc01e32085220cc706001a01bc01d701000502f501d502000cc92a9d09861fcfaeadbbed12fcb5b4f0db08cfe9ddedb506a9bcbca5c902eff8c9f9e701dce1f995f173d1e485af34c88ac8a11fc4ecdec70ac1cef4ed09bbafa5ed08f0f7b2910393e58ccf02fafd90db01f2a387c95a000a01b901dad2cd03000901b9019f9e8b03000601b9019fcf71b6db25e7c9208fd716d7df0e000701b901b7fb02000501b9013eed2085220cc907001a01b901d40100050ca8010ccd2aa109861fd9b6a290811382ba94bce708d2c8fdd5e906abbe86e9cd02f0edd4c7a301dda899919573f6ca8f8b34d8e7c1851fcef1a7830ac4fb8d8109beb0e28108f3e196b50394e5cbab02fbf5dce701f2f093cd57000a01bc01e6a9e103000901bc01a0f3d703000501bc0186caab71dae725f3cd208fd716defb0f000701bc01b98702000601bc01812085220ccd06001a01bc01cd0101000010c302000cd32aa709861fe8c2918e9f138bc1a3eef908d6d7edb2b706aec0b6cfd302f29da4bbbd01de91c98a8b74ade39dd534f1f2f69b1fddf893dd0ac9fdb19f09c2f2fc9f08f7ffeceb0396a6a9b502fdaacef901f3e3e5d360000a01e901f7ecbf03000901e901a3b48903000601e9018ab57290f92685d3208fd716e9e50e000701e901bad902000601e9019f2085220cd306001a01e901c20102000010081124051a0703010118130503150110000000100134181601010e071b0c0802030e28000501010607d0010000000cd52aa909861fedc68bb8a9138ec3d3d4ff08d887bda6d106afc19bf1d502f2d7e9e29b01deb4d987dd74c096a2c334faa1b2cd1fe2fab7fb0acbd3bda909c4b3daa908f9b4defd0396e6c8e302fde6f4ff01f48aabd55a000a0ab201fdd88903000901b901a49eef03000601b9019fe372a2ff268bd5208fd716edb30e000701b901bb9f02000601b901a92085220cd506001a01b901bf01000601b901db2aaf09861ffcd1fab6c71397cae3879108dc96ad839f06b2c3cbd7db02f487b9d6b501df9e8980d374f7afb18d3593ace7e31ff281a4d50ad0d5e1c709c8f5f4c708fdd3b5b30398a7a6ed02ff9be79101f4fdfddb56000a01b9018f9ae703000901b901a6dfa103000501b90187dfed72d991269ddb208fd716f89d0f000701b901bcf102000601b901c72085220cdb06001a01b901b501010000000ce52ab909862095e5de88f913a6d6d285af08e384bcc8a106b7c7c681e502f6ac94988b01e0cdd8f4ed75d3aec9b335bd9595dd208b8cd9eb0ad9849df909d0b9caf90984dbf08d039ae8c3d30381c9a5af01f6bedbe55d000907c00125acb4d904000901ea01aaf59f03000501ea0188cad373b3af26bbe5208fd7178aa30f000701ea01bfcf02000501ea013ff92085220ce507001a01ea01a501010000010101180e070201180f0202020201161c0d04020301160000001e0d0415041305051201130202011817011602011434000a078f010cf92acd098613c4eeb081eb08f0e0dbd2a506c1cfbad5f902faf5c99bb701e3acf8dda1778bacf9ff3690e5f1d120bda3c4970ae9e196dd09dfc0f7dd0992ece5c1039feafd9f0386a4a1eb01f9c097f971b4b9b755000501b501d2a7ff03000901b501b3a19b03000601b501a09f74e7eb26f7f9208fd717aeaf0e000701b501c58b02000601b501dd2085210cf906001901b501108502000504a001fd02000cff2ad3098613cdf5bfb3fd08f4efcbaef306c4d1eabbff02fca5998fd101e496a8d69777c2c688c936a9f1a6e720ccaab0f10aeee3bafb09e48391fb09978bbbf703a1abdba90387d993fd01fab3e9ff71e981d158000501b901e2eac903000901b901b5e1cd03000501b9018ae0a9759dfd2789ff208fd717b9990f000701b901c6dd02000501b90140fb2085210cff07001a01b901fc01020000010700810ff702000d832ad7098613d3fa9f808908f7ceeb97a706c6d3b5808302fd9aa3dd8d01e4dcc8d1bb77e7ac92a536bace9fcb20d6aef9ad0af28fd38f09e784ce8f0999f5a09b03a2ac9a850388d1e08901fb80f683728c878d62000501b201edeca503000901b201b7b79903000601b2018b8575c289279683208fd717c0b50e000701b201c7e902000601b2018f2085210d8306001a01b201f601000502e8010d852ad9098613d6fccee68f08f8febb8bc106c7d49aa28502fdd4e983eb01e4ffd8cf8d77f9df979336c2fcdbfd20dbb19dcb0af3e5df9909e8c5ac99099baa92ad03a2ecb9b303898e868f01fba7bc85729dc9eb40b2d18123f3ad935d000901b601b8a1ff03000501b6018ba0b375d48f279c85208fd717c4830f000701b601c8af02000501b60141992085210d8507001a01b601f3010100000fd102000d9d2af1098613fb998caed70989b9f9fdf906d3ddd9ba9d038393a8d4d301e8a598b2e579d6c3d1bb37a7aab0d52197ccd0b30b87eef09109face959109aca4ec8503a8efb1db038ee1ced701fef6849d0189fee4b940b2d18124b5b7bb11c7fee90999c2b70596f0b302c1928f018da0db77acd727e49d208fd717efab0cf5ef06b6ab03b4bd01e0a375bd35b32085210d9d0ad70a830983038101e701a5694d372321150f0b07050301130fd0010201b900330101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block12 (.nil))
      29 2125 0xbdb29af09861dbad4e5b1c711d6b2f084910884aeb2f69f05f290fad6db02d6e4e6a7b501cdd68a97d36bddecfa8d30fc8ecee31db0ef95d509e5cfdcc708e8c6efc708a39aacb302f897cfed02e188e49101e1dafcdb58000501d10146cec79d2299b5e713a187e50a8b9cbb04f1aca102c1928f7d88ed6b8685239cdb208fd715919d27000701d10199f102000501d1013ac72085220bdb07001a01d101b901010000650e02010612310117230b030c12000907e001129d02000be729bb09861dd8ecc3ae8311e8c18ee8b5088ccc92afbb05f895daa2e702d9c4868fe901cfa8ea89bf6ccc9f97a131aea5b98f1dcefcef8909efd4a58308f1cba48308abd7d99f02fb998c8102e3f2c8b501e3c2a0e70189fee4b94796f4f122bcbba368000901ba01f6ad8502c1928f7e89816b868523c0e7208fd715a6f116000701ba019d9502000601ba01832085220be706001a01ba019c01020000128102000bf329c709861df784a1aabf11facfadccd90894e9f1e8d705fe9ab9eef302dca3a5f89d01d0fbc9fbab6dbad1b4b531e0bca3bb1ded8ac8bd09f9d8edbf08facfd8bf08b495868b02fe9ac89502e6dcacd901e5a9c4f3689ec29d64000501d201dfc0df03000901d201fbade903000501d20189956baed923e4f3208fd715bcc50e000701d201a0b902000601d201bf2085220bf306001901d2011280010200001304010f39060603040439041200050cb20108099701ef02000bfb29cf09861e8b948ad2e71286d8ece4f1089aa8b1b9bf06829dcef6fb02de8dbb939501d28889f1f36e849dc7ed3281f695831e8193d9b50a80b19de70980d2d0e708b9e8ced303809bc5cd02e8cdc4f101e6c3dcfb68e4cd9540b2d18122f6ef8766000801ba0104fed98102c1928f7fdecd6bf6f123fcfb208fd715cafd17000701bb01a2d102000501bb013be72085220bfb07001a01bb01ee010005068e01d502000c8729db09861ea9abe8cfa31298e78bc99508a2c690f2db0688a2aec38702e0ecdafbc901d3dae9e3df6ef2cfe58132b48cffaf1e9fa1b2e90a8ab5e6a30989d785a308c2a5fbbf03839d81e102ebb7a99501e8ab818769cdddc95e000501b80199f4c303000901b80183d9e503000501b80180dee16ce39524a187208fd715e0d10f000701b801a5f502000601b801a32085220c8706001a01b801d401000607dd018d29e109861eb8b7d7cdc112a1ee9afba708a6d580cfa9068ba4dea98d02e29caaefe301d4c499dcd56fa9e8f3cb32cd98b4c51eaea89fc30a8fb88ac1098e999fc108c6c4d1f50384dddfeb02ecec9ba701e99ed38d6a82a5e35a000501e001abb7a103000901e001869a9703000601e0019eeb6d99a724b38d208fd715ebbb0e000701e001a7c702000601e001c12085220c8d06001a01e001c7010100000a10290531071713020a0b10000507dd010c02010411011b03110361173d0d0e0f000b07df019129e509861ec2bfcca1d512a7f2fac7b308a9b4a0b7dd068da6a8ed9102e391b5bd9f01d58ab9d7f96fcecefda732ddf5ada91eb8ace7ff0a92e4a2d509919adbd508c9aeb6990385de9ec702ede4e7b301e9ebdf916aa5ab9f5a000501bb01b78eb503000901bb0187efe303000501bb0181c9c76dbdb324bf91208fd715f2d70f000701bb01a8d302000601bb01d52085220c9106001a01bb01bf0101000011b302000c9729eb09861ed1cbbb9ff312b0fa89f9c508adc39094ab0690a8d8d39702e4c185b1b901d5f3e9d0ef7085e88bf132f780e2bf1ec7b3d4d90a97e6c6f30995dcf5f308cdcd8ccf03879efcd102ef99d9c501eadfb1976ad9f3b964000501bb01c8d19303000901bb018ab09503000601bb0189d16df3c524d197208fd715fdc10e000701bb01aaa502000501bb013cf32085220c9707001a01bb01b20102000011a302000c9f29f309861ee5dba4c89b12bd83c991dd08b381cfe5930694abeddb9f02e6ab9accb101d780a9c7b770cfb49fa93398bad4871edbbce5d10a9ebef79b099bdfee9b08d3a0d59703899ffa8902f18af1dd01ebf9c99f6b9ffeb164000501cf01dfffbb03000901cf018ddbad03000501cf0182df896ebbdd24e99f208fd7168bf90f000701cf01acbd02000601cf019b2085220c9f06001a01cf01a2010200001a0203022920141e0b0d06130c120007039b01119b02000ca329f709861eefe3999caf12c388a8dde908b5e0efcdc70696adb89fa302e7a0a599ed01d7c6c9c2db70f49aa98533a997cceb1ee5c1ae8d0aa1eb8faf099ee1aaaf08d68ab9bb038aa0b8e502f283bde901ecc6d5a36bc383ed40b2d18123ebd6cf67000901b8018fb0f903000601b80189e56edfe924f5a3208fd71693950e000701b801adc902000601b801af2085220ca306001a01b8019a01020000000cab29ff09861f83f382c4d712cf91e7f68108bb9faf9eaf069ab0cda7ab02e98abab4e501d8d389b9a371bde6bcbd33cad1beb31ef9cabf850aa8c3bfd709a4e4a2d708dbde8283038ca1b69d02f3f4d68101ede0edab6c898ee561000501e2018384f703000901e20192dc9103000501e20183df9d6fa881258dab208fd716a1cd0f000701e201afe102000601e201d72085220cab06001a01e2018b010100001a1505131d3006010b0302020c000000041004253208020e0a1803090a0101011026000a01bf010caf2a8309861f8dfaf798eb12d596c7c28d08bdfecf86e3069cb297ebaf02e9ffc582a101d999a9b4c771e2ccc69933dbaeb7971f83cf87c10aabefd7eb09a7e5deeb08dec7e6a7038da1f4f902f4eda28d01eeadf9af6cac94a140b2d181248edc8b11c7fee90999c2b70594b1dd02c1928f018489f96fcc8d2599af208fd716a8e90cf5ef06b6ab03b0ed01e0a375bd3deb2085220caf0ad70a830983038101e701a5694d372321150f0b07050301131183010101b500310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block13 (.nil))
      28 2506 0xb9328e709861c85c6b1c6df10e9ddb7aab90c82b0b9e7bb07d2fbf69ef705cdf4bd8e9302c6a9a7b4fd01c3e5caeccb66c7bfcb952ecf85d0db1bfc9cfd9d09a9b4a9df08b2acb4df07f0aa9fab02e68ee6f502d08e8ab901d6efa4935e000601c101cfe1b120c794ff13c4a69909cd99f304d3a7c902cf9eab7787f56fdfb921c493208fd7148fa50cf5ef06dab703869901ea8f75bd37df1e89230b933b001901c101148502000509a601ff02000b9528e909861c8acaabf0e910ecdfe790bf0c84c4b7b0ad07d4abc6939105cef5a2b09502c6e3ecdbdb01c488daea9d66d9f2d0832ed7b48d8d1c819fa1bb09ab8ab5e908b3ed92e907f1df91bd02e6cf86a302d0cab0bf01d795ea9560000601c501dcce8720cd80c913c7e6df09cef6b504d492af02cfdabd779da36ff3bf21ca95208fd71492f30cf5ef06dbd10386df01eab975bd37e91e89230b953b001a01c501fe01000909a601f302000b9928ed09861c94d2a0c4fd10f2e4c6dccb0c88ecb2c29107d78ae5fbc505d0f6ecf49902c7d8f7a99701c4cefae5c166fed8d9df2ee89185f11c8ba3e9f709aeb6cdfd08b6eecefd07f4c8f5e102e7cfc4ff02d1c2fccb01d7e2f69960000501be0147f6a7b320d8d7dd13cee7eb09d2afb904d5e7fb02d0d2e177c7ff709bcb21d699208fd7149a8f0cf5ef06de850387eb01eb8d75bd37fd1e89230b993c001a01be01f201000609a6019f28f309861ca3de8fc39b10fbebd68edd0c8fa8ab9ce707db99d5d89305d3f99cda9f02c988c79db101c5b8aadeb767b5f1e8a92f819cbb871c9aaad6d109b3b8f29b08bbb0e99b07f8e7cc9702e990a38902d2f7eedd01d8d6c89f5c000501e60143e4e2f920ea9abb12beb2a109d7c4ff04d8a8ad02d287977888896b868521e89f208fd714a4f927000701e60189bd02000601e6019b1e89230b9f06001a01e601df010100001601030513141a15040117190d0c0e000000080a092e0216020c0c1830010c24000a0fab010ba728fb09861cb7edf8ebc31187f595a6f50c97f8a1c0af07e0d895a8fb05d7fcb1e2a702caf2dcb8a901c6c4ead4ff67ffbdfbe12fa2d6accf1caeb3e7c909ba91a2c308c1b3e1c307febb94df02eb91a0c102d4e986f501d9f0e0a75d000601be019581b12181c8e312cbc69909deb78704dbd3c502d3f7df78ddc16b86852280a7208fd714b3b126000701be018bd502000601be01c31e89230ba706001a01be01c701000601be01ab28ff09861cc1f5edbfd7118df9f4f3810c9ca09cd29307e3b7b591af05d9fdfca6ab02cbe7e785e501c78b8ad0a368a4a485bd2fb3b3a5b31cb8b8b08509bdbdbad708c4b59dd70881a4f98302ec91df9d02d5e1d38101dabdecab5c000601be01ad90cd218d9ff712d2909509e1f08b04dda99113000501be01889d6b8685228cab208fd714bacd0e000701be018ce102000601be01d71e89230bab06001a01be01bb01010000000bad298109861cc6f9e7e9e11190fca4d9870c9eb49a9b8507e4e78585c905dafee1c8ad02cca2acacc301c7ae9acdf568b6d78aab2fbbe1e1e51cbdbad4a309bf93c6e108c5f5fbe10882d9eb9502ecd1fecb02d69df98701dae4b2ad63000601c101b9989b21938bc112d5b59309e3cccd04de93f713000501c1019dcb6b86852292ad208fd714be9b0e000701c1018da702000601c101e11e89230bad06001a01c101b50101000013a502000bb3298709861cd685d6e7ff119a83b48b990ca4f092f5db07e8f5f4e29705de8191aeb302cdd1fca0dd01c897cac6eb68edf098f52fd4ed96fb1cccc1c0fd09c495eaff08cab895ff0886f8c1cb02ee92dcd502d7d2eb9901dbd884b366000501c50144ddaf8521a4ce9f12dfa48d09e8e29304e0d4a902c1928f79ddd56b868522a4b3208fd714c98527000701c5018ef902000501c50138ff1e89230bb307001a01c501a4010008069901138302000bbf299309861cf49db4e4bb11ac91d2efbd0cb1e884ab8707f193d49bb305e485f0fabf02d0b19c899101c9eaaab8d769dca2b68930878481a71ceacf9ab109ce9ab3bb08d3bccabb088fb5eeb702f19498e902dabccfbd01ddbfa8bf61000601be01a5dcd921c7d3db12f3828109f38d9f04e5d58d02c1928f7adde96b868522c8bf208fd714ded926000701be01929d02000601be01bb2085230bbf06001901be01138202000507e4010bc9299d09861d8db198b6ed11bb9dc1eddb0cbccbf897c107f881e3e0b505e989eba4c902d2d5f6cae701cb99faacf16ab8a1ceaf30b0ecafa11d83dacfc709d6c8efed08db80a0ed0896bea99102f3d5b5cf02dcea8ddb01df8086c95d000601c101e282df21e4edcd1383baf709fbdbe904e9eb8b13000501c101c8cf6b868522e6c9208fd714f0df0e000701c10194fb02000601c101ed2085230bc906001a01c101e70101000012e302000bcb299f09861d92b592e0f711be9ff1d3e10cbedff5e0b307f9b1b3d4cf05ea8ad0c6cb02d390bbf1c501cbbd8aaac36acad4d39d30b99aebd31d88dcf3e509d89efbf708dcc0fef70897f39ba302f495d4fd02dda6b3e101dfa6cccb66000501d50145ee8aad21ead9971386dff509fdb8ab04ead5f102c1928f7bddfd6b868522eccb208fd714f4ad27000701d50195c102000501d50139f72085230bcb07001a01d501e2010200004301040414171504100305120617010e0a0112180008039001d902000bcf29a309861d9cbd87b58b11c4a4d19fed07fc90d3bd8305ec8c9b8acf02d485c6bf8101cc83aaa5e76aefbadcf930c9f7e4b71d92e1bca109dbcb948b08dfc2bb8b089adcffc702f59693d902de9effed01dff3d8cf5a000601bf018699c921f6b0ab138da9f10a80f1af04ecabbd13000501bf0188d96b868522f8cf208fd714fbc90e000701bf0196cd02000601bf018b2085220bcf06001a01bf01d8010200000107008112d302000bd129a509861da1c181df9511c7a78185f307fdc0a3b19d05ed8d80acd102d4c08be5df01cca6baa3b96b81ede1e730d2a6a0e91d97e3e0bf09dda1a09508e1839995089c91f1d902f5d6b38702dedba5f301e09a9ed164000601d10192a19721fc9bf51390ceef0a82cdf104ed96a313000501d1019e876b868522fed1208fd714ff970e000701d101979302000601d101952085220bd106001a01d101d20102000014090f04230c100403340a0205060e14000701c00112c902000bd529a909861dabc8f6b3a911cdabe0d1ff08809fc399d105ef8ecaf0d502d5b596b39b01ccecda9edd6ba6d3ebc330e38399cd1da1e8a8fb09e0cdb8a908e484d5a9089efbd5fd02f6d6f1e302dfd3f1ff01e0e7aad50189fee4b946aab0b32287f389139798eb0a8686f504eeebef02c1928f7cc8e36b8685238ad5208fd71586b30cf5ef06b6ab03989f01e0a375bd3aa92085220bd50ad70a830983038101e701a5694d372321150f0b070503011312c8010201b900310101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xfd30200050601cd0100053c01cb02020631140413020101010711180c0c0110050fc91600051b01bd0221020f22140c09060130030e0301030110050fbb1600053301ad0100050601ab01000506019d010005060193020100000f8d021c010416190328070119090f0c0b010110050f8b020300000f852200050601fd0100050601e90100051d01e3020219335512021018280404010c050ee1020300000edd1800050601db0100050601cf0100050601c3020100000eb702010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block15 (.nil))
      36 279 0x11c102741903110710070111040318170e01090101120502000011b51c00050601a50100051f019d02164c0f0405170112050103060f010e05119b02030000118d020100001187021206191818070a02010301151b04050301040602143600051e01ed021d010303181816020801081f11060109020204040301161900054901e50100052101db021102010e371602032d01010111060101100510d90203000010d71c00050601cf0100050601c50100051c01c1021d020419181e120a23030d0704010e0502000010b71700050601a7020100001087020f09130336110318180c01040501010110050200000fff020100000ff902080d041108021c140810420401020e050ff7020300000ff502014000450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block16 (.nil))
      35 214 0x13f50200050601e30100052001cb023e07011a0f210b060301020118180d050601120502000013bf1b00050601b90100050601a70201000013850700050601eb0100050601e50100052101db02482010170111020201021c14020a0607100512d91600052101d50100052101cb02200418230c011102022c060406080503100512c91600051d01bd02010000129f020f022d191901290207050a080c05129d0203000012831e00052101f1020f22130401090f17012e010310050101100511ef0203000011d70201000011cb02012400450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xfd30200050601cd0100054001cb02171b0411020118110401010114041a0a0104070114050fc91a00051b01bd0217032b010301130f0c0101280809080810050fbb1600052501ad0100050601ab0100051f019f021808060c182902021a01170104150e050f9d140005210195020100000f8d020f06050112070c181f0202012f01170210050f8b020300000f852200050601ff0100050601e90100051d01e30204120d247d01020329080d0c0c050ee1020300000edf1800050601db0100050601cf0100050601c5020100000eb702010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1367,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block18 (.nil))
      36 284 0x11c30219060148080c0102010425100a0201010101120502000011b51c00050601a501000521019d020101011f0f02781107100813050908081005119b02030000118f0201000011870238180a0e101a17040302070e013000071601ed0210100a2630042a010307050703010e0502000010e51700051d01db0213060712180c1c011f2c03020c0510d90203000010d71800050601d10100050601c50100053101c3023a08060a0e18180e0a061002180c07020301120510c1020b0a1f153323010a010a010f0c0504000010b92c00050601a702010000108902080b042f0319080b02010111290a020410050200000fff020100000ff9021d110a0711181503181701021002030210050ff7020300000ff502014200450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1367,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block19 (.nil))
      35 267 0x13f70206160d0408010e0a1104023111060101100513f50203000013e31d00051a01cb0205021f1818182702030d050b0c0502000013bf1500050601b90100050601a7020100001387021a1a1315150404020d05060122070701100513851c00052901eb0100050601e70100055501db020c0a030a4d05010201181a0f010301010101120512d91800051901d7020a0b0101011810012b091f2901030e0512d51400051901cd020c110318180c0c13010430090e020e0512c91400051d01bd02010000129f0219051219011718190c150e020c05129d0203000012831e00051f01f10248181404080c04180d1001080a010e0511ef0203000011d70201000011cb02012200450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block14 (.cons rankEight1155Head1283component_07Block17 (.nil)))
      16 1198 0x15cd0201000015ad026e0406161a0810070a010617012e0201100515ab0203030b5201021841073c1a1601010a01100515a90205000014e902041b06121206110202180317010c05060101120514e74f00051d01c50100051d01950204330b160801380f050101010c051493020300001489020100001483020120001301010a02aa01c902000add28b109861afddbcad6d110989dace7970bc894fbb7b507adf688ddb905b2df8ef7dd03edb1d3e7e702b9fcd89f9302a88498d7f101bcb19baca50186c7dcd6bf62d6ddc7fb3ee5deb9b72ced9ef2951af4dfaaf308fc9fe3d10889d8c8d107ca9695c507c5f7bf8f02d8c8989b02c3b2879702c1fd958501cedec1dd01c284b7c101c197f3830193d5e5e7018acca7d30195000503e4015dfcb59344f4eb9f1fa9bcb112e5d7b709ec8fa905f0cfa102d7d5d172c79b6bc29760e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16ea135d11e892f0add43001a028301c8010ae5020300000e221404171601022507040114000602800108240409012b0419160a0d0102010e0f000901ec0115a902000ae528b909861b91ebb3fef910a4a6ebffaf0bd0e4f1dafd07b3b4c8aea105b6e2a3ffe503f0a1d0c8ff02bbe6edba8b02a9e0fd929901bdbddba2ed0187ac8aab9763a0a9dbb32d8ed8e3dd1b88e8bbeb0982f893f9088fdbc0f907cfe9de8d02dac995d302c5a39faf01cff8d9e5018bb3d6cb45a89df71fc0ead912f3d9cf09f3bb9105f580c902d9d5f9739cd36c92af61adaf20b9e5208fd713bca308eced06b6ab02f9cf01ab000501da0135f91e89270ae507001901da0115a8010200001303322904030f1e031402030c13000a04e8010af728cb09861bbf8f80f9d310bfbc9a95e50be498dbeaff07bfe197c48b05bfe9b3b1f703f6ddc9a3d502bff5dd96d901bff9eb8dcf64c5f587912dd9fb839f1bb5fd81f90991ff80d3089da28fd307dcc5e1af02df8baff102c9c1f5e501d2d3cff763000601c4019beffd1ff5b2f313939ec509b58ad704c7d0b502c8d4af74dcf16dc6e520eff7208fd713dce126000601c40102fec503000501c40136d31e89240af707001a01c401e501010000000b8128d509861bd8a2e4cc8510cec88994830beefccfd7b907c6cfa7898d05c4edaddc8103faa9c59d9302c29ab7d8af01c1a9bb81e965a1f49fb72e83e3b1991bcf88b78f099aadbd8508a4e5e68507e3ce9c8902e1ccccd702cbefb48301d494ae8169000501d90146dc8fab2092cce513a4e1a309bdd9a104cbe6b302cb818975c7d76eab83218e81208fd713eee727000701d90181a302000601d901851e89240b8106001a01d901c101010000090b030f302116031602020a080103011016000701c601149302000b8f28e309861bfbbebcf2cb10e3d8d7dead0bfe88bed5d707d09cd6b6c305cbf2f2ca8f02c5b49ce7c101c39faaf1a766a2d9c1b92ebea8d7f71bf298b4e109a68891cb08afaaf8cb07edc0bb8702e58ea89902cf95bead01d6a2988f0189fee4b947b6888520bbbdeb13bda58d09c9e0ef04d1d1fd02cea68776dd996fb7ad21b88f208fd71488890cf5ef06b6ab03858d01e0a36ea137cb1e89230b8f0ad70a830983038101e701a5694d372321150f0b07050301131492010201bf00170101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1821 0xfa902000dc52b93098614ac8b8d8c99099fd6c0919706e483d9d9b3038ac7c085dd01ecde8ce9eb7c80c3d5f538aee4c9fb21e8efc5fd0ba2fac1ff0a92ffecff09c8c6d6ed03b0fff9d5039897c7cf01f4f4c4c9768bcfdd408eba9722feaeaf61001101d9018ffad55ab98928dcc518b7c30c000701d901bee502000901d901200dc503001a01d901a8010200001405230806420613050701070402031400050b89010510040606112e020130040d06020e0f000501010706d70100000dcd2b9b098609a591f58bef06e884cdaaeb038cb0d1d9a501ede9fde8e37cc9e6bcfd38d08bd5f321fcedb3c50ba9cf91970a98ffb49709ce9a9fb503b2ffe6dd039a88dfe701f6859ff176d1b3a551000501ac019384c703001101ac0190cfdd5ab98928f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac019d010100000f9702000dd32ba1098609a99ebce7f106eb85a487f5038ddfbef7fb01eed2f2c7fd7d80e0caa338e988feed228bebe5db0baececcc90a9dbf89c909d2b8f5eb03b4bfd8c3039bbdd1f901f6f1e4af7785ddfb58000501a901a2c59903001201a9018fc35ab9892986d318d0e50b000701a901c2b302000b01a901d301001a01a901960100050d9c010dd92ba7098609adab84c3f306ee85fae4ff038f8eac96d101efbbe7a7977db7dad7c9398286a7e7229aea97f10bb3ce87fb0aa1fedefb09d6d7cca103b5ffcaa9039cf2c48b01f7dea8ed77ba88d14f000501a901b285eb03001101a90191cfa95ab9892998d918dbcf0c000701a901c3f902000b01a901d901001a01a9018f01000603fa01df2bad098609b1b7cc9ff506f186d1c2890390bd99b5a701f0a4dc86b17deed4e4ef399b83d0e122a9e8ca870bb8cdc3ad0aa6beb4ad09daf6a2d703b7bfbc8f039ea7b69d01f8caedab77eeb3a74e000501aa01c1c6bd03001101aa01928f8f5ab98929aadf18e6b90c000701aa01c5bf02000b03f701df01001901aa010f87010104000601aa010ef302000df12bbf098606fa88d5d9a70394c9e191a901f2dfbaa3ff7f93c38ce139e5fbcbcf22d6e3e0c90bc7cbf5c30ab3fdb4c309e7d2a5f903bbff91c103a2c68cd301fb90bae5798bb3a9408eba9723f088b355001101a70193cec15ab98929e0f11986f70c000701a701ca9102000b01a701f101001a01a701f20102000001070081000df72bc5098606fd89acb6b10395f8ceafff01f3c8af83997fcabd9a8739fef8f4c922e5e292df0bcccbb0f50ab8bd89f509ebf0fcaf03bdbf83a703a3fafee501c0abaec579bfddff408eba971d929ab95b001201a3018ea75ab98929f2f71991e10cf5ef06b2dd03cbd714000a05c3010df702001a01a601eb01000601a601fb2bc9098606ff89e69f8d0396ed9799e301f48ea7c2d57fef8ecdcb3a8fccbac522efe189c30bcff5d8c10abbbcedc109eedae0d303bebef9eb03a4f3caf101fcc5acf779e2cfe348000501a70189f49103001201a701b8eb6ac9f329fefb08000701a701b9f302001101a701fb01001a01a701e701000502fc010dfd2bcb098607808a8393bb0397a7bbced501f4b1a3e2b3018081b7a7ad3a97f69dc322f4e0c4f50bd1caeca70abcfcdfa709f08fd2e503befef58d03a5aff0f701fce9c3e179f488d5408eba97248f89d711be8fef56000d01d50194ce8d6ac9f32a84fd09000701d501bbc502001001d5010dfd02001a01d501e501010000020d030c0c150201116631180303060d100000001b0618180e0901180612040e01040101102a000a0585010e892bd7098607868bb0cdcf039a85968c8101f6838da0e70180efabc1f93ac9f0efb72392dda9a10bdbc9e38b0ac5fc8a8b09f8ccffd103c1fed8d903a899d59b01c0ed93dd7adcde8140a4b19f4e000501a101c48db703000d01a10195cdd96ac9f32aa98909000701a101c5b102000f01a1011f0e8903001a01a101d701010000000e932be10986039ca8cc94bb01f7b1fabfbd0181caf782e33af3c1dead23abdad29b0be3f3c6890acdbbc38909ffd5baab03c4bec18303aac793b901c1f69bef7bb3fabb40d289a54e0005019e01d0c8ad03000d019e0196b8836ac9f32ac793090007019e01cdcb02000f019e011e0e9303001a019e01cd010100000ec102000e9f2bed098601f983e3fdf10182b8eb9daf3ba5bcb0a123c9d7b6c70bedf2bced0ad6baeded0a8892e79703c7bea4cf03adb0f7dd01c39ad8eb7c9ccfe74188f2f94b0005019801dfc2a103000d01980197b7cf6ac9f32aeb9f090007019801d7b702000f0198011d0e9f03001a019801c0010200000eb902000ea72bf509860183828e84b73bc6e3bc9923ddd5a48f0bf4c78c850adcbab5850a8de6afdf03c9be91d703afa28ff501c488ac937ce2b3af41adb9b11d929ab911e9be990994acf10494f1bf02bfddd901988cd76ac9f32b83a71ffdd11398970bddff06b2dd02f49301dfa574fb35951ff31c0ea70ad10a830983038101e701a5694d372321150f0b07050301130eb80102019b00330101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block22 (.nil))
      29 2298 0x11060712182e020f0715050314020e0000001f010301181206180a0b02161704130201031225000501010708fb0100000cd32aa109861fd6d291b4c91380e4bdd2df08d1e7edbcf106aaf6e9f0f502f0cda4befb01dd94e2d8fd73ecb3d9a334d497bfed1fcc8e8cdb0ac484d9c909bdc696c908f7ffeceb0394c287c302fdaacef901f2daeaf559000a01bc01e38ca903000901bc01a0b8cf03000601bc01bec37290f92685d31ffdd116e9e50e000701bc01bad902000601bc019f1ff3220cd306001a01bc01d101000508f201cf02000cd52aa309861fdbd3a1faaf1383e594afe908d396dadbc706abf786e5a302f187c8f3ed01ddb7def8db73fedcb38534dcc1a2eb1fd18dc88d0ac5d9edaf09bf8688af08f9b4defd03958282e502fde6f4ff01f3819ba35a000a01b901e8f4cf03000901b901a1a2f903000501b90186d3e572a2ff268bd51ffdd116edb30f00080fe9019f01000601b901a91ff3220cd506001a01b901ce01000508eb010cdb2aa909861fead6d3cbe1138ce798c78708d7a3a2b7c906aef7ddc2ad02f2b6b692c301dea0d3d7f574b5d6c0ab34f5becbe51fe08bfaa30acad9a8e109c3c5dde108fdd3b5b30396c1f4cb02ff9be79101f3f4acad57000a08e501faadc103000901e301a3e1f703000601e30193cb72d991269ddb1ffdd116f89d0e0008108601f101000601e301c71ff3220cdb06001a01e301c30101000004262415050130040f0401011100050eb001040302060d06090f602c0103182f021010000a0ead010ce52ab309862083dca6a8df139beaca98b908de8dc4d0f706b3f8ee889302f4d9ec9afd01dfcfc0f6cb7591a28195359f8fbadb1ff989a39d0ad3838bdf09cb8596df0984dbf08d039981dcf50381c9a5af01f5b49e935700090782012597b6ff04000901b201a7f5c903000501b20187fdf573b3af26bbe51ffdd1178aa30f000701b201bfcf02000501b2013ff91ff3220ce507001a01b201b301000601b201f92ac7098613b9f1adbb9d08ebe28983d306bdfb8f93df02f9a0d8abf101e2ad9bb3f776c8b982e935f2b198c720ab83f5910ae3d6d1db09da8488db0992ece5c1039e81adc90386a4a1eb01f8b481df70f4ddf154000501b201bea4e903000901b201b09ced03000501b20189d2c974e7eb26f7f91ffdd117aeaf0f000701b201c58b02000601b201dd1ff3210cf906001a01b2019301000509ec010cff2acd098613c2f3b1d2bb08efeed0dfd506c0fbe5f0e902facfc5cac701e39690939176ffb3908f368baec1c120ba82a7a70ae8d68d8d09dec3de8d09978bbbf7039fc19faf0387d993fd01f9a792e971a988c755000501b601cede8f03000901b601b2dbeb03000601b60192af759dfd2789ff1ffdd117b9990e000701b601c6dd02000501b60140fb1ff3210cff07001a01b6018901000a078701832ad1098613c8f4df8ccf08f2ccab9d8106c2fc9fd9c502fbc48eb4ab01e3dc88d2cd77a484c3d3369c8287bd20c4819e8b0aec80b4d909e1c3c1d90999f5a09b03a0c195f30388d1e08901f9f3f3c571cbfaab54000501b501d9d9d303000901b501b4b0bf03000601b501bcf375c2892796831ffdd117c0b50e000701b501c7e902000601b5018f1ff3210d8306001a01b5018301010000108102000d852ad3098613cbf5b5e9d908f3fb98bbd706c3fcbccdf302fbfeb2e99d01e3ff84f2ab77b6ad9db536a4abeabb20c980d9bd0aedd5c8bf09e383b3bf099baa92ad03a181919503898e868f01fa9aa3f371ddb39d408eba9723df97b566000901b301b59ae903000501b3018ad29575d48f279c851ffdd117c4830f000701b301c8af02000501b30141991ff3210d8507001901b301108002000602e9019d2aeb098613effdc6c6d10984adb7abdf06cfff97c29b0381b9e7e3f501e7a2d7ef93799295d2cd3788a18ea32184faa2950b81d3b68709f582898709aca4ec8503a780d8ad038ee1ced701fde6e89b50000a01b601a0fccd03000901b60196f0b303000601b601d1ad77acd727e49d1ffdd117efab0e000701b601b4bd02000b01b6019d01001a01b601dd010100000fd902000da12aef098613f5fef480e509878b91e98b06d1ffd1aaf70382aeb0cdd901e7e8d0aecf79b6e786913798f4d49f218ef998f90b84fdddd309f881ecd309af8ed0a903a880cef1038fda9ae301feb3c8f75a000a01b301abf89103000901b30198b8ef03000501b3018cfbf177d0e327f0a11ffdd117f6c70f000701b301b5c102000b01b301a101001a01b301d801020000000da32af1098613f8ffcaddef0988b9ff87e106d2ffee9fa50382e8d582cb01e88bcccead79c98fdff337a19eb79d2193f8d4ab0b86d2f1b909f9c1deb909b0c3c2bb03a8c0ca93039096c0e901fed9f9a50189b1a19f408eba9724b1b5f364000801b60105999d8d04000601b601919377e2e927f6a31ffdd117fa950e000701b301b68302000901b301210da303001a01b301d50101000001070081000dad2afb0986148882fcafa1098fa4a1a18f06d880fee58b03858c8b8b8501e9bab9ed837aa4dba0dd37caefa69321acf5fda50b8efcd4b70a818197b709b7cbfd9503ab80b2bd0392c3ff8701f1c2b2d174baa5855f000501af01c0abe703001101af018dfbbd5ab9892894ad188c9b0c000701af01b8cd02000b01af01ad01001a01af01c70100050385010db92b870986149a8784dddd0997bdb0d99306de82ac9f9f0387e9e5c8b101eb8ca3abb77b92cfbba937fce9f88721caf2e1d10b98fbcb9b0a8a80c29b09c089aa8103ae8096890395ade3ab01f39bbbcd75a2fab155000501d601dfad8b03001101d6018efb895ab98928b8b918a1ef0c000701d601bbd902000b01d601b901001a01d601b7010100001b050416021c0e06051207430c00000002010a031c070191052b0c0c010c23000a01b6010dbb2b890986149d87dbbae70998ec9df7e906df82c993cd0388a489fda301ebaf9fcb957ba4f8958b388593db8521cff29d830b9ad0df810a8bc0b48109c1be9c9303aec091ab0395ea89b101f3bfd2b775b4b3a3408eba9722e4c2d111be8fef0994acf10494f1bf02bfddd9018f90ab5ab98928bebb18a5bd0cf5ef06b2dd03bc9b01dfa574fb35951ff3200dbb0ad10a830983038101e701a5694d372321150f0b07050301130fb5010101ac00310101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block23 (.nil))
      30 2541 0xbf329c109861de69bf79ea911f0c3fadeff08909ef1fcd105faebfe9fd502dadfd0d49b01d08696e5dd6cfd9284c331c4c2b0cd1ddca7e9fb09f48da3a908f5cbc0a908b495868b02fcc3eae302e6dcacd901e4a8d9d567e3fa9b5c000501b701cbfe8903000901b701f8c8ef02bfddd97ec1e36baed923e4f31ffdd115bcc516000701b701a0b902000601b701bf1ff3220bf306001901b701129102000504aa010bfb29c909861dfaa0b9b5c111fcc6d5d3a70895daa6f7a905feecf1f18d02dcc8e2a7e301d19287e4d56dc6b4ebcb31e5e9bcc51df0a5d7c309fae1f2c108fbcb87c108b9e8ced302fec3d7eb02e8cdc4f101e5c29b8d68a9dde3408eba9722e39fa163000801ba0104fbf29702bfddd97f96eb6bf6f123fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01ff0101000011e502000c8729d509861e98a79cd8a5128ecade81e3089df3b6afad0684ee9faba102dfa6bce58f01d2e3f1a3896eb4a986973297e48eb91e8ea2bbef0a84e0e9a50984cab2a508c2a5fbbf0381c3bbb702ebb7a99501e7a8bda16992b38f64000501b80186918503000901b80180f09303000601b80196b76ce39524a1871ffdd115e0d10e000701b801a5f502000601b801a31ff3220c8706001a01b801e40100060988018d29db09861ea7aacea9d71297cce2998108a1fffe8baf0687eef688ab02e0d5aa83e501d3cce682a36eeba393bd32b0e1b7b31e9da0ee850a89e0a4d709898a87d708c6c4d1f5038383ad9d02ecec9ba701e89bceab69c6dde55a000501b80197c9f703000901b80183af9103000501b80180d69d6d99a724b38d1ffdd115ebbb0f000701b801a7c702000601b801c11ff3220c8d06001a01b801d701000510d5010c9129df09861eb1acefb5a3129dce8fd39508a4ddd8c8db0689efaff18702e1c9f2edc901d492dec1df6f8ff4c78132c1b4fdaf1ea79fe4e90a8d8acca3098c89eba308c9aeb699038483a3e102ede4e7b301e8e8af8769e9cfc95b000501cf01a39ac303000901cf018583e503000601cf0180e16dbdb324bf911ffdd115f2d70e000701cf01a8d302000601cf01d51ff3220c9106001a01cf01cf010100001c1c1b09282b0301031501010c12000804c901c302000c9729e509861ec0b0a186d512a6d093eab308a8eaa0a4dd068cf086ce9102e2f8e08c9f01d4fbd3a0f96fc6eed4a732dab2a6a91eb69e96ff0a928a87d50990c9c0d508cdcd8ccf0385c395c702ef99d9c501e9dbc0916a9dfa9f5e000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001a01bb01c201000501bb01b302000c9f29ed09861ed4b4e39ded12b2d2eededb08aea5d59fb50690f0fa9fc902e4e1f1dfe701d687c49ff1709091bbaf32fbd9b2a11eca9c84c70a98ded6ed0996c987ed08d3a0d5970387c382cf02f18af1dd01eaf581c96ae3dde75e000501bb01cbf4cd03000901bb018aec8b03000601bb0195cf6ebbdd24e99f1ffdd1168bf90e000701bb01acbd02000601bb019b1ff3220c9f06001a01bb01b20102000011ab02000ca329f109861edeb784a9b912b8d49c98ef08b183afdce10692f1b488a502e5d6bac9cb01d6cdbcdfad70b4e2eef3338cacf89d1ed49afbab0a9c88feb90999c8ebb908d68ab9bb0388c2f99302f283bde901ebc1e2a56b86cfcb64000501d301d7c59903000901d3018cc0df03000501d30182c0936edfe924f5a31ffdd11693950f000701d301adc902000601d301af1ff3220ca306001a01d301aa010200000f05010a12172f0101042705120501011016000704d301119b02000cab29f909861ef2bbc6c0d112c4d6f78d9708b6bee4d7b90696f2a7d9dd02e7bfcc9d9301d7d9addea570fe85d5fb33add484951ee898e8f30aa2ddcdd1099fc8b2d108dbde8283038ac2e69b02f3f4d68101ecdba3dd6bccb3935f000501b801eee6b103000901b8018fea8703000601b801959b6fa881258dab1ffdd116a1cd0e000701b801afe102000601b801d71ff3220cab06001a01b8019a010006068f01af29fd09861efcbde7cc9d12cad8a4c7ab08b99cbf94e50698f2e1c2b902e8b49586f701d89fa69de171a2d789bf33bea7ca911ef297dfd70aa687f59d09a2c8969d08dec7e6a7038bc2dcdf02f4eda28d01eda884b96befa4f7408eba9723fab6fd62000901bc0191bedb03000501bc0183bfdf6fcc8d2599af1ffdd116a8e90f000701bc01b0ed02000501bc013deb1ff3220caf07001901bc011193020005039b01f902000cbd2a8b09861f9fc5dbb4e712dfdd83d2f108c2e4bbebbf069ff4abf0fb02ebcc93f99501da948bfbf372a2f3fded33f8cbff831f9593ffb50ab1dbffe709ad87b2e708e8ba85a5038f82bbcd02f893acb701efb4d6fb5a000a01df01a3918703000901df0197a78103000601df01d4cd70cab725c3bd1ffdd116c28b0e000701df01b4d702000601df01b11ff3220cbd06001a01df01f8010200000d05012e2b3207020d0402020c000000011f0a2645010101130401010c22000a05f2010cc12a8f09861fa9c7fcc0b312e5deb18d8508c5c296a8eb06a1f4e5d9d702ecc0dce2f901dada84bbaf72c7c5b1b134899fc4ff1f9f92f6990ab586a7b309b08796b308eba3e9c9039082b29102f98bf8c301f081b7d757000a01bc01aee1d303000901bc0198fbd503000501bc0184ff9170eec325cfc11ffdd116c9a70f000701bc01b5e302000601bc01c51ff3220cc106001a01bc01f10101000010e702000cc72a9509861fb8cbae91e512eee0b5a4a308c9cede84ed06a4f5bcb6e102edefca81cf01dbc2f99ac972febfbed734a29cedf91fae91a8af0aba85e2e509b4c6ebe508efc2bfff0391c2a3f702fac0ead501f0f4c8e160000a01b901c09ac503000901b9019bbad303000601b901bef771a4d525e1c71ffdd116d4910e000801b901b501000601b901e31ff3220cc706001a01b901e601020000000cc92a9709861fbdccbed7cb12f1e18c81ad08cafdcba3c306a5f5d9ab8f02eea9eeb6c101dbe5f5baa77390e898b934aac6d0f71fb390e3e10abbdaf6cb09b686ddcb08f0f7b2910392829f9902fafd90db01f19af98f5d000a01bd01c682eb03000901bd019ca4fd03000601bd01d49971b6db25e7c91ffdd116d7df0e000701bd01b7fb02000501bd013eed1ff3220cc907001a01bd01e30101000001070081000ccd2a9b09861fc7cedfe39712f7e2b9bbc108cddba5e0ef06a7f69393eb02ef9eb7a0a501dcabedf9e373b5b9cbfd34bb9a96f31fbd8fdac50abf859e9709b986c19708f3e196b503938295dd02fbf5dce701f1e7d9eb0189b1a19f408eba9724d1d3b711be8fef0994acf1059df9d102bfddd90185fedd71dae725f3cd1ffdd116defb0cf5ef06b2dd03b98701dfa574fb3f811ff3220ccd0ad10a830983038101e701a5694d372321150f0b070503011310db010101c000390101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block24 (.nil))
      29 2501 0xb9928e709861c84e98ed9bb10e9a5bc82bd0c8288bd948707d2e2be98b305cde1e9abbf02c6a0ea889101c3e0bfd1d766c4eabd892ecdeacaa71bfbbff9b109a995a8bb08b290bfbb07f4c8f5e102e685bfe902d1c2fccb01d6e9d9bf5e000601dd01cdf39520c6a8db13c3e59d09d2afb904d3988d02d0d2e17784e96ac9f321d6991ffdd1149a8f26000701dd0187eb02000501dd0137fd1e89230b9907001901dd011487010100000208181719182b030409010304020301100000001a00070abe010013f502000b9f28ed09861c93ecc0aaed10f2a7c099db0c88c0e4dbc107d6ef85f4b505d0e2c088c902c7cfd7a6e701c4c9b4b0f166fbe4caaf2ee6e7f3a11c8abeabc709ae94e3ed08b6d094ed07f8e7cc9702e7c5b1cf02d2f7eedd01d7dceac962000501be0147f4a3c320d7e1cd13cea0fb09d7c4ff04d5d78b02d2879777c4cf6ac9f321e89f1ffdd114a4f927000701be0189bd02000601be019b1e89230b9f06001a01be01f40100060c9601a728f509861ca7f182c28510feaa9b8e830c918beee5b907dcaabaef8d05d4e3b3da8102c9b8e8faaf01c5d5a5afe967c587b1b72f888eff991c9ebc998f09b4e9b38508bccfdc8507febb94df02e9c59ed702d4e986f501d8f6ac815c000601be019581b120ef82e512cbc69909deb78704d980b313000501be0199d76ac9f32280a71ffdd114b3b10e000701be018bd502000601be01c31e89230ba706001a01be01db01000601be01ab28f909861cb1f3a3cdd11184abc8c8970c95b1b3eab507df8895acb905d6e3edc2dd02caadb1e49301c69b9defa567e9d8e4fb2f98e2c5951ca8bb8ff309b893dad108bfcfbfd10881a4f98302eac5959b02d5e1d38101d9c38cdd5c000601be01ad90cd20fad3b112d2909509e1f08b04dad58713000501be01c49b6ac9f3228cab1ffdd114bacd0e000701be018ce102000601be01d71ff3230bab06001a01be01cf01000601be01ad28fb09861cb6f4b493b71187ac9fa5a10c97c496acf307e0b782cb8f05d7e48ab78b02cae7d6998501c6be9a8f8367fc81bedd2fa18ca8931cadbacba509b9e8eeb708c18fb1b70882d9eb9502eb8590bd02d69df98701d9e9bd8b5c000601be01b9989b2180bbd712d5b59309e3cccd04dbbfb102bfddd978d9bd6ac9f32292ad1ffdd114be9b26000701be018da702000601be01e11ff3230bad06001a01be01c901000601be01b3298109861cc5f7e5e4e91190aea3bcbf0c9dfcbdf4ad07e4c3caa79105dae4e1949502cc96c3b7db01c7a78eee9d68b2fbcc832fba89d18d1cbcb8fdbb09bee8a9e908c5cf86e90886f8c1cb02ecc582a302d7d2eb9901dadcce955c000501be0144ddaf852191f4c912dfa48d09e8e29304ddfeaf02bfddd97999a36ac9f322a4b31ffdd114c98527000701be018ef902000501be0138ff1ff3230bb307001a01be01b701000607dc01bf298d09861ce3fec987cd11a2b2abeafb0caaed8d83a107ecdcd9df9505e0e68ecea902cef49df58701c8f8f8acd169a0efe6cf2fec84a3811cdab5e1e709c8e7a0cd08ceceb1cd088fb5eeb702efc4e5ef02dabccfbd01dcc2f0a95c000601c101a5dcd921b4e6ad12f3828109f38d9f04e2fcab02bfddd97a98ef6ac9f322c8bf1ffdd114ded926000701c101929d02000601c101bb1ff3230bbf06001901c10113950101000012fb02000bc9299709861cfd849be4cb11b1b5ddbcad0cb5caf9cfd707f3c6fbf8c305e5e79f948f02d197d3fdc101caa7e5cba769fcbba7b93095d591f71cf3b38ae109d19183cb08d68deacb0896bea99102f284ce9902dcea8ddb01de82e28f67000601c201e282df21d1efeb1383baf709fbdbe904e78ffd13000501c20183996ac9f322e6c91ffdd114f0df0e000701c20194fb02000601c201ed1ff3230bc906001a01c201fa0102000001070081000bcb299909861d8285acaab111b4b6b499b70cb7dddc929507f4f5e9979905e6e7bc88bd02d1d1f8b2b301cacae1eb856a8ee4819b309dfef4f51cf8b2c69309d2e697b108d7cddcb10897f39ba302f2c4c9bb02dda6b3e101dea992bd67000501dd0145ee8aad21d7d8911386dff509fdb8ab04e7faa714000501dd0198bb6ac9f322eccb1ffdd114f4ad0e000701dd0195c102000501dd0139f71ff3230bcb07001a01dd01f501010000780e0a18270202020201090f060f030210040102141a0008069f01eb02000bcf299d09861d8c87cdb5fd11bab7e1d3cb0cbc83a1979107f7d3c3d4c505e8e7f5f19902d2c6c19c9701cb90daaac16ab3b5b4df30aed2baf11d82b1bcf709d690befd08dacdbffd089adcffc702f3c4bfff02de9effed01def5f39960000601be018699c921e3a8dd138da9f10a80f1af04e9cefb13000501be01c2ff6ac9f322f8cf1ffdd114fbc90e000701be0196cd02000601be018b1ff3230bcf06001a01be01ea0100050698010bd1299f09861d9188ddfbe311bdb8b8b0d50cbe9683d9cf07f982b0f39b05e9e892e5c702d380e5d18901cbb3d6ca9f6ac5de8ec130b6fc9def1d87b0f8a909d7e5d2e308dc8db1e3089c91f1d902f484bba102dedba5f301df9ca3c75d000601b80192a19721e991831390ce0a0006038c01eab9a502bfddd97bd8a16ac9f322fed11ffdd114ff9716000701b801979302000601b801951ff3230bd106001a01b801e501010000000bd529a309861d9b8aff87af11c3b9e5eae907fbe08bb0c705ebe8cccea302d3f5aebaed01cbf9cf89db6aeaafc28530c7cfe3eb1d91afef8d09db8ffaaf08df8d95af089efbd5fd02f584b1e502dfd3f1ff01dfe984a35d000601d401aab0b321f4e1cf139798eb0b000501d401ec8df903000501d40182e56ac9f3238ad51ffdd11586b30e000701d401989f02000601d401a91ff3220bd506001a01d401db010100000708070106141815030c0b011815030c07061218000a038d010bdb29a909861daa8eb0d8e111ccbbea828707ffecd38cc905eee9a3abad02d5a49bd9c301cce2c3e8f56ba1a9cfab30e0cd8ce51da0aea1a309e08fb5e108e3cceae108a39aacb302f6c4a3cb02e188e49101e0dc95ad0189b1a19f46cec79d22869ac164000901ce01eeccf702bfddd97cc2cb6ac9f3239cdb1ffdd115919d16000701ce0199f102000501ce013ac71ff3220bdb07001a01ce01cb01010000130101171c161505300a0b040c12000701bf0112af02000be729b509861dc89593fbc511debff2b0c3088885e2c4cd05f4ead0e5c102d881f696ef01ceb4ada7a96c8f9de9f73192c7ded91dbeab85cf09ea8eacc508eccc95c508abd7d99f02f9c4879702e3f2c8b501e2c2b7c166fba4ef408eba9722a98ca511be8fef0994acf104f3caf302bfddd97dc2976ac9f323c0e71ffdd115a6f10cf5ef06b2dd039d9501dfa574fb3b831ff3220be70ad10a830983038101e701a5694d372321150f0b070503011312ae010201b800350101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 210 0xfdb0200050601d70100050601c90100050601b90100051e01b7020314053009080403160206110103110510050200000fab1900052f01a1021c201b130b01014405010a050f9f020d0305060a0f13051818280701040909020112050400000f992a0005060191020100000f890700052301f50215080501190710012308020230010908070112050ef3020300000eed1e00050601e90100050601e70100052001d9021b0203010205144512091403010c0108030112050200000ecf1b00050601c3020100000ebb02010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block26 (.nil))
      36 251 0x11c50213050e04061818181c12020513010e0511c31500052701b50100050601ad02010000119d02173003041411030102011019070315011005119b0203000011210006018601fb0100051f01f30201141d040109018006110404180c010b01101400053f01e90100050601e50100053901df02690b082c1810080c240f030303010e0510dd1400055f01d302210b0301181818120612060f070204090a02121500052201d10100050601c70100051c01b502170110201f0e012e040d080201010e05020000109517000506018d020100001087021602142c12050245030501020c051085020300001083020100000fe102012600450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block27 (.nil))
      35 213 0x13f7021205010115011334140716040f050201100513f50203000013df1d00050601d30100050601cd0100050601bb0201000013990700050601fd0100053a01f9020f040617011104031303022907180e030701120512f71800051701ed0230160b0b01090f031803080e0c0512eb1200052301e90100050601df0100053801cf020e030541031b1b1103010f0d0c0512cd1200051b01b10219031602090f181101061816040f0701100512af0203000012950201000012832200050601e70100050601db0201000011d302010900450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1361,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xfdb0200050601d70100052101cb021c041413050b011d0402012e020c040910050fc9020300000fbb1c00051a01b702470529040318140c010e01010e00050191010fab0200052f01a1020f21140c0c1f0203231a010303050e050f9f02192f03091608080101181b060d030e050400000f992a0005060191020100000f8b0700053601f5020213051c213b030d060101010c050ef31200051901ef020105080c141c11072c0f0a0201010e050eed020300000ee91a00050601e70100051a01db02200c0c100c2a0119180306100c050200000ecf1500050601c3020100000ebb02010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1361,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block29 (.nil))
      36 275 0x11c5020e0c052e0317011818170a0701040301100511c31700052701b50100050601ad02010000119d020401010101111f1772020506211207091005119b0203000011972200050601fb0100052201f5021101030a0127190d040501191602090802030201141700057401e90100050601e50100054a01df022207051a0f091816021816020b0c0101100510dd1600057001d5020832112c021b150e040702010c0510d302060a01040201300c1b090a0e18090f01100504000010d12a00050601c70100051e01b5020d0c19400302032702070907010501021005020000109519000506018d020100001087021906011814040c211b0414190c051085020300001083020100000fe102012600450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block30 (.nil))
      35 232 0x13f9021306120419010f1604070b0d18100801100513f70235150e040e13011809100a0513f50205000013df2c00050601d30100050601cd0100050601bb0201000013990700050601ff0100053601f902190106181119021505010b2618010e0512f71400051701ef02012a04270404071418090d030c0512eb1200052b01e90100050601df0100054001cf02480e0a1701180d040402011818020f0302010101140512cd1a00051b01b10215050302051418181719160414010101100512af0203000012950201000012832200050601e70100050601db0201000011d302010900450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block25 (.cons rankEight1155Head1283component_07Block28 (.nil)))
      20 1711 0x15ff0200050601e50201000015c50204030e3d541d0106090f200509030e0515c10203000014ff2000050601db0100050601ab01000506019f01000506019702010000148b020109001d010108068b01fb020003000601dd011adfc3ecda9510868f8e82f30bbb9d8a828907a5d8a9a49d05acdaafabd103e989d8d68302b79db8b6df02a5b98280b530000601ad010185b19897bb06000501a7013e9fbebe9305006901a201280ad703001a02fe01fa010b8102509ecbc68ebf0ad728a5098601badebbbab961e8abaae72cbb8887e91ad6d1d1bf08f29b9b950880d4949507c5f7bf8f02d5c6dc8702c1fd958501ccf79dd10189fee4b944a7df9b1f86b6f512d0d49309e18dcd05edaaa302d4d59571c7876b868560af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36ea135b31e891e0ad70188001a02f801fd010403000604e9010001000601dd011aeec79eabc7108f91929a910bc1d5b1c9c307a9e4f1809f05afdb8688db03eb9cbb98c102b8cca5d5b502a6ddf0a8a701bbc7b099d30185fc9092a93c000501a1013ec2baddf1050069019c01280add03001a038d01e1010af70250cbd5db82d50add28ab0986629fa5b88d2cd485b0e31ae5d083d508f79ad6c7088593e9c707ca9695c502d786cded02c3b2879701cdeaaedb018acca7d344ce8fc91f97efe712db8ff109e6cbaf05f0cfa102d694c77286ed6bc29760e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16ea135d11e891d0add0182001901f1010af001030000030401010c08110c185e1a3d07050e15000709c00115c102000ae528b309861b82cbe0c2df109b93ed8eb90bcaa0bbd3bb07afa0a5faf705b3dbf9da9303ee8ae99be902bab5b7a8fd02a8b9d8ddbf01bcd3a198cb0186e085b69162e8c89f953ef18b88992cf5acbcdb1af9cdf19d08fdefa5df088b93b0df07cfe9de8d02d986baf502c5a39faf01cf83f093018bb3d6cb4581a5b11faf90ff12e98a9909edf38705f580c902d893df72dbf56c92af61adaf20b9e51ffdd113bca308eced06b2dd02f9cf01b0000501d00135f91e89280ae507001901d00115c0010200000107008114fd02000af728c509861bafd5f5b6f510b699f9d4930bddc9b2a9e907bbc5fd8efd05bcddfdf1b103f4c390e3a302bec1ff84ff02aca8a3d59501bf8dffb699648db6c7872dc0a4b7c91ba6c987df098cedd7f50898d2b0f507dcc5e1af02ddc690a702c9c1f5e501d1dda3b15faab2ff41f3cae11fe3bbd511fccec909b58ad704c588c302bfddd9749ba762cfe520eff71ffdd113dce108fbcf06b2dd02fec501ab000501c70136d31e89250af707001a01c701fc01000501c701d902000b8128cf09861bc8dbc893f310c59daba5c50be8a79ef69f07c2b09fa8ab05c1df8eb79703f88d8aa7b502c0e5b58db901c0bcecd4ef64e98287f12de9f5a6bf1bbfc6b0d9099597baf308a091e9f307e3ce9c8902e085f8d102cbefb48301d39d959766000501c70146b4b1dd2080c5931399f6a509bdd9a104c99c9502cb81897585d16eab83218e811ffdd113eee70cf5ef06b2dd0381a301dfa56ea137851e89240b813c001a01c701d801000501c701a902000b8f28dd09861bebe3bbfcbd10daa28ab18b0bf7aad0c7d107cbf89bff8505c8e0d8e5d903fd8e9aed9b02c3fdb3ffd701c2b1d2b38165e99efc9f2ea499dbb11be2c2d0b709a0ebc5bd08aad186bd07edc0bb8702e3c5d7bf02cf95bead01d5a9e7d966000601c1018df7f320a99f9d13b2acab09c9e0ef04cf84bb02cea687769abf6fb7ad21b88f1ffdd11488890cf5ef06d88303858d01e9bb74fb37cb1e89240b8f3b001a01c101a801000501c1019b02000b9328e109861bf5e5dd888910e0a3b7eb9f0bfbd095cccd07ced5f6bcb105cae192ceb502c4f1fce9bb01c2f7caf2bd668df0afe32eb4eda1ad1becc1c79b09a495ed8908add0ea8907f0aa9fab02e4c5ce8302d08e8ab901d5f6c8b560000601c101a7c2e720b4efe913b9a9bf09cd99f304d0d98f02cf9eab76c5836fdfb921c4931ffdd1148fa50cf5ef06dab703869901ea8f74fb37df1e89230b933b001a01c1019a01020000149502000b9528e309861bfae6edcdef10e3a48ec8a90bfde2f88f8b07d084e3db8705cbe1afc2e302c5aca19ead01c39ac7929b66a09989c52ebd9784ab1bf1c182cd09a5eb80ef08af90dbef07f1df91bd02e585c9a502d0cab0bf01d69cf8e30189b1a19f47b4a8a120bad88f13bce88909cef6b504d1c3b902cfdabd76daa56ff3bf21ca951ffdd11492f30cf5ef06dbd10386df01eab974fb37e91e89230b950ad10a830983038101e701a5694d372321150f0b07050301131494010201c400210101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block33 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEight1155Head1283component_07Block10 (.cons rankEight1155Head1283component_07Block9 (.cons rankEight1155Head1283component_07Block21 (.cons rankEight1155Head1283component_07Block20 (.nil))))))
      18 224 0x15cd0201000015ad02120704010101140c0226220e30010e0515ab02120d300125040202020118180904030101050101140515a90205000014e9021f0f0a17010a18070630010214010101100514e74f00052101c5010005210197021903121730050101180c0a0209010609100514150006410189010005410183020103001e7401159502070c061718091017160a130e08010e0515930203000014d31b00050601af0201000014810208023d16031806110307060a0c0502000013f50201000013ef02161c021709100e030433050f04010e0513eb02033600210101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 1928 0x509d601e102000dd32aff098613ffc5cfc3a1098bb6f5cd8f06d5979ac18b0383e7d1ef8501e8d7e4a98379f183e4dd37b3b0a293219ee9e1a50b8aa3a0b709fce3e3b709d2b8f5eb03a9cbf6bd039bbdd1f901f6f1e4af748989853ec1b8e923a2c59960001201b501bfbd67f58d2986d308000701b501998b02001101b501d301001a01b501e001000501b501d902000dd92b8509861488aae9c283098fb6affb8d06d88ea396810385928ffeaf01e9be89cbe97aa6ce95b737cbdddb9921adb89d8f0b8f92df850a8195888509d6d7cca103ab8782d7039cf2c48b4f000601b501bc8caf03001901b5018dfdd767f58d2998d909000701b5019e8102001101b501d901001a01b501d8010200000fd102000ddf2b8b098614919083c0e50993b5eaa98b06db85abeaf70386bcce8dd901eaa4aeeecf7adc98c69137e48b949f21bc86d8f90b94829dd30a85c6acd309daf6a2d703acc28ef1039ea7b69d55000501ac0174ef8fd904001901ac018ebbf167f58d29aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01d001000602db01f12b9d0986099fb499b38506e3eac5e9d9038abc88bbd701ecd79ed7817bfcf7d89f38ad93bfb121e7f28cb70ba2d0d9bd0a92da9abd09e7d2a5f903b0f3b3bf03a2c68cd345000601af018899d703001901af018ff6bf67f58d29e0f109000701af01b1d902001101af01f101001a01af01b9010100000fb302000df72ba3098609a3b3d3e18306e6e1cebecf038be6c6cb8101edbdc3f9e77cb2c288f938c5c0f8b721f6c0c8a10ba7c0988b0a978bbf8b09ebf0fcaf03b2aebfd903a3fafee54f000601ac01bb9d8103001a01ac01b4d967f58d29f2f708000701ac01b6cf02001101ac01f701001a01ac01b2010005048b010dfb2ba7098609a688cfffd706e8dbd4a1f3038cd89ad59d01ee81dce6ab7cd69ea9b538d5df9ebb22809fc5bd0baadfecbf0a9a81d7bf09eedae0d303b3ab9d9503a4f3caf146000601ac01dd9f9d03001a01ac01de9567f58d29fefb08000701ac01b9f302001101ac01fb01001a01ac01ad0100050485010dfd2ba9098609a7b38e8f8106e9d8d793c5038d9184daab01eea3e99ccd7ce88cb9d338ddeeb1bd22858f848b0bacafd6d90a9bbce3d909f08fd2e503b3e9cbf303a5aff0f701bbc4aabb76eea0ab4f000906c901869b9103000d01b30190f2f367f58d2a84fd09000701b301bbc502001001b3010dfd02001a01b301ab01010000010700810f9d02000e892bb5098609afb282eafd06efc6e8bdb1038fe680f8ff01eff0b3e2997dd3a19b87398ec9a3c922a2abfbdf0bb68ed3f50aa49facf509f8ccffd103b6dfe4a703a899d59b01bc84bda377d4a6ff3ed6e9e160000501a6018c85c903000d01a60191efa767f58d2aa98909000701a601c5b102000f01a601200e8903001a01a6019c01000603f501932bbf098606f4b7f6f5cb0392829392c501f19af1f1c37eacc7ec9d39b79582d322bad9b4e50bbe9de6f70aabc6e9f709ffd5baab03b997cdfd03aac793b901bd8a8f9178a9acc53f83afdb4c000501a6019898d303000d01a60192d6fd67f58d2ac79309000701a601cdcb02001101a6019301001a01a6019101000603f0019f2bcb098606faa6889fb70394d78fb19901f2e7bcb78f7f97dccdd139e7eff4df22d7f6acb90bc7fce4930ab4a9b3930a8892e79703bc8de6b103adb0f7dd01beaabe95798fb3993fb8ea874c000501a901a6e2df03000d01a90193d3b167f58d2aeb9f09000701a901d7b702001101a9019f01001901a9010f83010100000efb02000ea72bd3098606fe9a93e5ff0396bab7c5d101f3efee90977fdf958ec93a88acc0e722ebb4a6f10bcebc8cfb0aba95e3fb0a8de6afdf03be87a1a903afa28ff501bf95b2ed79d3b7d13fdcbbcf57000501a101b0bee703000d01a10194a6a967f58d2b83a709000701a101ddff02000f01a1011f0ea703001a01a101fa01020000000eb72be30986039a8187eec101f680d1c2a70180ee8690b93ac9a5d8f72392b09be10bdbbadecb0ac5eec5cb0a998dc0ef03c1fa979903b384c0a501c0eb9c9d7adbc0c13ec1b8e94e0005019b01c3f6f703000d019b0195cc9967f58d2bb3b71f97af12dae90beb8f069ea302eaed01d9db1b0006019b011e0eb703001a019b01e901010000000ec52bf1098601f7efa8be950181eb89828b3b828fde8523b4bcd2830be6e9c6810ad08c9b810aa2ffdfed03c5aedeab03b6aacacf01c2a6a8b77bd2c8a33ecf9cf948000501c101d4f88503000d01c10196ddab67f58d2bddc51f97af12def90bf6cd069fd315000501c1018b01000601c1011d0ec503001a01c101db010100000c0c0b260203061217012906010f0404011600051601090f020118130301074101051201050e05011213000a01b7010ecb2bf709863b9abd978b23c38b8ded0bebd984cf0ad4bdbfcf0aa79eb6a303c6e9eac503b7dfbce101c2f6bff97c85cbcd3ee988d71cb582c711dc9d8b08f7888f0487c9c102b7dfa701979bc567f58d2befcb1f97af12e6d70bfbc306a29d02eaed01dae5728533eb1f8d1b0ecb0aaf0a830983038101e701a5694d372321150f0b07050301130ed501010000710403061e0337011906121102060e000000150101190604023a02182f020c01ad00420101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block34 (.nil))
      25 2111 0xce52a9109861f9da6eab2a112deb0f384c708c2969d8289069fbafbd6ed02ebb289d68301da84b980b5729adae7eb33f4ef8ca51f92f5ede30ab0fccfa109acb1c4a10984dbf08d038ee5ec8b0381c9a5af01efa3c0ed58000b07d101c48102000901bc0196f7b703000501bc0184cb8b73b3af26bbe51f97af178aa30f000701bc01bfcf02000501bc013ff91f8d220ce507001901bc01118902000509b001e702000cf92aa509861fce91fae4a512fbd7c9d5e308cfbf8a9bad06a99d98c7a102efeaae898f01dcd9b59f8973cda88a9734c686cab91fc3d0dfef0ac19af5a509bb80bea50992ece5c10393d5bfb70386a4a1eb01f299d9a15a000a01d001bdbda103000901d0019f849303000601d0019ab774e7eb26f7f91f97af17aeaf0e000701d001ab9902000b01d001f901001a01d001e601020000130301171a2f010c111003190c120008039201dd02000cff2aab09861fdce5a68cf31384bce3d4c508d3bec4c9ab06ac94a19c9702f194ec98b901ddbfdac1ef7482f2baf134deb483bf1fd29f9bd90ac68ab3f309bfb1e2f309978bbbf7039590cbd10387d993fd01f389fa975a000a01bc01cdf69703000901bc01a1bb9503000501bc0186d8d1759dfd2789ff1f97af17b9990f000701bc01acdf02000a01bc010cff02001a01bc01dc0102000010d702000d832aaf09861fe6c7c2fda7138aaaf4feb108d693c0e7ff06ae8ea6ffbb02f286c0a2d501de83f3aeb374a6cedbad34eed2a9c31fdbfe98f50ac9aa88a709c2a7fba70999f5a09b03968da98d0388d1e08901f3d4e5bb60000a01d601d8f1bb03000a01d6018ac102000601d601828d75c2892796831f97af17c0b50e000701d601ade302000b01d6018301001a01d601d60102000001010401120611071701040f053f040203011218000703990110d302000d852ab109861febb8d1b5c1138da1fdd3a708d7bdfef7a906af8ba9f18d02f2bfaaa7e301dea5ffe4d574b8bcebcb34f6e1bcc51fe0edd7c30acaf9f2c109c3e387c1099baa92ad0396cbd7eb03898e868f01f3fa9b8d5b000501b301050beb01deaf8d03000901b301a3f29703000501b3018796eb75d48f279c851f97af17c4830f000701b301aea502000901b301220d8503001a01b301d20100050beb010d9d2ac9098613b0b6e5ceaf08e7bbe8afa106bae7ccc4e502f7e9a2e58b01e1bf94efed768ee6aeb335d897a0dd209ba7c6eb0adeb7ecf909d5a899f909aca4ec85039cb888d3038ee1ced701f7bb9ee551000a01df01a092e503000901df01adce9f03000601df018fd377acd727e49d1f97af17efab0e000701df01b4bd02000b01df019d01001a01df01ad010100001203040a0b042d031304130618190e0000000a0f0e04061e0a0818181809030b25000e039301a12acd098613b6a4f6f89b08ea90e4cdf506bce1d2a88902f8daf6efa701e283addcb176b2c2ceef35e8b5c6e120a586c4870ae1d7c1ad09d89eb2ad09af8ed0a9039db4e68f038fda9ae301f8868a8950000a01b601ab8e8903000901b601af9dcb03000601b601b98f77d0e327f0a11f97af17f6c70e000701b601b5c102000b01b601a101001a01b601a70101000010a502000da32acf098613b99bffcd9108ebbba2dd9f06bdded599db02f993e0f4b501e2a5ba92d376c4b0df8d35f0c4d9e320a9f682d50ae3a7abc709d9d9bec709b0c3c2bb039df394ed039096c0e901f8abbfdb5a000a01dd01b0cbdb03000901dd01b085a103000501dd0189cded77e2e927f6a31f97af17fa950f000701dd01b68302000b01dd01a301001a01dd01a4010200000a08070d51070c32060103010c000000030e0402191e12182b030113010401011026000a0780010dad2ad9098613c7efaaf5df08f28fd9a9f106c2cfe3d1f502fbaff38dfb01e3cff8a1fd779dd7b0a3369990b8ed20c2a3bbdb0aebb6bec909e180fbc909b7cbfd9503a0aafec30392c3ff8701f9e6cbf50185f9f9e13ec1b8e924cbfff55e000801b60105b48bcf04000501b6018ab5c378bd872894ad1f97af188c9b0f000701b301b8cd02000b05c601ad01001a01b301950101000001070081000db92ae5098613d9b9def3a308fa8ece85ed06c8bdf4fbe102fe84efaccf01e59cc2e7c97888ec91d736c9ebaaf920dfc0b3af0af595bbe509e9e3c4e509c089aa8103a3a196f70395ade3ab01f39bbbcd72abfacf5f000501af01dfad8b03001201af01b1f75ab98928b8b918a1ef0b000701af01bbd902000b01af01b901001a01af018301000601af01bb2ae7098613dcb0e7c89908fbb98c959706c9baf7edb302febdd9b1dd01e5becf9deb789adaa1f536d1fabdfb20e4aff1fd0af6e5a5ff09eb9ed0ff09c1be9c9303a3dfc5d50395ea89b101f3bfd2b772bcfbdd54000501af01e4c2d103001101af018bc6d55ab98928bebb18a5bd0c000701af01bc9b02000b01af01bb01001901af01108101010000000dc52af1098613eb8492f0e709828dc2e1e906ceac86a5cd0380d9ebcba301e6e98dad9578f480f38b36fac69d8520fcddab830afef4b98109f2c68e8109c8c6d6ed03a697afab039897c7cf01f4f4c4c9739281a33ec1b8e922feaeaf64001101b2018caeab5ab98928dcc518b7c30cf5ef069ea303bee515000901b501200dc503001a01b501f3010100000fe902000dcd2af9098613f6e0b5c4bf0987b7bb9f9106d2a091ec950382bd93dfdb01e7f1bf869d79bbb9b483379b82e98d21909ba5bb0b85b3e1e909f8b2bee909ce9a9fb503a890eaa3039a88dfe701f6859ff173d685db3ec1b8e9239384c711869b9108f7888f0487c9c102b7dfa7018d81a367f58d28f4cd1f97af12dae90b9495069ea302eaed01d9db728533eb1f8d210dcd0aaf0a830983038101e701a5694d372321150f0b07050301130fe8010201b8002f0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block35 (.nil))
      31 2415 0x60bfa019129bd09861dd0988bf9dd11e3a88795eb088a9debfea505f6b882b1f902d8dfa3ffb701ceecaf99a16cacc9bdff319ff2edd11dc6aba89709ece3e2dd08eeffc3dd08c9aeb69902faaac19f02ede4e7b301e2fff3f967979db75a000501e701b2b4bd03000901e701f4f59b02b7dfa77de49f6dbdb324bf911f97af15f2d716000701e701a8d302000601e701d51f8d220c9106001a01e701b30101000044051811010303050c07180d05051300060bfc0113031a181b090703010118160213010301011213000b1292019729c309861ddeebb7a2ab11ec8da194cd088e9da6aca305f9af8b86ef02da89e28ee101cfd2d4bc876ce293eed931b8a0a6d71dd4f9e48109f1d3a1ab08f3b0e8ab08cdcd8ccf02fbe5cdb902ef99d9c501e3f094ef67caa0e15a000501b701c3b5cb03000901b701f7ac9d03000501b701a2b96df3c524d1971f97af15fdc10e000701b701aaa502000501b7013cf31f8d220c9707001a01b701a501000601b7019f29cb09861df2aff1839311f7e9c3e8a50893c79ee9cb05fda396cdb702dbed8aa39901d0db86958f6da9ccafd131d8dcf2df1de8b7deb909f892ca9308f99d999308d3a0d59702fddf88b102f18af1dd01e585ebb7688ea5995a000501b701da8cb303000901b701facaf502b7dfa77ef5b16ebbdd24e99f1f97af168bf916000701b701acbd02000601b7019b1f8d220c9f06001a01b701930100060ac501a329cf09861dfc928df3c711fdd7d5929108969c9b889f05ff9d9cb0db02dcdedeadb501d19f9f81d36dcda8d08d31e8fb98e31df296dbd509fbb29ec708fc93b1c708d68ab9bb02fedbe5ed02f283bde901e5d0d6db68b0a7b55a000501ba01e5b7e703000901ba01fc9aa103000501ba019eed6edfe924f5a31f97af1693950e000701ba01adc902000601ba01af1f8d220ca306001901ba01128b02000502f201fb02000cab29d709861e8fd6c7d4af1289b3f7e5e9089bc693c5c7068391a7f7a302dec286c1ed01d2a7d0dadb6e94e191853289b7e4eb1e85d4d68d0a81f1c7af0981ffe2af08dbde82830380d5a0e502f3f4d68101e6e6ada368f4abed3ec1b8e922fc8ecf66000801b70104ffb8f902b7dfa77ff1e56fa881258dab1f97af16a1cd17000701b801afe102000601b801d71f8d220cab06001a01b801fa01020000000caf29db09861e99b8e4c4e3128fa2898fd5089e9b8fe49b06858baddac702dfb3dacc8901d2ebe9c79f6eb8bdb1c13299d68aef1e8fb3d3a90a85919be30984f5fae308dec7e6a70381d1fea102f4eda28d01e7b198c76996ae8961000501bc0187ba8303000901bc018188a503000501bc01809ba16fcc8d2599af1f97af16a8e90f000701bc01b0ed02000501bc013deb1f8d220caf07001a01bc01f101000507d501d502000cbd29e909861ebbd0c9ce9912a3e3c5e28f08a7c4c2cfc1068bf6c1f68502e2c1c0efeb01d4dac0c38d6fb5c0a39332d2c08ffd1eb1c089cb0a90c08399098f93d09908e8ba85a5038586c5b302f893acb701e9b790855a000a01bc01af91f903000901bc0186ddff03000601bc01acb370cab725c3bd1f97af16c28b0e000701bc01b4d702000601bc01b11f8d220cbd06001a01bc01d401000507d501cd02000cc129ed09861ec5b2e6becd12a9d1d78bfb08aa99beee95068df0c7d9a902e3b394fa8701d59ed9afd16fd99cc3cf32e2deb6811ebb9f86e70a93dfd7cd099289e8cd08eba3e9c9038683a2ef02f98bf8c301ea81fba95a000a01bd01babdad03000901bd0188adab03000501bd0181d5ef70eec325cfc11f97af16c9a70f000701bd01b5e302000601bd01c51f8d220cc106001a01bd01cc010203000701e5010cc729f309861ed48691e79b12b2b6f18add08ae98f99c930690e7d0ae9f02e4ddd389b101d684fed2b7708ee6f4a932fb8bef871ec9edc2d10a98cf969b0996bb8d9b08efc2bfff0387beaf8902fac0ead501eaf29c9f57000a01e701cbbebb03000901e7018ae4ad03000601e701948971a4d525e1c71f97af16d4910e000801e701b501000601e701e31f8d220cc706001a01e701c1010100000b240502180612150217021a021301011000000014011f2c140901132f0105010c260007069c01010700810000000cc929f509861ed8f7a09fb512b5adf9dfd308afc3b7abbd0691e4d39ff102e596bd8ebf01d6a78b88d970a0d584c733839b82891ecedd819f0a9a9f80b50997f699b508f0f7b2910387fcdde702fafd90db01eb97d1f15e000a01b901d1949503000901b9018bcc8303000601b901a8e771b6db25e7c91f97af16d7df0e000701b901b7fb02000501b9013eed1f8d220cc907001a01b901bd0100050698010ccd29f909861ee2d9bd8fe912bb9c8b89bf08b298b3ca910693ded9839502e6889198db01d6eba3f59d70c4b1a5833393b9a88d1ed8bbfebb0a9dbed4e9099aecb1e908f3e196b50388f9bba302fbf5dce701ebe2bd9557000a01bc01dcbfc903000901bc018d9baf03000501bc0182d2a371dae725f3cd1f97af16defb0f000701bc01b98702000601bc01811f8d220ccd06001a01bc01b50101000011ab02000cd329ff09861ef1ace8b8b712c481a588a108b697edf88f0696d5e1d88b02e7b2cfa88501d7d1c9988370f9fbd5dd33abe6e1931ee78abaa50aa2ae93b7099f9dd6b708f7ffeceb038ab4c7bd02fdaacef901ecd2de8b60000a01bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc01aa0102000011a702000cd52a8109861ef69df6f0d112c6f8addd9708b7c2ac87b90697d2e4c9dd02e7ebb9ad9301d7f3d5cea5718be9e5fb33b3f5f4951eebf9f8f30aa3fdfdd109a0d8e2d108f9b4defd038af2f69b02fde6f4ff01ecf893dd60000901e70123f396b104000901e70190ba8703000601e701a59b72a2ff268bd51f97af16edb30e000701e701bb9f02000601e701a91f8d220cd506001a01e701a60102000013061001081c0c08160217011701031401011200000012040202061314340f1e020d07060e2a000a01c0010cdb2a8709861f84f1a2999f12cfddc7dbf908bbc1e6b5b7069ac9ed9ed302e995f7bcbd01d8d9faf18b71c1b496d533cca3ad9b1efac8b4dd0aa8edbc9f09a58a879f08fdd3b5b3038cae82b502ff9be79101ede8b4d30185f9f9e13ec1b8e9248497bf11869b9108f7888f0592f18902b7dfa70183e3b572d991269ddb1f97af16f89d0cf5ef069ea303bcf101d9db72853fc71f8d220cdb0aaf0a830983038101e701a5694d372321150f0b0705030113119b010101b600350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block36 (.nil))
      29 2602 0x14cd02000bab28d709861bd78fabc7af10cdefcdaae90beebdb79ecb07c6a78bf0c705c4cfef8ea302c28d83faed01c1a1b5c9db659dd982852e81eea3eb1bcdf5af8d0999fcbaaf08a4b9d5af0881a4f98302e1bdf1e502d5e1d38101d48bc4a360b3e4ed65000501bd0191a1cf03000901bd01cbcdf903000501bd01c2e567f58d228cab1f97af14bacd09a6a3069ea3038ce117000601bd01d71f8d230bab06001a01bd01070ca901ad28d909861bdc80b9ffc910d0e6d5ffdf0bf0c9ab928d07c7d1c9fff105c5ccf1fff502c2c5edfffb01c1c3c1fffd65afc792a32e89fdb6ed1bd2e4eddb099bcca4c908a5f4e1c90882d9eb9502e1fca0c302d69df98701d4b0f9f560c4e5fb60000501c00196f7a903000901c001ccb5cf02b7dfa775d7c367f58d2292ad1f97af14be9b09a7f5069ea3038da71f000601c001e11f8d230bad06001a01c001c50101000014b302000bb328df09861bead3e5a89710d9cbeffec10bf6ed86ecd307cbd184adef05c8c3fad4eb02c3f0ac8fa501c2a9e7a2e365e591c2fd2ea2aaeff31be1b3a9c509a0bbe39708aaa686970886f8c1cb02e3b7acdd02d7d2eb9901d5a19aeb60f7e9a56a000501c001a7f8b703000901c001ceecd102b7dfa77695dd67f58d22a4b31f97af14c98509aceb069ea3038ef91f000501c00138ff1f8d230bb307001a01c001b201020000148d02000bbf28eb09861c87fabbf9b310eb96a3fc850c83b4bea1df07d3cff989eb05ceb28bfed702c6c5a8adf901c3f6b1e8af66d0a6a4b12ed385e1ff1bfed0a19909aa9ae0b308b388cfb3088fb5eeb702e6adc59102dabccfbd01d781dcd761ddeff96a000501d601c9fad303000901d601d3dad503000501d601929167f58d22c8bf1f97af14ded909b6d7069ea303929d17000601d601bb1f8d230bbf06001901d601148c0102000016040a16021d22390204060b010114000909a901ef02000bc928f509861ca0b08492b510f9e9cfa4d30c8df081e3a907daa4afd6bd05d3a39ab6f102c8e1bac7bf01c5a0eff7d967a9ccf5c72efbd1c1891c96fdda9f09b2a9f3b508bab08cb50896bea99102e8e5aee702dcea8ddb01d8bce8f162b2f5bf64000501c401e6a79503000901c401d7e18302b7dfa777f9e768b3db22e6c91f97af14f0df16000701c40194fb02000601c401ed1f8d230bc906001a01c401ee01020300060c970113e902000bcb28f709861ca5a192cacf10fce0d7f9c90c8ffbf5d6eb07dbceede5e705d4a09da8c302c99aa4cccd01c5c2fcadfb67bbbb85e52f83e0d48b1c9bed98ed09b3f9ddcf08bbeb98cf0897f39ba302e9a3ddc502dda6b3e101d8e29ec362c3f6cd65000501bd01ebfcef03000901bd01d8c8d903000501bd018ec568c5e122eccb1f97af14f4ad0e000701bd0195c102000501bd0139f71f8d230bcb07001a01bd01e801000604d201cf28fb09861caf83afbb831182cee9a3b50c9493ddbdef07dea3ea84bb05d69aa38be702ca8bf8d6e901c687959abf67df97a6a12f93fefa8f1ca5cc968909b799b28308bee1b183089adcffc702eaa0bb8102de9effed01d9ad89e762e5f8e960000501d501f7a8a303000a01d501988502000501d501b88168e9ed22f8cf1f97af14fbc90e000701d50196cd02000601d5018b1f8d230bcf06001a01d501dd010100002e161c0f0404191201050e0802010e14000a0bfd010bd128fd09861cb3f4bdf39d1185c5f1f8ab0c969fd1b1b107dfcea893e505d797a5fdb902cac4e2dbf701c6a9a1d0e167f185b6bf2f9c8e8d911caabbd4d709b8e99c9d08c09cbd9d089c91f1d902eadee9df02dedba5f301d9d2bfb962f6f9f73ec1b8e920fcfdfd69000901c001daffdb03000501c001ccdf68fbf322fed11f97af14ff970e000701c001979302000601c001951f8d230bd106001a01c001d70101000013cd02000bd5298109861cbdd6dae3d1118bb483a2970c9ab7b998b507e2a3a4b2b905d991abe0dd02cbb6b6e69301c6edbabda56894e1d6fb2facacb3951cb49ad1f309bc88f0d108c392d5d1089efbd5fd02ebdbc79b02dfd3f1ff01da9daadd6398fc936a000501bd0188a9b103000901bd01dccf8702b7dfa778f69b699fff238ad51f97af1586b316000701bd01989f02000601bd01a91f8d230bd506001a01bd01cc010006039301db298709861cccaa868c9f1194999da0f90ca0db94f2fb07e6a2dee0b705dc88b4b5d302cce0f4f5bd01c7d3dfe08b68caac87d52fc4d9ec9b1cc2e98ddd09c0f8af9f08c7c3fa9f08a39aacb302ed96d3b502e188e49101db8dcbd363cbffbd60000501d60199aabf03000901d601df868902b7dfa779b4b569d691239cdb1f97af15919d16000701d60199f102000501d6013ac71f8d230bdb07001a01d601bb01010000060103010117277919061c060f020e14000707ab01139b02000be7299309861ce9d0dcddbb11a5e3d19ebd0cada2cca88707eea1d3bcb305e1f6c5dfbf02cfb5f1949101c9a0aaa5d769b5c0e9892ff5b4dea71ce08685b109cad7acbb08d0a6c3bb08abd7d99f02f08cebe902e3f2c8b501dcee8dbf64b2869165000501b701bbacdb03000901b701e3f48d02b7dfa77ab0e96ac2b523c0e71f97af15a6f116000701b7019d9502000601b701831f8d230be706001901b701139a02000505e6010bf3299f09861d86f7b3aed711b7ae859c8107f6a0c898af05e7e4d789ab02d28aedb2e501caecf4eba36aa0d5cabd30a68fd0b31cfda2fd8509d4b6a9d708d9898cd708b495868b02f383849d02e6dcacd901dececfab65988ce55b000501b701ddaef703000901b701e8e29102b7dfa77bad9d6baed923e4f31f97af15bcc516000701b701a0b902000601b701bf1f8d220bf306001a01b701fb01010000000bfb29a709861d9abbed8fbf11c38aa7efd907fbcac0d5d705ebd8e2cff302d3ee95c79d01cbf5a6c4ab6ae88e8bb530c6cc9cbb1d90e0f7bd09daf5d2bf08def5bdbf08b9e8ced302f4fcbf9502e8cdc4f101dfe4a5f365dc919d3ec1b8e921f485df69000901be01ec80e903000501be0180956bf6f123fcfb1f97af15cafd0e000701be01a2d102000501be013be71f8d220bfb07001a01be01e7010100000107008112cb02000c8729b309861db7e2c3e0db11d4d4dbed9d0883c9b5b1d305f1c6f3f9df02d6c391e5f101cdc1f189f76bd3a2ece930f7a78ec71dadfdef9109e4d4cfdb08e7d886db08c2a5fbbf02f7f2d7c902ebb7a99501e1c4e7df66c297f168000501ba019687fb03000901ba01f0eeed02b7dfa77cfcc96ce39524a1871f97af15e0d116000701ba01a5f502000601ba01a31f8d220c8706001a01ba01ca0102000012bd02000c8d29b909861dc6b5ef89a911ddb9f5ebff0887c8efdfd105f4bdfcced502d7edcff59b01cea896acdd6c88ed9dc3318fd4c7cd1dbcccaafb09e9c48ea908ec89aba908c6c4d1f502f9ade3e302ecec9ba701e2b588d566f59b9b3ec1b8e922a7898911869b9108f7888f04f3a5ef02b7dfa77dbae36d99a724b38d1f97af15ebbb0cf5ef069ea303a7c701d9db72853cc11f8d220c8d0aaf0a830983038101e701a5694d372321150f0b070503011312bc010201bd00370101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block37 (.nil))
      19 2072 0x1a0a230d18090a030117190e02040101031100050fea01012e04042903010e06011b0c080103011011000a0a94010602a7011aac98b298a10fe7a89e8ec70ba59cded3c50797d88dd88905a2b88a84ed03e1def4f19724000602830102a185dfddc106000601fd010183b1949eef06000501f7013da880f4e705001901f20107a9d5d4a705000a01ed0102b8c79c8d05000601e801c39592e901bbc4aabb019097cf97018bb3d612000609e5015be0be8358db88c7559f87d543a4cfcf418786a33ec1b8e93087efdd1c003501bc01330ae503001a039401d7010402020101010907190a0c0005010102100e01010804020418054f84c996c8e30ae52891098602b2c884c88301b7f882deb560accac9eb2be5dc8aa51aa3b79fe308e192b5a107f1a5aaa107cfe9de8d02d0b78e8b02c5a39faf01c9edeeed50000606a301a4cfcf1ecaea8112acf2e709a5ca8504afa1b702c4b78d6fed8b6c92af20b9e51f97af13bca30cf5ef06bee102f9cf01e2c9728535f91e891e0ae53b001a02ec01ab01030000168b020009000601da011ad892b4928b1081d7ec8aed0bb887f1e39707a3d6bce28305ab9da483cf03e882d0cbdd02b6c7bef68102a4e7fd93eb01baaaf2c6e701858cada0a561cda9dbf93e8ea697cd4600660194012701001b019401168a010b8f025088b79cb6a10af728a309862caee4b5b71acfa2d3a108efe0f18b07feb9988b07dcc5e1af02d4e8b2d902c9c1f5e501ccbed1cf3a000501ed014494f0c51efdedab12cbc1cd09b58ad704b6c6bd02c8d4af71a7d96dc6e520eff71f97af13dce10cf5ef06c9cb02fec501e5c3728536d31f8d1b0af73c001901ed010b85010400001b05030712170f1f031701131108030210000019000805b501e302000b8128ad09861af0c7fcab8d1090ab97b3bb0bc2c3b5a4e107aaaaf3aed505b08eb2bbe903ebc191e1cb02b8e3d18fc702a6f3f187ad01bbd5b0d69101868690bdc362a6d0ad8f2cd7b094c11ae7d08ca708f7f0848d0885e0d58d07e3ce9c8902d7a09caf02cbefb48301cdf9dde972000501ca0142aff0e71f9a99ed128d87bf0c000501ca01bacceb02b7dfa7728faf67f58d218e811f97af13eee70cf5ef06cfcd0381a301e795728537851f8d260b812b001a01ca01e201000608fa018f28bb09861b92dfe1b4c310a4ecd485f50bd196e0cdaf07b3d4a699fb05b6f9c6d7a703f0b2a099e502bbf1b7b3a902a9eaf9dca301bdc487d1ff63a3d39ee12d909a99cf1b89dcc2c909839eebc3088ffeaac307edc0bb8702dad4e3c102cf95bead01cfffd5a768000601ee0184a6891fc1f1e312a48ab10b000501ee01c0a2c503000501ee01a0c167f58d21b88f1f97af148889098fa7069ea303858d17000601ee01cb1f8d250b8f06001a01ee01ad010100000605130b2513021b17010c0107020102100000000c140518151a0117121c03010c26000b0286019328bf09861b9cc1fea4f710aadae5afe10bd5aec8b4b307b6a9a2b8cf05b8f3ccbacb03f1e4edbc9102bce38bbdc501be88a0bec363c7afbf9d2da0b8bfd31b93bbbfe50986bebff70892f4c2f707f0aa9fab02dbd1c0fd02d08e8ab901d0cac0cb6200060286019cb5a51fcd9d9712aad4ad0b0005028601c1f1f1030005028601c9fd67f58d21c4931f97af148fa50992cb11000502860199010006028601df1f8d240b9306001a0286019f010100001f19040f211302330b02090101010e0000001604011401160430011810050609080510280007160115020234190e05161901021301030e000c01dc019528c109861ba1b38cdd9110add1ee84d70bd7babca7f507b7d3e0c7f905b9f0cfac9d03f2be948da702bd9bf5c2d301beaaacf4e563d99dcfbb2da8c7d2d51b98aafeb309888eaa910894afcf9107f1df91bd02dc8fefdb02d0cab0bf01d0eff69d62000601dc01a8bcf31fd2f2f112adf9ab0b000501dc01c2d9c702b7dfa773dedb67f58d21ca951f97af1492f309949d069ea30386df1f000601dc01e91f8d240b9506001a01dc01970101000005211201191401020d20040e05060e14000a04ee010b9928c509861bab95a9cdc510b3bfffaec30bdbd2a48ef907baa8dce6cd05bbead58fc103f3f0e1afd302be8dc9ccef01beeec5e1a963fcf9eff72db8e5f8d91ba289fbcf098badfec50897a5e7c507f4c8f5e102dd8ccd9702d1c2fccb01d1bae1c10185f9f9e143c0cc8f1fde9ea512b4c3a774000501e001c4a8f303000501e001889767f58d21d6991f97af149a8f0997c1069ea30387eb17000501e00137fd1f8d240b9907001901e0011589010100007304010e22050d190301011403011802160112190007038e0114f502000b9f28cb09861bb9e8d4f69310bca599ada50be1f5ffe9bf07bea89794cb05bee1dde4b703f5fcd5a39502bfb887dc9901bfd4eb848f64b2c4a0d12dd193b1df1bb0d8b7b909909dbd93089bd78c9307f8e7cc9702dec7d9b102d2f7eedd01d2ab82b75fcdde993ec1b8e91fef9fb373000901c301c6dff502b7dfa774c6b167f58d21e89f1f97af14a4f9099cb7069ea30389bd1f000601c3019b1f8d240b9f06001a01c301f401020000000ba728d309861bcdad8ed6fb10c881bc80fd0beaa5cfb7c707c3d28fd1f305c2d5e9aaff03f8e1efe7ed02c19baff0d101c0dd9cdd9764f9fce1c92df1cffde71bc496b1f10996dce5fb08a1c3bcfb07febb94df02e0c194a902d4e986f501d3c0d8ff6091e2d13ec1b8e92085f69b11869b9108f7888f04c9fecd02b7dfa77599a967f58d2280a71f97af14b3b109a2ff069ea3038bd501d9db728538c31f8d240ba70aaf0a830983038101e701a5694d372321150f0b070503011314d9010101c600230101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,2,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 196 0x10830200050601f50100050601eb0100052101e3022e09101b0301010f0917010c0506010110050fe11600053f01db0100050601d30100050601bb0100050601b50100050601af0100050601ad01000521019f021801071103300c09031804140312030110050f9d020300000f93020100000f852200050601fd0100050601eb0100050601dd020100000ed702060118110601070d045f19280404030d08011a00051a010ed3020f04190f04011c172a0201040306080204021205021800450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,2,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block39 (.nil))
      36 281 0x11f50200050601d70100050601cf0100054401c502450402010206291501040a0511c30203000011c1020701181029080501120717010c0d0e0511bf020301032c06196a0e1627030602010e0504000011b93f00050601ad0100050601a902010000119f0208020301191305186004100317081f0a01011205020000118d2100050601e90100052101df021403010729160b080201043003100204100510dd1600051f01d90100051f01d50223010c061e1804110335090304040e0510d30203000010af1a00051e01a90222020f3401041302011a150f01040701101300051c01a702010000109702141d3908010402300d06020101020e050200001087021005041910061a18280818010c05108502033000450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block40 (.nil))
      36 211 0x14b50201000014910800053401f3021503020c1d06312a130407010c0513ef1200051701ed021b0619140f0a0912181203040c0513eb1200051d01e10100051d01db021003250f1704182b050a040b0c0513d90203000013cf1800050601052d01139f02042c221a0c300d0902010a05139b1100052f01ff0100050601eb0100050601cd0100050601bf0100053301b7020f06011931152c10080106010c0512b50203000012a9020306131a041413060a0908180d0c0e05020000129702010000128f0201000011fd02013c00450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1327,2,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block41 (.nil))
      28 293 0x17b902010201010112041b01860402020215110802170101140517b702030000179b020f0813190611040113040101011818020f050201140517990203000016ff0242000564011404011a0c06581d011c02260b0d00061a01db020d05041b18260301030318150f01091100083d01168f0200051d01e7020902091e18060277350c0a010c0515e50203000015b10201000015a3020a070510210118170126090e0107010101011205020000159d02130502290106121d011602090e030a0d10051599020f070118140501141902010e04061a0b0b011205040000158d020404020e0a13031a1106010e0a18021402011205158b7e00051501f9020c06250c2e1d0224010c0a0514f50203000014dd1600050601d10201000014c902010900350101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1327,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 206 0x10830200050601f50100050601eb0100052101e3020d03030118301203030612140311080110050fe11600052301db0100050601d30100051d01bd02272004011815032b050c0c010c050fbb1200052b01b50100050601af0100050601ad0100051f019f027c271d0d040301091212090d08010e050f9d020300000f93020100000f852000050601fd0100050601eb0100050601dd020100000ed70201270b01018b0517010414090802060e050200000ed3021e080c14013208111404050b030301021005023200450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1327,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block43 (.nil))
      36 297 0x11f50200050601d90100050601d10100054e01c502060a010114040e0a0a26181810070101100511c30203000011c1020f112e022e0101110715031501030e0511bf021106193d040103030c0c1701090404060101120504000011b94900050601ad0100050601a902010000119f020b07110230080415020118170a02010507011205020000118d2100050601e90100052301df0201010113060b0d781301040a0e1008090f01120510dd1800052301d90100052301d50218181503170c0604030c170c010405030c01120510d30203000010af1e00051a01a902240c310d0402020b310707020c0f00051c01a702010000109702050532185f0c1d130805090a05010e0502000010870211370f1b0302010b0d160211030301011005108502033400450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1327,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block44 (.nil))
      36 250 0x14b70201000014910800053c01f3020e2d01010114011802190b0d09080701100513ef1600051b01ed021005070319181502013b0c010a060801100513eb1600051d01e10100051d01db02050201062a6011040b2a16010c0513d90203000013cf1800050601054601139f020501110701220e5f120105010c1d0b050f011205139b1900052301ff0100050601eb0100051d01cf02131d1701110601112a0b02010c0512cd1200052101bf0100053901b70204020301011f0c1c017403013a0c0201100512b50203000012a902031107180412730102191b02070702071005020000129702010000128f0201000011fd02014200450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block45 (.nil))
      28 332 0x17b90271180105160b102e0112071001080e0517b702030000179d02130202021101041a1514071811050c0c02011205179b02040704010101150219018a04020a081c04080805021405179902050000178102140511070a061f121f02070906010e6200051a01dd021703181106010a20051205021703070702071205020000168f1b00052301e70208040e05071602770b0b0102180614150101120515e50203000015b30201000015a30215051a15031204020d040401021107170109010705031605020000159d021e010118180b0d0a0506031818031101015400054e011599020703010101010c051b04026e1208041335031205040000158d020104021404300a0b02010b0a1b020e091005158b3100051f01f9020a0b022d041811040201180d0605090b02010101140514f50203000014dd2000050601d10201000014c902010900350101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 1924 0xfdf02000ddf2b8509861485bcc2b0e3098e8fefd0ad06d7949690a10384dacff08f01e99ce390897a9595b99737c3e6ebb921a8d7a6ef0b8dc7e2a509ffdeaba509daf6a2d703aaca8eb7039ea7b69d50000501ac0174abbe8f04001901ac018de9b767b8fb29aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01de01000505ba010df12b970986099a87a6d8c306dff4a4f48f0388d7e29dc101ebcea1aba77bb597c7b9388cc4f1f721d4a9aae10b9c8de3cb0a8ceacacb09e7d2a5f903aef8ee9903a2c68cd346000601ac01c3efc103001a01ac01a39967b8fb29e0f108000701ac01b1d902001101ac01f101001a01ac01c70100050dc4010df72b9d0986099e84b985f506e2e9d4c089038a81bdd7a701ecb48bb4b17beac2f6ef38a4e49ee121e2efac870ba0fab9ad0a9199aaad09ebf0fcaf03b0b38e8f03a3fafee546000501b30175f6d5a704001901b3018fe18f67b8fb29f2f709000701b301b6cf02001101b301f701001a01b301bf010009048e01bb02000dfb2ba1098609a0d7eff9c106e4e2c9c885038af2cffdeb01ecf7fce58d7c8e8ac19338b4f991fd21ecc8d7cb0ba4989d990a948dea9909eedae0d303b1afa3b303a4f3caf149000601af0198c3eb03001a01af018ab367b8fb29fefb08000701af01b9f302001101af01fb01001a01af01ba010005048e01b902000dfd2ba3098609a281cbb3a706e5df848c83038bab99918d01ed99f5bdbb7c9feea6a538bd83cbcb21f1b5adad0ba5e78f8f0a95c88a8f09f08fd2e503b1edae8503a5aff0f701bad7e5fd76a9bb8d52000806d20110fcac03000e0bda01909f8567b8fb2a84fd09000701ac01bbc502001001ac010dfd02001a01ac01b8010006048801892baf098609a9fbf08e8b06ebc9e3a3f7038dfed084d901eee5c9cfcf7d8ac5859138edc2a59f228ec1aff90bafc0bad30a9ea5c9d309f8ccffd103b4e1edf103a899d59b01bb97d3d5778f86d93eb2c6c752000501b30182939f03000d01b301919af167b8fb2aa98909000701b301c5b102001101b3018901001a01b301a901010000010700810f9f02000e932bb9098609b0ccb9af8906f0b887f7ed039099bde58301f08fa589b57de3b7feeb3995f6c5a522a6e0dce30bb7caf4a10aa5c8e9a109ffd5baab03b798a38b03aac793b901bc9cd89777e3db833edef2dd60000501a9018e9fa503000e01a901828b67b8fb2ac79308000701a901cdcb02000f01a901200e9303001a01a9019e010200000f9102000e9f2bc5098606f6a2e78fe10392ecf4d8cf01f1daf99bc97ece8eddd739c6b59ef922c3ecdfaf0bc1a49fe50aaea6a8e50a8892e79703ba8ce2f703adb0f7dd01bdbcaab378c9a6cf3f948e9156000501a6019ce0f903000d01a60192fdf767b8fb2aeb9f09000701a601d7b702001101a6019f01001a01a6019001000602ca01a72bcd098606fa94d19fd90394cf99a5d701f2e2dbfd817f959df29f39e6df85b122d79fb6b70bc7dfe7bd0ab48fa8bd0a8de6afdf03bc858dbf03afa28ff501bea6e19b798d83d73fb7cb894c000501a401a6b7b103000d01a40193d0bf67b8fb2b83a709000701a401ddff02000f01a4011f0ea703001901a4010f87010100000ef702000eb72bdd0986039893e2bfe701f4f2a1bff10180a3bc9baf3aa7b2d2a122fe84e4c70bd4d6f6ed0abfe1a7ed0a998dc0ef03bff5e2cf03b384c0a501bffbceeb7a94bde73e9da1ff520005019b01b9e4a103000d019b0194f5cf67b8fb2bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b0006019b011e0eb703001a019b01f601020000000ec52beb098601f6dfeeaab301819ff6dfad3adffbe5c3239ffdbcf50bdfff94a70ac9f987a70aa2ffdfed03c3a8ad8d03b6aacacf01c1b5eee17b8b80d53ecf9cf948000501c901cadbc303000e01c901868d67b8fb2bddc51f85a912def90bf6cd069fd314000501c9018b01000801c901c501001a01c901e7010100000b05031d12011701351201060d02031400051401080a2117250902191008060a020105011011000a03ef010ecb2bf1098601f7c5d8b3bd0181d5a28ee33af89b92ad23aec3be9b0be4ebea890acea7e7890aa79eb6a303c4e2cd8303b7dfbce101c285d7ef7bbde6bb3ee988d7420005019501d1fcad03000e019501c48367b8fb2befcb1f85a912e6d70bfbc306a29d02e99b01dae51a00060195011d0ecb03001a019501e1010006019501cf2bf509860181f8e9d9873b88b085c923b89ce9df0be889cdf50ad19ca6f50aaa889ac703c5dee2a703b8d888ed01c2baf3a37bdfd4ff3efaa5eb3b0005018f01d6e7c903000d018f0196eda767b8fb2bfbcf1f85a912ebeb0bfee706a3f9150005018f01a1010006018f011c0ecf03001a018f01dd01010000000ed12bf709863b90babf9723bd89bfc10be9d8bfeb0ad2d6c6eb0aabbd8cd903c69cecf903b994aef301c2d5c0fd7bf0cca13f82f4b51ca4c9d111d99d9708f1f2c904859ce702b6aaf1019781f967b8fb2c81d11f85a912eeb50c80b906a4e702e99b01dbbf71c333cd1efb1b0ed10aa90a830983038101e701a5694d372321150f0b07050301130edb010100001b010107250401061116032b14080101100000001731010511071502012802040e04030301021201bb00400101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block47 (.nil))
      28 2360 0x1070081000ce52a8b09861f8b9db2d28712d3c4eb97d108bd9fa58adf069beca3dd9b02e9dfe1d8f501d986a1829371d8ce9fcd33d6e9b1a31f80f2b7950aaafbbd8709a6fd90870984dbf08d038cff85ad0381c9a5af01ee99839b5c000a07a3018bc6a703000901bc0193f7e103000501bc0183fead73b3af26bbe51f85a9178aa30f000701bc01bfcf02000501bc013ff91efb220ce507001901bc01119902000504b101f702000cf92a9f09861fbbeca199a312f0dac78f9508cac0b7ccdb06a5c8ed858702ee95bd99c901dbd9d7f5df738ab4938134a7d1f1af1fb1b190e90abb90b0a309b5c3cfa30992ece5c10391ebefe10386a4a1eb01f18dc3875a000a01bc01bdbda103000901bc019bffe503000501bc0185cce174e7eb26f7f91f85a917aeaf0f000701bc01ab9902000b01bc01f901001a01bc01f601000504b101ed02000cff2aa509861fcab78f958512f9bad5f38308cebdc9fa8d06a8be9cd18102efbf98d3af01dcbfc1fee973bfdfc2b734bff19e991fbff7928f0abffd868509b9f2af8509978bbbf70393a68fd70387d993fd01f1fda3815a000a01b901cdf69703000901b9019eb5b303000601b9018ad7759dfd2789ff1f85a917b9990e000701b901acdf02000a01b9010cff02001a01b901ec01000511f0010d832aa909861fd493d8bcf112ffa5b58af708d19180edd906aab791d8fd02f0b0aaf9f301dd83b3afc573e3a78cdb34d08691b51fc9d0bdd30ac39ae9f109bce6eef10999f5a09b0394a2a4fb0388d1e08901f2c7e2fd57000a01bc01d8f1bb03000a01bc0183e702000601bc01b3fb75c2892796831f85a917c0b50e000701bc01ade302000b01bc018301001a01bc01e501000507db01e302000d852aab09861fd981fd90e713829ae4d6f108d2badca7bf06abb3cc9cfb02f0e8f48d9501dda5ac87f373f58af1ed34d890cb831fcebd93b50ac4e9dbe709bea18ee7099baa92ad0394e0afcd03898e868f01f2ed82fb5a000901b60123deaf8d04000901b601a0eb8103000501b60186c8cd75d48f279c851f85a917c4830f000701b601aea502000901b601220d8503001a01b601e201000501b601bd02000d9d2ac3098613a59b9fe6a908e2afa5dd8706b7898acce302f68fe1f4ad01e0bcd4ac9b75cab8afc535b98dfeab2088d598cd0ad89cb2ef09cfdc8def09aca4ec85039ac9afa5038ee1ced701f6ac82e354000a01b601a092e503000901b601aac1b903000601b601c0a577acd727e49d1f85a917efab0e000701b601b4bd02000b01b6019d01001a01b601bc0102000010b702000da12ac7098613ab85fefe9d08e582dcd0d306b981ffd4df02f780f49af101e180c5dcf775edfff9e935c9a2f1c72092aec4910adbba96db09d2d0cddb09af8ed0a9039bc5c4c9038fda9ae301f6f6c2df5a000a01ce01ab8e8903000a01ce018fed02000601ce01e9c977d0e327f0a11f85a917f6c70e000701ce01b5c102000b01ce01a101001a01ce01b601000504e501053012060a040a0f09170b020309011010000701e60110b302000da32ac9098613adfbaeca9708e6acb88ab906b9feba98dd02f7b9bdae9301e1a2beb5a575ffe3defb35d1adab9520979b99f30add8988d109d48aedd109b0c3c2bb039c83cf9b039096c0e901f79be2dd55000a01e501b0cbdb03000901e501acf78703000501e50188fe9b77e2e927f6a31f85a917fa950f000701e501b68302000b01e501a301001a01e501b2010200000e090118050f1c1502181804090207140007160112040101060f0103182f0130020a090201011213000b038b01ad2ad3098613bcc69cc5f908ecfd81abb706beecdeecd302f9d4ab8ebd01e2cc99ef8b76d8d6d8d535f9e1cb9b20afbac6dd0ae593c29f09dbae8d9f09b7cbfd95039eba84b50392c3ff8701f8d682d30185acb6c73e9da1ff24cbfff55d000801b50105b0fb8904000501b50189e5b578bd872894ad1f85a9188c9b0f000701b201b8cd02000b04b901ad01001a01b201a301010000109302000db92adf098613ce86ba8dd508f4f7a6869b06c4d7be84c702fca7e2828901e497ee819f77c3adb7c136aaa0a4ef20ccc6c9a90aeeecede309e48bcce309c089aa8103a1aec4a10395ade3ab01f39bbbcd71e9e4895e000501d501dfad8b03001201d501e1a15ab98928b8b918a1ef0b000701d501bbd902000b01d501b901001a01d5019201020000150103180808082d032e020213040e0000000337041f0104020d1f1e0a22000a078b010dbb2ae1098613d0fbe9d9cf08f6a181c08106c5d3f8c8c502fce0ab95ab01e4b9e6d9cd77d5919cd336b2aadebd20d1b39f8b0af0bbdfd909e5c5ecd909c1be9c9303a1eccef30395ea89b101f3bfd2b771fadbab55000501af01e4c202001202e8018af5f35ab98928bebb18a5bd0cf5ef069ad503bc14000a01b201200dbb03001a01b2018f01010000000dc52aeb098613dfc6d7d5b108fcf1cae0ff06cac29d9cbb02fefb98f5d501e5e3c293b378ae8496ad36dadefec320e9d2cbf50af8c699a709ece98ca709c8c6d6ed03a4a3848d039897c7cf01f4f4c4c972cfafd53e9da1ff22feaeaf63001101b9018bdd8d67b8fb28dcc509000701b9018dcd02001101b901c501001901b901108101010000010700810ff702000dcd2af3098613eb9c968599098298b8c89706ceb487acb30380ddbdc2dd01e6eba4f4eb78f593aaf536fb88e4fb20fd85a2fd0aff81e0ff09f2d28bff09ce9a9fb503a69baed5039a88dfe75a000601b501938cdd03001a01b501afd567b8fb28f4cd08000701b501949502001101b501cd01001a01b501f601000501b501ef02000dd32af9098613f3fca4e987098695caf5c906d1a9b6f8ad03828798fcc301e7d18efdf579aabedaab3793a891e5218bcba4a30b83eeb6e109f780ebe109d2b8f5eb03a7d5cecb039bbdd1f94f000601b501c5f2c303001901b5018cedcb67b8fb2986d309000701b501998b02001101b501d301001a01b501ee010200000fe702000dd92aff098613fcdcb3ccf5098a92dda2fb06d49ee6c4a70383b0f4b6a901e8b6f986ff79dfea89e137abc7becf219a91a5c90b88db8cc309fbafcbc309d6d7cca103a98feec1039cf2c48b01bad7e5fd73f8d8a93e9da1ff1ca4c9d110fcac9708f1f2c904859ce702b6aaf1018dabc167b8fb2998d91f85a912cfff0b9e81069ad502e99b01d8dd71c333cd1efb210dd90aa90a830983038101e701a5694d372321150f0b07050301130fe6010201b800350101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block48 (.nil))
      30 2349 0x12c702000c9129b709861dbf85af8dab11d9839ca1cd0885c7a48fa305f38189b5ef02d797e1afe101cdf4d483876bedef87d93183b2bdd71db59ea58109e78a8cab08e9eed3ab08c9aeb69902f8cfc6b902ede4e7b301e1fcc3ef66dbc1e15f000501ba019ec0cb03000901ba01f2899d03000501ba019bb96dbdb324bf911f85a915f2d70e000701ba01a8d302000601ba01d51efb220c9106001a01ba01c601000501ba01b902000c9729bd09861dcdd09d898d11e1e3ab85bb0889c4b6bcd505f5f6b981e902d8c1bce9c701cedabe8c916ca39ab78f319bd1eac11dc3e4a6a709ebf6e28d08ee9db38d08cdcd8ccf02fa89e6af02ef99d9c501e2eca3e9678ea7c75e000501ba01afb7ed03000901ba01f4beeb02b6aaf17dd9af6df3c524d1971f85a915fdc116000701ba01aaa502000501ba013cf31efb220c9707001a01ba01b80102000012a702000c9f29c509861de189afd8e511edb8e9b5a3088eeba4a3ed05f9e8a391e102daa3e1b6cf01cfe2a0edc96ceaa9cbd731bbfbd0f91dd796fdaf09f2b2a9e508f486b2e508d3a0d59702fc8290f702f18af1dd01e481a3e167d284cf64000501dd01c681c503000901dd01f7dbd303000501dd01abf76ebbdd24e99f1f85a9168bf90e000701dd01acbd02000601dd019b1efb220c9f06001a01dd01a6010200001c050d0c061330250c0711010c00000019012f0302052b2a040e0a030c22000a10a3010ca329c909861deae5f980d111f3a3c8cd970891bedb97b905fbe19899dd02db94f3dd9301d0a6929ea56d8df195fb31cc90c4951de0f0a8f309f5d08dd108f6faf2d108d68ab9bb02fcfea69b02f283bde901e4cbe3dd67f3f3935b000501ba01d1a6b103000901ba01f9aa8702b6aaf17ed59b6edfe924f5a31f85a916939516000701ba01adc902000601ba01af1efb220ca306001a01ba019d01010000128d02000cab29d109861dfe9f8bd0a911fef986fcff0896e5c8fed105ffd382a9d502dcf798aa9b01d1adf4ffdd6dd580aac331ecbaaacd1df4a2fffb09fc8bd5a908fce3f2a908dbde828302fef6d0e302f3f4d68101e5e0e3d568b7d09b64000501bb01e7f08903000901bb01fcc6ef03000501bb01a7e36fa881258dab1f85a916a1cd0e000701bb01afe102000601bb01d71efb220cab06001a01bb018c01000a08e701af29d509861e87fbd4f8951284e3e694f30899b8fff29d0681cbf7b1d102dde8aad0df01d1f1e6b0b96df8c7f4e731fccf9de91dfdfcabbf09ffa9b99508ffd8b29508dec7e6a702fff2e68702f4eda28d01e6aba3d168d9bedf3e9da1ff22f394f562000801bb0104fe95a302b6aaf17fd1876fcc8d2599af1f85a916a8e917000701bc01b0ed02000501bc013deb1efb220caf07001901bc0112830101000011e702000cbd29e309861ea9ffd5c3cf129999b3a8c908a2dd8086e70688b3918dc302e0f4aad7cd01d3dfb39afb6ef582b8e532b598b18b1e9ff583ed0a8ad1d6cf0989f091cf08e8ba85a50383a5b0c502f893acb701e8b083c361000a01bc019ad5ef03000901bc0183e7d903000501bc0180e1c570cab725c3bd1f85a916c28b0f000701bc01b4d702000601bc01b11efb220cbd06001a01bc01e601000501bc01df02000cc129e709861eb3dc9eebbb129f8492c0bd08a5b0b6fab3068aac8695bf02e1e5bcfe9101d4a3a4cbd76f98ca838932c5ada4a71ea9ceafb10a8defbabb098ce4d1bb08eba3e9c90384a1c5e902f98bf8c301e8fac3bf5a000a01bc01a5fadb03000901bc0185b68d03000601bc018ae970eec325cfc11f85a916c9a70e000701bc01b5e302000601bc01c51efb220cc106001a01bc01de01000501bc01d302000cc729ed09861ec2a78ce79d12a7e4a1a4ab08a9adc9a7e5068da1b5e1b902e38f98b7f701d5898ed4e16fcdf5b2bf32ddccd1911eb894b0d70a92dc909d099193b19d08efc2bfff0385dbe5df02fac0ead501e9eaa3b95a000a01bc01b6f1fd03000901bc0187ebdb03000601bc01c8df71a4d525e1c71f85a916d4910e000801bc01b501000601bc01e31efb220cc706001a01bc01d201000501bc01cf02000cc929ef09861ec795b1bb9312aad9d0f0a508aad7a4e1cb068e9df0a5b702e3c7e1cb9901d5ab87ad8f6fdfd997d132e5d78adf1ebd8186b90a94ab82930992cdd19308f0f7b291038699f0b102fafd90db01ea8fc3b75a000a01bc01bcc4b303000901bc0188d2f503000501bc0181ddb171b6db25e7c91f85a916d7df0f000701bc01b7fb02000501bc013eed1efb220cc907001a01bc01ce0102000011c702000ccd29f309861ed0f1fae2ff12b0c4b0889908adaadbd597069096e5adb302e4b8f3f1dd01d5eef8ddeb7083a0e1f532f5ebfdfb1ec6dab1fd0a97c8e5ff0995c290ff08f3e196b503879685d502fbf5dce701eada83b360000a01bd01c7e99f03000901bd018aa1a903000601bd0186d571dae725f3cd1f85a916defb0e000701bd01b98702000601bd01811efb220ccd06001a01bd01c60102000001070081000cd329f909861edfbce8dee112b9a4beec8708b1a7ee82c906938c94f9ad02e5e2cfabc301d6d4e2e6f570b8cc91ab338e8baae51ed5a0b3a30a9cb5bbe10999f0f0e108f7ffeceb0388d0a5cb02fdaacef901ebc9e3ad61000a01b901d8e0c103000901b9018cd6f703000601b901c4cb7290f92685d31f85a916e9e50e000701b901bad902000601b9019f1efb220cd306001a01b901bb01010000000cd529fb09861ee4ab8db2d712bc99eeb88108b2d1c9bcaf069488cfbdab02e69b98bee501d6f6dbbfa370caaff6bd339695e4b31eda8d89850a9e84add7099bab90d708f9b4defd03898eb09d02fde6f4ff01ebef83ab5d000a01ce01deb2f703000901ce018dbe9103000501ce0182d99d72a2ff268bd51f85a916edb30f000701ce01bb9f02000601ce01a91efb220cd506001a01ce01b701010000486609070a08071f10030a10000701c10111ad02000cdb2a8109861ef2f5fbaeb912c4f9fd9bef08b6cedbe9e10696fdff89a502e7c4f3f8cb01d7dcc5c8ad70ffdba5f333aeb5919d1ee8d38aab0aa2f183b9099fd9f0b908fdd3b5b3038ac8d09302ff9be79101ecdee3a50185acb6c73e9da1ff23efaa9910fcac9708f1f2c9058ff3df02b6aaf10183979372d991269ddb1f85a916f89d0cf5ef069ad503bcf101d8dd71c33fc71efb220cdb0aa90a830983038101e701a5694d372321150f0b070503011311ac010201ba00370101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block49 (.nil))
      27 2159 0xbbf28e509861bf7dbd09cc510e1b6fcf7c30bfcb9c6f9f907cf98fecdcd05cb92a9d2c102c588aa99ef01c384ffdca96694f3d4f72eb88683d91beeb6e8cf09a4e7cdc508ae9ab6c5088fb5eeb702e4de929702dabccfbd01d685a4c161a5a7ef62000501c001b78da503000901c001d181f302b6aaf176cd9767d9bd22c8bf1f85a914ded909b6d7069ad503929d1f000601c001bb1efb230bbf06001a01c001a301010000148502000bc928ef09861c908387c09310f081eaf3a50c86ef839bbf07d5e9c7eecb05d080cea6b702c7a397fa9901c4aedb968f66ede6ced12ee0baa3df1c86d695b909acf2879308b5bdd6930896bea99102e794c7b102dcea8ddb01d7bfc4b761f9fc996a000501c001d3a9b303000a01c00185f502000501c001b4b168b3db22e6c91f85a914f0df09bef1069ad50394fb17000601c001ed1efb230bc906001901c00114840102000013ff02000bcb28f109861c94f1ac948910f2f79abf9f0c88f9dc88cd07d793a3a8b105d0fd88eab502c7dbe18dbb01c4d0d3eebd66ffcab3e32ee8c4ddad1c8bc2eb9b09aec0f98908b6f7f6890897f39ba302e7d2d28302dda6b3e101d7e4e4b5628af3bb6b000501d701d8fbe903000901d701d5ed8f03000501d701c98368c5e122eccb1f85a914f4ad09c0c3069ad50395c117000501d70139f71efb230bcb07001a01d701fe010200002003102118150102161712020202030115000c01d701cf28f509861c9ecdf5bbf510f8e1f9d7930c8d8f8de2e907d9e6da9bfd05d2f5fdf2b102c8ccf3b3ff01c594c59f9967a391fe872ef8d9d0c91c959c96df09b1dedcf508b9ecb5f5089adcffc702e8cee7a702de9effed01d8afa4b162ace1ff60000501d701e4a0d503000901d701d7bbc302b6aaf177f2a768e9ed22f8cf1f85a914fbc909c3e7069ad50396cd1f000601d7018b1efb230bcf06001a01d701f301010000040501030101171a16600810021032071016000b01d901d128f709861ca3bc9a8feb10fbd7a9a38d0c8f99e6cff707db90b5d5e305d3f2b8b6af02c985bcc7a101c5b6bdf7c767b4f5e3992f80e48a971c9a88ecc109b3adceeb08bba6d5eb089c91f1d902e98cf1f902dedba5f301d8d4c4af62bdd9a160000501d901e9f38b03000901d901d8a2dd03000501d90186f968fbf322fed11f85a914ff9709c5b9069ad503979317000601d901951efb230bd106001a01d901ed0101000002051004062b051007011008180c0a01010117000b09af010bd528fb09861cad98e3b7d71181c288bb810c93af98aa9307dde3ecc9af05d5ebadbeab02c9f6ceede501c5faafa8a367d8bdadbd2f90f8fdb31ca3e2988509b6cbb2d708be9b95d7089efbd5fd02ea89879d02dfd3f1ff01d99f84ab62dfc7e53e9da1ff20f597f769000901c001d9f19103000501c001b09d699fff238ad51f85a91586b30e000701c001989f02000601c001a91efb230bd506001a01c001e101000502fd01d102000bdb298109861cbbe3d1b3b9118aa2979eef0c99cfa2f1bd07e1e0fef6e105d8e0dd8aa502cba0aaa7cb01c6e099b1ad688de8dcf32fa998aa9d1cb2a899ab09bbb888b908c2c9f5b908a39aacb302ebc3a79302e188e49101da8ee4a56392adcb64000501bd01868f9903000901bd01dca6df02b6aaf178ee9369d691239cdb1f85a915919d16000701bd0199f102000501bd013ac71efb230bdb07001a01bd01d001000602f701e7298d09861cd8f9adaafd119be2b4e6cb0ca68fb8809107e9dba3d1c505decbbca29902cdf3e19b9701c8abedc3c168f8bfbbdf2fd9d783f11ccfb49bf709c591b3fd08cba7b4fd08abd7d99f02eeb7e6ff02e3f2c8b501dbeea49963f7f99760000501ba01a7fddd03000901ba01e191fb02b6aaf179e9ff6ac2b523c0e71f85a915a6f116000701ba019d9502000601ba01831efb230be706001a01ba01af01010000139102000bf3299909861cf68f89a2c111ada2d2aea707f1d5c8aca905e4b69bba8d02d0c7988ee301c9f7c1d5d569e3969acb308a95ddc51cecc09ec309ceeadfc108d484f4c108b495868b02f1aca6eb02e6dcacd901ddcde48d64ddc4e364000501b701c9eca103000901b701e5fd9702b6aaf17ae5eb6baed923e4f31f85a915bcc516000701b701a0b902000601b701bf1efb220bf306001901b701139001020000000bfb29a109861d89c89bf29911b8f890de8f07f6fcb693c105e8a885ca8502d2a9bcdbeb01caffa4b78d6aaaa5af9330aabfc3fd1cfff2f5cb09d5a6a79908d9edf49908b9e8ced302f3a4d1b302e8cdc4f101dee2e48565a1a1eb3e9da1ff21e0b5f96a000901d201e999ff02b6aaf17bb8b36bf6f123fcfb1f85a915cafd16000701d201a2d102000501d2013be71efb220bfb07001a01d201fb01010000070601030101100804225e2218022e031016000701ea0112df02000c8729ad09861da6ddf7e9dd11cab8aea5eb07fef6daeea505ee92e4e1f902d4fcf3cfb701cccaf8c9a16b94fc8dff30dafe9dd11d9cfef89709deffd2dd08e2cbb3dd08c2a5fbbf02f699919f02ebb7a99501e0c2a3f96686edb75f000501e90182a4bd03000901e901ee859b03000501e901b49f6ce39524a1871f85a915e0d10e000701e901a5f502000601e901a31efb220c8706001a01e901de010200000a0d3219150101190b0c0d0102040301010112000000080a04021b05110203131a1815060f030202122e000a01be010c8d29b309861db5a8e5e5bf11d398bd89d90882f3ed9bd705f18894adf302d6a6cf899d01cdb0e2d2ab6bcaa7bdb530f39dcabb1dabc4f9bd09e3eca8bf08e6fa93bf08c6c4d1f502f7d3b19502ecec9ba701e1b283f366b9d39d3e9da1ff22939bdf10fcac9708f1f2c904f0bae902b6aaf17cf2956d99a724b38d1f85a915ebbb0cf5ef069ad503a7c701d8dd71c33cc11efb220c8d0aa90a830983038101e701a5694d372321150f0b070503011312cf010101b4002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block50 (.nil))
      29 2737 0x2070128160c13050e1e040d080d000706b10103181302032b18051703080208050e000a069d011799020004000601df011a89bfcc8caf0fd2bfe0ede90b96adc597cb078e9cfdbdc718000601c70103dce4c1dd9906000601c101029e898deb8f06000601bb0101828491f6c106000501b5013cd7a1fbc905001901b00105069d014d01ab012801001b01ab011798010bcf024e9cbee4a58d0add28830986059bbff5cfa302afb4a9e9ed01b685e5f2db5fadd9f9852bac85fceb1a80e9fe8d08d5cdffaf07e6f49aaf07ca9695c502ccfc88e502c3b2879701c7e485a351000601d801cc81e11ea2c6cf1294ddc9099ed7fd04a9c0f902c2c6c56ed9e56bc29720a1dd1f85a913adeb0cf5ef06b9f902f7b701e1a171c335d11efb1f0add3b001a02fd01cc0104000016f5020009000601da011a9cf8dedc870fde959f9dd10b9ed8a8cc830793c3eba4df059fb1dfdf9b03dfc88dc48124000601b601029fdebba8e706000601b0010182e58fa9e906000501aa013d84c2f1b105006601a501270ae503001a03b701f4010bbf024ed6ea9c94950ae5288b098602b196ceb6f501b78dc8d4935ff4e98dcd2bccafe3a31a949cd59508dc89c78707ecdd9a8707cfe9de8d02cef4b3ad02c5a39faf01c8f9859b4a0006059701fdd7891eb990a712a2a3b109a5ca8504acdde102c4b78d6facad6c92af20b9e51f85a913bca30cf5ef06bee102f9cf01e2c971c335f91efb1e0ae53b001a03c201ba010400000e092c05290401150219021302040e14000911e20116a702000400060293011ac8d9a8cfad0ff8b5cbc99b0bb1b8c8a281079fbba2acf505a891eec38903e5e8988bab02b593e0e4a702a3bec1d3cd01b9bf86efb10184bfa9bda33c000501d7013deaacfabb05001901d20107a5b6fdf105000a01cd0102b792a9fb05000601c801c5dae0a301bad7e5fd0191b3d1ab018d9ca09913000501b4015cc3e2a704003901b0012e01001b01b00116a60107040402110913040302020e00080101010d1c070118054fda8bf9ee870af7289d09866194eb9bef2c958de9e11abfeed98708eacfc8ad07f9e9b9ad07dcc5e1af02d3a3938f02c9c1f5e501cbc8a589400006039f01edb7831eebf68d12c0e0bb09b58ad704b3fecb02c8d4af70e68f6dc6e520eff71f85a913dce10cf5ef06c9cb02fec501e5c371c336d31efb1c0af73b001901d5010b9301040000000b8128a709861ae180dff2fb108780b9c4fd0bbbee84c3c707a68bebcdf305ad809396ff03e9a4d6ebed02b7aecec4d102a5c99ac0db01bae8e2a9970185b8c69db561edde95c93ea2f68ddd2cbdc289e71ad88e85f108f2da81fb08818cd8fb07e3ce9c8902d5d9c8a902cbefb48301cd82c4ff7b000501ca0142aff0e71f88929b128d87bf0c000501ca01b882cd02b6aaf171cda967b8fb218e811f85a913eee70983e9069ad50381a31f000601ca01851efb270b8106001a01ca01fd01000607e9018f28b509861b8384e0beb5109bb686d8d30bcab8f2bfa907afafebe2bd05b3e7acf2f103ee92fbbfe302babacecbbf02a8beca8cd501bcd6af93d962ea98d9c72cf68b9d891afa86de9f08fe829fb5088ba4b8b507edc0bb8702d98c92e702cf95bead01cf87a4f168000601cd0184a6891fafd39512a48ab10b000501cd01bdd58302b6aaf172dde767b8fb21b88f1f85a9148889098fa7069ad503858d1f000601cd01cb1efb250b8f06001a01cd01c7010005039601b902000b9328b909861b8ce1a9e6a110a1a0e5f0c70bcecea499c507b283a2d68905b5e0a1faed03efc4e1b39702bbabe0f28302a9a9a0ebc101bd9aa0c4b5638de0a3eb2d86a090a51b83e089e30981a083a1088e98f8a107f0aa9fab02da88a88b02d08e8ab901cfd1e4ed0185acb6c7439cb5a51fbaf88112aad4ad7d000501c901bfa3b703000501c901878b67b8fb21c4931f85a9148fa50992cb11000501c9019901000601c901df1efb250b9306001a01c901b8010006038f019528bb09861b91cfceba9710a49695bcc10bd0d8fd86d307b3acfe8fef05b6dcdcbeeb03f09dd4acf102bbe4aa85a502a9decc9af701bdbc999ce3639fc488fd2d8eaac9f31b88ccdfc50982eef597088fd3989707f1df91bd02dac6b2dd02d0cab0bf01cff784eb5ec1dfa56c000501c601c0cab703000901c601c08ad103000501c6019bdd67b8fb21ca951f85a91492f309949d069ad50386df17000601c601e91efb250b9506001a01c601b10101000015a302000b9928bf09861b9bac97e28310aa80f4d4b50bd4eeaee0ef07b680b583bb05b8d5d1c6e703f1cfbaa0a502bcd5bcabe901be808acdbf63c38bd3a12d9ebfbd8f1b92a68b8909868cd9830892c7d88307f4c8f5e102dbc2c88102d1c2fccb01d0c1c4e75ee3cde970000501c301cbefa303000901c301c1d98502b6aaf173c58167b8fb21d6991f85a9149a8f0997c1069ad50387eb1f000501c30137fd1efb240b9907001a01c301a201000604d0019f28c509861ba9f785dde510b2e183b8a30bdb8eb9a89907b9fdc7b0ed05bbcb8192e103f3da938db302bdff97e5cf01bee5f4d6c963f8b782d72db6dee9f91ba0ec8caf098af9aee50896f6b7e507f8e7cc9702dcfce7f702d2f7eedd01d1b1a4e15f96b3cf66000501c301dce6c503000901c301c48ed303000501c30182f767b8fb21e89f1f85a914a4f9099cb7069ad50389bd17000601c3019b1efb240b9f06001901c301158d02000506b7010ba728cd09861bbdb098adbd10beb6c1e88b0be3b99cdcd107bfa4b5988505bfbceba2d903f6bddef49b02bfe1bcb2d701bfedd7b88164bfc6979f2dd788d0b11bb49ee3b70991b4f6bd089cdfb7bd07febb94df02def592bf02d4e986f501d2c6a4d95fda90d767000501ca01f3b09d03000901ca01c7abbb03000501ca01d5bf67b8fb2280a71f85a914b3b109a2ff069ad5038bd517000601ca01c31efb240ba706001a01ca01f1010100000107008114e502000bab28d109861bc78ce1d5a910c4a1a0ffff0be7ceceb6ed07c1f7ec8bd105c1b5e0aad503f7efc4e7cf02c0d2ced99b01c0b1c8e8dd64e38de1c32de79dc3cd1bbdf88efb0994d2daa9089fd3f7a90881a4f98302dff1a7e302d5e1d38101d390e4d55ffbff9b3e9da1ff1ffed5897c000901c301c8f9ef02b6aaf174fee367b8fb228cab1f85a914bacd09a6a3069ad5038ce11f000601c301d71efb240bab06001a01c301e401020000000bad28d309861bcbfb86a99f10c796d0cbf90be9d9a7a3fb07c3a1c7c5b705c2b29aeed303f8c8b7e1a902c18b97ecbd01c0d3c1c18b64f4f1c6d52defa7fd9b1bc2e4e4dd0996a1cc9f08a18e979f0882d9eb9502e0afb2b502d69df98701d3b684d3608cf6bd6d000501e70184a7bf03000901e701c9e18903000501e70193b567b8fb2292ad1f85a914be9b09a7f5069ad5038da717000601e701e11efb240bad06001a01e701dd01010000140701100a1714180213140902010d0c10000000160506015f061415040c08050c26000a01c4010bb328d909861bdac5f4a58110cff6dfafe70beff9b1eba507c79ed9f2e905c5a7cabacd02c2b4f3a6a301c1b9abca9565aa9cf68b2e87c7aa851bd1aae683099b8ea28108a5bcf7810886f8c1cb02e1e9d2ab02d7d2eb9901d4a5e4cd60bfdca33e9da1ff20959ee110fcac9708f1f2c904cc96d702b6aaf175d1ab67b8fb22a4b31f85a914c98509aceb069ad5038ef901d8dd71c338ff1efb230bb30aa90a830983038101e701a5694d372321150f0b070503011314c9010101ba00310101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 211 0xff9020b470701130401181503040c08010e050ff71500053301f10100050601e90100050601e10100050601c90100050601c10100051b01bd02072904341205120a15010a050fbb1000052701bb0100050601ad0100052101a102210e0a2b04011305150101011106010110050f9f020300000f93020100000f892200050601f90100050601e90100052001e3020c08150219150101010c2d0403010202030112050200000edf1b00050601dd020100000ed90202010201301005045e11010701101709031104011405021f00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block52 (.nil))
      35 233 0x11e10200050601d50100050601d10100050601c90100051f01bf02092601181001040101111e0217020e0511bd1400052201bb0201000011af0201901701180b0406030e22020208070501100511ad02030000119d020805171a01187104072c040806070e05119b3600053b01f90100050601ef0100050601e90100050601e50100050601bf0100050601b90100053701b5021701110401170201300d0b010c0510b30203000010a7020718182f0115020102060401040202020101122c00051c0195020100001091020802020201485421071f19010a020e05020000108302011f00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block53 (.nil))
      36 252 0x14890201000014830800055501f70212051a15020126030402010e0a0b091a0201120513f51800051701f1020305184403030b06280807010c0513ef1200051b01e50208142d032f0111070a10020d05010101100513e30203000013d51c00050601b30201000013930700050601ff0100053b01e102060301161406070c04120403181107021601120512df0203000012d302162806161601041b18020b02020502012f00062a01c90100050601bb0100050601a90100051e01a10203062f01011c110201070d04180c010c1005020000128f020100001287021d050101160d060e22073c0a01020e0512850203000011e902013a00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block54 (.nil))
      34 277 0x198f0222020e041b031118050101122004060101070202140502000017d70201000017bb0208070101181314040204541e042b18010601120517b9020c07061911070c1d060112200c030404100517b702050000179d020303010101011602380d030e4b0601471207020a0c011605179b02040808040404561a0802181707080902100517990205000016f90201000016ab02060207164a11074717022c1618070e0516a902030000168301ab00050601cb0100050601bd0100050601b5010005060105490115910200050601f50100051f01e902380d031415060f211924070203010e0514e70203000014e10201000014cd0223190f060231060f010218020b080103100502000014a702013a00410101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1321,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 219 0xff9020b060403131d0b01170802031811030c0f0212050ff71900053d01f10100050601e90100050601e10100050601c90100050601c30100052501bd0218130418010b060501190b080404010c0102050114050fbb1a00052901bb0100050601ad0100052301a10211131d0601130515020118180b010a01010112050f9f020300000f93020100000f892400050601f90100050601e90100051e01e3021010250219041106012b040a02010b0210050200000edf1900050601dd020100000ed9020c0819020d0b17012a0b050b04010e05021900450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1321,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block56 (.nil))
      35 230 0x11e10200050601d50100050601d10100050601c90100051b01bf020c12234d1c0d010307010a0511bd1000051f01bb0201000011af021e0a04300f0602112002020e06010e0511ad02030000119d026a070501011807110c0c15010230041201021205119b3700053b01f90100050601ef0100050601e90100050601e50100050601bf0100050601b90100053301b502040c24180b061b1b07030a060c0510b30203000010a70204010302015f0276321a07020a040e280005200195020100001093020d06011813010404290201181110070502021205020000108302012300430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1321,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block57 (.nil))
      36 245 0x14890201000014830800055301f7020c0705011702081b0d0a0b032e021801100513f51600051901f10207011231650b0d18011a080608010e0513ef1400051901e5020501011701121e5815211a020f080e0513e30203000013d51a00050601b30201000013930700050601ff0100053101e1021301041f1130150318030e080c0512df0203000012d3020c0806220635030f091a07100c2600052c01c90100050601bb0100050601a90100052001a1020e0a1a0b0b3101220b0302070a01010101021205020000128f0201000012870203040304040e062e5e0e3c0e01090201100512850203000011e902013e00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block58 (.nil))
      34 276 0x198f02120c0c1f11060503160232040309030413000501f00117d90201000017bb0208040806041418180e080217190e02020502120517b902070403101f01150311040201111f02080807120517b702050000179f0205021103041518031601120718020404060206011405179b02080201010101181a146112060b0d190a0609120517990205000016f90201000016ab020116020a0e180f06033214030c0516a9020300001683018f00050601cd0100050601bd0100050601b50100050601054b0115910200050601f50100052101e9023a0e18151b1005030e0a180a07050201100514e70203000014e10201000014cd02360f1902180810150315011a02070e02100502000014a702013c00410101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block60 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1283component_07Block33 hcut04) (.cons rankEight1155Head1283component_07Block32 (.cons rankEight1155Head1283component_07Block31 (.cons rankEight1155Head1283component_07Block46 (.cons rankEight1155Head1283component_07Block42 (.cons rankEight1155Head1283component_07Block38 (.nil)))))))
      24 1120 0x1f0119012d0314040f031e010c0d000a07b6010601f60119fbada1e69d0fca81c7bdab0b90a5d7d0b1078aafa0bee518000601de0103dae1f2c5bb06000601d801029cedf7f6bd06000601d2010181bdcde4b306000501cc013cb6aceacb05001901c7010503c4010a01c2010503c4010601bd01c0abaec504000703c4018cabbb03004101ae012d0ad103001a03da01b3010bdb024df287e5b2d70ad127fd09860598d5ed94b902ae8fe094f701b5a386bfe15ef9fda7bf2b94c4cc9119f2dcadd708d0f48f9d07e2d6b09d07c1d8e8d902cbc7badf02c0c8a2f301c6f7d6b950000605fe01a7f2931e9290fd128af0cb09bcc79505ea85a502cad99d6e9ddf6ac9f35ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951e89200ad13e001a03ef01d901030000040401011305210d02541a040202171d0a080401141a000503f9010107008100000000179702000c000602a5011a8a80cd8eeb0fd2e6e1bc8d0b96c9b3aaf7078eaedaece3180006028d0103dcede6b8fd060006028701029e8ed788cb060006028101018286d68fc506000501fb013cd8b9a0ed05001901f6010503f2010a01f1010503f2010501ec0101c197f38301bbc4aabb018edcc2fd0189fee4b914000503e3015ae9b6a157e7fa8d559f87d542cda7e540b2d1813ec1b8e918003501c3013201001b01c3011796010d0403020101100d031302040202080b090601070401010101021a054e9e81e7acc10ad728830986059bccf5e9af02afba9ea4a101b689abe2c75fafc7d8992bacf285971a81aae9c108d5e3cdeb07e787d4eb07c5f7bf8f02cd82c6f902c1fd958501c7e7f7af5ae9b6a142cda7e51ea3928b12958aed0999c2b704a9cbdd02b7dfa76edbf967f58d208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31e891f0ad701aa001a03b101cb010400001406060232180b0b3e0106060c0000001b1501050f07010113280d260a010e24000a0390010601e9011a98d3f8b7b90fdbcbfbbaef0b9ced8f85bd0792ae959ae1059ec3febea503def9daacbf24000601c501029fafb69ad906000601bf010182cfdebad706000501b9013cfac5d78f05001901b40107a9d5d4a705000a01af0102b8c79c8d05000601aa01c284b7c104003e01a5012a01001b01a50116fb010bbf024ec9fbe9a6ab0add2889098602b0e4dcb3cb01b6efd185ad5fe59288f32bc59fbe9d1a8ff9a5ab08dad38cb907ebb8f9b907ca9695c502cebdd39302c3b2879701c8d898a50185f9f9e142f2ddb71eb49399129fa58f099ed7fd04ac82df02c2c6c56f9a936bc29720a1dd1f97af13adeb0cf5ef06b9f902f7b701e1a1728535d11e891e0add0aaf0a830983038101e701a5694d372321150f0b07050301130bbd010301a90012700115ff0200050601e50201000015c502290401021811060118120302010a2301020909040201160515c102030000158102081d12040230162506090a0514ff0203000014dd3d00050601ad01000506019f01000506019902010000148b020109002d0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1965 0xfe302000ddf2b8309861481cbacd68d098cadf1b2e306d5eeb9c7af03848fa5e6a101e8efc9f0c779fdbf8a9937b985b39721a29cebc10b8bb4a3eb09fde6aaeb09daf6a2d703a9f7b8f9039ea7b69d50000501ac017494f8a104001901ac018dcdf967a4f529aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01e201000602db01f12b9509860998a380baad06deccefa2a103888bd5be8f01eba0ccf2897b9da297973881d5adb921cde6b4ef0b99f7bca50a8af085a509e7d2a5f903aea5acb703a2c68cd345000601af01ad8c8f03001a01af0187b767a4f529e0f108000701af01b1d902001101af01f101001a01af01cb01000502db01c502000df72b9b0986099c9fb0929b06e1c1d6c0c70389b590868901ec86a39d9f7bd2c39bc13899f080ef21dca9cda90b9ee399e30a8f9df8e309ebf0fcaf03afdfa8a103a3fafee549000501ac0175dfe88904001a01ac01c5a167a4f529f2f708000701ac01b6cf02001101ac01f701001a01ac01c401000509de010dfb2b9f0986099ef2a5a28f06e3ba9baa8b038aa68cb68501ecca87ba837bf683f3dd38aa81e39321e68188a50ba280adb70a9291f0b709eedae0d303b0dba5bd03a4f3caf146000601af0181d08503001901af018feebd67a4f529fefb09000701af01b9f302001101af01fb01001a01af01bf010100000fbd02000dfd2ba1098609a09bdfea8906e4b6bddeed038adecace8301ecebf9c8b57c87e49feb38b28ad4a521eaece5e30ba3cef7a10a93cbeca109f08fd2e503b199a48b03a5aff0f701bab3cf937692c4833e919ab15c000501af01f9879903000e01af01838b67a4f52a84fd08000701af01bbc502001001af010dfd02001a01af01bc01000501af01af02000e892bad098609a894bf99e506eaa08c9bb9038db1bfddf701eeb7a69ee17cf2a6a8bf38e2bffb912287f396d70bada6b29d0a9ca7d39d09f8ccffd103b48d9bdf03a899d59b01baf3b0bb76f7fbf73ea6bae91c9f8bff10feed915e000d01af0190fedf67a4f52aa98909000701af01c5b102001101af018901001a01af01ae01000501af01a302000e932bb7098609aee3e481c706ef8db8a3a3038fcbf6d5ed01efe0e0e6db7dcb888585398aecb0eb22a08dea8d0bb5afa3af0aa3c9beaf09ffd5baab03b6c394e503aac793b901bbf89b9977ccbfed3ed2deb356000501a9018af6eb03000d01a90191e5e567a4f52ac79309000701a901cdcb02000f01a901200e9303001a01a901a2010200000f9502000e9f2bc3098606f4f786dfef03929eebe5e101f1ac8dbd877eb5ca8dd939bba1d7d722bd949b810bbf86deab0aaca5a5ab0a8892e79703b9b78cb903adb0f7dd01bd97cebd78b1f7e13f87efbf56000501d80199b5d703000d01d80192e1b967a4f52aeb9f09000701d801d7b702001101d8019f01001a01d8019401020000120515060513061218181a0a0304030101160005160103170c0a07012b020101011206101803050112000c05a901a72bcb098606f8e890b2f7039480e4c5d901f2b3d5f6cf7efccbbe9139dbc59c9f22d0c390f90bc5c185d30ab28d94d30a8de6afdf03bbaf86f103afa28ff501be81f0d578f5c7d93faba5c74c000501a401a38a9f03000d01a40193b3f167a4f52b83a709000501a401b10bddff0699bb07000501a401b301000601a4011f0ea703001901a4010f8b02000506ad01fb02000eb72bdb09860397c4d685c901f4c2e6e9df01808ace9f813a9c8ca5af22f7a0fce90bd2b5d4a30abddcf3a30a998dc0ef03bf9efbe103b384c0a501bfd6b58579fce7c93e92f6f34b0005019b01b6b3af03000d019b0194d8e167a4f52bb3b71effa712ccf30beb8f0699d102e8d501d8b91b0006019b011e0eb703001a019b01fa01020000000ec52be9098601f6b085cebd018186f0d3e33ad4cabdad2399938b9b0bdddbd9890ac7f2d6890aa2ffdfed03c2d0f28303b6aacacf01c190b0ef7af393bb3ecf9cf9480005019b01c7a7ad03000d019b0195e98367a4f52bddc51effa712def90bf6cd069fd3150005019b018b010008019b01c501001a019b01eb01000602d901cb2bef098601f795dbf9d30181bc91d88d3aece590e323a7d6a3d50be2c7b6c70acca0c9c70aa79eb6a303c48aeded03b7dfbce101c1e08ac17ba5efb53ee988d741000501be01cec6e303000e01be01a6ed67a4f52befcb1effa712e6d70bfbc306a29d02e8d501dae51a000601be011d0ecb03001a01be01e5010100000c041b060901800101080000000701181818481d010c0501051306230204021225000a02c9010ecf2bf309860181dfd2b0a93afcf6f38723b1added10be5e4ca9b0acf94c19b0aaa889ac703c586eb8903b8d888ed01c2959bcd7bc7d7b13efaa5eb3c0005019501d3b18703000e019501d08967a4f52bfbcf1effa712ebeb0bfee706a3f9140005019501a1010008019501cf01001a019501e101010000000ed12bf509860181f1b2dcb73b84ffe49923b699bc8f0be7b394850ad0cebd850aabbd8cd903c5c4e9d703b994aef301c2afe4937bd8cbaf3f82f4b51c9f8bff11d5e69908f096870484b8c902b5eedf0196e4d767a4f52c81d11effa712eeb50c80b906a4e702e8d501dbbf71ad33c31ef51c0ed10aa70a830983038101e701a5694d372321150f0b07050301130edf010100000edb020b02130b02120e130d0801a700050101021005020400390101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block61 (.nil))
      28 2206 0x10fd02000cf92a9d09861fb5dfd8d5cd12ed869bccfb08c8ebc6dd9506a4acdec4a902edcec29f8701dbaf8e92d172f48dc0cf349dc0a9811faba6cbe70ab98ceecd09b3d9ffcd0992ece5c103919dffef0386a4a1eb01f0dee6a95b000a01e701bdbda103000901e7019afeab03000601e701b2ef74e7eb26f7f91effa717aeaf0e000701e701ab9902000b01e701f901001a01e701fc0102000005011805062511041b170e0a01010e0000000103021b182b020316021005030e06010328000c04df010cff2aa309861fc4a7dced8b12f5e4d1a7ed08cce7f6b58306a7a1c5e2cf02eef7fce78101dc94e4bde773a9aec4f934b5dafcb71fb9e9e4a10abdf8cc8b09b887f38b09978bbbf70392d7fbd90387d993fd01f1ceb0cf57000a01b901cdf69703000901b9019db3bd03000501b90185f0d9759dfd2789ff1effa717b9990f000701b901acdf02000a01b9010cff02001a01b901f101000604d901832aa709861fce82b4fcdf12fbce9fe4b908cfbaebc4f706a99a8acc9302efe8f996fd01dcd8c8dacb73ccef9d9534c5ecdedb1fc3c19f9d0ac195dfdf09bafbeadf0999f5a09b0393d3f8f50388d1e08901f298e29356000a01bd01d8f1bb03000a01bd0181c902000601bd0199f575c2892796831effa717c0b50e000701bd01ade302000b01bd018301001a01bd01eb010008098401000d852aa909861fd2efe184c912fec38782df08d0e4a68cf106aa96ad80f502f0a1b7aefb01dcfabae8fd73decfc9a334cdf5cfed1fc8acfcdb0ac2e4a9c909bcb5e6c9099baa92ad039491f7c303898e868f01f2bdfaf558000a069801deaf8d03000901e3019fe8cf03000501e30186aec375d48f279c851effa717c4830f000701e301aea502000901e301220d8503001a01e301e7010100000404191610190502011915030c08010410000000260402091317010e0a1816022a0201020101122c000a0ebd010d9d2ac1098613a1bcddeea708e0d5e4eca906b5e9c9fa8d02f5c7a1cee301e0919495d575b3d3dacb35aee09dc52082b9dec30ad6939fc109cdedb4c109aca4ec850399f9e6eb038ee1ced701f5fca48d51000a01b301a092e503000901b301a9bd9703000601b301a5eb77acd727e49d1effa717efab0e000701b301b4bd02000b01b3019d01001a01b301c101010000000da12ac5098613a7a6acaaf308e3a8d9fc9d06b7e28ee3d102f6b89dfedf01e0d4f8b2b975d794b2e735bef1ffe9208c9199bf0ad9b0b39509d0e1ac9509af8ed0a9039af5e487038fda9ae301f6c6d5d157000a01b601ab8e8903000a01b6018ba302000601b601cf8777d0e327f0a11effa717f6c70e000701b601b5c102000b01b601a101001a01b601bb0101000010b902000da32ac7098613aa9b93c99908e4d294c49706b8deb198b302f6f0dc96dd01e0f6eac0eb75e8f4def535c6faf0fb2090fcf6fd0adafefcff09d29ba7ff09b0c3c2bb039bb3e2d5039096c0e901f6ebeeb35a000901cc0124b0cbdb04000901cc01abf2a903000501cc0188e3d577e2e927f6a31effa717fa950f000701cc01b68302000b01cc01a301001a01cc01b8010200000f08012f0123041808190c0207040e14000708cf0110a902000dad2ad1098613b8e397e0d708eba1b9abf906bdcbdda09d02f98b938ed301e2a0a588e576c1d6bbbb35efa7a6d520a997cab30ae387ee9109d9bd939109b7cbfd95039de9dbdb0392c3ff8701f8a5ea9d018592cae93e919ab123bca1bb62000801b20105aff5c704000501b20189cadb78bd872894ad1effa7188c9b0f000701af01b8cd02000b049a01ad01001a01af01a8010006049a01b92add098613caa08396bb08f39a98dbd506c3b5abdce902fbde889ec701e3ebd1df9177ac98c48f369fdccdc120c69dfba70aecdfa98d09e298fa8d09c089aa8103a0ddd3af0395ade3ab01f39bbbcd71d3dcc754000502e801dfad8b03001201b601c6af5ab98928b8b918a1ef0b000701b601bbd902000b01b601b901001a01b601970101000001070081109502000dbb2adf098613cd94eab4e108f4c3d3a3cf06c4b1ce91cb02fc96c6b6c501e48dc3edc377bdf8f09d36a7e5bed320cb89d8e50aeeadf2f709e3d2f5f709c1be9c9303a19bd1fd0395ea89b159000502e40171e4d0c504001902e4018adafd5ab98928bebb18a5bd0cf5ef0699bb03bc9b15000901b501200dbb03001a01b5019401020000108702000dc52ae9098613dbdceecc9f08fb92f88bb106c99efa99b502feb0fdaebb01e5b6feb5bd7896dacce336d091f4ad20e3a4ac9b0af6b6e48909eaf4e18909c8c6d6ed03a3d1cb83039897c7cf01f4f4c4c972b994bb3e919ab122feaeaf66001101b2018bc28367a4f528dcc509000701b2018dcd02001101b201c501001901b201108602000504b4010dcd2af1098613e7b08bc5b70980b8e2ab9906cd9083ecbd038092f68eb301e6bec6ef8578dddbfd9b36f0b5b8f520f6d3a2930afcf18bb109f0dcd0b109ce9a9fb503a5c9c5bb039a88dfe74c000501b50172fce4b304001a01b50194bb67a4f528f4cd08000701b501949502001101b501cd01001a01b501fb010100000ff302000dd32af7098613f08ec1a0a90984b592838706d084eb8ae30381bcb0d6ad01e7a49d9a9b7992fd81c53788d08cab218596bacd0b81dce8ef09f58ac3ef09d2b8f5eb03a783c1a5039bbdd1f955000601cd01afc0ad03001901cd018cd2a567a4f52986d309000701cd01998b02001101cd01d301001a01cd01f2010200000c010301030f091602185e2b1f0a0d021016000701ba010feb02000dd92afd098613f8ecf6fb9b0988b1c1daf506d2f9d2a9890382e5eb9ea701e889f3c5b179c89e85ef37a0eadfe12193d9d3870b86c8c6ad09f9b8b7ad09d6d7cca103a8bdbd8f039cf2c48b01bab3cf9373e29ca73e919ab11c9f8bff10f9879908f096870484b8c902b5eedf018d908f67a4f52998d91effa712ccb10b9e810699bb02e8d501d8b371ad33c31ef5210dd90aa70a830983038101e701a5694d372321150f0b07050301130fea010201b300310101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block62 (.nil))
      28 2271 0x107008112ad02000c9f29c309861ddba799f5ab11e9fdf5f9cd088da1fbb7a305f8d4d1fdef02d9e0d3e7e101cfb9ff8b876cd59dffd931b2b0c5d71dd1b6dd8109f0bcf4ab08f2a9bbab08d3a0d59702fbb8beb902f18af1dd01e3d58bef67bdf9e1630005028101bfa8cb030009028101f6e19d03000502810193b96ebbdd24e99f1effa7168bf90e0007028101acbd0200060281019b1ef5220c9f06001a028101ac01020000200412060b030a040e060f0404013d03081600052e0104010103010e0a14042e021803140d0d101100071a011601011a14101b08011817010f02020203011213000b10d501a329c709861de581f284ff11efe7c4b699088ff4f0c79705facd96e7b302dad1d097dd01cffde3a7eb6cf8ded7f531c2c2a7fb1ddb8e97fd09f3da87ff08f59db2ff08d68ab9bb02fcb4bbd502f283bde901e49fbdb367dfe1dd5a000501ba01cacb9f03000901ba01f8afa902b5eedf7ebcd56edfe924f5a31effa716939516000701ba01adc902000601ba01af1ef5220ca306001a01ba01a301010000129302000cab29cf09861df8b7a2a4a711fbbae1afb108959adae6ff05febea0babb02dcb3c8f7d501d185abe1b36dbfe088ad31e2e5ecc31deebd8df509fa94afa708fb85a2a708dbde828302feacb68d02f3f4d68101e5b4a0bb68a3b1d564000501b701e190c703000901b701fbcbc103000501b7018f8d6fa881258dab1effa716a1cd0e000701b701afe102000601b701d71ef5220cab06001a01b7019201000608e301af29d309861e8291fab3fb1281a4afebfd0897edcff6f30680b6e5a3ff02dda4c5a7d101d1c98ffe976de3a0e0c931f2f7cee71df894c8f109fdb1c2fb08fdf999fb08dec7e6a702ffa8b3a902f4eda28d01e5fed1ff68c599d13e919ab122ecb39b62000801bb0104fd99cd02b5eedf7fb8a96fcc8d2599af1effa716a8e917000701bc01b0ed02000501bc013deb1ef5220caf07001901bc0112890101000011ed02000cbd29e109861ea48faeeae11295d682c08708a18fe9eec906879cd695ad02e0aff8cfc301d3b6aee2f56edfc395ab32abb5e6e51e9a86d7a30a88d7c7e109888efce108e8ba85a50382daa9cb02f893acb701e882ffad61000a01bc0193ecc103000901bc0182eaf703000601bc01c8cb70cab725c3bd1effa716c28b0e000701bc01b4d702000601bc01b11ef5220cbd06001a01bc01ec01000501bc01e502000cc129e509861eadea86fab5129bbfd0fcd308a3e2defebd0689959afef102e1a0f4ffbf01d3fa92ffd96f8383edc732bbc7c9891ea3de929f0a8bf4dbb5098b82f4b508eba3e9c90383d6a6e702f98bf8c301e8cdb0f15a000a01bc019f8f9503000901bc0184b98303000501bc0180f1e770eec325cfc11effa716c9a70f000701bc01b5e302000601bc01c51ef5220cc106001a01bc01e401000501bc01d902000cc729eb09861ebcb28b91f312a49e86d7c508a7df8ed6ab068c8a829d9702e2caafc7b901d4dfe9aaef6fb8a4f1f132d3e29cbf1eb2a1aad90a90e0b8f3098fb0e7f308efc2bfff038590a2d102fac0ead501e9bcfb975a000a01bc01b0839303000901bc0186ee9503000601bc01afd171a4d525e1c71effa716d4910e000801bc01b501000601bc01e31ef5220cc706001a01bc01d801000501bc01d502000cc929ed09861ec19fb799dd12a792edf5eb08a988c99ea5068d86a4d1f902e382eddfb701d581dbb9a16fca859dff32dbeb8dd11eb78d88970a92af82dd0990eae3dd08f0f7b2910385cea19f02fafd90db01e9e293f95a000a01bc01b5d4bd03000901bc0187d59b03000601bc01c49f71b6db25e7c91effa716d7df0e000701bc01b7fb02000501bc013eed1ef5220cc907001a01bc01d40102000011cd02000ccd29f109861ecafa8fa9b112acfcbcb2b708abdbbeae99068efee9bbbd02e3f3ea8fb301d5c5bfd6856fedc5f69b32ebfceff51ec0e4c3930a95cc96b10993dedbb108f3e196b50386ca9ebb02fbf5dce701eaacc5bd60000a01b901c0f79103000901b90189a3a703000501b90181edbb71dae725f3cd1effa716defb0f000701b901b98702000601b901811ef5220ccd06001a01b901cc01020000000cd329f709861ed9c293c0ef12b5daf28da908afd7ee86870691f3d0d9e302e59da4d7ad01d6ab96819b70a2e6fac5338497c3ab1ecfa7dbcd0a9ab7f3ef09988cceef08f7ffeceb0388849aa502fdaacef901eb9c8fe35d000a01e501d1eb8f03000901e5018bd8b903000601e501aba57290f92685d31effa716e9e50e000701e501bad902000601e5019f1ef5220cd306001a01e501c1010100001612100a062b0b12180203140c0000001213170f270102151a010c070522000903a001010700810000000cd529f909861edeafbfc8d912b8cfd9abcf08b181a8ce810692eff38ec502e5d5e2efab01d6cd888fcd70b4c7a6d3338ca0b4bd1ed493b98b0a9c86bdd90999c6cad908f9b4defd0388c298f302fde6f4ff01ebc1a8c55e000a01b901d7bcb903000901b9018cbfbf03000601b901bff372a2ff268bd51effa716edb30e000701b901bb9f02000601b901a91ef5220cd506001a01b901bd010005039c010cdb29ff09861eecf7c3e09712c1ae8f86c108b4fdd8a5ef0695e4daaceb02e6ff9db7a501d7b2debae370e9e8aafd33a4bb87f31ee2d6d1c50aa0f29b97099df4be9708fdd3b5b30389fc94dd02ff9be79101ecb0f2eb57000901e30123e8b0b704000901e3018ef4d103000501e30182fddd72d991269ddb1effa716f89d0f000701e301bcf102000601e301c71ef5220cdb06001a01e301b10101000005131810102503181307040609040e0000000b04171901060c661b15150813010e26000a01c0010ce52a8909861f859aa087a912cff6939dff08bbccfd8dd1069ad286b4d502e999d4af9b01d8dc9982dd71c2ca87c333cce7bdcd1efaf1a4fb0aa8fb8ca909a596a9a90984dbf08d038cb28de30381c9a5af01edeaeed5018592cae93e919ab12484c78910f9879908f096870592f7ef02b5eedf0183e4e373b3af26bbe51effa7178aa30cf5ef0699bb03bfcf01d8b371ad3ff91ef5220ce50aa70a830983038101e701a5694d372321150f0b0705030113119f010101b600310101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block63 (.nil))
      30 2619 0xbb328d709861bd596cececf10ccdaaf95c90bedd2eaeaeb07c5e3a189e705c49e8fdcc302c1f6b5d8cd01c193ed81fb6596cbb1e52dfed0e88b1bcbfda4ed0999a9e1cf08a3ef9ccf0886f8c1cb02e1a589c502d7d2eb9901d3fcd2c360ad82cd62000501bd018f80ef03000901bd01cba4d902b5eedf75bac567a4f522a4b31effa714c98509aceb0699bb038ef91f000501bd0138ff1ef5230bb307001a01bd01d101010000000bbf28e309861bf2a6d6fdcb10de979acbad0bfa90c9ecd707cddc80b9c305ca87de998f02c4c9aae8c101c2df99d8a766818dbab92eaf868ef71be983d5e109a3819ccb08accb83cb088fb5eeb702e499819902dabccfbd01d5dbe78f6192bac167000501c001b0e8eb03000901c001d08efd02b5eedf76b69967d9bd22c8bf1effa714ded909b6d70699bb03929d1f000601c001bb1ef5230bbf06001a01c001ab01010000148d02000bc928ed09861c8ac9b3a4dd10ecdf9ee2eb0c84c483d8f107d4aba5a1a505cef58aa0f902c6e3e1e0b701c488d4a0a166d9ef96ff2ed7b2c4d11c819ea99709ab8a8ddd08b3eceedd0896bea99102e6cefa9f02dcea8ddb01d795e2f961e6feb76a000501c001ccffbd03000a01c001929b02000501c0019d9f68b3db22e6c91effa714f0df09bef10699bb0394fb17000601c001ed1ef5230bc906001a01c0018c01020000148702000bcb28ef09861c8fb6dfacc710efd48681910c86cea8eec307d5d4dfe99f05cff1acd5db02c79c9ff8b501c4aac6aed366ebcfc38d2edfbbb5e31c868a86d509acd8d7c708b5a6eac70897f39ba302e78cf8ed02dda6b3e101d7bafbdb61f7f2b56a000501c401d2d0e703000901c401d4f9a103000501c401b1ed68c5e122eccb1effa714f4ad09c0c30699bb0395c117000501c40139f71ef5230bcb07001901c401148602000909b401fb02000bcf28f309861c9991b7bc9b10f5bdd4bddd0c8ae2f399e707d8a7d4f99305d1e9f1bf9f02c88d9ca8b101c4eeaacbb7678f909ba92eefcd98871c8fe1c1d109aff5eb9b08b89ae29b089adcffc702e888f68902de9effed01d885ad9f6299dab164000501de01ddf3bb03000901de01d6c7ad03000501de01db8968e9ed22f8cf1effa714fbc909c3e70699bb0396cd17000601de018b1ef5230bcf06001a01de01fa010200003511021404041418110403300211010102021218000b0ca00113f502000bd128f509861c9dfee3c48510f8b2bbdc830c8ced98afb907d9d18fc18d05d2e693f48102c8c5dac0af01c5909cd9e967a0f0c7b72ef7d689991c94cd9f8f09b1c4b58508b9d4de85089c91f1d902e8c6f4d702dedba5f301d8aac68162aaceaf65000501c101e3c4e503000901c101d7aeb302b5eedf77efd768fbf322fed11effa714ff9709c5b90699bb0397931f000601c101951ef5230bd106001a01c101f401020300070ada010bd528f909861ca7d9bbd3d910fe9c8a98cf0c9181e2dadd07dca484d18105d4ded8ddc502c9b6d6f0ab01c5d480f6cd67c4b19fd32f87e7ebbd1c9ea4da8b09b4e1c8d908bcc8d5d9089efbd5fd02e9c2f1f302dfd3f1ff01d8f4f7c562ccb6ab61000501d701eee7b903000901d701d8fcbf03000501d70198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601d701a91ef5230bd506001a01d701e9010100000d040f0a1205010526040129070c0b021016000a0c80010bdb28ff09861cb6a1bfeb971186fabff3c10c97a0d29bd307e0a0b4a8ef05d7d3bffbeb02cae091b8a501c6b9d7a1e367f9d2a3fd2fa082bef31cace7f2c509b9cda69708c0f6c99708a39aacb302eafceddd02e188e49101d9e4c1eb62ff92a53e919ab120ffdbb769000901c001dbb1d102b5eedf78d6dd69d691239cdb1effa715919d16000701c00199f102000501c0013ac71ef5230bdb07001a01c001d70101000013b702000be7298b09861cd3b1c89a931198b7aba9a50ca3deb19dbf07e89993d8cb05ddbd8eb8b702cdb386c89901c88583f88f68e494acd12fd0b7e5df1cc9eea3b909c3a4e19308c9d2b09308abd7d99f02edf0e5b102e3f2c8b501dbc3d6b763e4ca996a000501ba01a1c3b303000901ba01e09bf502b5eedf79d2b16ac2b523c0e71effa715a6f116000701ba019d9502000601ba01831ef5230be706001a01ba01b601020000139702000bf3299709861cf0c1d0c98f11a9f496df8907f091f388a705e3a6dcf58302d085fbd88d01c9d0b0cebb69ced6b5a53080ed8ccb1ce6f4d4ad09ccfc9c8f08d2ae978f08b495868b02f0e4dd8502e6dcacd901dda2eb8364ca828d64000501be01c3abaf03000901be01e5869902b5eedf7ace856baed923e4f31effa715bcc516000701be01a0b902000601be01bf1ef5220bf306001a01be0196010203000604c801138302000bfb299f09861d83f780e8b711b5c7b3d8a107f5b7dda88f05e797e6c88b02d1e7f4b88501cad7f988836a95d7e5dd30a190d1931cfaa3caa509d3b6c3b708d89686b708b9e8ced302f2dcd7bd02e8cdc4f101deb7ce8b658dd2855f000501ba01d9f0d703000901ba01e8a2b102b5eedf7ba0bd6bf6f123fcfb1effa715cafd16000701ba01a2d102000501ba013be71ef5220bfb07001901ba01138202000501ba01e502000c8729ab09861da1878997b311c7849f8e8507fdb0bcd7eb05ed81b584d702d4bae9c7f901cca3a5deaf6b8099eeb130d1c5f7ff1d97a9fb9909dd8dfeb308e0f1edb308c2a5fbbf02f5d0cf9102ebb7a99501e096e2d765f389f93e919ab121fbd8d366000901ba01ed8cd503000501ba019c916ce39524a1871effa715e0d10e000701ba01a5f502000601ba01a31ef5220c8706001a01ba01e4010005039001d702000c8d29b109861dafcf8daef111cfe2d4e8f70881acecafd905eff69ca2fd02d5e4a48ff301cd88fc89c56bb5baf2db30e9e0cbb51da5ed93d309e1f9dbf108e59fe0f108c6c4d1f502f78acafb02ecec9ba701e186acfd66a5e5f35e000501d6018cccd103000901d601efc1e702b5eedf7cd9fb6d99a724b38d1effa715ebbb16000701d601a7c702000601d601c11ef5220c8d06001a01d601d6010200001b0e07011613040518180204060705011016000502fd0101070081000012cd02000c9129b509861db9a9e5bec511d5cca3a5c30883ffe1bfcd05f1eee18cc102d6d5a0bfef01cdcce0a6a96bd8fbcaf730f9f2add91dafc4cecf09e596efc508e893d8c508c9aeb69902f886c89702ede4e7b301e1d0dec166c7cdef65000501ba0197efa503000901ba01f18ff303000501ba0183976dbdb324bf911effa715f2d70e000701ba01a8d302000601ba01d51ef5220c9106001a01ba01cc0102000012bf02000c9729bb09861dc7f1e9d68311deaad980b50887fc9197bb05f4e3c8aae702d7fedb87e901ceb2b6d1bf6c8e9ccfa131928d818f1dbe87e78909ea82cd8308ecc1cc8308cdcd8ccf02f9c0c48102ef99d9c501e2c0a8e766faa9e93e919ab122a8e3a310f9879908f0968704f3c58502b5eedf7dc1816df3c524d1971effa715fdc10cf5ef0699bb03aaa501d8b371ad3cf31ef5220c970aa70a830983038101e701a5694d372321150f0b070503011312be010201bd003b0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,1,true⟩],1373,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block64 (.nil))
      26 2734 0x10006029f011a84b8e7fe810fcfbbd7fee70b9498acc8a5078ceccaf3e918000602870103dc888eedb7060006028101029dd1d5dba106000601fb010181eaf8b58f06000501f5013ccbc0dd8705001901f0010503c8010a01eb010503c8010601e601c284b7c104000603c8018ebe8bb7018acca7d309000501d2015ad687a35899a4ef54dda3fd42bf8def40d6e71300050ee2012fbfaebd04003501ba013301001b01ba0117a3010401033201030204200601060502030110054e8daab7fa830add28810986059abec7ffcd02aef9c3d1a301b5e2c297955f9b9cc98b2ba3d2e78519fbe4f18308d3f6fb8107e5b2d08107ca9695c502ccbbc5ab02c3b2879701c7bda9cd60000601f601bf8def1e9cd7e112919b87099ed7fd04a8d5d702c2c6c56ec4ab6bc29720a1dd1effa713adeb0cf5ef06b9f902f7b701e1a171ad35d11ef51f0add3b001a03b401d101000506c101ff02000300060291011a97ee989da90fdb8ef4f7ff0b9cc1c19eed079292b593d1059eafd1d2d503deeb95dfcf24000601ed01029fa6d9ecc906000601e7010182cbe382e706000501e1013cf8d8f09f05001901dc010503b1010a01d7010503b1010601d201c39592e904000603b1018fa8adcf018bb3d6cb09003e01be012d0ae503001a03ac01fe0105040501010d130d0602040201010101010f0105040c040501021a054ec7cac8d7fb0ae52889098602b0dbbcb19b01b6ea8ad0dd5fe29df9c32bc3f6abcd1a8f93e6fb08dab1a2a907eb9abfa907cfe9de8d02ceb3bfe302c5a39faf01c8d28cd563000604e001f0d9c71eb39d89129ede9f09a5ca8504abf1ef02c4b78d6f96e36c92af20b9e51effa713bca30cf5ef06bee102f9cf01e2c971ad35f91ef51e0ae53b001a038d01bf010400000006000601f3011ac3c6a4e3e30ff5aa9688d50baf9e8fe1cf079e87c49b9b05a78e87adc703e58a85a0c502b4d7ec898902a3868393c330000601c3010184a5d2f1cd06000501bd013ddeaf9bb505001901b80107a4828bdf05000a01b30102b6d683f505000601ae01c5dae0a301bab3cf93019197bac50e003e019f012c0af703001a02f201af010b99024fcad2eeaba90af7289b098601b99b8dd29f61828186c12c8cc6a5ef1abaddb0a908e8f4bae307f8a499e307dcc5e1af02d2e1b3a102c9c1f5e501cba0ebc744000603a301e0a3ed1ee5f98312bd95b509b58ad704b391a502c8d4af70d0a16dc6e520eff71effa713dce10cf5ef06c9cb02fec501e5c371ad36d31ef51d0af73b001901d3010b9701030000168702000b8128a509861adbe9818af51083f29aa0930bb9d1c9cde907a4d6e982fd05abfbb3b5b103e8c5edefa302b6f2a380ff02a590a8a99501bac4c89a9901859ed892db61dae2e3872cb4f2dbc91ad2f883df08f0fdabf507ffc684f507e3ce9c8902d597aca702cbefb48301ccdae7b179000501d00142aff0e71f828fd5128d87bf0c000501d001b794c302b5eedf71b7a767a4f5218e811effa713eee70983e90699bb0381a31f000601d001851ef5260b8106001901d0011686010b8f0203000015d102000b8f28b309861afde6b5c1db1098a3ecf49d0bc899cde5a707adf982fad305b2e1a4a6df03edb399f78d02b9fdd6a8f102a8858fc7bb01bcb1e6fef762d78597e92cedb0f3c71af4ea929108fca3b0db0889dbe7db07edc0bb8702d8c9a2c902cf95bead01cedf94df018592cae94384a6891fa9c8fb12a48ab10187000501f301bce5ed03000501f301c7c967a4f521b88f1effa7148889098fa70699bb03858d17000601f301cb1ef5250b8f06001a01f301d0010200000b010318260307541c07011627010a14000505b0010341011b0e0f0d1e030c090b000d03c2019328b709861b87c18dd1af109e8dbbb0e90bccae9890cb07b0cbf88ac705b4d9e990a303eee4ddb09902baeed2d8ed02a8efd1d08f01bcf5cb9bdb62fac5f0852cfdc2d5eb1afec1cd8d08ffc0c4af088ccfdfaf07f0aa9fab02d9c59fe502d08e8ab901cfa9c6a35e9ec2ed6c000501cd01b4ebcf03000901cd01beb3f902b5eedf72f0e567a4f521c4931effa7148fa50992cb19000501cd019901000601cd01df1ef5250b9306001a01cd01c1010103000703d3010b9528b909861b8caeb9d99910a182a2cf8f0bceb8bda69d07b1f5b2d2c105b5d68bc58503efbdbf8cdf02bba790f0eb02a9a4f2d4b901bd97bdaa8d638ca69c932d85cbc6fd1b83adaacb09818f8e99088e89db9907f1df91bd02da839eb302d0cab0bf01cfcedf855eafb6eb6d000501ef01babcf903000901ef01bf9aff03000501ef0185b367a4f521ca951effa71492f309949d0699bb0386df17000601ef01e91ef5250b9506001a01ef01b901010000441209011827040401181510010502010216000503d1010312022d09163c15090201010c0d000b03c1019928bd09861b968991e8ed10a6ebf18bdb0bd2cd87d1c107b4c8a7e2b505b7ced0aec903f0ef82c5eb02bc988da0e701bddba1c6f163afe6f4af2d95dda9a11b8d84e5c70984aca1ed0890fdd2ed07f4c8f5e102daff9bcf02d1c2fccb01d09990c95ed19ee766000501e201c5dfcd03000901e201c0e98b03000501e201aecf67a4f521d6991effa7149a8f0997c10699bb0387eb17000501e20137fd1ef5240b9907001a01e201ab01000503c101901817010410010328080208040505011000000014000603aa010601df019f28c309861ba4d19680ab10afcaa6e6cd0bd8ebf792b707b8c4d7baa305bac3b7ccef03f2f9a7dbbd02bdc1c7e8e101bec0f7f28763e587f8d92dadf7fcd71b9bc7fe81098997ffab0895abc6ab07f8e7cc9702dcb997b902d2f7eedd01d188daef5f83fae166000501df01d6d3cb03000901df01c39e9d02b5eedf73ecb967a4f521e89f1effa714a4f9099cb70699bb0389bd1f000601df019b1ef5240b9f06001901df01159501010000182f190e02160a1701020a020304010101011219000b03a501a728cb09861bb886c69fd310bb9dc3dfe50be1958be8ff07bdeac1da8b05beb4c19ff703f5dcaecdd502bfa3c0c8d901bfc8c0abcf64ac89a9912dce9bc19f1baef6f3f9098fd2a6d3089b93b5d307febb94df02deb191f102d4e986f501d29dbdf75fc7cad966000501ca01ed98f303000901ca01c6bab503000501ca01bef167a4f52280a71effa714b3b109a2ff0699bb038bd517000601ca01c31ef5240ba706001a01ca01f9010100000107008114ed02000bab28cf09861bc1e19eafa710c187929cb10be5a9d694a307c0bdb6e9ff05c0ad8689bb03f78df286e102c094bcf8d501c08ca4c8b364cfca81ad2ddeada3c31bb8ceaef50992efbaa7089e87ada70881a4f98302dfad8f8d02d5e1d38101d2e7efbb5fe9b2d574000501db01f8bbc703000a01db0188c102000501db01e88d67a4f5228cab1effa714bacd09a6a30699bb038ce117000601db01d71ef5240bab06001a01db01ec010200001f0302160218120605132d0c0f010e14000a01ca010bad28d109861bc6cecab79110c3fbf9bad70be7b3fba9f507c1e6f1b1f905c1a9a8be9d03f7e6d3e3a702c0ccfb90d301c0ae96d6e564e1aaadbb2de6b694d51bbdba8cb30994be8491089fc1a9910882d9eb9502dfeb8ddb02d69df98701d38d889d5ffaa6d33e919ab11ffe8cf110f9879908f0968704c8efc702b5eedf74fcdb67a4f52292ad1effa714be9b09a7f50699bb038da701d8b371ad38e11ef5240bad0aa70a830983038101e701a5694d372321150f0b070503011314e5010101c0002b0101000100
      (by decide) ⟨686, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 169 0xffd0200050601f50100051d01ed0204130501045d471c24270c0a0c050feb020300000fe51800050601cd0100050601c70100050601c10100050601bf0100050601b10100050601a5010005060197020100000f8d020303020301010115171c5d0810041017090d0b01141d00052801fd0100050601ed0100050601e70100051c01e302040501012a04030f01644c0d0a020e050200000ee1020100000edd02011f00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block66 (.nil))
      35 259 0x11e70200050601db0100050601d70100050601cf0100050601c30100052701c102253f130d180d0508080511bf0209051b18131b300e010a01010c0504000011b50201000011a302151619040429040101011821040401073900061e01ff0100051e01f50223012b1d110401110719030b01080201101300053501ed0100053501eb02050119151b0f09290303050d07010e0510e91400053b01c30205011b171915031811070d0701040e0502000010bd1700050601bb0100051f01ab02030401010c51041848460b1213030e0510a914000523019902010000109702081906210f150101012903030113010103011205109502030000108902012600430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block67 (.nil))
      36 293 0x149102010000148b080005018101ff020901181719182d01020612010c0513fd1200054b01f9021a331d02171801090c030c0705010e0513f70213051917010423020401010112061501020d0b01140513f50205000013ed02080203020f0831543a17140203030e0513eb4600051901db026e0802101f190e030631020d06040e0513d90203000013bb1a000506019b0201000013850700050601e90100050601d90100052e01d1022a0614031303030118150c100c0512cf0213011205200908172a070d0c0c0512cd0205000012c32900050601af0100053901a702120618080f311412090316010c0512a502481810070118040d0401010118170102020904010201010101011a05040000129502010000128d0201000011ef02014200450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1319,2,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block68 (.nil))
      35 393 0x19bf020301020217031106120403240c1802100304120519bb0216020e0832260a0b0d020703010a0101100519b902050000199b021601100304031701121b02010e070318020b050202010101180502000017e302260601010218150311011b03181811010403120517e1020606070104190118300e0817030c010401040201140504000017c5021524031809032301300a080303010e0517c30203000017a902010000178301a600050601b502010000168b07000506010501c10115c5021101042d0516020f020402010e0901180d0602010201161a00053301bf0203181701290104012a01060e030104010101120515bd0203000015af021d072e14050f031c030f090d0b010e050200001599021d013006181502011101061403030c030701120515974b00051901fd02030202181b0e730c032e041204010e0514fb1400051b01f10203040101010101520c01124f18481801100514ef1600051901e9026e0e4412021801031a0e010403010e0514e70203000014d50201000014af02012200430101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1319,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 209 0xffd0200050601f50100052101ed020e2614042f0118110a0709010201010110050feb1600051f01e50100051f01cf021f19180d170505010118141408010e050fcd020300000fc71a00050601c10100050601bf0100050601b10100050601a5010005060197020100000f8f0220330c051303011801240c010c050f8d02040205181408141501010f1b04020a0b030212050400000efd3200050601ed0100050601e70100051e01e3020c081c181411020206011c180508020610050200000ee1020100000edd02012100450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1319,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block70 (.nil))
      35 283 0x11e70200050601db0100050601d70100050601cf0100054601c502260c11072b0202012e02120201040e0511c30203000011c102080e06121e2c040c1d050c0f0c0511bf020304020405560c1f3f72110905020e0504000011b50201000011a302660b0403170118181305151b090308020102125b00051e01ff0100051e01f50264140b202d0502191802070206010304101300053501ef0100053501eb02080d02032d1d1816020b0d1302040e0510e91400053901c5021104011a0b0d2d0326130b0201020e0502000010bd1700050601bb0100051d01ab0218170b7b061d0f09090707020c0510a912000521019902010000109702312d140401020b0d15010408060701011005109502030000108902012400430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1319,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block71 (.nil))
      36 345 0x149102010000148b080005018501ff020a090314060b0c012906011817130502100513fd1600054901f90206031703460211071404100302040e0513f702120806121d01230a03110106160b010f100513f50205000013ed0207330301120613020201110304150319100513eb4400051b01db02051a0b05080a250118130502040a0801100513d90203000013bb1c000506019b0201000013870210030513051812110d111f1007020e0513851a00055b01e90100050601d90100053601d1020c0d24081d1601012417050601020e0512cf0201030101011913050a0d7203040c0c21010f120512cd0205000012c33100055401b1020b02010711480c541404430401190e0512af0203000012a70202040b0c0129040101121f02020d01050101120512a50222180e17010b0c0113020101011818020701090203011605040000129502010000128d0201000011ef02015d00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block72 (.nil))
      35 391 0x19bf020604070716020a0e2f0b0e1802080d02100519bb027818110403181107060b040201180206010b01010201160519b902050000199b020407071107130203021678060909170114020201140502000017e3020b08051304010c0a03141506310a07010304120517e10205170d1f04181b020707020501010e0504000017c502113219080d06013a0e010a0517c30203000017a9020100001783019c00050601b502010000168b07000506010501c90115c502150220102b06171b070708010c1000052b01bf021219231a3014010d0e010a0515bd0203000015af022a0e1818450201020403050701030e05020000159b021f19182905020a0b210a02070c051599020401020201150102010401960805161d0f0701120515970205000014ff020102061101120616025c19010217190312020101140514fb7400051901f1020b1b4104011702120710030202020e0514ef1400051d01e9021202081c110718110711071007030f010601120514e70203000014d50201000014af02012600430101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block73 (.cons rankEight1155Head1283component_07Block69 (.cons rankEight1155Head1283component_07Block65 (.nil))))
      14 1203 0x2020217150416021518020113070a010b01121300051c01010202020201151613040202026018260604021204011617000903ba0119b9020004000601db0119869deeb2bd0f83dedbeb8b0ade8ce695d112000c01c90103ca84a2879b06000601c3010292e8faeadd06000601bd017cf5c3bc9305000501b8013aa5e3e0ab05006801b301280aa903001a03bc01b8010ce5024b92d9cb97b70aa927cd098606eab6d8a58505819fc9a3d902a3bcf2e1d701aef1aba1815bcdd3ce9f29d1ebe9b118fdf3f2b708a9fbfbbd07bfcfbcbd07a5b6fdf102bfefe9bf02b792a9fb01bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b56a0005028901bf85bd6aacbf67b8fb5d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6ea133cd1e89210aa92a001a03bc01dc0104000002021702010e0a140217110a15050b070203120000000323070330141c0306060501030129000b03ce010601e0011994e5f2c9fb0f8cbd91c5fd0ae4abd5d6c712000c01ce0103cc8ec79ced06000601c801029488ddf7db06000601c2017dbe93b6b505000501bd013ac7d5eedd05001901b80107a4828bdf05004f01b3012901001b01b3011995010ccd024bbeb1d7ddf10aaf27d3098606eeb387fcf3058494b0c1ff02a4e6ada9d101afd781cc975c82f4d2c929ea86bce7198cb78af108aee7d8fb07c3fdaffb07a9d5d4a702c1a9e5a902b8c79c8d01c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c305d382b302c0befb6aeaa967f58d5dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6ea133eb1e89210aaf019a00190296010cca0103000004161b0202166e07020f03051a190e0000002314011911060318011320090b022600081601171402033c0b01182403040201030e0f000c069c010601d90119e7a8dfcf850fbdfeecc9830b87dacdc6b90784f3ebc48d18000601c10103d7f3c4c29306000601bb01029b928fc1a506000601b5010180d9d8c0cb06000501af013c87dcc0a305006501aa01270ad103001a039501dd010bf3024db5fa9eed8f0ad127f509860594d4f9c38102aca6cec1af01b49795c0e95eb0dac0b72af39dc09919dedec08f08ca9fc08507dcd6e98507c1d8e8d902c9c7cdd702c0c8a2f301c5de958159f0cfaf41f4dcab1dfaefe511fcf6a30994acf104a3ebb302b5eedf6dc8d767a4f51ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951e891f0ad10190001a039501ee010300000103030301010d240e018248010c13000a0385010601d90119f5f0e3e6c30fc6dda2a3f50b8df9bd87af0788f09b9bfb18000601c10103d9fde9d7e506000601bb01029cb1f2cea306000601b5010181a2a8baed06000501af013ca9ceced505006501aa012701001b01aa0117bf010be7024de1d2abb3c90ad727fb09860597c9e0e1a702add08989a901b4fcebebff5ee5fbc4e12b8bb893cf19eda1d8c908cf8b9dc307e184dcc307c5f7bf8f02cb81c9c102c1fd958501c6cddfa75aa3aba94299f58d1e8be3e3128788d508f0968704a6a0c502b5eedf6e86c167a4f5208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad70aa70a830983038101e701a5694d372321150f0b07050301130bdf010301ae00150101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2260 0xddf2af7098613eaa4aab6890981e1fc81a706ce8c8e92830380cba9ab8d01e6e0b2b3bb78efb8f0a536f8bce1cb20fbbe87ad0afebfad8f09f296a88f09daf6a2d703a687b885039ea7b69d4d000501b201738dd58d04001901b2018ca98566acd129aadf09000701b201a2f702001101b201df01001a01b201ff01000507b9010df12b8909861484a188a5a7098dc99b85a906d6e0adb78d0384c38981e301e98ed29ad57a8de1f5cb37c0b892c521a6d4f1c30b8cf1d0c109ff90e5c109e7d2a5f903aab0a1eb03a2c68cd34c000601b901a4b7e303001901b9018de0eb66acd129e0f109000701b901b1d902001101b901f101001a01b901e701010300060f9c010fe102000df72b8f0986148cf5a7cab10991c0fadbff06d9d1e2c3bb0385eafe9ed501e9f3b292b37ac2c4f7ad37d8b6cdc321b58794f50b91d7dca70a83b9cfa709ebf0fcaf03abe8c58d03a3fafee550000601c701d6d8d503001a01c7019e8d66acd129f2f708000701c701b6cf02000f01c701210df703001a01c701e00102000010140513180a220319171003040101011500080388010fdb02000dfb2b930986099490e595e306dbc885f6af0386daf787a101eab6c7b7c77ae5dca39937e8b5ca9721bed3acc10b94f18eeb0a86aa95eb09eedae0d303ace3b1f903a4f3caf14a000501af0174f899a104001a01af01c6f966acd129fefb08000701af01b9f302001101af01fb01001a01af01da010005078801d902000dfd2b9509860995b8dab2d506dcc397cfe9038792f3bbc701ead8928a917af7a7f98f37f0b588c121c3b9b8a70b96bde88d0a87e2b98d09f08fd2e503ada0e8af03a5aff0f701b8dac6977588f9c73dc8ecdd56000501d801e5a902000e0c95018edbaf66acd12a84fd09000701d801bbc502001001d8010dfd02001a01d801d801020000110404011e22171c05240a0101010e000000140203022802310301170205120d07061028000a0eb0010e892ba10986099da899e08106e2a681e8c50389e2ddf5ab01eca1d1f9cd7be0edfcd338a0b1febd21e09dff8b0ba089ffd90a90b48cd909f8ccffd103b091aef303a899d59b01b999dd9f75edbbab3dddf4b553000501ac01eb88bd03000d01ac018fd5f366acd12aa98909000701ac01c5b102001101ac018901001a01ac01c901000601ac01932bab098609a3efe3f0bb06e78ddaa7e7038bfacbfae901edc9c796bf7cb8e8aaa138c8afb68f21f89cba890ba889be830a97cdbd8309ffd5baab03b2c4bf8103aac793b901ba9dada576c19ce93e89e4b71bfe9a9310f7848f5a000d01ac0190bc8166acd12ac79309000701ac01cdcb02001101ac019301001a01ac01bd01010000000e9f2bb7098609abdfa39de706ecf0c4c0c3038ecab6b4cd01ef938785fb7da2aeade538f8acac8b22958180ed0bb1d5d5cf0aa09f90cf0a8892e79703b5b585c503adb0f7dd01bbbba6f977a5decd3ebeb7d359000501a90185b28b03000d01a90191b6c566acd12aeb9f1edb9b12b6dd0bd7b706929f15000501a901b701000601a901200e9f03001a01a901af010100000fa702000ea72bbf098606f0dd8ba6ab0390aaa885e501f099b1d0a37de8dd85bd3998aaa5b322a899b0850bb888bad70aa6809dd70a8de6afdf03b7aadf9d03afa28ff501bca4cdb177e8dfe53ee1c4bb56000501a9018efbb303000d01a90192889d66acd12b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000801a901a701001a01a901a601000501a9019502000eb72bcf098606f8b698f1fb0393ea8ba89501f2a686e4f37ef5bab4ed39d8a6988322ceca8eb50bc4ee84e70ab1c2b7e70a998dc0ef03bb9692cd03b384c0a501bdf79aa178eee2953e92f6f350000501a301a28e8303000d01a30193abcd66acd12bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b000601a3011f0eb703001a01a30194010200000f8502000ec52bdd09860396f1f2969f01f49191a6f97ff0cc8ea73a90a2cca922f094e0ff0bd086f5d50abbccaed50aa2ffdfed03bec48fc703b6aacacf01bfafbdc379e4849f3ecf9cf950000501a401b2eea903000e01a401bac766acd12bddc51edb9b12def90bf6cd069fd314000501a4018b01000801a401c501001901a4010f8402000501a401ff02000ecb2be30986039899e7b39101f4f5f19ed70180a5af90893aa8a187a722fec784b10bd4ed81bb0abff598bb0aa79eb6a303bffcb2e903b7dfbce101bffebaad7a96a5913ee988d74b000501a401ba85a703000d01a40194f7e966acd12befcb1edb9b12e6d70bfbc306a29d02e5b101dae51b000801a401cb01001a01a401fe01000502cc01fb02000ecf2be70986039989e09bdd01f5b986c3eb0180c8c6bbf53ab8a083fb2388939bfd0bd886b3ff0ac2e5deff0aaa889ac703c0f79fd503b8d888ed01c0b38dc97ab7e5dd3efaa5eb4b000501a801bee9fb03000e01a801a0d566acd12bfbcf1edb9b12ebeb0bfee706a3f914000501a801a101000801a801cf01001a01a801fa01000902c601f902000ed12be909860399c1dcd08301f5dad196b50180da9291eb3ac09fc2a5238cf9a7e30bd9d38da10ac49e82a10aabbd8cd903c1b4d68b03b994aef301c0cdb7977ac8c6833f82f4b54b0005019e01c19ca503000e019e01b58b66acd12c81d11edb9b12eeb50c80b906a4e7140005019e01bf010006019e011e0ed103001a019e01f8010200000ef502000ed52bed098601f69de6bbc90180fda9bdd73ad09ebef92396c5bfaf0bdcecbfe50ac78ec8e50aaea6f0fd03c2afc2f703ba8cfaff01c1828ab37aea86cf3f9491c94b000501a201c680f903000e01a201ddf766acd12c8dd51edb9b12f3c90c83dd11000701a201dbfb02000801a201d501001a01a201f401020000010700810ef302000ed72bef098601f6bfb18e9301818ef593cd3ad89dfda3239babcb950bdeb999870ac8c6ec870aafdbe38f03c2ecf9ad03bac9a18501c19cb4817afae6f53f9ce0931bfe9a9311c8b3a308e5eafb03ffdf9502b385f30195f2ad66acd12c93d71edb9b12f6930c85af06929f02e5b101dc9970a933871ed11d0ed70a9b0a830983038101e701a5694d372321150f0b07050301130ef2010201a5003b0101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block75 (.nil))
      31 2432 0x11d502000cdb29f309861ec980f68acb12abe6fa86ad08ab97c38ec3068eccfe828f02e3dd96afc101d5b7f3e9a76fe6b6c9b932e8decff71ebeebfce10a94f9a9cb09939490cb08fdd3b5b30386b1b09902ff9be79101ea9dd08f5b000a01bd01bed5eb03000901bd0188f9fd03000501bd0181e59972d991269ddb1edb9b16f89d0ab6d306929f03a3bb18000b01bd01db01001a01bd01d4010203000801bd01e529fd09861ee187b0c6f512ba9e83c49308b1df8d9efd0693b4d6c1b102e5f584b4ff01d6dfe9869970beb0f7873390dc87c91ed6eab7df0a9cf8e7f5099aadc0f50984dbf08d0388e4c0a70381c9a5af01ebd5f3b156000a01bd01dacbd503000901bd018cf8c303000501bd0182cba773b3af26bbe51edb9b178aa30abeed06929f03a68518000b01bd01e501001a01bd01c10101000001070081000cf92a9109861f9194a5bfc912d78c96bfdf08beeea1bff1069d8487bff502eaa4e0bffb01d9afd3bffd71eea5d2a333e0d6f6ed1f86e7addb0aacf7e4c909a8e0a1c90992ece5c1038dcae0c30386a4a1eb01eec6b9f561000a01bc01bdbda103000901bc0194f5cf03000601bc0197c374e7eb26f7f91edb9b17aeaf0e000701bc01ab9902000b01bc01f901001a01bc019d01000502f5019302000cff2a9709861f9fcbaefdaf12dfe0b5e4e908c2e68196c7069ff5bccca302ebccd5dced01da94b3b7db72a388d48533f8d5b1eb1f9599d18d0ab1ddf0af09ad898baf09978bbbf7038f8383e50387d993fd01efb582a35a000a01b901cdf69703000901b90197a7f903000601b901d4e5759dfd2789ff1edb9b17b9990e000701b901acdf02000a01b9010cff02001a01b9019201000605e101832a9b09861fa99adffbf312e5c39ffdc508c5b5ebd0ab06a1ebdfff9702ecbccec5b901dad7c8dcef72c69ffff13488d4aebf1f9ee5e8d90ab4f7a2f309aff9d1f30999f5a09b038ffdf0d10388d1e08901effedd9756000a01bc01d8f1bb03000901bc0198f402000608c00184fdd175c2892796831edb9b17c0b50f000701bc01ade302000b01bc018301001a01bc018b01010000118902000d852a9d09861fae82b8bb9512e8b4d589f308c6dde0ed9d06a2e6f1d8d102ecf4caf9df01daf993afb972d7ebd5e73490d3ece91fa3cbf4bf0ab6c3fc9509b1b1f595099baa92ad0390bba78703898e868f01f0a3cad160000a05d201deaf8d03000901b60199daa303000501b60185928775d48f279c851edb9b17c4830f000701b601aea502000901b601220d8503001901b601118802000501b601e102000d9d2ab50986138b85d29e9b08d6bcdfc7f506aeacc68a8902f2949feda701de8c938eb174aaf7dcef34f0cdd8e11fdd9582870ac9dcabad09c2d59cad09aca4ec8503969cb48f038ee1ced701f3ddec8954000a01b601e8eaef03000901b601a3a3cb03000601b601878f77acd727e49d1edb9b17efab0e000701b601b4bd02000b01b6019d01001a01b601e00100050ab001db02000da12ab909861390e8bcb6f708d98cca81d906b0a2e9bcfd02f38498d5f301decfa8b3c574ce8f88db3580ccd5b51fe6e199d30accf5ddf109c5c5e2f109af8ed0a9039797a0fb038fda9ae301f4a7c6fd54000a01b301f3aedb03000901b301a4efe703000601b301affb77d0e327f0a11edb9b17f6c70e000701b301b5c102000b01b301a101001a01b301da0100060aaf01a32abb09861393d9f1c3a508dab4bf9ecb06b19dfb96b702f3bc958a9901def0f3868f74dfdaded13588cc93df1febc7a5b90acec2b79309c6fe869309b0c3c2bb0397d4d7b1039096c0e901f4ccb4b750000901b30122f8d0d104000901b301a5d5f503000501b30187c4b177e2e927f6a31edb9b17fa950f000701b301b68302000b01b301a301001a01b301d701000601b301ad2ac5098613a290fb818b08e0fc89af8506b685d3d5d902f5d4838fd701e098e8a38175b7d58c9f35b0c9cbb12083c5e0b70ad6c1f5bd09ce97b6bd09b7cbfd95039a87e7bf0392c3ff8701f684d7d90183f7c4b53dc8ecdd2392fa9f5d000801b20105a9d4bb04000501b20188aabf78bd872894ad1edb9b188c9b0cf5ef06929f03b8cd18000b01b201ad01001a01b201c701000508fb010db92ad1098613b3b9b9cb9f08e8ebc8dcb106bbe8bdeeb502f8a3edc9bb01e1e2a892bd76a19b8fe335e0c6c1ad20a0aaa79b0ae08e8d8909d6e98a8909c089aa81039cf8ae830395ade3ab4c000601cd01cfafbb03001a01cd01a58366acd128b8b908000701cd0183e102001101cd01b901001a01cd01b50101000018030218011818050b050318181304021016000701e10110b302000dbb2ad3098613b6aaeed7cd08ea93bdf9a306bce3cfc7ef02f8dbe9fde101e283f2e58776b2e6e5d935e8c5ffd720a590b3810ae1dae6ab09d8a1adab09c1be9c93039db5e4b90395ea89b150000501e00170e08fe104001901e00189b9b966acd128bebb09000701e00185b302001101e001bb01001a01e001b2010200001a0612091603181601191b030904020201011200000005021617081363270c12020a0c010e2a000a05d5010dc52add098613c4e1f895b308f0db8889dd06c1cba8879102faf3d8839f01e3abe881f9778ae193a73690c3b7a920bd8eedff0ae9daa4d509dfbaddd509c8c6d6ed039fe8f4c7039897c7cf4c000601b501b3f19f03001a01b5019fc766acd128dcc508000701b5018dcd02001101b501c501001a01b501a301010000109902000dcd2ae5098613d0a7ccc6eb08f5fadcfda506c5b7eeecf902fcd3c9d4b701e4b292cca177d18feaff36b0c1b0d120d0a79d970af08d89dd09e59beadd09ce9a9fb503a1dece9f039a88dfe755000501b50171f6f2b704001901b5018af19f66acd128f4cd09000701b501949502001101b501cd01001a01b5019801020000109102000dd32aeb098613d8fbebebf508f9f2bcd3fb06c8a9a3f9a702fdfbbef1a901e596f2c3ff7885f2ece136c8bfebcf20ded9c0c90af4f395c309e9c4d4c309d2b8f5eb03a396f1c1039bbdd1f955000601b201a993a903001a01b201aec166acd12986d308000701b201998b02001101b201d301001a01b2019001020000000dd92af1098613e1d08b90ff08fdea9caad106cb9ad985d502ffa3b48e9b01e5fbd2bbdd78bad5eec336e0bea6cd20ed8be3fb0af9d9a1a909ededbea909d6d7cca103a4cf94e3039cf2c48b01b8dac69772dbb49b3dc8ecdd1bfe9a9310e5a9a508e5eafb03ffdf9502b385f3018bebe366acd12998d91edb9b12b6dd0b9e8106929f02e5b101d6b770a933871ed1210dd90a9b0a830983038101e701a5694d372321150f0b07050301131087010101b5003b0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,1,true⟩],1549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block76 (.nil))
      29 2393 0x12ff02000c8d29a509861d8db4fae79d11bb9fe3a4ab07f882e7a7e505e98acbe1b902d2d6a2b7f701cb9a94d4e16ab8afb2bf30b0f2d1911d83deb0d709d6ca909d08db81b19d08c6c4d1f502f3d5e5df02ecec9ba701df80a3b965aed5f75f000501bb01e4f1fd03000901bb01e9ebdb03000501bb01c8df6d99a724b38d1edb9b15ebbb0e000701bb01a7c702000601bb01c11ed1220c8d06001a01bb01fe0102000001070081000c9129a909861d9784abe5e111c182cdbd8707fad2d1e1c905eb80ef94ad02d3c69ba0c301cbdda9f9f56adbc6deab30c0f1cde51d8daac8a309d9e3c2e108ddf1f7e108c9aeb69902f4d0d2cb02ede4e7b301dfc9fead65d096c33dc8ecdd21f087c16d000901ba01ebb7f702b385f37bf1cb6dbdb324bf911edb9b15f2d716000701ba01a8d302000601ba01d51ed1220c9106001a01ba01f5010005038901e702000c9729af09861da5bbb5a3c711c9d6ece29107fecab1b89f05edf2a4a0db02d4ee90bdb501ccc289f1d36b90a9e08d30d8f088e31d9bdcebd509dec9cec708e29ae1c708cdcd8ccf02f688f5ed02ef99d9c501e0b8c6db6682b75d000607de0180e7e703000901cf01edeaa102b385f37caeed6df3c524d1971edb9b15fdc116000701cf01aaa502000501cf013cf31ed1220c9707001a01cf01e60102000017251701180f08011008120105190e14000b04d7019f29b709861db8da97a0cf11d59cc193c90883ea86abe705f1deeb86c302d6ce828ecd01cdc8b4bbfb6bd6d8b7e530f8ee828b1daef59aed09e4fcb3cf08e7fbeecf08d3a0d59702f7fecfc502f18af1dd01e1cbfcc366c5b8cd5a000501ba019792ef03000901ba01f182d903000501ba0180c56ebbdd24e99f1edb9b168bf90e000701ba01acbd02000601ba019b1ed1220c9f06001a01ba01d30101000012cb02000ca329bb09861dc2a9c89f9311daffabaca50886b9f0e5cb05f3d58eb9b702d7bdfaf79901ce8bc9e18f6bf9efe3d13188ecfedf1db8c1b2b909e895e69308eaecb59308d68ab9bb02f8f9bcb102f283bde901e295d7b766e6f99964000501ba01a2a8b303000901ba01f2cef503000501ba01a9b16edfe924f5a31edb9b1693950e000701ba01adc902000601ba01af1ed1220ca306001a01ba01ca0102000012b902000cab29c309861dd5c8aa9c9b11e6c4ffdddd088bd9c5d99305f7c1d59f9f02d99decc8b101cf91f4abb76cc09ebba931a8eaf8871dcbd9e1d109eec8cb9b08f0cdc29b08dbde828302faef968902f3f4d68101e3a98d9f67a9fab164000501e301b8d3bb03000901e301f5e7ad02b385f37dfb896fa881258dab1edb9b16a1cd16000701e301afe102000601e301d71ed1220cab06001a01e301b8010200000e3f0d1d040318100b01020d05010e0000006f040203131d111f180e0405010513011028000a0c86010caf29c709861ddf97db9adf11eca7e9f6b9088ea9b092f705f9b7f8d29302da8de5b0fd01cfd589d0cb6ce3b5e79531b8e9f4db1dd5a5f99d09f1e1fddf08f3be88df08dec7e6a702fbea82f502f4eda28d01e3f2e89367cbbafd5b000501b801c3e8ff03000901b801f7b3c902b385f37ea3f56fcc8d2599af1edb9b16a8e916000701b801b0ed02000501b8013deb1ed1220caf07001a01b801af01000601b801bd29d509861e80edc6d5cd1280c1ddccfb0897c0e4dd95068095f4c4a902dd95cc9f8701d1c09492d16ddec7c0cf31f0e6a9811df6f0cbe709fcfaeecd08fdc7ffcd08e8ba85a502ff97ffef02f893acb701e5f4e6a956000a01b801eaf4ad03000901b801fcfeab03000501b801b2ef70cab725c3bd1edb9b16c28b0e000701b801b4d702000601b801b11ed1220cbd06001a01b8019101010000000cc129d909861e8abcf7d4911286a4c7e5d7089a90cf96f906828c97f79d02de85c587d301d283a9b7e56e81deecbb3280e5a5d51e80bce3b30a8094a1910980b8c69108eba3e9c9038092ecdb02f98bf8c301e6bec19d5d000901bb0122f689f104000801bb0104fecac702b385f37fdbdb70eec325cfc11edb9b16c9a717000701bc01b5e302000601bc01c51ed1220cc106001901bc0112890101000011fd02000cc729df09861e98f48191f7128ef8e78ae1089e88aeedcf0684fdcd83cb02dfadbaa4c501d2e889afc36eb6c1ee9d3298e3e0d31e8eef86e50a84faacf70984e1aff708efc2bfff0381cb8ffd02fac0ead501e7ad89cb61000a01d00186ea9703000901d00180fcf103000601d00198fd71a4d525e1c71edb9b16d4910e000801d001b501000601d001e31ed1220cc706001a01d001fc0102000014051107052b1205013f04060c12000804cc01f902000cc929e109861e9ddbd9d1991291ea9c978f089fb0a48ac10685f8dedd8502dfe5b6d8eb01d389d4828d6ec88dc49332a0e39efd1e93d592cb0a86c78699098699d39908f0f7b291038288c6b302fafd90db01e7d1f7855a000a01bc018cb4f903000901bc0181e2ff03000601bc01adb371b6db25e7c91edb9b16d7df0e000701bc01b7fb02000501bc013eed1ed1220cc907001a01bc01f801000501bc01f102000ccd29e509861ea7ab8acfdd1297cd86afeb08a2808ec4a50687ef828ff902e0d5afc1b701d3cce9a7a16eeba4efff32b0e29bd11e9da1aa970a89e0b8dd09898a99dd08f3e196b5038383b39f02fbf5dce701e89bd1f95a000a01bc0197cabd03000901bc0183af9b03000501bc0180d69f71dae725f3cd1edb9b16defb0f000701bc01b98702000601bc01811ed1220ccd06001a01bc01f00102000011e502000cd329eb09861eb5e2948dc312a0a1a5d4f508a5f7ee9afb068ae0b79ca702e1fda4dea901d4b1c99eff6fa087f1e132c8e0d6cf1eabd3cdc90a8ec6c4c3098db383c308f7ffeceb0384bbd6c102fdaacef901e98a9aa760000a01d401a8aae303000901d40185e1c503000601d40193c17290f92685d31edb9b16e9e50e000701d401bad902000601d4019f1ed1220cd306001a01d401e401020000020318110b10030112030201301602011016000701c10111e102000cd529ed09861ebac9eccce512a392dae1a308a79fe3b7ed068bdbc8f5e102e2b5a192cf01d4d393f1c96fb1d3c7d732d0e094f91eb0b9d9af0a90939de5098eeba6e508f9b4defd0384f98cf702fde6f4ff01e9af87e10183f7c4b53dc8ecdd23adf5c510e5a9a508e5eafb0586c7d302b385f30181a7f772a2ff268bd51edb9b16edb30cf5ef06929f03bb9f01d6b770a93fa91ed1220cd50a9b0a830983038101e701a5694d372321150f0b070503011311e0010201ba00330101000100
      (by decide) ⟨774, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block77 (.nil))
      27 2160 0x90105131511081a1107170f0a0d000d039801b328cb09861bb4faecc8a310b9b08df8950bdfebc0e88f07bcfecc93db05bde5afa88703f5a3eaf88502beffc486c901bfb2f5d0df64a0e298812dc989dcaf1babec9de9098ecedfa3089a9cfea30886f8c1cb02de89d4e102d7d2eb9901d285e6875fbce8c93dc8ecdd1fe9cdc36e000901bd01c5f8e502b385f374b1e166ed9922a4b31edb9b14c98509aceb06929f038ef91f000501bd0138ff1ed1240bb307001901bd011583020006039201bf28d709861bd1e8ffc3ef10cad8ccc2a90bec9adb9d8b07c4ee8bc18705c3c899c0e302c1cfaec0ad01c0fcb5c09b658aa89bc52df986d2ab1bc8d0e4cd09989af6ef08a2eed1ef088fb5eeb702e0fa9ba502dabccfbd01d3e2f6e360a1aaad60000501d5018b8e8f03000901d501caddb902b385f375aca567d9bd22c8bf1edb9b14ded909b6d706929f03929d1f000601d501bb1ed1230bbf06001a01d501db0101000005041942060f093b0c482d0311000d0dff010bc928e109861be9efba809910d98fd6808f0bf6c286c99d07cbb5d5d1c105c8aff2808502c3e79cc5eb01c2a4aadd8d65e2a2c9932ea18489fd1be0cf9fcb09a09ab59908aa8882990896bea99102e3adabb302dcea8ddb01d59b9a8560f58beb61000501bd01a783f903000901bd01cedbff03000501bd0192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601bd01ed1ed1230bc906001a01bd01bb0100050df9010bcb28e309861beed792bfbb10dc818b8cbd0bf8c9f5d28707ccddcaeeb305c9ab83d9bf02c49f98fa9101c2c5f5afd765f3ee9f892ea983c8a71be5b5abb109a1e78ebb08abc0a5bb0897f39ba302e3eae1e902dda6b3e101d5c087bf6185ec9161000501c001accedb03000901c001cfc28d03000501c001a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c117000501c00139f71ed1230bcb07001a01c001b5010005099301a902000bcf28e709861bf8a6c3bdff10e1e3f5a5990bfcd9d3e3db07cfadb5a89705cba1a78cb302c58f91e2dd01c3898ad4eb669785caf52eb982c4fb1bef81c2fd09a580c0ff08aeb0ebff089adcffc702e4e5ced502de9effed01d689e2b361a7acdd64000501c001b7e49f03000a01c0018ea902000501c001cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601c0018b1ed1230bcf06001a01c001a801000501c001a302000bd128e909861bfd8e9bfda110e4d5aab1c70bfee1c2ecc507d0d5aac58905cc9cb8e5ed02c5c78e978301c3aad5a7b566a8d1a0eb2ec18283a51bf3e7cee309a6cd9aa108afe98fa1089c91f1d902e5a3858b02dedba5f301d6aecfed61b88d8364000501c001bdaf8103000901c001d1f4b702b385f376e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601c001951ed1230bd106001a01c001a201000501c0019702000bd528ed09861c86ddccfbe510eab894caa30c82f1a0fe9907d3a594feed05ce92dc98e102c6b786ffcf01c3edeaccc966cbe8ccd72ed180fff91bfdb3e6af09a9e6cce508b2d9d5e5089efbd5fd02e69df1f702dfd3f1ff01d6f8aae161d9cdcf64000501c001c8c4c503000901c001d3c0d303000501c0018cf7699fff238ad51edb9b1586b309c8dd06929f03989f17000601c001a91ed1230bd506001a01c0019601020000148502000bdb28f309861c9594d6b9cb10f38cb3efad0c8988ee98d707d79cf4d5c305d18491a58f02c7defc9cc101c4d2cac4a76780cbceb92ee8ffbaf71c8be689e109aeccd8cb08b782bfcb08a39aacb302e7d6959902e188e49101d7e6f38f628beec16a000501d601d9a4eb03000901d601d5f2fd02b385f377ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501d6013ac71ed1230bdb07001901d6011484010200001917011514160417190502040d060e150008039701e302000be728ff09861cb282e9b5971184b4f2b9c10c95b888cdd307df8cb482ef05d6e6fbbdeb02caaee6d6a501c69c8ab3e367ea91d1fd2f98fcb0f31ca8cad0c509b898f09708bfd4939708abd7d99f02eac6dbdd02e3f2c8b501d9c483eb62f0b0a53dc8ecdd20fae5b76c000901bd01dad7d102b385f378c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d951f000601bd01831ed1230be706001a01bd01e201020000000bf3298b09861ccef0fcb0e31195ddb183d50ca1e7a382cf07e6fbf3b09b05dcc9e5d6c702ccfed1908901c7e5caa39f68d3d7d5c12fc8f9a6ef1cc5af97a909c1e587e308c8a5e6e308b495868b02edb7a2a102e6dcacd901dba194c763d4f28967000501da019ca68303000901da01dfbca502b385f379bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601da01bf1ed1230bf306001a01da01c10101000014050101011a17010f06120108182a0401021218000701d60113ad02000bfb299309861ce28fdeadeb11a1a385b58d0caa86dfa5f707ec9bc8a3e305e0b6acbcaf02cedec2e1a101c8ebf4edc7699a86ad992fe8f7a0971cd8c7c6c109c897eceb08ce86f3eb08b9e8ced302efacfbf902e8cdc4f101dcb4caaf6497f3a165000501cf01b2d18b03000901cf01e2d4dd02b385f37a90f96bf6f123fcfb1edb9b15cafd16000701cf01a2d102000501cf013be71ed1230bfb07001a01cf01ac0102000044051415020518180e05030101010e14000a01be010c87299f09861cfefdf1a9b711b2cbc3ffa107f48b87d18f05e69996d58b02d1aead9b8501cab5b4dd836a83ccb0dd3098f496931cf5ac8da509d1e484b708d6d8c7b708c2a5fbbf02f29dc2bd02ebb7a99501de91db8b64fcb5853dc8ecdd21d491d710e5a9a508e5eafb04e7b9b102b385f37b8bbd6ce39524a1871edb9b15e0d10cf5ef06929f03a5f501d6b770a93ca31ed1220c870a9b0a830983038101e701a5694d372321150f0b0705030113138d010101b4002f0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block78 (.nil))
      27 2729 0x17e3020004000601e40119e6908fa7ed0fbda3a2e4db0b879998ecc10784ca9bb9b518000601cc0103d7ddddceeb06000601c601029b8584fc8d06000601c0010180d3dface306000501ba013c84f9a5fb05001901b5010509b2010a01b0010509b2014301ab01290add03001a038001e2010bf3024db2b0adf7c70add27f509860594b6b6a1c902ac98debde701b48eebf1f15eacaca9af2af19fe4a119ddc6a2c708c9ece0ed07dca991ed07ca9695c502c9b8b0cf02c3b2879701c5d583c950000604d501f1d6c31df9becd11fc8bfb099ed7fd04a3d28b02c2c6c56dc3cf6bc29720a1dd1edb9b13adeb0cf5ef06b9f902f7b701e1a170a935d11ed11f0add3b001a038001f1010400000006000601da0119f9aef1a4f50fc8e8f796930b8fb8d58fe90789e9f0acfd18000601c20103dabdc785a306000601bc01029cd891839506000601b6010181b3d998db06000501b0013cb1dce9b305006601ab012701001b01ab0117bb010be7024dec8cd3eedf0ae527fd09860598a2fd87b102adf8d08eff01b59596bc995ef2db81872b919dddc919f0ded1df08d09fc5f507e28a9ef507cfe9de8d02cbae8aa702c5a39faf01c6e8b9b151000501d50142a2e8bb1e8fe9d51289bfb309a5ca8504a6eac302c4b78d6e95a76c92af20b9e51edb9b13bca30cf5ef06bee102f9cf01e2c970a935f91ed11f0ae53c001a02fa01dd010300000006000601da011aa4d48ddea70fe2e5d585b10ba1ffbcdfa30795d18fb0ff05a0f79cacbb03e0d5949fe124000601b60102a0b38c938706000601b00101838bcbabc906000501aa013d96bce19105006601a501270af703001a03e201e9010bbf024eedfca99af50af7288f098602b1f0afe5d501b7c3b6a3b360918486ad2bd9998ec31a9bf5bbf508ded1e9a707ef84dca707dcc5e1af02cfd6f48d02c9c1f5e501c9b492bb4a000502a10141f3cae11ec28ac711fccec90c000502bd01ae81c102b385f36fcd8d66acd120eff71edb9b13dce108fbcf06929f02fec51f000502bd0136d31ed11e0af707001a03e801b4010300000617011c1615050a091c010d010503031000000022080d030f06035a361602030c030601102a000a0fc4010602a7011abcdac89ad10ff19cdec3970baca6e88bb5079c98d9c1b905a5def4ebdd03e48cf883e702b4889deb9302a2bafb9bf101b8ebabc0a5018483c3d2bf3c000501eb013dceb995b705001901e601079bc4def305000a01e10102b3ec9fd105000501dc0101c78fd2b501b8dac6970190f281e7018e9dbaef0183f7c4b55c9a81935ac1a5bb53faceb943cee79f42aff0e73dc8ecdd30a680cd2fb4bea539003501ab01340b8103001a02fd01bf010202020203092a020402040a06010f0a0204010114054fb68fd8cff30b812899098660e8feb3fb2c8196c6951ab3f3f6f308e6d1a7d107f69e8cd107e3ce9c8902d28a849b02cbefb48301caecb5dd5c9a81933dc8ecdd1ede80b15d000901d201b2808702b385f370b39b66acd1218e811edb9b13eee70983e906929f0381a31f000601d201851ed11c0b8106001901d2010b9f01030000168702000b8f28a709861adeb0b3d5bf1085b6d299d90bbaddf1c99b07a5b08e8bd705acbcf0ddf303e8f4d0c38902b79084d99d02a5acb0a89f01bad6b682ab0185abb8efb161e4908db52cb992fabb1ad5bec9bd08f1ea98bf0880a883bf07edc0bb8702d5b8819502cf95bead01cceeb3f35d8fa39d7d000501d201858bdf03000901d201b7cae903000501d201c29566acd121b88f1edb9b148889098fa706929f03858d17000601d201cb1ed1260b8f06001901d20116860102000015f702000b9328ab09861ae7ffe4d483108b99bcb2b50bbeedcfdaef07a7fff8c5bb05aeb39490e703eaa4c59ea502b7fffdc1e902a695f6abe301bb99cba7bf0185dbb5e5ad6287a7b9a12cc991f78f1adf8ae18908f583cb83088398ca8307f0aa9fab02d6b2ee8102d08e8ab901cdb88ee75db0e3e97d000501e50190a1a303000a01e501978502000501e501eb8166acd121c4931edb9b148fa50992cb11000501e5019901000601e501df1ed1260b9306001a01e501f60102000001040515031d0f582004172d04010e14000509010107008104000608ca019528ad09861aece7bd93a5108e8af1bee30bc0f5bee3d907a9a7ede2ad05afaea5eaa103eafcbfcbf302b8b7f9f68f02a6cad9adc501bbbb95fa896298f38f972cd191b5b91ae3f0ecef08f6d0a4a50884d0eda507f1df91bd02d6f0a4b702d0cab0bf01cddcfca15dc1c48f6c000501cc0195ec8503000901cc01b9fd9302b385f371ffb766acd121ca951edb9b1492f309949d06929f0386df1f000601cc01e91ed1250b9506001a01cc01ef010005039501e102000b9928b109861af6b6ee91e91093eddbd7bf0bc5859cf5ad07abf7d89c9105b1a4c99d9503ecacb4a78f02b9a7f2dedb02a7b49fb18901bbfeab9f9d62bc8abb832ce190b28d1aedbd84bb08f9e9d6e90887c1b3e907f4c8f5e102d7eb91a302d1c2fccb01cea6d7955de384db70000501c901a181c903000901c901bbc9af03000501c901a8a366acd121d6991edb9b149a8f0997c106929f0387eb17000501c90137fd1ed1250b9907001a01c901e001020000000b9f28b709861b84edf7cfcf109cc1fafcc90bcb9cea8feb07afefb7f2e705b495fea9c303eeb4a3aff902bacfe7fbcd02a8d2c8b6af01bce38b96fb62f0edbce52cf98eed8b1afbefa7ed08fecfe2cf088bea9dcf07f8e7cc9702d9a3b4c502d2f7eedd01cf959fc35e95a5cd73000501c601b1e1ef03000901c601bdfbd902b385f372e5c566acd121e89f1edb9b14a4f9099cb706929f0389bd1f000601c6019b1ed1250b9f06001a01c601c90101000015ad02000ba728bf09861b988cd9ccd710a887cfae810bd3bca6b39307b58f8ce6af05b882c58fab03f1948ce6b102bcafd9cce501bde9b5e1a363b79c94bd2d998ce6b31b8f87d785098582c7d70891cbaad707febb94df02db998e9d02d4e986f501d0a8d5ab5ed8a6e570000501de01c88cf703000901de01c1949103000501de01b79d66acd12280a71edb9b14b3b109a2ff06929f038bd517000601de01c31ed1240ba706001a01de01ac010200001f02021918180e0501011b1a1401010115000801f201159f02000bab28c309861ba1dc8acb9b10adeab9c6dd0bd7cc84c4e707b7def7a09305b9f8e8c29f03f2c481c1cd02bd9fd2b5b101beaccb86b763dab3c0a92da98be3871b98d3eed109889bfa9b0894bbf19b0881a4f98302dc93fb8902d5e1d38101d0f2b09f5ef9e7b16b0005028b01d3a2bb030009028b01c2e0ad030005028b01e08966acd1228cab1edb9b14bacd09a6a306929f038ce1170006028b01d71ed1240bab06001a028b019e010200000511071315171a010130050809010101100000000a04010103140319157a190e19070102102a00071a0110050103010e04061818181815030c0704021213000a01ca010bad28c509861ba6c3e38abd10b0dbeed38b0bd9d3f3cdd107b986ecbd8505baf3fa9bd903f39bfbef9b02bdd7cee9d701bece95d98163ebff969f2db18ba1b11b9db9fab70989e8d3bd0895f494bd0882d9eb9502dcd1b1bf02d69df98701d1979dd95f8ac7d73dc8ecdd1fd8ed9d10e5a9a508e5eafb04c3c6bb02b385f373f4bf66b7872292ad1edb9b14be9b09a7f506929f038da701d6b770a938e11ed1240bad0a9b0a830983038101e701a5694d372321150f0b07050301131597010101c0002d0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0x109302000506018b0201000010830700050601eb0100053c01e3021c01040219142c060119170117020e050fe11400051d01dd0213210414181005031804130103010d05020112050fdb020300000fdb1e00052201cb021502051804040c032a040101010e220d0702010214050200000fbf1d00050601b10100050601a9010005060197010005060187020100000f810700050601fd0100052501fb021d0204010414171504150201181305090802010514050ef9020300000ef7020100000ef50220100413020321080402161713020501010112050ef302033f00430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block80 (.nil))
      35 241 0x11ff0200052101fb021401031130080f020304161307031501100511f91600052701f30100050601e70100052101e302130104183f02022b0503050907040101100511e11600052101d70100053801c5020307173110030203140411070c050701100511c31600051701a102061c301503110104022f01010c05119f02030000119518000506018f02010000118b0700050601e30100050601dd0100050601d90100050601cb0100050601b90201000010b5022201010f050418100711051b06120316100510b30203000010a702170301050f0518141506010e071d0b0704011205020000109b02013e00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block81 (.nil))
      36 217 0x14b90200050601ad0100050601a701000506019b0201000014890700051f01e7021e04023f1a0203022c040c0105070e0513e31400051d01c50201000013b10222042466100916011d09020b0c0513ad1800051701910204022e1516040318110916010c05138f0203000013831800051d01f9020e08161b012306181f0414010c0512f71200051b01e90100051b01d7020118111b1c11041d0d0a0a0512d50203000012cd1600050601bb0100051e01b302031d02182801070b090407110d0704011005020000129502010000128d02012100450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1307,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block82 (.nil))
      36 279 0x19e50213040102150307230617012d02011801100519e30203000018a50201000018852300050601e70201000017c10700050601ef0201000016c502212907032d030e09011505060501040303011205020000168b2100050601fb0100051f01f3021a33020518111e12090c030205010e0515f11400052d01e50100050601cf0100050601b10201000015a30205030210080f350301300c01010306021005159f02030000159b020306120601180e52260a13050c0c020d0901120515990216041713060f020235020b020203030210050400001587022e021812060e0a160611030210050101100515850203000014df0201000014bf0224102018040d0304181a0a0304040101100514bd0203018900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1307,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 210 0x109302000506018b0201000010830700050601eb0100053801e30213045c0203010127070111090c050fe11200051b01dd02161c04142b0401120604130a0706010210050fdb020300000fdb1c00051c01cb020c0805320548040f040a020308030e050200000fbf1700050601b10100050601a9010005060197010005060187020100000f810700050601fd0100052101fb02110b0b0519032904020118180d04060210050ef9020300000ef7020100000ef502060e0704180c0b492f01180c0c17010110050ef302033900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1307,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block84 (.nil))
      35 258 0x11ff0200052101fb020b01061417012d18031007040e010601100511f91600052701f30100050601e70100052101e3021208040119301813100c010308050702100511e11600052301d70100053c01c5020204020102011918186a020a161005071801120511c31800051901a1020d11080b012709153e05060101010e05119f0203000011951a000506018f02010000118b0700050601e30100050601dd0100051b01db020125255c2722010e08050a0510d91000052701cb0100050601b90201000010b5021d023001100c080504020b020c180316100510b30203000010a7020213063a0e184818281c0706070502021005020000109b02013c00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1307,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block85 (.nil))
      36 256 0x14b90200050601ad0100050601a701000506019b0201000014890700052701e702150201181701180d04020202011811030301090d0201160513e31c00051d01c50201000013b102050112110c0c090103153c100c0513ad1800051901910205142f010a1c0703140319020a0d0e05138f0203000013831a00051f01f9020811080f0c011818111f0c0a01020e0512f71400052501eb0100053a01d7022e021814041104030b0604031818020806020601140512d51a00051501cf022e0227080c25150102010a0512cd0203000012bb1600052001b3024206181107181205011816020207080106011205020000129502010000128d02012300450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1307,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block86 (.nil))
      36 297 0x19e502018224022d0201120301021802040407050102120519e30203000018a50201000018852600050601e70201000017c10700050601ef0201000016c5022b0419010118110601161a0202050e021005020000168b1f00050601fb0100053501f50201822105161802180a0e0a09020f00054001f3020d05060b0c022e0218151b020e010107100515f10205000015e51c00050601cf0100050601b10201000015a3026a0e2906070e04111e01210c03010e05159f02030000159d200005010102071442040118573222160110051599020a040c0c18220e160f0a010207070504100504000015870202130607101713071817030808030103100515850203000014df0201000014bf0212091805160d24013002100201010102100514bd02036000450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_07Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_07Block79 (.cons rankEight1155Head1283component_07Block83 (.cons rankEight1155Head1283component_07Block87 (.nil))))
      13 1480 0x1a9902020125040502018d0311041b09010f12001425011a97021e15010e090311070501080307010e051a93020300001a8b02011d0008210168060202010102020e0a130202010e0702011830021302021819000a0ff9010601d60118e4a0b9fbd70eefad8997810acfc4e1fe9312000c01c40103c596f5ffb106000601be01028ff493ccb706000601b8017bcc88f49905006d01b301270aa703001a03b70191010d9d024aace1adf3850aa727bf098606e194beadaf04fab9d8b2ab02a0b1bfb9e501ad848cbca35ad1b199bd2999add1b318dc81e485089ed5f6d707b5b9d9d707a4828bdf02bcbdf39d02b6d683f501bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf6a0005028401bbd4d7699c9d67a4f55cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b36ea133c31e89210aa72a001a03b70188010300001a85020009000602860118e98892baf90ef29ebea3af0ad1ccd186fd12000c01f40103c5eef0acff06000601ee010290a8f6ce9906000601e8017be487af9705000501e30139e1f2afcf05001901de010506e1010a01d9010506e1010501d40101bad7e5fd01b8dac6970187ebdaff0185acb6c70183f7c4b556b8f48b54eddcf353faceb925003c01b3013101001b01b3011a84010d83024abb98b7b0eb0aa927c1098606e2bcb3caa104fbb4ea8be502a0e9bbee8b01ada5d78eed5ae2fcefb329a1ad8fdd18e0e7efeb08a0a2cff907b6f1fcf907a5b6fdf102bcfba9d302b792a9fb01be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf098797916b000501f701bc91f969b0d367b8fb5d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd6ea133cd1e89210aa92a001901f7010d82010400000d030130021815030e06042a010302011017000509a401010700810000000019df02000c000601db0118f7bf9bf8df0efaf2ddc8b90ad7e49ea1bb12000c01c90103c7f6dfb5e906000601c3010291c79fd3bf06000601bd017cac82e09105000501b8013a83bd829905006801b3012801001b01b30119de010cf9024ae6bdd3ea9d0aaf27c7098606e6b493a0f704fea69f989302a291b18afd01ae8ab786cb5b97dff19529b9abcadb18ef9a939d08a588dbdf07bb9ae6df07a9d5d4a702beb3ccf502b8c79c8d01bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb98705ccb8b702bdc9df69edf567f58d5dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1e89210aaf019a001a038f01ef01040000189f020009000601e70119c9a1fcaca10fabfae49ac70afae9feb7c506fcdadc8c8918000601cf0103d3cdffbd9706000601c9010298c8b2f1c106000601c3017fc3e8caef05000501be013bc1e480e705001901b901079bc4def305000a01b40102b3ec9fd105000501af0101c0abaec505003d01aa012a01001b01aa01189e010c91024cdbe5f584e30ad127e90986058ed3cc88ed02a9c8f4848301b2c5ac82b55dc2e6a5eb2ac1a2eea519c0e1dbe308c0a0c9a107d3d7bea107c1d8e8d902c6c7ea8b02c0c8a2f301c3f7f2ed5987fa8341a7fbcf1dd7fe8111e7fee761000501d4019eedb702b385f36cc98b66acd11ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed11f0ad12b001901d4010c8f010400000007000601d90119d7d985ea870fb4cf83bfd10b8181cbd2830780d2bbe2df18000601c10103d5d5eec68106000601bb010299e6dbf6e706000601b50101808be3fbe906000501af013be3aed3b105006501aa012701001b01aa0117ff010c87024d878b91be950ad727ef09860591c581959b02aaf0e9a0f501b3aa8bfa935df7c9a7cd2ad9a1a9a319cf93ff9508c586d58707d880a88707c5f7bf8f02c8808dad02c1fd958501c4e6bb9b59ba9af541cce9891de8dea711f285b108e5eafb04a19fe102b385f36d86ad66acd1208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed11f0ad70a9b0a830983038101e701a5694d372321150f0b07050301130bff010301ae00170101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_07Block89 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankEight1155Head1283component_07Block88 (.cons rankEight1155Head1283component_07Block74 (.cons (rankEight1155Head1283component_07Block60 hcut04) (.cons rankEight1155Head1283component_07Block59 (.cons rankEight1155Head1283component_07Block55 (.cons rankEight1155Head1283component_07Block51 (.nil))))))))))
      24 956 0x1204021404152e051403011a0b08020210000000380102012f1403011401041803060302010a1227000a06bd010601e0011999d78182950f8fb49a9af30ae6b7c9ca8912000c01ce0103cce7edee8306000601c8010294bea8a8b506000601c2017dd6c0efbb05000501bd013ad384d69305001901b8010506c0014f01b3012901001b01b3011989010cc7024bcd858386bf0aaf27d5098606efddc68c9d058591b3b3d102a59f97aedf01aff98e82b95c94e2e2e729f295cfe91991a6c9bf08b0b7c39507c5b8bc9507a9d5d4a702c1e8948702b8c79c8d01c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd05d48edd02c0fd956aff8767f58d5dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6ea133eb1e89210aaf019a001901d7010cc40103000017d302000a000601d90119eca9f094eb0fc0ffc3a68d0b89edb088f70786a2d8e2e318000601c10103d8cf9082fd06000601bb01029bc989cecb06000601b5010180f2d5e9c506000501af013c93b0caed05006501aa01270ad103001a03ed01d2010bf3024dc4fdd0bec10ad127f709860595d596b7af02ace0f2f6a101b4ba91e0c75ec3839a992afbc7a39719e3ddfbc108cbf4d3eb07de96daeb07c1d8e8d902ca87c8f902c0c8a2f301c684c5af5a8288a14281c1e51e80d88b1280b4ed0994acf104a4d5dd02b6aaf16dddf967b8fb1ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951e891f0ad10190001a03ed01e9010400000e19182a19051a070307010101030e14000516010401010121080716026e0640020604011011000c03c6010602980119faf4de90cd0fc9dfd289fb0b908dbad0a1078a9feb909518000602800103dad9e8f08b06000601fa01029ce98bdced06000601f4010181bbb3f08306000501ee013cb5a9a39b05001901e90107a5b6fdf105000a01e40102b792a9fb05000501df0101c197f38301bad7e5fd018e89f68b0189fee4b90185acb6c75ab4ee8757e7fa8d54eddcf342a6e1e340b2d1813e9da1ff2fadfcd92dffcc932cb9bced3d003501aa013501001b01aa0117b5010bdb024df0de9ab1e70ad727fd09860598cac683a902ae8aceb08701b59ffbe9d15ef8aec9cf2b93e6d08119f2a3fce708d0e1a9cd07e2c5bacd07c5f7bf8f02cbc1e8ef02c1fd958501c6f4a5a95ab4ee8742a6e1e31e91cfad128ac99b0999c2b704a78bab02b6aaf16e9bef67b8fb208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31e891f0ad70aa90a830983038101e701a5694d372321150f0b07050301130bda010301ae00250101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1283component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1283component_07Block89 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false),(1297,1,false)] 1299 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] 1375 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] 1293 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1283component_07_closed hcut01 hcut02 hcut03 hcut04)
