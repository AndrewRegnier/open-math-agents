import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2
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
  private theorem rankEight1155Head1297component_05Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2433 0xfc502000d852aed098613fdd1c8fd87098ac7fea1c906d4c5edd4ad0383c2d4e0c301e8c1ccb9f579e5b49eab37ae8c8de5219bd488a30b899c82e109ee87a4f309a899abff03a4d7e1d1038db38ed501fcb4d49772dde0b959000501b30190a49f03000901b301bba99503000501b3018beed175d48f279c8520a1dd17c4830f000701b301c8af02000501b30141992097210d8507001a01b301c401000602ec019d2b85098614a2b59bda8f099ba3e9d7c106e0e7899e8503898bf8c7eb01ebedc8ab8d7bc5cabb933893fef7fd21d8e5e1cb0b9dcccb990a809aa19b09b9abddc703aade8b8903938ec9ed028085a09f50000a02ec01d2e3e703000901b901c5b0ad03000501b9018df08977acd727e49d20a1dd17efab0f000701b901cef702000501b90142912097210d9d07001a01b901a301000809d4010f9f02000da12b89098614a8c5e9befb099e88bbcb9506e2eccdeaa9038a82e9998701ecb4f2a8d17beaf8eacf38a4fcdf8121e2fe85e70ba0ffaccd0a839db5f709bc99bb9303abdf91fd039488beb10280d2d7cb74d490c559000501b301ddeeb303000901b3019fd8f503000601b3019afd77d0e327f0a120a1dd17f6c70e000701b301b5c102000b01b301a101001a01b3019e01000602e901a32b8b098614abce90b1b1099fbae4c4ff06e3efb090bb038abea1c1d501ecd8c7a7b37bfdd082ad38adbbd2c321e88a97f50ba2d8dda70a84df80a509bdd0a9f903ac9fd5b70394c5b8d30280f9b3a150000a01b601e3b3d903000901b601a0be9f03000501b6018eb0b777e2e927f6a320a1dd17fa950f000701b601b68302000b01b601a301001a01b6019b010100000f8f02000dad2b95098614baf7d2edbf09a6b6b1a69106e8fd9bcf95038ce7bb8cdb01ee8af0a19d7cdb83f98338d7f6948d2281c6f2bb0bab97d0e90a8ca6f48b09c4e2d3f703aee2a6d90396f69bfd0282bafdcf5a000501ad01050ad601ff8e9703000901ad01a4b8f103000501ad018f9bd978bd872894ad20a1dd188c9b0f000701ad01b8cd02000901ad01210dad03001901ad010f8e020006048901b92ba1098609aee4a7818d06ef8de9b481038fcc8d80af01efe0ee99e97dcb8f87b7398aefc99922a08fdf8f0bb5aff5850a95b0b29f09cdabecdb03b1e5bbb50399e3f9c90284a3a3d34a000a01b001a0adfb03000a01b00198ed02000601b0019cb579a9ab28b8b920a1dd18a1ef0e000701b001bbd902000b01b001b901001a01b001ff01000506d801fd02000dbb2ba3098609b096cffaf706f090cbda93039087c5a8fd01f084c398cb7ddde69f953993aebcdb22a59bf19d0bb789a5df0a96f1fccd09cee2dbc103b2a5feef039aa0f3eb0284c9ffa9018c8df28141b1938925a5f35a000907f90105a9fe9704000501af0190b1ef79bbb128bebb20a1dd18a5bd0f000701ac01bc9b02000901ac01200dbb03001a01ac01fc01000506cf01f102000dc52bad098609b7929cdc8906f59eb798ed0392b0def48301f1b6ec92b57ebb9a95eb39bde8fea522bed8cbe30bbfc899a10a9eb9f0b309d5f585bf03b4e8d091039cd1d79501f7cacdf37790f2f952000501a901af9db503001201a9019d915bb7b328dcc518b7c30b000701a901bee502000b01a901c501001a01a901f001000602d901cd2bb5098609bcdbc0c3b106f9a9c0b1b503949ec096bb01f2c5c08dbd7f85f6f4e339dfe4ccad22d389949b0bc6addc890aa4c099eb09dbd0c0d703b6eaddf9039ec5c09d01f8dcf3ab77d7a5a14e000501b001c490bd03001101b00191f2f95bb7b328f4cd18c5fb0c000701b001c0ed02000b01b001cd01001a01b001e701010000010700810ee102000dd32bbb098609c0f2bbb0ef06fcb1e7a3eb0395d0e990a501f3b0bf89e37fbdfcbbfd39f9a1a6f322e2adcac50bcbb9ee970aa984f8f509dff58d8903b8aca8a7039ffcaf8301f9cacfb5788c8aff5c000501a301d3e6e303001201a301b3a75bb7b32986d318d0e50b000701a301c2b302000901a3011f0dd303001a01a301e00100050993010dd92bc1098606ffba8e96a1039783928a8f01f49bbe86897ff68283973a92de81b922f1d280ef0bd0c680a50aadc9d7ff09e499d9bb03b9edf2d503a1b39de901fab8abbf78c0f0dd49000501a701e3bd8903001101a70192f3d55bb7b32998d918dbcf0c000701a701c3f902000b01a701d901001a01a701d901000506d201d302000ddf2bc709860782c2b588d70398b5bb83f901f586bd82af0180ae87cab13aac9adbff2380f6b7990bd5d292b30ab28eb78909e8bea5ed03bbafbd8303a2ea8ccf01fba687c978f5d6bb41b1938923f393af55001101a70193b4835bb7b329aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701d2010200000ebf02000df12bd90986078bdba9dff9039cccb5f1b701f7c7b9f7a10181d6989fff3af8d0ebd123aee3da970be4f6c8dd0abfdcd4a709f5ac8b8303bff49c8d03a78ed98101fdef9be77a9487d553000501c801a296a103001101c80194f58d5bb7b329e0f11986f70c000701c801ca9102000901c8011e0df103001a01c801be01020000193621020101141b0102060e07010e0000001d04031642080e0a1c10010101020e26000a04ff010df72bdf0986039dfedeeba101f8b2b8f3c701828e9de7993b928dc69723be8890c10bea82daeb0ac4a1b3b109f9d0d7b503c1b5e6bb03a8c5c7e701fedcf7f17ac8edb3440005019e01b1ecc7030012019e01b5bb5bb7b329f2f71991e10b0007019e01cbd702000b019e01f701001a019e01b7010006019e01fb2be30986039ef5cfbcbd01f8f9e2f18b0182b3cc96d53ba38bad9b23c8a0b4dd0bedb5bc9f0ac7a4c88d09fcbeb58103c2b6edaf03a9bfbcab01ffa68acd7aec86c7430005019e01bca68b030012019e01e0af5bb7b329fefb1998fd0b0007019e01ccdb02000b019e01fb01001a019e01b301010000000dfd2be50986039fb187e58b01f99db7efed0182c6a3aeb33babcaa0dd23cdacc6eb0bef8eecf90ac8e692bb09fdf5a3e703c2f7b0e903a9fcb6cd01ffcad3fb7afdd3914a0005019b01c1c2ed030011019b0195f5e95bb7b32a84fd199ccb0d87f506b9f903cd9d15000a019e010dfd02001a019e01b1010100000ea502000e892bf1098601faf3b5e8b90183b6aebce73bdec3d5e923ebf5b3bf0bf9a791950ad1efd0cf0a86bebccb03c5fac5c503acea94990281a68c8f7be79ecd41b1938924e0efb911eabfb109abcbef049fb9e102c689870196f6c56cd8ad2aa98920a1dd13adeb0bc5b106b9f902f7b701e1a175ff35d120971d0e890add0a910983038101e701a5694d372321150f0b07050301130ea4010201a1003d0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block0 (.nil))
      33 2637 0xc9f2a8709861fa29bbaa7f312e1aa89b1c508c3c1d5dcab06a0b8d8bb9702ebeb9cc9b901daa6ddf8ef72acd5e3f133fd848abf1f97e8ecd90ab2cdcef309a0f6d4c908dfab99ad038afcf1c302f58eb38f01ecfe90f56bdc9efb5c000501b801f48aa903000901b80190cacf03000601b801a8c36ebbdd24e99f20a1dd168bf90e000701b801acbd02000601b8019b2097220c9f06001a01b801eb01000601b801a32a8b09861facb791a5a712e7bad796b108c6a6a7cfff06a2be9d87bb02ece28d9ad501daee87f6b372d28493ad348e81f1c31fa28190f50ab680b0a709a3f9e9a508e298f6f9038bfdf8b702f688a7d301edcbc8a16bffb88f41b1938923ffe88562000901b80192a19303000501b80183d3b76edfe924f5a320a1dd1693950f000701b801adc902000601b801af2097220ca306001a01b801e301000601b801ab2a9309861fc0eebfa08f12f3dbf2e08908cbefcbb7a706a6c9a6a08302eecfeebd8d01dbfcdbf1bb739ce0f2a534affdbfcb1fb6b1d9ad0abce5f38f09aa8092dd08e7f4b291038e80869f02f7fc90db01eee6b6f96cc5eab75a000501b80197a3bd03000901b80195ce9b03000601b801a99f6fa881258dab20a1dd16a1cd0e000701b801afe102000601b801d72097220cab06001a01b801d501000601b801af2a9709861fcb8a969dc312f9ecc0c4f508ced49daafb06a8ceeaeca702efc6df8ea901dcc485eeff73c28fa1e134c0fba6cf1fc0c9fdc90ac098d4c309ad83a7b908eae28fdd038f818d9302f8f6859f01efb3eea56ce983cb5a000501b801a3819903000901b80197a4df03000501b80184d4936fcc8d2599af20a1dd16a8e90f000701b801b0ed02000501b8013deb2097220caf07001a01b801cd0100060be001bd2aa509861feeeb86d4b9138fa6d0e5ef08d8b4bbffe106afe29af7a502f2e6e9aacb01debdd8e6ad74c4f1c7f334fcb3cf9d1fe49efcab0acc8aa9b909b7ceaffb08f4e297a70392c4e5a902fca0dd8d01f1c2efff6de49bd15a000501bb01cc899b03000901bb019d93cd03000501bb0185eaa970cab725c3bd20a1dd16c28b0f000701bb01b4d702000601bb01b12097220cbd06001a01bb01b50101000010af02000cc12aa909861ff986ddd1ed1395b79ecadb08db998df3b506b1e7dfc3c902f3ddd9fbe701df8582e3f174ea9ff7af358db1b6a11feeb7a0c70acfbd8aed09bad1c4d708f7cff4f30393c5ec9d02fd9ad1d101f290a7ab6e87b4e564000501bb01d7e6f703000901bb019eea9103000601bb01959d70eec325cfc120a1dd16c9a70e000701bb01b5e302000601bb01c52097220cc106001a01bb01ae010005038b01a502000cc72aaf09862088b0a08dfb139ed093a1fd08dfb088e0f306b4f086b5ff02f59082f5d101dff081e09775a2a5bec935a6ee90e71ffddbd6f10ad4c99cfb09bf96a3e108fbf4c1a5039587b6cb02fed1c0b701f384baad6ebc9ac35e000501d001e9b3c103000901d001a1abf703000601d001d5cb71a4d525e1c720a1dd16d4910e000801d001b501000601d001e32097220cc706001a01d001a4010200001207040b04221602133504150c1200070aaa0110a102000cc92ab10986208dbe8bccd513a1d8ba94b308e0e2b1dadd06b5f2e8dc9102f5cbbb9e9f01e093d6def975b4fcd6a735afad84a92082e7e8ff0ad6a2cdd509c0d7ee8f08fdabb08b0395c7fa8502ff8ebad901f3ab96835b000a01bc01efa2af03000901bc01a2979903000501bc0186eb8571b6db25e7c920a1dd16d7df0f000701bc01b7fb02000501bc013eed2097220cc907001a01bc01a001000501bc019b02000ccd2ab509862097d9e2ca8913a7e987f99f08e3c783ceb106b7f8ada8b502f6c2abefbb01e0db80dcbd75daab85e335c0aaebad208d808d9b0ad9d5af8909c3db82eb0980998dd70396c980f9038088af9d01f3f8cdaf5a000501bc01050a9901fb808b03000901bc01a3eddd03000601bc0195f971dae725f3cd20a1dd16defb0e000701bc01b98702000601bc01812097220ccd06001a01bc019a01020000109102000cd32abb098620a783a5869713b181fcd0c108e7ddfebbef06bb80d49aeb02f7f4d4e9a501e1c5ffd8e37692b0ccfd35d9e7c5f3209ca4c3c50adee1c19709c89fe1f50984bdda8903988acba70381bf9e8301f4ece0b160000a01b3018cccd503000901b301a6afc303000601b301d6a77290f92685d320a1dd16e9e50e000701b301bad902000601b3019f2097220cd306001a01b3019001020000000cd52abd098613b48aa3c2f708e990a7b5d906bc83b6c0fd02f8b08d91f301e1e9d4d7c576a587e4db35e2a6b9b520a1b0d5d30ae0baf1f109c9e1aca30985f4c8ef0398cb8ee10381fc98a501f593bc8757000a01b70192bbc303000901b701a79ae503000501b70187ebe172a2ff268bd520a1dd16edb30f000701b701bb9f02000601b701a92097210cd506001a01b7018d010005049d01070081000cdb2ac3098613bda3989a9908eda7a2a39706bf8bddb3b302f9e2b68bdd01e2d4d3d3eb76dd8dabf535fbe393fb20b0d58bfd0ae5c783ff09cea68bad098a9995a1039a8cd98f0383b3878b01f687cf8955000a01b301a4888d03000901b301a9dccb03000501b30188ac8f72d991269ddb20a1dd16f89d0f000701b301bcf102000601b301c72097210cdb06001901b301108302000601b301e52acd098613ccccdad6a708f4a2ef84a906c499c8f28d02fc8bcfd6e301e486fccdd577bac1a2cb36a69dd5c520ca91e6c30aee85f7c109d5edff930991abbf9f039ccfaab10385e3eab501f7c999b750000a01b301c1b2b303000901b301adf4f503000501b3018997b173b3af26bbe520a1dd178aa30f000701b301bfcf02000501b3013ff92097210ce507001a01b301f3010005038e010cf92ae1098613eb9fdfcec309829a88c6cd06ceb59fefc10380de82ecef01e6ebcec1a978f5a98ff736fb92d8d920fd8b9bcf0aff83dec509e4fde6df099fd0939b03a1d4ccf5038ac5b18901faccae9351000901db0125fc86ff04000901db01b6a5c903000501db018aedf574e7eb26f7f920a1dd17aeaf0f000701db01c58b02000601db01dd2097210cf906001a01db01d50101000001020218140814090a2f05011401030110000000631904030110071819010a24000a02ec010cff2ae7098613f4b8d4a5e50986b183b48b06d1bdc6e1f7038290abe6d901e7d6cdbdcf79adaed7913794cfb39f218cafd1f90b848ff0d309e9c2c5e909a3f4dfcd03a39697a3038bfc9fef01fbc0c195018c8df28141b19389268dd3c95e000901b201b8e7af03000601b201aea3759dfd2789ff20a1dd17b9990e000701b201c6dd02000501b20140fb2097210cff07001a01b201cd01000501b2010d832aeb098613fac9a28ad1098995d5a7df06d3c38bae9b0383879cb7f501e89df7bb9379d2dd86cd37a5cd9aa32196c7f6950b87c2d28709ecc5dac509a6e2bd9903a4979e97038cf694b301fc8df8c172cc93ef41b19389248adef911eabfb109abcbef05babdf302c68987018bd99775c28927968320a1dd17c0b50d87f506b9f903c7e901e1a175ff418f2097210d830add0a910983038101e701a5694d372321150f0b07050301130fc7010101af003d0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block1 (.nil))
      30 2575 0x1a06020210080c0c18150201300d0a021000000007171901180c0b060a1c050c0b020e23000a168d010bb3299b09861d8eb08dedf711bbe9d58ee10cbd82aac1b307f8a4b2a9cf05e9a39cafcb02d2e1bbb8c501cba0f0bbc36abbf1e29d30b2bfacd31d84d99ae509d6f388f708cfa1a595089298baa902efe0b78702dbb2e8e301dcd3bad15d000501b80145bdaec721b7a7f512f9bb9f09f6bdc104e3aaa302c689877aa2876cd8ad22a4b320a1dd14c98527000701b8018ef902000501b80138ff1eb3230bb307001a01b801df01000604af01bf29a709861dad8392e69311ce9bbebda50880d2a884cb05efb3ea94b702d5c68dac9901ccf6eeb48f6babfcf0d130e5b8e1df1da3a287b909e18bad9308d8aae3a9089ae1d38d02f2e3cbe302dea0c6af01debbe0d556000601bb0186c1a321dac189138db4db0a80f78504e8adef02c689877ba2e36cd8ad22c8bf20a1dd14ded926000701bb01929d02000601bb01bb2097220bbf06001a01bb01bf01000504af01a702000bc929b109861dc6c8ac9fd511ddc580f9b30887cdf4e5dd05f4c1d5d39102d7efa6f79f01cea997adf96c89b0e7a7318ff3a3a91dbcdee1ff09e9caa0d508dff2d78f08a1f3fd8b02f5a69d8502e0d1a9d901dffdab835a000601bc01c3bbc521f7ebaf139e84cd0a89d1d304ecc69913000501bc018e856cd8ad22e6c920a1dd14f0df0e000701bc0194fb02000601bc01ed2097220bc906001a01bc01a601000a07a501cb29b309861dcbd697deaf11e0cda7ebe90889809ddfc705f5c4b7f9a302d8aadf9fed01ceccecacdb6c9c87ff853198b296eb1dc1eaf48d09eba3d1af08e1b4a1bd08a3aaebf102f5e6e0bf02e18ea3fb01e0a486d956000601b801cfd3ff21fdda9d13a1ae970a8bb0c904edb1bb13000501b801a3bf6cd8ad22eccb20a1dd14f4ad0e000701b80195c102000501b80139f72097220bcb07001a01b801a101010000000bcf29b709861dd5f1eedbe311e6ddf5d0d5088be4efd39b05f7c9fcc5c702d9a1cff18901cf9496aa9f6cc1b6aec131a9affdef1dcc8398a909eed6b2e308e4b7b69908a698c9bd02f6e7e7b302e28898bf01e0f1be855d000601bb01e884f32289b7f913a881ab0a8eeeb504ef87ff13000501bb01ceb36cd8ad22f8cf20a1dd14fbc90e000701bb0196cd02000601bb018b2097220bcf06001a01bb019701010000129302000bd129b909861ddaffda9abd11e9e69cc38b088d9798cd8505f8ccdeebd902d9dd8899d701cfb7eba9816cd48dc69f31b1eef1b11dd18faab709f0afe3bd08e5f980c708a7cfb8a302f7a8aaed02e2c592e101e19899db60000501bb0146f49dad228fa6e713abaaf50a90cdab04eff3a102c689877ce3ed6cd8ad22fed120a1dd14ff9727000701bb01979302000601bb01952097220bd106001a01bb019201020000128902000bd529bd09861de59bb197f111eff6eaa7f7088ffbeac0d905fad2a3b7fd02dad3f8eaf301cfff95a6c56cf9bbf5db31c2ecd8b51ddba7ced309f3e2c4f108e8fc95a308aabd95ef02f8a9b1e102e3bf87a501e1e5d18760000601bb018ccea1229b84c313b1fe890a948b9704f1c9e513000501bb018ee16cd8ad238ad520a1dd1586b30e000701bb01989f02000601bb01a92097220bd506001901bb01128802000507ba01fb02000bdb29c309861df4c4f3d3ff11f98fdeff99089492e5ae9705fddacaaab302dc86a1e4dd01d0ea94a2eb6db1c1bcf531dca9b2fb1deacc84fd09f8eed6ff08edc0f4ad08aee1e2a102f9eafc8f02e4f5f68b01e2d9e4895a000601bc01b197cf22acd18d13bbfae70b000501bc01f48bcb02c689877dcf8f6cd8ad239cdb20a1dd15919d16000701bc0199f102000501bc013ac72097220bdb07001a01bc01050ab00101070081000be729cf09861e9397f8cc9b128bc1c8addd089cc0db89930683eb988f9f02deeaf3d8b101d2c0929bb76ea1cccba9328fa2e8871e8994f1d10a8386fb9b08f6cab2c108b7aafb8502fcee90eb02e7e3d3d701e4c28a8d018c8df28147faaaab22cfeaa169000901ba01f98f9702c689877ecfeb6cd8ad23c0e720a1dd15a6f116000701ba019d9502000601ba01832097220be706001a01ba01df0101000011c502000bf329db09861eb1eafdc4b7129df3b1dca108a4eed0e48f0689fbe5f48b02e1cfc5cc8501d4969094836f91d7d9dd32c29c9d931ea7dddea50a8d9f9fb708ffd3f0d508bff493e902fff1a5c702ead1b1a301e6aab09168d98a9f41b1938922f383b56c000801b70104fe92e302c689877fd0c76cd8ad23e4f320a1dd15bcc517000701b801a0b902000601b801bf2097220bf306001a01b801c401000507ba010bfb29e309861ec6a2abbf9f12aa94cda5f908aab7f4cbb7068e86ef8cd302e3bda6eebd01d5a4e48f8b6fdcb4b8d532e497eb9b1ebc8ea6dd0a9484e29f0985da9a8d08c5cfcf810381f3b3af02ecc59aab01e7c59ee9699fbcc75b000501d1018abeed03000901d10181bfeb03000501d10180a6af6cd8ad23fcfb20a1dd15cafd0f000701d101a2d102000501d1013be72097220bfb07001a01d101b3010100001f040a24011307130202013f03070e14000705f101119b02000c8729ef09861ee4f5b0b7bb12bcc6b6d4bd08b2e5eaa6b3069497bcf1bf02e6a1f8e29101d6fae287d770ccbfc789339791a0a71edad793b10a9e9d86bb098ee3d8a108ce98e7e50384f6c88b02efb2f7f701e9adc4ed6a8988835f000501bb01add88103000901bb0186c3b703000601bb01a78b6ce39524a18720a1dd15e0d10e000701bb01a5f502000601bb01a32097220c8706001a01bb019a01000501bb018f02000c8d29f509861ef49ef2f3c912c5dfababdf08b6fce593f106979fe3e3f502e7d4a1dbfb01d7e5e183fd7184c58ea333b0cdfaed1ee9fbc9db0aa3a998c90993a8b7ab08d2bdb4970386b892b902f0e9e6dd01eaa1d7ef6abdede15e000501bb01bfa4cb03000901bb0189859d03000501bb0181e7b96d99a724b38d20a1dd15ebbb0f000701bb01a7c702000601bb01c12097220c8d06001a01bb018e01020000118702000c9129f909861efebac9f0fd12cbeff990cb08b9e1b787c50699a5a8b09902e8cb92ad9701d8ad8b81c171a9f3bddf33c1cbe1f11ef493edf70aa6dbf9fd0996abcc8708d5ab91e30387b999ad02f1e3dba101eaef8f9b6ae186f564000501bb01cb82a703000901bb018adbe103000601bb0192ad6dbdb324bf9120a1dd15f2d70e000701bb01a8d302000601bb01d52097220c9106001901bb0111860102000010fb02000c9729ff09861f8de48cad8b12d588ede7ed08bdf8b1f583069cadcfa2cf02e9fdbba78101d99889fde771e1f984f933db88bcb71f83b8a4a10aabe88c8b099af0ab9108d9cfde950388fae3db02f39aca8701ebe3a29d6b95ecd341b1938923dccef111eabfb109abcbef058d9dc702c689870182d2db6df3c524d19720a1dd15fdc10d87f506b9f903aaa501e1a175ff3cf32097220c970add0a910983038101e701a5694d372321150f0b070503011310fa010201bf00390101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,1,true⟩],1381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block2 (.nil))
      24 2109 0xa0c030a26160216011801181402020f000b05a30114d502000ae528cd09861bc794ade0c110c4a5e8a0a70be7d1ef84e507c1f9f59aa905c1b7a2e08d03f7f0cfd6f702c0d3a788e302aea9fccde101c0b1fdebd564e3a9c4cb2de7aa93c51bbdffd8c30994d59dc10894a3d19307dabcd99f02dc8bf0b102c8e9c8b501d0edc3b7018cf6b1a945cf96bd1fd2c4b312fea98509f9839b05fda1f302db989373ddb16da9b561adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c96fbb35f91eb3260ae501b1001a01c701d401020000000af728df09861bf590f594eb10dff0c6a68d0bfbabe988f707cebee5e2e305cad097b7af03feb9a382fd02c4eaa1f6a101c2f2fae0c7668bba9a992eb3e0a3971bebecfbc109a3f9d3eb08a1f1eeb107e7aabeb502e0d0cfbb02cd8e94e701d3c9fcbd018ee1bfe346c3a9bf2087aa91139dffd70a89cf8906879ed102dfdbb1759ebb6edfe762cfe520eff720a1dd13dce108fbcf06b9f902fec501a1000501e20136d31eb3250af707001901e2011495010100000102180a260f0403021818020a0901010117000706d70101070081000013f502000b8128e909861c8ed68ecead10ef9a88e29b0c86a4f3fd8107d5bab2c3f505cfde82f68902c793bbc1a701c4a5a3dab166e8ee90ef2ede9ae4e11c85a9d68709acb8c7ad08a9b9e29707eebce8b302e393a0dd02cfbef89101d58bc6eb018fe48ef54783ecf920a4d4b713afcca10a92eaff068ce3f702e29d977689dd6fc59163aa83218e8120a1dd13eee70983e906b9f90381a3019f000601e701851eb3240b8106001a01e701f4010200000702142723011806200902010c000000110518031701032d130302180c020a0125000c09be018f28f709861cb2b6ff85a31184d49983950c95ceb6b98f07df9ad198db05d6f1b3818702cab3c5ddc901c69ef6d1df67ebd0b7812f99d38daf1ca8fed4e909b8aa9ca308b484ead907f8bceffd02e6d6f8f302d2e9cfff01d79ac8c561e995ab43e1f6b320cddcb912bdceeb09d790f504d49fbf02c68987779ff364a8ad21b88f20a1dd148889098fa706b9f903858d01e1a16fbb37cb1eb3230b8f019c001a01be01c701000601be019328fb09861cbcd2d682d7118ae4e6e8810c99feee819307e1ffa38caf05d8f6f7cdab02cbaab6aee501c6e6a0cfa36890fee6bd2faad0f4b31cb396f98509bbdcfdd708b787ffb507fbaacdc902e7d7ffe702d3e3c4c301d7e7fff15c000501be0147f7fffb20d9ba9513cfa2f309dacee104d5f68302d2f2c977cae76cd8ad21c49320a1dd148fa50d87f506dab703869901ea8f75ff37df1eb3230b933c001a01be01bb01000603aa019528fd09861cc1e0c1c1b1118ded8ddab70c9c9789e59507e3b1cc869905d9f9d9f3bd02cbe5eed7b301c789f5ce8568a3d5fe9b2fb38fe7f51cb8a38b9309bdb6aeb108b8c9c9e307fce1bcaf02e898c3a102d4a0bee501d88edbc75c000601ec0184f3ed20dfa98313d2e5b509dcadd704d6e1a502d3afaf77e0a16cd8ad21ca9520a1dd1492f30d87f506dbd10386df01eab975ff37e91eb3230b953b001a01ec01b50101000002011b260a0e05051503180d08040e000000331104140410080314160101011818140401122a000b04d70199298109861ccbfc98bee51193fddbbfa30ca0c7c1ad9907e6969df9ed05dbff9ebfe102ccdcdfa8cf01c7d19fcbc968c984add72fc48dcef91cc2bbafaf09c0e98fe508bbccdebf07ffcf99fb02e999ca9502d59ab3a901d8dc92f35c000601be019edbd120eb86df13d9eab909dfebc304d8b7e902d4a8fb788b956cd8ad21d69920a1dd149a8f0d87f506de850387eb01eb8d75ff37fd1eb3230b993b001a01be01a901000506ab010b9f298709861cdba5dafaf3119d96d096c50ca79094d99f07eaad98e7ab05df87c5b29702ce8f88a2b901c8bc9ec7ef698189f4f12fddcaa9bf1cd1dfe5d909c5f5a1f308c091bdc90883f3e6ad02eadb94c302d6d1a28f01d9d0a5f55d000501c10148c5b7a720fcd3a913e4b1ff09e588a504daf9cf02d5dfad78cbc36cd8ad21e89f20a1dd14a4f90d87f506e1d30389bd01ec8b75ff389b1eb3230b9f3c001a01c1019701010000138102000ba7298f09861cefdd88f5db11a9b7ebe09d0caff183e9a707eff6bcced305e392cecadf02cffce9c4f101c9caf2c2f769cbe6d3e92fffc5f7c71ce690ae9109ccdae4db08c697e7810889cfa1c502ecdda2ab02d8c58b9701daeb94cd66000501d80144f49beb21948ee112e5c1e309ec83fd04dea6d714000501d801a1ab6cd8ad2280a720a1dd14b3b10e000701d8018bd502000601d801c31eb3230ba706001901d8011380010200001602020e0a2f010f04020141040101041017000b01d401ab299309861cf9f8dff38f11afc8b9c5890cb4a1bbb1ab07f2db8ec2a705e59893978302d0f3da968d01ca929cc0bb69f19583a53090c3decb1cf0a8d2ad09d08dc68f08c99afbdd088cbcff9102eddea99f02d9beffdb01dbb8cbf95c000601d4018cccdf219fecbd12ec94f709efc1e904dffd9b13000501d401cc9f6cd8ad228cab20a1dd14bacd0e000701d4018ce102000601d401d71eb3230bab06001a01d401f5010100001f031901241f04101c1604040c12000a01c5010bad299509861cff86cbb1e911b2d0e0b7bf0cb6b9d795ad07f48db7bc9105e69af5bd9502d1af92bedb01cab5f1bf9d6a83ec9b83309982d28d1cf5b4e4bb09d1e6f6e908cadcc68b088df3edf702ee9eecd902d9fbf9fd01dbdfa7cf018c8df2814598e59921a5dbab12efbec109f1a0df04e0e8bd02c6898779e1d96cd8ad2292ad20a1dd14be9b0d87f506b9f9038da701e1a175ff38e11eb3230bad0add0a910983038101e701a5694d372321150f0b070503011312ef010101bb00270101000100
      (by decide) ⟨690, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xfcf02180301141c270207260d12040c050200000fc91600050601c70100050601a50100051e01a10206230182100b013e07010101010c050f9f020300000f9d190005060191020100000f810700050601ff0100050601f30100050601e90100051f01e3021919300f010518031404110303020e050ee1020300000edb1a00050601d50100050601c10100051c01b902090a03032d1c182d0307050108040e050200000eb51700050601b3020100000ea702010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block4 (.nil))
      36 150 0x119d023c11040329030b1c0f1501010c05119b0203000011910201000011891f00050601fd0100050601ed0100050601e70100050601d70100050601d10100050601b70100050601b10100050601a70100051f01a30210340b20020309200402010212050e0510a102030000109d1a000506019301000506018f0201000010850700050601f7020100000fd702010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1373,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block5 (.nil))
      36 239 0x13cb020501011501021107120611060723070d0b1400072601bf0100050601b90100052001ad021207012f1a1204020115030f090d0504021300065a011301000501810113830200055401f902120105012f1918061002100107160201100512f71600051901f3021203060126071b11041b290106010e0512f11400054101e30212050117022c0408090601111f0904080301120502000012c31b00050601a90100052101a50208122e1c120102020723071202020102100512a302030000129b1c000506019502010000128b0700050601fd0100050601e10100050601c70201000011b702010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1373,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0xfcf02070b1c0e0c110403181808010d01010110050200000fc91a00050601c70100050601a50100051f01a102130237290707111601010f0701020e050f9f020300000f9d1a0005060191020100000f810700050601ff0100050601f30100050601e90100052501e302130a07082004040f19010101013c04040201010114050ee1020300000edb2000050601d50100050601c10100052001b9021104030414171d060b1b1709050a0202010112050200000eb51b00050601b3020100000ea702010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1373,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block7 (.nil))
      36 168 0x119d0201900d06040118150101010c22010103161005119b0203000011910201000011892400050601fd0100050601ef0100050601e70100050601d70100050601d10100050601b70100050601b10100050601a70100051d01a3021a141a0a09050811033513010c0510a102030000109d18000506019301000506018f02010000108702041806090978441403060a051085020300000ff7020100000fd902012400470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1373,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block8 (.nil))
      36 255 0x13cb023001100811071502011a070107010601101400052601bf0100050601b90100052001ad0207260918010b0602020230010901070401031205020000131a000501810113850200055601f90203040102010101010a2501740c022501220d0101140512f71a00051b01f3020e0a2302191601010c24020806070101100512f11600053b01e3020705020a1a160e11063a010805020e0502000012c31700050601a90100051f01a5021506012f130d08060318180a0e010e0512a302030000129b1a000506019502010000128d0700050601fd0100051b01e302030e45060201014406020a0511e10203000011c70201000011b702011e00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2379 0xd9d2aff098614978a80e9ed09969097d38306dd83aaf8cf0387b087f18101eae9d1c3e77b80bcfef937f4caa2b721c5f9aea10b97a8ba8b09face959109b9abddc703a8efb1db03938ec9ed01fef6849d52000a01b601d2e3e703000901b601c2a3c703000601b601a0db77acd727e49d208fd717efab0e000701b601b4bd02000b01b6019d01001a01b601af01000502e901ab02000da12b830986149d9797deb10998f3a287ff06df87dd9fbb0388a6b682d501ebb0d3ceb37ba5d6bbad3885bec9c321d08bf8f50b9ad9a8a709fdcfd1a509bc99bb9303a9eff0b7039488beb101ffc390a154000a01b301ddeeb303000901b301c3f99303000601b301cbb777d0e327f0a1208fd717f6c70e000701b301b5c102000b01b301a101001a01b301aa01000608ca01a32b85098614a09de398d3099aa4e7a2bd06e089f6b2f10388e1cd8bbf01ebd494d3d97bb8a399c7388df8dd8921d5959e9f0b9cb1dfb509ff90afaf09bdd0a9f903aab08fe50394c5b8d301ffe9d6a350000a01b601e3b3d903000901b601a0be9f03000501b6018de0e577e2e927f6a3208fd717fa950f000701b601b68302000b01b601a301001a01b601a7010005038b019b02000dad2b8f098614afbedcbbfd09a19cc1a6f306e594f493ff038b89c0b7d101ed85d9ee977c95a2f0c938b89bbee721eec3d8f10ba4ebf2fb0a86d485e109c4e2d3f703acf1accb0396f69bfd0281aab4ad54000501d501050b8001ff8e9703000901d501a4b8f103000501d5018ecbcb78bd872894ad208fd7188c9b0f000701d501b8cd02000901d501210dad03001a01d5019a0100050385010b060c180f05191b2f01010c0000001601010c1710030b0d18301502020e1e000a1181010db92b9b098609a9c5e0c5e706eba28b88c3038deccaeccd01eedae08dfb7d84efa5e538eaf8b48b228cfbb8ed0baefebdcf0a8fd8ba9d09cdabecdb03aff2e8df0399e3f9c9028391d8b94b000a01b001a0adfb03000a01b00198ed02000601b001cbdf79a9ab28b8b9208fd718a1ef0e000701b001bbd902000b01b001b901001a01b0018b010100000f8902000dbb2b9d098609aaf7a5e0a506eca4a49bf9038ea7e1f5b701eefea193a17d97bc83ff38f3b2c7d1229284de970bb0d6f4dd0a919998a709cee2dbc103b0b3888d039aa0f3eb0283b89ebb018bbfc2c3418cc9db25a5f360000907fb0105a9fe9704000501af018fe18d79bbb128bebb208fd718a5bd0f000701ac01bc9b02000901ac01200dbb03001901ac010f88020005099f01fd02000dc52ba7098609b1eeffe4db06f1afa1fd870390cfd5a1c901f0afe6addf7df4bbdb81399dd5a9af22abb398e90bb99188a30a98dceed909d5f585bf03b2f4a4f3039cd1d79501f7cacdf376cea1ab52000501b001af9d020012099a0190cbf35bb7b328dcc518b7c30c000701b001bee502000b01b001c501001a01b001fc01020000010700810ef302000dcd2baf098609b7b594ced306f5b886cadf0392bcb1c4f101f1bdeac2f77ebeeed3e939bfbdf7c722bfd8ae910bbff2e4db0a9edfe78109dbd0c0d703b4f5a2ab039ec5c09d01f8dcf3ab7794aca35c000501a901c490bd03001201a901a1ab5bb7b328f4cd18c5fb0b000701a901c0ed02000b01a901cd01001a01a901f201000602d501d32bb5098609bbc9e49e8d06f8bed285810393edf6dfaf01f2a8add2e97ef6d4eeb739d8ecb29922cef49e8f0bc4fc8a850aa3a2819f09dff58d8903b6b680b5039ffcaf8301f9cacfb577c8f4bd4e000501ac01d3e6e303001101ac0191e1b55bb7b32986d318d0e50c000701ac01c2b302000b01ac01d301001a01ac01eb01000503f301e502000dd92bbb098609bfdeb3edc706fbc59dbfa303959fbbf9ed01f392f0e2db7faebb898539f29aeceb22de908e8d0bca85afaf0aa7e49bbd09e499d9bb03b7f6debf03a1b39de901fab8abbf77fdbcd752000501a301e3bd8903001201a301a1bf5bb7b32998d918dbcf0b000701a301c3f902000901a3011f0dd903001a01a301e401000506b6010ddf2bc1098606fecbe8f9c50396d18194ab01f3fdb3f2cd7fe6a1a3d33a8bc9a7bd22edabfe8b0bcf8ed4d90aaca6b5db09e8bea5ed03b9b7bcc903a2ea8ccf01fba687c978b284f1418cc9db23f393af51001101a40192e1c95bb7b329aadf18e6b90c000701a401c5bf02000b01a401df01001a01a401dd01000506b4010df12bd309860787dfcba8ab039ae5d0e3e501f6bcfda2a301818dd3f3bd3ad7d4d7b3239affce850bdeaac4d70ab9ed84b509f5ac8b8303bdf9d6e703a78ed98101fdef9be779cfddbf4a000501a701a296a103001201a701a1e75bb7b329e0f11986f70b000701a701ca9102000b01a701f101001a01a701c9010100000ec302000df72bd90986078ae696e2cd039c9795fea301f7a7c0b2950181c5ba8e8b3af183928523aa9bbe830be3b3ea810abeaf9ed309f9d0d7b503bfbab4f103a8c5c7e701fedcf7f17a84a5d953000503e601b1ecc703001101a70194e1f15bb7b329f2f71991e10c000701a701cbd702000b01a701f701001a01a701c201000501a701bf02000dfb2bdd0986078ceac989b9039d8dc48ff701f7eec2bce10181ead3cabf3b81f7b99123b4ae88d70be6e4d89d0ac1b0dae709fcbeb58103c0baf3cd03a9bfbcab44000601a101a7ab9503001a01a1018ccd5bb7b329fefb1998fd0b000701a101ccdb02000a02c2010dfb02001a01a101be010200000ebd02000dfd2bdf0986039dc8db98e101f89283c2870181fda0a8d93b8ab1ccd723b9b7ae810be8bd8fab0ac2f1b8f109fdf5a3e703c0fb92fb03a9fcb6cd44000502b3017ab8edf304001902b30195a1fb5bb7b32a84fd199ccb0d87f506b6ab03cd9d15000901a1011d0dfd03001a01a101bc01020000000e892beb098603a0abe5cddd01f9e789e1eb0182ececddf53bbd8ec1fb23d7ef8dfd0bf2cfd9ff0acbf5edad0a86bebccb03c3fccf8f03acea94990281a68c8f7ba1fea7418cc9db24e0efb952001101950196a28f6c9bc72aa989090007019501c5b102000f0195011e0e8903001a019501af0100050195010e932bf509860183c9ecb4f73be7b1a3d923f19dc8cf0bfb89edc50ad3b9c3df0a8dd0e6c903c6bdebf503af9af7c301c3a5dd917bf9cbfd418cc9db1dcbc4b511e0c2d309a6af8d049d89e302c4d2d501978cf56c9bc72ac793208fd713a3810bcdcb06b6ab02f5e501e0a375bd35b320851c0e930ad70a910983038101e701a5694d372321150f0b07050301130ea501010192003f0101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block10 (.nil))
      34 2952 0xc9729f909861efcb0ecf0e112cad0c1aa8708b998fae4c90698f095e3ad02e8b2fea1c301d89ecbe0f571a2a7d7ab33be9284e51ef28ae9a30aa683cde10995dcf5f308d9cfde9503879efcd102f39aca8701eadfb1976ad9f3b95c000501bb01c8d19303000901bb018ab09503000601bb0189d16df3c524d197208fd715fdc10e000701bb01aaa502000501bb013cf32085220c9707001901bb01118902000504ae01fb02000c9f2a8109861f90dce3f59912d6eaef938f08bedf8fcec1069cf8fab18502ea9fdac4eb01d9accff68d71ecdad09333dffad2fd1f86affecb0aace5aa99099bdfee9b08dfab99ad03899ffa8902f58eb38f01ebf9c99f6b9ffeb15e000501bb01dfffbb03000901bb018ddbad03000501bb0182df896ebbdd24e99f208fd7168bf90f000701bb01acbd02000601bb019b2085220c9f06001a01bb01fa01000508f801f302000ca32a8509861f9af2dfb7b512dcf88687d308c1c29a83bd069efdacd7f102eb9688d6bf01d9f3d280d97291f48cc733f0eefa891f90c2c99f0ab09698b5099ee1aaaf08e298f6f9038aa0b8e502f688a7d301ecc6d5a36bc383ed418cc9db23ebd6cf66000901b8018fb0f903000601b80189e56edfe924f5a3208fd71693950e000701b801adc902000601b801af2085220ca306001a01b801f2010006038b01ab2a8d09861faf9ed6bbed12e992b3f0db08c788aeedb506a38691a5c902ed82e4f9e701db81d695f172dca785af3492d7c8a11fa4e7dec70ab6f7f4ed09a4e4a2d708e7f4b291038ca1b69d02f7fc90db01ede0edab6c898ee55a000501d3018384f703000901d30192dc9103000501d30183df9d6fa881258dab208fd716a1cd0f000701d301afe102000601d301d72085220cab06001a01d301e3010005038b010304080c07120618302803030101011010000714a00110dd02000caf2a9109861fb9b4d1fe8912ef9fcae59f08c9ebb9a2b106a58ac3ccb502edf9938bbb01dbc8d8a0bd7381c0c1e334a3cbefad1faefaa99b0abaa8e38909a7e5deeb08eae28fdd038da1f4f902f8f6859f01eeadf9af6cac94a15f000501b8018edc8b03000901b80194b1dd03000501b8018489f96fcc8d2599af208fd716a8e90f000701b801b0ed02000501b8013deb2085220caf07001a01b801dc0100060aa601bd2a9f09861fdd81c2a5eb1384cddafd8d08d3c69ddbe306ac99f3d4af02f197b4c9a101ddc19fc5c77483d9d59934dee2f8971fd2bbaec10ac693e4eb09b2aaf1b108f4e297a70390e3d0bb02fca0dd8d01f0bbe3bd6da6e7b35a000501bb01b7cd9103000901bb019a9da703000601bb019fbb70cab725c3bd208fd716c28b0e000701bb01b4d702000601bb01b12085220cbd06001a01bb01c30101000010bd02000cc12aa309861fe797bde887138adaf1f1d108d6a9a890df06ae9ea5fb9b02f28de2daf501de88a1d09374a8f391cd34efd79fa31fdccdf9950ac9c4d38709b5acadc508f7cff4f30391e48f9702fd9ad1d101f188efc16dc9ecef64000501bf01c3a4a503000901bf019bf2f303000501bf0185ca9770eec325cfc1208fd716c9a70f000701bf01b5e302000601bf01c52085220cc106001a01bf01bc01000902fb01b302000cc72aa909861ff6b8b78bb11393eed4a0b708dabdf7e09906b1a4f1b5bd02f3bfa7f5b301def2e4e08574e0d9ac9b358985d9f51febe9e9930acecdf8b109b9eec7e308fbf4c1a50393a4eda102fed1c0b701f1fcc1c76dfeb5895e000501bc01d4e78303000901bc019eb3a503000601bc018aa171a4d525e1c7208fd716d4910e000801bc01b501000601bc01e32085220cc706001a01bc01b201000502fc01af02000cc92aab09861ffbc3b4ecbf1396f59fdad908dbefbcfad706b2a78ac8f302f3fabefe9d01df96a5e5ab74f3a68ab53591bfedbb1ff0f38ebd0ad0a6afbf09bbafa5ed08fdabb08b0393e58ccf02ff8ebad901f2a387c95a000a01c001dad2cd03000901c0019f9e8b03000601c0019fcf71b6db25e7c9208fd716d7df0e000701c001b7fb02000501c0013eed2085220cc907001a01c001ae01000808d40110a902000ccd2aaf09862085d9b0aedb139d82b6cf9d08ded2c7afd306b4abbcefdf02f4f0ed8ff101dfdda7eff77598bfc6e935a2b494c71ffb85d9910ad3d79ddb09beb0e2810980998dd70394e5cbab038088af9d01f2f093cd5b000a01bc01e6a9e103000901bc01a0f3d703000501bc0186caab71dae725f3cd208fd716defb0f000701bc01b98702000601bc01812085220ccd06001a01bc01a801000501bc019f02000cd32ab509862094faa9d28513a69698fe8308e2e796ff8d06b7b288aa8102f6a2b2aaaf01e0c7eaffe975d0a5e1b735bbe2cf99208aa1c98f0ad8e0c38509c2f2fc9f0984bdda890396a6a9b50381bf9e8301f3e3e5d35a000a01bc01f7ecbf03000901bc01a3b48903000601bc018ab57290f92685d3208fd716e9e50e000701bc01bad902000601bc019f2085220cd306001a01bc019e01020000109b02000cd52ab70986209a85a7b39313a99ce4b8a508e498dc99cb06b8b4a1bdb702f6ddc9b39901e0ebac858f75e2f2bfd135c49ce2df208faaeeb90adab8fa9309c4b3daa90985f4c8ef0396e6c8e30381fc98a501f48aabd560000501b30105078801fdd88903000901b301a49eef03000601b3019fe372a2ff268bd5208fd716edb30e000701b301bb9f02000601b301a92085220cd506001a01b3019a0100050788010cdb2abd098613b2b0c6e78b08e8adabe98506bbbaecf7d902f88f8ecdd701e1d5ef9581769ad8da9f35ddcb9db1209ec6deb70adfc29fbd09c8f5f4c7098a9995a10398a7a6ed0383b3878b01f4fdfddb51000a01b3018f9ae703000901b301a6dfa103000501b30187dfed72d991269ddb208fd716f89d0f000701b301bcf102000601b301c72085210cdb06001a01b301910100050787010ce52ac7098613c1d1c08ab508efa585edbb06c0c5ead8e702fab781f9e901e387b4afbf76f7d8b1a13687edff8f20b7f599890ae7fcb38309d0b9caf90991abbf9f039ae8c3d30385e3eab501f6bedbe551000a01b601acb4d903000901b601aaf59f03000501b60188cad373b3af26bbe5208fd7178aa30f000701b601bfcf02000501b6013ff92085210ce507001901b601108102000502ed01e302000cf92adb098613e093b2d18908fd94b9f6a706cadbe69b8302ff86e8d28d01e5eabee4bb78b1d7dfa536dcb3c2cb20ead28ead0af8f0da8f09dfc0f7dd099fd0939b039feafd9f038ac5b18901f9c097f954000a01b701e6e8bd03000901b701b3a19b03000601b701a09f74e7eb26f7f9208fd717aeaf0e000701b701c58b02000601b701dd2085210cf906001a01b701e20102000001070081000cff2ae1098613e9a794ffef0981a989c5e106cde2b1d5a50380b8adeccb01e6d581f4ad78e9bdf9f336f5e1fd9d20f9edfeab0afdf9ffb909e48391fb09a3f4dfcd03a1abdba9038bfc9fef01fab3e9ff018bbfc2c3418cc9db25f8ab9b68000901b501b5e1cd03000501b5018ae0a9759dfd2789ff208fd717b9990f000701b501c6dd02000501b50140fb2085210cff07001a01b501d9010100000fd502000d832ae5098613efb4abf4b309848c93fadd06cfe6e3fc910381aedbfe9f01e79c83fef9798ed7b6a73786d6a4a9218480c8ff0b81aaedd509e784ce8f09a6e2bd9903a2ac9a85038cf694b301fb80f683728c878d5e000501b2018adef903000901b201b7b79903000601b2018b8575c289279683208fd717c0b50e000701b201c7e902000601b2018f2085210d8306001a01b201d401020000000d852ae7098613f2baf7aed50985bdd9959b06d0e8fd8fc70381e9f3878901e7bfc5849f79a1a494c1378f90b7ef218989eea90b8383a4e309e8c5ac9909a899abff03a2ecb9b3038db38ed501fba7bc85729dc9eb418cc9db2490a49f11e0c2d309a6af8d05b8a1ff02c4d2d5018ba0b375d48f279c85208fd717c4830d87f506b6ab03c8af01e0a375bd41992085210d850ad70a910983038101e701a5694d372321150f0b07050301130fd1010101b500410101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block11 (.nil))
      28 2458 0x12f302000bb3299509861cfe8bdcf9a511b28784c8e30cb68583a1d907f3ebf6b8ad05e682ac98a102d1a3fce88f01caaf97d8896a80aaf1973097b6b3b91cf4ba9eef09d1be8aa508cab895ff089298baa902ee92dcd502dbb2e8e301dbd884b361000501be0145bdaec721a4ce9f12f9bb9f09f6bdc104e0d4a902c4d2d579ddd56c9bc722a4b3208fd714c98527000701be018ef902000501be0138ff2085230bb307001a01be01f2010006098101bf29a109861d9ccdcfbff911c4aec9a6af0cc38efdbffd07fc9595d7a105ec8fc38ce502d487879d8b01cc849df7ed6aeff7a6b330ca93a8dd1d92f1feeb09dbd0d4f908d3bccabb089ae1d38d02f19498e902dea0c6af01ddbfa8bf5c000601bb0186c1a321c7d3db138db4db0a80f78504e5d58d02c4d2d57adde96c9bc722c8bf208fd714ded926000701bb01929d02000601bb01bb2085230bbf06001a01bb01d10101000012b902000bc929ab09861db684c4a5bf11d3cfc2c9d908838cefdbd705f19ac0edf302d6aefac99d01cdb5e392ab6bccf6fdb530f4b68abb1daca0b9bd09e48ae8bf08db80a0ed08a1f3fd8b02f3d5b5cf02e0d1a9d901df8086c960000601bf01c3bbc521e4edcd139e84cd0b000501bf01e9eb8b03000501bf01c8cf6c9bc722e6c9208fd714f0df0e000701bf0194fb02000601bf01ed2085220bc906001a01bf01b801000901bf01b302000bcb29ad09861dbb8fc286cd11d6d68e83fb0884beb4f69505f29cda81a902d6ea91d28701cdd9a497d16bdfc3dbcf30fcf09e811db1a9dee709e5e39fcd08dcc0fef708a3aaebf102f495d4fd02e18ea3fb01dfa6cccb5a000601bf01cfd3ff21ead99713a1ae970b000501bf01ead5f102c4d2d57bddfd6c9bc722eccb208fd714f4ad16000701bf0195c102000501bf0139f72085220bcb07001a01bf01b20100080cc00112a902000bcf29b109861dc5a5bdc8e911dce3a4f8bf0887a1bfab9105f4a18ca89502d7e0bfe3db01cea0a6a29d6c84dd9883318de4c58d1dbbbca9bb09e9948de908dfc2bb8b08a698c9bd02f59693d902e28898bf01dff3d8cf5b000601cf01e884f321f6b0ab13a881ab0b000501cf01ecabbd03000501cf0188d96c9bc722f8cf208fd714fbc90e000701cf0196cd02000601cf018b2085220bcf06001a01cf01a8010200001b02071602280206450318010c12000704d80112a502000bd129b309861dcab0bba9f711dfe9f0b2e10888d384c5cf05f5a3a5bbcb02d89bd6ecc501cec3e7a7c36c97a9f69d31969ed8d31dc0c5cee509eaecc4f708e183999508a7cfb8a302f5d6b38702e2c592e101e09a9ed15b000501bb0146f49dad21fc9bf513abaaf50c000501bb01ed96a303000501bb019e876c9bc722fed1208fd714ff970e000701bb01979302000601bb01952085220bd106001a01bb01a401020000129b02000bd529b709861dd4c6b6ec9311e5f787a7a5088bb68efacb05f7a7d7e2b702d99284fe9901cf8ae9b28f6cbcc3b2d131a792ffdf1dcad899b909ee9db39308e484d5a908aabd95ef02f6d6f1e302e3bf87a501e0e7aad560000601b8018ccea12287f38913b1fe890b000501b801eeebef02c4d2d57cc8e36c9bc7238ad5208fd71586b316000701b801989f02000601b801a92085220bd506001a01b8019a01020000000bdb29bd09861de3e7b08fbd11ef8ae9d68b088fcadeca8505faaea39cd902dac3ca98d701cff5acc2816cf4a9cd9f31c0c1bab11dd9f489b709f3a6d8bd08e8c6efc708aee1e2a102f897cfed02e4f5f68b01e1dafcdb018bbfc2c347b197cf2299b5e76a000901e301f1aca102c4d2d57d88ed6c9bc7239cdb208fd715919d16000701e30199f102000501e3013ac72085220bdb07001901e301128b01010000142807012904020613170d010a020e000000061031031206010810181701100206011029000b03a101e729c909861e82a9a2d6911281b2aeb3d70897f3fde8f90680bbba919d02dda6d4cdd301d1cab2e1e56de3f682bb31f39eafd51df8abe9b309fdb9a39108f1cba48308b7aafb8502fb998c8102e7e3d3d701e3c2a0e767b5b1e95a000501ba01bcbba303000901ba01f6ad8502c4d2d57e89816c9bc723c0e7208fd715a6f116000701ba019d9502000601ba01832085220be706001a01ba01ef01000503a101d502000bf329d509861ea0eb959ce51293d9f391a308a09d9d87ed0686c8d185e102e089df82cf01d39fb981c96ed3c2b7d732a5fba4f91e96e3c9af0a87cbede508facfd8bf08bff493e902fe9ac89502ead1b1a301e5a9c4f3689ec29d5e000501e701dfc0df03000901e701fbade903000501e70189956c9bc723e4f3208fd715bcc50e000701e701a0b902000601e701bf2085220bf306001a01e701d401020000020c242902020318080b020303090c01100000000302031848481501020f4707030f04040101122c000a05ed010bfb29dd09861eb5978ca19d129ff4a0faab08a5e3b1f1e5068ad1b5d3b902e1f6bba5f701d4adbd96e16f9df5b0bf32c7e3f3911eab88ded70a8eadca9d0980d2d0e708c5cfcf8103809bc5cd02ecc59aab01e6c3dcfb68e4cd95418cc9db22f6ef8763000801ba0104fed98102c4d2d57fdecd6c9bc723fcfb208fd715cafd17000701bb01a2d102000501bb013be72085220bfb07001a01bb01c30101000011ab02000c8729e909861ed3d8fee7f112b29be5d7f708ae8cd190d90690deccc7fd02e4d9c5daf301d682c3b6c5708dc1e5db32fac0e8b51ec9c0bed30a98c094f10989d785a308ce98e7e503839d81e102efb2f7f701e8ab818769cdddc964000501bc0199f4c303000901bc0183d9e503000501bc0180dee16ce39524a187208fd715e0d10f000701bc01a5f502000601bc01a32085220c8706001a01bc01aa0102000001070081000c8d29ef09861ee2f9f88b9b12bbafc886dd08b2a1a0e0930693e598829f02e68b8af5b101d6ed86c6b770c5a880a93393efa3871ed8dcaed10a9dc9ba9b098e999fc108d2bdb4970384dddfeb02f0e9e6dd01e99ed38d6a82a5e365000501b801abb7a103000901b801869a9703000601b8019eeb6d99a724b38d208fd715ebbb0e000701b801a7c702000601b801c12085220c8d06001a01b8019d01000501b8010c9129f309861eed8ff3cdb712c1bcdefba108b584ab958f0695e9caa98b02e781b9878501d7b488d18370eac1bcdd33a4e3ca931ee2eef9a50aa0faa8b709919adbd508d5ab91e30385de9ec702f1e3dba101e9ebdf916aa5ab9f418cc9db23b78eb511e0c2d309a6af8d0587efe302c4d2d50181c9c76dbdb324bf91208fd715f2d70d87f506b6ab03a8d301e0a375bd3cd52085220c910ad70a910983038101e701a5694d372321150f0b07050301131195010101b500370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 163 0xfd70200050601d30100050601b10100050601ad0100050601a901000506019d020100000f8d021a2d1308070e022f010104050301040810050200000f8b1f00050601ff0100052501f50208100f18180a0c010118180c030103020101010114050ef3020300000eed2000050601e70100050601df0100050601cb0100050601c50100050601c10100050601bf0100050601b1020100000ea702010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block13 (.nil))
      36 211 0x11a10241191e2c041008040d1b020101010e05119f02030000119902010000118d2100050601fd0100050601f50100050601e70100051f01df02560e120401191601030a020901010e0510dd1400052701c50100050601bf0100052101b5021306170228081101050116020f1a0701100510b31600052101b10100052101ab021b130e1602183e0a0408060202010101100510a90203000010a11c000506019d0100050601930201000010830700050601e5020100000fdd020e0c01190f380d0c120501190c050fdb02031a00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block14 (.nil))
      36 215 0x13d30200050601cd0100050601c10100051f01af0201061c140f0204020c0c011719010e0513ad14000521019702010000138b0204011a0a26541d0403090d1c0a060601100513890203000013852200050601f50100050601d50100050601bb0100050601b50100050601ab0100052101a702031906241d071701090f04040b020301100512a502030000129d02010000128f2200051e01f302080d070414080c041818181808050b01101300051c01d70201000011c702080c1506022606041818180d0b010e0502000011ad02011f00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1367,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block12 (.nil))
      25 2190 0x1009012c02022b0203130516041104021011000a12cd010add28bf09861ba3b3bda9cb10aeebd7ffad0bd8a8acc8d707b899d6c5c305baa3f2d58f03f2e2e4989d02bdb39cecc102aba1d5dbab01beb8aaf4a7018883d5c0e563e0c79eb92dabf1eaf71b9aaad9e10988e3c8cb0889d8c8d107d4e19e8702d8c8989b02c6f5dfad01cedec1dd018c8df28144f4eb9f1fa9bcb112e5d7b709ec8fa905f8eabb02d7d5d172c79b6cd8ad60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16fbb35d11eb3270add01b3001901d101158901010400070ad9010ae528c709861bb7dfb4ae8310bb8685e8b50be184a8dcef07bddfebafbb05beacd7a2e703f5d6e2f4a502bf9ff98fe902ad80eec5e301bfc6af89bf64aafa97a12dcddab98f1baecfef89098fc5a583088fdbc0f907dabcd99f02dac995d302c8e9c8b501cff8d9e5018cf6b1a945a89df71fc0ead912f3d9cf09f3bb9105fda1f302d9d5f9739cd36da9b561adaf20b9e5208fd713bca308eced06bee102f9cf01e2c96fbb35f91eb3260ae501ad001a01ca01eb0101000014ab02000af728d909861be5c2a0988110d6c1acf4e70bf4d3a08aa507ca9dda9de905c7c0b9d1cd03fc9be083b702c3b4c8dfa301c285f8b99565d2ace78b2e99e5e9851bdca3bf83099ee19581089da28fd307e7aabeb502df8baff102cd8e94e701d2d3cff7018ee1bfe3469beffd1ff5b2f313939ec50a83fddb06879ed102de96d374dcf16edfe762cfe520eff7208fd713dce108fbcf06b6ab02fec501a4000501c40136d31eb3250af707001a01c401aa01020000148902000b8128e309861bfef994fdc710e5e2a698910bffc69ba3c307d195b4a29f05cccbb7b2db02c5dcbc8bb501c3b7bdd3d366afacbe8d2ec488cae31bf5d1f9d509a79ba8c708a4e5e68507eebce8b302e1ccccd702cfbef89101d494ae81018fe48ef546dc8fab2092cce513a4e1a30a8d94bd068ce3f702e0d78575c7d76fc59163aa83218e81208fd713eee70983e906b6ab0381a301e0a36fbb37851eb3240b8101aa001901be0114880200050c94010b8f28f109861ca2c685a5a910fb90b6afff0c8ee794c6ed07daf098dbd105d3dae7bad502c8faddc99b01c5b084f8dd67b1c5d1c32eff9fd3cd1c9992fefb09b386aaa908afaaf8cb07f8bceffd02e58ea89902d2e9cfff01d6a2988f5d000601be01b6888520bbbdeb13bda58d09d790f504d1d1fd02d1f8fd76dd996c9bc721b88f208fd71488890d87f506d88303858d01e9bb75bd37cb1eb3230b8f3b001a01be01db01000601be019328f509861cacdc80e7c511819dcda4c30c939592d0f907ddd3a390cd05d5df99e1c102c9f18bdaef01c5f78783a967d6df8df72f9093fad91ca3a5c9cf09b6b798c508b2acb4df07fbaacdc902e68ee6f502d3e3c4c301d6efa4935c000601be01cfe1b120c794ff13c4a69909dacee104d3a7c902d2f2c97787f56c9bc721c493208fd7148fa50d87f506dab703869901ea8f75bd37df1eb3230b933b001a01be01cf01000604c0019528f709861cb1e6fec8d31184a498dee50c95ac91d5ff07df84e8ab8b05d6e1b2f4f702caaca2e3d901c69ac888cf67e9abec912f98ce8e9f1ca8aeeef909b88fcfd308b3ed92e907fce1bcaf02e6cf86a302d4a0bee501d795ea955c000503820147dcce8720cd80c913c7e6df09dcadd704d492af02d3afaf779da36c9bc721ca95208fd71492f30d87f506dbd10386df01eab975bd37e91eb3230b953c001a01c001c90101000013bd02000b9928fb09861cbbfcfa8aef118ab1afd3a90c99da8fe08b07e1e7f2e08705d8e5e59be302cba2d0f5ad01c6e1ca939b688ec5a8c52fa9c2b5ab1cb2c1b9cd09bbc0bdef08b6eecefd07ffcf99fb02e7cfc4ff02d59ab3a901d7e2f699628a8797449ef0d520d8d7dd12ce9edd09dfebc304d5e7fb02c4d2d577c7ff6c9bc721d699208fd7149a8f0d87f506de850387eb01eb8d75bd37fd1eb3230b9901a6001a01c201bc01000804d501000b9f298109861ccb9df3ae991193c592828f0ca09f8cef9d07e5fcc2afc105dbecb0d68502ccd4968feb01c7cc8da38d68c6abc3932fc2f0effd1cc1dda9cb09c0c9e39908bbb0e99b0883f3e6ad02e990a38902d6d1a28f01d8d6c89f5e000601be01c3ba8320ea9abb12d89bbb09e588a504d8a8ad13000501be0188896c9bc721e89f208fd714a4f90e000701be0189bd02000601be019b1eb3230b9f06001a01be01ab01010000000ba7298909861cdfc9eab2d1119fdfbfeb970ca8fb8983b507ebc2d799b905dff595a3dd02cec0f2b39301c8da91b8a56990debbfb2fe4d9be951cd682bef309c7abbfd108c1b3e1c30889cfa1c502eb91a0c102d8c58b9701d9f0e0a763000501d50144f49beb2181c8e312e5c1e309ec83fd04dbd3c502c4d2d578ddc16c9bc72280a7208fd714b3b1270007039a018bd5020006039a01c31eb3230ba706001a01d50193010100000319351b0d011a020a0504040c120007038b01138902000bab298d09861ce9dfe5f4ed11a5ecd6dfdb0cada9878dc107eea5e1ceb505e1f9c7cac902cfb7a0c4e701c9a193c2f169b5f7f8af2ff5cde5a11ce09589c709cadcaded08c4b59dd7088cbcff9102ec91df9d02d9beffdb01dabdecab61000601c5018cccdf218d9ff712ec94f709efc1e904dda99113000501c501889d6c9bc7228cab208fd714bacd0d87f506e8ef038ce101ee8775bd38d72085230bab23001a01c501880102000001070081138302000bad298f09861ceeeae3d5fb11a8f3a299fd0cafc08692c707efd7a6e8f305e2fbe0ddff02cff2b7cdd101c9c4d4c89769c8c4d6c92ffe87f8e71ce59eaef109ccb4e4fb08c5f5fbe1088df3edf702ecd1fecb02d9fbf9fd01dae4b2ad018bbfc2c34598e59921938bc112efbec109f1a0df04de93f702c4d2d5799dcb6c9bc72292ad208fd714be9b0d87f506b6ab038da701e0a375bd38e12085230bad0ad70a910983038101e701a5694d372321150f0b07050301131382010201c8002d0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1367,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xfd70200050601d30100050601b30100050601ad0100050601ab01000506019d020100000f8d0207071b141b0116011614100701080e050200000f8b1d00050601ff0100052301f502450201151b2b0201010118070d071202010112050ef3020300000eed1e00050601e70100050601df0100050601cb0100050601c50100050601c10100050601bf0100050601b1020100000ea702010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1367,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block17 (.nil))
      36 205 0x11a1020205060148170d21020110090c05119f02030000119902010000118d1f00050601fd0100050601f50100050601e70100051f01df020506181205130678290702080d020e0510dd1400052101c70100050601bf0100051b01b5020c07130c113431060b0a0a0510b31000052101b10100052101ab0204030201010d0b1573190402010c3c01100510a90203000010a11c000506019d0100050601930201000010830700050601e5020100000fdd020a180e16012f01013004090404040e050fdb02031c00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1367,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block18 (.nil))
      36 282 0x13d30200050601cd0100050601c10100051f01af02060b0e171206010e2217011503010e0513ad14000523019702010000138b021a1602110402191501010b0204081803150112051389020300001387020e1a2b060601300a080501010c0513853500052f01f50100050601d50100050601bb0100055d01b7021606180a0d26040105011818120301010101120512b51800051b01ad021a0204182d10040403111c0212050201100512ab1600051f01a702100f010a0e1807110d0406010f08011703150101140512a502030000129d02010000128f2600051e01f30212151f01011f10011818020701070602101300051c01d70201000011c70211013401260402041207210106090e0502000011ad02011f00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block20 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut03 (.cons rankEight1155Head1297component_05Block3 (.cons rankEight1155Head1297component_05Block6 (.cons rankEight1155Head1297component_05Block9 (.cons rankEight1155Head1297component_05Block16 (.cons rankEight1155Head1297component_05Block15 (.cons rankEight1155Head1297component_05Block19 (.nil))))))))
      15 194 0x158f02020206011107181205610a230d10080f1300344701158d02120404201118011101030201151d0c0b1005158b1700054d01ef0100050601af02010000148d0700054101df020103000c0101114c01120701041a170b0e0a0806150201280206011213001048011205020d0b1404180c0504020130020f0701120014480114d90203040215150711077502131b1b010e0514d70203000014990201000013f702100719020b04081702171918020f01030103120513f502033a00190101000100
      (by decide) ⟨683, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2529 0xfdf02000d852ae1098613e7a4a5e0a30980b3b488ed06cd8c8ccae103809191adcf01e6bdbdcec978dd948ad736f094e1f920f6bfd4af0afceac6e509e383b3bf09a899abff03a1819195038db38ed501fa9aa3f371ddb39d59000501b60190a49f03000901b601b59ae903000501b6018ad29575d48f279c851ffdd117c4830f000701b601c8af02000501b60141991ff3210d8507001a01b601de01000501b601bd02000d9d2af90986148bdee5f9cb0990fcc5cec506d99fccd3990385d4979a9701e9e5dadcc17abbafc2df37d595ccf121b38cfaf70b9184a8fd09f582898709b9abddc703a780d8ad03938ec9ed01fde6e89b54000a01b601d2e3e703000901b601bf96e103000601b601d1ad77acd727e49d1ffdd117efab0e000701b601b4bd02000b01b6019d01001a01b601bc01000502f001b702000da12afd09861491e8c5fde70993de88c4e906dba2ecd4cd0386ca82eca301eaacb4f4957ae0b48c8b37e680b48521bd99ec830b94b3a48109f881ecd309bc99bb9303a880cef1039488beb101feb3c8f754000a01ba01ddeeb303000901ba01c0ebb503000501ba018cfbf177d0e327f0a11ffdd117f6c70f000701ba01b5c102000b01ba01a101001a01ba01b60100080dd4010fb502000da32aff09861494edb5fff509958ee9fffb06dca4bcd5a7038784f8d5a901eacfe1ffff7af2f6b0e137eeb5e7cf21c2a0a4c90b968ae1c309f9c1deb909bdd0a9f903a8c0ca930394c5b8d301fed9f9a555000a01b601e3b3d903000901b601c1d5df03000601b601919377e2e927f6a31ffdd117fa950e000701b601b68302000b01b601a301001a01b601b4010005049901a702000dad2b89098614a485e68abb099c82d1a7d506e1acccd8e90389abc5e2c701ec80c3bb917bcfc1e88f3898c0e9c121dbc0bfa70b9ec0958d0a818197b709c4e2d3f703ab80b2bd0396f69bfd028099eb8b54000501b301050db601ff8e9703000901b301a4b8f103000501b3018dfbbd78bd872894ad1ffdd1188c9b0f000701b301b8cd02000b01b301ad01001a01b301a601000605bb01b92b95098614b6a386978f09a4a79a8ac106e7b6acdd85038c8d88d8eb01edd4d2828d7cbecfc49338cb819efd21f9e792cb0ba8cd86990a8a80c29b09cdabecdb03ae8096890399e3f9c90282808d9f50000a01b001a0adfb03000a01b00198ed02000501b0018efb8979a9ab28b8b91ffdd118a1ef0f000701b001bbd902000901b001210db903001a01b00197010100000f9502000dbb2b97098609a5d7fbc5d306e8b7fcdddf038cc7fec1f101edf7ff8df77cd191e8e938d3b6d2c721feedcb910baaa4c3db0a8bc0b48109cee2dbc103aec091ab039aa0f3eb0282a6bdcd018af1938540e880ad25a5f3a161000801af0105a9fe9704000601af0190ab79bbb128bebb1ffdd118a5bd0e000701ac01bc9b02000901ac01200dbb03001a01ac0194010200000f8902000dc52ba1098609accbe2edad06edc08ce1a1038eeecbcf8f01efa8e0c9897daddda09738fdc1d4b922988de5ef0bb2d9f7a50a92ffecff09d5f585bf03b0fff9d5039cd1d79501f7cacdf3768bcfdd58000501ac01af9db503001101ac018ffad55bb7b328dcc518b7c30c000701ac01bee502000b01ac01c501001901ac010f880200050bf201ff02000dcd2ba9098609b28ee8d9f506f1c6cce4890390daa2f3a701f0b694f8b17df7e6b2ef399f97a2e122aca7c8870bb9b7edad0a98ffb49709dbd0c0d703b2ffe6dd039ec5c09d01f8dcf3ab76d1b3a552000501a901c490bd03001101a90190cfdd5bb7b328f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a901fe01000602d501d32baf098609b6a18d8bab06f4cbbce69703928b84aeb901f1a09c9bef7eafada0f139b8b7bdbf22bbbaf1d90bbebea5f30a9dbf89c909dff58d8903b4bfd8c3039ffcaf8301f9cacfb57785ddfb4e000501ac01d3e6e303001201ac018fc35bb7b32986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac01f701000507f901f102000dd92bb5098609bab3b1bce106f7d0ace8a50393bbe5e9cb01f28aa3bfad7ee6f48ef339d1d7d89d22cace9bab0bc3c4deb90aa1fedefb09e499d9bb03b5ffcaa903a1b39de901fab8abbf77ba88d152000501a901e3bd8903001101a90191cfa95bb7b32998d918dbcf0c000701a901c3f902000b01a901d901001a01a901f001000603ff01df2bbb098609bec5d5ee9706fad59ceab30394ecc7a4dd01f2f4aae2eb7f9ebafcf539eaf7f2fb22d9e1c4fd0bc8cb96ff0aa6beb4ad09e8bea5ed03b7bfbc8f03a2ea8ccf01fba687c977eeb3a740e880ad23f393af56001101ab01928f8f5bb7b329aadf18e6b90c000701ab01c5bf02000b03fd01df01001a01ab01e9010103000701ab01d502000df12bcd09860783e3ecf0dd0398feebd69301f5b2c0cda50180c58fc6fb3ab6d8c39523879bc1f30bd7dec0d10ab3fdb4c309f5ac8b8303bbff91c103a78ed98144000601ab018bb3a903001901ab0193cec15bb7b329e0f11986f70c000701ab01ca9102000b01ab01f101001a01ab01d401020000010700810ecf02000df72bd309860786e8dcf2eb039aafcd91a501f69cc7f0e30180fcd6b4fd3acff8ddf32396aeebc50bdce4f9970ab8bd89f509f9d0d7b503bdbf83a703a8c5c7e74e000503ef0179bfddff04000803ef011201a4018ea75bb7b329f2f71991e10d87f506b2dd03cbd714000a03f2010df702001a01a701ce0100050590010dfb2bd709860788ebfcf49f039ba5b8e3b101f6e3a288b70181a1dafea93ae0e3c58723a0bbdcd10be093f49b0abbbcedc109fcbeb58103bebef9eb03a9bfbcab01ffa68acd79e2cfe34a000501a701bca68b03001201a701b8eb6bdee129fefb08000701a701b9f302001101a701fb01001a01a701c901010000000dfd2bd909860789edccf4f9039be0aeccb701f786cf94a10181b49da2ff3ae998f8d123a5c295970be1ebb1dd0abcfcdfa709fdf5a3e703befef58d03a9fcb6cd01ffcad3fb79f488d540e880ad24c1c2ed58001101a40194ce8d6bdee12a84fd09000701a401bbc502000f01a4011f0dfd03001a01a401c7010100000ebb02000e892be50986039ec1f1c2db01f8dadddb9d0182a3aaff833b9bd9ae8d23c3e8e8bb0bebf8a2e90ac5fc8a8b0a86bebccb03c1fed8d903acea9499440005019e017adcde81040019019e0195cdd96bdee12aa989090007019e01c5b102000f019e011e0e8903001a019e01ba010200000eb102000e932bef098601fa8bbf96af0182fff6b6b13bc5e4afff23dd8983990bf4add6b30acdbbc3890a8dd0e6c903c4bec18303af9af7c301c2b881877bb3fabb40e880ad1dbaf4c311d6c5f509a192ab049ad9e502c39ca30196b8836bdee12ac7931ffdd11398970bcdcb06b2dd02f49301dfa574fb35951ff31d0e930ad10a910983038101e701a5694d372321150f0b07050301130eb0010201a100410101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block21 (.nil))
      27 2096 0xb200512010e0182110717010d03060201100000007502044506101d0f050102140102230008038f01010700810000000cbd2a9909861fcb97fdf79d12f9f4e594ab08ced7ffb7e506a8d1ccb1b902efc7ffe7f701dcc4e6a4e173c2c1e2bf34c192a1911fc0d7e0d70ac09da09d09ad87b2e708f4e297a7038f82bbcd02fca0dd8d01efb4d6fb6ce9b39562000501bb01a3918703000901bb0197a78103000601bb01d4cd70cab725c3bd1ffdd116c28b0e000701bb01b4d702000601bb01b11ff3220cbd06001a01bb01d10101000010cb02000cc12a9d09861fd5a89dfea112fffec598c708d1b9c2ae8906aad4ecb2ed02f0bdebba8301dd8bc0bcb573e7c6abeb34d1fd88a51fcae4d1e30ac3cc9ba109b08796b308f7cff4f3039082b29102fd9ad1d101f081b7d76d8ca4f964000501d101aee1d303000901d10198fbd503000501d10184ff9170eec325cfc11ffdd116c9a70f000701d101b5e302000601d101c51ff3220cc106001a01d101ca010200002a3017020202032f010f030501010e140008068301c102000cc72aa309861fe4c0ce88e713898d959ef108d5cbe6dfbf06add9dcb4fb02f1eeccf59501ddf5c7dff3749f8d99ed34eb9da3831fd9f7fbb50ac8d2d3e709b4c6ebe508fbf4c1a50391c2a3f702fed1c0b701f0f4c8e16dc0cfcf5e000501bc01c09ac503000901bc019bbad303000601bc01bef771a4d525e1c71ffdd116d4910e000801bc01b501000601bc01e31ff3220cc706001a01bc01c001000501bc01bd02000cc92aa509861fe9c8de8ca9138c9285a0ff08d6fcc89ad106aedbacb5d502f2a9c2de9b01de98f4ebdd74b1cfbec334f3d2d6cd1fdefeb3fb0acaaa91a909b686ddcb08fdabb08b0392829f9902ff8ebad901f19af98f5a000a01bc01c682eb03000901bc019ca4fd03000601bc01d49971b6db25e7c91ffdd116d7df0e000701bc01b7fb02000501bc013eed1ff3220cc907001a01bc01bc01000501bc01b702000ccd2aa909861ff3d8fe93ad13929be5a59b08d9de8b90f506b0deccb78902f39faeb0a701dedfcf83b174d6d487ef3584bdbde11fe98ba5870acdd98cad09b986c1970980998dd703938295dd038088af9d01f1e7d9eb5a000a01bc01d1d3b703000901bc019df9d103000501bc0185fedd71dae725f3cd1ffdd116defb0f000701bc01b98702000601bc01811ff3220ccd06001a01bc01b6010005038c01ad02000cd32aaf09862082f1ae9df3139baab5abc508ddf0afc2ab06b3e3bcb99702f4d08febb901dfc9d6a6ef758e9af5f1359dddd8bf1ff89eced90ad2dfc4f309bdc696c90984bdda890394c287c30381bf9e8301f2daeaf55a000a01d001e38ca903000901d001a0b8cf03000601d001bec37290f92685d31ffdd116e9e50e000701d001bad902000601d0019f1ff3220cd306001a01d001ac01020000070137170c0401022d1505020c120008039001a902000cd52ab109862087f9bea1b5139eafa5add308dfa190fdbd06b4e58cb9f102f58b85d4bf01dfed83b2d975a0dd9ac735a6938c891ffda5879f0ad4b782b509bf8688af0985f4c8ef03958282e50381fc98a501f3819ba35a000a01bc01e8f4cf03000901bc01a1a2f903000501bc0186d3e572a2ff268bd51ffdd116edb30f000701bc01bb9f02000601bc01a91ff3220cd506001a01bc01a801020000109f02000cdb2ab70986209791eeabfb13a7bdf5b3fd08e3b3b5aef306b7e9fcbbff02f6bbe78fd101e0d78ad69775d8a488c935bfb3a6e7208cb8b0f10ad9bdbafb09c3c5dde1098a9995a10396c1f4cb0383b3878b01f3f4acad60000501ce0105069101faadc103000901ce01a3e1f703000601ce0193cb72d991269ddb1ffdd116f89d0e000701ce01bcf102000601ce01c71ff3220cdb06001a01ce019e01020000091206180a0c02040c07011818090a061016000704c501108f02000ce52ac1098613b6d6a5bec308eaa79cd6cd06bcf28cbfc102f8e2b49cef01e287ec91a976b4efbff735e9bea8d920a5d8cbcf0ae1f2eec509cb8596df0991abbf9f039981dcf50385e3eab501f5b49e9355000a01b30197b6ff03000901b301a7f5c903000501b30187fdf573b3af26bbe51ffdd1178aa30f000701b301bfcf02000501b3013ff91ff3210ce507001901b301108e01020000000cf92ad5098613d58785d3cf08f88eeba68106c782acc6c502fdafceb7ab01e4e9af87cd77ee86aed336bdd4acbd20d899818b0af2ddd5d909da8488db099fd0939b039e81adc9038ac5b18901f8b481df58000a01b601d1c9fb03000901b601b09ced03000501b60189d2c974e7eb26f7f91ffdd117aeaf0f000701b601c58b02000601b601dd1ff3210cf906001a01b601ef010100000fe702000cff2adb098613de95d5d9f908fca18fd7b706ca879cc8d302fee0aff2bd01e5d3b6ab8b78a5cd9cd536d6f4c79b20e7acaadd0af7e48e9f09dec3de8d09a3f4dfcd039fc19faf038bfc9fef01f9a792e9018af1938540e880ad25e382ed67000901da01b2dbeb03000601da0192af759dfd2789ff1ffdd117b9990e000701da01c6dd02000501da0140fb1ff3210cff07001a01da01e601020000010526071b0f04151a1207060c00000007190c0b2601010101250c1105030e24000a01b9010d832adf098613e49fb5de9508ff82d2cddb06cc8abcca8702ffd69bc4c901e69a90c2df78cad1e68136e7dfaeaf20f1b99be90afb9389a309e1c3c1d909a6e2bd9903a0c195f3038cf694b301f9f3f3c571cbfaab40e880ad248adef911d6c5f509a192ab05b4b0bf02c39ca3018abcf375c2892796831ffdd117c0b50d87f506b2dd03c7e901dfa574fb418f1ff3210d830ad10a910983038101e701a5694d372321150f0b07050301130fe1010101af002d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block22 (.nil))
      26 2093 0x4608090e011701181b0e07010c0000000f0102012c0475183011060301010e1f000a07c6010bdb29b709861dd389eccafb11e585f4acfd088b82d7e5f305f781fc8eff02d980f2ccd101cf80c4e1976cb791ddc931a4d9c1e71dc99c8df109edded9fb08e3cceae108aee1e2a102f6c4a3cb02e4f5f68b01e0dc95ad6692cfc35b000501ba01869ac103000901ba01eeccf702c39ca37cc2cb6bdee1239cdb1ffdd115919d16000701ba0199f102000501ba013ac71ff3220bdb07001a01ba019d01010000128102000be729c309861df1bacce08711f7a394b9d10893a7a0c8df05fd8bdc939b02dbe2b5c2f501d0d4d3a8936da69fb9cd31d799f7a31de7c2e19509f7ebcb8708eccc95c508b7aafb8502f9c4879702e7e3d3d701e2c2b7c166fba4ef64000501b701a98ca503000901b701f3caf302c39ca37dc2976bdee123c0e71ffdd115a6f116000701b7019d9502000601b701831ff3220be706001901b70112800200050dd8010bf329cf09861e8febacf5931289c0b4c6a5089bcbe9abcb068395bc97b702dec3f8b99901d2a8e1ef8f6e95ad95d13289daacdf1e85e9b4b90a81f8bc9308f5cbc0a908bff493e902fcc3eae302ead1b1a301e4a8d9d567e3fa9b5b000501b701cbfe8903000901b701f8c8ef02c39ca37ec1e36bdee123e4f31ffdd115bcc516000701b701a0b902000601b701bf1ff3220bf306001a01b701e501000507f2010bfb29d709861ea48bed839b1295d3f4cedd08a18eef989306879bfc9a9f02e0afcfddb101d3b6969eb76edfb6a8a932abaffb871e9a8396d10a88d6b29b08fbcb87c108c5cfcf8102fec3d7eb02ecc59aab01e5c29b8d68a9dde340e880ad22e39fa163000801ba0104fbf29702c39ca37f96eb6bf6f123fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01d30101000011bb02000c8729e309861ec2bccd98a712a7f194dbb108a9b3b7faff068da5dc9ebb02e39192d3d501d58aa4e5b36fcec484ad32ddf0b0c31eb8a9e9f50a92e3a3a70984cab2a508ce98e7e50381c3bbb702efb2f7f701e7a8bda16992b38f64000501e40186918503000901e40180f09303000601e40196b76ce39524a1871ffdd115e0d10e000701e401a5f502000601e401a31ff3220c8706001a01e401ba010200001e0201020d1f4d14040c010602040e0000000f0c04050e0304031830170118090a061028000b01e0018d29e909861ed1d4fda2ed12b0ffe4e1db08adc5dcacb50690aacca0c902e4c1f48ee701d5f4ac88f170868af2af32f790cba11ec7bd93c70a97e9dbed09898a87d708d2bdb497038383ad9d02f0e9e6dd01e89bceab69c6dde55a000501e00197c9f703000901e00183af9103000501e00180d69d6d99a724b38d1ffdd115ebbb0f000701e001a7c702000601e001c11ff3220c8d06001a01e001ad01010000160f0308070909130434011301010e00000073030b051611131632090c040c24000a08e2010c9129ed09861edbe59da9f112b789c4e5f708b0a79fa2d90692adeca1fd02e5b7dfe0f301d6bb86a0c570ab8fbbdb3387fbb2b51ed1ca84d30a9b98d6f1098c89eba308d5ab91e3038483a3e102f1e3dba101e8e8af8769e9cfc95b000501bc01a39ac303000901bc018583e503000601bc0180e16dbdb324bf911ffdd115f2d70e000701bc01a8d302000601bc01d51ff3220c9106001a01bc01a501000a02f4019729f309861eeafdcdb4b712c09894eca108b4b9c3d48f0695b2dca48b02e6e8c19c8501d7a58dc48370e2d6a9dd33a19bcd931ee0ddaea50aa09f8fb70990c9c0d508d9cfde950385c395c702f39aca8701e9dbc0916a9dfa9f5a000501b801b4d3b503000901b80187c2e303000501b80181c0c76df3c524d1971ffdd115fdc10f000701b801aaa502000501b8013cf31ff3220c9707001a01b8019901000505e7010c9f29fb09861eff9e8dc2bf12ccabd4f4d908b9fcc9c0d70699b99ca6f302e8d498c09d01d8b2c1f3ab71acdfbcb533c2f19bbb1ef4f790bd0aa6fd85bf0996c987ed08dfab99ad0387c382cf02f58eb38f01eaf581c96ae3dde75b000501bc01cbf4cd03000901bc018aec8b03000601bc0195cf6ebbdd24e99f1ffdd1168bf90e000701bc01acbd02000601bc019b1ff3220c9f06001a01bc01890101000001070081000ca329ff09861f89aeadc9c312d2b5b4f8f508bcde8cb6fb069bbcbca8a702e9ca8492a901d8f99c8aff71d1e485e133d3dc82cf1eff8481c90aaaac80c30999c8ebb908e298f6f90388c2f99302f688a7d301ebc1e2a56b86cfcb65000501bb01d7c59903000901bb018cc0df03000501bb0182c0936edfe924f5a31ffdd11693950f000701bb01adc902000601bb01af1ff3220ca306001901bb0111810101000010f302000cab2a8709861f9dceedd7cb12dec8f581ad08c2a192a3c3069fc2fcab8f02ebb5dbb6c101da86d0baa7729bed98b933f5b1d0f71f939de3e10ab189f6cb099fc8b2d108e7f4b291038ac2e69b02f7fc90db01ecdba3dd6bccb39365000501b801eee6b103000901b8018fea8703000601b801959b6fa881258dab1ffdd116a1cd0e000701b801afe102000601b801d71ff3220cab06001a01b801f201020000000caf2a8b09861fa7df8ddecf12e4d2d585c908c582d599e706a1c69cacc302ecabc788cd01dacdaad1fb72c0f1e1e534869cb88b1f9daad4ed0ab4b8f1cf09a2c8969d08eae28fdd038bc2dcdf02f8f6859f01eda884b96befa4f740e880ad23fab6fd11d6c5f509a192ab0591bedb02c39ca30183bfdf6fcc8d2599af1ffdd116a8e90d87f506b2dd03b0ed01dfa574fb3deb1ff3220caf0ad10a910983038101e701a5694d372321150f0b070503011310eb010101bb00310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block23 (.nil))
      24 2065 0x13bf02000b9f28fb09861cbb968be1bf1189f3d3edd90c99ae85859b07e1cbebf7d705d8d19bf9f302cb99a3fd9d01c6dbfbfeab688bcd91b52fa897b6bb1cb1daedbd09bb9ea4bf08b6d094ed0883f3e6ad02e7c5b1cf02d6d1a28f01d7dceac961000501d80147f4a3c320d7e1cd13cea0fb09e588a504d5d78b02c39ca377c4cf6bdee121e89f1ffdd114a4f90d87f506e1d30389bd01ec8b74fb389b1ff3230b9f3c001a01d801be0102000016080e220e0a13030215011a1402020115000c01ec01a7298309861ccfb6cbefc711968793f6910ca2858e9dc307e78ef1e49f05dcd7dbfcdb02cd84fba1b501c7e9b0add368d5d6a48d2fc9ed84e31cc5f4cfd509c1fc9ac708bccfdc850889cfa1c502e9c59ed702d8c58b9701d8f6ac815c000501ec0148a7b9ab20ef82e513dc9ba309ec83fd04d980b314000501ec0199d76bdee12280a71ffdd114b3b10e000701ec018bd502000601ec01c31ff3230ba706001a01ec01a701010000090b020e2301111f0e0a15030d090201100000002b0314040213052f010f0405180e090229000c03ae01ab298709861cd9c6ebf6cb119c90f3faad0ca6b0d2e9d707e9f0b4dac305dedafbfe8f02cdfae6f3c101c8b08ac5a768fadaedb92fdad7ebf71cd081c0e109c5ab95cb08bfcfbfd1088cbcff9102eac5959b02d9beffdb01d9c38cdd5c000601be018cccdf20fad3b112ec94f709efc1e904dad58713000501be01c49b6bdee1228cab1ffdd114bacd0e000701be018ce102000601be01d71ff3230bab06001a01be019b0100050ce5010bad298909861cdecefbfa8d119f95e3fcbb0ca8c6b58fe107eba19695d505dfdccbfee902ceb5dcdcc701c8d3b7d191698d9d928f2fe38d9fc11cd587f9a709c782d38d08c18fb1b7088df3edf702eb8590bd02d9fbf9fd01d9e9bd8b5d000601f00198e5992180bbd712efbec109f1a0df04dbbfb102c39ca378d9bd6bdee12292ad1ffdd114be9b26000701f0018da702000601f001e11ff3230bad06001a01f00195010100000401010301010116021816025a140915041b13031400000008011404176d0f140103140106151204102e000b07dd01b3298f09861cede7ac84d311a8a4b482e50caf87dc81ff07efb3bac78b05e2e1bc80f702cfe6be97d901c9bdbef4cf69c4e480912ffcadba9f1ce49ba2f909cc898bd308c5cf86e9089298baa902ecc582a302dbb2e8e301dadcce955c000501c10145bdaec72191f4c912f9bb9f09f6bdc104ddfeaf02c39ca37999a36bdee122a4b31ffdd114c98527000701c1018ef902000501c10138ff1ff3230bb307001901c10113850101000012e502000bbf299b09861d8c988c99df11bac1d48fb90cbc8aa9e6bb07f7d883a9f705e8eb9c859302d2c8818dfd01cb91cdbbcb6ab3f1dc9530aeedefdb1d82c1f69d09d695fcdf08ceceb1cd089ae1d38d02efc4e5ef02dea0c6af01dcc2f0a967000601bb0186c1a321b4e6ad138db4db0b000501bb01e2fcab02c39ca37a98ef6bdee122c8bf1ffdd114ded916000701bb01929d02000601bb01bb1ff3230bbf06001a01bb01e401000501bb01cb02000bc929a509861da5c0dcaba911c9da8499ff07fecbead1d105edf3ac88d502d4eece9b9b01ccc2aef6dd6b90bd93c330d8f8f1cd1d9be290fb09decbb0a908d68deacb08a1f3fd8b02f284ce9902e0d1a9d901de82e28f5a000601bb01c3bbc521d1efeb139e84cd0b000601bb018ffd02000501bb0183996bdee122e6c91ffdd114f0df0e000701bb0194fb02000601bb01ed1ff3220bc906001a01bb01ca01000501bb01c502000bcb29a709861daac8ecaeeb11ccdef49c8d07fffccc8ce305eef4fc89af02d5a9c484a101cce5dc82c76ba2ffb89930e1aea5971da0e8c9c109e0a2edeb08d7cddcb108a3aaebf102f2c4c9bb02e18ea3fb01dea992bd018af1938546cfd3ff21d7d89113a1ae976b000501ba01e7faa703000501ba0198bb6bdee122eccb1ffdd114f4ad0e000701ba0195c102000501ba0139f71ff3220bcb07001a01ba01c40102000012bb02000bcf29ab09861db4d98cb5ef11d2e8d4a0a90882de8f838705f0f89c8ae302d69fafd6ad01cdacb69a9b6bc88481c530f2998cab1daaf5bacd09e3d1e8ef08dacdbffd08a698c9bd02f3c4bfff02e28898bf01def5f39965a9fa9764000501e501e3a8dd03000901e501e9cefb03000501e501c2ff6bdee122f8cf1ffdd114fbc90e000701e50196cd02000601e5018b1ff3220bcf06001a01e501ba010200001111011504182d0201090f17010c010a010112000000090c04041501031304161a141d1929000c01e101d129ad09861db9e19cb9b111d5edc4a2b708848ef0be9905f1f9ec8bbd02d6daa5bfb301cdcfe3a6856bdac6a69b30facebff51daffbf39309e5a9a6b108dc8db1e308a7cfb8a302f484bba102e2c592e101df9ca3c765bbb3895a000501e101e9918303000901e101eab9a502c39ca37bd8a16bdee122fed11ffdd114ff9716000701e101979302000601e101951ff3220bd106001a01e101b5010100000f0e012f0a0d020a0b02310d0b010e0000000203030d0d1305130455203d030d0e26000a01be010bd529b109861dc3f1bcc0b511dbf7a4a6d30886f0b3b4bd05f3fd8c8cf102d7d09191bf01ce96bdbdd96bffcaefc7318bb9a7891dba88e49f09e8d8a1b508df8d95af08aabd95ef02f584b1e502e3bf87a501dfe984a365dea4ed40e880ad21f4e1cf11d6c5f509a192ab04ec8df902c39ca37c82e56bdee1238ad51ffdd11586b30d87f506b2dd03989f01dfa574fb3aa91ff3220bd50ad10a910983038101e701a5694d372321150f0b070503011312ab010101b400270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xfe3020f04121d12381503031302010c050200000fe11600050601bf0100050601b90100051f01b7021304051810070118181c121207020e050fb5020300000fa91a000506019901000506019701000506018b020100000f810700050601f90100050601f30100050601eb0100051f01d70209011a1918041728090f020402020e050ed5020300000ecf1a00050601cb0100050601c90100050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block25 (.nil))
      36 299 0x11b1021206010e222108340101010d04020204101400051601a90217060610071916020117013d09030e05020000119d021b1403040a01860e3307010a05119b02030000118d020100001185021304031602370b030338040505010101100511834800056601f50100050601ed0100053d01d502130303020f0a150213061601191816011200056c01d3020405060203020110091602120670070116021807060a0101180504000010cd2100052301c3020b0807181817011502012009040201090808120510c11800052f01bf0100050601b90100050601af0100052301ab02211118180902060501012e0103020e050101120510a90203000010a1020100001091021118270602710602181a0e0602010e05108f020300000ff3020100000fe902014500470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block26 (.nil))
      36 250 0x13e702020602040261590601110304242102010d050601141800054701e10100050601d50100050601c30100053b01ab0267090602173117120502240204030301100513a902030000139f020e030303012d111f2c0204010d010801012e00066801139902010000138902181c1e0e09080103031701180d0a011800073001e70100050601cd0100050601c9010005060105600112b9021a03071701181f010b02031627080301101400051a01af021a0301140a170a2004010118180e05030301121500051601a10205080c30184102030906040501020e0502000012831700050601e90100050601d70201000011bd02010900450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block24 (.nil))
      19 1811 0x507b6010ad728b309861b84f1cae2f7109cc493a1e10bcb9eb2aab307aff0b7a6cf05b496dbe0cb03eeb4e68e9102bad092b7c502a8d2f0bbd701bce3a4d4c30186ebbee0f962f0fae99d3ef6b6f1c12cf994f5d31afbf2f9e508fed0fdf70880d4949507d0bcd1d507cc9885a302d5c6dc8702c5bef0c702c48881e101ccf79dd101c3a5dd9101c2b881870192b0cc83018bbfc2c301920005078c015d93a4df58e2cd9f58b0ddc944a7df9b418cc9db40e880ad30e5c4812ebfebc11f86b6f512d0d49309e18dcd05f5c0f102d4d59571c7876c9bc760af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36fbb35b31eb3350ad75b001a01d601b9010add02020000000add28b909861b9489faedbd10a5d2e3a88b0bd1dfd99cd107b482dbd88505b79bcbe2d903f0cac8b49b02bc80f3f2d702a9f9c585dd01bdcdabf8810187b79fb19363a8c1d79f2d92b590b11b8b86a3b70983d7b6bd088593e9c707d4e19e8702d786cded02c6f5dfad01cdeaaedb018c8df28144ce8fc91f97efe712db8ff109e6cbaf05f8eabb02d694c77286ed6cd8ad60e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16fbb35d11eb3270add01bc001a01ea01a1010100003e081802080c041404182e020e0602031016000906e701158302000ae528c109861ba8aabafbc510b1e6a3b0c30bdab6e2b4f907b9c5e1c4cd05bba28be5c103f3bcf691d302bdeccb96ef02abd7e0bde501bedae0a7a963f2cae9f72db48aded91b9fa085cf098ab5acc5088b93b0df07dabcd99f02d986baf502c8e9c8b501cf83f093018cf6b1a94581a5b11faf90ff12e98a9909edf38705fda1f302d893df72dbf56da9b561adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c96fbb35f91eb3260ae501b1001901ca01158202000501ca01c102000af728d309861bd5f3cb9b9710cd9293c3c10bedfad78bd307c5fcced8ef05c4b0dbebeb03f9fe9d83f102c1feefc8a501c198f691e365999fb3fd2dffebaef31bccda82c50999c8d6970898d2b0f507e7aabeb502ddc690a702cd8e94e701d1dda3b1018ee1bfe345f4b6bb1fe3bbd51388bdb309feacad06879ed102dcd1f5749ba76edfe762cfe520eff71ffdd113dce108fbcf06b2dd02fec501dfa56fbb36d31eb3250af701aa001a01e301c00102000014050e0634180e061b01020a020901011016000503b301010700810000149f02000b8128dd09861bef9c9bace110dcaac3ce870bf8e7c2ca8507ccf0b680c905c9b8ebefad03fdcd9698d702c4a5bcd5c301c2c9d7ccf565f5eaebab2ea9f6b0e51be5fa9da309a1fe89e108a091e9f307eebce8b302e085f8d102cfbef89101d39d95976d000501c10146b4b1dd2080c5931399f6a509caf8bb04c99c9502cecfb37585d16bdee1218e811ffdd113eee70d87f506cfcd0381a301e79574fb37851eb3240b813c001901c101149e0102000013f102000b8f28eb09861c92d58bc5af10f1ccd3dce90c87fff2d4cb07d6c5e09ec705d0c49bf4a302c7c1f5b4ed01c4c1939fdb66f7baec852ee4ec99eb1c89a7a98d09ade2b8af08aad186bd07f8bceffd02e3c5d7bf02d2e9cfff01d5a9e7d967000601e7018df7f320a99f9d13b2acab09d790f504cf84bb13000501e7019abf6bdee121b88f1ffdd11488890d87f506d88303858d01e9bb74fb37cb1eb3230b8f23001a01e701f00102000006040302560a1001ad0102090409030e000000031d1315087601011816011a0c25000a04c1010b9328ef09861c9ce5abccb310f7d6b3e1850c8cabb7a0df07d9a7a394eb05d2c7bbf5d702c8b7e186f901c587edb7af679cbfb5b12ef5d780ff1c93b49a9909b191b3b308add0ea8907fbaacdc902e4c5ce8302d3e3c4c301d5f6c8b55d000601be01a7c2e720b4efe913b9a9bf09dacee104d0d98f13000501be01c5836bdee121c4931ffdd1148fa50d87f506dab703869901ea8f74fb37df1eb3230b9323001a01be01e301000601be019528f109861ca1edbbcff510fadba3e3930c8ec199c6e907dad884cffd05d3c98bf6b102c8f2d6efff01c5ab9ac39967af81da872efe8cb4c91c98bad2df09b2e8f0f508af90dbef07fce1bcaf02e585c9a502d4a0bee501d69cf8e35c000601be01b4a8a120bad88f13bce88909dcadd704d1c3b902c39ca376daa56bdee121ca951ffdd11492f30d87f506dbd10386df01eab974fb37e91eb3230b953b001a01be01dd01000501be010b9928f509861cabfddbd6f91180e583e7af0c92ecde92fd07ddb9c7c6a105d5ccabf7e502c9e8c2c28b01c5f1f4daed67d486a3b32f8ef79bdd1ca2c7c3eb09b697ebf908b290bfbb07ffcf99fb02e685bfe902d59ab3a901d6e9d9bf018af1938547cdf39520c6a8db13c3e59d09dfebc304d3988d02c39ca37784e96bdee121d6991ffdd1149a8f0d87f506de850387eb01eb8d74fb37fd1eb3230b990ad10a910983038101e701a5694d372321150f0b070503011313d1010101bb00230101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1361,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 207 0xfe302140102191404200306040318110709040404030114050200000fe11e00050601bf0100050601b90100052301b702290413081818060b0204011824050202030112050fb5020300000fa91e000506019901000506019701000506018b020100000f810700050601f90100050601f30100050601eb0100053c01d7020d041208054103010101151c0d040204010112050ed51800051901d10212073c0d0b060716021f0c0203010e050ecf020300000ecb1a00050601c90100050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1361,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block29 (.nil))
      36 294 0x11b10202040105120106246b110107181809020b03121600051801a9020b011c192c04011107120f08050101011005020000119d020a090f1c09180117012f120601010e05119b02030000118d0201000011850222070104020a0e160218180711080d130801120511834f00055a01f50100050601ef0100053701d5021105023c190406260801010514010e0510d30205010301010101190b0c01185e1a042b010207070504160504000010cd3200051d01c3020d2c126b151b1a0e020501010c0510c11200052b01bf0100050601b90100050601af0100051f01ab02010119160223060403290a0d05040e0510a90203000010a1020100001091020a0a311a040501012b05030d020302021005108f020300000ff3020100000fe902014300470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1361,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block30 (.nil))
      36 252 0x13e702082d2115020111071602020709070e1200054b01e10100050601d50100050601c30100053f01ab0210010105012d03180d04190512070a0705010101140513a902030000139f021a050e0b1713170501011619030708050232000650011399020100001389026d093218130201010104080b120709101900064a01e70100050601cd0100050601c90100050601bf0201000012b9022f0702181701070a040201181a0707050301121b00051801af0210080c2505140d041c03100802070c041200061801a102080906010a0e25231519020907050202100502000012831900050601e90100050601d70201000011bd02010900450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1802 0xfc702000dcd2b8709861492cb8fdae509948aefef8b06dbc3dac8f70386d8facfd901eab5affccf7ae58cf89137e891c29f21bebddaf90b94e9f3d309f8b2bee909dbd0c0d703a890eaa3039ec5c09d01f8dcf3ab73d685db3f98e0d323c49060001301b50181a369869f28f4cd08000701b501949502001101b501cd01001a01b501c601000501b501bf02000dd32b8d0986149bbccda6bb09988ff4cbd506debeef8ce9038885a6eec701eb9ce48f917b9ba2948f3880e0fdc121cda0cba70b99e0998d09fce3e3b709dff58d8903a9cbf6bd039ffcaf834f000601af0189898503001a01af01bfbd69869f2986d308000701af01998b02000f01af01210dd303001a01af01be010200000fb702000dd92b930986099c94f9a89f06e1ba83d0db0389b1d38db501ec8498a1d37bd1b7b08d3899b0b8e321dc83bbd50b9ed6bec70a8195888509e499d9bb03ab8782d703a1b39de94f000601ac01bc8caf03001901ac018dfdd769869f2998d909000701ac019e8102001101ac01d901001a01ac01b60100050a8c010ddf2b99098609a099fe84e906e4b59894cd038addffaca301ecebccb4957c87cccc8b38b1fff48521eae6ac830ba3cce4810a85c6acd309e8bea5ed03acc28ef103a2ea8ccf46000501ac0174ef8fd904001901ac018ebbf169869f29aadf09000701ac01a2f702001101ac01df01001a01ac01af010005068d010df12bab098609aca98c9ac706eda6d5e0a3038ee38488ed01efa1e8ebdb7daa8ca08538fbeea5eb22978efd8d0bb2afd4af0a92da9abd09f5ac8b8303b0f3b3bf03a78ed98146000601af018899d703001901af018ff6bf69869f29e0f109000701af01b1d902001101af01f101001a01af0199010005038f019302000df72bb1098609b0ae90f79106f0a1eaa49503908fb0a7db01f0899cfe9d7de0a1bc833994bde18d22a5f1edbb0bb7a5f9e90a978bbf8b09f9d0d7b503b2aebfd903a8c5c7e749000601e001bb9d8103001a01e001b4d969869f29f2f708000701e001b6cf02001101e001f701001a01e0019201020000041d051201181005010101050d0617060f01030114000000660d051e060b011810030202010e010930011230000b01d201fb2bb5098609b386e9b4ed06f29ecda6e1039182a391cf01f0ce958ac97e84afced739a4f2ddf922afdeb8af0bbaca92e50a9a81d7bf09fcbeb58103b3ab9d9503a9bfbcab45000601d201dd9f9d03001a01d201de9569869f29fefb08000701d201b9f302001101d201fb01001a01d2018d010100000f080d0821130f05011b18190c0000000704022f107c0618171602020c22000a06fe010dfd2bb7098609b4b395d3db06f39cfee8870391bbdcc6c901f0f0d190df7e96b6d88139ad8d9caf22b4d4dde90bbc9c9fa30a9bbce3d909fdf5a3e703b3e9cbf303a9fcb6cd46000501a60176eea0ab04001901a60190f2f369869f2a84fd09000701a601bbc502000f01a601200dfd03001901a6010f8b02000506e7010e892bc3098606f993a7efeb039494b584a501f2bfb9b5e37f82e18ffd39deac92f322d29abec50bc688ea970aa49facf50a86bebccb03b6dfe4a703acea949940000501ad0177d4a6ff04001901ad0191efa769869f2aa98909000701ad01c5b102001101ad018901001a01ad01fd01010000010700810ef302000e932bcd098606fe8b9fb6a90396b3d48d8701f3ebe5d4d17fdd84becf3a87b0cb8122eae9f9e70bcea3a8cd0aabc6e9f70a8dd0e6c903b997cdfd03af9af7c301bdcaa1f978a9acc53f98e0d35a000501a7019e838b03000d01a70192d6fd69869f2ac79309000701a701cdcb02001101a7019301001a01a701f201020000000e9f2bd90986078481c8be8d03998caccae301f5bacdf9d50180c9aef6cb3ab8cfc1c52388afdac30bd88ff3c10ab4a9b3930a9699ffad03bc8de6b103b288d58f01beaabe95798fb3993fb8ea8754000501a401a6e2df03000d01a40193d3b169869f2aeb9f09000701a401d7b702000f01a4011f0e9f03001a01a401e5010100000edd02000ea72be10986039af2929ecb01f6c4be92ad018191cb9bf33ad9b9bb9d239c88f0ab0bded8a5b90aba95e3fb0a9bf5bac503be87a1a903b3fcbe9701bf95b2ed79d3b7d13fdcbbcf51000501c901b0bee703000d01c90194a6a969869f2b83a709000701c901ddff02000f01c9011e0ea703001a01c901dc01020000080f09210e2402042b010404030c03010102120000001e0c0519050a0801181305181701040e010202021430000a019c010eb72bf109860182a283e6c33b9b8daecd23c3bb9bfb0bebe989a90ac5eec5cb0aa7acb0f503c1fa979903b7e490a701c0eb9c9d7adbc0c140a3dedf1cdcdabd11c3f6f70983c4d5048d9f9b02bb92dd0195cc9969869f2bb3b71f97af12dae90beb8f069ea302eaed01d9db728533eb1f8d1c0eb70aaf0a910983038101e701a5694d372321150f0b07050301130ecb0101019200330101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block32 (.nil))
      30 2564 0x118d02000ccd2a8709861f8dd6e1cdd312d580ede1e508bdf4e0b88b069caaf9f5f702e9fca092d901d997acf1cf71e1c8a39133daf2a79f1f83aafdf90aabe3d4d3099aecb1e90980998dd70388f9bba3038088af9d01ebe2bd955b000a01bd01dcbfc903000901bd018d9baf03000501bd0182d2a371dae725f3cd1f97af16defb0f000701bd01b98702000601bd01811f8d220ccd06001a01bd018c0102000001070081000cd32a8d09861f9cbec8a18d12ddf2abadbb08c1f9e594d5069fa68eb9e902eba8ccb1c701d9fee184917297ddbf8f33f3c1e2c11f928deea70ab0d9fa8d099f9dd6b70984bdda89038ab4c7bd0381bf9e8301ecd2de8b61000a01bc01edc002000a11df018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001901bc01118102000502f501ff02000cd52a8f09861fa1b6bfe7cb12e0edbff1ad08c3a691b3c306a0a4bffb8f02ebe285e6c101daa19d8aa772a9e4c8b933fbdca0f71f978493e10ab2ac86cb09a0d8e2d10985f4c8ef038af2f69b0381fc98a501ecf893dd5a000a10a301f396b103000901b90190ba8703000601b901a59b72a2ff268bd51f97af16edb30e000810a3019f01000601b901a91f8d220cd506001a01b901fe01000507b7010cdb2a9509861fb09ea6bb8512e9defdbd8308c7ab96908d06a39fd4bf8102ed8eb285af01db88d19ce972dff9e4b73494abdc991fa5e7848f0ab7a2ac8509a58a879f098a9995a1038cae82b50383b3878b01ede8b4d357000a01bc018497bf03000901bc0192f18903000501bc0183e3b572d991269ddb1f97af16f89d0f000810a001f101000601bc01c71f8d220cdb06001a01bc01f301000507b101e302000ce52a9f09861fc8f5fc9bbb12f8c6e490bd08ce88f3aab306a897cc85bf02efadd18e9101dcb4fdbbd773ba9d938934bdb094a71fbeb6bfb10abfbceabb09acb1c4a10991abbf9f038ee5ec8b0385e3eab501efa3c0ed5a000a01d601a0c48103000901d60196f7b703000501d60184cb8b73b3af26bbe51f97af178aa30f000701d601bfcf02000501d6013ff91f8d220ce507001a01d601e20102000008011107170118641103131c010f02060101121800070bdf0110c102000cf92ab309861ffaa5a7dca7139696b1b7b108dbc4addeff06b287bb92bb02f3ec8f9fd501df8dd5f9b374eee3f0ad358fb984c31fefd5b5f50acff1e7a709bb80bea5099fd0939b0393d5bfb7038ac5b18901f299d9a15b000a01b601d99d8503000901b6019f849303000601b6019ab774e7eb26f7f91f97af17aeaf0e000701b601ab9902000901b601220cf903001a01b601c001000501b601b702000cff2ab90986139f87ef838708dfc9b2bbc906b582cfd6ad02f598bbbec301dff58a8bf575a4f98cab35a888bfe51ffeb8a6a30ad4e88ce109bfb1e2f309a3f4dfcd039590cbd1038bfc9fef01f389fa9754000a01b601ea9e9303000901b601a1bb9503000501b60186d8d1759dfd2789ff1f97af17b9990f000701b601acdf02000a01b6010cff02001a01b601b60102000010b102000d832abd098613a4fe988aeb08e2a28af9a506b6ffb2d8f902f68baea8b701e0ba8298a175c9879eff35b8bdbcd12088a4f1970ad88ca5dd09c2a7fba709a6e2bd9903968da98d038cf694b301f3d4e5bb5a000a01b3018adef903000a01b3018ac102000601b301828d75c2892796831f97af17c0b50e000701b301ade302000b01b3018301001a01b301b001000602e901852abf098613a7f9accedd08e3ceb7989306b7fde49a9f02f6c4e7ddb101e0dcbe9eb775db8ea8a935c0d7fb87208d9b96d10ad9deb29b09c3e387c109a899abff0396cbd7eb038db38ed501f3fa9b8d50000a01b60190a49f03000901b601a3f29703000501b6018796eb75d48f279c851f97af17c4830f000701b601aea502000b01b6018501001a01b601ad01000502e9018902000d9d2ad7098613cbbfa2fdb508f3e2ca8abb06c3eab6a9e702fbf698d8e901e3fa8ee8bf77b3e398a136a395e88f20c8a6d8890aedb7c88309d5a899f909b9abddc7039cb888d303938ec9ed01f7bb9ee554000a01b301d2e3e703000901b301adce9f03000601b3018fd377acd727e49d1f97af17efab0e000701b301b4bd02000b01b3019d01001a01b3018801000602e901a12adb098613d1b5cc859908f6bba2c89706c5e799acb302fce98bc2dd01e4bf86f4eb77d7f1aaf536b3cae4fb20d293a2fd0af0dbe0ff09d89eb2ad09bc99bb93039db4e68f039488beb101f8868a8950000a01b601ddeeb303000901b601af9dcb03000601b601b98f77d0e327f0a11f97af17f6c70e000701b601b5c102000b01b601a101001a01b6018301010000108102000da32add098613d4b0e0c98b08f7e7cee78506c6e5caedd902fda2c4f7d701e4e1c2fb8177e9f8b49f36bbe5a3b120d789c8b70af2adedbd09d9d9bec709bdd0a9f9039df394ed0394c5b8d301f8abbfdb5a000a01b301e3b3d903000901b301b085a103000501b30189cded77e2e927f6a31f97af17fa950f000701b301b68302000b01b301a301001901b30110800200050682010dad2ae7098613e398c79cc508fec5ac81ab06cbddc2b49702ffc1e480b901e68def99ef78c49be2f136e4e9dbbf20efd983d90afac8abf309e180fbc909c4e2d3f703a0aafec30396f69bfd01f9e6cbf551000901e70124ff8e9704000901e701b48bcf03000501e7018ab5c378bd872894ad1f97af188c9b0f000701e701b8cd02000b01e701ad01001a01e701f101010000150518100701180f060318040f050f03020101010101160000004d131206050a0913020101010c2202191030000a04a2010db92af3098613f4fbc2b3f10986cfb5babf06d1d3ebbbfb03829abcbe9501e7dcd7bef379b0c69aed379688d283218d9ee4b50b84b4f6e709e9e3c4e509cdabecdb03a3a196f70399e3f9c901fbc78de151000a01b601f7efd703000901b601b8f9d303000601b601b1f779a9ab28b8b91f97af18a1ef0e000701b601bbd902000b01b601b901001a01b601e1010100000fdf02000dbb2af5098613f7f6d6f7e30987fbe1d9ad06d2d29cfda10382d3f5f38f01e7ff93c58979c2cda497379ea390b921929589ef0b868783a509eb9ed0ff09cee2dbc103a3dfc5d5039aa0f3eb01fbecc3b30187b585fb3f98e0d323fd9bf567000801b50105b9e1a904000501b5018bc6d579bbb128bebb1f97af18a5bd0f000701b201bc9b02000901b201210dbb03001a01b201de010200000fd102000dc52aff09861486debdcb9d098ed9bef3d306d7ca94c3df0384f394fbf101e9abbfe3f77a9cf0d2e937c7a7c8c721aae4c5910b8ea1c1db09f2c68e8109d5f585bf03a697afab039cd1d79501bdcaa1f9739281a33f98e0d31cdcdabd119e838b0983c4d5048d9f9b02bb92dd018caeab5bb7b328dcc518b7c30d87f5069ea303bee501d9db728533eb1f8d200dc50aaf0a910983038101e701a5694d372321150f0b07050301130fd0010201b500390101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block33 (.nil))
      30 2567 0x601bb01e729a109861d91f290c2f911bdf7d6dbaf07f99f9092a105e9fd9cf3e502d38ab0868b01cbb9b6b6ed6ac8dfc7b330b8abb7dd1d889a87eb09d888d7f908d0a6c3bb08b7aafb8502f08cebe902e7e3d3d701dcee8dbf64b286915a000501bb01bbacdb03000901bb01e3f48d02bb92dd7ab0e96ac2b523c0e71f97af15a6f109d7bf069ea3039d951f000601bb01831f8d220be706001a01bb01e9010103000706a8010bf329ad09861dafc1dde9ed11cfdad1f2db0881a999cbb505eff3c5fbc902d5e388c3e701cd889edbf16bb589ffaf30e9caaea11da5dfe8c709e1f5a2ed08d9898cd708bff493e902f383849d02ead1b1a301dececfab65988ce55b000501b901ddaef703000901b901e8e29102bb92dd7bad9d6baed923e4f31f97af15bcc509e1ab069ea303a0b91f000601b901bf1f8d220bf306001a01b901cb0101000012b902000b29b509861dc3a1bc83e511dbc7a482a30886dacac6ed05f3ed8c80e102d7c8ee97cf01ce928ef4c96bfda6a4d7318ab4a7f91db9b8feaf09e8bdd4e508def5bdbf08c5cfcf8102f4fcbf9502ecc59aab01dfe4a5f365dc919d3f98e0d321f485df6b000901ce01ec80e903000501ce0180956bf6f123fcfb1f97af15cafd0e000701ce01a2d102000501ce013be71f8d220bfb07001a01ce01b8010200001a031f05130406221a1a1810000904f101129d02000c8729c109861de0f189aad911edaa9f99cf088ee4d4808105f9e3b588c502daa1c6d5ab01cfe0f799cd6ce9d0dcd331bbd39ebd1dd6fedf8b09f2aa9fd908e7d886db08ce98e7e502f7f2d7c902efb2f7f701e1c4e7df66c297f15f000501ba019687fb03000901ba01f0eeed02bb92dd7cfcc96ce39524a1871f97af15e0d116000701ba01a5f502000601ba01a31f8d220c8706001a01ba019c01000501ba018f02000c8d29c709861defd8effe9311f69bdce5a50892e9d8dccb05fcdec9ccb702dbcdf2f49901d0c8abac8f6d9fe5f8d131d4a2d9df1de5e1cfb909f7a0c59308ec89aba908d2bdb49702f9ade3e302f0e9e6dd01e2b588d566f59b9b5e000501e901a7898903000901e901f3a5ef03000501e901bae36d99a724b38d1f97af15ebbb0e000701e901a7c702000601e901c11f8d220c8d06001a01e9018e010200001206151b180414181601010508080301100000003f041d0f08010f091304011718010e0b102a0005010107038b0100000c9129cb09861df9c8df8b8f11fc9285ed890895c2b19aa705fedbaccf8302dcc0e5de8d01d18da3b8bb6dc3f48ba531e4d7d6cb1defce9aad09fac4de8f08eeffc3dd08d5ab91e302faaac19f02f1e3dba101e2fff3f967979db75d000501ce01b2b4bd03000901ce01f4f59b02bb92dd7de49f6dbdb324bf911f97af15f2d716000701ce01a8d302000601ce01d51f8d220c9106001901ce011285010100001f03020b081d2902021932010c1300070d990111f902000c9729d109861e88b0c5dec9128583c3b8df0899c7b5f6f10681d6c192f502dded91fcfb01d1f4d7cafd6dfa89a7a331fda791ed1dfeb18adb09ffbb83c908f3b0e8ab08d9cfde9502fbe5cdb902f39aca8701e3f094ef67caa0e15f000501bb01c3b5cb03000901bb01f7ac9d03000501bb01a2b96df3c524d1971f97af15fdc10e000701bb01aaa502000501bb013cf31f8d220c9707001a01bb01f801000a07a9019f29d909861e9c90a3f8c11290f095c8a7089ef8e6f2a90685d087988d02dfd2f7d0e301d2fec7e3d56ec2a5cccb329e918bc51e928aa0c30a8683b5c108f99d999308dfab99ad02fddf88b102f58eb38f01e585ebb7688ea5995a000501be01da8cb303000901be01facaf502bb92dd7ef5b16ebbdd24e99f1f97af168bf916000701be01acbd02000601be019b1f8d220c9f06001a01be01e7010103000605ee0111df02000ca329dd09861ea6809385bd1296e6bed08b08a1d1bfb0850687ccea9ad902e0c5eabad701d3c3bff0816ee6b3df9f32aec688b11e9bf6ebb70a89a7cebd08fc93b1c708e298f6f902fedbe5ed02f688a7d301e5d0d6db68b0a7b55f000501ba01e5b7e703000901ba01fc9aa103000501ba019eed6edfe924f5a31f97af1693950e000701ba01adc902000601ba01af1f8d220ca306001a01ba01de01000501ba01cf02000cab29e509861eb9dff19fb512a2d390dfd308a782f0abbd068bc6b09ff102e2abd08ebf01d4cdb088d96faed084c732cfb082891eafd0819f0a8ff080b50981ffe2af08e7f4b2910380d5a0e502f7fc90db01e6e6ada368f4abed3f98e0d322fc8ecf66000801ba0104ffb8f902bb92dd7ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001a01bb01ce01000501bb01c702000caf29e909861ec3cfe0acb112a8c9b9e7b708a9dbc8e999068dc393a2bd02e39ec2f8b301d592a895856fd2de979b32dfe4fef51eb9bccc930a939499b10984f5fae308eae28fdd0381d1fea102f8f6859f01e7b198c76996ae895e000501bb0187ba8303000901bb018188a503000501bb01809ba16fcc8d2599af1f97af16a8e90f000701bb01b0ed02000501bb013deb1f8d220caf07001a01bb01c60102000011ab02000cbd29f709861ee697a599e312bda7c9c2d508b391fec19b0694b7edebc702e6b0d4eb8901d783ccc09f70d18fd8c133999eb3ef1edbf8d2a90a9ed2f0e3098f93d09908f4e297a7038586c5b302fca0dd8d01e9b790856a8db5eb64000501bc01af91f903000901bc0186ddff03000601bc01acb370cab725c3bd1f97af16c28b0e000701bc01b4d702000601bc01b11f8d220cbd06001a01bc01aa0102000001070081000cc129fb09861ef08794a6df12c39df2cab908b5ead6fef70696b4d0ee9302e7a3c7d4fd01d7c8c4cccb70f59deb9533a9d3b0db1ee5e59d9d0aa1f789df099289e8cd08f7cff4f3038683a2ef02fd9ad1d101ea81fba96aafb88765000501b901babdad03000901b90188adab03000501b90181d5ef70eec325cfc11f97af16c9a70f000701b901b5e302000601b901c51f8d220cc106001a01b901a301010000000cc72a8109861efeeefafa9912cc8fb0968f08b9efdbdbc10699afe5b28502e8cff3f3eb01d8aff8df8d71abb3879333c2a2ebfd1ef4c88dcb0aa6edaf990996bb8d9b08fbf4c1a50387beaf8902fed1c0b701eaf29c9f5d000a01bc01cbbebb03000901bc018ae4ad03000601bc01948971a4d525e1c71f97af16d4910e000801bc01b501000601bc01e31f8d220cc706001a01bc019701010000119502000cc92a8309861f83e6f2c0d712cf8ac4da8108bb9c87faaf069aae96f3ab02e989ada8e501d8d2b4e5a371bdba90bd33cabdaab31ef9beb3850aa8bfbbd70997f699b508fdabb08b0387fcdde702ff8ebad901eb97d1f10187b585fb3f98e0d323d19495119e838b0983c4d5058bcc8302bb92dd0182a8e771b6db25e7c91f97af16d7df0d87f5069ea303b7fb01d9db72853eed1f8d220cc90aaf0a910983038101e701a5694d372321150f0b07050301131194010201bf00390101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block34 (.nil))
      23 2056 0x50301140203260a5e170201142801010a01120000000404192d1707101b0214042100090b830173020102161109111a02030e0a18180f000d0cd501a728e109861bf3f49ef3b910df92c5deef0bfae8d6b1bd07ce9488b6e105cab0eccaa502c4dc82e7cb01c2eab4f1ad6686fd9cf32eb1dbea9d1bead0d9ab09a3c5c8b908a1c3bcfb0889cfa1c502e0c194a902d8c58b9701d3c0d8ff6091e2d160000501d60185f69b03000901d601c9fecd03000501d60199a969869f2280a71f97af14b3b109a2ff069ea3038bd517000601d601c31f8d230ba706001a01d6019f01010000180913081816110918180313021200090e9501149302000bab28e509861bfde48e80b510e588eee6d30bff86aac9a907d0ece0f4bd05ccadcfccf102c5cef5d1bf01c3afacfdd966ab8bafc72ec290e7891bf4bda49f09a6e9e1b508a4b9d5af088cbcff9102e1bdf1e502d9beffdb01d48bc4a360b3e4ed65000501c00191a1cf03000901c001cbcdf903000501c001c2e569869f228cab1f97af14bacd09a6a3069ea3038ce117000601c001d71f8d230bab06001a01c0019201020000148d02000bad28e709861c82dc85c6f310e88483aac50c819594d59f07d2998d93ab05cdac818e9702c688af86b901c3d1e983ef66bd92b8f12ecaaba5bf1bf9b3c9d909a8bbedf308a5f4e1c9088df3edf702e1fca0c302d9fbf9fd01d4b0f9f560c4e5fb6a000501c40196f7a903000901c401ccb5cf02bb92dd75d7c369869f2292ad1f97af14be9b09a7f5069ea3038da71f000601c401e11f8d230bad06001901c401148c02000901c401fb02000bb328ed09861c91c3ec9aad10f0f5c0f69b0c87c1d2f98107d69e91eff505d0a795d28902c7b4dba5a701c4b99d96b166f3a7d4ef2ee2fae0e11c8896ba8709adb293ad08aaa68697089298baa902e3b7acdd02dbb2e8e301d5a19aeb60f7e9a564000501c401a7f8b703000901c401ceecd102bb92dd7695dd69869f22a4b31f97af14c98509aceb069ea3038ef91f000501c40138ff1f8d230bb307001a01c401fa010200000107008113d702000bbf28f909861caf93b9c1a11182d8bc8dc70c949acfc0c507dea89ba98905d69dbed9ed02ca8db3e38301c68885bbb567dfd28ceb2f9499d7a51ca5dc9ae309b79edea108b388cfb3089ae1d38d02e6adc59102dea0c6af01d781dcd761ddeff96e000501bd01c9fad303000901bd01d3dad503000501bd01929169869f22c8bf1f97af14ded909b6d7069ea303929d17000601bd01bb1f8d230bbf06001a01bd01d601000509cd010bc9298309861cc7eb8fa1d71191c0a2e1810c9ee4e1fc9307e585f8c3af05db95b6a0ab02ccacd2ebe501c7b4b1daa368b9f5bbbd2fbd9e8fb31cbeabd68509bfb99cd708bab08cb508a1f3fd8b02e8e5aee702e0d1a9d901d8bce8f162b2f5bf61000501bd01e6a79503000901bd01d7e18302bb92dd77f9e769869f22e6c91f97af14f0df09bef1069ea30394fb1f000601bd01ed1f8d230bc906001a01bd01b901010000000bcb298509861ccce386e8951194bbb7a4f30ca0f3cc888907e6b2a4e29d05dc93e7e1d102cce68ca0df01c7d6ede0b968cbfcc4e72fc5b8cde91cc3a1fbbf09c18ba99508bbeb98cf08a3aaebf102e9a3ddc502e18ea3fb01d8e29ec362c3f6cd67000501d401ebfcef03000901d401d8c8d903000501d4018ec569869f22eccb1f97af14f4ad09c0c3069ea30395c117000501d40139f71f8d230bcb07001a01d401b301010000100602020e1c54080c1501010c12000804ff01a902000bcf298909861cd6d2f5f591119ab1e0acd70ca591a09ff507e98afd9ff905de90cae49d02cdd8ff8ad301c89be5ece568f08ad7bb2fd5edcad51ccd8ec6b309c4afc29108bee1b18308a698c9bd02eaa0bb8102e28898bf01d9ad89e762e5f8e964000501e901f7a8a303000a01e901988502000501e901b88169869f22f8cf1f97af14fbc909c3e7069ea30396cd17000601e9018b1f8d230bcf06001a01e901a80102000003172b065a190203110c13030b0b0e00000020010512010f090f040401181b090c011028000a04da010bd1298b09861cdbcaedbbcf119dacf4f0c90ca7a08aabeb07eab7a9bee705df8efca5c302ce92b8bfcd01c8bea1f2fb698291e0e52fde88898b1cd284ebed09c681cecf08c09cbd9d08a7cfb8a302eadee9df02e2c592e101d9d2bfb962f6f9f73f98e0d320fcfdfd69000901c001daffdb03000501c001ccdf69869f22fed11f97af14ff9709c5b9069ea303979317000601c001951f8d230bd106001a01c001a301010000139902000bd5298f09861ce5badcc8cb11a3a39df8ad0cabbddec3d707ed9081fcc305e18bdfa88f02cf85aba9c101c98399ffa769a69ff3b92feebd85f71cdbf1b6e109c9a5e7cb08c392d5d108aabd95ef02ebdbc79b02e3bf87a501da9daadd6398fc936a000501d60188a9b103000901d601dccf8702bb92dd78f69b699fff238ad51f97af1586b309c8dd069ea303989f1f000601d601a91f8d230bd506001a01d6019801020000040f0419100719120517110d14010e14000701c501138902000bdb299509861cf4a2c39c8511ac94dbc4830cb1ea9ce7b907f19586d98d05e486f3ec8102d0b1d7c8af01c9eace91e969dcb58fb730878cc1991cead4a78f09ce9c8d8508c7c3fa9f08aee1e2a102ed96d3b502e4f5f68b01db8dcbd363cbffbd3f98e0d32199aabf119e838b0983c4d504df868902bb92dd79b4b569d691239cdb1f97af15919d09cdd3069ea30399f101d9db72853ac71f8d230bdb0aaf0a910983038101e701a5694d372321150f0b07050301131388010201be00290101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0x10830200050601f50100051e01e3021b0b0409181818041003010d03010503101300054a01e10100050601d30100050601c90100050601c10100050601b90100050601b101000506019b010005060195020100000f8f0202010302010114140714055f181924010a021a00051a010f8d02781c0f011c1302010119040f040e0604010112050200000eff1c00052101f502671019170117011701280701070d040110050ef3020300000ee71c00050601df020100000ecd0239081f1808100f080127040103010904040501021405021f00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block36 (.nil))
      36 185 0x11eb02260a0414150201130515032e0209080102020102140511e91b00054d01e10100050601d10100050601c90100050601ad0100050601a501000506019b01000506019701000506018f02010000118502270105021504080f011c1201010414181702120511830203000011812400050601f70100050601e50100051d01c3020219190212057933090309010c0510c10203000010b91800050601b30100050601af01000506018b02010000108502010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block37 (.nil))
      35 345 0x14a3023e0a2409020f21160311090c04030301100514a10203011221107408102101110502010e050400001497020e184b01030315030e17030502020e0514930203000014914600050601fd0100050601d90100050601bd0100050601b70100053301ad021218061106100305312505070c0513a90203000013a702090931131e010219180c010503040e05020000139b02010000138b020f040401042b01280718011a0a0203040202120513894b00051b01ed0207031811043018020513011302010201100512eb1600051701cf02220e0a18113201030106050e0c0512cd1200051f01bb0100051f019f0205131408061301110433021102040e05129d020300001291020100001289020908011703041818780f09120610070210051287020302052a05010e0e100319180d080202100504000011fb021a010c0d1701181503041411060103110401120511f902036600450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block35 (.nil))
      26 2514 0x16eb020004000601dd011a9fcf8a9ccf0fdfe2d2f7c90b9feb84b0eb0794a19a87e7059ff69bd2c303dff981baf924000601b901029ffbe7a3af06000601b3010182f2bacaa106000501ad013d8adfcda905006901a801280ad103001a03c701ea010bbf024edeed9ed5ed0ad1288b098602b1b5de82cd01b7a09ee7fb5ffecd8be52bd0e8ee8b1a96f28eed08dcfbafcf07e2d6b09d07cc9885a302cbc7badf02c48881e101c6f7d6b94a000603de01a7f2931e9290fd128af0cb09bcc7950f0005029f01cad99d6e9ddf6bdee15ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951eb31f0ad12a001a03de01b5010400001405011a1007030e200119260702010110160009078b0116cf0200040006029e011aaeb6f0f0890fe8d490c39f0ba697c2d4cd0798a69ee4b105a2f1b096b503e287ebc6ef24000601fa0102a19ea6f7a906000601f4010183bca8fc8706000501ee013dad9bd3bf05001901e90107b3f3a9dd05000a01e40102bbfbe39f05000601df01c3a5dd9101bdcaa1f9018edcc2fd018bbfc2c313000501cb015ae9b6a158e2cd9f56968fb70c003c01bf01310ad703001a039a01ce01010202020101020307090d0201480b06040220090106010118054f8ba4d2d09b0ad72891098602b2e28aa1bb01b887d2fabd60b4e2a7e32be9b8a9ad1aa5d4ff9b08e1f1d58907e787d4eb07d0bcd1d502cd82c6f902c5bef0c701c7e7f7af61000601db01cda7e51ea3928b12958aed09c1f3b30f000501db01cc93eb6edbf96c9bc760af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31eb31f0ad72a001a038301a70104000016b5020009000601dd011abd9ed7c3c30ff1c5ce8ef50bacc480f8af079caba3c0fb05a5ecc4daa703e496d5d2e524000601b90102a2c0e6cba306000601b30101848697aded06000501ad013dcfd7d9d505006901a801280add03001a03c601b4010b9f024fb7dc86cac90add2897098602b48eb6c0a901b8ef878cff60eaf7c3e12c8287e4cf1ab4b7efc908e6e7fac307ebb8f9b907d4e19e8702cebdd39302c6f5dfad01c8d898a54a0005029e0142f2ddb71eb49399129fa58f09c79fd1100005029e01cdceb96f9a936cd8ad60e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11f8d1f0add2a001a03c0019a010400002f29031309011305131d020b0106130006140110042f021b150e071703010f040104011011000808890102102129031d0413010c0804010e0e000c0eb3010601dd011ad0feb5ddbb0ffdb2a09ebd0bb4ffa9a88707a1dcd4bcb305a9e68adfbf03e6ffe38dad02b5f49c949102a499bbbb9b30000601ad010184e8d59af506000501a7013dfdd2b79d05006901a2012801001b01a2011691010b8f024ff2fba198b10ae5289f098601b9f8f7a5d761b393e9892ca2f1dea71ac89185b108edb0acbb07f1a5aaa107dabcd99f02d0b78e8b02c8e9c8b501c9edeeed45000604e201a4cfcf1ecaea8112acf2e709ceaff905dfabd902cfc7a16fed8b6da9b561adaf20b9e51f97af13bca308eced06bee102f9cf01e2c9728535f91f8d1e0ae53e001901cf010b8801030000000af728b109861afdb5e9d7e9109886d981bf0bc884e493ad07adebe2d29105b2d7c8ab9503edaca1b18f02b9f9a0f0db02a880fab78901bcaf93dd9d0186c6a0b0a762d5d3bd832cece0908d1af4b9d6bb08fc939ce907feb9988b07e7aabeb502d4e8b2d902cd8e94e701ccbed1cf5cf9c88142cfd0fb1efdedab1295dbf30186000501c901b6c6bd02bb92dd71a7d969869f20eff71f97af13dce10d87f506c9cb02fec501e5c3728536d31f8d260af72b001a01c901c901000606b1018128bb09861b968dbfb89f10a6eebfd4f90bd2cef6cefb07b4c9bfecb705b7cfbff1d303f0efd29aa902bc98bff9bd02aa8fe4c2ff01bddbbffc8b63aff6ebd52d95e4c89b1b8d8991dd0984addb9f0885e0d58d07eebce8b302d7a09caf02cfbef89101cdf9dde95dcecdc7438ccb9d1f9a99ed12a6abe578000501c701bacceb02bb92dd728faf69869f218e811f97af13eee70d87f506cfcd0381a301e795728537851f8d250b812b001901c70115a30101000014f102000b8f28c909861bb8d584a5d110bbcccfb0970be1b6dda2b507bdfff5c4b905bec49abadd03f5e7c9e0e702bfaad1ec9301bfcce4a7a564aea8acfb2dcf9dfd951bafc597f3098fecb2d1088ffeaac307f8bceffd02dad4e3c102d2e9cfff01cfffd5a76d000601dd01e1f6b31fc1f1e312bdceeb0b000501dd01c0a2c503000501dd01a0c169869f21b88f1f97af148889098fa7069ea303858d17000601dd01cb1f8d240b8f06001a01dd01f001020000050819180e21010c080319020c0b0e14000704f80114e302000b9328cd09861bc2c4f3b2cd10c1c2f8b7fb0be5d4b1baa107c0d8ce829505c0c0fdbda903f79c90be8b02c09dc4d68701c091dcb3d164d2b6bfcf2ddfd2fa811bb9b1e2e7099390cbcd0892f4c2f707fbaacdc902dbd1c0fd02d3e3c4c301d0cac0cb67000501c40143faa7a71fcd9d9712c4a1ff0c000501c401c1f1f103000501c401c9fd69869f21c4931f97af148fa50992cb11000501c4019901000601c401df1f8d240b9306001a01c401e201020000000b9528cf09861bc7bceaf98b10c4be8cfbed0be7e39bc69707c284faa18305c1bfaefecf03f7f6b3ecdd02c0d6fe8b8101c0b498b9e764e4bdc8f92de7edb8b71bbea888a10994e2d88b0894afcf9107fce1bcaf02dc8fefdb02d4a0bee501d0eff69d0187b585fb4486bfe11fd2f2f112c7cbc97a000501c301c2d9c702bb92dd73dedb69869f21ca951f97af1492f309949d069ea30386df1f000601c301e91f8d240b9506001a01c301db01000503b0010b9928d309861bd1acda868710cab4b683d10bec80efde8307c4ddd2dedf05c3bc92819b03f9aafaca8102c1c9f0f4f501c0f990c6936588cbdbcd2df8a2b5a31bc894d395099886f1870897a5e7c507ffcf99fb02dd8ccd9702d59ab3a901d1bae1c15f9adaef67000501ed01de9ea503000901ed01c4a8f303000501ed01889769869f21d6991f97af149a8f0997c1069ea30387eb17000501ed0137fd1f8d240b9907001a01ed01cd010100001501040f0917010a0d15011b170e0105050112000000150405290712091a121918010c28000701c801010700810000000b9f28d909861be094c0d9c110d3a5f3cfa70bf2adae81e507c8e2d7bba905c6b7a6c58d02c2f69d93e301c1e0c4d8d565bee0f7cb2e90f1f0c51bd6f7c3c3099cfd96c1089bd78c930883f3e6ad02dec7d9b102d6d1a28f01d2ab82b75fcdde993f98e0d31fef9fb3119e838b0983c4d504c6dff502bb92dd74c6b169869f21e89f1f97af14a4f9099cb7069ea30389bd01d9db7285389b1f8d230b9f0aaf0a910983038101e701a5694d372321150f0b070503011314b9010101c1002b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1327,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0x10830200050601f50100051e01e3022c01040c170606082210070402010101101300054601e10100050601d30100050601c90100050601c10100050601b90100050601b101000506019b010005060195020100000f8f02190b141714160707260309070215000616010f8d02141e0204180410040b06370909070e050200000eff1800051f01f5020b0d042b08220402010f0915011b0e050ef3020300000ee71a00050601df020100000ecd020b01301318040118170103060d0101011005021b00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1327,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block40 (.nil))
      36 213 0x11eb020d06011813051533400818230b030e0511e91500051901e30218020a200617011c2b0b080303010e0511e11400052b01d10100050601c90100050601ad0100051f01a70201021514057a180c0c16021106020e0511a514000529019b01000506019701000506018f02010000118502140507182b050b29121802010c0511830203000011811e00050601f70100050601e50100051f01c3021b050711151b11191c05050e01020e0510c10203000010b91a00050601b30100050601b101000506018b02010000108502010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1327,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block41 (.nil))
      35 341 0x14a3020209032f01220705011717050f010601100514a1020b1a1b0805670c37051802010c05040000149702040114041a2b0216100b0b0d02010e0514930203000014914400050601fd0100050601d90100050601bd0100050601b70100053701ad02061404132a040612130c090404010502100513a90203000013a702021d2f0d05071811070801010a050e05020000139b02010000138b0205010a08061705141701240c030d0702100513894d00051b01ed020f07041a1816020411070e0501280801100512eb1600051f01cf02110403180a020803010c0c130202010414181801140512cd1a00051b01bb0100051b019f020e0e280c0454070313040a05129d0203000012910201000012890206080504011a182c1a020b1e0202030110051287021434022f010c160b0507030408010e0504000011fb024f09080408050619180312040c0511f902035a00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block39 (.cons rankEight1155Head1297component_05Block38 (.nil)))
      24 173 0x16ef0200052501d3021304181927030105171304030207030501030202140516d10203000016b9020100001697023a181106070f01130613030201010e051695021a0802121705020e1b0403161406020b0903120504000015cd0201000015a75900050601f50100051d01e702040e3501150102181d090a010c0514e30203000014df1800050601d10201000014bd021a0e200212041306010e0a18020208010b011205021d002d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block44 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1297component_05Block20 hcut03) (.cons rankEight1155Head1297component_05Block28 (.cons rankEight1155Head1297component_05Block27 (.cons rankEight1155Head1297component_05Block31 (.nil)))))
      18 181 0xf790106010a0e17080f0211072f1702010e0f00107d010e0c0228080a0e0a0d01121b150501011000057d0101010118010612483809050210290907101100087f01f501001c7f0115bd0200050601a5020100001587021a04043001130611020202011514070f0208120515850203000014c50201000014a30205010e1f1b16020e0916110601010102100514a10202020302111d100a5c1505171b020a0501071205149f0205000013f302015e00230101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1810 0x140a18051201100811073003010f030110000611830116071312061714010232020e010205011011000b07ac01cd2b8109861486f6e2a6e3098ee4c3faad06d7d2a0e2a10384f6ebfe8f01e9addab2897a9e84d79737c7eaedb921ab8cf4ef0b8eaefca509f2d28bff09dbd0c0d703a69baed5039ec5c09d4b000601b901938cdd03001a01b901afd568c9b928f4cd08000701b901949502001101b901cd01001a01b901d30100090a8101cd02000dd32b870986148fe38dc9fd0992e79db8f306dacbd9edff0386a2b4bdd101ea94d2d8977ad3fac6c937e0ac88e721b9e79ef10b93a2b4fb09f780ebe109dff58d8903a7d5cecb039ffcaf834f000601b501c5f2c303001901b5018cedcb68c9b92986d309000701b501998b02001101b501d301001a01b501cc01000501b501c502000dd92b8d09861498cfb8ed970996e9f6f7b906ddc592f9dd0387cdfcfd9301eafbcafea57b89f0b5fb37f8eda49521c8c1c8f30b9895edd109fbafcbc309e499d9bb03a98feec103a1b39de94f000501af0173f8d8a904001a01af01abc168c9b92998d908000701af019e8102000f01af01210dd903001a01af01c401000501af01bd02000ddf2b930986099aecd0b5ff06e0becc85bb0388f9c5bcd501ebe2c3a4b37bbfe6a5ad3891aebfc321d79bf2f50b9d89a6a709ffdeaba509e8bea5ed03aaca8eb703a2ea8ccf49000501af0174abbe8f04001901af018de9b768c9b929aadf09000701af01a2f702001101af01df01001a01af01bc01000501af01a702000df12ba5098609a6f4dcf1d106e9aaf7a8d5038cfc9efb9b01ee97ac96dd7ce1c7f3c338daf291cd2283aaf0fb0babe3d0a90a8ceacacb09f5ac8b8303aef8ee9903a78ed98149000601da01c3efc103001a01da01a39968c9b929e0f108000701da01b1d902001101da01f101001a01da01a6010200000f034e05101b12060507030202060e000000411f10020617140202011805230202020201122a000a09d5010df72bab098609aaf7b6b09706eca4b0b4b3038ea7e7badd01eefea4bceb7d97bde2f538f3b3acfb2292859afd0bb0d788ff0a9199aaad09f9d0d7b503b0b38e8f03a8c5c7e746000501af0175f6d5a704001901af018fe18f68c9b929f2f709000701af01b6cf02001101af01f701001a01af019f010100000f9b02000dfb2baf098609adcec7af9b06eea08191c7038f9a97e58901efc2f4d69f7dbbb782c13983dee9ef229bec8ca90bb3f9aee30a948dea9909fcbeb58103b1afa3b303a9bfbcab4f000601ac0198c3eb03001a01ac018ab368c9b929fefb08000701ac01b9f302001101ac01fb01001a01ac019a0100050482010dfd2bb1098609aefa8feedd06ef9de9c091038fd3affa9f01efe59ce2f97dcdb3d2a7398bf4c8a922a0dfc4ff0bb5cac1d50a95c88a8f09fdf5a3e703b1edae8503a9fcb6cd46000501ad0176a9bb8d04001901ad01909f8568c9b92a84fd09000701ad01bbc502000f01ad01200dfd03001a01ad019701010000010700810f8b02000e892bbd098606f590dbd7cd0392aac0f9a301f1b38daf957eb99fb18b39bcf6ff8522be9499830bbfb1b3810a9ea5c9d30a86bebccb03b4e1edf103acea94994d000601a9018f86d903001901a901919af168c9b92aa98909000701a901c5b102001101a9018901001901a9010f8a010200000eff02000e932bc7098606fa85e5c0bf0394c8b9e39101f2ded5eed77f938ec08939e5e3d7a722d6d5b4b10bc7c791bb0aa5c8e9a10a8dd0e6c903b798a38b03af9af7c301bcdcc5ef77e3db833ef497a557000501a6019486ad03000e01a601828b68c9b92ac79308000701a601cdcb02001101a6019301001a01a601fe01020000000e9f2bd3098606fff8d7d7fb03979fcae29501f4acc6baf37ffefa9eed3a96e68e8322f48a88b50bd1ae82e70aaea6a8e50a9699ffad03ba8ce2f703b288d58f01bdbcaab378c9a6cf3f948e9153000501a4019ce0f903000d01a40192fdf768c9b92aeb9f09000701a401d7b702000f01a4011f0e9f03001a01a401f1010100000ee902000ea72bdb0986039984abb6ed01f5b5e6eddb0180c6ecde853ab7bd87eb2387d7eb8d0bd7f2ceaf0ab48fa8bd0a9bf5bac503bc858dbf03b3fcbe9701bea6e19b798d83d73fb7cb8951000501c901a6b7b103000d01c90193d0bf68c9b92b83a709000701c901ddff02000f01c9011e0ea703001a01c901e801020000121805130f04020101121d0101030212010112000000052b2b160712040101040a0504020e2a000a01a2010eb72beb098601f7c8a7d3ab0181d6d1dcb53af8eafbbb23aef3b0bd0be4fbe5bf0abfe1a7ed0aa7acb0f503bff5e2cf03b7e490a701bffbceeb7a94bde73ffec4f91ccc8acb11b9e4a108fea7f3048aef9d02b9dcab0194f5cf68c9b92bb3b71f85a912cfff0beb8f069ad502e99b01d8dd71c333cd1efb1d0eb70aa90a910983038101e701a5694d372321150f0b07050301130ed70101019800330101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block45 (.nil))
      25 2162 0x11860270915031305030c0305020e0000000f041d290d0c01130a180c06030201011023000b01e301db2a8f09861f9e89f490c312deecac89f508c2b19fd5fb069fcee483a702ebbb8ac7a901da89ecddff729dc592e133f693e5cf1f93d8d6c90ab19dc7c3099fd9f0b9098a9995a1038ac8d0930383b3878b01ecdee3a556000a0dde01efaa9903000901e3018ff3df03000601e301979372d991269ddb1f85a916f89d0e000810cb01f101000601e301c71efb220cdb06001901e301118301010000182d03020612110c13150f0109010115000504df010103051714052718211008010c0d000a11dd010ce52a9909861fb6d3a59cfd12edcbc9c4cb08c98b8a93c506a4c3edec9902edd983b19701dbb5b59dc172f7b4a1df349f80bdf11fac99f1f70ab9b3a5fd09a6fd90870991abbf9f038cff85ad0385e3eab501ee99839b57000a01c0018bc6a703000a04df01f7e102000501c00183fead73b3af26bbe51f85a9178aa30f000707c801bfcf02000501c0013ff91efb220ce507001a01c001f10100080dae0110d102000cf92aad09861fe7e687b5f1138b8a84b9f708d6bedf8ed906aeae81bdfd02f294f584f301de8cc69cc574ab92bfdb34f0d9eeb51fdd9ca8d30ac9dee2f109b5c3cfa3099fd0939b0391ebefe1038ac5b18901f18dc3875b000a01bc01c3fec303000901bc019bffe503000501bc0185cce174e7eb26f7f91f85a917aeaf0acfa1069ad503ab9918000b01bc01f901001a01bc01d0010005098501c702000cff2ab309861ff6c5a4f0c71393f6afdd9108dac1b8cd9f06b1a7bac9db02f3c0bdc4b501def3bec2d374e188af8d35899b89e31febf6d2d50aced29bc709b9f2af8509a3f4dfcd0393a68fd7038bfc9fef01f1fda3815a000a01e301d4f5e503000901e3019eb5b303000601e3018ad7759dfd2789ff1f85a917b9990ad497069ad503acdf17000901e301220cff03001a01e301c6010200001516051e10110102010401330c040501100000000b030502010101150335180a21190e2800050101060a88010000000d832ab709861399e9a1f4cd08dd98c9cca306b3a38ba6ef02f4b2edeee101dfb88edc87758581ced93599c6c6d71ff5ddc4810ad1f4c1ab09bce6eef109a6e2bd990394a2a4fb038cf694b301f2c7e2fd54000a01b6018adef903000901b60193e8ff03000601b601b3fb68c9b92796831f85a917c0b50ad7bb069ad503ade317000b01b6018301001a01b601bf0101000010bd02000d852ab90986139ce2db80ab08dec4928be506b4a0f3d5b902f4ec8683f701dfdab6e8e17596fe9ebf35a1dca5911ffad0fcd70ad3c5d49d09bea18ee709a899abff0394e0afcd038db38ed501f2ed82fb5a000a01b30190a49f03000901b30194cea903000501b30186c8cd68c9b9279c851f85a917c4830ad98d069ad503aea518000b01b3018501001a01b301bc01000605e6019d2ad1098613c094888d9308eecef885fd06c086d884b102fa9aa881ff01e2f698819976eed5dc873683e192c920b5baa4df0ae793b6f509cfdc8def09b9abddc7039ac9afa503938ec9ed01f6ac82e350000a01b301d2e3e703000901b301aac1b903000601b301c0a577acd727e49d1f85a917efab0e000701b301b4bd02000b01b3019d01001a01b3019701010000000da12ad5098613c686faa4cf08f1a689858106c282a8e1c502fb8cd8acab01e3bae89acd7792cefbd336948ccfbd20bfa1968b0aeab5dcd909d2d0cddb09bc99bb93039bc5c4c9039488beb101f6f6c2df57000a01ca01ddeeb303000a01ca018fed02000601ca01e9c977d0e327f0a11f85a917f6c70e000701ca01b5c102000b01ca01a101001a01ca0191010100000818185f10060131050212010c120007079301108f02000da32ad7098613c980b3b0ad08f2d1d1c4c306c38091908f02fbc5f0c1c101e3dd90a7a777a4cbcbb9369ca2adf720c494cee10aec86efcb09d48aedd109bdd0a9f9039c83cf9b0394c5b8d301f79be2dd55000901b60124e3b3d904000901b601acf78703000501b60188fe9b77e2e927f6a31f85a917fa950f000701b601b68302000b01b601a301001a01b6018e01020000108102000dad2ae1098613d7dfd0eb8308f9abbc828d06c7f59af98102fde3e9abaf01e588d8e6e977febadab736c58f869920dcd5ea8f0af49cce8509dbae8d9f09c4e2d3f7039eba84b50396f69bfd01f8d682d35a000a01b301c392d503000901b301b0fb8903000501b30189e5b578bd872894ad1f85a9188c9b0f000701b301b8cd02000b01b301ad01001901b301108002000504a2010db92aed098613e9b8a7b1b70981b0eeff9906cde88d90bd0380bafaaab301e6d6c9b38578eaa6b99b36f691bcf520fa8abe930afe83bfb109e48bcce309cdabecdb03a1aec4a10399e3f9c901fab5c2c751000a01ba01e389c103000901ba01b5e6a503000601ba01e1a179a9ab28b8b91f85a918a1ef0e000701ba01bbd902000b01ba01b901001a01ba01ef01010000010700810fed02000dbb2aef098613ecb1e0bd950982dcb7bedb06cee5f5bf870380f492bfc901e6f8f1bfdf78fca3898136fea79baf20fefdf6e90affd4d2a309e5c5ecd909cee2dbc103a1eccef3039aa0f3eb01fadae2c50186e6d6bd63000501b501e8b2d303000801b50105b6cdbf04000501b5018af5f379bbb128bebb1f85a918a5bd0d87f5069ad503bc17000c01b501bb01001a01b501ec010200000fdf02000dc52af9098613fb90fdf7eb0989b6a1fca506d3daffa7f90383928ba9b701e8a4b9ffa179d69297ff37a793f3d12197bf92970b87eab0dd09ece98ca709d5f585bf03a4a3848d039cd1d79501f7cacdf372cfafd53ef497a523af9db5119486ad08fea7f3048aef9d02b9dcab018bdd8d68c9b928dcc51f85a912cfff0b8dcd069ad502e99b01d8dd71c333cd1efb210dc50aa90a910983038101e701a5694d372321150f0b07050301130fde010201b8002f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block46 (.nil))
      28 2383 0x60ad0018d29c109861ddeb3f595e511ebebf9c0a3088e8e94a8ed05f9a3fdeae102da84dc8dcf01cfcfd0eec96ce0c8ead731b7c481f91dd4c2b4af09f1c0e6e508e6fa93bf08d2bdb49702f7d3b19502f0e9e6dd01e1b283f366b9d39d5a000501ba01939bdf03000901ba01f0bae902b9dcab7cf2956d99a724b38d1f85a915ebbb16000701ba01a7c702000601ba01c11efb220c8d06001a01ba01a101010000129902000c9129c509861de89e88e7c911f1deebd7df0890e5a5a7f105fb9fcec7f502daf78cb7fb01d094a187fd6d84c28aa331c7efbeed1ddea9a5db09f4e38cc908e9eed3ab08d5ab91e302f8cfc6b902f1e3dba101e1fcc3ef66dbc1e164000501ba019ec0cb03000901ba01f2899d03000501ba019bb96dbdb324bf911f85a915f2d70e000701ba01a8d302000601ba01d51efb220c9106001a01ba019801020000128b02000c9729cb09861df6fda6a29f11facb96faf90894e7fee6b705fe9987d3d302dca2d4f7bd01d0fb99ae8b6dbab7f9d531e0b0da9b1ded83cfdd09f9d6c59f08ee9db38d08d9cfde9502fa89e6af02f39aca8701e2eca3e9678ea7c764000501e101afb7ed03000901e101f4beeb02b9dcab7dd9af6df3c524d1971f85a915fdc116000701e101aaa502000501e1013cf31efb220c9707001901e101128a020005039b010c031703010f0918301a0a07020d00080ad1010b0c1c010515093e01310a0b000b0389019f29d309861e8ad1cdc5e71286b0fba9f1089a96a0e4bf068290a98dfb02de87b5cc9501d284b9e0f36e82aab8ed328187d4831e80d1b2b50a809b90e708f486b2e508dfab99ad02fc8290f702f58eb38f01e481a3e167d284cf5a000501ba01c681c503000901ba01f7dbd303000501ba01abf76ebbdd24e99f1f85a9168bf90e000701ba01acbd02000601ba019b1efb220c9f06001a01ba01f901000507b401f102000ca329d709861e94bbe197cb128ca3edc1ad089cedb1e3c306848bf9eb8f02def9e5f6c101d2c989faa76ea6a3d8b93291b390f71e8ab8a3e10a83bdb6cb08f6faf2d108e298f6f902fcfea69b02f688a7d301e4cbe3dd67f3f3935e000501cf01d1a6b103000901cf01f9aa8702b9dcab7ed59b6edfe924f5a31f85a916939516000701cf01adc902000601cf01af1efb220ca306001a01cf01f0010005098c0101164a0f09350f0301113532010e0e000a0db0010cab29df09861ea89088bb93129889d1f0a508a29bd3e1cb0688839ba5b702e0dec6cb9901d3d2aaad8f6eee9697d132b28a8adf1e9e8686b90a8a82829308fce3f2a908e7f4b29102fef6d0e302f7fc90db01e5e0e3d568b7d09b5b000501b701e7f08903000901b701fcc6ef03000501b701a7e36fa881258dab1f85a916a1cd0e000701b701afe102000601b701d71efb220cab06001a01b701df01000602f301af29e309861eb1fa9c8cf7129dfcc487e108a4f2e4e0cf0689feec82cb02e1d0f6f5c501d496fac6c36f928fb79d32c2b5c7d31ea7ecf7e50a8da4a7f708ffd8b29508eae28fdd02fff2e68702f8f6859f01e6aba3d168d9bedf3ef497a522f394f562000801bb0104fe95a302b9dcab7fd1876fcc8d2599af1f85a916a8e917000701bc01b0ed02000501bc013deb1efb220caf07001a01bc01d70101030008068601bd29f109861ed4ade0eb9512b2ced3d9f308aea3e09d9d0690efc6c8d102e4e1a089df01d687939fb9708ff7e5e732fbcddce91eca9584bf0a98dcac950989f091cf08f4e297a70383a5b0c502fca0dd8d01e8b083c369d081cd5a000501b8019ad5ef03000901b80183e7d903000501b80180e1c570cab725c3bd1f85a916c28b0f000701b801b4d702000601b801b11efb220cbd06001a01b801bb01010000000cc129f509861ede97f4bcf912b8c1c5f1af08b0faf19ca10692eb97a5e502e5d3d0b48b01d6cbe3b8ed70b3f185b3338bf999dd1ed3fbf5eb0a9bfed1f9098ce4d1bb08f7cff4f30384a1c5e902fd9ad1d101e8fac3bf69f1f09161000501bc01a5fadb03000901bc0185b68d03000601bc018ae970eec325cfc11f85a916c9a70e000701bc01b5e302000601bc01c51efb220cc106001a01bc01b301000504cf01a902000cc729fb09861eecf791f7cf12c1adf194c908b4fdcadae70695e4d0b1c302e6ff98f3cd01d7b2dbdefb70e9e6f4e533a4bab58b1ee2d69fed0aa0f28acf099193b19d08fbf4c1a50385dbe5df02fed1c0b701e9eaa3b95a000a01d601b6f1fd03000901d60187ebdb03000601d601c8df71a4d525e1c71f85a916d4910e000801d601b501000601d601e31efb220cc706001a01d601a80102000015041815040425020202013c0504010101011218000705f60111a502000cc929fd09861ef1ec9be0c112c4a7aaa0a708b6a9939aa90696e2b8e08d02e7b8b188e301d7d583ebd570fbe3c4cb33acd093c51ee7c9d8c30aa2c39dc10992cdd19308fdabb08b038699f0b102ff8ebad901ea8fc3b75b000a01bd01bcc4b303000901bd0188d2f503000501bd0181ddb171b6db25e7c91f85a916d7df0f000701bd01b7fb02000501bd013eed1efb220cc907001a01bd01a40102000001070081000ccd2a8109861efbd6afb2a512ca9a9cb7e308b980a499ad0698de89bda102e8aae1b38f01d899d48589719fdce49733bcfbd0b91ef1b0c9ef0aa5e5c3a50995c290ff0980998dd703879685d5038088af9d01eada83b361000a01bc01c7e99f03000901bc018aa1a903000601bc0186d571dae725f3cd1f85a916defb0e000701bc01b98702000601bc01811efb220ccd06001a01bc019d01010000119302000cd32a8709861f8ab5ccecfb12d386c7dafd08bd82fdd7f3069bd7c2c8ff02e9d6a9f2d101d980ccab9771d5d2d3c933d5bcebe71f808af3f10aaad8fbfb0999f0f0e10984bdda890388d0a5cb0381bf9e8301ebc9e3ad60000a01bc01d8e0c103000901bc018cd6f703000601bc01c4cb7290f92685d31f85a916e9e50e000701bc01bad902000601bc019f1efb220cd306001a01bc019201020000118f02000cd52a8909861f8faad6d5ed12d68080e6db08beaec697b5069cd5aaf7c902ea8fc287e701d9a2f4b7f171e7cfa3af33ddd2caa11f84feacc70aacaa8eed099bab90d70985f4c8ef03898eb09d0381fc98a501ebef83ab0186e6d6bd3ef497a523deb2f7119486ad08fea7f3058dbe9102b9dcab0182d99d72a2ff268bd51f85a916edb30d87f5069ad503bb9f01d8dd71c33fa91efb220cd50aa90a910983038101e701a5694d372321150f0b0705030113118e010201bf00350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block47 (.nil))
      29 2458 0xbab28df09861bedcb94829310dbad8c81a50bf88df6a5bf07ccb7b480cb05c98f8480b702c492bc809901c2bea4808f65efeea4d12ea79aeddf1be4a9dbb909a1b8c993089fd3f7a9088cbcff9102dff1a7e302d9beffdb01d390e4d55ffbff9b3ef497a51ffed5896a000901bd01c8f9ef02b9dcab74fee368c9b9228cab1f85a914bacd09a6a3069ad5038ce11f000601bd01d71efb230bab06001a01bd01a901000607c201ad28e109861bf2c09deb8510dea6c58d830bfa9bc3d2b907cde2fcc08d05ca8cecaf8102c4cbd495af01c2e0cc8ce96681eaf4b72eafb0cc991be99d948f09a389dc8508a18e979f088df3edf702e0afb2b502d9fbf9fd01d3b684d3608cf6bd60000501c40184a7bf03000901c401c9e18903000501c40193b568c9b92292ad1f85a914be9b09a7f5069ad5038da717000601c401e11efb230bad06001a01c401a3010103000601c401149102000bb328e709861c819fbba5db10e792f0b09d0c80c4abd9a707d1e5d5fed305cd86a5badf02c5f79cd4f101c3c7c4b2f766b7e0e3e92ec7f1e7c71bf7f7be9109a7fd94db08a5bcf781089298baa902e1e9d2ab02dbb2e8e301d4a5e4cd60bfdca365000501c401959ee103000901c401cc96d702b9dcab75d1ab68c9b922a4b31f85a914c98509aceb069ad5038ef91f000501c40138ff1efb230bb307001901c40114900200080dea0113ed02000bbf28f309861c9eddf69b8710f8ebc6f6d10c8d95fbe78307d9eb88fbdf05d2f997d29b02c8ceadd3f501c595b4ff9367a3ccc2cd2ef8f49ea31c95ac929509b1e4868708ae9ab6c5089ae1d38d02e4de929702dea0c6af01d685a4c161a5a7ef65000501c001b78da503000901c001d181f302b9dcab76cd9768c9b922c8bf1f85a914ded909b6d7069ad503929d1f000601c001bb1efb230bbf06001a01c001ec0102000013cf02000bc928fd09861cb7a7a7a7c11187cae4b1a70c97d9fec7e507e0c4f3b9a905d7eea1bb8d02caeca6bde301c6c0fdbed567fdbbd1cb2fa1e0f6c51cadedadc309b9f9e4c108b5bdd69308a1f3fd8b02e794c7b102e0d1a9d901d7bfc4b761f9fc996a000501bd01d3a9b303000a01bd0185f502000501bd01b4b168c9b922e6c91f85a914f0df09bef1069ad50394fb17000601bd01ed1efb230bc906001a01bd01ce01000607dd01cb28ff09861cbc9cb190b3118ac49dbd850c99e7cbf4df07e1f0bbf8eb05d8ec89e9d702cba5bed2f901c6e3a5cbaf688fb8a1b12fa9f6d4ff1cb2e0e69909bbcaf7b308b6f7f68908a3aaebf102e7d2d28302e18ea3fb01d7e4e4b5628af3bb60000501bd01d8fbe903000901bd01d5ed8f03000501bd01c98368c9b922eccb1f85a914f4ad09c0c3069ad50395c117000501bd0139f71efb230bcb07001a01bd01c901010000000bcf298309861cc686c4e2971190b78fd4c10c9e82e6ced307e4c7ccf7ef05dae7dac6eb02cc97eefda501c7a7f5e4e368b3b1c0fd2fbaa291f31cbcc7d7c509beed9d9708b9ecb5f508a698c9bd02e8cee7a702e28898bf01d8afa4b162ace1ff67000501c001e4a0d503000901c001d7bbc302b9dcab77f2a768e9ed22f8cf1f85a914fbc909c3e7069ad50396cd1f000601c0018b1efb230bcf06001a01c001bd01000503a301b902000bd1298509861ccafbcecb891193b0c8e09f0ca090b3fbcd07e5f395b7b105dbe5c2f5b502ccd18792bb01c7ca9df1bd68c5ae90e32fc2b7f0ad1cc1bb909b09c0beb08908bba6d5eb08a7cfb8a302e98cf1f902e2c592e101d8d4c4af62bdd9a164000501e301e9f38b03000901e301d8a2dd03000501e30186f968fbf322fed11f85a914ff9709c5b9069ad503979317000601e301951efb230bd106001a01e301b801020000112c0e110511091b090b01010c000000740133180e0a0311011a01190c22000a0996010bd5298909861cd4e5e29ced1199a3baf7db0ca4abced5c107e8caa6b6b505dde193d2c902cdc3b7bce701c88eee8af168e9a7b0af2fd2e3ada11ccba281c709c3e0d5ed08be9b95d708aabd95ef02ea89879d02e3bf87a501d99f84ab62dfc7e53ef497a520f597f769000901c001d9f19103000501c001b09d699fff238ad51f85a91586b309c8dd069ad503989f17000601c001a91efb230bd506001a01c001ad01010000139d02000bdb298f09861ce3c4ffd7c311a28fe69af50caad4b6dcaf07ecccfff4fb05e0daccdea702ceeefffca901c8f5e6b0ff699f9d9fe12feba4c8cf1cd9fcabc909c8d48ec308c2c9f5b908aee1e2a102ebc3a79302e4f5f68b01da8ee4a56392adcb6a000501b701868f9903000901b701dca6df02b9dcab78ee9369d691239cdb1f85a915919d09cdd3069ad50399f11f000501b7013ac71efb230bdb07001901b701139c0200050692010be7299b09861d8183baccef11b3e8bce1a907f4d2b2f28705e6cdbef5e302d1c690fbad01cac3d6fd9b6a8b88fec5309ca6ffab1cf7b0ffcd09d2baffef08cba7b4fd08b7aafb8502eeb7e6ff02e7e3d3d701dbeea49963f7f9975b000501d201a7fddd03000901d201e191fb02b9dcab79e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601d201831efb220be706001a01d201fd01010000010248050c020401061218020d04050110160008038901df02000bf329a709861d9ec1f5c29b11c5c193a7dd07fcd7e5ef9305ecc0b18d9f02d49da1fab101cc91c7c9b76af6f4dda930cda9b6871d94e5d3d109dca1f19b08d484f4c108bff493e902f1aca6eb02ead1b1a301ddcde48d64ddc4e35e000501bb01c9eca103000901bb01e5fd9702b9dcab7ae5eb6baed923e4f31f85a915bcc509e1ab069ad503a0b91f000601bb01bf1efb220bf306001a01bb01de0102000001070081000bfb29af09861db2969ce5e311d1a6f7d6d508828687ed9b05f0b7d2c7c702d68282cf8901cd9ae7fc9f6bbee79cc130ee80afef1da8b3b6a909e2e6bce308d9edf49908c5cfcf8102f3a4d1b302ecc59aab01dee2e48565a1a1eb3ef497a521e0b5f96d000901ce01e999ff02b9dcab7bb8b36bf6f123fcfb1f85a915cafd09e7f3069ad503a2d11f000501ce013be71efb220bfb07001a01ce01cb010100001911171b05131706020d07030c12000701bf0112af02000c8729bb09861dcfd4d7db8f11e2ffce9d89088a8bbaeaa705f6aac4df8302d8d993ce8d01cee8d8c8bb6caad2fba5319f82e6cb1dc5e88aad09eccdae8f08e2cbb3dd08ce98e7e502f699919f02efb2f7f701e0c2a3f96686edb73ef497a52282a4bd119486ad08fea7f304ee859b02b9dcab7cb49f6ce39524a1871f85a915e0d109f1df069ad503a5f501d8dd71c33ca31efb220c870aa90a910983038101e701a5694d372321150f0b070503011312ae010201b800330101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block48 (.nil))
      20 1601 0x60101ab1404220903040c09020d000603d5010107008104000501eb010af728ab09861aede794daff108ed7bfd0990bc1ac9b94db07a9cad78d9705afc7eac5b303eb8edeb1c902b8c3c7d9dd02a6d5d29ddf01bbc291b5eb0185f8b181f1629cc689f53ec0db91f92cd2e5d5fb1ae4f099fd08f6faddff07f9e9b9ad07e7aabeb502d3a3938f02cd8e94e701cbc8a5895cc3e2a742cfd0fb1eebf68d1295dbf30184000501e701b3fecb02b9dcab70e68f68c9b920eff71f85a913dce10d87f506c9cb02fec501e5c371c336d31efb270af72b001a01e701e30101000015021a16021404051002012a03060b0505011218000801e301bd02000b8128b509861b86b0c5e7b9109db6dd8aef0bcbf09df5bd07b0a4c1cae105b4bcf4aea503eed089fcbf02bae1c0c3cb02a8e39fcad901bcedd9f5ad62f6b598f32cfbd2ae9d1afdb1b5ab08ff90bcb908818cd8fb07eebce8b302d5d9c8a902cfbef89101cd82c4ff0186e6d6bd438ccb9d1f88929b12a6abe57d000501dc01b882cd02b9dcab71cda968c9b9218e811f85a913eee70983e9069ad50381a31f000601dc01851efb250b8106001a01dc01bc0102000026111b130301010c0b16081411000a08af01158902000b8f28c309861ba8e48ac5d710b288ecdd810bdacfbbb09307b9d5bd87af05bbadcef4ab03f3c593e5b102bdf1e9d7e501beddf2cea363f49dc7bd2db4eac3b31b9fd9c285098ac8c0d7088ba4b8b507f8bceffd02d98c92e702d2e9cfff01cf87a4f15e8ef9bf6b000501da01afd39503000901da01bdd58302b9dcab72dde768c9b921b88f1f85a9148889098fa7069ad503858d1f000601da01cb1efb240b8f06001901da0115880102000012172902121d0123100b0a010c13000806d501fb02000b9328c709861bb2ce9e97bb10b7fbdef4bd0bdeead68a8707bcacce86b305bda99fd1bf03f4f8f283ad02bee49a829101bfa2c2e7d7649896e7892dc59680a71ba9c0b3b1098deae6bb088e98f8a107fbaacdc902da88a88b02d3e3c4c301cfd1e4ed5eb0e8836a000501db01baf88103000901db01bfa3b703000501db01878b68c9b921c4931f85a9148fa50992cb11000501db019901000601db01df1efb240b9306001a01db01fa01020000050216191719011813020302160113000c01db019528c909861bb7c3a880ad10baf598809b0be0f8a3b78107bdd896c5f505bea788808903f5d2e192ab02bf9db297a701bfc4eaf4b164aa93b6ef2dcdabdee11baeb3ec87098fbbf9ad088fd3989707fce1bcaf02dac6b2dd02d4a0bee501cff784eb5ec1dfa566000501db01c0cab703000901db01c08ad103000501db019bdd68c9b921ca951f85a91492f309949d069ad50386df17000601db01e91efb240b9506001a01db01f3010100001a011b180e061206041601011a170e14000a04e3010b9928cd09861bc1adbbd29110c0e88a97d70be593be90f507c0afa7c4f905c0a2d8dd9d03f786bfb0a702c08fe2c1d301c089bb8de564ce8cd6bb2dddd79bd51bb89addb30992de9f910892c7d88307ffcf99fb02dbc2c88102d59ab3a901d0c1c4e75ee3cde967000501c301cbefa303000901c301c1d98502b9dcab73c58168c9b921d6991f85a9149a8f0997c1069ad50387eb1f000501c30137fd1efb240b9907001a01c301e501010000000b9f28d309861bd08cd98ce710c9d4b5baf10bebbca697e307c4b28183bf05c39c91e8fb03f9948cdda102c1bbab819501c0f0b3b3f3658482c5ed2df698b7831bc6f587b50997d1d7e70896f6b7e50883f3e6ad02dcfce7f702d6d1a28f01d1b1a4e15f96b3cf6d000501d601dce6c503000901d601c48ed303000501d60182f768c9b921e89f1f85a914a4f9099cb7069ad50389bd17000601d6019b1efb240b9f06001a01d601d101010000181302110802162a0c02060d0c12000901c70114b702000ba728db09861be3e180b0af10d5ba99e9e90bf3f2dbcbcb07c9e0a381c705c793b3a3a302c3a08bd5ed01c1f9d3e6db65cbf585852e96efb0eb1bdac2ea8d099e96a3af089cdfb7bd0889cfa1c502def592bf02d8c58b9701d2c6a4d95fda90d73ef497a51ff3b09d119486ad08fea7f304c7abbb02b9dcab74d5bf68c9b92280a71f85a914b3b109a2ff069ad5038bd501d8dd71c338c31efb230ba70aa90a910983038101e701a5694d372321150f0b070503011314b6010201be001f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 254 0x10910205010101011801342c43140104331b1204011205108f0203000010831f00050601f10100052101ef02060203010217100a110104027305301910050fed1600053b01e10100053b01d70238150106170115020132020909030e1100054501cf020f061b130104270701011503110709030506010114050fcd1a00054b01c70100050601bf0100050601a90100051a01a1022414080c0c2902110420090c0c050200000f9d15000506019b020100000f8d027004040f340e08021d16021008010e050f8b020300000f812000050601f30100050601eb020100000ed9020a07010501011813051404111a050f0d08010b011405021f00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block50 (.nil))
      36 294 0x11fd0201061845031503110303010d010b110005018f0111f30200052101e3026f010106171207301911070908040301100511e11600051f01db0100051f01bf020106180e0a290402012e130402020e0511bd1400052701b70100050601ab0100052101a702151616071602110202030f091803080e100511a502030000119f1c0005060195010005060191020100001187020c010301031818142d17070e0b010e1700051a01f502120404130401110746021a0b020202020103120502000010d3020401010114150215190202020f220c0d100510d10203000010c93600053301c302040510071504012e010538070e0005010101120510c1021b0202012a371a190c01050501010e0504000010bf1b000506019902010000109302010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block51 (.nil))
      35 252 0x14bb0203040110070316020c07641206311801100514b90203000014ad1d00050601a7020100001495020f0a0f20012806011916020e04030103100514930203000013ef2200050601d30100050601cd0100050601c10100050601bb0100051c01b102061b180e0604080d1b180d0308010e0502000013a10201000013811d00056e01e30216151c05141106011811070c01050601100512df1600051901cf02120a042c290202031602180b040a0e0512cd1400051901b10219010e0a162b01360d04050101010e0512af1400051b01a50275031814041610030718150309080404100512a302030000129b02010000128d02012400450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block52 (.nil))
      25 275 0x18bb02010000178d02054a090805230c051002010102010e0517891b00051d01f102100719020611130611020401170118160201120516ef1800051d01d5021a04061811072907120402170e0103010403120516d10203000016b3020e040402180e0503023016100c0b08020101120502000015e7020f030501181631052c02100303010e0515e54b00051701c1020717191660310f17040205010c0515bd02030000158d02030105270a14160201030e3b0c05158b2900051701ff0205011816125d221a160f05070c0514fb1200051d01f70202060216280a0f020601181602020a060304120514f51800051901e9020b0d0218440301062505020a06070e0514e70203000014d502011c002f0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1321,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 248 0x1091021c0b08010418301206041711020101011005108f0203000010831d00050601f10100052301ef0213010503031911031c181008180b0802030112050fed1800053701e10100053701d7021b34190e08012a0303010306030a0201101300054101cf020905010125071c17151c130203010e050fcd1400055101c70100050601bf0100050601a90100051c01a102031b2a050101180c12030c0201010e050200000f9d17000506019b020100000f8d021e11190c0c0b220201181205010b0903010112050f8b020300000f812400050601f30100050601eb020100000edb02052d170404110605010a02040c05021700430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1321,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block54 (.nil))
      36 308 0x11fd02134b151c0e0d0901070103040c0502000011f31600051f01e3021a02180b0d0d06041501033215020e0511e11400051f01db0100051f01bf02060d0106161406181c102c0302040e0511bd1400052501b70100050601ab0100053601a702071e0d0603190177010e22030d090e0511a51400051701a1021a04010d0c171211262d03010c05119f0203000011951800050601910201000011870212070301021009181804111b140d0f01101900051c01f50277150418180b0607181503020708020101010102140502000010d3020c0d1a050424081503121d050a0b0e0510d10203000010c93600053501c3020d0d181822020c041301080f01100801100510c10201020403040a0905180b3d482e0209090502120504000010bf30000506019b02010000109502010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1321,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block55 (.nil))
      35 254 0x14bb02120104140d2713060117011813020301100514b90203000014ad1d00050601a7020100001495023a0805011107180a0e110402011818150301120514930203000013ef2400050601d30100050601cd0100050601c10100050601bb0100051c01b10211072d021d14080f011c050707020e0502000013a10201000013811d00056e01e302730f0e1701180c0104060118140d0a020301120512df1800051701cf021134122001140418040c08010c0512cd1200051901b302082a021730010f210405070601020e0512af1400051b01a5020411020b0e1701161505150712021504100512a302030000129b02010000128d02012400450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block56 (.nil))
      25 322 0x18bb02010000178d020c0707290601181817120405020a030103010102140517892100051701f102040804080f010245150302320c0516ef1200051f01d50207010401190a0c020b07020458120806390c0301140516d10203000016b3026a0804130717011811010501161702010207080103020101180502000015e9021e020827230a03011811110601064f00054d01e70212012f07100206160611021902100601100515e50205000015c102370402010a08061105010115190b07020601120515bd02030000158d021902190b0116250117190210040101011005158b4e00051b01ff02041803161862110401020a2f07010206100514fb1600051d01f702040204013006250b5d02012c04400a100601120514f51800051b01e90241071816020a09050b0d140418020215100514e70203000014d502011e002f0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block58 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1297component_05Block44 hcut03) (.cons rankEight1155Head1297component_05Block43 (.cons rankEight1155Head1297component_05Block42 (.nil))))
      26 171 0x16ef0200051f01d3020a0806180b0a191a0f091a0f05030e0516d10203000016b902010000169702070403180b0704721d0312042402060402011205169502010501081a0e16021818170307010e01100504000015cd0201000015a75500050601f50100052101e70218410712051204030702080301010102100514e30203000014df1c00050601d10201000014bd020b0320102d01130718020701020507011005021b00310101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2192 0xdb92aeb098613e5ccc985f908ffd1acebb706ccc498acd302fff0b9cebd01e6a9efaf8b78d2f198d536ebbf8b9b20f3d986dd0afbf3829f09e298fa8d09cdabecdb03a0ddd3af0399e3f9c901fa84fee952000a01b301dc928f03000901b301b4dfeb03000601b301c6af79a9ab28b8b91effa718a1ef0e000701b301bbd902000b01b301b901001a01b301f301000601b301bb2aed098613e8c5b8fefb0980fcd48b9506cdc1e8aaa90380a9c6d98701e6cc90e8d178e4eaaacf36f3d39f8120f8cbc5e70afdc3eccd09e3d2f5f709cee2dbc103a19bd1fd039aa0f3eb01faaa97cb0186ccc6d355000501b201e1ba9d03000801b20105b5c6f104000501b2018adafd79bbb128bebb1effa718a5bd0d87f50699bb03bc9b18000b01b201bb01001a01b201f101010000000dc52af7098613f7a1e8dc850987d598a9eb06d2b5f89ed70382c7888df901e7f7b888af79bec884b1379cb881ff21918881990b85d880b309eaf4e18909d5f585bf03a3d1cb83039cd1d79501f7cacdf372b994bb3ee7feeb23af9db563001101b5018bc28368b59728dcc509000701b5018dcd02001101b501c501001a01b501e301000505e101d902000dcd2aff0986148385a8c08d098d82b5a8e306d6acb895af0384abbcb8a101e980bdeec77a86accc9937bd88d19721a4d1fdc10b8c9ba9eb09f0dcd0b109dbd0c0d703a5c9c5bb039ec5c09d4f000501b50172fce4b304001a01b50194bb68b59728f4cd08000701b501949502001101b501cd01001a01b501d801000509ed01d102000dd32b850986148beff8ab93099184ab87fd06d9a5a88eb10385d6e3d7ff01e9e7a29b997abc98828737d5c58cc921b3a9badf0b918de8f509f58ac3ef09dff58d8903a783c1a5039ffcaf834f000601cb01afc0ad03001901cb018cd2a568b5972986d309000701cb01998b02001101cb01d301001a01cb01d00102000007060301011e1873151a01151b010e1400070f83010fc902000dd92b8b09861494dac89699099586a0e79706dc9e9887b30387828af7dd01eace86c7eb7af283b7f537ee81c7fb21c280f7fd0b9680a7ff09f9b8b7ad09e499d9bb03a8bdbd8f03a1b39de950000501ac0173e29ca704001a01ac01908f68b5972998d908000701ac019e8102000f01ac01210dd903001a01ac01c801000602db01df2b91098609998896c6b106df978880b50388adb297bb01ebb4eaf4bd7ba7eeede33886be83ad21d0d8b59b0b9af2e78909fde6aaeb09e8bea5ed03a9f7b8f903a2ea8ccf45000501af017494f8a104001901af018dcdf968b59729aadf09000701af01a2f702001101af01df01001a01af01c1010100000fab02000df12ba3098609a58df7e3ff06e881d7ebbb038cafa7f6d501ede997fab37cc9b18fad38cff3b5c321fcdeecf50ba9caa4a70a8af085a509f5ac8b8303aea5acb703a78ed9814f000601ac01ad8c8f03001a01ac0187b768b59729e0f108000701ac01b1d902001101ac01f101001a01ac01aa01000506e4010df72ba9098609a98fedc39906eafac7e4bd038ddacf96b301eecffca7857cff9cc59b38e8aff0f5228bb6aa930baebce3b10a8f9df8e309f9d0d7b503afdfa8a103a8c5c7e746000501b30175dfe88904001a01b301c5a168b59729f2f708000701b301b6cf02001101b301f701001a01b301a3010103000701b3019f02000dfb2bad098609abe6bc82d506ecf5e7dfe9038ecce9abc701ef94bf9a917da38ee98f38f8d898c122959ba8a70bb1deb88d0a9291f0b709fcbeb58103b0dba5bd03a9bfbcab49000601b30181d08503001901b3018feebd68b59729fefb09000701b301b9f302001101b301fb01001a01b3019e010203000605ab010f9d02000dfd2baf098609ad91e3a2b306edf3b7ddbf038f85f6b69101efb6e0d3d77db587fb893980ecaca7229a8de7b10bb3afa2bb0a93cbeca109fdf5a3e703b199a48b03a9fcb6cd4a000601a90192c48303001a01a901838b68b5972a84fd08000701a901bbc502000f01a901200dfd03001a01a9019c01000501a9018f02000e892bbb098606f3e597cfc30391dcc4f5cd01f184a9acfb7ea0dee6e539b1e5a38b22b7bce1ed0bbd94a0cf0a9ca7d39d0a86bebccb03b48d9bdf03acea949943000501a90176f7fbf704001901a90190fedf68b5972aa98909000701a901c5b102001101a9018901001a01a9018e010200000f8302000e932bc5098606f8d9a7c3f10393fa86aabf01f2afd0ccd97efabcc0c739daca868922cff99d9f0bc5a8b4b50aa3c9beaf0a8dd0e6c903b6c394e503af9af7c301bcb7fcc177ccbfed3ee7feeb56000501a60190dce303000d01a60191e5e568b5972ac79309000701a601cdcb02001101a6019301001901a6010f8202000602d4019f2bd1098606fecb87b5f50396d0d4e9fb01f3fd99a5fd7fe693aca33a8bc2fced22eda897db0bcf8db2c90aaca5a5ab0a9699ffad03b9b78cb903b288d58f01bd97cebd78b1f7e13f87efbf4c000501ae0199b5d703000d01ae0192e1b968b5972aeb9f09000701ae01d7b702001101ae019f01001a01ae01f501010000010700810eed02000ea72bd909860782c1c7accd0398b58994a301f5869f8c950180adf7f48b3aac93cc852380f294830bd5d0dc810ab28d94d30a9bf5bac503bbaf86f103b3fcbe9701be81f0d578f5c7d93faba5c75b0005019b01a38a9f03000d019b0193b3f168b5972b83a7090005019b01b10bddff0699bb070005019b01b3010006019b011f0ea703001a019b01ec01020000000eb72be9098601f798aad8c50181bdc183db3aedb4eab523a8868cd30be2d7aef10abddcf3a30aa7acb0f503bf9efbe103b7e490a701bfd6b58579fce7c93ff291d71cc6c5a511b6b3af08fcc8fd048a89f302b99fc50194d8e168b5972bb3b71effa712ccf30beb8f0699d102e8d501d8b971ad33c31ef51d0eb70aa70a910983038101e701a5694d372321150f0b07050301130edb010100000ecd020103041902010f0e130414010204010110050ecb020301b900410101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block59 (.nil))
      32 2580 0xcc129f309861ed89dbf99d712b4f88ca98108afaaf9fbaf0691d2d9b8ab02e58ea8d3e501d6a298b2a3709e8ce3bd338285e7b31ece83be850a9a8194d7098b82f4b508f7cff4f30383d6a6e702fd9ad1d101e8cdb0f169ddadbf5c000501bc019f8f9503000901bc0184b98303000501bc0180f1e770eec325cfc11effa716c9a70f0008138d01e301000601bc01c51ef5220cc106001a01bc01b90101000011af02000cc729f909861ee6f9eef6e112bde2dc948708b3acefdac90694cbc9b1ad02e6b9cff3c301d788fcdef570d3f899ab339ac2a2e51edcdafba30a9ef3d3e1098fb0e7f308fbf4c1a5038590a2d102fed1c0b701e9bcfb9760000a01bc01b0839303000901bc0186ee9503000601bc01afd171a4d525e1c71effa716d4910e000801bc01b501000601bc01e31ef5220cc706001a01bc01ae01000501bc01ab02000cc929fb09861eebedfeeb8f12c0dbcc8d8908b4d896faa70695c999af8302e6f2dcfe8d01d7ab9e98bb70e5f1aba533a2d6b6cb1ee1cdbaad0aa0c4be8f0990eae3dd08fdabb08b0385cea19f02ff8ebad901e9e293f95a000a01bc01b5d4bd03000901bc0187d59b03000601bc01c49f71b6db25e7c91effa716d7df0e000701bc01b7fb02000501bc013eed1ef5220cc907001a01bc01aa0102000011a302000ccd29ff09861ef5d69ed3eb12c6cdabff8d08b7aee5b9e30697c4b9aaaf02e7e4f793a101d7efe18bc77189e3cf9933b2fede971eebb2b8c10aa3e692eb0993dedbb10980998dd70386ca9ebb038088af9d01eaacc5bd60000a01b901c0f79103000901b90189a3a703000501b90181edbb71dae725f3cd1effa716defb0f000701b901b98702000601b901811ef5220ccd06001a01b901a20100050ed9010cd32a8509861f84b2ceb0f512cfb7fbea9308bbb0db98fd069abda9a3b102e9909eb2ff01d8d6c5b89971bfcf858733cbbb99c91efa89f5df0aa8d8d1f509988cceef0984bdda890388849aa50381bf9e8301eb9c8fe357000a01b901d1eb8f03000901b9018bd8b903000601b901aba57290f92685d31effa716e9e50e000701b901bad902000601b9019f1ef5220cd306001a01b9019701000601b901d52a8709861f89a6dea5a312d2b0ebe39508bcdc82b8db069bbaf9a18702e9c9abbdc901d8f8e6f1df71d1c8978133d3cfadaf1efefcb4e90aaaa9bca30999c6cad90985f4c8ef0388c298f30381fc98a501ebc1a8c556000a01b901d7bcb903000901b9018cbfbf03000601b901bff372a2ff268bd51effa716edb30e000701b901bb9f02000601b901a91ef5220cd506001a01b9019301000601b901db2a8d09861f98838e82ad12db9bbbce9b08c0ddf897f5069eb3e99a8902eaf4d2dda701d9dfcb9eb17287b3ccef33ec8be8e11f8dd3f2870aaf9bfbad099df4be97098a9995a10389fc94dd0383b3878b01ecb0f2eb56000a04ab01e8b0b703000901b9018ef4d103000501b90182fddd72d991269ddb1effa716f89d0f000701b901bcf102000601b901c71ef5220cdb06001901b901118902000601b901e52a9709861fb0c7ddc89312e9f7ebaba508c7b6bcb6cb06a3a7f98eb702ed9294929901db8af2be8f72e191a6d13494f0cbdf1fa690adb90ab7b08f9309a596a9a90991abbf9f038cb28de30385e3eab501edeaeed556000a01b90184c78903000a02f201f7ef02000501b90183e4e373b3af26bbe51effa7178aa30f000707bf01bfcf02000501b9013ff91ef5220ce507001a01b901f701000601b901f92aab09861fe1d0fcd3df1387b0cae5b908d4e7c4f3f706ad9098f79302f1cd96fbfd01dde1c0fdcb7494ccda9534e6ba91db1fd789a49d0ac7d8b6df09b3d9ffcd099fd0939b03919dffef038ac5b18901f0dee6a956000a02ef01bcf402000a01b9019afe02000701b901b2ef74e7eb26f7f91effa717aeaf0acfa10699bb03ab9917000b01b901f901001a01b901d501010000000cff2ab109861ff0adacb0e913909b9ad0bf08d8e9bad39106b08988f09502f2f8be9bdb01dec8a5aa9d74cab8908334fef6cd8d1fe5e0e1bb0acccaf5e909b887f38b09a3f4dfcd0392d7fbd9038bfc9fef01f1ceb0cf5d000a098401ffd4ad03000901b601929eab03000501b60185f0d968b5972789ff1effa717b9990ad4970699bb03acdf18000901b601220cff03001a01b601cb010005039701c502000d832ab5098613968cfac2c308dbc08992cd06b284a8ebc102f3ead8b0ef01df8ce89da974eeaab3f7358f9ef4d91fefc5dfcf0acfeccac509bafbeadf09a6e2bd990393d3f8f5038cf694b301f298e29354000a01e1018adef903000901e10193e8ff03000601e10199f568b5972796831effa717c0b50ad7bb0699bb03ade317000b01e1018301001a01e101c401020000160701041e0e1812010401330f0103010101120000000e085a0101012e021001010104020e2a000a07a7010d852ab70986139985eabbc508dcebb0b2ab06b381f8e99702f4a3e5bbb901dfaf89d6ef7580a3c5f13597b388bf1ff4b89ed90ad1bdb4f309bcb5e6c909a899abff039491f7c3038db38ed501f2bdfaf551000a01b60190a49f03000901b60194ce020006049f0186aec368b597279c851effa717c4830ad98d0699bb03aea518000b01b6018501001a01b601c101010000109d02000d9d2acf098613bcb0a9e7dd08ecf387af9306bee5b8cd9f02f9d182bab101e2ca9b89b776d7d19da935f9a4f68720af9693d10ae587b19b09cdedb4c109b9abddc70399f9e6eb03938ec9ed01f5fca48d5a000a01b601d2e3e703000901b601a9bd9703000601b601a5eb77acd727e49d1effa717efab0e000701b601b4bd02000b01b6019d01001a01b6019c01020000109702000da12ad3098613c2a289d9e108efc9d5eecf06c0e0d8c8cb02fac39ccfc501e38eddfcc376fbc3c19d3689cd9dd320b8fb91e50ae8a985f709d0e1ac9509bc99bb93039af5e487039488beb101f6c6d5d15a000a01b301ddeeb303000a01b3018ba302000601b301cf8777d0e327f0a11effa717f6c70e000701b301b5c102000b01b301a101001a01b301960100050381010da32ad5098613c59af9d2e308f0f4fd8ead06c1dea8c6a102fafca9da8f01e3b0ffb689778dbcd3973691e1b1b920bdedd0ef0ae9f9f0a509d29ba7ff09bdd0a9f9039bb3e2d50394c5b8d301f6ebeeb351000901ce0124e3b3d904000901ce01abf2a903000501ce0188e3d577e2e927f6a31effa717fa950f000701ce01b68302000b01ce01a301001a01ce0193010100000809061b1206220d0104121a100206011016000701bb01108502000dad2adf098613d3f7a9afed08f7cdc1ad8306c6d2b8bacf02fd99eb8f8101e4dca6d5e777e79aacf936bac694b720d6aa8ca10af28e848b09d9bd939109c4e2d3f7039de9dbdb0396f69bfd01f8a5ea9d0186ccc6d33ee7feeb23bca1bb1190dce308fcc8fd05aff5c702b99fc50189cadb78bd872894ad1effa7188c9b0d87f50699bb03b8cd01d8b371ad33c31ef5210dad0aa70a910983038101e701a5694d372321150f0b07050301131084010201b400390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block60 (.nil))
      27 2071 0xc05011f120414041232110403010e0f000a04cb010be7299909861cfbb3f3a5c111b0b8dee3a707f38e93e7a905e5bdcaa18d02d184dbf7e301ca9cb794d569f6c1bbcb3092faecc51cf1e3a7c309d0cbe2c108c9d2b09308b7aafb8502edf0e5b102e7e3d3d701dbc3d6b763e4ca995b000501b701a1c3b303000901b701e09bf502b99fc579d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d951f000601b701831ef5220be706001901b701138302000601b701f329a509861d98ecd2dfd511c28dfeb9b307fb91ffa5dd05ebafaa939102d3dbaab79f01cbe9ffedf96ae298a7a730c3f3e3a91d8f92a1ff09dab0e0d508d2ae978f08bff493e902f0e4dd8502ead1b1a301dda2eb8364ca828d5a000501b701c3abaf03000901b701e5869902b99fc57ace856baed923e4f31effa715bcc509e1ab0699bb03a0b91f000601b701bf1ef5220bf306001a01b701e50100050394010bfb29ad09861dacbd92b18d11cdf1be9dbb0880bf9ca4d505efa5ea89e902d5bfdee1c701ccf385d4916ba9fcef8f30e4c4b2c11da2dc9ea709e0f48a8d08d89686b708c5cfcf8102f2dcd7bd02ecc59aab01deb7ce8b658dd2855b000501dd01d9f0d703000901dd01e8a2b102b99fc57ba0bd6bf6f123fcfb1effa715cafd09e7f30699bb03a2d11f000501dd013be71ef5220bfb07001a01dd01d1010100001b01200a3e1701130502040904060e000000060c3c1511420a0201010a22000b0ab4018729b909861dc9f5f1eba111dfc6ddf3c70888c387e38905f597c9fbed02d896ada18301cec0ceadb56c95d3daeb3195bda9a51dc08b98e309ead988a108e0f1edb308ce98e7e502f5d0cf9102efb2f7f701e096e2d765f389f93ee7feeb21fbd8d362000901b701ed8cd503000501b7019c916ce39524a1871effa715e0d109f1df0699bb03a5f517000601b701a31ef5220c8706001a01b701b50100050bf0010c8d29bf09861dd8d2a1c8ab11e8b1addecd088cc4fdc2a305f890b9f4ef02d9c1d4c0e101cfa7b2da876ccbbf90d931adf9e4d71dcee2d68109efcbc7ab08e59fe0f108d2bdb49702f78acafb02f0e9e6dd01e186acfd66a5e5f35b000501ba018cccd103000901ba01efc1e702b99fc57cd9fb6d99a724b38d1effa715ebbb09f6d50699bb03a7c71f000601ba01c11ef5220c8d06001a01ba01a701010000129f02000c9129c309861de2bac1b18711eea38dd0d1088f9bcc81df05fa8bd9f09b02dab3eed5f501cfebf5cd936cefb1b4cd31bea28ca31dd8c7d49509f2ed9c8708e893d8c508d5ab91e302f886c89702f1e3dba101e1d0dec166c7cdef64000501ba0197efa503000901ba01f18ff303000501ba0183976dbdb324bf911effa715f2d70e000701ba01a8d302000601ba01d51ef5220c9106001a01ba019e01020000129102000c9729c909861df196f18e9111f78dddbbd708939dc1e0f905fd84c9e99d02dbdf95f5d301d0d2d9f9e56da59ceabb31d6dec7d51de79f91b309f7dfdb9108ecc1cc8308d9cfde9502f9c0c48102f39aca8701e2c0a8e766faa9e964000501b701a8e3a303000901b701f3c58502b99fc57dc1816df3c524d1971effa715fdc116000701b701aaa502000501b7013cf31ef5220c9707001901b701129002000602f1019f29d109861e84e7b0dfc91282f19d9fdf0898cadedff10680fb89dff502ddc3ca9ffb01d1dbdfdffd6ded81b2a331f7af96ed1dfae98ddb09fea384c908f2a9bbab08dfab99ad02fbb8beb902f58eb38f01e3d58bef67bdf9e15a000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90e000701ba01acbd02000601ba019b1ef5220c9f06001a01ba01ff0101000011f702000ca329d509861e8ecfd0c8a51288e2fd91e3089ba1ad9fad0682f6a9dba102deb5e4b58f01d2a0a2d3896e90f3d6973287d7beb91e84ce8bef0a81c4d9a508f59db2ff08e298f6f902fcb4bbd502f688a7d301e49fbdb367dfe1dd64000501b701cacb9f03000901b701f8afa902b99fc57ebcd56edfe924f5a31effa716939516000701b701adc902000601b701af1ef5220ca306001a01b701f601020000000cab29dd09861ea2a09099dd1294c6bcf5eb08a0ceca9ea50686ece9d1f902e09a98dfb701d3a9a8b9a16ed8d89dff32a8a88dd11e989888970a888882dd08fb85a2a708e7f4b29102feacb68d02f7fc90db01e5b4a0bb68a3b1d561000501e101e190c703000901e101fbcbc103000501e1018f8d6fa881258dab1effa716a1cd0e000701e101afe102000601e101d71ef5220cab06001a01e101e501000501e1012f012f012b0306031001010c000000010305081011041b5a16070118150f0d1020000a02fa010caf29e109861eac88b082b9129ab89ce7ef08a3a598dde10688e889cda502e18cb2f4cb01d3edebacad6efccac1f332b8d0b59d1ea1fd86ab0a8ba9d7b908fdf999fb08eae28fdd02ffa8b3a902f8f6859f01e5fed1ff68c599d13ee7feeb22ecb39b63000801bb0104fd99cd02b99fc57fb8a96fcc8d2599af1effa716a8e917000701bc01b0ed02000501bc013deb1ef5220caf07001a01bc01dd0101000001070081000cbd29ef09861eceb59fb0fb12af86acb6fd08acd4abbbf3068fd7b9bcff02e49c8ebed101d5ddd5bf976ffa9abfc932f1ddbfe71ec49ebff10a96dfbffb09888efce108f4e297a70382daa9cb02fca0dd8d01e882ffad69bbc5c33ee7feeb2393ecc11190dce308fcc8fd0582eaf702b99fc50180c8cb70cab725c3bd1effa716c28b0d87f50699bb03b4d701d8b371ad3eb11ef5220cbd0aa70a910983038101e701a5694d372321150f0b070503011311c1010101bf00310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block61 (.nil))
      28 2363 0x12b022e0202011816040c0802010e000c04f5019928cb09861bbc8386ebbf10bdced0f3d90be2ef82f79b07bef59991d705bf9a9afbf303f6a580fd8902bfd1dddb9d01bfe49ed0ab64baccffb52dd4e8e8bb1bb2f28bbd0990fbaebf0890fdd2ed07ffcf99fb02daff9bcf02d59ab3a901d09990c95ed19ee766000501c301c5dfcd03000901c301c0e98b03000501c301aecf68b59721d6991effa7149a8f0997c10699bb0387eb17000501c30137fd1ef5240b9907001a01c301ed01000604ef019f28d109861bcadfb6c8c910c6b9a0dedf0be996ce9f8d07c2f78ef0f105c2938af4f503f8b29a8aaf02c0fd84fafb01c0cb82fcfd64f0b8b5a32deda5a3ed1bc1c9c8db0995ededc90895abc6ab0883f3e6ad02dcb997b902d6d1a28f01d188daef5f83fae166000501c001d6d3cb03000901c001c39e9d02b99fc573ecb968b59721e89f1effa714a4f9099cb70699bb0389bd1f000601c0019b1ef5240b9f06001a01c001d901000504e901bf02000ba728d909861bdeaff69a8110d29ce0c2e70bf1cbb2d4a507c8a4abefe905c689caebcd02c2e1b9a5a301c1d488e39565b89cfd8b2e8df5f3851bd593c583099cb19781089b93b5d30889cfa1c502deb191f102d8c58b9701d29dbdf75fc7cad964000501ec01ed98f303000901ec01c6bab503000501ec01bef168b5972280a71effa714b3b109a2ff0699bb038bd517000601ec01c31ef5230ba706001a01ec01be0100050dff0102020201051201018420042807010c0106061200000005010301181813591a030718171a24000c04d201ab28dd09861be8989682dd10d88ec0b4eb0bf5e5e4eef107cafafaafa505c884eae6f902c3d3d3bab701c298cbd6a165dc8fa0ff2e9e9e9ad11bdef8c397099fd2ebdd089e87ada7088cbcff9102dfad8f8d02d9beffdb01d2e7efbb5fe9b2d560000501bd01f8bbc703000a01bd0188c102000501bd01e88d68b597228cab1effa714bacd09a6a30699bb038ce117000601bd01d71ef5230bab06001a01bd01b10100050dfc010bad28df09861bed8ca5f78b10db87b0aded0bf7f2fdfc9707cca6a1cf8305c982bae4cf02c48ce0c58101c2baed8fe765ee88b2f92ea6b2aeb71be3eb82a109a1a3d68b089fc1a991088df3edf702dfeb8ddb02d9fbf9fd01d38d889d5ffaa6d33ee7feeb1ffe8cf169000901c001c8efc702b99fc574fcdb68b5972292ad1effa714be9b09a7f50699bb038da71f000601c001e11ef5230bad06001a01c001ab01010000149902000bb328e509861bfbe8d5d49510e3f28098f30bfe9ac9a48907d0a897ae9d05cbfbaaddd102c5b887e4df01c3a1d1bcb966a3f3e8e72ebeeee9e91bf2c2bfbf09a696959508a3ef9ccf089298baa902e1a589c502dbb2e8e301d3fcd2c360ad82cd6a000501d5018f80ef03000901d501cba4d902b99fc575bac568b59722a4b31effa714c98509aceb0699bb038ef91f000501d50138ff1ef5230bb307001901d5011498010200001a020711081614060f084004020414000c09aa01bf28f109861c99a1b58ea910f5c79feeff0c8ae9dff3ed07d8ac82ecd105d1ed8acfd502c88ed6a49b01c4ef9a95dd678fcad4c32eefe7e0cd1c8ff1b9fb09affb93a908accb83cb089ae1d38d02e499819902dea0c6af01d5dbe78f6192bac160000501c001b0e8eb03000901c001d08efd02b99fc576b69968b59722c8bf1effa714ded909b6d70699bb03929d1f000601c001bb1ef5230bbf06001a01c001f3010005068101d702000bc928fb09861cb1e684d48f1184a3cfcc890c95abddb6ab07df84c78ba705d6e19ac48302caac97d98d01c69ac1b5bb67e9a8aea52f98ccc3cb1ca8adf5ad09b88fa78f08b3eceedd08a1f3fd8b02e6cefa9f02e0d1a9d901d795e2f961e6feb764000501c001ccffbd03000a01c001929b02000501c0019d9f68b59722e6c91effa714f0df09bef10699bb0394fb17000601c001ed1ef5230bc906001a01c001d60102000013d102000bcb28fd09861cb6da94c8bd11879cbfc58b0c97b8f6c3d107e0afeeab8505d7deeac1d902cae5a4e3d701c6bce2ef8167fba1c09f2fa0e0d7b11cada0b4b709b9e091bd08b5a6eac708a3aaebf102e78cf8ed02e18ea3fb01d7bafbdb61f7f2b56a000501c401d2d0e703000901c401d4f9a103000501c401b1ed68c5e122eccb1effa714f4ad09c0c30699bb0395c117000501c40139f71ef5230bcb07001a01c401d0010200000107008113c502000bcf298109861cc0c2b4b199118d8e9fb78f0c9bd3a8de9d07e386bceac105d9da8abd8502cbd7bef8eb01c781a5e28d689f93e4932fb188fefd1cb785b2cb09bd81e69908b89ae29b08a698c9bd02e888f68902e28898bf01d885ad9f6299dab16e000501bd01ddf3bb03000901bd01d6c7ad03000501bd01db8968e9ed22f8cf1effa714fbc909c3e70699bb0396cd17000601bd018b1ef5230bcf06001a01bd01c401020000000bd1298309861cc5b6c4a5c71190878fb0910c9de0c1ebc307e4b1e48a9f05dad7dabadb02cc90cc83b501c7a3c79bd368b18cf68d2fb99d92e31cbbf7f1d509bed2d0c708b9d4de8508a7cfb8a302e8c6f4d702e2c592e101d8aac68162aaceaf67000501c001e3c4e503000901c001d7aeb302b99fc577efd768fbf322fed11effa714ff9709c5b90699bb0397931f000601c001951ef5230bd106001a01c001bf0101000013b502000bd5298709861ccf9ee48ea31195f8efa2950ca1faf4868f07e788b2c9db05dcd2fab68702cd82e698c901c7e88a8edf68d4ff9a812fc9c5baaf1cc5dcefe909c1f4a5a308bcc8d5d908aabd95ef02e9c2f1f302e3bf87a501d8f4f7c562ccb6ab6a000501e901eee7b903000901e901d8fcbf03000501e90198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601e901a91ef5230bd506001a01e901b401020000030502181826040516011a0d04040301100000001f1d0f0305011315070118240b020e28000a01c4010bdb298d09861cddfb93ebad119ee3bf8d9b0ca8a2bfae8107eb8aa8a8f505dfcbeaaf8902ceae8db8a701c8ceeebbb1698aeacfef2fe281f5e11cd4b4ad8709c6e6e4ad08c0f6c99708aee1e2a102eafceddd02e4f5f68b01d9e4c1eb62ff92a53ee7feeb20ffdbb71190dce308fcc8fd04dbb1d102b99fc578d6dd69d691239cdb1effa715919d09cdd30699bb0399f101d8b371ad3ac71ef5230bdb0aa70a910983038101e701a5694d372321150f0b070503011313a3010101ba002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,true⟩],1327,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block62 (.nil))
      23 2532 0x901180e090116020b0c1405170e0b0f00090a910118c1020004000601e00119b7f8bbd4b90fa1c8a3e5ef0af3b3d0b6bd12000c01ce0103d1919ae7bf06000601c80102978aa9d7d906000601c2017eedb5edd705000501bd013b99bba28f05001901b8010503ab014f01b3012901001b01b30118c0010ca3024ca7e9b2fdab0aaf27e1098606f7fdf8ffe1058b988bf7a502a7ffa8aacb01b1ccb1e6ad5d83b8c7f32aa4bccf9d19afbdfcab08babfa9b907c3fdaffb07b3f3a9dd02c1a9e5a902bbfbe39f01c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c3049693cd02c0befb6aeaa969869f5dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6fbb33eb1eb3210aaf019a001902ba010ca001040000010403010118360d0461162c0e0f031402011219000a10e6010602a3011a8baeca8ec70fd3cf92ef910b9793fb98c3078ede949b9f180006028b0103dd86d3ddc1060006028501029e9dcbeba706000601ff0101828db9dfa906000501f9013cdbce92f105001901f4010506e9010a01ef010506e9010601ea01c2b8818704000606e9018d9ed893018af1938509000501d60159f0cfaf58b0ddc955d3cfef41f4dcab40e880ad3ee7feeb2f8a9db12ea5dbd72ceeecf11dfaefe51dbaf4c31cc6c5a530003401ae013801001b01ae011791010bc9024ea28bdeabd50ad128830986059befdbcfdb02afca86deb501b692eab8d35fb4c3f98d2baf939fe31a82d8acd508d69db9c707dcd6e98507cc9885a302c9c7cdd702c48881e101c5de9550000605930141f4dcab1dfaefe511fcf6a309b59fbd10000501d801c8da856dc8d76bdee15ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef5200ad12a001a038001c8010300000006000601dd011a9a8af9ebd10fdcb9e2da970b9dbbc6c0b50792e089fab9059ee8cbc8dd03df93eceae724000601b901029fbf8e8cf106000601b3010182d6ef91bf06000501ad013cfdefccb705006901a801280ad703001a03bf01f5010bbf024ecea0edc2f30ad72889098602b0f5adfe9301b6f9cee5a55feaafaefb2bc7cfdb951a91afe9f308db8ff8d107e184dcc307d0bcd1d502cb81c9c102c5bef0c701c6cddfa74a000603d60199f58d1e8be3e3128788d509bac7cb0f0005029701ca93c36e86c16c9bc760af85208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad72a001a03d601ba01030000090b043014180201010e1f0102140401101600090a800116db02000400060296011aa8e7a9c8db0fe5a4b2c59d0ba3e391e8a70796e1ffd9d305a1e1bbc1df03e1a185f88d24000601f20102a0e0d0aebb06000601ec010183a0a4c3d506000501e6013da09185fd05001901e1010506c4010a01dc0102ba87fa9705000601d701c493b99b01bcb7fcc1018ebe8bb7018c8df28113000501c3015ad687a304003c01bf012f0add03001a039301da0109041015021003020301010201010101021e0c010101010118054efab5fcda910add288f098602b2a0d59df101b7e0b391f760a09ae4e92be08c96c71aa087a79108e082b7db07e5b2d08107d4e19e8702ccbbc5ab02c6f5dfad01c7bda9cd61000506b10142bf8def1e9cd7e112919b8709bfefd905daf4a102cbcd816ec4ab6cd8ad60e59720a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51f0add3f001a02f201ad010400000006000601d9011abcb7e99a930ff187f2a9a50bac97f69dbf079c8f9cd8cb05a5d7fbb8b703e487fcdf9502b48589c89902a2b7fe85f330000601a90101848296b19d06000501a3013dcde8a885050065019e012701001b019e0116b7010b9f024fb5a7bbceb90ae52897098601b8e9b8f88f60e7ffacd12c80dce5df1ab3d1a3b908e6c5e19307eb9abfa907dabcd99f02ceb3bfe302c8e9c8b501c8d28cd55b99d79b42f0d9c71eb39d89129ede9f55000501f201abf1ef02b99fc56f96e368b59720b9e51effa713bca308eced06bee102f9cf01e2c971ad35f91ef51d0ae52b001901f2010b9b0103000005013129070101011701140611060e150008059701ed02000af728a909861ae8ccf8b1b1108bc7e1eab70bbf8ed8959507a894fdf69905aec2cba3bd03eaafc8878702b886ffa7b302a69cc4ead101bb9de5fe850185deb6c7df6289c1ce9b3eb4ccd4d72cca9297f51adfd7db9308f59d9eb107f8a499e307e7aabeb507ae97eec502d2e1b3a102cd8e94e701cba0ebc75cb1eb8942cfd0fb1ee5f9831295dbf3018c000501ca01b391a502b99fc570d0a168b59720eff71effa713dce10d87f506c9cb02fec501e5c371ad36d31ef5280af72b001a01ca01ec01020000000b8128b309861b8191c7f797109aa491c7c10bc9d0d5d7d307aeedc294ef05b3b6db97eb03edf09cc7f102baa4c0dca502a8a9ddf7f701bcc98d9de362e39fa7fd2cf2f6faf31af89496c508fdb1b29707ffc684f507eebce8b302d597aca702cfbef89101ccdae7b10186ccc6d3438ccb9d1f828fd512a6abe50180000501d901b794c302b99fc571b7a768b597218e811effa713eee70983e90699bb0381a31f000601d901851ef5250b8106001a01d901c501010000060301044e0c0704106361010c12000a059b010b8f28c109861ba3beb7a5d910aef2a196cf0bd8ad85b4dd07b89cd4f38105baa68b87c503f2e4acbc9f02bdb49ca6ab01beb8f7b0cd63e0efa5d32dac8485bd1b9ab5d08b0988e79ad90889dbe7db07f8bceffd02d8c9a2c902d2e9cfff01cedf94df5dfcdaf167000501de01a9c8fb03000901de01bce5ed03000501de01c7c968b59721b88f1effa7148889098fa70699bb03858d17000601de01cb1ef5240b8f06001a01de01910101000007080901261c19051815110501050e14000903c001158302000b9328c509861bada6d78eb510b4e48188d30bdcc7b7cfa907baf3a3b2bd05bca1ab82f103f497e7efe302bea6b6bbbf01befdbaa3d96484e1c9c72dbcacad891ba49ace9f098c88efb5088ccfdfaf07fbaacdc902d9c59fe502d3e3c4c301cfa9c6a35e9ec2ed6b000501f301b4ebcf03000901f301beb3f902b99fc572f0e568b59721c4931effa7148fa50992cb19000501f3019901000601f301df1ef5240b9306001901f301158201020000100f1d2e130403131a0f010308010e0000000c040201170306101d151b12031601021029000701ce01010700810000000b9528c709861bb29ae782e310b7dcf181d50bded4d0dccf07bc9ecad29b05bd9efb80c703f4f1c5c9c502bedfc3c68901bf9fdbdd9f6496dadbc12dc4c0c0ef1ba98d8da9098dd9d9e3088e89db9907fce1bcaf02da839eb302d4a0bee501cfcedf855eafb6eb3ee7feeb1fbabcf91190dce308fcc8fd04bf9aff02b99fc57385b368b59721ca951effa71492f309949d0699bb0386df01d8b371ad37e91ef5240b950aa70a910983038101e701a5694d372321150f0b070503011314fb010101c700250101000100
      (by decide) ⟨663, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 225 0x108702040e060f091305042a0101161a0309070204120510851900053701f70100050601f30100050601e50100050601db0100050601d30100051f01cb021b290818090804020f06160915010e050fc91400052f01c30100050601ad0100050601a50100054001a10202031818770f061c100701020a050105010112050f9f1800051d019f0212010601042804180f02061917010c03090112050f9d020300000f91020100000f852400050601f70100052301ef02700601150409020d2906011818031103010112050eed020300000edf020100000ecf02012600450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block64 (.nil))
      36 175 0x11f90200050601e90100053701e1020f0303170143060327090d0403050e0502000011c5020a16120719110501120304180c020407100511c30203000011bd3200050601b10100050601ad0100050601a501000506019b01000506019702010000118b0700050601f90100050601d70100050601cd0100050601c70100051e01c5020e0305110603181815031817010d0a021005020000109f19000506019902010000109502010900450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block65 (.nil))
      36 225 0x14c30200051c01b502061e0d0f0e113601020a010a01011000056e0114af02010000149d0800052101f702021b1810502607030e0404021a151000056201f50100052501d90100050601d30100051f01c9021a080226330202010101161505190e0513c70203000013c31a00050601b70201000013a702170118110716161c110403020b0c0e050200001387022e080908020202011712090a05060101100513850203000012e93800050601d50100051801b9021b2f050419182004190c0a0502000012ab1300050601a101000506019302010000128302010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1319,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 223 0x108702080e2e092902010f0916050d08010e0510851500053b01f70100050601f30100050601e50100050601db0100050601d30100052301cb020201020101181701761a12020418030d080112050fc91800052d01c30100050601ad0100050601a50100053c01a1022014040b19080413052310080601060110050f9f1600051b019f020c0d03031d0f34010d1d02041403010110050f9d020300000f91020100000f852200050601f70100052501ef020c100103042704012b022f0103030a040203010214050eed020300000edf020100000ecf02012800450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1319,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block67 (.nil))
      36 190 0x11f90200050601e90100053501e1021303031718151b160d10070906010e0502000011c5021506032f02191c141601160201010e0511c30203000011bd3000050601b10100050601ad0100050601a501000506019b01000506019702010000118b0700050601fb0100050601d70100050601cf0100050601c70100051e01c50206072204221501011702180405030c011005020000109f19000506019902010000109702730929072a011917011206010c05109502031a00450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1319,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block68 (.nil))
      36 233 0x14c30200051c01b50213011632120512031606020708080e0502000014af02010000149d1d00051f01f702090202182308641701181a0215020e0513f51400052101d90100050601d50100051b01c9020d0a49151502260707010a0513c70203000013c31600050601b70201000013a702041a110204011811040311071406070403010103030116050200001387020a09040c0d121e180428060e08010e0513850203000012e93e00050601d50100052001b902150516040c0b010a18090203182107020304120502000012ab1b00050601a101000506019502010000128302010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block63 (.cons rankEight1155Head1297component_05Block66 (.nil)))
      27 550 0x18e70201000018c502020101010118014818390f150201480d07020201140518c10203000017970203070806080215191703181802070808100517933c00051f01fb0201000016df021534031011080401100601022a080e0516dd0203000016bb2000052101f1020a01020118181206070a0718180d0b01100515ed1600051d01c9020100001595020c042d042f0101181a0c07040c0515931800051b01870203010516030f081918141b0112030301100515850203000015810215021f0f30011814061701010c0514ff02020402020202012a023103180245013030260803140504000014f3020105071213051811040102171b0a07020202120514ef0203000014dd020168002c01010803920118e3020004000601db0119a99c8bf7af0f98ddd3fae90aed8c858ecb12000c01c90103cf8481da9906000601c3010295e8e7b68f06000601bd017ea480bbc105000501b8013af799e8c905006801b3012801001b01b30118e2010cbd024bfbd4a3e68d0aa927db098606f3fc83a0c705889f9bfea302a6d4818aed01b0e5cdb9db5ccdcd92852a8c8093eb19a0e6bf8d08b5cceaaf07bfcfbcbd07afceddab02bfefe9bf02bac4f4b901bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf68c9b95d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6fbb33cd1eb3210aa90aa70a910983038101e701a5694d372321150f0b07050301130cb1010401b700070101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block70 (.cons rankEight1155Head1297component_05Block69 (.nil)))
      27 266 0x18e90201000018c7020a0d011613062a060115031e0301060203010102140518c10203000017970207011b031602290402010a0705020f09020e0702140517934000052101fb0201000016df02181202010d1f07160232080403010601100516dd0203000016bd2200052301f1020101021b46011304010141020f3629090205120515ed1800052101c9020100001595020c0b022b1e0b0a01010b08051b150101100515931c0005150187021e2b05321213080516010a051585020300001581020f03310b0c7a0c2113090a0514ff020e181503230604021005041a07080701100504000014f3021206171915020b0e1803130101010e0514ef0203000014dd02015800350101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2084 0x10401020118061002185a0b13182a010402121300080b9701ed02000dd32af9098613f4bcf8f2970986b2fce2b906d1befdd0dd038290fef69301e7d6ffada579adc8e6fb3794dba395218cb6e1f30b8492a0d109e9c4d4c309dff58d8903a396f1c1039ffcaf834f000601b501a993a903001a01b501aec167bbcb2986d308000701b501998b02001101b501d301001a01b501ec01000501b501e502000dd92aff098613fd9da48ca5098ab09c85cb06d4b4b6d9b70383baded79901e8bcec818f79e2f5c3d137acfb9edf219afd92b90b88ff869309ededbea909e499d9bb03a4cf94e303a1b39de94f000501b50172dbb49b04001901b5018bebe367bbcb2998d909000701b5019e8102001101b501d901001a01b501e4010200000fdd02000ddf2b8509861485fdcfa6b3098eadbba8dd06d7a9efe2910384e4beb89f01e9a2d8d4f97a98a2a0a737c59b9aa921a9c3c2ff0b8debebd509f296a88f09e8bea5ed03a687b88503a2ea8ccf55000501ac01738dd58d04001901ac018ca98567bbcb29aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01dc01000602db01f12b970986099aa599929306e08a9afc9f0388e1dddbb101ebd49ed0b77bb8a8b6a9388dfb8d8721d596d4d10b9cb29c9b09ff90e5c109f5ac8b8303aab0a1eb03a78ed98145000601af01a4b7e303001901af018de0eb67bbcb29e0f109000701af01b1d902001101af01f101001a01af01c5010005048701bf02000df72b9d0986099ea2b8b5a506e2ffd484f9038a8bbdbcb701ecba8ba4a17bedd592ff38a69b88d121e3dd85970ba19f81dd0a83b9cfa709f9d0d7b503abe8c58d03a8c5c7e749000601ac01d6d8d503001a01ac019e8d67bbcb29f2f708000701ac01b6cf02001101ac01f701001a01ac01be01000505cc010dfb2ba1098609a0f5f7f7b106e4f8cfb5b5038afcd2d2bb01ecfdfeb1bd7c919dd0e338b6b0b0ad21edb6d09b0ba4bcf0890a86aa95eb09fcbeb58103ace3b1f903a9bfbcab46000501ac0174f899a104001a01ac01c6f967bbcb29fefb08000701ac01b9f302001101ac01fb01001a01ac01b901010000000dfd2ba3098609a29fd7d8b706e5f58d8dd3038bb59d9dbd01ed9ff7f88b7ca381efd538bebb849b21f2a3b5dd0ba68be79f0a87e2b98d09fdf5a3e703ada0e8af03a9fcb6cd4c000601af0188f9c703001901af018edbaf67bbcb2a84fd09000701af01bbc502001001af010dfd02001a01af01b7010005049a01a902000e892baf098609aa9a969edb06ebdfff9f87038e88dcdfc901eeebd19fdf7d8ddba98138eefafbaf228fb096e90bafe5b2a30a90b48cd90a86bebccb03b091aef303acea949949000501c50175edbbab04001901c5018fd5f367bbcb2aa98909000701c501c5b102001101c5018901001a01c501a801020000723006180f04050f09060c1b03010e14000709ab010f9d02000e932bb9098609b0eaf583f906f0ceb3d89d0390a3d1d6d301f095b180e57de6d0c3bb3997b09ed522a7d092b30bb7f086910a97cdbd833b000601a601b2c4bf8104000601a601badcc4ad76c19ce93e9eec0b000506ad0110fce303000e06ad0190bc8167bbcb2ac79309000701a601cdcb02000f01a601200e9303001a01a6019c01020000000e9f2bc5098606f6b9a5e9d10392f79198df01f1e18aa8b97ed1a9fce739c7f095e922c4dcf3bf0bc1c9d1950aa09f90cf37000601a901b5b585c504000601a901bbbba6f977a5decd3ebeb7d30c000501a90185b28b03000d01a90191b6c567bbcb2aeb9f1edb9b12b6dd0bd7b706929f15000501a901b701000801a9019f01001a01a9018f010100000f8702000ea72bcd098606faab9ccac90394d9bbc4e701f2e8f0c2f17f98baf8af39e89ae5a122d89089c70bc885aded0aa6809dd73a000601a401b7aadf9d04000601a401bca4cdb177e8dfe53ee1c4bb0c000501a4018efbb303000d01a40192889d67bbcb2b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000601a4011f0ea703001901a4010f8602000501a401f502000eb72bdd098603989e909cf701f4f8bcf7e10180a6dcefbf3aa8f0849122fef6b5d70bd4fce79d0ab1c2b7e72f0006019e01bb9692cd040006019e01bdf79aa178eee2953fa7de8b0c0005019e01a28e8303000d019e0193abcd67bbcb2bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b0006019e011e0eb703001a019e01f401000502ba01e702000ec52beb098601f6e68fe6830181a39ac7dd3ae1bacf9323a0effca50be0a5a9b70abbccaed5290006019c01bec48fc7040007019c01afbdc379e4849f3fe594c10b0005019c01b2eea903000e019c01bac767bbcb2bddc51edb9b12def90bf6cd069fd3140005019c018b010006019c011d0ec503001a019c01e601020000010700810ee102000ecb2bf109860181d8c7a4b33af9dacadd23afb6aceb0be5928ef90abff598bb2d0006019801bffcb2e9040006019801bffebaad7a96a5913fffbe8f0c0005019801ba85a703000d01980194f7e967bbcb2befcb1edb9b12e6d70bfbc306a29d02e5b101dae51b0008019801cb01001a019801e0010005019801dd02000ecf2bf509860181fc8fe2973b89eff2b923b98ff7ef0be8affda50ac2e5deff07a5ced5e103c0f79fd502b79a9ccb01c0b38dc97ab7e5dd3fd29d891ca5a5c111bee9fb08f28fb90485a9f702b6b2e10195a0d567bbcb2bfbcf1edb9b12ebeb0bfee706a3f902e5b101dba170a933871ed11c0ecf0a9b0a910983038101e701a5694d372321150f0b07050301130edc010200000edb021c1301100e0101140c0301050303010110050ed7021b151f01100c03010201020402010201010112050ed5020501c7003d0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block72 (.nil))
      33 2752 0xcc929ef09861ec7f8d1aae312ab959799d508aaf2adba9b068eb1dd88c702e3d0e4be8901d5b0bca59f6fe2c493c132e6fc88ef1ebde485a90a94cc81e3098699d39908fdabb08b038288c6b302ff8ebad901e7d1f78558000a01b9018cb402000a0bd10181e2ff03000601b901adb371b6db25e7c91edb9b16d7df0e000701b901b7fb02000501b9013eed1ed1220cc907001a01b901cd01000601b901cd29f309861ed1d5ba9d8f12b18089ab8908adc5ecfca70690aad8b98302e4c1f9d48d01d5f4afb2bb70868cd1a532f791b0cb1ec7bdd0ad0a97e9f08f09898a99dd0980998dd7038383b39f038088af9d01e89bd1f956000a01b90197cabd03000901b90183af9b03000501b90180d69f71dae725f3cd1edb9b16defb0f000701b901b98702000601b901811ed1220ccd06001a01b901c501000601b901d329f909861ee0a0d7c8d112b9e0b4c59708b1c38c9fb90693a091c1dd02e5ebd9b59301d6da9c86a570bbb9adfb338fb1ac951ed68480f30a9cd6d5d1098db383c30984bdda890384bbd6c10381bf9e8301e98a9aa756000a01b901a8aae303000901b90185e1c503000601b90193c17290f92685d31edb9b16e9e50e000701b901bad902000601b9019f1ed1220cd306001a01b901b901000605ea01d529fb09861ee58f8c81e712bcd5edcdf108b2ecec80bf06949ccf99fb02e6a4a4809501d6fc95ccf370cd9dcced3397bc80831edaf0e6b50a9ea5cce7098eeba6e50985f4c8ef0384f98cf70381fc98a501e9af87e156000a01bc01adf5c503000901bc0186c7d303000601bc01a7f772a2ff268bd51edb9b16edb30d871000050ec601bb9f02000601bc01a91ed1220cd506001a01bc01b50101000011ab02000cdb2a8109861ef3daa9ada912c5b698e7ff08b6ea8ba3d106979288a2d502e7ce83e19b01d7e282a0dd7182caa9c333afdbfbcd1ee9b796fb0aa392b2a909939490cb098a9995a10386b1b0990383b3878b01ea9dd08f60000a01bc01bed5eb03000901bc0188f9fd03000501bc0181e59972d991269ddb1edb9b16f89d0d94e706929f03bcf118000501bc013fc71ed1220cdb07001a01bc01aa01020000119902000ce52a8b09861f8c82afcb9712d481b693c108bdbaea88ef069c80bcdbeb02e9e8f8d8a501d98be281e371dbbfc3fd33d8919ef31f81d792c50aab9d8697099aadc0f50991abbf9f0388e4c0a70385e3eab501ebd5f3b160000a02f201dacbd503000901b9018cf8c303000501b90182cba773b3af26bbe51edb9b178aa30abeed06929f03a68518000b01b901e501001901b901119802000504ae010cf92a9f09861fbcd2bc86f312f197f0eac508cadca7d3ab06a5dda5ce9702ee9ee2c6b901dbdfa1c3ef738da9f8f134a8fbe5bf1fb29789d90abbb2adf309a8e0a1c9099fd0939b038dcae0c3038ac5b18901eec6b9f557000a02f50192b7a903000a04ae01f5cf02000601b90197c367bbcb26f7f91edb9b17aeaf0acfa106929f03ab9917000b01b901f901001a01b901060fe7010cff2aa509861fcb9dd9b2b512f9f89c84d308ced9c6f6bd06a8d2ded6f102efc8c2a7bf01dcc58e97d973c2d6d5c734c19be1891fc0ddba9f0ac09f93b509ad898baf09a3f4dfcd038f8383e5038bfc9fef01efb582a357000901bc0123ffd4ad04000901bc0197a7f903000601bc01d4e567bbcb2789ff1edb9b17b9990ad49706929f03acdf17000a01bc010cff02001a01bc01eb01000502f501e502000d832aa909861fd4fac2a4e112ffe38e968708d1ad86b8c906aacbda87ad02f0b9d7bdc301dd8981a4f573e69f93ab34d1b188e51fcab785a30ac3bd81e109aff9d1f309a6e2bd99038ffdf0d1038cf694b301effedd975a000a01b9018adef903000901b90193e8ff03000501b90184fdd167bbcb2796831edb9b17c0b50ad7bb06929f03ade318000b01b9018301001a01b901e401000607a001852aab09861fd9e8f6ddf71382d8c79ee108d2d6e699cf06abc897dfcb02f0f2a288c501ddaafaebc373f883b29d34d9bbdcd31fcfa3eae50ac58bf8f709b1b1f59509a899abff0390bba787038db38ed501f0a3cad10185afe75a000505e7012490a49f04000801b5010594cea904000501b50185928767bbcb279c851edb9b17c4830ad98d06929f03aea518000901b501220d8503001a01b501e10101000010bb02000d9d2ac3098613a5d9f4879908e2cbe3a69706b79dfc82b302f699a18cdd01e0c2adbaeb75cdb6a4f535babbcafb2089bdacfd0ad8bf8eff09c2d59cad09b9abddc703969cb48f03938ec9ed01f1ef92db6ee4eba75e000501b501e8eaef03001201b501878f67bbcb27e49d08000701b501ece506929f03b4bd08000b01b5019d01001a01b501ba010005079d01b502000da12ac7098613abc4e698cd08e59fa2e8a306b996f7b2ef02f78ab6a2e101e186a0c88775f0fee2d935cad0f2d7209396f8810adbdcfdab09c5c5e2f109bc99bb93039797a0fb039488beb101f2b8a5b76f86abf358000501b601f3aedb03001201b601affb67bbcb27f0a108000701b601f08906929f03b5c108000b01b601a101001a01b601b4010203000604af01000da32ac9098613aeba9fa1a708e6c982c9a906ba93b58b8d02f7c380ede301e1a89a8ed57682e381cb35d2dbc6c5209883ddc30addabf4c109c6fe869309bdd0a9f90397d4d7b10394c5b8d301f2dceee56f978c9956000501c701f8d0d103001101c70187c4b167bbcb27f6a309000701c701f1db06929f03b68308000b01c701a301001a01c701b1010100001e0622031b1f01060c010a100007078c0110a302000dad2ad3098613bd85bccce908ed99e1aec706bf81e9c4a302f9ddf5e4ed01e2d1f9efdb76dbd89c8535fb90e9eb20b0a3d98d0ae5b6c8af09ce97b6bd09c4e2d3f7039a87e7bf0396f69bfd50000501b2016feaedd73e9eec8f22f0c49d0c001101b20188aabf67bbcb2894ad09000601b2010af9f506929f03b8cd09000b01b201ad01001a01b201a201000604a001b92adf098613cec693818508f5949ff4eb06c4ecdbd5d702fcb1b5a6f901e49dd397af77c6b1d5b136abd0e0ff20cdb0ba990aef9093b309d6e98a8909cdabecdb039cf8ae830399e3f9c94b000601b901cfafbb03001a01b901a58367bbcb28b8b908000701b90183e102001101b901b901001a01b901910101000001070081108f02000dbb2ae1098613d1bbcc89df08f6bdffd5f106c5e999adf502fce9fff1fb01e4bfccddfd77d895f4a336b3dbb4ed20d29d9fdb0af0df8ac909d8a1adab09cee2dbc1039db5e4b9039aa0f3eb59000501b50170e08fe104001901b50189b9b967bbcb28bebb09000701b50185b302001101b501bb01001a01b5018e01020000108102000dc52aeb098613e086e9b5a108fd8edebb8f06cad7cde78b02ff84f4e98501e5e9acbf8378b18b8edd36dc90d89320eabd9ba50af8e9deb709dfbaddd509d5f585bf039fe8f4c7039cd1d79555000601b201b3f19f03001a01b2019fc767bbcb28dcc508000701b2018dcd02001101b201c501001901b201108001020000000dcd2af3098613ebdccdd8890982b5ddbfa706cec9c4c8830380e79f958d01e6f192d9bb78f89c8aa536fcbba7cb20fdf0b1ad0affa5bb8f09e59beadd09dbd0c0d703a1dece9f039ec5c09d01badcc4ad71f6f2b73e9eec8f1ca5a5c110fce3a708f28fb90485a9f702b6b2e1018af19f67bbcb28f4cd1edb9b12b6dd0b949506929f02e5b101d6b770a933871ed1210dcd0a9b0a910983038101e701a5694d372321150f0b07050301130ff5010101b6003f0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block73 (.nil))
      27 2268 0x40f1c1910021704030e1f03180d000910d201138f02000bf3299909861cf6ed8290b111addb81a3b707f1ef97ed9905e4c980b6bd02d0cfdda4b301c9fcd1c98569e5ede39b308bb1f2f51ced9df89309cf89fdb108c8a5e6e308bff493e902edb7a2a102ead1b1a301dba194c763d4f2895f000501b7019ca68303000901b701dfbca502b6b2e179bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601b701bf1ed1220bf306001901b701138e020005128e010bfb29a109861d8aa6d3f58911b9b0e5c69f07f79696f1b105e8baf797b502d2b287d0bb01cb84b7e3bd6aacfedee330abdcc2ad1d80d18e9b09d5c5da8908ce86f3eb08c5cfcf8102efacfbf902ecc59aab01dcb4caaf6497f3a15b000501ba01b2d18b03000901ba01e2d4dd02b6b2e17a90f96bf6f123fcfb1edb9b15cafd09e7f306929f03a2d11f000501ba013be71ed1220bfb07001a01ba01f9010005099d01dd02000c8729ad09861da7bd8ecc8d11caf1bbfabb07ff90d5b7d505eea5e9a8e902d585c792c701ccd0918b916b97d8988f30dc9cb9c11d9dddefa709df9fa58d08d6d8c7b708ce98e7e502f29dc2bd02efb2f7f701de91db8b64fcb5855e000501d001d491d703000901d001e7b9b103000501d0018bbd6ce39524a1871edb9b15e0d109f1df06929f03a5f517000601d001a31ed1220c8706001a01d001060de101023601050c19051319020312070e0e000804c601cf02000c8d29b309861db688abf7cf11d3d1e794c908838df4dae705f19ba2b1c302d6afa6f3cd01cdb5fddefb6bcd84f4e530f4bcb58b1daca49fed09e48c8acf08db81b19d08d2bdb49702f3d5e5df02f0e9e6dd01df80a3b965aed5f75e000501ba01e4f1fd03000901ba01e9ebdb03000501ba01c8df6d99a724b38d1edb9b15ebbb09f6d506929f03a7c717000601ba01c11ed1220c8d06001a01ba01ce01000501ba01c502000c9129b709861dbfe594e9fb11d9bcd9a5fd0885e1b49cf305f3949de1ff02d7a0bc89d101cdf9f0ec976bf0cdb2c93184d1dce71db5fdeaf109e7a9f8fb08ddf1f7e108d5ab91e302f4d0d2cb02f1e3dba101dfc9fead65d096c33e9eec8f21f087c166000901ba01ebb7f702b6b2e17bf1cb6dbdb324bf911edb9b15f2d709f9f906929f03a8d31f000601ba01d51ed1220c9106001a01ba01c4010005069301b702000c9729bd09861dceb0b295bd11e29d84c08b0889ded3c08505f689d6ead902d8ca9bead701cedfddc0816ca5fa8f9f319cf1d8b11dc4c49bb709ec96debd08e29ae1c708d9cfde9502f688f5ed02f39aca8701e0b8c6db6682b7b55e000501d20180e7e703000901d201edeaa102b6b2e17caeed6df3c524d1971edb9b15fdc109feef06929f03aaa51f000501d2013cf31ed1220c9707001a01d201b601020000241c11031718191703030e01010102011016000701ce0112a502000c9f29c509861de1ea83fa9511edf2e8e2f3088f85d2c49d05f9fbcdcbd102daacc696df01cfe7c3dab96ced8b8ae731bd9ca7e91dd7f7b1bf09f2d2bb9508e7fbeecf08dfab99ad02f7fecfc502f58eb38f01e1cbfcc366c5b8cd5f000501cd019792ef03000901cd01f182d903000501cd0180c56ebbdd24e99f1edb9b168bf90a85b706929f03acbd17000601cd019b1ed1220c9f06001a01cd01a4010200000f0310020b211d04310c04090c12000a08f8010ca329c909861debc6ececc111f3dddaf4a70891d99286a905fbf4c8fc8d02db9ddbace301d0abb6e7d56d90d3c8cb31cdb1cfc51de1d0fcc309f5f0a9c108eaecb59308e298f6f902f8f9bcb102f688a7d301e295d7b766e6f9995b000501ba01a2a8b303000901ba01f2cef503000501ba01a9b16edfe924f5a31edb9b1693950a88db06929f03adc917000601ba01af1ed1220ca306001a01ba019b01010000128b02000cab29d109861dff80bed19911ffb3bf978f089780918ac105ffe6bfdd8502dd8085d8eb01d1b39d828d6dd7e4c49331eddc9efd1df58492cb09fcac869908f0cdc29b08e7f4b29102faef968902f7fc90db01e3a98d9f67a9fab164000501ba01b8d3bb03000901ba01f5e7ad02b6b2e17dfb896fa881258dab1edb9b16a1cd0a8fa306929f03afe11f000601ba01d71ed1220cab06001a01ba018a01020000128302000caf29d509861e88dda7c3c512859eb1a8c30899d3d0cccd0681dfbb8dc102ddf19aeeef01d1f7908fa96dfbad81f731fdf1c6d91dfeddddcf09ffc9f4c508f3be88df08eae28fdd02fbea82f502f8f6859f01e3f2e89367cbbafd64000501ba01c3e8ff03000901ba01f7b3c902b6b2e17ea3f56fcc8d2599af1edb9b16a8e90a92c706929f03b0ed1f000501ba013deb1ed1220caf07001901ba011282020005038a01e502000cbd29e309861eaae296d3df1299d4c0e5b908a2f7eef3f70688c6eaf79302e0fda4fbfd01d3e4e2fdcb6ef7eada9532b6bc91db1ea0d7a49d0a8af2b6df08fdc7ffcd08f4e297a702ff97ffef02fca0dd8d01e5f4e6a968c0dd875e000501d001eaf4ad03000901d001fcfeab03000501d001b2ef70cab725c3bd1edb9b16c28b0e000701d001b4d702000601d001b11ed1220cbd06001a01d001e4010200001b040301010629142f2a050403010e14000702fb0111dd02000cc129e709861eb4beffc68b129fbfb2f6ed08a5cbaeb683068abfe6a7cf02e1eeba928101d4a8d68ae76f9bb397f932c6d1b9b71eaab0efa10a8e90a58b0980b8c69108f7cff4f3038092ecdb02fd9ad1d101e6bec19d68e29dd33e9eec8f22f689f167000801bb0104fecac702b6b2e17fdbdb70eec325cfc11edb9b16c9a717000701bc01b5e302000601bc01c51ed1220cc106001a01bc01dc0102000011d102000cc729ed09861ec38a9cf1cd12a89fde90fb08a9c8cdd995068db59fb0a902e39899f38701d58ec2ded16fd0dff4cf32def1b5811eb8f79fe70a92fd8acd0984e1aff708fbf4c1a50381cb8ffd02fed1c0b701e7ad89cb0185afe7d73e9eec8f2386ea9710fce3a708f28fb90580fcf102b6b2e1018098fd71a4d525e1c71edb9b16d4910d87f506929f03b7b501d6b770a93ee31ed1220cc70a9b0a910983038101e701a5694d372321150f0b070503011311d0010201bf00330101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block74 (.nil))
      22 1867 0xbad28d309861bccd4d6bfaf10c7ccb3f2e90be9ffdbf6cb07c3ba80a8c705c2c491a6a302c193aae2ed01c0d8b3a1db64f7b9aa852df0bcfbeb1bc3be978d0996bfb2af0895f494bd088df3edf702dcd1b1bf02d9fbf9fd01d1979dd95f8ac7d762000501d101d8ed9d03000901d101c3c6bb02b6b2e173f4bf67bbcb2292ad1edb9b14be9b09a7f506929f038da71f000601d101e11ed1230bad06001a01d101db0101000015051817271e041719010f000c01e401b328d909861bdb9ff3eaf110d0acdf8cf70bf09ffae4d507c7b79fcbd905c5b9caaefd02c2bd8ac3f301c1be9ff5c565ace686db2e88dcf7b51bd284c7d3099bac97f1089a9cfea3089298baa902de89d4e102dbb2e8e301d285e6875fbce8c93e9eec8f1fe9cdc368000901e401c5f8e502b6b2e174b1e167bbcb22a4b31edb9b14c98509aceb06929f038ef91f000501e40138ff1ed1230bb307001a01e401c701010000242d11040b0e0301011404250b12000503a401061f019f030d0a1a0e010a0a0c000b06bc01bf28e509861bf8b6aec1f510e1edb5c1930bfce0b8c0e907cfb1de91fd05cba4bcc0b102c590ca85ff01c389f99d996697bfc0872eb99ceec91bef91a8df09a585e2f508a2eed1ef089ae1d38d02e0fa9ba502dea0c6af01d3e2f6e360a1aaad60000501c0018b8e8f03000901c001caddb902b6b2e175aca567d9bd22c8bf1edb9b14ded909b6d706929f03929d1f000601c001bb1ed1230bbf06001a01c001a101010000148302000bc928ef09861c90deb4dfe310f0b8d2ecd50c879696cdcf07d682bcf79b05d092f0f9c702c7abbefd8901c4b3d8fe9f66f0b4dac12ee1d291ef1c87b1a4a909ad90b6e308aa88829908a1f3fd8b02e3adabb302e0d1a9d901d59b9a8560f58beb6a000501d601a783f903000901d601cedbff03000501d60192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601d601ed1ed1230bc906001901d60114820102000015032a0c261c18030c040301010114000803a70113fd02000bcb28f109861c95cce998f910f3ae8bf5af0c89a0f69cfd07d7ac9cd8a105d18faed1e502c7e489c88b01c4d5d2c4ed678298f9b32ee9dce5dd1c8c9e89eb09aedfadf908abc0a5bb08a3aaebf102e3eae1e902e18ea3fb01d5c087bf6185ec9165000501bd01accedb03000901bd01cfc28d03000501bd01a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c117000501bd0139f71ed1230bcb07001a01bd01fc01020000000bcf28f509861c9fa9d28ba510f998fe86e30c8db6b5bbd907d9ffdc9aad05d388aa82a102c8d59ede8f01c599c5d28967a5e1b7972ef9f28db91c95f7d4ef09b1fd9ca508aeb0ebff08a698c9bd02e4e5ced502e28898bf01d689e2b361a7acdd67000501e901b7e49f03000a01e9018ea902000501e901cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601e9018b1ed1230bcf06001a01e901f1010100002003011d131818150312060d010502041000000035120712181503030f0204300f0a0e28000b04ea01d128f709861ca49886c4bb10fc8eb78fbd0c8fc1958b8707dba9bbfbb305d484e7dabf02c98de9a99101c5bbbf98d767b7c5d6892f81fce1a71c9ae4bab109b3cc93bb08afe98fa108a7cfb8a302e5a3858b02e2c592e101d6aecfed61b88d8360000501bd01bdaf8103000901bd01d1f4b702b6b2e176e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601bd01951ed1230bd106001a01bd01eb01000504ea010bd528fb09861cadf4efb6e71181f9a9a0f10c93d6d4a9e307ddfcfbbdbf05d5fde38afb02c9fefebf9501c5ffb2a5f367db8e93ed2f929289831ca4be85b509b6ea81e708b2d9d5e508aabd95ef02e69df1f702e3bf87a501d6f8aae161d9cdcf61000501c001c8c4c503000901c001d3c0d303000501c0018cf7699fff238ad51edb9b1586b309c8dd06929f03989f17000601c001a91ed1230bd506001a01c001df0101000013cf02000bdb298109861cbcc08ce2a9118ad9d4baff0c99f6f397ed07e1fa9ae0d105d8f39c93d502cba8dea09b01c6e59ef9dd6890baf0c32faab284cd1cb384b5fb09bbd6e7a908b782bfcb08aee1e2a102e7d6959902e4f5f68b01d7e6f38f628beec16a000501ed01d9a4eb03000901ed01d5f2fd02b6b2e177ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501ed013ac71ed1230bdb07001a01ed01ce010200000d05102118111c022604040101020e0000000f0c040115071304012d0201181205010c020605142c000a01c4010be7298d09861cd9d6c7b9ad119c9aaaef9b0ca6b7b0f48107e9f4d9a6f505dede8ea58902cdfc9de2a701c8b0f8a1b168fb94a9ef2fdaf1fbe11cd091978709c5b0b2ad08bfd4939708b7aafb8502eac6dbdd02e7e3d3d701d9c483eb62f0b0a53e9eec8f20fae5b710fce3a708f28fb904dad7d102b6b2e178c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d9501d6b770a93b831ed1230be70a9b0a910983038101e701a5694d372321150f0b070503011313ad010101ba00250101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block75 (.nil))
      24 2170 0x1000601d9011a9dcdf6b5970fdec8adb9c10b9efce9cdd30793db8982ef059fc2e4bdeb03dfd4a399f124000601b501029fe5e1f5f706000601af010182e8b892d906000501a9013d868991a105006501a401270ae503001a03c001f1010bbf024ed8e9e39fc50ae5288b098602b19eadd6a501b7929bb3e35ff7a0d1fd2bcdbdb0f31a94f1d0c508dca5f09707e28a9ef507dabcd99f02cbae8aa702c8e9c8b501c6e8b9b15aafbcff42a2e8bb1e8fe9d51289bfb35a0005029c01a6eac302b6b2e16e95a767bbcb20b9e51edb9b13bca308eced06bee102f9cf01e2c970a935f91ed11e0ae52b001a03b501b801030000092a01161604181404020b010502031400051401041d0e07031814041401110a0e0901011011000a0bb6010601f3011ac9afceb7dd0ff8e9af87eb0bb1ddc697f1079fd2e6eca505a8a38fd7f903e5f4c287fb02b59bccf9b702a3c5f4b7fd01b9c3e1afa10184c2d7eaf33c000501b7013debf5e58b05001901b20107a5ced5e105000a01ad0102b79a9ccb05000601a801c7eef2f101badcc4ad018feeb1e10e003e0199012c01001b01990116a3010b93024fdc8eeba7970af7289d09866197a6e7ff2c969da3d11ac0c4e29708eaeca0dd07ef84dca707e7aabeb502cfd6f48d02cd8e94e701c9b492bb0185afe7d742cfd0fb1ec28ac71295dbf350000501d401ae81c102b6b2e16fcd8d67bbcb20eff71edb9b13dce108fbcf06929f02fec51f000501d40136d31ed11c0af707001901d4010b9101030000000b8128a709861ae1d7d4d5cb1087b4ccb3ad0bbc93a4a4d707a6a3c5d1c305ad91c4918f03e9b18c8c9d02b7b6c1f0c102a5d0d487ab01baedc190a70185bbf7d4e561f09c82b93ea4c0b08d2cbed2c6f71ad8e4dde108f2f6f4cb07f69e8cd107eebce8b302d28a849b02cfbef89101caecb5dd5c9a81933e9eec8f1ede80b10187000901c901b2808702b6b2e170b39b67bbcb218e811edb9b13eee70983e906929f0381a31f000601c901851ed1270b8106001a01c901fb0100050c92010b8f28b509861b83dcc3e5e5109beadbf0a30bcadec1d09907afc7e3f8ed05b3f8f3fae103ee9fc0c5b302bac2cbfdcf02a8c68d908501bcdb93fec962ecd9dad72cf79d91f91afadea4af08fe9fb6e50880a883bf07f8bceffd02d5b8819502d2e9cfff01cceeb3f35d8fa39d6d000501cc01858bdf03000901cc01b7cae903000501cc01c29567bbcb21b88f1edb9b148889098fa706929f03858d17000601cc01cb1ed1250b8f06001a01cc01c50101000015b702000b9328b909861b8db9acd89110a1d5ce81d70bcef480eef507b29ba3baf905b5f1efab9d03efd1aafaa702bbb3e193d302a9b0e6c9b101bd9f878be56390a298bb2d87b2b9d51b84b7efb30981bda591088398ca8307fbaacdc902d6b2ee8102d3e3c4c301cdb88ee75db0e3e976000501cc0190a1a303000a01cc01978502000501cc01eb8167bbcb21c4931edb9b148fa50992cb11000501cc019901000601cc01df1ed1250b9306001a01cc01b601000501cc01af02000b9528bb09861b92a7e191a710a4cb878ab10bd0fee0bea307b3c5839bff05b6eead83bb03f0aaa094e102bbecabded502a9e693a68701bdc180d2b363a286b7ad2d8fbd8dc31b89a4d4f509838c9ca70884d0eda507fce1bcaf02d6f0a4b702d4a0bee501cddcfca15dc1c48f70000501c60195ec8503000901c601b9fd9302b6b2e171ffb767bbcb21ca951edb9b1492f309949d06929f0386df1f000601c601e91ed1250b9506001a01c601ae0102000015a102000b9928bf09861b9c84ca83d310aab5f99be50bd5949fdcff07b698c2de8b05b8e7a8b3f703f1dc8ac9d502bcddc0f4d901be84f3dfcf63c5cef5912d9fd2b59f1b92fe9ff90986aa8ad30887c1b3e907ffcf99fb02d7eb91a302d59ab3a901cea6d7955de384db70000501f701a181c903000901f701bbc9af03000501f701a8a367bbcb21d6991edb9b149a8f0997c106929f0387eb17000501f70137fd1ed1240b9907001a01f701a001020000161a1203030e1d020201140413050d0902160005048c013f070112071701180e0a13020317010e010501041415000b01eb019f28c509861baacfe7af9510b396a4b5f30bdbb4becb8907ba95e2819d05bbdce1bcd103f3e6ea998302be87a0d5df01beeae0b3b963fafbd1e72db7f2b0e91ba1c4d0bf098b96f095088bea9dcf0883f3e6ad02d9a3b4c502d6d1a28f01cf959fc35e95a5cd66000501eb01b1e1ef03000901eb01bdfbd902b6b2e172e5c567bbcb21e89f1edb9b14a4f9099cb706929f0389bd1f000601eb019b1ed1240b9f06001901eb01158b010100001a072a060316021818180d0107040e0000001a09141b01010513170d38050c25000b028901a728cd09861bbe89b993ed10beec88d8db0be3dfbd88c107bfbce185b505bfced89dc903f6cabf82eb02bfe9cb81e701bff2c6cdf164c28ccdaf2dd89d80a11bb4f7e6c70991d2cced0891cbaad70889cfa1c502db998e9d02d8c58b9701d0a8d5ab5ed8a6e5660005028901c88cf7030009028901c19491030005028901b79d67bbcb2280a71edb9b14b3b109a2ff06929f038bd5170006028901c31ed1240ba706001a028901ef0101000014202c01030117012401020202060e0000000310011c170105160c092c0102011801102800071a012e01110813051818181703030e02010101011213000a01ca010bab28d109861bc7e6a2869910c4d6faea8f0be7f4fca79d07c290a0c7c105c1c7d3ce8503f7fca9b7df02c0dae097eb01c0b6b9db8d64e5d58b932de8b2a7fd1bbed1b1cb0994f0bb990894bbf19b088cbcff9102dc93fb8902d9beffdb01d0f2b09f5ef9e7b13e9eec8f1fd3a2bb10fce3a708f28fb904c2e0ad02b6b2e173e08967bbcb228cab1edb9b14bacd09a6a306929f038ce101d6b770a938d71ed1240bab0a9b0a910983038101e701a5694d372321150f0b070503011314e1010101c000270101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 191 0xff70200052301ef02100a2f13061302021904110105010805070112050fed1800054301e70100050601df0100050601c90100050601c10100050601bb0100050601b90100050601ab0100051f019f020f0d270410011d2e0401030114010e050f9d020300000f91020100000f892000050601f70100050601e90100051f01e302211001070f044d301818040807060e050ee1020300000edf1a00050601dd020100000ed90238150416051601013408040601020e05021900450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block77 (.nil))
      35 202 0x11df0202040202011304020f0913055424300d04030302140511dd0203000011d32100050601d10100050601c90100050601bd0100050601b90100050601ad02010000119b0700050601f90100050601ed0100050601e70100050601e30100050601bd0100050601b70100053801b502060c050312064434130401010c0510b31200051b01a502021202051813040114020101330e0305100510a31600051f0193020100001091021a0304010101400719180f0918010e05108f02030000108302012200430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block78 (.nil))
      36 241 0x1487020100001481020f070131150313051611080104090b01100513fd0203000013f52300052001ef02040c0105181a181701101904030d01080201121500052401e30100050601d30201000013b1021a01071701020e6716030e0802240c01100502000013910212062701181c15071407090d0c05138f3000052301fd0100050601df0100051d01d102100503162e0609073a1402010c0512cf1200052101c90100050601bb0100053401a902081947120545690907050a0512a510000519019f0208025c0103110748620d010701010e05129d02030000128d0201000012850201000011e902012800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_05Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1307,2,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block79 (.nil))
      36 355 0x19bb02040413071730012f030a060301010101100519b90212040404060e0307180e0a1812050118020b01070103160504000019af02010000198d023e080211071503181107071019021304100519890203000017d5020a1c1e18151f1202020b05030301650005018b0117b702010000179b021206040d1c151b0101161704020c0a01100517990203000016f70201000016a9020a030519011a11055f19260702050a0b3a0005360115ff0200050601c90100050601bb0100050601b30100050601a502010000158f020205120410090f1b06170210080d0903101900051601f3021e041130191901020b01030204020e0502000014e70210011f04221b050e0903180216010e0514e3021d021a020185041605111902050c0504000014df0201000014cb0208140402170522050202310210040201100514c90203000014a502100307181305180e0701100a12060c010104040101011605027a00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1307,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 196 0xff70200052101ef021308052b01040e060418181b0a0f0005019f010fed0200054301e70100050601df0100050601c90100050601c10100050601bb0100050601b90100050601ab0100051f019f026b010a32230d120614030103080e0e050f9d020300000f91020100000f892000050601f70100050601e90100052301e30214180b0c1817010123010b0104080401070112050ee1020300000edf1e00050601dd020100000ed902110c171504110402190c05060e0407011005021b00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1307,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block81 (.nil))
      35 196 0x11df026413010427052c010315031804050f01100511dd0203000011d51d00050601d10100050601c90100050601bd0100050601b90100050601ad02010000119b0700050601f90100050601ed0100050601e70100050601e30100050601bd0100050601b70100053801b50225061816031601013a0a03020c0510b31200051b01a5020a1814040b0904181107030806030401100510a31600051d01930201000010910207162c110f02191a041004010c05108f02030000108302012000430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1307,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block82 (.nil))
      36 259 0x1487020100001481020b251812060a090202010b0d140301090d03120513fd0203000013f52500052001ef0212070303010a0e15331701120f010c010101121500052201e30100050601d30201000013b10225011723090417021a07090402010e050200001391020c0a01011814042907181107030e050101011205138f3400052701fd0100050601df0100052101d1020d03011812040218151b1802090c0101100512cf1600052901c90100050601bb0100053c01a902140e0e1c120f0402021b1501020909030301120512a518000519019f0217260c15040c05181e030f0301040e05129d02030000128d0201000012850201000011e902012800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1307,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block83 (.nil))
      36 360 0x19bd0217181433020111071602060408070e0519bb020a02020a05071334191c0e012200053301b9021104011a2a05011205011121070706010101120506000019af02010000198d0264061e1f01180f080130020f07010e0519890203000017d502070406020409115a061505070706024a00063f0117b702010000179b021e02141618170601111f020e01010601100517990203000016f70201000016a9020b041817021519032a080701070403390006360115ff0200050601c90100050601bb0100050601b30100050601a502010000158f0207181130010415040b0e04051400057a01051401f3020b1b3a0c04080c495e0d0e010c0502000014e7023c05071811070c0b01110601042902010217120514e3020804010129070414110103032f03070c0103120504000014df0201000014cb0206200c240b1a0b18021303010c0514c90203000014a50205131c021503170b0e1802070d0101011005027700450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_05Block76 (.cons rankEight1155Head1297component_05Block80 (.cons rankEight1155Head1297component_05Block84 (.nil))))
      18 2178 0x6223014120503021a0b010701010113000512ef01060103132c061604012e01010309020b1011000812dd01010e0701010113050e0802130203150318020a0904160000001900060f93010707d5010602b2011986ef9cc8ed0f848fc4abdb0adeafd5b1c112000c02a00103ca8ff1e5eb060006029a010292eff7bd8d0600060294017cf8d99be3050005028f013aa7a18cfb050019028a010503e0010a0285010503e0010502800101bcb7fcc105000703e001d1b1b10186ccc6d308000603e001a893e555d3cfef07000503e001a5fdb93ee7feeb07000503e0019b90bb2ceeecf107000503e001e2dbf71cc6c5a507000503e00190a3bd1af5daf707000503e001a1d0e11190dce307003001b3013c0aa703001a03dc01b5010cdb024b94cdd5dac70aa727cd098606eaccf0c2b50581afec8ec902a3c4a5c0e701aef5e3a6f15bcffd94af29d2f389a118fec585c708aa9781ed07b5b9d9d707ae97eec502bcbdf39d02ba87fa9701bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf048e8d9102bbd4d7699c9d68b5975cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b370a933c31eb3210aa70199001a03dc01da010300000006000602ae01198bddd182830f8784fdb4b50ae0bab580ef12000c029c0103cae8e780a50600060296010293a5a499e30600060290017d90f997ad050005028b013ab2c9cf950500190286010507b9010a0281010507b9010501fc0101bcdcc5ef05000607b90187ebdaff0186e6d6bd09000507b90156b8f48b55e49fe154eff0c33fb2a1f73ef497a53e9eec8f2da3f3d52cf7c7bf2cbacd9d1ce8a6d91ccc8acb2c000507b90195c5b31afaf7d91ad6aeab0b003401b3013b0aa903001a03a801a9010cd5024ba398f386890aa927cf098606ebf6d0a3bb0582aca9e6e702a3fcf08be901af97dcedbf5be1e1b3a129dafddd8f1983b1eb8908abe5f98307b6f1fcf907afceddab02bcfba9d302bac4f4b901be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf09879791048ef39f02bc91f969b0d368c9b95d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd70a933cd1eb3210aa90199001a03a801d4010300000e0602100504012c1c1815030211010202011218000903c0011987020004000601db01199aa8eeadc50f8fe5a8cec30ae6dad3eef912000c01c90103ccf3c6cfd306000601c3010294c5aaafe506000601bd017dd9d98a8b05000501b8013ad4c395e305006801b3012801001b01b3011986010cc7024bcefacb88cf0aaf27d5098606eff3efc6cd0585a1e2efc102a5a6cfecef01affdc9c1a95c978e8ff729f39dd8d91991f89bcf08b0d2dec507bb9ae6df07b3f3a9dd02beb3ccf502bbfbe39f01bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb9870491a5c902bdc9df69edf569869f5dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1eb3210aaf019a001902e6010cc30104000013020202150131100402181d0b01060510000000021b000502db0102312704052736032d031b101c0d030a1611000a0adb010602c80119ecfde9f9bb0fc1b1f2e2bd0b8a91adb4870786b9cbb8b318000602b00103d8db8f91ad06000602aa01029bd0a2d79b06000602a4010180f5f8bef5060005029e013c94f3fb9d0500190299010503f8010a0294010503f80106028f01c2b8818704000607a2018bfa9b97018af1938509000607a20187fa8358b0ddc954eff0c341a7fbcf40e880ad3e9eec8f2ed3b3dd2ea5dbd72cbacd9d1dd7fe811dbaf4c31ca5a5c11bfeebeb1be3b7811ad6aeab11e7fee711d6c5f510fce3a747003001bf013d0ad103001a03a901cf010d0405010b060f040d0203042f040201010112054dc6f9bdecb10ad127f709860595e5fbcbbf02ace8c3e89101b4bedbf1d75ec5b69d892afcd2eaa719e4b1d9b108cc90c8bb07d3d7bea107cc9885a302c6c7ea8b02c48881e101c3f7f2ed61000505a70141a7fbcf1dd7fe8111e7fee709aaa3f905d4a18d02c5dba16cc98b6bdee15ff8f31ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed1200ad13f001a039401e7010300000107008117b302000d000601e80119fbc987a4fd0fca929dfccb0b90b1cca291078ab6eadbc518000601d00103dae5eee0db06000601ca01029cf0a8ed9d06000601c4010181bed8b1d306000501be013cb6edc1eb05001901b9010503aa010a01b4010503aa010501af0101c3a5dd9105003d01aa012a0ad703001a03be01b2010bdb024df2db95eef70ad727fd09860598dbb4d49902ae92a3c99701b5a4c8c5c15efae2f9df2b94f2e5f119f2f889f708d0fdadfd07d880a88707d0bcd1d502c8808dad02c5bef0c701c4e6bb9b59ba9af541cce9891de8dea711f285b1600005029401a19fe103000502940186ad67bbcb208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed11f0ad723001a03cf01d90104000003020e0406111a1b010130050f0103011016000903bc0117970200040006028d011a8a94a4d0bf0fd2f2c996d90b96d1eb909b078eb489fed718000601f50103dcf0ceb08906000601ef01029e90af839f06000601e901018287b8a4b106000501e3013cd8e788b905001901de0107a5ced5e105000a01d90102b79a9ccb05000501d40101c493b99b01badcc4ad018d9894eb018c8df2810185afe7d719003d01bb012e01001b01bb01179601010202020101020517040b0741092204011112054e9ebcedf1bd0add28830986059bd0eddcf302afbc83aa9d01b68ab599ab5fb08fd6b52bad92e1bb1a81bebabd08d5ea93bf07dca991ed07d4e19e8702c9b8b0cf02c6f5dfad01c5d583c959ecbbe741f1d6c31df9becd11fc8bfb08f28fb904a3d28b02b6b2e16dc3cf67bbcb20a1dd1edb9b13adeb08e6a506b9f902f7b701e1a170a935d11ed11f0add0a9b0a910983038101e701a5694d372321150f0b07050301130bcb010401bf001b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_05Block86 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1297component_05Block85 (.cons rankEight1155Head1297component_05Block71 (.cons (rankEight1155Head1297component_05Block58 hcut03) (.cons rankEight1155Head1297component_05Block57 (.cons rankEight1155Head1297component_05Block53 (.cons rankEight1155Head1297component_05Block49 (.nil)))))))))
      25 1381 0x18b5020004000601db0119bcf0b39af70fa4c3b8a9e10af5c2bac2b312000c01c90103d1ebbe969106000601c3010297c0bef3d706000601bd017f8685a8f905000501b8013ba4f9f9c105006801b3012801001b01b30118b4010c9f024cb6d199d0e50aaf27e3098606f9aaa59ecf058c96bdb8cb02a8b8e1dfc501b1eeedecc35d95bfd19d2aacd78dd319b4b4a1e508bc91b5f707c5b8bc9507b3f3a9dd02c1e8948702bbfbe39f01c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd0496fba302c0fd956aff8769869f5dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6fbb33eb1eb3210aaf019a001901f0010c9a01040000190103270602141e131d020c07040e15000a03a0010601dd011a90b6da92890fd6d482f19f0b99a9ddbecd07908ef5d6b118000601c50103dde39f94ef06000601bf01029ed592d9a906000601b9010182a6d9fa8706000501b3013ce7b2c1bf05006901ae012801001b01ae011787010bc9024eb1a48eb69b0ad128850986059cf1abd0b502b084fcc7bb01b6b697c4bd5fc7869de32bb7c8d3ad1a87dee59b08d7f4f78907de96daeb07cc9885a302ca87c8f902c48881e101c684c5af51000601f20181c1e51e80d88b1280b4ed09b789b30f000501f201c999eb6dddf96bdee15ff8f31ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951efb200ad12a001a039a01c301030000210313052616070103191302030c08051016000a06ca010601dd011a9f95f7ccdf0fdfc0ae94b90b9fd2c5c5bb079491cf94f7059feae4dc9303dff0ecc1e924000601b901029ff6f4a7bf06000601b3010182f09dcc9106000501ad013d89dace9905006901a801280ad703001a03a001eb010bbf024eddc1e6e69d0ad7288b098602b1b0c586fd01b79d8feacb5ffcfc8d952bd089eedb1a96b98f9d08dce8afdf07e2c5bacd07d0bcd1d502cbc1e8ef02c5bef0c701c6f4a5a94a000601f801a6e1e31e91cfad128ac99b09bcb2c50f000501f801cad3cd6e9bef6c9bc760af85208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31efb1f0ad72a001a03a001b50103000003010301011615721a081604180d0b011016000703b00116d1020004000601e2011aadf59587b50fe8acd9b7d30ba5fbadcca9079894a8d3bd05a2e49de7f103e1feb9eee324000601be0102a198d5f5d506000601b8010183b9e19e9b06000501b2013dac82daf305001901ad010503af015001a801290add03001a03ab01d0010bab024f89dfbf969f0add2891098602b2dc8dc6bf01b8848890d960b2f1fcc72be8cb8a891aa593b99f08e1dbe8b507e6f49aaf07d4e19e8702ccfc88e502c6f5dfad01c7e485a30186e6d6bd42cc81e11ea2c6cf1294ddc909c1dbd705dc828f02cc8daf6ed9e56cd8ad60e59720a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1f0add018e001a03a101a80104000003030118030f07041004025424141c0e020912000000060906047817010e06050a26000a02fe010601de011ac1c9bcaafd0ff492bde6cb0baeb1e38091079dc2cad1c505a6dbbfa29903e4e5f6aadb02b4c0ee9b9702a2f0adb39d30000601ae0101849be68bd306000501a8013dd9e2ebeb05001901a30107afceddab05004c019e012801001b019e0116ad010b99024fc4dcb580f70ae52899098601b98da8c3c160fae4bbdf2c89a283f11ab8e19bf708e8a0b3fd07ecdd9a8707dabcd99f02cef4b3ad02c8e9c8b501c8f9859b5babb0f542fdd7891eb990a712a2a3b108fea7f304acdde102b9dcab6facad68c9b920b9e51f85a913bca308eced06bee102f9cf01e2c971c335f91efb1d0ae50aa90a910983038101e701a5694d372321150f0b07050301130b96010301a200290101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1297component_05_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1297component_05Block86 hcut01 hcut02 hcut03)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] 1375 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] 1299 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1297component_05_closed hcut01 hcut02 hcut03)
