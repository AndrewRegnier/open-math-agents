import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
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
  private theorem fangEightIntervalAt1381component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1439,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2369 0xcab2ba90986158ca3e1dfbf09cbb395949107848bf5f5950399918786db01f5bdb7b79d0180caeca3833ab9a5ca8d2388e3acbb0bd8a18ee909e3b2e39f09b0fad2e503a190f6b50390a8f0f701faa3e0d371e1dabd48fbc4bf25f5f3bf5f000901b601b5b58903000501b6018ad7b56fa881258dab21e89f16a1cd0f000701b601afe102000601b601d721dd210cab06001a01b6019d010100000e9902000caf2bad098615938fac95b309cec19489dd0786afe48791039a95dc839f01f68d8481f90180f4c593a73acc9fb7a9239492edff0bdc86a4d509e6c8c69309b48088a103a29897b10391aad88b01faf4f4b77286cc995f000501b0018299b303000901b001b795f503000501b0018b84b16fcc8d2599af21e89f16a8e90f000701b001b0ed02000501b0013deb21dd210caf07001a01b00198010200000e8702000cbd2bbb098609d9b290a5a7078eada5c683039de685b78d01f8a3d087bb018286bc9ca53b8ec9f5cb23bbf993ad0be9a8b18f09f1d4e0a909bed383b303a5f1cae30394f1819101fd90f9d57387da9b59000501ad01ad9e8903000901ad01bda8ef03000601ad01a1e379a5bb25c3bd21e89f16c28b0e000701ad01b4d702000601ad01b121dd200cbd06001a01ad018601000605e501c12bbf098609dcc08f9af30790d193d7ff039eeadab3d101f8f39cd2970182b0958cc93ba1c3e2e723c7a8d4f10bed8dc6fb09f4eac39d09c1d8b8ef03a6f8ebdf0395f2e8a501fde28db973accbf74f000501ad01b9c3fd03000901ad01bf89db03000501ad018ccedf79a5bb25cfc121e89f16c9a70f000701ad01b5e302000601ad01c521dd200cc106001901ad010e810200050cee010cc72bc5098609e1958dcba5079486f8f2f903a0b1d9eeb701f9eacfc2a10182eedab4ff3bbdfac6d123d8aff7970bf2e5a7dd09f9cb97cb09c6a0c98903a8c3dd990397b5c38301fedbeb8f73e3f6c150000501db01cbfceb03000901db01c1dafd03000601db01929979a5bb25e1c721e89f16d4910e000801db01b501000601db01e321dd200cc706001a01db01f901010000020c010202311638090403010a06040610000000040202160119181402023c0403010401102a000b09f201c92bc7098609e2dc8d868b079598effbf703a0f484acd901fa92b5e7cf018383c6ed913bc7b7bd9f23de87d7f90bf4d7f2d309fb96898509c7e3a3e703a987add70397f6b6cd01ff84b58173f6afaf4f000501b001d28fe503000901b001c2cbb303000601b001a8d779a5bb25e7c921e89f16d7df0e000701b001b7fb02000501b0013eed21dd200cc907001a01b001f701000502dd01f302000ccd2bcb098609e5ea8bfbd70797bcde8df303a1f8d9a99d01fae282b2ab0183ad9fddb53bdab1aabb23e9b799bd0bf8bd88bf09feabebf909cae8d9a303aa8eced30398f89de101ffd5c8e5749ba18b53000501ad01deb5d903000901ad01c4ac9f03000501ad018dd5d379a5bb25f3cd21e89f16defb0f000701ad01b98702000601ad018121dd200ccd06001a01ad01f201000602dd01d32bd1098609eabf8aac89079af2c3a8ed03a3bfd8e48301fbd9b5a2b50183ebe585eb3bf6e88ea523fabebbe30bfe94e9a10a838cc0a709cfb0e9bd03abd9c08d039abaf8bf0280cfa6bb74d2cbd54f000501b001f0eec703000901b001c6fdc103000601b001998d79a5bb2685d321e89f16e9e50e000701b001bad902000601b0019f21dd200cd306001a01b001eb01000502dd01e902000cd52bd3098609ec8689e6ef079c84bab1eb03a48283a2a501fc819bc7e3018480d1bdfd3c80a584f32480969cc50c8087b4970a84d7b1e109d0f3c49b03ac9d90cb039afbec890280f7f0ad74e584c348fbc4bf26f781c15b000901ad01c7edf703000601ad01afcb79a5bb268bd521e89f16edb30e000701ad01bb9f02000601ad01a921dd200cd506001a01ad01e801000602d701db2bd9098609f0db8897a1079fba9fcce503a5c982dd8b01fcf8ceb7ed0184bf96e6b33c9cdbe8dd24919dbeeb0c85df94f90a89b8868f09d5bbd4b503ade88285039cbec6e70281f1ce83759caf8d4f000501aa0189baaf03000901aa01cabf9903000501aa018ef38579a5bb269ddb21e89f16f89d0f000701aa01bcf102000601aa01c721dd200cdb06001a01aa01e101000505cd01d702000ce52be3098607a593f2f9db03a894d794b501febfcdf2d30185a7b4ff8d3ccc8cb9e324add4a2d50c8f9c8bc70a91aebdb109dd899a8b03b0ba94bb039f8388d90283bcbfbd75f8cbb34d000501a701a8999103000901a701cef1a703000501a7018fe3bb79a5bb26bbe521e89f178aa30f000701a701bfcf02000501a7013ff921dd1f0ce507001a01a701d601000505c7010cf92bf7098607b0c799d3c703adac8083890281cdcce89f0186f7f1b0c13daaeddbef24e6c1eaa90ca295f8e30aa19babf509eca4a5b703b5deb9a703a48c8cbd0286d2a2b177b183ff4a000501db01e5d6d503000901db01d7d5c303000501db0191c4a779a5bb26f7f921e89f17aeaf0f000701db01c58b02000601db01dd21dd1f0cf906001a01db01bf01010000350e01011b300c080101010118060d050e010301050116000000040101020102011915090d055d080c020401182b04021636000a03ed010cff2bfd098603aef2ffbdef0282c4ffd8a90187b6b6d8f73dc7a4bfd924f7c98ccf0ca7edd9c50aa5fc80a309f0ecb5d103b7a9aae103a5cee79b0287cc808777e8aec948fbc4bf27f88fc34c000901a101daa6e503000601a10187e179a5bb2789ff21e89f17b9990e000701a101c6dd02000501a10140fb21dd1e0cff07001a01a101b901010000000d832c81098603aff7d4bab3028394cca3850187e08fc99b3dda9eacf52582f8ce930cabd2efb10aa991e39709f3f1eb8d03b8b0cbdd03a6d0ceaf02889d93eb788da0a54a000501a40184b5b703000a01a40187d102000601a401b4dd79a5bb27968321e89f17c0b50e000701a401c7e902000601a4018f21dd1e0d8306001a01a401b5010100000db302000d852c83098603b0b9fef8d50283bcb2c8b30187f4fc81ad3de3dba3c32588d0aef50cadc5baa70aaadcd4d109f5b4c5eb03b8f49c9b03a791c1f90288c5dddd789fd99348fbc4bf288ac8b113f392d70ab69c8905dcf88702ebf0b10192cb9b79a5bb279c8521e89f17c4830df49906e1d303c8af01ec8b7bd5419921dd1e0d850b9f0ae50983038101e701a5694d372321150f0b07050301130db2010201a700370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1439,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block0 (.nil))
      28 2481 0xfb102000bcb2ac909862182ecacddc913e88de7d1df0980e3af8df106cdafa2c5f50380a18fd9fb01e6c789b5fd78e2979ca336f2b98ced20f7ef87db0afda582c90997a89dbf08e7f8cfc50387e2df9502f7fdc59701eb8885f35b000601bc01adacd123cee5df15afa3b90b98e1e70f000501bc0186e0bf0182a0957d809768c5e122eccb21e89f14f4ad0df49906fc8f0395c101f3a77bd539f720af230bcb2b001a01bc01b001000606a101cf2acd0986218e9fd3b7b513eef9b287d30983f1ae83bd06cfd390d7f10381a5e4d6bf01e796d680d9798bf08cc73785b2fa8921839ec99f0b818a98b5099abe80b308eafe85810388ea809102f8ffacab01ebd999d756000601bc01c8b39d23db8bd315b6d3e50b9cd0bb0f000501bc0187e7b30182cd917dabab68e9ed22f8cf21e89f14fbc90df49906fec30396cd01f3fb7bd53a8b20af230bcf2b001a01bc01a90100050ba1010bd12acf09862193f9a6e4ab13f2af97a2cd0985b8adbea306d0e587e0ef0381e88f94e101e7bebca68779a0dcc4d9378eeff0d72188f6aa810b82fce3ab099c88f1ed08ecc0dfdf0389add0cf02f9c09ff501ec81e3c957000601ea01d5f6c323e19ecd15baabfb0b9ec7e50f000501ea0188aaed0182e3cf7dc0f568fbf322fed121e89f14ff970df49906ffdd03979301f4a57bd53a9520af230bd12b001a01ea01a5010100000402021602013f020101020101011818110403011400000015030113052f1918150102010c2a000b069501d52ad30986219faccdbe9713f99ae1d8c10988c6acb3ef06d388f5f2eb0382ece491a501e88e88f0e379cab5b4fd37a1e9ddf32194a5ebc50b86e1f997099f9ed4e108efc6959b038ab4f1cb02fac2878901ecd2f7ad56000501bf014ef0fd8f23edc4c115c1dca70ba2b6b910000501bf0189b1e1018390cb7dec89699fff238ad521e89f1586b30df49907829103989f01f4f97bd53aa920af230bd52b001a01bf019f010100000f9502000bdb2ad9098621b0b9c7c4f91483bc91a9af098d9baae4a106d6bedb8de50384b3e3cc8b01e985bbe0ed7a88faddb337bea0c1dd21a5ad8deb0b8cb9d9f909a3ffa98f08f48ea5b5038bffe38502fc84e1e701edccd58360000601b60199c78123fffdaf15cce4e90ba89cb70f000501b6018afc8f0183d4857eace769d691239cdb21e89f15919d0df4990785df0399f101f5f77bd53ac720af230bdb2b001a01b601940100050adf010be72ae509861497fef0cb8b0996c5a7c58506ddaaa5c3d90387c1e2c1d701eaf4a1c1817b8685ae9f37f78e89b121c7bbd2b70b97e99bbd09adc0d1eb08fd9ec5e9038f95c5f902ff8a97a301efc090af51000501b9014feadae524a4ef8b15e2f5ed0bb3e8b310000501b9018e90eb0184daf97faea36ac2b523c0e721e89f15a6f10df499078cfb039d9501f7f37bd53b8321dd220be72b001901ba010f8102000507f401ef02000bf32af1098614acc1cfece7099fefa4a5e906e495eff9cd038acfe1b7a301ece387a1957c838fff8b38affbd18521e9ca97830ba398dd8109b781fac70986aee69d0392aba8ed03828fccdf01f1b3cbdb54000601e101bbeec924c9e0e715f986f10bbfb4af0f000501e10191a5c70185e1ed0180afdf6baed923e4f321e89f15bcc50df49907949703a0b901f9ef7bd53bbf21dd220bf32c001a01e101ee010200000e0101223b021d13010d08010112000512016f083b0e063f0201020a060302020e0f000a0ab3010bfb2af9098614ba98e4d8cf09a68ba2918106e8ddcc9dc5038cd98bb0ab01ee82a0b6cd7cd6c1dfd338d5efabbd2280a99a8b0baae388d909bdadc0af098cb9d1950394b9eae50384939b8701f2d5f3a351000501eb0150f1fbe124e2accf1687e7c90bc791d710000501eb0193b3af0186bbe5018186876bf6f123fcfb21e89f15cafd09e7f306e1d303a2d120000501eb013be721dd220bfb07001a01eb01e10101000005120130180c050104010130040908020101120000002202181818130102020e07011a021601102c000708cc01010700810000000c872b85098614cedbc3faab09afb59ef1e506efc996d3b9038fe78aa5f701eff18696e17dd3ccb0bf398edcf39122a2b7ded70bb692ca9d09c6eee98b0995c9f1c90397cfcdd9038798d0c301f4c9aecf58000601b701c38fc525879eab169df8cd0bd2ddd30f000501b70196c88b0187c2d9018287c36ce39524a18721e89f15e0d109f1df06e1d303a5f520000601b701a321dd220c8706001a01b701cf01000601b7018d2b8b098614d8fcf3cb9909b48a9da29706f2fefbeeb30391ae89e0dd01f0e8b986eb7e9291d8f539ab93d6fb22b3bf80fd0bbbeaaaff09cbcfbdb9099a9281e303999abf930388dbaba101f5c38ca550000501b70151ebd9b72599d79916a9818f0bd8c3d110000501b7019892b9018886930182c8a16d99a724b38d21e89f15ebbb09f6d506e1d303a7c720000601b701c121dd220c8d06001a01b701c701010000000c912b8f098614dfe8be818d09b7989c97e306f5a2ea80af0392b2dedda101f1b885d1c77ebbeac99939be8dc49722beeec2c10bbfcfc0eb09cee5a0ad099d97b79f039aa1e08f0389dd92b501f694a089019cada5875286e08325a5fd8d16b0b1bb0bdcb2a506d1869d039999ad0188b38f0182f3b56dbdb324bf9121e89f15f2d709f9f906e1d303a8d30191000601b501d521dd220c9106001a01b501c101000502e701b902000c972b95098614ea89edd1fb09bbed9ac89506f8d8cf9ba90393f9de988701f2afb8c1d17efaaff1cf39dac4a88122cff5e4e70bc5a7a1cd09d3c5f4db09a1dfc7b9039becd1c9038b9fed9301f78dfddf70a9a1f158000501b201b8b5fb03000901b201acd0ed03000501b20188f6c96df3c524d19721e89f15fdc10f000701b201aaa502000501b2013cf321dd210c9707001a01b201b801000502e7010c9f2b9d098614f7e182bde309c28998b3ad06fda0abbfa103968388918f01f3ced1d7897fcde1d2973a80b882b922e6d4e7ef0bccf1cda509d9f1bac309a7eab2b1039dfb93c1038da3bbbb01f8b0a5a770f385a955000501b501d181e303000901b501b092c503000601b501d0c16ebbdd24e99f21e89f168bf90e000701b501acbd02000601b5019b21dd210c9f06001a01b501ad010100000ea902000ca32ba1098614feccccf3d709c59797a8f906ffc499d19d039787dd8dd301f49e9ea1e57ff7bac2bb3a93b1efd522f284a9b30bd0d6e39109dd879db709aaefe7ed039f82b4bd038ea5a2cf01f981b98b7197f78548fbc4bf25dda7d713f392d70ab69c8905b1f3b102ebf0b10189fdbd6edfe924f5a321e89f1693950df49906e1d303adc901ec8b7bd53daf21dd210ca30b9f0ae50983038101e701a5694d372321150f0b07050301130ea8010201b800350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1439,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xebb0200050601af0100050601a901000506019f010005060199010005060187020100000e830700050601fb0100051801f9021f0d041302300203090e0a0d00054001f30100050601ed0100050601eb0100050601e30100050601d70100050601c10100052201bb021902011107142c0302021108180306030506010114050200000db7020100000db502012500430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1439,2,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block2 (.nil))
      33 188 0xff50200051e01ed021502021b180c02150a0318180d050304101300054401e90100050601df0100050601c70100050601b50100050601b30100050601ab0100050601a70100052001a102130201022604040218130211051b0202160112050200000f97020100000f832100050601ef0100053e01e302030101010130180902060403181114070201011500071c01d102030503010101466c0802020102090f170e09020114050200000ec9020100000ec3020125003f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1439,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xebb0200050601af0100050601ab01000506019f010005060199010005060187020100000e830700050601fb0100051a01f9022b08013b0a0710041b0b0a010c0f00053e01f50100050601ed0100050601eb0100050601e30100050601d70100050601c10100052001bb0204040f012a0102033506020301020102010212050200000db7020100000db502012300430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block4 (.nil))
      33 184 0xff50200052401ed0219041b18100213040202010101180a07060109080701161900053e01e90100050601df0100050601c70100050601b50100050601b30100050601ab0100050601a70100051a01a102460d180204011806140613040c050200000f97020100000f831b00050601f10100053801e302120707081a0e2d1a180a010905010e1100051c01d1020d040619142e061808090709010303010501010114050200000ec9020100000ec3020125003f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1433,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1869 0xcc72bbf098609dbfab680c307909e85bc8f039ed3bcd5c101f8e5a4b3a70182a8eebfb93b9e9af9f723c5a9e2e10becb8cbcb09f4a3bbcd09c6a0c98903a6e193ef0397b5c38301fdd3f2a973a6918751000501b001b7b0ad03000901b001bee2ab03000601b001c6ef78e4dd25e1c721d69916d4910e000801b001b501000601b001e321cb200cc706001a01b00183010100000e8102000cc92bc1098609ddc0cba18d0791afaed481039f95c3e0af01f98cf5b9e90182bdcfe7b73ba7d2e99923cafebf8f0beeaa958509f5edc0e309c7e3a3e703a7a4c0a10397f6b6cd01fdfca6c773b8c08959000501dd01bdc08303000901dd01bfd2a503000501dd018cdda178e4dd25e7c921d69916d7df0f000701dd01b7fb02000501dd013eed21cb200cc907001901dd010e80020005038d0102240d130548270603300215020e0000004003040118101d031303010118110402011305011426000b039101cd2bc5098609e0ccf5e2a10793d28183e503a099d1f68b01f9dc97c6ed0182e792b7b33bbac2c7dd23d6a7f7eb0bf28da7f909f981cb8f09cae8d9a303a8ab99850398f89de101fecd8f8373dd9e8d4f000501b001c9dfaf03000901b001c1b29903000601b0018a8578e4dd25f3cd21d69916defb0e000701b001b98702000601b0018121cb200ccd06001a01b001fb010005039101f502000cd32bcb098609e59fb5c3ff079785fccbbb03a1dfe796d501fad38adab30183a5b6afad3bd6ea95c323e7a68cf50bf7e284a709fddfdad109cfb0e9bd03a9f59e9b039abaf8bf01ffc6abdd7494ab9353000501e101dc8eb103000a01e101828702000601e101cd9b78e4dd2685d321d69916e9e50e000701e101bad902000601e1019f21cb200cd306001a01e101f401020000011b30080b0101010228051005010514000508e1011601010118120105052502010101012e0608090201011617000b038b01d52bcd098609e6e5cae4c9079897a5e3ad03a2a1eea1c301fafadbe0f50183ba97d7ab3be0a284e523ecfae9a30bf9d3cde109ffa9dfe709d0f3c49b03aab8cacd039afbec8901ffeedffb74a6da954f000501b001e29e8703000901b001c4f28103000501b0018de3cd78e4dd268bd521d69916edb30f000701b001bb9f02000601b001a921cb200cd506001a01b001f1010005038b01eb02000cdb2bd3098609ebb88ac6a7079bcba1ab8303a3e883c28d01fbf1cef4bb0183f8bbcfa53bfcc9d2cb23fdf8fead0bffa8aa8f0a8487efa909d5bbd4b503ac82cfe3039cbec6e70280e7fcd574dde79b48d4cbf926f4cd895b000901db01c7c1ef03000501db018ea6e378e4dd269ddb21d69916f89d0f000701db01bcf102000601db01c721cb200cdb06001a01db01ea010200001330110714010209230202010c0604010101120000000c134d104308030218480c0a02010e2a000a05d0010ce52bdd098609f396f4e99907a1a1efa2bd03a6b2a6f8b301fdb7e495850184e0a2979b3cabe0fef5249aa0cc930c88e099b10a8bfa899709dd899a8b03aed3addd039f8388d90282b281eb75b9d2a550000501aa01939bb703000901aa01cbf1d103000501aa018f96dd78e4dd26bbe521d699178aa30f000701aa01bfcf02000501aa013ff921cb200ce507001a01aa01df010100000dc902000cf92bf1098607accf8b91b103abc6ede4ff0280c48ed6990186afefa7873d8a8fd7c924d2efe7df0c9bcff7f50a9bdebcf309eca4a5b703b3f4e9d103a48c8cbd0285c68c9776f1a8b953000501aa01d0b89303000901aa01d4d19503000501aa0190f6d178e4dd26f7f921d69917aeaf0f000701aa01c58b02000601aa01dd21cb1f0cf906001a01aa01c8010200000dc302000cff2bf7098607b08386d98703ad8d8385c90281bb81e9df0186ee939f813da6b7a5af24e3edfce90ca1a4d4a30aa0bcccb509f0ecb5d103b5beeee703a5cee79b0286bfa8f177a8b5bf53000501a101e2e79503000901a101d7a18303000601a101b9e778e4dd2789ff21d69917b9990e000701a101c6dd02000501a10140fb21cb1f0cff07001a01a101c201020000000d832bfb098603ae91919ba502828aa3f6e3018797d5eefd3db9a783f324ef97b5c50ca587e7970aa3d0d6e109f3f1eb8d03b6c5c7cb03a6d0ceaf02879091ad77cd93c34a000501cf01ef86c103000a01cf0180f702000601cf01e6cb78e4dd27968321d69917c0b50e000701cf01c7e902000601cf018f21cb1e0d8306001a01cf01bd01010000050a02020201010b0e3017100719191400051401130201051304012907100333071201011011000a01c3010d852bfd098603aed398a6930282b1f4fda50187acb796fb3dc2def39524f4ec91f30ca6f9b0d10aa59adbf709f5b4c5eb03b788f3fd03a791c1f90287b8c5cb77dfc2c548d4cbf927f5969713e8c3a10ab0d3ff05d9f0f102eaae970191fcfd78e4dd279c8521d69917c4830df49906de8503c8af01eb8d7b93419921cb1e0d850b990ae50983038101e701a5694d372321150f0b07050301130dbb01010000010700810da3020808100c02010e13030904010c050da1020301b9002b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1433,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block6 (.nil))
      24 1963 0x10700810eed02000bfb2af3098614afa3b990e909a1908eaac706e58be8b0a3038b85afb8ed01ed839cbbdb7c93fcd08538b7cff5eb21ee96ad8d0ba4dce4af09b8a5f789098cb9d1950392e1fd830384939b8701f1d4b1b559000501ba0150c6e5e724cedce915fc84bf0bc0fca110000501ba0191dc890185f483018186876bf6f123fcfb21d69915cafd09e7f306de8503a2d120000501ba013be721cb220bfb07001a01ba01ec010200000edb02000c872aff098614c3db9ebeed09aab58dee8306ebf3dfbfcf038e91d9fa8101eef182e2e77d90c4bff938f09f91b7229092d7a10bb0869d8b09c1e2968d0995c9f1c90395f687af038798d0c301f3c6eae95a000601e70197cea324f3baed169289db0bccc2850f000501e70194ef8d0186faaf018287c36ce39524a18721d69915e0d109f1df06de8503a5f520000601e701a321cb220c8706001a01e701da0102000004043118050604020202032806011004030312000000220c1802301602220b03060e020129000e0896018d2b85098614cdf79195ef09af87cdcfe106efa7db87a5038fd7ef9acb01efe7f5f6ad7dcee8b7f3398cc6df9d22a190ecab0bb5daf9b909c6c0a5cf099a9281e30397c08cc50388dbaba101f4c087c350000601e501c082c12585e9ef169d8ca90bd2a4f70f000501e50196b8cf0187bdc50182c8a16d99a724b38d21d69915ebbb09f6d506de8503a7c720000601e501c121cb220c8d06001a01e501d1010100001d04210934020330020a0c010c000000010302180007010101100847193b222d1e19140b000b039c01912b89098614d4df88a59b09b293f890f506f1caadb7890390dbfdb0a701f0b79883b17df8ab87ef399fb6bde122acbaa5870bb9be8cad09c9d4affb099d97b79f0398c6e5a90389dd92b501f590efff019bd9ebf151dafad52592899b16a4b8dd0bd691c306cdc18b0397befb0187eaa90182f3b56dbdb324bf9121d69915f2d709f9f906de8503a8d3018a000601b501d521cb220c9106001a01b501cb010005039701c302000c972b8f098614defafafc9d09b6e6b7f2d306f4fea8fedf0392a292d0f101f1ae8b96f77eb6ceffe939bbde8bc722bdb8ba910bbf92e8db09ceb2bfbd09a1dfc7b9039a90eabf038b9fed9301f68a8cd96feda8d758000501e201a4b89d03000901e201a9e3bb03000501e20188adbf6df3c524d19721d69915fdc109feef06de8503aaa518000501e2013cf321cb210c9707001a01e201c2010200000a0f10310101020101010c0c18030e02020412000000400305131d060f0313020201300310062b000c0395019f2b97098614eccae99af509bcff8cf4fb06f9c3cddea70394aaaefca901f2cccfb0ff7f89d49fe139e1bdc8cf22d48babc90bc6d98ec309d4dad49509a7eab2b1039c9e9c87038da3bbbb01f7abddd170b6e4df54000501b501bcf6f503000901b501ada3a303000601b50187876ebbdd24e99f21d699168bf90a85b706de8503acbd17000601b5019b21cb210c9f06001a01b501b701000505fc01b302000ca32b9b098614f3b2e0aaa109c08bb7b68f06fbe6a08e8b0395aebd928501f39bf1be837fb396efdd39f4ada79322dfb4e4a50bcabca1b709d7eedec109aaefe7ed039da4f4eb038ea5a2cf01f7fcc68d70dbc2e358000501e101c996a103000901e101af839703000501e10189b3eb6edfe924f5a321d6991693950a88db06de8503adc918000601e101af21cb210ca306001a01e101b2010200001b0202021b24150e19060f0101140514000514011a07021108301502012c0403090b01011011000a05d0010cab2ba30986158182cec8f909c6a48cb8b70780abc4edd30397b6d9bdbd01f4bab5d88b0180869c8fd53a9a8ce49b22f687d5dd0bd282c79f09de96f39909b0fad2e5039fb2a6b30390a8f0f701f99e978571a4feeb56000501b301e1d4f903000901b301b2c2ff03000601b3018db378e4dd258dab21d69916a1cd0e000701b301afe102000601b301d721cb210cab06001a01b301a701000601b301af2ba709861587eac5d8a509c9b0b6f9cb0782ce979db70398bae7d39901f589d7e58f0180afdedfd13aacfcc2df2381b18eb90bd5e5da9309e1aafdc509b48088a103a0b8ff970391aad88b01f9eeffc171c9dcef48d4cbf925edf4a55d000901b301b4a2f303000501b3018aba9778e4dd2599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b301a101010000000cbd2bb50986159fd6a6cdff09d49bcbddd1078ac7b7c4d5039c89999f9b01f79f8f92dd0181c187f7c33aef83cdcd23a98294fb0be380dca909ecb1a1df09bed383b303a490b5f50394f1819101fc89ed9372caa5fd5c000501b00198e1ff03000901b001bab2c903000501b0018bd6f578e4dd25c3bd21d69916c28b0f000701b001b4d702000601b001b121cb210cbd06001a01b0018f010100000e8b02000cc12bb9098609d7a7f69ee5078cea89f4b9039d8da7b4f701f7eeb19fe10181eacac7bf3b81f3ac9123b4abcdd70be6e3ef9d09efc5ac8b09c1d8b8ef03a5978ed90395f2e8a501fcdad5cf72ef848148d4cbf926a581ab13e8c3a10ab0d3ff05bc92bd02eaae97018c83d978e4dd25cfc121d69916c9a70df49906de8503b5e301eb8d7b933ec521cb200cc10b990ae50983038101e701a5694d372321150f0b07050301130e8a010201b3002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block7 (.nil))
      23 2073 0xbad2aa50986209c89aabed913aab8e6a5cf08e4dfd1b48106b8e8a28cc502f6f59b91ab01e0f9c3bdcd75eaa9b8d335c7cd82bd2091ae9b8b0adb8fb3d908fadeadaf08d18ffec302fe9fb9e502f0afffc101e5acbca3689feced4cb9bee122dff9cf14ece2c90af5f6d704fbb5f902fda0af7f8ae57abcc166b7872292ad21d69914be9b09a7f506ea89038da701eeb176d738e120af230bad019b001a01be01f301000509bb01e902000bb32aab098620ad8d94a58713b4d4d8fcd108e9b29195df06bc9c9dd49b02f8bbb0b1f501e1f0b6d19376a8cdb0cd35e3f4d0a320a2acb0950ae0e4908708ffbcbcf108d5d88edd02ffe9befb02f1f2da9f01e6a5d8fd5a000501bf014ce1f2ff22f2a8d114f7e5970afbd9c906cdc18b02fee9f17fcdfb7afd9f66ed9922a4b321d69914c98509aceb06edd7038ef901efaf76d738ff20af230bb33f001a01c001e801020300070bd2010bbf2ab7098620cf94e7f1e313c98cbeaad508f2d790d99b06c38494e3c702fbc7daf38901e3de9cf89f77a595a0c1369cc3ebef20c4a8daa90aec8dc8e30988f8dbf508dee8af910382fdc9a702f4f88fdb01e89892b157000601bc01b2dbbb239786d5158deab30b879fad0f000501bc0181fcf50180d4a77bfedb67d9bd22c8bf21d69914ded909b6d706f4f303929d01f1ab7b9339bb20af230bbf2b001a01bc01d101010000000bc92ac1098620ebc5edc78513da90a8918308fab5fafc8d06c8dae2db8102fe91fea9af01e5a4b298e9788cfbe8b736cbdb989920e0d0a88f0af5c5b8850990eaf5e308e6b5f4e70385cea7a102f7bcd1cd01e9e297c75d000501ea014df687ed23b5d58315a099b50b90eeeb10000501ea0184cce30181c4a17ceacd68b3db22e6c921d69914f0df0df49906faf50394fb01f2fd7b9339ed20af230bc92b001a01ea01bf01010000140a18162c04010117010e0208050806050112000000030301160330080c02022904031929000c06c001cb2ac3098620f19cbbbebf13ddc4a3d8d908fbfc909cd706c9ec8bf2f302fed485b49d01e5cc839fab78a1dd90b536d59387bb20e6a584bd0af7b781bf0992b4faf908e7f8cfc5038691d3d302f7fdc59701ea8acbe556000601db0183c3f723bbe4d915a3efcf0b92e5910f000501db01858ff90181dad37d809768c5e122eccb21d69914f4ad0df49906fc8f0395c101f3a77b9339f720af230bcb2b001a01db01bb010100001904011404170f18040401170218040706040301141a000704e6010fb502000bcf2ac7098620fcc9d7adb313e4ac9ae88508ff88baddeb06cc8edea2d702ffd893c9f901e69ba5acaf78cb9fe0b136e882e5ff20f1cebd990afb9a94b30995c985a508eafe8581038798acb702f8ffacab01eadbb4a15b000601bc019ebc8b23c8848515ab9c830b96d1dd0f000601bc0196a5018287b77dabab68e9ed22f8cf21d69914fbc90df49906fec30396cd01f3fb7b933a8b20af230bcf2a001a01bc01b401000508a3010bd12ac909862182a0a5a4ed13e7e096afdb0980cecffeb506cda087bac903809a9ad4e701e6c2f6b2f178e08188af36f1bad5a120f7a399c70afd8bdded0997938abb08ecc0dfdf0387dbd8e902f9c09ff501eb83e8bf57000601bf01abf89523ce93db15aef29d0b98c8830f000501bf0186d9bb01829de97dc0f568fbf322fed121d69914ff970df49906ffdd03979301f4a57b933a9520af230bd12b001a01bf01b1010100000fab02000bd52acd0986218dcdc193e113eec88dbf870983dafabfc906cfc2d9eaad03819ea8eac301e79298bff57989c3d8ab3784aab3e52182ccd2a30b80eef0e1099aa794e708efc6959b0388e2b1cd02fac2878901ebd4d0fb60000601ea01c6f0a923dab38715b69ed10b9cb4cf0f000501ea0187dfe70182cacd7dec89699fff238ad521d6991586b30df49907829103989f01f4f97b933aa920af230bd52b001a01ea01aa01020000040202011813020313014c302b02030d0903120000001b081009152e0518080d051303010e2a000a0581010bdb2ad30986219ed1aafa8f13f8e48096890988adbaa1a706d2f6d5b2830382e4be8b8d01e8898bd3bb79c7e7d0a537a0d281cb2193cae7ad0b86c3cd8f099f85a4a908f48ea5b5038aacb6e302fc84e1e701eccdedd557000501ee014eefa4c723ece28915c1a19f0ba297c110000501ee0189a9a901838de37eace769d691239cdb21d69915919d0df4990785df0399f101f5f77b933ac721cb230bdb2b001a01ee019f010100001f0316042c0f03030202031817010c010a02120000000210094003010211230c050227000a01d801010700810000000be72adf098621c0d8fec6eb148d9be5c48d0991d2b9e4e306d9deccc1af0385f0e8cca101e9f6f1fac77ac4afc09937d9a19d9721b5c791c10b91ed85eb09a8c1c3ad08fd9ec5e9038dc0c18f02ff8a97a301eec0a7895e000501cf014fc08d832491c08d15d7a6bb0baddda510000501cf018cbcad0184948f7faea36ac2b523c0e721d69915a6f10df499078cfb039d9501f7f37b933b8321cb230be72b001901d0010f8b010100000602154902011817010b060403010e15000701bf010ef902000bf32aeb098614a1d3caf291099af7b9a89f06e0c6c3d0db0388fd938db501ebe4d8a1d37bc0f7b08d3891f0b8e321d7c3bbd50b9d96bec709b1fde2b10986aee69d0390d4cbbb03828fccdf01f0b2e0bd019bd9ebf15090f5bf24b69e9115edabd70bb9a38906cdc18b038fcfb101859abb0180afdf6baed923e4f321d69915bcc50df49907949703a0b901f9ef7b933bbf21cb220bf30b990ae50983038101e701a5694d372321150f0b07050301130ef8010201b800270101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1433,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 250 0xeb90207031816100a1301010101160315030c010c121600051e01b30100051e01a9023c04121a110716150203020a07020311000636010ea302000506019101000506018d010005060185020100000e830700051e01fd0224220e210503072f0107030201040701101300052201f50100052201f3021c01072c0e170602050101180e0304030d09011500072201ed0100052201e10215080714041503180e0a18180c03020101020202141700052c01cb0100050601c30100050601bf020100000dbd0211051b1804140f02030301131901030d060612050200000da50216170b10010906021f11071503010e050da302033600430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1433,2,true⟩],1439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block9 (.nil))
      36 322 0x1091020103022f010f04060906020601181502010d0b0117000501ff0110810200052401f9020b0604010127090130180e0405010d06120005010101160200053001f50100050601eb0100050601d30100050601c10100053901bd02062d080216021701150311070d090201101300054101b70205022e180209050307180b060706100310050fb5020300000fb31c00050601ad020100000fa1021a03071719180b080224081201010405011900060184010f8d02070a2b3a01010e2207060b010c1000055601fb0205080106182d0255220211072a04020110050ef91600051901ef02241812181c022603070c050601010e050eed020300000edb020100000ed3021203310216020905030601180e07030209080204143600051a01cd020d1404301103020101180e0a0c010602020212050200000ec502011d00450101000100
      (by decide) ⟨719, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1433,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 237 0xeb9021102391f0b01090c1a010a100c1000051c01b30100051c01a902230d132e030102171a030e01060f0006019c010ea302000506019101000506018d010005060185020100000e830700052401fd020d080102180c0c180f04020317011701090604020202161900051c01f50100051c01f302040619301503180b0408010405101000061c01ed0100051c01e102041f0b010a0e0c0d0407340d05031000062801cb0100050601c30100050601bf020100000dbd02070d1c19151b1602060f03090f010e050200000da502020202012f01181502013d0301010102020212050da302033600430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1433,1,true⟩],1439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block11 (.nil))
      36 314 0x109302020405010118171859160304020811160b0c0316000601a70110810200051e01f902151d0c0508190d04050119061b0906011200066d01f50100050601eb0100050601d30100050601c10100053701bd02011e0a0c02180805040501011f1001090f01121500053b01b70206041b12060a2617131806010c050fb5020300000fb31800050601ad020100000fa10215041f161a0b0a0f0c1809020204030510050200000f8d020402040430031205015f16032904020a07010701143500054e01fb02150405011801081a561007020c050ef91200051b01ef02060b0b02300c01040501151c1101030410050eed020300000edb020100000ed30238161238110709010701010203010e3200051e01cd02190101010a04060418230c000501010201300908070116050200000ec502011000450101000100
      (by decide) ⟨719, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1429,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2372 0xea902000caf2ba309861580a7ac84f109c5face99bf07808d8ed6fb0397a8efb39501f4b28fd1f3018081efe7ed3a988ff58322f4eff9b50bd1cffde709ddeccd9109b48088a1039fa499db0391aad88b01f995dc9d71a192d348bad0f525e0b0f162000901b601b2abc703000501b6018a88db6fcc8d2599af21ca9516a8e90a92c706dbd103b0ed18000501b6013deb21bf210caf07001a01b601a801000501b6019702000cbd2bb1098615988acacba309d0e1f3aded078883c3c3e1039af5fbe4cf01f6c6e3efc9018192e589d73ad9ffb2f9239cb2ebaf0bdee6a3e509e8eef88309bed383b303a2faa8810394f1819101fbafe4e772a1ade959000501b6018b8fa303000901b601b8b98503000601b601a58178b9c925c3bd21ca9516c28b0e000701b601b4d702000601b601b121bf210cbd06001a01b60196010200000e9102000cc12bb50986159ef08a969f09d3ed90a1b1078aa5ae87b5039bf9dae0bb01f795e9d3bd0181bc98eee33aece8b2ad23a7d89e9b0be2c88a8909ec81f1ff09c1d8b8ef03a480d0d50395f2e8a501fc80b0b372c5fedd5f000501d80197aa9f03000901d801ba98a903000501d8018bd1d578b9c925cfc121ca9516c9a70f000701d801b5e302000601d801c521bf210cc106001a01d801900102000001060301030101100812019519200b05150005079801131c01182820110706040b040c0d000a10b1010cc72bbb098609d8bdfbced7078dd88decf3039dbfa99a9d01f88cb2a9ab0181faa6c6b53b8985f1bb23b8d0aabd0be89ae3bf09f0dea8f909c6a0c98903a5ca8dd30397b5c38301fcf9a1e572fcf88b50000501b001a9d2d903000901b001bce79f03000601b00194d378b9c925e1c721ca9516d4910e000801b001b501000601b001e321bf200cc706001a01b00189010100000e8702000cc92bbd098609da83ca88b9078ee9838edd039e8198d89301f8b3f59ba501828f80b8fb3b92bab19523bea383f30bea8bd6d109f2a7e5f709c7e3a3e703a68da1fd0397f6b6cd01fda1c7cb738fa0c559000501ad01afe09703000901ad01bdd6f103000601ad01aafd78b9c925e7c921ca9516d7df0e000701ad01b7fb02000501ad013eed21bf200cc907001a01ad018601000605d901cd2bc1098609dd8ee6fbfd07918aedd2b1039f84f7d3ff01f982faff990182b8b49e873ba5a3b0c923c9c8b6df0bededbcf509f5badff309cae8d9a303a793cad10398f89de101fdf2939773b3f1b94f000501b401bbfb9303000901b401bfb69503000501b4018cd7d178b9c925f3cd21ca9516defb0f000701b401b98702000601b4018121bf200ccd06001901b4010e8101010000010700810dfb02000cd32bc7098609e1dfd2a9a30794bdcdb7ef03a0cac68de101f9f9c3d5870182f6c1f5d93bc1c0efd723dac0c3810bf3c096ab09fa9796ed09cfb0e9bd03a8dd87cf039abaf8bf01feeb84c973eaeae75e000501b001cea3cd03000a01b001858b02000601b0019acf78b9c92685d321ca9516e9e50e000701b001bad902000601b0019f21bf200cd306001a01b001fa0100050ad001f902000cd52bc9098609e3a5a0e3850795cec2d9d903a18cb5cbd701faa186c78101838b9be89f3bcaf5afb123e0939cb70bf5b189bd09fbe0d3eb09d0f3c49b03a9a09bf9039afbec8901ff93aaaf73fd93a153000501c801d4b18b03000901c801c2f4dd03000601c801b0f978b9c9268bd521ca9516edb30e000701c801bb9f02000601c801a921bf200cd506001a01c801f8010200000c42180c06010301191102040d0b01011016000709a9010df102000cdb2bcf098609e7f68c90ab079981a2bf9703a2d28485b901fb97cf9cef0183c9a9bff13be792eebf23f18ba8d90bfb83e2f30a80bd8ae509d5bbd4b503aae9d8f7039cbec6e702808c9be174b48ccf48bad0f526e6d9c55c000901ad01c5c3d303000501ad018df3f778b9c9269ddb21ca9516f89d0f000701ad01bcf102000601ad01c721bf200cdb06001a01ad01f001000602d701e52bd9098609efd294b195079ed5ece8a903a59bb1bb8701fcdd9dd6d10184b0eafccf3c9699ad81248da8e7e70c84b8a2cd0a88acbbdb09dd899a8b03adb9bec9039f8388d90281d5d8df758fd6f14f000501aa01859cfb03000901aa01c9f1ed03000501aa018ee3c978b9c926bbe521ca95178aa30f000701aa01bfcf02000501aa013ff921bf200ce507001a01aa01e5010005059901cf02000cf92bed098607a9ff81bacd03aaae8ca6a301ffe8baca950185ffedf68b3cf4a6aa8524c5e3e6830c97a1a2810a988b9dc709eca4a5b703b2d989ed03a48c8cbd0284e8d2db76c6ebb54d000501a701c2a3e703000901a701d2cea103000501a70190c2ed78b9c926f7f921ca9517aeaf0f000701a701c58b02000601a701dd21bf1f0cf906001a01a701ce01020000000cff2bf3098607adb1e1a08b03abf3dae0850280df83a0830186bdfbcddd3d90c3e99324d6dbf2a50c9cf3fbb70a9ce7d4c109f0ecb5d103b4a2c6eb03a5cee79b0285e1c48d76fde4e350000501a701d4cca103000901a701d59d9703000601a70185eb78b9c92789ff21ca9517b9990e000701a701c6dd02000501a70140fb21bf1f0cff07001a01a701c701000601a701832bf7098607afd3cbe3df03acf7b9dbf10281ae8983f70186e7afb2e93da3ace8c724e281a5910ca0d5e1db0a9ffacebd09f3f1eb8d03b5a8efbf03a6d0ceaf0286b28fd977a2b5d749000501a101e0e79d03000901a101d6fcbb03000601a101b2bf78b9c927968321ca9517c0b50e000701a101c7e902000601a1018f21bf1f0d8306001a01a101c301010000000d852bf9098603adb9a999e70281d5cbf5f10186fc89a5af3dace1a8a124e7d3fec70ca2c6d4ed0aa1c48bbb09f5b4c5eb03b5ec83e903a791c1f90286dab5bf77b4de9148bad0f527e6f4db520009019201d7ec8d03000501920191c8e978b9c9279c8521ca9517c4830f0007019201c8af020005019201419921bf1e0d8507001a019201c1010100000da902000d9d2c9109863e9dd7a4d925abb4afcf0cb991bac50ab4b5e7a30a87d586d303bc91f7e103ad9cacf1028abdfb877990c3c948bad0f528b096c313e1b8fd0aacf9a305e2a7e502e9acdb0193d4e178b9c927e49d21ca9517efab0df49906dbd103cef701eab97ae7429121bf1b0d9d0b950ae50983038101e701a5694d372321150f0b07050301130da8010200000da50211010111040c100803010101012108020102020214050201b1003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1429,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block13 (.nil))
      29 2423 0xfbd02000bcf2ac3098620f0e5d9fc8713dda3b5fdd108fbed98c4df06c9e191ff9b02fecf8896f501e5c984f49378a094edcd36d4b883a320e5eeb5950af7a4e7870992a5ddf108eafe858103868cc9fb02f8ffacab01ea87c5fd5b000601bf0182c1ff23bba9d115a3cc970b92d2c90f000601bf018af10181d8fb7dabab68e9ed22f8cf21ca9514fbc90df49906fec30396cd01f3fb7ae73a8b20af230bcf2a001a01bf01bc010200000fb902000bd12ac5098620f6baa4a59913e0d695e38f08fdb2e6fec106caf287a18502ff90f7d4eb01e5f0c7e68d78b4eee09336ddecc2fd20ebc18ecb0af995da990993ef9aef08ecc0dfdf0386cfdea502f9c09ff501eaafebe360000601bc018ff9a123c1b78f15a7a1890b94c8970f000501bc0185cdef0181efa57dc0f568fbf322fed121ca9514ff970df49906ffdd03979301f4a57ae73a9521bf230bd12b001a01bc010610c1010bd52ac909862181e3b8f7bd13e7bbd5ae8b0980be83f28506cd93f1e4d9038094d6d0d701e6bfcdca8178dea2c59f36f0d5c2b120f6e6c1b70afcf7c0bd09978294eb08efc6959b0387d686f902fac2878901eb80b7af57000601bc01aae7e523cdd28b15aecaed0b98b3b30f000501bc0186d3eb01829bf97dec89699fff238ad521ca951586b30df49907829103989f01f4f97ae73aa921bf230bd52b001a01bc01b101000601bc01db2acf09862192e197f2f313f1d3f4dec509858eef9fab06d0c6d1ca970381daa58ab901e7b6969fef799cb09cf1378cf381bf2187decdd90b82ca99f3099bdecbe508f48ea5b503899fc3f702fc84e1e701ebf9a8e156000501bc014ed38dcb23dffac515b9c9c30b9e949d10000501bc01889ce50182def77eace769d691239cdb21ca9515919d0df4990785df0399f101f5f77ae73ac721bf230bdb2b001a01bc01a701000601bc01e72adb098621b4dcd5e9df148684b3bfb9098eb0c5f9f706d7ac9195930384e5c1fdfd01e9a3a7cbcb7a98cbcc9537c5adffdb21a9cee69d0b8defccdf09a597b9d908fd9ec5e9038cb2bdf302ff8a97a301edeb8bc556000601b601a3d9972484cbb915cfc6ef0ba9d5f10f000501b6018baed90183e4f37faea36ac2b523c0e721ca9515a6f10df499078cfb039d9501f7f37ae73b8321bf230be72b001901b7010f930200050dbf010bf32ae70986149ab4f2a0ad0997d29cd4c306de91d0e08f0387f0def1c101eb90b8f7a77b94e6fbb937fde8fdf721cbbefee10b9994ffcb09aed0a7cd0986aee69d038fc5b7ef03828fccdf01efdceea951000501df014ff4a4e324a99cad15e5c49b0bb597c510000501df018ec0cd0184eaef0180afdf6baed923e4f321ca9515bcc509e1ab06dbd103a0b920000601df01bf21bf220bf306001a01df01ff01010000080f331805132c040207010504060e00000013040f04064502192b02010323000b01e3010bfb2aef098614a7fff1b6a5099de8d6bbcb06e2d5a5e7b70389f89ce99901ecaec4bf8f7be7cec5d138a3bafcdf21e289e4b90ba0d8cc9309b4f69bc5098cb9d1950391d289970384939b8701f0fe85c151000601e301aa81eb24c1d2a515f497e30bbcedfd0f000501e30190ccc50185c497018186876bf6f123fcfb21ca9515cafd09e7f306dbd103a2d120000501e3013be721bf220bfb07001a01e301f3010100001005020201220e1812030101190f04031a01120000001805341211010502020f21190c28000a0a84010c872afb098614bcb0b0979909a78aad969706e9bae5b2b3038d83b9dcdd01ee9bd5eaeb7ce3e9f4f538dbf5fafb2283f9fcfd0babfdfeff09beaf89b90995c9f1c90394e58393038798d0c301f2efe8a551000501ba0150facdb724e6a399168a958f0bc8afd110000501ba0193deb90186ca93018287c36ce39524a18721ca9515e0d109f1df06dbd103a5f520000601ba01a321bf220c8706001a01ba01e101000504aa01d902000c8d2b81098614c6c8cfc7d309abdb98c3bd06ecedc597f1038ec98896bf01ef929ec0d97da1f7ccc738f893ba892294f2899f0bb1d0d8b509c38bc0b3099a9281e30396aec0910388dbaba101f3e8d9d754000601ba01a2f39d24f8cbd3169593e50bce90bb0f000501ba0195a7b301878d910182c8a16d99a724b38d21ca9515ebbb09f6d506dbd103a7c720000601ba01c121bf220c8d06001a01ba01d801000504a501d302000c912b85098614cdae8f92cf09aee6b5b78106ef8fafdbc5038fcce792ab01efe1a4a4cd7dcbabb1d3398afcb9bd22a097bc8b0bb5b2bed909c69ebaaf099d97b79f0397b4e8e50389dd92b501f4b9a5a3019ba29b8d51bde1e12584e6cf169cbdc90bd1fbd706cb92ff0396adaf0187b9e50182f3b56dbdb324bf9121ca9515f2d709f9f906dbd103a8d3018e000601b601d521bf220c9106001a01b601d20102000001070081000c972b8b098614d7c6aec38909b3b7a0e4a706f2c28fc183039192b5cc8d01f0d7ecfabb7e89b989a539a799f8cb22b18fc8ad0bbb85988f09cafaf1a909a1dfc7b90398fea5e3038b9fed9301f5b296d56fc5ad9b5f000501b501978f8903000901b501a7efef03000501b50187fce36df3c524d19721ca9515fdc109feef06dbd103aaa518000501b5013cf321bf210c9707001a01b501c9010100000ebf02000c9f2b93098614e591add98109b9cddacbaf06f785e4c8ab039399f3c3e501f1f5f8c2a37edca0d3bd39ccebf7b322c7daae850bc2c8e4d709d1a0e5a109a7eab2b1039b8af78b038da3bbbb01f6d3aded708ecf835e000501b501afc58103000901b501abaeb703000501b50188d68b6ebbdd24e99f21ca95168bf90a85b706dbd103acbd18000601b5019b21bf210c9f06001a01b501be010200000eb902000ca32b97098614ebf6eda3fd09bcd8f7bef306f9a7cf8bff03949dd2bfd101f2c4fea6977f85d4b8c939dfd4f6e722d2ffe0f10bc6aacafb09d4b3df9d09aaefe7ed039c919fdf038ea5a2cf01f7a3f9b970b39ff75e000501b201bbdffd03000901b201ad8ddb03000601b20182df6edfe924f5a321ca951693950a88db06dbd103adc917000601b201af21bf210ca306001a01b201b801020000000cab2b9f098614f9c1ecb9f509c2efb1a5fb06fdeba493a70396a590b7a901f3e389edff7fd8bc82e13a85a6f5cf22e9cac6c90bcdee97c309dad9d39509b0fad2e5039e9df1870390a8f0f701f8c590d170fcc1df48bad0f525d495f513e1b8fd0aacf9a305b0cca302e9acdb0189dc876fa881258dab21ca9516a1cd0a8fa306dbd103afe101eab97ae73dd721bf210cab0b950ae50983038101e701a5694d372321150f0b07050301130ead010101b500370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1429,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xebb0200050601af0100050601ab0100050601970100050601930100051e018b021a0118010a050d1f08021b180313020110050200000e89020100000e831f00051901fd02220e1f15192e210108050dfb0e00052501f90100052501f302080202020117011848370a02040113051811070114050df1020300000de72000050601cf0100050601c90100050601c50100050601c30100050601a9020100000da502010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1429,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block15 (.nil))
      36 174 0x10890201000010810800050601fd0100050601f30100050601db0100050601c90100051e01c5021a0149090f181204020409040401010210050200000fbf1900050601bb0100050601b30100050601a9010005060195020100000f810700053601f5022e341a180e0801060a03030102010e1100051a01e30208040113370903030204031812060c09030112050200000ed91b00050601d50100050601cb020100000ec102010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1429,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xebb0200050601af0100050601ab0100050601970100050601930100051e018b020402010101465e170414050a0d01091010050200000e89020100000e831f00052301fd0201173c0204020301011c0d1204010302030112050dfb1800051d01f90100051d01f302060235151a19040c010619010c050df1020300000de71800050601d10100050601c90100050601c50100050601c30100050601a9020100000da502010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1429,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block17 (.nil))
      36 176 0x108b0201000010830800050601ff0100050601f30100050601db0100050601c90100052201c5021f0110083b02020202021b13020309010304070114050200000fbf1d00050601bb0100050601b30100050601a9010005060195020100000f810700053401f5022a0a2814010302010d22010a04040701101300051601e302150223081e110301020c270e08010e050200000ed91700050601d50100050601cb020100000ec102010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block19 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons fangEightIntervalAt1381component_02Block5 (.cons fangEightIntervalAt1381component_02Block3 (.cons fangEightIntervalAt1381component_02Block1 (.cons fangEightIntervalAt1381component_02Block8 (.cons fangEightIntervalAt1381component_02Block10 (.cons fangEightIntervalAt1381component_02Block12 (.nil))))))))
      19 1643 0x1303012c0310090c04020202032c1104020202021400000003020402030302183315184303010148030c0801031101041835000b039e019f2a9709861ff4ab88fac31392cd85aff508d9f4bccffb06b0ef81e5a702f3a6e9c5a901dee48c8fff74d980a0e13585c5f7cf1fe9dd94c90acdf4b1c308efd8899508c6bd83b102fac8838702ece9d6bb01e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee8779a5bb65b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f0199001901ba01108f010104000603ae019f0986208b85c0d8ab13a09cf3cecd08e08d91d2a306b5b4a6c4ef02f5af85f0e101e082d0aa8775ac85c0d935aba5b4d72080b086810ad5bad7ab08f6809ded40000603ae01fcd5b4cf04000603ae01e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf23000a03ae01d69902001803ae011a01e401ff01010000690737171919090f0d0802020c0000000e0502031707122b03020a0e181502021026000701010603ba01a309862096b2dcc79f13a784eaddf908e399bc93b706b7d6f8f4d302f6b39486bd01e0d1f2b78b75d5c890d535be95939b208bd9bedd0ad99dea9f08f994a89940000603ba01fddc8db304000703ba01848885688dbdeb4cac82d722d9e9f914e98caf0af480b104fac5ff02fcdd997ef4b322000a03ba01d69902001903ba019901001801ca01f701001509af010ba72aa50986209c9ed0b4fd13aac5c9eccb08e4e5b8ebc506b8ecc3a49902f6f792f99701e0fad895c175eaf7a9df35c7f0b5f12091c3b9f70adb96bdfd08fae4a3ab08ccc7eea902fea1b6b902eeeda4e301e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb979fbe36680f52280a721e89f14b3b109a2ff06e6bb038bd501edb376d738c320af230ba7019a001a01f001f3010100001a072f042902021b180d02010102020215000616010f05010102012b050f0419042b03011801011213000501010705f50100000bab2aa9098620a7d1f78ee913b1b194a2bf08e7f3b7e19106bb90b1b69502f7fbe7f5db01e1caa4e09d7694d09a8335daeaa38d209cf2fbbb0adefbd3e908fdfa869f08cfcda3e502ffa8d7b502efef8bf701e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57aa6f766a581228cab21e89f14bacd09a6a306e8ef038ce101ee8776d738d720af230bab019c001a01ba01eb01000505f5010bad2aab098620adabcabbdf13b4e6f9bdb908e9bab79bf706bca2a8bf9302f8be92b3fd01e1f28b85cb76a9bcd29535e4a799db20a2cadc9d0ae0ee9edf08ffc4f7d908d18ffec302ffeca7f302f0afffc101e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37abcc166b7872292ad21e89f14be9b09a7f506ea89038da701eeb176d738e120af230bad019a001a01bf01e7010100000fdd02000bb32ab1098620beb8c4c2c113bf88a98ea708ee8fb5cca906bfd88dda8d02fa8591eee301e2e9bdf5d576e881facb3680ddfdc520b3d1fec30ae6c5ffc10984a5cc8708d5d88edd0381b799ad02f1f2da9f01e7a18f9b60000601bc018b8589238582a7158381b10b81c9ef0f000501bc0180b787018092ad7afd9f66ed9922a4b321e89f14c98509aceb06edd7038ef901efaf76d738ff20af230bb32b001a01bc01dc01020000000bbf2abd098620e0d2b8d08513d3cb88b08308f7b9b2ad8d06c6c3d8908102fd9390e4af01e4d8a3d5e977e58ccbb736b9cbc59920d5e0c38f0af1f5c185098de6f4e308dee8af910384ccfca102f4f88fdb01e994cac75d000501c0014ddc98ed23a9f483159992b50b8d95eb10000501c00183cbe3018199a17bfedb67d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab76d739bb20af230bbf2b001a01c001c50101000001070081000bc92ac7098620fd92d9b0d313e4d882b6e508ff9cafd38b06cc9dabbcf702ffdee59bd901e69fa390cf78cdaae49136e8fc969f20f297a6f90afbb2b7d30995ddac8508e6b5f4e703879f8ed702f7bcd1cd01eadfbc81019cada5874e9fe9ab23c8d2e515abcba30b96eabd06d1869d03869d85018289d77ceacd68b3db22e6c921e89f14f0df0df49906faf50394fb01f2fd7bd539ed20af230bc90b9f0ae50983038101e701a5694d372321150f0b07050301130fb3010101c300230101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1427,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2133 0xe9502000cc12bb30986159b8980b2d909d28fdda2d70789838090f3039baff4b69d01f6e9c5edab0181a58082b53ae2a2f5bb23a1aec6bd0be0ba97bf09eaa094f909c1d8b8ef03a3b5b1d30395f2e8a501fbd39de572b1bc8b5a000501b00190bed903000901b001b99b9f03000601b001b8d378a3ff25cfc121c49316c9a70e000701b001b5e302000601b001c521b9210cc106001a01b00194010200000e8d02000cc72bb9098609d6dfdeb5e1078cb59285a5039cf59fbccb01f7dff9a4ad0181e382c9f33afebbad9d23b2a3ceab0be68befb909eefbdfcf09c6a0c98903a4fecac50397b5c38301fccbf9c372e8abcd59000501e101a2e3ef03000901e101bbe9d903000501e1018bfbc578a3ff25e1c721c49316d4910f000801e101b501000601e101e321b9200cc706001a01e1018c010200000601022b0618100601010c0c040f050d0804120000000501030206012901781203020118120d0c04012e000d038c01c92bbb098609d8a589bc8f078dc5edac8b039db783948501f887b58c830181f7d8e1dd3b87ee959323b7f5a6a50be7fcb7b709f0c4f8c109c7e3a3e703a5c1d2eb0397f6b6cd01fcf4988d72fad0e34f000501ad01a8f0a103000901ad01bcd99703000601ad0191eb78a3ff25e7c921c49316d7df0e000701ad01b7fb02000501ad013eed21b9200cc907001a01ad018901000604e901cd2bbf098609dbafdfc8eb078fe7a3f9d7039ebacac2f901f8d6acdbaf0182a18591b13b9ad3e4ff23c398d6990bebddc7b309f3d7aaa509cae8d9a303a6c7e3b70398f89de101fdc4d5a1739f9b8f4f000501df01b5898503000901df01beb89303000501df018cbeb778a3ff25f3cd21c49316defb0f000701df01b98702000601df018121b9200ccd06001901df010e850101000001011109430101031503160101021615000501df010402030102010117011602107b020201211b0c011415000b01dd01d32bc5098609dfffe0dbf5079399b5ee89039ffff5c9a701f9cce092b10182df87d8ef3bb6ec9ce123d48dde870bf1af9fad09f8b2f4fb09cfb0e9bd03a890fca9039abaf8bf01febdb0ff73d68ad14f000501dd01c7ae9b03000a01dd0186cd02000601dd0181a978a3ff2685d321c49316e9e50e000701dd01bad902000601dd019f21b9200cd306001a01dd01fd010100001f1d132c02020101020111060118180110000000051101180a221902011913050c0603010102122c000a0aeb010cd52bc7098609e1c58be2a30794aa9194ef03a0c1d9a0e101f9f49bfa870182f3ddf0d93bc09f84d723d9dfb6810bf39fe7ab09f9fc8ded09d0f3c49b03a8d484cf039afbec8901fee5cfc973e8afe750000501ad01cdbacd03000901ad01c1f68b03000601ad0197cf78a3ff268bd521c49316edb30e000701ad01bb9f02000601ad01a921b9200cd506001a01ad01fb01010000000cdb2bcd098609e6958cf5ad0797dca389a103a28784a78f01faeacfb1890183b1e0b8973bdcb7bcb923ead4bdef0bf8f1bfa509fed7d8c309d5bbd4b503aa9d9dc1039cbec6e701ffdeaba7749f9fa956000501b001dfdfe303000901b001c4c4c503000501b0018ddac178a3ff269ddb21c49316f89d0f000701b001bcf102000601b001c721b9200cdb06001a01b001f301000502d701e902000ce52bd7098609edefe49593079dafebcb9f03a4cff6dcb101fcaffab7b70184998fafa93c8bb5c4872486ecf5d10c82a4a79b0a86c5d4fd09dd899a8b03acecc6ff039f8388d90281a7c49974fad99748add3b326fe9ddd5b000901a701c8f1fb03000501a7018ec9ff78a3ff26bbe521c493178aa30f000701a701bfcf02000501a7013ff921b9200ce507001a01a701e801000505a9010cf92beb098607a8d6fccf9b03a9e1dbc6f501ffbad0c4930185e7ed9dcd3ce9b1d3a324bf9de5950c9589f7870a96a1cdf109eca4a5b703b28b99fb03a48c8cbd0284b9f5fd76b1ccf34a000501aa01bb99d103000901aa01d1cce703000601aa01a8fb78a3ff26f7f921c49317aeaf0e000701aa01c58b02000601aa01dd21b91f0cf906001a01aa01d1010005059701cb02000cff2bf1098607ac898ec3cd03aba786cda30280b183fb950186a5efe58b3d85ca8b8524d092ed830c9adbcf810a9afd98c709f0ecb5d103b3d4b2ed03a5cee79b0285b2d1db76e8bcb54d000501aa01cdbee703000901aa01d49ba103000501aa0190ebed78a3ff2789ff21c49317b9990f000701aa01c6dd02000501aa0140fb21b91f0cff07001a01aa01ca010200000dc702000d832bf5098607aeaac5919903acaacdfc970280fffbcac10186cf9c94df3d98afdaf124dbb69cf70c9ebcdefd0a9e8fcaab09f3f1eb8d03b4dac3b903a6d0ceaf0286838eef778d86e153000501ae01d9d7cb03000901ae01d5fa9d03000601ae0198b978a3ff27968321c49317c0b50e000701ae01c7e902000601ae018f21b91f0d8306001a01ae01c601020000010700810dc502000d852bf7098607afbba0b7ff03acecb1d3d10281a7b7b2970186e3f2acc93da1e2c2e724e187f4f10ca0ada6fb0a9fd8e39d09f5b4c5eb03b59dcbdf03a791c1f90286abadb9779fabf748add3b327dfe3fd5f0009019501d6e9db03000501950191aedf78a3ff279c8521c49317c4830f0007019501c8af020005019501419921b91f0d8507001a019501c401020000000d9d2c8f09860188dbfccac13e92c4a1ef25a4dc94a90cb6f486e30ab2c78df50a87d586d303bbc2afa703ad9cacf1028a8e9cb178fae9ff48add3b328a8f8d513ddf3eb0aab8bf505e1a3c302e8ebfd0193baa778a3ff27e49d21c49317efab0df49906dab703cef701ea8f7ad1429121b91c0d9d0b930ae50983038101e701a5694d372321150f0b07050301130dab010100000da7020c0102070c301e01a40005030103010101020201011405020b00330101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1427,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block20 (.nil))
      31 2583 0xfbd02000bd12ac3098620f0c7a3e5af13dd9195bce908fbe4f2bec706c9db8794a302fecca694ed01e5c7b0bfdb789fa5cc8536d485b9eb20e5d0898d0af79ad8af09929da38908ecc0dfdf038689e18302f9c09ff501ea85edb55b000601ee0181f9e723bb88e915a3b8bf0b92c8a10f000501ee018588890181d8837dc0f568fbf322fed121c49314ff970df49906ffdd03979301f4a57ad13a9521b9230bd12b001a01ee010510cd011b03271d041503181502010d05020201010112000000031002021c151517010101191701140201021229000a14b9010bd52ac7098620fbeeb4e9ab13e3f5b9a5cd08feefc8cba306cbfcbde1ef02ffcfedc3e101e696a88f8778c8d1fbd936e6eb89d720f0f3b9810afafbe8ab0995afd4ed08efc6959b03878ff1cf02fac2878901ead6aac957000601bc019ce3c323c7a1cd15aae0fb0b96b2e50f000501bc01868ded018284cf7dec89699fff238ad521c4931586b30df49907829103989f01f4f97ad13aa921b9230bd52b001a01bc01b50100050ac6010bdb2acd0986218ce98eafa513ee8bef82e30983bfc9dead06cfaecfd6a103819598ca8f01e78cdbc6897986d4c397378383c1b92181e8c0ef0b80cdc0a5099a8b9fc308f48ea5b50388d98ac102fc84e1e701ebcf86a757000501bf014ec5828d23d9c6e315b5ddd50b9c92cb10000501bf0187d6c30182c7c17eace769d691239cdb21c49315919d0df4990785df0399f101f5f77ad13ac721b9230bdb2b001a01bf01051087010f9702000be72ad9098621aedec1bb991482b8dabd8f098cdfcc84c106d692f3bf8503849feed6eb01e8f9c2b48d7a82d9d29337bbb4b0fd21a3d2d0cb0b8bf0f09909a3c2b4ef08fd9ec5e9038bebbca502ff8a97a301edc0bde35b000601b60195bfa123fe918f15cbd7890ba7d2970f000501b6018ae7ef0183cda57faea36ac2b523c0e721c49315a6f10df499078cfb039d9501f7f37ad13b8321b9230be72b001a01b7019601000504ab010bf32ae509861496e5c5f7bb0995ffceaad506dcf797a7e90387aac4e3c701eae6a9a2917afedee18f37f3e5a0c121c5bce0a70b9794a08d09acf9ca9b0986aee69d038efdee8903828fccdf01efb1f59f51000501ba014fe5fcb524a2dbbb15e1d0bd0bb391e310000501ba018df99b0184d3890180afdf6baed923e4f321c49315bcc509e1ab06dab703a0b920000601ba01bf21b9220bf306001901ba010f8302000508f801f702000bfb2aed098614a4ae8dc983099c94fac48d06e1ba84c3810389b1d3c1af01ec8498c0e97bd1b7c0b73899b0c09921dc83c08f0b9ed6c08509b39eade3098cb9d19503918a8fa10384939b8701f0d2efc754000601ba019bcfed24bb8d8315f0a1b50bbae6eb0f000501ba019084e30185aca1018186876bf6f123fcfb21c49315cafd09e7f306dab703a2d120000501ba013be721b9220bfb07001a01ba01f6010200000ee502000c872af9098614b8daf983af09a5b4fceaa106e89ea8abe5038cbca9ce8b01edf0ffaeed7ccdbccfb338d1e1afdd21fdedcfeb0ba9f9eff909bcd5c38f0995c9f1c903949cc185038798d0c301f2c4a7835a000501b70150ec8d8124dfd7af16869ae90bc6a6b710000501b70193968f0186b285018287c36ce39524a18721c49315e0d109f1df06dab703a5f520000601b701a321b9220c8706001a01b701e401000607b9018d2aff098614c2f1aee0c509aa84fdfdab06ebd0baa097038e81d4d4b901eee7b2e5ef7d8bbf96f138edf9e7bf228ee2d7d90bafcbc7f309c1b18de5099a9281e30395e5d9f70388dbaba101f3bd82e150000601e90194abcb24f1fcc5169197c30bcc869d0f000501e90194dee50186f4f70182c8a16d99a724b38d21c49315ebbb09f6d506dab703a7c720000601e901c121b9220c8d06001a01e901db0101000001180a040a160213052e010e010502041000000011030301191826020302030f0e120d0d102a000709f201010700810000000c912b83098614c9d5d2c9a909ad8fd48a8706edf1f0ede3038f859c83ad01efb6aab59b7db4ebc6c53980dfb7ab229a8687cd0bb3acd7ef09c4c3bfc9099d97b79f0396ebeac30389dd92b501f48dbff5019b86b2db51af95a724fe95a91698bfff0bcff0e106c9fbf90395e4c90187a1c30182f3b56dbdb324bf9121c49315f2d709f9f906dab703a8d30192000601b201d521b9220c9106001a01b201d501000601b201972b89098614d3ec88a6bf09b1dfd59d9106f1a482e2950390cac789db01f0acddec9d7df2ee8e83399cf7ef8d22aafb8fbb0bb8feafe909c99f8a9f09a1dfc7b90398b583b5038b9fed9301f5869bd36fb1afbd54000501b20190babf03000901b201a6f68903000501b20187e4b56df3c524d19721c49315fdc109feef06dab703aaa518000501b2013cf321b9210c9707001a01b201cd0100060499019f2b91098614e1b4cff88709b7f581b6c906f5e6effdad0392d1d5e7c301f1cacd8af57ec5c6edab39c2c38ee522c1c1efa30bc0c0cfe109cfc3ede709a7eab2b1039ac1a4cd038da3bbbb01f6a795fb6ffac49554000501b501a8ec8703000901b501aab48103000601b501bdcd6ebbdd24e99f21c493168bf90a85b706dab703acbd17000601b5019b21b9210c9f06001a01b501c1010100000ebd02000ca32b95098614e898f3e0eb09baffd7c3a506f888a6caf90393d59d96b701f299c4daa17eeef39cff39d5a8ded122cce59f970bc4a1dfdd09d2d69fcb09aaefe7ed039bc7b599038ea5a2cf01f6f7d38f709f8ec15e000501b201b584eb03000901b201ac92fd03000501b20188ea996edfe924f5a321c4931693950a88db06dab703adc918000601b201af21b9210ca306001a01b201bc01020000000cab2b9d098614f5e1bbb2b309c19583dcdd06fccb93e6910395dcabf49f01f3b7b3f8f97fc1cbfca739faf3fea922e3abfeff0bcbe3ffd509d8fb839309b0fad2e5039dd3d6b10390a8f0f701f898cdb770e8a3995b000501b201cdb6b303000901b201afd0f503000601b201c3b16fa881258dab21c49316a1cd0a8fa306dab703afe117000601b201d721b9210cab06001a01b201b101000601b201af2ba1098614fcc5df9b9709c49fd9e9b906feeccab3dd0396dff3a39301f486abc8a57feaf8abfb3a8dd9ce9522eecfaef30bcfc58fd109dc8db4f709b48088a1039ed9e6fd0391aad88b01f8e98acb718cedc548add3b325d9cf975c000901b301b1aff103000501b30189effd6fcc8d2599af21c49316a8e90a92c706dab703b0ed18000501b3013deb21b9210caf07001a01b301ab01000501b3010cbd2baf09861594a4dcc9f509cf858795fb0786e1c9c3a7039aacad87a901f69ace9dff0180fbd3d2e13acfbda5cf23968b96c90bdcd987c309e78de39509bed383b303a2afa1870394f1819101fb82e0d1728cf1df48add3b32684a5f513ddf3eb0aab8bf505b7bca302e8ebfd018b8c8778a3ff25c3bd21c49316c28b0df49906dab703b4d701ea8f7ad13eb121b9210cbd0b930ae50983038101e701a5694d372321150f0b07050301130e99010101b0003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1427,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 168 0xebd0200050601b30100050601ad01000506019b01000506019501000506018f020100000e8b02090806011701060d1c1801300d020402030112050200000e872100053401ff0206261e1816011d0d05020c01010b0e1100051801fd020208050115040a0e181701300f02060210050200000df51900050601e90100050601d30100050601cd0100050601c70100050601c50100050601ad020100000da902010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1427,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block22 (.nil))
      36 187 0x108f020100001087022b051701111a020101191601011103020102120510850203000010832500050601f70100050601df0100050601cd0100050601c90100050601c30100050601bf0100052601b7021701121c02210204020202020112060e03070d010304030118050200000fad210005060199020100000f850700050601f90100050601e70100050601dd0100051e01d70215030319181811040a0d19030d08030110050200000ecf020100000ec302012100450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1427,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 168 0xebd0200050601b30100050601ad01000506019b01000506019501000506018f020100000e8b020d04073024010402020318111005030810050200000e871f00053601ff021104020c220714130101021819090c010201121500051601fd021b020315460228040a0c010601020e050200000df51700050601e90100050601d30100050601cd0100050601c90100050601c50100050601ad020100000da902010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1427,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block24 (.nil))
      36 183 0x108f020100001087021b011602300d04020203181204020a0603020301140510850203000010832700050601f70100050601df0100050601cd0100050601c90100050601c30100050601bf0100051e01b7020d0a131c2d02020129050209010d010110050200000fad190005060199020100000f850700050601f90100050601e70100050601dd0100052001d702190f2810120302010102010101010c25091012050200000ecf020100000ec302012300450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block21 (.cons fangEightIntervalAt1381component_02Block23 (.nil)))
      22 1974 0x10b30201000010ab0203180906020501010a150a07021402011005020000109f020122000c010108069901952a8709861fc6fca4a9eb12f7b0fc998d08cdc4e6ffe306a7e5d488af02ef96f7d5a101dca7ae99c773b38c819934ba918c971fbcbdbac10abee9e8eb08e389b8ad08beefbddb02f6ade88f02eaa594c901e0ced889668cbfa74aefc8832284958d14b5d9bb0ad98aa504eea7cb02f5b1ad7cbb8f78b9c964debf21ca9521c4931492f309949d06dbd10386df01eab976d737e920af230b950199001a01e401b1010100001817051d060405240b030f0403010e0000001a011b14180103182f0d020503030e26000a0ee9010b992a8b09861fd2a3b5ade712fe95a081f108d0cfbd8cbf06aa878ad5fb02f09abf849501dcf6a5e8f373dcb8b0ed34ccf6dc831fc7e0eab50ac2caf8e708e69bea9108c1f4f39702f7b3f8db02eba6fbdd01e19f959d66b189d34b8ab1df2290adf114bd81f70adcf4e904f086c702f6b7917ce7db78e4dd6582cb21d69921c493149a8f0997c106de850387eb01eb8d76d737fd20af230b99019a001a01bd01a901010000109d02000b9f2a9109861fe39e8ef3e11388abd5df8708d59fbe9fc906adb99ccaad02f1dfea8ac301ddecd99ff5749abaf8ab34e98f93e51fd8d5f2a30ac89cd0e108eaf7b4e708c6bd83b102f8fd91cd02ece9d6bb01e297f0fb66e7f9954bb2d0a922a2d38714c7fed10ae2d4cf04f2d58102f7ffe77daacd79a5bb65b8dd21e89f21c49314a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f01a3001a01ba019c01000605f101a72a9909861ff9ecb0fbd91395f49db0cf08dbb4eab98106b1fc89e5c502f3e6f8e8ab01df8ac8becd74ed93d7d3358edab3bd1fef9cd28b0acfdef0d908f19c98af08ccc7eea902fb89b2e502eeeda4e301e3b8eba367b18ded4be8a3e122bb84cf14d6cfc90aeaa9d704f692f902fa8baf7e83e579fbe36680f52280a721c49314b3b109a2ff06e6bb038bd501edb376d738c320af230ba70199001a01be018b010103000807b201ab2a9d0986208593c1ffd5139cd8c199b308debfc0c5dd06b49dc0b39102f4eac0979f01dfd9c08df97596c087a735a1c083a91ffac081ff0ad3c080d508f4aeca9308cfcda3e502fc8fc3b102efef8bf701e489a8b767d5d8994c838dbd22c79db314ddf8850aee949b04f7f1f502fb91937eb0b17aa6f766a581228cab21c49314bacd09a6a306e8ef038ce101ee8776d738d720af230bab0199001901bb01108301010000000bad2a9f0986208ae78ac1d313a08ad38de508e084ebcc8b06b5ae9bd9f702f5aca3eed901e080fbf5cf75ab969f9135aaf2eb9f208091d9f90ad5b0c8d308f5f7e38508d18ffec302fcd2cbd702f0afffc101e4b1c7815e000601be0190c2ab22cda9e514e1cca30af089bd0f000501be01fbd4857ec6d77abcc166b7872292ad21c49314be9b09a7f506ea89038da701eeb176d738e120af230bad2a001a01be01ff01000502fa01f502000bb32aa50986209be1e487cd13aaa188eafb08e4d4ecdf9506b8e0adcea902f6f1cef58701e0f7afacd175e998e6cf35c78ba381209186e1e70adb82a0cd08fad3addb08d5d88edd02fe9be4c902f1f2da9f01e5aaa2df5a000501bb014cb8e0f522dfcefb14ecc8fd0af5e9a306c9fbf902fd9cdb7f89c97afd9f66ed9922a4b321c49314c98509aceb06edd7038ef901efaf76d738ff20af230bb33f001a01bc01f401000505fa010bbf2ab1098620bdd79793c113becdf4a5a708edf4ef85a906bfc4d1b78d02f9fca581e301e2e4969ad576e59df5cb35ffbc92c520b2f0f1c30ae6a5d0c109848ac38708dee8af910381ae96ad02f4f88fdb01e79bda9b57000601bf01899e89238499a71582c2b10b81a8ef0f000501bf0180ae8701808fad7bfedb67d9bd22c8bf21c49314ded909b6d706f4f303929d01f1ab7ad139bb20af230bbf2b001a01bf01dd01000502ff01cb02000bc92abb098620d9f981ddb713cfc8cdeba108f5cfc6a58f06c59899f98b02fcc597b78501e4a9c1a18377ccccecdd36aeba9a9320cf89a9a50aefd8b8b7098bf8bfc108e6b5f4e70383fdbfeb02f7bcd1cd01e8e4f38d5a000601c001cca6af23a2d7a11594e7c70b8af3990f000501c00182fcc10180feeb7ceacd68b3db22e6c921c49314f0df0df49906faf50394fb01f2fd7ad139ed20af230bc92b001a01c001ca0102000001070081000bcb2abd098620dfccca9fb513d2fadfdfd308f794f1abbd06c6a8f59ff102fd86fb8ebf01e4d0fd88d977e1a384c736b7ed828920d4db819f0af1c980b5098dc1d8b308e7f8cfc50384c0c89102f7fdc59701e98d91d761000601bf01d9db9d23a8e3d31598bbe50b8ce8bb0f000501bf0183bfb3018195917d809768c5e122eccb21c49314f4ad0df49906fc8f0395c101f3a77ad139f720af230bcb2b001a01bf01c7010100000fc102000bcf2ac1098620eaf3dba3b113d9df83c8b708fa9fc7b89906c8caabedbd02fe8ac2bdb301e59ff4d885788acfb49b36cad2d1f520dffeb1930af5aa90b10990d48a9708eafe85810385c6d8dd02f8ffacab01e9ddceeb019b86b2db4df4c4f923b4fcb7159fe4a10b90d2ff06c9fbf90384c5970181c1dd7dabab68e9ed22f8cf21c49314fbc90df49906fec30396cd01f3fb7ad13a8b21b9230bcf0b930ae50983038101e701a5694d372321150f0b07050301130fc0010201c200290101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block27 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1381component_02Block19 hcut01) (.cons fangEightIntervalAt1381component_02Block14 (.cons fangEightIntervalAt1381component_02Block16 (.cons fangEightIntervalAt1381component_02Block18 (.nil)))))
      24 1615 0x171601a702010000109b0208000d0dd90110a502000b992a8d09861fd7fa83a5a11381c99bc9c708d295d2ad8906ab98b3eded02f0dcc68f8301dd9df6efb573f199d8eb34d6aecba51fcdb5c6e30ac4bcc2a108e7e5efa708c1f4f39702f7f7a58d02eba6fbdd01e1c7c9bb66c3b8d54b97ede92296bdc714c0d8910adeeb8f04f0f6c102f6faa77cfe8d78e4dd6582cb21d69921ca95149a8f0997c106de850387eb01eb8d76d737fd20af230b99019e001a01bd01a401020000109902000b9f2a9309861fe8f7e2a0d7138be1bafa8108d6e6bddaaf06aecb93d3ab02f2a294c8e501de94bfc5a374afa7b0bd34f2cc8ab31fdeadd3850aca8f9bd708ecc2a6a108c6bd83b102f9c0e28b02ece9d6bb01e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b79a5bb65b8dd21e89f21ca9514a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f01a3001a01ba019801020000000ba72a9b09861fffca8bc59f1399acba8ff908dcfcf7c1b706b38ee8dad302f4a9d2c0bd01dfb2cb8d8b75828efad535989e899b1ff4f8b8dd0ad1d2e89f08f2e89a9908ccc7eea902fbcdb3b302eeeda4e301e3e1d28567c3d3eb4bf5f0d722c19bf914daaaaf0aeca2b104f783ff02facf997e9ab379fbe36680f52280a721ca9514b3b109a2ff06e6bb038bd501edb376d738c320af230ba701a0001901ba01108702000601ba01ab2a9f0986208af3a097c313a091f9daf508e08894b4fb06b5b0d39ea702f5adb1bca901e081d0f0ff75abc2dfe135ab8788cf20809debc90ad5b4cec308f5fb949508cfcda3e502fcd3dc8702efef8bf701e4b29dd167e8a4df4c90df9b22cdb6f514e1d4930af08dcd04f8e3a302fbd5957ec7877aa6f766a581228cab21ca9514bacd09a6a306e8ef038ce101ee8776d738d720af230bab0199001a01ba01ff01000507e1010bad2aa109862090c7eac0d513a3c4d9c0b308e1cde2eedd06b6c1c8c09102f5efa0fa9f01e0a993e2f975c09cd2a735b4bbc8a92085f0c4ff0ad7a5c1d508f7c4d19308d18ffec302fd96f0b102f0afffc101e4dac3b767facd994c9e96bd22d3c4b314e5a9850af2839b04f9d2f502fc98937eddb17abcc166b7872292ad21ca9514be9b09a7f506ea89038da701eeb176d738e120af230bad019a001a01be01fb01000502fe01f102000bb32aa7098620a1c5c9bc8b13addcf8f0ed08e69ece9c8306b9f4a8a5cf02f7b4efb48101e19fdcb8e775feaaa9f935d0d987b72096e8d1a10adcf89b8b08fca1888d08d5d88edd02fee0adaf02f1f2da9f01e5d3b4e95a000501bf014cc6bca322e5eced14f0a7db0af7e48506cb92ff02fde18d7fa0af7afd9f66ed9922a4b321ca9514c98509aceb06edd7038ef901efaf76d738ff20af230bb33f001a01c001f001000502ff01070081000bbf2ab3098620c3c187b2f713c28db7d1e108efc0a4f6cf06c0d9e7f0cb02fac08ca7c501e38cede4c376fac5d99d36899485d320b8d8e9e50ae89dcdf70985d9f68108dee8af910381f3a7ab02f4f88fdb01e7c597cd5b000601bf019787ef238abde11586a5870b83a5d90f000501bf0180f3810180a6ab7bfedb67d9bd22c8bf21ca9514ded909b6d706f4f303929d01f1ab7ae739bb20af230bbf2b001a01bf01d9010100000fc702000bc92abd098620dfe7fb80d113d38b96cd9708f79cad97b906c6aeb299dd02fd89b9dd9301e4d2bc9ea577e28795fb36b89ac49520d4f6a8f30af1d28dd1098dc9a6f708e6b5f4e70384c38cfd02f7bcd1cd01e98ed4cb60000601ea01da9c9923a981971598cdc10b8cf1df0f000501ea0183c1f7018195fd7ceacd68b3db22e6c921ca9514f0df0df49906faf50394fb01f2fd7ae739ed20af230bc92b001a01ea01c6010200000101010a0e180e1c030101180113050315011200000003020101010110130b030f7d1c310e2a000a01c3010bcb2abf098620e5bcc5a9e313d6bdf6b2d508f8e1fbd19b06c7bfa7bbc702fdcba99b8901e4f9ff909f77f6e188c136c1cf83ef20dac982a90af3c380e3098f92e3f508e7f8cfc5038586a1a702f7fdc59701e9b6fab1019ba29b8d4de7d3bb23af8ed5159ca2b30b8ee7ad06cb92ff038484f50181aca77d809768c5e122eccb21ca9514f4ad0df49906fc8f0395c101f3a77ae739f720af230bcb0b950ae50983038101e701a5694d372321150f0b07050301130fc3010101b900270101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1423,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2511 0xeb302000caf2b9d098614f582c5c7e309c0e9f189ad06fcabc1eda10395cdfb838f01f3aee3b5897fbd89b49739f8ed80b922e28e99ef0bcbafb3a509d8cf84c309b48088a1039dc581c10391aad88b01f88fe7a770e4a3a959000501e501cc8be303000901e501afb8c503000501e50189bec16fcc8d2599af21b88f16a8e90a92c706d88303b0ed18000501e5013deb21ad210caf07001a01e501b2010200007719061210080f060101012a05010d02040302180005039b010101121c0203157501011914061401021011000a14ba010cbd2bab0986158cd980c79909cbcbaee69707849dd5c2b30399998fccdd01f5c2a2faeb0180cdb0e4f53abab98afb2389bbecfd0bd8beceff09e3cbb9b909bed383b303a19993930394f1819101faa8d8a571e3f9cb4893d8af25f6d3995e000901b601b5c2df03000501b6018ada9370cab725c3bd21b88f16c28b0a9e8506d88303b4d718000601b601b121ad210cbd06001a01b6019f010100000e9b02000cc12baf09861593baecebcd09ced4f7a5a30786bea4a3ef039a9ca7e1e101f690fea1870180f6cea9d93acd97fbd72394db97810bdc9eb2ab09e6dcdaed09c1d8b8ef03a29ef3cf0395f2e8a501faf8f8c97288b6e75f000501cc0182e7cd03000901cc01b7a18b03000601cc0186cf70eec325cfc121b88f16c9a70aa1a906d88303b5e317000601cc01c521ad210cc106001a01cc019a010200000a100101010510341501010141021300050101011402000711b3010e9302000cc72bb5098609d3a3a483f50789ef9ab689039be18c81a701f787879ab10181b4bad0ef3ae9a6a4e123a5ca96870be1ee87ad09ebb6ccfb09c6a0c98903a3e7c4a90397b5c38301fbf1a8ff72bf92d154000501b00195869b03000901b001b9eecd03000601b001c9a977f8eb25e1c721b88f16d4910e000801b001b501000601b001e321ad200cc706001a01b00192010200000e9102000cc92bb7098609d4e888a3bb078affc1e6e7039ca2d88be901f7aeb4edbf0181c989b3a13af2d5dd8f23ab99eb890be3ddf98309ecff9dd509c7e3a3e703a4aab4c70397f6b6cd01fc99b99172d1b19f59000501ad019b90b503000901ad01badde303000501ad018bdfc777f8eb25e7c921b88f16d7df0f000701ad01b7fb02000501ad013eed21ad200cc907001a01ad019001000606eb01cd2bbb098609d7f1d0e2c7078da090c8a3039da5f0a0ed01f7fd9093db0181f2a6f8853b85b4cdeb23b6b9958d0be7bddcaf09f090bf8909cae8d9a303a5b095830398f89de101fce9d9b572f5eebb4f000501ad01a7a4e903000901ad01bcbc8f03000601ad018c8377f8eb25f3cd21b88f16defb0e000701ad01b98702000601ad018121ad200ccd06001a01ad018b01000601ad01d32bc1098609dcbffdc1990790d186dabd039eead4c0b301f8f3998d850182b0939f9b3ba1c2f6f523c7a894930bed8db1b109f4eab19709cfb0e9bd03a6f8e5dd039abaf8bf01fde289eb73accaa54f000501ad01b9c3b703000a01ad0189d102000601ad01cedd77f8eb2685d321b88f16e9e50e000701ad01bad902000601ad019f21ad200cd306001a01ad018301010000000cd52bc3098609de84e1e0df0791e1ae8b9b039faca0caf501f99ac6e0930182c4e281cd3baaf2afa323ccf7e9950beefda38709f6b381f109d0f3c49b03a7bbd5fb039afbec8901fe8a99fd73bee8f356000501b401bfcdd103000901b401bff8e703000501b4018ce4fb77f8eb268bd521b88f16edb30f000701b401bb9f02000601b401a921ad200cd506001901b4010e81010104000705b501fb02000cdb2bc9098609e2d38ebfb1079592a49db503a0f184eabb01fa90cfd9bd018382cea8e33bc780d8ad23dde6e89b0bf4ccf88909fb8cf3ff09d5bbd4b503a984a6d5039cbec6e701ff82cab373f5c4dd53000501b001d1ec9f03000901b001c2c6a903000501b0018da7d577f8eb269ddb21b88f16f89d0f000701b001bcf102000601b001c721ad200cdb06001a01b001fa01000505af01ef02000ce52bd3098609eaab83dd8f079ae3e9918b03a3b9819f8501fbd5b3f9830183e9d894dd3bf5edf29323f9f591a50bfdfcb0b70a82f887c109dd899a8b03abd2d7eb039f8388d90280cb9b8d74d0dde34893d8af26f09fa15b000901a701c6f29703000501a7018e96eb77f8eb26bbe521b88f178aa30f000701a701bfcf02000501a7013ff921ad200ce507001a01a701ee01000507e3010cf92be7098607a686f2f8b703a8c8fa889901fedefcb88f0185b7ebecd13cd3c8a5df24b291e3b90c90dba1930a92ceaec509eca4a5b703b0efba9703a48c8cbd0283dcbcc176878fef4a000501aa01ad85a503000901aa01cfc9f303000501aa018ff59777f8eb26f7f921b88f17aeaf0f000701aa01c58b02000601aa01dd21ad1f0cf906001a01aa01d7010100000dd102000cff2bed098607a9b7e98ad103aa8ddea7df01ffd585b1b90185f5d893e73cefd6cee924c380e2bf0c96aaf6950a97a8a0d309f0ecb5d103b2b88af103a5cee79b0284d4ecf776bdebd953000501ae01bfa3f303000901ae01d297b503000601ae01b7f177f8eb2789ff21b88f17b9990e000701ae01c6dd02000501ae0140fb21ad1f0cff07001a01ae01d001000903f601cd02000d832bf1098607abd8b7ec8d03ab90f6bce30280a3e0d7d501869ef5d8cb3d82b5bfc524cea08cc30c9a8ad9c10a9ab9c28709f3f1eb8d03b3bdebad03a6d0ceaf0285a58d9b76e2a8f54d000501aa01cbb8a703000901aa01d3f5e103000601aa01e4ad77f8eb27968321b88f17c0b50e000701aa01c7e902000601aa018f21ad1f0d8306001a01aa01cc01000501aa01cb02000d852bf3098607ace8df9ceb03abd2c2c7a50280cb8eaae30186b3c4bafd3d8be4f7f324d3efe1c50c9bfacb970a9c8292e109f5b4c5eb03b480dbcb03a791c1f90285cd9dad76f4c7c34893d8af27d1c2c1550009019e01d4e4f7030005019e0190facb77f8eb279c8521b88f17c4830f0007019e01c8af020005019e01419921ad1f0d8507001a019e01ca010200000db102000d9d2c8b09860284a3b2908b0188aaf5d7d53dfc9e9c9b2597abdddd0cb2b99f9f0aaee9db990a87d586d303baa39eb303ad9cacf10289aedf8578cfb6eb470005019c019abcf9030009019c01df9aff030006019c0185b377f8eb27e49d21b88f17efab0e0007019c01cef7020006019c019121ad1d0d9d06001a019c01b001020000010700810dad02000da12c8f09860188d4939cb93e8efd8cf725a2cb87e10cb69982cb0ab1fafccd0a8adabc8f03bba8feef03ae9e94850289feffa978f3f4874893d8af28a6d1ad13d6e9c70aa7b19905e0f9ab02e7eac10193b1ef77f8eb27f0a121b88f17f6c70df49906d88303d08301e9bb7aa542a521ad1c0da10b8f0ae50983038101e701a5694d372321150f0b07050301130dac0102019f003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1423,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block28 (.nil))
      32 2434 0x50ad5010bcf2abd098620df8fddf28513d2d69ede8308f784a59f8d06c69cdfca8102fd81b78aaf01e4cdd49fe977dfc4c1b736b787ef9920d49ea98f0af1b4e385098db0e2e308eafe85810384baf6a102f8ffacab01e989e0c757000601bf01d8caed23a8a283159894b50b8cd3eb0f000601bf01b9e3018193a17dabab68e9ed22f8cf21b88f14fbc90df49906fec30396cd01f3fb7aa53a8b21ad230bcf2a001a01bf01c701000502fb01c502000bd12abf098620e4e1a2e5db13d68794f09d08f8c989bed306c7ad86fadf02fdc38394f101e4f581f2f777f493a3e936c0b7a7c720d9edfe910af3a4d4db098ef9b3bd08ecc0dfdf0384fde6bf02f9c09ff501e9b1f0d95a000501bc014de5faf323aeac9d159be7ab0b8ec8b510000501bc0183fcbd0181a9bf7dc0f568fbf322fed121b88f14ff970df49906ffdd03979301f4a57aa53a9521ad230bd12b001a01bc01c401020000000bd52ac3098620f084accd8713dce98194d108fbd2d1fddf06c9cdd5dc9b02fec69ba9f501e5c3dd9993789db0e8cd36d39698a320e58da8950af784b88709928ad4f108efc6959b038683c6fb02fac2878901ea8290fd5d000601bf0180daff23bac0d115a38d970b92b1c90f000501bf018581f10181d5fb7dec89699fff238ad521b88f1586b30df49907829103989f01f4f97aa53aa921ad230bd52b001a01bf01bd010100000fb302000bdb2ac909862180f8fba88913e6fbe3cb9f0980a0fedcb106ccfecbeeb503808affc9bb01e6b9e692bd78db9d8fe336efa4c1ad20f5fca79b0afcd48d890996e4c6ff08f48ea5b50387cc97d502fc84e1e701eafac1b360000601d301a8eb9123ccdf9f15ae85f90b988fa70f000501d30186c9ff018298d57eace769d691239cdb21b88f15919d0df4990785df0399f101f5f77aa53ac721ad230bdb2b001a01d301b2010200001731110202170d0a02031810000a01d3019f02000be72ad5098621a2e298de8d13fba1a8b8bb0989bdd899d506d3e0b892e9038394c888c701e8a5f8859179d6f5de8f37a7c193c12197daa5a70b87f3b78d09a098ab9b08fd9ec5e9038addb98902ff8a97a301eceba29f5a000501cd014ef98bb523f19cbb15c3f7bd0ba3cae310000501cd0189da9b01839e897faea36ac2b523c0e721b88f15a6f10df499078cfb039d9501f7f37aa53b8321ad230be72b001a01ce019e010200001f03021102171e1339080c010c1200070bec010f8b02000bf32ae10986148fc6eda5d70992dab1d6f906dac2a4b79d03869e90c7d301ea9289f7e57ad2ceacbb37dfdde5d521b9b8a3b30b9392e19109a9cc8fb70986aee69d038deedabd03828fccdf01eedc838b55000601ba01c9abd92495d9d715d9e9810baf869f0f000501ba018ceab70184a3bd0180afdf6baed923e4f321b88f15bcc509e1ab06d88303a0b920000601ba01bf21ad220bf306001901ba010f8a02000504af01ff02000bfb2ae90986149d8ac5eebf0998edc2d59106df83c1fa950388a4c0f1db01ebafc0c49d7ba589b68338859bc78d21cff6f7bb0b9ad2a7e909afeed29f098cb9d195038ffa9bb50384939b8701effcc3d354000501bb014ffeebf124ae82bf15e8b4d90bb6d8c710000501bb018ef59f0184fcb5018186876bf6f123fcfb21b88f15cafd09e7f306d88303a2d120000501bb013be721ad220bfb07001a01bb01fe01000a04aa01872af5098614b1b08adbdb09a28a9c92b506e5e5ae9ec9038bae89b0e701ed9bd2b6f17ca0e284af38bdb899a121f1d4f5c70ba5f1d1ed09b9a2b6bb0995c9f1c903938bbce9038798d0c301f1eda4bf50000601ba01cf8c9524d2bfdb15fea69d0bc294830f000501ba019285bb018681e9018287c36ce39524a18721b88f15e0d109f1df06d88303a5f520000601ba01a321ad220c8706001a01ba01eb01000504a501e302000c8d2afb098614bbc2ed92a909a6d8c8f18706e996a4b0e3038cf2edd0ad01ee91dbb09b7cdeceabc538d9c6c2ab2282c3f4cd0babc1a6ef09bdfca8c9099a9281e30394d48dc30388dbaba101f2e5d4f5019acee1f750f79ca724e4dea916899eff0bc7f1e106c7cded0393cdc90186c4c30182c8a16d99a724b38d21b88f15ebbb09f6d506d88303a7c7018e000601b501c121ad220c8d06001a01b501e201000504a001dd02000c912aff098614c2a4d9b6dd09a9e291b09306ebb6f3929f038df685e5b101eee0b6d6b77d87ebf0a938eca5b387228de39ed10bafa18a9b09c18dc9fd099d97b79f0395d9edff0389dd92b501f3b5f5996ed2d8974893d8af24f0f2dd60000901b601a2b4fb03000501b60186f0ff6dbdb324bf9121b88f15f2d709f9f906d88303a8d318000601b601d521ad210c9106001a01b601dc0102000001070081000c972b85098614ccb7bbedab09aeb0be8ee506eee7e9a4b9038fbaea84f701efd6bfcfe17dc5d897bf3988b3dc91229ed29dd70bb4f0df9d09c5e7bc8b09a1dfc7b90397a2bed9038b9fed9301f4aea5cf6f89b4815f000501b5018391ab03000901b501a582bd03000501b50187b3d96df3c524d19721b88f15fdc109feef06d88303aaa518000501b5013cf321ad210c9707001a01b501d3010100000ec902000c9f2b8d098614d9fb94b69309b4c3cf8cfd06f3a986e7b10391c19aaeff01f0f3f69c997e9893a18739adf1bdc922b590f1df0bbcb0a5f509cc89fef309a7eab2b10399adffd1038da3bbbb01f5cee6976fd2aeb95e000501b5019bba9303000901b501a8bf9503000601b5018cd16ebbdd24e99f21b88f168bf90a85b706d88303acbd17000601b5019b21ad210c9f06001a01b501c8010200000ec302000ca32b91098614e0dd80dac709b7cd97cc8906f5c9d5c8ed0392c4b2c48301f1c2d1c2b57ec1b0e5eb39c0d0aea522c0b09be30bc09089a109cf9ba0a709aaefe7ed039ab3e08d038ea5a2cf01f69f86bb6ff6ebd55e000501e201a7cec703000901e201aa9dc103000501e20188b98d6edfe924f5a321b88f1693950a88db06d88303adc918000601e201af21ad210ca306001a01e201c20102000015021911052904020219051f010901021000000004052b24060302011815010101020a070303122c000a01b9010cab2b99098614eea0d9a3af09bde0a8caa106fa8af38be50394cae2ee8b01f2e0888eed7f93ebefb339e68e8fdd22d6eeefeb0bc7cfcff909d5bde38f09b0fad2e5039cbfa1850390a8f0f701f7bfc78370bfe68d4893d8af25bff7af13d6e9c70aa7b19905adda9902e7eac1018992856fa881258dab21b88f16a1cd0a8fa306d88303afe101e9bb7aa53dd721ad210cab0b8f0ae50983038101e701a5694d372321150f0b07050301130eb7010101af00370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1423,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xec50200052201b902080403160211041902541d060118090c10060204141700051e01b50100051e01a1021204031602121a13020202330d04040410050200000e9d1900052301950208021d17010a0e17012706030c080201010112050e93020300000e931e000506018d010005060185020100000e830700050601fb0100050601ef0100050601d90100050601d30100050601cd0100050601cb0100050601b3020100000daf020e0401040201072120090807141c0c07020412050dad02032000430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1423,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block30 (.nil))
      36 218 0x1097021d07180e0a1101171f150101010c030801011205109502030000108f02010000108b2500050601ff0100050601e70100053901d5020d0802020c0d1435012b1d010c050fd31200054d01d102011702110106111008020201010117011a13030114050200000fc91d00050601c70100050601bf0100050601b5020100000fa1020e04020201171a16090b1e1206190e050f9f020300000f8d020805010508242b02331503010c050f8b020300000eff3700050601ed0100050601e50100050601df0100050601d5020100000ecb02010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1423,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block29 (.nil))
      24 2030 0x11040301010e0a15020117011203010101180e070f05040201011a1b0008069101bf02000b932a8109861fb681cae3f112ed9ac6bbf708c8f4e5ecd906a4b3c293fd02edd1cccef301dbb0fae2c572f589b9db349df8d4b51fabc8b2d30ab99890f108deadedd708bdace2fd02f4e4cf9d02e9e4a0ff01dfd5fcab65d5cfe54ac7a9b921f1eff714aadce10ad3aabf04ebd99102f3e8d77bf89d78a3ff64ccb921c49321b88f148fa50992cb06dab703869901ea8f76d737df20af230b93019d001a01bd01be010005069101bb02000b952a8309861fbbd38fd7c712f0cbbcce9108cab9ca8c9f06a5c3e9c4db02ee9398d9b501dbd8a8b5d37389d89c8d34a7a88ce31fb19887d50abb8882c708dff6beb108beefbddb02f5a7bfbb02eaa594c901dffe8cbd65e7eeb34ad4d9bf21f7fa9114aeafd70ad59f8904ecc8a702f4abb17c8ebb78b9c964debf21ca9521b88f1492f309949d06dbd10386df01eab976d737e920af230b95019d001a01be01ba010203000601be01000b992a8709861fc6f699bef312f7ada8f2c508cdc392cbab06a7e4b8a69702ef96b0eeb901dca783dbef73b2f5e0f134ba86fdbf1fbcb7b1d90abee7e5f308e387dfe508c1f4f39702f6ad9ff702eba6fbdd01e0ceace1668cabcf4aefb9cb22848ec514b5d5c30ad9889d04eea6d302f5b0e57cbaf778e4dd6582cb21d69921b88f149a8f0997c106de850387eb01eb8d76d737fd20af230b99019b001a01c101b1010100000107008110a502000b9f2a8d09861fd7eae899f51381c08ba99308d291bfa9fd06ab95aeb8b102f0db958dff01dd9d8cd59973f0e2888734d695a6c91fcda6b0df0ac4b7baf508e7e1d1f308c6bd83b102f7f5f0d102ece9d6bb01e1c6dd9766c387b94b97c9dd2296ad9314c0cea50adee5fb04f0f49502f6f8f37cfdd179a5bb65b8dd21e89f21b88f14a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f01a7001a01d501a401020000031a0e21160201180b0307020d0205061016000707d001109502000ba72a9509861feeb0fbe8cd138f83e3f1fb08d8a4d0a89506afd6cbfba902f2e1c5b88701debac3a1d174c39d91cf34fbd388811fe3e584e70acbf781cd08ee8494db08ccc7eea902fa81b1c902eeeda4e301e2e79ddf678c81f14bcd89f522aed5fb14cf99fd0ae6b8a304f4b0ed02f983db7dd6c979fbe36680f52280a721b88f14b3b109a2ff06e6bb038bd501edb376d738c320af230ba7019e001a01be019401000501be018d02000bab2a9909861ff9d485cff91395e5d096af08dbae98e7a106b1f79adce502f3e4ddcd8b01df899ec7ed74ecbad6b3358eb1f8dd1fef84aeeb0acfd6e4f908f195b68f08cfcda3e502fb87928502efef8bf701e3b7be835a000601be01e7ea8122baeaaf14d6bfe90aeaa1b70f000601be01898f7e83857aa6f766a581228cab21b88f14bacd09a6a306e8ef038ce101ee8776d738d720af230bab29001a01be018c01020000108902000bad2a9b09861fffa5cac3cf139996c6a8c908dcf2fd86e706b387c28dc302f4a6a9d7cd01dfb0cc9afb758189b8e53597e1b18b1ff4d483ed0ad1c6d6cf08f2de86e908d18ffec302fbca82a302f0afffc101e3dfce9560000501be014bf59a8722c0f4c914da92df0aec968110000501be01facbe97e99a37abcc166b7872292ad21b88f14be9b09a7f506ea89038da701eeb17aa538e120af230bad2a001901be011088010200000ffd02000bb32aa1098620909a999ed113a3a9a8df9708e1c1a9e5b906b6b8b89fdd02f5eb8df79301e0a6d594a575bef5dffb35b3efda952085c382f30ad796abd108f7b7f8f708d5d88edd02fd92d2fd02f1f2da9f01e4d7fecb61000601bb019daa9922d3939714e58bc10af1f3df0f000501bb01fc93f77edbfd7afd9f66ed9922a4b321b88f14c98509aceb06edd7038ef901efaf7aa538ff20af230bb32a001a01bb01fc01020000000bbf2aad098620b283b6d4d513b7ceedccb308eade83a2dd06bd9aa4c49102f8f4d6b69f01e292e786f976baceaea735ec8caca920a7a180ff0ae2b5d5d50980ebdd9308dee8af910380a3f4b102f4f88fdb01e6c8dfb75d000501dc014cedcabd22f7d0b314fafd850afdaf9b06c7cded02ffa4937fe1b17bfedb67d9bd22c8bf21b88f14ded909b6d706f4f303929d01f1ab7aa539bb20af230bbf3f001a01dd01e5010100001c0302010119170114030a06030103012c050f040501161c000701e9010fd302000bc92ab7098620ce9b8f978313c8c3bca7b508f2b5f8c0bb06c2ebe9b7e702fbbcd2eae901e3d7cba6bf77a1d89aa1369af9c68f20c3afaa890aebe58e830988d6f0d508e6b5f4e70382f2a5c702f7bcd1cd01e891b0915b000601e801b0badb239683b5158d9bd30b86f68d0f000501e80181f1d50180d0c77ceacd68b3db22e6c921b88f14f0df0df49906faf50394fb01f2fd7aa539ed21ad230bc92b001a01e801d2010200001710050202182e0101181602020a020b10000000120912064301030118060d1503060e28000a01c3010bcb2ab9098620d3ecd48ad913cbf4b2b9cf08f3fadce08106c3fc90e8c502fbfe9ef5ab01e3fef8f9cd77b6a6fcd336a4a8febd20c8feff8b0aedd4ffd9098a9fc1af08e7f8cfc50383b595e502f7fdc59701e8b9c0a3019acee1f74dbdeae1239c8dcf1590eec90b88ead706c7cded0382b4af0180e6e57d809768c5e122eccb21b88f14f4ad0df49906fc8f0395c101f3a77aa539f721ad230bcb0b8f0ae50983038101e701a5694d372321150f0b07050301130fcf010101b900270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1423,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xec50200051e01b902070619182b03021206070a050b0e0101101300052201b50100052201a102050d045f0101010129010302010904040501010114050200000e9d1d0005270195020e04020202170c08062903010101192502010102020416050e93020300000e9322000506018d010005060185020100000e830700050601fb0100050601ef0100050601d90100050601d30100052101cf021c011b0c0c0c0c1503180b050107110810050dcd020300000dcb1c00050601b3020100000daf02060d022809011b14020114012c090e050dad02031c00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1423,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block33 (.nil))
      36 226 0x10970202020102181012190204062a010615041005109502030000108f02010000108b2300050601ff0100050601e70100053b01d50204041b11010511021703010101012906010d0401060116050fd31c00054901d1020f350418180e140e030d08010c050200000fc91500050601c70100050601bf0100050601b5020100000fa10204032808181105010118110202101600071d019f0100051d018d02040202010101480a05010105013e0404030112050f8b020300000f811e00050601ed0100050601e50100050601df0100050601d5020100000ecb02010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2245 0xeab02000cc72ba709861582efa7a2b509c78fd7d5bb0780fab7e0e70397dac7f1e901f4cff7f7bf018091bee9a13a9f9cc78f22f99191890bd385db8309df84cbd509c6a0c989039fd6eec70397b5c38301f9b48f9171aefb9f5a000501df01e4feb503000901df01b2ffe303000601df0199c771a4d525e1c7218e8116d4910aa69f11000501df01b501000601df01e32183210cc706001a01df01aa010200001719063e0102011c0e080d0601030e0000000e09020302110712181e30060e020226000c0cd1010cc92ba9098615869bfc9cfb09c8d2c48d95078289a9b4a903989bc1af8701f4f6f482d10180a5f3d0cf3aa8c0998122fed9dbe70bd4f39ecd09e0cb9fdb09c7e3a3e703a0998ac90397f6b6cd01f9dbecdf71c182f156000501b601eb80fb03000901b601b3eded03000601b601afc971b6db25e7c9218e8116d7df0aa7f106cfcd03b7fb17000501b6013eed2183210cc907001a01b601a7010100000ea302000ccd2bad0986158cf5a6928709cbd89cfcc90784a78cdbad03999db4a9c301f5c4ec98f50180cedd9fab3abb87bce52389eaf1a30bd8cea5e109e3d8c7e709cae8d9a303a19dc2cd0398f89de101faaba7fb71e5929547b8e9e125f7868767000901b001b5ca8103000501b0018adbcd71dae725f3cd218e8116defb0aab9506cfcd03b98718000601b001812183210ccd06001a01b001a201000501b0019b02000cd32bb3098609d0a0e2a3d70787d3e1d5f3039ae0a0e19d01f6b9e0baab01818bfbd5b53ad6f2b2bb239ac4d1bd0bde96f0bf09e8acc3f909cfb0e9bd03a2e496d3039abaf8bf01fba2c0e5729ba98b53000501b001898dd903000901b001b8949f03000601b0019dd37290f92685d3218e8116e9e50ab08b06cfcd03bad917000601b0019f2183200cd306001a01b0019a01000501b0019902000cd52bb5098609d1e3cedbb10788e2d3a9b5039ba19a9ebb01f6e0dcc5bd0181a0b0bce33ae09684ad23a08d9c9b0be084b48909e9f397ff09d0f3c49b03a3a6b2d5039afbec8901fbca9eb372adb0dd53000501b0018f909f03000901b001b982a903000601b001b3d572a2ff268bd5218e8116edb30ab1dd06cfcd03bb9f17000601b001a92183200cd506001a01b0019801000501b0019102000cdb2bbb098609d6ac9482bf078c8fa8a3fb039ce486d69501f7d5d0e6f30181ddcef2ed3afc80fa8323b0e6fcb50be5ccfee709eec7949109d5bbd4b503a4ed86db039cbec6e701fcc1b79d72e3c7d353000501b001a197f103000901b001bbccc703000501b0018bf5db72d991269ddb218e8116f89d0ab6d306cfcd03bcf118000601b001c72183200cdb06001a01b00190010200000e8502000ce52bc5098609ddfab299810791d9e0c5c5039fa8e688ab01f998bd9ecd0182c3d6f7d33baab393bd23ccd1f28b0beef0d0d909f6a8b8af09dd899a8b03a7b892e5039f8388d901fe888ba373bdeded59000501a701bfa4cf03000901a701bff2f903000501a7018ce3e576e1e526bbe5218e81178aa30abeed06cfcd03bfcf18000501a7013ff92183200ce507001901a7010e8402000502d1010cf92bd90986079ceed188d903a4b2a4ecd701fc9e968e8101848fe7819f3c8797c6b12484a7ddb70c81b7f4bd0a85eb80eb09eca4a5b703acceaaf903a48c8cbd028195b3af74f2baa147b8e9e126fbbe8b52000901aa01c8bfdd03000501aa018ebff976e1e526f7f9218e8117aeaf0f000701aa01c58b02000601aa01dd21831f0cf906001a01aa01ed010100000de702000cff2bdf098607a09ba6839f03a5f591a4b101fd938aafb70184cd85b7a93ca382bc87249581bdd10c8780bf9b0a8abefcfd09f0ecb5d103ae94feff03a5cee79b02828ccc9975a8d19753000501a7018dc5dd03000901a701cb89fb03000601a70181ff76e1e52789ff218e8117b9990e000701a701c6dd02000501a70140fb21831f0cff07001a01a701e601020000000d832be3098607a2b989aaa303a6f7849eed01fde182c5db0184f5ef86853cb5c9dfeb24a092d38d0c8adbc6af0a8dcca58909f3f1eb8d03af99b78303a6d0ceaf0282dc87b575cce0bb50000501d70199cae903000901d701cce68f03000601d701ae8376e1e5279683218e8117c0b50e000701d701c7e902000601d7018f21831f0d8306001a01d701e1010100000b0a0202010112091816141e15090e0103011200000004020305031513057815021916081201102c000b01d901852be5098607a3c7fafde503a7b7fddc8b01fe87fed0ed01858aa3edb33cbeedb1dd24a5db9deb0c8cc989f90a8f92f98f09f5b4c5eb03afdbd38503a791c1f9028383e58375dee88d49000501d3019fcdaf03000901d301cdd49903000501d3018fc48576e1e5279c85218e8117c4830f000701d301c8af02000501d301419921831f0d8507001a01d301df0101000015031811072a0518011802040d020202100000000204020201010202181206185d130805012a0613142e000a03de010d9d2bfd098603adc3afbaf30281dbcfd6c50186ff9dc5db3dae9988b524e8c29ed30ca2ebb4f10aa1e2e9d70a87d586d303b5f6a39d03ad9cacf10286e0c8ab77b7c3e5440005019b01e7ebf7030009019b01d7fd91030006019b01cc9d77acd727e49d218e8117efab0e0007019b01cef7020006019b019121831e0d9d06001a019b01c5010006019b01a12c8109860282a9c7ece90187a88794b73dc0e0ac9924f3d3b48f0ca6c6bc850aa4f091e30a8adabc8f03b6fadba103ae9e94850287b083c777dbd3893d0005019b01f3f183030009019b01d9d9a5030005019b0191f8a177d0e327f0a1218e8117f6c70f0008019b0183010006019b01a521831d0da106001a019b01c1010005019b010da32c8309860282d0c3f7fb0187bcbbfbe53dca83fe8b24f99bfeed0ca8b3ffcf0aa6b6e5e90a8c9d96ed03b7bcf7a303aedf87cf0287d7e19577eddadb47b8e9e127f9f3c913be85c90a9ab3d705dac7af02e4a5af01928ea377e2e927f6a3218e8117fa950df49906cfcd03d0c901e795798b42af21831d0da30b810ae50983038101e701a5694d372321150f0b07050301130dbf0101019800310101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block35 (.nil))
      27 2092 0xbf32ad30986219aaddbe1df13f69bb787b90987988db1f706d28992ad930382b2d9e5fd01e7eb9ca3cb79b894f4953799c3d7db218fa8ce9d0b858dc4df099ded81d90986aee69d0389f9d5f303828fccdf01ecafb3c558000501ba014ee5919723e893b915bebeef0ba0ddf110000501ba0188f6d90182fcf30180afdf6baed923e4f3218e8115bcc509e1ab06cfcd03a0b920000601ba01bf2183230bf306001a01ba01a5010100000f9902000bfb2adb09861483ce8af1d1098da3bf90df06d6c4d8fb9b0384b6bfdaf501e9878cd0937a89e891cd37bed29fa321a5caf9950b8cc3d38709a487d1f1098cb9d195038c82c5fb0384939b8701edcea9fd5a000601b7019a8dff24809dd115ccf8970ba8a6c90f000501b7018afef10183d4fb018186876bf6f123fcfb218e8115cafd09e7f306cfcd03a2d120000501b7013be72183220bfb07001a01b7019801020000000c872ae709861497da88d0f50996b4c9defb06dd9e82f0a70387bc98caa901eaf0f592ff7b84a4fde137f6a88acf21c6feb9c90b97d4e8c309adafca950995c9f1c9038f8fee87038798d0c301efbcdbd101998c87994fe9c99b24a4acf515e2ce930bb3d3cd06bfacc3038e8b950184d987018287c36ce39524a187218e8115e0d109f1df06cfcd03a5f50191000601b201a32183220c8706001901b2010f8502000601b2018d2aed098614a1e087c0c7099afd8f868906e0cad7eaed0388ff85828301ebe5e9b4b57bc1c3b3eb38929380a521d7d899e30b9d9db3a109b283c6a7099a9281e30390d6c28d0388dbaba101f0b3f4bb6da39dd554000501b201b6b4c703000901b2019a87c103000601b2019b8d6d99a724b38d218e8115ebbb09f6d506cfcd03a7c717000601b201c12183210c8d06001a01b201fb01000604d501912af1098614a8b9b1b5d3099e82e7f5bd06e2e8bb91f1038a80f7fcbf01ecb3e1cad97beaad82c738a4daa48921e2e9af9f0ba0f8bab509b590eeb3099d97b79f0391dafa910389dd92b501f183afd76dc7acf954000501c901c2b9d303000901c9019be3d503000501c90185c7916dbdb324bf91218e8115f2d709f9f906cfcd03a8d318000601c901d52183210c9106001a01c901f501000506b60104161a18650e04010f390a000904ea010eed02000c972af7098614b2bfb0a5a509a2cbad9ccb06e695908cb7038bc3e4b49901eda8d5ec8f7ca7cbb8d138c0c599df21f3c38fb90ba6c1859309b9e4eac509a1dfc7b90393a1ce97038b9fed9301f1fac8c16dfdc3ef59000501da01d4c1a503000901da019eadf303000601da0189976df3c524d197218e8115fdc109feef06cfcd03aaa517000501da013cf32183210c9707001a01da01ec010200000f0301240d57030105051310000503a10107021632120102022c020214050d000d06ac019f2aff098614bff2848fbd09a8d6defbb306ead0d6dabf038dc7caa99101eec4c698d77cf99ed68938e5d3e1a72289e5bab10badf793bb09bfffbadd09a7eab2b10395aabe9f038da3bbbb01f399bef96ec5e2b754000501b201eccbbd03000901b201a1e69b03000501b20186e19f6ebbdd24e99f218e81168bf90a85b706cfcd03acbd18000601b2019b2183210c9f06001a01b201e101000606ac01a32b83098614c6cbae84c909abdcb7eae706eceeba81c3038ec9bda3cd01ef92beaefb7da288a4e538f89b858b2294f6cfed0bb1d29acf09c38ce2e909aaefe7ed0396aef6a3038ea5a2cf01f3e8fa956ee9f1db47b8e9e124f8d0c95c000901e101a3c2af03000601e1018da36edfe924f5a3218e811693950a88db06cfcd03adc917000601e101af2183210ca306001a01e101db01010000111002180130060f0305261209010101100000000c05080201b5022b06021402010c27000501010601b8010000000cab2b8b098614d3fe81eee109b1e7e9c9cf06f1aa80cfcb0390cda398c501f0aeaedbc37df3dbc29d399da9ccd322ab98fae50bb988a8f709c9a7b38109b0fad2e50398b7e6ab0390a8f0f701f587f0cd6fb290a358000501b90190dae103000901b901a6fad703000501b90187e5ab6fa881258dab218e8116a1cd0a8fa306cfcd03afe118000601b901d72183210cab06001a01b901cf01010000010700810ecb02000caf2b8f098614dad7abe3ed09b4edc2b98306f3c7e3f6cf0391cf96938101f0fca6f1e77e9cc590f939aff0f0b722b6aa90a10bbce3b08b09ccb4db8d09b48088a10399bc9eaf0391aad88b01f5d7abe96fd69fc762000501e0019cdfed03000901e001a8d6eb03000501e0018891af6fcc8d2599af218e8116a8e90a92c706cfcd03b0ed18000501e0013deb2183210caf07001a01e001ca010200000405163002110202031806020b0203061201120000001c021e052b161a0f0602010315010e2a000a02eb010cbd2b9d098614f28ffebdd709bfc1b9bef906fbafffbf9d039595e8bfd301f38d8bbfe57fabb6e4bb39f0eaadd522dda69bb30bc9e2899109d7a3a7b709bed383b3039d8be2bd0394f1819101f7edbb8b70d4d58555000501b201c6f1d703000901b201aed9b103000601b201abbd70cab725c3bd218e8116c28b0a9e8506cfcd03b4d717000601b201b12183210cbd06001a01b201b701000501b2010cc12ba1098614f8e9a8b2e309c2c792aead06fdcde2e6a1039697dbba8f01f3db83d6897fd4a0b3973a83b1d1b922e8b7b0ef0bcdbd90a509dab0cfc309c1d8b8ef039e909ac10395f2e8a501f8bcf6a770f8e4a947b8e9e125d2f6e313be85c90a9ab3d705b0b5c502e4a5af0189d7c170eec325cfc1218e8116c9a70aa1a906cfcd03b5e301e795798b3ec52183210cc10b810ae50983038101e701a5694d372321150f0b07050301130eb1010101af00310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block36 (.nil))
      25 2362 0xb9f29ff09861faff7a0dfbb12e9c7c6ecbd08c7a0c38eb306a397ecf9bf02ed8aebda9101db86c0cfd772deeaff893493eae8a71fa5c08bb10ab795aebb08dcd5b7dd08c6bd83b102f49cbd9f02ece9d6bb01dfaad7f965c1f9b74ab8f2d321eba8bd14a6e58b0ad1a2d504eae19b02f3a0dd7be09f79a5bb65b8dd21e89f218e8114a4f9099cb706e1d30389bd01ec8b798b389b20af230b9f019b001a01db01c301000509a30105010202020261183c080301182a1406100702030116160008039301b302000ba72a8709861fc6a181e5e312f6fa9ad6d508cdabf4ed9b06a7d3b3c7c702ef8ed1cf8901dca2b0fc9f73b0be9cc134b8f9afef1fbbe2b6a90abecbbce308e2f087f508ccc7eea902f6a5ada702eeeda4e301e0c9ceb1668a97ff4aedefbb2283b2d514b59eb30ad8ebad6e000501be01f5a8f57cb8a779fbe36680f52280a7218e8114b3b109a2ff06e6bb038bd501edb3798b38c320af230ba72a001a01be01b20102000010ab02000bab2a8b09861fd1b5f2a8f712fdd3c4cbe108d0b1cddccf06a9f196eecb02f090c4c9c501dcf0a992c373d9a7eb9d34cbc0d3d31fc6f3cbe50ac2a6c3f708e5fdb08108cfcda3e502f7a9e5ab02efef8bf701e19989cd60000601d60188adef228fb7e114bcbb870adccfd90f000601d601ad817ce4ab7aa6f766a581228cab218e8114bacd09a6a306e8ef038ce101ee87798b38d72183230bab29001a01d601aa0102000044030109060402032d02010f0103040215000806a00110a702000bad2a8d09861fd780aacac113818099c6a708d1f4ba94a906ab8088c28d02f0d1be86e301dd97a59dd573eddcd2cb34d4e4a5c51fccbc96c30ac49487c108e7c4848708d18ffec302f7ec81ad02f0afffc101e1c0e79b5b000601bb0195cd892295baa714c089b10adec1ef0f000501bb01f6ef877cfaad7abcc166b7872292ad218e8114be9b09a7f506ea89038da701eeb1798b38e12183230bad2a001a01bb01a601000602f901b32a9309861fe7dfd3af9f138b8698b5f908d6bcffbbb706aeacddbcd302f294aabebd01de8c99bf8b74aafb88d534f0cf9b9b1fdd95f6dd0ac9dcd29f08ec98809908d5d88edd02f9b2d5b302f1f2da9f01e2b8808556000501be014bbdaad722a7c1f914caf4af0ae498b110000501be01f8b5997dbcb37afd9f66ed9922a4b3218e8114c98509aceb06edd7038ef901efaf798b38ff2183230bb32a001a01be019901010000108302000bbf2a9f098620899ea4f8db139f9296959d08dfce8a89d306b58687b1df02f59a83adf101dff68281f775a5b7f4e935a8a586c71ffec9b7910ad4ede7db08f5bff8bd08dee8af9102fcbffdbf02f4f88fdb01e4a6b1d960000601bb018ce5f322cbd19d14e0caab0aefc5b50f000501bb01fbc1bd7ec0bf7bfedb67d9bd22c8bf218e8114ded909b6d706f4f303929d01f1ab798b39bb2183230bbf2a001901bb01108201020000000bc92aa9098620a592bea0cd13aff1bef9fb08e79ca8a09506bad0bfd3a902f7dee2e08701e1b8eeb9d1768bbff9cf35d6d7a081209ab4ace70ade91b9cd08fda19cdb08e6b5f4e702ff8b89c902f7bcd1cd01e5ed85df5e000601ef01cf81f522e9ddfb14f2d1fd0af980a30f000601ef018bdb7faec97ceacd68b3db22e6c9218e8114f0df0df49906faf50394fb01f2fd798b39ed2183230bc929001a01ef01ef0101000004032f2a010301010118130104030c040204120000001c04010101012d0216180219101d0301102c000501010707d30100000bcb2aab098620aadcf6c29713b39e93f4c108e8df94d7ef06bbdfb1a6eb02f89fdc9da501e1dfeac4e3769ff4e0fd35dffaf1f3209ffcf7c50adffefd9708fee7f0e108e7f8cfc502ffcda5cb02f7fdc59701e694e3ad59000601bb01dca18f22efe0c114f6a0a70afaf2b90f000501bb01fecde17fc4cb7d809768c5e122eccb218e8114f4ad0df49906fc8f0395c101f3a7798b39f72183230bcb2a001a01bb01eb01000507d2010bcf2aaf098620b5f1e785ab13b9f7bde9cd08ebe4edc7a306bdfd94cdef02f9a1cf97e101e2ade2db8776c8deafd935f2c295d720ab8e8d810ae3da84ab0981f598ed08eafe85810380d1ddcf02f8ffacab01e6e49ec957000501d4014cf6dfc322fbe5cd14fdbcfb0afed6e506bfacc302ffd1ed7ff0cf7dabab68e9ed22f8cf218e8114fbc90df49906fec30396cd01f3fb798b3a8b2183230bcf3f001a01d501e301010000310f091301032c03010d090201010e1400070686010fe102000bd12ab1098620bbbc9fa6f513bda492e49308eda7d9fefd06bf8c86a1b102f9e2c8d4ff01e2d4dee69976dd93978735fbe5e7c920b0d6d7df0ae5c7c7f50983bbecf308ecc0dfdf038193f9d102f9c09ff501e78bfc975b000601bf0183fedd2381e89315818ba50b80c8fb0f000501bf018093f3018086d17dc0f568fbf322fed1218e8114ff970df49906ffdd03979301f4a5798b3a952183230bd12b001a01bf01e0010200000fd902000bd52ab5098620c6d18fea8913c3fdbcd99f08f0adb2eeb106c1a9e9c8b502fae4bbcfbb01e3a2d6fcbd7785fce5e3368ead8bad20bbe7ed9b0ae9a2cf890986c994ff08efc6959b038298b1d502fac2878901e7dbb7b360000601c3019ebd91238ded9f1588a7f90b84ada70f000501c3018197ff0180b2d57dec89699fff238ad5218e811586b30df49907829103989f01f4f9798b3aa92183230bd52b001a01c301d801000801c3010fcf02000bdb2abb098620d7b0b8cee713ce83bbc8f108f4f5f895bf06c4d6bec2fb02fca7a8879501e497cb9df377c39b9bed36aa98818320ccc1cdb50aeeeb99e7098b9d919108f48ea5b50383df85db02fc84e1e701e8d2d09d5b000501c0014dc69adf239ff4f1159392f70b8a83e910000501c00182de910180f4db7eace769d691239cdb218e8115919d0df4990785df0399f101f5f7798b3ac72183230bdb2b001a01c001ce0102000001070081000be72ac7098620f8ef8a98a313e28fb9a89508fe8782e3db06cbafe8b88702ffad80f6c901e681b3e0df78bdd8888136e1edecaf20edf58de90af9fcafa30994c589b508fd9ec5e90386ecade702ff8a97a301eac181f101998c87994e95d5fb23c4849515a8e8f30b95b0ed06bfacc30385eab50181f8e77faea36ac2b523c0e7218e8115a6f109d7bf06cfcd039d9501e795798b3b832183230be70b810ae50983038101e701a5694d372321150f0b07050301130fb9010101c3002f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xedd0200054701d1021508075b0202010414080903110c1000064d01cd02030313053e031f04100314060c050ecb020300000eb9021222181104031519010103160c2600052201b30100050601ab0100051c01a9020202011705142108072b120802020e050200000ea517000506019d010005060199010005060193020100000e870700050601ef0100050601e70100050601e30100053c01e10214040f1e24060202021b18090402020202020101141700051a01c70205070414102015170418090202040202030112050200000dc3020100000dc102012300430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block38 (.nil))
      35 235 0x10ad0200052101a9021a04141f01011713050101131a140602100510a702030000109d0201000010852200050601f10100051d01ed0201a1010d1111041919010a030802100006019b010fe50200052101e30207030101010111072e73051a1701150410050fe11600052101db0100052101d1021010030118181632110103030c09030110050fcf020300000fbb1c00050601a701000506019b020100000f870700050601fd0100050601f7020100000eef02690805020e0405291b021b18090305030201010114050eed020300000ee302200301180833030502030e2415020e05023800450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1409,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 246 0xedd0200055601d1023d0103371415050101181110020204010601121500053601cd02060101010101141b12076012030231110401020114050ecb020300000eb90204021b1501930a09051809030803020e3100052801b30100050601ab0100052201a9020c12010b09051828040101011916010104050f0116000566010ea502000506019d010005060199010005060193020100000e870700050601ef0100050601e70100050601e30100053c01e1020c010903173116010c1e040c070303010101121500051c01c7020301030201010c1d070b0c591d0318170a0c020214050200000dc3020100000dc102012500430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1409,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block40 (.nil))
      35 235 0x10ad0200052701a902130401140611050211040313021b1612020202010101160510a702030000109d0201000010852800050601f10100051e01ed021e0230180b0204052c030201040507091200050193010fe70200051d01e30207290c02781203132a0701070c050fe11200052101db0100052101d10212081c1a0a050702110619150310080110050fcf020300000fbb1c00050601a701000506019b020100000f870700050601fd0100050601f7020100000eef021504060b3c131f160101060d02040e050eed020300000ee3021c0102015304020202150208110516011005023400450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block37 (.cons fangEightIntervalAt1381component_02Block39 (.nil)))
      14 924 0x10e90200055c01e102150601180e07031502140202011811040f090301140510df1a00053701db020202010101010129061762150219110401020d040404160502000010d30203110a1106011277062f040f06020e0510d10203000010c50201000010b50215080403070f14062904032808160201100510b3020355000601011206e20101070081000b8f29ef09861f83a3ded2eb12cee29f988d08bb89dfd0e3069aa0dfddaf02e9839ff0a101d8cedff6c771bbc4c49933c9cdd9971ef8fbb5c10aa8a991eb08d0a097ad08baa7adc102f08add8f02e8e2b9eb01dceceb8964b1bca749cef98321bb948d1489f2bb0ac291a504e3f0cb02ef90ad7ab08f77f8eb64a8ad21b88f218e81148889098fa706d88303858d01e9bb76d737cb20af230b8f019f001a01d501e701010000090e2907012d0101012e01010906040615000903bf01df02000b9329f309861f8eb8cf95ff12d5bbc98d9908be8fb8c097069cbec384b302ea8592eadd01d99cd88ceb71e4ae92f533dc94fcfb1f848ccafd0aac8498ff08d3adbfb908bdace2fd02f18f959302e9e4a0ff01ddbca6a564d5cbcb49e9b7b721c7999914918f8f0ac5f5d104e5ccdf02f094b97adc9378a3ff64ccb921c493218e81148fa50992cb06dab703869901ea8f76d737df20af230b93019d001a01ea01de010200000201011504130413031a1925060213000601ea0101010301010102180e010606155a1b4209011213000a0396010b9529f509861f948387b7c912d8e89e87df08bfd2a4f7f1069dcdb4d7f502eac68ca7fb01d9c3d497fd71f8e2faa333e5b8ceed1f89d595db0aadf1dcc908d4f493bf08beefbddb02f1d1b19502eaa594c901dde483f364e7d39d49f6d6d121cd9bdf1494ddb90ac7e7e704e6bae902f0d6bf7af29578b9c964debf21ca95218e811492f309949d06dbd10386df01eab976d737e920af230b95019a001a01d501d9010100003018150318080409032d0302120103011016000701c20110d102000b9929f909861f9f97f7fadd12dfc1c7fceb08c2d7fde7a5069feb97fef902ebc7ffa2b701da91ccaea172a1ccc8ff33f7fff2d11f94e6ab970ab1cce3dd08d881bbcb08c1f4f39702f2d5e99902eba6fbdd01deb3bf8f658be2c14a91958521d9a0eb149bfa8d0acbcc9304e896fd02f1dacb7b9e9978e4dd6582cb21d699218e81149a8f0997c106de850387eb01eb8d798b37fd20af230b990b810ae50983038101e701a5694d372321150f0b070503011310d0010201bb00110101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block43 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1381component_02Block27 hcut01) (.cons fangEightIntervalAt1381component_02Block26 (.cons fangEightIntervalAt1381component_02Block25 (.cons fangEightIntervalAt1381component_02Block32 (.cons fangEightIntervalAt1381component_02Block31 (.cons fangEightIntervalAt1381component_02Block34 (.nil)))))))
      13 125 0x10c10234150201161502250701080f01030301101400174701134b01c102020201020102020101010101090f425c0602010112321c1501031a0510bf0203000010bd02012800092001a70100183c0110b30201000010ab021801010401012d031848020902030104010101011405020000109f02012600170101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2528 0xcc12b97098614e5e5f7c18509b9f493b4eb06f7a1fd95d70393a6dbe6f901f1fdd0d7af7ee0a495b139ced6a0ff22c8e6fa990bc2f7d3b309d1c7fea509c1d8b8ef039b97ffb70395f2e8a501f6db99a17092978f56000501b201b0dd8503000901b201abc49303000501b20188dab770eec325cfc120eff716c9a70aa1a906c9cb03b5e318000601b201c520e5210cc106001a01b201c3010006049901c72b9d098614efe2e690a309beb8c5d8ed06facbccdae10394e8979dcf01f2f1dadec97f9d8afad739eaa7f1f922d9b1c4af0bc8bb96e509d697dd8309c6a0c989039cdd9f810397b5c38301f7d1c5e770c7fce954000501b501c2d4a303000a01b5018c8502000601b5019c8171a4d525e1c720eff716d4910aa69f11000501b501b501000601b501e320e5210cc706001a01b501bb010100000eb902000cc92b9f098614f38cb5d5ad09bffa818fc306fbd9bcc78f0395a8d5dac101f398b3b6a77fb1ad9cb939f3c38cf722def587e10bcaa782cb09d7dcfccd09c7e3a3e7039d9efeef0397f6b6cd01f7f8ffa970d9f4875e000501b201c8d1ad03000901b201aef9ab03000601b201b1ef71b6db25e7c920eff716d7df0aa7f106c9cb03b7fb17000501b2013eed20e5210cc907001a01b201b8010005128c010ccd2ba3098614f9dfd4dfc109c2fcf7fcef06fdf59c9feb0396a9d2d4a501f3e5e4e5e37fd9f1dffd3a85f9c2f322e9fc8ec50bcdfeda9709dae7bbe109cae8d9a3039ea2becb0398f89de101f8c7f2ad70fde2c355000501b301d4cbc103000901b301b0d3f703000501b30189ddcb71dae725f3cd20eff716defb0aab9506c9cb03b98718000601b3018120e5210ccd06001a01b301b301000601b301d32ba909861583dcc3aedf09c7c1aaa0f107819eebe4f50397eb8e8afb01f4d9eeecfd018096d8c5a33aa1cb93ed22fac6d8db0bd3c29dc909dfb79abf09cfb0e9bd039fe7de95039abaf8bf01f9be9ef371b3c89d55000501b301e6c2df03000901b301b39be903000601b3019f957290f92685d320eff716e9e50ab08b06c9cb03bad917000601b3019f20e5210cd306001a01b301ab01000601b301d52bab098615878692f3e909c982e5d7c70782acdbd1a30398abccc7ed01f580c7c4db0180aafae7853aaae6aeeb23808a9c8d0bd5ae89af09e0fcba8909d0f3c49b03a0a9be83039afbec8901f9e5d8b571c5bfbb55000501ad01ecbfe903000901ad01b4898f03000601ad01b58375f5f3268bd520eff716edb30ab1dd06c9cb03bb9f17000601ad01a920e5210cd506001a01ad01a901000601ad01db2bb1098609cdc797fbc90785d6ab96ad0399ed87fec301f5f4d1cbf50180e7e1ccab3ac6b7ffe52390d4e6a30bdaf1cce109e5cc98e709d5bbd4b503a1eeddcd039cbec6e701fadc84fb71fba59546f7f69725feb78757000901ad01b6d18103000501ad018af6cd75f5f3269ddb20eff716f89d0ab6d306c9cb03bcf118000601ad01c720e5200cdb06001a01ad01a10100050695010ce52bbb098609d58ec18cf7078b9bdab493039cafc0aefd01f7b68d82cb0181cd8cf5953af4c086db23aca6b79d0be48ce7df09eda6b6d909dd899a8b03a4b7bcf3039f8388d901fca1a4c572d4f9ab50000501dd019ca8b903000901dd01baf3bf03000501dd018be3f375f5f326bbe520eff7178aa30abeed06c9cb03bfcf18000501dd013ff920e5200ce507001901dd010e9501010000040128082b010101010118050e050c0903011200000001020111020630710601160218130402102d000a0391010cf92bcf098609e49d93afd30796a6b8efdf03a1b4b18ff101fab983eff7018397e3c6e93bd0d094c723e3c9d9910bf6c39ddb09fcdaf2bd09eca4a5b703a9c8fbbf03a48c8cbd01ffabe3d97488a1d750000501ae01d88b9d03000901ae01c3b8bb03000501ae018dbebf75f5f326f7f920eff717aeaf0acfa106c9cb03c58b18000601ae01dd20e5200cf906001a01ae01fd0101030007089b01f702000cff2bd509860799d088b4e903a2f5ecc6c701fbad8df7910183d4caac8f3beca1e5c123f494a3a70bfc86e18d0a81aad19b09f0ecb5d103ab8e9b8903a5cee79b0280a2909f74be87b14d000501dd01ea82bb03000901dd01c680ad03000601dd01808975f5f32789ff20eff717b9990ad49706c9cb03c6dd17000501dd0140fb20e51f0cff07001a01dd01f601020000080f021207182604040101181601010207060301020416000000050402010201010102301761162901140b021232000a07e0010d832bd90986079bebe88dc503a3f6e9c0ab01fbfabfa6cd0183fd8eefd33bfed89bbd23ff9baa8b0bffdeb8d90a84b590af09f3f1eb8d03ac91dae503a6d0ceaf0280f183a374e1f5ed4a000501a701f5fccf03000901a701c7daf903000601a701abe575f5f327968320eff717c0b50ad7bb06c9cb03c7e917000601a7018f20e51f0d8306001a01a701f101000601a701852bdb0986079cf9d7f9f303a4b7a7fd9d01fca197feab018491b191b53c87f3b6bb2484deedbd0c81caa4bf0a85faaff909f5b4c5eb03acd3bad303a791c1f9028198bce574f3ed8b46f7f69726fbf9d951000901a101c8c89f03000501a1018ec1d375f5f3279c8520eff717c4830f000701a101c8af02000501a101419920e51f0d8507001a01a101ef01010000000d9d2bf3098603aabd95d7f501fff1c09b93018684cca6cd3cf6b9faa324c78996950c97d8b2870a98b9aaf10a87d586d303b2e8b8fb03ad9cacf10284f1eefd76cb83f34a000501a401c3d6d103000901a401d2e7e703000601a401c7fb77acd727e49d20eff717efab0e000701a401cef702000601a4019120e51e0d9d06001a01a401d5010100000dd102000da12bf7098603abbe92d1d90280bef1cacf0186ad90ea913d88f0b09f24d2909cf90c9bb089d30a9bc3ea850a8adabc8f03b3ebf8d703ae9e94850285c0e28176eef2af4d000501a401cfd0e503000901a401d4c2b303000501a40190f3d777d0e327f0a120eff717f6c70f000801a4018301000601a401a520e51e0da106001a01a401d0010200000dcf02000da32bf9098603abfed18ecb0280e5caa2ad0186c1b38bf33d928bcb9d24d7d3e0ab0c9d9bf5b90a9d8989cf0a8c9d96ed03b4add8c503aedf87cf0285e89bc37780e9cd4d000501a201d5cdef03000901a201d5afd903000601a20189c577e2e927f6a320eff717fa950e000701a201d0c902000601a201af20e51e0da306001a01a201ce01020000010700810dc502000dad2c8309860282a785d9830187a6deb4dd3dc093d29324f3a5b1a50ca6b790b70aa4e3a7c10a93eadcc303b6f6b7eb03b1a3c9c10287adbb8d77dabde346f7f69727f3bfa113acabef0a9190f105d9d29702e1e1d90191f6eb78bd872894ad20eff7188c9b0df49906c9cb03d3a701e5c3789d42e120e51d0dad0af70ae50983038101e701a5694d372321150f0b07050301130dc4010201a500370101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block44 (.nil))
      25 2126 0x1b192c06090604020211170902170e000000101d030c1908750219150f0308022000080c9101010700810000000be72abd098620daf8a4afc513d094fc9cc308f5f2a198cd06c5b1d489c102fcd0e0b2ef01e4b0b9eba977d09ea5f736b08de2d920d088a1cf0af082e0c5098c9bf1a308fd9ec5e9038489a5e102ff8a97a301e8ebfd875e000501bf014dced4ad23a3e0c31595b9f50b8b9eab10000501bf018388a3018182e17faea36ac2b523c0e720eff715a6f109d7bf06c9cb039d951f000601c0018320e5230be706001a01c001cd01000502fd01b902000bf32ac9098620fc98bfe2a913e48ed9baff08fefb85e0d106cc84f393d502ffd3d7a09b01e698cdf9dd78c9ebf0c336e7b184cd20f19db5fb0afb89e7a90995bbaedf0986aee69d038793e4f503828fccdf01ead8d6935a000601bd019dc7b123c7ceff15aafc990b96c1870f000501bd018691df018285f50180afdf6baed923e4f320eff715bcc509e1ab06c9cb03a0b920000601bd01bf20e5230bf306001a01bd01b801000505dc010bfb2ad109862192adfcd9c113f1b597cfa7098580f3bba906d0bcb2c58d0381d5d193e301e7b3b0d8d5799af4f7cb378c9df0c52187abc3c30b82b996c1099bd0ad87098cb9d19503899ae4ad0384939b8701ebf6bc9b019880fd9f4ed2948923dfc3a715b9a8b10b9e82ef06b9b9a5038898870182ddad018186876bf6f123fcfb20eff715cafd09e7f306c9cb03a2d10191000501b5013be720e5230bfb07001a01b501ab010100000f9902000c872add09861485aef4ede3098e89d883ad06d78fd1cfa10384d8c8818f01e99bc4e7897a94c2c29737c3c192b921a8c0d7ef0b8dc09da509a4efeac30995c9f1c9038ca5a3c1038798d0c301ede395a76c8a95a95e000501b50183b1e303000901b50192e2c503000501b50183e0c16ce39524a18720eff715e0d109f1df06c9cb03a5f518000601b501a320e5210c8706001a01b5019801000501b5018f02000c8d2ae30986148fabe3bd810992ce8aa7af06dab9a194ab03869a83b7e501ea8fceeea37ad1a9a7bd37df92e3b321b98ba2850b9383e0d709a9bfc9a1099a9281e3038deac38b0388dbaba101eed9c1ed6cbffb8358000501b50195a98103000901b50195aab703000601b501a28b6d99a724b38d20eff715ebbb09f6d506c9cb03a7c717000601b501c120e5210c8d06001a01b5018e010200000f8902000c912ae709861495ff82c7950995d18194db06dcd580ed8703879b80b1c901eadd809ddf7af9edeb8137f1c999af21c492a8e90b96dbb8a309acca88b5099d97b79f038eee82e70389dd92b501efa8b4f16ce3e9bf5e000501b201a1a39503000901b20197858303000501b20184cde76dbdb324bf9120eff715f2d709f9f906c9cb03a8d318000601b201d520e5210c9106001901b2010f8802000509ad010c972aed0986149ffbf196b3099a95b3b8dd06dffed0b2910388dcbbe89f01ebd18aa4f97bb6d4d0a7388d9aeaa921d4dcf2ff0b9c9efbd509b199e79309a1dfc7b90390b3a2b1038b9fed9301f09ee1b76d99cf9955000501db01b39ab303000901db0199ccf503000601db018fb16df3c524d19720eff715fdc109feef06c9cb03aaa517000501db013cf320e5210c9707001a01db01ff010100000b040431182e15050c02010405010e0000000104050f2112019618100602010c25000b01da019f2af5098614ada2afaadb09a09ba193b506e4b68fe3c9038adeb5dbe701ecebed83f17c87ddd7af38b287d6a121eaeb80c70ba3ceaaed09b7aee5bb09a7eab2b10392baa1e9038da3bbbb01f1bcc7bf6de1ac9154000501da01cb8edb03000901da019d828d03000501da0185e6e96ebbdd24e99f20eff7168bf90a85b706c9cb03acbd18000601da019b20e5210c9f06001a01da01f301010000121a12170204072c020f05010c000000141a011f0d06100304010f1c140a0e24000b01dc01a32af9098614b3f5ceb4ef09a39e9880e106e6d1efbca5038bdfb2d5cb01edb99eb3ad7cb0a29af338c4be8c9d21f5f287ab0ba7a682b909bab9a4cf09aaefe7ed0393bde1c5038ea5a2cf01f28bbac36e859acd54000501dc01d788ef03000901dc019edcd903000601dc0192c56edfe924f5a320eff71693950a88db06c9cb03adc917000601dc01af20e5210ca306001a01dc01ed01010000182106020101021b0f061003010103020101120000000f0c230404171d04060d0a26000a04a3010cab2b81098614c19c8cc99709a9a485dbb906eb89aeeddd038de1acc99301eed48192a57d81aba1fb38e9aaf895228c8094f30baed5b1d109c0cea2f709b0fad2e50395c4e0fd0390a8f0f701f3a9a0cb6eccf7c555000501b501eefd9703000901b501a291f103000501b50186e9fd6fa881258dab20eff716a1cd0a8fa306c9cb03afe118000601b501d720e5210cab06001a01b501e1010100000edd02000caf2b85098614c7efabd3ab09aca6fcc8e506eda58ec6b9038ee2a9c2f701efa1b2c1e17da9efe5bf38fbe1ae912297879bd70bb2ad899d09c3d8e28b09b48088a10396c8a0d90391aad88b01f3f893cf6ef0e68146f7f69724faf7ab66000901b501a3ecbd03000501b5018795d96fcc8d2599af20eff716a8e90a92c706c9cb03b0ed18000501b5013deb20e5210caf07001a01b501dc010200000ec902000cbd2b93098614df92d8b6f109b6f19cc7bf06f5869dbcfb0392a5deed9501f1b09fa7f37eb7dfd1ed39bc9feb8322bddff3b50bbf9ffbe709cebdbf9109bed383b3039a94bfdb0394f1819101f68ca69d6feea8d346f7f69725a4e2f113acabef0a9190f105a9e9c702e1e1d90188aedb70cab725c3bd20eff716c28b0a9e8506c9cb03b4d701e5c3789d3eb120e5210cbd0af70ae50983038101e701a5694d372321150f0b07050301130ec8010201b800310101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block45 (.nil))
      26 2336 0x27170f0604750219260801020c0d000b10f6019929ef09861f82e6f2a5bb12cebdde96bd08baf993c4b3069a94ca87bf02e8fddbec9101d8cbb78dd771b9e6818933c8e8c6a71ef8beddb10aa894f4bb08d08fa1dd08c1f4f39702f0858b9f02eba6fbdd01dce9b9f964aff7b749cde8d321bad2bd1489cb8b0ac1fcd504e3e79b02ef8add7aae9f78e4dd6582cb21d69920eff7149a8f0997c106de850387eb01eb8d789d37fd20e5230b990199001a01bd01e70101000010db02000b9f29f509861f93b6fffeed12d8bacce5db08bfbdc5e8b5069dbe99ccc902eabf97a2e701d9bfc194f171f6cce6af33e4ba97a11f8989a7c70aadd8b7ed08d4df80bb08c6bd83b102f1caaae902ece9d6bb01dddfe6bf64e5dd9149f5a29521ccc9db1494ac9d0ac7ce8304e6af8d02f0cfbb7aefe979a5bb65b8dd21e89f20eff714a4f9099cb706e1d30389bd01ec8b789d389b20e5230b9f01a3001a01ba01da01000604d201a729fd09861fa9ccbcf68512e5e18afa8308c5c3b3c38d06a1f5d8fe8102ecc19196af01dadaa3f3e972c7d5edb73489a783991f9f97b58f0ab587e78508daf3fee308ccc7eea902f3d1aaa102eeeda4e301defdccc765adba894aa9eeed21e4be8314a2d8b50acf8feb6a000501da01f2d5e37bc7a179fbe36680f52280a720eff714b3b109a2ff06e6bb038bd501edb3789d38c320e5230ba72a001a01da01c90100050e8001040102020e2101181805131601010b0604030114140008068801c102000bab2a8109861fb4d79bb1d112ecb4aa849708c8c6aab0b906a491b8d6dd02edc28e909301dba7d5a3a572f09ab0fb349bddb9951faa9ebbf30ab8dfbed108ddfebdf708cfcda3e502f4d4e9fd02efef8bf701dfccbfcb5a000601be01c4959921f0b89714a9eec10ad2f0df0f000501be01f3d8f77bf2fd7aa6f766a581228cab20eff714bacd09a6a306e8ef038ce101ee87789d38d720e5230bab2a001a01be01c0010005068801bd02000bad2a8309861fba9ccacfb712efddf9c9a108ca87e5e78f06a59fa8c38b02ee82cccd8501dbceadfb837384bcd2dd34a4f8d4931fafe1ffa50abacbaab708dfc3ddc108d18ffec302f596c9eb02f0afffc101dff3f98d5a000601bb01d1a8af21f6b5a114adb9c70ad4e1990f000501bb01f49ac17c88eb7abcc166b7872292ad20eff714be9b09a7f506ea89038da701eeb1789d38e120e5230bad2a001a01bb01bc01000607c601b32a8909861fcaecd8a8e912f9dae898bf08cecc988b9106a8c8f8889502efc48883db01dcc2b8829d73c1a3b88334c0caa58d1fc0acc9bb0ac08eede908e493bc9f08d5d88edd02f6dbe9b502f1f2da9f01e0eaa5d356000501bb014af8e1f12288acbf14b89ad90adab2c710000501bb01f5df9f7ccab57afd9f66ed9922a4b320eff714c98509aceb06edd7038ef901efaf789d38ff20e5230bb32a001a01bb01af01010000000bbf2a9509861fec8cf3dbcd138dd4c5b6fb08d7d4fcd39506af9c9792a902f2c6fef18701deaacc90d174baf182cf34f7edc7811fe1c1dde70acb95f4cd08edb2f9db08dee8af9102f9e6a8c902f4f88fdb01e2d6fedf5d000501d4014bc7d4f522ac9afb14cddcfd0ae5d5a310000501d401f8e8db7dcdc97bfedb67d9bd22c8bf20eff714ded909b6d706f4f303929d01f1ab789d39bb20e5230bbf2a001a01d4019701010000170402160313051318021b2d0301130008069f01108502000bc92a9f09862087e7dff0cb139ea4d390ad08df9ca5e4c306b4e1c6b08f02f589b7a1c101dfec87c7a775a09cabb935a5f5cdf71ffd93aee10ad4b18fcb08f58d97cd08e6b5f4e702fcaf87ef02f7bcd1cd01e49c9ea95b000601be0189b4e322ca8cad14dfd49b0aef87c50f000601be01b0cd7ebaef7ceacd68b3db22e6c920eff714f0df0df49906faf50394fb01f2fd789d39ed20e5230bc929001a01be018401020000108102000bcb2aa10986208dad8f8eb113a1cea2d5b708e0dde19b9906b5efb69cbd02f5c9f5deb301e092e09f8575b4becd9b35af90e8f52082d6f2930ad69cfbb108f6d2b79708e7f8cfc502fcf0e7dd02f7fdc59701e4c3d7eb60000601be0196c7f922d089b714e39fa10af0f7ff0f000501be01fbf2977ed0dd7d809768c5e122eccb20eff714f4ad0df49906fc8f0395c101f3a7789d39f720e5230bcb2a001901be011080010200000ff902000bcf2aa509862098b7edc9fd13a8a1c1dfcb08e3e0d888c506b88b95f59902f6caf2d89701e0e091cec175dd8390df35c1c79ef1208dddf8f70ad9f4d2fd08f9dcf6ab08eafe858102fdf4a7b902f8ffacab01e592caef61000601bb01b0eea522dc83cb14eab5ad0af4d8f30f000501bb01fcf5ab7efcb97dabab68e9ed22f8cf20eff714fbc90df49906fec30396cd01f3fb789d3a8b20e5230bcf2a001a01bb01f801000504e0010bd12aa70986209dfd9ce7e313abcb91a4d508e5a293bf9b06b99985e1c702f78bb1958901e186eaa69f75f1a5b2c135cae2b9ef2093a1bca90adbe0bee308fba295f508ecc0dfdf02feb687a702f9c09ff501e5ba84b157000601e701be81bb22e280d514ee80b30af6c9ad0f000501e701fdb6f57f92a77dc0f568fbf322fed120eff714ff970df49906ffdd03979301f4a5789d3a9520e5230bd12a001a01e701f501010000110601182c02100104042e01010d010c100000001a05150701180f1e0201300c04090e28000a0380010bd52aab098620a987fba3af13b29eb0aee908e8a58aacc706bbb4e5baa302f88cae8eed01e1d49bd5db7699e9f68535dd98efeb209ea8c38d0adfb896af08feacd58908efc6959b02ffb9c78302fac2878901e688f7b557000601be01d8a7e722edfae914f596bf0afaaaa10f000501be01feba897fbe837dec89699fff238ad520eff71586b309c8dd06c9cb03989f1e000601be01a920e5230bd506001a01be01ed010100000fe302000bdb2ab1098620b9d888fce113bc9b9efe8708ece9bcd0c906bedeb4ffad02f9cde9c5c301e2c8a5dcf576d6d0dbab35f8eac0e520aef38da30ae4fbd9e10982fcb3e708f48ea5b50380fee6cd02fc84e1e701e6ffa3fb019880fd9f4cffe1a922fff28714fff7d10afffbcf06b9b9a502fffee77fffcd7eace769d691239cdb20eff715919d09cdd306c9cb0399f101e5c3789d3ac720e5230bdb0af70ae50983038101e701a5694d372321150f0b07050301130fe2010201c100310101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 166 0xee30203041b0e04062408020101240b0e0402020412050200000edd1c00050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601ad0100050601ab0100050601a3020100000e970700051a01ff021901120611062e033213030d00071a01f70100051a01f302030f1114140415072b0e0b010c050200000df11500050601d70100050601d30100050601d1020100000dc502010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,2,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block47 (.nil))
      35 213 0x10bf0200050601b3010005060199020100001087020f120402170118130201012b0609030203050102140510850203000010832600050601fb0100050601f70100052201ef0204010101181815140501011602040d04030d0b1500072201e50100052201cf02421e0e040204290718040e060d0502010101010114050200000fbb1d00050601ad01000506019b01000506019101000506018b020100000f81020100000ef50213040122020d5e020d0901020c050200000eef0202021d2c090801040118190d040502011005023500450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1399,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xee30213060501010c0c0a261502170218090a020412050200000edf1c00050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601ad0100050601ab0100050601a3020100000e970700052401ff0216030a0e2c04120101010101191701030c0202020301161900052201f70100052201f3020203010118182905010c08051105010a0706010214050200000df11d00050601d70100050601d30100050601d1020100000dc502010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1399,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block49 (.nil))
      35 207 0x10bf0200050601b30100050601990201000010870207450d090201022c010216040c0510850203000010831e00050601fb0100050601f70100051c01ef021a1d1602070a02023309010803040e1100052401e50100052401cf021801010a0c1703180d0404010119150c02020405020116050200000fbb1f00050601ad01000506019b01000506019101000506018b020100000f81020100000ef5021f011804121a110618140b030f010e050200000eef020c2c4003010101012e01010a0106030203011205023900450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_02Block46 (.cons fangEightIntervalAt1381component_02Block48 (.nil)))
      18 858 0x11a30201000011810800050601f90100053301f302011304101c621903161d15010c0502000010eb021a082c150602120718180c0902020e0510e90203000010dd2e00050601cb0201000010c3021e03030e0a182d1b0e0406020a05010102020101140510c1020322000e01011206ae0111a102000b8129d709861ec0a6bbbff312a6caa3d9c508a8e7cab4ab068cee8bf39702e2f7ee91b901d4fb8ef0ef6fc6caebf132daa282bf1eb694b4d90a9286e6f308bdd0a6e508afd4b2af02e9f08cf702e59c90e501d99087e162d8e0cf48b082cb20f2f5c513dec6c30aabb79d04d9c7d302e8f7e578a7f776e1e563aa83218e8120eff713eee70983e906cfcd0381a301e79576d7378520af230b81019e001901bd0111a00102000010ff02000b8f29e509861ee78c8690bd12bdedd0bd8b08b3b1eab3850694cf9ae9d902e6bba3bbd701d789fbd78170d4bad89f339ae0bfb11edced8cb70a9ef9d9bd08c8b583eb08baa7adc102edbcabf902e8e2b9eb01dba49aaf63d6a3a1498c88e5219ce18b13f7d3ed0ab8cab304dfc4dd02ecc2eb79c0f977f8eb64a8ad21b88f20eff7148889098fa706d88303858d01e9bb789d37cb20af230b8f01a4001a01ba01fe01020000000b9329e909861ef296e4cc8912c4c0efc79f08b6b4e1a0b10696eafac2b502e7bca0b5bb01d7d7ad86bd70fcff9be333ad96f5ad1ee7f4939b0aa2d1b18908cbbfc2ff08bdace2fd02eebfebd502e9e4a0ff01dbf38db363fa91dd49a6af9121a8db9f13fee9f90abcaba704e19fa902edc5ff79ecd578a3ff64ccb921c49320eff7148fa50992cb06dab703869901ea8f789d37df20af230b9301a0001a01ea01f501010000110914041602170115030b0d0e0a020c08010101140000002c04181503180e0a0f09151803010e2c000a01c1010b9529eb09861ef7dc93e9ef12c7eabf8ca908b7f69cd7870697f8eaaee302e7fcdef2ad01d7fe85de9b7191a1bdc533b6b290ab1eedb7d6cd0aa4bd9cef08cd84e2c908beefbddb02ef81cbc302eaa594c901dc9ac6f5648c88fb49b3c2a721aed8a91482b4ff0abe9be104e28ccf02ee87c97a82c378b9c964debf21ca9520eff71492f309949d06dbd10386df01eab9789d37e920e5230b950af70ae50983038101e701a5694d372321150f0b070503011310f1010101b700110101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_02Block52 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1381component_02Block43 hcut01) (.cons fangEightIntervalAt1381component_02Block42 (.cons fangEightIntervalAt1381component_02Block41 (.cons fangEightIntervalAt1381component_02Block51 (.cons fangEightIntervalAt1381component_02Block50 (.nil))))))
      20 245 0x11a30201000011810800050601f90100053501f302030711150216021603390c040c0f000501a901eb0205020202032f01130473031b0a0e1702100510e91600067201050601cb0100054b01c302140201012b05011811061911010401030b0301021600050101011a0510c1050024019d0110e90200055a01e1020402021b150271120b03220b02011009100510df1600053901dd020301010202011306100870120707121e09010e01140502000010d3021f2a0711070d04071416030201020f020204120510d10203000010c70201000010b50201220d011502140202191802080601040202120510b302035900210101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1381component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1381component_02Block52 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1381, 1, false)] 1441 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1381, 1, false)] 1383 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1381component_02_closed hcut01)
