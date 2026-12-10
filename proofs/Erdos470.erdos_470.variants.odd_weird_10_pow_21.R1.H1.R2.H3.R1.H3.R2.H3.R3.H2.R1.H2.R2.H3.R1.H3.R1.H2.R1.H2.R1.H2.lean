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
  private theorem fangEightIntervalAt1381component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 600 0x946010f0a05014702120102140f090601180f00074601d10100052801cb02040101012964010111090a05020000001200103101e3020100000cd50216011918180f020620050504031503011005021b0005038e010101000501010b01dc01af2cb9098603c289cce4ab028e85e1a2cd018db9eff3d340a5f8d7bd26c9fbce8b0cedfec4d90ae0cfe4af09b48088a103caeff6e50391aad88b0293a9c7a301ac8081975be397e129dbd0cf1983e3c90d8e95d707a681cd03c9d7af0198c7e50185b78b6fcc8d2599af258dab16a8e90a92c706bee103b0ed79000501d6013deb20af1f0caf07001a01d601e1010100000b170324130301011818090501040402100000000302040203020131233d230401010201022d02480e0b02011832000a02ca010cbd2cc709860290b7bad5f7018eda80a0e940eedd9ac726f5d1c3910cfcc5ebdb0aece694bd09bed383b303cef7b1bf0394f181910295e19dd901adc2dbf55ccb89f32a8aed9d19a08eab0d9d81b507aea2f703cdddbd0199f4bf0186ce9170cab725c3bd258dab16c28b0a9e8506bee103b4d7740006019d01b120af1e0cbd06001a019d01d3010100000ccf02000cc12ccb0986018f87e0addd4183c3899327828ed2a50d80da9bb70af0a3b4c109c1d8b8ef03d08be6eb0395f2e8a50296baa48d01adfaacd95ce8e1af2a98aca119a89ac70da1a09907b0d18303cef1c1019aa5eb0186f9a570eec325cfc1258dab16c9a70aa1a906bee103b5e301e2c976d73ec520af1d0cc10cab0ae50983038101e701a5694d372321150f0b07050301130cce010200000107008101a6000f0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 887 0xcef0200050601eb0100052201dd020a06020403092718130101330c0401010102030114050200000cd91d00050601d3020100000cd1020109000e01010b039501ef02000cab2cad098607d6d4ad9ac103bed4f1d1ef028bffdde4a9018cb0cfccf73fe7c78bd926a4c4a0cf0ce1c1b5c50ad69884a309b0fad2e503c7b2d6e10390a8f0f702919eb48701abc8b0b35b8a91ad29b393c318ebbef50d81b9ab07a3d3c103c69ba30197b3e101858bf76fa881258dab24f5a316a1cd0a8fa306bee103afe10183000601af01d720af200cab06001a01af01ee010200000ceb02000caf2cb1098607d992fe9ccd03bfe5dca4a3028cd6d0fc95018cde92848b3ffc9fbc8526b0f9a4830ce5d38c810ad9d383c709b48088a103c8c6abed0391aad88b0291f780db01ac8081975ba7d5c929c0c9e718f3c5f10d85d5af07a681cd03c7aec70197e4ed0185b78b6fcc8d2599af24f5a316a8e90a92c706bee103b0ed0189000501d6013deb20af200caf07001a01d601ea010200001b040203181719090501020202020d090313020e0d011600000004020305170113040c0b025417080d340b021232000a03f4010cbd2cbf0986028f86e48fcf018dfdbac59140c4d4e59f26dcb2eff90cf490fad30ae5e1c18509bed383b303cccb95d70394f181910294ad8d8101adc2dbf55c8f84ab29efc7e5198fdea30d94b7bd07aea2f703cbb285019990d70186ce9170cab725c3bd24f5a316c28b0a9e8506bee103b4d774000601a001b120af1e0cbd06001a01a001db01000601a001c12cc30986028fddd7a7bb018eaafcfca540d9ad95cb26e8e7f3ad0cf8a2d18f0ae99cc0a909c1d8b8ef03cddeeae30395f2e8a5029585d9d501adfaacd95cacc8c729fcfe891997e59f0d98d3c107b0d18303ccc5a90199c1e30186f9a570eec325cfc124f5a316c9a70aa1a906bee103b5e3730006019401c520af1e0cc106001a019401d701010000000cc72cc9098640f8b1de8d26fbb7b8bb0cfebd92e90aeeb4ff9f09c6a0c98903cfbcaab50397b5c38302968accd301aecde5ef5cd8eef12a918fbf19a3efd90d9efdc707b4969503cea29f019a8bb50187ba8371a4d525e1c724f5a316d4910aa69f06bee103b7b501e2c976d73ee320af1c0cc70ca30ae50983038101e701a5694d372321150f0b07050301130cd1010100000ccf020f0202201e120c020309010102040e050ccd020301b000190101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1189 0xca32ca1098607cf98ba949d03bba2b1dad30289fb849ce5018ba888a7bb3fa9bdfad525ffa596b30cd58cb2910acbe786b709aaefe7ed03c3f7d7bd038ea5a2cf028f94ce8b01aad98eeb5ab1c4d9298af0d718d3aa810cf4e59f079ef7a903c2e1b70196a0bd0184b5cf6edfe924f5a324e99f1693950a88db06bee103adc90181000601ac01af20af200ca306001a01ac01fb01000508f3010cab2ca9098607d4948cc09503bdc3a8cbdb028ba8b1fa9d018c82efc0833fd2e19d8d26988791bb0cddad85e90ad2dae49f09b0fad2e503c69ea1b50390a8f0f70290c5add301abc8b0b35aecb9f129a5d4bf18e3b2d90cfd9ac707a3d3c103c5879f019782b501858bf76fa881258dab24e99f16a1cd0a8fa306bee103afe10180000601af01d720af200cab06001a01af01f3010100000cef02000caf2cad098607d6d1f5d69103bed3e4849f028bff88e8f9018cb0a38ca73fe7b2eea926a4b88eff0ce1bdafd50ad694d39309b48088a103c7b1c6b10391aad88b02919dddb701ac8081975b89f4bd29b386b318ebb7850d81b59b07a681cd03c69a930197b3b10185b78b6fcc8d2599af24e99f16a8e90a92c706bee103b0ed0189000501a6013deb20af200caf07001a01a601ee01020000000cbd2cbb098603c2cdb48a8d028eaeb8ecbb018dcf97d7a540afd0cacb26cfe3c6ad0ceff6c28f0ae29f97a909bed383b303cbb587e30394f181910293d384d501adc2dbf55bf181c729e1f5891987c69f0d9092c107aea2f703ca9ca90198dee30186ce9170cab725c3bd24e99f16c28b0a9e8506bee103b4d70180000601da01b120af1f0cbd06001a01da01df0101000006030101191601016c180603010101090c1a010312041600000003020402030401170b0d010c0a01015d1b30080e020135000c01d401c12cbf0986028f858fdb97018dfccba3c940c4a29be726dc94c3f10cf486ebfb0ae5d9869d09c1d8b8ef03ccc8acdf0395f2e8a50294abb4b901adfaacd95c8ebc9329efa6fd198fcacb0d94ad9507b0d18303cbaf9d01998fdf0186f9a570eec325cfc124e99f16c9a70aa1a906bee103b5e373000601ce01c520af1e0cc106001a01ce01db0101000003020104050b0114286f04351401020210000000010301010102010201311304016a0108030d241305022f000c01d001c72cc50986018ec0d8d5ff40e39cd5d126eede80970cfa9faadd0aeaefeccb09c6a0c98903cea5a4990397b5c3830295affc8f01aecde5ef5cbad4852a83b1eb199bd18d0d9ad59307b4969503cd8bcb0199d9990187ba8371a4d525e1c724e99f16d4910aa69f67000501ca01b501000601ca01e320af1d0cc706001a01ca01d501010000120304010118033e010402031206090f1801120000001601020101010119130414150201020101190c180a031632000a019b010cc92cc7098640edc5be9f26f4f6bef90cfca7bfd30aeccce48509c7e3a3e703ceeef6d70397f6b6cd0295dc948101aee9cea15cc9b1ab2a8a8ae5199fd3a30d9ce2bd07b5ad9b03cdd5850199f1d70187cfcd71b6db25e7c924e99f16d7df0aa7f106bee103b7fb01e2c976d73eed20af1c0cc90c9f0ae50983038101e701a5694d372321150f0b07050301130cd301010191001b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block0 (.cons fangEightIntervalAt1381component_01Block1 (.nil)))
      16 299 0xcf10200050601eb0100052601dd02020318250b070a020202191302020108010703020101010118050200000cd92100050601d302010300061e011001010b1401d10100051401cd01000f14010101000501ab010101000a01d1010ccf02000cbd2ccb0986018f88a38ed54183e1b59b2782a0ecdd0d80e0a49f0af0a8be9909bed383b303d08dbfb30394f181910296bba68501adc2dbf55ce98cd72a98bff919a8a6af0da1a6b107aea2f703cef399019aa6b30186ce9170cab725c3bd2599af16c28b0a9e8506bee103b4d701e2c976d73eb120af1d0cbd0caf0ae50983038101e701a5694d372321150f0b07050301130cce010200000ccb020b1009073f0d020310150b010c050cc902070402010111200e091402060204070110050cc7020501c700190101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1559,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1395 0xc9f2c95098607c7defed2a903b7f0ffb1870287f6ffd0d1018a9fedc2cf3eebc9878125da929de70cc8dbb4cd0ac1b9b9db09a7eab2b103c0bde8c9038da3bbbb028d8bbedf01aaa1be8759d994f528e2dafb18bb9cfd0ce895a3079cc99d03bfa8db01958dc901848abb6ebbdd24e99f24d197168bf90a85b706bee103acbd0181000601c5019b20af200c9f06001a01c501890101000007040201090f17161604191818010e1400070ac2010d8502000ca32c99098607ca9b98908503b980dcb5eb0288cd9ded8d018acd83b9933f808d99fd25e6bb8fcb0ccce985990ac4f187ef09aaefe7ed03c1d0ada5038ea5a2cf028de3b4e301aad98eeb59f6bca128f0848f18c39c890cecad97079ef7a903c0baef0195bea50184b5cf6edfe924f5a324d1971693950a88db06bee103adc90184000601af01af20af200ca306001901af010d8402000505b101fd02000cab2ca1098607cf93cb8bbd03bba096bfb30289f9daa685018ba7afa69b3fa995bff525ff8cf3930cd584a6b10acbe0a49709b0fad2e503c3f5b6dd0390a8f0f7028f93a0eb01abc8b0b35ab18af9298ad6b718d39aa10cf4dcff07a3d3c103c2df9701969fdd01858bf76fa881258dab24d19716a1cd0a8fa306bee103afe10183000601ac01d720af200cab06001a01ac01fc01000507df010caf2ca5098607d1cfe4c99903bcaff3c497028acff8c2c1018bd4c59cdf3fbdd9d2f1268bb5e4f70cd991f6fd0acf97f2ab09b48088a103c587fbb90391aad88b028feb96ef01ac8081975aceb2a52997ffcb18db99ad0cf8f4f307a681cd03c3f1ab0196d0b90185b78b6fcc8d2599af24d19716a8e90a92c706bee103b0ed0180000501a9013deb20af200caf07001a01a901f7010100000ce902000cbd2cb3098603c0a6f994f5028cfde2a693018cf2d1fbcd4085c895a326b6c4f3950ce7c1d1870adb9ac3f109bed383b303c988ebfb0394f1819102929ef3fd01adc2dbf55bb4fbff29c6cfd118f796970d87c8c907aea2f703c7f0f10197fafb0186ce9170cab725c3bd24d19716c28b0a9e8506bee103b4d70183000601ad01b120af1f0cbd06001a01ad01e801020000010700810ce502000cc12cb7098603c1b6d699d9028dd480c2cf018d9fe7f291409a8ca89f26c2ede4f90cebcfa1d30aded2928509c1d8b8ef03ca9bb0d70395f2e8a50292f6ea8101adfaacd95bd2a3ab29d3f8e518ff95a30d8be0bd07b0d18303c983850198abd70186f9a570eec325cfc124d19716c9a70aa1a906bee103b5e30187000601a301c520af1f0cc106001a01a301e401000501a301df02000cc72cbd0986028ed5adeda9018de3c8e3f740b8f2c4d926d5ab8fcf0cf1e3dac50ae3e5c7a309c6a0c98903cbf797e10397b5c3830293fadb8701aecde5ef5bfe9ead29e7f6c3198b93f50d9284ab07b4969503cadea30198f4e10187ba8371a4d525e1c724d19716d4910aa69f71000501a301b501000601a301e320af1e0cc706001a01a301de01000501a301dd02000cc92cbf0986028f80bcfbc7018dfa93df9940c394ce9726dbbfc8c10cf3eac2eb0ae5c1aead09c7e3a3e703ccc0ba8f0397f6b6cd0294a6d68901aee9cea15c8cf28329eecb8d198f93bb0d9490a507b5ad9b03cba7ad01998d8f0187cfcd71b6db25e7c924d19716d7df0aa7f106bee103b7fb7700050197013eed20af1e0cc907001a019701dc010200000cd902000ccd2cc3098640d7d8e19326e7e8baa50cf7f893b70ae8f8fcc109cae8d9a303cdd2feeb0398f89de10294fecc8d01afa19f855caa99af29fbf4a1199792c70d98a89907b7dba703ccb9c10199bdeb0187fae171dae725f3cd24d19716defb0aab9506bee103b98701e2c976d73f8120af1c0ccd0c970ae50983038101e701a5694d372321150f0b07050301130cd80102019a00230101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block4 (.nil))
      20 81 0xd8b020100000d87020202190b060717010c0504021207300110050d85020300000cfd2300050601f90100050601e90100050601e50100050601df0100050601dd020100000cd902010900250101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1561,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block3 (.cons fangEightIntervalAt1381component_01Block2 (.nil)))
      19 202 0xd018601f101000d0186010809020202012f011814020101101504100901020301161700070182017302010101480d04041a0e080201090c030112130007018401150307110c0c2902010101012f010109070107011415001e0182010cfd0200050601f50100050601ef0100050601e1020100000cdd022103171101072b0202010c05071805100301121b00051c01d70212010206240d181302270302060a05010202020414050200000cd5020906020601150219151901011701180f02081205023300230101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 95 0xd9b02000506019101000506018d020100000d85021809010119290715030c1d0501130102030112050d83020300000cff2400050601f10100050601ed0100050601e50100050601e30100050601df020100000cd9020109002b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block7 (.nil))
      24 1565 0xc972c8709860a9bededa0fb07bf8ca5baa703b3f9f9e0a90285c995ecff018981e0e3e13ea3dac4cf25af838fc90cbaabdac30ab5b6e89509a1dfc7b903bcbcf887038b9fed93028ad7e1d101a9b29cbf58f2cb9b28b48af5189fa0930cd9c1cd0797ed8503bba9950193e3870183b4936df3c524d19724bf9115fdc109feef06bee103aaa50187000501af013cf320af210c9707001a01af0199010100000d9102000c9f2c8f098607c482a0f1af03b698a69ca10286f4fdaac70189dbe090993ecccecd9725c7c8e1c10cc2c2f5eb0abca2d3ad09a7eab2b103bee0f18f038da3bbbb028c86f78901aaa1be8759acfd8328ced08d18af96bb0ce1eda5079cc99d03bdccad0194c48f01848abb6ebbdd24e99f24bf91168bf90a85b706bee103acbd0189000601ac019b20af200c9f06001a01ac0190010006049201a32c93098607c6bd9eccf303b7a7bcba9d0287caf189ab018a88dfe6b53ee188d1bb25d3ebcabd0cc6cec3bf0abfd8c8f909aaefe7ed03bff2edd3038ea5a2cf028cdec1e501aad98eeb59ca95f728dbf2d918b791cf0ce68391079ef7a903beddf90194f4d30184b5cf6edfe924f5a324bf911693950a88db06bee103adc97f000601b301af20af200ca306001a01b3018b01000805b2010d8302000cab2c9b098607cbb39a83fb03b9c5e8f6950288f6d8c6f3018ae2df92ed3f89fcda8325ecb19cb50ccee5dee70ac6c4b49109b0fad2e503c296e6db0390a8f0f7028e8dd79d01abc8b0b35a84c7df28f6b7f118c787f70ceeaee907a3d3c103c181910195d5db01858bf76fa881258dab24bf9116a1cd0a8fa306bee103afe10184000601b301d720af200cab06001901b3010d82010204000703ff01ff02000caf2c9f098607cdee97dfbf03bad4ff94910289cccca5d7018b8fdee9893f9eb6dea725f8d485b10cd2f1acbb0ac9faa9dd09b48088a103c3a8e39f0391aad88b028ee5a1f901ac8081975aa1e0d32983dabd18cf838b0cf2c4d507a681cd03c292dd0196869f0185b78b6fcc8d2599af24bf9116a8e90a92c706bee103b0ed0183000501a6013deb20af200caf07001a01a601fe01020000000cbd2cad098603beca8cfd83028bf9a1b1b5018cad9dd6eb3fe681eda526a3cdf4e30ce199fca10ad5f785a709bed383b303c7a7d78d0394f18191029197e7bb01adc2dbf55b87f7e929b293c718eaf2910d81918f07aea2f703c690a70197b08d0186ce9170cab725c3bd24bf9116c28b0a9e8506bee103b4d70180000601a601b120af1f0cbd06001a01a601ef01010000000cc12cb1098603bfd9a39aff028ccf959099018cda9dad873ffabbf1c926aff0dddf0ce5a5c9f50ad9acfaf309c1d8b8ef03c8b9d3d10395f2e8a50291efb29701adfaacd95ba590dd29bfb69318f2eda50d85a6fb07b0d18303c7a1f30197e0d10186f9a570eec325cfc124bf9116c9a70aa1a906bee103b5e30180000601a701c520af1f0cc106001a01a701eb01010000010700810ce502000cc72cb70986028dd082deaf018d9ddceeb1409992f7ff26c2a4fb990cebb6feb30adebdeba509c6a0c98903ca94ceb70397b5c3830292f2e2a101aecde5ef5bd0f68b29d3aa8518fee6830d8bc7dd07b4969503c8fca50198a9b70187ba8371a4d525e1c724bf9116d4910aa69f7b000501a301b501000601a301e320af1e0cc706001a01a301e401000501a301e302000cc92cb90986028dfafccde1018db49cd9bf40a3affa9126c8b6afd70cedbce59d0ae098e68b09c7e3a3e703caddccd90397f6b6cd02939ec7cf01aee9cea15bdfc2c529d9fbab1982e3cd0d8dd2d307b5ad9b03c9c58b0198c1d90187cfcd71b6db25e7c924bf9116d7df0aa7f106bee103b7fb770005019d013eed20af1e0cc907001a019d01e2010005019d01df02000ccd2cbd0986018de19cafdb40b7e9feb526d4d998d30cf1c8b2f10ae3cedbd709cae8d9a303cbefc99d0398f89de10293f692ab01afa19f855bfcdbb929e79df7198adee10d91e8bf07b7dba703cad6d70198f29d0187fae171dae725f3cd24bf9116defb0aab9506bee103b98701e2c976d73f8120af1d0ccd0c910ae50983038101e701a5694d372321150f0b07050301130cde010200000cd902010109080d1f01010121030204020101030112050201b4002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block8 (.nil))
      24 114 0xd9b02000506019101000506018d020100000d85020414060141010301010116330c050d831800053101ff0100050601f10100050601ed0100052501e7020f0d01010110050418181503250414040402010114050ce5020300000ce52000050601e1020100000cd9020109002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1549,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 1798 0xc912bfd09860a93bc86c09907b8f8eb95bd03b1948295b30283f2b4c085018891a1cc9b3df0c9b9f52590ac89930cb08ed8b10aacf08297099d97b79f03b9d080dd0389dd92b50288fce6eb01a8dee3a958a9ccf92892f4b7188baca10ccf8aff0794a7f303b8bd970192e9dd0182f3b56dbdb324bf9124b38d15f2d709f9f906bee103a8d30187000601b501d520af210c9106001a01b501a501000502e7019f02000c972c8309860a98bed692cf07bcd08bfccb03b2ea9cdbc50284f2f7d0c30188d4caed9d3e8f96b1d325a2da9de50cb69e89f70ab1ff9a8109a1dfc7b903bbaab3ab038b9fed930289ffebcd01a9b29cbf58d5a3ef28a6e1e11897a1870cd5a9d90797ed8503ba97810193b2ab0183b4936df3c524d19724b38d15fdc109feef06bee103aaa50189000501b2013cf320af210c9707001a01b2019e01000602e1019f2c8b09860a9f97c0ab9707c1c4b7dbb303b587eae3dd02869ea6bbeb0189aeacc3f53eb7fcfbfb25bb97e3fd0cbeb2cbff0ab8e8e4b909a7eab2b103bdcdcc93038da3bbbb028baec7a501aaa1be87598fc2b728c19e9918a7928f0cddd2d1079cc99d03bcb9b90194939301848abb6ebbdd24e99f24b38d168bf90a85b706bee103acbd0185000601af019b20af210c9f06001a01af0195010100000d9102000ca32c8f098607c3fecdcae703b696d1e7e90286f3fdf1bf0189db9dafa13eccb0a18f25c7b6c7890cc2bced830abc9dc9d509aaefe7ed03bedf98c7038ea5a2cf028c85f59101aad98eeb59acd1db28cebcb518af8ad30ce1e78d079ef7a903bdcad50194c3c70184b5cf6edfe924f5a324b38d1693950a88db06bee103adc90189000601ac01af20af200ca306001a01ac019001020000000cab2c97098607c8f2f9a9cf03b8b49ff08102889facdce7018ab4ff85f93ef596ebb725dff48da10ccad1af8b0ac387948d09b0fad2e503c182b1af0390a8f0f7028db4d0e901abc8b0b359e6f0a328e8f8ed18befbdb0cea908507a3d3c103bfed8d0195a4af01858bf76fa881258dab24b38d16a1cd0a8fa306bee103afe10186000601e201d720af200cab06001a01e20187010100000101190c0c0c0c0e01020202010101151204050f040203011800000002010118101e130301010101173001011032000a089c010caf2c9b098607cbad8f998303b9c386f48d0288f58492bb018ae1eff1a53f89ca90cb25ec92f0ad0ccedbd08f0ac6bbf9a909b48088a103c293fde30391aad88b028e8bfed501ac8081975a83ffc728f6978918c6f49f0ceea4c107a681cd03c0fea90195d4e30185b78b6fcc8d2599af24b38d16a8e90a92c706bee103b0ed0180000501a6013deb20af200caf07001901a6010d8302000601a601bd2ca9098603bdb6efc2b7028ba0f68ea1018bfefae8ff3fd0fdd2d12696fecb970cdcffc3dd0ad2b4dbcb09bed383b303c691c9990394f181910290bddf8f01adc2dbf55ae9f58529a4c0eb18e2da8d0cfcec9307aea2f703c4facb0196fe990186ce9170cab725c3bd24b38d16c28b0a9e8506bee103b4d779000601a601b120af1f0cbd06001a01a601f301000601a601c12cad098603bec5d6c6c3028bf6cdc3f5018cabebd4ab3fe5b0f7e526a39daea30ce189e4e10ad5e9c0e709c1d8b8ef03c7a395cd0395f2e8a50291958cfb01adfaacd95b8784a929b1df8718ead2d10d8180cf07b0d18303c68be70197aecd0186f9a570eec325cfc124b38d16c9a70aa1a906bee103b5e379000601a601c520af1f0cc106001a01a601ef01000601a601c72cb3098603c09bf18cd5028cf790d4b3018cef94f5ad4083fdefc326b5cbc2f50ce79996a70adaf8d8d109c6a0c98903c8fdc89b0397b5c38302929891dd01aecde5ef5bb2db9f29c5ccb118f6c7b70d879fa907b4969503c7e5d10197f79b0187ba8371a4d525e1c724b38d16d4910aa69f73000501a001b501000601a001e320af1f0cc706001a01a001e901000601a001c92cb50986028da1fcaf9d018d85cdab83408e97c28d26bbdaf4bb0ce99ea6e90adcd38b9f09c7e3a3e703c9c6aeb50397f6b6cd0292c3e8d301aee9cea15bc1a2f129cc9bbf18fac3d90d89a9c707b5ad9b03c8ae9f01988fb50187cfcd71b6db25e7c924b38d16d7df0aa7f106bee103b7fb73000501a0013eed20af1e0cc907001a01a001e701010000000ccd2cb90986028df7d3e4f1018db2be96af40a2cae7a126c7f9d7c70ceda8c7ed0ae087f0bb09cae8d9a303cad7fae90398f89de102939b96bf01afa19f855bdeb29529d9b9db1982bc9d0d8dbe8307b7dba703c9bfbb0198bfe90187fae171dae725f3cd24b38d16defb0aab9506bee103b98701e2c976d73f8120af1e0ccd0c8d0ae50983038101e701a5694d372321150f0b07050301130ce3010100000cdd021002010e02012b02100201190303010110050cdb024c01010118190b0201010a16010801020201010214050400000107008101da002d0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block10 (.nil))
      27 123 0xda702000506019f010005060197010005060191010005060189020100000d850205011f060903176012040318121f0e050200000cf51d00050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd021701111f181301010101010c0c08100f020812050cdb02032000330101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block11 (.nil))
      27 121 0xda702000506019f010005060197010005060193010005060189020100000d85020c05040402011f29181829030201010110050200000cf51f00050601f10100050601eb0100050601e90100050601e50100050601df020100000cdd02071f0110290718100807060407010e050cdb02031c00330101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1543,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2186 0xc8d2bf309860a8b8d81e1bf07b2e7b4befb03aeaf80cb9502829c99f9f30187a187bfed3dbdc99d8324f1df91b50ca5f585e70aa4ac8591099a9281e303b6e481db0388dbaba10287a2b49d01a8a792c557e0e6df27f1e8f117f7bef70cc4d7e90791f9e703b5d2910191f0db0182c8a16d99a724b38d24a18715ebbb09f6d506bee103a7c70187000601cf01c120af210c8d06001a01cf01b1010100000403151b2704021802010f0404010b0805011218000711b0010dad02000c912bf709860a8eb7e2b9ab07b5a0aecc9703afbda0e8b90282f1c6f1ef0187cde28af13dd1f2b3bf24fdf7ebd90ca9fda3f30aa7df91e5099d97b79f03b7f585f70389dd92b50287f9b6e101a8dee3a957fde7cb27ff80c517ffb3c30cc8ea9d0794a7f303b6e2e50192a0f70182f3b56dbdb324bf9124a18715f2d709f9f906bee103a8d3018a000601b201d520af210c9106001a01b201ac01000602eb01972bfd09860a93b7f3bd8d07b8f5e5e08103b192d194af0283f1caa5e9018890e9fbb73df0b0959925909cf38f0cb089d1850aacebe4e309a1dfc7b903b9cecca1038b9fed930288fbfac701a9b29cbf58a9a8ed2892e483188ba2b50ccf85eb0797ed8503b8bbe30192e9a10183b4936df3c524d19724a18715fdc109feef06bee103aaa50185000501b9013cf320af210c9707001a01b901a501010000010700810d9d02000c9f2c8509860a9a8db4ece507bde7d9fab903b3af91cef702859ca495e10188ea9f91bf3e9982c29125a8cea7d70cb89a8d9d0ab3d1fe8b09a7eab2b103bbf0d4d9038da3bbbb028aa9ffcf01aaa1be8758e3aac528ad93ab189b8bcd0cd7aad3079cc99d03badd8b0193c9d901848abb6ebbdd24e99f24a187168bf90a85b706bee103acbd0193000601b2019b20af210c9f06001a01b2019c010006089101a32c8909860a9db895c4d107c0a0d487d503b4bdb1ec9b0285f1d18ddd018996f9dcc33eadabd8cd25b4e781fb0cbca2aba90ab7858adf09aaefe7ed03bd81d8f5038ea5a2cf028b81829301aad98eeb5980abb128baaaff18a380990cdbbd87079ef7a903bbeddf0193f9f50184b5cf6edfe924f5a324a1871693950a88db06bee103adc90185000601af01af20af210ca306001a01af0197010100000d8f02000cab2c91098607c592c8a28d03b6d9f2a6e302879caafdd50189f0aef2cb3ed5fe85c525cd98b6c30cc4b2e7c10abdeba48709b0fad2e503bfa3e1ad0390a8f0f7028caf879b01abc8b0b359baad8928d4daa718b2e9b10ce3e1ef07a3d3c103be8f870194daad01858bf76fa881258dab24a18716a1cd0a8fa306bee103afe10189000601af01d720af200cab06001a01af018e010200000d8b02000caf2c95098607c7cbc2afa903b7e892c4870287f1d7f5d1018a9d89bdcf3eeaa79c8125d9b190e70cc8bb85cd0ac19eb0db09b48088a103c0b4e5c90391aad88b028d8689df01ac80819759d7adf528e1f1fb18baddfd0ce7f4a307a681cd03bf9fdb01958ac90185b78b6fcc8d2599af24a18716a8e90a92c706bee103b0ed0189000501af013deb20af200caf07001901af010d8a02000501af01fb02000cbd2ca3098607d092edddcb03bbda83aac5028a9cb599c3018bb9c6c49d3fb1b7aad3268487cce50cd6d7eef70acd919d8109bed383b303c4b0b4ab0394f18191028fb6d2cd01adc2dbf55abcf0ef299084e118d6b6870cf6b4d907aea2f703c39a810196b3ab0186ce9170cab725c3bd24a18716c28b0a9e8506bee103b4d70183000601a901b120af200cbd06001a01a901fa01000501a901f702000cc12ca7098603bce8a3c7e9028af1e291bf018be6a18fa13fc5e0c18f2690a0a7890cdae08d830ad0c4a9d509c1d8b8ef03c5c1b8c70395f2e8a502908dd59101adfaacd95ad9f1db299d9cb518deaad30cfac78d07b0d18303c4aad50196e3c70186f9a570eec325cfc124a18716c9a70aa1a906bee103b5e37d000601a901c520af1f0cc106001a01a901f6010200000cf102000cc72cad098603bebdd3f3df028bf1e5c5b9018ca9a8ffe73fe49ea2e926a2c5aebf0ce0ecba950ad5d0fcd309c6a0c98903c79afef10397b5c38302919098f701aecde5ef5b85b2fd29b0fff318ea99c50d80e2db07b4969503c683d30197abf10187ba8371a4d525e1c724a18716d4910aa69f7d000501a601b501000601a601e320af1f0cc706001a01a601f001020000000cc92caf098603bf84e482b1028c9cbc81b7018cbfd6a5a93feeb2ee8726a8d1dbd10ce2f0c99b0ad7aac2fd09c7e3a3e703c7e3c0ff0397f6b6cd0291bbda9901aee9cea15b93f3b329b7cbdd18ee93eb0d82ebf507b5ad9b03c6cbfd0197c3ff0187cfcd71b6db25e7c924a18716d7df0aa7f106bee103b7fb0180000501a0013eed20af1f0cc907001a01a001ed01000601a001cd2cb30986028cf1e8f9b3018cecb0f0ad4082dc84c326b4eab5f50ce6f8e7a70adaddcfd109cae8d9a303c8f4c59b0398f89de1029292dcdd01afa19f855bb0f49f29c4e3b118f688b70d86fea907b7dba703c7dcd10197f49b0187fae171dae725f3cd24a18716defb0aab9506bee103b987730006019a018120af1e0ccd06001a019a01e9010006019a01d32cb90986018dafb8e0f340a199e69d26c78fbdab0ced8594b90adfeaa2cf09cfb0e9bd03cace8bc5039abaf8bf029395a0c301aff4d89b5bdcb5c129d8c6ef1981f7a90d8d99f707bba0b903c9b5cf0198bcc50188bbbf7290f92685d324a18716e9e50ab08b06bee103bad96d0006019a019f20af1d0cd306001a019a01e3010005019a010cd52cbb0986018dc5e686b540abaeb1bb26cd9beabd0cef89a3bf0ae1c3e8f909d0f3c49b03cb96cdd3039afbec890293c0e1e501b090c0cd5beaf5f729df92d91985f1cf0d8fa39107bcb7bf03c9fdf90198d4d30188d18972a2ff268bd524a18716edb30ab1dd06bee103bb9f01e2c976d73fa920af1d0cd50c870ae50983038101e701a5694d372321150f0b07050301130ce10101019700350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block13 (.nil))
      29 113 0xdb30200052301af02190201180e0a2702020201011801150f090412050dad020300000da71e000506019d01000506019901000506018f020100000d8b0700050601fb0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900370101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block14 (.nil))
      29 113 0xdb30200052301af020305021e122302041f15030d04030101010212050dad020300000da71e000506019d01000506019901000506018f020100000d8b0700050601fd0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900370101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1531,1,true⟩],1543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2541 0xdc902000c872be1098609fc8cced69907a7e78f83bd03a9aeefc7b301ff9c8fde850185d7efee9b3ce28ff7f524baeffb930c93cffeb10a95868c970995c9f1c903b1d7aedd038798d0c302849ae8eb01a7d3d9af56dea2f927b6beb717d3f2a10cb284ff078eb4d503b0c797019097dd018287c36ce39524a18723fcfb15e0d109f1df06bee103a5f5018a000601b501a320af210c8706001a01b501c801000504c801c102000c8d2be709860a8187e2bcd307abb8f2f0df03ab82cbbef102809b93d8f701869ab4fde93d80afadc724cd82e8910c99d6a2db0a9a8dd5bd099a9281e303b3af9cbf0388dbaba102859caad901a8a792c55789b8f327ca8e9d17dfd5ab0cb89ab50791f9e703b29ebd0190dfbf0182c8a16d99a724b38d23fcfb15ebbb09f6d506bee103a7c70189000601de01c120af210c8d06001a01de01c00102000006010116246f1104030c310404040e000000291f181202010101012d0208050705011028000a12f4010c912beb09860a84af9aabcf07adefb5b9cb03ac8fde8ec50280efebd5c30186c6e3889d3d94c4a6d324d98fb0e50c9ddabaf70a9dbdb181099d97b79f03b4bf90ab0389dd92b50285f2d6cd01a8dee3a957a69cef27d798e117e7c2870cbca8d90794a7f303b3ae8101918fab0182f3b56dbdb324bf9123fcfb15f2d709f9f906bee103a8d30186000601b501d520af210c9106001a01b501bb010100000db502000c972bf109860a89aaae928907b1c199a6ed03ade3ba86830281eeefd0b5018789a897eb3db2e3dca524eba29de30ca3e0dfa10aa2c4faa709a1dfc7b903b696fe8d038b9fed930286f498bb01a9b29cbf57d1b2e927eae8c717f3a5910cc2be8f0797ed8503b585a70191d78d0183b4936df3c524d19723fcfb15fdc109feef06bee103aaa5018f000501b5013cf320af210c9707001a01b501b401000501b501ab02000c9f2bf909860a8ff99df08107b6ae9eb8c503affddfa5ab0283989fc9cd0187e284acd33ddb8dcebd2583bbaf8b0cabe98fd90aa9a4b1af09a7eab2b103b8b6e5e5038da3bbbb0288a0f0a301aaa1be87588afae12884fdcf1882fec90ccadad7079cc99d03b7a4af0192b6e501848abb6ebbdd24e99f23fcfb168bf90a85b706bee103acbd0189000601b5019b20af210c9f06001a01b501aa01000502f801a702000ca32bfd09860a93a0d5defd07b8e4e181b103b18af1f4ff0283ecf7c69901888eb2b7873defa2c7c9258fc7f7df0cafeda7f50aacd48cf309aaefe7ed03b9c6d9d1038ea5a2cf0288f79c9701aad98eeb58a7dedd28928893188aeba50ccee8fb079ef7a903b8b3f30192e6d10184b5cf6edfe924f5a323fcfb1693950a88db06bee103adc90189000601c301af20af210ca306001a01c301a60102000031050e02030c0804260505010c1200070d8d010d9d02000cab2c85098607bdd1e6938903b3a59794a7028596a7bfb10188e78ecbef3e97ccb9e125a7e189870cb7f5d8ad0ab3b3c3fb09b0fad2e503bbe6c1a90390a8f0f7028aa3f3ff01abc8b0b358e1a6d528ac9d9b189ac4dd0cd785c307a3d3c103bad2fb0193c6a901858bf76fa881258dab23fcfb16a1cd0a8fa306bee103afe10184000601af01d720af200cab06001a01af019c01000501af019902000caf2c89098607c088a8dbf503b4b2a9e3fb0285eaffbbfd018993bcd6a33eabe1b2ed25b3edd1db0cbbf9f0c90ab6e39fbf09b48088a103bcf6b5950391aad88b028afa9ff301ac80819758fe8ad128b9a7df18a2b1b90cdb93e707a681cd03bbe2bf0193f6950185b78b6fcc8d2599af23fcfb16a8e90a92c706bee103b0ed0183000501af013deb20af200caf07001a01af0198010200000d8902000cbd2c97098607c8c791daef03b8a0aafae1028893b3b087018aaeddfad93ef2aadad725de99d0810cca88c5ab0ac2ca9fed09bed383b303c0ee8acf0394f18191028da8b9c901adc2dbf559e2e8c328e78ccd18bdedfb0ce9c5e507aea2f703bfd8ed01959dcf0186ce9170cab725c3bd23fcfb16c28b0a9e8506bee103b4d70189000601b301b120af200cbd06001a01b3018801020000010700810d8502000cc12c9b098607cafdd4a3db03b9adbdcab50288e88bacd3018adb8c858d3f86bfd3e325eaa698d50cce8cddc70ac5f9fbb109c1d8b8ef03c1fdfebb0395f2e8a5028dfee5bd01adfaacd959ffccbf28f4979118c5dad70cedd48907b0d18303c0e8b10195cdbb0186f9a570eec325cfc123fcfb16c9a70aa1a906bee103b5e3018d000601a601c520af200cc106001901a6010d8401020000000cc72ca1098603bb8199c1f30289e78fa7c5018b9dd194db3fa4df89b525fcb985d30cd49381f10acb81c4d709c6a0c98903c3d5ec9d0397b5c383028f80a7ab01aecde5ef5aaae2b92987e6f718d1bde10cf3e9bf07b4969503c2bfd70196959d0187ba8371a4d525e1c723fcfb16d4910aa69f7b000501a601b501000601a601e320af1f0cc706001a01a601fd01000601a601c92ca3098603bbc7e2e9dd028a91bba5eb018bb3e899f53faee9c5fb2682bfa9fd0cd6958dff0accd9b2b909c7e3a3e703c49de6930397f6b6cd028fabbda501aee9cea15ab994b7298eac9918d5b48f0cf5f0d107b5ad9b03c387b90196ad930187cfcd71b6db25e7c923fcfb16d7df0aa7f106bee103b7fb79000501a6013eed20af1f0cc907001a01a601fb01000601a601cd2ca7098603bcd4f5b9b1028ae693a2b7018be096a4a93fc2febf87268ecbf2d10cda99a69b0ad0898dfd09cae8d9a303c5add9ff0398f89de1029081e99901afa19f855ad5f8b3299bb6dd18dda0eb0cf9fef507b7dba703c496fd0196dcff0187fae171dae725f3cd23fcfb16defb0aab9506bee103b98779000601a0018120af1f0ccd06001a01a001f701000601a001d32cad0986028be5979da9018ca2dbb3f73fe19df4d926a0dedfcf0ce09fcac50ad590d7a309cfb0e9bd03c785c7e1039abaf8bf029183ab8701aff4d89b5b818ead29af86c318e983f50d8094ab07bba0b903c5eea30197a4e10188bbbf7290f92685d323fcfb16e9e50ab08b06bee103bad973000601a0019f20af1e0cd306001a01a001f101000601a001d52caf0986028c8fc39bcf018cb8f2b9913feba8b19f26a6e583f90ce2a1d6d30ad6e8c58509d0f3c49b03c7cdc1d7039afbec890291aec18101b090c0cd5b8fc0ab29b5cbe518ecfaa30d829bbd07bcb7bf03c6b6850197bcd70188d18972a2ff268bd523fcfb16edb30ab1dd06bee103bb9f730006019601a920af1e0cd506001a019601ef0100050196010cdb2cb50986018cfbb7c8df4089c7e6f126b8f7f0f70ce8a7fafd0adbf08eab09d5bbd4b503c9a5afb9039cbec6e70292b082ef01a6ace78352bfdafb29c99bcb16bff5f30be4c3ed05f8969d03839295019884b972d991269ddb23fcfb16f89d0df4990798ff03bcf101e2c976d73fc720af1c0cdb0bfb0ae50983038101e701a5694d372321150f0b07050301130ce901010193003b0101000100
      (by decide) ⟨771, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block16 (.nil))
      33 149 0xdc90200050601c30100052401bd0204010101110301031106011104035c19033d0404030116050200000db51f00050601ad0100050601a701000523019f02050302010d0c080906127e1918070505060212050d9d020300000d991e0005060189020100000d850700050601ff0100050601fd0100050601f90100050601f30100050601f1020100000ceb02010900410101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block17 (.nil))
      33 149 0xdc90200050601c30100052201bd02060b04020712261d0202011816010a040301060214050200000db71d00050601ad0100050601a701000525019f0203020402020101260a01175d1b3001110402010114050d9d020300000d9920000506018b020100000d850700050601ff0100050601fd0100050601f90100050601f30100050601f1020100000ceb020109003f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1523,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2738 0xde302000bfb2bcd098615d383c6c5e309ebc7b7abad079bd6c297a103a3ed92b98f01fbf4d7ef890183fa89ba973bfda79ab923feb18fef0bffbb85a50a8497c2c3098cb9d19503ac87ebc10384939b870280eb8da701a6ace78355ceaf8d26f589e317acd2d50c9dbdcb0787aab103aaf9c3018ea8c1018186876bf6f123fcfb23e4f315cafd09e7f306bee103a2d10190000501bf013be720af220bfb07001a01bf01e201000909fa01d302000c872bd9098615e8dfd0bb8f09f5b78da6c107a2f59ae98503a792af8ceb01fdf1b5ee8d0184febad8933cb9bdcafd24a2bec6cb0c8bbfc2990a8e9ff2ef0995c9f1c903afb5a6a5038798d0c30282ece3e301a7d3d9af56a4a1a1279c8f8f17c489890ca9e097078eb4d503aea5ef018fb7a5018287c36ce39524a18723e4f315e0d109f1df06bee103a5f5018f000601b201a320af220c8706001a01b201d20100060b9d018d2bdf098609faaef8a48b07a6c4c791f703a8e4fdb6d901feefe4edcf0185c0d3a7913cd7c8e39f24b4c5a1f90c91c1e0d30a93a48b85099a9281e303b18c83d70388dbaba10283edcf8101a8a792c556cf9aab27afd1e517cfe4a30caff1bd0791f9e703affc85018ffed70182c8a16d99a724b38d23e4f315ebbb09f6d506bee103a7c70185000601b501c120af210c8d06001a01b501cb010100000dc702000c912be3098609fdd494f7e707a8f9ba82c303a9f1b1d2cd01ffc48497fb0185ece3dbe53cebd09e8b24c0c9deed0c95c39fcf0a96d1c5e9099d97b79f03b29b97a30389dd92b50284c3c19501a8dee3a956ebeb8727bcd3c917d7cbdf0cb3fd810794a7f303b18ae90190aea30182f3b56dbdb324bf9123e4f315f2d709f9f906bee103a8d3018f000601b501d520af210c9106001a01b501c601000501b501bf02000c972be909860a82cbfff5b107acc8e6abb503abc3fffcbb0280c2b397bd0186aefcaae33d89dbb6ad24d2d0ba9b0c9bc5be890a9bd5ddff09a1dfc7b903b3f1f4d5038b9fed930285c4acb301a9b29cbf5796e49127d0969f17e3a6f90cba8ea70797ed8503b2e0ff0190f5d50183b4936df3c524d19723e4f315fdc109feef06bee103aaa50189000501b5013cf320af210c9707001a01b501be01000501b501b502000c9f2bf109860a8996b99ce907b1b2cc8ccd03addce8b4a30281eaf1ec950187879d948b3db1eaac8524ead9b4830ca3c8bc810aa2b0d3c709a7eab2b103b6909bed038da3bbbb0286f090db01aaa1be8757d085c927ea99e717f2f5f10cc2a5af079cc99d03b4fec70191d4ed01848abb6ebbdd24e99f23e4f3168bf90a85b706bee103acbd0189000601b5019b20af210c9f06001a01b501b401000501b501b102000ca32bf509860a8cbbd5f0c507b3e7befd9903aee99cd0970282bf9196c10187b3adc8df3dc5f1e6f124f6ddf0f70ca7c9fafd0aa5de8eab09aaefe7ed03b79fafb9038ea5a2cf0287c682ef01aad98eeb57ecd6a527f79bcb17faddad0cc6b0f3079ef7a903b68dab019284b90184b5cf6edfe924f5a323e4f31693950a88db06bee103adc90189000601b501af20af210ca306001a01b501b001000502e801a702000cab2bfd09860a93868f97fd07b8d1a4deb103b1828587ff0283e7cfeb9901888bceb2873dee80dcc9258ee6eadf0cafccf8f50aacb983f309b0fad2e503b9bdd6d10390a8f0f70288f1e79701abc8b0b358a5f7dd28919f93188aaca50ccec7fb07a3d3c103b8aaf30192e3d101858bf76fa881258dab23e4f316a1cd0a8fa306bee103afe10189000601b301d720af210cab06001a01b301a601000809df010da302000caf2c81098607bb8697cefd03b28eb9a3f30284bbef95c50188b7dee6db3e828897b5259aeba7d30cb3ceb7f10aafe6bed709b48088a103baccea9d0391aad88b0289c7d9ab01ac80819758c2c8b9289ea0f7189293e10cd2d3bf07a681cd03b9b9d70193939d0185b78b6fcc8d2599af23e4f316a8e90a92c706bee103b0ed0184000501af013deb20af200caf07001a01af01a2010200000d9302000cbd2c8f098607c3bfa9d98703b5f9f085c90286e2dce9df0189d2989f813ec8a2a5af25c4fafce90cc1d3d4a30abbc5ccb509bed383b303bec1eee70394f18191028bf4a8f101adc2dbf559a6e2fb28cbe79518adbdf30ce0fbed07aea2f703bdadb50194b9e70186ce9170cab725c3bd23e4f316c28b0a9e8506bee103b4d70189000601ac01b120af200cbd06001a01ac019201000509c7010cc12c93098607c5f49cc9d303b786a4a1bd0287b6fc948b0189fea8d3d53edca9e09b25d0ffb9dd0cc5d5939f0abef3879909c1d8b8ef03bfd182b30395f2e8a5028cca9b8501adfaacd959c3b3d728d8e8f918b5a5af0ce587b107b0d18303bebc990194e9b30186f9a570eec325cfc123e4f316c9a70aa1a906bee103b5e30180000601ac01c520af200cc106001a01ac018d010006038a01c72c99098607c9c3c8f2c503b8d8f2cbab0288b5ab93cd018ac0c1a2d33efab4f8bd25e386958b0ccbd7b1d90ac3f79faf09c6a0c98903c1a7dfe50397b5c383028dcb86a301aecde5ef59eeace128ecabcf18c180c90ceb98d707b4969503c092af0195b0e50187ba8371a4d525e1c723e4f316d4910aa69f79000501de01b501000601de01e320af200cc706001a01de0187010100000604010102010103181811065b0c0f320d0b010114000000140101011a053c02010202111d021702102e000a06c4010cc92c9b098607cade82aaeb03b99f8cd9a50288dfbae8e3018ad6c9bcfd3f84b8d5f325e988b3c50ccdd891970ac5cdfce109c7e3a3e703c1efa9cb0397f6b6cd028df5ffad01aee9cea159fcd58f28f2ecc118c4f4a70ced9eb907b5ad9b03c0d9e10195c8cb0187cfcd71b6db25e7c923e4f316d7df0aa7f106bee103b7fb0180000501a2013eed20af200cc907001a01a2018501010000000ccd2c9f098603baabc0f5990289b3da938f018b82d9f1d13f98c090df25f58cf0b90cd1d9d0930ac8fbb7c509cae8d9a303c2febd970398f89de1028ecbf1c146000501a50151e4ecad28ffeea516a791f50bd7c6ab05edd8f314000501a50195f89771dae725f3cd23e4f316defb0f000701a501b98702000601a5018120af1e0ccd06001901a5010d81010100000cfb02000cd32ca5098603bbfe8f9f87028ab28992d1018bc4f2c0cf3fb6cba981268793cbe70cd7dbeecd0acdffcfdb09cfb0e9bd03c4d59ac9039abaf8bf028fccdcdf4a000601a9018be4f32993b0fb16b1e1ab0bdd8eb505f0bded13000601a901bfc97290f92685d323e4f316e9e50e000701a901bad901e2c976d73f9f20af1e0cd30e001a01aa01fa01020000010700810cf902000cd52ca7098603bcc4a9ad81028adc98e7e7018bdafadaf93fc0cf86b7268d95eaa10cd9dcce8b0acfd6ad8d09d0f3c49b03c59ce4af039afbec89028ff7d5e94d000601a00198e2b52999f1ed16b5a6bd0bdefbe305f1b4eb13000501a00196d7af72a2ff268bd523e4f316edb30f000701a001bb9f02000701a001a920af1e0cd506001a01a001f8010200000cf302000cdb2cad0986028bdac7e7a9018c9d93a9f73fdeda9ed9269f9cc5cf0cdfdeecc50ad4dac5a309d5bbd4b503c6f3c1e1039cbec6e70290f8c18701a5bdc5bb52bfdafb29adb4c316bff5f30be4c3ed05f499e503818f9d01979ee172d991269ddb23e4f316f89d0df49907949703bcf101f9ef0182f13fc720af1d0cdb0bf30ae50983038101e701a5694d372321150f0b07050301130cf2010201a3003f0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block19 (.nil))
      35 145 0xde30200052101d5020a02124d01012e01010c03020202030110050dd3020300000dcd1c00050601c70100050601bf0100050601b70100050601b10100050601a90100050601a301000506019301000506018f010005060189020100000d87020f0204090c0501410101024603030e050200000d831d00050601fb0100050601f9020100000cf302010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block20 (.nil))
      35 170 0xde30200052101d5021305011908100a0d01060a050201450410050dd3020300000dcd1c00050601c70100050601c10100050601b70100050601b10100050601a90100050601a301000506019301000506018f010005060189020100000d870219180e06020101170118030a0801010210050200000d831f00050601fd020100000cfb02100d100a01182e011913021004040101010112050cf9020300000cf302012600430101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1511,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2732 0xdf302000bfb2bc1098615bd98efb69709e1d18fdeb90794b2fabcdd03a0c5daca9301f9f6cff9a50182f4ff9afb3bc0e8af9523da8bb5f30bf3aebcd109fa88aff7098cb9d19503a8d88ffd0384939b8701fee889cb01a6ace78354f8839926cdea9717958cc10c9192df0787aab103a7caf7018d98fd018186876bf6f123fcfb23c0e715cafd09e7f306bee103a2d10190000501bb013be720af220bfb07001a01bb01f201000501bb01e302000c872bcd098615d2df85c49309ebb6eb9efd079bcaacc1b103a3e7ceb4ff01fbf1af86990183f8aaf7873bfcc287c923fdf4b7df0bffa6e7f50a8486ccf30995c9f1c903ac8299d1038798d0c30280e7dc9701a7d3d9af55cd9edd26f4c89317acaba50c9da8fb078eb4d503aaf3f3018ea6d1018287c36ce39524a18723c0e715e0d109f1df06bee103a5f5018f000601bb01a320af220c8706001a01bb01e20100050cfe01db02000c8d2bd3098615ddc290cb9109f0a9d8ff9f079f9685c3db03a5b8c8aab501fceedeccd30184ba80e58d3c9aaef3e3248fe8f8d50c85a2fdc70a8985dbb1099a9281e303add79ebb0388dbaba10281e7c5bd01a8a792c555f7ecbf2787f79117b7fad70ca3b4890791f9e703acc8b1018eedbb0182c8a16d99a724b38d23c0e715ebbb09f6d506bee103a7c7018f000601b201c120af220c8d06001a01b201da01000604a001912bd7098609f3cbccea8b07a1c8c0eff703a6c3eef8d901fdc2a8fbcf0184e5e4d9913caea2919f249be1a3f90c89a0b6d30a8cafe585099d97b79f03aee5a1d70389dd92b50282bce18101a8dee3a95694a0ab2794ebe517bfdaa30ca7bbbd0794a7f303add685018f9cd70182f3b56dbdb324bf9123c0e715f2d709f9f906bee103a8d30185000601b501d520af210c9106001a01b501d501000504a001cf02000c972bdd098609f8bebacaad07a59499f2a103a894e8ee8f01febfd8c2890185a7bac7973ccc8efdb924add5e4ef0c8f9ccca50a91aef3c309a1dfc7b903b0baa6c1038b9fed930283bccaa701a9b29cbf56beee8d27a89ae317cba9d50cadc6cb0797ed8503afaac3018fe3c10183b4936df3c524d19723c0e715fdc109feef06bee103aaa50189000501b9013cf320af210c9707001a01b901ce010203000707ac01c502000c9f2be5098609ff82a2a08507a9f990cad903aaabb68ad701ffe6eda0810185ff82af9f3cf3f5b8b124c5c6bbb70c9797bebd0a988386eb09a7eab2b103b2d6acf9038da3bbbb0284e781af01aaa1be8756f7d5e527c2848b17dae8ed0cb5d5b3079cc99d03b1c5eb0190c1f901848abb6ebbdd24e99f23c0e7168bf90a85b706bee103acbd0189000601b2019b20af210c9f06001a01b201c401000602e701a32be909860a82a4968af107acabcbf6f503abb6dcd8fb0280bab7cefd0186aae6a3a33d87e8d5ed24d1bee6db0c9b94f7c90a9bad90bf09aaefe7ed03b3e4b095038ea5a2cf0285bc9cf301aad98eeb579489d127cef8df17e2c8b90cb9dce7079ef7a903b2d3bf0190f1950184b5cf6edfe924f5a323c0e71693950a88db06bee103adc90185000601b501af20af210ca306001a01b501bf0100050b9201b702000cab2bf109860a88e7fde0c907b190c2cfad03adcda9f5c30281e1ccacf5018782ae8bab3dafcf90e524e9afbda30ca38fe9e10aa281a3e709b0fad2e503b680b6cd0390a8f0f70286e6d3fb01abc8b0b357ccf1a927e8e28717f287d10cc1ebcf07a3d3c103b4eee70191cfcd01858bf76fa881258dab23c0e716a1cd0a8fa306bee103afe10189000601b201d720af210cab06001a01b201b601000605e801af2bf509860a8c89f1cbb507b3c2fdfbc903aed8d0c3e70282b596dbf10187ae91ffaf3dc3c2aea124f5a7e8c70ca78da2ed0aa5abadbb09b48088a103b78eb9e90391aad88b0287bbefbf01ac80819757e9a59527f5d6db17f9e79d0cc5f38307a681cd03b5fcbb0191fee90185b78b6fcc8d2599af23c0e716a8e90a92c706bee103b0ed01e2c976d73deb20af210caf0191001a01da01b1010100001f1a0c270e0102020203300b010502010104120000000f0a0401180c0222120302011e1e04030402122e000a0acc010cbd2c83098607bbf3cdd6ab03b2c097d5e50284d9db80a30188c7afd5bd3e8995d5b3259f8d80850cb584aad70ab0fecfa109bed383b303baffc58b0394f181910289e68fed46000501af0150fd809d28a2ef81168ae8e50bc8dbbb05e0b4b714000601af01a48b70cab725c3bd23c0e716c28b0e000701af01b4d701f7f376d73eb120af1f0cbd0e001a01b001a101010000010700810d9d02000cc12c87098607bea68982c703b3cbbea4890285ada5af9f0188f393c9c13e9d88f2ef25ab85aba90cb981e3e30ab4a8d8f509c1d8b8ef03bc8dc8a70395f2e8a5028abbabb153000601ac0196fba128afe3d51691f3890bccb69705e2a0c313000501ac0193d3a770eec325cfc123c0e716c9a70f000701ac01b5e302000701ac01c520af1f0cc106001a01ac019c01000506c7019702000cc72c8d098607c1f1e284f103b59cb899bf0286aad4f5d90189b4e9b7c73ebaf5df8925bcf9ec9f0cbefdf9b50ab9a7e7b309c6a0c98903bde2cd910397b5c383028bbb94d749000601a901bdf3e728c392d3169cc2bf0bd1fea105e582d513000601a9019a9171a4d525e1c723c0e716d4910e000801a901b501000701a901e320af1f0cc706001a01a9019601000506c1010cc92c8f098607c38affdaff03b5e28bc0d10286d4ba8d970189cadbb1c93ec4efade725c2f681f10cc0fcd5fb0abafcec9d09c7e3a3e703bea9cedf0397f6b6cd028be5e2b946000601a901caf1a928c9ccfd16a087d10bd3ebcf05e5f8db13000601a901b1df71b6db25e7c923c0e716d7df0e000701a901b7fb02000601a9013eed20af1f0cc907001a01a9019301000601a901cd2c93098607c5bdbb879b03b6edb28ef50287a884bc930189f6bfa5cd3ed8e2cba325ceeead950cc4fa8f870abea6f5f109cae8d9a303bfb7d1fb0398f89de1028cbafdfd45000501a30151e4ecad28d6c1d116a791f50bd7c6ab05e7e4e714000501a30194e0fb71dae725f3cd23c0e716defb0f000701a301b98702000701a3018120af1f0ccd06001a01a3018f01010000000cd32c99098603b8beac84ab0288a5b482cd018ab89593d33ef6cfb7bd25e0e2ee8b0ccaf6a4d90ac3a684af09cfb0e9bd03c18cd6e5039abaf8bf028dbae7a346000601a6018be4f328e9f0cf16b1e1ab0bdd8eb505eac6f913000601a601a7e57290f92685d323c0e716e9e50e000701a601bad902000701a6019f20af1e0cd306001a01a60189010100000d8702000cd52c9b098603b983ffabbd0288cf999a8b018ace878dd53f80c9869b25e6df83dd0cccf5819f0ac4fb899909d0f3c49b03c1d3d8b3039afbec89028de5b58549000601a60198e2b528f0aaf916b5a6bd0bdefbe305ebbcff13000501a60195bfb372a2ff268bd523c0e716edb30f000701a601bb9f02000701a601a920af1e0cd506001a01a60186010200000d8102000cdb2ca1098603bad4f9a0f30289ccc8e0c5018b8fdcfbdb3f9eb5f2b525f8d3c4d30cd2f196f10ac9fa97d709d5bbd4b503c3a8dd9d039cbec6e7028ee59eab01a496d38f52bfdafb2983d9f716bff5f30be4c3ed05ee9f9102fe8ae90196869d72d991269ddb23c0e716f89d0df499078cfb03bcf101f7f30181ed3fc720af1e0cdb0be70ae50983038101e701a5694d372321150f0b07050301130d80010201a9003f0101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1511,2,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 173 0xdff02020c0d3c020501010101010c230105100301121600055201f50100050601e50100050601dd0100050601d70100050601cf0100050601c50100050601c10100050601b70100050601b30100053901a3020f0206011509122901010202091024030205010214050200000d9f0213020101011c082c401106020c050d9d020300000d9734000506019501000506019101000506018b010005060189020100000d8102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 188 0xdff02291818140101010118080d010101070207010701141800055b01f50100050601e50100050601dd0100050601d70100050601cf0100051b01c7024211100217010f0908110a050dc51000054301c10100050601b70100050601b30100053701a3020c0f01160f0b0612180c260e08010e050200000d9f0218071816020e0204010101012e01011910050d9d020300000d9732000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1499,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2406 0xde702000c912bcb098615cec6d7988109e9c384dcaf079a97c7ddab03a396ac9ee501fbc0cddfa30183dee5d6bd3bf0f484b323f6f8e9850bfcfdcdd70a828e84a1099d97b79f03abafac8b0389dd92b50280b680ed01a8dee3a955bcd5cf26ed848117a7e8e70c9af9f90794a7f303aaa1a1018e8b8b0182f3b56dbdb324bf91239cdb15f2d70187000701b901a8d302000601b901d520af220c9106001a01b901e601000908dd01df02000c972bd1098609eeb0f59fa9079ddfcdb98d03a4e5d1dfe301fcbcfdecd501849ff8e3cb3c8ec2c4c52488db8fc30c82f3dac10a8788898709a1dfc7b903ad82d8ad038b9fed930281b4e89b01a9b29cbf55e6f88927809fa717b3acb10ca0feef0797ed8503abf487018ed1ad0183b4936df3c524d197239cdb15fdc10180000701b501aaa502000501b5013cf320af210c9707001a01b501de0100050cfc01d502000c9f2bd9098609f4ee8ba3a107a2bfd588e503a6fa83e18b01fde2e8d3ed0184f6e7cab33cb680c4dd24a0b3c2eb0c8ae6c0f90a8dd5ba8f09a7eab2b103af9cbe85038da3bbbb0282ddf28301aaa1be87569fa6812799eeaf17c2dbe90ca985b7079cc99d03ae8d8f018faf8501848abb6ebbdd24e99f239cdb168bf90180000701b201acbd02000601b2019b20af210c9f06001a01b201d4010006079f01a32bdd098609f88cd6a59d07a4efd8f0d103a8849ce1df01feb5de87b90185a29efde73cc9dfc4e924ac9fdcbf0c8edff4950a90fc92d309aaefe7ed03b0a9b0f1038ea5a2cf0283b2b6f701aad98eeb56bbbcfd27a6d5f317cab3c50cad88db079ef7a903af99d3018fddf10184b5cf6edfe924f5a3239cdb1693957c000701e201adc902000601e201af20af210ca306001a01e201cf0101000002190c07010301185f14021b05130c010802010114000000012b05180a0903040301060a02010e2c000b079001ab2be5098609fec9eca99507a9cfe0c0a903aa98cee38701ffdbc8eed10185f98de4cf3cf19dc58124c3f88fe70c96d2dacd0a97c9c3db09b0fad2e503b2c396c90390a8f0f70284dbc0df01abc8b0b356f3eaf527c0a4fb17d9e2fd0cb58fa307a3d3c103b1b2db0190bbc901858bf76fa881258dab239cdb16a1cd7c000701ae01afe101f5f776d73dd720af210cab0e001a01af01c50100060b8801af2be909860a81e8b7ab9107abffe4a89503aba2e7e3db0280aebea29d0186a4c598833d84fcc58d24cfe4a9bb0c9acc8de90a9af09c9f09b48088a103b3d089b50391aad88b0285b085d34b000601ac01a291cf27cd8cbf15f284e70bbbddf905d4948913000501ac0190eab56fcc8d2599af239cdb16a8e90f000701ac01b0ed02000601ac013deb20af200caf07001a01ac01c101000505d801b102000cbd2bf7098607b4a7f1d3cf03af86bfa6810282d0d996e70187bcc78bf93dca8985b724f99f83a10ca8b5818b0aa6b7d28d09bed383b303b7bd9baf0394f181910287d7f6e949000501b00150fd809d27f9f6ed168ae8e50bc8dbbb05dac7eb14000601b0018eaf70cab725c3bd239cdb16c28b0e000701b001b4d702000701b001b120af1f0cbd06001a01b001b0010203000709d001ad02000cc12bfb098607b6d7f5bbbb03b090d8a6d50283a3cecab30187e7febfad3ddde885c325858b9cf50cacaeb4a70aa9deaad109c1d8b8ef03b8ca8e9b0395f2e8a50288acbbdd49000601a90196fba12886deb11691f3890bccb69705dcb28713000501a90192bd9b70eec325cfc1239cdb16c9a70f000701a901b5e302000701a901c520af1f0cc106001a01a901ac01000605d401c72c81098607ba9ffb979d03b1dffde7d302849ffed7e50188a991ccbb3dfbb6c5d52596edc3b30cb2a4c1910aaed8afb709c6a0c98903ba9dbabd0397b5c3830289aba38b45000601d301bdf3e72899f9d7169cc2bf0bd1fea105df91b113000601d30183bd71a4d525e1c7239cdb16d4910e000801d301b501000701d301e320af1f0cc706001a01d301a50101000010011b15032d1b130401100201030102100000001602140246020201181d0e060c26000a07f8010cc92c83098607bbb7fd8b9303b2a58aa7fd0284c9b9b1cb0188beeda6953e85a685db259ce3d09d0cb4a19adf0ab0abdbd909c7e3a3e703bae3f3f30397f6b6cd0289d5c5c546000601ac01caf1a928a0adb916a087d10bd3ebcf05e086bf13000601ac019af371b6db25e7c9239cdb16d7df0e000701ac01b7fb02000601ac013eed20af1f0cc907001a01ac01a3010100000d9f02000ccd2c87098607bde880f2ff03b3afa3a8d102859caee5970188eaa4d9c93e998585e725a8cfe9f10cb89acdfb0ab3d2b49d09cae8d9a303bbf0e6df0398f89de1028aaa8ab94f000501ac0151e4ecad28ad94fd16a791f50bd7c6ab05e1f0db14000501ac0193c9df71dae725f3cd239cdb16defb0f000701ac01b98702000701ac018120af1f0ccd06001a01ac019e010200000d9902000cd32c8d098607c1b086cee103b4fec8e9cf028698def2c90189abb7e6d73eb6d3c5f925bab290af0cbe90dae50ab8ccb98309cfb0e9bd03bdc49381039abaf8bf028ba8f1e74f000601a9018be4f328c0b0a316b1e1ab0bdd8eb505e4d08513000601a90190817290f92685d3239cdb16e9e50e000701a901bad902000701a9019f20af1f0cd306001a01a9019801000503f0010cd52c8f098607c2c888c2d703b5c3d5a9f90286c299ccaf0189c193c0b13ec0c385ff25c0a89d990cc08db4b30aba9fe5a509d0f3c49b03be8accb7039afbec89028bd394a146000601a30198e2b528c6e48516b5a6bd0bdefbe305e5c59313000601a301a7b772a2ff268bd5239cdb16edb30e000701a301bb9f02000701a301a920af1f0cd506001a01a3019501010000000cdb2c95098603b792faeaf70287bec9d9e1018a82a6cdbf3ede91c69125d28ac3d70cc683c19d0abf99ea8b09d5bbd4b503bfddf8d9039cbec6e7028cd1fbcf46000501a40152bfdafb28d9ffab16bff5f30be4c3ed05e8a4bd14000501a40194edd972d991269ddb239cdb16f89d0f000701a401bcf102000701a401c720af1e0cdb06001a01a4018f01010000010700810d8502000ce52c9f098602898def9adf018aeef18e813f8fbf86af25efd983e90ccff381a30ac7bac7b509dd899a8b03c2be97e7039f8388d9028ea5a7f101a2efe0e35380cec528fa829516d1cfcd0bede6d305ecee8302fb86b50195e2e773b3af26bbe5239cdb178aa30df4990785df03bfcf01f5f70180e93ff923911d0ce50bdb0ae50983038101e701a5694d372321150f0b07050301130d84010201a700390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1499,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 167 0xe850200050601f50100050601ed0100050601e70100050601df0100050601d50100050601d10100052001c702020203110715011a60110501010b31010b01121500052c01c30100050601b10100050601ad0100050601a70100051a01a502090402180a0f1314020625250c050200000d9f150005060199010005060197010005060191020100000d87020c0102010c0d47120711060117020e050d8502031c00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1499,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xe850200050601f50100050601ed0100050601e70100052901e102170e05061008180b020202020e000508011811030201010118050ddf020300000dd71100050601d10100051c01c702140504282e02041f160b030504041000062e01c30100050601b30100050601ad0100050601a70100051c01a5021005041f300d04072802030318010e050200000da1170005060199010005060197010005060191020100000d8702080d041b3e020402011812060115020210050d8502031e00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block21 (.cons fangEightIntervalAt1381component_01Block18 (.cons fangEightIntervalAt1381component_01Block15 (.cons fangEightIntervalAt1381component_01Block12 (.cons fangEightIntervalAt1381component_01Block9 (.cons fangEightIntervalAt1381component_01Block6 (.cons fangEightIntervalAt1381component_01Block5 (.cons fangEightIntervalAt1381component_01Block24 (.cons fangEightIntervalAt1381component_01Block23 (.cons fangEightIntervalAt1381component_01Block22 (.nil)))))))))))
      34 328 0x60401010c15010d010858240603010101181f1214000000070204020102020118031301010c60231916011a142d000a01bf010bf32bb9098615aeea8bacef09db8da888e1078fce83e4a5039eaf8dadcb01f8cfbb9bad01829db7b2f33b9981f49d23c29adfab0bebb3cab909f3b49ccf0986aee69d03a6bc89c503828fccdf01fdbdd2c301a5bdc5bb54bf9bc126b480ef1785cda90c8983f70782ce9903a5afcf018cbac50180afdf6baed923e4f323c0e715bcc509e1ab06bee103a0b901e2c976d73bbf20af220bf30be70ae50983038101e701a5694d372321150f0b07050301130dfd0101b4000d5f010d8b020100000d870205011930080302030103020126040501010a07010102010101011a050d85020300000cfd2d00050601f90100050601eb0100050601e50100050601df0100050601dd020100000cd902010900410101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1493,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2304 0xde702000c972bcb098615ce8ff5d5c909e9aa92c9e7079a85a79cc303a38e8698cd01fbbbd0c1fb0183dc97f1e53befdca88b23f69de4ed0bfcdfa1cf0a81f4d3e909a1dfc7b903aba6f1a3038b9fed930280b0f79501a9b29cbf55bafd8726eca1c917a7addf0c9adb810797ed8503aa98e9018e88a30183b4936df3c524d197238ad515fdc10187000701b501aaa502000501b5013cf320af220c9707001a01b501e60100050be001dd02000c9f2bd3098609efe3ffe4ef079ee2f7a7eb03a5a1aacca501fce0e6ade30184b2da97fd3c97868af3248dea86c50c84ce82970a88bed3e109a7eab2b103adbfc6cb038da3bbbb0281d9aaad01aaa1be8755f38e8f2785e3c117b6d5a70ca2ddb9079cc99d03acb0e1018ee5cb01848abb6ebbdd24e99f238ad5168bf90180000701b201acbd01f4f976d73d9b20af210c9f0e001a01b301dc01000605f901a32bd7098609f380f6b2b307a191dfadbf03a6aafce69101fdb3b1a3d70184ddfbab893caadafca72499d097b10c88c5b2bb0a8be3d3dd09aaefe7ed03aecbf19f038ea5a2cf0282adc3f901aad98eeb568f96d32792c4bd17bea98b0ca6ded5079ef7a903adbcdd018f949f0184b5cf6edfe924f5a3238ad51693957c000701e101adc902000701e101af20af210ca306001a01e101d7010100000514051404180906020201010b0f190c0108030114000000020c0e0c24110102010101171a071002102e000b05f101ab2bdf098609f9bae3cdbb07a5efafb8e703a8bea199e901fed8c78fbf0185b4bdd1a13cd284df8f24b19cb9890c90b493830a92add3d509b0fad2e503b0e4c6c70390a8f0f70283d5f7914b000601af018896cb27ac86b515eafac30bb8839d05cfb7e313000501af018ff1c76fa881258dab238ad516a1cd0f000701af01afe102000701af01d720af200cab06001a01af01cd0100060bc501af2be3098609fcd7da9aff07a89e97bebb03a9c7f3b3d501ffab9285b30185dfdee4ad3ce5d9d0c324bd82c9f50c94abc3a70a95d2d3d109b48088a103b1f0f19b0391aad88b0284aa90dd4b000601b601a291cf27b8e7b115f284e70bbbddf905d1a18713000501b60190a09b6fcc8d2599af238ad516a8e90f000701b601b0ed02000601b6013deb20af200caf07001a01b601c901010000010700810db902000cbd2bf109860a87fcf9aaad07b0c283d2a103ada9d38e8f0281cc98a2890186f792e7973daac2ddb924e6a884ef0ca28daca50aa19493c309bed383b303b5dc86c10394f181910286d0eaa759000501a90150fd809d27e5bae3168ae8e50bc8dbbb05d7d1c514000601a901c3c170cab725c3bd238ad516c28b0e000701a901b4d702000701a901b120af200cbd06001a01a901b801000605de01c12bf5098607b2f0ebd7f503aeb3a5a7fb02829ee397fd0187a2b3faa33dbe97ceed24f28e95db0ca684dcc90aa4b993bf09c1d8b8ef03b6e8b1950395f2e8a50287a583f345000601dd0196fba127f29bdf1691f3890bccb69705d9bae913000501dd0191f29570eec325cfc1238ad516c9a70f000701dd01b5e302000701dd01c520af1f0cc106001a01dd01b3010100001004030201184103011f020d02011a01100000001401010101090f18200b0102010117190c02020305011630000b05da01c72bfb098607b6b787e0b303b081e0cedd02839ad3c8eb0187e3a5d6f53ddbd6f8fb2583e7aefd0cabf7e4ff0aa9b0d3b909c6a0c98903b8baf1930397b5c3830288a3aaa545000601ac01bdf3e72885ad99169cc2bf0bd1fea105dc98df13000601ac01b89371a4d525e1c7238ad516d4910e000801ac01b501000701ac01e320af1f0cc706001a01ac01ad01000506fd01ab02000cc92bfd098607b7cebbe39d03b0c6c9dbd30283c3f983e50187f8f6a0bb3de5c1b1d52589dab7b30cadf3bd910aab8393b709c7e3a3e703b98186bd0397f6b6cd0288cdb78b49000601ac01caf1a9288bddd716a087d10bd3ebcf05dd8db113000601ac01cfbd71b6db25e7c9238ad516d7df0e000701ac01b7fb02000601ac013eed20af1f0cc907001a01ac01aa010200000da702000ccd2c81098607b9fda3e8f103b1d09bf5bf028496c3f9d90188a497b3c73df996a3892595c0c89f0cb1eaedb50aaea893b309cae8d9a303ba8db1910398f89de10289a1d0d74f000501a90151e4ecad2898bed316a791f50bd7c6ab05def6d514000501a90192fe9171dae725f3cd238ad516defb0f000701a901b98702000701a9018120af1f0ccd06001a01a901a601000505cb010cd32c87098607bdc3bff1af03b39ed79ca1028592b4aac70188e58990993e96d5cd9725a799e1c10cb7ddf5eb0ab39fd3ad09cfb0e9bd03bbdff18f039abaf8bf028a9ff78946000601d9018be4f328abd08d16b1e1ab0bdd8eb505e1d4cb13000601d901c48f7290f92685d3238ad516e9e50e000701d901bad902000701d9019f22ff1f0cd306001a01d9019f0101000008070301030119360c121f130a010e0000001204030a1306120c0c1003030218181001030203142c000a03f9010cd52c89098607bedaf3f49903b3e3c0a9970285bbd9e5c10188fad9d9df3ea0c085f125ad8ce9f70cb9d9cdfd0ab4f293ab09d0f3c49b03bca686b9039afbec89028aca83ef46000601a30198e2b528b280cb16b5a60a000602c901e2c99d03000501a30193dbb972a2ff268bd5238ad516edb30f000701a301bb9f02000701a301a922ff1f0cd506001a01a3019d01010000000cdb2c8f098603b5b1fbcff90286b7ca96af0189bbcbb6b13ebdffafff25bee683990cbfccd6b30ab9e9d3a509d5bbd4b503bdf8c6b7039cbec6e7028bc8aaa146000501a60152bfdafb28c5928516bff5f30c000501a601e5a79303000501a60194a1b772d991269ddb238ad516f89d0f000701a601bcf102000701a601c722ff1e0cdb06001a01a60197010100000d8d02000ce52c99098603b88a8990c702888685bd91018aa7dea68f3eef93cbc125dca5ada70cc9b78f8d0ac286939b09dd899a8b03c0d7b189039f8388d9028d9aea9f01a29ca7cd5380cec528e584bb14d2ddbd0ae8a4e305e9eead02f9c49b0195968973b3af26bbe5238ad5178aa30df49907829103bfcf01f4f90180a73ff922ff1e0ce50bd50ae50983038101e701a5694d372321150f0b07050301130d8c010201a900330101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1493,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 193 0xe8d0200052201fd02150202020126050524090101310c0102020601011600063a01f50100050601f10100050601e90100050601df0100050601d90100052201cf020202030a0e1816020b0602020101012702060e0c141700052c01cb0100050601b90100050601b50100052001af02130903043506020202330804030202020202121500052801ad0100050601a70100050601a10100051c019f02141c2f01130203130911020613010e050200000d99020100000d8d02011f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1493,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 219 0xe8d0200052201fd02130605010f0a250b140201191601010907060102141700053801f50100050601f10100050601e90100050601df0100050601d90100052001cf0204071804142804020111080f06020505081300077101cb0100052701bb02451b0a260c040102020318180b02030102010201010116050db9020300000db52200051e01af02150404021906082f0301041b25030108101300052c01ad0100050601a70100050601a101000520019f020801331310020407180d040601090403010812050200000d99020100000d8d02012300450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block29 (.cons fangEightIntervalAt1381component_01Block30 (.cons fangEightIntervalAt1381component_01Block31 (.nil))))
      18 1261 0x1f1e01bd0100050601ab020100000e99020109000e0acc010ebb02000bdb2b8f098614e3d5abd78509b8f89fbeeb06f6c78ec7d70392fdb594f901f1e4ecd9af7ed3a6d3b139c8e382ff22c5a1e8990bc1e0cdb309d0c9d4a508f48ea5b5039aedf1b702fc84e1e701f6c1f7a101a2efe0e35295fd8b25acf38516b4c5830bdec8dd06f4b9d10399e5a50188ccb77eace769d691239cdb238ad515919d09cdd306bee10399f1018e000501b9013ac720af220bdb07001a01b901ba010200000ea902000be72b9b098614f8fad489f909c2cf83a7b706fdd3c6d8d303969aabe2bd01f3dccdbb8b7fd58a8cd53a83e1d79b22e8d49add0bcdc6de9f09dab8d49908fd9ec5e9039e92f1b302ff8a97a301f8bec48501a496d38f52ea96d725d395f916cbc0af0beaccb106fbc3f5039d89990189d8b37faea36ac2b523c0e7238ad515a6f109d7bf06bee1039d950193000601b8018320af220be706001a01b801a801000507ce010bf32ba70986158e9ffcbced09cca5e790830784dffee9cf0399b7a2b08101f5d4ae9ce70180d6edc5f93abee0abb7238c86cda10bd9acef8b09e4a7d48d0986aee69d03a1b7f1af03828fccdf01fabb90e901a5bdc5bb53beb0a325f9b8ed16e2bbdb0bf6d0850782ce9903a0ad8d018ae4af0180afdf6baed923e4f3238ad515bcc509e1ab06bee103a0b901e2c976d73bbf20af220bf30198001a01bb0197010100000e8d02000bfb2baf0986159cb8ecdee509d2dfd4ab8b0789bdcef4f7039bcac6e3d901f6f9c488cf0181adafec913ae68a8e9f23a3d2eef90be19bcfd309eaf1d485098cb9d19503a3d0c6d70384939b8701fbe3c48101a6ace78353f6c1ab2692fae516f1e3a30bfed2bd0787aab103a2c585018bc1d7018186876bf6f123fcfb238ad515cafd018c000701e801a2d102000501e8013be720af220bfb07001901e8010e8c0102000005200c3017011d20090101010c0000001902140418150610010201191703070a03031229000704b601010700810000000c872bbb098615b1de9591d909dcb6b893d70790ca8785f3039ee7bdb19d01f8f1a4eaab0182af93a5b53ba188e2bb23c785a1bd0bed81e0bf09f4e0d3f90995c9f1c903a6f5c6d3038798d0c301fde090e501a7d3d9af54cadaf726b99dd91788decf0c8ad691078eb4d503a5e8f9018ccdd3018287c36ce39524a187238ad515e0d1018a000701b801a5f502000601b801a320af220c8706001a01b801fb01010000000c8d2bc1098615bcb0e9ab9309e1a1ea87fd079490a38eb103a0b5f8d7ff01f9ed959b990182f08582873bbec88cc923d8debadf0bf2f4e8f509f9d893f3099a9281e303a8c886d10388dbaba101fedeb79701a8a792c554f4e7dd26ccaf9317949ca50c90d7fb0791f9e703a7baf3018d93d10182c8a16d99a724b38d238ad515ebbb0189000701bb01a7c702000601bb01c120af220c8d06001a01bb01f3010100000def02000c912bc5098615c3bda1bc8f09e4bee0d5c10796bf8b948503a1bfcaf1eb01fabfe0918d01839ba695933bd29cfdfd23e4c4cbcb0bf6ec999909fcfd93ef099d97b79f03a9d4b1a50389dd92b501ffb2d0e301a8dee3a95590f0a126d9908f179bf0890c94d9970794a7f303a8c6ef018dc2a50182f3b56dbdb324bf91238ad515f2d70df49907829103a8d301f4f976d73cd520af220c910bd50ae50983038101e701a5694d372321150f0b07050301130dee010201be00230101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1489,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2441 0xdf502000c912bc1098615bc8ca8a9c309e1919dfbcd0794848db8c103a0b0b4d3ef01f9e9ecb2a90182eea6bef73bbde2f9d923d8a1e2cf0bf2e0cbc509f9c79ea3099d97b79f03a8c2b4e10389dd92b501fedb868701a8dee3a954f3d7ad26cbedc31793f4f50c90c3ab0794a7f303a7b5a3018d91e10182f3b56dbdb324bf9122fed115f2d70187000701bb01a8d302000601bb01d520af220c9106001a01bb01f401000501bb01ed02000c972bc7098615c6dba99cb509e5fafbbbbb0797c98ddee703a1fea993e901fae5b2a5bf0183af81fba13bdb98958f23e9f4f3890bf8d1d18309febd85d509a1dfc7b903aa94acc7038b9fed9301ffd9819101a9b29cbf559dd5db26def8b5179faed30c96c38d0797ed8503a986d5018dd7c70183b4936df3c524d19722fed115fdc10186000701b501aaa501f4a576d73cf320af220c970e001a01b501ec0100050aac01e302000c9f2bcf098609ecb2cdbba3079ca58e91ef03a490ef93e101fc8a8fbf87018485a6cbd93c82b4b9d72481b989810c80bdd8ab0a8584e4ed09a7eab2b103acaca1cf038da3bbbb028180fac901aaa1be8755d5d3c326f8b1cd17aed0fb0c9ec2e5079cc99d03ab9ded018eb4cf01848abb6ebbdd24e99f22fed1168bf90180000701b201acbd02000601b2019b20af210c9f06001a01b201e201000604be01a32bd3098609efceb6bb97079ed38eabb303a59a9293dd01fcdcbe8beb0184b0b8f3f53c9682cbfb248d9b93fd0c84b3dbff0a88a8d4b909aaefe7ed03adb89c93038ea5a2cf0281d4f7a501aad98eeb55f1d2b727858e9917b6a28f0ca2c2d1079ef7a903aca9b9018ee3930184b5cf6edfe924f5a322fed11693957c000701db01adc902000601db01af20af210ca306001a01db01dd01010000050103011d060184152027050401010e0000001501202d0b0503010202240b1103030328000c04bf01ab2bdb098609f68688baff07a3af8edebb03a7acd893d501fe819ba5b3018586ddc4ad3cbd9ef0c324a4dfa9f50c8c9fe3a70a8ef0b3d109b0fad2e503afd0919b0390a8f0f70282fcf0dd4b000601b1018896cb279ec7b115eafac30bb8839d05cdc18713000601b101c09b6fa881258dab22fed116a1cd0e000701b101afe102000601b101d720af200cab06001a01b101d301000504bf01cf02000caf2bdf098609f9a1f1baf307a5dd8ef7ff03a8b5fb93d101fed3c9f2970185b1efecc93cd0ed82e724b0c1b4f10c9095e6fb0a9294a39d09b48088a103b0dc8bdf0391aad88b0283d0edb94f000601ae01a291cf27aba3fd15f284e70bbbddf905cfa9db13000501ae018feedf6fcc8d2599af22fed116a8e90f000701ae01b0ed02000501ae013deb20af200caf07001a01ae01ce01000605e401bd2bed09860a84c3a0fac907adfe8fd1ad03ac96b5d3c30280f3ecfef50186c8eff9ab3d95bec2e524d9d8dba30c9df2f3e10a9dd1e9e709bed383b303b4c5f8cd0394f181910285f6e1fb4b000501e00150fd809d27d7e887168ae8e50bc8dbbb05d5d88114000601e00191cd70cab725c3bd22fed116c28b0e000701e001b4d702000601e001b120af200cbd06001a01e001bd0101000003020317192601040516021302030a0703010301140000001d18090f5d06030d0430011201040101102e000a0ade010cc12bf109860a87df89fabd07b0ac8feaf103ad9fd8d3bf0281c69bcbd90186f482a1c73da98cd58924e5bae69f0ca1e8f7b50aa0f5d9b309c1d8b8ef03b5d1f3910395f2e8a50286caded74c000601ab0196fba127e4c4d31691f3890bccb69705d7c0d513000501ab0191c09170eec325cfc122fed116c9a70f000701ab01b5e302000601ab01c520af200cc106001a01ab01b901000503fe01b302000cc72bf7098607b3f190919703aeedcd93b90282c1e1beef0187b4ddddf13dc6c1f0bf24f78df6d90ca7d9fcf30aa5ebc0e509c6a0c98903b7a3eaf70397b5c3830287c8d9e149000601ab01bdf3e727f7cfc5169cc2bf0b000501ab01da9dd303000601ab0185f771a4d525e1c722fed116d4910e000801ab01b501000601ab01e320af1f0cc706001a01ab01b2010200000db102000cc92bf9098607b588909df903afb29ed3b70282eaf8e5a10187caa6f1ff3dd0a8f9d124fcfefc970ca9d4fedd0aa7bdb8cb09c7e3a3e703b7e9e8990397f6b6cd0287f2d88f4f000601a801caf1a927fdfdeb16a087d10b000501a801db91fd03000601a8019d9971b6db25e7c922fed116d7df0e000701a801b7fb02000501a8013eed22f31f0cc907001a01a801b001000605b101cd2bfd098607b7b690b7bd03b0bbc1d3b30283bda7b2850187f5b99a9b3de3f78bf52588e187930cadcb82b10aaae1a89709cae8d9a303b8f5e2dd0398f89de10288c6d4eb45000501ab0151e4ecad288adab716a791f50c000501ab01dcfad103000501ab0192cbdd71dae725f3cd22fed116defb0f000701ab01b98702000601ab018122f31f0ccd06001a01ab01ab010100000da502000cd32c83098607bafb90dde303b289b693ad0284b8eda59b0188b694d6c53e81aca7ab259ab497cd0cb3bc87ef0aafd78fc909cfb0e9bd03bac7dac3039abaf8bf0289c4cff54f000601af018be4f3289de5a916b1e1ab0b000501af01dfd7cf03000601af0191c37290f92685d322fed116e9e50e000701af01bad902000601af019f22f31f0cd306001a01af01a401000901af01a302000cd52c85098607bc9290eac503b2ce87d3ab0284e284cbcd0188cbddead33e8b93b0bd25a0a59d8b0cb5b789d90ab1a987af09d0f3c49b03bb8dd7e5039afbec890289eecea349000601af0198e2b528a493cf16b5a6bd0b000501af01e0cbf903000601af01a8e572a2ff268bd522fed116edb30e000701af01bb9f02000601af01a922f31f0cd506001a01af01a201020000010700810d9d02000cdb2c8b098607bfd79190eb03b49bfc93a50285ddcabee301898cb9a6fd3ea8c8cbf325b1f8adc50cbba88f970ab69eeee109d5bbd4b503bcdfcfcb039cbec6e7028aecc9ad53000501a20152bfdafb28b79ec116bff5f30c000501a201e3a8f703000501a20193eecb72d991269ddb22fed116f89d0f000701a201bcf102000601a201c722f31f0cdb06001a01a2019c01020000000ce52c95098603b6f393d39b0287abbefedd0189f8a78bc33ed9cbf9cd25cfadc8fb0cc58f98a90abeb8c5df09dd899a8b03bfbdc1f5039f8388d9028cbec19301a1e4d6e95380cec528d785ff14cbd3990ae4ca8705e7eec902f8c2df0194e2f573b3af26bbe522fed1178aa30df49906ffdd03bfcf01f4a57ffb3ff922f31e0ce50bd10ae50983038101e701a5694d372321150f0b07050301130d91010101a500390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1489,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 188 0xe01000501af010e830200050601fb0100050601f50100050601ed0100050601e30100050601df0100052801d5020202010201020201010101010f1e02011501730501012d1803011a1d00052a01cf0100050601bf0100052401bb0202050119080f01180f0201010202011404061213020416050200000db31f00050601b10100050601ad0100050601a70100052101a50208020101240504020f0778020118151c10050da3020300000d9d020100000d9302012400450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1489,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 175 0xe01000501a3010e830200050601fb0100050601f50100050601ef0100050601e30100050601df0100052001d5021b0118182b020a11110202020a07060101011400062601d10100050601bf0100052001bb02020108100b0c012a01021b1a0b040302010212050200000db31b00050601b10100050601ad0100050601a70100052101a5020103010101052504021603711f15130910050da3020300000d9d020100000d9302012400450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block33 (.cons fangEightIntervalAt1381component_01Block34 (.cons fangEightIntervalAt1381component_01Block35 (.nil))))
      18 1252 0xecd02040203121b0318483029070809080e050ecb020317002428010ecb0200050601c30100050601b1020100000e9f020800110aa6010705e701cb02000bd52b85098614d1f69faccf09b0eff6fd8106f0d28ab9c50390a5a7d4ab01f096b1b2cd7de793e3d33997cee7bd22a7e2be8b0bb7f694d909c8ad94af08efc6959b03988f86e502fac2878901f4efb7a301a29ca7cd51cfe7e1258d80cf16a1b3c90bd4c5d706f0f4bf039787af0187d7e57dec89699fff238ad522fed11586b309c8dd06bee103989f018d000601b901a920af220bd506001a01b901ca01000501b901c102000bdb2b8b098614dcc5a09fc109b5d9d4bcef06f4978adfeb0391f39c94a501f191f7a5e37ea7ef9ffd39b58482f322b9b5cec50bbde79a9709cda2fbe108f48ea5b50399e0fecb02fc84e1e701f5edb2ad01a2efe0e351f9e68f25a08bc116aceda70bdac5b906f4b9d10398d8e101889dcb7eace769d691239cdb22fed115919d09cdd306bee10399f1018d000501b9013ac720af220bdb07001a01b901c0010200000eaf02000be72b97098614f1e3a285a509bfad8fbccb06fba18bacb703958f85949901f389838c8f7fa9a698d139efeeb9df22dcdbefb90bc9c9a59309d78ecac508fd9ec5e9039d84ee9702ff8a97a301f7e9a8c101a496d38f52cde2eb25c6a1a516c3e0e30be6c4fd06fbc3f5039bfbc50189a9977faea36ac2b523c0e722fed115a6f109d7bf06bee1039d9501e2c976d73b8320af220be7019f001a01b801ae01000502f7010bf32ba30986158781a3eb8909c980cabca70782ab8bf9830398aaee948d01f5808ef2bb0180aadd91a53aaad8f0cb23808290ad0bd5abb08f09e0fa99a90986aee69d03a0a8dde303828fccdf01f9e59ed501a5bdc5bb53a1dfc725ecb78916dad49f0bf2c4c10782ce99039f9ea9018ab4e30180afdf6baed923e4f322fed115bcc50183000701bf01a0b902000601bf01bf20af220bf306001a01bf019d01010000010700810e9302000bfb2bab0986159595a584a109cfb89cbc8f0787878cac8b039abdb4948501f6a4ec8c8301818181e1dd3ad1f595932397c6a6a50bdd97b7b709e7c1f8c1098cb9d19503a2c0d2eb0384939b8701fb8d988d01a6ace78353d9ddaf2685f0a116e9f6c70bfac4990787aab103a1b5c1018b91eb018186876bf6f123fcfb22fed115cafd0190000701b801a2d102000501b8013be720af220bfb07001a01b8019201020000000c872bb7098615aab3a6ea8509d98bd7bbeb078e918cf8d7039dd99d93f901f89bf7f2af018282b8dab13b8cdfcbff23baecc7990be8f9c2b309f1adc7a50995c9f1c903a5e4c2b7038798d0c301fd898ea101a7d3d9af54adda8b26ac86851780ea830c86c3dd078eb4d503a4d8a5018c9db7018287c36ce39524a18722fed115e0d10189000701b801a5f502000601b801a320af220c8706001901b8010e8102000501b8010c8d2bbd098615b582a7dcf709ddf5b4fbd90791d68d9efd039fa791d3f301f997bde5c50182c39496db3baa94e7b523ccbfd7d30beeeac7f109f6a3aed7099a9281e303a7b6ba9d0388dbaba101fe8789ab01a8a792c554d7d8b926bf90f7178ca3e10c8cc3bf0791f9e703a6a9d7018ce39d0182c8a16d99a724b38d22fed115ebbb0df49906ffdd03a7c701f4a576d73cc120af220c8d0bd10ae50983038101e701a5694d372321150f0b07050301130df9010101b500210101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1487,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2267 0xc972bc5098615c38182ffeb09e4a3aff4a50796ab80fff903a1b6bad1b701fabaa397a1018398b6ffff3bd0f68bd123e3e0ba970bf6cae8dd09fce19ecb09a1dfc7b903a9cb8a99038b9fed9301ffad868f01a9b29cbf558f828526d8a3eb179baf8d0c94b7930797ed8503a8bdcb018dbf990183b4936df3c524d19722f8cf15fdc10184000701b201aaa501f3fb76d73cf320af220c970e001a01b201ef01000608d1019f2bcd098609ead9f4a6bd079b8699c6f103a3c8d1b7bf01fbdee487d90183eecce5c73bf88bd18923fba0ca9f0bfeb5c3b50a83a7edb309a7eab2b103abe2cf91038da3bbbb0280d4e2d701aaa1be8755c6f69d26f1d8d317aacee50c9cb5bb079cc99d03aad4b3018e9c9101848abb6ebbdd24e99f22f8cf168bf97c000701b501acbd02000601b5019b20af210c9f06001a01b501e5010005049401e102000ca32bd1098609edf596bfc9079db3e5eaad03a4d1dceac301fcb184bff5018499d7d8ab3c8bd6b3e5248780d2a30c82aaf0e10a86cb94e709aaefe7ed03aceeb1cd038ea5a2cf0281a8d0fb01aad98eeb55e2f0a926feb38717b29ed10ca0b4cf079ef7a903abdfe7018ecacd0184b5cf6edfe924f5a322f8cf1693950180000701b101adc902000601b101af20af210ca306001a01b101e001000508bd01d702000cab2bd9098609f4abdaf1e107a28efeb1a503a6e3f3d0cb01fdd5c5b0ad0184efedbdf33cb2ebf99d249ec0e2ab0c8a95cbb90a8d91e3cf09b0fad2e503af85f6c50390a8f0f70282d0adc34f000601ae018896cb2797e7ef15eafac30bb8839d05ccc5d913000601ae01a7c56fa881258dab22f8cf16a1cd0e000701ae01afe102000601ae01d720af200cab06001a01ae01d601000608b701af2bdd098609f7c6fd8aed07a4bccad4e103a7ecff83cf01fea7e5e8c901859af8b0d73cc6b6dbf924aaa0eaaf0c8e8af8e50a90b58b8309b48088a103b091d9810391aad88b0283a49be74b000601b101a291cf27a4c2a315f284e70bbbddf905ceae8513000501b1018fd6816fcc8d2599af22f8cf16a8e90f000701b101b0ed02000501b1013deb20af200caf07001a01b101d101000504b301c102000cbd2beb09860a82e6b4e2d707acdc95d0f303abcce6f69d0280c7d7adab0186b1dec2b53d8afcb5bb24d3b186bd0c9be5d7bf0a9bf0d4f909bed383b303b3faf1d30394f181910285c9dde54f000501da0150fd809d27d0fed9168ae8e50bc8dbbb05d4db9f14000501da0190f8d370cab725c3bd22f8cf16c28b0f000701da01b4d702000601da01b120af200cbd06001a01da01c0010200001a0102012c041c0b041c0117010d020404021200000017190e06091101190c1311010c0029000a0af901c12bef09860a8681d6fbe307af89e1f4af03acd5f2a9a1028199f7e5c70186dce9b5993d9ec7989724df918ec10c9fdb84eb0a9f93fcad09c1d8b8ef03b586d48f0395f2e8a502869dcc894b000601a80196fba127ddd98d1691f3890b000501a801d6c3cb03000601a801a78f70eec325cfc122f8cf16c9a70e000701a801b5e302000601a801c520af200cc106001a01a801bb01000605a601c72bf5098607b2ce94a9c903aea3c3b5e7028295a8b9f101879db9e1af3dbbf7aca124f0e19ac70ca5cb88ed0aa488f7bb09c6a0c98903b6d8a7e90397b5c38302879bb1bf45000601ab01bdf3e727f0e0db169cc2bf0b000501ab01d9a08d03000501ab0191ece971a4d525e1c722f8cf16d4910f000801ab01b501000601ab01e322ed1f0cc706001a01ab01b501000505a601b302000cc92bf7098607b3e4fabba703aee8898fa90282beb8d5ff0187b2ff9ae13dc5dcddcf24f6d19ec90ca7c5dfc30aa5dacb9509c7e3a3e703b79e99870397f6b6cd0287c5a8d149000601ab01caf1a927f78df516a087d10b000501ab01da94a303000601ab01848771b6db25e7c922f8cf16d7df0e000701ab01b7fb02000501ab013eed22ed1f0cc907001a01ab01b201000505a601af02000ccd2bfb098607b692c6dee303aff194c2ad028390d98e9b0187de8a8dc53dd9a7c0ab2582b1a6cd0cabbb8cef0aa8fdf2c909cae8d9a303b8a9fbc30398f89de102889996f549000501a80151e4ecad2883e8a916a791f50c000501a801dbfccf03000601a801b2c371dae725f3cd22f8cf16defb0e000701a801b98702000601a8018122ed1f0ccd06001a01a801ae01020000000cd32c81098607b9d6f993fd03b1bee5cef302848c89e2c501889edab9db3df6d7d4b5259481b2d30cb1ab90f10aadf2edd709cfb0e9bd03b9fbcf9d039abaf8bf028996fcab4c000601a8018be4f32896eff716b1e1ab0b000501a801ded99103000501a80192f89d7290f92685d322f8cf16e9e50f000701a801bad902000601a8019f22ed1f0cd306001a01a801a701010000000cd52c83098607baeddfa5db03b283aba8b50284b599fed30188b49ff38d3e80bd85e32599f1b6d50cb3a5e7c70aafc4c1b109d0f3c49b03bac1c0bb039afbec890289c0f3bd4c000601ab0198e2b5289d9d9116b5a6bd0b000501ab01dfcda703000601ab018fbb72a2ff268bd522f8cf16edb30e000701ab01bb9f02000601ab01a922ed1f0cd506001a01ab01a5010100000d9f02000cdb2c89098607beb291daf503b3d0fcb4fb0285b0cad2fd0188f4f09fa33e9ded99ed25abc1c2db0cb995ebc90ab4b9bcbf09d5bbd4b503bc939495039cbec6e7028abed8f34f000501a50152bfdafb28b0a4df08000901a501e2a9e903000501a50193d59572d991269ddb22f8cf16f89d0f000701a501bcf102000601a501c722ed1f0cdb06001a01a5019e010200000d9502000ce52c93098603b6a7d8f4c50286fe9bdfc30189e0cbbe9d3ecee890d325c8f1d6e50cc2fb9cf70abcd1df8109dd899a8b03bef0caab039f8388d9028c90accd01a1c8eeb75380cec528d086e114c88e870ae2dcd905e6eed702f882810194c9ab73b3af26bbe522f8cf178aa30df49906fec303bfcf01f3fb7fe53ff922ed1e0ce50bcf0ae50983038101e701a5694d372321150f0b07050301130d94010200001b0404011201352024011403010101b80006140102031d13180571020518210901030102101100090d010cff02010400390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1487,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xe850200050601fd0100052001f902130205012f29020302012a07070508020102121500053a01f10100050601e70100050601e10100050601d70100050601d30100050601c10100051c01bd021503041137110d1e09030d0803010e050200000db71700050601b50100050601af0100050601a90100050601a70100050601a1010005060195020100000d8102210303020401010118150329040317010908060a080601011805022300450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1487,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 199 0xe870200053f01ff021308011810081e070a00050a010e0a180b0204030201010118050dfd020300000df90203164003040101260407021102040e2500053c01f10100050601e70100050601e10100050601d70100050601d30100050601c30100051e01bd02150402020219062a15010127090a0d0310050200000db71900050601b50100050601af0100050601a90100050601a70100050601a1010005060195020100000d81023804200c0c0902011816010109040301050101011405021f00450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block37 (.cons fangEightIntervalAt1381component_01Block38 (.nil)))
      23 1605 0xed50200050601cf0100050601c50100050601b3020200060685010100000e97020600170dca010602f001000bd12aff098614c7a79eb9dd09ac8699bd9306ed8d8a939f038ed7b394b101ef9aebbfb77da6b8a7a938fa99cc8722968fadd10bb2858f9b09c3b7acfd08ecc0dfdf0396bd8eff02f9c09ff501f3f1bc9901a1e4d6e951a5e9b324f9f5dd1695f9eb0bcec5f506eec6b30395b5fd018791ff7dc0f568fbf322fed122f8cf14ff9709c5b906bee1039793018b000601b6019520af220bd106001a01b601d30100050bfa010bd52b83098614ceb083a49109afa1bbd69f06efbad6b6db038fe0bec7b501efed8bf7d37dd1c39a8d398de4aee322a1efb5d50bb5fabcc709c6dad4b108efc6959b0397c8f1bb02fac2878901f4c5aabd01a29ca7cd51c1e3bf2586d091169dc9d70bd2c58906f0f4bf0396c1b10187c0bb7dec89699fff238ad522f8cf1586b309c8dd06bee103989f018a000601bd01a920af220bd506001a01bd01cd010103000607a1010ec502000bdb2b89098614d8fd9ac3df09b48aaefbf106f2ff88ebf50391ae8fd3fb01f0e8bccbfd7e9293c6a339ab94c2ed22b3bfc1db0bbbeac0c909cbcfcfbf08f48ea5b503999ac59502fc84e1e701f5c38ff301a2efe0e351ebdad12599d7df16a981b90bd8c3e706f4b9d1039892bf018886957eace769d691239cdb22f8cf15919d09cdd306bee10399f101e2c976d73ac720af220bdb019a001a01b601c401000602f101e72b95098614ee97c982fb09bddc95c79506fa87edd6a90394c9b1ed8701f2df9df4d17f93b49ecf39e5f4eb8122d6dfd9e70bc7cac8cd09d5b9c5db08fd9ec5e9039cbdecc902ff8a97a301f7bedadf01a496d38f52bfc8f525bfe6fb16bff0fd0be4c1a306fbc3f5039bb4db018991c97faea36ac2b523c0e722f8cf15a6f10180000701bb019d9502000601bb018320af220be706001a01bb01b101000502f301a102000bf32ba109861583b1f7c29709c7adfc92b9078190d2c0dd0397e4d4869301f4d5ff9da5018094d4f6fb3aa0d5939522f9fff1f30bd3aad0d109dfa3bbf70986aee69d039fe193fd03828fccdf01f9baa5cb01a5bdc5bb5393b79925e5f69716d6e0c10bf0bedf0782ce99039ed6f7018a9cfd0180afdf6baed923e4f322f8cf15bcc50186000701b801a0b902000601b801bf20af220bf306001a01b801a001020000000bfb2ba909861591c3c196ff09cde4c0c4d10785ebeb87d50399f6eaec9b01f5fac08ddd0180eaeadcc33ac7ead8cd2391c081fb0bdb95aba909e5ea8adf098cb9d19503a1f8d8f50384939b8701fae2829301a6ace78353cbabb125ffaaff16e680990bf8bd870787aab103a0eddf018af9f5018186876bf6f123fcfb22f8cf15cafd0189000701bb01a2d102000501bb013be720af220bfb07001a01bb0195010100000e8502000c872bb5098615a6ddefd69b09d7b6a78ff5078cf4cff289039d928d85a701f7f1a1b6b10181ec8bb4ef3b82cb80e123b4e09a870be6f5b3ad09efd480fb0995c9f1c903a59c80a9038798d0c301fcddccff01a7d3d9af549f99d526a5ba9b16fcefdd0c84bac3078eb4d503a48ffb018c85a9018287c36ce39524a18722f8cf15e0d1018c000701bf01a5f502000601bf01a320af220c8706001901bf010e8401020000010700810dfd02000c8d2bbb098615b1ab86f5e909dc9f9ab5c70790b982a7a3039edfde91ed01f8ecd28adb0182acdbe1853b9ffb94eb23c6b0a68d0bece5b7af09f4c8fc89099a9281e303a6edd4830388dbaba101fddbb2b501a8a792c554c990e726b8c1e91788a7bf0c8ab9a10791f9e703a5e189018ccb830182c8a16d99a724b38d22f8cf15ebbb0191000701e401a7c702000601e401c120af220c8d06001a01e401fc010200000a0301010a3e15010101180f080116010101120000000936172402022b11080201020c28000a01bf010c912bbf098615b8b3ebe09d09dfbabcced30792e6cecadf039fe8e9c4f101f9bef2c2f70182d7e6d3e93bb3c5f7c723d290ae910bf0dae4db09f7eca3bd099d97b79f03a7f9b6bf0389dd92b501feafa0d901a8dee3a954e58af326c59c9d178ff7ab0c8eb8b50794a7f303a6ecbd018cf9bf0182f3b56dbdb324bf9122f8cf15f2d70df49906fec303a8d301f3fb76d73cd520af220c910bcf0ae50983038101e701a5694d372321150f0b07050301130df7010101b500250101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block36 (.cons fangEightIntervalAt1381component_01Block32 (.cons fangEightIntervalAt1381component_01Block28 (.cons fangEightIntervalAt1381component_01Block25 (.cons fangEightIntervalAt1381component_01Block26 (.cons fangEightIntervalAt1381component_01Block27 (.nil)))))))
      19 968 0xea102120707040e0616021813020101310907060101011418001228010ea102010503020101181811040369081d1a0c010c12050200000e91021d000b07d6010906131107181101030101012e010d0109010101140000000603020218181863080a01220f030d080101122b000a07a1010be72ba109861583dddf90f709c7c1f187d907819f9fdafd0397eba5d7f301f4d9fd81c5018096dffadb3aa1cec3b522fac8dbd30bd3c2f3f109dfb7e2d708fd9ec5e9039fe7f69d02ff8a97a301f9beadab01a496d38f5394e4b925e6c4f716d78fe10bf0d7bf06fbc3f5039eddd7018a9f9d7faea36ac2b523c0e7239cdb15a6f109d7bf06bee1039d95018b000601bb018320af220be706001a01bb019f010100000e8f02000bf32bad098615998e81b7c309d19dd28dcd0788afab92c1039b89f0d9ef01f6d2dd9ca90181998694f73adcebc3d9239e8da8cf0bdfaf8dc509e9abeca30986aee69d03a38ecee103828fccdf01fbbbfc8701a5bdc5bb53e9a9ad268cfbc316ee96f50bfce1ab0782ce9903a283a3018babe10180afdf6baed923e4f3239cdb15bcc509e1ab06bee103a0b90195000601b801bf20af220bf306001a01b8018e01020000000bfb2bb5098615a7ae98a6cb09d7dae891c5078d8fb2e299039d9ea2db9701f7f8c883c10181eff4fbdf3b84a9c3f123b5e5dbf70be7a1f3fd09eff99dab098cb9d19503a5a8b4b90384939b8701fce585ef01a6ace78354a1d7a526a6cacb16fdc6ad0c84e7f30787aab103a49cab018c89b9018186876bf6f123fcfb239cdb15cafd09e7f306bee103a2d10192000501b8013be720af220bfb07001901b8010e8302000601b801872bc1098615bcdebacd9709e1b6c997b907949fbe99dd03a0bceddd9301f9f1a89ea50182f29b95fb3bbfc6c49523d9aaa8f30bf38e8dd109f9eda6f70995c9f1c903a8cf8cfd038798d0c301fee2d4cb01a7d3d9af54f69c9926cd81971794cdc10c90f1df078eb4d503a7c1f7018d95fd018287c36ce39524a187239cdb15e0d109f1df06bee103a5f501e2c976d73ca320af220c870197001a01b801f301000501b8010c8d2bc7098615c7b6cbe0bd09e6a4b9dab30797e7c3f5bf03a28c939e9101faedd8abd70183b3aea3893bdd9584a723eb8ccfb10bf9849abb09fee7abdd099a9281e303aaa2b99f0388dbaba101ffe1bbf901a8a792c555a0bed326e09cbd17a0918b0c96f6d50791f9e703a994dd018ddc9f0182c8a16d99a724b38d239cdb15ebbb0df4990785df03a7c701f5f776d73cc120af220c8d0bdb0ae50983038101e701a5694d372321150f0b07050301130deb010101b500230101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1483,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2403 0xc972bc1098615bbccb6c6d709e0f498e5f90793eee7c29d03a0a6ddccd301f9e484fae50182eba189bb3bbcb1f8d523d7b7c8b30bf2bd989109f9a9d0b709a1dfc7b903a8b8c5bd038b9fed9301fed5908b01a9b29cbf54f1dad926cafad71793b0810c909f9f0797ed8503a7abb7018d8ebd0183b4936df3c524d19722eccb15fdc10184000701bb01aaa502000501bb013cf320af220c9707001a01bb01f5010005049b01eb02000c9f2bc9098615c9d99192df09e7a8c1fcf10798c8b0b0f503a2b895fefb01fb888d98fd0183c19999a33be3b9ffed23eeefccdb0bfaa599c909ffedfebf09a7eab2b103aacfaa95038da3bbbb01fffcb2f301aaa1be8755a9bbd126e4a6df17a2cab90c989ae7079cc99d03a9c1bf018deb9501848abb6ebbdd24e99f22eccb168bf90186000701b201acbd02000601b2019b20af220c9f06001a01b201ea01000609f701a32bcd098609eac2d6c8ad079af594e8a103a3c0f2988f01fbda91a8890183ec95a1973bf6fe83b923facbceef0bfe999aa50a839095c309aaefe7ed03abdadcc1038ea5a2cf0280d084a701aad98eeb55c5ac8d26f0fce317aa97d50c9c98cb079ef7a903aaccc3018e99c10184b5cf6edfe924f5a322eccb1693957c000701ae01adc902000601ae01af20af210ca306001a01ae01e501000604b901ab2bd5098609f0f6ffdfa5079fceddd6f903a5d2aacab701fcfe99c6a10184c28db0ff3c9e868ad1249283d3970c86819bdd0a89d4c3cb09b0fad2e503adf1c1990390a8f0f70281f7a78f4b000601b1018896cb278aa8eb15eafac30bb8839d05cacefd13000501b1018ef6996fa881258dab22eccb16a1cd0f000701b101afe102000601b101d720af200cab06001a01b101db010100000dd702000caf2bd9098609f49194aae107a1fbc28ea503a6db86e3cb01fdd09dd5ad0184ed89b8f33cb1ca8e9d249ddfd5ab0c89f59cb90a8cf6dacf09b48088a103aefcf3c50391aad88b0282caf8c355000601da01a291cf2796feef15f284e70bbbddf905ccb6d913000501da018fa4c56fcc8d2599af22eccb16a8e90f000701da01b0ed02000501da013deb20af200caf07001a01da01d6010200000f0903213f03240304050d0404040e0000001d0118110a15100501011925080201011028000b09ec01bd2be7098609ffacdcb2f307aa98a1cfff03aab9c9bbd101ffefac8a97018683bbd4c93cf5f89ae724c6e1dcf10c97cb9efb0a98aeab9d09bed383b303b2e4e3df0394f181910284efd5b94b000501ae0150fd809d27c3abfd168ae8e50c000501ae01d2e1db03000601ae01c6df70cab725c3bd22eccb16c28b0e000701ae01b4d702000601ae01b122e1200cbd06001a01ae01c501000609e601c12beb09860a82c6f0feaf07acc58687ab03abc2a5d4e50280c1b099a30186aeb7dcbd3d89bc9eb324d2bddf850c9bbf9fd70a9bd0c2a109c1d8b8ef03b3f0968b0395f2e8a50285c3a6ed4b000601af0196fba127d082811691f3890b000501af01d4c9b703000501af0190f58b70eec325cfc122eccb16c9a70f000701af01b5e302000601af01c522e1200cc106001a01af01c1010009048601bb02000cc72bf1098607b0889cdaad03ad8faffac30281bcb6aff50186eef1e8ab3da6e2a3e524e487e2a30ca1ada0e10aa0c3e4e709c6a0c98903b5c1a1cd0397b5c3830286c0e0fb49000601af01bdf3e727e38387169cc2bf0b000501af01d7a58103000601af01bacd71a4d525e1c722eccb16d4910e000801af01b501000601af01e322e11f0cc706001a01af01ba010203000702d701b902000cc92bf3098607b19ecef68303add3de878d0281e5b8b7bb018784afeca53db0c4a5cb24e9f5e3ad0ca3a7a18f0aa294f0a909c7e3a3e703b686fae30397f6b6cd0286eac9d549000601a801caf1a927e9ae8916a087d10b000501a801d898ef03000501a80191d1e371b6db25e7c922eccb16d7df0f000701a801b7fb02000501a8013eed22e11f0cc907001a01a801b80100050899010ccd2bf7098607b3cbb3adaf03aedcbaa0a10282b7bcc6c70187afabf4993dc488a99724f5d1e5c10ca79ba1eb0aa5b787ad09cae8d9a303b792ad8f0398f89de10287be9b8946000501af0151e4ecad27f6848d16a791f50c000501af01da80cb03000601af01808f71dae725f3cd22eccb16defb0e000701af01b98702000601af018122e11f0ccd06001a01af01b301000905d401ad02000cd32bfd098607b78eca80b103b0a9c4c5ff0283b2c2dd990187efe680873de1aeaec925879be8df0cad89a2f50aaaaaa9f309cfb0e9bd03b8e3b8d1039abaf8bf0288bbd59749000601ab018be4f32889859316b1e1ab0b000501ab01dcdc9503000601ab01c5d17290f92685d322eccb16e9e50e000701ab01bad902000601ab019f22e11f0cd306001a01ab01ac010200000dab02000cd52bff098607b8a4fc9c8703b0edf2d2c90283dbc4e4df018885a484813deb90b0af258d89e9e90caf83a3a30aabfbb5b509d0f3c49b03b9a991e7039afbec890288e5bdf14f000601d80198e2b5288fb09507000901d801ddd08303000501d80192dce772a2ff268bd522eccb16edb30f000701d801bb9f02000601d801a922e11f0cd506001a01d801aa01020000030101170118080d02015a0c020d02310d090102140000002319300c04030302290c07010b010e2c000a03ee010cdb2c85098607bbe892ef8903b2bafcf8a70284d6cafbb10188c5de8fef3e88b6b5e1259ed3ed870cb4f1a4ad0ab0eed7fb09d5bbd4b503bafa9da9039cbec6e70289e2f7ff46000501a20152bfdafb28a2b19b08000901a201e0abcd03000501a20193a2a972d991269ddb22eccb16f89d0f000701a201bcf102000601a201c722e11f0cdb06001a01a201a301010000000ce52c8f098603b590e3b7990286a3d5a18f0189b194a3d13eb9a0bedf25bbf9f2b90cbed3a6930ab98491c509dd899a8b03bdd6db97039f8388d9028bb483c1460005019d015380cec528c288a5080009019d01e4eef3030005019d0194969773b3af26bbe522eccb178aa30f0007019d01bfcf020005019d013ff922e11e0ce507001a019d019901010000010700810d8502000cf92ca30986018b8880cb953f9af4d0db25f6c5fd9d0cd297a9df0ac9af84d909eca4a5b703c38fd6f303a48c8cbd028ed69ac501a1919dd35482b5d92981b6b914c183e30adf81fd05edf5bf02f780c50195fdf37d809726f7f922eccb17aeaf0df49906fc8f03c58b01f3a77fb940dd22e11c0cf90bcb0ae50983038101e701a5694d372321150f0b07050301130d84010201a000390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1483,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 206 0xe8b020100000e830800052701ff0213030201012a1e07080203011b18090602020201010216050dfd1c00056f01f70100050601ed0100050601e70100050601dd0100050601d90100052401c702020206020201010114011a0111671818180d04040202161900055301c30100050601bb0100050601b90100050601b50100052101af021a2e02180905031f130207050806010110050dad020300000dab1c00052001a50241300710110303020403181c09070201010112050200000d9b020100000d8502012300450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1483,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 201 0xe8d020100000e830800052701ff0204020202010102020118070c0548400701301104030116050dfd1c00056901f70100050601ed0100050601e70100050601dd0100050601d90100052201c70204150a1602180d040718070a07090304050201011600065101c30100050601bb0100050601b90100050601b50100051d01af020303190b21041107370c02040c050dad020300000dad1800052201a502010204030201180115030d0b5e13042c010f0e0214050200000d9b020100000d8502012500450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block42 (.cons fangEightIntervalAt1381component_01Block43 (.nil)))
      24 1764 0xedf0203000501f401050601d50100050601cb0100050601b90100050601a7020100000e9d020109001d0efa010bcf2af9098614bcda879a8f09a79da697c106e9c8d7de85038d89e287eb01ee9fbaeb8d7ce5e7fb9338dce9b7fd2284bfa1cb0bac958b9909bec2b1ef08eafe85810394ebbba502f8ffacab01f2f3d6e301a1c8eeb750fbf2a124e6ee8f168ac2890bc8c79706edafad0393e4ef0186cca57dabab68e9ed22f8cf22eccb14fbc909c3e706bee10396cd018a000601b9018b20af220bcf06001a01b901dd01000508df01db02000bd12afb098614c09d9ded9109a8eab0bd9f06eadf89f9db038dce9094b501eec8bcf2d37cfba5ff8d38e6cbb9e3228aada2d50bae8f8bc709c093bdb108ecc0dfdf0395b194bb02f9c09ff501f39dbfbd01a1e4d6e95189eabf24ed9991168ea8d70bcac68906eec6b30394aab10186e3bb7dc0f568fbf322fed122eccb14ff9709c5b906bee103979301e2c976d73a9520af220bd10199001a01ba01da01000804b001000bd52aff098614c7a3cb939509ac84c588db06ed8beeb187038ed6ecadc901ef9ac181df7da6a2878138fa8fbdaf229689a4e90bb2838ca309c3b5d4b508efc6959b0396bcc6e702fac2878901f3f190f101a29ca7cd51a5dafb24f9ef951695f5f30bcec3ed06f0f4bf0395b5b5018791e77dec89699fff238ad522eccb1586b30182000701bd01989f02000601bd01a920af220bd506001a01bd01d3010103000702f601cb02000bdb2b85098614d1ed8f8c9b09b0ebe3f9f506f0cf8584890390a3f6d3a701f095c798b17de6dc92ef3997b5c2e122a7d3a8870bb7f18dad09c8a8f6fb08f48ea5b503988dd2a902fc84e1e701f4eecaff01a2efe0e351cfc3d5258cf09b16a1a9dd0bd4c0c306f4b9d1039785fb0187d7a97eace769d691239cdb22eccb15919d0184000701b90199f102000501b9013ac720af220bdb07001a01b901ca01000505ea01b902000be72b91098614e78096fea709babaa1dca906f7d5b2aa8d0393be8b9ee301f28bd3c5d57ee7d0aacb39d281cdc522cae7aec30bc3cd8fc109d28fbc8708fd9ec5e9039bafe9ad02ff8a97a301f6e9bf9b01a496d38f52a3958925b2f2a716b891b10be0b9ef06fbc3f5039aa7870188e2ad7faea36ac2b523c0e722eccb15a6f10184000701be019d9502000601be018320af220be706001a01be01b801020000010700810ea702000bf32b9d098614fc939ef0b309c488dfbedd06fedbdfd0910396d89fea9f01f481dff2f97fe8c4c2a73a8ccdd8a922edfbb4ff0bcfa991d509dbf681930986aee69d039ed280b103828fccdf01f8e4b3b701a5bdc5bb52f6e6bd25d8f4b316cef9850becb39b0782ce99039dc8930189edb10180afdf6baed923e4f322eccb15bcc5018f000701b801a0b902000601b801bf20af220bf306001a01b801a60100050683010bfb2ba50986158a9ff9bcbb09cabd88d5d50783b5a8bee90398e9d89cc701f5a5e891910180bebcd28f3ab3d5dfc12385b3b9a70bd791938d09e2baaf9b098cb9d19503a0e8e5890384939b8701fa8bd69f01a6ace78353aec7b525f2a0bb16de93bd0bf4aee30787aab1039fde9b018aca89018186876bf6f123fcfb22eccb15cafd0183000701bb01a2d102000501bb013be720af220bfb07001a01bb019b010100000e8b02000c872bb10986159fb381aec709d48bc6b889078abbd5e4ed039c83ece88301f79bf4beb50181bfb0e9eb3aeea1eaa523a8c7bfe30be2ed95a109eca0f4a70995c9f1c903a48afc8d038798d0c301fc86cabb01a7d3d9af548298e92698a2c716f4fb910c80a88f078eb4d503a2ffa7018bd58d018287c36ce39524a18722eccb15e0d1018c000701bb01a5f502000601bb01a320af220c8706001a01bb018a010200000e8302000c8d2bb7098615a9fcc5a7cd09d8f2e5a9a3078dfeecb7ef039dd0f78de101f896fad5870181ffeaf5d93b8bc7efd723ba91c3810be8db96ab09f19496ed099a9281e303a5dc87cf0388dbaba101fd8484c901a8a792c554ac81c326aba3cd1780aefb0c86a4e50791f9e703a4cfed018c9acf0182c8a16d99a724b38d22eccb15ebbb0df49906fc8f03a7c701f3a776d73cc120af220c8d01a1001901d5010e82010200001d02020201090f2f013017010b06020203011219000701c0010dfd02000c912bbb098615b182f2cdd109dc8cf9f4df0790abd0ef9b039ed9d3a6f501f8e8fee4930182aae6fdcd3b9f8bf3a323c5edc5950beccf978709f4b6adf1099d97b79f03a6e7b9fb0389dd92b501fdd7d5fd01a8dee3a954c7f1ff26b7f9d11787fc970c8aa2c90794a7f303a5daf1018cc8fb0182f3b56dbdb324bf9122eccb15f2d70df49907a69d03a8d301fee57fb93cd520af220c910bcb0ae50983038101e701a5694d372321150f0b07050301130dfc010201b900290101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1481,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2232 0xc9f2bc7098615c5fcb3b1e509e5cfe8e88b0797a9bbe5f703a1eff8a2d901fadce1e1cf0183aabfb3913bd991979f23e8d78df90bf89d84d309fe91878509a7eab2b103aa85d7d7038da3bbbb01ffd09b8101aaa1be87559adeab26ddcde5179ec8a30c968dbd079cc99d03a8f885018dd2d701848abb6ebbdd24e99f22e6c9168bf90184000701b101acbd02000601b1019b20af220c9f06001a01b101ed01000504c201e902000ca32bcb098609e8e9b6ccdf0799d5eca79b03a2f8bceef501fbaed7dc930183d5b485cd3becd1eba323f4b18d950bfc90af870a81b2d5f109aaefe7ed03ab90f1fb038ea5a2cf0280a3ddfd4f000501b5014fd4a0c326eaa1d115dce5fb0bb0cde505c684e714000601b50180fb6edfe924f5a322e6c91693950e000701b501adc902000601b501af20af200ca306001a01b501e801000904c201df02000cab2bd3098609ef9cd29687079eaecda9e303a589c687ad01fcd2c3d19b0184ab9daac53c93d393ab248be58bcd0c83f783ef0a87f5f3c909b0fad2e503ada7a6c30390a8f0f70281cae3f54f000601dc018896cb2783c9a915eafac30bb8839d05c9d3cf13000501dc018eddc36fa881258dab22e6c916a1cd0f000701dc01afe102000601dc01d720af200cab06001a01dc01de010200000603011b151857140f01320a07060e0000001501030301311206050e021b0b0d10030501122a000b09ee01af2bd7098609f2b69ffadb07a0dafdeb8703a6928ad3c901fda4b9cbdf0184d691fd813ca793e7af2497bf8ae90c87eaaea30a8b97c2b509b48088a103aeb2c0e70391aad88b02829ea6f14b000601b101a291cf27909d9515f284e70b000501b101cbbb8303000501b1018f8be76fcc8d2599af22e6c916a8e90f000701b101b0ed02000501b1013deb20af200caf07001a01b101d901000509e801c902000cbd2be5098609fdcff09b8107a8f6a7cfc503a9effadeab01ffc396b8cd0185ecaa9dd33cebb68dbd24c0ba888b0c95be82d90a96cd96af09bed383b303b299dce50394f181910284c2d1a34f000501b50150fd809d27bcc2cf168ae8e50c000501b501d1e4f903000601b501ade570cab725c3bd22e6c916c28b0e000701b501b4d702000601b501b122db200cbd06001a01b501c8010203000702dd01c502000cc12be909860a80e9bdffd507aba2d890e903aaf8bfaac70280958cb3910186979ef08f3cfef6e1c124cc9487a70c99b1ad8d0a99eee59b09c1d8b8ef03b3a4f7890395f2e8a5028596949f4f000601a80196fba127c996bb1691f3890b000501a801d3ccad03000501a80190dc8970eec325cfc122e6c916c9a70f000701a801b5e302000601a801c522db200cc106001a01a801c4010006048201c72bef098607aee5a0f2df03acc5a69cf102818ffdaaf70186d7cdebe93d9c97dfc724dddb86910c9f9eacdb0a9ee19bbd09c6a0c98903b4f5debf0397b5c383028693b8d945000601af01bdf3e727dc949d169cc2bf0b000501af01d6a7bb03000601af01a1bf71a4d525e1c722e6c916d4910e000801af01b501000601af01e322db1f0cc706001a01af01bd01010000010700810dbb02000cc92bf1098607affbb993b103ad89c8c2ff0281b8f8a8990186ed8895873da5f889c924e3c885df0ca19881f50aa0b282f309c7e3a3e703b5bbabd10397f6b6cd0286bd9a9753000601ab01caf1a927e2be9316a0870a000602d301d79b9503000601ab01b8d171b6db25e7c922e6c916d7df0e000701ab01b7fb02000501ab013eed22db1f0cc907001a01ab01ba010200000db702000ccd2bf5098607b2a7e9d4d503ae928d8f9b02828aeea2dd018797fce7c33db9b8ddcd24efa284fb0ca58baca90aa3d3d1df09cae8d9a303b6c6c5f50398f89de1028790dd934f000501a80151e4ecad27ef91ff16a791f50c000501a801d982c903000501a80191e6f571dae725f3cd22e6c916defb0f000701a801b98702000601a8018122db1f0ccd06001a01a801b601000604ab01d32bfb098607b5eab2b6cb03afdef481c5028385df9ac30187d8abe39d3dd6d9dbd32580e983e50caaf8abf70aa8c6888109cfb0e9bd03b897adab039abaf8bf02888e81cd45000601d8018be4f328828fe107000901d801dbddd703000601d801acab7290f92685d322e6c916e9e50e000701d801bad902000601d8019f22db1f0cd306001a01d801af010100001f041405182704040118170607070101030112000000270402020115031805131502011e1219102c000a0592010cd52bfd098607b780cad79d03b0a396a7d30283aeda97e50187ede68cbb3de0ba85d52586d683b30cacf281910aaa96efb709d0f3c49b03b8dcfabd039afbec890288b7e38b46000601ab0198e2b52888b9d707000901ab01dcd1b103000501ab0192c3bd72a2ff268bd522e6c916edb30f000701ab01bb9f02000601ab01a922db1f0cd506001a01ab01ad010100000da702000cdb2c83098607bac393b99303b1effd99fd0284a9cb8fcb0188ae9588953dfddb83db25989d829d0cb2df80df0aaf89a5d909d5bbd4b503baade1f3039cbec6e70289b587c54f000501a20152bfdafb289bb7b908000901a201dfacbf03000601a20188f372d991269ddb22e6c916f89d0e000701a201bcf102000601a201c722db1f0cdb06001a01a201a601020000000ce52c8d098603b4c5a8d8c30285f6b281f5018999b8d6ab3eaebcd5e525b5be80a30cbcbfaae10ab79daae709dd899a8b03bd89e3cd039f8388d9028b85eefb4600050196015380cec528bb8987080009019601e3ef8103000501960193fccd73b3af26bbe522e6c9178aa30f0007019601bfcf0200050196013ff922db1e0ce507001a0196019b0100050196010cf92ca10986018aeffff2d73f8ffff9f925effffcaf0ccffffee50ac7c5b58309eca4a5b703c2c1e78103a48c8cbd028ea7bde701a0f5b5a15482b5d928faaca314bdbed10add94cf05ecf48502f6bfe70195e4817ceacd26f7f922e6c917aeaf0df49906faf503c58b01f2fd7fa340dd22db1c0cf90bc90ae50983038101e701a5694d372321150f0b07050301130d870101019300350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1481,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 182 0xe8f020005060187020100000e810700052001f9023e1a0602013401010b010103030201010101121500052601ef0100050601e90100050601df0100051a01db020c0438095f4c0d01050203010c0f00054c01cb0100050601c50100050601bf0100051c01bd020205020231018d231017020a050dbb020300000db71700050601b10100051e01af020908070f212108050101180a0c010d0d10050200000da719000506019d020100000d8902010900450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block46 (.nil))
      27 2104 0xee702000bcb2af3098621fe9bc5b78f14b290c3a18909a2b687a6a706e685c18b83038bbcd7e28d01eda4b4d4bb7ca5adefa538bfc3b2cb21f2f59ead0ba6a78a8f09b9cf8fa908e7f8cfc503939aafe302f7fdc59701f1f69cd501a1919dd350d289c724d3ed8915ff8e9f0bc2cac106eb81a1039294a9018686e37d809768c5e122eccb22e6c914f4ad09c0c306bee10395c101e2c976d739f720af230bcb01a0001a01cf01e60102000004111c1a0f0701020101011830010e140008038b01e102000bcf2af7098614b995d4e4f509a5cfd58afb06e8b1f1cca7038cc59caea901edf6aaceff7cd0a2c1e138d38486cf21fecf9dc90baa9ab4c309bcf0de9508eafe85810394a5ca8702f8ffacab01f2c9dfd101a1c8eeb750edf59b24e0c0f51686da930bc6c7cd06edafad03939f950186b5877dabab68e9ed22f8cf22e6c914fbc90184000701b60196cd02000601b6018b20af220bcf06001a01b601e001000508f1010bd12af9098614bcd89dc6eb09a79cbbfda506e9c889ecf9038d89bed4b701ee9fa5cca17ce5dceaff38dce4b0d12284bc9d970bac9489dd09bec1c5cb08ecc0dfdf0394eb979902f9c09ff501f2f3c18f01a1e4d6e950fbeb8524e6eaeb168ac08d0bc8c69306eec6b30393e4cb0186cc997dc0f568fbf322fed122e6c914ff970181000701d501979302000601d5019520af220bd106001a01d501dd010100002b05181818090602020203180f0202020e0a0301141a00070bf3010ed702000bd52afd098614c3ddaf8ad709aab689e1f906ebf4baae9d038e9283a0d301eef19bc6e57d90d1bdbb38f0a584d52290969cb30bb087b49109c1e394b708efc6959b0395f6b1bd02fac2878901f3c7848b01a29ca7cd5197d6d924f3bed716928c810bccc39f06f0f4bf0394efb70186fabd7dec89699fff238ad522e6c91586b30185000701ba01989f02000601ba01a920af220bd506001a01ba01d6010203000604a701000bdb2b83098614cea589b0b909af9cbeb8f706efb7839093038fdeea92fd01efec8cbecb7dd180b995398dc682db22a1dd9b9d0bb5f4b3df09c6d5cad908f48ea5b50397c798f302fc84e1e701f4c4a8c501a2efe0e351c1b8972586bcb9169dbdef0bd2bef106f4b9d10396bfd90187bff37eace769d691239cdb22e6c915919d0182000701b60199f102000501b6013ac720af220bdb07001a01b601cd01000601b601e72b8f098614e3b4bdfbfd09b8e9a7e6f306f6bc94d3ff0392f8b7f7d101f1e1eeae977ed1deb0c939c887fee722c4eb98f10bc1ceb2fb09d0bab79d08fd9ec5e9039ae8e7df02ff8a97a301f6bef1b901a496d38f5294fb9325acb7fd16b4a1cb0bdeb69506fbc3f50399e09d0188cadf7faea36ac2b523c0e722e6c915a6f10180000701b7019d9502000601b7018320af220be706001a01b701bb01000504ae010bf32b9b098614f8c3f2c7c109c2b69194ef06fdc1a697eb03969285dca501f3d7d09de37fd2bca7fd3a82c9faf322e7f996c50bcda8b29709da9fa3e10986aee69d039e8ab6cb03828fccdf01f8b9baad01a5bdc5bb52e8be8f25d2b3c116cb85a70beaadb90782ce99039d80e10189d5cb0180afdf6baed923e4f322e6c915bcc50182000701bf01a0b902000601bf01bf20af220bf306001a01bf01a901010000010700810e9f02000bfb2ba309861586ce95cf9909c8e9acde9707829a879ab30398a38ef4dd01f4fbbc92eb0180a8a5ccf53aa9cba2fb22ffad94fd0bd58f86ff09e0e2c1b9098cb9d19503a0a0eb930384939b8701f9e0c0a501a6ace78353a095b725ebdb9916da9d8f0bf2a7d10787aab1039f96b9018ab293018186876bf6f123fcfb22e6c915cafd0190000701b801a2d102000501b8013be720af220bfb07001a01b8019e01020000000c872baf0986159bddca9add09d2b6968c9307899f98de9f039bbcdcd9b101f6f19e82b70181a983c4a93ae48d9f8723a2bb92d10be0e9869b09eac7adfd0995c9f1c903a3c2b9ff038798d0c301fbdb899901a7d3d9af53f3d8b32691d6dd16f180eb0bfe9ef5078eb4d503a2b6fd018bbcff018287c36ce39524a18722e6c915e0d10189000701b801a5f502000601b801a320af220c8706001a01b8018d01000601b8018d2bb5098615a6a5a4c0bf09d79ccae391078ce1e1c095039d89c3cbdb01f7ec8efa9d0181e9b2c0833b81ae9d8d23b48291bb0be6d685e909efb9e49f099a9281e303a593a1b50388dbaba101fcd8add301a8a792c5549db9f126a4d4bf16fcb2d90c849ac70791f9e703a4879f018c82b50182c8a16d99a724b38d22e6c915ebbb0182000701b801a7c701f2fd76d73cc120af220c8d0e001901b8010e85020005039e010c912bb9098615adaab684ab09dab698c7e5078f8e9281b9039e928897f701f8be84f4e1018294a792bf3b94eef19123bfdc90d70beac9b09d09f2dbb38b099d97b79f03a69ebbd90389dd92b501fdabf0cf01a8dee3a954b9a5c526b1a8ab1783fecd0c8897d30794a7f303a5928b018cb0d90182f3b56dbdb324bf9122e6c915f2d70183000701e601a8d302000601e601d520af220c9106001a01e601ff01010000040118161a1503080221020f01050401010112000000140202203904010215220c0104010e2a000a01bf010c972bbf098615b7f290aa8d09df9ccd9ee30792d0dae3af039fdeef8aa101f9b8f5ecc70182d4d68e993bb28fef9723d1a38fc10bf0b6afeb09f7cde9ad09a1dfc7b903a7efa38f038b9fed9301fea9958901a9b29cbf54e3878326c4a68d178fb0bb0c8e93a50797ed8503a6e2ad018cf68f0183b4936df3c524d19722e6c915fdc10df49906faf503aaa501f2fd7fa33cf320af220c970bc90ae50983038101e701a5694d372321150f0b07050301130df7010101b5002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1481,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 209 0xe8f020005060187020100000e810700052001f9020e04020203230b2b050109250c0701060101121500054101ef0100050601eb0100053b01e1021707120f2e03010302012f0101100104030112050ddf1800054301db02070e0102081045033009020204041000084f01cb0100050601c50100050601bf0100051f01bd021902020713012c04111f150313060e050dbb020300000db71a00050601b10100051e01af02021b0b0d2605021a011701020e05030110050200000da919000506019d020100000d8902010900450101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block48 (.cons fangEightIntervalAt1381component_01Block47 (.cons fangEightIntervalAt1381component_01Block49 (.nil))))
      18 144 0x9780112040d0e180720071021011008010e0f00117a010501010a0e10080a1b040601121b03100601021414003b76010ee90200052101e302170217100a17011106012a03030f020810050ee11600052101df0100052101d902040d04032325130202310c060102030110050ed7020300000ecf1c00050601bd0100050601ab020100000e9f02010900210101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1471,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2512 0xe8702000c972bb5098615a5aed19b9b09d6e6d3baf5078cba9b8989039cf7c6bea701f7e1aaa5b10181e3dfa5ef3afee5bfe123b2bcf3870be694a6ad09ef82e5fb09a1dfc7b903a580f7a9038b9fed9301fccdadff01a9b29cbf5499e4d526a2ff9b16fbb2dd0c83d7c30797ed8503a3f4fb018bfca90183b4936df3c524d19722c8bf15fdc10187000701bb01aaa502000501bb013cf320af220c9707001901bb010e8601020400070e8401fd02000c9f2bbd098615b3acdecd8309dd94ab808d07918ef4ef81039f86e3d5af01f98488cce90182b8feb4b73ba5c58c9923c9dcd48f0bedf49c8509f5c0b1e309a7eab2b103a795bba1038da3bbbb01fdf3a3c755000601d101baa5bf26bc918315d5dbd70b000501d101bfb9a503000501d1018cd8a16ebbdd24e99f22c8bf168bf90f000701d101acbd02000601d1019b20af210c9f06001a01d101fc01020000190301171e14110402011815030c090201011218000712fb010df702000ca32bc1098615baabe5a5f709e0ab96e2d90793b9a1e1fd03a08eb2a0f301f9d5b7e0c50182e3cdfbdb3bb8f4f2b523d5acc4d30bf1e496f109f8df97d709aaefe7ed03a89fdd9d038ea5a2cf01fec69eab56000501b1014fd4a0c326c8d9f715dce5fb0c000501b101c19f9103000601b101869d6edfe924f5a322c8bf1693950e000701b101adc902000601b101af20af210ca306001a01b101f601000506f301ed02000cab2bc9098609e6d8eea7f107988dfbc7f503a29dcfb7fb01faf89687fd0183b8ed8aa33bdfd4beed23eccca5db0bf9c48cc909ff9ce3bf09b0fad2e503aab4a1950390a8f0f701ffec93f34f000601ae018896cb26e1ebdf15eafac30b000501ae01c4eae903000501ae018de2956fa881258dab22c8bf16a1cd0f000701ae01afe102000601ae01d722bd200cab06001a01ae01ec0100060ca101af2bcd098609e9efda8abd079ab8a8baf103a3a59e83bf01fbc9c59bd90183e3bcd1c73bf384a58923f89c969f0bfdb487b50a82bbc9b309b48088a103abbec3910391aad88b0280bf8ed74b000601b101a291cf26eeb4d315f284e70b000501b101c6d0d503000501b1018e90916fcc8d2599af22c8bf16a8e90f000701b101b0ed02000501b1013deb22bd200caf07001a01b101e701000502e301d702000cbd2bdb098609f4ffd3a3c707a2ccc5cda303a6fff18bed01fde6aaa0db0184f8d38b853cb6ebcaeb24a0f3e08d0c8afbf5af0a8de7ae8909bed383b303afa2ba830394f181910282e1bcb54f000501b20150fd809d279ab3e9168ae8e50c000501b201ccf58f03000601b201b18370cab725c3bd22c8bf16c28b0e000701b201b4d702000601b201b122bd200cbd06001a01b201d601000a049401c12bdf098609f896bf869307a4f6f2c09f03a887bfd7b101feb7d9b4b70185a3a2d2a93cca9bb18724acc3d0d10c8eebf09b0a918693fd09c1d8b8ef03b0acdbff0395f2e8a50283b4b7994b000601b10196fba127a6fcdd1691f3890b000501b101cedafb03000501b1018fdeff70eec325cfc122c8bf16c9a70f000701b101b5e302000601b101c522bd200cc106001a01b101d10100050be701cb02000cc72be5098609fcf8e0da8507a8b6b5ecd903a9d2f5c8d701ffb1e092810185e399fd9f3ce7a38ab124bdfbb9b70c94d3e8bd0a95f4aceb09c6a0c98903b1fc8ef90397b5c3830284b0efaf4f000601b101bdf3e727b9ea8b07000901b101d1b3dd03000601b101a3f971a4d525e1c722c8bf16d4910e000801b101b501000601b101e322bd200cc706001a01b101ca01000505b401c902000cc92be7098609fec496cbab07a9cbcca69703aa96dceeb901ffdab7dbef0185f8c1e0f13cf0fafdbf24c3e3b1d90c96cbe5f30a97c3dfe509c7e3a3e703b2c19ff70397f6b6cd0284daace14f000601ac01caf1a927c08ec507000901ac01d2a6d303000601ac01baf771b6db25e7c922c8bf16d7df0e000701ac01b7fb02000501ac013eed22bd200cc907001a01ac01c8010203000602d401000ccd2beb098607abf5f9999303ab9eabb9fd0280abe6efcb0186a391a8953d84aae3db24cfb3a29d0c9abbe0df0a9ae2c5d909cae8d9a303b3cbc1f30398f89de10285ada7c547000501a80151e4ecad27ccd7b908000901a801d48cbf03000501a80190e8f371dae725f3cd22c8bf16defb0f000701a801b98702000601a8018122bd1f0ccd06001a01a801c301000605a901d32bf1098607afb5bcc5cd03ace9e1aba30281a5edcd950186e388d38b3da1b2bd8524e0eb8b830ca0a3d9810a9fd0dec709cfb0e9bd03b59af4ed039abaf8bf0286a9dfdb45000601af018be4f327dfc4e707000901af01d6e5a103000601af01aded7290f92685d322c8bf16e9e50e000701af01bad902000601af019f22bd1f0cd306001a01af01bd01010000010700810dbb02000cd52bf3098607b0cad2ff8b03adadc8d1850281cec597830186f8b0b6dd3dab8ab09324e6d383a50ca29bd6b70aa1a091c109d0f3c49b03b5e085eb039afbec890286d39d8d53000601ab0198e2b527e5e9a107000901ab01d7d89703000501ab0191c4eb72a2ff268bd522c8bf16edb30f000701ab01bb9f02000601ab01a922bd1f0cd506001a01ab01ba010200000db502000cdb2bf9098607b48a96abc503aef8fec2ab0282c8cbf4cd0187b8a7e1d33dc89289bd24f88aec8b0ca883ced90aa68eaaaf09d5bbd4b503b7afb8e5039cbec6e70287cfd5a3019feaaba752bfdafb27f8d6cf5c000901a701dab0f903000601a70189e572d991269ddb22c8bf16f89d0e000701a701bcf102000601a701c722bd1f0cdb06001a01a701b401020000000ce52c83098607b9f486cafb03b1cc82ff9502849481e5f30188a2eed3ed3df8c9c983259592c5b50cb1dbc1e70aae9ba99109dd899a8b03ba898ddb039f8388d902899f889d78c8a6d3500005019b01988cf1030009019b01deefc7030005019b0192fcdb7bfedb26bbe522c8bf178aa30f0007019b01bfcf020005019b013ff922bd1f0ce507001a019b01a9010006019b01f92c9709860287aaedc8bf0189f7fcb8a13ed9b8c88f25cfa1f8890cc58ba8830abeb5a6d509eca4a5b703bfbcb7c703a48c8cbd028cbdee917a84ec9f3d0005019501d6f9b5030009019501e7ece303000501950194e2c77bfedb26f7f922c8bf17aeaf0f0007019501c58b020006019501dd22bd1d0cf906001a0195019301010000000cff2c9d0986018ab7f3e3973ef6c0a1b925e0d9e0ef0ccaf3a0a50ac3a3bfc309f0ecb5d103c18beac103a5cee79b028dbaa6a77abdb4a94acb9cdf28e9e6e314abe4f70ad3f1e905eac5c502f3fc910195a7c17bfedb2789ff22c8bf17b9990df49906f4f303c6dd01f1ab7eb540fb22bd1c0cff0bbf0ae50983038101e701a5694d372321150f0b07050301130d8d010100000d890203040c0c010309540211190501020e050201ae00410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1471,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 160 0xe91020100000e890800050601fd0100052101f9021105011907030e210602031c1811040410050df71600054f01ef0100050601e90100050601d90100050601d30100050601cd0100050601c90100050601c50100050601bf0100052501bd0202020514181305090802020219150f080201010114050dbb020300000db52000050601ab01000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block51 (.nil))
      24 2118 0xefb02000bc92ae7098621db81ede3f3149d818ed5c50998e99df8ab06df80afc7970388a389fdb901ebaed2e4ef7ba4cff7f1388581b6bf21cfe7a0d90b9acd8af309afeaa2e508e6b5f4e7038ff8e0f702f7bcd1cd01effbd3e101a0f5b5a14ffec6cb24adf1c515e8aac30bb6d39d06e9ea9b038ef3e50184fbf77ceacd68b3db22e6c922c8bf14f0df09bef106f4f30394fb0194000601c001ed20af230bc906001a01c001fa0102000001070081000bcb2ae9098621e0ebde83a914a0c0d281ff099ab4d3e9d106e095c680d50388e6f1a39b01ebd7aaaedd7bb9f7dbc3388ed9a9cd21d5cf98fb0b9cc588a909b1b9d5df08e7f8cfc50390bdf1f502f7fdc59701f0a5919301a1919dd3508cb0b124b495ff15ec8d990bb8d08706eb81a1038fb8df018592f57d809768c5e122eccb22c8bf14f4ad09c0c306f4f30395c1019a000501bf0139f720af230bcb07001a01bf01f70100050ae901f102000bcf2aed098621ecbfbec29514a7bfd8daf3099dcbbfcc9d06e2bff2f3d10389eebfeedf01eca8d9c2b97be4c7a2e738a2898fe921e19f89bf0ba0b5839509b4d8bbd308eafe85810391c893f102f8ffacab01f0f88bf701a1c8eeb750a883fd24c0def315f3d2c50bbcc9db06edafad0390c2d30185c0f17dabab68e9ed22f8cf22c8bf14fbc909c3e706f4f30396cd0193000601f4018b20af230bcf06001a01f401f001020000020131180903030301030101260302020101010d0801010218000000400303011504181d0e0302181502170101011234000b04ce01d12aef098621f2a9aee1cb14aaff9c87ad099f96f5bdc306e3d589ad8f038ab2a794c101ecd1b18ca77bf9ef86b938abe182f721e78781e10ba2ad80cb09b6a7eecd08ecc0dfdf03928da4ef02f9c09ff501f1a1c9a901a1e4d6e950b5ede324c783ad15f7b59b0bbec6c506eec6b3039187cd0185d7ef7dc0f568fbf322fed122c8bf14ff9709c5b906f4f3039793018f000601b6019520af230bd106001a01b601ed01000601b601d52af3098614b1fea2e0a109a2ade1a08f06e5ffb6a08b038bb9f5e08501eda2e0a0837ca4becddd38bf90e99321f2d6f2a50ba69cfbb709b9c6d4c108efc6959b039397c6eb02fac2878901f1f4c48d01a29ca7cd50d1c1af24d3cca115fefac70bc2c09906f0f4bf039291c1018685eb7dec89699fff238ad522c8bf1586b309c8dd06f4f303989f0189000601b601a920af220bd506001a01b601e7010006039201db2af9098614bcbcece5cf09a79082f48106e9bef9ccc5038d85abd1ab01ee9ce6fdcd7ce4b5f8d338dc98c2bd22848edb8b0bac84f3d909beb4edaf08f48ea5b50394e6f9e502fc84e1e701f2f0fca301a2efe0e350fafee124e6b9cf168aa2c90bc8b6d706f4b9d10393e0af0186cae57eace769d691239cdb22c8bf15919d09cdd306f4f30399f10189000501dc013ac720af220bdb07001a01dc01dd01010000110e02212a15031817010b0107060e0000001b0204151818061215340a22000a08dc010be72b85098614d1ba80f0ab09b0d4c69be506f0be80a5b903909c97b3f701f090f4b8e17de4a4cebf3996a7f59122a6feacd70bb7d4e49d09c8919f8b08fd9ec5e9039885dfd902ff8a97a301f4e9eccf01a496d38f51cdf9c5258c94ab16a0f2cd0bd4a3d306fbc3f50396fe8b0187d4d97faea36ac2b523c0e722c8bf15a6f10181000701b7019d9502000601b7018320af220be706001a01b701cb01000601b701f32b91098614e6b794fb8709ba9989c3c906f7bd86fead0393b38396c301f28581f3f57ee493a4ab39d0b7a7e522c9edfea30bc3a4d4e109d1edd0e70986aee69d039ba4c5cd03828fccdf01f6e2dcfb01a5bdc5bb52a0f4a925b1ef8716b7c2d10be090cf0782ce99039a9be70188decd0180afdf6baed923e4f322c8bf15bcc50181000701b701a0b902000601b701bf20af220bf306001a01b701b901010000000bfb2b99098614f4b5a2acef09c0c6e188e106fc91e0e4a50395c2a0adcb01f3a7e09bad7fb9b2b2f339f796f49d22e18ddfab0bcb84cab909d8ab9ccf098cb9d195039db989c50384939b8701f888d2c301a6ace78352d89bc125cb80ef16c6cda90be883f70787aab1039cafcf0189bac5018186876bf6f123fcfb22c8bf15cafd0188000702f601a2d101f1ab76d73be720af220bfb0e001a01bb01ad010100000e9d02000c872ba509861589b2b6b7cb09ca8ba4b0c5078390e7bd990398d98c909701f59bedd6c10180b9a188df3ab1a6a6f12383fdb0f70bd6d4bafd09e287ceab0995c9f1c903a0d7efb9038798d0c301fa81c2ef01a7d3d9af53ab96a525f0dbcb16dd9dad0bf3f0f3078eb4d5039fcdab018ac4b9018287c36ce39524a18722c8bf15e0d10df49907a09b03a5f501fd937eb53ca320af220c8701a1001a01bb019c01000501bb019502000c8d2bab09861593f180bcf909ceedc684b70786d0aae9d3039aa4c281bd01f695f4b48b0180f998b3d53aceae809b2395b599dd0bdcbcb39f09e6f5e799099a9281e303a2a7a2b30388dbaba101fafdfb8501a8a792c553d4d3d72683c8f916e8c5af0bf9e7b10791f9e703a19c99018b89b30182c8a16d99a724b38d22c8bf15ebbb0186000701bb01a7c702000601bb01c120af220c8d06001a01bb0194010200000e8f02000c912baf0986159af08795ed09d284b1e7830788fad7dccf039bac90cd8101f6e7a3c7e70181a3e7faf93ae1dde6b723a1858aa10be0acae8b09ea94cd8d099d97b79f03a3b1c4af0389dd92b501fbd0f5e901a8dee3a953f0a7a3269091ed16f08adb0bfde1850794a7f303a2a68d018bb7af0182f3b56dbdb324bf9122c8bf15f2d70df49906f4f303a8d301f1ab7eb53cd520af220c910bbf0ae50983038101e701a5694d372321150f0b07050301130e8e010201be002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 154 0xe91020100000e890800050601fd0100052301f9020805040402311f0a05010f2001010d04070112050df71800054701ef0100050601e90100050601d90100050601d30100050601cd0100050601cb0100050601c50100050601bf0100051d01bd020604032b1d74011315190a010c050dbb020300000db51800050601ab01000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block53 (.cons fangEightIntervalAt1381component_01Block52 (.nil)))
      23 112 0xefd0200050601f90100050601f30100052201ef020a121205230e0b08020101010e1b070d09010101141700052401e90100050601df0100051e01cd020237180c05010201010101062817020210050200000ebb1900050601af01000506019d020100000e95020109002b0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block50 (.cons fangEightIntervalAt1381component_01Block41 (.cons fangEightIntervalAt1381component_01Block40 (.cons fangEightIntervalAt1381component_01Block39 (.cons fangEightIntervalAt1381component_01Block45 (.cons fangEightIntervalAt1381component_01Block44 (.nil)))))))
      19 117 0xedf0200050601db02010300095e01cd020c01012d01185a1f0118081d0b010e050ecb1400051d01b90100053f01a9021c53440d0402011501024f120c050ea7020300000e9d18002040010ed50200050601cf0100050601c50100050601b30100050601a3020100000e9702010900230101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1459,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1848 0xcc12bd3098609ede68d8df7079da8def99303a4ccd9d9fd01fcae82cfcb0184988dc8953c8afac3db2486c9c29d0c8298c0df0a86bbe5d909c1d8b8ef03ace9a1f30395f2e8a50281a5c7c574f9e6ab49fdabd326fdf7b959000901ad01c8ecbf03000501ad018ec8f370eec325cfc122a4b316c9a70f000701ad01b5e302000601ad01c52299200cc106001a01ad01e3010006069901c72bd9098609f2c3b1c4c107a0e4ceff8503a696bb96eb01fda789f48d0184d7c292933ca7e3f0fd2497ef90cb0c87fab0990a8ba4f4ef09c6a0c98903aeb6fca50397b5c3830282a0fde375b1f3ad4f000501e30190d18f03000901e301cbc2b903000601e3018da571a4d525e1c722a4b316d4910e000801e301b501000601e301e32299200cc706001a01e301db01010000100b040201011917230c01010810131601020101010216000000090a0304010612300c0b0118081c0a0101011232000b038901c92bdb098609f48d9381af07a1f8c9d6ab03a6d9dbd5e501fdcfb780a30184ecd3d5bd3cb1b1d5b3249dd180850c89f0aad70a8cf2cfa109c7e3a3e703aefbc58b0397f6b6cd0282ca8fed75c4cd834f000501b00196ef8103000901b001ccb4b703000601b001a48b71b6db25e7c922a4b316d7df0e000701b001b7fb02000501b0013eed2299200cc907001a01b001d9010100000dd502000ccd2bdf098609f7a0d5fb8b07a4a0bf84f703a7e09cd3d901fea09198cf018596f6dc913cc4cd9e9f24a994def90c8ddc9fd30a908e848509cae8d9a303b084d6d70398f89de102839cb48175ea80af59000501d901a3aae503000901d901ce98b303000501d9018fd1d77afd9f25f3cd22a4b316defb0f000701d901b98702000601d901812299200ccd06001a01d901d40102000074011a0b2604110101191f0c050113000504ae0103022c037a18110a140102100501010f000c07d801d32be5098609fbfdfab1d507a7dcaf8ae903a9a9fe90c701ff9998bd910185d6aba68f3ce1b6cbc124babaada70c93be8f8d0a94f7939b09cfb0e9bd03b1d2b189039abaf8bf028497ea9f76a28db14f000501a701b684bb03000901a701d0eead03000601a70196897afd9f2685d322a4b316e9e50e000701a701bad902000601a7019f2299200cd306001a01a701cd01000507c6010cd52be7098607a8f0a9e28f03a9ed9ecfc101ffc1c5c9a70185ebbce9b93ceb84aff724c09c9ce10c95b489cb0a96c4edcd09d0f3c49b03b296f9ef039afbec890284c0fca976b4e7874a000501ae01bca2ad03000901ae01d1e0ab03000601ae01acef7afd9f268bd522a4b316edb30e000701ae01bb9f02000601ae01a922991f0cd506001a01ae01cb01000504ce010700810dc502000cdb2bed098607acac99e88103abb7808caf0280baccede90186aaf1b3b73d87eddd9924d1c1eb8f0c9b95f9850a9badfce309d5bbd4b503b3e4d4a1039cbec6e70285bcb2c776ecf48951000501d701cefc8303000901d701d4b6a503000501d70190f1a17afd9f269ddb22a4b316f89d0f000701d701bcf102000601d701c722991f0cdb06001a01d701c401020000050101031d0f7b1e1719140102020e000000060e0312140c1809090301011924050302010101142c000b01cf01e52bf7098607b28fff9cbf03ae87a2c791028284aeaad7018794c984893db7f2d3a724eeab98b10ca4e3ddbb0aa3b2c0dd09dd899a8b03b6bbc09f039f8388d902878a8cf977cab4b749fdabd327ee91bd51000901c901d8f09b03000501c90191e39f7afd9f26bbe522a4b3178aa30f000701c901bfcf02000501c9013ff922991f0ce507001a01c901b901010000541d070402030101011817010d020301050112000000422d44080a0302030824000b01d701f92c8b098603b3a7e7bcd5028597f1a4b30188e7f8a5ad3e97fcbfc325a7fdf2f50cb7ffa6a70ab3bbc8d109eca4a5b703bbe9989b03a48c8cbd028aa5c1dd7985b59343000501d101acbcb103000901d101e1e48703000501d10193c79b7afd9f26f7f922a4b317aeaf0f000701d101c58b02000601d101dd22991e0cf906001a01d101a301010000010402020104130118181103010201180c0801140301030118000000080b03055406020101012801031503061032000a02bd010cff2c910986028690f8c8f50189a7acefab3eb4e5ece525b9a3c1a30cbde195e10ab8a4d7e709f0ecb5d103bdb6f2cd03a5cee79b028ba0f7fb79bdc2953e0005019b01bf9687030009019b01e4ba81030006019b018bcd7afd9f2789ff22a4b317b9990e0007019b01c6dd020005019b0140fb22991d0cff07001a019b019d010005019b010d832c9509860286e1d2e1a10189d1cff5ff3ec881b5d125c4e7a0970cc1cd8add0abbc08ccb09f3f1eb8d03bec0849903a6d0ceaf028bf39c8f79e2f5c149fdabd328cbd1eb1496c68b0ac8e1d505e69dfd02f0f7dd0194b9997afd9f27968322a4b317c0b50df49906edd703c7e901efaf7db1418f22991d0d830bb30ae50983038101e701a5694d372321150f0b07050301130d990101019800270101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1459,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block57 (.nil))
      33 2714 0xbcf2ae1098621c993c6ae911492a5aa9bd70993f9d980f906dbb78e899d0386d39dd5d301eab1f899e57ae3a6cabb37e7a8e7d521bdfef1b30b94d4fb9109aaeec5b708eafe8581038ea4ecbd02f8ffacab01eefcc18b01a1c8eeb74fd495d9249acfd715dce3810bb0cc9f6d000601bf01a0b70184b5bd7dabab68e9ed22f8cf22a4b314fbc909c3e706edd70396cd1e000601bf018b20af230bcf06001a01bf0185010100000f8302000bd12ae3098621cef7abe2cf1495e19aa1c90995c3babde706dccb88e0c3038796be94cd01eadaa5a5fb7af8b88de537f0f6cc8b21c3e0e0ed0b96caf5cf09acbc9fe908ecc0dfdf038ee9b5a302f9c09ff501efa5d39501a1e4d6e94fe1f18724a0edc915e0c1df0bb2c78175000501bc018de4e90184cca37dc0f568fbf322fed122a4b314ff9709c5b906edd70397931f000601bc019520af230bd106001901bc010f8202000507a3010bd52ae7098621dabef6cbcb149cd8faadad0998d6fdb7c306def2fe8f8f03889cff92c101ebaaffbea77ba2db94b938849294f721cfa4bfe10b9ab6eacb09afd7d4cd08efc6959b038ff2c6ef02fac2878901eff7f7a901a29ca7cd4ffda7e324ada9ad15e7ff9b0bb6bcc56c000501ba018eedcd0184f9ef7dec89699fff238ad522a4b31586b309c8dd06edd703989f1f000601ba01a920af230bd506001a01ba01fb0101000001070081000bdb2aed098614a78ccabf83099db4a1ee8d06e2aeee95810389e6e0cfaf01eca486e2e97be28fdeb738a0fbc29921e0ca8e8f0ba098da8509b4c0e3e308f48ea5b50391c0a1a102fc84e1e701f0f3adc701a2efe0e350a6b9ed24c0838315f39bb50bbcaceb70000501b90190bae30185bea17eace769d691239cdb22a4b315919d09cdd306edd70399f11f000501b9013ac720af220bdb07001a01b901f101000508f001df02000be72af9098614bbf3eae2af09a6eeeadba106e9a6cea0e5038cfaa3c98b01ee9695abed7ce0f8f2b338dace9cdd228395aaeb0babdcb8f909be93828f08fd9ec5e90394dbd68502ff8a97a301f2ea9a8301a496d38f50f8de8124e5b6af1689d3e90bc88db769000501b90193d58f0186c7857faea36ac2b523c0e722a4b315a6f109d7bf06edd7039d9501efaf76d73b8320af220be72b001a01ba01de01000501ba01cd02000bf32b85098614d0db8b85db09b0a9b3c8b506f09eaeacc903908de6c2e701f088a3f4f17ddfe286af3994a0f7a122a5e0c7c70bb7a097ed09c7e5a0bb0986aee69d0397f78ae903828fccdf01f4e186bf01a5bdc5bb51cb8295258ae9db16a08c9d0bd3ee8369000501ba0196efbb0187cfe90180afdf6baed923e4f322a4b315bcc50df49907949703a0b901f9ef7db13bbf20af220bf32c001a01ba01cc01000507b401c102000bfb2b8d098614decacb9da309b6d0b9bbed06f4ee9989e103929ae8becf01f1a9d8a5c97eb4a893d739bad888f922bce885af0bbef881e509ce9c8a83098cb9d195039a89ae810384939b8701f685cee701a6ace7835281efcd25a3e1a316af87950bdbd98b69000501b7019981830188ab81018186876bf6f123fcfb22a4b315cafd0df4990798ff03a2d101fb977db13be720af220bfb2c001a01b701c0010006038b01872b99098614f3b1ebc0cf09c08b82a98106fbe5f995c50395aeabb8ab01f39be6eecd7fb391a7d339f4aae3bd22dfb3a28b0bcabbe0d909d7eea8af0995c9f1c9039da4e2e5038798d0c301f7fcbba301a7d3d9af52d493e125c994cf16c5bfc90be7b9d765000501d4019c9baf0189b3e5018287c36ce39524a18722a4b315e0d1170007038c01a5f5020006038c01a320af220c8706001a01d401af010100000501030101010611090f17740103010130191218000805f801a702000c8d2b9f098614fde5bbd2a509c4e8a6dfcb06ffa1e99bb70396f88cf59901f494ee938f7ff2c5f1d13a919490df22f0d8f0b90bd09dd09309dcd7b7c5099a9281e3039ef2bd970388dbaba101f8f7f1c101a8a792c552fda5eb25dbeea516d0dbe30beda9fd69000501b8019de8c50189f8970182c8a16d99a724b38d22a4b315ebbb0df49907a3e903a7c701fe917db13cc12299220c8d2c001a01b801a601000607ac01912ba309861584dd9bde8909c7fbe9d9a70781c9deca830397fecdf38d01f4e5c8abbb01809ce8f8a53aa4afd9cb22fc9ccfad0bd489c58f09dff2eca9099d97b79f039ffbcee30389dd92b501f9ca95d501a8dee3a95398dcc725e8aa8916d8999f0bf19fc106dcecd9039ef1a9018aa5e30182f3b56dbdb324bf9122a4b315f2d70182000701b701a8d302000601b701d52299220c9106001a01b701a1010100000e9902000c972ba90986158f90ebefdf09ccd98e8ff1078585cecff50399c8afaffb01f5decfcffd0180dc9dc2a33ac19986ed238dc29ddb0bd9ebb4c909e4dbfbbf09a1dfc7b903a1c9a995038b9fed9301fac5cbf35b000601b70186afb725fb83df15c7c78f0b000501b701b692e903000501b7018aea956df3c524d19722a4b315fdc10f000701b701aaa502000501b7013cf32299210c9707001a01b70198010200000e8f02000c9f2bb10986159d80ac87a709d3809483a90789d5b9ad8d039bd5b1abe301f7808480d50181b0e3cfcb3ae7d098c523a4c9dbc30be1c39ec109eb92e58709a7eab2b103a3dbccad038da3bbbb01fbea949b5b000601cf01baa5bf2693fba715d5dbd70b000501cf01b9dae103000601cf01c5ad6ebbdd24e99f22a4b3168bf90e000701cf01acbd02000601cf019b2299210c9f06001a01cf018e01020000060a1b181818100815030f03010301021016000705cf010e8902000ca32bb5098615a3f88c938b09d693d6fd85078bfdaedbd9039cdbf2a9d701f7d0de99810181db86d69f3afaebe1b123b08dbab70be5af93bd09eeae99eb09aaefe7ed03a4e4ddf9038ea5a2cf01fcbcb8af56000501b7014fd4a0c326a0b78b15dce5fb0c000501b701bbbedd03000501b7018bf2f96edfe924f5a322a4b31693950f000701b701adc902000601b701af2299210ca306001901b7010e88010200000dff02000cab2bbd098615b1e7ccaad309dcbadcf0bd0790cd99b8f1039ee8f4a5bf01f8f292c9d90182afcce3c73ba1a2f38923c794f89f0bed86fdb509f4e583b309b0fad2e503a6f781910390a8f0f701fde180d75c000601ae018896cb26b9aed315eafac30b000501ae01bf86d503000601ae01ce916fa881258dab22a4b316a1cd0e000701ae01afe102000601ae01d72299210cab06001a01ae01fe01020000000caf2bc1098609dfce9fea990792f58ee7bd039fefb5a3b301f9c2ece2850182d9efea9b3bb4bebbf523d2d8d7930bf0f2f2b109f880b89709b48088a103a88092dd0391aad88b01feb3a4eb52000601ae01a291cf26c5eab707000901ae01c0ead103000501ae018cfbdd6fcc8d2599af22a4b316a8e90f000701ae01b0ed02000501ae013deb2299200caf07001a01ae01f901000501ae010cbd2bcf098609ead2ca949b079b80e9cac703a3c698dc8901fbdda8b79f0183edeac1c13bf7defaef23fb85e3a90bfeaccbe30a83a0b0f509bed383b303abe090a70394f181910280d3a3b1019ec3b8fb50fd809d26f1bbd51496c68b0ac8e1d505c788c302f0f7dd018e9ba770cab725c3bd22a4b316c28b0df49906edd703b4d701efaf7db13eb12299200cbd0bb30ae50983038101e701a5694d372321150f0b07050301130de7010101ab00410101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1459,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 250 0xea302000506019b01000506018f020100000e8b020203020c0c300906020718090c031502010112050e89020300000e812400050601fb0100050601e90100050601e50100050601dd0100051c01db021a091b0718051502191d11010101100006018b01d70100051e01cf02060113041906260201310c0109010101101300053701cd020100000dc7021807081054222f1406020a050dc5020300000dbb021f021803390901020101191b0603050202020101143200052001a5021d02020101450d0802020219110202030904020202020301181b000516019f022102011f1122070402013c0104080e050200000d9b02011900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1459,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 249 0xea302000506019b01000506018f020100000e8b0215041e010810250a0117190b06080e050e89020300000e812000050601fb0100050601e90100050601e50100050601dd0100052201db0214010103230d2502020202031815020a0a02031500075b01d70100052001cf0215043323020403010101010c040c13011200086d01cd020100000dc70208121818182e02170801090403010e050dc5020300000dbb02100807011818291f040d01050109070402010101143600051801a50204021d0c0c3017010d0a010907030501101300051a019f0201030201080f13040278120302012e03091012050200000d9b02011d00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block58 (.cons fangEightIntervalAt1381component_01Block59 (.nil)))
      25 651 0xfa302000506019101000506018d010005060187020100000f830700050601fd0100050601f30100050601e10100050601cd0100050601c30100050601b1020100000ea90201050a0006010101150311061872030101011207180c0d18050ea7020316002001010e04ca010fa102000bbf2ad10986219af59b8aa113f6c6a9ecc70987abcd9a8906d297b8ceed0382b999de8301e7ef8fb8b579ba9aafeb379abac4a5218feff5e30b85a5a7a1099e80f2a708dee8af91038a80a68d02f4f88fdb01ecb3b0bb019feaaba74ee6bae923e8e0c715beed910ba0f68f70000501bc0188fda70182ff8d7bfedb67d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab76d739bb20af230bbf2b001a01bc01a001000502ff010bc92adb098621b7e89690d71487f1da8a81098f9cb4caaf06d7fb9e83ab038589bc98e501e9b8f0f5a37aa3f280bd37cabfbab321acd9a3850b8ef38bd709a685b6a108e6b5f4e7038cd7928b02f7bcd1cd01ee818aed01a0f5b5a14fab83cf2487f68115d1c6e70baadbf96c000501c3018bd3a10183f18b7ceacd68b3db22e6c922a4b314f0df09bef106edd70394fb1f000601c301ed20af230bc906001a01c3018f01010000010700810f8d02000bcb2add098621bdcbfbc595148badca8ff30990e696879d06d98f98dad10385ccdcd7df01e9e19e81b97ab983c3e737d48d9ee921b2bb92bf0b90e9869509a7d390d308e7f8cfc5038d9bdaf102f7fdc59701eeaa9cf701a1919dd34fb8defd248e93f315d5a5c50bacd6db06dcecd9038c97d3018487f17d809768c5e122eccb22a4b314f4ad09c0c306edd70395c101efaf76d739f720af230bcb0bb30ae50983038101e701a5694d372321150f0b07050301130f8c010201c6000d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block61 (.cons fangEightIntervalAt1381component_01Block60 (.nil)))
      25 120 0xfa302000506019101000521018f02150308103d02020201010d1f1705030110050f8d020300000f87020100000f852200050601fd0100050601f30100050601e10100050601cf0100050601c30100050601b1020100000ea90219020103121f180d043106100402010210050ea702031e002f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1453,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2224 0xe8302000caf2bbb098615adbac5f9a909dabdc2da87078f93c1fde3039e94c0f3ad01f8bfc0c59b01829589b6c53b959bc7ab23bff6f7cd0bead2a7ef09f2e2efc909b48088a103a6a0fac30391aad88b01fdadaff5019defffe550a291cf26b1c5a963000901d001bdf7cf03000501d0018cb1c36fcc8d2599af2292ad16a8e90f000701d001b0ed02000501d0013deb2287210caf07001901d0010e820102000015031818180c06010201010117010f0402030c0302020204181f00080fc601f102000cbd2bc9098609e5bc85ccc507979afbc99903a1e9acc49701fad8e7c2c10183a8b69cdf3bd898d2f123e88ee4f70bf884f6fd09fdfcf2ab09bed383b303a9fefbb90394f1819101ffcc96ef7496fee153000501ad01dcffcb03000901ad01c4929d03000601ad01d0b970cab725c3bd2292ad16c28b0e000701ad01b4d702000601ad01b12287200cbd06001a01ad01f0010006048d01c12bcd098609e8cdf491e90799c1d595cd03a2efa6dba301fba9979d950183d2c3838b3bebaa8d8523f3ccbb830bfbeee9810a8196cec709c1d8b8ef03ab87c4ed0395f2e8a502809e8fdb74bc9eb54f000501b001e9b4e703000901b001c5f5a103000501b0018dfded70eec325cfc12292ad16c9a70f000701b001b5e302000601b001c52287200cc106001a01b001eb010005048d01e502000cc72bd3098609eda8d9f9df079cfbdbc89b03a4b89dfdf501fca1dee593018491d69ccd3c8884a4a32484e8fc950c81cdd4870a85fd98f109c6a0c98903acd4b2fb0397b5c38302819984fd74f48df349d6b38d26fc84d15b000901b001c8c9e703000601b001c1fb7abcc125e1c72292ad16d4910e000801b001b501000601b001e32287200cc706001a01b001e4010005048d01e302000cc92bd5098609eef1d19cb1079e8f88aeb503a4fb9b89bb01fcc9f6d2bd0184a6dccfe33c91cd81ad248ac7e79b0c83c2cd890a87ca86ff09c7e3a3e703ad98d7d50397f6b6cd0281c281b37586dddd53000501ad01829f9f03000901ad01c9bba903000501ad018ed8d57abcc125e7c92292ad16d7df0f000701ad01b7fb02000501ad013eed2287200cc907001a01ad01e201000608b101cd2bd9098609f283bfe1d507a0b5e1fae903a68195a0c701fd9aa6ad910184d0e9b68f3ca4debbc1249685bda70c87acbf8d0a8ae3e39b09cae8d9a303aea1a1890398f89de1028293fa9f75abfdb14f000501b0018ed4bb03000901b001cb9ead03000601b00186897abcc125f3cd2292ad16defb0e000701b001b98702000601b001812287200ccd06001a01b001dd010100000dd702000cd32bdf098609f6dea5c9cb07a3efe8adb703a7ca8cc39901fe92edf58f01858ffccfd13cc1b8d2df24a7a1feb90c8d8baa930a8fcaadc509cfb0e9bd03afee8f97039abaf8bf02838eefc175e3ecef59000501b001a1a4a503000901b001cdf2f303000601b001ca977abcc12685d32292ad16e9e50e000701b001bad902000601b0019f2287200cd306001a01b001d6010200000dd502000cd52be1098609f8a79cec9d07a5839593d103a88d89cedf01febb85e2b90185a58382e73ccb81afe924ad80e9bf0c8f80a3950a91979bd309d0f3c49b03b0b2b3f1039afbec890283b7ebf775f6bcd959000501d501a7bef303000901d501cee4b503000501d5018fe0f17abcc1268bd52292ad16edb30f000701d501bb9f02000601d501a92287200cd506001a01d501d4010200000516023f08011814080f05010c0000001603110711070a06020102022903051003020228000c05cd010cdb2be7098607a8bd9bc69f03a9d680f1b101ffb3cdaab70185e4969ca93ce7dbc78724be9daad10c94df8e9b0a95fde5fd09d5bbd4b503b1ffa1ff039cbec6e70284b2e19976aeac974a000501a701ba8edd03000901a701d1b8fb03000501a70190a4ff7abcc1269ddb2292ad16f89d0f000701a701bcf102000601a701c722871f0cdb06001a01a701cd01000505c1010ce52bf1098607ae9dfbc5a103aca4f2ab8f0280fcc4cd890186cdb69c973d97c798b924daf7c1ef0c9ea7eba50a9dfe8cc309dd899a8b03b4d4d9c1039f8388d90285ffcfa7778bbba949d6b38d27d993e352000901a801d5f0c503000501a8019196c17abcc126bbe52292ad178aa30f000701a801bfcf02000501a8013ff922871f0ce507001a01a801c101000502c9010700810dad02000cf92c85098603b1c2d59ecb02848eb392ad01889ff69bf33df79ebb9d2594abf0ab0cb1b9a5b90aadfed9cf09eca4a5b703b9ffc8c503a48c8cbd028999abc378c5d9cd4b000501a101979def03000901a101dedfd903000501a10192f9c57abcc126f7f92292ad17aeaf0f000701a101c58b02000601a101dd22871e0cf906001a01a101ac01020000000cff2c8b098603b38bccc19d028586fadaab0188df89b5b53e93f8d2bb25a5c8b1bd0cb79890bf0ab2e5a3f909f0ecb5d103bbccb6d303a5cee79b028a94a0e578fdc98b4a000501d101a9edd903000901d101e1b49f03000601d101bdd37abcc12789ff2292ad17b9990e000701d101c6dd02000501d10140fb22871e0cff07001a01d101a501010000010501040101141a0203060c0501482a06301306140000000203020402030417024007610511022a181c01021432000a02bd010d832c8f09860285d7aab4ff018989969be13ea78a8ccf25b18687c90cbb8282c30ab5ff809509f3f1eb8d03bcd5808703a6d0ceaf028ae699d179a2e8df3e0005019b01b6a2f5030009019b01e397a3030005019b0193eb877abcc12796832292ad17c0b50f0007019b01c7e9020006019b018f22871d0d8306001a019b01a1010005019b010d852c9109860285ffc2a2a901899e9ccef73eb0d2e9d925b6e4f2cf0cbcf6fbc50ab7cbeea309f5b4c5eb03bd99a4e103a791c1f9028b8f968779b5b8c949d6b38d28bcbdc3148bf6d50ac399cb05e488e502efb5c3019481e17abcc1279c852292ad17c4830df49906ea8903c8af01eeb17cef419922871d0d850bad0ae50983038101e701a5694d372321150f0b07050301130d9f0101019800330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1453,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block63 (.nil))
      34 2904 0xbbf2acb09862189b7caabff13ec87dfe7990982c9abc69706ced7f5a2b30380ede3ecdd01e6f588daeb78faa384f536fdb2eafb20feb88cfd0affbdaeff099992d9b908dee8af910388b0f39302f4f88fdb01ebb6f8a5019feaaba74ebcfdb723d5f39915b3c58f0b9affd16d000501bf0187aeb90182ba937bfedb67d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab76d739bb20af230bbf2b001a01bf01ab010100000f9b02000bc92ad5098621a69baaa78913fda9ffe49f098ab5fff3b106d4b8d5a1b50383bcd5a6bb01e8bdfffdbd79e3c384e337ad9ebcad219b92a49b0b89868c8909a192ffff08e6b5f4e7038b86aad502f7bcd1cd01ed83e6b301a0f5b5a14f81a29123f4f89f15c694f90ba4e0a775000601bf0182ff0183abd57ceacd68b3db22e6c92292ad14f0df09bef106ea890394fb1e000601bf01ed20af230bc906001a01bf019a010200000f9702000bcb2ad7098621abfc8aa68b1480e48696ed098bfef7968306d5cc8287cf0383ffd2b28101e8e697eae779f8c9b7f937b6e799b721a0f18fa10b8afb858b09a2dfee8d08e7f8cfc5038bcacfaf02f7fdc59701edace2e901a1919dd34f8ef6a323fb92ed15c9f1db0ba6da8575000501bc018ac78d0183c2af7d809768c5e122eccb2292ad14f4ad09c0c306ea890395c11f000501bc0139f720af230bcb07001a01bc0196010006039101cf2adb098621b7bdcaa48f1487d892fc89098f90e5dba706d7f2dbd483038585ccc98d01e9b6c7c5bb7aa2d69ea537c9f8d3cb21acaee5ad0b8ee4f78f09a5f9caa908eafe8581038cd398e302f8ffacab01edfedbd501a1c8eeb74faa9ec72487c88915d1ab9f0baacdc16b000501d5018bcfa90183efe37dabab68e9ed22f8cf2292ad14fbc909c3e706ea890396cd1f000601d5018b20af230bcf06001a01d5018f010100000c1b1402022d0101012a060f04060e14000712f8010f8d02000bd12add098621bd9eaaa391148b9299aed70990d9dcfdf906d98688ba9d0385c8c9d4d301e9dedfb2e57ab7dcd1bb37d3c1b0d521b28dd0b30b90d9f09109a7c6b8b708ecc0dfdf038d97bdbd02f9c09ff501eea7d88b01a1e4d6e94fb7f2d9248de2d715d588810bacc79f70000501bc018c93b7018486bd7dc0f568fbf322fed12292ad14ff9709c5b906ea890397931f000601bc019520af230bd106001a01bc018c0100050d91010bd52ae1098621c8dfeaa195149286a693f30993ebcbc39d06dbace286d10386cec3ebdf01eaaf8f8db97ae1e9b7e737e6d2eae921bdcba6bf0b94c3e29509aae094d308efc6959b038ea086f102fac2878901eef9d0f701a29ca7cd4fd39afd249a97f315dcc1c50bb0badb6c000501bf018d9bd30184b3f17dec89699fff238ad52292ad1586b309c8dd06ea8903989f1f000601bf01a920af230bd506001901bf010f85010100000efd02000bdb2ae7098621da828a9e9b149cb4b9abdd0998c6b1ab9306dee6e8b99f038897bb8eb101eba7d6d5b77ba0fcd1a93883ad828721cee7e7d10b9aa2cd9b09afc6defd08f48ea5b5038fecf4ff02fc84e1e701eff4c69901a2efe0e34ffc97b324ace7dd15e7d7eb0bb6a7f576000501b9018ee7fd0184f7ff7eace769d691239cdb2292ad15919d09cdd306ea890399f101eeb176d73ac720af230bdb2b001a01b901fc01000504b501e902000be72af3098614b190dfdbb109a1fbfcfaff06e5daf59ebb038ba9a9d3d501ed98e5e5b37c9fa384ad38bce1b0c321f1a0e9f50ba5e0a3a709b993f3d108fd9ec5e9039386d19b02ff8a97a301f1eab0dd01a496d38f50ce909f24d287b115fe84b70bc282a969000501bd019280d10186809b7faea36ac2b523c0e72292ad15a6f10df499078cfb039d9501f7f37cef3b8320af220be72b001a01be01e801000901be01d702000bf32aff098614c5ed868b8509abb1c8caeb06eccf8283d7038ebb9898f901ef89f4f5af7d9dc9b7b138f695deff2293d9ec990bb19df9b309c2e188a50986aee69d0396a0adb703828fccdf01f3e09ba101a5bdc5bb51a0898b24f7a7851694b1830bcddcdd69000501be019599a5018788b70180afdf6baed923e4f32292ad15bcc50df49907949703a0b901f9ef7cef3bbf20af220bf32c001a01be01d6010203000708d301cb02000bfb2b87098614d3d59fd5bd09b1d5a5d5b306f19cb59cbf0390c78cc79101f0aad4aad77df1e38489399cb8d3a722aad598b10bb8f1ddbb09c994c0dd098cb9d1950398b1c09f0384939b8701f5848cf901a6ace78351d6d9d3259091bd16a3a48b0bd5c3d569000501ba0197a9dd0187e39f018186876bf6f123fcfb2292ad15cafd17000702f401a2d102000502f4013be720af220bfb07001a01ba01ca01000501ba01b902000c872b93098614e8b1c6859109bb8af1a59f06f890c281db0393d8fb8cb501f29be3bad37ef089b78d39d5ed81e322cd8e9ad50bc4afb3c709d2e1d5b10995c9f1c9039bcb9cbb038798d0c301f6f9f7bd01a7d3d9af52a8d2bf25b5b19116b9d0d70be19e8969000501ba019ac2b10188ebbb018287c36ce39524a1872292ad15e0d10df49907a09b03a5f501fd937cef3ca32287220c872c001a01ba01b801000501ba01b102000c8d2b99098614f2dfd99cfb09bfe5d78d9506fbcac8b4a90395a1f2af8701f394ab82d17faf9cd0cf39f2c7998122deaadbe70bca8e9ecd09d7c89fdb099a9281e3039d988ac90388dbaba101f7f4ecdf01a8a792c552d1cef525c880fb16c4e6fd0be78ba306d9a7c7039c8edb0189afc90182c8a16d99a724b38d2292ad15ebbb0185000701b601a7c702000601b601c12287220c8d06001a01b601b001000501b601ab02000c912b9d098614f9d3e6829709c2f7c5d2b906fdf1a280dd0396a7ecc69301f3e4dadda57fd9a9b6fb3a85d8d39522e9e8b1f30bcdf890d109dae1fbf7099d97b79f039ea0d3fd0389dd92b501f8c6e5cb54000501b7014edfb6f125d4b69715bcf7d90c000501b701b0d0f103000501b70189dcfd6dbdb324bf912292ad15f2d70f000701b701a8d302000601b701d52287210c9106001a01b701aa010200000ea302000c972ba30986158481f99a8109c7d2abbaaf0781aba8b3ab0397f0e3e8e501f4dda2a5a3018098bcd0bd3aa2b2eab322fb84f3850bd3d6fbd709dfc8c6a109a1dfc7b9039fedc28b038b9fed9301f9c1daed5b000601b40186afb725e7868115c7c78f0b000501b401b3a5b703000601b401a18b6df3c524d1972292ad15fdc10e000701b401aaa502000501b4013cf32287210c9707001a01b401a201000602ef019f2bab09861591ea92e4b909cdf688c4f70785f8dbcc930399fcd896fd01f5fe81dacb0180ecd69d953ac8d5dedb2392809f9d0bdbaadfdf09e5fbfed909a7eab2b103a1fed4f3038da3bbbb01fae5ccc551000601bb01baa5bf25fff0b915d5dbd70b000501bb01b6ebbf03000501bb018afbf36ebbdd24e99f2292ad168bf90f000701bb01acbd02000601bb019b2287210c9f06001a01bb019701010000010700810e9302000ca32baf09861598de9fc9d509d187f78a9b07889fb598c7039b82d2ae8901f6ceb1b59f018196e383c13adbe798ef239dbdf5a90bdf94d1e309e995daf509aaefe7ed03a3879ea7038ea5a2cf01fbb7c5b15f000501b4014fd4a0c3268ca5d515dce5fb0c000501b401b8cec303000501b4018ba9a76edfe924f5a32292ad1693950f000701b401adc902000601b401af2287210ca306001a01b4019201020000000cab2bb7098615a6c6b9948d09d7abd494e3078cece8b1af039d8ec6dca101f7ef90eac70181eafcd0993b828a8d9723b4b9a1c10be6e8b5eb09efc993ad09b0fad2e503a598b18f0390a8f0f701fcdbb789019defffe5508896cb26a5908d148bf6d50ac399cb05bc94cb02efb5c3018c848f6fa881258dab2292ad16a1cd0df49906ea8903afe101eeb17cef3dd72287210cab0bad0ae50983038101e701a5694d372321150f0b07050301130e87010101b700410101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1453,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 165 0xea3020005060199010005060193010005060189020100000e830700052101f30211072a0f0b0f0105020101010101292010050df1020300000ded1c00050601e70100050601e30100050601df0100050601d70100050601d50100051a01cf0209085e021f13030b060204040c0f00052801c30100050601ad0100050601a7020100000da3027716073d04011a180408010404040e050200000da102011f00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1453,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xea5020005060199010005060193010005060189020100000e850700052301f302060902040201303018041103140f00056a0112050df1020300000ded0a00050601e70100050601e30100050601df0100050601d90100050601d50100051c01cf020d0204040219170130200d0318010e1100052e01c30100050601ad0100050601a7020100000da302130b01012d141d0101290709070201010101010214050200000da102012500430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block64 (.cons fangEightIntervalAt1381component_01Block65 (.nil)))
      29 310 0xfc30200050601ad01000506019d010005060199010005060191020100000f8f0214091f181202041106012e011002010710050f8d020300000f872200050601fd0100050601eb0100050601d70100050601cb0100050601bb0100050601b1020100000ead020109002e01010801c50101070081000bb32abf098620e6f38ab1f313d7abb9b7c508f993dff6ab06c7e3e8bd9702fddbf5a7b901e583f9caef77fbfcd1f136c3febcbf20dbff8ad90af3ffd8f3098fc5c4e508d5d88edd03859796f702f1f2da9f01e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77afd9f66ed9922a4b32292ad14c98509aceb06edd7038ef901efaf76d738ff20af230bb30bad0ae50983038101e701a5694d372321150f0b07050301130fc1010101bd00070101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block67 (.cons fangEightIntervalAt1381component_01Block66 (.nil)))
      29 147 0xfc30200050601ad01000506019d010005060199010005060191020100000f8f0212070202011802180a16261a18010e050f8d020300000f872000050601fd0100050601eb0100053801d90228130e06230403181602100503010e050ed71400051901cd021a031b0e081a1107161a080808010e050ecb020300000ebb1a00050601b1020100000ead02010900370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1451,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2636 0xe9b02000c9f2ba90986158e8db583bf09cc9dafb0910784d9e781950399b4babadb01f5d2d6a39d0180d5fcb7833abeacf68d238be7e0bb0bd9a2cae909e49f879f09a7eab2b103a1b582b5038da3bbbb01fab9b4d356000601b401baa5bf25f997bf15d5dbd70b000501b401b5f18903000501b4018ae3b56ebbdd24e99f228cab168bf90f000701b401acbd02000601b4019b2281210c9f06001a01b4019a01000602ea01a32bad0986159580a686c309cfaed78ecd0787808cd7c1039aba9d84ef01f6a2f7e9a901818081e7f73ad1bb80d92397a3b3cf0bdd8be6c509e7b89ba309aaefe7ed03a2bdb3e1038ea5a2cf01fb8b9f87019dd497b34fd4a0c32685cac35e000901b601b7d3e503000601b60190e16edfe924f5a3228cab1693950e000701b601adc902000601b601af2281210ca306001a01b60195010100000e8b02000cab2bb5098615a2e6888ccb09d5d1a6cbc5078bccd88499039cc5e2999701f7c3baf5c10181d48cc9df3af7d795f123ae9ad9f70be4de9dfd09edeac3ab09b0fad2e503a4ce96b90390a8f0f701fcaef3ef72db91e15f000501b3019eb0cb03000901b301bb999d03000501b3018bebb96fa881258dab228cab16a1cd0f000701b301afe102000601b301d72281210cab06001a01b3018a010006049001af2bb9098615a9d8f98fcf09d8e2ceaa81078df2fddac5039dcbc4e3ab01f893dcbbcd0181fe91fad33b8ae5a0bd23b9d6ad8b0be8c7b9d909f183d7af09b48088a103a5d6c7e50391aad88b01fd80dea37380aaed55000501ad01aae3cf03000901ad01bcfbf903000501ad018c98e56fcc8d2599af228cab16a8e90f000701ad01b0ed02000501ad013deb2281210caf07001901ad010e85020006048a01bd2bc7098609e3df99b4d30795f981c8df03a19fdde6f101faacd1f0f7018391a4e5e93bcdd6c5c723e1e790910bf5f7dadb09fc9bddbd09bed383b303a9b3f4bf0394f1819101ff9f92d97482c2d74f000501b001d6969d03000901b001c395bb03000601b001b7bf70cab725c3bd228cab16c28b0e000701b001b4d702000601b001b12281200cbd06001a01b001f3010005048a01ef02000cc12bcb098609e6f0c1938f07989fa79f8b03a2a5c0b18501fafcf3b7830183bbaa96dd3be0e4d09323eda2e3a50bf9e0f6b709ffb4f1c109c1d8b8ef03aabca5eb0395f2e8a501fff0fd8d74a7dbe353000501ad01e2c9a103000901ad01c4f89703000501ad018de4eb70eec325cfc1228cab16c9a70f000701ad01b5e302000601ad01c52281200cc106001a01ad01ee0100050ef9010cc72bd1098609ebcabce0e9079bd8dfe0cd03a3ee94a0a301fbf5a5e0950183fab2a08b3bfdb9e08523febca0830bffbee0810a849acfc709c6a0c98903ac88efed0397b5c3830280ebdcdb74dfc1b550000501ad01f595e703000901ad01c7cca103000601ad01a8ed7aa6f725e1c7228cab16d4910e000801ad01b501000601ad01e32281200cc706001a01ad01e701010000000cc92bd3098609ed9390d087079cebf2cbe303a4b185c5ad01fc9db6c39b01848fb4f8c53c8780e5ab24849a89cd0c81b3adef0a85e799c909c7e3a3e703accd88c30397f6b6cd028194d1f574f28dfb49c9b5cb26fbafa95e000901b001c8bdcf03000601b001bfc37aa6f725e7c9228cab16d7df0e000701b001b7fb02000501b0013eed2281200cc907001a01b001e5010005038f01e102000ccd2bd7098609f0a4b8aec3079f9298a28f03a5b6e88fc101fcedd889a70184b9baa9b93c9a8eeff7248fd5dce10c859cc9cb0a8980adcd09cae8d9a303add5b9ef0398f89de10281e6bca97597a78753000501df0187e2ad03000901df01caa0ab03000501df018eecef7aa6f725f3cd228cab16defb0f000701df01b98702000601df01812281200ccd06001a01df01e001020000210a021b06120a0e14010101010f070217011801140000001f0301012c0406220612070117011801102e000a0ac4010cd32bdd098609f4feb3fc9d07a2cbd0e3d103a6ffbbfedf01fde68ab2b90184f8c2b2e73cb6e3ffe924a0ef99bf0c8afab3950a8de68bd309cfb0e9bd03afa283f1039abaf8bf0282e19bf775cf8cd950000501b0019aaef303000901b001ccf4b503000601b001b0f17aa6f72685d3228cab16e9e50e000701b001bad902000601b0019f2281200cd306001a01b001d9010100000dd702000cd52bdf098609f6c787ebbb07a3dee3cee703a7c2ada3e901fe8e9b95bf01858dc58ba13cc0ab858f24a6cd83890c8cef81830a8fb2d5d509d0f3c49b03afe69cc7039afbec8902838a919175e1d99f59000501aa01a0c8b503000901aa01cde5e303000501aa018fc7c77aa6f7268bd5228cab16edb30f000701aa01bb9f02000601aa01a92281200cd506001a01aa01d601000502d801d102000cdb2be5098607a7989c90a903a98b81938701ff86cdbed10185cccd94cf3cdd80958124b7e6bfe70c92cceacd0a9498b3db09d5bbd4b503b1b2e6c9039cbec6e7028484f0df7699bef14d000501ae01b394fb03000901ae01d0b9ed03000601ae018bc97aa6f7269ddb228cab16f89d0e000701ae01bcf102000601ae01c722811f0cdb06001a01ae01d0010009059401c502000ce52bef098607acf7faa89703abd9b7ccb90280cfa1adef0186b5dacef13d8ce3afbf24d4bbcfd90c9c93eff30a9c97a5e509dd899a8b03b487e1f7039f8388d90285d1bae176f6bdcf49c9b5cb27d294c555000901a401d4f0d303000501a40190fcf77aa6f726bbe5228cab178aa30f000701a401bfcf02000501a4013ff922811f0ce507001a01a401c401000501a401af02000cf92c83098603b0f6a4bf9d0283e0c98cab018887f5c3b53deca9e4bb258de5efbd0cafa1fabf0aac9589f909eca4a5b703b9b1d8d303a48c8cbd0288eacee578b0bb8b47000501a4019093d903000901a401ddde9f03000501a40192dfd37aa6f726f7f9228cab17aeaf0f000701a401c58b02000601a401dd22811e0cf906001a01a401ae01000501a401a902000cff2c89098603b2bef8aebb0284d8fbb5bd0188c6fdcce33e88fef4ad259effac9b0cb4ffe4890ab0fae7ff09f0ecb5d103bafea2d503a5cee79b0289e5aeb378e8a0dd470005019e01a2e09f030009019e01e0b2a9030006019e01a3d57aa6f72789ff228cab17b9990e0007019e01c6dd020005019e0140fb22811e0cff07001a019e01a8010200000da502000d832c8d09860285a99cfbc90188f182fdd73e9c8cfef925aabaffaf0cb8e8ffe50ab493fc8309f3f1eb8d03bc86d48103a6d0ceaf028ab798e7798db9e947000501a201af93a303000901a201e2958503000601a201d1817aa6f7279683228cab17c0b50e000701a201c7e902000601a2018f22811d0d8306001a01a201a401020000010700810da302000d852c8f09860285d1addecf01898685d6913ea5d4849f25b098e8f90cbaddcdd30ab5e0c68509f5b4c5eb03bccaecd703a791c1f9028ae08e8179a086af49c9b5cb28b5ace51488b1c30ac1ac9d05e386b302eef4e50193e7d77aa6f7279c85228cab17c4830df49906e8ef03c8af01ee877cd9419922811d0d850bab0ae50983038101e701a5694d372321150f0b07050301130da2010201a5003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1451,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 149 0xea702000506019d01000506019701000506018d020100000e870700050601f50100050601f10100050601e90100050601e70100050601e10100051c01db021701131d1701140201270c1303010e050200000dd91700050601d10100051f01c7020f020148680d01010106112e03010e050dc5020300000db11a00050601a90100050601a5020100000da302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block69 (.nil))
      31 2753 0xfd102000bad2ab7098620cff08ab5eb13c9c39fed8d08f2f082ebe306c396b5a4af02fbd080f9a101e3e39a95c777a7e38599369ddbc89720c583dec10aecabf4eb0989928cad08d18ffec3038386848f02f0afffc101e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7abcc166b7872292ad228cab14be9b09a7f506ea89038da701eeb176d738e120af230bad019f001a01bb01d001000606a001b32abd098620e18fa4fdb513d3efc9b1d308f7c9feb9bd06c6cfede5f102fd98d4e8bf01e4dbccbed977e6eb8ec736bab0d88920d69d9b9f0af289deb5098df7eab308d5d88edd0384d2ce9102f1f2da9f01e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917afd9f66ed9922a4b3228cab14c98509aceb06edd7038ef901efaf76d738ff20af230bb3019a001a01bc01c501000609a001bf2ac909862183cdda8cc913e8c89cbadf0980fdf5d4f106cdc2dee8f50380a9fcc6fb01e6ccb190fd78e4fba1a336f3daf7ed20f8d094db0afdc5b1c90997c3a6bf08dee8af910387ebe29502f4f88fdb01eb8dbaf3019feaaba74eaf93d123cfcedf15afe2b90b9982e76b000501ea0186e9bf0182a3957bfedb67d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab76d739bb20af230bbf2b001a01ea01af010100001c19180e07171207030a0201010b0e000000090d03052609141b0110092c04010e26000501010705fc0100000bc92ad3098621a0acb183ef13f9e7b782a90988e999818706d3a2bd80e30382f8b380ad01e89585809b79ce88dbc537a3be92ab2195a5a4cd0b878cb6ef099fc298c908e6b5f4e7038ac0ddc302f7bcd1cd01ecda84f501a0f5b5a14ef3aca723eecea915c2aeff0ba2e1e16e000501bf0189bdc9018394c37ceacd68b3db22e6c9228cab14f0df09bef106e8ef0394fb1f000601bf01ed20af230bc906001a01bf019d01000502fb019b02000bcb2ad5098621a68c8f9bdd13fda0efc3eb098ab1ecf0a506d4b5cfebf90383bba4a5b701e8bd95e3a179e38bb3ff37ad8597d1219b838e970b898184dd09a18ee2cb08e7f8cfc5038b84f69902f7fdc59701ed82fa8f01a1919dd34f80fe8523f4e7eb15c68b8d0ba4db936f000501bc018a81cb0183ab997d809768c5e122eccb228cab14f4ad09c0c306e8ef0395c11f000501bc0139f720af230bcb07001a01bc019a01000607b401cf2ad9098621b1cbcbcbb9148493e0c6ef098dc394cee106d6dbf5c2a50384c186efcb01e98db7a9ad7a8d90e4f337c093a29d21a6bee1ab0b8ceaa0b909a4a7f6cf08eafe8581038c8da7c502f8ffacab01edd4e4c301a1c8eeb74f9ca1c124819aef15cdc3a90ba8cdf76b000601bf0189cf0183d8c57dabab68e9ed22f8cf228cab14fbc909c3e706e8ef0396cd1e000601bf018b20af230bcf06001a01bf0193010100000f9102000bd12adb098621b7aba9e3a71487cd9988b1098f8be8bdff06d7ef88adbb038583f894d501e9b5c88cb37aa293bdad37c9daa7c321ac9ccaf50b8edeeea709a5f4c0d108ecc0dfdf038cd1c09b02f9c09ff501edfdd9dd01a1e4d6e94fa9f39f2487b4b115d19fb70baac7a975000501c0018bcdd10183ef9b7dc0f568fbf322fed1228cab14ff9709c5b906e8ef0397931f000601c0019520af230bd106001a01c00190010203000805f001d52adf098621c2eae69383148ec08a8bb509929d909cbb06da95ae83e7038689dadee901ea85e9d2bf7acc98eea137dce8b28f21b7d89e890b92c88a8309a98dd4d508efc6959b038dd9f1c702fac2878901eecfc49101a29ca7cd4fc596db2493e7b515d8d7d30baeba8d6b000501bc018cd5d501849cc77dec89699fff238ad5228cab1586b309c8dd06e8ef03989f1f000601bc01a920af230bd506001901bc010f8902000505eb010bdb2ae5098621d48a80dacd1498ecb3cffb0996f78bea9506ddcee6c5a90387d2aece8701eafe9bfbd17b8ba0f7cf37f9bdc28121c8f1dae70b98a5f3cd09adf3b2db08f48ea5b5038fa6bbc902fc84e1e701efcaa3df01a2efe0e34fee8bf524a6b3fb15e3ebfd0bb4a6a36c000501bd018ea1db0184e0c97eace769d691239cdb228cab15919d09cdd306e8ef0399f101ee8776d73ac720af230bdb2b001a01bd01ff01000802f4010eed02000be72af1098614adc586d98709a0ab8385c906e4c1d7c8ad038ae3d6acc301ecef80cdf57c89b18aab38b2e7e1e521eba4d4a30ba3e1c6e109b7beeee708fd9ec5e90392bfcfcd02ff8a97a301f1bfe2fb55000501b60150bff6a924cbcd8715fa94d10bbffecf10000501b60191b9e70185e8cd7faea36ac2b523c0e7228cab15a6f10df499078cfb039d9501f7f37cd93b8320af220be72b001a01b701ec01020000000bf32afd098614c29dd9e29309a9defaa0fd06ebb4c8cbb1038df4fe8aff01eedfe5a0997d87c19d8738ec9281c9228dd7cddf0baf9d99f509c18aaaf30986aee69d0395d8e3d103828fccdf01f3b5a29757000601bb0191e0dd24f0e6931690bda50bcbd6fb0f000501bb0194d1f30186f0d10180afdf6baed923e4f3228cab15bcc50df49907949703a0b901f9ef7cd93bbf20af220bf32c001a01bb01d90101000001070081000bfb2b85098614d083bbe89b09b081c9ddf506f08193f889039080c39fa701f080a8acb17ddbcbfeef3992ae96e122a4cef4870bb6efd1ad09c7bcd2fb098cb9d1950397e9c6a90384939b8701f4d8f6ff5b000501b70151c8a7d52589cc9b169faddd0bd3bcc310000501b70196e1fb0187cba9018186876bf6f123fcfb228cab15cafd17000701b701a2d102000501b7013be720af220bfb07001a01b701cd01000601b701872b91098614e4dc8ef1a709b9b5c0f9a906f6f484fb8d039391eafde301f1f18cfed57ed9dc91cb39cbd8b6c522c781edc30bc2aba4c109d1888f870995c9f1c9039b82daad038798d0c301f6ceb69b50000601b7019a928925aee5a716b5d6b10bdf94ef0f000501b70199fa870188d3ad018287c36ce39524a187228cab15e0d117000701b701a5f502000601b701a32281220c8706001a01b701bb01000601b7018d2b97098614ef88b8b5ed09be8fbcc78306faadbdbccf0394dabeed8101f2e9bfa7e77f98e49af939e8adc6b722d89baaa10bc8898e8b09d5eded8d099a9281e3039ccfa4af0388dbaba101f7c995e950000501b70152c387a325c1b1ed16c0eadb0be5818506d890c1039bc68d018997af0182c8a16d99a724b38d228cab15ebbb2c000701b301a7c702000601b301c12281220c8d06001a01b301b301000601b301912b9b098614f5fba9b8f109c1a0e4a5bf06fcd3e392fb0395e0a1b79501f3b9e0edf37fc2e9cbed39fbbbd18322e3d6fdb50bcbf2a9e709d9878191099d97b79f039dd7d5db0389dd92b501f89b809d50000501b4014edfb6f125cde4f115bcf7d90c000501b401afd7c703000501b40189c4db6dbdb324bf91228cab15f2d70f000701b401a8d302000601b401d52281210c9106001a01b401ad01000501b4010c972ba109861580a7d2fdb709c5fadff39907808d9bd4bd0397a8f5a6b301f4b2939785018081f1d59b3a9890e0f522f4f0ba930bd1d093b109ddecdf9709a1dfc7b9039fa49fdd038b9fed9301f995dfeb019dd497b34f86afb725e0b1b715c7c78f0ac1ac9d05b2abd102eef4e5018a88dd6df3c524d197228cab15fdc10df49906e8ef03aaa501ee877cd93cf32281210c970bab0ae50983038101e701a5694d372321150f0b07050301130ea5010101b1003b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1451,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 151 0xea702000506019d01000506019701000506018d020100000e870700050601f50100050601f10100050601e90100050601e70100050601e30100051a01db020f19140415090b0601330e080c050200000dd91500050601d10100052301c702050109101818150101191106010d0301070112050dc5020300000db11e00050601ab0100050601a5020100000da302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block71 (.cons fangEightIntervalAt1381component_01Block70 (.nil)))
      30 112 0xfd30200050601c70100050601b10100051c019f02020105430263120501072a0d0b010e050200000f9d17000506019501000506019101000506018b020100000f810700050601ed0100050601db0100050601cf0100050601bd0100050601b5020100000eaf02010900390101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block73 (.cons fangEightIntervalAt1381component_01Block72 (.nil)))
      30 143 0xfd30200050601c70100050601b101000522019f0202030005470119120501155f0e0b0218081a0f0114050200000f9d15000506019501000506019301000506018b020100000f810700052501ef02020201302207020212091501010e03010302010214050eed020300000edb2000050601cf0100050601bd0100050601b5020100000eaf02010900390101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1447,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2633 0xea102000c9f2ba509861586d3f9c1cb09c8ebfd86c507829bfdeb990398a3ff829701f4fbffb4c10180a8c8eadf3aa9dba4f122ffb6e2f70bd592a0fd09e0e598ab09a7eab2b103a0a1ddb9038da3bbbb01f9e184ef019d9cc6cf4fbaa5bf25ebe5cb63000901b301b3fc9d03000601b301b2b96ebbdd24e99f2280a7168bf90e000701b301acbd02000601b3019b21f5210c9f06001a01b301a001000602e901a32ba90986158dc4b3809f09cbfc9797b10784c1bbd5b50399a9b2b2bb01f5cc84d1bd0180d2bfb0e33abce2d0ad238aeeb09b0bd8fa908909e3fd9bff09aaefe7ed03a1a9ded5038ea5a2cf01fab2d2b371e8bcdd49afbac725f8949f5d000901b601b5dea903000501b6018adfd56edfe924f5a32280a71693950f000701b601adc902000601b601af21f5210ca306001a01b6019b010100000e9102000cab2bb10986159ba5a5fdc709d29ccbb98907898cb7a9ed039bb499938301f6ec8f8bb50181a6acbceb3ae2f1a7a523a1ddcae30be0c9eea109eaada3a709b0fad2e503a3b9e18d0390a8f0f701fbd5edbb72b2d4d55f000501b30190f1c703000901b301b9a2c103000601b301ba8d6fa881258dab2280a716a1cd0e000701b301afe102000601b301d721f5210cab06001a01b30190010006049401af2bb5098615a295dfbc9b09d5ace5c9f5078bb1f59489039cb9ccc3a701f7bc94a8b10181d0a382ef3af5f8d2e123ad9598870be4b1ddad09edc5a6fb09b48088a103a4c1e2a90391aad88b01fca7baff72d7e0d155000501b1019da09b03000901b101bb84cd03000501b1018be7a96fcc8d2599af2280a716a8e90f000701b101b0ed02000501b1013deb21f5210caf07001901b1010e8b0101000001070081000cbd2bc3098609e0a5c184ef0793b58dc7eb03a08cc0aca501f9d4a6cde30182e381f7fd3bb8d2aaf323d597e6c50bf1dda29709f8d9b3e109bed383b303a89de6cb0394f1819101fec58aad73d9cac35b000501b001c8c3c103000901b001c19bf703000601b00185cb79fbe325c3bd2280a716c28b0e000701b001b4d702000601b001b121f5200cbd06001a01b001f9010005048a01f502000cc12bc7098609e3b5db95db0795dacbb28703a191f3dcc901faa4abeadf01838cf8be813bcbd9d6af23e0cfb3e90bf5c591a309fbf1b7b509c1d8b8ef03a9a5e7e70395f2e8a501ff96d7f173fed6bf53000501ad01d4f29503000901ad01c2fe8303000601ad01b2e779fbe325cfc12280a716c9a70e000701ad01b5e302000601ad01c521f5200cc106001a01ad01f4010006079901c72bcd098609e88e82aefd079992e891b103a2da80e4ff01fb9cb3d6990183cbeaa7873be8a4d7c923f1e2e7df0bfba0f7f50a80d5bcf309c6a0c98903aaf1e9d10397b5c3830280918c9774b6a8b94f000501ad01e7b89303000901ad01c5d19503000501ad018df6d179fbe325e1c72280a716d4910f000801ad01b501000601ad01e321f5200cc706001a01ad01ed0100050cac010cc92bcf098609e9d68fb7b3079aa5c786bf03a39cdabd9101fbc4b6a4d70183e0e5ca893bf1e8ada723f7beceb10bfd94efbb0a82a1bedd09c7e3a3e703abb5ea9f0397f6b6cd0280b9f2f974c8eeb750000501b001edcfbd03000901b001c6c29b03000601b0018d9f79fbe325e7c92280a716d7df0e000701b001b7fb02000501b0013eed21f5200cc907001a01b001eb010005038f01e702000ccd2bd3098609ece6a9c89f079ccb84f0db03a4a28dedb501fc94bbc1d301848adc908d3c84efd8e32482f69bd50c80fcdec70a85b9c2b109cae8d9a303acbdebbb0398f89de102818bc0bd74edfab349afbac726f9fe915b000901df01c8a4a703000601df01babb79fbe325f3cd2280a716defb0e000701df01b98702000601df018121f5200ccd06001a01df01e601020000130600050801173a090101010101191503110201010416000000030b0f0a080615037502013013060e23000a0abf010cd32bd9098609f1bed0e1c107a083a1d08503a5ea9af5eb01fd8cc3ad8d0184c9cdf9933ca1bad9fd249489cfcb0c86d8c5990a8a9dc7ef09cfb0e9bd03ae89eda5039abaf8bf028285f4e375a5ccad50000501b0018cc48f03000901b001caf7b903000501b0018efea579fbe32685d32280a716e9e50f000701b001bad902000601b0019f21f5200cd306001a01b001df01000502dd01dd02000cd52bdb098609f386dde9f707a19680c59303a6acf4cdfd01fdb4c5fbcb0184dec99c953caafeafdb2499e5b69d0c88ccbcdf0a8be9c9d909d0f3c49b03aecdedf3039afbec890282aedbc575b892ab53000501ad0192dbb903000901ad01cbe8bf03000601ad0194f379fbe3268bd52280a716edb30e000701ad01bb9f02000601ad01a921f5200cd506001a01ad01dc010005059f010cdb2be1098609f7df85839907a4ce9da4bd03a7f581d6b301feaccde78501859dbb859b3cc7c9b0f524aaf8ea930c8ea8a3b10a90cdcf9709d5bbd4b503b099efdd039cbec6e70283a98feb75efe4a550000501aa01a5a1b703000901aa01cebbd103000501aa018fd8dd79fbe3269ddb2280a716f89d0f000701aa01bcf102000601aa01c721f5200cdb06001a01aa01d5010100000dcb02000ce52beb098607aaabf7ee8303aac2c28f8d01fff4daefbb018686a3b4a53cf79bddcb24c7c3ebad0c97ebf98f0a98c9d8a909dd899a8b03b2edf2e3039f8388d90284f591d576ccc29b49afbac727c496895b000901a401d2f0ef03000501a40190c9e379fbe326bbe52280a7178aa30f000701a401bfcf02000501a4013ff921f51f0ce507001a01a401ca01000501a401b502000cf92bff098603afddc380c1028384f580a70187d7f492b93dd6c0b6f72580d9ede10caaf3a4cb0aa8c1eacd09eca4a5b703b895f8ef03a48c8cbd02888d95a97885fe8747000501a40181ffad03000901a401dbdbab03000601a401abef79fbe326f7f92280a717aeaf0e000701a401c58b02000601a401dd21f51e0cf906001a01a401b4010200000daf02000cff2c85098603b1a5d088f70283fcfcebe1018896e5fbbf3df38bb8912591eda1d70cb0cf8b9d0aada5f08b09f0ecb5d103b9e1fad903a5cee79b028987c9cf78bdd0814d000501a10194c5ab03000901a101deaebd03000501a10192efd979fbe32789ff2280a717b9990f000701a101c6dd02000501a10140fb21f51e0cff07001a01a101ae01020000000d832c89098603b2ab83b99b0284cd8288dd0188c0dcc1c33e8692e3cd259da4eefb0cb4b6faa90ab0bdf3df09f3f1eb8d03bae9fbf503a6d0ceaf0289d9979378e2dbfd4a0005019b01a0f3ff030009019b01e090c9030006019b019cf579fbe32796832280a717c0b50e0007019b01c7e9020006019b018f21f51e0d8306001a019b01a9010005019b010d852c8b09860284f584d79b0188d5d7e4c53e8fd6b9ab25a380d5cd0cb6aaf1ef0ab289f5c909f5b4c5eb03bbadfcc303a791c1f9028a81fdf578f5a1fb49afbac728a78ba91481a79f0abdd1c105e181cf02edf3a90193b3c379fbe3279c852280a717c4830df49906e6bb03c8af01edb37cad419921f51d0d850ba70ae50983038101e701a5694d372321150f0b07050301130da701010198003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1447,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block75 (.nil))
      31 2784 0xfd902000bad2ab3098620c4aecab7e713c2cf9387f108efde94a6bf06c0efdbd7fb02faca86e29501e392eabaf376fdd69eed368aca8e8320b9c688b50ae8c282e70985f8b09108d18ffec30381fdbadb02f0afffc101e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7abcc166b7872292ad2280a714be9b09a7f506ea89038da701eeb176d738e120af230bad019f001a01d801d801000501d80104011a100a14021801190e07030c030406121200070c94010fcd02000bb32ab9098620d5c7da94b913ccf7e9a5ef08f4b6bbbfe106c4a7f8b7a502fc9293eacb01e48af2a6ad77bcc887f336a7958f9d20cad9bcab0aee9de9b9098adcb5cf08d5d88edd0383c9bcc502f1f2da9f01e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57afd9f66ed9922a4b32280a714c98509aceb06edd7038ef901efaf76d738ff20af230bb3019f001a01bf01cc01000508f101b702000bbf2ac5098620f7f9f9cddd13e1c995e1eb08fde789f2a506cb98b1f5f902ffa2adfbb701e5fb81fda178baabd9ff36e0ab91d120ed80a4970af9d5b6dd0994a4c0cb08dee8af910386e1c09902f4f88fdb01eabac08f5a000601bc0193c08523c385eb15a89d8d0b9589930f000501bc0185dfcb0181f5997bfedb67d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab76d739bb20af230bbf2b001a01bc01b601000604b701c92acf09862194cebebdbb13f2e2a5bebd0985cfcb9cb306d0f68cbfbf0381efeeb49101e7c38f85d779a3948989378ffdbea72189cba5b10b83998cbb099ca0c9dd08e6b5f4e70389b5c39f02f7bcd1cd01ec86c1f956000601bc01d7c0d323e1fabd15bae38b0b9ee4d50f000601bc01b2dd0182e69f7ceacd68b3db22e6c92280a714f0df09bef106e6bb0394fb1e000601bc01ed20af230bc906001a01bc01a501000511e5010bcb2ad10986219aac99878113f69ac29de7098797d8a4e906d288ebb4cd0382b2c88ca301e7eb91d49579b88fac8b3799c19485218fa78c830b858d8481099deccbc708e7f8cfc50389f9c3ed02f7fdc59701ecafa8db5700060dc301e58dc923e891e715bebdf10ba0ddaf0f000501bf0188f6c70182fced7d809768c5e122eccb2280a714f4ad09c0c306e6bb0395c11f000501bf0139f720af230bcb07001a01bf01a101000502fb019b02000bcf2ad5098621a5e7ce9a8d13fd8afbdcbb098aa7f2b5d506d4aea99ee90383b7fbbcc701e8bb96f19179e285f28f37acc8bfc1219aded9a70b88f4f38d09a184cf9b08eafe8581038b81c58902f8ffacab01ed80f69f5a000601bc0180a7b523f4c0bb15c5f3bd0ba4cee30f000501bc0189fe9b0183aa897dabab68e9ed22f8cf2280a714fbc909c3e706e6bb0396cd1f000601bc018b20af230bcf06001a01bc019a0100050ace010bd12ad7098621abc5a8e3d31480c398bbe5098befffbe8b06d5c18893f70383fad594d901e8e399bfcf79f781959137b68c959f21a0babff90b8ae8ead309a2d0d18508ecc0dfdf038bc5c5d702f9c09ff501eda9dd8157000601bf018df4ab23fad7e515c9cea30ba6c7bd0f000501bf018ac2850183c0d77dc0f568fbf322fed12280a714ff9709c5b906e6bb03979301edb376d73a9520af230bd12b001a01bf0197010100000f9102000bd52adb098621b780ddf6df1487b3d1fab9098f8099cef706d7e6c5fe9303858088c4fd01e9b39edccb7aa0f7db9537c993c0db21abf28d9d0b8ed0d9df09a5e8d4d908efc6959b038ccdc6f302fac2878901edfbaac560000601bf01a98e97248786b915d183ef0baab8f10f000501bf018bc9d90183edf37dec89699fff238ad52280a71586b30df49907829103989f01f4f97cad3aa920af230bd52b001a01bf0190010200000f8702000bdb2ae1098621c899edd3b11491dca898b70993d8c0e89906db9ee2ddbd0386c895cdb301eaaba6c8857adfe9c49b37e5dec1f521bd85c1930b94acc0b109aaccda9708f48ea5b5038e99c8dd02fc84e1e701eef5deeb6000060ab301d1f4f92499ccb715dc94a10bb0a2ff0f000501de018d95970184b1dd7eace769d691239cdb2280a715919d0df4990785df0399f101f5f77cad3ac720af230bdb2b001901de010f86010200006f0401194105140801180c0804010e0000003b0b0157050202190e071b010c25000a0a8f010be72aed098614a6add4d4b3099d898f9add06e28f9c9c910389d8afde9f01ec9bb69ef97bddcd96a7389ef4c4a921dfaca8ff0b9fe48dd509b494e59308fd9ec5e90391b1ccb102ff8a97a301f0eac7b751000601bd01a3c2bd24bed8b315f2b5850bbbf79b0f000501bd0190ac930185b9b17faea36ac2b523c0e72280a715a6f10df499078cfb039d9501f7f37cad3b8320af220be72b001a01be01f3010103000701be01e102000bf32af9098614baff8190af09a6b9ddcda106e8ffd5dae5038ce8c9ef8b01ee8bc5f5ed7cdbb0e8b338d88ac6dd2281d390eb0bab9bdaf909bddcf08f0986aee69d0394c9d08503828fccdf01f2dfb08354000501be0150f5908124e3e4af1688d5e90bc7cbb710000501be0193c38f0186c1850180afdf6baed923e4f32280a715bcc50df49907949703a0b901f9ef7cad3bbf20af220bf32c001a01be01e001020000010700810ed502000bfb2b81098614c8dff48dd709acda91eef906edcad1af9d038ef3b0cfd301efabd0afe57daf9df4bb38fe999dd52298c2abb30bb2ebb99109c48cf7b7098cb9d1950396d9d2bd0384939b8701f482cb8b5e000601ba01abc3d924fcc1d71697c1810bcfae9f0f000501ba0195d2b701879bbd018186876bf6f123fcfb2280a715cafd0df4990798ff03a2d101fb977cad3be721f5220bfb2c001a01ba01d4010200000ec302000c872b8d098614ddb1a0c9d309b68ae0a1bd06f4bb8aedf1039283cae0bf01f19be086d97ead81c6c739b7afa08922bae9939f0bbea386b509cdd582b30995c9f1c90399f1d691038798d0c301f5f7b3d75a000501b70151fd919d25a1cdd316ade1e50bdb82bb06d5e2b50398e9b30188a391018287c36ce39524a1872280a715e0d12c000701b301a5f502000601b301a321f5220c8706001a01b301c201000602e9018d2b93098614e7d9f6e7d109bae387badf06f7f3a7cd9b0393cbd7e8f501f293e7f2937eebf3afcd39d3faa1a322cbfcc7950bc3feed8709d2b987f1099a9281e3039bbdd7fb0388dbaba101f6f1e7fd50000601b601c5bbed25b493d115b5edb50b000501b601ac82e703000501b60188e6fb6d99a724b38d2280a715ebbb0f000701b601a7c702000601b601c121f5210c8d06001a01b601b9010100000eb502000c912b97098614eecab0a6a509bdf3a1cbcb06fa98e5b7b70394d18b999901f2e3ed8f8f7f95e9f5d139e781ccdf22d7b494b90bc7e6dc9309d5d18bc5099d97b79f039cc5d9970389dd92b501f7c3b5c15a000501b3014edfb6f125c0c2a515bcf7d90c000501b301ade4f303000601b30194976dbdb324bf912280a715f2d70e000701b301a8d302000601b301d521f5210c9106001a01b301b401020000000c972b9d098614f8f386c4a309c2cbc8e4ed06fdd18296e103969998a1cf01f3dbf4fac97fd4dbded73a83cccdf922e8c7c8af0bcdc2c2e509dab5918309a1dfc7b9039e91db81038b9fed9301f8bde9e7019d9cc6cf4f86afb725d388a315c7c78f0abdd1c105b0b88502edf3a90189d8816df3c524d1972280a715fdc10df49906e6bb03aaa501edb37cad3cf321f5210c970ba70ae50983038101e701a5694d372321150f0b07050301130eab010101b6003b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1447,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 134 0xead0200050601a301000506019d010005060193020100000e8d0700050601fb0100050601f70100050601ef0100050601ed0100050601e70100052001e102080201010101150439060202023f0702020212050200000ddf1b00050601d70100050601cb0100050601b50100050601af0100050601ab020100000da902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,2,true⟩,⟨1447,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 134 0xead0200050601a301000506019d010005060193020100000e8d0700050601fb0100050601f70100050601ef0100050601ed0100050601e70100052001e102130202150f0d18130101010101320b04070112050200000ddf1b00050601d70100050601cd0100050601b50100050601af0100050601ab020100000da902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block76 (.cons fangEightIntervalAt1381component_01Block77 (.nil)))
      32 406 0xfdd020d080402012e021816012e100404030110050200000fdb1a00052101cf020f020712042a061302021b0e0a0c050810050fcd020300000fb91c00050601a70100050601a301000506019d010005060199010005060193020100000f890700052f01f502090209062e021508023302170c050200000ee3020a0148611102022d120d0a050ee1020300000ed52a00050601c50100050601bb020100000eb5020109003201010a2d01020103030103010148541a1224020f0c10000000131a0e0109145822010b0b031a170e000025000801c0010bab2ab1098620bed0efeea113bf96f6a8c708ee96879e8906bfdcfce2ed02fa87ad8a8301e2eae7ecb576e8dafbeb368186b8a520b3eaa1e30ae6ce8ba10984acaea708cfcda3e50381b9ba8d02efef8bf701e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7aa6f766a581228cab2280a714bacd09a6a306e8ef038ce101ee8776d738d720af230bab0ba70ae50983038101e701a5694d372321150f0b07050301130fdb010101b800070101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1381component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block79 (.cons fangEightIntervalAt1381component_01Block78 (.nil)))
      32 215 0xfdf02150402020101190e022d04040101260410070502010116050200000fdb2000052101cf02072a010217040a0b0101030b0202040410050fcd020300000fb91c00050601a70100050601a301000506019d010005060199010005060193020100000f890700055c01f502021912040214040b02040416051109090204070114050200000ee3020a10010f2227010301010101180e0b1910050ee13200051f01d70216010116022e0f06010101012e030a030402020414050ed5020300000ec52000050601bb020100000eb7020109003d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1381component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1381component_01Block80 (.cons fangEightIntervalAt1381component_01Block74 (.cons fangEightIntervalAt1381component_01Block68 (.cons fangEightIntervalAt1381component_01Block62 (.cons fangEightIntervalAt1381component_01Block56 (.cons fangEightIntervalAt1381component_01Block55 (.cons fangEightIntervalAt1381component_01Block54 (.nil))))))))
      32 115 0xefd0200050601f90100050601f30100052201ef02050101121e180d04030201010d091305010a0f01141700052701e90100050601df0100052101cd0201900a0c02180f0402010101150219020b040812050200000ebb1c00050601af01000506019f020100000e95020109003d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1381component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1381,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1381component_01Block81

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1381, 1, false)] 1441 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1381component_01_closed
