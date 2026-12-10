import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2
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
  private theorem rankEight1155Head1301component_03Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1895 0xdad2b93098614b7c4868db109a4f0b1a8ff06e7ec8284bb038ca5bb8dd501ede3a3bbb37cc6a4eead38cebfa6c321fbf2e3f50ba9a6a1a70a86d485e109c8c4c89303acf1accb039896edb10281aab4ad52000a01b0018ddbb303000901b001a6c3f503000501b0018ecbcb78bd872894ad208fd7188c9b0f000701b001b8cd02000901b001210dad03001a01b00191010100000f8302000db92b9f098609ad9cf589c306edfbcda98f038f89d1d8c101efb8fde8a77db69daab93981b09ef7229ab6c5e10bb3bceccb0a8fd8ba9d09d191928703aff2e8df039b85dbad028391d8b954000a01b001af88a703000901b001aba5e103000601b001cbdf79a9ab28b8b9208fd718a1ef0e000701b001bbd902000b01b001b901001a01b00182010200000f8102000dbb2ba1098609aecf80aef906eefe99ef9d038fc5808fd301efdcccefe57dc8f1b4bb3989edddd5229fc1ebb30bb595f9910a919998a709d2c8c98503b0b3888d039bc2edd70283b89ebb018bf6cb8f41a6a38725b4cf60000908d10105ac8bb304000501d8018fe18d79bbb128bebb208fd718a5bd0f000701d501bc9b02000901d501200dbb03001901d5010f80010200000617011404781305270c03020f020e0000001c031d100117081003022a091007010128000c05da01c52bab098609b5c9b8ea8706f48b98cde30391ede8a3ad01f18ed8959b7ea695e6c539b4a197ab22b8faa7cd0bbdd3b7ef0a98dceed909d9dddbfb03b2f4a4f3039df4c9a901f8acabff76cea1ab4e000501ac01bd9802001209c50190cbf35bdbbf28dcc518b7c30c000701ac01bee502000b01ac01c501001a01ac01f301000502d501eb02000dcd2bb3098609bb91e5ffdf06f895cae69b0393dba1fff501f29d94b3937ef0e68ecd39d69792a322cda7be950bc4b7ea870a9edfe78109dfbbb7f303b4f5a2ab039fe992d101f9bf8b977794aca352000501a901d293f103001201a901a1ab5bdbbf28f4cd18c5fb0b000701a901c0ed02000b01a901cd01001a01a901ea01020000000dd32bb9098609bfa887f08106fb9db0b8c503958dada5ab01f38881c9cd7fa8e2acd339efcfcebd22dcc9af8b0bc9c38fd90aa3a2819f09e3e1dced03b6b680b503a1a0c9cf01faad92c977c8f4bd55000501ac01e1f0af03001101ac0191e1b55bdbbf2986d318d0e50c000701ac01c2b302000b01ac01d301001a01ac01e301000504a401dd02000dd92bbf098609c3bea9e0a306fea5968aef0396bfb8cae101f3f2eee0877fe0decad93a89888ad722ebeba0810bceceb5ab0aa7e49bbd09e88881e703b7f6debf03a2d880cd01fb9b99fb77fdbcd741a6a38723f1cced5a001201d401a1bf5bdbbf2998d918dbcf0b000701d401c3f902000901d4011f0dd903001a01d401dc0102000015020101011502192b02020613180c0801041200000007011e110712120201010111200c0b02102c000a06e5010ddf2bc509860781acfbdd990397f1c3f09701f4dddbf6c1018098dae8df3aa2c0c6f122fb8d90f70bd3d9dafd0aaca6b5db09ecaea6e103b9b7bcc903a48fb7cb01fc89a1ad78b284f14a000501a40181a9ab03001101a40192e1c95bdbbf29aadf18e6b90c000701a401c5bf02000b01a401df01001a01a401d501000506dc010df12bd70986078ac4acd497039c87e5e0b901f79ea3b9ef0181c0cfc2f13aeee9fbbf23a8f2e3d90be2fbcbf30ab9ed84b509f9a195cf03bdf9d6e703a8b5dcc501fed3b7c379cfddbf4a000501a701b0bee503001201a701a1e75bdbbf29e0f11986f70b000701a701ca9102000b01a701f101001a01a701c1010100000ebb02000df72bdd0986078dcc92a6c1039db9f185ef01f88990d0a90181f8cbe0f73b88a2b7d923b894d4cf0be886f1c50abeaf9ed309fdc7bac903bfbab4f103a9ed93c301ffc1bef57a84a5d941a6a38724c09ba35b001101a50194e1f15bdbbf29f2f71991e10c000701a501cbd702000901a5011e0df703001a01a501ba01020000010700810eb702000dfb2be10986039eb0cdf49301f8d0aedfa501829df3f4fb3b999db59523c2ab9ff30bebb98ad10ac1b0dae70a80b6a8c503c0baf3cd03aae7b89748000601a101a7ab9503001a01a1018ccd5bdbbf29fefb1998fd0b000701a101ccdb02000b01a101fb01001a01a101b6010200000eb502000dfd2be30986039eebfcaba501f8f3fde6e30182b0c7fefd3ba1daf3f323c7b6c5c50bed9297970ac2f1b8f10a81eddfc303c0fb92fb03aba4cac144000501c8017ab8edf304001901c80195a1fb5bdbbf2a84fd199ccb0d8d8906b6ab03cd9d15000a01cb010dfd02001a01cb01b401020000070a040b0c011d12061203010106132a02010301140000000b0b03032c060c232f13020302010e2c000a01a2010e892bef098601fac9d893d70183a0c0bb893bd4cbeca723e5faa7b10bf7a8e2bb0acbf5edad0a8abaa9b703c3fccf8f03ae93b8bd01c3f2e9957ba1fea741a6a3871dd79bc911e7c3df09aa8581049edfaf02c5d2e90196a28f6cc6a32aa989208fd713a3810bc5b106b6ab02f5e501e0a375bd35b320851d0e890ad70a950983038101e701a5694d372321150f0b07050301130ea70101019800310101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block0 (.nil))
      30 2490 0x6069301c12aa709861ff3decea4e313929f95afd508d9dfcfc49b06b0dfdcbac702f39fefec8901dedff6a79f74d6e8d1c13584c6eaef1fe990f3a90acddafbe309b5acadc508fb93aeff0391e48f9702feb18fd501f188efc16dc9ecef5a000501e401c3a4a503000901e4019bf2f303000501e40185ca9770eec325cfc1208fd716c9a70f000813a801e301000601e401c52085220cc106001a01e401b10101000015032e023f1c0506070a01010c0000001303130a1829072f0c03050401010e24000501010704b10100000cc72aad0986208385cac0b5139bb6c6a6d308ddf5f1b4bd06b3e7c28cf102f4d1fb91bf01dfcae3bdd9758ee4efc7359dffa7891ff8b2e49f0ad2e6a1b509b9eec7e308ffb9d3f90393a4eda102ffe8c6d301f1fcc1c76dfeb5895d000501bb01d4e78303000901bb019eb3a503000601bb018aa171a4d525e1c7208fd716d4910e000801bb01b501000601bb01e32085220cc706001a01bb01a701000504b001a502000cc92aaf0986208892c99efb139ebeabf8fd08dfa7fcd9f306b4ea8ed2ff02f58da9c8d101dfeeb2c59775a1b8f9c935a6bce5e71ffdbe89f10ad4bfadfb09bbafa5ed0980f18af70393e58ccf0380a5d8fd01f2a387c96e8ff7e75e000501b801dad2cd03000901b8019f9e8b03000601b8019fcf71b6db25e7c9208fd716d7df0e000701b801b7fb02000501b8013eed2085220cc907001a01b801a40100050ed6010ccd2ab309862092acc6dc8713a4cdf79dd108e28c93a4df06b6efa7df9b02f68486b6f501e0b5d0d49375c6e18dcd35b7b7e3a32087d4d5950ad7f1c78709beb0e2810983dff8f30394e5cbab03819ffdd101f2f093cd6eb2fda35b000501bd01e6a9e103000901bd01a0f3d703000501bd0186caab71dae725f3cd208fd716defb0f000701bd01b98702000601bd01812085220ccd06001a01bd019d01010300070ab1010cd32ab9098620a1d3c2f7d913ade5a894cf08e6a2b5958106b9f78db1c502f7b691dcab01e1a0bdeacd75feddabd335d0f09fbd2096f6c68b0adcfcecd909c2f2fc9f0988869ded0396a6a9b50382d7b4cf01f3e3e5d357000a01bc01f7ec02000a0d9401a3b48903000601bc018ab57290f92685d3208fd716e9e50e000701bc01bad902000601bc019f2085220cd306001a01bc019301010000109102000cd52abb098620a6e0c1d69f13b0ed8de6f908e7d4c0bab706baf9d9f7d302f7f1c093bd01e1c48cf28b7691b1b5d535d9adde9b209c81ebdd0aded5f99f09c4b3daa90989bdd4eb0396e6c8e3038394c6f901f48aabd560000a0aa501fdd88903000901b601a49eef03000601b6019fe372a2ff268bd5208fd716edb30e000701b601bb9f02000601b601a92085220cd506001a01b6019001020000108702000cdb2ac1098613ba84beddf708ebeae2aad906be81bfc9fd02f9a3cbb8f301e2aefa88c576c9add3db35f2e69ab520aba3dcd30ae3e19ef109c8f5f4c7098de3f9e50398a7a6ed0384cbfdf701f4fdfddb5a000a01e3018f9ae703000901e301a6dfa103000501e30187dfed72d991269ddb208fd716f89d0f000701e301bcf102000601e301c72085210cdb06001901e3011086010200001b0201010203260301062b02033f040610000000140a05193f01010118150201030905020303122d000a0bc3010ce52acb098613c9abbaf9c908f2e59ae5e706c38ebea8c302fbccb3cccd01e3e185adfb77a6d285e5369d99d48b20c4dc98ed0aec9eddcf09d0b9caf90994f98cdb039ae8c3d30386fdd9c901f6bedbe551000a01b301acb4d903000901b301aaf59f03000501b30188cad373b3af26bbe5208fd7178aa30f000701b301bfcf02000501b3013ff92085210ce507001a01b301f701010000000cf92adf098613e7f9b3b0ed0980da8bdc8306cda8bbe5cf03809e83f48101e6c59bf8e778e19ae9f936f280c7b720f7cd91a10afd99db8b09dfc0f7dd09a3a3b2c7039feafd9f038be190ed01f9c097f957000a01b601e6e8bd03000901b601b3a19b03000601b601a09f74e7eb26f7f9208fd717aeaf0e000701b601c58b02000601b601dd2085210cf906001a01b601d901000504a301d102000cff2ae5098613f190e4a7eb0984f0adcca506d0b0a1b7f90381d08f99b701e7b0898fa179999787ff378bb983d12186ef82970b82a580dd09e48391fb09a7c9d7c103a1abdba9038d98c7eb01fab3e9ff54000901b60125f8ab9b04000901b601b5e1cd03000501b6018ae0a9759dfd2789ff208fd717b9990f000701b601c6dd02000501b60140fb2085210cff07001a01b601d0010200000fcb02000d832ae9098613f7a0afccbf0987d4c4979106d2b5bac4950382c6ec87db01e7f7a79e9d79bebf9c83379cb4818d219185cdbb0b85d799e909e784ce8f09aab8c5bd03a2ac9a85038e92ecbf01fb80f6835a000a01b7018482af03000901b701b7b79903000601b7018b8575c289279683208fd717c0b50e000701b701c7e902000601b7018f2085210d8306001a01b701ca0102000001070081000d852aeb098613faa8959ee9098986cfbcc706d3b8878aa30383829abeed01e89af6a5db79d193a68537a4f1bfeb219690f38d0b87b0a6af09e8c5ac9909abeffcbb03a2ecb9b3038ecffee901fba7bc855b000901b6012689edf904000901b601b8a1ff03000501b6018ba0b375d48f279c85208fd717c4830f000701b601c8af02000501b60141992085210d8507001a01b601c7010100000fa702000d9d2b830986149f85d8fae10999dfd6fdcf06dfd79dd3cb0388cac7d4c501ebc6aaffc37bb1849e9d388ad3b0d321d398b6e50b9bddbcf709face959109bd8990a303a8efb1db0394addae101fef6849d5a000a01b301e19fc303000901b301c2a3c703000601b301a0db77acd727e49d208fd717efab0e000701b301b4bd02000b01b3019d01001a01b301a601000502fd010da12b87098614a595a49fb5099cc3edc8bb06e1dcb6dfe70389c1a4c2e901ec8dc98ebf7bd6acb2a1389bceae8f21ddaf82890b9f8fd68309fdcfd1a509bff7fe9f03a9eff0b70395a7ffb501ffc390a151000a01ca01ecaebf03000901ca01c3f99303000601ca01cbb777d0e327f0a1208fd717f6c70e000701ca01b5c102000b01ca01a101001a01ca01a101010000120a1103452d0501040f02040c12000701bb010f9f02000da32b89098614a89d89f1df099df5f8edf106e2df83a5f50389fcd2f9fb01ecb19895fd7be980bca338a48beced21e2baa7db0ba0e8e2c909ff90afaf09c1afb59d03aab08fe50395e591df01ffe9d6a3018bf6cb8f41a6a38724f1f5fd11e7c3df09aa858105c4e3f902c5d2e9018de0e577e2e927f6a3208fd717fa950d8d8906b6ab03b68301e0a375bd35b32085210da30ad70a950983038101e701a5694d372321150f0b07050301130f9e010201b400350101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block1 (.nil))
      31 2418 0xbd529bb09861de0a192b39f11ecfaa4d1f9088eceeddfb705f9d3b6f0d302da9aa4cabd01cfdcc9938b6ce7acb4d531baceaf9b1dd6af82dd09f28fd69f08e484d5a908ade295eb02f6d6f1e302e4cbb1f901e0e7aad5018bf6cb8f47a8d6e52287f38913b9d1ed69000501b701eeebef02c5d2e97cc8e36cc6a3238ad5208fd71586b316000701b701989f02000601b701a92085220bd506001901b701128d02000601b701db29c109861defc88ecef111f691d5c8f70892e58fcfd905fcdb9cc2fd02dbccafeff301d0c7b6a9c56d9fa8d2db31d486ebb51de5d0f3d309f79afbf108e8c6efc708b288bae502f897cfed02e682e8f701e1dafcdb66cca1b55a000501b70199b5e703000901b701f1aca102c5d2e97d88ed6cc6a3239cdb208fd715919d16000701b70199f102000501b7013ac72085220bdb07001a01b701ff01010000000be729cd09861e8e968786951288c0b7b6f3089b91d3b09d0682eae7e7d102deb0c6badf01d29d90d6b96e8fa18ee73286f7e3e91e8494d5bf0a81b1c79508f1cba48308bad584d902fb998c8102e8f1d6f301e3c2a0e767b5b1e961000501ba01bcbba303000901ba01f6ad8502c5d2e97e89816cc6a323c0e7208fd715a6f116000701ba019d9502000601ba01832085220be706001a01ba01e30101000011c902000bf329d909861eace3ffbdb9129aef99a4ef08a3be9790e10688fab38ca502e194dd85cb01d3f2eb83ad6eff99caf332b9e8dc9d1ea2d8b7ab0a8bc892b908facfd8bf08c3a1cecd02fe9ac89502ebe0c4ef01e5a9c4f3689ec29d64000501b701dfc0df03000901b701fbade903000501b70189956cc6a323e4f3208fd715bcc50e000701b701a0b902000601b701bf2085220bf306001a01b701c80100050fad010bfb29e109861ec197fab7d112a78eafee9708a986c4a6b9068d84e5a4dd02e38296e29301d581a7a1a56fc9e9f2fb32dbded7951eb785cdf30a92acc4d10980d2d0e708c8ffaac503809bc5cd02edd58e9701e6c3dcfb68e4cd9541a6a38722f6ef8763000801d60104fed98102c5d2e97fdecd6cc6a323fcfb208fd715cafd17000701d701a2d102000501d7013be72085220bfb07001a01d701b7010100001f031a051304080507060b020202011816021801141a000708fa01119f02000c8729ed09861edfe5f2eef512b9bd91dc9308b1b38886fd069394b0c9b102e5e6adacff01d6d781ce9970b9e2af87338ecfcfc91ed5c9afdf0a9cc38ff50989d785a308d1cbf4b903839d81e102f0c3fc9301e8ab818769cdddc95f000501bb0199f4c303000901bb0183d9e503000501bb0180dee16ce39524a187208fd715e0d10f000701bb01a5f502000601bb01a32085220c8706001a01bb019e01000501bb019302000c8d29f309861eef8cef8ac712c2d4c2d39108b5c9a9f79f06969c969bdb02e798b8d2b501d7c1eee4d370f1decd8d33a8888be31ee4eba0d50aa1ceb5c7098e999fc108d5f299b30384dddfeb02f1fbb39101e99ed38d6a82a5e35e000501bb01abb7a103000901bb01869a9703000601bb019eeb6d99a724b38d208fd715ebbb0e000701bb01a7c702000601bb01c12085220c8d06001a01bb019201020000118b02000c9129f709861ef9a6ecc7d312c8e48df7e508b8adc0c28b0698a1afa7f702e88f95c0d901d8898cf3cf719786e19133b983899f1eef81ebf90aa580ced309919adbd508d8e187af0385de9ec702f2f5d7e501e9ebdf916aa5ab9f64000501bb01b78eb503000901bb0187efe303000501bb0181c9c76dbdb324bf91208fd715f2d70f000701bb01a8d302000601bb01d52085220c9106001901bb01118a0102000010ff02000c9729fd09861f88cde8e3a512d1fbbeeee308bcc3e2b2ad069ba994faa102e9c1a0e68f01d8f3fa8a8971cf82ff9733d2bbc5b91efea3dcef0aaa8bf4a50995dcf5f308dd87aca903879efcd102f4ad8ee301eadfb1976ad9f3b965000501bc01c8d19303000901bc018ab09503000601bc0189d16df3c524d197208fd715fdc10e000701bc01aaa502000501bc013cf32085220c9707001a01bc01fe010203000801bc019f2a8509861f9d81e3ddbd12de9ad5b88b08c28c8fc885069fb3c792d902ebaedac2d701da82b6a8817299d3a79f33f4b1c0b11f92d0f3b70ab0f0a6bd099bdfee9b08e2e588a103899ffa8902f6a1d88b01ebf9c99f6b9ffeb15a000501bc01dfffbb03000901bc018ddbad03000501bc0182df896ebbdd24e99f208fd7168bf90f000701bc01acbd02000601bc019b2085220c9f06001a01bc01ef010103000703b9010ca32a8909861fa79be19ac912e4aaa0dcdf08c4f0a692f106a1b8e09ef502eca5b7b0fb01dac9d4b6fd72befbbba33485acbded1f9ce7bedb0ab4a2bfc9099ee1aaaf08e5d3f69d038aa0b8e502f79bfcdf01ecc6d5a36bc383ed41a6a38723ebd6cf63000901d1018fb0f903000601d10189e56edfe924f5a3208fd71693950e000701d101adc902000601d101af2085220ca306001a01d101e70101000015070363021206051201060f03010e14000701e70110d902000cab2a9109861fbbcfdc94e112f0c9b7a68708cab8d3a8c906a5c392b7ad02ee92f18dc301dbd890d4f57389cbe3ab34a7a2b8e51fb194d5a30abb86f1e109a4e4a2d708ebb1d295038ca1b69d02f990c68701ede0edab6c898ee55f000501ea018384f703000901ea0192dc9103000501ea0183df9d6fa881258dab208fd716a1cd0f000701ea01afe102000601ea01d72085220cab06001a01ea01d8010200001e3026040301011120070705030113000614010e030210081719142d071301010201011011000702fe01010700810000000caf2a9509861fc5e9d9d1ed12f6d982cadb08cd9ce9f3b506a7c8abc3c902ef89cdfbe701dc9faee3f173aef3f7af34b89db6a11fbbaba0c70abeb98aed09a7e5deeb08eea0c091038da1f4f902fa8aeadb01eeadf9af6cac94a162000501bb018edc8b03000901bb0194b1dd03000501bb018489f96fcc8d2599af208fd716a8e90f000701bb01b0ed02000501bb013deb2085220caf07001a01bb01d10101000010b902000cbd2aa309861fe9c4d0e7d7138c8fca8b8108d6fbb8f9af06aedac3aeab02f2a992fde501de98d898a374b1c0bdbd34f3cbedb31fdefaa8850acaa8e2d709b2aaf1b108f8a4c1830390e3d0bb02fdb6eb8101f0bbe3bd6da6e7b341a6a38724b7cd9111e7c3df09aa8581059a9da702c5d2e901859fbb70cab725c3bd208fd716c28b0d8d8906b6ab03b4d701e0a375bd3eb12085220cbd0ad70a950983038101e701a5694d372321150f0b070503011310b8010201be00390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block2 (.nil))
      27 2550 0x13cd02000b8f28f509861caddabec68d1181e9bf90bb0c93cbad8be107ddf5e2c1d505d5f8bfdae902c9fccbc0c701c5fdfa8d9167daadd68f2f91e69bc11ca4a3dda709b6e19f8d08afaaf8cb07fbce91b102e58ea89902d3efb0bb01d6a2988f61000601c101b6888520bbbdeb13bda58d09dafa8904d1d1fd02d2feb176dd996cc6a321b88f208fd71488890d8d8906d88303858d01e9bb75bd37cb1ebf230b8f3b001a01c101cc01000501c101c102000b9328f909861cb7f4bc83991187f98ab58f0c97fb87b89d07e0d9f98cc105d7fdd8e78502caf3a8aeeb01c6c5989c8d67ffd5ea932fa2e198fd1caebaa8cb09ba93b89908b2acb4df07febcffad02e68ee6f502d4e9d58f01d6efa49360000601c101cfe1b120c794ff13c4a69909deb9a504d3a7c913000501c10187f56cc6a321c493208fd7148fa50d8d8906dab703869901ea8f75bd37df1ebf230b9323001a01c101c001000501c101bb02000b9528fb09861cbd81bae1df118b80f087b90c9a92f4cebb07e28c84b1f705d980a5ad9302cbaed6e5fd01c6e8e7a3cb6892a9f4952fab9ed7db1cb3c5ce9d09bbecc4df08b3ed92e907fff4b6ab02e6cf86a302d5a6e7b901d795ea9560000601c101dcce8720cd80c913c7e6df09e098f304d492af13000501c1019da36cc6a321ca95208fd71492f30d8d8906dbd10386df01eab975bd37e91ebf230b9523001a01c101ba01000501c101af02000b9928ff09861cc79bb89eeb119190bbac8d0c9ec2cefaf707e4f09afce305db85beb9af02cca5b3d4a101c7b085b2c768b7d288992fbc99d5971cbddc99c109bf9eddeb08b6eecefd0882e3a4a702e7cfc4ff02d6a18c8d01d7e2f6996000060eb501f6a7b320d8d7dd13cee7eb09e3d88f04d5e7fb02c5d2e977c7ff6cc6a321d699208fd7149a8f0d8d8906de850387eb01eb8d75bd37fd1ebf230b993b001a01c101ae01020000139d02000b9f298509861cd6c2b4babd119aa7eca38b0ca58a96bdd107e986bced8505de8da48bd902cdd7bef9d701c89af2c98168efcea69f2fd5d291b11cccfe8ab709c4aa83bd08bbb0e99b088789c9a102e990a38902d7d8c38b01d8d6c89f66000601e8019cedb520ea9abb13d9a9bd09e8f6f904d8a8ad13000501e80188896cc6a321e89f208fd714a4f90d8d8906e1d30389bd01ec8b75bd389b1ebf230b9f23001a01e801050cf401060416191601110701010e2e010c0e0000001405182704051816170201050a0a20000c09bf01a7298d09861ceaf6afb4d511a6c782ecb30cade9cb96c907eeceea82dd05e297d6a49102cfc4f8d69f01c9a9aee6f969ba9ecea72ff7c88ca91ce1aba0ff09cb8eb5d508c1b3e1c3088ce7a59902eb91a0c102d9cd8cb301d9f0e0a75c000501c10148d0a08d2181c8e313e7abd509eff5b104dbd3c502c5d2e978ddc16cc6a32280a7208fd714b3b10d8d8906e6bb038bd501edb375bd38c32085230ba73c001901c10113850101000012fb02000bab299109861cf590acf1e111acd6ce91870cb299a5c38507f1b380cdc905e49cefb0ad02d0bbd5c4c301c9f0ccf5f569dfc6e2ab3088c389e51cebc1eca309cec0cee108c4b59dd7088fd6939502ec91df9d02dac7b18701dabdecab67000601c501a7f09b218d9ff712f3cd9309f3b4cd04dda99113000501c501889d6cc6a3228cab208fd714bacd0d8d8906e8ef038ce101ee8775bd38d72085230bab23001a01c501fa010200000107008112f502000bad299309861cfa9dabd0a711afdeb3e3b10cb4b192d9a307f2e58bf2ff05e59fbbf6bb02d0f783fbd501ca949bfdb369f29aecad309180c8c31cf0cd91f509d099dba708c5f5fbe108918dca9302ecd1fecb02db84c3b101dae4b2ad6a000601c101b48dbd21938bc112f6f88509f5949b04de93f713000501c1019dcb6cc6a32292ad208fd714be9b0d8d8906ea89038da701eeb175bd38e12085230bad23001a01c101f401000501c101e502000bb3299909861d89c4a7ebf911b8f5e4daaf0cbaf8da9bfd07f6fbade3a105e8a7a1c8e502d2a98fa18b01caff8993ed6aaa978ab330aab984dd1cffef82eb09d5a580f908cab895ff0895b3ef8d02ee92dcd502dcbbfaaf01dbd884b360000501bb0145d8e5a321a4ce9f1380f8db09fab38504e0d4a902c5d2e979ddd56cc6a322a4b3208fd714c98527000701bb018ef902000501bb0138ff2085230bb307001a01bb01e40102000012c502000bbf29a509861da892a0a39d11cba4c6c8ab07ffa7f1c3e505eeb6ecedb902d58da5ebf701ccd4e3c0e16b9a8fc6bf30dda9fd911d9eb2e4d709dfbbcc9d08d3bccabb089e80b98102f19498e902dfaae8ab01ddbfa8bf60000601d501a294ef21c7d3db1394fa870b000501d501e5d58d02c5d2e97adde96cc6a322c8bf208fd714ded916000701d501929d02000601d501bb2085220bbf06001a01d501c401020000260402011b06120c02130f17011a120103011218000803b501ab02000bc929af09861dc1d399fbfb11dacbc2e3fd0886a2a9fef305f3c3ebcbff02d7b68dffd101ce86eee6976bf7b3f8c93187ddb6e71db7eba0f109e7f98afb08db80a0ed08a595cbf702f3d5b5cf02e1dcc3fd01df8086c95a000601e201dfa79921e4edcd13a5d0c10b000501e201e9eb8b03000501e201c8cf6cc6a322e6c9208fd714f0df0e000701e20194fb02000601e201ed2085220bc906001a01e201aa010200001f041f111d13171905090204051200051201050301042107042e0101311602010e0f000a04ca010bcb29b109861dc6e098dac111ddd3a8b6a70887d4b5a4a905f4c6b8928d02d7f1bcb6e301ceaabdedd56c8a8882cb31909af5c51dbcf6c6c309e9d297c108dcc0fef708a6cd82f502f495d4fd02e299d6a701dfa6cccb57000501d30146ebc4bb21ead99713a8fbb30c000501d301ead5f102c5d2e97bddfd6cc6a322eccb208fd714f4ad16000701d30195c102000501d30139f72085220bcb07001a01d301a5010100000b0201012d0219180e0a1301020119011016000702f801129d02000bcf29b509861dd0fa9697cd11e3e2f3dafb088ab8cbef9505f6cbd19ea902d8e899a58701cef1dbfcd16cafb096cf31a195f3811dc78d91e709ed84b0cd08dfc2bb8b08a9bbf0f102f59693d902e393fafb01dff3d8cf5b000601b80183feff21f6b0ab13afd1970b000501b801ecabbd03000501b80188d96cc6a322f8cf208fd714fbc90e000701b80196cd02000601b8018b2085220bcf06001a01b8019c01020000000bd129b709861dd68794f69311e6ead9ada5088bead794cb05f7ce9de4b702d9a3c7dc9901cf95ab848f6cc284a0d131a9d3b1df1dcc98b7b909eeddbd9308e183999508aaf3a7ef02f5d6b38702e3d18da501e09a9ed1018bf6cb8f47909ca121fc9bf513b2fc8909aa858104ed96a302c5d2e97c9e876cc6a322fed1208fd714ff970d8d8906b6ab03979301e0a375bd3a952085220bd10ad70a950983038101e701a5694d372321150f0b07050301131297010101bb00310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xfd30200050601cd0100050601c90100050601a90100050601a30100052501a10203060202020201181701130554210201042c180114050f9f020300000f93200005060185020100000f830700052401f502711f0e060418090206040101012c0404090801010101161900052601ed0100050601e50100050601df0100051a01d70235330f0802010101131d05140c050200000ec31500050601bd0100051f01b9020204191503115b1b09101f0118010e050eb7020300000eb7020100000ea90206021f43010b5021480d030503010e05023200430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block4 (.nil))
      36 301 0x11a102160301020e0a171909083402030a060302021205119f0203000011951f000506018d0201000011810700050601f10100056501eb02641102051e261501012d030d000601ab01e90100051b01db021811021d110401181904060802040101100510d91600054401d5021c0e1c06290401022c03010f06040e0510d3021d02052e0d160806190e160104060101102600054001bb0100054001b5020719540111350402080510b30e00054c01ab02102112061102031a260604010c0510a9020d1805021818130401080c290b010e0504000010a72800050601a10100051f019702072b0514090805012c03010115040e051095020300001093020100001089020100000ff90214030101012c041c0d060118180903010404030114050200000fdb02014400470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1367,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block5 (.nil))
      36 192 0x13d10200050601c30100050601bd0100050601b101000506019f020100001389020f0f12060129061713070705010c0e1700054901fd0100050601f70100050601e70100050601c70100055001ad021a4901080d011a111301050303010e0512ab1400053101a9020b08031c181106010a3d010c01010a011005020000129f02030501111f010f1a0202033018010e05129d02030000129b3200050601910201000012810700050601e70100050601cb0201000011bb02010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1367,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xfd30200050601cd0100051f01cb02170a051c080f1a040201301008010e050fc91400052501a90100050601a30100051f01a1022113180111021d0e0a020f0601010e050f9f020300000f931a0005060185020100000f830700051e01f5020406180d10280201012910070302031100072a01ed0100050601e50100050601df0100051e01d70206031e0e100c0d041d0215030908071100063f010ec30200050601bd0100051b01b902121408270c11172c05080a050eb7020300000eb7020100000ea90206020504101c0b230101180c090c0f011005023000430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1367,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block7 (.nil))
      36 323 0x11a1021a1204020b1e06011302031221160e05119f0203000011951b000506018d0201000011810700057e01f30212042b0728082d030d04030102020e0510f11400051b01eb020106183412020a0e1501020c090f000501da0110e90200051f01db0204020102010102034c12025d3003440d03080401140510d91a00054601d502233517010d0c11060c0e0a0510d3020d0606010d0931011303013a0c040e2000054c01bb0100054c01b502120601290b110311040101012d021802100510b31600054e01ab020b0b01012a062e02111e011104040e0510a9021a030101090e022e021701181a070f01100504000010a72c00050601a10100051d01970208032f010a0e130213191a060c051095020300001093020100001089020100000ff90213070401010a0223191c350a0201010210050200000fdb02013e00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block8 (.nil))
      36 213 0x13d10200050601c50100050601bf0100050601b10100050601a102010000138902010a2201150618111f0207010607011700075c01fd0100051f01f9020f0719120712050111071e1218010e0512f71400052501e70100050601c70100055201af0205426c120512051a0908050101010e0512ab1400053301a9020a0c02181519021403330702070303011005020000129f021e0101181701141104011e1a020f02041005129d02030000129b3400050601910201000012830700050601e70100050601cb0201000011bb02010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,1,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2014 0x613073c06170f0a13040412030d000512010101183e030c014e0c3c260a0c010e0f000f039501ad2b8d098614ac86cdb6e7099fd4babbe906e48299e7cd038ac6e8e9a301ecddd8bf957c80a8a18b38aed88f8521e8e889830ba2f883810a818197b709c8c4c89303ab80b2bd039896edb1028099eb8b50000a01b0018ddbb303000901b001a6c3f503000501b0018dfbbd78bd872894ad1ffdd1188c9b0f000701b001b8cd02000901b001210dad03001a01b0019d010100000f8f02000db92b99098609a7fca5f48506ea8eaceed9038da9b7a6d701eeb2bae4817cefe1eb9f38e1acbcb122879ad7b70bad88f2bd0a8a80c29b09d191928703ae809689039b85dbad0282808d9f54000a01df01af88a703000901df01aba5e103000501df018efb8979a9ab28b8b91ffdd118a1ef0f000701df01bbd902000b01df01b901001a01df018e01020000110114020227090511010130070e02140005140115042207010617181918040f010201021011000501010606da010000000dbb2b9b098609a9adcd92df06eb90b0859b038de4c4b0f501eed5f5ea937d82abb7cd38e9e599a3228ca38f950baee185870a8bc0b48109d2c8c98503aec091ab039bc2edd70282a6bdcd018ba7fcd94181cba125b4cfe55b000801ac0105ac8bb304000601ac0190ab79bbb128bebb1ffdd118a5bd0e000701a901bc9b02000901a901200dbb03001901a9010f8b02000601a901c52ba5098609b0a491aca106f09abff5e503908c85e48b01f0879d88ed7ddf9bb5b3399480e9dd22a5cda5eb0bb799e1f90a92ffecff09d9dddbfb03b0fff9d5039df4c9a901f8acabff768bcfdd4e000501a901bd98c903001101a9018ffad55bdbbf28dcc518b7c30c000701a901bee502000b01a901c501001a01a901ff010006089f01cd2bad098609b5e9aea78906f4a2cccfed0391f8ba8d8301f19589a1b57ea9c1e6eb39b5e3dda522b9ef84e30bbdfaaca10a98ffb49709dfbbb7f303b2ffe6dd039fe992d101f9bf8b9776d1b3a54e000501ac01d293f103001101ac0190cfdd5bdbbf28f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac01f501000509c401ef02000dd32bb3098609b9fda4839706f7a8d693b30393a9e1abdd01f1ffbab3eb7ee19ecbf539cf8df3fb22c988abfd0bc382e3ff0a9dbf89c909e3e1dced03b4bfd8c303a1a0c9cf01faad92c97785ddfb52000501a901e1f0af03001201a9018fc35bdbbf2986d318d0e50b000701a901c2b302000b01a901d301001a01a901ee0100050ada010dd92bb9098609be9199dfa506faaedfd6f90394db88cab701f2e9ebc6a17f98fbb0ff39e8b88ad122d8a1d3970bc88b9bdd0aa1fedefb09e88881e703b5ffcaa903a2d880cd01fb9b99fb77ba88d14181cba123f1cced57001101aa0191cfa95bdbbf2998d918dbcf0c000701aa01c3f902000b05c801d901001a01aa01e701010000010700810ee102000ddf2bbf098606fdb4e99abf03968cafe99101f3d49cd8d77fd0d896893a81e2a1a722e7bafab10bcd93d3bb0aa6beb4ad09ecaea6e103b7bfbc8f03a48fb7cb01fc89a1ad77eeb3a7560005049b0181a9ab03001101a701928f8f5bdbbf29aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701e001000506e901cd02000df12bd109860786c785e591039aa0a5c59f01f693b08ff90180f7eec5a73acde0e5a9239586efff0bdcacfad50ab3fdb4c309f9a195cf03bbff91c103a8b5dcc544000601d0018bb3a903001901d00193cec15bdbbf29e0f11986f70c000701d001ca9102000b01d001f101001a01d001cc0102000001010118060c2d08012a09090701010410000000010a032905070f0118201d0d05020e28000a06bb010df72bd709860789cd8fa8d7039bd1cce3f901f6fde1a2af0181afcbaab13ae78afbff23a4a097990be1b5b2b30ab8bd89f509fdc7bac903bdbf83a703a9ed93c341000503ef0179bfddff04000803ef011201a4018ea75bdbbf29f2f71991e10d8d8906b2dd03cbd714000a03f2010df702001a01a701c501000601a701fb2bdb0986078bd195d5db039cc7e6f8b501f7c4d7aed30181d4dec38d3af7fcb5e323aeb186d50be4e5d7c70abbbcedc10a80b6a8c503bebef9eb03aae7b89702808aeec179e2cfe349000501a701cad8f703001201a701b8eb6c89a529fefb08000701a701b9f302001101a701fb01001a01a701c101010000000dfd2bdd0986078cd398ec9d039d82f482d301f7e892b4e50181e7a88fbb3b80b592d523b3b9beb30be6bdea910abcfcdfa70a81eddfc303befef58d03aba4cac10280afc6a779f488d54181cba124cff7e158001101a40194ce8d6c89a52a84fd09000701a401bbc502000f01a4011f0dfd03001a01a401bf010100000eb302000e892be90986039fe5c2c08701f9bcf4d9d10182d6e1d9cf3bb389c08123d1ec8ce70bf0ced9cd0ac5fc8a8b0a8abaa9b703c1fed8d903ae93b8bd440005019e017adcde81040019019e0195cdd96c89a52aa989090007019e01c5b102000f019e011e0e8903001a019e01b2010200000ea902000e932bf3098601faee9bf8ab0183b3d1d7b53bdda590bb23eb96a3bd0bf987b6bf0acdbbc3890a91cfbcad03c4bec18303b0c5948f01c384e1e37bb3fabb4181cba11dc6c58f11ddc38909a4e697049caeb902c49bef0196b8836c89a52ac7931ffdd11398970bcdcb06b2dd02f49301dfa574fb35951ff31d0e930ad10a950983038101e701a5694d372321150f0b07050301130ea8010201a100330101000100
      (by decide) ⟨854, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block10 (.nil))
      26 2318 0xcc72aa709861ff186d798c31390d0e7c1f508d981e99dfb06b09af7eba702f380cddfa901decd9585ff74ccfeeae135808b8dcf1fe6b9eec90acce8cfc309b4c6ebe508ffb9d3f90391c2a3f702ffe8c6d301f0f4c8e16dc0cfcf5c000501d501c09ac503000901d5019bbad303000601d501bef771a4d525e1c71ffdd116d4910e000801d501b501000601d501e31ff3220cc706001a01d501b501010000040d0e300e0103010419180c0301030401011218000806ac01b302000cc92aa909861ff690e7898d1393d6f185bb08dab390bcd506b19cfb81e902f3bbdae9c701def0d08c9174dfc8b78f3588c3eac11febc2a6a70acec0e28d09b686ddcb0980f18af70392829f990380a5d8fd01f19af98f6dd288c15e000501b801c682eb03000901b8019ca4fd03000601b801d49971b6db25e7c91ffdd116d7df0e000701b801b7fb02000501b8013eed1ff3220cc907001a01b801b201000609a901cd2aad09862080a586eaa11399e3848cc708dd95defa8906b3a181aeed02f4b1f4fe8301dfb7c698b57584dbcfeb3599b5a4a51ff5d395e30ad1f187a109b986c1970983dff8f303938295dd03819ffdd101f1e7d9eb6df4faa55a000501e701d1d3b703000901e7019df9d103000501e70185fedd71dae725f3cd1ffdd116defb0f000701e701b98702000601e701811ff3220ccd06001a01e7010510a601031f070b1a1503300705090101020e00000016020101035f1201071206171e000a039101010700810000000cd32ab30986208fc3b6bbff13a2f5a0d79908e1a9d4d69706b6a78af2b302f5e39c9cdd01e0a1f7aaeb75bcb8b4f535b2dfbafb2084ecbcfd0ad6f9beff09bdc696c90988869ded0394c287c30382d7b4cf01f2daeaf55e000a01bc01e38ca903000901bc01a0b8cf03000601bc01bec37290f92685d31ffdd116e9e50e000701bc01bad902000601bc019f1ff3220cd306001a01bc01a101010000109f02000cd52ab509862094cdc6acc913a5fbaa9adf08e2dafbf4f106b7a98e88f502f69ea9a6fb01e0c5b2b0fd75cf8281a335bb9897ed2089f4f4db0ad8d1d1c909bf8688af0989bdd4eb03958282e5038394c6f901f3819ba360000a01cc01e8f4cf03000901cc01a1a2f903000501cc0186d3e572a2ff268bd51ffdd116edb30f000701cc01bb9f02000601cc01a91ff3220cd506001a01cc019e010200000c071d132e01191005021701010113000901cc019502000cdb2abb098613af8dc6e5b108e6eef1d0ff06baaf97ccbb02f7cfd0c5d501e1afe3c3b37686dee6ad35d4c2aec320998e9bf50addda89a709c3c5dde1098de3f9e50396c1f4cb0384cbfdf701f3f4acad54000a08d101faadc103000901cc01a3e1f703000601cc0193cb72d991269ddb1ffdd116f89d0e000701cc01bcf102000601cc01c71ff3210cdb06001a01cc019401000501cc0110021707110111040101270a190e0e00070ba601108502000ce52ac5098613beabf6b78f08ede5b5eac106bfb9a7bd8502f9f791f8eb01e2e18ae28d76e3cee49335feddfefd20b2b8b2cb0ae692e69909cb8596df0994f98cdb039981dcf50386fdd9c901f5b49e9355000a01b60197b6ff03000901b601a7f5c903000501b60187fdf573b3af26bbe51ffdd1178aa30f000701b601bfcf02000501b6013ff91ff3210ce507001901b6011084010200000fe702000cf92ad9098613dce8d5dacb08fbd2be9dc506c9cdc79e9902fec694df9701e5c3d99fc1789daedfdf36d3959ff120e58cdff70af7849ffd09da8488db09a3a3b2c7039e81adc9038be190ed01f8b481df5b000a01b301d1c9fb03000901b301b09ced03000501b30189d2c974e7eb26f7f91ffdd117aeaf0f000701b301c58b02000601b301dd1ff3210cf906001a01b301e6010005049c010cff2adf098613e5faf2a59d08ffe6b3f9d306ccd3d0e1df02fff7bbfdf101e6ae8ab1f778d58bc4e936ecbfb6c720f4a687910afc8cd7db09dec3de8d09a7c9d7c1039fc19faf038d98c7eb01f9a792e951000a01b301e382ed03000901b301b2dbeb03000601b30192af759dfd2789ff1ffdd117b9990e000701b301c6dd02000501b30140fb1ff3210cff07001a01b301dd010006049c01832ae3098613ec8785aca90982c982b78706ced7d78ee30380edd692ad01e6f580be9b78fa9eddc536fdb0f0ab20feb6f6cd0affbcfcef09e1c3c1d909aab8c5bd03a0c195f3038e92ecbf01f9f3f3c550000a01b601eed3b903000901b601b4b0bf03000601b601bcf375c2892796831ffdd117c0b50e000701b601c7e902000601b6018f1ff3210d8306001a01b601d7010100000fd502000d852ae5098613ef8d8eefef0983faa9d5e106cfd9daa5a50381a8e39ccb01e798bbc4ad798ce8a9f33785e9cd9d2183bfaeab0b81958fb909e383b3bf09abeffcbb03a1819195038ecffee901fa9aa3f35a000901b30125f4bbdf04000901b301b59ae903000501b3018ad29575d48f279c851ffdd117c4830f000701b301c8af02000501b30141991ff3210d8507001a01b301d401020000000d9d2afd09861493d6819ab70994ca80c69906dbf280b3bd0386ee8097b301eac2808e857aebdbbe9b37eb92a7f521c0a4cb930b95b6eeb109f582898709bd8990a303a780d8ad0394addae101fde6e89b57000a01b301e19fc303000901b301bf96e103000601b301d1ad77acd727e49d1ffdd117efab0e000701b301b4bd02000b01b3019d01001a01b301b301000601b301a12b8109861499e294a1c30997accf83cd06ddf686e0c10387e49aabef01eb88f69aa97b90eed6f737fc83e1d921cab5bacf0b98e793c509f881ecd309bff7fe9f03a880cef10395a7ffb501feb3c8f750000a01b301ecaebf03000901b301c0ebb503000501b3018cfbf177d0e327f0a11ffdd117f6c70f000701b301b5c102000b01b301a101001a01b301ad01000501b3010da32b830986149ce89de5890998ddf6a2a706def889f78303889fa7b68d01ebacb1a0bb7ba3b8a3a53884bcbecb21cfbdf2ad0b9abfa68f09f9c1deb909c1afb59d03a8c0ca930395e591df01fed9f9a5018ba7fcd94181cba124f1f5fd11ddc38909a4e69705c1d5df02c49bef018d919377e2e927f6a31ffdd117fa950d8d8906b2dd03b68301dfa574fb35951ff3210da30ad10a950983038101e701a5694d372321150f0b07050301130fab010101b000330101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block11 (.nil))
      33 2685 0x107008112a902000bd129b109861dc5b1aea6b511dceab5b0d30887a4de8abd05f4a3bcbaf102d7e1ca83bf01cea0f99bd96c8588d1c7318df8a5891dbbc8969f09e99887b508dc8db1e308aaf3a7ef02f484bba102e3d18da501df9ca3c765bbb38963000501ba01e9918303000901ba01eab9a502c49bef7bd8a16c89a522fed11ffdd114ff9716000701ba01979302000601ba01951ff3220bd106001a01ba01a801000501ba019f02000bd529b509861dcfc5ce87c911e2f6c8b7df088a87acc7f105f6a7c2e7f502d8d7e497fb01cee7efa7fd6caa9beaa3319ee9deed1dc5d985db09ecc8acc908df8d95af08ade295eb02f584b1e502e4cbb1f901dfe984a365dea4ed4181cba121f4e1cf66000901ba01ec8df903000501ba0182e56c89a5238ad51ffdd11586b30e000701ba01989f02000601ba01a91ff3220bd506001a01ba019e01000501ba019102000bdb29bb09861ddee3fdd9a711ec88e582b1088e9ba2a3ff05f9adccabbb02da898bb6d501cfd2a0bab36ce1f8cfad31b893f5c31dd4f2acf509f1d0e4a708e3cceae108b288bae502f6c4a3cb02e682e8f701e0dc95ad6692cfc35e000501d401869ac103000901d401eeccf702c49bef7cc2cb6c89a5239cdb1ffdd115919d16000701d40199f102000501d4013ac71ff3220bdb07001901d4011290010200001209090a09051701302e02060c01030101011219000713820111f502000be729c709861dfda0dcfce311fead9e97d50896c38ddc9b05ffb9dfb2c702dcebd9f48901d1a782df9f6dd1b299c131eae8a2ef1df3a4fba909fbe1d3e308eccc95c508bad584d902f9c4879702e8f1d6f301e2c2b7c166fba4ef5f000501bb01a98ca503000901bb01f3caf302c49bef7dc2976c89a523c0e71ffdd115a6f116000701bb019d9502000601bb01831ff3220be706001a01bb01f401000905e8010bf329d309861e9bddbca09f1290d1d7acf9089eeaf994b70685c5f2b9d302dfcea8b1bd01d2fbe5848b6ec0ebe3d5329dbcd09b1e91d7c9dd0a85f2c39f08f5cbc0a908c3a1cecd02fcc3eae302ebe0c4ef01e4a8d9d567e3fa9b5b000501b701cbfe8903000901b701f8c8ef02c49bef7ec1e36c89a523e4f31ffdd115bcc516000701b701a0b902000601b701bf1ff3220bf306001a01b701d901010000000bfb29db09861eb085fbe2c7129ce9fdbb9108a4b0968f9f0689cdff93db02e1badcdab501d489d19cd36f8b92958d32bf9fc3e31ea5f9a8d50a8cd38dc708fbcb87c108c8ffaac502fec3d7eb02edd58e9701e5c29b8d68a9dde34181cba122e39fa169000801ba0104fbf29702c49bef7f96eb6c89a523fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01c701000504b201af02000c8729e709861ecec2db868312af8eb6d0b508acd881c7bb068fda929ae702e49dab97e901d5deb3c1bf6ffacbdfa132f1f3f18f1ec4abf7890a96e3fd830984cab2a508d1cbf4b90381c3bbb702f0c3fc9301e7a8bda16992b38f5e000501bb0186918503000901bb0180f09303000601bb0196b76ce39524a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb01ae0102000011a302000c8d29ed09861edde18ad7e112b8a0d39b8708b0ebf7a3c90692e09bdead02e5ced2b6c301d6c8e4d3f570b2a8c4ab338b9e87e51ed3c59ea30a9becb4e109898a87d708d5f299b3038383ad9d02f1fbb39101e89bceab69c6dde564000501bc0197c9f703000901bc0183af9103000501bc0180d69d6d99a724b38d1ffdd115ebbb0f000701bc01a7c702000601bc01c11ff3220c8d06001a01bc01a201000a05ed019129f109861ee7f5aab8f512beace6a29308b3cec5e0fd0694e4a28bb102e6c4eccaff01d78fdae09970d7bbdd87339c8fc1c91eddd68ddf0a9f9cd9f5098c89eba308d8e187af038483a3e102f2f5d7e501e8e8af8769e9cfc95a000501bb01a39ac303000901bb018583e503000601bb0180e16dbdb324bf911ffdd115f2d70e000701bb01a8d302000601bb01d51ff3220c9106001a01bb019901010000118f02000c9729f709861ef793da8ad312c7bf82ece508b7e2bbbd8b0697eaabcef702e7f693e9d901d7fa8bf2cf718f98c29133b5b9d89f1eecefb4f90aa4a591d30990c9c0d508dd87aca90385c395c702f4ad8ee301e9dbc0916a9dfa9f64000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001901bb01118e02000501bb01ff02000c9f29ff09861f8bbc99ccfb12d3d7a8fafd08bda7d8b7f3069bf2b8a8ff02e9e2c892d101d987f88b9771d9bef3c933d79ccbe71f819193f10aab85dbfb0996c987ed08e2e588a10387c382cf02f6a1d88b01eaf581c96ae3dde75e000501bb01cbf4cd03000901bb018aec8b03000601bb0195cf6ebbdd24e99f1ffdd1168bf90e000701bb01acbd02000601bb019b1ff3220c9f06001a01bb01fe0102000010f702000ca32a8309861f95d0b9ae8f12d9e3bc828908c08aa6f5a7069df6bed68302ead8e2a78d01d9ceee97bb71fed28ca533e88e85cb1f8ba283ad0aaeb6818f0999c8ebb908e5d3f69d0388c2f99302f79bfcdf01ebc1e2a56b86cfcb64000501bc01d7c59903000901bc018cc0df03000501bc0182c0936edfe924f5a31ffdd11693950f000701bc01adc902000601bc01af1ff3220ca306001a01bc01f6010203000604af01000cab2a8b09861fa9f8f8f0b712e5fbe290a108c5cfc3f08f06a1fecbb08b02ecc596d08501dadcdab08372c8f8bddd3489f0f9931f9fc3e2a50ab596cbb7099fc8b2d108ebb1d295038ac2e69b02f990c68701ecdba3dd6bccb3935c000501bb01eee6b103000901bb018fea8703000601bb01959b6fa881258dab1ffdd116a1cd0e000701bb01afe102000601bb01d71ff3220cab06001a01bb01e70101000010e102000caf2a8f09861fb48d98d1cb12ec87f597ad08c8b292adc306a482d1dd8f02edbbb0e4c101dba3d0bca772ee8bd6b9349ae2b2f71fa9d4d1e10ab8c6f0cb09a2c8969d08eea0c091038bc2dcdf02fa8aeadb01eda884b96befa4f74181cba123fab6fd6c000901b80191bedb03000501b80183bfdf6fcc8d2599af1ffdd116a8e90f000701b801b0ed02000501b8013deb1ff3220caf07001a01b801e001000502f7010cbd2a9d09861fd7d487e5d11381b2b7f09708d28ba584b906ab90e7fadd02f0d98cac9301dd9bede7a573f08eecfb34d5efbd951fcd8fd7f30ac4aff2d109ad87b2e708f8a4c183038f82bbcd02fdb6eb8101efb4d6fb6ce9b3955b000501bf01a3918703000901bf0197a78103000601bf01d4cd70cab725c3bd1ffdd116c28b0e000701bf01b4d702000601bf01b11ff3220cbd06001a01bf01c7010100000107008110c102000cc12aa109861fe1e8a7c6e51387becaf7a308d4edf3c1ed06ad94eea7e102f1cfa6c0cf01dde2e3f3c97495a285d734e6e0f6f91fd7a0c7af0ac7e097e509b08796b308fb93aeff039082b29102feb18fd501f081b7d76d8ca4f94181cba124aee1d311ddc38909a4e6970598fbd502c49bef0184ff9170eec325cfc11ffdd116c9a70d8d8906b2dd03b5e301dfa574fb3ec51ff3220cc10ad10a950983038101e701a5694d372321150f0b070503011310c0010201c2003f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block12 (.nil))
      26 2182 0x13d502000b9328f309861ca7f7c284bf10feae8e82d90c918ed3949b07dcac9dd2d705d4e4da80f302c9b9b4c69d01c5d5d2ddab67c59f92b52f8899e5bb1c9ec2d6bd09b4ebc7bf08add0ea8907febcffad02e4c5ce8302d4e9d58f01d5f6c8b561000601c101a7c2e720b4efe913b9a9bf09deb9a504d0d98f13000501c101c5836c89a521c4931ffdd1148fa50d8d8906dab703869901ea8f74fb37df1ebf230b9323001a01c101d401000501c101cf02000b9528f509861cad81d1f5891181b497c69f0c93a5a38dcd07ddddc4f1b105d5e6dd97b502c9f4c1d0bb01c5f98de3bd67d7e8dee32f90d2c2ad1ca3cb8e9b09b6c3da8908af90dbef07fff4b6ab02e585c9a502d5a6e7b901d69cf8e360000601c101b4a8a120bad88f13bce88909e098f304d1c3b902c49bef76daa56c89a521ca951ffdd11492f30d8d8906dbd10386df01eab974fb37e91ebf230b953b001a01c101ce01000501c101c302000b9928f909861cb795f1d69d1187c0aacdab0c97d2c380b107e0c093aee505d7eae3c4b902caeadbe4f701c6c083efe167fcfbf7bf2fa1c3fc911caddbfdd709b9f3ff9d08b290bfbb0882e3a4a702e685bfe902d6a18c8d01d6e9d9bf60000601c101cdf39520c6a8db13c3e59d09e3d88f04d3988d13000501c10184e96c89a521d6991ffdd1149a8f0d8d8906de850387eb01eb8d74fb37fd1ff3230b9923001a01c101c20102000013b102000b9f28ff09861cc6b4a1a7fb1190d2c797fd0c9e96b2ecc707e4d4898af305daf0ed87ff02cc9c8383d101c7aab5829768b4d8dcc92fbaee92e71cbcf5a4f109befcb6fb08b6d094ed088789c9a102e7c5b1cf02d7d8c38b01d7dceac966000501c50147f4a3c320d7e1cd13cea0fb09e8f6f904d5d78b02c49bef77c4cf6c89a521e89f1ffdd114a4f90d8d8906e1d30389bd01ec8b74fb389b1ff3230b9f3c001a01c501b0010203000606d601139902000ba7298709861cdadce0eaa3119ceaeda6950ca6f0f2d28f07ea99a685db05def8f9e28702ce88b7acc901c8b8a19adf68feff8e812fdcd186af1cd19783e909c5dd81a308bccfdc85088ce7a59902e9c59ed702d9cd8cb301d8f6ac8161000501d80148a7b9ab20ef82e513dc9ba309eff5b104d980b314000501d80199d76c89a52280a71ffdd114b3b10d8d8906e6bb038bd501edb374fb38c31ff3230ba723001a01d80198010200001d1311071611040202011817010c07061016000b01d601ab298b09861ce4f180cbb711a2f780ada10cab9e92c4f307ecfbf4c38f05e0fd808f8b02cefed1c18501c8ff97a78369a492a6dd2fedc2c0931cdba7f3a509c98da6b708bfcfbfd1088fd6939502eac5959b02dac7b18701d9c38cdd5c000601d601a7f09b20fad3b112f3cd930b000501d601dad58703000501d601c49b6c89a5228cab1ffdd114bacd09a6a306b2dd038ce117000601d601d71ff3230bab06001a01d6018d01010000050202192c6a08041e2407040112000d07f101ad298d09861ce9fb90bc8111a5fd89f0e70cadb4e2bea507eead9be1e905e1ff83a5cd02cfb9decba301c9a2d2ad9569b6dbf38b2ff5fb9d851ce0b0ab8309cae5b98108c18fb1b708918dca9302eb8590bd02db84c3b101d9e9bd8b5c000601e301b48dbd2180bbd712f6f8850b000501e301dbbfb102c49bef78d9bd6c89a52292ad1ffdd114be9b09a7f506b2dd038da71f000601e301e11ff3230bad06001901e30113870101000010200521061b01121d0415010c0000000f021814019203120b13190a22000b068e01b3299309861cf999c08ddf11af8fa6bbb90cb3f8d2aabb07f2c191bdf705e5858ce99302d0eb85e9fd01ca8d83bfcb69eeb8d895308fa5b3db1cefc9d29d09cfedf0df08c5cf86e90895b3ef8d02ecc582a302dcbbfaaf01dadcce955c000501c50145d8e5a32191f4c91380f8db0c000501c501ddfeaf02c49bef7999a36c89a522a4b31ffdd114c98516000701c5018ef902000501c50138ff1ff3230bb307001a01c501f7010100000107008112d702000bbf299f09861d97d69fb19b11c1b3dfd0dd0cc180b282e707fae8fcf69305eb919ff09f02d3cdd4a7b101cbe1e5e4b76addf2a2a930c1f9e1871d8dfca0d109d9fee09b08ceceb1cd089e80b98102efc4e5ef02dfaae8ab01dcc2f0a96a000601bb01a294ef21b4e6ad1394fa870b000501bb01e2fcab02c49bef7a98ef6c89a522c8bf1ffdd114ded916000701bb01929d02000601bb01bb1ff3230bbf06001a01bb01d60102000012bd02000bc929a909861db188eee48d11d0d28fa2bb0881dfc18fd505f09bafe0e902d5f595dac701cd938d83916bbae2a08f30ec95b1c11da7a6b7a709e2b7bd8d08d68deacb08a595cbf702f284ce9902e1dcc3fd01de82e28f60000601b801dfa79921d1efeb13a5d0c10b000601b8018ffd02000501b80183996c89a522e6c91ffdd114f0df0e000701b80194fb02000601b801ed1ff3220bc906001a01b801bc01020000000bcb29ab09861db692fed4d711d3d898e681088390e8aeaf05f19db2f7ab02d6b0a2e4e501cdb6c889a36bcdabecbd30f4ce8eb31dacaeef8509e48fcfd708d7cddcb108a6cd82f502f2c4c9bb02e299d6a701dea992bd018ba7fcd946ebc4bb21d7d89113a8fbb36e000501cf01e7faa703000501cf0198bb6c89a522eccb1ffdd114f4ad0e000701cf0195c102000501cf0139f71ff3220bcb07001a01cf01b701010000020a15033810164703600e0802010e14000a01be010bcf29af09861dc0a79eb5eb11d9e4abed8d0885f3b6ebe305f3a1b9a4af02d7a6bcf9a101cdfdbe95c76bf2bf85993185bfc8971db6bfdec109e7bff4eb08dacdbffd08a9bbf0f102f3c4bfff02e393fafb01def5f39965a9fa974181cba121e3a8dd11ddc38909a4e69704e9cefb02c49bef7bc2ff6c89a522f8cf1ffdd114fbc90d8d8906b2dd0396cd01dfa574fb3a8b1ff3220bcf0ad10a950983038101e701a5694d372321150f0b070503011312ad010101b4002b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xfd90200050601d70100050601b50100050601af0100050601ad0100051d019f02060202011b01018c131011121303090e120005200191020100000f8d02080105011818180f08010f06031403010d0c12050200000f812100050601f70100050601f10100050601e90100052101e302140702050101240c181711191806010110050ee1020300000ecf1c00051c01c7020d0b101606060e1702033d0506010e050200000ec31700050601c10100050601b5020100000eab02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block14 (.nil))
      36 267 0x11a502000521019d021f410202020113050e0305020c0b01011005119b0203000011910201000011812200050601f90100052301eb02360f0201161a111a02031602151602010201120510e91800052501e30100050601c90100051f01c302080d03040e2d22033405030506020e0510c11400051f01b90100051f01b50208032e06180f0402070c071801190e0510b31400054c01af0100052d01a50202171e13120402011811041803010e0510a3020d070a0a08142f013c0106060c0504000010a10201000010970222180809072e02020906040201010e0510950203000010870222021319151602020203161c0a0d0e051085020300000fe9020100000fdf02016800470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block15 (.nil))
      36 232 0x13d90200050601d10100050601c50100050601b302010000139d020e011702181712061306180c05080e05139b1a0005170191020109072f090f552409270c0d0c05138f02030000138b021a0305171b0c060f0a02021801290701100513892d00053f01fb021912021d170a0802021b180903010408100502000012d91900050601bf0100050601bb0100051b01b102110403180c072e2e140e0a0512af0203000012ab1600050601a10201000012930700052201f7020a14071701019012060412040a04070101100511f50203000011db1d00050601cb0201000011b102010900450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1361,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xfd90200050601d70100050601b50100050601af0100050601ad0100052b01a10227061c040d0501012c0418010c050f9f020b172e0103301802070404080c200005330191020100000f8f021c180a020b091d04020203161a0b060810050f8d02031504240c133203030607280005270110050400000f810700050601f90100050601f10100050601e90100052101e3020402040201010101143104581904034910050ee1020300000ecf1c00051a01c7020d041d06142a0a2c090304090c050200000ec31500050601c10100050601b5020100000eab02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1361,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block17 (.nil))
      36 277 0x11a502000523019d020e07040213040207111718013011020203011205119b0203000011910201000011812400050601f90100051f01eb0210050304161a0a12140c0c2f01010e0510e91400052701e30100050601c90100052101c3020102040501131e060c62190316021819100510c11600052101b90100052101b5021f1d0e1e0d0402020102161901021304100510b31600055401af0100053301a502090513100d1305140201191811060101100510a3022504071102052b0517012f01090e0101100504000010a1020100001097021c302305030201010f1b040607060702100510950203000010870208013b0b0d060106011818030d090e051085020300000fe9020100000fdf02017000470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1361,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block18 (.nil))
      36 263 0x13d90200050601d30100050601c50100050601b302010000139d020a08062d03180b0d2705030b0e010e05139b1a0005170191021207050f1a1f1701023011080c05138f02030000138b022a08070b11060601300215020c0513892900052d01fb020d3b2f01160d04080109010f0c0502000012db023d0b240901012f020a07020203010e0512d92800052501c10100050601bb0100051f01b1020b0701290d0729130510080e0a010e0512af0203000012ab1a00050601a30201000012930700053801f70201061c18184830060c2013040c0511f51200051b01dd021601010f091107290402052b01100801100511db0203000011cb0201000011b102012400450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block13 (.cons rankEight1155Head1301component_03Block16 (.nil)))
      18 1327 0x15ab02100402041818180e0715061a16010e0515a90203000015931b00050601f50201000014b5023b0b02161a120c121815010f0b010e0514b10203000014930201000013e5020304020111040102180e0a5f0f040501120624020407160513e3020343001a0abc011a0701020e1f032f011501021701020c050102031400000018000601e001050598010ad728b709861b8fc7e5d39310a2f7f098a50bcfe7f4dabf07b2e584b9cb05b6a7faddb703eff7fc9e9502bbccac939902a9c7fddef301bdade7a58f0187a0dc889d6397ff9fd13f8fa2b7852d8af482df1b86c5ceb90982979a930880d4949507d3be8de902d5c6dc8702c6bfafa301ccf79dd174000601da01a7df9b1f86b6f512d0d49309e18dcd05f7ebf502d4d59571c7876cc6a360af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36fe735b31ebf280ad73e001a01da01a7010103000601da01159102000add28bd09861b9ee695a4f110ac8a8ce2f70bd6abe4c6d507b6f8fa95d905b9ae84a0fd03f28ecc97c702bcfdd3b1f302aaef948e9101be9898b7c50187ecdacc9f63cfdc84db2da49e99b51b95def5d309879fd1f1088593e9c707d7e4b2e302d786cded02c7f6e6a101cdeaaedb73000501d10144ce8fc91f97efe712db8ff109e6cbaf05fb96e702d694c77286ed6d83a160e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16fe735d11ebf270add3f001901d10115900102000001070081000ae528c509861bb38ed4e79910b8a2b2f18f0bdf86a4ac9d07bcbe9790c105bdb690fb8503f5828c8edf02beea87daeb02acce87a2b901bfa684d08d649a82b6932dc6818cfd1baa80d4cb098e809c99088b93b0df07ddc28edb02d986baf502c9ebafc901cf83f09374000601e20181a5b11faf90ff12e98a9909edf38705ffcfff02d893df72dbf56dd4c961adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c96fe735f91ebf260ae53e001a01e201f1010100001a0416230e01170114041302030311051016000703a70114b102000af728d709861be0e9e3dcb310d3d988d1850bf2d1f3f0df07c8f9f8a4eb05c6c8adc5d703fbc5fbfaf502c2fdfdb6f901c1e59887af65c198e5b12e91ffd0ff1bd7ccca99099d99c3b30898d2b0f507eab4fdc902ddc690a702ce91d4c301d1dda3b167000501ca0145f4b6bb1fe3bbd51388bdb309feacad0689d0d502dcd1f5749ba76f8bc362cfe520eff71ffdd113dce108fbcf06b2dd02fec501dfa56fe736d31ebf250af73f001a01c701b001020000148f02000b8128e109861bfa9cb38fa510e2f7b8a2e30bfdc383cfd907cff0bcbead05cbd2bdb6a103ff96abeff302c5a5beea8f01c396bfa689669e88e3972ebc9ba1b91bf0f6e0ef09a5d2a0a508a091e9f307f1ca90bf02e085f8d102d0c3b09501d39d95976c000501d60146b4b1dd2080c5931399f6a509cedce704c99c9502cfd3bf7585d16c89a5218e811ffdd113eee70d8d8906cfcd0381a301e79574fb37851ebf240b813c001901d601148e0102000006030f21191107240209011404010e15000a01c5010b8f28ef09861c9de3a2a3ab10f8a1fafbcd0c8ce1b3a1b707d9c9cf95a305d2e0d3d3ef02c8c39ab1e101c58edcd18767a08bf9d92ef7a8abd71c94b1e78109b1bba2ab08aad186bd07fbce91b102e3c5d7bf02d3efb0bb01d5a9e7d9018ba7fcd9478df7f320a99f9d13b2acab09dafa8904cf84bb02c49bef769abf6c89a521b88f1ffdd11488890d8d8906d88303858d01e9bb74fb37cb1ebf230b8f0ad10a950983038101e701a5694d372321150f0b070503011313e1010101bb001b0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block21 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1301component_03Block3 (.cons rankEight1155Head1301component_03Block6 (.cons rankEight1155Head1301component_03Block9 (.nil)))))
      14 866 0x14fd0203010201010101012002246c0804021818160201141800203d010a5701fd020e080216020e0a2906131b030c020a01100514fb0203000014df02010000149f0201000013fd0229001306d5010e071b180b1e020203130428040302011011000906b20114f902000add28c309861bae95de8ab710b5a6d286a10bdcf783dff307bb91c89a8f05bcb7c6828b03f4a7d6cad102beb0c2de8502ac97e7939701bf83c1d2836487f7dbdd2dbde4fb931ba589b0a5098cade5b70889d8c8d107d7e4b2e302d8c8989b02c7f6e6a101cedec1dd018cc599c544f4eb9f1fa9bcb112e5d7b709ec8fa905fb96e702d7d5d172c79b6d83a160e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16fe735d11ebf260add01b1001a01d001f801000501d001db02000ae528cb09861bc2c9d984cf10c1c5e8cfc90be5d6b8b8eb07c0d9f5afe705c0c1f89ac303f79ce892f902c09dfcbacd02adf7d88baf01c091fdeffb64d2c883e52ddfdaf68b1bb9b6c6ed09939297cf088fdbc0f907ddc28edb02dac995d302c9ebafc901cff8d9e5018dae828d45a89df71fc0ead912f3d9cf09f3bb9105ffcfff02d9d5f9739cd36dd4c961adaf20b9e5208fd713bca308eced06bee102f9cf01e2c96fe735f91ebf260ae501b0001a01ca01da01020000149b02000af728dd09861bf0becdd7c510dd8bfbb4c30bf9ad8f80f907cd9cdb80cd05c9d9a991c103fde4afd5d302c4b49eaaef01c2d2c5b3a965fabcddf72eac84aad91be79c99cf09a2b488c5089da28fd307eab4fdc902df8baff102ce91d4c301d2d3cff7018f99edaf469beffd1ff5b2f313939ec50a83fddb0689d0d502de96d374dcf16f8bc362cfe520eff7208fd713dce108fbcf06b6ab02fec501a4000501c10136d31ebf250af707001901c101149a01020000000b8128e709861c89ffc7b0a310ecb2f7d0950c84a4b0f08f07d49793bbdb05cee6a7f08702c6dd86bec901c484d0d8df66d7e190812ed6b7e4af1c80d4d5e909aaf1c7a308a4e5e68507f1ca90bf02e1ccccd702d0c3b09501d494ae8101909cf08946dc8fab2092cce513a4e1a30a8d94bd068f989302e0d78575c7d76ff19563aa83218e81208fd713eee70983e906b6ab0381a301e0a36fe737851ebf240b810ad70a950983038101e701a5694d372321150f0b070503011313f9010101c500190101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2356 0x10700810ff702000da32ae1098613dc928ec7f708fbab92a0d906c9b0da97fd02feb9868af301e5bbea86c578999f95db36d1a5b8b520e3fceed30af6d4a4f109d9d9bec709c1afb59d039df394ed0395e591df01f8abbfdb59000a05d201f1f5fd03000a05d20185a102000501b60189cded77e2e927f6a31f97af17fa950f000701b601b68302000b01b601a301001a01b601f60100050bbc01e902000dad2aeb098613eaffe1cc9909828bc3d19706ceaacb99b30380d996c5dd01e6e8daa9eb78f3e695f536faba89fb20fcd685fd0afef281ff09e180fbc909c8c4c89303a0aafec3039896edb101f9e6cbf554000901b301258ddbb304000901b301b48bcf03000501b3018ab5c378bd872894ad1f97af188c9b0f000701b301b8cd02000b01b301ad01001a01b301e801000602e901b92af7098613fce9deeaf5098a98e5a4fb06d4a39fcea70383b2f78ca901e8b894a0ff79e0bbafe137abecb8cf219aa7bbc90b88e2bec309e9e3c4e509d191928703a3a196f7039b85dbad01fbc78de150000a01b601f7efd703000901b601b8f9d303000601b601b1f779a9ab28b8b91f97af18a1ef0e000701b601bbd902000b01b601b901001a01b601d701000502e901d502000dbb2af9098613ffe68985af098bc5d5c8a106d5a28381e50383ecc7988b01e8daddf4ed79f2c9c9b337b48a95dd219f9fd9eb0b8ab59df909eb9ed0ff09d2c8c98503a3dfc5d5039bc2edd701fbecc3b354000501b3010502e801fd9bf503000901b301b9e1a903000501b3018bc6d579bbb128bebb1f97af18a5bd0f000701b301bc9b02000b01b301bb01001a01b301d401000608cc01c52b830986148ed3dc89d10992a686f8df06da9bf4839b03868cd7d2f501ea87ce98937acd90c9cd37dd9ee7a321b7f8f1950b92d2fb8709f2c68e8109d9dddbfb03a697afab039df4c9a901fda7cfcd0187eac0a73fb1d9df2497f98b5d000801b50105b087cd04000501b5018caeab7a95cf28dcc51f97af18b7c30d8d89069ea303bee518000b01b501c501001a01b501c701000504bb01bd02000dcd2b8b0986149ac584f3b90997d9c885f706de9781d1930387f39881fd01eb91f4e7cb7b95c9b09537fe95dbdb21cbd9ea9d0b999df8df09f8b2bee909dfbbb7f303a890eaa3039fe992d101f9bf8b9773d685db3fb1d9df23d2935f001301da0181a369afdb28f4cd08000701da01949502001101da01cd01001a01da01bc01020000100e011d11011a20142f01010c00000004021a111e0117011805260104010e24000a0ee9010dd32b91098614a3ba83c2e7099be098efe906e193abebcd0389a088a5a301ebf9d1e3957bcbf3fd8b3896eef38521dac2c5830b9e96978109fce3e3b709e3e1dced03a9cbf6bd03a1a0c9cf4c000601ac0189898503001a01ac01bfbd69afdb2986d308000701ac01998b02000f01ac01210dd303001a01ac01b501010000000dd92b970986099fe6e9d9db06e48fd68687038accf8c8c901ece1aededf7c829eca8138afc88aaf21e9ab9fe90ba38eb5a30a8195888509e88881e703ab8782d703a2d880cd4c000601af01bc8caf03001901af018dfdd769afdb2998d909000701af019e8102001101af01d901001a01af01ad010005048a01a702000ddf2b9d098609a3edbac3cd06e78c80a0c1038bf9e8ebef01edc98bdaa97cb8c996f738c8a1a1d921f893facf0ba886d3c50a85c6acd309ecaea6e103acc28ef103a48fb7cb49000501af0174ef8fd904001901af018ebbf169afdb29aadf09000701af01a2f702001101af01df01001a01af01a6010005048a019102000df12baf098609b081ad81a306f080feefef039080b9d5e101f080a2cd877ddbc8fdd93992ace7d722a4ce8b810bb6efaeab0a92da9abd09f9a195cf03b0f3b3bf03a8b5dcc549000601ac018899d703001901ac018ff6bf69afdb29e0f109000701ac01b1d902001101ac01f101001a01ac019001000505b3010df72bb5098609b487fdeb9506f2fda98aa90391ada9f98701f0e7ffc8d17e91f3cacf39ab85ff8122b3b6e5e70bbbe7cccd0a978bbf8b09fdc7bac903b2aebfd903a9ed93c346000601af01bb9d8103001a01af01b4d969afdb29f2f708000701af01b6cf02001101af01f701001a01af0189010100000f8502000dfb2bb9098609b6e1deb1e106f4faeff1a50392a0ca90cb01f1ad92f0ad7eb68ffdf339bbc1b99d22bda7a2ab0bbf8d8bb90a9a81d7bf0a80b6a8c503b3ab9d9503aae7b8974f000601af01dd9f9d03001a01af01de9569afdb29fefb08000701af01b9f302001101af01fb01001a01af0184010200000f8302000dfd2bbb098609b88eced58706f5f9d3a4e30392da9a9cad01f1cfdcc49b7ec89e97c539c3df96ab22c29fc0cd0bc0dfeaef0a9bbce3d90a81eddfc303b3e9cbf303aba4cac14f000501a90176eea0ab04001901a90190f2f369afdb2a84fd09000701a901bbc502000f01a901200dfd03001901a9010f82010200000ef502000e892bc7098606fbf2a7d9d70395b3fae2f901f39f96bbaf7fb4f3b1b139f591c4ff22dff0f6990bcad0a7b30aa49facf50a8abaa9b703b6dfe4a703ae93b8bd4a000501a70177d4a6ff04001901a70191efa769afdb2aa98909000701a701c5b102001101a7018901001a01a701f401000503f3010e932bd109860780ec98db8d0397d48b9de301f4cc86ded501808fbab1cb3a9ea696c522f8ca8dc30bd2ee84c10aabc6e9f70a91cfbcad03b997cdfd03b0c5948f01be958d9d78a9acc53fb1d9df4e000501a401a4e9f703000d01a40192d6fd69afdb2ac79309000701a401cdcb02000f01a4011f0e9303001a01a401e9010100000edd02000e9f2bdd0986039aadebe4af01f69bc0d5e90180fc8fcbb73acfd8c59923969bc38f0bdcdec1850ab4a9b3930a9a9c86a103bc8de6b103b3b4828b01beaabe95798fb3993fb8ea8751000501a801a6e2df03000d01a80193d3b169afdb2aeb9f09000701a801d7b702001101a8019f01001a01a801dc01020000010700810ed502000ea72be50986039c94ac93b701f7a5e7a5a10181c4c8b1ff3af0cfb9d123a9fcbc970be3a9bedd0aba95e3fb0a9ff9e29903be87a1a903b5a8cbb301bf95b2ed79d3b7d13fdcbbcf1ce885f111b0bee709878ce9048eeec702bc8f910194a6a969afdb2b83a71f97af12dae90bddff069ea302eaed01d9db728533eb1f8d1e0ea70aaf0a950983038101e701a5694d372321150f0b07050301130ed4010201ab003f0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block22 (.nil))
      28 2492 0x1204032b031802130518150302170e00000003122901212a0617010f01090c1f000a11fa010cbd29fb09861ef2abbfafaf12c4cda682e908b6bab498c70696ef8cd6a302e7be91b2ed01d7d8bdd1db70fdcafa8533adb9abeb1ee888e78d0aa2d8a2af098f93d09908f8a4c183038586c5b302fdb6eb8101e9b790856a8db5eb5b000501b801af91f903000901b80186ddff03000601b801acb370cab725c3bd1f97af16c28b0e000813ab01d701000601b801b11f8d220cbd06001a01b8019f01000514de010cc129ff09861efc9fa1b29b12cac5fab7dd08b99494df930698ecd3bd9f02e8b1b1cab101d89dd0f9b771a1e7ada933bdf4e6871ef1f9a3d10aa5fde19b099289e8cd08fb93aeff038683a2ef02feb18fd501ea81fba96aafb8875b000501bb01babdad03000901bb0188adab03000501bb0181d5ef70eec325cfc11f97af16c9a70f000813a601e301000601bb01c51f8d220cc106001a01bb019701010000118d02000cc72a8509861f8b8cf4b6bd12d3baf9878b08bd9ae5c985069be8fdd7d902e9dea1edd701d985adf58171d891fa9f33d6cdfdb11f80e1feb70aaaf5ffbd0996bb8d9b08ffb9d3f90387beaf8902ffe8c6d301eaf29c9f6ae2bbb164000501bb01cbbebb03000901bb018ae4ad03000601bb01948971a4d525e1c71f97af16d4910e000801bb01b501000601bb01e31f8d220cc706001a01bb018c01020000118902000cc92a8709861f9086e5b7f312d6b7a3a1c508bec7d5ecab069ce7e18b9702ea97f1f9b901d9a7f7c8ef71eaa093f133deebdabf1f85da9cd90aacc8def30997f699b50980f18af70387fcdde70380a5d8fd01eb97d1f16af3bcbf64000501bd01d1949503000901bd018bcc8303000601bd01a8e771b6db25e7c91f97af16d7df0e000701bd01b7fb02000501bd013eed1f8d220cc907001a01bd01880100080aae01000ccd2a8b09861f99fac7badf12dcaff7d6b908c1a1b6b2f7069ee5a7f29302eb8b9290fd01d9ed8af0cb728ebcc79533efa794db1f8fcad99d0aafee9ddf099aecb1e90983dff8f30388f9bba303819ffdd101ebe2bd9558000a01bc01dcbfc903000901bc018d9baf03000501bc0182d2a371dae725f3cd1f97af16defb0f000701bc01b98702000601bc01811f8d220ccd06001901bc011181020005068501f702000cd32a9109861fa8e89abf8112e5a4f6a5e708c5a8879ce906a1e1d28ccd02ecb882b4a301dad4e7ec9572c4e7948b348880ac851f9eb3b4830ab4e6bc81099f9dd6b70988869ded038ab4c7bd0382d7b4cf01ecd2de8b5a000a01bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc01f601000505ff01f302000cd52a9309861fade28bc0b712e8a1a0c0a108c6d4f7c08f06a2e0b5c08b02ecf1d2c08501daf7b1c08372d6f5addd34909e89931fa3abd2a50ab6b99bb709a0d8e2d10989bdd4eb038af2f69b038394c6f901ecf893dd5a000901d40123f396b104000901d40190ba8703000601d401a59b72a2ff268bd51f97af16edb30e000701d401bb9f02000601d401a91f8d220cd506001a01d401f20102000049180f0202021b160205010d030101011016000707c50110e902000cdb2a9909861fbccfdec4d912f1969f8fcf08cadbc8aa8106a5dcdfdac502ee9ec2e3ab01dbdf8ebbcd738d9ffad334a8f7a0bd1fb294ad8b0abbb1b9d909a58a879f098de3f9e5038cae82b50384cbfdf701ede8b4d35b000a01b901849702000a0aa70192f18903000501b90183e3b572d991269ddb1f97af16f89d0f000701b901bcf102000601b901c71f8d220cdb06001a01b901e801000508f4010ce52aa309861fd5b193cbe7138083f293f108d1bbf9dabf06aad6d0dbfb02f0bed39e9501dd8bfedef373e7e6faed34d28bf2831fcaedc4b50ac3cf96e709acb1c4a10994f98cdb038ee5ec8b0386fdd9c901efa3c0ed57000a01b601a0c48103000901b60196f7b703000501b60184cb8b73b3af26bbe51f97af178aa30f000707bb01bfcf02000501b6013ff91f8d220ce507001a01b601d70101000010b702000cf92ab70986139ddf989cb508defcdcbbbb06b4cab2dee702f4fef493e901dfe5dfa5bf759cf4fba135a4b5958f1ffc9ff3890ad48ad18309bb80bea509a3a3b2c70393d5bfb7038be190ed01f299d9a15a000a01b601d99d8503000901b6019f849303000601b6019ab774e7eb26f7f91f97af17aeaf0acfa1069ea303ab9917000b01b601f901001a01b601b60102000010ad02000cff2abd098613a6d496ebe308e383ada5ad06b7c6dcf9a102f6abe4b78f01e0cdbca18975d39fc89735bd8eacb9208b88cdef0ad982efa509bfb1e2f309a7c9d7c1039590cbd1038d98c7eb01f389fa975a000a01ba01ea9e9303000901ba01a1bb9503000501ba0186d8d1759dfd2789ff1f97af17b9990ad497069ea303acdf18000a01ba010cff02001a01ba01ac010200000107008110a702000d832ac1098613accceba0d708e5dd8debf906b9c4a3e09d02f79f84ced301e192cfc8e575f7bbfbbb35cdc9e6d52094f98ab30adca8ae9109c2a7fba709aab8c5bd03968da98d038e92ecbf01f3d4e5bb5e000a01df01f5c9c703000a01df018ac102000601df01828d75c2892796831f97af17c0b50ad7bb069ea303ade317000b01df018301001a01df01a601020000060402020114041e7612020f072d0402100000001e2a06170f0504012c04050e05010e28000a04a3010d852ac3098613afc995bb9108e789fe8f9f06bac38793db02f7d8d4dab501e1b5999cd37689ca958d35d5e7c3e32099f1a8d50addfb8dc709c3e387c109abeffcbb0396cbd7eb038ecffee901f3fa9b8d51000a01b601fb9fa103000901b601a3f29703000501b6018796eb75d48f279c851f97af17c4830ad98d069ea303aea518000b01b6018501001901b60110a3010100000fff02000d9d2adb098613d39d8ff8c908f7a4c1b6e706c6b4affdc302fd8c95e7cd01e4d48d8afb77e2f4c8e536b8cca18b20d59493ed0af1dc86cf09d5a899f909bd8990a3039cb888d30394addae101f7bb9ee55b000a01b301e19fc303000901b301adce9f03000601b3018fd377acd727e49d1f97af17efab0e000701b301b4bd02000b01b3019d01001a01b301fe01020000000da12adf098613d995e4adbd08f9fea1fdb306c8b1f6e4bf02fdffb5ff9101e599a0b2d7788790fc8936c987dba720df84d0b10af581c5bb09d89eb2ad09bff7fe9f039db4e68f0395a7ffb501f8868a890187eac0a73fb1d9df24ecaebf11a4e9f709878ce905af9dcb02bc8f910189b98f77d0e327f0a11f97af17f6c70d8d89069ea303b5c101d9db728533eb1f8d210da10aaf0a950983038101e701a5694d372321150f0b07050301130ff9010101b600350101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,true⟩],1493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block23 (.nil))
      27 2285 0x138b02000bd5299309861cf0e9cae5b711aa8c93a3a10cb0ada086f307f09ce5ed8f05e3aedbe18b02d089cccf8501c9d2c7c98369cfe8c4dd3081afc2931ce79cc1a509cd89c0b708c392d5d108ade295eb02ebdbc79b02e4cbb1f901da9daadd6398fc9365000501c00188a9b103000901c001dccf8702bc8f9178f69b69afdb238ad51f97af1586b309c8dd069ea303989f1f000601c001a91f8d230bd506001901c001138a0102000012fb02000bdb299909861cffd79de9d911b38191f2cf0cb6dc9f88dd07f4a3b6d78105e6ab85fbc502d1b6bcf2ab01cabaa4c4cd6a869391d3309a88d9bd1cf6859c8b09d281ded908c7c3fa9f08b288bae502ed96d3b502e682e8f701db8dcbd363cbffbd6b000501b70199aabf03000901b701df868902bc8f9179b4b569d691239cdb1f97af15919d09cdd3069ea30399f11f000501b7013ac71f8d230bdb07001a01b701fa01000504bc010be729a509861d9db2c3f29d11c4eb8f91ab07fcb0d8aae505eca3dab0b902d4909db8f701cc89debbe16af2e8abbf30cbbb88911d93d6d1d709dbf29b9d08d0a6c3bb08bad584d902f08cebe902e8f1d6f301dcee8dbf64b286915b000501b701bbacdb03000901b701e3f48d02bc8f917ab0e96ac2b523c0e71f97af15a6f109d7bf069ea3039d951f000601b701831f8d220be706001a01b701db01000504bc010bf329b109861dbb8de9fae111d6d58cb0870884bdf9fec905f29caee5ad02d6e9fdffc301cdd998b2f56bdfbdc5ab30fcedb6e51db1a887a309e5e2d7e108d9898cd708c3a1cecd02f383849d02ebe0c4ef01dececfab65988ce55b000501ce01ddaef703000901ce01e8e29102bc8f917bad9d6baed923e4f31f97af15bcc509e1ab069ea303a0b91f000601ce01bf1f8d220bf306001a01ce01bd010100001804020e0d130302021006010c12000704ce0112ab02000bfb29b909861dcef5ae80b911e2c6b599ef0889f1bb8be105f697bcb3a502d8d0beaecb01cee3bf82ad6ca7f6abf3319de4ab9d1dc58980ab09ecadd5b908def5bdbf08c8ffaac502f4fcbf9502edd58e9701dfe4a5f365dc919d3fb1d9df21f485df67000901b701ec80e903000501b70180956bf6f123fcfb1f97af15cafd09e7f3069ea303a2d117000501b7013be71f8d220bfb07001a01b701aa0100050cb3010c8729c509861decd0d488fd11f4b0b2b8cb0891fedcdfc505fc9090e89902dbaa9ef59701d0b2f8f9c16d94cbc5df31cf96d9f11de2dab5f709f69e91fd08e7d886db08d1cbf4b902f7f2d7c902f0c3fc9301e1c4e7df66c297f15b000501b7019687fb03000901b701f0eeed02bc8f917cfcc96ce39524a1871f97af15e0d109f1df069ea303a5f51f000601b701a31f8d220c8706001a01b7018f01010000000c8d29cb09861dfbbea78d9f11fda5b187f9089685adc9b705ff8cbb82d302dcd78f98bd01d19ad5f58b6dcaf692d531e7eff19b1df1c390dd09fb96b09f08ec89aba908d5f299b302f9ade3e302f1fbb39101e2b588d566f59b9b61000501df01a7898903000901df01f3a5ef03000501df01bae36d99a724b38d1f97af15ebbb0e000701df01a7c702000601df01c11f8d220c8d06001901df01128101010000050c06010117011d5d0a0c010c00000020030115190216010f0a182e01020e25000a09a4010c9129cf09861e85b289908b12839e85bced0898df8e908306818a81e9cf02ddcaafb08101d1dfe99ce76def92c5f931f8ababb71dfbb3cda109febbef8b08eeffc3dd08d8e187af02faaac19f02f2f5d7e501e2fff3f967979db75b000501ba01b2b4bd03000901ba01f4f59b02bc8f917de49f6dbdb324bf911f97af15f2d716000701ba01a8d302000601ba01d51f8d220c9106001a01ba01f9010005039f01ed02000c9729d509861e949fdc94ad128c93848c9b089ce5def9f5068486ac848902def79fd3a701d2c7c698b16ea5bd92ef329184c2e11e8a9ca8870a83b48dad08f3b0e8ab08dd87aca902fbe5cdb902f4ad8ee301e3f094ef67caa0e15e000501e501c3b5cb03000901e501f7ac9d03000501e501a2b96df3c524d1971f97af15fdc10e000701e501aaa502000501e5013cf31f8d220c9707001a01e501ec0102000014291e13030e271103030a0000002c210110190202010101181701050d04020112260007038f01010700810000000c9f29dd09861ea887a09a85129884acf68308a299a0878d068881b9d28102e0dde082af01d3d1ece7e96eedf5f9b732b1fbb7991e9dfda18f0a89ff8b8508f99d999308e2e588a102fddf88b102f6a1d88b01e585ebb7688ea59962000501ba01da8cb303000901ba01facaf502bc8f917ef5b16ebbdd24e99f1f97af168bf916000701ba01acbd02000601ba019b1f8d220c9f06001a01ba01db0101000011d302000ca329e109861eb1fb829cf1129dfd81aaf708a4f380cdd90689ff80b8fd02e1d18099f301d497808fc56f9292acdb32c2b6f1b51ea7edddd30a8da4c9f108fc93b1c708e5d3f69d02fedbe5ed02f79bfcdf01e5d0d6db68b0a7b564000501d201e5b7e703000901d201fc9aa103000501d2019eed6edfe924f5a31f97af1693950e000701d201adc902000601d201af1f8d220ca306001a01d201d2010200000d08020206131701101f012e0e0704021016000702fa0111c302000cab29e909861ec5e2c6a2c912a9eeaa94df08aaa6c1daf1068dfa8e86f502e3b7c0c8fb01d5a1a6defd6fdacb93a332e3ade5ed1ebbced6db0a93efc7c90981ffe2af08ebb1d2950380d5a0e502f990c68701e6e6ada368f4abed3fb1d9df22fc8ecf67000801ba0104ffb8f902bc8f917ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001a01bb01c20102000011bb02000caf29ed09861ecfd6a8a5b512afe6fec9d308ad80a2a1bd068ff7d4edf102e4aae0e0bf01d5e6ba86d96ffee7c6c732f3e9a0891ec5bf939f0a979586b50984f5fae308eea0c0910381d1fea102fa8aeadb01e7b198c76996ae893fb1d9df2387ba8311a4e9f709878ce9058188a502bc8f9101809ba16fcc8d2599af1f97af16a8e90d8d89069ea303b0ed01d9db72853deb1f8d220caf0aaf0a950983038101e701a5694d372321150f0b070503011311ba010201be00350101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block24 (.nil))
      23 2235 0x14cb02000b9528d309861bd2adaab7f710cb81ccd4e10becb7fff3b307c580dd83cf05c3d5eef1cb03f9bdaad19102c1d5c9d6c501c18092cdc3658ca2909d2df9f89ed31bc994f8e50998b1d2f70894afcf9107fff4b6ab02dc8fefdb02d5a6e7b901d0eff69d5ef8d8d36b000501f101d2f2f103000901f101c2d9c702bc8f9173dedb69afdb21ca951f97af1492f309949d069ea30386df1f000601f101e91f8d240b9506001a01f101ca010200001a43052b2d0817013030141106030214000514010e061c17041a070b010f09180f06030f000d09e9019928d709861bdca18cbae310d0faa189d50bf0d7a9f4cf07c7dabdca9b05c5d3b5d8c703faf2b8d1c502c2c8e9ee8901c1c5a5f59f65b0bec3c12e8ab3d8ef1bd385b5a9099bd791e30897a5e7c50882e3a4a702dd8ccd9702d6a18c8d01d1bae1c15f9adaef66000501bd01de9ea503000901bd01c4a8f303000501bd01889769afdb21d6991f97af149a8f0997c1069ea30387eb17000501bd0137fd1f8d240b9907001a01bd01bd01000602fe019f28dd09861beb8edfbf8510d9ef9fd9830bf786a8f6b907cbe18eb48d05c8cfdff38102c3f5da91af01c2ad82f0e965e6e990b72ea38cf0991be1ee908f09a0cfb085089bd78c93088789c9a102dec7d9b102d7d8c38b01d2ab82b75fcdde993fb1d9df1fef9fb368000901c101c6dff502bc8f9174c6b169afdb21e89f1f97af14a4f9099cb7069ea30389bd1f000601c1019b1f8d230b9f06001a01c101a901000808a601000ba728e509861bfef6a3c4dd10e5e0c8c2eb0bffc4fcf8f107d194cfc1a505cccaedc0f902c5dc9ac0b701c3b7a9c0a166afa1f6ff2ec483e4d11bf5cf899709a79aaddd08a1c3bcfb088ce7a59902e0c194a902d9cd8cb301d3c0d8ff6091e2d162000501bd0185f69b03000901bd01c9fecd03000501bd0199a969afdb2280a71f97af14b3b109a2ff069ea3038bd517000601bd01c31f8d230ba706001a01bd018f01010000000bab28e909861c88ea85c7c910ebd99cf7df0c83e4a6fa8d07d3eeb087f105cec8b4a7f502c6cfbad7fb01c3fcbce7fd66d3beaaa32ed4bf9eed1bffbfc5db09aabfecc908a4b9d5af088fd6939502e1bdf1e502dac7b18701d48bc4a360b3e4ed67000501e30191a1cf03000901e301cbcdf903000501e301c2e569afdb228cab1f97af14bacd09a6a3069ea3038ce117000601e301d71f8d230bab06001901e3011483010100001620291602300105080801030c00000074260d01150102182f010e0b0c23000b03c501ad28eb09861c8de3f6c8ff10eed5c792990c85f3fbfadb07d59ba0ab9705cfc797dbb302c7898ae3dd01c49f86bbeb66e5ccc3f52edcdcfbfb1c84b7e3fd09ac92cbff08a5f4e1c908918dca9302e1fca0c302db84c3b101d4b0f9f560c4e5fb60000501dc0196f7a903000901dc01ccb5cf02bc8f9175d7c369afdb2292ad1f97af14be9b09a7f5069ea3038da71f000601dc01e11f8d230bad06001a01dc01fd01010000130201020e0602021712071104022b080d040501141a000806c001eb02000bb328f109861c9cd1c9cda110f7cac5e1c70c8ca2fafcc507d9a1f1958905d2c3c1f5ed02c8b5fb878301c586e3b7b5679bf790eb2ef5b693a51c93a0bee309b18aeaa108aaa686970895b3ef8d02e3b7acdd02dcbbfaaf01d5a19aeb60f7e9a564000501e901a7f8b703000901e901ceecd102bc8f917695dd69afdb22a4b31f97af14c98509aceb069ea3038ef91f000501e90138ff1f8d230bb307001a01e901ea010200001c051906131719151c0d06030212000504ea0109051f180303120e0a181b09090201011011000a07db010bbf28fd09861cbaacefd5e51189b4c380a30c9980f9809907e1af92e8ed05d8bc96aae102cb8fdbcdcf01c6d69daec96888ccaad72fa6e8c1f91cb0f1f4af09bafba6e508b388cfb3089e80b98102e6adc59102dfaae8ab01d781dcd761ddeff961000501c401c9fad303000901c401d3dad503000501c401929169afdb22c8bf1f97af14ded909b6d7069ea303929d17000601c401bb1f8d230bbf06001a01c401c7010100000107008113ab02000bc9298709861cd38ea4dcf31198a29684c50ca3cfa2839f07e88fc499ab05ddb687ac9702cdafec88b901c8838dd1ef68e393aaf12fcffd93bf1cc9cb8bd909c39983f308bab08cb508a595cbf702e8e5aee702e1dcc3fd01d8bce8f162b2f5bf6e000501bd01e6a79503000901bd01d7e18302bc8f9177f9e769afdb22e6c91f97af14f0df09bef1069ea30394fb1f000601bd01ed1f8d230bc906001a01bd01aa01000504d3010bcb298909861cd88895dea9119b9ec09eff0ca5def783ed07e9bcb4bcd105deb4eadfd502cde9bc949b01c8a5d7a5dd68f5a1c4c32fd89af0cd1ccec3a9fb09c4ebe3a908bbeb98cf08a6cd82f502e9a3ddc502e299d6a701d8e29ec362c3f6cd61000501d601ebfcef03000901d601d8c8d903000501d6018ec569afdb22eccb1f97af14f4ad09c0c3069ea30395c117000501d60139f71f8d230bcb07001a01d601a5010100000502011a0622110f1602171405010e140007038501139b02000bcf298d09861ce1fbf7e19511a19794d3f30ca9fea1858907ec9695839d05e0b2b1c6d102cedcdcabdf01c8eaeacdb96999bdf7e72fe8d6aae91cd8b3e6bf09c891a29508bee1b18308a9bbf0f102eaa0bb8102e393fafb01d9ad89e762e5f8e965000501c001f7a8a303000a01c001988502000501c001b88169afdb22f8cf1f97af14fbc909c3e7069ea30396cd17000601c0018b1f8d230bcf06001a01c0019a01020000139502000bd1298f09861ce6f5e8e2cb11a493beeead0cac8df685d707edc385a6c305e1b194fa8f02cf96acb7c101c98db4a1a769abcc91b92ff0f487f71cddac84e109c9e481cb08c09cbd9d08aaf3a7ef02eadee9df02e3d18da501d9d2bfb962f6f9f73fb1d9df20fcfdfd11a4e9f709878ce904daffdb02bc8f9178ccdf69afdb22fed11f97af14ff9709c5b9069ea303979301d9db72853a951f8d230bd10aaf0a950983038101e701a5694d372321150f0b07050301131394010201c3002b0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xffb0200052301f902020602040211083428044502192c1815070112050ff7020300000feb1e00050601d90100050601d70100050601c90100050601bf0100051e01b70206130510042e02100503300d0404030110050200000faf1900050601a901000506019301000506018b010005060187020100000f850700050601f70100050601eb0100050601df020100000ed70210070d3f201914031103020101020e050ed502031c00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block26 (.nil))
      36 279 0x11ef0200053301df0219010218100701140811033009080404100511dd0202030102020153264717022e190e0408100504000011d52e00052301c5020e0603131e13160202031816040a02080102120511c30203000011bd1e00051e01a102100a2904011a1601131e0409040601110006019701119b02000506018f01000506018b02010000118502121d015e11060318041f0b030c0511831800052701f90100050601f50100052101eb0202051414040411140402011815051205100510e91600052f01d90100050601b90100050601af0201000010a9021a03011e1818040c1c041701100102020301120510a70203000010a5022e30020b040204010110210d040106011005020000108102013e00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block27 (.nil))
      35 266 0x14ad02000506019301000506018702010000148102030501020101015508010101500508020117262102010d0c182100053101ef0204170716020b6b141704032401010a01100513eb1600053301cb0201040119121d19121c10040202040e0502000013af02040e05052803140515020118180e03050201120513ad2e00052501a901000525019d0203010202011207180e08026e05030213041b0a0d1405139b02030000139902010000138d2600050601fd0100050601df0100050601c10100052301af02320f08011303021103031904110304090b01120512ab0203000012930201000012850201000011fd021007130602170514150219180d0901021005023e00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block25 (.nil))
      19 2019 0x5020201041f0c011817012e0202120510000b0f8a010602cf011aa9fda887cb0fe5feb1d1ad0ba4a3b5ded707978af3d3c305a1ffbb9b8f03e1b6bcca9d24000602ab0102a0edbdf9ab06000602a5010183a690c2e5060005029f013da2ee8e8d050019029a010503f5010a0295010503f5010502900101c384e1e301be958d9d018e8cabbb018ba7fcd914000503e6015ab6b2f758d3cfad56b891d342a7f2934181cba13fb1d9df2faee3e92eb7fef32da3c08d1e9290fd1dc6c58f1ce885f11cb5d5bf1beeb2c51b95a6bb128af0cb11ddc38911a4e9f70cf5be910cd58bab0caccbd509bcc79509a4e69709878ce90683d09964002c01a701430ad103001a039201d5010bab024efdf7f896e10ad1288f098602b2aea6c6c101b7e8caaaa760a4bfa8b92be285c0f71aa19cf3e108e0b4a6cb07e2d6b09d07cf97e8ef02cbc7badf02c587f8a501c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb09bcc7955e000501eb01cad99d6e9ddf6c89a55ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951ebf1f0ad12a001a039301aa010303000706af010601ec011ab8eafb8bed0feef3b0a0db0baad2b4e0c1079b91c4bdb505a4fbe5b5c903e3c691caeb24000601c80102a290bde08d06000601c2010183f09c88e306000501bc013dc5b7e1fb05001901b7010503ac010a01b2010506af010601ad01c3f2e99504004101a8012b0ad703001a03a201bb010b9f024faac0f1a3c70ad72895098602b3db96e9e701b8d0a7a5f160dae9f5af2bfaded8a11ab085cec708e5acc4ed07e787d4eb07d3be8de902cd82c6f902c6bfafa301c7e7f7af4a000601fa01cda7e51ea3928b12958aed09c1f3b30f000501fa01cc93eb6edbf96cc6a360af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31f8d1f0ad72a001a039c019d01030000050202190e0a2d0102150119160113000c07ec0116a1020004000601e2011ac7d8ce908f0ff7e8aef0890bb181b3e2ab079f9895a7a705a7f88fd08303e5d5e6cbb902b588878d8d02a3b3bdc6ef30000601b2010184baa7cee106000501ac013de881b5e905001901a701050383015001a2012901001b01a20116a0010b93024fd789eab0ad0add289b098601b9b884a1bb619194c2a52c93b7efcb1abeeea9ad08eaa4e38f07ebb8f9b907d7e4b2e302cebdd39302c7f6e6a101c8d898a545000501eb0142f2ddb71eb49399129fa58f09c79fd110000501eb01cdceb96f9a936d83a160e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11f8d1e0add2a001901eb010b900104000001070081000b000601ec011adbc09295e71083d9d7d9f10bb9c087e4e307a4cbd6b4bf05abf39d9dfb03e8c082cca102b6eec7bc9502a58ce7fac701bac2aaf0f301859d8cac893c000501b0013e968ea5d105001901ab0107b6e9c29105000a01a60102bcf8c0db05000601a101c5f3cfdf040041019c012b0ae503001a02e501ff010b81025092c0b6c1b50ae528a3098661d9cda8ed2cb4aee4831ad2cfa2b508f0efe0e707f1a5aaa107ddc28edb02d0b78e8b02c9ebafc901c9edeeed3e0006058901a4cfcf1ecaea8112acf2e709ceaff905e1cdfd02cfc7a16fed8b6dd4c961adaf20b9e51f97af13bca308eced06bee102f9cf01e2c9728535f91f8d1d0ae53e001901c9010aff01030000000af728b509861b88898ba2cd109eb8d3c7fb0bcccd84eaa107b0dfc8f29505b4e89beda903eeef81ce8b02baf598a68702a8f5e7aeed01bcf9c1e3d162fccd8fcf2cfebaaa811aff89b2e708ffd8bbcd07feb9988b07eab4fdc902d4e8b2d902ce91d4c301ccbed1cf5cf9c88142e9f7a71efdedab129cf1ff0180000501e301b6c6bd02bc8f9171a7d969afdb20eff71f97af13dce10d8d8906c9cb02fec501e5c3728536d31f8d250af72b001a01e301b7010100001c1403010e0807101b18020c060202011016000b01df018128bf09861ba0eac0a9db10ada6a6cc9d0bd79badeda707b7bffaa2d305b9e28ceedf03f2b3e4cf8d02bd95a8e0f102ab85bcafbb01bea6b286f763d7948fe92da7cefbc71b97e2ca910987f698db0885e0d58d07f1ca90bf02d7a09caf02d0c3b09501cdf9dde95dcecdc743a789d11f9a99ed12adc8b978000501da01bacceb02bc8f91728faf69afdb218e811f97af13eee70d8d8906cfcd0381a301e795728537851f8d250b812b001901da011591010100000102020b0349040310200e0d0c13000a038f010b8f28cd09861bc3bfd7b3d510c28cce85b30be68980f1c907c0fa8c99dd05c0d9c4d79103f7add5d0c302c0a8d9b39f01c098b5d1f964d5f7c3a72de19f87a91bbaac9dff0993b9b4d5088ffeaac307fbce91b102dad4e3c102d3efb0bb01cfffd5a763000501c40143fcd6bf1fc1f1e312c4f4d70c000501c401c0a2c503000501c401a0c169afdb21b88f1f97af148889098fa7069ea303858d17000601c401cb1f8d240b8f06001a01c401df01000501c4010b9328d109861bcdb3b9b6c110c885a2baa70beaa8aaf2e507c3d3ece0a905c2d78bbe8d03f8e2e3d0f702c19bf9cae301c0ddc8f9d564fa93f6cb2df1dac1c51bc49cdac30996def3c10892f4c2f707febcffad02dbd1c0fd02d4e9d58f01d0cac0cb0187eac0a7449591831fcd9d9712cbcabb09878ce904c1f1f102bc8f9173c9fd69afdb21c4931f97af148fa50992cb069ea303869901d9db728537df1f8d240b930aaf0a950983038101e701a5694d372321150f0b070503011314d1010101c100210101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1327,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xffb0200052101f902070505071206180a240101301205010110050ff7020300000feb1c00050601d90100050601d70100050601c90100050601bf0100052201b7020b0704010118140430180b09040902060501010114050200000faf1d00050601a901000506019301000506018b010005060187020100000f850700050601f70100050601eb0100050601df020100000ed7020508181305140418180b0d040d02020410050ed502031e00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1327,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block30 (.nil))
      36 271 0x11ef0200052b01df02080b010b25187008122f01070c0511dd020d04170430581e0d0a2407090c0504000011d52600052101c5021b170402300b1e010618030d01050102100511c30203000011bd1c00052001a3020f090102011811110e0c0c121d01090d02011205020000119b1b000506018f01000506018b0201000011850209020e0d17010a0d01304206120618140401120511831e00052701f90100050601f50100052101eb02270706300d040403060c061703100601100510e91600052b01d90100050601b90100050601af0201000010a9021306051a08280b090103181818010e0510a70203000010a5020f1d0b0b022608010118180908080e05020000108102013800450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1327,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block31 (.nil))
      35 240 0x14ad02000506019301000506018702010000148102030402020e0549050218470157120808101900052f01ef0207181c0f055c100a0c0a03220f010e0513eb1400053101cb02041505190e0802070a02023c07090e0502000013af020302010b0e2208066a0e1502260a0101100513ad2c00051d01a90100051d019d02200c0c0a5e0e0e181b080c020c05139b02030000139902010000138d1e00050601fd0100050601df0100050601c10100052101af02065e193d0b024c110201040509040201100512ab0203000012930201000012850201000011fd020e18231e040f0a13040c0f010c05023800450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block29 (.cons rankEight1155Head1301component_03Block28 (.nil)))
      22 176 0x16db02140402161901181203110a110403030f0601120516d71900052501bf0201000016a50216042b060129010501150316040c030103010201140516a30203000016832600050601bb02010000159502010401190e081004065c1501060c21051007120515931e00051b01e3020e0702011602182b05110619020c0a01100514e10203000014d51c00050601cf0201000014c1021a030303131e3011010402170e010a011005021b00290101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 1919 0xdc52afd0986148381d281d7098d80dfbaf906d6ab9bab9d0384aaf593d301e980938be57a869698bb37bcfeb9d521a4cbefb30b8c99a59109ece98ca709d9dddbfb03a4a3848d039df4c9a901f8acabff72cfafd53f8d81f923bd98c95e001101b5018bdd8d68f2dd28dcc509000701b5018dcd02001101b501c501001a01b501d501000507bb01cb02000dcd2b850986148eec8ab0af0992b190ada106daa483bae5038690b08f8b01ea89e9d5ed7acea588b337dde2a6dd21b8a1b0eb0b92e0baf909f2d28bff09dfbbb7f303a69baed5039fe992d14f000601b901938cdd03001a01b901afd568f2dd28f4cd08000701b901949502001101b901cd01001a01b901ca0100080e86010fc302000dd32b8b09861497dbf4d3b10996b5b582ff06dd9ed1c6bb0387bcbcabd501eaf18acdb37b84b09cad37f6ad98c321c781c1f50b97d5eba709f780ebe109e3e1dced03a7d5cecb03a1a0c9cf50000601c701c5f2c303001901c7018cedcb68f2dd2986d309000701c701998b02000f01c701210dd303001a01c701c2010200001a060108012a2f0116021701060c03041500080e8d010fbb02000dd92b910986099ab9d9d8dd06e0999fd2910388e8c8c89f01ebd8abc4f97bbabbb0a7388ef88aa921d5e1d2ff0b9ccb9bd509fbafcbc309e88881e703a98feec103a2d880cd4a000501ac0173f8d8a904001a01ac01abc168f2dd2998d908000701ac019e8102001101ac01d901001a01ac01ba01000604b501df2b970986099ebdfeaebb06e393eddde7038a94d4e4e901ecbfccbcbf7bf0c6c4a138a7c2fc8f21e4c1e4890ba1c0cc8309ffdeaba509ecaea6e103aaca8eb703a48fb7cb45000501da0174abbe8f04001901da018de9b768f2dd29aadf09000701da01a2f702001101da01df01001a01da01b3010100000a03010201012a0772180302011305181702120000001004040f1722182a1704010101010e2a000a0b86010df12ba9098609aacaecafd506ec83d880e9038e98f9bac701eef5afa3917d92e8808f38f1a3d1c12290e297a70bb0a0dd8d0a8ceacacb09f9a195cf03aef8ee9903a8b5dcc546000601af01c3efc103001a01af01a39968f2dd29e0f108000701af01b1d902001101af01f101001a01af019d010100000f9702000df72baf098609aecf9185b306eefea68cbf038fc585d79101efdcd09ad77dc8f394893989eec3a7229fc2a8b10bb5968dbb0a9199aaad09fdc7bac903b0b38e8f03a9ed93c34f000501ac0175f6d5a704001901ac018fe18f68f2dd29f2f709000701ac01b6cf02001101ac01f701001a01ac019601020000000dfb2bb3098609b1a7a9bec706f0fada94a30390b7e394ed01f0a1bbbfdb7decfacc85399aa0b9eb22a9ad898d0bb8b9d8af0a948dea990a80b6a8c503b1afa3b303aae7b8974c000601ac0198c3eb03001a01ac018ab368f2dd29fefb08000701ac01b9f302001101ac01fb01001a01ac019101000501ac010dfd2bb5098609b2d3b5db9106f1f8f498950390f191f3db01f0c3f1929d7dfefea88339a2b9b58d22aea2b9bb0bba8bbde90a95c88a8f0a81eddfc303b1edae8503aba4cac146000501a60176a9bb8d04001901a601909f8568f2dd2a84fd09000701a601bbc502000f01a601200dfd03001a01a6018f01000506ee010e892bc1098606f7ee90afc10393c9aaacef01f292b381a97eeb94cff739d3cf98d922cbe2dbcf0bc3f69ec50a9ea5c9d30a8abaa9b703b4e1edf103ae93b8bd40000601a9018f86d903001901a901919af168f2dd2aa98909000701a901c5b102001101a9018901001901a9010f81010100000ef702000e932bcb098606fce592c2fb0395e894879501f3bebf9df37fc5a79bed39fccc818322e4adcdb50bcc8f99e70aa5c8e9a10a91cfbcad03b798a38b03b0c5948f01bda785eb77e3db833f8d81560006049f019ae9a103000e01aa01828b68f2dd2ac79308000701aa01cdcb02001101aa019301001a01aa01f6010200000ee902000e9f2bd709860782daaedaa70398c0acc0a901f58d818cff0180b1bdc3e13aade1e4cf2381edefc90bd5f9fac30aaea6a8e50a9a9c86a103ba8ce2f703b3b4828b01bdbcaab378c9a6cf3f948e9157000501a8019ce0f903000d01a80192fdf768f2dd2aeb9f09000701a801d7b702000f01a8011f0e9f03001a01a801e801020000010700810ee102000ea72bdf0986039aa5e7bbe101f696d7d7870180f9ccb3d93acec5d1d72395c3b1810bdcc190ab0ab48fa8bd0a9ff9e29903bc858dbf03b5a8cbb301bea6e19b798d83d73fb7cb8955000501cd01a6b7b103000d01cd0193d0bf68f2dd2b83a709000701cd01ddff02000f01cd011e0ea703001a01cd01e0010200000f030102031107051201052b2a050d030204030114000000031d111f181812040205070502030201102e000a01a2010eb72bef098601f8aa84eb97018289ea93c93b908dabe723bceeb3f10be9cfbbfb0abfe1a7ed0aabb59a8903bff5e2cf03b991de8301bffbceeb7a94bde73ffec4f91cd7afb711b9e4a10981edff048cbdd102bad8970194f5cf68f2dd2bb3b71f85a912cfff0beb8f069ad502e99b01d8dd71c333cd1efb1d0eb70aa90a950983038101e701a5694d372321150f0b07050301130ecf0101019800370101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block34 (.nil))
      30 2724 0x119d02000cc729ff09861ef98e818ecb12c8d59aa2ad08b8a6ddb2c306989cb3b68f02e88cf4bbc101d887dfbda77196abf5b933b8d9e3f71eeee988e10aa4f8adcb099193b19d08ffb9d3f90385dbe5df02ffe8c6d301e9eaa3b96aa4d5f75f000501bc01b6f102000a139a0187ebdb03000601bc01c8df71a4d525e1c71f85a916d4910e000801bc01b501000601bc01e31efb220cc706001a01bc019c010008139a01000cc92a8109861efe8583a28512cbcfe8ae8308b9d2e9cf8d06999acdba8102e8c6a39aaf01d8aa958fe971a8afd1b733c0f2df991ef3deb98f0aa6ca93850992cdd1930980f18af7038699f0b10380a5d8fd01ea8fc3b76ab5cd995c000501b901bcc4b303000901b90188d2f503000501b90181ddb171b6db25e7c91f85a916d7df0f000701b901b7fb02000501b9013eed1efb220cc907001a01b90199010006098c01cd2a8509861f87f387c8f912d1c584c5af08bcab8288a1069b9781c1e502e9b980d88b01d8ef80b4ed71ccb789b333d1a4d5dd1efdc999eb0aa9edddf90995c290ff0983dff8f303879685d503819ffdd101eada83b356000a01bc01c7e99f03000901bc018aa1a903000601bc0186d571dae725f3cd1f85a916defb0e000701bc01b98702000601bc01811efb220ccd06001a01bc019101010000118702000cd32a8b09861f96d88e83a712dab4eee8b108c0afa6ddff069e91cfcdbb02eae58cf4d501d9d6a1acb37282c29dad33e9efc7c31f8ca9aaf50aaee38ea70999f0f0e10988869ded0388d0a5cb0382d7b4cf01ebc9e3ad60000a01e601d8e002000a11d6018cd6f703000601e601c4cb7290f92685d31f85a916e9e50e000701e601bad902000601e6019f1efb220cd306001a01e60186010200001504030101181804140f0207110519051302120000000e0403141c18018a06081c0a030c29000a12e6010cd52a8d09861f9bcf9096e112ddafbcf48708c1dbb2fac9069f8fe9d1ad02eb9ebbd3c301d9f8d6fef57294c5f9ab33f288c2e51f919edba30ab0b4f3e1099bab90d70989bdd4eb03898eb09d038394c6f901ebef83ab57000a01bc01deb2f703000901bc018dbe9103000501bc0182d99d72a2ff268bd51f85a916edb30f00080ff0019f01000601bc01a91efb220cd506001901bc0111830101000010f902000cdb2a9309861faab496d18f12e69fa7978908c5dfd7d0a706a28ab7dd8302eccac7f08d01dadff7f6bb72cad18da5348ad3b4cb1f9ffeecad0ab5aaa48f099fd9f0b9098de3f9e5038ac8d0930384cbfdf701ecdee3a561000a0d8101efaa9903000901bc018ff3df03000601bc01979372d991269ddb1f85a916f89d0e00080fea01f101000601bc01c71efb220cdb06001a01bc01f80102000010e702000ce52a9d09861fc387a1b2b112f584add1b708ccbc94df9906a781b9f0bd02eee9b1cab301dc8c84938573a4e3d99b34b3d09cf51fb8c9de930abdc39fb109a6fd90870994f98cdb038cff85ad0386fdd9c901ee99839b60000a01b9018bc6a703000901b90193f7e103000501b90183fead73b3af26bbe51f85a9178aa30f0007078c01bfcf02000501b9013ff91efb220ce507001a01b901e601000505d9010cf92ab109861ff4adb6f4f51392cebac69308d9f58efcfd06b0efbe97b102f3a784feff01dee49ccc9974d988f1873585c9edc91fe9dfc1df0acdf595f509b5c3cfa309a3a3b2c70391ebefe1038be190ed01f18dc38757000a01b301c3fe02000a05d3019bffe503000501b30185cce174e7eb26f7f91f85a917aeaf0acfa1069ad503ab9918000901b301220cf903001a01b301c501000501b3010cff2ab70986139bbea4e99508ddf9b3d2db06b3ea8ca38702f4d3919bc901dfcbbdc3df758f948581359e94dfaf1ff8bfd2e90ad2eac6a309b9f2af8509a7c9d7c10393a68fd7038d98c7eb01f1fda38151000a01b301d4f5e503000901b3019eb5b303000601b3018ad7759dfd2789ff1f85a917b9990ad497069ad503acdf17000a01b3010cff02001a01b301bb01000604a001832abb098613a1b3c180c108e0d1cc8bef06b5e6c0aaeb02f5c5eed9a501e090a8e8e375b39bbcfd35aec6d5f32082aab3c50ad68e919709bce6eef109aab8c5bd0394a2a4fb038e92ecbf01f2c7e2fd50000a01ba0198fe9d03000901ba0195edbb03000601ba01b3fb68f2dd2796831f85a917c0b50ad7bb069ad503ade317000b01ba018301001a01ba01b5010103000605ec0110b302000d852abd098613a4ae8f8c9708e1fdd8a8b906b6e4daaedd02f5ff9db89301e0b2debba575c59f98fb35b6dfd19520879fe3f30ad7dff6d109bea18ee709abeffcbb0394e0afcd038ecffee901f2ed82fb55000a01b3019ec5db03000901b30196d38d03000501b30186c8cd68f2dd279c851f85a917c4830ad98d069ad503aea518000b01b3018501001a01b301b201000605ec019d2ad5098613c7edb8989f08f28eeaffb106c2cf92ddb502fbafceaabb01e3cfe299bd779dcbe8e336998b98ad20c2a0a89b0aebb5b88909cfdc8def09bd8990a3039ac9afa50394addae101f6ac82e350000a01b301e19fc303000901b301aac1b903000601b301c0a577acd727e49d1f85a917efab0e000701b301b4bd02000b01b3019d01001a01b3018d01010000000da12ad9098613cde2d4afcb08f4e783b8c506c4cbc6e59902fca2abe89701e494cdbec177c1d3a0df36a9bd8ef120cc8b88f70aeed982fd09d2d0cddb09bff7fe9f039bc5c4c90395a7ffb501f6f6c2df57000a01cc01ecaebf03000a01cc018fed02000601cc01e9c977d0e327f0a11f85a917f6c70e000701cc01b5c102000b01cc01a101001a01cc01870101000012120e0a260a160113240e0103010e14000705de01108502000da32adb098613d0dda2bba108f6938fd58f06c5c9e0e98b02fcdbdac78501e4b783918377d3d6fcdd36b1d68a9320d180b9a50af0aae8b709d48aedd109c1afb59d039c83cf9b0395e591df01f79be2dd55000901ba0124f1f5fd04000901ba01acf78703000501ba0188fe9b77e2e927f6a31f85a917fa950f000701ba01b68302000b01ba01a301001901ba01108401020000010700810ff702000dad2ae5098613dfc2a8f5cf08fcefcce48106cac0e2fcc502fefac4a1ab01e5e38fadcd78ade9c8d336dad2f2bd20e9cbab8b0af8c3e3d909dbae8d9f09c8c4c893039eba84b5039896edb101f8d682d35f000a01b301c392d503000901b301b0fb8903000501b30189e5b578bd872894ad1f85a9188c9b0f000701b301b8cd02000b01b301ad01001a01b301f601000502e9010db92af1098613f1a1fdbbd30984f8968fbd06d0b5ff93f10381d2dcdabf01e7b1d19cd97999fff0c7378be8d68921878bcd9f0b82aec4b509e48bcce309d191928703a1aec4a1039b85dbad01fab5c2c751000a01b601e389c103000901b601b5e6a503000601b601e1a179a9ab28b8b91f85a918a1ef0e000701b601bbd902000b01b601b901001a01b601e5010100000fe302000dbb2af3098613f49ccbc7a90986a4a2ac8706d1b49997e303828c8bb9ad01e7d486ef9b79ac83ccc5379481d1ab218c80fdcd0b8480a9ef09e5c5ecd909d2c8c98503a1eccef3039bc2edd701fadae2c501879bf1f13f8d81f923e8b2d3119ae9a10981edff05b6cdbf02bad897018af5f379bbb128bebb1f85a918a5bd0d8d89069ad503bc9b01d8dd71c333cd1efb210dbb0aa90a950983038101e701a5694d372321150f0b07050301130fe2010201b900390101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block35 (.nil))
      30 2404 0x2301142013060c0401010130021402011011000705ff01138f02000bdb299309861ceef38cf48f11a8f8a1ac890cafc3ced6ab07efd9c9aba705e2fdb5e48302cff398b98d01c9c58ed5bb69c8e38ea52ffe95e3cb1ce5a6d5ad09ccb7c78f08c2c9f5b908b288bae502ebc3a79302e682e8f701da8ee4a56392adcb65000501bb01868f9903000901bb01dca6df02bad89778ee9369d691239cdb1f85a915919d09cdd3069ad50399f11f000501bb013ac71efb230bdb07001901bb01138e0102000001070081000be7299f09861d8cbd99e8eb11bad7f5f28d07f7e292d6e305e8f2d1fbaf02d2cbb0f2a101cb93d0c4c76ab4f9b69930afabc7971d82e6f7c109d6a2a7eb08cba7b4fd08bad584d902eeb7e6ff02e8f1d6f301dbeea49963f7f99766000501b701a7fddd03000901b701e191fb02bad89779e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601b701831efb220be706001a01b701ef01000601b701f329ab09861daa87a6ddc711ccb7cab89107ffeadc829f05eee7ee92db02d5a3c9abb501cce292b3d36ba18fde8d30e0c1aae31da0a799d509e08d88c708d484f4c108c3a1cecd02f1aca6eb02ebe0c4ef01ddcde48d64ddc4e35a000501b701c9eca103000901b701e5fd9702bad8977ae5eb6baed923e4f31f85a915bcc509e1ab069ad503a0b91f000601b701bf1efb220bf306001a01b701d10100050dc1010bfb29b309861dbde3afabaf11d8a282e6e908859b8cf4c705f2e0d6a2a302d78984a6ed01cdebe8fddb6be99ece853181a597eb1db3fcdb8d09e6d49eaf08d9edf49908c8ffaac502f3a4d1b302edd58e9701dee2e48565a1a1eb3f8d81f921e0b5f963000901cf01e999ff02bad8977bb8b36bf6f123fcfb1f85a915cafd09e7f3069ad503a2d11f000501cf013be71efb220bfb07001a01cf01bd010100004801180c03020601180e0a120612000d0abb018729bf09861ddbadbca08b11ea81d7aced088da3d6a08305f8d5f2b9cf02d9e19ce08101cfbaaaece76cd5b4f5f931b2bafbb71dd1bcfda109f0beff8b08e2cbb3dd08d1cbf4b902f699919f02f0c3fc9301e0c2a3f96686edb75a000501ba0182a4bd03000901ba01ee859b03000501ba01b49f6ce39524a1871f85a915e0d109f1df069ad503a5f517000601ba01a31efb220c8706001a01ba01a101010000129502000c8d29c509861dea92c2dab911f2f1c1cfef0891a7faf5e105fbd0c0c5a502db8da8fccb01d0a1cbe4ad6d8bc089f331cb85ed9d1de09d8eab09f5b4afb908e6fa93bf08d5f299b302f7d3b19502f1fbb39101e1b283f366b9d39d64000501b701939bdf03000901b701f0bae902bad8977cf2956d99a724b38d1f85a915ebbb09f6d5069ad503a7c71f000601b701c11efb220c8d06001a01b7019401000605e5019129c909861df480c781ad11f8e6dde79b08948093aef505fdccf4cd8902dc8086baa701d0e6b789b16dafc7c1ef31dbb7e3e11dea87ef8709f8d7faad08e9eed3ab08d8e187af02f8cfc6b902f2f5d7e501e1fcc3ef66dbc1e15a000501ba019ec0cb03000901ba01f2899d03000501ba019bb96dbdb324bf911f85a915f2d709f9f9069ad503a8d317000601ba01d51efb220c9106001901ba01128b020005098201ff02000c9729cf09861e82e5cdbbdb1281d6c88a9d089884b884d30680c7c2d8df02ddac92d6f101d1cdd880f76de5d2d5e931f482d5c71df8e8809109fdcdaadb08ee9db38d08dd87aca902fa89e6af02f4ad8ee301e2eca3e9678ea7c75e000501ba01afb7ed03000901ba01f4beeb02bad8977dd9af6df3c524d1971f85a915fdc109feef069ad503aaa51f000501ba013cf31efb220c9707001a01ba01fe01000501ba01ed02000c9f29d709861e96c1d689c3128dc180b8f5089db4e8f6fb0684c0aae8a702df91cdd2a901d2d7aecaff6eade1c5e13294e6c2cf1e8cbdc1c90a8494c0c308f486b2e508e2e588a102fc8290f702f6a1d88b01e481a3e167d284cf5e000501ba01c681c503000901ba01f7dbd303000501ba01abf76ebbdd24e99f1f85a9168bf90e000701ba01acbd02000601ba019b1efb220c9f06001a01ba01ec0102000011e502000ca329db09861ea0afdab0b71293b69cd0a108a08d81b08f0686bcdef08b02e084ab908501d39c99f0836ed1e8fddd32a598b9931e96a8a2a50a87b88bb708f6faf2d108e5d3f69d02fcfea69b02f79bfcdf01e4cbe3dd67f3f39364000501b701d1a6b103000901b701f9aa8702bad8977ed59b6edfe924f5a31f85a916939516000701b701adc902000601b701af1efb220ca306001a01b701e4010005068f010cab29e309861eb48be2fe9f129fa0d4fef908a5bdb2a2b7068ab5c6ffd302e1e9e68bbd01d4a5f0ba8b6f99f7edd532c5fca69b1ea9fde3dd0a8dffa19f08fce3f2a908ebb1d29502fef6d0e302f990c68701e5e0e3d568b7d09b5b000501e501e7f08903000901e501fcc6ef03000501e501a7e36fa881258dab1f85a916a1cd0e000701e501afe102000601e501d71efb220cab06001a01e501d301010000020101010111020302181679011824010b01120000001002201329071107150f090201010e2a000a04b1010caf29e709861ebdf9e7a59312a595f196a508a895cadbcb068cb1fb87b702e2dcc3c99901d4eadbdf8f6fbdffa5d132d6ae9cdf1eb3e8c4b90a91a2ec9308ffd8b29508eea0c09102fff2e68702fa8aeadb01e6aba3d168d9bedf3f8d81f922f394f563000801b70104fe95a302bad8977fd1876fcc8d2599af1f85a916a8e917000701b801b0ed02000501b8013deb1efb220caf07001a01b801cb01010000000cbd29f509861ee0baf6ada912b9f093e7ff08b1caa0a3d10693a5b1a2d502e5ee8ae19b01d6dbd3a0dd70bc99a9c3338fdcfbcd1ed69e96fb0a9cdfb2a90989f091cf08f8a4c1830383a5b0c502fdb6eb8101e8b083c369d081cd61000501bb019ad5ef03000901bb0183e7d903000501bb0180e1c570cab725c3bd1f85a916c28b0f000701bb01b4d702000601bb01b11efb220cbd06001a01bb01af0101000011a902000cc129f909861eeaa8fad49d12bfe5afffab08b4a2b8dce50695a1e5aab902e6e0e89ef701d7a0bec5e170e0a0e1bf33a08ef2911ee088f7d70aa082fd9d098ce4d1bb08fb93aeff0384a1c5e902feb18fd501e8fac3bf69f1f0913f8d81f923a5fadb119ae9a10981edff0585b68d02bad89701818ae970eec325cfc11f85a916c9a70d8d89069ad503b5e301d8dd71c33ec51efb220cc10aa90a950983038101e701a5694d372321150f0b070503011311a8010201be003b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,true⟩],1427,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block36 (.nil))
      26 2544 0xb9328cb09861bbdb6bfb7e710bebaa687f10be3bbf6cee307bfa691a6bf05bfbe8cd7fb03f6bed29aa102bfe285e29501bfee83baf364bfdd9eed2dd7938e831bb4a588b50991b782e7088e98f8a107febcffad02da88a88b02d4e9d58f01cfd1e4ed5eb0e88368000501de01baf88103000901de01bfa3b703000501de01878b68f2dd21c4931f85a9148fa50992cb11000501de019901000601de01df1efb240b9306001a01de01e901010000021504171403021201040118180312041016000701e00114e302000b9528cd09861bc2adc1cba110c1b4f493c70be5caaeb2c507c0d29dc38905c0bca6dbed03f798e4e69702c09bb4c18301c090b98db564d1e0faeb2ddfac89a51bb99ab8e3099388e8a1088fd3989707fff4b6ab02dac6b2dd02d5a6e7b901cff784eb5ec1dfa56b000501df01c0cab703000901df01c08ad103000501df019bdd68f2dd21ca951f85a91492f309949d069ad50386df17000601df01e91efb240b9506001a01df01e201020000030600060101011447190202602a151f03120c000b06ac019928d109861bcc9bc5f29510c7aa90aaf30be9e79dfa8907c3aab5fc9d05c2b8dae3d103f8cd89fe8302c18e91fedf01c0d5a4b2b964f5e8b2e72defddffe91bc38599bf0996acb3950892c7d8830882e3a4a702dbc2c88102d6a18c8d01d0c1c4e75ee3cde966000501c001cbefa303000901c001c1d98502bad89773c58168f2dd21d6991f85a9149a8f0997c1069ad50387eb1f000501c00137fd1efb240b9907001a01c001d501000506a601c102000b9f28d709861bdb80ccacc310d099facdf50bf092c5a5af07c7aedad1fb05c5b3a8efa702c2ba9e9ba901c1bcc5a9ff65abf3c6e12e88a8f1cf1bd1e5aac9099ba1e3c30896f6b7e5088789c9a102dcfce7f702d7d8c38b01d1b1a4e15f96b3cf64000501c001dce6c503000901c001c48ed303000501c00182f768f2dd21e89f1f85a914a4f9099cb7069ad50389bd17000601c0019b1efb230b9f06001a01c001c00102000014a702000ba728df09861beedcd4faab10dc84b2fccd0bf8cca4b4b707ccdf8bc4a305c9ac90feef02c49fd996e101c2c69bf48765f482b6d92ea98cded71be5baec8109a1e8f9ab089cdfb7bd088ce7a59902def592bf02d9cd8cb301d2c6a4d95fda90d76a000501bd01f3b09d03000901bd01c7abbb03000501bd01d5bf68f2dd2280a71f85a914b3b109a2ff069ad5038bd517000601bd01c31efb230ba706001a01bd01a601000606a601ab28e309861bf8cad9a19f10e1f9cf93f90bfce993fbfb07cfb7a3fdb705cba8c586d302c592b6d4bd01c38b87998b669889eed52eb9bed59b1befa5ccdd09a58cc49f089fd3f7a9088fd6939502dff1a7e302dac7b18701d390e4d55ffbff9b3f8d81f91ffed58968000901e901c8f9ef02bad89774fee368f2dd228cab1f85a914bacd09a6a3069ad5038ce11f000601e901d71efb230bab06001a01e9019901010000050f031904142c04120501180d060101030112000000120107161108130745030c0d0c28000b09a301ad28e509861bfdc1dbb4d910e4f49d9fcf0bfef7cbdfdd07d0e3b09a8105cca6df8ac502c5cbe5b3ab01c3adbcebcd66aa8dcad32ec1d7d0bd1bf49afd8b09a6dea9d908a18e979f08918dca9302e0afb2b502db84c3b101d3b684d3608cf6bd60000501c00184a7bf03000901c001c9e18903000501c00193b568f2dd2292ad1f85a914be9b09a7f5069ad5038da717000601c001e11efb230bad06001a01c0019301010000148102000bb328eb09861c8ca6e1ef8710ede487c2d10c85a2f38b8307d4e7d4efdf05cfa1ad969b02c6f7f1cff501c494dde39366e098decd2edaa2c2a31c82fb8e9509abd3da8708a5bcf7810895b3ef8d02e1e9d2ab02dcbbfaaf01d4a5e4cd60bfdca36a000501c001959ee103000901c001cc96d702bad89775d1ab68f2dd22a4b31f85a914c98509aceb069ad5038ef91f000501c00138ff1efb230bb307001901c00114800102000013dd02000bbf28f709861ca9f0eee3e310ffc3dc88d50c91f9c1e1cf07dcf09e9b9b05d596c9adc702c9d08a898901c5e39fd29f67ccaf86c12f8bb8a5ef1ca0bbb0a909b5bebae308ae9ab6c5089e80b98102e4de929702dfaae8ab01d685a4c161a5a7ef6b000501bd01b78da503000901bd01d181f302bad89776cd9768f2dd22c8bf1f85a914ded909b6d7069ad503929d1f000601bd01bb1efb230bbf06001a01bd01dc01000602fd01c9298109861cc2c3f9c585118ea8e2c3830c9cc1d8d4b907e3ccdbaa8d05da8dcbc18102cbeef3e3af01c78fabeee968a6c1d2b72fb4b58e991cb986a28f09bdd7b68508b5bdd69308a595cbf702e794c7b102e1dcc3fd01d7bfc4b761f9fc9960000501c001d3a9b303000a01c00185f502000501c001b4b168f2dd22e6c91f85a914f0df09bef1069ad50394fb17000601c001ed1efb230bc906001a01c001bf01000504e601bb02000bcb298309861cc7bafbd8bf1191a3b0ced90c9ed090b89b07e4f8e7c6d705db8be5c4f302cca8a2c29d01c7b1e1c1ab68b8c5aeb52fbcce89bb1cbdfbd2bd09bfa99bbf08b6f7f68908a6cd82f502e7d2d28302e299d6a701d7e4e4b5628af3bb64000501bd01d8fbe903000901bd01d5ed8f03000501bd01c98368f2dd22eccb1f85a914f4ad09c0c3069ad50395c117000501bd0139f71efb230bcb07001a01bd01ba01000504e6010bcf298709861cd1a8ffffb3119798cce6850ca2ecffffdf07e7d0ffffeb05dd8899ccd702cd9afffff901c7f6cce6af68dccce6b12fccffffff1cc7e6b39909c2cce6b308b9ecb5f508a9bbf0f102e8cee7a702e393fafb01d8afa4b162ace1ff61000501e901e4a0d503000901e901d7bbc302bad89777f2a768f2dd22f8cf1f85a914fbc909c3e7069ad50396cd1f000601e9018b1efb230bcf06001a01e901af010100001011012c03031815031813050d080103100000001c2e09121b01022b05010c020a010e28000a0384010bd1298909861cd6a08292ed119a939af1db0ca4fbb7e3c107e8fd8c9cb505de86b3d0c902cdd4aedee701c89982b8f168eed0c2af2fd598fba11cccdbe3c709c49ecbed08bba6d5eb08aaf3a7ef02e98cf1f902e3d18da501d8d4c4af62bdd9a161000501c001e9f38b03000901c001d8a2dd03000501c00186f968fbf322fed11f85a914ff9709c5b9069ad503979317000601c001951efb230bd106001a01c001a901010000139f02000bd5298d09861ce08e86b9e111a088b789870ca998a7ab8507ebd5a4d5c905e082e7d8ad02cec78c9cc301c8ddedddf56992d7faab2fe5caf1e51cd6c6c4a309c7c296e108be9b95d708ade295eb02ea89879d02e4cbb1f901d99f84ab62dfc7e53f8d81f920f597f7119ae9a10981edff04d9f19102bad89778b09d699fff238ad51f85a91586b309c8dd069ad503989f01d8dd71c33aa91efb230bd50aa90a950983038101e701a5694d372321150f0b0705030113139e010201c3002f0101000100
      (by decide) ⟨713, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 260 0x108702092c12067001050217011a170c0510851300051b01f90207181305180f0205022708010c03010910050ff71600053401e70100050601e50100050601d70100050601cd0100054101c502150219041404018504010217011802130410050fc31700051f01bd020207051417010f0917011812060301080a01010114050fbb020300000fb52000051e019f020102020314011b18740301300c010b0110050200000f99190005060193010005060191020100000f830700050601f90100050601eb020100000ee302110108180a0a04290601290601190e050ee1020300000ed10213030103040c08140418111f14040c010301050101011605023a00430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block38 (.nil))
      36 179 0x11ef0200050601e70100050601d70100052001cf021002072e0112071701181005030c010901021400053e0111b30200050601ab01000506019f01000506019b0100050601950100050601055f01118502120105120218041412061305250702010101120502000010fb1c00050601e90100050601c70100050601bf0100050601b70100052101b502150102011a19101108070e0a18160201100510b302030000108f02010000108902012400450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block39 (.nil))
      35 215 0x14ab02000506019d02010000149702010101011c0e05031005610e04470701180005360114850200050601e10100050601c30100050601bd0100050601b30100051e01ad021a030204110602182907111d0f050304100502000013a30201000013910217011609102a02020101161b0311010101021205138f3600051901f3020b0e141d181502110728020501020e0512f11400052901d50100050601c10100052301a50223030306011602181008090f182402090101120512a30203000012971e000506018f02010000128102010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block37 (.nil))
      18 2160 0x1000601e50119c6f7d3eb930faac7e5c0a50af9ea91d2bf12000c01d30103d3a3b0c69506000601cd010298aee9f6f306000601c7017fb898f09d05000501c2013bbcaddf8505001901bd010506cb010a01b8010506cb014501b3012a01001b01b301189d010c91024cd4e6fbc1b90aaf27e7098606fc89ae91cb058e97f795b702a9ade4db9901b2b5899d8f5dbaa3a7d12abdb2fadf19beb896b908bfbdb29307c5b8bc9507b6e9c29102c1e8948702bcf8c0db01c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd0496fba302c0fd956aff8769afdb5dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6fe733eb1ebf210aaf019a001901d7010c8e010300000007000601dc011a9adef8b5ed0fdcec9586db0b9ddfc5f2c10792f6fdf7b518000601c40103df9fecd0eb06000601be01029fc6a7ca8d06000601b8010182da91fee306000501b2013cffb387fb05006801ad01280ad103001a048201f3010bbf024ed09ce9a1c70ad128890986059ef9b1d7c902b0fcffa7e701b6fe9997f15fece2c3af2bc8dbaaa11a9283ccc708dbabeeed07de96daeb07cf97e8ef02ca87c8f902c587f8a501c684c5af5a8288a14281c1e51e80d88b1280b4ed09b789b364000502d501c999eb6dddf96c89a55ff8f31ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951efb200ad12a001a049001b9010300002e020e0a180e0818010115031701020b01060104140000000c04011b01018f16030315090d0e090301102f000a0fc6010602ba011aa9c3fef09b0fe5dbffa9dd0ba48aed9de70796fba2cd9305a1f3ffe39f03e1aea4b4cd24000602960102a0e8c985fb0600060290010183a3f2d495060005028a013da1e8dabd0500190285010503f8010a0280010503f8010601fb01c3f2e99504000703f80189f68b018bf6cb8f08000603f801b4ee875985d2db07000503f801a6e1e341a6a3873f8d81f92fadfcd92ed299852d89a5fb1e91cfad1dd79bc91cd7afb71cb597cf27003401bb01390ad703001a03dc01d7010904040c07100d020402040710020b010101040d14054efccbfcd0d10ad7288f098602b2a98bc4b101b7e5ba8fb760a2edd7a92be1a69c871aa0e3ddd108e0a19f9b07e2c5bacd07d3be8de902cbc1e8ef02c6bfafa301c6f4a5a95d000603c901a6e1e31e91cfad128ac99b09bcb2c50f000502a101cad3cd6e9bef6cc6a360af85208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31efb1f0ad72a001a03c901ab010300000b0a04263818020e09030a0504040e000016000803c701bd0200030006028b011ab8a985aac90feecbe9ccdf0baab694c98d079affc7a2f105a4eecdeef503e3bcdc98af24000601e70102a28aeac1e906000601e1010183edd3a9c706000501db013dc49eacff05001901d6010503c7010a01d1010503c7010601cc01c4e0f0c701bda785eb018ed9df99018cc599c513000501b8015ae7d3ed59b7d68956868ea542cc81e141cafaed14003801a801320add03001a03a301bc010b9f024fa8fb8fffdb0add2895098602b3d597e0fb01b8ccdb86fd60d8f8eba32bf9f18ded1aafc3eedb08e596cfc907e6f49aaf07d7e4b2e302ccfc88e502c7f6e6a101c7e485a34a000601fb01cc81e11ea2c6cf1294ddc909c1dbd70f000501fb01cc8daf6ed9e56d83a160e59720a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1f0add2a001a039d019e0104000010221814010304330508020101010e14000704f001169b020004000601e7011acc858df8b10ffab6a1fbb70bb2eff3d89507a0aff8959905a8e7b5febd03e6a5a6c88702b5bad2dcb302a3e39791d130000601b7010184cffef0df06000501b1013df290c5d705001901ac0107b2c39d9705000a01a70102bbc189dd05004601a2012a01001b01a201169a010b8f024fe48fa9e9930ae5289d098601b9d6b1d18561a187db9b2c9ad4faf51ac399b09308ebdde5b107ecdd9a8707ddc28edb02cef4b3ad02c9ebafc901c8f9859b01879bf1f142fdd7891eb990a712a2a3b109c8e7ef05dea38b02ce85876facad6dd4c961adaf20b9e51f85a913bca308eced06bee102f9cf01e2c971c335f91efb1e0ae50189001901cf010b8d01040000000af728af09861af8b4a1a7bb109585e0e4bd0bc5f1e9da8707acbce696b305b1d7a0a1bf03ecd0cdf3ad02b9bef7b29102a7c9fbc59b01bc8c94b7d70186ada0f0f562c3a997892ce4b5d0a71aefb9e3b108fabdf6bb07f9e9b9ad07eab4fdc902d3a3938f02ce91d4c301cbc8a5895cc3e2a742e9f7a71eebf68d129cf1ff0186000501e601b3fecb02bad89770e68f68f2dd20eff71f85a913dce10d8d8906c9cb02fec501e5c371c336d31efb260af72b001a01e601d10101000016021717020d1f0202011503180d060104011218000703980115ab02000b8128b909861b9187ac88dd10a3eae79eeb0bd0ba80ccf107b399a3a5a505b6cea2b4f903f093aaeefb02bbdde18cb702a9d8b3a8fd01bdb8a0d4a1639dbbe2ff2d8db2b8d11b8884d5970982d6f1dd08818cd8fb07f1ca90bf02d5d9c8a902d0c3b09501cd82c4ff5d98b6d143a789d11f88929b12adc8b97d000501c701b882cd02bad89771cda968f2dd218e811f85a913eee70983e9069ad50381a31f000601c701851efb250b8106001901c70115aa0102000001070081000b8f28c709861bb3c8bb90f310b8c589f0c50bdf9f87879f07bccdf8edab05bdc1d8d09703f58aad82b502beefa8a4b901bfa99895ef649bd5e6f12dc6e197bf1baabaa7d9098e93b7f3088ba4b8b507fbce91b102d98c92e702d3efb0bb01cf87a4f15e8ef9bf3f8d81f91fafd395119ae9a10981edff04bdd58302bad89772dde768f2dd21b88f1f85a9148889098fa7069ad503858d01d8dd71c337cb1efb240b8f0aa90a950983038101e701a5694d372321150f0b070503011314f7010101cb00230101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1321,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 249 0x1087023908081104011e1a0a0408010c0510851300051b01f902060d0704121a0414131919030a02090410050ff71600053101e70100050601e50100050601d70100050601cd0100053a01c50214040b1a0b131d0c0f09040503010e050fc31400051b01bd0205240c1817240108030109070205010110050fbb020300000fb51c00051e019f020d090417240d131d110709010605030112000557010f99020005060193010005060191020100000f830700050601f90100050601eb020100000ee302130219040b0d18150318040a0614080110050ee1020300000ed1021106012c181104060c0d1305090c02021005023600430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1321,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block42 (.nil))
      36 194 0x11ef0200050601e70100050601d70100051a01cf02074004180c210104070801070c0502000011b31500050601ab01000506019f0100051f019d02180130240701011a0111110707010e05119b0203000011951a000506010561011185020d191818040f03020b0a01021701090106050301140502000010fb1e00050601e90100050601c70100050601bf0100050601b70100052101b5020402040205133f0c1a4717321c080a03100510b302030000108f02010000108902012400450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1321,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block43 (.nil))
      35 216 0x14ab02000506019d020100001497020a0101010115031802464502011105020c0c0a0f140502000014852300050601e10100050601c30100050601bd0100050601b30100051e01ad0220180b0c130612062f03070107050102100502000013a302010000139302020b0e0c0c48170a0107010301030e05138f3200051e01f3020501030101010b0b0318018c0103040f1d1405120512f11900052501d50100050601c10100051f01a50206181818130301010425091402010e0512a30203000012971a000506018f02010000128102010900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block41 (.cons rankEight1155Head1301component_03Block40 (.nil)))
      26 216 0x18a30200050601f70201000016dd0201041a160202740c05030612040226040403120502000016c10208010f0404470a0b0616040a06050101100516bf02030000169f0210072d140a151703010809140b010e05169b0203000015d50201000015af021004062d15060908030404141114050202010101140515ab7400052f01fb0100050601ed0201000014e70211040101120401021816026e0702010e0a12060d01040601180514e32400051e01d9020503070f070218018605030212021c0e050501120514d70203000014c502012100310101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block46 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1301component_03Block21 hcut01) (.cons rankEight1155Head1301component_03Block20 (.cons rankEight1155Head1301component_03Block19 (.cons rankEight1155Head1301component_03Block33 (.cons rankEight1155Head1301component_03Block32 (.nil))))))
      24 292 0x16db021703110717012a0501120401011110070801120516d71900052301bf0201000016a502120e3a180d010c050403160202020c070101120516a30203000016832400050601bb0201030005019b010705021503070f0217015e0c0c141e02130412130008019701e3020e0805010a0e220a151f180208080601100514e11600057c01d50100050601cf0100057601c102020a0c1a041215041306180207100e050213000601012401940115ab027105010e211802121b1b02050e040e0515a9020300001595021101062d010211300718177318070e0515932e00052101f50201000014b502220d01181602180a0b0312100e090f01100514b10203000014930201000013e5020704010812171913052e011105040e0513e302033d00230101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,true⟩],1721,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2186 0x10700810feb02000db92aef098613edb4dd819d098397fbddd306cf91c9d5df038187fec9f101e784e5c5f77982c1b0e93781928ac72180d7d3910b809d9bdb09e298fa8d09d191928703a0ddd3af039b85dbad01fa84fee959000a01b301dc928f03000901b301b4dfeb03000601b301c6af79a9ab28b8b91effa718a1ef0e000701b301bbd902000b01b301b901001a01b301ea0100060bb001bb2af1098613f0aee1dda70984c3e6cda906d08fcb9f8d0381c1a299e301e7a794c2d57994c1cdcb3789a9bac52185cc89c30b81eed8c109e3d2f5f709d2c8c98503a19bd1fd039bc2edd701faaa97cb018781d7df55000501b601e1ba9d03000801b60105b5c6f104000501b6018adafd79bbb128bebb1effa718a5bd0d8d890699bb03bc9b18000b01b601bb01001a01b601e70101000001070081000dc52afb098613ff90f9a9d9098b9efcfbd706d585d38df30383dfd4a99d01e8d2ffb2ab79eec2ddb537b29eaabb219e9299bd0b8a8688bf09eaf4e18909d9dddbfb03a3d1cb83039df4c9a901f8acabff72b994bb3f80e4d723bd98c967001101dc018bc28368deb328dcc509000701dc018dcd02001101dc01c501001a01dc01d9010100000d023201042b012d020118010c000000301601010501220818130803060902021026000a11ce010dcd2b830986148af98c9a810990cea8baaf06d8fdd9b3ab0385c4e2e8e501e9dcbba5a37ab6c3d0bd37d2fbeab321b1e3f3850b90cbfbd709f0dcd0b109dfbbb7f303a5c9c5bb039fe992d14c000501b20172fce4b304001a01b20194bb68deb328f4cd08000701b201949502001101b201cd01001a01b201cf01000601b201d32b8909861493e79aae9f0994d1e989b106dbf7de8fb50386f0cdd8bb01eac3c89bbd7aecc4a6e337ebc1faad21c0c1969b0b95c0b28909f58ac3ef09e3e1dced03a783c1a503a1a0c9cf4b000601b201afc0ad03001901b2018cd2a568deb32986d309000701b201998b02001101b201d301001a01b201c701000601b201d92b8f0986149cd5a8c2bd0998d5a9d8b306def1e2ebbf03889cb8c89101ebaad591d77ba2c4fd893884888aa721cf9eb9b10b9ab4e8bb09f9b8b7ad09e88881e703a8bdbd8f03a2d880cd4b000501ac0173e29ca704001a01ac01908f68deb32998d908000701ac019e8102000f01ac01210dd903001a01ac01bf01000601ac01df2b950986099cd8eaa7b506e1ebe7c7c90389c8a3b7e701ec91e287f17bd8c5d3af389cce9aa121ddfbdcc70b9fa99eed09fde6aaeb09ecaea6e103a9f7b8f903a48fb7cb45000501ac017494f8a104001901ac018dcdf968deb329aadf09000701ac01a2f702001101ac01df01001a01ac01b7010006048701f12ba7098609a8e3ac94bb06ead9f5dbe7038dcbe486e901eec788eabf7cfac7d6a138e6a0ca8f228a93c6890bae86c2830a8af085a509f9a195cf03aea5acb703a8b5dcc545000601af01ad8c8f03001a01af0187b768deb329e0f108000701af01b1d902001101af01f101001a01af01a1010100000f9b02000df72bad098609ace6ece3bd06edd3fab7f1038ef7cef6bf01efae95e0d97db0c8acc738fee6da892298f0e99f0bb2faf8b50a8f9df8e309fdc7bac903afdfa8a103a9ed93c34f000501ac0175dfe88904001a01ac01c5a168deb329f2f708000701ac01b6cf02001101ac01f701001a01ac019a010005088f010dfb2bb1098609afbec2c2e906efcffdcacd038fea9696a301eff2f3da957dd4c8e68b398f95ba8522a2d9d6830bb69df2810a9291f0b70a80b6a8c503b0dba5bd03aae7b89746000601ac0181d08503001901ac018feebd68deb329fefb09000701ac01b9f302001101ac01fb01001a01ac019501000501ac010dfd2bb3098609b0eaadb2bf06f0cdff93fb0390a3b9e69501f095a2d6f37de6c982ed3997acea8322a7ce8cb50bb7efaee70a93cbeca10a81eddfc303b199a48b03aba4cac146000601a60192c48303001a01a601838b68deb32a84fd08000701a601bbc502000f01a601200dfd03001a01a6019301000506d2010e892bbf098606f6c288cc8f0392fb8fc5c101f1e3bcc3a77ed2caafb939c8b989f722c588d2e10bc1d89bcb0a9ca7d39d0a8abaa9b703b48d9bdf03ae93b8bd40000501a90176f7fbf704001901a90190fedf68deb32aa98909000701a901c5b102001101a9018901001901a9010f85010100000efb02000e932bc9098606fbb890baf5039599c1d4fb01f38fa7b2fd7faccbbfa339f1adf9ed22ddcee2db0bc9efcbc90aa3c9beaf0a91cfbcad03b6c394e503b0c5948f01bd82ae8577ccbfed3f80e456000604830197be02000e04830191e5e568deb32ac79309000701c401cdcb02001101c4019301001a01c401fa0102000004030612301303010118060d050c030202061218000703ee010eed02000e9f2bd509860781ac99f3890397f197b4a701f4ddc19fb1018098ccebef3aa2ba99e122fb89a9870bd3d8b8ad0aaca5a5ab0a9a9c86a103b9b78cb903b3b4828b01bd97cebd78b1f7e13f87efbf52000501a40199b5d703000d01a40192e1b968deb32aeb9f09000701a401d7b702000f01a4011f0e9f03001a01a401ec010200000ee502000ea72bdd09860399d6a5f3ef01f5e6fd92a90180e0cddef73ac397d9d9238edb82cf0bda9eabc50ab28d94d30a9ff9e29903bbaf86f103b5a8cbb301be81f0d578f5c7d93faba5c7510005019b01a38a9f03000d019b0193b3f168deb32b83a7090005019b01b10bddff0699bb070005019b01b3010006019b011e0ea703001a019b01e401020000000eb72bed098601f7f9f4f8990181f0cfc5873b84d2d9c923b5feb5df0be7aa91f50abddcf3a30aabb59a8903bf9efbe103b991de8301bfd6b58579fce7c93ff291d71cd1e7f911b6b3af09808eb1048bd7ff02ba9b990194d8e168deb32bb3b71effa712ccf30beb8f0699d102e8d501d8b971ad33c31ef51d0eb70aa70a950983038101e701a5694d372321150f0b07050301130ed30101019e003b0101000100
      (by decide) ⟨860, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block47 (.nil))
      28 2425 0x11a302000cc729fd09861ef38eb081a512c588d080e308b6d5b080ad069782f080a102e7c790808f01d7ddf080897180b4c99733aedddbb91ee8ebb6ef0aa2f992a5098fb0e7f308ffb9d3f9038590a2d102ffe8c6d301e9bcfb976a9089b95f000501cf01b0839303000901cf0186ee9503000601cf01afd171a4d525e1c71effa716d4910e000801cf01b501000601cf01e31ef5220cc706001a01cf01a2010200000201011d102e0105182b04020c1200070ab301119f02000cc929ff09861ef884b7f08b12c882d4dced08b8819af083069880f1c9cf02e880b3d08101d8809efce77192b4e5f933b6f58bb71eeddfeda10aa4cacf8b0990eae3dd0980f18af70385cea19f0380a5d8fd01e9e293f96aa0fdb75f000501b901b5d4bd03000901b90187d59b03000601b901c49f71b6db25e7c91effa716d7df0e000701b901b7fb02000501b9013eed1ef5220cc907001a01b9019e01000604b101cd2a8309861f81f0c7cdd712cdf6de958108bad8f0cfaf0699fcf4dcab02e8f2faefe501d8c4fcf6a371b6b59fbd33c7a3ebb31ef7c8da850aa7edc8d70993dedbb10983dff8f30386ca9ebb03819ffdd101eaacc5bd56000a01bc01c0f79103000901bc0189a3a703000501bc0181edbb71dae725f3cd1effa716defb0f000701bc01b98702000601bc01811ef5220ccd06001a01bc019701010000118d02000cd32a8909861f90d2df9a8912d6e4eca99f08bedcb19eb1069cf6f9b8b502ea9ee5dfbb01d9ac89ecbd71ecb5f5e333dfe9fbad1f86a5fd9b0aace1ff8909988cceef0988869ded0388849aa50382d7b4cf01eb9c8fe360000a01bc01d1eb8f03000901bc018bd8b903000601bc01aba57290f92685d31effa716e9e50e000701bc01bad902000601bc019f1ef5220cd306001a01bc01050d8c01118902000cd52a8b09861f95c8e788ef12d9def185a908c0889c8e87069df4fb81e302ead889afad01d9ceb8e99b71feb692c533e881abab1f8b9ab3cd0aaeb3bbef0999c6cad90989bdd4eb0388c298f3038394c6f901ebc1a8c55b000a01b901d7bcb903000901b9018cbfbf03000601b901bff372a2ff268bd51effa716edb30e000701b901bb9f02000601b901a91ef5220cd506001901b901118802000507b3010cdb2a9109861fa4aafed5a112e2ccff99c708c48bdcdd8906a0eeffdded02ec83f49f8301dab5c5dfb572b4b6e8eb3480c7bba51f99f7d6e30ab3a7f2a1099df4be97098de3f9e50389fc94dd0384cbfdf701ecb0f2eb57000a0d8001e8b0b703000901bc018ef4d103000501bc0182fddd72d991269ddb1effa716f89d0f000701bc01bcf102000601bc01c71ef5220cdb06001a01bc01fd01000507ad01ed02000ce52a9b09861fbcf9a5ff9f12f1af96e5f908cae6f38bb706a5e587ccd302eea2a6aebd01dbe1b0cf8b738eb7f8d534a9bcab9b1fb2bde6dd0abbbfa29f09a596a9a90994f98cdb038cb28de30386fdd9c901edeaeed55a000a01bc0184c78903000901bc0192f7ef03000501bc0183e4e373b3af26bbe51effa7178aa30f00070a8e01bfcf02000501bc013ff91ef5220ce507001a01bc01ec010005038801cb02000cf92aaf09861fee95f4d39b138ef3c5fedd08d89d9fe89306afd197aa9f02f2df8acdb101deb986aeb774c2ba98a934fba68b871fe3ca86d10acbee829b09b3d9ffcd09a3a3b2c703919dffef038be190ed01f0dee6a95a000a01cc01bcf4ad03000901cc019afeab03000601cc01b2ef74e7eb26f7f91effa717aeaf0acfa10699bb03ab9917000901cc01220cf903001a01cc01ca01020000360304141502010a2402040e05020e14000709f70110c102000cff2ab509861397e1d492fb08dca0e0b79506b2cb9c86a902f48af5bd8701dfa093a4d174f8baeecf3593ec9b811ff2a7a9e70ad0e2b8cd09b887f38b09a7c9d7c10392d7fbd9038d98c7eb01f1ceb0cf55000a01b601cde8ab03000901b6019db3bd03000501b60185f0d968deb32789ff1effa717b9990ad4970699bb03acdf18000a01b6010cff02001a01b601c0010005049e01bb02000d832ab90986139dd5ddcb8f08def8b696c106b4c79f998502f4fdbcdceb01dfe4f19e8d759cbba89335a49afafd1ffc9096cb0ad485b29909bafbeadf09aab8c5bd0393d3f8f5038e92ecbf01f298e29354000a01b30198fe9d03000901b30195edbb03000601b30199f568deb32796831effa717c0b50ad7bb0699bb03ade317000b01b3018301001a01b301ba010006049d01852abb098613a0cfe2a79908e0a4a1869706b5c5a0e2b302f5b6e0acdd01e087a09aeb75aebbc4f535acb2aafb208184ccfd0ad5d6eeff09bcb5e6c909abeffcbb039491f7c3038ecffee901f2bdfaf550000a049d019ec5db03000901b50196d38d03000501b50186aec368deb3279c851effa717c4830ad98d0699bb03aea518000b01b5018501001a01b501b701010000109302000d9d2ad3098613c4889af89108f0b2a3c29f06c1adb3d2db02fae68bebb501e3a3d3f3d37786be9e8d368ecaeae320bbf9d9d50ae9a8c8c709cdedb4c109bd8990a30399f9e6eb0394addae101f5fca48d6fe784e35e000501b50191e0cb03000901b501a096e503000601b501a5eb68deb327e49d1effa717efab0aece50699bb03b4bd17000b01b5019d01001a01b5019201020000108d02000da12ad7098613c9fca4b0a508f389f9a1cb06c3a9b6e5b702fbd8d38b9901e3e8b1ed8f77aabed7d1369ef9cadf20c5e2c6b90aeccbc29309d0e1ac9509bff7fe9f039af5e4870395a7ffb501f6c6d5d17088ec5d000602e9019cb0e703000901b301a1e28903000601b301cf8768deb327f0a11effa717f6c70af010000501b301b5c102000b01b301a101001a01b3018c01000502e9010da32ad9098613ccf6a98caf08f4b5e491a106c4a7b8aee502fc91f6db8b01e48ae0e9ed77bcbef4b336a790fadd20cad6fceb0aee9cfef909d29ba7ff09c1afb59d039bb3e2d50395e591df01f6ebeeb351000901b60124f1f5fd04000901b601abf2a903000501b60188e3d577e2e927f6a31effa717fa950f000701b601b68302000b01b601a301001901b6011089010100000ffb02000dad2ae3098613dbd8c0d8e108fb90fabfcf06c99dc09dcb02feb0a8eac501e5b6cbd9c37896c0849d36d085ead320e39d8ce50af6b4aef709d9bd939109c8c4c893039de9dbdb039896edb101f8a5ea9d018781d7df3f80e4d723bca1bb1197beaf09808eb105aff5c702ba9b990189cadb78bd872894ad1effa7188c9b0d8d890699bb03b8cd01d8b371ad33c31ef5210dad0aa70a950983038101e701a5694d372321150f0b07050301130ffa010201ba00370101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block48 (.nil))
      31 2271 0x390c020116021502012d0101011203032b0203011415000b01cf01e7299d09861d86ebb6bb8511b7a6edbd8307f69da6908d05e7e2a4bf8102d289e285af01caeca19ce96aa0a9e4b730a5fbdc991cfd97848f09d4b2ac8508c9d2b09308bad584d902edf0e5b102e8f1d6f301dbc3d6b763e4ca995a000501cf01a1c3b303000901cf01e09bf502ba9b9979d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d951f000601cf01831ef5220be706001a01cf01f501000507b401020218161a0f04042704021c010e0e000a10c2010bf329a909861da4afe5d3e911c98389e5bf07fea4a7ae9105edd6adf79502d4e1b7e4db01ccbabb899d6b8cab918330d787fc8d1d9ad1cabb09de9b98e908d2ae978f08c3a1cecd02f0e4dd8502ebe0c4ef01dda2eb8364ca828d5b000501ba01c3abaf03000901ba01e5869902ba9b997ace856baed923e4f31effa715bcc509e1ab0699bb03a0b91f000601ba01bf1ef5220bf306001a01ba01d70101000012c502000bfb29b109861db888858f8111d4eb9cd5e70883d3d2ece905f1ceb49ccd02d6c6c6a4a301cdc3f6fc956bd4ac848b30f7e5bc851daea3a48309e4e18c8108d89686b708c8ffaac502f2dcd7bd02edd58e9701deb7ce8b658dd28564000501ba01d9f0d703000901ba01e8a2b102ba9b997ba0bd6bf6f123fcfb1effa715cafd09e7f30699bb03a2d11f000501ba013be71ef5220bfb07001a01ba01c401000501ba01a902000c8729bd09861dd5ccb4a7e511e6c7b8fea3088bdad48aed05f7c2bdd4e102d99e9c83cf01cf9290e8c96cc0adb0d731a8f1dbf91dcbddeaaf09eec9f8e508e0f1edb308d1cbf4b902f5d0cf9102f0c3fc9301e096e2d765f389f93f80e4d721fbd8d366000901ba01ed8cd503000501ba019c916ce39524a1871effa715e0d109f1df0699bb03a5f517000601ba01a31ef5220c8706001a01ba01a801020000129b02000c8d29c309861de4aecbf49711efb5c792c1088fde94d9ef05fabcc2b0eb02daca86f3a501cff99ddee36cf6ae86fd31c1b7ebf31ddabb8dc509f3beaf9708e59fe0f108d5f299b302f78acafb02f1fbb39101e186acfd66a5e5f364000501b7018cccd103000901b701efc1e702ba9b997cd9fb6d99a724b38d1effa715ebbb09f6d50699bb03a7c71f000601b701c11ef5220c8d06001a01b7019a01020000000c9129c709861dee9adbd1e311f5a9d0cad50892b5eab99b05fcb8c5c3c702dbbcce938901d0bdfbd89f6d9aaec0c131d1e6cbef1de4a3faa909f6e1a8e308e893d8c508d8e187af02f886c89702f2f5d7e501e1d0dec166c7cdef61000501d60197efa503000901d601f18ff303000501d60183976dbdb324bf911effa715f2d709f9f90699bb03a8d317000601d601d51ef5220c9106001a01d6019101010000140901051317011008150101012d010110080101141a0007098801128502000c9729cd09861dfcfcf39e9511fe97dedef30896b9ab889d05ffb2ca9fd102dce8b982df01d1a588ceb96dd0af96e731eaacdbe91df3819dbf09fbd5df9508ecc1cc8308dd87aca902f9c0c48102f4ad8ee301e2c0a8e766faa9e95f000501ba01a8e3a303000901ba01f3c58502ba9b997dc1816df3c524d1971effa715fdc109feef0699bb03aaa51f000501ba013cf31ef5220c9707001901ba01128402000501ba01f302000c9f29d509861e90d592d9ad1289fff1cf9b089be8d6c6f50683aad0c58902decdc7c2a701d2aec4c1b16e98b089ef328b8a9be11e86d2f7870a829bd2ad08f2a9bbab08e2e588a102fbb8beb902f6a1d88b01e3d58bef67bdf9e15e000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90a85b70699bb03acbd17000601ba019b1ef5220c9f06001a01ba01f20102000011eb02000ca329d909861e9ac1a2b6f9128ff3fb87af089ec0aca6a10685a6d3d7e502dfc08ee28b01d2f3a2baed6ebcb0c3b3329bb8fbdd1e90bbe3eb0a85becbf908f59db2ff08e5d3f69d02fcb4bbd502f79bfcdf01e49fbdb367dfe1dd64000501bb01cacb9f03000901bb01f8afa902ba9b997ebcd56edfe924f5a31effa716939516000701bb01adc902000601bb01af1ef5220ca306001a01bb01ea0102000001070081000cab29e109861eae99c1f291129bdc8df7d708a3efd7e4f906899ed9fd9d02e1a59da1d301d3fcdeade56f84b1b6bb32bc96bbd51ea48dbdb30a8c84bf9108fb85a2a708ebb1d29502feacb68d02f990c68701e5b4a0bb68a3b1d565000501b701e190c703000901b701fbcbc103000501b7018f8d6fa881258dab1effa716a1cd0e000701b701afe102000601b701d71ef5220cab06001a01b701d901000601b701af29e509861eb885d1cfdd12a1d097afeb08a6c7adc4a5068b9add8ff902e297e4c1b701d4c1bca7a16fa8b1efff32ccc59bd11eadf6aa970a8fa7b8dd08fdf999fb08eea0c09102ffa8b3a902fa8aeadb01e5fed1ff68c599d13f80e4d722ecb39b62000801b70104fd99cd02ba9b997fb8a96fcc8d2599af1effa716a8e917000701b801b0ed02000501b8013deb1ef5220caf07001a01b801d101000503a2010cbd29f309861edac088d7a712b6a6b8b4b108affa99d1ff06928ce891bb02e5a8ddf0d501d6b28590b370a6b3b9ad3385e8ebc31ed0a5a6f50a9ae1e2a709888efce108f8a4c1830382daa9cb02fdb6eb8101e882ffad69bbc5c35b000501ea0193ecc103000901ea0182eaf703000601ea01c8cb70cab725c3bd1effa716c28b0e000701ea01b4d702000601ea01b11ef5220cbd06001a01ea01b501010000110105100108161004060f04053d040403160005160102010103010f0915151408020612181305011213000a01bf010cc129f709861ee4ac98b4f312bc9ac1ecc508b2d1efb1ab069488eba49702e69ba590b901d6f6e389ef70cab3f2f1339697cbbf1eda8e93d90a9e84dbf3098b82f4b508fb93aeff0383d6a6e702feb18fd501e8cdb0f169ddadbf3f80e4d7239f8f951197beaf09808eb10584b98302ba9b990180f1e770eec325cfc11effa716c9a70d8d890699bb03b5e301d8b371ad3ec51ef5220cc10aa70a950983038101e701a5694d372321150f0b070503011311ad010101b500350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block49 (.nil))
      28 2686 0x1070081000b9328c909861bb88cec8dc910bba1a7a1df0be197e5988d07bdec9dbdf105beb5e2b5f503f5dda1ddaf02bfa489e9fb01bfc8eca5fd64aca0aca32dcea5fced1baefd97db098fd4b2c9088ccfdfaf07febcffad02d9c59fe502d4e9d58f01cfa9c6a35e9ec2ed6c000501c601b4ebcf03000901c601beb3f902ba9b9972f0e568deb321c4931effa7148fa50992cb19000501c6019901000601c601df1ef5240b9306001a01c601f101000509c701eb02000b9528cb09861bbd82f3fcaf10be9babfde90be3a5e8c7cb07bf9888adc705bfb3e3ffa303f6b7a2ed9902bfddadb9ed01bfeb9ba2db64bea0c9852dd6bdaceb1bb3f1ce8d0991a5efaf088e89db9907fff4b6ab02da839eb302d5a6e7b901cfcedf855eafb6eb6a000501c301babcf903000901c301bf9aff03000501c30185b368deb321ca951effa71492f309949d0699bb0386df17000601c301e91ef5240b9506001a01c301ea01000611a3019928cf09861bc6ef83d9fb10c48fb5b5fd0be7c1efa6c707c1efde8cf305c1afe791ff03f7eba58ced02c0cff4d9d101c0aff99c9764e2a182c92de6ec8ce71bbddabaf10994c8e8fb0890fdd2ed0882e3a4a702daff9bcf02d6a18c8d01d09990c95ed19ee766000501da01c5dfcd03000901da01c0e98b03000501da01aecf68deb321d6991effa7149a8f0997c10699bb0387eb17000501da0137fd1ef5240b9907001a01da01dd010100004f052c010102130f0c05130311000803ae0114c902000b9f28d509861bd5d19ba6ad10ccfdc3ca9b0bedebf9b58107c5f39edbf505c4a9ebee8903f9f9a8bcab02c1fbdfc9a701c1978692b16598a1d8ef2dffb29ce11bccb7de870999bd9fad0895abc6ab088789c9a102dcb997b902d7d8c38b01d188daef5f83fae16b000501c401d6d3cb03000901c401c39e9d02ba9b9973ecb968deb321e89f1effa714a4f9099cb70699bb0389bd1f000601c4019b1ef5240b9f06001a01c401c8010200000107008114af02000ba728dd09861be9a9bae1c510d8e5d6bac30bf6a486f2f907cba2ca9acd05c8a1f293c102c3e0ee88ef01c2a0c285a965e0a2cbf72ea08fdcd91be089b7cf09a08392c5089b93b5d3088ce7a59902deb191f102d9cd8cb301d29dbdf75fc7cad96e000501e301ed98f303000901e301c6bab503000501e301bef168deb32280a71effa714b3b109a2ff0699bb038bd517000601e301c31ef5230ba706001a01e301ae01020000040306121e111f0414180d0c0c00000008180e0f24070f210c0b010121000c06a201ab28e109861bf395cabf9110ded9dff2d70bfac08dd1f507cdfa9ff9f905ca9df5a69d02c4d3b5a8d301c2e59ffee56684a385bb2eb0bebcd51be9f2a4b309a3a68c91089e87ada7088fd6939502dfad8f8d02dac7b18701d2e7efbb5fe9b2d560000501bd01f8bbc703000a01bd0188c102000501bd01e88d68deb3228cab1effa714bacd09a6a30699bb038ce117000601bd01d71ef5230bab06001a01bd01a101000606a201ad28e309861bf88bd2adf710e1d3e4cee10bfcce9181b307cfa68ae9cf05cb9bf6efcb02c58cd8f8c501c387cefbc36696a3a29d2eb8d5ecd31beee6dae509a4f7c8f7089fc1a99108918dca9302dfeb8ddb02db84c3b101d38d889d5ffaa6d33f80e4d71ffe8cf168000901c001c8efc702ba9b9974fcdb68deb32292ad1effa714be9b09a7f50699bb038da71f000601c001e11ef5230bad06001a01c0019b01010000148902000bb328e909861c86ede9faa910eac1f2e2ff0c82f89b8fed07d3a9cbb8d105ce95fbcbd502c6b8c3e89b01c3eedbf1dd66cca3f8c32ed19bfccd1bfdc3fdfb09a9ebffa908a3ef9ccf0895b3ef8d02e1a589c502dcbbfaaf01d3fcd2c360ad82cd6a000501c0018f80ef03000901c001cba4d902ba9b9975bac568deb322a4b31effa714c98509aceb0699bb038ef91f000501c00138ff1ef5230bb307001901c001148802000506a201e502000bbf28f509861ca4b299938d10fc9e8f8bbb0c8fccaface107dbb0ccd6d505d48a8583e902c99099c7c701c5bcf5de9167b8a5a58f2f82a89cc11c9afec4a709b3d4ec8d08accb83cb089e80b98102e499819902dfaae8ab01d5dbe78f6192bac164000501e501b0e8eb03000901e501d08efd02ba9b9976b69968deb322c8bf1effa714ded909b6d70699bb03929d1f000601e501bb1ef5230bbf06001a01e501e4010200002001021f112c03011008011b0f070e00000020011b16082202061503240d0c24000a08fb010bc928ff09861cbd80c0bd8b118b80a6d7ed0c9a92c09a9707e28be3858305d9808cf2cf02cbaecbd78101c6e8e0cde76892a6b4f92fab9d8cb71cb3c4d4a109bbec9c8b08b3eceedd08a595cbf702e6cefa9f02e1dcc3fd01d795e2f961e6feb761000501bd01ccffbd03000a01bd01929b02000501bd019d9f68deb322e6c91effa714f0df09bef10699bb0394fb17000601bd01ed1ef5230bc906001a01bd01c701000605fa01cb298109861cc1f6c8abf1118dfaabb3f70c9ca0c3c9d507e3b7cdf4d905d9fe8ebbfd02cbe7efa6f301c78b8fcac568a4a6d1db2fb3b4bcb51cb8b98ad309bdbdd8f108b5a6eac708a6cd82f502e78cf8ed02e299d6a701d7bafbdb61f7f2b560000501c001d2d0e703000901c001d4f9a103000501c001b1ed68deb322eccb1effa714f4ad09c0c30699bb0395c117000501c00139f71ef5230bcb07001a01c001c10101000013b702000bcf298509861ccbe2d889bd1193eeb4ec8b0ca0bccaa8d107e68fa3d48505dbfa91ced902ccdab6c6d701c7cfedc48168c8a78b9f2fc3e39cb11cc2a1f7b709c0e0d2bd08b89ae29b08a9bbf0f102e888f68902e393fafb01d885ad9f6299dab16a000501c001ddf3bb03000901c001d6c7ad03000501c001db8968e9ed22f8cf1effa714fbc909c3e70699bb0396cd17000601c0018b1ef5230bcf06001a01c001b60102000013b102000bd1298709861cd0d8dff8a31196e8b9c8950ca2cacdd88f07e7bb8ec3db05dcf893988702cd93da96c901c7f29cc0df68daa7a8812fcbfaccaf1cc796ade909c2b28fa308b9d4de8508aaf3a7ef02e8c6f4d702e3d18da501d8aac68162aaceaf6a000501bd01e3c4e503000901bd01d7aeb302ba9b9977efd768fbf322fed11effa714ff9709c5b90699bb0397931f000601bd01951ef5230bd106001a01bd01b001020000000bd5298b09861cdac4efd5ef119cdcc380a90ca6e6d4b78b07ea92e4a38705def496aae302ce86a1b6ad01c8b6faba9b68fea7e1c52fdca9acab1cd0ff9acd09c5d588ef08bcc8d5d908ade295eb02e9c2f1f302e4cbb1f901d8f4f7c562ccb6ab67000501bd01eee7b903000901bd01d8fcbf03000501bd0198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601bd01a91ef5230bd506001a01bd01a501000501bd010bdb299109861ce9a787a2a111a5cad194c70cad90dec5c507ee96a4f28905e1ee9b86ed02cfb28ca68301c99e87b0b569b4a8b7eb2ff4efbca51cdfdcbde309cac9bfa108c0f6c99708b288bae502eafceddd02e682e8f701d9e4c1eb62ff92a53f80e4d720ffdbb71197beaf09808eb104dbb1d102ba9b9978d6dd69d691239cdb1effa715919d09cdd30699bb0399f101d8b371ad3ac71ef5230bdb0aa70a950983038101e701a5694d372321150f0b07050301131395010101ba00350101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0x108b0200050601fd0100052101ed021d050101180a0e1c130118180412010210050feb1600051f01e90100053701dd021911071404101d1b1503120501010e050fdb020300000fd102181c0f0528040102010409050401010110050200000fc93200050601c10100050601bb0100050601a301000506019d010005060197010005060195020100000f870700050601fd0100052101ef020828040f0d2a0101240c03010c03020410050eed020300000ee7020100000ed502012400430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block51 (.nil))
      36 197 0x11f50200050601ed0100051d01dd0213193a0d04022904030114050c0511db1200054701d50100050601b90100052401b102210201181810080e0307110715010101020b04060101160502000011a51f00051d01a1021c12021821080601122114020c05119f02030000119b18000506018f01000506018b0201000011810700050601ef0100050601cd0100051f01c302320f0405290202033003100103020e0510c10203000010bd1a00050601b901000506019502010000108f02010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block52 (.nil))
      35 234 0x14b3023e2217010412100404010111071714020301120514b10203000014a5021714051701290601160108130b0602043000052a01149f02010000148d0800050601e70100051e01cb0203040314030108286e0405011825010b100502000013c51900050601b90100050601b50100050601a90201000013990700053e01f90223170218041409080712061107020a0b0101120512f71800051b01db0216043216190118120501020c03010601100512d90203000012c71c00050601ab01000506019d01000506019502010000128702300f0202011401031c0216010c05128502031a00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block50 (.nil))
      21 2303 0x18cb020004000601db0119b39bcb9dab0f9eddad91cd0af1b0b2c3b712000c01c90103d0bae696bd06000601c3010296d6bda78b06000601bd017ed5eda98505000501b8013b8ebbc6ad05006801b301280aa903001a038e01ca010cab024c99d2e1d8810aa927df098606f6d8fd9fa3058a9f8f85ef02a7c8a9dfe101b1abb2d3875cf294b7d92a9ccf8dd719aae2d58108b8f69cab07bfcfbcbd07b2c39d9702bfefe9bf02bbc189dd01bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf68f2dd5d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6fe733cd1ebf210aa90199001a038e01a5010400000006000601e00119c1fde2e9dd0fa7cbbba5eb0af7dabcd1f112000c01ce0103d2c8e9c5fb06000601c8010297f8bfa9fd06000601c2017f9fbfd8f305000501bd013bb0eac38b05001901b801050392014f01b3012901001b01b30118a9010c97024cc5f9a8bd970aaf27e5098606fadcbdeea5058d9993e1f902a8f494cfb701b292bfc9a15da8958dff2ab5959dd119b9bff89708bdead2dd07c3fdaffb07b6e9c29102c1a9e5a902bcf8c0db01c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c3049693cd02c0befb6aeaa969afdb5dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6fe733eb1ebf210aaf019a00190289010c940103000016fd02000a0006028b011a95d4e8c5a30fd9e68bc3950b9bc8f5f98f0791c5d6d8db18000601f30103dec2fcd38506000601ed01029f8ecae58306000601e7010182c0e7e88d06000501e1013cf3ca85f505001901dc010503b7010a01d7010509ff010501d20101c384e1e305000609ff018d9ed893018ba7fcd9090005039e0159f0cfaf58d3cfad55f5b7eb41f4dcab4181cba114003801ad01320ad103001a038e01fc010bbf024ec0feb9cfe90ad128870986059df7aec18702b0c1f29dc901b6dade91df5fda98f7812bc0a2cdaf1a8cfb94e908d9d3dca307dcd6e98507cf97e8ef02c9c7cdd702c587f8a501c5de958159f0cfaf41f4dcab1dfaefe511fcf6a309b59fbd64000501e101c8da856dc8d76c89a55ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef5200ad12a001a038901be0104000001070081000a000601e2011aa4b78091d50fe2d499d7b30ba1f38087c90795c997a7dd05a0f1b39d9103e0d18082c324000601be0102a0b0cce7f506000601b80101838aba97fb06000501b2013d95f982d305001901ad010506c8015001a801290ad703001a039901e1010bb3024eeda580b4ff0ad7288d098602b1eddd8d9f01b7c1eb87f9609099cda72bd8e8dda91a9bd8b7ff08dec892d507e184dcc307d3be8de902cb81c9c102c6bfafa301c6cddfa74a000601f10199f58d1e8be3e3128788d509bac7cb0f000501f101ca93c36e86c16cc6a360af85208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad72a001a039901b001030000201c1611090e090118160f08031200090a840116c7020004000601dd011ab39997de870febc2a7ebd10ba89d8a96830799ccd7f6df05a3ebb7f99b03e2df83b28124000601b90102a1d2ceeae706000601b3010183d48cc7e906000501ad013db8a7ffb105006901a801280add03001a03bf01c6010ba7024f99cbc79a950add2893098602b399c7fcf501b8a8f7fe9360c69aa3cd2bf1aeeda31aaab5db9508e3bcc98707e5b2d08107d7e4b2e302ccbbc5ab02c7f6e6a101c7bda9cd4a000506ee0142bf8def1e9cd7e112919b8709bfefd905dd94e502cbcd816ec4ab6d83a160e59720a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51f0add3f001a03b501a301040000120402090f2e17032c0301020b091300060587010c17033f08010315151901020c0d000a04f7010601f2011ac6f1b7999f0ff7aabadbf90bb0d597d3fb079efc83b5b705a7e3be9ed303e5c787f1a902b4fed6bcbd02a3aad1c3ff30000601c2010184b6a587d106000501bc013de691a5d905001901b70107b18be69905000a01b20102bb83f7b305000501ad0101c5f3cfdf01bd82ae85018fa8adcf0f003d019e012c01001b019e0116a3010b93024fd4d4a5cbdd0ae5289b098601b9b2b3f18b618e9b96d52c928cad9b1abe87b4dd08ea82bc9f07eb9abfa907ddc28edb02ceb3bfe302c9ebafc901c8d28cd55b99d79b42f0d9c71eb39d89129ede9f55000501d201abf1ef02ba9b996f96e368deb320b9e51effa713bca308eced06bee102f9cf01e2c971ad35f91ef51d0ae52b001901d2010b910103000015db02000af728ad09861af397fdfeb51091f4e598d30bc3d3b5ffa907ab86c5a2bd05b0d1ccb2f103ebf191ffe302b982978bbf02a790d7ccd501bbe7dad3d90186939c979b62b09d99c72cdbdedd891aea9f9e9f08f8dfdfb507f8a499e307eab4fdc902d2e1b3a102ce91d4c301cba0ebc75cb1eb8942e9f7a71ee5f983129cf1ff0189000501e401b391a502ba9b9970d0a168deb320eff71effa713dce10d8d8906c9cb02fec501e5c371ad36d31ef5260af72b001a01e401da0102000001030e222c170302170102090a0102011016000a03ad010b8128b709861b8be6a5a8b310a0d6fce5850bce99c6ecdf07b1e1dbd0eb05b5c7d4a1d703efb397cef502bba0c99af902a99edafc9301bd93c5c3af638a9ea9b12d84d3ccff1b82e5ae990980f78fb307ffc684f507f1ca90bf02d597aca702d0c3b09501ccdae7b1018781d7df43a789d11f828fd512adc8b97a000501dc01b794c302ba9b9971b7a768deb3218e811effa713eee70983e90699bb0381a31f000601dc01851ef5250b8106001a01dc01b301010000020202151c6c1a101e0c021105010e14000701cb01158102000b8f28c509861baea0dcaffd10b5ad9de9cb0bdcfbdeb99107bb94c7dec505bcb9dfa39903f4a99fbddb02beb1c2ca9701bf848eacc164889ff2df2dbdf79cf11ba594aaf7098cb1b8fd0889dbe7db07fbce91b102d8c9a2c902d3efb0bb01cedf94df5dfcdaf13f80e4d71fa9c8fb1197beaf09808eb104bce5ed02ba9b9972c7c968deb321b88f1effa7148889098fa70699bb03858d01d8b371ad37cb1ef5240b8f0aa70a950983038101e701a5694d372321150f0b07050301131580010201c400230101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1319,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0x108b0200050601fd0100052501ed021405070412021829010401191811020102011400052501eb0100052501e90100053901dd02180412021701042504010101180c0c0a0607010114050fdb020300000fd1020e142d060d20010309020d010c050200000fc93400050601c10100050601bb0100050601a301000506019d010005060197010005060195020100000f870700050601fd0100051d01ef020b030e10045f011b080703040c050eed020300000ee7020100000ed502012000430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1319,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block55 (.nil))
      36 201 0x11f50200050601ed0100052301dd0204041b060d05185819030301121c12030501120511db1800054501d50100050601b90100052001b102042832150301011107180202050305040301120502000011a51b00051f01a1020c08181e0a0a04160e0c1b0f06010e05119f02030000119b1a000506018f01000506018b0201000011810700050601ef0100050601cd0100051f01c302030b3d0d0401062e050e010401020e0510c10203000010bd1a00050601b901000506019502010000108f02010900450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1319,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block56 (.nil))
      35 228 0x14b30202020102240a020a0a045813070531120601120514b10203000014a502120513021b0112110604020118180207040407011405020000149f02010000148d4100050601e70100051e01cb0211011e11061816180311060a0a020103100502000013c51900050601b90100050601b50100050601a90201000013990700053401f9020c0c06202d0201320f080a0512f71000051901db020202121d02740e050930020f01070e0512d90203000012c71a00050601ab01000506019d01000506019502010000128702041018081e022432140101010c05128502031a00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block54 (.cons rankEight1155Head1301component_03Block53 (.nil)))
      27 226 0x18d10201000018af0201000017810201000016e7022e160417011217070e0a1503040a04040201120516e52b00051b01cb020f060101140402152918081a0d040404100516c70203000016a9020e0403011802090e131e15011c0b05040102120502000015df0201000015b7020e043203270306270c0a050202020101100515b50203000015850215030e0a1647110d0d0501030c0515816800051b01f702210118020e0a181203030e1f01100a01100514f50203000014ef1c00050601e10201000014cd020e0a16101220011f180d020206020e0514c902031c00330101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block58 (.cons rankEight1155Head1301component_03Block57 (.nil)))
      27 232 0x18d10201000018af0201000017830201000016e7021e021501131d13050101121125010e0516e52700051d01cb020904011e1101181106011701210702050101120516c70203000016a902080501121e2207060b0e12080708010202010101140502000015df0201000015b7020702042a3611011d0102080704040e0515b50203000015850218012e01170211010302121c060d01010601120515817000051b01f70218051417111901040119150201110107100514f50203000014ef1c00050601e10201000014cd0208031802180a2611040219090a020103100514c902031e00330101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1761,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1621 0xfbd02000df12b9b0986099df6aaf19f06e2dfa7fddb0389fce3d0b501ecb1a296d37be985db8d38a48e9de321e2bbded50ba0e99fc709ff90e5c109f9a195cf03aab0a1eb03a8b5dcc54a000601d401a4b7e303001901d4018de0eb67e4b729e0f109000701d401b1d902001101d401f101001a01d401bc01020000070d041020181701012d0f0d0c000000071603031514047107300e0703010e24000a04d1010df72ba1098609a1f59397f906e5d5f4bc9d038ba786b2d301ed97b784e57c9ec7bfbb38bcb7e2d521f187eeb30ba5d7fa910a83b9cfa709fdc7bac903abe8c58d03a9ed93c346000601af01d6d8d503001a01af019e8d67e4b729f2f708000701af01b6cf02001101af01f701001a01af01b501000504d101b102000dfb2ba5098609a4c9d8dcb506e7cfd290c9038c98c89ee701eddbc4f8f17cc29e82af38ccd3bba121fae5a3c70ba8f78bed0a86aa95eb0a80b6a8c503ace3b1f903aae7b89749000501ac0174f899a104001a01ac01c6f967e4b729fefb08000701ac01b9f302001101ac01fb01001a01ac01b001000505f4010dfd2ba7098609a5f3fbbed306e8ccc0fadf038cd1a994f101edfdcbf2f77cd489a3e938d4e1a7c721ffd3fe910baac6d4db0a87e2b98d0a81eddfc303ada0e8af03aba4cac146000601f60188f9c703001901f6018edbaf67e4b72a84fd09000701f601bbc502001001f6010dfd02001a01f601ad01000505ee010301020300051a0101240501040506000609010405301c010301050103010202012a362e0201280000000e02022f0206121006012b010401050e02020101142c000b089601892bb3098609adf1cc8c8706eeb9d9f7e3038fa5eed9ad01efc9f5cf9b7dbf8cecc53985b4b1ab229cec9dcd0bb4a489ef0a90b48cd90a8abaa9b703b091aef303ae93b8bd45000501a90175edbbab04001901a9018fd5f367e4b72aa98909000701a901c5b102000f01a901200e8903001a01a9019f010100000f9502000e932bbd098606f3aa848ad10391c1d3a7df01f0f498b1b97e98a593e739adf9cee922b595e2bf0bbcb1f6950a97cdbd833a000601a901b2c4bf8104000701a901a69fa176c19ce93eb7b50a000603f70183bd02000e03f70190bc8167e4b72ac79309000701a901cdcb02001101a9019301001a01a90194010200000f8702000e9f2bc9098606f9979d87d503949698ec9b01f2c0c28ddd7f83a8dcc339deccd8cd22d2ae81fb0bc68faba90aa09f90cf3a000601a601b5b585c504000601a601bbbba6f977a5decd3ebeb7d30c000501a60185b28b03000d01a60191b6c567e4b72aeb9f1edb9b12b6dd0bd7b706929f15000501a601b701000801a6019f01001901a6010f8602000602ce01a72bd1098606fd8ad8b0ad0395f99cc4c301f3c8ddf5f57fcad5e2ab39ff8489e522e5e8eca30bcccdcee10aa6809dd730000601a801b7aadf9d04000601a801bca4cdb177e8dfe53ee1c4bb0c000501a8018efbb303000d01a80192889d67e4b72b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000601a8011f0ea703001a01a801fd01010000010700810eed02000eb72be109860399bfa3f59301f5d995c6a50180d9afedfb3abff2ec95238cdec0f30bd9ca95d10ab1c2b7e7390006019b01bb9692cd040006019b01bdf79aa178eee2953fa7de8b0c0005019b01a28e8303000d019b0193abcd67e4b72bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b0006019b011e0eb703001a019b01ec01020000000ec52bef098601f7c7c69ccf0181d69ed8913af8d3e29f23aee5baf90be4f793d30abbccaed52c000601c401bec48fc704000701c401afbdc379e4849f3fe594c10b000501c401b2eea903000e01c401bac767e4b72bddc51edb9b12def90bf6cd069fd314000501c4018b01000601c4011d0ec503001a01c401dd01010000030201030103011001a80201062a180502100000001003041f0c061803100301310c0b0101102b000a01b0010ecb2bf5098601828be0bcbf3b90fda79123bdb1cad70be9e5ee9d0abff598bb07a8bf9ca503bffcb2e902b89589b701bffebaad7a96a5913fffbe8f1cb0bb8511ba85a708f5d0dd0486f69302b7ada50194f7e967e4b72befcb1edb9b12e6d70bfbc306a29d02e5b101dae570a933871ed11c0ecb0a9b0a950983038101e701a5694d372321150f0b07050301130ed7010100000ed3021304090e05080502210907010c050201a6002f0101000100
      (by decide) ⟨880, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block60 (.nil))
      26 1875 0x10d702000d852aaf09861fe6aae3fa93138a99d5c9a508d68bd5b8cb06ae88c798b702f283f1e89901de82aad88f74a5e5ccd134eea2c5df1fdbe1c3b90ac9a0c19309b1b1f59509abeffcbb0390bba787038ecffee901f0a3cad10185e4ba5f000502ea01249ec503000902ea010596d38d04000501b50185928767e4b7279c851edb9b17c4830ad98d06929f03aea518000901b501220d8503001a01b501d601000501b501b102000d9d2ac7098613ada8ebb7bd08e686f6d3b306b9e2f992bf02f7acfcf19101e19afe90d775fbecde8935cfc8d9a720969282b10adcdbabbb09c2d59cad09bd8990a303969cb48f0394addae101f2ced0876ee4eba758000501b501e8eaef03001201b501878f67e4b727e49d08000701b501ece506929f03b4bd08000b01b5019d01001a01b501b00102000010ab02000da12acb098613b39684b4c108e8dbbc97ef06bbdcd6e6eb02f89ebedda501e1df8c84e3769fc3a0fd35dfe4b1f3209fefb7c50adffabd9709c5c5e2f109bff7fe9f039797a0fb0395a7ffb501f397ffd36f86abf35e000501de01f3aedb03001201de01affb67e4b727f0a108000701de01f08906929f03b5c108000b01de01a101001a01de01aa010200000405101f15041502010e1d09080d0e00000010012e0301180e0802060a200c0902021028000b07bb01a32acd098613b68cd0f38308ea85defa8d06bcd9c5d18102f8d79fd3af01e28192fee976b1aec2b735e7f29e9920a4de928f0ae1ca868509c6fe869309c1afb59d0397d4d7b10395e591df01f3bcd7b96f978c993eb7b58b22f8d0d15c001101b50187c4b167e4b727f6a309000701b501f1db06929f03b68308000b01b501a301001a01b501a701010000109902000dad2ad7098613c4ddcfabcd08f0d98ce5a306c1c9efe3ef02faf384a1e101e3abb5e187778ac6e9d93690b7bbd720bd87d7810ae9d7f2ab09ce97b6bd09c8c4c893039a87e7bf039896edb155000501b2016feaedd73eb7b58b2392fa9f0c001101b20188aabf67e4b72894ad09000601b2010af9f506929f03b8cd09000b01b201ad01001a01b2019801020000000db92ae3098613d6a59aa2d908f8d6ddb2d706c7b788e0f302fdc7c9e69d01e4f7dfbdab77f5cab2b536c18ac5bb20da9ff6bd0af3b5a7bf09d6e98a8909d1919287039cf8ae83039b85dbad52000601b901cfafbb03001a01b901a58367e4b728b8b908000701b90183e102001101b901b901001a01b90187010103000601b901108502000dbb2ae5098613d99be6e19b08fa818094f506c8b3f7cb8902fe80aadca701e599e6b7b17887b5d3ef36c998b1e120df8ed1870af584f0ad09d8a1adab09d2c8c985039db5e4b9039bc2edd750000501b90170e08fe104001901b90189b9b967e4b728bebb09000701b90185b302001101b901bb01001901b901108402000501b9010700810ff702000dc52aef098613e7ece599e50980d4ae808b06cda4a1ddf703809c8faad901e6c48999cf78e0cdfb9136f1ddcf9f20f7b895f90afd92dcd309dfbaddd509d9dddbfb039fe8f4c7039df4c9a953000601e201b3f19f03001a01e2019fc767e4b728dcc508000701e2018dcd02001101e201c501001a01e201f601020000010202030101100214225f491201020410160005039a011a1205010611010e07021911170503011211000b039601cd2af7098613f3c79793ed0985fdb9898306d197dd86cf0381ff93838101e7cca581e779a7fb80f937929580b7218af380a10b83d1808b09e59beadd09dfbbb7f303a1dece9f039fe992d14b000501b20171f6f2b704001901b2018af19f67e4b728f4cd09000701b201949502001101b201cd01001a01b201eb01000504f8010dd32afd098613fcaafccfb30989fca1afdd06d48ea9c5910383a9b5e59f01e8b2b9eff979ddbce5a737aabec5a92199bf8fff0b88bfdad509e9c4d4c309e3e1dced03a396f1c103a1a0c9cf4c000601e401a993a903001a01e401aec167e4b72986d308000701e401998b02001101e401d301001a01e401e3010100001504011008170117100402010119130a07030401010416000000061131120c0a0701040f062709012d000c01e201d92b83098614858ee28af9098dfb89d6b706d784f683d30384d3d8c7bd01e998cede8b7a92fec9d537c2e88a9b21a88b9fdd0b8daeb59f09ededbea909e88881e703a4cf94e303a2d880cd4b000501e20172dbb49b04001901e2018bebe367e4b72998d909000701e2019e8102001101e201d901001a01e201db0101000002040202010103270306770b090401180e0a0c0d140000001201031a1817151c0e03060106130e2c000a01b9010ddf2b890986148df2c7c6bf0991f9f1fd9106d9fbc2c2950385fdfba9db01e9fee3cc9d7ac8c0ae8337db91cf8d21b6d7afbb0b929d8fe909f296a88f09ecaea6e103a687b88503a48fb7cb01bba69fa1738dd58d3eb7b58b1cb0bb851183bd8308f5d0dd0486f69302b7ada5018ca98567e4b729aadf1edb9b12b6dd0ba2f706929f02e5b101d6b770a933871ed1210ddf0a9b0a950983038101e701a5694d372321150f0b07050301130fd3010101af002b0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block61 (.nil))
      31 2394 0xcab29d509861e8aebfba9bd1286c0e3cc8b089a9db8f485068295cbeed902de89e8a6d701d285f1e4816e838aeb9f3281b3bcb11e80ebd7b70a80a3f2bd08f0cdc29b08ebb1d29502faef968902f990c68701e3a98d9f67a9fab15c000501df01b8d3bb03000901df01f5e7ad02b7ada57dfb896fa881258dab1edb9b16a1cd0a8fa306929f03afe11f000601df01d71ed1220cab06001a01df01fd0101000018061206110205141705181803160e0000006f04042a180717310310040223000c0bfb01af29d909861e94cccfcf99128cadfcc98f089cf1feb8c106848fa9c38502defbaa92eb01d2c9ffd88d6ea6e1ae933291cf94fd1e8ac98ccb0a83c3849908f3be88df08eea0c09102fbea82f502fa8aeadb01e3f2e89367cbbafd5a000501ba01c3e8ff03000901ba01f7b3c902b7ada57ea3f56fcc8d2599af1edb9b16a8e90a92c706929f03b0ed1f000501ba013deb1ed1220caf07001a01ba01f501000507a401d902000cbd29e709861eb6def6d39b12a0ec93fedd08a699f1e893068af9b1aa9f02e288d0cdb101d4b8b0aeb76fa3d098a932cab08b871eacd086d10a8ef0829b08fdc7ffcd08f8a4c18302ff97ffef02fdb6eb8101e5f4e6a968c0dd875e000501ba01eaf4ad03000901ba01fcfeab03000501ba01b2ef70cab725c3bd1edb9b16c28b0a9e8506929f03b4d717000601ba01b11ed1220cbd06001a01ba01d801000501ba01d102000cc129eb09861ec0bfcaf8f712a6d9acfbe108a8eeb7accf068cf38efecb02e2fa92b9c501d4fcbea2c36fc7a6db9d32dacbe3d31eb6adbbe50a928f93f70980b8c69108fb93aeff038092ecdb02feb18fd501e6bec19d68e29dd33eb7b58b22f689f166000801ba0104fecac702b7ada57fdbdb70eec325cfc11edb9b16c9a70aa1a906929f03b5e320000601bb01c51ed1220cc106001a01bb01d001000505ec01c502000cc729f109861ecf90c9b1c112afbd92b7a708aced9fd3a9068fe9dbbd8d02e4a4b59be301d5e2d390d56ffce8bfcb32f2f5a8c51ec4f9cbc30a96fdeec10984e1aff708ffb9d3f90381cb8ffd02ffe8c6d301e7ad89cb6994bec55e000501bc0186ea9703000901bc0180fcf103000601bc0198fd71a4d525e1c71edb9b16d4910e000801bc01b501000601bc01e31ed1220cc706001a01bc01c40102000001070081000cc929f309861ed480f3c4af12b2b3def5e908ae97c2b5c70690e6caa7a302e4dd9691ed01d684da8adb708ed3e18532fb8394eb1ec9e8a68d0a98cdb7af098699d3990980f18af7038288c6b30380a5d8fd01e7d1f78569a59eeb65000501b9018cb4f903000901b90181e2ff03000601b901adb371b6db25e7c91edb9b16d7df0e000701b901b7fb02000501b9013eed1ed1220cc907001a01b901c1010006069201cd29f709861edde1c7ea8b12b8a0f7f2ed08b0ec87fa830692e0a7fbcf02e5ced7fe8101d6c8e7fee770b2aaa3f9338b9eedb71ed3c5dba10a9becc98b09898a99dd0983dff8f3038383b39f03819ffdd101e89bd1f956000a01bc0197cabd03000901bc0183af9b03000501bc0180d69f71dae725f3cd1edb9b16defb0f000701bc01b98702000601bc01811ed1220ccd06001a01bc01b90101000011af02000cd329fd09861eecb2c6a2d512c184ddaeb308b4eaf0a0dd0695d6f4ba9102e6f8fae09f01d7aefcecf970e7ec88a733a3c8b2a91ee291eaff0aa0dba3d5098db383c30988869ded0384bbd6c10382d7b4cf01e98a9aa760000a01bc01a8aae303000901bc0185e1c503000601bc0193c17290f92685d31edb9b16e9e50e000701bc01bad902000601bc019f1ed1220cd306001a01bc01ae0102000011ab02000cd529ff09861ef1a2f0b5c312c3fba9ecf508b6959382fb0696d3e3a4a702e7b1dbd6a901d7d183e6ff70f9d7a9e133abd69ecf1ee780c5c90aa2aaecc3098eeba6e50989bdd4eb0384f98cf7038394c6f901e9af87e160000a01e101adf5c503000901e10186c7d303000601e101a7f772a2ff268bd51edb9b16edb30d8d8906929f03bb9f17000601e101a91ed1220cd506001a01e101aa0102000019290718120302191305021402010e0000001e021c3003101903190c020b23000b0696010cdb2a8509861efff3eeee8d12ccdf8fa8bb08ba93fba9d50699caafe2e902e8dbfeb8c701d8b798d59171af998e8f33c3ffe3c11ef5ccd5a70aa799c78d09939490cb098de3f9e50386b1b0990384cbfdf701ea9dd08f57000a01b901bed5eb03000901b90188f9fd03000501b90181e59972d991269ddb1edb9b16f89d0d94e706929f03bcf118000501b9013fc71ed1220cdb07001a01b9019f0100050696010ce52a8f09861f98a5c1ccb312dbb08de18508c0e7a994eb069ebad9f5d702eaf7e386f901d9e1bbb7af7288b1b5b133ecc580ff1f8df69a990aafa7b3b3099aadc0f50994f98cdb0388e4c0a70386fdd9c901ebd5f3b157000901bc0123dacbd504000901bc018cf8c303000501bc0182cba773b3af26bbe51edb9b178aa30abeed06929f03a68518000b01bc01e501001901bc01118d0101000010eb02000cf92aa309861fc988e788ff12f8d28ad29908ce8e84eb9706a89bae9bb302efafaca3dd01dcb680fbeb73bae283f534bdcfbbfb1fbec9a3fd0abfc38bff09a8e0a1c909a3a3b2c7038dcae0c3038be190ed01eec6b9f561000a01bc0192b7a903000901bc0194f5cf03000601bc0197c367e4b726f7f91edb9b17aeaf0acfa106929f03ab9917000b01bc01f901001a01bc01ea0102000010e102000cff2aa909861fd7d9e5c1c91381b5f08ddf08d28ced91f106ab91fad9f502f0d9cf85fb01dd9c95e9fd73f0a3e8a334d5f980ed1fcd95b3db0ac4b1e6c909ad898baf09a7c9d7c1038f8383e5038d98c7eb01efb582a360000a01e501a397cf03000901e50197a7f903000601e501d4e567e4b72789ff1edb9b17b9990ad49706929f03acdf17000a01e5010cff02001a01e501e00102000007060401011e4218182901062e1e141b0115120000000b02010d07030618177248080c28000a01c0010d832aad09861fe1bab9e7a51387a3898ae308d4e1b2d6ad06ad8bd8aea102f1cb90f28f01dde0a3de897493faab9734e694d9b91fd6f2e8ef0ac7d0f8a509aff9d1f309aab8c5bd038ffdf0d1038e92ecbf01effedd970185e4baf33eb7b58b2498fe9d1183bd8308f5d0dd0598f49502b7ada50184fdd167e4b72796831edb9b17c0b50ad7bb06929f03ade301d6b770a933871ed1220d830a9b0a950983038101e701a5694d372321150f0b070503011310d9010101b600350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block62 (.nil))
      27 2249 0x1f0201071311180613014d010c0d000a0f8e010bcf28f909861caabce8c5f910fff1a590af0c929a889dfd07dd84f9cda105d5a5e1dae502c9d6fdef8b01c5e7b1f5ed67cec4e8b32f8cb6c6dd1ca18790eb09b5d7daf908aeb0ebff08a9bbf0f102e4e5ced502e393fafb01d689e2b361a7acdd61000501c001b7e49f03000a01c0018ea902000501c001cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601c0018b1ed1230bcf06001a01c001e101000505fa01dd02000bd128fb09861cafad92d8e71182e7f1cef10c94a5d193e307deaf9cafbf05d6a2d0c4fb02ca8fdee59501c689b8eff367e0b089ed2f94c4b3831ca5f5ebb509b7a7a3e708afe98fa108aaf3a7ef02e5a3858b02e3d18da501d6aecfed61b88d8364000501c001bdaf8103000901c001d1f4b702b7ada576e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601c001951ed1230bd106001a01c001dc0102000013d102000bd528ff09861cb98de6fec31188d58acbf50c98bce2ffaf07e183e1f3fb05d89cae99a702cb81a0d1a901c6cdc6e3ff688486cce12fa4e08bcf1cafd3a0c909bac6b5c308b2d9d5e508ade295eb02e69df1f702e4cbb1f901d6f8aae161d9cdcf6a000501bd01c8c4c503000901bd01d3c0d303000501bd018cf7699fff238ad51edb9b1586b309c8dd06929f03989f17000601bd01a91ed1230bd506001a01bd01d00100050980010bdb298509861cc7dee5b78d1191b8f087bb0c9edfbde0e107e582ca9ad505db92fad7e902ccabc3b3c701c7b3dbd29168b9c8b18f2fbd89d0c11cbe9fb0a709bfb5908d08b782bfcb08b288bae502e7d6959902e682e8f701d7e6f38f628beec161000501bd01d9a4eb03000901bd01d5f2fd02b7ada577ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501bd013ac71ed1230bdb07001a01bd01bf0100050acb010be7299109861ce580e2a8a111a380bafec70caba4f3a3c507ed809ae88905e18093d4ed02cf8088f88301c98085aeb569a4cbf9eb2feddcdaa51cdbb7cfe309c992c5a108bfd4939708bad584d902eac6dbdd02e8f1d6f301d9c483eb62f0b0a53eb7b58b20fae5b769000901ba01dad7d102b7ada578c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d951f000601ba01831ed1230be706001a01ba019f01010000138102000bf3299d09861d82a2df99b511b4c885f5d307f4fdebb5bd05e6edacd1f102d1d4cebcbf01caccaf8ad96a8fcfc2c7309eafe4891cf8cfef9f09d2effab508c8a5e6e308c3a1cecd02edb7a2a102ebe0c4ef01dba194c763d4f28964000501ba019ca68303000901ba01dfbca502b7ada579bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601ba01bf1ed1220bf306001901ba0113800102000012ed02000bfb29a509861d95e487e4ed11c0a2b7efdb07faa6f6beb505eae0e7fac902d3b7d294e701cbd4caf2f16ad6fcc8af30bee795a11d8c8ad9c709d9ae9ded08ce86f3eb08c8ffaac502efacfbf902edd58e9701dcb4caaf6497f3a165000501d401b2d18b03000901d401e2d4dd02b7ada57a90f96bf6f123fcfb1edb9b15cafd09e7f306929f03a2d11f000501d4013be71ed1220bfb07001a01d401ec0102000005022a1701101f012b02010403070a0101011218000704c70112cf02000c8729b109861db38684d68111d1ea82e6e70882a4c78be905f0ce80f7cd02d68c97d9a301cda0f4cf956bc280918b30efba9f851da9a2f98309e38bd38108d6d8c7b708d1cbf4b902f29dc2bd02f0c3fc9301de91db8b64fcb5855f000501be01d491d703000901be01e7b9b103000501be018bbd6ce39524a1871edb9b15e0d109f1df06929f03a5f517000601be01a31ed1220c8706001a01be01ce010200000107008112c102000c8d29b709861dc1d7838ecb11dacde8a2ad0886a3afb2c305f3c4cdb68f02d7b6babbc101ce8789bda76bf7c1f5b93187e3e3f71db7ef88e109e7faadcb08db81b19d08d5f299b302f3d5e5df02f1fbb39101df80a3b965aed5f768000501b701e4f1fd03000901b701e9ebdb03000501b701c8df6d99a724b38d1edb9b15ebbb09f6d506929f03a7c717000601b701c11ed1220c8d06001a01b701c001020000000c9129bb09861dcbb7d7b4a711e0bb819fb10888f7f4f6ff05f5beab8abb02d8a7fca7d501cecb97b1b36c9b98b8ad3197ffbcc31dc1ccbdf509eb99bfa708ddf1f7e108d8e187af02f4d0d2cb02f2f5d7e501dfc9fead65d096c33eb7b58b21f087c169000901d101ebb7f702b7ada57bf1cb6dbdb324bf911edb9b15f2d709f9f906929f03a8d31f000601d101d51ed1220c9106001a01d101b701010000180e0a042405020117011701140103011016000a04ac010c9729c109861dda88d5ecf111e99ee6daf7088cf6dd9dd905f8b4f7c8fd02d9d29f89f301cfb1ac9fc56cd0da9cdb31b0a981b51dd098cdd309f08899f108e29ae1c708dd87aca902f688f5ed02f4ad8ee301e0b8c6db6682b7b55b000501b70180e7e703000901b701edeaa102b7ada57caeed6df3c524d1971edb9b15fdc109feef06929f03aaa51f000501b7013cf31ed1220c9707001a01b701a901000601b7019f29c909861dedc9feb8a911f4f998d4ff08929fe8a6d105fca8b2f1d502dbb5a2e29b01d0b9c887dd6d9887a2c331d0e0b2cd1de3d3b7fb09f6c6bda908e7fbeecf08e2e588a102f7fecfc502f6a1d88b01e1cbfcc366c5b8cd5a000501b7019792ef03000901b701f182d903000501b70180c56ebbdd24e99f1edb9b168bf90a85b706929f03acbd17000601b7019b1ed1220c9f06001a01b7019701000501b7010ca329cd09861df7aad2de8511fae6b1d2830894f4adeb8d05fea290c68102dca6e4ceaf01d0fdd5fbe96dbbdde5b731e0fc8b991dedb0ed8f09f9e5cf8508eaecb59308e5d3f69d02f8f9bcb102f79bfcdf01e295d7b766e6f9993eb7b58b22a2a8b31183bd8308f5d0dd04f2cef502b7ada57da9b16edfe924f5a31edb9b1693950a88db06929f03adc901d6b770a93daf1ed1220ca30a9b0a950983038101e701a5694d372321150f0b0705030113128f010101b400330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block63 (.nil))
      24 2042 0x15a502000b9328bd09861b9892f8909510a88baebcf30bd3befcd08907b590e6ca9d05b883e4e9d103f194fef08302bcb0a298df02aaa698f6b501bde9e1a8b963b7b2fce72d999795e91b8f8df3bf098584d195088398ca8307febcffad02d6b2ee8102d4e9d58f01cdb88ee75db0e3e971000501db0190a1a303000a01db01978502000501db01eb8167e4b721c4931edb9b148fa50992cb11000501db019901000601db01df1ed1250b9306001a01db01a4010200000102021d2306021304010e300a12000d039e019528bf09861b9d83a2a38310ab81fafbb50bd5cac5c5ef07b6bb89acbb05b980d3d3e703f1ee9797a502bce9838ee901be8be8a2bf63c99e9ea12da1a5828f1b93fcce890986d49a830884d0eda507fff4b6ab02d6f0a4b702d5a6e7b901cddcfca15dc1c48f66000501c30195ec8503000901c301b9fd9302b7ada571ffb767e4b721ca951edb9b1492f309949d06929f0386df1f000601c301e91ed1240b9506001a01c3019d0100050ebf010b9928c309861ba6e3f6c8df10b0ef93f8b90bd9e1d7b1bb07b98fcef0f705bafab1a89303f3a0c7e5e902bddac4fafd01becff696cb63ecf4e1952db1c0dadb1b9dda839d0989f3abdf0887c1b3e90882e3a4a702d7eb91a302d6a18c8d01cea6d7955de384db67000501db01a181c903000901db01bbc9af03000501db01a8a367e4b721d6991edb9b149a8f0997c106929f0387eb17000501db0137fd1ed1240b9907001901db01158f0101000003040313042f6216072b021501010e15000b06a6019f28c909861bb5b4f581a910b9d2f9b3ff0be084b292ed07bd8eb797d105bdf0fde6d503f5ac90dbcf02bf84e7dd9b01bfb68b84dd64a2b6c5c32dc9ea9fcd1baca692fb098ee286a9088bea9dcf088789c9a102d9a3b4c502d7d8c38b01cf959fc35e95a5cd66000501ca01b1e1ef03000901ca01bdfbd902b7ada572e5c567e4b721e89f1edb9b14a4f9099cb706929f0389bd1f000601ca019b1ed1240b9f06001a01ca01f9010100000107008114df02000ba728d109861bc8f69dcce110c5adabae870be8b2d5ea8507c2b7c2a0c905c1e4b98fad03f890f1f8d702c0e7ebb5c301c0bea6ecf564e9e3cbab2deaa1d0e51bbfe0fda30995a0a9e10891cbaad7088ce7a59902db998e9d02d9cd8cb301d0a8d5ab5ed8a6e574000501bd01c88cf703000901bd01c1949103000501bd01b79d67e4b72280a71edb9b14b3b109a2ff06929f038bd517000601bd01c31ed1240ba706001a01bd01de01020000000bab28d509861bd2d6f1f2bd10cb9ac4ab8b0becc9e7d5d107c58c87e58505c3de96e3d902c1d9ada1d701c182b4e181658dba8e9f2dfabda9b11bc9beb2b70998bfbbbd0894bbf19b088fd6939502dc93fb8902dac7b18701d0f2b09f5ef9e7b167000501c001d3a2bb03000901c001c2e0ad03000501c001e08967e4b7228cab1edb9b14bacd09a6a306929f038ce117000601c001d71ed1230bab06001a01c001d10101000014cb02000bad28d709861bd7c79c85ab10ce9190e9cd0beed5b0cbb707c6b6aac7a305c4db85cdef02c2928e97e101c1a4bbdb87659fa5afd92e82cb95d71bcead8d81099a8f84ab0895f494bd08918dca9302dcd1b1bf02db84c3b101d1979dd95f8ac7d76a000501d901d8ed9d03000901d901c3c6bb02b7ada573f4bf67e4b72292ad1edb9b14be9b09a7f506929f038da71f000601d901e11ed1230bad06001a01d901ca01020000091905131818181502010c020501010201011218000b01d701b328dd09861be6989abdf510d6f4f6a5930bf4f88bace907cab592edfd05c7d1d28cb102c3bcb0f9ff01c28ad0c99965d4e794872e9af4dac91bdcf99cdf099efddef5089a9cfea30895b3ef8d02de89d4e102dcbbfaaf01d285e6875fbce8c93eb7b58b1fe9cdc368000901d701c5f8e502b7ada574b1e167e4b722a4b31edb9b14c98509aceb06929f038ef91f000501d70138ff1ed1230bb307001a01d701b7010100000f07011904021216021602300e07030115000c03aa01bf28e909861c83ba97af8910e8bcc19c9f0c81bdc0efcd07d2b2e3bbb105cdbeeb89b502c690f6bebb01c3d6faa5bd66bfeadce32ecbc7e4ad1bfa91bc9b09a8db948908a2eed1ef089e80b98102e0fa9ba502dfaae8ab01d3e2f6e360a1aaad60000501d3018b8e8f03000901d301caddb902b7ada575aca567e4b722c8bf1edb9b14ded909b6d706929f03929d1f000601d301bb1ed1230bbf06001901d3011491010100002205103201042903140201020c13000b01d701c928f309861c9bebea8daf10f78dbfd4e90c8bf7adbccb07d98691a6c705d2af959ca302c8acdb8ced01c5819d87db67998384852ef48d81eb1c92bb818d09b0e980af08aa88829908a595cbf702e3adabb302e1dcc3fd01d59b9a8560f58beb60000501d701a783f903000901d701cedbff03000501d70192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601d701ed1ed1230bc906001a01d701f3010100000401150219140361051002141d050f051016000a01c4010bcb28f509861ca0dc94a09d10fa848c93ab0c8e82f6b2b107dab0b488e505d3ac8486b902c8e5bc82f701c5a3a481e167aaeea5bf2efc9aee911c97a9dbd709b2b8c99d08abc0a5bb08a6cd82f502e3eae1e902e299d6a701d5c087bf6185ec913eb7b58b20accedb1183bd8308f5d0dd04cfc28d02b7ada576a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c101d6b770a939f71ed1230bcb0a9b0a950983038101e701a5694d372321150f0b070503011313ed010101ba00270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block64 (.nil))
      23 2753 0x1305010103182b02030e0a1e070803011011000803c2019d020003000601db011990e19495e10f8a878c8d870ae2ce9af78512000c01c90103cbc4dea7d706000601c3010293dcb8cb8106000601bd017daa82b9af05000501b8013abea3a3a705006801b301280aa703001a03f5019c010cd3024bb2a3bcc1a30aa727d1098606eda69191c90583ad8484ad02a4b7b0b0c301afbae9e9f55bf492eeab29e3abbde51988b3d8a308adbbf2e107b5b9d9d707b18be69902bcbdf39d02bb83f7b301bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf048e8d9102bbd4d7699c9d68deb35cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b370a933c31ebf210aa70199001a03f501ce010400001402021815110a1502140415060b01090116000718011406060406081f0318150101010e220e0a011213000b1aaf0119910200040006028e011995d1bea8cf0f8cfdd8cbc90ae4d9e3eceb12000c01fc0103cc9df6cef906000601f601029491faafaf06000601f0017dc2abfea105000501eb013ac9d0a1a905001901e601050a83010a01e101050a83010501dc0101bda785eb0500060a830187ebdaff01879bf1f10900050a830156b8f48b56868ea55591b18f3fb2a1f73f8d81f93eb7b58b18003801b3013301001b01b3011990010cc9024bc0f4baf9ed0aa927d3098606eed0b3f3e70584a9f2eec302a4f091a6cd01afdcf0e3fb5c85fe8fe529ebb9aa8b198da2b2ed08af8bbbcf07b6f1fcf907b2c39d9702bcfba9d302bbc189dd01be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf09879791048ef39f02bc91f969b0d368f2dd5d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd70a933cd1ebf210aa9019a001a03bf01c8010400000607020112010203182d03150313070b060612000000040203020101015609011b11342f55030604122e00070d88010107008100000007000601db0119a4a2bce1990f95e1be878f0aeafcbece9d12000c01c90103cea9bfc4df06000601c3010295b2bfdcb906000601bd017e8ba8ccf705000501b8013aebd79baf05006801b3012801001b01b30118ed010cbd024bece7b6a3cb0aaf27d9098606f2cf9c9ac10587a0bfad8502a69ab488eb01b0c385d28d5cbbbff4932a83e2eefd199beec2cb08b3fa969907bb9ae6df07b6e9c29102beb3ccf502bcf8c0db01bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb9870491a5c902bdc9df69edf569afdb5dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1ed1210aaf019a001901da010cb60103000017bb02000a000601dc0119f79889a1e70fc7c1d2adf10b8ec196a0e307899deba0bf18000601c40103da95dce0a106000601be01029cc09e86c706000601b8010181a8eae08906000501b2013cacd3f9d105006801ad01280ad103001a03cf01ba010be7024de5c89be5b50ad127fb09860597eb9bb9fb02addfa3e09501b585fbecf35eeadfaced2b8dcea08319eec8c6b508cfc2ece707d3d7bea107cf97e8ef02c6c7ea8b02c587f8a501c3f7f2ed5987fa8341a7fbcf1dd7fe8111e7fee709aaa3f964000502a201c5dba16cc98b6c89a55ff8f31ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed1200ad12a001a03d001dd010400000006000602a7011a85e987dab10fd0a5b7e9b70b94e3f18295078d9cd3c799180006028f0103dca1a5d687060006028901029de0e3b3d10600060283010181f1e7aedf06000501fd013ccedaf3d705001901f80107a8bf9ca505000a01f30102b89589b705000601ee01c3f2e99501bba69fa1018cc99881018bf6cb8f13000501da0159ba9af55985d2db5591b18f41cce98941a6a3873eb7b58b2eedddab2ed299852ccc93d11de8dea71dd79bc91cb0bb851c8ed1cd34003401ae01390ad703001a0382019d010bcf024e91bb978f930ad728810986059ae1e7f8bd02af89c6c2b301b5ec90db855fa0a1919b2ba5f7e4f519fd94d69308d4b1c7b107d880a88707d3be8de902c8808dad02c6bfafa301c4e6bb9b0185e4baf341cce9891de8dea711f285b109afc5ef05d6bf8102c793876d86ad6cc6a360af85208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed1200ad70194001a02f801ce010300000006000601d9011a94ba8692fb0fd9899da4fd0b9b86cbe3c707919bbbedf3059dd8b4b6ff03deaceecbed24000601b501029f81a8e0db06000601af010182bae3fdb506000501a9013cf0e1eddd05006501a4012701001b01a4011781010bc9024ebdae92b8f10add2887098602b0b3e9a4d101b6d2a5c9975fd5e2f5c92bbea1a9e71a8be0e5f108d9a0a1fb07dca991ed07d7e4b2e302c9b8b0cf02c7f6e6a101c5d583c959ecbbe741f1d6c31df9becd11fc8bfb5b0005028001a3d28b02b7ada56dc3cf67e4b720a1dd1edb9b13adeb08e6a506b9f902f7b701e1a170a935d11ed11e0add2b001a03a401c00103000019011c0e22130102010f090115030c01070512000000050406261d1d181b0c0602020c28000a07e4010601d9011aa7fbaedeb30fe4e3cf9f850ba3b4efbadf0796c4c6f6eb05a1cbefdfd703e191cfe8f524000601b50102a0d7aff29306000601af0101839c8a90fd06000501a9013d9e95e5e505006501a401270ae503001a039101dd010bb3024ef7f28c9b990ae5288f098602b296ecfcf901b7dac1b1af609d8ffbb12bded8daff1a9f9bd09908dfdec5b307e28a9ef507ddc28edb02cbae8aa702c9ebafc901c6e8b9b15aafbcff42a2e8bb1e8fe9d51289bfb35a000501ed01a6eac302b7ada56e95a767e4b720b9e51edb9b13bca308eced06bee102f9cf01e2c970a935f91ed11e0ae52b001a038001ae0103000020322d04011814020e01020404020e14000704d4011691020004000601d9011ad3eeaa88910fff8effd1d70bb69cffdef507a2c0ffeaf905aaafd59b9d03e7b4aacaa702b695d5a3d302a4b8fff9b101ba8cfffbe50184f6fffcff61bdd5a8bb3e84aad3f74600650193012701001b0193011690010b8f024ffbcafe98b30af728a109862ca7d5a9d51acaffffb308eeaad59107ef84dca707eab4fdc902cfd6f48d02ce91d4c301c9b492bb5bc69fd53e000501d201c28ac703000901d201ae81c102b7ada56fcd8d67e4b720eff71edb9b13dce108fbcf06929f02fec51f000501d20136d31ed11b0af707001901d2010b880104000015e902000b8128ab09861aec9ffce6b7108ddffe8aa10bc0d6ecabf307a994add68f05af9fffae8b03eaf2a48ed102b8b1b9f28502a6c4c8ef9701bbb7a2de830185f0cfd5b96296edcfdd2cd09ac7931ae3a9c4a508f6b8c1b707f69e8cd107f1ca90bf02d28a849b02d0c3b09501caecb5dd5c9a81933eb7b58b1ede80b10185000901e301b2808702b7ada570b39b67e4b7218e811edb9b13eee70983e906929f0381a31f000601e301851ed1260b8106001a01e301e8010200000102022b041913051419030c030405011016000a01d0010b8f28b909861b8eb2a3eab910a29e95bfef0bcfa7eae4bd07b2bca185e105b68a8795a503efe2cea1bf02bbbee0accb02a9bb95add901bda5d3b4ad6393dcb9f32d88fbbd9d1b85b0beab0981e5bfb90880a883bf07fbce91b102d5b8819502d3efb0bb01cceeb3f35d8fa39d3eb7b58b1f858bdf1183bd8308f5d0dd04b7cae902b7ada571c29567e4b721b88f1edb9b148889098fa706929f03858d01d6b770a937cb1ed1250b8f0a9b0a950983038101e701a5694d372321150f0b070503011315b3010101c600250101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,2,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 294 0x1087020508020102010129040310075d1a01013019120510851900051d01f9020206020411050546124d020114045906010112050ff7020300000fed0202051602280107642c15030d0a020e2e00052001e50100053801dd02110201181408140f0402031810060f0a1200083801d50213010a14100c0c081602161a0d030405101300052001bf0100052001b7021008121a04170a0830070d0202010302011300072601b30100050601b10100052001a102060d170c1301100714051817010d0301070112050200000f97020100000f892100050601ff0100052101ef02031c15240804020118040c1b0301010110050eed020300000edf020100000ed902080d020401040c0811070f1e010119100410010a010116050200000ed502014200450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,2,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block66 (.nil))
      36 213 0x11f9020e03030319040c06021813020318180c010801010101161a00055101db0100050601d30100050601c70100051f01c502170310011e2e01011108180c0b020e0511c30203000011bd1a00050601b1010005060105520111a1021a2210012b0a01102e010a010c05020000118f1600050601ed0100050601e30100052001dd021a02010716110801040f1b01192509010101121500052a01d90100050601b30100050601ad0100051e01a9021006030f051c1816010f0817100305041005020000109b02010000108902012100450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block67 (.nil))
      36 272 0x14bb023018151b0e0603010427050216010e0514b9020300001495020e141c06121b1b1a0604050501020e0514932e00051b01f702010201141d120402541d18071a100205100513f51600051901f10207140601270878130618020a09040e0513ef1400051b01e5021b060318151b150215031603020f0701100513e30203000013df1c00050601d50100050601c30100050601a30201000013830700050601ef0100053c01d30226041e0e090118180e02070115030d0c100512cf1600051b01c5021c051506171801042c17011001040103100512c31600051d01bb0100051d01ad020202171d31110304240204070c0512ab02030000129b18000506019302010000128102010900450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1307,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 286 0x1087020d01360c0b0b0c01010b0d150f0d0e0510851500051901f9020d0718181804142c04040e0303010e050ff7020300000fed0202020318180b010b01482307040101180c150709143000052001e50100053801dd020303011404110706066b1918180907071200085a01d5023714040411020118150c020105060101101300051c01bf0100051c01b70213011818182e0e090309010707010e1100052601b30100050601b10100052001a10206080506190b0a1b160101111d010a0e010112050200000f97020100000f892100050601ff0100052301ef0215030e02080415181004040201301601010112050eed020300000edf020100000ed902130602052b010448110201040908070110050200000ed502013e00450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1307,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block69 (.nil))
      36 203 0x11f902220205061907110c081b0118150c0f01101400055101db0100050601d30100050601c70100051d01c502151b100107270701013011080c0511c30203000011bd1800050601b1010005060105520111a3020b071e2a0616022d01010a0807010e05020000118f1800050601ed0100050601e30100051e01dd020f0a0718430101030c2409070601011100072a01d90100050601b30100050601ad0100051e01a902130801043022180903021503090708011005020000109b02010000108902012100450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1307,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block70 (.nil))
      36 272 0x14bb0218011404110718150311011b050808040102120514b902030000149502120e0402182d03181604090501010601100514933400051701f70228143d02020102042a0202170c0513f51200051b01f102140c3404100d04071104031602021601100513ef1600051901e502070303190c0c143448170c0f10070e0513e30203000013df1a00050601d50100050601c30100050601a30201000013830700050601ef0100053601d3021202300533030130090c02020c0512cf1200051901c5021c14166c0901041812060a0603060e0512c31400052101bb0100052101ad02040d230d0c1601011811090e01060101100512ab02030000129b1c000506019302010000128102010900450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block65 (.cons rankEight1155Head1301component_03Block68 (.nil)))
      34 322 0x19a30216040e0405120717160318020407010304041205199d020300001997020708082b04150219011a110712070e051995020103010216011402020102100660090f30150301140519910205000018f302030602010129050202167811211005026200052a0117bf0200050601a30201000017870201000016e3020402171305011614090703010404030110050200001695023f0702181828050102181103040d01040601120516913c00052301ed0100052301b7020e050302181816020f0701010e051d021601120515b51800051f01a90201000015a10204222e02090d01191701021006010e05159f0203000015932000054001ff021107120419010e1308040213020418020c0b120514fb1800051d01e3021d0502101608022b02020104121a0c060601120514e10203000014d50201000014cf02012600430101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block72 (.cons rankEight1155Head1301component_03Block71 (.nil)))
      34 324 0x19a30202020a07072a0618151d0702050204031005199d0203000019970207010402160f0406137c02111c1506011005199502160417010217012907181a0403010701020101010101160519910205000018f302190601290430020112030e0d020709040201120502000017bf6d00050601a30201000017870201000016e302040e1c15052f0b0d011802070c040e050200001695024101180618160218180a0d01090109030201120516913a00052501ed0100052501b702120c020a0e150312171f17010208060105010101140515b51a00052301a90201000015a1023a0e0a0e131d1105020a0e170102021103011205159f0203000015932400053a01ff021304191601010a080203120703070807100514fb1600051901e302111f0b0d18130104141c0c0903010e0514e10203000014d50201000014cf02012200410101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2064 0x20519061206110f04012114180d000a0b9701ed02000dd32af9098613f4c1c8858f0986b589bcc106d1c0c2d785038291d8beeb01e7d7b58c8d79ade4fa933794e888fd218cbeb8cb0b8494e89909e5d884df09e3e1dced03a1f2d6f503a1a0c9cf4f000501b50171fcaefd04001901b5018af7f567bbe32986d309000701b501998b02001101b501d301001a01b501ec01000501b501e502000dd92aff098613fda1f5a38d098ab2a9d5e306d4b5fcb6af0383bbb8c7a101e8bda1f7c779e391e39937ad888a97219b84ecc10b8981ceeb09e9ff95fd09e88881e703a3aab1ff03a2d880cd4f000601b501aebc9703001a01b501b4ff67bbe32998d908000701b5019e8102001101b501d901001a01b501e4010200000fdd02000ddf2b850986148682a2c18b098eafc9ef8506d7abb695d90384e598cfd701e9a38ee3817a98becc9f37c5a88bb121a9cba0b70b8deeb5bd09eea6a79b09ecaea6e103a4e28d8903a48fb7cb55000501ac0172e0c9b104001901ac018bf28967bbe329aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01dc01000602db01f12b970986099aa7aabaeb06e08be3b3d70388e2b8e8f901ebd4d5a5af7bb8c587b1388e888eff21d59ebc990b9cb4e9b309fb9bdaf509f9a195cf03a9899ea703a8b5dcc545000501af0173f6f0ff04001a01af01a9a767bbe329e0f108000701af01b1d902001101af01f101001a01af01c5010005048701bf02000df72b9d0986099ea4cad48d06e3819d9381038a8c98f1af01ecbac290e97bedf1f0b738a6a8909921e3e4f08f0ba1a1d08509ffc2ec9309fdc7bac903aac0f9b103a9ed93c349000601ac01a8fe9903001901ac018de6b167bbe329f2f709000701ac01b6cf02001101ac01f701001a01ac01be01000505cc010dfb2ba1098609a0f88ae4f906e4fa98fd9d038afdaea1d301ecfeb5ade57c91bab6bb38b6bdbbd521edbebdb30ba4bfbf910a82b2a2a70a80b6a8c503abbbb68d03aae7b89746000601ac01cab1d503001a01ac018f8d67bbe329fefb08000701ac01b9f302001101ac01fb01001a01ac01b901010000000dfd2ba3098609a2a1eaedaf06e5f6d6f2ab038bb5f8f9e501eda0aefca37ca39ed9bd38bec891b321f2aba4850ba68eb6d70a83e9fdb10a81eddfc303abf8d4bb03aba4cac14c000501af0174db8bb304001901af018ea3bb67bbe32a84fd09000701af01bbc502001001af010dfd02001a01af01b7010005049a01a902000e892baf098609aa9cab9ff306ebe1cab0ff038e89b98ad101eeec88d3977d8df8abc938ef8893e7228fb88bf10bafe883fb0a8cb89fed3a000601c501aee88acf04000a01c50175bfa5e704001901c5018f9dcf67bbe32aa98909000701c501c5b102001101c5018901001a01c501a8010200003017010e0601021504180c0705010e14000709a8010f9d02000e932bb9098609b0ed8bca8106f0cffffac50390a4aec3ab01f095e8dbcd7de6eddad33997bdc0bd22a7d88d8b0bb7f2d9d90a93cee79f3b000601a601b19aa2b504000701a601dcefd57692e6bd3e9efac70b000501a601fce79f03000e01a60183b567bbe32ac79308000701a601cdcb02000f01a601200e9303001a01a6019c01000606ad019f2bc5098606f6baf3b9990392f7eed49701f1e1c2b2c17ed1c7acdf39c7fdc2f122c4e4f4f70bc1cca6fd0a9c9d89db30000601a901b489d8c904000601a901baf1ef8d76f780f13ea5faaf1ca5ac8910fedbc714000d01a90190fdc967bbe32aeb9f1ecf9712afc10bd7b7120007069c01d5e302000801a9019f01001a01a9018f010100000f8702000ea72bcd098606faaceb8dd10394da99b4df01f2e9a8ecb97f98d8b8e739e8a899e922d8988fbf0bc88885950aa1fbf6833a000601a401b5fed28104000601a401bbdaeca577b9e7e93ec8f9b70c000501a40188a18f03000d01a40191cf8167bbe32b83a71ecf9712b8a30bddff0692e102e4a501d6c91b000601a4011f0ea703001901a4010f8602000501a401f502000eb72bdd098603989eeef5ef01f4f8f5e0a90180a6fad0f73aa8fdc7d922fefec4cf0bd4ffc1c50aadb9ced32f0006019e01b9e8c4f1040006019e01bdace6d578bfb5d93f8ef7c70c0005019e019bac9f03000d019e0192f1f167bbe32bb3b71ecf9712ccf30beb8f0699d102e4a501d8b91b0006019e011e0eb703001a019e01f4010200000ee702000ec52beb098601f6e6c985db0181a3b8c6853ae1c89feb23a0f8938d0be0a886af0ab7bfcc992f0006019c01bd9599b3040006019c01bee4c1df79b4a9eb3fcc95f50c0005019c01ac85fd03000e019c0180b367bbe32bddc51ecf9712def90bf6cd069fd3140005019c018b010006019c011d0ec503001a019c01e601020000010700810ee102000ecb2bf109860181d8e5af8b3af9e8a18523afbec7830be594ed810abbe6ddb72d0006019501beccf4bd040007019501b39fd179e6b7853fe6b59b0b0005019501b39a9303000e019501bdbd67bbe32befcb1ecf9712e6d70bfbc306a29d02e4a501dae51a0008019501cb01001a019501e001020000000ecf2bf509860181fcadf58f3b89fdccc123b99894a70be8b2dc8d0abed693cb07a5d0aea903bfc7b19902b79ae4e301bfe7de9d7a87eac13ff7f4df1ca5ac8911b7fcf708f291c10485aaef02b6b3a90194e69967bbe32bfbcf1ecf9712ebeb0bfee7068feb02e4a501dba16ffd32f31ec51c0ecf0a970a950983038101e701a5694d372321150f0b07050301130edb010100000ed9021302030c040b02130d02150c04050402010112050ed70202020110100903043e0608040418011410050ed5020501ca003d0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block74 (.nil))
      35 2918 0x11d102000cc729ed09861ec391a796f512a8a3fdf49308a9cac4eefd068db6d4d1b102e398eca4ff01d58ef496996fd0f9e78732defd97c91eb8fea7df0a92ffb7f509819c9da308ffb9d3f90380b489e102ffe8c6d301e6d2b98768eba5c95f000501ba01f98cc303000a01ba0181e502000501ba01e6e171a4d525e1c71ecf9716d4910aa69f11000501ba01b501000601ba01e31ec5220cc706001a01ba01d001000507a101cd02000cc929ef09861ec7ffdce0bb12ab99b7d3bd08aaf4a4f7b3068eb392c6bf02e3d1b6fd9101d5b0ede4d76fe2de8a8932e787eda71ebdeb8eb10a94ceafbb0982d3f8ad0980f18af70380f1a88f0380a5d8fd01e6f7988968fbffa75e00050d8801fed58d0300090ebd01ffe7cb02b6b3a97ffb8f71b6db25e7c91ecf9716d7df0aa7f1068feb03b7fb1f000501b9013eed1ec5220cc907001a01b901cc01000607a301cd29f309861ed1dcc7f3c712b184ab929108adc7e5889f0690ac8eb0db02e4c2ccadb501d5f4e181d37086a6d08d32f79d98e31ec7c4dbd50a97ec9ec70985c3aec10983dff8f30381ebe4eb03819ffdd101e7c0d68d56000a01b90189e6a103000901b90181b39703000601b901a3eb71dae725f3cd1ecf9716defb0aab95068feb03b98717000601b901811ec5220ccd06001a01b901c501000601b901d329f909861ee0a7e8d09912b9e4d8b08f08b1c585a1c10693a1c8908502e5ecacb5eb01d6dacded8d70bbd3b993338fbd99fd1ed68b8fcb0a9cd985990989eabfdf0988869ded0383a3bff50382d7b4cf01e8aef39356000a01b9019abfff03000901b90183e4c903000601b901e0f57290f92685d31ecf9716e9e50e000701b901bad902000601b9019f1ec5220cd306001a01b901b901000605ea01d529fb09861ee5969e99df12bcda928fb908b2eee5a9f706949e86859302e6a4f78dfd01d6fcc7bbcb70cdb7dc953397c7efdb1edaf7f69d0a9ea7fcdf098ba29ae90989bdd4eb0383e0dea3038394c6f901e8d3d29556000a01bc01a088c903000901bc0184caaf03000501bc0180f5a372a2ff268bd51ecf9716edb30d8d1100050bc801bb9f02000501bc013fa91ec5220cd507001a01bc01b50101000011ab02000cdb2a8109861ef3e1bef6b112c5babfadb708b6ec85c399069793bfe4bd02e7ced796b301d7e2b4a7857182e4c59b33afe7f0f51ee9beaa930aa394e3b1098fc9ac87098de3f9e5038598b9ad0384cbfdf701e9c1ef9b60000a01bc01b0e2a703000901bc0186fbe103000501bc0181b2ad72d991269ddb1ecf9716f89d0ab6d3068feb03a3bb18000b01bc01db01001a01bc01aa01020000119902000ce52a8b09861f8c89cae68f12d485e08a8908bdbce5eda7069c81f5ae8302e9e9cccf8d01d98c94afbb71dbd9f4a533d89d9dcb1f81deabad0aab9fb98f0996dff3b90994f98cdb0387cad1930386fdd9c901eaf9caa560000501b901050bbf01cccd9903000901b9018af8df03000501b90182989373b3af26bbe51ecf97178aa30abeed068feb03a68518000b01b901e501001901b901119802000504ae010cf92a9f09861fbcd9e2c5cb12f19ca1c3ad08cadea6c1c306a5dee0c18f02ee9fb7c0c101dbdfd4c0a7738dc4d2b934a987f6f71fb29eade10abbb4e4cb09a58d829d09a3a3b2c7038caf80df038be190ed01ede980b957000a01b90184a2fd03000901b90192f2db03000501b90183e3df67bbe326f7f91ecf9717aeaf0acfa1068feb03ab9918000b01b901f901001a01b901f501010000000cff2aa509861fcba583a29d12f9fccee1ab08cedbc6dae506a8d49aa0b902efc997c8f701dcc5c1abe173c2f1bbbf34c1a7f8911fc0e4e1d70ac0a1cb9d09a9b493bb09a7c9d7c1038de6dbe9038d98c7eb01eed79dbf5d000a01bc0194fcdb03000901bc0195a402000702f401a0e967bbe32789ff1ecf9717b9990ad497068feb03acdf17000a01bc010cff02001a01bc01eb01000502f401e502000d832aa909861fd581eeb5a912ffe7c29fff08d1af86ebd106aacd968ad502f0baacf99b01dd89b4c8dd73e6ba81c334d1bda3cd1fcabeaefb0ac3bfbaa909aca3c9cf09aab8c5bd038ee198c5038e92ecbf01efa0dbc30185b0865e000504a2012498fe9d04000a01b801efd902000601b801c9c567bbe32796831ecf9717c0b50ad7bb068feb03ade317000b01b8018301001a01b801e401000609ff01852aab09861fd9f0a3feef1382dcfbffa908d2d8e6f48706abc9d3ffe302f0f2f7d1ad01ddabae979b73f89ea4c534d9c7f9ab1fcfab95cd0ac58eb1ef09addba4d909abeffcbb038f9eb6f3038ecffee901efc5bac56cf183ab5a000501b5019c9ad303000801b5010596d38d04000501b50184ddf367bbe3279c851ecf9717c4830ad98d068feb03ae17000a078e01220d8503001a01b501e10101000010bb02000d9d2ac3098613a5deb0f7a108e2cde7d98f06b79fbafd8b02f699f7f38501e0c2e1c58375cdd1c8dd35bac7fe932089c4e5a50ad8c1ccb709bef7e9d109bd8990a30394fda39b0394addae155000601b501b9b89303000501b501db98fb03001201b501d29b67bbe327e49d08000701b501ece5068feb03b4bd08000b01b5019d01001a01b501ba01000504a401b502000da12ac7098613abc9a4b5f508e5a1a7e9fb06b998b6e7a702f78b8da3a901e186d4e1ff75f19a8ee135cadda9cf20939eb2c90adbdfbbc309c1e79fe509bff7fe9f0395f7dff70395a7ffb54f000601b601daebcf03000501b601e5d8d703001101b60186faf767bbe327f0a109000701b601f089068feb03b5c108000b01b601a101001a01b601b401000804a401000da32ac9098613aebede959f08e6cb87f2b106ba94f4dcb502f7c3d7fbbb01e1a8ceb0bd7682feb1e335d2e7ffad20988b999b0addaeb38909c39efaef09c1afb59d0396b4fea50395e591df4d000501b9016eebc5ad3e9efac722eaf8c50c001201b9018fa567bbe327f6a308000701b901f1db068feb03b68308000b01b901a301001a01b901b1010103000702ee01a302000dad2ad3098613bd89fef1f108ed9be89cbf06bf83aaa5fb02f9decdb49501e2d2aeb8f376dbf3e0ed35fb9dac8320b0ab9ab50ae5b988e709cab5c2a109c8c4c8930398e7968b039896edb14f000501b5016fbf86833e9efac7238597eb0c001101b50187f58b67bbe32894ad09000601b5010af9f5068feb03b8cd09000b01b501ad01001a01b501a201020000109102000db92adf098613cecad9aded08f596a8cf8306c4ee9de4cf02fcb28dc58101e49e888fe777c6cdb2f936abddaeb720cdb882a10aef92d68b09d383e4dd09d1919287039bd6cc9f039b85dbad55000601b901a3a0b703001901b90188ef9f67bbe328b8b909000701b90183e102001101b901b901001a01b901900102000001070081108f02000dbb2ae1098613d1c0938d9708f6c088d7b906c5eadbd9dd02fcead89d9301e4c081dea577d8b1d5fb36b3e8849520d2a4e8f30af0e1cdd109d4bbbfe709d2c8c985039c93eacd039bc2edd759000501b20170b3fa9504001a01b20183cd67bbe328bebb08000701b20185b302001101b201bb01001901b201108e02000502e7010dc52aeb098613e08bb3e9e908fd90e981c706cad991a3a302ff85cdd5ed01e5e9e1e6db78b1a7858536dc9db0eb20eac4ea8d0af8eca3af09dbd2879909d9dddbfb039ec682b3039df4c9a94c000601b50187baeb03001901b50189e9b367bbe328dcc509000701b5018dcd02001101b501c501001a01b501ff010100000ff502000dcd2af3098613ebe19ae7910982b7e9a39f06cecb88f7db0380e7f8b6b501e6f1c8a0d378f8b8918d36fcc887e320fdf884d50affa881c709e1b0f3c109dfbbb7f303a0bafbeb039fe992d101badcefd571caa1e33e9efac71ca5ac8910fce79f08f291c10485aaef02b6b3a9018abaeb67bbe328f4cd1ecf9712afc10b9495068feb02e4a501d5e36ffd32f31ec5210dcd0a970a950983038101e701a5694d372321150f0b07050301130ff4010201b800430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block75 (.nil))
      28 2106 0x10302020118181670041a092603020f000910d301138f02000bf3299909861cf6f3dd85f911addf84d0af07f1f1828da105e4caac9ae502d0d0abaf8b01c9fd80b5ed69e686a8b3308bbd86dd1ceda4d0eb09cf8c9af908c4f8abff08c3a1cecd02eca88ed502ebe0c4ef01dacba2b363adecdd5f000501b7018fa49f03000901b701ddcea903000501b7018fd56baed923e4f31ecf9715bcc509e1ab068feb03a0b917000601b701bf1ec5220bf306001901b701138e0200050c90010bfb29a109861d8aadb3ac9111b9b4ebcdd707f79882aef905e8bca3ef9d02d2b2d68fd301cb84e6efe56aad97b4bb30abe7ddd51d80d7ebb309d5c7f99108cad798a708c8ffaac502ee9d888d02edd58e9701dbde9ebb63f0d3d55b000501ba01a5c6c703000901ba01e0e5c102b6b3a979e18d6bf6f123fcfb1ecf9715cafd09e7f3068feb03a2d11f000501ba013be71ec5220bfb07001a01ba01f9010005099f01dd02000c8729ad09861da7c3f4e5b511caf5c689d307ff92c2e1bd05eea797adf102d58696a0bf01ccd0c0c6d96b97f186c730dca7e0891d9de4d39f09dfa1c6b508d3a5bae308d1cbf4b902f18cbea102f0c3fc9301ddbad8c764d4ee895e000501d001c6fa8303000901d001e5c8a502b6b3a97adba16ce39524a1871ecf9715e0d109f1df068feb03a5f51f000601d001a31ec5220c8706001a01d001050de201043329071b160e0302020301010d000a04c401cf02000c8d29b309861db68f95c28711d3d5f3a7d108838fe2fadf05f19cd18d9b02d6aff6a8f501cdb6adb2936bcd9defcd30f4c7e1a31dacab879509e48ead8708d7cccc8108d5f299b302f2c499ab02f1fbb39101dea8f5cd6586fba35e000501ba01d7d3e103000901ba01e7f9d703000501ba0198ab6d99a724b38d1ecf9715ebbb09f6d5068feb03a7c717000601ba01c11ec5220c8d06001a01ba01ce01000501ba01c502000c9129b709861dbfec80d59311d9c0e6e6a50885e3a38bcb05f395ccf7b702d7a18bd99901cdfaa0cf8f6bf0e6b5d13184dd8cdf1db684d4b909e7ac9c9308dabc829508d8e187af02f3bed68702f2f5d7e501def2b3d165a8aedf5e000501ba01e2e4f503000901ba01e9c5a303000501ba01c1876dbdb324bf911ecf9715f2d709f9f9068feb03a8d317000601ba01d51ec5220c9106001a01ba01c40102000012b702000c9729bd09861dceb7a1b1e511e2a19484a30889e0c3a4ed05f68b86d6e102d8caebe1cf01cee08dbac96ca6939ed7319cfd8df91dc4cb88af09ec9982e508dee393b308dd87aca902f4f6b19102f4ad8ee301dfe0d0d765dabbf93e9efac721f3bed36c000901d001ebf6d502b6b3a97bfe916df3c524d1971ecf9715fdc109feef068feb03aaa51f000501d0013cf31ec5220c9707001a01d001b601020000060e02011a06180920012b0518010e14000701d20112a502000c9f29c509861de1f0f7d7fd11edf6fb81cb088f87c3c6c505f9fcfeab9902daad96c29701cfe7f3f4c16ceda4aadf31bda7e4f11dd7fea2f709f2d4e0fd08e4c1ffdb08e2e588a102f6ebaac902f6a1d88b01e0f3ccdf669da2f15f000501d10189e0fb03000901d101ef8ded03000501d101cfc96ebbdd24e99f1ecf97168bf90a85b7068feb03acbd17000601d1019b1ec5220c9f06001a01d101a401020000162922110402191007010f01020104021016000a07bb010ca329c909861debcde2eb8911f3e1eec09f0891db83d7b105fbf5fa95b502db9eabf2bb01d0abe791bd6d90ecf0e331cdbd90ad1de1d7f09b09f5f2d08908e7b1b5ef08e5d3f69d02f7e5e7a502f79bfcdf01e1bd8ae366bed6ad5b000501ba0194f28f03000901ba01f0d9b902b6b3a97cf8a56edfe924f5a31ecf971693950a88db068feb03adc91f000601ba01af1ec5220ca306001a01ba019b01010000128b02000cab29d109861dff87b991a111ffb7d5bdc708978283f98905ffe7f1e9ed02dd80d6d38301d1b3cdcbb56dd7fdfceb31ede7e7a51df58b8ae309fcaeaea108ed90a29708ebb1d29502f9dae0dd02f990c68701e2d086eb6781bda564000501b701ab94b703000901b701f3f0d103000501b701c9dd6fa881258dab1ecf9716a1cd0a8fa3068feb03afe117000601b701d71ec5220cab06001a01b7018a01000504c3010caf29d509861e88e4a4a4ad1285a2c8fc9b0899d5c489f50681e0edd48902ddf1ec83a701d1f7c0e8b16dfbc6c2ef31fdfd92e11dfee4d88709ffcc9dad08efffd8ab08eea0c09102fad59db902fa8aeadb01e399c4ef67a2f0e15b000501ba01b6a5cb03000901ba01f5bc9d02b6b3a97df2b96fcc8d2599af1ecf9716a8e90a92c7068feb03b0ed1f000501ba013deb1ec5220caf07001901ba0112810101000011e502000cbd29e309861eaae99ba7971299d8dd97c108a2f9e4c4ef0688c89f87eb02e0fdf6eca501d3e5948de36ef884b7fd32b6c7eaf31ea0dea6c50a8af4e29708fa85d5f108f8a4c18302fe81f1fb02fdb6eb8101e59addfd6897e4f365000501d201dda1d103000901d201fb84e703000501d20180fb70cab725c3bd1ecf9716c28b0a9e85068feb03b4d717000601d201b11ec5220cbd06001a01d201e40102000008050201022f18191813050f040401011016000701bf0111dd02000cc129e709861eb4c686baa3129fc3d0d69508a5cda4d5db068ac19af28702e1ef8c9cc901d4a987aadf6f9bccfe8132c6dd96af1eaab7f3e90a8e92d1a308fcf58c8508fb93aeff02fefcaed702feb18fd501e5e49c8168b998af3e9efac722e8b2e510fce79f08f291c104fcd0b302b6b3a97fa9d770eec325cfc11ecf9716c9a70aa1a9068feb03b5e301d5e36ffd3ec51ec5220cc10a970a950983038101e701a5694d372321150f0b070503011311dc010201b800310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block76 (.nil))
      22 1865 0xbad28d309861bccdb89f7e710c7d09fc7f10bea82bb8ee307c3bbdfe6bf05c2c5b597fb02c193f5a29501c0d8dffaf364f7d0deed2df0c7ce831bc3c4c8b50996c1c2e70892dab8a108918dca9302dbc8e88b02db84c3b101d0c5a4ed5ee5a88362000501d501ccb88103000901d501c1e3b702b6b3a973c78b67bbe32292ad1ecf9714be9b09a7f5068feb038da71f000601d501e11ec5230bad06001a01d501db01010000061001020f1e025a07140201010113000c08a501b328d909861bdba6aad4b910d0b0cce5ef0bf0a2dbb6bd07c7b8ffffe105c5baeef7a502c2bdd5aacb01c1becce6ad65acfdc7f32e88e7cf9d1bd28afcab099baea9b9089781c9bf0895b3ef8d02dd80c39502dcbbfaaf01d1b3c1f35f97b59d60000501e901dd91df03000901e901c494e903000501e901849567bbe322a4b31ecf9714c98509aceb068feb038ef917000501e90138ff1ec5230bb307001a01e901c70101000015012d03140615030e1b140803010e0000000c0715020317101d09131e0c030201011028000b06bc01bf28e509861bf8bcec8ddd10e1f1a7a1eb0bfce39c85f107cfb3c0b2a505cba5e2b5f902c59195bbb701c38aa6bda16697d799ff2eb9a7d1d11bef97e49709a587f6dd089fcfebfb089e80b98102dfeff9a902dfaae8ab01d38ffbff5ffbcfd13e9efac71ffec59b68000901c001c8f7cd02b6b3a974fea967d9bd22c8bf1ecf9714ded909b6d7068feb03929d1f000601c001bb1ec5230bbf06001a01c001a101010000148302000bc928ef09861c90e4f7fdbb10f0bcc7febd0c8798fcc88707d684a0dcb305d09497ffbf02c7ac8af49101c4b486c5d766f0ccc9892ee1dcfea71c87b7e5b109ad92ccbb08a6e6b3ad08a595cbf702e2a2918f02e1dcc3fd01d4c7d78960cf90a76a000501d4019ab08d03000901d401ccf4cb03000501d401e48f68b3db22e6c91ecf9714f0df09bef1068feb0394fb17000601d401ed1ec5230bc906001901d401148201020000053317571a061c05150311030c13000703a90113fd02000bcb28f109861c95d3adc78110f3b281dde70c89a3dcd5a507d7ae80e4e905d190d5f4cd02c7e4d5cca301c4d68094956782b0ec8b2ee9e7d4851c8ca4cc8309aee1c48108a89e8eb708a6cd82f502e2dfafbd02e299d6a701d4ecb68b60dfea8565000501bd019ff8d703000901bd01cddab102b6b3a975f8bd68c5e122eccb1ecf9714f4ad09c0c3068feb0395c11f000501bd0139f71ec5230bcb07001a01bd01fc01020000000bcf28f509861c9fb098da8d10f99cf59cbb0c8db99cefe107da81c0f5d505d389d1dee902c8d5eafcc701c599f3b19167a5f9b28f2ef9fcffc11c95fe99a709b1ffb38d08ab8dc4cb08a9bbf0f102e3d9ec9902e393fafb01d5b5f48f61819dc167000501eb01ab89eb03000901eb01cfa5fd03000501eb01a19968e9ed22f8cf1ecf9714fbc909c3e7068feb0396cd17000601eb018b1ec5230bcf06001a01eb01f1010100000218020f0602012b041916050c040101030112000000430211071503100818050a0305020e2a000b04de01d128f709861ca49ecea3d310fc92aefbe50c8fc3fcfcff07dbaba0fe8b05d4868fd3f702c98eb5d4d901c5bbecffcf67b7ddd5912f8287d59f1c9aeafff909b3ceaad308acc59fd508aaf3a7ef02e4978ac702e3d18da501d5dad3916191f79f60000501bd01b0d2b503000901bd01d08be303000501bd01b5c768fbf322fed11ecf9714ff9709c5b9068feb03979317000601bd01951ec5230bd106001a01bd01eb01000504de010bd528fb09861cadfbb9b6df1181fda2bab90c93d9bd97bb07ddfee18ef705d5ff8bbe9302c9ffcb84fd01c5ffe09ccb67dba69b952f929d80db1ca4c4cd9d09b6ec99df08afb4d5e908ade295eb02e591c7a302e4cbb1f901d6a4919561b3aadb61000501c001bbe3c903000901c001d1d7af02b6b3a976dea3699fff238ad51ecf971586b309c8dd068feb03989f1f000601c001a91ec5230bd506001a01c001df0101000013cf02000bdb298109861cbcc6da93b1118addcfd8b70c99f9ddbf9507e1fc81a89905d8f4c59dbd02cba9ab8db301c6e5cd88856890d3849b2faabd81f51cb38b819309bbd980b108b3dbe78708b288bae502e6c9a2ad02e682e8f701d792ae9b61e5b7f56a000501e101ccbda703000901e101d488e102b6b3a9779bad69d691239cdb1ecf9715919d09cdd3068feb0399f11f000501e1013ac71ec5230bdb07001a01e101ce010200000e060a09250211480e0902010c0000001b0405170712171449050a20000a01c4010be7298d09861cd9dd9bccd5119c9eaa94b30ca6ba9e8ec907e9f6c1dadd05dedfb8dc9102cdfceb9e9f01c8b1a6def968fbacd6a72fdafd84a91cd097e8ff09c5b2cdd508bcaa89c308bad584d902e9b8d8c102e8f1d6f301d8eee8a762c9d2a93e9efac720edf0e310fce79f08f291c104d8ebc502b6b3a97895c16ac2b523c0e71ecf9715a6f109d7bf068feb039d9501d5e36ffd3b831ec5230be70a970a950983038101e701a5694d372321150f0b070503011313ad010101ba00230101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block77 (.nil))
      24 2160 0x1000601d9011a9dd481a08f0fdecc80e0890b9effb7b2ab0793dcddb7a7059fc480a08303dfd592bbb924000601b501029fe6a4d6ef06000601af010182e8d6bee106000501a9013d8697a5e905006501a401270ae503001a03c501f1010bbf024ed8fc83e0ad0ae5288b098602b19ef4bd8d01b792c5f1bb5ff7b6f2a52bcdc7bfcb1a94f7d9ad08dca7f38f07df84e9b907ddc28edb02caaca39302c9ebafc901c69ac8a55a8c89cb4288edb71e8483991282b58f5a000502a101a592df02b6b3a96dea9367bbe320b9e51ecf9713bca308eced06bee102f9cf01e2c96ffd35f91ec51e0ae52b001a03b901b8010300001f02011a15020127041a0214050d01060201011800050fad010f0b071b180f0306100401021c150e0109011213000a0d8c010601f2011ac9b5e3b6850ff8ed88ba830bb1e098a9b9079fd4be838d05a8a4adbe8103e5f5b2e39302b59c94d6af02a3c6b888a501b9c48cb3e90184c2f6c9cb3c000501b6013dec8491a305001901b10107a5d0aea905000a01ac0102b79ae4e305000501a70101c8bde5f501badcefd5018fb684950f003d0198012c01001b01980116a3010b93024fdca1aaa28f0af7289d09866197bdadb72c96a7c3991ac0caf58f08eaeea78507ebfa9d9307eab4fdc902ced3b4b102ce91d4c301c8e59fb75ba2b19943000501d401b690b303000901d401aca6f502b6b3a96fa1b167bbe320eff71ecf9713dce108fbcf068feb02fec51f000501d40136d31ec51c0af707001901d4010b9101030000000b8128a709861ae1ddefa5e31087b8a996d50bbc95f8ebcf07a6a59ead9b05ad92e387c703e9b1fdcec502b7b78a8f8902a5d19895c301baedecbc9f0185bc96cfcd61f0b2dcc13ea4cee9b52cbedcefef1ad8eaf6a908f2f8fce307f390e4c507f1ca90bf02d185cc9702d0c3b09501ca9cfac15bf5f1ef7f000501c901d1fba503000901c901b0a3f302b6b3a970879767bbe3218e811ecf9713eee70983e9068feb0381a31f000601c901851ec5270b8106001a01c901fb0100050c81010b8f28b509861b83e2e6a8cd109beebdb1fb0bcae199c8a107afc9bee89505b3fa94bba903eea0b3988b02bac394f88702a8c6d1f4ed01bcdbbfe1d162ecf0d1cf2cf7a7c8811afae4c4e708fea1c1cd07fd96e28b07fbce91b102d4b2a0d902d3efb0bb01cc9e93cf5ceae6813e9efac71ef8f7ab75000901cc01b5ecbd03000501cc0195d967bbe321b88f1ecf97148889098fa7068feb03858d17000601cc01cb1ec5250b8f06001a01cc01c50101000015b702000b9328b909861b8dbfd1bbd910a1d9b0f0cf0bcef6d9e2dd07b29cfef98105b5f390a5c503efd29df69f02bbb4aaa8ab02a9b1abc6f901bd9fb2fecd6390b997d32d87bcf3bd1b84be928b0981bfb0d9088086989f07febcffad02d5acddb502d4e9d58f01cce7d1d35d8c99bd76000501cc018488bf03000901cc01b7b88903000501cc01beb567bbe321c4931ecf97148fa50992cb11000501cc019901000601cc01df1ec5250b9306001a01cc01b601000501cc01af02000b9528bb09861b92ae87859f10a4ceeacff90bd181b9effb07b3c6df81b705b6efce9ad303f0ab93a5a902bbecf580bd02a9e6d8afff01bdc1accd8b63a29dbad52d8fc7c99b1b89aaf8dd09838ea89f0881bdf3a907fff4b6ab02d5e9fbe302d5a6e7b901cd8cb0d55d9cf39b70000501c60189d18903000901c601b89def03000501c601d2e367bbe321ca951ecf971492f309949d068feb0386df17000601c601e91ec5250b9506001a01c601ae0102000015a102000b9928bf09861b9c8af298ab10aab9de8ecd0bd596fa8ab707b69a9f92a305b8e8ca84ef03f1dcfe83bd02bcde8ab0e101be859fea8763c5e680d92d9fdcf4d71b9384c6810986ac97ab0884ada9bd0882e3a4a702d6e4b8bf02d6a18c8d01cdd5eed95dbea6d770000501de0194e29d03000901de01b9e9bb02b6b3a971fbbf67bbe321d6991ecf97149a8f0997c1068feb0387eb1f000501de0137fd1ec5240b9907001a01de01a001000501de011449011802470118241117080108040f000801f201158b02000b9f28c509861baad692f4fd10b39a8baccb0bdbb79ab29107ba97bfabc505bbde83e49903f3e7de90db02be87eab99701beeb8cd5c163fb92e9df2db7fcf5f11ba1caf9f7098b98fdfd0888d4badb088789c9a102d89c93c902d7d8c38b01cec48bdf5df0b3f16b000501f101a5bbfb03000901f101bc9aed02b6b3a972b8c967bbe321e89f1ecf9714a4f9099cb7068feb0389bd1f000601f1019b1ec5240b9f06001901f101158a010200000118152a0403021205140207090704150005140112031503172706032c050e01050103011011000b028b01a728cd09861bbe8fe99b9510beeff2a9f30be3e29ae78907bfbebfcd9d05bfcffbb8d103f6cbb3cd8302bfea9599df01bff2f38fb964c2a3f5e72dd8a7cce91bb4fe94bf0991d4dc95088eb3a783088ce7a59902da918d8102d9cd8cb301cfd787e75eb39ae9660005028b01bbdea3030009028b01bfb285030005028b018a8167bbe32280a71ecf9714b3b109a2ff068feb038bd5170006028b01c31ec5240ba706001a028b01ef01010000130104051315022e0201162601060101030112000000090d2b0d15440102010f09010c2800071c0101040301010f050418483e0703181206130104011415000a01ca010bab28d109861bc7ecd4aea110c4dae5e8c70be7f7db81c507c291ffde8905c1c8f7a2ed03f7fd9eab9702c0dbaaca8301c0b6e6acb564e5ecbbeb2de8bcf8a51bbed7e1e30994f2cba10891a2dd97088fd6939502db8bc9dd02dac7b18701d0a0c5eb5ed4cea53e9efac71fc6efb710fce79f08f291c104c0fdd102b6b3a973b2dd67bbe3228cab1ecf9714bacd09a6a3068feb038ce101d5e36ffd38d71ec5240bab0a970a950983038101e701a5694d372321150f0b070503011314e1010101c000270101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 173 0x10830200050601f70100052101ef02210116082c09080205042c031004010110050fed1600054101e70100050601df0100050601c90100050601c10100050601bb0100050601b90100050601ab0100051d019f02061328310602042f100104010c050f9d020300000f91020100000f891e00050601f70100050601e90100052101e3021b140d141105012805040c030105030110050ee1020300000edf020100000edd02012400450101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1301component_03Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block79 (.nil))
      35 203 0x11e70200052101df02052a022906011810080c010207010101100511dd0203000011d31c00050601cf0100050601c90100050601bd0100050601b90100050601ad02010000119b0700050601f70100050601ed0100050601e70100050601e30100050601bd0100050601b70100053f01b5020101040500070101011c0c36023001b4070402140510b30f00051901a5020e010202011811057a172c0713040e0510a3020300001093020100001091020203011005042f01090807152c080e05108f02033500430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block80 (.nil))
      36 282 0x14a5020803011807220604601101061614060d0b0115000545011487020100001481020634041411020203110715020e060101011a000501880113fd0203000013f50800052001ef02150402011817190e031c1703010d01050204121500052401e30100050601d30201000013b10206181105020414110711210a010503041005020000139102051006470401151b0210030101020e05138f3200052b01fd0100050601df0100052501d1020f070201160215020110081601190e0c14010101140512cf1a00052701c70100050601bb0100053a01a7021c061220180f071a0f090d0206010201100512a516000519019f02264d020219041103020a020208010e05129d02030000128d02010000128502012200450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,true⟩,⟨1303,2,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block81 (.nil))
      36 408 0x1a87020315031c020d061706190e0705170e051a830218021712070e1f03181106030a010104060112051a810205000019bb021e041301051614050211041a1306020c0308120519b9020601011702120711040311072f01020a010103050201160504000019af02010000198b0208081a0e0502010211010402782e0202040602080201160519890203000017d502041c1a290601461a0e07291b1c1b0d05040301a10005470117b702010000179b02060201020201010e046006410402010e382606040201160517990203000016f70201000016a902100901120419012904020f05041b0a010b01120502000015ff4900050601c90100050601bb0100050601b30100050601a502010000158f021a05180422080101182509030c05158b0203000014f3020301050f081901181302020f0a24010503020101140502000014e5021d04030f0702170112190401171b0f010403120514e302010403180e0a020c0a3047011205190e0902120504000014df0201000014cb0246021818210802050f0107011a0c0a01100514c90203018800450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1303,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 179 0x10830200050601f70100051f01ef020c1d140b0b025f172f0303070e010e050fed1400054901e70100050601df0100050601c90100050601c10100050601bb0100050601b90100050601ab01000525019f0206080b01180b01102c180b0c041010000501010114050f9d020300000f91020100000f891100050601f70100050601e90100052101e3020f010114071817015c1701102312020610050ee1020300000edf020100000edd02012400450101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1303,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block83 (.nil))
      35 193 0x11e70200051f01df020b01113001065e130502390d02010e0511dd0203000011d31a00050601cf0100050601c90100050601bd0100050601b90100050601ad02010000119b0700050601f70100050601ed0100050601e70100050601e30100050601bd0100050601b70100053901b5021428251101040101131c110303010101100510b31600051801a5020c01012e018f02010b27080c030c0510a3020300001093020100001091020d340f22010b0e2e01020a05108f02033000430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1303,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block84 (.nil))
      36 261 0x14a502040805043212051a1701210a021000063d0114870201000014810208050104200b01290601160221010807100513fd0203000013f52300051c01ef02710104012d1c0a0701171f090c041000062201e30100050601d30201000013b1023701300b061d06110507070206010e05020000139102010414060412022f1918021003040e05138f3000052701fd0100050601df0100052101d1020a320b01041017020101191109110204100512cf1600052501c70100050601bb0100053a01a702041a16022904020b0b1b090906010e0512a51400051b019f0224160c010116150202013002080704041005129d02030000128d02010000128502012400450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,2,true⟩,⟨1303,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block85 (.nil))
      36 396 0x1a87020c070601151419170501190a0b03020e080112051a8302020b0817180716170102180207010705020112051a810205000019bb0212170106180a09030211052b070208060801120519b9020a08180611070a0b0113040201181106010207010e01160504000019af02010000198b02040803140729015e1d022b0402020c020207120519890203000017d50212210301010a0e161311260207090601100502000017b702010000179b020c07051802220d011302023b0e010e0517990203000016f70201000016a9020c1a170114150303190b0f070c040e0502000015ff01e100050601c90100050601bb0100050601b30100050601a502010000158f021301051917230b14041a01090106010402021205158b0203000014f3020a070402230d011615020219120501090d03120502000014e502071818180a0901043208020401060101100514e302120a0418180a0e0a1a0c15020307010606010101140504000014df0201000014cb0206121d0b0c020d041905120702170e0514c90203018a00450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1301component_03Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block78 (.cons rankEight1155Head1301component_03Block82 (.cons rankEight1155Head1301component_03Block86 (.nil))))
      20 8203 0x40210051c14052d1d0b0106010201130007378c0106010401011106041104030e3a4830020a0507011415000936f2011a81021401010210300e01010d0b0105030e0519fb0210010a0303120b1201100e0222000605c90119f70202010b130c0106382711090102021100056b01f102070300052c98010f02010901061e0f05060603120519eb020e02010d02011a160904031008020502100519e5020b03010c06100d100309061132000522f30104120519e3020d0201021d0e10110113060107010e0519c702040b1201091403100f010a240005069201100519bb02040501020e0e020c00050fe1010d0302080502120519b9020e050d0e000510bf010f10120102060107000502ba0119b5020a3f062e1361060519b302010e02020d010901060d13100206021d000504fb01199d020202020c340e220b131f0b04040f0e0519950203010f050e2009040112020701070e0519910212040c060d0203100e0d031f01010e051989020b05010901050e030e022a0509090e0519834e00050edd012b440201090125130d020e0518f70204041b040102025d0110021601040103100518f302460402020b012a000504cd01100a05110206010503140518ed0202010901260d020307061108020301011e00051701e1020a04030102090115111207070a0610000604f20118df020a01010313100f1a100103040c0518db0212060a0301050d0e260c08090c0518c1020a100f04110f02010f030e0a06010e0518b1021009010f04132002060205020c0518af022b0501010f010b020201090712040358000506e10118a5021104000613da01200a040f020108080110051891024a03010408040b15000626ed01012002070105021405188b020b080c0b0113030d050c0210180006078f0118870205040206000524ee012d01014128181001100517fb022604060a0402101906010a040212040301051f0005018901f5021a1404000672010720020b01030e0517e9020202110b150a07092014000563010e0517e102020b031a043e0d070d02011208070e0517dd020d026a07020d010916020a0517cf0202040d03020e0a3e1101060d1c080e0517cb020301020d056703020202180602080601100517c3020404080401011009070906010e1a01015f00060ec70117b9020d02030c020f0a01060904031d01041200050cdd0117b7020211020b021109060109070f0108021200050fa601179b02100f040e0d0309100719030202010e051799020e02020c203f0e12130a02030c05179302020804120e020e024d031009073400050ceb011205178d020e1012080441070404020f0a0906050410051789020604011d000504880129172d050e29070f0800056f01fb020b0f070d01021009070d01020907020404130005079e01160516ef02010905020a050110090702080f0709010403120516e5020c04032f0a20170e20111e030d040e0516dd2e000505bd0125023f0c03020917020f0e0516d70210010f0a07021707100d0201080204011f00051701d1020d030a030309060a100402010a16020d0101120516c7020b020e020110020c0240020c020d0201102a000513d10116bf020504000521a801330c0101020c2b070a33010202080601160516ad022d01040e19000706d8010d0201100209020202140516a9020604080e090601021706010a0311020206070101140516a30209140110020e3f031c020907020606031005169b0220070d0201400905021a150f0f0c050310051695020902020f02320e22070104020a061f1b060112051691021620020a06050404030914037400060bd5011683021203011220050405040b01010a090609100515f3020421011005041e000506a20109010404070500060ef60115f1020b05030e101504010401010d011a010613000501fb01ed020b06020e0d07000520ea0105040601021e1001120515e702010e00061bf1010c022f010a04022a040101020e2a061001180515e502150104180204100504060109041524000604e80115d902420803130d01020a060f010f010d0302070102020102160515cf02030b0102200e0f25000503bf01020e08010107120515c10a000506dc010d031d0c0104020d03020b04100515bd020810060e120d020307110e02031e000505bc0115b5020b0102022804024904010f130f000605e80115ab021b02011a0202410a060e061a03010e0515a902080301020f1b460905040c0b010610011005159f02420b02030e10020e101d0201020839000616cf011599020803010e040208080e3f0a0512100a071005159702020202050c2b0106020b01310148050410051593020b0201021b02011d3500070a9701050bc901158b02080501120b02011d02011a05010a05021005158502031e020b0d040f010f02011002060108100515812c000502cd0132070110350f021f190900050dbf0114ff02080402091403024a0d03010112021b04100514fb0208030101090106130e3f0a10011303020e01120514f5020c010a061d024b061001090908070e0514ef41000514bc011a07020804410a040d0402190c00054101e702090106200d320800050391010a16091604000513af0114e30208041210520701060a04110908010e0514e102010301023a0401010a2f072e0b050225000507eb0114d7020803021e03020e020c0101090114020f0101120514c919000717e3010d03204e020a0f050a010404120514bd02420c020a060d02010a080c0101020d010907092400050acd0114b9020a080204100904031d030a180710000506f60114b102010400051ca701070f010a04420d0102022b04120514a1020a0b13092201010309010610090403011005149f02420b1c04011f020b0609040102020735000508e901149302010102030f11020c441d0b1501010e0513fd02050f02110a05011d00050a99010d1a0701100513f70202021011040845030b050a0103101001100513f5020a0c0c05010f2400051ad801020e18010400050fd80113ef020a0c01010a060d1c0502120c040b0301100513eb02040b02010d01020f0119060a070e26000517e5010508c30113e3020308161019010301010e010b0705041200062c01d90202080401031b1c070a000503f001065601c702420d11020d011009060110100e000818f00113ad02020201020e0f030f013f0a07020e1d04100513a9020c07090220090105010d011208020601100513a3020704013f112b0502101811090b0201011005139b020a0b130d031207070a041101050406021005138f020c0c060f010a04040707020b020110090168000501d1011389020302010a0105016905020f0110080112000501e8011385020a3c02020704010c03020a0709080e0512f702030b031901140b0202020122082300050bf10112f102000505010809bf013901063d020139190807160512eb02020805011904131600050d8a01010414070701120512df02020b020119170904111400050cf3010b01000503a50112d9021c0b071007020402100a0c0e00050dc101054901d5020b03191706000510a501030d02000515bf0102020102140512cf02121b030906010910040310090105010208040201140512cd020a0b1c0402011904020a10040b0330000606d60112c9020b0203080f070a0f06010d030f0307010502120512c3020308030211190c0405020a1e08010e0512b502020804021f01100504070905020d3b000502bd0103140512af020a08041f050e0504050b06010d03080216000605b10112ab0203080402101015040501010e0b0907010304120512a5020c010b061f01050404010f03090728000509f80104140512a3020503020f1f030a030210110802070e05129d0201260e0d031b1008080512870226000501b1010d030e10011a0705040701100512850204060e251037171f0d1103010c0511f902110502020c121f010d031002030401033100055c01f5020d0403020e0f01091103010110010f030b010201140511ef0204010428130c04030c0301050428000506d60111e902000510e3010d032905011129070a1620090701120511e10201040b060110100b02020f02190101020301120511dd0205020402031d01020d40030e0f0112060801120511db020a0402010a060f11020b020e110205040107120511cb0207040201095d000547010c42020c0408061f0101140511c30211010401111015000515a501030907030005119b0103140511bf0209011609150d0301011018090c0511bd020701060a05011a064901040210021d02100511ad020711042f000506d4014907150b08090e0511a50201030d0f060f0210091006010b180005159c01119f02090106020e090402011d030e020a030201111205119b0204030d1d050a0402011907020304040410051183022f000509f90107100d02311f01020d11020807120510f1020103020102280f19000502f301100504010601120510e90204030d000512d0010f17381502010226050202120510df0204020a07120e09020212190701010e0510dd220006038b010e0c070f01400d0c01160901050d00057d01d90211050b05020d03190601090601100302031300070bc30110d30204030905021f0a04100c070b02040e0510d1020204050210220e102d02010208050130020601010502160510c130000507ad010210100a040230120d010d020a0708020601160510bf02110103031904030f0a06011009040326000702f90110b3020402020c010402100e023f030b02030c1211120510a9020501010a040209070a0424000502be0109070909070701160510a7020b05020a161504050210120602011a000607f30110a3020a1402100e0309000501e9012503010107100510a102110105011f01021304040c04100b040201021205109502020301010126000604ae01301029010402022c0c0402090c000501b4011c05108f0211010301010f02120e0504040c07090401020d01010216051085020402030e0e1704020213020804070405020112050ff7020a010313020c02020c07040410030d03080912050fed020901040101120c020905070406110e1310050feb6200070fdd0110012d05300704110218180b00050dea010fe10202010500090b84013d020101320601030800050f9d01022d0c0403011e050fdb02490719060102080613000505d2011e0208040400070bcc010fd3020901041b07090c03010402210901110005019801cf0202000510ab0105020e0704060110020e0a030c00050bf5010fcd0204050500050bb10101020e301207040201100a040f020216050fc9020a07190418000535010511a701190401020801040700050d93010fc30203030101020201210e024a050b1402020614000506b6010fbb0206011d010101020b01050d000504e7010d0c04020214050fb50900050988010412290510422d01020a060110050f9f020501110f0b050103021a00050a9f011604060a070114050f9d0a00067301100a04022901061807010110050f8d020701041f02012e020208030c0101020410050f8b0206070403100a05011c2e000504f1010207060300050caa0116050ef902030707020c0f021e02011a0e010413000509fb01050ef3020304020201021d020e02430e020e0d030f0212050eed1a00050192010209010429040203100a06050301070114050ee1020a07040201120b020a01110121000505c3010d01010109070118050ed7020307010412020e201208030307011a000607c90114050ed5020701060e040e1d0201100208030104030401060114050ed102070501130d0f020e01110905010109042e000501a101cf020704031002101e0f0a01050b06010e050ecb02030704010c0609070d030b0202110e0205030104030116050ec5020a07020201120904230f0109060a070110050eb70201020404020a04036504042b170306540005059a010ea702010203060005028401320b03102504050101202805020216050e9f0202040103010121480a0813050e09060210050e930228000509e101021d01030a43020d110f0e030112050e89020405010e03100a060b020309070e0101100112050dfd02041611100f130902030733000602ee010501b301fb01000a09ae0140092a02040104010b043a080116050df7020404021001101007041b000805a1010901030e04000508d7010df10205040501010917100a0501100a0501020604020117000502bc01df02040710020e100d02011a03010409021100063201d901000504ce01021c0c03000503eb010e0d030701010207000506cf010dd3021f2004102c10070e0b05023009010302010112050dcd19000506dd010b16120c010e130302030105010212050dc5020504040f040b15020d1a0c0407010e050dbb020527000604e30102020c0202050402031911060114050db90202041400050181010e030f10013f060405010110021704020218050dad0204071e021009011d000506a701010f07080106010114050da30204020203201009010102010f010407070801040414050da1020604040201100d02011904010116040703020439000702ff011a050d9d04000906e10110260303000503a2012301020304000601fd0111200a0e0104030122050d850201020f0005018a01130c11400e0201101206010402010116050d830214000558011901140a01030600060987010106020101020203011a050cff0204040233051300050198011b01000503ee01020212050cf906000503d70102100d010c0b040202030f03160912050ce5020d04020202110a04020f1d00050487010112070e0405000501a201db020d0404120b0f040305030103020116040f0912050cd5020d040403020d111521000502b9011b0d01070112050cd309000801b0011d010209073f0a0401010e13020601070118050ccd02090404020a260105020220000505d7010e0a06100114050cc902010202010e00060784010b28010204061001220102040403022625021200057a01c70245041403020e0e070a000704aa01020e0f010b020416050cc102010204010303020806221600051caa0130010204060110300a06011a050cbd0204040211100d05030219000501010503ed01050218010818050caf02010b00062c0105040722010204010f0106220102040501300f0b0601011e050cab020d04010302011010100302040329000506b301020b130116050ca302010204100704050401020f400a0402111e0312050c9f1f000508010d0115020404031005040c040c000604d10116050c9702040401040b031010030e000503c601030d031004000545010218050c910205040209000503a601100a060304000503a8010506c6010f01090107011c050c8d0a000504e801121103020405000502a60112190202010114050c870205040401011001090702080603020404030f010b0203080918050bfb27000549010a14010111380d04040201021b030b02030116050bf302060a20040c072904020a050b140c041309152900056801e7020604040101030b031012010d000503890101100a03000703bf011a050bdb02030405010b18150c000501f60111080601010d030114050bd5020304152211000504b00109041305030106010112050bd10242030404031010100d030a061a000537010e010214050bcf020203040401011110021503010202010d0c06010805021e000501cb01cb0203030406101110070402020d0005019101020107030102030118050bc90201020f000503d30111100d024004020405010119040201050407011a050bbf17000546010501d9010906010f500406000702b4010a06010d030d02021e050bb3020101040302010d141020091007010e050bad020204160e1a2500050289010a050109040006018101060216050bab02020409000502c0011f011703000501d9010a0709020208020208000501ec011c050ba7020b020402020101030b2e0f000602b201180402000602a90118050b9f020204050b0502100912020d061009070110050b99020302041034010f0102090202050f0e050b950202040302010a0402110f01100d0c073c00056b01070116050b93020302040202020e0c06011712000601cf01110d02011116050b8f020204051223040402200a011500055a0110050b8102430204070d12010f010902020319010602010204060216050af7020b020410032409030101010a1403090810050ae50201020301023a000578010205041004450102040201010101260404041c050add0201020202010102070b060404030e3a0a010204041201090c04081a050ad7020401010101100e030902024e020101011010011014050ad10201010f01012d102c0202010101093701070912050aaf021d6700060d01070d0a030400050101010f010904050005260104081c050aa9020d03050406016009010510010107010810050aa70203fd00000103010101022902030101020c01a82102100000000a032309191602150101012402010501030147000812a001020101010f0501041302031402025422340c0605140000001800060edd010707bb010602a6011986f584b8950f849382d4f30adeb294988912000c02940103ca90dc8883060006028e010292f0b79eb50600060288017cf8f699bb0500050283013aa7aed09305001901fe010503d4010a01f9010503d4010501f40101bd82ae8505000703d4019ca0a5018781d7df08000603d40186abe955f5b7eb07000503d4018d97cd3f80e4d707000503d40189b5b72d80c7f507000503d401d7b9a31cd1e7f90700050af00185d3a103003401b301390aa703001a03d001b5010cdb024b94df8da8bf0aa727cd098606eacebbb29d0581b180f1d102a3c4e990df01aef68bf0b95bd092b4e729d2fcdde918fecaebbf08aa98f99507b2c5e28307b18be69902bbc1f68102bb83f7b301bda7c6e75686abe93f8d97cd1cd7b9a3119aef950981f18b048cbf8502bad98368f38168deb35cfdf51effa71ecf9712ccb108b9ff0699bb02e8d501d8b36ffd33c31ec5210aa70199001a03d001da010300000006000602a201198be3ba81db0f8788bcb49d0ae0bcf4a5a712000c02900103cae9d1b78d060006028a010293a5e487bb0600060284017d91969ad505000501ff013ab2d794fd05001901fa0105079c010a01f50105079c010501f00101bda785eb050006079c0187b6bfcb01879bf1f1090005079c01569785c756868ea554f0849b3f99b7a33f8d81f93e9efac72d9295992d89a5fb2cbad7c51cdd81ed1cd7afb71ca5ac8930003401b301380aa903001a03a301a9010cd5024ba3aaae85910aa927cf098606ebf89bbad30582adbee6df02a3fdb3e8f101af9885bef75be1f6d7e929db87b3c71983b7d29108abe7f0db07b3fdbd8d07b2c39d9702bbff94af02bbc189dd01bdcca5e9569785c73f99b7a31cdd81ed119e9adb0983d185048da4eb02bb968d6987af68f2dd5d8ffb1f85a91ecf9712cfff08bbd1069ad502e99b01d8dd6ffd33cd1ec5210aa90199001a03a301d40103000002040103130201307a13011c020a0c011016000a03b1010601db01199aaedadead0f8fe8e9d29b0ae6dd94cd8112000c01c90103ccf4b1c4ab06000601c3010294c5eac2cd06000601bd017dd9f69ea305000501b8013ad4d0e3bb05006801b3012801001b01b3011985010cc7024bcf8c909b870aaf27d5098606eff5bbd3f50585a2f8c68902a5a793f1a701affdf2aab15c97a3c0ef29f3a7b4e11991fe868708b0d4d7ad07b8a4ceab07b6e9c29102bdb6efb902bcf8c0db01bebac2ef56c992e13fbe96a51ceddbcb11a89dad0988f0f3048fd69d02bccdab69c4b969afdb5dc68d1f97af1ecf9712dae908c0c7069ea302eaed01d9db6ffd33eb1ec5210aaf019a001902ce010cc201030000313105010f02180118020b0a01010e0000000e1f1919141404200c0503020c25000a0ac8010602bc0119ed83e9c0d30fc1b5bfa6e50b8a93f6adff0786bb9ce38b18000602a40103d8dbfce4d5060006029e01029bd0e4bcb30600060298010180f696b2dd0600050292013c9581f5c5050019028d010503eb010a0288010503eb010502830101c384e1e30500060792018bc3b1c3018ba7fcd90185b086cf58e5889f58d3cfad54f0849b418eb0db4181cba13e9efac72ec190c12eb7fef32cbad7c51dccadb51dc6c58f1ca5ac891bf3f0a71beeb2c546003401be013a0ad103001a03a301cf0101020417090502030b32190103030d13100112054dc78bbcc1f90ad127f709860595e7958cf702ace989cbd901b4bf85e0cf5ec5cc94912afcdce69f19e4b7d6f908cc92c7d307d0d7dad507cf97e8ef02c5c7f3c702c587f8a501c3ab929158e5889f418eb0db1dccadb511e181d309a6d08d05d4a2b502c4dbd56c9ec76c89a55ff8f31ffdd11ecf9713989708dcb906b2dd02f49301dfa56ffd35951ec5200ad101a4001a038f01e7010300000107008117b302000d000601e30119fbcf8a9da50fca95ecc4e30b90b496d5d9078ab8bcfcad18000601cb0103dae6dcf1f306000601c501029cf0eaf7c506000601bf010181bef6b6ab06000501b9013cb6fbc48305001901b4010503a7010a01af010503a7014201aa01290ad703001a03bb01b2010bdb024df2ed9ed7ef0ad727fd09860598dcceeca102ae92e9d48f01b5a4f2cc895efaf8fd972b94fce7b919f2fe8aef08d0ffaea507d4feebf307d3be8de902c6ffced102c6bfafa301c499af97599795b941b38fdd1ddd879311eb84a56000050291019fca9502b6b3a96cdbd167bbe3208fd71ecf9713a38108e1af06b6ab02f5e501e0a36ffd35b31ec51f0ad72b001a03ce01d901040000080218180e0a0f020204012e0214010101021218000903b90117970200040006028a011a8a9aaaf9f70fd2f699e2e10b96d4b6fdb3078eb5dd95cf18000601f20103dcf1bcff9106000601ec01029e90f1b2d706000601e601018287d6b9f906000501e0013cd8f592c105001901db0107a5d0aea905000a01d60102b79ae4e305000501d10101c4e0f0c701badcefd5018ce0eda7018cc599c514003d01bd012d01001b01bd0117960101020407020d0a040e430b0501010e020d03030e14054e9ecf80ede50add28830986059bd288cbcb02afbcc9dcc501b68adfb7c35fb0a5e69d2bad9ce8d31a81c4bee508d5ec94f707d9a5fd9107d7e4b2e302c8b7a9db02c7f6e6a101c587cc9d59c9a2d341d7eedf1dede0f111f586f708f291c104a1fbc702b6b3a96d98db67bbe320a1dd1ecf9713adeb08e6a506b9f902f7b701e1a16ffd35d11ec51f0add0a970a950983038101e701a5694d372321150f0b07050301130bcb010401c1001f0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1301component_03Block88 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1301component_03Block87 (.cons rankEight1155Head1301component_03Block73 (.cons rankEight1155Head1301component_03Block59 (.cons (rankEight1155Head1301component_03Block46 hcut01) (.cons rankEight1155Head1301component_03Block45 (.cons rankEight1155Head1301component_03Block44 (.nil)))))))
    32 216 0x18a30200050601f90201000016dd0204042f1f170111041704020708080e0502000016c10212081c1901120611070a0c13040508080601120516bf02030000169f020b302c050a0e0c17010f0a05169b0203000015d50201000015af0211050d2202191701170118090903016500053a0115ab0200051701fd0266020a0c01050e06150201190c0514fb1200052301ed0201000014e7020b0a332d0101121c02010901060105010101120514e31e00051b01d90219230d0a091a01010118170102140102100514d70203000014c502011e003d0101000100
    (by decide) ⟨651, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1301component_03_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1301,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1301component_03Block88 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H3_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] 1369 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1301,1,false)] 1303 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1301component_03_closed hcut01)
