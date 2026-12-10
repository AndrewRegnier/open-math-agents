import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1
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
  private theorem rankEight1155Head1193component_19Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1995,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2223 0x505ba019b02000fcd2bc509860980e0eccfe106cdadb687a50380a0a49acb01e6c6c8f6ad78e1f5b7f336f2a9df9d20f7e5ecab0afda1f9b90ad0c0c2b33a000701ac01c0969102908cf3d701c2ade4f55ad9d19d11000501ac01dea1e503000501ac019fb5f703c4a9b307000601ac01e3915a899d2ef6cd1d88d5148ea109b1a911000a01ac019b01000601ac01cd01001a01ac019a01000602db01cf2bc709860981f4cfe1ab06ce99e594970380d1c5a0b901e6e48ff9ef78f1b382f136f9aebbbf20fc82a3d90afed68bf30ad1eef6b136000601af01c5faa7bb0290afe4bd01c2c6da875ae5a1bf12000501af01e1b7d703000501af01a0bd9d03c4e3b107000501af0196f6bb5a899d2efccf1d88d51490eb09b2c312000a01af01a901000601af01cf01001a01af019701010000119302000fd32bcb098609849c9684bf06cff2c3adfb0381b487ac9501e79f9e80f37990ae98ed3787b7f4832184bb92b50b81beb0e70ad4cbdead40000601ac01c6eeca8f0290f5c68901c2f8c4ab5afcc28312000501ac01e7e3bb03000501ac01a2cbe903c5d7ad07000601ac019d8f5a899d2f88d31d88d51495ff09b4f711000a01ac01c501000601ac01d301001a01ac01920100050ffb010fdb2bd309860988eba2cae706d3a3ffe1c30382f98bc3cd01e895ba8efb79cea4c4e537a3cae58b2195acefed0b878efacf0ada85aea537000601b301c8d78fb702928189a101c3dc98f35bab838b12000501b301f4bb830ee3c1e108a6e98103c7bfa50f000501b30197eab75a899d2fa0db1d88d514a0a709b9df12000901b3016dfd02000601b301db01001a01b301890101000001070081118302000fe12bd90986098ca6cbffc506d5e98d889903848ceed59701e8ee8f99c179fcdda5df37b8d8f9f121a28295f70b8babb1fd0ade90ca9f44000601a901ca85c3b50292e9dbd301c4a6f8a95bcdf3f13697c6b918fdfcd911eca29b08a9fef322000901a90198a4b55a899d2fb2e11d88d514a88509bdad12000a01a9010505fc01200fe103001901a901118202000501a901f702000feb2be3098606da86f8c8d303868393f2bd01ea81f2ab8b7aca919cd537dbf0c79b21b790aadd0b92b08e9f0ae4f8ce9534000701a901a89a870294988fd101c5a3c2835c88859b11000501a9018dea9311f7cbe908afa3b10b000a01a90185875a899d2fd0eb1d88d514b4f709c3af11000a01a901ed01000601a901eb01001a01a901f6010005079601f502000fed2be5098606daf3a7d5c50386b4b4f8ab01ea9fb9aecd7ad9cee7d337e2f5a3bd21bbace28b0b93e4a0d90ae6a7829334000601d401cce2abb10294bb80b701c5bcb7955c93d5bd12000501d40191808511f9eddf08b0aad70b000a01d40198b15a899d2fd6ed1d88d514b7c109c4c911000901d4016efb02000601d401ed01001a01d401f4010200001b020106181305061112010303181305050112011400000066020f0106421502041530010c2a000a01d6010ff72bef098606df919395ff0388aada95d101ebb39cc0977ba782dec938868cf0e721d0baf6f10b9ae8fcfb0aed8f868931000601d601cf8582830295e9b4b501c6b980ef5ccde6e712000501d601a0edbf128597ad08b5cf950b000901d60199f9835a899d2ff4f71d88d514c4b309cacb12000901d6016fc102000501d6010ff702001a01d601e901010000240f0306201011040101181903120101010112000000100102260a171804151d050e01010301102c000a08cd0110852bfd098606e587dcf09d038b83c1bed301ed828dd8e57c93b1ebbb38b7adf6d521ee81fab30ba4d5fe910af6d3f1fb31000601a001d29bfba90297ddc9ff01c7e7b4ed0e000901a001b786dd129584e708bd829f0b000a01a00180a95a899d309f851d88d514d6b909d38111000501a0019f01000601a001a91cff1f108506001a01a001d90101000000108f2c870986038cf9e6dbf901ee95f0eaaf7ce0e5e2b138dac5c3ff2283908f990babdadab30afdbbf5f131000601a301d4bed1fb02998bfdfd01c8e3fec70e000901a301c6f49712a0aeb508c2a6dd0b000901a3019be0fb5a899d30bd8f1d8b8914e3ab09d98305e89102d2bb18000601a301ad1cff1e108f06001a01a301cf0101000010c9020010952c8d0986038e8dc9edc301eeeec5f4f57d8f9ec3ab38efd3d8e5228fe5b5a30baff791e10b81c791eb340006019d01d5ed85f90299f4d0af01c9aeddfd0e0009019d01d0b5ed12a7949708c5bccf0b0009019d019c9af95a899d30cf951d95f314eb8909dcd105e89102d3b9180006019d01bf1cff1e109506001a019d01c8010005019d01bd020010a12c99098601f09ff08a817dec90859f3999f082b122a99081b70bb8b080bd0b89ddc9df280006019701d8c9edf5029bc5f59301cac49ce90e0009019701e3b99912b4dfdb08cbe8b30b000a0197018ef55a899d30f3a11dabc714fac509e3ed110005019701b5010006019701e31cff1d10a106001a019701bc010005019701bb020010a32c9b09867dfbcdd09d39a0f4ded322adacb8e50bb9e492f70b8b8bfddd22000701970183ff9f029be8e5f901cadd91fb0d0009019701e6cf8b12b781d108ccefd90b000a019701a29f5a899d30f9a31daf9514fd8f09e58705e89102d5df170006019701e91cff1c10a306001a019701ba010005019701b7020010a72c9f09867e9ac8e69939aefe979722b5e5a7c10bbcccb7eb0b8de8e5d9220006019201d9f8a1f3029caec7c501cb8efc9f0e0009019201ecfaef12bbc5bd08cefea50b000a019201c8f35a899d3185a71db6b11582a309e7bb110005019201b3010006019201f51cff1c10a706001a019201b60102000010b5020010a92ca1098639b682f3b922ba81deef0bbe80caa50b8f9799d706ace1a0d703dab2b39d029cd1b8ab01cba7f1b1748df2b13697c6b919f090e112bde7b308d085cb04f6c0cb028e9bd7019ddc9d5a899d318ba91db9ff1584ed09e8d505e89102d6dd01caf96aa730fb1cff1b10a909d509a90983038101e701a5694d372321150f0b070503011310b40102019500350101000100
      (by decide) ⟨997, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block0 (.nil))
      35 2508 0xecb2ac309861eefcfc2c6ff12c2fcc1c49908b5dbc0d9970696a9c0c1b302e79ec09ddd01d7c5c091eb70f3d2adf533a8f6f1fb1ee5adddfd0aa1e4c9ff09f7f88fb544000601b501a7fdafe704000601b501b5daa6e354e5effb08000901b501f797ad03000d01b5018cfae75a899d2befcb1d88d512e6d708e38f12000f01b501220ecb03001a01b501d101000508be01cb02000ecf2ac7098612c886dc91c508b88386fcab0698829edb9702e88182a9b901d880ce98ef7192cdc3f133b780aabf1eede6ccd90aa4cceef309fad4f7b140000601b601a8f1d2bb04000701b6018c918754fd90bf07000901b601fbc6c903000e01b601a1bb5a899d2bfbcf1d88d512ebeb08e5c311001101b601cf01001a01b601ca01000a05d301d12ac9098612cacbe9b89b08b996ea8df50698eecde88902e8b2a3afa701d89e959cb171a28b8eef33be8586e11ef28384870aa68181ad09fc83abaf3c000601b201a9abe3e504000701b201a586995588e0e107000801b2010ffdde9707dee5bf08000a01b201b4e55a899d2c81d11d88d512eeb508e6dd11001101b201d101001a01b201c701000601b201d52acd098612cfd68485c708bbbeb0b189069ac7ac81ed02e994e5bb8301d8d9a3a3b571c186a4eb33cc8ebfa51efabbf2e30aa8e9a6a109fee093ab3c000701b201a086b903000701b201d6f0bd55a081a507000901b201828db307e0808f07000a01b201dbb95a899d2c8dd51d88d512f3c908e99111001101b201d501001a01b201c101000509f2010ed72acf098612d29b91ac9d08bcd293c2d3069bb3db8edf02e9c686c0f101d8f6eaa6f771d0c3efe933d3939bc71efed8aa910aaa9db8db0a808ec7a93d000601b901aada97e304000601b901b6efe5cf55abd1c708000901b90184a58107e187b507000901b9018deee35a899d2c93d71d88d512f69308eaab12001101b901d701001a01b901bd010103000601b90112af02000ee12ad9098612def4d3edcb08c2b5839ac5069fd1c6cf9902ebbcabde9701da8acdb8c1729df7e6df33f6aae8f11f93e6bef70ab1a294fd0a86f6cb9f41000601b601acfceeb504000601b601b7ecafa955e5e2f108000801b601108f9b8707e6abf308000901b6018ecfb55a899d2cb1e11d88d513838508f0ad12001101b601e101001a01b601ae0102000001070081000eed2ae5098612ee93a3d5cf08c9abd6848106a4dbe19cc502ede3f281ab01dbbbf7cdcd72fae9a8d334a0c792bd1fad918b8b0ab9db83d90a8f8d839347000601b501afd9d6b104000701b50181ee9556abc4bd07000d01b501ecd7d703000a01b501c3b15a899d2cd5ed1d88d51392c108f7c911001101b501ed01001a01b5019b01010000129302000ef32aeb098612f5e2cbc9d108cce6ffb8df06a7a0eec39b02eef7d592f501dc94ccd89373a9a289cd34b5d5a7a31fb9e6b1950abdf7bb870a93989f8d46000601b501b1888aaf04000601b501b9cccdcb56ceb5a308000d01b501efedc903000901b5018ffdaf5a899d2ce7f31d88d5139a9f08fb9712001101b501f301001a01b5019201020000128b02000ef92af1098612fdb1f3bdd308d0a2a8edbd06a9e5fbe9f102f08bb8a4bf01dceda1e2d973d7daeac734cae3bc891fc6bbd79f0ac293f2b50a97a3bb8746000601b501b2b6bead04000601b501ba97ad8156f1a68908000d01b501f383bb03000901b50190b7ad5a899d2cf9f91d88d513a1fd08fee512001001b5010ef902001901b501128a02000505ce01f102000f8b2b83098613949feb99d908dad4a58bd706b1b5a3ddf302f3c6e1d99d01def7a182ab74e3858db5358a8dfabb1fecbbc9bd0acee998bf0aa3c58ef540000701b201c1daa703000601b201bbf7cba357d9f8bb08000d01b201fcc59103000a01b201e5a75a899d2db08b1d88d513b9970989cf11001101b2018b01001a01b201f001020000000f8d2b8509861396e4f8c0af08dbe8889da106b2a1d2eae502f3f882df8b01df94e885ed74f2c2d8b3359192d6dd1ff0d880eb0ad09daaf90aa4f3c2f343000601b201b6fbebd104000601b201bc90c0b557e5c8dd08000c01b20107fdccb704000901b20191f8d15a899d2db68d1d88d513bbe1098ae912000a01b201a701000601b2018d01001a01b201ed01000508ce010f9d2b95098613ab8de2f5df08e586a1a9f106b984cbd1f502f7828b8dfb01e181a0a1fd75eeafb0a335c9b8b8ed2092bbbbdb0adbbebec90aafe6e2e33d000601b501baccf6a104000701b501d7e9c558c2caed07000d01b5018686e703000a01b50193a15a899d2de69d1d88d513d0b10994b911000a01b501cb01000601b5019d01001a01b501d70101000011d502000f9f2b97098613add2f09cb508e69a84bbbb06b9f0fadee702f7b3ac93e901e19ee7a5bf75fdecfba135d0bd958f2096d7f3890adcf2d1830ab19596e146000601b501bb8787cb04000601b501bdf0ded758ce9b8f08000d01b501878e8d03000901b50193a6cb5a899d2dec9f1d88d513d2fb0995d312000901b5016ad902000601b5019f01001a01b501d401000501b501b902000fb52bad098613c9cb82c5e708f2f3c6fce906c39980eccd02fbd197d4a301e3e3f4cc9577a892b48b369df18c8520c590d4830aecb09c810ac093d2cb40000601af01c086c69904000701af0182e79d59ce8e8507000d01af0192deaf03000901af0194fb995a899d2eaeb51d88d513efa909a2f112000901af016bf330a91cff210fb509001a01af01b801000501af01b102000fbb2bb3098608f6aef0b1c706c5de8e93a302fce4fae5ed01e4bcc9d6db77d6cb958536b2ffa0eb20d1e5fa8d0af0ccd3af0ac49eeec53a000601af01c1b4fa9704000601af01c0cdc6d359f0feeb08000d01af0195f4a103000901af0195b5975a899d2ec0bb1d88d513f78709a6bf12000a01af019d01000601af01bb01001a01af01b001000501af01a702000fc32bbb098608fafdfcf7ef06c98fcac6eb02fea9fefda501e5b2e5e4e37894c1c0fd36cf9291f320e2d7d7c50af69d9d970ac9d8bebd3a000601d401c39dbfbf028ef5e09d01c1b19b9b5a9fbff312000501d401d0c2f703000501d4019a91b903c2ae9107000601d40182bf5a899d2ed8c31d88d51481af09aba711000a01d401d501000601d401c301001a01d401a601020000110f0a0d1d0a26170f160a0101010e0000000e07040217191805191e0c190c24000a01b3010fc92bc1098608feb9a6accd06cbd4d7edc102ffbde28eef01e68bbaefa978c2faa1f736e4a0a6d920efacfdcf0afab9d4c50acde3dab706ace1a0d703c4cbf3bd028fc7928b01c1fbfad15ac2b0d93697c6b918d7f6810ee3c1e1089da7ab03c3b5b7028e9bd70196bcbd5a899d2eeac91d88d514898d09aef505e89102d29f01caf96cff30a91cff200fc909d509a90983038101e701a5694d372321150f0b0705030113119f010101a9003d0101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block1 (.nil))
      28 2325 0xdcd29c509861ce4f7cdeab911a2fafbbfef07ecfddb85e105e0fea995a502ceff9eaccb01c8ffc5b4ad69a4aab9f32fedcdbd9d1cdbaebeab09c98fbfb909a28cc4b308f7f4a4ff038baeec9102fda6e1d501a9b8d2f56be9eef936bcb2c360000501bb01b3d8ff03000e01bb01b9915a899d28f4cd1d88d511c4a10b949505ec8b14000501bb018301000801bb01cd01001a01bb01c30101000014b702000dd329cb09861cf1d190abe711aacaa3b3f107f0b984babf05e3c3b6bbfb02d09381be9501c9d89abef369d2e39aed3082dbd2831ce883e4b509cdabf6e709a697e0ad08fbecf2e1038cdda08f02fecefbcb01aa83b2ab6c99b7a736d4b69d68000501b801babee103000d01b80183f38f5a899d2986d31d88d511cbff0b998b05eed502d29f01ccdd1b000801b801d301001a01b801b60100050af5010dd929d109861cfeaad2ed9511b299cba7f307f3f4adef9d05e688c3e2d102d1a6e4cfdf01cab0efc9b96a819bfbe73097e9e6e91cf4d98abf09d1c8ae9509aaa2fca708ffe5c0c3038e8bd48d02fff795c101aace91e16cc8ffd536ecb9f75f000501b801c1a4c303000e01b801ad8d5a899d2998d91d88d511d3dd0b9e8105f19f02d29f01cdb71a000801b801d901001a01b801a901000606b201df29d709861d8b8495aec311b9e8f39bf507f7afd7a3fb05e8cdd189a702d2bac7e1a901cb89c4d3ff6aafd4dce130acf7fbcf1d81aeb0c909d5e4e5c309aeae98a10983de8ea5038fba888b03819fafb701ab98f1976cf8c8833784bdd15e0005028201c88aa503000d02820184e78b5a899d29aadf1d88d511dbbb0ba2f705f3e902d29f01ce911b0008028201df010019028201149b010100000f0a06121503201017011b0c01050315000506b20103020201180f090f0960050c02020312140a051003011617000716011e020a1131181806080a0e0602030e0f000a0ef8010df129e909861db190dcf2cd11d0d6eaf7fb0881e1d3c29505f09cf8fda902d5f5f1968701cd93c3f3d16bbafeffcf30eca2ba811da7aea2e709e2ba8bcd09bacfec8f098fc7f7cb0393c5a485038597fd9901acf98fb96e87a18d37ccc8df5f000501bc01dcbbcb03000e01bc0195855a899d29e0f11d88d511f2d50bb1d911000801bc019f01000801bc01f101001a01bc01f501000a01bc01f729ef09861dbdea9fb3fb11d8a692ebfd08859cfcf6f305f2e286a3ff02d789d4a7d101cdec98fe976be9b7e0c93181b0cee71db483c8f109e6d6c2fb09bedb88890993c0c5ad0394f3d8830386c0978f01adc3eeef6eb6e9bb37e4cc5d000607ba01e3a1ad03000e01bc01cf835a899d29f2f71d88d511fab30bb6cf11000701bc01d0f902000801bc01f701001a01bc01e90101000001070081000dfb29f309861dc6a5f6b4ef11ddb0adb9a90887c4c39a8705f4bae4bde302d7ec96b3ad01cea7a7859b6c88b2f6c5318fba87ab1dbcbcb7cd09e9bee7ef09c1b7f085099690f9990395e7fad70387b0a8b301adf5d9936ed6c4af37f4cef569000501b801e7e59903000d01b80186f5d75a899d29fefb1d88d511ffc70bb9f312000801b801b501000801b801fb01001a01b801e101010000000dfd29f509861dcac3e1f5a911dff5badfff0888d8a6abd105f5a793cad502d89db7b99b01cec4ee88dd6c97f0c1c33196bee3cd1dc0d8eefb09eaf2faa909c2e6a4830997b9938f0396a28c810387e8b18501ae8ecea56ee6b1e937fcd09365000501d301ea878f03000e01d30189815a899d2a84fd1d88d51282910bbbc511000701d301d1d302000701d3010dfd02001a01d301dd01010000120c3016020e0703260a0608070201011016000804c001c702000e892a8109861de3f6e6f88511ef948ac883088fcef9958d05fab1ae988102dac4fddcaf01cff6989de96cf4e283b731c0db8d991dda83bb8f09f3abe98509cafcdbf7099faaaed30398fef3fd038ab8e4f101afa48d916fc5c2c538acd7c762000502f301f7d2d303000d01b80187fcfd5a899d2aa9891d88d51291cd0bc5b112000701b801d38702000801b8018901001a01b801c601000507b6010e932a8b09861df98c80baa711fbedcd89b10895b1e8ecff05fecf99d8bb02dcbba2f9d501d189fbafb36dc295faad31e3f2dac31def91cff509fab0c5a709d1e4dfed09a5f3b0a1039ba1cacf038cd1908b01b0a0d6eb7094e5e738d4dddd18d0c2f71082fc66000e04c30188ddcf5a899d2ac7931d88d5129ebf0bcdcb12000701bb01d49d02000801bb019301001a01bb01b301010000139d02000e9f2a9709861e92bf85bd83128b8c9cf1b5089ca8bbd6bb0683d9b4a5e702dee2e99ce901d2bba5c4bf6e9f87bca1328e8f848f1e88bc9c890a82e9b48309d9fb97e14c000601cd019dfeb2cb04000601cd01b1b695d76cf1efcf08000901cd01c78ff903000d01cd0189d1cb5a899d2aeb9f1d88d512adfb0bd7b712000701cd01d5d102000801cd019f01001a01cd019c01020000050d6002300a080702020a10000704b601138f02000ea72a9f09861ea3b6b3beeb1295a0d28c8d08a0f7c89ce306878af0d9af02e0a7edb4a101d3b1c1d2c76edcfde89932aaa1f5971e99adf9c10a88b9fdeb09dfb4e7d947000601bb019fe6f7f304000601bb01b299ea9f6daf84d708000901bb01cfeeb103000d01bb018a9ef35a899d2b83a71d88d512b8a30bddff12000701bb01d6c902000801bb01a701001901bb01138e02000501bb01f302000eb72aaf09861ec5a58fc2bb12a9c9bcc1bd08aa95e1a9b3068dede9c0bf02e3b1f5e39101d59df9eed76fd8eac08932e2c7d7a71ebb91b4b10a93db91bb09eaa887c946000601bb01a3b882c304000601bb01b3e193af6ea9aee708000901bb01e1aba103000d01bb018bb9c35a899d2bb3b71d88d512ccf30beb8f12000701bb01d8b902000801bb01b701001a01bb01f20102000012db02000ec52abd09861ee2f68085d112bbad99d09708b2a097a4b90693e4b39add02e68add8c9301d6eceb87a570c599ccfb3393e8dd951ed8d8b7f30a9dc892d109f3ecf3bb06ace1a0d703a6cefbe9028ef5e09d01b58fc7ad54c2ff953697c6b918d0c2f70ff0d0c307dee5bf03c2ae91028e9bd7018cc0e95a899d2bddc51d88d512def908dfc105e89102d29f01caf96aa730a91cff220ec509d509a90983038101e701a5694d372321150f0b070503011312da010201be00350101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block2 (.nil))
      26 2092 0x1b1b06030e01060c06130203171b14031000090ca401fb02000cdb28d309861af3d2de90cf10929885a3c90bc3ecccf4eb07ab96c89be705b0ddacb6c302b987c2decd01bbeaf4ebfb62b1f487e52cdcc0b28b1aead9eaed08f8f3a3cf08d4b7b1a508ad80dfb902f1bd90b702e4aaf59301d5e6c6a564e2908f3697c6b91ec5c0f36c001001c4017aebb75a899d269ddb09000701c401b6d302001101c401db01001a01c401fa010203000704be01db02000ce528dd09861b88e7f7d2f1109ef1c7e4f70bccf5d7ecd507b0f9b7f3d905b4fb97f6fd02bafde7fbf301bcfed7fdc562ffa7fedb2cffd7ffb51affe7ffd308fff7fff108db9fb59b08b3c9e18702f3dfe78902e6c3a0ad5b000501bd0165b1b3b104001801bd017bcc895a899d26bbe509000701bd01beed02001101bd01e501001a01bd01da01000505fe010cf928f109861bb392aad7b510b8a4cce7d30bdf87eddca907bcbf97a3bd05bdb6eef7f102beeab2b6bf01bfa69ea0d9649a8fecc72dc6879a891baa84a99f098e81b8b508e8efbd8708c0dbe4a302f8a594ad02eaf3f6e158000601bd01cff9f503001901bd018dad5a899d26f7f908000701bd01cfa102001101bd01f901001a01bd019d01010000000cff28f709861bbfebed98e310bff3f4dbd50be4c0c18acf07bffac0d89b05bffbfc9ec702bffe95c88901bffef3ab9f64c8c8cdc12ddb95aeef1bb6d9cfa909929defe308ecfad98108c4d4b28502f9d3c8ab02ec9c90d75e000501c40166ffc2a304001901c401c7ab5a899d2789ff08000701c401d49702001001c4010cff02001a01c4018b010103000609b101168102000d8328fb09861bc8a7c499d710c4fe8fa9810be890f8d49307c2a286fbaf05c1d4dab8ab02c0e0d7d3e501c0ba81b2a364e7c3e3bd2de99ee7b31bbf92be8509958694d708efd7c0fd08c7a4e5f102fac7eaff02ed8ca1fb5c000601c0019f9d9703001801c0017dedff5a899d27968309000701c001d7bb02001101c0018301001901c00116800102000015fb02000d8528fd09861bccc5afda9110c7c39ccfd70be9f994b8f507c3b5ea8cf905c2c189c59d02c191f8d9d301c0d7c8b5e564f781aebb2df0a3c3d51bc3aef5b30996baa79108f185f4fb08c8ccffe702fb81fca902edc4aacd01a2c6d3ab67af8ad13697c6b96f000501bd01e3c1e103000c01bd017e81a95a899d279c8509000701bd01d98d02001101bd018501001a01bd01fa0100050b89010d9d299509861bffabb9dfc910e680bc9fdf0bffdbe1f28d07d1a38fdff105ccd5bedff502c5e1859ffb01c3ba9cdffd66b0e4b2a32ec4dc96ed1bf6848ddb09a7ac84c90981b2e4e308d8afb6ef0380bbcca102f2e592a501a4e2d7c568edac8936f69d9718d0c2f70efdaaef6d000c01ba017fe9a15a899d27e49d09000701bb01ece502000f01bb01230d9d03001a01bb01b901000503b501af02000da1299909861c87e790e0bd10eb8ad6ed8b07d3cad6838505ceae9cf9d902c6c3c7abd701c3f5aae78166cfdfc89f2ed2e5cfb11bfebcfcb709aa94a9bd09848fccdf08daffeadb0381afeef502f3d5a3c901a594c1e9698d86fd3786eba362000501fa0181eedb03000e01fa018ff55a899d27f0a108000701fa01f08902001101fa01a101001a01fa01ae010200000d0718061827020121121301011200052a010a0235070f091810060218030d07010110110007160116200618101b0413011d051102010e0f000b04c601a3299b09861c8c84fca0f710edcfe493e107d4deb994cf05cf9acc86cb02c6f4e8b1c501c492f1eac366df9d939d2ed9eaabd31c82d9b3e509abc8bbf70985be80dd08dca884d10381ea809f02f48dac9b01a5adb6fb699cf4b7378f92a95e000501bb018490d103000d01bb0180a39f5a899d27f6a309000701bb01f1db02001101bb01a301001a01bb01a901000504c6019102000dad29a509861ca19a95e39910faa9a6d58f07dac1a8ecc105d3b8b7c78502c8eb8dceeb01c5a6d4fc8d67acd18a932efd81f8fd1c97e7c8cb09b2cd9899098ca684d308e2f1869f03848cd6f102f6a5d7b501a6aa80d569ec97d937b8d5c762000501bf018fba9f03000e01bf0183f15a899d2894ad08000601bf010af9f503001101bf01ad01001901bf011590010200000107008114f302000db929b109861cbacd9ae5f51189c7f6bd9307e1b7fbd5fd05d8c2d294b102cb92d3f1ff01c6d7ff91996889c2cc872fa79ea2c91cb19294df09bb8686f50994bcbcc708eae2a1e30386e9beed02f8f68ba101a7bfbfc16acba8b569000901cc019d85e303000d01cc0181f7ed5a899d28b8b909000701cc0183e102001101cc01b901001a01cc01f2010200000a3a0a062a2a150801010a10000a0390010dbb29b309861cbeeb86a6af118c8d83e3e907e2cbdee7c705d9af81a1a302cbc3f4f7ed01c6f5c694db68998097852faea2feeb1cb5aecc8d09bcba99af0995eaf0c508ec8abbd90387a3d09702f9ae93f301a7d8b4d36adb95ef3697c6b95f000501d1019fa7d903000e01d1018b975a899d28bebb1d88d511b8b30b85b305e89102d29f01caf91a000801d101bb01001a01d101ed010100001509100804142f2f020e020305010e14000701c00114d702000dc529bd09861cd4809fe8d11198e6c6a59707e8aecebfb905ddccece1dd02cdba9a959301c889a9a6a568e6b48dfb2fd1bacc951ccabce0f309c3bef5d1099cd2f4bb08f2d3bda70389c6a6e902fbc6bf8d01a8d4fead6baab991369cadcb18d0c2f70faad1a707dee5bf03c2ae91028e9bd70182ebe95a899d28dcc51d88d511b9f90b8dcd05e8d302d29f01cb8b6aa730a91cff220dc509d509a90983038101e701a5694d372321150f0b070503011314d6010201b9002f0101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block3 (.nil))
      24 2307 0xc040c02112b30180203130b000c0ba4010601de0119e3dc97819b0fbbeac180dd0b86959c92e70783f69dc6930593f8eb809f03d7b1dedbcd02abfcdf97b1029aead2b6fb30000601ae010180c7dfd39506000501a8013bffacd1bd05001401a3010880a9ee8d05000502f501430199010b05fb019701001a039601f5010cbd024dab94c583d10c97288f098601b3fe85f4b75ea3c692a92aed9ff18719db9390d108c986b09b08a68dc9e902e284c3a302d5b8cfaf01d4b5f5953f00090386018592ed03000901fd01ccc3af028e9bd775daa36df3c524d1971d88d515fdc116000701fd0191f702000901fd011c0c9703001a038601ba0103000018d5020009000701ff01f4d3c583830fc5fef69bb50b8db68ba5ef0788c5aa8cbb0597aaa7b3e703d9e7aeb7a502adc1e3aee9029ca4b5bae301b4f4a282bf01819c98a6ad5ee1bcbea13ca6e0d6952b89b2e28f4a000f01b4010885cad5e50500050386010a01aa01028ef5e09d05000501a50101cdf5aae105000511bb010198c183d701938ad5b3748df2b16186bcc35dcccdcf1600390189012f0c9f03001a02e501d4010cab024dddfacf89890c9f2897098619ec84ee8908ced6fa8308abc799e102e3ed88cb02d798f1f701d5c1b8ad2f000901dc0199c4c503000901dc01cfc5f703000501dc01a7cb6ebbdd24e99f1d88d5168bf90e000701dc0193ff02000901dc01190c9f03001901dc010caa0104000018c502000ca3289b098619fd8f9c83f70fcb8990e8e10b9186c2efb3078aecf0afcf05998385cdcb03db8296a59102aea4a5bac5029d81a6fcd701b5afb089c30181c6b4cff95f80b7d49d3cbabad8c12b97bc9ad319f4bddce508d1bf9ef708aea481dd08889b89d106ace1a0d702e4e1ab9f02d889839b01d68799f90183000901e101a3ddb103000901e101d1879b028e9bd776ce9f6edfe924f5a31d88d516939516000701e101958302000901e101280ca303001a01e101c4010200001602060e26140c0c151e0e0811000803ba0118a502000cab28a309861a8e86ca85df0fd59dc683b90b98a7b282bb078fbbfcf5f7059cb4c2819303ddb7e680e902afe9a9d1fd029ebb8a80bf01b6a5cc97cb01829aeda3915fbeae80952bb3cf8bdb1a85afba9d08d78fe8df08b3ddd1d502e6c9f0c702d9e9a5e301d792dd916e000901c401b88f8903000901c401d489e303000501c4019bc76fa881258dab1d88d516a1cd0e000701c401978b02000901c401250cab03001a01c401a401000608a001af28a709861a96c2a186d30fdaa7e0d0e50b9bf7e9cbff0791e3c3998b059e8da09af703ded2cdeed502b0cbebddd9029f97fbc2b301b6e0da9ecf5fdda996912bc1d8c49f1a8de8a8f908d9f88dd308b6bab9d102e7be939b02dad9b78701d7d8bedd748df2b13697c6b91fc2a76e0009089f0104d5cb87028e9bd777c29b6fcc8d2599af1d88d516a8e917000701eb01988f02000901eb01240caf03001901eb011895010100001a0a18110601150b101818030c070215000504eb010b081304030e0a0c019c230d010c0e000a0af8010cbd28b509861ab49391c9e90fec8bbddfbf0ba8d1ac8dad0799edf9949105a483e9f59503e2f0b9af8f02b3a4d386db01b8afcbb79d60c9d8a3832bf2f9ca8d1aabafacbb08e3e58ee908bfffa5c30899a5dacf02ead58cc102dde1f3c501d1edf8c362f4a6a93697c6b91dfdb5e56f001101c001c9c1548cfb25c3bd16c28b0b000701c0019bdd02000b01c001bd01001a01c001e101000601c001c128b909861abccee8cadd0ff195d8aceb0baca1e3d6f1079c95bfb7a505a5dcc88ef903e48ba19cfb02b4879592b701b8ead9bea160e8d3b8ff2c818382d11ab3e89b9708e6cdb3dd08c2dc8dbf089bf68ebb02ebc9af9502ded284e901d2b19cbf6394819d66000501c00187848903001001c00178f095548cfb25cfc116c9a70c000701c0019ce102000b01c001c101001a01c001d301010000000cc728bf09861ac9a8ab8c8b0ff8e580a0ed0bb1dab78597079fd0e8ec8305a8a1d5b5cf03e5f3bd81dd02b59af8a48101b9c3aec8e761978c99f92c969197b71ac0bdc1a108eae9eb8b08c6e7a9b9089feedc9d02ecf7e39302dffa9edf01d39692b963c3c9cb6d000501f10195b9bf03001101f101aa93548cfb25e1c716d4910b000801f101a701000b01f101c701001a01f101bd010100001b07060d1f181302011a120602120401101600051401050c1a1d01160217012d030f05050e0f0009068a0117b702000cc928c109861acdc696ccc50ffbaa8dc7c30bb3c2d2e9f907a0e4cbfdcd05a98e84c2c103e6c0f0f8d302b5cc99a9ef01b9e0f5cca961a6c9e4f72c9d95f3d91ac4d9f8cf08ec9dfdc508c895ddb708a196f69302edb1f4bd02e0b2a7b101d3b7e4b763d3b7856b000501c0019aa0d103001101c001bdbd548cfb25e7c916d7df0b000701c0019ee902000b01c001c901001a01c001b601000504c0010ccd28c509861ad681edcdb91080b4a894ef0bb7938ab3bd07a38c92a0e105aae6e2dca503e7dbd8e6bf02b6aedbb5cb01ba9c83d3ad61c5c4faf32cab9fac9d1acd92e7ab08ef86a2b908caf2c5b308a3e7a9ff02eea6979102e1a2b8d501d3fb88b363f391f967000501c301a3eef503001001c30179e491548cfb25f3cd16defb0c000701c3019fed02000b01c301cd01001a01c301a901010000179502000cd328cb09861ae2dbb08ee7108883d088f10bbccbdde1e307a6c7bbd5bf05adabf082fb03e9c3f4cba102b7c2bec79501baf4d8ddf361f3fddbed2cc0adc1831ad9e88db508f3a2d9e708cefde1ad08a7dff7e102efd4cb8f02e2cad2cb01d4dffead64a2daa73697c6b91eb2a4ab78001101bd019e8f548cfb2685d316e9e50b000801bd01b301000901bd01230cd303001a01bd019401020000178f02000cd528cd09861ae6f99bcfa1108ac8ddafc70bbeb3f9c6c507a7db9ee78905ae989f8fed02b7f3dfcd8301bb929fe1b56283bba6eb2cc7b29da51ade84c4e308f4d6eca108d0ac95ab08a98891d702f08edcb902e382db9d01a2c6d3ab64b2c7e13697c6b918d0c2f70ee3c1e107dee5bf03c2ae91028e9bd77ab1b9548cfb268bd516edb30c81ed05e89103a1f501caf96aa730a91cff220cd509d509a90983038101e701a5694d372321150f0b0705030113178e010201c0002f0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block4 (.nil))
      23 2897 0x102010119360f0203166024110d1406020312000000110721080a05291702012706032300090cf6010904030105240201040f0801aa02120410000c12f8010601d30118cba9f8f0f30ee0b2e290c50ac4edb3e79f12000c01c10103c1cf91a2b506000601bb01028de2d794d306000601b5017acfe1e6bd05000501b001399cd8a7a505006001ab01260bcf03001a039601d3010005039601e1fdead2d90bcf27c7098606daaeaccdab04f5bbcbb097029e8fb9c4b901abd688f5ef59f69d86f128eff5f7bf18c393c7d90896b197f307f586fab102d1d7d3bb02c5d698a701cace98bd4b000501eb01c4ddbf1ed9b69112b5d3d709d2fb890f000501eb01c4e9f570a2bb6ca3a722f8cf1d88d514fbc912000701eb0196cd02000601eb018b1cff1f0bcf06001a039601e90103000018040d0c440203120505171311000609cc010603820100001bc9020006000601d30118cfc7e4b1ad0ee2f7efb79b0ac6d5cfcc8112000c01c10103c29cc599ab06000601bb01028e918ff5cd06000601b5017ae4effba305000501b00139a6c5a8bb05006001ab01260bd103001a03a701c8010df10249eed7ad94870bd127c9098606dbc28fdef504f6a7fabd89029ec0dacaa701abf3cff9b15a85dad1ef28f6fad3e118c7afff870897e5aaad07f6b5aeaf02d291e4e502c68ea0f901caf189a351000503b801d0ade11ededacf12b8e9c909d4cfd70f000501fc01c5a1eb70b5e56cb5f922fed11d88d514ff9712000701fc01979302000601fc01951cff1f0bd106001a03b801e401040000010700811bb302000d0006028b0118d883bbb2a10ee8828a84c70acaa68795c512000c01f90103c3b7ad879706000601f301028eee81b7c106000601ed017b8f8ca4ef05000501e80139ba9faae705001401e30107d4fb96d705000509b8010a01d901028ef5e004000601d40101c498d1ab0500060ce20191a795bd018c91ccb1748df2b15cbbeae111003901bc012e0bd503001a038f01b2010d040403030d0c040e02101004090705070112054a888ab296e30bd527cd098606dde9d6828904f880d8d6ed029fa39cd68301acaede80b55aa4d5e7eb2985848ca518cfe8ede3089acdcfa107f99296ab02d38687b902c6feb29d01cbb6eaef748df2b143e7cea51ee9a3cb12bf95ad09d7f8f376000501d301c691d770dcb96cdb9d238ad51d88d51586b312000701d301989f02000601d301a91cff1f0bd506001a02fe01d90100050691010601d80118e4dcfdf3cf0eefd1b1f8c90acfdedac3eb12000c01c60103c59fc8ebf906000601c001028ff9abdaaf06000601ba017bceb6e3a105000501b50139d7e6aea905001401b00107d8f3e4b905004c01ab012701001b01ab011b91010dcd024aae96f9daed0bdb27d3098606e1a4ffb6e704fac5e5fdc302a0b6ffe7cd01ad87b38afb5ad38ec8e5299a92a18b18dcbe93ed089eea86cf07fd9db2a502d4b4bbb702c8a6cc9301cc9fbda152000501ee018abf8b1ef9918512c8d78309dcf6dd0f000501ee01c7b9b97196b76d9393239cdb1d88d515919d12000701ee0199f102000501ee013ac71cff1f0bdb07001a039301c8010300002418300e04010202010a281402010e140009069b011ad3020004000601d80118fe9082f6ab0efef081e0cd0adad081a0b706e89bd2a0a318000601c00103c8f080b5bd06000601ba0102929080a08b06000601b4017ccd8be08505000501af013a92f4b5ad05001401aa0107e0e4fffd05004c01a501270be703001a02ef01d2010dad024afab088e3810be727df098604ffd080caef02a2dec68ae101aeb8dda0875bb0808ad929c4aecad718f5e8e08108a7a2f5ab0885b3ea9902d791a3b302caf6ffff01cdf0e285748df2b144d0a0d71f98ebf912dbdaaf09e6f2b15f000501ca01ca88fd728ab36e82ff23c0e71d88d515a6f112000701ca019d9502000601ca01831cff1e0be706001a02f001a901000509db010601cf011997c387f9870f8e8ed1c8d10ae5c1a7fd8306ef92a589df18000601b70103ccc0b7ff8106000601b1010294a6d4e5e706000601ab017dcbe0dce905006601a6012501001b01a6011a97010d9d024bc6c997eb950bf327eb09860584da9b989b02a5868cadf501afea87b5935c8cf1cccd29eecaf4a3198f93ac9508afdbe487088dcaa28d3d0006028401d9ee8baf040006028901949cf2cb04000903e301eedddb09f0ee8507000502bd01ccd8c172feaf6baed923e4f31d88d515bcc512000702bd01a0b902000602bd01bf1cff1e0bf306001902bd010d8b010300001403052a0818130301011719030b07020117000509e201420613020316023013050f0e100201011011000a0d86010602920119a8bab5faef0f98a386e3a90aece297908b06f3e1b1d08718000601fa0103cef687dad906000601f4010295e0b7e9cf06000601ee017ea099b08105000501e9013af5b6c18905001401e40107edf7839905000b01df01cfa7d6b304000601da01d0cdca8101c997e78509000509d2010501cb01018fda92df748df2b15ee98aaf5bb9aeeb49f1c8e545c4c3ab4387f7d73697c6b931d5c2b12ff3b0f529003501a601340bfb03001a038f01f1010cf9024bf9afa1f0cd0bfb27f3098605888bd7cbe302a6cb90c5ad01b0e0a3c39b5ccae7f8c52a8adde5ab19a08589cd08b5acadef089383f2853c000604dc01dbd6d0d704000607f8019580c79349f1c8e526d9fbbb12fbb5a309f7c0bd04f6c0cb02ceb89973cbd76bf6f123fcfb1d88d515cafd2b000701e901a2d102000501e9013be71cff1e0bfb07001a038801f801030000010512062a060f06030429030213030110160008068301bb020003000601d30119c1edbafdcb0fa7c1d6cbad0af7d3bdecd706fad884b9c3058d95f2998f03d2c6bfa49d24000601af010297f78cafab06000601a9017f9eeeace505000501a4013bb0c4c88d050060019f01260c8703001a02f701ba010ce5024cc5c8b0f8e10c8727ff098602a8f2d6e8c101b291cdd8a75da7d9bab92ab4fa8ef719b9afd5e108bde59ccb089b9aa9f902deb3b8d302d1f88a9f01d29eeee545000901d801dcafbd03000901d801c6be9f03000501d801bfd36ce39524a1871d88d515e0d10e000701d8018de702000b02f7018701001a02f701dd01000506c4010601dd0119cec6fdbef90faf90febfaf0afd8c919afd06fe93adeea1058fdaffbfe503d4aedb88ff24000601b901029982b6d29906000601b3017fde98eb9705000501ae013bce8bcbcf05001401a90107f9e0ecbf0500050397014c019f01280c8d03001a03c0019f010cd3024cebd4f8bceb0c8d2885098602aa86b9fa8b01b2eaa2e2ed5dd6929bb32aca88a3dd19c684fbeb08c281d3f9089fa5c5f302dfe1ecd102d3a0a49501d387c19745000903cd01ebd4df03000902a101c8e095028e9bd774f9d16d99a724b38d1d88d515ebbb16000702a1018fad02000902a1011d0c8d03001a03cd01cf010300000f0302021a18180a0c021714050f050202011218000903b801198f0200040006029a0119d782d4bfed0fb49b998cdb0b80dcc8e4c10780baf491b50591b3ddd9c903d5c9c2f6eb02aae8fc85e70299dfa8948d30000601ea01018088b594e306000501e4013be1e5cdfb05001401df0107fcb1a0ab06ace1a0d70a000a01d501028ef5e09d05000501d00101cc89ecef01a2c6d3ab019792cfd90191e2bbbd748df2b16097bead5ce1c8e149f1c8e546c4b6a128003901ac013101001b01ac01198e01140104030301080503140c09071504070504070114054d8587fdbfc70c912889098601b3a5b0e9f15df58db1af2ad891dca119cebdeac708c4e9f8ed08a282adef02e0d68fa502d490b5b901d3cda2e3748df2b13697c6b91ef5edcb0ee3c1e107dee5bf04caa1b9028e9bd775a0a56dbdb324bf911d88d515f2d70c81ed05e8910390b101caf96aa730a91cff1c0c9109d509a90983038101e701a5694d372321150f0b07050301130cc7010401b000250101000100
      (by decide) ⟨743, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block5 (.nil))
      18 2782 0xc2009194107180701040202040202011011000a09fc010601d80117d984a2a4d506000601d2010a93efc5c6c906000c01cc0103b1a59797c306000601c6010283fcdadaf506000601c0017695e3b4fb05000501bb013792d987d305001401b60107adc58d8305004c01b101270b9903001a039c01af010f9d02478b8ce6edff0b99279109860e9be8fafcb306bb98b7f2dd04decdd3d4910293ddbda69f01a5b88b96f956d49e9ea727b1f6bca917d193f0ff07f0b1a5d507d0a1fee702c5b5ffcd02b9ecaf8101c3a0b2fb57000501eb018ae6a91dcadd8711e084d109a68ecf0f000501eb01b984836c98cd68ac8121d6991d88d5149a8f12000701eb0187eb02000501eb0137fd1cff200b9907001a039c019701030000071d1033150818020a0309010c12000503a20101070081000000001e8502000c000601d30117e5dde4e68306000601cd010a99a898f4ef06000c01c70103b38db2fca506000601c10102858884fde306000601bb0176d58df3ad05000501b60137b0a08b9505006001b1012601001b01b1011e84010f8b0247b199aeb2890b9f279709860ea3b8a2f0b506bed3e1a7bb04e192e0fae70294f1a0b7e901a690e0a1bf5782d6ffa127c784d18f17dde9978907f4cddd8307d4ad9ae102c6e4b3cb02bb94c8f701c48985ad58000501ed01add78f1ddacac111e9c6a709ab8cb90f000501ed01baabe56cd2cb68e3f721e89f1d88d514a4f912000701ed0189bd02000601ed019b1cff200b9f06001901ed010f82010400000f030402180b0d0611010412020e220e0a011219000903c0011dcd020004000601d30117f6d592e7eb06000601cd010aa0c98887f706000c01c70103b5c382d7fd06000601c1010286c1e881cb06000601bb0177a9c6c6c505000501b60137d7d48fed05006001b101260ba703001a03bf01cc010eed0247e3ffb8b7c10ba7279f09860eadccd88b8d06c3a2edede304e4c49daeaf0296b6a4cfa101a786fcafc757c0cdab9927e397c29717eedaf4c107fa9ea6eb07d9e6ead902c8ccf8f302bcf4ebbf01c594c8c5570005028e01dc98971defdcb911f69def09b1def10f0006028e018bbd6d9ff369aebf2280a71d88d514b3b1110007028e018bd5020006028e01c31cff200ba706001a03bf01e6010400000806040212061054180c01060512000506c50102011813051873022c020505070309011011000712012409052d010101121e190a0b000c14a4010601d30117ff90e9e8df06000601cd010aa499bfd1bb06000c01c70103b6ddeac5e906000601c10102879ed9c3bf06000601bb0177d3e2f09105000501b60137ebae929905006001b101260bab03001a038c01b1010ee10247fdb2bdba9d0bab27a309860eb2d6f2d8b906c5cab490f704e69cfbc893029798e6dafd01a7c28ab6cb57dfc8c19527f1a0fadb17f793e39d07fd86cbdf07dcc3d2d502c9c19bc702bde4fce301c5daaa9157000501db01f3b8db1dfaa5b511fcc9d309b5888d0f000501db01bcfba96dc6c769d3e3228cab1d88d514bacd12000701db018ce102000601db01d71cff200bab06001a038601d8010300001da5020009000601dd011883aed5a9990eb59bffff8f0aa681dbb69d12000c01cb0103b7ab9ebcdf06000601c5010287cd92a4b906000601bf0177e8f184f705000501ba0137f59b93af05001401b50107bad7909f05000509a9014c01ab012801001b01ab011da4010ed502488a8bfffbcb0bad27a5098606c6de97a2c104e789aad5850297ca87e0eb01a7dfd1ba8d57ef868c9327f8a5d6fd17fbb09acb07febade9907ddf286d302c9fbacf102be9d85b501c5fd9af7748df2b141ff88fd1dffc9f311ffdfc509b6dcdb66000501e701bdb39f6dd9f169e6b52292ad1d88d514be9b12000701e7018da702000601e701e11cff1f0bad06001a039201d201040000163101180f09170a090e050803011300080392011cfd020004000601d30118908897eac70ebceba7f3910aabbaaee4c312000c01c10103b993baa1c106000601bb010288d8bcc7a706000601b50178a89bc3a905000501b0013892e296f105006001ab01260bb303001a039101fc010ec50248b098c7bfd50bb327ab098606ca99c0d79f04e9ceb7fbdb0298ddeaf2b501a8b8a6c4d3589dbeed8d288db3ebe3188885c0d50882d795c707e1fda2cd02cba9e0ef02bfc59fab01c6e5eda951000501e601a1f9e31e8fb7ad1289a19b09bbdac50f000501e601bedb816e93ef6a9eab22a4b31d88d514c98512000701e6018ef902000501e60138ff1cff1f0bb307001a039101be01040000043418040212170118020f0101060e14000a0af3010601d30118a9bb9ceda30ecc89f7db950ab6abd5c18f12000c01c10103bce3f1eb8506000601bb01028aef918d8306000601b50179a6f0c08d05000501b00138cdf09df505006001ab012601001b01ab011cb1010e9f0248fcb1d6c7e90bbf27b7098606d19093c0db04eed8d2c987029b85b195c901a9e9d0d9df58fab0af8128b7d095af18a1b08ce9088b9084a307ea93dac102ce86c8eb02c295d39701c8b7928d748df2b142e7dbaf1eaf92a1129ca4c709c5d69966000504e301c1aac56f87eb6b8e9722c8bf1d88d514ded912000704e301929d02000604e301bb1cff1f0bbf06001903bb010e9802000504e301f702000bc927c1098618bed0b6afc50ed8e3ba9cc30abfb4e0b8f91b000c03a80103bfe6f5bdd306000603a201028cd7acf1e5060006039c017a90b7a88b05000503970138ff91a3e305001403920107cd89fb9305000504e3010a0388010504e3010503830101c2cee5b701a2c6d3ab019091d6d1018b81b695748df2b15bdcda8558bb8b9949f1c8e543a1ecd940efccbd3697c6b93085f29b2eab928726d9fbbb1ec9c8d71dbeaeb31ce9f7dd1be6d7d118d0c2f7179cb0bd12ac928111d8cf850ee3c1e10d8d9f930cd1cadf0ac78ab309cdfd9f09a29d9b07dee5bf068edbab05f2efd704f6c0cb04af8ab1049b98f503c2ae9102cfb9b702c3c293028e9bd7019c000602830168b3db5a899d5799ff548cfb0c000601f7011c84a914f0df11b8b310e8ff0ef58d0cbac90c81ed09bef107f6dd07d2d106faf505e89105cdd504fcaf0493c30480cf0394fb02fde902d29f02c69b02bef502b3c901f2fd01caf901c3dd01adc70190fb018be77fa36aa766c350ff43d3419f39ed1cff680bc967001a038d01f50149bbf1a38ecf09d527c1098606d6f38398cd04f2f6be89c1029cfbd6b2ef01aafdb3eba959c7e4a5f728dae7e2d918b6bea1cf089294e0c507f0fbdeb702d0a99fbd02c4adfeb101c9e5c68b4e000501e501a1ecd91ec9c8d712ac928109cdfd9f0f000601e501c2936fe8bd6bebb122e6c91d88d514f0df11000701e50194fb02000601e501ed1cff1f0bc906001a039001fb010300001beb020009000601e70118c2eea1efff0edba8c7c3990ac19cfc9ddb12000c01d50103c0b4a9b4c906000601cf01028d85e5d2df06000601c9017aa5c5bcf105000501c4013988fea4f905001401bf0107ceb2958906ace1a0d70a000a01b501028ef5e09d05000501b00101c2f0b7b505003d01ab012a01001b01ab011bea010df70249c8cae5cffd0bcb27c3098606d886e6aa9704f3e2ed96b3029dacf7b8dd01ab9afaeeeb59d7a1f0f528e1ecbefb18badad8fd0893c8f2ff07f2aa92b502d0e3b0e702c4e6878301ca88b6f1748df2b143adbcfb1eceed9512afa7f309cfd1ed04f6c0cb02c3fa896ffbe76bfe8322eccb1d88d514f4ad0c81ed05e8910395c101caf96aa739f71cff1f0bcb09d509a90983038101e701a5694d372321150f0b07050301130df5010401af00230101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block6 (.nil))
      22 2523 0x1b010202010101270a1503172b050d0804011213000514010201011a151b0e0a2604030213070e0f000c1898010602a60116cdabc6d5db06000602a00109d880b0c9a706000c029a01039daae5c38d060007029401f88089dbbb050006028e0170dd9086d505000502890134cdcbe0fd050014028401078296b5cd05000503d5010a01fa010503d5010501f50101b3d1a4a905000703d50185c1cf0180a7e38b748df2b154d4fb9b51d3bf8749f1c8e53e8b8dc73bf0b6e33697c6b92cacc0c52ae2cbd926d9fbbb1c9ca9891b9beaad1acdf3c319d4e0cf18d0c2f744003101b101390ad703001a03a001f90111bd0243e882d481910ad726cf09860dc880c4809d06958bf0aed304c2d5c1aadf028783fae4f1019de8e3a2f752d5adf3e925c9dad7c716c5e9ce9107c1f8c4db07a3a6cba902b6b7c3e302abb291ef01baa1a8d557000501ef018b8dc71c9ca98910f7b29f08c6f5c5048485ef02aacecd679ae363c4ef208fd71d88d513a38126000701ef01f5e502000601ef01b31cff200ad706001a03a001bc0103000022bb020009000601f10116da8589978906000601eb0109ddb983f7cd06000c01e501039f9381a7ef06000701df01f98bb3fea905000601d901719cbac58705000501d40134eb92e4bf05001401cf0107868f83af05000506bd010a01c5010506bd010501c00101b4b69aa305000606bd0185d0a18504003d01b1012c01001b01b10122ba01119f02448e8f9bc59b0add26d509860dcfcfebf49f0698c799e3b104c59aced1b5028897ddf6bb019ec1b8adbd5383e6d4e325dee8ecad16d2bef49b07c694fc8907a7b1e7a302b7e5f7e102acdaabe501bb89fb8758000501ec01adfead1cac96c31180f3f508cbdcd70486a7e502abf6af67d4e163fce520a1dd1d88d513adeb26000701ec01f7b702000601ec01d11cff200add06001901ec01119d01040000070b0202020218120311080629300315000706e1010107008104000506d8010601d30116eafcb798f106000601cd0109e4d9f38ad506000c01c70103a1c8d183c706000701c101fac597829105000601bb0171f0f3989f05000501b6013592c6e99705006001b1012601001b01b10121e90111830244c0f5a5cad30ae526dd09860dd9e4a18ef7069d96a6a9d904c8cc8b84fd0289dce28df3019fb7d4bbc553c1dd80db25fafbddb516e3b0d1d307cbe5c5f107acebb79b02b9cebd8902aebacead01bc95be9f748df2b13edcbfb51cc1a8bb118dcbbd08d290ef0489aaad02add68768a28964c7ad20b9e51d88d513bca301830007028001f9cf02000502800135f91cff200ae507001a03c401f40103000020c30200090006029501179188fedcfb060006028f0109f583ed95c706000c02890103a781a4b1ed060007028301fde795eadb05000601fd0173aef2d3b505000501f80135eb9bf3dd05001401f301079799d4ad05000503de010a01e9010503de010501e40101b7ebc48905000603de01889493ef0183a89eab748df2b156d2d2bb53c893a749f1c8e519003901c4013001001b01c40120c2010705020a06090601040b0c0203100f0108010701140545b39afc96f10af726ef09860df0d298eafd06a7c8a2c7f304d09bb2f8ff028d988bc2d101a1c1d3db9754cd87a3c926baa69be71789b0c3f107d8baebfb07b98d8b8902bdd9d98302b2b39c8f01becfb5b56b000503cb01c591e71cf0f0e911aa90bf08e0c6a50490908f02b1cdad69d08365ef8f20eff71d88d513dce1260006029a0102fec5030005029a0136d31cff200af7070019029a0110a101040000020301042433090a040a18020c080215000b0aa9011fed020004000602820117a69e989f9d06000601fc0109fe8cf88db106000c01f60103aa84a884bb06000701f001ffcfb1cfbd05000601ea017498b9bbb305000501e501369cbcf9cb05001401e001079de2d5fb06ace1a0d70a000a01d601028ef5e09d05000501d10101b993ddff01a2c6d3ab018990ddc90184a0b0ed748df2b157a1f5dd5494cdd149f1c8e524003901b1013001001b01b1011fec010ff70245f2dac8ddd70b8126f909860dfdabdbacab06adab929fe504d4b99eb9b9028f8eb0dff701a2d5b6ece1559abb9abf26ddbde991179ebed8d707dfbfc89d07bff58eff02bffcafd502b4cbc7a901bffde9b3748df2b13fffa3911d8ba79f11b9fdf908e8c7c30493f3a902b3e4fb6ab0d566cca9218e811d88d513eee70183000701eb0181a302000601eb01851cff200b8106001a039c01f6010400000e0102150419180620042c0703010e14000a06e0010601d80117c3ef88e2b306000601d2010a8ae6bacedf06000c01cc0103aea293c4f506000601c601028294bef69306000601c00175ac9cccfd05000501bb0136e1b881e505001401b60107a6fc8bb505004c01b101270b8f03001a038201fb010fc30246cbcd9aa7990b8f278709860e8f8fb8bb8506b5b5c89aeb04daafe893d70291e79888f901a4a4a885af5686eaa7b1278edeeeff17bc85dc9907e9acc9b307c9b9faf102c393a8fb02b7d483e701c1f1fefd57000501d101d0d4ff1db0a6d111d0979708f3e2ed049997e702b6ecb56bb7fb67cee721b88f1d88d514888926000701d101858d02000601d101cb1cff200b8f06001a038201bd010300001edd020009000601d30117ccaadfe3a706000601cd010a8eb6f298a306000c01c70103afbcfbb2e106000601c1010282f1b0b88706000601bb0175d6b8f6c905000501b60136f592849105006001b101260b9303001a03dd01dc01000503dd01e5809fa9f50b93278b09860e9499d388b106b7dd8ebdff04dc88c6adbb0292c9da94d501a4dfb68cb356a5e5bdad279ce8a7c317c4becaf507ec94eea707cc96e2ed02c487cbcf02b8c4958b01c2b7e0c951000502ac01e7f5c31dbaefcd11d6c2fb08f6fcf9049ad98b02b7dca16bdecf67f48b21c4931d88d5148fa526000802ac019901000602ac01df1cff200b9306001a03dd01ae010400000f051309062801011e1a16070b010e00000001030303131d052802011404181401042700082e01100238151b0511011c050402020402031000061601060204021105041215214002020301011011000e038a010601d30117d0c8cba3e106000601cd010a909f8dfd8506000c01c70103b08aafa9d706000601c10102839fe9998106000601bb0175ebc78baf05000501b60136feff85a705006001b1012601001b01b1011ecd010fb50246f1d9e1eba30b95278d09860e96dee0af8706b8f0f1cfc904dcf4f5baad0292fafb9ac301a4fcfd8ff556b5a388ab27a3ed83e517c8db82a307edc980e107cdc596eb02c4c1dcf902b8fc9ddd01c2dad1af748df2b140f3c5e51dc0948b11d9d8ed09a2e5b304f6c0cb02b894976bf1f96886dd21ca951d88d51492f30c81ed05e8910386df01caf96aa737e91cff200b9509d509a90983038101e701a5694d372321150f0b07050301130fa6010301b5001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_19Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block7 (.nil))
      15 1770 0x110250f090e3a020a0d0a0b00090f98010503db011202800109a1c9eefaab06000c01fa01038b98cfd3b906000701f401ed8ee2feef05000601ee016be3e796e105000501e90132a685bde905001401e40106dae0abf90500050490010a01da01050490010501d50101abe088e50500050490017f9a87b37ad6f3ff748df2b150f9a7cf4e88e18b49f1c8e518003901b7013001001b01b701298f0114c90240eb8588d8ad0a9b2693098615ceacadc88f0cfbe7b4f88905f2bad29fa704a9a2bca88301fbbe9bb58d0196f290b9bb4f84f6aaa523f6cd87cb15c794d1ad0797dc9b8f06fab6b3e502a8e7bbf7029ea08ed301b28af0e15e000504bd01aea5cb1afde2c51098a1c308bdbc9d03edb2d302a884e562d6f75f95d31edb9b1d88d512b6dd0c81ed06929f02e5b101d6b76aa733871cff210a9b3b001903860114c70103000010030101010116021405022e0c0c1602140512000000200e08040e0a54220101062505290009088e01021709160218180c022f04080c0d000516010906050401170d1f4904080404040401101100100ee0011202ad0109acbb95d6f706000c02a701038ee9879cfd06000702a101efa5b7c4cb050006029b016ce2bc93c505000502960132e193c4ed05001402910106e2d1c7bd0500050b8b010a028701050b8b010502820101ada9f4d90500060b8b0180afc69f7be78a9b748df2b151d8b8ab4ee4c0d749f1c8e53bf4879739e3a6f33697c6b92ae597b529a2ae8926d9fbbb1b9dbdb91aa1c09d19d6a7d318e1b59f18d0c2f7179cb0bd10aba4ef0fe0f3ab50002d01b7013b0aa703001a03bf01d50113eb0241b79e97e0c10aa7269f098615e7dfb2caeb0d8b8684e08d05f9b1a588e304aeacd6f5af01fde5e1d8a10198a3bacec74fe1e7ec9924a0e9b19715e0bf9dc107a09589eb0782ccebd902abc4a3f302a0f0c2bf01b3dc95c55d0005028801f487971b9dbdb910aba4ef08a0bcb503f1f6bf02a090bd63caf36085bf1effa71d88d512ccb108b9ff05e89102e8d52f0006028801c31cff210aa706001a03bf01ea01030000200607021918280818130f030b12000703bf010f0702160211071818050d06181503011011000d03d10127b9020004001201d80109aea3b1bbd906000c01d201038fb6bb93f306000701cc01efd3f0a5c505000601c6016cf7caa8ab05000501c10132eb80c68305001401bc0106e3f9e1b305004c01b7012701001b01b70127b80113e30241c3f7daa1ef0aa926a1098615ebfd9e8ba50d8dcb9286e305fac5889aad04af998682a101fe9782de8f0198c181d2894ff1a5b79724a7ee8db915e4dbd4ef07a1c99ca50783fb9fd702abfeb59d02a1a8cb9101b3ff86ab748df2b13bffd7b91ba2e1f710aebae108a289bb03f2d79102a0c8b363de9d6098911f85a91d88d512cfff08bbd105e89102e99b01920006029701cd1cff210aa906001a03ce01dc01040000040c081904191503181b09070512000803ce0104031205030f0948171007020c000703ba010d020101011206171e1412021c190e0f000f06fc0126e3020004001201d30109b3dc84e9ff06000c01cd0103919ed6f8d506000701c701f0df9ac8b305000601c1016db6f4e6dd05000501bc013388c7c9c505006001b7012601001b01b70126e20113c70241ea84a1e5f90aaf26a7098615f8d6e0ccd30d959ab9fae505fe80b1cf8b04b1de93a8f701ffaae5efd9019999d6dccf509fde989124bcfca29f15f1b0faf907a5e5d3d3078886bbd102adace99b02a2d0e58701b4e7d8dd748df2b13ca2c89f1bb2cfb110b7fcb708a6f0cd03f4f98702a1f09564989b60d0871f97af1d88d512dae908c0c705e89102eaed0192000502ab0133eb1cff210aaf07001902ab0113b101040000070c0432041202290619021204010e15000503d601010700810000000023bb02000c0006029c0116c0d28494ad06000602960109d2c7dd9b8106000c029001039bc2c9deab060007028a01f6f4dfb8cd050006028401709de5c8a305000501ff0134b084ddbb05001401fa0106fe9de7eb06ace1a0d70a000a01f001028ef5e09d05000501eb0101b2ecaeaf01a2c6d3ab0184bae2997fdfd7fd748df2b154a5b2ed51a5cfa149f1c8e53de89ce13bcee4e53697c6b92c93cbb32acac7ff37003501bc013401001b01bc0123ba0102070203040d3104190c07010c0543c1f68cbd870ad126c909860dc0b19c8c9b0691d0c6f9f504c090b484890285f097d3a7019d908e98b152a6f592ef25b4ccc2e116b994a88707bddc8dad079f9bafaf02b5898fe502aa89f7f901b9b8d6a3748df2b13de89ce11c8cbbcf10edf0c908c28eb30481e3f902a9a6eb66e0e5638cf91ffdd11d88d513989708dcb905e89102f49301caf96aa735951cff200ad109d509a90983038101e701a5694d372321150f0b070503011311dd010401c000130101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,1,true⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block8 (.nil))
      17 2543 0x2da10203000701d40102dfa5d9cbda9101d2e3b5e0cfd746a191f5c59d4482d7ebadff16d69da3e4d515eeffc9d0a90dcdab95bcb32c000601b40104c4b98794910287ebb1e69f019ea6ead6f952f5eedea725d8bdfca916ced8b0ff07c4f2e5d507a2c9d5a902aca7ef2f000603b30101b497f5e77886c0933c87fccd1ba6c4a310b0dc95150005028101f39c8502a1d98163ec8160c8ab0d001b0281012601001c028101a00102030005058a0112028401098896e9f7cf06000c01fe010382dcf8d2c506000701f801e884c8b1c305000601f20169bca0f3cd05000501ed01319c8fadb505001401e80106c8adc185050005058a010a01de010508cc010501d90101a8898d8105000508cc017cbd9fb77886c09308000508cc019baba34cb2d7af07000508cc018bc1ef388384ab07003501b7013101001b01b7012d8b0116c7023fb99fe5c5a909ff25f7098615938accc1e30cd89ffadad505e2a5e6a99b049db5a8f3c701f68ccce3890193d4ae889f4dac9890c123948afbef158c86caa907848298e306e7acdc8102a2b9c9ab02988f95d701aea2c5cd5e000503ac018bc1ef1ab3e3e10febef8708a69bd903e2e9d702a1d98160c8ab5d90d71e86ff1d88d51284990c81ed0681b302dddd01d1eb6aa731fb1bfb2109ff3b001a04e301c5010303000901d40102e1bfb2c99b9901d48cb7f8dd8f46d9bda89f8544b99dc4adf716e8b4c1b9fd1680c483c2f10dd89fc0efcb2c000601b40104c88ac0a5990289befaa897019fa5e2fec153b8ade0df25f6dacef116e0e9c8f707caf8c2fd07a8b3eff102ae98d78930000501d50101b5a8b49f78b6c7c73cb891b51bbcb6bb10bdedbd15000501da01f6acad02a2ccfd64bc8960eeff0d001b01da012601001c01da01cf010103000503a4011201dd01098be7a1c19306000c01d7010383f7e0c0b106000701d101e8e1b9f3b705000601cb0169e6bd9d9905000501c60131afe9afe105001401c10106cafdf4f105000503c2014c01b7012801001b01b7012cbb0116a3023fd2d2eac8850a8325fb0986159bc6a3c2d70cddaa95a88105e4cdacccaf049f8e878dab01f6ef8eeee501948fbc8fa34dcb93a6bd23a294b4b31594bfb9850786eabdd706ea89c3fd02a3adebff0298ffa6fb01aee8a7995e000503f901a2e2b31abeacdd0ff29aeb08a9c4f503e4aafb02a2ccfd60eeff5db5fb1e93831d88d5128bb50c81ed0683e702dee901d2bf6aa7328f1bfb210a833b001902c201169d010300000b030801191305020c21011412061a15000707ef010f07013105240516042c03020c0d000d07e6012bc9020004001202940109919ff4efb906000c028e010385dffca593060007028801e9ece496a50500060282016aa5e7dbcb05000501fd0131cdb0b3a305001401f80106cef6c2d305000507e2010a01ee010507e2010501e90101a9b1a6f70500050afe017db9e99178fed2d5748df2b14feacec54cff91d949f1c8e53ac5d39938bb8cfd3697c6b929e8cddb28aa9bc726d9fbbb30003501b701350a8903001a03a201c80115e5023ff8dfb28c8f0a892681098615a89fe684850ce4f9bd9c8305e888d6818d04a1d394b48101f882f280af0194e89199e94df9cc87b723b7a2c99915a194df8f078b86f58506ee94dff702a4dc9ffd029aa7c0f101afd0f9cb5d000501eb01c5d3991ace9a970ffbdcc108aec2df03e6ccf102a3faf761a8fd5dedf11ea5891d88d512969f0c81ed0687b502e0bb01d3bd6aa732ad1bfb210a893b001a03a201e40104000076170306120e0a1206180e2002010e14000a0481011201d80109938890d49b06000c01d2010386adb09c8906000701cc01ea9b9cf79f05000601c6016abaf5f0b105000501c10131d79db4b905001401bc0106d09edcc905004c01b7012701001b01b7012ba30115d9024085b8f4cdbd0a8b2683098615acbdd1c4bf0ce7becac2d905e99cb992d704a2bfc3c0f301f8b493869d019585d89dab4e8989d2b523bea7a5bb15a5b196bd078cbb87bf06efc393f502a596b1a7029adfc9c301aff3eab15e000502dc01d1a3bb1ad3bed50ffef2b308b097ad03e7adc302a4b4f561bca75e80c31eab8b1d88d51299ed0c81ed0688cf02e18101d3e76aa732b71bfb210a8b3b001a049301d1010300000e0404010114241e0901021618160214000526010e0915460603280518010a0b00074f01180417010101063d050e20020d010a011000062e010301040417020e16090318180e0a10040401120006078401040401173a0c5d050114042e1c0d07031011000509010107008104000d09f6011201e7010998c0e482c106000c01e101038895cc80eb06000701db01eba6c79a8d05000601d5016afaa0aee305000501d00131f4e4b7fb05001401cb0106d497aaab050005039c010a01c10105039c010501bc0101aab7eeef05003d01b7012a01001b01b7012ab701159f0240abc5bc91c70a912689098615b9979485ed0cef8df2b6db05ecd7e2c7b504a584d0e7c901f9c7f697e70195deada7f14eb7c2b3af23d3b5baa115b286bcc70790d7beed06f3ceafef02a6c4e5a5029c87e3b901b0dcbce3748df2b13af494a11ae3ac8f1088b48908b5959703e9cfb902a5e2ef61f6a55eb8b91ebd911d88d512a4d70c81ed068c9d02e2d301d4e56aa732d51cff210a91019e001901f601159b0103000029f302000a001201f801099c919bcc8506000c01f2010389b0b3eed706000701ec01ec83b8dc8105000601e6016ba4bcd8af05000501e1013288bebaa705001401dc0106d6e7de9706ace1a0d70a000a01d201028ef5e09d05000501cd0101aafb92eb01a2c6d3ab7ecfa7fd7a8ee8f1748df2b150c9dfa11a003901b7012e0a9503001a03a601f20114fb0240c4f8c194a30a95268d098615c1d2eb86e10cf4988d848705eeffa8eac904a6ddaf81ad01faaab8a3c3019699bbaef54ed6bdc9ab23e1bef2e515babfaba30793bfe3e106f6ab97eb02a7b987f9029cf7f4dd01b1a29eaf5d000501ef018bb4e51aedf58b108edfed08b8beb303eb90dd02a6d6eb629cf95edddd1ec9951d88d512abf30c81ed068ed102e3df01d5b96aa732e91cff210a953b001a03a601f9010400000402170f03020310641504020219121307051218000a0391011201d801099df9b7b0e706000c01d2010389fde7e5cd06000701cc01ecb1f1bcfb05000601c6016bb9caed9505000501c1013292abbbbd05001401bc0106d88ff88d05004c01b7012701001b01b70129d10114ef0240d1d283d5d10a97268f098615c5f0d6c79b0cf6dd9aaadd05f0938bfc9304a7c9de8e9f01fadbd9a9b10196b782b2b74ee5fb94a923e8c3cf8715bedbe2d10794f3f69b06f7d9cbe902a7f399a3029daffdaf01b1c58f95748df2b13b9785871af399c91091f5df08ba938103ebf1af02a790e962b0a35ef0af1ecf971d88d512afc10c81ed068feb02e4a501d5e36aa732f31cff210a9709d509a90983038101e701a5694d372321150f0b070503011314e8010301bb00170101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0x11bb0200050601b30100050601a90100053701a30210082e1b090d020414180d0a010f00067c01119d02131911011a041501021122010d0205011005119b02030000119b1d000506019701000506018d020100001185021b041c2c040110010610241302010e0511831a00054d01f90100050601f70100054701ed02110609272a18130b0e010a010c0f00051601dd020f042d0418092715060a020702010e0502000010d3022e0313090d0304062a1701010c0510d10203000010cb2e00050601bf0100050601bd0100050601b90201000010b702010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block10 (.nil))
      35 282 0x13cb0201020642341301140418050b04050e0513c70203000013b71b00050601a102010000139302100c07052a1a121e040e05010d0204061005138f1c00052b01f70100050601df0100050601d50100055701cf020a0418042902171d0118041301010e0512cd1400051b01cb020401160518144c260a080c1b01020f08100512c91600051d01c50271031c060c0615010215010218180e020405120512c31800051f01c10100053801b1021005031504182107051b180301150e0512af14000519019f02050c040319142f1d0c0c030114010e05129d02030000129702010000128d2000050601f30100052101f1021a0302030610042c04120303260a1801100511ef0203000011db0201000011d902012400450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block11 (.nil))
      35 394 0x16a302000506019102010000168502100e15011c0417011701100818020f08100516831c00051f01ff0100051f01bf02120204181412150409271f0101010e0515bd0203000015b30201000015af020f0204170401260516071403010f09031204120515ab02050b2a0c1706050230020b0506010e050400001595021d02150813040118090b03192a040201100515936200051901f70221111414010401022808021101050e0514f51400051b01f30211010304181813051008140405070c01100514ef1600051b01db02040e05010711182a05012f0e01080102100514d71600051f01c90100051f01bb026a07052e3319040e060c070401010e0514b90203000014ad0201000014a10205320e4c1204020f030303010c05149f3100054601fb021c01041816020f09330609070c0513f7020c2014042f190f0403050a0106010301100504000013ed02120e04140413171e180e0501070902040601120513eb4100051901e50210121216070318182c070e0402020e0513e30203000013e102011c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block12 (.nil))
      36 359 0x19f9022e02180c020405110811073007050c01100519f70204060604160204141818180414020b010506120504000019c10210020204121c1a2109200a010b010e0519bb0203000019a70201000019950210130f150318170112021c0313030e0519916300051b01fb021602043018110106090d01010a0e0d0c100518f71600052701db0100050601cb0201000018ab0203021d1305020904393f0801180c0c19100518a502030000189b2200052001e702100a040202173315030f01220a0101080201120502000017d91b00050601c30100053201bd021f0401092204111907181701030b0902100517b90278290b2a19010a0e0202090c0c0517b70205000017af02010000179b021204060f091814170301051103180c040801120517990203000017930201000016ff021b041409170b2105041413030f0c0e0516fb0203000016df020f080210110e01181502012f030a05010601120516dd0203018800470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block13 (.nil))
      36 3351 0xb8126f9098601e0c9d3ef80e34aedf1a580a148bcd6e9f1ab18949cf8d0b917a69e989f9d0ebfaafbc9ef2c000701cb01eab8fec3a502998ea29ecb01a8d5ae92ad58acdb9bf316000601cb018c98f0ab088488a5b907dfbfc89d02bffcafd502b4cbc7a901bffde9b378b283bd3fffa3911d8ba79f11b9fdf908e8c7c30493f3a902b3e4fb6ab0d566cca9218e811d88d513eee748000701cb0181a302000601cb01851cff250b8106001a01cb01f701000604e4018f2787098601e2e7a3a3fdcd4bcd8be1a9ef4998ed90c68518b2f9daecd717c3ef88e2b30ed1e2d08e812a000701ce01f0cbc5afab029bf3e5ace501aaabf081a3599d89f4bd16000601ce01aaebb785088ea3e7d707e9acc9b302c393a8fb02b7d483e701c1f1fefd1d000501ce01d0d4ff1db0a6d111d0979708f3e2ed049997e702b6ecb56bb7fb67cee721b88f1d88d514888926000701ce01858d02000601ce01cb1cff250b8f06001901ce011f8502000504e401e702000b93278b098601e3b8f0e9fcd94be8a5cdfef349b39889a7b118bbddade2bb17ccaadfe3a70ed784e8a1bd2e000701cb01f2aca2e0bf029cd9f8c39101aae9958ed759bd97a08916000601cb01b3cc94b1089199b1bb07ec94eea702c487cbcf02b8c4958b01c2b7e0c91d000501cb01e7f5c31dbaefcd11d6c2fb08f6fcf9049ad98b02b7dca16bdecf67f48b21c4931d88d5148fa526000801cb019901000601cb01df1cff250b9306001a01cb01e601000608800195278d098601e3e1d7ccfc9f4bf5f2c4a9b549c0adc5d88718c08f979dad17d0c8cba3e10ed9d5f4ab9b2a000701cb01f39cd1b989029d8d828ea701ab87e7d5b159cd9df5ef16000601cb01b7fcc3870892d496ad07edc980e102c4c1dcf902b8fc9ddd01c2dad1af78b283bd40f3c5e51dc0948b11d9d8ed09a2e5b331000501cb01b894976bf1f96886dd21ca951d88d51492f312000701cb0186df02000601cb01e91cff250b9506001a01cb01d7010006088001992791098601e4b3a592fbab4c918cb0feb949dad8beb9b318c8f2ea939117d984a2a4d50edef88cbed72a000701ce01f4fdaeea9d029df395a4d301abc58ce2e559edaba1bb16000601ce01c0dda0b30895c9e09107f0b1a5d502c5b5ffcd02b9ecaf8101c3a0b2fb1d000501ce018ae6a91dcadd8711e084d109a68ecf0f000501ce01b984836c98cd68ac8121d6991d88d5149a8f12000701ce0187eb02000501ce0137fd1cff250b9907001a01ce01b9010100001e8f02000b9f2797098601e5add9bbf9fd4cb9f393fdff4a8298f3cbb518d688a6c3e717e5dde4e6830ee6ebb0dbf134000701ce01f7cebaf3fb029f8cb2869501aca184b6f35a9dbfa2ed16000601ce01cdeeacb50899fa8ee707f4cddd8302c6e4b3cb02bb94c8f701c48985ad1d000501ce01add78f1ddacac111e9c6a709ab8cb90f000501ce01baabe56cd2cb68e3f721e89f1d88d514a4f912000701ce0189bd02000601ce019b1cff250b9f06001901ce011e8e02000501ce01d702000ba7279f098601e6d0f4c7f8954cf0a6eda8874ab6eee58e8d18e7cfccafaf17f6d592e7eb0ef1afe182e92e000701ce01fb8ff5d6a302a0d8d8b2ed01ad9bced1db5addd9fa8516000601ce01dfafe78d089fe5a2af07fa9ea6eb02c8ccf8f302bcf4ebbf01c594c8c51d000501ce01dc98971defdcb911f69def09b1def10f000601ce018bbd6d9ff369aebf2280a71d88d514b3b111000701ce018bd502000601ce01c31cff250ba706001a01ce01d6010200001dbb02000bab27a3098601e7a2c28df7a14d8bc0d9fd8b4ad199ddefb918f0b39fa59317ff90e9e8df0ef6d1f996a534000701cb01fcf0d387b702a1beebc99901add8f3df8f5afde7a5d116000601cb01e890c4b908a2daec9307fd86cbdf02c9c19bc702bde4fce301c5daaa911d000501cb01f3b8db1dfaa5b511fcc9d309b5888d0f000501cb01bcfba96dc6c769d3e3228cab1d88d514bacd12000701cb018ce102000601cb01d71cff250bab06001a01cb01070ce701ad27a5098601e7cba8f0f6e74d998dd0a7cd4adeaf9aa08f18f4e588e0851883aed5a9990ef9a385a0832a00070eb501fde181e08102a1f1f594af01adf7c6a5e95b8dedfbb716000601cb01ecc0f38f08a495d18507febade9902c9fbacf102be9d85b501c5fd9af778b283bd41ff88fd1dffc9f311ffdfc509b6dcdb31000501cb01bdb39f6dd9f169e6b52292ad1d88d514be9b12000701cb018da702000601cb01e11cff250bad06001a01cb01ad01010000000bb327ab098601e8c5dd99f5b94dc1f4b3a7934b85efcfb2911981fac590db18908897eac70f8196a9bd9d31000701ce0180b28de9df02a38b91f5f101aed3bdf9f75bbe81fce9160006039c01f9d1ff9108a8c5ffdb0882d795c702cba9e0ef02bfc59fab01c6e5eda91d000501ce01a1f9e31e8fb7ad1289a19b09bbdac50f000501ce01bedb816e93ef6a9eab22a4b31d88d514c98512000701ce018ef902000501ce0138ff1cff250bb307001901ce011d85010100001cbb02000bbf27b7098601eabac5ebf2dd4e93c1f9a69f4bd4f0b9d695199ca5bdf28718a9bb9ceda30f90fcf1f7d135000701ce0185d4a5fd9b02a5bdcbb8f501b08bada2935c9ea9ffcd16000501ce011993f4979508b1a6dd87088b9084a302ce86c8eb02c295d39701c8b7928d78b283bd42e7dbaf1eaf92a1129ca4c709c5d69932000501ce01c1aac56f87eb6b8e9722c8bf1d88d514ded912000701ce01929d02000601ce01bb1cff250bbf06001901ce011cba02000501ce01ff02000bc927c1098601ec86c7daf0bb4ed7c2c8fae94c96dbe7c9c319b29ecd98c118bed0b6afc50f9e92aea8a72e000801ce01868fb88d02a7bcfbb0e301b1a4ca83d55ceecbaccb15000601ce01b6bea1cf08b8ccd5c1089294e0c502d0a99fbd02c4adfeb101c9e5c68b1d000501ce01a1ecd91ec9c8d712ac928109cdfd9f0f000601ce01c2936fe8bd6bebb122e6c91d88d514f0df11000701ce0194fb02000601ce01ed1cff250bc906001a01ce01fe01000504e701f302000bcb27c3098601ecafaebdf0814ee58fbfa5ab4ca3f1a3fa9919b6d0b6d3b318c2eea1efff0fa0e3bab2852e000701cb018af6be90d702a7f084fbf901b1c39ccaaf5cfed282b116000601cb01badad8fd08ba87bab30893c8f2ff02d0e3b0e702c4e6878301ca88b6f11d000501cb01adbcfb1eceed9512afa7f309cfd1ed04f6c0cb02c3fa896ffbe76bfe8322eccb1d88d514f4ad26000701cb0195c102000501cb0139f71cff250bcb07001a01cb01f201000604e701cf27c7098601ed80fc83ef8d4f80a9abfaaf4cbe9c9cdbc519bfb489c99718cba9f8f0f30fa685d2c5c12a000701ce018cd79bc1eb02a8d69892a501b280c1d7e35d9edfadfd16000601ce01c393c7d908bcfd84970896b197f302d1d7d3bb02c5d698a701cace98bd1d000501ce01c4ddbf1ed9b69112b5d3d709d2fb890f000501ce01c4e9f570a2bb6ca3a722f8cf1d88d514fbc912000701ce0196cd02000601ce018b1cff250bcf06001a01ce01db010100001bd102000bd127c9098601eda9e2e6eed34f8df6a2a4f14ccbb1d98c9b19c3e5f3848918cfc7e4b1ad0fa8d6decf9f34000701ce018dc7ca9ab502a989a1ddbb01b29f949ebd5daee683e316000601ce01c7afff8708beb7e9890897e5aaad02d291e4e502c68ea0f901caf189a31d000501ce01d0ade11ededacf12b8e9c909d4cfd70f000501ce01c5a1eb70b5e56cb5f922fed11d88d514ff9712000701ce01979302000601ce01951cff250bd106001a01ce01d0010200001bbb02000bd527cd098601edfbb0aceddf4fa9908ef9f54ce5dcd1edc719ccc9c5f9ed18d883bbb2a10fadf8f6e2db34000701cb018fa8a7cbc902a9efb4f3e701b2dcb9abf15dcef3afaf16000601cb01cfe8ede308c1adb2ed089acdcfa102d38687b902c6feb29d01cbb6eaef78b283bd43e7cea51ee9a3cb12bf95ad09d7f8f331000501cb01c691d770dcb96cdb9d238ad51d88d51586b312000701cb01989f02000601cb01a91cff250bd506001a01cb01ba01020000000bdb27d3098601eef5e4d5ecb14fd1f6f1f9bb4d8d9d86ffc919d9df82aac318e4dcfdf3cf0fb5ec9afff531000601ce010591f9b3d5a702ab88d1d5a901b3b8b0ffff5dff87b0e12fcd9e94e718dcbe93ed08c5dde1c3089eea86cf02d4b4bbb702c8a6cc9301cc9fbda178b283bd448abf8b1ef9918512c8d78309dcf6dd4e000501ca01c7b9b97196b76d9393239cdb1d88d515919d12000701ca0199f102000501ca013ac71cff250bdb07001901ca011b99010100001adb02000be727df098601f0eacda7e9d550a3c4b7f8c74ddc9df1a3cd19f489fb8bef18fe9082f6ab0fc5d2e3baa908e28aa2b3c5048bd1cbe4ed02adbb8b98ad018ee7dabeb54ae78ae9eb29c4aecad714b3b1bfe308cebebeef06e6bb95a102d791a3b30298f4ddb9019387b3df4cceb0e126d9fbbb12dbdaaf09e6f2b1058de18f02ca88fd728ab36e82ff23c0e71d88d515a6f10c81ed05e891039d9501caf96aa73b831cff240be709d509a90983038101e701a5694d372321150f0b07050301131ada010200001a9f020101d400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1237,2,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block14 (.nil))
      36 3669 0x32e5020009e125d9098602cbe584d4938501c789b5ffa58342ade7aab781409fa18bbbcb15b58b83e99914d3cafffafd0cecd3b5bf8f05ebc8e9e2c104a49be7958501f998a3a0eb0195c1e1fa8d4bc3fcabdf23ccce96fd14ccdc8bf7078fa99e9906eef483fd029bd1c5b56c000601d501aa97a9d34dadc1bd38dd8df119e4c0bf0fbca6d9088da6c703d7c089029af39f5ea6b55db2b91dace11d88d511ce870880c905efad02d5c301ccf566c330e51bfb2609e144001901d50132e40102000030e3020009eb25e3098602ceb987e2b9f701c8d5b7eea2e142f1e7fa8bcb40e18cb9aef915cb84938fd314e8e099bd9f0cf9e8f1efe505f1c6f9ca8b04a8cdd0cff701fb97d398d90196dafedbcf4c91b0a2d523f18bf19f14e1eaa0dd0796cf96d306f5f8e09f029df49c8772000601d501abc5ddd14dfce4df39979f9b19fef6f50fcc94930883aaf303dba3a3029897ab5f87875db2b91dcaeb1d88d511e08d0888e305f5af02d8a101cec766c331971bfb2609eb44001901d50130e2010200002dcb020009fd25f5098602d39d8dafb39101cbc4d4e99ed743ec9ca38a9d41d7cdd8e4ff15f2c4c8a1d5158eece181a90d91c2dec7b33c000701d201b0c0f4ed9101fee3a9bd9f0198eee5d7f95089a2fda724b2e1ada915eba0e7ff07a3e0a2d50782ce86a902a1ffb8812f000601d201adffd4e7748df2b139fff1cd1aaebfa30fe8d99508a4c78b03e2898502a19f8360b5815db2b91e80fd1d88d51280cb0c81ed06809902dd9701d1c16aa731f11bfb2609fd44001a01d201ca01000503a70109ff25f7098602d3e18dff87db01cbedbbcc9e9d43f9e999b4df41e4e39595d515f6f6b1dcc715938accc1e30d9493ead19132000701d501b1b1a3c5db01ff96b388b501998db89ed35099a9d38d24ba87a5e315efd196d507a59b87c707848298e302a2b9c9ab0298f4ddb901aea2c5cd39000501d5018bc1ef1ab3e3e10febef8708a69bd903e2e9d702a1d98160c8ab5db2b91e86ff1d88d51284990c81ed0681b302dddd01d1eb6aa731fb1bfb2609ff3b001901d5012d0100050bc1012cd102000a8325fb098602d4e98f9eb0ef01ccbf89929da94495838689e341ff8e8df78115ffda84d2ab159bc6a3c2d70d99b682e4cd36000701d201b39280f6ef01fffcc69ee10199caddac8750b9b6fed924c8d396d715f8b1f48107a890d1ab0786eabdd702a3adebff0298ffa6fb01aee8a79939000501d201a2e2b31abeacdd0ff29aeb08a9c4f503e4aafb02a2ccfd60eeff5db5fb1e93831d88d5128bb50c81ed0683e702dee901d2bf6aa7328f1bfb260a833b001901d2012cd0020006129501892681098602d6b5918daecd01cdb9bdbb9bfb44bde9e989a942a6cec38983168cefc1838115a89fe684850da1a9a781e731000701d201b5e38d80cd028195e380a3019aa6d5809550e9cb808b24dec580851685c3808307acc18081078b86f58502a4dc9ffd029aa7c0f101afd0f9cb39000501d201c5d3991ace9a970ffbdcc108aec2df03e6ccf102a3faf761a8fd5dedf11ea5891d88d512969f0c81ed0687b502e0bb01d3bd6aa732ad1bfb260a893b001a01d201dd01000601d2018b2683098602d6f991dd839701cde2a49e9bc144cbb6dfb3eb42b3e3ffb9d91691a1aabdf315acbdd1c4bf0da3fab38bc531000701d201b6d3bbd9970281c8eccbb9019ac5a7c6ef50f9d1d5f124e5eaf8bf1689f3aed907adfbe4f3078cbb87bf02a596b1a7029adfc9c301aff3eab139000501d201d1a3bb1ad3bed50ffef2b308b097ad03e7adc302a4b4f561bca75e80c31eab8b1d88d51299ed0c81ed0688cf02e18101d3e76aa732b71bfb260a8b3b001901d2012bb702000601d201912689098602d8c593cc80f501cedcd8c79a9344f49dc2b3b142dba4b4cbdb169eb6e6eec915b9979485ed0dabedd7a8df31000701d201b9a4c7e2f50282e289acfb019ba19f9afd51a9e5d7a324fbdce1ed169784badb07b2ac93c90790d7beed02a6c4e5a5029c87e3b901b0dcbce3748df2b13af494a11ae3ac8f1088b48908b5959703e9cfb902a5e2ef61f6a55eb8b91ebd911d88d512a4d70c81ed068c9d02e2d301d4e56aa732d51cff260a9179001a01d201cb01000601d20195268d098602d9cd94ebaa8901cfaea68d999f458fb7af88b542f5cfadad8716a79ab9e4ad15c1d2eb86e10db18fefbc9b31000801d20185a594890283c89cc3a7019bdec4a8b151c9f382ef258aa8d2e1169fe5988707b5a1ddad0793bfe3e102a7b987f9029cf7f4dd01b1a29eaf38000501d2018bb4e51aedf58b108edfed08b8beb303eb90dd02a6d6eb629cf95edddd1ec9951d88d512abf30c81ed068ed102e3df01d5b96aa732e91cff260a953b001901d2012a8502000601d20197268f098602da9195bafed301cfd78cf098e5459d84a5b2f74382e4e9dddd16abcca39f9f15c5f0d6c79b0db3e0fbc5f931000701d201bbf5d3ecd30283fba68ebd019bfd96ef8b51d9f9d8d52591cecb9b16a495c6dd07b6dcc29f0794f3f69b02a7f399a3029daffdaf01b1c58f9539000501d2019785871af399c91091f5df08ba938103ebf1af02a790e962b0a35ef0af1ecf971d88d512afc10c81ed068feb02e4a501d5e36aa732f31cff260a973b001a01d201e30100050eed010a9b2693098602db9996daa7e701d0a8dab697f145b89e9287fb439d8fe2bf8916b4aff6958315ceacadc88f0db98393d9b532000701d501bdd6b19de70284e1b9a4e9019cbabbfcbf51fa8784a125a09abc8f16acf6a48907b9d28c830797dc9b8f02a8e7bbf7029ea08ed301b28af0e139000501d501aea5cb1afde2c51098a1c308bdbc9d03edb2d302a884e562d6f75f95d31edb9b1d88d512b6dd0c81ed06929f02e5b101d6b76aa733871cff260a9b3b001901d50129a10101000027e702000aa7269f098602deb19ab8a3a301d29dc38895954689ebd8878743ec90cce38d16cedaeef6af15e7dfb2caeb0dc8e9dc93e93c000701d501c2f8c9b1a3028793f2e7ed019df2aba4db52daaf878525cbfe8eeb16c798bc8d07c2b2e9af07a09589eb02abc4a3f302a0f0c2bf01b3dc95c539000501d501f487971b9dbdb910aba4ef08a0bcb503f1f6bf02a090bd63caf36085bf1effa71d88d512ccb108b9ff05e89102e8d52f000601d501c31cff260aa706001a01d501e60102000027c902000aa926a1098602def59b87f7ed01d2c6a9eb94db4697b8ceb1c943f9a68993e316d38cd8b1a115ebfd9e8ba50dcbbae89dc73b000701d501c3e8f889ed0287c6fcb383019e90fdebb552eab5dceb25d3a487a516cbc8eae307c3edcea107a1c99ca502abfeb59d02a1a8cb9101b3ff86ab748df2b13bffd7b91ba2e1f710aebae108a289bb03f2d79102a0c8b363de9d6098911f85a91d88d512cfff08bbd105e89102e99b6d000601d501cd1cff260aa906001901d5012701000503aa0126f302000aaf26a7098602e0c19cf6f5cb01d3c0de9493ad46c09fb1b18f44a0e6bea5e516e0a294e1f715f8d6e0ccd30dd3ae8cbae136000701d501c6ba8493cb0288e09994c5019eecf5bfc3539ac9de9d25e995f0d316d8d9f6e507c89dfcf707a5e5d3d302adace99b02a2d0e58701b4e7d8dd78b283bd3ca2c89f1bb2cfb110b7fcb708a6f0cd03f4f98702a1f09564989b60d0871f97af1d88d512dae908c0c705e89102eaed6d000501d50133eb1cff260aaf07001901d50126f202000501d501c902000ad126c9098602e9c5a7c193b501d8f6b1a78bd348a7bb8d83f14680d3c0e19b17aaf195cb8916c0d28494ad0e8090d9e09f35000701d501d5b09df5b5028fc4bc92bb01a2f5f0f1bd55abbb90e326e59af0ad17a390909b07e185b08907bddc8dad02b5898fe502aa89f7f901b9b8d6a378b283bd3de89ce11c8cbbcf10edf0c908c28eb30481e3f902a9a6eb66e0e5638cf91ffdd11d88d513989708dcb905e89102f4936d000601d501951cff260ad106001a01d501c801020000238702000ad726cf098602eb91a9b0919301d9f0e5d08aa548d0a1f083b746a893f5f39d17b886d1fbdf16cdabc6d5db0e8883fdfdb93b000701d201d881a9ff930290ddd8f3fd01a3d1e8c5cb55dbcf929526fb8cd9db17b0a19c9d07e5b5dedf07c1f8c4db02b6b7c3e302abb291ef01baa1a8d539000501d2018b8dc71c9ca98910f7b29f08c6f5c5048485ef02aacecd679ae363c4ef208fd71d88d513a38126000701d201f5e502000601d201b31cff260ad706001901d201238602000603a701dd26d5098602ecddab9f8ef101daeb99f988f748f988d382fd46cfd4ab859f17c59c8eacb516da858997890e8ff7a29ad331000701d501dad2b688f10291f6f5d5bf01a4ade099d9568be393c72790fec38917bdb2a89f07e9e68db507c694fc8902b7e5f7e102acdaabe501bb89fb8739000501d501adfead1cac96c31180f3f508cbdcd70486a7e502abf6af67d4e163fce520a1dd1d88d513adeb26000701d501f7b702000601d501d11cff260add06001901d50122c70101000021f702000ae526dd098602eeedaddde19901dc8eb585878f49afbcacad854784aa9cc7f717d6e3b497fd16eafcb798f10e9abbd2c1cb3c000701cb01de93f0eb990293c39c829701a5a8aab4c156cbfdeadf27ae96a4f117cef3e2f707efd1a0fd07cbe5c5f102b9cebd8902aebacead01bc95be9f78b283bd3edcbfb51cc1a8bb118dcbbd08d290ef0489aaad02add68768a28964c7ad20b9e51d88d513bca364000701cb01f9cf02000501cb0135f91cff260ae507001901cb0121f601020000000af726ef098601defdd28083854aa9f0d5abd747faebbbfdfd17fea3e9a9ff179188fedcfb0eb295bf999908e28aa2b3c504e6879588b302978ef2a6dd01a7bc91b0eb57dcb9eef52fcd9e94e717f6a786fd07fce2acff07d8baebfb02bdd9d98302b2b39c8f01becfb5b578b283bd3fc591e71cf0f0e911aa90bf08e0c6a50490908f02b1cdad69d08365ef8f20eff71d88d513dce10c81ed05e89102fec501caf96aa736d31cff250af709d509a90983038101e701a5694d372321150f0b070503011320cd010101cf00450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_19Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1237,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0x11bb0200050601b30100050601a90100053501a30203180441020418051d0e01010c05020000119d020502050c0815070c0b7203041e15090d1005119b02030000119b30000506019701000506018d020100001185021b01040b0b100a04141502191d070a010101120511831e00055101fb0100050601f70100054b01ed0206071502011818150201063303090301101300051a01dd0208070d0c081c072603110203021b06050a01120502000010d30225360a0701301702080510d10203000010cd2e00050601bf0100050601bd0100050601b90201000010b702010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1237,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block16 (.nil))
      35 276 0x13cb02081327022f19160b010805020c0513c70203000013b71900050601a1020100001393020c091c1810080a0b010206120b0d090a05011205138f1e00052b01f70100050601df0100050601d50100055101cf020d0c0c0a142304032f01130302010e0512cd1400051701cb02180133220a1c1b0e040101020c0512c91200051b01c5020d02040d2e0e0b0d1817011003030102100512c31600052101c10100053801b302050c05071c1103100818180903040801100512af16000517019f020d0d1817170c0d01070527160c05129d02030000129702010000128d1e00050601f50100052101f1020e08040413011f0b1d01181803140101100511ef0203000011db0201000011d902012400450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1237,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block17 (.nil))
      35 388 0x16a3020005060191020100001685020b0d0b190b2c1108040414020e090e0516830203000016812000051f01bf02120c02290707111203032f1108010e0515bd0203000015b50201000015af022d07183411020a0b04010a0515ab021a0b0d14170511020401181b0608073f000601cf01159502143404140e030301032f031402010e0515931500051901f7020f0d120614151f2c040204060b020e0514f51400051d01f30204110f1f01030118061101181602090b0401120514ef1800051901db020d230b0608212e030b07020501010e0514d71400051d01c90100051d01bb020a031f0a0a04380f010a1f080c0514b90203000014ad0201000014a10219170b01191701180b010c070c060e05149f3100054601fb021c28130f02110601180c150906010e0513f702062e0476070b0614041a090104050301100504000013ef020c0d240412021107220d010311010301100513eb4100051d01e70223071e14010312040d0d1813080807050101120513e30203000013e302012000450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1237,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block18 (.nil))
      36 599 0x19f902060206061206440301230d1102040101100519f7021501040218070c052f191404020701060306120504000019c1026a080607110c0c161a17010c0c020702010d120519bb4800050483010c8d2885098601ee8de4a698a34fafa1b7b2e14cebd4f8bceb4a8de7d3979719cec6fdbef918d9f7f187dd0ee994ddb7eb06fe93adeea103f981bfc9a1029982b6d2990189ddbff1894892bff89720e5bffcb913d6bffdef08c281d3f9068fece6b302dfe1ecd101d387c197748df2b13697c6b91eebd4df0ee3c1e107dee5bf04c8e095028e9bd774f9d16d99a724b38d1d88d515ebbb0c81ed05e891038fad01caf96aa730a91cff250c8d09d509a90983038101e701a5694d372321150f0b070503011319a701010000199502070a750b2c050a0d02010a05199101dc00051b01fd020905220d011602110713052101090501100518f71600052901db0100050601cb0201000018ab020c1a0c100c080a07040101131d0102070f01120518a502030000189d2400051a01e7021e0a0c041841071b040207090c0502000017d91500055101c5021b0312081701180b0804011206181801100517c31600055101bd02120648120301060e0203011805050c03100517b90212081a1c230a020c081f070106020601100517b70205000017af02010000179b02070401020b090301181576031a0a2601100517994c000517019502123105181106230d011305010c0517930203000017810215072c040c0c11040317010b0805090107010601140516fb0203000016e1020707290301030a0185010e1b0702021401100516dd02034f00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1237,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block19 (.nil))
      36 3434 0xb8126f9098602e8fda598efb901d8cb96a8c2ef489987b896a545f2dac8ddd717a69e989f9d16bc949bdd910dfdabdbacab33000701d501d4b99eb9b9028f8eb0dff701a2d5b6ece1559abb9abf16000601d5019ebed8d707dfbfc89d07bff58eff02bffcafd502b4cbc7a901bffde9b3748df2b13fffa3911d8ba79f11b9fdf9099297a731000501d501b3e4fb6ab0d566cca9218e811d88d513eee712000701d50181a302000601d501851cff260b8106001a01d501f7010100001f8702000b8f2787098602ecc8b298bdd701daded1a8a58148f4f0b88cab46cbcd9aa79917c3ef88e2b316d8de97baff0e8f8fb8bb853b000701d201daafe893d70291e79888f901a4a4a885af5686eaa7b116000601d201bc85dc9907e9acc9b307c9b9faf102c393a8fb02b7d483e701c1f1fefd1d000501d201d0d4ff1db0a6d111d09797099de7c90f000501d201b6ecb56bb7fb67cee721b88f1d88d514888912000701d201858d02000601d201cb1cff260b8f06001901d2011f8602000608980193278b098602edcbc898afbb01dbadaba89cbd498f8eb889bf46e5809fa9f517ccaadfe3a716e0f3a8c3c30e9499d388b131000801d50188c6adbb0292c9da94d501a4dfb68cb356a5e5bdad15000601d501c4becaf507ec94eea707cc96e2ed02c487cbcf02b8c4958b01c2b7e0c91d000501d501e7f5c31dbaefcd11d6c2fb09a190e504e089f702b7dca16bdecf67f48b21c4931d88d5148fa526000801d5019901000601d501df1cff260b9306001a01d501e7010100001ed902000b95278d098602ee8d9398a8ad01dbd4d8a8989b499c9db8888946f1d9e1eba317d0c8cba3e116e4fdf187e50e96dee0af873b000701d501dcf4f5baad0292fafb9ac301a4fcfd8ff556b5a388ab16000601d501c8db82a307edc980e107cdc596eb02c4c1dcf902b8fc9ddd01c2dad1af748df2b140f3c5e51dc0948b11d9d8ed09a2e5b331000501d501b894976bf1f96886dd21ca951d88d51492f312000701d50186df02000601d501e91cff260b9506001a01d501d801000501d501bb02000b992791098602ef90a9989a9101dca3b2a88fd749b6bbb8859d478b8ce6edff17d984a2a4d516ed938290a90e9be8fafcb335000701ce01decdd3d4910293ddbda69f01a5b88b96f956d49e9ea716000601ce01d193f0ff07f0b1a5d507d0a1fee702c5b5ffcd02b9ecaf8101c3a0b2fb1d000501ce018ae6a91dcadd8711e084d109a68ecf0f000501ce01b984836c98cd68ac8121d6991d88d5149a8f12000701ce0187eb02000501ce0137fd1cff260b9907001a01ce010509d7011e8f02000b9f2797098601dd99b9a882f149dde8b880fb47b199aeb28917e5dde4e68316f9b2dbdd8f0ea3b8a2f0b52f000701ce01e192e0fae70294f1a0b7e901a690e0a1bf5782d6ffa116000601ce01dde9978907f4cddd8307d4ad9ae102c6e4b3cb02bb94c8f701c48985ad1d000501ce01add78f1ddacac111e9c6a709ab8cb90f000501ce01baabe56cd2cb68e3f721e89f1d88d514a4f912000701ce0189bd02000601ce019b1cff250b9f06001901ce011e8e02000504e901d702000ba7279f098601deb6eda7f1e94a92a4b7fba347e3ffb8b7c117f6d592e7eb1789dcfdee970eadccd88b8d2e000701cb01e4c49daeaf0296b6a4cfa101a786fcafc757c0cdab9916000601cb01eedaf4c107fa9ea6eb07d9e6ead902c8ccf8f302bcf4ebbf01c594c8c51d000501cb01dc98971defdcb911f69def09b1def10f000601cb018bbd6d9ff369aebf2280a71d88d514b3b111000701cb018bd502000601cb01c31cff250ba706001a01cb01d6010006088b01ab27a3098601df85c7a7e9a54aacc2b7f8b747fdb2bdba9d17ff90e9e8df1791f28ef6db0eb2d6f2d8b92a0006088b0104e69cfbc893029798e6dafd01a7c28ab6cb57dfc8c1952df4bffb8317f793e39d07fd86cbdf07dcc3d2d502c9c19bc702bde4fce301c5daaa91748df2b141f3b8db1dfaa5b511fcc9d309b5888d4e000501d001bcfba96dc6c769d3e3228cab1d88d514bacd12000701d0018ce102000601d001d71cff250bab06001a01d001bb010100001daf02000bad27a5098601dfacf4a7e5834ab9d1b7f781488a8bfffbcb45c1f686b0f71883aed5a9991795fcd7bafd0eb59bffff8f06c6de97a2c140000701d00197ca87e0eb05000b01d00127f8a5d6fd05000501d00107febade9905000601d001c9fbacf104000701d001b4eed503000801d00111ffdfc509b6dcdb08000501d001bdb39f6dd9f169e6b52292ad1d88d514be9b12000701d0018da702000601d001e11cff250bad06001a01d001ae010200001d8702000bb327ab098601e0a2fba7d89d4ae0feb7f2df48b098c7bfd545e6d59397a918908897eac717a29cb187e30ebceba7f39106ca99c0d79f40000701d00198ddeaf2b505000c01d0018db3ebe304000601d00182d795c704000601d001cba9e0ef04000601d0018dffce8b04000901d00189a19b09bbdac507000501d001bedb816e93ef6a9eab22a4b31d88d514c98512000701d0018ef902000501d00138ff1cff250bb307001901d0011d86010200001cbb02000bbf27b7098601e28f89a7bed14bafd8b7ea9b48fcb1d6c7e946b093ace48d18a9bb9ceda317badbe4a1af0ecc89f7db9506d19093c0db41000701d0019b85b19504000d0cd001b7d0950300070cd0018b9084a304000601d001ce86c8eb04000601d0018f958cf704000901d0019ca4c709c5d69907000501d001c1aac56f87eb6b8e9722c8bf1d88d514ded912000701d001929d02000601d001bb1cff250bbf06001901d0011c01000507f2011bff02000bc927c1098601e3d3eaa7a9a74bf1a3b7e38d49bbf1a38ecf46edb1ece48b18bed0b6afc517cf90cef6d90ed8e3ba9cc306d6f38398cd3b000701c7019cfbd6b2ef05000c01c701dae7e2d904000601c7019294e0c504000701c701a99fbd03000701c70191d6d103000901c701ac928109cdfd9f07000601c701c2936fe8bd6bebb122e6c91d88d514f0df11000701c70194fb02000601c701ed1cff250bc906001a01c701fe010006039101cb27c3098601e3fb97a7a5854bfeb2b7e1d749c8cae5cffd18c2eea1efff17d39b97bafb0edba8c7c3992a000d01ca019dacf7b8dd05000c01ca01e1ecbefb04000601ca0193c8f2ff04000601ca01d0e3b0e704000701ca01aacbe303000901ca01afa7f309cfd1ed07000501ca01c3fa896ffbe76bfe8322eccb1d88d514f4ad12000701ca0195c102000501ca0139f71cff240bcb07001a01ca01f3010005039101dd02000bcf27c7098601e4c9f1a79cc14c98d0b7deeb49e1fdead2d918cba9f8f0f317dbb0a8c3bf0ee0b2e290c52e000e01c7018fb9c4b904000c01c701eff5f7bf04000601c70196b197f304000601c701d1d7d3bb04000701c701dcb68703000901c701b5d3d709d2fb8907000501c701c4e9f570a2bb6ca3a722f8cf1d88d514fbc912000701c70196cd02000601c7018b1cff240bcf06001a01c701dc010006039101d127c9098601e4f19ea7989f4ca5dfb7ddb549eed7ad948718cfc7e4b1ad17dfbaf187e10ee2f7efb79b2a000d01ca019ec0dacaa705000c06a801f6fad3e104000601ca0197e5aaad04000601ca01d291e4e504000601ca0190f5ab9904000901ca01b8e9c909d4cfd707000501ca01c5a1eb70b5e56cb5f922fed11d88d514ff9712000701ca01979302000601ca01951cff240bd106001a01ca01d1010100001bbb02000bd527cd098601e5bff8a78fdb4cbffdb7dac94a888ab296e318d883bbb2a117e7d08290a50ee8828a84c734000d01c7019fa39cd68305000c01c70185848ca504000601c7019acdcfa104000601c701d38687b904000701c701a795bd03000901c701bf95ad09d7f8f307000501c701c691d770dcb96cdb9d238ad51d88d51586b312000701c701989f02000601c701a91cff240bd506001a01c701ba010006039101db27d3098601e6b5ffa782f54ce7aab7d6a74aae96f9daed18e4dcfdf3cf17f3efdbdd8b0eefd1b1f8c92a000d01ca01a0b6ffe7cd05000c01ca019a92a18b04000601ca019eea86cf04000601ca01d4b4bbb704000601ca0191f1f4f304000901ca01c8d78309dcf6dd07000501ca01c7b9b97196b76d9393239cdb1d88d515919d12000701ca0199f102000501ca013ac71cff240bdb07001901ca011b99010100001adb02000be727df098601e8a28da6e9a94db684b7cde34afab088e38118fe9082f6ab188caf8ef6d70efef081e0cd08ba95bf8ad93b000701cd01a2dec68ae105000b01cd0129c4aecad705000601cd01a7a2f5ab04000601cd01d791a3b304000601cd019387b3df49f1c8e525a9e0a712dbdaaf09e6f2b114000501cd01ca88fd728ab36e82ff23c0e71d88d515a6f112000701cd019d9502000601cd01831cff240be706001a01cd01da01020000000bf327eb098601ea8e9ba6cfdd4e84deb7c59f4bc6c997eb9548eecbc6b0e91997c387f98718a4eec290a30f8e8ed1c8d106ef92a589df03f981bfc9a1029acfeedec90189ddbff1894892bff89728affdc4af13d6bffdef08afdbe48706c7bfffa502d9ee8baf028ef5e09d01949cf2cb49f1c8e526d9fbbb12eedddb09f0ee8504f6c0cb02ccd8c172feaf6baed923e4f31d88d515bcc50c81ed05e89103a0b901caf96aa73bbf1cff250bf309d509a90983038101e701a5694d372321150f0b07050301131a9f010101d000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block20 (.nil))
      36 3675 0x32e7020009e125d9098602bffeb59da89901bfff86ab988f3fffd7b988853dfae0fff0f714d3cafffafd13f5c6f187f10cb293b396cb05d0fd97a1c50490dbe6b29901f0a9dd8b9701909984d3c14bc3fcabdf22aac493f114ccdc8bf706eef483fd06d2f4d09f029bd1c5b50291c6948901aa97a9d36ffda0f538dd8df119e4c0bf0fbca6d907e8b3e303d7c0890290eb9b5ea6b55af9891dace11d88d511ce870880c905efad02d5c301ccf566c330e51bfb2609e101b6001901d50132e60102000030e5020009eb25e3098602c2c6ac9d84d301c1c3e7ab82e540c1a2b980f73ebaa0ccb7dd14e8e099bd9f1489fbdbdd9b0cbeecf5d7f905d6e086f9b70494f9d1f2d301f2a082a8bd0191ace7e58b4c91b0a2d522cddbe19b14e1eaa0dd06f5f8e09f06d9dcd495029df49c870293debfa301abc5ddd16ffda0f539979f9b19fef6f50fcc949307f0b58103dba3a3029382e95f87875bd6a31dcaeb1d88d511e08d0888e305f5af02d8a101cec766c331971bfb2609eb01bc001901d50130e4010200002dcd020009fd25f5098602c794cf9cc4d501c4a5fcaadcb341b7a9b8f4913facc6a383fb158eece181a914aedae8c3cd0cd5daedb3ff3c000701d2019cc8f9e6d501f5dbabdd9b0193b6e784dd4d9cdac5c3238d869fcd1587ea92fb0782ce86a906e5fea88302a1ffb8810297d78d8501adffd4e7748df2b139fff1cd1aaebfa30fe8d99508a4c78b03e2898502a19f8360b5815cfe851e80fd1d88d51280cb0c81ed06809902dd9701d1c16aa731f11bfb2609fd79001a01d2010608a30109ff25f7098602c7d69a9cbdc701c4cda9aad89141c4b8b8f2db3fb99fe5c5a915938accc1e314b2e5b187ef0cd89ffadad532000701d5019db5a8f3c701f68ccce3890193d4ae889f4dac9890c123948afbef158c86caa907848298e306e7acdc8102a2b9c9ab02988f95d701aea2c5cd39000501d5018bc1ef1ab3e3e10febef8708a69bd903e2e9d702a1d98160c8ab5d90d71e86ff1d88d51284990c81ed0681b302dddd01d1eb6aa731fb1bfb2609ff3b001901d5012da3010100002cd302000a8325fb098602c8d9b09cafab01c59c83aacfcd41ded6b8efef3fd2d2eac885159bc6a3c2d714bafac290b30cddaa95a8813c000701d5019f8e878dab01f6ef8eeee501948fbc8fa34dcb93a6bd23a294b4b31594bfb9850786eabdd706ea89c3fd02a3adebff0298ffa6fb01aee8a79939000501d501a2e2b31abeacdd0ff29aeb08a9c4f503e4aafb02a2ccfd60eeff5db5fb1e93831d88d5128bb50c81ed0683e702dee901d2bf6aa7328f1bfb260a833b001901d5012cd2010200002bdf02000a892681098602ca9e919c9a8101c6928aaac2e7428683b8ebcd3ff8dfb28c8f15a89fe6848514c79a9bdd990ce4f9bd9c833c000701d201a1d394b48101f882f280af0194e89199e94df9cc87b723b7a2c99915a194df8f078b86f58506ee94dff702a4dc9ffd029aa7c0f101afd0f9cb39000501d201c5d3991ace9a970ffbdcc108aec2df03e6ccf102a3faf761a8fd5dedf11ea5891d88d512969f0c81ed0687b502e0bb01d3bd6aa732ad1bfb260a893b001a01d201de01000603a7018b2683098602cadfdc9c92f301c6b9b7aabec5429392b8ea974085b8f4cdbd15acbdd1c4bf14cba4e4a1bb0ce7becac2d931000701d501a2bfc3c0f301f8b493869d019585d89dab4e8989d2b523bea7a5bb15a5b196bd078cbb87bf06efc393f502a596b1a7029adfc9c301aff3eab139000501d501d1a3bb1ad3bed50ffef2b308b097ad03e7adc302a4b4f561bca75e80c31eab8b1d88d51299ed0c81ed0688cf02e18101d3e76aa732b71bfb260a8b3b001901d5012bb9010100002acd02000a912689098602cca4bd9bfdc901c7afbeaab1df42babfb8e5f540abc5bc91c715b9979485ed14d7c4bdeea10cef8df2b6db3c000701d201a584d0e7c901f9c7f697e70195deada7f14eb7c2b3af23d3b5baa115b286bcc70790d7beed06f3ceafef02a6c4e5a5029c87e3b901b0dcbce3748df2b13af494a11ae3ac8f1088b48908b5959703e9cfb902a5e2ef61f6a55eb8b91ebd911d88d512a4d70c81ed068c9d02e2d301d4e56aa732d51cff260a9179001a01d201cc01000604f90195268d098602cda7d39befad01c7fe98aaa99b42d4ddb8e38940c4f8c194a315c1d2eb86e114dfd9cef6e50cf4988d848731000701d201a6ddaf81ad01faaab8a3c3019699bbaef54ed6bdc9ab23e1bef2e515babfaba30793bfe3e106f6ab97eb02a7b987f9029cf7f4dd01b1a29eaf39000501d2018bb4e51aedf58b108edfed08b8beb303eb90dd02a6d6eb629cf95edddd1ec9951d88d512abf30c81ed068ed102e3df01d5b96aa732e91cff260a953b001901d2012a8702000608a00197268f098602cde99e9be89f01c8a5c5aaa4f942e1ecb8e1d340d1d283d5d115c5f0d6c79b14e3e497bb870cf6dd9aaadd31000701d501a7c9de8e9f01fadbd9a9b10196b782b2b74ee5fb94a923e8c3cf8715bedbe2d10794f3f69b06f7d9cbe902a7f399a3029daffdaf01b1c58f9539000501d5019785871af399c91091f5df08ba938103ebf1af02a790e962b0a35ef0af1ecf971d88d512afc10c81ed068feb02e4a501d5e36aa732f31cff260a973b001a01d501e50101000029a302000a9b2693098602ceecb49bda8301c8f49faa9cb542fc8ab8dee740eb8588d8ad15ceacadc88f14ebf9a8c3cb0cfbe7b4f8893b000701d201a9a2bca88301fbbe9bb58d0196f290b9bb4f84f6aaa523f6cd87cb15c794d1ad0797dc9b8f06fab6b3e502a8e7bbf7029ea08ed301b28af0e139000501d201aea5cb1afde2c51098a1c308bdbc9d03edb2d302a884e562d6f75f95d31edb9b1d88d512b6dd0c81ed06929f02e5b101d6b76aa733871cff260a9b3b001901d20129a202000603a701a7269f098602d1f5f69bafaf01cae0adaa82e943cae4b8d6a341b79e97e0c115e7dfb2caeb1584b8dbdd970d8b8684e08d31000701d501aeacd6f5af01fde5e1d8a10198a3bacec74fe1e7ec9924a0e9b19715e0bf9dc107a09589eb0782ccebd902abc4a3f302a0f0c2bf01b3dc95c539000501d501f487971b9dbdb910aba4ef08a0bcb503f1f6bf02a090bd63caf36085bf1effa71d88d512ccb108b9ff05e89102e8d52f000601d501c31cff260aa706001a01d501e70101000027cb02000aa926a1098602d2b7c19ba8a101cb87daa9fec743d7f3b8d4ed41c3f7daa1ef15ebfd9e8ba51588c3a4a1b90d8dcb9286e33b000701d201af998682a101fe9782de8f0198c181d2894ff1a5b79724a7ee8db915e4dbd4ef07a1c99ca50783fb9fd702abfeb59d02a1a8cb9101b3ff86ab748df2b13bffd7b91ba2e1f710aebae108a289bb03f2d79102a0c8b363de9d6098911f85a91d88d512cfff08bbd105e89102e99b6d000601d201cd1cff260aa906001901d20127ca02000606cb01af26a7098602d3fca29b92f701cbfde1a9f1e143ffa0b8d0cb41ea84a1e5f915f8d6e0ccd31594e2fdee9f0d959ab9fae531000701d201b1de93a8f701ffaae5efd9019999d6dccf509fde989124bcfca29f15f1b0faf907a5e5d3d3078886bbd102adace99b02a2d0e58701b4e7d8dd748df2b13ca2c89f1bb2cfb110b7fcb708a6f0cd03f4f98702a1f09564989b60d0871f97af1d88d512dae908c0c705e89102eaed6d000501d20133eb1cff260aaf07001901d20126f302000601d201d126c9098602dcd79d9a9a8901d19adea9a99f45de9fb8b8b543c1f68cbd8716c0d28494ad15da96cef6e10dc0b19c8c9b31000701d201c090b484890285f097d3a7019d908e98b152a6f592ef25b4ccc2e116b994a88707bddc8dad079f9bafaf02b5898fe502aa89f7f901b9b8d6a3748df2b13de89ce11c8cbbcf10edf0c908c28eb30481e3f902a9a6eb66e0e5638cf91ffdd11d88d513989708dcb905e89102f4936d000601d201951cff260ad106001a01d201c901010000000ad726cf098602de9bfe9a84df01d290e5a99cb94685ccb8b49343e882d4819116cdabc6d5db15e6b6a8c3c70dc880c4809d38000701d501c2d5c1aadf028783fae4f1019de8e3a2f752d5adf3e925c9dad7c716c5e9ce9107c1f8c4db07a3a6cba902b6b7c3e302abb291ef01baa1a8d539000501d5018b8dc71c9ca98910f7b29f08c6f5c5048485ef02aacecd679ae363c4ef208fd71d88d513a38126000701d501f5e502000601d501b31cff260ad706001901d50123870101000022c902000add26d5098602dfe0df99efb501d386eca98fd346acf9b8aff1448e8f9bc59b16da8589978915f2d68290ad0dcfcfebf49f3c000701d201c59aced1b5028897ddf6bb019ec1b8adbd5383e6d4e325dee8ecad16d2bef49b07c694fc8907a7b1e7a302b7e5f7e102acdaabe501bb89fb8739000501d201adfead1cac96c31180f3f508f4a4ab0f000501d201abf6af67d4e163fce520a1dd1d88d513adeb12000701d201f7b702000601d201d11cff260add06001901d20122c802000503a7010ae526dd098602e1e78b99d2fd01d4a4a0a8fecb46e1b5b8aa9944c0f5a5cad316eafcb798f1168380a4a1b50dd9e4a18ef732000701d501c8cc8b84fd0289dce28df3019fb7d4bbc553c1dd80db25fafbddb516e3b0d1d307cbe5c5f107acebb79b02b9cebd8902aebacead01bc95be9f748df2b13edcbfb51cc1a8bb118dcbbd08faf6e34d000501d501add68768a28964c7ad20b9e51d88d513bca312000701d501f9cf02000501d50135f91cff260ae507001901d50121f70101000020cf02000af726ef098602e6b5ae9992ff01d786b5a8d89947d7bcb89db345b39afc96f1179188fedcfb16a7dfb187e70df0d298eafd08ba95bf8ad904d09bb2f8ff028d988bc2d101a1c1d3db9754cd87a3c92df4bffb831789b0c3f107d8baebfb07b98d8b8902bdd9d98302b2b39c8f01becfb5b5748df2b13fc591e71cf0f0e911aa90bf0989f0a104e089f702b1cdad69d08365ef8f20eff71d88d513dce10c81ed05e89102fec501caf96aa736d31cff260af709d509a90983038101e701a5694d372321150f0b070503011320ce010201d900450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1981,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2513 0xfc32bb5098608f5b5eebbbd06c585aeeff102fcbccfbebf01e4a4afd8d977c9f4b4c736ad9dd28920ceabb19f0aefb990b50ac390858738000601af01c185acad028dcdc6a701c0b9938159e7bc8912000501af01c19dd503000501af019585bb03c096c307000601af01a5ad59d1a72ed8c31cf6cf1481af09aba711000a01af01d501000601af01c301001a01af01b9010005038701b302000fc92bbb098608f8ef84d1b706c7c8f2aad302fdcfd6f0bd01e4fccddd8b77f890aad536c29ed99b20daf8e8dd0af3d2f89f0ac798dc953a000601d801c2b2f487028e9ec5d101c183c4835a8a979b12000501d801c8cc9303000501d8019899b103c19d9507000501d80195df8759d1a72eeac91cf6cf14898d09aef512000901d8016cff02000601d801c901001a01d801b201020000010b0c0613052d0317010414060609010102120000000a0204580415210c040502020c28000a13cd010fcd2bbf098608fb9593b5b306c9a0c9fcbf02feb1dbe79101e5b7b78ad77896f8a48936d09fb3a720e3acb8b10af6b9bdbb0ac9f3ebc937000701af01a6cec3028ee3fbf501c1b58faf5aa1a9a711000501af01cef3ff03000501af019aa6d503c290c907000601af0185c359d1a72ef6cd1cf6cf148ea109b1a911000a01af019b01000601af01cd01001a01af01ad0101000011ab02000fcf2bc1098608fca89ae7b106ca8cb5e5b502fee2dea2bb01e5d4ebe1bd78a6aca0e336d79fe0ad20e7c6a09b0af7ece0890acba1b3a340000601af01c3e0bbe1028f86d78701c1cdf5855aacf2ad12000501af01d287f503000501af019bada703c2caa307000601af0198e159d1a72efccf1cf6cf1490eb09b2c311000a01af01a901000601af01cf01001a01af01aa01000501af01a702000fd32bc5098608fecea9cbad06cbe48db7a102ffc4e3998f01e68fd58f8978c5949a9736e5a0bab920eff9efef0afad3a5a50acdfcc2d73a000601af01c4d4969d028fcc8dab01c1ffc0b15ac484b912000501af01d8afe103000501af019dbacb03c3bdd707000501af0196bf9d59d1a72f88d31cf6cf1495ff09b4f712000a01af01c501000601af01d301001a01af01a601020000119d02000fdb2bcd098609839ac793a506cf93bcdaf9038188ed86b701e785a7eaa17982e48cff3781a1eed12180e18f970b80a0afdd0ad3b2e1bf40000601ac01c6bbcb950290d6f9f301c2e2d7895af2a8d112000501ac01e4ffb90edaabb308a1d59303c5a4bf0f000601ac018c9559d1a72fa0db1cf6cf14a0a709b9df11000901ac016dfd02000601ac01db01001a01ac019c01000506d3010fe12bd309860986d3dda99f06d1d78095db03829bf4b8b501e7ddc5eed379b180838d3796a2f5e3218daec6d50b84ba97c70ad7bbb8cd37000601ac01c7e992ef0291bf8ba901c3ad888b5b9583e312000501ac01eebb9b11e1988108a4e9890b000901ac0197c5ef59d1a72fb2e11cf6cf14a88509bdad12000a01ac01a701000601ac01e101001a01ac019501000601ac01eb2bdd0986098cb382a39506d5f29ba2a903849180e18701e8f0cda0d179fe83f2cf37b9a4d78121a2afcde70b8bbac4cd0ade9f9f8f36000701ac018ab5850292ecd38301c4a984b95bcef18135f5f4bb18fe9ee911ecbacb08aa8aa321000a01ac01a68559d1a72fd0eb1cf6cf14b4f709c3af11000a01ac01ed01000601ac01eb01001a01ac018901000601ac01ed2bdf0986098dc689d59306d6de878b9f0384c2839cb101e98e81f7b77a8db7efa937c0a5848721a6c9b5d10b8cede79b0adfcce6e936000601a601cac4a2a302938fae9501c4c1ea8f5bdaba8712000501a60181b2df11eedb8d08ab90f50b000901a60198b9a359d1a72fd6ed1cf6cf14b7c109c4c912000901a6016efb308b1ced200fed09001901a601118702000507d5010ff72be9098606daf9a297ed0386b78fc58301eaa189a9b57adabbdeeb37e3a6e5a521bbcabce30b93ee94a10ae6b0cdab31000601a901cce5c4b90294bcf5ef01c5bde6bd5c94a7a512000501a9019196ad11f9fdd708b0b28f0b000901a9019999b959d1a72ff4f71cf6cf14c4b309cacb12000501a901cd01c9fb6fc1308b1ced1f0ff70d001a01a901fb01000502cf01ed020010852bf7098606e0ec94f6a703898ea0e4a901ebeefa88ff7bc6a7c7e13894a9a0cf21d8ff93c90b9dd586c30aefefc3a134000601a601cffac18b0296aff3ed01c6ebae970e000901a601a7a1e71289e1a508b7e0cd0b000901a6019aa08b59d1a7309f851cf98314d6b909d38105e4c302d0e918000601a6018f1ced1f108506001a01a601ec01000603ec018f2c81098606e587b082f5038b83ad8cfb01ed8281bafd7c93abb7a338b7ab81ed21ee809adb0ba4d5b3c90af6d3a9e330000601a301d29be3a10297ddbbc701c7e7aac50e000901a301b785b5129583ef08bd81e70b000a01a30180a159d1a730bd8f1d8b8914e3ab09d98305e4c302d2bb17000601a301ad1ced1f108f06001a01a301e10101000010db020010952c870986038c96b4bef901edda9fbfaf7cc1c7adb138ccac88ff21facdd2990ba8ef9bb30afadc80f134000601a301d3c9aafb0298c5ccfd01c8b1dbc70e000901a301c0c197129be5b508c095dd0b000901a3019bb9fb59d1a730cf951d95f314eb8909dcd105e4c302d3b918000601a301bf1ced1e109506001a01a301da0102000010cf020010a12c930986038ebcc3a2f501ef8adbc8937d9dff99cd38f6ae97a32293e8c1950bb1a2eb870b82edaf8d340007019a01a4baaf029a95efe901c9c6bdcb0d0009019a01d3b8db12a9a8c108c6bdc90b000a019a01adaf59d1a730f3a11dabc714fac509e3ed110005019a01b5010006019a01e31ced1e10a106001a019a01ce010200000010a32c95098601efa8909ef97dadb396a738fdaec4a9229882a8ff0bb2d68dd50b849af6e72b0006019a01d6dea7cd029ab8cafb01c9dfa3a10e0009019a01d6ccd112abc98308c7c49b0b000a019a01c0cd59d1a730f9a31daf9514fd8f09e58705e4c302d5df170006019a01e91ced1d10a306001a019a01cb010006019a01a72c99098601efe2f9ccc57dcc9b8fdb398baf9eb522a0b5f8d30bb5bcd2f10b86f6869b240006019a01d7d28289029afe819f01ca90eecd0e0009019a01dcf4bd12b08a8708c9d1bf0b000a019a01e78959d1a73185a71db6b11582a309e7bb110005019a01b3010006019a01f51ced1d10a706001a019a01c7010005019a0110a92c9b098601f080aea3ab7ddbcf8cb53992afcbbb22a4cfe0bd0bb6eff5bf0b88a3cdf506a8e8d2f503d88befa7029ba0dcb101caa9d4a373c5e7a335f5f4bb19e088b312b2aac908cad89104f3b991028cf3f5019cfaa759d1a7318ba91db9ff1584ed09e8d505e4c302d6dd01c9fb69e530fb1ced1d10a909cf09a90983038101e701a5694d372321150f0b070503011310c501010197003d0101000100
      (by decide) ⟨990, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block22 (.nil))
      27 2144 0xecf2ac109861ee4f0c6d48912bcc3c3ff9f08b2e4c1e8b1069496c1aab502e6a1c0cdbb01d6fac0aebd70ccadf3e33397899dad1edad2ab9b0a9e9bb98909f4bdc6a344000601bc01a6e9ece104000701bc019b8a8554c8afad07000801bc010ffbc6c904000e01bc01c9e159d1a72bfbcf1cf6cf12ebeb08e5c311001101bc01cf01001a01bc01e101000802f401000ed12ac309861ee98be1e0d712bf8787ba8108b3f7c99aaf069582ad93ab02e6d2c388e501d797f585a370dbe1f0bd339e89cab31edeec93850a9fcedbd709f5eb8dfd44000601b801a7a3d9ff04000701b801b3efdb54d3f8b307000d01b801d9fead03000901b8018cdcff59d1a72c81d11cf6cf12eeb508e6dd12001101b801d101001a01b801dd01010000000ed52ac709861ef1c297f9f312c48e8eafc508b69dd7feab0696da84e59702e7b4c7ffb901d7d2deb2ef70fac9e9f133ac8aa4bf1ee79fe2d90aa2b5a0f309f8c69db149000701b90197b4bb03000701b901e5bb8754eb8abf07000d01b901db989d03000a01b90183bb59d1a72c8dd51cf6cf12f3c908e99111000f01b901220ed503001a01b901d7010100000107008112d502000ed72ac9098612c6d1d1eaa708b7b0dfb0a90697c5f0ce8d02e7e5cabae301d7f09389d57189fde6cb33b38ad1c51eebb9cac30aa3e8c3c109f9f3e58b4a000601b501a8d1a1d904000601b501b5fea0dd54f6d3c508000d01b501dc9eef03000a01b50196d959d1a72c93d71cf6cf12f69308eaab11001101b501d701001a01b501d40102000012c502000ee12ad3098612d3a3a3909108bd9084aa9f069be18bdadb02e9dad6e3b501d9839abbd371d781d68d33d68cb2e31f80bad1d50aaae8f0c70a80d7cbcd46000601b201aaf2c3ef04000601b201b6fa9d8b55b0c0e308000d01b201e1c08903000901b2018df6ef59d1a72cb1e11cf6cf13838508f0ad12001101b201e101001a01b201c401000602e701ed2adf098612e2b8b7f0dd08c482b0d69306a0e892d09f02ec80e5c7b101dab3d6c4b772b3b9c2a934808ec1871f99d5c0d10ab39cc09b0a88e8f9e93c000601b501adcdd3a304000701b5018eff8f55f5f78707000d01b501e7e7f503000901b5018eeaa359d1a72cd5ed1cf6cf1392c108f7c912001101b501ed01001a01b501b101000504c501a902000ef32ae5098612ea8382a18308c7bbc6ec8d06a3abd68b8102ed93ecf9af01db8bf4c8e972e1d5b8b734958fc8991fa6a2f88f0ab7b6a8850a8cf1d0f740000601b201aefb9afd04000601b201b8d9b0915698d29908000d01b201eafbeb03000a01b201a3fd59d1a72ce7f31cf6cf139a9f08fb9711001101b201f301001a01b201a801000504c5010ef92aeb098612f1cdccd1a908caf4dd828706a5ef99c5e302eea6f4abad01dbe492cd9b738ff1aec534aa90cfab1fb2f0afcd0abbd08fef0a90faa8853d000601de01b0a8e2d704000601de01b9a3e19356bbadab08000d01de01ee8fe103000901de018fddd759d1a72cf9f91cf6cf13a1fd08fee512001001de010ef902001a01de019f01010000150102030f0c181c020d05181e130e0000001104110a13051206160828010113050127000c04c6018b2afd09861388adabe29b08d5a09fc3f506adb9e3f68902f1e08ac1a701ddececdab1749ac590ef34e993e4e11fd8d8d6870ac89dc7ad0a9d94adaf3c000701b501b1b9e503000701b50182f49957a3bee107000d01b501f7cbc303000a01b5018ae559d1a72db08b1cf6cf13b9970989cf11001101b5018b01001a01b5018501010000128302000f8d2aff0986138af0ef9cfd08d6b3a6f5f306aea5cfdeff02f2918cfcd101de8aa1b19774a9f98dc934f09491e71fdcf2bdf10ac9d0e9fb0a9ec1f58946000601b201b4eba78304000601b201bb9bd9ef57af87e708000c01b20107f8d29504000901b201919e8359d1a72db68d1cf6cf13bbe1098ae912000901b20169e502000601b2018d01001901b201128202000506a2010f9d2b8f0986139f8d8af38d08dfcbe285e306b584aea6af02f599a0d7a101dff5c6e7c775a598f39935a896fa971ffec0fcc10ad4eafeeb0aa9aeb2d93d000701df01ba90f303000701df01e2879f588bd09707000d01df018187a503000a01df01b7f359d1a72de69d1cf6cf13d0b10994b911000a01df01cb01000601df019d01001a01df01eb0101000005030119180189070611011c0b07030e000000630310022c010305131811020419061328000c01dc019f2b91098613a1d0ceadef08e0dee9b7e106b5f09a8fa502f5caa392cb01e092fbbead75b4cceff335af97a79d2082dae4ab0ad69ea1b90aaadbfab33c000601dc01b8f3fe9104000601dc01bcfaecf55897999d08000d01dc01828df703000901dc0192cb9159d1a72dec9f1cf6cf13d2fb0995d312000901dc016ad902000601dc019f01001a01dc01e901000501dc01072d021d14120606150c0a0c000000060102171c02185f1107071a040c0f0a1020000a02ee010fb52ba7098613bdb7b4b4a508edb0baddcb06bf92bc91b702f9e5be9f9901e2d6bef98f76de88cbd135fc9b96df20b0f6dab90ae5d29e930ab9d18f913d000601b501bdf0afdb04000701b5018bcba75996bcdf07000d01b5018dd6fd03000a01b5019edb59d1a72eaeb51cf6cf13efa909a2f111000901b5016bf302000601b501b501001a01b501cb0101000011c502000fbb2bad098613c581fee4cb08f0e9d0f3c506c1d5ffcc9902faf8c5d19701e3aedcfdc1778ca4c1df36919c9df120bdc491f70ae9ec85fd0abdd9e69f06a8e8d2f503bf9df7b5028dcdc6a701bfd5fca959b997f135f5f4bb18c19dd50edaabb30890eaf303c096c3028cf3f50194d8b559d1a72ec0bb1cf6cf13f78709a6bf05e4c302d0cd01c9fb6c9d308b1ced210fbb09cf09a90983038101e701a5694d372321150f0b070503011311c4010201b800310101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_19Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1747,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block23 (.nil))
      29 2302 0xdd329c509861cdfd9b6c6a5119fe8edc3e307ebc6f7cdad05dff8a4c1a102cec2a7ef8f01c8dafea989699197c0972fe4f3b4b91cd69285ef09c7b0d7a509a0b4e8d708fbecf2e1038ae6f89d02fecefbcb01a999eab16bd6a0e536d4b69d60000501b801b0f2b303000e01b801a19d59d1a72986d31cf6cf11cbff0b998b05eed502d0cd01ccdd1a000801b801d301001a01b801d101000604ab01d929cb09861cecab87ec8f11a7b3b7f48907ef808de3a705e2bbe7fc8302cfd5afa18d01c9b39cadbb69bfb3b6a52ff9f4bbcb1ce2dfbdad09cbcabf8f09a4bdbfe508ffe5c0c3038c94bff702fff795c101a9e49bb36c85cbcf36ecb9f75e000501bb01b7d302000e0bf60183daf759d1a72998d91cf6cf11d3dd0b9e8105f19f02d0cd01cdb71b000801bb01d901001a01bb01c30101000014b702000ddf29d109861cf8fcd991f911aefe82a4af07f2b9a3f9a105e4ffabb6e502d0e8b6d38b01ca8bbab1ed69edcfacb3308ef5c2dd1cefacf4eb09cfe4a6f909a8c696f30983de8ea5038dc287d103819fafb701aaaeccb56cb4f6b93784bdd168000501b801beb5bf03000d01b8018494d159d1a729aadf1cf6cf11dbbb0ba2f705f3e902d0cd01ce911b000801b801df01001a01b801b601020000000df129e309861d9ef1cd83b711c5dde1b5a107fce4e6bb8f05ecc9f5e78b02d4a1cce98501cc9494bf836af8a38edd30cdf8d8931d95959ba509dcb1deb709b4e09c9d098fc7f7cb0391cadedf038597fd9901ac8ddfbb6dc2f6f737ccc8df65000501b801d2da9103000e01b801c1df59d1a729e0f11cf6cf11f2d50bb1d911000801b8019f01000801b801f101001a01b8018f01000504d8010df729e909861dabc39ea9a111cda8abe5c708809dfcd18905ef8db9a1ed02d5b4d49b8301ccecb2c3b56ba6bf84eb30e2f9dfa51da1e2d2e309e0cbc6a109b8e8f3ab0993c0c5ad0392f8a6b90386c0978f01acd890bd6df2a1e137e4ccb95f000501bc01d9bbd703000d01bc0185fbb959d1a729f2f71cf6cf11fab30bb6cf12000701bc01d0f902000801bc01f701001901bc0114830101000001070081000dfb29ed09861db3f9d4c2bd11d2afb2db8b0882c48bb58505f0e590f3d902d696d991d701cda79bf1816bc5a6fe9f30f0fab9b11daa96a2b709e3b28bbd09bbc482df099690f9990393ec80f50387b0a8b301ad89dbe96e91e8fd37f4cef56a000501e401ddfcdb03000e01e401a1f559d1a729fefb1cf6cf11ffc70bb9f311000801e401b501000801e401fb01001a01e401fb01010000100f0428010608081f021918041202011000000036160230180f04050306030b01010e28000a07ce010dfd29ef09861db894efcf8b11d4f2f695ed0883d792e78305f1d0fcdccf02d6c7dbcd8101cdc4d0c7e76bd4dafaf930f7fae6b71daeb08aa109e4e5ae8b09bcf1cab90997b9938f0394a5ee930387e8b18501ada2c1bf6ea1cccb37fcd0935f000501b801e09d9d03000d01b80186b59359d1a72a84fd1cf6cf1282910bbbc512000701b801d1d302000701b8010dfd02001a01b801f701000601b8018929fb09861dd1b8929adf11e4888af6b9088ac9bf92f705f6d883d29302d8edeab0fd01cef58cd0cb6cb192e79531a1fcf4db1dc7caf99d09ed98fddf09c582f8d542000601b8019780fdc704000601b801aeb7a3c36bc9d5d908000901b801ede0a903000d01b80187a8c759d1a72aa9891cf6cf1291cd0bc5b112000701b801d38702000801b8018901001a01b801df01000607fa01932a8509861de6c099d9e511f0d9dc9ca30890a8e48ced05faf39edee102dae2f6d9cf01d0889482c96cfe96d6d731c4fed5f91ddccc80af09f499aae509cbe6df9742000601bb0199a29fdd04000601bb01afb39ff16c96908308000901bb01f982f303000e01bb0188dd59d1a72ac7931cf6cf129ebf0bcdcb11000701bb01d49d02000801bb019301001a01bb01cb0101000013b502000e9f2a9109861dffe3bca5b911ffeef0fcef08979b90b8e105fffaa5d4a502dd8985bdcb01d1b8d08bad6ddacec2f331ef80e49d1df5e6efab09fcccfab909d3f88db34c000601bb019bfdaf9104000601bb01b0c881f56cf1efcf08000901bb01c78ff903000d01bb0188fc9159d1a72aeb9f1cf6cf12adfb0bd7b712000701bb01d5d102000801bb019f01001a01bb01b40102000013a702000ea72a9909861e90d0a8d7f11289fcfee7f7089be7ae80d90683a9d4f7fd02decd8faaf301d2aea2e6c56e989eb5db328b8298b51e86ce8ed30a829a84f109d9aeac9b4c000601e8019de4e48904000601e801b1ab98cd6daf84d708000901e801cfeeb103000d01e80189c98959d1a72b83a71cf6cf12b8a30bddff12000701e801d6c902000801e801a701001a01e801a60102000017120d1812190301012f01030c010603100000001d020b1213110c15010101181005030f0109122c000b01e401b72aa909861eb2aa81bce1129e999abe8708a4ffe990c9068a88b3bfad02e1d5a385c301d499c89cf56f93be9bab32c38580e51ea89ccda30a8db499e109e49ae9eb42000601e401a1b3cdf904000601e401b2f1c5fd53bdc2e508000901e401e1aba103000d01e4018ae2f959d1a72bb3b71cf6cf12ccf308d78b12001101e401b701001901e4011389010100001e1814130503051412050403060d0e0000000105111a0518152012010303060902021029000a02f7010ec52ab709861ecfe8bf958312aff1f2d9b508ad859ceebb068ffba69de702e4acb4a4e901d5e7b8fcbf6fffaa84a132f487bc8f1ec5d1a4890a979b8c8309edd9dfe143000601b801a4c8cacb04000701b8019f8dd7548ec28f07000901b801f0d0c303000d01b8018be9cb59d1a72bddc51cf6cf12def908dfc112001101b801c501001a01b801f101000501b8010ecb2abd09861edcba90baed12b7bcbd89db08b0beb384b50692bee9d8c902e5bfbbd6e701d6bfd780f170adc5faaf338988c3a11ed29edbc70a9bb4f3ed09f1e2b6ef06a8e8d2f503a5f692a5028dcdc6a701b4e9bed954b19da135f5f4bb18c19dd50ff797ad07d9fead03c096c3028cf3f5018ca3a559d1a72befcb1cf6cf12e6d708e38f05e4c302d0cd01c9fb69e5308b1ced220ecb09cf09a90983038101e701a5694d372321150f0b070503011312e7010101b500350101000100
      (by decide) ⟨873, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block24 (.nil))
      23 1918 0x102110102062a065f18013e0a0d000d01d501f928eb09861ba290f38eef10ae8a91efa90bd7e2d5f48b07b7edab848705ba83b0cfe302bda4b981ad01beafbbe79b63dbf4d4c52da9e3c9ab1b9988c5cd0988adc1ef08e3b2ce8508c0dbe4a302f6bbc4d702eaf3f6e157000601d501909eaf03001901d501bfd759d1a726f7f908000701d501cfa102001101d501f901001a01d501bd01010000111212052b070f090f25080b01010e14000a10d3010cff28f109861baee2c4b4d910b5d4dc9fcf0bdd97f8dfdd07bba6c19a8105bcc6f48ac502beb7c0b3ab01bf87d9ebcd648a90cad32dbee4d0bd1ba5d5fd8b098cc7a9d908e7bba59308c4d4b28502f7e98cb102ec9c90d758000601bd01bfc99903001801bd017cf9b159d1a72789ff09000701bd01d49702001001bd010cff02001a01bd01ab01000607d7018328f509861bb798facdf510badbe395930be0e68ffce907bdcccffdfd05be9ecbdcb102bf99c5a9ff01bfc2c3999964a8f8c4872dcce5aac91bae89ccdf098fadeef508ea96b4c708c7a4e5f102f8dce6ed02ed8ca1fb57000601d801df90b503001901d8019fed59d1a727968308000701d801d7bb02001101d8018301001a01d8019f01000503990103032b071662080a0615031814030210100007098801169b02000d8528f709861bbbb495dac310bd9fa6cff50be2cd9bcbaf07bedfd7affb05bf8ab7c5a702bfcac7e5a901bfdff7efff64b8acc0e12dd3e5d7cf1bb2a3b4c90990e191c308ebc3fca108c8ccffe702f996d48b02edc4aacd01a1e1ddb166eef48335f5f4bb69000501c101daabb303000c01c1017db38b59d1a7279c8509000701c101d98d02001101c1018501001901c101169a02000a0abe019d298f09861bedfadaf1eb10dbc9d0918d0bf8a2a6f9f707ccc4b087e305c998c5b0af02c496e5ada101c2c0f081c765f19c99992ea7e9f4971be4d992c109a1c8b0eb08fbe6d8d908d8afb6ef02feccf2f302f2e592a501a3fcb19f68ac9fab36d490b564000501c401f484bd03000d01c40199f359d1a727e49d08000701c401ece502001101c4019d01001a01c401d7010103000608fd0115cd02000da1299309861bf6b1918b8710e0d0d786d10bfbf0be978307ceeabeebdf05caf09d829b02c4f8eaa3f501c2fbd9af9366908492cd2eb5eacea31bed8ce29509a4aef68708fec1e88d08daffeadb02ffc0cdaf02f3d5a3c901a4adfccb68cbe6c736e4d49969000501bd01f8c5c103000d01bd01c0af59d1a727f0a108000701bd01f08902001101bd01a101001a01bd01cc01020000000da3299509861bfaccac97d510e3949ac1b30bfdd7c9e5c907cffdc69ddd05cbdc88eb9102c5a9ecdf9f01c3998e85f9669fb88fa72ebceafba91bf1a6c9ff09a5e298d508ffefafe708dca884d102fffabacd02f48dac9b01a4c6e2a168dbca9536ecf68b18c19dd50efae68373000c01b7017fd3cd59d1a727f6a309000701b801f1db02000f01b801230da303001a01b801c701000601b801ad299f09861c8fd4b3d6db10efe5ebe79d07d5dceb97d305cff7a3f7df02c79ef987f101c4ac95b7f766ecbbfee92edfecdcc71c86a7d19109ace2c5db0986d396a908e2f1869f03829bdce302f6a5d7b501a5c2decf69aabc9b37969fc55e000501b8018688cd03000d01b80180b3e359d1a72894ad09000601b8010af9f503001101b801ad01001a01b801ad0100050680010db929ab09861ca8f7d6a2af10fefb80c7e907dccf97c3c705d4feaaeda302c9c587ebed01c5dcd1c0db67c8f3eb852f89eeeaeb1c9fc2c08d09b59695af098ee4c4c508eae2a1e30384f6ec9702f8f68ba101a6d7c0d36a8991ef5b000901d10193cbd903000e01d101a79759d1a728b8b908000701d10183e102001101d101b901001a01d1018f0101000001082f07091808012906011206010e14000704b701158b02000dbb29ad09861cad92f1aefd1181bec482cb07dde29ef5c505d5ea96d69902c9f68aa79701c5fa8697c167d8a7e7df2f90ef97f11ca3dca7f709b6c9b7fd0990928c9f08ec8abbd90385b0d9b502f9ae93f301a6f0a6a96a98f5bd35f5f4bb63000501bb0195ec9b03000d01bb0181bab559d1a728bebb1cf6cf11adc90b85b305e4c302d0cd01c9fb1b000801bb01bb01001901bb01158a0102000014f302000dc529b709861cc29af8ee83118e9095a8b507e3c1c3efbb05da85b1e2e702cbeb96cfe901c78d8dc9bf68a5abd7a12fb3f0f98f1cb8ddaf8909bdc9e5830996f5f2e108f2d3bda70387d1fbcb02fbc6bf8d01a7eca2d76ae7e7c3369cadcb69000501bc01a18ee503000e01bc019acb59d1a728dcc51cf6cf11b9f90b8dcd05e8d302d0cd01cb8b1a000801bc01c501001a01bc01f20102000001070081000dcd29bf09861cd387e5a0bb11989ea393bd07e88de1b7b305ddb4e186bf02cdafa0bd9101c882e0a4d768e2fbca892fcff2ada71cc9c4ceb109c396efbb099cac91c908f7f4a4ff0389b9b0c302fda6e1d501a8cfb9af6ba6f5fb36bcb2c318c19dd50faa90ed07d9fead03c096c3028cf3f50182e7c359d1a728f4cd1cf6cf11c4a10b949505ec8b02d0cd01cc8369e5308b1ced220dcd09cf09a90983038101e701a5694d372321150f0b070503011314df010101bf002d0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block25 (.nil))
      21 1640 0x11141d07291911090c0b0a0b000703b701188702000cbd28af09861aa3e0c694cb0fe2a0aa8cad0ba1cdf9bfd70795b1cda8c305a0e08e848f03e0c4d3959d02b1e5ef8dc102a0a998a6ab01b7bd8fbba7608dddb7b92bd7d981f71a9b829ae108deabb3cb08badbe6f90899a5dacf02e8f3f7d302dde1f3c501d1edf8c362b6f28b35f5f4bb1dfdb5e579001001ca0177fed3548cfb25c3bd16c28b0c000701ca019bdd02000b01ca01bd01001901ca0118860102000001070081000cc128b309861aac96fcade70fe7a7b181f10ba59c90dce30797d7dc8cbf05a2b7e5d5fb03e1dedaf4a102b2c7f4849502a185d092c701b7f7f8e8f360acc5b0ed2be5d9dc831aa3b5eab508e191f8e708bdb6f6ad089bf68ebb02e9e7d28f02ded284e901d2b19cbf62d6b9a778000501e60187848903001101e601a58f548cfb25cfc116c9a70b000701e6019ce102000b079f01c101001a01e601f7010100001c49160101012603070c010c0c0000000c301a1502011d0a03120c0121000c0aaf01c728b909861ab8e8cdd3d10feef1fbb2970baad1b3c8b5079b90f2a2b905a4fba990dd03e3c5e6c2e702b3dafbb69301b8d096eda560dae1a6fb2bfadae3951ab083a1f308e5abe0d108c1bfcdbb089feedc9d02eb9599e902dffa9edf01d39692b96385e49166000501db0195b9bf03001101db01dee9548cfb25e1c716d4910b000801db01a701000b01db01c701001a01db01e10101000014020212061106050e19051533010e14000a01dd01db02000cc928bb09861abd83e8e09f0ff1b5beecf90bacb8bf96fb079ca3f9d4b705a5e794f9d303e492eab2a902b48bfdf1bd01b8edcbc48b60ea95a3d52c81db909b1ab49d89dd08e6df839f08c2ed959508a196f69302ebcf878702e0b2a7b101d3b7e4b76395c7df6a000503db019aa0d103001001dd0178f287548cfb25e7c916d7df0c000701dd019ee902000b01dd01c901001a01dd01da01020000150315070e0a021101171918061013000c02810117cd02000ccd28bf09861ac5ba9ef9bb0ff6bcc5e2bd0bb086d6b487079eca88b8b305a7beeccbbf03e5acf291ad02b4ee82e89101b9a8b4f1d76188fd9d892c8fdbeaa71abcd0d9b108e9c5c8bb08c5c8a4c908a3e7a9ff02ecc2e1c302e1a2b8d5620005058a0163b58efb040008058a011101fe0198c3548cfb25f3cd16defb0c81ed05e4c3039fed14000b06f401cd01001a028101cc01020000061812060f09182d0a0d03020c00000009010804110103292b0c1b1621000805910115053018090807060c052304050302011011000b04f901d328c509861ad28bf09fa50ffe879092e30bb5bbf99fd907a2839ecead05aa82b086a103e793fddff302b6818a9a8f01ba80d2f68961b79993972ca4dcf1b91ac99e90ef08eddfb0a508c9d0fbd708a7dff7e102edf0a99d02e2cad2cb01d4dffead63e4b9e566000501c601b2a4ab03001101c601d29d59d1a72685d308000701c601b08b02001101c601d301001a01c601b70101000017b102000cd528c709861ad6a78babf31080cad3cdc50bb7a384ee9f07a396a680ab05aaee9bef9703e7e181cfb502b6b28cd5b901ba9e87ccef61c6cd8ff12cabdd9ebf1acdb7f8d908ef92d2f308cafec3b108a98891d702eeaa96bb02e382db9d01d581d0ab63f49db335f5f4bb1eb78bbd78001001c60179e5bb59d1a7268bd509000701c601b1dd02001101c601d501001a01c601b001020000179d02000cdb28cd09861ae2f8dcd1dd1088959dfdeb0bbcd8a7d9f107a6cfbc96a505adb1dfa9f903e9c88d9dfb02b7c59487b701baf6a5d1a161f4e985ff2cc0dea5d11ada85b09708f3acbadd08cf879abf08ad80dfb902efd7de9502e4aaf59367000601e701a3c89d03001901e7019f9559d1a7269ddb08000701e701b6d302000f01e701240cdb03001901e701179c0102000040081602061101180e0a042c07070902100000000c01021e3014181b010510040c27000a01c4010ce528d709861af880e490e31094e6efa3d50bc5dbe1e2cf07acaee1909b05b1ccfab6c702b9baa0b08901bc89ad839f62c1ecf5c12ce3e086ef1aef86b7a908faace7e308d5eb818108b3c9e18702f1f980ab02e6c3a0ad01a1e1ddb164f2baa335f5f4bb18c19dd50edaabb307d9fead03c096c3028cf3f57affab59d1a726bbe51cf6cf11adc90abeed05e4c302d0cd01c9fb69e5308b1ced230ce509cf09a90983038101e701a5694d372321150f0b070503011316fb010101ba00210101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block26 (.nil))
      22 2834 0x1000602f3011987f1dbc2850f84ddea8e830adee7cbe5b906eaf0bbef8d18000602db0103caa2c3f79306000602d5010292fb8f94a506000602cf017cfde3fdcb05000502ca013aa9d0e5a305001402c50107e8d69bc10500050aab010a02bb01050aab010502b60101c8919f8d0500060aab0193c0ef91018efa83f773c5e7a35def8cc55afc99e349c3d8ff44eb899942db8aaf35f5f4bb3195cfdb2fd3abfd2d00050aab01a584971ea9b3a11dc0969d1ccbcdcb0f00080e9b0112e382c11298ebc70800050e9b01b4b8d30cffbac50ac0c3c909eadcdf09c3ef9907d9fead06a180eb0688a3ed04f3b99104bc92f104aabe9703c096c302d7a4f702ccd8c137002501b601480bf303001a03a501c3010d040102010211050b100c12020d0e02030112054b97d592c68f0bf327e509860581c9f8da8102a3d093faaf01aefcf2afe95bd3dab1b729d4cbff9918ffc7998f08aac2b3850888c689f702d897adfd02cdc7b3eb01cec19bcb5c000901ef01a5849703000901ef01bc92f1028cf3f572b6fd6baed923e4f31cf6cf15bcc516000701ef01a0b902000501ef013bbf1ced1e0bf307001a039401a1010300000104022906012b13070219020a0a020115000609d80101070081000000001a9d02000c000601d3011998dec7f4bd0f8eebf7f98b0ae683fa9fd106efbcd9b78518000601bb0103ccd6d3b59b06000601b5010294b3feecdd06000601af017dd1e89a9305000501aa013ad0ecaeab05005701a5010a038a011b01a5011a9c010d9d024bca9bd7ddb70bfb27ed09860584f9a7fdd902a5949de7d701aff2c58b815c91aaa49f29f0cdb3b11990aeb8b708b08fbdbd088dfca8df02d9fee2f502cfa7d6b301cfcc88934c00090cde01ba88ff03000901e501bf93c903000501e50183f56bf6f123fcfb1cf6cf15cafd0e000701e5018adb02000901e5011e0bfb03001901e5010d8e01040000240e132711070303060804010c13000706dc0119e5020004000601d30119b281eac0910f9e818cd9d70af0eebff6f506f6af85e2f9058a80aef39d03d0a4ead2a724000601af010296c9a6b1b106000601a9017ecfeec4ff05000501a4013b8bd5dbf7050057019f010b10e4018701001a03c001e4010cf9024c9685bfc0b30c8727f9098602a7baaccbd301b1a38193e55cede290bb2a9acfc1d519a9c9a7b308b8c38d9108968dd6fb02dcd9f2a902d1f88a9f01d19caaff45000903c001dcafbd03000902a101c3d4cd028cf3f573f7a96ce39524a1871cf6cf15e0d116000702a1018de702000b03c0018701001a03c001f2010400000006000602a60119bed3bbe5fb0fa5cbd789fd0af6a3e2e2c706f9e89bf8f3058cc3f2adff03d28bf6a0ed2400060282010297d3fa93db06000601fc017f8ef1dab505000501f7013ba98ab2dd05001401f20107f9e0ecbf05000503f0010a01e8010503f0010501e30101cbc6c8f305000703f0018398ef0191b2b48908000503f001bc9bbb5cc2fe9d07000503f00181bee743ecedd107000503f0018188a530bbbc8307000503f001e9b3e91eebd4df1e80d1e31d8a8ab518c19dd5130031019f01390c8d03001a048c01c9010ce5024cbbfab3b1f10c8d27ff098602a8cdb3fdd101b1fb9f98975d9bfe86c92aafd0c8e719b696def108bcdcf4fb089a96ae8902de87ba8302d3a0a49501d284bcb5450009049b01ebd4df030009049b01c5f58f03000502ed01b1836d99a724b38d1cf6cf15ebbb0e000702ed018fad02000b049b018d01001a049b01e4010300003513130302181810080f031e020a020b10160005140107010454030302280701140201020e0f000c108a010602d10119c789f1ff970faad2ddffc10af9f1f9ffd306fc8eaadcef058e9bc9ffeb03d3a5fdfff124000602ad010298b0b1fff706000602a7017fb8f3e8d905000502a2013bbcd897a1050014029d0107fcb1a0ab0500050787010a029301028dcdc6a7050005028e0101cc89ecef01a1e1ddb10196b4e49b0191e2bbbd73c5e7a35fdbe2d75ce1c8e149c3d8ff4698d0f34483a4a535f5f4bb3291cc8930cbbebf26c1f7e11ff3f69d1ef5edcb1e8ac79f1d93d8d918c19dd5178dfb871392adab12c6dbad0edaabb30dd6a0b10da09cd70ac0c3c90a83c2b570002d01ae01400c9103001a03ad01b7010604070b2e050111090306020702020210054cd59dd5fdc50c912883098602a9afb8f4a501b2b688c5e35dbae5fffd2abdd1a2f319becaaec508bfc3ba97089cf1bdbd02defb94bf02d490b5b901d2c9f2d954000801ff011ef5edcb04000901ff01c7b5bb028cf3f574d7bf6dbdb324bf911cf6cf15f2d716000701ff0190b102000901ff011d0c9103001a039801db010300002d01341201050c240d0305040c00000011090a0e21012c04181503030903010403021228000a05ef010601d80119d3dbc3a5810fb29da8afe70affa79ceba506ffc7c0f2e90590df8dbacd03d58d89ceb702aac2c0a6a30299bb85e2a130000601a8017ff7f6fe8f05000501a3013bda8cee87050014019e010880a9ee8d05004c0199012701001b019901199d010cd3024cfb92c9ef830c972889098601b38ea6ca955de981f68b2ad2d2aa8519cb97e68308c3dda28108a0fa94cb02e0a8dc9902d5b8cfaf01d3b2848f40000901dc018592ed03000901dc01c9d5fd03000501dc0191996df3c524d1971cf6cf15fdc10e000701dc0191f702000901dc011c0c9703001a02ef01ce0103000018fd020009000601de0119e4c8afd7b90fbcabb69aef0b86c3cba5bd078493debae105948ebcdea503d7c1998cbf02ac86ca93cb029af3f5bad901b483f9a5ad0180cbfb9ad73c000501a2013c81a8b78f050014019d010885cad5e506a8e8d2f50a004c019301280c9f03001a02f601fc010cc1024dadd98f86ab0c9f289109865ea6d1e8f32aeed3de9d19dbff85ab08c9aaacb908a6b0b3b302e290919102d798f1f701d4bcf0d739000901e30199c4c503000901e301ccd6d5028cf3f575de916ebbdd24e99f1cf6cf168bf916000701e30193ff02000b02f6019f01001a02f601be0104000018080f2c1c1b0a0507010a10000a0682010601d40119ecfee5f0d50fc1b2bd90b30b8a91e2c2c90786b9ed9edd0595e694b09103d8dba0ebc302ace8cf8a9f029bd0ada6f501b4bee2d2f90180f5fda8fb3c00050198013c94f69bd30500570193010b02e201a301001a02e201eb010cbd024dc6fcb1d1ff0ca3289509865ec5b9e2a72afcd4b8a919e4b2d4ff08cc90f1d508a98bc2e702e383ebcd02d889839b01d582a6fb39000901cf01a3ddb103000901cf01ce978103000501cf0184cd6edfe924f5a31cf6cf1693950e000701cf01958302000901cf011b0ca303001901cf010cb501030000000cab289d098619fdebd2a38d0fcbc0cafbbb0b91ae90fce1078b868ae6d5059995c3d3e903db8fb0a9cb02aeacd8f7c7029d899cffad01b5b4b5ae910181ca81c5c35f8389d58f3cbc91e4db2b98d5ecc119f599f4a708d1ddfc8d08aec1e1cf02e4eba0c502d9e9a5e301d68d93c376000901ca01b88f8903000901ca01d197d903000501ca01d1c56fa881258dab1cf6cf16a1cd0e000701ca01978b02000901ca01260cab03001a01ca01cb01000501ca010caf28a109861a86a288bca90fd0c7d1f0ff0b94fca899ed078dac99cad1059aed9ba5d503dca9b888cf02af8eddee9b029de5d4ebc901b5ef9edbdd0181f483d3e75fa1f1cec32ba6d6c6cd19fdcdc3fb08d4c4c1a908b19cf18302e5defb8102dad9b78701d6d2c9e773c5e7a335f5f4bb1fc2a7f50edaabb307d9fead04d2d885028cf3f576f8816fcc8d2599af1cf6cf16a8e90c81ed05e4c303988f01c9fb69e5308b1ced250caf09cf09a90983038101e701a5694d372321150f0b070503011318bb010101c700290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block27 (.nil))
      18 2218 0x1ca9020004000601d30118afb6a2b99f0ecfd3e1bbf90ab8f2d7f3fb12000c01c10103bdd0f2d1a906000601bb01028bb0c4e3ff06000601b50179c4cde7d105000501b00138dbe085d905006001ab01260bc903001a03c201a8010e9f02498ea2e7abdd0bc927bb098606d2e0a0d5b704eff1a0bed3029bcae09cbd01aa93a0918b599096f6d528c1c4cd9b18a7a994dd088d8ddc9f07ec89a89502ced8b88702c4adfeb101c8e8a1d173c5e7a342f88b9b1eb6caf512a0e09309c881cd650006029701c2936fa3876bebb122e6c91cf6cf14f0df11000702970194fb020006029701ed1ced1f0bc906001a03c201940104000002010114111f5a1b091d20010a1200052a01150303060f03350c05011306240804011011000716010511022f170211180606170d070d000e11de010601d80118b3d1bdc5ed0ed297a4f6db0abad9e3c2c112000c01c60103be9df6c0eb06000601c001028bdee0da8d06000601ba0179d9ceeee305000501b50138e5c6f7fb05001401b00107ceb2958905004c01ab01270bcb03001a0391019d010e9302499af4b8d1c70bcb27bd098606d3f3a887b504f0dd8ca7c9029bfbe2d7e701aab0d4e7f1599fcaf3af28c8c4faa118abc2fcc7088ec0feed07edb6efef02cf92a5a502c4e6878301c98afce351000501e60183d4a11ebbec8f12a3f48909c9d5970f000501e601c3fa896fb6a56bfe8322eccb1cf6cf14f4ad12000701e60195c102000501e60139f71ced1f0bcb07001a0391018e0103000005020224290c071503180c02030813000b07c5010601d30118bc87f3df890ed79eabec9f0abea7fadfcd12000c01c10103bfb7fe9fef06000601bb01028cbb98c6a906000601b5017a83d0fd8705000501b00138f994dcbf05006001ab012601001b01ab011c85010e890249b497db9d9b0bcf27c1098606d699b6ebb104f2b4e3f9b5029cdde7cebb01aaebbe95bd59beb2ece328d6c5d4ad18b3f6cc9b0891a7c48907f091ffa302d085ffe102c5d698a701c9d0b38752000504a4019ae6ad1ec6aec312aa9bf509ccfcab0f000504a401c4e9f56fdce16ca3a722f8cf1cf6cf14fbc912000702f90196cd02000602f9018b1ced1f0bcf06001902f9010e820103000004022b010406121602042e0a0a13000504b40106088301050497010602e20118c0a38eebd70ed9e1efa7810ac08f86ae9312000c02d00103c085828fb106000602ca01028ce9b4bcb706000602c4017a98d2849905000502bf013982fbcee105001402ba0107d2aae2eb05000504b2010a02b0010504b2010502ab0101c3d5adaf05000704b2019baedb018be1c4fd73c5e7a35be2ef9758f8a0a114000504b201a6afb3419cb9e507000504b201898fc92ecb96ff26c1f7e11ecbcfdd1dd2e08b1cebefdf1bf9f49918c19dd5178dfb8712adafeb11e4eced0edaabb30d8e8ff10cdaa9970ac0c3c909cecff509a8d1b307d9fead068f8ff905f6f9cf04f3b99104afaffb049e8ddd03c096c302cfcffd02c5a1eb028cf3f56b002101ab01480bd103001a03e201f9010dfd0249c0e9acc3850bd127c3098606d7acbe9daf04f3a0cfe2ab029d8eea89e501ab88f2eca359cde6e9bd28ddc681b318b890b4850892dae6d707f1bfc6fd02d0bfecff02c68ea0f901c9f38e9951000503f301a6afb31ecbcfdd12adafeb09cecff50f000502b701c5a1eb6fefff6cb5f922fed11cf6cf14ff9712000702b701979302000602b701951ced1f0bd106001a03f301fc010300002106020e14064a060c050a10000514011a02061802172c051c021e0802030e000d0781010602a30118c8d9c584f30edee8f69cc50ac3dd9dcb9f12000c02910103c19f89eeb5060006028b01028dc5eca8d30600060285017ac2d492bd0500050280013996c9b3a505001401fb0107d4fb96d706a8e8d2f50a000a01f101028dcdc6a705000501ec0101c498d1ab01a1e1ddb10190ccfa87018c91ccb173c5e7a35c82b6b35996eae549c3d8ff43bdc1bf41b2f0b935f5f4bb3099d3ad2edb99bb38003501bc01340bd503001a038901e301080104040310060a1f01030d090605040702120549da8ccf8ed90bd527c7098606d9d2cd81ab04f4f8a7b497029df0ef80b901abc3dc99ef59eccee2f128ebc6dbbf18c0c483d90895c1abf307f49ad6b102d1b3c7bb02c6feb29d01cab8c4bd62000501cd01bdc1bf1ed6929112b3d7d709d1f7890f000501cd01c691d77096bb6cdb9d238ad51cf6cf1586b312000701cd01989f02000601cd01a91ced1f0bd506001a02f801f10103000001070081000a000601ce0118d5ab96aadd0ee6b3c0cceb0ac992c0b6f112000c01bc0103c38695bcfb06000601b601028ed0c08afd06000601b0017b81d7a7f305006501ab01250bdb03001a03be01c1010df1024a8081c380970bdb27cd098606dd8be397a504f7bbeaeef9029f83f6b2b701ac9bfa9ea15a9aead8ff2980c7e2d118cd91bb970899db93dd07f8a3adbf02d2e18f9502c8a6cc9301cba0d5f373c5e7a343e09cd11ee5f5df12bd93b909d6f1e7650005029301c7b9b970d0956d9393239cdb1cf6cf15919d12000702930199f10200050293013ac71ced1f0bdb07001a03b801e0010300001009073f0201300d080101020c00000016011c2e0101130b120c020106042300081601020c02021a180410040c24240c010e0f000c0381010601d80118eeceb8f6b10ef5c8d5adb70ad3fd868e9506e3fe8fc39918000601c00103c6d4acda8706000601ba010290e5e7cfd106000601b4017bffddd2df05000501af0139eee7b7d705001401aa0107e0e4fffd05004c01a5012701001b01a5011b81010dc5024acbebaae3930be727d9098604fcc2f1e4bd02a1aa8596b301adccb6a7855af7a2c59b29aac9f0f518e6acaa9308a28ee3b10880b4dbdb02d5bc9ec902caf6ffff01ccf0f8df73c5e7a344a5d2f51f85bcfb12d08afd09e0e7a304f3b99102ca88fd71c3c96e82ff23c0e71cf6cf15a6f10c81ed05e4c3039d9501c9fb69e53b831ced1e0be709cf09a90983038101e701a5694d372321150f0b07050301130dc0010301a900190101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block28 (.nil))
      19 2374 0x1000601dd0117c1f2e1f1b306000601d7010a89faa9f9df06000c01d10103adfe8dfdf506000601cb010281feeee59306000601c50175a2b2adfd05000501c00136dceceae505001401bb0107aaf4d99705000506a2014c01b1012801001b01b1011f8b010fc90246c5d8a5d4990b95278709860e8df887c48506b4f0e0c1eb04d9fdad96d70291d0a095f901a496c6c0af55ffcfccb1278bbbb9ff17ba8a899907e8d8d8b307c8e8dff102c2f89ffb02b8fc9ddd01c1e1dffd58000501d601cb9fff1dadebd111ceda97099d84c90f000501d601b894976baefb6886dd21ca951cf6cf1492f312000701d60186df02000601d601e91ced200b9506001a038701c5010300001eed020009000601d80117caa9988acf06000601d2010a8dc8c196eb06000c01cc0103af9895dcf906000601c6010282dba6d1af06000601c00175ccb4bca105000501bb0136f0bacfa905001401b60107adc58d8305004c01b101270b9903001a03e801ec010fbb0246defbc89fed0b99278b09860e92ff8eb9c906b796efa5e704dbd584e8c30292b2a58ccd01a4d1afedfb569eb7c5e52799bc948b17c2bdd8ed07ebbf9dcf07cbc3efa502c3ebfab702b9ecaf8101c2a796a173c5e7a340e2b28b1db8ae8511d5828309a0abdd6b000502b701b984836bd5b768ac8121d6991cf6cf149a8f12000702b70187eb02000502b70137fd1ced200b9907001a03f901b6010400000e15060226046601080e000a07ce010602bb0117d6fae9b0b906000602b5010a92fde482bd06000c02af0103b0ffa1abbf06000602a9010283e5fab3d906000602a301768bb7d1d7050005029e01378defa68f05001402990107b1bddae505000507d3010a028f01028dcdc6a7050005028a0101bd8cabe101a1e1ddb1018bafc0f5018788e8b373c5e7a358d8b4f955f9fccf49c3d8ff41858d9d3f848ecb35f5f4bb2ebac0a72d82f89126c1f7e11dc891d31cd3a9c51beff3b11b81e1d718c19dd5178dfb8754003101c2013a0b9f03001a03c601bf0106070c040f010d03040a010125040302010212054784f0bc91ab0b9f279109860e9ac9d8e9ef06bad085bbe104de98c8a3a50293c5acbecb01a5a9cdf2ad56ccd3bbf327aebd9b9d17cf8b90ab07efd985b907cfccc6b302c599c29102bb94c8f701c38fa7d7680005028401858d9d1dc891d311debde509a5a6bb0f0005028401baabe56c8f9168e3f721e89f1cf6cf14a4f912000702840189bd0200060284019b1ced200b9f06001a03b5019f010300001a09180f3208160101100b0f04030e14000609fe010a0402020218040d191805013f06040f000603a1010107008104000903b0010601d30117e7e7d5e2f106000601cd010a9a9a92bcd506000c01c70103b3b3b0e9c706000601c10102859eea8c9106000601bb0176dfbbee9f05000501b60137b58aef9705006001b1012601001b01b1011e85010f8b0247b7b781a8d30ba7279909860ea4d7e6d4f706bf9ca383d904e1c7f7c6fd029589b6abf301a69fa0cdc5578aa3aedb27cabecfb517dff2afd307f5a68ff107d582e59b02c780f78902bcf4ebbf01c49a949f580005028f01b3b1b51ddd96bb11eb8dbd09abf4e30f0006028f018bbd6cdc8969aebf2280a71cf6cf14b3b1110007028f018bd5020006028f01c31ced200ba7060019028f010f8201030000650e03020f211812030315110a0e060516000606c7010f04020202290b0e0501040f1a03181503011213000b06c3011deb020004000601dd0117f09e8bfc8d06000601d7010a9de8a9d9e106000c01d10103b4cdb8c8cb06000601cb010285fba1f8ad06000601c5017789bdfcc305000501c00137c8d8d3db05001401bb0107b9aef6a906a8e8d2f50a004c01b101280bab03001a038701ea010ef90247d0daa3f4a70bab279d09860ea9deedcabb06c1c2b1e7d504e39fcf98e90295ebbba2c701a6da89fb9157a98ba88f27d8bfa9c117e8a5ffa707f88cd58d07d7ddf4cf02c7f4d1c502bde4fce301c4dfcac357000501d601cac3c11de7d8ef11f1b5a909af9bf70f000501d601bcfba96d82c569d3e3228cab1cf6cf14bacd12000701d6018ce102000601d601d71ced200bab06001a038701f5010400001ddd020009000601d80117f4b9a788db06000601d2010a9fcfb5a8a706000c01cc0103b59abcb88d06000601c6010286a9bdeebb06000601c001779ebf83d505000501bb0137d2bfc5fd05001401b60107bad7909f05004c01b101270bad03001a03af01dc010ef30247ddabf59a910bad279f09860eaca2b1859d06c2d5b999d304e48bbb81df02969cbdddf101a6f7bed1f757b8bfa4e927dfbfd6c717ecbfe79107f9bff7db07d98bbca902c8aebee302be9d85b501c582a5d557000501fe01d68cc71decfa8911f4c99f09b0efc10f000501fe01bdb39f6d95e369e6b52292ad1cf6cf14be9b12000701fe018da702000601fe01e11ced200bad06001a03a901ee010400001002041a1a0c0219050418100a0e0801101600051401042c11051a1804112b04020101010e0f000c0695010601d30118818af8aec50eb3ecfbb5c30aa584d893f912000c01c10103b781c886d306000601bb010287b491d0e506000601b50177ddc2998b05000501b00137eff49ce305006001ab012601001b01ab011db3010ee1024883a0e98bcf0bb327a5098606c68ecfafcd04e6cefebcc10297afc58fef01a7cfdcd6a957e6db9af727f4c0ddd917f98d9ecf07fdd9dfc507dd9493b702c9dc86bd02bfc59fab01c5eab78b73c5e7a341f8e7d91dfcddd711fe858109b5ea9f66000501e801bedb816dcfbd6a9eab22a4b31cf6cf14c98512000701e8018ef902000501e80138ff1ced1f0bb307001a039301d9010300000403017313071905080e00090388011ce7020004000601d801189aae9afa990ec38290968f0aafef9deb9d12000c01c60103bacfdfa3df06000601c0010289c9b995b906000601ba0178dbc8c3f705000501b50138aaddcaaf05001401b00107c6c0f9c505004c01ab012701001b01ab011ce6010eb70248cf8ad0eecb0bbf27b1098606cd80fbdbc104ebd685b2850299d5d3f3eb01a98098df8d58c3938793289ec2ebfd1892a88dcb08868daf9907e5a5c1d302ccb795f102c295d39701c7bad9f773c5e7a342be9dfd1e9ca4f31290fcc509bfdfdb04f3b99102c1aac56ec2f16b8e9722c8bf1cf6cf14ded90c81ed05e4c303929d01c9fb69e539bb1ced1f0bbf09cf09a90983038101e701a5694d372321150f0b07050301130eb3010401af001d0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block29 (.nil))
      23 2893 0x1001202a50109adf0d9d3ed06000c029f01038fa5c8c6cf060007029901efc9deddc90500060293016cf2fcc1e7050005028e0132e8eda79f05001402890106e7f2af950500050489010a01ff01050489010501fa0101aeb0bcd105000604890180c383a57cc7998373c5e7a351e4eae94fa1d5df49c3d8ff3bfd92cd3a90949b35f5f4bb2aebd6b729c2b3812c0005048901a1cea31ab5f1f519da9aa118f4d1e718c19dd513003101b7013901001b01b70127c50113e30241c194f3cafb0aaf26a1098615eb86fbeea90d8d84978eff05faa4e7ccd104af81b2afd501fe8ca2c49b0198bac7f5dd4fedf4f4c324a6a9c0cd15e3e5d9fb07a1a1f3a90783d5978302abf1dd8102a2d0e58701b3f7b7e773c5e7a33bfd92cd1ba1cea310ade29508a6f0cd03f2c28502a1f09563da8160d0871f97af1cf6cf12dae908c0c705e4c302eaed0192000502d20133eb1ced210aaf07001902d20113e2010300006e02040301060c0b1003022c0218180606060202020116000000010201080f0113161b04301503010e2f000a03ef010602a50116b2d5c8c4d7060006029f0109ccc99f8b9306000c0299010399c38aaeb1060007029301f5dbb9b5b7050006028d016fd88ebb99050005028801348fc2bde105001402830106fe9de7eb05000503ef010a01f901050ab1010501f40101b2ecaeaf0500060ab10183e8c3db7fdfd7fd73c5e7a353f1889751a5cfa149c3d8ff3dc1ecb33bcee4e535f5f4bb2bf896c92acac7ff26c1f7e11bfb82dd1b8cc58b1aaec0df19c6ab9918c19dd544003101b1013901001b01b101248d01128702439880d9ce850ad126c309860db88091f681068de8e59eaf04bdaadba7ab0284cdccb4e5019caec7b9a351f3e8bcbd259dafbeb316ab9cbf8507b989bfd7079adbd9fd02b3c99dff02aa89f7f901b8c5c59958000501f601c1ecb31bfb82dd10e3b4eb08c28eb303ffa4fb02a9a6eb66a0ff638cf91ffdd11cf6cf13989708dcb905e4c302f4932f000601f601951ced200ad106001901f601128601030000100201010101011616030119180e1c0317020201141b000a0ab0010601dd0116bfa799eac106000601d70109d1fec1f6e506000c01d101039baa95fcf706000701cb01f6e68d97e105000601c501709791d0cf05000501c00134acf794c705001401bb01078296b5cd05000506c2014c01b101280ad703001a039c01c90111e90243bdf5cdbfc30ad726c909860dbfcadca6a70691a1fbb4a904bfee9ee28d0285e0d3e6e3019d86e5bdd552a284b2cb25b2b0c5c516b7e9f6c307bda3a7c1079ee4b18b02b4f6e5d902abb291ef01b9add6cf73c5e7a33de4c7c51c8ae6ab10ecf0cd08c6f5c50481c5bd02aacecd66dad963c4ef208fd71cf6cf13a38108e1af05e4c302f5e5018b000601eb01b31ced200ad706001a039c01e401030000060801030101082c4715040c0501040315000a039c012389020004000601d30116cbf8eb90ab06000601cd0109d7b3e4e2b706000c01c701039d91a1cbbd06000701c101f7f0e0fa8b05000601bb0170d694e68505000501b60134caabebad05006001b1012601001b01b10123880111cb0243e3eac1b1810add26cf09860dc795a6d6cd0694db91caa304c2b1e29cef0286f3db98e1019ddf83c28752d0a0a8d925c7b1ccd716c4b7ae8107c1bd8fab07a2ed889902b6a4adb302acdaabe501ba95e88558000503df0187a2d71c9ac9f910f6acaf08cbdcd70483e5ff02abf6af6794b363fce520a1dd1cf6cf13adeb08e6a505e4c302f7b72f000602ae01d11ced200add06001a03df01c40104000001030103082a160b09063008080404011016000903f10122b5020004000602960116dce5d7c2e306000602900109ded0939ccf06000c028a01039fc5b189c5060007028401f9a9d0d2c305000601fe0171aa9982cd05000501f90134f1c7b4b505001401f401078bafeb870500050a8a010a01ea01050dae010501e50101b5bce29b0500060dae0185e0bcb70181cffd8173c5e7a3558eeca352bec3f549c3d8ff3eb5c6ef3cbef68935f5f4bb2ccae9bd2b9ad4ab26c1f7e131003501b1013501001b01b10122b401119b024496b186c8a90ae526d709860dd1a3b4c1d50699a7af929b04c5e191c0c70288b7e58689019ed4d69d9f538df09bc125e3b380ef16d59ecda907c78a99e307a8a3a78102b88be2ab02aebacead01bba0d4cd73c5e7a33eb5c6ef1cafcee11182fc8708d290ef0486e6d702add68767e1ab64c7ad20b9e51cf6cf13bca30183000701fa01f9cf02000501fa0135f91ced200ae507001901fa01119a01040000120101021701021c0c08041415151309020112000000094360170104012d190c0e010c29000a0d8c010601d3011782dacbb4a106000601cd0109eeeffbdfc506000c01c70103a4fad3f59706000701c101fcc9cbf9c105000601bb0172e7a2c2ef05000501b60135c9e5b8e705006001b1012601001b01b10121870110d10245888fe29ce30af726e909860de88393d2c706a3d2f1d48904cdabdbf0ed028bf0fb9c8301a0ddb0aab55498c3fdeb26a2b696a516fb86f3e307d3d7d1a107b4bdacab02bc94b9b902b2b39c8f01bdd988ef58000501d1019dd8a51cdef9cb119fafad08e0c6a5048dc89d02b1cdad698eb965ef8f20eff71cf6cf13dce126000601d10102fec503000501d10136d31ced200af707001a038201c30103000020af020009000601d3011797e2d2f3a706000601cd0109f7f3b5e8a306000c01c70103a7fbe7a2e106000701c101feb0d7c88705000601bb0173d0a7e6c905000501b60135fae7f49105006001b1012601001b01b10120ae0110a10245c7a7f8d9f50b8126f309860df4d4e4f8b106a9b296cdff04d1c6f6fdbb028de687c4d501a1f0b7dcb354e5c7edad26c5b7f7c3179087faf507dad7fea707bba192ed02beb5dbcf02b4cbc7a901bf86d0c973c5e7a33fd7c5c31cf99fcd11af92fb08e8c7c30491a98b02b3e4fb69eecf66cca9218e811cf6cf13eee70183000701f30181a302000601f301851ced200b8106001901f3011097010400001c040415011a2b05180f01020c06010c1017000803a401bb020003000601dd0117b5a190cbc906000601d7010a84c5878e8d06000c01d10103ac9782afaf06000601cb010280f49b82e906000601c50174e3af98c705000501c00136bfb893ff05001401bb0107a6fc8bb505000503a4014c01b101280b8f03001a03d101ba010fe102469fe3b1e2db0b8f278109860e86adbd93df06b1b7caabf104d7b9e9dbf50290bd98e3fb01a3bea8bbfd55d1b3d6a326f6bab2ed17adbcd1db07e4bef0c907c4e088e302c1cad8a102b7d483e701c0f9cec757000503e001a8c4ed1d9e888311c59eb5099889eb0f000502a001b6ecb56af5a167cee721b88f1cf6cf14888912000702a001858d02000602a001cb1ced200b8f06001a03e001dd01040000041c05130f6913030e20041404010e14000903cf011f9b020004000602990117bdd7c6e4e50600060293010a88939eab9906000c028d0103adb18a8eb30600060287010281d0d2ef85060006028101758db1a6eb05000501fc0136d385f8c305001401f70107a9ccbfa106a8e8d2f50a000a01ed01028dcdc6a705000501e80101bbc2bfed01a1e1ddb1018a9adef10185f8d29773c5e7a357f9dfa5559e9d8349c3d8ff40bfd6f93ec0eacf35f5f4bb30003501c0013201001b01c0011f9a010a0706010a062506020d060e10010101100546b986d4aeaf0b93278509860e8bb4c489a306b3ddd98fed04d991c1ade102919f9ddacf01a3f991e9c955f09bcfd72784bb8cf917b5f0a1af07e7a5b5e507c7bb989702c2beb2dd02b8c4958b01c1bf84eb73c5e7a340bfd6f91da8cab711cbc6a1099bb0ff04f3b99102b7dca16b9bdd67f48b21c4931cf6cf148fa50c81ed05e4c303869901c9fb69e537df1ced200b9309cf09a90983038101e701a5694d372321150f0b07050301130fcd010401c400250101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block30 (.nil))
      15 2060 0x1c0202020119180e2002370f020d000703fd0101030215030e0501030104145e19131d010213041415000d0b8a012baf020004001201f8010992e6abb9d306000c01f2010386a28ebdf106000701ec01ea94bbf1f705000601e6016ab7ecd6d905000501e10131d5e5f5a105001401dc0106d497aaab05000503e1010a01d2010503e1010501cd0101aab7eeef05000503e1017dcf8e9b79dee1bd73c5e7a34ff894d710003901b7012e01001b01b7012bae0115d9024083ccb093c50a912683098615abeee5b1970ce78fa39dc105e986f8deef04a2afe189eb01f8acfdcaa5019581b1dfe34e86e9a5fd23bda49cf315a4e2c4c5078ca0ec9706efa9e3bd02a58df6bf029c87e3b901afeee0d95e000503e101cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5eb8b91ebd911cf6cf12a4d70c81ed068c9d02e2d301d4e569e532d51ced210a913b001a03e101d70104000014020301031918021606080a09270c0602020201141a000514011204171a0102020a091b1d1e0d010e000c07a7012ae7020004001201f8010996b4c2d6df06000c01f2010387bc969cf506000701ec01eaf0f3de9305000601e6016ae1eee4fd05000501e10131e9b3d9e505001401dc0106d6e7de9705000507a9010a01d2010507a9010501cd0101aafb92eb05000607a90180d9c77a8ee8f107000507a90197dbf303003901b7012e0a9503001a03ce01e60115b502409cefd2df990a952687098615b4a59bcab30cec96aa938505ebad87c2eb04a487b8dbd701f98f82c0f90195bc9b8daf4ea5d19fb123cba4f6ff15ad969499078f87b1b306f284f2f102a681d0fb029cf7f4dd01b0b496fd5d0005029701e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5edddd1ec9951cf6cf12abf30c81ed068ed102e3df01d5b969e532e91ced210a953b001a03ce01b3010400000604161d0612120204022a040c0d0e0000001701020108010d05151917031815060f0304122a00071401100218081b0d7104330c010c0c0d000c03b6011201d80109989bcea5a506000c01d2010388899a8cb706000701cc01eb9f8fd4a105000601c6016af6efec8f05000501c10131f39acc8705001401bc0106d88ff88d05004c01b7012701001b01b7012ac30115a90240a9c1a485830a972689098615b8c0b6d7810ceed9edcde705ecc08ef4e904a4f3a4c4cd01f9c084fca30195d9cfe4954eb5859c8b23d2a5a48515b1affc830790bad48106f3b2bacb02a6bbbe99029daffdaf01b0d6f28f73c5e7a33af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995ef0af1ecf971cf6cf12afc10c81ed068feb02e4a501d5e369e532f31ced210a97019e001902c00115a1010300000a0a1b0116020c240f051f160c130005140114010201020e050516011f4e0a030e0f000d0af30129ff020004001202a301099be9e5c2b106000c029d010389a3a1ebbb060007029701ebfbc7c0bd0500060291016ba0f1fab3050005028c013286e8b0cb05001402870106dae0abf905000503ed010a01fd010503ed010501f80101abe088e505000503ed017ecb8ac97ad6f3ff73c5e7a350c786dd4e88e18b14000503ed0189b89139a082f707000503ed019983c328f2a6d526c1f7e10b003501c6013501001b01c60129fe0149030210051d0901160d050803020101100540c2e4c6d0d70a9b268d098615c0f6ecf09d0cf3e0f4c3ab05eee69dd8e504a6cafc96b901faa289f2f7019694b991e14ed3ed95bf23e0a5fe9115b9e3cbd70793a1999d06f68dc9ff02a7af98d5029ea08ed301b19ca8b36d000503e60189b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55f95d31edb9b1cf6cf12b6dd0c81ed06929f02e5b101d6b769e533871ced210a9b3b001a03e601ff0104000004032f090d050f091814020e0c010e14000a06ff0112029c0109a6d4ab99d506000c029601038cf1b988c7060007029001ee90ef8591050006028a016c9ef8a59f05000502850132c1d1de9705001402800106e2d1c7bd05000503e9010a01f601028dcdc6a705000501f10101ada9f4d901a1e1ddb17fdfeccd7be78a9b73c5e7a351a5dcb14ee4c0d749c3d8ff3bceeeb539e3a6f335f5f4bb2acaceef29a2ae8926c1f7e11b8cc9bb1aa1c09d19c6afa946003101b701370aa703001a03aa01bd01149f02418eceaeb3d30aa72699098615da9a8fbbf10d82f689a3f705f5d8ca84d904abd2838bfd01fcc898d6f30197c4f59ac54fb0a581db248aa88cb515d2febad3079bd4e8f106fe9ef89b02aa8aa88902a0f0c2bf01b2eccb9f5d000501f301ceeeb51b8cc9bb10a192bd08a0bcb503efc1ad02a090bd638d896085bf1effa71cf6cf12ccb108b9ff05e4c302e8d52f000601f301c31ced210aa706001a03aa019e0103000016012e0516050d1e180c060103030e140009039901289f020004001201dd0109a8bbb6e89b06000c01d701038dbebcf88906000701d101eebf8afb9f05000601cb016cb3f9acb105000501c60132cbb8d0b905001401c10106e3f9e1b306a8e8d209004d01b7012801001b01b701289e01149302419b9fffd9bd0aa9269b098615deb5aac8bf0d85b9ccded905f6ebd1b6d704acbdeef4f301fcf99b929d0197e2a9f1ab4fbfd8feb52491a8b9bb15d798a2bd079d888bbf06ffccbff502aac495a702a1a8cb9101b38fa6b173c5e7a33bdab7bb1b91ead510a4a6b308a289bb03f0a1c302a0c8b363a0a76098911f85a91cf6cf12cfff08bbd105e4c302e99b01c9fb69e533cd1ced210aa909cf09a90983038101e701a5694d372321150f0b0705030113148f010401bb00150101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_19Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0x11cf021008061e0741181506010903040301011300062a01c70100050601bd0100050601b50100053701b1020e03040310072e031601190c0c0d020a100502000011af021c140c0c18181305070c1d0810010e0511ad0203000011a932000506019f01000506019901000506018d02010000118b0700050601ff0100050601ef0100050601e50100050601dd0100050601d10100050601cf0100050601cb0201000010c902010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block32 (.nil))
      35 287 0x13e30200050601cf0100050601b90201000013ab02041202101904010212361c0805080e0513a902030000138d020203020101184305021234070f025c040e050501143600051a01f502380426080211040318120909010102050301120502000012eb1b00050601e50100054f01e102100f051810200e0a0f1d070d05010201100512df1600051501db0204041c0e0a110f2616010a0512d91000051901d7020f072b040714161a1602031401010e0512d50203000012c71a00050601b50100050601ab0100050601a3020100001289020312063217031812060c05080c051287020c06071811072e0110091304010c01030801120504000012853200050601ef0201000011ed0233121b02030101110106250c0c05021700450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block33 (.nil))
      35 389 0x16c30213031a041010392804080a0516bf1100051901b1020127211601010f031e0c010407010e0516ad1400051701a50228030917011818040e200c0b0c0516a302030000169f021f0318130507050b310c010201090e05169b2b00051901dd020630080c181304013309050403010e0515d91400051901d10206251903071101170112201402010e0515cf1400052001cd0100050601b3020100001595020f013701870218240d080515140005019301158f02260f141d0301180a0d010d0405030e05158b1500051f01f70202030201191404186012061404040e0611030401140514f51a00051b01e302081813031406040d060116021b0f0601100514e11600052701d70100050601c90201000014bb02060409150a1602104e0204080a010101100514b91c000519019502240414182405070721080c0606010e0514930203000014870201000013ff020c07270604100404171d0f070d0a0e0513fd0203000013fb024001030d07081602120611071817010d060302011405025100450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block34 (.nil))
      36 606 0x1aa502000bfb27ed098601f1d4aed0d8f950c6e4f09dd34dfeaecbe9d13ce2c6b5b39b19ffba99a39b14a0ece791890b9286d3fce705c39284edb102f2b48eddef01b5bfd7beb75f88fd88a92f92a2babf1990aeb8b708d2a2d29b08b08fbdbd02d9fee2f502cfa7d6b301cfcc8893779cf38537d1e0ad1fba88ff0f96a5f507f9b2ab04bf93c90295bca37383f56bf6f123fcfb1cf6cf15cafd0c81ed05e4c3038adb01c9fb69e5308b1ced250bfb09cf09a90983038101e701a5694d372321150f0b07050301131aa40102000019eb021a22131d16110816050b040601010e0519e5020300001901e80005650119bf0202302e061004051a110301020c0519bb020c030306260a1845030d010703010e0519b90205000019a50230182406050129070306040503010201100502000019834400051d01f30207190207101517052a13010b0c0518ed1200052101d10201000018c30201010f082f561f1d1206040a04050101100518c102030000188d0212021c140701140813011206270a0e05188b020b02180210080c240424080d010b0e0518870205000017fd02050302141504031204025c1a02111c03020c04040201160517fb6900053101e7021c040210060410081818330a010601020101120502000017e1020d03301b0501181c0f0501010c0517dd2c00051b01d3023007100118181701130503060c010102100517cf0203000017bd0212101617051818040f05180d01080201100517b902160230101a04062c030a0b010c0504000017b74500050601a30201000017810218140f040701010413011107030a0102050102011405021f00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block35 (.nil))
      36 3517 0xb8126f3098602f2d5e4f6bdad01deb3bcc78b9b4a919497d98947e2f3e4a6a317f6a6cc8ce11797e2d2f3a70eadb0e0ee8733000701cb01e4baf5cfad0296b286f5c301a784b7acf557bfa38bab16000501cb0117eeacbda307fa8ee9e107dad7fea702beb5dbcf02b4cbc7a901bf86d0c9779cf3853fd7c5c31cf99fcd11af92fb08e8c7c30491a98b02b3e4fb69eecf66cca9218e811cf6cf13eee749000701cb0181a302000601cb01851ced260b8106001901cb0120b902000601cb018f2781098601e0ceaa95ea954aefb8dcce8748be97f4b08d1894dda6e5af17b5a190cbc90ebfd1cabce92a000701cb01eac5ee94a30299948f94ed01a8d8efbfdb58aec6cc8516000601cb018cd9898d08849dd8af07e4bef0c902c1cad8a102b7d483e701c0f9cec71d000501cb01a8c4ed1d9e888311c59eb5099889eb0f000501cb01b6ecb56af5a167cee721b88f1cf6cf14888912000701cb01858d02000601cb01cb1ced250b8f06001a01cb01c501000601cb01932785098601e19f92d0f3814b8ab0f0a6ab48d8a29dc599189db689ecb317bdd7c6e4e50ec4ed9fc1852a000701cb01eca4b595d70299f9a3e6f901a995c8d7af58ceac95b116000601cb0195aefa9908878fd3b307e7a5b5e502c2beb2dd02b8c4958b01c1bf84eb1d000501cb01bfd6f91da8cab711cbc6a1099bb0ff0f000501cb01b7dca16b9bdd67f48b21c4931cf6cf148fa512000801cb019901000601cb01df1ced250b9306001a01cb01a501000604e401952787098601e1c7c6eeb7b74b97ecfa92bd48e5a7b28fdf18a1e2bbaff517c1f2e1f1b30ec7bb8a83932a000701ce01ed93d8d6b1029aabee8fff01a9b3f5a39958de9efa8716000601ce0199d9f2df0888c8d0f507e8d8d8b302c2f89ffb02b8fc9ddd01c1e1dffd1d000501ce01cb9fff1dadebd111ceda97099d84c90f000501ce01b894976baefb6886dd21ca951cf6cf1492f312000701ce0186df02000601ce01e91ced250b9506001901ce011f95010100001ef702000b99278b098601e298afa9c0a34bb2e58deae148ffb1dba4eb18aabb9eb6f917caa9988acf0eccd6df87af35000701cb01eef29fd7e5029b9182e28b01a9f0cebaed58fe84c3b316000601cb01a2afe3eb088bbacbf907ebbf9dcf02c3ebfab702b9ecaf8101c2a796a1779cf38540e2b28b1db8ae8511d5828309a0abdd31000501cb01b984836bd5b768ac8121d6991cf6cf149a8f12000701cb0187eb02000501cb0137fd1ced250b9907001a01cb01f60100060ff4019f2791098601e391cc828dc54bdb99abaf9749a6c19984bd18b7c0b381bf17d6fae9b0b90ed4c09ecdd92a000701cb01f1c08a99f3029ca8e1dd9d01aacbd49eab59addcf1b516000601cb01afb0cdbd088fe5c4bf07efd985b902c599c29102bb94c8f701c38fa7d71d000501cb01858d9d1dc891d311debde509a5a6bb0f000501cb01baabe56c8f9168e3f721e89f1cf6cf14a4f912000701cb0189bd02000601cb019b1ced250b9f06001a01cb010711bf01a72799098601e4b39cf89f9d4c9189d2dfdf49dad5ebaed518c8f1f98fc717e7e7d5e2f10edef7c8d6912a000701cb01f4fd989cdb029df38b81b501abc586cdd359eda8848d16000601cb01c0dcafd50895c9bac707f5a68ff102c780f78902bcf4ebbf01c49a949f1d000501cb01b3b1b51ddd96bb11eb8dbd09abf4e30f000601cb018bbd6cdc8969aebf2280a71cf6cf14b3b111000701cb018bd502000601cb01c31ced250ba706001901cb011e8f02000601cb01ab279d098601e58485b3a8894cac81e6b88349f4e094c3e118d1cadc96cb17f09e8bfc8d0ee4939ddaad2a000701cb01f6dbdf9e8f029ed89fd3c101ac81dfe5a75a8d8dcdb916000601cb01c9b2a0e10898bbb5cb07f88cd58d02c7f4d1c502bde4fce301c4dfcac31d000501cb01cac3c11de7d8ef11f1b5a909af9bf70f000501cb01bcfba96d82c569d3e3228cab1cf6cf14bacd12000701cb018ce102000601cb01d71ced250bab06001a01cb01f301000601cb01ad279f098601e5acb9d0ecbf4cb9bdf0a4954a81e5a98ea718d5f78dda8d17f4b9a788db0ee6e1889cbb2a000701cb01f7cb82dee9029f8ae9fcc701aca08cb1915a9d80b28f16000601cb01cddd99a70899f4b38d07f9bff7db02c8aebee302be9d85b501c582a5d51d000501cb01d68cc71decfa8911f4c99f09b0efc10f000501cb01bdb39f6d95e369e6b52292ad1cf6cf14be9b12000701cb018da702000601cb01e11ced250bad06001a01cb01e501000601cb01b327a5098601e6a5d6a9b9e14ce1f28de8cb4aa8f4e6edf918e2fca2a4d318818af8aec50eeecac7e2e52a000701cb01fa98eda0f702a0a2c8f7d901acfb9294cf5accd8e09116000601cb01dade82f9089e9fabd307fdd9dfc502c9dc86bd02bfc59fab01c5eab78b779cf38541f8e7d91dfcddd711fe858109b5ea9f04f3b99102bedb816dcfbd6a9eab22a4b31cf6cf14c98548000701cb018ef902000501cb0138ff1ced250bb307001901cb011dbd02000601cb01bf27b1098601e8988fdad4a54db2dac8f1b74af793e2ad9d18fd86cbb9df189aae9afa990efe9dc6efb92a00070b9301ffb4c2a59302a2d286edfd01aeb19ddbcb5bac89bc951600060cda01f4dfd69d08a6f59cdf08868daf9902ccb795f102c295d39701c7bad9f71d000501cb01be9dfd1e9ca4f31290fcc509bfdfdb0f000501cb01c1aac56ec2f16b8e9722c8bf1cf6cf14ded912000701cb01929d02000601cb01bb1ced250bbf06001a01cb01ef01000601cb01c927bb098601e9e294eeaab34df686fa8e914bb8adc9a1fb1992e4c38ba918afb6a2b99f0f8ba2dbb9ff2a000701cb0183e0f3e8d502a4cefabb9b01afc8fcd6dd5bfbc7b3c316000601cb018ab6b0fb08ae9290a9088d8ddc9f02ced8b88702c4adfeb101c8e8a1d1779cf38542f88b9b1eb6caf512a0e09309c881cd31000601cb01c2936fa3876bebb122e6c91cf6cf14f0df11000701cb0194fb02000601cb01ed1ced250bc906001a01cb01b101000606b201cb27bd098601ea8ac98beee94e83c383faa34bc5b2ddecc1199790f4ceeb18b3d1bdc5ed0f8df0c5fc8d2a000701ce0184d097a9af02a581c4e4a101afe7a9a2c75c8bba989916000601ce018ee1a9c108afcb8deb088ec0feed02cf92a5a502c4e6878301c98afce31d000501ce0183d4a11ebbec8f12a3f48909c9d5970f000501ce01c3fa896fb6a56bfe8322eccb1cf6cf14f4ad12000701ce0195c102000501ce0139f71ced250bcb07001a01ce01a5010100001c8f02000bcf27c1098601eadbb1c6f7d54e9ebb97d2c74bdfbd8781cd199fe9d7d5ef18bc87f3df890f938c9b80a934000701ce0186aedeaae302a5e6d9b6ad01b0a482ba9b5cab9fe1c516000601ce0197b79acd08b2bd88ef0891a7c48902d085ffe102c5d698a701c9d0b3871d000501ce019ae6ad1ec6aec312aa9bf509ccfcab0f000501ce01c4e9f56fdce16ca3a722f8cf1cf6cf14fbc912000701ce0196cd02000601ce018b1ced250bcf06001a01ce018e010200001c8302000bd127c3098601eb83e5e4bc8b4eabf7a1bed94becc29bcc9319a4968999b118c0a38eebd70f95da85c2b734000701cb01879e81ebbd02a699a3dfb301b0c2af86855cbb92c69b16000601cb019be2939308b3f686b10892dae6d702d0bfecff02c68ea0f901c9f38e991d000501cb01a6afb31ecbcfdd12adafeb09cecff50f000501cb01c5a1eb6fefff6cb5f922fed11cf6cf14ff9712000701cb01979302000601cb01951ced250bd106001901cb011c8201020000000bd527c7098601ebd4ce9fc4f74ec6efb596fd4c86ccc4e19f19aceeeca0b518c8d9c584f30f9af5dac6d332000701cb0188fcc8ecf102a6feb8b1bf01b0ff889dd95cdaf88fc716000601cb01a4b8849f08b6e881b50895c1abf302d1b3c7bb02c6feb29d01cab8c4bd1d000501cb01bdc1bf1ed6929112b3d7d709d1f7890f000501cb01c691d77096bb6cdb9d238ad51cf6cf1586b312000701cb01989f02000601cb01a91ced250bd506001a01cb01eb01000601cb01db27cd098601eccdeaf892994eefa3d2dbb34caddc82c0f119b9f480eafb18d5ab96aadd0fa2df9a8cfd2a000601cb01058bcab3aeff02a89697acd101b1da8e81975d8ad0bdc917000503920119b1b8edf108bb92f9fb0899db93dd02d2e18f9502c8a6cc9301cba0d5f3779cf38543e09cd11ee5f5df12bd93b909d6f1e732000501c701c7b9b970d0956d9393239cdb1cf6cf15919d12000701c70199f102000501c7013ac71ced250bdb07001a01c701c901000601c701e727d9098601eec0a4a9acdd4fc08c8de49f4cfbfafe809519d3feaa808718eeceb8f6b10fb2b29999d108d79cac99cd0486c8fb83b502aac5d5a2f5018db6e7afbd4a8ab692e329aac9f0f5149a8ee29b08c3e8eb8706de84f68902d5bc9ec9029698e1e10192ac8d8d4befbdc926c1f7e112d08afd09e0e7a30587b7a702ca88fd71c3c96e82ff23c0e71cf6cf15a6f10191000701cb019d9502000601cb01831ced240be706001901cb011b8902000501cb010bf327e5098601f0b2dddac7a15090f4c8ed8b4dca99f9bfb93ce2c6b5b39b19ee88d3959314a0ece791890b8accece4bf05c39284edb102f2b48eddef01b4c6a58f8f5ec9b1f5d12f92a2babf18ffc7998f08ccbedc9308aac2b38502d897adfd02cdc7b3eb01cec19bcb779cf38537d1e0ad1fa584970f96a5f507f9b2ab04bc92f10295bca372b6fd6baed923e4f31cf6cf15bcc50c81ed05e4c303a0b901c9fb69e53bbf1ced250bf309cf09a90983038101e701a5694d372321150f0b07050301131acb010101c800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,2,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block36 (.nil))
      36 3673 0x9e125d3098602c8ca8694c58d01c592ea8ca9bb41dbce848de93fcfd6f5dac3159ac7d1f3c114c6e1db82c70cdcde97c5a705e4aae7e5a9049ef4dd978d01f6e3cda1e3019488c7fad54b9589f58d23a0c1f2c514bff788d50786c0b0c106ead2adc7029aa1b8ef69000601d201a9add5a94cfdbe8738b9f1e319d4bfad0fb2d99b0888a2c503d59bab0299c3cd5debef5cbee11dace11cf6cf11ce870880c905efad02d5c301ccf566c330e51bfb2609e144001901d201348f020005179a0109eb25dd098602cb9ae48ad4cf01c6dcef9fffc9429efab5aac34090f0dccfa115b0a5c9c58b14dbe9e2c1cd0ce9e3ac8fed05eaa1c2cd8304a3a18edacf01f8e0c0ef810195a0a6f5e74be28de4cf23c4d2b4b714d4f88fe7078ddda48b06f1d2dacd029cc2db85029698e1e101aadb9d834dccb08d38f3df8119eee5af0fc2bce907f9b2ab03d8fc990295bca35ecc855cbee11dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971bfb2609eb01b2001901d50131ff010100002ed5020009fd25ef098602cff8f3c5d6f901c9c8c5a9e7af4398978df7e541869f95ee9715d7b587a4dd1581ded6b38b0d819feae2eb3c000801d5018acea0f901fca7dde0b70197b1b8a0a14fa68b96ff2485d6c4d115d09aa997079ade8ddd06fea0928b02a0cbb2930297d78d8501ad93d1a538000501d501dbf0b71a9e90990fdef08f089fb4d103dfdddf029febb95ff9935cfe851e80fd1cf6cf1280cb0c81ed06809902dd9701d1c169e531f11bfb2609fd3b001a01d5010503aa012ea9020009ff25f1098602d0bc9ff6f3d301c9f0f9c7abe543a5d397e3f74193a4aab8dd15dbe1b8e89f1585f9f1bfd90d83edd5a4f936000701d501abf9f1e1d301fcdaa889bd0197cfe4ec8b4fb5fdfbd5248cf3b89b15d4c5a1dd079c978b9f06ffd3b4d902a1859fb102988f95d701adb6acb739000501d501e7b9bd1aa3b1b30fe2848508a1889b03e0bdf502a0a593608cb15d90d71e86ff1cf6cf1284990c81ed0681b302dddd01d1eb69e531fb1bfb2609ff3b001901d5012ea8010200002dd502000a8325f5098602d1c2f8d9ad8701cac1e282b4d143c0cbabbc9b41adaed3cde915e4ba9befa3158eb0a7d8f50d8989aaa9953c000701d201add8b8e38701fdbfbcdbc901988cbe83df4fd5e3c581249bad9faf15dd9b92e9079f8986a30782b9f9f502a1f8f9ed0298ffa6fb01adfbe2db73c5e7a339fecbc91aadf3e70fe8abf108a4afaf03e1fea102a198c760b2ed5db5fb1e93831cf6cf128bb50c81ed0683e702dee901d2bf69e5328f1ced260a8379001901d2012dd402000608a6018925fb098602d38cfded839501cbbafedb81f343e8ffc980d141d4be91adbb15f1bfb0b9e9159b81f8fedf0d90f2e9efbf31000701d501b0a6a3a59501fed79bd6db0198e7c3e79d5085bbf38324b183fa8d15ea9bfcbb07a3b3fee90786d3e1df02a3a6c1c7029aa7c0f101aee3f49139000501d501a1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75dedf11ea5891cf6cf12969f0c81ed0687b502e0bb01d3bd69e532ad1ced260a893b001a01d501db010100002cb502000a8b25fd098602d3d0aa9e9fef01cbe3b2f8c6a943f6bbd2ece341e1c3a5f88115f5ebe1fdab159f9d948bad0d93c0d4b1cd3b000701d501b195c6e5ef01ff89e5ffe1019985f0b3875095aed7d924b8a0edd715eec6f58107a4ecfcab07888784ad02a3e0aee5029adfc9c301af86cfa339000501d501acefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55e80c31eab8b1cf6cf1299ed0c81ed0688cf02e18101d3e769e532b71ced260a8b3b001901d5012cb4010200002bc302000a912683098602d59aafb1f5fd01ccdccfd193cb449eeff0b1994288d2e3d7d31682f0f6c7f115abeee5b1970d9baa93f7f73c000701d501b3e3b1a7fd0280a1c4faf30199e0f696c550c58785db24cdf7c8b515fbc7ded307a997f4f1078ca0ec9702a58df6bf029c87e3b901afeee0d939000501d501cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5eb8b91ebd911cf6cf12a4d70c81ed068c9d02e2d301d4e569e532d51ced260a913b001901d5012bc202000501d501fb02000a952687098602d6a18894afb101cdadb88c9cb744b9e88489bd42a2dd8cecdf168bc9d9cef515b4a59bcab30da0c5e8fc9335000701d501b5c1f8a9b1028186d9ccff019a9dcfae9950e4eccf8724dcb1afc916849dcfdf07ac89eff5078f87b1b302a681d0fb029cf7f4dd01b0b496fd39000501d501e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5edddd1ec9951cf6cf12abf30c81ed068ed102e3df01d5b969e532e91ced260a953b001a01d501fa010200002ad702000a972689098602d6e4b4c5cc8b01cdd5eca9e0ed44c7a48df5cf42afe2a1b7a5168ff68b92b715b8c0b6d7810da393d3bea13b000701d201b6b19bea8b0281b9a3f685019abbfbfa8350f4dfb3dd24e3cea3931688c8c8a507adc2edb70790bad48102a6bbbe99029daffdaf01b0d6f28f73c5e7a33af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995ef0af1ecf971cf6cf12afc10c81ed068feb02e4a501d5e369e532f31ced260a9779001a01d2010706d1019b268d098602d7eb8da885bf01cea6d4e4e9d944e29ca1cdf342c9eccaccb11698ceee99bb15c0f6ecf09d0da8afa8c2bd31000701d501b88fe2ebbf02829eb8c891019af8d591d75194c4fd8924f2888aa716919eb9b107b0b4e8bb0793a1999d02a7af98d5029ea08ed301b19ca8b373c5e7a33b89b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55f95d31edb9b1cf6cf12b6dd0c81ed06929f02e5b101d6b769e533871ced260a9b79001901d5012a910101000028cf02000aa72699098602daff97cfb1db01d0998e96849d45b384dcd6df43988bc68bd516b2d997aec715da9a8fbbf10db882a7cf913c000701d501bdabb7efdb0284cdf6beb5019caee0d8d351f3f5d98d259db5bfe316aba08cd507b98ad9c7079bd4e8f102aa8aa88902a0f0c2bf01b2eccb9f39000501d501ceeeb51b8cc9bb10a192bd08a0bcb503efc1ad02a090bd638d896085bf1effa71cf6cf12ccb108b9ff05e4c302e8d52f000601d501c31ced260aa706001a01d501ce0102000028b102000aa9269b098602dbc2c480ceb501d0c1c2b3c8d345c0c0e6c2f143a590dad69b16b785c8f28915deb5aac8bf0dbad092919f3b000701d501be9adbb0b5028580c0e7bb019ccd8da4bd5283e8bde325a4d2b3ad16afcb859b07bac3d789079d888bbf02aac495a702a1a8cb9101b38fa6b139000501d501dab7bb1b91ead510a4a6b308a289bb03f0a1c302a0c8b363a0a76098911f85a91cf6cf12cfff08bbd105e4c302e99b2f000601d501cd1ced260aa906001901d50128b00102000027d702000aaf26a1098602dd8cc994a4c301d1badf8c95f545e8f58487a743cca098b5ed16c48addbccf15eb86fbeea90dc2b9d1d7c93c000701d201c0e8c5f2c30286989fe2cd019da89387fb52b3c0ebe525baa98e8b16bccbeeed07beeecfcf07a1a1f3a902abf1dd8102a2d0e58701b3f7b7e7779cf3853bfd92cd1ba1cea310ade29508a6f0cd03f2c28502a1f09563da8160d0871f97af1cf6cf12dae908c0c705e4c302eaed6d000501d20133eb1ced260aaf07001901d20127d601020000000ad126c3098602e685bbd98cbd01d6e9d782a18b47cdf2abb5d945a9f7f6a993178dfda7b8b116b2d5c8c4d70deee4e4bbb739000701d201cfcca1bebd028cf48f9cb301a1ac89918554c1e09b9b26b594baf51786a5f09307d7b7a5b107b989bfd702b3c99dff02aa89f7f901b8c5c59939000501d201c1ecb31bfb82dd10e3b4eb08c28eb303ffa4fb02a9a6eb66a0ff638cf91ffdd11cf6cf13989708dcb905e4c302f4932f000601d201951ced260ad106001901d201249b02000601d201d726c9098602e7cfc0ece2cb01d7e2f3daeead47f6a6c8fa8f45d187b488e5179b82bc82f716bfa799eac10df6cea481e131000701d201d29a8c80cb028e8bee97c501a2878ef4c354f1b8c99d26caeb95d31793a6d9e507dbe29df707bda3a7c102b4f6e5d902abb291ef01b9add6cf779cf3853de4c7c51c8ae6ab10ecf0cd08c6f5c50481c5bd02aacecd66dad963c4ef208fd71cf6cf13a38108e1af05e4c302f5e56d000601d201b31ced260ad706001a01d201d701000601d201dd26cf098602e999c680b8d901d8dc90b3bbcf489edae6bec545f896f1e8b717a887d0cdbd16cbf8eb90ab0dfeb7e3c88b31000701d201d4e7f6c2d9028fa3cd92d701a2e294d88155a190f79f26e0c1f0b117a0a7c3b707e08d96bd07c1bd8fab02b6a4adb302acdaabe501ba95e88539000501d20187a2d71c9ac9f910f6acaf08cbdcd70483e5ff02abf6af6794b363fce520a1dd1cf6cf13adeb08e6a505e4c302f7b72f000601d201d11ced260add06001901d201239502000601d201e526d7098602eba6f7c5abc101d9fde1a9cda748d4cb8def8d46acabc492cf17b9b996dbc516dce5d7c2e30e88ef8dd0c331000701d201d8a584c5c10290edf6b6ef01a3dbc787a955e0dc89f726fdb5bed917b1d3a5cf07e5f18cc507c78a99e302b88be2ab02aebacead01bba0d4cd779cf3853eb5c6ef1cafcee11182fc8708d290ef0486e6d702add68767e1ab64c7ad20b9e51cf6cf13bca364000701d201f9cf02000501d20135f91ced260ae507001901d20122c102000501d2010af726e9098602f0858780adeb01dce9b7b3b58d49cde7e6bcaf47a1d9fdb1c517e0c8d4bb971782dacbb4a10ea0abcca3c108d79cac99cd04e08ec48beb0294b593a8a501a5ecd8b1e356efe593fd2f92a2babf17d8d5e2c507f2f1f69707d3d7d1a102bc94b9b902b2b39c8f01bdd988ef779cf3853f9dd8a51cdef9cb119fafad08e0c6a5048dc89d02b1cdad698eb965ef8f20eff71cf6cf13dce10c81ed05e4c302fec501c9fb69e536d31ced260af709cf09a90983038101e701a5694d372321150f0b07050301132193010101cf00450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0x11cf020f200511070c0c14030111220601070304011500062c01c70100050601bd0100050601b50100053501b10218100c1503131b0211071803010508030302120502000011af020b1e16101016450402010a0511ad0203000011a930000506019f01000506019901000506018d02010000118b0700050601ff0100050601ef0100050601e50100050601dd0100050601d10100050601cf0100050601cb0201000010c902010900430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block38 (.nil))
      35 327 0x13e30200050601d10100050601b90201000013ab020b01080414041104030a0e182303060404130101140513a902030000138d026a040634160c0d0118170103010508020303123a00051801f5020a10160e18140133030602010a010101100502000012eb1900050601e50100055101e1020b09041811140710091b1701030f0601100512df1600051701db021503162620033303110103010c0512d91200051901d9021c301419030a0b031809010608010e0512d51400052501c90100050601b50100051f01ad02041404080c232203121c02080f020e0512ab0203000012a30201000012890208050502182f0104141206131d010e051287020703010649600c0c3902010903010e050400001287021d18100167130314022014010c0512850203000011ef0201000011ed020706010c210216021819111007090e05027800450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_19Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block39 (.nil))
      35 413 0x16c3020e0f16012f270c23060108010c0516bf1300051901b1020b0d0108030c14051433011809100e0516ad1400051d01a5020806180c0c042704010b0c1902131000071d01a302030000169f0213010b17020c171e06011818090c010101011205169b1e00051701dd0213070618480a0802041506160c0515d91200051901d1020a02180d0c10020c0f02181902170e0515cf1400052501cd0100050601b3020100001595020510040b21041434130b0a0206010e051519000501a201158f020a0329060b09052c040b0c01090a04021005158b1700051901f7020c0d02100d0c0c0c21011208240d0e0514f51400055501e502640e1a04170115010217011807111603100514e3021225040f0a180101181305030d090e0514e10205000014d72f00050601c90201000014bb02080c260c0c1f0718170102080b020101100514b91c0005190195020e0810130302140f0c012e0c06090e0514930203000014870201000013ff021705181602670c38010e06010c0513fd0203000013fb021b1911051802130401230c010207020803031205024d00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block40 (.nil))
      36 1129 0x1aa502000bfb27ed098601ea99c0ebf8cf4e88c0a3fdc54bca9bd7ddb7499fcaace4811998dec7f4bd18b598e4a1ab0f8eebf7f98b06efbcd9b7853b000701cf0194b3feecdd05001601cf01b08fbdbd04000601cf01d9fee2f501cfcc889309000906b301ba88ff03000901cf01bf93c903000501cf0183f56bf6f123fcfb1cf6cf15cafd0e000701cf018adb02000a01cf010bfb02001901cf011aa40102000019ed02000c8727f9098601ec84bca09aab4ed6e9b5b3b94c9685bfc0b349e988c6b0e519b281eac09118cdd897baf70ee1e88e89e106f6af85e2f941000701cc0196c9a6b1b105001601cc01b8c38d9104000601cc01dcd9f2a901d19caaff09000901cc01dcafbd03000901cc01c3d4cd028cf3f573f7a96ce39524a1871cf6cf15e0d116000701cc018de702000b01cc018701001a01cc01ec01020000000c8d27ff098601ecf9f9faab994efdfdfe8eb34cbbfab3b1f14a8de7d3979719bed3bbe5fb18d9f7f187dd0ee994ddb7eb06f9e89bf8f33d000701cc0197d3fa93db05001601cc01bcdcf4fb04000701cc0187ba8301d284bcb508000901cc01ebd4df03000901cc01c5f58f03000501cc01b1836d99a724b38d1cf6cf15ebbb0e000701cc018fad02000b01cc018d01001a01cc01d101000601cc01912883098601edc8a38be18d4f988bd9a0af4cd59dd5fdc54aa6a786b0e319c789f1ff9718e28d8290a10eee87e7d6c706fc8eaadcef36000701cc0198b0b1fff705001601cc01bfc3ba9704000601cc01defb94bf01d2c9f2d909000801cc011ef5edcb04000901cc01c7b5bb028cf3f574d7bf6dbdb324bf911cf6cf15f2d716000701cc0190b102000b01cc019101001a01cc01bf01010000000c972889098601eebde0e5f1fb4fbfa0a1fba94cfb92c9ef834acb8693979519d3dbc3a58118eeacdbdd870ef5b4b784d106ffc7c0f2e903f6c7fab9f30299bb85e2a1018987febeab47e5dad1b520d191f6bb13caa4adbd08c3dda281068fece6b302e0a8dc9901d3b2848f73c5e7a335f5f4bb1f8592ed0edaabb307d9fead04c9d5fd028cf3f57591996df3c524d1971cf6cf15fdc10c81ed05e4c30391f701c9fb69e5308b1ced250c9709cf09a90983038101e701a5694d372321150f0b070503011319a501010000198301d300051d01f3020d1716030206020c025850190c0518ed1200051f01d30201000018c302120b03041414042a0630120303010e0518c102030000188d020b0216020828040f04010436060701011005188b022a0402180b09041305150201300207020d01120518870205000017ff0204060805492d0a11020e08010c0517fb6300053501e9020706051113010910065e1a3002021401100502000017e102120b010218142d0601041019030310030201120517dd3000051901d3020e0a040b0d3e0a0a0c1a030d0e00051901cf0203000017bf02130a02010c1f46071602090708010e0517b90208080b010b010c170107550403060f01100504000017b73200050601a30201000017810212022f0c18011c081d0406060f010e05021900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block41 (.nil))
      36 3463 0x20bb02000b8126f3098602e79d96a8ffbb01d7c4da98ccbd47ec9e8899bf45c7a7f8d9f51797e2d2f3a716bc949bdd910df4d4e4f8b136000701d201d1c6f6fdbb028de687c4d501a1f0b7dcb354e5c7edad16000601d2019087faf507dad7fea707bc9daa9102beb5dbcf02b4cbc7a901bf86d0c973c5e7a33fd7c5c31cf99fcd11af92fb098cc0e504e089f702b3e4fb69eecf66cca9218e811cf6cf13eee748000701d20181a302000601d201851ced260b8106001901d20120ba02000604f2018f2781098602eae686a3f9f501d9d6ea95c99348c7ce8798b1469fe3b1e2db17b5a190cbc916d8de97baff0e86adbd93df31000701d201d7b9e9dbf50290bd98e3fb01a3bea8bbfd55d1b3d6a316000601d201adbcd1db07e4bef0c907c5ddbdff02c1cad8a102b7d483e701c0f9cec71d000501d201a8c4ed1d9e888311c59eb5099889eb0f000501d201b6ecb56af5a167cee721b88f1cf6cf14888912000701d201858d02000601d201cb1ced260b8f06001a01d201c50100060d8501932785098602ebe8caebd3e101daa593a6ff8748e1dbe2aaad46b986d4aeaf17bdd7c6e4e516e0f3a8c3c30e8bb4c489a331000801ce0191c1ade102919f9ddacf01a3f991e9c955f09bcfd715000601ce01b5f0a1af07e7a5b5e507c8b8fac302c2beb2dd02b8c4958b01c1bf84eb1d000501ce01bfd6f91da8cab711cbc6a1099bb0ff0f000501ce01b7dca16b9bdd67f48b21c4931cf6cf148fa512000801ce019901000601ce01df1ced260b9306001a01ce01a5010100001f9702000b952787098601dacca7efda8148eee2cff3ab46c5d8a5d49917c1f2e1f1b316e4fdf187e50e8df887c48534000701d201d9fdad96d70291d0a095f901a496c6c0af55ffcfccb116000601d201ba8a899907e8d8d8b307c9e6d8e502c2f89ffb02b8fc9ddd01c1e1dffd1d000501d201cb9fff1dadebd111ceda97099d84c90f000501d201b894976baefb6886dd21ca951cf6cf1492f312000701d20186df02000601d201e91ced250b9506001901d2011f9602000608980199278b098602edacb1d79ac301db9ad1818ff54988f0ab85a746defbc89fed17caa9988acf16ed938290a90e92ff8eb9c931000701d501dbd584e8c30292b2a58ccd01a4d1afedfb569eb7c5e516000601d501c2bdd8ed07ebbf9dcf07ccc295a902c3ebfab702b9ecaf8101c2a796a173c5e7a340e2b28b1db8ae8511d5828309a0abdd31000501d501b984836bd5b768ac8121d6991cf6cf149a8f12000701d50187eb02000501d50137fd1ced260b9907001a01d501f7010100001ecb02000b9f2791098602eef098c2e1a501dc908edba0e349b084f3e0a14784f0bc91ab17d6fae9b0b916f9b2dbdd8f0e9ac9d8e9ef3b000701d501de98c8a3a50293c5acbecb01a5a9cdf2ad56ccd3bbf316000601d501cf8b90ab07efd985b907d0cbb08f02c599c29102bb94c8f701c38fa7d71d000501d501858d9d1dc891d311debde509a5a6bb0f000501d501baabe56c8f9168e3f721e89f1cf6cf14a4f912000701d50189bd02000601d5019b1ced260b9f06001a01d5010511cd011e9102000ba72799098602f0f5a1d294fd01ddace0fe8ccb49e4a0aa849947b7b781a8d317e7e7d5e2f11789dcfdee970ea4d7e6d4f736000701ce01e1c7f7c6fd029589b6abf301a69fa0cdc5578aa3aedb16000601ce01dff2afd307f5a68ff107d682a99702c780f78902bcf4ebbf01c49a949f1d000501ce01b3b1b51ddd96bb11eb8dbd09abf4e30f000601ce018bbd6cdc8969aebf2280a71cf6cf14b3b111000701ce018bd502000601ce01c31ced260ba706001901ce011e9002000501ce01f502000bab279d098601ddfb8a8fc2bf49feae85969547d0daa3f4a717f09e8bfc8d1791f28ef6db0ea9deedcabb2e000701ce01e39fcf98e90295ebbba2c701a6da89fb9157a98ba88f16000601ce01e8a5ffa707f88cd58d07d8dde5db02c7f4d1c502bde4fce301c4dfcac31d000501ce01cac3c11de7d8ef11f1b5a909af9bf70f000501ce01bcfba96d82c569d3e3228cab1cf6cf14bacd12000701ce018ce102000601ce01d71ced250bab06001a01ce01f4010200001de702000bad279f098601dea29ed89db94a8bb4f2df9347ddabf59a9117f4b9a788db1795fcd7bafd0eaca2b1859d34000606b80104e48bbb81df02969cbdddf101a6f7bed1f757b8bfa4e91700050ff10117ecbfe79107f9bff7db07da8bc3fd02c8aebee302be9d85b501c582a5d573c5e7a341d68cc71decfa8911f4c99f09b0efc132000501cd01bdb39f6d95e369e6b52292ad1cf6cf14be9b12000701cd018da702000601cd01e11ced250bad06001a01cd01e60100060cdc01b327a5098601df97dcb2aea74ab2c9bbba8d4883a0e98bcf45e6d59397a918818af8aec517a29cb187e30eb3ecfbb5c306c68ecfafcd36000701cd0197afc58fef05000b01cd0127f4c0ddd905000501cd0107fdd9dfc505000601cd01c9dc86bd04000601cd018da7b9d104000801cd0111fe858109b5ea9f08000501cd01bedb816dcfbd6a9eab22a4b31cf6cf14c98512000701cd018ef902000501cd0138ff1ced250bb307001901cd011dbd01010000000bbf27b1098601e182d7e6d0834b80f2ccf08148cf8ad0eecb46b093ace48d189aae9afa9917badbe4a1af0ec38290968f06cd80fbdbc13e000701d00199d5d3f3eb05000c01d0019ec2ebfd04000601d001868daf9904000601d001ccb795f104000601d0018ebc9bd504000901d00190fcc509bfdfdb07000501d001c1aac56ec2f16b8e9722c8bf1cf6cf14ded912000701d001929d02000601d001bb1ced250bbf06001a01d001ef010100001cb302000bc927bb098601e2c6bed296e54bc294f0dcf7498ea2e7abdd46edb1ece48b18afb6a2b99f17cf90cef6d90ecfd3e1bbf906d2e0a0d5b740000801ca01cae09cbd04000c01ca01c1c4cd9b04000601ca018d8ddc9f04000601ca01ced8b88704000701ca01b8988303000901ca01a0e09309c881cd07000601ca01c2936fa3876bebb122e6c91cf6cf14f0df11000701ca0194fb02000601ca01ed1ced250bc906001a01ca01b201000501ca01a702000bcb27bd098601e2edd39af1df4bcf9bdea5f5499af4b8d1c718b3d1bdc5ed17d39b97bafb0ed297a4f6db2e000d01ca019bfbe2d7e705000c01ca01c8c4faa104000601ca018ec0feed04000601ca01cf92a5a504000601ca018fd0fdd904000901ca01a3f48909c9d59707000501ca01c3fa896fb6a56bfe8322eccb1cf6cf14f4ad12000701ca0195c102000501ca0139f71ced240bcb07001a01ca01a601000501ca018f02000bcf27c1098601e3bbfcaca7d34be9a9b9b7f149b497db9d9b18bc87f3df8917dbb0a8c3bf0ed79eabec9f2e000d01ca019cdde7cebb05000c01ca01d6c5d4ad04000601ca0191a7c48904000701ca0185ffe103000701ca0182c98503000901ca01aa9bf509ccfcab07000501ca01c4e9f56fdce16ca3a722f8cf1cf6cf14fbc912000701ca0196cd02000601ca018b1ced240bcf06001a01ca018e010200001c8302000bd127c3098601e3e390f582cd4bf6b0a780ef49c0e9acc38518c0a38eebd717dfbaf187e10ed9e1efa78134000e01ca018eea89e504000c01ca01ddc681b304000601ca0192dae6d704000601ca01d0bfecff04000701ca019baedb03000901ca01adafeb09cecff507000501ca01c5a1eb6fefff6cb5f922fed11cf6cf14ff9712000701ca01979302000601ca01951ced240bd106001901ca011c8202000501ca01ed02000bd527c7098601e4b1ba86b8c14c90be8292eb49da8ccf8ed918c8d9c584f317e7d08290a50edee8f69cc52e000d01ca019df0ef80b905000b01ca0128ebc6dbbf05000601ca0195c1abf304000601ca01d1b3c7bb04000601ca0190ccfa8704000901ca01b3d7d709d1f78907000501ca01c691d77096bb6cdb9d238ad51cf6cf1586b312000701ca01989f02000601ca01a91ced240bd506001a01ca01ec010200001bcb02000bdb27cd098601e5a6f7e0c9af4cb7d2caede54a8081c3809718d5ab96aadd17f3efdbdd8b0ee6b3c0cceb34000d01c7019f83f6b2b705000c01c70180c7e2d104000601c70199db93dd04000601c701d2e18f9504000601c7019197ab8904000901c701bd93b909d6f1e707000501c701c7b9b970d0956d9393239cdb1cf6cf15919d12000701c70199f102000501c7013ac71ced240bdb07001a01c701ca0100050395010be727d9098601e791f394eb8b4d85fbdca3d94acbebaae39318eeceb8f6b1188caf8ef6d70ef5c8d5adb708b4f5cfc59b03f6c7fab9f302a1aa8596b3018987febeab47e5dad1b529aac9f0f513caa4adbd08a28ee3b106c3b6e4bf02d5bc9ec9028dcdc6a70192ac8d8d49c3d8ff25a9e0a712d08afd09e0e7a304f3b99102ca88fd71c3c96e82ff23c0e71cf6cf15a6f10192000701ce019d9502000601ce01831ced240be706001901ce011b89010100001acd02000bf327e5098601e8fceec98ce74dd4a4edd9cd4b97d592c68f3af2b7ace4bd1987f1dbc28513d0e7e4a1bf0adee7cbe5b905ada7f8b7d702e6fcc5978901aefcf2afe95bd3dab1b72dd7ffbfb918ffc7998f08aac2b3850889cca7a302d897adfd02cdc7b3eb01cec19bcb73c5e7a335f5f4bb1fa584970edaabb307d9fead04bc92f1028cf3f572b6fd6baed923e4f31cf6cf15bcc50c81ed05e4c303a0b901c9fb69e53bbf1ced250bf309cf09a90983038101e701a5694d372321150f0b07050301131acc010201d200450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1231,1,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block42 (.nil))
      36 3683 0x3491020009e125d3098602beb7dff4f5db01bf87ecdfe09d3fd7f9cacadf3dd4a59187d514c6e1db82c713f5c6f187f10caabad09b9105cdbdc7af9f048e93c5b3db01ef94c2bab5018fbfc1bcd34b9589f58d22959be3e314bff788d506ead2adc706cfd2b4f1029aa1b8ef0291c6948901a9add5a976000501d201b9f1e319d4bfad0fb2d99b07e8b3e303d59bab0290eb9b5debef5af9891dace11cf6cf11ce870880c905efad02d5c301ccf566c330e51bfb2609e13b001901d201349002000508a30109eb25dd098602c0fe8ba896a901c0cbd3cba6ff40999beeb7d53e93bda7c4e714dbe9e2c1cd1489fbdbdd9b0cb78ca1c0fb05d39ceca9950492aee0c0a901f189cee3870190d2c8eed14be28de4cf22b89dc58114d4f88fe706f1d2dacd06d6b78c9b029cc2db850293debfa301aadb9d836ffda0f538f3df8119eee5af0fc2bce907f0b58103d8fc99029382e95ecc855bd6a31dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971bfb2609eb01b2001901d20132810200050ef10109fd25ef098602c5c9bfeaeacf01c3ac8cd9d9c9418ed9c8c8c33f859c8399a11581ded6b38b14aedae8c3cd0ccdec80d1ed32000701d50199f9aaf0cf01f4c2e4f9810192dba2fbe74cece1c6f922f7a0dab714fae0b6a106fea0928b06e2d2dccd02a0cbb2930297d78d8501ad93d1a539000501d501dbf0b71a9e90990fdef08f089fb4d103dfdddf029febb95ff9935cfe851e80fd1cf6cf1280cb0c81ed06809902dd9701d1c169e531f11bfb2609fd3b001a01d501d5010100002eab020009ff25f1098602c68ae28ed7c501c3d3a1a2b4c3419be0b691c13f91edd4bf8b1585f9f1bfd914b2e5b187ef0cd0afc48ccf3b000701d5019ae596d9c501f4f3e7b4ab0192f8d7d2cd4cfc95c3d322fea187bd14fefa9e8b06ffd3b4d906e480baef02a1859fb102988f95d701adb6acb739000501d501e7b9bd1aa3b1b30fe2848508a1889b03e0bdf502a0a593608cb15d90d71e86ff1cf6cf1284990c81ed0681b302dddd01d1eb69e531fb1bfb2609ff3b001901d5012eaa010200002dd702000a8325f5098602c78da6d6b1b101c4a1cab3eab741b5ee91a3bd3fab90f78adf158eb0a7d8f514bafac290b30cd5b6cb82933c000701d5019cbceeabb101f5d5ecaaff0193b3c180994d9afdbd87238ca1e1c91587adeddf0782b9f9f506e6dbf7b302a1f8f9ed0298ffa6fb01adfbe2db73c5e7a339fecbc91aadf3e70fe8abf108a4afaf03e1fea102a198c760b2ed5db5fb1e93831cf6cf128bb50c81ed0683e702dee901d2bf69e5328f1ced260a8379001901d5012dd6010200002cdd02000a8925fb098602c8d18dc1f89301c597888dfba541dd82d9feb73fd185eafc9d159b81f8fedf14c79a9bdd990cdd8195b2b93c000801d20180b1e69301f6e8f3dcfd01948bdf84cb4dc999b39523a1a2e8db1593fba59d0786d3e1df06eae5929902a3a6c1c7029aa7c0f101aee3f49138000501d201a1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75dedf11ea5891cf6cf12969f0c81ed0687b502e0bb01d3bd69e532ad1ced260a893b001a01d201dc01000603a7018b25fd098602c992afe5e58901c5be9cd6d69f41ea89c7c7b53fddd7bca287159f9d948bad14cba4e4a1bb0cdfc4d8ed9b31000701d5019fec9dcf8901f799f698a70194a993dbb14dd8cdafef23a8a395e11598958d8707888784ad06ec92f0bb02a3e0aee5029adfc9c301af86cfa339000501d501acefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55e80c31eab8b1cf6cf1299ed0c81ed0688cf02e18101d3e769e532b71ced260a8b3b001901d5012cb5010100002bc502000a912683098602cad696d1abeb01c6b3dab0e78d42919e90a2af4083ccb093c515abeee5b19714d7c4bdeea10ce78fa39dc13c000701d201a2afe189eb01f8acfdcaa5019581b1dfe34e86e9a5fd23bda49cf315a4e2c4c5078ca0ec9706f09c8ba102a58df6bf029c87e3b901afeee0d939000501d201cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5eb8b91ebd911cf6cf12a4d70c81ed068c9d02e2d301d4e569e532d51ced260a913b001901d2012bc402000603a701952687098602cbd8db9985d701c78283c29d8142ababebb4ab409cefd2df9915b4a59bcab314dfd9cef6e50cec96aa938531000801d50187b8dbd701f98f82c0f90195bc9b8daf4ea5d19fb123cba4f6ff15ad969499078f87b1b306f2f7c7e502a681d0fb029cf7f4dd01b0b496fd38000501d501e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5edddd1ec9951cf6cf12abf30c81ed068ed102e3df01d5b969e532e91ced260a953b001a01d501fb010100002ad902000a972689098602cc99fdbcf2cd01c7a9988af7fb42b8b2d8fda940a9c1a4858315b8c0b6d78114e3e497bb870ceed9edcde73b000701d201a4f3a4c4cd01f9c084fca30195d9cfe4954eb5859c8b23d2a5a48515b1affc830790bad48106f4a5a68702a6bbbe99029daffdaf01b0d6f28f73c5e7a33af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995ef0af1ecf971cf6cf12afc10c81ed068feb02e4a501d5e369e532f31ced260a9779001a01d201d80100050ef1010a9b268d098602cd9cc284ccb901c7f7c19cadef42d2c0b48fa540c2e4c6d0d715c0f6ecf09d14ebf9a8c3cb0cf3e0f4c3ab32000701d201a6cafc96b901faa289f2f7019694b991e14ed3ed95bf23e0a5fe9115b9e3cbd70793a1999d06f780e2cb02a7af98d5029ea08ed301b19ca8b339000501d20189b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55f95d31edb9b1cf6cf12b6dd0c81ed06929f02e5b101d6b769e533871ced260a9b3b001901d2012a9302000601d201a72699098602d0a48fdbd9fd01c9e2bcd0cfcb43a0e9c5c599418eceaeb3d315da9a8fbbf11584b8dbdd970d82f689a3f731000701d201abd2838bfd01fcc898d6f30197c4f59ac54fb0a581db248aa88cb515d2febad3079bd4e8f106ff93989702aa8aa88902a0f0c2bf01b2eccb9f39000501d201ceeeb51b8cc9bb10a192bd08a0bcb503efc1ad02a090bd638d896085bf1effa71cf6cf12ccb108b9ff05e4c302e8d52f000601d201c31ced260aa706001a01d201cf01000601d201a9269b098602d0e5b1ffc6f301ca89d199aac543adf0b38e97419b9fffd9bd15deb5aac8bf1588c3a4a1b90d85b9ccded931000701d201acbdeef4f301fcf99b929d0197e2a9f1ab4fbfd8feb52491a8b9bb15d798a2bd079d888bbf0780c0f6b902aac495a702a1a8cb9101b38fa6b139000501d201dab7bb1b91ead510a4a6b308a289bb03f0a1c302a0c8b363a0a76098911f85a91cf6cf12cfff08bbd105e4c302e99b2f000601d201cd1ced260aa906001901d20128b101010000000aaf26a1098602d2a998eb8dd501caff8ef3bbb343d584fbe99141c194f3cafb15eb86fbeea91594e2fdee9f0d8d84978eff39000701d501af81b2afd501fe8ca2c49b0198bac7f5dd4fedf4f4c324a6a9c0cd15e3e5d9fb07a1a1f3a90784ca919f02abf1dd8102a2d0e58701b3f7b7e773c5e7a33bfd92cd1ba1cea310ade29508a6f0cd03f2c28502a1f09563da8160d0871f97af1cf6cf12dae908c0c705e4c302eaed6d000501d50133eb1ced260aaf07001901d50127d701010000249d02000ad126c3098602dafedfccc9ab01d098ecc7c5cd45b2f9c2c1ef439880d9ce8516b2d5c8c4d715da96cef6e10db88091f6813c000701d501bdaadba7ab0284cdccb4e5019caec7b9a351f3e8bcbd259dafbeb316ab9cbf8507b989bfd7079bd3d3e102b3c99dff02aa89f7f901b8c5c59939000501d501c1ecb31bfb82dd10e3b4eb08c28eb303ffa4fb02a9a6eb66a0ff638cf91ffdd11cf6cf13989708dcb905e4c302f4932f000601d501951ced260ad106001901d501249c02000501d501d902000ad726c9098602dcc2c6b8908d01d18eaaa1d6bb45da8e8b9ce943bdf5cdbfc316bfa799eac115e6b6a8c3c70dbfcadca6a735000701d501bfee9ee28d0285e0d3e6e3019d86e5bdd552a284b2cb25b2b0c5c516b7e9f6c307bda3a7c1079fdceec702b4f6e5d902abb291ef01b9add6cf73c5e7a33de4c7c51c8ae6ab10ecf0cd08c6f5c50481c5bd02aacecd66dad963c4ef208fd71cf6cf13a38108e1af05e4c302f5e56d000601d501b31ced260ad706001a01d501d801020000239702000add26cf098602de86ada3d6ef01d283e7fbe7a94681a2d3f7e343e3eac1b18116cbf8eb90ab15f2d68290ad0dc795a6d6cd3b000701d501c2b1e29cef0286f3db98e1019ddf83c28752d0a0a8d925c7b1ccd716c4b7ae8107c1bd8fab07a3e689ad02b6a4adb302acdaabe501ba95e88539000501d50187a2d71c9ac9f910f6acaf08cbdcd70483e5ff02abf6af6794b363fce520a1dd1cf6cf13adeb08e6a505e4c302f7b72f000601d501d11ced260add06001901d50123960102000022c302000ae526d7098602e08bb6b38ac701d3a0ba9ed39146b5be8a9bdb4496b186c8a916dce5d7c2e3168380a4a1b50dd1a3b4c1d53c000701d501c5e191c0c70288b7e58689019ed4d69d9f538df09bc116000601d501d59ecda907c78a99e307a99d82b502b88be2ab02aebacead01bba0d4cd73c5e7a33eb5c6ef1cafcee11182fc8708f5aed931000501d501add68767e1ab64c7ad20b9e51cf6cf13bca312000701d501f9cf02000501d50135f91ced260ae507001901d50122c201020000219502000af726e9098602e4d6eaf5deed01d680f3ad85db47aafbe4acc945888fe29ce31782dacbb4a116a7dfb187e70de88393d2c708b4f5cfc59b04cdabdbf0ed028bf0fb9c8301a0ddb0aab55498c3fdeb2dd7ffbfb916fb86f3e307d3d7d1a107b5b8d2e702bc94b9b902b2b39c8f01bdd988ef73c5e7a33f9dd8a51cdef9cb119fafad09849ef304e089f702b1cdad698eb965ef8f20eff71cf6cf13dce10c81ed05e4c302fec501c9fb69e536d31ced260af709cf09a90983038101e701a5694d372321150f0b07050301132194010201d900450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1231,1,false⟩],1233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_19Block31 (.cons rankEight1155Head1193component_19Block37 (.nil)))
      20 3780 0x801d901c5b5fbed98f101c3a0b0db8ef7418ae5c984fd3f81b7fa9b9f1580bda8deb51f0007039001cd8b98b8d305dd9cae82bd0499d98892f101f4b48fabbf0192d2bcb3d91d000503a70122f594bd8905000603ac01fdeabfb504000503a7010603b1019698e1e104001603b101fead8903000503b10196e9b15cf8bb5cbee109003801d901fb0101000005000501d701fb01000801d70102c780ff8799eb01c49a9984a98d41b3b381b8af3fa8dfec85c5158dcaced79714ba97faf8a10cd4f9c8e7c105e0e5e6f4ef049ca8c2f7eb01f5ccccfca50193adfafde34ae78ae9eb238af8daf314b3b1bfe3078298929706e6bb95a10298f4ddb962000501d30101a8c684ef4cceb0e13897aca519c4e5cb0fa9a3ad0883aaf303d2fc9d029897ab5db2b95cf8bb27001b01d8012601001c01d801fa01000604e40136db020004001201d80108dcd1cf859f06000c01d20102f49b9aacb506000701cc01dfa9f69ad305000601c60165c1cd80bd05000501c1012fafd791a505001401bc0106ace1a0d705004c01b7012701001b01b70136da011bb7023d88bba9a4d909d525c7098614adbeb8b6f30c9ba5bbbac505c6cb9b83ab04898cbebe9701eceeb3d6b9018e8f85b3ef4ab8d288f121eb99d5bf14a6dc99d906e29eddf306c6d2fcb10297c6a9bb028ef5e09d01a7ddb2bd4c9ee8b337f4bbbf19b4f8910f9fe1d707dee5bf03d0daa7028e9bd75cf8bb5a899d1d88d51cf6cf11b8b307f6dd05e89102d29f01caf966c330a91bfb2109d5019e001901d5011bad01040000348f0209000701d40102cdb18488c98301c883e8ebc5b542d6cdcec1e740c6e183d9ad15c2a0abf38f14ed9dc9ebe90cf4c6cdc58905ef94bac2a704a6ecef978301fab1be968d01969dd8c0bb4ca1e1998323e2bfdecb14e6a692bb0793d9c68f06f7b7b0e9029eb1dec162000501d50101abead2a74e8dc8a939a3c68d1a84c2e30fcfc1d50888a2c503dc89c50299c3cd5f9bc15debef27001b01f5012601001b01f501348e01020400050f89011201f80108e7bc94dcc306000c01f20102f7e9b1c9c106000701ec01e1bf9ddfa705000601e60166bfd3aba905000501e1012feac0bef105001401dc0106b4d2bc9b0500050584010a01d201050584010501cd0101a490bf9f05000505840178fc868b759e88cd73c5e7a30c003d01b7012e01001b01b70133f10119fb023dd4a59187d509e125d3098614c6e1db82c70caabad09b9105cdbdc7af9f048e93c5b3db01ef94c2bab5018fbfc1bcd34b9589f58d22959be3e314bff788d506ead2adc706cee4aacd029aa1b8ef0291c6948901a9add5a94cfdbe8738b9f1e319d4bfad0fb2d99b07e8b3e303d59bab0290eb9b5debef5af9891dace11cf6cf11ce870880c905efad02d5c301ccf566c330e51bfb2109e1019e001901d50119f80103000031ff08000801d70102d2df8ac5e0eb01cb9fb9c3ba8d43dfe8c193af41cbccc0aec515eec495ba97159892b8ada10d8f8fa6bcc105fb9e9d8fef04afdab7beeb01feb4df85a50198d2ec9ce34ffad188fd24ac8dc9f315e7a1dfc507a2b5f5970785d9caa102a2ff8ab962000501d80101aecc9fef05000517b80199b5a51aba8ccb0fefd4ad0890c4b703e3dd9d029be48f60dfb95ecc851d001b02a0012601001c02a001fe01000605ac0131e5020004001202a00108f0bfcee5a106000c029a0102faeac4f78b060007029401e3a6a9aded050006028e0167a8d8cf83050005028901309bc2fa9b05001402840106bb9bbde90500050a85010a01fa01050a85010501f50101a5b8d9950500050a850179f882b976969b8f73c5e7a34dccb08d4b99e2db49c3d8ff38f3df813792f38735f5f4bb28d2d69327b2898526c1f7e119eee5af1988cbc93800050a8901b1cda503003101b7013801001b01b70131e40118f3023e93bda7c4e709eb25dd098614dbe9e2c1cd0cb78ca1c0fb05d39ceca9950492aee0c0a901f189cee3870190d2c8eed14be28de4cf22b89dc58114d4f88fe706f1d2dacd06d5c8918f029cc2db850293debfa301aadb9d834dccb08d38f3df8119eee5af0fc2bce907f0b58103d8fc99029382e95ecc855bd6a31dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971bfb2109eb019e001901d50118f2010400002ed308000801d70102dcbfe1a696db01d18cd3fda79d45d9c6d4b7df43bdb0b9f6d516bf9093a7c715e69ffd8af10dbfbcf1fe912c000601b70104bfe9d0d4db0285dec7c9b5019d85c4c5d352a1b08c8d25b28a9ce316b7d2f7d507bd9bd2c7079fd5b7f102abafdf8930000501ce0101b3cfec9f77eebcb93beff9b51b9bcebb10aa95bd15000501d301f1d4ad029febb963c4895ff9930d003801d301d20102000000002ebd02000b001201d3010980dfb7a89706000c01cd0103809fe7e2dd06000701c701e6c6a4d4eb05000601c10168e5e28fa505000501bc0130f3e0fecd05006001b7012609fd03001a038901bc0117b7023f859c8399a109fd25ef09861581ded6b38b0ccdec80d1ed05ddc8aeeb830499f9aaf0cf01f4c2e4f9810192dba2fbe74cece1c6f922f7a0dab714fae0b6a106fea0928b06e1e296b902a0cbb2930297d78d8501ad93d1a55d000505d601dbf0b71a9e90990fdef08f089fb4d103dfdddf029febb95ff9935cfe851e80fd1cf6cf1280cb0c81ed06809902dd9701d1c169e531f11bfb2109fd3b001a05d6019e010403000901d40102ddcbcca9dac301d1e0c7b2cff545f5c2bbc5a743d8ba9ddfed16c893b4cacf15eeffc9d0a90dc4f285f9c92c000601b40104c1d0d7a8c30286c7cacccd019dc4c6adfb52c2b185e525c18ad48b16c0d398ed07c09bddcf07a2c9d5a902aca7ef8130000501d50101b497f5e77886c0933c87fccd1ba6c4a310b0dc95150005048401f39c8502a0a59363ec81608cb10d001b02cd012601001c02cd01a70101030005049d011202d0010982c6c2f6dd06000c02ca010380ecebd29f06000702c401e6f4c0caf905000602be0168fae396b705000502b90130fdc7f0ef05001402b40106c8adc18505000504bf010a02aa010509b8010502a50101a8898d8105000509b8017beffb957886c09373c5e7a34eea94994cb2d7af49c3d8ff39e7b9bd388384ab20000509b801a5a987288295b107000509b801a3b1b319bbc7e518e398d10b000509b80181a6b703000509b801e284850fa3dea307000509b801a1b9df0af4fa9907000509b801a1889b0880b7bd07d9fead05a0d6d7058bf4e104f3b99117002901b7014401001b01b7012e91011789023f91edd4bf8b09ff25f109861585f9f1bfd90cd0afc48ccf05dedbb69d81049ae596d9c501f4f3e7b4ab0192f8d7d2cd4cfc95c3d322fea187bd14fefa9e8b06ffd3b4d906e38fde9302a1859fb102988f95d701adb6acb75e0005029501e7b9bd1aa3b1b30fe2848508a1889b03e0bdf502a0a593608cb15d90d71e86ff1cf6cf1284990c81ed0681b302dddd01d1eb69e531fb1bfb2109ff3b001902950117880103000009040204040101181302030215011816021404100405161d00051601020215051713055f120701090f1802171011000d0cc5012dbf020004001201dd01098694da93e906000c01d701038286f3b1a306000701d101e7d0f8b79505000601cb0169a4e5a4db05000501c601319195d5b305001401c10106cafdf4f105000504f9014c01b7012801001b01b7012dbe0116e5023fab90f78adf0a8325f50986158eb0a7d8f50cd5b6cb829305e181c580fd049cbceeabb101f5d5ecaaff0193b3c180994d9afdbd87238ca1e1c91587adeddf0782b9f9f506e5eaedc702a1f8f9ed0298ffa6fb01adfbe2db73c5e7a339fecbc91aadf3e70fe8abf108a4afaf03e1fea102a198c760b2ed5db5fb1e93831cf6cf128bb50c81ed0683e702dee901d2bf69e5328f1ced210a83019e001a05e001df010403000901ea0102e38a87d0bcb301d58684c9f185478281c3a5d744e0bcbebbfd16f5beea93ff169af7ecb1f90de08c8cbf992c000601ca0104cad9aeeab3028ad795a4dd01a0818ce2eb53e898fcf5268cb9f2fb16edefc4fd07cfa596ff07b197c6f902b183a7d130000501eb0101b781fe9778fed2d53d80d4dd1bddb29310d1d1a5150005048e01fb879502a2c5d565b4d160ecc70d001b02d7012601001c02d701d90101000017040e190401045a1904191518040e14000a0490011202c401098bc9fcffbb06000c02be010383edfeffe906000702b801e8dbcc99bf05000602b20169e3e8ba9105000502ad0131aecaac9905001402a80106cef6c2d30500050490010a029e01050490010502990101a9b1a6f70500050490017cebf7c378fed2d5080005049001b9869f4cff91d949c3d8ff3aa1a6db38bb8cfd35f5f4bb29ced2c128aa9bc726c1f7e11abdd7b519d585f318fbfea718c19dd51899aa91178dfb870ff1e7d30fb383c50edaabb30bacdca90afff09f0ac0c3c908a9aa8d0888b8db07d9fead5f002901b701410a8903001a03c801c50116a3023fd185eafc9d0a8925fb0986159b81f8fedf0cdd8195b2b905e4badb96f7049f80b1e69301f6e8f3dcfd01948bdf84cb4dc999b39523a1a2e8db1593fba59d0786d3e1df06e9f3c4d502a3a6c1c7029aa7c0f101aee3f4915d000503c801a1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75dedf11ea5891cf6cf12969f0c81ed0687b502e0bb01d3bd69e532ad1ced210a893b001a03c801a2010300001d0301031107170311030216020640031016000a03b5011201fc01098db188ce8106000c01f6010384bb82efab06000701f001e989e88fcd05000601ea0169f8e9c1a305000501e50131b8b19ebb05001401e00106d09edcc906a8e8d2f50a000a01d601028dcdc6a705000501d10101a9d2f8f501a1e1ddb17d84dd997996d6af73c5e7a34fc8e9ed4d8eb6fb1e003901b7012f01001b01b7012c9f011691023fddd7bca2870a8b25fd0986159f9d948bad0cdfc4d8ed9b05e5cde2c8f5049fec9dcf8901f799f698a70194a993dbb14dd8cdafef23a8a395e11598958d8707888784ad06eba18caf02a3e0aee5029adfc9c301af86cfa373c5e7a33aacefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55e80c31eab8b1cf6cf1299ed0c81ed0688cf02e18101d3e769e532b71ced210a8b09cf09a90983038101e701a5694d372321150f0b0705030113168f010301bb001f0101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_19Block45 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1223,1,false⟩],1225,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1229,1,false⟩],1231,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1251,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1219,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1193component_19Block21 (.cons rankEight1155Head1193component_19Block15 (.cons rankEight1155Head1193component_19Block9 (.cons rankEight1155Head1193component_19Block44 (.cons rankEight1155Head1193component_19Block43 (.nil))))))))))
      19 1608 0x9d525c7098605b5e9f4f4e59902bbb0929de89701bd9cf1abbec13f89d0b994eb3d88bba9a4d914adbeb8b6f313dd87bdeea50c9ba5bbbac505c6cb9b83ab04898cbebe9701eceeb3d6b9018e8f85b3ef4ab8d288f121eb99d5bf14a6dc99d906e29eddf306c7bfffa50297c6a9bb700006089601a7ddb2bd6ffda0f537f4bbbf19b4f8910f9fe1d707dee5bf03d0daa7028e9bd75cf8bb5a899d1d88d51cf6cf11b8b307f6dd05e89102d29f01caf966c330a91bfb2709d509cf46001701d80136fd010104000801010701d70102cf81838681d101c980ced0b49743809a9ae6dd40ef8482febf15cfd6d6aa9514ed9dc9ebe90cfccdcdb2f305f2e98bf49d04a9c4c4bbd101fbcdd9a6df0196fbb5cab94ca1e1998323f8e897e914e6a692bb079894eb9506f7b7b0e9029eb1dec162000501ce0101abead2a74e8dc8a939a3c68d1a84c2e30fcfc1d5088da6c703dc89c5029af39f5f9bc15ea6b527003801d301e301000604dc0132c9020004001201d30108ecfbc9909106000c01cd0102f9d3eddadb06000701c701e2cbf5839d05000601c10166ffccbbd305000501bc013088ac9beb05006001b7012601001b01b70132c80119b3023dfae0fff0f709e125d9098614d3cafffafd0cb293b396cb05d0fd97a1c50490dbe6b29901f0a9dd8b9701909984d3c14bc3fcabdf22aac493f114ccdc8bf706eef483fd06d2f4d09f029bd1c5b50291c6948901aa97a9d34dadc1bd38dd8df119e4c0bf0fbca6d907e8b3e303d7c0890290eb9b5ea6b55af9891dace11d88d511ce870880c905efad02d5c301ccf566c330e51bfb2109e1019e001901d2011901000505a9010701d70102d4b2b5c594c901cc9ea08ff2df448a8adad0f541f4c2afeac715fc968ff8ed159892b8ada10d97a6effbdb05fefab2f2b504b2b7cffec901ffd3bbd0e70199b28a96f150acc2a4af24c2e3f9a115f4ef95c707a6fab1ed0785d9caa102a2ff8ab962000501d80101aecc9fef748df2b13a99b5a51aba8ccb0fefd4ad0895cdcd03e3dd9d029d959560dfb95f878727001b02a0012601001c02a001e101000605a90130c9020004001202a00108f684d487fb06000c029a0102fcd6f1ada9060007029401e4b490e7ff050006028e0167e993a3d105000502890130b9cda1d905001402840106bb9bbde905000505a9010a01fa010505a9010501f50101a5b8d99505000505a9017ac48c8376969b8f748df2b14dfce4df4b99e2db49f1c8e539979f9b3792f3873697c6b928ec848127b2898526d9fbbb19fef6f51988cbc918d0c2f718c0e8e740003101b7013801001b01b70130c80118a5023ebaa0ccb7dd09eb25e3098614e8e099bd9f0cbeecf5d7f905d6e086f9b70494f9d1f2d301f2a082a8bd0191ace7e58b4c91b0a2d522cddbe19b14e1eaa0dd06f5f8e09f06d9dcd495029df49c870293debfa301abc5ddd14dfce4df39979f9b19fef6f50fcc949307f0b58103dba3a3029382e95f87875bd6a31dcaeb1d88d511e08d0888e305f5af02d8a101cec766c331971bfb2109eb019e001901d20118a40104000006000701d70102de9997a9a39901d28f8dff958f468584d5878543e7bd95a5f716cd94b1e1fd15e69ffd8af10dc7f2d187cb2c000601b70104c2d0f0ad99028781eda097019de7c1c6c152d4d998df25c9b496f116c5d2c0f707c1f0eafd079fd5b7f102abafdf8930000501d80101b3cfec9f77eebcb93beff9b51b9bcebb10aa95bd15000501ec01f1d4ad02a19f8363c48960b5810d001b01ec012601001c01ec01c90101000000002db502000b001201ec010986aece92ed06000c01e60103828fc4dbcf06000701e001e7d68fd0c905000601da0169a792dee705000501d5013192a2ac9f05001401d00106c785a78f06ace1a0d70a000a01c601028ef5e09d05000501c10101a7e7bb8301a2c6d3ab0a003d01b7012b01001b01b7012db40116dd023facc6a383fb09fd25f50986158eece181a90cd5daedb3ff05e1928397d1049cc8f9e6d501f5dbabdd9b0193b6e784dd4d9cdac5c3238d869fcd1587ea92fb0782ce86a906e5fea88302a1ffb8810297d78d8501adffd4e7748df2b139fff1cd1aaebfa30fe8d99508a4c78b03e2898502a19f8360b5815cfe851e80fd1d88d51280cb0c81ed06809902dd9701d1c16aa731f11bfb2109fd09d509a90983038101e701a5694d372321150f0b070503011316da010401bb00230101000100
      (by decide) ⟨609, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1193component_19_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1223,1,false⟩],1225,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1229,1,false⟩],1231,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1251,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1219,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1193component_19Block45 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1223,1,false)] 1225 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1229,1,false)] 1231 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1251 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1219 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1193component_19_closed hcut01 hcut02 hcut03 hcut04)
