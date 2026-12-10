import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R2_H3_R1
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
  private theorem rankEight1155Head1249component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2294 0x10b102000e892af9098613d6b3e9a0ab08f8ddafebe506c7bbf8b5b902fdc9e5a3f701e4f989c8e177f6a3bebf36c1b3859120dab89cd70af3bdb49d0a8abaa9b709d6f0a2bb03ae93b8bd039cfae0e901b8acf3d175a89b8559000901d801e1969303000e01d80181bd6396f52aa98908000701d801c5b102001101d8018901001a01d801b001020000050402153501181d0c1207070c000000120d04132c221204021811080c22000a13ec010e932b83098613e4b1d8e3e908ff8af9e7c706cc90c8a1a302ffd8fdf7ed01e69be594db78cbc1978536e891feeb20f1d7cc8d0afb9d99af0a91cfbcad09dde0e19903b0c5948f039fa0a0b301b9aff6ab75fbcba75500090edb01ed8ae103000d01b6018fe78f6396f52ac7931ec99512abf30bcdcb068ed115000501b601b901000801b6019301001a01b601a301000a02e2019f2b8f098613f595c581cd0986db9fafa306d1dcc1d5ef03829eb58fe101e7df86a38779b1e4e7d93796d0ddd7218dca85810b84c3acab0a9a9c86a109e681acbd03b3b4828b03a280b9bf01bacd939776dfd2833bdbbf895800050da501fbb0a503000d01ac0190e18b6396f52aeb9f1ec99512adfb0bd7b7068fa902e3df01d5d11b000601ac01210e9f03001a01ac019301000602dc01a72b970986098be68ddf8b06d5b9e7f8f70383f7af9fd901e8e19caccf79f5fcc89137b5cff29f21a096aaf90b8adce3d30a9ff9e29909ebc1ded503b5a8cbb303a3eb9fc701bbb5fbdf77a2abeb3bfd84c15200060d9901f3fd02000d01b00191b2b36396f52b83a71ec99512b8a30bddff0692e102e3df01d6c91b000801b001a701001901b001108902000806d701000eb72ba709860995fbeabedb06dcf4b4bf870387a9a3bfc901eae5c8bfdf7afeac898137f3ce9baf21c5aef6e90b978fd2a30aabb59a8909f6c2c38503b991de8303a7c0ebd701bd87ccef78a7dfbb3cc08f5300060be90197fbad03000d01ac0192d5836396f52bb3b71ec99512ccf30beb8f069914000502db01d8b902000801ac01b701001a01ac01f5010006048101c52bb50986099eeeebd2b106e3b7d7bcb5038aa4f99bbb01ecc9af90bd7bf5d5d1e338a9ecdfad21e5f4b99b0ba1fc93890ab5b99afb0a80939aef03bcbddea903aadbdea501bebf83ed799cbcd13cfae8f352000501af01a8d1e703000d01af0193e3a96396f52bddc51ec99512def90bf6cd069fd315000501af018b01000801af01c501001a01af01e50100050bdd01df02000ecb2bbb098609a2d6feb69f06e69dd496db038bc7d4e7b501edaaffd7d37ca8e7ba8d38c18c8ee321f3edd5d50ba6cf9cc70ab9dfbff50a84a3c0c103bdf595a703ac8beaeb01bf8dd2a379cebfff3d93fcfd56000501a601afe4c903000e01a601a0a76396f52befcb1ec99512e6d70bfbc311000701a601dae502000601a601200ecb03001a01a601de01000605a201cf2bbf098606e88ca7a89f038cb491efb101edec8adcb77ccaf3aaa938d0cbd98721fd93e8d10ba9dbf89b0abcceadf10a8783d9cd03beefb9fb03ad819def01bfc286c779efecf33da4dfd94c000501a601b4c6b503000e01a601c8fb6396f52bfbcf1ec99512ebeb0bfee711000801a601a101000801a601cf01001a01a601d901000605a201d12bc1098606e983d0f181038ceab0b3af01ee8cd09ee97cdbf9a2b738d8abbe992281e6f28f0baba2a6850abe85e4ef0a88b3e69303bfaccca503adbbf7b101bfdca0d97a80c3ad3dad91874c000501ad01b6f7ab03000d01ad0194dda56396f52c81d11ec99512eeb50c80b912000801ad01bf01000801ad01d101001a01ad01d701010000010700810fd302000ed52bc5098606eaf2a482c5038dd6edbbab01eecddba3cd7cfe8592d338e7eb88bd228b8d858b0baeaf81d90ac0f4d2eb0a8b93ff9f03c0a6f0f903aeb1aab501c090d4fd7aa1f0a13dbdf3e35a000501a901bbd99703000e01a90185f96396f52c8dd51ec99512f3c90c83dd11000701a901dbfb02000801a901d501001a01a901d2010200000fd102000ed72bc7098606ebe9cdcba7038e8d8bffa901eeeea0e5ff7d8f8b8ae138efcaedcf228fe08ec90baff5afc30ac2ac89e90a8cc48be503c0e483a303aeec83f701c0aaef8f7ab2c6db3dc6a59156000501a601be8a8d03000e01a6019aa36396f52c93d71ec99512f6930c85af11000701a601dc9902000801a601d701001a01a601d001000506a4010ee12bd1098606f0be9db79103909ca4d39f01f090fcb1f97de4a8e3a73996a9e7a922a6ffbdff0bb7d594d50ac9c19cdf0a93b4cac303c395def503b191c3c101c1adf1e97b85f6fd3df09bf74d000502c601c9fedb03000d01a60195fff56396f52cb1e11ec9951383850c8dc912000701a601ddaf02000801a601e101001a01a601c501000601a601ed2bdd098606f68a96ebdd0392e1dbeb9301f1d49dc0a57ecaccb3fb39c4e8c69522c2f1f6f30bc0fba7d10ad28de6d330000601a001c684ccf104000601a001c2cb8ed576f0bc9508000801a00110fde48304000d01a00196f9f16396f52cd5ed1ec9951392c10c97b512000701a001dee302000601a0011f0eed03001a01a001b701000601a001f32be30986039484b7b78d01f2b5ee87bb7efdde9ca539dc87f5cb22d0eb93ad0bc5ceb18f0ad6b48bcd2a000601a001c7bc83ef04000701a00199dd8b77a0bfcb07000901a00184d29d03000e01a001b6ef6396f52ce7f31ec995139a9f0c9cab11000701a001dfbd02000801a001f301001a01a001b101010000000ef92be909860395a793838701f397beced17fb0f084cf39f3a7a58122dee4afe70bcaa1bacd0adadab0c7310006019801c8f3baed040006019801c3e8abc177d0c3810800090198018bc0b703000d01980197f3ed6396f52cf9f91ec99513a1fd0ca1a1120007019801e0970200060198011e0ef903001a019801ab010100000f9902000f8b2bfb09860180caa5bdcd3ab985b3a32388d085950bd89ad7870ae7cd9fb506fef7e1df03cd99dfe702aaa7f5f501c5d496e378e0cda33bd4e4b11b8fa1ff11a08b8508c2fc8703eff2c902a9c4df0199aae76396f52db08b1ec99513b9970cb083068ed102e3df01e2a56fe732e91ebf1c0f8b0a9509e10983038101e701a5694d372321150f0b07050301130f980102019b003d0101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block0 (.nil))
      31 2253 0x11d902000d9d2a8d09861ee9d282ccc112bfb19b94a708b48adde6a9069590b3dc8d02e6d8f4cce301d79bdfc7d570dde2e8cb339efeafc51edfb29cc30a9fe689c109bd8990a3098ccafcf70394addae1038498fefd01e8f5b2cb6ea3dec95f000501b501a3879d03001201b501b7e15886a327e49d17efab0b000701b501b4bd02000b01b5019d01001a01b501d80100060ac601a12a9109861ef2fba2a49512c4fd94c8f308b6d094fe9d0696ff86edd102e7c5b1d4df01d7dceaccb970ffeed8e733aebdf9e91ee8d8afbf0aa2f2e59509bff7fe9f098fab96830395a7ffb503858eb28101e9bbeae76ec58bbd5a000501b801ad8fa103001201b801e0b55886a327f0a117f6c70b000701b801b5c102000b01b801a101001a01b801d101000507dc01cf02000da32a9309861ef7cff28fff12c7e391a39908b7f2f0ca970697f6b0b6b302e7fbd098dd01d7fdb08eeb7190f4d0f533b69ddefb1eedabb8fd0aa4b992ff09c1afb59d0990dba2c90395e591df0385c98bc301e9df86f56ed5e1f75e000501d001b293a303001101d00186f4df5886a327f6a317fa950cca85068ed103b68315000b06a401a301001a01d301ce010200001e01051818180f0501031715130404021016000703a00111bd02000dad2a9d09861f8ef781ab9112d5e180e6d708bea0bac5f9069ccb80a29d02ea8ae8ecd301d9a08bdae571e692a9bb33dcfcd8d51f84cae8b30aac98f89109c8c4c8930997cbe1a7039896edb10387eecb8d01eb8f93bb6fa992993bd4e4b121cba7ad67001101bb0187dab16396f52894ad09000601bb010af9f503001101bb01ad01001a01bb01bc0102000011a902000db92aa909861faaf2e0b28d12e6c4ed84bb08c5f0e08dd506a296f9d6e902ecd0a084c701dae3ace99172ccb5fa8f348bbbb7c11fa0bda1a70ab5bf8b8d09d1919287099fecaccb039b85dbad038acee4995b000601e4018d98f503001a01e401d4ad6396f528b8b908000701e40183e102001101e401b901001a01e401a80102000016080303181818080e1a0b0d02150101100000000e301206110106161f0703040526000d0d8601bb2aab09861fafc7b09df712e9aae9dee108c793bbd9cf06a38ea39fcb02ed86bec8c501db83f2abc372ddbbf29d34939b9cd31fa590aae50ab785b8f709d2c8c98509a19cb991039bc2edd7038b89bddb51000601b2019defaf03001901b20188e8d76396f528bebb09000701b20185b302000f01b201220dbb03001a01b201a5010006049901c52ab5098612f7a8d9a29f08cdc185d5b106a7e2f38bb502ef95d79cbb01dca6cdf7bd73b2d9cae334b9fa96ad1fbcafda9b0abee59e8909d9dddbfb09a88cf7ef039df4c9a9038daefda54b000501b50170f19fd104001901b50189cea96396f528dcc509000701b5018dcd02001101b501c501001a01b5019501010000118902000dcd2abd09861382c0cc8bb708d2cbf4859906abc099aebd02f0eed1acb301dda8e4818573f6f1ab9b34d8f9aaf51fcefc80930ac4fed5b109dfbbb7f309adcdaa87039fe992d1038f99e3ad55000601b201b3f9b903001a01b2019fd16396f528f4cd08000701b201949502001101b201cd01001901b201118802000605d201d32ac30986138af2c29aa908d6b486e98706aea69688e302f291acf8ad01de8ab4c89b74aa8393c534f098daab1fdcf59ccd0ac9d1deef09e3e1dced09b1ddcfd903a1a0c9cf0390c9eff301b2fead9371e5fce73bd4e4b158000501b201a2e19903000d01b2018adccf6396f52986d309000701b201998b02001101b201d301001a01b201ff01000508e7010dd92ac909861393a4b8a99b08da9c99ccf506b18c92e38902f3b488c4a701deec858fb174dd94fbef3587b889e11feaeeb9870acea4e8ad09e88881e709b5edf5ab03a2d880cd0391f9fcb901b3b880a1729880953be8808b59000501b501a8808303000e01b50199cd6396f52998d908000701b5019e8102001101b501d901001a01b501f501000504a001ed02000ddf2acf0986139bd6aeb88d08de84acb0e306b3f28fbdaf02f4d6e490a101dfcdd5d6c77590a6e499359ed7b9971ff8e7d5c10ad2f7f1eb09ecaea6e109b9fe9afd03a48fb7cb0393aa88ff01b486ced772ca83c33c829a9d5c000501b901af92e503000d01b9018bd6cb6396f529aadf09000701b901a2f702001101b901df01001a01b901ec010200000107008110d302000df12ae1098613b4ec90e4e308e9bce4dcad06bca485cca102f8bef6f48f01e1f2c7ac8976a9dc9d9735e4b5c7b920a2d3aaef0ae0f18ea509f9a195cf09c6af8bf303a8b5dcc50397baaed101b5f2b9f973e08dcd3cd0e8d366000501b201c4cb8b03000e01b2018dc56396f529e0f108000701b201b1d902001101b201f101001a01b201d201020000000df72ae7098613bd9e86f3d508eda4f7c09b06bf8a82a6c702f9e1d2c08901e2d497f39f76dcee85c135fbd4f6ef20b0ccc7a90ae5c497e309fdc7bac909cabfb1c503a9ed93c30398eabb9701b6c188af749290fb3ceb82e55f000501b501cbdded03000e01b501cac36396f529f2f708000701b501b6cf02001101b501f701001a01b501c90101000010c502000dfb2aeb098613c2ea80a8a108efeaaed88f06c0f8d5b88b02face8fc88501e395a2f88376fef9f5dd368b94c19320b9f2daa50ae8d0f3b70a80b6a8c509cd9fcad103aae7b8970399dfee9b01b6f5bcd374b3bdef3cfcbef162000501e001d0bfd903000d01e0018df3976396f529fefb09000701e001b9f302001101e001fb01001a01e001c40102000007010c0104050e1707060c1e300c03040501120000001a0a180f081c12021915080c07010e2a000a01b9010dfd2aed098613c5cffd82c708f18d8aa48906c1efff80ed02fb84ae8c8301e3b5e8bab5778fffedeb3692f4a6a520bec5e3e30aea97a1a10a81eddfc309cecfd79703aba4cac1039a9ac7dd01b78fd6e574c494a93d859cf71b8fa1ff10d2f0cf08c2fc8703eff2c902a9c4df018e87c16396f52a84fd1ec99512abf30bbbc5068ed102e3df01d5b96fe732e91ebf210dfd0a9509e10983038101e701a5694d372321150f0b070503011310c1010101af00350101000100
      (by decide) ⟨846, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block1 (.nil))
      34 2603 0xca3299309861ccda7fc9aff1194e4e4909907e6c58acd9705dca1cc85b302ccecae99dd01c7dacef5eb68cdf8c9f52fc6ab95fb1cc3e6d9fd09c1a29dff08e5d3f69d08b8d4ffc902f79bfcdf02e89caac301e190e4b958000901ba018e96fd03000901ba01efdedb02a9c4df7cdfdf6edfe924f5a31ec99516939516000814bd01c901000601ba01af1ebf220ca306001a01ba01df0100050ffc01cb02000cab299b09861cdffabbcaa7119ffcd6f9b107ebcff8fcff05dffef2a8bb02cec5a8a9d501c8dce4ffb3699290aaad2fe5aaaac31cd6b2fff509c7bbd5a708ebb1d29508be95b1e102f990c68702ea8790cb01e2a3c3d15a000901ba01a4b4f503000901ba01f2f5a303000501ba01b1876fa881258dab1ec99516a1cd0e000701ba01afe102000601ba01d71ebf220cab06001a01ba01ca01000501ba01c102000caf299f09861ce9a3dba1fb11a5c8d0adfd07ee95b094f305e1edc5b9ff02cfb1e5b1d101c99df0849769b49c9ac92ff4e9f4e71cdfd992f109cac8b0fb08eea0c09108c0f5caed02fa8aeadb02eafcc3cf01e2ecf39d5a000901ba01afc3f103000901ba01f4c0c702a9c4df7dd9db6fcc8d2599af1ec99516a8e916000701ba01b001000607a2013deb1ebf220caf07001a01ba01c001020000139f02000cbd29ad09861d89f48a94e111b992b9a68707f788b1a8c905e8b0e8b7ad02d2adbb8dc301cb81d6d4f56aabc5e3ab30ab88b8e51d809ed5a309d5b4f1e108f8a4c18308cac6a2d702fdb6eb8102ee97b69d01e4edd9e760000901b701d6b8a303000901b701fa888502a9c4df7ee88170cab725c3bd1ec99516c28b16000701b701b4d702000601b701b11ebf220cbd06001a01b7019e01000604b001c129b109861d939da9ecb511bedeb2dad307f9cde8c0bd05ea9fbbc8f102d399f895bf01cbc2e1d9d96acdd1d3c730bac883891d89c4e89f09d8c1cdb508fb93aeff08cda6bbe302feb18fd502ef8ce9a101e5b789b356000901bb01e1c79f03000901bb01fbd3a903000501bb0190d570eec325cfc11ec99516c9a70e000701bb01b5e302000601bb01c51ebf220cc106001a01bb019501010300070f82010cc729b709861da19b99aff311c790a8e9c507fdb5fba4ab05ed85b8a39702d4bcd3e1b901cca4b2a0ef6b80e3bbf130d1e7b2bf1d97be84d909dd94d6f308ffb9d3f908d1b6e1b502ffe8c6d302f0bcf5e701e6a590e557000908db01f29dd903000a01be01849f02000501be01cdd371a4d525e1c71ec99516d4910e000801be01b501000601be01e31ebf220cc706001a01be018701010300060dc701138302000cc929b909861da5efe99bdd11c9f6a5c3eb07fed8d6f0a505edfce1ebf902d4f2f2a5b701ccc4f7e3a16b91e9b3ff30d9c797d11d9c918e9709dedb84dd0980f18af708d2e6edfb0380a5d8fd02f0f7cfa901e6c9e8cb5b000901b701c5879b03000801b70104fee9f102a9c4df7fe1fd71b6db25e7c91ec99516d7df17000701b801b7fb02000501b8013eed1ebf220cc907001901b801138202000602f301cd29bd09861daf9988f3b111cfc29ef8b708819e8e889905efebb4fdbd02d5dfafadb301cd8682e8856bb3f5a49b30e986e1f51da5b7a19309e1e7e0b10983dff8f308d5c7878703819ffdd102f1ed82ad01e793989756000901bb01cfdda703000901bb0180b59503000601bb018ad171dae725f3cd1ec99516defb0e000701bb019fed02000b01bb01cd01001a01bb01f901000502f301ed02000cd329c309861dbd96f8b6ef11d7f49587a9088586a0ec8705f2d1b1d7e302d7828af9ad01cde7d3af9b6be7878cc53180a691ab1db3b0bdcd09e6bae9ef0988869ded08d9d7acd90382d7b4cf02f39d8ef301e8819fc95a000901b801dfdeb903000901b80182e68b03000601b801c7cf7290f92685d31ec99516e9e50e000801b801b301000b01b801d301001a01b801ec01000602f301d529c509861dc1ebc8a2d911dada91e1cf0886a8fcb88105f3c8dba0c502d7b8a9bdab01ce8898f1cd6bf88d84d3318885f6bd1db883c78b09e88197d90989bdd4eb08db87b99f038394c6f902f3d7e8b501e8a5f7af56000901bb01e589bf03000901bb0183cbdd03000501bb0180dbf972a2ff268bd51ec99516edb30f000701bb01a1f502000b01bb01d501001a01bb01e70101000012db02000cdb29cb09861dcfe9b7e69711e38c87f0c1088a918f9bef05f6aed7faeb02d8db8589a501cee9e9b8e36cab9eecfd319fa5a5f31dc5fce3c509ecd4a197098de3f9e508df97def10384cbfdf702f587f4fb01e993fee160000801b80121f58ad104000901b80185fcd303000601b80198f772d991269ddb1ec99516f89d0e000701b801a3bb02000b01b801db01001a01b801da01000504c4010ce529d509861de790c781a911f189f7b3ff0890bed997d105fb83a7e6d502daea9ddd9b01d08cc584dd6d80bcc5c331c6849fcd1ddd9c92fb09f4b486a90994f98cdb08e6889dcf0386fdd9c902f7adb4c501eacbb5df57000901d1018fe1ef03000901d10189f8ed03000501d10181fec973b3af26bbe51ec995178aa30f000701d101a68502000b01d101e501001a01d101c50101000013020430191205010625110704020e14000704d501129d02000cf929e909861e95dee5b7cd128d85d6bafb089d99ed8f950684acc7bea902df88cf858701d2d1fc9cd16eaaf7f6cf3293c293811e8bdaf1e70a83f3d0cd09a3a3b2c708f3e99b8b038be190ed02fbf8b3d901edbaa3db5b000901bb01c590ab03000901bb0191f1a103000501bb0183c9ed74e7eb26f7f91ec99517aeaf0f000701bb01ab9902000b01bb01f901001a01bb019c01020000129102000cff29ef09861ea3dcd4fb8b1295b7ccc9ed08a181fff383068792c498cf02e0abaad18101d3b3cce3e76ede89def932aae1c2b71e99d48ea10a88c6da8b09a7c9d7c108f7f9c0dd038d98c7eb02fda8c09f01eea8ab8d7fecc4e93bd4e4b122d591bd6c000801b8010594a29704000601b80186eb759dfd2789ff1ec99517b9990e000701b501acdf02000901b501220cff03001a01b5019001020000000d8329f309861ead85f4d2df129b83c5feb908a3c7b78af706898197aa9302e197e7d8fd01d3f4d7e8cb6f8095cf9532baa18cdb1ea2faa19d0a8bd3b5df09aab8c5bd08fad9d9e9038e92ecbf02fe9df3a301e5abc5956ccafad761000501e501e1d38303001201e501afbf5886a327968317c0b50b000701e501ade302000b01e5018301001a01e5018901010000300e1002601d1f1a11060a0000000b0a0305010313023012061815031203010101011428000701c001010700810000000d8529f509861eb1dac4bec9129de9c2d8df08a4ea92d6f10689f8c0f2f502e1ce869cfb01d4959daafd6f919bc7a332c280f1ed1ea7cdaadb0a8d99e3c909abeffcbb08fc89e6af038ecffee902fed8cce501e5cee1a36cdbd1913bd4e4b120e6d78510a2e19908c2fc8703eff2c902a9c4df0184c3e95886a3279c8517c4830cca85068ed103aea501d5b96fe732e91ebf210d850a9509e10983038101e701a5694d372321150f0b07050301131285010101b9003d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block2 (.nil))
      29 2311 0x1070081000bcb28bb09861b809cc392c71099ddf58b910bc99ec1acc307aecdccbf9f05b39fa783db03eddfc0b9c102ba99eeeab501bcc2dc8cd362dff3a58d2cf1b4b3e31af79fb8d508fd8abdc708a6cd82f507fc90d7c102e299d6a702d485c7eb01d4c2cdb160cce8ff6c000501c30199cdd503000901c301cce6c302a9c4df75e1a768c5e122eccb1ec99514f4ad16000701c30195c102000501c30139f71ebf240bcb07001a01c301e901000609d301cf28bf09861b89c5e2ea9b109fa9eebfdd0bcd9df3bfe707b19383d79305b58dfa959f03ef89fbeacd02bb86abf2b101bd83e791b76381ff95a92d80f3fe871b80c5cbd1098097999b08a9bbf0f107fef0f0cd02e393fafb02d4fafaef01d58bfcfd60ee95f366000501c601a4dcd103000901c601ceb1e703000501c60189fb68e9ed22f8cf1ec99514fbc90e000701c60196cd02000601c6018b1ebf240bcf06001a01c601db0101000015d502000bd128c109861b8e9ab2d68510a28feb9a830bcf9dccc9b907b2b5dfa38d05b685a3de8103efdf99c39302bbbccab6af01bda4acd3e96393858db72d88d3e3991b8598d58f0981ddc78508aaf3a7ef0880a0fd9302e3d18da502d5b5d4b101d5b0d4e360feecad70000501c601aaa48f03000901c601cf97b903000501c6019ea568fbf322fed11ec99514ff970e000701c601979302000601c601951ebf240bd106001a01c601d40102000015c702000bd528c509861b97c3d2add910a7dbe4cecf0bd39cfedcdd07b4fb96bb8105b7f3f6efc503f189d4f49f02bca987beab01bde5b7d8cd63b590fdd32d9893adbd1b8ebee88b0984eaa2d908ade295eb088381969f02e4cbb1f902d6ab87b501d5fa84af61a099a170000501ca01b5b38b03000901ca01d0e2dd02a9c4df76c6f9699fff238ad51ec9951586b316000701ca01989f02000601ca01a91ebf240bd506001a01ca01c6010200000107008115b302000bdb28cb09861ba5c1c1f19710b08ddaddc10bd99c89f9d307b8e3a99eef05bad9f3c9eb03f389adfdf102bdcbe38aa501bec7889fe363e8a2e5fd2dafb2dcf31b9cb884c50989bdac9708b288bae5088791bbf102e682e8f702d7db93fb01d6e88be161d29ccf74000501e501c689c503000901e501d393d303000501e50183f769d691239cdb1ec99515919d0e000701e50199f102000501e5013ac71ebf240bdb07001a01e501b2010200001828041e0b0a0335080703020c0000006e040b101b181404150328010722000d01d501e728d709861bc1bda0f89310c0f1c6fba50be59aa0b3bf07c0b3cee6cb05c0a5ecfeb702c0919aa29901c08aa9ae8f64cec6b6d12dddf1bbdf1bb8aabdb90992e3bf9308bad584d9088fb2879502e8f1d6f302dabbad8701d8c49ac562b6a3ab3bd4e4b120e7b6b968000901d501d7f5bf02a9c4df77fdf36ac2b523c0e71ec99515a6f116000701d5019d9502000601d501831ebf230be706001901d501158b010100000101320d0c0f04150701051318010e15000a0988010bf328e309861bddb8ffff8f10d1d5b399890bf198b6edab07c883f4aea705c5f1e6b38302c2d6d1ba8d01c1cdcabcbb65b4ea87a52e8cb09acb1bd49cf6ad099c89d28f08c3a1cecd0897d2d2b902ebe0c4ef02dd9bc69301daa0a9a9639aaa8761000501bd0188e3ad03000901bd01dcd7ab02a9c4df78f7ef6baed923e4f31ec99515bcc516000701bd01a0b902000601bd01bf1ebf230bf306001a01bd01e501000501bd010bfb28eb09861bf08bbfaeb710dceda682a10bf9979b93f307cd8ee2de8f05c9cf8cd68b02c4afcbca8501c2cfe0c68365f981e7dd2eabafaf931be6e99ca509a2a389b708c8ffaac5089d9384d102edd58e9702df86ac9b01dbb388c163dd83ef61000501bd019f81a503000901bd01dfedf302a9c4df79c9976bf6f123fcfb1ec99515cafd16000701bd01a2d102000501bd013be71ebf230bfb07001a01bd01cd01000507cb010c8728f709861c8c879eb5b310edd192a0850c8595b1cddf07d4df88a5eb05cf9b868ad702c6f582e1f901c49381d4af66dfa5b8b12ed9ee8dff1c82dbd59909abc99cb308d1cbf4b908a5b3cff502f0c3fc9302e1e6c5a701dd8f97a564c18acb61000501c001c0ae9903000901c001e4cfdf02a9c4df7ac3936ce39524a1871ec99515e0d116000701c001a5f502000601c001a31ebf230c8706001a01c001ab01010000149b02000c8d28fd09861c9a858df8f110f68388aef70c8b94bcead507d8c79b89d905d28182e4fd02c897deadf301c4f4d29bc56792b7a0db2ef18dbdb51c90d4f1d309b09ca5f108d5f299b308a9c3f5c702f1fbb39102e396d1ed01ddfd9ed766000901bd01d184d303000901bd01e780d503000501bd0180916d99a724b38d1ec99515ebbb0e000701bd01a7c702000601bd01c11ebf230c8d06001a01bd019a01020000000c91298109861ca3aeadd0c510fbcf81e3c30c8f93eefdf907db8cd2a1cd05d3efd5f6c102c9849bb5ef01c5b5dda0a967b4c390f72f80cd87d91c99fb84cf09b3a981c508d8e187af08aca48ed302f2f5d7e502e48c84f101dec6cea363000901c001dc93cf03000901c001e8cbf903000501c001a8e56dbdb324bf911ec99515f2d70e000701c001a8d302000601c001d51ebf230c9106001901c001148f0101000013ff02000c97298709861cb1ac9d9483118480f7f2b50c9592fa9aef07def4e585bb05d6d5d2d0e702caa6f781e901c697ade7bf67e7d4f9a12f97ecb78f1ca7f4a18909b7fc8b8308dd87aca908b0b4b4a502f4ad8ee302e5bc91b701dfb4d5d567000801d10121ecea8904000901d101eafcef02a9c4df7be5e36df3c524d1971ec99515fdc116000701d101aaa502000501d1013cf31ebf230c9707001a01d101fe01020000021106061414170249030a10000a01c4010c9f298f09861cc3fedcc3ab118f98eadbcd0c9d91dec1b707e3ffd3b5a305dab2f8f3ef02cbfff191e101c799c3f18768abecd9d92fb6ebcbd71cbac0c78109be95c2ab08e2e588a108b5f4e6bd02f6a1d88b02e7a6f7bf01e0c7b4ed7fecc4e93bd4e4b12283888110a2e19908c2fc8704ee93b702a9c4df7cb78b6ebbdd24e99f1ec995168bf90cca85068ed103acbd01d5b96fe73d9b1ebf230c9f0a9509e10983038101e701a5694d372321150f0b070503011313e9010101ba00310101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block3 (.nil))
      23 2399 0x14031f13042c052802140a010c0d00090f900117c9020004000601de0119fddb87c7af0fcbb6d1aae90b91a7839ecb078b81c7f0c70599929b8ea303db8d818a9924000601ba01029d87e7868f06000601b4010181c9aeebc106000501ae013cbbeb98c905001901a9010508f4014c01a401280b9303001a02fc01c8010be7024df99196d68d0b932883098602aeab97faed01b5b3c1c9db5f82cd82852b98baa3eb19f589af8d08d1d8baaf07febcffad07d5cdf89902d4e9d58f02c799fdb301ccbfb3894a000501d8019591831efdfc8d12cbcabb09acd0b104b6c8cb02c6ad9971a88f6ce4b321c4931ec995148fa526000801d8019901000601d801df1ebf1e0b9306001a02fc01e40104000001070081000a000601d9011a82afd7b3990fce9cce858f0b93a6dca89d078ca4a3bcc1059a89c4d78503dbe29ee2df24000601b501029dbaf8eeb906000601af010181e0ce9af706000501a9013cc6d7d9af05006501a401270b9503001a02f801bf010be7024e878f8699cb0b952885098602aee1b6beeb01b5d4878c8d5f93d2fa932ba09a88fd19f9dcb8cb08d39ee89907fff4b6ab07d6fe84df02d5a6e7b902c7d4d6f501cce48aef4a000501d401a1aea51f83c3cb12cef5ad09aea78704b7ae9d02c6e7df71bcb96cf7f521ca951ec9951492f326000701d40186df02000601d401e91ebf1e0b9506001a02f801df010300000006000601d9011a8bd8f78aed0fd3e8c7b9db0b97a68ebbc1078ee9dad4b5059bf897e8c903dd8cda93eb24000601b501029ea19cbf8d06000601af0101828f8cf9e306000501a9013cdcb0dafb05006501a401270b9903001a039901ad010bdb024ea38ae5a0c70b992889098602afcdf3c6e701b6959290f15fb5deeaaf2bafd9d3a11a8382cbc708d6abc3ed0882e3a4a707d9de9deb02d6a18c8d02c8ca89f901cdadbabb4a000501f501b9e8e91f8ed2c712d5cb9109b1d4b304b8f9c102c7dceb71e58d6d9ef921d6991ec995149a8f26000701f50187eb02000501f50137fd1ebf1e0b9907001a039301d6010300001795020009000601f7011a99d6e6ceab0fdc9abdc8cd0b9da599d8b70792d1edb8a3059ede94c2ef03df8cb39dbd02b0f0cf92e1029fbad1f88b30000601c7010182d4eb888506000501c1013cfcf69dad05001901bc0105069c010a01b70105069c010501b20101c5fcc0d901b2fead930193a5f897018db4ae9b14003d019e012d01001b019e011794010bcb024ecd84b3eb810b9f288f098601b6f6e2d8875fe8f0d2d92bc6f982d71a90fbe88108dafecdab088789c9a107ddeec3bd02d7d8c38b02c9fa96bf01ce9bc1ed7fecc4e944dec0cf1f9fa98112dfcbe709b6d8b504bbaab702c98cbd72a28b6dd9bf21e89f1ec99514a4f970000701d70189bd02000601d7019b1ebf1d0b9f06001a02ef01ca0104000016f3020009000601d9011aaca9a5fdd30fe7b2b0b1e50ba5a3fdfeff0797dcdbe88b05a2bbbae5f703e1e1a9ffd502b2c9c9a2d902a1879999b301b7f8f8e1cf0183b1e8c5dd3c0005019d013da8a8a0c5050065019801270ba703001a039301f2010bbf024f84fbf1f8f90ba72897098660ad88b3912be5f8979f1aa3c88df908e19884d3088ce7a59907e3aef5d502d9cd8cb302cbe4fcc701cfaea1855ea0d4eb42000501fb01b5c6f903000901fb01bec0ff02a9c4df72f3b36680f52280a71ec99514b3b116000701fb018bd502000601fb01c31ebf1c0ba706001901fb010bb9010400006e0701021215060216033024020901011017000a029401e302000bab289b09861ab5d2c5d5a70fecfea9e6b10ba9a3b092a3079aa292ffff05a4aa8df7bb03e38be5b0e102b3b686aad502a1edbcea8701b8ba83e6b30183e0a7a4c960cf94a3ad3dbe81a2912bf5b7e1c31aaceea0f508e4a4e0a7088fd6939507e68f8ee1680006029401dac7b18702ccdaafcb090006029401cff7d0d15ec281df080005029401c0d5f503000a0294018ca30200050294019c8766a581228cab1ec99514bacd0e00070294018ce1020006029401d71ebf290bab06001a029401e2010bb302010204010102030c040d0353060402010b051009070116050400000703180809072d0318160e0405042e000a03dd0116db02000bad289d09861abaa795c1910fefe4a6c0d70baba3899bf5079bc4eecbf905a5a1b7c09d03e3e18389a702b3eca4eed302a2a0ced2b101b8dac9a8e50183f7c6d3ff60e09a9bbb3dc8ede2f72bfd97c6d51ab1c1aab308e5eb8e9108918dca9307e7bf9ba706fef7e1df02db84c3b102cd95898d02aaa7f5f501d09ca8b75ed2d8990186000501d201c69db303000901d201c0f1f503000501d201b0b166b7872292ad1ec99514be9b0e000701d2018da702000601d201e11ebf290bad06001a01d201da0102000016c302000bb328a309861ac8a58584cf0ff8969ccfc90bb1a294b8eb079fad81afe705a887b49ac303e5e0dc92f902b58f80bacd02a3ba848baf01b9bc99effb0184bda4e2a16193ac83e52c94b6f68b1abfbac6ed08eabe97cf0895b3ef8d07ebcfc0f902dcbbfaaf02cec595d301d18aafe95f84dbc77c000501f301d6f3ed03000901f301c3a2eb02a9c4df73edaf66ed9922a4b31ec99514c98516000701f3018ef902000501f30138ff1ebf260bb307001a01f301c2010200001123020f391107120607070505010e000000471001080c0a02031517011818190e26000a03c6010bbf28af09861ae4a0e48bcb1088fa88edad0bbda0aaf2d707a6fda6f7c305add3adcf8f03e9e08ea69d02b7d4b7d2c102a5eceefdab01baffbafea761f9cfd4b92cc2f5d4f71adbacffe108f3e4aacb089e80b98107f3f08c9d02dfaae8ab02d1a5aedf01d2e6becd5fe8e2a33bd4e4b11ff8a0e175000901f601c884d702a9c4df74e7ab67d9bd22c8bf1ec99514ded916000701f601929d02000601f601bb1ebf250bbf06001901f6011695010100001309130141020401151b021102040e15000518011a02021804140e0a1302030611250a0101011213000901cd0115f102000bc928b909861afbc7f3a6dd1096f7f8b0eb0bc79ee8a2f107adaaf0f3a505b2a7fdbaf903ed8aa2e0fb02b9e3d0a6b701bca296caa162ceedacff2ce9d4ced11af2ccaf9708fbc48fdd08a595cbf707fae0cafb02e1dcc3fd02d3caeea901d49df5cb60bc92c53bd4e4b12094869710a2e19908c2fc8704cc80f102a9c4df75ccfd68b3db22e6c91ec99514f0df0cca85068ed10394fb01d5b96fe739ed1ebf240bc90a9509e10983038101e701a5694d372321150f0b070503011315f0010201c400250101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block4 (.nil))
      25 3352 0x1000602ae0117e685d181d706000602a8010a99b9a2dc9306000c02a20103b3938bc9b1060006029c0102858bba92b706000602960176d6d4ce9905000502910137b0fce8e1050019028c010503e2010a0287010503e2010502820101b3e881bd05000603e20185e4baf30180b8818709000503e20191b18f51dde9b351ade5fd3eb7b58b3bf880bf3bd4e4b12ccc93d12ae880ad2aceeca31cb0bb851b9fa3911b8fa1ff1ae0f29719d8809b19c8f4951183bd8310acaed743002d01b6013b01001b01b6011d9d010ecf0247b290f385850a9b278b09860ea3d097818106beded0a3af04e19add80ab0294f4f08be501a692f6baa35783e8dbbd27c7c6efb317de90f68507f4dafcd707a8bf9ca507838887b102b89589b702abd882bb01bba69fa15591b18f3eb7b58b1cb0bb851183bd8308c880890486f69302aaf4b167e4b763d1bb1edb9b1ec99512b6dd08b09306929f02e5b101d6b76bab33871da3210a9b019d001a03cf01ce010300001cbf0200090006029b01188281b088d30600060295010aa5b7b995ff06000c028f0103b792bddcd50600060289010287bea584b306000602830177e290eadd05000501fe0137f287edc505001901f901050df7010a01f401050df7010501ef0101b5bbaa910500060df7018781d7df0181cef9c37fecc4e955f5b7eb52bdf09f51ade5fd3f80e4d73cbeb8db3bd4e4b125003501c701320aa703001a03e201be0104040c070a10060b020101011f010801010712054886849099f90aa7279709860eb4b4839ee506c6aef5eb8b04e6e6d6b4f70297baa7a3d901a7d697c8cf57ea8cac9127f685ce9f17fa83aef907fe818fd307b18be699078ba8d2d502bb83f7b302aeb89bc701bd82ae8555f5b7eb3f80e4d71cd1e7f91197beaf08d2888d048bd7ff02add3d568deb364c6c71effa71ec99512ccb108b9ff0699bb02e8d501d8b36bab33c31da3210aa701ad001a03d1019f010400000e060a16021813011c3202060306051400052c011a0701190f06180301180e22140102021000081801060701100502010101470f07012f03011011000c1db0010601d8011886d5fff4bd06000601d2010aa7b7929fd106000c01cc0103b7e7dbb59b06000601c6010287f1b6ecdd06000601c00177f9b09a9305000501bb0137fcf4aeab05006501b601270aa903001a03a101af010e9f02489481ffddb70aa9279909860eb799fff98b06c7d1d1b78504e7ddfffdd90297f0c5e7d701a7f6dd8b8157fb92a49f27fde5b3b117fed6b8b707ffc7bdbd07b2c39d97078cd8df9b02bbc189dd02aef2f58901bda785eb56868ea53f8d81f91cd7afb7119ae9a108d3dee3048cbdd102ae8e9b68f2dd64da891f85a91ec99512cfff08bbd1069ad502e99b01d8dd6bab33cd1da3210aa9019c001a03a1019701030000200202261f1604182903010301010e14000a1a8d010601d8011894d3efb7fb06000601d2010aadb69dbcc706000c01cc0103b9e7b4beed06000601c60102898aeca5db06000601c00178bf8ea8b505000501bb01389db9f0dd05006501b6012701001b01b6011c83010e890248bdfbcea7f10aaf279f09860ebfcbf687fd06cbb9e49af304eac3fcd7ff029993a1b3d101a8d8add29758aea48cc9289584e2e7188ccfd4f108849ac6fb07b6e9c2910790e984ed02bcf8c0db02b0a381cf01be958d9d56b891d33fb1d9df1ce885f111a4e9f708d8e2e5048eeec702afbded69afdb6594cf1f97af1ec99512dae908c0c7069ea302eaed01d9db6bab33eb1da3210aaf019d001901ec010e81010300001408021502010e0a0e221402270c14000813ea011aa1020004000601d80118e3f2bce1850eef91be87830acfb187e0b912000c01c60103c590ada09306000601c001028ff09b93a506000601ba017bcaa3cecb05000501b50139d5eebea305006501b0012701001b01b0011aa0010d9d024aabd7b6a38f0ad127c1098606e187f9a68d04fab0bfad8102a0ada8b7af01ad81cbbae95ad08986b72998e19a9918dbd3f68f089ec6d28507cf97e8ef07a89ada9302c587f8a502b888f3b101c384e1e357000503c60181cba11dc6c58f11ddc38908f5a49b049caeb902b7a1936c89a567e0b11ffdd11ec9951398970cca8506b2dd02f49301dfa56fe735951da3200ad13b00190296010d9001040000020202100a16021219010418180e0a011017000910cc0119fd020004000601fe0118f1f0aca4c30ef7c3b495f50ad5b092fdaf12000c01ec0103c79086a9e506000601e601029189d0cca306000601e0017c9081dced05000501db0139f6b480d505001901d601050caf010a01d101050caf010501cc0101bc88cce10500060caf018bf6cb8f0186aadbb37fecc4e95985d2db55be8bcf15003901b0012f0ad703001a038301fc010cff024ad5d184edc90ad727c7098606e4f08c89fb04fd96bc87a702a1d08483a901ade39c81ff5b839aeee129b080c9cf18e9cd92c908a399dbc307d3be8de907acaaffe502c6bfafa302b9b8fff701c3f2e99556000501d301a6a3871dd79bc911e7c3df08faa89d049edfaf02b8d0e56cc6a3689af7208fd71ec99513a3810cca8506b6ab02f5e501e0a36fe735b31ebf200ad73b001a038301fe0100050689010601d80118ffee9be8810efff5aaa4e70adbaf9e9aa512000c01c60103c98fdfb3b706000601c0010292a38685a106000601ba017cd5dfeb8f05000501b5013a96f9c38705006501b001270add03001a038601d9010cf9024affcad3b8830add27cd098606e8d89eede904fffcb8e1cd02a2f2dfcfa301aec4ecc9955bb6acd78b29c79ff98518f7c6af8308a7ece58107d7e4b2e307b0bba5b702c7f6e6a102bae98cbd01c4e0f0c756000501d601cafaed1de7f28311f1c4b508ffac9f04a190a502ba80b76d83a168d5bd20a1dd1ec99513adeb0cca8506b9f902f7b701e1a16fe735d11ebf200add3b001a038601ec0103000019ad020009000601d8011992c0db97a90f8b8d9d8dff0ae3ae82c0ed12000c01c60103cbe4d695cf06000601c0010293efcda6c906000601ba017db2dda8e705000501b5013ac2abc69f05006501b0012701001b01b00119ac010cdb024bb7c291c5fb0ae527d5098606ede38d9dd10583d9df84d502a4cbd9df9b01afc782d2dd5bfac4b7c329e69f8dcd198a92d4fb08ae869ca907ddc28edb07b5fbd7cf02c9ebafc902bcd3f2c501c5f3cfdf7fecc4e941fbeff51dfe8ffb11feeffd098686f704a4a6ed02bbeacf6dd4c969a3c520b9e51ec99513bca30cca8506bee102f9cf01e2c96fe735f91ebf200ae50197001a02fd01d60100050a92010601d80119bcbaa9e1e30fa4a2ffbad50af5aba497cf06f99bc5c99b18000601c00103d1e3e1b2c506000601ba010297bbedd1c306000601b4017f83f7d3cd05000501af013ba3fc8db505006501aa01270af703001a03e701cd010cab024cb5aefda5a90af727e70986058c8bd593c702a8b3ecc38901b1ebf4a89f5d93f9f0c12aabfd9bef19b3feaaa908bbffb8e307eab4fdc907c2acc8c502ce91d4c302c0e4989701c8bde5f55000050482019484eb1eb093a911bfd2e30b000502bd01abb9cf03000502bd018bc36396f520eff71ec99513dce108fbcf068ed102fec517000502bd0136d31ebf1f0af707001a048201a6010300000006000602dd0119d3e1b8fcf50fb2a0eefe930affa9e1c7e906ffc98fc4fd18000602c50103d58df5eda306000602bf010299bbc6db9506000602b9017ff894c0db05000502b4013bda9ad1b305001902af0106fef7e1df05000a02aa0102aaa7f5f505000502a50101c1ec9b8701b2fead9301909cf089018abb81857fecc4e95be3ea9d588ea3c951ade5fd43a789d140cedead3bd4e4b13089d0832e93d5d72aceeca31ecbf8df1dafb6c31cec96b51bd8cd811b8fa1ff19c8f49512adc8b911cfd3f510a2e1990d8ea1bb0ccb97af0bcfd7db09cedce770002d01c5014001001b01c501189b010d04060e1302130301020101010111050405010107041900050101011c054cfba4aaf6df0b8127f109860590e0a4ffb102aac38596ff01b38ecff4995de997c9872ad2dc95c919cb9dd9df08c3df9df507f1ca90bf07c99d87a302d0c3b09502c389d7e101c9f59cf37fecc4e940cedead1ecbf8df11cfd3f508c2fc8704afb5e902a9c4df6ff19563aa83218e811ec99513eee70983e9068ed10381a30182000601ef01851ebf1f0b8106001901ef010c8d0103000005030101290502040e7a1c1814050e15000903820117db020004000601d90119f4b1e7efdb0fc5ead7f69d0b8da7d18ba70788bc90d8d30597a3c7fcdf03d9e2c5d98d24000601b501029ca1c3b5bb06000601af0101819af08cd506000501a9013ca69296fd05006501a4012701001b01a40117da010bf3024ddd95b7cf910b8f27ff098602adbedaf2f101b4f2b6c4f75ee0c191e92b88fad9c719ebe39c9108cecbdedb07fbce91b107d2eddf8d02d3efb0bb02c6a4caaf01cbf683bd7fecc4e943fcd6bf1ef2ed9112c4f4d709a9a38504b4fda702c5b88d70ffbb6cbdaf21b88f1ec9951488890cca85068ed103858d01d5b96fe737cb1ebf1e0b8f0a9509e10983038101e701a5694d372321150f0b07050301130bed010401a800290101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,2,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 210 0x10c70200051c01c30208050104010514181878300d020a0e1100051e0105019f0110a7021304130701370e02010b0d25070201021005020000109702110405041004300b3d0b0604010101011005109502030000108d3500052301f902041102191104032d0228030611030201010112050ff71800053101e70100050601e10100050601db0100050601d90100051f01d50206022704140404015454020e07020e050fd3020300000fd31a00050601c70100050601bb0100050601b30100050601ad020100000f9b02010900430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,2,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block6 (.nil))
      36 232 0x12df0200050601c90100051f019f02100916030f391807050b041002040e05129d0203000012951a000506018d020100001289021a040204171d10130306300c07060e05128702150d170330160204070d1107070501090102120504000011db3400050601d50100050601d10100051f01bf02010c0c090a0202190a17040407010e0511bd0203000011ab1a00051e01a902011a1c10080610011519030c010209011005020000119719000506018b0201000011810700050601f90100050601ef0201000010d5020d28351b010a0e020a0507010c0510d30203000010cd02012000450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block7 (.nil))
      36 212 0x158f021a0304030711180a0e18172501010902100502000014eb0217015705011719060c0207010c0514e70203000014d33100050601af01000506019f0100050601930201000014830700052101ed0202181824030202020310011c03021403100513eb1600053901e30100050601cf0100050601c50100050601a301000506019902010000138b02710433180f02020202011304010e2201100513890203000013870218140417012101070718181001050102100513850203000012fd3d00050601ef0201000012eb02010900470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1301,2,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block8 (.nil))
      36 316 0x19b30200050601d30201000018a10700055501df020f02170218300c1f05020f0106010e0517dd1400051b01cd0210201105020e1b060113031a02150101100517cb1600051b01c50210071b0f08010c020417040317013001100517c30203000017b30201000017992200050601f70100053601e7021c100103291f18020d0304030c0516e51200051901df02161e151b091311031602021102040e0516dd0203000016c702010000169902150a17010e040611011b1a01040801090201120502000015f5021602260a2a030314010317030c030107100515f30217030802481103042605120108010101100515f10205000015ef022f052d040909030424020a010c0515ed0203000015e1018100050601d90100050601cb0201000015b702130304181828010727070b0307060e0515b502031c00450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1301,1,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0x10c70200051e01c50203042b051e0b050212061809010707011200061e010501950110a7020d1f110b0b211701150205050b02010210050200001097021102010418080f170f0844080c05109502030000108d3100051f01f902110204052902052a012d041602010e050ff71400052f01e70100050601e10100050601db0100050601d90100051d01d5020143030f0407181b030b07010c050fd3020300000fd31800050601c70100050601bb0100050601b30100050601ad020100000f9b02010900430101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1301,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block10 (.nil))
      36 266 0x12df0200050601c90100051f01a10220230c0512021106240a020a0f010e05129d0203000012951a000506018d020100001289021906011818230703011a0a0b0118010210051287020d071424101302020123080e01060801100504000011dd020e0818120a041004040d074003060e0511db0203000011d54d00050601d10100052e01c1021206140f0a1b0b1904090a0511bf0202081b01073722210705010101010e0511bd0205000011ab2900051c01a9020d061908320a04111f090b0301010e05020000119917000506018b0201000011830700050601f90100050601ef0201000010d50242062503050201181803080108050e0510d30203000010cd02012200450101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1301,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block11 (.nil))
      36 216 0x1591020e0c0e230118150201100818020702070304120502000014eb021b0902253118041404050b0201020e0514e70203000014d33500050601af01000506019f0100050601930201000014830700052301ed020f0a02010414130405141403151e0e050301120513eb1800053901e30100050601cf0100050601c50100050601a301000506019902010000138b02340b091c1302170b0e0302110201020110051389020300001387020d02041914040c087b010a2618010e0513850203000012fd3b00050601ef0201000012eb02010900470101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1301,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block12 (.nil))
      36 344 0x19b30200050601d30201000018a30700055301e102070e0117331601140c11021501010e0517dd1400051d01cf021c060c140618131b0216020d0b02040e0203120517cb1800051701c502110750090409280a080701010c0517c30203000017b30201000017991e00050601f90201000016e7020b0e0d0803181514050217011a020b0106010101140516e52000051d01df020e080617161b11190611090f020102010101120516dd1800051901c90217071601011815021717031701010e0516c702030000169b0252202f051603011a070609010c0502000015f50212080413072e021401180318020e02030301120515f3020507180b0c311303190a010806010e0515f10205000015ef020e0e181404071c070302150103181207100515ed0203000015e17900050601d90100050601cb0201000015b7020116021503230a020113010418020f08100515b502031e00450101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block5 (.cons rankEight1155Head1249component_11Block9 (.cons rankEight1155Head1249component_11Block13 (.nil))))
      18 1857 0x808ef01e6f2e5f0dae94cfbccd09ea30c000608f50144aa84fb978506000608f50116e3aca987d706001e128f0153a5eb9dbd05000510c00116dbe3888505000610c001c9a182d704000f1294017adebae504005b08ef011da70203000808ec01e7cdc38fe6e54d99ebdaccf70c000608f20144c4f1d0859106000608f20116eca5f081db0ea3d097818106beded0a3af04e19add80ab0294f4f08be501a692f6baa353c6c8d7e927c7c6efb316e4d9d29133000508f10107cc9df0db05000608ec01abd882bb04000508ec017adebae504005608ec01a60102000005000808ef01e9dddaed8ad94df4c8f9d8f30c000608f5014595b7cecfb506000608f501178792c4efe70eb4b4839ee506c6aef5eb8b04e6e6d6b4f70297baa7a3d901a7d697c8cf54a8e186ed27f685ce9f16ffbdb0b533000508f40107d594bae705000608ef01aeb89bc704000508ef017adebae504005608ef01c7010005079b01b90202000808ec01ea8b89bcd0d74e83d8bef09d0c000608f20145a2edf986bb06000608f201178bcfa8ace90eb799fff98b06c7d1d1b78504e7ddfffdd90297f0c5e7d701a7f6dd8b8154b98fe48327fde5b3b11783f8d5bb33000508f10107d6d2f1e905000608ec01aef2f58904000508ec017adebae504005608ec01b8010006079b01af279f098601eb9395aba2d14eb1878eb69b48bdfbcea7f145cb90f8abcd1894d3efb7fb179985d2e3ef0ebfcbf687fd06cbb9e49af304eac3fcd7ff029993a1b3d101a8d8add29754ea9bfbc5289584e2e71791aac4cd08849ac6fb07db8e96ef02bcf8c0db02b0a381cf01be958d9d7adebae53fb1d9df1ce885f111a4e9f708d8e2e5048eeec702afbded69afdb6594cf1f97af1ec99512dae908c0c7069ea302eaed01d9db6bab33eb1da3260aaf01b0001a05ca018b010103000507b60108010810111f17240f07070701010e0f000b07ba01010217011503165e2f1d020e090e0e000807b901e101002007b9010707d40101f0c1a1a0fabd5095e0b5d3bf4a91b9e6e6dd13000609a60118db93a2a29f06000707b501e9f1fafaf906ded6dae6b704f8d0d3d3d3029fc7c8f7bd01acc4c5ae8b1d000507cc01298a9cda9b05000507d101089bd2c59f05000507cc010507db010501d1014209a5012601001c07ef01c701010000000a9b278b098601f19fe1ffe0e950b5a0d5a0a34aaecacac48947b290f3858518e4ee98ec8317e685d181d70eefdbdbdab506e1a9d89dbb04fac99ec8e702a0b8c889e901ad88ab9fbf5783e8dbbd299aaeef8f17de90f685089eefe38307f4dafcd702b89589b76d000601d401bba69fa15591b18f3eb7b58b1cb0bb851183bd8308c880890486f69302aaf4b167e4b763d1bb1edb9b1ec99512b6dd08b09306929f02e5b101d6b76bab33871da3260a9b44001a069e01a501000503a501c702000aa72797098601f3bba49c93ed5193e1b486cf4b85fcf5dc8d4886849099f91981fefcc9af188281b088d30f8198fdf8e906e9a2d0c2c70580b2ffa8a302a38bc5c0ed01aed3dcf3db57ea8cac9129cae5adeb17fa83aef908a8c7bcaf07fe818fd302bb83f7b36a000701d10182ae8555f5b7eb3f80e4d71cd1e7f91197beaf08d2888d048bd7ff02add3d568deb364c6c71effa71ec99512ccb108b9ff0699bb02e8d501d8b36bab33c31da3260aa743001a01d101c601020000000aa92799098601f3eac4cbc78351a3c1c3ed814b94c5a7cae3489481ffddb71986ecb7eea11886d5fff4bd0f848deea8c706eacc8f9e890581afa4e2ed02a3c4858a8301aef5cfecb557fb92a49f29d2eeb8a517fed6b8b708aa968ba107ffc7bdbd02bbc189dd02b6ddd2b901bda785eb56868ea53f8d81f91cd7afb7119ae9a108d3dee3048cbdd102ae8e9b68f2dd64da891f85a91ec99512cfff08bbd1069ad502e99b01d8dd6bab33cd1da3260aa901b7001902f9011cb7010100001c8b021a08021101030201480e030105012f0210051c891d00051d01a7020703080402120301022f27031f0c0105040312051aa1020300001a83020106120f0807018c1c0e0a12070c051a810203000019df020138001401010a03c5010a0e67032f14130a2620400604010e0f000903ac011dbf020004000601f10117dcdcb1aa8306000601eb010a95b9f0c8ef06000c01e50103b1e8d098a506000601df010284a596c1e306000601d90176a895efad05000501d401379ba3e79505001901cf0106fef7e1df05000a01ca0102aaa7f5f505000501c50101b3a1c9a101b2fead930185b086cf0f003d01b6012c01001b01b6011dbe010ee10247969593fe890a97278709860e9e849dccb506bc99998bbb04dfac89eee7029488b383e901a5d1ebb5bf56e1dceba127b887a58f17d4eae38907f1cea18307a5d0aea90780a7eea502b79ae4e302aae2cfb701badcefd554f0849b3e9efac71ca5ac8910fce79f08c4d2dd0485aaef02a9ffa567bbe363aab71ecf971ec99512afc108acef068feb02e4a501d5e36bab32f31da3210a970a9509e10983038101e701a5694d372321150f0b07050301130edf010401ba00090101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2454 0xe892af5098613ced4dc9eaf08f59aefdfa106c4f1c9b4e502fcb3cff58b01e49efcdfed77c78abeb336abf990dd20cdc8d6eb0aef989cf90a86bebccb09d6f0a2bb03acea9499039cfae0e901b7e4ad9d74fa85c156000901b201dac9f703000d01b2018ec99962eff12aa98909000701b201c5b102001101b2018901001a01b201bb01000601b201932aff098613dccd8bafd508fbc5f9c49b06c9c4aebac702fec1fdec8901e5c198a79f789c86d1c136d2c8eaef20e4def3a90af6f4fbe30a8dd0e6c909dde0e19903af9af7c3039fa0a0b301b8e6fcaf75cd94fb5400090eef01e6b9ed03000d01b2018faec362eff12ac7931ebd9112a4d70bcdcb12000705bf01d4e502000801b2019301001a01b201ad01000601b2019f2b8b098613edaaaaaae90983939ef0c706cf8e8e8ea3038186b4faed01e783ecc9db79828282853780f5a3eb2180c6af8d0b8097baaf0a9699ffad09e681acbd03b288d58f03a280b9bf01ba83dbab76b0f4a73bdbbf8958000501b201f4d9e103000e01b201a88f62eff12aeb9f1ebd9112adfb0bd7b7068fa902e2d301d5d11a000801b2019f01001a01b2019d01000601b201a72b93098613f8bde9d2a109889c8d8e8f06d2e9f8c68b0382ded9da8501e885cfb68379c5fef7dd379fe89f9321938baca50b86aeb9b70a9bf5bac509ebc1ded503b3fcbe9703a3eb9fc701baec9ad376f3b3ef3bfd84c15800050c8b01fe99d903000d01ac0190f99762eff12b83a71ebd9112b8a30bddff0692e102e2d301d6c91b000601ac01210ea703001901ac01109302000511bd010eb72ba309860992ade9c99f06daa1cdb5db03868fa398b501ea89958ed37acdf8e38d37ddce95e321b895a6d50b92dcb7c70aa7acb0f509f6c2c38503b7e490a703a7c0ebd701bcbd99a377f8b2ff3cc08fb153000501af019199c903000d01af01929ba762eff12bb3b71ebd9112ccf30beb8f0699d102e2d301d8b91b000801af01b701001a01af01ff01000502db01ef02000ec52bb10986099b9daabcfd06e0e2a7d7b1038989e3beff01ebeca28c997bc4f3b1873893d7adc921d8ce81df0b9dc4d5f50ab1acb8bf0a80939aef03bb8ee89503aadbdea501bdf4888978ece29d3cfae8f356000501ac01a1e9bb03000e01ac01a99562eff12bddc51ebd9112def90bf6cd11000801ac018b01000801ac01c501001a01ac01ee01000605b701cb2bb70986099f83fd939306e3c797c19f038aabff86b101eccdcc9db77bf7f189a938aaedca8721e6c1dfd10ba295f59b0ab5d184f10a84a3c0c103bcc5d6fb03ac8beaeb01bec2b7c7799ed1f33d93fc51000609b101a8f9b503000d01af0193e5fb62eff12befcb1ebd9112e6d70bfbc312000701af01dae502000801af01cb01001a01af01e7010100000fe302000ecf2bbb098609a1c8b4a1f706e5b58cdd93038b9891b5fd01ed8ebdd3cb7c99efc49538baa787db21efe49e9d0ba5a1b4df0ab8bee2bd0a8783d9cd03bdbfcbbf03ad819def01bef6d79b79bff1d73da4dfd95c000501b301add9b103000e01b3018ebf62eff12bfbcf1ebd9112ebeb0bfee711000801b301a101000801b301cf01001a01b301e2010009088201e102000ed12bbd098609a2eacfe9a906e6ac87ab8d038bce9acde301edaef6aed57caaeee1cb38c283e6c521f4b5bdc30ba6e794c10ab9f5d1a30a88b3e69303bdfcc5e103adbbf7b101bf90e78579d0c1c93dad918756000501a901b089af03000e01a901a2e162eff12c81d11ebd9112eeb50c80b911000801a901bf01000601a901200ed103001a01a901e0010200000fdd02000ed52bc1098606e899fcc781038cbaacfdaf01edefe7e4e97ccced9cb738d1bda49921fdd7fc8f0ba9f2d4850abce3aeef0a8b93ff9f03bef6baa503aeb1aab501bfc586d979f1e1ad3dbdf3e356000501a601b4e9ab03000e01a601cba562eff12c8dd51ebd9112f3c90c83dd11000701a601dbfb02000801a601d501001a01a601dc01000602d301d72bc3098606e990f794fb038cf0b6959501ee90a0bff37cddecb9ed38d99a83832282a99bb50babb8b3e70abe9a9dd50a8cc48be503bfb3b4c703aeec83f701bfdf96c37a82b19f3dc6a5914c000501ad01b799a903000d01ad0194dfc762eff12c93d71ebd9112f6930c85af12000701ad01dc9902000801ad01d701001a01ad01d901000902d301cf02000ee12bcd098606ede3dc9add038efee48c9301efb2bc87a57db2e8ccfb38ffe9dd952299bfb7f30bb39592d10ac5acc7d30a93b4cac303c1e497f103b191c3c101c0e1e5d57ad5c0d93df09bf750000502d301c3899f03000d01a60195c4f162eff12cb1e11ebd911383850c8dc912000701a601ddaf02000801a601e101001a01a601ce01000503fa010eed2bd9098606f3adbbeeb90391c39b9af701f0f590a9e17e98e3fdbf39ae96969122b5a6f3d70bbcb7d19d0acdf5e0b731000601ad01c4d1f5bd04000601ad01c1fec4d176f0bc9508000801ad0110fde48304000e01ad01bebd62eff12cd5ed1ebd911392c10c97b511000701ad01dee302000801ad01ed01001a01ad01c1010103000701ad01bb02000ef32bdf098606f692abd8a70392e5b6e2a901f1d6babaff7ecbe1d5e139c5acb2cf22c39ad1c90bc188f0c30ad29aace934000601a701c688e4a304000601a701c2ccf48f77a0bfcb08000901a70184d29d03000d01a70196fba362eff12ce7f31ebd91139a9f0c9cab12000701a701dfbd02000601a7011f0ef303001a01a701ba01020000010700810fb502000ef92be50986039487d2a9db01f2b7e4cc9d7efedfae8339dcc2cf8d22d18eafbb0bc5da8fe90ad6bef99b380006019b01c7bfd389040006019b01c39ba3cd77d0c381080009019b018bc0b703000d019b0197b88962eff12cf9f91ebd9113a1fd0ca1a1120007019b01e097020006019b011e0ef903001a019b01b401020000000f8b2bf7098601f4dbe2fff7018097d8b6e93aa285a4c722fae9c9910bd3cdeddb0ae3acdeb12c000601c301cbe49fbb04000701c30186b28778e0cda307000901c301a08b8503000d01c30198eebb62eff12db08b1ebd9113b9970cb08312000801c301a501000601c3011d0f8b03001a01c301a1010100000a02021d1106010c0c5411190c19051102061200000012011d06111206010e05033119010e2a000a019c010f8d2bf909860180a8d7d49f3aa9e283b122ffbae8b70bd593cdbd0ae4e3cd9706fc97c8d303cca199dd02a9b2c2f101c5a0c1f178f0ceb53bbda6fd1b84cbf311a2afe308bfcedb03eeafb502a8cfd3019982dd62eff12db68d1ebd9113bbe10cb1d5068c9d02e2d301e2c36fbb32d51eb31c0f8d0a9109e10983038101e701a5694d372321150f0b07050301130f9f01010192003f0101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block15 (.nil))
      28 2232 0xd9d2a8909861eddc19ed0cd12b88dc5c9fb08b0e39fd0950692d9ecc3a902e5cbdff08701d6c786a9d170b1b489cf338ae990811ed3a5bce70a9be1e9cd09b9abddc7098ccafcf703938ec9ed038498fefd01e8f5b2cb6df8abb55c000504e701a3879d03001201df0182ed5886a327e49d17efab0b000701df01b4bd02000b01df019d01001a01df01e5010100001a3a0a0e0e03072e050112030c00000002050506120a261439070304020101021026000b0ee401a12a8d09861ee6e6e8dc9112bdd7a59dd708b3a7d6def90694c7e1df9d02e6b7f29fd301d787f7dfe570d3b2c4bb339aa2cdd51edcc7fbb30a9eeda99109bc99bb93098fab9683039488beb103858eb28151000601d00199cb9903001a01d001abb15886a327f0a117f6c70b000701d001b5c102000b01d001a101001a01d001050ee101180204141c23030629050205070a0102101100070d950111db02000da32a8f09861eebb9cde1f312c0bc9587c508b4c9f2a6ab0695bedcad9702e6edfbb7b901d7a8b0baef70e4b1e1f133a1ffacbf1ee1999ad90aa0b388f309bdd0a9f90990dba2c90394c5b8d30385c98bc356000502f3016eaa9b8b04001902f30186bfd35886a327f6a317fa950cca85068c9d03b68315000b079b01a301001a01bb01da01000501bb01c902000dad2a9909861f82d7c6fedd12ceb4c498eb08baf4fc8ba5069a91c1b2f902e8fca9aeb701d8cacc82a171b9adf4ff33c8cf86d11ef8afb7970aa88fe7dd09c4e2d3f70997cbe1a70396f69bfd0387eecb8d01eb8f93bb6efdaac53bbda6fd21cba7ad66001101bb0187a4fd62eff12894ad09000601bb010af9f503001101bb01ad01001a01bb01c8010005079501b502000db92aa509861f9ec8a5a1a912df91e393ff08c2c2a1b7d1069fdba186d502ebc0e0bd9b01da8da0a4dd729fa9a5c333f6fbbfcd1f9496f2fb0ab1b2a6a909cdabecdb099fecaccb0399e3f9c9038acee49955000601b801e189f103001a01b8019ec962eff128b8b908000701b80183e102001101b801b901001a01b801b401000602f301bb2aa709861fa39b8aa78b12e1f6d2fded08c3e4bcff8306a0d29bd4cf02ebf6e9d58101daadd8ffe772b0a8c2f933fed89eb71f98e892a10ab2f8868b09cee2dbc109a19cb991039aa0f3eb038b89bddb51000501bb016ff1d9e304001901bb0188b2eb62eff128bebb09000701bb0185b302001101bb01bb01001a01bb01b101000502ed01a102000dc52ab109861fbab983c3f512efef828f9308ca8fc6e3fd06a5a580dab102ee8597cbff01dbcff4c7997385a4d68734a5a7f8c91faffeaedf0abad4e4f509d5f585bf09a88cf7ef039cd1d795038daefda555000501b20170c4e99d04001a01b201989562eff128dcc508000701b2018dcd02000f01b201220dc503001a01b201a0010006049c01cd2ab9098612fb82c1b6cb08cf98b581c506a980eb929902efddbcab9701dcd1d7b3c173c9a1cbdf34c49af3f11fc2c3abf70ac0ebe3fd09dbd0c0d709adcdaa87039ec5c09d038f99e3ad4b000601b50187a8e503001901b50189e99d62eff128f4cd09000701b501949502001101b501cd01001a01b5019301010000118b02000dd32abf09861383b190f49508d2ff87d7db06abe5dafc8702f0ffd7f2c901ddb381c4df73fc9fa48134dbb190af1fd0b789e90ac5bd83a309dff58d8909b1ddcfd9039ffcaf830390c9eff301b2b7f4f771b998bb3bbda6fd62000501b5019cadc503000e01b501a68362eff12986d308000701b501998b02001101b501d301001a01b5018a01020000118102000dd92ac50986138bdfe0b1df08d6e5daadf106aecacae5f502f2a1f3b9fb01de94abd5fd74af9cfca334f2c7aced1fdeaae7db0aca8ea2c909e499d9bb09b5edf5ab03a1b39de90391f9fcb901b2f1b1ad71eb88913bd0bb8f62000501b201a1caa703000d01b2018ae2e962eff12998d909000701b2019e8102001101b201d901001901b201118002000605f601df2acb098613948eafefa908daccad848706b1afbacfe302f3c48f81ad01def5d5e79b74e29ad4c53589ddc9ab1fec9ec5cd0acedfc1ef09e8bea5ed09b9fe9afd03a2ea8ccf0393aa88ff01b3bfe0eb729cf7e73beacaf958000501da01a8daa103000d01da018b9fcf62eff129aadf09000701da01a2f702001101da01df01001a01da01f701010000060d0202193f020601161a1302040e0000001e13170722060101050d06310c24000a05d5010df12add098613ad9a9ea88708e680a586c906b9de8a8dad02f7aae1d7c301e199d49af575fb93ddab35cfa09ee52095f9dfa30adcd39fe109f5ac8b8309c6af8bf303a78ed9810397baaed101b5aaefa573b2c6e93cb8fab759000501b501be8a8f03000d01b5018cd68162eff129e0f109000701b501b1d902001101b501f101001a01b501dd0101000010d502000df72ae3098613b5c8ede5d108e9e6f7dcdf06bcc2f9f79b02f8ccfd9ef501e1fafeac9376ae91b5cd35e6b6bba320a3edbd950ae1a4bf8709f9d0d7b509cabfb1c503a8c5c7e70398eabb9701b5f99ee373e4b6bf3cd38aa162000501b501c59a8903000e01b50192e762eff129f2f708000701b501b6cf02001101b501f701001a01b501d40102000010cf02000dfb2ae7098613bb92cdb9ad08ecabaeebc306beb0ef938f02f9b98fcec101e2bbefe2a776d08ff0b935f5eff8f720ad8ffbe10ae4affecb09fcbeb58109cd9fcad103a9bfbcab0399dfee9b01b6adbeb77485d6a33ce4bfbd62000501b201c9fa8503000e01b201bbab62eff129fefb08000701b201b9f302001101b201fb01001a01b201ce01020000000dfd2ae9098613bdf7bda39b08edcdcab2f506bfa7e9e18902f9ef98e6a701e2dca8bdb176e18f8def35fdccd7e120b1e19b870ae5f5dead09fdf5a3e709cecfd79703a9fcb6cd039a9ac7dd01b6c7cea17496a6953ced9a8b1b84cbf310ccaa8308bfcedb03eeafb502a8cfd3018dcfcd62eff12a84fd1ebd9112a4d70bbbc5068c9d02e2d301d4e56fbb32d51eb3210dfd0a9109e10983038101e701a5694d372321150f0b070503011310cb010101b500350101000100
      (by decide) ⟨846, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block16 (.nil))
      27 2309 0xcaf299b09861cddf7e993bf119ee1bf8bd907eb89b3f9d705dfcb9583f302ceade6d39d01c8ced798ab698adeb7b52fe1fcb0bb1cd4b183bd09c6e5d6bf08eae28fdd08c0f5caed02f8f6859f02eafcc3cf01e293cff958000901e101a280bd03000901e101f2c99b02a8cfd37da89f6fcc8d2599af1ebd9116a8e916000701e101b001000607f0013deb1eb3220caf07001a01e101cf01010000110d02031918050c0c070c1818021601100000000f1b031d2304011e0c0612070c26000b01e301bd29a909861cfebbacbbed11b2a3cdf0db07f3f8f4edb505e68befa5c902d1a8a6f9e701cab1e495f16a81d985af309885c8a11cf4e9dec709d1cdf4ed08f4e297a708cac6a2d702fca0dd8d02ee97b69d01e493d1bb56000901e301c8e5c703000901e301f88ec103000501e301b68d70cab725c3bd1ebd9116c28b0e000701e301b4d702000601e301b11eb3220cbd06001a01e301ad01010000080d02250930090d201302010c0000001c010619130103010e0a1502011e1e0b01011228000b0db601c129ad09861d87e0f6c7b111b7edadc4b707f6bdabfc9905e7f9e4c1bd02d294b9a9b301caf2d5cc856aa3d7c09b30a7bf85f51cfe8c9d9309d4d9b4b108f7cff4f308cda6bbe302fd9ad1d102ef8ce9a101e4dce49756000901b701d3f09303000901b701f9d99502a8cfd37eded170eec325cfc11ebd9116c9a716000701b701b50100060eec013ec51eb3220cc107001a01b701a30100050db7010cc729b309861d95d9a5d8d711c09bfd828107faa3fed2af05eaded4abab02d3b6d4f0e501cbd3ffdda36ad6d598bd30bed5a2b31d8bfffb8509d9aad3d708fbf4c1a508d1b6e1b502fed1c0b702f0bcf5e701e5cac0a157000908e101e4c08503000a01ba01899302000501ba019bb771a4d525e1c71ebd9116d4910e000801ba01a701000b01ba01c701001a01ba01050db501139102000cc929b509861d9aac8adeb911c380ecebef07fbc69a99e105ebd5cef9a502d3ecde88cb01cbf4b8b8ad6ae7d4b5f330c6b2819d1d90d19aab09daf0b3b908fdabb08b08d2e6edfb02ff8ebad902f0f7cfa901e5ef89cf5b000901bb01c5879b03000901bb01fceebd03000501bb01afd971b6db25e7c91ebd9116d7df0e000701bb019ee902000b01bb01c901001a01bb019001000a02f601cd29b909861da3d1d4e9fd11c8caccbfcb07fe8ad1a8c505edc3c4959902d4d8f0b89701ccb5a9eec16b89d2f0df30d5ebbef11d99f3d8f709ddfbf2fd0980998dd708d5c78787038088af9d02f1ed82ad01e6b89cab56000901ba01cfdda703000801ba0104feb99102a8cfd37fd89d71dae725f3cd1ebd9116defb17000701bb019fed02000b01bb01cd01001901bb01138702000502f701fb02000cd329bf09861db1ca83fba311d0f99bfd950881f1a3fedb05f0a8b3ff8702d5fb8bffc901cd96d3ffdf6bbcd0c98130ed81dbaf1da7e7b6e909e2cd92a30984bdda8908d9d7acd90381bf9e8302f39d8ef301e7a5f8b55a000901bc01dfdeb903000901bc0180e98f03000601bc0195837290f92685d31ebd9116e9e50e000801bc01b301000b01bc01d301001a01bc01fa01000a04b201d529c109861db69ce9818511d3de8be783088393bfc68d05f19faecd8102d6b19597af01cdb78cdae96bcdcfe6b730f4deba991dacb8d68f09e492f2850985f4c8ef08db87b99f0381fc98a502f3d7e8b501e7cac1e356000901bb01e589bf03000901bb0181ceb903000601bb01a9a572a2ff268bd51ebd9116edb30e000701bb01a1f502000b01bb01d501001a01bb01f50101000012e902000cdb29c709861dc4959892ab11dc8cdba4cd0886fa929ca305f4849eb6ef02d7d3b0dee101ce98b6ec876c80cdbed9318bf4d6d71dbaacb48109e8e491ab098a9995a108df97def10383b3878b02f587f4fb01e8b89ded60000801bb0121f58ad104000901bb0183feb703000501bb0180e68b72d991269ddb1ebd9116f89d0f000701bb01a3bb02000b01bb01db01001a01bb01e80102000012d302000ce529d109861ddbb391af9511ea858ab5f3088da59c819d05f8d783bcd102d9e1ded5df01cfbad2b3b96cd5c9d1e731b2c4b0e91dd1c2d0bf09f0c0f0950991abbf9f08e6889dcf0385e3eab502f7adb4c501e9ef8cd360000901bc018fe1ef03000901bc0187f98903000501bc0181cbb573b3af26bbe51ebd91178aa30f000701bc01a68502000b01bc01e501001a01bc01d20102000001070081000cf929e509861e89ef83e8e91285f5e8d8bf0899fbafcb910681fccdc89502ddfebac3db01d1ff89c29d6dffc1f88331ffe3e58d1dffef89bb09fffaade9099fd0939b08f3e99b8b038ac5b18902fbf8b3d901ecdcea9f61000901e201c590ab03000901e2018feead03000601e201968974e7eb26f7f91ebd9117aeaf0e000701e201ab9902000b01e201f901001a01e201a9010100001e11021d1201100d1206030c07030e0000000d02030c0c1308153016020311050e26000a04a9010cff29eb09861e97e7b2fa8f128ea4b89689089de282a1a70684e1bdb28302dfa0d68b8d01d2e0b3d3bb6eb2bfd0a53296fa81cb1e8de2e7ad0a84cbcd8f09a3f4dfcd08f7f9c0dd038bfc9fef02fda8c09f01edcac6a97fba9cd53bbda6fd22d591bd63000801b80105929eab04000601b801d2ef759dfd2789ff1ebd9117b9990e000701b501acdf02000901b501220cff03001a01b5019d01000601b5018329ef09861ea18cfd85d31293ee97e9e508a0a6b9b08b0686cfb2cdf702e08ce8bad901d3a1a589cf6ed4be8b9132a6b3bf9f1e9785a5f90a87d78cd309a6e2bd9908fad9d9e9038cf694b302fe9df3a301e5abc5956ca09ceb5a000501b501e1d38303001101b50183fbb35886a327968317c0b50c000701b501ade302000b01b5018301001a01b5019501000501b5010d8529f109861ea5dfe28bb51296d387d3d308a1c8d4f7bd0687c6ad9bf102e0c2f1d2bf01d3c1dde4d96ee5bda8c732ae909e891e9bd6c59f0a899cecb509a899abff08fc89e6af038db38ed502fed8cce501e5cee1a36cb0ecdd3bbda6fd20e6d785109cadc508bfcedb03eeafb502a8cfd301848fd55886a3279c8517c4830cca85068c9d03aea501d4e56fbb32d51eb3210d850a9109e10983038101e701a5694d372321150f0b07050301131291010101b200350101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block17 (.nil))
      29 2178 0x1180f01080f1e01021601011b1104011011000707ea0115d902000bd528c109861b8ceaa6908510a1a696f0830bced290abb907b285dbed8d05b5e287d08103efc685b99302bbacc9a4af01bd9adf95e9638e818bb72d86af85991b83e9838f0981a3818508aabd95ef088381969f02e3bf87a502d6ab87b501d5a5eae360f9f6ad6b000501c601a8d28f03000901c601cef9b903000501c60198a5699fff238ad51ebd911586b30e000701c601989f02000601c601a91eb3240bd506001a01c601d80102000015c502000bdb28c709861b9ae2d5a1ab10a9d4e6adcd0bd4ceedd7b707b5ecaec3a305b8c6f7b9ef03f1c4f9f2bd02bccee4ebe101bdfc89a78763c0fee3d92d9dc5a1d71b91dce1810985f4a0ab08aee1e2a1088791bbf102e4f5f68b02d7db93fb01d693c6ed61abe68370000501c401b9a28103000901c401d1a9b702a8cfd376d58b69d691239cdb1ebd9115919d16000701c40199f102000501c4013ac71eb3240bdb07001a01c401c4010008038401159d02000be728d309861bb6d3b3c3f710bab285a8e10be0c8a8afb307bdb9d3efcf05be90d78dcb02bf939bfac501bfbeddc9c364a6fa949d2dcbf1dad31badc49ce5098f96def708b7aafb85088fb2879502e7e3d3d702dabbad8701d7eeff81628fc5af65000501c001dac1e503000901c001d689b302a8cfd377ced76ac2b523c0e71ebd9115a6f116000701c0019d9502000601c001831eb3230be706001901c001159c02000507f301f702000bf328df09861bd2c491e6c310cb8fa4a3f50becc1e387af07c586f99bfb05c3dab6e1a702c1d7d389a901c181b1ebff658cf5c4e12dfa9e93cf1bc9abd8c90998b99dc308bff493e90897d2d2b902ead1b1a302dd9bc69301d9cab79562f3a4db3bbda6fd20fbe1c96c000901c401dae9af02a8cfd378c8a36baed923e4f31ebd9115bcc516000701c401a0b902000601c401bf1eb3230bf306001a01c401f6010203000604ed0114df02000bfb28e709861be58fa5fdcb10d6a2e3cbad0bf4bdb4ecd707ca8fe7b9c305c7b6a1998f02c3aff7e8c101c28394d8a765d0f2bab92e99918ef71bdbf0d5e1099ed09ccb08c5cfcf81089d9384d102ecc59aab02df86ac9b01dadcdccd63b5e4a365000501d50191f6e103000901d501ddfed702a8cfd37999ab6bf6f123fcfb1ebd9115cafd16000701d501a2d102000501d5013be71eb3230bfb07001a01d501de010200003c0c111f0e0703102005011002010e14000b09d3018728f309861c818084a09710e78082c6c10c80b6efc4d307d1dd8ce5ef05cd8080eceb02c5f4aef7a501c3c5e8fae366b6edeafd2ec7bdc7f31bf7d891c509a7f2db9708ce98e7e508a5b3cff502efb2f7f702e1e6c5a701dcb894e16499c3cf60000501c001b396c503000901c001e2ded303000501c00192f76ce39524a1871ebd9115e0d10e000701c001a5f502000601c001a31eb3230c8706001a01c001bb0101000014ab02000c8d28f909861c8ef8b3b1bd10efaed2848b0c86b3ccf0d107d5c3dfbc8505cfe4f0d6d902c796cabed701c4a7938c8166e9ebc39f2eded3e4b11c85cbefb709acc3fabd08d2bdb49708a9c3f5c702f0e9e6dd02e396d1ed01dda5f0eb66000901da01c3e6b703000901da01e58ed103000501da01cfdd6d99a724b38d1ebd9115ebbb0e000701da01a7c702000601da01c11eb3230c8d06001a01da01aa0102000003023010790213090118020c080313000604da01010700810000149f02000c9128fd09861c989dfdbd8110f4f8b1d7e70c8ab1b5e3a507d88896cae905d1d2e5f2cd02c882dceea301c4e884c295678be9fe8b2eee8da2851c8eeeae8309afcfba8108d5ab91e308aca48ed302f1e3dba102e48c84f101ddef83c767000901c001cef18303000901c001e6d9a502a8cfd37af8a16dbdb324bf911ebd9115f2d716000701c001a8d302000601c001d51eb3230c9106001a01c0019e01020000148f02000c97298309861ca696accea710fda78195b10c90ae938fa307dbeee9a0ff05d4b7d5dcbb02c9a4f8b5d501c5c9aed3b367bee7d6ad2f85a3bec31c9ce28bf509b4a0d9a708d9cfde9508b0b4b4a502f39aca8702e5bc91b701dedcdfd166000901c001dfc0f503000901c001e989a302a8cfd37bb5876df3c524d1971ebd9115fdc116000701c001aaa502000501c0013cf31eb3230c9707001901c001148e0102000013f902000c9f298b09861cb8e1c0e5af1188bac0bce90c98a9e4f4cb07e0f7d7bec705d893c094a302cafd9d94ed01c6cb91bfdb6882e4cc852fa496b9eb1cafa7898d09bab7d8af08dfab99ad08b5f4e6bd02f58eb38f02e7a6f7bf01dfef858967000801d60121f5d68d04000901d601ec9ecb03000501d601868f6ebbdd24e99f1ebd91168bf90e000701d601acbd02000601d6019b1eb3230c9f06001a01d601f801020000100d02050e10120e20022a1c02010e14000701e40113ef02000ca3298f09861cc2878af0f3118e84a090c50c9ca7cde79f07e3bc8ecdab05da81b5b09702cbe9afc4b901c78c82f5ef68a4e386f12fb3cff7bf1cb8c9c7d909bdc397f308e298f6f908b8d4ffc902f688a7d302e89caac301e0b897e561000901dd0180e0d903000901dd01ede99f03000501dd01aed36edfe924f5a31ebd911693950e000701dd01adc902000601dd01af1eb3230ca306001a01dd01ee010200000d0617092515031b0d0305040c00000005011b0118780a0c14022d080c22000a01be010cab299709861cd4d29f87fb119997dfb7fd07e8c4fceaf305dddd9fe7ff02cdc1d4a3d101c88de5e29768e8dffcc92fd2c2f2e71ccb8ec4f109c3da96fb08e7f4b29108be95b1e102f7fc90db02ea8790cb01e1cabd9d7fba9cd53bbda6fd2296f5f1109cadc508bfcedb04f0fec702a8cfd37cffdb6fa881258dab1ebd9116a1cd0cca85068c9d03afe101d4e56fbb3dd71eb3220cab0a9109e10983038101e701a5694d372321150f0b070503011313d9010101b400310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block18 (.nil))
      21 2279 0x10006028b011a8faefdf4af0fd682cbc5e90b98efc89fcb078fe9f3e5c7059cd69997a303ddcfedb59902aff8d1a1ed029ec9c1d38f30000601db010182a1b58ec106000501d5013ce4f6d3c905001901d00106fc97c8d305000a01cb0102a9b2c2f105000501c60101c5fcc0d901b2b7f4f70192ebfcab018db4ae9b7fba9cd55db989a759feb4d7518de3d944c3ba8341feea2b000511910135019e01320b9f03001a038a01a9010bd5024eae8cf9dd8d0b9f288b098601b6aee3fadb5fc395f1852bb5e784eb1a86d7b68d08d7c7e7af0883f3e6ad07ddeec3bd02d6d1a28f02c9fa96bf01cdcaae897fba9cd544c3ba831f93838d12d89bbb09b6d8b504b9c9cb02c98cbd71f58f6dd9bf21e89f1ebd9114a4f96f000701ec0189bd02000601ec019b1eb31d0b9f06001a038401d40103000002131b1406110601111f020c050613000b0cd2010601d9011aa1fa928bb70fe1968aeda10ba0eb9a84f30794f2e2838f05a0b283cf8b03e0a3de81d102b1d0f6818502a095b8b49701b7b0c6e7830182fe8e80b93c0005019d013d9097cd810500650198012701001b0198011787010bc9024ee5eeb6a2a50ba728930986608792e6dd2bd4da80931a999cb3a508dddee6b70889cfa1c507e3aef5d502d8c58b9702cbe4fcc701cedcd3c15dfbc8ef43000501d701a998a503000901d701bcdef303000501d701c6976680f52280a71ebd9114b3b10e000701d7018bd502000601d701c31eb31c0ba706001a02ea01c30103000016f7020009000601d9011aab9fdc96fb0fe6dfeac0fd0ba4e982f7c70797b79991f305a29ff8eaff03e1cdd6a7ed02b2bd88b0d102a0fbb3e4db01b7f1b89d970183acbab9b560a991a1c93da5e889dd460065019301270bab03001a038401f601000503840181df94c4f10bab289709862be493bde71aa2bef1f108e0eaa5fb088cbcff9107e68f8ee102d9beffdb02ccdaafcb01cfa5e69d5e9ce8d337000501f101b4a2f103000901f101bea9c702a8cfd372eedb66a581228cab1ebd9114bacd16000701f1018ce102000601f101d71eb31b0bab06001a02ff01bb0104000013051106011817010611011b0108070415000b04ee01ef020003000701d901aff2c19cdd0fe9c4daaaeb0ba6e7f7b0f10798d9b4d9a505a396f3b8f903e2a2d2bafb02b2f391c8b702a1aeb1bcfd01b891f0f8a10183c3d0d5f360ba90beff3db0d0a88b2bebf09cd14a0060018e01270bad03001a02fd01ee010bbf024f8fd7c3d6970bad289909861aa790919708e2b085dd088df3edf707e7bf9ba702d9fbf9fd02cd95898d01cfcaafcb5eadb8c538000501ef01b9e89703000901ef01bf8ef103000501ef0182fd66b7872292ad1ebd9114be9b0e000701ef018da702000601ef01e11eb31a0bad06001901ef010bb701040000231911072d02011805110509080202011017000801f101d702000bb3289f09861abdeaf0ae830ff1f3a9e8b50bace4d4dcef079cc087afbb05a5fbe3a2e703e4a1c6f4a502b495ad8fe902a2c7aac5e301b8f39b89bf01848993abad60ed8e97a13dd18983952c8386b98f1ab583ef8908e781a583089298baa907ebcfc0f902dbb2e8e302cec595d301d0b88bd55edfa89b7b000501e601cab88903000901e601c1beef02a8cfd373bfe366ed9922a4b31ebd9114c98516000701e6018ef902000501e60138ff1eb3270bb307001a01e601d6010200003f070218040707062d0318180211020201011218000701f20116a902000bbf28ab09861ad9dbced0cf1082d0c8e3c90bb8de8fb4eb07a48dacdbe705abc5c2f6c303e89fafe6f902b6d9e49ecd02a4f99cd7af01bab5efabfb61d389c7e52cb1b2f28b1ad0ebaaed08f0a3e3cf089ae1d38d07f3f08c9d02dea0c6af02d1a5aedf01d293c3e95fc387c73bbda6fd1febd7ed79000901eb01c69eeb02a8cfd374b9af67d9bd22c8bf1ebd9114ded916000701eb01929d02000601eb01bb1eb3250bbf06001a01eb01a8010200005305150201180805080201010c00000005101b17280801100119090f06010e24000a06e1010bc928b509861af0f9c7edb91090c8f7f4ef0bc2d8d5d3bd07aab8b6c0e105b098a7fca503ebc89cc6bf02b8e89295cb01bbd88af3ad62a885daf32cd882cc9d1ae881c7ab08f880c2b908a1f3fd8b07fae0cafb02e0d1a9d902d3caeea901d3cab2cf6096978167000501c60187b2ab03000a01c60199bd02000501c6019ed968b3db22e6c91ebd9114f0df0e000701c60194fb02000601c601ed1eb3240bc906001901c60116830101000015fd02000bcb28b709861af5ccacf39b1093ade7dedd0bc4d7ca8ce707abdad2889305b18fa2ca9f03ec9d98d9cd02b99e9badb101bbf8c3ceb762b984f8a92cdfdfab871aecd2e6d108f9c6a29b08a3aaebf107fc90d7c102e18ea3fb02d485c7eb01d3eefbfd60a6e6f371000501f5018cf7d103000901f501cafee703000501f501b2fb68c5e122eccb1ebd9114f4ad0e000701f50195c102000501f50139f71eb3240bcb07001a01f501fc0102000015151019101e0217022401010701021400051401160221080801191704141903090903011011000701df01010700810000000bcf28bb09861afef1f6fedf1098f7c7b2b90bc8d5b2ffbb07ae9f8996f705b2fd97e69303edc790ffe902ba8aaddcfd01bcb9b584cb62db83b3952cef98e8db1af5f5a59d08fcd1e1df08a698c9bd07fef0f0cd02e28898bf02d4fafaef01d4b88ed960c886d76e000501dc0198829d03000901dc01ccc9bb03000501dc01dbbf68e9ed22f8cf1ebd9114fbc90e000701dc0196cd02000601dc018b1eb3240bcf06001a01dc01ed010100000409250229060115031b0b0306020e14000701cb0115e702000bd128bd09861b83c4dc84c1109bdcb79ca70bcad4a7b8e507afc1a4dea905b3f492b48d03ee9c8d92f702bac0b6f4e301bcd9eddfd562ec82d0cb2cf6f5c7c51afac6c4c308fe97c1c108a7cfb8a30880a0fd9302e2c592e102d5b5d4b101d4dcd88760d8d6c93bbda6fd209dc7c3109cadc508bfcedb04cdaee502a8cfd375efe168fbf322fed11ebd9114ff970cca85068c9d03979301d4e56fbb3a951eb3240bd10a9109e10983038101e701a5694d372321150f0b070503011315e6010201c400230101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block19 (.nil))
      22 2503 0x1a97020004000601d30118e88ac8a4e70ef1d391e2f10ad196e88fe312000c01c10103c5dcf885a106000601bb0102909e94e9c706000601b5017bdf958d8905006a01b0012601001b01b0011a96010d9d024ab89fd8eeb50ad727c3098606e29a93dbbf04fb9bdba0fb02a0de86c99501ad9eeaabf35adfb1cded299fdcaf8318dfeacfb5089ff8efe707d0bcd1d507acaaffe502c5bef0c702b9b8fff701c3a5dd9157000503e8018cc9db1dcbc4b511e0c2d308faa89d049d89e302b8d0e56c9bc7689af7208fd71ebd9113a3810cca8506b6ab02f5e501e0a36fbb35b31eb3200ad73b001902a7010d8b010400000601181a13011b3d020901010c13000a03ed010602a70118f682f7b68d0efa81e1a0bb0ad793c5bbe112000c02950103c7dbecbecb060006028f010291b78df2ad0600060289017ca4d7e2c30500050284013a8086e9db05001901ff010503ed010a01fa010503ed010501f50101bcf2a18b01b2b7f4f7018c8df2810186f697d17fba9cd55994bcf555ee8f85518de3d941b193893efbb5d93bbda6fd2ed9fbab2cfcdd9b2abe89c73c003501c101350add03001a03b901f30107040202030906011a06090202032503010812054ae288e6a2a70add27c9098606e680e6b1d504fe80cb8ae902a280a290c701ae8094bd915b92afa68f29b6f2cbc118eddeada708a4ca8f8d07d4e19e8707b0bba5b702c6f5dfad02bae98cbd01c493b99b7fba9cd541b193891ddc94a711eabfb108ffac9f049fb9e102ba80b76cd8ad68d5bd20a1dd1ebd9113adeb0cca8506b9f902f7b701e1a16fbb35d11eb3200add01a7001a03a801f9010300000406040101031801b70502022f1b0a0a15000c0cd0010601e2011988ce8bcd950f8595a0c7f30adf8f97a18912000c01d00103caafdd8b8306000601ca0102938384d3b506000601c4017d81b0d4bb05000501bf013aaba7e39305001901ba0105098e010a01b50102a9b2c2f105004201b0012901001b01b00119c5010ce5024b99eaa2e7bf0ae527d1098606eb89d4cf9d0581dcb5c2d102a3d8c6efdf01af81f7a9b95bd6ac9be729d5e5c6e91980a3aabf08aae18e9507dabcd99f07b5fbd7cf02c8e9c8b502bcd3f2c501c5a5ded37fba9cd53faab0c11df2a9bf11a2eaa967000501d301a2cf8902a8cfd36da9b562eff120b9e51ebd9113bca308eced068c9d02f9cf1f000501d30135f91eb3200ae507001a02fd01e201000512e0010601d80119b2b79981870f9ea18f80d10af185afa58306f6bdccd1df18000601c00103d0acbab78106000601ba010296cdefede706000601b4017ed1f8d4e905000501af013b8cd1f4b105006501aa01270af703001a038001e5010cbd024c97a5cb83950af727e30986058a8b85809b02a7bf99c5f501b1a5f5dd935cefa5a4cd2a9ba89ca319a9fec49508b8d4ec8707e7aabeb507c2acc8c502cd8e94e702c0e4989701c7eef2f150000501d6019484eb1ea4999511bfd2e30b000501d601a9df8302a8cfd36edfe762eff120eff71ebd9113dce108fbcf068c9d02fec51f000501d60136d31eb31f0af707001a038001b20103000018b3020009000601d80119c9d5929df10fac99be91f70afafff5c3d506fce8d6b6d918000601c00103d3d5a796c706000601ba010298cce4a79106000601b4017fc5e7e39f05000501af013bc2db8c9705006501aa012701001b01aa0118b2010c9f024cdcffb6d9d30b8127ed0986058eddea85fd02a9cdc7bcf301b2c891a4c55dc4a1b7db2ac1f7f6b519c194e0d308c0b1caf107eebce8b307c99d87a302cfbef89102c389d7e101c9a5e1d77fba9cd540cedead1ebff3d311cfd3f508bfcedb04add9d502a8cfd36fc59163aa83218e811ebd9113eee70983e9068c9d0381a30185000601dc01851eb31f0b8106001901dc010c990104000017f102000a000601de0119ea98d5c69f0fbfdbccf6f90b88f8a4d4fb0785d897aab705959ec4a7d303d8a88c9ca924000601ba01029bb1d490ff06000601b4010180e883aad106000501ae013c8eb4e0d905001901a90106fc97c8d305004c01a401280b8f03001a03c001f0010bfb024dbeca80d2dd0b8f27fb098602acc887e3bd01b4ab9ea28b5ebb9c85d52af8818e9b19e1cdbbdd08cb99e99f07f8bceffd07d2eddf8d02d2e9cfff02c6a4caaf01cba5e3994a0005029c01e1f6b31ee6d8dd12bdceeb09a9a38504b39efb02c5b88d70d2ff6cbdaf21b88f1ebd91148889260007029c01858d020006029c01cb1eb31e0b8f06001a03c001f8010400000514171d130201020e061b0707010914000506bb01130203180f09150314071407120e0a0110000818010806041818180e0405011503181105031011000c09a4010601d90119f3be9fd1e30fc5a5accad50b8cf68dc7cf07889cceb99b05978cb9c3c703d9d284c2c524000601b501029c97cfc1c306000601af01018196afe3cd06000501a9013ca4859db505006501a401270b9303001a02fb01dd01000502fb01dabadef5a90b9327ff098602adb49a938901b4ec8fd89f5edd9ac0c12b87bacbef19eaeffaa908cea5a8e307fbaacdc907d5cdf89902d3e3c4c302c799fdb301cbeef5f57fba9cd543faa7a71ef1e3a912c4a1ff09acd0b104b4e9cf02c6ad9970fbc36ce4b321c4931ebd91148fa56f000801d7019901000601d701df1eb31e0b9306001a02fb01ee0103000017d5020009000601d90119f89184d7c50fc88a9cb4c30b8ef58280f90789beea80cd059883b491c103daa780d5d324000601b501029ccacd99e506000601af010181adc6808b06000501a9013caeedbbe305006501a401270b9503001a03a801d4010bf3024de8b38e86cf0b952881098602adeaa3aaef01b58cc8b3a95eee99ddf72b8f97aad919efc199cf08cfeb88c507fce1bcaf07d6fe84df02d4a0bee502c7d4d6f501cc93bfa34a000502840186bfe11ef7a8cf12c7cbc909aea78704b5cef902c6e7df718fe56cf7f521ca951ebd911492f326000702840186df020006028401e91eb31e0b9506001a03a801ea01040000100406102018180e0a1602040907030210000000011401031304012f01052704030903080101122c000a02ff010601d9011a81b6cee3890fcdd3fc889f0b92f2eaf3cd078c83a18fb10599f1a9adb503dbd0f8fbef24000601b501029db0c8caa906000601af010181dbf2b98706000501a9013cc4bdf8bf05006501a4012701001b01a40117c3010be7024e84a3eca99b0b992885098602aed6b5dabb01b5cdb9e9bd5f909898e32b9ed0e8ad19f8e3d89b08d2f6c88907ffcf99fb07d9de9deb02d59ab3a902c8ca89f901ccdcd1ff7fba9cd5449ef0d51f82b39b12ce9edd09b1d4b304b799cd02c7dceb71b8a96d9ef921d6991ebd91149a8f0cca85068c9d0387eb01d4e56fbb37fd1eb31e0b990a9109e10983038101e701a5694d372321150f0b07050301130be1010301a800230101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,2,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 268 0x10d10200050601cf0100050601bd0100050601b10100050601a1020100001097020510010318080738012f0d0b01010e0510950203000010832000050601f10100050601eb0100050601e50100051f01e302281c78040c1c040f0c07070502010e050fe11400051f01df0100053a01dd0216052f23080619090f0c090201010e050fdb1400051b01d102390701100b170401131b01011701300110050fcf1600052701c30100054401bd021f011c1701170a010707180f0804090301010402010116050fbb1c00051d01b702040c0106011008110714011901011827060412050fb5020300000fa3020100000fa1020301030414110403151803141c0d040403011205023a00430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block21 (.nil))
      35 226 0x12d702290718290403181301080c090c0512d51300051d01ad02100d04010101151b101d0314150601160201120512ab0203000012a1020703070304181404300b1b0a0c010a022f000501890112990201000012950800050601e90100053501e1021401021504111d0c0707320b08040e0502000011dd021c1008300e0701020f051f010e070e0511db0203000011cb3000050601b70100050601b30100050601a301000506019701000506018d0201000011830700050601fb0201000010df020612020444180f080b0d010d09010101100502000010d702012100450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block22 (.nil))
      36 297 0x14fb0200053601e3021b091c18120d0a032f0910010c0514e11200051901bf020a042c14080f09110718020f06020e0514bd0203000014af0201000014a3020d06060a0f17012907170113050c0904100514a1021118130517170101040f1d0d05070e05149f0205000014934e00050601fd0100053301f302090e19105c1f0518170105070c010e0513ef0203000013dd021f2b061b120601320b0605010c2800052001d30100053601b1020203020102012705031901600e1c2b010a01121500051601a702081c1408401404020b01030601010e05020000139917000506019502010000138b021b11083011060117010f0b0214010e0513891a00051f01fd0201000012f90202120604131702182f01021006010e0512f70203000012eb02012200450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,2,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block23 (.nil))
      36 373 0x18eb0201000018b90800050601f50100052f01e302241611211812060c0c020f080c0517e102090905192a0616010104121c0b07040123000501dc0117db0200051c01c902030114210c0862151605180c020f0006018f0117af02010000178d021504011a162b06011602110207100403100517891d00052101fb0201000016f302100418061105021811060906220d0903100516ef1c00051b01db020e020206111f29070e02041b010d010b100516d71600051c01ad0201900f090a020c1105021701150307060c100516a902030000168902040514041b107705021814040e0b0e0502000016813300056701f3020e0a183f03062e0c0202030403010e0515f102040307161a02721505020e0a27010702100504000015eb021b04030216060c073001161a0d0503020101120515e74300051901dd0215040201161a2d0313051410010c0e0515d90203000015c90201000015a1021a030104021206182d032709160101011005159f02033700450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block20 (.nil))
      18 2426 0x20401030e1f021401046013113804011011000a07c7010602e40117cedec1e6c506000602de010a8fbae5abf906000c02d80103afe8f78ed306000602d20102838be188e506000602cc0175e2b7e18b05000502c70136fadea4e305001902c201050498010a02bd01050498010502b80101b2fead9305000607c70184e1b8997fecc4e97fba9cd554be80ed51ade5fd518de3d93dfaa2e13bd4e4b12000050dfb01a0bdb32aceeca32abe89c71c94d5cf1b8fa1ff1b84cbf31ac6d88519c8f49519beec9110f2e6c910a2e199109cadc50c88edeb0bcfd7db0bcb8e9f08ecf2d708c2fc8708bfcedb05d0f7c305b6a0b305b48f970482f9f903eff2c903eeafb502b4fcaf02a9c4df02a8cfd36b000601b90162eff103001b01b601490a9503001a039601f1010ef90246ec9bc5b3cf0a95278109860e95d2a7bdc306b8b186a7cd04dcc68d94c10292e5d7b7ef01a4f09aeea956aecb82f727a0e7f5d917c6f1c6cf07ecfb97c507a1aa89af06fef7e1df02b5e3ade502aaa7f5f501b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908c2fc870482f9f902a9c4df66fee56396f51ec9951ebd9112abf308ab9d068ed102e3df01d5b96bab32e91da3210a95019c001a039601f8010300001de1020009000601e20117d3b1a6eca706000601dc010a91b9d9e5a306000c01d60103b0bdf3a1e106000601d0010283bedee18706000601ca0175f9cdfdc905000501c5013785c6c39105001901c0010503af010a01bb010503af014201b601290a9703001a03c301e0010ef30246fa93f4c4f50a97278309860e98b797a7b106b9d3a1eeff04ddbd87e2bb02939be0cfd501a590d3c9b356bfcaa0ad27a8c4d4c317cbc2e5f507eec0f7a707a2e0f8950780a7eea502b6a0a88702aae2cfb701ba93b1d154ced0df3e86bb9b1c9a9af510f6909308c4d2dd0483dfa302a9ffa567938763aab71ecf971ebd9112afc108acef068feb02e4a501d5e36bab32f31da3210a97019c001a03c301f0010400001801010216040c0c2b0202141d020a020a011218000a0ad1010601f60117dcd6f0f7eb06000601f0010a95b7c2d7f706000c01ea0103b1e7ebc7fd06000601e4010284a4da91cb06000601de0176a7fab6c505000501d901379b96ffed05001901d4010506b3010a01cf010506b3010501ca0101b3e881bd05000606b30185afe7d70180b8818709003d01b6012d01001b01b6011dbf010ee102479684d2e7c10a9b278709860e9e80f6fb8d06bc97d8fde304dfaafcfeaf029487f2ffa101a5d1c4ffc756e1c8db9927b7fe929717d4e5a4c107f1ccb6eb07a5ced5e107838887b102b79a9ccb02abd882bb01badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708c880890485a9f702aaf4b167bbcb63d1bb1edb9b1ebd9112b6dd08b09306929f02e5b101d6b76bab33871da3210a9b019d001a038c01df010300001cdf020009000601d80117f8c7cf9ab706000601d2010aa1b0fdaff306000c01cc0103b5e5d4bad106000601c6010286d6cca39706000601c00177b2ffe1b905000501bb0137dc88b68105006501b601270aa703001a03c301de010eb70247e9d6edcfa50aa7279309860eaede95f6a106c3e4feaa8f04e4f4dcd28b0296ccaa8e8501a79499a28357c7c48bdd27e6aacb9317f0cce0a507faeef5b707ae97eec5078ba8d2d502ba87fa9702aeb89bc701bcb7fcc155d3cfef3ee7feeb1cc6c5a51190dce308d2888d048a89f302add3d568b59764c6c71effa71ebd9112ccb108b9ff0699bb02e8d501d8b36bab33c31da3210aa7019c001a03d601af010400000006000602a50117fd9ab4a099060006029f010aa3aff1e99d06000c02990103b6bad0cddf060006029301028789c9fbb9060006028d0177ca95fdf705000502880137e6f0d4af0500190283010504a0010a01fe010504a0010501f90101b5dec69f05000607e80186e6d6bd0181e88dcd7fba9cd555e49fe152cdf1b1518de3d93ef497a53cca97b53bbda6fd2cf7c7bf2ba2d9ef2d003501c901340aa903001a03f501cf010204170904030a063c0d07020c0f090305010101140547f7cf9ce0cb0aa9279509860eb1c385e08f06c58799f1c104e5ebd7a085029782b3a5eb01a7b4d1fd8d57d8c3a99327ee87a9fd17f59dffcb07fcb4d59907afceddab078cd8df9b02bac4f4b902aef2f58901bcdcc5ef55e49fe13ef497a51ccc8acb119486ad08d3dee3048aef9d02ae8e9b68c9b964da891f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6bab33cd1da3210aa901af001a03e201a701000503e2010604020202131c0f0a150315011a020b070104140000000e0105010315022d170401330606080210280007160102030101171c185f0512020a0e310e000d03c8010601e701188b92e3b1bf06000601e1010aa9accf959b06000c01db0103b8b9c5878906000601d5010288a2c3849f06000601cf01788fd8d3b105000501ca013887a9afb905001901c5010503c8010a01c0010503c8010501bb0101b6c89ac905003d01b6012a01001b01b6011ca1010e930248a1b8aa94bd0aaf279b09860eb9f1d59dd906c8edecc7d704e8d0c789f30298a4ceed9d01a895fc8eab588bc181b528859dc6bb188391ddbd088185f4bf07b3f3a9dd0790e984ed02bbfbe39f02b0a381cf01bdcaa1f956968fb73f98e0d31cdcdabd119e838b08d8e2e5048d9f9b02afbded69869f6594cf1f97af1ebd9112dae908c0c7069ea302eaed01d9db6bab33eb1da3210aaf019d001902c5010e90010300000e050b12052b1302191c0a07010202011017000514012202181613072b1d02020a0801020e0f000c03db010602a70118da929993c10ee9a4c2a5a70acb9a8ae3e512000c02950103c3de83cbf7060006028f01028f859be0e10600060289017b99d2b7cf05000502840139bf95b3c705001901ff0106fc97c8d305000a01fa0102a9b2c2f105000501f50101bb9ef8b701b2b7f4f7018af193850185df9f957fba9cd558b0ddc9558e8899518de3d940e880ad3eb4fdbd3bbda6fd2ea5dbd72ccab5872abe89c71dbaf4c31cafadb344003101bd013601001b01bd011abb010704170f11090106040e071601010e054a8eb6cbbac30ad127bd098606deb3c185a904f8b6ebb78d029fbbeb81e301acbdc09ad55aacb3f5cb2988c692c518d1f6f1c3089ba7d0c107cc9885a307a89ada9302c48881e102b888f3b101c2b881877fba9cd540e880ad1dbaf4c311d6c5f508f5a49b049ad9e502b7a1936bdee167e0b11ffdd11ebd911398970cca8506b2dd02f49301dfa56fbb35951eb3200ad10a9109e10983038101e701a5694d372321150f0b07050301130d9d010301c100190101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1297,1,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 258 0x10d10200050601cf0100050601bf0100050601b10100050601a102010000109702130d0b091c0c0c1104010101181305040c09120510950203000010832400050601f10100050601eb0100050601e50100051f01e3020d181701080f01060f3303010c090e050fe11400051f01df0100053a01dd020b0c19111c031717130e0a0403010e050fdb1400051b01d10218040b0321181204031817040a04070110050fcf1600051d01c30100053601bd02030e2503040c3c1704010e070c050fbb1200051901b7020b0619110c0110190501192504080e050fb5020300000fa5020100000fa1020805062a0304240b012309040902050601021205023600430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1297,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block26 (.nil))
      35 270 0x12d7020e24170b100d0817041c14010c0512d51300051701ad0201131f0b0d0c3804021006010c0512ab0203000012a102150401161a25040b11031a0707070101100502000012990201000012953600050601e90100055001e1022f0318180b0d13050a0c0506010a02010101120502000011dd0201010202010a0b490c0a3f1f4e031501100511db3000051501cd02082c172e0a0a010501010a0511cb0203000011b71600050601b50100050601a301000506019701000506018d0201000011850218060a08130103011813050c0c010e0511830203000010fb0201000010e1021008204417140401110401030c0510df02491903071918090304090a0504000010d702014b00450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1297,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block27 (.nil))
      36 328 0x14fb0200053c01e302191d020f2b070402010b300704030e0514e11400051d01bf020a0b0201250a01181501012d04020f040301120514bd0203000014af0201000014a302201f08371a1a0b0803010a0514a10211050248110202010d041d0409020d011005149f0205000014934e00050601fd0100053501f30207022f010a0e0b06062c0104090d1000057501ef0203000013dd02033006156b0e180c05070a0f0c1500052201d30100053a01b102080d0204011c13010b0123191503090706010101141700051801a702080e1c181716071415020302050a05011005020000139919000506019502010000138b0208020301250b2c0117041208080c0201100513891c00052101fd0201000012f902251e0127082d03010208020503010301100512f70203000012ed023430060e041815010211020202020e0512eb02033700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1297,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block28 (.nil))
      36 430 0x18eb0201000018b90800055201f7022b1402037618021701180a0404020203100517f50203000017e3020b01141706012f0b0c011b0806050301100517e1020d071812050118170b080401011a040301080601140504000017db4d00051c01c9020a021d07303a0907070a030101010e0502000017af02010000178d02160a18300b0b0101110501011b0f0601100517893200051d01fd021c0103180a0b032907150102220601010601120516fb1800051901f5020105110206181811130c210d02010e0516ef1400051b01db0213050a2106012d0201180a0c02090f01100516d71600051d01ad0202081501061c13011107110718091000061d0116a9020300001689020a020a020b2f0a1a01180118020709030301120502000016812200056901f302070a0e080e012e021702061212040201100515f10213173b020b0d17030502070204010101100504000015eb021301050108100b0c191104020b0e1701090e0101140515e74700051701dd02040d1f1002472802010505030c0515d90203000015c90201000015a1020c121a0f08012c030118041402020c0203041205159f02033700450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block25 (.cons rankEight1155Head1249component_11Block24 (.nil)))
      21 1275 0x1dfb02000a952781098601eed5a4ccc6bf4fc78c99c29549c8dba8f59f46ec9bc5b3cf18c2f3e2fcb517cedec1e6c50edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d956aecb82f728e1f5d38917c6f1c6cf0893caddb507ecfb97c502b5e3ade56b000601d101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908c2fc870482f9f902a9c4df66fee56396f51ec9951ebd9112abf308ab9d068ed102e3df01d5b96bab32e91da3260a9544001a01d101fa01000604f601972783098601ef849fead6c54fd6dff8f29749d798a1cce546fa93f4c4f518c7ddb5eef717d3b1a6eca70ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c356bfcaa0ad28e9f8b1d317cbc2e5f508959889f707eec0f7a702b6a0a88766000701d10193b1d154ced0df3e86bb9b1c9a9af510f6909308c4d2dd0483dfa302a9ffa567938763aab71ecf971ebd9112afc108acef068feb02e4a501d5e36bab32f31da3260a9743001a01d101e901000604f6019b2787098601efe296a6f6d14ff687b7d29b49f49292fbf1479684d2e7c118d1b0dbd3fb17dcd6f0f7eb0ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9756e1c8db9928f9fdeee717d4e5a4c10898b2e2fb07f1ccb6eb02b79a9ccb66000601d401badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708c880890485a9f702aaf4b167bbcb63d1bb1edb9b1ebd9112b6dd08b09306929f02e5b101d6b76bab33871da3260a9b44001901d4011dc7010100001ce702000aa72793098601f1fbf9dbd6f550d3fdf3f2a74acaffe7899547e9d6edcfa518eeaacd838717f8c7cf9ab70ef5b394ced106e3f4aca3df04fcbbdc9a9b02a1a6e48bf501adcabc879357c7c48bdd29aa8ea6a317f0cce0a508a282ee8707faeef5b702ba87fa9771000701d101b7fcc155d3cfef3ee7feeb1cc6c5a51190dce313000601d10189f302add3d568b59764c6c71effa71ebd9112ccb108b9ff0699bb02e8d501d8b36bab33c31da3260aa72a001a01d101e601020000000aa92795098601f2aaf4f9e6fb50e3d1d3a2a94ad9bcdfe0db47f7cf9ce0cb18f3949ff5c917fd9ab4a0990ef8a5dff9df06e59ce5e5f104fdb79ffdf502a1def7a1fb01adec94adfd57d8c3a99329b29184ed17f59dffcb08a3d09ac907fcb4d59902bac4f4b96d000601d101bcdcc5ef55e49fe13ef497a51ccc8acb119486ad14000501d1018aef9d02ae8e9b68c9b964da891f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6bab33cd1da3260aa92b001a01d101d701010000000aaf279b098601f3b7e6d4978d5192ccf1b2af4b84f3c9e7ad48a1b8aa94bd1981d198cd8f188b92e3b1bf0f80fdc1fb8906e99692aca70580a9eba98302a387b0e48d01aed19da2bb588bc181b529ca99a0cb188391ddbd08a8b8a08f088185f4bf02bbfbe39f02b4e9b9a101bdcaa1f956968fb73f98e0d31cdcdabd119e838b08e9b4eb048d9f9b02afbded69869f6594cf1f97af1ebd9112dae908c0c7069ea302eaed01d9db6bab33eb1da3260aaf0a9109e10983038101e701a5694d372321150f0b07050301131ca9010100001ac30208151105340201040d0718021003030110051abf0206110601123303110106170c01010103070112051abd020500001a9d0201000019f9020208090303311104140718020c030503100519f70203000019cb022218022a050a0e01300d010802010e0519c7020302c000270101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2104 0xa050602060d191d1823190b01010e00000045010203141918130302230a031304021023000b0ced01a72b8d098613ecd6b4adbb0982ed8c94d506cef291b9e90380f9d9b1c701e6fc9c849178fe82bf8f36ff8ce2c120ffbaeea70affe8fa8d0a95eeff8709ebc1ded503b1faaaad03a3eb9fc701b9fdc98176acfff53bfd84c15800050ce101f492a303000d01c90190a3ad62b5ab2b83a71eab8b12b8a30bddff0692e102e18101d6c91b000601c901210ea703001a01c901a3010100001212062109150318170118050c0104010101121800070b9f01108f02000eb72b9d0986098cf8e8998506d6a5b2e7d90384a8a2ddd701e8fec885817a85abea9f37bcce8db121a4aeeeb70b8c8fcfbd0aa19f939709f6c2c38503b5dfdbdd03a7c0ebd701bbcdcbf177b1b0a53cc08fb157000501ac018786f303000d01ac0191c4dd62b5ab2bb3b71eab8b12ccf30beb8f0699d102e18101d8b91b000801ac01b701001901ac01108e02000602df01c52bab09860995e388dcef06dce29fffeb0387a182f4a501eae0cec5e37afbdffffd37f2b7a2f321c4d4aec50b96f1ba970aab99a4e50a80939aef03b988b6f703aadbdea501bd83ceb378a59acf3cfae8f352000501b30197ccf903000d01b30192d1f762b5ab2bddc51eab8b12def90bf6cd12000801b3018b01000801b301c501001a01b301fd010009048b01f702000ecb2bb109860999c7bb9ec106dfc5bcc1850388c2beb4eb01ebc1bf868d7baebfc0933889bfe2fd21d2bfeecb0b9bbffa990aafbbacab0a84a3c0c103babeb9b903ac8beaeb01bdd1cfbd78d6ece13d93fcfd56000501ac019ed8d703000e01ac018eb962b5ab2befcb1eab8b12e6d70bfbc311000701ac01dae502000801ac01cb01001a01ac01f60100050b93010ecf2bb50986099c8ab29fcd06e1b2a4ecc10389ae90dfef01ec828a86a97bd0a9eaf73898f08dd921dbdceecf0b9ec9cfc50ab2a7b1af0a8783d9cd03bbb7e5e503ad819def01be85d09978f7f8ed3da4dfd953000501ac01a3b5eb03000e01ac01b6e562b5ab2bfbcf1eab8b12ebeb0bfee711000801ac01a101000801ac01cf01001a01ac01f10100050b81010ed12bb70986099dabede09306e2a8d9829f0389e3f9f5b101eca2afc6b77be19f80a938a0c8a38721e0abaed10ba08eba9b0ab3ddb3f10a88b3e69303bbf4bbfb03adbbf7b101be9fd0c77988bef33dad918753000501b301a5e4b503000e01b301cafb62b5ab2c81d11eab8b12eeb50c80b911000801b301bf01000801b301d101001a01b301ef01000905e101eb02000ed52bbb0986099feee4e19f06e495c1addb038acfcca0b501ece2fac6d37c8389ab8d38aff8cde321e9c8aed50ba3988fc70ab6c9b8f50a8b93ff9f03bcede8a703aeb1aab501bed3d1a379a9caff3dbdf3e356000501af01aac1c903000d01af0193f3a762b5ab2c8dd51eab8b12f3c90c83dd12000701af01dbfb02000801af01d501001a01af01ea01000501af01e902000ed72bbd098609a190a0a1e506e58bf5c3b9038b85b5b5f701ed83a086e17c93fec0bf38b7d0e39121ee96eed70ba4dcfa9d0ab7ffbbb70a8cc48be503bdaabebd03aeec83f701beedd1d179ba91853dc6a59156000501a901acf09303000e01a90187bd62b5ab2c93d71eab8b12f6930c85af11000701a901dc9902000601a901200ed703001a01a901e8010200000fdd02000ee12bc7098606e9dbfab08f038d92c3a1c101eea4dbc7a77ce8c8abb938de89cdf722859faee10bacb58fcb0abf8dc8813a000601d601bfd9edab04000601d601bfefd3b77690b5a9080009038301b8d902000e05ca0194ecab62b5ab2cb1e11eab8b1383850c8dc912000701d601ddaf02000801d601e101001a01d601dc010200001601151b19020201102511030c0000002b04010513160218150101012a0501050c0202010102162c000a06bb010eed2bd3098606efa2b3b2c3038fd5baa2cd01efe6bcc7fb7dce87abe5398c9ace8b22a0f6aeed0bb5d28fcf0ac7d1d78d31000601ad01c2c5f2af04000701ad018bd5cb76f0bc9507000801ad0110fde48304000d01ad0195e5af62b5ab2cd5ed1eab8b1392c10c97b512000701ad01dee302000801ad01ed01001a01ad01cf010103000701ad01c902000ef32bd9098606f285cff3dd0390f6f5e39301f0c7ad88a57e80e6ebfb39a3a38e9522aee1eef30bbaa0cfd10acbf3ded334000601ad01c3fbf4f104000601ad01c1d9d6d577a0bfcb08000901ad0184d29d03000e01ad01a1f162b5ab2ce7f31eab8b139a9f0c9cab11000701ad01dfbd02000801ad01f301001a01ad01c801020000010700810fc302000ef92bdf098606f4e8ecb4f7039298b1a3d901f1a89dc8cf7eb3c6ac9139baabce9f22bccdaef90bbeef8fd30ad095e6993e0006019a01c5b1f7b3040006019a01c2a7d7df77d0c381080009019a018bc0b703000d019a0196deb362b5ab2cf9f91eab8b13a1fd0ca1a1120007019a01e097020006019a011f0ef903001a019a01c201020000000f8b2bf1098601f3caef89cd7fcbe4ecd339ffc58ebd22e68fef8b0bccdacfd90adcfbfceb2b0006019a01c9d3fef9040007019a0191dafd78e0cda3070009019a01a08b8503000e019a0193f962b5ab2db08b1eab8b13b9970989cf110007019a01e2a5020008019a018b01001a019a01af010005019a010f8d2bf3098601f3eb94c9db7fdcda82853a879da3eb22eadeaf8d0bce9fbaaf0adeb1ffad06f887a38103ca90d58f02a882b6ab01c4abdbab5bd091833b9a8aef1af4cae111a2afe308bacad903ec8ad702a7a0810198a88f62b5ab2db68d1eab8b13bbe1098ae90688cf02e18101d3e76ef932b71ea11d0f8d0a8b09e10983038101e701a5694d372321150f0b07050301130fad0101019700330101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block31 (.nil))
      26 2014 0x352602050101010c230f07040c00080cab0111c302000dbb2aa109861f90d8d1b4e912d6e8b0ecbf08beddfef791069cf890a49502ea9faaa7db01d9acb2fe9d71eccbbc8333dff3e18d1f86abedbb0aace3f9e909c989f79b09a19cb9910398adfd89038b89bddb56000501bb016fafb9b104001901bb0187e28962b5ab28bebb09000701bb0185b302001101bb01bb01001a01bb01c201000506ac01b302000dc52aab09861fa7e8e9d49712e4d8bfb2c108c585a8b9ef06a1c89590eb02ecacb893a501dacdeebee372c195a6fd3486accbf31f9db4adc50ab4bc8f9709d09883e509a88cf7ef039addabf7038daefda555000601de018297cf03001901de0188c6f762b5ab28dcc509000701de018dcd02000f01de01220dc503001a01de01b2010200000601030202111e0811017719240d0e0000002a041a0512011e0d03021818160101011028000b01de01cd2ab3098612efe5b1b7a908ca8b96bc8706a5a1e5e7e302ee83dce9ad01dbcf84bf9b7384e9fcc534a58da1ab1fafeeadcd0abacfb9ef09d5f08ded09adcdaa87039cd084cf038f99e3ad4b000601de01c4afe703001a01de0197cf62b5ab28f4cd08000701de01949502001101de01cd01001a01de01a5010100000c0f03061218200b04171a020e050314000507af0115010a0d1e12150716041e0809020e0f000b07ad01d32ab9098612f88f86faf708cdefc8fdd906a88582a8fd02efa598a9f301dcaff4ffc573b7c9bcdb34bc95e1b51fbdd9edd30abf9df9f109da9295b309b1ddcfd9039e8687910390c9eff301b1cea0cd70f681f95400090a980192e08703000d01b50189d49162b5ab2986d309000701b501998b02001101b501d301001a01b5019b01010000119302000dd92abf09861380b8dcbec508d1d3fbbfab06aae89eea9702f0c6d3eab901dd90e5bfef73eaa8fcf134d39ea1bf1fcbc5add90ac3ecb9f309deb49cf909b5edf5ab039fbc89d30391f9fcb901b287baff71a7d48b3bad93d562000501b50197f9dd03000e01b50190d362b5ab2998d908000701b5019e8102001101b501d901001a01b5019201020000118902000ddf2ac509861388e2b2829308d5b8ae80fd06adcbbbabb102f1e88faaff01ddf1d68099749d88bd8734eaa6e1c91fd9b0eddf0ac8baf9f509e2d6a4bf09b9fe9afd03a0f28c950393aa88ff01b2d5bc8971d9a69d3bc7948362000501b2019f85bb03000d01b2018acd9562b5ab29aadf09000701b201a2f702001101b201df01001901b201118802000505fc010df12ad7098613a1dfb2ccfd08e0e5c5c5f306b5f590eeff02f5ccc1ecd101e094a7c19775b5a6fdc935afc0a1e72082f3adf10ad6a6b9fb09efbcbb9109c6af8bf303a59493db0397baaed101b4bfbfa772ee9cd33c95958d59000501b501b4a8d503000e01b50182db62b5ab29e0f108000701b501b1d902001101b501f101001a01b501ed0101000010e502000df72add098613aa898890cb08e4c9f887c506b8d8adb09902f6edfdad9701e0f59881c175e886bddf35c6c8e1f12090deedf70adaf4f9fd09f3dec2d709cabfb1c503a6ca969d0398eabb9701b58dc0b1739feee53caf95bb62000501dc01bbb4b303000e01dc01bf9d62b5ab29f2f708000701dc01b6cf02001101dc01f701001a01dc01e40102000019050b0c01181c13011701180c020a01100000000701280801280812011d18010c26000a0788010dfb2ae1098613afcfc192ff08e78cef88d106bac595dbd502f7d9cfd89b01e1b5e381dd7689f0e8c335d5f98ccd2099fbedfb0addfecfa909f6cac7db09cd9fcad103a7c3c2c90399dfee9b01b5c1c18d73c0faf13cc0c0af59000501b901c091c703000e01b901e7c962b5ab29fefb08000701b901b9f302001101b901fb01001a01b901df010100000107008110dd02000dfd2ae3098613b2b2ddd49908e8aeaac99706bbbbc9f1b302f88fb8eddd01e1d688c1eb769ae5fdf535ddd1a1fb209ecaadfd0adfc3b9ff09f880ca9d09cecfd79703a88098df039a9ac7dd01b5dbc1bb73d1c0f73cc995e966000501b201c2c09103000d01b2018cfbdf62b5ab2a84fd09000701b201bbc502001001b2010dfd02001a01b201dc01020000000e892aef098613c38688dbb508eff78fccbb06c18282f3e702fad2afeee901e397e9c2bf7780a4fea1368be2a28f20baa1ae890ae8e0ba830a80c4d9a909d6f0a2bb03aaec9de3039cfae0e901b6f7c3cf74b4e59b3b9a8aef5f000501b201d0d7cd03000d01b2018df4e362b5ab2aa9891eab8b1299ed0bc5b10688cf02e18101d3e71b000801b2018901001a01b201cb01000601b201932af9098613d0f697a1b708f69eb98f9906c5d287e0bd02fcdfbddab301e4b9a5838577d4eee99b36b29b8cf520d1a9ee930af0b8cfb10a87d2e5f309dde0e19903ad9bccd1039fa0a0b301b7f9c5b57587c3b93ba996f558000501b201dcc0bf03000d01b2018ed9d162b5ab2ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b2019301001a01b201bd01000501b2010e9f2b85098613e1c9c2a8d308fde79e92bd06cb98c0e2f102ffa2b4dbbf01e5fb8683d978baade9c736e0ac8d8920ed80ee9f0af9d5cfb50a9096f4ff09e681acbd03b087d1d503a280b9bf01b995c7c975eae7dd3bdbbf891af4cae110ead7fb08bacad903ec8ad702a7a081018fd2d562b5ab2aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d16ef932b71ea1210e9f0a8b09e10983038101e701a5694d372321150f0b070503011310ad010101af00310101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block32 (.nil))
      28 2250 0xccd29b309861d92a6c6dbef11be9790eaa907f9adb6998705ea87daf8e302d38f9288ad01cbbca4b89b6aca9fa3c530b982caab1d88ceaccd09d89a8eef08faeeeced08d5c7878702fea4f9cf02f1ed82ad01e5afe2c958000901e301cfdda703000901e301fbbf8b03000501e3018ccf71dae725f3cd1eab8b16defb0e000701e3019fed02000b01e301cd01001a01e3019d010100002014081705141e101d0312010c000000141018120618090d02180318030c030201011228000a0ab2010cd329b909861da096d5a1f111c6c0e6adf707fd91e8dad905eceaf7b9fd02d4b0cdc8f301cc9d94f8c56afcfee3db30d08b8ab51d96b9ecd309dce8cef108ff90f4b308d9d7acd902ffdafc9102f39d8ef301e69cfdd757000901ba01dfdeb903000901ba01fdedd503000501ba01c9917290f92685d31eab8b16e9e50e000801ba01b301000b01ba01d301001a01ba018f01010000138b02000cd529bb09861da4e6da8ec711c9a482ef9107feb3a49b9f05ede1abcfdb02d4e6b6deb501ccbdbab8d36b8df3f98d30d7e39fe31d9b88acd509deadb9c70980c6f6f508db87b99f038097d2a702f3d7e8b501e6c1b1b160000901b701e589bf03000801b70104fed2c302a7a0817fdda772a2ff268bd51eab8b16edb317000701b801a1f502000b01b801d501001901b801138a02000510c7010cdb29c109861db2d6e8d4c911d1cdd8b2df088297d6dcf105f0c4c890f502d687f29efb01cd9eaaf8fd6bc0d3b9a330eeebdfed1da8f3ecdb09e2fbf9c90984e8febb08df97def10381cdd4e902f587f4fb01e7aeccbf7eeee0b75b000508fa01f58ad103000901b80181818d03000601b80199e972d991269ddb1eab8b16f89d0e000701b801a3bb02000b01b801db01001a01b801fd01000601b801e529cb09861dc9e780f3f711dfbde6f8e10888bf809fcf05f594ccfdcb02d895808ac501cebfe6b9c36c959da49d3195a4cad31dbffcace509ead48ef7098bf78b8508e6889dcf0383fd83d702f7adb4c501e8e4cf8156000901b8018fe1ef03000901b80184f9b303000501b80180fed773b3af26bbe51eab8b178aa30f000701b801a68502000b01b801e501001a01b801e701000601b801f929df09861df887b1b2d311fb9e8484e508958dd3a58b05feb4d6d6f702dcaf9be1d901d182ddbacf6dbeb0fa9131e296a09f1dee8dacf909fa84b9d3099a93a49908f3e99b8b0388dbe1b302fbf8b3d901ebd0d48556000901b801c590ab03000901b8018ce9ff03000501b80182c8b374e7eb26f7f91eab8b17aeaf0f000701b801ab9902000b01b801f901001a01b801bd01010000000cff29e509861e85f7bff8d51283c7d9c8b30898f285e6dd068197f3989102ddd0d7a29f01d1e3cdfaf96df190baa731f99ee0a91dfbf8ecff09fed2f9d5099eb5abdf08f7f9c0dd038a91e3f502fda8c09f01ecbdef937eeee0b73b9a8aef22d591bd69000801bc01058f98c904000601bc0184f5759dfd2789ff1eab8b17b9990e000701b901acdf02000a04d2010cff02001a01b901b101000a0396018329e909861e8f97c9d28112898e92cae7089bb4fce7e9068384dbc3cd02debca9cda301d2a498fb956e92fae58b3288cf8b851e8595ed830a81dccf8109a1a1b0e308fad9d9e9038b8b90a102fe9df3a301e5abc5956be090895a000501dd01e1d38303001201dd01ada15886a327968317c0b50b000701dd01ade302000b01dd018301001a01dd01a901000501dd010301011817011776021906030f0217100000000e03071806343e060d060a1e000b0693018529eb09861e93e7cebed7128bf1af8c81089cd6b8a8af0683fb8fd9ab02def292e2e501d2c4bebba36ea3effabd3290a7a0b31e89e4ad850a83a1b9d709a2d7b3a508fc89e6af038bc7e6b702fed8cce501e5cee1a36bf0d68f3b9a8aef20e6d78562001101b90183c1b75886a3279c8517c4830cca850688cf03aea515000901bc01210d8503001901bc0112a50101000001070081000d9d2a8309861ecba888d6df12ad98859ab908abe882aef7068f8881de9302e3f880e4fd01d5c880bccb6feeedfb9532ecc9a0db1ec192ad9d0a95dbb9df09b3dfd1bd098ccafcf703919ff0bf038498fefd01e8f5b2cb6db79ed766000501bb01a3879d03001201bb01b3bf62b5ab27e49d08000701bb01ece502001101bb019d01001a01bb01f701000504da01f102000da12a8709861ed4c892b08b12b2debe9ced08aeaaf9b0830690f4ea89cf02e4e3d3908101d688cbbce77090d8a5f932fbf9cbb71ecaafada10a98e58f8b09b6cbd6c1098fab96830392999ceb03858eb28101e9bbeae76dd8aae35e000501bb01ad8fa103001201bb01dbeb62b5ab27f0a108000701bb01f08902001101bb01a101001a01bb01f00102000011ed02000da32a8909861ed998979ce112b5c1dade8708afccb4f0c90691eb9e9fad02e599bca5c301d6a8f0fcf570a1cdbbab3383d1e0e51ecefdeda30a9aa9f9e109b881d9830990dba2c90392d5f3810385c98bc301e9df86f56de8f0e93b9a8aef21b293a36c001101e40185f08162b5ab27f6a309000701e401f1db02001101e401a301001a01e401ec010200001c0f0209120e0a06230403181206180110000000101205030f09120617013006060d0e28000a02fa010dad2a9309861ef0a8afbc8f12c3b1e9a48908b5f3deb3a70696bba38c8302e7a6ca918d01d7caacbdbb70f697a6a533aa8acbcb1ee686adad0aa2828f8f09bf8fe5cd0997cbe1a7039585a1ef0387eecb8d52000501bb016ebbcf8704001901bb0186d4ef62b5ab2894ad09000601bb010af9f503001101bb01ad01001a01bb01db0101000011c702000db92a9f09861f8c88ccc89312d48594aba508bdbcc3b6cb069c81dc8eb702e9e9c1929901d98c8dbe8f71dbd6a6d133d89bcbdf1f81ddadb90aab9f8f9309c7d3f4d9099fecaccb0397f1a6f3038acee49901b1cea0cd6f9ef3ab3b9a8aef1af4cae11092e08708bacad903ec8ad702a7a0810187cdf362b5ab28b8b91eab8b1299ed0b83e10688cf02e18101d3e76ef932b71ea1220db90a8b09e10983038101e701a5694d372321150f0b070503011311c6010201be00330101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block33 (.nil))
      35 2830 0x15f502000bd528bb09861afce4a3e3c71097d5e2a2910bc7e1eae1c307add5c3f89f05b2c7a0e0db03eda0cea0c102b9f1ebfdb501bcaadab1d362d3a9a08d2cebd8c8e31af3e8abd508fbf88ec708a5c5d5f5088381969f02e1ecc7a702d6ab87b501d4a7c4b160c0c1ff6b000501c30195c0d503000901c301cc9bc302a7a08175d2a7699fff238ad51eab8b1586b316000701c301989f02000601c301a91ea1240bd506001a01c301f401000604c401db28c109861b8ad4b2a9c9109fffb7e5df0bcddb83a48d07b1b9f6b9f105b5aabda1f503ef9eabe1af02bb93a7bdfb01bd8bcaf1fd638688e0a32d82e188ed1b81d3ebdb0980c6cec908a9e7ddbb088791bbf102e3a2c9e902d7db93fb01d594dfbf60f2949166000501bd01a686db03000901bd01ceca8d02a7a081768ee969d691239cdb1eab8b15919d16000701bd0199f102000501bd013ac71ea1240bdb07001a01bd01df01000504be010be728cd09861ba6b4cfb5cd10b0d2e2ecfb0bd9cdb4a9a107b982dbbd9505baf0f6a4a902bdd69ebf8701becdabf2d163ebc7e0cf2db0f289811b9daaebe70989e3cecd08b2abecc7088fb2879502e68eceed02dabbad8701d6ef95db61d5b8b561000501c401c792e703000901c401d3a7a102a7a0817787ed6ac2b523c0e71eab8b15a6f116000701c4019d9502000601c401831ea1230be706001a01c401b701000811e201159102000bf328d909861bc294ecc1d110c1a68df4970be5bfe5aeb507c0cbc0c0b905c0b7afa6dd02c09995c09301c08f8cf3a564d186e0fb2ddf8389951bb981ebf3099380ced108baeffbd30897d2d2b902e8fad3f102dd9bc69301d8c9cbf762b8dcd965000501bd01e89ef303000901bd01d884b503000501bd0180f16baed923e4f31eab8b15bcc50e000701bd01a0b902000601bd01bf1ea1230bf306001901bd011501000608ff010bfb28e109861bd4d4fff4a910ccb2fff8ff0bedb6dbb1ed07c5d1aec2d105c490fffdd502c1f0ba969b01c190a2f3dd6594dbb6c32dfde3decd1bcbbbebfb099993f9a908c0c885db089d9384d102eaedacc902df86ac9b01d9db9adf62faf4f13b9a8aef20fea6fb69000901bd01db97ed02a7a08178d1c96bf6f123fcfb1eab8b15cafd16000701bd01a2d102000501bd013be71ea1230bfb07001a01bd01f70100060daa018728ed09861bf0b59d80ad10dd86ab809b0bf9a98cb78107cd9a93c5f505c9d7b9808902c4b3b197a701c2d283f4b165fa9ab6ef2eabf4dee11be792ec8709a2b0f9ad08c98c94e708a5b3cff502edd9b1cd02e1e6c5a701dbb5d0fb63de999560000501c0019fb38703000901c001dff58102a7a08179cacd6ce39524a1871eab8b15e0d116000701c001a5f502000601c001a31ea1230c8706001a01c001d3010005038101c302000c8d28f309861bfea5abc6af10e5b080c3e90bffa2a4f9cb07d0fec687c705ccbad5c1a302c5d4ecd7ed01c3b2f4b4db66acf9f7852ec2fd9eeb1bf4feac8d09a6ffb9af08cdae9cad08a9c3f5c702ef8fb48f02e396d1ed01dca2ec8960000901c101aff98d03000901c101e2a3cb03000501c101878f6d99a724b38d1eab8b15ebbb0e000701c101a7c702000601c101c11ea1230c8d06001a01c101c201020300080be4019128f709861c87c5b59fdb10eaf6b9c69d0c839ddffba707d3c1bd88d305cea7bdecdf02c6c0bf82f101c3f3bfb4f766cee4a1e92ed2adc9c71bfe9bac9109aa898edb08d09aa1b108aca48ed302f088e0bb02e48c84f101dcebd3bd5c000901c001bafd9103000901c001e3eda703000501c001afbb6dbdb324bf911eab8b15f2d70e000701c001a8d302000601c001d51ea1230c9106001a01c001b70101000014a702000c9728fd09861c95b5c3e5dd10f3a08f89eb0c8996f8bdf107d7a5efcaa505d18adaadf902c7e1fac3b701c4d4aff5a16781c3e1ff2ee9b689d11c8c86ec9709aed7cedd08d4bca8f708b0b4b4a502f1bee2fd02e5bc91b701ddd8eecb66000901c401cbc39703000901c401e69bf102a7a0817aebfd6df3c524d1971eab8b15fdc116000701c401aaa502000501c4013cf31ea1230c9707001a01c401a6010203000608e301149102000c9f298509861ca7f5d798b510fead818ed30c918deec1a907dcabddccbd05d4e4ab84f102c9b99f99bf01c5d5c5f5d967c598b7c72f8896df891c9ec0ec9f09b4eaf9b508da94b2ff08b5f4e6bd02f3b1bbd502e7a6f7bf01deeabdb361000901bd01e1cb9f03000901bd01e9afa903000501bd01bcd56ebbdd24e99f1eab8b168bf90e000701bd01acbd02000601bd019b1ea1230c9f06001a01bd019001000604b101a3298909861cb195e0f1e11183f3ba91870c9589a9c38507deeed4cdc905d6d193b0ad02caa4f1c4c301c69690f5f567e782e2ab2f97c789e51ca7ddeca309b7f4cee108dd80b88308b8d4ffc902f4aae88102e89caac301dfb3a4e75c000908d701eccfa303000901ba01eaf98502a7a0817be5816edfe924f5a31eab8b16939516000701ba01adc902000601ba01af1ea1230ca306001901ba011485020005079d01f102000cab299109861cc3d5f4a4b9118f80ac95ef07e3f4c2cfe105daaae487a502cbfc969acb01c797a6f6ad68aad7b7f32fb6a7df9d1cba97ecab09be87f9b908e2d8c28b08be95b1e102f69dc0d902ea8790cb01e0c4f3cf5a000901ba0182d7ab03000901ba01ee8cbd03000501ba01b5d96fa881258dab1eab8b16a1cd0e000701ba01afe102000601ba01d71ea1220cab06001a01ba01f00102000013e702000caf299509861cccf5fdfde51194c6e598a307e6b7b9d0ed05dc97ccb2e102cce7e8c5cf01c7d7f1f6c968ccc1e2d72fc5d889f91cc3b4ecaf09c191cee508e5c4c78f08c0f5caed02f796ed8502eafcc3cf01e18ddb8360000901b7018ddbaf03000901b701efd69902a7a0817cde856fcc8d2599af1eab8b16a8e916000701b701b0ed02000501b7013deb1ea1220caf07001a01b701e601000505e3010cbd29a309861ceda69ff6bf11a7fdace0d907efa1da94d705e2d4b9caf302cfe0c8dc9d01c9b9f8b7ab69c2f5f8b52ffbc19fbb1ce3daacbd09cbf3b9bf08efbed8dd08cac6a2d702fabfc89f02ee97b69d01e38cc4f957000901b701b4a9bd03000901b701f5989b02a7a0817deb9f70cab725c3bd1eab8b16c28b16000701b701b4d702000501b7013eb11ea1220cbd07001a01b701c301010000000cc129a709861cf6c6a9cfeb11adc3e5e38d07f1e4d195e305e4c1a1f6af02d0cc9b87a101c9fac3b7c769e4e0a399308af1ca971cecf7acc109cefd8eeb08f2aadde108cda6bbe302fbb8f4cb02ef8ce9a101e3d5acad5d000901bb01bfadc103000901bb01f6e1f703000501bb0193cb70eec325cfc11eab8b16c9a70e000701bb019ce102000b01bb01c101001a01bb01b90101000001070081000cc729ad09861d84b6b895ed11b5edbba6db07f5c983d7b505e7a4beb7c902d1edd6c7e701cadbb3f7f16a97bfe3af30a1fa8aa11cfae2ecc709d3cbceed08f6cce5a708d1b6e1b502fceef78d02f0bcf5e701e4c2c7bb61000801ba0122cff3c704000a01ba0190c102000501ba01d08d71a4d525e1c71eab8b16d4910e000801ba01a701000b01ba01c701001a01ba01ab0101000013a702000cc929af09861d8986bd82c311b8d0d7e7f507f6eabf97fb05e89af2cda702d2a3bfdda901cafbd9b7ff6aa8b4f8e130a9d29fcf1cffb1acc909d590b9c308f882e7e908d2e6edfb02fdabcda302f0f7cfa901e4e6fb957eeee0b73b9a8aef21c5879b1092e08708bacad904f9f5af02a7a0817ee4a371b6db25e7c91eab8b16d7df0cca850688cf039ee901d3e76ef932b71ea1220cc90a8b09e10983038101e701a5694d372321150f0b070503011313a6010201bd00430101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block34 (.nil))
      23 2656 0x1000601f70119f28392a7b30fc4b58afe850b8ca5f5c7df0787e9cae7eb0596e783d4d703d9b7a797f524000601d301029c87cadb9306000601cd0101818f8ad7fd06000501c7013ca0d1e4e505001901c2010503b2010a01bd010506b2010501b80101c592ecaf05000609c90191c781bf018ce8f1fd09003d01a4012d0b9903001a039901e3010bf3024dd689b6f6990b9927ff098602ada398f7f901b4e1f5aeaf5ed7ee9eb12b8583c7ff19e9b5ab9908cde78eb307faf18ab907d9de9deb02d3d0ae9302c8ca89f901cbe3b5a55cd08ccb3b9a8aef1ef0849956000901f501b4c9df02a7a08170f5936582cb21d6991eab8b149a8f0997c10688cf0387eb1f000501f50137fd1ea11e0b9907001a039901f1010300000608130113051402324503181602021204011218000a0697010601de0119fff3a0edb50fccdee0c1d30b929f8e8aa9078bcdfda9bd0599caa095f103dbb584d8e324000601ba01029d9fe99bd506000601b4010181d4a4989b06000501ae013cc0f7a4f305001901a901050380014c01a401280b9f03001a038a01c9010be7024dffd9e2c89f0b9f2885098602aec4d4b8bf01b5c2e5eed95f8acddec72b9c8c888919f7a0eb9f08d2b5ceb507ff9391ff07ddeec3bd02d586b0d502c9fa96bf01ccd0d0b35d81dedd4e000501e60180ca9f03000901e601b6f8a902a7a08171b1d565b8dd21e89f1eab8b14a4f916000701e60189bd02000601e6019b1ea11e0b9f06001a038401e40103000017a7020009000601e8011a92b3b4a08d0fd7ebd2c6bb0b9a96848de10790d3ebabd5059da3f0ece903de87ac84cb02b09bf98ec7029eeae79cad30000601b8010182b0c698c306000501b2013cebfecfdb05001901ad01050397010a01a801050397010501a30101c789b19105003d019e012a0ba703001a03ee01a6010bd5024eb79a9ce0a70ba7288d098601b6c3fbef915fcea2b48f2bbaecddc11a89daeba708d8c8f98d0884eb9c8707e3aef5d502d6f989ad02cbe4fcc701cde29f9b5dc3f6f548000503e80196d2a703000903e801ba8be103000502d00182ad6680f52280a71eab8b14b3b10e000702d0018bd502000602d001c31ea11d0ba706001a03e801d30104000010021c02041406082247010111000b03fc010602bf011a9bd3bdf9b90fddb28bc8ef0b9e91bf8fbd079396e2ace1059f90d998a503dfb0bfdabf02b187cbb9cb029fd0a69cd901b784c6efad0182ded798d73c00050283013d81c2a58f05001901fe010503fc010a01f90102a882b6ab05000501f40101c7cfe9ad01b1cea0cd0193b184dd018ecba6d77eeee0b75de583815adebbc350dde0a344e3d7c542c5a38f3b9a8aef3190ac9f2fc3e29d2aa4f5bd1fa1d6ab1e9fbec11dbd80f91cc2a1ab1af4cae119afe08b12e180cd1292f2a71092e0870db380b70cfb9ae50bc4a0856c002d0198013f0bab03001a039b0195010bcb024ed2fab9ecab0bab289109865ff08cdef32bca9d889d1a92f7ebab08dbd2ceb90887d7a18b07e68f8ee102d7f2b5d902ccdaafcb01ceab86cf5de58381420005028301a1d6ab030009028301bbd5bd030005028301aad966a581228cab1eab8b14bacd0e00070283018ce1020006028301d71ea11c0bab06001a039b01ca010300000815051719130208101b0c0107010301100000000b0603012707022f10032d0a0c26000a04e0010601de011aa0a3c2e68f0fe095a88a890ba08f9cd0ab0794b89deda705a0878dae8303e08589c5b902b1bdb4cf8d02a08385dcef01b7a4ecafbb0182f5dfd8e13c000501a2013d8ca48fe9050019019d0106f887a38105004c0198012801001b019801178d010bc9024ee0eac8b2ad0bad28930986608181f4a52bd1f59dcb1a97c6abad08dd97b98f08898da3cd07e7bf9ba702d8af8bef02cd95898d01cecfbaa95df5c98743000501d401a798ad03000901d401bcbaab03000501d401beef66b7872292ad1eab8b14be9b0e000701d4018da702000601d401e11ea11c0bad06001901d4010bc601030000000bb3289909861aae93d1ac910fe8befdcdd70ba688b592f507989cd0aef905a2eaa9ef9d03e282e786a702b2def08fd302a19ba49db101b885dcefe50183baf998ff60b3e1b4bb3dacc9cff72be8fdddd51aa5b1ebb308e1e5f991088dafab9307ebcfc0f902d9e58eb102cec595d301cfbcd5b75ea79b997f000501ea01b7deb303000901ea01bee8f502a7a08172fbb166ed9922a4b31eab8b14c98516000701ea018ef902000501ea0138ff1ea1270bb307001a01ea01f5010bbf02020000100d0b2c2c0201150301180215020e17000a08ae010bbf28a509861ac9f3eeb8950ff992a8d4f30bb1fae69889079fe5b5b29d05a8b0e2f1d103e5fea2888302b5a1e790df02a3cbe19eb501b9c7bdf0b90184c5ac99bb6199a0b4e72c978edde91ac188ebbf08eb82f9950895f3ba9f07f3f08c9d02dcd193b502d1a5aedf01d1978bd35f8abfbd73000501d001d8eabf03000901d001c3c68902a7a08173f4b567d9bd22c8bf1eab8b14ded916000701d001929d02000601d001bb1ea1260bbf06001a01d001c5010100000107008116a102000bc928af09861ae18486d7c3108782b79af50bbbefb9dcaf07a68cdef4fb05ad80e7dea703e9a5939ee502b7aef4fca902a5c9bedfa301bae8f9b0ff61edea9fe12cbdc7c8cf1ad891abc908f2db8ec3089d81c6e907fae0cafb02df80c2a302d3caeea901d2cd8e955fdd9ddb7a000501e201f4b4c903000901e201c7beaf03000501e201d9a368b3db22e6c91eab8b14f0df0e000701e20194fb02000601e201ed1ea1250bc906001a01e201a0010200001a091702110637101a1305010c000014000803ac019902000bcb28b109861ae5d48bc4991089e5d3dc8f0bbded979d9d07a7ae9ab5c105adf79bf48503e9f9dd89df02b7e4de91eb02a5fc9e9fb901bb899ef18d61fedfb5932cc59fddfd1adcdfebcb08f49ff999089eb7c9ab07fc90d7c102dfbd98b902d485c7eb01d2f1c1ef5fede3e13b9a8aef1ff9f6cb78000901c601c8a39d02a7a08174edb968c5e122eccb1eab8b14f4ad16000701c60195c102000501c60139f71ea1250bcb07001a01c6019801020000168b02000bcf28b509861aeef4959dc5108fac8cdec30bc1e8d29ef907a9f191b6cd05afe4849fc103eba2f0dfd302b8d0b0bcef01bbc9e9f1a962a0c9dff72cd4d088d91ae5fcebcf08f7a9cec508a1a3ceaf07fef0f0cd02e0b6c4e502d4fafaef01d3baa9a3608eefed70000501e00184facf03000901e001c9ecf903000501e00195e568e9ed22f8cf1eab8b14fbc90e000701e00196cd02000601e0018b1ea1240bcf06001a01e0018a010200000315041826050301010e04061701031203011218000701cb01168302000bd128b709861af3c49a8a9b10928fa99fdd0bc3e6afdfe707ab92ccf79305b0dab8b59f03ebf7bacacd02b98699d2b101bbea8fb1b762b1bef5a92cdca89e871aeacbabd108f8eeb99b08a2d9d0f10880a0fd9302e0f39afb02d5b5d4b101d3dedcfd609fb5f33b9a8aef208abcd11092e08708bacad904cad1e702a7a08175a9fb68fbf322fed11eab8b14ff970cca850688cf03979301d3e76ef93a951ea1240bd10a8b09e10983038101e701a5694d372321150f0b07050301131682010201c400270101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block35 (.nil))
      21 2862 0x140404190f06041516021a010e0a0e0901011213000a06d1010601d80117fcf191a7e506000601d2010aa39e99da9906000c01cc0103b6b4ddf3b306000601c60102878685928506000601c00177c8c893eb05000501bb0137e690cdc305006501b6012701001b01b6011cd1010eb70247f6d3b3f7af0aaf279509860eb1aaa3fea306c4fbf98aed04e5e3b6d4e10296fed383cf01a7b2b1e8c957d7acb0d727edc2dbf917f4f4eaaf07fca6f8e507afc2858f0790e984ed02bac0d78502b0a381cf01bcda818355e38c8d3ef3ab811ccbd9af1193e8e908d8e2e5048ae89902afbded68c8856594cf1f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1da3210aaf019d001901ec010ea80103000009031a47011403190e060411000b03b2011ae5020004000601d80118cbc1e3df9b0ee0c188d2dd0ac4f7cfa8e712000c01c60103c1d2c58dcd06000601c001028de4dcd4fb06000601ba017ad0d8d59505000501b501399d8fe3bd05006501b001270ad103001a03c801e4010db90249e2c5ab9dd10ad127b7098606dab4ecd49304f5c0adc69f029e91cef1b101abd7afaab759f6f49ca928f09dc78718c3abaad10896b98e9b07c7d8aff107a89ada9302c2c88ffb02b888f3b101c1c4effd560005029801c1cfff1da9bbd111cc8a9708f5a49b04989ae702b7a1936b9efb67e0b11ffdd11eab8b1398970cca8506b2dd02f49301dfa56ef935951ea1200ad13b001a03c801b201000510ec0102090c010101180b0d1830020b0109010112000000340210160a13030101093f010c22000a0a81010601f10118d9b1f2a59d0ee8eade96ab0acaf0e7ebb112000c01df0103c3d0a2cebb06000601d901028efcfb95bd06000601d3017b95f295b305000501ce0139bdb5a3cb05001901c9010506d1010a01c401050d8a010501bf0101bc88cce10500060d8a018aecf5d104003d01b0012c0ad703001a039a01bf010da1024a8c95d6efd70ad727bd098606de999f95e504f8a3ca87b9029fb38ab1f701acb89feae15aa9d3dcbf2987a6879118d196ead7089b87ce9d07cbfab7b707acaaffe502c3fe92bd02b9b8fff701c2b28b8b56000508bd01e683d91dba81d711d6818108faa89d049ac9b102b8d0e56bdbbd689af7208fd71eab8b13a3810cca8506b6ab02f5e501e0a36ef935b31ea1200ad73b001a039a019f010300000d04020c021f02014815110505120005039a010609d301050391010601d30118e7a280eb9f0ef194b3d9f90ad0ea80adfb12000c01c10103c5ce808fa906000601bb0102909599d5ff06000601b5017bdb8bd5d105006a01b0012601001b01b0011a9b010d9d024ab5e682c1dd0add27c3098606e1fdd1d7b704fb86e6c8d302a0d4c5f2bd01ad9990ab8b5adcb39cd5299eaec79b18df82aadd089fd68e9f07d09cbefd07b0bba5b702c5b494ff02bae98cbd01c39fa6997eeee0b7418ab7b31dcac7dd11dff7eb08ffac9f049cf7fb02ba80b76c97ff68d5bd20a1dd1eab8b13adeb0cca8506b9f902f7b701e1a16ef935d11ea1200add0197001901f3010d8d01030000120202160201491409270201010114000a03b30119ed020004000601dd0118f9e2949df70efca1a5dee10ad8e0f6b1b312000c01cb0103c8a0a7bb9106000601c5010291e097d6d706000601bf017cb7add5f905000501ba013a88e28ec105001901b5010503b0014c01b001280ae503001a03b001ec010cf9024aeda6bcd9e50ae527cb098606e783bfd9cf04fee0b79fcb02a2abeac8c501ae9aa6abc35ba087f29d29bd8f9cd318f1bcaae508a5e9b8f707d5f4c98507b5fbd7cf02c7a6edd702bcd3f2c501c4b0f5817eeee0b73faab0c11de0cfe511a2eaa9660005028001a08bb302a7a0816ce8d762b5ab20b9e51eab8b13bca308eced0688cf02f9cf1f000502800135f91ea1200ae507001a03aa01f60104000011030e27241d0725010404030c0000001a060103051101491403190f05050e24000a0ff7010601dd0119a3b2bfeffd0f959ea6a9cb0aeaccbff99106f2b0d79ec518000601c50103ce99bffddb06000601bf010295a8f3989d06000601b9017e86fa96d305000501b4013ae9d2ceeb05001901af01050389014c01aa012801001b01aa011989010cc7024bea97bfcff70af727dd098605878a8ce39902a6909d8a9701b0bcf7ecc15cb8a6b2df2a82a8dcf1199afeeaf708b3d4f8fd07e2dadfd707c2acc8c502cbc8f59d02c0e4989701c6f8c6ab7eeee0b7409484eb1e92a1f711bfd2e361000501fc01a7979102a7a0816e9e9d62cfe520eff71eab8b13dce108fbcf0688cf02fec51f000501fc0136d31ea11f0af707001a03bd01c4010300000107008118d702000d000602910119bac2d88fab0fa38eb4efcd0af4c193bdb706f8d880e1a318000601f90103d1c0b194bd06000601f3010297a6d0d98b06000601ed017efaa4d78505000501e8013b9fbbe4ad05001901e3010509b9010a01de010509b9010501d90101c1ec9b8705000609b9018f8efd97018abb81857eeee0b70d003d01c1012e0b8103001a039801d6010604060b06120e0503010c000509b70101100e01010d01010218054cafc888ae810b8127e70986058bda91cfef02a89daaf5e101b1deb3ad875d8cf09dd92aa8e1c7d719b287ab8108bbad8eab07e9e8eca107c99d87a302cdf8a48b02c389d7e101c8aec8ed5b89c4835a000501d701adec8103000901d701ab8fb702a7a0816f838b63aa83218e811eab8b13eee70983e90688cf0381a31f000601d701851ea11f0b8106001a038101ab010400001893020009000601d90119daf2fa88850fb6c4fcb8830b82b1a283b90781c2a1a58d18000601c10103d690b6819306000601bb01029a89ed9aa506000601b50101809be097cb06000501af013beae8cfa305006501aa012701001b01aa011892010c8d024d90d8ee988f0b8f27f50986059296fee88102ab968b8caf01b3c0b9ede95e83a4b3b72adecadd9919d2aceb8f08c68ef98507f3e2fdef07d2eddf8d02d1a0ffa502c6a4caaf01caadb2e35bfdaead55000501d401d4ba8f03000901d401b0d1b903000501d40190a564a8ad21b88f1eab8b148889098fa70688cf03858d17000601d401cb1ea11f0b8f06001901d4010c8902000506b0010601d90119e49383e1b10fbc8bb5bab70b86acdd859507848598a69918000601c10103d7b9c9d78706000601bb01029aefac9ad106000601b5010180c9f197df06000501af013c80aca4d705006501aa01270b9303001a03a301ff010c87024dacb98ba4930b9327f90986059483e793bd02ac81ddb7b301b48184ee855ea58ede9b2aedfb87f519dbc9eb9308c998ceb107f6cf82f307d5cdf89902d29aabd102c799fdb301caf69a975c9ebab954000501f901dfbe9303000901f901b29b9503000501f901b8d164ccb921c4931eab8b148fa50992cb11000501f9019901000601f901df1ea11f0b9306001a03b201ff0103000017f7020009000602900119e8e388ce870fbeeed1fbd10b88aabac6830785a6d3e6df0594fa9ba99b03d88e93c28124000601ec01029ba28bdae706000601e6010180e0f9d7e906000501e0013c8b8e8fb105001901db0106f887a38105000a01d60102a882b6ab05000501d10101c4ccb49301b1cea0cd01919380e3018cb6c9e97eeee0b718003d01b9012e01001b01b90117f6010704050104181a04020101010111080d02020202030116054dbaa999ea950b9527fb098602acb7c6ccf501b4a1aaae935eb683f3cd2af5d39da319e098ab9508caddb98707f88585b507d6fe84df02d2d781e702c7d4d6f501cb9acdf15caf80bf3b9a8aef1ee580951092e08708bacad904b3808302a7a08170cce764debf21ca951eab8b1492f309949d0688cf0386df01d3e76ef937e91ea11e0b950a8b09e10983038101e701a5694d372321150f0b07050301130bfb010401bd00270101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,2,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 318 0x10e102100f0401130b1149180c010901020e1200055801df022719081817010c0c180207100c0510dd1200052101cf0100052101c1021408250a1f070101180117010c0b0101100510bf1600053b010501df0110a5020c360208101701181102090801040501010112050200001091021b06010217010f0915020118331005011005108f0203000010813700052301f90201011305110714045c19030907071902110612050ff71800052701f50100050601f10100052101ed0234041c110403090804032c04030e040410050feb1600054301eb0100050601df0100055401d10203040f05041814011802010414180d030401030114050200000fcb021b30010817170101071113040411010410050fc93200051701c50202030824191c011a290204020c050fc3020300000fb1020100000faf02012000430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block37 (.nil))
      35 258 0x12eb0200050601c101000506010501a40112ad0212040217020f01073001111f15040e0512ab0203000012a90202030115041814130101071811070d040305122f0005018701fb02130a03041818041412062b0401040f020103120511f91800054e01f30100050601ef0100052501df020e0d5a05230e1802080511dd021a042213051e3e0d0a020a0504000011c92000052301c502100201011107100816760319180c01020901120511c30203000011b51e00053401a90207282d041502102e0203030201010e11000518019f02100d011504052c1a02040410250902011005020000119502010000118b1f00050601f10201000010e702010900450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block38 (.nil))
      36 266 0x1595020304150a131914010205410201010e05151400067201fd021c1a060f090e1b370b010a0101010e0514fb1400051b01d902100804141829071815030a0407020101100514d71600052101c70100052101bb02030314042604621303051915050c0407100514b91600051d01ab0201000014950203520612101f0108090502010c0514930203000014891e00050601f50100050601eb0100050601c70100050601bd0100053c01af02080d051a1816020b0904290713060e0513ad1400051d01ab02140402100c132a04031c12020c0603020101120513a90203000013a11e00051a01930215021d0b063005010508310c0c05020000138f02010000138102011d00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,2,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block39 (.nil))
      36 299 0x198f020e04040206120a0d01170111071818020b050502140502000018dd021816140612140a30080609020c0518db0203000018970201000018853b00050601fb0100050601e90100052301cf021a0306012609010627020116011405021403120517cb1800051f01ad02010000179b070006018a010e050b2307122a06070e051799020300001793021a040501110502100841051a020a01080301120502000016fb2d00055101cb02212c040318110b0e041904050a040201100516c71600051701a502180504141a1a0231092102050c0516a312000519019d020e1b1b041416022b0502090c01010e05169b02030000168f02010000168702110502160218060c040b0c0201300d0c100516830203000015f93b00050601e50201000015bb02010900450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block36 (.nil))
      15 1950 0x2e021a6f0104051419020904010106051000060eee011a05042708022b19011b0206040d0e000614010505150102151a010e20021301050e0f00101580010601d80117b7c0c8c9db06000601d2010a85c09f8da706000c01cc0103acc08aaf8d06000601c60102818ceccfbb06000601c00174eec8d2d505000501bb0136c4d58cfd05006501b601270a9103001a03a701cb010fb50246a6c1d9dd910a9126f709860e87d9f8ac9d06b285fcc2d304d7f3a88edf0290d7a9c0f101a3cdffa6f755d9ceefe926fa989bc717afdbaa9107e59eb8db079a97dfb106fc97c8d302b3b2cabb02a9b2c2f101b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708bfcedb03feffa702a8cfd36699bb62eff11ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56bab32d51da3210a91019c001a03a701a5010300001c1301041618010118301844040e0a261716000e03a7010601d80117c0e0d2a38706000601d2010a89bbda8f8306000c01cc0103ade99e858106000601c6010281f2abcfe706000601c001759cd9d2e905000501bb0136da98e2b105006501b601270a9503001a03f501a7010f9d0246c2a1f6e9950a9526fb09860e8da0b1aed106b4c8f3c3df04d9e090ba9b0291c2fbebf501a48ecaa79355fbb99acd2789c8c6a317b8f8aa9507e8a88e87079d83e4b506fef7e1df02b4abf6e702aaa7f5f501b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308c2fc870480c98302a9c4df66c1e76396f51ec9951eab8b12abf308ab9d068ed102e3df01d5b96bab32e91da3210a95019c001a03f501930100050bb6010202020102302b052f0130180a0e262f010a011414000a0888010602a60117c5b0d78fdd06000602a0010a8bb9b7cff106000c029a0103aebde7effb0600060294010282a58b8ffd060006028e0175b3e292f305000502890136e4facd8b0500190284010503fc010a01ff010503fc010501fa0101b3a1c9a105000703fc01acea91018085d8f308000503fc019cc3c551bde78f07000503fc01e1dc993be0c38b07000503fc018ef8db2ad79dd12aa4f5bd1c89c1971b94cd851af4cae11abc959d19cdf81e003201b6013901001b01b6011e95010f8b0246d09285af970a9726fd09860e9083cdefeb06b5eaaf84a504dad6c4cff90291f8e581b701a4aeefe7a1568caeafff2791a0dbd117bdc6ea9707e9ecf8dd079eb9e6f70780a7eea502b4e8ccfd02aae2cfb701b9a594cb549cc3c53de1dc991c89c19710ec8dc108c4d2dd0481adf102a9ffa566d5fd63aab71ecf971eab8b12afc108acef068feb02e4a501d5e36bab32f31da3210a97019d001902ae010f8a0103000068060602100a1814041303010116020e0a08060402020201181f0009048f011df3020004000602970117ced0e0e9890600060291010a8fb4f2d1cd06000c028b0103afe6fbc5ef06000602850102838aca90a906000601ff0175e1f3938705000501fa0136fabea2bf05001901f50105048e010a01f00102a882b6ab05000501eb0101b3e881bd01b1cea0cd0184e0eaed0180b881877eeee0b754bdcfd151dde9b350dde0a33df9fed53bf880bf3b9a8aef2ca0a3cf34003501bf01330a9b03001a03dd01f20106020401101e11230e010a0546ebf2a2bb9b0a9b278109860e95ca86f29f06b8ada685b104dcc3acfbb50292e4b7acbb01a4efbae7bd56ae98dae327a0d186ad17c6e3ea9b07ecf6ce8907a1a5ebfb07838887b102b5e1f9a902abd882bb01b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08c880890482f7cd02aaf4b166fea963d1bb1edb9b1eab8b12b6dd08b09306929f02e5b101d6b76bab33871da3210a9b01a5001a03d401f9010400000602030114070147010254060d035617100000000f07030610021803150e040618181801102a000716010315012f021b17011813010202010e0f000c06a4010601dd0117eab0fdf58d06000601d7010a9ba7a3d6e106000c01d10103b3e2b6c7cb06000601cb010285bb8791ad06000601c50176eca693c305000501c00137bb89a2db05001901bb0106f887a38105004c01b6012801001b01b6011d8f010ecb0247bf92f9dfa70aa7278d09860ea69db1f9bb06bff68b88d504e289e5fde90295a7aeadc701a6b19be8915793d7db8f27cee286c117e2baeaa707f693ce8d07a9e9fb87078ba8d2d502b8cdfead02aeb89bc701bbc8b29b55a0f3f53ec2e6891cb5d1a71186cab108d2888d0487d4e102add3d567f7ad64c6c71effa71eab8b12ccb108b9ff0699bb02e8d501d8b36bab33c31da3210aa7019d001a038d01c70103000001070081000a000601d80117ef8182e1e306000601d2010a9da58197cf06000c01cc0103b4b780b2c506000601c6010285ede6d1c306000601c0017783aed3cd05000501bb0137c5eb8db505006501b6012701001b01b6011cff010ec50247cd8388a5a90aa9278f09860ea980cebad506c197c6c99b04e3809a93c70295dd97c38901a6d1c1a89f57a4ccf0c127d6ba9bef17e789aaa907f7d8b8e307ab9ffdc9078cd8df9b02b98ad4c302aef2f58901bbece5f555b1b9fb3ecef7a71cbb93a91189f1ff08d3dee30488b9cf02ae8e9b688bc364da891f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1da3210aa90a8b09e10983038101e701a5694d372321150f0b07050301130ebf010301ba00150101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1291,1,true⟩],1787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 313 0x10e3026b09041305110714180103180c050709010f1500065a01df0210010c29020513052f040d090c0510dd1200052301cf0100052301c10223081d15030c1d05010118110203010d0c01120510bf1800053b010501d50110a5020f0c190d0a16180101012e060507010403011205020000109102010101615301080f01530104050e01011005108f0203000010813700052301f902010413050b23130402012f0103080105070112050ff71800052501f50100050601f10100051f01ed02130c141009171c190b0c010315010e050feb1400053901eb0100050601df0100054c01d102050d03041301041e122e23100c050200000fcb02172e070f051502011013160a05010e050fc92800051901c5020c180c0506011601012f030906080e050fc3020300000fb1020100000faf02012200430101000100
      (by decide) ⟨893, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1291,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block42 (.nil))
      35 270 0x12eb0200050601c101000506010501af0112ad0209040104010d051f18482f01300b0905100512ab0203000012a902070a042e042d0102171a09100c2b0005019801fb0212022311147002380e090a0511f91000051d01f30100054601f102351b2306051a0b010a1208010c0511ef1200054801df020c01010a0e241e36040c01080c0511dd021401091a18301217050209010a020102100504000011c92a00051f01c70209010301161a220921110c0c01030e0511c30203000011b51a00053601a9020601030201150e0b021206581f17231012000618019f021306040f2301180a0904010c2d030b021005020000119502010000118b1f00050601f10201000010e702010900450101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1291,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block43 (.nil))
      36 278 0x15950248181502190b060301020115030a0c02021006011405151a00067801fd0244120c05050212050111070c04070101100514fb1600051d01d90212090401180d010a14041601011719110701120514d71800051f01c70100051f01bb020d010711182a060c200303090d010e0514b91400052101ab0201000014950207071304010b0d0a08641918200f0201100514930203000014892200050601f50100050601eb0100050601c70100050601bd0100053801af0214180a0d1b02081701230d02080f0e0513ad1400051901ab02120e25030818130202141d0a06090e0513a90203000013a11a00051e0193020402011a34141845031404480207030d1005020000138f02010000138102012100450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1291,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block44 (.nil))
      36 308 0x1991020301011a131d30170102070705010212000601940118dd020b16040b193b0231080518db0203000018990201000018851b00051f01fd02150311330e0b1b0a060303010e00054401fb0100052501e90100052501cf02010101011405041214065e1a1814040505060207140517cb1a00051f01ad02010000179b02100e150214051106052a041501010e051799020300001793026b070615071301301305180207030c01100502000016fb3800055101cb021103182c7802240215100a0516c71000051b01a5021e020a080618060c062f19020e060102100516a31600051b019d026a080520101911021b01010f0b0f07011005169b02030000168f020100001689021617074202040b200502070601090e0516830203000015f93b00050601e50201000015bd02010900450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block41 (.cons rankEight1155Head1249component_11Block40 (.nil)))
      23 1472 0x1ed502000a9126f7098601ebde9e91f9bb4eca8a85fde948d58dbf839b46a6c1d9dd91189caf95818917b7c0c8c9db0ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd55d9ceefe928a1edfead17afdbaa910886e2e68907e59eb8db02b3b2cabb6b000601d401b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708bfcedb03feffa702a8cfd36699bb62eff11ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a9144001a01d401d401000501d401b102000a9526fb098601ecbba5d1a1e74ee98cc5e0cd48f1e595e2c746c2a1f6e99518a5f787a0ed17c0e0d2a3870ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef155fbb99acd28b1e0c1a117b8f8aa950889f9d9ed07e8a88e8702b4abf6e76a000701d40180e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308c2fc870480c98302a9c4df66c1e76396f51ec9951eab8b12abf308ab9d068ed102e3df01d5b96bab32e91da3260a9543001a01d401b0010200001e9f02000a9726fd098601ece9e9b0f5fd4ef8cde5d1ff49809181929d46d09285af9718aadb80b0df17c5b0d78fdd0ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb568caeafff28b9d9e2db17bdc6ea97088bc593df07e9ecf8dd02b4e8ccfd70000701d101a594cb549cc3c53de1dc991c89c19710ec8dc108c4d2dd0481adf102a9ffa566d5fd63aab71ecf971eab8b12afc108acef068feb02e4a501d5e36bab32f31da3260a9743001901d1011e9e02000604f6019b2781098601edc6f0f09ea94f97d0a5b4e3499ce8d7f1c946ebf2a2bb9b18b4a2f2d0c317ced0e0e9890ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff56ae98dae328c9cca5cf17c6e3ea9b088edc87c307ecf6ce8902b5e1f9a966000601d101b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08c880890482f7cd02aaf4b166fea963d1bb1edb9b1eab8b12b6dd08b09306929f02e5b101d6b76bab33871da3260a9b44001a01d101fb01010000000aa7278d098601efde87ae97ad4ff4d7e4dd8f49f2efdc8fcd47bf92f9dfa718d0fac9afef17eab0fdf58d0ee3e392b6a906dbf2f18d8704f6cbdbbce3029ed0fb84ad01abfdb09c9b5793d7db8f28f9a3eeab17e2baeaa70898a0e2ef07f693ce8d02b8cdfead6d000701d401c8b29b55a0f3f53ec2e6891cb5d1a71186cab113000501d40187d4e102b196eb67f7ad64c6c71effa71eab8b12ccb108b9ff0699bb02e8d501d8b36bab33c31da3260aa72b001a01d40197010100001d8902000aa9278f098601f08ccb8debc350849984cec14a819bc7bfa347cd8388a5a918d5dec2bfe117ef8182e1e30ee6d2a7f38706dd99e3cbc904f7c68da6ad029f88cbeec301ac9ee0dbf557a4ccf0c129819d8fe517e789aaa90899ec9ce107f7d8b8e302b98ad4c370000601d101bbece5f555b1b9fb3ecef7a71cbb93a91189f1ff14000501d10188b9cf03000501d1018bc364da891f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1da3260aa923001901d1011d8801020000000aaf2795098601f19896ace88550b2dce4a2d74aac9f89cea547f6d3b3f7af18e48aadefb717fcf191a7e50eef9fe8a9a106e18ebb878f04fab5a2e38b02a0afbead8501ad82f29b8357d7acb0d7299988f49317f4f4eaaf089ececab707fca6f8e502bac0d78502b1fcc7f901bcda818355e38c8d3ef3ab811ccbd9af1193e8e908defeb3048ae89902b196eb68c8856594cf1f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1da3260aaf0a8b09e10983038101e701a5694d372321150f0b07050301131cd9010100001aeb0264100202451a1009180216010c051ae9020300001ac70204040226030402010210661616120a020804040714050200001aa10272061106011818080904020116010a0f0212020314051a9f0203000019f302100a04112401110517330c0606010e0519f1020302c0002b0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block47 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block14 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1249component_11Block30 (.cons rankEight1155Head1249component_11Block29 (.nil))))))
      23 1284 0xa952781098601e5eada8288ef4cce9e80d8a546ec9bc5b3cf449cced0dfff17cedec1e6c516deefc5cad50e95d2a7bdc306b8b186a7cd04dcc68d94c10292e5d7b7ef01a4f09aeea95395bcc0a727a0e7f5d916d7a7e2ff07ecfb97c507c7e2cbd502b5e3ade502aaa7f5f501b9eee8a37adebae53dfaa2e11c94d5cf10f2e6c908c2fc870482f9f902a9c4df66fee56396f51ec9951ebd9112abf308ab9d068ed102e3df01d5b96bab32e91da3260a9501b2001a01d401fb010100001deb02000a972783098601e697f6e4bad54cdda7cc93c746fa93f4c4f544aa84fb978517d3b1a6eca716e3aca987d70e98b797a7b106b9d3a1eeff04ddbd87e2bb02939be0cfd501a590d3c9b353a5eb9dbd27a8c4d4c316dbe3888507eec0f7a707c9a182d702b6a0a88702aae2cfb701ba93b1d17a000501d40186bb9b1c9a9af510f6909308c4d2dd0483dfa302a9ffa567938763aab71ecf971ebd9112afc108acef068feb02e4a501d5e36bab32f31da3260a973b001a01d401ea010200001dc902000a9b2787098601e6f2b0a99ea14cfbbae38a8b479684d2e7c144c4f1d0859117dcd6f0f7eb16eca5f081db0e9e80f6fb8d06bc97d8fde304dfaafcfeaf029487f2ffa101a5d1c4ffc753c6c8d7e927b7fe929716e4d9d29107f1ccb6eb07cc9df0db02b79a9ccb02abd882bb01badcc4ad7a000501d1019eec8f1ca5a5c110fce3a708c880890485a9f702aaf4b167bbcb63d1bb1edb9b1ebd9112b6dd08b09306929f02e5b101d6b76bab33871da3260a9b3b001901d1011dc801020000000aa72793098601e981dcf7c9854dd5f4a7edd747e9d6edcfa54595b7cecfb517f8c7cf9ab7178792c4efe70eaede95f6a106c3e4feaa8f04e4f4dcd28b0296ccaa8e8501a79499a28354a8e186ed27e6aacb9316ffbdb0b507faeef5b707d594bae702ba87fa9702aeb89bc701bcb7fcc178000501d101e7feeb1cc6c5a51190dce308d2888d048a89f302add3d568b59764c6c71effa71ebd9112ccb108b9ff0699bb02e8d501d8b36bab33c31da3260aa73b001a01d101e701010000000aa92795098601e9aef9d9faeb4de4fdf3a8f947f7cf9ce0cb45a2edf986bb17fd9ab4a099178bcfa8ace90eb1c385e08f06c58799f1c104e5ebd7a085029782b3a5eb01a7b4d1fd8d54b98fe48327ee87a9fd1783f8d5bb07fcb4d59907d6d2f1e902bac4f4b902aef2f58901bcdcc5ef7adebae53ef497a51ccc8acb119486ad08d3dee3048aef9d02ae8e9b68c9b964da891f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6bab33cd1da3260aa901b7001a01d401d7010100001cab02000aaf279b098601eab6d081909d4e929ad5dadf48a1b8aa94bd45cb90f8abcd188b92e3b1bf179985d2e3ef0eb9f1d59dd906c8edecc7d704e8d0c789f30298a4ceed9d01a895fc8eab54ea9bfbc528859dc6bb1791aac4cd088185f4bf07db8e96ef02bbfbe39f02b0a381cf01bdcaa1f97adebae53f98e0d31cdcdabd119e838b08d8e2e5048d9f9b02afbded69869f6594cf1f97af1ebd9112dae908c0c7069ea302eaed01d9db6bab33eb1da3260aaf0a9109e10983038101e701a5694d372321150f0b07050301131caa010200001ac302050a191701181817130602040406070210051abf02031b150102021473072e0c020406020110051abd020500001a9d0201000019fb0206081e17012607100a011a0c04040102100519f70203000019cd0212081025010a0c13060d090318090d03100519c7020302c300310101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1833,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1966 0x50fdc010eb72b9b0986098b91e7dea706d4fbffa3830383dba2ca8d01e8d0aeacbb79ed9297a537b1ce8acb219de286ad0b89f6828f0a9f9adecd09f6c2c38503b588f4ef03a7c0ebd701bba8b28b7799da873cc08fb153000501af0183d68103000d01af0191a7ef62a1e92bb3b71ea58912ccf30beb8f0699d102e0bb01d8b91b000801af01b701001a01af019301010000108302000ec52ba909860993faa8929506dbb7c88da90386d3b8868701eab28883d17ae3aeefcf37e7acca8121be8192e70b94d5dbcd0aa992f3c70a80939aef03b8b0fbed03aadbdea501bcde90c1788dadb53cfae8f35c000501ac019498e303000e01ac01b4ed62a1e92bddc51ea58912def90bf6cd11000801ac018b01000801ac01c501001901ac011082020006048e01cb2baf09860997ddfaccfb06de9a9e96a70387f4d3c4a901eb92e5a8ff7b9684a7e137feb0c0cf21cbe9f3c90b99a3a6c30aadb48ee90a84a3c0c103b9e6daa303ac8beaeb01bdac828f78bef5db3d93fcfd52000501b3019ba38d03000d01b30192f1a362a1e92befcb1ea58912e6d70bfbc312000701b301dae502000801b301cb01001a01b301fb0100080bd1010ff702000ecf2bb30986099aa0b1c9bf06e086d7c6fb0388e090c39501ebd3a3c1f37bb7e7f7ed388ddde58321d58589b50b9cacade70ab09fcbd50a8783d9cd03badfeec703ad819def01bddff8c378dffb9f3da4dfd957000501af019fffa903000e01af0199c762a1e92bfbcf1ea58912ebeb0bfee711000801af01a101000801af01cf01001a01af01f601000507aa01f502000ed12bb50986099bc1cd87e106e0fcf49fa5038995ef82cb01ebf3c2cead7bc8d9dff33895b4b79d21d9d2d4ab0b9df0f1b90ab1d5aa8b0a88b3e69303bb9cb8d903adbbf7b101bdf9f3dd78f0be813dad91875600060bad01adb702000e01ac01add962a1e92c81d11ea58912eeb50c80b911000801ac01bf01000801ac01d101001a01ac01f401020000000ed52bb90986099e848484a506e2e9adcff9038a81ac81b701ecb480e7a17beabdafff38a4e1dbd121e2edea970ba0f9f8dd0ab4c0e6f70a8b93ff9f03bc95ccfd03aeb1aab501beadea917991c3c53dbdf3e359000501d601a789d303000e01d601d5fd62a1e92c8dd51ea58912f3c90c83dd11000701d601dbfb02000801d601d501001a01d601ef01010000060d0301310609081929070512020e00000014090415061b15093f0c0a010124000d04cd01d72bbb0986099fa59fc2c706e3dfcaa8a3038ab78ac0ed01ecd49ff3db7bfbaf988538acb8adeb21e7bbb58d0ba2bebcaf0ab5f6c5ad0a8cc48be503bcd2978f03aeec83f701bec7e5ab79a286a73dc6a59152000501d001a9b7e103000d01d00193ea8f62a1e92c93d71ea58912f6930c85af12000701d001dc9902000601d001200ed703001a01d001ed01010000170d2e1a221610020a0a0110000502f9010101010b0a07011813031a1818050c081011000b02f701e12bc5098606e8aed9e1f5038cc3e2fdfb01edf5bbb1fd7ccfe8a0a338d2e9c8ed21febfabdb0baa958ec90abd839dbb30000601a901bf8189e904000601a901bfc9cdad7690b5a908000902f701b59ea703000d01a90194cee962a1e92cb1e11ea5891383850c8dc912000701a901ddaf02000801a901e101001a01a901e101000506db01d502000eed2bd1098606edf485f3f1038f8699fabf01efb6f5fcd97db59390c73980f1b689229a90ed9f0bb3b0a4b50ac5c5d3ff34000601ce01c1ecc6d504000601ce01c0e5b0c976f0bc9508000801ce0110fde48304000d01ce0195c7d562a1e92cd5ed1ea5891392c10c97b512000701ce01dee302000801ce01ed01001a01ce01d4010200000f0402124d0201300d0506020c0000000e031307171702031301013018010e24000a05a5010ef32bd7098606f0d6dbfcef0390a7b5b8e101f097d3a2877de7e8c8d93997f5acd722a7f9ce810bb7fdefab0ac9e6efa131000601a601c3a2a58b04000601a601c1b3a29777a0bfcb08000901a60184d29d03000e01a601848b62a1e92ce7f31ea589139a9f0c9cab11000701a601dfbd02000801a601f301001a01a601cd01000502ca010ef92bdd098606f3b9b285ed0391c8d0f78301f0f8b0c7b57e9abe80eb39aef9a3a522b5e2aee30bbccbbaa10ace888ac331000601a401c4d883c104000601a401c28193e577d0c38108000901a4018bc0b703000d01a40196c0c162a1e92cf9f91ea58913a1fd0ca1a112000701a401e09702000601a4011f0ef903001a01a401c70101000001070081000f8b2bef09860395aca3b1e901f39ac8b7bf7fb2bea9a139f485878f22df9cd1890bcab49b830adaebdca9350006019a01c8f99ee3040006019a01c3eae8cf5bb1ecc7080009019a01a08b8503000d019a0197f5e362a1e92db08b1ea58913b9970989cf12000f019a011e0f8b03001a019a01b301010000000f8d2bf1098601f3bae7c3f97fc3b091a739fbdbd9a922e3ea9bff0bcbf8ded50adca1badf06f6d796bb03c9b5e8f502a7c7dce901c484e3e95bbdfbb13b8eac951aef9fdb11a2afe308b8f48303eba98d02a6e5bb019889f562a1e92db68d1ea58913bbe1098ae90687b502e0bb01d3bd6ee332ad1e9b1d0f8d0a8909e10983038101e701a5694d372321150f0b07050301130fb1010100000fa102040820041d030c14040507010c050201b100330101000100
      (by decide) ⟨916, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block48 (.nil))
      30 2221 0x11cd02000db92a9d09861f85f3aeffe112d0abcfb38708bbe5a48bc9069ae3efe6ad02e9a1e1aec301d8e1879bf571c58ffcab33cdfbcfe51efbca96a30aa998dce109c5e1a283099fecaccb0397a0b681038acee49956000601bb0188ebe903001a01bb01b38162a1e928b8b908000701bb0183e102001101bb01b901001a01bb01cc01000501bb01c902000dbb2a9f09861f8ac2beb9b312d38ea5bc8508bd86bfc9eb069bda8cbed702e9d7bfedf901d981a6a8af71d681e4b133d5d2a1ff1f8097e1990aaadda0b309c79780b909a19cb9910397dd8093038b89bddb55000601bb0199aecb03001901bb0187c79362a1e928bebb09000701bb0185b302001101bb01bb01001a01bb01c80102000011b902000dc52aa909861fa1ce8bd9cd12e0fbd3e8fb08c3acc9819506a0a99bf8a902ebe498ab8701daa2c1e6d172aabaeccf33fc83bd811f979bd7e70ab2b3f2cd09cea3d8c709a88cf7ef039a8bf2ed038daefda55b000501b8016febfcb504001a01b801abed62a1e928dcc508000701b8018dcd02001101b801c501001a01b801b801000605d101cd2ab109861fb48ac9c09512ec86ac8cf308c8b1b6fa9d06a4828ed9d102edbb92a8df01dba3be98b972ee828ce7349ade85e91fa9d283bf0ab8c6819509d3fad29f09adcdaa87039bfe9bb5038f99e3ad51000601b201ae87bd03001901b20188fcb562a1e928f4cd09000701b201949502000f01b201220dcd03001a01b201ab01000601b201d32ab7098612f4aeaea7ed08cc9589b58306a6e4e4e2cf02eedcade78101dc849bbde773a0d7c4f934b1e1fcb71fb7bae4a10abd93cc8b09d89bedc109b1ddcfd9039db3f9eb0390c9eff301b1ab84bf70dfcfe35400090a82018fc69d03000e01b201b8eb62a1e92986d308000701b201998b02001101b201d301001a01b201a101010000000dd92abd098612fcd6b0c2e708cff8dbefe906a9c7baebcd02effdc9a5a301dce4f8e39573d3acfd8b34c8e5f3851fc5a3c5830ac1e1978109dcbd88e309b5edf5ab039ee9d8a10391f9fcb901b1e493c5719198893ba1b1975f000501b50194deef03000d01b50189f5a162a1e92998d909000701b5019e8102001101b501d901001a01b5019701010000118f02000ddf2ac309861384feb2dde108d3dcaeaacf06acaa90f4cb02f19ee4e3c501ddc5d688c3748682b59d34dfe9e9d31fd38ca5e50ac6aee1f709e0dea48509b9fe9afd03a09fb6d70393aa88ff01b2b2859371c2e0af3bbbacb162000501b2019be99903000d01b2018ab1d762a1e929aadf09000701b201a2f702001101b201df01001901b201118e020006049c01f12ad50986139df6b9aecf08df87a5db8106b4d2938fc502f582b79eab01dfe7edf8cd759e82ddd335a4f5cdbd1ffcc6c88b0ad497c2d909edc1f5eb09c6af8bf303a4c0d1f90397baaed101b49bd9fd72d7b9a13c899dff58000501b501b1889703000d01b5018be6f962a1e929e0f109000701b501b1d902001101b501f101001a01b501f30101000010eb02000df72adb098613a69ebbc9c908e2eaf895e706b7b4e998c302f6a3d2dccd01e0c8cb9dfb75d0d895e535bbf9c48b208aafa8ed0ad8e58dcf09f1e3918d09cabfb1c503a5f6b0af0398eabb9701b4e9cbcb738981c73ca3999962000501b501b892c103000e01b501a3af62a1e929f2f708000701b501b6cf02001101b501f701001a01b501ea01000504b401e502000dfb2adf098613abe3e7dbc508e5adaf92ab06b9a1a2c99702f78f8fdbb901e18989b6ef75f2bbe5f135cba6e8bf2093cabed90adbee94f309f4cecdf909cd9fcad103a6efc4d30399dfee9b01b59dc1ff73aa878b3cb4c0d55c000501b201bceedd03000e01b201cbd362a1e929fefb08000701b201b9f302001101b201fb01001a01b201e401000507b6010dfd2ae1098613aec6bde4c308e6cecad0cd06ba97bfa1c102f7c4ee9aef01e1a9a8c3a97683adcdf735d2fdbad920989889cf0addb2d8c509f684acaf09cecfd79703a7ac8ee5039a9ac7dd01b5b7bd9973bac9ed3cbd94b359000501cd01bf9ceb03000d01cd018cdfe562a1e92a84fd09000701cd01bbc502001001cd010dfd02001a01cd01e1010100001e020109090918101b051719120105011016000802fe01d102000e892aed098613bf96c29ab708ee95efc69906bfdcebb3bd02fa87a597b301e2eae38e8576e8d8be9b368185a7f520b3e9cb930ae6cdeeb109fec6e2f309d6f0a2bb03aa97cbd1039cfae0e901b6d3a0b5749ddab93b8eac955c000501b501cdb1bf03000d01b5018dd8d162a1e92aa9891ea58912969f0bc5b10687b502e0bb01d3bd1b000801b5018901001a01b501d00102000010c302000e932af7098613cd83f0c7ad08f4bbf8fdc306c4abfaed8f02fc93fdd4c101e48bfecca777bd91c6b936a7b6c2f720caedc1e10aeea4c0cb0a85d3bb8109dde0e19903acc6beab039fa0a0b301b7d588b774f0a8a33ba996f562000501c901d9988503000d01c9018ebdab62a1e92ac7931ea589129ebf0bcdcb068a9502e0bb01d49d1b000801c9019301001a01c901c201020000180204160838050518180c0d0c12000702f30110b302000e9f2b83098613ddd3f4fda108fc839df38f06c9f1a6ff8b02fed6b4d18501e5cdb9978378a2bcb6dd36d5beb09320e6bf83a50af7bfd6b70a8e95f1c509e681acbd03afb1fb9703a280b9bf01b8f0ebd375d3b8ef3bdbbf895d000501b901e7acd903000d01b9018fb69762a1e92aeb9f1ea58912adfb0bd7b7068fa902e0bb01d5d11b000801b9019f01001a01b901b2010200000107008110a902000ea72b8b098613e8decda1990981888bec9706cdca99e0b30380adaecedd01e6ceb5c8eb78e683d6f536f498f8fb20f8f5aefd0afdd1e4ff0a93eceb9d09ebc1ded503b1a4a3df03a3eb9fc701b9d8d8bb7695c3f73bfd84c11aef9fdb10f0e59108b8f48303eba98d02a6e5bb019086df62a1e92b83a71ea58912b8a30bddff0692e102e0bb01d6c96ee332ad1e9b210ea70a8909e10983038101e701a5694d372321150f0b070503011310a8010201bc00390101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block49 (.nil))
      28 2148 0x13a502000ccd29b109861d8cc2ecd79511badba7cdf307f7e3d7e99d05e8f3e2c4d102d2cbf2cddf01cb93f7fbb96ab58e89e730afb4f8e91d82ecc8bf09d6a4989508f98bb79f08d5c7878702fdd992b502f1ed82ad01e582a4d35b000901ba01cfdda703000901ba01fac18902a6e5bb7ef3b571dae725f3cd1ea58916defb16000701ba019fed02000b01ba01cd01001a01ba01a401020000139702000cd329b709861d9ab09b848b11c383a9e8ed07fbc7aaa48305ebd6b8cdcf02d3ed8e8c8101cbf4d5a0e76ae7e3c1f930c6b8efb71d90d5a9a109daf1e38b08fdacd2c108d9d7acd902ff8ef0eb02f39d8ef301e5efaa8d60000901b701dfdeb903000901b701fcef9703000501b701afeb7290f92685d31ea58916e9e50e000801b701b301000b01b701d301001a01b70196010006069001d529b909861d9effaabddd11c5e5fff1eb07fce8c5e2a505ecccd5a5f902d4a2eccbb701cc94f4ada16af8d5a9ff30ce8fc1d11d95a2f49709dcb6a6dd08fee2b0f708db87b99f02ffcbbafd02f3d7e8b501e693d6cb56000901e201e589bf03000801e20104fdd3f102a6e5bb7fc3fd72a2ff268bd51ea58916edb317000701e301a1f502000b01e301d501001a01e3019101000607f2010201030103011d080604010b0006060125060401012f2e0201120b1301200e0007069301138502000cdb29bf09861dacecd8ead311ce8e828ce50880cc989d8b05efafabaef702d5c48889d901ccf5d1d2cf6babaae29130e593b89f1da38bd4f909e183f1d3098383cc9908df97def103818199b302f587f4fb01e780dc857ed5ccad5f000509ac01f58ad103000901bb018081ff03000601bb0180b372d991269ddb1ea58916f89d0e000701bb01a3bb02000b01bb01db01001901bb01138402000501bb01ef02000ce529c909861dc3f8a68aed11dbfbb0b9db0886f2a1d4b505f3febae8c902d7d0e0c6e701ce96ed90f16bffe3eaaf318bc4d3a11dba8fcbc709e8dac3ed098a90a4a708e6889dcf0383b08c8d02f7adb4c501e8b6babb5a000901bb018fe1ef03000901bb0183f9c103000501bb0180e58d73b3af26bbe51ea589178aa30f000701bb01a68502000b01bb01e501001a01bb01ee0102000012c502000cf929dd09861df28fc0cba111f7d68d93c70893beb4c38905fd9cd9dbed02dbea91c18301d0d9a48db56da8d5faeb31d8a789a51de897b8e309f887e8a10998a9d4c308f3e99b8b03888df1c102fbf8b3d901eba1f7a760000901b801c590ab03000901b8018be8c503000601b801aec174e7eb26f7f91ea58917aeaf0e000701b801ab9902000b01b801f901001a01b801c401000507f1010cff29e309861dfffceef89711fffe8faec10897a286fdef05ffffafe4eb02dd8bacffa501d1ba81b2e36ddbabb2fd31efaafff31df68099c509fcd5b397099ccaefe508f7f9c0dd0389c3cff702fda8c09f01ec8efce17ed5ccad3b8eac9522d591bd63000801e401058e96d304000501e40182eaf7759dfd2789ff1ea58917b9990f000701e101acdf02000a04fe010cff02001a01e101b701010000361e021d0103032d030d02040512000508810106030301040312151b70011e2a04030110000c01e2018329e709861e899b8debbb1285c3bbc0bd0899e4bdfab30681ebe995bf02ddf6e9fe9101d1fabfcbd76dfd8f838931fed8a4a71dff9bafb109ffdebabb099fb6acd108fad9d9e9038abce49b02fe9df3a301e5abc5956bcae1935a000501e201e1d38303001201e201939b5886a327968317c0b50b000701e201ade302000b01e2018301001a01e201af0101000004030a2605018103060118121305070e0000006a0905181701062901181601010a0b041029000b068b018529e909861e8dea9da58d1288a691c9bb089b85d9b8d50682e285ede902deacc8bdc701d29aded8916e8e80eb8f3286aef6c11e83e8faa70a81a2fe8d09a0ec8b8708fc89e6af038af9aead02fed8cce501e5cee1a36bdba3f53b8eac9520e6d78562001101b80183a7ad5886a3279c8517c4830cca850687b503aea515000901bb01210d8503001901bb0112ab0101000011ff02000d9d2a8109861ec59fd6d8e512a9c69ab5a308aa94a3a3ed068decde91e102e3b1b6b6cf01d59dd3edc96fd8d6cbd732e2bed0f91ebb8bfdaf0a93d9a9e509b1f0f88f098ccafcf70390d0a885038498fefd01e8f5b2cb6da1c58d65000501bb01a3879d03001201bb01998562a1e927e49d08000701bb01ece502001101bb019d01001a01bb01fe0102000011f702000da12a8509861ecebdf5cc8912af8bc6c79f08acd6daa0b1068fd997c2b502e49cf3b5bb01d5de9286bd6ffaba9be332f1ebf5ad1ec4a7939b0a96e2b18909b4dcb4fb098fab96830391c9bca903858eb28101e9bbeae76dc2cad13b8eac9521ad8fa16c001201b801c1a962a1e927f0a108000701b801f08902001101b801a101001a01b801f601020000000da32a8709861ed38d8585db12b1ee9cd09d08adf7f5ded30690cfb49adf02e4d2d1f4f101d5feb192f7708bac83e932f9c2c7c71ec8f4de910a98a6f4db09b69293b10990dba2c903928686bb0385c98bc358000501e0016dd38db304001901e00185d5bb62a1e927f6a309000701e001f1db02001101e001a301001a01e001f30101000001131d1a54240f21020e08010c00000011011137121206181602130203010e24000a01bf010dad2a9109861eea98d2a5f512bfdbcafd9308b49dff95fd06959ec3d4b102e6dfaab1ff01d79fccd19970dfe58c87339ff3e2c91edff8d4df0a9ffdc6f509bd9eebbf0997cbe1a70394b4f9950387eecb8d01b1ab84bf6ea5db9d3b8eac951aef9fdb108fc69d08b8f48303eba98d02a6e5bb0186ba9562a1e92894ad1ea58912969f0af9f50687b502e0bb01d3bd6ee332ad1e9b220dad0a8909e10983038101e701a5694d372321150f0b070503011311e1010101b5002f0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block50 (.nil))
      30 2234 0x705180513164a300e1f0302021003021000080c9601158102000bfb28df09861bcf96f39bf310c98ddeddc50beb89e89e9f07c491f0f0ab05c384ca9f9702c1b0d0a5b901c0e9fcfcef6580d3dff12df4d4cebf1bc5ffc8d90997aac2f308bef097f9089d9384d102eaa5b2d302df86ac9b01d9b084e562e7a58b3b8eac9520f7e1d96d000901c001daa09f02a6e5bb78b9d36bf6f123fcfb1ea58915cafd16000701c001a2d102000501c0013be71e9b230bfb07001901c001158002000501c001dd02000c8728eb09861beaf1cff5df10d9dde393b90bf6f9ebb2bb07cbd995e5f705c8c9f6b19302c3f387a1fd01c2abb7c7cb65e5fed0952ea2dcbbdb1be1d18a9d09a0c5d8df08c7b2cebd08a5b3cff502ed90efbf02e1e6c5a701db8a8fd963cab5d764000501c00198e79d03000901c001defcbb03000501c001b2bf6ce39524a1871ea58915e0d10e000701c001a5f502000601c001a31e9b230c8706001a01c001dc01000504c101cb02000c8d28f109861bf8defea2d510e285e5aeb30bfcf1ecfcc907cfbce8a0dd05cbacccba9102c594a2e09f01c38c94ecf96698d488a72eb9e0b2a91befb9eaff09a593a3d508cbd3e9df08a9c3f5c702eec6cdf502e396d1ed01dbf7959360000901bd01a9a9ff03000901bd01e1aac902a6e5bb79eef56d99a724b38d1ea58915ebbb16000701bd01a7c702000601bd01c11e9b230c8d06001a01bd01070aca019128f509861c81fd9d95f910e7cb91c0af0c80ecc3adfd07d1ff9f9da105cd9985eae502c5ffdfdf8b01c3ccd385ed66bab7d8b32ec98dd6dd1bf8d580eb09a89caaf908cebfa6cb08aca48ed302efbfe29902e48c84f101dcbfee8f5c000901c401b4abeb03000901c401e2f3fd03000501c40197996dbdb324bf911ea58915f2d70e000701c401a8d302000601c401d51e9b230c9106001a01c401bf010100000107008114af02000c9728fb09861c8feacbc2ef10eff393dba90c86e4c4f88b07d5e2f1d88705cffbdbf3e302c7a0fb9dad01c4adb0ab9b66ed8d90c52ee091cdab1c86bde1cd09ace9f5ef08d2e0c1ed08b0b4b4a502f0f5c0cf02e5bc91b701ddacf3c96a000901c001c4eecd03000901c001e5a28b02a6e5bb7ad3cf6df3c524d1971ea58915fdc116000701c001aaa502000501c0013cf31e9b230c9707001a01c001ae01020000149902000c9f298309861ca2a789a9b710fafdebffa10c8ed9f1daf307dae7dfd18f05d3d4ced58b02c8f7f59b8501c5aeacdd8367b0d4b0dd2efeec96931c98f48da509b2fc84b708d8b7bbc508b5f4e6bd02f2e7e99702e7a6f7bf01debea5c166000901bd01daf2a503000901bd01e8b4f303000501bd01a4976ebbdd24e99f1ea589168bf90e000701bd01acbd02000601bd019b1e9b230c9f06001a01bd0198010006068901a3298709861cabc5a89cdb1180c398919d0c92d4c88ca707ddaa96cdd305d5c18885df02c9e3b299f101c5eeeaf5f767d2b880e92f8e99bac71ca28fa39109b6858bdb08dba2f8b108b8d4ffc902f3e0fdbb02e89caac301df86febd5c000901c001e5f49103000901c001e9fea702a6e5bb7bccbb6edfe924f5a31ea58916939516000701c001adc902000601c001af1e9b230ca306001901c001148d020005068301f902000cab298f09861cbe81e683a3118bcdf0b5950c9ac9f4ef8f07e2af84c6db05d999fae78702cbbaac97c901c6efe7a7df6895ffa1812facf483af1cb4c5cee909bc979aa308e0f9f28908be95b1e102f5d3a68302ea8790cb01e098b0b560000907e001fbf7e903000901d201ed918f03000501d2019d836fa881258dab1ea58916a1cd0e000701d201afe102000601d201d71e9b230cab06001a01d201f80102000001061a1827070218050d03030c020a0110160007068f0113ef02000caf299309861cc7a084f6c71191939cc79107e4f1bbc39f05db86b497db02cca5e996b501c7b0a5c0d368b7e2f18d2fbca1a7e31cbde0e4d509bfa0a1c708e3e5aef508c0f5caed02f6ccbaa702eafcc3cf01e0e189b15b000901ba0186f9d503000901ba01eedac302a6e5bb7cc5a76fcc8d2599af1ea58916a8e916000701ba01b0ed02000501ba013deb1e9b220caf07001a01ba01ee0102000013cb02000cbd29a109861ce7c9f18a8511a4c5f7868307edd9fbf78d05e1c1fd828102cf9dfed2af01c991ff97e969adffc9b72ff1ffe7991cddfff18f09c9fffb8508edddc3ef08cac6a2d702f9f4c1a502ee97b69d01e2dfc0e360000901b701adc08f03000901b701f49bb903000501b701d2a570cab725c3bd1ea58916c28b0e000701b701b4d702000501b7013eb11e9b220cbd07001a01b701ca01020000000cc129a509861cf0e88ffda911aa8ba397ff07f09cb2f3d105e3aeb6b2d502d089bbd19b01c9d2bdb0dd69cfe399c33081ad8bcd1ce79b86fb09cd8982a908f0c980db08cda6bbe302faedd5c902ef8ce9a101e3a899df5d000901ba01b8c1fb03000901ba01f5e4ed02a6e5bb7dfac970eec325cfc11ea58916c9a716000701ba019ce102000b01ba01c101001a01ba01c10101000013b302000cc729ab09861cfed5beaa9f11b2b3a5b2f907f48085aeb705e6918cbbd302d1aad78fbd01cab39ad68b6a82b8d1d53098b1829b1cf583e7dd09d1d6cd9f08f4ea9bfd08d1b6e1b502fca3b3ff02f0bcf5e701e4959f9960000801e30122c984dd04000a01e30192fb02000501e301b6ff71a4d525e1c71ea58916d4910e000801e301a701000b01e301c701001a01e301b2010200000213010416021502011c140d07010301100000000f030d1408190303120546090c010e28000a01be010cc929ad09861d83a4cde3f111b595fbbbf707f5a1a0ecd905e787a993fd02d1e0b5cef301cad3b9e2c56a93aab9db30a087d4b51cf9d1b2d309d39b90f108f69ffab308d2e6edfb02fcdffe9102f0f7cfa901e4b9cbd77ed5ccad3b8eac9521c5879b108fc69d08b8f48304f8f7d502a6e5bb7ecb9171b6db25e7c91ea58916d7df0cca850687b5039ee901d3bd6ee332ad1e9b220cc90a8909e10983038101e701a5694d372321150f0b070503011313ad010101b400330101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block51 (.nil))
      23 2101 0x1000602aa011aa8f6c780eb0fe5adc49a8d0ba3e9d5a4f70796e693aee305a1e4c1b3af03e1a39cb6fd02b2a286baa102a0e1f7bacb01b7e19dbcc70183a0f0bdc560a0d2be993da0b4beed46001901e40106f6d796bb05000a01df0102a7c7dce905000501da0101c8dcd9e501b1ab84bf0193fbd4d7018faff6ff7ed5cc17000501c2015b9ec08b50cddf914586c18f42f49df73b8eac9531a99c9d2fe5a7d52a9cc48f1fb1c0c11eb4ead928003101a201360bb303001a038901ff01040310190e020404030b15080601010110054efae3d582c10bb3289709862be0a5bf971aa096bfc108e087bfeb088be1d0e107ebcfc0f902d9a0c5cb02cec595d301cf93c3ad5e94c1c34c000501e701b1c0c103000901e701bdf6f702a6e5bb72e4cb66ed9922a4b31ea58914c98516000701e7018ef902000501e70138ff1e9b1b0bb307001901e7010bbf0103000003061819182d01021305021303010e15000b05ba01bf28a309861ac4d1a3dad70ff5fdc8d0810bafd9d8b993079eadb8a4af05a7a9edc5ab03e59df2e8b102b4e4bdb6e502a391f88bb701b9a2d887a30184ab8885996185fdaebd2c8eadacb31abbe8818508e9a2d5d70894a487a507f3f08c9d02dc8c82b702d1a5aedf01d0edcea15ef7d28f72000501f301d2c68503000901f301c2d39302a6e5bb73ddb767d9bd22c8bf1ea58914ded916000701f301929d02000601f301bb1e9b260bbf06001a01f301cf01010000152714042f1e2003030401010c000000081404103503230d0a020b020c22000701e701010700810000000bc928ad09861adbdcf0faf11083eaf6fcf70bb9ccb0b4d507a4d3c1dbd905abf8fcfefd03e8c49091c702b6f195f3f302a58fa3a49101bac3f3c5c561dab6b6db2cb4dec7b51ad2ebf7d308f0f9a7f1089bb0dfb307fae0cafb02debaf59102d3caeea901d2a3acd75fca9ff974000501e401ee8ad303000901e401c6cad503000501e401c29168b3db22e6c91ea58914f0df0e000701e40194fb02000601e401ed1e9b250bc906001a01e401a9010100001401051c0d011e1513081a0307070501150008088a0116a302000bcb28af09861ae0ac80b4c31086cdcd85f50bbbc9dbcdaf07a5f4dd99fb05acef99d7a703e998c999e502b7a6f4b3a902a5c1f8dca301bae492d1ff61eba89ee12cbcb599cf1ad7b9c2c908f2bdebc3089ce6bde907fc90d7c102def7bfa302d485c7eb01d2c7d9955fdae2db71000501d701f3cbc903000901d701c7afaf03000501d701d6a368c5e122eccb1ea58914f4ad0e000701d70195c102000501d70139f71e9b250bcb07001a01d701a2010200000e06300e6a152b0604170a10000b089601cf28b309861ae9ca9fa7e7108c92f997f10bbfc4b1fee307a8b79496bf05aedbd387fb03eac1bbaaa102b892b1b29501bba4d0eaf3628d8beeed2ccbe2be831ae0d4d8b508f5c6f2e7089fd1fad507fef0f0cd02dff0d3c702d4fafaef01d390b2915ffbe89f3b8eac951ffecdb56e000901c601c8f8e302a6e5bb74fec768e9ed22f8cf1ea58914fbc916000701c60196cd02000601c6018b1e9b240bcf06001a01c6019301010000168d02000bd128b509861aee99aee1b9108ef5cfa0ef0bc1c1dd97bd07a9d8afd4e105afd1efe0a503eb95f4b2bf02b8c88ff1cb01bbc4eff7ad629dfdd6f32cd3b9909d1ae5a2a3ab08f78bb6b908a187d98b0880a0fd9302e0ad9dd902d5b5d4b101d3b4decf608cab8170000501c601848eab03000901c601c9ddbd03000501c60192d968fbf322fed11ea58914ff970e000701c601979302000601c601951e9b240bd106001901c601168c0102000015ff02000bd528b909861af7b7cdd4dd1094bafbb2eb0bc5bcb3c8f107ac9ae6d1a505b1bea990f903ecbee6c2fb02b9b3ccf0b701bc85ae90a162bfe1a6ff2ce2e6b4d11aeebdb99708fa94bddd08a3f395f7088381969f02e1a6b1fd02d6ab87b501d3fdb7cb60adb0c571000501c3018f909703000901c301cba6f103000501c301bafd699fff238ad51ea5891586b30e000701c301989f02000601c301a91e9b240bd506001a01c301fe01020000000bdb28bf09861b85a4fc81d3109ce2fdcde50bcbb4b592ff07affeb98c8b05b4a0ff99f703eebc91dbd502bad4e8aed901bce68bb5cf62f2b6df912cf9eaab9f1afca699f908fee288d308a894b199088791bbf102e2dc90b302d7db93fb01d4eabd8560def8eb6d000501d8019fd2f903000901d801cdd4ff02a6e5bb75f7b369d691239cdb1ea58915919d16000701d80199f102000501d8013ac71e9b240bdb07001a01d801e9010100000201010231780f0813060513020a0814000901ea0115c102000be728cb09861ba0ffd8dbbf10adb38283d90bd7a4b8a79b07b7c5de81d705b9e6ababf302bd979fab9d01bea7c680ab63d7e1cfb52da7f298bb1b97f7dbbd0987fd9ebf08b0d6e7dd088fb2879502e5c7cd9f02dabbad8701d6c4c7f961c289b765000501e901c0d8bd03000901e901d2b19b02a6e5bb76f09f6ac2b523c0e71ea58915a6f116000701e9019d9502000601e901831e9b230be706001a01e901c0010200000822160a2b0401300508040203030e000000630b07030a1d071a17131d010f0104051028000a01c4010bf328d709861bbcdab5b5ab10be8386b9cd0be394bbbbb707bf8d82f7a305bfabd7bdef02bfd9d6a7e101bfe980cb8764bd8cbfd92dd5fa85d71bb3c99d81099198b4ab08b9999ea10897d2d2b902e8b38a8b02dd9bc69301d89ed2ed62a59a833b8eac9520e1de81108fc69d08b8f48304d78db702a6e5bb77e98b6baed923e4f31ea58915bcc50cca850687b503a0b901d3bd6ee33bbf1e9b230bf30a8909e10983038101e701a5694d372321150f0b07050301131599010101ba00250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block52 (.nil))
      25 2962 0xe0205051503181813020b101a15010110000b03bb010601e20118f4e8ecb8ed0ef9a5a7bbdb0ad6d1c0e1c112000c01d00103c7c5eaf5eb06000601ca010291a9f3ad8d06000601c4017c9ed7abe305000501bf0139fda09cfb05001901ba010503bb010a01b5010503bb014201b001290ae503001a03bb01f9010cff024adebac5aac70ae527c9098606e5d6e3b2b504fde1e2bec902a1f2a190e701adf7e0d6f15b8dfbe4af29b4f2b9a118ecc4d5c708a496f1ed07d4b1eea707b5fbd7cf02c6e5fa8d02bcd3f2c501c489fcbb7ed5ccad3faab0c11ddadcc711a2eaa9660005028b019f9fc102a6e5bb6cd38d62a1e920b9e51ea58913bca308eced0687b502f9cf1f0005028b0135f91e9b200ae507001a03b501fc01030000020217010c0c051002010608240b0b1400051bdd010a0402020118187811041809120c07061011000a1eda010601e201199eb0f7bfcf0f929dae8cc90ae8b9c5bfeb06f181dae2e718000601ca0103cdbdecbff906000601c4010294f1f4a6af06000601be017dedfad7a105000501b9013addfdc2a905001901b401050688010a01af010509a6014201aa012901001b01aa011995010ccd024bdb92e6beed0af727db0986058689e4d9c302a5d5f3cbcd01b099f8c6fb5ca5fc8ce529f9fe9d8b1995fef7ed08b1ffd2cf07e195c08d07c2acc8c502cb8795af02c0e4989701c6d18ce95aa4eec755000501d6018ca4ed03000901d601a6a9eb03000501d60188af62cfe520eff71ea58913dce108fbcf0687b502fec517000501d60136d31e9b1f0af707001a038001ca0103000018e3020009000601d80119b5bcc4dfe90fa08adcb9bf0af2ac9dbbad06f7a7e49a9118000601c00103d0e489e98f06000601ba010296ef9fbf8906000601b4017ee18ea8a705000501af013b93dc81df05006501aa01270b8103001a038301e2010cbd024ca0b5ce9fbb0b8127e50986058ad8f4939502a7e2cc88db01b1bb94859d5cfab595832aa0afb88d19ad82eebb08b9d6a4e907e8a2989b07c99d87a302cdb6888902c389d7e101c886eb9f5af7bcb154000501d901a7e9bb03000901d901aaa1ad02a6e5bb6eed8963aa83218e811ea58913eee70983e90687b50381a31f000601d901851e9b1f0b8106001a038301b101000506ab010601de0119d5e6b0f3a70fb3bdb6f8b10b8099cbe8a3078090a4cdff18000601c60103d5b399a2e106000601c0010299d1f5c88706000601ba01018082a9e6c906000501b4013bdef9f49105001901af0105039e014c01aa01280b8f03001a03a8019d010c91024d81b392d9f50b8f27f30986059194bcfdbb02aadae1c4d501b39ceddcb35df0d1edad2ad68df7c319cda1faf508c4b5fea707f29aad9507d2eddf8d02d0de8f8702c6a4caaf01ca85a2d15beb8fdf54000501fe01ceaff503000901fe01afe2a302a6e5bb6ffa8764a8ad21b88f1ea589148889098fa70687b503858d1f000601fe01cb1e9b1f0b8f06001a03a8018e010300001210021619010e0a0e09011816020d0c15000812bb01188b020004000601e80119df84cfe6cb0fb982e38aad0b8494a299d70782d2dbcac318000601d00103d6dc8bb39d06000601ca01029ab7a0b8ab06000601c4010180b0b1d3e506000501be013bf4b9a78d05001901b901050bf8010a01b401050ef2010501af0101c4a9988505003d01aa012a0b9303001a02fe018a01000502fe019d8defb3e10b9327f70986059380f6ae8f02abc69ec3c101b3ddabf5a75e92b5bdb92ae5bb9bf719d6bd90e108c7bf85cb07f585ea8107d5cdf89902d1d7a3ab02c799fdb301cacdfbcd5c8c95a34e000501d401d9b1e103000901d401b1abd703000501d401a2ab64ccb921c4931ea589148fa50992cb11000501d4019901000601d401df1e9b1f0b9306001a02f8018501000508eb010601d90119e3d3dfa09d0fbbe5b993ab0b8691cdb2b10783f3f788e50593f79386b903d7b0c4bbbb24000601b501029ae9f5f0bd06000601af010180c7b5cab306000501a9013bff9980cb05006501a4012701001b01a4011881010c87024daafb9de0d70b9527f9098602abfbfd82f701b3fdcb81e15ea3a7a5bf2aed91ee9119db8adbd708c983c99d07f6bbc8b707d6fe84df02d293edbd02c7d4d6f501caf2a88b5c9cd8854f000501d401def2d703000901d401b290b103000501d401b6bd64debf21ca951ea5891492f309949d0687b50386df17000601d401e91e9b1e0b9506001901d4010c80010300000007000601d90119ecf1fe93c10fc1aae5a5a70b8a8ca3e3e50786b6ae85a90595e3ccb78d03d8d9b6cbf724000601b501029bcfa0e0e106000601af010180f5bdb7cf06000501a9013c94d8b3c705006501a401270b9903001a02fb01ef010bfb024dc6d5fabac30b9927fd098602ace7ba81e301b4be899ad55ec58af5cb2afcbf92c519e4a5f1c308cc8cd0c107f9a785a307d9de9deb02d38d81e102c8ca89f901cbbb81875cbdddc94e000501d701e9f4c303000901d701b3d9e502a6e5bb70dee16582cb21d6991ea589149a8f0997c10687b50387eb1f000501d70137fd1e9b1e0b9907001a02fb01f701000505f201d5020003000601d90119fadfacc0b70fc9d2e7c0a10b9084a5adf3078a9a80c08f0598c6a2c08b03dad6e1e4d124000601b501029ce7a1899706000601af010181bac99bb906000501a9013cb4f7c08105006501a401270b9f03001a02fd01d4010bf3024df09e85c1a50b9f2883098602ae88d5c08501b59ee6c0835ef7e0addd2b93c3899319f28ed2a508d0da9bb707fdc8a0c507ddeec3bd02d4c2e09702c9fa96bf01cca886c15cefa5ef3b8eac951efab7a556000901d901b687f303000501d9019b9765b8dd21e89f1ea58914a4f9099cb70687b50389bd17000601d9019b1e9b1e0b9f06001a02f701ea01000509b6010601de011a8d9beaa6ff0fd4ddbfe4990b97f9d290db078f9eeeb997059c9f95a1b303dda8c685c902afdfcfbddd029eb1f6e9df30000601ae01018296d8f5f106000501a8013cdff6a5f905001901a3010502fa014c019e01280ba703001a039b01b1010bdb024ea7d3bef4fd0ba7288b098601b69fe2f1eb5fbba7cdf52bb29dd1fb1a84c4fdfd08d6eca9ff08839f9a9d07e3aef5d502d6b588df02cbe4fcc701cdb9b8b95db1b0f748000501fd0190bafd03000901fd01b99adb02a6e5bb71ebdf6680f52280a71ea58914b3b116000701fd018bd502000601fd01c31e9b1d0ba706001a039b01d80103000017a1020009000601ff011a96ba899aa30fdaa2ebf6950b9bf4a8c28f0791e1a5b5db059e8bced28703ded1b8968502b0cb8cbcc9029f97a1da8330000601cf010182c4e0e38d06000501c9013cf5b5d8f505001901c4010503cb010a01bf0102a7c7dce905000501ba0101c7cfe9ad01b1ab84bf019393e7ef018ecba6d77ed5ccad5dd2b6bb5adebbc3200039019e012f0bab03001a03aa01a0010bd1024ec3ae9bcee90bab288f098601b6e0a18adf5fdd8b9e812bc1caf6af1a8de093e908d9f5b1a308868ad78907e68f8ee102d7ae9d8302ccdaafcb01ce8291b55dd2b6bb480005028c019bbce9030009028c01bae48f030005028c01948366a581228cab1ea58914bacd0e0007028c018ce1020006028c01d71e9b1d0bab06001a03a401d0010400001303020f070218451b02021001010201101600061a0103131d2b0301010e09010b0d0e09021010000902fb011799020004000601de011a9b8998d3f50fdd85c1ff930b9df1d3dae9079382c0f3fd059f81ebaab103dfa5f19ea302b180eafbff029fc9f7929501b780c097990182dbe4d9db3c000501a2013d8095b2b3050019019d0106f6d796bb05004c0198012801001b0198011798010bcf024ed19bc9fbdf0bad289109865fedfd86872bc9a1c8c91a92addedf08dbb9f4f50887c0b5bf07e7bf9ba702d7eae79502cd95898d01cea6bdf35de2f99d3b8eac951fa0fddf108fc69d08b8f48304bbc8e902a6e5bb72a89566b7872292ad1ea58914be9b0cca850687b5038da701d3bd6ee338e11e9b1c0bad0a8909e10983038101e701a5694d372321150f0b07050301130bcc0104019c00290101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block53 (.nil))
      24 2973 0x1000601d80117b2ede3c3f906000601d2010a83c1aad3fd06000c01cc0103abeb8e9bff06000601c6010280d9eef79906000601c00174d7b2b69705000501bb0136b9eceecf05006501b601270a9103001a03ce01dd010fb5024698c9aacbeb0a9126f509860e84f588c2af06b0e3e0fba104d6fcadc0e50290a1a0a98b01a3adc6cbed55c8cfd2b326f2bbbcdd17ab8a8aeb07e3d8d8f90798e0f0cb06fc97c8d302b2f5d09902a9b2c2f101b893b08f53daa1c13db190851bf3b5eb10deed8d08bfcedb03fe99fd02a8cfd366859962eff11ebd911ea58912a4d708a7f9068c9d02e2d301d4e56bab32d51da3210a91019c001a03ce01ae0103000000060006029d0117bc8c82b79d0600060297010a87bc8185b106000c02910103ad9480acbb060006028b010281bf99e7bd0600060285017585baa3b305000502800136cfaca1cb05001901fb01050ab5010a01f601050ab5010501f10101b2fead930500060ab50183f8cfd17fecc4e97ed5ccad53fba78551ade5fd50cddf913dc9add93bd4e4b13b8eac952bfdc59b2aceeca32a9cc48f1bfeb7d71b8fa1ff1aef9fdb3c003101b601370a9503001a03a301b901000503a301b4a487a5d70a9526f909860e8abab4d4ab06b3a697f7e504d8e8e6f1b902918cdda7f701a3ee84e4e155eab3a2bf2781e8e19117b4a5a0d707e6e1e09d079bccadb706fef7e1df02b3eee4bd02aaa7f5f501b8dc898b53fba7853dc9add91bfeb7d710e5bb8108c2fc8703ffe3b102a9c4df66adbd6396f51ec9951ea58912abf308ab9d068ed102e3df01d5b96bab32e91da3210a950196001a03a3019c010300000608220f1603141b190d0104020202011016000a14a0010601d80117c0db91f0ef06000601d2010a89b9ac9e8b06000c01cc0103ade8b9b4d906000601c6010281f1ef9fcf06000601c001759cbe9a8105000501bb0136da8bfb8905006501b601270a9703001a03c101a7010f9d0246c291b5d2cd0a9726fb09860e8d9d8adda906b4c7b3b68704d9df83c9e30291c2bbe7ad01a48ea3f19b55fba58ac52789bfb3ab17b8f2ebcd07e8a6a3ef079d828bed0780a7eea502b4abaecf02aae2cfb701b980b5c9548be9e73dd5bcc31c83f8cd10e8e1fb08c4d2dd0480c88b02a9ffa566c1cf63aab71ecf971ea58912afc108acef068feb02e4a501d5e36bab32f31da3210a97019c001a03c10193010300001502331601012e02070904020201130007150103180f0502030e0701a104060e0b0e0000001200060d82010806db011e85020004000601d80117c9f9b0e49306000601d2010a8db482cfbf06000c01cc0103af91abc59506000601c6010282d79a8ff306000601c00175cac6879d05000501bb0136efcbae8505006501b6012701001b01b6011e84010f8b0246ddec92acb90a9b26ff09860e92e2b6efa506b789eab2cb04dbcbbcfab70292adf8e69901a4cee28a8f569d88dad12798ecd7df17c28e81b907ebafab93079fedc8d907838887b102b5a4c2f302abd882bb01b9c98ec554acefab3dedda971c8efab910efafef08c88089048291bf02aaf4b166e9f363d1bb1edb9b1ea58912b6dd08b09306929f02e5b101d6b76bab33871da3210a9b019d00190280010f82010400001da102000a000602820117e5d48dbdff06000601fc010a99a485e3db06000c01f60103b38c81f6c906000601f0010285879ae0df06000601ea0176d4ddcef105000501e50137b089c6f905001901e0010503d0010a01db010509eb010501d60101b5bbaa9105000609eb0185e2a4bb0181cef908000510e901558ffff752bdf09f50cddf910c003901b601300aa703001a03ab01a0010ed10247b0fca8b9fd0aa7278b09860ea3b2bba59906bed18fa89704e190e98cb30294f0afe2dd01a6909cd4eb5782b3caf527c6f4c4fb17dddfc2fd07f4cac0ff07a8afff9d078ba8d2d502b88fffdf02aeb89bc701bba399b9558ffff73eb6b3931caffffd118399cb08d2888d0486eddb02add3d567e2df64c6c71effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31da3210aa7019c001a03ab01d0010400000e071704130517011602280802140201101600090a86011d91020004000601dd0117eaa39cf7d106000601d7010a9ba1b0fcb506000c01d10103b3e0bafee706000601cb010285b9f098f106000601c50176ebe1c5bf05000501c00137bae9a0b705001901bb0105069b014c01b6012801001b01b6011d90010ecb0247bee9d6e6f30aa9278d09860ea69591ae9706bff2aae6b904e28785e4dd0295a68ea29301a6b0bbe1a55793a5b2fb27cecb979517e2ad8df307f68f84d107a9e5ddd3078cd8df9b02b8ccc9f102aef2f58901bbc7c5f755a0c2d93ec2c1fd1cb5c0f31186c0c508d3dee30487d2b502ae8e9b67f6f164da891f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1da3210aa9019d001a038901c80100050dac010601d80117f890cba4c706000601d2010aa199b2c6c306000c01cc0103b5dde697c106000601c6010286d1f0c1a706000601c00177b0eda9a905000501bb0137db88acf105006501b6012701001b01b6011ce1010eb70247e8b1e1edd50aaf279309860eaebd93c99106c3d5fda19f04e4e9dbeddb0296c7a9e0b501a7919986d357c5faeb8d27e5cf8de317f095eed507fadccfc707ae86f8f50790e984ed02ba82a8a702b0a381cf01bcb4cbb155d28aff3ee6eebb1cc683d51190b5b308d8e2e5048a80c302afbded68b3a76594cf1f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1da3210aaf019d00190291010eb002000506ef010700810004000602a10118c6d1d1f8b90eddcacae1ef0ac2ec90eabd12000c028f0103c0f9b0a3bf060006028901028daf9cfbd90600060283017ab8b089d705000501fe013991e39e8f05001901f90106f6d796bb05000a01f40102a7c7dce905000501ef0101bb9ef8b701b1ab84bf018a83bfdd0185df9f957ed5ccad57eafa81558e889950cddf9140b4eac53eb4fdbd3b8eac952e81959f2ccab58738003501bf01340ad103001a03ae01f30104172009022301040201030401010101100549d3f4f5e9ab0ad127b5098606d98ad0c3e104f4c3c3cba5029dd8f096cb01abb5a9daad59e589d3f328e890839d18bebce8ab0894e9cdb907c698be8b07a89ada9302c28894d902b888f3b101c19ebfcf65000501ef01b4eac51da3d3ab11c8cbcd08f5a49b0497b0bd02b7a1936b89d967e0b11ffdd11ea5891398970cca8506b2dd02f49301dfa56ee335951e9b200ad13b001a039f01b901030000040101020809091701120613021b1a1204011218000a03af010601d80118d4bf80a5af0ee5f2ccfce90ac8e492b4cb12000c01c60103c2f6dbbc9906000601c001028ec79da48f06000601ba017afdbbedc105000501b50139b282aac905006501b001270ad703001a03b401cd010dad0249fdbd80f08d0ad727bb098606dceea2fec704f7a699d4a3029efa8bd4ed01ac9686ffdb5a97df8c8528ff93f9eb18cca5c98d0899b798af07cab9d9ad07acaaffe502c3bdf38f02b9b8fff701c28bc5897ed5ccad40d997831db4968d11d2c0bb08faa89d0499decb02b8d0e56bc68f689af7208fd71ea58913a3810cca8506b6ab02f5e501e0a36ee335b31e9b200ad70196001a03b401a601030000011c18181516020317030f050212000714010e020202021816041805210634010e0f000b038f011aa9020004000601d80118e2acaed2a50eee9acf97e30acedc93fed912000c01c60103c4f486d4f306000601c001028fdf9dccc506000601ba017bc2c7d1ab05000501b50139d2a1b78305006501b0012701001b01b0011aa8010d9d024aa7858bf6ef0add27c1098606e0d1f5b9ad04fa88efdda102a09ba7938f01acf6e4a5895acab4c497299697f0b918da8ea9ef089e84e3a507cedaf4cf07b0bba5b702c4f3d1c502bae98cbd01c2f8cac37ed5ccad3efbb5d91dc4d8ef1196838108b8f483049c8cd902a6e5bb6c82c562a1e920a1dd1ea58913adeb08e6a50687b502f7b701d3bd6ee335d11e9b200add0a8909e10983038101e701a5694d372321150f0b07050301130d94010401b400250101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 316 0x10d30210060208090817011008130301012f04090b0101140510d11b00052301c50201000010b50213060112041c041301110403270903100105120510b31e00051501ab0207190f08052b012e04170a0510a91000051d0197027103030114130612201913050c0702020101120510950203000010851e00050601fd0100052101f902101004100804131918160218030d050410050ff7160005018e01f70100050601f30100053401ef0205082705090f2e02180d060203010e1100051801e50210010103141906010c0942090d02090110050200000fd71900053501d1023d120a0101012c03050c010502010e050fcf020d0710080f060201040c08152a08010c0106050114050400000fc93000051f01b702020201011004012d07541b090c3d0e050fb5020300000fb5020100000fa302012200430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block55 (.nil))
      36 189 0x12c70200050601057d0112b30204021c0f0501030216483018061213030201121600051601af02062b1c1802032606060a01010a010e0502000012811700050601f90100053501f7020a20300c0b0f073201010a0511f50203000011e5021706021807111303010118180c0108020101120502000011cf3000050601cb0100050601bb0100050601ad0100050601a501000506019b0201000011910700050601f70100050601ed0100050601e70201000010e502010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block56 (.nil))
      36 226 0x158502081a0c071d041102010e0703250502010301120515811900052d01e10100050601cf0100050601c30100052101b3020e0504191804180d07141b0114010301100514b102030000149d0201000014912200050601fd0100052701f1020206010101011841060111014c011801241f080b0a01160513ef0203000013cf2200050601c50100050601b70100052001b1020f07171c18121e0f09020604010404020101120502000013a91b000506019b010005060195020100001387020e0703090f131a031701141b04130201100513850203000012f102012400450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block57 (.nil))
      36 313 0x18e90200050601a302010000189102052b18031b012d10020603010c05188b0203000018871e00050601f50100050601d90100050601b70100050601a502010000179d0210070515121e1b141c020f0106010e05179b0264262a021f1b17010d0308010c051799020500001785310005018001d50219150618181613011e050c0303020e0516d11400054801af020502171b2d0317101803040101010e0516ad0204040229021d110501010f0918020b0104030103140504000016a7023e061a1307160d0a0318250407010e0516a34300051901990215121a0711071304011b0b0406010e0516950203000016910201000016832000050601ed0201000015c50203020201011701180413016013051811070d0507140515c102030000159f02210102480f02150a0c0408020b0c0e05023800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1289,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 331 0x10d302150102011404180b0c010a02090339070801120510d11900052101c50201000010b50210030f0a180a0a04581d1a0118090f01100510b31c00051b01ab020c0b010c2415030d090217011803080e100510a91600051f019702060d0303011202043015022a07040d0302010101140510950203000010852000050601ff0100052901f9026b010b14051106011503160101180b0b0203010c0104030118050ff71e0005019201f70100050601f30100053601ef0271040e0c2d04150101240d09070302041200061801e5020c0b2c040c252f01030602080202010110050200000fd71900053501d102640824180b010c17011810050e010c0110050fcf02060718301102020201042c0903040601010112050400000fc93000052101b7026c051f0b0a0201181701180d1f03010110050fb5020300000fb5020100000fa502012400430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1289,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block59 (.nil))
      36 254 0x12c702000506010501ad0112b3021b0d1429072e02030608010501011100061601af020506013216710502070d040e20030e0502000012811700055a01fb023618040d020102010104080c180c0b02100511f91600051d01f702130a011a182307030201180b080104100306120511f51800053d01e5021907120204111f110401010114042101020a0201140502000011cf1d00052101cd02053018070a0104160417011003020301100511cb1600051d01bb0100051d01af021d37100f03030302010145040c0511ad0203000011a518000506019b0201000011910700050601f70100050601ed0100050601e70201000010e502010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1289,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block60 (.nil))
      36 221 0x1585020b0706121e0a180e18170a0507040e0515811500052b01e10100050601cf0100050601c30100051f01b302140503030d080f0d0a0a041830190e0514b102030000149d0201000014912000050601fd0100051d01f302062f0118040f0504311201010c0513ef0203000013cf1800050601c50100050601b70100051a01b102061517041103044b060903040c0502000013a915000506019b010005060195020100001389020101012b1a035f12110a0421010f0e0513850203000012f30218041602181e12151b0b080302010e0512f102033500450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,2,true⟩,⟨1289,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block61 (.nil))
      36 333 0x18e90200050601a302010000189102050101151b02040e015b130b1a0a0c1b1005188b0203000018872200050601f50100050601db0100050601b70100050601a702010000179d020d230a0418131d06140e020303010e05179b020601020101010111084601540704014822010e01140517990205000017853900057c01d50213062f0b070403120618090702070e0516d11400054601af020403020112150a1602581a0431011009100516ad0204020101183e0804084b0a11084a1601100504000016a7020b1304032f16010e1212090d02010e0516a3410005170199021d270c0a19251602090509020c0516950203000016910201000016830201000015ef02033014151e0e080b10010a0515ed3300051b01c5020f07021a0c0b031827091809010c0201100515c102030000159f0208060729180f020501013002070a05011005023000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,true⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block54 (.cons rankEight1155Head1249component_11Block58 (.nil)))
      26 1969 0x70f820101e9f5d4d0d4d14dfcc6f09c9b488db59299f113000610ca011884bcb0ddfb0600060ee3010eb5f183d1fd06c784eab0f304e7a5d6c5ff0297d6f8e5d101a7e7aef0971e00050efa0127fa91a0e70500060eff01fee9ecfb0400050efa01050f89010501d4014210c9012601001c0f93019f010100001ee702000a9126f5098601eb80e8c78fc34eaaf897dac148b8a7cde3a34698c9aacbeb1892e2c4cbe117b2ede3c3f90ebebb8fc78706caf7fbb7c904ea93dac2ad0298fda992c301a8cb98d7f555c8cfd2b32891f3cbe517ab8a8aeb0883caa8e107e3d8d8f902b2f5d09970000701d40193b08f53daa1c13db190851bf3b5eb10deed8d08bfcedb03fe99fd02a8cfd366859962eff11ebd911ea58912a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a9143001a01d401e601000501d401c302000a9526f9098601ebddcb968c8f4ec9eeb2848548d4f3f5beef46b4a487a5d7189ca6d1eaa517bc8c82b79d0ec49797bfe306cdc4dc91ad04ec87dd95a10299ec9edb8f01a98ddf9d8955eab3a2bf28a1dfe8b917b4a5a0d70886dffba507e6e1e09d02b3eee4bd6a000601d401b8dc898b53fba7853dc9add91bfeb7d710e5bb8108c2fc8703ffe3b102a9c4df66adbd6396f51ec9951ea58912abf308ab9d068ed102e3df01d5b96bab32e91da3260a9544001a01d401c2010200001eb102000a9726fb098601ec8bfcbdcab54ed9a9bf98e748e39a89acd546c291b5d2cd18a188d8b9c717c0db91f0ef0ec7859bbc9106ceeb8cbe9f04ed81debedb029aa3d9bfb501a9af82bfd355fba58ac528a9d5f6e317b8f2ebcd0888aae4c707e8a6a3ef02b4abaecf70000701d10180b5c9548be9e73dd5bcc31c83f8cd10e8e1fb08c4d2dd0480c88b02a9ffa566c1cf63aab71ecf971ea58912afc108acef068feb02e4a501d5e36bab32f31da3260a9743001a01d101b001000604f9019b26ff098601ece8df8cc7814ef89fd9c2ab48ffe6b188a146ddec92acb918aacce5d88b17c9f9b0e4930ecce1a3b4ed06d1b7ed988304eef5e191cf029b92cf888101a9f1c984e7569d88dad128b9c293b717c28e81b9088bc0b78b07ebafab9302b5a4c2f366000601d401b9c98ec554acefab3dedda971c8efab910efafef14000501d4018291bf02aaf4b166e9f363d1bb1edb9b1ea58912b6dd08b09306929f02e5b101d6b76bab33871da3260a9b2b001901d4011e8d010100001da902000aa7278b098601eeff86f9bce54fd582a8bef749d5cba89b8547b0fca8b9fd18c7998db3d717e5d48dbdff0eddf5bb9f8106d99e8fa5af04f4d1e98aab029ddfafe1e501abb99cd4a35782b3caf528e986e9b317dddfc2fd089581aed707f4cac0ff02b88fffdf71000701d401a399b9558ffff73eb6b3931caffffd118399cb13000501d40186eddb03000501d401e2df64c6c71effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31da3260aa723001a01d401a8010200001d9902000aa9278d098601efadb8a0fb8b4fe4bdb5d3d949e3f1bc88eb47bee9d6e6f318cbfb9482f917eaa39cf7d10ee0e3bf9baf06dac4bfd2a104f5cbeab3e5029e96eac68b01abdabff6ed5793a5b2fb28f0fcf7dd17e2ad8df30896cc97f907f68f84d102b8ccc9f170000601d101bbc7c5f755a0c2d93ec2c1fd1cb5c0f31186c0c514000501d10187d2b502b09df367f6f164da891f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1da3260aa92b001901d1011d9801020000000aaf2793098601f0b8cc97b5fd5092eedd91ff4a8ee3f7d29d47e8b1e1edd518daa1a7f0df17f890cba4c70ee9adcb90b906deb7d0d8f704f8b9eeb093029fbd9af2fd01acbea9decb57c5faeb8d2988dfa2db17f095eed5089bacd3df07fadccfc702ba82a8a702b183a7d101bcb4cbb155d28aff3ee6eebb1cc683d51190b5b308dbc2fb048a80c302b09df368b3a76594cf1f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1da3260aaf01b8001903cd011ce9010100001afb0216040212041306010e22120616020c02040712051af91f00051501d502103c0e111112030f190c0a051acf020300001aaf021849011214240f0106010a051aad021a030106060b060118170909041b1802160112051aab020500001a81020519040f1d1104151d0d010405010101100519fb02030000199d0201140a18090e192b0708030702030e05026f002601010b2f01530b1c40040304152b330102010e0000000b040311011e032c0301030c091803090b021200000000280006039b010601e70117a580b5978306000601e10109fdc9a989ef06000c01db0103a9ede383a506000701d501ffc1eecee305000601cf017492a6d2ad05000501ca013699cde29505001901c50106f6d796bb05000a01c00102a7c7dce905000501bb0101b1cea0cd05003d01b6012a01001b01b6011f95010fcd0245ef819fc5890a8b26ef09860dfccd86a7b506ad808ec0bb04d499d7b7e7028f8084eae901a2cce9a6bf5595fa9aa126dbb7c68f179da1aa8907df8b8e830794bfd5a906f887a38102b1bff1e302a882b6ab01b7a6aad553a8d99b3d8ce3c71be2f38910d4f89f08bacad903fbebef02a7a08165c8e362b5ab1eab8b1ea5891299ed08a3830688cf02e18101d3e76bab32b71da3210a8b0a8909e10983038101e701a5694d372321150f0b07050301130fca010301ba00050101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1249component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1249component_11Block63 (.cons rankEight1155Head1249component_11Block62 (.nil)))
      26 1707 0xa8b26ef098601e2d4c29bc1e94bc6ebb3eba345ef819fc58943d9befccce117a580b5978316c8bfd499cb0dfccd86a7b506ad808ec0bb04d499d7b7e7028f8084eae901a2cce9a6bf52c3d2eeb926dbb7c68f16c0ffa9e107df8b8e8307c0aab8cb02b1bff1e302a882b6ab01b7a6aad553a8d99b3d8ce3c71be2f38910d4f89f08bacad903fbebef02a7a08165c8e362b5ab1eab8b1ea5891299ed08a3830688cf02e18101d3e76bab32b71da3260a8b01b2001901d1011f9f02000601d1019126f5098601e3dbadb3de8b4bf3e4bbf4d94698c9aacbeb4481e1fbf1f317b2ede3c3f916d5f5fed0d10e84f588c2af06b0e3e0fba104d6fcadc0e50290a1a0a98b01a3adc6cbed55c8cfd2b326f2bbbcdd17ab8a8aeb07e3d8d8f907c4e5ddd102b2f5d09902a9b2c2f101b893b08f70000501d101b190851bf3b5eb10deed8d08bfcedb03fe99fd02a8cfd366859962eff11ebd911ea58912a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a913b001a01d101e701000601d1019526f9098601e4b59fc3f0f74c91dfebfafd46b4a487a5d7449cced0dfff17bc8c82b79d16deefc5cad50e8abab4d4ab06b3a697f7e504d8e8e6f1b902918cdda7f701a3ee84e4e155eab3a2bf2781e8e19117b4a5a0d707e6e1e09d07c7e2cbd502b3eee4bd02aaa7f5f501b8dc898b70000501d101c9add91bfeb7d710e5bb8108c2fc8703ffe3b102a9c4df66adbd6396f51ec9951ea58912abf308ab9d068ed102e3df01d5b96bab32e91da3260a953b001a01d101c301000601d1019726fb098601e4e298cbfaad4ca0ddc3fe8f46c291b5d2cd44aa84fb978517c0db91f0ef16e3aca987d70e8d9d8adda906b4c7b3b68704d9df83c9e30291c2bbe7ad01a48ea3f19b55fba58ac52789bfb3ab17b8f2ebcd07e8a6a3ef07c9a182d702b4abaecf02aae2cfb701b980b5c970000501d101d5bcc31c83f8cd10e8e1fb08c4d2dd0480c88b02a9ffa566c1cf63aab71ecf971ea58912afc108acef068feb02e4a501d5e36bab32f31da3260a973b001a01d101b101000601d1019b26ff098601e5bc8adc8d994cbed8f484b346ddec92acb944c4f1d0859117c9f9b0e49316eca5f081db0e92e2b6efa506b789eab2cb04dbcbbcfab70292adf8e69901a4cee28a8f569d88dad12798ecd7df17c28e81b907ebafab9307cc9df0db02b5a4c2f302abd882bb01b9c98ec57adebae53dedda971c8efab910efafef08c88089048291bf02aaf4b166e9f363d1bb1edb9b1ea58912b6dd08b09306929f02e5b101d6b76bab33871da3260a9b01b0001901d1011e8d02000601d101a7278b098601e7c9e18cc5dd4d98cb84979f47b0fca8b9fd4595b7cecfb517e5d48dbdff178792c4efe70ea3b2bba59906bed18fa89704e190e98cb30294f0afe2dd01a6909cd4eb5782b3caf527c6f4c4fb17dddfc2fd07f4cac0ff07d594bae702b88fffdf02aeb89bc701bba399b970000501d101b6b3931caffffd118399cb08d2888d0486eddb02add3d567e2df64c6c71effa71ea58912ccb108b9ff0699bb02e8d501d8b36ee333c31da3260aa73b001a01d101a901010000000aa9278d098601e7f6da94cf934da7c8dc9ab147bee9d6e6f345a2edf986bb17eaa39cf7d1178bcfa8ace90ea69591ae9706bff2aae6b904e28785e4dd0295a68ea29301a6b0bbe1a55793a5b2fb27cecb979517e2ad8df307f68f84d107d6d2f1e902b8ccc9f102aef2f58901bbc7c5f777000501d401c2c1fd1cb5c0f31186c0c508d3dee30487d2b502ae8e9b67f6f164da891f85a91ea58912cfff08bbd1069ad502e99b01d8dd6ee333cd1da3260aa93b001901d4011d99010100001ceb02000aaf2793098601e8fdc5acebb54dd4c1e4a3e747e8b1e1edd545cb90f8abcd17f890cba4c7179985d2e3ef0eaebd93c99106c3d5fda19f04e4e9dbeddb0296c7a9e0b501a7919986d357c5faeb8d27e5cf8de317f095eed507fadccfc707db8e96ef02ba82a8a702b0a381cf01bcb4cbb17adebae53ee6eebb1cc683d51190b5b308d8e2e5048a80c302afbded68b3a76594cf1f97af1ea58912dae908c0c7069ea302eaed01d9db6ee333eb1da3260aaf0a8909e10983038101e701a5694d372321150f0b07050301131cea010200001afb0204080402180b080202010a0b0360140418180a0c020116051af901f700051b01d5020a02021818041308101921070502010110051acf020300001aaf020802021702190a0e2e0113080e090e051aad0205190b0a0101011402324835050f0e051aab020500001a81020e0206100c1a2907240c09010e010e0519fb02030000199d020b050218150201131c010a0e160202070f011205027700310101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1249component_11Block65 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1249component_11Block64 (.cons (rankEight1155Head1249component_11Block47 hcut03 hcut04) (.cons rankEight1155Head1249component_11Block46 (.cons rankEight1155Head1249component_11Block45 (.nil)))))))
      29 1661 0x1ed502000a9126f7098601e488ca968ff14c82ee87affb46a6c1d9dd914481e1fbf1f317b7c0c8c9db16d5f5fed0d10e87d9f8ac9d06b285fcc2d304d7f3a88edf0290d7a9c0f101a3cdffa6f755d9ceefe926fa989bc717afdbaa9107e59eb8db07c4e5ddd102b3b2cabb02a9b2c2f101b8b7f9bd75000501d401bda8bf1bf8fb9110e296d708bfcedb03feffa702a8cfd36699bb62eff11ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a913b001a01d401d4010200001eb102000a9526fb098601e4e2ce93b6f54ca0efb192a746c2a1f6e995449cced0dfff17c0e0d2a38716deefc5cad50e8da0b1aed106b4c8f3c3df04d9e090ba9b0291c2fbebf501a48ecaa79355fbb99acd2789c8c6a317b8f8aa9507e8a88e8707c7e2cbd502b4abf6e702aaa7f5f501b980e0f17a000501d101d5cafb1c83ff9510e8e5f308c2fc870480c98302a9c4df66c1e76396f51ec9951eab8b12abf308ab9d068ed102e3df01d5b96bab32e91da3260a953b001a01d101b001000606cd019726fd098601e58fd0928ab74caff08683bd46d09285af9744aa84fb978517c5b0d78fdd16e3aca987d70e9083cdefeb06b5eaaf84a504dad6c4cff90291f8e581b701a4aeefe7a1568caeafff2791a0dbd117bdc6ea9707e9ecf8dd07c9a182d702b4e8ccfd02aae2cfb701b9a594cb70000501d401e1dc991c89c19710ec8dc108c4d2dd0481adf102a9ffa566d5fd63aab71ecf971eab8b12afc108acef068feb02e4a501d5e36bab32f31da3260a973b001901d4011e9f010100001dfd02000a9b2781098601e5e9d48fb1bb4ccdf1afe5e946ebf2a2bb9b44c4f1d0859117ced0e0e98916eca5f081db0e95ca86f29f06b8ada685b104dcc3acfbb50292e4b7acbb01a4efbae7bd56ae98dae327a0d186ad17c6e3ea9b07ecf6ce8907cc9df0db02b5e1f9a902abd882bb01b9edfbff7adebae53df9fed51c94c59b10f2dcdd08c880890482f7cd02aaf4b166fea963d1bb1edb9b1eab8b12b6dd08b09306929f02e5b101d6b76bab33871da3260a9b01bb001a01d401fc01000501d4019902000aa7278d098601e7f7e087a6c74da7f5ad8ced47bf92f9dfa74595b7cecfb517eab0fdf58d178792c4efe70ea69db1f9bb06bff68b88d504e289e5fde90295a7aeadc701a6b19be8915793d7db8f27cee286c117e2baeaa707f693ce8d07d594bae702b8cdfead02aeb89bc701bbc8b29b74000501d401c2e6891cb5d1a71186cab108d2888d0487d4e102add3d567f7ad64c6c71effa71eab8b12ccb108b9ff0699bb02e8d501d8b36bab33c31da3260aa73b001a01d40198010200001d8902000aa9278f098601e8a4e285fa894db6f681fe8347cd8388a5a945a2edf986bb17ef8182e1e3178bcfa8ace90ea980cebad506c197c6c99b04e3809a93c70295dd97c38901a6d1c1a89f57a4ccf0c127d6ba9bef17e789aaa907f7d8b8e307d6d2f1e902b98ad4c302aef2f58901bbece5f57a000501d101cef7a71cbb93a91189f1ff08d3dee30488b9cf02ae8e9b688bc364da891f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6ef933cd1da3260aa93b001901d1011d8801020000000aaf2795098601e9abe881f4cf4de3f880d1c547f6d3b3f7af45cb90f8abcd17fcf191a7e5179985d2e3ef0eb1aaa3fea306c4fbf98aed04e5e3b6d4e10296fed383cf01a7b2b1e8c957d7acb0d727edc2dbf917f4f4eaaf07fca6f8e507db8e96ef02bac0d78502b0a381cf01bcda81837adebae53ef3ab811ccbd9af1193e8e908d8e2e5048ae89902afbded68c8856594cf1f97af1eab8b12dae908c0c7069ea302eaed01d9db6ef933eb1da3260aaf01b8001901d4011cd9010100001aed02000ad127b7098601efa989eb80b14fe383a3d5bb49e2c5ab9dd147afacc9d3b318cbc1e3df9b17e58eedf1910ee0c188d2dd09d5f6daf8d704f5c0adc69f029e91cef1b101abd7afaab759f6f49ca928f09dc78718c3abaad10896b98e9b07f4b3be9102c2c88ffb02b888f3b101c1c4effd7eeee0b740c1cfff1da9bbd111cc8a9708f5a49b04989ae702b7a1936b9efb67e0b11ffdd11eab8b1398970cca8506b2dd02f49301dfa56ef935951ea1260ad10a8b09e10983038101e701a5694d372321150f0b07050301131aec010200001ac70211071701151a07112b08070e01010e050200001aa302080616021717025e17010f0b180e040710051aa1020e111e0921071503110702040a07010110051a9f0205000019f3020e03011719101e08112b0c010c0519f1020302b500370101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1249component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1249,1,false⟩],1279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1249component_11Block65 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false),(1279,1,false)] 1281 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false)] 1305 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1249,1,false)] 1279 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1249component_11_closed hcut01 hcut02 hcut03 hcut04)
