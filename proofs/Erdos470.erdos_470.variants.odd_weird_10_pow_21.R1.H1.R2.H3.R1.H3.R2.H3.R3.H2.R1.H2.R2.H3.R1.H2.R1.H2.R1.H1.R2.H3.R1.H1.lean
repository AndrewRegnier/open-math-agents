import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1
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
  private theorem rankEight1155Head1279component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2111 0x903060b0b30020f0e2b18010c0000000c25180a08043213050909071c000c0cb801a32b8109861496b7f4d5b70995eaef9b9906dce7fc9cbd0387a3cfdeb301eae2969f857afcc8cd9b37f2e6e8f521c4f0f2930b96fafbb10a8c9d96ed09ace4b79703aedf87cf038ef6e7dd01efadd7eb75bceae754000501af0198e7fd03001101af018f9acf5a94fd27f6a317fa950c000811c801c901000b01af01a301001a01af01b5010006048a01ad2b8b098614a5d1bda6d9099cdf9beed706e1f0bf8cf30389cab3fa9d01ec9385c9ab7bd99ba6b5389cf591bb21de938abd0b9fb183bf0a93eadcc309b3ea88f903b1a3c9c10391a3add301f0e281e57695aba954000501b201b2c9b303001101b2019086c15a94fd2894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201a7010100000f9902000db92b97098614b7f094bbb509a584b7ecbb06e7fadc93e7038cac92cee901ede7a4e2bf7cc8b1dea138cfb9c28f21fcbc8e890ba9beda830a9cfafcf709bca484d503b4a8fefd03948c81c701f2bab49176ffc5c55e000501a901d1bea703001201a90187fd5a94fd28b8b918a1ef0b000701a901bbd902000901a901200db903001a01a9019801000606d701bb2b99098609a6b5a796e106e8fcb6aaa5038ce78d87cb01ee8ad4d1ad7cdaf5bcf338d7efca9d2281c2f9ab0bab96a8b90a9ebdd7d509bdd8aecf03b4e9f2c70394c88fc501f2debcc377919f9f4e000501a901d6d1e503001101a901919dc75a94fd28bebb18a5bd0c000701a901bc9b02000b01a901bb01001a01a9019501000601a901c52ba3098609ada9d3ea9f06ee84f99adb038f8df1a3b501efbbc3fbd37db7c8968d3981fdf2e3229ae591d50bb3ccb0c70aa68b9dab09c4de80b103b7aeb4b90396f4d5bb01f492e6bd77e9dfe140ed8b9f22f0b39b56001201a90189b95a94fd28dcc518b7c30b000701a901bee502000b01a901c501001901a9010f8901010000000dcd2bab098609b2ed9193b706f28be1f4d30390f9db86bd01f0c983b78b7e81d790d539a3d6939b22af80bedd0bbaaaea9f0aac9688a309caafa89903b9b282e10398e58db301f5a3888578b0c6c956000501b00185819303001101b00192dfe15a94fd28f4cd18c5fb0c000701b001c0ed02000b01b001cd01001a01b001ff01000905d101f902000dd32bb1098609b6ffdf92a906f590f0b88d0392aacab0e301f1b39383d57eb9a2accb39bcf8abc522be9580c30bbfb1d5c10ab0de98bd09cecca68703baf4ddbf039a99b7ad01f68fa19b78e5d3d752000501ac0194bbcd03001201ac01a0bf5a94fd2986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac01f801000506f701f102000dd92bb7098609bb92ad919b06f895fefbc70393dbb9db8901f29da2d09f7ef0edc8c139d69ac3ef22cda9c2a90bc4b8c0e30ab5a6a8d709d2e9a3f503bcb7b89d039bcde1a701f6fbbab1799ae0e552000501a901a3f68703001101a90193e19d5a94fd2998d918dbcf0c000701a901c3f902000b01a901d901001a01a901f001000506f2010ddf2bbd098609bfa4fb908d06fb9b8dbf8103958ca985af01f387b29ce97fa8b8e4b739efbcdc9922dcbe848f0bc9bfac850ab9eeb8f109d786a1e303bdfa92fb039d828ba101f7e7d3c779cfedf34f000501cc01b3b0c103001101cc0194a1fb5a94fd29aadf18e6b90c000701cc01c5bf02000901cc011f0ddf03001a01cc01e90101000007010d0a2b2f1618020d030801010e000000020102021c1516680a0716340c24000a07dc010df12bcf09860784aab989af03999ef784a101f5c5e182c70180cf9ab8993abba3a5972389fbc9c10bd8d3edeb0ac7c6e9bf09e3dd9bad03c2c2a39503a19f898f01faac9f897aef959d4a000501ab01e1dfef03001101ab0195e4955a94fd29e0f11986f70c000701ab01ca9102000b01ab01f101001a01ab01d5010103000701ab01cf02000df72bd509860787afc7cce9039acfe6aec701f6aff0cf91018186e5d48f3ad4c5bdc12399908ba70bdddad98d0acc8ef9d909e7fa999b03c484fdf303a2d3b38901fb98b89f7ba4a2ab4d000501ab01f19aa903001201ab01a4f35a94fd29f2f71991e10b000701ab01cbd702000b01ab01f701001a01ab01ce01020000010700810ecb02000dfb2bd909860789b2fbf9e5039bc5dba08b01f6f6d0aced0181abed91b33ae5b1cddd23a39de1eb0be189f5f90acf94af9509eae2ed8f03c586e58703a3cbcf8501fbe0c9837bc7d5df40ed8b9f23fbc1a55f001201a701d0875a94fd29fefb1998fd0b000701a701ccdb02000b01a701fb01001a01a701ca010200000ec902000dfd2bdb0986078ab4d690a3039c80d5d8ed01f79a809bdb0181beb0f0853aede7d5eb23a8a4cd8d0be2e1c4af0ad0d789f309ec97978903c5c7d8d103a487dd8301fc84d1b57bd9afb940ed8b9f2480d4e311d7f7b75f000d019e0196e5d15a94fd2a84fd199ccb0c0007019e01cd9d020009019e011e0dfd03001a019e01c801000502b4010e892be70986039ee2b4adb901f8ee9fb4ef0182adc7a7f13ba0ac86bf23c6cdd0d90becef9af30ad9e7aaa709f4d192e503c8cd8e8d03a6f0b0f701fddd83e17cc3c9d5419da6cb249fc9d711e58ac350000d01960197e78d5a94fd2aa98919b29f0c000601960103d0a90300090196011d0e8903001a019601bb010100000eb102000e932bf1098601fa9f8edf9501838a9a818b3bcabaaf8523dfefe9830bf5a5a3810ae1b4effd07cce4a8d103cb91cfff01ff91addb7d9c8a9741cbd4c924b9ab8d11f1dcf109a1efa9049b848702c3b5d10198d2ff5a94fd2ac79319c4a50cf0db06bee102f9cf01e2c976d735f920af1b0e930ae509ff0983038101e701a5694d372321150f0b07050301130eb00102019900370101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block0 (.nil))
      24 2224 0x7503181008180f04030101061a0b030101020a0d140000000c04010101022f1954390d0e18010e27000b069501c72aa509861fe6ffe8dafd138accd8b6cb08d6a2ee81c506ae99c8929902f28bcfab9701de86fcb3c174a89ccbdf34efaff3f11fdcb6abf70ac9bce3fd09c6a0c98908ebfdadab0397b5c38302f9a9e4b901f4b9dbb556000a01bd0184eee903000901bd01a5a28f03000601bd01ba8371a4d525e1c720b9e516d4910e000801bd01b501000601bd01e320af220cc706001a01bd01c101000a069501c92aa709861fec88abcbb3138dd1e6fa8508d7d3ddabeb06af9ba2a8d702f2c6c9e3f901deaaaca2af74bae0aab134f7e5fbff1fe1bd97990acb94b2b309c7e3a3e708edb1d7a50397f6b6cd02f9e5f2b701f4e0d3fb56000a01b9018ae28703000901b901a68e8103000601b901cfcd71b6db25e7c920b9e516d7df0e000701b901b7fb02000501b9013eed20af220cc907001a01b901060f9c010ccd2aab09861ff699b1ac9f1393dc8480f908dab5bc80b706b19ed6d5d302f3bcbed5bd01def18c808b74dfe7e7d53588d28c9b1febcaeddd0acec3cf9f09cae8d9a308f09aab990398f89de102fade8eb301f5aec58757000a01bc0196c8c303000901bc01a7e5e503000501bc0187fae171dae725f3cd20b9e516defb0f000701bc01b98702000601bc018120af220ccd06001a01bc01b701000504dc01ad02000cd32ab109862085b2f9fdc1139cebafcba708dec889ffa906b4a3e5998d02f4edadffe301dfdb9bccd57597b383cb35a1f4a4c51ffadfafc30ad3cabac109cfb0e9bd08f4b7a987039abaf8bf02fc92b8ad01f6a3aed95a000a01e301a8a29d03000901e301aaa9bb03000601e301bbbf7290f92685d320b9e516e9e50e000701e301bad902000601e3019f20af220cd306001a01e301ac01020000021817220a38020c020201030c000000060e01040e07030f090512160201301925000c03a401d52ab30986208abbbcedf7139ff0be8ee108dff8f9a9cf06b5a5bfafcb02f5a8a8b8c501dffecbbbc375a9f6e29d35aaaaacd31fffe69ae50ad5a288f709d0f3c49b08f5ebd381039afbec8902fccec6ab01f6caa79f56000a01bd01ae95bb03000901bd01ab95ad03000501bd0188d18972a2ff268bd520b9e516edb30f000701bd01bb9f02000601bd01a920af220cd506001a01bd01a90101000001070081000cdb2ab909862099d585bf9913a8ffe9d98f08e48bc7a8c106b8aacdf38502f6d997e2eb01e0e8db888d75e1c1fe9335c3ccc4fd208efadccb0adaa8f49909d5bbd4b508fa88d0ef039cbec6e702fe82f0a501f7bf90f161000a01e101bfef9503000901e101add98303000601e10191e772d991269ddb20b9e516f89d0e000701e101bcf102000601e101c720af220cdb06001a01e1019f0101000010082a010401130117030117021b14021000000011051c011818150101150410080e0a01102a000a04c4010ce52ac3098613b899b2aab108eafff3fbff06bdb390e3bb02f8fffbfed501e299cab2b376be94d7ad35eddaedc320a89cf4f50ae2defca709dd899a8b09818ea2d1039f8388d90380afb69b01f981ebcf51000904c40125ddafab04000901b501b1f4bd03000501b50189fdd973b3af26bbe520b9e5178aa30f000701b501bfcf02000501b5013ff920af210ce507001901b501108f010100000ff102000cf92ad7098613d6ccc3ccf508f8e8cda2fb06c7c496c4a702fdcdc4b6a901e4fba986ff77f7ba89e136c1f7becf20dae1a5c90af3cb8cc309eca4a5b7098f99c69503a48c8cbd038588c28701fc87a18b72c98f855f000501b2018184dd03000901b201baabb103000501b2018bd5bd74e7eb26f7f920b9e517aeaf0f000701b201c58b02000601b201dd20af210cf906001a01b201f001020000000cff2add098613dfdbef97a308fcfb9ba1ed06cac9a587e102fefeb3e0cf01e5e5b8d3c978af85a5d736db99d6f920e9f5e7af0af8d1f7e509f0ecb5d10993b6c48303a5cee79b0386bcec8101fcfc8add72fe9c935b000501dd0191dcfb03000901dd01bcef8703000601dd01969b759dfd2789ff20b9e517b9990e000701dd01c6dd02000501dd0140fb20af210cff07001a01dd01e7010100000c0c13400604032e020d0402110006120118110728082b02030206030805010e0f000a05cb010d832ae1098613e5e68c9e9708ffdcf9f6b906ccccd9b4dd02fff4a8d29301e6ac98b1a578d48ce2fb36ec85e79520f483bdf30afc8194d109f3f1eb8d09969f97f703a6d0ceaf0387b587fd01fdc9fbe951000a01b3019ced8f03000901b301bec6eb03000601b301c1af75c28927968320b9e517c0b50e000701b301c7e902000601b3018f20af210d8306001a01b301e101000601b301852ae3098613e8eb9ae1d109818de9a0df06cdceb3cb9b0380afa38af501e6cfc8a09378e6d0c1cd36f4bbefa320f98aa9950afdd8e38709f5b4c5eb0997d3c1f103a791c1f90387f195fb01fdf0f4af018afc85e740ed8b9f24a2b5995d000802e10105bfb2dd04000502e1018cd6f975d48f279c8520b9e517c4830f000701af01c8af02000501af01419920af210d8507001a01af01df01000601af019d2afb0986148da8c98b890991d8a19ca706d9e2edd9830385f2e0b48d01e9f886d2bb7ac4fdb1a537d9c4d0cb21b5dcb0ad0b91f4908f0a87d586d307cce4a8d103ad9cacf102c4a1b89b01aaaee3cf58b7d5932ea9accd17b4dfc50cd18c9505f2d2bd03ac8dd3018ed9f1018494e35a94fd27e49d17efab79000701af01cef702000601af019120af200d9d06001a01af01bd01000501af010da12aff09861493b2e691fd0994b9fff0f306dbe6a285ff0386e8d5a5d101eabee6b0977aea84eec937eab0e0e721bfea86f10b95a3acfb0a8adabc8f09abb08d9d03ae9e9485038ebad9df01ef89cfb975ab918d40ed8b9f2293d4bf11d7f7b709a1efa9049b848702c3b5d1018f85855a94fd27f0a117f6c70cf0db06bee103d08301e2c976d742a520af200da10ae509ff0983038101e701a5694d372321150f0b07050301130fb7010101ac002d0101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,1,true⟩],1493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block1 (.nil))
      31 2592 0x107008112ad02000bd529b309861dc69a84d2f711dda99cb1e10887c1a496cf05f4b8b490cb02d7eb8c87c501cea6d484c36c8887b99d318fa6a5d31dbcb0c9e509e9baedf708efc6959b089bd6d68102fac2878902dec7c7ab01e38e849f5f000601bb018ea7ef22b4c6bb138fc5870a8285d904f59cad02c3b5d17dec896be79b238ad520b9e51586b326000701bb01989f02000601bb01a91dfd220bd506001a01bb01ac01020000129f02000bdb29b909861dd5b3cda49911e6b8c7fc8f088bd3f295c105f7bdc2d48502d99bfbb1eb01cf90e3d18d6cbfd2d59331a8c8bdfd1dcbc58bcb09eec1d99908f48ea5b5089ff3d3ef02fc84e1e702dffbf1a501e482edf160000601b801b2b0a122c6a0951399b0890a87999704f7e08302c3b5d17eace76be79b239cdb20b9e515919d26000701b80199f102000501b8013ac720af220bdb07001a01b8019e0100050dc7010be729c509861df3e6dec6dd11f8d79f90eb0893f98e93a505fdc7dfdaf902dbfdda86b701d0e582eaa16daee98cff31db8ceed11de9ee8f9709f8cfafdd08fd9ec5e908a8adcfcb02ff8a97a302e2e4c59901e5ecc19557000501bb0146fac18522e9d3c913ad868d0a91c09304fce7af02c3b5d17faea36be79b23c0e720b9e515a6f127000701bc019d9502000601bc018320af220be706001901bc01128102000504b501e702000bf329d109861e9299efe9a1128af5f6a5c7089c9eaa91890683d1fce1ed02dedfb8db8301d2b9a283b56e9dffc4eb328dd19fa51e889792e30a82dd86a10986aee69d08b0e7cba703828fccdf02e5cd998d01e7d694b95a000601bc01c2d1e9238d86fd13c0dc910a9be78f0581eedb13000501bc0180afdf6be79b23e4f320b9e515bcc50f000701bc01a0b902000601bc01bf20af220bf306001a01bc01e601000504b501d502000bfb29d909861ea6bbfbaaf912978ab0b3af08a1e1e7baa10687d8e5bbe502e0cba2be8b01d3c6e1beed6ee88ebfb332afa9bfdd1e9cb2bfeb0a89bbbff9098cb9d19508b6b8f38f0384939b8702e7bdd18501e8f1f6d15a000501bd0147f2dd8123a4d3f513cdeae90aa2d6b705859ea314000501bd018186876bf6f123fcfb20b9e515cafd0f000701bd01a2d102000501bd013be720af220bfb07001a01bd01d40102000001070081000c8729e509861ec4ef8ccdbd12a9a987c88b08aa8783b885068de382c2d902e3ad8192d701d59b80d8816fd7a4f79f32e1edf0b11ebadbc3b70a93c996bd0995c9f1c908bef2eeeb038798d0c302eaa6a4f901eadbc9f561000601bc01baede523c887a913e1c0ed0aacfdb3058aa5cf13000601bc0187c36ce39524a18720b9e515e0d10e000701bc01a5f502000601bc01a320af220c8706001a01bc01bb0101000011af02000c8d29eb09861ed488d59edf12b2b8b392b908ae99d1b6f70690e891869302e4ddf0bcfd01d68590a4cb708ef0939532fb9088db1ec9f0859d0a98d081df099a9281e308c38fecd90388dbaba102ebdacef301ebd0b3c760000601bc01def69723d9e18313ebabef0ab290f1058ce9a513000601bc01c8a16d99a724b38d20b9e515ebbb0e000701bc01a7c702000601bc01c120af220c8d06001a01bc01ae010005039001a702000c9129ef09861ede99daffcb12b8c2d099ad08b0fbb08bc30692ebc5b38f02e5d3e5aec101d6cbf082a770b3f7d0b9338bfc98f71ed3fddbe10a9bff9ecb099d97b79f08c5f8c0cd0389dd92b502ecd2eaef01ec9ea4d35a000501d40148f6fbe323e5c7bf13f1f39b0ab5c8c5058ec18914000501d40182f3b56dbdb324bf9120b9e515f2d70f000701d401a8d302000601d401d520af220c9106001a01d401a6010200000501010106131701170118230d0f0406150009038f019b02000c9729f509861eedb3a3d0ed12c1d1fbe3db08b58dfe8ab50695f0d3f6c902e784d4d8e701d7b5ffcef170ebc2ecaf33a59eb1a11ee3929dc70aa18689ed09a1dfc7b908ca95bebb038b9fed9302ee8794e901ed938ea55a000507d301499b849523f7a19913fbde9d0abadc83059184df14000501bb0183b4936df3c524d19720b9e515fdc10f000701bb01aaa502000501bb013cf320af220c9707001a01bb019a01000501bb018b02000c9f29fd09861f81d5af92c512cde6b5f1c308bad1bbb3cd0699f7bcd0c102e8f0bebbef01d8c3bf8aa971b5d1e6f733c6f6d1d91ef7adcacf0aa7e4c3c509a7eab2b108cfe6e6a3038da3bbbb02eff7cce101eeaef0bd6caccab35e000501d3018eee9103000901d30194b4a703000601d3018abb6ebbdd24e99f20b9e5168bf90e000701d301acbd02000601d3019b20af220c9f06001a01d3018a01020000110414093017012e0b030405010101011016000704c401118302000ca32a8109861f8be6b4f3b112d3f0d2f8b708bdb39a8899069bfaf0fdbd02e9e6b3adb301d98a9ee88571dad9a49b33d7e2e1f51f81bba1930aab93e0b109aaefe7ed08d2cfba97038ea5a2cf02f0efe8dd01eefce1c96ccffd5e000604c5019ad4cd03000901b801968c8b03000501b80184b5cf6edfe924f5a320b9e51693950f000701b801adc902000601b801af20af220ca306001901b801118202000604c501ab2a8909861fa088c0b58912e0858d869f08c2f6d7b1b106a081d9d7b502ebd29d90bb01da97dea3bd72a4e89ee333f9bb82ad1f95d6ce9b0ab1f29a8909b0fad2e508d8a0e1ff0390a8f0f702f2e0a0d501f098c3e16d96e4cf5a000501bb01b2a1c503000901bb0199bbd303000601bb018bf76fa881258dab20b9e516a1cd0e000701bb01afe102000601bb01d720af220cab06001a01bb01f30101000010ed02000caf2a8d09861faa99c695f512e68faa8d9308c5d8b685fd06a2858e84b102ecc89281ff01dadebe819972c9efdc87348aa792c91f9fe4a4df0ab5a1b6f509b48088a108db89b5f30391aad88b02f3d8bcd101f0e6b4ed6dba988364000501d201be888103000901d2019b93b703000501d20185b78b6fcc8d2599af20b9e516a8e90f000701d201b0ed02000501d2013deb20af220caf07001a01d201ec010200000a04350c6c1202041813050b040a0e14000702fa0110d302000cbd2a9b09861fcdd59aa8ef12fbb38fe5a908cfaec1ae8706a99185a1e302efe4eb8fad01dcd68d899b73cbc9f2c534c5a1cbab1fc39493cd0ac186dbef09bed383b308e4f7dbc90394f1819102f6fd9ec301f2f780d75b000a01b901e7aed303000901b901a186d503000601b901ce9170cab725c3bd20b9e516c28b0e000701b901b4d702000601b901b120af220cbd06001a01b901d201020000000cc12a9f09861fd7e6a089db1381bdacec9d08d290a082d306ab94b9cedf02f0dae080f101dd9cece6f773f0d1afe934d68ddbc71fcda1ea910ac4b5f8db09c1d8b8ef08e7e0afbd0395f2e8a502f7f5babf01f3c4f1e3018afc85e740ed8b9f24f3958f11d7f7b709a1efa905a2deb902c3b5d10186f9a570eec325cfc120b9e516c9a70cf0db06bee103b5e301e2c976d73ec520af220cc10ae509ff0983038101e701a5694d372321150f0b070503011310cb010101bc003d0101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block2 (.nil))
      28 2670 0x201010f0a3f0402010d0d0e170a0e0006140103010103141c09055e1427011817010110000809ad01161901142a0304021023130201010e0f000a16c9010b8128df09861bf1b48be19b10ddd2baa0dd0bf9dfbbf2e707cdbce0a69305c9f0e8e09f03fdf593fbcd02c4bef5b7b101c2d8f9d4b765fdeab2a92eadc7d1871be891b0d109a2db909b08afd4b2af07e0c0f3fd02e59c90e502caeafbff01d6aabda361b69bed4295b2b320bcdecf1285eaeb09b9f4f504d1e8f902c9fcfd76e1e56dfeff218e8120b9e513eee7018e000701bd0181a302000601bd01851dfd240b8106001901bd01149f02000601bd018f28ed09861c94efdff49510f2f69ff8f30c88f984c48907d792ebce9d05d0fcdffdd102c7dbcec4df01c4d0c8dcb966ffc4c8e72ee8c289e91c8bc19fbf09aec0b59508baa7adc107eaaf99d302e8e2b9eb02ce8fddf101d8bb898d62b28fe342e9c5fd20e685a1129ce4c509c5f7db04d7dc9702cda0d377f8eb6f8af121b88f20b9e51488890187000701bd01858d02000601bd01cb1dfd230b8f06001a01bd01f101010000000b9328f109861c9f80e5d58110f980bcffe70c8da4f4dba507d9f4caa2e905d38094aacd02c8d1c3b6a301c597a8ba9567a4cc868b2ef9ae9a851c95cef68309b1efd28108bdace2fd07ed97edc702e9e4a0ff02cf87f9ed01d988fa9962d5c3974381cbc920f1ebdd12a3abf109c9afaf04d9b3fb02ce98c778a3ff6fb2ed21c49320b9e5148fa5018e000801c0019901000601c001df1dfd230b9306001a01c001050c9b0113df02000b9528f309861ca489a8c5b710fc85cbc3a10c8fbaece6f307dba5b9cd8f05d481eec18b02c98cbdef8501c5bad8a98367b78fe4dd2f81e4a2931c9ad5e1a509b3c7a0b708beefbddb07eecc97c102eaa594c902cfc487eb01d9aff2df62e79cf1438dceaf20f7defb12a6cfc709cb8b9904da9fed02ced4c178b9c96fc6eb21ca9520b9e51492f3018c000701c00186df02000601c001e91dfd230b9506001a01c001de01000501c001d302000b9928f709861cae9aaea6a311828fe8ca950c93e6dcfe8f07de8798a1db05d685a2ee8702ca82b2e0c901c681b886df67dc97a2812f92d0b2af1ca4e3b7e909b6f6bda308c1f4f39707f1b4ebb502eba6fbdd02d0bca3e701d9fde3eb638ad0a543a5d3fb2183c5b712ad96f309cec2ed04dbf7d102cfccb578e4dd6feee721d69920b9e5149a8f018b000701c00187eb02000501c00137fd1dfd230b9907001a01c001d2010005039901c102000b9f28fd09861cbdb3f6f7c5118b9f9494c30c9aa8c5a0f907e299e6a0cd05d98ab1b1c102cbb3a28aef01c6ebc7d3a96893e2bdf72fabf2cad91cb3f7f9cf09bbfda8c508c6bd83b107f5d1e9a302ece9d6bb02d1f0cde101daf2cdbd63bfddb343c9dcad21959f9112b781f509d3d6ab04debba702d180a379a5bb70aae121e89f20b9e514a4f9018b000701d90189bd02000601d9019b1dfd230b9f06001a01d901c001020000020218012e025f150215021d0a020605101600070db20113a902000ba7298509861cd1d682b99d1197b3cea2ab0ca380a5cfb107e7dda3c9e505dd919a8bb902cd9f8bedf701c7f9878ee168ddf1b8bf2fcdcaeb911cc893a6d709c2dbe29d08ccc7eea907fba3918b02eeeda4e302d3e185d901dc8eafd561000501c10143f9e7c521acec8912c490cd09dac5d304e1eaef02d2f08b79fbe36be79b2280a720b9e514b3b127000701c1018bd501e2c96df538c31dfd230ba70e001a01c101a801020000139d02000bab298909861cdbe7889a89119dbdeba99f0ca7ac95e6cd07eabf829eb105df94ceb8b502ce9580dfbb01c8bfe6ecbd6982f8f5e32fdeb6fbad1cd2a0fd9b09c68aff8908cfcda3e507fe8be4ff02efef8bf702d4d9a1d501dcdca0e166000601be0191ed9121b8d2c512cad7f909ddfda704e3c2d302d3e7ff7aa6f76be79b228cab20b9e514bacd26000701be018ce102000601be01d71dfd230bab06001a01be019c010006038301ad298b09861ce0efcb8abf11a0c2f9ecd90ca9c28df29b07ebeff1c8d705e096a8cef302cecffb989d01c8e396dbab6995bcd4b52fe6ed83bb1cd7a7e8bd09c7e2cdbf08d18ffec307ffc08ef902f0afffc102d595afd301dd8399a75c000601c5019deff721bec5e312cdfbcf09dfd99104e4aec502d4a3f97abcc16be79b2292ad20b9e514be9b26000701c5018da702000601c501e11dfd230bad06001a01c50197010008038301138702000bb3299109861cf08993dbe111a9d2a5b7870cb083f6958507f082bfc7c905e39bb792ad02d080eac2c301c9cda6a7f569cd87f0ab30808f9be51ce6bcaaa309cce9b8e108d5d88edd0883dd8ce702f1f2da9f02d6c9d9cd01ddf882f961000501be0144c1f8a921d09fbd12d7e6d109e4eccf04e6f29b02d5d7e77afd9f6be79b22a4b320b9e514c98527000701be018ef902000501be0138ff1dfd230bb307001901be01138602000604b501bf299d09861d8ebca4fea511bbf0fccbe30cbd87c6dad907f8a7dbc5ad05e9a5d499a102d2e2c9978f01cba1c5c1896abc9ea89730b2d3ccb91d84e5adef09d6f78fa508dee8af91088c9788c302f4f88fdb02d9b2adc101dfe1d69d5c000601bc018a898d21f3d2f112ebbcd509ef93cb04ebf9c702d8bfc37bfedb6be79b22c8bf20b9e514ded926000701bc01929d02000601bc01bb1dfd230bbf06001a01bc01e50101000001070081000bc929a709861da7e6f3b0b311cb8ac59d8507ff9c8898eb05eeae9789d702d589adb2f901ccd2b4ebaf6b98f181b130dce1f4ff1d9e87c69909dfad97b308e6b5f4e708939cdaa502f7bcd1cd02dbdef3b701e1a4b0fb61000601bb01c6978b2291938712fbef8309f7dedd04f0958102daeba57ceacd6be79b22e6c920b9e514f0df26000701bb0194fb02000601bb01ed1dfd220bc906001a01bb01cb01000502f301c702000bcb29a909861dacefb6a0e911ce8fd3e0bf0880ccf7c39105efaff1a09502d5c4a7ebdb01ccf5e4da9d6babb4e08330e597fd8d1da38eb1bb09e184e5e908e7f8cfc50894d1849f02f7fdc59702dc9b81b501e1cba9c15a000601b801d299f1229786a512ff92d909f9bac704f180f313000501b80180976be79b22eccb20b9e514f4ad0e000701b80195c102000501b80139f71dfd220bcb07001a01b801c601000502f3010bcf29ad09861db780bc81d511d499f0e7b30883aed697dd05f1b3a5cd9102d6ba9cdd9f01cdbcc4b7f96bd0bc9da730f6848da91dad9c87ff09e4b482d508eafe85810897b9d89302f8ffacab02dd939db101e2999acd57000601bb01ea9fbd22a2ece11385da8509fcf29b04f2d8d713000501bb01abab6be79b22f8cf20b9e514fbc90e000701bb0196cd02000601bb018b1dfd220bcf06001a01bb01bb0101000012b702000bd129af09861dbc88fef28b11d79effaaed0884dfc5c28305f2b4ffe3cf02d6f597968101cddff4a6e76be2fffbf930feba95b71db2a2f3a109e68bd18b08ecc0dfdf0898ee828d02f9c09ff502ddcfabaf01e2c09393018afc85e745f6a2a322a8dfff1388fddb09fece8504f3c4c902c3b5d17dc0f56be79b22fed120b9e514ff970cf0db06bee103979301e2c976d73a951dfd220bd10ae509ff0983038101e701a5694d372321150f0b070503011312b6010201be00370101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 211 0xfe5021b020377030215020109040103080e1200052c01e10100050601bf0100050601b90100052001b70219030c0c080f010423070101181b1002030112050200000fa91b000506019b01000506019701000506018b020100000f810700050601f90100050601f30100050601eb0100054f01d7021a0401890615040f0907060b010c050200000ed1020206010f0910181b0202191403100206010112050ecf2d00051701cd023634380101060605010501010c050ecb020300000ecb1800050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block4 (.nil))
      36 251 0x11b10200050601a90100051d019d02050e0604291e0118100a15020c05119b02030000118d0201000011850213072715051129090a0101010c0511832f00052301f70100050601ef0100051d01d5025a140a1816020a22030103160c0510d31200053901cf0100053901c3021803010e0a30090802050439060201010101121500053901c102040e060f1d0301140416012920010e0510bf1400053701b90100050601af0201000010ab021206011817190635160404080c0502000010a3021c06021f2718021008151b010c0510a102030000109102040318152a0601120701180d04080e050200000ff3020100000fe902015000470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1381,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block5 (.nil))
      36 160 0x13e90200050601e30100050601d50100050601c30100051f01ab020619041a0b0d0e09010c260f07010e0513a90203000013a11a000506019b0201000013890700050601e90100052101cf026b09160604141205010f020718181108100512cd0203000012c91c00050601bf0100050601b90100050601af0100050601a10201000012850700050601e90100050601d70201000011bd02010900450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1381,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 231 0xfe5021d031814041813052d030306080104010101121600052801e10100050601bf0100050601bb0100051c01b70209170428140109010130090305080e050200000fab17000506019b01000506019701000506018b020100000f810700051f01fb0215090718181404181404070f01020e050ef91400053d01f30100050601ed0100055001d7020502061e20193c07010403010c050200000ed10220151a0c0d0b0a01012a0703010c0302030112050ecf2c00051901cd02150402103d0904050119100701190e050ecb020300000ecb1a00050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1381,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block7 (.nil))
      36 263 0x11b10200050601a90100051d019d02051a061701181803070706020c05119b02030000118d02010000118502030b01300112065e1a180d140d030e0511833100052501f70100050601ef0100051f01d502250d0c0a2b0718180603070104040e0510d31400053701cf0100053701c502040e0b2e040c05040201390c03010e1100054101c1021902031501041810080d04071f240204100510bf1600054101b90100050601af0201000010ad02020301030201190b0b1a5c12031f10080910120502000010a3020b141b1108130201010f0a11070b0d01100510a102030000109302040502182520020118150c0e01010e050200000ff3020100000feb02015a00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1381,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block8 (.nil))
      36 190 0x13e90200050601e30100050601d70100050601c50100051b01ad02010d450801043c0d02010a0513a90203000013a116000506019b0201000013890700050601e90100051f01cf02111208041801290631060f0d00055a0112cd0200052901c90100050601bf0100050601bb0100051d01b1020a1b0b3e06030144020101010c0512af0203000012a10201000012851e00050601e90100050601d70201000011bf022f1f02250404030d230e070201010e0511bd02031c00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2224 0xda32af909861487bd8796df098f84bdb8f106d7e9d7dcf5038581bf92fb01e9b48ca4fd7aa1b18da337c9adcbed21ac81e0db0b8ed5f5c90a84df80a509ace4b79703ac9fd5b7038ef6e7dd01efadd7eb74e5dd8f56000501b20198e7fd03001101b2018eb0b75a94fd27f6a317fa950c000701b201b68302000b01b201a301001a01b201c5010005049301b902000dad2b8309861496cbad98b10995f3daadff06dceeb9ddbb0387a6c8e4d501eae3f8bcb37afdbf8dad37f39cd7c321c5919af50b9785dea70a8ca6f48b09b3ea88f903aee2a6d90391a3add301f0e281e575bddc8158000501b201b2c9b303001101b2018f9bd95a94fd2894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201b8010005048d01a902000db92b8f098614a8dcc19aad099e92e3bac306e2f495de8f038a86a193c101ecb6faa5a77bec838db938a5bbcbf721e3a3e0e10ba18bf5cb0a95b0b29f09bca484d503b1e5bbb503948c81c701f2bab49176a7a7bd58000501af01d1bea703001201af019cb55a94fd28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01a8010006048701bb2b91098614abdfaf9ad7099fc2cfd1f906e3f58fde9d038ac0eff0d301ecda8ff6e57bfeb98dbb38adebb4d521e8a6ecb30ba2e2a4910a96f1fccd09bdd8aecf03b2a5feef0394c88fc501f2debcc376b8f48754000501ac01d6d1e503001101ac0190b1ef5a94fd28bebb18a5bd0c000701ac01bc9b02000901ac01200dbb03001a01ac01a50100050481019902000dc52b9b098609a6b1ecc78706e8f9f1dee3038ce5f9c2ad01ee89fc8e9b7cdac78dc538d7dac0ab2281b6a6cd0bab928cef0a9eb9f0b309c4de80b103b4e8d0910396f4d5bb01f492e6bd7790f2f940bd808722f0b39b5a001201ac019d915a94fd28dcc518b7c30b000701ac01bee502000b01ac01c501001a01ac0198010200000f8f02000dcd2ba3098609abf19da4df06ecfdd9df9b038ed0b4b6f501ef96d2d4937da49f8dcd38f999e3a32295c2d5950bb1ebc7870aa4c099eb09caafa89903b6eaddf90398e58db301f5a3888577d7a5a158000501a90185819303001101a90191f2f95a94fd28f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a9018e01000605d001d32ba9098609b080e1eb8106f080c7dfc5039080a0ceab01f08093c8cd7ddbc18dd33992a99dbd22a4cbf88b0bb6eed2d90aa984f8f509cecca68703b8aca8a7039a99b7ad01f68fa19b788c8aff4e000501ac0194bbcd03001201ac01b3a75a94fd2986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac0187010100000f8102000dd92baf098609b490a6b1a306f383b5dfef0391b08ce5e101f0e9d4bd877e92e38dd939abb8d7d722b3d59b810bbbf1deab0aadc9d7ff09d2e9a3f503b9edf2d5039bcde1a701f6fbbab178c0f0dd58000501d501a3f68703001101d50192f3d55a94fd2998d918dbcf0c000701d501c3f902000b01d501d901001901d5010f80010200001f01011b0a0e0513090306030101192c01010201140000002b3512011701140311090a29000a0ab2010ddf2bb5098609b89feaf7c506f686a3e0990392dff8fd9701f1d395b1c17eca858ddf39c4c891f122c2debdf70bc0f4e9fd0ab28eb78909d786a1e303bbafbd83039d828ba101f7e7d3c778f5d6bb4f000501a601b3b0c103001101a60193b4835a94fd29aadf18e6b90c000701a601c5bf02000901a6011f0ddf03001a01a601f901000507ed01e502000df12bc7098606ff8eede1970396efbdc3b901f48fd88eef7fefeb8df13a8ff6c0bf22effaa6d90bcffe8cf30abfdcd4a709e3dd9bad03bff49c8d03a19f898f01faac9f897a9487d54c000501a401e1dfef03001101a40194f58d5a94fd29e0f11986f70c000701a401ca9102000b01a401f101001a01a401e401000507dc010df72bcd0986078291dbe1c103989fa9daef01f4f99983a90180a78d8df73aa985fad922ff83c9cf0bd58198c50ac4a1b3b109e7fa999b03c1b5e6bb03a2d3b38901fb98b89f7ac8edb34a000501a401f19aa903001201a401b5bb5a94fd29f2f71991e10b000701a401cbd702000b01a401f701001a01a401dd0100050485010dfb2bd10986078493cfe1dd039994c7959301f5bfc4a6a50180cbf98dfb3ab9e5cc95238989e0f30bd8adf5d10ac7a4c88d09eae2ed8f03c2b6edaf03a3cbcf8501fbe0c9837aec86c740bd808723fbc1a552001201bf01e0af5a94fd29fefb1998fd0b000701bf01ccdb02000b01bf01fb01001a01bf01d901010000290c1318110613010504141502120701101600070581010ed702000dfd2bd30986078594c9e1eb0399cf95f2a501f5e2d9f7e30180deaf8dfd3ac295b4f3238e8cecc50bda84a4970ac8e692bb09ec97978903c2f7b0e903a487dd8301fc84d1b57afdd39140bd80872480d4e311cae8df5a000d01a20195f5e95a94fd2a84fd199ccb0c000601a20103cd9d03000901a2011e0dfd03001a01a201d60102000001070081000e892bdf0986039caeeea19101f7b5dbe0d70181ccf38e893af4b4a9a723ac9fb2b10be48abbbb0ad1efd0cf09f4d192e503c5fac5c503a6f0b0f701fddd83e17be79ecd40ecf7d3520005019e01d7f28b03000d019e0196f6c55a94fd2aa98919b29f0c0014019e018901001a019e01c901010000000e932be90986039ed3f7f2eb01f8e5c7f88d0182a9818e933b9ea3b4fd23c5aeeccb0becbaa4990ad9b7c4b509fbd6e4c703c8bd96e703a99cf6ed01ff91addb7cbf9dbf419b83a14e0005019501e4bb8903000d01950197e1e75a94fd2ac79319c4a50c00120195011d0e9303001a019501bf010100000eb302000e9f2bf50986018397c58e9f3bd0c2a9b123e3c1b2b70bf6c0bbbd0ae2c182c90a8490e0a303cbc0abc303ac85cae101c4f780af7da8e8fb41d2aae51da7aec911f3c5ed099b80810497f4af02c1c5e90198e2c35a94fd2aeb9f19d9f90cf0db06b9f902f7b701e1a175ff35d120971b0e9f0add09ff0983038101e701a5694d372321150f0b07050301130eb201020198003b0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block10 (.nil))
      26 2223 0x10d502000cc72a9d09861fcfb59ab7b512fcb9c387d308cfebcd83bd06a9bdebd7f102eff999d6bf01dce2a980d973d1fd8cc734c895fa891fc4f3c99f0ac1d198b509bf96a3e108ebfdadab039587b6cb02f9a9e4b901f384baad5b000a01d001e9b3c103000901d001a1abf703000601d001d5cb71a4d525e1c720a1dd16d4910e000801d001b501000601d001e32097220cc706001a01d001d401020000193f0e0f04020102090d30030c120007039f0110d102000cc92a9f09861fd4b9fcb7fb12ffbcb187fd08d19bb99af306aabee5d7ff02f0b3e8b3d101dd85bed29773e4b38cc934d0c5e2e71fc9f6d4f10ac3a7c6fb09c0d7ee8f08edb1d7a50395c7fa8502f9e5f2b701f3ab96835b000a01b901efa2af03000901b901a2979903000501b90186eb8571b6db25e7c920a1dd16d7df0f000701b901b7fb02000501b9013eed2097220cc907001a01b901d001000609b401cd2aa309861fdec3c0b9871385c28d88d108d3fb91c9df06acc0d9d89b02f1a985edf501ddcbe9f59374899f8ccd34e1a5b4a31fd3fcec950ac6d4a48709c3db82eb08f09aab990396c980f902fade8eb301f3f8cdaf56000a0ae001fb808b03000901e901a3eddd03000601e90195f971dae725f3cd20a1dd16defb0e000701e901b98702000601e901812097220ccd06001a01e901c90101000013040318042a080d04191704080a030110000000100202040312202501012b120c0127001004e301d32aa909861fedd1e6bad9138ecad789cf08d88ad6908106afc3c7d8c502f2d8f285ab01deb5aae9cd74c0c18cd334fab4eebd1fe3868f8b0acbd7afd909c89fe1f508f4b7a98703988acba702fc92b8ad01f4ece0b156000a01bc018cccd503000901bc01a6afc303000601bc01d6a77290f92685d320a1dd16e9e50e000701bc01bad902000601bc019f2097220cd306001a01bc01bf01000504dd01bd02000cd52aab09861ff2d6c8bb9f1391cdc589f908d9bac2a7b706b0c4c1d8d302f393c0e2bd01ded8c0bb8b74d2f78cd53582e4d79b1fe8899add0acdadde9f09c9e1aca308f5ebd3810398cb8ee102fccec6ab01f593bc875a000a01c00192bbc303000901c001a79ae503000501c00187ebe172a2ff268bd520a1dd16edb30f000701c001bb9f02000601c001a92097220cd506001a01c001bc010203000601e80110b302000cdb2ab109862081e4eebcf1139ad68f8af708ddca86edd906b3c7afd8fd02f4c3acf9f301dfc281afc5758a998cdb359bf491b51ff792bdd30ad2b0e9f109cea68bad08fa88d0ef039a8cd98f02fe82f0a501f687cf895b000a01e101a4888d03000901e101a9dccb03000501e10188ac8f72d991269ddb20a1dd16f89d0f000701e101bcf102000601e101c72097220cdb06001a01e101b201020000171209260a1006012f01080907020e0000000506030232195422021204151a040e26000e07b3010ce52abb098613a9e4b58cc908e4b9a3e2e706b8cc91d9c302f6e8b6cbcd01e0f1edc6fb75e6a78ce535c5e39d8b2090a1f7ed0adae0d2cf09d5edff9309818ea2d1039ccfaab10380afb69b01f7c999b7510009049a0125c1b2b304000901b501adf4f503000501b5018997b173b3af26bbe520a1dd178aa30f000701b501bfcf02000501b5013ff92097210ce507001a01b501a101010000108302000cf92acf098613c881818fed08f297ddcd8306c2d5d5dacf02fbb2c9ef8101e3d1c5f5e7779ec38cf93699c1b4b720c2c0eca10aebc0a48b09e4fde6df098f99c69503a1d4ccf5038588c28701faccae9371f494fd5e000501b201e6ab9503000901b201b6a5c903000501b2018aedf574e7eb26f7f920a1dd17aeaf0f000701b201c58b02000601b201dd2097210cf906001901b201108202000507b4010cff2ad5098613d189cb90eb08f6a7a293a506c5d8c3daf902fce2b686b701e4bb86eaa177d5e58cff36b2d0eed120d1ca8f970af0c3afdd09e9c2c5e90993b6c48303a39697a30386bcec8101fbc0c19572a8fadb40bd808723f6f7835d000901b301b8e7af03000601b301aea3759dfd2789ff20a1dd17b9990e000701b301c6dd02000501b30140fb2097210cff07001a01b301f901010000000d832ad9098613d78fa791bf08f986fac29106c7dab7db9502fdd7d3c0db01e581b28d9d77fad18d8336c3b0c08d20dbd0a6bb0af3f08ce909ecc5dac509969f97f703a4979e970387b587fd01fc8df8c157000a01b60181fef703000901b601babdf303000601b601d99775c28927968320a1dd17c0b50e000701b601c7e902000601b6018f2097210d8306001a01b601f3010100000ff102000d852adb098613da929591e908fab6e6d9c706c8dbb1dba302fe92a29ded01e5a4c7dedb788d878d8536cbe0a8eb20e0d3b28d0af5c6bbaf09ee87a4f30997d3c1f103a4d7e1d10387f195fb01fcb4d4975a000a01e30187c2f103000901e301bba99503000501e3018beed175d48f279c8520a1dd17c4830f000701e301c8af02000501e30141992097210d8507001a01e301f0010200001010161e0c081b012b080c0405010e0000001705030301010343120304300d0902021028000501010601b9010000000d9d2af3098613feb4bd95e1098af4f8f2cf06d4e6e9dccb0383d1d2fbc501e8cacbb0c379ea8f8d9d37b09e91d3219cf8bde50b89d2e9f70a809aa19b09a8c7b9a903aade8b89038dc2bde3028085a09f018a95808f40bd808724c9f2a961000801b9010594e7ef04000501b9018df08977acd727e49d20a1dd17efab0f000701b601b4bd02000901b601210d9d03001a01b601cd01010000010700810fc902000da12af709861484ba9996b5098dd4d1a1bb06d6e8dddce70384c6f0b5e901e990f6d3bf7a8efb8da137c0fde38f21a6fed5890b8cffc7830a839db5f709abb08d9d03abdf91fd038ebad9df01ef89cfb974d490c540bd80872293d4bf11cae8df099b80810497f4af02c1c5e9018e9afd5a94fd27f0a117f6c70cf0db06b9f903b5c101e1a175ff35d12097200da10add09ff0983038101e701a5694d372321150f0b07050301130fc8010201b9002f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block11 (.nil))
      30 2264 0x129902000be729bd09861dddd0ba9d9511ebb0a2f7f3088df3849f9d05f9908bd2d102d9fbd6dfdf01cfca9ab9b96cdddd8be731b69ed6e91dd3df9abf09f19fde9508f6cab2c108a8adcfcb02fcee90eb02e2e4c59901e4c28a8d5b000501bb0146fac18522cfeaa113ad868d0a91c09304f98f9702c1c5e97ecfeb6b97a323c0e720a1dd15a6f127000701bb019d9502000601bb01832097220be706001901bb01129802000501bb01fd02000bf329c909861dfbed86a0b911fdc1b6f9ef0896928dabe105ff95e7d3a502dcdbaf8ecb01d19d9ca2ad6dcca18bf331e8bdcb9d1df1f1e0ab09fba5f5b908ffd3f0d508b0e7cba702fff1a5c702e5cd998d01e6aab0915a000601bb01c2d1e922f383b513c0dc910a9be78f04fe92e302c1c5e97fd0c76baed923e4f320a1dd15bcc526000701bc01a0b902000601bc01bf2097220bf306001a01bc01fc01000501bc01eb02000bfb29d109861e90808ea2d11289cceefb97089bd1be89b9068399cfd3dd02dec5ea839301d2a9f2e8a56e95f98bfb3289fcee951e85fe8ef30a81ffafd10985da9a8d08b6b8f38f0381f3b3af02e7bdd18501e7c59ee95a000501bc0147f2dd81238abeed13cdeae90aa2d6b70581bfeb14000501bc0180a6af6bf6f123fcfb20a1dd15cafd0f000701bc01a2d102000501bc013be72097220bfb07001a01bc01ea0102000011d102000c8729dd09861eae9cdaa5f5129bde82fd9308a3f0c795fd06899fabd4b102e1a5c2b1ff01d3fcf4d1996f84bd8c8732bc9be2c91ea490d4df0a8c85c6f5098ee3d8a108bef2eeeb0384f6c88b02eaa6a4f901e9adc4ed6000050c9f0148baede523add88108000901e20186c3b703000601e201a78b6ce39524a18720a1dd15e0d10e000701e201a5f502000601e201a32097220c8706001a01e201d0010200001d061912310a06220f010b010c000000061004010c0a02103601010501122d041026000b04d6018d29e309861ebdab80a7c712a4e6ccfe9108a8808bdc9f068ca299d4db02e2d5aec9b501d4e6b5c5d36fbbdf8c8d32d5ab9ce31eb399f7d50a9188d2c70993a8b7ab08c38fecd90386b892b902ebdacef301eaa1d7ef6abdede15a000501bc01bfa4cb03000901bc0189859d03000501bc0181e7b96d99a724b38d20a1dd15ebbb0f000701bc01a7c702000601bc01c12097220c8d06001a01bc01c30101000001070081000c9129e709861ec7b4c4a8d312aaeca8fee508aadfe48b8b068ea48dd4f702e3cacc83d901d5ace0e8cf6fe0cb8c9132e68aee9f1ebda08ef90a94b5afd30996abcc8708c5f8c0cd0387b999ad02ecd2eaef01eaef8f9b6ae186f565000501b801cb82a703000901b8018adbe103000601b80192ad6dbdb324bf9120a1dd15f2d70e000701b801a8d302000601b801d52097220c9106001a01b801bb010006039a019729ed09861ed6c2eaaaa512b3f4f2ffe308aeefa8d1ad0691a6fbd5a102e4fab89b8f01d696a1dd897097ed8c9732ff9aa8b91ecca9b1ef0a99b8bba5099af0ab9108ca95bebb0388fae3db02ee8794e901ebe3a29d6b95ecd35a000501e201dccef103000901e2018d9dc703000501e20182d2db6df3c524d19720a1dd15fdc10f000701e201aaa502000501e2013cf32097220c9707001a01e201af01010000410403150309030c18181818020a040502021200000015080f085011180d020b0a26000a08f8010c9f29f509861eead5f2acbd12c080ab818b08b4aed9af850695aae3d5d902e6e4f38fd701d7a2f8a38170e1c58c9f33a0d9cbb11ee0b5e0b70aa091f5bd09a0f6d4c908cfe6e6a3038afcf1c302eff7cce101ecfe90f56bdc9efb5b000501b801f48aa903000901b80190cacf03000601b801a8c36ebbdd24e99f20a1dd168bf90e000701b801acbd02000601b8019b2097220c9f06001a01b8019f01000601b801a329f909861ef4dfb6adc912c6868781df08b78eb1ddf10697acd7d5f502e7da90c9fb01d7e9a3c5fd7186b18ca333b1b99ced1eeabbf7db0aa3bed2c909a3f9e9a508d2cfba97038bfdf8b702f0efe8dd01edcbc8a16bffb859000504af0123ffe88504000901b80192a19303000501b80183d3b76edfe924f5a320a1dd1693950f000701b801adc902000601b801af2097220ca306001a01b8019701010000000cab2a8109861f88f2beafe112d291bf838708bccde2bbc9069bb0bfd6ad02e9c4cbbec301d8f5fa8bf571d0898cab33d2f8bfe51efec8a6a30aaa988ce109aa8092dd08d8a0e1ff038e80869f02f2e0a0d501eee6b6f96cc5eab761000501bb0197a3bd03000901bb0195ce9b03000601bb01a99f6fa881258dab20a1dd16a1cd0e000701bb01afe102000601bb01d72097220cab06001a01bb018701010000118102000caf2a8509861f92fc82b0ed12d8979b83db08bfadbaeab5069db2b3d6c902eab9e8f8e701d9bca5aef171f4f58caf33e3d891a11f88cebdc70aadc4e9ed09ad83a7b908db89b5f3038f818d9302f3d8bcd101efb3eea56ce983cb64000501bc01a3819903000901bc0197a4df03000501bc0184d4936fcc8d2599af20a1dd16a8e90f000701bc01b0ed02000501bc013deb2097220caf07001901bc0111800102000010e702000cbd2a9309861fb69db0b4d712edab9d868108c8fcb08eaf06a4b989d7ab02edd49084e501dbb2bce9a372f5ef8cbd349ea6eeb31fabe48f850ab9a1afd709b7ceaffb08e4f7dbc90392c4e5a902f6fd9ec301f1c2efff61000a01d201cc899b03000901d2019d93cd03000501d20185eaa970cab725c3bd20a1dd16c28b0f000701d201b4d702000601d201b12097220cbd06001a01d201e60102000015080205180a3d0f0a24050402020e14000701c10110df02000cc12a9709861fc0a6f4b5e312f3b0f986d508cbdc88bd9b06a6bafdd7c702eec9adbf8901dbf8e88c9f739adb8cc134af86bfef1fb5eaa6a90abcce8ce309bad1c4d708e7e0afbd0393c5ec9d02f7f5babf01f290a7ab018a95808f40bd808724d7e6f711cae8df099b8081059eea9102c1c5e90186959d70eec325cfc120a1dd16c9a70cf0db06b9f903b5e301e1a175ff3ec52097220cc10add09ff0983038101e701a5694d372321150f0b070503011310de010201ba00350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block12 (.nil))
      27 2350 0xf02061802180b0d040f040118160e0705011213000b0deb019928ef09861c9996cc87eb10f5c0e0eb8d0c8ae58ea7f707d8a9898de305d1eaf5ceaf02c88dd8afa101c4eececfc7678fa38b992eefd5e2971c8fe6d4c109aff7c6eb08bbccdebf07f1b4ebb502e999ca9502d0bca3e701d8dc92f362c1949d43a5d3fb20eb86df12ad96f309cec2ed04d8b7e902cfccb5788b956feee721d69920a1dd149a8f0187000701c10187eb01e1a16df537fd1dfd230b990e001a01c101ed0101000013db02000b9f28f509861ca8a4f289bd10fec9aaec8b0c91a28ca8d107dcb8cdd48505d4ede3ced902c9bdc4c6d701c5d88fc48167c6c58b9f2f88e59cb11c9eeff7b709b4fad2bd08c091bdc907f5d1e9a302eadb94c302d1f0cde101d9d0a5f566000601c101c9dcad20fcd3a912b781f509d3d6ab04daf9cf02d180a378cbc370aae121e89f20a1dd14a4f926000701c10189bd02000601c1019b1dfd230b9f06001a01c101da01000501c101c302000ba728fd09861cbcb7fa8bd5118ad4e2edb30c99f3b4a9c907e1f7feb1dd05d8f1cbcf9102cba7ffbb9f01c6e4e689f968909d8ba72faaa4bfa91cb2fca5ff09bbd48cd508c697e78107fba3918b02ecdda2ab02d3e185d901daeb94cd60000501c10143f9e7c521948ee112c490cd09dac5d304dea6d702d2f08b79a1ab6b97a32280a720a1dd14b3b127000701c1018bd502000601c101c31dfd230ba706001a01c101c201000501c101b702000bab298109861cc6c1be8ce11190dabeee870c9e9c88aa8507e4d7d6e0c905daf3bfcfad02cc9d9cf5c301c7ab91acf568b5898bab2fbb8490e51cbd82bda309bf80e9e108c99afbdd07fe8be4ff02eddea99f02d4d9a1d501dbb8cbf960000601c10191ed91219fecbd12cad7f909ddfda704dffd9b02d3e7ff79cc9f6b97a3228cab20a1dd14bacd26000701c1018ce102000601c101d71dfd230bab06001a01c101b60102000013b102000bad298309861ccbc6a08da71193ddaceeb10ca0b0b2aaa307e687c2f7ff05dbf4b9cfbb02ccd7ebd2d501c7cea6feb368c7bf8bad2fc3b3f9c31cc285c8f509c0d798a708cadcc68b07ffc08ef902ee9eecd902d595afd301dbdfa7cf66000601be019deff721a5dbab12cdfbcf09dfd99104e0e8bd02d4a3f979e1d96b97a32292ad20a1dd14be9b26000701be018da702000601be01e11dfd230bad06001a01be01b001000602ff01b3298909861cdad4c68ef9119ce5f6efaf0ca6edb0aafd07ea9787bea105def7a7cfe502ce87d7ea8b01c8b7e7f2ed68fee18bb32fdcc3b3dd1cd18eebeb09c5daa3f908cfa1a5950883dd8ce702efe0b78702d6c9d9cd01dcd3bad15c000501c10144c1f8a921b7a7f512d7e6d109e4eccf04e3aaa302d5d7e77aa2876b97a322a4b320a1dd14c98527000701c1018ef902000501c10138ff1dfd230bb307001901c101139f0101000012ff02000bbf299509861cf8f192929d11aef78af1ab0cb3e7acacb107f2b690cae505e4fd83d0b902d0e7b098f701ca8ae9dbe169eda58bbf308ee2a8911cefa1b1d709cfe0bb9d08d8aae3a9088c9788c302f2e3cbe302d9b2adc101debbe0d567000601be018a898d21dac18912ebbcd509ef93cb04e8adef02c1c5e97ba2e36b97a322c8bf20a1dd14ded926000701be01929d02000601be01bb1dfd230bbf06001a01be01fe01020000000bc9299f09861d9288fc94fb11be85b0f2fd0cbeccfeadc707f9a5adbff305ea81e5d0ff02d38cb9ead101cbbad5f3976ac9b38bc930b8d1b3e71d88b0ebf109d890a3fb08dff2d78f08939cdaa502f5a69d8502dbdef3b701dffdab8363000601d701c6978b21f7ebaf12fbef8309f7dedd04ecc69913000501d7018e856b97a322e6c920a1dd14f0df0e000701d70194fb02000601d701ed2097230bc906001a01d701e3010100001d150c0f050e04160324080301010e14000803a101df02000bcb29a109861d978dde95c111c1889ef3a70cc0e1a8ade507fad599d7a905eb82dfd18d02d3c788c7e301cbddebc4d56adbe98bcb30c1819cc51d8db3f7c309d9e6d2c108e1b4a1bd0894d1849f02f5e6e0bf02dc9b81b501e0a486d960000601ce01d299f121fdda9d12ff92d909f9bac704edb1bb13000501ce01a3bf6b97a322eccb20a1dd14f4ad0e000701ce0195c102000501ce0139f72097230bcb07001a01ce01de010200001a0707111b181601171a13060c12000b04e801cf29a509861da197a296cd11c78dfaf3fb07fdb4f2869505ed84d3d1a902d4bca6828701cca496e7d16b80d58bcf30d1e0ee811d97ba8ee709dd93afcd08e4b7b6990897b9d89302f6e7e7b302dd939db101e0f1be8556000601cd01ea9fbd2289b7f91385da8509fcf29b04ef87ff13000501cd01ceb36b97a322f8cf20a1dd14fbc90e000701cd0196cd02000601cd018b2097220bcf06001a01cd01d301010000212b042e0502070c01010a100007039c0112cf02000bd129a709861da69c84979311ca90e8f4a507fee4de9dcb05ee85cdd1b702d4f6f4df9901ccc7acb98f6b938b8bd130da90d6df1d9cbd9ab909dee9de9308e5f980c70898ee828d02f7a8aaed02ddcfabaf01e19899db5b000501bb0145f6a2a3228fa6e71388fddb09fece8504eff3a102c1c5e97ce3ed6b97a322fed120a1dd14ff9727000701bb01979302000601bb01952097220bd106001a01bb01ce0102000012c502000bd529ab09861db0a5c8989f11d096c4f4f90881c4b6ccb705f087c1d1d302d5ec9299bd01cd8dd7dc8b6bb7f78bd530eaf0a89b1da6c3b1dd09e296bb9f08e8fc95a3089bd6d68102f8a9b1e102dec7c7ab01e1e5d18760000601e0018ea7ef229b84c3138fc5870a8285d904f1c9e513000501e0018ee16b97a3238ad520a1dd1586b30e000701e001989f02000601e001a92097220bd506001a01e001c4010200000a06220e6e030601181d080c0c00000010050101010b230e020a471702010e24000a01bf010bdb29b109861dbfb3ee99f111d99f8ef5f70885d3fb92d905f38aafd1fd02d79bfeb0f301cdf798d0c56bef998bdb3183ffe2b51db5ccd4d309e799c6f108edc0f4ad089ff3d3ef02f9eafc8f02dffbf1a501e2d9e489018a95808f46b2b0a122acd18d1399b0890a87999704f48bcb02c1c5e97dcf8f6b97a3239cdb20a1dd15919d0cf0db06b9f90399f101e1a175ff3ac72097220bdb0add09ff0983038101e701a5694d372321150f0b070503011312b5010101b5002d0101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xfcf020d050108110a3c01012c030106070403040112050200000fcb0204020c111813160101011817010c0c0110050fc9020300000fc73700050601bb0100050601ab0100050601a701000506019b010005060191010005060189020100000f830700051c01fb021626182c0b0d041305050b0701010e050200000ee71700050601df0100050601db0100051f01d902482b01270c0103060305030201020e050ed7020300000ecb1a00050601c1020100000eb502010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block14 (.nil))
      36 261 0x11bf02160311220c1c370a020604040c0511bd0203000011b11900051a01a1020d0c1d0718180f19050813010c05020000119915000506018b0201000011830700050601e90100052101e1021e1232090807200d0601050305050102100510df1600052301d70100052301d302480e1e04181302010101040e1b0303090b02120510d11800053101cd0100051601c10205020d1e6a0d0705080502000010bf0201000010b5021104150641060b2519010a0510b30203000010a5020d301105020c23070a0107010c0510a302150401010118140818050801031902180c0106020301160504000010855b00050601fb0100050601f5020100000ff302010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block15 (.nil))
      35 228 0x13f1020f060718171d0d06012f130202010101100513ef0203000013df1d00050601c50100050601bb0100050601b50100050601a30201000013810700050601e70100055501e1023208191504110501011e120211020301100512df1600051901d70211151d050e0a09080402311701010e0512d51400051b01d102130403131c0126070101181b07030508100512cf0203000012c70201000012b90207040e1d193017080608010101013100052e01129b0200050601ff0100050601ed0100050601d30201000011c70211041b0c0c2108071f1d010503040e05021900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1373,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xfd1020a0b0b10140416170101011c0d1c030110050fcf02140b11191f420807040403050c050400000fcb0201010407180f0702741123290301020210050fc9020300000fc74600050601bb0100050601ab0100050601a901000506019b010005060191010005060189020100000f830700051a01fb021114074202033a03040701010c050200000ee71500050601df0100050601db0100053801d9021804180f1d181508060804020c050ed71200051b01cd0219032c040421080101012d021402020210050ecb020300000ec1020100000eb502012400430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1373,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block17 (.nil))
      36 284 0x11bf020c0d1817191401021908050803190e0511bd0203000011b31b00051a01a3020b0211151a180603390708010c05020000119b15000506018b0201000011830700050601e90100051f01e1020810030b1c0a46021809040802020e0510df1400052101d70100052101d3021a18130302180b0c010b0524050a0204100510d11600055201cd0100053501c3020b0e18170b0e080209020101011619130304120510c1020204061918166d010815010621020509102a00054401bf0201000010b5020601020301131926261811080c0510b30203000010a5020902042c06120c080143060101010e0510a3021a131605151d3207040307020c0504000010854500050601fb0100050601f5020100000ff302010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1373,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block18 (.nil))
      35 222 0x13f10218180b36060d2301020b030601020e0513ef0203000013df1b00050601c70100050601bb0100050601b50100050601a30201000013810700050601e70100055101e10204032d030d222a060102100303010e0512df1400051901d7020605150a140e3a420616021802170e0512d51400051901d302341d0d0501010f09170a040405030e0512cf0203000012c70201000012b90212071931031307180b0c010405102f00052e01129b0200050601ff0100050601ed0100050601d30201000011c7020c0a02170e1c04023102070a02040e05021900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block13 (.cons rankEight1155Head1279component_07Block16 (.nil)))
      14 1222 0x15a70200053c01e3021205010e090118270201031b18020c0b100514e11600051b01c1021505020e1f0a1d0302072d03020a0b02100514bd0203000014910201000014830201000013fd02012a001401010601e901e528bb09861b969ad7f9cf10a6f6b4e2c90bd2d4caa1eb07b4cd8cace705b7d291cbc303f0f1c3b5f902bc99d9b9cd02aa90f5a0af01bddc9c88fb0187c1efbda163b0a78ae52d95fabf8b1b8d96a5ed0984b28ccf0894a3d19307cce4a8d102dc8bf0b102c4a1b89b01d0edc3b75ef7cd9940ed8b9f1fd2c4b311d7f7b709a1efa904c2d2f502c3b5d173ddb16be79b20b9e520a1dd13bca30199000701dd01f9cf02000501dd0135f91dfd260ae507001901dd0115a30101000059020211071603040c0802010c00000016000606a8010501da010af728cd09861bc3c5c9fec510c29092e5c30be68bc4a3f907c0fbd9ffcd05c0dadbccc103f7aec1b6d302c0a99dffef01c098dee6a964d68d8af72de1a8edd91bbab28ecf0993bbafc508a1f1eeb107d9bba29b02e0d0cfbb02c8beb68901d3c9fcbd6095feb341d9a4b52087aa9111f5b8bd09b1a9e304ca98a702c7d19b759ebb6d9b8920eff720a1dd13dce1018e000601e00102fec503000501e00136d31dfd240af707001a01e001df010100001f03022b0516020a0c19140502060904030112180007068c0114bd02000b8128d709861bdcddb481a310d19eb8e7950bf0f196a58f07c7eaf6f4db05c5dfbdcd8703fafb87b78502c2cea7d1c901c1c8cafddf65b29b8b812e8b97f9af1bd3c1c8e9099beb98a308a9b9e29707e0c0f3fd02e393a0dd02caeafbff01d58bc6eb60edfda54295b2b320a4d4b71285eaeb09b9f4f504ceb0d102c9fcfd7689dd6dfeff218e8120a1dd13eee70192000701bd0181a302000601bd01851dfd240b8106001a01bd01bc01000504c1010b8f28e509861bfffee2858d10e6b2bae9bb0bffffbca6e107d1b9ec98d505cce693cde902c5e8ceddc701c3bee2b89166b3958b8f2ec5e6d6c11bf6d79aa709a7c7de8d08b484ead907eaaf99d302e6d6f8f302ce8fddf101d79ac8c561e995ab42e9c5fd20cddcb9129ce4c509c5f7db04d49fbf02cda0d3779ff36f8af121b88f20a1dd1488890188000701c001858d02000601c001cb1dfd230b8f06001a01c0018d01010000148102000b9328e909861c8a88a6869910ecb896ea8f0c84a890a79d07d499c4c7c105cee887ce8502c6ddec97eb01c4858ddb8d66d8818b932ed6c6a7fd1c80ddb1cb09aaf4bb9908b787ffb507ed97edc702e7d7ffe702cf87f9ed01d7e7fff1628caebf4381cbc920d9ba9512a3abf109c9afaf04d5f68302ce98c777cae76fb2ed21c49320a1dd148fa50191000801c4019901000601c401df1dfd230b9306001901c4011480010200000107008113fb02000b9528eb09861c8f8d8886df10efbb84eab90c86bcbaa7bb07d5c9b0def705cfe981ce9302c798baf4fd01c4a8a3accb66eab78b952edef690db1c85e0bd9d09accae9df08b8c9c9e307eecc97c102e898c3a102cfc487eb01d88edbc7629dfb89438dceaf20dfa98312a6cfc709cb8b9904d6e1a502ced4c177e0a16fc6eb21ca9520a1dd1492f30cf0db06b9f90386df01e1a16df537e91dfd230b950add09ff0983038101e701a5694d372321150f0b070503011313fa010201c8001b0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2362 0xda12af1098613f99fdfb9df0988c8cea5f106d38acabdf50382edc4e1fb01e88ec2edfd79cad3e4a337a1f7c4ed2194ae8fdb0b86e4dac909fdcfd1a509abb08d9d03a9eff0b7038ebad9df01ffc390a10189c7db56000501b90124c0b99704000801b9010596afdb04000601b901cbb777d0e327f0a1208fd717f6c70e000701b601b5c102000901b601210da103001a01b601d501000909d101d302000da32af3098613fca0f587dd0989f7d88f9306d48afcad9f0383a7f2dab101e8b1c4e9b779dcffbda937aaa2d6872199aeb3d10b88ba919b09ff90afaf09ace4b79703aab08fe5038ef6e7dd01efadd7eb74a4b2ed58000501b20198e7fd03001101b2018de0e55a94fd27f6a317fa950c000701b201b68302000b01b201a301001a01b201d201000509cb01c502000dad2afd0986148ba6e18dd30990e3899dbd06d98cf5d9f10385cbd8b4bf01e9e0ced2d97ab8d9fac737d3faac8921b2afe79f0b90e5a2b50a86d485e109b3ea88f903acf1accb0391a3add301f0e281e574fc80c358000501b601b2c9b303001101b6018ecbcb5a94fd2894ad188c9b0c000701b601b8cd02000b01b601ad01001a01b601c4010203000706e901b502000db92b890986149dade2e1c70998fdc4958906df8fa0f5ed0388a9ec878301ebb2dab7b57ba6e090eb3885fd93a521d0b1bee30b9ae5eaa10a8fd8ba9d09bca484d503aff2e8df03948c81c701f2bab49175e590f758000501af01d1bea703001201af01cbdf5a94fd28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01b4010006048a01bb2b8b098614a0aef8afc5099aaccdfeab06e08fd2e5970388e499ffb901ebd5dcb2ef7bb98be9f1388ea8a4bf21d5b1e2d90b9cbba0f30a919998a709bdd8aecf03b0b3888d0394c88fc501f2debcc375f6d3d554000501af01d6d1e503001101af018fe18d5a94fd28bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af01b1010006088301c52b95098614afb4e4b5bb09a197ff8cd506e591cc91e9038b87ffd9c701ed84e69c917c94e6a78f38b7fffac121eeb396a70ba4e6b28d0a98dceed909c4de80b103b2f4a4f30396f4d5bb01f492e6bd76cea1ab4098f7d522f0b35b0012099e0190cbf35a94fd28dcc518b7c30c000701ac01be01000a0c8e01200dc503001a01ac01a5010100000f9b02000dcd2b9d098609a6d4a6b1dd06e99393cf91038cf1b7bb9f01ee90ee89f97cde958ba738d9acbfa92282b4a5ff0babbc8cd50a9edfe78109caafa89903b4f5a2ab0398e58db301f5a388857794aca358000501a90185819303001201a901a1ab5a94fd28f4cd18c5fb0b000701a901c0ed02000b01a901cd01001a01a9019a010006048501d32ba3098609aae1c3edc306ec94a99d8f038ea0c1a4c101eef9f3fca77d959896b938f2adf2f72291b591e10bb0bcb0cb0aa3a2819f09cecca68703b6b680b5039a99b7ad01f68fa19b77c8f4bd4e000501b00194bbcd03001101b00191e1b55a94fd2986d318d0e50c000701b001c2b302000b01b001d301001a01b0019301000809b9010f8d02000dd92ba9098609aeeee1a9a906ef95beeb8d038fcfcb8de301efe2f9eed57dcc9ba1cb398bafa6c522a0b5fdc30bb5bcd4c10aa7e49bbd09d2e9a3f503b7f6debf039bcde1a701f6fbbab177fdbcd753000501ac01a3f68703001201ac01a1bf5a94fd2998d918dbcf0b000701ac01c3f902000b01ac01d901001a01ac018c010200000f8502000ddf2baf098609b2fbfee58f06f296d4b98b0390fed4f78501f0cbffe1837e839eacdd39a4b0da9322afb6e9a50bbabcf8b70aaca6b5db09d786a1e303b9b7bcc9039d828ba101f7e7d3c778b284f158000501a301b3b0c103001101a30192e1c95a94fd29aadf18e6b90c000701a301c5bf02000901a3011f0ddf03001901a3010f840200050882010df12bc1098606fb9a95a38503958bf2b2eb01f38791b88d7fa8a7ce9339efb4f4fd22dcb9accb0bc9bde4990ab9ed84b509e3dd9bad03bdf9d6e703a19f898f01faac9f8979cfddbf49000501a301e1dfef03001201a301a1e75a94fd29e0f11986f70b000701a301ca9102000b01a301f101001a01a301ef01000507f7010df72bc7098606fe9baaf1830396bafc9c8d01f3f097aabb7fdfaad9a53a88b6a8cb22ebba98ad0bcebe888f0abeaf9ed309e7fa999b03bfbab4f103a2d3b38901fb98b89f7a84a5d94098f7d523f19aa951001101a70194e1f15a94fd29f2f71991e10c000701a701cbd702000b01a701f701001a01a701e9010100000ee502000dfb2bcb098607809c8ecfd70397afd88cf901f4b69ba1af018084828bb13a998ccaff22f5bae0990bd1e8f5b30ac1b0dae709eae2ed8f03c0baf3cd03a3cbcf854a000601a701a7ab9503001a01a7018ccd5a94fd29fefb1998fd0b000701a701ccdb02000b01a701fb01001a01a701e4010200000ee302000dfd2bcd098607819cc0bf810397ea8685af01f4d99d9ce9018096ade4b73aa1b7dc9922fabb848f0bd3beac850ac2f1b8f109ec97978903c0fb92fb03a487dd8301c0cae6ff7ab8edf34098f7d557000501c901c0fddd03000d01c90195a1fb5a94fd2a84fd199ccb0c000601c90103cd9d03000a01c9010dfd02001a01c901e201020000052d030a08067602270d14010c000000071f1b020c0309019020110a21000a03e8010e892bd9098607879eebdafd039ac899d7f301f6aba981c5018184b3fadb3ad3bac3b52398bcdbd30bddbef3f10acbf5edad09f4d192e503c3fccf8f03a6f0b0f701c1d9fdab7ba1fea740c8d4b94e000501a501cdffe103000d01a50196a28f5a94fd2aa98919b29f0c001201a5011e0e8903001a01a501d501010000010700810ecb02000e932be30986039cebffb28101f7dab2eae70181e08eb7f93afd9299b723b1be8fa10be5ea858b0ad3b9c3df09fbd6e4c703c6bdebf503a99cf6ed01c2e3d2e97bf9cbfd40f6c6a3550005019801dac1db03000d019801978cf55a94fd2ac79319c4a50c00120198011d0e9303001a019801ca01020000000e9f2bef098601f9acbecfc30182ce94ce9d3baf9580d323cfbfe6e50befeaccf70adcbdf89b0a8490e0a303c9bfa88903ac85cae101c488eccd7ce2dcb141adceef1d96fc9b11e9c4870995ecc30495c8cd02c091fb01988d895a94fd2aeb9f19d9f90cf0db06b6ab02f5e501e0a375bd35b320851c0e9f0ad709ff0983038101e701a5694d372321150f0b07050301130ebd0101019b003f0101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block21 (.nil))
      26 2232 0xcc12a9109861faed7b3d6e912e8e7d29abf08c6f4f6e99106a2f7f0de9502ecfca7cddb01dafde4c89d72daa2b2833491e18b8d1fa4a0d3bb0ab6e09be909b5acadc508e7e0afbd0391e48f9702f7f5babf01f188efc158000a01bc01c3a402000a0fbe019bf2f303000501bc0185ca9770eec325cfc1208fd716c9a70f000701bc01b5e302000601bc01c52085220cc106001a01bc01ed01000506ae01e302000cc72a9709861fbddd9fdcdf12f1eb9384b908cb8294a4f706a5f986ac9302eeabb1b6fd01dbe6eabacb7391a5bd9534aae2bedb1fb3a1bf9d0abbe0bfdf09b9eec7e308ebfdadab0393a4eda102f9a9e4b901f1fcc1c75a000a01e501d4e78303000901e5019eb3a503000601e5018aa171a4d525e1c7208fd716d4910e000801e501b501000601e501e32085220cc706001a01e501e2010200000e0201031808101818062702030a07030102120000000f012e070b1044040c0a02010c28000b09b901c92a9909861fc2df9989b112f4eca8d2b708ccb19e8e9906a6f9b89bbd02eee5dfafb301dc89ecb68573a3d1969b34b38dcff51fb8a1e3930abdb5f6b109bbafa5ed08edb1d7a50393e58ccf02f9e5f2b701f2a387c956000a01d401dad2cd03000901d4019f9e8b03000601d4019fcf71b6db25e7c9208fd716d7df0e000701d401b7fb02000501d4013eed2085220cc907001a01d401df010100000d0c18041411050211021d1701090f011016000804c701d902000ccd2a9d09861fcce38be2d512faeed3eeb308cf8fb1e0dd06a8fa9bfa9102efdabba09f01dccff0acf973c8a8c8a734c3e3f2a91fc2a2aaff0ac0e0e3d509beb0e28108f09aab990394e5cbab02fade8eb301f2f093cd5a000a01b901e6a9e103000901b901a0f3d703000501b90186caab71dae725f3cd208fd716defb0f000701b901b98702000601b901812085220ccd06001a01b901d801000604c701d32aa309861fdbe8f7e8cb1383f294d8ad08d39ccf9cc306abfbb1c88f02f189c589c101ddb8f69fa773ffabd3b934dce5a5f71fd1a396e10ac5e187cb09c2f2fc9f08f4b7a9870396a6a9b502fc92b8ad01f3e3e5d356000a01bc01f7ecbf03000901bc01a3b48903000601bc018ab57290f92685d3208fd716e9e50e000701bc01bad902000601bc019f2085220cd306001a01bc01cd01000506a501cb02000cd52aa509861fe0eaf1959d1386f3aaa6ab08d4cbd985e506acfbe3b7b902f1c3f381f701dddbf89ae17491d7acbf34e590b7911fd6a3bad70ac7b6be9d09c4b3daa908f5ebd3810396e6c8e302fccec6ab01f48aabd55a000a0ad301fdd88903000901d201a49eef03000601d2019fe372a2ff268bd5208fd716edb30e000701d201bb9f02000601d201a92085220cd506001a01d201ca010200000b0c02182022061815031601010113000809870110c102000cdb2aab09861feff0dd9b93138ff6eb90a508d8d8f6c1cb06affcf985b702f2f2fceb9901dec4fe8d8f74c8dab7d134fe91eadf1fe5a4a6b90accb6e29309c8f5f4c708fa88d0ef0398a7a6ed02fe82f0a501f4fdfddb5b000a01b9018f9ae703000901b901a6dfa103000501b90187dfed72d991269ddb208fd716f89d0f000701b901bcf102000601b901c72085220cdb06001a01b901c00100050682010ce52ab509862088fabbfaad139efcd7969b08dfc4a7cff506b4fef2b28902f596e2c5a701dff487f6b175a4b4f4ef35a7e9c0e11ffea5da870ad4e1f3ad09d0b9caf909818ea2d1039ae8c3d30380afb69b01f6bedbe557000904c90125acb4d904000901de01aaf59f03000501de0188cad373b3af26bbe5208fd7178aa30f000701de01bfcf02000501de013ff92085220ce507001a01de01af010100003019051602111f180403080405010e00000004020102191b010a0e54160e2a0f0c041028000a07a3010cf92ac9098613bd88afa28708ed9b89ecc906bf82e58bad02f9deadf9c301e2d29bc8f576dbe9efab35fb98ece520b0a8c1a30ae5b895e109dfc0f7dd098f99c695039feafd9f038588c28701f9c097f971b4b9b755000501b501d2a7ff03000901b501b3a19b03000601b501a09f74e7eb26f7f9208fd717aeaf0e000701b501c58b02000601b501dd2085210cf906001a01b5018f01010000108702000cff2acf098613c68bf08c8108f1a8a7a8af06c283fad9ab02fb8db7e2e501e3bba1bba37792ecfabd36949aa0b320bfa9ad850aeab8b9d709e48391fb0993b6c48303a1abdba90386bcec8101fab3e9ff71e981d15e000501b601e2eac903000901b601b5e1cd03000501b6018ae0a9759dfd2789ff208fd717b9990f000701b601c6dd02000501b60140fb2085210cff07001a01b6018601020000108102000d832ad3098613cc8e9ba7fd08f486bafaf306c484deb7ff02fc8293d3d101e481a5b29777b7c4acc936a4f0c2e720c9a9f4f10aede3a6fb09e784ce8f09969f97f703a2ac9a850387b587fd01fb80f6835a000a01b301edeca503000901b301b7b79903000601b3018b8575c289279683208fd717c0b50e000701b301c7e902000601b3018f2085210d8306001901b301108002000502ff010d852ad5098613cf8fb0f5fb08f5b5c4e49506c58590a7a902fcbcc1cc8701e4a4a7add177c9f085cf36ad9bd48120ceaa98e70aefb8ddcd09e8c5ac990997d3c1f103a2ecb9b30387f195fb01fba7bc8551000901cc0123f3ad9304000901cc01b8a1ff03000501cc018ba0b375d48f279c85208fd717c4830f000701cc01c8af02000501cc0141992085210d8507001a01cc01fd01010000243d0f060101191201050e0702020e14000701bb010fdb02000d9d2aed098613f39db49de30985eabad3ad06d189e6dfa10381f8e8f18f01e7c8bef78979a5fcb2973791a1a2b9218aadc7ef0b83b9eda509face959109a8c7b9a903a8efb1db038dc2bde301fef6849d0189c7dbed4098f7d524b5b7bb11c0fddd0995ecc30594e7ef02c091fb018da0db77acd727e49d208fd717efab0cf0db06b6ab03b4bd01e0a375bd35b32085210d9d0ad709ff0983038101e701a5694d372321150f0b07050301130fda010201b4002d0101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block22 (.nil))
      28 2245 0x1070081000bdb29ab09861daef486f29311cfac8491a508819481f0cb05efe481b0b702d5dc80d09901cd8480b08f6bb2edf4d130e8c99ddf1da592abb909e1dbb99308e8c6efc7089ff3d3ef02f897cfed02dffbf1a501e1dafcdb5c000601d001b2b0a12299b5e71399b0890a87999704f1aca102c091fb7d88ed6adba9239cdb208fd715919d26000701d00199f102000501d0013ac72085220bdb07001a01d001c70101000006032e07050d61150201181816030e14000a07d0010be729b709861dccffdefdff11e1b385e5990889aebce89705f5e6acccb302d8ba94a2dd01ced68c94eb6ca0f48af5319acc84fb1dc39482fd09ebdc80ff08f1cba48308a8adcfcb02fb998c8102e2e4c59901e3c2a0e757000501b80146fac18522bcbba313ad868d0a91c09304f6ad8502c091fb7e89816adba923c0e7208fd715a6f127000701b8019d9502000601b801832085220be706001a01b801a901000601b801f329c309861deb8bb789eb11f3ba87b98d0891c8f7dfe305fbe8d7e8af02db98a7f5a101d0a897f9c76d8efaa19931ccceec971de195dac109f5dcc8eb08facfd8bf08b0e7cba702fe9ac89502e5cd998d01e5a9c4f35600050f850147c2d1e922dfc0df08000901b701fbade903000501b70189956baed923e4f3208fd715bcc50e000701b701a0b902000601b701bf2085220bf306001901b701128d0200050c95010bfb29cb09861dff939cbcb311ffbeddf1850897859f84eb05ffea9fa5d702dd81dfd6f901d1b49fe7af6dd8a985b131edfbb0ff1df596ea9909fcb2a3b30980d2d0e708b6b8f38f03809bc5cd02e7bdd18501e6c3dcfb68e4cd954098f7d522f6ef8763000801ce0104fed98102c091fb7fdecd6bf6f123fcfb208fd715cafd17000701cf01a2d102000501cf013be72085220bfb07001a01cf01fb010100000f040102015b060823110b0211000904e101e102000c8729d709861e9d9ef4c89f1291c5dfc4f9089f9fd9fcb70685eccac1d302dfdff3a9bd01d386abcc8b6ec6af9bd5329ffe989b1e9398c1dd0a86b2eb9f0989d785a308bef2eeeb03839d81e102eaa6a4f901e8ab818769cdddc95e000501b80199f4c303000901b80183d9e503000501b80180dee16ce39524a187208fd715e0d10f000701b801a5f502000601b801a32085220c8706001a01b801e001000607d7018d29dd09861eaca4e0ce95129ac9a0aef308a3acf7b89d0688ede08fd102e18efd92df01d3efb1beb96efdb2a6e732b8ffcbe91ea299adbf0a8bb38f95098e999fc108c38fecd90384dddfeb02ebdacef301e99ed38d6a82a5e35a000501da01abb7a103000901da01869a9703000601da019eeb6d99a724b38d208fd715ebbb0e000701da01a7c702000601da01c12085220c8d06001a01da01d301010000100119083b38090903010a00000016020b0a06032f5c04020a1e000a0aad010c9129e109861eb6a8d3a7b912a0cbcbcaef08a68b8b8ae1068aeec3eea502e283d983cb01d4b5b5b5ad6fa289d8f332c9d5ee9d1eac99f5ab0a8eddfcb909919adbd508c5f8c0cd0385de9ec702ecd2eaef01e9ebdf916aa5ab9f5b000501cf01b78eb503000901cf0187efe303000501cf0181c9c76dbdb324bf91208fd715f2d70f000701cf01a8d302000601cf01d52085220c9106001a01cf01cb010100001711060f09180231020c05060c12000708df0111bf02000c9729e709861ec5aebfadaf12a9cf8cb4e908aa98a8c6c7068defd9bca302e3b2e2eced01d59ebba7db6fd98ce48532e2d7a1eb1ebb9ae18d0a93dea0af0995dcf5f308ca95bebb03879efcd102ee8794e901eadfb1976ad9f3b95f000501bb01c8d19303000901bb018ab09503000601bb0189d16df3c524d197208fd715fdc10e000701bb01aaa502000501bb013cf32085220c9707001a01bb01be01000501bb01af02000c9f29ef09861ed9b6a4dff712b5d3e2ece108afd4cfebcf0691f1a0f9cb02e59c9acec501d6aac395c370a2bbc89d338483e6d31ecf9bf0e50a9ab3faf7099bdfee9b08cfe6e6a303899ffa8902eff7cce101ebf9c99f6b9ffeb15e000501bb01dfffbb03000901bb018ddbad03000501bb0182df896ebbdd24e99f208fd7168bf90f000701bb01acbd02000601bb019b2085220c9f06001a01bb01ae0102000011a702000ca329f309861ee3ba97b99b12bbd68e88dd08b2b2e3be930693f284d89f02e690f6bfb101d6f0c78cb770c792faa93394da89871ed99cb8d10a9ddee89b099ee1aaaf08d2cfba97038aa0b8e502f0efe8dd01ecc6d5a36bc38363000504a90123ebd6cf04000901b8018fb0f903000601b80189e56edfe924f5a3208fd71693950e000701b801adc902000601b801af2085220ca306001a01b801a601020000000cab29fb09861ef7c1fcebe312c7dae4c0d508b7ef8ae39b0697f3cc95c702e7faaea18901d7fccefa9f7190c1dec133b686cdef1eed9dc8a90aa4b4c2e309a4e4a2d708d8a0e1ff038ca1b69d02f2e0a0d501ede0edab6c898ee561000501b8018384f703000901b80192dc9103000501b80183df9d6fa881258dab208fd716a1cd0f000701b801afe102000601b801d72085220cab06001a01b8019701000601b801af29ff09861f81c5efc58712cddd8fdcd108bacd9eb5df0699f4aff49b02e8ef8a91f501d8c2d2f19371b59990cd33c6dcf0a31ef79e90950aa7dfb08709a7e5deeb08db89b5f3038da1f4f902f3d8bcd101eeadf9af6cac94a15a000501b9018edc8b03000901b90194b1dd03000501b9018489f96fcc8d2599af208fd716a8e90f000701b901b0ed02000501b9013deb2085220caf07001901b901118f02000501b9010cbd2a8d09861fa4d3c0fdc512e2e5a6fec308c496e396cd06a0f78cffc102ec87cbdcef01dab7e0d1a972b5cafff734818ae8d91f9aa08bcf0ab3b5aec509b2aaf1b108e4f7dbc90390e3d0bb02f6fd9ec301f0bbe3bd0189c7dbed4098f7d524b7cd9111c0fddd0995ecc3059a9da702c091fb01859fbb70cab725c3bd208fd716c28b0cf0db06b6ab03b4d701e0a375bd3eb12085220cbd0ad709ff0983038101e701a5694d372321150f0b070503011310f5010101b600370101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block23 (.nil))
      28 2680 0x14a302000b8f28df09861bf0aa83d1e710dcffcefdf10bf9a4a690e307cd978cd0bf05c9d59aa9fb02c4b2aef09501c2d1b5dcf365f9f1bced2eabe290831be787d6b509a2ad9ce708afaaf8cb07eaaf99d302e58ea89902ce8fddf101d6a2988f61b2b9c142e9c5fd20bbbdeb129ce4c509c5f7db04d1d1fd02cda0d376dd996f8af121b88f208fd7148889018c000701bd01858d02000601bd01cb1dfd230b8f06001a01bd01a20100060aea019328e309861bfaadf6ab8b10e381fa99ed0bfdcac5809707cff5a0a38305cbd5fe88cf02c5a78ae18101c397b9d3e7669ec8eef92ebcb8b2b71bf1889ea109a5d88a8b08b2acb4df07ed97edc702e68ee6f502cf87f9ed01d6efa49361d5befd4381cbc920c794ff12a3abf109c9afaf04d3a7c902ce98c77787f56fb2ed21c493208fd7148fa50187000704e201869901e0a36df537df1dfd230b930e001a01bd01950100060aeb019528e509861bffafefd7dd10e6838fe7eb0bffddd4b7f107d1a4aa8ca505ccd6aff7f902c5e1b8d9b701c3babbcfa166b0f4c7ff2ec4e3c3d11bf688c29709a7adc0dd08b3ed92e907eecc97c102e6cf86a302cfc487eb01d795ea9561e781db438dceaf20cd80c912a6cfc709cb8b9904d492af02ced4c1779da36fc6eb21ca95208fd71492f30cf0db06dbd10386df01eab975bd37e91dfd230b95019c001a01c1018f01010000148302000b9928e909861c89b3e2b18110ec85bb83e70c8483f3a7a507d482bddee905ced793d6cd02c6d694caa301c480bfc69566d5cbfa8b2ed5b9e6851c80898a8309aad8ae8108b6eecefd07f1b4ebb502e7cfc4ff02d0bca3e701d7e2f69966000601e401a5d3fb20d8d7dd12ad96f309cec2ed04d5e7fb02cfccb577c7ff6feee721d699208fd7149a8f0cf0db06de850387eb01eb8d75bd37fd1dfd230b993b001901e401148201020000324d0317150b080404040a0000000f11030110021c01042d162f01030e23000b099f019f28ef09861c98b9ceb6f710f588fbede10c8abda1ceb307d88fdb9acf05d1d8a9a4cb02c8859eb3c501c4e9c5b8c3678ccf859d2eeebb99d31c8f89f5e509afd8d1f708bbb0e99b07f5d1e9a302e990a38902d1f0cde101d8d6c89f5c000601c501c9dcad20ea9abb12b781f509d3d6ab04d8a8ad02d180a37888896adba921e89f208fd714a4f926000701c50189bd02000601c5019b1dfd230b9f06001a01c501ef0101030007038601d702000ba728f709861cacc1b3e9bf11818dd2a5d90c9389dfad9b07ddcc82bfd705d5d9f0e1f302c9eed6959d01c5f5cda6ab67d5fde9b52f8fe7debb1ca38b85bd09b6aeacbf08c1b3e1c307fba3918b02eb91a0c102d3e185d901d9f0e0a760000501c10143f9e7c52181c8e312c490cd09dac5d304dbd3c502d2f08b78ddc16adba92280a7208fd714b3b127000701c1018bd502000601c101c31dfd230ba706001a01c101050df00113cb02000bab28fb09861cb6c5a6c2e311878ffdc1d50c97affe9ccf07e0aa96929b05d7dad4c0c702cae3b2868901c6bbd19d9f67fad59bc12fa0be80ef1cad8bcda909b9d999e308c4b59dd707fe8be4ff02ec91df9d02d4d9a1d501dabdecab61000601c50191ed91218d9ff712cad7f909ddfda704dda99102d3e7ff79889d6adba9228cab208fd714bacd26000701c5018ce102000601c501d71dfd230bab06001a01c501ca0100080af00113c502000bad28fd09861cbbc79fefb5118a91938fd30c99c38dd4a907e1d99ffbbd05d8db86aff102cb9ddffebf01c6ded398d9688d80f4c72fa8e992891cb28bf19f09bbaed0b508c5f5fbe107ffc08ef902ecd1fecb02d595afd301dae4b2ad61000601be019deff721938bc112cdfbcf09dfd99104de93f702d4a3f9799dcb6adba92292ad208fd714be9b26000701be018da702000601be01e11dfd230bad06001a01be01c40100050aea010bb3298309861ccacd8bf5ab119394d3f9cd0c9ffcbbfbb707e5e6bdb7a305dbdc9bfdef02cccce9e7e101c7c7d98b8768c483ffd92fc1eac5d71cc18cdd8109c0aef4ab08cab895ff0883dd8ce702ee92dcd502d6c9d9cd01dbd884b35d000501be0144c1f8a921a4ce9f12d7e6d109e4eccf04e0d4a902c091fb79ddd56adba922a4b3208fd714c98527000701be018ef902000501be0138ff1dfd230bb307001a01be01b301010000000bbf298f09861ce8d8e4819711a59bd5cdc10cacef98c9d307ee80f8aeef05e1dec799eb02cfaafdbaa501c999e4efe369b28a95fd2ff3edacf31cdf8eb4c509caafbc9708d3bccabb088c9788c302f19498e902d9b2adc101ddbfa8bf63000601d8018a898d21c7d3db12ebbcd509ef93cb04e5d58d02c091fb7adde96adba922c8bf208fd714ded926000701d801929d02000601d801bb2085230bbf06001901d80113910101000013020102180f060306080818021818191017000a07db010bc9299909861d81e2c2e0b111b4a1c1d3b70cb7cee5e09507f4eca9bd9905e6e0c0c6bd02d1cee394b301cac8eed9856a8de4d39b309dc582f51cf88fe89309d2dacdb108db80a0ed08939cdaa502f3d5b5cf02dbdef3b701df8086c95d000601db01c6978b21e4edcd12fbef8309f7dedd04e9eb8b13000501db01c8cf6adba922e6c9208fd714f0df0e000701db0194fb02000601db01ed2085230bc906001a01db01f501010000200210080d0d1710040504141a0f040102011218000706810112f102000bcb299b09861d86e4bc8d8311b7a2d7a1b50cb9e1f597ef07f69bb3a6bb05e7e0f2b5e702d289918ce901caebf0d4bf6aa090aca130a5f0948f1cfd908c8909d4b0848308dcc0fef70894d1849f02f495d4fd02dc9b81b501dfa6cccb61000601c101d299f121ead99712ff92d909f9bac704ead5f102c091fb7bddfd6adba922eccb208fd714f4ad26000701c10195c102000501c10139f72085230bcb07001a01c101f001000501c101e702000bcf299f09861d90e8aee6a711bda582bdb10cbe889487a307f8f9c6f8ff05e9e1d694bb02d2fdecfdd501cbb1f4cbb36ac4e7dead30b6c6b6c31d8790d3f509d7daf1a708dfc2bb8b0897b9d89302f59693d902dd939db101dff3d8cf60000601bb01ea9fbd21f6b0ab1385da8509fcf29b04ecabbd13000501bb0188d96adba922f8cf208fd714fbc90e000701bb0196cd02000601bb018b2085230bcf06001a01bb01e60102000012e102000bd129a109861d95eaa892f911c0a6988baf07faa8d0e2a105eae28883e502d3b89af68b01cbd4f6c6ed6ad793b7b330bef1c7dd1d8c90f7eb09d9b0a7f908e18399950898ee828d02f5d6b38702ddcfabaf01e09a9ed160000501bf0145f6a2a321fc9bf51388fddb09fece8504ed96a314000501bf019e876adba922fed1208fd714ff970e000701bf01979302000601bf01952085220bd106001a01bf01e0010200000107008112d702000bd529a509861d9fee9aec9d11c6a8c3a7ab07fd86e4b4e505ece2ebe2b902d4acf6e6f701cc9afabde16afbeae9bf30cfc7ea911d9691bfd709dcdb959d08e484d5a9089bd6d68102f6d6f1e302dec7c7ab01e0e7aad50189c7dbed468ea7ef2287f389138fc5870a8285d904eeebef02c091fb7cc8e36adba9238ad5208fd71586b30cf0db06b6ab03989f01e0a375bd3aa92085220bd50ad709ff0983038101e701a5694d372321150f0b070503011312d6010201c200350101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xfdd020908030418100804250403181c100101010212050fdb1900051d01d70100051d01d5021d0528061c2e0208100413020c050fd31200052001c70100052001b702030302050119019f0405071b0a100d0e050fb51500052f01b50100050601a701000506019d010005060195020100000f8f0214041c0f101c0232010a0b040c050f8d020300000f871e00050601f10100050601eb0100050601e70100050601e5020100000ed7021501010111030c310807181b14020e050200000ecd02010503220e182907141b01010c050ecb020300000ebf02013600430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block25 (.nil))
      36 225 0x11cf02210c241c110311070d05040101010e0502000011c1021401120d141302380b090a0511bf0203000011b12d00050601a90100050601990201000011910700050601f70100050601f10100050601e50100053701e102030203020414461a48182e0d19010406011300075c01db0202020118160a060e481403020c0510d91200052501d10100050601cd0100051f01c3021a030518170a10011503081018190e0510c10203000010b31a0005200193020602010303111902041205553c180c010b0112050200001089020100001083020100000fff02012900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block26 (.nil))
      35 265 0x14850200053701f30209010e08021807220103031305250a02100502000013db021e03111d040f160b013c060302020e0513d92c00052101cd0100052101c9021a0a100816021302031701180c020308100513c70203000013b70201000013952200053a01f90219021107166a0e02062a02090d010e0512f71400051b01f3022004181e16040b021919040907020301100512f11600052901e90100050601e30100050601d90201000012cb021a33062c02180201171205030c0512c91800051901ad020a0b2b0c1829120d0a02020307010e0512ab0203000012911a00050601ff0201000011e3021e032e05170a3f0307020c010c0511e10203000011d702012000450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 234 0xfdd02030101161a170111121e0a160c050fdb1300052201d70100052201d502020402300501830c0106060c181301040110050fd31700051f01c70100051f01b702161e060e0301290501191a1302020e050fb51400053301b50100050601a701000506019d010005060195020100000f8f020e05071408081b09110501170614180110050f8d020300000f872200050601f30100050601eb0100050601e70100050601e5020100000ed702150103184103042009060a080302010210050200000ecd020a09040318040c200d041f04081f0301010112050ecb020300000ebf02013e00430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1367,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block28 (.nil))
      36 226 0x11cf020a07070f054702072507090a05010e0502000011c3020e0e0d0b182a03031722030d0c0511bf0203000011b12f00050601a90100050601990201000011930700050601f70100050601f10100050601e50100053c01e3020e05070810182504030301041411070907020502141700055701db020305030203181801a80a0a040214030e0510d91500052501d10100050601cd0100051f01c3023b0c02181104030c2103021401020e0510c10203000010b31a0005180193023e241302340102070f010a05020000108913000506018302010000108102010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1367,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block29 (.nil))
      35 304 0x14870200053701f3020304040318161a581b03022910010807100502000013db02121f0502131d11073b010a0101010e0513d92c00052101cf0100052101c9020202031502191858150b0a0c02260803100513c70203000013b70201000013952200053c01f9020110080501180d0a591901050117011a0e020601140512f71a00051701f50205121e170e04050218210a060c0512f11200052701e90100050601e50201000012db023710010413010f070101181813020103100512d91c00051f01cb027101041901182401040601181001070d04010304140512c91a00051b01ad0202090118020b0d0f651a0214041a0f08100512ab0203000012911c00050601ff0201000011e30212051b11070b1e02021b15020a0c01010101120511e10203000011d702012600450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block24 (.cons rankEight1155Head1279component_07Block27 (.nil)))
      16 902 0x15df0201000015bf021d0403180b0c0118040d0716250e0e0515bd0203000014fb2100050601d70100050601a7010005060199020100001493020109000901011407ff010601dd011af2f9a9f5e51091e2b2e0a30bc3c6a4a09907aafe9788ed05b0cbbbcae103ebece1b5b302b8ffb2adcf02a78e87a08501bbe684cec901869283a5eb62afad8ad73eccd6efc3460069019701280add03001a038401db010af70250d8ebfde1af0add28ad09862cdbabe1f91aea80d4af08f8d5c6e50889d8c8d107c79380e902d8c8989b02c2b180a301cedec1dd018a95808f44f4eb9f1fa9bcb112e5d7b709ec8fa905eea2f502d7d5d172c79b6b97a360e59720a1dd208fd713adeb08e6a506b6ab02f7b771000601ed01d11dfd1c0add06001901ed010aed01030000052b0b2e110313050c0a01020c13000904f00115bb02000ae528b509861b87818fa8ad109de789989b0bcc92e1ff8107b0babeadf505b4cd83888903eedbcbaaab02bae8ea8fa702a8ea93cccd01bcf28cbcb10186f688f4a362f8dbeeef3efbaee9bb2cfcd8a6e11afe81e48708ffaba1ad088fdbc0f907cce4a8d102dac995d302c4a1b89b01cff8d9e55ec2c08b40ed8b9f1fc0ead911d7f7b709a1efa904c08f9f02c3b5d1739cd36be79b20b9e5208fd713bca301a3000701cc01f9cf02000501cc0135f91dfd270ae507001901cc0115ba02000501cc01f702000af728c709861bb492d3ba8f10b8f1cbd6890bdfbeecf4ab07bce296e1a705bdd0c3f28303f594f9d1b902bef687cb8d02acd9afb0ef01bfad9e93bb649de590a52dc7dcc1cb1bab84a7ad098eac8d8f089da28fd307d9bba29b02df8baff102c8beb68901d2d3cff75fe098d941d9a4b51ff5b2f311f5b8bd09b1a9e304c7d0b502c7d19b74dcf16d9b8920eff7208fd713dce10197000601c60102fec503000501c60136d31dfd250af707001a01c601f60102000014d302000b8128d109861bcd9cb299a910c7f7b7dbff0bea9eba8aed07c3cdc7efd105c2d2bd9ed503f8dfbe83cf02c199eda59b01c0dca7fcdd64f9bfcdc32df1b497cd1bc485dafb0996d79ea908a4e5e68507e0c0f3fd02e1ccccd702caeafbff01d494ae8160b7e6af4295b2b32092cce51285eaeb09b9f4f504cbe6b302c9fcfd75c7d76dfeff218e81208fd713eee70cf0db06b6ab0381a301e0a36df537851dfd240b810ad709ff0983038101e701a5694d372321150f0b070503011314d2010201c900130101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block32 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEight1155Head1279component_07Block3 (.cons rankEight1155Head1279component_07Block6 (.cons rankEight1155Head1279component_07Block9 (.cons rankEight1155Head1279component_07Block20 (.cons rankEight1155Head1279component_07Block19 (.nil)))))))
      16 435 0x15a70200055101e5020e08311719011503110616040c0514e30219041b1502010a0e110403121b0203140102120514e10205000014c10204110102181701180f080112040218090808120514bd0203000014914c00053b01850201000013ff0215033a0c19191104021105040c0513fd02031a000c01010f4501c70100074501150710081205190741020508090d00064501090202010101171902104e29070a0c022a07121300174101c50201000014a302180b0613061704020117190216010e0514a1020203012f07181503131d0c0104080e0504000013f5020132000e01d60114c302000af728d509861bd889bdaf8d10ceb8f1cfbb0beef1e3b8e107c6c8b3d2d505c4e8a5efe903faa5f6bdcb02c298919bc701c1a88aaa9165a197d98f2e83b9a8c11bceef98a7099aa5888d08a886ecd907d9bba29b02e2d7cef302c8beb68901d4e7e2c5018ce3f2cd46f7f697209f9eb913acabef0a9190f105fcbdbf02e1e1d975f5f36d9b8962cfe520eff720b9e513dce108fbcf0681b302fec501d1eb6df536d31dfd250af70ae509ff0983038101e701a5694d372321150f0b070503011314c2010201c800110101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1839 0xdc52b8f098614a3fbf3cecd099bfe91d2a306e1a9a6c4ef0389aa85f0e101ebffd0aa877bcf85c0d93898a5b4d721dbb086810b9ebad7ab0a92ffecff09c4de80b103b0fff9d50396f4d5bb01f492e6bd768bcfdd3ff4efa322f0b39b5e001101a9018ffad55a94fd28dcc518b7c30c000701a901bee502000901a901200dc503001a01a901b101010000000dcd2b97098609a1b7afbedb06e5a8cdbf87038b92babfc901ed8b89bfdf7c988b898138b9bf9baf21efa5f6e90ba58cd2a30a98ffb49709caafa89903b2ffe6dd0398e58db301f5a3888576d1b3a555000501d70185819303001101d70190cfdd5a94fd28f4cd18c5fb0c000701d701c0ed02000b01d701cd01001a01d701a7010100004c110101150415010104090b0112000508ba011101020506123013020306251503020201011213000b08a401d32b9d098609a5c2a5f08506e8a88adad9038cc0e1fad701edf3d4b0817cceef9f9f38d2b2c8b121fe9eabb70baa8a8ebd0a9dbf89c909cecca68703b4bfd8c3039a99b7ad01f68fa19b7785ddfb4e000501ac0194bbcd03001201ac018fc35a94fd2986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac019f010100000f9902000dd92ba3098609a9cd9ca1af06eba7c7f6ab038def89b5e501eedc9fa0a37d85d3b5bd38eba5f5b3228d96e0850baf87cad70aa1fedefb09d2e9a3f503b5ffcaa9039bcde1a701f6fbbab177ba88d158000501ac01a3f68703001101ac0191cfa95a94fd2998d918dbcf0c000701ac01c3f902000b01ac01d901001a01ac0198010200000f9102000ddf2ba9098609add892d2d906eea78591fd038f9db0f0f301efc4ea90c57dbcb7cbdb398499a2b5229c8f94d30bb48586f10aa6beb4ad09d786a1e303b7bfbc8f039d828ba101f7e7d3c777eeb3a758000501a901b3b0c103001101a901928f8f5a94fd29aadf18e6b90c000701a901c5bf02000b01a901df01001901a9010f900200050b80010df12bbb098609b9f8f5e6d706f7a5bce4f30393a8a7a29d01f1fecae1ab7ee0e48eb539cef3a9bb22c8f8b2bd0bc2fdbbbf0ab3fdb4c309e3dd9bad03bbff91c103a19f898f01faac9f89798bb3a93ff4efa323e1dfef57001101a60193cec15a94fd29e0f11986f70c000701a601ca9102000901a6011f0df103001a01a601fb010005079801f502000df72bc1098606faa4fa80c50394d6ceddab01f2e795d1cd7f97c8a4d339e7e6d6bd22d7f0e78b0bc7faf7d90ab8bd89f509e7fa999b03bdbf83a703a2d3b38943000601a601bfddff03001a01a6018ea75a94fd29f2f71991e10b000601a60103cbd703000b01a601f701001a01a601f4010005079301f102000dfb2bc5098606fca4cdbdd10395cae984df01f3acf29cb97fbc8b88e739f8b3c9e922e1ebdfbf0bcba3f5950abbbcedc109eae2ed8f03bebef9eb03a3cbcf8543000601d101e2cfe303001a01d101b8eb5a94fd29fefb1998fd0b001401d101fb01001a01d101f00102000007100101301c0b0301051812020403020e0612000000150108172b200a061804080507010e2a000a0380010dfd2bc7098606fda4b79c97039684f698b901f3cfe0c1ef7fceacbaf13a80da83bf22e6e99bd90bccf8b3f30abcfcdfa709ec97978903befef58d03a487dd8301bfdecde979f488d53ff4efa34d000501ab01b792db03000d01ab0194ce8d5a94fd2a84fd199ccb0c001301ab010dfd02001a01ab01ed01010000010700810ee102000e892bd309860783a3b1d3bb0398e1c58ed501f5a0f6a2b30180bbf4e7ad3ab2c0ddc32384da84f50bd6f3aca70ac5fc8a8b09f4d192e503c1fed8d903a6f0b0f701c0ed93dd7adcde8140a4b19f5b000501d001c48db703000d01d00195cdd95a94fd2aa98919b29f0c001201d0011e0e8903001a01d001e0010200000405010401012d067e170111012c0401100000001204030102101b1f130302181206140101010101142e000a03e4010e932bdd0986039b8486f19701f6cf9dddc10181979be1df3adc80fdf1239dcdb1f70bdf99e5fd0acdbbc38909fbd6e4c703c4bec18303a99cf6ed01c1f69bef7bb3fabb40d289a548000501a101d0c8ad03000d01a10196b8835a94fd2ac79319c4a50c001401a1019301001a01a101d5010100000ec902000e9f2be90986039de0d5e7b301f8a0b3be85018284e48e9b3b8de7d7f523bbbe9b930be994deb10ad6baeded0a8490e0a303c7bea4cf03ac85cae101c39ad8eb7c9ccfe74188f2f9510005019b01dfc2a103000d019b0197b7cf5a94fd2aeb9f19d9f90c0014019e019f01001a019e01c8010200000ec102000ea72bf1098601f9abecd3dd0182cde9d6c33baf81becd23cfb48bfb0befe6d9a90adcbab5850a89e2888b03c9be91d703adf682d901c488ac937ce2b3af41adb9b11d86c9ed11e9be990990d98504939ceb02bede8d01988cd76a9faf2b83a71ffdd11398970cf0db06b2dd02f49301dfa574fb35951ff31d0ea70ad109ff0983038101e701a5694d372321150f0b07050301130ec0010201a100330101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block33 (.nil))
      29 2548 0x10ef02000cc92a9309861fb184b5dae712ea9ca09cf108c7c78381bf06a3b48adefb02ed97d6ab9501db8e9a99f372e2ef9fed3495d5bd831fa6ccf1b50ab7c4a5e709b686ddcb08edb1d7a50392829f9902f9e5f2b701f19af98f5b000a01b901c682eb03000901b9019ca4fd03000601b901d49971b6db25e7c91ffdd116d7df0e000701b901b7fb02000501b9013eed1ff3220cc907001a01b901ee0100050c86010ccd2a9709861fbb82d78ca312f09b9ad49508caa3d1f7db06a5b3de9c8702ee8bf0d2c901dbd3f6e4df7387b2848134a6a2b0af1fb0c7e9e90abaeda3a309b986c19708f09aab9903938295dd02fade8eb301f1e7d9eb57000a01ce01d1d3b703000901ce019df9d103000501ce0185fedd71dae725f3cd1ffdd116defb0f000701ce01b98702000601ce01811ff3220ccd06001a01ce01050db3010902252a1d30110302040a000801e20110dd02000cd32a9d09861fca808996bd12f999d2a78b08ceaec8a98506a8b39bb7d902efba988dd701dcbcc1d58173be969a9f34bf95ddb11fbfc09eb70abfeadfbd09bdc696c908f4b7a9870394c287c302fc92b8ad01f2daeaf55b000a01e101e38ca903000901e101a0b8cf03000601e101bec37290f92685d31ffdd116e9e50e000701e101bad902000601e1019f1ff3220cd306001a01e101dc010200001b020205160b0e0b1e060119240704021000000003141309061005161d310a24000a12b9010cd52a9f09861fceff99ef9b12fc998fc2dd08cfdcefe49306a9b385969f02eff4a5a1b101dcdfaffab773d0b7cca934c7bc97871fc4bddad10ac1bf9e9b09bf8688af08f5ebd38103958282e502fccec6ab01f3819ba357000a01bc01e8f4cf03000901bc01a1a2f903000501bc0186d3e572a2ff268bd51ffdd116edb30f00080fc7019f01000601bc01a91ff3220cd506001a01bc01d90101000010cf02000cdb2aa509861fddfccbf9b5138597c795d308d3e7e695bd06acb2c2b1f102f1a2ccdcbf01ddc7faead974879be2c734e0afc4891fd3b68f9f0ac6bcdab509c3c5dde108fa88d0ef0396c1f4cb02fe82f0a501f3f4acad60000a08c801faadc103000901bd01a3e1f703000601bd0193cb72d991269ddb1ffdd116f89d0e00080fbd01f101000601bd01c71ff3220cdb06001a01bd01ce01000804a801000ce52aaf09861ff6f89fb58b139494f99fed08dacfabbd8306b1b1d38acf02f3c58ebf8101def6a2a5e774e2c2dcf93589efe4b71feca9bca10acee3948b09cb8596df09818ea2d1039981dcf50380afb69b01f5b49e9358000904a5012597b6ff04000901b201a7f5c903000501b20187fdf573b3af26bbe51ffdd1178aa30f000701b201bfcf02000501b2013ff91ff3220ce507001a01b201bd01000505d8010cf92ac3098613b28fddb4a108e89eb68c8f06bbaff4bc8b02f88a92848501e1d2f19c83769990d1dd35dcf0a593209e9096a50adfb087b709da8488db098f99c695039e81adc9038588c28701f8b481df70f4ddf155000501b901bea4e903000901b901b09ced03000501b90189d2c974e7eb26f7f91ffdd117aeaf0f000701b901c58b02000601b901dd1ff3210cf906001a01b9019d010103000701b9019502000cff2ac9098613bb8e95879708eca9acbdb906beafb1d7dd02f9b8b9bf9301e2bbbc8ca576cff4e7fb35f5e3d29520ad88caf30ae4adc3d109dec3de8d0993b6c483039fc19faf0386bcec8101f9a792e971a988c758000501ba01cede8f03000901ba01b2dbeb03000601ba0192af759dfd2789ff1ffdd117b9990e000701ba01c6dd02000501ba0140fb1ff3210cff07001a01ba01940102000001070081108f02000d832acd098613c18d8fbebb08ef85fbb3d506c0af8594e902faacd3e6c701e38198d79176f4b7cc8f3686b0c5c120b783c3a70ae7d6c18d09e1c3c1d909969f97f703a0c195f30387b587fd01f9f3f3c55e000a01b301d9d9d303000901b301b4b0bf03000601b301bcf375c2892796831ffdd117c0b50e000701b301c7e902000601b3018f1ff3210d8306001a01b3018e010006049c01852acf098613c48cccda8d08f0b4a2eee306c1aeeef3af02fae6e0faa101e3a486fcc77786d8fe99368ed6ff9720bc80ffc10ae9aaffeb09e383b3bf0997d3c1f103a18191950387f195fb01fa9aa3f350000901b30123df97b504000901b301b59ae903000501b3018ad29575d48f279c851ffdd117c4830f000701b301c8af02000501b30141991ff3210d8507001901b301108b0200060498019d2ae7098613e886aba5e50980dffcb48b06cdace3e1f703809ffee6d901e6c6b2bdcf78e1e9d79136f2a4b39f20f7e2d1f90afda0f0d309f582898709a8c7b9a903a780d8ad038dc2bde301fde6e89b50000a01b601a0fccd03000901b60194e7ef03000601b601d1ad77acd727e49d1ffdd117efab0e000701b601b4bd02000b01b6019d01001a01b601e701000505c301e302000da12aeb098613ee85a5dd890983bccbaaa706cfacb79f83038194998e8d01e78c8f88bb7986acbba53782f1a6cb2181ddcaad0b80c9ee8f09f881ecd309abb08d9d03a880cef1038ebad9df01feb3c8f70188fab758000501b20124abf89104000801b2010596afdb04000501b2018cfbf177d0e327f0a11ffdd117f6c70f000701af01b5c102000901af01210da103001a01af01e201000505bf010da32aed098613f184e2f8db0984eaf2e5b506d0aca0fdc90381cea6a1e701e7aefdadf17998cdedaf378b97e0a12186db86c70b829eaced09f9c1deb909ace4b79703a8c0ca93038ef6e7dd01efadd7eb73e388cb55000501af0198e7fd03001201af0191935a94fd27f6a317fa950b000701af01b68302000b01af01a301001a01af01df01000601af01ad2af709861480829582f5098bd2b88cfb06d5abb1d6a70383f0e884a901e8dda4e8ff79f3f4e7e137b4d880cf219fceb3c90b8ac4e6c30a818197b709b3ea88f903ab80b2bd0391a3add301f0e281e574baa58554000501af01b2c9b303001101af018dfbbd5a94fd2894ad188c9b0c000701af01b8cd02000b01af01ad01001a01af01d101010000000db92b8309861491ff84a8e10993e8a4efcf06dbaaac8dcb0386cdb6fac501eaaebac9c37ae1bd949d37e6bedad321bdbf9ce50b94bfdef70a8a80c29b09bca484d503ae80968903948c81c701f2bab49175a2fab15b000501b201d1bea703001101b2018efb895a94fd28b8b918a1ef0c000701b201bbd902000b01b201b901001a01b201c1010100000fbf02000dbb2b8509861494fec1c4b3099596ccaadd06dcaa95ec91038787c48e9f01ead1a8eef97af3dec6a737eee594a921c2bcd8ff0b96949dd50a8bc0b48109bdd8aecf03aec091ab0394c88fc501f2debcc375b4b3a33ff4efa322d6d1e511b792db0990d98504939ceb02bede8d018f90ab5a94fd28bebb18a5bd0cf0db06b2dd03bc9b01dfa574fb35951ff3200dbb0ad109ff0983038101e701a5694d372321150f0b07050301130fbe010201b500370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block34 (.nil))
      29 2130 0x128d02000bfb29c509861deea6aad69511f5b0cce6f30892b980809d05fcbaeef7d102dbbdd5aadf01d0becce6b96d9ad8fee731d1f9f3e91de4afc5bf09f6e5979508fbcb87c108b6b8f38f02fec3d7eb02e7bdd18501e5c29b8d68a9dde33ff4efa322e39fa167000801b70104fbf29702bede8d7f96eb6bf6f123fcfb1ffdd115cafd17000701b801a2d102000501b8013be71ff3220bfb07001901b801128c01020000000c8729d109861e8ca18eeac91287adbc8cdf089aceece2f10682b9e9aef502de9aa4a0fb01d28fe2c6fd6e88a1aba33283e0cded1e82a0aedb0a80e08fc90984cab2a508bef2eeeb0381c3bbb702eaa6a4f901e7a8bda16992b38f62000501bb0186918503000901bb0180f09303000601bb0196b76ce39524a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb01050fe40111e502000c8d29d709861e9b9ec0f4e31290abf3dfd5089ed9e3949b0685b9a6cac702dfc8cbdc8901d2f8adb79f6ebf85c1c1329cd3faef1e9198e3a90a85ddcbe309898a87d708c38fecd9038383ad9d02ebdacef301e89bceab69c6dde55f000501f80197c9f703000901f80183af9103000501f80180d69d6d99a724b38d1ffdd115ebbb0f000701f801a7c702000601f801c11ff3220c8d06001a01f801e401020000090c021a2f18010b0d0e090e05070e00000003020b11191813041405180e04050101102800071401060b0420022f01121e1305010c0d000b0cb0019129db09861ea59ce2a69f1296aaee96f908a1b6b28ab70687b8fa87d302e0bce683bd01d3be8a828b6ee3c8a5d532ada0ee9b1e9b93dbdd0a8986c99f098c89eba308c5f8c0cd038483a3e102ecd2eaef01e8e8af8769e9cfc95a000501b801a39ac303000901b8018583e503000601b80180e16dbdb324bf911ffdd115f2d70e000701b801a8d302000601b801d51ff3220c9106001a01b801db0100050cb1010c9729e109861eb49a94b0b9129fa9a5e9ef08a5c1a8bbe1068ab8b7a3a502e1eb8dbecb01d4a6d4f2ad6f9aacbbf332c6949b9d1eaa8c90ab0a8e8485b90990c9c0d508ca95bebb0385c395c702ee8794e901e9dbc0916a9dfa9f5b000501d101b4d3b503000901d10187c2e303000501d10181c0c76df3c524d1971ffdd115fdc10f000701d101aaa502000501d1013cf31ff3220c9707001a01d101cf0101000006020b1520090f470b070401020113000904c701bf02000c9f29e909861ec896d793b112aba79ad8b708aafac6a899068eb7de9dbd02e3d3c28db301d5b28e88856fe3b2849b32e7ae81f51ebe8281930a94d680b10996c987ed08cfe6e6a30387c382cf02eff7cce101eaf581c96ae3dde75e000501bb01cbf4cd03000901bb018aec8b03000601bb0195cf6ebbdd24e99f1ffdd1168bf90e000701bb01acbd02000601bb019b1ff3220c9f06001a01bb01be01000501bb01b702000ca329ed09861ed294f8c4ed12b1a6958fdb08add7959eb50690b7b1dac902e4c7dcb4e701d5f7ead2f17087f4e8af32f7faf5a11ec7fcf9c70a97fefded0999c8ebb908d2cfba970388c2f99302f0efe8dd01ebc1e2a56b86cfcb5e000501bb01d7c59903000901bb018cc0df03000501bb0182c0936edfe924f5a31ffdd11693950f000701bb01adc902000601bb01af1ff3220ca306001a01bb01b6010005038c01a702000cab29f509861ee691bba7e512bda489fea308b390b38aed0694b6d8d4e102e6b09183cf01d783a3e8c970d0fab0d7339994dbf91edbf2eaaf0a9ed0f8e5099fc8b2d108d8a0e1ff038ac2e69b02f2e0a0d501ecdba3dd6bccb3935e000501d101eee6b103000901d1018fea8703000601d101959b6fa881258dab1ffdd116a1cd0e000701d101afe102000601d101d71ff3220cab06001a01d101a6010200000b0e04102712182d0201080b04020e14000704e101119f02000caf29f909861ef08fdcd9a112c3a384b5c708b5ed8281890696b6ac91ed02e7a4abab8301d7c980b3b570f5bd94eb33a9e1cfa51ee5ede2e30aa1f9f6a109a2c8969d08db89b5f3038bc2dcdf02f3d8bcd101eda884b96befa4f73ff4efa323fab6fd67000901bc0191bedb03000501bc0183bfdf6fcc8d2599af1ffdd116a8e90f000701bc01b0ed02000501bc013deb1ff3220caf07001a01bc019e01020000118502000cbd2a8709861f9389d1c6b312d89fb0f78508bfb1969eeb069db590a7d702eabb87b4f901d9bd84b9af71f5a6f3b133e3eee2ff1f88dc88990aadc9adb309ad87b2e708e4f7dbc9038f82bbcd02f6fd9ec301efb4d6fb60000a01bc01a3918703000901bc0197a78103000601bc01d4cd70cab725c3bd1ffdd116c28b0e000701bc01b4d702000601bc01b11ff3220cbd06001901bc0111840102000010fd02000cc12a8b09861f9d87f2f7ef12de9eabaea908c28de59587069fb4e3e4e302ebafa1dcad01da82e1849b7299e9d7c533f4bbd6ab1f92d780cd0ab0f2aaef09b08796b308e7e0afbd039082b29102f7f5babf01f081b7d761000a01e901aee1d303000901e90198fbd503000501e90184ff9170eec325cfc11ffdd116c9a70f000701e901b5e302000601e901c51ff3220cc106001a01e901fc0102000002072a042205020102122b0803010e00000004020102021b13051557240e0a150102030e0701142c000a01c0010cc72a9109861fac85a5828912e79ce3819f08c698dbc6b106a2b4a180b502ecddc997bb01daebabf4bd72d0cdede3348daf83ad1fa1cfb59b0ab5efe78909b4c6ebe508ebfdadab0391c2a3f702f9a9e4b901f0f4c8e10188fab7cb3ff4efa324c09ac511b792db0990d985059bbad302bede8d0185bef771a4d525e1c71ffdd116d4910cf0db06b2dd03b7b501dfa574fb3ee31ff3220cc70ad109ff0983038101e701a5694d372321150f0b070503011310f1010101b600310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block35 (.nil))
      23 2197 0xbab28f509861ca6c98ef8e510fdc5bc95a30c90c3f48f9907dbfcd5c3ed05d4c1e9b1e102c9a9c796cf01c5cc918dc967c0a1abd72f85f7f0f91c9d94ddaf09b4b1c9e508bfcfbfd107fe8be4ff02eac5959b02d4d9a1d501d9c38cdd5e000601d50191ed9120fad3b112cad7f909ddfda704dad58713000501d501c49b6a9faf228cab1ffdd114bacd0e000701d5018ce102000601d501d71dfd230bab06001a01d501df01000506e1010f320110080942090b01010c0c000701e90113d902000bad28f709861cabc89fd1c31180c4f9b0f50c92d5e8feaf07ddaafcfefb05d5c1d390a702c9e3d4aaa901c5eeffb2ff67d2c2dde12f8e9eaacf1ca29299c909b68688c308c18fb1b707ffc08ef902eb8590bd02d595afd301d9e9bd8b61000601e8019deff72180bbd712cdfbcf09dfd99104dbbfb102bede8d78d9bd6a9faf2292ad1ffdd114be9b26000701e8018da702000601e801e11dfd230bad06001a01e801d80102000008101a16020513181f010b02110006120107073030180b0a332b351b1203010e000c04fa01b328fd09861cbac5d1dbdd1189c3b183eb0c998bc7cbf107e1b5f3b0a505d8c190abf902cb91fbe5b701c6d7caa3a16889a6f3ff2fa791d7d11cb18ace9709bb83c4dd08c5cf86e90883dd8ce702ecc582a302d6c9d9cd01dadcce955c000501c10144c1f8a92191f4c912d7e6d109e4eccf04ddfeaf02bede8d7999a36a9faf22a4b31ffdd114c98527000701c1018ef902000501c10138ff1ff3230bb307001a01c101c70101000013a502000bbf298909861cd8c0b5f091119bc0a0a9d70ca5f784e6f507e9cbe092f905dec08ae39d02cdeecadbd301c8a8e083e568f6efa0bb2fd8f8b1d51ccefbb7b309c4febd9108ceceb1cd088c9788c302efc4e5ef02d9b2adc101dcc2f0a966000601e3018a898d21b4e6ad12ebbcd509ef93cb04e2fcab02bede8d7a98ef6a9faf22c8bf1ffdd114ded926000701e301929d02000601e301bb1ff3230bbf06001a01e301a40102000001041503181d120104200b030f080e0000001a018521030c08092c0821000b01d601c9299309861cf1bc89abe711aabdd2b3f10cb0d0cd92e307f0b3a5babf05e3bf9bbbfb02d0918cbe9501c9d787bef369d2969aed3082b8d2831ce7eee4b509cda4f6e708d68deacb08939cdaa502f284ce9902dbdef3b701de82e28f5c000601d601c6978b21d1efeb12fbef8309f7dedd04e78ffd13000501d60183996a9faf22e6c91ffdd114f0df0e000701d60194fb02000601d601ed1ff3230bc906001a01d601890101000006020101025c0102154d6012020513000c06a301cb299509861cf6bb9a84c511adbd8fcfc30cb2e2c281f907f1e1ccf5cd05e4bf859ac102d0cb99d1ef01c9f9f5e4a969e4b7ccf7308adf8bd91cececa0cf09cef9b5c508d7cddcb10894d1849f02f2c4c9bb02dc9b81b501dea992bd5c000601c101d299f121d7d89112ff92d909f9bac704e7faa713000501c10198bb6a9faf22eccb1ffdd114f4ad0e000701c10195c102000501c10139f71ff3230bcb07001901c101138302000507d501f902000bcf299909861d80b9bbb68111b3bc8a86e70cb786abe0a507f4be9bebe905e6bed8d7cd02d1bfb3f9a301cabfd2af956a88fab18b309babff851cf6e7998309d2a2b38108dacdbffd0897b9d89302f3c4bfff02dd939db101def5f39960000601be01ea9fbd21e3a8dd1385da8509fcf29b04e9cefb13000501be01c2ff6a9faf22f8cf1ffdd114fbc90e000701be0196cd02000601be018b1ff3230bcf06001a01be01f801000507ce010bd1299b09861d85b8cc8edf11b6bbc7a2b90cb998a0cfbb07f5ecc3a6f705e7bec2b69302d1f9c18cfd01cae2c0d4cb6a9b9be39530a3d2b8db1cfbe4d59d09d3f6f1df08dc8db1e30898ee828d02f484bba102ddcfabaf01df9ca3c75d000501bc0145f6a2a321e991831388fddb09fece8504eab9a502bede8d7bd8a16a9faf22fed11ffdd114ff9727000701bc01979302000601bc01951ff3230bd106001a01bc01f30101000001070081000bd5299f09861d8fb6edc09b11bcbac1d9dd07f8c9929d9305e9be95f39f02d2eddbb4b101cba89d9fb76abfdec7a930b49fac871d85dfcdd109d79fef9b08df8d95af089bd6d68102f584b1e502dec7c7ab01dfe984a361000601e2018ea7ef21f4e1cf138fc5870a8285d904ec8df913000501e20182e56a9faf238ad51ffdd11586b30e000701e201989f02000601e201a91ff3220bd506001a01e201e90101000004100408282c0418180d040601010e0000001305050a0603431d1b030d0202020e26000a04b1010bdb29a509861d9eb49fcab511c5b8f9acd307fcd488cebd05ecbdd38ef102d49c82efbf01cc90e88fd96af6c2ddc730cd92d9891d94d8829f09dc9dabb508e3cceae1089ff3d3ef02f6c4a3cb02dffbf1a501e0dc95ad57000601b801b2b0a122869ac107000901b801eeccf702bede8d7cc2cb6a9faf239cdb1ffdd115919d16000701b80199f102000501b8013ac71ff3220bdb07001a01b801d901010000000be729b109861dbcaf83dee911d7b5e8d2bf0884e9f5b19105f2bccdc69502d6f8d1e5db01cde1fdf09d6be48b8a8330fef9b38d1db2c8ebbb09e698a3e908eccc95c508a8adcfcb02f9c4879702e2e4c59901e2c2b7c10188fab7cb46fac18522a98ca56a000901ba01f3caf302bede8d7dc2976ac2b523c0e71ffdd115a6f116000701ba019d9502000601ba01831ff3220be706001a01ba01bb01010000129f02000bf329bd09861ddaa9e7f39d11e9b2d7f8ab088cffe293e505f8bbc7fdb902d9d5a0dbf701cfb393d0e16cd1d3b6bf31b0e08d911dd0b9d4d709f0939c9d08f5cbc0a908b0e7cba702fcc3eae302e5cd998d01e4a8d9d567e3fa9b3ff4efa322cbfe8911b792db0990d98504f8c8ef02bede8d7ec1e36baed923e4f31ffdd115bcc50cf0db06b2dd03a0b901dfa574fb3bbf1ff3220bf30ad109ff0983038101e701a5694d372321150f0b0705030113129e010201bd002b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xfe50200050601e10100050601d30100050601c30100050601c10100050601b30100050601a90100051c01a102151b340b0402020203070f1a0d0c0e050200000f9b020100000f931d00050601fd0100050601f70100050601f30100055701ef021b0207060a0814341817010d0201050201011400063701e3021d0718300f010104030f011c030d0407010112050ee1020300000ed70202021d1814043034040f011817010409030912050200000ecb020100000ec302014000430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block37 (.nil))
      36 276 0x11d10200052101c1021601101f0216190115031803030f0301100511bf1600052701b90100050601a90201000011a1021632120f080202022f020309020901011005119f0203000011872200050601ff0100051c01f5020f02070f090b23171b180d010a010e1100053f01f10100050601e90100053901df021c56030616031a020503040104040e0510dd1400053901db020d0101010f07022d1b300904040302010101120502000010d11b00051f01c1021b09100404182e01010f091c0e070e0510bf1400051f01a102010000109702040d02350b091b05141104030c0d0e0510951a00051b019102120716141c090f010118180e030205011005108f02030000108d020100000fe902012400450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block38 (.nil))
      35 285 0x14870200051e01ef020701011808110e1b04033c01080101021200065301e30100053501dd020e0e0a26130305071812060d0a020e0513d90203000013cb0205040118090e0f094602010d08040e2a00051e01a702010000138d021703181102050b1e0301020a33010b0110050200001387020104012e031809030518070b0d0908050201120513853600052301fd0100050601f70100053901ed02120303080f0f2209081d32010c0512eb0203000012dd02060d050101181817011501081211070d08010201140502000012bf3400050601a102010000128f0700050601f50100050601e70201000011df021d041a12062a06120710140505010101100511dd02060204031817011071020c07122509031005043000450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block36 (.nil))
      26 2170 0x10700810005000601dd011ad4edd1e9f90fffdbb18caf0bb6d3c7d1fd07a2e3dc91a105aac990aee503e7c6c2c5ff02b6a19edb8b02a4c3f4dd9930000601ad010184fbfaf09706000501a7013e86d2f8cf05006901a2012801001b01a201168d010b8f024ffec8f5bdeb0ad728a1098601ba93f8e9ed61c1a6f4b32ca9a8fadd1acbfefceb08eed4fef90880d4949507c2f682fb02d5c6dc8702c0fcd6a901ccf79dd10189c7dbed44a7df9b1f86b6f512d0d49309e18dcd05eaff9f02d4d59571c7876adba960af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36df535b31dfd1e0ad70189001901db010b860103000015f502000a000601dd011ae3eb83f4931088d9e8dfa50bbd89a69fbf07a6eed2c2cb05adc8cdcab703e9d8b7b59502b7cfc6969902a5e8a19ff301bafcc3da8f0185c6d4f79d3c000501a1013ea9c19e85050069019c01280add03001a02ef01f4010b810250abc18bdcb90add28a7098661f88b8ad12cc29ca7df1adaf7b1b908f3d2bb93088593e9c707c79380e902d786cded02c2b180a301cdeaaedb018a95808f44ce8fc91f97efe712db8ff109e6cbaf05eea2f502d694c77286ed6b97a360e59720a1dd1ffdd113adeb08e6a506b2dd02f7b776000601d301d11dfd1d0add06001901d3010afa01040000000ae528af09861af7e7c6d78b1094d7ddcded0bc5d0f9dc9707aca7f0af8305b1c7f4c4cf03ecc5d39edd02b9b7fae58102a7c3b1f8eb01bc87fcefe70186aaa2aba562c190d2f92ce3b68eb71aeeeda2a108faa4b68b088b93b0df07cce4a8d102d986baf502c4a1b89b01cf83f093018afc85e74581a5b11faf90ff12e98a9909edf38705f2d2bd02d893df72dbf56be79b61adaf20b9e51ffdd113bca308eced06b2dd02f9cf01ae000501cd0135f91dfd270ae507001a01cd01d3010af702020000000af728c109861ba4dfdcf5d910afd384c6cf0bd8f295c4dd07b8c8d3c38105bac6ac97c503f2fbb1ec9f02bdc2f196ab02abb0b7c0f901bec1ddc0cd63e5bd95d32dae9095bd1b9bd6c08b09899cead90898d2b0f507d9bba29b02ddc690a702c8beb68901d1dda3b172000501c40145f4b6bb1fe3bbd51388bdb309b1a9e304c588c302c7d19b749ba76d9b8920eff71ffdd113dce127000601c40102fec503000501c40136d31dfd250af707001901c401158d0200050b8d010b8128cb09861bbddbb0b1af10bed0b6d0e90be3cbddf0cb07bfb098eac705bfc5bcf0a303f6c3f4d09902bfe5b2f8ed01bff084fbdb64c0e490852dd7d0b5eb1bb4c9ed8d0991c3a4af08a091e9f307e0c0f3fd02e085f8d102caeafbff01d39d959763000501e10146b4b1dd2080c5931399f6a509b9f4f504c99c9502c9fcfd7585d16dfeff218e811ffdd113eee7270007069e0181a301dfa56df537851dfd240b810e001a01e101e90101000003110108172c0401160218020604070104011218000707ef0114b902000b8f28d909861be0d5a59ec110d3cce392a70bf2c98ffae507c8f4ad88a905c6c4a1868d03fbc385a8f702c2fc8f82e301c1e48981d565c0cdeecb2e91ddc9c51bd7b892c3099d92dbc108aad186bd07eaaf99d302e3c5d7bf02ce8fddf101d5a9e7d967000601be018df7f320a99f9d13b2acab09c5f7db04cf84bb02cda0d3769abf6f8af121b88f1ffdd11488890cf0db06d88303858d01e9bb74fb37cb1dfd240b8f3b001a01be01b801000602ff019328dd09861bead3c6cffd10d9cbddc9cb0bf6ecf9d99107cbd0fbfec505c8c3f4c39902c3f0a9aa9701c2a9e5ccc165e590d2df2ea2aabcf11be1b38af709a0bbd8fd08add0ea8907ed97edc702e4c5ce8302cf87f9ed01d5f6c8b55c000601c101a7c2e720b4efe913b9a9bf09c9afaf04d0d98f02ce98c776c5836fb2ed21c4931ffdd1148fa50cf0db06dab703869901ea8f74fb37df1dfd230b933b001a01c101ab01000502ff01a502000b9528df09861befd2d7a8db10dccb9ae59d0bf8feeec8a707ccffa3b9d305c9c3dea1df02c4aab6bdf101c2ccd3f1f765f7b284e92eaad0f6c71be6b0c79109a29097db08af90dbef07eecc97c102e585c9a502cfc487eb01d69cf8e360000501be0147b4a8a120bad88f13bce88909cb8b9904d1c3b902ced4c176daa56fc6eb21ca951ffdd11492f30cf0db06dbd10386df01eab974fb37e91dfd230b953c001a01be01a401020000000b9928e309861bf9d0f8da9710e2ca959cc10bfda2d8a6d307cfdbf2afef05cbc3b1deeb02c59ed0e5a501c392b0bce3669bf4e8fd2ebb9de9f31bf0abbfc509a5b9959708b290bfbb07f1b4ebb502e685bfe902d0bca3e701d6e9d9bf63000601c101a5d3fb20c6a8db12ad96f309cec2ed04d3988d02cfccb57784e96a9faf21d6991ffdd1149a8f26000701c10187eb02000501c10137fd1dfd230b9907001a01c1019701010000148502000b9f28e909861c88ceaae4b110ebc8ccefb70c83d8b6f49507d3e6e8e19905cec2eefabd02c6ccf8a0b301c3fafbad8566d2d8ff9b2ed49196f51bffa3f49309aab6d1b108b6d094ed07f5d1e9a302e7c5b1cf02d1f0cde101d7dceac966000601ea01c9dcad20d7e1cd12b781f509d3d6ab04d5d78b02d180a377c4cf6a9faf21e89f1ffdd114a4f926000701ea0189bd02000601ea019b1dfd230b9f06001901ea0114840102000001114901040113260301090101010e000000091518171413080118011113030602021029000a01c5010ba728f109861c9ccaedc7a910f7c6c1ddff0c8ca08ab0ed07d9a086cdd105d2c295f4d502c8b5acef9b01c586b4c2dd679bdec7c32ef5aafdcd1c9399e4fb09b188cca908bccfdc8507fba3918b02e9c59ed702d3e185d901d8f6ac810188fab7cb43f9e7c520ef82e512c490cd09dac5d304d980b302bede8d7899d76a9faf2280a71ffdd114b3b10cf0db06b2dd038bd501dfa574fb38c31dfd230ba70ad109ff0983038101e701a5694d372321150f0b070503011313eb010101bb002b0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1361,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xfe50200050601e10100050601d30100050601c30100050601c10100050601b30100050601a90100052101a302050203010202010101130501881b19081d0f0112050200000f9b020100000f932200050601fd0100050601f70100050601f30100054d01f102100c011808700e0934060e020c0f00053301e3020104041b182b1d040d030301080b0201010212050ee1020300000ed7020b06061508140b05083c13020f010e050200000ecb020100000ec302013c00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1361,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block41 (.nil))
      36 267 0x11d30200051d01c1021c130523310a0b02050701010c0511bf1200052701b90100050601a90201000011a1021616060d0b0d040601291007060101011005119f0203000011872200050601ff0100051c01f502040e0401010b220f3c1703070d031000063f01f10100050601e90100053901df0242061810080b0606010b0d17010307080304120510dd1800053701db0229150d0e170116021107090906010e0502000010d11700052101c1021c0d05011918181404230a0306110101100510bf1600051b01a102010000109702103b170204142a080f080a051095160005190191020f06021706184f101102040101010e05108f02030000108d020100000feb02012200450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block42 (.nil))
      35 273 0x14890200051c01ef020b071f181818150d0a04090906011000063501e30100053501dd02010402242e0b02010b2401090c040e0513d90203000013cb0201020529071701110730090108070e2a00051e01a902010000138d02010402181f230401181207090904020118000558011387022b0b02151b1106270a020b0406020e0513851500052701fd0100050601f70100053901ed02110403250b0a2402151b0e0205020101100512eb0203000012dd02151a01110729021d04140206010c0202100502000012bf3400050601a302010000128f0700050601f50100050601e70201000011df020b01060624170102040b03050c0511dd02020108114604571a0401282611020e05042a00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block40 (.cons rankEight1155Head1279component_07Block39 (.cons rankEight1155Head1279component_07Block43 (.nil))))
      21 143 0x1693020a0b0d0e1005301b12060802060206011005169102031900096d01d901000561019301000d6d010c0c021206180f100e03062901090f011011003b6b0116910200050601f90100050601d70201000015910700050601ed0100051f01bd02010b1e0601590601050a020106010e0514b90203000014af1a00050601a902010000149b02010900270101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,true⟩],1759,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1869 0x506a001db02000ddf2b87098614898bcb9d89098fe2adeaa706d8aec3df830385a0e4ce8d01e9c6efc8bb7aab9bfba537cde9e6cb21aed98aad0b8fc8ae8f0a85c6acd309d786a1e303acc28ef1039d828ba14f000501dc0174ef8fd904001901dc018ebbf167cbd129aadf09000701dc01a2f702000f01dc01210ddf03001a01dc01da0102000015042a0105011107130301012a0b0703040612000000050d05011d11011149070e07010101012b000c01dc01f12b990986099bdbf8cca906e1909cda8d03899ed2eee301ebf8e4f5d57bcbbafacb3896d4fdc521dab2fec30b9e90ffc10a92da9abd09e3dd9bad03b0f3b3bf03a19f898f45000601dc018899d703001901dc018ff6bf67cbd129e0f109000701dc01b1d902001101dc01f101001a01dc01c3010100000c2301180908050101181107030309060301120000001101010122110216010113052f0d0409102c000a0eee010df72b9f0986099fd9e6ecff06e4868fd8bb038ac8ccf9d501ecdee1afb37c80effaad38aef8dac321e8fbcff50ba2fec5a70a978bbf8b09e7fa999b03b2aebfd903a2d3b38946000601af01bb9d8103001a01af01b4d967cbd129f2f708000701af01b6cf02001101af01f701001a01af01bb010100000fb702000dfb2ba3098609a2addb82e306e5ffb1d7af038bb9f3d6a101eda2df80c77ca4bdfa9938bf90c39721f2d6dbc10ba69cf3eb0a9a81d7bf09eae2ed8f03b3ab9d9503a3cbcf854f000601b301dd9f9d03001a01b301de9567cbd129fefb08000701b301b9f302001101b301fb01001a01b301b6010009049101b502000dfd2ba5098609a3d7d58dd506e6fc82d6e9038bf2c784c701edc4dde9917cb6a4fa8f38c79cb7c121f7c4a1a70ba7ec8b8d0a9bbce3d909ec97978903b3e9cbf303a487dd8301baf9bf9776eea0ab52000806d90110ffb4a504000d01af0190f2f367cbd12a84fd09000701af01bbc502001001af010dfd02001a01af01b401000501af01a702000e892bb1098609abd3b1cf8106ece7e8d3c5038ec6bb9aab01ef90d6dccd7da18ef9d338f7e3f1bd2294d5c48b0bb1c796d90aa49facf509f4d192e503b6dfe4a703a6f0b0f701bc84bda377d4a6ff3ed6e9e156000501af018c85c903000d01af0191efa767cbd12aa98909000701af01c5b102001101af018901001a01af01a6010200000f9b02000e932bbb098609b2a59485bb06f1d6fdd0e70390e1dc81e901f0bad0e7bf7dfa91f9a139a09fb78f22acf9a1890bb9d38b830aabc6e9f709fbd6e4c703b997cdfd03a99cf6ed01bd8a8f9178a9acc53f83afdb5c000501ad019898d303000d01ad0192d6fd67cbd12ac79309000701ad01cdcb02000f01ad01200e9303001a01ad019a010203000602d3010f8d02000e9f2bc7098606f7c2e3cdc30393b5d097cd01f286c9dafb7ee4fbf8e539d0e6f18b22ca8ac3ed0bc3ae96cf0ab4a9b3930a8490e0a303bc8de6b103ac85cae101beaabe95798fb3993fb8ea500006068d01a6e2df03000d01a60193d3b167cbd12aeb9f09000701a601d7b702001101a6019f01001a01a6018c01000602ce01a72bcf098606fbb5a7cbab0395989dd0e501f38ec4fda37fac97f8bd39f196c2b322ddc0db850bc9eaf3d70aba95e3fb0a89e2888b03be87a1a903adf682d901bf95b2ed79d3b7d13fdcbbcf4c000501a801b0bee703000d01a80194a6a967cbd12b83a709000701a801ddff02000f01a8011f0ea703001901a8010f8301010000010700810ef302000eb72bdf09860398ddb8c39501f59ebbc1f30180bacff7ed3ab1f5e5832384ad89b50bd6e4ade70ac5eec5cb0a9584d7db03c1fa979903b1d6f2c901c0eb9c9d7adbc0c13ea8bfdd560005019b01c3f6f703000d019b0195cc9967cbd12bb3b71f97af12dae90beb8f069ea302eaed01d9db1b0006019b011e0eb703001a019b01f201020000000ec52bed098601f78cb39df90181b7a0f7a73aeac993a923a6abf1ff0be28ed0d50ad08c9b810a9ef2fdb103c5aedeab03b4fbd4bb01c2a6a8b77bd2c8a33eb69ead480005019501d4f88503000d01950196ddab67cbd12bddc51f97af12def90bf6cd069fd31500050195018b0100060195011d0ec503001a019501e3010006019501cb2bf309860181ecd5f7893b82ecf0a723b4f4c3b10be6fc96bb0ad4bdbfcf0aa38ffb9f03c6e9eac503b6affeb501c2f6bff97c85cbcd3ecfffe33b0005018f01dc9d8b03000e018f019bc567cbd12befcb1f97af12e6d70bfbc306a29d02eaed01dae51a0006018f011c0ecb03001a018f01dd01010000000ecf2bf709863b9384d8fb23becfcefd0bea9ac4ff0ad7b3d8830aa5f8cf9303c7e6c88103b7a89ab101c3abfaa57ca7cde93ee196871ca9d79311e18b8f08f3bffb0485fa9502b6e2f30197c58167cbd12bfbcf1f97af12ebeb0bfee706a3f902eaed01dba1728533eb1f8d1b0ecf0aaf09ff0983038101e701a5694d372321150f0b07050301130ed901010000020203010118121e151b0c070a0e0501100000001303030828020f3e120d0c010c01b500091e010ed7020d031d0f040f1c0e020401010c050ed502031500330101000100
      (by decide) ⟨879, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block45 (.nil))
      35 2911 0x50ecf010ccd29f509861ed6b5d7a2dd12b3ed8194eb08aeebddcfa50691a4ab86f902e4f99f9ab701d695c5f6a17097bd80ff32ff84bad11ecc9ca3970a99b48bdd099aecb1e908f09aab990388f9bba302fade8eb301ebe2bd9557000a01bc01dcbfc903000901bc018d9baf03000501bc0182d2a371dae725f3cd1f97af16defb0f000701bc01b98702000601bc01811f8d220ccd06001a01bc01c10101000011b702000cd329fb09861ee583969ac312bcceda8ff508b2e9cbeffb06949a9e85a702e6a399a5a901d6fbc2afff70ccf280e13397a897cf1edae4f4c90a9ea1d1c3099f9dd6b708f4b7a987038ab4c7bd02fc92b8ad01ecd2de8b60000a01bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc01b60102000011b302000cd529fd09861ee9f2ab97e512bfc4cd8ea308b493c5faed069596ef84e102e6dbecd3cf01d79dc198c970ded980d7339fb48bf91edfd2baaf0a9ff0e8e509a0d8e2d108f5ebd381038af2f69b02fccec6ab01ecf893dd60000a04ae01f396b103000901b90190ba8703000601b901a59b72a2ff268bd51f97af16edb30e00080ff0019f01000601b901a91f8d220cd506001a01b901b201000505ee010cdb2a8309861ef8bfea8fcb12c8a6a689ad08b891b49bc306988ce2838f02e885e6dec101d883bdd2a771948e80b933b7d7e8f71eee9b8be10aa4deaecb09a58a879f08fa88d0ef038cae82b502fe82f0a501ede8b4d357000a01b9018497bf03000901b90192f18903000501b90183e3b572d991269ddb1f97af16f89d0f00080fe601f101000601b901c71f8d220cdb06001a01b901a70100050fe6010ce52a8d09861f90ebd381f512d6f3e5819308bee396d1fd069cfbf780b102eaa187c5ff01d9adb7dd9971ed91808733e093aec91f86bee8df0aaceaa2f509acb1c4a109818ea2d1038ee5ec8b0380afb69b01efa3c0ed57000a07a801a0c48103000901bc0196f7b703000501bc0184cb8b73b3af26bbe51f97af178aa30f000701bc01bfcf02000501bc013ff91f8d220ce507001901bc01119502000508df01f302000cf92aa109861fc1c3a4e6c912f48ee2f0df08cc86dbbef106a6daa0faf502eed7c994fb01dc81abf2fd739f96ffa334b18ab9ed1fb786a2db0abd828bc909bb80bea5098f99c6950393d5bfb7038588c28701f299d9a15a000a01c001afa8f503000901c0019f849303000601c0019ab774e7eb26f7f91f97af17aeaf0e000701c001ab9902000b01c001f901001a01c001f2010203000702f901e902000cff2aa709861fd090e3deaf12fcf0bbebe908d084c9dfc706a9d093f9a302f081c39fed01dce7a8acdb73d4cbff8534c9ae96eb1fc5cef48d0ac1efd1af09bfb1e2f30993b6c483039590cbd10386bcec8101f389fa975a000a01b901bfdba303000901b901a1bb02000608cf0186d8d1759dfd2789ff1f97af17b9990f000701b901acdf02000a01b9010cff02001a01b901e801000602f901832aab09861fd9ef8dd8f31382dca1e8c508d2d8bdf5ab06abc9b5f89702f0f2e9fcb901ddaba5fdef73f899fef134d9c5ffbf1fcfa9ffd90ac58dfff309c2a7fba709969f97f703968da98d0387b587fd01f3d4e5bb56000a01c001cad29703000a01c0018ac102000601c001828d75c2892796831f97af17c0b50e000701c001ade302000b01c0018301001a01c001e1010009079301df02000d852aad09861fdedea2d6951385d294e6f308d482b8809d06acc686f7d102f1abbdaadf01ddcda4e6b9748a80fee734e1d1f3e91fd497c5bf0ac6dd979509c3e387c10997d3c1f10396cbd7eb0387f195fb01f3fa9b8d5a000501b301050b9c01d08dd103000901b301a3f29703000501b3018796eb75d48f279c851f97af17c4830f000701b301aea502000901b301220d8503001a01b301de0100060789019d2ac5098613a8d8f8d39b08e3f9f182f506b89dd2f18902f6d3a5d6a701e0e596cdb175dfd4fdef35c2e0e7e1208eba8b870ada93aead09d5a899f909a8c7b9a9039cb888d3038dc2bde301f7bb9ee550000a01b70191d78903000901b701adce9f03000601b7018fd377acd727e49d1f97af17efab0e000701b701b4bd02000b01b7019d01001a01b701b7010103000802ed01a12ac9098613aec4decff708e6cde598d906ba96f4effd02f7c4ccb2f301e1a9949ec57683a2fddb35d2f8d0b520989596d30addb1dcf109d89eb2ad09abb08d9d039db4e68f038ebad9df01f8868a8950000a01b6019ccdfd03000901b601af9dcb03000601b601b98f77d0e327f0a11f97af17f6c70e000701b601b5c102000b01b601a101001a01b601b10101000010af02000da32acb098613b1bad1cea508e7f7dfa3cb06bb93c5efb702f7fd9fe19901e1cb93878f769589fdd135db84c4df209d82dcb90adf80f49309d9d9bec709ace4b797039df394ed038ef6e7dd01f8abbfdb0185c4bfb53ea8bfdd24a289b767000801b60105b085a104000501b60189cded77e2e927f6a31f97af17fa950f000701b301b68302000b06fc01a301001a01b301ae01000806fc01000dad2ad5098613c08890c68b08eec9c1da8506c082daecd902fa98c0c8d701e2f58d928176ee8cfd9f3683c08ab120b5a6b9b70ae78ce8bd09e180fbc909b3ea88f903a0aafec30391a3add301f0e281e571c5f3fb56000501b601b2c9b303001101b6018ab5c35a94fd2894ad188c9b0c000701b601b8cd02000b01b601ad01001a01b6019f010103000605c901108f02000db92ae1098613d1cbc2bc9f08f6c59e9bb106c5eec0e9b502fcecb4debb01e4c18685bd77d8f6fce336b487c4ad20d2b7dc9b0af0e7f48909e9e3c4e509bca484d503a3a196f703948c81c701f2bab49172abfacf59000501af01d1bea703001201af01b1f75a94fd28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af018e0100050781010dbb2ae3098613d4c1b5bacd08f7ef98a6a306c6eb91e8ef02fda5888ce101e4e384ee8777eaddfcd936bc93b8d720d7a5a2810af2b78bab09eb9ed0ff09bdd8aecf03a3dfc5d50394c88fc501f2debcc372bcfbdd55000501af01d6d1e503001101af018bc6d55a94fd28bebb18a5bd0c000701af01bc9b02000b01af01bb01001901af01108b01010000000dc52aed098613e38ef4b2b308fec0fadcdd06cbdaa6e69102ffc0a8f49f01e68cfef8f978c3e0fca736e4cefea920efc8feff0afac2ffd509f2c68e8109c4de80b103a697afab0396f4d5bb01f492e6bd739281a33ea8bfdd22f0b39b64001101b2018caeab5a94fd28dcc518b7c30cf0db069ea303bee515000901b501200dc503001a01b501fd010100000ff302000dcd2af5098613eee6c0abeb0983e8e388a506cfcceae3f90381a2f6adb701e794fa9ba1798afcfbff3784fecfd12182ff96970b80ffdcdd09f8b2bee909caafa89903a890eaa30398e58db301f5a3888573d685db5e000501b901858102001302ee0181a367cbd128f4cd08000701b901949502001101b901cd01001a01b901f201020000010700810feb02000dd32afb098613f7c899a6f50987e6d1a8fb06d2c2dde2a70382ccf0b8a901e7faf6d4ff79c0b1fbe1379da2accf2191c7e7c90b85eda2c309fce3e3b709cecca68703a9cbf6bd039a99b7ad01f68fa19b748989853ea8bfdd2394bbcd6a001201b501bfbd67cbd12986d308000701b501998b02001101b501d301001a01b501ea010200000fe302000dd92b8109861480a9f2a1ff098be4bfc9d106d5b8d0e0d50383f6eac39b01e8e0f38edd79f5e6fbc337b5c689cd21a090b8fb0b8adae8a90a8195888509d2e9a3f503ab8782d7039bcde1a701baf9bf9774bc8caf3ea8bfdd1ca9d79310ffb4a508f3bffb0485fa9502b6e2f3018dfdd767cbd12998d91f97af12dae90b9e81069ea302eaed01d9db728533eb1f8d210dd90aaf09ff0983038101e701a5694d372321150f0b07050301130fe2010201b800450101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block46 (.nil))
      27 2238 0xb21220e1b06010c081b19010c0d000a0de6010bfb29a309861d8ee7fb92eb11bc8b96d88d07f8b3d090e305e9aeb29daf02d2e6c5b0a101cba3f6b6c76abdbe849930b39c99971d8590f5c109d785d1eb08def5bdbf08b6b8f38f02f4fcbf9502e7bdd18501dfe4a5f365dc919d3ea8bfdd21f485df63000901d201ec80e903000501d20180956bf6f123fcfb1f97af15cafd0e000701d201a2d102000501d2013be71f8d220bfb07001a01d201f5010100001a05020102101707101b0402013c0c011016000808fe01d902000c8729af09861dac82f982b711cdcec8cea10880afacd28f05ef9a989a8b02d5bab9c68501ccefefaa836ba8a883dd30e3e3d3931da2a298a509e0e0ddb708e7d886db08bef2eeeb02f7f2d7c902eaa6a4f901e1c4e7df66c297f15e000501ba019687fb03000901ba01f0eeed02b6e2f37cfcc96ce39524a1871f97af15e0d116000701ba01a5f502000601ba01a31f8d220c8706001a01ba01d80102000012cb02000c8d29b509861dbad0b7fa9d11d6b0a1c9ab0884ad9af2e505f2908b98b902d6e4b3d0f701cdd5ebe3e16bdddd83bf30fc87b0911db0eae9d709e5cea39d08ec89aba908c38fecd902f9ade3e302ebdacef301e2b588d566f59b9b64000501be01a7898903000901be01f3a5ef03000501be01bae36d99a724b38d1f97af15ebbb0e000701be01a7c702000601be01c11f8d220c8d06001a01be01ca01000801be0112c102000c9129b909861dc4aee1f4e111dc9c87c6870887818f88c905f489ad97ad02d7d5daadc301ce99e9b4f56c81ab83ab318c9f98e51dbac5f5a309e8ecd1e108eeffc3dd08c5f8c0cd02faaac19f02ecd2eaef01e2fff3f967979db75f000501bb01b2b4bd03000901bb01f4f59b02b6e2f37de49f6dbdb324bf911f97af15f2d716000701bb01a8d302000601bb01d51f8d220c9106001a01bb01c0010203000801bb019729bf09861dd2fca0ecc711e4fde0c191088afefda99f05f6ffa095db02d8ffd4b8b501ceffe5eed36cb6e0838d31a4c2f5e31dc98ec6d509edda97c708f3b0e8ab08ca95bebb02fbe5cdb902ee8794e901e3f094ef67caa0e15a000501bb01c3b5cb03000901bb01f7ac9d03000501bb01a2b96df3c524d1971f97af15fdc10e000701bb01aaa502000501bb013cf31f8d220c9707001a01bb01b301000a07e3019f29c709861de6b8f4e1cf11f0d5acbac90890a6e5d4e705faf1e493c302dae2a1f1cd01d087e190fb6cfdfc82e531c4f2c78b1ddcc4dded09f496f4cf08f99d999308cfe6e6a302fddf88b102eff7cce101e585ebb7688ea5995a000501ba01da8cb303000901ba01facaf502b6e2f37ef5b16ebbdd24e99f1f97af168bf916000701ba01acbd02000601ba019b1f8d220c9f06001a01ba01a101010000129902000ca329cb09861df0979edc9311f6c192b7a50892fad9eacb05fceb8692b702dbd3c8ce9901d0cbdee28f6da1ca82d131d58aafdf1de69fe9b909f7b5a39308fc93b1c708d2cfba9702fedbe5ed02f0efe8dd01e5d0d6db68b0a7b564000501d601e5b7e703000901d601fc9aa103000501d6019eed6edfe924f5a31f97af1693950e000701d601adc902000601d601af1f8d220ca306001a01d6019801020000050604010101100701180f6e1201181802130103141a0007039701128702000cab29d309861e83d3f2d19b128298deb0dd0898a2c296930680ddca909f02ddb69687b101d1d3da84b76de8e682a931f5ba81871df9d680d109fdf2809b0981ffe2af08d8a0e1ff0380d5a0e502f2e0a0d501e6e6ada368f4abed3ea8bfdd22fc8ecf67000801ba0104ffb8f902b6e2f37ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001901bb0112860102000011ff02000caf29d709861e8db29ccbdf128884c4adb9089af6b6abf70682d6ec8f9302dea7bce3fd01d297d7d5cb6e8cb482953285d1e9db1e83b18c9d0a8190aedf0984f5fae308db89b5f30381d1fea102f3d8bcd101e7b198c76996ae8965000501dd0187ba8303000901dd018188a503000501dd01809ba16fcc8d2599af1f97af16a8e90f000701dd01b0ed02000501dd013deb1f8d220caf07001a01dd01fe010200000c590927030501030e0403010c0000001c02060c2918311218010a20000a05f3010cbd29e509861eafbcafb8cd129cbde9a1fb08a49c8cf8950689bfa38ba902e1b484a88701d485cfb1d16f898581cf32bea598811ea5aff4e70a8cbad1cd098f93d09908e4f7dbc9038586c5b302f6fd9ec301e9b7908557000a01bd01af91f903000901bd0186ddff03000601bd01acb370cab725c3bd1f97af16c28b0e000701bd01b4d702000601bd01b11f8d220cbd06001a01bd01e101000a02f601c129e909861eb99ad9b39112a2a9cf9ed708a6f0818df9068bb8c58a9d02e2a5ab84d301d4c9cd82e56facd381bb32cebd80d51eaf8b80b30a8fd98091099289e8cd08e7e0afbd038683a2ef02f7f5babf01ea81fba956000a01b901babdad03000901b90188adab03000501b90181d5ef70eec325cfc11f97af16c9a70f000701b901b5e302000601b901c51f8d220cc106001a01b901d901000502f6010cc729ef09861ec7e898aaf712ab8ba899e108aaedefaecf068eaeb888cb02e3cfa58fc501d5afc9bcc36fe288819d32e6e0ddd31ebdd3d1e50a94c6c5f70996bb8d9b08ebfdadab0387beaf8902f9a9e4b901eaf29c9f57000a01bd01cbbebb03000901bd018ae4ad03000601bd01948971a4d525e1c71f97af16d4910e000801bd01b501000601bd01e31f8d220cc706001a01bd01cd0101000001070081000cc929f109861eccd7ada89912ae819b988f08ac97e9b9c1068fab89888502e487f8bdeb01d5d1c8a58d6ff3ef819332eeecd1fd1ec2c197cb0a9695dd990997f699b508edb1d7a50387fcdde702f9e5f2b701eb97d1f10185c4bfb53ea8bfdd23d1949510ffb4a508f3bffb058bcc8302b6e2f30182a8e771b6db25e7c91f97af16d7df0cf0db069ea303b7fb01d9db72853eed1f8d220cc90aaf09ff0983038101e701a5694d372321150f0b070503011311c9010101c000350101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block47 (.nil))
      30 2661 0xb9928c109861ba0a0f798e910acfa94a8bf0bd6fbe9f8ad07b7abf1fb9105b9d3b1b89503f2a9a3a88f02bd8ed0d3db01bea2b0b29d63d58788832da6d4d58d1b979999bb0987dddde90897a5e7c507f1b4ebb502dd8ccd9702d0bca3e701d1bae1c164000601c701a5d3fb1fde9ea512ad96f30b000501c701c4a8f303000501c701889767cbd121d6991f97af149a8f0997c1069ea30387eb17000501c70137fd1f8d240b9907001a01c7019b01010000158702000b9f28c709861baeeeb690cf10b5dbeda3c90bdd9d84f4eb07bba9e09be705bcc9a4b6c303f4b4aca6f902beb8cadecd01bf88acebfb648abc87e52dbef8b28b1ba5e1eaed098ccba3cf089bd78c9307f5d1e9a302dec7d9b102d1f0cde101d2ab82b70185c4bfb543c9dcad1fef9fb312b781f57d000501c601c6dff502b6e2f374c6b167cbd121e89f1f97af14a4f9099cb7069ea30389bd1f000601c6019b1f8d240b9f06001901c601158602000504dd01eb02000ba728cf09861bc2ab8a85d710c1b3b99d810be5c9a8f09307c0d1c8c7af05c0bbe8b4ab03f798b8a5b102c09b9897e501c090a88ea364d1d887bd2ddfa883b31bb998828509938880d708a1c3bcfb07fba3918b02e0c194a902d3e185d901d3c0d8ff6091e2d16a000501c30185f69b03000901c301c9fecd03000501c30199a967cbd12280a71f97af14b3b109a2ff069ea3038bd517000601c301c31f8d240ba706001a01c301ea0100060c9f01ab28d309861bcc89b4809b10c79f9f99dd0be9dfbaede707c3a5bcdd9305c2b58ab39f03f8cabea4cd02c18cbef4b101c0d4a5dfb764f5a687a92defbfec871bc2f38dd10996a6af9b08a4b9d5af07fe8be4ff02e1bdf1e502d4d9a1d501d48bc4a360b3e4ed66000501d40191a1cf03000901d401cbcdf903000501d401c2e567cbd1228cab1f97af14bacd09a6a3069ea3038ce117000601d401d71f8d240bab06001a01d401dd010100002d120c24130419020e0302040c1200070deb0114d702000bad28d509861bd0f8c8fdbd10ca9592988b0bebeac3ecd107c4cfb6e88505c3b1dbb2d902c1c592a2d701c0f6a4c88165878d879f2df7cbe0b11bc7e0d3b70997f5c6bd08a5f4e1c907ffc08ef902e1fca0c302d595afd301d4b0f9f560c4e5fb65000501c00196f7a903000901c001ccb5cf02b6e2f375d7c367cbd12292ad1f97af14be9b09a7f5069ea3038da71f000601c001e11f8d230bad06001a01c001d60102000014c302000bb328db09861bdfc687f5a310d2f6eb93950bf28bdee98f07c8cda588db05c6a7ceb18702c2ef8cadc901c1dca181df65bcc287812e8fefbdaf1bd6a9a4e9099ce38ca308aaa686970883dd8ce702e3b7acdd02d6c9d9cd01d5a19aeb60f7e9a56a000501c401a7f8b703000901c401ceecd102b6e2f37695dd67cbd122a4b31f97af14c98516000701c4018ef902000501c40138ff1f8d230bb307001a01c401c201000804c401149d02000bbf28e709861bfce185e4ef10e4ba9d89a90bfece94e28b07d0c981ca8705cc93b4ade302c5c380c3ad01c3a899f59b66a7ac86c52ec0b6f7ab1bf3bac7cd09a6be97ef08b388cfb3088c9788c302e6adc59102d9b2adc101d781dcd761ddeff965000501c001c9fad303000901c001d3dad503000501c001929167d9bd22c8bf1f97af14ded90e000701c001929d02000601c001bb1f8d230bbf06001901c001149c02000501c001ff02000bc928f109861c958ceed79910f387dc818f0c8985c1dc9d07d79ae480c105d182c9ab8502c7dea1aaeb01c4d294808d6780af86932ee8f2bcfd1c8bdea4cb09aeca8c9908bab08cb508939cdaa502e8e5aee702dbdef3b701d8bce8f162b2f5bf64000501c001e6a79503000901c001d7e18302b6e2f377f9e768b3db22e6c91f97af14f0df16000701c00194fb02000601c001ed1f8d230bc906001a01c001fe010005038401f902000bcb28f309861c99fc83d4bb10f5fdceffbd0c8b90cadb8707d8c4de8bb305d1ff9aaabf02c896f4d99101c4f492e8d767929686892ef0feb1a71c90cbeab109b099a3bb08bbeb98cf0894d1849f02e9a3ddc502dc9b81b501d8e29ec362c3f6cd64000501c401ebfcef03000901c401d8c8d903000501c4018ec568c5e122eccb1f97af14f4ad0e000701c40195c102000501c40139f71f8d230bcb07001a01c401f8010200000107008113ed02000bcf28f709861ca3daadceff10fbe9b4fc990c8fa6dcd8db07db98d2a19705d3f8bca9b302c9889bb5dd01c5b890b9eb67b5e485f52f819699fb1c9aa6f5fd09b3b7d1ff08bee1b1830897b9d89302eaa0bb8102dd939db101d9ad89e762e5f8e96e000501c001f7a8a303000a01c001988502000501c001b88168e9ed22f8cf1f97af14fbc90e000701c00196cd02000601c0018b1f8d230bcf06001a01c001ec0102000013e702000bd128f909861ca8c9c2cca110fedfa7fac70c91b1e5d7c507dcc2ccac8905d4f58da8ed02c9c0eee48301c5da8fa2b567c7cb85eb2f89a28ea51c9f94bbe309b586e9a108c09cbd9d0898ee828d02eadee9df02ddcfabaf01d9d2bfb962f6f9f73ea8bfdd20fcfdfd72000901bd01daffdb03000501bd01ccdf68fbf322fed11f97af14ff970e000701bd01979302000601bd01951f8d230bd106001a01bd01e6010005069c010bd528fd09861cb2a7ecc6e51184cb8df7a30c95c7f7d59907df96c0c1ed05d6eeafa7e102cab295c0cf01c69e8cf3c967eb9985d72f99b9f6f91ca8efc7af09b8a597e508c392d5d1089bd6d68102ebdbc79b02dec7c7ab01da9daadd6398fc9361000501c00188a9b103000901c001dccf8702b6e2f378f69b699fff238ad51f97af1586b316000701c001989f02000601c001a91f8d230bd506001a01c001db01000503a501cb02000bdb298309861cc0f5abbecb118dace6f2ad0c9be992d1d707e394aee2c305d9e4a2a68f02cbdc8fcbc101c78489ada768a0ce85b92fb1ddd3f71cb7b898e109bd92ddcb08c7c3fa9f089ff3d3ef02ed96d3b502dffbf1a501db8dcbd363cbffbd64000501e50199aabf03000901e501df868902b6e2f379b4b569d691239cdb1f97af15919d16000701e50199f102000501e5013ac71f8d230bdb07001a01e501ca010200001010012b1a1d010e0a13120c0c000000050203035d62030f331204160a010e24000a02fe010be7298f09861cde90a9ae97119ef098e8c10ca8abc8cad307eb908ba3ef05dfd088a2eb02ceb083e1a501c8d082a0e3698bb884fd2fe2a58df31cd4c9bbc509c6ede99708d0a6c3bb08a8adcfcb02f08cebe902e2e4c59901dcee8dbf64b2869161000501ba01bbacdb03000901ba01e3f48d02b6e2f37ab0e96ac2b523c0e71f97af15a6f116000701ba019d9502000601ba01831f8d230be706001a01ba01a901010000138b02000bf3299b09861cfbaba79de311b0b3caded507f38be7e59b05e5bbee9fc702d183f7f78901ca9bfb949f69f6a284c13092ecc7ef1cf1dadea909d0c8f4e308d9898cd708b0e7cba702f383849d02e5cd998d01dececfab65988ce53ea8bfdd21ddaef710ffb4a508f3bffb04e8e29102b6e2f37bad9d6baed923e4f31f97af15bcc50cf0db069ea303a0b901d9db72853bbf1f8d220bf30aaf09ff0983038101e701a5694d372321150f0b0705030113138a010201bd00370101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 270 0xfff0200050601f50100051b01ed021d1c1b2f2a05061301010a050feb1000052101e50100055301dd021f1828010202010105080c111705030110050fdb1600055101c5024b080104250104010118180d010204010202121500051801bf021b0207181715041302151e04090403051200050193010fb90200051f01b702031f141c0b0a021f120c090101020e050fb51400052701a901000506019d020100000f8f022305141719171009130502130101010110050f8d020300000f852200052301f502040c0106190c0c180412012c050f0402030112050ef3020300000ee51e00050601df0100050601db020100000ed9021502040c0d11031c1829070d070201021005021b00450101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block49 (.nil))
      35 300 0x11e50208051a2f0154120f260b06090b010e0502000011dd021a05030101180e0702180130180c0c01100511db2d00051d01d10100053601cd020f1820230103010f0504240d0c0511cb1200051901c502011e1618020908300403100302040e0511c30203000011b91a00050601b50100050601ab0201000011970700050601f50100052301eb020203010117192108020527090c0502020202120510e91800052501e30100052501e102060d06010a0e170118160101140417010f020701140510df1a00051f01bb0100051f01b5021603153309080402010425130b020e0510b31400051d01b10201000010a302010f0a170525021712091b010c0510a11800051d0191021d06110814041004040908050128090e06051205108f02030000108d02012000430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block50 (.nil))
      36 284 0x14a1021b0602181418031a0e1b07190c05149f0203000014831900050601fd0100051d01f102122002090e1719192a0303010c0513ef0203000013eb1800050601df0100050601cf0201000013ad0204010e07022d7a021719020b040403011005020000138d1f00053601f9021009490b0807151b0207080103040e0512f71400051701db02340f210a0707061e0f0f06010c0512d91200052101cd0100055501c5023401010c07050f060201110718120601100512c31600051b01b702060201192c04541a02070110011d0615100512b51600051901a50202181817010f02030103042717070e0512a314000521019b020100001289021102011602120604135d19141f0d08041005128702030000128102012400450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block48 (.nil))
      22 2282 0x4011303190f090113051516071203021011000a09db010601de0119f0ff83fba10fc3e5e8e3c70b8beda6a2c50787c5c6f38918000601c60103d9a4b7b69706000601c001029bfca1a0c106000601ba01018189f7ebef06000501b4013c9e9ea9e705001901af010506a1014c01aa01280ad103001a038201c9010be7024dd2fd8bf1e30ad127f909860596cccdcbed02ad9797d18301b4dadafdb55ed48b8aeb2b83a7f9a519e8b1c8e308cdbb98a107e2d6b09d07bed9858d02cbc7badf02bfc8acaf01c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb0990d98504a794db02b6e2f36e9ddf67cbd11ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951dfd1f0ad10190001a038301e40103000017ad020009000601da0119ffccc2f3870fccc7c1ded10b928ec19f83078bc3b593df18000601c20103dbafc0b58106000601bc01029d9cc09fe706000601b6010181d2e382e906000501b0013cc09d92b105006601ab01270ad703001a03bd01ac010bdb024dfee5c8d9950ad727ff09860599c2c0ca9b02aec191dbf501b5c0d7b7935f89c08acd2b9bcbd6a319f6fa9a9508d2a8de8707e787d4eb07c2f682fb02cd82c6f902c0fcd6a901c7e7f7af50000603bd01cda7e51ea3928b12958aed0995ecc304a9cbdd02c091fb6edbf96adba9208fd71f97af13a3810cf0db06b6ab02f5e501e0a3728535b31dfd1f0ad73b001a03bd01d60104000001032807011a1503081018140412000b03bd011791020004000601fc011a8e9a81eaed0fd5a99ad9db0b98afdc9bc1078fc1a3b4b518000601e40103ddbac9b3eb06000601de01029ebcdf9f8d06000601d80101829bce99e306000501d2013ce29bfafb05001901cd010506b7010a01c8010506b7010601c301c1b7809504000606b7018facdabf018a95808f09000501af015b9cb9cb04003901ab012e01001b01ab011790010bc9024eaace85c0c70add28850986059cb8b3c8c902afeb8be6e701b6a6d3f0f15fbef58aaf2bb3efb3a11a85c2ebc708d796a3ed07ebb8f9b907c79380e902cebdd39302c2b180a301c8d898a551000609ee01f2ddb71eb49399129fa58f099b808104ac82df02c1c5e96f9a936b97a320a1dd1f97af13adeb0cf0db06b9f902f7b701e1a1728535d11dfd1f0add3b001a039201c8010400001c1f1f08170301012f01050e05010e14000a0be8010601da011aa1d6d5dff50fe180e6d3930ba0dc8096e90794e98bdffd05a0aaf7c6b103e09ed5b2a324000601b60102a092b39e9506000601b0010182fcdd8ddb06000501aa013d8fc586b305006601a501270ae503001a039f01eb010bbf024ee584819fdf0ae5288d098602b1cdd99fff01b7aecf93996086918a872bd49f84c91a98f982df08ddd380f507f1a5aaa107cce4a8d102d0b78e8b02c4a1b89b01c9edeeed4a000608a601a4cfcf1ecaea8112acf2e709a1efa904afa1b702c3b5d16fed8b6be79b20b9e51f97af13bca30cf0db06bee102f9cf01e2c9728535f91dfd1e0ae53b001a03a201b501030000169f0200090006028b011acdbf92c7a70ffba5f1c4b10bb3bfd18ca307a0e2d6c1ff05a98cd0c1bb03e6bff0aee102b5cbc7c0d502a3f3909c8701b9e0c4c0b30184d79ed2c93c000501cf013df5c1c09105001901ca0107a6dfbbf305000a01c50102b7cabed105000601c001c58bed9f01baf9bf9701928895dd018ce3f2cd13000501ac015cf9c88104003901a8012e01001b01a801169e010904160a07050707020407041903100110054fe8bdb7d5f50af7289f098661a6b089ad2c9d8a9bc31ac4d2f6f508ec9bd2a707feb9988b07d9bba29b02d4e8b2d902c8beb68901ccbed1cf4e000601d50194f0c51efdedab12cbc1cd09b1a9e304b6c6bd02c7d19b71a7d96d9b8920eff71f97af13dce10cf0db06c9cb02fec501e5c3728536d31f8d1c0af73b001901d5010b8f01040000000b8128a909861ae5eafbb9d11089f3b0bc970bbdf6fe86b507a7b4b8f8b905adfbe5bedd03e9fcfface702b7e6e8a89302a5fe999af101bb8abecba50185d0d1a3bf61ffb388fb3eae94eeb72cc5c5e1951adcf6d3f308f4a7c6d10885e0d58d07e0c0f3fd02d7a09caf02caeafbff01cdf9dde97b000501e50144d39fa31f9a99ed12dcc2db09b9f4f504bacceb02c9fcfd728faf6dfeff218e811f97af13eee70cf0db06cfcd0381a301e795728537851f8d270b813c001a01e501f50101000003011008190c0a026e06021a1a070c041016000703c90115c102000b8f28b709861b87f58ea6bf109eacd5b0d90bccc4bcfe9b07b0da8fc4d705b4e49cbaf303eeec94aa8902baf3afec9d02a8f48c999f01bcf8b6a7ab62fc8488b52cfe998fbb1afef5bcbd08ffd1e9bf088ffeaac307eaaf99d302dad4e3c102ce8fddf101cfffd5a76d000501ca0142e9c5fd1fc1f1e3129ce4c50c000501ca01c0a2c503000501ca01a0c167cbd121b88f1f97af148889098fa7069ea303858d17000601ca01cb1f8d250b8f06001a01ca01c001020000000b9328bb09861b91d3b8a18310a498bbadb50bd0dacefbef07b3ae83dabb05b6ddbeb9e703f09e9aa9a502bbe4d6c8e902a9def698e301bdbcb3f8bf639fd288a12d8eb0f88f1b88d0c8890982f098830892f4c2f707ed97edc702dbd1c0fd02cf87f9ed01d0cac0cb6f000602920181cbc91fcd9d9712a3abf10b0005029201c1f1f1030005029201c9fd67cbd121c4931f97af148fa50992cb11000502920199010006029201df1f8d250b9306001a029201b10101000073030217011305090f1003020318250701010201140000001b04050f0917061d0a01021801180c0a0201123000071401044317021712020518020d0a0c0d000a01d1010b9528bd09861b96c2cd9ea510a78eaeabe30bd2e5d7fad907b4d7fde5ad05b7da8fb9a103f0f79da8f302bc9da9f78f02aa94ab98c501bddeb2e18963b1b988972d96bcecb91b8dbe8def0984bfafa50894afcf9107eecc97c102dc8fefdb02cfc487eb01d0eff69d0185c4bfb5438dceaf1fd2f2f112a6cfc708f3bffb04c2d9c702b6e2f373dedb67cbd121ca951f97af1492f309949d069ea30386df01d9db728537e91f8d250b950aaf09ff0983038101e701a5694d372321150f0b070503011315a9010101c700230101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1327,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 276 0xfff0200050601f50100052001ed0204070b21018d0204010c24100305010e050feb1500051f01e50100054f01dd020e08030502181449190f040601010e050fdb1400054f01c5020b25120508240201012911100c0f00051c01bf02150404270b0114040b0a0101191701090802051500060199010fb90200051f01b70214010404010110020730163216030e050fb51400052701a901000506019d020100000f8f021c1415071712011e180305050406010110050f8d020300000f872200052501f5020b060407100418180809020202011c141401030114050ef3020300000ee72000050601df0100050601db020100000ed9020d0303010d061a02011404150318170a080304011405021f00450101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1327,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block53 (.nil))
      35 280 0x11e502120601130c180c0c061218210b030101100502000011dd020707050a1a12321c04150a0511db2900051f01d10100053801cd02131f0833050102020201063c05020e0511cb1400051901c50206010203011602430530110601010e0511c30203000011b91a00050601b50100050601ab0201000011990700050601f50100051d01eb02061d02380d03180b180408020c0510e91200051d01e50100051d01e10203061f064217190f010107010c0510df1200051f01bb0100051f01b5020104010811180c0c5818013b12030e0510b31400051b01b10201000010a302240627010415034008010a0510a11600051b0191020d060407500a3e0103010201010101021005108f02030000108d02011e00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1327,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block54 (.nil))
      36 283 0x14a102130106230c2a0205043804050110000501b901149f0203000014830800050601fd0100051901f10219113c1a0b201a04080513ef0203000013eb1400050601df0100050601cf0201000013ad0204115e041204021b0707020501010e05020000138d1d00053601f902090f1505182c100a1c05090107010e0512f71400051701dd02170c1809032c010d010603060c0512d91200052101cd0100055701c5020e08051d0f0418192f0e040202011000053601c30100051b01b7020a02010a251914030526061402010101100512b51600051b01a502070c010301161a181206181811050201100512a31600051f019b02010000128b020a0146050b081d140301090702070e05128702030000128102012200450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block52 (.cons rankEight1155Head1279component_07Block51 (.nil)))
      31 242 0x17cf021a031e12040317160318090908140201100517cb0203000017b1020100001795021a030401140417300314042603010601100517933800051f01f1020f070113010402171911040201120611070e0803140516ef0203000016a32000050601fb0100051d01c5021603012d03063f021c0f05020c0515c10203000015b51800053901af0212060f0a0b0c010e0a1104031602170313020101140515ab021a0a0e0a120501101d171b01020b010307011205040000159f02010000158b3a00050601ef0100050601e10201000014db02130a0e0a16011914110506010c0514d70203000014c7020120003b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block56 (.cons rankEight1155Head1279component_07Block55 (.nil)))
      31 236 0x17cf02160202160c0806481809020c01010e0517cb0203000017b1020100001795021a2d010206120b062e09020e08010e0517933400051d01f1021506011503110718170118110402010a0e01120516ef0203000016a31e00050601fb0100052101c50201140102012a650b0c02150321040b01100515c10203000015b51c00052f01af0202020118161364150601221115010e0515ab020605010132105e1a0618041418010e05040000159f02010000158b3000050601ef0100050601e10201000014db0204060301181818180d050501210b02010101120514d70203000014c7020126003b0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,1,true⟩],1747,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2277 0xff902000dd32af5098613ec83bddfd30982c7b3abbd06ced6bf9ff10380ed918ebf01e6f4d788d978fa8984c736fda7828920feb1819f0affbb80b509f780ebe109cecca68703a7d5cecb039a99b7ad50000601b501c5f2c303001901b5018cedcb678fd72986d309000701b501998b02001101b501d301001a01b501f801000501b501f102000dd92afb098613f4e08dc3d90986c2fac1d706d1cad9ebf3038296a8eb9d01e7da98c0ab79af9f8fb53795bcd8bb218cf19bbd0b84a5debf09fbafcbc309d2e9a3f503a98feec1039bcde1a74f000501b50173f8d8a904001a01b501abc1678fd72998d908000701b5019e8102001101b501d901001a01b501f001000501b501e902000ddf2b81098613fdbcdda7df098abec1d7f106d4bef4b7f50383bfc0c7fb01e8bfd9f7fd79e4b59aa337add2aeed219bb1b5db0b8990bcc909ffdeaba509d786a1e303aaca8eb7039d828ba14f000501af0174abbe8f04001901af018de9b7678fd729aadf09000701af01a2f702000f01af01210ddf03001a01af01e8010200000fd102000df12b9309860996b1979abf06dd9bc49bfb0387bb87de9501eaf09e9ef37b83f7baed37f693b28321c6f284b50b97d0d6e70a8ceacacb09e3dd9bad03aef8ee9903a19f898f4f000601d801c3efc103001a01d801a399678fd729e0f108000701d801b1d902001101d801f101001a01d801d001020000732f0a14050c02022c07060f03010e000000040618120618110502061712010c0c011028000a10dd010df72b990986099aacdeb0d906e08fdee7fd0388e49fbaf301ebd5dfd6c57bb98dc5db388ea988b521d5b29ed30b9cbbb4f10a9199aaad09e7fa999b03b0b38e8f03a2d3b38946000501af0175f6d5a704001901af018fe18f678fd729f2f709000701af01b6cf02001101af01f701001a01af01c901000506dd01c502000dfb2b9d0986099cff8dea9506e287f0c5a90389d584ce8701ec99b5fbd17bdcc6f7cf389eb7c28121df87dae70b9fd7f3cd0a948dea9909eae2ed8f03b1afa3b303a3cbcf8549000601b00198c3eb03001a01b0018ab3678fd729fefb08000701b001b9f302001101b001fb01001a01b001c40102000001070081000dfd2b9f0986099ea8a5c6f306e383f9b3ff038a8db797d101ecbba18e977beea3d0c938a6bedee721e3f2b8f10ba1a692fb0a95c88a8f09ec97978903b1edae8503a487dd8301ba8da68176a9bb8d59000806cd0110f5c9a304000d01ac01909f85678fd72a84fd09000701ac01bbc502001001ac010dfd02001a01ac01c101000601ac01892bab098609a69fb3f3a706e8ecaecc83038cdfe6d18d01ee86a3fdbb7cd8cfe6a538d6ea8bcb2280f2edad0baafbcf8f0a9ea5c9d309f4d192e503b4e1edf103a6f0b0f701bb97d3d5778f86d93eb2c6c752000501ac0182939f03000d01ac01919af1678fd72aa98909000701ac01c5b102001101ac018901001a01ac01b301000601ac01932bb5098609acedaac2fd06edd8daf5b1038ef9e3c0ff01efafbbda997db19fa38738ff8e9bc9229988c3df0bb382ebf50aa5c8e9a109fbd6e4c703b798a38b03a99cf6ed01bc9cd89777e3db833edef2dd52000501a6018e9fa503000e01a601828b678fd72ac79308000701a601cdcb02000f01a601200e9303001a01a601a701000606b4019f2bc1098606f3c1908db50391cc92fabb01f0fabec9bd7e9bcbb8e339afb9c8ad22b688f89b0bbcd8a8890aaea6a8e50a8490e0a303ba8ce2f703ac85cae101bdbcaab378c9a6cf3f948e914c000501a9019ce0f903000d01a90192fdf7678fd72aeb9f09000701a901d7b702001101a9019f01001a01a90199010100000f9102000ea72bc9098606f7b1b3c88d0393addda0e301f281eb93d57ee2be9ccb39cfd6bbc522c9b3f0c30bc391a5c10ab48fa8bd0a89e2888b03bc858dbf03adf682d901bea6e19b798d83d73fb7cb8956000501a601a6b7b103000d01a60193d0bf678fd72b83a709000701a601ddff02001101a601a701001901a6010f9002000602ca01b72bd9098606ff91fabdbd0396f0f1edb301f490c4a8857ff0a3e49b3a9090a1f522f089e1930bd083a0b10abfe1a7ed0a9584d7db03bff5e2cf03b1d6f2c901bffbceeb7a94bde73e84b7ab4c000501a401b9e4a103000d01a40194f5cf678fd72bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b000601a4011f0eb703001a01a401ff010100000ef102000ec52be709860399fbd3f0b901f5fdb2a9ef0180ecacd2f13ac8c2ebbf2391f4f3d90bdba6fbf30ac9f987a70a9ef2fdb103c3a8ad8d03b4fbd4bb01c1b5eee17b8b80d53eb69ead510005019b01cadbc303000e019b01868d678fd72bddc51f85a912def90bf6cd069fd3140005019b018b010006019b011e0ec503001a019b01f001020000000ecb2bed098601f6e2f3e1c10181a1c2dddf3ae0d8c1f123a0b58df70be091d9fd0acea7e7890aa38ffb9f03c4e2cd8303b6affeb501c285d7ef7bbde6bb3ecfffe3480005019b01d1fcad03000e019b01c483678fd72befcb1f85a912e6d70bfbc306a29d02e99b01dae51a0008019b01cb01001a019b01e9010006019b01cf2bf1098601f7a6ca86cd0181c4fc8fd33af0e6fbbd23aa8aca8b0be3ae98d90ad19ca6f50aa5f8cf9303c5dee2a703b7a89ab101c2baf3a37bdfd4ff3ee19687410005019501d6e7c903000d01950196eda7678fd72bfbcf1f85a912ebeb0bfee706a3f9150005019501a10100060195011d0ecf03001a019501e5010006019501d12bf309860181d6d8e8cd3af8ee98a323aef5a8950be4fcb8870ad2d6c6eb0aa7acf98d03c69cecf903b7e4a8af01c2d5c0fd7bf0cca13ee9e1993b0005018f01d99d9703000e018f0181f9678fd72c81d11f85a912eeb50c80b906a4e7140005018f01bf010006018f011c0ed103001a018f01e3010005018f010ed52bf709863b88fcd1ef23b8cae4a90be898f6e30ad5cb86d70aaa95cd8103c799829d03b8dcc4ab01c38adcb17c92bae53efaf7bd1c99a4e511de88b308eeacbd0483ceb302b5af850197ab9d678fd72c8dd51f85a912f3c90c83dd06a6c302e99b01dbfb71c333cd1efb1b0ed50aa909ff0983038101e701a5694d372321150f0b07050301130edf0101018c003f0101000100
      (by decide) ⟨873, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block58 (.nil))
      27 2232 0x11b902000cdb29fd09861ee6cbd8eded12bdc7828edb08b3a0a3efb50694c2abafc902e6b5b6cfe701d786baaff170d2cfabaf3399f5c2a11edcacf4c70a9ee4a6ed099fd9f0b908fa88d0ef038ac8d09302fe82f0a501ecdee3a55b000a03a301efaa9903000901e3018ff3df03000601e301979372d991269ddb1f85a916f89d0e000810bf01f101000601e301c71efb220cdb06001a01e301b8010200000a221e1404150201050d1e0301150e0000000a03011d061218050d062d0f080525000b04da010ce52a8709861efee9b6bcd312cc8c878ae508b9ee9abf8b0699aed7d8f702e8cfb3bfd901d8afd28ccf71ab9ee89133c299d29f1ef4c2caf90aa6ebc3d309a6fd908709818ea2d1038cff85ad0380afb69b01ee99839b57000a07c6018bc6a703000901c00193f7e103000501c00183fead73b3af26bbe51f85a9178aa30f000701c001bfcf02000501c0013ff91efb220ce507001a01c001a50101030006099201118302000cf92a9b09861fafa4f1da9f12e9969182f908c78a87deb706a387b0abd302ed83ad9fbd01db8281c68b72dcbde1d53492e1f29b1fa4edf7dd0ab6f9fd9f09b5c3cfa3098f99c6950391ebefe1038588c28701f18dc3875b000a01b901afa8f503000901b9019bffe503000501b90185cce174e7eb26f7f91f85a917aeaf0f000701b901ab9902000b01b901f901001901b90111820200050bed010cff2aa109861fbde9f6d6a912f1f2e0e6ff08cb85cef4d106a5fbcaf7d502eeacc4fc9b01dbe7c2fddd7391d3ecc334aaf7c8cd1fb3ae91fb0abbe4dba909b9f2af850993b6c4830393a68fd70386bcec8101f1fda38157000a01e101bfdba303000901e1019eb5b303000601e1018ad7759dfd2789ff1f85a917b9990e000701e101acdf02000a01e1010cff02001a01e101f70101000011020202012d031417301f010c000000040f0611130c031a1108121818010e24000a0ea9010d832aa509861fc7c2cfa98512f7db95ff8308cdd7feae8d06a7f3dcd58102ef9daa8faf01dcab99a2e973b58d9eb734bb8682991fbd83ce8f0abf819a8509bce6eef109969f97f70394a2a4fb0387b587fd01f2c7e2fd57000a01b901cad29703000a01b90183e702000601b901b3fb75c2892796831f85a917c0b50e000701b901ade302000b01b9018301001a01b901f101000601b901852aa709861fccaefbd2b312facfb0cb8508cf81968aeb06a8efe5c3d702efd5dcd8f901dccd84b5af73c6e9f7b134c38d9eff1fc1eeac990ac0cfb9b309bea18ee70997d3c1f10394e0afcd0387f195fb01f2ed82fb56000901b30123d08dd104000901b301a0eb8103000501b30186c8cd75d48f279c851f85a917c4830f000701b301aea502000901b301220d8503001a01b301ed01000608c9019d2abf0986139dc1efdb9d08deefb2e3d306b4c0cff3df02f4fabbcbf101dfe38a93f7759bc2a2e935a3e3f8c71ffbef95910ad3fab1db09cfdc8def09a8c7b9a9039ac9afa5038dc2bde301f6ac82e350000a01cc0191d78903000901cc01aac1b903000601cc01c0a577acd727e49d1f85a917efab0e000701cc01b4bd02000b01cc019d01001a01cc01c701010000070903030330150712020412260d0e14000709ec0110c102000da12ac3098613a3aaa4f3a108e1c1e29d8f06b6b8e1d18b02f5eba0df8501e0a6e0b98375befbd4dd35b3f2b2932085c4d1a50ad796f0b709d2d0cddb09abb08d9d039bc5c4c9038ebad9df01f6f6c2df55000a01b7019ccdfd03000a01b7018fed02000601b701e9c977d0e327f0a11f85a917f6c70e000701b701b5c102000b01b701a101001a01b701c00102000001070081000da32ac5098613a69ebfbfa308e2eaf9f9ed06b7b4eabfe102f6a3d3a8cf01e0c8cbcbc975d0d8add735bbf9cef9208aafafaf0ad8e58fe509d48aedd109ace4b797039c83cf9b038ef6e7dd01f79be2dd0184f79b933e84b7ab24a289b768000801b50105acf78704000501b50188fe9b77e2e927f6a31f85a917fa950f000701b201b68302000b05c501a301001a01b201bd01000505c501af02000dad2acf098613b4e3c4bbad08e9b8f0c9c306bca196e98f02f8bdd098c101e1f1e3a8a776a9a7eab935e49ddef720a2c585e10ae0ecaccb09dbae8d9f09b3ea88f9039eba84b50391a3add301f0e281e5718498bd58000501b201b2c9b303001101b20189e5b55a94fd2894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201ae01020000109d02000db92adb098613c69ce483b908f1affef5f706c289cc819302fb8fffd1fd01e3bce697cb7793d480953694c98bdb20bfc5ba9d0aeac1e8df09e48bcce309bca484d503a1aec4a103948c81c701f2bab49171e9e4895e000501af01d1bea703001201af01e1a15a94fd28b8b918a1ef0b000701af01bbd902000b01af01b901001a01af019c0100050496010dbb2add098613c990fecfbb08f2d996d2d506c385d4efe902fbc8b29bc701e3ded1aa9177a5b0d98f369cd0a8c120c4b098a70aec90888d09e5c5ecd909bdd8aecf03a1eccef30394c88fc501f2debcc371fadbab55000501af01d6d102001202e4018af5f35a94fd28bebb18a5bd0cf0db069ad503bc14000a01b201200dbb03001a01b2019901010000000dc52ae7098613d7d683cbc508f9a78da2ab06c7f281999702fde2af8bb901e587e986ef77fe8095f136c4f4b8bf20dcc5eed90af497a4f309ece98ca709c4de80b103a4a3848d0396f4d5bb01f492e6bd72cfafd53e84b7ab22f0b39b63001101b5018bdd8d678fd728dcc509000701b5018dcd02001101b501c501001a01b5018b01010000108102000dcd2aef098613e3a6edfbcd08fecbec95a306cbe2a4d3ef02ffc3f9b1e101e68f95d18778c4f2f9d936e591abd720eff0e7810afad0a2ab09f2d28bff09caafa89903a69baed50398e58db301ba8da68173938cdd3e84b7ab1c99a4e510f5c9a308eeacbd0483ceb302b5af85018cafd5678fd728f4cd1f85a912cfff0b9495069ad502e99b01d8dd71c333cd1efb210dcd0aa909ff0983038101e701a5694d372321150f0b07050301131080010201b800350101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block59 (.nil))
      27 2081 0x12c702000c9729b909861dc1e7f5efd111dad7f9f6970886a7fd9eb905f3c7fdfcdd02d7b7ff8a9301ce87ffb9a56bf7ffdafb3187ffef951db7fff5f309e7fffcd108ee9db38d08ca95bebb02fa89e6af02ee8794e901e2eca3e9678ea7c75f000501cd01afb7ed03000901cd01f4beeb02b5af857dd9af6df3c524d1971f85a915fdc116000701cd01aaa502000501cd013cf31efb220c9707001a01cd01c6010200001b103405180e0a0b0a0102010c12000b0fb2019f29c109861dd599a7958911e6a8e4a69f088bccdc91b105f7b8a1b7b502d999c9b0bb01cf8fac83bd6cbef2bee331a89ce2ad1dcbaaee9b09eeb8fa8908f486b2e508cfe6e6a302fc8290f702eff7cce101e481a3e167d284cf5a000501d201c681c503000901d201f7dbd303000501d201abf76ebbdd24e99f1f85a9168bf90e000701d201acbd02000601d2019b1efb220c9f06001a01d201b3010100002418050c1f0c0702020132030e0104011016000709820112ab02000ca329c509861ddef1ffe7e511ec9199bea3088e9f8bcaed05f9b0b394e102da8aaec3cf01cfd382a8c96ce2abf0d731b8ab9bf91dd580aaaf09f1d5b8e508f6faf2d108d2cfba9702fcfea69b02f0efe8dd01e4cbe3dd67f3f3935f000501b701d1a6b103000901b701f9aa8702b5af857ed59b6edfe924f5a31f85a916939516000701b701adc902000601b701af1efb220ca306001a01b701aa01020000000cab29cd09861df2a3b18d9d11f7e283eeab0893c3eabde505fda0d6cfb902dbebf8e9f701d0daaef2e16da99ed4bf31d8c88f911de8aba2d709f88eb69d08fce3f2a908d8a0e1ff02fef6d0e302f2e0a0d501e5e0e3d568b7d09b61000501ba01e7f08903000901ba01fcc6ef03000501ba01a7e36fa881258dab1f85a916a1cd0e000701ba01afe102000601ba01d71efb220cab06001a01ba019901010000129102000caf29d109861dfbfc89dff911fdcab986af08969699f7a105ff98e8ace502dcdcddfd8b01d19e8597ed6dccd886b331e8d6c8dd1df280deeb09fbaaf4f908ffd8b29508db89b5f302fff2e68702f3d8bcd101e6aba3d168d9bedf3e84b7ab22f394f56c000801bc0104fe95a302b5af857fd1876fcc8d2599af1f85a916a8e917000701bd01b0ed02000501bd013deb1efb220caf07001901bd011290010204000802f601bd29df09861e9df2c081bb1291f7f39abd089fb6c080b30685fda6b3bf02dfe7c0809101d38af399d76ec8e0f58932a18992a71e93ebf1b10a86ced0bb0989f091cf08e4f7dbc90383a5b0c502f6fd9ec301e8b083c356000a01b9019ad5ef03000901b90183e7d903000501b90180e1c570cab725c3bd1f85a916c28b0f000701b901b4d702000601b901b11efb220cbd06001a01b901f301000604d901c129e309861ea7cb98d4971297e0a8b2c108a288efb9ef0687f5b890eb02e0d8a593a501d3cec9bee36eec9aa6fd32b197cbf31e9dc1adc50a89eb8f97098ce4d1bb08e7e0afbd0384a1c5e902f7f5babf01e8fac3bf56000a01bd01a5fadb03000901bd0185b68d03000601bd018ae970eec325cfc11f85a916c9a70e000701bd01b5e302000601bd01c51efb220cc106001a01bd01eb010103000701e1010cc729e909861eb6909dd0a112a0bcf896c708a684b6d089068ae9d2dced02e281bcf08301d4b48af6b56fa1b0b1eb32c9ada2a51eac81c7e30a8ed5eda1099193b19d08ebfdadab0385dbe5df02f9a9e4b901e9eaa3b957000a01e301b6f1fd03000901e30187ebdb03000601e301c8df71a4d525e1c71f85a916d4910e000801e301b501000601e301e31efb220cc706001a01e301df010100000131136911020118060c08170c0000001e06062a1d1318180a0b02020c22000704df01010700810000000cc929eb09861ebafcc9f9cf12a3b192e2c908a7adceace7068be5dbcbc302e2b9efb9cd01d4d5f688fb6fb38d8ae532d1b4bf8b1eb0eca5ed0a90a48ccf0992cdd19308edb1d7a5038699f0b102f9e5f2b701ea8fc3b75e000a01b901bcc4b303000901b90188d2f503000501b90181ddb171b6db25e7c91f85a916d7df0f000701b901b7fb02000501b9013eed1efb220cc907001a01b901db01000601b901cd29ef09861ec4d5a2ccab12a999c7facd08a9fffde6a3068dddeda8ef02e3aad4cce101d599ccae876fd6c6bcd932e1c2f8d71ebac1e2810a93c0cbab0995c290ff08f09aab9903879685d502fade8eb301eada83b356000a01b901c7e99f03000901b9018aa1a903000601b90186d571dae725f3cd1f85a916defb0e000701b901b98702000601b901811efb220ccd06001a01b901d301000503a2010cd329f509861ed39aa7c8b512b1f697ded308adfbc4fcbd0690d287f4f102e4d3eca9bf01d5ff8de5d9708bdcc7c732f9d8cf891ec981fc9f0a98aba9b50999f0f0e108f4b7a9870388d0a5cb02fc92b8ad01ebc9e3ad57000a01e901d8e0c103000901e9018cd6f703000601e901c4cb7290f92685d31f85a916e9e50e000701e901bad902000601e9019f1efb220cd306001a01e901c701010000101a101a14041701120b13030c0a0e000000030a02010202010f041d0e036718150318051202142c000a01c0010cd529f709861ed886d3f1e312b4eab2aad508afa4dcd99b0691ce90e3c702e58c9ef38901d6a0f8f89f709db9a0c13381dfebef1ecdecdaa90a99f9c8e3099bab90d708f5ebd38103898eb09d02fccec6ab01ebef83ab0184f79b933e84b7ab23deb2f710f5c9a308eeacbd058dbe9102b5af850182d99d72a2ff268bd51f85a916edb30cf0db069ad503bb9f01d8dd71c33fa91efb220cd50aa909ff0983038101e701a5694d372321150f0b070503011311c3010101b6002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block60 (.nil))
      30 2455 0x14db02000bb328d509861bcfbecddbd510c9a5c89db30beb9aeab9c907c49cdb81dd05c38cc2df9102c1b49eab9f01c0ec9299f96581e4fba72df596cfa91bc6a795ff0997b7dcd508a5bcf7810883dd8ce702e1e9d2ab02d6c9d9cd01d4a5e4cd60bfdca365000501bd01959ee103000901bd01cc96d702b5af8575d1ab678fd722a4b31f85a914c98509aceb069ad5038ef91f000501bd0138ff1efb230bb307001a01bd01da01000604ba01bf28e109861becc8d7d3e910dadee7e5bf0bf7d680ffad07cc93e9ae9105c8f4f7f79502c486cde4db01c2b795899d65ec9191832ea5c1fc8d1be3a7cabb09a18d98e908ae9ab6c5088c9788c302e4de929702d9b2adc101d685a4c161a5a7ef60000501bd01b78da503000901bd01d181f302b5af8576cd9767d9bd22c8bf1f85a914ded909b6d7069ad503929d1f000601bd01bb1efb230bbf06001a01bd01b301000606a501c928eb09861c84e6b5a2cf10e9a3ece1c90c8287a98eeb07d2e1dffde705cde1a4a0c302c6a0cad4cd01c3e0ace5fb66c4e0cde52ecde68c8b1bfbbda0ed09a994b5cf08b5bdd69308939cdaa502e794c7b102dbdef3b701d7bfc4b761f9fc9960000501c001d3a9b303000a01c00185f502000501c001b4b168b3db22e6c91f85a914f0df0e000701c00194fb02000601c001ed1efb230bc906001a01c0019501010000148f02000bcb28ed09861c89d2e1cbfd10ec9887adcb0c849197c59107d48af7dac505ceddad8f9902c6d8fd9e9701c48297f8c166d6bda6df2ed5eda8f11c80a7fef709aae2d4fd08b6f7f6890894d1849f02e7d2d28302dc9b81b501d7e4e4b5628af3bb6a000501bd01d8fbe903000901bd01d5ed8f03000501bd01c98368c5e122eccb1f85a914f4ad0e000701bd0195c102000501bd0139f71efb230bcb07001a01bd018e0100050fbc010bcf28f109861c93abba9ed910f280bcc5cf0c88a4f4b1dd07d6dda7948105d0d5beecc502c7c9e2b1ab01c4c5ee9dcd66f9f6d8d32ee5fbe2bd1c89fdbb8b09adff93d908b9ecb5f50897b9d89302e8cee7a702dd939db101d8afa4b162ace1ff61000501eb01e4a0d503000901eb01d7bbc302b5af8577f2a768e9ed22f8cf1f85a914fbc916000701eb0196cd02000601eb018b1efb230bcf06001901eb0114830200050caf011b2c041302020118130503090a010e0005140124181303010712150201200e011602021011000a0aca010bd128f309861c9897e6c88710f4f4d791d10c8aaee2e88307d886bef0df05d1d1c7db9b02c88294faf501c4e7d9b093678bd3b1cd2eee82ffa31c8ee8999509afcdb38708bba6d5eb0898ee828d02e98cf1f902ddcfabaf01d8d4c4af62bdd9a161000501bd01e9f38b03000901bd01d8a2dd03000501bd0186f968fbf322fed11f85a914ff970e000701bd01979302000601bd01951efb230bd106001a01bd01fd01010000000bd528f709861ca1f0bf9ae310fadd8ca9d50c8ec2bfd4cf07dad8eeaa9b05d3c9d9b8c702c8f2fa8e8901c5abafd59f67af8ce3c12efe91b8ef1c98bdd5a909b2e9f1e308be9b95d7089bd6d68102ea89879d02dec7c7ab01d99f84ab62dfc7e53e84b7ab20f597f76f000901c401d9f19103000501c401b09d699fff238ad51f85a91586b30e000701c401989f02000601c401a91efb230bd506001a01c401f1010100000107008113e102000bdb28fd09861cb0b5c496ed1183b9dc8ddb0c94e08af7c107ded4b5c0b505d6bdf484c902ca9c91eae701c690f18cf167e4a2eeaf2f96a78fa11ca6fdefc709b7d4cfed08c2c9f5b9089ff3d3ef02ebc3a79302dffbf1a501da8ee4a56392adcb6e000501c001868f9903000901c001dca6df02b5af8578ee9369d691239cdb1f85a915919d16000701c00199f102000501c0013ac71efb230bdb07001a01c001e001000501c001bf02000be7298909861ccdbfce8f811194f2fbd5e70ca19ba1bda507e6cbc3ece905dca6a99ccd02cceec1a4a301c7dbf3fc9568cecf848b2fc6d2bc851cc3fea48309c1aa8c8108cba7b4fd08a8adcfcb02eeb7e6ff02e2e4c59901dbeea49963f7f99764000501c001a7fddd03000901c001e191fb02b5af8579e9ff6ac2b523c0e71f85a915a6f116000701c0019d9502000601c001831efb230be706001a01c001be01000501c0019f02000bf3299509861ceac9d8879511a6ac9b9df30cadd6b8838907eec2d2999d05e28edeb4d102cfc0f0dddf01c9a6f6ebb969b8fb99e72ff6fde8e91ce0fed8bf09caffc89508d484f4c108b0e7cba702f1aca6eb02e5cd998d01ddcde48d64ddc4e364000501ba01c9eca103000901ba01e5fd9702b5af857ae5eb6baed923e4f31f85a915bcc516000701ba01a0b902000601ba01bf1efb230bf306001a01ba019e01020000138b02000bfb299d09861cfdfb89accd11b1fd85cdfb07f3e7b18c9505e5ff81efa902d1a2bb848701caaea3b5d169ffedfdcf30979adc811cf4a9d0e709d1b8c5cd08d9edf49908b6b8f38f02f3a4d1b302e7bdd18501dee2e48565a1a1eb3e84b7ab21e0b5f96c000901ba01e999ff02b5af857bb8b36bf6f123fcfb1f85a915cafd16000701ba01a2d102000501ba013be71efb220bfb07001901ba01138a0102000012ed02000c8729a909861d9b8593a4e111c3b6a5968707fbdebfb8c905ebe7b787ad02d3f4eabdc301cbf9a6a4f56aea9a93ab30c7c688e51d91aa85a309db8e81e108e2cbb3dd08bef2eeeb02f699919f02eaa6a4f901e0c2a3f96686edb765000501cf0182a4bd03000901cf01ee859b03000501cf01b49f6ce39524a1871f85a915e0d10e000701cf01a5f502000601cf01a31efb220c8706001a01cf01ec01020000711f0c0c0b0d040f0104301201060e14000a038e010c8d29af09861da9ca98a0eb11cc92f4fa8d07ffda86cee305eedbd1d3af02d59e829aa101ccdee7dcc76b9fb09e9930dfdbdf971d9fea9fc109dff8dfeb08e6fa93bf08c38fecd902f7d3b19502ebdacef301e1b283f366b9d39d5b000501d001939bdf03000901d001f0bae902b5af857cf2956d99a724b38d1f85a915ebbb16000701d001a7c702000601d001c11efb220c8d06001a01d001dd010100001702051602380f011608121008010e14000701bf0112d502000c9129b309861db3a2f0f3c711d1fbaa92910882acb6889f05f0d3e3b0db02d68ee7adb501cda2be81d36bc2e9d08d30efea98e31da9bfdbd509e3959ec708e9eed3ab08c5f8c0cd02f8cfc6b902ecd2eaef01e1fcc3ef66dbc1e13e84b7ab229ec0cb10f5c9a308eeacbd04f2899d02b5af857d9bb96dbdb324bf911f85a915f2d70cf0db069ad503a8d301d8dd71c33cd51efb220c910aa909ff0983038101e701a5694d372321150f0b070503011312d4010201b800350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block61 (.nil))
      22 2118 0x16bb020004000601e4011abe8c9c82f10ff287aab4f70bacf2f9dcd5079cc993a3d905a682b8e6fd03e4a6a8c9c702b498b18bf302a2ca98ac9130000601b40101848ab9ce9f06000501ae013dd1d6cf9705001901a90107a2c2be8505000a01a40102b69694d7050043019f01290af703001a03a601ba010b9f024fbaa4d488d30af72899098601b8f583edc560ee888edb2c83bdefb51ab5a58fd308e78caff107f9e9b9ad07d9bba29b02d3a3938f02c8beb68901cbc8a58944000605a101edb7831eebf68d12c0e0bb09b1a9e304b3fecb02c7d19b70e68f6d9b8920eff71f85a913dce10cf0db06c9cb02fec501e5c371c336d31efb1d0af73b00190287010b9d0104000003010301010c230216561b0801182501080312000000010113140801030c6617010644022a000808c701010700810000000b8128a309861ad6a9f9d1d71080ccafb1810bb7a4a1ec9307a39789f3af05aaeee590ab03e7e1b5f9b102b6b2adfbe502a4d486e2b701ba9e9bcaa3018583a5fe9961c6d7cbbd3e8a8998e12cabe1ffb31acdbae68508ef93ccd708818cd8fb07e0c0f3fd02d5d9c8a902caeafbff01cd82c4ff7b000601d00195b2b31f88929b1285eaeb0b000501d001b882cd02b5af8571cda9678fd7218e811f85a913eee70983e9069ad50381a31f000601d001851efb270b8106001901d0011691010b8f0202000015db02000b8f28b109861af8a0aff3991094f9e9c58f0bc5e9a6e89d07acb7affcc105b1d3a3978503eccde2a2df02b9bd8ffeeb02a7c8a1aeb901bc8b89cc8d62c2e0ba932ce494c8fd1aefa5f8cb08fab7a899088ba4b8b507eaaf99d302d98c92e702ce8fddf101cf87a4f176000501ca0142e9c5fd1fafd395129ce4c50c000501ca01bdd58302b5af8572dde7678fd721b88f1f85a9148889098fa7069ad503858d1f000601ca01cb1efb250b8f06001a01ca01da0100050c8d010b9328b509861b81f988c5f5109ae29edd930bc9fd83d4e907af89dfb5fd05b3cbb4f4b103edff819ca302baadf591ff02a8b2cdc49501bccedff19962e699ec872cf4a382c91af8fbb4df08fdd3e6f5088e98f8a107ed97edc702da88a88b02cf87f9ed01cfd1e4ed69000601ca0181cbc91fbaf88112a3abf10b000501ca01bfa3b703000501ca01878b678fd721c4931f85a9148fa50992cb11000501ca019901000601ca01df1efb250b9306001a01ca01cb01010000000b9528b709861b86e5b4efa3109dd6b9a9950bcc86f28b8f07b0b2f792db05b4c7bde38703eed7d0d98502bae6a7dbc902a8e7e3cf8301bcf0cb83df62f7f6c5812cfcaa9faf1afde692e908ffa286a3088fd3989707eecc97c102dac6b2dd02cfc487eb01cff784eb0184f79b93438dceaf1fc0cab712a6cfc70180000501e001c08ad103000501e0019bdd678fd721ca951f85a91492f309949d069ad50386df17000601e001e91efb250b9506001a01e001c30101000012010518781106010a2b02120c12000701f40115b502000b9928bb09861b90be8dc1ff10a3beeec1990bd09acef7db07b385a6cc9705b6bfcfc0b303f088efd2c902bbd78ceedd02a9d28fe4df01bdb4a1a8eb639baff6f52d8cb8d8fb1b87bbcefd0982bec4ff0892c7d88307f1b4ebb502dbc2c88102d0bca3e701d0c1c4e75ee3cde971000501ed01cbefa303000901ed01c1d98502b5af8573c581678fd721d6991f85a9149a8f0997c1069ad50387eb1f000501ed0137fd1efb250b9907001a01ed01b4010200001a03170213301903011510010a12000512010f0c06121f0e23010f08010a26010e0f000b01dd019f28c109861b9f8392be8910ac9bbea59f0bd6b89a9acd07b780ede2b105b9b3ea8cb503f292de88ef02bd80a4cbbb01be99e2e0bd63d0c681e32da4ceafad1b95fbe99b0987a9a3890896f6b7e507f5d1e9a302dcfce7f702d1f0cde101d1b1a4e15f96b3cf66000501dd01dce6c503000901dd01c48ed303000501dd0182f7678fd721e89f1f85a914a4f9099cb7069ad50389bd17000601dd019b1efb240b9f06001a01dd019f010100000604130b122b0201010116260206040115000c01f101a728c909861bb2b4c3e3c110b7eca8d5a70bdedfd3f3e507bca5ccd5a905bda48dc78d03f4f59bfbf702bee1eef1e301bfa18faad56497b8e5cb2dc4eba2c51ba9a6e1c3098de2a0c1089cdfb7bd07fba3918b02def592bf02d3e185d901d2c6a4d95fda90d766000501f101f3b09d03000901f101c7abbb03000501f101d5bf678fd72280a71f85a914b3b109a2ff069ad5038bd517000601f101c31efb240ba706001901f1011583010100000e070318440201141d0d010503010115000501f101010828030401011b14010e0a2c0102021011000a03a8010bab28cd09861bbc8d9cb69d10bdd4ddedab0be2f3b0e0b107bef7fc8ee505bf9c9fa4b903f6a6baf5bb02bfd2d484f701bfe4e5cfe164baf297bf2dd4f9dc911bb2fc9dd70990fedf9d089fd3f7a907fe8be4ff02dff1a7e302d4d9a1d501d390e4d55ffbff9b3e84b7ab1ffed5896f000901de01c8f9ef02b5af8574fee3678fd7228cab1f85a914bacd09a6a3069ad5038ce11f000601de01d71efb240bab06001a01de01f50101000004190611012706030c0b1902110104011016000701cb0114ef02000bad28cf09861bc0f9c8dfcb10c0c8f8b9ad0be4fd9f96d707c0a193ebc305c098a8938f03f6ff8ab29d02c08b86cec101c086d0e2a764cccef0b92ddd80f8f71bb7e6fbe10992ccfecb08a18e979f07ffc08ef902e0afb2b502d595afd301d3b684d3608cf6bd3e84b7ab2084a7bf10f5c9a308eeacbd04c9e18902b5af857593b5678fd72292ad1f85a914be9b09a7f5069ad5038da701d8dd71c338e11efb240bad0aa909ff0983038101e701a5694d372321150f0b070503011314ee010201c400250101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 155 0x10830200050601fb0100050601f30100050601eb0100050601d30100051e01cb021311081814041305180f090c0104040410050200000fc71900052301c502040102010201011d3e22142c3331141b010112050fc3020300000fb51e00050601a901000506019b010005060193020100000f810700050601f30100050601eb0100050601e70100050601e5020100000ee102010900450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block63 (.nil))
      35 242 0x11ef0200050601e10100051a01dd0206330406621c0404182507050c0f00052401d70100050601cb0100051e01c7020e030303193e0a0c0705180409040701101300052201bb0201000011a902270204030e0a1818160101181401030d04010304140502000011850201010104070d18018d03181602020a0c01100511833900053b01fb0100051801f3020e38031c030116280b010a0502000010f11300050601c90100053401c302030606131d782c1c030b0a010c0510c11200051701c102180405012320020215041c150c0510bf0203000010b118000506019f01000506019d02010000108f02010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block64 (.nil))
      36 215 0x1499020005060193010005060187020100001481021b063615031804140804010803010e0502000013f51d00050601e30100050601c30100050601a302010000138d0700050601ef0100053201e102041711215d1b112216010a0512df1000051701d7021b3404013a0e0f09021501010c0512d51200051d01c90100053801b7020b1910011609150f261102040c0512b51200051b01af020b0b02042a2308063a04040202010201100512ab02030000129d0201000012930201000011f702120d34311810080c0b020a0511f502033900450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block65 (.nil))
      34 339 0x19a90200055301ef0211040212060141061702111301010403020214000501cf0117d102100702011203020118181104020116021106010e03010601180517cf02061701121d121f071102090208040e0504000017b302010000178f022f0718110203021708110c07020102011005178d0208050201020e0701021a761204022a1c0201120504000016bf020100001695021106011811040101011817012904030c0108030114018600054501df0100050601cf0100050601c70201000015b9021a0901180f0706250233020d08040e0515b50203000015a30206010a041e0411071106011825070201010112050200001587022e0215120a11041d0c03010303010e0515854d00053701f902030718141c1807011015030c01090102100502000014f30218021815020118090804020f070119010c010b01140514ef0203000014df0201000014b702014000410101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1321,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 155 0x10830200050601fb0100050601f30100050601eb0100050601d30100052001cb020f010b151b011807010e01191809020c010112050200000fc71b00052101c502080f040d23190a0b010101180c0c110810050fc3020300000fb51c00050601a901000506019b010005060193020100000f810700050601f30100050601ed0100050601e70100050601e5020100000ee102010900450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1321,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block67 (.nil))
      35 283 0x11ef0200054a01e30215010216020d34060113010418110701100511e10203000011df0213020414043b06070f2b060106020e0511dd02181d020c046019061603180603100e0504000011d74500050601cb0100051e01c702170230180a09020102180b0a030207101200061e01bb0201000011a9020a080622041b02021b160202070708011005020000118502033420010405010f091b0e090c0511833000054001fb0100051d01f502070104010111019f0c0301041322100e0502000010f11800050601c90100053801c302383a0d01160213040a0a01050c0510c11200051b01c1021902041801182e010104250301160204100510bf0203000010b11c000506019f01000506019d02010000108f02010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1321,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block68 (.nil))
      36 256 0x149902000506019301000506018702010000148102190712060b0c012919061708020304070101120502000013f52100052101e50214080418071115031817011816010101100513e30203000013c31c00050601a302010000138d0700050601ef0100053a01e1021302042a060d0406190b0d02020c01050102120512df1800051701d702061c3c011c1b03070b0201010c0512d51200052301c90100054001b7020c08090201160c0d1917191305020e010701120512b51800051d01af02040101090e02187019040318180901060801120512ab02030000129d0201000012930201000011f702010408180b033a4701010a0511f502033b00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block69 (.nil))
      34 322 0x19a90200054701ef02050230021004600f0b18150108040e0112000501f60117d10213011d230e1811011e1304020c0517cf0209031a11372508020102070702040201100504000017b502010000178f0268020806110717012906010a080501180a0806011405178d020e0a04181206301811050407020601050101120504000016bf020100001695024c13051502010a0a041a07010e7800074901df0100050601cf0100050601c90201000015b9020603010101011817010a0c025c190114170709090601160515b50203000015a3021603281d150303181109070d02010e0502000015870208062d032c030c0108041a170c0515854f00053501f90205010a22081411010618180207090502100502000014f3020e09031a0c0b0118040d0718140409010807120514ef0203000014df0201000014b902013e00410101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block70 (.cons rankEight1155Head1279component_07Block66 (.cons rankEight1155Head1279component_07Block62 (.nil))))
      17 1485 0x19a3020004000601ea01198fcfe0b1f90f89afed84af0ae28ff2b9fd12000c01d80103cbaffbbdff06000601d2010293cffda59906000601cc017da4ada89705000501c7013abbd0f0cf05001901c201050789010a01bd01050789010501b80101baf9bf9705004001b3012b01001b01b30119a2010cd3024baeefa195eb0aaf27d1098606ecfebd99a105838ff9d6e502a4aa94b38b01afb2f2d1ed5befff8cb329e1b9e2dd1987a2d4eb08ad8bc6f907c5b8bc9507a6dfbbf302c1e8948702b7cabed101c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd05d591b702c0fd956aff8767cbd15dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6df533eb1dfd210aaf019a00190280010cd101040000050301060f0318131a021801250109021000000019071003141c18300609050326000d03c2010601d90119e281d1f1870fbae7b190d10b85b7c7d5830783bad0c1df18000601c10103d792c2c78106000601bb01029ad7f4dde706000601b5010180bf9de4e906000501af013bfbb084b105006501aa01270ad103001a03dd01e9010bfb024da684f5d3950ad127f309860593cd90b09b02abe8f095f501b3f2908d935e9da6f4cd2aeab4cca319d9b9949508c8bddc8707de96daeb07bed9858d02ca87c8f902bfc8acaf01c684c5af5a8288a14281c1e51e80d88b1280b4ed0990d98504a4d5dd02b5af856dddf9678fd71ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951dfd1f0ad10190001a03dd01f40103000022140402120448260901090f2d040e000000110f0301170116170317010e062802060401122a00071601390f1701100712020518260901010e0f000c09cd010601f20119f0c6d6ed910fc3c480f4d70b8bd592f7f50787b697d7f918000601da0103d99cb0fda706000601d401029bf7b6feb106000601ce01018187dee7ff06000501c8013c9d9b96f705001901c30107a2c2be8505000a01be0102b69694d705000501b90101c0cae6ff01ba8da681018e89f68b0f003d01aa012c0ad703001a038201cb010be7024dd1d484c7b30ad727f909860596c1aafc9d02ad9287f2d301b4d7d1c4e55ed2bcffbb2b82caa2d519e7f9aeb308cda8ba9107e2c5bacd07c2f682fb02cbc1e8ef02c0fcd6a901c6f4a5a95ab4ee8742a6e1e31e91cfad128ac99b0995ecc304a78bab02b5af856e9bef678fd7208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31dfd1f0ad70190001a038301e50103000017af020009000601da0119ff8bdbe99b0fcca0d0d8dd0b91f2de9ae7078bb1deee9318000601c20103dba69fb3cd06000601bc01029d96f99efb06000601b6010181d09feb9506000501b0013cbf86a9bd05006601ab01270add03001a03b001ae010bdb024dfda393bbd10add27ff09860599b5c5c89f02aebb9fcfb101b5bd92fcb75f87d38aa92b9adff98719f6b9c8d108d293989b07e6f49aaf07c79380e902ccfc88e502c2b180a301c7e485a3500006028501cc81e11ea2c6cf1294ddc9099b808104a9c0f902c1c5e96ed9e56b97a320a1dd1f85a913adeb0cf0db06b9f902f7b701e1a171c335d11dfd1f0add3b001a03aa01d7010400002b01130915032d0102160214040d050402011200000004131c14011201041d1404010c2800070385010107008100000007000601da011a92bd8d8ed30fd7f1bb88e50b9a9a97f3ff0790d6bde18b059da5e982f703de88dda6d524000601b601029eebd1cab306000601b0010182b0f6c4dd06000501aa013cec9597c505006601a5012701001b01a5011789010bc9024eb7b7a7abf90ae52887098602b09ce9f5d901b6c4bfc6cf5fcec5ee912bbafcec9f1a89e4c0f908d8cc95d307ecdd9a8707cce4a8d102cef4b3ad02c4a1b89b01c8f9859b0184f79b9342fdd7891eb990a712a2a3b109a1efa904acdde102c3b5d16facad6be79b20b9e51f85a913bca30cf0db06bee102f9cf01e2c971c335f91efb1e0ae50aa909ff0983038101e701a5694d372321150f0b07050301130bc4010301a900190101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1862 0x1a06121701181302020b0e18050a040401011213000705de010fc902000dfb2b9b0986099b9a9ee1fb06e0e085bfa7038988dfcba901ebebd2f9ff7bc4c9f6e13893c4c1cf21d8c2dac90b9dc0f3c30a9291f0b709eae2ed8f03b0dba5bd03a3cbcf854a000601af0181d08503001901af018feebd66fbd929fefb09000701af01b9f302001101af01fb01001a01af01c8010200000fc702000dfd2b9d0986099cc395d9fd06e1dbf6a8b10389c1879dff01ec8db7c5997bd6a39887389bca96c921ddacc0df0b9f8eeaf50a93cbeca109ec97978903b199a48b03a487dd8301b9e99dcf7692c4833df8b4c55c000501ac01f2a5cd03000e01ac01838b66fbd92a84fd08000701ac01bbc502001001ac010dfd02001a01ac01c601000605d501892ba9098609a4b8dfaa8906e7c39b9eed038c92f58e8301edd89388b57cc0badfeb38cbec94a521faa7a5e30ba8e2b7a10a9ca7d39d09f4d192e503b48d9bdf03a6f0b0f701baf3b0bb76f7fbf73ea6bae91c93e9ab10feed915a000d01ac0190fedf66fbd92aa98909000701ac01c5b102001101ac018901001a01ac01b701000609ac01932bb3098609ab85b2829306ecaecfac9f038eacbbabb101ef818a80b77d98f986a938f488bd872292b8a4d10bb0e88c9b0aa3c9beaf09fbd6e4c703b6c394e503a99cf6ed01bbf89b9977ccbfed3ed2deb352000501d4018af6eb03000d01d40191e5e566fbd92ac79309000701d401cdcb02000f01d401200e9303001a01d401ab01010000122012121b03042b01030e060112000512011204180c3b01021818040c0503010e0f00070abe01010700810000000e9f2bbf098606f295f4a2db0390fea99bb501f0cbe5c3d37e8390ce8d39a4aabae322afb389d50bbabbd8c70aaca5a5ab0a8490e0a303b9b78cb903ac85cae101bd97cebd78b1f7e13f87efbf54000501a90199b5d703000d01a90192e1b966fbd92aeb9f09000701a901d7b702001101a9019f01001a01a9019d010100000f9502000ea72bc7098606f685b7c7830392dfc7e68d01f1d2f7f0bb7ec9f5d3a539c4c18ecb22c2daa2ad0bc0f3b68f0ab28d94d30a89e2888b03bbaf86f103adf682d901be81f0d578f5c7d93faba5c756000501a601a38a9f03000d01a60193b3f166fbd92b83a709000501a601b10bddff0699bb07000501a601b301000801a601a701001a01a6019401000603e801b72bd7098606fde4be8fd30396a284fbbd01f3e19cca8b7fd7bfddd53a84eeb69b22e9a8d3dd0bcde2f19f0abddcf3a30a9584d7db03bf9efbe103b1d6f2c901bfd6b58579fce7c93dfa90af4c000501a401b6b3af03000d01a40194d8e166fbd92bb3b71effa712ccf30beb8f0699d102e8d501d8b91b000601a4011f0eb703001901a4010f83010100000ef502000ec52be509860399ac9abe9701f5cddcd8c10180d3b0c6df3abd9688f1238b8d9ef70bd984b4fd0ac7f2d6890a9ef2fdb103c2d0f28303b4fbd4bb01c190b0ef7af393bb3eb69ead520005019e01c7a7ad03000d019e0195e98366fbd92bddc51effa712def90bf6cd069fd3150005019e018b010006019e011e0ec503001a019e01f4010200000eef02000ecb2beb098601f6b38aba8f018188bcaad13ad5a787df2399cad1b90bddee9b930acca0c9c70aa38ffb9f03c48aeded03b6affeb501c1e08ac17ba5efb53ecfffe34b0005019b01cec6e303000e019b01a6ed66fbd92befcb1effa712e6d70bfbc306a29d02e8d501dae51a0008019b01cb01001a019b01ee01020000000ecf2bef098601f6f6d3d0c30181abeeed9d3ae5b2b1d323a39e9de50be18a89f70acf94c19b0aa5f8cf9303c586eb8903b7a89ab101c2959bcd7bc7d7b13ee19687480005019b01d3b18703000e019b01d08966fbd92bfbcf1effa712ebeb0bfee706a3f9140005019b01a1010008019b01cf01001a019b01e9010006019b01d12bf1098601f798b89bdd0181bdc88ec33aedb886cd23a88883fb0be2d881a90ad0cebd850aa7acf98d03c5c4e9d703b7e4a8af01c2afe4937bd8cbaf3ee9e199410005019501d5e69903000d01950196e4d766fbd92c81d11effa712eeb50c80b906a4e7150005019501bf0100060195011d0ed103001a019501e701000502dc010ed52bf509860181e0fad18f3afdc3b0c123b1dbd0a70be5f3f08d0ad3c2b4d90aaa95cd8103c6c0e6f303b8dcc4ab01c2e4f59f7bfab3ab3efaf7bd3c000501c701dad0bd03000e01c7018df366fbd92c8dd51effa712f3c90c83dd06a6c302e8d501dbfb1a000601c7011c0ed503001a01c701e30101000006040404012a060f09171912190101020101120000001e0a03051810020103010106121302020118051201060d061834000a0196010ed72bf709863b85c985bb23b6c5b6bd0be7c1e7bf0ad4fcb0c30aabc9f6fb03c6fee5c103b998d2a901c2ffbde57c8ba7a93f83c2cf1c93e9ab11dd85cf08ecd0d30482eabd02b4f38b0197a2c166fbd92c93d71effa712f6930c85af06a7b102e8d501dc9971ad33c31ef51b0ed70aa709ff0983038101e701a5694d372321150f0b07050301130ee10101018c002f0101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block72 (.nil))
      25 1718 0x10c302000da32ac3098613a2bfe48fcd08e191adc1a306b695a1afef02f5db8f95e101e09d898d8775b9f2bdd935b1cba7d7208493cb810ad6dbeeab09d29ba7ff09ace4b797039bb3e2d5038ef6e7dd01f6ebeeb30184ddb9dd3df8b4c524a289b762000801e00105abf2a904000501e00188e3d577e2e927f6a31effa717fa950f000701dd01b68302000b06a601a301001a01dd01c2010200002103031a06130f040301010c24021205100000001702051503300a090401162607010203102a000b06a101ad2acd098613b18280b7e308e7de8099ad06bb80d5bda102f7f4d5b38f01e1c68085897692b0e49735d9e7d0b9209ca4c9ef0adee1c3a509d9bd939109b3ea88f9039de9dbdb0391a3add301f0e281e570eea4d354000501e201b2c9b303001101e20189cadb5a94fd2894ad188c9b0c000701e201b8cd02000b01e201ad01001a01e201b301010000150316150518060d02031818030d05041000000001040603161e1001800117011008170101102b000f0c8601b92ad9098613c2b7ef9b9708efd3c9e9b906c0e7fab3dd02fac6c3a39301e390dbc8a576fcc8abfb368a89ce9520b99faef30ae8b58fd109e298fa8d09bca484d503a0ddd3af03948c81c701f2bab49171d3dcc754000502e401d1bea703001201b201c6af5a94fd28b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201a101010000109f02000dbb2adb098613c5abc1d6b508f0fcc0e1bb06c1e3eb9ce702fafeeaf5e901e3b2c093bf778ea1cda136928fa38f20be8995890aea83878309e3d2f5f709bdd8aecf03a19bd1fd0394c88fc5550005038d0171e4d0c5040019038d018adafd5a94fd28bebb18a5bd0cf0db0699bb03bc9b15000b08f101bb01001a01b5019e01020000109102000dc52ae5098613d3edddfecb08f7c993b9c506c6cf9faa9902fd98b1939701e4dbb78bc177e6dff3df36baabcbf120d69a93f70af288dbfd09eaf4e18909c4de80b103a3d1cb830396f4d5bb01f492e6bd72b994bb3df8b4c522f0b39b66001101db018bc28366fbd928dcc509000701db018dcd02001101db01c501001a01db019001020000030301020103010101ac0e170718130515000507bb0111093d1b0306060827140a0b000a08fa010dcd2aed098613dfbca7ebc308fcecef99cd06cabee2cec102fef9cfddef01e5e2c9b8a978adc4f8f736dac29fd920e9c1accf0af8c0b9c509f0dcd0b109caafa89903a5c9c5bb0398e58db34c000501b50172fce4b304001a01b50194bb66fbd928f4cd08000701b501949502001101b501cd01001901b5011085010100000ffd02000dd32af3098613e8979f9d9d0980e7d481d306cdb2b589df0380a2c6d5f101e6c7f799f778e2d0dce936f2d39ec720f7fedf910afdaa9fdb09f58ac3ef09cecca68703a783c1a5039a99b7ad56000601b501afc0ad03001901b5018cd2a566fbd92986d309000701b501998b02001101b501d301001a01b501fc010200000ff502000dd92af9098613f0f296cef70984e2b8e9d906d0a687c4fd0381cbbdcdf301e7ada4fbc57997dcc0db378ae49db52186bc91d30b829485f109f9b8b7ad09d2e9a3f503a8bdbd8f039bcde1a755000501cb0173e29ca704001a01cb01908f66fbd92998d908000701cb019e8102001101cb01d901001a01cb01f401020000110204261c5c17071811070501130e140007038f010fed02000ddf2aff098613f9cd8e80d10988dd9dd1df06d399da809b0382f4b4c5f501e892d2dd9379cce8a4cd37a2f59ca32194f9c4950b86fdec8709fde6aaeb09d786a1e303a9f7b8f9039d828ba150000501ac017494f8a104001901ac018dcdf966fbd929aadf09000701ac01a2f702000f01ac01210ddf03001a01ac01ec01020000000df12b9109860994cdcc89f106dbf4d1b1f50386ef99adfb01eac2dc81fd7aec8bd0a337eba898ed21c0b1dbdb0b95bb9ec90a8af085a509e3dd9bad03aea5acb703a19f898f4c000601e001ad8c8f03001a01e00187b766fbd929e0f108000701e001b1d902001101e001f101001a01e001d501010000082a110106110601040f1d1b0e0601011000000004040203031d11040c0a6113010419120619122c000701b701010700810000000df72b9709860998c8b0f1f706dee8a3ed9303889890a5fd01eba889e3cb7ba197b4953883b997db21ceef8e9d0b9aa584df0a8f9df8e309e7fa999b03afdfa8a103a2d3b38901b9e99dcf75dfe8893df8b4c51c93e9ab10f2a5cd08ecd0d30482eabd02b4f38b018fc5a166fbd929f2f71effa712ccb10bb6cf0699bb02e8d501d8b371ad33c31ef5200df70aa709ff0983038101e701a5694d372321150f0b07050301130fcd010101b000290101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block73 (.nil))
      31 2615 0x129702000caf29cf09861df694d8e6d711fa8cb5a4810894cbbb90af05fe8491e1ab02dc9993dae501d0f5bf83a36db7b9b2bd31df82e8b31dec9ba58509f9b3e1d708fdf999fb08db89b5f302ffa8b3a902f3d8bcd101e5fed1ff68c599d13df8b4c522ecb39b67000801e80104fd99cd02b4f38b7fb8a96fcc8d2599af1effa716a8e917000701e901b0ed02000501e9013deb1ef5220caf07001901e90112960102000007131006100a18170b0e18020a070301010112000000010306030312120630300e0301030202102d000a1689010cbd29dd09861e9884c5c4b5128eb5f6c2d3089de9fbd8bd0684e7a7c0f102dfa3a99dbf01d2e1ff91d96eb3aa9bc73297aabb891e8dfff09f0a84d5a5b509888efce108e4f7dbc90382daa9cb02f6fd9ec301e882ffad57000a01b90193ecc103000901b90182eaf703000601b901c8cb70cab725c3bd1effa716c28b0e0008139601d701000601b901b11ef5220cbd06001a01b901f9010006068601c129e109861ea1dbaddf9912949d9bb98f08a0bbe9c8c10686df89938502e093f8c2eb01d3a5c8a88d6ed6dcde9332a7b5e4fd1e97d3bccb0a87f19499098b82f4b508e7e0afbd0383d6a6e702f7f5babf01e8cdb0f156000a01bc019f8f9503000901bc0184b98303000501bc0180f1e770eec325cfc11effa716c9a70f0008139001e301000601bc01c51ef5220cc106001a01bc01f10101000011e502000cc729e709861eb09dca87af129cf892eae908a4b6ceb0c70689d2dbcea302e1bcefbaed01d48af689db6f8be8c28532bfc6e3eb1ea690ef8d0a8cdafaaf098fb0e7f308ebfdadab038590a2d102f9a9e4b901e9bcfb9760000a01d401b0839303000901d40186ee9503000601d401afd171a4d525e1c71effa716d4910e000801d401b501000601d401e31ef5220cc706001a01d401e40102000011010304010414110613021b012e02191016000711c10111e102000cc929e909861eb588fe94e1129febe5a68708a5dfc5a8c9068aceccb7ad02e1f5978dc301d4acdad4f56f9dc1e3ab32c7ccb8e51eaafad5a30a8ea8f1e10990eae3dd08edb1d7a50385cea19f02f9e5f2b701e9e293f95b000a01bd01b5d4bd03000901bd0187d59b03000601bd01c49f71b6db25e7c91effa716d7df0e000701bd01b7fb02000501bd013eed1ef5220cc907001a01bd01e001000a05f301cd29ed09861ebedfe6afc512a5d38a9cc308a8b1b398cd068cc6ae89c102e2e5e6b2ef01d4f0a3eba96fc0f4a5f732d7d7e2d91eb4cea1cf0a91c4e0c50993dedbb108f09aab990386ca9ebb02fade8eb301eaacc5bd56000a01b901c0f79103000901b90189a3a703000501b90181edbb71dae725f3cd1effa716defb0f000701b901b98702000601b901811ef5220ccd06001a01b901d901000605f301d329f309861ecda282d7db12aeae81ce9d08acac9880d3068fba80c4df02e48eddaaf101d5d5d1ccf76ff68089e932efe8e1c71ec38bd4910a96aec6db09988cceef08f4b7a9870388849aa502fc92b8ad01eb9c8fe356000a01bd01d1eb8f03000901bd018bd8b903000601bd01aba57290f92685d31effa716e9e50e000701bd01bad902000601bd019f1ef5220cd306001a01bd01cd010103000802fd01d529f509861ed28db6e58d12b1a1d489bb08add58ef8d50690b5f1ade902e4c784fdc701d5f7b698917087d9ab8f32f7eeb6c11ec7f5baa70a97fcbe8d0999c6cad908f5ebd3810388c298f302fccec6ab01ebc1a8c556000a01c001d7bcb903000901c0018cbfbf03000601c001bff372a2ff268bd51effa716edb30e000701c001bb9f02000601c001a91ef5220cd506001a01c001c9010103000601c00111bf02000cdb29fb09861ee0cfd38da312b9fccbbb9508b1cff3e0db0693a9c3e98702e5effbf5c901d6dce3f9df70bce58f81338fffb5af1ed6b2ece90a9ce6a4a3099df4be9708fa88d0ef0389fc94dd02fe82f0a501ecb0f2eb5b000a02f601e8b0b703000901bd018ef4d103000501bd0182fddd72d991269ddb1effa716f89d0f000701bd01bcf102000501bd013fc71ef5220cdb07001a01bd01be0102000001070081000ce52a8509861ef8e8d7d09d12c8bee7e3ab08b89cc6b8e5069894f7f6b902e889c292f701d885daf1e17195a3b5bf33b89bde911eeec3ebd70aa4ebf99d09a596a9a909818ea2d1038cb28de30380afb69b01edeaeed561000a079d0184c702000a079d0192f7ef03000501b90183e4e373b3af26bbe51effa7178aa30f000701b901a68502000b01b901e501001a01b901ab01000601b901f92a9909861fa99ae0d69112e5c3a0b3d708c5b5ebe8f906a1ebe0919d02ecbccecdd301dad7c8e1e572c6a082bb3488d4afd51f9ee5e9b30ab4f7a39109b3d9ffcd098f99c69503919dffef038588c28701f0dee6a956000a01b901afa8f503000901b9019afeab03000601b901b2ef74e7eb26f7f91effa717aeaf0e000701b901ab9902000b01b901f901001901b90111870200050797010cff2a9f09861fb7dcfcfea712ee9e97e5b108c9b0d0d0ff06a4dfb2ccbb02ede5c5c5d501dbbcf6c3b372fbabe6ad34a0e5aec31fada39bf50ab9e189a709b887f38b0993b6c4830392d7fbd90386bcec8101f1ceb0cf57000a01bc01bfdba303000901bc019db3bd03000501bc0185f0d9759dfd2789ff1effa717b9990f000701bc01acdf02000a01bc010cff02001a01bc01fd01000502f501f702000d832aa309861fc1b3e5998b12f485bcdbed08cc82bec18306a6d7949ecf02eed694eb8101dc80bfd9e7739edea8f934b0f0d8b71fb6f6e8a10abcfcf88b09bafbeadf09969f97f70393d3f8f50387b587fd01f298e2935a000a01b901cad29703000a01b90181c902000601b90199f575c2892796831effa717c0b50e000701b901ade302000b01b9018301001a01b901f601000602ef01852aa509861fc69f99a6bd12f6f98f978b08cdabb5b98506a7d38587d902ef8ebcbdd701dca2a4a58173b0b7ca9f34b8f6adb11fbbe0ceb70abecaefbd09bcb5e6c90997d3c1f1039491f7c30387f195fb01f2bdfaf556000901b60123d08dd104000901b6019fe8cf03000501b60186aec375d48f279c851effa717c4830f000701b601aea502000901b601220d8503001a01b601f30101000010cd02000d9d2abd09861399e4ecddf308dd96c8d99d06b3a1cef4d102f4b2989ddf01dfb7dbabb97584e6d9e73599baa8e91ff5d698bf0ad1f2889509cdedb4c109a8c7b9a90399f9e6eb038dc2bde301f5fca48d5a000a01b30191d78903000901b301a9bd9703000601b301a5eb77acd727e49d1effa717efab0e000701b301b4bd02000b01b3019d01001a01b301cc01020000000da12ac10986139fcc91d4af08dfe8b6c9a106b599b0c6e502f5a2e7c38b01dffba4c1ed75a8999cb335a9c5d2dd1fffa9e4eb0ad58df6f909d0e1ac9509abb08d9d039af5e487038ebad9df01f6c6d5d10184ddb9dd3df8b4c5249ccdfd10f2a5cd08ecd0d305ab8ba302b4f38b0188cf8777d0e327f0a11effa717f6c70cf0db0699bb03b5c101d8b371ad33c31ef5210da10aa709ff0983038101e701a5694d372321150f0b070503011310c5010101b6003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block74 (.nil))
      32 2738 0x1070081149d02000bc928e909861bffaef7bbe110e682c7d7870bffdda0f58507d1a489a7c905ccd697f2ad02c5e1ade2c301c3bab587f566b0f190ab2ec4e1fbe51bf687caa309a7ad98e108b3eceedd08939cdaa502e6cefa9f02dbdef3b701d795e2f961e6feb769000501c001ccffbd03000a01c001929b02000501c0019d9f68b3db22e6c91effa714f0df0e000701c00194fb02000601c001ed1ef5230bc906001a01c0019c01000501c0019702000bcb28eb09861c849aabc99310e8f69a92a50c81e6dbe8bf07d2cd809fcb05cdd288dbb702c699d5b59901c3dc99d38f66c2cab1d12ecce7d0df1bfaf1b0b909a8fb909308b5a6eac70894d1849f02e78cf8ed02dc9b81b501d7bafbdb61f7f2b564000501c001d2d0e703000901c001d4f9a103000501c001b1ed68c5e122eccb1effa714f4ad0e000701c00195c102000501c00139f71ef5230bcb07001a01c0019601000501c0018b02000bcf28ef09861c8df193e3f710eeddbf88e10c85f9d1cfb307d59eee8fcf05cfc9eaadcb02c78aa4dac501c49fe2e9c366e5fcf49d2edcf2fad31c84c4fce509ac96fef708b89ae29b0897b9d89302e888f68902dd939db101d885ad9f6299dab164000501c001ddf3bb03000901c001d6c7ad03000501c001db8968e9ed22f8cf1effa714fbc90e000701c00196cd02000601c0018b1ef5230bcf06001a01c0018a01020000148502000bd128f109861c92dcc7f1a910f1d191c3ff0c88838cc2ed07d6c7e587d105d0c5db96d502c7c2ccad9b01c4c1c7b4dd66f7d695c32ee4f8cfcd1c89aee2fb09ade4f6a908b9d4de850898ee828d02e8c6f4d702ddcfabaf01d8aac68162aaceaf6a000501c001e3c4e503000901c001d7aeb302b4f38b77efd768fbf322fed11effa714ff9716000701c001979302000601c001951ef5230bd106001901c00114840102000013f902000bd528f509861c9cb3b08c8d10f7b8b6babb0c8c9682a9e107d999d2f7d505d2bdbce8e902c8b39bd2c701c58590cb91679b88d88f2ef583f9c11c9382afa709b180e58d08bcc8d5d9089bd6d68102e9c2f1f302dec7c7ab01d8f4f7c562ccb6ab6b000501bd01eee7b903000901bd01d8fcbf03000501bd0198f3699fff238ad51effa71586b30e000701bd01989f02000601bd01a91ef5230bd506001a01bd01f80100050dc4010bdb28fb09861caaf5ccb4a3118093adec950c92b2b3848f07dd94b7dfdb05d5b18fa48702c9dc92cac901c5eabeacdf67d094bc812f8d94f8af1ca1bfe1e909b5eacba308c0f6c997089ff3d3ef02eafceddd02dffbf1a501d9e4c1eb62ff92a53df8b4c520ffdbb769000901d901dbb1d102b4f38b78d6dd69d691239cdb1effa715919d16000701d90199f102000501d9013ac71ef5230bdb07001a01d901e7010100001904011d11011911060115032403060201011218000a0ee0010be7298709861cc7fa8584cf1191c99ccfc90c9eeb94b8eb07e58a81afe705db98b49ac302ccae80bacd01c7b599effb68baac83e52fbdb6f68b1cbebac6ed09bfbe97cf08c9d2b09308a8adcfcb02edf0e5b102e2e4c59901dbc3d6b763e4ca9961000501bd01a1c3b303000901bd01e09bf502b4f38b79d2b16ac2b523c0e71effa715a6f116000701bd019d9502000601bd01831ef5230be706001a01bd01c501000601bd01f3299309861ce4febdd4fb11a2ff8bb2fd0caba3f5edc707ecffcafff305e0ffd990ff02ceffeeaad101c8fff5b39769a4c3cbc92fedd8f3e71cdbb5abf109c991e3fb08d2ae978f08b0e7cba702f0e4dd8502e5cd998d01dda2eb8364ca828d60000501b701c3abaf03000901b701e5869902b4f38b7ace856baed923e4f31effa715bcc516000701b701a0b902000601b701bf1ef5230bf306001a01b701a50100050aa8010bfb299b09861cf8ac8e8ac311aecdd59ff507f2a3a6dffb05e4ef9cb5a702d0e18cf5a901ca8787dfff69eba8d0e1308defc7cf1ceedcc4c909cfc9c1c308d89686b708b6b8f38f02f2dcd7bd02e7bdd18501deb7ce8b658dd2855b000501ba01d9f0d703000901ba01e8a2b102b4f38b7ba0bd6bf6f123fcfb1effa715cafd16000701ba01a2d102000501ba013be71ef5220bfb07001901ba0113910101000012f302000c8729a709861d95b0c6daef11c083c483a907fa98f0b08705ead6c1abe302d3b2fae5ad01cbd1e3a39b6ad5c098c530be91c5ab1d8bd7a9cd09d99d8def08e0f1edb308bef2eeeb02f5d0cf9102eaa6a4f901e096e2d765f389f93df8b4c521fbd8d36d000901ba01ed8cd503000501ba019c916ce39524a1871effa715e0d10e000701ba01a5f502000601ba01a31ef5220c8706001a01ba01f201000501ba01e502000c8d29ad09861da3f2e3838511c8debbb58307fe93d5988d05edca93e78102d4dbf1ddaf01ccb79184e96b8acbfcb730d6a2c4991d9a94dc8f09de86f48508e59fe0f108c38fecd902f78acafb02ebdacef301e186acfd66a5e5f35e000501ba018cccd103000901ba01efc1e702b4f38b7cd9fb6d99a724b38d1effa715ebbb16000701ba01a7c702000601ba01c11ef5220c8d06001a01ba01e4010005038c01db02000c9129b109861dadc9cb9de911cec5e0abbf0880e5c3889105efc1f5b99502d5ccc182db01ccfada9b9d6badfebf8330e6adee8d1da3e8a8bb09e1a2e2e908e893d8c508c5f8c0cd02f886c89702ecd2eaef01e1d0dec166c7cdef5e000501d20197efa503000901d201f18ff303000501d20183976dbdb324bf911effa715f2d70e000701d201a8d302000601d201d51ef5220c9106001a01d201da010200002f19160101151a030d0405010c12000505eb0101070081000012cd02000c9729b709861dbc8be7c5ff11d7a0d7dd990884e0a7f09705f2b5c7f4b302d6f5b7fadd01cde087fceb6be38aa2f530febeecfb1db2a5dafd09e68cc8ff08ecc1cc8308ca95bebb02f9c0c48102ee8794e901e2c0a8e766faa9e965000501ba01a8e3a303000901ba01f3c58502b4f38b7dc1816df3c524d1971effa715fdc116000701ba01aaa502000501ba013cf31ef5220c9707001a01ba01cc0102000012bb02000c9f29bf09861dcfb9b7fbc711e2efa1ca91088a8483d09f05f6a58b98db02d8d6d6c5b501cee79aa9d36ca9efa88d319ed5c0e31dc5ccf3d509ecc4a6c708f2a9bbab08cfe6e6a302fbb8beb902eff7cce101e3d58bef67bdf9e164000501b701bfa8cb03000901b701f6e19d03000501b70193b96ebbdd24e99f1effa7168bf90e000701b701acbd02000601b7019b1ef5220c9f06001a01b701ba01020000000ca329c309861dd990a096ab11e8d6c6c0cd088cd5f1c0a305f89ceceaef02d9c7a5eae101cfaae3c0876ccda1ead931aee0ead71dcfa0c08109efe095ab08f59db2ff08d2cfba9702fcb4bbd502f0efe8dd01e49fbdb367dfe1dd61000501b701cacb9f03000901b701f8afa902b4f38b7ebcd56edfe924f5a31effa716939516000701b701adc902000601b701af1ef5220ca306001a01b701b101000501b7010cab29cb09861decbdf0cbf311f4a590adc50891f9cda0ab05fc8cb08f9702dba8c4b5b901d0b1f5ecef6d9486eff131cef7bebf1de2c7d8d909f697f2f308fb85a2a708d8a0e1ff02feacb68d02f2e0a0d501e5b4a0bb68a3b1d53df8b4c522e190c710f2a5cd08ecd0d304fbcbc102b4f38b7f8f8d6fa881258dab1effa716a1cd0cf0db0699bb03afe101d8b371ad3dd71ef5220cab0aa709ff0983038101e701a5694d372321150f0b0705030113129f010101b4003d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block75 (.nil))
      21 1818 0xb9328b309861afcdaf8d29b1097d09597dd0bc7ddeac7e707add2fdff9305b2c5b1dd9f03ed9fa3c2cd02b9f0ffaab102a7f995a7fb01bcaa9999b762d3878da92cebc986871af3df83d108fbf5819b088ccfdfaf07ed97edc702d9c59fe502cf87f9ed01cfa9c6a30184ddb9dd4381cbc91fb4ebcf12a3abf17b000501e801beb3f902b4f38b72f0e566fbd921c4931effa7148fa50992cb19000501e8019901000601e801df1ef5250b9306001a01e801d3010100002d03090f17011811040101011602111e15000c0cba0115cd02000b9528b509861b81c6acdfcd109ac3e7d2fb0bc9e7a5bba107aefbf4f79505b3c1a2c6a903edf7e1e98b02baa9a6fd8702a8aea18bed01bccbfde4d162e4e0aecf2cf3cedb811af8c8e9e708fdc2f8cd088e89db9907eecc97c102da839eb302cfc487eb01cfcedf855eafb6eb71000501ff01babcf903000901ff01bf9aff03000501ff0185b366fbd921ca951effa71492f309949d0699bb0386df17000601ff01e91ef5250b9506001a01ff01cc0102000014072a1b0613020201150201180d040205160005160126071b1305181403011601140513010110000508e2010c01e5010b9928b909861b8b9d94fab110a0ab8cc9b70bcdfa9ba29507b1cde2e79905b5b98498bd03efa8deb68702bb99f6a2b302a998b8d3d101bd8fc6fb85638892f19b2d83da84f51b829cb6930980dee7b10890fdd2ed07f1b4ebb502daff9bcf02d0bca3e701d09990c95ed19ee76d000501e101c5dfcd03000901e101c0e98b03000501e101aecf66fbd921d6991effa7149a8f0997c10699bb0387eb17000501e10137fd1ef5250b9907001a01e101bd0101000003010a1d08010e1f0201161901020a0d1016000f03d2019f28bf09861b99dfb1a2c710a98683fb910bd496cbfcc307b5c8c7cf9f05b8acd6d3db03f1b299a9c102bcc2ed9ab501bdf4f4dcd363bd9ed58d2d9beb83e31b90d9e8d50985c8cdc70895abc6ab07f5d1e9a302dcb997b902d1f0cde101d188daef5f83fae166000501ef01d6d3cb03000901ef01c39e9d02b4f38b73ecb966fbd921e89f1effa714a4f9099cb70699bb0389bd1f000601ef019b1ef5240b9f06001a01ef01a701000501ef0106021f3b0501020e1c060d07050e0000001a070117030f09180e18010912140a011022000b06e201a728c709861bad8d81d88f10b4d4cde8890bdcbcb7caab07baeca3afa705bc9c99f88303f49492c3b902bea48be58d01befc8789bb648483daa52dbc81d7cb1ba48181ad098c80ab8f089b93b5d307fba3918b02deb191f102d3e185d901d29dbdf75fc7cad966000501e301ed98f303000901e301c6bab503000501e301bef166fbd92280a71effa714b3b109a2ff0699bb038bd517000601e301c31ef5240ba706001901e301158b02000501e3010b02032a062f01041411070c08020e00090583010107008104000604ff01ab28cb09861bb6e3e9f2f310babbf2dec50be0cfadb19f07bdbe919fab05be93fbca9703f5c58f90b502bf94db8ab901bfbfd09fef64a7b69cf12dcc8d81bf1badd4cdd9098f9c99f3089e87ada707fe8be4ff02dfad8f8d02d4d9a1d501d2e7efbb5fe9b2d566000501c601f8bbc703000a01c60188c102000501c601e88d66fbd9228cab1effa714bacd09a6a30699bb038ce117000601c601d71ef5240bab06001a01c601fd0101000014f702000bad28cd09861bbbcf9e80a510bdafc599e30be2d8e8a4d907bee78897ad05bf8fecb3a103f69dcdb6f302bfcd82dd8f01bfe1b4eb8964b98fbe972dd492d6b91bb2beb3ef0990ea91a5089fc1a99107ffc08ef902dfeb8ddb02d595afd301d38d889d5ffaa6d33df8b4c51ffe8cf178000901da01c8efc702b4f38b74fcdb66fbd92292ad1effa714be9b09a7f50699bb038da71f000601da01e11ef5240bad06001a01da01f60102000015031a2b030210020102020130020a090316000901da0114e302000bb328d309861bca91baa8bb10c68abccbbd0be8f598ff8707c2e1ecffb305c283beeebf02c0f5f9d59101c0c6e2ccd764ee9ba2892deca3d5a71bc0fbe6b10995d3f7bb08a3ef9ccf0883dd8ce702e1a589c502d6c9d9cd01d3fcd2c360ad82cd65000501d9018f80ef03000901d901cba4d902b4f38b75bac566fbd922a4b31effa714c98509aceb0699bb038ef91f000501d90138ff1ef5230bb307001a01d901e20102000073052f01180f04050f0816030e02060101011218000a01c4010bbf28df09861be795f2f8e710d7c0abaef10bf5adfab3e307cad7b6cfbf05c7eae3e4fb02c3c7e7c59501c291be8ff365d8b2e9ed2e9cc5d3831bddf6cbb5099fa7c3e708accb83cb088c9788c302e499819902d9b2adc101d5dbe78f6192bac13df8b4c520b0e8eb10f2a5cd08ecd0d304d08efd02b4f38b76b69967d9bd22c8bf1effa714ded909b6d70699bb03929d01d8b371ad39bb1ef5230bbf0aa709ff0983038101e701a5694d372321150f0b070503011314bb010101ba00210101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 240 0xfff0200050601f70100051f01ef021a14250802020a1c0904031302010e050fed1400054801d70100054801d1020f04011309110401011108240a01010110050fcf0202322e0718060c020c050a020c2400055401cb02150418010b2509080601330608080e050fc9020300000fc91a00050601b90100050601af0100052f01a102301414045424042410060a010c050f9f0269080d1101130529040315031804090c10050400000f97020100000f853000050601f70100050601f10100050601eb0100050601e90100050601e5020100000ee3021803010132050f09180c1f12040202041005021b00430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block77 (.nil))
      35 279 0x11e70200052101e30218250a1d11070c1f0401040904010601100511e11600052501db0100050601d10100055301cd021a0a16021119180303181c080b020e0511cb1400051901c10267090105010117131e29031c0e0b0e0511bf1400051b01af02040302011811070e0a48240b01123601100511ad02030000118b0201000011812200050601f90100050601f50100050601cf0100050601c90100050601c50100055301b70212010402050f0401180414090806011304190d070401160502000010a502120f3201170116010130090803010301100510a3020c0302060118181309141701150304090b01120504000010a14e0005060193020100001087020f060430100714021b250b010c05021700430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block78 (.nil))
      36 172 0x149b02000506018f0201000014890700050601fd0100050601eb0100051d01c9020436110612020104181a0e090c0513c70203000013a90201000013951e00050601f70100050601e70100050601df0100051f01cf02011c130104131701111d020d010c0e0512cd0203000012bd1a00050601b50100050601a302010000129b0201000011fd020202040101010102035f5a072404083025040701140502000011f502012b00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1279component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block79 (.nil))
      36 418 0x19b502080801011712060f03010461311204021702120519b31900051901f902230f041d18014d010606030102010e0517f51400052101db0201000017bf0241050226081a170f081a060601040107100517b9020300001799021811010615010215020111071a0b01080201120502000016c9020e2010140e110d0f0102180c0a030e0516c702030000169f0218042501040c0d011104030d0b010e05169b6800051701e7020211040329062109091501010c0515e51200051f01d90201000015d1021108012a06180c0902121f0e04070e0515cf1a00053301c1021a180215030909060e0a1519040b0a02101300053701ab02110303190414171405121e0207080701100515a902030000158f0226030106181816020b0307030e09190d05030301140502000015810212071603021107181106011613091502100514ff4d00051f01fb0201000014e7021a0701181a2d0201130326010b010e0514e31a00051f01bf021a0404022901052a07090e0118020a0603020101140514bd0203000014a102040501110718290102010217021217081005149f02033700450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,true⟩,⟨1319,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block76 (.nil))
      22 2497 0x19d3020004000601d60118fc9eaf8cc10efddf82d4a70ad9e8b8e0e512000c01c40103c8cdbdcaf706000601be010291fba4f9e106000601b8017cc3d6cecf05006d01b301270aa903001a03a801d2010cf9024af4db8da5c30aa927c9098606e7d9dea6a904ff9fd69c8d02a2c8ca8ce301aeabc687d55ba98ca8cb29c19cefc518f3f7dcc308a6d2c9c107bfcfbcbd07a2c2be8502bfefe9bf02b69694d701bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b505d1ede102bf85bd6aacbf678fd75d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6df533cd1dfd210aa90199001a03a801e9010400000e0802130203162f1122080402020403010117000a0d8b0119af020004000601db01198ae0cbb4d70f86b9fa86810ae084e9bb9312000c01c90103cad6f8beb106000601c30102939ac8a5b706000601bd017d8c89cb9905000501b8013ab0a6cde105006801b3012801001b01b30119ae010cdb024ba0a1e29e850aaf27cf098606ebd4c38eaf058293a8d7ab02a3f1c184e501af90f3e9a35bde988cbd29d9adeeb31982b58f8508abbcafd707c3fdaffb07a6dfbbf302c1a9e5a902b7cabed101c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c305d591b702c0befb6aeaa967cbd15dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6df533eb1dfd210aaf019a00190290010cd7010400003e0504070f0102130401181502012e02020c0506141b000a09e1010601f70119dd82c198a90fb7e7f3f4ff0b83a5d2e5ed07828ca986d118000601df0103d6b79bcccf06000601d901029aa190c7c906000601d3010180a6aab7e706000501cd013befe0cd9f05001901c8010509e1010a01c3010509e1010501be0101bfdecde905000609e1018d9ed8930188fab7cb09003d01aa012d0ad103001a02fe01f3010bfb024d9787c3c8fb0ad127f109860592cda6d1d502abaee3829b01b3cfa1e7dd5e8b85c2c32ae28e92cd19d4bbd7fb08c6e99da907dcd6e98507bed9858d02c9c7cdd702bfc8acaf01c5de958159f0cfaf41f4dcab1dfaefe511fcf6a30990d98504a3ebb302b4f38b6dc8d766fbd91ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951dfd1f0ad10190001a02fe01f9010300000006000601d90119ebc4ddc0bf0fc0c2eba6d90b89c283c09b0786878deed718000601c10103d8c0d6c08906000601bb01029bc0b3f39f06000601b5010180eeddb4b106000501af013c91c598b905006501aa01270ad703001a039a01d5010bf3024dc2ce98c1bd0ad727f709860595c0f98cf302acd7d9fa9d01b4b4cfc9ab5ec091a6b52afa9f91bb19e2f98abd08cbd383bf07e184dcc307c2f682fb02cb81c9c102c0fcd6a901c6cddfa75aa3aba94299f58d1e8be3e3128788d50995ecc304a6a0c502b4f38b6e86c166fbd9208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31dfd1f0ad70190001a039b01ea010300000e0618041818090c033a0305020202011016000703ad0117b9020004000601da0119fa86f9e8d50fc99de2d8b30b8fdeb49ac9078a81f2d6dd18000601c20103daca91b3c306000601bc01029cdfd79ef506000601b6010181b790b0fb06000501b0013cb3a9e3d305006601ab01270add03001a03ea01b8010be7024dee94edb9ff0add27fd09860598b4cbc89102ae80d0f29f01b599fdaaf95ef59d8aa72b92b090a919f1b6bcff08d0bce9d507e5b2d08107c79380e902ccbbc5ab02c2b180a301c7bda9cd50000603f701bf8def1e9cd7e112919b87099b808104a8d5d702c1c5e96ec4ab6b97a320a1dd1effa713adeb0cf0db06b9f902f7b701e1a171ad35d11ef51f0add3b001a03f701dc010400000d02021e2b2f190c010105060c0000000f0c06011a1602130513052c03010c0305051228000a03e3010602ab011a8db4ca9e9d0fd4ecacc5ab0b98849fe8b1078fa5ceb6e5059ca48eecb903ddac8acdbb240006028701029eb486aebd060006028101018297d4acb306000501fb013ce0aff2cb05001901f6010506ef010a01f1010506ef010601ec01c2c7a1dd01b9e99dcf018fa8adcf018afc85e713000501d8015b99d79b58b7d59354bbbc8142f0d9c740ed8b9f3df8b4c52fe2e4c52ea9accd2c9f939f24003501b8013501001b01b801179301040501110a0501050e02040401011a0f0601010114054ea89ddedad70ae52885098602afe1efbcf701b6a18fd7e15fbc828fbf2bb2c6e4911a84ddd5d708d6f4c79d07eb9abfa907cce4a8d102ceb3bfe302c4a1b89b01c8d28cd55e0006058301f0d9c71eb39d89129ede9f09a1efa904abf1ef02c3b5d16f96e36be79b20b9e51effa713bca30cf0db06bee102f9cf01e2c971ad35f91ef51e0ae53b001a038c01c901030000060f03181601011c132d0417010113000b0697010601da011ab8fb9f96df0feefd92dab90baad9b1f7bb079b95fceef705a4ff869e9303e3c8bba7e902b3dcd4a4fd02a291f0b1bf30000601aa010183f0eda29106000501a4013dc5ddd499050066019f01270af703001a039601c3010ba7024faaf1ddc49d0af72897098601b8d198fccb60dba5bb952bfaf9e0db1ab095ed9d08e5b1f9df07f8a499e307d9bba29b02d2e1b3a102c8beb68901cba0ebc744000501f70143e0a3ed1ee5f98312bd95b509b1a9e304b391a502c7d19b70d0a16d9b8920eff71effa713dce10cf0db06c9cb02fec501e5c371ad36d31ef51d0af73c001a038b01a10103000004111001861702191c020301130c130007038c01169b020004000601e4011ad194a3d9d90ffdbfaf82cf0bb588d8b8dd07a1e2cfc78105a9eabaabc503e782f2e89f02b5f69ac2ab02a49baba4f901b9fa8ff4cd0184e9c29cb761b3e3e1d33dfe85a6ef460019019e0107a18e948b05000a01990102b5da86d90500430194012901001b019401169a010b8f024ff3bceb8d8b0b8128a109862ca39689bd1ac8a6ec8b08edb7ced907ffc684f507e0c0f3fd02d597aca702caeafbff01ccdae7b13a000601e20195b2b31f828fd51285eaeb0b000501e201b794c302b4f38b71b7a766fbd9218e811effa713eee70983e90699bb0381a31f000601e201851ef51b0b8106001901e2010b8d010400001905180501122d032e020f0404020e15000a01d1010b8f28af09861af38490b7b71091e8f0a1a10bc3caf4e0f307ab81908f8f05b0cdd08b8b03ebeea6f5d102b980b0858502a78efde09701bbe6d0838362afd4cadd2cdbbddc931aea8bb7a508f8d992b70889dbe7db07eaaf99d302d8c9a2c902ce8fddf101cedf94df0184ddb9dd42e9c5fd1fa9c8fb129ce4c508ecd0d304bce5ed02b4f38b72c7c966fbd921b88f1effa7148889098fa70699bb03858d01d8b371ad37cb1ef5250b8f0aa709ff0983038101e701a5694d372321150f0b070503011315e3010101c700230101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1319,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 254 0xfff0200050601f70100052301ef020602040117013c0c18470e07042e1a03150112050fed1800054e01d70100054e01d1026a0b02191818130203230b0101110202020212050fcf02191515120b1b0c0c0207060603010e2800055c01cb020d0d180c0b14011a0101290604010c0910050fc9020300000fc91c00050601bb0100050601af0100053501a102070b0218042c3413110505030c050f9f0203010118041301780b010b01041414010606020c010116050400000f97020100000f853600050601f70100050601f10100050601ed0100050601eb0100050601e5020100000ee3020407042c0710170119170a0309040e05021900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1319,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block82 (.nil))
      35 293 0x11e90200053801e5020b261e1b040c0b01150c030408010e0511e11400051901dd021408040c170b0e0815073a0707010e0511db1400052101d10100055201cd0241031c0414121e1817010b0902010101100511cb1600051801c102102c018d06010a2802080408010c0511bf1300051901af02130b010d0c18102a2501130203010e0511ad02030000118b0201000011812000050601f90100050601f70100050601cf0100050601c90100050601c50100054f01b7020101040301021517050a0c4a220e18210c04120502000010a5020605060112061818581e010118180a0a0104120510a302121d18011404061001141f07020a0301100504000010a14a0005060193020100001087020707300b6b1404023009010607020e05021900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1319,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block83 (.nil))
      36 187 0x149b02000506018f0201000014890700050601fd0100050601eb0100051d01c902190e28012024041a080603060c0513c70203000013a90201000013951e00050601f70100050601e70100050601df0100053401d1023d08031701130412040318170c070601100512cf02020b191812065e081016042107090e0512cd0205000012bd2f00050601b50100050601a302010000129b0201000011fd02040316021804120f04320e0609010e0502000011f502012500450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,2,true⟩,⟨1319,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1279component_07Block84 (.nil))
      36 468 0x19b502070418030711170158351b0e04050101100519b31700051901f9021b01030612110718150c060603010e0517f51400051f01db0201000017bf020c0c011f151803153c08010204010e0517b9020300001799020e0c021503171f121813030202070d03100502000016c9020716020a0d2e18010229010402010e0516c702030000169f020c02180b0c010412171b1206090d02011005169b6600051b01e7020b010e0c041202290601161c10040201100515e51600051f01d90201000015d1020404010119161406600609074a010e0515cf0203000015c3020211040330150102180b010902020e0515c1020606080301182a3a1105070706010101100504000015ad0232011b0a070403110227060101040102100515ab02040103011703181860111104022002080e01120515a902050000158f02240c01180f02071817010207020604020101120502000015830272041802041427091404181503010e0515810204190218250503031503100802110204100514ff0205000014fb0201000014e7020a0c1813072901060b2302090a020103100514e301e000051701bf021902041001380d3b020808070c0514bd0203000014a102150106231e06130630080d040c05149f02032b00450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1279component_07Block86 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankEight1155Head1279component_07Block71 (.cons rankEight1155Head1279component_07Block57 (.cons rankEight1155Head1279component_07Block44 (.cons (rankEight1155Head1279component_07Block32 hcut04) (.cons rankEight1155Head1279component_07Block31 (.cons rankEight1155Head1279component_07Block30 (.cons rankEight1155Head1279component_07Block81 (.cons rankEight1155Head1279component_07Block80 (.cons rankEight1155Head1279component_07Block85 (.nil)))))))))))))
      30 79 0x8080119d902000a450115df0201000015bf020d1603061210024e220806151a03080f100515bd0203000014fb2300050601d70100050601a701000506019902010000149302010900390101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1279component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1279,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1279component_07Block86 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1383 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1279,1,false)] 1299 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1279component_07_closed hcut01 hcut02 hcut03 hcut04)
