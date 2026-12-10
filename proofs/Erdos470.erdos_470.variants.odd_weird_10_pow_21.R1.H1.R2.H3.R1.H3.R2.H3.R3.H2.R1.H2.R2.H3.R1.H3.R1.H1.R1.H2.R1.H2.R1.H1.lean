import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
  private theorem fangEightIntervalAt1327component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1453,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2116 0xccd2ba3098614f4acf0a7b109c0c2f8eeff06fc8efae2bb0395c0fdcfd501f3a6fec9b37fb8ffa0ad39f6ffd4c322e0ffe5f50bcafff7a70a8ae3e39b099aecb1e903aea1a1890388f9bba3028293fa9f52000601b301cbbf87278ed4bb15b7bfdf0b9d898105cb9ead13000601b301868975d7c325f3cd2292ad16defb0e000701b301b98702000601b301812287210ccd06001a01b301bd0100050e96010cd32ba9098614fea79682ef09c58695d2e106ffb7dcd6a5039782879bcb01f49aeaddad7ff5d6b0f33a92ca969d22f1c68dab0bd0c284b90a8fcaadc5099f9dd6b703afee8f97038ab4c7bd02838eefc151000601b701f0f4d927a1a4a515c1da810ba2b59f05cdf2f313000601b701ca9775d7c32685d32292ad16e9e50e000701b701bad902000601b7019f2287210cd306001a01b701b50100050b9201b302000cd52bab09861581cff7f6d909c6c79f9ed70780c5a7fcf30397c2b58a9d01f4c1b9b9ab018089f3b6b53a9be381bb22f7889abd0bd2adb3bf0a91979bd309a0d8e2d103b0b2b3f1038af2f69b0283b7ebf755000501ae014efdb19f27a7bef315c58db70ba499a905cee4b514000501ae018fe0f175d7c3268bd52292ad16edb30f000701ae01bb9f02000601ae01a92287210cd506001a01ae01b2010006049401db2bb1098609cb8abc82b90783ee89f0dd039983bed69301f5b5a5cda50180c6cac6fb3ab7adc3952387cec1f30bd7efc0d10a95fde5fd09a58a879f03b1ffa1ff038cae82b50284b2e1994b000601b501a2e6f127ba8edd15cfa7d90ba9c5c705d1b8fb13000501b50190a4ff75d7c3269ddb2292ad16f89d0f000701b501bcf102000601b501c72287200cdb06001a01b501ab01010300060782010e9f02000ce52bbb098609d2cfebfe870789b282b1e3039bc5a3ffad01f6f6af999b0181abdbe2c53ae5a9dbab23a39983cd0be188abef0a9dfe8cc309acb1c4a103b4d4d9c1038ee5ec8b0285ffcfa750000501b1014fe195cf27d993e315e0a8e70bb2b9f905d5f0c514000501b1019196c175d7c326bbe52292ad178aa30f000701b101bfcf02000501b1013ff92287200ce507001a01b1019e010200000e8702000cf92bcf098609e1dacbf5a30794b9f3b3ef03a0c8eed1e101f9f8c2b1870182f5fe99d93bc1a28bd723daae87810bf3ba82ab0aadfed9cf09bb80bea503b9ffc8c50393d5bfb7028999abc355000501ae0150ddf38b28979def1682ab830bc4a2dd05dedfd914000501ae0192f9c575d7c326f7f92292ad17aeaf0f000701ae01c58b02000601ae01dd2287200cf906001901ae010e8601020000000cff2bd5098609e69de8d9850797e2d5a7d903a289f89dd701faecaec5810183b2d5aa9f3bdceccdb123eaf4aeb70bf8fc8fbd0ab2e5a3f909bfb1e2f303bbccb6d3039590cbd1028a94a0e553000601c30183a8dd28a9edd907000901c301e1b49f03000601c301bdd375d7c32789ff2292ad17b9990e000701c301c6dd02000501c30140fb2287200cff07001a01c301ff010100001401010119050b2c09030c37010103011016000804b201fb02000d832bd909860799fdebf4f503a38ad3fafb01fbb9cbfcfd0183db8fb5a33bef9ea3ed23f5f8c8db0bfcd2edc90ab5ff809509c2a7fba703bcd5808703968da98d028ae699d149000601ab019ca1e928b6a2f507000901ab01e397a303000501ab0193eb8775d7c32796832292ad17c0b50f000701ab01c7e902000601ab018f22871f0d8306001a01ab01fa010200000df902000d852bdb0986079b8bb79bc303a3cb81e9cd01fbe09ad8fb0183efacbae53bf8b78f8b23fbbad5ed0bfebe9ccf0ab7cbeea309c3e387c103bd99a4e10396cbd7eb028b8f96870197d9e9af51a8deaf28bcbdc35c000901ab01e488e503000501ab019481e175d7c3279c852292ad17c4830f000701ab01c8af02000501ab01419922871f0d8507001a01ab01f80102000001070081000d9d2bf3098607a8aebeeaeb03a9cfa899a501ffafcba8e30185e288fcfd3ce6e195f324bdd3f3c50c94c6d1970acae697cb09d5a899f903c3ccdd99039cb888d3028efaeb8f7b94f6c154000501d101dad8b903000901d101adce9f03000601d101929977acd727e49d2292ad17efab0e000701d101cef702000601d1019122871f0d9d06001a01d101dd010100000e010405064a0903013101011004010410000000650704031508160218182d02011002050101122c000b02ea01a12bf7098603aad083f6c901fffce8e0df01868ac388813cf992ecaf24c8d88de90c989dafa30acdfff3e709d89eb2ad03c4d5a6cd039db4e68f028fcce3fb7bba969543000501a101e6b2ed03000901a101af9dcb03000601a101bfcd77d0e327f0a12292ad17f6c70e000801a1018301000601a101a522871e0da106001a01a101d901010000000da32bf9098603ab90b1e59b0280a3b7bcdd01869ee08dc33d82abd7cd24ce9a9afb0c9a88dea90acfcce1f509d9d9bec703c599cba7039df394ed028ff5e0b17bcce5ff46e5d3a726eca08752000901c301b085a103000501c30196d6a777e2e927f6a32292ad17fa950f000701c301d0c902000601c301af22871e0da306001a01c301d701010000060a15061d0d601d01180b260c00000002071205131701541807430801020e24000a01ba010dad2c8309860281e4c188d3018783f1a98d3db0a7efe324e9e4dcd50ca3a1c9c70ad7cd88bb09e180fbc903c7ef82e903a0aafec30291c2cebf7ca9f59146e5d3a72789c28913a7adff0a8ec2e105b48bcf02e186c90197c7e978bd872894ad2292ad188c9b0daecb06ea8903d3a701eeb17cef42e122871d0dad0bad0aaf0983038101e701a5694d372321150f0b07050301130dcd010100000dc1020e0320051602020c050c0102010b050110050201b000330101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1453,1,true⟩],1493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block0 (.nil))
      36 2857 0xbd52aab098620a0dea7adbf13ad9efe81d908e682b9a3d706b9dfd4d5f302f7abbde19d01e19a8bbaab75fbb0d5b535cfadb2bb209681d1bd0adcd5f0bf09aae094d308c392d5d1038ea086f102ebdbc79b01eef9d0f7019bf0b0e74fd39afd249a97f315dcc1c50bb0badb06cebbbd038d9bd30184b3f178f69b699fff238ad52292ad1586b309c8dd069ea303989f0191000601bf01a91f8d230bd506001a01bf01f9010100000fef02000bdb2ab1098620b1aa90f0d113b799a3dd9708eac5d687b906bd88b6c9dd02f8ecc7ad9301e28df7cea576b887e5fb35eaf7f49520a6c7f8f30ae297fdd109afc6defd08c7c3fa9f038fecf4ff02ed96d3b501eff4c699019cc0c8a94ffc97b324ace7dd15e7d7eb0bb6a7f506d1eef3038ee7fd0184f7ff79b4b569d691239cdb2292ad15919d09cdd3069ea30399f10199000501bb013ac71f8d230bdb07001a01bb01ee01000501bb01d902000be72abd098620d2c1e3f6f513cb8def949308f3cc8fcefd06c3d9fab1b102fbeedac4ff01e3f5cff69977b1b6878736a28cf7c920c7d4c7df0aed9c97f509b993f3d108d0a6c3bb039386d19b02f08cebe901f1eab0dd6df6969349cfaf9524d287b1148a819d0ac29983059e818772000501bc0186809b6ac2b523c0e72292ad15a6f109d7bf069ea3039d9518000601bc01831f8d220be706001a01bc01d801000501bc01c502000bf32ac9098620f3d9b6fd9913df82bacb8f08fcd2c996c106caabbe998502fef0eddceb01e5dda89e8d78aae4a89336d9a1fafd20e8e196cb0af8a0b29909c2e188a508d9898cd70396a0adb702f383849d01f3e09ba15a000601bc019a9ab924f7a785149eb5e10accf1bf05a3aa9313000502ef018788b76baed923e4f32292ad15bcc509e1ab069ea303a0b901d9db72853bbf1f8d220bf324001a01bc01c4010200000fb702000bfb2ad109862189e99981b113eca5c29ab70982d6efc69906cee1ebb3bd0380f2a597b301e6f7e38e8578fbd8be9b36fe85a7f520fee9cb930affcdeeb109c994c0dd08def5bdbf0398b1c09f02f4fcbf9501f5848cf960000501b3014acc8cd1259091bd14ac83b90ad481e705a6f09b02f480bf0187e39f75d7c323fcfb2292ad15cafd28000701b301a2d101eeb172853be71f8d220bfb0e001a01b301b601000605d301872add098614809a8dd1b3098bdda98ddd06d5b3af9b910383f4b8af9f01e8dfbbb5f979f586dfa737b59aaba9219ff699ff0b8ad288d509d2e1d5b108e7d886db039bcb9cbb02f7f2d7c901f6f9f7bd50000601b30196f7f525b5b19114c0b7fd0adedaa305ac99a713000501b30188ebbb75d7c324a1872292ad15e0d10f000701b301a5f502000601b301a31f8d210c8706001a01b301a301000601b3018d2ae30986148a94b3acf10990a0c5f1bf06d8dc918efb0385b5c1fb9501e9d3a7c9f37ab1ddefed37d0e4ed8321b0bcc1b50b909495e709d7c89fdb08ec89aba9039d988ac902f9ade3e301f7f4ecdf50000601b301bcadc725c880fb14cad29f0ae486c105aeeded13000601b301afc975d7c324b38d2292ad15ebbb0e000701b301a7c702000601b301c11f8d210c8d06001a01b3019901010000000c912ae709861490e5f794c50993a2d989ab06daf7a7dc970386b69dd8b901eaa0c581ef7ada97faf137e396c3bf21bbc0dbd90b93eaf3f309dae1fbf708eeffc3dd039ea0d3fd02faaac19f01f8c6e5cb57000601ba01d5a6d325d4b69714d1b98b0ae7ced505b0d0f113000501ba0189dcfd75d7c324bf912292ad15f2d70f000701ba01a8d302000601ba01d51f8d210c9106001a01ba019301000802ed010f8b02000c972aed0986149ae09cf0830997e5f5ed8d06dea089d0810387f7a7a4af01eb94b195e97b96ef8bb737fee1859921cc87838f0b99ad818509dfc8c6a108f3b0e8ab039fedc28b02fbe5cdb901f9c1daed55000501b3014bfadca525e7868114dbd3ad0aecfaf305b3a5b714000601b301a18b75d7c324d1972292ad15fdc10e000701b301aaa502000501b3013cf31f8d210c9707001901b3010f8a0200060790019f2af5098614a883a4bfab099dea9c9ce506e2d6b6eab90389f8dedef701ecaeec85e17be7e3a1bf38a3c4b29121e28fb7d70ba0dabd9d09e5fbfed908f99d999303a1fed4f302fddf88b101fae5ccc550000601b701accebd25fff0b914e9a1850af48b9b05b6ebbf13000501b7018afbf375d7c324e99f2292ad168bf90f000701b701acbd02000601b7019b1f8d210c9f06001a01b701fd01000801b701000ca32af9098614aed4e8a6ff09a0ecafb4d106e4f1cdb7d5038af9babc9b01ecfc89bddd7c909dacc338b5f688cd21ed93d1fb0ba4b19ba909e995daf508fc93b1c703a3879ea702fedbe5ed01fbb7c5b152000601ba01c5c7c9268ca5d514f087f10af7d3af05b8cec313000501ba018ba9a775d7c324f5a32292ad1693950f000701ba01adc902000601ba01af1f8d210ca306001a01ba01f701010000010700810eed02000cab2b81098614bbf7eff6a709a6f0d5e4a906e9a7fad28d038cfaf1f6e301ee96c4add57ce191c2cb38dad9b5c522839c86c30babded7c109efc993ad0981ffe2af03a598b18f0380d5a0e501fcdbb7895e000501b6014cf7b9e126a5908d14fdd5c90afee3d705bc94cb14000601b601848f75d7c3258dab2292ad16a1cd0e000701b601afe102000601b601d71f8d210cab06001a01b601ec01000501b601e702000caf2b85098614c2c9b3ddfb09a9f2e8fc9506ebc3919fa9038dfbcdd48701eee3e1e5d17d89cbcdcf38ed8b8c81228ea0a0e70bafb5b5cd09f2e2efc90984f5fae303a6a0fac30381d1fea101fdadaff554000601b60190b2ed26b1c5a91584bcb50b82abeb05bdf7cf13000501b6018cb1c375d7c32599af2292ad16a8e90f000701b601b0ed02000501b6013deb1f8d210caf07001a01b601e6010200000ed302000cbd2b93098614d9e6e188e109b4baac8fcf06f3a2a0adcb0391be8edac501f0f288e9c37e9796f49d39adb8fad322b4eefce50bbca4fef709fdfcf2ab098f93d09903a9fefbb9038586c5b301ffcc96ef5a000501b3014de7dad726dcffcb159ca4af0b8ee8b105c4929d14000601b301d0b975d7c325c3bd2292ad16c28b0e000701b301b4d702000601b301b12287210cbd06001a01b301d201000504d0010cc12b97098614e0b8a4f0b509b7bcbfa7bb06f5bdb6fae70392beeab7e901f1bfa6a1bf7ebfd0ffa139bfead18f22bff397890bbffbdd830a8196cec7099289e8cd03ab87c4ed038683a2ef02809e8fdb51000601e70180d3e326e9b4e715a38b9b0b92b0c505c5f5a113000501e7018dfded75d7c325cfc12292ad16c9a70f000701e701b5e302000601e701c52287210cc106001a01e701cd0101000004030303010301012d0218015423012f0f050204140000000f01060101411c0219050e04010c090201011230000a02f0010cc72b9d098614eab2cacbf309bbffdc8b9d06f8e698eed10393fff483df01f2b392b5b97efca88fe739dbb592e922d0b9bebf0bc5bdea950a85fd98f10996bb8d9b03acd4b2fb0387beaf8902819984fd51000601b601a689b526fc84d115ada5bd0b97dce305c8c9e713000601b601c1fb75d7c325e1c72292ad16d4910e000801b601b501000601b601e32287210cc706001a01b601c5010100000ec302000cc92b9f098614eddbacbfdd09bdc0e5d79306f9f3e4959f0394c0a1f2b101f2d9e191b77f90c595a939e4cdfe8722d5fbcbd10bc7a9999b0a87ca86ff0997f699b503ad98d7d50387fcdde70281c281b30197d9e9af4eb2c5fb27829f9f15b0d8f30b99c0ed05c9bba902e186c9018ed8d575d7c325e7c92292ad16d7df0daecb06ea8903b7fb01eeb17cef3eed2287210cc90bad0aaf0983038101e701a5694d372321150f0b07050301130ec2010201b900410101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1453,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xee90200050601d50100050601cf0100051e01c7021902012d0321080502072b110201010210050200000ec51900050601bf0100050601b70100050601b50100050601ad0100052301a102120d021b0b090f0b02130101010119062a0112050e9f020300000e89020100000e812400052701fd021d0501190c070518090805010129070905030402010116050dfb020300000dfb2200050601df0100051a01db020c2d1d1308072d010f0602040c0f00052001d9020100000dcf020908041605182c0102012c0409080201010412050200000dc302012300430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1453,2,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block2 (.nil))
      36 135 0x10bf0200050601a701000506019301000506018f020100001087022e0211010608010f130202010c261601100510850203000010832200050601fb0100050601f10100050601db0100050601c70100050601b90100050601a501000506019b010005060195020100000f8b0700050601ff0100050601f9020100000eed02010900470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1453,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xee90200050601d50100050601cf0100051c01c70217183c06062c05040508050101010e050200000ec51700050601bf0100050601b70100050601b50100050601ad0100052101a102660b050218182d030b0801041503180110050e9f020300000e89020100000e812200052101fd0268050437180b0603041c11031003040210050dfb020300000dfb1c00050601df0100052001db0204040f0b18010b6d040d3708010705020101121500051a01d9020100000dcf0201010b19180b1603181803160c050200000dc302011d00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block4 (.nil))
      36 194 0x10bf0200050601a701000506019301000506018f020100001087020103010101012902061264130608111d11010101140510850203000010832600050601fd0100050601f10100050601db0100050601c70100050601b90100050601a501000506019b010005060195020100000f8d020312351104301401030403010c050f8b020300000f81020100000efb021f193a0604020114051e10030c050ef9020300000eef02153a101804020201180a0e100402010210050eed02035200470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1451,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2259 0xec102000ccd2ba1098614f0d5abad8709beeccdf1c906faf1e3e4ad0394f9c4d0c301f2fc8fc9f57fa2c58eab39ece59de522daeff8a30bc8fad2e10a8980adcd099aecb1e903add5b9ef0388f9bba30281e6bca955000601b601cbbf872787e2ad15b7bfdf0b9d898105caa0ab13000501b6018eecef75c2e525f3cd228cab16defb0f000701b601b98702000601b601812281210ccd06001a01b601c001000502f001b902000cd32ba7098614facdf0c6d909c3af84ced706fe99faecf30396baac9a9d01f3efe7a9ab7fdf91c6b53a88aaf1bb22ebb3aabd0bcebbe3bf0a8de68bd3099f9dd6b703afa283f1038ab4c7bd0282e19bf754000601ba01f0f4d9279aaef315c1da810ba2b59f05ccf4b513000601ba01b0f175c2e52685d3228cab16e9e50e000701ba01bad902000601ba019f2281210cd306001a01ba01b801000507b2010700810eb702000cd52ba9098614fdf687cf9f09c4efec98b106ffa7ad9ab50396faceddbb01f496af9ebd7ff3ab83e33a91c28dad22f0f4bb9b0bd0a6e9890a8fb2d5d509a0d8e2d103afe69cc7038af2f69b02838a919158000501b7014efdb19f27a0c8b515c58db70ba499a905cde5e314000501b7018fc7c775c2e5268bd5228cab16edb30f000701b701bb9f02000601b701a92281210cd506001a01b701b6010200000eaf02000cdb2baf09861587eecce8f109c9b2a2f5bf0782cfc4a2fb0398bbb6a79501f58a86fdf30180aff7bbed3aad87e1832381b7edb50bd5e7f9e70a9498b3db09a58a879f03b1b2e6c9038cae82b5028484f0df5b000601ae01a2e6f127b394fb15cfa7d90ba9c5c705d0b9ed13000601ae018bc975c2e5269ddb228cab16f89d0e000701ae01bcf102000601ae01c72281210cdb06001a01ae01ae0100050be9010ce52bb9098609d0f6a8e681078892c086c5039afce2f7ab01f6caeec7cd018194f6eed33adafbecbd239cfdc18b0bdeff95d90a9c97a5e509acb1c4a103b487e1f7038ee5ec8b0285d1bae14c000501e2014fe195cf27d294c515e0a8e70bb2b9f905d4f01300060ce50190fcf775c2e526bbe5228cab178aa30f000701e201bfcf02000501e2013ff92281200ce507001a01e201a10101000001050103010301010a230b1054110d053d0b17000603a90116030301190617070c0804060302311602011213000a0393010cf92bcd098609dffeb4c785079398b7cdd9039fffbc97d701f9ccbddb810182def5d49f3bb6e483b123d488e8b70bf1adcdbd0aac9589f909bb80bea503b9b1d8d30393d5bfb70288eacee54c000501b10150ddf38b289093d908000901b101ddde02000606910192dfd375c2e526f7f9228cab17aeaf0f000701b101c58b02000601b101dd2281200cf906001a01b10189010100000e8302000cff2bd3098609e4c0eba4930796c0ced69f03a1c0a3e1b101fac095bab701839bc28ca93bd2a9d78723e4cc9ad10bf6eede9b0ab0fae7ff09bfb1e2f303bafea2d5039590cbd10289e5aeb355000601dc0183a8dd28a2e09f07000901dc01e0b2a903000601dc01a3d575c2e52789ff228cab17b9990e000701dc01c6dd02000501dc0140fb2281200cff07001901dc010e82010200000101190511021854120f1b180d0602010102120000000603021306100602130573041702180301132e000e01da01832bd709860798dbb3b1a303a2c0e8e7ed01fb8da5a4db0183c3f587853be4d88eeb23efcebc8d0bfac4e9af0ab493fc8309c2a7fba703bc86d48103968da98d028ab798e745000601da019ca1e928af93a307000901da01e2958503000601da01d18175c2e5279683228cab17c0b50e000701da01c7e902000601da018f22811f0d8306001a01da01fd010100001a01040203051312320102011101360110000000070303022b0518130202012a0501110203010101142e000a07cb010d852bd909860799e8e5dee503a3818bab8b01fbb3ed99ed0183d88ec4b33bedefaadd23f58fcceb0bfcafeef90ab5e0c68509c3e387c103bccaecd70396cbd7eb028ae08e810197bf8c9951a8deaf28b5ace553000901aa01e386b303000501aa0193e7d775d48f279c85228cab17c4830f000701aa01c8af02000501aa01419922811f0d8507001a01aa01fb010100000de102000d9d2bf1098607a789c280fd03a984a9d1f301ff82cc97c50185cac0a4db3cdc85f9b524b79d95d30c92b4b1f10ac8f7be9d09d5a899f903c2fd94df039cb888d3028ecb8cb97aff9cf753000501a401d3efbf03000901a401adce9f03000501a40195f7df77acd727e49d228cab17efab0f000701a401cef702000601a4019122811f0d9d06001a01a401e001000501a401dd02000da12bf5098603aa84eed8af01ffcfdc81e90185f2f39fb73ceeb4b19924c29fb78f0c968abd850acc90d2a109d89eb2ad03c485c68b039db4e68f028f9cf6ed7ba4b68347000501a401dfc7eb03000901a401af9dcb03000601a401a58b77d0e327f0a1228cab17f6c70e000801a4018301000601a401a522811e0da106001a01a401dc010200000ddb02000da32bf7098603aac5919bcd01fff6a3f6fb0186878cdce53cf7cbcd8b24c7e0c7ed0c97f5c2cf0acddd9ca309d9d9bec703c4c9dee1039df394ed028fc5ec877bb782c946d996e126e5b481550009019b01b085a1030005019b0196bbe177e2e927f6a3228cab17fa950f0007019b01d0c9020006019b01af22811e0da306001a019b01da01020000000dad2c8109860281b78bc0d50186ec8c8fcb3da5bfd8c524e3a69bc30ca18cdec10ad5dc8ead09e180fbc903c79eda8f03a0aafec3029192b6897c9481a7440005018f0182d0ef030009018f01b48bcf030005018f0197ad8f78bd872894ad228cab188c9b0f0007018f01d3a7020005018f0142e122811d0dad07001a018f01cf010005018f010db92c8d09863ddccafff12584acfff70cac8efffd0adfa7cab909e9e3c4e503cab7ee9303a3a196f7029387f5a57d83cccb46d996e127a5d9f313a3fac90a8cded705b8f9d302e0c8af0198b59379a9ab28b8b9228cab18a1ef0daecb06e8ef03d6cb01ee877cd9439d22811b0db90bab0aaf0983038101e701a5694d372321150f0b07050301130dc30101018c00330101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1451,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block6 (.nil))
      28 2105 0xfa702000c872adb098613fcd78481f5098a90a4ddfb06d49d81aba70383b08c9fa901e8b6bac5ff79dfc9aae137abb8cdcf219a88aec90b88d88fc309d1888f8708e7d886db039b82daad02f7f2d7c901f6ceb69b55000601e00196f7f525aee5a714c0b7fd0adedaa305aba0e113000501e00188d3ad75c2e524a187228cab15e0d10f000701e001a5f502000601e001a31f8d210c8706001a01e001a60102000004060404010a2105018e0230080b0201031000000004100719181003260d080d0401010e29000b03a1018d2ae109861486cfc99bc7098ed2dbbb8906d7c598b3ed0384f0f3e98301e9aa92a5b57a9c95e2eb37c6fea1a521aacbe0e30b8e99a0a109d5eded8d08ec89aba9039ccfa4af02f9ade3e301f7c995e950000601b601bcadc725c1b1ed14cad29f0ae486c105adf4eb13000601b60197af75c2e524b38d228cab15ebbb0e000701b601a7c702000601b601c11f8d210c8d06001a01b6019d010100000f9702000c912ae50986148d9ff7acd30991d4aacebd06d9dffd8ef10385f1b8efbf01e9f7a28fd97ac4c8ddc737d9acd98921b5ce829f0b91efabb509d987819108eeffc3dd039dd7d5db02faaac19f01f89b809d5a000601eb01d5a6d325cde4f114d1b98b0ae7ced505afd7c713000501eb0189c4db75c2e524bf91228cab15f2d70f000701eb01a8d302000601eb01d51f8d210c9106001a01eb0196010200001b010101181701181303010118150303060303040202010118000000062200070101011516010313045c1e49120b000b0be701972aeb0986149798bcc6a5099696e1abcb06dd889497b70387b2a0b99901eaeaf9ef8f7b819595d137f4f2acdf21c691b4b90b97b0bc9309ddecdf9708f3b0e8ab039fa49fdd02fbe5cdb901f995dfeb50000501b3014bfadca525e0b1b714dbd3ad0aecfaf305b2abd114000601b30188dd75c2e524d197228cab15fdc10e000701b301aaa502000501b3013cf31f8d210c9707001a01b3018d01000601b3019f2af3098614a4b998e8bd099c99ffd2b306e1bdddcdbf0389b3aac69101ec8599c3d77bd1fb8b893899cf9ca721dc95f7b10b9edcd2bb09e49f879f08f99d999303a1b582b502fddf88b101fab9b4d350000601b301accebd25f997bf14e9a1850af48b9b05b5f18913000501b3018ae3b575c2e524e99f228cab168bf90f000701b301acbd02000601b3019b1f8d210c9f06001901b3010f8102000601b301a32af7098614ab89c6f9c9099f9bcee5e706e3d8c2a8c3038ab3efcccd01ecd2a9adfb7bfaae85e538abfdd48b21e79898ed0ba2b2ddcf09e7b89ba308fc93b1c703a2bdb3e102fedbe5ed01fb8b9f8750000601b301c5c7c92685cac314f087f10af7d3af05b7d3e513000601b30190e175c2e524f5a3228cab1693950e000701b301adc902000601b301af1f8d210ca306001a01b301fb01000601b301ab2aff098614b8aaa39be109a59eed8ccf06e88e8bdecb038cb4f9d9c501edecc982c37ccb93fb9d38d0dac3d321fd9cdbe50ba9def3f709edeac3ab0981ffe2af03a4ce96b90380d5a0e501fcaef3ef50000501b3014cf7b9e1269eb0cb14fdd5c90afee3d705bb999d14000501b3018bebb975c2e5258dab228cab16a1cd0f000701b301afe102000601b301d71f8d210cab06001a01b301ef01000507ce010caf2b83098614befad1aced09a8a0bca08306eaa8f0b9cf038db5bee08101eeb9d8ece77cf3c6f5f938e388fbb722889efda10badb4ff8b09f183d7af0984f5fae303a5d6c7e50381d1fea101fd80dea351000601ba0190b2ed26aae3cf1584bcb50b82abeb05bcfbf913000501ba018c98e575c2e52599af228cab16a8e90f000701ba01b0ed02000501ba013deb1f8d210caf07001a01ba01e901010000010700810ed702000cbd2b91098614d693f2e8d709b2e691a3f906f286d0f89d0390f7b0b6d301f0c7d0a0e57e80f9a3bb39a3abbed522aee6f2b30bbaa2a69109fc9bddbd098f93d09903a9b3f4bf038586c5b301ff9f92d95e000501cc014de7dad726d6969d159ca4af0b8ee8b105c395bb14000601cc01b7bf75c2e525c3bd228cab16c28b0e000701cc01b4d702000601cc01b12281210cbd06001a01cc01d601020000241818062502011a040f110a01020e1400070396010ed102000cc12b95098614dce4a0f9e309b5e7e0b7ad06f4a1b5d3a10391f7f5bd8f01f194e08b897ea9ac9e9739b5d9f6b922b9e993ef0bbdf8b1a509ffb4f1c1099289e8cd03aabca5eb038683a2ef01fff0fd8d55000601b60180d3e326e2c9a115a38b9b0b92b0c505c4f89713000501b6018de4eb75c2e525cfc1228cab16c9a70f000701b601b5e302000601b601c52281210cc106001a01b601d0010200000ec902000cc72b9b098614e6dce693b509baaa9794bb06f7c9ccdbe70393b8dd86e901f288b7eabf7ee5f8d6a139d19fca8f22caacc6890bc3b9c2830a849acfc70996bb8d9b03ac88efed0387beaf890280ebdcdb5a000601df01a689b526f595e715ada5bd0b97dce305c7cca113000601df01a8ed75c2e525e1c7228cab16d4910e000801df01b501000601df01e32281210cc706001a01df01c8010200004105020f091206110202020118180d0803011200000028080c2215010232021104020c28000a01ba010cc92b9d098614ea84fd9bfb09bbeafede9506f8d6ff89a90393f8ffca8701f2aeffdfd17efa9293cf39dab6e68122cfedd6e70bc5a4c7cd0a85e799c90997f699b503accd88c30387fcdde7028194d1f50197bf8c994eb2c5fb26fbafa915b0d8f30b99c0ed05c8bdcf02e0c8af018ebfc375c2e525e7c9228cab16d7df0daecb06e8ef03b7fb01ee877cd93eed2281210cc90bab0aaf0983038101e701a5694d372321150f0b07050301130ec5010101b0002f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1451,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xeeb0200050601d70100052101d30211050119170129030201220e0117010110050ed1020300000ecb1c00051e01c7021d040313160d1211052e040b02060204101300053401c30100050601bb0100050601b70100050601af0100050601a3020100000e8b0202010118300a0c1b13050d0407010e050200000e851d00053c01ff020402140104390802021b18090301020205010101141700051a01fd02680d02203a061910050101010c010702010212050200000de31b00050601df0100050601db0100050601d1020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1451,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block8 (.nil))
      36 248 0x10c30218080609011811070f0207181802070d0201120510c11900051d01ab0204110406171206011302032f0b02071100061d01a90100051d0197021307180e0703270205260207030a09020301120510950203000010931e000506018b020100001087020a11015d14071101040414030c1500054f01ff0100050601f50100050601df0100050601c90100052101bd0208021818161403010218170f0304030110050fbb020300000fa91c00051c019f0232180e03070b0b190102040605081000061c0199020100000f8f0226110a0103031701170e050303010e050200000f831d00050601fd020100000ef102010900470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1451,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 249 0xeeb0200053a01d90204145c4903030301600c0b020c050ed71200051d01d3020f0406181306180d070201310a070301020212050ed11800053d01cb0100051e01c70204020406012f11670513211004050808101300053f01c30100050601bb0100051901b9022c080a3f0340070208050eb7020300000eb11400050601a3020100000e8b020648010a040a3004050804040c050200000e851b00053e01ff020101010402020310030518760d0c01220e09030b0101161900051a01fd02040101010a4f02010101010118100305091012050200000de31b00050601df0100050601dd0100050601d1020100000dc502010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1451,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block10 (.nil))
      36 278 0x10c30216030201180d0505011701170118170109070108140510c11b00052101ab020e041f160215031502011118040d0601030101010101160510a91c00051a0197023001820b021304020d0d05090205020e0510950203000010931b000506018b020100001087020a02010f210110017c0201390f010e1700056401ff0100050601f50100050601df0100053801cb020f01020423090810782e120701010e050fc91400051901bd02060b0401021829170820090710090e050fbb020300000fa91a000520019f02080d02191020110302012e0c070102020301121500051e0199020100000f8f02180106100930060b043201090806010110050200000f831f00050601fd020100000ef102010900470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block7 (.cons fangEightIntervalAt1327component_02Block9 (.nil)))
      26 2223 0x10cf020104000609f301ad2a8109861faccbc4d7c112e7c6f681a708c6abefe9a906a2c2a7ab8d02ece3facde301daef96aed572d2cee1cb348ea3e6c51fa295bdc30ab68794c10989928cad08a5f4e1c9038386848f02e1fca0c301e89d9c890197d9e9af4db4b4832397e98d158ea5bb0b87bea506b7e4d5038285ad0180d78f75d7c366b7872292ad228cab14be9b09a7f5069ea3038da7018f000601d501e11f8d230bad06001a01d501cd010100000117013f04051c1001051302010113000901d501c102000bb32a8709861fbd94b8829f12f1bfbb9af908caeea6c6b706a5eabeb3d302eea4e297bd01dbe2ee8e8b738f9b99d534a9e9ba9b1fb2d8efdd0abbc8a59f098df7eab308aaa686970384d2ce9102e3b7acdd01e997fbd70198aa80f14ddda99d23aab5d31599b9e50b8daabb06bb988b0383d1b301819b917695dd66ed9922a4b3228cab14c98509aceb069ea3038ef90193000501d50138ff1f8d230bb307001a01d501c0010200000a0b01030b230217180118091a0e0e14000801df01a902000bbf2a9309861fdea69ed7db1385b0c5ce9d08d3f39480d306acbaecc4df02f1a6b1aaf101ddca9dccf77488b489e934e0f4e1c71fd3dfd4910ac6cac6db0997c3a6bf08b388cfb30387ebe29502e6adc59101eb8dbaf30199caaff54eaf93d123cfcedf15afe2b90b9982e706c1fef70386e9bf0182a39577929167d9bd22c8bf228cab14ded909b6d7069ea303929d0193000601df01bb1f8d230bbf06001a01df01a8010200001403010116020810180b06020201012d01030c0205040101181e000704eb01109502000bc92a9d09861ff9f589c9cd1395f9b8f8fb08dbb799f19506b1fde8a8a902f3e7ddfb8701df8b8596d174edb3bccf358ee8ed811fefa5a7e70acfe1e2cd099fc298c908bab08cb5038ac0ddc302e8e5aee701ecda84f5019ad081e34ef3aca723eecea915c2aeff0ba2e1e106c7d4d10389bdc9018394c377f9e768b3db22e6c9228cab14f0df09bef1069ea30394fb0194000601bf01ed1f8d230bc906001a01bf019401000501bf019102000bcb2a9f09861fffb885ad971399a1d081c108dcf881baef06b38b9ad5eb02f4a880bea501dfb1cd8be37581ccf9fd35988088f31ff4e6b8c50ad1cce89709a18ee2cb08bbeb98cf038b84f69902e9a3ddc501ed82fa8f019aeadef94f80fe8523f4e7eb15c68b8d0ba4db9306c8e5e3038a81cb0183ab99788ec568c5e122eccb228cab14f4ad09c0c3069ea30395c10193000501bf0139f71f8d230bcb07001a01bf019001020000108902000bcf2aa30986208abdfcf4ab139ff1fe92cd08dff9d0cea306b5a5ffb0ef02f5a8c5c4e101dffedcf68775a9fff4d935aaaec0d71fffe8da810ad5a2f3ab09a4a7f6cf08bee1b183038c8da7c502eaa0bb8101edd4e4c3019ba099a54f9ca1c124819aef15cdc3a90ba8cdf706cb8887038b89cf0183d8c578b88168e9ed22f8cf228cab14fbc909c3e7069ea30396cd0199000601ec018b1f8d230bcf06001a01ec01880102000036300f0202030101260a020c07020114000507e00115030f0903150a09030101111f03090b01011213000a098b010bd12aa50986209080f8d7f513a39a959b9308e1bab897fd06b6b3b1deb102f5e8e887ff01e0a5a4eb9975be99b28735b3c5dcc92085a9eadf0ad78df8f509a5f4c0d108c09cbd9d038cd1c09b02eadee9df01edfdd9dd019bbaf6bb4fa9f39f2487b4b115d19fb70baac7a906cc9999038bcdd10183ef9b78ccdf68fbf322fed1228cab14ff9709c5b9069ea30397930190000601bc01951f8d230bd106001901bc01108501010000000bd52aa90986209b86f09f8913a9eac3ac9f08e4bc87abb106b8ce96b9b502f6e9ad8ebb01e0f2b4d5bd75e6ccace335c5f494ad2090ac8c9b0adae4848909a98dd4d508c392d5d1038dd9f1c702ebdbc79b01eecfc491019bf0b0e74fc596db2493e7b515d8d7d30baeba8d06cebbbd038cd5d501849cc778f69b699fff238ad5228cab1586b309c8dd069ea303989f0197000601bf01a91f8d230bd506001a01bf01fd010100000ff302000bdb2aaf098620abcfe3c9e713b3e388c5f108e8febe88bf06bbf6adc1fb02f8aa94d89501e1e68cb4f376a398e4ed35e1b9e88320a0efbeb50ae0a594e709adf3b2db08c7c3fa9f038fa6bbc902ed96d3b501efcaa3df019cc0c8a94fee8bf524a6b3fb15e3ebfd0bb4a6a306d1eef3038ea1db0184e0c979b4b569d691239cdb228cab15919d09cdd3069ea30399f10199000501bc013ac71f8d230bdb07001a01bc01f2010200000fdd02000be72abb098620cce1ca9fa313c7d492f99508f283abc2db06c2c6dbd38702fbabe3ebc901e3cdbbf3df779cb1d5813698c58faf20c1f6a2e90aeba7b6a309b7beeee708d0a6c3bb0392bfcfcd02f08cebe901f1bfe2fb60000501bd0149cfaf9524cbcd87148a819d0ac29983059d8b8114000503910185e8cd6ac2b523c0e7228cab15a6f109d7bf069ea3039d9501d9db72853b831f8d220be724001a01bd01dc0102000001070081000bf32ac7098620edf3b0f4df13dbc59dacb908fb8898fcf706c99789e49302feadb2fefd01e5b4ebb2cb7895cac59536cfd0b6db20e2fd879d0af6a9d7df09c18aaaf308d9898cd70395d8e3d102f383849d01f3b5a29761000601d4019a9ab924f0e693149eb5e10accf1bf05a2b39502f287d70186f0d175c2e523e4f3228cab15bcc527000701d401a0b902000601d401bf1f8d220bf306001a01d401c701010000050401010d0c152408040318270405011016000701c1010fbb02000bfb2acf09862183ffa0838713e8e5f9ced109818bb7a3df06cdccd39a9b0380aebd8bf501e6cf8b879378e6b0bacd36f4ada6a320f981ca950afdd5ee8709c7bcd2fb08def5bdbf0397e9c6a902f4fcbf9501f4d8f6ff0197bf8c994acc8cd12589cc9b14ac83b90ad481e705a5f8cd02e0c8af0187cba975c2e523fcfb228cab15cafd0daecb06e8ef03a2d101ee8772853be71f8d220bfb0bab0aaf0983038101e701a5694d372321150f0b07050301130fba010201ba002d0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1447,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2627 0xa0518183008230517020a0000000f010101010512251e0201010119061218011221000a16f9010cc72b97098614dfb19da2b909b6ff8da6f706f590b4b6930392aaaf8cfd01f1b382d4cb7eb999e39539bcf4b8db22be92d59d0bbfb0f1df0a80d5bcf30996bb8d9b03aaf1e9d10387beaf890280918c9751000601b601a689b526e7b89315ada5bd0b97dce305c5d19513000501b6018df6d17599a925e1c72280a716d4910f000801b601b501000601b601e321f5210cc706001a01b601cf010005049c01cd02000cc92b99098614e2d89ed4b709b8bfb0ec9906f69db4f1bd0392eabaf9b301f1d9bcfc857ecdac909b39c688b5f522c3d1ed930bc19ba4b10a82a1bedd0997f699b503abb5ea9f0387fcdde70280b9f2f954000601b301b2c5fb26edcfbd15b0d8f30b99c0ed05c6c29b13000601b3018d9f7599a925e7c92280a716d7df0e000701b301b7fb02000501b3013eed21f5210cc907001a01b301cc010006078401cd2b9d098614e9a6a1b8b309bbbff7f6dd06f8b7b5e8910393ead2d29f01f2a6b1caf97ef5d0eaa739d8b0b0a922ced09cff0bc4f089d50a85b9c2b1099aecb1e903acbdebbb0388f9bba302818bc0bd50000601b301cbbf8726f9fe9115b7bfdf0b9d898105c8a4a713000601b301babb7599a925f3cd2280a716defb0e000701b301b98702000601b3018121f5210ccd06001a01b3010612d6010cd32ba3098614f39ba5cead09c080e2c6c306fbdeb79a8f0395aaf697c101f399e0c1a77fb287f1b939f3eca7f722df8de4e10bcaafa1cb0a8a9dc7ef099f9dd6b703ae89eda5038ab4c7bd028285f4e351000601b601f0f4d9278cc48f15c1da810ba2b59f05caf7b913000501b6018efea57599a92685d32280a716e9e50f000701b601bad902000601b6019f21f5210cd306001a01b601bf010100000ebd02000cd52ba5098614f6c2a780ab09c1c1868be506fcebb7d5b90395eb8283f701f3c09ae8e17fc69a9ebf39fd80a59122e4ccfcd70bcc99d49d0a8be9c9d909a0d8e2d103aecdedf3038af2f69b0282aedbc55a000501b7014efdb19f2792dbb915c58db70ba499a905cbe8bf14000601b70194f37599a9268bd52280a716edb30e000701b701bb9f02000601b701a921f5210cd506001a01b701bc01000501b701b502000cdb2bab09861580b7ab96a509c681f0dbcb078092b987b70397aba5c99901f4b3c9df8f018082d1a5d13a98bc9cdf22f58ac4b90bd1d8ec930a90cdcf9709a58a879f03b099efdd038cae82b50283a98feb55000601b101a2e6f127a5a1b715cfa7d90ba9c5c705cebbd113000501b1018fd8dd7599a9269ddb2280a716f89d0f000701b101bcf102000601b101c721f5210cdb06001a01b101b4010005049401a902000ce52bb5098609cdc3a2b5f50785d3bbb0890399ebe0e7a701f5f3eda4b10180e7ad86ef3ac6a08ee12390c6bc870bdaece9ad0a98c9d8a909acb1c4a103b2edf2e3038ee5ec8b0284f591d54f000501ae014fe195cf27c4968915e0a8e70bb2b9f905d2f0ef14000501ae0190c9e37599a926bbe52280a7178aa30f000701ae01bfcf02000501ae013ff921f5200ce507001a01ae01a80100050494010cf92bc9098609dcc685eac90790d5c081ad039eecd7a3c301f8f4b4aef50182b0e4c9ab3ba1e7f2e523c7beaba30bed94e3e10aa8c1eacd09bb80bea503b895f8ef0393d5bfb702888d95a94c000501b50150ddf38b2881ffad08000901b501dbdbab03000601b501abef7599a926f7f92280a717aeaf0e000701b501c58b02000601b501dd21f5200cf906001a01b5018f01010000010700810e8902000cff2bcf098609e186f0baaf0793fcc1b3ab03a0acfae8e501f9e7e3a5a30182ed9bd0bd3bbda3eab323d7fbf3850bf2d3fbd70aada5f08b09bfb1e2f303b9e1fad9039590cbd1028987c9cf59000a01b10194c5ab03000901b101deaebd03000501b10192efd9759dfd2789ff2280a717b9990f000701b101c6dd02000501b10140fb21f5200cff07001a01b10188010200000e8502000d832bd3098609e487b7c4f3079696c2a9ff03a1ad92c1d101fab4d7f497018395c0aac93bcfcbe4e723e2faa2f10bf6a8e0fb0ab0bdf3df09c2a7fba703bae9fbf503968da98d0289d9979355000a01ae01a0f3ff03000901ae01e090c903000601ae019cf575c2892796832280a717c0b50e000701ae01c7e902000601ae018f21f5200d8306001a01ae018401000605a601852bd5098609e5c7db8a950797a3c2e5a903a1ed9eae8701fadb929bd10183a9d2d7cf3bd8dfe28123e8b9bae70bf89393cd0ab289f5c909c3e387c103bbadfcc30396cbd7eb028a81fdf5019789d1ed46c09dd528a78ba958000901aa01e18102000605990193b3c375d48f279c852280a717c4830f000701aa01c8af02000501aa01419921f5200d8507001901aa010e81010100000de702000d9d2bed098607a4bfc8ada103a7eeacc38f01fea8cdf58901859baef4973cc6cfc0b924aaafd9ef0c8e8ff3a50ac59a8bc109d5a899f903c1de83eb039cb888d3028debcf8d7ad3e9e354000501aa01c69dcb03000901aa01adce9f03000601aa01c2eb77acd727e49d2280a717efab0e000701aa01cef702000601aa019121f51f0d9d06001a01aa01e601000501aa01e302000da12bf1098607a6d9c9a3f503a8eec49bfb01fef5c2c3fd0185c3d3cea33cd8f7baed24b5ae89db0c91e4d8c90ac8b28f9509d89eb2ad03c2e68587039db4e68f028ebd9cd17af8f5df4d000501a401d1f1e703000901a401af9dcb03000501a40195f08777d0e327f0a12280a717f6c70f000801a4018301000601a401a521f51f0da106001a01a401e2010200000de102000da32bf3098603a9aed088b101ff9bfcebb70185d7e5fba93ce28bb88724baeda1d10c93cf8b9b0ac9fe90ff09d9d9bec703c3aa85d5039df394ed028ee683b37b8bbbdd4d000501a101d7dbf503000901a101b085a103000601a10186d577e2e927f6a32280a717fa950e000701a101d0c902000601a101af21f51e0da306001a01a101e001020000000dad2bfd098603abef8ba6bf0280dca0b0d90186bcc1dcc73d8fefaa8924d6a9999f0c9ce388b50ad1fa9a9109e180fbc903c5fe88db03a0aafec30290b2859d7be899d346c09dd526f4eebb520009019501b48bcf03000501950196f7db78bd872894ad2280a7188c9b0f0007019501d3a702000501950142e121f51e0dad07001a019501d5010006019501b92c8909860187b5afeaeb3dc6e799a524f7a4a8e30ca7e1b8a10adbc2a58d09e9e3c4e503c9968caf03a3a196f70292a6ede97cd7bdc737000501950197eb8f030009019501b8f9d303000501950197ffaf79a9ab28b8b92280a718a1ef0f0007019501d6cb0200060195019d21f51c0db906001a019501c90100050195010dbb2c8b09860187c9c297f13dcffb96bf24fce3c0d90ca9cbeaf30add8ea6f709eb9ed0ff03c9da8cfd03a3dfc5d50292cfd4cb7cea83c546c09dd5279dd59d139d93dd0a8996c305b9e1a902dfcbfb019895fd79bbb128bebb2280a718a5bd0daecb06e6bb03d79101edb37cad43a721f51c0dbb0ba70aaf0983038101e701a5694d372321150f0b07050301130dc701010192003b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1447,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block13 (.nil))
      33 2418 0xffb02000bdb2aab098620a09b88fc9313acf6d297a508e5f08e8acb06b9d29bb2b702f7a5afae9901e196b6828f75f9bae2d135cebdcfdf2095bec9b90adcbfc39309aaccda9708c7c3fa9f038e99c8dd02ed96d3b501eef5deeb019cc0c8a94fd1f4f92499ccb715dc94a10bb0a2ff06d1eef3038d95970184b1dd79b4b569d691239cdb2280a715919d09cdd3069ea30399f101d9db72853ac71f8d230bdb01a0001a01bc01fa010005069901e502000be72ab7098620c1a196efff13c0e0dac39908eef1e3aa9706c0a09e96b302faa5f6b8dd01e2fd93eeeb76f2a8f0f53685b5befb20b6b9d8fd0ae7bdf2ff09b494e59308d0a6c3bb0391b1ccb102f08cebe901f0eac7b75a000501e40149cfaf9524bed8b3148a819d0ac29983059b9ef502ef92bb0185b9b17599a923c0e72280a715a6f128000701e4019d9502000601e401831f8d220be706001a01e401e4010200001a14161e18370103060202040c1200051097010101023101840407010315181701011010000a1094010bf32ac3098620e2a7a4e3eb13d4cae2ef8d08f7f3b8c9e306c6eea0faaf02fda6bdc3a101e4e3f1dbc777eb96ff9936bcadae9720d7b4e8c10af2bca2eb09bddcf08f08d9898cd70394c9d08502f383849d01f2dfb08357000601bd019a9ab924e3e4af149eb5e10accf1bf05a0c59902f287d70186c1857599a923e4f32280a715bcc527000701bd01a0b901edb372853bbf1f8d220bf30e001a01bd01cf010103000604af01000bfb2acb098620f8abae86b313e1e6e8b78508fdf4c6deeb06cba2a2e7d702ffa6ecf4f901e5fddaf9af78bbe0b3b136e0fda2ff20edb1c8990af9e5edb309c48cf7b708def5bdbf0396d9d2bd02f4fcbf9501f482cb8b58000501bc014acc8cd124fcc1d714ac83b90ad481e705a489b114000501bc01879bbd7599a923fcfb2280a715cafd0f000701bc01a2d102000501bc013be71f8d220bfb07001a01bc01c1010100000faf02000c872ad709862199b1bbfa9f13f5d0f0e2f90986f69bfeb706d1f0a5cbd30382a7b3ffbd01e7e4b8e68b79b4cec1d53797f5929b218eacd7dd0b84e49d9f09cdd582b308e7d886db0399f1d69102f7f2d7c901f5f7b3d760000601b60196f7f525a1cdd314c0b7fd0adedaa305a9afd513000601b601a3917599a924a1872280a715e0d10e000701b601a5f502000601b601a31f8d220c8706001a01b601ae01000502f001a502000c8d2add098613ffc5f4f8f3098bb786ce9d06d597a6fdd10383e7d7c4df01e8d7e7dcb979f185c8e737b3b189e9219eea9fbf0b8aa3b59509d2b987f108ec89aba9039bbdd7fb02f9ade3e301f6f1e7fd54000601ba01bcadc725b493d114cad29f0ae486c105ac82e713000501ba0188e6fb7599a924b38d2280a715ebbb0f000701ba01a7c702000601ba01c11f8d210c8d06001a01ba01a401020000010700810f9f02000c912ae10986148693f7dcef098eb7cdd8e106d7b1a7f4a50384e7ef9dcb01e9a4dcabad7a99aaa2f337c5d9849d21a9e8cfab0b8df89ab909d5d18bc508eeffc3dd039cc5d99702faaac19f01f7c3b5c15e000601b601d5a6d325c0c2a514d1b98b0ae7ced505ade4f313000601b60194977599a924bf912280a715f2d70e000701b601a8d302000601b601d51f8d210c9106001a01b6019e01000501b6019502000c972ae70986149088fbf2e90992f8b8a8c706dad8a9a6a30386a892e2ed01ea988ba1db7ad5e1aa8537e194fbeb21baa6978d0b93b7b2af09dab5918308f3b0e8ab039e91db8102fbe5cdb901f8bde9e754000501b6014bfadca525d388a314dbd3ad0aecfaf305b0b88514000501b60189d8817599a924d1972280a715fdc10f000701b601aaa502000501b6013cf31f8d210c9707001a01b6019401000501b6018902000c9f2aef0986149da581bae10998f9c6bdcf06df8cab93cb0388a8c294c501ebb1f4bfc37ba6aade9d3885e4f0d321d0a2f6e50b9ae0fcf709e0e598ab08f99d999303a0a1ddb902fddf88b101f9e184ef54000601b601accebd25ebe5cb14e9a1850af48b9b05b3fc9d13000601b601b2b97599a924e99f2280a7168bf90e000701b601acbd02000601b6019b1f8d210c9f06001a01b60188010200000f8302000ca32af3098614a3f3849edd099bfa8dc89306e1a6ac8a9f0389a8d9edb101ebfee98eb77bcecfb8a938988ceb8721dba1a6d10b9eb5e29b09e3fd9bff08fc93b1c703a1a9ded502fedbe5ed01fab2d2b35a000601b601c5c7c925f8949f14f087f10af7d3af05b5dea913000501b6018adfd57599a924f5a32280a71693950f000701b601adc902000601b601af1f8d210ca306001901b6010f8202000501b601f702000cab2afb098614b18f89e6d509a1fb9bdd9b06e5daadf7c7038ba9899f8901ed98d2ac9f7c9f98ecc138bcdcdfef21f19e86a90ba5dface309eaada3a70981ffe2af03a3b9e18d0380d5a0e501fbd5edbb54000501b6014cf7b9e12690f1c714fdd5c90afee3d705b9a2c114000601b601ba8d7599a9258dab2280a716a1cd0e000701b601afe102000601b601d721f5210cab06001a01b601f601000501b601f102000caf2aff098614b7dd8ccad109a4fbe2e7df06e7f4aeee9b038ca9a0f7f501ede5c6fb937cc7bdc6cd38cf84daa321fc9cb6950ba9b4928709edc5a6fb0984f5fae303a4c1e2a90381d1fea101fca7baff54000601b60190b2ed269da09b1584bcb50b82abeb05bb84cd13000501b6018be7a97599a92599af2280a716a8e90f000701b601b0ed02000501b6013deb21f5210caf07001a01b601f0010200000edd02000cbd2b8d098614ceee96a8c309afbddbcccd06efcfb28dc1038fe9f3eeef01eff2df8fa97dd4be81f7398f90c6d922a2d6ddcf0bb69cf4c509f8d9b3e1098f93d09903a89de6cb038586c5b301fec58aad5a000501e1014de7dad726c8c3c1159ca4af0b8ee8b105c19bf714000601e10185cb7599a925c3bd2280a716c28b0e000701e101b4d702000601e101b121f5210cbd06001a01e101dc01020000100b0403012f021817012d11010402010201120000000201020101435a12040b010543030e2a000a01ba010cc12b91098614d5bc998cbf09b2bea2d79106f1e9b384950390ea8bc7db01f0bfd3de9d7dfce2dc8339a1b8c18d22add58dbb0bb9f1d9e909fbf1b7b5099289e8cd03a9a5e7e7038683a2ef01ff96d7f1019789d1ed4e80d3e326d4f29515a38b9b0b92b0c505c2fe8302dfcbfb018db2e77599a925cfc12280a716c9a70daecb06e6bb03b5e301edb37cad3ec521f5210cc10ba70aaf0983038101e701a5694d372321150f0b07050301130ed7010101b000390101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1447,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xedf0200053201d90215160b2a1701350401050205020f00071601d1025d071102042505060102110203010e050200000ecf1700050601c90100050601c10100050601bf0100050601b70100050601a901000506019101000525018b021205021b0828160101290502090305010102030114050e89020300000e85020100000e832600050601e90100050601e30100050601e10100050601d70100050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1447,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block15 (.nil))
      36 150 0x10b302000506019f01000506019b01000506019301000506018f02010000108702360618130e0602041b110501010c0101030302010101161f00051e01fd0100050601e70100051801d1020c6906240408010d0b010a050200000fc31300050601af0100050601a701000506019f01000506019701000506018b020100000f850700050601f9020100000ef302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1447,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xedf0200053801d9020202022a19086b0b013001090f010e1100051c01d10220180e0a23090201011602170a0f00050101020414050200000ecf0900050601c90100050601c10100050601bf0100050601b70100050601ab01000506019101000521018b02060b020301011602640805071601010110050e89020300000e85020100000e832200050601e90100050601e50100050601e30100050601d70100050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1447,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block17 (.nil))
      36 189 0x10b302000506019f01000506019b01000506019301000506018f02010000108702190501010c0a0d250d0404023107020708011a00062601fd0100050601e70100053701d10213071233030710011816010109010a02010212050200000fc5021c0d2329040219080e0211080c050fc32c00052501b10100050601a70100051f01a102122a0630290501070802060101010e050f9f020300000f971a000506018b020100000f850700050601f9020100000ef302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block14 (.cons fangEightIntervalAt1327component_02Block16 (.cons fangEightIntervalAt1327component_02Block18 (.nil))))
      22 1641 0xd1c01cd01000f1c01dd0100050601d90201000010cb0208000d0de70110db02000bab29fb09861f9c82d1ace312ddceb0e7d508c1e9b98c9b069f9a90a2c702eba393848901d9fbbecf9f729682a9c133f2de92ef1f91d28ba90ab0c683e30984acaea708a4b9d5af0381b9ba8d02e1bdf1e501e7a2bcbb0197bf8c994d8bbee923859cc7158391910b81d28f06b6d3c30380b9a70180938d75c2e566a581228cab2280a714bacd09a6a3069ea3038ce10194000601bf01d71f8d230bab06001a01bf01da01000504ba01d702000bad29fd09861fa1c3d3d5b512e0f5b299d308c3a9dcd1bd06a0a790ddf102ebe39ef0bf01daa1f8f6d972aa94d6c733fbf290891f9791a39f0ab2b0b6b50985f8b09108a5f4e1c90381fdbadb02e1fca0c301e7cba39d0197d9e9af4d998bdf238bb3f11586ebf70b83cae906b7e4d50380fd910180a9db75d7c366b7872292ad2280a714be9b09a7f5069ea3038da70193000601bc01e11f8d230bad06001a01bc01d601000605f901b32a8309861fb286dacfab12eaeab6afcd08c7eac7a1a306a3ce928fef02eda3c2b5e101db95a7ed8772e6cbddd93497ae87d71fa7ceeb810ab7efceab098adcb5cf08aaa686970383c9bcc502e3b7acdd01e8c5d7c30198aa80f14dc1f2c1239df9ef1591fca90b89b4f706bb988b0382c8cf0180edc57695dd66ed9922a4b32280a714c98509aceb069ea3038ef9018f000501bf0138ff1f8d230bb307001a01bf01c90101000010b102000bbf2a8f09861fd38ce8c39712fed4bedbc108d0ec9cc0ef06aa9c94f3eb02f0a489c0a501dcfc85d9e373dfb9ebfd34cea5f6f31fc8c9fac50ac2edfe970994a4c0cb08b388cfb30386e1c09902e6adc59101eabac08f0199caaff54e93c08523c385eb15a89d8d0b95899306c1fef70385dfcb0181f59977929167d9bd22c8bf2280a714ded909b6d7069ea303929d0199000601bf01bb1f8d230bbf06001a01bf01b001000501bf019d02000bc92a9909861feed1f48eb1138f97c5d5b708d8adce9b9906afdd979cbd02f2e4c4deb301debca99f8574c495cd9b34fc89e8f51fe485f2930acc81fbb1099ca0c9dd08bab08cb50389b5c39f02e8e5aee701ec86c1f9019ad081e34ed7c0d323e1fabd15bae38b0b9ee4d506c7d4d10388b2dd0182e69f77f9e768b3db22e6c92280a714f0df09bef1069ea30394fb0193000601bf01ed1f8d230bc906001a01bf019c01020000109902000bcb2a9b09861ff492f6b7831392bec787b508d9edf1e0bb06b0ea97d7e702f3a4d0cae901dee2e3c6bf74d8a7faa135859de68f1fe9c58a890acdecae83099deccbc708bbeb98cf0389f9c3ed02e9a3ddc501ecafa8db019aeadef94ee58dc923e891e715bebdf10ba0ddaf06c8e5e30388f6c70182fced788ec568c5e122eccb2280a714f4ad09c0c3069ea30395c10199000501bc0139f71f8d230bcb07001a01bc019801020000000bcf2a9f09861fff94fb88a713998cc9ebb108dceeb8eaff06b38498cebb02f4a4e8a3d501dfafd895b37580ccd4ad3597c5e0c31ff4c3b9f50ad1c193a709a184cf9b08bee1b183038b81c58902eaa0bb8101ed80f69f019ba099a54f80a7b523f4c0bb15c5f3bd0ba4cee306cb88870389fe9b0183aa8978b88168e9ed22f8cf2280a714fbc909c3e7069ea30396cd0196000601c0018b1f8d230bcf06001a01c001910101000001070081000bd12aa109862084d5fdb0f9139cb3cb9daf08deaedcb0a106b4919989e502f4e4f4908b01dfd692bced7594df81b335a0d9dddd1ffa82d1eb0ad3abc5f909a2d0d18508c09cbd9d038bc5c5d702eadee9df01eda9dd81019bbaf6bb4f8df4ab23fad7e515c9cea30ba6c7bd06cc9999038ac2850183c0d778ccdf68fbf322fed12280a714ff9709c5b9069ea3039793019a000601ea01951f8d230bd106001a01ea018d01010000260604291a03100a1205010d0b010e0000001005210a05180c0a01013309070201010101122a000a01c3010bd52aa50986208fd882829d13a381ce81ab08e1afa3bae506b6ab9a80b902f5e58be8f701e0a3878be175bd83dbbf35b381d89120858181d70ad780ab9d09a5e8d4d908c392d5d1038ccdc6f302ebdbc79b01edfbaac5019bf0b0e74fa98e97248786b915d183ef0baab8f106cebbbd038bc9d90183edf378f69b699fff238ad52280a71586b309c8dd069ea303989f01d9db72853aa91f8d230bd50ba70aaf0983038101e701a5694d372321150f0b07050301131085010101b900230101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1439,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2928 0xeeb02000cbd2b85098614c0a2dda89b09a8ecf09df506eae0f4b889038dcefadfa701eec8fcecb17cfbc7beef38e6dad6e1228ab6b4870bae9291ad09f1d4e0a9098f93d09903a5f1cae3038586c5b301fd90f9d555000501b3014de7dad726ad9e89159ca4af0b8ee8b105bda8ef14000601b301a1e374c6b125c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b301ea0100060cd801c12b89098614c6ec89b1f709abeba796d906ecf9ade5fd038eceb7dcf301ef95bb84c57da3cfd7db38f8f5d6b52295ad80d30bb1e4aaf109f4eac39d099289e8cd03a6f8ebdf038683a2ef01fde28db950000601b60180d3e326b9c3fd15a38b9b0b92b0c505bf89db13000501b6018ccedf74c6b125cfc121e89f16c9a70f000701b601b5e302000601b601c521dd210cc106001a01b601e501000509f401dd02000cc72b8f098614d0da8bc0c109b0a8f9cbef06f09e83eaeb03908dd399a501f08898a8e37ddfdbfcfd39949e95f322a5def3c50bb79fd19709f9cb97cb0996bb8d9b03a8c3dd990387beaf8901fedbeb8f54000601b601a689b526cbfceb15ada5bd0b97dce305c1dafd13000601b601929974c6b125e1c721e89f16d4910e000801b601b501000601b601e321dd210cc706001a01b601dc01000502f001db02000cc92b91098614d3fee1c5af09b1e89588a106f1aaa0c1e50390cdb1d88b01f0aeb7b4ed7df3e089b3399dabd5dd22ab9a99eb0bb988ddf909fb9689850997f699b503a987add70387fcdde701ff84b58154000601ba01b2c5fb26d28fe515b0d8f30b99c0ed05c2cbb313000601ba01a8d774c6b125e7c921e89f16d7df0e000701ba01b7fb02000501ba013eed21dd210cc907001a01ba01da01000802f0010ed502000ccd2b95098614dac88dcf8b09b4e6cc818506f3c2d9efd90391cceed5d701f0faf5cd817e9be8a29f39afc6d5b122b690e6b70bbcdaf7bd09feabebf9099aecb1e903aa8eced30388f9bba301ffd5c8e555000601b601cbbf8726deb5d915b7bfdf0b9d898105c4ac1200060cb9018dd5d374c6b125f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001a01b601d401000509de01cd02000cd32b9b098614e4b68fddd509b9a49eb69b06f6e7aff4c703938c8a928901f1edd2f19f7ed7f4c7c139caef94ef22c6c2d9a90bc2969de30a838cc0a7099f9dd6b703abd9c08d038ab4c7bd0280cfa6bb54000601b701f0f4d926f0ee06000a109301c6fdc103000601b701998d74c6b12685d321e89f16e9e50e000701b701bad902000601b7019f21dd210cd306001a01b701cc0102030006109301000cd52b9d098614e7dae5e2c309bae3b9f2cd06f7f3cccbc10393cbe8d0ef01f293f1fda97eebf8d3f739d3fcd4d922cbfdffcf0bc3ffaac50a84d7b1e109a0d8e2d103ac9d90cb038af2f69b0280f7f0ad52000501b3014efdb19f26f781c108000901b301c7edf703000601b301afcb74c6b1268bd521e89f16edb30e000701b301bb9f02000601b301a921dd210cd506001a01b301c901000601b301db2ba3098614f1c8e7f18d09bfa18ca7e306fb98a2d0af03958b848da101f386cfa1c77fa884f99939efa5949722dcaff2c10bc9bad0eb0a89b8868f09a58a879f03ade88285038cae82b50281f1ce8350000601ae01a2e6f12789baaf07000901ae01cabf9903000501ae018ef38574c6b1269ddb21e89f16f89d0f000701ae01bcf102000601ae01c721dd210cdb06001a01ae01c10100050c8e010ce52bad098609c6dd95d5dd0780d5b283910397c9dcc79f01f4c5eaddf901808c99b7a73a9ce8d3a922f7d8b1ff0bd2c890d50a91aebdb109acb1c4a103b0ba94bb038ee5ec8b0283bcbfbd4c000501b1014fe195cf27a8999108000901b101cef1a703000501b1018fe3bb74c6b126bbe521e89f178aa30f000701b101bfcf02000501b1013ff921dd200ce507001a01b101b501000502df019d02000cf92bc1098609d5d5a8b1d1078bcfd0e8d5039cc78dbb9b01f7c4a1d6dd0181d4c2b3c33af7efd1cd23aea9b0fb0be4e390a90aa19babf509bb80bea503b5deb9a70393d5bfb70286d2a2b14f000a01ae01e5d6d503000901ae01d7d5c303000501ae0191c4a774e7eb26f7f921e89f17aeaf0f000701ae01c58b02000601ae01dd21dd200cf906001a01ae019c010005088e010cff2bc7098609da92fae6e7078ef4a6edc3039e86a8f7cd01f8b6fefafb018290ced8e53b9398918b23bedba3ed0bea9eb6cf0aa5fc80a309bfb1e2f303b7a9aae1039590cbd10287cc80874c000501b101050abe01f88fc303000901b101daa6e503000601b10187e1759dfd2789ff21e89f17b9990e000701b101c6dd02000501b10140fb21dd200cff07001a01b10195010100000e9102000d832bcb098609dd91b1dfcb07918ce09bb7039f85e5f59901f983bd938f0182b8d6f1d13ba5b390df23c9d1f0b90bedf0d0930aa991e39709c2a7fba703b8b0cbdd03968da98d02889d93eb55000a01b10184b5b703000a01b10187d102000601b101b4dd75c28927968321e89f17c0b50e000701b101c7e902000601b1018f21dd200d8306001a01b10190010200000e8f02000d852bcd098609ded0cd9bfd079298fcf2b1039fc5c4b3ff01f9a9dc9f990182ccdafe873baec0d0c923cf8d96df0befd9dcf50aaadcd4d109c3e387c103b8f49c9b0396cbd7eb0288c5dddd01969edd95468eabbd288ac8b162000901aa01dcf88703000501aa0192cb9b75d48f279c8521e89f17c4830f000701aa01c8af02000501aa01419921dd200d8507001901aa010e8e02000501aa01f302000d9d2be50986079fabd585e903a5c2b2a5c701fcf4d1b0910184bd8c938f3c9be2cec12490d4e2a70c85c6f68d0abddfa68909d5a899f903bf9fe283039cb888d3028cacd4b579fd83bb4d000501aa01aaf9e303000901aa01adce9f03000501aa0194d98377acd727e49d21e89f17efab0f000701aa01cef702000601aa019121dd1f0d9d06001a01aa01f201000501aa01ef02000da12be9098607a1c48eb3dd03a6c1efa39301fdc18fc8a50184e594abfb3cadfdce95249bcbaef30c89998fd10ac0f588fd09d89eb2ad03c0a782ff039db4e68f028cfde8997aa1f5974d000501aa01b6c5df03000901aa01af9dcb03000601aa0185ff77d0e327f0a121e89f17f6c70e000801aa018301000601aa01a521dd1f0da106001a01aa01ee010200000ded02000da32beb098607a2d0ab8ad703a781cde1f901fde7aed4af0184f998b8b13cb78b8dff24a186d5990c8b829cb30ac2bffab709d9d9bec703c0ead3bd039df394ed028da6b28b7ab4ae8553000501a101bcabdd03000901a101b085a103000501a101959cbd77e2e927f6a321e89f17fa950f000701a101d0c902000601a101af21dd1f0da306001a01a101ec01000503de010dad2bf5098603a9c0a69bf701ffa6ca90e10185ddacf6bf3ce4cecd9124bcaf94d70c948fdc9d0acab6b1d909e180fbc903c3bce5f303a0aafec3028ef1a3c57b90caab440005019b01d9a9d3030009019b01b48bcf030005019b01968cf378bd872894ad21e89f188c9b0f0007019b01d3a7020005019b0142e121dd1e0dad07001a019b01e101010000000db92c81098602818c84d99d0186d5c5c1833d9b9fcc8d24dd92fabb0c9f86a8e90ad3f7dab509e9e3c4e503c6d2c8e703a3a196f70290e4def17bff9fbf468eabbd26fc8dc74c000901a201b8f9d303000601a20193e779a9ab28b8b921e89f18a1ef0e000701a201d6cb02000601a2019d21dd1d0db906001a01a201d501010000010700810dd302000dbb2c8309860281b2a3e5a70186e9c9cdb93da4ad8bf724e2cea0e10ca0efb5cb0ad5c2cbef09eb9ed0ff03c79699a503a3dfc5d502918da8e37c91d8ad468eabbd2781f3c5138fc6850a82869b05b9e1a902ddd3930197aaa579bbb128bebb21e89f18a5bd0daecb06e1d303d79101ec8b7bd543a721dd1d0dbb0b9f0aaf0983038101e701a5694d372321150f0b07050301130dd2010201a500430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1439,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block20 (.nil))
      31 2579 0x2c1307012e01010e060301020c00000003111b0914581f031a0810030c081e000a03a401010700810000000bcf2a9709861fe8c2f7b09f138bc1e19cf908d6d889a4b706aec0cb89d302f29dade1bd01de91ced48b74ade693d534f1f4a09b1fddf8f9dd0ac9fdd39f099abe80b308bee1b1830388ea809102eaa0bb8101ebd999d76b91a2f948b9d8cd23db8bd313e198950aace88b058d81d502e9a8830182cd9174c6b122f8cf21e89f14fbc9018a000701b80196cd02000601b8018b1f8d220bcf06001a01b801a1010005098c010bd12a9909861fee8086e381138ee6b7a1e708d897a4e0e906afcce7e0cd02f2dd8ca0a301deb7ede09574c1eaa08b34fb81e0851fe3b4a0830acbe6e081099c88f1ed08c09cbd9d0389add0cf02eadee9df01ec81e3c96ba3dbe748c6959323e19ecd13e4cbcb0aaecc95058df28b02e9e69d0182e3cf74c6b122fed121e89f14ff970183000701e801979302000601e801951f8d220bd106001a01e8019d010100000606020219021106195421030e2e01070401120000002d0403150c0902191802011201010101102c000a12d8010bd52a9d09861ff8faa5c8c51395afe3abc308db95dbd9cd06b1e5a18ec102f3dcc99def01df84abf8a974e9f2b8f7358d9cdfd91feeaaeccf0acfb8f9c5099f9ed4e108c392d5d1038ab4f1cb02ebdbc79b01ecd2f7ad6bc8cdc348df8e9f23edc4c113ebb2b70ab294a9058fd2f702eae2d1018390cb74c6b1238ad521e89f1586b30183000701bb01989f02000601bb01a91f8d220bd506001a01bb019501010000108b02000bdb2aa309862089b1d3e0eb139f9de5ba8d08dfd3ae8ee306b589f793af02f59be4daa101dff7899cc775a5fede9935a8c59f971ffedcdfc10ad4f49feb09a3ffa98f08c7c3fa9f038bffe38502ed96d3b501edccd5836bfff88d4984c3f123fffdaf13f5ccd90ab7c0c70592a49902ec9d9f0183d48574c6b1239cdb21e89f15919d018c000701bc0199f102000501bc013ac71f8d220bdb07001901bc01108a02000501bc01f502000be72aaf098620aaa0b091b713b2f9e9d7a108e8ced2f98f06bbd3a39d8b02f89a9bd38501e1dcc3e583769e97a8dd35df969e93209fc0c5a50adfeaecb709adc0d1eb08d0a6c3bb038f95c5f902f08cebe901efc090af5a000501bc0149cfaf9524a4ef8b148a819d0ac299830597c6dd14000501bc0184daf974c6b123c0e721e89f15a6f10f000701bc019d9501ec8b72853b831f8d220be70e001a01bc01f40100050a8001df02000bf32abb098620cb8f8cc28313c6d5edf4b508f1c9f7e3bb06c29ccfa6e702fb98d2cbe901e3c1feadbf7796aff3a13695e79d8f20c0a4ab890aeae1b98309b781fac708d9898cd70392aba8ed02f383849d01f1b3cbdb5a000601b9019a9ab924c9e0e7149eb5e10accf1bf059ce9a113000501b90185e1ed74c6b123e4f321e89f15bcc50f000701b901a0b902000601b901bf1f8d220bf306001a01b901de01000505db010bfb2ac3098620e183ca8d8b13d3e8c687ed08f7c6e5d58306c6cdc282cf02fd97ccc78101e4dafadde777e6c0a4f936ba9d9cb720d691c4a10af285ec8b09bdadc0af08def5bdbf0394b9eae502f4fcbf9501f2d5f3a357000501b9014acc8cd124e2accf14ac83b90ad481e705a0aaf914000501b90186bbe574c6b123fcfb21e89f15cafd0f000701b901a2d102000501b9013be71f8d220bfb07001a01b901d101000601b901872acf09862181f2a6bdd713e7c4caa5810980c28abfaf06cd96ee8cab03809683bfe501e6c0b5a6a378ded8efbd36f0ee9bb320f6f5aa850afcfcb8d709c6eee98b08e7d886db0397cfcdd902f7f2d7c901f4c9aecf56000601b30196f7f525879eab14c0b7fd0adedaa305a5cdbd13000501b30187c2d974c6b124a18721e89f15e0d10f000701b301a5f502000601b301a31f8d220c8706001a01b301bd01010000000c8d2ad5098613f1b2ccb3cb0984ffdcf4c506d0bbc491990381d59efc9701e7b392cac1799ae594df378c96daf12187a79cf70b82b7defd09cbcfbdb908ec89aba903999abf9302f9ade3e301f5c38ca557000601b601bcadc72599d79914cad29f0ae486c105a89edf13000601b601869374c6b124b38d21e89f15ebbb0e000701b601a7c702000601b601c11f8d210c8d06001a01b601b301000502e901ad02000c912ad9098613f7fbf8bda70987fe93eda906d2d3fdbf8d0382d4dbf9e301e7ffd0e2d579c2edadcb379eb1dac521929de9c30b8689f8c109cee5a0ad08eeffc3dd039aa1e08f02faaac19f01f694a08954000601b301d5a6d325a5fd8d14d1b98b0ae7ced505a9ffcb13000601b301b38f74c6b124bf9121e89f15f2d70e000701b301a8d302000601b301d51f8d210c9106001a01b301ac010005078b010c972adf09861481e9facbf1098cbbe6a2bf06d5f8d3c3fb038493f7b69501e8f2ae86f379fef9d2ed37b9da9a8321a2cfdcb50b8bc59ee709d3c5f4db08f3b0e8ab039becd1c902fbe5cdb901f78dfddf51000501b6014bfadca525b8b5fb14dbd3ad0aecfaf305acd0ed14000501b60188f6c974c6b124d19721e89f15fdc10f000701b601aaa502000501b6013cf31f8d210c9707001a01b601a3010100000f9702000c9f2ae70986148efcd2dfa90992b8d4948706daa9c69fe3038692f1b1ad01ea8baab79b7acf8a84c537de9099ab21b8bcf5cd0b92e9d1ef09d9f1bac308f99d9993039dfb93c102fddf88b101f8b0a5a75a000601b601accebd25d181e314e9a1850af48b9b05b092c513000601b601d0c174c6b124e99f21e89f168bf90e000701b601acbd02000601b6019b21dd210c9f06001a01b6019601000501b6019102000ca32aeb09861495c5fee9850995b78b8ceb06dcc1ffcdd7038792aeaef901ead7e8cfaf7af7929db137f0ab98ff21c3b3c2990b96bbebb309dd879db708fc93b1c7039f82b4bd02fedbe5ed01f981b98b54000601b601c5c7c925dda7d714f087f10af7d3af05b1f3b113000501b60189fdbd74c6b124f5a321e89f1693950f000701b601adc902000601b601af21dd210ca306001a01b60190010200000f8502000cab2af3098614a2d8d6fcbd099bb3f8feb306e0f2f2a9bf038991a8aa9101ebf0e4ffd77bc7a2cf893894e198a721d9a0dbb10b9de09ebb09e3b2e39f0981ffe2af03a190f6b50380d5a0e501faa3e0d35a000501b6014cf7b9e125f5f3bf14fdd5c90afee3d705b5b58914000501b6018ad7b574c6b1258dab21e89f16a1cd0f000701b601afe102000601b601d721dd210cab06001901b6010f84010200000eff02000caf2af7098614a9a2838699099eb2aff79706e38babd7b3038a90e5a7dd01ecbda397eb7befaae7f538a6fc97fb21e497a7fd0ba1b2b7ff09e6c8c6930984f5fae303a29897b10381d1fea101faf4f4b701969edd954d90b2ed268299b31584bcb50b82abeb05b795f502ddd393018b84b174c6b12599af21e89f16a8e90daecb06e1d303b0ed01ec8b7bd53deb21dd210caf0b9f0aaf0983038101e701a5694d372321150f0b07050301130efe010201ba003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1439,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 164 0xeed0200050601e70100050601df0100050601db0100052301d70213010d031816171702011702060b070c0c0112050ed5020300000ecf1e00050601cb0100050601c30100050601b701000506019d010005060197010005060193020100000e8f0700050601f50100050601f10100050601ed0100050601e30100050601d7020100000dd502040d1f300c0a0101102705050501010110050dd302031e00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1439,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block22 (.nil))
      36 187 0x10c302150a020378110402010804010202020203011500065401af0100053401ab021e04011306210b0411070b1e140c0e1100051801a3023c1101140a0f02051a180d01050202021013000520019f02010000109702041b070f020c0c0f02040101011810080d0c1205020000108d2100050601f70100050601e10100050601d30100050601bf0100050601b50100050601af0100050601a5010005060199010005060193010005060187020100000f8102010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1439,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 164 0xeed0200050601e70100050601df0100050601dd0100051d01d7020b02451e1a0a07070e0703010c050ed5020300000ecf1800050601cb0100050601c30100050601b701000506019f010005060197010005060193020100000e8f0700050601f50100050601f10100050601ef0100050601e30100050601d7020100000dd502010204060118170118481c08050403110619040f050116050dd302032400430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block24 (.nil))
      36 185 0x10c50210020705010129070a081e390e020e1200051e01af0100053801ab0209040318070f011801170d0c180907091200063801a30204040a291265120102030118120609080701121500051e01a1020100001099021207031e122f012606030102070807011005020000108d1f00050601f70100050601e10100050601d30100050601bf0100050601b50100050601af0100050601a5010005060199010005060193010005060187020100000f8102010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block21 (.cons fangEightIntervalAt1327component_02Block23 (.nil)))
      18 1364 0x10f70200050601ef0201000010eb021e03010d0d18180c03020718090f0c0801010102140510e90203000010dd022700080ba5010b039501a729ef09861efafcc3b8f712c9e4a8bbe108b8e7e3eccf0698cc8dbecb02e8a2cbf9c501d894e0e2c3719d949b9d33bbe6a3d31ef0d6fbe50aa5c7d3f708fae4a3ab08a1c3bcfb02fea1b6b902e0c194a901e5add3ef019789d1ed4cb9f1a522e090cb14ecf0ad0af5fdf306b4b19f02fda2ab7f8bb97599a96680f52280a721e89f14b3b109a2ff069ea3038bd5018e000601be01c31f8d230ba706001a01be01f50101000010ed02000bab29f309861f85f6e29ebb12d0add4c5bd08bbe69ae5b3069ae4c6ecbf02e9a288f79101d8e19efad771c59cb48933ce81a3a71efbcdc8b10aa999edbb08fdfa869f08a4b9d5af02ffa8d7b502e1bdf1e501e5fee7d30197bf8c994cd4f7f122ecb6bf14f4a0d90af9ecc706b6d3c302fea99f7fb8b575c2e566a581228cab21e89f14bacd09a6a3069ea3038ce10198000601d701d71f8d230bab06001a01d701ec010200000126091910030401180e0901090a030101011218000b03a801ad29f509861f8bb3f1d19d12d3d2aacaab08bda5b6a1e5069bf0e3c3b902e9e1e7b5f701d987be86e171d9a0c0bf33d78ee3911f8188eed70aab82fa9d08ffc4f7d908a5f4e1c902ffeca7f302e1fca0c301e6a7b1c50197d9e9af4ce2bb9722f2c9b914f7f8ef0afbe3f106b7e4d502feecd97fcef375d7c366b7872292ad21e89f14be9b09a7f5069ea3038da7018e000601c301e11f8d230bad06001a01c301e7010100000107008110db02000bb329fb09861f9beb9fe9c312ddc0acd8f508c1e388d6fb069f95b9c8a702eba182f2a901d9fa9baaff7295ace5e133f2b7a2cf1f91bae1c90ab0bea0c30984a5cc8708aaa686970381b799ad02e3b7acdd01e7a18f9b0198aa80f14d8b8589238582a7158381b10b81c9ef06bb988b0380b787018092ad7695dd66ed9922a4b321e89f14c98509aceb069ea3038ef9019d000501e60138ff1f8d230bb307001a01e601da010200000e073306081b04032b0201020d0c0e00000005020303151412070316310d020b25000c03a201bf2a8709861fbcd9fc9a8f12f19cb0f68908cadeadc1a706a5dee5d28302ee9fb9eb8d01dbdfd5f3bb738dc5b0a534a988a1cb1fb29ec7ad0abbb4ed8f098de6f4e308b388cfb30384ccfca102e6adc59101e994cac70199caaff54ddc98ed23a9f483159992b50b8d95eb06c1fef70383cbe3018199a177929167d9bd22c8bf21e89f14ded909b6d7069ea303929d01d9db728539bb1f8d230bbf019b001a01b801c1010005039e010bc92a9109861fd88bc997f91381d3df8eaf08d29ab6efa106ab9bf584e502f0de92a58b01dd9ef1afed73f1d9eeb334d6cbe0dd1fcdc786eb0ac4c2acf90995ddac8508bab08cb503879f8ed702e8e5aee701eadfbc816ad9f8af4894a2fb23c8d2e513d6fdf30aa7bbed058ab0b302ddd393018289d768b3db22e6c921e89f14f0df0183000701e60194fb02000601e601ed1f8d220bc906001a01e601ad010100003b0b010118160a10130517011404070e0301120000000404010e071901010e213f0701030e2a000a01bf010bcb2a9309861fddc8d8cadb1384f8b5939d08d3d9d2abd306aca891dbdf02f19df0e3f101ddc590bbf77485ddfae934dfd9a0c71fd382ad910ac6abb9db0997a89dbf08bbeb98cf0387e2df9502e9a3ddc501eb8885f36aecb19d48a0dfc123cee5df13dab1a90aa99ff7058ba0e902e8abcf0182a09574c6b122eccb21e89f14f4ad0daecb06e1d30395c101ec8b728539f71f8d220bcb0b9f0aaf0983038101e701a5694d372321150f0b070503011310a9010101b5001b0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1433,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2341 0x11040219150f1d020201012708010111030103011415000807a201d702000cd32b95098614d9aa9fa99309b49eeba9fd06f38e8ab8b10391b4f98dff01f0ecc8d5997e94a6888739ac91a6c922b48ab0df0bbc83baf509fddfdad1099f9dd6b703a9f59e9b038ab4c7bd01ffc6abdd54000601ba01f0f4d926dc8eb107000a01ba01828702000601ba01cd9b7488972685d321d69916e9e50e000701ba01bad902000601ba019f21cb210cd306001a01ba01d6010203000704a101d502000cd52b97098614dccd94ec9509b5dda0dfdb06f499dca4870391f4b5cac901f192d3acdf7ea89fbc8139b599f8af22b9c2e1e90bbdebcba309ffa9dfe709a0d8e2d103aab8cacd038af2f69b01ffeedffb540005049c014efdb19f26e29e8708000901b501c4f28103000501b5018de3cd748897268bd521d69916edb30f000701b501bb9f02000601b501a921cb210cd506001a01b501d401000505e301cd02000cdb2b9d098614e6b5f5b59b09ba98c180f506f7bcd1e7890393b2eb80a701f284f3b3b17ee48bd7ef39d0b3ede122c9ebf5870bc3a3fcad0a8487efa909a58a879f03ac82cfe3038cae82b50280e7fcd574dde79b5800050a9301f4cd8903000901b201c7c1ef03000501b2018ea6e3748897269ddb21d69916f89d0f000701b201bcf102000601b201c721cb210cdb06001a01b201cc01000505df010ce52ba7098614f6e4c184a509c1d0cc8dcb06fcf6eb81b70395f099af9901f3c3a8e98f7fc7eadbd139fddf86df22e585eab90bccacce930a8bfa899709acb1c4a103aed3addd038ee5ec8b0282b281eb75b9d2a555000501b501939bb703000901b501cbf1d103000501b5018f96dd74889726bbe521d699178aa30f000701b501bfcf02000501b5013ff921cb210ce507001a01b501bf01000805db010ea702000cf92bbb098609d0c0e2a6f70787eb9db693039aeaf68cfd01f6c093d4cb01818fa8e3953ad8b5b8db239bb9d59d0bdebdf1df0a9bdebcf309bb80bea503b3f4e9d10393d5bfb70285c68c9750000a01c701d0b89303000901c701d4d19503000501c70190f6d174e7eb26f7f921d69917aeaf0f000701c701c58b02000601c701dd21cb200cf906001a01c701a6010200001e03020a091119210318270402040e14000705ed010e9f02000cff2bc1098609d4fc82c891078b8e92f995039ca9abc2db01f7b2b3db9d0181cb94ff833af3cfae8d23abe2e8bb0be3f6a2e90aa0bcccb509bfb1e2f303b5beeee7039590cbd10286bfa8f150000a01b101e2e79503000901b101d7a18303000601b101b9e7759dfd2789ff21d69917b9990e000701b101c6dd02000501b10140fb21cb200cff07001a01b1019e010200000e9b02000d832bc5098609d7f8edb3cd078da5b6d0c1039da8a4bbef01f7fec98aa90181f387e6f73b85e0d1d923b6d3cacf0be7c6c3c50aa3d0d6e109c2a7fba703b6c5c7cb03968da98d02879091ad55000a01ae01ef86c103000a01ae0180f702000601ae01e6cb75c28927968321d69917c0b50e000701ae01c7e902000601ae018f21cb200d8306001a01ae019a01000606ff01852bc7098609d9b7a2e9ab078eb188bc97039de7e0f8b901f8a4d3e1ef018287819af13b8ee9a3bf23bc8bfbd90be9aed3f30aa59adbf709c3e387c103b788f3fd0396cbd7eb0287b8c5cb4b000501af010509a201f5969703000901af01d9f0f103000501af0191fcfd75d48f279c8521d69917c4830f000701af01c8af02000501af01419921cb200d8507001901af010e9701010000010700810dfd02000d9d2bdf0986079bbcdec89f03a3e1b6cfb101fbedd3fcb70183f6b28aa93bfbd0f98723fdb0c8d10bff90989b0ab89399ff09d5a899f903bdb188d5039cb888d3028b9db8b30195cec5d345e8f5eb28bed29f61000901d701e4b0a903000601d70189d577acd727e49d21d69917efab0e000701d701cef702000601d7019121cb1f0d9d06001a01d701fc01020000191d0724120401191404020a07040101100000000b031b02181814020101200d021203020102122c000a07ca010da12be30986079dd4829fcb03a4e0afc8c501fcb9e9abc301849ea4f29d3c8de29cd32488a1aae50c82e0b8f70abba7a4ab09d89eb2ad03beb7e1b9039db4e68f028beea0ef79e0d4e14a000501a701a284d903000901a701af9dcb03000601a701b6b977d0e327f0a121d69917f6c70e000801a7018301000601a701a521cb1f0da106001a01a701f701000603ec01a32be50986079edfd48ba103a59fec858f01fcdff483890184b29ea6973c96eaeeb9248dd9dbef0c84c8c9a50abcf1a9c109d9d9bec703befb8deb039df394ed028c96d58d79f383e349000501a401a7e7cb03000901a401b085a103000501a40194cceb77e2e927f6a321d69917fa950f000701a401d0c902000601a401af21cb1f0da306001a01a401f5010100000deb02000dad2bef098603a7dd9ab48101fe9ea9b8e7018595fda9f93cc49687b724a8f3d1a10c8dd19b8b0ac4e3c3af09e180fbc903c1cbebe503a0aafec3028de0daa37aceeeed4d000501a101c4d68503000901a101b48bcf03000501a10195bce578bd872894ad21d699188c9b0f000701a101d3a702000501a10142e121cb1e0dad07001a01a101ea01020000000db92bfb098603aada859fbd028082e9c68b01868dd5e1d53cfac9f29b24c9c5f7dd0c98c1fd9f0ace9fe2b309e9e3c4e503c4dff69103a3a196f7028fd393d77bbd88f94a0005019b01e7a7b1030009019b01b8f9d3030006019b01c39179a9ab28b8b921d69918a1ef0e0007019b01d6cb020006019b019d21cb1e0db906001a019b01dd010006019b01bb2bfd09860280a8f49dd10186a1cf95cf3d83d2c48124cefea8e70c9aaa8dcd0acfe9e7c909eb9ed0ff03c5a3a2c303a3dfc5d5028ffbc7f57bcfb7fb45e8f5eb26ed8aa3450009019501b9e1a903000501950196d9c379bbb128bebb21d69918a5bd0f0007019501d791020006019501a721cb1d0dbb06001a019501db0100050195010dc52c870986018785ae99b13db0fddcff24ea989e990ca3b2dfb30ad7dc81b709f2c68e8103c7f480bd03a697afab0291c5cd8b7caba38545e8f5eb2789f8dd1385abe309fcd9fd05bde7d702dc98c50197c9bd7a95cf28dcc521d69918b7c30daecb06de8503d9ef01eb8d7b9343d921cb1c0dc50b990aaf0983038101e701a5694d372321150f0b07050301130dd10101019200350101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1433,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block27 (.nil))
      33 2674 0x108102000be72aa909862098ffe38ac113a8ccd586a708e3f4a6d4a906b899c7828d02f6d1b7c6e301e0e487ddd575df8a92cb35c2bee5c5208ea5d6c30ada8cc7c109a8c1c3ad08d0a6c3bb038dc0c18f02f08cebe901eec0a7895b000501d40149cfaf952491c08d148a819d0ac299830594e4cb14000501d40184948f74889723c0e721d69915a6f10f000701d4019d9502000601d401831f8d220be706001901d4011080010200003b0802131e2306041d13030e0502050110170008038e01eb02000bf32ab5098620b9dcfaa8d513bc9e9698b308eceae796dd06bedfb2889102f9cea2b29f01e2c8c7eaf976d6e2caa735f8f2d0a920aef7fcff0ae4fda9d509b1fde2b108d9898cd70390d4cbbb02f383849d01f0b2e0bd5a000601bc019a9ab924b69e91149eb5e10accf1bf059a84a713000601bc019abb74889723e4f321d69915bcc50e000701bc01a0b902000601bc01bf1f8d220bf306001a01bc01ea010005038e01dd02000bfb2abd098620cfc5df928d13c9a9eca4bb08f2e4bcedd506c38df9b6e902fbcc94a4c701e3e0f2c99177a6c89a8f369d9597c120c4d9c1a70aec9deb8d09b8a5f78908def5bdbf0392e1fd8302f4fcbf9501f1d4b1b55a000501d2014acc8cd124cedce914ac83b90ad481e7059dc48f14000501d20185f48374889723fcfb21d69915cafd0f000701d201a2d102000501d2013be71f8d220bfb07001a01d201dc010200001d43060f040302180e06010201190e14000712c2010fc902000c872ac9098620f0a2f6b0a113dcfbadb6c708fbdafdb08906c9d3e4bced02fec8ff908301e5c5b2d6b5789ea0d1eb36d3c982a520e5abe7e30af78ecda109c1e2968d08e7d886db0395f687af02f7f2d7c901f3c6eae95b000601bc0196f7f524f3baed14c0b7fd0adedaa305a2e3eb13000501bc0186faaf74889724a18721d69915e0d10f000701bc01a5f502000601bc01a31f8d220c8706001a01bc01c801000501bc01bf02000c8d2acf09862180d1c1ffab13e6e48dffcd0980969dd1a306ccf6d9ffef038087b4c5e101e6b7d2dd8778da8cedd936eee2f7d720f5d4fb810afcc6feab09c6c0a5cf08ec89aba90397c08cc502f9ade3e301f4c087c35a000601b601bcadc72585e9ef14cad29f0ae486c105a5b3d913000601b601bdc574889724b38d21d69915ebbb0e000701b601a7c702000601b601c11f8d220c8d06001a01b601be01000501b601b902000c912ad3098613eda9f985d109839388bcdf06cf8dfdd79b038186adbef501e783e88c937981ffd5cd3780f49ba32180c5dd950b80979f8709c9d4affb08eeffc3dd0398c6e5a902faaac19f01f590efff54000601b601d5a6d32592899b14d1b98b0ae7ced505a793cd13000501b60187eaa974889724bf9121d69915f2d70f000701b601a8d302000601b601d521cb210c9106001a01b601b8010200000faf02000c972ad9098613f792d9ced70987cea8ddf906d2b0f39a9d0382c4e2f4d301e7f68892e579bdebf1bb379c8e90d52190eef0b30b85cfd09109ceb2bfbd08f3b0e8ab039a90eabf02fbe5cdb901f68a8cd95a000501b3014bfadca525a4b89d14dbd3ad0aecfaf305a9e3bb14000501b30188adbf74889724d19721d69915fdc10f000701b301aaa502000501b3013cf321cb210c9707001a01b301ae0100050cd9010c9f2ae1098614849eafdadf098dc7feb4f106d6dfbac8f50384c2d4e6fb01e98eb2f0fd7a8dd1c1a337c0b0d7ed21a6d0b4db0b8cf091c909d4dad49508f99d9993039c9e9c8702fddf88b101f7abddd151000601b701accebd25bcf6f514e9a1850af48b9b05ada3a313000601b701878774889724e99f21d699168bf90e000701b701acbd02000601b7019b21cb210c9f06001a01b701a101000a02ea01a32ae50986148ae49ae0e30990c4e9a0ad06d8f6dea0a10385c1cde08f01e9dac8a0897ab5c4a99737d2c1fbb921b1c196ef0b90c0b2a509d7eedec108fc93b1c7039da4f4eb02fedbe5ed01f7fcc68d50000601b301c5c7c925c996a114f087f10af7d3af05af839713000501b30189b3eb74889724f5a321d6991693950f000701b301adc902000601b301af21cb210ca306001a01b3019b01000602ea01ab2aed09861497eff0eceb0996bebef7a506dda5a5cef90387bfbfd2b701eaf2f2fea17b85a9f8ff37f6e4c2d121c7a2db970b97e0f3dd09de96f3990981ffe2af039fb2a6b30380d5a0e501f99e978550000501b7014cf7b9e125e1d4f914fdd5c90afee3d705b2c2ff14000601b7018db3748897258dab21d69916a1cd0e000701b701afe102000601b701d721cb210cab06001a01b7018f0101000001070081000caf2af10986149eb5dbf2ef0999bba9e2e106dfbcc9a6a50388beb8cbcb01ebbf88adad7bad9ce0f33888f5e69d21d293bdab0b9bb194b909e1aafdc50984f5fae303a0b8ff970381d1fea101f9eeffc15b000601b30190b2ed25edf4a51584bcb50b82abeb05b4a2f313000501b3018aba977488972599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001901b3010f8902000601b301bd2aff098614b5aa92c7fd09a3f09fdaf306e78e8697ff038bfadff3d101edc9d392977cb8eeccc938c8b2a2e721f89e94f10ba88a86fb09ecb1a1df098f93d09903a490b5f5038586c5b301fc89ed9350000501b3014de7dad72698e1ff159ca4af0b8ee8b105bab2c914000501b3018bd6f574889725c3bd21d69916c28b0f000701b301b4d702000601b301b121cb210cbd06001a01b301f501000601b301c12b83098614bbeffdce8109a6ed8ac6af06e9a5a9efab038cf9d8ece501ee95e8c1a37ce0e1b4bd38dac3c6b322838ef7850babdaa7d709efc5ac8b099289e8cd03a5978ed9038683a2ef01fcdad5cf50000601b30180d3e326a581ab07000901b301bc92bd03000601b30183d974889725cfc121d69916c9a70e000701b301b5e302000601b301c521cb210cc106001a01b301ef01010000000cc72b89098614c5d8de978709aba8aae7c906ecc89fb2ad038eb88ea2c301ef8888c7f57d9ccdd0ab38f5ddbbe52293b88aa30bb192d8e109f4a3bbcd0996bb8d9b03a6e193ef0387beaf8901fdd3f2a957000601b601a689b526b7b0ad07000901b601bee2ab03000601b601c6ef74889725e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b601e7010100000ee502000cc92b8b098614c8fbd3da8909ace6e09da706edd3f19e83038ef7cadf8d01efae939fbb7db0c784a538fee68dcb2298f0bbad0bb2fae98f09f5edc0e30997f699b503a7a4c0a10387fcdde701fdfca6c75a000601b601b2c5fb26bdc08307000901b601bfd2a503000501b6018cdda174889725e7c921d69916d7df0f000701b601b7fb02000501b6013eed21cb210cc907001a01b601e4010200000edf02000ccd2b8f098614cfc1bee08d09afe3cb88e306efeb94f5af038ff6c3d8a101effaa8cec77dd8b9ec993990f7b19722a3e19dc10bb6cb89eb09f981cb8f099aecb1e903a8ab99850388f9bba301fecd8f830195cec5d34ecbbf8726c9dfaf1385abe309fcd9fd05c1b29902dc98c5018d8a8574889725f3cd21d69916defb0daecb06de8503b98701eb8d7b933f8121cb210ccd0b990aaf0983038101e701a5694d372321150f0b07050301130ede010201b9003f0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1433,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xef10200050601e90100050601e70100050601e10100051f01d902073f12080201041305110708040d0e050ed71400053701d50100050601cd0100050601c10100050601a70100052501a102071f110414090305030201190a0b020d0a01010114050e9f020300000e9b020100000e992600050601fd0100051e01f9021319061123090201013e04040101010110050200000df71900050601ed0100050601df0100050601dd020100000dd302010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1433,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block29 (.nil))
      36 175 0x10bd0200050601b90100050601b10100050601ad0100052101a502051a3f0204020126020501010d0b0101100510a30203000010990201000010832200051f01ed020f021f041212190501310c0506020e050feb1400052101df0100052101cb0214090431280a1807110b01080201010110050fc9020300000fc11c00050601b90100050601b10100050601a301000506019d010005060191020100000f8b020100000ef702010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1433,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block28 (.nil))
      23 2115 0xb9f29e109861ed4d0d7d5c912b2e3ce99df08aeada3c5f10690f6c4ddf502e4e4b6c1fb01d689878dfd7090f7c4a332fc87e4ed1ecab7efdb0a98e7fac908efd88995089bd78c9302fac8838702dec7d9b101e391ced101969edd954bdb9a9b22b58bf514d387930ae8bacd06afecd702f9ca957dee8774c6b165b8dd21e89f21d69914a4f9099cb7069ea30389bd0190000601d4019b1f8d230b9f06001a01d4019501010000070203142a5e210316021a1204010e14000704ce01118302000ba729e909861eeab9bcbf8112bfefa4a5e708b4a6f99ce90695a58c8ccd02e6e2a8b4a301d7a1b1ec9570e0dd948b33a0aaac851ee099b4830aa088bc8108f6809ded08a1c3bcfb02fcd5b4cf02e0c194a901e4b39fc9019789d1ed4c918ac322cdcacd14e1dffb0af093e506b4b19f02fbd6ed7ec7cf7599a96680f52280a721d69914b3b109a2ff069ea3038bd50193000601bb01c31f8d230ba706001901bb0111820200050f80010bab29ed09861ef5adeef3dd12c6b58fabeb08b7a3e488a50697bcafe3f902e7e1a1adb701d7edc79ba17188cffbff33b2bbcfd11eeb8a96970aa3d8dcdd08f994a89908a4b9d5af02fddc8db302e1bdf1e501e58488850197bf8c994cac82d722d9e9f914e98caf0af480b106b6d3c302fcdd997ef4b375c2e566a581228cab21d69914bacd09a6a3069ea3038ce1018f000601bb01d71f8d230bab06001a01bb01f901010000000bad29ef09861efae8888e8b12c9d884eeed08b8e299be830698c881cfcf02e8a0ddea8101d893d1f2e7719cc9aff933bbc4a1b71ef0c2c7a10aa5c0ed8b08fadeadaf08a5f4e1c902fe9fb9e502e1fca0c301e5acbca30197d9e9af4cb9bee122dff9cf14ece2c90af5f6d706b7e4d502fda0af7f8ae575d7c366b7872292ad21d69914be9b09a7f5069ea3038da70195000601d801e11f8d230bad06001a01d801f5010100004305182d03051002011815010101140202011218000808f901e902000bb329f509861f8b96d3dd9512d3c0e5b7f308bd9db9df9d069beaf792d102e9df939fdf01d985f1f9b971d8b5cbe733d6de96e91f80ebdabf0aaaf99e9508ffbcbcf108aaa6869702ffe9befb02e3b7acdd01e6a5d8fd0198aa80f14ce1f2ff22f2a8d114f7e5970afbd9c906bb988b02fee9f17fcdfb7695dd66ed9922a4b321d69914c98509aceb069ea3038ef901d9db728538ff1f8d230bb3019e001a01bb01e801000501bb01cf02000bbf2a8109861fabf3eafba912e792a6c9ff08c693faa1d106a2b0e298d502ecdbfe8b9b01daeab286dd72d08e83c3348d9281cd1fa1be80fb0ab5ea80a90988f8dbf508b388cfb30382fdc9a702e6adc59101e89892b169c593ff47d5f49d239786d513c5fce50a9ec7bb0583a5c372000508f70180d4a767d9bd22c8bf21d69914ded90f000701bb01929d02000601bb01bb1f8d220bbf06001a01bb01ce01000501bb01bb02000bc92a8b09861fc796e8ff8f12f7c0f2998908cdcc85aea706a7eafbb38302ef99acba8d01dca8e7bcbb73b3ed87a534babd9acb1fbcd7f6ad0abef2d28f0990eaf5e308bab08cb50385cea7a102e8e5aee701e9e297c76aa0ff894894a2fb23b5d58313d6fdf30aa7bbed0587d5a502e7edb50181c4a174889722e6c921d69914f0df0186000701bb0194fb02000601bb01ed1f8d220bc906001a01bb01ba01000501bb01b702000bcb2a8d09861fccd18299bd12fae3e7dc8b08cf8abae48506a8f6cd9ed902efd8e8f6d701dccef2948173c7e6bb9f34c3c5ecb11fc290a7b70ac0dae2bd0992b4faf908bbeb98cf038691d3d302e9a3ddc501ea8acbe56ab3ae8b48a0dfc123bbe4d913dab1a90aa99ff70588c59f02e8abcf0181dad374889722eccb21d69914f4ad0186000701bb0195c102000501bb0139f71f8d220bcb07001a01bb01b601000501bb01af02000bcf2a9109861fd7c5b4ce991381a9d2e28f08d287a5cfc106ab8df0f68502f0d7e1efeb01dd9b87c38d73efd9a39334d5d78ffd1fcd8189cb0ac4ab83990995c985a508bee1b183038798acb702eaa0bb8101eadbb4a16ad88c8f48b9d8cd23c8848513e198950aace88b058aa59302e9a883018287b774889722f8cf21d69914fbc90186000701bb0196cd02000601bb018b1f8d220bcf06001a01bb01ae010005038a01ab02000bd12a9309861fdcffcde8c71384ccc8a59108d3c5db859f06ac99c2e1db02f1979eacb501ddc1929ad37483d2d78d34dedfe1e31fd2b9bad50ac69393c70997938abb08c09cbd9d0387dbd8e902eadee9df01eb83e8bf6aeabb9148c6959323ce93db13e4cbcb0aaecc95058b958d02e9e69d01829de974889722fed121d69914ff970186000701cf01979302000601cf01951f8d220bd106001a01cf01aa010200000f15080418060d1d300e09020c12000702fc0110a302000bd52a9709861fe7f4809da3138b92b3ab9508d6c2c5f0db06aeb0e6b98702f29697a5c901de8da7c9df74abc5bf8134f0f185af1fddaa9ce90ac9e3b4a3099aa794e708c392d5d10388e2b1cd02ebdbc79b01ebd4d0fb6b8f999548df8e9f23dab38713ebb2b70ab294a9058cf58102eae2d10182cacd748897238ad521d6991586b30187000701bc01989f02000601bc01a91f8d220bd506001a01bc01a201020000109702000bdb2a9d09861ff8a2cbecad1394fb93f49b08dafde691f506b1d3dbfc8902f3d4ccdba701deffc7d0b174e7b1daef358c8afae11fedd3b0870acf9be5ad099f85a4a908c7c3fa9f038aacb6e302ed96d3b501eccdedd50195cec5d34984c3f123ece28913f5ccd90ab7c0c7058fc4ef02dc98c501838de3748897239cdb21d69915919d0daecb06de850399f101eb8d72853ac71f8d220bdb0b990aaf0983038101e701a5694d372321150f0b07050301131096010201bf002b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1433,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xef10200050601e90100050601e70100050601e10100053801d90204010401090f01280811061f0b1c030110050ed71600051701d70219170911480e0a07060405030c050ed51200052d01cf0100050601c10100050601a70100052101a10215040601161a04180d1f15160202010110050e9f020300000e9b020100000e992200050601fd0100051c01f9020c0903041430040a0304132d08080e050200000df71700050601ed0100050601df0100050601dd020100000dd302010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1433,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block32 (.nil))
      36 173 0x10bd0200050601b90100050601b10100050601ad0100052301a502110406191503140411072405070607040701120510a30203000010990201000010832400051d01ed020b011a220c021808101802170c050feb1200051f01df0100051f01cb0202040219040a1f040371054203060e050fc9020300000fc11a00050601bb0100050601b10100050601a501000506019d010005060191020100000f8b020100000ef702010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block34 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block19 (.cons hcut01 (.cons fangEightIntervalAt1327component_02Block5 (.cons fangEightIntervalAt1327component_02Block3 (.cons fangEightIntervalAt1327component_02Block1 (.cons fangEightIntervalAt1327component_02Block12 (.cons fangEightIntervalAt1327component_02Block11 (.cons fangEightIntervalAt1327component_02Block26 (.cons fangEightIntervalAt1327component_02Block25 (.nil))))))))))
      22 1142 0x10f70200050601ef0201000010eb0224050402190a0c0111081105010130150301120510e90203000010dd0225000c09a70108069c01d10201030007069201bd02000bb32a8909861fc2dba6dbd912f4e9fdd0cf08ccb096998106a6f8d4c5c502eee5b288ab01dc89d19ecd73a3c2f7d334b38793bd1fb89df28b0abdb4d0d9098fc5c4e508aaa6869703859796f702e3b7acdd01e9c18de10198aa80f14deb84cb23b0d3c5159d98c30b8fa59d06bb988b038495e50181b1f77695dd66ed9922a4b32292ad14c98509aceb069ea3038ef90193000501bf0138ff1f8d230bb307001a01bf01bc01000501bf01a502000bbf2a9509861fe3f2f9e1fd1388dec987cb08d5b6cfe0c506adca98ad9902f1e7c5a09701ddf1a9c6c1749cf198df34ea9c96f11fd9aac0f70ac8b8eafd099992d9b908b388cfb30388b0f39302e6adc59101ebb6f8a50199caaff54ebcfdb723d5f39915b3c58f0b9affd106c1fef70387aeb90182ba9377929167d9bd22c8bf2292ad14ded909b6d7069ea303929d0193000601bf01bb1f8d230bbf06001a01bf01a401000501bf019102000bc92a9f09861fffc6d4a79b1399aab2cadd08dcfbffdc9306b38e90ee9f02f4a9aac9b101dfb2b392b7758282b4a9359898af871ff4f582d10ad1d1d69b09a192ffff08bab08cb5038b86aad502e8e5aee701ed83e6b3019ad081e34f81a29123f4f89f15c694f90ba4e0a706c7d4d1038a82ff0183abd577f9e768b3db22e6c92292ad14f0df09bef1069ea30394fb0193000601bf01ed1f8d230bc906001a01bf019001020000108d02000bcb2aa1098620858acce8a1139cd394bec708debd89a88906b49bdc94ed02f4e9d8b88301dfd981eeb575969fb9eb35a1b19aa51ffab78fe30ad3bd85a109a2dfee8d08bbeb98cf038bcacfaf02e9a3ddc501edace2e9019aeadef94f8ef6a323fb92ed15c9f1db0ba6da8506c8e5e3038ac78d0183c2af788ec568c5e122eccb2292ad14f4ad09c0c3069ea30395c10199000501d50139f71f8d230bcb07001a01d5018c0102000004060403121b1b600e0903090f310e140007038001108502000bcf2aa50986209092bdeaad13a3a4d8a69b08e1bf9cbff506b6b6f2e28902f5eab495a701e0a69fa6b175bed9c4ef35b3e2f0e12085bbaa870ad793e3ad09a5f9caa908bee1b183038cd398e302eaa0bb8101edfedbd5019ba099a54faa9ec72487c88915d1ab9f0baacdc106cb8887038bcfa90183efe378b88168e9ed22f8cf2292ad14fbc909c3e7069ea30396cd0194000601bc018b1f8d230bcf06001a01bc018401020000000bd12aa709862095d6b6abb313a6cdba9a8508e380a68beb06b7c4be88d702f6aae283f901e0ccee82af75d2f6cab135bcfbdbff208afdb7990ad8ff92b309a7c6b8b708c09cbd9d038d97bdbd02eadee9df01eea7d88b019bbaf6bb4fb7f2d9248de2d715d588810bacc79f06cc9999038c93b7018486bd78ccdf68fbf322fed12292ad14ff9709c5b9069ea303979301d9db72853a951f8d230bd10bad0aaf0983038101e701a5694d372321150f0b07050301131081010101bf00290101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1429,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2233 0xedb02000cd52b93098614d599b49da109b2aebad38f06f1dde6df8b0390e4e8f18501f0bcbef7837dfb8ed6dd39a0d8909322ad9ba3a50bb9deb6b709fbe0d3eb09a0d8e2d103a9a09bf9038af2f69b01ff93aaaf73fd93a159000501b501d4b18b03000901b501c2f4dd03000601b501b0f973dedb268bd521ca9516edb30e000701b501bb9f02000601b501a921bf210cd506001a01b501da01000508da01d302000cdb2b99098614defed3e2cf09b6e88ee78106f4ffc6cbc50392a2daa2ab01f1aeb694cd7eb6e5c1d339bbe8a9bd22bdbecc8b0bbf94eed90a80bd8ae509a58a879f03aae9d8f7038cae82b502808c9be174b48ccf5800050aa301e6d9c503000901e001c5c30200060ed0018df3f773dedb269ddb21ca9516f89d0f000701e001bcf102000601e001c721bf210cdb06001a01e001d2010200000b01011602186c1b09180a05100f0102100000000603020a0d031809571e110118180217102a000a08ce010ce52ba3098614efa7b380f109be9dc5ddbf06fab7e6aafb0394df979f9501f2eca7c5f37f9aa0f3ed39e983a98322d8cee5b50bc89aa1e70a88acbbdb09acb1c4a103adb9bec9038ee5ec8b0281d5d8df758fd6f155000501b101859cfb03000901b101c9f1ed03000501b1018ee3c973dedb26bbe521ca95178aa30f000701b101bfcf02000501b1013ff921bf210ce507001a01b101c501000502df01ad02000cf92bb7098609cd88b3cabb0785a8a5e9e70399d89198e901f5e88aa8bf0180e197d8a13ac3b9a88f238eef98890bdaa588830a988b9dc709bb80bea503b2d989ed0393d5bfb70284e8d2db4f000a01ae01c2a3e703000901ae01d2ce02000608ed0190c2ed74e7eb26f7f921ca9517aeaf0f000701ae01c58b02000601ae01dd21bf200cf906001a01ae01ac0100050bbf010cff2bbd098609d1c287dead0788ca85d6a1039b9682ca8f01f6da81c68901819ceec3973adec9c1b9239f92c0ef0bdfdbc0a50a9ce7d4c109bfb1e2f303b4a2c6eb039590cbd10285e1c48d4c000a01b101d4cca103000901b101d59d9703000601b10185eb759dfd2789ff21ca9517b9990e000701b101c6dd02000501b10140fb21bf200cff07001a01b101a5010100000ea102000d832bc1098609d4bdeac0f9078ae0c5c99d039c94ce95d301f7a5fbd9e50181c4d38abb3af0d4a7d523a9ffb1b30be3aabb910a9ffacebd09c2a7fba703b5a8efbf03968da98d0286b28fd955000a01b501e0e79d03000901b501d6fcbb03000601b501b2bf75c28927968321ca9517c0b50e000701b501c7e902000601b5018f21bf200d8306001a01b501a00102030006068e010e9f02000d852bc3098609d5fbdbf29f078bebe5c2db039cd3f3fbb501f7cbf8e3d30181d8c5ae8d3af9d9dae323afb5e9d50be591f8c70aa1c48bbb09c3e387c103b5ec83e90396cbd7eb0286dab5bf50000901ab0127e6f4db04000901ab01d7ec8d03000501ab0191c8e975d48f279c8521ca9517c4830f000701ab01c8af02000501ab01419921bf200d8507001a01ab019e010200000e8302000d9d2bdb09860798f2e4f4c303a2cbb9c0cd01fb93d5d9fb0183c7a0d9e53be69ac08b23f0c38ced0bfaebd9cf0ab4b5e7a309d5a899f903bc91f7e1039cb888d3028abdfb870195998ba745cffcdf28b096c35c000901d301e2a7e503000501d30193d4e177acd727e49d21ca9517efab0f000701d301cef702000601d3019121bf1f0d9d06001901d3010e820102000015020106243101011a1405070507050110000000012406090e09105a1d0134020c070e29000b01db01a12bdf0986079b89a4e7bf03a3ca858c9101fbdfcfedd70183ef85a1893bf8a5a6a723fbaffdb10bfebad4bb0ab7c8e19f09d89eb2ad03bd98a0b5039db4e68f028b8ec6d379b594bd49000501db0194aed503000901db01af9dcb03000601db0181b577d0e327f0a121ca9517f6c70e000801db018301000601db01a521bf1f0da106001a01db01fd01010000290409110118100805130c0c18020c01040612000000080b0302020d0c182904010107120e05051206011430000a06b6010da32be10986079c94c4e0fd03a489aaf1f301fc85ccf7c5018482f7c4db3c81aad9b52480e6b5d30c80a291f10ab9929e9d09d9d9bec703bddbb4df039df394ed028bb6ecb979c7bcf74a000501ae019a8fbf03000901ae01b085a103000501ae019497df77e2e927f6a321ca9517fa950f000701ae01d0c902000601ae01af21bf1f0da306001a01ae01fb01010000010700810df102000dad2beb098607a1cce4c0b303a6c5e7eedd01fdc3bea8eb0184e6b2f6f53caec5d8fb249bf6cefd0c89a7c4ff0ac181cf9309e180fbc903c0ab9ab103a0aafec3028d80a9b77aa3879957000501a401b6f3d103000901a401b48bcf03000501a4019587b178bd872894ad21ca95188c9b0f000701a401d3a702000501a40142e121bf1f0dad07001a01a401f0010200000de502000db92bf7098603a9c1cad1a901ffa7ace3ff0185dde0cce13ce4e68bcf24bcbda0c90c9494b5c30acababd8709e9e3c4e503c3be94ad03a3a196f7028ef28c9b7b90f9f54d000501a101d9b8cd03000901a101b8f9d303000601a1018dad79a9ab28b8b921ca9518a1ef0e000701a101d6cb02000601a1019d21bf1e0db906001a01a101e401020000000dbb2bf9098603aa80f0b78b01ffcda9eded0185f1d2f0b33cedebbedd24c1f3d8eb0c95fbf2f90acc83fa8509eb9ed0ff03c481a8d703a3dfc5d5028f9ab2817ba3a2af4a0005019501df99b7030009019501b9e1a903000501950196a3d779bbb128bebb21ca9518a5bd0f0007019501d791020006019501a721bf1e0dbb06001a019501e10100050195010dc52c8309860186d58ea2cd3d9b86bea324dd83f2950c9f81a6870ad3f3aafb09f2c68e8103c6d18ea903a697afab0290e3eeff7bfeecd145cffcdf26fbfdc912fec4f709f991e905bde7d702db9c91019793a97a95cf28dcc521ca9518b7c30daecb06dbd103d9ef01eab97ae743d921bf1c0dc50b950aaf0983038101e701a5694d372321150f0b07050301130dd70101019200310101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1429,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block35 (.nil))
      37 2965 0x1070081000bdb2a9909861fecedf19ed9138e8eddc5cf08d7efb6948106afafc9ecc502f2cfe7b1ab01deaff19dcd74bdd3d8d334f98ee2bd1fe2a2bb8b0acbb693d9099bdecbe508c7c3fa9f03899fc3f702ed96d3b501ebf9a8e15c000601bc0184c3f123dffac513f5ccd90ab7c0c7058ddad313000501bc0182def773dedb239cdb21ca9515919d0f000701bc0199f102000501bc013ac71f8d220bdb07001a01bc019f01010000108902000be72aa50986208dbfafdb9d13a1d99cd0ab08e0e2debbe506b5f389c5b902f5cbca93f701e093dfd8e175b581aebf35afaf95912082e98cd70ad6a3849d09a597b9d908d0a6c3bb038cb2bdf302f08cebe901edeb8bc560000501bc0149cfaf952484cbb9148a819d0ac299830592f8bf14000501bc0183e4f373dedb23c0e721ca9515a6f10f000701bc019d9502000601bc01831f8d220be706001901bc01108802000501bc01f302000bf32ab1098620ae90ee97e113b5a3dbdb8708e9d686e3c906bcb6c99ead02f8c7acf6c301e1f7ce93f576acaf84ab35e5cfc7e520a3afdea30ae18ff4e109aed0a7cd08d9898cd7038fc5b7ef02f383849d01efdceea95a000601bc019a9ab924a99cad149eb5e10accf1bf059896ab13000501bc0184eaef73dedb23e4f321ca9515bcc50f000701bc01a0b902000601bc01bf1f8d220bf306001a01bc01f201000501bc01e502000bfb2ab9098620c3f1ed95b913c2aadb8cef08efcdcca8e106c0e3c984a502fac4c48dcb01e38fc2bbad76fbf892f33689e5949d20b989bfab0ae8adeab909b4f69bc508def5bdbf0391d2899702f4fcbf9501f0fe85c15a000501bc014acc8cd124c1d2a514ac83b90ad481e7059bd4f314000501bc0185c49773dedb23fcfb21ca9515cafd0f000701bc01a2d102000501bc013be71f8d220bfb07001a01bc01e401000501bc01d102000c872ac5098620e4c3abd1fd13d5f59a97cb08f8c0f4d0c506c7a788dd9902fdc0a6f09701e4f3b0f6c177f3a5e8df36c085c6f120d9d090f70af39adafd09beaf89b908e7d886db0394e5839302f7f2d7c901f2efe8a55a000601bc0196f7f524e6a39914c0b7fd0adedaa305a0f2df13000501bc0186ca9373dedb24a18721ca9515e0d10f000701bc01a5f502000601bc01a321bf220c8706001a01bc01d001000508c701c702000c8d2acb098620f4ec8af09f13dfdab9dcf908fcfac8e4b706cac8e8c9d302fefe98a1bd01e5e5a8948b78aefcd3d536db95e09b20e9f3b9dd0af8d1939f09c38bc0b308ec89aba90396aec09102f9ade3e301f3e8d9d75a000601b901bcadc724f8cbd314cad29f0ae486c105a3c1d513000601b9018d9173dedb24b38d21ca9515ebbb0e000701b901a7c702000601b901c121bf220c8d06001a01b901c601000602ef01912acf098620ffdccaaf8b13e69df9b5ed08fff6abc78306ccdfa8bccf02fffce3ed8101e6b1a2a7e778d6e19af936eda0c6b720f4e0aaa10afca08e8b09c69ebaaf08eeffc3dd0397b4e8e502faaac19f01f4b9a5a356000601b601d5a6d32584e6cf14d1b98b0ae7ced505a5a0f913000601b601b9e573dedb24bf9121ca9515f2d70e000701b601a8d302000601b601d521bf220c9106001a01b601bf010005049c01b702000c972ad5098613f08398fb9b0984afffdaf506d08188a9890381bad59ea701e7a399c5b17992b885ef3788b0dfe1218583d3870b81d6c6ad09cafaf1a908f3b0e8ab0398fea5e302fbe5cdb901f5b296d554000501b3014bfadca525978f8914dbd3ad0aecfaf305a7efef14000501b30187fce373dedb24d19721ca9515fdc10f000701b301aaa502000501b3013cf321bf210c9707001a01b301b601000609f4019f2add098613fd8a98ad83098aa7c5a08d06d4ae888f810383b7ecb5af01e8bb8dece979e28194b737acc6ac99219addb48f0b88f4bc8509d1a0e5a108f99d9993039b8af78b02fddf88b101f6d3aded50000601b301accebd25afc58114e9a1850af48b9b05abaeb713000501b30188d68b73dedb24e99f21ca95168bf90f000701b301acbd02000601b3019b21bf210c9f06001a01b301a901000609f401a32ae109861483cdd885f7098da3a882d906d6c4c881fd0384b6b880f301e9878880c57a89e5dbdb37bed192b521a5caa4d30b8cc3b6f109d4b3df9d08fc93b1c7039c919fdf02fedbe5ed01f7a3f9b950000601b601c5c7c925bbdffd14f087f10af7d3af05ad8ddb13000601b60182df73dedb24f5a321ca951693950e000701b601adc902000601b601af21bf210ca306001a01b601a3010100000f9702000cab2ae909861490d4d7b7df09939aedc7f106daf1c7e7f50386b3cf97fb01ea9efca7fd7ad9aeeaa337e2e6deed21bba485db0b93e1acc909dad9d3950981ffe2af039e9df1870380d5a0e501f8c590d15a000501b6014cf7b9e125d495f514fdd5c90afee3d705b0cca314000501b60189dc8773dedb258dab21ca9516a1cd0f000701b601afe102000601b601d721bf210cab06001a01b60196010200000f9102000caf2aed09861497989790d3099696d0aabd06dd8887daf10387b29ae3bf01eaeaf6bbd97b8193b1c737f4f1c58921c690f69f0b97b0a7b509ddeccd910984f5fae3039fa499db0381d1fea101f995dc9d5a000601b60190b2ed25e0b0f11584bcb50b82abeb05b2abc713000501b6018a88db73dedb2599af21ca9516a8e90f000701b601b0ed02000501b6013deb21bf210caf07001901b6010f9002000501b601fd02000cbd2afb098614ae84b687e909a0c7ea83c706e4d6e7ada3038aeda3abed01ecf4e280db7c8cb3ab8538b497aaeb21ec8e808d0ba484d5af09e8eef883098f93d09903a2faa881038586c5b301fbafe4e754000501b6014de7dad7268b8fa308000901b601b8b98503000601b601a58173dedb25c3bd21ca9516c28b0e000701b601b4d702000601b601b121bf210cbd06001a01b601fc01000501b601f702000cc12aff098614b4c7f5e0dd09a3c3cce69306e6eda7a09f038bebeef7b101edc0dc94b77cb497f2a938c6a2918721f6faf0d10ba7d3d09b09ec81f1ff099289e8cd03a480d0d5038683a2ef01fc80b0b354000601b60180d3e32697aa9f07000901b601ba98a903000501b6018bd1d573dedb25cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001a01b601f6010200000eef02000cc72b85098614bead95a68b09a7fda0fa8506ea8f878cd9038da9e0a8d701eeb2d3b2817cefeedd9f38e1b2aab122879e99b70bad8a88bd09f0dea8f90996bb8d9b03a5ca8dd30387beaf8901fcf9a1e55a000601b301a689b526a9d2d907000901b301bce79f03000601b30194d373dedb25e1c721ca9516d4910e000801b301b501000601b301e321bf210cc706001a01b301ee01020000000cc92b87098614c1cef592c509a9bb92abab06eb9aa78697038de9868eb901eed8d0bbef7d83e180f138eab7ddbf228cd4d1d90baef1c5f309f2a7e5f70997f699b503a68da1fd0387fcdde701fda1c7cb0195998ba74eb2c5fb26afe09764000901b201bdd6f103000601b201aafd73dedb25e7c921ca9516d7df0e000701b201b7fb02000501b2013eed21bf210cc907001a01b201eb01000601b201cd2b8b098614c892b4ebb909acb6f58df706edb0e6f993038ee7d1d9fd01efa4cacfcb7dabc5c89538fcc2c3db2297c1c29d0bb2c0c0df09f5badff3099aecb1e903a793cad10388f9bba301fdf2939773b3f1b954000501b201bbfb9303000901b201bfb69503000501b2018cd7d173dedb25f3cd21ca9516defb0f000701b201b98702000601b2018121bf210ccd06001a01b201e501000501b2010cd32b91098614d1f7d4b0e709b0f0c9a1e906f0d2c6e5cd0390a5c38ba301f096c1ed957de79cb38b3997d2dd8522a7e4eb830bb7f6f98109fa9796ed099f9dd6b703a8dd87cf038ab4c7bd01feeb84c973eaeae745cffcdf26cea3cd12fec4f709f991e905c2858b02db9c91018d9acf73dedb2685d321ca9516e9e50daecb06dbd103bad901eab97ae73f9f21bf210cd30b950aaf0983038101e701a5694d372321150f0b07050301130edd010101af00470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1429,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block36 (.nil))
      21 2044 0x481304010c0c130518090b010302060903010313000903ac01119f02000b9f29dd09861ec9d6b8f08512ac9aa2908308abaeeccd8d068ede8bb08102e3e4f9c4af01d5bcc8f5e96fe8efabb732e9ece5991ebfc1a38f0a9595e18508ecc2a6a1089bd78c9302f9c0e28b02dec7d9b101e2c0baed01969edd954bc093cf22a8e68114cbd6e70ae4cbf906afecd702f8c3a17dc18b74c6b165b8dd21e89f21ca9514a4f9099cb7069ea30389bd0193000601be019b1f8d230b9f06001a01be019e01020000118d02000ba729e509861edfb7b7eddd12b9a1a1c1eb08b1a6b292a506938b8b95f902e5e290dbb701d6d4bd9da170b8b8b9ff338e82b1d11ed59b84970a9cb3d6dd08f2e89a9908a1c3bcfb02fbcdb3b302e0c194a901e3e1d285019789d1ed4bf5f0d722c19bf914daaaaf0aeca2b106b4b19f02facf997e9ab37599a96680f52280a721ca9514b3b109a2ff069ea3038bd501d9db728538c31f8d230ba701a4001a01ed018c01020000190104181719082814010302090b0114000503bd0116010218130301010328031a1301010f080301011415000b03a501ab29e909861eeaa7f7acc912bfe4e19adf08b4a294f4f10695a1cb88f502e6e0dca6fb01d7a0b7b0fd70e09d81a333a08d97ed1ee087f4db0aa082d1c908f5fb949508a4b9d5af02fcd3dc8702e1bdf1e501e4b29dd10197bf8c994c90df9b22cdb6f514e1d4930af08dcd06b6d3c302fbd5957ec78775c2e566a581228cab21ca9514bacd0185000701be018ce102000601be01d71f8d230bab06001901be01118302000504e101ff02000bad29eb09861eefe0978bff12c386c1879908b5e086a6970696aceb82b302e7a0828cdd01d7c6b4baeb70f48fa4f533a992cafb1ee5beacfd0aa1ea8eff08f7c4d19308a5f4e1c902fd96f0b102e1fca0c301e4dac3b70197d9e9af4c9e96bd22d3c4b314e5a9850af2839b06b7e4d502fc98937eddb175d7c366b7872292ad21ca9514be9b0189000701e7018da702000601e701e11f8d230bad06001a01e701fe01020000260a100701150227090e020403030e000000220d17021701130517012d02010e09021028000a0adc010bb329f109861f8088f6aaa112ccebe0ccc708ba99daba890699cecaeeed02e8ddf3be8301d8b8abd8b571afe68feb33c4a2e4a51ef5e1d5e30aa7a0c7a108fca1888d08aaa6869702fee0adaf02e3b7acdd01e5d3b4e90198aa80f14cc6bca322e5eced14f0a7db0af7e48506bb988b02fde18d7fa0af7695dd66ed9922a4b321ca9514c9850186000701bc018ef902000501bc0138ff1f8d230bb307001a01bc01f10101000001070081000bbf29fd09861fa0dab4e6e512e0b69fd7a308c38d82e1ed06a0928ac7e102ebd9d6a0cf01da9c9a93c972a793e5d733fac396f91f96a8a7af0ab28db7e50985d9f68108b388cfb30381f3a7ab02e6adc59101e7c597cd699fb9a347d5f49d238abde113c5fce50a9ec7bb0581bfd702e5b6b30180a6ab73dedb22c8bf21ca9514ded9018d000701bb01929d02000601bb01bb1f8d220bbf06001a01bb01d70101000010c302000bc92a8709861fbbf3d3c3f312f0defef5c508cac2b9d8ab06a5caaaa79702ee96939db901dbda8bc4ef738acf97f134a7de96bf1fb1b8c0d90abb92eaf3098dc9a6f708bab08cb50384c38cfd02e8e5aee701e98ed4cb69fb83c54894a2fb23a9819713d6fdf30aa7bbed0585edf102e7edb5018195fd73dedb22e6c921ca9514f0df018c000701d70194fb02000601d701ed1f8d220bc906001a01d701c20102000016050403021817011813050b1b0a0e0401030102141a0008039001bf02000bcb2a8909861fc1abf3a3a912f480dee1ff08cc80ab89d106a6d5caa0d502eed5b9839b01dc8088cedd739ec1bbc334b0e3c9cd1fb6eef8fb0abcfaa8a9098f92e3f508bbeb98cf038586a1a702e9a3ddc501e9b6fab16a8dabff48a0dfc123af8ed513dab1a90aa99ff70586ddc302e8abcf0181aca773dedb22eccb21ca9514f4ad0186000701bb0195c102000501bb0139f71f8d220bcb07001a01bb01be010005039001b702000bcf2a8d09861fcc9cb2e29512fac49ebaf308cefc8dec9d06a8ec8a93d102efd484cedf01dccc82e2b973c6a682e734c2eeafe91fc1dbe9bf0ac0c9a3950992a5ddf108bee1b18303868cc9fb02eaa0bb8101ea87c5fd6ab1fcf348b9d8cd23bba9d113e198950aace88b0588bce702e9a8830181d8fb73dedb22f8cf21ca9514fbc90186000701d50196cd02000601d5018b1f8d220bcf06001a01d501b6010200001b04051107080f011811041b17010a0d01011218000702fc0110b302000bd12a8f09861fd1d4d2c1cb12fde5fea7ad08d0b9ff9dc306a9f7aa8d8f02f093aab4c101dcf1ffeca773da98a6b934cbf3e2f71fc792a1e10ac2b0e0cb0993ef9aef08c09cbd9d0386cfdea502eadee9df01eaafebe36ac4a5ad48c6959323c1b78f13e4cbcb0aaecc950589acb902e9e69d0181efa573dedb22fed121ca9514ff970187000701bc01979302000601bc01951f8d220bd106001a01bc01b20102000010ab02000bd52a9309861fdcc59280b71384a9be80a108d3b5e2808f06ac8dea808b02f191f6808501ddbdfa80837481fceddd34ddfec9931fd1ff92a50ac5ffdbb709978294eb08c392d5d10387d686f902ebdbc79b01eb80b7af0195998ba748df8e9f23cdd28b13ebb2b70ab294a9058b8bdd02db9c9101829bf973dedb238ad521ca951586b30daecb06dbd103989f01eab972853aa91f8d220bd50b950aaf0983038101e701a5694d372321150f0b070503011310aa010201bf00270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1429,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xef90200050601ef0100050601ed0100050601e70100050601df0100050601dd0100050601d50100051e01c7021d0b14150b0f120202010130010d040810050200000eaf1900050601a70100050601a301000506019f020100000e830700055101ff0204021939060201010202191101050d0104050102141700051601fd020e07190218090f1008300a030b010e050200000df30213060110083f0502010d2a0b07010e050df1020300000de53000050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1429,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block38 (.nil))
      36 152 0x10c50200052301c1020116011a1613040201180e03090c03050201120510bf1800051b01b90100051b01b502121f011107151a0132170a0510b30203000010ad1600050601a102010000108b0700050601f50100050601e70100050601d30100050601c90100050601c10100050601b70100050601ab0100050601a5010005060199020100000f93020100000eff02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1429,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xef90200050601f10100050601ed0100050601e70100050601df0100050601dd0100050601d50100052201c7020e0202040101010a0e140413051601013009070914050200000eaf1d00050601a70100050601a3020100000ea10213051305181814041106121609010e050e9f020300000e852000055501ff021104031b310b0607071f0a0907090e1100051e01fd020607030102010101010114041811076f080130090f0116050200000df302060501260b1814180418040d0301030110050df1020300000de53a00050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1429,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block40 (.nil))
      36 158 0x10c50200052101c102310f0801280701180711050508030202100510bf1600052301b90100052301b50217010a210401061213020101012f04120301120510b30203000010ad1e00050601a102010000108b0700050601f50100050601e70100050601d30100050601c90100050601c10100050601b90100050601ab0100050601a5010005060199020100000f93020100000eff02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block37 (.cons fangEightIntervalAt1327component_02Block39 (.cons fangEightIntervalAt1327component_02Block41 (.nil))))
      17 483 0x11af02470155030102020207120809100e010113000801a801010101121d011602060d023201050b050311001201a8010c08040c0e1602121e06280b0b02010210000c01a801f5020a0402010a250b087b02012a0501090707021215000501a601db0226100212050125040402012021060101100510d9020318001c01910111af02070e0a0b0c131d011818020a020306021300063b01a1021e052b0616020f020502220403090c0802011205119f02030000118f02010000118502720319020e04060e0a1701200c0405143500051e0111810201000010f3020402290601181104030a250d01010902100502000010d9020122001201010a2b011708331a30130104020a070104010e000000010f060318141c101d030c0902020e21000a01c2010b9929d709861eb9add9d1e312a2b582cad508a6f598b99b068bbcabc3c702e2a788938901d4cad1d89f6fad98c0c132cedccbef1eaf9dfaa90a8fdfa8e308e7e5efa70897a5e7c502f7f7a58d02dd8ccd9701e1c7c9bb0195cec5d34b97ede92296bdc714c0d8910adeeb8f06acb9a102f6faa77cfe8d7488976582cb21d69921ca95149a8f0997c1069ea30387eb01d9db728537fd1f8d230b990b950aaf0983038101e701a5694d372321150f0b070503011311ad010101b800090101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2606 0xeef02000cc92b85098614bdf8c5eee309a7e5abb2ad06e9fdc1faa1038da1e3e68f01eeadef8a897cedadff9738e0a0c5b92286c6dcef0bacecf4a509f0c4f8c10997f699b503a5c1d2eb0387fcdde701fcf4988d72fad0e359000501b201a8f0a103000901b201bcd99703000601b20191eb73c9fd25e7c921c49316d7df0e000701b201b7fb02000501b2013eed21b9210cc907001a01b201ee01000605fc01cd2b89098614c4baeff18f09aae0ca90c106ec93cffb85038ea098daeb01eef9dbd08d7d958bb69338f2a88cfd2291b1d4cb0bb0bb9c9909f3d7aaa5099aecb1e903a6c7e3b70388f9bba301fdc4d5a1739f9b8f54000501dc01b5898503000901dc01beb89303000501dc018cbeb773c9fd25f3cd21c49316defb0f000701dc01b98702000601dc018121b9210ccd06001a01dc01e9010100004305460209060301020e220313060e0000000c0b320b011c020104011008161b0e26000a149e010cd32b8f098614ce9eaef4d109af99b89ddf06efb4e4fc9b038fdde889f501efebbeb9937dd0d7c8cd398db3b8a322a1d288950bb5f0d88709f8b2f4fb099f9dd6b703a890fca9038ab4c7bd01febdb0ff73d68ad155000501b501c7ae9b03000a01b50186cd02000601b50181a973c9fd2685d321c49316e9e50e000701b501bad902000601b5019f21b9210cd306001a01b501e101000505ce01df02000cd52b91098614d1bfc3f5e709b0d787cce906f0bfebfccd03909d82c4a301f091b4dc957de4c6a48b3996b79c8522a787c4830bb7d7ec8109f9fc8ded09a0d8e2d103a8d484cf038af2f69b01fee5cfc973e8afe758000501b901cdbacd03000901b901c1f68b03000601b90197cf73c9fd268bd521c49316edb30e000701b901bb9f02000601b901a921b9210cd506001a01b901de01000811aa010ed702000cdb2b97098614dba382f9a909b58ff5da8706f3e180fde30391dad1f3ad01f18397c59b7ea092b6c539b1c2c7ab22b7a7f7cd0bbd8da7ef09fed7d8c309a58a879f03aa9d9dc1038cae82b501ffdeaba7749f9fa959000501b201dfdfe303000901b201c4c4c503000501b2018ddac173c9fd269ddb21c49316f89d0f000701b201bcf102000601b201c721b9210cdb06001a01b201d60100050491010ce52ba1098614ebc8ebff9709bcc482c5b906f998a3ffdd039496d6979301f2c0e6f4a57f83bbfffb39ded5ba9522d2b3a2f30bc6918bd10a86c5d4fd09acb1c4a103acecc6ff038ee5ec8b0281a7c49974fad99755000509b501fe9ddd03000901ae01c8f1fb03000501ae018ec9ff73c9fd26bbe521c493178aa30f000701ae01bfcf02000501ae013ff921b9210ce507001a01ae01c9010005048d010cf92bb5098609cbac9c9c9d078486ea83d103998edededf01f5bc85d2b90180ca8f92e73ab8fb9fe92388c9f9bf0bd898d3950a96a1cdf109bb80bea503b28b99fb0393d5bfb70284b9f5fd4c000a01b101bb99d103000901b101d1cce703000601b101a8fb74e7eb26f7f921c49317aeaf0e000701b101c58b02000601b101dd21b9200cf906001a01b101af010100000ea902000cff2bbb098609cfe58aa9bb0787a7ff84e7039accae8de901f6ade8bbbf018185dba5a13ad486cb8f2398eaad890bddce8f830a9afd98c709bfb1e2f303b3d4b2ed039590cbd10285b2d1db55000a01ae01cdbee703000901ae01d49b02000606d60190ebed759dfd2789ff21c49317b9990f000701ae01c6dd02000501ae0140fb21b9200cff07001a01ae01a801000606d601832bbf098609d2e0a987cf0789be8d85cb039bcae382c501f6f9d581c30181adb8dc9d3ae68e92d323a3d5a4e50be19cb6f70a9e8fcaab09c2a7fba703b4dac3b903968da98d0286838eef4b000a01ae01d9d7cb03000901ae01d5fa9d03000601ae0198b975c28927968321c49317c0b50e000701ae01c7e902000601ae018f21b9200d8306001a01ae01a301000601ae01852bc1098609d49df8b6d9078ac99485fd039c89fdbcf301f79fcba4c50181c1a7b7db3aef91f6b523a98ae0d30be383caf10a9fd8e39d09c3e387c103b59dcbdf0396cbd7eb0286abadb94b000901a80127dfe3fd04000901a801d6e9db03000501a80191aedf75d48f279c8521c49317c4830f000701a801c8af02000501a801419921b9200d8507001a01a801a101000601a8019d2bd909860797cde88ad503a280baf99b01fae6d6c8dd0183afd881c33bdbbfa3cd23ea8caefb0bf8d9baa90ab2c78df509d5a899f903bbc2afa7039cb888d3028a8e9cb145000a01a801a8f8d503000901a801e1a3c303000601a801baa777acd727e49d21c49317efab0e000701a801cef702000601a8019121b91f0d9d06001a01a8018501000603f901a12bdd09860799e3f68bb903a2feefedf701fbb2c38ee10183d7b5b8bf3bedc6eb9123f4f7a6d70bfca7e29d0ab5d9bfd909d89eb2ad03bcc8bff3039db4e68f028aded9c50194feae9145c3c09928b59151000a01aa01e382bf03000601aa01e6f377d0e327f0a121c49317f6c70e000801aa018301000601aa01a521b91f0da106001901aa010e8102000503f201ff02000da32bdf0986079aeefd8beb03a3be8aa8a501fbd8b9b1e30183eba493fd3bf6cacef323faace2c50bfe8ef6970ab7a2d8cb09d9d9bec703bd8bc899039df394ed028b86f88f79b1d9c14d000501a70193a3b903000901a701b085a103000501a70193fd9977e2e927f6a321c49317fa950f000701a701d0c902000601a701af21b91f0da306001a01a701fe01020000000dad2be9098607a0a6a08de503a5fa8ecc8b01fd9688e0ed0184cecdddb33ca3ddc1dd2495b88deb0c8792d9f90abf90d58509e180fbc903bfdaf1d703a0aafec3028cd091817a8d93af50000501a101b082b703000901a101b48bcf03000501a10194ecd778bd872894ad21c493188c9b0f000701a101d3a702000501a10142e121b91f0dad07001a01a101f301010000000db92bf5098603a8f5adaa9f01fef9ceb2f90185c5e682a73cd9f498a924b5f8f4ff0c91fdd1d50ac8c7eab109e9e3c4e503c2eda3bb03a3a196f7028ec1c8bd7afaf2b34a000501a401d2c19b03000901a401b8f9d303000501a40195f2bb79a9ab28b8b921c49318a1ef0f000701a401d6cb02000601a4019d21b91e0db906001a01a401e7010100000de502000dbb2bf7098603a9b4c7e4cd01ff9fc4d5fb0185d9d4dde53ce2f7fc8b24bbaeb0ed0c93e4e5cf0aca9183a309eb9ed0ff03c3b0abe103a3dfc5d5028ee9e7877b8d97c94d0005019e01d8a181030009019e01b9e1a9030006019e0188e179bbb128bebb21c49318a5bd0e0007019e01d791020006019e01a721b91e0dbb06001a019e01e4010200000ddb02000dc52c8109860280dd9485850186bcfea79b3d908aeef524d6b9dc930c9ce8c9b10ad1feffdd09f2c68e8103c5ffd59f03a697afab0290b2fff97be8d1b745c3c09926f4ffff12fb91c109f7addf05bde7d702daddf70196f89f7a95cf28dcc521c49318b7c30daecb06dab703d9ef01ea8f7ad143d921b91d0dc50b930aaf0983038101e701a5694d372321150f0b07050301130dda010200000107008101a700390101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block43 (.nil))
      30 2386 0x108d02000be72aa309862087df9683cb139e9fc0b5ad08df99faafc306b4dfeae78f02f588d3bac101dfebcbd6a7759ffcfcb935a5e7acf71ffd8ae7e10ad4aea2cb09a3c2b4ef08d0a6c3bb038bebbca502f08cebe901edc0bde35b000501d60149cfaf9523fe918f148a819d0ac29983059282b914000501d60183cda573c9fd23c0e721c49315a6f10f000701d6019d9502000601d601831f8d220be706001901d601108c010200000b0a0203041445011a1501130201010102170009069c010ff702000bf32aaf098620a8aae88fa713b1e6bebcb108e88bd6c9ff06bba294e9bb02f883f298d501e1cf91a8b3769795a1ad35dbfe83c3209dcbcef50adf999aa709acf9ca9b08d9898cd7038efdee8902f383849d01efb1f59f5b000601bc019a9ab924a2dbbb149eb5e10accf1bf05979fad13000501bc0184d38973c9fd23e4f321c49315bcc50f000701bc01a0b902000601bc01bf1f8d220bf306001a01bc01f601000501bc01e902000bfb2ab7098620be87f4978f13beeb92c18908ee829486a706bfceb0eb8302fa80dc828d01e2e6eab4bb76e6d08fa536808d92cb20b3a1bead0ae6b5ea8f09b39eade308def5bdbf03918a8fa102f4fcbf9501f0d2efc75a000501bc014acc8cd124bb8d8314ac83b90ad481e7059adda514000501bc0185aca173c9fd23fcfb21c49315cafd0f000701bc01a2d102000501bc013be71f8d220bfb07001a01bc01e801000501bc01d502000c872ac3098620ded3c6a2eb13d2b290c88d08f6f3f0a0e306c690daedaf02fcfbfae0a101e4cab086c777dde8b49936b6a3e99720d3e2a5c10af1a0e1eb09bcd5c38f08e7d886db03949cc18502f7f2d7c901f2c4a7835a000601bc0196f7f524dfd7af14c0b7fd0adedaa3059ffa9913000601bc01b28573c9fd24a18721c49315e0d10e000701bc01a5f502000601bc01a321b9220c8706001a01bc01d401000507c301cb02000c8d2ac9098620eef9afa8d913dc95cfcbcf08fbacdeae8106c9b1efeec502feb9ca8fab01e5bc92efcd7899b4c6d336d1af94bd20e482d98b0af6d69dd909c1b18de508ec89aba90395e5d9f702f9ade3e301f3bd82e15a000601e701bcadc724f1fcc514cad29f0ae486c105a2c8d313000501e70186f4f773c9fd24b38d21c49315ebbb0f000701e701a7c702000601e701c121b9220c8d06001a01e701ca010200001704491703180a090203070507060e000000050e013418120302101c0301110302020101122a000a0ceb010c912acd098620f9e7f5accd13e2d7f9cdfb08fea7fd8c9506cbc7fdefa902ffb7ff848701e687ffb5d178c191fdcf36e3b6dc8120eeedd0e70afaa4c5cd09c4c3bfc908eeffc3dd0396ebeac302faaac19f01f48dbff557000601b701d5a6d324fe95a914d1b98b0ae7ced505a4a7cf13000601b701a1c373c9fd24bf9121c49315f2d70e000701b701a8d302000601b701d521b9220c9106001a01b701c3010103000809f501972ad3098613ecbbb8d1bd0982e0eb99b306cee992f0bf0380f5ceb39101e6f9e29ed778fcde908936fec287a720ff8e84b10affda81bb09c99f8a9f08f3b0e8ab0398b583b502fbe5cdb901f5869bd350000501b3014bfadca52590babf14dbd3ad0aecfaf305a6f68914000501b30187e4b573c9fd24d19721c49315fdc10f000701b301aaa502000501b3013cf321b9210c9707001a01b301b901000509f4010c9f2adb098613f9c08cd6950988d7a8d5db06d395aef2870382f2b89cc901e891bbaadf79cc98fe8137a2d196af2194e3f3e90b86f6d1a309cfc3ede708f99d9993039ac1a4cd02fddf88b101f6a795fb51000601b601accebd25a8ec8714e9a1850af48b9b05aab48113000601b601bdcd73c9fd24e99f21c493168bf90e000701b601acbd02000601b6019b21b9210c9f06001a01b601ad010100000fa702000ca32adf0986148082b6d8c1098bd2c7b3ef06d5abbcf2eb0383f0ed91a501e8dda7f0e379f3f6b4fd37b4d8ddf3219fceebc50b8ac4f99709d2d69fcb08fc93b1c7039bc7b59902fedbe5ed01f6f7d38f5a000601b601c5c7c925b584eb14f087f10af7d3af05ac92fd13000501b60188ea9973c9fd24f5a321c4931693950f000701b601adc902000601b601af21b9210ca306001a01b601a601000501b6019b02000cab2ae70986148d878add990991c984f09706d9d7d8f4b30385edd6fadd01e9f580fceb7ac3b1a2f537d8e7ecfb21b5a4dafd0b91e1c8ff09d8fb83930981ffe2af039dd3d6b10380d5a0e501f898cdb754000501b6014cf7b9e125cdb6b314fdd5c90afee3d705afd0f514000601b601c3b173c9fd258dab21c49316a1cd0e000701b601afe102000601b601d721b9210cab06001a01b6019a010200000f9502000caf2aeb09861493c9b4dfc50994c4a3ceab06dbede6f5970386ec8befb901eac0edc2ef7aeb8ed9f137eaefb4bf21c08fd2d90b95aff0f309dc8db4f70984f5fae3039ed9e6fd0381d1fea101f8e98acb5a000601b30190b2ed25d9cf9707000901b301b1aff103000501b30189effd73c9fd2599af21c49316a8e90f000701b301b0ed02000501b3013deb21b9210caf07001901b3010f9401020000000cbd2af9098614aab1c7e7df099ef3cf97f106e3bb97f7f5038aa6c587fb01eccaa9b7fd7bf695daa338aa89eeed21e685f5db0ba281fcc909e78de395098f93d09903a2afa187038586c5b301fb82e0d158000501b6014de7dad72684a5f508000901b601b7bca303000601b6018c8773c9fd25c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601ff010100000efb02000cc12afd098614b0f3f1ea8b09a1eeedf68506e5d1a5f8d9038ba4f9fcd701ed9695fe817c9df3919f38bc91b6b121f0f0edb70ba5d0a4bd09eaa094f9099289e8cd03a3b5b1d3038683a2ef01fbd39de50194feae914e80d3e32690bed967000901b601b99b9f03000601b601b8d373c9fd25cfc121c49316c9a70e000701b601b5e302000601b601c521b9210cc106001a01b601fa0102000001070081000cc72b83098614bad7b0edcd09a6a7dc83a306e8f2baf9ef038ce2c9abe101ee87f8e7877cd9bfa3d938d79ce1d7228191a1810bab85e0ab09eefbdfcf0996bb8d9b03a4fecac50387beaf8901fccbf9c372e8abcd45c3c09926a2e3ef12fb91c109f7addf05bbe9d902daddf7018bfbc573c9fd25e1c721c49316d4910daecb06dab703b7b501ea8f7ad13ee321b9210cc70b930aaf0983038101e701a5694d372321150f0b07050301130ef1010101b900390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block44 (.nil))
      28 2288 0xb9929d509861eb3f3c0b7b5129f928d87d308a5b6e383bd068ab0d9d7f102e1e7cbd6bf01d4a4c780d96f999f8cc732c5d3fa891ea9e5c99f0a8df798b508e69bea910897a5e7c502f7b3f8db02dd8ccd9701e19f959d0195cec5d34b8ab1df2290adf114bd81f70adcf4e906acb9a102f6b7917ce7db7488976582cb21d69921c493149a8f0997c1069ea30387eb0190000501bf0137fd1f8d230b9907001a01bf01b10101000001070081000b9f29db09861ec499a9bda312a8f5cc8b9508a9efd190db068dd1eed98702e3a59b85c901d596a9e9df6fd4eb9f8132e0dfa5af1eba85fce90a93acd4a308eaf7b4e7089bd78c9302f8fd91cd02dec7d9b101e297f0fb01969edd954bb2d0a922a2d38714c7fed10ae2d4cf06afecd702f7ffe77daacd74c6b165b8dd21e89f21c49314a4f9099cb7069ea30389bd01d9db7285389b1f8d230b9f01a5001a01be010510e301119102000ba729e309861ed9f6b5c58b12b5faa08fed08afe68ecd830691fe8adacf02e5a284ef8101d6ae82f5e770a4a68cf93384eeb4b71ecfdbeca10a9ac9a48b08f19c98af08a1c3bcfb02fb89b2e502e0c194a901e3b8eba3019789d1ed4be8a3e122bb84cf14d6cfc90aeaa9d706b4b19f02fa8baf7e83e57599a96680f52280a721c49314b3b1018a000701bb018bd502000601bb01c31f8d230ba706001a01bb019001000606a701ab29e709861ee4e4fbc8ff12bcbcca929908b2e1adab9706949498dbb302e6a0b9e3dd01d6f9efbbeb70cc83c3f53396f5fbfb1edac6e3fd0a9e97cbff08f4aeca9308a4b9d5af02fc8fc3b102e1bdf1e501e489a8b70197bf8c994c838dbd22c79db314ddf8850aee949b06b6d3c302fb91937eb0b175c2e566a581228cab21c49314bacd0185000701e2018ce102000601e201d71f8d230bab06001a01e20187010100001817022c02130403261706060c00000004190b019306010206102f04010c23000b0c8a01ad29e909861eea9c9ecaf912bfdddf93af08b49efcdaa106959f9fdbe502e6dfd49e8b01d79fe5deed70dff29fb3339ff9dfdd1edffc9feb0a9ffedff908f5f7e38508a5f4e1c902fcd2cbd702e1fca0c301e4b1c7810197d9e9af4c90c2ab22cda9e514e1cca30af089bd06b7e4d502fbd4857ec6d775d7c366b7872292ad21c49314be9b0185000701bb018da702000601bb01e11f8d230bad06001901bb01118302000604c201b329ef09861efac287d0e712c9c19e96f108b8d7eae7bf0698c0b4dcfb02e89da3cd9501d891c8c7f3719bbeb1ed33bb858b831ef09cd3b50aa5b49be708fad3addb08aaa6869702fe9be4c902e3b7acdd01e5aaa2df0198aa80f14cb8e0f522dfcefb14ecc8fd0af5e9a306bb988b02fd9cdb7f89c97695dd66ed9922a4b321c49314c9850185000701cf018ef902000501cf0138ff1f8d230bb307001a01cf01f501010000041f1e1d0404011815030c0d0c12000708fe0110dd02000bbf29fb09861f9b8dd9dcc312dd889c9df508c1c9c781fb069f82dedfa702eb98c2aba901d9f58e99ff7292d6d6e133f19be1cf1f90ddbac90ab09f93c309848ac38708b388cfb30381ae96ad02e6adc59101e79bda9b698ccbf547d5f49d238499a713c5fce50a9ec7bb0580cce102e5b6b301808fad73c9fd22c8bf21c49314ded90187000701b801929d02000601b801bb1f8d220bbf06001a01b801dc01020000000bc92a8509861fb6a288e6a512edae85a3e308c8fdd3edad06a4ba81e1a102edd4c6cf8f01dbb2ddc98972f680a097349eaed4b91fabe8e5ef0ab9a2f7a5098bf8bfc108bab08cb50383fdbfeb02e8e5aee701e8e4f38d69e885e34894a2fb23a2d7a113d6fdf30aa7bbed0584fa9702e7edb50180feeb73c9fd22e6c921c49314f0df0189000701b80194fb02000601b801ed1f8d220bc906001a01b801c701000601b801cb2a8709861fbbd9abe89f12f0cf9aa4f908cabba39cb706a5c588e1d302ee93e189bd01dbd8d3ec8b7389eefbd534a7b2b89b1fb19ea1dd0abb8a8b9f098dc1d8b308bbeb98cf0384c0c89102e9a3ddc501e98d91d769faaaf948a0dfc123a8e3d313dab1a90aa99ff70585e9d502e8abcf0181959173c9fd22eccb21c49314f4ad0182000701b80195c102000501b80139f71f8d220bcb07001a01b801c301000601b801cf2a8b09861fc6c7f1ec9312f791c4a7a508cdb6c1facb06a7db96e2b702ef9295fe9901dca4c0b28f73b1ccb2d134b9b9ffdf1fbc8999b90abed8b3930990d48a9708bee1b1830385c6d8dd02eaa0bb8101e9ddceeb6a9ef5a548b9d8cd23b4fcb713e198950aace88b0587c8d102e9a8830181c1dd73c9fd22f8cf21c49314fbc90182000701b80196cd02000601b8018b1f8d220bcf06001a01b801bb01000601b801d12a8d09861fcbff94ee8d12fab2d9a8bb08cef491a9d506a8e69de2e902efd1b0b8c701dccab6d59173c5bb8e8f34c2bde3c11fc1bed5a70ac0bfc78d09929da38908c09cbd9d038689e18302eadee9df01ea85edb56ab19abb48c6959323bb88e913e4cbcb0aaecc950588b88f6e000501b90181d88373c9fd22fed121c49314ff970f000701b901979302000601b901951f8d220bd106001a01b901b7010005039e010bd52a9109861fd6eddaf2811380f583aae708d1efb087e906aafcabe3cd02f0cfe5ada301dd96a39b9573ed98c58b34d4c5ab851fcca9cd830ac48def810995afd4ed08c392d5d103878ff1cf02ebdbc79b01ead6aac957000501e50148df8e9f23c7a1cd13ebb2b70ab294a9058a978b14000601e50184cf73c9fd238ad521c4931586b30e000701e501989f01ea8f72853aa91f8d220bd50e001a01e501af01010000030b0d08040c29041b25020103060e000000040202161605171404190e03170305011028000a01c0010bdb2a9709861fe793c3f7ef138ad8c2aea908d6a89e958706ae9dc0e4e302f28db4dcad01de8886849b74a8e4d7c534efd0d6ab1fdcca80cd0ac9c3aaef099a8b9fc308c7c3fa9f0388d98ac102ed96d3b501ebcf86a70194feae914984c3f123d9c6e313f5ccd90ab7c0c7058ce5c502daddf70182c7c173c9fd239cdb21c49315919d0daecb06dab70399f101ea8f7ad13ac71f8d220bdb0b930aaf0983038101e701a5694d372321150f0b070503011310a3010101b6002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 165 0xefd0200050601f30100050601f10100050601eb0100052201e3020201010118142b030201010101181a070804020214050200000ee11d00052301d9020c090201111f17011101030330110202030112050ed7020300000ecb1e00050601b10100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e7020100000ddd02010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block46 (.nil))
      36 169 0x10c90200050601c50100050601bd0100050601b90100050601b10201000010a502141206181107150318080e020d0c0e05020000108f1d00051d01f9022806040f06300509030703010c050ff7020300000feb1800050601d70100050601cd0100052201c502041430180a02070201010118090f0c010602030114050200000fbb1d00050601af0100050601a901000506019d010005060197020100000f8102010900450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1427,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xef30200050601f10100050601eb0100051a01e3021c3b0c09050b1817060310010c050200000ee11500051f01d902111d06142d031818070c010301010e050ed7020300000ecb1a00050601b10100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e70100050601dd020100000dd502010d03181c280321091e01010c050dd302031a00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1427,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block48 (.nil))
      36 195 0x10c50200050601bd0100050601b90100050601b10201000010a5020401021602151b0d0406190c0c090d0101011205020000108f2100052401f90201a303010118150101011810010c050704030112050ff71900054301eb0100050601d70100050601cd0100053701c502010302431304050101180a0c010109070402010214050200000fbd0268273c0b0109101503190a050fbb020300000faf3200050601a901000506019d010005060197020100000f83020100000efd02010f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block45 (.cons fangEightIntervalAt1327component_02Block47 (.nil)))
      17 338 0x11bf022b0202191601010c0c170129040102110701120511bd0203000011b51f00050601a501000506019301000506018b020100001185021c0215020b1f0601180e080e010a0101100502000010f90201000010df020e0a181105010118080b020101310c090301120510dd02033e001401010a1b012e0101140417011503170118080e0219100000000015000601be010b9529d109861ea984fab3c11298cfe385a708a2bbc4a5a906889acbd78d02e0e996e1e301d3d8dabad56ef1c1d5cb32b3ccb2c51e9efad1c30a8aa8f0c108e389b8ad0894afcf9102f6ade88f02dc8fefdb01e0ced8890195998ba74aefc8832284958d14b5d9bb0ad98aa506aa96fd02f5b1ad7cbb8f73dedb64debf21ca9521c4931492f309949d069ea30386df01d9db728537e91f8d230b950b930aaf0983038101e701a5694d372321150f0b070503011311bb010101b800050101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block51 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block42 (.cons (fangEightIntervalAt1327component_02Block34 hcut01) (.cons fangEightIntervalAt1327component_02Block31 (.cons fangEightIntervalAt1327component_02Block30 (.cons fangEightIntervalAt1327component_02Block33 (.nil))))))
      18 135 0x119902000760011e0101181148071501020904040202041011000e5e01f90100075e0118181204020f2110081a0f080c0d002362011197020100001185020e121719192b06020a06010203010e0511831b00052701fd0100050601f70201000010eb0211040316021106131704022a04140701100510e90203000010d102012400210101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2575 0xef102000ccd2b85098614bd8be5fcbb09a7b3f495d506e9d9a1fee9038d91a6dcc701eea3fdd1917ce897928f38ddf39fc1228591f9a70bacb0d38d09f090bf89099aecb1e903a5b095830388f9bba301fce9d9b572f5ee58000615d701a7a4e903000901b501bcbc8f03000601b5018c8373a0c125f3cd21b88f16de0d000815d701b98702000601b5018121ad210ccd06001a01b501f001000509e601e902000cd32b8b098614c6ebe3fca509abeb9695cb06ecf9a1a9b7038eceb2879901ef95b7d18f7da3cdf3d138f8f4eedf2295acc2b90bb1e4969309f4eab197099f9dd6b703a6f8e5dd038ab4c7bd01fde289eb73accaa558000501b201b9c3b703000a01b20189d102000601b201cedd73a0c12685d321b88f16e9e50e000701b201bad902000601b2019f21ad210cd306001a01b201e801000605d201d52b8d098614ca8be3a6f309ada8a1c09d06ee83f6b7d1038f8db5eadf01efbba0a6b97db7b5bee73981f5b3e9229ae085bf0bb3cad79509f6b381f109a0d8e2d103a7bbd5fb038af2f69b01fe8a99fd73bee8f354000501b201bfcdd103000901b201bff8e703000501b2018ce4fb73a0c1268bd521b88f16edb30f000701b201bb9f02000601b201a921ad210cd506001a01b201e501000508d5010cdb2b93098614d3ebe1a6dd09b1dfc3c09306f1a3f5e29f0390cac195b101f0acdaa6b77df2eca0a9399cf7838722aafaced10bb8fe9a9b09fb8cf3ff09a58a879f03a984a6d5038cae82b501ff82cab373f5c4dd55000501b901d1ec9f03000901b901c2c60200060f8a018da7d573a0c1269ddb21b88f16f89d0f000701b901bcf102000601b901c721ad210cdb06001a01b901dd010103000701b901d102000ce52b9d098614e48bddfbe309b990fc95ad06f6d99fa9a1039385d4878f01f1e9e5d1897ed5f2989739c9f9dcb922c5fc9def0bc1fedfa50a82f887c109acb1c4a103abd2d7eb038ee5ec8b0280cb9b8d74d0dde358000509e101f09fa103000901b501c6f29703000501b5018e96eb73b3af26bbe521b88f178aa30f000701b501bfcf02000501b5013ff921ad210ce507001a01b501d00100080eef010eb702000cf92bb1098609c7f3edbfe10781c3f2b7a50397fbf9eacb01f4e3fca6ad01809bfe87f33aa3ff8f9d22fbffbcab0bd3ffe9b90a92ceaec509bb80bea503b0efba970393d5bfb70283dcbcc150000a01ae01ad85a503000901ae01cfc9f303000501ae018ff59774e7eb26f7f921b88f17aeaf0f000701ae01c58b02000601ae01dd21ad200cf906001a01ae01b601000509da010cff2bb7098609ccab8fbfd70784e3f1e1f30399b985959d01f5d5b6a6ab0180d7b4e9b53abf80debb238c9a85bd0bd9b3acbf0a97a8a0d309bfb1e2f303b2b88af1039590cbd10284d4ecf74c000a01b101bfa3f303000901b101d297b503000601b101b7f1759dfd2789ff21b88f17b9990e000701b101c6dd02000501b10140fb21ad200cff07001a01b101af010100000eab02000d832bbb098609cfa5a694fb0786f99bfea7039ab78cdca901f6a187d0ff0180ff83ffe13ad181e8cf2397818bc90bdd80aec30a9ab9c28709c2a7fba703b3bdebad03968da98d0285a58d9b55000a01d601cbb8a703000901d601d3f5e103000601d601e4ad75c28927968321b88f17c0b50e000701d601c7e902000601d6018f21ad200d8306001a01d601aa010200000e01070e0c3d350c0103060101010e0000000f0f350e2f0604010e0203010c24000a0bd0010d852bbd098609d0e2b1bfcd078883f18cc1039af690bfef01f6c6f0a6a9018192ebcaf73ada82add9239cb4cecf0bdee6efc50a9c8292e109c3e387c103b480dbcb0396cbd7eb0285cd9dad4c000901a80127d1c2c104000901a801d4e4f703000501a80190facb75d48f279c8521b88f17c4830f000701a801c8af02000501a801419921ad200d8507001a01a801a701000601a8019d2bd50986079583eeb6f903a0eabdeab701fa8cd8a6a1018380c6d0ff3bc688ead123dd9ef3970bf4b4fbdd0aaee9db9909d5a899f903baa39eb3039cb888d30289aedf8545000a01a8019abcf903000901a801df9aff03000601a80185b377acd727e49d21b88f17efab0e000701a801cef702000601a8019121ad1f0d9d06001a01a8018b01000601a801a12bd9098607979998d3ad03a1e8c5b1c301fad8a9d0f50183a895e7ab3bd889f4e523e885f9a30bf881fde10ab1fafccd09d89eb2ad03bba8feef039db4e68f0289feffa90194c8f3e545aac78d28a6d151000a01a701e0f9ab03000601a701b1ef77d0e327f0a121b88f17f6c70e000801a7018301000601a701a521ad1f0da106001a01a7018701000603f601a32bdb09860798a3ede1c703a2a7c9958901fafe92a69f0183bbfdb2c13be18ab9ef23edb9bca90bf9e8bee30ab3c3cda709d9d9bec703bbebef8d039df394ed028aa78fbb798692d549000501ae0185cbad03000901ae01e1e8c103000501ae0193c88d77e2e927f6a321b88f17fa950f000701ae01d0c902000601ae01af21ad1f0da306001901ae010e850101040007058e01fb02000dad2be50986079dd997a8c903a4e2dc86e701fcbb9dd0f101849f83aaaf3c8e8d93a12488bb8bc70c82e983ed0abbaee0e909e180fbc903bebaa0a303a0aafec3028befe09579e1abdb4d000501a101a2a08303000901a101b48bcf03000501a10194b7a378bd872894ad21b88f188c9b0f000701a101d3a702000501a10142e121ad1f0dad07001a01a101fa01000504f6010db92bf1098603a7dcf2dc8b01fe9e91d0ed018595f0edb33cc490b1dd24a8f09deb0c8dd089f90ac4e2c58509e9e3c4e503c1cbc1d703a3a196f7028de0c1817acee3af44000501a101c4d2b703000901a101b8f9d303000601a101bcd779a9ab28b8b921b88f18a1ef0e000701a101d6cb02000601a1019d21ad1e0db906001a01a101ed01010000000dbb2bf3098603a89bf6bfd101fec3faa6970185a9d8b8c93ccd90f6e724aea3e0f10c8fb6cafb0ac6ab95df09eb9ed0ff03c28eb1f503a3dfc5d5028e88d1937ae181fd4a0005019e01cab095030009019e01b9e1a9030005019e0195d2f579bbb128bebb21b88f18a5bd0f0007019e01d791020006019e01a721ad1e0dbb06001a019e01eb010100000de102000dc52bfd098602808185d0e901868cdeb0b73cfa93d09924c9a5b08f0c98b790850ace96a9a109f2c68e8103c4dce38b03a697afab028fd1a1ed7bbc9b83470005019601e784eb030009019601bde7d703000501960196c28b7a95cf28dcc521b88f18b7c30f0007019601d9ef02000501960143d921ad1d0dc507001a019601e001020000010700810dd902000dcd2c8509863d9e95e4c124def3bca70c9fd1948d0ad4b8ec8909f8b2bee903c6e8a48303a890eaa301febda6957c8595bb45aac78d26fdfbe312f4aad509f3e5cb05c186af02d9e1c301979b837adde728f4cd21b88f18c5fb0daecb06d88303dc8701e9bb7aa5448121ad1b0dcd0b8f0aaf0983038101e701a5694d372321150f0b07050301130dd801020199003d0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block52 (.nil))
      31 2552 0x1e0a2c1710041d0b0a02030d09010e0000001b110309100c0c18060f0201181813061023000a15fe010be72a9f09861ffc9ee2d4a71397ac87ffb108dc88b296ff06b2b9adaabb02f482e687d501df9ba3d1b374f5f498ad3592d7dcc31ff1ce9df50ad0c4dfa709a098ab9b08d0a6c3bb038addb98902f08cebe901eceba29f57000501b90149cfaf9523f19cbb148a819d0ac29983059096ad14000501b901839e8973a0c123c0e721b88f15a6f10f000701b9019d9502000601b901831f8d220be706001901b90110950200050edc010bf32aab0986209cdedbfeb313aaec83ff8508e4f6f696eb06b8f9abffd702f6fcfcdcf901e0fe97d1af75ece1dbb135c8dafaff209283b0990adbabe5b309a9cc8fb708d9898cd7038deedabd02f383849d01eedc838b57000601bc019a9ab92495d9d7149eb5e10accf1bf0595b1b113000601bc01a3bd73a0c123e4f321b88f15bcc50e000701bc01a0b902000601bc01bf1f8d220bf306001a01bc01ff010100000ff102000bfb2ab3098620b2b4829abb13b7ec81a9bd08eaeba3c1b306bda480b8bf02f8f98beb9101e295baa6d776bc80888935ecdd8fa720a7d1bcb10ae2c5e9bb09afeed29f08def5bdbf038ffa9bb502f4fcbf9501effcc3d360000501bc014acc8cd124ae82bf14ac83b90ad481e70598ee8914000501bc0184fcb573a0c123fcfb21b88f15cafd0f000701bc01a2d102000501bc013be721ad220bfb07001a01bc01f001000507c401dd02000c872abf098620d2f3fbc4c713cbabfda99108f3d9e7c19f06c3e3ff8ddb02fbf3a2c0b501e3f8aea6d377b2edcb8d36a2e0ade320c886ced50aedacefc709b9a2b6bb08e7d886db03938bbce902f7f2d7c901f1eda4bf5a000601c00196f7f524d2bfdb14c0b7fd0adedaa3059e898d13000601c00181e973a0c124a18721b88f15e0d10e000701c001a5f502000601c001a321ad220c8706001a01c001dc01000801c0010fd302000c8d2ac5098620e393f899cd13d58bfba8fb08f89189c19506c783feb8a902fdb0adeb8701e4e9e8a6d177eea4accf36bde1fd8120d8a197e70af2e0b2cd09bdfca8c908ec89aba90394d48dc302f9ade3e301f2e5d4f55b000601bd01bcadc724e4dea914cad29f0ae486c105a0d6cf13000601bd01c4c373a0c124b38d21b88f15ebbb0e000701bd01a7c702000601bd01c121ad220c8d06001a01bd01d201000a07b401912ac9098620edfecba7d113dbcbf9fe9708fb8ba096b906c999a8d4dd02feaeb5b29301e5b5b9d1a57895f3c2fb36cfe3879520e3889df30af6adb4d109c18dc9fd08eeffc3dd0395d9edff02faaac19f01f3b5f59956000601bd01d5a6d324f0f2dd14d1b98b0ae7ced505a2b4fb13000501bd0186f0ff73a0c124bf9121b88f15f2d70f000701bd01a8d302000601bd01d521ad220c9106001a01bd01cb010103000805f701972acf098620fe9ec7fcd713e5abf7fe8108ffc2c296af06ccb9a7ffab02ffebc0dce501e6a6f3d1a378d1aaa4bd36eae4d6b320f3a2e7850afbe0f7d709c5e7bc8b08f3b0e8ab0397a2bed902fbe5cdb901f4aea5cf56000501ce014bfadca5258391ab14dbd3ad0aecfaf305a582bd14000501ce0187b3d973a0c124d19721b88f15fdc10f000701ce01aaa502000501ce013cf321ad220c9707001a01ce01c1010100001b120f300a0b031602180606030402041016000708d1010fb502000c9f2ad7098613f2abf5a8b90985b6efc0f706d0e3fcb8930381e7cfeafd01e7be96a6cb79a0c8d195378ee6eadb2188f0f39d0b82fafbdf09cc89fef308f99d99930399adffd102fddf88b101f5cee69755000601b601accebd259bba9314e9a1850af48b9b05a8bf9513000601b6018cd173a0c124e99f21b88f168bf90e000701b601acbd02000601b6019b21ad210c9f06001a01b601b401000501b601af02000ca32adb098613f8ebf3fdd50988b186969b06d2f9a6d4c70382e5d7b28901e889e7d19f79c897e7c137a0e7f4ef2193d7f9a90b86c7fde309cf9ba0a708fc93b1c7039ab3e08d02fedbe5ed01f69f86bb54000601b601c5c7c925a7cec707000901b601aa9dc103000501b60188b98d73a0c124f5a321b88f1693950f000701b601adc902000601b601af21ad210ca306001a01b601ae010200000fa302000cab2ae309861485ebf1a88d098ea5b3c0e306d7a3fb8daf0384e1e6c0a101e9a18aa6c77a97b6949937c4ea899721a9a685c10b8de281eb09d5bde38f0981ffe2af039cbfa1850380d5a0e501f7bfc7835a000501b7014cf7b9e125bff7af08000901b701adda9903000601b701928573a0c1258dab21b88f16a1cd0e000701b701afe102000601b701d721ad210cab06001a01b701a20102000001070081000caf2ae70986148cabeffda909919fca968706d9b9a5a9e30385dfee87ad01e9ecdbd19b7abf85aac537d6eb93ab21b48d8bcd0b91af83ef09d8cf84c30984f5fae3039dc581c10381d1fea101f88fe7a70194c8f3e54d90b2ed25cc8be368000901b201afb8c503000501b20189bec173a0c12599af21b88f16a8e90f000701b201b0ed02000501b2013deb21ad210caf07001a01b2019b01000601b201bd2af5098614a38beba7cb099bcb99c0c506e183f98d9903899988c09701ebf5b8a6c17bc9dab8df3895eef6f121d9f5e0f70b9dfccafd09e3cbb9b9098f93d09903a1999393038586c5b301faa8d8a571e3f9cb45aac78d25f6d3995c000901b201b5c2df03000501b2018ada9373a0c125c3bd21b88f16c28b0f000701b201b4d702000601b201b121ad210cbd06001a01b2018701010000000cc12af9098614a9cbe9fce7099ec5b095e906e399a3a9cd038a979087a301ecc189d1957bf1a9cf8b38a7f0818521e4dce7830ba1c9cd8109e6dcdaed099289e8cd03a29ef3cf038683a2ef01faf8f8c97288b6e75b000501c90182e7cd03000901c901b7a18b03000601c90186cf73a0c125cfc121b88f16c9a70e000701c901b5e302000601c901c521ad210cc106001901c9010f810101000006152214150101011e0d1b030c13000702ef010ef902000cc72aff098614b3abe7fcd109a2fcd295df06e6b9a2d49b038bd49bb1f501edb2c3d1937cace0b0cd38c2f1d0a321f4f7b0950ba6fd908709ebb6ccfb0996bb8d9b03a3e7c4a90387beaf8901fbf1a8ff72bf92d159000501b50195869b03000901b501b9eecd03000601b501c9a973a0c125e1c721b88f16d4910e000801b501b501000601b501e321ad210cc706001a01b501f8010200000ef702000cc92b81098614b6cbe7a79f09a4b9ddc0b106e7c3f7e2b5038c939f95bb01edd8aca6bd7cc0c7fbe338cbf295ad21faaaf39b0ba8e3d18909ecff9dd50997f699b503a4aab4c70387fcdde701fc99b99172d1b19f45aac78d269b90b512f4aad509f3e5cb05badde302d9e1c3018bdfc773a0c125e7c921b88f16d7df0daecb06d88303b7fb01e9bb7aa53eed21ad210cc90b8f0aaf0983038101e701a5694d372321150f0b07050301130ef6010201b800390101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block53 (.nil))
      23 2167 0x161901181304010c0c1f010704010401100000000c06031511221701032a030f07030e23000a12ab010b9f29d709861eb99f8ad7df12a2aca081b908a6f19a97f7068bb9b5ab9302e2a5de87fd01d4c9ebd1cb6face3869532cec4a5db1eaf8fb09d0a8fdabadf08e7e1d1f3089bd78c9302f7f5f0d102dec7d9b101e1c6dd9701969edd954b97c9dd2296ad9314c0cea50adee5fb06afecd702f6f8f37cfdd174c6b165b8dd21e89f21b88f14a4f90186000701d60189bd02000601d6019b1f8d230b9f06001a01d601ad01010000020404020211200c0c5422020e0a2b0615000807c101119b02000ba729df09861ecef4b0f3e712afac9dabf108ace5c7c2bf068fe489e3fb02e4a1ed969501d5e18ea6f36ffc81b2ed32f2c6ba831ec4ddbcb50a96f4bee708ee8494db08a1c3bcfb02fa81b1c902e0c194a901e2e79ddf019789d1ed4bcd89f522aed5fb14cf99fd0ae6b8a306b4b19f02f983db7dd6c97599a96680f52280a721b88f14b3b1018a000701bb018bd502000601bb01c31f8d230ba706001a01bb019a01000602f901ab29e309861ed9df8481eb12b5ec9c818d08afdfde97e30691f9b480af02e59ff4dda101d6acdfd1c770a3d0c9993384c7c4971ecfc4c2c10a9ac1c0eb08f195b68f08a4b9d5af02fb87928502e1bdf1e501e3b7be830197bf8c994be7ea8122baeaaf14d6bfe90aeaa1b706b6d3c302fa898f7e838575c2e566a581228cab21b88f14bacd0185000701be018ce102000601be01d71f8d230bab06001a01be019101010000118d02000bad29e509861edf94adc8ed12b98c9babdb08b19ce9c2b5069384898ec902e5def8c0e701d6d2c8a6f170b7b894af338dc889a11ed4f885c70a9ca881ed08f2de86e908a5f4e1c902fbca82a302e1fca0c301e3dfce950197d9e9af4bf59a8722c0f4c914da92df0aec968106b7e4d502facbe97e99a375d7c366b7872292ad21b88f14be9b018f000701bb018da702000601bb01e11f8d230bad06001901bb01118c020006068001b329eb09861eefb4aa9df312c2ec99abc508b5d48bc2ab0696a488b99702e79c83ebb901d7c482a6ef70f2eef5f133a8c9d8bf1ee592ced90aa1dbc4f308f7b7f8f708aaa6869702fd92d2fd02e3b7acdd01e4d7fecb0198aa80f14c9daa9922d3939714e58bc10af1f3df06bb988b02fc93f77edbfd7695dd66ed9922a4b321b88f14c9850185000701b7018ef902000501b70138ff1f8d230bb307001a01b701ff01000607ea01bf29f709861f8ff4a3c7ff12d6ac95ab9908bec2cfc297069ce4878eb302ea969ac0dd01d9a6f6a6eb71e9dcb8f533deccf6fb1f85c7e0fd0aacc2caff0980ebdd9308b388cfb30380a3f4b102e6adc59101e6c8dfb768e6f19947d5f49d22f7d0b313c5fce50a9ec7bb04fee6f502e5b6b37fe1b173a0c122c8bf21b88f14ded90181000701d301929d02000601d301bb1f8d220bbf06001a01d301e50101000021032b0319010b0404050a09051817021016000704dc0110d102000bc92a8109861faafef3ab8912e6cc92809f08c5f48897b106a299b0d5b502ecd1adb2bb01dae481d1bd72cce2b0e3348bcfd0ad1fa0c9b09b0ab5c390890988d6f0d508bab08cb50382f2a5c702e8e5aee701e891b09169c28a9f4894a2fb239683b513d6fdf30aa7bbed058392e302e7edb50180d0c773a0c122e6c921b88f14f0df0187000701bb0194fb02000601bb01ed1f8d220bc906001a01bb01d00102000010cd02000bcb2a8309861fb0b49cf28b12e9ec91aaed08c7b193c28306a3a485e3cf02ed90b1968101db89eaa6e772e0c9fbf93494d095b71fa5fcf3a10ab7a9d18b098a9fc1af08bbeb98cf0383b595e502e9a3ddc501e8b9c0a369d4a8ed48a0dfc1239c8dcf13dab1a90aa99ff7058481f978000501b80180e6e573a0c122eccb21b88f14f4ad0f000701b80195c102000501b80139f71f8d220bcb07001a01b801cc010005069a010bcf2a8709861fbb9ef0808f12f0ac90808908caabaa97a706a5b9b0808302ee8eb8dd8d01dbd5bbd1bb73889992a534a6d19fcb1fb0e3f9ad0abaf6d38f098db0e2e308bee1b1830384baf6a102eaa0bb8101e989e0c769f8e68948b9d8cd23a8a28313e198950aace88b0585e0a56f000601ed0193a173a0c122f8cf21b88f14fbc90e000703a60196cd01e9bb72853a8b1f8d220bcf0e001a01ed01c301010000730e091b033018150309020209030e0000001c03020209101601011503130401181b11020201142c000704b901010700810000000bd12a8909861fc0d499c79112f3cc8faad708cbe8b5c1f906a6c4858e9d02eecdbcc0d301dbfba4a6e5739c80ddbb34afd1e4d51fb697bcb30abcdd9491098ef9b3bd08c09cbd9d0384fde6bf02eadee9df01e9b1f0d95e000601b901c6959323aeac9d13e4cbcb0aaecc950586cfbb13000601b901a9bf73a0c122fed121b88f14ff970daecb06ffdd03979301f4a57aa53a951f8d220bd123001a01b901bf01010000000bd52a8d09861fcbbeecd59512fa8c8dfff308cee2cc979d06a8d9afaad102efcbc487df01dcc6f5d1b973c3cff3e734c1d2eee91fc0fec2bf0ac0aa969509928ad4f108c392d5d1038683c6fb02ebdbc79b01ea8290fd5d000501bc0148df8e9f23bac0d113ebb2b70ab294a90588ade714000501bc0181d5fb73a0c1238ad521b88f1586b30f000701bc01989f02000601bc01a91f8d220bd506001a01bc01b70101000010ad02000bdb2a9309861fdbdee9aa9b1383ec8bffdd08d399ee979306abf9aed59f02f188cfb2b101ddb8afd1b773ff86d5a934dcd4be871fd1998bd10ac5ddd99b0996e4c6ff08c7c3fa9f0387cc97d502ed96d3b501eafac1b30194c8f3e54984c3f123ccdf9f13f5ccd90ab7c0c7058afba902d9e1c3018298d573a0c1239cdb21b88f15919d0daecb06d8830399f101e9bb7aa53ac71f8d220bdb0b8f0aaf0983038101e701a5694d372321150f0b070503011310ac010201bf002d0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0xefb021508040101010c32130a0102010118121d0212050ef91900053d01f70100050601f30100050601e90100050601e70100050601df0100050601d10100051f01b9020b05010d230a0a055e1208300c0d0e050eb7020300000eb11a00050601ad0100051e01a90206020403290718680d0f150f0d08030110050200000e8d190005060189020100000e870700050601fb0100050601ef0100050601ed0100050601e3020100000ddb02015704056004132d1c04100301010e050dd902031c00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block55 (.nil))
      36 190 0x10cf0200050601c70100053501c302180117021806191001170c0d18010e0510c1021906110618100202020201181001140202050201140504000010bb3000050601af02010000109702191812120b191805011101010c0502000010811b00050601f30100050601df0100050601d30100050601cd0100050601c30100052101b7020d08013c1e0c1811040312010202010110050fb5020300000fb11c00050601a301000506019d010005060189020100000f8302010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1423,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xefb023c0b010c0b01180b180607181a0e0302030112050ef91900053301f90100050601f30100050601eb0100050601e70100050601df0100053801d302100d033b0d1130041a020a050ed11000051d01b902090a0615420502010119280102021000056301050eb7020300000eb10900050601ad0100052201a90211040304301c0901030202030414170a0707010114050200000e8d1d0005060189020100000e870700050601fb0100050601ef0100050601ed0100050601e3020100000ddb02080005010101120304170d087302371910050dd902031100430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1423,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block57 (.nil))
      36 222 0x10cf0200050601c70100053301c302110b1843020212021b010b0601060101100510c1021705010a0110181701301a0707020601100504000010bb2e00050601af020100001097020248070602023709070701010c0502000010811b00050601f30100050601df0100051d01d502120b14072e0216020e2210090c050fd31200052501cd0100050601c30100051f01b702141b050a2611041a1902080707010e050fb51400052501b10100050601a50100051f019f0206421604060118110311040502010e050f9d020300000f89020100000f8302012200450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block54 (.cons fangEightIntervalAt1327component_02Block56 (.nil)))
      21 752 0x11cd020a081c02011701181601011118070f020701120511cb1900052301c70100055c01bf020201302902020311180401020c0504010102120511bd1800053901af020101010101210c1902601501022e0f0902011205020000119d021508072a05011206182e020606030201040101011405119b0203000011933a000506018f0201000011810700050601e70201000010d302040302182a1e0c0c0e07031107010e0510d102031c001801010e04f001150a1d170d0c0b0c0113260a0101030110110007038f0111cb02000b9329cb09861e98df91add3128eeca481e5089e82d6988b0684f9b6d5f702dfabc7b2d901d2e6f7d1cf6eb5f5c3913298c1879f1e8eda9df90a84f3b4d308deadedd70892f4c2f702f4e4cf9d02dbd1c0fd01dfd5fcab0194feae914ac7a9b921f1eff714aadce10ad3aabf06a985eb02f3e8d77bf89d73c9fd64ccb921c49321b88f148fa50992cb069ea303869901d9db728537df1f8d230b93019f001a01bb01ca01020000000b9529cd09861e9e94baf4d512928ca3acb3089fbfe1c2dd0686848be49102dfeacb969f01d38ce0a6f96ec9dd8ea732a1c1cca91e948de0ff0a86d9f5d508dff6beb10894afcf9102f5a7bfbb02dc8fefdb01dffe8cbd0195998ba74ad4d9bf21f7fa9114aeafd70ad59f8906aa96fd02f4abb17c8ebb73dedb64debf21ca9521b88f1492f3018c000701d30186df02000601d301e91f8d230b9506001a01d301c501010000030f0a140413056e0830021301050e14000a01c2010b9929d109861ea8ff8e82d91298cca281cf08a2b9f89881068899b680c502e0e8d2ddab01d3d8b1d1cd6ef1aca4d332b3c2d6bd1e9ef4e78b0a8aa6f7d908e387dfe50897a5e7c502f6ad9ff702dd8ccd9701e0ceace10195cec5d34aefb9cb22848ec514b5d5c30ad9889d06acb9a102f5b0e57cbaf77488976582cb21d69921b88f149a8f0daecb06d8830387eb01e9bb728537fd1f8d230b990b8f0aaf0983038101e701a5694d372321150f0b070503011311bb010101b8000d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block59 (.cons fangEightIntervalAt1327component_02Block58 (.nil)))
      21 162 0x11cd020e08040210021d012d03062c13040e0511cb1500051f01c90100055001bf021907121c131a02020115250608010e0511bd1400053101b1020c0c26181001011e2104040601010e05020000119d020f01012504050131020b0401020201021005119b02030000119332000506018f0201000011810700050601e70201000010d30202040101020201270879171918150103100510d102031e00270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2730 0x10700810f8b02000ccd2af7098614a3a783a495099bd7c7a7db06e18d818c8703899d97e2c901ebf7f4d4df7bcb8094813896baa0af21daa2f9e90b9e8bd3a309e3d8c7e7099aecb1e903a19dc2cd0388f9bba301faaba7fb71e592955d000510c101f7868703000901b201b5ca8103000501b2018adbcd728faf25f3cd218e8116de0e000815d501b98702000601b201812183210ccd06001a01b2018a010006078501d32afd098614acfaddd78b09a0899ef98506e4a8f4c7d9038ad8b4fdd701ece89fe5817c85ec8a9f38b199edb121eaa98eb70ba3b8afbd09e8acc3f9099f9dd6b703a2e496d3038ab4c7bd01fba2c0e5729ba98b54000501b501898d02000b10b601949f02000601b5019dd37290f92685d3218e8116e90d000815c201bad902000601b5019f2183210c05001a15c2010f81020005078001ff02000cd52aff098614b096d192dd09a1c4bc949306e5b29b869f038b96e9b1b101ed8dd8eab77c99badca938ba8f878721efd5ead10ba59cce9b09e9f397ff09a0d8e2d103a3a6b2d5038af2f69b01fbca9eb372adb0dd58000501b5018f909f03000a10a80182a902000601b501b3d572a2ff268bd5218e8116edb30e000701b501bb9f02000601b501a92183210cd506001a01b501fe01000501b501f702000cdb2b85098614b9eaabc5d309a5f693e5bd06e8ce8ec1f1038cd286ccbf01edfe83fad97cd4a6d2c738d4eed48921ffdbff9f0baac9aab509eec7949109a58a879f03a4ed86db038cae82b501fcc1b79d72e3c7d358000501b501a197f103000901b501bbccc703000501b5018bf5db72d991269ddb218e8116f89d0f000701b501bcf102000601b501c72183210cdb06001a01b50105109b010ee902000ce52b8f098614c9f5ecefed09ad9ea5ed8306edfccefacf038f8a8ccf8101efb9a195e77db6afecf93981b8d4b7229abbcca10bb3bec48b09f6a8b8af09acb1c4a103a7b892e5038ee5ec8b01fe888ba373bdeded59000501b401bfa4cf03000901b401bff2f903000501b4018ce3e573b3af26bbe5218e81178aa30f000701b401bfcf02000501b4013ff92183210ce507001a01b401e801000906ef01cf02000cf92ba3098609bbeec9fc8f06f8d9cfec8b0393fa98d48501f2afdbcc837efac2a1dd39daccd59322cffae6a50bc5a8f7b70a85eb80eb09bb80bea503acceaaf90393d5bfb7028195b3af4e000a0fef01fbbe8b03000901ad01c8bfdd03000501ad018ebff974e7eb26f7f9218e8117aeaf0f000701ad01c58b02000601ad01dd2183200cf906001a01ad01ce01000502dd010cff2ba9098609c0a0a1cdb906fbf5c3a7dd0395b5b5ef9301f3a086dca57fb5ae97fb39f5aca29522e080faf30bcad5d3d10a8abefcfd09bfb1e2f303ae94feff039590cbd102828ccc994b000a01b0018dc5dd03000901b001cb89fb03000601b00181ff759dfd2789ff218e8117b9990e000701b001c6dd02000501b00140fb2183200cff07001a01b001c701000502dd01c302000d832bad098609c396dc83d506fe8890a4e90396b29ed6c701f3eaf8e7917fdccbbc8f3a8796d5c122eadab3a70bce9e918d0a8dcca58909c2a7fba703af99b78303968da98d0282dc87b54e000a01ad0199cae903000901ad01cce68f03000601ad01ae8375c289279683218e8117c0b50e000701ad01c7e902000601ad018f2183200d8306001a01ad01c2010006048d01852baf098609c4d1f99ee306ff91b6e3af0396f0d38aa101f490b1ecc77ff09a8e993a908bef9722f0878fc10bd082afeb0a8f92f98f09c3e387c103afdbd3850396cbd7eb028383e5834a000a01b1019fcdaf03000901b101cdd49903000501b1018fc48575d48f279c85218e8117c4830f000701b101c8af02000501b10141992183200d8507001a01b101bf010005048801a302000d9d2bc7098609d698d7e48b078c8184d1f7039cddc7f6d901f7d1deadcf0181dbc9e7913afb8aa39f23b09fe1f90be5b5a0d30aa1e2e9d709d5a899f903b5f6a39d039cb888d30286e0c8ab4f000a01af01e7ebf703000901af01d7fd9103000601af01cc9d77acd727e49d218e8117efab0e000701af01cef702000601af01912183200d9d06001a01af01a2010203000606cf010e9f02000da12bcb0986078e93d1cf83039ddab0de8d01f89cd0b8bb018282e78ba53b8cf4d6cb23baf99aad0be8fdde8f0aa4f091e309d89eb2ad03b6fadba1039db4e68f0287b083c74a000a01a801f3f18303000901a801d9d9a503000501a80191f8a177d0e327f0a1218e8117f6c70f000801a8018301000601a801a521831f0da106001a01a8019e01000602d201a32bcd0986078f9cf88dc9039e98e591e701f8c289bdf1018296b5ddaf3b95e9f0a123c0a5f6c70beae1fced0aa6b6e5e909d9d9bec703b7bcf7a3039df394ed0287d7e19545000907dd0127f9f3c904000901aa01dac7af03000601aa018ea377e2e927f6a3218e8117fa950e000701aa01d0c902000601aa01af21831f0da306001a01aa019b010100000e9102000dad2bd709860794cbb8c6a703a0d0eb94a901f9fda6d8ff0182f8bef7e13bc2b3f0cf23db85c3c90bf3d796c30aae988a8709e180fbc903ba8883ad03a0aafec302899eb59b78c880f544d39fa325f287cd5b000901a701b48bcf03000501a70192fcad78bd872894ad218e81188c9b0f000701a701d3a702000501a70142e121831f0dad07001a01a7019001020000000db92be30986079b839fbdcb03a3c7a5cac501fbddfcf9c30183ee96e49d3bf7f38ad323fb91ece50bfeb0cef70ab7c082ab09e9e3c4e503bd95abb903a3a196f7028b8ce6ef79b4aee150000501a701948ed903000901a701b8f9d303000601a70180b979a9ab28b8b9218e8118a1ef0e000701a701d6cb02000601a7019d21831f0db906001a01a7018301010000000dbb2be50986079c8cc5fc9103a485d9fe9f01fc83b5fef9018481e5b6a73c80e8a4a92480bec8ff0c8094edd50ab986d6b109eb9ed0ff03bdd7c7bb03a3dfc5d5028bb4c4bd79c6b6b350000501a80199e59b03000901a801b9e1a903000501a8019496bb79bbb128bebb218e8118a5bd0f000701a801d79102000601a801a721831f0dbb06001901a8010e8101010000010700810df702000dc52bef098603a6bde080e101fdbed39a870184e3eed0d93cadb2a4d7249b9e96810c898a87ab0ac0e7facf09f2c68e8103c0a2d3c503a697afab028cfb98c37aa0dccd520005019e01b695e5030009019e01bde7d7030006019e0184c57a95cf28dcc5218e8118b7c30e0007019e01d9ef020005019e0143d921831e0dc507001a019e01f6010005019e01ef02000dcd2bf7098601fed4b7afdf0185b2a999813cd1878baf24b0d186e90c909b82a30ac782cae709f8b2bee903c2abc3cd03a890eaa301febda6957ae8fb95410005019f01ccefed030009019f01c186af030005019f0195dccd7adde728f4cd218e8118c5fb0f0007019f01c0ed02000b019f01cd01001a019f01ee010005019f01e902000dd32bfd098601ffc4e2c0810185ed958f9f3cebe6d8b124c0d79bb70c95c7debd0acbd6c6f909fce3e3b703c3f297d303a9cbf6bd028f91a7e501938de7cb44d39fa326ddf3b312dcc2db09e7a98505c3bdb102d6ae8d01969ed37b93f92986d3218e8118d0e50daecb06cfcd03c2b301e795798b378521831d0dd30b810aaf0983038101e701a5694d372321150f0b07050301130de8010200000de1021018240702031c040306010102040e050ddf020301b500430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block61 (.nil))
      31 2538 0x17320516181105190201070908010e000000030528040112065d1e4008010c1f000a0c86010be72a9109861fd3fdaeeee912ff9882c2bf08d18af5c19106aab2d6969502f0aea795db01dd8297c09d73e2d5ba8334cfe1838d1fc9ba9bbb0ac393b3e90994c589b508d0a6c3bb0386ecade702f08cebe901eac181f157000501bc0149cfaf9523c48495148a819d0ac299830589dc8314000501bc0181f8e7728faf23c0e7218e8115a6f10f000701bc019d9502000601bc01832183220be706001a01bc01b301010000109d02000bf32a9d09861ff494b1c39d1392bfb7a8ab08d9eea4e3e506b0eabd8db902f3a4e1cbf701dee2ede0e174d8ada6bf3585a09d911fe9c6c4d70acdecec9d099ded81d908d9898cd70389f9d5f302f383849d01ecafb3c560000601c0019a9ab923e893b9149eb5e10accf1bf058ef0bf13000501c00182fcf3728faf23e4f3218e8115bcc50f000701c001a0b902000601c001bf2183220bf306001a01c0019c01020300060edc01108f02000bfb2aa509862089ceb3a695139faf8596f308dfdb99d09d06b58fd787d102f59eb39adf01dff8d1f6b975a6e7eee735a8f583e91ffef9b5bf0ad4fde79509a487d1f108def5bdbf038c82c5fb02f4fcbf9501edcea9fd5b000501bc014acc8cd124809dd114ac83b90ad481e70592a8e714000501bc0183d4fb728faf23fcfb218e8115cafd0f000701bc01a2d102000501bc013be72183220bfb07001901bc01108e02000501bc01f902000c872ab1098620a9e5b5fac913b2d6b9fcdf08e8bec8f2f106bbc7bdfef502f894edd0fb01e1d9a896fd769cbfdba335deb49ded209f85dedb0adfd79fc909adafca9508e7d886db038f8fee8702f7f2d7c901efbcdbd15a000601bc0196f7f524a4acf514c0b7fd0b000501bc0197bda303000501bc0184d987728faf24a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001a01bc01f8010200000fef02000c8d2ab7098620b9f0f7a4e313bcaa94afd508ecf0a0c49b06bee3b1bac702f9d08aec8901e2c9d3a79f76d7abd1c135f993eaef20af8bf3a90ae583fbe309b283c6a708ec89aba90390d6c28d02f9ade3e301f0b3f4bb60000601b901bcadc724b6b4c707000901b9019a87c103000601b9019b8d728faf24b38d218e8115ebbb0e000701b901a7c702000601b901c12183220c8d06001a01b901ee01000608f201912abb098620c4cdf8969f13c2e1fba6f908efe6dafab706c0f5feb7d302faccf3d3bd01e394c5b28b76fec8f5d5368afe9e9b20b9e5abdd0ae8ccb99f09b590eeb308eeffc3dd0391dafa9102faaac19f01f183afd756000601b901d5a6d324c2b9d307000901b9019be3d503000501b90185c791728faf24bf91218e8115f2d70f000701b901a8d302000601b901d52183220c9106001a01b901e701000604d201972ac1098620d4d9b9c0b913ccb5d5d9ef08f498b2cbe106c491f1f3a502fc8890eecb01e484f0c2ad77b9b4ebf336a5ddeb9d20c9ebc0ab0aedf995b909b9e4eac508f3b0e8ab0393a1ce9702fbe5cdb901f1fac8c101938de7cb4bfadca524d4c1a563000901bb019eadf303000601bb018997728faf24d197218e8115fdc10e000701bb01aaa502000501bb013cf32183220c9707001a01bb01dd01000504cb01d102000c9f2ac9098620ea93bba3b113d9a5a3c8b708fa85a7b89906c8b78bedbd02fe81e2bdb301e59ad4d8857887efb49b36c9b2d1f520df9eb1930af58a90b109bfffbadd08f99d99930395aabe9f02fddf88b101f399bef96ec5e2b75e000501de01eccbbd03000901de01a1e69b03000501de0186e19f728faf24e99f218e81168bf90f000701de01acbd02000601de019b2183220c9f06001a01de01d001020000240902380219021d07010202020203011000000004030419112909031a15030c020b0e28000a09ef010ca32acd098613dfdd8abfdb08fcfbe1eeb506cac9d8eac902fefecba4e701e5e5c6e2f178af8cd8af36db9d85a120e9f7e9c70af8d2cded09c38ce2e908fc93b1c70396aef6a302fedbe5ed01f3e8fa956ee9f1db44d39fa324f8d0c95d000901b201a3c2af03000601b2018da3728faf24f5a3218e811693950e000701b201adc902000601b201af2183210ca306001a01b201c901000508b6010cab2ad5098613ecccd8aea30982e8d6daed06ceeef2e4e10380f89cf3cf01e6fbaaf8c978fdc7a0d736fef1ebf920ffaadaaf0affe3c8e509c9a7b3810981ffe2af0398b7e6ab0380d5a0e501f587f0cd6fb290a355000501b50190dae103000901b501a6fad703000501b50187e5ab728faf258dab218e8116a1cd0f000701b501afe102000601b501d72183210cab06001a01b501bd010005049d01b702000caf2ad9098613f384bfa5c70985df91918906d181bfe1ed0381f585db8301e7c69d83b579a4e4c4eb3790dc9fa5218a8492e30b83ac86a109ccb4db8d0984f5fae30399bc9eaf0381d1fea101f5d7abe96fd69fc758000501b2019cdfed03000901b201a8d6eb03000501b2018891af728faf2599af218e8116a8e90f000701b201b0ed02000501b2013deb2183210caf07001a01b201b6010006049d01bd2ae709861489c7e7c785098ffdddceeb06d8c2cd97d70385a9f4c4f901e9ccaca9af7aae8b83b137cf90d2ff21afbd98990b8fe9ddb309d7a3a7b7098f93d099039d8be2bd038586c5b301f7edbb8b70d4d58554000501b601c6f1d703000901b601aed9b103000601b601abbd728faf25c3bd218e8116c28b0e000701b601b4d702000601b601b12183210cbd06001a01b601a10101000001070081000cc12aeb0986148fffcebea90992f498858706dad59a94e30386a6ddacad01ea979eb49b7ad5a8a7c537e0fb86ab21ba96d0cd0b93b29aef09dab0cfc3099289e8cd039e909ac1038683a2ef01f8bcf6a770f8e4a95f000501b501d2f6e303000901b501b0b5c503000501b50189d7c1728faf25cfc1218e8116c9a70f000701b501b5e302000601b501c52183210cc106001a01b5019b010100000f9302000cc72af109861499d3a8f19f0997a5efd6b106ddf18dd0b50387e1fac7bb01eb87c9c4bd7b90949de337fbdad3ad21ca9ce59b0b98def78909df84cbd50996bb8d9b039fd6eec70387beaf8901f9b48f9171aefb9f5e000501b201e4feb503000901b201b2ffe303000601b20199c7728faf25e1c7218e8116d4910e000801b201b501000601b201e32183210cc706001a01b2019201020000000cc92af30986149cef9cacf10998e18cf1bf06defab48efb0388a0aefb9501ebad82c9f37ba3e2efed3884cfed8321cfc9c1b50b9ac395e709e0cb9fdb0997f699b503a0998ac90387fcdde701f9dbecdf71c182f144d39fa325eb80fb12dcc2db09e7a98505b3eded02d6ae8d018aafc9728faf25e7c9218e8116d7df0daecb06cfcd03b7fb01e795798b3eed2183210cc90b810aaf0983038101e701a5694d372321150f0b07050301130f8f010101b5003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block62 (.nil))
      26 2501 0x301150201180e06045e1914021a0d010b110005160121012d050311040c070302300c08010201011213000b10e8019529bf09861df88adcd8db11fba084b59d08958ec7e9d305feb5ac91df02dcafc2cdf101d182f4e1f76dbebd94e931e29be6c71dee90d79109fa85c7db08d4f493bf0894afcf9102f1d1b19502dc8fefdb01dde483f30195998ba749f6d6d121cd9bdf1494ddb90ac7e7e706aa96fd02f0d6bf7af29573dedb64debf21ca95218e811492f309949d06cfcd0386df018e000601bf01e91f8d230b9506001a01bf01e901000a10e6019929c309861e82e7ddca971281d7ebacc1089885829fef0680c7f98eeb02ddacabb5a501d1cde6ece36de5dab8fd31f48699f31df8ea8fc509fdce859708d881bbcb0897a5e7c502f2d5e99902dd8ccd9701deb3bf8f0195cec5d34a91958521d9a0eb149bfa8d0acbcc9306acb9a102f1dacb7b9e997488976582cb21d699218e81149a8f0997c106cfcd0387eb018e000501be0137fd1f8d230b9907001a01be01df01000504d701d102000b9f29c909861e92f39ef4b1128babc5dfb7089cb6d9f1990683e3eccabd02dee7c8d0b301d2be91fd856ea0c6af9b328ee5e6f51e88f0a4930a82fae1b108dcd5b7dd089bd78c9302f49cbd9f02dec7d9b101dfaad7f901969edd954ab8f2d321eba8bd14a6e58b0ad1a2d506afecd702f3a0dd7be09f74c6b165b8dd21e89f218e8114a4f9099cb706cfcd0389bd0192000601de019b1f8d230b9f06001a01de01d001020000160e18080f190f040518160101020a0207020101140000001d00070dcf010011bd02000ba729d109861ea8ada0d7a912989b93cdff08a2a3ceddd106888986c4d502e0e19a9f9b01d3d3f692dd6eef80f7c332b2bacdcd1e9ea394fb0a8a8bdca908e2f087f508a1c3bcfb02f6a5ada702e0c194a901e0c9ceb1019789d1ed4aedefbb2283b2d514b59eb30ad8ebad06b4b19f02f5a8f57cb8a77599a96680f52280a7218e8114b3b109a2ff06cfcd038bd50194000601bb01c31f8d230ba706001a01bb01bc01000604b001ab29d509861eb38aa1c8e5129ed2fac5a308a59a8993ed068a9bd3c1e102e1de8386cf01d49ee89dc96f969e9bd732c4a580f91ea8fccdaf0a8dd499e508e5fdb08108a4b9d5af02f7a9e5ab02e1bdf1e501e19989cd0197bf8c994b88adef228fb7e114bcbb870adccfd906b6d3c302f6ad817ce4ab75c2e566a581228cab218e8114bacd09a6a306cfcd038ce1018e000601bb01d71f8d230bab06001a01bb01b30101000011af02000bad29d709861eb8b8e281c312a1eeee80f508a6d5a6aefb068ba4fa80a702e29cb7baa901d4c4a1a2ff6fa9ecede132cd9a9acf1eaea9a9c90a8fb8b8c308e7c4848708a5f4e1c902f7ec81ad02e1fca0c301e1c0e79b60000504c0014b95cd892295baa714c089b10a8ec2e104f0e3e102e186c97cfaad728faf2292ad218e8114be9b27000701ba018da702000601ba01e11f8d220bad06001a01ba01ae0102000011a102000bb329dd09861ec8c4a3abdd12abc2c8b3eb08ab86fe80a5068ec0edbbf902e3d7d4d5b701d5b4ccb3a16fe4d8e3ff32e7f9e7d11ebeafbe970a94e594dd08ec98809908aaa6869702f9b2d5b302e3b7acdd01e2b8808566f6c5eb478b88f922a7c1f913b1c8a10a93eeff04f3adff02d6ae8d7dbcb3728faf22a4b3218e8114c985018b00070386018ef901e795728538ff1f8d220bb30e001a01b701a0010006038601bf29e909861ee8dba6809112bee9fd99d708b3eaada2f90694f8d4b39d02e6ce8f8bd301d795a2d3e570dab0d0bb339db981d51edebbe7b30a9fbecd9108f5bff8bd08b388cfb302fcbffdbf02e6adc59101e4a6b1d967e2f3d747d5f49d22cbd19d13c5fce50a9ec7bb04f8c2bb02d6ae8d7ec0bf728faf22c8bf218e8114ded90daecb06f4f303929d01f1ab798b39bb1f8d220bbf0196001901cf0111850101000006021a0a0e160b0f300c070612000804d50110f102000bc929f309861f83c3e89be712cef5bec3f108bb92bfaabf069aa794ebfb02e986958e9501d8d0bfeef371bcb9eaed33ca8382831ef99bb4b50aa8b3e6e708fda19cdb08bab08cb502ff8b89c902e8e5aee701e5ed85df5b000601b80194a2fb22e9ddfb13d6fdf30aa7bbed04fce8ed13000501b801aec9728faf22e6c9218e8114f0df0e000701b80194fb02000601b801ed1f8d220bc906001a01b801f001020000000bcb29f509861f88f2a8d4c512d291b1ffc308bccddcc5cd069bb0bbaac102e9c4c9c1ef01d8f5f8f4a971d088bcf733d2f89bd91efec890cf0aaa9885c508fee7f0e108bbeb98cf02ffcda5cb02e9a3ddc501e694e3ad5d000601b801a0dfc122efe0c113dab1a90aa99ff704fdd6f713000501b801c4cb728faf22eccb218e8114f4ad0e000701b80195c102000501b80139f71f8d220bcb07001a01b801eb01000604da01cf29f909861f93cfa9c68112d8c998f6e708bfc496fbe9069dc388a7cd02eac1b2a9a301d9c0eaff9571f7a5e18b33e4e2cf851f89a1c9830aade0c3810981f598ed08bee1b1830380d1ddcf02eaa0bb8101e6e49ec956000601e401b9d8cd22fbe5cd13e198950aace88b04ffb38b02d6ae8d7ff0cf728faf22f8cf218e8114fbc926000701e50196cd02000601e5018b1f8d220bcf06001a01e501e301010000241403180118110402012b11010103020204120000001302112019181405140416030c28000a04b6010bd129fb09861f98fde9fedf12dbe58cb2b908c0ffb496f7069eccaee69302eaffe6dcfd01d9e6a484cb728af4b39533edd7e8db1f8ecea59d0aafc4e1df0983bbecf308c09cbd9d038193f9d102eadee9df01e78bfc9757000601bd01c695932381e89313e4cbcb0aaecc950580a19513000601bd0186d1728faf22fed1218e8114ff970e000701bd01979302000601bd01951f8d220bd106001a01bd01df0101000001070081000bd529ff09861fa3daeaf09b12e29cf3a9dd08c3f5eecd9306a0defbe39f02ebfccfc4b101dab1968fb772b291d7a933ffc29c871f99a7ddd10ab38d9f9b0986c994ff08c392d5d1038298b1d502ebdbc79b01e7dbb7b361000501b90148df8e9f238ded9f13ebb2b70ab294a90581fda914000601b901b2d5728faf238ad5218e811586b30e000701b901989f02000601b901a91f8d220bd506001a01b901d701000501b9010bdb2a8509861fb3e6ac9ab512ebf0cddcd308c8a7c69ebd06a3faef9ef102edb7ecdfbf01dba1c19fd972ecfdcdc7349aa1e9891fa9adf29f0ab8b9fbb5098b9d919108c7c3fa9f0383df85db02ed96d3b501e8d2d09d01938de7cb4984c3f1239ff4f113f5ccd90ab7c0c70584c7c702d6ae8d0180f4db728faf239cdb218e8115919d0daecb06cfcd0399f101e795798b3ac71f8d220bdb0b810aaf0983038101e701a5694d372321150f0b070503011310cb010101b600310101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 165 0xf8b0200050601056b010f810200050601f90100050601eb0100052901d1021306010c0c1206180905030202021918090602020202010118050ecf020300000ec92400050601c30100050601c10100050601a501000506019f01000506019d010005060193010005060185020100000e830700051e01f9020c0e0d18018c040f200d0b01010c050df7020300000def1900050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block64 (.nil))
      36 189 0x10e10212101802481404120309070404040e1200052401d90100050601cd0100051e01b50205030101012221066b0c0d240d0407011005020000109f02010000109102060e05111e0218160117080b071403021005108f020300000ffb3a00050601f10100050601e90100050601df0100050601d30100052001cb0207181217030d08040115051106010d010a0112050200000fbf1b00050601b90100050601a301000506019d010005060195020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1409,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xf8d021004164a14040b1e020203010c050f8b020300000f18000576010f810200050601f90100050601eb0100052301d102040402292d0204020101012b15010402010112050ecf1800052f01c90100050601c50100050601c10100050601a50100051d01a102012a070c0c0d0403301401080c050e9f020300000e9d180005060193010005060185020100000e830700051f01f902150f10140418111e010b15020e010e050df7020300000def1a00050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block66 (.nil))
      36 186 0x10e302070a2401010a1f0402010e0a210708011300062401d90100050601cd0100051e01b502190718360b05021008120609020802041005020000109f0201000010910211040e010c162b07161a17020c05108f020300000ffb3600050601f10100050601e90100050601df0100050601d30100052001cd020f0103030102011c1430270801090805010212050200000fbf1b00050601b90100050601a301000506019d010005060195020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block63 (.cons fangEightIntervalAt1327component_02Block65 (.nil)))
      26 611 0x11fb0213020101011206110628020711040317010214010101160511f91d00051f01f102090a072d020106270101010a0d011502010c0c01140511ef1a00053f01eb0201020c060611060f3714070d08020101100502000011e11900050601d30100052101bf020103020f0a186c1a18150c01020c0a01100511bd0203000011b51c00050601b10100050601a30201000011890700051f01f30215300601181101270d01130303010e0510f10203000010ef0201000010e5020122002401010c03b901020403010118010901811c02170c0d020c08031214000801d601f902000b8f29b909861de7ff9baec111f1ccaa82a70890dcf098a905fb99b8d68d02daf4a5b2e301d092c9d1d56d83d19ecb31c7bc99c51dde8ac2c309f4d8ebc108d0a097ad088ffeaac302f08add8f02dad4e3c101dceceb890194c8f3e549cef98321bb948d1489f2bb0ac291a506a6e3c702ef90ad7ab08f73a0c164a8ad21b88f218e81148889098fa706cfcd03858d0192000601d601cb1f8d230b8f06001a01d601f8010200000e0302110c1304010b032119130516031016000701c30111ef02000b9329bd09861df2dc9c9ffd11f88490f9cb0893d3aacec505fdac85d39902dbf18e9a9701d0ddbbdcc16daaeec2df31d9a6ccf11de8e3faf709f8a1a8fd08d3adbfb90892f4c2f702f18f959302dbd1c0fd01ddbca6a50194feae9149e9b7b721c7999914918f8f0ac5f5d106a985eb02f094b97adc9373c9fd64ccb921c493218e81148fa50992cb06cfcd03869901e795728537df1f8d230b930b810aaf0983038101e701a5694d372321150f0b070503011311ee010201bc000b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block68 (.cons fangEightIntervalAt1327component_02Block67 (.nil)))
      26 190 0x11fb0215371810010403260703020b04050102100511f91700051f01f102420401191810080607020206012f010208070404140511ef1a00054101ed020e0a0e25050512040318170a05080201100502000011e11900050601d30100052301bf02191815020f0a2d0316020901060105010101120511bd0203000011b71e00050601b10100050601a30201000011890700051f01f3021104060d2301160218230c0118010e0510f10203000010ef0201000010e702012200310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_02Block70 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_02Block69 (.cons fangEightIntervalAt1327component_02Block60 (.cons (fangEightIntervalAt1327component_02Block51 hcut01) (.cons fangEightIntervalAt1327component_02Block50 (.cons fangEightIntervalAt1327component_02Block49 (.nil))))))
      25 141 0x11bf020e0b03163a090402011107110512020102010102140511bd1b00052101b50100052101a7020c0208091f1810030203300a07050102100511a50203000011931c000506018b02010000118702060103010101011e02270172043b0f01100502000010f90201000010df02080d05012f260902182307080c0510dd0203000010c902013e002f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1327component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1327component_02Block70 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1455 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1401 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1327component_02_closed hcut01)
