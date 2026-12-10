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
  private theorem fangEightIntervalAt1327component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1611,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 527 0x92a010b02040401010128080f1c02031008070e03100107011605021900092901e9020100000ce7020302010115020a0e120403710402310c030204041405021f000a01d201d32cc90986028f8cfb9ecd018e80d8f7d340c69193bd26dda3f28b0cf4b6d0d90b9e9fc4e5099f9dd6b703dfb596f7038ab4c7bd029fd38de10182dffacf4ef0f4d92bcad3c515c1da810ba2b59f058fd2b10389b1b7019fb1f77290f92685d325f3cd16e9e50ab08b069ea303bad96f000601cc019f1f8d1d0cd306001a01cc01e7010100000601030119170a0c0201541e010201012c0202010c09020218000000060102021108130418016f0819180c0d1032000501010801b001cb0986018e979389d540d0abca9b26e3b3dfdd0cf6bbf59f0ba082fab31d000601aa01e080fe9104000601aa01a080cbd70182f4d0f909000501aa01d1c5d303001101aa019fcb9103000601aa0125f3cd03001501aa011c0cd50ccd05001801aa01e501000a01aa01080801050901e1020200060192010cd52cd1098640ef8ea6c526f5eefdc30cfccfd4c10ba5b0ccad09a0d8e2d103e1e5c48f038af2f69b02a189dc890183b2fba74efdb19f2be6a98d15c58db70ba499a90590ba870389efd101a0978f72a2ff268bd52685d316edb30ab1dd069ea303bb9f01d9db72853fa91f8d1b0cd50cd30aaf0983038101e701a5694d372321150f0b07050301130cdf0101018d000f0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 832 0x1b420117091e1211071811050101050b04010101021205021500134101f90100050601f50100050601ef0100050601ed020100000ce70211020201015503010105010d152007011005021b000901010b05aa01c92cb9098603bfaff493d3028cb6ac8be5018ccd9d98bb3ff4c7b9d526acaaefb30ce48ea5910b9085f0bd0997f699b503dad7a5bf0387fcdde7029ce7c9d90181badbd74eb2c5fb2b93c99d15b0d8f30b99c0ed058bcc830386fab5019de8bf71b6db25e7c925e1c716d7df0aa7f1069ea303b7fb75000501a2013eed1f8d1e0cc907001a01a201f701000601a201cd2cbd098603c0bea28dbf028d8be1a1d9018cf9fc8bc74088f2cb8926b8c4e09f0ce896f5b50b93cb8391099aecb1e903dbeeabdb0388f9bba3029dc29a9d0181e3f4d34ecbbf872ba1a6f115b7bfdf0b9d8981058d9baf0387f6e9019e9adb71dae725f3cd25e1c716defb0aab95069ea303b987750006019c01811f8d1e0ccd06001a019c01f3010006019c01d32cc30986028e8bf182c7018dbd8ab89940a7b3a59726caebc9c10ceea3edeb0b98f2df8f099f9dd6b703ddd0f585038ab4c7bd029eca93830182a1da8d4ef0f4d92bb5f3af15c1da810ba2b59f058fd2b10389b1b7019ee6857290f92685d325e1c716e9e50ab08b069ea303bad96f0006019c019f1f8d1d0cd306001a019c01ed01000502da010cd52cc50986028eb6cbcdc1018dd3b9f1df40b1c8edf126d0f8c1f70cf0a895fd0b9ad5a8b909a0d8e2d103de9cb893038af2f69b029ef7bba50182b6a6cb4efdb19f2bbce29915c58db70ba499a90590ba870389efd1019eff9372a2ff268bd525e1c716edb30ab1dd069ea303bb9f70000601be01a91f8d1d0cd506001a01be01eb0101000013051330051201010101010d2201010b0d01120000000201020e220d0d130f21170302020e2a000a0197010cdb2ccb098640d089c7ff26e39fab990cf6b58eb30b9ffd84b709a58a879f03dfff81bd038cae82b5029fffb48b0182f48c854fa2e6f12bd1aed715cfa7d90ba9c5c70592f189038baa9f019fcabd72d991269ddb25e1c716f89d0ab6d3069ea303bcf101d9db72853fc71f8d1b0cdb0cc70aaf0983038101e701a5694d372321150f0b07050301130ce50101018d00150101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 915 0xd830200383801050601ff0100050601fb0100050601f50100050601f3020100000ced0208001707d5010d8102000cc72cb1098603bd93989ffb028b8bc1dffd018bf3dfb2a33fcbf196ed2693f78ddb0cdbfd84c90b88fbcb950996bb8d9b03d8a999870387beaf89029bb2a8d10180e8a9df4ea689b52af88df515ada5bd0b97dce3058ae4ad0386bc9b019d848771a4d525e1c725cfc116d4910aa69f74000501a901b501000601a901e31f8d1e0cc706001901a9010d8001020000010700810cff02000cc92cb3098603bdda8d9ad5028bb687f6b3018c8a8493ad3fd681f1c3269a8190f50cde80b0a70b8adda89b0997f699b503d8f4b8890387fcdde7029bdfbb9f0180fcecb14eb2c5fb2afef9bb15b0d8f30b99c0ed058bcc830386fab5019d9d8971b6db25e7c925cfc116d7df0aa7f1069ea303b7fb0184000501a5013eed1f8d1e0cc907001a01a501fe010200000cfb02000ccd2cb7098603bee7f79089028c8b94a39f018cb6cdd5c13feaa3a6ef26a69597a90ce28787e30b8ea0e2a7099aecb1e903da8af68d0388f9bba3029cb9e0bb0181a5f1d54ecbbf872b8cd0c715b7bfdf0b9d8981058d9baf0387f6e9019dcf8d71dae725f3cd25cfc116defb0aab95069ea303b9877f0006019c01811f8d1e0ccd06001a019c01fa01020000000cd32cbd0986028d8ae6e6c1018cf9bbf8df4088d5b6f126b8b3a0f70ce8918afd0b93c5f9b9099f9dd6b703dbecd393038ab4c7bd029dc198a50181e3b9cb4ef0f4d92ba1939915c1da810ba2b59f058fd2b10389b1b7019e9a937290f92685d325cfc116e9e50ab08b069ea303bad9760006019c019f1f8d1d0cd306001a019c01f3010006019c01d52cbf0986028db5acfcf7018d8fe0d9e94092e691c726bebda4910cea94b6db0b95a7d6bf09a0d8e2d103dcb7f295038af2f69b029deeaaf30181f7fc9d4efdb19f2ba7fedf15c58db70ba499a90590ba870389efd1019eb39572a2ff268bd525cfc116edb30ab1dd069ea303bb9f6f0006019601a91f8d1d0cd506001a019601f10100050196010cdb2cc50986018dd2cefd8740b198a1c926d0dbaddf0cf09eb9f50b9accedd109a58a879f03de99cf9b038cae82b5029ef5e2dd0182b5c4934fa2e6f12bbcc1b115cfa7d90ba9c5c70592f189038baa9f019efe9b72d991269ddb25cfc116f89d0ab6d3069ea303bcf101d9db72853fc71f8d1c0cdb0cc10aaf0983038101e701a5694d372321150f0b07050301130ceb0101019300190101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1092 0xd8d020005060185020100000d830700050601ff0100050601f90100050601f7020100000cf10208001c09a2010cc12ca7098607cd9e959a9703bab0cfbab90289b6e2efef018b84a7ccf13f999dd1bf25f5c4fdd90cd1eca9f30b8092f9f7099289e8cd03d5b0fdfd038683a2ef0299d0cbcb018081dcc54e80d3e32ad5f49715a38b9b0b92b0c50588adab038581cd019c86fd70eec325cfc125c3bd16c9a70aa1a9069ea303b5e37c000601af01c51f8d1f0cc106001a01af018b010103000701af018502000cc72cad098607d0f183baa103bc84eaa68f028ab68cca89018bc780bf973fb7c685b92687dd9cef0cd7f4b4a50b85b6b8c10996bb8d9b03d79292eb0387beaf89029ad7d88d0180bf90e34ea689b52aeab0a115ada5bd0b97dce3058ae4ad0386bc9b019cd1eb71a4d525e1c725c3bd16d4910aa69f79000501a901b501000601a901e31f8d1f0cc706001a01a9018401000801a9010d8302000cc92caf098603bccbc8ca81028ae0c592e7018bdd9e8ff93fc1d3c1b7268de5a7a10cd9f78d8b0b8797cdaf0997f699b503d7dd99e50387fcdde7029b84dca30180d3cced4eb2c5fb2af199cf15b0d8f30b99c0ed058bcc830386fab5019ceae571b6db25e7c925c3bd16d7df0aa7f1069ea303b7fb7a000501a9013eed1f8d1e0cc907001901a9010d8202000901a901ff02000ccd2cb3098603bdd98591e5028bb5b6a4a3018c89d9b1bd3fd5eeb9b32699f5bc850cddfcbed70b8ad9f78b099aecb1e903d8f3a7d90388f9bba3029bdee4cf0180fcc5814ecbbf872afeecab15b7bfdf0b9d8981058d9baf0387f6e9019d9cd971dae725f3cd25c3bd16defb0aab95069ea303b98779000601a901811f8d1e0ccd06001a01a901fe01020000010700810cf902000cd32cb9098603bfad9ffdbb028cb4dffebd018cccb2a3e33ff496edad26ac8ddb9b0ce484c9890b8ffdb5d5099f9dd6b703dad4bcc7038ab4c7bd029ce5f1910181b9f99f4ef0f4d92b93a8b515c1da810ba2b59f058fd2b10389b1b7019de7c77290f92685d325c3bd16e9e50ab08b069ea303bad901830006019c019f1f8d1e0cd306001a019c01f801020000000cd52cbb0986028cdf98c79b018ce2cff4c53ffea4a9ab26b295e5cd0ce687a1ef0b91decac309a0d8e2d103db9fc3c1038af2f69b029d92f5a70181ceb5a94efdb19f2b9a91e315c58db70ba499a90590ba870389efd1019e80c172a2ff268bd525c3bd16edb30ab1dd069ea303bb9f760006019c01a91f8d1d0cd506001a019c01f5010005019c010cdb2cc10986028ddec2a1b5018da5a8e6eb409cccdda526c4ae84e30cec8faca10b9782898d09a58a879f03dd80d8af038cae82b5029e9a81e901a6de9ddf4fa2e6f12baecded15cfa7d90ba9c5c70592f189038baa9f019ecbaf72d991269ddb25c3bd16f89d0ab6d3069ea303bcf101d9db72853fc71f8d1d0cdb0cbd0aaf0983038101e701a5694d372321150f0b07050301130cef01010199001b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1597,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block2 (.cons fangEightIntervalAt1327component_01Block1 (.cons fangEightIntervalAt1327component_01Block0 (.cons fangEightIntervalAt1327component_01Block3 (.nil)))))
      16 548 0xd8d020100000d870211011e0d33011708151004080c050d85020300000d85021007122e1a2d0101080b010203010e050d83020300000cff3800050601f90100050601f70100052601f10202001104ac011c1c010d1d01f30100050601ed020100000ceb0208000e03e4010ccd2cbf098603c185db8cd1028db6d0a197018d90b69dc940938d81e726bed4cdf10cea9c99fb0b95aeb8df099aecb1e903dcba92f50388f9bba3029defd8930181f8cafd4ecbbf872ba898ff15b7bfdf0b9d8981058d9baf0387f6e9019eb3f571dae725f3cd25e7c916defb0aab95069ea303b987760006019c01811f8d1e0ccd06001a019c01f1010006019c01d32cc50986028eb6f4b6c9018dd3cfa2d740b1d2c9f926d0feacaf0cf0aa8ee50b9ad78181099f9dd6b703de9d80ab038ab4c7bd029ef7e6cd0182b6baa34ef0f4d92bbce8e115c1da810ba2b59f058fd2b10389b1b7019effab7290f92685d325e7c916e9e50ab08b069ea303bad96f0006019c019f1f8d1d0cd306001a019c01eb010005019c010cd52cc70986028ee1d5e8af018dea82a4b140bbe9e1ff26d78ca1990cf2aee0b30b9cb9eeb709a0d8e2d103dee8cfbd038af2f69b029fa5968b0182cb8a854efdb19f2bc3d8d715c58db70ba499a90590ba870389efd1019f98bd72a2ff268bd525e7c916edb30ab1dd069ea303bb9f01d9db72853fa91f8d1d0cd50cc90aaf0983038101e701a5694d372321150f0b07050301130ce901010199001b0101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1351 0xda102000506019d01000506019501000506019301000506018f010005060189020100000d87020c05071f3802041a012d02020c050200000d810209031811030103150348301815031302030112050cff020334001501010b089c01bd2c95098607c2a5cab9f903b5b3fef7b70286b8e5e1a10189bc9cf5ff3ebea4b5d125befca0970cbfd48add0af0a8be99098f93d09903d08dbfb3038586c5b30296bba6857ec9bfeb4de7dad72a98bff9159ca4af0b8ee8b10683bfff5d000601aa01a6b370cab725c3bd2599af16c28b0a9e85069ea303b4d717000601aa01b11f8d1f0cbd06001a01aa019f010100000d9b02000cc12c99098607c4da8c85ad03b6c09cdfc302878cf7d2f50189e8a6a5ab3ed2a8d6e525cafee7a30cc3d4f7e10af3e6eecd099289e8cd03d1a2a4ef038683a2ef029794c9a97ef28a874e80d3e32aa683ad15a38b9b5f000501aa0188adab03000501aa019ad7ef70eec325cfc12599af16c9a70aa1a9069ea303b5e318000601aa01c51f8d1f0cc106001a01aa019a01000501aa019502000cc72c9f098607c8a8eeb6bb03b892c9bbd502888b92bdb3018aaab4acad3ef0af88c325dd82d1f50cc9d69ba70af984b79b0996bb8d9b03d381bd890387beaf8902989abe9f7faef9b14ea689b52abaa8bb15ada5bd59000501aa018ae4ad03000601aa01a28971a4d525e1c72599af16d4910aa69f11000501aa01b501000601aa01e31f8d1f0cc706001a01aa0194010200000d9302000cc92ca1098607c9c38f9c9503b8d8d8afdb0288b59bb69d018ac0b984833efab1998d25e383f5bb0ccbd6d1e90afae3cfb50997f699b503d3cbefe70387fcdde70298c78ff17fc39ebf4eb2c5fb2ac18a9515b0d8f35f000501a7018bcc8303000601a701bae771b6db25e7c92599af16d7df0aa7f1069ea303b7fb17000501a7013eed1f8d1f0cc907001a01a7019201000505c2010ccd2ca5098607cbf7d0e7c903b9e4f697e7028989ada7f1018aecc2b3af3f8eb5baa125ef86bcc70ccfd7beed0afea1ffe9099aecb1e903d4e0d5a30388f9bba30299a0b3957febe8db4ecbbf872acecdc915b7bfdf56000501a2018d9baf03000501a2019beca371dae725f3cd2599af16defb0aab95069ea303b98718000601a201811f8d1f0ccd06001a01a2018d01010000000cd32cab098603bbb7a2f3f9028a87c892af018baed0bab13facbbebff26818aa7990cd5d8e2b30b83bfc8b7099f9dd6b703d6bfedbd038ab4c7bd029aa6a88b46000601d001f0f4d92ae2f2d715c1da810b000501d0018fd2b103000601d001b6bd7290f92685d32599af16e9e50ab08b069ea303bad917000601d0019f1f8d1e0cd306001a01d00187010100001f0401090f0a39110c170f0502040e000000191c1918140101010d050716100203040101122a000a02d2010cd52cad098603bbfdb1e7ff028ab1d18b99018bc4d592873fb6bdfcc926878bcadf0cd7d998f50b859ee0d109a0d8e2d103d78aa09b038af2f69b029ad2f9dd40000501a9014efdb19f2ae9d4b115c58db70c000501a90190ba8703000501a9019ccf9b72a2ff268bd52599af16edb30ab1dd069ea303bb9f18000601a901a91f8d1e0cd506001901a9010d8501010000010700810cff02000cdb2cb3098603bdcfdec491028bafebf5d7018c86e399893fd4c4aea726998fb5b10cdddabcbb0b8abca99f09a58a879f03d8e9b8b5038cae82b5029bd8eed301a5a391c54fa2e6f12afdf9bf15cfa7d90b82abeb0592f1890380d1e3019d99b572d991269ddb2599af16f89d0ab6d3069ea303bcf101d9db72853fc71f8d1e0cdb0caf0aaf0983038101e701a5694d372321150f0b07050301130cfe010201ad001f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1585 0xdb502000caf2c8309860a91b6eaa98307b7b9a3a6cf03b0bcf8e3810283be95a1e70187f5f2e0f93de491a0b72588f0e0a10cadd0a08b0ae0cfe4af0984f5fae303caeff6e50381d1fea10293a9c7a37d92f1ed4d90b2ed29dbd0cf1584bcb50b82abeb05fae6f968000501aa0198c7e56fcc8d2599af258dab16a8e90a92c7069ea303b0ed18000501aa013deb1f8d200caf07001a01aa01b401000503fb01a502000cbd2c91098607bfeeabcf9d03b4a6c2afd30285e3f4cfe501898fe1d4bb3eaa89bdd525b2ec8bb30cbbced9910aece694bd098f93d09903cef7b1bf038586c5b30295e19dd97ea0c7d74de7dad72a8aed9d159ca4af0b8ee8b10681c6bb61000501a70199f4bf70cab725c3bd258dab16c28b0a9e85069ea303b4d718000601a701b11f8d1f0cbd06001a01a701a401000605a501c12c95098607c2a289b6a103b5b2b2ea8f0286b7eba6890189bbdce3973ebe87a1b925beeae0ef0cbfcea0a50af0a3b4c1099289e8cd03d08be6eb038683a2ef0296baa48d7ec984e34e80d3e32a98aca115a38b9b0b92b0c50683bd975d000601aa01a5eb70eec325cfc1258dab16c9a70aa1a9069ea303b5e317000601aa01c51f8d1f0cc106001a01aa019f010100000d9902000cc72c9b098607c5efd690e703b7849bc1e90287b5dda7bf0189fdd5b9a13edc83f78f25d0e8e1890cc5cdcb830af5bfa4c70996bb8d9b03d1eab6ed0387beaf890297bfeddb7f85e0b54ea689b52aaccae715ada5bd5f000501aa018ae4ad03000501aa019aefed71a4d525e1c7258dab16d4910aa69f12000501aa01b501000601aa01e31f8d1f0cc706001a01aa019801000501aa019702000cc92c9d098607c789c584a903b7ca93df870287dfd8d2d1018a93d380cf3ee682e98125d6e88be70cc7cdaecd0af79df4c90997f699b503d2b4d1c30387fcdde70297ecb0f57f99fefb4eb2c5fb2ab3aaa915b0d8f359000501aa018bcc8303000601aa0188c371b6db25e7c9258dab16d7df0aa7f1069ea303b7fb17000501aa013eed1f8d1f0cc907001a01aa0196010200000d9302000ccd2ca1098607c9bda2ebad03b8d68499c30288b3cfa8f5018abfce8fab3efa80cce525e2e6e1a30ccbccf5e10afadb94cd099aecb1e903d3c986ef0388f9bba30298c5b7a97fc2bc874ecbbf872ac0e9ad15b7bfdf5f000501a2018d9baf03000501a2019bb9ef71dae725f3cd258dab16defb0aab95069ea303b98718000601a201811f8d1f0ccd06001a01a2019201000505cf010cd32ca7098603baa7ecf19d0289b1c1aaab018b81c6e5b53f97fda2bb25f4e4e1bd0cd1cca0bf0afff784d3099f9dd6b703d5a7d6f1038ab4c7bd0299cb80f740000601a201f0f4d92ad587f315c1da810b000501a2018fd2b103000601a20183f17290f92685d3258dab16e9e50ab08b069ea303bad917000601a2019f1f8d1e0cd306001a01a2018b01010000000cd52ca9098603baede58ebb0289dbbcd5bd018b97c4ace33fa1fc94ad25fae48c9b0cd3cc84890b81d5d4d509a0d8e2d103d5f1f1c7038af2f69b0299f7c49146000501d4014efdb19f2adbe7b515c58db70c000501d40190ba8703000601d4019cc772a2ff268bd5258dab16edb30ab1dd069ea303bb9f17000601d401a91f8d1e0cd506001a01d4018901010000050e010127241503172401070101030110000000130102020d08041812010f0603010201011818191400000031000801b901db2caf098603bcbfcde695028ad9aed6f3018bd9bd82ed3fbff8ea83268ce28cb50cd9cbaee70b86f1c4db09a58a879f03d7d0c1c9038cae82b5029afd8ddf3f000601b701a2e6f12af085fb15cfa7d90b000501b70192f18903000501b7019ce6c972d991269ddb258dab16f89d0ab6d3069ea303bcf118000601b701c71f8d1e0cdb06001901b7010d83010100000703010101154511080513050c0704021017000701a4010cf902000ce52cb90986028cab97aecd018cc7b0e7d33ff1f3a3bd26aadee28b0ce3caa0d90b8fcad4e509acb1c4a103dac3c6f7038ee5ec8b029cdbdde101a4edd7994fe195cf2b91e3c515e0a8e70afee3d70596f7b702ffd5af019de1f773b3af26bbe5258dab178aa30abeed069ea303bfcf01d9db72853ff91f8d1d0ce50cab0aaf0983038101e701a5694d372321150f0b07050301130cf80102019d00250101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block6 (.nil))
      21 126 0xdb50200050601a50100050601a101000506019b01000506019701000506019301000506018d01000506018b020100000d85020209000506010301010101010600051201ac050203010201010202611417020101010122050200000cfb02020110080c0c180f02061801180e0102070112050cf902033200270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block7 (.nil))
      21 109 0xdb50200050601a50100050601a101000506019b01000506019901000506019301000506018d01000506018b020100000d850207291814020135050403010101020101010112050200000cfb0201020102011f18170178250b08050802010112050cf902033a00270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1725 0xdc302000cab2bf709860a87cbf69ae707b09e89f1c303ad99a7b3cd0281c2b19efb0186f281b4e53da897f58b24e4f4dfed0ca1d1cacf0ad69884a30981ffe2af03c7b2d6e10380d5a0e502919eb4877c99bac94cf7b9e129b393c314fdd5c90afee3d705f582e568000601ad01b3e16fa881258dab24f5a316a1cd0a8fa3069ea303afe117000601ad01d71f8d200cab06001a01ad01c201000605db01af2bfb09860a8aedb7b8bb07b2d0a08fe703aea4bd92e9028295f1bebf01879de082a13dbc88de8f24f0ebd2890ca5cec6830ad9d383c70984f5fae303c8c6abed0381d1fea10291f780db7cc1ddb54d90b2ed29c0c9e71584bcb50b82abeb05f6f8a163000501d50197e4ed6fcc8d2599af24f5a316a8e90a92c7069ea303b0ed18000501d5013deb1f8d200caf07001a01d501bd01010000150402241d1d050c0903150f0c010e0000000204020102020112110c01185d1a3f050501122a000a0bed010cbd2c89098607baffedf9e503b28bc9a08b0284ba92aced0188b6eb91b33e81d3cddd259acbe1eb0cb3c3f5f90ae5e1c185098f93d09903cccb95d7038586c5b30294ad8d817dced7af4de7dad729efc7e5159ca4af0b8ee8b105fdd3b35e000601ab0190d770cab725c3bd24f5a316c28b0a9e85069ea303b4d717000601ab01b11f8d1f0cbd06001a01ab01ad01000505a801a902000cc12c8d098607bdb284988903b396deffa702858dd2ccb10188e2c9deef3e95c4b6e125a6c2d4870cb7c0f1ad0ae99cc0a9099289e8cd03cddeeae3038683a2ef029585d9d549000603fd0180d3e329fcfe8915a38b9b0b92b0c505ffc8ef13000501ae0199c1e370eec325cfc124f5a316c9a70aa1a9069ea303b5e318000601ae01c51f8d1f0cc106001a01ae01a801020000010700810da302000cc72c93098607c0fda5c5bf03b4e7bfce9102868af2fbd70189a497d3893eb3add4a725b8b4ffb10cbdbcaabb0aeeb4ff9f0996bb8d9b03cfbcaab50387beaf8902968accd37eb3aebd4ea689b52a918fbf15ada5bd63000501a7018ae4ad03000601a7018bb571a4d525e1c724f5a316d4910aa69f11000501a701b501000601a701e31f8d1f0cc706001a01a701a201000606ca01c92c95098607c296b0d4d103b5ad8abddf0286b4d38bb90189ba86f9e73ebda688e925beb0b8bf0cbfbae8950af092bef10997f699b503d08694fb0387fcdde70296b6f2fd7ec7bff34eb2c5fb2a97ead115b0d8f355000501a8018bcc8303000601a801a3fb71b6db25e7c924f5a316d7df0aa7f1069ea303b7fb17000501a8013eed1f8d1f0cc907001a01a8019f01000506bf010ccd2c99098607c4c8c6f2f503b6b8a09cfb02878893aafd0189e5e5c7a33ed196f1ed25caa7aadb0cc3b7e3c90af3cdbe95099aecb1e903d199ea870388f9bba302978fbfd146000601ab01cbbf872aa5a0f515b7bfdf0b000501ab018d9baf03000501ab019ad58771dae725f3cd24f5a316defb0aab95069ea303b98718000601ab01811f8d1f0ccd06001a01ab019b010100000d9502000cd32c9f098607c893e8a0ab03b88980ebe5028885b3daa3018aa7b3bbbd3eef808fb325dc99d6850cc9b39cd70af8e5fd8b099f9dd6b703d2f7a9d9038ab4c7bd029894b2cf4f000601ab01f0f4d92ab9b2ab15c1da810b000501ab018fd2b103000601ab019ed97290f92685d324f5a316e9e50ab08b069ea303bad917000601ab019f1f8d1f0cd306001a01ab019401000501ab019302000cd52ca1098607c9acf3afbd03b8cecbdbb30288af93ea85018abda2e29b3ef8f8c3f525e2958f930ccbb1dab10afac3bcdd09a0d8e2d103d3c1949f038af2f69b0298c0d8f949000501a5014efdb19f2ac08dbd15c58db70c000501a50190ba8703000501a5019bb79f72a2ff268bd524f5a316edb30ab1dd069ea303bb9f18000601a501a91f8d1f0cd506001a01a50192010200000d8d02000cdb2ca7098603ba9facaa9d0289acb499ab018afef0d6b53f96e1e1bb25f487babd0cd1ad93bf0affdbfbd309a58a879f03d59ed3f1038cae82b50299c5cbf7490006019c01a2e6f12ad49ef315cfa7d90b0005019c0192f189030006019c0180f172d991269ddb24f5a316f89d0ab6d3069ea303bcf1170006019c01c71f8d1e0cdb06001a019c018c01020000000ce52cb10986028afd94e895018bec9d988b3fc8bbe8852691f0d8830cdba5c8810b88afb9ed09acb1c4a103d88fe8cf038ee5ec8b029ba38bc901a482e2c14fe195cf2af5e6cd15e0a8e70af7d3af0596f7b702fddcc7019cfbcf73b3af26bbe524f5a3178aa30abeed069ea303bfcf01d9db72853ff91f8d1d0ce50ca30aaf0983038101e701a5694d372321150f0b07050301130d810101019f00290101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block9 (.nil))
      23 92 0xdc30200050601bf0100052001af0205010201010203160217197102022c01120d12050200000dab1b00050601a30100050601a101000506019d01000506019701000506019301000506018d020100000d83020109002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block10 (.nil))
      23 94 0xdc50200050601bf0100052201af0203020318181001045b1205020403181701090f0114050200000dab1d00050601a30100050601a101000506019d01000506019701000506019501000506018d020100000d83020109002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1900 0xca32beb098609fde7b2c1eb07a987c796d703a9f7e695f901ffc7f0c0af0185eee5ccb13cecc5b9ff24c19089990c95dad8b30acbe786b708fc93b1c703c3f7d7bd02fedbe5ed028f94ce8b01a482e2c15ab1c4d9298af0d718d3aa810cf4e59f06fad7fb03c2e1b70196a0bd7f9eed6edfe924f5a324e99f1693950a88db069ea303adc90186000601ad01af1f8d210ca306001a01ad01d10100060b9301ab2bf309860a84a8a4ebb307adeaac8abf03ac8db6f9910280eebac8d70186c686a6893d949a91a724d8f68ab10c9dd283bb0ad2dae49f0981ffe2af03c69ea1b50380d5a0e50290c5add37bf0fdbd4cf7b9e129a5d4bf14fdd5c90afee3d705f38c8963000601b00182b56fa881258dab24e99f16a1cd0a8fa3069ea303afe117000601b001d71f8d200cab06001a01b001c701000504b901c302000caf2bf709860a87c8de809707b09bdec4b303ad989faadd0281c1dfcceb0186f1d6d2f53da884bcfb24e4e98afd0ca1cdd8ff0ad694d3930984f5fae303c7b1c6b10381d1fea102919dddb77c9993994d90b2ed29b386b31584bcb50b82abeb05f580f567000501ab0197b3b16fcc8d2599af24e99f16a8e90a92c7069ea303b0ed18000501ab013deb1f8d200caf07001a01ab01c201000504b401b302000cbd2c85098607b8c8cf8f8903b0fe8cd8a70283e5a19bb101888aafefef3dedb8d5e1258ebbcd870cafbec4ad0ae29f97a9098f93d09903cbb587e3038586c5b30293d384d549000501de014de7dad729e1f589159ca4af0b8ee8b105fbd9ef14000501de0198dee370cab725c3bd24e99f16c28b0a9e85069ea303b4d718000601de01b11f8d1f0cbd06001a01de01b2010200000402030101010201012e020201721904012b020e0d01160000001705030815181701100304150416011405011232000a0ac8010cc12c89098607bafa81c8fd03b288f589f30284b8c69fc50188b6809cdb3e81a381b5259aaecdd30cb3ba99f10ae5d9869d099289e8cd03ccc8acdf038683a2ef0294abb4b946000601ab0180d3e329efa6fd15a38b9b0b92b0c505fdcedb13000601ab018fdf70eec325cfc124e99f16c9a70aa1a9069ea303b5e317000601ab01c51f8d1f0cc106001a01ab01ad01000506d501a702000cc72c8f098607bec48d9feb03b3d991d4a50285b5bde5e30188f7b8dffd3e9f82c2f325ac9b8ec50cb9b3da970aeaefeccb0996bb8d9b03cea5a4990387beaf890295affc8f49000601ab01a689b52a83b1eb15ada5bd0b97dce30680bdfd13000601ab01d99971a4d525e1c724e99f16d4910aa69f11000501ab01b501000601ab01e31f8d1f0cc706001a01ab01a601000506cf01a502000cc92c91098607bfdce6bce503b49ec5ed8b0285df90a7ed01898da0f6b33ea8f7d8dd25b294ceeb0cbbb1c4f90aeccce4850997f699b503ceeef6d70387fcdde70295dc948149000601af01b2c5fb2a8a8ae515b0d8f30b000501af018bcc8303000501af0199f1d771b6db25e7c924e99f16d7df0aa7f1069ea303b7fb18000501af013eed1f8d1f0cc907001a01af01a401020000010700810da102000ccd2c95098607c28e98f6d903b5a9ae9ed70286b2b5ac810189b8f1a39f3ebce284b125be87cfb70cbfad9abd0af086d2f9099aecb1e903d0829bd30388f9bba30296b4c3e553000601a801cbbf872a97bcd915b7bfdf0b000501a8018d9baf03000601a801a2d371dae725f3cd24e99f16defb0aab95069ea303b98717000601a801811f8d1f0ccd06001a01a801a00100050594010cd32c9b098607c5d8a4cdc703b6f9cae9890287afacf29f0189faa9e6c13edac1c5ef25cff490a90cc5a6dae30af59db9a7099f9dd6b703d1df938d038ab4c7bd0297b98bbb46000601a801f0f4d92aabc7c715c1da810b000501a8018fd2b103000501a8019aec8d7290f92685d324e99f16e9e50ab08b069ea303bad918000601a8019f1f8d1f0cd306001a01a8019901010000000cd52c9d098607c6f0fdeac103b7beff81ef0287d8ffb4a9018a9091fcf73ee4b6dbd925d5edd0cf0cc7a4c5c50af6fab0e109a0d8e2d103d2a8e5cb038af2f69b0297e5a3ad4c000501a5014efdb19f2ab2a0c115c58db70c000501a50190ba8703000601a50184cb72a2ff268bd524e99f16edb30ab1dd069ea303bb9f17000601a501a91f8d1f0cd506001a01a50197010100000d9102000cdb2ca3098603b98f9bcca10288d5f6fac7018ad1cac0993f82969d9725e7da91c10ccd9e85eb0afc91978f09a58a879f03d485dd85038cae82b50298e9eb83490006019f01a2e6f12ac6abaf15cfa7d90b0005019f0192f189030005019f019bce8572d991269ddb24e99f16f89d0ab6d3069ea303bcf1180006019f01c71f8d1e0cdb06001a019f0190010200000d8702000ce52cad0986028aa693c4f9018bbed3b0a73fb3e08aa92685b9d2ff0cd7939bd50b84e1ecb109acb1c4a103d6f5f9bb038ee5ec8b029ac6e2bd01a3cda8954fe195cf2ae7e89115e0a8e70af48b9b0596f7b702fce093019cc8bb73b3af26bbe524e99f178aa30abeed069ea303bfcf01d9db72853ff91f8d1d0ce50c9f0aaf0983038101e701a5694d372321150f0b07050301130d86010201a2002d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block12 (.nil))
      25 98 0xdd30200050601c90100050601c30100050601b30100052001af02021209181813020101010c0c10050302160112050200000da71b00050601a50100050601a101000506019b010005060199010005060193020100000d87020109002f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block13 (.nil))
      25 98 0xdd30200050601c90100050601c50100050601b30100052001af0202023310080f01030101010119170a0c030112050200000da91b00050601a70100050601a101000506019b010005060199010005060193020100000d87020109002f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1559,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2091 0xde102000c9f2bdf098609f4868783bf07a1f3afe8fb03a6d7ad819501fdce81b3f30184ebf4c5ed3cb186b783249db787b50c89e7d7e70ac1b9b9db08f99d999303c0bde8c902fddf88b1028d8bbedf01a3cda89559d994f528e2dafb18bb9cfd0ce895a306f8b5d703bfa8db01958dc97ef5b16ebbdd24e99f24d197168bf90a85b7069ea303acbd0189000601ad019b1f8d210c9f06001a01ad01e001000609ee01a32be3098609f7a4b086c307a4a39ada8f03a7e1bad7c101fea0f081a7018597a8b1b93cc4e3e7f724a9a2a4e10c8de0e1cb0ac4f187ef08fc93b1c703c1d0ada502fedbe5ed028de3b4e37ad08cad4cc5c7c928f0848f14f087f10af7d3af05ebb7b963000501ad0195bea56edfe924f5a324d1971693950a88db069ea303adc918000601ad01af1f8d200ca306001a01ad01db01000604c301ab2beb098609fde1828ccb07a982f0bcb703a9f5d6849901ffc6cd9c8f0185ee9088d13cec9ec9df24c0f8dfb90c95d2f5930acbe0a4970981ffe2af03c3f5b6dd0380d5a0e5028f93a0eb7ba083a54cf7b9e1298ad6b714fdd5c90afee3d705ef9ed163000601b4019fdd6fa881258dab24d19716a1cd0a8fa3069ea303afe117000601b401d71f8d200cab06001a01b401d1010103000709fd01cd02000caf2bef09860a80ffab8fcf07abb2dbadcb03aaffe3dac5028099bbe9c3018699c3f49d3cfffbfad324cce3fce50c99cbfef70acf97f2ab0984f5fae303c587fbb90381d1fea1028feb96ef7bc7fee14d90b2ed2997ffcb1584bcb50b82abeb05f1929d67000501e20196d0b96fcc8d2599af24d19716a8e90a92c7069ea303b0ed18000501e2013deb1f8d200caf07001a01e201cc01000508c901060301010105290101156f06040119170d0108020216000000180a0218090324180a0b16090d030203102a000a0c98010cbd2bfd09860a8ca9bada9d07b3da91b9d103aee393c8df0282bbbef8b90187b1b9ace73dc582e5e924f69ba3bf0ca7b3e1950adb9ac3f1098f93d09903c988ebfb038586c5b302929ef3fd4c000501a8014de7dad729c6cfd1159ca4af0b8ee8b105f7e6e714000501a80197fafb70cab725c3bd24d19716c28b0a9e85069ea303b4d718000601a801b11f8d200cbd06001a01a801bb0100050ae3010cc12c81098607b689fcaae503afeda19f8b02838eadc5ed0187dced98b33dd8e096dd258286c0eb0cabaceaf90aded29285099289e8cd03ca9bb0d7038683a2ef0292f6ea8146000601ab0180d3e329d3f8e515a38b9b0b92b0c505f9dab313000601ab01abd770eec325cfc124d19716c9a70aa1a9069ea303b5e317000601ab01c51f8d1f0cc106001a01ab01b7010100000db102000cc72c87098607b9d1dcd4c303b1bcb5e0cd02848ad3b9fb01889dfaf9e53df6aca08b2593e7aced0cb1a2b9cf0ae3e5c7a30996bb8d9b03cbf797e10387beaf890293fadb874f000601ab01a689b529e7f6c315ada5bd0b97dce305fcc7e513000501ab0198f4e171a4d525e1c724d19716d4910aa69f12000501ab01b501000601ab01e31f8d1f0cc706001a01ab01b001000505c301af02000cc92c89098607bae9d28d8d03b281bccbe30284b48ae0d50188b3d4efcb3e809af8c52599dcfbc30cb39efec10ae5c1aead0997f699b503ccc0ba8f0387fcdde70294a6d68949000601a801b2c5fb29eecb8d15b0d8f30b99c0ed05fdc1cb13000601a8018d8f71b6db25e7c924d19716d7df0aa7f1069ea303b7fb17000501a8013eed1f8d1f0cc907001a01a801ae01000605c301cd2c8d098607bd99bcfea103b38bcaa28f028586f9ae890188df88db973e93f8a9b925a5c898ef0cb79888a50ae8f8fcc1099aecb1e903cdd2feeb0388f9bba30294fecc8d45000601c101cbbf8729fbf4a115b7bfdf0b000501c1018d9baf03000501c10199bdeb71dae725f3cd24d19716defb0aab95069ea303b98718000601c101811f8d1f0ccd06001a01c101a901010000170a0f112b1601161815010203010e14000705ac010da302000cd32c93098607c0e19da7ff03b4dadee3d10286839fa2970189a096bcc93eb1c4b2e725b7a984f10cbd8dd6fb0aee8cb1df099f9dd6b703cfaee5f5038ab4c7bd029682bd934a000601af01f0f4d92a8ff1ff15c1da810b000501af018fd2b103000601af0186f57290f92685d324d19716e9e50ab08b069ea303bad917000601af019f1f8d1f0cd306001a01af01a201020000010700810da102000cd52c95098607c1f992e0c903b59fe5cee70286acd6c8f10189b5f0b2af3ebbb38ba125bd9ed3c70cbf8a9bed0aefe898e909a0d8e2d103cff888a3038af2f69b0296aeb89553000501ab014efdb19f2a96c6c915c58db70c000501ab0190ba8703000601ab019fa372a2ff268bd524d19716edb30ab1dd069ea303bb9f17000601ab01a91f8d1f0cd506001a01ab01a0010200000d9b02000cdb2c9b098607c5c0f38aa703b6eefa90a90287a8fcbcff0189f6fe93e13ed8ff94cf25ceffbfc90cc4ffeac30af4fbce8709a58a879f03d1d3efad038cae82b50297b2a99b4f000601a201a2e6f12aaac4a715cfa7d90b000501a20192f18903000501a2019ae8ad72d991269ddb24d19716f89d0ab6d3069ea303bcf118000601a201c71f8d1f0cdb06001a01a2019a01020000000ce52ca5098603b9c89ca8970288f890fec1018ae3bfe0df3f8aa8cef125eccbc8f70cceeec2fd0afdc6d1b909acb1c4a103d4c29b93038ee5ec8b02998e90a501a2e2b3bd4fe195cf2acbeb9915e0a8e70aecfaf30596f7b702fae7ab019be29373b3af26bbe524d197178aa30abeed069ea303bfcf01d9db72853ff91f8d1e0ce50c970aaf0983038101e701a5694d372321150f0b07050301130d8f010101a500310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block15 (.nil))
      27 123 0xde10200050601dd0100050601d30100050601cd0100051a01bd021a0e201a111a0525040601010c050200000db91500050601b10100050601af0100050601ab0100052501a5021f0201010111110e180c03020201010101251d0814050da3020300000da120000506019b020100000d9102010900330101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block16 (.nil))
      27 165 0xde10200050601dd0100050601d30100053901cf02230e0a0d0201010601100818060b070110050dcd1600054b01bd02110301041b100811010411061b11101010050200000db91900050601b10100050601af0100050601ab0100053c01a50215040601081010101011040e0b1a180110050da31600051b01a302110202030e020811072907300f01070210050da1020300000d9b020100000d9102012400330101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1553,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2152 0xc9f2bd9098609ef95b1a4a9079ea9a4928d03a58790b6e301fcd189edd50184aabc82cb3c93a6f5c5248bcac6c30c83ee97c10abca2d3ad08f99d999303bee0f18f02fddf88b1028c86f78979ebf0a74caccebd28ced08d14e9a1850af48b9b05e6d4cb65000601b001c48f6ebbdd24e99f24bf91168bf90a85b7069ea303acbd17000601b0019b1f8d200c9f06001a01b001e7010005068501e302000ca32bdd098609f2b28e9a8507a0d7f9acd903a690da88d701fda3cfd2810184d5dabd9f3ca6facab12497aff9b70c87e5a8bd0abfd8c8f908fc93b1c703bff2edd302fedbe5ed028cdec1e57a93d88b4cc5c7c928dbf2d914f087f10af7d3af05e8c79f67000501c80194f4d36edfe924f5a324bf911693950a88db069ea303adc918000601c801af1f8d200ca306001a01c801e2010200002d0f141c11020101020118180a0c010215000801e0010dd902000cab2be5098609f8ebc885bd07a5b5a3e1f103a8a3edacbf01fec8db9ad90185ac97b2c73ccea1f48924aefadf9f0c8fd3cab50ac6c4b4910981ffe2af03c296e6db0380d5a0e5028e8dd79d7ae3a7d34cf7b9e128f6b7f114fdd5c90afee3d705ecacc768000501df0195d5db6fa881258dab24bf9116a1cd0a8fa3069ea303afe118000601df01d71f8d200cab06001a01df01d801020000110604030927240201030103010c0121020e0606140000002f390704041918070702010201020201102e000b0b8e01af2be9098609fc88a4fb9907a7e3f8fcbd03a9adb6feb301ff9ba0ff850185d7b5ed9b3ce1f5c8f524bae092930c93cadbb10ac9faa9dd0984f5fae303c3a8e39f0381d1fea1028ee5a1f97b8b8fb74d90b2ed2983dabd1584bcb50b82abeb05ee9f9b63000501ae0196869f6fcc8d2599af24bf9116a8e90a92c7069ea303b0ed18000501ae013deb1f8d200caf07001a01ae01d3010006048701bd2bf709860a87acea979b07b087a399c703ad8ef8dd890281bc959e9f0186eee0bac13da6dab1ef24e48384a90ca1abd6e30ad5f785a7098f93d09903c7a7d78d038586c5b3029197e7bb4b000501b1014de7dad729b293c7159ca4af0b8ee8b105f4f0c114000601b101b08d70cab725c3bd24bf9116c28b0a9e85069ea303b4d717000601b101b11f8d200cbd06001a01b101c3010005048101bf02000cc12bfb09860a8ac9c78cf707b2b5f8b49303ae98c2aefd02828edb82cb018799fef5953dbaae86db24efe8b79d0ca5a2e7df0ad9acfaf3099289e8cd03c8b9d3d1038683a2ef0291efb2974f000601a80180d3e329bfb69315a38b9b0b92b0c505f6e39513000501a80197e0d170eec325cfc124bf9116c9a70aa1a9069ea303b5e318000601a801c51f8d200cc106001a01a801be01000605a601c72c81098607b5fbf89c8503afe6f0e9eb02838ac3d98d0187daeccd933dd7ebc5fd2581c0c3cb0cab95c1990adebdeba50996bb8d9b03ca94ceb70387beaf890292f2e2a145000601a801a689b529d3aa8515ada5bd0b97dce305f9cf9313000601a801a9b771a4d525e1c724bf9116d4910aa69f11000501a801b501000601a801e31f8d1f0cc706001a01a801b701010000000cc92c83098607b793a2e9ab03b0abd5d2e50283b3e6cba30187f0bbeabd3de1d5b0b32587b39d850cad9189d70ae098e68b0997f699b503caddccd90387fcdde702939ec7cf4c000601ab01b2c5fb29d9fbab15b0d8f30b99c0ed05fac8bd13000601ab01c1d971b6db25e7c924bf9116d7df0aa7f1069ea303b7fb17000501ab013eed1f8d1f0cc907001a01ab01b501000505da01b102000ccd2c87098607b9c1f883f703b1b59fa4d9028486acafcf01889bdaa5913df5a9859f259398cff90cb1889ad30ae3cedbd7099aecb1e903cbefc99d0388f9bba30293f692ab49000601ab01cbbf8729e79df715b7bfdf0b9d898105fcbb9113000501ab0198f29d71dae725f3cd24bf9116defb0aab95069ea303b98718000601ab01811f8d1f0ccd06001a01ab01b001000505d401ab02000cd32c8d098607bd87f7ebe903b383cddfc70285829586910188dcc7fd8f3e92e6c4c125a4f0dca70cb6faf48d0ae8dfcc89099f9dd6b703cdcac483038ab4c7bd0294f9c2b549000601a801f0f4d929fb91e915c1da810b000501a8018fd2b103000601a801bb837290f92685d324bf9116e9e50ab08b069ea303bad917000601a8019f1f8d1f0cd306001a01a801aa01020000000cd52c8f098607be9fa2b98f03b3c8b2c8c10285abb7f8a70188f2979ab93e9cd0aef725aae3b5e10cb8f6bccb0aeabac6ef09a0d8e2d103ce93c2a5038af2f69b0295a5a7e34c000501dc014efdb19f2a81e38f15c58db70c000501dc0190ba8703000501dc0199d3a572a2ff268bd524bf9116edb30ab1dd069ea303bb9f18000601dc01a91f8d1f0cd506001a01dc01a7010100001202010103282008040201040518180c07010104140000001f0102320f0908040601020101010c2319011230000a02eb010cdb2c95098607c1e5a2a18103b596e183af0286a7a0cee90189b384f2b73eba8dee9925bcbbc28f0cbee996850aefcbb7a109a58a879f03cfeebd8b038cae82b50296a8d7ed46000601a501a2e6f12a95d78115cfa7d90b000501a50192f18903000501a5019a9c8b72d991269ddb24bf9116f89d0ab6d3069ea303bcf118000601a501c71f8d1f0cdb06001a01a501a1010100000d9702000ce52c9f098603b7eed990910287f5cf89d7018a9f9185893eeb9f82a725d9f981b10cc8d380bb0af8929d9f09acb1c4a103d2dbb4b5038ee5ec8b029883d2d301a2929bfb4fe195cf2ab6edbf15e0a8e70ae7ced50596f7b702f9acdd019b95b573b3af26bbe524bf91178aa30abeed069ea303bfcf01d9db72853ff91f8d1e0ce50c910aaf0983038101e701a5694d372321150f0b07050301130d96010200000d81020304112018030510050407010c050cff020301bf00350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block18 (.nil))
      31 352 0xdf30200050601e90100050601e50100053f01db0202490f02030201011106010a0704020d0c0112050dd9020300000dd5020b030a010101014619012b021001010202020301143400054101c50100050601bf0100050601b90100050601b70100050601b30100050601ab0100050601a90100051d01a3020a01020710081502019d0528030c010e050200000d97020100000d83020120003201010801c0010df302000c972bd1098615cce3ed96df09e8dbf7b8f10799cbf9dcf503a2f3fd92fb01fbabfea4fd0183d3ff8da33bebffcbed23f3ffe0db0bfbfff5c90ab5b6e89508f3b0e8ab03bcbcf88702fbe5cdb9028ad7e1d101a2e2b3bd58f2cb9b28b48af5189fa0930cd9c1cd06f3f18f03bba9950193e3877ea2b96df3c524d19724bf9115fdc109feef069ea303aaa501d9db72853cf31f8d220c970c910aaf0983038101e701a5694d372321150f0b07050301130df2010201b800070101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block19 (.nil))
      31 147 0xdf30200050601e90100050601e50100053901db0211040619360a04010101080b35020e050dd9020300000dd5020e0406180108021c17040202172502020408122e00053c01c50100050601c10100050601b90100050601b70100050601b30100050601ab0100050601a90100051801a3021b1c2a2f1702070907090a050200000d99020100000d8302011b003b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2419 0xb050402020c0d16100a080601030103010147021400000007031d18090a055a090907040d220e0d1029000b05f801972bcd098615c5d4acc3a309e5bdceb5ed07979c8eebe103a1e9efbccf01fad98fd7c90183a8cba1d73bd8a29af923e894c3af0bf886ebe50ab1ff9a8108f3b0e8ab03bbaab3ab02fbe5cdb90289ffebcd01a2e2b3bd58d5a3ef28a6e1e11897a1870cd5a9d906f3f18f03ba97810193b2ab7ea2b96df3c524d19724b38d15fdc109feef069ea303aaa5018a000501b3013cf31f8d220c9707001a01b301f701000601b3019f2bd5098615d3e7d588cb09ebf4f88fc5079bf7f1d89903a3fca8859701fbfde4e9c10183feebd5df3bffbcc9f123ffd7c5f70bfff2c1fd0ab8e8e4b908f99d999303bdcdcc9302fddf88b1028baec7a579c3dacb4caccebd28c19e9914e9a1850af48b9b05e4dfdf69000601ad0193936ebbdd24e99f24b38d168bf90a85b7069ea303acbd17000601ad019b1f8d210c9f06001a01ad01ed01010000000ca32bd9098609ef90ccfcb1079ea5e38eb503a585c4a9bb01fcd08fb2bd0184a9fbefe33c9389e1ad248bb9879b0c83e8ad890abc9dc9d508fc93b1c703bedf98c702fedbe5ed028c85f59179ebb59f4cc5c7c928cebcb514f087f10af7d3af05e6d1e36a000501b10194c3c76edfe924f5a324b38d1693950a88db069ea303adc918000601b101af1f8d200ca306001a01b101e70101030006079901000cab2be1098609f5c7f6d68907a381c5faed03a797fcf28301fdf4e4c4b50185809ca3eb3cbaa490a524a2fc89e30c8bd483a10ac387948d0981ffe2af03c182b1af0380d5a0e5028db4d0e97abaeac74cf7b9e128e8f8ed14fdd5c90afee3d705eab5eb65000601de01a4af6fa881258dab24b38d16a1cd0a8fa3069ea303afe117000601de01d71f8d200cab06001a01de01dd0101000013031238151b0412010118010c0000001403190810180c060302012e010d0401020102010101162c000a0ed6010caf2be5098609f8e3cbc2f507a5afb7b18903a8a19996a701fec78f8db10185abacbdef3ccdf1a7e124aeddcb870c8fc9eead0ac6bbf9a90984f5fae303c293fde30381d1fea1028e8bfed54c000601b10190b2ed28f697891584bcb50b82abeb05eca7ef13000501b10195d4e36fcc8d2599af24b38d16a8e90a92c7069ea303b0ed18000501b1013deb1f8d200caf07001a01b101d901000502df01c902000cbd2bf309860a8484b4bfef07add084aeeb03ac81bc95a50280e7a48ce30186c2a598fd3d92bfb9f324d7f2efc50c9da6a5970ad2b4dbcb098f93d09903c691c999038586c5b30290bddf8f4f000501ae014de7dad729a4c0eb159ca4af0b8ee8b105f2f6fd14000501ae0196fe9970cab725c3bd24b38d16c28b0a9e85069ea303b4d718000601ae01b11f8d200cbd06001a01ae01c8010006048801c12bf709860a87a089acdb07affdf5e58703ad8ad8b9c90281b9ced5df0186edb5b3813da68cd1af24e3d4b0e90ca19c90a30ad5e9c0e7099289e8cd03c7a395cd038683a2ef0291958cfb4b000601ab0180d3e329b1df8715a38b9b0b92b0c505f4e98113000601ab01aecd70eec325cfc124b38d16c9a70aa1a9069ea303b5e317000601ab01c51f8d200cc106001a01ab01c3010005048201bd02000cc72bfd098607b3c2dff6b103aed8c2efff0282b58ec3990187ae8dda873dc3c0b4c924f5a6d2df0ca78cf0f50adaf8d8d10996bb8d9b03c8fdc89b0387beaf8902929891dd49000601af01a689b529c5ccb115ada5bd0b97dce305f7d412000605b10197f79b71a4d525e1c724b38d16d4910aa69f12000501af01b501000601af01e31f8d1f0cc706001a01af01bc010009048201bb02000cc92bff098607b4d9d8d1bf03af9d9182910282dea3e7d70187c3d5e7893dcda780a724fb97b3b10ca987e6bb0adcd38b9f0997f699b503c9c6aeb50387fcdde70292c3e8d349000601a801b2c5fb29cc9bbf15b0d8f30b99c0ed05f8cd8913000601a8018fb571b6db25e7c924b38d16d7df0aa7f1069ea303b7fb17000501a8013eed1f8d1f0cc907001a01a801ba01000605ad01cd2c83098607b787ca87db03b0a6ada6b50283b0ceb0d30187eee6818d3de0f497e32586f8f4d50cacfdd1c70ae087f0bb099aecb1e903cad7fae90388f9bba302939b96bf45000601ab01cbbf8729d9b9db15b7bfdf0b9d898105fabf8d13000501ab0198bfe971dae725f3cd24b38d16defb0aab95069ea303b98718000601ab01811f8d1f0ccd06001a01ab01b501000505a701af02000cd32c89098607baccb4998503b1f497dceb0284ac8e9e8d0188afbea8933dfea7fafd2598cb96cb0cb2eeb2990ae59788a5099f9dd6b703ccb2adb7038ab4c7bd02949e9ba149000601af01f0f4d929eda78515c1da810b000501af018fd2b103000601af0188b77290f92685d324b38d16e9e50ab08b069ea303bad917000601af019f1f8d1f0cd306001a01af01ae01020000010700810dad02000cd52c8b098607bbe3acf49303b2b8e5eefd0284d5a3c2cb0188c586b5953e888ec6db259ebbf79d0cb4e9a7df0ae6f1baf309a0d8e2d103ccfb93d1038af2f69b0294c9f29753000501ab014efdb19f29f3f69315c58db70c000501ab0190ba8703000601ab01a0d172a2ff268bd524b38d16edb30ab1dd069ea303bb9f17000601ab01a91f8d1f0cd506001a01ab01ac010200000da702000cdb2c91098607bfa89785bd03b486d0a5b30285d0e3b085018985dedc9b3ea5c2a9f525b08e99930cbada88b10aec80d2dd09a58a879f03ced5c69f038cae82b50295ccf6f94f000601a201a2e6f12a87e3bd15cfa7d90b000501a20192f18903000501a20199e99f72d991269ddb24b38d16f89d0ab6d3069ea303bcf118000601a201c71f8d1f0cdb06001a01a201a601000502bb010ce52c9b098603b6ddd7808d02879ecde6bb0189f1c79da53ed6c3a4cb25cdc1fcad0cc4c0d48f0af4c4cfe309acb1c4a103d1c1c5a1038ee5ec8b0297a7a9c74000050199014fe195cf2aa8ef8315e0a8e70c000501990196f7b70300050199019ae2a173b3af26bbe524b38d178aa30abeed069ea303bfcf1800050199013ff91f8d1e0ce507001a0199019b010100000d8702000cf92caf0986018bc9989fb93fb8c599f72688a9c2e10cd88debcb0b85ccc9ef09bb80bea503d799c3a50393d5bfb7029adc8ee301a1dce1cf50ddf38b2aeb868f1682ab830ae486c1059f849302f8b0a9019cd4a574e7eb26f7f924b38d17aeaf0daecb069ea303c58b01d9db728540dd1f8d1c0cf90c8d0aaf0983038101e701a5694d372321150f0b07050301130d860102019c00390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block21 (.nil))
      33 332 0xe810200052201f9020405020202021916020a020c1601270304031801141700052a01ef0100050601e90100050601df0100051e01db021d07241310010a07060129070a09020410050200000dc91900050601c50100050601bd0100050601bb0100050601b70100050601b10100050601ad0100050601a701000506019d020100000d87020109003701010801bc010c912bc7098615bb85ee8fa509e0d48f92cb0793d7a4dab703a09c85869901f9ddcfea8f0182e7f2fad13bbaeeb7df23d6c2a1b90bf2968b930aacf0829708eeffc3dd03b9d080dd02faaac19f0288fce6eb01a2929bfb58a9ccf92892f4b7188baca10ccf8aff06f0bdd903b8bd970192e9dd7de49f6dbdb324bf9124b38d15f2d709f9f9069ea303a8d301d9db72853cd51f8d220c910c8d0aaf0983038101e701a5694d372321150f0b07050301130dff010101b400070101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block22 (.nil))
      33 157 0xe810200052001f9027601172e040a03040103020f0a061b040b01121500052601ef0100050601e90100050601df0100051a01db02211719181e0b0106020d07030c050200000dc91500050601c50100050601bf0100050601bb0100050601b70100050601b10100052101af0212073f090d0402010130030d0301070110050dad020300000da71c000506019d020100000d89020109003f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1543,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2610 0xc912bc1098615b0b3eed7cf09dbe983e281079091a4f2c5039ecdd6cbab01f8e1e793cd0182a785a2d33b9db0f8bd23c4ea958b0beca3b1d90aa7df91e508eeffc3dd03b7f585f702faaac19f0287f9b6e101a2929bfb57fde7cb27ff80c517ffb3c30cc8ea9d06f0bdd903b6e2e50192a0f77de49f6dbdb324bf9124a18715f2d709f9f9069ea303a8d3018c000601b701d51f8d220c9106001901b7010e8702000604a401972bc7098615bafd8bc68909e0d090f1a70793d4aec28303a09adafb8d01f9dce9e3bb0182e7bdc0a53bbad691cb23d6b3d7ad0bf2919d8f0aacebe4e308f3b0e8ab03b9cecca102fbe5cdb90288fbfac701a2e2b3bd58a9a8ed2892e483188ba2b50ccf85eb06f3f18f03b8bbe30192e9a17ea2b96df3c524d19724a18715fdc109feef069ea303aaa5018a000501b6013cf31f8d220c9707001a01b601ff010005049b01f502000c9f2bcf098615c989b2848109e784a2b0af0798ade681ab03a2ac8bbae501fb80eda3a30183bdb392bd3be1dd88b323edeb85850bf9f981d70ab3d1fe8b08f99d999303bbf0d4d902fddf88b1028aa9ffcf7987ba814caccebd28ad93ab14e9a1850af48b9b05e1f0bd6d000601b701c9d96ebbdd24e99f24a187168bf90a85b7069ea303acbd17000601b7019b1f8d210c9f06001a01b701f4010203000606f201000ca32bd3098615d08fc5a2fd09ea9eab8ff3079adac1e0ff03a3b4e3dad101fbd2ef83970183e8adfbc93bf5a0c3e723f9c6dbf10bfdecf3fb0ab7858adf08fc93b1c703bd81d8f502fedbe5ed028b81829379af80fd4cc5c7c928baaaff14f087f10af7d3af05e3e1c96b000501ae0193f9f56edfe924f5a324a1871693950a88db069ea303adc918000601ae01af1f8d210ca306001a01ae01ef010006048d01ab2bdb098609f0d2bccefb079fb3f9a0a703a5c6949aa901fcf6f2c2ff0184bea3cde13c9ca7bacf2490fe89c90c85d4d8c30abdeba4870981ffe2af03bfa3e1ad0380d5a0e5028caf879b4b000501b1014cf7b9e128d4daa714fdd5c90afee3d705e7c3e114000501b10194daad6fa881258dab24a18716a1cd0a8fa3069ea303afe118000601b101d71f8d200cab06001a01b101e5010005089801e102000caf2bdf098609f3ecc5aebf07a1e0d4fffb03a6ceecba9501fdc8f4a2f30184e99eb6ed3cafeaf683249cd9e0b50c89c8cae70ac19eb0db0984f5fae303c0b4e5c90381d1fea1028d8689df4f000601ae0190b2ed28e1f1fb1584bcb50b82abeb05e9b4ed13000501ae01958ac96fcc8d2599af24a18716a8e90a92c7069ea303b0ed18000501ae013deb1f8d200caf07001a01ae01e0010006049101bd2bed098609ff87e3fced07a9fd968ee103aaada1a9cf01ffe7fab2c90185ffcca6d73cf49785f924c5dad0af0c979e9ae50acd919d81098f93d09903c4b0b4ab038586c5b3028fb6d2cd4b000501ae014de7dad7299084e1159ca4af0b8ee8b105f080d714000601ae01b3ab70cab725c3bd24a18716c28b0a9e85069ea303b4d717000601ae01b11f8d200cbd06001a01ae01cf010006049101c12bf109860a82a1ecdcb107aca9f1eeb503abb5f9c9bb0280b9fc92bd0186aac78fe33d87dac1ad24d1b6a79b0c9b928d890ad0c4a9d5099289e8cd03c5c1b8c7038683a2ef02908dd5914b000601b50180d3e3299d9cb515a38b9b0b92b0c505f1f1e313000501b50196e3c770eec325cfc124a18716c9a70aa1a9069ea303b5e318000601b501c51f8d200cc106001a01b501cb01000908b501c502000cc72bf709860a8788f9ebd707afecfbbdf303ad82fdf99d0281b4fee2ab0186eaffadb53da4ffdabb24e2ffe9bd0ca0fff8bf0ad5d0fcd30996bb8d9b03c79afef10387beaf8902919098f74f000601ae01a689b529b0fff315ada5bd0b97dce305f4dbb513000601ae01abf171a4d525e1c724a18716d4910aa69f11000501ae01b501000601ae01e31f8d200cc706001a01ae01c401000608af01c92bf909860a88d5fe9bb907b183a9addd03adc7aa89930281ddffd2a5018780bce1fb3daee1b89524e8edd4f30ca2f9f1d10ad7aac2fd0997f699b503c7e3c0ff0387fcdde70291bbda994b000601a801b2c5fb29b7cbdd15b0d8f30b99c0ed05f5d3fb13000601a801c3ff71b6db25e7c924a18716d7df0aa7f1069ea303b7fb17000501a8013eed1f8d200cc907001a01a801c101010000000ccd2bfd098607b3b0858db103aed082a8ff0282b081b2990187abb7cb873dc2a4f3c924f4c9abdf0ca6ede3f50adaddcfd1099aecb1e903c8f4c59b0388f9bba3029292dcdd4c000601ab01cbbf8729c4e3b115b7bfdf0b9d898105f7c512000602d60197f49b71dae725f3cd24a18716defb0aab95069ea303b98718000601ab01811f8d1f0ccd06001a01ab01bd01000506f501b702000cd32c83098607b6f38edcef03b09d86d8e10283ab8482870187ebefe8d93ddfca8cd7258692ee810cacdbcfab0adfeaa2cf099f9dd6b703cace8bc5038ab4c7bd029395a0c349000601ab01f0f4d929d8c6ef15c1da810b000501ab018fd2b103000601ab01bcc57290f92685d324a18716e9e50ab08b069ea303bad917000601ab019f1f8d1f0cd306001a01ab01b6010200000db502000cd52c85098607b889bcccd903b0e1b2e8d70283d484f281018881ad9d9f3de9abeab1258c80d9b70caed5c8bd0ae1c3e8f909a0d8e2d103cb96cdd3038af2f69b0293c0e1e54f000501d4014efdb19f29df92d915c58db70c000501d40190ba8703000501d40198d4d372a2ff268bd524a18716edb30ab1dd069ea303bb9f18000601d401a91f8d1f0cd506001a01d401b40102000003041d30130203061217010e010301030102120000000c043e0f181803150c0b01010c28000a04aa010cdb2c8b098607bbccc69c9703b2aeb798b90284cf87c1ef0188c1e5baf13e86d183bf259dca9bd90cb4c3b3f30ae6d0bbf709a58a879f03ccf093fd038cae82b50294c3a5cb46000601af01a2e6f129f2f69715cfa7d90b000501af0192f18903000501af01999cfd72d991269ddb24a18716f89d0ab6d3069ea303bcf118000601af01c71f8d1f0cdb06001a01af01ad01010000010700810da302000ce52c95098607c1bcabcba903b58493e88702869c8bf1d10189ad98c1cf3eb7b9d88125baefb4e70cbea591cd0aef909bc909acb1c4a103cfdadec3038ee5ec8b02969cebf5530005019c014fe195cf2a93f1a915e0a8e70adedaa30596f7b702f6f5db019a95c373b3af26bbe524a187178aa30abeed069ea303bfcf310005019c013ff91f8d1f0ce507001a019c01a201020000000cf92ca909860289b694d195018b83fecf8b3f998b818525f5b9e7830cd1e8cd810b808fdaed09bb80bea503d5aff3cf0393d5bfb70299cff8c901a18cca8d50ddf38b2ad5e7cd1682ab830bc4a2dd068ca18b0392cfa5019c86cf7cfcc926f7f924a18717aeaf0daecb069ea303c58b01d9db728540dd1f8d1d0cf90c870aaf0983038101e701a5694d372321150f0b07050301130d8d010100000d87020201030102010101103007092434210810050d85020310070f0a0d0310080802010203010810050d83020501cf003f0101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1543,2,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 134 0xe8f02000506010576010e810200050601f70100050601f10100050601e70100050601e30100050601d10100050601cd0100050601c50100050601c30100050601bf0100050601b70100050601b50100052201af020101073018060801020302010110070117010c0d14050200000da31d000506018f020100000d8902010900450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 148 0xe8f0200050601050183010e810200050601f70100050601f10100050601e70100050601e30100050601d10100050601cd0100050601c50100050601c30100050601bf0100050601b70100050601b50100053501af020818180e0314040101020329040c0f0110050200000da5020b1f110803090474310318010c050da3020300000d8f020100000d8902013800450101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1531,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2268 0xcab2bcf098609e6e7c8c0df079898dfeb9b03a2a2c2eaf501fafb8ec0930183bab2a1cd3be0ae8fa323ed8289950bf9d683870ab3b3c3fb0981ffe2af03bbe6c1a90380d5a0e5028aa3f3ff4d000501b5014cf7b9e128ac9d9b14fdd5c90afee3d705e1dfcd14000601b501c6a96fa881258dab23fcfb16a1cd0a8fa3069ea303afe117000601b501d71f8d200cab06001a01b501f501000907d201f102000caf2bd3098609e9feb985d3079ac3909ddf03a3aa9381f101fbccbecdf70183e582a8e93bf3de92c723f8d28b910bfdc683db0ab6e39fbf0984f5fae303bcf6b5950381d1fea1028afa9ff34f000601e20190b2ed28b9a7df1584bcb50b82abeb05e3cee913000501e20193f6956fcc8d2599af23fcfb16a8e90a92c7069ea303b0ed18000501e2013deb1f8d200caf07001a01e201f00102000002010201040203180c0c1848301c290410000000191a000509010f4703020101010101172c01020101011611000b038d01bd2be1098609f58ec2f6e907a2d7b9cecd03a784ebd2a301fde9a6fe950184fa9ac28b3cb7c69e8524a1aa92830c8b8e86810ac2ca9fed098f93d09903c0ee8acf038586c5b3028da8b9c94b000501b1014de7dad728e78ccd159ca4af0b8ee8b105ea948b14000601b1019dcf70cab725c3bd23fcfb16c28b0a9e85069ea303b4d717000601b101b11f8d200cbd06001a01b101df01000508ee01db02000cc12be5098609f8a5b3bbdd07a581ea819103a88cbbe99f01febad78bf90185a4eac9a73ccaf6a1a924acfa93ff0c8efe86d50ac5f9fbb1099289e8cd03c1fdfebb038683a2ef028dfee5bd4f000601dc0180d3e328f4979115a38b9b0b92b0c505ec83a713000501dc0195cdbb70eec325cfc123fcfb16c9a70aa1a9069ea303b5e318000601dc01c51f8d200cc106001a01dc01da010200000416060108102b350c07020201010e0000000c0d1d3507040201020219090e010c070501122a000b04bf01c72beb098609fd87dca38b07a8c1b2ccf703a9d7f48bd901ffb4dfa0cf0185e4e2d4913ce7fea69f24beb296f90c94e687d30acb81c4d70996bb8d9b03c3d5ec9d0387beaf89028f80a7ab4b000601ae01a689b52987e6f715ada5bd0b97dce305eeea9113000601ae01959d71a4d525e1c723fcfb16d4910aa69f11000501ae01b501000601ae01e31f8d200cc706001a01ae01d301000604b901c92bed098609fed394c5c507a9d6cae69903aa9bdc979701ffddb7a7c10185fa8ad7df3cf1d6a7f124c49a97f70c96de87fd0accd9b2b90997f699b503c49de6930387fcdde7028fabbda54b000601b501b2c5fb298eac9915b0d8f30b99c0ed05efe1df13000601b501ad9371b6db25e7c923fcfb16d7df0aa7f1069ea303b7fb17000501b5013eed1f8d200cc907001a01b501d101010000010700810dcd02000ccd2bf109860a81ea858ab907ac80fb98dd03aba3acae930280aee7b5a50186a4dadefb3d8586ab9524cfea99f30c9ace88d10ad0898dfd099aecb1e903c5add9ff0388f9bba3029081e99959000601d601cbbf87299bb6dd15b7bfdf0b9d898105f1d0fb13000501d60196dcff71dae725f3cd23fcfb16defb0aab95069ea303b98718000601d601811f8d200ccd06001a01d601cc010200006f020201010201480f041d171004020201011200000006040a03010117193026030717020e2a000a08fe010cd32bf7098607afc0c3e4c303aceee4d0cd0281a8efc9fb0186e4d2e9e53da28eb08b24e1a29ced0ca0b689cf0ad590d7a3099f9dd6b703c785c7e1038ab4c7bd029183ab8746000601a801f0f4d929af86c315c1da810ba2b59f05f4b7e513000601a801a4e17290f92685d323fcfb16e9e50ab08b069ea303bad917000601a8019f1f8d1f0cd306001a01a801c501000603fb01d52bf9098607b0d5dbfde503adb2ccdc8b0281d1c7d0ed0186f9faedb33dabe6b1dd24e78a9deb0ca2ae89f90ad6e8c58509a0d8e2d103c7cdc1d7038af2f69b0291aec18145000501ab014efdb19f29b5cbe515c58db70ba499a905f5afb314000501ab0197bcd772a2ff268bd523fcfb16edb30ab1dd069ea303bb9f18000601ab01a91f8d1f0cd506001a01ab01c3010100000dbd02000cdb2bff098607b495a4c9cb03aefe84fec50282cbcfe5c30187b9f2f89d3dc8eeb6d324f8c2a0e50ca8968af70adbf08eab09a58a879f03c9a5afb9038cae82b50292b082ef4f000601a801a2e6f129c99bcb15cfa7d90b000501a80192f18903000601a80184b972d991269ddb23fcfb16f89d0ab6d3069ea303bcf117000601a801c71f8d1f0cdb06001a01a801bc01020000000ce52c89098607b9ff9dc7f503b1d18db7fb0284978887fd0188a4bb8aa33df9a6beed2595caa5db0cb1ee8cc90ae4a7b39509acb1c4a103cc8d9187038ee5ec8b029487f0d14c000501a2014fe195cf29e9f5f515e0a8e70ad481e70596f7b702f480bf0198fc8773b3af26bbe523fcfb178aa30abeed069ea303bfcf31000501a2013ff91f8d1f0ce507001a01a201b101000601a201f92c9d098603b6f79eaae70287adf8ccf10189f9cbaeaf3eda96cfa125cfdaafc70cc59e8fed0af595fce909bb80bea503d1dcd4a30393d5bfb70297b7cc953f0005019c0150ddf38b2aabaac91682ab830bc4a2dd068698af0392cfa5019aeba37c809526f7f923fcfb17aeaf280007019c01c58b020006019c01dd1f8d1e0cf906001a019c019b010005019c010cff2ca309860288a880e1c7018ab9c3b9993ef79ed49725e192b2c10ccb8690eb0afa9dc68f09bfb1e2f303d3b4c285039590cbd10298b98e833a000601960183a8dd2abefaaf168cc5a50bc9cefb0688ff99039489f3019bb3857c80952789ff23fcfb17b999270007019601c6dd02000501960140fb1f8d1d0cff07001a019601950100050196010d832ca70986018ae493c0b53f8aced7bb25ece2b4bd0ccef691bf0afdcda1d309c2a7fba703d4c4b5f103968da98d02998fb9f7019fec9b89519ca1e92acc84f31693ac910bcd978f068aeeb5039586a7019be2f17c809527968323fcfb17c0b50daecb069ea303c7e901d9db7285418f1f8d1c0d830bfb0aaf0983038101e701a5694d372321150f0b07050301130d910101019300330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1531,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 170 0xe99020005060191010005060187020100000e810700050601f70100050601f10100052001e102110101251101180e0102072d030f0202041300072001db0100052001d50202050102071602181854241503110e0b051300072601d30100050601cd0100052001c70210010202020315030c144f0216020302010212050200000dc51b00050601bd0100050601b301000506019d010005060197020100000d9302010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1531,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 214 0xe99020005060191010005060187020100000e810700050601f70100053f01f3020801040d0409013d040730100501010210050df11600055b01e1023008101818040d020202011816010108010403010602161900052001dd0100052001d502061119181875010225080309040801010101121500053501d30100053501cf021702070b08311143090101020c050dcd020300000dc70205490b0204030201070a17090907080110050200000dc53000050601bf0100050601b301000506019d010005060197020100000d9302010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block23 (.cons fangEightIntervalAt1327component_01Block20 (.cons fangEightIntervalAt1327component_01Block17 (.cons fangEightIntervalAt1327component_01Block14 (.cons fangEightIntervalAt1327component_01Block11 (.cons fangEightIntervalAt1327component_01Block8 (.cons fangEightIntervalAt1327component_01Block4 (.cons fangEightIntervalAt1327component_01Block5 (.cons fangEightIntervalAt1327component_01Block26 (.cons fangEightIntervalAt1327component_01Block25 (.cons fangEightIntervalAt1327component_01Block24 (.nil))))))))))))
      33 273 0xe8d02000c8d2bbd098615a9addbb8d309d8cefb82bd078de4c992f1039dc4feabbf01f88fe5b3d90181fc8ab9c73b89edbd8923b98ebe9f0be8afbfb50aa4ac859108ec89aba903b6e481db02f9ade3e30287a2b49d01a1dce1cf57e0e6df27f1e8f117f7bef70cc4d7e906ee9bb503b5d2910191f0db7dbae36d99a724b38d24a18715ebbb09f6d5069ea303a7c701d9db72853cc11f8d220c8d0c870aaf0983038101e701a5694d372321150f0b07050301130e8c010201b8000c57010da102000506019d01000506019501000506019301000506018f010005060189020100000d8702024b0a390201071408050200000d81020d0202130c400402010e330601020e050cff02032c00410101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1523,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2309 0xe8102000cab2bc7098615ba93ecd7b909e0a0a5e1f70793b1a49d9303a08ae1f5fd01f9d3a193cb0182e2bc84953bb8b2c7db23d584de9d0bf1d6f4df0aacb983f30981ffe2af03b9bdd6d10380d5a0e50288f1e79756000501de014cf7b9e128919f9314fdd5c90afee3d705ddf29514000501de0192e3d16fa881258dab23e4f316a1cd0a8fa3069ea303afe118000601de01d71f8d210cab06001901de010e800200060d91010e160c2d1b150302060702020101020f00050d91010f0703030b24331305270302010101021011000b0a8801af2bcb098609e3b586958b0795da8d86f703a191d7b1d901faa49aeacf01838cefca913bcbd5d09f23e0ccfcf90bf5c4a9d30aafe6bed70984f5fae303baccea9d0381d1fea10289c7d9ab4b000601b10190b2ed289ea0f71584bcb50b82abeb05dfe09113000501b10193939d6fcc8d2599af23e4f316a8e90a92c7069ea303b0ed18000501b1013deb1f8d200caf07001a01b101fb01000505bf01eb02000cbd2bd9098609eebdd7c891079de8fbf99503a4e9f2c2db01fcbfc4db9d0184a1a3ff833c8f90ae8d248989e8bb0c8383a2e90abbc5ccb5098f93d09903bec1eee7038586c5b3028bf4a8f14f000501ae014de7dad728cbe795159ca4af0b8ee8b105e6a18314000601ae01b9e770cab725c3bd23e4f316c28b0a9e85069ea303b4d717000601ae01b11f8d200cbd06001a01ae01ea01000605bf01c12bdd098609f1d2b7fba507a091e4e2f903a5f0e7feb701fd90beb2a10184cbd7c4ff3ca2b3b6d12494d287970c86f0d7dd0abef38799099289e8cd03bfd182b3038683a2ef028cca9b854b000601b20180d3e328d8e8f915a38b9b0b92b0c505e88eff13000501b20194e9b370eec325cfc123e4f316c9a70aa1a9069ea303b5e318000601b201c51f8d200cc106001a01b201e50101000001070081000cc72be3098609f6b1c8c88307a3cf8281cf03a7bb98988101fe89f4f4e701858ba4edf93cbfa883b724a5feb5a10c8cd4e78b0ac3f79faf0996bb8d9b03c1a7dfe50387beaf89028dcb86a356000601ae01a689b528ecabcf15ada5bd0b97dce305eaf3f913000601ae01b0e571a4d525e1c723e4f316d4910aa69f11000501ae01b501000601ae01e31f8d200cc706001a01ae01dd01000608fe01c92be5098609f7fbf8e1cd07a4e3b6b6c103a7fed2f5ef01feb2b1e0a90185a0bed0f73cc8f9c7d924abe2c4cf0c8ecbc1c50ac5cdfce10997f699b503c1efa9cb0387fcdde7028df5ffad4b000601b101b2c5fb28f2ecc115b0d8f30b99c0ed05ebeaf713000601b101c8cb71b6db25e7c923e4f316d7df0aa7f1069ea303b7fb17000501b1013eed1f8d200cc907001a01b101db01000504c901d702000ccd2be9098609fb90d994e107a78c9fa0a503a985c8b1cb01ff83abb7ad0185caf296f33cdc9cd09d24b7aae3ab0c92b8f6b90ac8fbb7c5099aecb1e903c2febd970388f9bba3028ecbf1c14f000601ae01cbbf8728ffeea515b7bfdf0b9d898105edd8f313000501ae0195f89771dae725f3cd23e4f316defb0aab95069ea303b98718000601ae01811f8d200ccd06001a01ae01d601020000000cd32bef098609ffefe9e1bf07aac9bcbefb03aacff8cb9501fffce1f9f301868abfbfed3cf9919d8324c8d791b50c989d85e70acdffcfdb099f9dd6b703c4d59ac9038ab4c7bd028fccdcdf52000601ea01f0f4d92993b0fb15c1da810ba2b59f05f0bded13000601ea01bfc97290f92685d323e4f316e9e50ab08b069ea303bad917000601ea019f1f8d200cd306001a01ea01cf01010000110103021b2e020c020104051d100315030112000000021c000801010115041701780c0601020101011701082701011c14000b038d01d52bf109860a81ba99fb8907abddf0f3ed03ab93b3a9830280a59ee5b501869fd9a2eb3d82e2e1a524cebba0e30c9a93e0a10acfd6ad8d09a0d8e2d103c59ce4af038af2f69b028ff7d5e94b000501ab014efdb19f2999f1ed15c58db70ba499a905f1b4eb14000501ab0196d7af72a2ff268bd523e4f316edb30ab1dd069ea303bb9f18000601ab01a91f8d200cd506001a01ab01cd010100000dc702000cdb2bf7098607af9b8e92c303acdde3c2cd02819ed5a7fb0186dfa6cbe53d9fd7ae8b24dfe7ceed0c9ff7efcf0ad4dac5a309a58a879f03c6f3c1e1038cae82b50290f8c1874f000601dc01a2e6f129adb4c315cfa7d90ba9c5c705f499e513000501dc01979ee172d991269ddb23e4f316f89d0ab6d3069ea303bcf118000601dc01c71f8d1f0cdb06001a01dc01c6010200000101030101321404551b040b121813030102120000001313090118180905020303020c240f04010202011430000a058c010ce52c81098607b581949afd03afaf8997f30282e985c1c50187c9a7badb3dcfef83b524fcdc9bd30ca9c9b3f10add8c989d09acb1c4a103c9d9b2df038ee5ec8b0292cf9eb946000501a2014fe195cf29cdf8fd149eb5e10accf1bf0596f7b714000503dc019895df73b3af26bbe523e4f3178aa30abeed069ea303bfcf01d9db72853ff91f8d1f0ce524001a01a301bb01000601a301f92c95098603b4d1d4c2bf0285fde5f4d901899da998c73eb09eae8925b6c5b59f0cbcecbcb50aedefbe9109bb80bea503cfa594db0393d5bfb70295fcd99d3f0005019d0150ddf38b2a8f81f11682ab830bc4a2dd068292c70392cfa5019a83db7bad9d26f7f923e4f317aeaf280007019d01c58b020007019d01dd1f8d1e0cf906001a019d01a5010005019d010cff2c9b09860286f79cb79f0189dcf6c1c13ecd92faef25c7f1e3a90cc2d0cbe30af2f3d6a709bfb1e2f303d0fbf28d039590cbd10296fdc4bb3a0006019d0183a8dd2aa2c4c7168cc5a50bc9cefb0684f7c1039489f3019acb8d7bad9d2789ff23e4f317b999270007019d01c6dd020006019d0140fb1f8d1d0cff07001a019d019f010005019d010d832c9f09860287c8968ea3018a87aa87bd3ee0b683b325d3ba82850cc6be80d70af6a1918b09c2a7fba703d28b85d903968da98d0297d3b6cf019f81a6b1519ca1e92aafc6ab1693ac910bcd978f0686e5bd02f287d7019afad97bad9d27968323e4f317c0b50daecb07949703c7e901f9ef0182f1418f1f8d1d0d830bf30aaf0983038101e701a5694d372321150f0b07050301130d9b0101019a00330101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1523,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 180 0xea502000506019d01000506019101000506018d020100000e830700052401fd0215010101110712310a000562010c2301030e01010204160a00053e01eb0100050601e70100050601df0100050601dd0100050601d90100050601d10100052001cf0202190735091a01130203020a030201010204121500052201c70100052201bd0208020722020c141601010101011207110715030114050200000da71d00050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1523,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 168 0xea502000506019d01000506019301000506018d020100000e830700051e01fd020a190612240406010130090106010404101300053e01eb0100050601e70100050601df0100050601dd0100050601d90100050601d10100052001cf020302010117011502010a6a082c150c0c0301121500051c01c90100051c01bd021709270125041f0b0607090b03020e050200000da71700050601a1020100000d9d02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block31 (.cons fangEightIntervalAt1327component_01Block32 (.cons fangEightIntervalAt1327component_01Block33 (.nil))))
      18 1189 0x1f1e01c50100050601b3020100000eab0208000f0a82010ec302000bfb2b97098614e6d6aef7a909baa7a0fc8706f7c7baa7e30393b7e0a9ad01f287ecff9b7ee5d1bcc539d18de1ab22caa1edcd0bc3b5f9ef0a8497c2c308def5bdbf03ac87ebc102f4fcbf950280eb8da7019fec9b8955ceaf8d26f589e317acd2d50c9dbdcb06e4819303aaf9c3018ea8c17c80956bf6f123fcfb23e4f315cafd09e7f3069ea303a2d1018e000501b6013be71f8d220bfb07001a01b601c201000602ec01872ba3098614fbc5deafad09c3e5c295c306fec1f4e58f0396ccc0dcc101f3fada84a77fe4ec8eb93a8af6faf722ecfac9e10bcefe98cb0a8e9ff2ef08e7d886db03afb5a6a502f7f2d7c90282ece3e301a18cca8d56a4a1a1279c8f8f17c489890ca9e09706eae7ff03aea5ef018fb7a57cfcc96ce39524a18723e4f315e0d109f1df069ea303a5f50189000601b601a31f8d220c8706001a01b601b1010005049c01a902000c8d2ba909861585fdb68baf09c8c4d2e2a10781ff9283e5039896f0f68b01f4f490c6ed0180a4b9b7b33aa7ebc7dd22fea6f7eb0bd4e2a7f90a93a48b8508ec89aba903b18c83d702f9ade3e30283edcf81768ef5af4bbcadc727afd1e514cad29f0ae486c105cff9b36d000501b3018ffed76d99a724b38d23e4f315ebbb09f6d5069ea303a7c718000601b301c11f8d210c8d06001a01b301a8010006049d01912bad0986158cf7f0c8db09cbd9b395b50784a7faedc903999de6b1e701f5c58a9df10180ceecfdaf3abb8ed0a12389ef96c70bd8cfdced0a96d1c5e908eeffc3dd03b29b97a302faaac19f0284c3c19576b5fadb4bd5a6d327bcd3c914d1b98b0ae7ced505d1e7af69000601b301aea36dbdb324bf9123e4f315f2d709f9f9069ea303a8d317000601b301d51f8d210c9106001a01b301a3010005049e010c972bb309861597afc8a4dd09d0b8c3e2930787e5988c9f039ae896cbb101f6bec0e0b701818ebaa6a93ad8839d87239b9bc4d10bdeb3ec9b0a9bd5ddff08f3b0e8ab03b3f1f4d502fbe5cdb90285c4acb376f0c2dd4bfadca527d0969f14dbd3ad0aecfaf305d4cca96a000501b70190f5d56df3c524d19723e4f315fdc109feef069ea303aaa518000501b7013cf31f8d210c9707001a01b7019b010100000e9102000c9f2bbb098615a5a4bd9fb509d6e284c8bb078cb6e9dfe7039cf681c2e901f7e0b48ebf0181e3a1b2a13afec9ae8f23b2ac82890be68ed6830aa2b0d3c708f99d999303b6909bed02fddf88b10286f090db5b000601b401accebd27ea99e714e9a1850af48b9b05d8a8a113000501b40191d4ed6ebbdd24e99f23e4f3168bf90a85b7069ea303acbd18000601b4019b1f8d210c9f06001a01b4019001020000000ca32bbf098615ac9ef7dce109d9f6e4fbcf078edfd2c9cb039dfcf6fec501f8b1ade5c301828dd4f89d3b91ecb6d323bdf4a0e50be9fc8af70aa5de8eab08fc93b1c703b79fafb902fedbe5ed0287c682ef019f81a6b14cc5c7c927f79bcb14f087f10af7d3af05da969d02f287d7019284b96edfe924f5a323e4f31693950a88db069ea303adc901d9db72853daf1f8d210ca30bf30aaf0983038101e701a5694d372321150f0b07050301130e8b010101b700230101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1511,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2707 0xc9f2baf0986158fe7f796a109cd80d98a8f0785a2d2b28b0399d5c8ae8501f5e6c582830180e0b0abdd3ac38aab93238ed380a50bda9bd5b70a988386eb08f99d999303b2d6acf902fddf88b10284e781af53000601b701accebd27c2848b14e9a1850af48b9b05d2c9dd13000601b701c1f96ebbdd24e99f23c0e7168bf90a85b7069ea303acbd17000601b7019b1f8d210c9f06001a01b701a101000502eb019d02000ca32bb309861596dbafcc9d09d092a1a2d30787c98feedf039adbb5e0f101f6b6ed86f701818ab98fe93ad699fbc7239a8fca910bde8598db0a9bad90bf08fc93b1c703b3e4b09502fedbe5ed0285bc9cf355000601b401c5c7c927cef8df14f087f10af7d3af05d4b5e913000501b40190f1956edfe924f5a323c0e71693950a88db069ea303adc918000601b401af1f8d210ca306001a01b4019c01000604a001ab2bbb098615a4c2a0b89509d6b5b1d3db078c968ae887039ce790c6c901f7d7bd90df0181decad8813afcb99caf23b188dde90be5d89fa30aa281a3e70981ffe2af03b680b6cd0380d5a0e50286e6d3fb51000501b7014cf7b9e127e8e28714fdd5c90afee3d705d88e8114000601b701cfcd6fa881258dab23c0e716a1cd0a8fa3069ea303afe117000601b701d71f8d210cab06001a01b70191010100000e8d02000caf2bbf098615abb5d8ee9109d9c6f9ec9f078ebcc8a4db039decfdf9b501f8a7e595d3018288d3bc8d3b8fc8ece323bcc5a7d50be9c1e2c70aa5abadbb0984f5fae303b78eb9e90381d1fea10287bbefbf5b000601b50190b2ed27f5d6db1584bcb50b82abeb05d9fa8d13000501b50191fee96fcc8d2599af23c0e716a8e90a92c7069ea303b0ed18000501b5013deb1f8d210caf07001901b5010e8c01020000010700810dfb02000cbd2bcd098609e4c4b6c28d0796c39fb98103a1c1bcebaf01fac0f1a6e901839bf29ab73bd2bfc69923e4d9aa8f0bf6f38e850ab0fecfa1098f93d09903baffc58b038586c5b30289e68fed5a000501ae014de7dad728a2ef81159ca4af0b8ee8b105e0b4b714000601ae01a48b70cab725c3bd23c0e716c28b0a9e85069ea303b4d717000601ae01b11f8d200cbd06001a01ae01fa01000602df01c12bd1098609e7d5fedad10798e9dcf5d503a2c7aa9e9b01fb9199abdd0183c5fafec33be5cf96cd23f095f3fb0bfadcd1a90ab4a8d8f5099289e8cd03bc8dc8a7038683a2ef028abbabb14b000601b10180d3e328afe3d515a38b9b0b92b0c505e2a0c313000501b10193d3a770eec325cfc123c0e716c9a70aa1a9069ea303b5e318000601b101c51f8d200cc106001a01b101f501000502df01ef02000cc72bd7098609ecb0aaffb7079ca3b990d303a4908eaabd01fc89d5b38b0184858894d53c82a6cf9b2481b0e2dd0c80baf69f0ab9a7e7b30996bb8d9b03bde2cd910387beaf89028bbb94d74f000601ae01a689b528c392d315ada5bd0b97dce305e582d513000601ae019a9171a4d525e1c723c0e716d4910aa69f11000501ae01b501000601ae01e31f8d200cc706001a01ae01ee010006079801c92bd9098609edf98f8bd9079db6d7eefd03a4d38583f301fcb1e9b5c501849a8cc6db3c8beeb7b524878f87d30c82afd7f10abafcec9d0997f699b503bea9cedf0387fcdde7028be5e2b94b000601b101b2c5fb28c9ccfd15b0d8f30b99c0ed05e5f8db13000601b101b1df71b6db25e7c923c0e716d7df0aa7f1069ea303b7fb17000501b1013eed1f8d200cc907001a01b101eb01000504b901e702000ccd2bdd098609f18ad7a49d079fdd95abd103a5d8f2b6df01fd8291bab90184c495aae73c9efe87e92492cbd1bf0c86999b950abea6f5f1099aecb1e903bfb7d1fb0388f9bba3028cbafdfd4f000601da01cbbf8728d6c1d115b7bfdf0b9d898105e7e4e713000501da0194e0fb71dae725f3cd23c0e716defb0aab95069ea303b98718000601da01811f8d200ccd06001a01da01e6010200001d06015b0301190a0405020307120e00000003210d140301010119130502120202011028000a0ad2010cd32be3098609f5e583c98307a396f1c6cf03a7a1d6c38101fdfacdc1e7018583a2c0f93cbbd5c0b724a3e6c0a10c8bf7c08b0ac3a684af099f9dd6b703c18cd6e5038ab4c7bd028dbae7a34c000601ae01f0f4d928e9f0cf15c1da810ba2b59f05eac6f913000601ae01a7e57290f92685d323c0e716e9e50ab08b069ea303bad917000601ae019f1f8d200cd306001a01ae01df010006048801d52be5098609f7ade7d5a507a4aa90a4f903a7e4cd9cb701fea2e1c4a1018598a6f2ff3cc59da8d124a9c4e5970c8deca1dd0ac4fb899909a0d8e2d103c1d3d8b3038af2f69b028de5b5854b000501b1014efdb19f28f0aaf915c58db70ba499a905ebbcff14000501b10195bfb372a2ff268bd523c0e716edb30ab1dd069ea303bb9f18000601b101a91f8d200cd506001a01b101dd01000503fd01d702000cdb2beb098609fc8893fa8b07a7e3ecbff703a9adb1a8d901ff9b9dcbcf0185d7b489913ce1f4e19f24badfd3f90c93cac6d30ac9fa97d709a58a879f03c3a8dd9d038cae82b5028ee59eab4f000601a801a2e6f12983d9f715cfa7d90ba9c5c705ee9f9113000502cb0196869d72d991269ddb23c0e716f89d0ab6d3069ea303bcf101d9db72853fc71f8d200cdb24001a01a901d601000506be010ce52bf5098607adc48697c903abfc82e7e70280e481d7f10186c0ca83af3d91dbeaa124d7b78cc70c9d92aeed0ad2a3afe909acb1c4a103c68be5a3038ee5ec8b0290baa39546000501a3014fe195cf29a3fdc915e0a8e70bb2b9f905f2edaf038de1a10196fca37ab0e926bbe523c0e7178aa328000701a301bfcf02000601a3013ff91f8d1f0ce507001a01a301cb01010000000cf92c89098603b199a5e6830283f5c9f0b5018892f5f7eb3df1a9fca52590e5fde30cb0a1ffa10ae2f5e08d09bb80bea503cbd1f5af0393d5bfb70293e4ace946000501a60150ddf38b29e4c4ed1682ab830bc4a2dd05fc89eb14000501a60198e8af7ab0e926f7f923c0e717aeaf0f000701a601c58b02000701a601dd1f8d1e0cf906001a01a601b5010100000daf02000cff2c8f098603b2e289f2a50284ee85f7e30188d2838dfd3e8e81b4f325a280ecc50cb680a4970ae7f4eecb09bfb1e2f303cda6fa99039590cbd10294e4968f49000601a60183a8dd29f7f3eb168cc5a50bc9cefb05feebfd13000601a601af997ab0e92789ff23c0e717b9990e000701a601c6dd02000601a60140fb1f8d1e0cff07001a01a601ae01000501a601ab02000d832c93098603b3e7f7a5910285beadfcd70188fc8bf2893ea19185a725adbdb6b10cb9e9e7bb0aeb9ef89f09c2a7fba703ceb4fdb503968da98d0295b9b1d343000601a6019ca1e92a84e8bf1693ac910bcd978f0680d88913000601a601deb57ab0e927968323c0e717c0b50e000701a601c7e902000701a6018f1f8d1e0d8306001a01a601aa010200000da902000d852c95098603b4aaedfec70285e6c1ff9101899190a48f3eaad8edc125b39bdba70cbbdec98d0aecf3fd8909c3e387c103cefbff830396cbd7eb0295e3ffb5019de0f7ad51a8deaf2a8ba2e91696dfc70bcefb990681ce8f02ef92bb0199f6837ab0e9279c8523c0e717c4830daecb078cfb03c8af01f7f30181ed41991f8d1e0d850be70aaf0983038101e701a5694d372321150f0b07050301130da8010201a9003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1511,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 138 0xead0200050601a301000506019d010005060193020100000e8d0700050601fb0100050601f70100050601ef0100050601ed0100050601e90100052401e10243020106142f010f02040318130202010d040202030116050200000ddf1f00050601d70100050601cd0100050601b70100050601af0100050601ab020100000da902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1511,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 153 0xeaf0200050601a301000506019f010005060193020100000e8f0700051f01fd020b232d08081818080801040201010e050dfb020300000df71a00050601ef0100050601ed0100050601e90100052001e1020e070402011817190c09020c25090d01010112050200000ddf1b00050601d90100050601cd0100050601b70100050601b10100050601ad020100000da902010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block35 (.cons fangEightIntervalAt1327component_01Block36 (.nil)))
      15 1155 0xee302060207041312126b130103020118180c0b0212050200000ed70204010112130c180f022600050701014102010101010216050ed5020300000ec51200050601bd020100000eb7020109001609a2010802020214053016020b0d150f0b0101100000001212131a190218170108040403060e23000a08e9010bf32b83098614c3f28ac4cd09aabfbefca306ebfbae96ef038e9594fee101eef38ccc877d91cfded938f0deb6d72290b8d4810bb092f1ab09f3b49ccf08d9898cd703a6bc89c502f383849d01fdbdd2c3019f81a6b154bf9bc126b480ef1785cda90c8983f706dfbccb03a5afcf018cbac57bad9d6baed923e4f323c0e715bcc509e1ab069ea303a0b9018a000601d901bf1f8d220bf306001a01d901e1010100002a01020101010a0e1305090f0b06020203180c0b01110404181e00070791010ed502000bfb2b8b098614d1d8fbb0c509b0e2cfadab06f0c8a990970390a0efe4b901f093dcd5ef7de5e1a6f13996fdd7bf22a7b1e7d90bb7e5f7f309fa88aff708def5bdbf03a8d88ffd02f4fcbf9501fee889cb019fec9b8954f8839926cdea9717958cc10c9192df06e4819303a7caf7018d98fd7c80956bf6f123fcfb23c0e715cafd09e7f3069ea303a2d1018e000501b2013be71f8d220bfb07001a01b201d401000505d3010c872b97098614e6b3a4d2b909ba97a7f6f706f7bbe1c6930393b2b7fcfd01f284d4e4cb7ee3fbd39539d0acc8db22c9e7c59d0bc3a2c1df0a8486ccf308e7d886db03ac8299d102f7f2d7c90280e7dc9774ddd8b94b96f7f526f4c89314c0b7fd0adedaa305c7c19569000601b501a6d16ce39524a18723c0e715e0d109f1df069ea303a5f517000601b501a31f8d210c8706001a01b501c3010100000ebb02000c8d2b9d098614f0e0b9a3b309bef1d49bdd06faf5bde1910394fb9c899f01f2fd90ebf97fa388e9a739ed8481a922db82b3ff0bc980e6d50a8985dbb108ec89aba903add79ebb02f9ade3e30281e7c5bd7597e5b34bbcadc72787f79114cad29f0ae486c105caa3a772000501b5018eedbb6d99a724b38d23c0e715ebbb09f6d5069ea303a7c718000601b501c11f8d210c8d06001a01b501ba01000501b501b502000c912ba1098614f7d3f1d9af09c2839cb4a106fd9bfb9de503968189bc8b01f3cdb8f0ed7fcd91cdb33a8093d1dd22e6befdeb0bcceaa9f90a8cafe58508eeffc3dd03aee5a1d702faaac19f0282bce18175bec3af4bd5a6d32794ebe514d1b98b0ae7ced505cc8fb36c000601b7019cd76dbdb324bf9123c0e715f2d709f9f9069ea303a8d317000601b701d51f8d210c9106001a01b701b4010200000ead02000c972ba7098615828186aaa909c6ddc8d9870780d5d7b8e30397c9edc8ad01f4c5f4f89b01808c9ee3c53a9ceb8aab22f7d9eccd0bd2c8ceef0a91aef3c308f3b0e8ab03b0baa6c102fbe5cdb90283bccaa7019de0f7ad4bfadca527a89ae314dbd3ad0aecfaf305cef1c502ef92bb018fe3c16df3c524d19723c0e715fdc109feef069ea303aaa501d9db72853cf31f8d210c970be70aaf0983038101e701a5694d372321150f0b07050301130eac010201ba001b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1499,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2456 0xcab2baf0986158ef0d498f109cccabdc5bf0784faf1b2fb0399c3bf979501f5dbd98df30180dad9abed3ac0bff183238d8cddb50bd9d9c9e70a97c9c3db0981ffe2af03b2c396c90380d5a0e50284dbc0df53000501b8014cf7b9e127c0a4fb14fdd5c90afee3d705d2a9ed14000601b801bbc96fa881258dab239cdb16a1cd0a8fa3069ea303afe117000601b801d71f8d210cab06001a01b801a3010103000711ad010caf2bb309861595dd8ac7bd09cfd8edc3b307879f83c2bf039ac8a4c19101f6abafc0d7018184b7ae893ad3bc89a72398bdd2b10bddbf9bbb0a9af09c9f0984f5fae303b3d089b50381d1fea10285b085d352000601b40190b2ed27cd8cbf1584bcb50b82abeb05d4948913000501b40190eab56fcc8d2599af239cdb16a8e90a92c7069ea303b0ed18000501b4013deb1f8d210caf07001a01b4019d010005119e010cbd2bc1098615add8c8eac709dacb95bc89078f9dc2f8ed039e9987948301f8c29df2b5018296c0b5eb3b95eedea523c0a8ebe30beae2f9a10aa6b7d28d098f93d09903b7bd9baf038586c5b30287d7f6e952000501b1014de7dad727f9f6ed159ca4af0b8ee8b105dac7eb14000601b1018eaf70cab725c3bd239cdb16c28b0a9e85069ea303b4d717000601b101b11f8d210cbd06001a01b1018b010100000e8702000cc12bc5098609ddd9c5b9fd0791c1d588b1039f9decbdff01f991f4a5990182c09eb8873ba8eaf6c923cbd9e0df0beec8caf50aa9deaad1099289e8cd03b8ca8e9b038683a2ef0288acbbdd55000601b10180d3e32886deb115a38b9b0b92b0c505dcb28713000501b10192bd9b70eec325cfc1239cdb16c9a70aa1a9069ea303b5e318000601b101c51f8d200cc106001901b1010e860200050bb401ff02000cc72bcb098609e2af8db6eb0794f7f09fd703a0e584bcf901fa89b5f1af0182feebbbb13bc5a59aff23dce390990bf4a185b30aaed8afb70996bb8d9b03ba9dbabd0387beaf890289aba38b4f000601b501a689b52899f9d715ada5bd0b97dce305df91b113000601b50183bd71a4d525e1c7239cdb16d4910aa69f11000501b501b501000601b501e31f8d200cc706001a01b501fe0102030007039301fd02000cc92bcd098609e3f6a5b5e5079689f9a7b903a1a7b791f701fab1a18ae1018393dabcbf3bcee3a79123e2bbcad70bf693ee9d0ab0abdbd90997f699b503bae3f3f30387fcdde70289d5c5c54f000601de01b2c5fb28a0adb915b0d8f30b99c0ed05e086bf13000601de019af371b6db25e7c9239cdb16d7df0aa7f1069ea303b7fb17000501de013eed1f8d200cc907001a01de01fc010200000111070e0a1812030330020f020203011000000010030503110103430301011820010b020102122c000a0ccd010ccd2bd1098609e784d5b3d90798ae8bb6fd03a2ac9cbbf301fb80f7bdc50183bdb8bedb3be1dfbfb523edecbfd30bf9f9bff10ab3d2b49d099aecb1e903bbf0e6df0388f9bba3028aaa8ab94c000601b501cbbf8728ad94fd15b7bfdf0b9d898105e1f0db13000502e40193c9df71dae725f3cd239cdb16defb0aab95069ea303b98701d9db72853f811f8d200ccd24001a01b601f701000905c001f102000cd32bd7098609ebda9db0c7079be4a6cea303a3f3b4baed01fbf8b989db0183fc85c2853bfe99e3eb23fef5ef8d0bffd1faaf0ab8ccb983099f9dd6b703bdc49381038ab4c7bd028ba8f1e74f000601af01f0f4d928c0b0a315c1da810ba2b59f05e4d0850389b1b70194908179b4b52685d3239cdb16e9e527000701af01bad902000701af019f1f8d200cd306001a01af01f001000602e101d52bd9098609eda1b5afc1079cf6afd68503a4b5e78feb01fca0a4a38d018490f4c3933c87d7effd2484cea9cb0c81c4e3990aba9fe5a509a0d8e2d103be8accb7038af2f69b028bd394a14b000501b2014efdb19f28c6e48515c58db70ba499a905e5c59314000601b201a7b779b4b5268bd5239cdb16edb30e000701b201bb9f02000701b201a91f8d200cd506001a01b201ed010100000de702000cdb2bdf098609f1f6fdacaf07a0accaedab03a5fcff8ee501fd97e5efa30184cfc1c6bd3ca49294b32495d7d9850c879d9dd70abf99ea8b09a58a879f03bfddf8d9038cae82b5028cd1fbcf55000601a901a2e6f128d9ffab15cfa7d90ba9c5c705e8a4bd13000501a90194edd979b4b5269ddb239cdb16f89d0f000701a901bcf102000701a901c71f8d200cdb06001a01a901e601020000000ce52be9098607a686f8949503a8c8fcb7db01fedefdee9d0185b7eccc833cd3c8d18d24b291fdbb0c90dba9e90ac7bac7b509acb1c4a103c2be97e7038ee5ec8b028ea5a7f14c000501b0014fe195cf28fa829515e0a8e70bb2b9f905ecee8314000501b00195e2e779b4b526bbe5239cdb178aa30f000701b001bfcf02000601b0013ff91f8d1f0ce507001a01b001db0101030006038c010dc502000cf92bfd098607b1bbd2e1e903ade0f789c70281edadec91018788c2d78f3db2b5cac124eb86c6a70ca3d7c28d0ad7fc828909bb80bea503c7fed6830393d5bfb70291cc80b54a000501ac0150ddf38b29ba87e91682ab830bc4a2dd05f6818f14000501ac0197cd8379b4b526f7f9239cdb17aeaf0f000701ac01c58b02000701ac01dd1f8d1f0cf906001a01ac01c4010200000dbf02000cff2c83098607b4f1edf98f03afa88f88c10282e4efb8a70187c78fdab93dceefeef724fc8ff5e10ca9affccb0adcf686ef09bfb1e2f303c9d282a5039590cbd10292cae7e34f000601d90183a8dd29cda38f168cc5a50bc9cefb05f8e0b913000601d90193a579b4b52789ff239cdb17b9990e000701d901c6dd02000601d90140fb1f8d1f0cff07001a01d901be010200003506060d2b010102310b0101070101010116000516012418180309170b01011813040106070902011213000702d101010700810000000d832c87098603b0acf4b2bd0283b4c5eb8b0187f0eddcd53de1ec879b2587c0eadd0cad95ce9f0ae09cdfb309c2a7fba703cadef59103968da98d02939facd747000601a3019ca1e929da8ad31693ac910bcd978f05facad513000601a301c29179b4b5279683239cdb17c0b50e000701a301c7e902000701a3018f1f8d1e0d8306001a01a301b901000501a3010d852c89098603b0efa787bb0283dcb184bd018885dcdde33debaa93ad258d99a59b0caf88b7890ae1f08bd509c3e387c103cba5aec70396cbd7eb0293c9cf91019cc0c8a951a8deaf29e0beb51696dfc70bcefb9905fbbfe302ec9d9f0198d9c779b4b5279c85239cdb17c4830daecb0785df03c8af01f5f70180e941991f8d1e0d850bdb0aaf0983038101e701a5694d372321150f0b07050301130db7010101a000370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1499,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 170 0xec10200050601b50100050601af0100050601a501000506019f01000506018d010005060187020100000e810700050601fd0100051e01f9021402141c032405040231050a020102051200065101f10100050601ef0100050601e90100050601dd0100052101c7021f0103193f021f04130112010201010210050dc5020300000dbf020100000dbb020619071115031102043104080104070110050200000db902013c00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1499,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 211 0xec10200050601b50100050601af0100050601a501000506019f01000506018d010005060189020100000e810700054c01ff020b04030f09181701482f01251c080e050dfd1400052d01f9021603071205012c0e0d0c2e100c0f00056a01f30206010117010c0c7f0a1f181107010e050df11400052b01ef0100050601e90100050601dd0100051f01c7020d07260a0a25011811070f0602020e050dc5020300000dbf020100000dbb020905040f0c041811070b020406011811100601030202010118050200000db902014200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block39 (.cons fangEightIntervalAt1327component_01Block40 (.nil)))
      21 1599 0xf8902030005028401050601e90100051e01d70218010101010806221811041a190d0b0110050200000ecf020100000ec90220001c0dad010be72aeb098621d6e6b2d6d3149abdb880e50997d68de98b06de94bdaaf70387f284cdd901eb919caecf7b959b869137fe80d49f21cbcd98f90b9999ddd309dfb7e2d708d0a6c3bb039fe7f69d02f08cebe901f9beadab019de0f7ad5394e4b925e6c4f716d78fe10bf0d7bf06d8d5df039eddd7018a9f9d7ab0e96ac2b523c0e7239cdb15a6f109d7bf069ea3039d950190000601b901831f8d230be706001901b9010f8702000504d301f502000bf32af7098614af82db8cc909a1819de2e706e580f3d9c3038b80b4cbcd01ed809fc6fb7c92b58ce538b6f59d8b21eddff7ed0ba4cad2cf09e9abeca308d9898cd703a38ecee102f383849d01fbbbfc87019f81a6b153e9a9ad268cfbc316ee96f50bfce1ab06dfbccb03a283a3018babe17bad9d6baed923e4f3239cdb15bcc509e1ab069ea303a0b9018d000601b601bf1f8d220bf306001a01b601f401000504d0010bfb2aff098614bcdbc7e9e109a79dfddecf06e9c997f8cb038d89ff9fc501ee9fccacc37ce5f1919d38dcedcdd32284c1e1e50bac95f5f709eff99dab08def5bdbf03a5a8b4b902f4fcbf9501fce585ef019fec9b8954a1d7a526a6cacb16fdc6ad0c84e7f306e4819303a49cab018c89b97c80956bf6f123fcfb239cdb15cafd09e7f3069ea303a2d1018a000501e4013be71f8d220bfb07001a01e401e7010100000806040101111f137a02191807010e010101120000001003030b053716051824030502030e2a000708c301010700810000000c872b8b098614d1a0eaf5c509b0c98dd8ab06f0b5cea797039098af9db901f08ecfc4ef7de38b97f13995e296bf22a6d4c0d90bb7c6eaf309f9eda6f708e7d886db03a8cf8cfd02f7f2d7c901fee2d4cb73e783c54b96f7f526cd819714c0b7fd0adedaa305c1edf170000601b60195fd6ce39524a187239cdb15e0d109f1df069ea303a5f517000601b601a31f8d210c8706001a01b601d501000502e901cd02000c8d2b91098614dbc3bcbbb709b59ed5d59906f3ebe9bebd0391dfc79cb301f1869191857ea1d89b9b39b29cbaf522b7ddf0930bbd9fa5b109fee7abdd08ec89aba903aaa2b99f02f9ade3e301ffe1bbf954000601b301bcadc726e09cbd14cad29f0ae486c105c4cd9b13000501b3018ddc9f6d99a724b38d239cdb15ebbb09f6d5069ea303a7c718000601b301c11f8d210c8d06001a01b301cc01000602e901912b95098614e2aff2ea8309b8ad85d38d06f68ffbce810392e4acc6af01f1d5e7c3e97ecbb69db739c598d39922c38ee58f0bc184f7850a828e84a108eeffc3dd03abafac8b02faaac19f0280b680ed50000601b601d5a6d326ed848114d1b98b0ae7ced505c6b7b713000601b6018b8b6dbdb324bf91239cdb15f2d709f9f9069ea303a8d317000601b601d51f8d210c9106001a01b601c7010100000ebf02000c972b9b098614ecd2c4aff509bd82cdcffb06f9c696e5a70394abc4c5a901f2cda98fff7f8a83a0e139e1d2f7cf22d49894c90bc6ddb1c30a8788898708f3b0e8ab03ad82d8ad02fbe5cdb90281b4e89b5a000501b3014bfadca527809fa714dbd3ad0aecfaf305c996e114000501b3018ed1ad6df3c524d197239cdb15fdc109feef069ea303aaa518000501b3013cf31f8d210c9707001a01b301be01020000000c9f2ba3098614faabb18d8d09c39fadcbe306fe8ebb84af0396b58f99a101f3ecd5f5c77fddbfa5993a87cba89722eaf9fec10bcea8d4eb0a8dd5ba8f08f99d999303af9cbe8502fddf88b10282ddf28357000601b401accebd2799eeaf14e9a1850af48b9b05cceb9913000601b401af856ebbdd24e99f239cdb168bf90a85b7069ea303acbd17000601b4019b1f8d210c9f06001a01b401b301000501b4010ca32ba70986158197e7bbd909c6adddc9d70780b2cd93f30397b9f4c39d01f4bcaca8ab0180879da7b53a9ac7c0bb22f6aaf3bd0bd28ea6bf0a90fc92d308fc93b1c703b0a9b0f102fedbe5ed0283b2b6f7019cc0c8a94cc5c7c927a6d5f314f087f10af7d3af05ced5b502ec9d9f018fddf16edfe924f5a3239cdb1693950a88db069ea303adc901d9db72853daf1f8d210ca30bdb0aaf0983038101e701a5694d372321150f0b07050301130ead010101b100270101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block34 (.cons fangEightIntervalAt1327component_01Block30 (.cons fangEightIntervalAt1327component_01Block27 (.cons fangEightIntervalAt1327component_01Block28 (.cons fangEightIntervalAt1327component_01Block29 (.cons fangEightIntervalAt1327component_01Block38 (.cons fangEightIntervalAt1327component_01Block37 (.nil))))))))
      22 1088 0xee3021c180e18140902032807010513010e050200000ed702160a290401010822090409010302030110050ed5020300000ec53300050601bd0100052201b70202000f08fd011e14010ea7020100000e9f0209000b08c70101070081000c872bab09861589d284eda509ca99d3d4cb07839baca4b70398ddf19c9901f59eddc48f0180bae1e0d13ab1fdf1df2384b1f7b90bd6e5fd930a95868c9708e7d886db03b1d7aedd02f7f2d7c902849ae8eb01a18cca8d56dea2f927b6beb717d3f2a10cb284ff06eae7ff03b0c797019097dd7cfcc96ce39524a18723fcfb15e0d109f1df069ea303a5f50190000601b701a31f8d220c8706001a01b701a501000601b7018d2bb10986159490ded0d709cefbfcbbf90786daf4f09d039aa9a9bed301f698e5d8e50180fad9ebbb3acf85f6d52395e9fab30bdccdfe910a9a8dd5bd08ec89aba903b3af9cbf02f9ade3e302859caad901a1dce1cf5789b8f327ca8e9d17dfd5ab0cb89ab506ee9bb503b29ebd0190dfbf7dbae36d99a724b38d23fcfb15ebbb09f6d5069ea303a7c7018a000601b301c11f8d220c8d06001a01b3019d01000601b301912bb50986159b8fefe8a309d292ed80ed078985a5a2e1039bb0f9d5cf01f6ea95e6c90181a5a9f2d73ae2b5f9f923a1b9fcaf0be0bdfee50a9dbdb18108eeffc3dd03b4bf90ab02faaac19f0285f2d6cd7785caa34bd5a6d327d798e114d1b98b0ae7ced505d5ccd769000601b3018fab6dbdb324bf9123fcfb15f2d709f9f9069ea303a8d317000601b301d51f8d210c9106001a01b3019701000601b301972bbb098615a5cec9cbd509d6f595e89b078cc4edeec7039cfcb1f88901f7e49dfb9f0181e5a1fdc13affbdfeef23b2f1ffa90be6a5ffe30aa2c4faa708f3b0e8ab03b696fe8d02fbe5cdb90286f498bb77c0b9d54bfadca527eae8c714dbd3ad0aecfaf305d8b3c169000501b30191d78d6df3c524d19723fcfb15fdc109feef069ea303aaa518000501b3013cf31f8d210c9707001a01b3018f01000601b3019f2bc3098615b3ccebfaed09dda2f6f283079199ced3cf039f8bd2a68101f986fe96e70182bac28bf93ba69e85b723ca9283a10bee86818b0aa9a4b1af08f99d999303b8b6e5e502fddf88b10288a0f0a3788ef8ed4caccebd2884fdcf14e9a1850af48b9b05dc91f969000601b401b6e56ebbdd24e99f23fcfb168bf90a85b7069ea303acbd17000601b4019b1f8d210c9f06001901b4010e8502000501b4010ca32bc7098615bacbfd92b909e0b9e7b6f70793c3ff869303a093a2bcfd01f9d8aea4cb0182e59293953bb9ce88db23d5e2859d0bf1f681df0aacd48cf308fc93b1c703b9c6d9d102fedbe5ed0288f79c97019fec9b894cc5c7c92892889314f087f10af7d3af05de819502f480bf0192e6d16edfe924f5a323fcfb1693950a88db069ea303adc901d9db72853daf1f8d210ca30bfb0aaf0983038101e701a5694d372321150f0b07050301130dff010101b1002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1493,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2612 0x303011e13181204012d0313040101011011000716c8010eb702000ca32ba1098614f6b683b3b709c1bbbbdd9906fce7abe6bd0395e993f4b301f3bf8bf9857fc5cfb39b39fcdea2f522e4b8c8930bcc92edb10a8be3d3dd08fc93b1c703aecbf19f02fedbe5ed0282adc3f955000601b701c5c7c92792c4bd14f087f10af7d3af05cbe59b13000601b701949f6edfe924f5a3238ad51693950a88db069ea303adc917000601b701af1f8d210ca306001a01b701b601000502f201ad02000cab2ba90986158487ee899f09c7d583beb10781ada4d8b50397f1d6bfbb01f4dde78cbd018098e0d5e33aa2c39bad22fb8edd9b0bd3da9f890a92add3d50981ffe2af03b0e4c6c70380d5a0e50283d5f79155000501bb014cf7b9e127ac86b514fdd5c90afee3d705cfb7e314000501bb018ff1c76fa881258dab238ad516a1cd0a8fa3069ea303afe118000601bb01d71f8d210cab06001a01bb01ac01000809e2010ea702000caf2bad0986158af0e3b49309cae1e7aefd0783d0a191b10398f5f7e4ff01f5ad94d6990180c2a9a7873ab5b5d7c92386b9e7df0bd7bdf7f50a95d2d3d10984f5fae303b1f0f19b0381d1fea10284aa90dd56000601b70190b2ed27b8e7b11584bcb50b82abeb05d1a18713000501b70190a09b6fcc8d2599af238ad516a8e90a92c7069ea303b0ed18000501b7013deb1f8d210caf07001a01b701a6010200000e9502000cbd2bbb098615a2dffe8aa909d5cec4f987078bcad4d8e3039cc4eca8ad01f7c2f4989b0181d3e7c3c53af7c6aaab23ae90cccd0be4daeeef0aa19493c3098f93d09903b5dc86c1038586c5b30286d0eaa75b000501ae014de7dad727e5bae3159ca4af0b8ee8b105d7d1c514000601ae01c3c170cab725c3bd238ad516c28b0a9e85069ea303b4d717000601ae01b11f8d210cbd06001a01ae019401000608a601c12bbf098609d8dba8e9d3078dedd191df039dc98dcdf101f892a1e1f70181fdb094e93b8ab8e6c723b9bbd7910be8bec7db0aa4b993bf099289e8cd03b6e8b195038683a2ef0287a583f34b000601ae0180d3e327f29bdf15a38b9b0b92b0c505d9bae913000502dd0191f29570eec325cfc1238ad516c9a70aa1a9069ea303b5e301d9db72853ec51f8d200cc124001a01af018f01000601af01c72bc5098609ddaebed2c50791a28be799039f8fbfc69701f989a690c10182bbdd8edf3ba6e4c0f123cabca6f70bee948cfd0aa9b0d3b90996bb8d9b03b8baf1930387beaf890288a3aaa54b000601af01a689b52885ad9915ada5bd0b97dce305dc98df0386bc9b0192b89378f69b25e1c7238ad516d49127000801af01b501000701af01e31f8d200cc706001a01af018701000606f801c92bc7098609def4f0caeb0792b3ca83d7039fd1d098f901f9b0fcf5af0182d0c1b7b13bb09ddeff23d091ec990bf085f9b30aab8393b70997f699b503b98186bd0387fcdde70288cdb78b4b000601b201b2c5fb288bddd715b0d8f30b99c0ed05dd8db113000601b201cfbd78f69b25e7c9238ad516d7df0e000701b201b7fb02000601b2013eed1f8d200cc907001a01b20185010100000e8102000ccd2bcb098609e281d4bbb70794d6c6bcd303a0d5f1bebd01fa80aabf8b0182fa8a88d53bc3909b9b23dbbcf6dd0bf3e9d29f0aaea893b3099aecb1e903ba8db1910388f9bba30289a1d0d755000601b201cbbf872898bed315b7bfdf0b9d898105def6d513000501b20192fe9178f69b25f3cd238ad516defb0f000701b201b98702000701b201811f8d200ccd06001901b2010e8002000506f601f902000cd32bd1098609e6d4eaa4a907988b81928d03a29ca3b6e301faf7aeedd50183b8b782cb3bdfbbf5c523ecbdc6c30bf9bf97c10ab39fd3ad099f9dd6b703bbdff18f038ab4c7bd028a9ff7894f000601b601f0f4d928abd08d15c1da810ba2b59f05e1d4cb13000601b601c48f78f69b2685d3238ad516e9e50e000701b601bad902000701b6019f1f8d200cd306001a01b601f80102030007049401f702000cd52bd3098609e89b9c9ccf07999cbfaecb03a2deb489c501fb9f85d2c30183cd9bab9d3be8f593d323f2938be50bfbb183f70ab4f293ab09a0d8e2d103bca686b9038af2f69b028aca83ef4f000501af014efdb19f28b280cb15c58db70ba499a905e2c99d14000501af0193dbb978f69b268bd5238ad516edb30f000701af01bb9f02000701af01a91f8d200cd506001a01af01f601000505ba010cdb2bd9098609eceeb285c1079cd0fa848503a4a4e681eb01fc968a818d01848bc8a5933c85a0edfd248393dbcb0c8186c9990ab9e9d3a509a58a879f03bdf8c6b7038cae82b5028bc8aaa14c000601af01a2e6f128c5928515cfa7d90ba9c5c705e5a79313000501af0194a1b778f69b269ddb238ad516f89d0f000701af01bcf102000701af01c71f8d200cdb06001a01af01ef01000505b4010ce52be3098609f4ceabdeff07a2a8b192bb03a6efb99fd501fddcbbf9b30184f3bdf0ad3cb4bf84c3249fbfb5f50c8abfe7a70ac286939b09acb1c4a103c0d7b189038ee5ec8b028d9aea9f4c000501b0014fe195cf28e584bb15e0a8e70bb2b9f905e9eead14000501b00195968978f69b26bbe5238ad5178aa30f000701b001bfcf02000601b0013ff91f8d200ce507001a01b001e3010103000605da010dcd02000cf92bf7098607add79fafa703ac84dfdba90280e99fe9ff0186c3a986e13d92fbb1cf24d896eac90c9db2a3c30ad2bf938709bb80bea503c69586ad0393d5bfb70290bfea9b4a000501ac0150ddf38b29a4e9a71682ab830bc4a2dd05f2fce114000501ac0196ffad78f69b26f7f9238ad517aeaf0f000701ac01c58b02000701ac01dd1f8d1f0cf906001a01ac01cc010200000dc702000cff2bfd098607b18bda84e103adcb91d3cf0281e0a498c9018781d680d73dafa78bf924e997baaf0ca387e8e50ad7b6d38109bfb1e2f303c7e7c6ab039590cbd10291be90cd4f000601a90183a8dd29b7fae1168cc5a50bc9cefb05f5dad713000601a901c5ab78f69b2789ff238ad517b9990e000701a901c6dd02000601a90140fb1f8d1f0cff07001a01a901c601020000000d832c81098607b3aed6bddd03aecfb2f9930282afd1e2a50187ab9ed1fb3dc299c89524f4c2c4f30ca6ebc1d10adadbd2fd09c2a7fba703c8f3f0ff03968da98d029292aa994c000601a3019ca1e929c4dbdd1693ac910bcd978f05f7c3fb13000501a30197f3ff78f69b279683238ad517c0b50f000701a301c7e902000701a3018f1f8d1f0d8306001a01a301c101010000000d852c83098603af91c3cbf50282d7a8c7930187c082facd3dcbd2e6a324fa988a950ca8ddae870adcae92fb09c3e387c103c9ba86a90396cbd7eb0292bcb6ff019bf0b0e751a8deaf29cb8c9b1696dfc70bcefb9905f8b8cd02eae2d101988ba978f69b279c85238ad517c4830daecb07829103c8af01f4f90180a741991f8d1e0d850bd50aaf0983038101e701a5694d372321150f0b07050301130dbf010100000da7020d031b0508150201100e010103020202070112050da302031f01093f0f0610030c04050301070110050da1020500000107008101de003d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1493,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xeb90201040714390602052f03130202020e050eb71500051d01ad0100051d01a9023c09310502072e02040809040c050ea7020300000e95180005060191010005060189010005060187020100000e810700050601fb0100050601f70100050601f10100050601e50100051d01cf020a0c031b2a1e2706030c0c010c050dcd020300000dc71800050601c30100050601c10100050601a9020100000da502080f1d1421080302012f010109030502020201011405021f00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block45 (.nil))
      20 60 0xfa7020100000f930800050601ff0100050601f30100050601e10100050601d70100050601d10100050601c9020100000ebf02010900250101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1493,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xeb9021902171a1811020202011019090f070110050eb71700052301ad0100052301a9020b06010701281617032e010707040202030112050ea7020300000e971e0005060191010005060189010005060187020100000e810700050601fb0100051901f902142c100c4806120108050df70e00052f01f10100050601e50100052901cf020b0201030101020101011810087f0a070c0c18110501010118050dcd020300000dc72400050601c30100050601c10100050601a9020100000da502080d120d18141a010118150e060403011005021b00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block46 (.cons fangEightIntervalAt1327component_01Block44 (.nil)))
      21 1507 0xbdb2ad9098621a3b99af99913fbd5c3af8f0989d5b5f2c106d3f1ebe58503839cbcd0eb01e8aad7ca8d79d9b3fc9337a8d1e6fd2198b18acb0b8890ae9909d0c9d4a508c7c3fa9f039aedf1b702ed96d3b501f6c1f7a1019cc0c8a95295fd8b25acf38516b4c5830bdec8dd06d1eef30399e5a50188ccb779b4b569d691239cdb238ad515919d09cdd3069ea30399f10191000501bc013ac71f8d230bdb07001a01bc01a501000601bc01e72ae5098621c5c5e5cfdd149090a3afeb0992fbe1c4a506dadae18ff90386a9a0c1b701ea98e0a7a17ad68defff37e1a99bd121bab2aa970b93bbb8dd09dab8d49908d0a6c3bb039e92f1b302f08cebe901f8bec485019de0f7ad52ea96d725d395f916cbc0af0beaccb106d8d5df039d89990189d8b37ab0e96ac2b523c0e7238ad515a6f109d7bf069ea3039d95018f000601b601831f8d230be706001901b6010f9102000601b601f32af1098614a4cb83b0c7099ca28d968906e1c3d6baed0389b684b28301ec86e984b57bd2e7e3eb389a80d0a521dcb3c9e30b9ee6c3a109e4a7d48d08d9898cd703a1b7f1af02f383849d01fabb90e9019f81a6b153beb0a325f9b8ed16e2bbdb0bf6d08506dfbccb03a0ad8d018ae4af7bad9d6baed923e4f3238ad515bcc509e1ab069ea303a0b90189000601b201bf1f8d220bf306001a01b201fd01000501b2010bfb2af9098614b29cee86af09a2bbd4f7a106e689cface5038bbec6fd8b01eda5c497ed7ca5f986b338bfe5c8dd21f389deeb0ba6adf4f909eaf1d48508def5bdbf03a3d0c6d702f4fcbf9501fbe3c48172b8f0af4acc8cd12692fae514ac83b90ad481e705b9c8b369000501b3018bc1d76bf6f123fcfb238ad515cafd09e7f3069ea303a2d118000501b3013be71f8d210bfb07001a01b301f101010000000c872b85098614c6d7ce878b09abe280c98506ecf2c4d7d9038ecbaaedd701ef93ccf5817da2d2fa9f38f8bcfdb122958afeb70bb1d8ffbd09f4e0d3f908e7d886db03a6f5c6d302f7f2d7c901fde090e557000601ba0196f7f526b99dd914c0b7fd0adedaa305bf849f13000501ba018ccdd36ce39524a187238ad515e0d109f1df069ea303a5f518000601ba01a31f8d210c8706001a01ba01df010103000701ba01d702000c8d2b8b098614d0f4fe87b909b0b596b1f706f0a6ffad93039091dce5fd01f08ad1a3cb7de0fff4953994e8d7db22a68bce9d0bb7aec4df09f9d893f308ec89aba903a8c886d102f9ade3e301fedeb79754000601ba01bcadc726ccaf9314cad29f0ae486c105c1e29513000601ba0193d16d99a724b38d238ad515ebbb09f6d5069ea303a7c717000601ba01c11f8d210c8d06001a01ba01d601020000010700810ed102000c912b8f098614d7ddf3b2ad09b3c1faa2c306f2c9fbe68f039195fe8bc101f0d9feeda77e8ac8c5b939a7db93f722b1b6d8e10bbb929dcb09fcfd93ef08eeffc3dd03a9d4b1a502faaac19f01ffb2d0e35e000601b301d5a6d326d9908f14d1b98b0ae7ced505c3cbb913000501b3018dc2a56dbdb324bf91238ad515f2d709f9f9069ea303a8d318000601b301d51f8d210c9106001a01b301d001000502e9010c972b95098614e1fba3b2db09b895908bb506f5feb6bbc90392dcb083e701f1d1839bf17ec8f5bfaf39c486eea122c2b7a8c70bc0e7e2ed0a81f4d3e908f3b0e8ab03aba6f1a302fbe5cdb90280b0f79551000501b6014bfadca526eca1c914dbd3ad0aecfaf305c6a9af14000601b60188a36df3c524d197238ad515fdc109feef069ea303aaa517000501b6013cf31f8d210c9707001a01b601c7010100000ebd02000c9f2b9d098614efcd8e88c309beaed7eccd06fac4afadc10394e4f2ceef01f2efdeafa97f9c86e1f739e9ebe6d922d98dbdcf0bc8af94c50a88bed3e108f99d999303adbfc6cb02fddf88b10281d9aaad019bf0b0e74caccebd2785e3c114e9a1850af48b9b05c9fbf702eae2d1018ee5cb6ebbdd24e99f238ad5168bf90a85b7069ea303acbd01d9db72853d9b1f8d210c9f0bd50aaf0983038101e701a5694d372321150f0b07050301130ebc010201b900270101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1489,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2566 0xeb302000cab2ba5098614fcecd4d49309c4b1b28efd06fef9c6f1b10396e5e684ff01f489f0b6997fece5c7873a8ec5b7c922ef9087df0bcfdad7f50a8ef0b3d10981ffe2af03afd0919b0380d5a0e50282fcf0dd55000501b7014cf7b9e1279ec7b114fdd5c90afee3d705cdc18714000601b701c09b6fa881258dab22fed116a1cd0a8fa3069ea303afe117000601b701d71f8d210cab06001a01b701b201000501b701ad02000caf2ba909861583d39ed1f709c7bd8df6d907819bdfc5fd0397e9d9fcf301f4d982e4c50180969ff7db3aa1b1b6b522fab7a0d30bd3bd8af10a9294a39d0984f5fae303b0dc8bdf0381d1fea10283d0edb955000601b70190b2ed27aba3fd1584bcb50b82abeb05cfa9db13000502eb018feedf6fcc8d2599af22fed116a8e90a92c7069ea303b0ed18000501b7013deb1f8d210caf07001a01b7010513ac010e9b02000cbd2bb70986159bbaa1ca9509d2a68fa1db078993b5ee87039bb7afe0c901f6ee8386df0181a7aca2813ae3abb2af23a280b7e90be0d5bda30a9dd1e9e7098f93d09903b4c5f8cd038586c5b30285f6e1fb56000501b4014de7dad727d7e887159ca4af0b8ee8b105d5d88103848599019191cd78ccdf25c3bd22fed116c28b28000701b401b4d701d9db72853eb11f8d210cbd0e001a01b4019a010006049301c12bbb098615a2a0ebc7f909d5b1eb89b7078bb5cec2d3039cbba3d8bd01f7bd95b58b0181d0e6d2d53af697b19b23ada7d0dd0be4b7f09f0aa0f5d9b3099289e8cd03b5d1f391038683a2ef0286caded751000601ae0180d3e327e4c4d315a38b9b0b92b0c505d7c0d513000501ae0191c09178ccdf25cfc122fed116c9a70f000701ae01b5e302000601ae01c51f8d210cc106001a01ae01950100050ca9010cc72bc1098609da83b4e581078ee8f3c1c5039e8191ccab01f8b3f0facd01828efe9bd33b92b9afbd23bea2b68b0bea8bbcd90aa5ebc0e50996bb8d9b03b7a3eaf70387beaf890287c8d9e14c000601b101a689b527f7cfc515ada5bd0b97dce305da9dd313000601b10185f778ccdf25e1c722fed116d4910e000801b101b501000601b101e31f8d200cc706001a01b1018d010100000e8b02000cc92bc3098609dbc9a2d8ef078ff9ffebeb039ec38bc8a501f8dbba91e30182a3dbb3fd3b9befaef323c3f682c50bebfcd6970aa7bdb8cb0997f699b503b7e9e8990387fcdde70287f2d88f55000601ae01b2c5fb27fdfdeb15b0d8f30b99c0ed05db91fd13000601ae019d9978ccdf25e7c922fed116d7df0e000701ae01b7fb02000501ae013eed1f8d200cc907001a01ae018a01000605c501cd2bc7098609ded4fec0cb07929c98c0b7039fc6ffc09901f9aaccc08f0182cd95e4d13baedbaddf23cf9d9bb90befdf89930aaae1a897099aecb1e903b8f5e2dd0388f9bba30288c6d4eb4b000601b101cbbf87288adab715b7bfdf0b9d898105dcfad113000501b10192cbdd78ccdf25f3cd22fed116defb0f000701b101b98702000601b101811f8d200ccd06001901b1010e85010100000dff02000cd32bcd098609e3a6c89c950795cfbdbfa903a18cedb48701faa1a885d101838badadcf3bcafdac8123e09880e70bf5b2d5cd0aafd78fc9099f9dd6b703bac7dac3038ab4c7bd0289c4cff556000601b501f0f4d9289de5a915c1da810ba2b59f05dfd7cf13000601b50191c378ccdf2685d322fed116e9e50e000701b501bad902000601b5019f1f8d200cd306001a01b501fe0102030007049401fd02000cd52bcf098609e4ecb690830796e0c9e9cf03a1cee7b08101fac8f19ce70183a08ac5f93bd4b3abb723e5ebcda10bf7a3ef8b0ab1a987af09a0d8e2d103bb8dd7e5038af2f69b0289eecea34f000501b1014efdb19f28a493cf15c58db70ba499a905e0cbf914000601b101a8e578ccdf268bd522fed116edb30e000701b101bb9f02000601b101a91f8d200cd506001a01b101fc01000509ce01f502000cdb2bd5098609e9bdffebcd079a93eee8c103a394d5a3ef01fbbfcce2a90183dea28ef73bf0d5a9d923f6e6b2cf0bfcf7bbc50ab69eeee109a58a879f03bcdfcfcb038cae82b5028aecc9ad4f000601ae01a2e6f128b79ec115cfa7d90ba9c5c705e3a8f713000501ae0193eecb78ccdf269ddb22fed116f89d0f000701ae01bcf102000601ae01c71f8d200cdb06001a01ae01f401000602dd01e52bdf098609f19ba5aef3079fe9acbbff03a5deb78fd101fd85bad6970184c5f488c93c9fe3a6e7249388b0f10c86adbafb0abeb8c5df09acb1c4a103bfbdc1f5038ee5ec8b028cbec1934b000501af014fe195cf28d785ff15e0a8e70bb2b9f905e7eec914000501af0194e2f578ccdf26bbe522fed1178aa30f000701af01bfcf02000501af013ff91f8d200ce507001a01af01e901000905d301d302000cf92bf3098607ab94a7e2fb03aaf1fae79502809196bdf301869597fbed3cfdffa18324cbccadb50c9999b9e70aceebf3db09bb80bea503c4f9a6c90393d5bfb7028fe2b0df49000501a80150ddf38b2996d4fb1682ab830bc4a2dd05f0f9ed14000501a80196cbc978ccdf26f7f922fed117aeaf0f000701a801c58b02000601a801dd1f8d1f0cf906001a01a801d201020000000cff2bf9098607aec7cce1ed03acb7e8db83028187f283b50186d3afc4eb3d9aa19fa524dcc792e30c9eed86a10ad3e1db8d09bfb1e2f303c6cb9eaf039590cbd10290e0abe94c000601a80183a8dd29a9dfed168cc5a50bc9cefb05f3d6eb13000601a80191af78ccdf2789ff22fed117b9990e000701a801c6dd02000501a80140fb22f31f0cff07001a01a801cb01010000000d832bfd098607b0e9e5b6b903adbbdcd2f70281d784b1e10186fce9f5bf3dad8d9e9124e7eeabd70ca2cfb99d0ad785cad909c2a7fba703c7d798f303968da98d0291b4a8c54c000601d4019ca1e929b6bcb91693ac910bcd978f05f5bfbf13000601d401bff378ccdf27968322fed117c0b50e000701d401c7e902000601d4018f22f31f0d8306001a01d401c701010000131706113718040f050c080301010e0000000812011701300b0a02012803180202021028000a02df010d852bff098607b1faf1e0df03adfdd6cef10281fecdc8f7018791c78de93db6c39dc724edc1f8910ca4c0d2db0ad8d7c2bf09c3e387c103c89d96950396cbd7eb0291dea6f3019bbaf6bb51a8deaf29bceadf1696dfc70bcefb9905f6b3e95f0005019c0197d79578ccdf279c8522fed117c4830f0007019c01c8af020005019c01419922f31f0d8507001a019c01c501010000010700810dad02000d9d2c97098601898aa5b1e13ea7cb96cf25b1ad8dc90cbb8f84c30aecaee08709d5a899f903cee4f5ad039cb888d30295d6939b7e9bc2f548c6959327d5b9cd13e4cbcb0aaecc9505adce9f02e9e69d0199eead78ccdf27e49d22fed117efab0daecb06ffdd03cef701f4a57ffb429122f31c0d9d0bd10aaf0983038101e701a5694d372321150f0b07050301130dac010200000da9024d260c010706130f050903010c050201b3003f0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1489,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 132 0xebf0200050601b30100050601af01000506019b01000506019701000506018f01000506018d020100000e870700050601ff0100050601fd0100050601f70100050601eb0100050601d30100050601cd0100050601c90100051e01c7020202021a161a12070f0911070b08020410050200000dad020100000da902012100430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block49 (.nil))
      24 1875 0xfb702000bd52acf098621878487b18b13eacf9e83ed0981f5bc998306ce9ab4d6cf0380d1e9b38101e6e4a5d1e778f1beb0f936f9b3d0b720fc85b0a10afed7908b09c8ad94af08c392d5d103988f86e502ebdbc79b01f4efb7a3019bf0b0e751cfe7e1258d80cf16a1b3c90bd4c5d706cebbbd039787af0187d7e578f69b699fff238ad522fed11586b309c8dd069ea303989f0194000601bf01a91f8d230bd506001a01bf01b601000501bf01ad02000bdb2ad50986219884c0abc513f4e98d80c30986c785f4cd06d1cdd9d5c1038297d7a6ef01e7db8197a979afd5f9f73795d5ced9218d8095cf0b84aadcc509cda2fbe108c7c3fa9f0399e0fecb02ed96d3b501f5edb2ad019cc0c8a951f9e68f25a08bc116aceda70bdac5b906d1eef30398d8e101889dcb79b4b569d691239cdb22fed115919d09cdd3069ea30399f10193000501bf013ac71f8d230bdb07001a01bf01ac01000501bf019902000be72ae1098621ba85b2a0b914899ceaf9ef098fea99abe106d8b4a3d3a50385a3b38ecb01e9c8b8a2ad7aac858bf337ce99cb9d21aef5e0ab0b8fd1f5b909d78ecac508d0a6c3bb039d84ee9702f08cebe901f7e9a8c1019de0f7ad52cde2eb25c6a1a516c3e0e30be6c4fd06d8d5df039bfbc50189a9977ab0e96ac2b523c0e722fed115a6f109d7bf069ea3039d950193000601b901831f8d230be706001a01b90198010200000f8502000bf32aed0986149dd0c8f39b09998dace2f506df9aedd1890388af8ef6a701ebb5efadb17ba8b49def3886ddc7e121d0ebab870b9af98ead09e0fa99a908d9898cd703a0a8dde302f383849d01f9e59ed5019f81a6b153a1dfc725ecb78916dad49f0bf2c4c106dfbccb039f9ea9018ab4e37bad9d6baed923e4f322fed115bcc509e1ab069ea303a0b90193000601b601bf1f8d220bf306001901b6010f8402000805ef01000bfb2af5098614ab9ddceee3099fa4e4b2ad06e3df9efaa1038ab6f6e68f01ecd4948a897bfba8ff9738acb5c5b921e7b9dcef0ba2bdf4a509e7c1f8c108def5bdbf03a2c0d2eb02f4fcbf9501fb8d988d7291d0e34acc8cd12685f0a114ac83b90ad481e705b7d9976a000501b3018b91eb6bf6f123fcfb22fed115cafd09e7f3069ea303a2d118000501b3013be71f8d210bfb07001a01b301f701000508dc010c872b81098614bfd1bae88f09a8c7f7e9c106eac5e8f885038dc2d2cdeb01eec1cb958d7cf7d8919338e4f9c1fd2289afa7cb0bade58d9909f1adc7a508e7d886db03a5e4c2b702f7f2d7c901fd898ea151000601b60196f7f526ac868514c0b7fd0adedaa305bd939313000601b6019db76ce39524a18722fed115e0d109f1df069ea303a5f517000601b601a31f8d210c8706001a01b601e5010100000edd02000c8d2b87098614c9eba9e4e509ad99c1c58b06edf98df6f7038f88c0c1d901efb8a6dacf7db5efda9139819bc09f229aaa8cf90bb3b8d9d309f6a3aed708ec89aba903a7b6ba9d02f9ade3e301fe8789ab5a000601d001bcadc726bf90f714cad29f0ae486c105bff09113000501d0018ce39d6d99a724b38d22fed115ebbb09f6d5069ea303a7c718000601d001c11f8d210c8d06001a01d001dc0102000010110318110601181204011904130d0b01011218000705de010ed702000c912b8b098614d0d1f3e2c909b0a59dace706f09ba6cbc303908cb4b9cd01f087b988fb7ddfaa8ae5399487bf8b22a5d1a5ed0bb79b8ccf09f9c79ea308eeffc3dd03a8c2b4e102faaac19f01fedb868755000601ba01d5a6d326cbedc314d1b98b0ae7ced505c1d8e513000601ba0191e16dbdb324bf9122fed115f2d709f9f9069ea303a8d317000601ba01d51f8d210c9106001a01ba01d601020000010700810ecf02000c972b91098614daebe2df9f09b4f6e788b106f3cecbcab50391d2a2adbb01f0fe94cebd7e9dc1d3e339b0a9bdad22b6cc8b9b0bbceed98909febd85d508f3b0e8ab03aa94acc702fbe5cdb901ffd981915e000501b6014bfadca526def8b514dbd3ad0aecfaf305c4b5e314000501b6018dd7c76df3c524d19722fed115fdc109feef069ea303aaa518000501b6013cf31f8d210c9707001a01b601ce010200000ec302000c9f2b99098614e8b8f6dae709bb8e9ed7e906f892fcf3cd0393da8a9da301f29cb9ab957ef0b6b58b39d681bb8522cd9abd830bc4b3bf810a8584e4ed08f99d999303acaca1cf02fddf88b1028180fac95a000601b301accebd26f8b1cd14e9a1850af48b9b05c8878b13000601b301b4cf6ebbdd24e99f22fed1168bf90a85b7069ea303acbd17000601b3019b1f8d210c9f06001a01b301c201020000000ca32b9d098614ef9fc0d8cb09be99fabfc506fab595c8990394ddfe959701f2ebcbd9c17f99f0e5df39e8edb9f122d8c1d5f70bc895f1fd0a88a8d4b908fc93b1c703adb89c9302fedbe5ed0281d4f7a5019bbaf6bb4cc5c7c927858e9914f087f10af7d3af05c9efdf02e9e69d018ee3936edfe924f5a322fed11693950a88db069ea303adc901d9db72853daf1f8d210ca30bd10aaf0983038101e701a5694d372321150f0b07050301130ebd010101b6002d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1489,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 147 0xebf0200050601b50100050601af01000506019d01000506019701000506018f01000506018d010005060187020100000e810700050601fd0100050601f70100050601eb0100051f01d5021e01262314010101190c040816030e050dd3020300000dcd1a00050601c90100051a01c7021f0851040101012d090c05030c050200000dad020100000da902011d00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block51 (.cons fangEightIntervalAt1327component_01Block50 (.nil)))
      23 85 0xfb90200050601ad010005060199020100000f870700050601f90100050601e70100050601df0100051f01d90211040e16320802021719010b0b030e050ed7020300000ecf020100000ec5020122002b0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block43 (.cons fangEightIntervalAt1327component_01Block42 (.cons fangEightIntervalAt1327component_01Block41 (.cons fangEightIntervalAt1327component_01Block48 (.cons fangEightIntervalAt1327component_01Block47 (.nil))))))
      23 164 0xfa7020005060193020100000f810700050601f30100050601e10100054001d902371001081016020414140201012907130201010214050ed71a00051b01d3021f1818110502070819010403060a080110050ed1020300000ec91c00053201bf0100065c012458010f890200050601f70100050601e90100051e01d70211370a0a0b060401052f010109050a0110050200000ecf020100000ec902012100230101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1487,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2408 0xcaf2ba70986158084bca0e909c5eae19ac7078081bee0a30397a3cb88ed01f4aef9ebdb0180809ba0853a97afa5eb22f4b5fd8d0bd1bcd4af0a90b58b830984f5fae303b091d9810381d1fea10283a49be753000601b40190b2ed27a4c2a31584bcb50b82abeb05ceae8513000501b4018fd6816fcc8d2599af22f8cf16a8e90a92c7069ea303b0ed01d9db72853deb1f8d210caf24001a01b401af0100060bc601bd2bb509861597e7b3aa8b09d0d1f4b6850787f7e6b8d9039af0d1bcd701f6c3cabe810181918ed19f3ad99df6b1239bf8adb70bded2e4bd0a9bf0d4f9098f93d09903b3faf1d3038586c5b30285c9dde551000501b7014de7dad727d0fed9159ca4af0b8ee8b105d4db13000611fe0190f8d378b88125c3bd22f8cf16c28b0f000701b701b4d702000601b701b11f8d210cbd06001a01b7019d010100000e9902000cc12bb90986159ecce7d1a709d3dd8c99a9078a99cd9b8d039bf4aedde301f792cf9ed50181bac1f1cb3aec86d6c523a79dcdc30be2b4c4c10a9f93fcad099289e8cd03b586d48f038683a2ef02869dcc895b000601b10180d3e327ddd98d15a38b9b0b92b0c505d6c3cb13000601b101a78f78b88125cfc122f8cf16c9a70e000701b101b5e302000601b101c51f8d210cc106001a01b10198010200000e9102000cc72bbf098609d8adefee9f078dcca7aedb039db9facfb501f88996afd30181f8cee28d3b88a3e6e323b895bdd50be88794c70aa488f7bb0996bb8d9b03b6d8a7e90387beaf8902879bb1bf55000601ae01a689b527f0e0db15ada5bd0b97dce305d9a08d13000501ae0191ece978b88125e1c722f8cf16d4910f000801ae01b501000601ae01e31f8d200cc706001a01ae019001000602f301c92bc1098609d9f3bbdff1078edd9adff5039dfbe99ffb01f8b0d8dffd01828da8b2a33b91d896ed23bde88ddb0be9f884c90aa5dacb950997f699b503b79e99870387fcdde70287c5a8d14b000601c501b2c5fb27f78df515b0d8f30b99c0ed05da94a313000601c501848778b88125e7c922f8cf16d7df0e000701c501b7fb02000501c5013eed1f8d200cc907001a01c5018d010100002418290c0e0301010414151c0c12000704b8010e8902000ccd2bc5098609dcfed3c3950790ff81c2a9039effc6c18701f8ffddc0d10182b6dbd2cf3ba4c0f78123c98dade70bedd9e4cd0aa8fdf2c9099aecb1e903b8a9fbc30388f9bba302889996f550000601ae01cbbf872883e8a915b7bfdf0b9d898105dbfccf13000601ae01b2c378b88125f3cd22f8cf16defb0e000701ae01b98702000601ae01811f8d200ccd06001a01ae018801000509e3010cd32bcb098609e1cfb7988b0794b1dbd5f703a0c592b2d901f9f6a4d1cf0182f4e8c3913bc0de879f23da859df90bf3acb4d30aadf2edd7099f9dd6b703b9fbcf9d038ab4c7bd028996fcab4c000601b101f0f4d92896eff715c1da810ba2b59f05ded99113000501b10192f89d78b8812685d322f8cf16e9e50f000701b101bad902000601b1019f1f8d200cd306001901b1010e8102000505df01ff02000cd52bcd098609e3958389dd0795c2cf879103a18781839f01fa9de781f9018389c293a73bca92b7a923dfd7edff0bf59da4d50aafc4c1b109a0d8e2d103bac1c0bb038af2f69b0289c0f3bd4f000501d8014efdb19f289d9d9115c58db70ba499a905dfcda714000601d8018fbb78b881268bd522f8cf16edb30e000701d801bb9f02000601d801a91f8d200cd506001a01d801fe01020000180c0c290402011003180507050d0e0000000d060301021a1e23060f211603010e26000a09b3010cdb2bd3098609e7e5e6ded30798f5a99adf03a2ccccf4f101fb94ae92f70183c7cf83e93be6afc7c723f0cfde910bfaeff4db0ab4b9bcbf09a58a879f03bc939495038cae82b5028abed8f34c000601ae01a2e6f128b0a4df15cfa7d90ba9c5c705e2a9e913000501ae0193d59578b881269ddb22f8cf16f89d0f000701ae01bcf102000601ae01c71f8d200cdb06001a01ae01f701000601ae01e52bdd098609efc1e296ed079ec9ea90e103a595f687cf01fcd9fa84c90184af8f94d73c95b5b7f9248ceceeaf0c84a4a4e50abcd1df8109acb1c4a103bef0caab038ee5ec8b028c90accd4b000501a8014fe195cf28d086e115e0a8e70bb2b9f905e6eed714000501a80194c9ab78b88126bbe522f8cf178aa30f000701a801bfcf02000501a8013ff91f8d200ce507001a01a801eb01010000000cf92bf1098607a9f2ebfce503aaa8c8ad8b01ffe591e7ed0185fe8fb6b33cf3c198dd24c5a78eeb0c978d84f90acd82a48509bb80bea503c4abb6d70393d5bfb7028fb3d4814c000501ab0150ddf38b298fcae51682ab830bc4a2dd05eff8b314000601ab01b1d778b88126f7f922f8cf17aeaf0e000701ab01c58b02000601ab01dd1f8d1f0cf906001a01ab01d501000503fe01cf02000cff2bf7098607ada5c690b303abee949edd0280dbd8f8eb0186bc9ca6f53d8fdea8fb24d69efefd0c9cdfd4ff0ad1f79f9309bfb1e2f303c5fd8ab1039590cbd10290b1b9b749000601ab0183a8dd29a2d2b3168cc5a50bc9cefb05f2d4f513000501ab0196f7b178b8812789ff22f8cf17b9990f000701ab01c6dd02000501ab0140fb22ed1f0cff07001a01ab01ce01000503eb01cb02000d832bfb098607afc7acf2e703acf1f1bfe90281aaddd9bf0186e5cfc7a13da2c7898f24e1c49f890ca0c1b5830ad59ac6c709c2a7fba703c788eced03968da98d029185a7db49000601a8019ca1e929aface71693ac910bcd978f05f4bda113000601a801a5ed78b88127968322f8cf17c0b50e000701a801c7e902000601a8018f22ed1f0d8306001a01a801ca01020000000d852bfd098607b0d8a0a48103adb3e090af0281d2a089e90186faa997b73dabfbb99924e796ef8f0ca2b2a5850ad6ec9aa109c3e387c103c7cede8b0396cbd7eb0291af9eed019ba099a551a8deaf29b5da811696dfc70bcefb9905f5b1b765000501980197bd8b78b881279c8522f8cf17c4830f0007019801c8af020005019801419922ed1f0d8507001a019801c7010100000daf02000d9d2c9509860188f2dcd9bf3e9ceffa9125aaf6afd70cb8fce59d0aeac086d909d5a899f903ce95acf3039cb888d30295a6b4c57e85e9ab48b9d8cd27ced0d313e198950aace88b05adce9f02e9a8830199d3f378b88127e49d22f8cf17efab0daecb06fec303cef701f3fb7fe5429122ed1c0d9d0bcf0aaf0983038101e701a5694d372321150f0b07050301130dae010200000dab0204190f030a0f080808010a050201ad003b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1487,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 157 0xec10200050601b70100050601b101000506019f01000506019901000506019101000506018f0100051d018b021d06012a16080e093007060d0c050e89020300000e83020100000e811e00052601f90201020401010101011305012405077401010101300d04040418050200000ded2100050601d70100050601cf0100050601cb0100050601c90100050601b1020100000dab02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block55 (.nil))
      27 2256 0xbd12ac9098620f683ceb6d113e0b5af879708fda3f2bdb906cae78fd7dd02ff8bfbbf9301e5edca8ca578b3a6e7fb36dd91d29520eb8acaf30af983c3d109c3b7acfd08c09cbd9d0396bd8eff02eadee9df01f3f1bc99019bbaf6bb51a5e9b324f9f5dd1695f9eb0bcec5f506cc99990395b5fd018791ff78ccdf68fbf322fed122f8cf14ff9709c5b9069ea30397930191000601c301951f8d230bd106001a01c301c101000802ff010fbb02000bd52acd09862181acd0a2d513e79ae3aeb30980af8aa0dd06cd88f6ba9103808fd8e09f01e6bcceecf978dcda88a736effab2a920f6afeaff0afce5a3d509c6dad4b108c392d5d10397c8f1bb02ebdbc79b01f4c5aabd019bf0b0e751c1e3bf2586d091169dc9d70bd2c58906cebbbd0396c1b10187c0bb78f69b699fff238ad522f8cf1586b309c8dd069ea303989f0194000601bc01a91f8d230bd506001a01bc01ba0100050f82010bdb2ad309862192aa9384db13f1b2f1e99d0984ffedf5d306d0bbd0cddf0381d5a4d1f101e7b395fdf7799ae6f8e9378c97c2c72187a7db910b82b7f3db09cbcfcfbf08c7c3fa9f03999ac59502ed96d3b501f5c38ff3019cc0c8a951ebdad12599d7df16a981b90bd8c3e706d1eef3039892bf0188869579b4b569d691239cdb22f8cf15919d09cdd3069ea30399f10190000501c0013ac71f8d230bdb07001a01c001af010103000705de010be72adf098621b4a598c8e71485e38edef1098ea1b59fbf06d7a184f4fb0384e0bcb59501e9a0a49ff37a9780d9ed37c4d1e38321a997bbb50b8ddd93e709d5b9c5db08d0a6c3bb039cbdecc902f08cebe901f7bedadf019de0f7ad52bfc8f525bfe6fb16bff0fd0be4c1a306d8d5df039bb4db018991c97ab0e96ac2b523c0e722f8cf15a6f109d7bf069ea3039d950190000601b601831f8d230be706001a01b6019b01000601b601f32aeb0986149a93abd4c50997c2fcc9ab06de86b99c970387ebd498b901eb8db2c1ef7b939abaf137fd8c83bf21cb879bd90b9982b3f309dfa3bbf708d9898cd7039fe193fd02f383849d01f9baa5cb019f81a6b15393b79925e5f69716d6e0c10bf0bedf06dfbccb039ed6f7018a9cfd7bad9d6baed923e4f322f8cf15bcc509e1ab069ea303a0b90189000601b201bf1f8d220bf306001901b2010f87020005049f010bfb2af3098614a7de94a2fd099dd9ac8ff306e2ca86e0ff0389f38edad101ecabbc83977be680fbc938a2ddc3e721e1d1dbf10ba0c5f3fb09e5ea8adf08def5bdbf03a1f8d8f502f4fcbf9501fae2829371fe80fd4acc8cd125ffaaff14ac83b90ad481e705b6e1c969000501b6018af9f56bf6f123fcfb22f8cf15cafd09e7f3069ea303a2d118000501b6013be71f8d210bfb07001a01b601fb01000507e801e902000c872aff098614bc8eb198d109a6faf3b9df06e9afbb889b038cfea6bdf501ee98caa5937ce29adccd38db97e4a32283c1bc950babeb948709efd480fb08e7d886db03a59c80a902f7f2d7c901fcddccff54000601b70196f7f526a5ba9b14c0b7fd0adedaa305bc9acd13000601b70185a96ce39524a18722f8cf15e0d109f1df069ea303a5f517000601b701a31f8d210c8706001a01b701e80102000001070081000c8d2b85098614c6a6bfd3bb09abcbd78ed506ece2959be9038ec3f2afc701ef8f91b6917da0a7cd8f38f7b4f4c12294b9aca70bb1bde48d09f4c8fc8908ec89aba903a6edd48302f9ade3e301fddbb2b55b000601b301bcadc726b8c1e914cad29f0ae486c105bef78f13000601b301cb836d99a724b38d22f8cf15ebbb09f6d5069ea303a7c717000601b301c11f8d210c8d06001a01b301df01000507e4010c912b89098614cd8bf3fad709aed6eef1f906ef83fbfe9d038fc7cfd0d301efde9696e57dc9daedbb398a9dd4d5229fdeccb30bb59fc49109f7eca3bd08eeffc3dd03a7f9b6bf02faaac19f01feafa0d951000601e901d5a6d326c59c9d14d1b98b0ae7ced505c0dfbb13000501e9018cf9bf6dbdb324bf9122f8cf15f2d709f9f9069ea303a8d318000601e901d51f8d210c9106001a01e901d90101000003010101030101010201011b48173b020b01482b0204160000000b120117011107181401010101222103010231000c01df01972b8f098614d7a482b5c109b3a7d2c6ef06f2b6d691eb03918d9bc2a501f0d4dda7e37e87e7ddfd39a6bae4f322b0d6bcc50bbaf2949709fce19ecb08f3b0e8ab03a9cb8a9902fbe5cdb901ffad868f50000501df014bfadca526d8a3eb14dbd3ad0aecfaf305c3bbfd14000501df018dbf996df3c524d19722f8cf15fdc109feef069ea303aaa518000501df013cf31f8d210c9707001a01df01d1010100000207030f17011714053d0b010c0000000b080303020e09192c0201012e0d010705011228000a04a3010c9f2b97098614e4eeeb83f909b9be828db706f6faa3d6d3039394d684bd01f1f2e6e98b7edace9ed539cc8ca59b22c7a0fcdd0bc2b5d49f0a83a7edb308f99d999303abe2cf9102fddf88b10280d4e2d751000601b601accebd26f1d8d314e9a1850af48b9b05c78cd513000601b6019c916ebbdd24e99f22f8cf168bf90a85b7069ea303acbd17000601b6019b1f8d210c9f06001a01b601c5010100000ec102000ca32b9b098614ebd49fab9509bcc999f0db06f99c8ab987039498b3a5c901f2c1ebc9df7f8481bf8139def585af22d2c69ce90bc697b4a30a86cb94e708fc93b1c703aceeb1cd02fedbe5ed0281a8d0fb5a000601b301c5c7c926feb38714f087f10af7d3af05c8f58113000501b3018ecacd6edfe924f5a322f8cf1693950a88db069ea303adc918000601b301af1f8d210ca306001a01b301c001020000000cab2ba3098614f99f87f9cd09c2dfc9b7a306fddfd7fdef03969fede7e101f3dff58b877fd6e7ffd93a84c6c5d722e990dd810bcddaf4ab0a8d91e3cf0981ffe2af03af85f6c50380d5a0e50282d0adc3019ba099a54cf7b9e12797e7ef14fdd5c90afee3d705ccc5d902e9a883018fa7c56fa881258dab22f8cf16a1cd0a8fa3069ea303afe101d9db72853dd71f8d210cab0bcf0aaf0983038101e701a5694d372321150f0b07050301130eb5010101b600330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1487,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xec30200050601b70100050601b101000506019f01000506019901000506019301000506018f01000523018b020e0406012c0423060104010118250301070112050e89020300000e83020100000e812400051e01f9020b072e16041302020107110810090f0110050200000ded1900050601d70100050601d10100050601cb0100050601c90100050601b1020100000dad02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block57 (.cons fangEightIntervalAt1327component_01Block56 (.nil)))
      24 108 0xfc30200050601bb0100050601b101000506019d020100000f890700050601fd0100050601eb0100050601e10100050601db020100000ed302060603020501191816120503111d0114020412050200000ec70206010b24126315061925010703010e050233002d0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block59 (.cons fangEightIntervalAt1327component_01Block58 (.nil)))
      24 127 0xfc30200051f01bd021107203f190a0d0b0501050101020e050fbb020300000fb11a000506019d020100000f8b0700050601fd0100050601eb0100050601e10100050601db020100000ed302471f02070e0d00051b0109070c050200000ec7020203010501190c05077019040a111701090e010114050221002d0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1483,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1847 0xcd32bc7098609dea1958ff70791f6988393039fb5dcaffd01f9a09de9cb0182c7deee953bac9fbddb23cddfd89d0bef9ff2df0aaaaaa9f3099f9dd6b703b8e3b8d1038ab4c7bd0288bbd5974d000601b101f0f4d92889859315c1da810ba2b59f05dcdc9513000601b101c5d1788ec52685d322eccb16e9e50e000701b101bad902000601b1019f1f8d200cd306001a01b10187010005038b018502000cd52bc9098609dfe69cfd91079386d9c295039ff7b4a9db01f9c7d2cc9d0182dcb1ae833bb5d0cf8d23d3b0afbb0bf1908fe90aabfbb5b509a0d8e2d103b9a991e7038af2f69b0288e5bdf14f000501da014efdb19f288fb09515c58db70ba499a905ddd08314000501da0192dce7788ec5268bd522eccb16edb30f000701da01bb9f02000601da01a91f8d200cd506001901da010e8401020000050a02020260022302070b0904060e000000110301041824230129060708020305011029000b01e201db2bcf098609e4b5b4c4df0796b89dff9b03a1bcbc96f501fabdf0f49301839aa8edcd3bd1e483a323e4a2b5950bf6e0e7870ab0eed7fb09a58a879f03bafa9da9038cae82b50289e2f7ff4b000601e201a2e6f128a2b19b15cfa7d90ba9c5c705e0abcd13000501e20193a2a9788ec5269ddb22eccb16f89d0f000701e201bcf102000601e201c71f8d200cdb06001a01e201fd010100000e01040401180f03320e0005068801270301030102140000001003010202090f052b120105360a03030201121d000b038401e52bd9098609ec8edbe6e1079c8ae5baa503a484f3f7cb01fc82f8e1ad018481c5acf33c80d9da9d2480b5e9ab0c8091f8b90ab98491c509acb1c4a103bdd6db97038ee5ec8b028bb483c14b000501ab014fe195cf28c288a515e0a8e70bb2b9f905e4eef314000501ab01949697788ec526bbe522eccb178aa30f000701ab01bfcf02000501ab013ff91f8d200ce507001a01ab01f1010005068201db02000cf92bed098607a7aff4b0b903a995e3b8f701ff8d88bbe10185cffeabbf3cdec5889124b8dcd1d70c92f49b9d0ac9af84d909bb80bea503c38fd6f30393d5bfb7028ed69ac549000501d30150ddf38b2981b6b91682ab830bc4a2dd05edf5bf14000501d30195fdf3788ec526f7f922eccb17aeaf0f000701d301c58b02000601d301dd22e11f0cf906001a01d301da01020000120c30180a0902032604060d0b1200051301020e051e01018b052b0507040b02010e10000a0384010cff2bf3098607aae1b8edbf03aadaeba691028083a6e3d701868df5eb893cfad8bca724c9ced7b10c98c4f2bb0acea2a79f09bfb1e2f303c4e0e2b5039590cbd1028fd3d4d346000601a80183a8dd2994b7bf168cc5a50bc9cefb05f0d18913000601a801c3b5788ec52789ff22eccb17b9990e000701a801c6dd02000501a80140fb22e11f0cff07001a01a801d301000506f4010d832bf7098607ad82bbebc303abde9b99cd0280d290a8fb0186b79aeae53d8dbadf8b24d4f085ed0c9ca5accf0ad1c4bea309c2a7fba703c5ec94e103968da98d0290a7a68746000601dc019ca1e929a18dc31693ac910bcd978f05f2b8e513000501dc0196f1e1788ec527968322eccb17c0b50f000701dc01c7e902000601dc018f22e11f0d8306001a01dc01cf010100000a0a04012f012802020101010118051f080103011400000013201528020102020117150201010a0804031230000b048901852bf9098607ae92fdaac503ac9ff393ab0280f9c58bcd0186cbedaad33d96ebf0bd24dac0dd8b0c9e95c9d90ad395c9e509c3e387c103c6b1edf70396cbd7eb0290d18ee1019aeadef951a8deaf29a7b8c51696dfc70bcefb9905f3acd35e0005019e019788f7788ec5279c8522eccb17c4830f0007019e01c8af020005019e01419922e11f0d8507001a019e01cd010100000db502000d9d2c9109860284d2beaba50188c3cba8fb3e87b9c195259e88f3f30cb4d8a6d10ae6e2d3fd09d5a899f903ccf69bff039cb888d30294c6f7997ddab697470005019501c0fedf030009019501adce9f0300060195019eff788ec527e49d22eccb17efab0e0007019501cef70200060195019122e11d0d9d06001a019501b401020000000da12c9509860188ecf0a8d73e9a9be3f925a9aaa2af0cb8b8e0e50aea84eb8109d89eb2ad03ce81ceab039db4e68f02959ac8cd7e80b8a33e000501bd01ccf88b03000901bd01af9dcb03000601bd01cdab788ec527f0a122eccb17f6c70e000801bd018301000601bd01a522e11c0da106001a01bd01af010100000113050b0c2c01011b18070b0401011400051401190d3d130201010b0d140408050a02011011000a0196010da32c9709863ea3ccf5ab25aefaf9cd0cbaa8fdef0aebd5f6c309d9d9bec703cec7a7c1039df394ed0295c4b1a77e93b9a948a0dfc127d2f4e113dab1a90aa99ff705b085a102e8abcf0199e4c1788ec527f6a322eccb17fa950daecb06fc8f03d0c901f3a77fb942af22e11b0da30bcb0aaf0983038101e701a5694d372321150f0b07050301130dad0101018c00270101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1483,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block61 (.nil))
      32 2520 0xf8f02000bf32ae70986149398f197990994ae9c969706dbddd0b2b30386e4dedcdd01eabcb8eaeb7ae8e6f4f537e9e8fafb21bfbefcfd0b9594feff09dbf6819308d9898cd7039ed280b102f383849d01f8e4b3b7019f81a6b152f6e6bd25d8f4b316cef9850becb39b06dfbccb039dc8930189edb17bad9d6baed923e4f322eccb15bcc509e1ab069ea303a0b9018e000601b201bf1f8d220bf306001a01b2010614b1010bfb2aef098614a0df838bb1099ac2bbcaff06e09fd6aebb0388ebbec3d501ebda8bf5b37bbbb0f4ad388fadc0c321d681d9f50b9cd5f3a709e2baaf9b08def5bdbf03a0e8e58902f4fcbf9501fa8bd69f71d6e1b14acc8cd125f2a0bb14ac83b90ad481e705b4f2ad69000501b3018aca896bf6f123fcfb22eccb15cafd09e7f3069ea303a2d118000501b3013be71f8d210bfb07001901b3010f810200060bd201872afb098614b5889df9d509a3e0eada9b06e782dfa8c7038bf5ce9e8901edc6c8c59f7cb79ff3c138c7d4a8ef21f7e5e5a90ba7f7a1e309eca0f4a708e7d886db03a48afc8d02f7f2d7c901fc86cabb50000601b60196f7f52698a2c714c0b7fd0adedaa305baa9c113000501b6018bd58d6ce39524a18722eccb15e0d109f1df069ea303a5f518000601b601a31f8d210c8706001a01b601ef01000504c901e702000c8d2b81098614bf9cebb0e709a8b082a1e906eab4a3e5cd038dbad68ba301eebce6ed957cf597b38b38e3e7dd852288d7eb830badc7f98109f19496ed08ec89aba903a5dc87cf02f9ade3e301fd8484c954000601ba01bcadc726aba3cd14cad29f0ae486c105bd858b13000601ba019acf6d99a724b38d22eccb15ebbb09f6d5069ea303a7c717000601ba01c11f8d210c8d06001a01ba01e601020300070a9d01e102000c912b85098614c5fff4aaf309abba91fc9d06ecd5a6e3d1038ebe85fedf01ef8bd0b2b97d9ebcb2e738f6c9ffe92293f999bf0bb1a8b39509f4b6adf108eeffc3dd03a6e7b9fb02faaac19f01fdd7d5fd54000601d901d5a6d326b7f9d114d1b98b0ae7ced505beece713000501d9018cc8fb6dbdb324bf9122eccb15f2d709f9f9069ea303a8d318000601d901d51f8d210c9106001a01d901e001020000242a0236130507120800000010030319231f030101012f0215010220000d0bd701972b8b098614d094c1e28509b089a9c3eb06f086eba0d70390838debf901f081eedaaf7ddcb3f2b13992ddb3ff22a4eb9f990bb6f98ab309f9a9d0b708f3b0e8ab03a8b8c5bd02fbe5cdb901fed5908b50000501b6014bfadca526cafad714dbd3ad0aecfaf305c1c8b114000601b6018ebd6df3c524d19722eccb15fdc109feef069ea303aaa517000501b6013cf31f8d210c9707001a01b601d70100050bd201cd02000c9f2b93098614dddad3d69d09b69dc8f8d306f4c8f19cdf039289edd2f101f19fc1e4f77eaefdf1e939b8a1f9c722bbadfc910bbeb9fedb09ffedfebf08f99d999303aacfaa9502fddf88b101fffcb2f354000601b601accebd26e4a6df14e9a1850af48b9b05c597e913000501b6018deb956ebbdd24e99f22eccb168bf90a85b7069ea303acbd18000601b6019b1f8d210c9f06001a01b601cc010005078f01c702000ca32b97098614e4bddcd0a909b9a7d8d38706f6e9f49ae303938d9dc6ad01f1eeabaa9b7ed8a2f1c539cb849cab22c6cfaacd0bc29ab8ef0a839095c308fc93b1c703abdadcc102fedbe5ed0280d084a754000601b301c5c7c926f0fce314f087f10af7d3af05c6ffc513000601b30199c16edfe924f5a322eccb1693950a88db069ea303adc917000601b301af1f8d210ca306001a01b301c60100050a97010cab2b9f098614f283eec4c109bfbbf887ef06fbabfa96eb039593fdada501f38bfeb4e37faaecf0fd39f0c8e1f322dd9287c50bc9dbad970a89d4c3cb0981ffe2af03adf1c1990380d5a0e50281f7a78f51000501b7014cf7b9e1278aa8eb14fdd5c90afee3d705cacefd14000501b7018ef6996fa881258dab22eccb16a1cd0a8fa3069ea303afe118000601b701d71f8d210cab06001a01b701bb01000802eb01000caf2ba3098614f8e6f7becd09c2c687e2a306fdccfd94ef039697ada0e101f3dae7fa877fd491f0d93a83ab84d722e8b3b6810bcdbbe7ab0a8cf6dacf0984f5fae303aefcf3c50381d1fea10282caf8c352000601b40190b2ed2796feef1584bcb50b82abeb05ccb6d913000501b4018fa4c56fcc8d2599af22eccb16a8e90a92c7069ea303b0ed01d9db72853deb1f8d210caf24001a01b401b501010000000cbd2bb109861590c1d6e9f709cda9beded90785c0c7cdfd0399e394f4f301f5eed9acc50180e4d3afdb3ac582feb5238fe898d30bdacdb2f10a98aeab9d098f93d09903b2e4e3df038586c5b30284efd5b958000501bb014de7dad727c3abfd159ca4af0b8ee8b105d2e1db14000601bb01c6df788ec525c3bd22eccb16c28b0e000701bb01b4d702000601bb01b11f8d210cbd06001a01bb01a301010000010700810e9f02000cc12bb509861597a4dfe48309d0b3ceb98d0787e1cacc81039ae6c4e8af01f6bdc2f1e901818df8afb73ad7e5a199239b89c78f0bdeaded850a9bd0c2a1099289e8cd03b3f0968b038683a2ef0285c3a6ed5f000601b10180d3e327d0828115a38b9b0b92b0c505d4c9b713000501b10190f58b788ec525cfc122eccb16c9a70f000701b101b5e302000601b101c51f8d210cc106001a01b1019e010200000e9702000cc72bbb098609d582e680db078b938f8987039cabccd5c901f7b3e199df0181cbefef813af3f8d5af23abfbcce90be3fec4a30aa0c3e4e70996bb8d9b03b5c1a1cd0387beaf890286c0e0fb55000601dc01a689b527e3838715ada5bd0b97dce305d7a58113000601dc01bacd788ec525e1c722eccb16d4910e000801dc01b501000601dc01e31f8d200cc706001a01dc01960102000075031e12160208040702033007040d140005140116023011070b010a0101032f130201011011000a02e6010cc92bbd098609d6c7ededf5078ca3d0c889039ceda4cfa701f7db95fcb10181e0c2aeef3afda9e6e123b1cca4870be5eee1ad0aa294f0a90997f699b503b686fae30387fcdde70286eac9d54c000601b101b2c5fb27e9ae8915b0d8f30b99c0ed05d898ef13000501b10191d1e3788ec525e7c922eccb16d7df0f000701b101b7fb02000501b1013eed1f8d200cc907001a01b10193010100000e8f02000ccd2bc1098609d9d1fdc8a9078ec4d3c68d039df0d4c2e301f8a9ffc1d5018289e7aecb3b908c89c523bcedd2c30be9cf9bc10aa5b787ad099aecb1e903b792ad8f0388f9bba30287be9b89019aeadef94ecbbf8727f6848d15b7bfdf0b9d898105da80cb02e8abcf0192808f788ec525f3cd22eccb16defb0daecb06fc8f03b98701f3a77fb93f811f8d200ccd0bcb0aaf0983038101e701a5694d372321150f0b07050301130e8e010201b4003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1483,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xec90200050601bd0100050601b70100050601a501000506019f0100050601970100051a019502081208242f020c33010803010c050200000e91150005060189020100000e870700053601ff0201191404185c0a0f0219150305010f0101021400063601f3021d04140c03021f1d0b04010201010e1100052001dd0100052001d50202020315020f0a141504010101300d0803011400062001d10100052001cf020108010101191701110778080f0118020a0d12050200000db51b00050601b1020100000daf0211050150112e01070303010406020e05021900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1483,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 234 0xec90200050601bd0100050601b70100050601a501000506019f0100050601990100051e01950206061619020d0b150201181107090c041200052a010e91020005060189020100000e870700053601ff021103080a0e300e1809180106030701081200061801f302190718142908020910150309010d0101101300052201dd0100052201d5021504050119071026040401010130090403050202141700052001d10100052001cf02080d4b0d0406011817010801080301020113000626010db50200050601b1020100000daf020d04040248080901030101010124090c0f011205021d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block62 (.cons fangEightIntervalAt1327component_01Block63 (.nil)))
      26 1020 0xfcd0200052101cb020b010101011602120617552103062a1910050fc9020300000fc31c00050601b90100050601a5010005060191020100000f830700050601f10100050601e70100050601e1020100000ed902080d0219093d01012f0d01020204020210050200000ecd0201210030010108039301cf2ac3098620e5868bd4cb13d69da0ccad08f8d38ee8c306c7b4b5c48f02fdc6afcdc101e4f782fba777f599f7b936c0f4c1f720da92dae10af3b0f3cb09bec2b1ef08bee1b1830394ebbba502eaa0bb8101f2f3d6e3019ba099a550fbf2a124e6ee8f168ac2890bc8c79706cb88870393e4ef0186cca578b88168e9ed22f8cf22eccb14fbc909c3e7069ea30396cd018f000601d3018b1f8d230bcf06001a01d301cb010100000603170a1c080454221a2b060c1200070682010fc902000bd12ac5098620ead8d38fd513d9cee589b308fa9896d5dd06c8c4f7839102fe8887c79f01e59eb7ddf97889ecb7a736caa5d3a920dfe3b1ff0af5a190d509c093bdb108c09cbd9d0395b194bb02eadee9df01f39dbfbd019bbaf6bb5189eabf24ed9991168ea8d70bcac68906cc99990394aab10186e3bb78ccdf68fbf322fed122eccb14ff9709c5b9069ea30397930194000601c001951f8d230bd106001a01c001c80102000001070081000bd52ac9098620f5fde285e913e0b1ee83bf08fda2a6b09106cae5fa819502ff8bb7badb01e5eda1a39d78b391b78336dd87f68d20eb84e0bb0af981cae909c3b5d4b508c392d5d10396bcc6e702ebdbc79b01f3f190f1019bf0b0e751a5dafb24f9ef951695f5f30bcec3ed06cebbbd0395b5b5018791e778f69b699fff238ad522eccb1586b309c8dd069ea303989f019a000601bf01a91f8d230bd506001a01bf01c1010100000fb702000bdb2acf09862186f5b8b78713eac6bbbad10981f1bdf7df06ce97bebe9b0380d0bfa7f501e6e3bfcb9378f188f6cd36f99baaa320fbf6e6950afed2a28709c8a8f6fb08c7c3fa9f03988dd2a902ed96d3b501f4eecaff019cc0c8a951cfc3d5258cf09b16a1a9dd0bd4c0c306d1eef3039785fb0187d7a979b4b569d691239cdb22eccb15919d09cdd3069ea30399f10199000501bf013ac71f8d230bdb07001a01bf01b6010200000fa302000be72adb098621a8e4e599c313feefd6a8f5098b8fed86fb06d4fac7b8a70383dacf82a901e8cffc9aff79ecf7f5e137b1c292cf219ddaf1c90b89f3d0c309d28fbc8708d0a6c3bb039bafe9ad02f08cebe901f6e9bf9b019de0f7ad52a3958925b2f2a716b891b10be0b9ef06d8d5df039aa7870188e2ad7ab0e96ac2b523c0e722eccb15a6f109d7bf069ea3039d9501d9db72853b831f8d230be70bcb0aaf0983038101e701a5694d372321150f0b07050301130fa2010201c200150101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block65 (.cons fangEightIntervalAt1327component_01Block64 (.nil)))
      26 151 0xfcf021f1701110502581f01180f070211040410050fcd1700051301cb02073502480a120c0908050fc9020300000fc31400050601b90100050601a5010005060191020100000f850700050601f10100050601e9020100000ee3021304022f020f090b0802031814011004070112050ee1020300000ed902040402012d010f02086c25210f010e050200000ecf02013c00330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1481,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2944 0x1070081000ca32b95098614e0f2bba2f309b7d6f8849d06f5d0e98bd10392c7d2d6df01f1c4cb9ab97ec2b3cae739c18be7e922c0d3f1bf0bc09bfb950a81b2d5f108fc93b1c703ab90f1fb02fedbe5ed0280a3ddfd56000601b601c5c7c926eaa1d114f087f10af7d3af05c684e713000601b60180fb6edfe924f5a322e6c91693950a88db069ea303adc917000601b601af1f8d210ca306001a01b601c9010005078f01bf02000cab2b9d098614eeb6a1e9fb09bdea8fb09506fa928ba3a90394ce85908701f2e28389d17f94efa9cf39e6c9f08122d792dce70bc7dbc9cd0a87f5f3c90981ffe2af03ada7a6c30380d5a0e50281cae3f554000501b6014cf7b9e12783c9a914fdd5c90afee3d705c9d3cf14000502f1018eddc36fa881258dab22e6c916a1cd0a8fa3069ea303afe118000601b601d71f8d210cab06001a01b601be010200000eb902000caf2ba1098614f598958dbf09c0f3db869106fcb2dcaf950395d19eacdb01f3b0df819d7fbe8d998339f9a8f48d22e2b292bb0bcbbbb0e90a8b97c2b50984f5fae303aeb2c0e70381d1fea102829ea6f15a000601bb0190b2ed27909d951584bcb50b82abeb05cbbb830380d1e3018f8be777f9e72599af22e6c916a8e927000701bb01b0ed01d9db72853deb1f8d210caf0e001a01bb01b80100080f96010ea702000cbd2baf0986158ceee8c9ed09cbd5a3f3830784a4f898cf03999cb6d18101f5c4a0e3e70180ceb5def93abaf5c2b72389e08ea10bd8cada8b0a96cd96af098f93d09903b299dce5038586c5b30284c2d1a356000501b4014de7dad727bcc2cf159ca4af0b8ee8b105d1e4f914000601b401ade577f9e725c3bd22e6c916c28b0e000701b401b4d702000601b401b11f8d210cbd06001a01b401a6010006049901c12bb309861593d0dbedb109cedeefc8ff0786c5c9a4bb039a9fcfedd501f692fcdbb30180f7d3cead3acdd4c6c32394ffc3f50bdcaac1a70a99eee59b099289e8cd03b3a4f789038683a2ef028596949f51000601b40180d3e327c996bb15a38b9b0b92b0c505d3ccad13000501b40190dc8977f9e725cfc122e6c916c9a70f000701b401b5e302000601b401c51f8d210cc106001a01b401a101010000000cc72bb90986159de3c8e2d709d3ada189f90789f6c2f69d039be4b5d8d301f78986cee50181b5c0b5bb3ae9e38cd523a5eed4b30be1fa9c910a9ee19bbd0996bb8d9b03b4f5debf0387beaf89028693b8d958000601b101a689b527dc949d15ada5bd0b97dce305d6a7bb13000601b101a1bf77f9e725e1c722e6c916d4910e000801b101b501000601b101e31f8d210cc706001a01b1019901000502df019702000cc92bbb098609d4f286f4f7078b86ebbc93039ca682a6fd01f7b0b4cacb0181ca8fad953af392cedb23abbeaf9d0be3ea8fdf0aa0b282f30997f699b503b5bbabd10387fcdde70286bd9a974f000601ae01b2c5fb27e2be9315b0d8f30b99c0ed05d79b9513000601ae01b8d177f9e725e7c922e6c916d7df0e000701ae01b7fb02000501ae013eed1f8d200cc907001a01ae019601000602df01cd2bbf098609d7fbd2caf3078da7bcc7ff039da99bc3d101f7ff90c2970181f3ad9cc93b85f1d2e723b6dde4f10be7c9f6fb0aa3d3d1df099aecb1e903b6c6c5f50388f9bba3028790dd934b000601b101cbbf8727ef91ff15b7bfdf0b9d898105d982c913000501b10191e6f577f9e725f3cd22e6c916defb0f000701b101b98702000601b101811f8d200ccd06001a01b1019101000502df018b02000cd32bc5098609dcca848bed0790d8b699e1039eee81aecf01f8f59ab5c90182b19a83d73ba28098f923c7ccf5af0bed99d1e50aa8c68881099f9dd6b703b897adab038ab4c7bd02888e81cd4f000601ae01f0f4d928828fe115c1da810ba2b59f05dbddd713000601ae01acab77f9e72685d322e6c916e9e50e000701ae01bad902000601ae019f1f8d200cd306001a01ae018a010006049001d52bc7098609de8ee9f6eb0791e8dedfd7039fafcdfcf901f99cc8b1af0182c5e8fbb13babafdaff23cd9cd0990bef89c5b30aaa96efb709a0d8e2d103b8dcfabd038af2f69b0288b7e38b4b000501b1014efdb19f2888b9d715c58db70ba499a905dcd1b114000501b10192c3bd77f9e7268bd522e6c916edb30f000701b101bb9f02000601b101a91f8d200cd506001a01b10187010100000e8102000cdb2bcd098609e2dd9bb7e5079599d8b1b903a0f4b3e7f701fa92d2a4e1018383d5e2bf3bc7bea19123de8be0d70bf4d9a09d0aaf89a5d909a58a879f03baade1f3038cae82b50289b587c555000601b101a2e6f1289bb7b915cfa7d90ba9c5c705dfacbf13000601b10188f377f9e7269ddb22e6c916f89d0e000701b101bcf102000601b101c71f8d200cdb06001901b1010e8002000505b301f502000ce52bd7098609eab598cedb079aeba38f8703a3bcb2efc901fbd7b88fdf0183eae0b9813bf6abebaf23fa9aa6e90bfe88e2a30ab79daae709acb1c4a103bd89e3cd038ee5ec8b028b85eefb4f000501a8014fe195cf28bb898715e0a8e70bb2b9f905e3ef8114000501a80193fccd77f9e726bbe522e6c9178aa30f000701a801bfcf02000501a8013ff91f8d200ce507001a01a801f401000508fb010cf92beb098607a68eb8caa303a8ccb0feed01fee183e5db0185b8f5e6853cd486ffeb24b2b7b38d0c90e7e6af0ac7c5b58309bb80bea503c2c1e7810393d5bfb7028ea7bde746000501ab0150ddf38b28faaca31682ab830bc4a2dd05ecf48514000501ab0195e48177f9e726f7f922e6c917aeaf0f000701ab01c58b02000601ab01dd22db1f0cf906001a01ab01dd010100000dd702000cff2bf1098607a9bfb29c8503aa9196e9eb01ffd78dd98d0185f6e2cd933cf095c5fd24c3a6c3cb0c96b7c1990accb7eba509bfb1e2f303c492ceb7039590cbd1028fa4e2a14f000601af0183a8dd298daa85168cc5a50bc9cefb05efcf9313000601af01a9b777f9e72789ff22e6c917b9990e000701af01c6dd02000501af0140fb22db1f0cff07001a01af01d601020000010700810dd302000d832bf5098607abe083a7f103ab94b086bf0280a5e9d0d90186a080bcc73d82f4ca8924cec5f99f0c9a97a8b50acfd9ba9109c2a7fba703c59de8db03968da98d028ff8a59d53000601ab019ca1e92999fdf11693ac910bcd978f05f1b6c713000601ab01d7db77f9e727968322e6c917c0b50e000701ab01c7e902000601ab018f22db1f0d8306001a01ab01d201000501ab01d102000d852bf7098607acf0abede703abd5fcd4e90280cd97ccbf0186b4cfb4a13d8ca48c8f24d495d4890c9c879c830ad1aaa1c709c3e387c103c5e3b5ed0396cbd7eb0290a286db019ad081e351a8deaf29a0a7e71696dfc70bcefb9905f2aa61000603ce0196eeed77f9e7279c8522e6c917c4830f0007019e01c8af020005019e01419922db1f0d8507001a019e01d0010005019e01b702000d9d2c8f09860284a5bf9a870188ac82d0d93dfcdea4d72597d296810cb2c687ab0ae4f3facf09d5a899f903cca6d3c5039cb888d302949798c37dc4dccd410005019801ba95e5030009019801adce9f03000601980184c577f9e727e49d22e6c917efab0e0007019801cef70200060198019122db1d0d9d06001a019801b6010005019801b302000da12c9309860188d5a0c08d3e8fbda8e325a2f1cbd50cb6a5eec70ae895c9bb09d89eb2ad03cdb1ede9039db4e68f0294eadbbf7dead8913b0005019801c68d89030009019801af9dcb030006019801b2e977f9e727f0a122e6c917f6c70e000801980183010006019801a522db1c0da106001a019801b2010200000db102000da32c9509860188e9efb7e73e98eceae925a8c1a6bf0cb895e2950ae9e6b0f109d9d9bec703cdf7bafb039df394ed029594bcfd7dfdd5f34894a2fb27cc88db13d6fdf30aa7bbed05b085a102e7edb50199c9fb77f9e727f6a322e6c917fa950daecb06faf503d0c901f2fd7fa342af22db1c0da30bc90aaf0983038101e701a5694d372321150f0b07050301130db00102019b00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1481,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xecb0200050601c10100050601bb0100050601a70100050601a301000506019b01000506019901000506019301000506018b010005060189020100000e810700050601f50100050601df0100050601d90100050601d30100050601d10100050601b90100050601b3020100000db102010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block67 (.nil))
      29 2316 0xfd702000bcb2abd098620d48eb5a3ad13cc88d3959b08f483f7a0f506c482f1878902fc81a7e0a701e480e4d3b177b7a2b7ef36a4e18de120c9a0d5870aede09cad09b9cf8fa908bbeb98cf03939aafe302e9a3ddc501f1f69cd5019aeadef950d289c724d3ed8915ff8e9f0bc2cac106c8e5e3039294a9018686e3788ec568c5e122eccb22e6c914f4ad09c0c3069ea30395c10194000501ea0139f71f8d230bcb07001a01ea01d601000510cd01050401010c555d0313352401080202100000000b0305020e0d3c240e0a0c07010202011024000a10cd010bcf2ac1098620dfb1cadec913d2eac6b8df08f78dc2f6f106c6a3c292f502fd84c0fcfb01e4cfc0cafd77e0c0a7a336b7c091ed20d4c08adb0af1c083c909bcf0de9508bee1b1830394a5ca8702eaa0bb8101f2c9dfd1019ba099a550edf59b24e0c0f51686da930bc6c7cd06cb888703939f950186b58778b88168e9ed22f8cf22e6c914fbc909c3e7069ea30396cd0190000601c0018b1f8d230bcf06001a01c0010510c40101070081000bd12ac3098620e58395bc9713d69bc08ac108f8d2a8e1ef06c7b3ead8eb02fdc68dcba501e4f6eec6e377f58f9efd36c0efd3f320da8fe5c50af3aff79709bec1c5cb08c09cbd9d0394eb979902eadee9df01f2f3c18f019bbaf6bb50fbeb8524e6eaeb168ac08d0bc8c69306cc99990393e4cb0186cc9978ccdf68fbf322fed122e6c914ff9709c5b9069ea30397930195000601bf01951f8d230bd106001a01bf01cb01000504d001c502000bd52ac7098620f0a6aaf7b313dcfdb3ae8508fbdbf4b7eb06c9d4bbe4d702fec9a6e7f901e5c5cabeaf789ead8eb136d3ced7ff20e5af9b990af78fdeb309c1e394b708c392d5d10395f6b1bd02ebdbc79b01f3c7848b019bf0b0e75197d6d924f3bed716928c810bccc39f06cebbbd0394efb70186fabd78f69b699fff238ad522e6c91586b309c8dd069ea303989f0193000601d501a91f8d230bd506001a01d501c4010200002201490a090401300f02020201031300080bfa010fbb02000bdb2acd098621819b8b909d13e790a0a3ab0980aaa5f8e506cd85b5b6b903808e8cd2f701e6bbd4b1e178dc99f5bf36efdd9e9120f69eabd70afcdfb99d09c6d5cad908c7c3fa9f0397c798f302ed96d3b501f4c4a8c5019cc0c8a951c1b8972586bcb9169dbdef0bd2bef106d1eef30396bfd90187bff379b4b569d691239cdb22e6c915919d09cdd3069ea30399f10194000501bc013ac71f8d230bdb07001a01bc01ba01000602f101e72ad9098621a384cbc1f113fbb5fa8df70989c788fad906d3e7a8d9fd038397d8a8f301e8a7e898c579d7f3c3db37a7faaab52197fcccd30b87feeef109d0bab79d08d0a6c3bb039ae8e7df02f08cebe901f6bef1b9019de0f7ad5294fb9325acb7fd16b4a1cb0bdeb69506d8d5df0399e09d0188cadf7ab0e96ac2b523c0e722e6c915a6f109d7bf069ea3039d95018f000601b501831f8d230be706001a01b501a5010100000f9302000bf32ae50986148fdbd3f8c30992e3ebfccd06dac99bfdc10386a1a3feef01ea93fbffa97ad3cd91f737e097b6d921b9daedcf0b939ea4c509da9fa3e108d9898cd7039e8ab6cb02f383849d01f8b9baad70f79ac34a9a9ab925d2b3c1149eb5e10accf1bf05b0abf772000501b20189d5cb6baed923e4f322e6c915bcc509e1ab069ea303a0b918000601b201bf1f8d210bf306001a01b201920100050382010bfb2aed0986149d9fbabfcb0998f783a8c506df8abe95990388a7d6b89701ebb1b3eec17ba688f0df3885d5bef121d099d8f70b9addf2fd09e0e2c1b908def5bdbf03a0a0eb9302f4fcbf9501f9e0c0a571c391cb4acc8cd125ebdb9914ac83b90ad481e705b3fadf69000501d0018ab2936bf6f123fcfb22e6c915cafd09e7f3069ea303a2d118000501d0013be71f8d210bfb07001901d0010f850101000016022f0218090604051602090c030c0903011219000705fe010ef302000c872af9098614b1c594aa9709a293e6aab906e5ecb1b8dd038bb1a28e9301ed9dc7d5a57ca1e2befb38bdf2cb9521f1f7f9f30ba5fda8d109eac7adfd08e7d886db03a3c2b9ff02f7f2d7c901fbdb899955000601b30196f7f52691d6dd14c0b7fd0adedaa305b9b0fb13000501b3018bbcff6ce39524a18722e6c915e0d109f1df069ea303a5f518000601b301a31f8d210c8706001a01b301f201020000000c8d2aff098614bbd8819fbd09a6e297ebb306e99dab8abf038cf687f99101ee93d1c8d77cdfcfa68938da8191a72282e78ab10babcd83bb09efb9e49f08ec89aba903a593a1b502f9ade3e301fcd8add357000601b301bcadc726a4d4bf14cad29f0ae486c105bc8c8913000601b30182b56d99a724b38d22e6c915ebbb09f6d5069ea303a7c717000601b301c11f8d210c8d06001a01b301e901000504ca010c912b83098614c2b9f4c38109a9ebe3c1af06ebbdfc96ab038df9a195e501eee2adc0a37d88ed95bd38ece095b3228e86c0850bafacead709f2dbb38b08eeffc3dd03a69ebbd902faaac19f01fdabf0cf51000601b601d5a6d326b1a8ab14d1b98b0ae7ced505bdf3bd13000601b601b0d96dbdb324bf9122e6c915f2d709f9f9069ea303a8d317000601b601d51f8d210c9106001a01b601e3010100000edb02000c972b89098614cccce1b8a709aeba9582a906eeeef5e88d038fbe8780e301efd8b7b3d57dc6d9fccb3988eedbc5229ef5d0c30bb4fcc5c109f7cde9ad08f3b0e8ab03a7efa38f02fbe5cdb901fea995895a000501e1014bfadca526c4a68d14dbd3ad0aecfaf305c0cecb14000501e1018cf68f6df3c524d19722e6c915fdc109feef069ea303aaa518000501e1013cf31f8d210c9707001a01e101da01020000040202011815010215120402120715110c011200000004040612150330301301010201010e2a000a01ba010c9f2b91098614da90c7ffaf09b4cdacaea106f3b097ffe50391c4b9ba8b01f0f5efa2ed7e9995dbb339aeace3dd22b5b4bbeb0bbcbc93f909fe91878508f99d999303aa85d7d702fddf88b101ffd09b81019ad081e34caccebd26ddcde514e9a1850af48b9b05c49db302e7edb5018dd2d76ebbdd24e99f22e6c9168bf90a85b7069ea303acbd01d9db72853d9b1f8d210c9f0bc90aaf0983038101e701a5694d372321150f0b07050301130ecf010101b000330101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1481,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 152 0xecb0200050601c10100050601bb0100051d01a9021501015402010302010147050c050ea7020300000ea318000506019b01000506019901000506019301000506018d010005060189020100000e830700050601f70100050601df0100050601d90100051b01d50203020330291e180111080a050dd3020300000dd11600050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block69 (.cons fangEightIntervalAt1327component_01Block68 (.nil)))
      27 154 0xfd90200052001d102010101012e01130561070b06010b0d250b0112050200000fcd1b00050601c70100051d01bd02034c0d020201022d0d0902040c050fbb020300000fa7180005060193020100000f870700051f01f50211060118183004120217011503010e050ef3020300000eeb1a00050601e50100050601dd020100000ed1020b19103104240f02120103010c05021700350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block71 (.cons fangEightIntervalAt1327component_01Block70 (.nil)))
      27 183 0xfd90200053901d102010501180a0409011101130403020119211012050200000fcf021204203217011f09080f060102010e050fcd2e00052101c70100052101bd02011c020a0e0f1604050119151003010810050fbb020300000fa91c0005060195020100000f870700052101f5020406012701080e03070d06024306010210050ef3020300000eeb1c00050601e50100050601dd020100000ed1027825040302010116021203020a0807011005021b00350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1471,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2973 0xca32b8b098614cefa94bfe509afc394fa8b06efd3b1bff7038febdca8d901eff3eacbcf7dd5878991398fb1e19f22a2ead3f90bb6a3c6d309f8df97d708fc93b1c703a89fdd9d02fedbe5ed01fec69eab52000601ba01c5c7c926c8d9f714f087f10af7d3af05c19f9113000601ba01869d77929124f5a322c8bf16930d000818d301adc902000601ba01af1f8d210ca306001a01ba01d90101030007079501cf02000cab2b93098614dcb2a2a59d09b5d183f9d306f490e0e1df0391f0abfdf101f1909ab1f77ea6fbc4e939b4cfb6c722b99687910bbddcd7db09ff9ce3bf0981ffe2af03aab4a1950380d5a0e501ffec93f354000501b6014cf7b9e126e1ebdf14fdd5c90afee3d705c4eae914000501b6018de295779291258dab22c8bf16a1cd0f000701b601afe102000601b601d71f8d210cab06001a01b601ce01000504a401c902000caf2b97098614e38ea997f909b8d7fbb9b706f6afb8b2d30392f2d3e8bd01f1deb2a58b7ecff5e2d539c79ea19b22c4abe0dd0bc1b9a09f0a82bbc9b30984f5fae303abbec3910381d1fea10280bf8ed754000601b70190b2ed26eeb4d31584bcb50b82abeb05c6d0d513000501b7018e90917792912599af22c8bf16a8e90f000701b701b0ed02000501b7013deb1f8d210caf07001a01b701c801000804a501000cbd2ba5098614fad0c1a9bb09c3b09dd8d506fe9aeb8de90396badf9dc701f3f085f8917fdfa1cb8f3a88b296c122ebb7daa70bcebd9e8d0a8de7ae89098f93d09903afa2ba83038586c5b30282e1bcb552000501b7014de7dad7279ab3e9159ca4af0b8ee8b105ccf58f14000601b701b18377929125c3bd22c8bf16c28b0e000701b701b4d702000601b701b11f8d210cbd06001a01b701b5010005078e01b102000cc12ba909861581acc89c9709c6b79598b90780b9c2dedd0397bd87889301f4be9deba50180889be8fb3a9b81819522f6cdb3f30bd299e6d10a918693fd099289e8cd03b0acdbff038683a2ef0283b4b79955000601b70180d3e327a6fcdd15a38b9b0b92b0c505cedafb13000501b7018fdeff77929125cfc122c8bf16c9a70f000701b701b5e302000601b701c51f8d210cc106001a01b701b001000502f201a902000cc72baf0986158bb6d2c8a109cb81c8b88f0783e7c6988b039980c2e88501f5b3c1d8830180c5d395dd3ab6f7a1932387adfaa50bd7e4d3b70a95f4aceb0996bb8d9b03b1fc8ef90387beaf890284b0efaf55000601bb01a689b527b9ea8b15ada5bd0b97dce305d1b3dd13000601bb01a3f977929125e1c722c8bf16d4910e000801bb01b501000601bb01e31f8d210cc706001a01bb01a80100080cab010ea702000cc92bb10986158ee4d681cf09ccc58498810784f6f280c50399c1d6ddab01f5dacdd1cd0180da90a4d33ac09ed6bd238cf8e78b0bd9d2f7d90a97c3dfe50997f699b503b2c19ff70387fcdde70284daace156000601b701b2c5fb27c08ec515b0d8f30b99c0ed05d2a6d313000601b701baf777929125e7c922c8bf16d7df0e000701b701b7fb02000501b7013eed1f8d210cc907001a01b701a6010200000ea102000ccd2bb509861595c0dcf4ab09cfcbfbd7e5078795c9d1b9039ac3fec7f701f6a8e5c4e10181838ac2bf3ad2edc19123988ec0d70bddafc09d0a9ae2c5d9099aecb1e903b3cbc1f30388f9bba30285ada7c55b000601ae01cbbf8727ccd7b915b7bfdf0b9d898105d48cbf13000501ae0190e8f377929125f3cd22c8bf16defb0f000701ae01b98702000601ae01811f8d210ccd06001a01ae01a001000602df01d32bbb098609d496aef7bb078ac3cd8ae7039c87baa7e901f79e89b1bf0181c0c1efa13aeee3e18f23a8ef87890be2faad830a9fd0dec7099f9dd6b703b59af4ed038ab4c7bd0286a9dfdb4b000601b101f0f4d927dfc4e715c1da810ba2b59f05d6e5a113000601b101aded7792912685d322c8bf16e9e50e000701b101bad902000601b1019f1f8d200cd306001a01b10199010100000e9702000cd52bbd098609d5d9ead7ad078bd2f8f3a1039cc8ce9d8f01f7c595ab890181d4fefe973af88b96b923aeb9f3ef0be4e8d1a50aa1a091c109a0d8e2d103b5e085eb038af2f69b0286d39d8d55000501ae014efdb19f27e5e9a115c58db70ba499a905d7d89714000501ae0191c4eb779291268bd522c8bf16edb30f000701ae01bb9f02000601ae01a91f8d200cd506001a01ae01960100050bed010cdb2bc3098609daa49df783078f80fcaccf039e8c89fd8101f8bab997e7018292b6aaf93b9481b6b723bf9abaa10beab3be8b0aa68eaaaf09a58a879f03b7afb8e5038cae82b50287cfd5a34c000601ae01a2e6f127f8d6cf15cfa7d90ba9c5c705dab0f913000601ae0189e5779291269ddb22c8bf16f89d0e000701ae01bcf102000601ae01c722bd200cdb06001a01ae018f01000601ae01e52bcd098609e1f5c8d6bd0794cdd7b6f103a0d1edc7bf01f9fdf4f7d90182f8e7f5c73bc2c6c18923db90da9f0bf3daf3b50aae9ba99109acb1c4a103ba898ddb038ee5ec8b02899f889d4b000501a8014fe195cf28988cf115e0a8e70bb2b9f905deefc714000501a80192fcdb77929126bbe522c8bf178aa30f000701a801bfcf02000501a8013ff922bd200ce507001901a8010e8301010000000cf92be10986079fe78dcbb503a5ddb4dcbb01fd84ecb7bd0184c5cb8ae33c9fd0d6ad2492fd9a9b0c86a9de890abeb5a6d509bb80bea503bfbcb7c70393d5bfb7028cbdee914d000501ab0150ddf38b28d6f9b51682ab830bc4a2dd05e7ece314000501ab0194e2c777929126f7f922c8bf17aeaf0f000701ab01c58b02000601ab01dd22bd1f0cf906001a01ab01eb010100000de502000cff2be7098607a3959184e303a7a0f0bcad01fdfa90a49b01858382b7c53cbbc6f6ab24a3dde0cd0c8bf4caef0ac3a3bfc309bfb1e2f303c18beac1039590cbd1028dbaa6a74f000601ab0183a8dd28e9e6e3168cc5a50bc9cefb05eac5c513000601ab01a7c17792912789ff22c8bf17b9990e000701ab01c6dd02000501ab0140fb22bd1f0cff07001a01ab01e4010005048201e102000d832beb098607a5b3e8d5d703a8a398a6f901fec8a897af0185abfcd5b13cce95e0ff24aef3ba990c8fd193b30ac6c2a5b709c2a7fba703c2968cbd03968da98d028e8da18b49000601af019ca1e928f6afd71693ac910bcd978f05ecabb113000601af01d5bd77929127968322c8bf17c0b50e000701af01c7e902000601af018f22bd1f0d8306001a01af01e001000901af01df02000d852bed098607a6c394be9103a8e4ac9c9f01feefb490f90185c0b9e4a73cd7bd96a924b4bea6ff0c91bfb7d50ac891d8b109c3e387c103c2db9dbb0396cbd7eb028eb6debd0199caaff551a8deaf28fcd4911696dfc70bcefb9905ed9ea762000501a80195ecbb779291279c8522c8bf17c4830f000701a801c8af02000501a801419922bd1f0d8507001a01a801de01020000010700810dc502000d9d2c85098603aef29b9be70282c4c3c3f10187b69797af3dc79696a124f7c0c0c70ca7eaeaed0adbcabbe909d5a899f903c998e9a3039cb888d30292a8bf957cd89cdb510005019e01988983030009019e01adce9f030006019e0180a377acd727e49d22c8bf17efab0e0007019e01cef7020006019e019122bd1e0d9d06001a019e01c4010005019e01c102000da12c890986028392dbb7850187df91b59b3dd9e580f52582d69a930cabc7b3b10adee9a1dd09d89eb2ad03caa38b9f039db4e68f0292fbb9f97cfdf7b7410005019e01a3f5ff030009019e01af9dcb030006019e01ae9f77d0e327f0a122c8bf17f6c70e0008019e0183010006019e01a522bd1d0da106001a019e01c0010200000dbf02000da32c8b09860283b9e7b0cf0187f3cec4913de38cb69f2588a186f90cadb5d7d30ae0b8d4d709d9d9bec703cae89c9d039df394ed0293a4f7ab7d90e4e547d5f49d27a9ecbd13c5fce50a9ec7bb05b085a102e5b6b30198c59d77e2e927f6a322c8bf17fa950daecb06f4f303d0c901f1ab7eb542af22bd1d0da30bbf0aaf0983038101e701a5694d372321150f0b07050301130dbe010201a100430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1471,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xedb0200050601cf0100050601cb0100050601b70100050601b30100050601ab0100050601a70100050601a301000506019b010005060199010005060191020100000e850700050601ed0100050601e70100050601e10100050601df0100050601c50100050601c1020100000dbf02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block73 (.nil))
      28 2428 0x6904022302070708050405010c000000140d02310a0e1203021006031304010c0c011223000a14c3010bc92ab1098620b2a4f4f1d913b7e2f9aacf08eae7949f8106bda0fde3c502f8f7dc8aab01e294d0eccd76bbc8e9d335ecc481bd20a7c2b48b0ae2c0e6d909afeaa2e508bab08cb5038ff8e0f702e8e5aee701effbd3e1019ad081e34ffec6cb24adf1c515e8aac30bb6d39d06c7d4d1038ef3e50184fbf777f9e768b3db22e6c922c8bf14f0df09bef1069ea30394fb0190000601c001ed1f8d230bc906001a01c001ed0101000001070081000bcb2ab3098620b7f1cffbfb13bb90fce3fd08ecaacffef306beb0a9cbff02f9b8efffd101e2bbdce69776d085f8c935f5ebb6e720ad8da0f10ae4af8afb09b1b9d5df08bbeb98cf0390bdf1f502e9a3ddc501f0a59193019aeadef9508cb0b124b495ff15ec8d990bb8d08706c8e5e3038fb8df018592f5788ec568c5e122eccb22c8bf14f4ad09c0c3069ea30395c1019a000501bf0139f71f8d230bcb07001a01bf01e9010005098501e302000bcf2ab7098620c38b8690bf13c1ed83d6d908efb1c7bed706c0cf819cf302fabb97ea9d01e389f4d9ab76f98096b53688baa1bb20b8a2fabd0ae88bd3bf09b4d8bbd308bee1b1830391c893f102eaa0bb8101f0f88bf7019ba099a550a883fd24c0def315f3d2c50bbcc9db06cb88870390c2d30185c0f178b88168e9ed22f8cf22c8bf14fbc909c3e7069ea30396cd0193000601bf018b1f8d230bcf06001a01bf01e2010200000fdf02000bd12ab9098620c8d7e19ae113c59b87908708f0f5839ec906c1dead85ad02fafcabdfc301e3b180d2f5778dbda5ab3691e1d6e520bdede7a30ae9f9f7e109b6a7eecd08c09cbd9d03928da4ef02eadee9df01f1a1c9a9019bbaf6bb50b5ede324c783ad15f7b59b0bbec6c506cc9999039187cd0185d7ef78ccdf68fbf322fed122c8bf14ff9709c5b9069ea30397930199000601bc01951f8d230bd106001a01bc01de010006039301d52abd098620d3f197afa513cbf78e82e308f3fbfadead06c3fd84d6a102fbfed3ca8f01e3ff98c68977b6b7c39736a4b0c1b920c983c0ef0aedd6c0a509b9c6d4c108c392d5d1039397c6eb02ebdbc79b01f1f4c48d019bf0b0e750d1c1af24d3cca115fefac70bc2c09906cebbbd039291c1018685eb78f69b699fff238ad522c8bf1586b309c8dd069ea303989f018f000601d701a91f8d230bd506001a01d701d7010100006c0b01221c1306041b02130511040202101600070cf3010fcd02000bdb2ac3098620e4d7a8ce8b13d68198aeed08f8c6adfe8306c7ab888fcf02fdc28faa8101e4f4bcb2e777f3eeeff936c0a6e1b720d9e487a10af3a1ad8b09beb4edaf08c7c3fa9f0394e6f9e502ed96d3b501f2f0fca3019cc0c8a950fafee124e6b9cf168aa2c90bc8b6d706d1eef30393e0af0186cae579b4b569d691239cdb22c8bf15919d09cdd3069ea30399f10194000501bc013ac71f8d230bdb07001a01bc01cc01000504aa010be72acf09862186a3cb8bd713ea95ad87810981db94bdaf06ce878f82ab0380c986e9e501e6df848ca378eeddc9bd36f893a1b320fba594850afeb786d709c8919f8b08d0a6c3bb039885dfd902f08cebe901f4e9eccf019de0f7ad51cdf9c5258c94ab16a0f2cd0bd4a3d306d8d5df0396fe8b0187d4d97ab0e96ac2b523c0e722c8bf15a6f109d7bf069ea3039d950190000601b801831f8d230be706001a01b801b701000508c0010bf32adb098621a7efedc9a313fea9c1df95098aeffafcdb06d4e395f5870383cffea9c901e8c9cbe5df79e9cca38137afffe1af219ce6a0e90b89cce0a309d1edd0e708d9898cd7039ba4c5cd02f383849d01f6e2dcfb7095cd954a9a9ab925b1ef87149eb5e10accf1bf05abd9816f000501b60188decd6baed923e4f322c8bf15bcc509e1ab069ea303a0b918000601b601bf1f8d220bf306001a01b601a3010100000f9702000bfb2ae30986148be1cfc4cd0990fde9fca306d9a0c596ef0385d4cdfee101e9e5fbcc877abbc0ded937d59db6d721b391d4810b9185f1ab09d8ab9ccf08def5bdbf039db989c502f4fcbf9501f888d2c35a000501b3014acc8cd125cb80ef14ac83b90ad481e705afa4d914000501b30189bac56bf6f123fcfb22c8bf15cafd09e7f3069ea303a2d118000501b3013be71f8d210bfb07001a01b30196010006049f01872aef0986149ff5e49ce1099a92d0bbcf06dffccc89cb0388dbc5bec501ebd0c3a5c37bb6afb89d388d89f6d321d4d2e0e50b9c9bcaf709e287ceab08e7d886db03a0d7efb902f7f2d7c901fa81c2ef50000601b60196f7f525f0dbcb14c0b7fd0adedaa305b4d69d13000501b6018ac4b96ce39524a18722c8bf15e0d109f1df069ea303a5f518000601b601a31f8d210c8706001901b6010f83010100000efb02000c8d2af5098614a9ffeec8eb099edd83dba506e3aacfc2f9038a9f819eb701ecc5e792a17bf3e6e4ff38a98096d121e5b3a7970ba1e6b7dd09e6f5e79908ec89aba903a2a7a2b302f9ade3e301fafdfb855b000601b601bcadc72683c8f914cad29f0ae486c105b7aeff13000601b60189b36d99a724b38d22c8bf15ebbb09f6d5069ea303a7c717000601b601c11f8d210c8d06001a01b601fa010200000ef502000c912af9098614b0dbf5bbc709a1e3fb9b8906e5c9a793ed038ba1a9898301ed93ff85b57c9ce182eb38bbcf81a521f0c980e30ba5c380a109ea94cd8d08eeffc3dd03a3b1c4af02faaac19f01fbd0f5e95a000601b301d5a6d3269091ed14d1b98b0ae7ced505b994eb13000601b301b7af6dbdb324bf9122c8bf15f2d709f9f9069ea303a8d317000601b301d51f8d210c9106001a01b301f401020000000c972aff098614bae5ffe7d109a6aeaebadf06e8f7aacd9b038ce4e4e8f501ee89a2f2937cda98afcd38d7c5a1a32281a9c7950bab8ded8709ef82e5fb08f3b0e8ab03a580f7a902fbe5cdb901fccdadff57000501b3014bfadca526a2ff9b14dbd3ad0aecfaf305bbedcd14000501b3018bfca96df3c524d19722c8bf15fdc109feef069ea303aaa518000501b3013cf31f8d210c9707001a01b301eb01000501b3010c9f2b87098614c89e8dcd8909acbc9dbaa706edb4d9ef83038ee9b4be8d01efa5d2d8bb7dac8ceba538fce2f6cb2297d4faad0bb2c6fe8f09f5c0b1e308f99d999303a795bba102fddf88b101fdf3a3c70199caaff54caccebd26bc918314e9a1850af48b9b05bfb9a502e5b6b3018cd8a177929124e99f22c8bf168bf90daecb06f4f303acbd01d9db72853d9b1f8d210c9f0bbf0aaf0983038101e701a5694d372321150f0b07050301130edf010101b000370101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1471,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 164 0xedb0200052701d1021506010d0b0e0901181401010101182801020202010116050ecf020300000ecb2200050601b70100050601b30100050601ab0100050601a70100050601a301000506019b010005060199010005060191020100000e850700050601ed0100050601e70100050601e30100050601df0100051d01c7021c1c100305101907180729010c050dc5020300000dc1020100000dbf02012000430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block75 (.cons fangEightIntervalAt1327component_01Block74 (.nil)))
      29 131 0xfef020a220c022d01010d0c11090c01020103030112050200000feb1c00050601e30100050601e10100050601d90100052101cf021004141c100e0c08020101390602060210050fcd020300000fb91c00050601a5010005060199020100000f850700050601fb0100050601f50100050601ed020100000ee102010900390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block77 (.cons fangEightIntervalAt1327component_01Block76 (.nil)))
      29 131 0xfef020a08070201460216240407030907080110050200000feb1a00050601e50100050601e10100050601d90100052301cf020b0a0501011206301302011a0a0601070a0f12050fcd020300000fb91e00050601a5010005060199020100000f850700050601fd0100050601f70100050601ed020100000ee102010900390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1459,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2547 0xcc12b9d098614ebb4b0d4ab09bcbadbf7e506f991baf1b9039493c9a7f701f2bef8e4e17f82bfa2bf39de9ce19122d291a0d70bc685e09d0a86bbe5d9099289e8cd03ace9a1f3038683a2ef0281a5c7c552000601b30180d3e326fdf7b915a38b9b0b92b0c505c8ecbf13000501b3018ec8f37695dd25cfc122a4b316c9a70f000701b301b5e302000601b301c51f8d210cc106001a01b301c3010006049c01c72ba3098614f5b3f7f5ad09c180aaefc306fcbbfda78f0395d5b8fac101f3b3a296a77fbfb6bcb939f9f5ecf722e2e0a7e10bcbcae2cb0a8ba4f4ef0996bb8d9b03aeb6fca50387beaf890282a0fde350000601b601a689b52790d18f15ada5bd0b97dce305cbc2b913000601b6018da57695dd25e1c722a4b316d4910e000801b601b501000601b601e32299210cc706001a01b601bb010100000eb902000cc92ba5098614f8debaab8309c2c29ac28d06fdca93b98103969688ebaf01f3da85a6e97fd3de9ab73a8393c69922e8a5aa8f0bcdb78e850a8cf2cfa10997f699b503aefbc58b0387fcdde70282ca8fed5a000601b301b2c5fb2796ef8115b0d8f30b99c0ed05ccb4b713000601b301a48b7695dd25e7c922a4b316d7df0e000701b301b7fb02000501b3013eed2299210cc907001a01b301b8010005128c010ccd2ba9098614ffb3bf96af09c5c5f9e7a106ffe6bfdce5039797a8cd8b01f4a7cbc7ed7ffcadd6b33a95cef8dd22f3afaeeb0bd18fe4f90a908e8485099aecb1e903b084d6d70388f9bba302839cb48151000601b401cbbf8727a3aae515b7bfdf0b9d898105ce98b313000501b4018fd1d77695dd25f3cd22a4b316defb0f000701b401b98702000601b401812299210ccd06001a01b401b301000601b401d32baf09861589b386b7b109ca8bc8deff0783918292bb0398d9989fd501f59bf4f9b30180b9a4f0ad3ab1a884c32383feb5f50bd6d4e7a70a94f7939b099f9dd6b703b1d2b189038ab4c7bd028497ea9f51000601b401f0f4d927b684bb15c1da810ba2b59f05d0eead13000601b40196897695dd2685d322a4b316e9e50e000701b401bad902000601b4019f2299210cd306001a01b401ab01000601b401d52bb10986158cddc8ed8709cbcdb8b1c907849f98a4ad039999e890c301f5c2d889f50180cdccceab3abac5dde52389c3b8a30bd8c192e10a96c4edcd09a0d8e2d103b296f9ef038af2f69b0284c0fca951000501ae014efdb19f27bca2ad15c58db70ba499a905d1e0ab14000601ae01acef7695dd268bd522a4b316edb30e000701ae01bb9f02000601ae01a92299210cd506001a01ae01a901000601ae01db2bb7098609d09387a9a70787c9dada83039adbd7e38d01f6b781bbbb01818ac3e8a53ad69ee9cb239a92bfad0bde86958f0a9badfce309a58a879f03b3e4d4a1038cae82b50285bcb2c74b000601ae01a2e6f127cefc8315cfa7d90ba9c5c705d4b6a513000501ae0190f1a17695dd269ddb22a4b316f89d0f000701ae01bcf102000601ae01c72299200cdb06001a01ae01a10100050693010ce52bc1098609d7dcb5c699078d90c9b3bd039d9ee797b301f7f8f18e850181f08abe9b3b84b3a7f523b5ebcb930be7a3eeb10aa3b2c0dd09acb1c4a103b6bbc09f038ee5ec8b02878a8cf94c000501e0014fe195cf27ee91bd15e0a8e70bb2b9f905d8f09b14000501e00191e39f7695dd26bbe522a4b3178aa30f000701e001bfcf02000501e0013ff92299200ce507001901e0010e950101000004030101180c10140f0304010118181601021200000019051803210c090703051815020105040d032e000b038b010cf92bd5098609e6ef91fffd07989ea6e6b103a2a585ffff01fafcd0b3990183bb97ea873be0dca4c923ed9de2df0bf9dfa0f50ab3bbc8d109bb80bea503bbe9989b0393d5bfb7028aa5c1dd4c000501af0150ddf38b28acbcb11682ab830bc4a2dd05e1e48714000501af0193c79b7695dd26f7f922a4b317aeaf0f000701af01c58b02000601af01dd2299200cf906001a01af01fd0101030007089301f702000cff2bdb0986079bc8e99c8703a3e6f5d2c901fbf0f9e4df0183f88f84813bfcb5b0af23fdece9e90bffa4a3a30ab8a4d7e709bfb1e2f303bdb6f2cd039590cbd1028ba0f7fb49000601d60183a8dd28bf9687168cc5a50bc9cefb05e4ba8113000601d6018bcd7695dd2789ff22a4b317b9990e000701d601c6dd02000501d60140fb22991f0cff07001a01d601f6010200007503240830011b04140a030901020e000000141a05301201020201180f07060e03020101122a000a07df010d832bdf0986079de595bfeb03a4e895b4a501fcbec085e30184a0debffd3c8ef0e2f32488f6eec50c82fcfa970abbc08ccb09c2a7fba703bec0849903968da98d028bf39c8f46000601a8019ca1e928cbd1eb1693ac910bcd978f05e69dfd13000601a801b9997695dd27968322a4b317c0b50e000701a801c7e902000601a8018f22991f0d8306001a01a801f101000601a801852be10986079ef3abd1dd03a5a8e5a59301fce5a396a50184b5869dfb3c988ebc95248ebbf0f30c84e9a5d10abd8de6fd09c3e387c103bf84ccff0396cbd7eb028c9cae990198aa80f151a8deaf28d1efdd1696dfc70bcefb9905e78ffb5e000501a10194cfff7695dd279c8522a4b317c4830f000701a101c8af02000501a101419922991f0d8507001a01a101ef01000601a1019d2bf9098603abb0a3efbb0280b6c8dcbd0186a8e385e33d86f2ebad24d0f88d9b0c9afdaf890ad0b2a3d509d5a899f903c5bbb6c7039cb888d302908a87917bd6839f43000501a101ef93a703000901a101adce9f03000501a10196e1c777acd727e49d22a4b317efab0f000701a101cef702000601a1019122991e0d9d06001a01a101d501010000000da12bfd098603acb1c3d1970281848efdc10186d1b2c1df3d99ae9df124dc8291f70c9ed685fd0ad3cdd8b909d89eb2ad03c6c4c893039db4e68f0290dcaba57bfbb6cb478b88f926faf3f352000901a401af9dcb03000601a4018f9377d0e327f0a122a4b317f6c70e000801a4018301000601a401a522991e0da106001a01a401d1010100000dcf02000da32bff098603acf293c2850281aaf28e830186e5da9fdd3da2cbf79324e1c794a50ca0c2b1b70ad59bb2eb09d9d9bec703c78990f9039df394ed029185bdaf7c8e90a14d000501a20180e49903000901a201b085a103000501a20197a5f977e2e927f6a322a4b317fa950f000701a201d0c902000601a201af22991e0da306001a01a201ce01020000010700810dc502000dad2c8909860282ece1e0cd0187cba0f5d33dd0e0b5bd24fda0a08b0ca9e08ad90add9ff6e509e180fbc903c9dffcf703a0aafec30292d397e17cebd0cf478b88f9279e95d713b1c8a10a93eeff05b48bcf02e2c197019897f778bd872894ad22a4b3188c9b0daecb06edd703d3a701efaf7db142e122991d0dad0bb30aaf0983038101e701a5694d372321150f0b07050301130dc4010201a500370101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1327component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1459,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block79 (.nil))
      28 2277 0xfe302000bdb2ab7098620c2b998e58f13c1bbf5a38908ef9b9e84a706c0bed1e18302fab3dfac8d01e385b99abb76f6d4e9a53687b298cb20b7d1a8ad0ae7f0b88f09b4c0e3e308c7c3fa9f0391c0a1a102ed96d3b501f0f3adc7019cc0c8a950a6b9ed24c0838315f39bb50bbcaceb06d1eef30390bae30185bea179b4b569d691239cdb22a4b315919d09cdd3069ea30399f10194000501ea013ac71f8d230bdb07001a01ea01050fa30130010208781018180c010406010d00050c8c01050201010c0a1b18160116110a0c070102031200080c8c01010700810000000be72ac3098620e3e2b0fdeb13d5bb83e58d08f8a6bbf3e306c793d6ccaf02fdb7bed1a101e4ee8bfdc777f0c39d9936bee4b09720d8efb6c10af2fabceb09be93828f08d0a6c3bb0394dbd68502f08cebe901f2ea9a836eb0a38d49cfaf9524e5b6af148a819d0ac2998305a0e39976000501b90186c7856ac2b523c0e722a4b315a6f109d7bf069ea3039d9518000601b901831f8d220be706001a01b901cd01000601b901f32acf098621858bc996c713e9ba92a7910981b1d9e39f06cde8dbb7db0380bb9df6b501e6d6dee0d378eab1d18d36f696c7e320fa8dc4d50afe84c1c709c7e5a0bb08d9898cd70397f78ae902f383849d01f4e186bf56000601b9019a9ab9258ae9db149eb5e10accf1bf05a68f8d13000501b90187cfe96baed923e4f322a4b315bcc509e1ab069ea303a0b918000601b901bf1f8d220bf306001a01b901b901010000000bfb2ad70986219ba783fcaf13f6e49bfde90987b998adc706d2a1b3ffa30382bdddb9ed01e7f1eba2db79bbd0c985379b8daceb2190a1ce8d0b85b5efaf09ce9c8a8308def5bdbf039a89ae8102f4fcbf9501f685cee75d000501b6014acc8cd125a3e1a314ac83b90ad481e705a9d78514000502ec0188ab816bf6f123fcfb22a4b315cafd09e7f3069ea303a2d118000501b6013be71f8d220bfb07001a01b601ab010100000f9902000c872ae30986148ae3aabfed0990c4b69d8306d8f6b8eacf0385c1bcdf8101e9dabe85e77ab5befcf937d2bfc4b721b1bfdca10b90bff48b09d7eea8af08e7d886db039da4e2e502f7f2d7c901f7fcbba35a000601b60196f7f525c994cf14c0b7fd0adedaa305af82f902f6f5db0189b3e57695dd24a18722a4b315e0d127000701b601a5f501d9db72853ca31f8d210c870e001a01b6019801000501b6018f02000c8d2ae909861494e2f1e0ef09958a8594e106dca0fba0a5038783acb1cb01eacee7b7ad7af2b696f337ee98d09d21c28ee3ab0b9684f6b909dcd7b7c508ec89aba9039ef2bd9702f9ade3e301f8f7f1c154000601b601bcadc725dbeea514cad29f0ae486c105b1d8f313000501b60189f8977695dd24b38d22a4b315ebbb0f000701b601a7c702000601b601c11f8d210c8d06001a01b6018e010200000f8902000c912aed0986149bb7f6cc9b09988de4b9f506debda7c489038884cc93a701eb9cadd8b17b9b85d2ef3880d482e121cd98e8870b99ddcdad09dff2eca908eeffc3dd039ffbcee302faaac19f01f9ca95d55a000601b301d5a6d325e8aa8914d1b98b0ae7ced505b3bcef13000601b301a5e37695dd24bf9122a4b315f2d70e000701b301a8d302000601b301d51f8d210c9106001901b3010f880200050991010c972af3098614a5b7bded9d099cd3b3b1d306e1e7e9f9df0389c6bbe5f101ec90d789f77bd7fcece9389cad8ec721dde7ef910b9fa2cfdb09e4dbfbbf08f3b0e8ab03a1c9a99502fbe5cdb901fac5cbf351000501db014bfadca525fb83df14dbd3ad0aecfaf305b692e914000501db018aea957695dd24d19722a4b315fdc10f000701db01aaa502000501db013cf31f8d210c9707001a01db01ff01010000040114054818430301430c1203100303100000000901190c19560c0505030a24000b01e1019f2afb098614b2e1c7c3f509a2daf1fbfb06e6a0c2c1a7038bc8fba9a901edabe3cbff7ca99be4e138c1a3f3cf21f3fbf8c90ba6d3fdc309eb92e58708f99d999303a3dbccad02fddf88b101fbea949b50000601e101accebd2693fba714e9a1850af48b9b05b9dae113000601e101c5ad7695dd24e99f22a4b3168bf90e000701e101acbd02000601e1019b1f8d210c9f06001a01e101f301010000292b180b0803021423010b0302010e0000001c03011c08010f2b04011815021402020101122a000a05dc010ca32aff098614b9b6ccafa109a5ded1a18f06e8bceee58b038cca9b8b8501edf9a9ed837cd1eba0dd38d3dfa69321ff85fda50baaacd4b709eeae99eb08fc93b1c703a4e4ddf902fedbe5ed01fcbcb8af51000601b601c5c7c926a0b78b14f087f10af7d3af05bbbedd13000501b6018bf2f97695dd24f5a322a4b31693950f000701b601adc902000601b601af1f8d210ca306001a01b601ed010100000ee302000cab2b87098614c6e0d685f909abe68febb706ecf5c7acd3038eccdacebd01ef94b6af8b7da38a98d538f8d68b9b22959a86dd0bb1de829f09f4e583b30981ffe2af03a6f781910380d5a0e501fde180d75a000501b6014cf7b9e126b9aed314fdd5c90afee3d705bf86d514000601b601ce917695dd258dab22a4b316a1cd0e000701b601afe102000601b601d71f8d210cab06001a01b601e201000501b601dd02000caf2b8b098614cdb5daf1a509aee9ef90cb06ef91f3d0b7038fcdfab09901efe1fcd08f7dcbd9d4d1398b91bddf22a0a48bb90bb5b6d99309f880b8970984f5fae303a88092dd0381d1fea101feb3a4eb54000601b60190b2ed26c5eab71584bcb50b82abeb05c0ead113000501b6018cfbdd7695dd2599af22a4b316a8e90f000701b601b0ed02000501b6013deb1f8d210caf07001a01b601dc010200000ec902000cbd2b99098614e4dfabe8ff09b9b6fcd2d106f6f58ecdd5039392a9c69b01f1f1b2c3dd7ed9efe6c339cbe1aecd22c7879bfb0bc2ad89a90a83a0b0f5098f93d09903abe090a7038586c5b30280d3a3b10198aa80f14de7dad726f1bbd5159ca4af0b8ee8b105c788c302e2c197018e9ba77695dd25c3bd22a4b316c28b0daecb06edd703b4d701efaf7db13eb11f8d210cbd0bb30aaf0983038101e701a5694d372321150f0b07050301130ec8010201b900370101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1459,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 158 0xee30200050601df0100050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601ad0100050601ab0100050601a3020100000e970700051e01ff0209030c24290718090802020303130102101300052001f70100052001f3020619041004081011041b15030408010a010112050200000df11b00050601d70100050601d30100050601d1020100000dc502010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,true⟩,⟨1459,2,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block81 (.nil))
      32 208 0x1001000501810110870212070b0d090e01181105010116021701090e0101140510850203000010832100050601fb0100050601f70100051e01ef020401240e180f0205020e1b06010c010c101300052601e50100052601cf021a0b0b020e0a0e0a0f020202010119180b0206020101010118050200000fbb2100050601ad01000506019b01000506019101000506018b020100000f81020100000ef50202340d340f0103031600050101010e050200000eef0201050101010202194612083b030373010a021205021e003f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,true⟩,⟨1459,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xee50200050601df0100050601cb0100050601c50100050601bd0100050601bb0100050601b50100050601ad0100050601ab0100050601a3020100000e970700055301ff020315020301030101010129050b100e1100053701f9020d0c0118062a100402011915030709010401010214050df7020300000df3021501030718071129072805020a050a0110050200000df13800050601d70100050601d30100050601d1020100000dc7020b01040502011804080c30171915030110050dc502031e00430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,2,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block83 (.nil))
      32 202 0x100100057b011087021d03102018080d02230e021303010e0510850203000010831b00050601fb0100050601f70100052201f10215020101011e0a082e01191203050707010501021600062201e50100052201cf021304011a070f1a0d04040318120f07040201010114050200000fbb1d00050601ad01000506019b01000506019101000506018b020100000f81020100000ef502152c0133020101033009030104030101010212050200000eef020b0202010218160a101305140e170f011005023b003f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block78 (.cons fangEightIntervalAt1327component_01Block72 (.cons fangEightIntervalAt1327component_01Block66 (.cons fangEightIntervalAt1327component_01Block60 (.cons fangEightIntervalAt1327component_01Block54 (.cons fangEightIntervalAt1327component_01Block53 (.cons fangEightIntervalAt1327component_01Block52 (.nil))))))))
      31 121 0xfb90200050601af01000506019b020100000f870700051d01fb0217020201104a15100a1d01020c050ef91200052901e70100050601df020100000ed9020f0405012a0619110501310b06020201010212050ed71e00051501d102010123060512211818190a050ecf020300000ec5020118003b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1327component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1327component_01Block85 (.cons fangEightIntervalAt1327component_01Block84 (.cons fangEightIntervalAt1327component_01Block82 (.cons fangEightIntervalAt1327component_01Block80 (.nil)))))
      19 1120 0x109902000bbf2a9b09861ff4d98b80e31392e8d3b3d508da8183809b06b0f89be6c702f3ab81808901dee6cdb39f74daa8c5c1358692b6ef1fea8b87a90ace83d7e3099e80f2a708b388cfb3038a80a68d02e6adc59101ecb3b0bb0199caaff54ee6bae923e8e0c715beed910ba0f68f06c1fef70388fda70182ff8d77929167d9bd22c8bf22a4b314ded909b6d7069ea303929d0194000601d501bb1f8d230bbf06001a01d5019801020000052b03010b230101170213021b010e14000706a801108502000bc92aa509862090bbb4c08513a3bd9fc08308e1cab19d8d06b6bf8ac08102f5ee90b4af01e0a8bd85e975bfef9bb735b4a6f5992085e4938f0ad7a1b18509a685b6a108bab08cb5038cd7928b02e8e5aee701ee818aed019ad081e34fab83cf2487f68115d1c6e70baadbf906c7d4d1038bd3a10183f18b77f9e768b3db22e6c922a4b314f0df09bef1069ea30394fb0194000601bf01ed1f8d230bc906001a01bf018401020000108102000bcb2aa70986209682a399bf13a6e7e1f5d908e38ca0efd706b7cda0d1f302f6aee0a59d01e0cfa096ab75d496f9b535bdc4cebb208ba995bd0ad98ddcbf09a7d390d308bbeb98cf038d9bdaf102e9a3ddc501eeaa9cf7019aeadef94fb8defd248e93f315d5a5c50bacd6db06c8e5e3038c97d3018487f1788ec568c5e122eccb22a4b314f4ad09c0c3069ea30395c10199000501bc0139f71f8d230bcb07001901bc01108001020000000bcf2aab098620a19080ccb313adbce6e18508e6908094eb06b9e9ccf5d702f7b08086f901e19ce6b7af75fce6b5b135d08080ff2096b39a990adce6b3b309aaeec5b708bee1b183038ea4ecbd02eaa0bb8101eefcc18b019ba099a54fd495d9249acfd715dce3810bb0cc9f06cb8887038da0b70184b5bd78b88168e9ed22f8cf22a4b314fbc909c3e7069ea30396cd0197000601c0018b1f8d230bcf06001a01c001f90101000001070081000bd12aad098620a6d6efa5ed13b0e7a996db08e7d1efe7b506baf7e387c902f7f0cff7e701e1c3c9c7f176918e93af35d99ddaa1209bf89cc70aded2deed09acbc9fe908c09cbd9d038ee9b5a302eadee9df01efa5d395019bbaf6bb4fe1f18724a0edc915e0c1df0bb2c78106cc9999038de4e90184cca378ccdf68fbf322fed122a4b314ff9709c5b9069ea3039793019a000601ec01951f8d230bd106001a01ec01f501010000030301020101011402190f0a5f1801300d0c1200000001180e1f030f030302010e0a14061601102c000a01c3010bd52ab1098620b1e4ccd8e113b7bcae828708ead5cf8cc906bd948fabad02f8f1efd9c301e2918fe8f576b9ddcfab35ebd98ce520a782a1a30ae2abb5e109afd7d4cd08c392d5d1038ff2c6ef02ebdbc79b01eff7f7a9019bf0b0e74ffda7e324ada9ad15e7ff9b0bb6bcc506cebbbd038eedcd0184f9ef78f69b699fff238ad522a4b31586b309c8dd069ea303989f01d9db72853aa91f8d230bd50bb30aaf0983038101e701a5694d372321150f0b07050301130fed010101b9001d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1327component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1327,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1327component_01Block86

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1455 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1327component_01_closed
