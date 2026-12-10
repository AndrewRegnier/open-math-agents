import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1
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
  private theorem rankEight1155Head1217component_15Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1856 0xeed2ba709860985b6aac38b06d0e3c9ecf70381e7b8ebd901e7be88c0cf79a0c1b491378ee3c69f2188eef6f90b82faa7d30abb89c4b938000601e201beadec9304000701e201a5f7bf73eacef507000901e201c68ba303000e01e201b3935f80bf2cd5ed1e86ff1392c10c97b511000701e201dee302000801e201ed01001a01e201c701010000020624020a01120c0902011818031314000716010a03030218132609050128190202010101011213000501010605f8010000000ef32bad0986098989f6f99506d3babdd0a9038383a7d38701e89bcafed179d1bfd4cf37a585d58121969cffe70b87b4aacd0abfa6c2a73a000601af01bfe2968d04000601af01bff39be17499b4eb08000901af01cce2fd08958506000a05f30194ef8d5f80bf2ce7f31e86ff139a9f0c9cab12000701af01dfbd02000801af01f301001a01af01bf0101000010b902000ef92bb30986098cddc3af9f06d691b1b3db03849f96bab501e8f98dbcd37a82bdf58d37bba7e3e321a3cb88d50b8beeadc70ac3c3c09540000601d401c196c08704000601d401c0c0c08374c89ae108000901d401d3bad70895adb107000901d40195ab875f80bf2cf9f91e86ff13a1fd08fee512000701d401e09702000701d4010ef902001a01d401b801000505ed01060201050b02190a1318170118180e00050af801052b1005161c370d03030a0b000b0aea018b2bc509860997d8a8d1bd06de968cddf10387f2e2f0bf01eb91d4f6d97b95b8d6c737fe8e908921cbd5a39f0b999cb6b50ad09ab9df36000701c301b3bdf503000701c301a8ace95ad78cb107000901c301e7c1e5089f98b307000a01c301def55f80bf2db08b1e86ff13b9970989cf11001101c3018b01001a01c301a301010000171a0a1001023017010510040c12000709a80110a102000f8d2bc709860998f497b8eb06df88b3a9d70388a6dd92f901ebb0eb8baf7ba5e2e1b13885c494ff21d08fa6990b9adab7b30ad1cee3d93b000601ad01c5efcbf304000601ad01c2c28e9f5ae38f9708000901ad01e9df8308a0a4a507000901ad0196f2f35f80bf2db68d1e86ff13bbe1098ae912000f01ad01200f8d03001a01ad01a00102000001070081108f02000f9d2bd7098606e69ae88887038bc6afa6c901edaa9cb0df7ca8b3b88138c0f4bcaf21f3dfbde90ba6cabfa30adcf1b3a93e000601a901c9d0bbe304000701a9019099cf5bc3a5c707000901a901fbc8f308a983b507000a01a90192e35f80bf2de69d1e86ff13d0b10994b911001101a9019d01001a01a9018e01020000108d02000f9f2bd9098606e78d8ed3ed038bfaa9c98301edc9b2c5b57cb8ddc2eb38c8aac1a521f899c0e30ba888c0a10adea5dda33a000601a301ca8cc9e104000601a301c4a9fb855bcfa8ad08000801a30110fde69108aa8fa708000901a30198a6e15f80bf2dec9f1e86ff13d2fb0995d312000f01a3011f0f9f03001901a301108c02000501a301f502000fb52bef09860390b5eac48101f0a0a6a8e77decacb9f93999fcf7b722a997e1a10bb8b2cb8b0aede5aae12e000601a301cfa1e3cb04000601a301c6c5aad75cd3c78f08000901a30196a7db08b6928d07000a01a30182cb5f80bf2eaeb51e86ff13efa909a2f111001101a301b501001a01a301f4010200000fef02000fbb2bf509860391d1d9abaf01f0fde8e6e97e9daadab739b09f869922b6c5ea8f0bbcecce850af282a8cf340006019a01d0d68dc5040007019a0192cef95cf7cfc1070009019a019cffb508b9b5e3070009019a019abec55f80bf2ec0bb1e86ff13f78709a6bf12000f019a011e0fbb03001a019a01ee01020000000fc32bfd098601f1fac1b9c17eded385df39cdf799f122c8adf5f70bc2e4d1fd0af7d3d0b72b0006019a01d2c6c5bd040006019a01c7f9d4d15da7dad9080008019a0111a5f4ad08bde5ab08000a019a018ebd5f80bf2ed8c31e86ff1481af09aba7110011019a01c301001a019a01e501000602d901c92c83098601f2d883f7c37f8fd1a69d39e499a8d322d5dbfee50bc79ed4f70afbf0cea524000601bf01d3faefb704000701bf01c6f8f35dcbe38b07000d01bf01c1898103000a01bf01cab75f80bf2eeac91e86ff14898d09aef511000f01bf011d0fc903001a01bf01df010100000104052f010e0182171212010d0c0000000f0a1c191008100302023001060a08011027000a02aa010fcd2c8709867fb0a5bbf139f385b2bf22ded084d90bca9ad6f30afed9a2991f0006018f01d4f38bb3040006018f01c8fabbdf5de3e8d708000d018f01c3a0e5030009018f019bf2b35f80bf2ef6cd1e86ff148ea109b1a912000f018f011c0fcd03001a018f01db010005018f010fcf2c89098639fabbb7b522e38a87d30bcbd8d7f10b808dcc9306d9a1b8bd03d5af99b1029de0bdbf01c9949d955defebbd3993a5f319fd919d0fcb8aab08c4acd703db82bb029d81bd019c86b15f80bf2efccf1e86ff1490eb09b2c30681b302dddd01d1eb6df531fb1dfd1b0fcf09ff09c10983038101e701a5694d372321150f0b07050301130fd90101018c002f0101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1785,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block0 (.nil))
      27 2218 0x10102019c1e020404141a10030d000612011a0319060e10290f041a0a0f03010e0f000a04d6010dfb2ab509861f95b1fabec512d9d196a5c308c081febfcd069df0b28cc102ead5ffbfef01d9cd99a6a971fde2caf733e7dbadd91f8b83cecf0aaeabefc509eae2ed8f09ade0aeb103a3cbcf85038fa08fbb01b3e9c6b972b7c45a000a0ac901acc0cb03000e01bb01c0855f80bf29fefb08000701bb01b9f302001101bb01fb01001a01bb01e901000507e201e702000dfd2ab709861f99edbbb9c312dca88a88f508c19deda6fb069ee2d8d8a702eb89f9e2a901d9ecafbaff728e8cd5e133ef91b2cf1f8fbdd1c90aafe9f0c309ec97978909af8bf9b703a487dd83038fd9a8bd01b483a7ef72c7f6bb5e000907dc01aeecad03000d01b5018bd4835f80bf2a84fd1e86ff1284990bbbc512000707dc01d1eb02000601b501220dfd03001a01b501e60102000011d302000e892ac3098612ecb1c0dda108c8c586938f06a490c09f8b02edc1d7b18501dba7b4b78372f08996dd349bd5d0931faa99e3a50ab8ddf6b709f4d192e509b791bbdb03a6f0b0f70392b0bec901b59df0b373aaa4cf39bde4af62000501e001bcf202000e06a7018ccbf75f80bf2aa9891e86ff1291cd0bc5b10685ef02dddd01d3871b000801e0018901001a01e001d20102000017061912060629190513020a0a0101140005140102020101062b0c02037208051701300f000d039201932acd098612f9e483ce9b08ced0b097f506a8cc819a8902efc5badda701dcc3a39eb173c1dbccef34c0e3e8e11fc0bbf2870ac093fbad09fbd6e4c709bdebb2f903a99cf6ed0394cebbd301b69ed7c173fca0b539e6d1d558000501b201c8cde303000d01b2018dafed5f80bf2ac7931e86ff129ebf0bcdcb068a9502dddd01d49d1b000801b2019301001a01b201c301000605f9019f2ad909861389edbaa2c708d5f7c9848906adf9e8e0ed02f1fd98ac8301ddfea89ab574a3d88deb34eda886a51fdb9883e30ac98881a10a8490e0a309c5f0f59d03ac85cae10397a5d1df01b7b9a08574decec93a97d4e958000501e001d6d4af03000e01e001a7e15f80bf2aeb9f1e86ff12adfb0ca0e5068fa902dddd01d5d11a000801e0019f01001a01e001b101010000122009050215572301121e02030d06140005140110010821010b1b130517011d0d0105011011000a0ccf010ea72ae109861394c989b08f08dae784a1c106b1c383908502f3cd81b5eb01defb80ed8d74e580b993358b8099fd1fed808fcb0acf8085990a89e2888b09cb9fa1b503adf682d903998ab5e701b8a0a5dd75a098813ab8aca159000501b501e083b703000d01b5018ef7d95f80bf2b83a71e86ff12b8a30ca0e50692e102dddd01d6c91b000801b501a701001a01b501a501010000118f02000eb72af1098613aa80a7cb9f08e4c5fadcb106b8d5b7eeb502f6ecd3c9bb01e0f4b292bd75e7d18fe335c6b0c1ad2090d0a79b0adaf08d890a9584d7db09d5fbf9e503b1d6f2c9039cd3fdf701b9eeb18d70c5b9cf5e000901b20189f5f903000d01b2019097c95f80bf2bb3b71e86ff12ccf30beb8f12000701b201d8b902000801b201b701001901b201118e02000509e1010ec52aff098613bce0d282fd08ed8982aff306bef5c680ff02f9d8abbad101e2cecda39776d9f7dbc935faaae3e720afe6bbf10ae5a293fb0a9ef2fdb109dfad878f03b4fbd4bb039fe4ad8501bba2db8771b2d28d55000901b20199c2cb03000e01b201a3bb5f80bf2bddc51e86ff12def90bf6cd11000801b2018b01000801b201c501001a01b201fb01000601b201cb2b85098613c4e5adad9308f0dccee5fd06c1ccb9e4b102faf49aa1ff01e3ac8fe199778af5fc873690ccf2c920bd94c4df0ae9dc96f50aa38ffb9f09e3afe8a103b6affeb503a18ff88b01bbefffa971e1b88354000901b201a09aa503000d01b20191dfb55f80bf2befcb1e86ff12e6d70bfbc312000701b201dae502000801b201cb01001a01b201f301000601b201cf2b89098613ca9394f3f708f394acb4d906c3b186fbfd02fbdc8ee6f301e3eabc8ac577abca91db369fb8fcb520c688cad30aecd898f10aa5f8cf9309e686fead03b7a89ab103a282aa8f01bca3c2957280d1a754000901b201a4d4e103000e01b20187b15f80bf2bfbcf1e86ff12ebeb0bfee711000801b201a101000801b201cf01001a01b201ed01000601b201d12b8b098613ccea88d7a908f4b09b9c8706c4a3adc7e302fc908989ad01e489d29f9b77bbf49cc536a6ef81ab20cac2cdcd0aee9699ef0aa7acf98d09e7b2c9b303b7e4a8af03a2bbc39101bcbda3cb72909df954000901b201a6f1ff03000e01b2019baf5f80bf2c81d11e86ff12eeb50c80b911000801b201bf01000801b201d101001a01b201eb01000601b201d52b8f098613d297f09e8d08f6e7f8eae306c687fadfaf02fcf7fdcea101e4c7fec8c777dcc8b29936b5db8b9720d3b6d3c10af1929beb0aaa95cd8109ea89dfbf03b8dcc4ab03a3adf59501bcf0e6b772afb79d54000901b201abacbb03000e01b201c3ab5f80bf2c8dd51e86ff12f3c90c83dd11000701b201dbfb02000801b201d501001a01b201e501010000000ed72b91098613d4eee481bf08f883e7d29106c6faa1ab9502fdabf7f0db01e4e794dd9d77ecf2bd8336bd91908d20d7f0d6bb0af2d09ce90aabc9f6fb09ebb5aac503b998d2a903a3e78e9701bd8ac7ed72bf83ef5b000901b501adc9d903000d01b50192d7a95f80bf2c93d71e86ff12f6930c85af12000701b501dc9902000801b501d701001a01b501e30101000010d702000ee12b9b098613e2a1a6f2b908fe8f91d6f706cbb5e2a69302ffafdb9cfd01e68383c4cb78bec4f39536e29fa8db20ee92e59d0afa86a1df0ab2cfc8dd06d9a1b8bd03bbc5989f029de0bdbf01be8baefb738d83893993a5f319fd919d10b8dbef089585b503db82bb029d81bd0193bb9f5f80bf2cb1e11e86ff1383850c8dc90681b302dddd01ddaf6df531fb1dfd210ee109ff09c10983038101e701a5694d372321150f0b070503011310d6010201b800330101000100
      (by decide) ⟨892, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block1 (.nil))
      25 1834 0x138b02000da329dd09861dd0f7d09b9d11e3e1b090ab088ab7f2fbe505f6cb9085b902d8e7fbd3f701cef1ca98e16cafa6eebf31a191d5911dc78accd709ed83c49d09ace4b79708f2e2c8a9038ef6e7dd02fbcbc2e301abb9f1d96ce69ca53993a5f363000501d301cb8aab03000d01d30184d0dd5f80bf27f6a309000701d301f1db02001101d301a301001901d301138a0102000011131c13101f01011217070c050403011017000801d501f702000dad29e709861de7a195829311f193f381a50890c39d80cb05fb86d180b702daebdf809901d08db9808f6d80f9a4d131c69feddf1dddacdbb909f4b9c99309b3ea88f908f9bcbfc70391a3add302fde9bfed01abfceeff6db8988b39a9cfd562000501d501d195dd03000d01d50185b4d35f80bf2894ad09000601d5010af9f503001101d501ad01001a01d501f6010200000505181304011305541c0713031b040211021218000707d30112df02000db929f309861e82869ae48712819da9d5d10897eab5ecdf0680b4b8c79b02dda3bccef501d1c8bdfc936de2f5e5cd31f2e48ba31df888ed9509fdadcf8709bca484d50981c281eb03948c81c70380c0d5f901ad97b7c36e9ac69f39dd92c163000501bb01df9ca903000e01bb01acc75f80bf28b8b908000701bb0183e102001101bb01b901001a01bb01de0102000012db02000dbb29f509861e86c1dbdf851283f49db983089986a4d48d0681a6df938102ddd7b6f1af01d1e7d490e96df39ff0b731fa9a90991dfcc2f08f09feebd08509bdd8aecf0982edccf10394c88fc50380f9eefb01adb198f96eaaf8cd39e5ddd368000501bc01e1c88b03000d01bc0186c0c55f80bf28bebb09000701bc0185b302001101bc01bb01001a01bc01da01000a02f701c529ff09861e9ceba0c5fb1291a6e0a9fd089f91ced8f30685e2a08dff02dfdb9a9dd101d383c2f8976ec4f2a6c9329fa8a8e71e92e4fef10a86a1d4fb09c4de80b10989c7c48f0396f4d5bb038397ec8501aeb280876efcf4b33a90d5ad5e000501bb01eda2f503000e01bb01a4bb5f80bf28dcc508000701bb018dcd02001101bb01c501001a01bb01c701000504df01b902000dcd2a8709861eaed9a4b1f3129c82afb7c508a48189f6ab0689abbabd9702e1ab83a7b901d4809bcaef6f869ad1f132bd80bcbf1ea4cd8ad90a8c99d8f309caafa899098ef5f0a70398e58db30384fcd08d01af9985df6fbebdeb3ab381f562000501bc01f6d1fd03000d01bc0187f4b35f80bf28f4cd09000701bc01949502001101bc01cd01001a01bc01b8010203000701e6010dd32a8d09861ebc8be7a2ed12a4878ae1db08a7d4d6acb5068c82aea0c902e2c6f28ee701d4ddde88f16fb798f2af32d3a2cba11eb1fb93c70a90d3dbed09cecca6870992f8d1b9039a99b7ad0386a89b9301afe6aa816fefd4f53acce3ab19fd919d0ffdd5a367000e01e801b0ad5f80bf2986d308000701e801998b02001101e801d301001a01e801ad010100000f0a041f12181817010f091305010e0000001e0d121e15010101050d06180f24000b058701010700810000000dd92a9309861ec9beaa93e712ac8be68bf108aba8a2e2bf068ed9a283fb02e3e2e0f69501d5bba0c6f36fe89792ed32e9c4da831ebfa99cb50a958ddee709d2e9a3f50996fbb2cb039bcde1a70387d3e69901b0b3cea370a0ebff3ae6c4e166000501bb0184d8c903000d01bb0188eca75f80bf2998d909000701bb019e8102001101bb01d901001a01bb01a301010000129902000ddf2a9909861ed6f0ed84e112b490c1b68708aefbef98c90691b095e7ad02e4fecfddc301d698e384f5709995b3ab32ffe6e8e51eccd7a5a30a99c7e1e109d786a1e3099afe93dd039d828ba10388ffb19f01b180f2c570d2838964000901e4018bdbef03000d01e40189a8a15f80bf29aadf09000701e401a2f702001101e401df01001901e4011298010200001002061014180e0a2f01061203011415000501f6010e030212172d07010123080614050e0f000b01e401f12aab09861eff88b5d7cf12cc9ed3b4c908b9f6d4bae70699b4f191c302e8d29c93cd01d8b1aabefb71ac9094e533c2cd958b1ef4e1bfed0aa6f5eacf09e3dd9bad09a786b79303a19f898f038d8292b101b2e8dfab71e5c8a75a000901e401a0e5e103000d01e4018adc8f5f80bf29e0f109000701e401b1d902001101e401f101001a01e401f9010100000b2b181815290702010301080b020e000000060805050a0a041e24062d11010801011028000a01bf010df72ab109861f8cbaf8c8c912d4a3aededf08bdcaa0f0f1069c8be4f4f502e9ee8afafb01d98eecfcfd71dd8eb5a333d8efa3ed1f828fc8db0aabafedc909e7fa999b09ab8998a503a2d3b389038eadddb701b3b683cd7296dfb13993a5f319fd919d10a7e987089585b503db82bb029d81bd018b98895f80bf29f2f71e86ff1284990bb6cf0681b302dddd01d1eb6df531fb1dfd220df709ff09c10983038101e701a5694d372321150f0b070503011311ef010101b500290101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block2 (.nil))
      27 2119 0x1014050d1d0718120e04061e12010e0f000b0caf01c7298109861c83c6a481f910e8c3e2b4af0c81c2d8c9fd07d2b689e9a105cdc1a0e6e502c69283a38b01c3d7cee1ed66c096fcb32ecbdbf2dd1bfa9dc4eb09a8df96f908ebfdadab08b58dcc9502f9a9e4b902e784c48701e2b2d5ef5c000901da01d1eef503000901da01f39f9d03000501da01b9b971a4d525e1c71e86ff16d4910e000801da01a701000b01da01c701001a01da01e50101000009040a01110118055b2f01180c0c0410040112180008069101e102000cc9298309861c8881e4fcf710eb9ad697e10c83b7cfecb307d3d1f8d0cf05ceb3c7b2cb02c6c5fdc5c501c3f6e4f6c366d0c1879d2ed391f7d31bfed7c7e509aa9d97f708edb1d7a508b6b9979b02f9e5f2b702e7bddd8901e2d6dea160000901c101d788bb03000901c101f4839303000501c101cdb771b6db25e7c91e86ff16d7df0e000701c1019ee902000b01c101c901001a01c101e00102000001070081000ccd298709861c90f8e6f2f310f0c8bddec50c87a1beb19f07d689d69fab05d09894ca9702c7adf28ab901c4b5919fef66f1959cf12ee1fe81bf1c87cbcdd909ad9999f308f09aab9908b990ada702fade8eb302e8b08f8d01e39eef8567000901bd01e1bbc703000901bd01f5caff029d81bd7df5b371dae725f3cd1e86ff16defb16000701bd019fed02000b01bd01cd01001a01bd01d501000605fb01d3298d09861c9eaba9e3ed10f8cd9988db0c8d80a498c107d9dda2d5b505d2ef88adc902c8c9e0f1e701c592d3ddf167a293bdaf2ef8a090a11c94f9d6c709b1d39ced08f4b7a98708bd938eb902fc92b8ad02e9dbda9301e48b889b7abbd15f00050bf00120f1889904000801c00104f7f6e104000501c001b1ad7290f92685d31e86ff16e9e50e000801bd01b301000901bd01230cd303001a01bd01c50101000014c102000cd5298f09861ca2e6eadeeb10fba48cec8d0c8ef59bbaf707daf991bce305d3e1aef9af02c8fddb94a101c5b1e9f2c767b2bdc8992effd695971c99b3d9c109b3919deb08f5ebd38108bebed9bf02fccec6ab02ea94f39501d9a691f367e6f0a36a000501cd0185b9b503001001cd017ec5ab55e5c3268bd516edb30c000701cd01a1f502000a0ab4010cd502001a01cd01c001020000140503310113051005032a1209041300080ab40114b102000cdb299509861cb099adcfe51183a8e896a307deccddf2ed05d6b8a2dce102ca99c9fbcf01c68facb0c967e3bbe8d72f95f8a3f91ca6e1e2af09b7cba0e508fa88d0ef08c2c1bad102fe82f0a502ebc0be9b01da8d8bdd689887ad5f000501b4019493fb03001101b40181a555e5c3269ddb16f89d0b000701b401a3bb02000b01b401db01001a01b401b00100050ab8010ce5299f09861cc6c2f2b6db1190dbab879d07e4d887f7d305daf3e3d7df02cc9dada7f101c7ab9b97f768b58e9ee92fbb86bcc71cbd83f19109bf81a5db09818ea2d108c99bb1ef0380afb69b02eddebba501dbb8d6e368ea83935b000501b401acd5c503001001b4017fe59b55e5c326bbe5178aa30c000701b501a68502000b01b501e501001901b50114970200050391010cf929b309861cf395fc84c711abc0b0e99107f0eedc819f05e3eae5cddb02d0a4f480b501c9e2f8e6d369d8b38b8d3085a2ede31ce9c88ed509cdedafc7098f99c69508d6cfa0ab038588c28702f29ab5b901de8fecef6a8dfadf5b000501dc01ddd8d903001201dc01ad8755e5c326f7f917aeaf0b000701dc01ab9902000b01dc01f901001a01dc01e7010100001028031f12081018180215020c000000081901960a07160305180a03070c23000a07af010cff29b909861d80c8bef5c111b3c58c93a707f4c2a8b7a905e6c1d9b18d02d1c0e2e7e301cac0bba4d56a89b1abcb309bc4fcc51cf6f697c309d2a7b2c10993b6c48308dad281bd0386bcec8102f3c680bf01def6e6d96abf91e95b000501b501ecb39f03001101b50181e98155e5c32789ff17b9990c000701b501acdf02000a01b5010cff02001a01b501d901000601b5018329bd09861d89bfc0ebbd11b8f2f3da8b07f6fa86868505e8a6a6c8d902d2a8d7acd701cafee7ce816aaa85c19f30aab186b11cffea9db709d5a3b4bd09969f97f708dda997c90387b587fd02f4b8b2c301dfbbb7f56adff6c55a000501b501f69aa303001201b50190fd55e5c327968317c0b50b000701b501ade302000b01b5018301001a01b501cf01000601b5018529bf09861d8dfb81e6bb11bbc9e7bdbd07f895f4edb305e998cd94bf02d2dcd1cf9101cb9dfde2d76abaafcc8930b1e78ba71d84a4a0b109d6e1b5bb0997d3c1f108ded4e2cf0387f195fb02f4f1cbc501dfdde0c36af0a8f33993a5f31ffb8de562001101b50182a4fb55e5c3279c8517c4830ca0e50681b303aea515000901b801210d8503001a01b801cb01010000000d9d29d709861dc3c58daaa311dbdcd4e6950886e4a6c5db05f3f49ca28702d7cc8cecc901ce9487dadf6bfea8ce81318aefc6af1db9dcc3e909e8c9c1a309a8c7b9a908eedfe797038dc2bde302fa9ff7dd58000601d101b5859b03001a01d10194e35f80bf27e49d08000701d101ece502001101d1019d01001a01d101970101000006020c010203131d052b151918030e14000701c001138f02000da129db09861dccbc8fa09f11e18abcacf908899c8494b705f5d8e9b9d302d8b481b1bd01ced2b4848b6c9efce3d53199dbd09b1dc2d0c9dd09ebc5c39f09abb08d9d08f1b6fda3038ebad9df02fb92a9e101abb9f1d96cd5e9f73993a5f319fd919d0fcb8aab089585b503db82bb029d81bd0184bcdf5f80bf27f0a11e86ff1284990af0890681b302dddd01d1eb6df531fb1dfd220da109ff09c10983038101e701a5694d372321150f0b0705030113138e010201b9002f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block3 (.nil))
      25 2027 0x501f3010bfb28b509861ad9f0ffc0c51082ddb2f3c30bb8e7a4adf907a4939791cd05abc9e6a6c103e8a2b6e4d302b6dbdd85ef01bab784d0a961d3d7e0f72cb1d6b7d91ad180d4cf08f0aaf1c508b6b8f38f088295a8b102e7bdd18502d6878dbb01d7d8978363000901f501d787af03000901f501d5ca99029d81bd77c2856bf6f123fcfb1e86ff15cafd16000701f501a2d102000501f5013be71dfd240bfb07001a01f501d30101000077011c11020108101302020110021e0d0b0112000000020102171c157102020317250a030e2a000701f101010700810000000c8728c109861af4d685a2b91092e6e9c7ef0bc4a4effcbd07abbaaffde105b0f7cdeda503ec8ca5a9bf02b993bad4cb01bbf289ccad62b5d4a1f32cde9ad59d1aebdce6ab08f99ef7b908bef2eeeb088a9aead502eaa6a4f902d8dea3c701d9b0c9af6a000909c501f7ec8b03000901ed01daa1dd03000501ed01b9f96ce39524a1871e86ff15e0d10e000701ed01a5f502000601ed01a31dfd240c8706001a01ed01a9010100001002021a04051f0c18170118030b0a01100000000b071b0e041b0354212c130d0c26000b0b9b018d28c709861b8288c893b3109aebc4f2850bca83d5e3df07af8dfcb3eb05b3cec1d0d703ee819ccbf502baafa9bbf901bccfcc8aaf62e6d2c2b12cf4bce3ff1af98aef9908fdd8fab308c38fecd9088e9dcbe702ebdacef302da89eecd01da9ce2c562000901c001889eb903000901c001dccdbf029d81bd78f5f36d99a724b38d1e86ff15ebbb16000701c001a7c702000601c001c11dfd240c8d06001a01c0019501010000168902000c9128cb09861b8affca89af10a099acb8e90bcdedc4a8cb07b1c5da82c705b5b38ee8a302bb979e80ed01bd8df8b3db6387a6d8852d83a8edeb1b81fef58d0980d4fcaf08c5f8c0cd0890f4e1f302ecd2eaef02dafca0d101dae4f3a966000901c001939502000a07ec01de95ab03000501c0019def6dbdb324bf911e86ff15f2d70e000701c001a8d302000601c001d51dfd230c9106001901c001168802000501c001f502000c9728d109861b98b28cfaa910a89e87e2ff0bd3ccaa8fed07b599a6b8d105b88a82cbd502bcb38ce89b01bdebbaf1dd63b8a4f8c32d99cafccd1b8facfdfb09858effa908ca95bebb0894f7c38502ee8794e902dca7ebd701dbd18cbf60000901c001a3c7db03000901c001e0c18d029d81bd79d9e96df3c524d1971e86ff15fdc116000701c001aaa502000501c0013cf31dfd230c9707001a01c001f4010005039801db02000c9f28d909861baaa090e6a110b2f9d6f0c70bdba08799c507ba88e1d68905bbd39cfaed02be82f5f28301bee893c4b563f9cda3eb2db7a390a51ba19589e3098b8783a108cfe6e6a3089aa5ef9d02eff7cce102de8ccfdf01dce1ae8760000801d80121b9b5c304000901d801e3d0e503000501d801a9e16ebbdd24e99f1e86ff168bf90e000701d801acbd02000601d8019b1dfd230c9f06001a01d801da0102000068020e181602111e01130518020a0b0210160008039401cf02000ca328dd09861bb39792dc9d10b8a7beb7ab0bdf89f5deb107bcc0bfa4e505bdb7ea92b902beeaeab6f701bfa6bfede1649aa1b9bf2dc68f9a911baa898fd7098e83859d08d2cfba97089cfd85a902f0efe8dd02deff81e301dda9beeb60000801c0011ff4a38904000901c001e598d1029d81bd7ad1dd6edfe924f5a31e86ff16939516000701c001adc902000601c001af1dfd230ca306001a01c001ce0102000015b702000cab28e509861bc58596c89510c3838dc4f30be6ddd2e88907c1affac29d05c18184c1d102c0bad3c0df01c0a398c0b964dbc9e4e72de3e7ade91bbbf19bbf0993fb899508d8a0e1ff08a2abb1c102f2e0a0d502e0e3e5eb01deb9e0b366000901d4018989a103000901d401e8a8a903000501d401a1d56fa881258dab1e86ff16a1cd0e000701d401af01000604fd013dd71dfd230cab07001a01d401b6010200001904131608180e05050c023b0c12000701ea0115ab02000caf28e909861bcdfc98be9110c8b0f58bd70beac7c1acf507c3e7d890f905c2e5d1d99d02c1a2c885d301c0e1c4e9e564fc9dfabb2df2d3b7d51bc4e5a1b30996f78b9108db89b5f308a582c7cd02f3d8bcd102e1d697ef01df81f19761000901e90193bcad03000901e901e9f095029d81bd7bc9d16fcc8d2599af1e86ff16a8e916000701e901988f02000b01e901af01001a01e901aa0102000010060e0e2107080a240b011803160e0000001a07010206420e04091401180c0803021028000a0384010cbd28f709861bed9cdf9b8310db919fc3b50bf7fa849def07ccaadfe4bb05c985dfebe702c48e9ff6e901c2bbdffabf65eec4c6a12ea6cdda8f1be3fbb68909a1a9928308e4f7dbc908aeb3d4f702f6fd9ec302e4e6c6fd01e0feabf55d000901c001b7ef9703000901c001efabcf03000501c001d5c370cab725c3bd1e86ff16c28b0e000701c0019bdd02000b01c001bd01001901c00115810101000014f702000cc128fb09861bf693e190ff10e0bf878a990bfbe3f2e2db07cee2bdb39705caeaad83b302c4f694bbdd01c2fa8ca3eb668f98dbf52eb5b9e3fb1becefbbfd09a4a593ff08e7e0afbd08b18aeb8302f7f5babf02e5d8f98101e1c6bcd97abbd19b3993a5f320c2a2a30fcb8aab089585b504f0f3bb029d81bd7cfdbf70eec325cfc11e86ff16c9a70ca0e50681b3039ce101d1eb6df531fb1dfd230cc109ff09c10983038101e701a5694d372321150f0b070503011314f6010201c4002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block4 (.nil))
      23 3596 0x1000602a20119a7a4d989950f97c99bebf30aeca281cd8906f3b8c6eb9d180006028a0103cee0d5ef830600060284010295d3cd8fb506000601fe017e9aaed8bb05000501f9013af2da879305001901f4010503e1010a01ef010503e1010501ea0101c2c1968d05000703e10181d7c9018af7d8f77abbd19b5cf5b7dd58b4f2e314000503e10191ed9140eb87af07000503e101d5f2c32ea7f2fd28e99b891efcbd9f1dbca6a11d99f7f51be4decb1b003101aa01380bab03001a03e501a5010cd3024bf5ee8b9bbf0bab27e509860587eddeced102a6bdc2a3df01b0d88e95b95cc6c4afe72a88e4f2e9199eefdebf08b4faca9507fe8be4ff07ccc5eec102d4d9a1d502c497a4eb01ccb5c7b350000503fa0191ed911efcbd9f12cad7f909a1ca9904b6ada902c3abc171a2d56be3eb228cab1e86ff14bacd26000702bb018ce102000602bb01d71dfd1f0bab06001a03fa01d2010300001d02231101051317011817030f0601011016000a1afc010602bb0119abe09a84930f9aa08fcfa50aee96f8efbf06f4d4b5d2cb18000602a30103cfb2a8a595060006029d01029684cbaff30600060297017eb0d0e79d0500050292013afd8c8e85050019028d010503e7010a0288010503e7010502830101c2e3bedb05000606f601929bb8ff018b909ac17abbd19b5d85ea8b58c4bfb54df7b3d7449deff740f6bfc93993a5f330debdd52eb088eb2d00050a9f0181f8d91dc1bfe71d9f8bb31be9d28d19fd919d13003101bf013901001b01bf01199b0101020404020103070501090403401f0120050406010116054c83a0ce8cb90bad27e709860588e0859ab702a6f1bcc69901b0f7a4aa8f5cd6eebad12a909af7df19a3a9e1b908b6b8cb9307ffc08ef907cdf1b9c702d595afd302c4d0bded01ccd9cfe566000501e9019deff71f81f8d912cdfbcf09a39baf04b7919f02c3e4c771b6d36bf6ed2292ad1e86ff14be9b26000701e9018da702000601e901e11dfd1f0bad06001a039301cd01000810830118ff020004000601e70119b992dcf58d0fa2a4eaf9bb0af3f5ded6e106f8a88288d518000601cf0103d1a79fc7cb06000601c901029797c691ad06000601c3017ef3b793c305000501be013b9ca2a2db05001901b90105038f010a01b40105038f010501af0101c3cab8c505003d01aa012a0bb303001a03a201fe010cc1024cabb896dfa70bb327ed0986058bb6f8fde902a88dabadc701b1d4e6e8915d87ecdb8f2aa6bd86c119b0d7eaa708baf2ce8d0883dd8ce707d1f49ad902d6c9d9cd02c5fc88f301cdc5e8fb7abbd19b44c1f8a91f92ab8712d7e6d109a88ef104b9bd8102c58fd971f2cd6caff322a4b31e86ff14c9857b000701f8018ef902000501f80138ff1dfd1f0bb307001a03ab01bf0104000018c7020009000602890119d3f7e2d7810fb2aea1cde70affb3aaa5a506ffcf9af4e90590e4e0c4cd03d5918e8cb724000601e5010299bdbbd4a106000601df017ff983ec8f05000501da013bdacecc8705001901d5010503a9010a01d0010503a9010501cb0101c598ac9905000603a9019483a5e5018cece8db09000503a90199afa903003901b3012e0bbf03001a03d501c6010202070c0410070c062c03010501010110054cfbe7a885830bbf27f9098602aac588fca301b38febe4955de9e99c8b2ad381a48519cbb3fc8308c3e6d481088c9788c307d9f9dcfd02d9b2adc102c8d39eff01cf9e9ba759000503c6018a898d1fb38fe312ebbcd509b1f5f504be94c502c7e5fd72eac16da1ff22c8bf1e86ff14ded926000702a201929d02000602a201bb1dfd1e0bbf06001a03c601a301000506d3010602a70119eaa1a7bdf70fbfe0e4bee10b88fbfed1b30785dac4f9cf0595a0a1bfcb03d8a9aa9b91240006028301029bb2b2f6d706000601fd010180e8aeb5f906000501f7013c8ec8eec105001901f2010509c9010a01ed010509c9010501e80101c6c3f79f05000709c901848cf3018de7b00700050ed4015eebab8f5a9ef0b108000509c901c6978b4296d2b507000509c901d6d9d12fa2baef07000510de01ceb9851e8aa5bb1de79c971caea3a919fd919d13003101a401390bc903001a03930199010005039301bee3f6b9e50bc92883098602acc8eca8c501b4abdacbc35ebbbbd29d2af88fbcd319e1d68ae508cb9cd8f708939cdaa507e0d3d49b02dbdef3b702caf19c8901d0d2c5a144000501ef01c6978b1fceb98512fbef8309f7dedd0f000601ef01839b73ceb76e818922e6c91e86ff14f0df11000701ef0194fb02000601ef01ed1dfd1e0bc906001a038d018c0103000016010614060c330201181807050802031016000709c0011891020004000601d90119eedce8b8f50fc2b7d8a2930b8af0f5f3e90786f6b3e0fd059692c88bb103d8fafcd1a302acfce6caff029be3b1979530000601a9010180fed0c4db06000501a3013c98faf5b3050065019e012701001b019e011890010c8d024dcc96b9aadf0bcb2885098601b4caf0e0995ecbe5dd872affc5c1c919e6908ddf08ccdad9f50894d1849f07e1ff9fa102dc9b81b502cbaab58b01d0f6cdd345000501d401d299f11fd3f4bf12ff92d909f9bac70f000501d401cabca173e2b56e948b22eccb1e86ff14f4ad12000701d40195c102000501d40139f71dfd1d0bcb07001901d4010c88010400000007000601d90119f7d3eaaef10fc7e5bfe8f70b8edae4b8d50789ae91afd90597f795a2fd03da9ea1bdc702ade4db8ff3029cc5add89130000601a9010181ab94e29f06000501a3013caddf8397050065019e01270bcf03001a03b001ff010c87024de6fbbf8cd30bcf2889098601b5899d89c55eecb9f2db2b8eb1cbb519ef8493d308cfd6dbf10897b9d89307e4d6b5ad02dd939db102cc9ce78f01d1bedeb744000503c501ea9fbd1fdeebb31385da8509fcf29b0f0006029201aead748ab16eba8f22f8cf1e86ff14fbc911000702920196cd0200060292018b1dfd1d0bcf06001a03c501ff0103000001070081000a000602a80119fc8faba9ef0fcabcb3cca90b90cfdbdb8b078aca8097870598e9bbeee303daeff3f3d902ae98d5b2ad029cf6abf8cf30000601f8010181c1b6f18106000501f2013cb8918a8905001901ed010503da010a01e8010503da010501e30101c7cd99d705000603da0195eb92cb018ec9b6f509000503da01acf4c75adda2f94df7b3d745f6a2a342c4b39d3993a5f331f986992fc392a71f003501b301340bd103001a03c601f70104020301010b1e07050405011a06010803010101010216054df4ae81fdcd0bd1288b098601b5a8b39e9b5efce3fdc52b95e7d0ab19f3be96cd08d194dcef0898ee828d07e68280b302ddcfabaf02ccd6809101d1e2e6e97abbd19b45f6a2a31fe4a6ed1388fddb09fece856d0005029301cbe7b3749eaf6ecd9122fed11e86ff14ff971200070293019793020006029301951dfd1d0bd106001a03bc01fb01030000091603162d050f03061812070c12000903be0117e702000400060290011a8586ad9feb0fcfea9b938d0b94b9ca9ff7078d81dde5e3059ace8986af03dc9398dffd02af80c9f7a1029dd8a8b9cb01b5e6dfc7c70181edfb8ec53c000501d4013cccf597ed05001901cf010503bb010a01ca010503bb010501c50101c891eaf305000703bb019ed5b7018efaba8908000503bb01cdd9a35afcbc9d07003901a9012f0bd503001a03f301e6010d0301060e23050404030f01030607030c0212054e8f9387dfc10bd5288f09865f9db893992ba4d3da9719fcb29cc108d490deeb089bd6d68107e8d996bf02dec7c7ab02cdc8b29501d2aaf7cd7abbd19b468ea7ef1fef9de1138fc5870a8285d9059983b902ccd9bf74c6ab6ef395238ad51e86ff1586b37a000702ca01989f02000602ca01a91dfd1c0bd506001a03d801f3010400001a081a13041915080d17060102170e14000a06e5010702b70192b8f090e50fd7eef6bda30b9a98b087990790d5aa9bed059da4fce9e103de889082b302b09cb8decf029eeba39b8501b6c4a285c90182b0e1baeb5fceb6b3d73cec8bacc32bbaf5e8f94a001401ec0106d9a1b8bd05000a01e701029de0bdbf05000501e20101c8f8e4dd01abb9f1d90196ebf9d9018fc3fee77abbd19b5ffef0ad5baba2934df7b3d746b2b0a142fdcc9f3993a5f332a3fdf32febffcd28e99b891fffd08f1eb98bb11e95cbc51cdab2fb19fd919d18bf909f1399b08912a2a0b70fcb8aab0ddba263002e018e013d0bdb03001a02e001cd010be7024eb7aad0b2af0bdb289509861a89e0a5af08d8cae1e5089ff3d3ef07ecdbf7d102dffbf1a502cef3fd9b01d39790e35ffef0ad3993a5f31fffd08f40000901d201c98bb903000501d20182a569d691239cdb1e86ff15919d0e000701d20199f102000501d2013ac71dfd1a0bdb07001901d2010be601030000179f02000be728a109861aad9df5f2d90fe7f8ad91cf0ba5d5fbd5dd0797fcc3888105a2d2e4b0c503e1f1fec79f02b2d496adab02a19198ddf901b7ffa781cd0183b6ae93b760b0b2f4d32be7ba86bd1aa4bcb78b08e1bee7d908a8adcfcb07f4e1b9f502e2e4c59902d1cb93a701d4efc38f79000901cc01a0b4eb03000901cc01cde2fd029d81bd75fa996ac2b523c0e71e86ff15a6f116000701cc019d9502000601cc01831dfd260be706001901cc01179e0102000016f102000bf328ad09861ac882fbd4cd0ff881e3e5fb0bb193c7a4a1079fa3dbf49505a880cbf7a903e5dbed8c8b02b58bf3fc8702a3b78ea0ed01b9baabfdd16192afb5cf2c93fea4811abf98c8e708eab2edcd08b0e7cba707fce6fc9902e5cd998d02d4a2a9b301d6c7f5bb7abbd19b3993a5f320c199c70fcb8aab089585b504d2bac1029d81bd76f28d6baed923e4f31e86ff15bcc50ca0e50681b303a0b901d1eb6df53bbf1dfd250bf309ff09c10983038101e701a5694d372321150f0b070503011316f0010201d0002b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block5 (.nil))
      18 2395 0x2070f0313053016011b0b090c00061698010906010316052d18062a0309020b0e00080efb01040103140219017219051c140308010a02011213000a15ec010602d90118c9c384f2bf0edfa89cc4d90ac48ab8fa9b12000c02c70103c1ae92fe8906000602c101028dcef1e59f06000602bb017ac6e2a2b105000502b6013998bef6b905001402b10107b0b2c6c3050005049e010a02a70105049e010502a20101bcf0c1a7050006049e018de4d9db0186f4f7e57abbd19b5a9d969755eda9a9150005049e0195b2b33efaeb8d070005049e01a1c8c92cfca7f7070005049e0189dcdd1ccf8de31caddedf1afde4e10f0009049e0185eaeb1195eed50fcb8aab0cf1f0f10ca1f3cf130005049e01b9f4f508ffa1cb070005049e0181f8f903002901ba014201001b01ba011b8b01040411020907031802031a1004010101100549dcc98ed7bd0b8127bb098606d9efaff0d704f58db496f3029dfabad09d01abc9bce3ab59efd0ccb528ecf68bbb18c1ada0bd0895e4b5bf07e0c0f3fd02caeafbff02bae697c101c6c0979961000504c60195b2b31e89dcdd1285eaeb08ffa1cb04a5fafb02b9fdc36dfeff68d4c1218e811e86ff13eee726000704c60181a3020006039a01851dfd1f0b8106001a04c601c501030000060a1a28080521071d0a0209011200070aca01010700810400050ac401bb02000b8f27c9098618e8e3cbcfb10ef288c6fcb70ad1bcfbeb951b000c02ea0103c5e9d3f98706000602e4010290a5e5c8d106000602de017be2d189df05000502d90139e19da6d705001902d401050ac4010a02cf01050ac4010502ca0101bee0ddc90500050ac401018f9983d50188a0c2eb7abbd19b5b8ff6d956dac1e74df7b3d742e9c5fd3fcaf4c33993a5f32fddd6c72db5c0f928e99b891eaffcf31cf3c0cd1cd1e7911ba08daf19fd919d18bf909f129ce4c511abd9fb0fcb8aab0d82a39f0cb1c0a10b9187b109c5f7db098ad9e5089585b50689cc9705e3f3a9059983b904abb6b50490c08b03db82bb02cda0d302bd8ced029d81bd0192000601ca0164a8ad5f80bf5a94fd55e5c30c000601be011cccc11488891284991194a70eaaab0cf0db0ca0e5098fa718000f01ac01520b8f03001a02ff01b9014abaaae2ee930b27c9098606e2b2b7c49904fbadc2a9bd02a0e692c1b301ada3d7f4855ae1f7989b29a0f0adf518e0c3b59308a096bcb107eaaf99d307b9e3d3ed02ce8fddf102bdf6c6cf01c8bcd1f77abbd19b42e9c5fd1eaffcf3129ce4c5098ad9e504abb6b502bd8ced6f8af169d9cf21b88f1e86ff1488897d000701d301858d02000601d301cb1dfd200b8f06001a0383019d01000510a4010601d80118f1dacdc5ad0ef7b6aec39b0ad5a6eab08112000c01c60103c78cf8e5ab06000601c001029187e289cd06000601ba017c8f95a7a305000501b50139f681b4bb05006501b001270b9303001a038101a3010005038101d58fe8d0870b9327cd098606e4ea9592f504fd928fc18902a1ce8786a701ade2849db15b82cbadef29afdcb7e118e9b7bb8708a392bead07ed97edc707bcbae9f902cf87f9ed02bee8f8d301c984e2db50000501d10181cbc91ebaf3e712a3abf1098dfc9104acfea102bdfef96fb2ed69ffd321c4931e86ff148fa526000801d1019901000601d101df1dfd200b9306001a03810191010300001a99020009000601d30118f6968ec0ab0efa8da2a6cd0ad79be1d2b712000c01c10103c7decb9bbd06000601bb010291b8e0aa8b06000601b5017ca5b7b68505006a01b001260b9503001a03b00198010d9d024ae2c2abc1810b9527cf098606e68683faa304fe84b68cef02a28281a8e101ae819ab2875b92f5b8d929b792bcd718edf1be8108a4d0bfab07eecc97c107bde6b4ff02cfc487eb02bfa291d501c9a8eb8d5600050280018dceaf1ec0afa112a6cfc7098fcda704ade29702beb7ff6fc6eb6a92d521ca951e86ff1492f326000702800186df020006028001e91dfd200b9506001a03b0018c0104000001022f1a54150c031e120d0506010e000016000603ae0183020003000601ec0118ff8d90b6a70effbb89edb10adb85d097a312000c01da0103c981f087e106000601d40102929adceb8706000601ce017cd1fbd3c905000501c9013a9597c99105001901c40106d9a1b8bd05000a01bf01029de0bdbf05000501ba0101c08ca8cf01abb9f1d90a003d01b0012b01001b01b0011a82010d83024afda7b1a2f50b9927d3098606e8bde1c8ff04ffe983a4bb02a2e9f5edd501aebfc6dbb35bb3c9cead29c5fec6c318f6e5c3f508a7ccc1a707f1b4ebb507c0bdcb8b02d0bca3e702c094c3d901c9f0fbf1570005028001a5d3fb1ecba69512ad96f30992efd304afaa8302bfaa8b6feee76ab8d921d6991e86ff149a8f26000702800187eb02000502800137fd1dfd200b990700190280010d81010400001402192f0713051002260106010414000603db011a0604290c0c070529011b170c0d000903c90119e3020004000601d801198cbfd3a7a10f87bfe597c70ae0e4b5fec506ec91adff8918000601c00103caf6e7aa9706000601ba010293add7ccc106000601b4017d94e1ffef05000501af013ab4addde705006501aa01270b9f03001a03c601e2010cf9024ba5bef9f5e30b9f27d909860582bff787ed02a485e4d58301af9d8999b55be4c7eeeb29dca0d5a5198493cce308ac86c4a107f5d1e9a307c4c0ac9d02d1f0cde102c1c08edf01cadd9587500005029c01c9dcad1edbd8c312b781f50997e39504b1d5e502c0d59d70aae16af1df21e89f1e86ff14a4f9260007029c0189bd020006029c019b1dfd1f0b9f06001a03c601f1010400000601032b04010216541210022b050e0403010201140000000606010118020e0a01901b0e0403140302102f00071601130302170111170808420c0802010e0f000a0384010601d801199eadd793990f929bb4a58f0ae8b893889d06f180e99cc118000601c00103cdbdb182df06000601ba010294f1d0ceb906000601b4017dedeabaf705000501af013addf5f9af05006501aa012701001b01aa0119b9010ce5024bdb8985b9cb0ba727e1098605868991b78502a5d5cddeeb01b099e1ec8d5ca5f09a9329f9f8e8fd1995fbd8cb08b1fec89907fba3918b07c9eed8b502d3e185d902c3a4f2e701cbedb6cf7abbd19b43f9e7c51ef1c6ab12c490cd099ea7ed04b4e5bd02c2b9b570fad96bbde72280a71e86ff14b3b10ca0e50681b3038bd501d1eb6df538c31dfd1f0ba709ff09c10983038101e701a5694d372321150f0b07050301130cdc010301ae001b0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block6 (.nil))
      21 2407 0x503ea010602a4011780cd99d499060006029e0109edfcc1ed9d06000c02980103a4d495f9df060007029201fcb2c0afb9050006028c0172dce389f705000502870135c4f2c0af05001402820106f48995b50500050aec010a01f801050aec010501f30101b0e89df10500060dfa0184ddb9dd7ea5f0e37abbd19b54bbbc8150afb0bf4df7b3d73df8b4c53af889fb3993a5f32c9f939f2a8cd0a128e99b8930003501c001350aa703001a03ac01c7010604030710091710090415030405010210054581e7ccfccb0aa726e109860de6e1c2cc8f06a389b5c5c104ccf5ebc485028bd8bcc1eb01a0ced7c18d5490eae593269ef6adfd16f8fa9bcb07d2fe899907a18e948b02b5da86d902a6d8b1e701b9e99dcf7abbd19b3df8b4c51c93e9ab10f2a5cd08b5dced0482eabd02a5f6b566fbd961fce71effa71e86ff12ccb108b9ff0681b302e8d5019a000601ec01c31cc3200aa706001a039d01a3010300000906050102161917120919200609010115000606ea0101070081040005039a010601d301178588dacf9706000601cd0109eff1b98fd306000c01c70103a5a5e8aff106000701c101fce3becff705000601bb0172f38598d905000501b60135cfa4c7a105006001b1012601001b01b10120b30110a102458f9a8fedc50aa926e309860de9b8b6afc106a4a5a4acef04cde8928feb028c8cb6e4a501a0ededd5e354a194effd26a6acb2f316fdb49ec507d4bc8a9707a2c2be8502b69694d702a791cae901ba8da68158000502880184b7ab1c99a4e510f5c9a308b7ae830483ceb302a6afbb678fd7628fe91f85a91e86ff12cfff08bbd10681b302e99b01d1eb68cb33cd1cc3200aa93b0019028801109901030000021701150201186f04020216031302100105010201021600001f000510c0010501180202181818081013070a0507011211000c03c5010601d3011792bb9dc09106000601cd0109f5d09ef6f506000c01c70103a79adfd2a706000701c101fdf6b9b1b105000601bb0173b5ebc4ff05000501b60135eebadbf705006001b1012601001b01b1011ff90110850245b7b1d8c0b30aaf26e909860df1bd91d9d706a7f8f0e2f904d0bf85f39d028da8a5cbd301a1cbb093e554d29390bb26bccec1d5178ae2a7b307d8f68d9107a6dfbbf302b7cabed102a8bd95ef01baf9bf977abbd19b3ea8bfdd1ca9d79310ffb4a508bca1c50485fa9502a7dacd67cbd162c8ef1f97af1e86ff12dae90ca0e5069ea302eaed01d9db6df533eb1cc3200aaf0198001902a3010ffc010300001e04180b0b1c170114100e0209010a01100000000f0c051b01061215031810081803080e2a00080da50102060202131a032b19020a1c08050e0f000c0d8f010601e20117deaeedeaef06000601dc010a96948ac08b06000c01d60103b286d8ead906000601d0010284b79bd9cf06000601ca0176b0afc08105000501c501379f8dd18905001401c00107909cbdb3050005038e010a01b60105038e014201b101290ad103001a03a201d5010eed02479b8cc9c0cd0ad1278b09860e9f82c1f3a906bcd2ccc08704dfd695fbe302949bc495ad01a5dda8f39b56e7dec8c527bae595ab17d6bcd9cd07f2949def07bed9858d02bfc8acaf02b089bf9101bfdecde97abbd19b3ff4efa31d86c9ed11b792db08d885bb04939ceb02afa4b36a9faf658c911ffdd11e86ff1398970182000701f101f49302000601f101951dfd200ad106001a03a201ea0100050cfa010601f60117ebe1b0dbe906000601f0010a9bf2f0a7ad06000c01ea0103b3fbd08d8f06000601e4010285ca96bb8906000601de0176f395eca705000501d90137bea3e5df05001401d40107949f9ec506d9a1b8bd0a000a01ca01029de0bdbf05000501c50101b79fecc101abb9f1d90189c7dbed0182f296d314003d01b1012d01001b01b1011da7010ed50247c3a49293bb0ad7279109860ea7879d9dbf06c0a698f69104e2ad89df950295b7b2fcdb01a6baebb19d5798dce98327d187a48d17e3eae2bb07f6cea0e907c2f682fb02c0fcd6a902b1b58a9701c0cae6ff58000501e90198f7d51d96fc9b11c0fddd08dcf8fd0495c8cd02b0cfc56adba965c597208fd71e86ff13a38126000701e901f5e502000601e901b31dfd200ad706001a039a01d30103000006041805161064110d32030b07020e14000906c5011cfb020004000601d30117f993f3cce306000601cd010aa1d1d68ecf06000c01c70103b5f0c7afc506000601c1010286dd919cc306000601bb0177b5fc98cd05000501b60137ddb9fab505006001b101260add03001a02ff01fa010ec50247ebbbdae6a90add279709860eaf8bf8c7d506c3f9e5ac9b04e583fdc2c70296d3a1e48901a798adef9f57c9db89c127e7a9b2ef17f198eba907fb88a3e307c79380e902c2b180a302b2e0d59d01c1b7809557000501ce01bd80871da7aec911cae8df08e1ecbf0497f4af02b1fad76b97a365fe9d20a1dd1e86ff13adeb26000701ce01f7b702000601ce01d11dfd200add06001a02ff01bd010400000006000601d301188b81f7b8db06000601cd010aa9a5b398a706000c01c70103b8b791888d06000601c1010288a18a9ebb06000601bb01788f84d3d505000501b60138878295fd05006001b1012601001b01b1011cc1010ea70248a185e6aa910ae5279f09860eb9e7c7d59d06c8e9a0c9d304e8cd97f1df0298a38aedf101a89586c1f7588b83b4e9288581c6c7188380f791088180a7db07cce4a8d102c4a1b89b02b4c5b9a501c2c7a1dd7abbd19b40ed8b9f1dbd9cb111d7f7b708e8b197049b848702b3deef6be79b66caa520b9e51e86ff13bca301830007029401f9cf02000502940135f91dfd200ae50700190294010ea00103000040082e0218040f05161a020a010106051000000014060718032f18061318030c09010e290007180111030e1003012221041819020c0801021011000c0382010601d30118b399c08bc90ed1f5d9d3df0abac1e4ce8d12000c01c10103be95f6efaf06000601bb01028bd9fac2e906000601b50179d7b7d8c705000501b00138e4c4d3ff05006001ab012601001b01ab011bc9010df1024999ccc0a2db0af727b1098606d3e485ebf104f0d1f39bf5029bf6d7a3fb01aaadcdfbfd599dfe96a328c7e7f2ed18ab8b91db088eaeb0c907d9bba29b02c8beb68902b8c89ab701c58bed9f7abbd19b41d9a4b51deeb3bb11f5b8bd08f78bdd04a287ad02b7e0a56d9b8967f5b720eff71e86ff13dce10ca0e50681b302fec501d1eb6df536d31dfd1f0af709ff09c10983038101e701a5694d372321150f0b07050301130de4010301af001f0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,1,true⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block7 (.nil))
      15 2022 0x80607032b051815030e052d08010e0f000a03d1010601ec0116bdd0cb9fb706000601e60109d1a2c4e8f306000c01e001039b8bc1cdd106000701da01f6d3dac89705000601d401708ee3acb905000501cf0134a983d98105001901ca010503d3010a01c5010503d3010501c00101ace5bcdf05000503d3013d01b6012b01001b01b60123910111cb0243b8f1e1dea50a8926c309860dbec9f9f9a10690e7b7b78f04bfc3a8d38b0285cd92bd85019cfb8b8b83529bf3c2dd25afcbe49316b693efa507bcdbfab7078bfd9ee506dffbafdb02aed4b4f7029ffebac901b5cc9fe152c5c8cf3cc48acb1bc1edc510c18ec3089d9ba303f78fd3029f9edb64cff75fdfc91ea5891e86ff12969f08a1b10687b502e0bb01d3bd68cb32ad1cc3210a89019d001a048401c80103000005010102191401030e1d04140429040301160007180108060a1814030f1f031303021701150102011213000c07db0106029d0116c28c8c9ab506000602970109d397bc8ba906000c029101039bdd9483e3060007028b01f784d8e8d505000602850170a585bb9b05000502800134b3b5dff305001901fb010503ed010a01f6010503ed010501f10101ad87e5ad05000603ed0181f4e5e97bcedad77abbd19b52d5fafd4ed4ffc34df7b3d73cd08db139d7f78f20000507db01a6f7a3299a9e9d07000507db01c7a8ff1a9caac119fde1950b003101b601370a8b03001a03c501f90111bd0243c6a4a4cf9f0a8b26c509860dc1a0eddcd3069283a69ebd04c0b5cf9ef10286818cdfbf019d9aa19fd952ac9dcdc725b781e98916bacdf29f07be99fbb5078db1c8df06e1a6fae102af90c2f502a0b7d3cb01b5f0a89352d5fafd3cd08db11bc7a8ff10c4b299089eecb903f7f3c9029fd7e164e3f55ff2cb1eab8b1e86ff1299ed08a3830688cf02e18101d3e768cb32b71cc3210a8b019c001a03c501bc01030000010301023016040e06011b16020c060402011218000903ef0122b3020004000601f50116cfbecf8baf06000601ef0109d8f6a1f2cb06000c01e901039dd28ba69906000701e301f897d3ca8f05000601dd0170e7ebe7c105000501d80134d2cbf4c905001901d3010503ee010a01ce010503ee010501c90101adeedf9705000703ee01c28a8b7c989fb507003d01b6012d0a9103001a049a01b201119b0243eebbeda28d0a9126cb09860dc9a5c986e90695d6f2d4c704c38cc382a302879cfbc6ed019df7e3dddb52dd9bee8525cda3f7eb16c7fbfb8d07c2d3feaf0791cec6cd06e5a9dbf302b0c4ecef02a1e39ed101b6dcc1a9538792873cf495e31bd7dbad10ce9d9b08a3dffb03fa9fab02a182f3659fef60abd11ebd911e86ff12a4d708a7f9068c9d02e2d301d4e568cb32d51cc3210a91019c001a049a019901040000020401030b250229051714050c020803100000001a1c1004041716030303360d0c2600071c0110030103021533130302041003011305120402011415000c0486010602a10116d8b5d181ab060006029b0109dce090b7b706000c029501039ef5b092bd060007028f01f8f9d08b8b0500060289017194b0858505000502840134e7b082ad05001901ff0106d9a1b8bd05000a01fa01029de0bdbf05000501f50101aeb3b0b301abb9f1d90182f5ccf77cc9a2c97abbd19b53a7f6e34fa2fedd4df7b3d73d8c9baf3a9190913993a5f32bd1eefd29c38bc328e99b891be2d2a11ab6aa9f1a97c2cb19fd919d4b003101b6013801001b01b601228502000503b80189a0f384810a9526cf09860dced3b0cdcd06988ed0a3a304c4f19099ef028884f08be1019eb690878752fdf083d925dc9081d716d0f0818107c5d080ab0794b79ac106e880f1ff02b1bd88eb02a2d5d0d501b7a4d28d53a7f6e33d8c9baf1be2d2a110d4e4c708a782a703fbe79702a1f4ff65c7eb60d1d51ec9951e86ff12abf308ab9d068ed102e3df01d5b968cb32e91cc3210a9501960019028201118201030000040203040201130548140413110101060401121900061d01060201010201151c2d17020f1a0a011010000c06a5010601d30116dcf191fca906000601cd0109ded587d9ed06000c01c701039fc782c8cf06000701c101f9aaceabc905000601bb0171aad293e705000501b60134f1e2899f05006001b101260a9703001a039d01ef011183024496d3b5f4fb0a9726d109860dd1aaa4b0ff0699aabf8ad104c5e3b6e5d50288b8eaae9b019ed5a69bdd538e9a8ec325e3c686cd16d5aa83fb07c78e81a90795ebc4bb02b1f996e902a38ee9d701b7c8dabf57000501ec01989e951be88ddb10d8889d08a8d3bd03fccb8d02a2ae8565dbe960e4d71ecf971e86ff12afc108acef0681b302e4a52f000501ec0132f31cc3200a9707001a039d01f7010300000f04010413051816021517120503020608060401141a000a0386010601d30116e5e893f2a506000601cd0109e2bef69ed906000c01c70103a0eaa7b4f306000701c101fa8ccaecc505000601bb0171d796b1ab05000501b6013586c6978305006001b1012601001b01b10121c30110e90244b1b8bbd6ef0a9b26d509860dd6d88bf7e3069be29cd9ad04c7c883fda10289a0def38f019f93d2c58953aeeea49725f2b290b916de9e89ef07ca8a83a50798d498af02b2f1b2e502a4819bdb01b890eba37abbd19b3db0a3e11bf384cf10decfc908abf5e903fe92f902a3a0916683e5618adb1edb9b1e86ff12b6dd08b0930681b302e5b101d1eb68cb33871cc3200a9b09ff09c10983038101e701a5694d372321150f0b070503011310e1010301b500150101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,2,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 279 0x10f70200050601f10100050601ed0100050601e90100050601e70100050601d90100050601cb0100053101c30208020203181104010611576705010e0510c10234150318150102300301080104050102100504000010bb0201000010a5020503010101140104181503670c051404180c01020901160502000010a3021b3001041c0d02011701111406010401100510a1650005170191020108183612080f011b0e07010c05108f02030000108f1800050601f70100050601f10100050601e9020100000fe3020e1f1409110301140717011c0805040410050fe1020300000fdf02080d071301041c1019010101180f16020402030114050200000fdd023304013103181818100401040c050fdb02035100430101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block9 (.nil))
      36 317 0x12f902020518041078120405010b25030b0803100512f71700051d01e30210070401042c2801071804140c0109010101120512df1800052101df0100052101cb02163501180e03010401011f050e100304100512c91600052101bd0201000012b1020a04143012030313051a0d0106010101100512af0203000012a7020b1b16301b0f090c050601010c0512a502020718180e720e1a0f160a020c05040000129b4700054e01fd022003161a1117020403180f0b0b01061100097201f3020412020f21041e0e1701180202090b1100073a01ed020304041f112507181403010d06060e1100052401e90100050601d70100051e01c7021401061911051a110d11012507010301101300052001b50201000011a902040d0201030a0a19171d18180d0403030101120502000011910201000010ff02012900450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block10 (.nil))
      36 315 0x15d3020404021c1101161b01042c0d05070e0515cf1500051f01bb0201000015af0238040b040f0a20181d070a0101010e0515ab020300001585027236180f040513011c020b0403010330000601b50114fb0200056801e90203331602304602131d030b0207020e0514e71400054901e5020a11071332031817010a0b0201010e0514e30213051c130128071504120506090b0e0514e10205000014d9021a0a301e0e01020117011305020a02040601120514d74400052901c90100050601c50201000014b50232300f02020201020810180c010405010101120514b102030000142300063001eb0100051e01dd02411f1804181102011810041105040201100502000013d31900050601cf01000506019b020100001393021a010717191303012d040d0105060e05138f02030000138f02012200450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block11 (.nil))
      36 331 0x19c1021611052b1b191d0904010b010c0519bb02080a06010d040a184817030b05020203100504000019ab0201000019a1021e05011434080926110c010504030e05199d02030000198502040402220d0129040219290105020e0519835d00052301cd01000506019f020100001897021e1c2a130104021a0a0103090c0518910203000018850201000017fd0209020d181c0e021815380a0517fb3300051b01ed0201281719170117070a08020a0a010101100517e91600051701d30217170311050e0705480d020a0c0517cf0203000017a31800050601f70201000016d9020b1d0a151b17012a040e020802010e0516d70203000016af020e01021305170538060519190c0516ad02021c061827110f010612020b0b010e05040000169b0211081602411c0307130a010307020e05020000168d5d00050601f90201000015df02010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1279,2,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block12 (.nil))
      35 2571 0x22bf02000a9126cb098601e1b98fd386f34b93859bd7d147a8fff3bbb343eebbeda28d17e2fffbe99116cfbecf8baf0ea1e6b0d8d706bdf4adb3f904e0cce5c89d0294d1b9e6d301a5fdd5f0e552dd9bee8527c2bf8ed516c7fbfb8d07f3d9b69107c2d3feaf02b0c4ecef6b000601d401b6dcc1a9538792873cf495e31bd7dbad10ce9d9b08a3dffb03fa9fab02a182f3659fef60abd11ebd911e86ff12a4d708a7f9068c9d02e2d301d4e568cb32d51cc3260a9144001a01d401be01020000229102000a9526cf098601e2928f9a88ff4bb0dab3add547c593d1efbf4489a0f3848117ecb19ba59516d8b5d181ab0ea7b790aff306c0bbfbe79d04e2bd85bad10295bed3f7df01a6bf98e1b952fdf083d927d28bfee916d0f0818107f6e8e69507c5d080ab02b1bd88eb70000701ce01a4d28d53a7f6e33d8c9baf1be2d2a110d4e4c708a782a703fbe79702a1f4ff65c7eb60d1d51ec9951e86ff12abf308ab9d068ed102e3df01d5b968cb32e91cc3260a9543001901ce01229002000501ce01fb02000a9726d1098601e2becefdca854bbfc4ff98d747d39dc189c517f189eb839716dcf191fca90eaa9fc09bc12e000701ce01e3b595b3eb0295f5a180a501a6dffa99e3538e9a8ec327d9f2b6f316d5aa83fb07f8b0be9707c78e81a902b1f996e92f000601ce01b7c8dabf04000501ce01989e951be88ddb10d8889d08a8d3bd03fccb8d02a2ae8565dbe960e4d71ecf971e86ff12afc108acef0681b302e4a52f000501ce0132f31cc3250a9707001a01ce01fa0102000021cf02000a9b26d5098601e397cec4cc914bdd9a96eedb47efb19fbdd117fabb8abf9b16e5e893f2a50eaff09ff2dd34000701cb01e5a5b5a69f0296e2bb91b101a7a1bd8ab753aeeea49727e9bfa78716de9e89ef07fbbfee9b07ca8a83a502b2f1b2e52f000601cb01b890eba304000501cb01b0a3e11bf384cf10decfc908caa48b03fe92f902a3a0916683e5618adb1edb9b1e86ff12b6dd08b0930681b302e5b12f000601cb01871cc3250a9b06001901cb0121ce02000606af01a726e1098601e5a2cd99d2b54cb699ddf0e748c3ecbad9f51896cee8f3a71780cd99d4990ec0e2bef8b12a000701cb01eaf694fdbb0299aa89c4d501a8e685dcb35490eae5932898a5f7c316f8fa9bcb0884edfea707d2fe899902b5da86d92f000601cb01b9e99dcf7abbd19b3df8b4c51c93e9ab10f2a5cd14000501cb0182eabd02abc48366fbd963ec811effa71e86ff12ccb108b9ff0681b302e8d51f000601cb01c31cc3250aa706001a01cb01d101000601cb01a926e3098601e5cf8cfd93bb4cc584a9dbe948d1f6a9f3fb189ba7b8d1a9178588dacf970ec3caeee3ff2a000701cb01ebeea4f6d50299e0d6cd9b01a986e794dd54a194effd28a08cafcd16fdb49ec50886b5d6a907d4bc8a9702b69694d72f000701cb018da68103000501cb0184b7ab1c99a4e510f5c9a30b000501cb0183ceb303000501cb018fd763ec811f85a91e86ff12cfff08bbd10681b302e99b01d1eb68cb33cd1cc3250aa923001a01cb01bd01000604e401af26e9098601e6d4cca7d6cd4cf1c48d9cef48fc93f7c28d18a9b1a7ebaf1792bb9dc0910ecc83fea6e92a000701ce01eed6d4e2a3029b84bde6ed01a9e98bbddb54d29390bb28b7bfd7eb178ae2a7b3088b8cdeaf07d8f68d9102b7cabed102aca7ef8101baf9bf977abbd19b3ea8bfdd1ca9d79310ffb4a508caa48b0485fa9502abc48367cbd163ec811f97af1e86ff12dae90ca0e5069ea302eaed01d9db6df533eb1cc3250aaf79001901ce012001000504e5011ddf02000ad1278b098601ecc988c3a8b34eedd896b8914aebbbd9fcf318f993f3a9d117deaeedeaef0efbf2abcc972f000601cb0104fed0e3eedd02a2a4dbf89301ae9683fba556e7dec8c529bc8d919517d6bcd9cd08a5cfb6d107f2949def02bfc8acaf02b089bf9101bfdecde97abbd19b3ff4efa31d86c9ed11b792db08d885bb04939ceb02afa4b36a9faf658c911ffdd11e86ff13989765000701cb01f49302000601cb01951dfd250ad106001a01cb01de01000604e601d72791098601edcec7edebc54f9a97f9f9974b95d9a7cb8519879de2c3d717ebe1b0dbe90f84abbb8f812a000701cb0181b993daab02a3c8c391e501aef8a8a4a35798dce98329d3c0b9b317e3eae2bb08aaa6bed707f6cea0e902c0fcd6a902b1b58a9701c0cae6ff7abbd19b4098f7d51d96fc9b11c0fddd08dcf8fd0495c8cd02b0cfc56adba965c597208fd71e86ff13a38164000701cc01f5e502000601cc01b31dfd250ad706001a01cc01af01000504e7010add2797098601eed48798aed74fc6d7ddba9d4bbff6f599971995a7d1dddd17f993f3cce30f8ce4cad1eb2b000701cf0184a1c3c5f902a4ecaaabb701afdacccda157c9db89c129eaf3e1d117f198eba908aefdc6dd07fb88a3e302c2b180a302b2e0d59d01c1b7809539000601cf01bd80871da7aec911cae8df08e1ecbf0497f4af02b1fad76b97a365fe9d20a1dd1e86ff13adeb26000701cf01f7b702000601cf01d11dfd250add06001901cf011d83010100001ccb02000ae5279f098601f08686a6b2ef5082828ce6a54bf89eb281af19a88a90d5e5188b81f7b8db0f98868a80a335000701cc01888283aae102a6c6decdcf01b0ddd2aec9588b83b4e92a8a8dc1f9188380f79108b59ca6e5088180a7db02c4a1b89b02b4c5b9a501c2c7a1dd39000501cc0140ed8b9f1dbd9cb111d7f7b708e8b197049b848702b3deef6be79b66caa520b9e51e86ff13bca327000701cc01f9cf02000501cc0135f91dfd250ae507001901cc011cca01020000000af727b1098601f396c4a5fca55187c1b7a9b74cf6f79aebe519d2a7dea3f718b399c08bc90fb1b1b8c8e132000701cc0190bb92edcb02aab2949ac501b384bfa9c3599dfe96a32ad0a7bad318ab8b91db08c3a1bef7088eaeb0c902c8beb68902b8c89ab701c58bed9f39000501cc0141d9a4b51deeb3bb11f5b8bd08f78bdd04a287ad02b7e0a56d9b8967f5b720eff71e86ff13dce127000601cc0102fec503000501cc0136d31dfd250af707001a01cc01d101010000000b8127bb098601f4f58397c1c351d1d6b2c0c14dbda8c6ee8319e9e2ecfa8118c9c384f2bf0fbfbba7e2e709c7d9f0bce5059593e2cbcd02acc395c5a301b4a8a6c39559efd0ccb52af7a7d38518c1ada0bd08cb87f7810895e4b5bf02caeafbff02bae697c101c6c097990180da9da54295b2b31e89dcdd1285eaeb08ffa1cb04a5fafb02b9fdc36dfeff68d4c1218e811e86ff13eee70ca0e50681b30381a301d1eb6df537851dfd250b8109ff09c10983038101e701a5694d372321150f0b07050301131b93010100001ac10202060406090d022c1b01180821080e051abf020726071a1206010a280c030601010e051abd020500001aab01ff000506019f020100001a89021e0611071602151b16020f0b0902090310051a830203000019e9020f090202291e0118090a20160c0519e5021402020215020a3c190d0d020b010a01100519e302054a00450101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1279,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 273 0x10f70200050601f10100050601ef0100050601e90100050601e70100050601d90100050601cb0100053301c3020b040207181714050b0d142e06010e0510c10206410d1b06010101230b0501050305060101120504000010bb0201000010a702191239040f02051a2103050304010e0502000010a302070d040c0b0118181814041809100e0510a15d000519019102080301200f1907111818090b04010e05108f02030000108f1a00050601f70100050601f10100050601e9020100000fe302080504270412030103110501013c0401040412050fe1020300000fdf020f0105061203041721090501081118090b03010114050200000fdd023b0811352710280701010a050fdb02035100430101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1279,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block14 (.nil))
      36 316 0x12fb02083711081c2e0209050307010c0512f71300051b01e3020d1e131e06140201012f010903050503100512df1600052301df0100052301cb0220140e081e11040201140418030801040108120512c91800051f01bd0201000012b102090306263204180c0b040e0304010e0512af0203000012a7020a0b031c12060c0c14011a1918010e0512a502071b040414042b10190807020f010e05040000129d4900054c01fd021c130c0d17010c0c150101011816020306101400065201f3020f03300f09132711060d01020c0f00051801ed0205080418120615090005250102050f01100500052601e90100050601d70100052001c70215050c08040d0b2d0101171a020708020501121500051c01b50201000011a90215322c06140401110907020b01020e0502000011910201000010ff02012500450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1279,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block15 (.nil))
      36 348 0x15d302091f061130090f011809020507020e0515cf1500052101bb0201000015af020c0113050b0c01125e20181807020e02100515ab020300001587020c1319060f1b1404120402180a0f0e051585020811081b012a0601181802070743000501c00104000014fb0500057d01eb02030d181814046a0c190108030d03070f100514e71600054301e502021d0b0c17140509101811080c0514e3020905181808100e0e2b0109100c0514e10205000014db021f010427040d170a022c010403070609100514d73e00051901cb0204023014040e0a041417010a0b040e0514c91400051f01c50201000014b5020b20010418230c0118041d0209050e0514b102030000141f00063001eb0100051e01dd02010b200103012f0d0c1a070106070101100502000013d51900050601cf01000506019b020100001393020502183b0901090d05160b0d01020e05138f02030000138f02012200450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1279,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block16 (.nil))
      36 349 0x19c1020a04081d160d0d01041439100c0519bb0201040f0b17191104032b04010207070105010101140504000019ad0201000019a3020e11180502027616260a0204080406031005199d02030000198502131f0d020805143014040f0a0c0519836100052701cd0100050601a10201000018970210020e3004140d1f03011a0705040601100518910203000018870201000017fd021a05010a0c151d110601160e0e080708100517fb3d00051701ed02141604061c30181b080b02010c0517e91200051d01d3020e0c130712040218110601220e0909050101120517cf0203000017a51e00050601f70201000016d902140a1a18180b0d1403010d0605021304100516d70203000016af02131714220204410602010a0516ad02181a14032c04010b01081c0306010c031005040000169b020c0108100418300f091802070b050e05020000168d5f00050601f90201000015e102010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1279,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block17 (.nil))
      35 3278 0xa9126cb098602e5c3e2d6b0ab01d6c2a1cdb6cd47c0e0c4bcef43eebbeda28d16cfbecf8baf15c390c6a0910dc9a5c986e933000701d501c38cc382a302879cfbc6ed019df7e3dddb52dd9bee8525cda3f7eb16c7fbfb8d07c2d3feaf0793feed9102b0c4ecef02a1e39ed101b6dcc1a974c3e0a53cf495e31bd7dbad10ce9d9b08a3dffb03fa9fab02a182f3659fef60abd11ebd911e86ff12a4d708a7f9068c9d02e2d301d4e568cb32d51cc3260a9179001a01d501bf01010000229302000a9526cf098602e6d0f49ffc9701d796f8f9cac147dcfdd398eb4489a0f3848116d8b5d181ab15cbd093f8950dced3b0cd3a000815b401c4f19099ef028884f08be1019eb690878752fdf083d925dc9081d716d0f0818107c5d080ab0796e8b99502b1bd88eb02a2d5d0d501b7a4d28d74c3e0a53d8c9baf1be2d2a110d4e4c708a782a703fbe79702a1f4ff65c7eb60d1d51ec9951e86ff12abf308ab9d068ed102e3df01d5b968cb32e91cc3260a78001a15b401229202000518dc010a9726d1098602e797bd84e28d01d7c1a4cfd4bb47eb8c9ac6e94496d3b5f4fb16dcf191fca915cfeffae4970dd1aaa4b0ff32000701d201c5e3b6e5d50288b8eaae9b019ed5a69bdd538e9a8ec325e3c686cd16d5aa83fb07c78e81a907989d9f9702b1f996e902a38ee9d701b7c8dabf39000501d201989e951be88ddb10d8889d08a8d3bd03fccb8d02a2ae8565dbe960e4d71ecf971e86ff12afc108acef0681b302e4a52f000501d20132f31cc3260a9707001a01d201fb01010000000a9b26d5098602e8a4ceceadf901d895fbfbe8af4887a9a9a2e544b1b8bbd6ef16e5e893f2a515d8afc8bc9b0dd6d88bf7e338000701ce01c7c883fda10289a0def38f019f93d2c58953aeeea49725f2b290b916de9e89ef07ca8a83a5079b86eb9b02b2f1b2e502a4819bdb01b890eba339000501ce01b0a3e11bf384cf10decfc908abf5e903fe92f902a3a0916683e5618adb1edb9b1e86ff12b6dd08b0930681b302e5b12f000601ce01871cc3260a9b06001901ce0121cf0101000020d302000aa726e1098601da948280a48b48dc80d5b6d94581e7ccfccb1780cd99d49915f1eeb1c4a70de6e1c2cc8f35000701d501ccf5ebc485028bd8bcc1eb01a0ced7c18d5490eae593269ef6adfd16f8fa9bcb07d2fe899907a3c3cfa702b5da86d902a6d8b1e701b9e99dcf7abbd19b3df8b4c51c93e9ab10f2a5cd08b5dced0482eabd02a5f6b566fbd961fce71effa71e86ff12ccb108b9ff0681b302e8d56d000601d501c31cc3250aa706001a01d501d201000501d501bf02000aa926e3098602ec92cc8ff7b301dabeadd6ae8548ea8f9ce4d7458f9a8fedc5178588dacf9715f68e98b0a90de9b8b6afc135000701ce01cde8928feb028c8cb6e4a501a0ededd5e354a194effd26a6acb2f316fdb49ec507d4bc8a9707a4f8b5a902b69694d702a791cae901ba8da68139000501ce0184b7ab1c99a4e510f5c9a308b7ae830483ceb302a6afbb678fd7628fe91f85a91e86ff12cfff08bbd10681b302e99b01d1eb68cb33cd1cc3260aa93b001a01ce01be01020000208502000aaf26e9098601dbbdb0d8cbf34994baf2eed145b7b1d8c0b31792bb9dc0911682edccf4af0df1bd91d9d734000701ce01d0bf85f39d028da8a5cbd301a1cbb093e554d29390bb26bccec1d5178ae2a7b307d8f68d9107a996e7af02b7cabed102a8bd95ef01baf9bf977abbd19b3ea8bfdd1ca9d79310ffb4a508bca1c50485fa9502a7dacd67cbd162c8ef1f97af1e86ff12dae90ca0e5069ea302eaed01d9db6df533eb1cc3250aaf79001901ce01208402000501ce01df02000ad1278b098601e18d978ff58d4b84b2affcaf479b8cc9c0cd17deaeedeaef16cb8aa1a0d10e9f82c1f3a92e000701ce01dfd695fbe302949bc495ad01a5dda8f39b56e7dec8c527bae595ab17d6bcd9cd07f2949def07c198add102bfc8acaf02b089bf9101bfdecde97abbd19b3ff4efa31d86c9ed11b792db08d885bb04939ceb02afa4b36a9faf658c911ffdd11e86ff13989764000701ce01f49302000601ce01951dfd250ad106001a01ce01de01000501ce01b102000ad72791098601e28c9a9292fb4baede8686a947c3a49293bb17ebe1b0dbe916d7e9d5e4d70ea7879d9dbf2e000701ce01e2ad89df950295b7b2fcdb01a6baebb19d5798dce98327d187a48d17e3eae2bb07f6cea0e907c5b6dfd702c0fcd6a902b1b58a9701c0cae6ff39000501ce0198f7d51d96fc9b11c0fddd08dcf8fd0495c8cd02b0cfc56adba965c597208fd71e86ff13a38126000701ce01f5e502000601ce01b31dfd250ad706001a01ce01b0010200001d8502000add2797098601e38b9d94b0e94bd989dc90a347ebbbdae6a917f993f3cce316e4c98aa8dd0eaf8bf8c7d534000701ce01e583fdc2c70296d3a1e48901a798adef9f57c9db89c127e7a9b2ef17f198eba907fb88a3e307c9d591dd02c2b180a302b2e0d59d01c1b7809539000501ce01bd80871da7aec911cae8df08e1ecbf0497f4af02b1fad76b97a365fe9d20a1dd1e86ff13adeb26000701ce01f7b702000601ce01d11dfd250add06001901ce011d84010200001ccb02000ae5279f098601e4b4cbecd8d14c91c3f9c89b48a185e6aa91188b81f7b8db16f5c8a5d8e50eb9e7c7d59d35000701ce01e8cd97f1df0298a38aedf101a89586c1f7588b83b4e9288581c6c7188380f791088180a7db07cfa8a9e502c4a1b89b02b4c5b9a501c2c7a1dd7abbd19b40ed8b9f1dbd9cb111d7f7b708e8b197049b848702b3deef6be79b66caa520b9e51e86ff13bca364000701ce01f9cf02000501ce0135f91dfd250ae507001901ce011cca02000501ce01d302000af727b1098601e7b1d4f3b29b4d90c6fbe6894999ccc0a2db18b399c08bc9179be6c3a4f70ed1f5d9d3df2e000701ce01f0d1f39bf5029bf6d7a3fb01aaadcdfbfd599dfe96a328c7e7f2ed18ab8b91db088eaeb0c907dc83bff702c8beb68902b8c89ab701c58bed9f7abbd19b41d9a4b51deeb3bb11f5b8bd08f78bdd04a287ad02b7e0a56d9b8967f5b720eff71e86ff13dce164000601ce0102fec503000501ce0136d31dfd250af707001a01ce01d2010200001b9502000b8127bb098601e985afa1e3fd4dd78fe0cbff49dcc98ed7bd18c9c384f2bf17b185c5c1810edfa89cc4d934000701f701f58db496f3029dfabad09d01abc9bce3ab59efd0ccb528ecf68bbb18c1ada0bd0895e4b5bf07e38bbe8102caeafbff02bae697c101c6c097997abbd19b4295b2b31e89dcdd1285eaeb09b9f4f54d000501f701b9fdc36dfeff68d4c1218e811e86ff13eee712000701f70181a302000601f701851dfd250b8106001901f7011b9402000503cb01c1021402161b190809140b1802020e04020110051abf02141e220b030d090233090a030c051abd02050000000b9327cd098601ec82b8a8bdc74ed692e2e9ed4ad58fe8d08718f1dacdc5ad17d7a3e38d930ef7b6aec39b57000701d401fd928fc18902a1ce8786a701ade2849db15b82cbadef16000601d401e9b7bb8708a392bead07efe6d49302cf87f9ed02bee8f8d301c984e2db1d000501d40181cbc91ebaf3e712a3abf109c9afaf0f000501d401bdfef96fb2ed69ffd321c4931e86ff148fa512000801d4019901000601d401df1dfd250b9306001a01d401ab010100001aa102000b9527cf098601ecace3fec7c14ee4a1aa97eb4ae2c2abc1814792caddebbf18f6968ec0ab17dbc3c9f9950efa8da2a6cd3a000701d401fe84b68cef02a28281a8e101ae819ab2875b92f5b8d916000601d401edf1be8108a4d0bfab07f19bba9502cfc487eb02bfa291d501c9a8eb8d1d000501d4018dceaf1ec0afa112a6cfc709cb8b990f000501d401beb7ff6fc6eb6a92d521ca951e86ff1492f312000701d40186df02000601d401e91dfd260b9506001a01d401a0010200001a8b02000b9927d3098601ed81bbaadbb54f80beb8f3e74afda7b1a2f547ac89c6f3cb18ff8d90b6a717e48397d1990effbb89edb13a000601d40104ffe983a4bb02a2e9f5edd501aebfc6dbb35bb3c9cead17000501d40118f6e5c3f508a7ccc1a707f485869902d0bca3e702c094c3d901c9f0fbf11e000501d401a5d3fb1ecba69512ad96f309cec2ed0f000501d401bfaa8b6feee76ab8d921d6991e86ff149a8f12000701d40187eb02000501d40137fd1dfd260b9907001901d4011a8a0102000019eb02000b9f27d9098601ee80beacf9a34faaea8efde14ba5bef9f5e347d2a7e4bfdd198cbfd3a7a117f0e2cc959f0f87bfe597c7098cb0ff91db0582bff787ed02a485e4d58301af9d8999b55be4c7eeeb31b2f9e0f9198493cce308ac86c4a107f8a3b89f02d1f0cde102c1c08edf01cadd95877abbd19b43c9dcad1edbd8c312b781f509d3d6ab04f8e58702c0d59d70aae16af1df21e89f1e86ff14a4f90ca0e50681b30389bd01d1eb6df5389b1dfd260b9f09ff09c10983038101e701a5694d372321150f0b070503011319ea010201d800450101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1873,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2352 0xd0c061309120213030101180f09061310000902ff01f102000ed12b89098613c8f3f4b9fb08f2cbfae09506c2fbfc93a902fbc3fea08701e3dbfef9d177a3ffb9cf369bffe08120c3ffece70aebfff9cd0aa5a4efa709e7b2c9b303b78ca58d03a2bbc39101bc97c6e172909df958000901b201a6f1ff03000d01b20191fe8d5eedbd2c81d11e80fd12eeb50c80b912000801b201bf01000801b201d101001a01b201f001000605e401d52b8d098613cea0d2dea708f58399fca906c4e09bca8d02fcabddfee301e49a9ee5d577c4cd8acb36aae8edc520ccf28ec30aeefbafc10aa88cfb833c000701cd0184a98103000701cd01caffa572afb79d07000901cd01abacbb03000e01cd01a6815eedbd2c8dd51e80fd12f3c90c83dd11000701cd01dbfb02000801cd01d501001a01cd01eb010100001113052a010a040a14030118170d0c011016000713ea0110e902000ed72b8f098613d0f781f0bd08f69ee9cab306c5d2aba5bf02fcdfcdee9101e4b9aedbd777d4f3f38936b29db4a720d1ab9fb10af0b98abb0aa9c180f141000601b601b8c0aafb04000601b601bce4dbc772bf83ef08000901b601adc9d903000d01b60192b9fb5eedbd2c93d71e80fd12f6930c85af12000701b601dc9902000801b601d701001a01b601e801000908aa010ee12b99098613dea6edcbab08fca8f7d0e506ca8cf9eeb902fee2fd9af701e5d4fea9e178a6b5fdbf36d7a4969120e7c8f3d70af7edd19d0ab0c59e973d000601af01baecb4dd04000601af01bde5a8f1738d838908000901af01b8dbef03000d01af01939ddd5eedbd2cb1e11e80fd1383850c8dc912000701af01ddaf02000601af01210ee103001a01af01db0101000010cd02000eed2ba509860983ced5a5a106cfb9d892e503819a9cb78b01e78fddeded79889ef0b33783dfbedd21829fd8eb0b80dff2f90ab8fdc1ab40000601ac01bdd4c0b904000601ac01beffd2bd73eacef508000901ac01c68ba303000e01ac0195b95eedbd2cd5ed1e80fd1392c10c97b511000701ac01dee302000801ac01ed01001a01ac01cc01020000000ef32bab09860987a1c48fbf06d29087a4fb0382b5ec859501e7ed8dcff379b993a9ed3799fd9383218fcb8bb50b859983e70abd99d2f53d000601b301bf88c6a704000601b301bfcce7a37499b4eb08000901b301cce2fd0893b406000a05c30194d1a75eedbd2ce7f31e80fd139a9f0c9cab12000701b301dfbd02000801b301f301001a01b301c5010103000701b301bf02000ef92bb10986098af4b2f9dd06d4e6b6b7910383d1bbd39f01e8cabdb1f979ea87e3a737b09ae7a9219cf6bdff0b89d294d50ac1b5e4bf3a000601b301c0bccc9504000601b301c099fc8959d8f5d108000901b301d3bad70893dc9307000901b301958d955eedbd2cf9f91e80fd13a1fd08fee512001001b3010ef902001a01b301be01000901b301a902000f8b2bc309860995ecffb8b706dce9c3edd30387a4aabdbd01eae2ccd88b7afce58fd537f2f3e49b21c4f8d5dd0b96fdc79f0ace8a999d3a000601b301c4d8dddf04000701b30181babb5ac4f99307000901b301e7c1e5089dc59907000a01b301c0df5eedbd2db08b1e80fd13b9970989cf11001101b3018b01001a01b301a801000801b30110a702000f8d2bc50986099788cf86c106dddbd3c9850387d89aaceb01eb81dcce8d7b8d8bf89337faa8aafd21c9b1e6cb0b98bba2990acfbe9f8b3b000601aa01c594dfd904000601aa01c29b96dd5ad0f9c508000901aa01e9df83089ed0ef07000901aa0196d4d95eedbd2db68d1e80fd13bbe1098ae912000f01aa01200f8d03001a01aa01a60100090a80010f9d2bd5098606e4ecd1a495038af799a7db01ecfadbfe9d7c8fc2bc8338b5cce18d21ecfaedbb0ba4a8f9e90adadecdfb31000601a601c8f4efa904000601a601c3e8f8ed5bb0fcd508000901a601fbc8f308a7ae9f07000901a60197f4a95eedbd2de69d1e80fd13d0b10994b912001101a6019d01001a01a6019301000601a6019f2bd7098606e5dee0ffc7038bab89978901ed99ebf49f7c9fe9a4c138bd81a7ef21f1b3fea90ba5e6d4e30adc92d3e930000601a001c9b0f1a304000601a001c482d58f5bbcfd8708000801a00110fde69108a8b9f508000901a0019888a35eedbd2dec9f1e80fd13d2fb0995d312000f01a0011f0f9f03001901a001109102000601a001b52bed0986038fe5d7e08301eff09b86b57dd394a1eb398ec3b2a522a2a8b7e30bb68dbda10aebcf94a32a000601a001cec586e104000701a0019dcc855cc181ad07000901a00196a7db08b4baa707000901a00199e3e15eedbd2eaeb51e80fd13efa909a2f112001101a001b501001a01a001f901010000000fbb2bf30986039181a7ae8d01f0cdcae8bb7e8488dba539a4e186cb22afd3eaad0bbac6ce8f0aefeba5ed31000601a101cff98ccf04000601a101c6eae0eb5ce582c308000801a101119cffb508b7dda908000a01a1019fcf5eedbd2ec0bb1e80fd13f78709a6bf11000f01a1011e0fbb03001a01a101f3010103000702be01eb02000fc32bfb098601f1ca8ac0c37ec5a3fd9d39c2b3a1d322c1b8ade50bc0bdb9f70af5bbbda5280006019d01d1e994b7040006019d01c7d1d1f35d95848b08000d019d01bc8c81030009019d019aefb75eedbd2ed8c31e80fd1481af09aba7120011019d01c301001a019d01ea01000502b801e502000fc92c81098601f2a7baa2c97ef698b6d739d8d0f5f922cee3e0af0bc4f6cae50af9d7ceef280006019b01d39d9aa5040007019b019ee6d95db985a107000d019b01bfaf8303000a019b01aba55eedbd2eeac91e80fd14898d09aef511000f019b011d0fc903001a019b01e401000802b2010fe102000fcd2c8509867f96e687d339e7ba83bd22d7d6828b0bc7f280d90afcbfdacb230007019701959e99030007019701d29f9d5dd1868507000d019701c1c6af03000a019701d3995eedbd2ef6cd1e80fd148ea109b1a9110011019701cd01001a019701e0010200000fdf02000fcf2c8709867fa78cf09139eeeeca9f22dc8f92f90bc9afdbd30afdf3e0b906d7f5edb703d4d1a093029da7a4bd01c8ebfbbf5ddd86b73987edd919f7f7d70fc7fb8108c2d28503daa3b1029cc8b7019be7935eedbd2efccf1e80fd1490eb09b2c306809902dd9701d1c16ddf31f11df71c0fcf09fd09c10983038101e701a5694d372321150f0b07050301130fde010200000107008101a000390101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block19 (.nil))
      32 2473 0xdcd2a8509861ea8cfab91d91298afcd8acf08a2acf4bf8106888fef83c502e0e4a6eaab01d3d5e48ccd6eeffdc9d332b2f3a1bd1e9ec5948b0a8a9786d909c8b9eccb098ef5f0a7039893a4990384fcd08d01aef5fd9d6fa895c13aa7a9df60000501d101f3b9f703000d01d10187d9995eedbd28f4cd09000701d101949502001101d101cd01001a01d101bf010100000d13190424030301013006020d040e14000707cd0112b502000dd32a8b09861eb5ff96ecc712a0b2dac19108a5ffe3a99f068ae69e95db02e1fff6b8b501d4b393eed36fa0f2838d32c990f5e31eabf0c6d50a8ed097c709ccd5fe950992f8d1b90399c7aa870386a89b9301afc392836fd9a2df3ac1868119f7f7d70ffabbe96b000e01bc0195875eedbd2986d308000701bc01998b02001101bc01d301001a01bc01b401020300070ab9010dd92a9109861ec3af82c7b512a8b5e7f7d308a9d2d293bd068dbccda7f102e39bc686bf01d590c3d0d96fd1e6bcc732dfaeca891eb99bf99f0a9389a8b509d0f28fdf0996fbb2cb039afbaff50387d3e69901b090a6e9708aaffd3adae2a35f000501b80181bddb03000d01b80188d0f55eedbd2998d909000701b8019e8102001101b801d901001a01b801a90100050ab3010ddf2a9709861ed0deeea2a312b0b8f5ae9508ada5c0fddb069092fcba8702e4b795d4c901d5edf3b2df7082daf68132f5cc9eaf1ec6c7abe90a97c2b9a309d58ea1a9099afe93dd039cafb5e30388ffb19f01b0ddbbcf70bbbd9b5b000901bb0188bfcd03000d01bb01898ce35eedbd29aadf09000701bb01a2f702001101bb01df01001a01bb019f01010000128102000df12aa909861ef8eeb1b2ed12c8c29dd1db08b89e8dbcb506989689f0c902e88a84bee701d88682d8f17195b8a2af33b8a59ba11eeec9c3c70aa4edebed09e1e2d68709a786b79303a0cbc7ad038d8292b101b2c4fa8171cee4f564000901bb019dc5a303000e01bb01c0ad5eedbd29e0f108000701bb01b1d902001101bb01f101001901bb0112800102000011f702000df72aaf09861f869e9d8ddb12d0c5ab889d08bbf0fca6d3069aecb982df02e9a5d48cf101d8e3b2baf771c6acdbe933cec2efc71efbf4f6910aa9a6fcdb09e5fee7d109ab8998a503a1ffcd9b038eadddb701b3928ee771fff29365000a0ebb01c79502000d01e2018afc9b5eedbd29f2f709000701e201b6cf02001101e201f701001a01e201f6010200000e36020a13033203110103010c0000000f10010430031515010216020c071d011026000a0e98010dfb2ab309861f8f93ba9fcf12d5f289acc908bea89bc2e7069cd0d8b9c302ea8db3ebcd01d9a1d2a6fb71e6faace533ddabfd8b1f84e797ed0aaca2b2cf09e8e6f3ad09ade0aeb103a2f7d18f038fa08fbb01b3c5c7ab72a0d05a000a0cd901a99de103000e01bb01a48f5eedbd29fefb1e80fd1280cb0bb9f306809914000501bb01c101000801bb01fb01001a01bb01ef010005078b01ed02000dfd2ab509861f93ce88e8c912d8c8b8bedf08bfc3eb90f1069dc2e894f502eac1a3dafb01d9c0e29cfd71f7a195a333e4e0c3ed1f89a0a8db0aade08dc909ea9af99b09af8bf9b703a3b3d389038fd9a8bd01b3dfa3cd72b0ffb1398ce19b62000501b201abc98703000d01b2018bb8895eedbd2a84fd1e80fd1282910bbbc50680db02dd9701d1d31b000601b201220dfd03001a01b201ec010006078501892ac1098612e8ced3abe308c6e9c8e5ad06a2efc6b9a102ecf8c2f78f01dafbc1e18972d98a889734919becb91fa3f78def0ab6d2afa509f2d39caf09b791bbdb03a69bdee50392b0bec901b4f9cd99739399ed39bde4af58000501b601b9cceb03000d01b6018cafe55eedbd2aa9891e80fd1291cd0bc5b10685ef02dd9701d3871b000801b6018901001a01b601d901000a02e801932acb098612f5febf86d108ccf3d6ebdf06a7aa95829b02eefbf2a3f501dc9791af9373aacc92cd34b6a2cea31fba94e2950abe86f68709f9d7b9d509bdebb2f903a8c7e8c70394cebbd301b5fa9ac373e5859f39e6d1d558000501b201c5a5a903000d01b2018d93c75eedbd2ac7931e80fd129ebf0bcdcb068a9502dd9701d49d1b000801b2019301001a01b201c901000508b6010e9f2ad70986138684d9f3d508d499b4c09b06acd6f3a6c702f1b391c08901ddd1f0f39f748cb585c134e2ddf6ef1fd4ebc7a90ac6f997e30a828fdce909c5f0f59d03abaff4a30397a5d1df01b794c48f74c79fdb3a97d4e959000501b601d3a98d03000e01b6018ba35eedbd2aeb9f1e80fd12adfb0ca0e5068fa902dd9701d5d11a000801b6019f01001a01b601b70101000001070081000ea72adf09861390de96bcad08d987f2f8c306b09fb2948f02f382d0fdc101deceb0cba774cdd0a7b93580b091f71fe6d08ae10accf083cb0a87dff4a109cb9fa1b503ad9ffc8b03998ab5e701b7fbb5977588dc833ab8aca163000501b501dcd602000e049c018edb8b5eedbd2b83a71e80fd12b8a30ca0e50692e102dd9701d6c91b000801b501a701001a01b501ab01010000119502000eb72aef098613a6918fcddd08e2e4efe99306b7b0afef9f02f6a1cff8b101e0c7affbb775d086eba935bbd4c887208a9991d10ad8dddb9b0a9380a39109d5fbf9e503b1808bdb039cd3fdf701b9c997a770c5b9cf5e000901b20189f5f903000d01b2018ffadb5eedbd2bb3b71e80fd12ccf30beb8f12000701b201d8b902000801b201b701001a01b2019401000602e701c52afd098613b8edd9ccf708eba69d8bd906bdcf9deefd02f98cdf83f301e2a19fb5c576c296c6db35efc4b7b520a9a987d30ae38dd7f10a9ceccc9309dfad878f03b4a499b1039fe4ad8501bafd9d9571b2d28d54000901b50199c2cb03000e01b50186b15eedbd2bddc51e80fd12def90bf6cd11000801b5018b01000801b501c501001901b50111810101000010f902000ecb2b83098613c0f0e783b908eef98bf5f706c0a5cd819302faa8aed1fd01e2fecf97cb76f38b80953685e28bdb20b6d4ba9d0ae7c6e8df0aa188dddd09e3afe8a103b5d89f9f03a18ff88b01bbcab1fb71e1b8835f000901b201a09aa503000e01b201c29f5eedbd2befcb1e80fd12e6d70bfbc311000701b201dae502000801b201cb01001a01b201f801020000000ecf2b87098613c69dc5a7e508f1b0ab928b06c289ecb7f702fb908eb0d901e3bcef83cf7793d8d1913694cb999f20bfc6dbf90aeac29ed30aa3f0e9b909e686fead03b6d0a39303a282aa8f01bbfdeabf7280d1a73987edd919f7f7d710a4d4e10893b49f03daa3b1029cc8b70191ea935eedbd2bfbcf1e80fd12ebeb0bfee706809902dd9701dba16ddf31f11df7210ecf09fd09c10983038101e701a5694d372321150f0b070503011310f3010101b5003d0101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block20 (.nil))
      26 2062 0x370c0b750f330c0406010a0b000701e10114b902000cdb299309861caac2acd3af10fff4cdfee907dd86badcc705d5a6efaaa302c9d7be9eed01c5e7d8c5db67ced986852f8cbfdfeb1ca18cd38d09b5d9c6af08f8a39ecd08c2c1bad102fdb6b4ef02ebc0be9b01da8d8bdd68839a875f000501e4019493fb03001001e4017ee7ef55e5c3269ddb16f89d0c000701e401a3bb02000b01e401db01001a01e401b80102000030011813040118130202040902050501100000000108011e0a070613300611011826000710b30106038c010000000ce5299d09861cc0e7b5c091118da4b9d9d707e390c8e2f905d9e1bdf39d02cbdaedcbd301c783a893e568a09b90bb2fb1c6c1d51cb7aaa7b309bd8e8d9108ffa7bbf308c99bb1ef02ffe2bed102eddebba501dbb8d6e368d585b95e000501d101acd5c503001001d1017fcbd155e5c326bbe5178aa30c000701d201a68502000b01d201e501001901d201149f01010000101a0501061213020201131706020a020a011219000703840113ef02000cf929b109861cedb1c799d511a884918fb307efa4e4efdd05e2d6db859102cfe1cca59f01c9bac7aff969c39fa5a72ffbd485a91ce3e5cfff09cbf79ad5098daff6bf08d6cfa0ab0384bad29502f29ab5b901de8fecef69f8dc9d5f000501bc01ddd8d903001201bc01939555e5c326f7f917aeaf0b000701bc01ab9902000b01bc01f901001a01bc01ee010200000107008113e102000cff29b709861cfae1b2f4c311b0879ec5f507f2f7d3d9fb05e5ad8a97a702d0fd9bf3a901ca97f791ff69f493dee13091f1d9cf1cf19182c909d0b0abc30991cc888908dad281bd0385eed88302f3c680bf01def6e6d96aa9e9bb68000501c701ecb39f03001201c701cf8355e5c32789ff17b9990b000701c701acdf02000a01c7010cff02001a01c701e0010200001b01124d03161023080e000a0d9b010d8329bb09861d83d6d086b711b5b3fceaa107f5aef2f68f05e791a9ce8b02d1e4fbd28501cad696fe836a94e1afdd30a0dae7931cfa83a4a509d3abe1b70994b493e508dda997c90386e6dbf702f4b8b2c301dfbbb7f56acac7cf5b000501b501f69aa303001101b50181f6f755e5c327968317c0b50c000701b501ade302000b01b5018301001a01b501d7010006079e018529bd09861d88919ecfb111b88aabfcb707f6cac2c49905e883b9a9bd02d298ebc1b301caf5a6f4856aa588989b30a88fadf51cfebcb59309d4e9bcb10995e899d308ded4e2cf0387a2ddf102f4f1cbc501dfdde0c36adaf6d93987edd91ffb8de562001101b801828af155e5c3279c8517c4830ca0e506809903aea515000901bb01210d8503001a01bb01d301010000139f02000d9d29d509861dbdd0cdbae911d896e1d6bf088595fded9105f2dcf5f29502d787a9f9db01cdeae5fc9d6be8d9fe83318185ff8d1db3e9ffbb09e6cdffe909a6d8dffb08eedfe797038cf2f5a902fa9ff7dd5b000601bb019fabd103001901bb0183faa95eedbd27e49d09000701bb01ece502001101bb019d01001a01bb019e01000501bb019702000da129d909861dc6c5eaccdd11ddc3bffaeb0887cd9d89a505f4c195a8f902d7ef89d8b701cea985e8a16c89a7ceff318fef8cd11dbcdca19709e9c9b5dd09a9c0ebd708f1b6fda3038deaf99d02fb92a9e155000601bb01c089e503001a01bb01a29d5eedbd27f0a108000701bb01f08902001101bb01a101001a01bb019601020000139302000da329db09861dcb80b995d711e099ef8d810888e8ecd7af05f5b3a584ab02d8a2f9c7e501cec895dea36c99ceb7bd3197a3d3b31dc195b28509eb8790d709aaf4f1c508f2e2c8a9038ea6fb9702fbcbc2e301ab97c98b6cd0b8ef3987edd968000501b801c7fb8103000d01b80184b6975eedbd27f6a309000701b801f1db02001101b801a301001901b801139202000505f9010dad29e509861de1a5c282b911edc9dae7ef088ef2fadde105f9edf3cda502daa6a8f4cb01cfe3e5acad6ceb90c1f331bcaab59d1dd7b386ab09f2bbd7b909b1f98eeb08f9bcbfc70390d384f902fde9bfed01abdab8fd6da2a4a1399e92ff5f000501b801ce859703000d01b8018599f95eedbd2894ad09000601b8010af9f503001101b801ad01001a01b801fd01000601b801b929f109861dfc8599b89511fdcff5d4f3089698d8b29d05ff9ad1f1d102dcddc890df01d19ec4f0b96dccf9b4e731e8e5dde91df289ebbf09fbadf99509bab1b1ff0981c281eb0393bb90d50380c0d5f901acf4e2c96e84bedd39d1cbc35e000501b801dc88fb03000e01b80191d55eedbd28b8b908000701b80183e102001101b801b901001a01b801e501010000000dbb29f309861e80bfe8818f1280a6a4e7890897b4a880a706808ce1cd8302dd91b8808d01d1bdd4e6bb6ddda09da531f09aa4cb1df6c2fcad09fcebd48f09bbe5b7ed0982edccf10393f792cf0380f9eefb01ad8ebeeb6e94ede739da94f965000501d101deb4a103000d01d10186a5cf5eedbd28bebb09000701d10185b302001101d101bb01001a01d101e1010100000f074a110211090313050e0505010e14000701c00112cf02000dc529fd09861e96e4f0edf1128dd690c1f7089dbeb686d90684c7b095fd02df94e7acf301d2d9a4b4c56eaee2a7db3295a186b51e8ce0d0d30a84a09af109c2e9d5930989c7c48f0396a39cb1038397ec8501ae8f8c956ee6d9993a85848719f7f7d70fea8cdf0893b49f03daa3b1029cc8b7018789b15eedbd28dcc51e80fd1280cb0b8dcd06809902dd9701d1c16ddf31f11df7220dc509fd09c10983038101e701a5694d372321150f0b070503011312ce010201b9002f0101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block21 (.nil))
      22 1797 0x1e011d300f092b02020f050203010e000c01d501a328db09861badd994d8d710b582a682810bdcdd88ef9307bb8185d2af05bcabb7abab02beab81f0e501bf809adda364869a98bd2dbd80a2b31ba4ccfb85098c99d3d708d0f1fac5089cfd85a902f0a5fe9702deff81e301dcfd98c17aa38fd16000050eca01f4a38903000901d501e49df3029cc8b77ab9976edfe924f5a31e80fd16939516000701d501adc902000501d5013daf1df7230ca307001a01d501d70101000004132f0101050d160502013015040e14000b01d901ab28e309861bbfc3cefcbf10bfdbe2cad90be4afa1ec9b07bfefc48ad705bff3f698f302bffac1ae9d01bffcdab5ab64c7b5bab52ddad2bdbb1bb6b1bebd099290bfbf08d6c291fd08a2abb1c102f29685ff02e0e3e5eb01de8d9d995c000901d9018989a103000901d901e7acfb03000501d90188ff6fa881258dab1e80fd16a1cd0e000701d901978b02000b01d901ab01001a01d901bf01010000160205010c1d0118110205120618040809041218000a0cdd010caf28e709861bc8b8ec8eb310c588c0ef850be898aeaadf07c2a6e3a6eb05c1d895cfd702c0e2a18cf901c0bafaa1af64e8838bb12de9bbcaff1bbfa3e09909958bf5b308d9aa9dd908a582c7cd02f38e89f302e1d697ef01ded59fc55d000901d40193bcad03000901d401e8f4bf029cc8b77bb0f36fcc8d2599af1e80fd16a8e916000701d401988f02000b01d401af01001a01d401b301000509c2011107183e02061c02080c010c0c000703b401158b02000cbd28f509861be7d3928d8910d7e58aee9f0bf5c89a85cd07cae890c9b105c7f783cfb502c3cdb098bb01c294e9dbbd65da92e6e32e9dabbaad1bdeb3d69b099fbbf28908e396c6db08aeb3d4f702f6b297c902e4e6c6fd01e0d1a7df61000901da01b7ef9703000901da01eeaeed03000501da01bcc970cab725c3bd1e80fd16c28b0e000701da019bdd02000b01da01bd01001901da01158a01020000150502023b21161905020a0705010e15000501de0101070081000014ff02000cc128f909861bf0c8af9efd10dd91e992cb0bf9b1a6c49107cd9fafe5c505c9dba3869902c4b58ff79701c2d389c7c165fae0b7df2eac94c7f11be7a5f7f709a2b7a7fd08e5fed2b708b18aeb8302f7aa9bbd02e5d8f98101e199aa8b67000901da01c2a2a303000901da01eff602000507ee017ce4bd70eec325cfc11e80fd16c9a70f000701da019ce102000b01da01c101001a01da01fe010200001902021918210a01010201171504120515000b069401ef02000cc728ff09861bfdf89af9eb10e594f6c98d0bff8ef9a1f707d0f29ecfe305ccb1d298af02c5d0dfc5a101c3b0b9a9c766abd4f1992ec2b29c971bf4d1aac109a6f0b8eb08ea9ae48108b58dcc9502f8dea1ab02e784c48701e285adcd60000901c001d1eef503000901c001f2a1d703000501c001a0ab71a4d525e1c71e80fd16d4910e000801c001a701000b01c001c701001a01c001ee0102000014e902000cc9298109861c82b2e9c2e510e7eba5dba30c8183bfc19907d28dee9ded05cda3e1f3e102c684cfb4cf01c3cfc99fc966bbfbd9d72ec9e6e2f91bf98abbaf09a8ae93e508ebcee9ef08b6b9979b02f99aa3a502e7bddd8901e2a9aee366000901bd01d788bb03000901bd01f385b903000501bd01b4a571b6db25e7c91e80fd16d7df0e000701bd019ee902000b01bd01c901001a01bd01e801000504d1010ccd298509861c8ba886d4d910ed9883ffcf0c84eccbffdd07d4c58dba8105cf8881aac502c6ecaf93ab01c48de98bcd66dcc9aad32ed8cff0bd1c81fcdd8b09aba9c9d908eeb6f5cb08b990ada702fa92a79902e8b08f8d01e2f1b18f5d000901bd01e1bbc703000901bd01f4ccfd029cc8b77ddc9971dae725f3cd1e80fd16defb16000701bd019fed02000b01bd01cd01001a01bd01dd01010000000cd3298b09861c98d7f2afc710f59b91b6910c8aca9eddc307d897fca49f05d1deb0bcdb02c887fee1b501c4eb98edd3678dbde48d2eeeedc4e31c8fa88fd509afe2dac708f2d3879508bd938eb902fbc6ad8702e9dbda9301e3ddb4d17aa38fd13987edd920f188996f000801da0104f6f8a304000501da0198877290f92685d31e80fd16e9e50e000801d701b301000901d701230cd303001a01d701cd010100000c080307141206042c150318020a090201011218000701c20114c902000cd5298d09861c9d92c0f8c110f7f1c0c8a70c8cbee4fce507d9b3cbf2a905d2d0c0988d02c8bbeed0e301c58aa8e3d5679de4cccb2ef6a28bc51c93e1a0c309b1a0b5c108f4878d8308bebed9bf02fc82af8102ea94f39501d9a691f367d28ce93987edd91f85b9b50fc7fb810893b49f03daa3b1029cc8b77eac8155e5c3268bd516edb30ca0e506809903a1f501d1c16ddf31f11df7220cd509fd09c10983038101e701a5694d372321150f0b070503011314c8010201bb00270101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block22 (.nil))
      25 2237 0x10700811883020008000601d90119f6f5ffa9cd0fc7ad9998fb0b8eb2c8eda1078994c5d1950597e4b388a903da90edcf8b02addc979b87029cbda895ed30000601a9010181a7c0e78306000501a3013cac84d29b050065019e012701001b019e011882010c87024de4e1fdfce70bd12889098601b5848df6d15ee9e2dccf2b8d95cd8119eea6c7e708cfb7c2cd08979c8aa707e68280b302dd89ae8d02ccd6809101d1b8e8bb7aa38fd145e8a2e91fddf8c71385959109fcce8f59000501f401cbe7b374878d6ecd9122fed11e80fd14ff9712000701f401979302000601f401951df71d0bd106001901f4010c8101040000071c161018181206180a040b0c13000a07e0010601e30119ffeb9cbbc10fccd9f7bda70b929bd5abe5078bcbe4eda90599c8d2bf8d03dbb3f1e3f702aec3f6f9e3029d9f9188e130000601b3010181d3fc8fcf06000501ad013cc0e4cbc705001901a80106d7f5edb705000a01a301029da7a4bd050042019e01290bd503001a02f601f1010bfb024dffc1d5b2c30bd5288d098601b5c2ade2d55f8ab0adcb2b9bfedac519f798e9c308d2b2f8c1089a84968307e8d996bf02de81b28102cdc8b29501d280eae77aa38fd14680a3cd1fe8eda3138bdb950a80858b0597feab02ccd9bf74af816ef395238ad51e80fd1586b36f000701d801989f02000601d801a91df71d0bd506001a02eb01f801030300070b9b010601d9011a8d9b8896af0fd4dd84f3e90b97f9a889cb078f9ed3d7c7059c9f81d1a303dda8b8839902afdfc6c7ed029eb1eeb58f01b69fddc4db018296d58cc15fbba4e7853cdff4c1c9460065019301270bdb03001a02e201d9010bf3024ea7d198c38d0bdb289309862bb29caeeb1a84c49c8d08d6ec89af089ea0a7cd07ecdbf7d102dfb5b7ef02cef3fd9b01d2eceea95febd5873987edd91ff99cad45000901cf01c896ab029cc8b774eaef69d691239cdb1e80fd15919d16000701cf0199f102000501cf013ac71df71b0bdb07001901cf010bec01030000000be7289f09861aa7fadfcc8b0fe4e39fe0ed0ba3b4cdc5970796c4b1ac8305a1cbdff5cf03e191c4c1dd02b296e5e48102a0d7a98deb01b7dabd88e701839c8786a5609d8dd9f92bded7d7b71a9f9b81a108dfdeab8b08a6d8cae107f4e1b9f502e29dc3cb02d1cb93a701d4c4f5ad76000901f30199fac103000901f301ccecf7029cc8b775e2cb6ac2b523c0e71e80fd15a6f116000701f3019d9502000601f301831df7260be706001901f30117a902000501f301040a0421010e21013d0a020c00000006020d031206182f01180513140301011020000a0b9d010bf328ab09861ac2dab781e70ff4e9bacdf10baeeff380e3079dea8f80bf05a6f8be99fb03e4fad180a102b4ce85809502a2fce3e6c701b9959cccf360fef6cced2c8b9380831ab9f1e6b508e8d0cce708af90edf507fce6fc9902e585cfa702d4a2a9b301d69cfcb169000901c601bad8d503000901c601d1c3c3029cc8b776daa76baed923e4f31e80fd15bcc516000701c601a0b902000601c601bf1df7250bf306001a01c601fb0101000016df02000bfb28b309861ad4c4f1a5cf0fffc2f796c90bb6c28bfdeb07a2d8cdb8e705aac0fd87c303e7c0d9a9f902b69dc4bdcd01ba91dca4fb61c091eee52ca8e59b8b1acbd6a9ed08eec7b8cf08b4e185ad088295a8b102e6f5d78f02d6878dbb01d7ad81896c000901c301d0c28d03000901c301d4d2cb029cc8b777aa8f6bf6f123fcfb1e80fd15cafd16000701c301a2d102000501c3013be71df7240bfb07001a01c301de0100050887010c8728bf09861aefa4c8dbab108fc99283cd0bc1fdb1b9b707a9feab8da305afeddbabef03eba9e5e8bd02b8d4e3d9e101bbccbbe98762a1fae1d92cd5a0c3d71ae6ad8f8108f7b9daab08bd99a8c1088a9aead502e9dde2eb02d8dea3c701d985888d63000801c30120f1a0a104000901c301d9a99703000501c301a1eb6ce39524a1871e80fd15e0d10e000701c301a5f502000601c301a31df7240c8706001a01c301b301010000000c8d28c509861afcd4b4b6991097cc9fba8f0bc7db84979d07add199f7c105b2c48abe8503ed9eac87df02b9f0b3a7eb01bca9ebcb8d62d2ef9b932cebbe97fd1af3d8c1cb08fbf2eb9908c1b5ba8b088e9dcbe702eb91e8d902da89eecd01d9f18bcf69000901e50181cfab03000901e501dbd4bd029cc8b778ddd96d99a724b38d1e80fd15ebbb16000701e501a7c702000601e501c11df7240c8d06001a01e5019f010100000d1b1c131c13052605070a0000001201020f3f0a023c0f0105040c000022000b039901000c9128c909861b85c9d1c88d109cf8fddebb0bcbc490d5e107b088b993d505b4a8a9f4e902bad89386c701bce88bb79162f3bcec8f2cfaa7a5c11afccae3a708feeea18d08c49dc5e70890f4e1f302ec89eccd02dafca0d101dab98dfb5e000901c0018cc48703000901c001dd9c8103000501c00185cd6dbdb324bf911e80fd15f2d70e000701c001a8d302000601c001d51df7230c9106001901c00116910101000015ff02000c9728cf09861b92f9bda2fb10a4fc8b94fd0bd1a1e3b3c707b3dba7fdf305b6fed986ff02bbf3e2d4d101bdc5bb999763a4b1a5c92d90c4f9e71b89f695f10983a7b1fb08c8b9d7b10894f7c38502edbdf2bb02dca7ebd701dba591bd67000901dc019cf39103000901dc01dfc7a7029cc8b779c1bb6df3c524d1971e80fd15fdc116000701dc01aaa502000501dc013cf31df7230c9707001a01dc01fe010200000b021901181206541c060c0d190216011016000501c90101070081000015e502000c9f28d709861ba4e3f7c6e310afd5c7ddd50bd8f3fcb0cf07b8c9e6b69b05bac797f4c702bdc3a2928901bec1faf19f63e5ccc7c12dae9794ef1b9bdad9a909899e9de308ce89eee9089aa5ef9d02efadfaa302de8ccfdf01dcb596957aa38fd13987edd921b2dcc90fc7fb810893b49f04e2d6af029cc8b77a91a36ebbdd24e99f1e80fd168bf90ca0e506809903acbd01d1c16ddf3d9b1df7230c9f09fd09c10983038101e701a5694d372321150f0b070503011315e4010201c4002b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block23 (.nil))
      23 2912 0x112040e05140203181802040f040e0f00090a8e011a91020004000601d30118fa8ce7aef50efcbaf19c930ad8f39a81e912000c01c10103c8a6b3aba306000601bb010291e3ebcd9506000601b5017cb982aedb05006a01b0012601001b01b0011a90010d9d024aeea6b68cdf0b9927d1098606e78f90c6fd04fee8fb89b102a2afdaecff01ae9cd08e995ba1a3ef8729bdd68fc918f1e6efdf08a5f7cff507efeae69f07c0bdcb8b02cff8f7b502c094c3d901c9c8c7d357000503be019897f11ec596bf12a9c0d90992efd304aeba8902bfaa8b6fd8b56ab8d921d6991e80fd149a8f26000702940187eb02000502940137fd1df7200b990700190294010d88010400002202170113021b1701161208030907061017000803ba01f1020003000601fe011987bcd389e30f84bdfed2d50aded0ecdfcf06eae1ffb19b18000601e60103ca9af9cac506000601e0010292f6c8f9c306000601da017cfbdbabcd05000501d5013aa8d5a5b505001901d0010503ba010a01cb010503ba010501c60101c0f3a2b90500060a840190ca918f0189e4cfbb0900050a840180d0db57d7a6f707003901aa012f0b9f03001a03a301f0010cf9024b96b5f99da90b9f27d709860581bfaa9bc702a3cbaabb8901aef9fff09f5bd298a8c129d3f3e3ef18ff92a2a908aab0e0e307f486f7e907c4c0ac9d02d1acfda302c1c08edf01cab4cb9550000501f901bc99871ed5c5c912b3a9df0997e39504b0e5af02c0d59d7094a36af1df21e89f1e80fd14a4f926000701f90189bd02000601f9019b1df71f0b9f06001a03a301f801040000111a18060f023107050901030c12000803bb01c7020003000601e7011999a78dadcb0f8f97bb9bad0ae6a385dcd706efd0bde9c318000601cf0103cce181f49d06000601c9010294ba9adfab06000601c3017dd4d1fce505000501be013ad295988d05001901b9010503bb010a01b4010503bb010501af0101c1fcc4f105003d01aa012a0ba703001a03bb01c6010ce5024bcbf5a888e10ba727df0986058587e9898f02a59ae9f8c101aff6bfc8a75c93b3cab929f1c5fef71990f6e5e108b0a7cccb07f9d78fa107c9eed8b502d39d858b02c3a4f2e701cbc4cfed7aa38fd143ec9acf1eebaf8112c0b5e7099ea7ed04b3f4b702c2b9b570e48b6bbde72280a71e80fd14b3b17b00070291018bd5020006029101c31df71f0ba706001a03bb01e30104000015150519101b021b1b0b08031100060d8d0113052f2c020313030206120606070501101100090cf70119b3020004000601e70119a29caabfbf0f94c499bfd90aea8c929b9b06f287dd85d718000601cf0103ce8486898906000601c90102959c83d29f06000601c3017e818da5b105000501be013ae6f591b905001901b90105038f010a01b40105038f010501af0101c2c1968d05003d01aa012a0bab03001a03a601b2010cdb024be6d4ffbebd0bab27e309860586ec88bff302a682c9d79d01b0b4dfb4ab5cb4819bb52a80af8cbb1999e987bd08b3a382bf07fcbf9afd07ccc5eec102d49588ff02c497a4eb01cc8cd29950000503a601849bb31ef6a3dd12c6fbeb09a1ca9904b5bbfb02c3abc1718bff6be3eb228cab1e80fd14bacd26000701fc018ce102000601fc01d71df71f0bab06001a03a601d901000503a601a9020003000601fe0119a6d6f988b90f979ac8d1ef0aec80d8babd06f3a3acd3e118000601e60103ced5c893bf06000601e0010295ccf88bd906000601da017e97aaf9d705000501d5013af1a58e8f05001901d0010503a6010a01cb010503a6010501c60101c2e3bedb05000503a6010191fe96fd018b909ac17aa38fd15cf39aa158c4bfb516003901aa012f0bad03001a039401a8010cd5024bf484eb99ab0bad27e509860587de989ba502a6b6b9c6cb01b0d3efaaad5cc4a883f32a87e3d39d199ea298ab08b4e0ddb907fdf3a0eb07cdf1b9c702d4d18af902c4d0bded01ccb0d3af50000501ea01909be51efbde8b12ca9eed09a39baf04b69fdd02c3e4c7719ff96bf6ed2292ad1e80fd14be9b26000701ea018da702000601ea01e11df71f0bad06001a039401d401040000198b020009000601ec0119b486e4e3a70f9f9dd688b10af1deab98a306f6f69bbdff18000601d40103d0ca8eb2e106000601ce010296dfd5b88706000601c8017eda83f6c905000501c3013b90b5849105001901be01050394010a01b901050394010501b40101c3cab8c50500050ce0013d01aa012b01001b01aa01198a010cc7024c9c94aea9f50bb327eb0986058ab4c7adbb02a7d28994d501b1b19f8cb35cf59cbdad2a9e81a7c319abcdcaf508b999eea708828fb2b507d1f49ad902d68590e702c5fc88f301cd9cd6f151000501e001b49cfb1f8c8d9512d487f309a88ef104b8cb8302c58fd971dbe76caff322a4b31e80fd14c98526000701e0018ef902000501e00138ff1df71f0bb307001a038401c50104000018d3020009000601e20119cee6bc99830fafa3f0f5b50afd99d0d3ef06fe9bf992bb058fe1a5d1e703d4b39af1a524000601be010299859090e306000601b8017fdfb5f0ad05000501b3013bced4f09505001901ae010506a7010a01a9010509cc014201a401290bbf03001a03a201d2010cab024cecb3b4cb890bbf27f7098602aa89a8b0e901b2ebfed0bf5dd785b0a12acabcd08f19c6a4b08908c28c9083088ac7d5c907d9f9dcfd02d8ed9cc302c8d39eff01cef4ddf57aa38fd144fc9fa71faceba912e7d9ff09b1f5f504bda1cf02c7e5fd72d3c36da1ff22c8bf1e80fd14ded975000701fe01929d02000601fe01bb1df71e0bbf06001a03a201a901040000130116021719111d0206091602070201100000002206170d0210100107121b1625000b06a0010601d90119e58bc585e50fbcd3dcd0a30b86e0aff0990784a68798ed05949bf49ae103d7cae5a5b324000601b501029af9d6b08506000601af010180ceca95eb06000501a9013c82c4dfc305006501a401270bc903001a038001a5010c97024dafa2cf91af0bc92881098602ac8cd7ddcf01b487ce9ec95ea8c7bad72aefc3b1f919dcc284af08c9c0d6e50891cbf2ef07e0d3d49b02db99a6a502caf19c8901d0a8e3e34a000501dc01b8a1a11fc88f8f12f8898909f5e0970f000601dc01839b73b7a56e818922e6c91e80fd14f0df11000701dc0194fb02000601dc01ed1df71e0bc906001a0380019201030000189d020009000601de0119e9c693cedf0fbfaa8be2b90b88d4f68fbb0785c1d6e6f705958e83f69303d89ca7afe924000601ba01029baacae9bf06000601b4010180e4e7ea9106000501ae013c8cf4dc9905001901a9010503a5014c01a401280bcb03001a03b4019c010c91024dbcd2baec9d0bcb2883098602acc0c7ccfd01b4a6de94cb5eb8eea3952af6f7f8db19e0fb959d08cafeb1df0892fff8dd07e1ff9fa102dbd5a89f02cbaab58b01d0cce4f94a0005029001c4a1d31fcdc9bd12fbac8b09f7bbd50f0005029001cabca173cb9f6e948b22eccb1e80fd14f4ad12000702900195c102000502900139f71df71e0bcb07001a03ae018e010400001b180312310202012715010604020e000000190a121318041910020302020c24000a038d010601ed0119f2bbb0e0d30fc4d6ea86e50b8cbe82cdff0787f8f6838b0596f2a3acf703d9bfabc4d502ada8a7abd9029c8cb3dcb330000601bd01018191a392dd06000501b7013ca1d4d5c505001901b20106d7f5edb705000a01ad01029da7a4bd05000501a80101c7aaf18901ab97c98b0a003d019e012b01001b019e01188b010c87024dd7b292a1f90bcf2887098601b4e4fe80cf5ed9bbf4912b85e1869f19e9edb6f908cdf9e7d30895e884b907e4d6b5ad02dccdac9302cc9ce78f01d194e7a57aa38fd145dca2b71fd8be991381f28f09faf2d10597feab02cbaead73f3936eba8f22f8cf1e80fd14fbc90ca0e50680990396cd01d1c16ddf3a8b1df71d0bcf09fd09c10983038101e701a5694d372321150f0b07050301130c85010301a200250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block24 (.nil))
      21 3004 0xe060404160310071a182c040c01010501051213000a0a9c010601d301178deaa394b306000601cd0109f3d28f88df06000c01c70103a6c68582f506000701c101fdc3cfe89305000601bb01739edebafd05000501b60135e3d6dfe505006001b1012601001b01b101208d01108f0245a9bee9bd990aaf26e709860deed9aed98506a6d7959ceb04cfc8ba9dd7028cf2b1def901a1ab849faf54c19acdb126b4f4e8ff178692f29907d7b0fbb307a5a4afd902b78c8ff302a8bd95ef01bad489c57aa38fd13e9c83971ca481b910fc80ef08bca1c5048592bf02a7dacd67b6f362c8ef1f97af1e80fd12dae90ca0e5069ea302eaed01d9db6ddf33eb1cc3200aaf0198001902a6011086010300001802081a1323251d090b03020c000015000803ea01e7020003000602a50117d9cedaeccd060006029f010a948fb99ca106000c02990103b1afe8b48b0600060293010284838bb8ed060006028d017698d6d483050005028801379486a79b05001402830107909cbdb30500050784010a01f901050784010501f40101b6b8f2d705000607840188df82e10182a8d1f509000507840182a4d552f6f9f94de7e7853fe889e93ce8a69d130005078401caabcb2bb89ba707003501c401340ad103001a03b001e6010b060202010101200d1201120b010208060101011405478cec90c5e70ad1278909860e9c95d08dfb06bbacdecc9504dedcc5afa90293e49fc48701a5bc92f5d156d6aebdcf27b2f29c8117d1de90e707f0ca85cd07bd9993a702bf88b18d02b089bf9101bfb89dbb7aa38fd13fe889e91d80e1c711b3d49108d885bb0492b2c102afa4b36a8a8d658c911ffdd11e80fd1398970195000701ec01f49302000601ec01951df7200ad106001a039d01f30104000002020c0c140577055001010602030e140007039b011db9020004000601d80117e6fec6c7bb06000601d2010a99ed8bfa8706000c01cc0103b3a4aed3ad06000601c601028595e8e59b06000601c00176dbafd0f505000501bb0137b3969d9d05001401b60107949f9ec505004c01b101270ad703001a03fc01b8010ee10247b4fbd3d6b10ad7278f09860ea498ddc4bd06beffcdb6b304e1b2f4c1bf0294ffef929101a699c2d7d75787a2f78927c98ff0a717df89c3b107f58396bb07c1b5a4f102c0bcb6fb02b1b58a9701c0a4a0fd5700050489018c8aff1d9190d111bdbd9708dcf8fd0494dde702b0cfc56ac5fb65c597208fd71e80fd13a38126000702cb01f5e502000602cb01b31df7200ad706001a048901dc010400001f03121e020e35050c0e02150c12000a07a9010602c70117f4aeb2a2a906000602c1010a9fcaded7ed06000c02bb0103b598f4f2cf06000602b5010286a8c691c906000602af01779e88cde705000502aa0137d2a6939f05001402a5010798a1ffd70500050aaa010a029b01050aaa010502960101b886e6ab0500060aaa0189f9acad0183bbdbb17aa38fd157e4bf9153d4c5e54de7e78540b08c953dacf7b93987edd92dfde48f2be99ebb28e1859b1da1bfdb1bf1c1f71bcbbc891aa5c5bd19f7f7d718ba9cdd11c7a69d10dddae10fc7fb810cc59ba70bf9e5b35d002d01be013e01001b01be011d8b010405010c0312020d0e01010110210e0547dd8b96e6fb0add279509860eac9beafaff06c2d2bca0d104e489a3d3d502969bbee09b01a6f6f2b9dd57b897b0c327dfadc4cd17ecb4f5fb07f9bca7a907c5d1b6bb02c1f0bce902b2e0d59d01c190a4bf65000501eb01b08c951da1bfdb11c7a69d08e1ecbf0497898d02b1fad76b81e965fe9d20a1dd1e80fd13adeb26000701eb01f7b702000601eb01d11df7200add06001a039c01c5010300000909020411550c060e0a18010c0000001500060fe901000000001cd3020008000601d301188698ecc69106000601cd010aa79cf7d4f506000c01c70103b7defd9ca706000601c1010287ec97f7b106000601bb0177f6ff9eff05000501b60137fbe685f705006001b1012601001b01b1011cd2010eb7024892cac5d2b30ae5279d09860eb6f5a7c3d706c7c0fad8f904e7d1e2c19d0297eafe9dd301a7f3b291e557f9b2d2bb27fcffdfd517fe99b9b307ffb3939107cba1cdf302c3e0c4d102b4c5b9a501c2a0a9977aa38fd140e08ddd1db7a99311d4b2a508e8b197049a989502b3deef6bd1d166caa520b9e51e80fd13bca30183000701ed01f9cf02000501ed0135f91df7200ae507001901ed010ea902000506d60105031919161502030b200703070c011010000a0fd6010601d80118aea8afd6db0ecefecfe79d0ab8b5efeea712000c01c60103bdbccffa8d06000601c001028ba4affcbb06000601ba0179bf8a95d505000501b50138d995e7fd05001401b00107a9d8cfa505004c01ab01270af703001a03af01d9010df102498af98f84910af727af098606d2b9c797d304efd4eff7df029bbded87f101aa8bc1b7f7598c8ffee928bfd8dcc718a69bd191088cdec5db07d7f682d102c7fcd69b02b8c89ab701c4e4b3dd7aa38fd141cc919f1de8b6b111f1edb708f78bdd04a19a8702b7e0a56d859b67f5b720eff71e80fd13dce17c000602840102fec503000502840136d31df71f0af707001a03be01ec010300001b9b020009000602950118c4cdb8c3bd0edcaebbc28b0ac1fccf8ad112000c02830103c0d49aae9b06000601fd01028d98f69bdd06000601f7017aae9ebb9305000501f201398d85d7ab05001401ed0107b0b2c6c306d7f5edb70a000a01e301029da7a4bd05000501de0101bcf0c1a701ab97c98b018dc8a9910186f4f713000503a0015a8b8ec555eda9a94de7e785428893993efaeb8d14003501ba013101001b01ba011b9a01010104150218460704060102190e0206100549cde8a9cab70b8127b9098606d8c3d59e8504f48fbec0d9029dc19cb4d701aba791868159ddd2899f28e4dfbeb118bcb9a5b70894938cbd07defa9ff702caa8dffd02bae697c101c698b9cb61000501d6018893991e83da9712829cc108ffa1cb04a58cf102b9fdc36de8fd68d4c1218e811e80fd13eee726000701d60181a302000601d601851df71f0b8106001a038601cd010400001ac9020009000601d80118e3e7dec2930eef8b85c1a50acfacbae5bf12000c01c60103c58ee8f79506000601c001028fefa5adf306000601ba017bc9ee899d05000501b50139d5d5c08505006501b001270b8f03001a038301c8010dad024aabb79bc6b90b8f27c7098606e18582c0cb04faaeacc0b702a0acabc09901ad8180c08f5acfe1e4d12998cfaddf18dbc99bb9089ec3899307e8e6c8f907b9e3d3ed02cdccedd302bdf6c6cf01c894c1e556000501d301dc95f71ea9f2d9129991cf098ad9e504aac79f02bd8ced6ef4d369d9cf21b88f1e80fd14888926000701d301858d02000601d301cb1df7200b8f06001a038301a4010005068d010601d80118ecdcfbd4870ef4b7e3e5d10ad395c7a48312000c01c60103c6b1ed8c8106000601c0010290d18ea0e706000601ba017bf6a9b1e905000501b50139eab5b9b105006501b001270b9303001a038a01b1010005038a01c696f2fc950b9327cb098606e3bca1dcdf04fc92cbf79b02a1948b9ef501adbfa0ac935af0afb5cd29a7b8bba318e4bbbd9508a1bebf8707ebced4d507bcbae9f902cec4f1c702bee8f8d301c8dcc4917aa38fd142f496db1eb4e7b5129fd7d3098dfc9104ac8ee302bdfef96f9cc769ffd321c4931e80fd148fa57b000801da019901000601da01df1df7200b9306001a038a019801030000010700811aa702000d000601d80118f197ca9d810ef78e92f7e70ad58a8dc3a512000c01c60103c783af96b706000601c00102918282daa106000601ba017c8cc7868f05000501b50139f4e5b68705006501b0012701001b01b0011aa6010d9d024ad3c6ded7830b9527cd098606e4d7f1aae904fd84dbd2cd02a1c7fb8ea301addeb0a2955b80d69e8b29aeed828518e8f4ce8308a2fc9a8107ed82dac307bde6b4ff02cf80f3c102bfa291d501c980c5a77aa38fd14380978d1ebaa1e312a2fad5098fcda704acf2c502beb7ff6fb0c16a92d521ca951e80fd1492f30ca0e50680990386df01d1c16ddf37e91df7200b9509fd09c10983038101e701a5694d372321150f0b07050301130d93010401b400270101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block25 (.nil))
      20 2711 0x2a01030213050b0c010212040c0c20101801120000000e0d021914022f030e0a0b190b020e2500071a0110040204010103010e0d010e080e240e201b1213000c1dfa011201d80109c9ce85d8f306000c01d2010398c4d79dd106000701cc01f58fcdf89705000601c6016fb5d1fcb905000501c10133ffb7a98105006501bc01270a8303001a03ae01f5011285024383a2a7eea50a8326bb098616abe0e2cfb70db3eda1c9a1068bf7bde78f04bbf9e0c38b0283fd94cd85019bfea5fb8351dac4d2dd2591f0d49316a4a9ffa507b6e3aab70786abaee506dbf8cec902ace3e4f7029ed2efc301b4bbefe15283f8cf3c93facb1babfdc510b3fec30898a7e103f3ffd3029df3c963fff75fa6c31e93831e80fd128bb5089cbb0683e702dee901d2bf68cb328f1cc3220a8301a2001a03ae01fa0103000009191802160a04070201161009010c0403010203141a000703a40123ab020004001201d80109cfabd8b6d906000c01d201039ab99dbcf306000701cc01f6a2aba4c505000601c6016ff8aaf9ab05000501c101349ec79f8305006501bc01270a8903001a03b701aa0111db0243abb1eafeef0a8926c1098616b990ceaaa50dbbf0aeffe3068fcaacd1ad04bed08fd5a1028598e49b8f019cdbd5dd89528bb98c9725a88ea8b916b1d5b1ef07bb9cbba5078ac7c0af06dffbafdb02ae97eae5029ffebac901b5a7f3a352b585ed3cb7fbe11bbcaccf10bde7c9089d9ba303f6aaf9029f9edb64bbe55fdfc91ea5891e80fd12969f08a1b10687b502e0bb01d3bd68cb32ad1cc3220a8901a2001a03b101d5010400001d492705160305040e050a10000a17a7010601ec0116bdcb9cf39f06000601e60109d1a09ed5fb06000c01e001039b8adfc7a906000701da01f6d39fddff05000601d401708ec8cdd105000501cf0134a8f79bd905001901ca010503a0010a01c5010503a0010501c00101ad87e5ad05000503a0013d01b6012b01001b01b60123910111cb0243b8e1d6d9dd0a8b26c309860dbec6de91f90690e5fc9fb704bfc29fb0d30285ccd48abd019cfae5d38b529bdff4d525afc2ef9b16b68ec2dd07bcda969f078bfbc69d06e1a6fae102aed3ecdf02a0b7d3cb01b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb089eecb903f78edb029fd7e164cfdf5ff2cb1eab8b1e80fd1299ed08a3830688cf02e18101d3e768cb32b71cc3210a8b019d001a03d001c80103000022cb0200090006029c0116cafb88ce8d06000602960109d6fdf1b3e106000c029001039cffa5e6cb060007028a01f7e5fd8aad05000602840170d1a1cac305000501ff0134c88791db05001901fa010506fa010a01f5010506fa010501f00101adeedf9705000706fa01a7faa17c989fb57aa38fd152f6c2954f83e5b94de7e7853ce7fda939fa9fdd3987edd92bb7fe8b27003501c501330a9103001a039f01ca01070103020a0116021d10011806010101100543e0f199eaa70a9126c909860dc6c9ebc8bb0694b8eb89d504c298cec2e90286e8a3d8c7019dd895b59152ccd4ae8f25c5e0c3c116c3b9f5a707c193a78d079097d7e706e5a9dbf302b087f2cd02a1e39ed101b6b7f7fb52f6c2953ce7fda91bd2968710caf3d108a3dffb03f9ba8102a182f3658bcd60abd11ebd911e80fd12a4d708a7f9068c9d02e2d301d4e568cb32d51cc3210a9101ab001a039001a50104000001070081229d02000d000601d80116d3f0a5e08106000601d20109dae6fdf2a506000c01cc01039ea2a9fbb706000701c601f8c7e5fda105000601c00170fddcf38f05000501bb0134dce78b8705006501b601270a9503001a03d3019c01119b0243fbd0f1a0830a9526cd09860dcbf6c9ece70696f08aa5e904c3fcedf9cd0287d083b7a3019e96b5a19552eda1ff8b25d4c9d18516ccac978307c48edd810792ffe3c306e880f1ff02b0fff6c102a2d5d0d501b6fffaa75397a0a93cfffe8d1bdd8ae310d1b9d508a782a703fb81c502a1f4ff65b3c160d1d51ec9951e80fd12abf308ab9d068ed102e3df01d5b968cb32e91cc3210a95019c001a03e3018e0104000014060104031a181412071b16010d07061016000909f80122870200040006029a0116d8aaf4a8fb06000602940109dcdbc491c706000c028e01039ef3ec85ed060007028801f8f8dab6db0500060282017193fac7b505000501fd0134e79787dd05001401f80106e9acbd8505000503c9010a01ee010509f8010501e90101aed5d98101ab97c98b0182f58f877ce1e4937aa38fd153a7cfb34fb2cbaf4de7e7853d8bfebf3a9cc8ab2b003501c6013101001b01c60122860102030405020904020110520b010206080210020608011605448980dcfaf10a9726cf09860dceccf8fefd06988bd9f3f304c4eefdd4ff028883f3a6d1019eb5c5979752fdc8e7c925dbfe97e716d0e5a7f107c5ccb7fb0794b3e9b102b1bbf8bb02a38ee9d701b7a3fbbd6d000501db018bfebf1be2c59110d4dcd708a8d3bd03fbe5a702a2ae8565c7bb60e4d71ecf971e80fd12afc108acef06809902e4a52f000501db0132f31cc3200a9707001901db0111830104000021db02000a000601dd0116e1a091baef06000601d70109e0c4d0d08b06000c01d10103a096f09ad906000701cb01f9dac3a9cf05000601c50171c0b5f08105000501c00134fbf7818905001401bb0106ec83d39105000506af014c01b1012801001b01b10121da0110f10244a3e0b4b0cd0a9b26d309860dd3f9d7a3a9069ac2f9908704c6d39d8be30288ebd385ad019ef3e5839b539e96b8c525eae7a5ab16d9d7c9cd07c8c7edef07979bf58d02b2b3fcaf02a4819bdb01b7ebfde958000501d601a3ffa31bedb9ed10dba2db08abf5e903fdaceb02a3a09165efaf618adb1edb9b1e80fd12b6dd08b09306809902e5b101d1c168cb33871cc3200a9b3b001a038701ed0104000020dd020009000601d80116fbffe8f0cb06000601d20109ebfff68bd706000c01cc0103a3fffcd99d06000701c601fbfffe82ab05000601c00172c5e7e9e505000501bb0135ba96ed8d05001401b60106f48995b505004c01b101270aa703001a03ad01dc0110b30244f3ffbad1e10aa726df09860de3fff290ad06a1e8d6e4c304cbfffbb08f028ba2f2a1c101a0aec4c7a753ffffabb92697a2cdf716f4aeaee107d1ba8fcb079fd498a102b59c888b02a6d8b1e701b9c484ed57000501fc01ec81cf1c8e988110eef4e708b5dced048283b702a5f6b566e78b61fce71effa71e80fd12ccb10ca0e50699bb02e8d501d8b36ddf33c31cc3200aa73b001a03ad01ae010400001c0401191502020130150313050c020601041218000903980120c9020004000601e2011780bab7b9c506000601dc0109edf4bcaaf906000c01d60103a4d1bee3d306000701d001fcb0f2bbe505000601ca0172dc85be8b05000501c50135c4c6e9e305001401c00106f5b4e0bb06d7f5edb70a000a01b601029da7a4bd05004201b1012901001b01b10120c80110a7024581afa6accf0aa926e109860de6d6a1a2c306a384a6b2cd04ccf28b8bc1028bd6e290ef01a0cdd4bda95490a693f7269ed794d916f8e7bfcf07d2f7eac507a1889e8f02b5d88a8502a791cae901b9e886837aa38fd13df882811c93d2af10f297e908b7ae830482e79902a6afbb66fb85628fe91f85a91e80fd12cfff0ca0e5069ad502e99b01d8dd6ddf33cd1cc3200aa909fd09c10983038101e701a5694d372321150f0b070503011310a4010401b5001f0101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,2,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 324 0x10f70200052101f3020b0d0f210c090201062a0d0601031000057a01f10100052101ef0100053a01eb02100c1004180f1a0601171d0903060201100510e91600051901df0208040106051410010b43190412030e0510dd1400052501cf0100050601c90201000010c102040d071205011104030f21161a190e0510bf1a00051b01ab02640c31041a0116011910070401131000053601a90100051b01a9021b020b0e041a042504010101181c0c09100510a71600051b019702710300054d0118140418110d10010101100510950203000010951400050601fd0100050601f50100051f01ed02114e16020118090f03010f0203010e050feb1400052101e70100052101e3020f3607100811071701170103010d070110050fe1020300000fe1020100000fdd0203290403100136011305030e0203010210050fdb02033900430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,2,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block27 (.nil))
      36 262 0x12e90200050601e50100052301d3020301100804101c110403060a0404180d0a02120512cf1800052301c30100054001b9022410080c0c04041e0302040118180d010803120512b51800051d01ad02100c2020100e04040214040e090102120401120512ab0203000012a30201000012832400050601f90100051e01f3021202082c270918130302020b02010405100502000011ef1900053a01dd020e03301503121e160212040101010e0511db1400051b01cd0211010501181810011503030201012d1c100511cb1600052101bb0100052101af0213070407091c140417010e0a180c0c01100511ad0203000011970201000011830201000010fb02012a00450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,2,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block28 (.nil))
      36 385 0x15c30213031c020e1607051502310216010e0515c11500051701b702090828060c052001300214030c0515b512000517018f0212022204141106141d0d0b010c05158b020300001583020701090c032f0174041a1a0c08030e0515810201061107431c190b0201070201010e0514ff0205000014f302140621030c18132d1203010307010e0514ef5700051d01ed0100051d01e3022e1a02040d0601180a1d09010c0514e11200052101d30201000014cd020813170614042b011503180606010b01100514c91c00051b01bd020602012808100c120204390702010101100514b90203000014a3020c040a1404071118301a0a02030401010101120514a1020b021c44041413070b0902010c0504000013f3023f04010404121a0414182d030d080202100513ef5c00051901e5021d051a2f120403072405120303010e0513e31400051901db02054c14040414130104020a0204070e0513d90203000013d71a00050601a301000506019901000506019502010000138102010900450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,2,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block29 (.nil))
      36 395 0x19b90203021a0a2a0d031c1802020802040502100519b5020d0108041819012010300d0109020e0519b302050000192f000501990119910200050601d90100052001ab020c0604041a070f0218170112041a020b0408121500051a01a3020100001891020203020101321264470712010c0502000018890204061206090f1815010212021c0e03010601120518873200051901f70278241014040d02171e020e0204030e0517f51400051d01df020e051a010204130104071e06011404181405120517dd0203000017af0201000017810212021503182d1402050c0c020b040701100502000016e33c00050601b90201000016a5021a0218041301040f1604023d1400051901a30203000016970213060a1115032e020810180c0c010e0516950209060a10240c160107121a0b0b010e0504000016830201000015e902060b06131e18140301171f0e04010e0515e70207020e22160254200103221b01090101100515e50205000015dd0203030102130302180e080260040e36031501120515d902037d00450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1277,2,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block30 (.nil))
      35 2207 0x22a902000a9526cd098601e1b7d4e1d8f74b92c6f5f2fd47a8c4e3f3b743fbd0f1a08317e2eca1a6bd16d3f0a5e0810ea1dac7978b06bdeefdb98504e0c8ed87d90294cfd4bdd701a5fccca58152eda1ff8b27c29eadb116ccac978307f3d2efbd07c48edd8102b0fff6c16b000601cb01b6fffaa75397a0a93cfffe8d1bdd8ae310d1b9d508a782a703fb81c502a1f4ff65b3c160d1d51ec9951e80fd12abf308ab9d068ed102e3df01d5b968cb32e91cc3260a9544001a01cb01a801000607fa019726cf098601e1e482def2ad4ba1abcaa68f47b6c982aded17e7c380e4cf16d8aaf4a8fb0ea4c1e6efc92a000701cb01e1c0ccfac30295868bdacd01a69da0cffb52fdc8e7c927ca81d68b16d0e5a7f107f599f7cf07c5ccb7fb02b1bbf8bb2f000701cb01a3fbbd03000501cb018bfebf1be2c59110d4dcd70b000501cb01fbe5a702a2ae8565c7bb60e4d71ecf971e80fd12afc108acef06809902e4a51f000501cb0132f31cc3250a9707001901cb01229102000601cb019b26d3098601e2bcded9a5994bbef4f38cb347d2d1bfa2d917f0f0bfe0f316e1a091baef0eaa90a6a0c52a000701cb01e3b08ce0970295f2fa94b901a6dec9a5ef539e96b8c527d9c8a7bf16d9d7c9cd07f8a887f307c8c7edef02b2b3fcaf2f000601cb01b7ebfde904000501cb01a3ffa31bedb9ed10dba2db08c6ece303fdaceb02aacc9b65efaf63c4891edb9b1e80fd12b6dd08b09306809902e5b101d1c168cb33871cc3250a9b3b001901cb0121e502000601cb01a726df098601e4c6f2c8bddd4c97d0edbf9f48a6eaf6819d188cf8fcd5df16fbffe8f0cb0ebafbe4b3b92a000701cb01e8fecc91930298b9c5c1fd01a8a2c3a7cb53ffffabb928889c9bdb16f4aeaee10881d2b8df07d1ba8fcb02b59c888b2f000701cb01c484ed03000501cb01ec81cf1c8e988110eef4e70b000601cb0183b702000501cb01e78b63c4891effa71e80fd12ccb10ca0e50699bb02e8d501d8b36ddf33c31cc3250aa723001a01cb01e701000604e401a926e1098601e4f3a0c5d7934ca6b5c1f2b148b4ef94bbd31891cfdc93f11780bab7b9c50ebde3848bf72a000701ce01e9f6ac83fd0298effcdef301a8c397d2c55490a693f7288fffc4b516f8e7bfcf088399c0f107d2f7eac502b5d88a852f000601ce01b9e886837aa38fd13df882811c93d2af10f297e914000501ce0182e79902aacc9b66fb8563c4891f85a91e80fd12cfff0ca0e5069ad502e99b01d8dd6ddf33cd1cc3250aa92b001a01ce01d301010000209902000aaf26e7098601e5f8aabda3b54cd2e3bf8be748defbefeaf5189fd3facea7178deaa394b30ec698e395b134000701cb01ecddcbdcbb029a93a2b5d501a9a594d3b354c19acdb128a7a9bec3178692f2990887eed9a707d7b0fbb302b78c8ff302abafdf8901bad489c57aa38fd13e9c83971ca481b910fc80ef08c6ece3048592bf02aacc9b67b6f363c4891f97af1e80fd12dae90ca0e5069ea302eaed01d9db6ddf33eb1cc3250aaf79001901cb01209801020000000ad12789098601ebeab88dd3cb4ece92d9f1994acdc3f5cc8b18ef96d1eed917d9cedaeccd0ef5f3fdf5cf32000701cb01fcd1a9fcc502a1b0cda1ab01add0aeadcd56d6aebdcf29abc1f2bd17d1de90e708a2a6e3d907f0ca85cd02bf88b18d02b089bf9101bfb89dbb7aa38fd13fe889e91d80e1c711b3d49108d885bb0492b2c102afa4b36a8a8d658c911ffdd11e80fd13989764000701cc01f49302000601cc01951df7250ad106001a01cc01ef01010000000ad7278f098601ecefc2859fed4efac0d78acf4af7d0d0fbad18fd9af0a98f17e6fec6c7bb0efea9dcff8931000601cf0104ffb8c9d58302a2d3f2f88d01aeb2abaebb5787a2f78929c2ebeccb17df89c3b108a6fbfc8f07f58396bb02c0bcb6fb02b1b58a9701c0a4a0fd3a000601cf018c8aff1d9190d111bdbd9708dcf8fd0494dde702b0cfc56ac5fb65c597208fd71e80fd13a38126000701cf01f5e502000601cf01b31df7250ad706001a01cf01c1010100001d9502000add2795098601edf4cbfcec8f4fa6eed4a4854ba1ddacaacf198b9f8ee3c517f4aeb2a2a90f86dfbc88c334000701cf01829fe9adc102a3f798ceef01af94a8afa957b897b0c329da95e6d917ecb4f5fb08abd194c507f9bca7a902c1f0bce902b2e0d59d01c190a4bf39000601cf01b08c951da1bfdb11c7a69d08e1ecbf0497898d02b1fad76b81e965fe9d20a1dd1e80fd13adeb26000701cf01f7b702000601cf01d11df7250add06001901cf011d94010200001cdb02000ae5279d098601efa683f1d1e74fe281a5f0cd4bd9eea694a7199dfa8cdc8d188698ecc6910f91fcbaeabb35000701e60185fee8f8e902a5d0f5c2c701b096f9db9157f9b2d2bb29f9a389c117fe99b9b308b1edb58d07ffb3939102c3e0c4d102b4c5b9a501c2a0a99739000501e60140e08ddd1db7a99311d4b2a508e8b197049a989502b3deef6bd1d166caa520b9e51e80fd13bca327000601e60102f9cf03000501e60135f91df7250ae507001901e6011cda010200001be1021208023e0a14040b320a01010c051bdb020300001ba302000b8127b9098601f49387cab5db51b182c3bcc94d9ea9d0c69b19dfb8c5c28918c4cdb8c3bd0fb9a1f6c19f09c3f0b2fb8d05938ba7c0b502abcafad7bb01b3e096b4bd59ddd2899f2ae691c3ad18bcb9a5b708c7d0a7890894938cbd02caa8dffd02bae697c101c698b9cb0180a6dfcd428893991e83da9712829cc108ffa1cb04a58cf102b9fdc36de8fd68d4c1218e811e80fd13eee70ca0e50680990381a301d1c16ddf37851df7250b8109fd09c10983038101e701a5694d372321150f0b07050301131ba2010200001acf01ee00050601b9020100001aad020716300204130118081011080c051aab020300001a97021a0301170717290503071114060a070610051a933300051b01f702080c041601322a0614040c0101040601100519f10203000019cd020a0202031204024503021630181202045a07120519c702033500450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1277,1,true⟩],1869,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 330 0x10f70200051f01f502010b010c0804180c0b19390701080e0510f11400051f01ef0100053801ed0213241d140b0d2b0e0105010502020e0510e91400051901df020a0160150448070c052f1c1104010e0510dd1400052701cf0100050601c90201000010c1021701030d0c150201154902030e030401100510bf1c00051701ab021401020104042532191805140c0510a91200051901a9020808041a1e0410041818180315010e0510a71400051d0197020b0606050c1b050b0a031503300b08010401120510950203000010951e00050601fd0100050601f70100052301ed02201130071104031701130504050902031200054a01eb0100052701e70100052701e3020b0d0b010c1502011104141e1801030e02010201010116050fe1020300000fe1020100000fdd020f08050c051f0c21032f01030e030201010112050fdb02034100430101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1277,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block32 (.nil))
      36 296 0x12e90200050601e50100052301d302130d1830060c0201032b0504050b01010102120512cf1800052301c30100053c01b9026b0b1a110712061401031701040f0e0d0201120512b51800051901ad0266090201010b2501030d020302020e0512ab0203000012a30201000012832000050601f90100056d01f3021202040a0204082a173a060205090e0502000011f1021c2d030a051e0101012f01040c060102100511ef2c00051f01dd0211070c0c1502010f16090101300a070302010101140511db1a00051701cd023221111814040102090704030c0511cb1200051f01bb0100051f01af02660b062e02050c031b01190b0d190e0511ad02030000119702010000118502140b010804151b230705191701010e0511830203000010fd02013b00450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1277,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block33 (.nil))
      36 404 0x15c5021301240804040f05150201330d060102100515c11700051b01b9021a02180a0e18110402181603030e0701100515b516000515018f020c0f361a250d09040b010a05158b0203000015830213041a1e0c081d1008180208050a0e051581022f190e0901180b0d040c0701180207010e01120514ff0205000014f3020b22040c0b0f06152c0f050708010e0514ef5900051f01ed0100051f01e3020b1e0f052c010714130f080303010e0514e11400052101d30201000014cd020b0b1406172a04023109010602031600053701c90100051b01bd020d0403181c0a1c05170d0c0109070801100514b90203000014a3020194100315130206071218030904050301100514a102120b28060401141b18190207030d0e0504000013f3021405031a0d2104111f08021707010701100513ef5d00051d01e5020a1004080f01180b0c0104101c0208090501120513e31800051d01dd021204222c0414030115030b0d030807020401120513d90203000013d71e00050601a301000506019b01000506019702010000138102010900450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1277,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block34 (.nil))
      36 388 0x19b9020f0b1812060c05030103161d0d010701100519b5020b0c0118181104031517060703040504100519b3020500001931000501930119910200050601d90100051e01ab024001010612060a2618181802070c0301101300052001a3020100001891020b01061c0d0c0e0b2c011b020707020303011205020000188902411f10081e121818060b030103010e0518873400051b01f902070c0914131c1801130518020f020501100517f51600051501df020107240c0c0b010d42120a0517dd0203000017af0201000017810207172a0b020f0702181a070906010e0502000016e33200050601b90201000016a50206041b5e41213d0a011305010c0516a3020300001697020b0317140517052c0208080401020e051695021a0c0b190b0a021503010d0b030601060207120504000016830201000015e9020c021107182d0e08011b010216010e0515e7020101200110027216040218141a030e0515e50205000015dd020c0e06040c140c184809010502050201100515d90203019400450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1277,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block35 (.nil))
      35 2742 0xa9526cd098602e689908bc0c501d6ebf086f3c347ced082a6c143fbd0f1a08316d3f0a5e08115cbd093f8950dcbf6c9ec320008159001c3fcedf9cd0287d083b7a3019e96b5a19552eda1ff8b25d4c9d18516ccac978307c48edd810796e8b99502b0fff6c102a2d5d0d501b6fffaa774c3e0a53cfffe8d1bdd8ae310d1b9d508a782a703fb81c502a1f4ff65b3c160d1d51ec9951e80fd12abf308ab9d068ed102e3df01d5b968cb32e91cc3260a9579001a01d501a901010000229302000a9726cf098602e6cfcae0aaa701d79693a099b147dcdbe088bb448980dcfaf116d8aaf4a8fb15cfeffae4970dceccf8fefd3b000701d501c4eefdd4ff028883f3a6d1019eb5c5979752fdc8e7c925dbfe97e716d0e5a7f107c5ccb7fb07989d9f9702b1bbf8bb02a38ee9d701b7a3fbbd39000501d5018bfebf1be2c59110d4dcd708a8d3bd03fbe5a702a2ae8565c7bb60e4d71ecf971e80fd12afc108acef06809902e4a52f000501d50132f31cc3260a9707001901d50122920102000021e702000a9b26d3098602e7dcc089fdeb01d7ead9d2e58d47f8f39bccaf44a3e0b4b0cd16e1a091baef15d8afc8bc9b0dd3f9d7a3a93c000701d501c6d39d8be30288ebd385ad019ef3e5839b539e96b8c525eae7a5ab16d9d7c9cd07c8c7edef079b86eb9b02b2b3fcaf02a4819bdb01b7ebfde939000501d501a3ffa31bedb9ed10dba2db08abf5e903fdaceb02a3a09165efaf618adb1edb9b1e80fd12b6dd08b09306809902e5b101d1c168cb33871cc3260a9b3b001901d50121e602000501d501e902000aa726df098602eb83a086f8b701d9e8aceac8a148cdb9ce988b44f3ffbad1e116fbffe8f0cb15f1eeb1c4a70de3fff290ad35000701d501cbfffbb08f028ba2f2a1c101a0aec4c7a753ffffabb92697a2cdf716f4aeaee107d1ba8fcb07a3c3cfa702b59c888b02a6d8b1e701b9c484ed39000501d501ec81cf1c8e988110eef4e708b5dced048283b702a5f6b566e78b61fce71effa71e80fd12ccb10ca0e50699bb02e8d501d8b36ddf33c31cc3260aa73b001a01d501e80102000020d502000aa926e1098602ebc9dadbe29901da92d083ee8f48dbc5abfa854581afa6accf1780bab7b9c515f68e98b0a90de6d6a1a2c33b000701d201ccf28b8bc1028bd6e290ef01a0cdd4bda95490a693f7269ed794d916f8e7bfcf07d2f7eac507a4f8b5a902b5d88a8502a791cae901b9e886837aa38fd13df882811c93d2af10f297e908b7ae830482e79902a6afbb66fb85628fe91f85a91e80fd12cfff0ca0e5069ad502e99b01d8dd6ddf33cd1cc3260aa979001a01d201d401000604ee01af26e7098602ed9d8ada9fbf01db91b9cfdfd94985e8c59ff345a9bee9bd99178deaa394b31682edccf4af0deed9aed98531000701ce01cfc8ba9dd7028cf2b1def901a1ab849faf54c19acdb126b4f4e8ff178692f29907d7b0fbb307a996e7af02b78c8ff302a8bd95ef01bad489c57aa38fd13e9c83971ca481b910fc80ef08bca1c5048592bf02a7dacd67b6f362c8ef1f97af1e80fd12dae90ca0e5069ea302eaed01d9db6ddf33eb1cc3260aaf79001901ce012099010100001df102000ad12789098601e0e08ffde3a74af5afffa18d478cec90c5e717d9cedaeccd16cb8aa1a0d10e9c95d08dfb35000701ce01dedcc5afa90293e49fc48701a5bc92f5d156d6aebdcf27b2f29c8117d1de90e707f0ca85cd07c198add102bf88b18d02b089bf9101bfb89dbb7aa38fd13fe889e91d80e1c711b3d49108d885bb0492b2c102afa4b36a8a8d658c911ffdd11e80fd13989764000701ce01f49302000601ce01951df7250ad106001a01ce01f0010200001dc302000ad7278f098601e1def9c9d4f14b9fd398c6fb47b4fbd3d6b117e6fec6c7bb16d7e9d5e4d70ea498ddc4bd34000701cb01e1b2f4c1bf0294ffef929101a699c2d7d75787a2f78927c98ff0a717df89c3b107f58396bb07c5b6dfd702c0bcb6fb02b1b58a9701c0a4a0fd39000501cb018c8aff1d9190d111bdbd9708dcf8fd0494dde702b0cfc56ac5fb65c597208fd71e80fd13a38126000701cb01f5e502000601cb01b31df7250ad706001a01cb01c201020000000add2795098601e2dde395c6bb4bc9f6b1ece947dd8b96e6fb17f4aeb2a2a916e4c98aa8dd0eac9beafaff31000701cb01e489a3d3d502969bbee09b01a6f6f2b9dd57b897b0c327dfadc4cd17ecb4f5fb07f9bca7a907c9d591dd02c1f0bce902b2e0d59d01c190a4bf39000501cb01b08c951da1bfdb11c7a69d08e1ecbf0497898d02b1fad76b81e965fe9d20a1dd1e80fd13adeb26000701cb01f7b702000601cb01d11df7250add06001901cb011d9502000601cb01e5279d098601e486effaddf34c82a5a8f4d14892cac5d2b3188698ecc69116f5c8a5d8e50eb6f5a7c3d72a000701cb01e7d1e2c19d0297eafe9dd301a7f3b291e557f9b2d2bb27fcffdfd517fe99b9b307ffb3939107cfa8a9e502c3e0c4d102b4c5b9a501c2a0a9977aa38fd140e08ddd1db7a99311d4b2a508e8b197049a989502b3deef6bd1d166caa520b9e51e80fd13bca364000701cb01f9cf02000501cb0135f91df7250ae507001901cb011cdb01010000000af727af098601e783acdeb2d14d818ef4e69b498af98f849118aea8afd6db179be6c3a4f70ecefecfe79d32000701ce01efd4eff7df029bbded87f101aa8bc1b7f7598c8ffee928bfd8dcc718a69bd191088cdec5db07dc83bff702c7fcd69b02b8c89ab701c4e4b3dd7aa38fd141cc919f1de8b6b111f1edb708f78bdd04a19a8702b7e0a56d859b67f5b720eff71e80fd13dce164000601ce0102fec503000501ce0136d31df7250af707001a01ce01e1010100001ba302000b8127b9098601e8d6dcdceff74dc7c9c9cffd49cde8a9cab718c4cdb8c3bd17b185c5c1810edcaebbc28b34000701d101f48fbec0d9029dc19cb4d701aba791868159ddd2899f28e4dfbeb118bcb9a5b70894938cbd07e38bbe8102caa8dffd02bae697c101c698b9cb39000501d1018893991e83da9712829cc109b882df0f000501d101b9fdc36de8fd68d4c1218e811e80fd13eee712000701d10181a302000601d101851df7250b8106001901d1011ba2020005039f01cf02010000000b9327cb098601ebd399c0c4d54ec6b395c1c74ac696f2fc9518ecdcfbd48717d7a3e38d930ef4b7e3e5d131000701ce01fc92cbf79b02a1948b9ef501adbfa0ac935af0afb5cd16000601ce01e4bbbd9508a1bebf8707efe6d49302cec4f1c702bee8f8d301c8dcc4917aa38fd142f496db1eb4e7b5129fd7d309c7ba8d31000501ce01bdfef96f9cc769ffd321c4931e80fd148fa512000801ce019901000601ce01df1df7250b9306001a01ce01b9010100001aaf02000b9527cd098601ebfdbcd9eac34ed4bef3a3c14ad3c6ded78318f197ca9d8117dbc3c9f9950ef78e92f7e7098ac7f7d19104fd84dbd2cd02a1c7fb8ea301addeb0a2955b80d69e8b31a98896eb18e8f4ce8308a2fc9a8107f19bba9502cf80f3c102bfa291d501c980c5a77aa38fd14380978d1ebaa1e312a2fad509c995cb04f8e58702beb7ff6fb0c16a92d521ca951e80fd1492f30ca0e50680990386df01d1c16ddf37e91df7250b9509fd09c10983038101e701a5694d372321150f0b07050301131aae010200001a9702020202111a051101062f011805050607010112051a9301ec00051901f70218172f0f08020104200c02070f010e0519f10203000019cd021208042507052e02011810080207010b0301120519c702033300450101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block26 (.cons rankEight1155Head1217component_15Block31 (.cons rankEight1155Head1217component_15Block36 (.nil))))
      12 1899 0x24b902000808c10102e0828ae6b58f01d39aecf0d38946b3cefaf18314000608c0013fd6d6f9fbfd06000608c001159cf2a8d3ff06003313880187a3d6ff04000f11d10174c3e0a504005611d1010503ac010708bd0102e18f809088d301d3efb3a39ee546cfe6b6b4f714000608bc013ff095e3848906000608bc0115a5b1f6ac830db3eda1c9a1068bf7bde78f04bbf9e0c38b0283fd94cd85019bfea5fb8324000508b6012591f0d49305000508b6010508bb01078a8da38305000608b6019ed2efc304000508b60174c3e0a504003908b6012701001c08b601830101000023b907000908b601d4ee9cef90af46fa89cfdae50c000608bc014096b480d09b06000608bc0115b291aaf0890dbbf0aeffe3068fcaacd1ad04bed08fd5a1028598e49b8f019cdbd5dd8924000508b60125a88ea8b905000508b6010508bb01078eabd58905000608b6019ffebac904000508b60174c3e0a504005608b601b80102000005000708b90102e3a8eae3afdb01d598c088b69d478895adbcdf14000608b80140a393b594a106000608b80115b6b191dc8b0dbec6de91f90690e5fc9fb704bfc29fb0d30285ccd48abd019cfae5d38b24000508b20125afc2ef9b05000508b2010508b701078fe0bb8b05000608b201a0b7d3cb04000508b20174c3e0a504003908b2012701001c08b2019f0101000005000708b50102e4fc9ae1ed8101d697a9d4a7e747b2b8c6e2cd14000608b4010608ba0115c390c6a0910dc6c9ebc8bb098ac7f7d19104c298cec2e90286e8a3d8c7019dd895b59124000508b40125c5e0c3c105000508b4010508b9010793feed9105000608b401a1e39ed104000508b40174c3e0a504005608b401d7010103001208b40124b70203000709950101ddcfdb80c1a549eff3d5c0b7468e9694f0e51300060ace0117afb286faf706000608f6010e82eaeac9e106afeadefecf04d6a3ce98cb028ff8f4ffc501a395acccc31e0005098d0126ecd9edd3050006099201e2c595f7040005098d01050997010501d401420997012601001c0997010503a801248302000a8326bb098601dea8b6faf4914a8dbcfea6db46aa9ed1e5d14383a2a7eea517b8dfc5f79b16abe0e2cfb70e88b9a9fadd06b2b1aaac9304d8938dfe9f0290e5e3b9b101a3d6d5a2b751dac4d2dd26fca0bf8716a4a9ffa507e5d3a69b07b6e3aab702ace3e4f76b000601d401b4bbefe15283f8cf3c93facb1babfdc510b3fec30898a7e103f3ffd3029df3c963fff75fa6c31e93831e80fd128bb5089cbb0683e702dee901d2bf68cb328f1cc3260a8344001a07c3018201000501d401b702000a8926c1098601dfadc0f2c0b34ab9eafbc09146d4abad94f343abb1eafeef17c6e3e4b1d116b990ceaaa50e90ef89849706b69b9bb0b904dafaadd6dd02928989909301a4b8d2a3a5528bb98c972793cab99516b1d5b1ef07eaa8bed107bb9cbba502ae97eae56a000701d401a7f3a352b585ed3cb7fbe11bbcaccf10bde7c9089d9ba303f6aaf9029f9edb64bbe55fdfc91ea5891e80fd12969f08a1b10687b502e0bb01d3bd68cb32ad1cc3260a8943001a01d401b601020000239f02000a8b26c3098601dfd9eeefd9e94ac8cfcff3a346e2afcbcfa943b8e1d6d9dd17cbbac3efe316bdcb9cf39f0e93d6a8dcd506b7bec1879b04dbf28dc9c70292bfc0ad8901a4d9a6ce9f529bdff4d5279bade1ef16b68ec2dd07ebefc6e307bcda969f02aed3ecdf70000601d401b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb089eecb903f78edb029fd7e164cfdf5ff2cb1eab8b1e80fd1299ed08a3830688cf02e18101d3e768cb32b71cc3260a8b44001901d401239e0102000022d702000a9126c9098601e0def8e7a68b4af4fdcd8cd9478cbca6fecb43e0f199eaa717d9bee2aa9916cafb88ce8d0e9c8c87e68f06bba8b28bc104ded9ada2850293e2e683eb01a5bba3cf8d52ccd4ae8f27b2d7dbfd16c3b9f5a707f0c4df9907c193a78d02b087f2cd02abafdf8901b6b7f7fb52f6c2953ce7fda91bd2968710caf3d108a3dffb03f9ba8102a182f3658bcd60abd11ebd911e80fd12a4d708a7f9068c9d02e2d301d4e568cb32d51cc3260a9101bb001902c70122d601020000000008000e65010702025905045e031a1548030c060203100000001a131d6f040202012f0a0603010203011025000732011802040402181503020c181d05151804101100051a01040301194357050202020201134c01020c090101141500060101080394011201d80109c5e4f99aaf06000c01d2010397a1d388e506000701cc01f4ade585a305000601c6016f8996d3ed05000501c10133ead7afd505006501bc012701001b01bc0124a901129d0242e8c2d0b8c909ff26b7098616a2ebc5bdc30daec0c3a4f50689c09ecafb04ba95c18ca7028395b4eea9019bc0868eff51b9f781e1258387c6cf169bb7ddc907b3e7f4c30783c3a38906d9a1b8bd02abebe183029de0bdbf01b3f3edb551e39abb3bfbf9e71ba188e910adb8bf089585b503f2b88f029d81bd63d8835f80bf1e86ff1e80fd1284990899970681b302dddd01d1eb68cb31fb1cc32209ff09fd09c10983038101e701a5694d372321150f0b07050301131294010301c000070101000100
      (by decide) ⟨639, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1915,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1840 0x10db02000f8b2bb109860985a78cd78106d0d8b3fbc50381e2aef2ab01e7bb82c4cd799ef591d3378e86d9bd2188b79c8b0b82e7ded90abaf7f4cb3b000701b301a7fc9903000701b301a3b59d59a1cc8507000d01b3018ed8af03000a01b301b1995dc2ab2db08b1dcaeb13b9970989cf11001101b3018b01001a01b301da010203000705e101d902000f8d2bb309860986c0c3c1c706d1c8f5e3a3038295c195ed01e7d9daa6db79aefec5853795adf0eb218ce8aa8d0b84a2e3af0abca9b5cd3a000601af01bee391ef04000601af01bfbce38b59adb6e308000d01af018fe28903000901af0194c4ef5dc2ab2db68d1dcaeb13bbe1098ae912001101af018d01001a01af01d801000501af01c502000f9d2bc3098609908bfa95f706d8cd84a1930385aed3b1fd01e9cf98b7cb7aafc9e09537cfe7abdb21aff19a9d0b8ffb88df0ac7b5bddd3a000701af01bcbf9f03000701af0187d1fb5a8c8cd307000d01af0198afd903000a01af01e29f5dc2ab2de69d1dcaeb13d0b10994b911001101af019d01001a01af01c401000509e701c302000f9f2bc509860991a5b180bd06d9bdc688f10385e1e5d5bf01e9edf099d97abfd393c737d78ec38921b4a2a89f0b91b68db50ac8e6fedf3a000601d001c2f7d4f504000601d001c1a0ffe95a97f7b108000d01d00199b9b303000901d00195f5f55dc2ab2dec9f1dcaeb13d2fb0995d312000f01d001200f9f03001a01d001c201020000091206061217140301190f1804040114000505db01020102082a1001781f180c0d0c0d000b05cb01b52bdb098606e39399fdfb038a94aedc9501ecbfb5d0f37bf0bac8ed38a7bdc48321e4bec2b50ba1bfc0e70ad887c9f530000601ad01c882c3a704000601ad01c3b7f8a35b9a8dbb08000d01ad01a5a49103000901ad0197cea75dc2ab2eaeb51dcaeb13efa909a2f112000a01ad019901000601ad01b501001a01ad01a9010100000107008110a302000fbb2be1098606e5e4dfb595038bade5c6db01ed9bbcf79d7ca0d6e38338bdb38a8d21f1d1ecbb0ba5f0cee90adc9c8cfb3e000601a601c9b484a904000701a6018481ed5bbdcdd507000d01a601a8c19f03000a01a60189a95dc2ab2ec0bb1dcaeb13f78709a6bf11000a01a6019d01000601a601bb01001a01a601a201020000000fc32be9098606e9a6e6d48d038cfaaed4e301ee969bffd57ce0fcb0cb38dacfe7c5228396a4c30babdce1c10ae1e2918337000601a601cba0db8104000601a601c4e9b9a55becf8cd08000d01a601ace88703000901a60198d8815dc2ab2ed8c31dcaeb1481af09aba712000a01a601d501000601a601c301001a01a6019901010000000fc92bef098606ebf8ac8ba7038e93e5bfa901eef2a3a5ff7d9198cae138f0c5adcf2290a9cec90bb08defc30ae5f6d48937000601cc01ccd29c8304000701cc01b5c2ef5c90b8e707000d01cc01b0859503000a01cc0193835dc2ab2eeac91dcaeb14898d09aef511000901cc016cff31971dc11f0fc909001a01cc0193010100006618091e140205120103013116030e0000000508280217010e0702011824050205011028000a06bf010fcd2bf30986038efa8a86ad01efafd2ea9b7db1abb1c538ff93dcab22998beacd0bb383f8ef0ae8d9d68d2b000601a301cdc8c7af04000601a301c5e89ecb5ca88ea308000d01a301b298c903000a01a301baaf5dc2ab2ef6cd1dcaeb148ea109b1a911000a01a3019b01000601a301cd01001a01a3018f01010000108d02000fcf2bf50986038fad9ca9ef01efceaacca97dc1b4e4f73986baf3d9229dbcf8cf0bb4befdc50aea8b978f34000701a30183dd8503000701a30181ccb95cb3f98107000d01a301b3a2a303000a01a301ce855dc2ab2efccf1dcaeb1490eb09b2c311000a01a301a901000601a301cf01001a01a3018c01000501a3018902000fd32bf90986039093c0f0f301f08bda90c57de1c7cbdb399589a2b522a69f94d30bb7b586f10aecee99932e0006019d01cefa88b1040006019d01c6b4a8955ccbcebd08000d019d01b5b5d7030009019d0199f5b15dc2ab2f88d31dcaeb1495ff09b4f712000a019d01c531971dc11e0fd308001a019d018801020000108102000fdb2c81098601f186b998fd7ea1ed99a339b2a5ffed22b7e3ccdb0bbda199c90af2b49d9b2e0006019d01d0e6df89040007019d0199dfcd5cfaf9b507000d019d01b9dcbf03000a019d01c4895dc2ab2fa0db1dcaeb14a0a709b9df110009019d016dfd020006019d01db010019019d011080020005019d01fb02000fe12c87098601f1e2c0bfa77ed289b3b939c89bc5f722c4f6f6e10bc1d2a7cb0af6c8e0a106cbedca8103d298a08b0299a4c3ab01c7e5e9975d9eb9cf38a0f3ef19c991e10fabf18708bcf9cd03d3cbd70298c781019aff8b5dc2ab2fb2e11dcaeb14a88509bdad05f5af02d8a101cec76ea731971dc11d0fe109eb09c10983038101e701a5694d372321150f0b07050301130ffa010200000ff10207020e05140b311c030110100405060210050201b200330101000100
      (by decide) ⟨957, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1789,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block38 (.nil))
      33 2476 0x12a902000dfd2aa309861edbb3c18fff12b6ebdaa39908b099d7ca970692a3f3b6b302e5b39d98dd01d6b8ab8eeb70a9d9d0f53387a8defb1ed198b8fd0a9b8892ff09d8bcecbd09af8bf9b7039dbef9bf038fd9a8bd01b19afd9b70e2cfd7398ce19b63000501bb018e8bb103000d01bb0189bcbf5dc2ab2a84fd1dcaeb1282910bbbc50680db02d8a101d1d31b000701bb010dfd02001a01bb01a801020000129502000e892aaf09861ef5e2f7b88312c6d4faeeb508b7b2a0c9bb0697c6fea4e702e7e68aede901d7f0b9dbbf718a9285a133b393eb8f1eebbf8d890aa3eaaf8309e0e5f2c909b791bbdb03a0a1fbc30392b0bec901b2b390af71c3b8fb39bde4af68000501bc019bf5ed03000d01bc018ab2c35dc2ab2aa9891dcaeb1291cd0bc5b10685ef02d8a101d3871b000801bc018901001a01bc01940100080d8501000e932ab909861f8bdfe4d9b112d3ecd682b708bdb1b2de99069bf9c7abbd02e9e5e69fb301d989f0c68571dac1869b33d7d7dff51f81b4d3930aab91c6b109e7ddb7d309bdebb2f903a2c9e7f10394cebbd301b3b1f5d5729490d939e6d1d560000501b501a7b99f03000d01b5018b94f15dc2ab2ac7931dcaeb129ebf0bcdcb12000701b501d49d02000601b501220e9303001901b501128302000505f801f102000e9f2ac5098612e3d5f6cdd308c4c9fbddbd06a19cd299f102ec98d3f4bf01dac1ff92d972baf9bac73483c2ec891f9bdba79f0ab3f3e2b509f086bddf09c5f0f59d03a5ace9f50397a5d1df01b4ca88e972f4f9fd3a97d4e95c000501b501b5a3db03000e01b5018af55dc2ab2aeb9f1dcaeb12adfb0bd7b711000701b501d5d102000801b5019f01001a01b501f001000508df01e502000ea72acd098612ee9c8caabb08c9afd787d506a4ded9b8e902ede59d82c701dbbcde9b9172fb9f888f34a0dfc9c11fad9fdfa70ab9dff58d09f5ccc1e709cb9fa1b503a799c0cd03998ab5e701b5afc0a173b5c0953ab8aca15c000501dc01bec08303000d01dc018cd9cd5dc2ab2b83a71dcaeb12b8a30bddff12000701dc01d6c902000801dc01a701001a01dc01e4010200002c05060225020127030603090c1200050eb7010b0c02172714100201180c0c10090e0f000a0fdf010eb72add09861383a8b7e48b08d2fb8ddc8506abe2e7f6d902f0feaf9ed701ddb29cac8173fbeaa39f34db9984b11fd0a8cfb70ac5b89abd0a80d8c9f73d000601b201aaf2edfd04000601b201b6faaf9170c5b907000a09f10189f5f903000d01b2018df6fd5dc2ab2bb3b71dcaeb12ccf30beb8f12000701b201d8b902000801b201b701001a01b201cb01010000000ec52aeb09861395e39de6c108dbad8dc5ef06b1f6b4cceb02f3e4af97a501df8982dae374ecac8afd358eaba7f31fef80b1c50acfd5bb970a8ab3918543000601b501ae9185d704000701b501abf09371b2d28d07000901b50199c2cb03000e01b50180d75dc2ab2bddc51dcaeb12def90bf6cd11000801b5018b01000801b501c501001a01b501b701000502e701af02000ecb2af10986139dd7ee8c8f08def9b285c106b4c7fa848502f4fde681eb01dfe58a818d759cc8a59335a4a0edfd1ffc93dbcb0ad486c9990a8ec7d48b40000601b201afc2c6d904000601b201b8f7f9dd71e1b807000a08bf01a09aa503000e01b201bbd95dc2ab2befcb1dcaeb12e6d70bfbc311000701b201dae502000801b201cb01001a01b201ae0100050bbf010ecf2af5098613a2faf8fac308e1ac9fdacd06b6a8fdd3c102f5e48ac8ef01e0a2b9c5a975bcdb8bf735b2ef9cd92084f5f7cf0ad6fcd2c50a91aad68f3d000701b501b8f28503000701b501aad5b97280d1a707000901b501a4d4e103000e01b501e3855dc2ab2bfbcf1dcaeb12ebeb0bfee711000801b501a101000801b501cf01001a01b501a90101000011a702000ed12af7098613a5ccbeb1dd08e2c5d6c59306b799bfbb9f02f6979cecb101e0c191a7b775cce4bfa935ba96b4872089a785d10ad8b7d79b0a92dc979146000601b501b0f487db04000701b501c483a772909df907000901b501a6f1ff03000d01b5018ff6db5dc2ab2c81d11dcaeb12eeb50c80b912000801b501bf01000801b501d101001a01b501a601000502ee01a102000ed52afb098613aaefc9a09108e4f8c49a9f06b8fac38adb02f6fdc1b3b501e0fec0ebd375ecf7a68d35c8e4e2e3209289a1d50adbade0c70a95bf999540000601b901b1eab38704000601b901b9f6df8372afb707000a05d801abacbb03000e01b9019e875dc2ab2c8dd51dcaeb12f3c90c83dd11000701b901dbfb02000801b901d501001a01b901a00102000001070081119f02000ed72afd098613adc18ed7ab08e691fb84e506b9eb84f2b902f7b0d3d6f701e19d98cde175fd80d9bf35d08bfa912096baafd70adce8e59d0a96f0da974a000601b501b2a5c8dd04000601b501ba908cf172bf83ef08000901b501adc9d903000d01b50190b1dd5dc2ab2c93d71dcaeb12f6930c85af12000701b501dc9902000801b501d701001a01b5019e01000501b5019102000ee12b87098613bad8e9ebad08ec918d99c306be9dcdf98f02f9b0af88c101e2b6cfb8a776cdafdab935f4cfeef720acaff5e10ae48ffccb0a9de89fa140000601b501b4cdb58b04000601b501bb8ef29757a98acf08000901b501b8dbef03000d01b50191948b5dc2ab2cb1e11dcaeb13838508f0ad12001101b501e101001a01b5019001020000118102000eed2b93098613cac28ab6c908f3a9d698e706c3c0d8e7c302fbe39cddcd01e3eede84fb77ade88ee536a0bafb8b20c6d6c9ed0aecf298cf0aa691a5ad46000601b501b7b0b78f04000701b501a785ab57f08b8307000901b501c68ba303000e01b5018a8f5dc2ab2cd5ed1dcaeb1392c108f7c911001101b501ed01001901b50111800102000010f902000ef32b99098613d2b6dadc9708f6f5fad8b906c6929e9edd02fcfcd3c89301e4cae5aba577de84a8fb36b6b0c19520d3e9f3f30af1a3a6d10aaaa5e8b347000601cb01b8e1f89104000601cb01bcf38ef55893cb9d08000901cb01cce2fd0884d9d907000901cb0192c5915dc2ab2ce7f31dcaeb139a9f08fb9712001101cb01f301001a01cb01f8010200001e0c010f180916010118120e10010e14000701ba0110f102000ef92b9f098613daabab81e508fac29f988b06c8e3e3d5f702fe968ab2d901e5a6ecd1cf788ea0c39136cca6879f20e0fd9df90af5d4b4d30aaebaabb906cbedca8103ba93b9930299a4c3ab01bdbf98bf58b78bb738a0f3ef19c991e110d3bad70885818503d3cbd70298c781019380935dc2ab2cf9f91dcaeb13a1fd08fee505f5af02d8a101cec76c9931971dc1210ef909eb09c10983038101e701a5694d372321150f0b070503011310f0010201b3003b0101000100
      (by decide) ⟨894, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block39 (.nil))
      31 2220 0x13e502000d9d29c309861d88b88ecfdf11b8a1d5c9b907f6d58fcff705e88b9cc39302d29cafeffd01caf7b6a9cb6aa696ae9530a8cffddb1cfee3989d09d4f6b2df0995f4bbdd08eedfe7970387a6e99f02fa9ff7dd56000601b801dc85b703001a01b8018c9f5dc2ab27e49d08000701b801ece502001101b8019d01001a01b801e401020000000da129c709861d919da0dd8b11bdc4e0b7ed07f987fda58305e9eca092cf02d382d4b78101cbb4e5ede76ac6a994f930b79eacb71d87c5b4a109d7ecbc8b0998d7bde108f1b6fda303889d94cb02fb92a9e158000501bc016afca8c304001a01bc01b3cb5dc2ab27f0a108000701bc01f08902001101bc01a101001a01bc01db01000a0c9e01a329c909861d95cfe9e3e111c096a5ef8707faa1b48fc905eadce1faad02d3b5e6dac301cbd3bdcff56ad6b2c8ab30bec5c3e51d8bf6c2a309d9a7c0e1099a88fee308f2e2c8a90388d8aaa102fbcbc2e301a8e2dbcd6b8cba895a00090c9e01abf18703000d01b80182c7a15dc2ab27f6a309000701b801f1db02001101b801a301001a01b801d70100060c9e01ad29d309861dabccd7858f11cdae8183890880a0c6a4a705ef8fab818302d5b5c28c8d01ccecf4babb6ba6e1c9a530e389b8cb1da1ec88ad09e0ced88f09a180c3ed08f9bcbfc7038b8096cf02fde9bfed01a9a4d2eb6bdd91e738b6f0f95e000501d301b1f0a103000d01d30183a9cf5dc2ab2894ad09000601d3010af9f503001101d301ad01001a01d301c1010100000e0303180f080104141104031e1e0b021500080ded0113a902000db929df09861dc5fc8dad9311dd97a1cea50887b98fa3cb05f4b2b5efb702d7e8afe19901cea583878f6c8799fdd1318ef4c4df1dbc92dcb909e9b0f49309a9a9c9f90981c281eb038de398d30380c0d5f901aabce5ff6cbdfb8b38e9ccd563000501bb01bfdadd03000e01bb019fd35dc2ab28b8b908000701bb0183e102001101bb01b901001a01bb01a80102000013a502000dbb29e109861dcaaed6b3e911dfe8e785bf0888d2c68e9105f5a2f7d79502d89bc284db01cec3dae99d6c97a3b18331969bdc8d1dc0c3eabb09eaebf8e909aadb8afb0982edccf1038e9eaea90380f9eefb01aad693ed6cce8cd138f286cf68000501ea01c281e703000d01ea0184b3a95dc2ab28bebb09000701ea0185b302001101ea01bb01001a01ea01a401020000021a060609090c02021f01180f0903031216000516011d0c021d051201050a0917012a06061101011213000b0ac701c529eb09861de0abc3d59711ed80c299c1088ed1d8a2ef05f9d5c0ddeb02da9b9db6a501cfdd91d3e36ce7d2b1fd31badfd0f31dd6b9b0c509f293909709b1d2d0850989c7c48f0390c69ad7038397ec8501abd4f9936d9ee4af399ca8b15e000501bb01cdc59903000e01bb0195d75dc2ab28dcc508000701bb018dcd02001101bb01c501001a01bb018f01010000138102000dcd29f309861df1f5e7efef11f7c6d7f6a90893b7b3cd8705fd97c7fce302dbe7e6c4ad01d0d7f0dc9b6da7f7ffc531d7fcaeab1de7fde8cd09f7ffa2ef09b798d48d098ef5f0a70392b2f1af0384fcd08d01acbab0cb6ddfaac739be909968000501bb01d6e1c103000d01bb0185e4af5dc2ab28f4cd09000701bb01949502001101bb01cd01001901bb0113800102000012f502000dd329f909861dff8dc383f111ffbba89bf7089783d88cd905ffe98db3fd02dd819daef301d1b3f882c56dd89499db31edf1f4b51df59192d309fcb0b0f109bbad97930992f8d1b90393e4b2b10386a89b9301ad86ba956e8fdf9939d7be8769000501bc01ddd6df03000e01bc019fb15dc2ab2986d308000701bc01998b02001101bc01d301001a01bc01f4010203000801bc01d929ff09861e8ca59e97f31287aff8c1c5089acffcccab0682bad2eb9702de9ad499b901d28fffa8ef6e88b0b3f13283e7babf1e82a4bcd90a80e1bef309bfc1da990996fbb2cb039595f3b30387d3e69901add2c3df6ec093eb39f0ebf55e000501bc01e4cbfd03000d01bc0186dab35dc2ab2998d909000701bc019e8102001101bc01d901001a01bc01e90101000001070081000ddf2a8509861e99bcf9abf5128fa4c8e793089e9ca18bfd06858c98a2b102dfb48b83ff01d2ec86cf996eb8ccce873299dd80c91e8fb7e6df0a8592ccf509c3d69d9f099afe93dd0396c7b4b50388ffb19f01ae9ecda96ef0c8bd38a0f3ef19c991e10febc19b71000d01b8018795b55dc2ab29aadf1dcaeb11e08d0ba2f705f5af02d8a101cec71b000801b801df01001a01b801dd01000504d9010df12a9709861ec1848ae7fb12a782b9d7fd08a9818ecaf3068d80e8c7ff02e380afc3d101d5809cc2976fc9a19cc932dbbdd2e71eb6f1e4f10a92a5f6fb09d093e6b109a786b793039adbf7bb038d8292b101b082ea877081e6b338dbde875f000501bb0180a0f503000d01bb0188c6bb5dc2ab29e0f11dcaeb11f2d50bb1d905fbc715000501bb019f01000801bb01f101001a01bb01bd0101000012b302000df72a9d09861ece9be5fbfd12aef789fdcb08accdb38ac5068fd2adff9902e499e6ae9701d5dca3e8c16ff9bdb6df32f1b398f11ec4858ef70a96d784fd09d4a8a9b709ab8998a5039c8db8bd038eadddb701b0cef3d170b29b8538f49fd168000501e60187969303000e01e60181bd5dc2ab29f2f71dcaeb11fab30bb6cf05fe9102d8a101d0f91a000801e601f701001a01e601b201020000150606120620050516020f0c070509011000000010030210081419031502010308251207102a000a01bf010dfb2aa109861ed780f889a912b49a94ebff08af80a0dfd10691b3b1ced502e5808af59b01d699d3acdd7099d09dc3338081c7cd1ecce7aafb0a99cd8ea909d78babbb09ade0aeb1039d83e3e9038fa08fbb01b181cfad70d2be913984cbad19c991e1108be4a70884d9d903d3cbd70298c7810189a8e95dc2ab29fefb1dcaeb11ffc70bb9f305ffed02d8a101d1b56c9931971dc1220dfb09eb09c10983038101e701a5694d372321150f0b070503011312ab010101b500350101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block40 (.nil))
      26 2164 0x15df02000cbd28e309861bb5bcdc8fbf10b9d7d0efd90be087deab9b07bd90c7d5d705bdf2c5cff302bf85c2c79d01bfb6c1c4ab64a2d38bb52dc9f79cbb1bacadf7bd098ee4d2bf08d3ac8afd08aeb3d4f702f18ed8ff02e4e6c6fd01ddbc829961000901c001b7ef9703000901c001e5cbfb0298c7817adbff70cab725c3bd1dcaeb16c28b16000701c0019bdd02000b01c001bd01001a01c001de0102000015d302000cc128e709861bbea1ee9ceb10befadbde8d0be3e9f8b0f707bfc3b5aae305bfd3c99faf02bfebe78ea101bff3f188c764c2e5f2992dd8c5cb971bb59093c10991dadbeb08d68f8d8108b18aeb8302f28584ab02e5d8f98101de8382cd66000901d601c2a2a303000901d601e790d703000501d60183ab70eec325cfc11dcaeb16c9a70e000701d6019ce102000b01d601c101001a01d601d2010200001904141602130201010110220d0a13000906aa01c102000cc728ed09861bcbb9c9b0ed10c6efac83db0be9bd9fb9c107c38fd9eab505c2a58ed6c902c1859df8e701c0cff8aef164f3828caf2deebb91a11bc2a3bdc709968be9ed08daa3d08708b58dcc9502f3b6c5ad02e784c48701deedc39b60000901c401d1eef503000901c401e9b7e103000501c401bead71a4d525e1c71dcaeb16d4910e000801c401a701000b01c401c701001a01c401c0010203000607e40115bb02000cc928ef09861bcfec92b7c310c9c0f1baf50bebaeacbcaf07c4a990d4fb05c395d0bea702c1b8b09ca901c0eed090ff65838bbfe12df5e2a8cf1bc6d4cbc90997c6eec308dbd5918908b6b9979b02f3f1db8302e7bddd8901df9183b561000901bd01d788bb03000901bd01ea9a8f03000501bd01d28371b6db25e7c91dcaeb16d7df0e000701bd019ee902000b01bd01c901001a01bd01ba01000604e601cd28f309861bd8d1a4c4ef10cee3fca9a90bef90c6c28b07c6dbfeaa8705c4f6d48de302c29ed4e3ad01c1abffd59b65a39ea6c52e84b0d7ab1bcfb6e7cd099abcf7ef08deb8938d08b990ada702f4e886af02e8b08f8d01dfd883e95c000901d301e1bbc703000901d301ebdeeb0298c7817bf9af71dae725f3cd1dcaeb16defb16000701d3019fed02000b01d301cd01001a01d301af010100001c030331191d131101060c0d0c12000b06be01d328f909861be5e8ffd8f110d6d8cccef70bf4e3edcad507caa8a2e9d905c7c899c4fd02c3b88bcdf301c28886fbc565d3bac0db2e9aa69db51bdcca91d3099eee85f108e2ccd69308bd938eb902f699c7b102e9dbda9301e0c2c4b75c000901d601f1889903000a01d60185f502000501d601b4b17290f92685d31dcaeb16e9e50e000801d601b301000b01d601d301001a01d6019d01010000360618061211070e0a1a041002010e14000704e901159902000cd528fb09861bea9bc8dfc710d9aa9286910bf6d4facdc307cbc1d9d49f05c8b8dbacdb02c3eb9df1b501c2a6deddd365e3c3f48d2ea1cdb4e31be0fb9fd509a0a98ac708e3fe979508bebed9bf02f6d4dd8702ea94f39501e0e684d178c6c1b738a0f3ef20f6a1df6d000801bd0104eee8a30298c7817cc88772a2ff268bd51dcaeb16edb317000701ba01a1f502000901ba01230cd503001a01ba019801000507ef010cdb298109861bf7b3a3f3c910e19ee2abdf0bfca8a1d68d07cf8dfe93f105cb8aa0e3f502c584d4dbfb01c382e683fd6693e08ea32eb7c2faed1bee8ec9db09a4da98c908e892da9b08c2c1bad102f8869e8902ebc0be9b01da8d8bdd66c7c2b161000501c1019493fb03001101c101838955e5c3269ddb16f89d0b000701c101a3bb02000b01c101db01001901c1011587010100000107008114ed02000ce5298b09861c8db09194f710eeb6bdbfe10c85dde2e4b307d58d90a8cf05cfbce9eacb02c784b08dc501c49c9ceec366e48f8f9d2edc86efd31c84848fe509ac81aff708ef8a9fa508c99bb1ef02faae8ab702eddebba501dbb8d6e367989a8f6f000501e401acd5c503001001e4017de5b755e5c326bbe5178aa30ca0e505f5af03a68515000b01e701e501001a01e701ec010200001606022a1812030201080a0618030e06010112000000060a092901061d1310010601180f0604102c000a0683010cf9299f09861cb9a9ebd7d31188e5f3e7e507e18bb4d28b05d8a1fbf7f702cb83e6f0d901c6cf8ac3cf6884ed91912fa58ed99f1cafef9bf909bacfded308fcf9a9b908d6cfa0ab02fefde39302f29ab5b901de8fecef68b9c9cb38a0f3ef1fddd8d963001101ba01aa935dc2ab26f7f908000701ba01cfa102001101ba01f901001a01ba01b90101000014ab02000cff29a509861cc6c1c6ebd51190dac48db307e4d7d991dd05daf3c1af9102cc9d9ddb9f01c7ab91e9f968b589aba72fbb849fa91cbd82c5ff09bf80ecd509818decbf08dad281bd0380afa49502f3c680bf5b000501d20168e9fe9d04001801d2017fe5955dc2ab2789ff09000701d301d49702001001d3010cff02001a01d301aa0102000007100206090f06121812061802040d061016000702f80114a102000d8329a909861ccfa6d8f9811195fdcefbe707e78ac6e6e905dcd4c4fecd02cd83c2a2a301c7e8c1ae9568d59c928b2fc9d2ce851cc5e4e28309c1f6f6810983f0eec308dda997c90381a5cfc102f4b8b2c356000601b8018aa1a903001a01b8018cc15dc2ab27968308000701b801d7bb02001101b8018301001a01b801a001020000000d8529ab09861cd3d9a1ffd71198cf94b38107e8a3fdd1af05ddc586e6ab02cdb6d4c5e501c8879990a368e5a5c5bd2fd0f9e5b31cca95f08509c3b1fad70985a2afc508ded4e2cf0381e0e59702f4f1cbc501a8e2dbcd699ab2ef38a0f3ef19c991e10fabf1870884d9d903d3cbd70298c7810180a0975dc2ab279c851dcaeb11e08d0ad98d05f5af02d8a101cec76c9931971dc1220d8509eb09c10983038101e701a5694d372321150f0b0705030113149b010101bb002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block41 (.nil))
      26 2367 0x1000601f20119de8ee0c8c90fb8bc86dedf0b83e1e09f8d0782b2c8f0f10592e9acf4f503d6cba08aaf24000601ce01029aad939fe906000601c8010180abe5ebc706000501c2013bf2a6feff05001901bd0106cbedca8105000a01b8010299a4c3ab05000501b30101c8f8e4dd01a8e2dbcd0194be83cd0f003d01a4012c0bdb03001a039301c3010ca3024d9aaca1d9db0bdb2881098602abbbc2fafb01b3d6f4fcfd5e8f86b5a32ae3f7a3ed19d5c7c8db08c797edc9088fb2999b07ecdbf7d102dabbb38902cef3fd9b01cff0b89f5ebedfb14e000501ef01bfcabb03000901ef01bff8ad0298c78173988969d691239cdb1dcaeb15919d16000701ef0199f102000501ef013ac71dc11e0bdb07001a038701a10103000010050416192208060115031a110202021500080387011891020004000601d90119f8be96f0cd0fc8a5a7a9fb0b8f88aeb0a10789cb91f09505988cb7e3a903daadba908b02adeeb0d087029ccebcbced01b58f83c9d10181afa790833c0005019d013cafd6c39b0500650198012701001b0198011890010c8d024de9bac4d1e70be7288d09865eefbee9cf2b8fe2b08119efee9ce708cffa89cd0897db9fa707f4e1b9f502dd9eb58d02d1cb93a701d1c5b9bb3f00090da801dfedc703000901ee01c4c6c10298c781748e8d6ac2b523c0e71dcaeb15a6f116000701ee019d9502000601ee01831dc11c0be706001901ee010c8801040000040102023014046f02050b21060c0c011017000a1092010bf3289909861a92edcd98d10fd88ec7f5970b9aaefcc1b50790e3daefb9059dafc2d1dd03de8fd495e702b0a19ea593029eefe5d9f101b6c79296a50182b2e8b4bf5fcff79dfb3ced8687b72bbbcdbc951a8a94f0f308d8dca5d108a084a5b307fce6fc9902e081b79102d4a2a9b301d39abad774000901d3018090d303000901d301c994d503000501d30184916baed923e4f31dcaeb15bcc50e000701d301a0b902000601d301bf1dc1270bf306001a01d301df010103000706d9010bfb28a109861aa4b7f1b3a90fe2d4ddd1ff0ba1f3b0cced0795c9b699d105a0f1c9f0d503e0d19099cf02b1ede7b39b02a0b0d6c2c901b7c1f19edd01838abecce760909cebc32bd8ea99cd1a9bd9a8fb08dec8b8a908a5caa9bb088295a8b102e1ee8de902d6878dbb01d4a8bbbf6f000901e00195d2db03000901e001cc9e8d0298c78175d2e96bf6f123fcfb1dcaeb15cafd16000701e001a2d102000501e0013be71dc1260bfb07001a01e001bf0101000017020306131617130932110611000806cd01179302000c8728ad09861abee7a7dbad0ff2bdfe9d9b0bad99fede81079ce1ff98f505a694d4df8903e4b3aa9fab02b4a0d588a702a2d1ffdfcd01b8f9ffebb160f0d59fef2c84d5a5e11ab5fffd8708e7aad4ad08adf3afc7088a9aead502e4d18fed02d8dea3c701d5fdbcdb6d000901c601b5f5e703000901c601d0eca10298c78176c8ed6ce39524a1871dcaeb15e0d116000701c601a5f502000601c601a31dc1250c8706001901c601179202000506c701fd02000c8d28b309861acbff82efaf0ffab2cec2e90bb2eda5e6cb07a0aea3d8c705a8e69a96a303e6a4b7a29902b5ba8bf2ed01b9d68791db61a0f1ba852c9acaebeb1ac393a78d08ebdbe2af08b287f2cd088e9dcbe702e682d0ef02da89eecd01d6e7fda966000901e001c68702000a09be01d393ab03000501e00183ef6d99a724b38d1dcaeb15ebbb0e000701e001a7c702000601e001c11dc1240c8d06001a01e001fc010200006f070218181602050c050215031a020d07011218000803a101ef02000c9128b709861ad4e494fcdb0fffd5d9b19d0bb6cfbfeca707a2e191add305aac79de5df03e7c595a48d02b6a0b0b9f101ba93b6d5f761c184a0e92ca9999ac71acbf5c39108eed1ebdb08b4eaf4d10890f4e1f302e6f8fc9b02dafca0d101d7aefddd66000901c701d0e8b103000901c701d4d88703000501c701ab9b6dbdb324bf911dcaeb15f2d70e000701c701a8d302000601c701d51dc1240c9106001a01c701ee0102000001070081000c9728bd09861ae1fbf090dd1087caa9d6eb0bbca2e6f4f107a6adb5eda505ad98e39cf903e9b6a2a6fb02b7b9e7a4b701baefbdfca161f1a0baff2cbf8ee0d11ad988ed9708f382f9dd08b8ffb7d70894f7c38502e8aabd9d02dca7ebd701d899beab6d000901da01e0f9f703000901da01d6ff910298c78177e69d6df3c524d1971dcaeb15fdc116000701da01aaa502000501da013cf31dc1240c9707001a01da01d90101000004121a41050216021a0d05050c12000706880116bf02000c9f28c509861af3c694abb5109290bfb3d30bc3e79b80a907ab939197bd05b0daeabbf103ebf7deaae302b986b0b2bf01bbea9d84d962b1c688c72cdcabbe891aeacda59f08f8ef8cb508bec5bbdf089aa5ef9d02ea9793f502de8ccfdf01d9a7bf93670009038001f6bbff03000901c001da88c903000501c001b4f56ebbdd24e99f1dcaeb168bf90e000701c00193ff02000901c001240c9f03001a01c001be01000501c001b102000ca328c909861afcaba6b8e11097b3caa2870bc7c9b5868507adc5feecc905b2bbee8bad02b9ecd4f9c301bca7ccc8f562d1d8efab2ceaf9ece51af3afc1a308fbe595e108c1a8bde3089cfd85a902eb8dbfa102deff81e301d9eebfc760000801c0011ff4a38904000901c001dbcda50298c78178dca16edfe924f5a31dcaeb16939516000701c001958302000b01c001a301001a01c001b001020000169702000cab28d109861b8df5cad3b910a1f9dffeef0bcf8de991bd07b2abda96e105b5fdf5aaa502bbb99e87cb01bda2abd1ad6391febcf32d8896ca9d1b84f3f9ab0981d1a8b908c6eec1eb08a2abb1c102ecfa95f902e0e3e5eb01dafcc0af66000901bd018989a103000901bd01ded6dd03000501bd01aaf96fa881258dab1dcaeb16a1cd0e000701bd01978b02000b01bd01ab01001a01bd019601020000000caf28d509861b96dadce0e510a79ceaeda30bd2f083979907b4dec7ebed05b7def8f9e102bc9fc2cecf01bddfdb95c963b291a3d72d96e4f8f91b8dd695af0984c7b1e508c9d1c3ef08a582c7cd02edf0c1a502e1d697ef01dbc3c0e378c6c1b738a0f3ef2093bcad0fabf1870884d9d904e09bb90298c78179d2a56fcc8d2599af1dcaeb16a8e90ca0e505f5af03988f01cec76c9931971dc1230caf09eb09c10983038101e701a5694d372321150f0b07050301131689010101c000310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block42 (.nil))
      23 3292 0x1000601f60118daa1d180b50ee9ade3e6d30acba0d9c9a912000c01e40103c3e09dede306000601de01028f86c58ed506000601d8017b9a9fb59b05000501d30139bfb9a9f305001401ce0107c4c0ac9d050005039f010a01c40105039f010501bf0101c0f3a2b9050006039f018ec5a3e90189e4cfbb09003d01ab012d0b9f03001a03b301ef010db9024a8ee4f3819f0b9f27c5098606deb7dbf4bd04f8b9f6ccf1029fbd9ed1bf01acbeabfdd95aacecafc72988dfe78918d286a49f089bace1b507e5e4fadf02cccca8f502c1c08edf01c7c7b29351000503c201c2bbb11e9e9aff129290990997e39504a8f1c902c0d59d6ec9f56af1df21e89f1dcaeb14a4f926000702880189bd0200060288019b1dc11f0b9f06001a03c201b7010005108a01c3020003000602990118ebebf59b8d0ef3f3f9c3bb0ad2e58dd4e112000c02870103c6a1d9f1cb0600060281010290c7b5f7ad06000601fb017bf1f5cdc305000501f60139e8aeacdb05001401f10107c9eed8b505000509e2010a01e7010509e2010501e20101c1fcc4f105000613b6018faadba1018ac6d5e378c6c1b75b9b97955895d9bf4cdbb5a342f1e6a940d496fb38a0f3ef25003501ba01320ba703001a03a101c20108010417230c01031a0101050405030110054ac3c3dfd1a70ba727cd098606e39db79ed504fbfbfdebe902a189e7dfc701adb98b86915aed91fd8f29a5fcc4c118e3cadca708a198f48d07ebaafee702ceb8ffcd02c3a4f2e701c8d5b2fb78c6c1b742f1e6a91eb3dd87129f84d1099ea7ed04abfb8102c2b9b56f98cd6bbde72280a71dcaeb14b3b1018b000701e7018bd502000601e701c31dc11f0ba706001a039201a101040000080a05131804722e0412130306030e140008068a01ad020003000601d30118f4d187a8b90ef99784b1ef0ad6c7a7dabd12000c01c10103c7c2b7f3bf06000601bb010291a7eeabd906000601b5017c9de0d9d705000501b00139fce8ee8f05006001ab01260bab03001a02fc01ac01000502fc01ddf395f9ab0bab27d1098606e5d0a4f3e104fddd81bba502a1f08ca6cb01adf6bacaad5b8da4e3f329b4caf39d18ecacf8ab08a48efdb907ee8e80eb02cfafaaf902c497a4eb01c99cb3af4b000501d10189bbe51ebebe8b12a5beed09a1ca9904adbfdd02c3abc16fbff96be3eb228cab1dcaeb14bacd26000701d1018ce102000601d101d71dc11f0bab06001a02f60196010400001aa3020009000601d30118f983d0af8f0efbe8c9e9890ad8b8b4ddab06e6e9dbdea718000601bb0103c892e6f4b906000601b5010291d88ac5ef06000601af017cb3d69fe105000501aa013a87868ee905006001a501260bad03001a03a201a2010d9d024aeb8af18dad0bad27d3098604fecdc3a38302a2a39eca8d01ae9592acbb5b9dae97a529bbf28acb18f0de86ad08a5ca828f07efbfc1ed02cfeac0cf02c4d0bded01c9bff3c94b000501fd0195a6c31ec3eecd12a8dbfb09a39baf04aea28b02c3e4c76fd3cf6bf6ed2292ad1dcaeb14be9b26000701fd018da702000601fd01e11dc11e0bad06001a03a20191010400001406190201180a261503051201030b0b15000810cb011a83020004000601e70119869babc3910f83dd9a8ed70ade8bdbe5f506eab6809df918000601cf0103ca83f3f7a706000601c9010292e8df94b106000601c3017cf5b6f1ff05000501be013aa5ddf0f705001401b90107d1f49ad905000503a3010a01af010503a3010501aa0101c3cab8c505003d01a5012a01001b01a5011a82010d83024b92d282c9b30bb327d9098605819f88da9d02a3bcd5b4d301aef199d2e55bcdcab1bb29d1e7d0d518fdf1b0b308a9fb909107f3d484f302d19c81d102c5fc88f301caaab4974c000501f901b8e6dd1ed4809312b2b3a509d1a0fb0f000501f901c58fd9708ed16caff322a4b31dcaeb14c98512000701f9018ef902000501f90138ff1dc11e0bb307001901f9010d81010400000e030c090401180e0a304404161c020e06011219000a03ac010601e20119a0cae1eb950f93c6bad9f30ae9b2a9f78906f1cec99d9d18000601ca0103cde68dfd8306000601c40102958a88b1b506000601be017df8f896bb05000501b9013ae38db59305001401b40107d9f9dcfd05000503ac010a01aa010506b1014201a501290bbf03001a03a701c5010ce5024be1e0a5c1bf0bbf27e509860586c293c8d102a5efc389df01b0a9a89fb95cae82e5e729fdd2dce919989884bf08b2ddac9507fbfd8aff02d3ff83d502c8d39eff01cbffb5b378c6c1b743ffe7911ef4a39f12c5e1f909dbb3a7058ed0ad02c7e5fd7184d56da1ff22c8bf1dcaeb14ded9760007028201929d020006028201bb1dc11e0bbf06001a03ac01e2010300001a201a2c010117030f0e07010305020210000000102f280509280305070b01010c26000a10db010601dd0119b6c7cf8cc30fa0de95edf50af2e7eb85af06f7cddbb1fb18000601c50103d0f7f981e506000601bf010296fb95b4a306000601b9017ee6c3f4ed05000501b4013b969fd8d505001901af01050385014c01aa01280bc903001a03a20195010ccd024ca3d6eda5c90bc927ef0986058af4dccfa702a7ef9ebba901b1c2df89ff5cfeb1e6e12aa296d1cf19ae8dcac908ba84c3c30882f4d08907e0d3d49b02d6a6f08302caf19c8901cdb0f6b55dadc1bb54000501f8018f95e903000a01f801838f02000501f801e78368b3db22e6c91dcaeb14f0df0e000701f80194fb02000601f801ed1dc11f0bc906001a03a201ca01030000198d020009000601fa0119bafa9893990fa3afdba58f0af4d8f8889d06f8e7929cc118000601e20103d1c8a882df06000601dc010297abb1ceb906000601d6017efcb9baf705000501d1013ba0bcf9af05001901cc0105039f010a01c70105039f010501c20101c6e69fed050006039f0192f394dd018dfff29778c6c1b70d003d01aa012e01001b01aa01198c010cc7024cb0eec8b9cb0bcb27f10986058be59eb78502a8a2b0deeb01b1e1b6ec8d5d8ebb9a932aa9bde8fd19b2bed8cb08bbbfc8990884a6918b07e1ff9fa102d6e285d902cbaab58b01cdd4b6cf5dbdd38155000503bd0194c6ab030009029901b9e5bd0298c78171fad968c5e122eccb1dcaeb14f4ad16000702990195c102000502990139f71dc11f0bcb07001a03bd01c60100050ab00106029e0119c3dfaaa0c50fa8d2e693c30af8bb928df906fb99fff1cd058dc6a286c103d2e98684d324000601fa0102988bea82e506000601f4017fa8a4c78b05000501ef013bb4f7bae305001901ea0105078a010a01e50105078a010501e00101c7aaf189050007078a01a5f0b9018eb0f5ab78c6c1b75dddf68d5acdd6a74cdbb5a344debd8142b8fb8338a0f3ef318cd0932fbafcb92897c0bd1f9fa7af1e99f28d1dbae3a53c003101a401370bcf03001a039401f9010005039401cb9dfee1cf0bcf27f5098602a988d5a5ef01b29ee6b0a95daece80f72ab88c97d919bba0f4cf08beb5d1c5088789938f07e4d6b5ad02d7d8b18502cc9ce78f01ce9bb7835dddf68d48000501f0019fa7af03000901f001bbaa9903000501f001a28568e9ed22f8cf1dcaeb14fbc90e000701f00196cd02000601f0018b1dc11e0bcf06001a039401bc01030000073904061811060104121307140103011016000a03b001f1020003000601d80119c891f3a79b0faba4abcadd0afaac9f90e706fcb3b6dc93058eb6e3ee9f03d3b9b585cd24000601b4010298bc869cfb06000601ae017fbe9a8d9505000501a9013bbf94dbbd05006501a401270bd103001a03d201f0010cbd024cd8b5d9f5d10bd127f7098602a9bbe7c9b101b2bdbe92b75dbed7b4a92abfb3af8719bfd282d108bff0d69b0888bad49107e68280b302d893c6db02ccd6809101cebef79d5dee87d34e000502ae01a4d7f103000902ae01bc8cc703000502ae01b5db68fbf322fed11dcaeb14ff970e000702ae01979302000602ae01951dc11e0bd106001a03df01b80104000003010102011009180e0604601602181802120302141a0005180104020416021008131406032a060e060103011213000903b00118df020004000602870119d0f785b4c70fb0c7b6b9910afe8eb996c306fee6a4b19f059097e7bddb03d4da9387c124000601e30102999cbed1a706000601dd017fea8599a905000501d8013bd3cf9cf105001901d30106cbedca8105000a01ce010299a4c3ab05000501c90101c891eaf301a8e2dbcd0193f1fa83018efaba8978c6c1b718003d01b1012e01001b01b10118de010417050b080f02030102210b05010e054cf2e5909dd50bd527fb098602aaa28c90b501b2faedd6d35ddeea9b8d2ace81dde319c8b49ed508c2e6dfc7088b9dd69507e8d996bf02d989f28702cdc8b29501cf85f7d15e8eaadf38a0f3ef1fafb8f50fabf1870884d9d904bdd1a30298c78172dd87699fff238ad51dcaeb1586b30ca0e505f5af03989f01cec76c993aa91dc11e0bd509eb09c10983038101e701a5694d372321150f0b07050301130caf010401b500250101000100
      (by decide) ⟨719, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block43 (.nil))
      17 2480 0x131c160309070d1317011802100402011011000a0783010601d30117c99ce6a49f06000601cd010a8d8cabeafb06000c01c70103af848ecea906000601c1010282cfa2aeff06000601bb0175c6f8acd105000501b60136edf3f2d905006001b1012601001b01b1011ead010f9d0246dbd6b2ecdd0add278309860e92aaf0c8f906b6f0cab8b704dbb8faedd30292a5c3bdbd01a4c9dbd88b569ab68fd52797d2e49b17c1b1d5dd07eb90c79f07b883999d02bdabdddf02b2e0d59d01beb3ebb978c6c1b73fbbf9931cecd9fd11a7cfcb08e1ecbf048fc3db02b1fad769c0df65fe9d20a1dd1dcaeb13adeb08e6a505f5af02f7b7018c0006028c01d11dc1200add060019028c010f9601030000091d090111071817011404180d07020316000803d4011def020004000601f60117dae78abef706000601f0010a94d0dff6b306000c01ea0103b1c5cad29106000601e4010284909397d706000601de01769ecec4f905000501d9013796e8f5c105001901d4010503eb010a01cf010503eb010501ca0101b99088e305000603eb0188e5f1f301849de1d909003d01b6012d01001b01b6011dee010ef9024790b59fbce50ae5278b09860e9cf186a5e106bbd6a5e2cf04defb828ccb0293f28ccbc501a5c4bae0c356dadbdd9d27b4efc1d317d2f68de507f0fcd9f707bdc99da5079dd0abef02bf98b4b702b4c5b9a501bfc1eca15786d48f38a0f3ef1d829c850fabf1870884d9d90492cd930298c7816a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf0191000502b50135f91dc1210ae507001a03e601f701040000021a0b0e15030e08011b0f000803e601110a1005191a06121b1203030c05040f000907f10106023010060206131603180c0c010e0f000c148d010601f6011882ae9bfafd06000601f0010aa5cad5909106000c01ea0103b798f1dadb06000601e4010287c291839d06000601de0177e3f0bbd305000501d90137f2f09beb05001401d40107a9d8cfa505000503ca010a01ca010503ca010501c50101bbc4f6a105000603ca018aca8ed10185faaff309003d01b1012d0af703001a049201eb010eb70248878ad3f0f70af7279d09860eb4cef796cb06c6bb93a1c504e6efd2b2990297beb18b9701a7d8d0d3c157ebb0abdf27f6d093f117fab08bf707fe9083fd07ca86e6b702c3acf7bd02b8c89ab701c281ae8b78c6c1b740d5e4d91db2d0d711d1ca8108f78bdd0499c2b102b7e0a56bc0bd67f5b720eff71dcaeb13dce10182000602e10102fec503000502e10136d31dc1200af707001a049d01b5010300001503270f0d1c160219020b0902010e0000000e07110730161907150315010c24000a10c1010602cf011898ab899cab0ec1e6d2aacd0aaf80969eb712000c02bd0103baaadcdfbd06000602b7010289b39e868b06000602b10178d1bc9a8505000502ac0138a682bfad05001402a70107b0b2c6c306cbedca810a000a029d010299a4c3ab05000502980101bcf0c1a701a8e2dbcd018bc8f3f70186f4f7e578c6c1b758e8c9e355eda9a94cdbb5a34190faaf3efaeb8d38a0f3ef2ec2fbfd2cfca7f72897c0bd1dcdc3a11ccf8de31bf4fdcb1afde4e119c991e1188e8d8b11e1dbc71195eed50fabf1870cd88ac50ca1f3cf0afae3856c002d01bc013f01001b01bc011ca7010d040202130f01100e011307070b02020101120548c9819bd5810b8127a7098606ccbaa5b6a304eba29bb8ef0299be8cbce101a8f287be8758bbdfacd9289b9488d71890a5d2810885b79bab07d0feabc102c5d4e3eb02bae697c101c3b2ef8d63000501eb0190faaf1dcdc3a111e1dbc708ffa1cb049dae9702b9fdc36ca2eb68d4c1218e811dcaeb13eee726000701eb0181a302000601eb01851dc11f0b8106001901eb010e93010300001408021611092f011815030806080201100000190008039001cf020003000601d30118b78d88cb850ed4a1b8ad830abc97f1b2b912000c01c10103bedda5e69306000601bb01028c84e3bda506000601b50179eaf384cb05000501b00138edcfa4a305006001ab01260b8f03001a039501ce010df10249a5a799e18f0b8f27b5098606d4eca5a08d04f1b5e88f81029ca48cb5af01aac8edece959aca194b728cea6ac9918aefdb48f088fd4bc8507dad8f2cf02c8f2fbc502bdf6c6cf01c5abb0c351000501ea01e3e5c11df396ef11f8a7a9098ad9e504a2ded902bd8ced6dacc569d9cf21b88f1dcaeb14888926000701ea01858d02000601ea01cb1dc11f0b8f06001a039501e7010400001109182b052c04030b0501050c120008039901b7020003000601d80118bff29ad8b10ed9c4c39bb70abffa8bb89512000c01c60103bffe83e88706000601c001028ce59bf1d106000601ba017a96de90df05000501b501398289e5d705001401b00107bcbae9f905004c01ab01270b9303001a039901b6010ddf0249bfd6d089930b9327b9098606d79f92f59904f396ebdebd029d8ab0fcb301ab869db18559ccb3fb9b28dcf4daf518b7dfd0930892cac5b107ddbbf4d302c9e9a6f102bee8f8d301c5f2b0f778c6c1b741fbbafd1dfdf7f311fee1c5098dfc9104a4a3b502bdfef96dd3f169ffd321c4931dcaeb148fa57c000801ee019901000601ee01df1dc11f0b9306001a039901db010400001305020e071a2c05170104070d031402101600070687011bab020004000601d80118c4a4e3df870edc9688d2d10ac1eb98bb8312000c01c60103c0ceb2e98106000601c001028d95b88be706000601ba017aacd3d6e905000501b501398ca786b105001401b00107bde6b4ff05004c01ab01270b9503001a038101aa010dd90249cceeab9d950b9527bb098606d8b8c9dfdf04f487adc69b029dbdc39ff501aba4f5939359dcbdaecd28e49bf2a318bc90de95089485ca8707deedb5d502caa4bcc702bfa291d501c695f19151000501d60187a5db1e83a8b51281fed3098fcda704a585e302beb7ff6de7c76a92d521ca951dcaeb1492f326000701d60186df02000601d601e91dc11f0b9506001a038101d5010400001b93020009000601d80118cd89f5ecb30ee1b993c1850ac5cdb2c0df12000c01c60103c1ef90eaf506000601c001028df5f0c09306000601ba017ad8bee2fd05000501b50139a0e1c7e505001401b00107c0bdcb8b05004c01ab012701001b01ab011b92010dcd0249e79de1c5990b9927bf098606daebb7b4eb04f5e8b195d7029ea3e7e6f901abe2a4d7af59fcd095b128f2eaa0ff18c4f2fa990896fbd3b307e1d0b7d902cb9ae7f302c094c3d901c6dcf1c578c6c1b7429efb971e8e89b91288b8ef0992efd304a6cabf02bfaa8b6e8ef36ab8d921d6991dcaeb149a8f0ca0e505f5af0387eb01cec76c9937fd1dc11f0b9909eb09c10983038101e701a5694d372321150f0b07050301130dc9010401af00210101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block44 (.nil))
      20 3109 0x2581020004001201e20109bfef95f5dd06000c01dc010395a587a79f06000701d601f3969dfdf905000601d0016ec4a4f3b705000501cb0133cac4b5ef05001901c6010503e3010a01c101050abc014201bc012901001b01bc0125800112c30242bf8a99b88b0a8b26b10986169583b392d90da69bd1f1cf0685de82a88104b7b3f0d0c50281f4d68dab019adfcda1cd5187b4d4d324ec8ca6bd168dd4978b07af9c87d906ff95afcb06e1a6fae102aab1e59902a0b7d3cb01b384a38f51b0bec13bd6e1851b9094eb10a3a68d089eecb903f082fd029fd7e1639a995ff2cb1eab8b1dcaeb1299ed08a3830688cf02e18101d3e76c9932b71cc3220a8b01a3001a03de01c001000506eb01040606042d03022e0e1d02020b0c03100000001e0302171603041202010e3a0c030901102400071a012006010403011801181701040d07301602011213000c06d7011201dd0109c5c2bcfea706000c01d70103979694aa8d06000701d101f4a6f2ccbb05000601cb016f8685c5d505000501c60133e99c97fd05001901c1010506d9014c01bc012801001b01bc0124b101129d0242e6d1aaf4910a9126b7098616a29b8ea6db0dae90a2979d0689aaa6e7d304ba85b687df02838e8cf7f1019bbbd4c7f751b7d0eee9258281ecc7169ae7c19107b3cd95db0783a9f2d106e5a9dbf302abe3a69b02a1e39ed101b3eee3dd51e0f3933bfaa19f1ba0a6b110acfdb708a3dffb03f2aa8702a182f363d59b60abd11ebd911dcaeb12a4d708a7f9068c9d02e2d301d4e56c9932d51cc3220a9101a3001901d601129802000506e301ff020003001201d80109c9a4d7848306000c01d2010398b6f2ac8106000701cc01f587ab80e705000601c6016fb1f0d1e905000501c10133fdd6d9b105001401bc0106e880f1ff05004c01b701270a9503001a03d601fe01128502438180e19c950a9526bb098616ab80a0b4870db3b3ad85d1068bdd94bcdf04bbe6b9d79b0283f4b1bef5019bf9848c9351d7e3d5cd2590d09ba316a3c9dd9507b6c39f8707868cf4d502acd9d1c702a2d5d0d501b4b5e4915d0005029f0191f6db1bab87b510b3b7d308a782a703f3eee302a1f4ff63fcc760d1d51ec9951dcaeb12abf308ab9d068ed102e3df01d5b96c9932e91cc3210a953b001a03d601ff0104000006030112090118062a161603010d0b01101600051a01050402000601010201311503260a170d080401140d000e17fc011201ec0109cb95e486f106000c01e601039987a1acfb06000701e001f5b7c79afd05000601da016fc7e697f305000501d5013487f3fa8b05001401d00106e9acbd8505000503a1010a01c6010503a1010501c10101aed5d98105000503a1013d01b7012b0a9703001a03c601e50111f502438e98bcb0970a9726bd098616afb2e9badd0db684f2bceb068cf6cba7a504bcd6fbbef90284a7c3e2b7019c97dbeea151e7ed88ff2597f7b2d116a7faeb9707b7fea3dd0787beb5d702ad94e79d02a38ee9d701b4d9a4ab5d000503c0019de1b91bb0b7f710b6d4e108a8d3bd03f4d19102a2ae8564909d60e4d71ecf971dcaeb12afc10ca0e5068feb02e4a501d5e36c9932f31cc3210a973b001a03c001f20103000023b5020009000602910116b897fbc889060006028b0109cef7fe8ccd06000c028501039aa7ffaeef06000701ff01f697ffcfa905000601f9016ff3d1a48705000501f401349caebbbf05001401ef0106ec83d39105000509f8010a01e5010509f8010501e00101af9aaa9d05000609f80181bbd18d7d92e7a778c6c1b752b1caf14fd1e4d34cdbb5a33cb5b6f53ab3b8df20000509f80193f0af29dbcd8d07003501b1013401001b01b10123b40111db0243a8c7f2d89b0a9b26c109860dbba7fdab9f068fa9b8fcb104beb7ff8eb502858de8a9bb019cd58bb2bd5287ffefe325a6c5e1ad16b0dd879b07baf4ad89078aa1b7db02ae8b92c902a4819bdb01b5a0a4df58000501ee01b5b6f51bbb98fb10bd8efd08abf5e903f695ed02a3a09164b7c9618adb1edb9b1dcaeb12b6dd0ca0e506929f02e5b101d6b76c9933871cc3200a9b3b001a039f01da0104000022170306101a13051214170209010e000016000803a101ab020003000601d80116d2c7b1f08d06000601d20109da9ecc9de106000c01cc01039e8a99b4cb06000701c601f8b9a8ecad05000601c00170f792c8c305000501bb0134d9ddffdb05001401b60106f48995b505004c01b101270aa703001a039c01aa01119b0243f7d695d0a70aa726cd09860dcb919df6bb0696c281fbd504c3db89fce90287c0d5fec7019e8d99ff9152e8b8a48f25d2b0edc116cb83dba707c3d6c98d0792cabde702b0ee94cd02a6d8b1e701b6f5a5fb78c6c1b73cfcb7a91bdbbc8710d0bdd108b5dced03fae48102a5f6b565adcd61fce71effa71dcaeb12ccb10ca0e50699bb02e8d501d8b36c9933c31dc1200aa70197001a039c0195010400001603011705181816022b01040c0106010401121800070790012295020004000601d30116d6f9faf6e306000601cd0109dc8fd9a0cf06000c01c701039edac8b5c506000701c101f8e9c586c305000601bb01718d888ecd05000501b60134e3fba0b505006001b1012601001b01b101229401119b024484edf0e4a90aa926cf09860dcde2e3add50697dbb8e69b04c4cbcbe4c70287f3e8a289019eabf1e19f52f8c1d7c125d9d884ef16cfb4e9a907c591cde30793fbfee902b1a9aaa302a791cae901b798e69558000503f80188a2871be0ecc910d3dadf08b7ae8303fbc6af02a6afbb65c1a3628fe91f85a91dcaeb12cfff0ca0e5069ad502e99b01d8dd6c9933cd1dc1200aa93b001902b801118a0200050ad8010602cc0116e491d68ae506000602c60109e1e380a99906000c02c00103a0cbd5b8b306000702ba01f9fa99d58505000602b40171cee8e0eb05000502af013582d382c305001402aa0106f9b7c1cd0500050493010a02a0010504930105029b0101b1f1c0a905000604930183b99bd97f87f78b78c6c1b753d2faad50ede3874cdbb5a33dabe2a13ba5eae338a0f3ef2be8b3f32aada7d92897c0bd1bf0fe8f1af9f6ad1aa585c519c991e119b4e4cf188e8d8b10ddb2891095fa9b0fabf1870bf9c8ab0bc6c5810afae38560002d01c0013f01001b01c00121d301060701050e12130b0303070510100101100544acb582a0af0aaf26d509860dd5d7b3d3a3069ba7dda5ed04c79d919be102898d9f8ccf019f87f987c953a8ddf1d725efcdcaf916dcc893af07c9c2dbe5079890c1ef02b2daeba502a8bd95ef01b883a6e378c6c1b73dabe2a11bf0fe8f10ddb28908bca1c503fdedb902a7dacd65fca562c8ef1f97af1dcaeb12dae90ca0e5069ea302eaed01d9db6c9933eb1dc1200aaf01a7001902a80110e901030000050e071a130501180414140616010e15000906cf011f91020004000602920117aeedaffc9b060006028c010a81e5ddd9e706000c02860103aba1f4c8cd0600060280010280adf991fb06000601fa0174c3b7889505000501f50136b0c4aebd05001401f00107909cbdb306cbedca810a000a01e6010299a4c3ab05000501e10101b6b8f2d701a8e2dbcd0186e8a7a70182a8d1f578c6c1b755e5a4d352f6f9f94cdbb5a33ef4f8df3ce8a69d38a0f3ef2cf88d8d2bb89ba738003501b1013401001b01b1011f90010fc902468cc88ff4d10ad126f709860e82c1cffddd06afd881b99304d695efff9f028ff2d5e8b101a391cd8bb755b9fddba926ebe7d88717a78b81d107e2aeab9b07afda939102bac8dbdb02b089bf9101bcdeea9d78c6c1b73ef4f8df1cccb6f11194a0f708d885bb048af5c702afa4b368cadb658c911ffdd11dcaeb13989708dcb905f5af02f493018c000601d601951dc1200ad106001a038701c8010400001edf020009000601d80117bc858b909d06000601d2010a87b984e2b106000c01cc0103ad9381cbbb06000601c6010281becde0bd06000601c001758597dab305000501bb0136cf9c90cb05001401b60107949f9ec505004c01b1012701001b01b1011ede010fb50246b48fa1b0d70ad726fd09860e8ab6a0a3ab06b3a4a5f8e504d8e7b5b6b902918c8cd2f701a3edd4b1e155ea99f5bf2781dd9e9117b49eabd707e6dfb99d07b3eed69702bbfa9cdd02b1b58a9701bdc9aaeb78c6c1b73f98b8f91cdcc8b7119df8a108dcf8fd048d9cd102b0cfc56985dd65c597208fd71dcaeb13a38108e1af05f5af02f5e501cec76c9935b31dc1200ad709eb09c10983038101e701a5694d372321150f0b07050301130faf010401b500230101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,2,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0x11930201000011830800050601fb0100052101f30210062611031c17011215160202030302100510f11600051f01dd0100051f01db0215040113301a02011816040a05080e0510d91400053901c70100050601c50100053301ad021409054501041804140f08010d030405101300054a01a50204181d041409212113030a0510a310000521019d010005350197021d0a0d010414041132010c090101010110051095020300001091020610192e050612151a0e020a0c05020000108f30000506018b0201000010830700050601fd020100000ff302010900430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,2,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block46 (.nil))
      36 275 0x13830200055701f9020e020410081c141404180f080f0404010101120512f71800051b01ed02150e090404181811060116021e0f0301100512eb1600051901e10220141827060a11150105090405040e0512df1400051f01c10100053701b702080c0602042c1810062e041602010e0512b50203000012af02111b110401022e011914060a0105062a0006470112ab020005060197020100001287021e020a0240171914060a0c010c0512850203000011f31e00050601e70100051e01cf022e04021305150317011b010907030101100502000011bb1900050601b10100050601ad0100050601a90100050601a30201000011a1021910080e0e071e0301010101320213021005119f02031e00450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block47 (.nil))
      35 345 0x15d70200053801c50209191829040304100410080408010b01100515c11600051701bf022404243103080e1a061004030c0515bd1200051f01b30201000015a302070114042c042d14070c010203070e05159f1a00051b019d023e0a042b01181502010605250d0901021005159902030000158d02100f051818260504111c041602010e05158b2f00051701f1021531230140020a02040501010c0514ef1200053a01bd0207010207092002018804022f1801010e0502000014af0201000014a5026f0820100128050314041205010d01070103120514a10203000014a1021c142801041f0c04040e04070c05149f4c00052901e90100050601df0100052301db021a03050204060a34150201042c0f07010101120513d91800051d01c50100051d01ad02290818170115030a25060a0a0c0513a90203000013a7020100001393020f0404010e360418030a010b0c05022e00450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block48 (.nil))
      36 348 0x199b02120804050116020b0c31111f020b010901011205020000199302080405150194130416110a110105020e0519913000051d01ff0100054301f7021d0105191113051c1a110a170c0518f30203000018e5026913101b01180a0e30020d0a0c0518e1020b3234150125020902010a0518df0205000018c902010000189702100a04061c141815031403012004010103040301140518915d00051901e502051d08280e0801011816050f06010e0517e11400051901c5020e14041e2d030e060418020610010e0517c31400051b01990205021303023011040201040c06270903100517930203000017831c00055501f3020619130511070c2413050d0107010201100516ef1600051901df020d041f1108111f011105022907010e0516dd1400051b01c302041c0210071702041418180d02060301100516bf0203000016b51c000506019b02010000168f0201000015e302010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,2,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block49 (.nil))
      36 2566 0x22b702000aa726cd098601de93fdc388cd4a86d4c182ef46a3e2cdf48d17b6cbc4d1af16d2c7b1f08d0e8793dcb0e92f000701ce01d7dbf490a30290ccd7d8ed01a3c7ce9bdb52e8b8a48f26f8d5d5eb16cb83dba707e4f7c4af07c3d6c98d02b0ee94cd02a6d8b1e701b6f5a5fb78c6c1b73cfcb7a91bdbbc8710d0bdd108b5dced03fae48102a5f6b565adcd61fce71effa71dcaeb12ccb10ca0e50699bb02e8d501d8b36c9933c31dc1250aa779001a01ce01b60102000022a102000aa926cf098601debf8cc7f6a34a958497fce146b1b4c8b2e317bb91c2e6a116d6f9faf6e30e89f0f4f0c734000701d201d8d0a6faed029181cbf28301a3e7adc4b552f8c1d7c127809d90a516cfb4e9a907e6b983a107c591cde302b1a9aaa302a791cae901b798e69539000501d20188a2871be0ecc910d3dadf08b7ae8303fbc6af02a6afbb65c1a3628fe91f85a91dcaeb12cfff0ca0e5069ad502e99b01d8dd6c9933cd1dc1250aa93b001901d20122a002000604ee01af26d5098602f4c0e090949301dfc0b9d6bfa54ac0939ceab746daaab7eee517c8e3bda4f716e491d68ae50e9288beafe131000701ce01dbadbfbacb0292a0a8bdc501a4c6cbbec353a8ddf1d72796f3bfd316dcc893af07eafdbff707c9c2dbe502b2daeba502a8bd95ef01b883a6e339000506b501abe2a11bf0fe8f10ddb28908bca1c503fdedb902a7dacd65fca562c8ef1f97af1dcaeb12dae90ca0e5069ea302eaed01d9db6c9933eb1dc1260aaf3b001901ce0121df010100001f9b02000ad126f7098601e59db9a987db4cb4bde382c948c29bda989b1896899e888917aeedaffc9b0ec0b8deeb9f35000701ce01eae89fceb50299a3dfe9bb01a8e29ff2bd55b9fddba92897b2a1ad17a78b81d10884d6ed8907e2aeab9b02bac8dbdb02b089bf9101bcdeea9d7cdb84bd3ef4f8df1cccb6f11194a0f708d885bb048af5c702afa4b368cadb658c911ffdd11dcaeb13989708dcb905f5af02f4936d000601ce01951dc1250ad106001901ce011f9a010200001ee902000ad726fd098601e69ee6b7d0dd4cdfcce7f09f48eb91c9d49d18a3db98c6df17bc858b909d0ec8d0a8aab935000701cb01edc5b88e93029ac2bcb4fd01a9c1bdeccb55ea99f5bf28ae88d0db17b49eabd708899ba9df07e6dfb99d02bbfa9cdd02b1b58a9701bdc9aaeb39000501cb0198b8f91cdcc8b7119df8a108dcf8fd048d9cd102b0cfc56985dd65c597208fd71dcaeb13a38108e1af05f5af02f5e52f000601cb01b31dc1250ad706001a01cb01e801020000000add2783098601e7a093c699df4d8adbecddf5499487b9909f18b1ad9385b517c99ce6a49f0ed0e7f1e9d331000701ce01f0a2d0cdf1029be19980bf01aaa0dbe6d9569ab68fd528c4df808917c1b1d5dd088ddfe6b507eb90c79f02bdabdddf02b2e0d59d01beb3ebb97cdb84bd3fbbf9931cecd9fd11a7cfcb08e1ecbf048fc3db02b1fad769c0df65fe9d20a1dd1dcaeb13adeb08e6a505f5af02f7b76d000601ce01d11dc1250add06001901ce011eb7010100001df902000ae5278b098601e8cccfd9d0b74dc49ac8c5bd49cacfa38af718c3c58bd8fd17dae78abef70edbdcd3e8cb35000701ce01f3f49bf899029db4e9e59701ab9fd989c156dadbdd9d28e2fce9f117d2f68de50893e5e1fd07f0fcd9f702bf98b4b702b4c5b9a501bfc1eca178c6c1b73ddad8a11d829c8510ea988908a899f30492cd9302a29eab6a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf6d000501ce0135f91dc1250ae507001901ce011df802000501ce01f502000af7279d098601ebd0d785abbd4ec5c7d78ebf4ac5b0f1befd18ecbafb94ff1882ae9bfafd0ef4a3b0a6992e000601ce0104fc8be5b7b302a190ffc7dd01adbdb2f7eb57ebb0abdf29a6fff7fb17fab08bf708a1b397ff07fe9083fd02c3acf7bd02b8c89ab701c281ae8b7cdb84bd40d5e4d91db2d0d711d1ca8108f78bdd0499c2b102b7e0a56bc0bd67f5b720eff71dcaeb13dce165000601ce0102fec503000501ce0136d31dc1250af707001a01ce01f4010200001cb102000b8127a7098601eda8a29dcfeb4f8db689eff94b89cad5f8ab198398f1fdb91898ab899cab0f81f5aae4ef34000701ce0180d1e3cca502a399c4c5cb01aedc8fc3ad58bbdfacd929cce59c9d1890a5d28108a8fad2b90885b79bab02c5d4e3eb02bae697c101c3b2ef8d39000501ce0190faaf1dcdc3a111e1dbc708ffa1cb049dae9702b9fdc36ca2eb68d4c1218e811dcaeb13eee726000701ce0181a302000601ce01851dc1250b8106001901ce011cb002000501ce01d702000b8f27b5098601efd68bbfcfc54ff283eac5974be988afaf8519a382e58fd718b78d88cb850f9581d6a3812e00070283018780c7b6ab02a68bf1f5e501b0baaae0a359aca194b72a81d9b5b318aefdb48f08b3c58ad7088fd4bc8502c8f2fbc502bdf6c6cf01c5abb0c37cdb84bd41e3e5c11df396ef11f8a7a9098ad9e504a2ded902bd8ced6dacc569d9cf21b88f1dcaeb148889640007028301858d02000502830137cb1dc1250b8f0700190283011bd6010200001bbd02140901060f071901181c2404110c0e051bb71b00051901b10219142101150219100806070109020e051bab020300001b9902010000000b9f27c5098601f2af83e6bcf550e581a294a74cd69883a4b519c7b2d6b6e718daa1d180b50faaeb9aa0f14a000701ce018ea3de8afb02a9b393bf9501b2b8a5a5f35aacecafc72abe95898318d286a49f08bfd181e7089bace1b502cccca8f502c1c08edf01c7c7b29339000501ce01c2bbb11e9e9aff129290990997e39504a8f1c902c0d59d6ec9f56af1df21e89f1dcaeb14a4f926000701ce0189bd02000601ce019b1dc1250b9f06001a01ce01f7010100001acb02000ba727cd098601f3dbbff9f3cd519ebffdfbef4d8cdfed9f8d19d9cacf8aaf18ebebf59b8d0fb5dffc9fe934000701ce0191f5a9b5a302ab86e4a3ed01b3b7a2c8db5dfebce38516000601ce01e3cadca708c5d6fdaf08a198f48d02ceb8ffcd02c3a4f2e701c8d5b2fb7cdb84bd42f1e6a91eb3dd87129f84d1099ea7ed04abfb8102c2b9b56f98cd6bbde72280a71dcaeb14b3b148000701ce018bd502000601ce01c31dc1250ba706001a01ce01ca01000501ce01b502000bab27d1098601f4b1de83cef951bb9fabefd34da883e29cb919e2d6cbb49318f4d187a8b90fbb9aad9fa509a1ddc5c7fd0593de8f8ab702abf0ccd69901b3f6e19a8f5e9fddcad132a6f0aacf18ecacf8ab08c8d9fb9308a48efdb902cfafaaf902c497a4eb01c99cb3af7cdb84bd4389bbe51ebebe8b12a5beed09a1ca9904adbfdd02c3abc16fbff96be3eb228cab1dcaeb14bacd0ca0e505f5af038ce101cec76c9938d71dc1250bab09eb09c10983038101e701a5694d372321150f0b07050301131ab4010200001aa9020100001a89022a02021a09090501181503121d01020b0103010714051a830203000019cd020e0208120830090c031404180d010407100519c70203028b00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1259,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0x11930201000011830800050601fb0100052101f502130d2a0e0e02040d0432010902060701100510f11600051f01dd0100051f01db0218011c14110205141c03080a03010e0510d91400053901c70100050601c50100053301ad020c0d130c242102050d28030d0c0f00055001a502130103010c010b150259080513010e0510a314000521019d010005370197020f16031c181811020518080309020102100510950203000010910218090408281107340508010501010e05020000108f32000506018b0201000010830700050601fd020100000ff302010900430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1259,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block51 (.nil))
      36 291 0x13850200055301f9020f0a0201220806120614031504171901100512f71600051501ed021c30280601190b0f13040a0512eb1000051d01e10222190d1c100413010301121d010301120201120512df1800051d01c10100054c01b7022c0f021218033304080407020c0512b51200052f01af0208221a1817120121060707020c0502000012ad0218181c14080206060101231708050101100512ab02030000129702010000128702080808040c160e161802180416120401100512850203000011f55100050601e70100051c01cf02041814150712192e0601050702070e0502000011bb1700050601b30100050601ad0100050601a90100050601a50201000011a1020c2b01180b070501120303181803010c08011205119f02032000450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1259,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block52 (.nil))
      35 340 0x15d70200053601c5020704131904080c17012b050405100e0515c11400051701bf0201060c201876290f080806010c0515bd1200051d01b50201000015a30212260c18060e0329080909070c05159f1800051b019d026b0d1310190c17190b0c05050d0101011005159902030000158d021825040c1a06180e090514010c05158b2d00051b01f102091123190413010b21040208020b0101100514ef1600053701bd020e050914041714400f07010707010e0502000014af0201000014a50211071818042504030c080f0d09060703100514a10203000014a102051a0a0818065e150104041004180c0d1005149f4d00052501e90100050601df0100051f01db02040f04011413391c1613010101010e0513d91400051d01c50100051d01ad02110b1416050111320e020d010c0513a90203000013a9020100001393020d2c052f2d040306010705030c05022e00450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1259,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block53 (.nil))
      36 394 0x199d0201041802111f12030201180a020c020701060601010116050200001993020704022b041918240503040a060107011005193400057a0119810200055101f7020b0d1106010a0a04581b38070e010e0518f30203000018e5020401043002165e0f0a030b0d120811040101120518e1021207130518230a010211051a090d0201100518df0205000018cb0201000018970201010202010118470102090d410718281d0201040e050101180518916f00051b01e5023a0c0218160211010501300903010b01100517e11600051d01c70264060c061c10042902011403011802120401120517c31800051d0199021f230d110811040313051701020702070601120517930203000017831e00055101f50214031a060d0518180c08031b07010a05100516ef1600051b01df021518070e2211070b0507190408060601100516dd1600051501c30202220a061002047236190a0516bf1000051f01b702010000169d02040d0d14040a0a5c1b0401241f060e05169b02030000168f0201000015e302012800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,2,true⟩,⟨1259,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block54 (.nil))
      36 3238 0xaa726cd098602e5f4a2c1978101d6dfaea78de747caba8d84cd43f7d695d0a716d2c7b1f08d15f1eeb1c4a70dcb919df632000816cd01c3db89fce90287c0d5fec7019e8d99ff9152e8b8a48f25d2b0edc116cb83dba707c3d6c98d07a3c3cfa702b0ee94cd02a6d8b1e701b6f5a538000516cd013cfcb7a91bdbbc8710d0bdd108b5dced03fae48102a5f6b565adcd61fce71effa71dcaeb12ccb10ca0e50699bb02e8d501d8b36c9933c31dc1260aa73c001a01d20105089201000aa926cf098602e6b9de86a3af01d789859daee947d8acb4baa34484edf0e4a916d6f9faf6e315f68e98b0a90dcde2e3add533000701d501c4cbcbe4c70287f3e8a289019eabf1e19f52f8c1d7c125d9d884ef16cfb4e9a907c591cde307a4f8b5a902b1a9aaa302a791cae901b798e69539000501d50188a2871be0ecc910d3dadf08b7ae8303fbc6af02a6afbb65c1a3628fe91f85a91dcaeb12cfff0ca0e5069ad502e99b01d8dd6c9933cd1dc1260aa93b001901d50122a10101000021e102000aaf26d5098602e88a90d5c8b901d8868a8091ef488283aadba544acb582a0af16e491d68ae51682edccf4af0dd5d7b3d3a33c000701d201c79d919be102898d9f8ccf019f87f987c953a8ddf1d725efcdcaf916dcc893af07c9c2dbe507a996e7af02b2daeba502a8bd95ef01b883a6e378c6c1b73dabe2a11bf0fe8f10ddb28908bca1c503fdedb902a7dacd65fca562c8ef1f97af1dcaeb12dae90ca0e5069ea302eaed01d9db6c9933eb1dc1260aaf79001901d20121e002000603a001d126f7098602f1a784ec9ac701ddcacfdac39149ee9ac8ebdb468cc88ff4d117aeedaffc9b16cb8aa1a0d10e82c1cffddd31000701ce01d695efff9f028ff2d5e8b101a391cd8bb755b9fddba926ebe7d88717a78b81d107e2aeab9b07c198add102bac8dbdb02b089bf9101bcdeea9d78c6c1b73ef4f8df1cccb6f11194a0f708d885bb048af5c702afa4b368cadb658c911ffdd11dcaeb13989708dcb905f5af02f4936d000601ce01951dc1260ad106001901ce011f9b010100001ee902000ad726fd098601dec7d4bda6974a97f1bf8cdd46b48fa1b0d717bc858b909d16d7e9d5e4d70e8ab6a0a3ab35000701cb01d8e7b5b6b902918c8cd2f701a3edd4b1e155ea99f5bf2781dd9e9117b49eabd707e6dfb99d07c5b6dfd702bbfa9cdd02b1b58a9701bdc9aaeb39000501cb0198b8f91cdcc8b7119df8a108dcf8fd048d9cd102b0cfc56985dd65c597208fd71dcaeb13a38108e1af05f5af02f5e52f000601cb01b31dc1250ad706001a01cb01e80100050ced010add2783098601dfc4d9a0899d4ac1c8b5addf46dbd6b2ecdd17c99ce6a49f16e4c98aa8dd0e92aaf0c8f92b000701ce01dbb8faedd30292a5c3bdbd01a4c9dbd88b569ab68fd52797d2e49b17c1b1d5dd07eb90c79f07c9d591dd02bdabdddf02b2e0d59d01beb3ebb978c6c1b73fbbf9931cecd9fd11a7cfcb08e1ecbf048fc3db02b1fad769c0df65fe9d20a1dd1dcaeb13adeb08e6a505f5af02f7b76d000601ce01d11dc1250add06001901ce011eb7010100001df902000ae5278b098601e0ebb4f98da54af991d384b74790b59fbce517dae78abef716f5c8a5d8e50e9cf186a5e135000701ce01defb828ccb0293f28ccbc501a5c4bae0c356dadbdd9d27b4efc1d317d2f68de507f0fcd9f707cfa8a9e502bf98b4b702b4c5b9a501bfc1eca174c3e0a538a0f3ef1d829c850fabf1870884d9d90492cd930298c7816a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf6d000501ce0135f91dc1250ae507001901ce011df802000501ce01f502000af7279d098601e3e2c3a1b6b74bf696b5e7bd48878ad3f0f71882ae9bfafd179be6c3a4f70eb4cef796cb2e000701ce01e6efd2b2990297beb18b9701a7d8d0d3c157ebb0abdf27f6d093f117fab08bf707fe9083fd07dc83bff702c3acf7bd02b8c89ab701c281ae8b78c6c1b740d5e4d91db2d0d711d1ca8108f78bdd0499c2b102b7e0a56bc0bd67f5b720eff71dcaeb13dce164000601ce0102fec503000501ce0136d31dc1250af707001a01ce01f4010200001cb102000b8127a7098601e5b2f5f0dbc14cbbd1faf3eb48c9819bd5811898ab899cab17b185c5c1810ec1e6d2aacd34000701ce01eba29bb8ef0299be8cbce101a8f287be8758bbdfacd9289b9488d71890a5d2810885b79bab07e38bbe8102c5d4e3eb02bae697c101c3b2ef8d39000501ce0190faaf1dcdc3a111e1dbc709a6ff990f000501ce01b9fdc36ca2eb68d4c1218e811dcaeb13eee712000701ce0181a302000601ce01851dc1250b8106001901ce011cb002000501ce01d702000b8f27b5098601e7d6d6acc2cf4d9cf28eebc549a5a799e18f18b78d88cb8517cee495b58f0ed4a1b8ad832e000701ce01f1b5e88f81029ca48cb5af01aac8edece959aca194b716000601ce01aefdb48f088fd4bc8507ecfd888f02c8f2fbc502bdf6c6cf01c5abb0c31d000501ce01e3e5c11df396ef11f8a7a909b2e9f70f000601ce018ced6dacc569d9cf21b88f1dcaeb14888911000701ce01858d02000601ce01cb1dc1250b8f06001a01ce01d601000501ce01bf02000b9327b9098601e8aa849984d34db8d6ddd6f149bfd6d0899318bff29ad8b117d7a3e38d930ed9c4c39bb72e000701ce01f396ebdebd029d8ab0fcb301ab869db18559ccb3fb9b16000601ce01b7dfd0930892cac5b107efe6d49302c9e9a6f102bee8f8d301c5f2b0f778c6c1b741fbbafd1dfdf7f311fee1c509b69adb31000501ce01bdfef96dd3f169ffd321c4931dcaeb148fa512000801ce019901000601ce01df1dc1250b9306001a01ce01be01000501ce01b302000b9527bb098601e8d3db8fa5d54dc6c9858cc749cceeab9d9518c4a4e3df8717dbc3c9f9950edc9688d2d12e000701ce01f487adc69b029dbdc39ff501aba4f5939359dcbdaecd16000601ce01bc90de95089485ca8707f19bba9502caa4bcc702bfa291d501c695f1911d000501ce0187a5db1e83a8b51281fed309b7f38d0f000501ce01beb7ff6de7c76a92d521ca951dcaeb1492f312000701ce0186df02000601ce01e91dc1250b9506001a01ce01b2010200001b9b02000b9927bf098601e9a788fbe7d94de2add3f7f349e79de1c59918cd89f5ecb317e48397d1990ee1b993c18534000701cb01f5e8b195d7029ea3e7e6f901abe2a4d7af59fcd095b116000601cb01c4f2fa990896fbd3b307f485869902cb9ae7f302c094c3d901c6dcf1c51d000501cb019efb971e8e89b91288b8ef09bba3f10f000501cb01bfaa8b6e8ef36ab8d921d6991dcaeb149a8f12000701cb0187eb02000501cb0137fd1dc1250b9907001901cb011b9a01020000000b9f27c5098601eaa48ddecadf4e8c84ca98f54a8ee4f3819f18daa1d180b517f0e2cc959f0ee9ade3e6d332000701ce01f8b9f6ccf1029fbd9ed1bf01acbeabfdd95aacecafc716000601ce01d286a49f089bace1b507f8a3b89f02cccca8f502c1c08edf01c7c7b2931d000501ce01c2bbb11e9e9aff1292909909c0ad870f000501ce01c0d59d6ec9f56af1df21e89f1dcaeb14a4f912000701ce0189bd02000601ce019b1dc1250b9f06001a01ce01f7010100001acb02000ba727cd098601ebcae9b7cee74ec3cde7efcd4ac3c3dfd1a718ebebf59b8d1881e1e7c5a70ef3f3f9c3bb34000701ce01fbfbfdebe902a189e7dfc701adb98b86915aed91fd8f16000601ce01e3cadca708a198f48d07fdf6d0a702ceb8ffcd02c3a4f2e701c8d5b2fb78c6c1b742f1e6a91eb3dd87129f84d109c78ecf31000501ce01c2b9b56f98cd6bbde72280a71dcaeb14b3b112000701ce018bd502000601ce01c31dc1250ba706001a01ce01ca01000501ce01b502000bab27d1098601ec9e97a490eb4edfb2b6daf94addf395f9ab18f4d187a8b9188aa1b59dab0ef99784b1ef2e000601d40104fddd81bba502a1f08ca6cb01adf6bacaad5b8da4e3f317000601d401ecacf8ab08a48efdb90880e09cab02cfafaaf902c497a4eb01c99cb3af1d000501d40189bbe51ebebe8b12a5beed09cabfb304f8e58702c3abc16fbff96be3eb228cab1dcaeb14bacd26000701d4018ce102000601d401d71dc1250bab06001a01d401b4010200001aa9020100001a8b02000bb327d9098601edc4f2fd94f34f96fbd4b1d14b92d282c9b319869babc391189ba0d0cdb30f83dd9a8ed708fa96b48bf705819f88da9d02a3bcd5b4d301aef199d2e55bcdcab1bb30d089fbed18fdf1b0b308a9fb90910886b3b4b302d19c81d102c5fc88f301caaab49778c6c1b743b8e6dd1ed4809312b2b3a509d1a0fb058ed0ad02c58fd9708ed16caff322a4b31dcaeb14c9850ca0e505f5af038ef901cec76c9938ff1dc1250bb309eb09c10983038101e701a5694d372321150f0b07050301131a8a0102000019cd020f09040e0a0b25180a0e180603100e0519c7020301f000450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1217component_15Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,true⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block45 (.cons rankEight1155Head1217component_15Block50 (.nil)))
      18 2966 0x70fca0101d78ac1dd89bf47d8eb9f83954485a9c1cfff13000611c40116d78deb9ad50600070fab01cdeed9f6b30697e0eed8dd04c4cfc8d2910287f5cfc89f019eacfcc4f91d00050fc20125d9f98aa90500060fc701c5989bd50400050fc201050fd1010501d8011511c9010501d801ead2bb03000501d80190bf60dfb905001b0ffc012601001c0ffc01d50101000005000711ec0102e78486cdf1a301d7b5d0e1f79547e79af5fd874492fbbc8ed51a0006139e0116dbd3e9afc706000711c601d0cbf2b6910698ffcba49f04c5c3fbbcdb0288aac3e1b5019eccdbedd31d000511dd0125e1c0c4e305000611e201c6d9dac704000511dd010511e7010501d8011511e7010501d801ebb4e903000501d801a49560dfb905003811e701b70101000005000713aa0102e893e3b3b49701d88beeebd2c14883faa3f0eb44ae9fb18c811a000615a90116e4dfe5d9ab060007138401d686a3b5cd069bbd84bba304c7ace191ef028994ac93e1019f8c9abf871d0005139b0125f0cfb9d705000613a001c9dcd8ab07a9aff508000613aa010501d1011615ae01a899f303000513e101a29eab62cbc160dfb909001b13e1012701001c13e101fd010103000915ae0101d98d9bfa9bc348af89a8dec144d795a0c88313000617ba0116f2b1e09881060007158f01de9decf4e7069f999a9de904ca89f9d1cd028ab388dfa3019febb8b9951d000515a6012687a5e98505000615ab01cea1958104000515a6010515b5010501d4011517bf010501d401efa0cf03000501d40186c360dfb905001b15f4012601001c15f401a901010000258f02000a8b26b1098601d9b8aaff899948bdb8ffd8b344e4e79b86d942bf8a99b88b16f6f7deacf3169583b392d90de0fb85b4c506a0b7f6e9ab04cafeacbc97028ae7fcf8b901a08b97e1ef5187b4d4d3268eeda3bf168dd4978b07cfe2d3f307af9c87d902aab1e59970000701d40184a38f51b0bec13bd6e1851b9094eb10a3a68d13000501d401f082fd03000501d4019a9960dfb91eab8b1dcaeb1299ed08a3830688cf02e18101d3e76c9932b71cc3260a8b23001a10bc018e0102000024bf02000a9126b7098601dab9d88dd29b48e8c884c689458ddd8ac2db42e6d1aaf4911784c9d8ebc916a29b8ea6db0de992cef3df06a4948ccbf104cddbc4fbf5028c86d9c3fb01a0eab5dbfd51b7d0eee926a5c3d2ed169ae7c19107d4a790c907b3cd95db02abe3a69b70000601d201b3eee3dd51e0f3933bfaa19f1ba0a6b110acfdb714000501d201f2aa8703000501d201d59b60dfb91ebd911dcaeb12a4d708a7f9068c9d02e2d301d4e56c9932d51cc3260a9123001a01d201be01000603a7019526bb098602ed9ac4fca1a101db8ff697adc74985a7b2b9ed45a980ffc087178dd5d595ad16ab80a0b4870deeccfff39b31000701d501cfc4aad189028cf0c1f6a701a1a9f4adb151d7e3d5cd26b4d2c7e116a3c9dd9507d7aa8ead07b6c39f8702acd9d1c702a2ff8ab901b4b5e49139000501d50191f6db1bab87b510b3b7d308a899f303f3eee302a29eab63fcc760dfb91ec9951dcaeb12abf308ab9d068ed102e3df01d5b96c9932e91cc3260a953b001901d501248b0101000023f302000a9726bd098602ede2b3af82db01dbbb859c9b9d4993d789b3df45b6d2f9fedd17929bd3aa9f16afb2e9badd0df1aa98b2f93c000701d201d0b8ddbbd3028da5b68fbd01a1c9d3d68b51e7ed88ff26bc9a829b16a7faeb9707d8ebcd9f07b7fea3dd02ad94e79d02a38ee9d701b4d9a4ab39000501d2019de1b91bb0b7f710b6d4e108a8d3bd03f4d19102a2ae8564909d60e4d71ecf971dcaeb12afc10ca0e5068feb02e4a501d5e36c9932f31cc3260a973b001a01d201f201020000000a9b26c1098602eef29094c5cf01dc91a3a5f6c949b0b6b7a7c345d1f6eefc89179ba7cfd48316b897fbc8890df6e4c9b2b509a1ddc5c7fd04d2a1c390e7028e8f9ec1e901a28992a7bf5287ffefe326cba8f78f16b0dd879b07dbeecb8307baf4ad8902ae8b92c902a4819bdb01b5a0a4df78c6c1b73cb5b6f51bbb98fb10bd8efd08abf5e903f695ed02a3a09164b7c9618adb1edb9b1dcaeb12b6dd0ca0e506929f02e5b101d6b76c9933871cc3260a9b01b8001902da0123c101010400100101120f8e010f1e06101903022c03010e0b0c0d00051a0109010302170118165c110a0201090b1b030e04051415000901010503f301c7020003001202990109b2d7bae1db06000c0293010390f2bea0c9060007028d01f0c4d8c6df0500060287016daaee88f10500050282013382f7d0f905001901fd01050789010a01f801050789010501f30101ab97c98b0500050789017ebfa19b7aa38fd1080005078901bfc3d74de7e78507000507890183f5f33987edd938a0f3ef0b003501cd013209fd03001a03c301c6010a060110020e1504010315050702020d0101120541e2e49babfd09fd26a3098615f6a1b3e3ff0d93e0ebef9905fdac82be9704b1a0a3fab301ff8ed694dd019988e6f2eb5096f2ecf524b8fa82fb15eefcb4fd07a4fee6ff06f5bae8bd06d7f5edb702a793cdbf029da7a4bd01b18be1d950bfc3d73b83f5f31aeac19d108cdaab0893b49f03ead2bb029cc8b76290bf5eedbd1e80fd1dcaeb1280cb0897c506809902dd9701d1c168cb31f11cc32209fd01b3001a03b201a3010400000c03040401012e01190e1e02021311010b01120000001b0006039a010000000026a9020008001201d80109b4c8c7e4c906000c01d2010391c2eda1c306000701cc01f0f4f4e0f505000601c6016dc0e3cefb05000501c101338d94f1d305006501bc012701001b01bc0126a801139b0241effbf6bfff09ff26a5098615fad3fcead50d96b2b1a6b305fec5b9a8dd04b290e5e29101ffc1e8b89f0199a7bed4f950a6fca0a724c0a19aa915f3adc2ff07a6b9ebd506f6eca9bf06d9a1b8bd02a7cee395029de0bdbf01b1afa1f350cfd59d3b8fe0d11aeff1df108ff7b9089585b503ebb4e9029d81bd62a4955f80bf1e86ff1dcaeb1284990899970681b302dddd01d1eb68cb31fb1cc32209ff01a300190296011394010400000107008125ef02000e001202a50109b8aae1eaa506000c029f010392e3cba3b7060007029901f1d5ad95a10500060293016deccedb8f050005028e0133a1cfb3870500190289010503dc010a0284010503dc010501ff0101abfec2f505000603dc018baae57aecd4af78c6c1b750eff8a94e96ccfb13000503dc01a7b68d39aa96a707000503dc01aeb8f728f9c6e52897c0bd0b003501cd01350a8303001a03e401ee01060707100d02011d0101010a0612060106021205428aabace8830a8326a909861683b98ef8810d9bd5bc94e70680f8a6fde904b3f1e9b1cd0280a88cffa30199e4ee999550c78f878b24ceefc98515fc8fdf8307a9aff58106f9cfabc306dbf8cec902a8c58ec1029ed2efc301b1f6a2a750eff8a93ba7b68d1afad2e31096b1d50898a7e103ecf9c5029df3c962cbc15fa6c31e93831dcaeb128bb5089cbb0683e702dee901d2bf68cb328f1cc3220a8301b3001a03e201f7010400000006001202ab0109bdfe88f2ef06000c02a5010394d4d8a6a5060007029f01f2e681e3e30500060299016eaeafadad05000502940133c0a79595050019028f0106cbedca8105000a028a010299a4c3ab05000502850101ace5bcdf01a8e2dbcd7fd7b4af7bb6998d78c6c1b751a0acfb4ec5b2f14cdbb5a33bcaf6a739ccbef538a0f3ef2ac7e6e5299288af2897c0bd1b8ae4a91a9790fb19c991e146003101cb013701001b01cb01259b0142070103032010100905110109050201100542b1f2bea4890a8926af09861690d0ea8c830da3ca8cbab50684c4cbbdbb04b6c3aee8e70281c1c3e9e9019ac0f5bfbf50f7aba1a124e4e58f8f1689a3898907ade1838306fde3eec906dffbafdb02a9f6cfc3029ffebac901b2e0e2f551a0acfb3bcaf6a71b8ae4a910a088ff089d9ba303efa0cf029f9edb6386c35fdfc91ea5891dcaeb12969f08a1b10687b502e0bb01d3bd6c9932ad1cc3220a8909eb09c10983038101e701a5694d372321150f0b070503011312cd010301cf00110101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block57 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1261,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1217component_15Block37 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1217component_15Block8 (.cons rankEight1155Head1217component_15Block13 (.cons rankEight1155Head1217component_15Block18 (.nil)))))))
      12 1216 0x23eb020008058a0102e1d5e594e6f101d499eff2f0f746ddfad0fafd1400060589013ff095e3848906000605890115a5b1f6ac830600330bfc018a8da38304000f0c810174c3e0a50400390583012701001c058301ea01000c058301d598f2f58ee54788a6a784f70c00060589014096b480d09b06000605890115b291aaf0890dbec9f9f9a10690e7b7b78f04bfc3a8d38b0285cd92bd85019cfb8b8b8324000505830125afcbe49305000505830105058801078eabd5890500060583019ffebac904000505830174c3e0a50400560583019f01010000238702080008058001d5c39ecb98df4796b4eeb2f50c000605860140a393b594a106000605860115b6b191dc8b0dc1a0eddcd3069283a69ebd04c0b5cf9ef10286818cdfbf019d9aa19fd924000505800125b781e98905000505800105058501078fe0bb8b050006058001a0b7d3cb04000505800174c3e0a504005605800186010203000c05800123e90203000705970101df81d19abfc94aab9b88eac346c6bae9858913000606f90117c293cdd78306000604f8010e8e8be1e7b506b4f9db80bb04da83f5f7e70291d39eaae901a498abe6bf1e0005058f01278bf2868f050006059401e8e3ce8307b8a1f7080006059e010501d1014206fe012601001c05c201e801020000000a8926c3098601e08790c582db4ad7daecabc946f0d8b6d39b43b8f1e1dea517d09dbcf18916bdd0cb9fb70e96c4f1aa9f06b8e590cdb104dceca5e3b50292f785c4bb01a4fad08fbd529bf3c2dd27a3a5aead16b693efa507edbad68907bcdbfab702aed4b4f76d000701d101cc9fe152c5c8cf3cc48acb1bc1edc510c18ec3089d9ba303f78fd3029f9edb64cff75fdfc91ea5891e86ff12969f08a1b10687b502e0bb01d3bd68cb32ad1cc3260a8943001a01d1019d01000501d1010a8b26c5098601e0b3d0a8c3e14ae6c5b896cb46fee2a5eda143c6a4a4cf9f17d4f68ccf8b16c28c8c9ab50e99ada195ed06ba88f7e78304dde4b5dccf0293add2cd8101a59bb1c7e752ac9dcdc727ab8be6b716bacdf29f07ef82ae8b07be99fbb502af90c2f502aca7ef8101b5f0a89352d5fafd3cd08db11bc7a8ff10c4b299089eecb903f7f3c9029fd7e164e3f55ff2cb1eab8b1e86ff1299ed08a3830688cf02e18101d3e768cb32b71cc3260a8b01b1001a02a00185010103000c03dc010e09040216032f170e0c0e07031503011011000a03bf011202810109cbc3df81d106000c01fb01039996caab9b06000701f501f5c0dfe6dd05000601ef016fcbfd809305000501ea013489edc4ab05001901e50106d9a1b8bd05000a01e001029de0bdbf05000501db0101abfec2f501abb9f1d901818de0917aecd4af7abbd19b5294b1c54e96ccfb4df7b3d723003901bc013001001b01bc0123db0111ef024390da998bb70a8326bd098616b09e88aebd0db6c59ecf8b068d93eb818504bcecb4efd90284b1a3d5d7019c9dc8cd8151eaf5a29f2599a9d5b116a8e5e6b707b8a1f7bd0787e0a0f706dbf8cec902ada08afd029ed2efc301b4e086cb5294b1c53ca082991bb1bb9710b7a3c10898a7e103f4e3f1029df3c96493fd5fa6c31e93831e86ff128bb5089cbb0683e702dee901d2bf68cb328f1cc3220a8309ff09c10983038101e701a5694d372321150f0b070503011311ed010301c000130101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1217component_15Block58 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1217component_15Block57 hcut03 hcut04) (.cons rankEight1155Head1217component_15Block56 (.cons rankEight1155Head1217component_15Block55 (.nil))))))
      24 1793 0x26d7020009fd26a3098602dac1c09693bb01cff48cf3d8bd45a6d9d19dbf41e2e49babfd3fc9f7c5b7f715f6a1b3e3ff1598d2c1e7fd0d93e0ebef9905fdac82be9704b1a0a3fab301ff8ed694dd019988e6f2eb5096f2ecf524b8fa82fb15eefcb4fd07a4fee6ff0785eef0fd02a793cdbf029da7a4bd01b18be1d97c000501d80183f5f31aeac19d108cdaab0893b49f03ead2bb029cc8b76290bf5eedbd1e80fd1dcaeb1280cb0897c506809902dd9701d1c168cb31f11cc32709fd3b001a01d801d6010005058e0109ff26a5098602db86fbdb9fe901d09de3e9f9bf45b4cbf8d39541effbf6bfff3fd6d6f9fbfd15fad3fcead5159cf2a8d3ff0d96b2b1a6b305fec5b9a8dd04b290e5e29101ffc1e8b89f0199a7bed4f950a6fca0a724c0a19aa915f3adc2ff07a6b9ebd50787a3d6ff02a7cee395029de0bdbf01b1afa1f378000501db018fe0d11aeff1df108ff7b9089585b503ebb4e9029d81bd62a4955f80bf1e86ff1dcaeb1284990899970681b302dddd01d1eb68cb31fb1cc32709ff3b001901db0126b90101000025ff02000a8326a9098602dc91f2e5b8c501d0f191d6bbc345d0b0c7bec1428aabace8833ff095e384891683b98ef88115a5b1f6ac830d9bd5bc94e70680f8a6fde904b3f1e9b1cd0280a88cffa30199e4ee999550c78f878b24ceefc98515fc8fdf8307a9aff581078a8da38302a8c58ec1029ed2efc301b1f6a2a70182000501db01a7b68d1afad2e31096b1d50898a7e103ecf9c5029df3c962cbc15fa6c31e93831dcaeb128bb5089cbb0683e702dee901d2bf68cb328f1cc3270a833b001a01db01fe0102000025ab02000a8926af098602dde2a5b4ddcf01d1ee96b99ec945fa87bddfc342b1f2bea4894096b480d09b1690d0ea8c8315b291aaf0890da3ca8cbab50684c4cbbdbb04b6c3aee8e70281c1c3e9e9019ac0f5bfbf50f7aba1a124e4e58f8f1689a3898907ade18383078eabd58902a9f6cfc3029ffebac901b2e0e2f50181000501d801caf6a71b8ae4a910a088ff089d9ba303efa0cf029f9edb6386c35fdfc91ea5891dcaeb12969f08a1b10687b502e0bb01d3bd6c9932ad1cc3270a893b001a01d801aa01000604ff018b26b1098602dea7e0f9e9fd01d297edafbfcb4687f9e5959942bf8a99b88b40a393b594a1169583b392d915b6b191dc8b0da69bd1f1cf0685de82a88104b7b3f0d0c50281f4d68dab019adfcda1cd5187b4d4d324ec8ca6bd168dd4978b07af9c87d9078fe0bb8b02aab1e59902a0b7d3cb01b384a38f77000501d201d6e1851b9094eb10a3a68d089eecb903f082fd029fd7e1639a995ff2cb1eab8b1dcaeb1299ed08a3830688cf02e18101d3e76c9932b71cc3270a8b3b001901d201258f01010000000a9126b7098602dff893c98f8701d394f292a2d146b1d0dbb69b42e6d1aaf49116a29b8ea6db15c390c6a0910dae90a2979d39000701d501ba85b687df02838e8cf7f1019bbbd4c7f751b7d0eee9258281ecc7169ae7c19107b3cd95db0793feed9102abe3a69b02a1e39ed101b3eee3dd74c3e0a53bfaa19f1ba0a6b110acfdb708a3dffb03f2aa8702a182f363d59b60abd11ebd911dcaeb12a4d708a7f9068c9d02e2d301d4e56c9932d51cc3260a9179001a01d501bf01010000248d02000a9526bb098602e1838ad3a7e301d3e89ffee4d546cdb5aaa1c7438180e19c9516ab80a0b48715cbd093f8950db3b3ad85d13b000701d201bbe6b9d79b0283f4b1bef5019bf9848c9351d7e3d5cd2590d09ba316a3c9dd9507b6c39f870796e8b99502acd9d1c702a2d5d0d501b4b5e49139000501d20191f6db1bab87b510b3b7d308a782a703f3eee302a1f4ff63fcc760d1d51ec9951dcaeb12abf308ab9d068ed102e3df01d5b96c9932e91cc3260a953b001901d201248c02000503a7010a9726bd098602e1c8c698b49101d491f6f585d746dba7d1d79d438e98bcb09716afb2e9badd15cfeffae4970db684f2bceb32000701d501bcd6fbbef90284a7c3e2b7019c97dbeea151e7ed88ff2597f7b2d116a7faeb9707b7fea3dd07989d9f9702ad94e79d02a38ee9d701b4d9a4ab39000501d5019de1b91bb0b7f710b6d4e108a8d3bd03f4d19102a2ae8564909d60e4d71ecf971dcaeb12afc10ca0e5068feb02e4a501d5e36c9932f31cc3260a973b001a01d501f30101000023c302000a9b26c1098602e2d3bda2cced01d4e5a4e1c7db46f78ca0c2c943a8c7f2d89b16b897fbc88915d8afc8bc9b0dbba7fdab9f08fa96b48bf704beb7ff8eb502858de8a9bb019cd58bb2bd5287ffefe325a6c5e1ad16b0dd879b07baf4ad89079b86eb9b02ae8b92c902a4819bdb01b5a0a4df78c6c1b73cb5b6f51bbb98fb10bd8efd08abf5e903f695ed02a3a09164b7c9618adb1edb9b1dcaeb12b6dd0ca0e506929f02e5b101d6b76c9933871cc3260a9b09eb09c10983038101e701a5694d372321150f0b070503011323c2010201d8002f0101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1217component_15_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1217,1,false⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1217component_15Block58 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false)] 1285 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1217,1,false)] 1233 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1217component_15_closed hcut01 hcut02 hcut03 hcut04)
