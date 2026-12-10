import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H2_R2_H2_R1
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
  private theorem rankEight1155Head1307component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1447,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2486 0xcd32b8f098614caf2afaef109add6f2cfbf06eea68fe4fb038f9cfbc59501efc4ca8ff37dbca6e9ed398491d383229c8acbb50bb483c3e70a8a9dc7ef098db383c303ae89eda50384bbd6c1028285f4e352000601b601d8de8d278cc48f159899d50b8cd6cb05caf7b913000501b6018efea573b79d2685d32280a716e9e50f000701b601bad902000601b6019f21f5210cd306001a01b601e70100050d8e01e502000cd52b91098614ce9380d9c709af94a39d8906efb1809ded038fdc8bdf8301efeaba9fb57dd092a8eb398d93fba522a1bf96e30bb5eab2a10a8be9c9d9098eeba6e503aecdedf30384f98cf70282aedbc554000501b6014de582cb2792dbb9159bc6c30b8eb79d05cbe8bf14000601b60194f373b79d268bd52280a716edb30e000701b601bb9f02000601b601a921f5210cd506001a01b601e401000504d201dd02000cdb2b97098614d7f4f4d9c909b3ccb585e706f2d1d1c8c3039199bcaccd01f0dc8acdfb7e8bd4e5e539a89af48b22b1dcf8ed0bbb9efdcf0a90cdcf9709939490cb03b099efdd0386b1b0990283a98feb54000601e70189f08527a5a1b715a5cd8d0b93d99305cebbd113000501e7018fd8dd73b79d269ddb2280a716f89d0f000701e701bcf102000601e701c721f5210cdb06001a01e701dc01020000160119050c3104010118160203060a02030112000000160302020106122f0113020101012b040105132e000c05f3010ce52ba1098614e8988baef709baffa889d906f88883e4fd0393d58dadf301f299bb9bc57eeeeea0db39d5a6bdb522cce3f1d30bc4a1a5f10a98c9d8a9099aadc0f503b2edf2e30388e4c0a70284f591d551000501b5014ec7a6bb27c4968915b6adb30b9cbcad05d2f0ef14000501b50190c9e373b79d26bbe52280a7178aa30f000701b501bfcf02000501b5013ff921f5210ce507001a01b501cf01010300060ee9010eb702000cf92bb5098609c9e58e91bd0782f4e89df10398ccafb0bf01f5949cb6d90180b5a196c73aafbdd0892382f1e39f0bd6a5f6b50aa8c1eacd09a8e0a1c903b895f8ef038dcae0c302888d95a90194e698b14fc293a72881ffad15d7edff0bae82e105dbdbab69000601b001abef74e7eb26f7f92280a717aeaf0e000701b001c58b02000601b001dd21f5200cf906001a01b001b6010200000eaf02000cff2bbb098609ce9d9ffa9b078695b9c8c7039a89dffe8901f685ece59f0180f0e3d3c13acac4c8ef23938fc5a90bdbdac1e30aada5f08b09ad898baf03b9e1fad9038f8383e5028987c9cf78bdd08159000501ad01eee5f903000901ad0197a7f903000501ad0192efd9759dfd2789ff2280a717b9990f000701ad01c6dd02000501ad0140fb21f5200cff07001a01ad01ae010006078001832bbf098609d1988195af0788ab9abaab039b8880b1e501f6d1cd84a3018198bad1bd3adcc999b3239df8dc850bdfa89ed70ab0bdf3df09aff9d1f303bae9fbf5038ffdf0d10289d9979378e2dbfd45b89cb925faba9557000901db0198f49503000601db019cf575c2892796832280a717c0b50e000701db01c7e902000601db018f21f5200d8306001a01db01a901010000100b040202051028211b18190c0000001a0502010205130912060f18181502010c0b0101142a000a0bc3010d852bc1098609d2d5b1e2f90789b68af39d039bc790cbd301f6f7bd93e50181aca690bb3ae5cbc1d523a3ada7b30be18f8d910ab289f5c909b1b1f59503bbadfcc30390bba787028a81fdf578f5a1fb50000501a70180a4a303000901a70199daa303000501a70193b3c375d48f279c852280a717c4830f000701a701c8af02000501a701419921f5200d8507001a01a701a701000601a7019d2bd909860796b8d09df503a1bcd381fb01fabdfecdfd01839ab084a33bd1e7a4ed23e4a4afdb0bf6e1bac90ac59a8bc109c2d59cad03c1de83eb03969cb48f028debcf8d7ad3e9e349000501a701c69dcb03000901a701a3a3cb03000601a701c2eb77acd727e49d2280a717efab0e000701a701cef702000601a7019121f51f0d9d06001a01a7018b01010000000da12bdd09860798ceb18fd903a2baf3b5d701fb89deed810183c287829f3be3ebf5b123ef8dc6b70bfaaf97bd0ac8b28f9509c5c5e2f103c2e68587039797a0fb028ebd9cd17af8f5df50000501aa01d1f1e703000901aa01a4efe703000501aa0195f08777d0e327f0a12280a717f6c70f000801aa018301000601aa01a521f51f0da106001a01aa0187010100000e8502000da32bdf09860799d9a1c8cb03a2fa83cfc501fbafcefcc30183d5f2c19d3becee9dd323f4c291e50bfc9685f70ac9fe90ff09c6fe869303c3aa85d50397d4d7b1028ee683b37b8bbbdd53000501a701d7dbf503000901a701a5d5f503000601a70186d577e2e927f6a32280a717fa950e000701a701d0c902000601a701af21f51f0da306001901a7010e840200050697010dad2be90986079f8fd3e58503a5b5d4d0eb01fcecffca8d0184b98bfc933c99f9e6fd248fc98acb0c8598ae990ad1fa9a9109ce97b6bd03c5fe88db039a87e7bf01f684d7d97be899d345b89cb926f4eebb12f887e109f5dfbf05a9d4bb02daa5d70196f7db78bd872894ad2280a7188c9b72000701a101d3a702000501a10142e121f51f0dad07001a01a101f9010100000ded02000db92bf5098603a8b0b5ebff01fed0a0a7990185b090f6873cd087d8c924b084cedf0c9081c4f50adbc2a58d35000701a101968caf03000601a101c3f797cb04000901a101f7f2db03000901a101c7fe8d0197ffaf0189a5835c91d128b8b918a1ef14000701a101d6cb02000601a1019d21f51d0db906001a01a101ec01000501a101eb02000dbb2bf7098603a8efc685ed01fef690b6db0185c3fcb5853cd98a80eb24b5b99a8d0c91e8b3af0add8ea6f72f0006019b01c9da8cfd040006019b01c494aa91040008019b0118fbcdc1040009019b01c8c1f7019895fd0189b9b95c91d128bebb18a5bd140007019b01d791020006019b01a721f51d0dbb06001a019b01ea010200000de102000dc52c8109860280b3c184a50186a795effb3d8695ca9524d0c092f30c9aeadbd10ae58ab0892f0006019301ccae9083040006019301b29ad6c30400090193018e93bf030009019301cb958901998783018a9fc75c91d128dcc518b7c3140007019301d9ef02000501930143d921f51c0dc507001a019301e001020000010700810dd902000dcd2c8909863daa9eeb9d24e692c0ab0ca28695b90aebbab7b10891cbaad703cebe92bb02db998e9d01b383fcfb5ed8a6e531ccddbb199cfed70dc3bcb306a882cb03cda4b10199e1bb018af19f5c91d128f4cd18c5fb0d94e706e6bb03dc8701edb37cad448121f51a0dcd0ba70a9b0983038101e701a5694d372321150f0b07050301130dd80102019600370101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1447,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block0 (.nil))
      31 2525 0xfff02000bf32aaf098620a38be4a38713aed3efaed108e6d4d5c3df06ba9bfaba9b02f7c6f1ebf501e1aac4a7937683ff9acd35d3a2c6a32098aeaa950addba8e8709bddcf08f08c8a5e6e30394c9d08502edb7a2a101f2dfb0835b000601bc018b86ed24e3e4af13f7b0b50ab8b7eb05a0c59913000501bc0186c1856baed923e4f32280a715bcc509e1ab06929f03a0b918000601bc01bf1ed1220bf306001a01bc01fe0100050ee001f102000bfb2ab7098620b8e5ad94ef13bbd6b4d9a908ecca97fa8706bec7bc9de302f9c3b2d3ad01e2c284e59b76d3ad96c535f7abe7ab20ae80d7cd0ae4d5c7ef09c48cf7b708ce86f3eb0396d9d2bd02efacfbf901f482cb8b5a000501e50149bc98e524fcc1d71484e3ed0abfbab305a489b1140005069701879bbd6bf6f123fcfb2280a715cafd09e7f306929f03a2d101d6b770a93be71ed1220bfb24001a01e5010512fd01080e0211131f0401181805020a020204100000000b082d0315291c010205070b01010e23000a12d8010c872ac3098620d9abdabfcb13cf9a9cd9ad08f5babbcbc306c588def38f02fcbe93eec101e4a5a5c2a777cab290b936adb9d8f720cebc9be10aefbedecb09cdd582b308d6d8c7b70399f1d69102f29dc2bd01f5f7b3d757000601bd0185f3d925a1cdd31498f1810ac9fe9f05a9afd502f1a2b70188a39173b79d24a1872280a715e0d127000701bd01a5f502000601bd01a31ed1220c8706001a01bd01db01000a08d2018d2ac9098620e9cef194f913d8fc90d9af08f9f2cdb4a106c8a9b09de502fdfbc4bc8b01e596f5f0ed7885f4cdb336c8c0d1dd20ded9fdeb0af4f3a9f909d2b987f108db81b19d039bbdd7fb02f3d5e5df01f6f1e7fd56000601bc01aae19325b493d114a2f7cb0acfa09505ac82e702f2da9d0188e6fb73b79d24b38d2280a715ebbb27000701bc01a7c702000601bc01c11ed1220c8d06001a01bc01d101000508cc01cb02000c912acd098620f4bbd5cded13dfbdb3aedb08fcedaecfb506cabf918fc902fef9e4efe701e5e2d68ff178adcbcbaf36dac5a2a120e9c394c70af8c186ed09d5d18bc508ddf1f7e1039cc5d99702f4d0d2cb01f7c3b5c15a000601b901c3aa8f25c0c2a514a9d1a70ad2e1b905ade4f302f3d4e10189949773b79d24bf912280a715f2d727000701b901a8d302000601b901d51ed1220c9106001a01b901ca01000602f301972ad309862184deeca39b13e99fa7aedd0981a5c0b89306cddfe2ba9f0380b795bdb101e6d4a6beb778e98e88a936f5cc9b8720f9e0f6d10afdf5d29b09dab5918308e29ae1c7039e91db8102f688f5ed01f8bde9e756000501ba014ae897c925d388a314b3d7f10ad883af05b0b88514000501ba0189d88173b79d24d1972280a715fdc10f000701ba01aaa502000501ba013cf31ed1220c9707001a01ba01c101000804a0010fb502000c9f2adb098613f6a1ecd9b509879b82eebb06d28ba49de70382b3d6a4e901e7ebe6fcbf79b8bc84a13799d5bc8f218fb3a4890b85918c8309e0e598ab08e7fbeecf03a0a1ddb902f7fecfc501f9e184ef55000601b30199a9c125ebe5cb14c18ba90adf85f705b3fc9d13000601b301b2b973b79d24e99f2280a7168bf90e000701b301acbd02000601b3019b1ed1210c9f06001a01b301b401000608c301a32adf098613fce38faee1098a95e489cf06d4a1858fcb0383b1f6d8c501e8b7c79bc379e093829d37abda8cd3219a9cbae50b88dee8f709e3fd9bff08eaecb59303a1a9ded502f8f9bcb101fab2d2b350000601b301b1f2bd25f8949f14c7e5850ae2c79b05b5dea913000501b3018adfd573b79d24f5a32280a71693950f000701b301adc902000601b301af1ed1210ca306001a01b301ad01010000000cab2ae709861489e5d4d9b909908ba6bff706d8ccc6f3930385aeb7bffd01e9cf87d9cb7aafc0fe9537cfe3addb21afeee89d0b8ffaa2df09eaada3a708f0cdc29b03a3b9e18d02faef968901fbd5edbb57000601b701e384b52690f1c714d598bd0ae9c9e305b9a2c113000601b701ba8d73b79d258dab2280a716a1cd0e000701b701afe102000601b701d71ed1210cab06001a01b701a1010103000604a301000caf2aeb09861490a6f7aee509938687db8b06dae2a7e4f70386acd7f3d901ea9ae7f8cf7ad797fc9137e1e7fe9f21bad7fef90b93c7ffd309edc5a6fb08f3be88df03a4c1e2a902fbea82f501fca7baff52000501b6014bfbcdb1269da09b14dbf2990aed8b8705bb84cd14000501b6018be7a973b79d2599af2280a716a8e90f000701b601b0ed02000501b6013deb1ed1210caf07001a01b6019b010100000f8702000cbd2af9098614a78bb0d9bf099db3dbfa9106e2aebaf3950389e6c9a8db01eca3f8e59d7be288b58338a0f8988d21e0c88ebb0ba09884e909f8d9b3e108fdc7ffcd03a89de6cb02ff97ffef01fec58aad5a000601b601d1cce326c8c3c114f3ac9b0af9afc505c19bf713000601b60185cb73b79d25c3bd2280a716c28b0e000701b601b4d702000601b601b11ed1210cbd06001a01b60186010200000f8102000cc12afd098614adccd3aeeb09a0aebd95a506e4c49be4f9038ae4e9dcb701ecefd984a17c89dfb2ff38b2fce8d121ebb1a5970ba3e5e1dd09fbf1b7b50980b8c69103a9a5e7e7038092ecdb01ff96d7f15a000501ba014cea95df26d4f29514fa85f70afcf0e905c2fe8314000601ba01b2e773b79d25cfc12280a716c9a70e000701ba01b5e302000601ba01c521f5210cc106001901ba010f8001020000010700810ef902000cc72b83098614b7aec7aeed09a4e6cefe8306e7e4ed8fcf038ca29aaa8101ede1a9b2e77cc5a1eff938ce83e1b721fbcf87a10ba99aad8b0a80d5bcf30984e1aff703aaf1e9d10381cb8ffd0280918c975f000601b3018f839926e7b89315848cc10b8292df05c5d19513000501b3018df6d173b79d25e1c72280a716d4910f000801b301b501000601b301e321f5210cc706001a01b301f801000502e9010cc92b85098614bacf98d9c309a6a3ffcbcd06e8efddc8c1038ce1aac3ef01ee8799c2a97cd98daef738d78689d9228183d2cf0bab819bc50a82a1bedd098699d39903abb5ea9f038288c6b30280b9f2f951000601b6019ba7d726edcfbd1587b9af0b83f3b105c6c29b13000601b6018d9f73b79d25e7c92280a716d7df0e000701b601b7fb02000501b6013eed21f5210cc907001a01b601f5010100000ef102000ccd2b89098614c190bbaeef09a99ee0e6e106eb85bebaa5038ddfcaf7cb01eed2f9e1ad7d80e4acf338e98ada9d228bece9ab0baecef8b90a85b9c2b109898a99dd03acbdebbb038383b39f02818bc0bd0194e698b14db3f0d326f9fe91158e938b0b87b4d505c8a4a702daa5d7018ebabb73b79d25f3cd2280a716defb0d94e706e6bb03b98701edb37cad3f8121f5210ccd0ba70a9b0983038101e701a5694d372321150f0b07050301130ef0010201b9003d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1447,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xefb023c110b1409020605011405180c0a010210050ef9020300000ef71d00050601f10100050601e90100050601e70100050601df0100051e01d10201040401010101487701012d100701041200062a01b70100050601b10100050601ab0100051e01a90203010c0615092d03181809040404020210050200000e8d190005060189020100000e870700050601fb0100050601ef0100050601ed0100050601e1020100000dd902010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1447,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block2 (.nil))
      36 193 0x10cd0200050601c50100052001c10216020b040a171207110402012f0105070904120502000010b91b00050601ad0201000010970203010303100415153a1808040c010e0510950203000010812000050601f30100051e01dd021b121e0e0102040f0c0e09010b02080410050200000fd31900050601cd0100050601c30100052201b70201c007040602010101010d061d010f020810050fb5020300000faf1d00050601a301000506019d010005060189020100000f8302010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1447,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xefb02080d0304182709300d0901010d0c0e050ef91500054d01f70100050601f30100050601e90100050601e70100050601df0100053501d102080506313025010901090b0301010e1100053d01b9020c100103100815030711410718010e050eb7020300000eb11a00050601ab0100051e01a9021206160318290302011f18030707010110050200000e8d190005060189020100000e870700050601fb0100050601ef0100050601ed0100050601e3020100000dd902010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1447,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block4 (.nil))
      36 194 0x10cf0200050601c50100051c01c102090717014719070515010c0101010e0502000010b91700050601af020100001097020c0b0201181719160101082505140102100510950203000010812200050601f30100052001dd02080b130c301302020118041301090c02010112050200000fd31b00050601cd0100050601c30100052301b702710d1218250403020101180c0901020b060812050fb5020300000fb11e00050601a301000506019d010005060189020100000f8302010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block1 (.cons rankEight1155Head1307component_02Block3 (.nil)))
      24 1979 0x119302000506018f0201000011810700050601e70201000010d1020109001410e401119102000bab29e709861edfe5d4a2df12b9bcffaeb908b1b2ffdaf7069394aaba9302e5e6aac8fd01d6d6fff8cb70b9e1bf95338ecf9cdb1ed5c9919d0a9cc385df0984acaea70894bbf19b0381b9ba8d02dc93fb8901e7a2bcbb01959aebcd4d8bbee923859cc7158391910b81d28f06aaa0bf0380b9a70180938d73e08966a581228cab2280a714bacd09a6a306929f038ce10194000601bf01d71ed1230bab06001a01bf019001020000118d02000bad29e909861ee59c86bf9912bcddd0d98f08b2f0b0a8c106949f9af38502e6a5bae2eb01d6fcf0888d70cdccfe933397d1c4fd1edafddccb0a9ea9f4990985f8b0910895f494bd0381fdbadb02dcd1b1bf01e7cba39d0195b5959b4d998bdf238bb3f11586ebf70b83cae906abafb90380fd910180a9db73f4bf66b7872292ad2280a714be9b09a7f506929f038da70199000601bf01e11ed1230bad06001901bf01118c02000501bf01ff02000bb329ef09861ef5bf9d94c712c6bfc4d99108b7a8c2919f0697bfec9ddb02e7e2ebb0b501d7eec0b6d371898fbb8d33b2d8bde31eeb9bbed50aa3debfc7098adcb5cf089a9cfea30383c9bcc502de89d4e101e8c5d7c301968492854dc1f2c1239df9ef1591fca90b89b4f706aedca70382c8cf0180edc574b1e166ed9922a4b32280a714c98509aceb06929f038ef90193000501bf0138ff1ed1230bb307001a01bf01fe0102000010e502000bbf29fb09861f9685cabfa312da83acd99508c098e5e2db069e818ef38702eaddcccbc901d9d1e193df728094b58133e8e6afaf1f8bd782e90aaec7d6a30994a4c0cb08a2eed1ef0386e1c09902e0fa9ba501eabac08f0197a28bd94e93c08523c385eb15a89d8d0b95899306b5b6830385dfcb0181f59975aca567d9bd22c8bf2280a714ded909b6d706929f03929d0199000601bc01bb1ed1230bbf06001a01bc01e4010203000704d4010bc92a8509861fb195c5cdc512eaa6c3aec308c7cbd8e6cd06a3b7c18fc102ed999dccef01db8f91e1a972e3adeff73495f1f8d91fa6ddfbcf0ab7c9fec5099ca0c9dd08aa8882990389b5c39f02e3adabb301ec86c1f96ba5efb7478988d723e1fabd13b182af0a93cab1058dff9b6f000601b801e69f68b3db22e6c92280a714f0df09bef106929f0394fb17000601b801ed1ed1220bc906001a01b801cf01000601b801cb2a8709861fb6cbf7e9ff12edc794d99908c98989b49706a4c2b1c8b302edd8ade6dd01dbb581f0eb72f799aef5349ef4a0fb1fac92c6fd0ab9b0ecff099deccbc708abc0a5bb0389f9c3ed02e3eae1e901ecafa8db6bb8b5b54795ad9523e891e713b4af9d0a95ab83058ef0a16e000501b80182fced68c5e122eccb2280a714f4ad09c0c306929f0395c118000501b80139f71ed1220bcb07001a01b801cb010006039e01cf2a8b09861fc1b8dca2f312f488b7aec508cc83eacfab06a6d892ba9702eed6ce9ab901dc80e28fef739ef0acf134b0f8f1bf1fb6fbddd90abcfec9f309a184cf9b08aeb0ebff038b81c58902e4e5ced501ed80f69f6bddc1b147adf69123f4c0bb13bb88f90a98eca70590d2ad6e000601e601aa8968e9ed22f8cf2280a714fbc909c3e706929f0396cd17000601e6018b1ed1220bcf06001a01e601c3010100000c1c06022228181803070e010c00000001060101010c08040e22170b320a010225000804c601010700810000000bd12a8d09861fc6ef8ebfad12f7a988d99b08cdc19b9cf506a7e382f38902ef95deb4a701dca6d29fb173b2dbebef34b9fb99e11fbcb0a9870abee5b8ad09a2d0d18508afe98fa1038bc5c5d702e5a3858b01eda9dd816bf087af47ba9acf23fad7e513beb5e70a9accf90591c3b376000601b801c0d768fbf322fed12280a714ff9709c5b906929f03979317000601b801951ed1220bd106001a01b801bf01000601b801d52a9109861fd1dbf2f8a112fdeaabaec708d0bbfcb88906a9f8e3e4ed02f093fee88301dcf2b2beb573dab2e9eb34cbffeaa51fc799bfe30ac2b395a109a5e8d4d908b2d9d5e5038ccdc6f302e69df1f701edfbaac56c9593ab47d2e3cb248786b913c58fc30a9e8e9d0593a5bf6e000501b80183edf3699fff238ad52280a71586b309c8dd06929f03989f18000601b801a91ed1220bd506001a01b801b701010000000bdb2a9709861fe1ff89cdcf1387cc9faec908d4f48ea0e706ad99b58fc302f1d1afb5cd01dde482ecfb7495f5a6e534e786e38b1fd7b7a1ed0ac7e7e0cf09aaccda9708b782bfcb038e99c8dd02e7d6959901eef5deeb6ccce5a547f7d1852499ccb713cf968d0aa3b0930595f8d175000501d40184b1dd69d691239cdb2280a715919d09cdd306929f0399f118000501d4013ac71ed1220bdb07001a01d401ab010100000b0834010a0e0f04030101080e171b011016000701c101109502000be72aa309862082c5b6f8ab139b9087aecd08dde4b1f2a306b3dad7e4ef02f4cc90d0e101dfc7a3ca87758cfaa0d9359d94d4d71ff7f2e6810ad2d0f7ab09b494e59308bfd493970391b1ccb102eac6dbdd01f0eac7b70194e698b148c1abf924bed8b313e3a3a10aadf3ff059b9ef502daa5d70185b9b16ac2b523c0e72280a715a6f109d7bf06929f039d9501d6b770a93b831ed1220be70ba70a9b0983038101e701a5694d372321150f0b07050301131094010201ba00290101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1439,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2281 0xeeb02000cdb2b8f098614c9a387d8d109acf8d4f9df06ede182c89b038efdc6fdf501efb1dde5937db2b79ccd38ffd3a4a32299b1fc950bb390d4870a89b8868f09939490cb03ade882850386b1b0990281f1ce8355000601b30189f0852789baaf15a5cd8d0b93d99305cabf9913000501b3018ef38572e5c5269ddb21e89f16f89d0f000701b301bcf102000601b301c721dd210cdb06001a01b301ea01000510c4010ce52b99098614d9badc93ef09b4a6a9f1e106f393c9b1a50391b7b8d0cb01f0ee88b0ad7e958abdf339acbef99d22b4a5e2ab0bbc8ccbb90a91aebdb1099aadc0f503b0ba94bb0388e4c0a70283bcbfbd51000501ad014ec7a6bb27a8999115b6adb30b9cbcad05cef1a714000501ad018fe3bb73b3af26bbe521e89f178aa30f000701ad01bfcf02000501ad013ff921dd210ce507001a01ad01dd01000601ad01f92bad098609c381d3e1e506fdf8d783b90396ab9bf5f701f3e6ddc6e17fdab180bf3a8696a39122ea8daed70bce84ba9d0aa19babf509a8e0a1c903b5deb9a7038dcae0c30286d2a2b14a000601ae01c293a727e5d6d515d7edff0bae82e105d7d5c313000501ae0191c4a774e7eb26f7f921e89f17aeaf0f000701ae01c58b02000601ae01dd21dd200cf906001a01ae01c301000507a6010cff2bb3098609c7b6d3c3b307819781c2bf0397e7c6c19101f4d7ddc0d7018095c9ae893aa18a89a722fa9fd2b10bd3b59bbb0aa5fc80a309ad898baf03b7a9aae1038f8383e50287cc80874c000601c501e780e127f88fc315e1f4c90bb3a4d705daa6e513000601c50187e1759dfd2789ff21e89f17b9990e000701c501c6dd02000501c50140fb21dd200cff07001a01c501bb01010000101103302e022d0d0a0102020c12000704bb010eb702000d832bb7098609caafa8d9e70783ab9decc30398e58dc8cd01f5a38891fb0180bd84a1e53ab381f88b23858194ed0bd780b1cf0aa991e39709aff9d1f303b8b0cbdd038ffdf0d102889d93eb0193fcf1f94fffc9dd2884b5b715e8cea50bb6e5fb05dc87d169000601b001b4dd75c28927968321e89f17c0b50e000701b001c7e902000601b0018f21dd200d8306001a01b001b601000501b001b502000d852bb9098609cbebd3a5810784b5ac81c50399a3f18cab01f5c8ddbacd0180d0e1dbd33abbfdefbd238ab1f68b0bd8e5fcd90aaadcd4d109b1b1f59503b8f49c9b0390bba7870288c5dddd789fd99345878ac125e5b1fb5b000901aa0199daa303000501aa0192cb9b75d48f279c8521e89f17c4830f000701aa01c8af02000501aa01419921dd200d8507001a01aa01b4010200000e9902000d9d2bd109860791aed5fddd039f959bb99301f98cdda2a50182bdc391fb3ba7cd889523cafb84f30beea981d10abddfa68909c2d59cad03bf9fe28303969cb48f028cacd4b579fd83bb53000501d901aaf9e303000901d901a3a3cb03000501d90194d98377acd727e49d21e89f17efab0f000701d901cef702000601d9019121dd1f0d9d06001a01d901980102000011041a1b0412020f0301010102012b05060f030114000000100207041918291e1503090802010501102e000a0a90010da12bd509860793c2f2a7e103a092e2c0cf01f9d887f3c90182e4fe85d73bb9c4f6f923d5dcc7af0bf1f497e50ac0f588fd09c5c5e2f103c0a782ff039797a0fb028cfde8997aa1f5974a000501a701b6c5df03000901a701a4efe703000601a70185ff77d0e327f0a121e89f17f6c70e000801a7018301000601a701a521dd1f0da106001a01a7019301000607d601a32bd709860794cd80bce303a0d1c684ad01f9fddd9c9b0182f8dbbfc53bc2c0eeab23db8da8cd0bf3d9e2ef0ac2bffab709c6fe869303c0ead3bd0397d4d7b1028da6b28b7ab4ae8549000501aa01bcabdd03000901aa01a5d5f503000501aa01959cbd77e2e927f6a321e89f17fa950f000701aa01d0c902000601aa01af21dd1f0da306001a01aa0191010100000e8702000dad2be109860799ffc7a5ed03a38bb7d78301fbba87e7b50183dbaee0eb3befacc3a523f6818ee30bfcd5daa10acab6b1d909ce97b6bd03c3bce5f3039a87e7bf01f684d7d97b90caab45878ac126d9a9d312ead4a909eedcf705a9d4bb02d8b0cf01968cf378bd872894ad21e89f188c9b7b000701a701d3a702000501a70142e121dd1f0dad07001901a7010e8602000502cc01f902000db92bed098607a0bc9ca3f903a6848cedb701fd9c87dba10184d1dfbbff3ca5948fd12496a5d6970c87b79cdd0ad3f7dab535000601a501c6d2c8e704000601a501c2ecc3e304000901a501e69ff303000a01a501bbb5019793e70189a5835c91d128b8b918a1ef13000701a501d6cb02000601a5019d21dd1e0db906001a01a501f801020000010700810df702000dbb2bef098603a6c2f0b19501fdc1dd83f30184e5bcf5ed3cae908783249bd6b7b50c899ce7e70ad5c2cbef39000601a101c79699a504000601a101c389c1d904000901a101e9f88903000901a101c5feef0197aaa50189b9b95c91d128bebb18a5bd14000701a101d79102000601a101a721dd1d0dbb06001a01a101f6010200000ded02000dc52bf9098603a8fce283eb01fefe87cf8d0185c89097933cdafbdbfd24b6ca9dcb0c9298df990addb98391350006019801c9e8abdb040006019801b29ad6c304000801980118fcb0f7040009019801c8d09101989adb018a9fc75c91d128dcc518b7c3140007019801d9ef02000501980143d921dd1d0dc507001a019801ec01020000000dcd2c810986028094dcf1d501869785fecb3cfeebb9c524cc8da2c30c99af8bc10ae3e4c8f92c0006018c01cbf6edd3040007018c0183fcfb030009018c018b91cf030009018c01caddf90198f4d3018af19f5c91d128f4cd18c5fb140007018c01dc87020006018c018121dd1c0dcd06001a018c01e3010005018c010dd32c8709863d99df9fdb24dc9fc69d0c9edfecdf0ae8c59da7088bea9dcf03cdc1df8d02d9a3b4c501b3d2f9e55e95a5cd31a9d0d319969a910db9f38b06a3c6e303cca8a70199b88d018baec15c91d12986d318d0e50d94e706e1d303ddd901ec8b7bd5449f21dd1a0dd30b9f0a9b0983038101e701a5694d372321150f0b07050301130ddd0101018900370101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1439,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block7 (.nil))
      30 2415 0x604051d062573020102162905050e00000022010118212501012d020d0403060e21000b04eb018d2ac1098620d2b1c2e78113cb848ebde708f3c7d884e906c3d6da94cd02fbed9daca301e3f4deb49577b0facc8b36a1f1f48520c7c4ac830aed96e48109cbcfbdb908db81b19d03999abf9302f3d5e5df01f5c38ca556000601c001aae1932599d79914a2f7cb0acfa09505a89edf13000601c001869372e5c524b38d21e89f15ebbb0e000701c001a7c702000601c001c11ed1220c8d06001a01c001e101010000010700810fdb02000c912ac5098620dd96d0b99513d1c0e3bbf308f6c0ad9b9d06c5eaf6bed102fceae4b3df01e4c08985b977d8b5bfe736b3e9e2e920d2a5eebf0af0e1fa9509cee5a0ad08ddf1f7e1039aa1e08f02f4d0d2cb01f694a08964000601bc01c3aa8f25a5fd8d14a9d1a70ad2e1b905a9ffcb13000601bc01b38f72e5c524bf9121e89f15f2d70e000701bc01a8d302000601bc01d51ed1220c9106001a01bc01da01000504db01d102000c972acb098620edaea4f4b313db9be2f98508faf5acfceb06c989a0fdd702fea78efef901e5b188ffaf7893cdedb136ceddc8ff20e2b892990af692dbb309d3c5f4db08e29ae1c7039becd1c902f688f5ed01f78dfddf5a000501e9014ae897c925b8b5fb14b3d7f10ad883af05acd0ed14000501e90188f6c972e5c524d19721e89f15fdc10f000701e901aaa502000501e9013cf31ed1220c9707001a01e901d0010200000101191025070b00050a010108101a0a050103010102160000000d0d04150b370202010613180c06030201011222000a0fe4010c9f2ad3098613e8958cf59d0980e6d7a9d306cdb1d9d1df0380a29d8df101e6c7dea1f778e2c3d4e936f2cda6c720f7fb97910afda987db09d9f1bac308e7fbeecf039dfb93c102f7fecfc501f8b0a5a751000601b60199a9c125d181e314c18ba90adf85f705b092c513000601b601d0c172e5c524e99f21e89f168bf90e000701b601acbd02000601b6019b1ed1210c9f06001a01b601c3010005078801bd02000ca32ad7098613eed1e1f3a90983dfacc08706cfc5f5fbe303819fe495ad01e79388f39b7989fec8c53784c595ab2182dcd9cd0b80f49def09dd879db708eaecb593039f82b4bd02f8f9bcb101f981b98b54000601b601b1f2bd25dda7d714c7e5850ae2c79b05b1f3b113000501b60189fdbd72e5c524f5a321e89f1693950f000701b601adc902000601b601af1ed1210ca306001a01b601bc01000501b601b102000cab2adf098613fbcb8befc10989d0d6ecef06d3eeaecfeb03839af2a4a501e8a9de95e379d8f4affd37a8b4f2f321989fdec50b888aca9709e3b2e39f08f0cdc29b03a190f6b502faef968901faa3e0d354000601b601e384b525f5f3bf14d598bd0ae9c9e305b5b58913000501b6018ad7b572e5c5258dab21e89f16a1cd0f000701b601afe102000601b601d71ed1210cab06001a01b601b0010200000fab02000caf2ae30986148287e0edcd098cc9ac83a306d682caf9ef038498b9abe101e8f588e7877a80afa3d937baace1d721a381a1810b8bd5e0ab09e6c8c69308f3be88df03a29897b102fbea82f501faf4f4b75a000501b3014bfbcdb1268299b314dbf2990aed8b8705b795f514000501b3018b84b172e5c52599af21e89f16a8e90f000701b301b0ed02000501b3013deb21dd210caf07001a01b301aa010006049c01bd2af109861498dc8aa6f70996efd691d906ddc9ae8cfd0387cff285f301eafcde83c57b8abdb8db37f990a5b521c8d6c9d30b989cedf109f1d4e0a908fdc7ffcd03a5f1cae302ff97ffef01fd90f9d550000601b301d1cce326ad9e8914f3ac9b0af9afc505bda8ef13000601b301a1e372e5c525c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b3019501010000000cc12af50986149f98dfa5830999e8aba88d06dfddcab7810388cdb98daf01ebc888d4e97bb1f8acb7388b88949921d3b88c8f0b9be8848509f4eac39d0980b8c69103a6f8ebdf038092ecdb01fde28db957000501b6014cea95df26b9c3fd14fa85f70afcf0e905bf89db14000501b6018ccedf72e5c525cfc121e89f16c9a70f000701b601b5e302000601b601c521dd210cc106001a01b6018f01000505d2018702000cc72afb098614a8f3dee295099e9dab89db06e2fbf4f687038a89e3d8c901ecb988cedf7bed90da8138a5fbfaaf21e3caafe90ba198e5a309f9cb97cb0984e1aff703a8c3dd990381cb8ffd01fedbeb8f54000601b3018f839926cbfceb15848cc10b8292df05c1dafd13000601b301929972e5c525e1c721e89f16d4910e000801b301b501000601b301e321dd210cc706001a01b3018601000602e901c92afd098614ac9289a19b099fd9d5d4f506e486838b89038ac8c79ca701ecdeddf7b17c80ee93ef38aef7f1e121e8fb91870ba2feb0ad09fb968985098699d39903a987add7038288c6b301ff84b58150000601b6019ba7d726d28fe51587b9af0b83f3b105c2cbb313000601b601a8d772e5c525e7c921e89f16d7df0e000701b601b7fb02000501b6013eed21dd210cc907001901b6010f83010100000eff02000ccd2b81098614b2cede9fa709a2d2aaeba906e69a9fb58d038bc68ea3e301edaa88c8d57ca8a987cb38c0efe0c521f3dcd3c30ba6c9c6c109feabebf909898a99dd03aa8eced3038383b39f01ffd5c8e55b000601b301b3f0d326deb5d9158e938b0b87b4d505c4ac9f13000501b3018dd5d372e5c525f3cd21e89f16defb0f000701b301b98702000601b3018121dd210ccd06001a01b301fe0100050383010cd32b87098614bca9dddcb909a787aaccf706e9b8c9f493038d82b8eefd01ee9b88c2cb7ce3c1b59538dbe3c6db2283eef79d0babfaa7df0a838cc0a7098db383c303abd9c08d0384bbd6c10280cfa6bb51000601d001d8de8d26f0eec7159899d50b8cd6cb05c6fdc113000601d001998d72e5c52685d321e89f16e9e50e000701d001bad902000601d0019f21dd210cd306001a01d001f5010100000f01062a0c0c1104010101092601110403011218000701bb010ef302000cd52b89098614bfc8889bbf09a8c3d5989106eac2d88995038dc19cb2db01eec0ddeb9d7cf79eef8338e4dfbe8d22899fd8bb0baddff2e90a84d7b1e1098eeba6e503ac9d90cb0384f98cf70280f7f0ad0193fcf1f94de582cb26f781c1159bc6c30b8eb79d05c7edf702d8b0cf018eafcb72e5c5268bd521e89f16edb30d94e706e1d303bb9f01ec8b7bd53fa921dd210cd50b9f0a9b0983038101e701a5694d372321150f0b07050301130ef2010201b400350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1439,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block8 (.nil))
      28 2353 0x4042709041818220e1603010c0d0007099e01119f02000bad29e109861ecfb6fbb3a112afd496ebc708acf7dbeb89068ff1b2a3ed02e4a7f3f98301d5e4df95b56ffdf4f2eb32f3b591a51ec59ff0e30a978ad0a108ffc4f7d90895f494bd02ffeca7f302dcd1b1bf01e6a7b1c50195b5959b4ce2bb9722f2c9b914f7f8ef0afbe3f106abafb902feecd97fcef373f4bf66b7872292ad21e89f14be9b09a7f506929f038da70193000601bf01e11ed1230bad06001a01bf019e01020000119102000bb329e709861edfcecfeebf12b9af96a8d908b1acdbccd706938fdce2f302e5e49ec49d01d6d5df8fab70b98da0b5338ea8f7bb1ed5b294bd0a9cbbb1bf0984a5cc87089a9cfea30381b799ad02de89d4e101e7a18f9b01968492854d8b8589238582a7158381b10b81c9ef06aedca70380b787018092ad74b1e166ed9922a4b321e89f14c98509aceb06929f038ef90199000501bf0138ff1ed1230bb307001901bf01119002000504ce01f702000bbf29f309861efffdf8e4fb12cce595a2fd08ba96db8ff30699ccb1e0ff02e8dcf3dad101d8b7df839771afbdfbc933c490c3e71ef5d6dbf10aa79cf3fb098de6f4e308a2eed1ef0384ccfca102e0fa9ba501e994cac70197a28bd94ddc98ed23a9f483159992b50b8d95eb06b5b6830383cbe3018199a175aca567d9bd22c8bf21e89f14ded909b6d706929f03929d0193000601b801bb1ed1230bbf06001a01b801f601020000000bc929fd09861f9afadaf2ad12dcfce9de9b08c1c4b087f5069efef8ca8902eb96e5ada701d9f489ceb17292919cef33f0fc98e11f90cac2870ab098ebad0995ddac8508aa88829903879f8ed702e3adabb301eadfbc816ad9f8af478988d723c8d2e513b182af0a93cab1058ab0b375000601d70189d768b3db22e6c921e89f14f0df09bef106929f0394fb17000601d701ed1ed1220bc906001a01d701e10101000001010c331d020318160103100301011400050392010707c6010010dd02000bcb29ff09861fa0ada1dbb712e09b949da108c380dad38f06a08986df8b02ebd5c8f18501da99def78372a5eed6dd33f9f890931f95fba3a50ab1feb6b70997a89dbf08abc0a5bb0387e2df9502e3eae1e901eb8885f36aecb19d4795ad9523cee5df13b4af9d0a95ab83058ba0e974000601bb01a09568c5e122eccb21e89f14f4ad09c0c306929f0395c117000501bb0139f71ed1220bcb07001a01bb01dc010005038e01d502000bcf2a8309861fab92afadcb12e6d7e99bad08c5f9afe9c306a29da3898f02ecd38ff8c101dae589c8a772cda9cab9348beffef71fa0dce5e10ab5c9cccb099abe80b308aeb0ebff0388ea809102e4e5ced501ebd999d76b91a2f947adf69123db8bd313bb88f90a98eca7058d81d572000601d301cd9168e9ed22f8cf21e89f14fbc909c3e706929f0396cd17000601d3018b1ed1220bcf06001a01d301d4010200000c0905180e09010f1804040c0d240b0210160008068101d102000bd12a8509861fb0c4f696d512e9f693dab308c7b5dab4dd06a3a7b19e9102ed91f3bc9f01db8adef0f972e18784a73494ebf6a91fa68dc6ff0ab7af97d5099c88f1ed08afe98fa10389add0cf02e5a3858b01ec81e3c96ba3dbe747ba9acf23e19ecd13beb5e70a9accf9058df28b72000501bb0182e3cf68fbf322fed121e89f14ff9709c5b906929f03979318000601bb01951ed1220bd106001a01bb01d001000501bb01c902000bd52a8909861fbbaa83e8e912f0b2e8d8bf08caaeafcb9106a5bbcdc89502ee8fbac3db01dbd689c29d7388c1f88334a6e3e58d1fb0ef89bb0abafaade9099f9ed4e108b2d9d5e5038ab4f1cb02e69df1f701ecd2f7ad6bc8cdc347d2e3cb23edc4c113c58fc30a9e8e9d058fd2f772000601bc0190cb699fff238ad521e89f1586b309c8dd06929f03989f17000601bc01a91ed1220bd506001a01bc01c801000504c701bd02000bdb2a8f09861fcbc1d8a48712fa8de895d108cee3afacdf06a8d9f8879b02efcbe58ef501dcc789bc9373c3daa5cd34c1d7cba31fc181ad950ac0ab8f8709a3ffa98f08b782bfcb038bffe38502e7d6959901edccd5835a000501bd0147f7d18523fffdaf13cf968d0aa3b0930592a49914000501bd0183d48569d691239cdb21e89f15919d09cdd306929f0399f118000501bd013ac71ed1220bdb07001a01bd01bc0102000001070081000be72a9b09861febf1819ac3138dc3e78ff508d7cdaeeffb06af96cd85a702f2c4baa5a901dea989afff74ba8b80e134f7bf97cf1fe1a5f4c90acb8cd1c309adc0d1eb08bfd49397038f95c5f902eac6dbdd01efc090af61000501ce0148c1abf924a4ef8b13e3a3a10aadf3ff0597c6dd14000504f10184daf96ac2b523c0e721e89f15a6f109d7bf06929f039d9518000601ce01831ed1220be706001a01ce01a5010100000a0b0d0c34182e1502040a10000703a401108f02000bf32aa70986208ca0aa90ff13a0f9e68a9908e0b7aeb39706b5d3a283b302f5bd8fbbdd01e08b89a3eb75b0bbdbf535ada6e3fb2081cabbfd0ad5ee93ff09b781fac708c8a5e6e30392aba8ed02edb7a2a101f1b3cbdb5b000601bc018b86ed24c9e0e713f7b0b50ab8b7eb059ce9a102ecbde30185e1ed72e5c523e4f321e89f15bcc527000701bc01a0b901d6b770a93bbf1ed1220bf30e001a01bc018e01000501bc018102000bfb2aaf098620a1eac5b5a713adf39086b108e6a8d8dfff06b9fbdad7bb02f7b89dcad501e1a1dec6b375ffb1c3ad35d196c1c320978dc0f50add84c0a709bdadc0af08ce86f3eb0394b9eae502efacfbf901f2d5f3a35a000501e70149bc98e524e2accf1484e3ed0abfbab305a0aaf902eeb2eb0186bbe572e5c523fcfb21e89f15cafd28000701e701a2d102000501e7013be71ed1220bfb07001901e701108001020000100601010926012b040c2203020d04040101120000000b070801052b0f1e022e030312040e2b000a01c0010c872abb098620c299eeabe313c1a98f80d508ef92d8a39b06c0b8afd5c702fab0f2e18901e383deba9f76f5e29ec13686fe8def20b7b288a90ae7e682e309c6eee98b08d6d8c7b70397cfcdd902f29dc2bd01f4c9aecf0193fcf1f94a85f3d925879eab1498f1810ac9fe9f05a5cdbd02d8b0cf0187c2d972e5c524a18721e89f15e0d10d94e706e1d303a5f501ec8b7bd53ca31ed1220c870b9f0a9b0983038101e701a5694d372321150f0b07050301130feb010101b6002f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1439,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0xf850200050601ff0100050601f70100052101f502130109040318182e011101180403180110050ef31600053101ed0100050601df0100050601c50100050601bd0100051f01b9020804180304431914030b020504040e050eb7020300000eb71a00050601990100051a01950228170a1b040d070d030503010c050200000e93020100000e871b00050601fb0100052101f902080904021207180b011d0718150c080810050df7020300000ded1c00050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1439,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block10 (.nil))
      37 226 0x10d70200052501d302031f150201150c0a020101310c02030104010101140510d11a00052d01cb0100050601bf0100050601a7020100001091021002011e0909061811072f01100106021005108f0203000010832200054901ed02180c0c0c0c1503050901020106011000061601e302180629551d0106180810020213020e1100053501dd0204021924046419030414171a0c050fdb020300000fd31800051e01c5021a0927200b020230060704030201010210050200000fbf1900050601b30100050601ad010005060197010005060191020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1439,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xf85020100000f810800050601f70100052201f502018d031404180d0407180b0d0206020b0410050ef31700053301ed0100050601df0100050601c50100050601bd0100052101b9020a0f011818141505011917040e02020410050eb7020300000eb71c000506019b0100051e01950212181b1c13021704130508010c01020110050200000e93020100000e871f00050601fb0100052501f902010204030301280f115f0905080308281601010114050df7020300000def2000050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1439,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block12 (.nil))
      37 234 0x10d70200052301d3020b0b010218180e0306090b02022a06031601120510d11800052c01cb0100050601bf0100050601a7020100001091020401010101060a08019015380c06020e05108f0203000010832100055101ed0202010101010145035f09020b0101080f1a090e02141700051601e3020d01021e0a0810083018090807010e1100053901dd020e0b17080e35020a3705020102010e050fdb020300000fd31a00052001c5020f07070102062a300810160101090707010112050200000fbf1b00050601b30100050601ad010005060197010005060191020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block9 (.cons rankEight1155Head1307component_02Block11 (.cons rankEight1155Head1307component_02Block13 (.nil))))
      16 601 0x11af0217030a0e15032d060d0206010c100008019801a702140501181e0c170401022904031006010101120511a502031a00050181012a0303181816110911071d0c010303011011001c7f0104021b1501020a0b0371040215250f01101100187b0108019501af02461a18181701290103010202040d0204100511ad1600051f01a50201000011a10217151e160218180e0307020f02060e05119f0203000011932000050601f90100050601e30201000010df02020321010c1a0f021e1b0f080c0510dd02031a000c01010e03a30116050402030c0c131d1715041302160401011213000703820111ad02000ba729db09861ebf9fa6f88312a5f997aeb508a8c2dc89bb068cd387e4e702e2ebc9ade901d4f3df9bbf6fc2dcc5a132d8c1ab8f1eb58dcd890a91d9ef8308fae4a3ab0891cbaad702fea1b6b902db998e9d01e5add3ef0194e698b14cb9f1a522e090cb14ecf0ad0af5fdf306a882cb02fda2ab7f8bb973b79d6680f52280a721e89f14b3b109a2ff06929f038bd50193000601bf01c31ed1230ba706001a01bf01ac0102000001070081000bab29df09861eca84b4ca9712acb5ecacc108abbbb19fef068ee7a48eeb02e3e990b5a501d5bf89ece36fea97b8fd32eab999f31ebfef8fc50a95a5859708fdfa869f0894bbf19b02ffa8d7b502dc93fb8901e5fee7d301959aebcd4cd4f7f122ecb6bf14f4a0d90af9ecc706aaa0bf02fea99f7fb8b573e08966a581228cab21e89f14bacd09a6a306929f038ce101d6b770a938d71ed1230bab0b9f0a9b0983038101e701a5694d372321150f0b070503011311a3010101c2000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2446 0xcd52b83098614b4cfedecf909a3c79ad4b706e6eff9f9d3038bed88f1bd01edc1b8c48b7cb4c8a3d538c6b8909b21f78889dd0ba7d8839f09ffa9dfe7098eeba6e503aab8cacd0384f98cf701ffeedffb52000501b3014de582cb26e29e87159bc6c30b8eb79d05c4f28114000501b3018de3cd72a8a3268bd521d69916edb30f000701b301bb9f02000601b301a921cb210cd506001a01b301fd01000601b301db2b89098614bea5d5f7f709a7f9ecf0d906ea8cc7a7fd038da8cefaf301eeb1fc96c57cefc185db38e19dc8b5228791ded30bad85f4f10a8487efa909939490cb03ac82cfe30386b1b0990280e7fcd550000601b30189f08526f4cd8915a5cd8d0b93d99305c7c1ef13000501b3018ea6e372d991269ddb21d69916f89d0f000701b301bcf102000601b301c721cb210cdb06001a01b301f501000601b301e52b93098614ceb4d8dfc909afa3cb9fe706efbc9dcac3038fe1998acd01efedc29ffb7dd1dfd3e5398df1a68b22a1f796ed0bb5fd87cf0a8bfa8997099aadc0f503aed3addd0388e4c0a70282b281eb50000501ad014ec7a6bb27939bb715b6adb30b9cbcad05cbf1d114000501ad018f96dd73b3af26bbe521d699178aa30f000701ad01bfcf02000501ad013ff921cb210ce507001a01ad01e7010005079c010cf92ba7098609bdf787fe8306fa9bca8fcf0394d2adaa8101f2e4ceb2e77f969ceff939e798e1b722d7c287a10bc7ebad8b0a9bdebcf309a8e0a1c903b3f4e9d1038dcae0c30285c68c974b000501e1014fc293a727d0b89308000901e101d4d19503000501e10190f6d174e7eb26f7f921d69917aeaf0f000701e101c58b02000601e101dd21cb200cf906001a01e101cd0101000023010a0e180f1d0101010118130301010c01070103011600000001010115031632131d040e02010101021030000a0fef010cff2bad098609c2a9da9aa506fdb897bdf903968df3b3b701f3d59285a17fd195d1ff3a81fe99d122e7cbdc970bcd999edd0aa0bcccb509ad898baf03b5beeee7038f8383e50286bfa8f14b000a01b001e2e79503000901b001d7a18303000601b001b9e7759dfd2789ff21d69917b9990e000701b001c6dd02000501b00140fb21cb200cff07001a01b001c501000505b501c102000d832bb1098609c5a0e6ad9106ffcba0b29503978af7b9db01f4a094bc9d7ff8bbbe833a93ecbf8d22f2a7bfbb0bd0e2bfe90aa3d0d6e109aff9d1f303b6c5c7cb038ffdf0d102879091ad4e000a01b101ef86c103000a01b10180f702000601b101e6cb75c28927968321d69917c0b50e000701b101c7e902000601b1018f21cb200d8306001a01b101c0010005088001bf02000d852bb3098609c6dcacb6c70780d4e4eca30397c9b9bced01f4c5d5d7db01808c8eb4853a9ce3d1eb22f7d5b18d0bd2c790af0aa59adbf709b1b1f59503b788f3fd0390bba7870287b8c5cb0193adf58f44e29d8727f596975c000901ad01d9f0f103000501ad0191fcfd75d48f279c8521d69917c4830f000701ad01c8af02000501ad01419921cb200d8507001a01ad01be01000603fe019d2bcb098609d8a6f5a7cf078dc79aa5cb039db7d1e2c501f887e4a1c30181f7f1bc9d3b87f9b2d323b7fc84e50be7fed6f70ab89399ff09c2d59cad03bdb188d503969cb48f028b9db8b379bbf6dd4f000501a70196bef503000901a701a3a3cb03000601a70189d577acd727e49d21d69917efab0e000701a701cef702000601a7019121cb200d9d06001a01a701a101000607e701a12bcf0986078fdaa399e7039eb4d5e8e901f8d2e6d8bf01829f97a8a13b99e7d88f23c2d7e8890bebc7f8830abba7a4ab09c5c5e2f103beb7e1b9039797a0fb028beea0ef79e0d4e149000501aa01a284d903000901aa01a4efe703000601aa01b6b977d0e327f0a121d69917f6c70e000801aa018301000601aa01a521cb1f0da106001a01aa019d01000502d1019b02000da32bd109860790e3e7d3f5039ef397ebfb01f8f8a7f3fd0182b2ea9ea33ba2deeaed23c885d9db0bedacc8c90abcf1a9c109c6fe869303befb8deb0397d4d7b1028c96d58d79f383e34d000501a701a7e7cb03000901a701a5d5f503000501a70194cceb77e2e927f6a321d69917fa950f000701a701d0c902000601a701af21cb1f0da306001a01a7019a01000603f801ad2bdb0986079693bdf6bb03a1abe1fbd501fab3edfdb301839588ecad3bcfb2c8c323e2eb91f50bf6a3dba70ac4e3c3af09ce97b6bd03c1cbebe5039a87e7bf01f684d7d97aceeeed49000501aa01c4d68503000901aa01a9d4bb03000501aa0195bce578bd872894ad21d699188c9b0f000701aa01d3a702000501aa0142e121cb1f0dad07001a01aa018f010100000e8302000db92be70986079cccd8d38f03a4a2ee8ec101fc94f5a2a701848afab0b93c84fdb8f72482febbe10c80ffbecb0ace9fe2b309d6e98a8903c4dff691039cf8ae8301f7e1e8b57bbd88f944e29d8726e7a7b112e0cddf09e9bb8105aeb98f02d6f8e90196c39179a9ab28b8b921d69918a1ef7b000701a701d6cb02000601a7019d21cb1f0db906001a01a70182010200000e8102000dbb2be90986079dd69d8d9d03a4e1b091d301fcbab6bde501849ecda6bb3c8df4cbd52488acadb30c82e48f910acfe9e7c93b0006019e01c5a3a2c3040006019e01c2a1b3af040009019e01dcd7ff030009019e01c48cc90196d9c30189b9b95c91d128bebb18a5bd140007019e01d791020006019e01a721cb1e0dbb060019019e010e8001020000000dc52bf3098603a799faa1ad01fdf5fcc79b018580ebf4c53cbac8a9ab24a391e5cd0c8bdba1ef0ad7dc81b7330006019801c7f480bd040006019801b29ad6c3040009019801ef8781030009019801c6dcb70197c9bd018a9fc75c91d128dcc518b7c3140007019801d9ef02000501980143d921cb1d0dc507001a019801f501010000000dcd2bfb098601ff8c81b5930185cfb7cccd3cdea4f4a324b8c9ac950c92ede4870ade84968f2c0006019501ca81b28504000701950183fcfb03000801950118fddfe9040009019501c8e98f0198a385018af19f5c91d128f4cd18c5fb140007019501dc870200060195018121cb1c0dcd06001a019501ed010100000de702000dd32c81098601868ab0aed33cf98aacbd24c8d3818b0c989bd5d90ae2e2a5d10887c1b3e903cbcbb79b02d7eb91a301b3d2f9e55de384db318fa7851988e2b70db2dc8d06a099f503cab2d10198e69b018baec15c91d12986d318d0e50d94e706de8503ddd901eb8d7b93449f21cb1b0dd30b990a9b0983038101e701a5694d372321150f0b07050301130de6010200000de1021001110f11070701050c130508010e050ddf020301b1003d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block15 (.nil))
      27 2274 0x6041c0118781822140805060c0d000804cc01ed02000c8d2abb098620c0fbc084c713c0ca8ce99108eee7c0819f06c098d9cddb02faa2c080b501e2fb8ce6d376f19f8b8d3684f6ede320b6948ed50ae7b1afc709c6c0a5cf08db81b19d0397c08cc502f3d5e5df01f4c087c35a000601bc01aae1932585e9ef14a2f7cb0acfa09505a5b3d913000601bc01bdc572a8a324b38d21d69915ebbb0e000701bc01a7c702000601bc01c11ed1220c8d06001a01bc01ec01000501bc01e702000c912abf098620cbdaecc9d313c783a7c5e508f1decc948b06c2abe2c1f702fb9fc486d901e3c68f9dcf7798c4f7913696e5939f20c0eff1f90aeafad0d309c9d4affb08ddf1f7e10398c6e5a902f4d0d2cb01f590efff5a000601bc01c3aa8f2592899b14a9d1a70ad2e1b905a793cd13000501bc0187eaa972a8a324bf9121d69915f2d70f000701bc01a8d302000601bc01d51ed1220c9106001a01bc01e601000509bc01dd02000c972ac5098620dbe9efb1a513d0d98fd0e308f6919eb0ad06c5c8aff0a102fcdb8a908f01e4b6d2f08977d3bdd99736b1cacbb920d0f9c6ef0af0a8c2a509ceb2bfbd08e29ae1c7039a90eabf02f688f5ed01f68a8cd95a000501d4014ae897c925a4b89d14b3d7f10ad883af05a9e3bb14000501d40188adbf72a8a324d19721d69915fdc10f000701d401aaa502000501d4013cf31ed1220c9707001a01d401dc01020000151d181d0e0101011a18110101010104150008039c010fcf02000c9f2acd098620f1a8c8bbbd13ddcbc58a8b08fbffb6d68506c9eec1d8d902fed5929cd701e5ccd7de8178a289b19f36d5a796b120e6b18db70af7bb84bd09d4dad49508e7fbeecf039c9e9c8702f7fecfc501f7abddd15b000601ba0199a9c125bcf6f514c18ba90adf85f705ada3a313000601ba01878772a8a324e99f21d699168bf90e000701ba01acbd02000601ba019b1ed1220c9f06001a01ba01ce01020000010700810fc902000ca32ad1098613e484dfe6df08fef6c2e8f106cc81caccf502ffd296a2fb01e697da94fd78c9af9da336e795bbed20f18cf0db0afb84a5c909d7eedec108eaecb593039da4f4eb02f8f9bcb101f7fcc68d5e000601db01b1f2bd25c996a114c7e5850ae2c79b05af839713000501db0189b3eb72a8a324f5a321d6991693950f000701db01adc902000601db01af21cb210ca306001a01db01c801020000053a02210518170107120a000000700102020819120c0c182f01100301051024000b01e101ab2ad9098613f0f795a0870984e4db8ec906d0a7dcb5ad0381cc9eafc301e7addf82f57997faf5ab378af286e52186c4b7a30b8296e7e109de96f39908f0cdc29b039fb2a6b302faef968901f99e978550000601e101e384b525e1d4f914d598bd0ae9c9e305b2c2ff13000601e1018db372a8a3258dab21d69916a1cd0e000701e101afe102000601e101d721cb210cab06001a01e101bb01010000210318181012050402010101160712030a0d12000000050c0804034004191b08010705010e2a000a09fb010caf2add098613f7b0affcdb0987dbe7a1b506d2bae5a9c90382c9a2b5e701e7f8e1b9f179bfa0e1af379ce0aca12191a09ac70b85e088ed09e1aafdc508f3be88df03a0b8ff9702fbea82f501f9eeffc151000501b6014bfbcdb125edf4a514dbf2990aed8b8705b4a2f314000501b6018aba9772a8a32599af21d69916a8e90f000701b601b0ed02000501b6013deb21cb210caf07001a01b601b5010005049f01a102000cbd2aeb0986148df8cdc1810991fcd1e3af06d9fdc4c0ab0385fef0cbe501e9ffa9faa37ac8e59bbd37dba2afb321b6e1b6850b92a0bcd709ecb1a1df08fdc7ffcd03a490b5f502ff97ffef01fc89ed9354000601b601d1cce32698e1ff14f3ac9b0af9afc505bab2c913000501b6018bd6f572a8a325c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b601a0010005049f019b02000cc12aef09861494b1e89dd50994f3ddf69b06dc90cdb4c70386fbf4d28901eacaacb19f7af08b87c137ed90d4ef21c1bd99a90b95e9dde309efc5ac8b0980b8c69103a5978ed9038092ecdb01fcdad5cf54000501b3014cea95df26a581ab14fa85f70afcf0e905bc92bd14000601b30183d972a8a325cfc121d69916c9a70e000701b301b5e302000601b301c521cb210cc106001a01b3019a01000505d5010cc72af50986149e87d0a8d30999a6b092bd06dfad9ae2f10388b7badbbf01ebbaf083d97bab83e9c73887f68d8921d1c6ee9f0b9b97cfb509f4a3bbcd0984e1aff703a6e193ef0381cb8ffd01fdd3f2a951000601b6018f839926b7b0ad15848cc10b8292df05bee2ab13000601b601c6ef72a8a325e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b60191010100000f8f02000cc92af7098614a1a49dd6fd099ae1f69bf306e0b6df9cff0388f5fcded101ebe0b19f977bbed6dfc93890ed9fe721d6f4dff10b9cfc9ffb09f5edc0e3098699d39903a7a4c0a1038288c6b301fdfca6c75a000601b6019ba7d726bdc0831587b9af0b83f3b105bfd2a513000501b6018cdda172a8a325e7c921d69916d7df0f000701b601b7fb02000501b6013eed21cb210cc907001a01b6018e01000501b6018902000ccd2afb098614a7ddb8b3d1099dd982aedf06e2c9e8919b0389f380e4f501ecabb3d6937be5fccbcd38a2dbc5a321e1d0c3950ba0c5c18709f981cb8f09898a99dd03a8ab9985038383b39f01fecd8f8354000601b601b3f0d326c9dfaf158e938b0b87b4d505c1b29913000601b6018a8572a8a325f3cd21d69916defb0e000701b601b98702000601b6018121cb210ccd06001a01b60188010200000f8102000cd32b81098614b1b3a0becf09a28bd4cb8106e5e6b5bfc5038baec6eeab01ed9bf7a8cd7ca0f5add338bdc0fdbd21f1da988b0ba5f3b2d909fddfdad1098db383c303a9f59e9b0384bbd6c101ffc6abdd0193adf58f4dd8de8d26dc8eb1159899d50b8cd6cb05c4828702d6f8e9018dcd9b72a8a32685d321d69916e9e50d94e706de8503bad901eb8d7b933f9f21cb210cd30b990a9b0983038101e701a5694d372321150f0b07050301130f80010201b900330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block16 (.nil))
      28 2347 0x170b010b21041414040301300102130101021213000701e60111ad02000bad29db09861ebf8b938aa712a5ed8bb9b108a8bd9cbcff068ccf83e8bb02e2e9dee9d501d4f2d2bfb36fc292eaad32d89feac31eb4f9bff50a91d395a708fadeadaf0895f494bd02fe9fb9e502dcd1b1bf01e5acbca30195b5959b4cb9bee122dff9cf14ece2c90af5f6d706abafb902fda0af7f8ae573f4bf66b7872292ad21d69914be9b09a7f506929f038da70193000601e501e11ed1230bad06001a01e501ac01020000140a2b010301140416010d260c0b0e000000060316011503011502012b1a03010e26000a10dc010bb329e109861ecf9a95f1f912afc2f3c4af08acefeed9a1068febd196e502e4a5a4f38b01d5e39691ed6ffd8bccb332f385a2dd1ec58394eb0a978186f908ffbcbcf1089a9cfea302ffe9befb02de89d4e101e6a5d8fd01968492854ce1f2ff22f2a8d114f7e5970afbd9c906aedca702fee9f17fcdfb74b1e166ed9922a4b321d69914c98509aceb06929f038ef9018f000501bb0138ff1ed1230bb307001a01bb019f01010000118502000bbf29ed09861eefb89bc19d12c2eec3daab08b5d59391e50696a4ebf3b902e79cb185f701d7c49db6e170f2fd90bf33a8d093911ee596bed70aa1dcea9d0988f8dbf508a2eed1ef0382fdc9a702e0fa9ba501e89892b169c593ff46cbd2a1239786d513a0a2890a8ae7970583a5c378000501bb0180d4a767d9bd22c8bf21d69914ded909b6d706929f03929d18000601bb01bb1ed1220bbf06001901bb01118402000501bb01ef02000bc929f709861f8aa6caedfb12d2fdc6c1fd08bcfef1c0f3069bd4c295ff02e9d4fb95d101d8ffe3c09771d59bdec933d5a3f0e71efffbf6f10aaad3fcfb0990eaf5e308aa8882990385cea7a102e3adabb301e9e297c76aa0ff89478988d723b5d58313b182af0a93cab10587d5a572000601bb01c4a168b3db22e6c921d69914f0df09bef106929f0394fb17000601bb01ed1ed1220bc906001a01bb01ee0102000010eb02000bcb29f909861f8fd6a190c112d69a93f0a708bebab7caa9069cde86d08d02ea93bd98e301d9a5a4dbd571e8eed4cb33de9b83c51f85a9e8c30aacb8cdc10992b4faf908abc0a5bb038691d3d302e3eae1e901ea8acbe56ab3ae8b4795ad9523bbe4d913b4af9d0a95ab830588c59f78000501b80181dad368c5e122eccb21d69914f4ad09c0c306929f0395c118000501b80139f71ed1220bcb07001a01b801ea01020000000bcf29fd09861f9ab5cdd5cd12dcd3aeccfb08c1b1c3dd95069ef18fc4a902eb90c19f8701d9f0a792d1729094c0cf33f089a9811f9085cbe70ab081eecd0995c985a508aeb0ebff038798acb702e4e5ced501eadbb4a16ad88c8f47adf69123c8848513bb88f90a98eca7058aa59375000601ea0187b768e9ed22f8cf21d69914fbc909c3e706929f0396cd17000601ea018b1ed1220bcf06001a01ea01e1010100000b0119023017012d0e020503110008140105030203302f270a0c02050201010e0008098a010704b00100000bd129ff09861f9fe5a3f89312dfeffbfba508c2ed89e6cb069ffad3feb702ebcf83a29901da95e8ae8f72a3e7b6d133f980bbdf1f95b3bdb90ab1e6bf930997938abb08afe98fa10387dbd8e902e5a3858b01eb83e8bf6aeabb9147ba9acf23ce93db13beb5e70a9accf9058b958d71000601b9019de968fbf322fed121d69914ff9709c5b906929f03979317000601b901951ed1220bd106001a01b901dd01000601b901d52a8309861faac4d0bd9f12e6a996d7f908c5e495f9b706a28ddcf2d302eccc87a8bd01dae0eae58b72cb8da2d5348aeee19b1fa08fa0dd0ab5afe09f099aa794e708b2d9d5e50388e2b1cd02e69df1f701ebd4d0fb56000601b901d2e3cb23dab38713c58fc30a9e8e9d058cf58113000501b90182cacd699fff238ad521d6991586b309c8dd06929f03989f18000601b901a91ed1220bd506001a01b901d501000602f601db2a8909861fbad3d3a4f112effefee2f708ca96e895d906a5aaaaa0fd02ee87cdb1f301dbd1aeb7c573868684db34a5d499b51fb098f5d30abaddd1f1099f85a4a908b782bfcb038aacb6e302e7d6959901eccdedd556000501bd0147f7d18523ece28913cf968d0aa3b093058fc4ef14000504b201838de369d691239cdb21d69915919d09cdd306929f0399f101d6b770a93ac71ed1220bdb24001a01bd01c90101000001070081000be72a9509861fdaf1d8f4951383aacef8f308d2fc8cce9d06abe3c4fdd102f0fed9c4df01ddb2b5dcb973fbf7c8e734db9f89e91fd0ac9fbf0ac5b9b59509a8c1c3ad08bfd49397038dc0c18f02eac6dbdd01eec0a78961000501b90148c1abf92491c08d13e3a3a10aadf3ff0594e4cb02e9ce970184948f72a8a323c0e721d69915a6f128000701b9019d9501eb8d70a93b831ed1220be70e001a01b901b101000504d8010bf32aa109861ffb8fdec3b91396d69f8eef08dbe1b186e106b29cdfdaa502f3f5e5d7cb01df93bd81ad74f1e98cf33590e9fa9d1ff0bfc9ab0ad09598b909b1fde2b108c8a5e6e30390d4cbbb02edb7a2a101f0b2e0bd57000601bc018b86ed24b69e9113f7b0b50ab8b7eb059a84a702ecbde301859abb72a8a323e4f321d69915bcc527000701bc01a0b902000601bc01bf1ed1220bf306001a01bc019b01010000108d02000bfb2aa909862090ceb7cdd113a3c8d4c89708e1cfc9acb906b6c2f1c2dd02f5efede49301e0a9c1efa575c0b4e4fb35b4c6c5952085f78ff30ad7a7dad109b8a5f78908ce86f3eb0392e1fd8302efacfbf901f1d4b1b560000501e30149bc98e524cedce91484e3ed0abfbab3059dc48f14000501e30185f48372a8a323fcfb21d69915cafd0f000701e301a2d102000501e3013be71ed1220bfb07001901e301108c010200000501480506081126021103010c000000091914042409010101180f01081701011027000a01c0010c872ab5098620b0ecbd9cf513b6f4a4de9308eab4ede4fd06bcfc8c9fb102f8e6f9f6ff01e28ac9949976b6a6a98735ea91b5c920a68ab9df0ae283bdf509c1e2968d08d6d8c7b70395f687af02f29dc2bd01f3c6eae90193adf58f4a85f3d924f3baed1498f1810ac9fe9f05a2e3eb02d6f8e90186faaf72a8a324a18721d69915e0d10d94e706de8503a5f501eb8d7b933ca31ed1220c870b990a9b0983038101e701a5694d372321150f0b07050301130ff7010101b6002f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 135 0xf8b020100000f0700065801ff0100050601f70100050601e90100050601cf0100051c01c70215020209410a080401320a0308040e050200000ec31700050601c10100050601a301000506019f01000506019d010005060191010005060183020100000e810700050601f70100050601ef0100050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block18 (.nil))
      36 297 0x10e10223030a0f1e031701230e0a0510df0207071114030113160501011825040503100504000010d72900050601cb0100052301b5021e0201031811073018070e02011203020101120510b302030000101d000501c101108f0200054101f9020a0101190e091916010116021203020105100301141700057b01ef02240414170113050c07020101011815050c09010114050fed1a00052701e90100050601dd0100056e01d1020205012d220b0403230a12020302010210050fcf1600051d01cb021006020c0d16022b0202192702020101030112050fc9020300000fbd021017141e15141f0c01062900050101010100061801b7020b0a030b0d360e020101180c0b0e080410050200000fa119000506019d010005060193020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1433,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 140 0xf8b020100000f830800050601ff0100050601f70100050601e90100050601cf0100052001c70204033425040718110301020109040406010112050200000ec31b00050601c10100050601a301000506019f01000506019d010005060191010005060185020100000e810700050601f70100050601ef0100050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1433,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block20 (.nil))
      36 279 0x10e102181e01121b0201180410010201190e0510df0202121b15071302030f091802070d0201100504000010d92d00050601cd0100051f01b5021301030318180e020807292907010e0510b3020300001019000501af01108f0200053701f9020e19022e02080e01012907090c041000066b01ef021507270801180810050107030106010110050fed1600052301e90100050601df0100056601d10218180c350502290601030f070c050fcf1200051701cb02130607141c110415361008010c050fc9020300000fbd020a0403161039190b1606010701010e2800051c01b702120303011822140c030318160101090b0101010214050200000fa31d000506019d010005060193020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block17 (.cons rankEight1155Head1307component_02Block19 (.nil)))
      19 640 0x11d10200050601bd0100050601b30201000011af02070402191106011206770116080c08140102120511ad0203000011a1021b03061602131d182e02020903030701100502000011873c00050601f10100050601ed0201000010e5020109001201011004c60111cf02000b9f29cd09861e99bdb798bd128fa4edf58b089e9cb1fb8506858ca4d1d902dfb490d3d701d2ec89ff816eb8ceb09f3299dde7b11e8fb8a4b70a8592e1bd08efd88995088bea9dcf02fac8838702d9a3b4c501e391ced10193fcf1f94bdb9a9b22b58bf514d387930ae8bacd06a3c6e302f9ca957dee8772e5c565b8dd21e89f21d69914a4f9099cb706929f0389bd0193000601bf019b1ed1230b9f06001a01bf01ce0102000001070081000ba729d509861eaefc90a2d5129c97a3aeb308a48acaa0dd0689b2b6ba9102e1ae98e09f01d4828eecf96f879a88a732bdbab2a91ea4efeaff0a8ca5a3d508f6809ded0891cbaad702fcd5b4cf02db998e9d01e4b39fc90194e698b14c918ac322cdcacd14e1dffb0af093e506a882cb02fbd6ed7ec7cf73b79d6680f52280a721d69914b3b109a2ff06929f038bd50199000601bb01c31ed1230ba706001a01bb01bb01000501bb010bab29d909861eb9dbbce7e112a2d0be8b8708a781d6b3c9068bc5bfaead02e2ab9ce6c301d4cd91a3f56faebff4ab32cfa8d7e51eafcbcea30a8feec4e108f994a8990894bbf19b02fddc8db302dc93fb8901e584888501959aebcd4cac82d722d9e9f914e98caf0af480b106aaa0bf02fcdd997ef4b373e08966a581228cab21d69914bacd09a6a306929f038ce101d6b770a938d71ed1230bab0b990a9b0983038101e701a5694d372321150f0b070503011311b1010101b8000f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2294 0xeef02000ce52b8f098614c78681928509abf78c93eb06ed8280b0d7038ed2aedbf901ef97e8eaaf7da4ede2b138f9bdc3ff2295d88f990bb1f2dab30a88acbbdb099aadc0f503adb9bec90388e4c0a70281d5d8df55000501ba014ec7a6bb27859cfb08000901ba01c9f1ed03000501ba018ee3c973b3af26bbe521ca95178aa30f000701ba01bfcf02000501ba013ff921bf210ce507001a01ba01ee01020300070ba501d502000cf92ba3098614e798c4c79909bac5aae69706f7ddc1c2b30393c1e3ccdd01f28deefaeb7ee8e4e4f539d2c58afb22cb8fecfd0bc3daceff0a988b9dc709a8e0a1c903b2d989ed038dcae0c30284e8d2db54000a01b001c2a3e703000901b001d2cea103000501b00190c2ed74e7eb26f7f921ca9517aeaf0f000701b001c58b02000601b001dd21bf210cf906001a01b001d40100050b9901cd02000cff2ba9098609bef6b3fef106faf8fbbaf50394fce6d4fb01f2fe8ab2fd7fa3c8bfa339eda0f9ed22db93e2db0bc986cbc90a9ce7d4c109ad898baf03b4a2c6eb038f8383e50285e1c48d4e000a01ad01d4cca103000901ad01d59d9703000601ad0185eb759dfd2789ff21ca9517b9990e000701ad01c6dd02000501ad0140fb21bf200cff07001a01ad01cc01000604ba01832bad098609c1ecba8fad06fd8ba28ba10395f9be858f01f3c8f283897fcae0a69739ff88eeb922e5ebdbef0bcccec9a50a9ffacebd09aff9d1f303b5a8efbf038ffdf0d10286b28fd94a000a01dd01e0e79d03000901dd01d6fcbb03000601dd01b2bf75c28927968321ca9517c0b50e000701dd01c7e902000601dd018f21bf200d8306001a01dd01c7010005078e0101030a26180f0403010a270c080302100000000f020207131e060c16022d01010110030524000d09e701852baf098609c3a7bd97cb06fe94b5b3b70396b7e9dd9901f3eea5eb8f7fdeac99d13a87fce8df22eb97d8b90bceb2c8930aa1c48bbb09b1b1f59503b5ec83e90390bba7870286dab5bf0192f9a1f344c9d48b27e6f4db57000901b001d7ec8d03000501b00191c8e975d48f279c8521ca9517c4830f000701b001c8af02000501b001419921bf200d8507001a01b001c5010100000ea902000d9d2bc7098609d4ebe1fab3078b829d95bf039ca3f5fe9101f7af93cbd70181c9bb83893af2eca4a723aba7afb10be3e2babb0ab4b5e7a309c2d59cad03bc91f7e103969cb48f028abdfb877990c3c959000501ad0188ed8103000901ad01a3a3cb03000501ad0193d4e177acd727e49d21ca9517efab0f000701ad01cef702000601ad019121bf200d9d06001a01ad01a80100050bf3010da12bcb098609d7e1e88aef078d94c3e5eb039da0cdaea501f7f9fb9be30181f0d2e9fd3b84d498f323b5ffa8c50be7aab8970ab7c8e19f09c5c5e2f103bd98a0b5039797a0fb028b8ec6d379b594bd50000501ad0194aed503000901ad01a4efe703000601ad0181b577d0e327f0a121ca9517f6c70e000801ad018301000601ad01a521bf200da106001a01ad01a301000601ad01a32bcd098609d99ceb938d078e9dd78e81039ddef986af01f89faf83e90182849eddb73b8dc8939923bbaba58f0be98eb7850ab9929e9d09c6fe869303bddbb4df0397d4d7b1028bb6ecb979c7bcf74f000501a7019a8fbf03000901a701a5d5f503000501a7019497df77e2e927f6a321ca9517fa950f000701a701d0c902000601a701af21bf200da306001a01a701a101000605ce01ad2bd709860793cbb7d6ef03a096d3bee101f9dab28c870182e69a9ed93bba8bf6d723d68794810bf282b1ab0ac181cf9309ce97b6bd03c0ab9ab1039a87e7bf01f684d7d97aa3879949000501ae01b6f3d103000901ae01a9d4bb03000501ae019587b178bd872894ad21ca95188c9b0f000701ae01d3a702000501ae0142e121bf1f0dad07001a01ae019501010000010700810e8902000db92be30986079a82abc7f303a38cd9cf9d01fbbae8fcab0183dbe1d3b53befc3d4bb23f68effbd0bfcdaaabf0acababd8709d6e98a8903c3be94ad039cf8ae8301f7e1e8b57b90f9f544c9d48b26d9b8cd12d9f48309e5f9dd05aeb98f02d5fea501968dad79a9ab28b8b921ca9518a1ef7f000701a701d6cb02000601a7019d21bf1f0db906001a01a70188010200000e8702000dbb2be50986079b8bbef08903a3cb85a7a701fbe09ce4b10183efadc6ef3bf8b7cee123fbbafc870bfebea9ad0acc83fa853b000601d201c481a8d704000601d201c1dbff9304000901d201d3eda303000901d201c2eb850196a3d70189b9b95c91d128bebb18a5bd14000701d201d79102000601d201a721bf1e0dbb06001901d2010e8601020000050a041d1818060e012a0404010c040501010101140000001c0301010101011d0f1c0c040303013118011231000a04f0010dc52bef098603a682dfdfd901fd9b9feccf0184d1a988913ca4fbb29f249696eaf90c87b2a3d30ad3f3aafb2c0006019e01c6d18ea9040006019e01b29ad6c3040009019e01e695dd030009019e01c5b9fb019793a9018a9fc75c91d128dcc518b7c3140007019e01d9ef020005019e0143d921bf1d0dc507001a019e01fb010006019e01cd2bf7098603a7fc8ec08101feb0ef8ce701859fd8d5f93cc8cb9bb724abc6dda10c8ec29f8b0ada999ef32b0006019801c8dddfd104000701980183fcfb030009019801f4e9a5030009019801c7c5f30197ecd1018af19f5c91d128f4cd18c5fb140007019801dc870200060198018121bf1d0dcd06001a019801f301010000000dd32bfd098601ffa18ac4f90185dabcb0a73ce3a78aa924bbcad2ff0c93ee9bd50adef5d5ed2c0006019501caa79ccf040006019501b3d2f9e504000801950118ffe7fb040009019501c98eed0198afcf018baec15c91d12986d318d0e5140007019501ddd90200060195019f21bf1c0dd306001a019501ed010100000de702000dd92c830986018695a08ad53cfe82f99b24cbcec8dd0c999a989f0ae3d28ce70884d0eda503cbf0d9cd02d6f0a4b701b4a1f6cf5dc1c48f30fde0d1198ae6d10dadf7b9069dfc8103cad7e70198f2cd018bebe35c91d12998d918dbcf0d94e706dbd103dfab01eab97ae744bd21bf1b0dd90b950a9b0983038101e701a5694d372321150f0b07050301130de60102019800370101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block23 (.nil))
      32 2678 0xc872ab1098620a5a3c7938113affbddf1e708e7a0fc90e906bad3f4d0cd02f7e0a9b0a301e1b9e5d095768bfeb08b35d6f3d085209ac5b0830ade97908109beaf89b908d6d8c7b70394e5839302f29dc2bd01f2efe8a558000601bc0185f3d924e6a3991498f1810ac9fe9f05a0f2df13000501bc0186ca9371ffb724a18721ca9515e0d10f000701bc01a5f502000601bc01a31ed1220c8706001a01bc01ff01000504b101f502000c8d2ab7098620b5ace8edcb13b9ce8bdbad08ebd285a9c306bdefaec98f02f99bacb8c101e2aa8188a776c6e28ab935f1cfbef720aac9a5e10ae3c38ccb09c38bc0b308db81b19d0396aec09102f3d5e5df01f3e8d9d75a000601bc01aae19324f8cbd314a2f7cb0acfa09505a3c1d513000601bc018d9171ffb724b38d21ca9515ebbb0e000701bc01a7c702000601bc01c11ed1220c8d06001a01bc01f401000504b101ef02000c912abb098620c088a9ffa713c084ffccb108eec88bb9ff06c081d599bb02fa9883e8d501e2f4e8d8b376edf9f1ad3683b7b3c320b5a19ef50ae78b8aa709c69ebaaf08ddf1f7e10397b4e8e502f4d0d2cb01f4b9a5a35a000601b901c3aa8f2584e6cf14a9d1a70ad2e1b905a5a0f913000601b901b9e571ffb724bf9121ca9515f2d70e000701b901a8d302000601b901d51ed1220c9106001a01b901ee0100060be101972ac1098620d091cbd9f113c9d7adb5f708f2f994d2d906c39d8f91fd02fbd386f0f301e3e58490c577a8ddcbdb369e93a2b520c5a594d30aecb786f109cafaf1a908e29ae1c70398fea5e302f688f5ed01f5b296d556000501bc014ae897c925978f8914b3d7f10ad883af05a7efef14000501bc0187fce371ffb724d19721ca9515fdc10f000701bc01aaa502000501bc013cf31ed1220c9707001a01bc01e301000508f201d702000c9f2ac9098620e5c8cdfda913d6c59597ff08f8e5a0f3d106c7c1dcb2d502fdccb5d19b01e4fad3b0dd77f78d99c336c1e38bcd20dad586fb0af3c782a909d1a0e5a108e7fbeecf039b8af78b02f7fecfc501f6d3aded5a000601bc0199a9c125afc58114c18ba90adf85f705abaeb713000501bc0188d68b71ffb724e99f21ca95168bf90f000701bc01acbd02000601bc019b21bf220c9f06001a01bc01d6010200000fd102000ca32acd098620f0a48f8f8513dcfc89898308fbdba7848d06c9d483838102fec98d81af01e5c5bb80e9789ea580b736d3cb809920e5ad808f0af78f808509d4b3df9d08eaecb593039c919fdf02f8f9bcb101f7a3f9b960000601e101b1f2bd25bbdffd14c7e5850ae2c79b05ad8ddb13000601e10182df71ffb724f5a321ca951693950e000701e101adc902000601e101af21bf220ca306001a01e101d0010200003b0b010118182a0105041413020516140005140119030101180c241729041603010101011011000a0e91010cab2ad5098613e9e9f0eb8b0981c7b3a58506cdf8d0a3d90380c2bbe1d701e6db8aa18178ecd4ce9f36f79ae9b120fadcf2b70afe9efbbd09dad9d39508f0cdc29b039e9df18702faef968901f8c590d151000601b301e384b525d495f514d598bd0ae9c9e305b0cca313000501b30189dc8771ffb7258dab21ca9516a1cd0f000701b301afe102000601b301d721bf210cab06001a01b301c301000601b301af2ad9098613f0a0e4dc8f0984bdb9b5c106d08af6f4850381bf9391eb01e7a5f1f18d7993ecb593378982ddfd2185b4ebcb0b81e6f99909ddeccd9108f3be88df039fa499db02fbea82f501f995dc9d50000501b3014bfbcdb125e0b0f114dbf2990aed8b8705b2abc714000501b3018a88db71ffb72599af21ca9516a8e90f000701b301b0ed02000501b3013deb21bf210caf07001a01b301bd01000601b301bd2ae709861486e0faa7dd098edaceef9306d7cafe8d9f0384f3c4fab101e9abdcc9b77a9cffdda937c7aeb68721aae8d3d10b8ea2f19b09e8eef88308fdc7ffcd03a2faa88102ff97ffef01fbafe4e750000601b301d1cce3268b8fa314f3ac9b0af9afc505b8b98513000601b301a58171ffb725c3bd21ca9516c28b0e000701b301b4d702000601b301b121bf210cbd06001a01b301a701010000000cc12aeb0986148d97ee98e10991d0d4ffcf06d9dda4ddcb0385f09caac501e9f6c499c37ac497c49d37d996aad321b5c0cce50b91eaeef709ec81f1ff0980b8c69103a480d0d5038092ecdb01fc80b0b357000501b6014cea95df2697aa9f14fa85f70afcf0e905ba98a914000501b6018bd1d571ffb725cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001a01b601a101000502e9019902000cc72af109861496ea9c82a7099681de98a906dcf8ded68d0387ab9fb2e301eae6dfd1d57afefb9ecb37f3f299c521c5c4c2c30b9796ebc109f0dea8f90984e1aff703a5ca8dd30381cb8ffd01fcf9a1e554000601b3018f839926a9d2d915848cc10b8292df05bce79f13000601b30194d371ffb725e1c721ca9516d4910e000801b301b501000601b301e321bf210cc706001a01b3019801000602e901c92af30986149a85d5fae90997bce1a0c706de81f1fea30387e9cb8aed01eb8c93b9db7b92c7928537fce693eb21caf0bf8d0b98faeaaf09f2a7e5f7098699d39903a68da1fd038288c6b301fda1c7cb50000601b6019ba7d726afe0971587b9af0b83f3b105bdd6f113000601b601aafd71ffb725e7c921ca9516d7df0e000701b601b7fb02000501b6013eed21bf210cc907001a01b6019501000502e9019102000ccd2af7098614a0bcc9ebed099ab2e7b18306e09498cecf0388e6a2bb8101ebd6fb89e77bb9def8f9388ece88b721d5c8b8a10b9cc2e88b09f5badff309898a99dd03a793cad1038383b39f01fdf2939754000601b301b3f0d326bbfb93158e938b0b87b4d505bfb69513000501b3018cd7d171ffb725f3cd21ca9516defb0f000701b301b98702000601b3018121bf210ccd06001a01b30190010005049f010cd32afd098614aa8ef7d5b3099ee3f0c9dd06e3afd2c791038aa1a5c39f01ecc796c1f97bf4c2d3a738a9a9f7a921e5ccadff0ba1eee4d509fa9796ed098db383c303a8dd87cf0384bbd6c101feeb84c951000601b601d8de8d26cea3cd159899d50b8cd6cb05c2858b13000601b6019acf7290f92685d321ca9516e9e50e000701b601bad902000601b6019f21bf210cd306001a01b60187010100000f8502000cd52aff098614adaab1cdf509a09ef3d1fb06e4b8e5efa7038adfd19ba901ececcaa9ff7c888ec6e138b29df1cf21eaf8aac90ba3d2e3c309fbe0d3eb098eeba6e503a9a09bf90384f98cf701ff93aaaf5a000501b6014de582cb26d4b18b159bc6c30b8eb79d05c2f4dd14000601b601b0f972a2ff268bd521ca9516edb30e000701b601bb9f02000601b601a921bf210cd506001901b6010f84010200000efd02000cdb2b85098614b6fcdfb7bb09a4cffcead506e7d49fe7e9038c9ad4a3c701eddce5e2917cc2f2a18f38ccf9e0c121fafca0a70ba8fee08d0a80bd8ae509939490cb03aae9d8f70386b1b09902808c9be10192f9a1f34e89f08526e6d9c515a5cd8d0b93d99305c5c3d302d5fea5018df3f772d991269ddb21ca9516f89d0d94e706dbd103bcf101eab97ae73fc721bf210cdb0b950a9b0983038101e701a5694d372321150f0b07050301130efc010201ba003d0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block24 (.nil))
      29 2496 0x11c502000ba729d109861ea48fabe9e11295d680d98708a18fe985c906879cd5c8ad02e0aff8acc301d3b6aecdf56edfc38aab32abb5e1e51e9a86d4a30a88d7c6e108f2e89a990891cbaad702fbcdb3b302db998e9d01e3e1d2850194e698b14bf5f0d722c19bf914daaaaf0aeca2b106a882cb02facf997e9ab373b79d6680f52280a721ca9514b3b109a2ff06929f038bd50193000601bf01c31ed1230ba706001a01bf01c40102000001070081000bab29d509861eaeeaecfbbd129c8cf4ca8b08a485ef96850689aefc98d902e1accfdcd701d481969e816f86daf19f32bd9dd6b11ea4decdb70a8c9fc4bd08f5fb94950894bbf19b02fcd3dc8702dc93fb8901e4b29dd101959aebcd4c90df9b22cdb6f514e1d4930af08dcd06aaa0bf02fbd5957ec78773e08966a581228cab21ca9514bacd09a6a306929f038ce10199000601be01d71ed1230bab06001a01be01bb0101000011b702000bad29d709861eb498cdc4ab129fa8aec2cd08a5c0f29ea3068ab88fc0ef02e1eafbb4e101d4a6ca86876f9aa6e4d932c691d0d71eaa8aca810a8e83c3ab08f7c4d1930895f494bd02fd96f0b102dcd1b1bf01e4dac3b70195b5959b4c9e96bd22d3c4b314e5a9850af2839b06abafb902fc98937eddb173f4bf66b7872292ad21ca9514be9b09a7f506929f038da70198000601be01e11ed1230bad06001a01be01b60102000011a902000bb329dd09861ec4a1ef9ef512a8fadcac9308a9f1fbb6fd068dd3c9b9b102e3a5febcff01d596e5be996fd58abf8732e0edbfc91eba8ebfdf0a93afbff508fca1888d089a9cfea302fee0adaf02de89d4e101e5d3b4e901968492854cc6bca322e5eced14f0a7db0af7e48506aedca702fde18d7fa0af74b1e166ed9922a4b321ca9514c98509aceb06929f038ef90198000501b80138ff1ed1230bb307001a01b801a80100050fc4010bbf29e909861ee4b4b2d48912bc9fb7ff9f08b2d48de8b106948abdaab502e69c84cdbb01d6f79caebd70cad1f3e33396a59dad1eda96ab9b0a9e87b9890985d9f68108a2eed1ef0381f3a7ab02e0fa9ba501e7c597cd699fb9a346cbd2a1238abde113a0a2890a8ae7970581bfd76f000501b80180a6ab67d9bd22c8bf21ca9514ded909b6d706929f03929d18000601b801bb1ed1220bbf06001901b801118d02000601b801c929f309861eff9995c0af12cca8d9d9e908b9fb9d91c70699b89df3a302e8d3df85ed01d8b29fb6db71accdb58533c2e980eb1ef4f29a8d0aa6fbb3af098dc9a6f708aa8882990384c38cfd02e3adabb301e98ed4cb69fb83c5478988d723a9819713b182af0a93cab10585edf16e000601b80195fd68b3db22e6c921ca9514f0df09bef106929f0394fb17000601b801ed1ed1220bc906001a01b801f701010000000bcb29f509861f84c6f6899d12cfc493d2ab08bbb6a099e5069ac1b19bb902e9928addf701d8d7d39ee171c099a8bf33cbdcfb911efa9e96d70aa8dfb29d098f92e3f508abc0a5bb038586a1a702e3eae1e901e9b6fab16a8dabff4795ad9523af8ed513b4af9d0a95ab830586ddc375000601bb01aca768c5e122eccb21ca9514f4ad09c0c306929f0395c117000501bb0139f71ed1220bcb07001a01bb01f30101000010eb02000bcf29f909861f8fa2b79af912d5fb87c3af08beaca6aaa1069cd3d7ebe502ea8ee28e8b01d9a2baeeed71e7b18fb333ddc4efdd1f84f68feb0aaca7aff90992a5ddf108aeb0ebff03868cc9fb02e4e5ced501ea87c5fd6ab1fcf347adf69123bba9d113bb88f90a98eca70588bce778000601bc01d8fb68e9ed22f8cf21ca9514fbc909c3e706929f0396cd17000601bc018b1ed1220bcf06001a01bc01ea01000504ec01e702000bd129fb09861f94d097e3e712d996c1bbf108bfe7a9b2bf069ddceb93fb02eacd8de69501d9c7eed6f371fafd82ed33e6b8ea831f8aa28cb50aae8baee70993ef9aef08afe98fa10386cfdea502e5a3858b01eaafebe35a000601d801ba9acf23c1b78f13beb5e70a9accf90589acb913000501d80181efa568fbf322fed121ca9514ff9709c5b906929f03979318000601d801951ed1220bd106001a01d801e601020000190515031701090e1002020202191701140317000b01d801df02000bd529ff09861f9fabd8f5c312dfcdb5acf508c2ddafc2fb069fef91e4a702ebc9e596a901da92d6a6ff72a294e9e133f8a0decf1f94fa85c90ab1d3acc309978294eb08b2d9d5e50387d686f902e69df1f701eb80b7af5a000601d801d2e3cb23cdd28b13c58fc30a9e8e9d058b8bdd13000506cd01829bf9699fff238ad521ca951586b309c8dd06929f03989f01d6b770a93aa91ed1220bd524001a01d801de010200006e070316100703181104032e020f020202020101141a000804f501d302000bdb2a8509861fafb4fad08d12e99fe396bb08c78eb8dbd506a38acbdce902ed84e89ec701db82f1df9172dcf8c48f3492fccdc11fa4fdfba70ab6ffa98d099bdecbe508b782bfcb03899fc3f702e7d6959901ebf9a8e15a000501bc0147f7d18523dffac513cf968d0aa3b093058ddad302e6decb0182def771ffb7239cdb21ca9515919d28000701bc0199f102000501bc013ac71ed1220bdb07001a01bc01d20102000010bb02000be72a9109861fcfc7be85a112fcc4bee9c708cff0cb8d8906a9c1bfcded02effaeeaf8301dce3a8cfb573d2bff8eb34c8b4aba51fc585e6e30ac1d7a2a109a597b9d908bfd49397038cb2bdf302eac6dbdd01edeb8bc560000501e30148c1abf92484cbb913e3a3a10aadf3ff0592f8bf02e9ce970183e4f371ffb723c0e721ca9515a6f128000701e3019d9501eab970a93b831ed1220be70e001a01e301ba0102000076010124022d08030119180d0b120005120106030419100404087c24240a02010e0f000a0396010bf32a9d09861fefda81bab5138fe99abcd308d8d2ddbebd06aff8b3bef102f2f0f4bfbf01dec3dfbfd974c887adc734fdec89891fe58dd29f0accaf9bb509aed0a7cd08c8a5e6e3038fc5b7ef02edb7a2a101efdceea957000601d6018b86ed24a99cad13f7b0b50ab8b7eb059896ab02ecbde30184eaef71ffb723e4f321ca9515bcc527000701d601a0b902000601d601bf1ed1220bf306001a01d601a3010100003908020301010e222e0218111303040401011218000701c101109502000bfb2aa5098620859183dded139cd7829edb08debee9dfb506b49d80dfc902f4eaa39fe701dfd9aedff17596b6fbaf35a1bbf2a11ffabdc4c70ad3bf96ed09b4f69bc508ce86f3eb0391d2899702efacfbf901f0fe85c10192f9a1f349bc98e524c1d2a51484e3ed0abfbab3059bd4f302d5fea50185c49771ffb723fcfb21ca9515cafd0d94e706dbd103a2d101eab97ae73be71ed1220bfb0b950a9b0983038101e701a5694d372321150f0b07050301131094010201ba00330101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 197 0xf91020005060189020100000f870700050601ff0100050601f10100051b01d7021601012a0205141948040a050ed51000055d01cf0100050601c90100052001c70214104811060107220301020308020702030112050200000ea91b00050601a50100050601a3010005060197020100000e8b02150103181404180906020205180408051a02030114050e89020300000e872600051d01fd0205040f080191100818180c010206040e050200000df51800050601ef020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block26 (.nil))
      36 206 0x10e90200053a01e1021a0301051702300f080d240e03040301100510df1600051901d502150501010e08170a1111040348010e0510d31400053701bd0201000010a50209181206081018071124010a011500065501109702680e0209272907181304010214010101100510950203000010811d00050601f70100050601f10100050601e50100050601d90100050601d30100051c01c5020a270c020c1104022e03050c07010e050200000fbf1700050601a90100050601a301000506019b020100000f9702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1429,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xf930200050601057e010f870200050601ff0100050601f10100051b01d702020202010c3a061247040a050ed51000055101cf0100050601c90100051c01c702170f22060e1106020101191809100e050200000eab1700050601a50100050601a3010005060197020100000e8b0212071503280f0604040b350c0c050e89020300000e891e00052201fd0271050101110718180d0202030418170104050c0414050200000df51d00050601ef020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1429,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block28 (.nil))
      36 205 0x10e90200053a01e1020b1b171801172b05030f010201040e0510df1400051b01d50219030a0e17012e0110011f030b040701100510d31600053701bd0201000010a702670a05020a081c091126081a090d020110050200001097021005020c4e02020314160b1003010e0510950203000010813800050601f70100050601f10100050601e70100050601d90100050601d30100051a01c5020d0704303f1a0502060307090c050200000fbf1500050601a90100050601a301000506019b020100000f9902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block25 (.cons rankEight1155Head1307component_02Block27 (.nil)))
      21 437 0x11e90200050601db0100050601c70100050601bd0100050601b90100050601ab02010000118f0700050601f90100050601f50201000010ed020109001a01010c03870101070081000b9929c309861dfecf87ebdf11ff95eb8db90896f2d3cbf705ffdcceaf9302dcfbc6c3fd01d1b0c3f5cb6dd6afe29531ed8a89db1df4d2ec9d09fc9bcedf08e7e5efa70887c1b3e902f7f7a58d02d7eb91a301e1c7c9bb0193adf58f4b97ede92296bdc714c0d8910adeeb8f06a099f502f6faa77cfe8d72a8a36582cb21d69921ca95149a8f0997c106929f0387eb0194000501be0137fd1ed1230b9907001a01be01e70101000011d902000b9f29c909861e8ed8a9c6a91288e898f6ff089ba3dce4d10682f888a7d502deb6c9cc9b01d2a0dfaddd6e9193bcc33287e5f8cd1e84d6e1fb0a81c7cba908ecc2a6a1088bea9dcf02f9c0e28b02d9a3b4c501e2c0baed0193fcf1f94bc093cf22a8e68114cbd6e70ae4cbf906a3c6e302f8c3a17dc18b72e5c565b8dd21e89f21ca9514a4f9099cb706929f0389bd01d6b770a9389b1ed1230b9f0b950a9b0983038101e701a5694d372321150f0b070503011311d8010201c1000b0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block31 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block14 (.cons hcut01 (.cons rankEight1155Head1307component_02Block6 (.cons rankEight1155Head1307component_02Block5 (.cons rankEight1155Head1307component_02Block22 (.cons rankEight1155Head1307component_02Block21 (.nil)))))))
      21 145 0x11d10200050601bd0100050601b50100056b01af0205010627032905022d0c08080c0511ad0203000011a1021a160f0b2504070a081e09100c0502000011872c00050601f10100050601ed0100053a01e5020100000500225101119302000506018f0201000011810700050601e70201000010d30206122f0330170112050e040106010e0510d102031c00210101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2001 0x10700810ed102000cff2ba7098609bd9ce0f19706f9d9adb9b30394b4a0a5dd01f2d2c6c9eb7f8ce1f5f539e2f2a9fb22d4f7e5fd0bc6fda1ff0a9afd98c709ad898baf03b3d4b2ed038f8383e50285b2d1db53000a01d301cdbee703000901d301d49ba103000501d30190ebed759dfd2789ff21c49317b9990f000701d301c6dd02000501d30140fb21b9200cff07001a01d301d00102000014010f0e04141846020510040c0000000b500101020101111d0218010c22000b0a8401832bab098609c092a480bb06fbeba2f7e70395b0e1aae901f39da0e6bf7fb3f2daa139f4d7868f22dfcdea890bcac4ce830a9e8fcaab09aff9d1f303b4dac3b9038ffdf0d10286838eef4a000a01b001d9d7cb03000901b001d5fa9d03000601b00198b975c28927968321c49317c0b50e000701b001c7e902000601b0018f21b9200d8306001a01b001cb010100000ec902000d852bad098609c1cd85c88d06fcf49dd7810395ef81edaf01f3c2cdf4e97fc7bb8cb739fdc9b49922e4f8ec8f0bcca8a4850a9fd8e39d09b1b1f59503b59dcbdf0390bba7870286abadb90192def8a544bdafcd27dfe3fd61000901ad01d6e9db03000501ad0191aedf75d48f279c8521c49317c4830f000701ad01c8af02000501ad01419921b9200d8507001a01ad01c801000604a7019d2bc5098609d38e98a3e50789dfdecdb9039bda888bf701f782eba0e10181b29fe6bf3ae8a5dd9123a4fd84d70be1d4ac9d0ab2c78df509c2d59cad03bbc2afa703969cb48f028a8e9cb178fae9ff4f000501ca0182848703000901ca01a3a3cb03000601ca01baa777acd727e49d21c49317efab0e000701ca01cef702000601ca019121b9200d9d06001a01ca01ab010100002709181202020130010e01030112000505cc011201000705de010ea702000da12bc9098609d683dbb389078bf1d48bed039cd6c9918301f7cdc5bdb50181d9b0caeb3afa8ab9a523afd388e30be59bd8a10ab5d9bfd909c5c5e2f103bcc8bff3039797a0fb028aded9c5799fb4ab54000501b0018dc3d303000901b001a4efe703000601b001e6f377d0e327f0a121c49317f6c70e000801b0018301000601b001a521b9200da106001a01b001a6010200000ea502000da32bcb098609d7bebcfadb078cfaceeb87039d94e9d3c901f7f2f2cbdf0181ecf8fd813b82fce7af23b4fe8ae90be6ffaea30ab7a2d8cb09c6fe869303bd8bc8990397d4d7b1028b86f88f79b1d9c159000501a70193a3b903000901a701a5d5f503000501a70193fd9977e2e927f6a321c49317fa950f000701a701d0c902000601a701af21b9200da306001a01a701a4010006088901ad2bd509860792a7b4c789039fcc8ca0a701f9add493b10182cee2f7ef3bafb8cde123cfd595870beff1dcad0abf90d58509ce97b6bd03bfdaf1d7039a87e7bf01f684d7d97a8d93af49000501a701b082b703000901a701a9d4bb03000501a70194ecd778bd872894ad21c493188c9b0f000701a701d3a702000501a70142e121b91f0dad07001a01a7019901000507f4010db92be109860798dd9582a503a2c1cfafcb01fb8de2e9ad0183c495a4f33be4e6e29d23efd7a1ab0bfac7e0b90ac8c7eab109d6e98a8903c2eda3bb039cf8ae8301f7e1e8b57afaf2b344bdafcd26d2c19b12d6c79509e4998b05aeb98f02d5c1830195f2bb79a9ab28b8b921c49318a1ef72000701d601d6cb02000601d6019d21b91f0db906001a01d6018b010100000f040203170f220f020203011918060607020101010116000000031a033e030302011918050e04020e2e000a06a2010dbb2be309860799e68fe1bf03a2ffeff29101fbb38ff7d70183d7ddd7893bedd990a723f582a3b10bfcabb6bb0aca9183a332000601a101c3b0abe104000601a101c1b9a58504000901a101cfb7f503000901a101c29aa3019688e10189b9b95c91d128bebb18a5bd14000701a101d79102000601a101a721b91e0dbb06001901a1010e89010100000dff02000dc52bed098603a5b792beef01fcedf1bfa90184b9c7d1f73c9a94f6d9248fd9adcf0c859de4c50ad1feffdd36000601a501c5ffd59f04000601a501b29ad6c304000901a501e1dd8b03000901a501c4e8dd0196f89f018a9fc75c91d128dcc518b7c314000701a501d9ef02000501a50143d921b91d0dc507001a01a501fe01000901a501f702000dcd2bf5098603a7b094c98701fe83a5f8d1018587e99acf3cbddeaf8124a585b5e70c8cacbccd0ad8a3e3a52f0006019f01c88bf6b7040007019f0183fcfb030009019f01f0ae83030009019f01c6f4a50197d1b7018af19f5c91d128f4cd18c5fb140007019f01dc87020006019f018121b91d0dcd06001a019f01f601020000010700810df102000dd32bfb098601fef3ada3cf0185c2c2b1913cd8b5b99f24b586bbf90c91d7bed30adcffadfb330006019201c9d58fa9040006019201b3d2f9e504000801920118fbaadd040009019201c8bcfb019894a9018baec15c91d12986d318d0e5140007019201ddd9020005019201449f21b91c0dd307001a019201f001020000000dd92c8109860185fd9bc7d33cf38cc3bd24c587c28b0c9782c0d90ae1daf8d1088398ca8303cb9ea89b02d6b2ee8101b4a1f6cf5db0e3e930f4fdb71986a7b70dabc58f069ced8703ca85d10198d79b018bebe35c91d12998d918dbcf0d94e706dab703dfab01ea8f7ad137df21b91b0dd90b930a9b0983038101e701a5694d372321150f0b07050301130de901010195002f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block32 (.nil))
      31 2393 0x6010301011206100701096f090f181818011200081395010fdb02000c9f2ac7098620dfd8d0de9f13d381fd9ef908f7989682b706c6aba9dfd302fd8887abbd01e4d1d19a8b77e1cf8dd536b881869b20d4e783dd0af1cd819f09cfc3ede708e7fbeecf039ac1a4cd02f7fecfc501f6a795fb5b000601bc0199a9c125a8ec8714c18ba90adf85f705aab48113000601bc01bdcd71eb8124e99f21c493168bf90e000701bc01acbd02000601bc019b21b9220c9f06001a01bc01da010200000fd502000ca32acb098620eab29c96a313d9b7ddda9508fa8dd991db06c8bd9f9e8702fe84c8b0c901e59cabb6df7888dff28136c9e5e2af20dfbd87e90af594ada309d2d69fcb08eaecb593039bc7b59902f8f9bcb101f6f7d38f60000601b301b1f2bd25b584eb14c7e5850ae2c79b05ac92fd13000501b30188ea9971eb8124f5a321c4931693950f000701b301adc902000601b301af21b9220ca306001a01b301d401000602e901ab2ad3098613e6a39ed0cd08fff8dfb0a306cce18a9aef02fffdcabae101e6b1dff08778d781bad936edaf9ad720f4e990810afca385ab09d8fb839308f0cdc29b039dd3d6b102faef968901f898cdb750000601b601e384b525cdb6b314d598bd0ae9c9e305afd0f513000601b601c3b171eb81258dab21c49316a1cd0e000701b601afe102000601b601d721b9210cab06001a01b601c70100050a9701c102000caf2ad7098613ecd8ff8be90982eea2bfc706cef2ffd9a30380fa8bbfed01e6fcba8cdb78fe929f8536ff93f6eb20ffbf948d0affeab1af09dc8db4f708f3be88df039ed9e6fd02fbea82f501f8e98acb54000501b3014bfbcdb125d9cf9714dbf2990aed8b8705b1aff114000501b30189effd71eb812599af21c49316a8e90f000701b301b0ed02000501b3013deb21b9210caf07001a01b301c001000604a001bd2ae5098614839590db8b098d89cdb58506d6b1daf3d90384adef91d701e981f5f1817a878cfe9f37bdb4b9b121a4eca2b70b8ca48bbd09e78de39508fdc7ffcd03a2afa18702ff97ffef01fb82e0d150000601b301d1cce32684a5f514f3ac9b0af9afc505b7bca313000601b3018c8771eb8125c3bd21c49316c28b0e000701b301b4d702000601b301b121b9210cbd06001a01b301ab01000604a001c12ae909861489caf196a7098fff90c4a906d8c3d0b28d0385aab096e301e9ccd08dd57aae9de2cb37cf9995c521afc2a6c30b8febb7c109eaa094f90980b8c69103a3b5b1d3038092ecdb01fbd39de550000501ba014cea95df2690bed914fa85f70afcf0e905b99b9f14000601ba01b8d371eb8125cfc121c49316c9a70e000701ba01b5e302000601ba01c521b9210cc106001a01ba01a501000808e4010f9d02000cc72aef098614939bc1ef910994afb59b9f06dbdec0cfdb0386e591deb501eabcd7b8d37ae8f6f98d37e9f09fe321bfc3acd50b9596b9c709eefbdfcf0984e1aff703a4fecac50381cb8ffd01fccbf9c355000601b3018f839926a2e3ef15848cc10b8292df05bbe9d913000501b3018bfbc571eb8125e1c721c49316d4910f000801b301b501000601b301e321b9210cc706001a01b3019c01000605f701c92af109861496b6b28cdf0995ea96e2f106dce7bbaef50387a3b2a0fb01eae284c6fd7afcbfaba337f2e2cded21c4eeaedb0b96fa8fc909f0c4f8c1098699d39903a5c1d2eb038288c6b301fcf4988d50000601b3019ba7d726a8f0a11587b9af0b83f3b105bcd99713000601b30191eb71eb8125e7c921c49316d7df0e000701b301b7fb02000501b3013eed21b9210cc907001a01b301990100050996010ccd2af50986149cec92c7fb0998dfd9f29506def9b0eda903889ff3a68701ebacdee3d17ba3d08fcf3884c7aa8121cfc4b2e70b9ac1bbcd09f3d7aaa509898a99dd03a6c7e3b7038383b39f01fdc4d5a151000601db01b3f0d326b58985158e938b0b87b4d505beb89313000501db018cbeb771eb8125f3cd21c49316defb0f000701db01b98702000601db018121b9210ccd06001a01db0193010100000b4d0c0604011504180f04060c0000000c02321303015e120305192f01010e24000b068801d32afb098614a6bce3a0e5099d8ffec98b06e294a18af70389dad4edd901ec9ce68ecf7bdea9a691389f9eb49f21dfc5b8f90b9fecbdd309f8b2f4fb098db383c303a890fca90384bbd6c101febdb0ff50000601b601d8de8d26c7ae9b159899d50b8cd6cb05c186cd13000601b60181a97290f92685d321c49316e9e50e000701b601bad902000601b6019f21b9210cd306001a01b6018b010100000f8902000cd52afd098614a9d7d3beb3099ecae090dd06e39d9bea91038a98f5b09f01ecc2939cf97bf1f1d8a738a890e2a921e4f0baff0ba1d093d509f9fc8ded098eeba6e503a8d484cf0384f98cf701fee5cfc95a000501b3014de582cb26cdbacd159bc6c30b8eb79d05c1f68b14000601b30197cf72a2ff268bd521c49316edb30e000701b301bb9f02000601b301a921b9210cd506001901b3010f8801020000000cdb2b83098614b3a8a4979d09a2fb84e7d306e6b88c87df038bd3d6f7f101edb29ac7f77caccaeee938c2e7ecc721f4f1c1910ba6fb95db09fed7d8c309939490cb03aa9d9dc10386b1b09901ffdeaba758000601ba0189f08526dfdfe315a5cd8d0b93d99305c4c4c513000501ba018ddac172d991269ddb21c49316f89d0f000701ba01bcf102000601ba01c721b9210cdb06001a01ba01ff01010000010700810ef302000ce52b8d098614c3aed5aba309aaa0eccded06ebe4f1e3e1038e8af9c4cf01eeecfc8fc97d8eb4e9d738efa3d2f9228fc8cbaf0bafedc3e50a86c5d4fd099aadc0f503acecc6ff0388e4c0a70281a7c4995e000501e5014ec7a6bb26fe9ddd08000901e501c8f1fb03000501e5018ec9ff73b3af26bbe521c493178aa30f000701e501bfcf02000501e5013ff921b9210ce507001a01e501f2010200000b0a030e081a270405110715030313010101120000000b010a0305181701181203022a070c0a0102122e000a01ba010cf92ba1098614e3bbb7d3af09b8ecbc9aa106f6bebd9be50392f9bede8b01f1e2bf9eed7ed288dfb339c89b9fdd22c4f6dfeb0bc1d29ff90a96a1cdf109a8e0a1c903b28b99fb038dcae0c30284b9f5fd0192def8a544bdafcd27bb99d112d6c79509e4998b05d1cce702d5c1830190a8fb74e7eb26f7f921c49317aeaf0d94e706dab703c58b01ea8f7ad140dd21b9210cf90b930a9b0983038101e701a5694d372321150f0b07050301130ed7010101b000350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block33 (.nil))
      28 2438 0x119302000bbf29e709861edef2be9dbf12b8f7f291d908b193cb93d70692fda685f302e5dbeeb19d01d6d0dbeaab70b6bca5b5338d8fe2bb1ed4d6a1bd0a9c9ce0bf09848ac38708a2eed1ef0381ae96ad02e0fa9ba501e79bda9b698ccbf546cbd2a1238499a713a0a2890a8ae7970580cce173000601bb018fad67d9bd22c8bf21c49314ded909b6d706929f03929d17000601bb01bb1ed1220bbf06001901bb01119202000501bb01fd02000bc929f109861ef9d2bae9c912c8fea3a5df08b8b9b2f9f10698aa8be1f502e89390fdfb01d88bbdb1fd7198a6a0a333b9cbc8ed1eefadabdb0aa58f8ec9098bf8bfc108aa8882990383fdbfeb02e3adabb301e8e4f38d69e885e3478988d723a2d7a113b182af0a93cab10584fa9772000501bb0180feeb68b3db22e6c921c49314f0df09bef106929f0394fb18000601bb01ed1ed1220bc906001a01bb01fc0102000010f902000bcb29f309861efeffa0c5cb12cc9993c3ad08b9f494c1c30699b386c18f02e8d1b1c0c101d8b0eac0a771abeed2b933c2bdf6f71ef4d8ade10aa6f2e4cb098dc1d8b308abc0a5bb0384c0c89102e3eae1e901e98d91d769faaaf94795ad9523a8e3d313b4af9d0a95ab830585e9d578000601bd01959168c5e122eccb21c49314f4ad09c0c306929f0395c117000501bd0139f71ed1220bcb07001a01bd01f8010203000707ed010bcf29f709861f89d8ebfdcf12d2cef3fec908bce9d7d0e7069bc4fbffc302e9cdf2c5cd01d8fbc4dcfb71d2ffb6e533d4a2d38b1effaeb1ed0aaaba90cf0990d48a9708aeb0ebff0385c6d8dd02e4e5ced501e9ddceeb57000601b901adf69123b4fcb713bb88f90a98eca70587c8d113000601b901c1dd68e9ed22f8cf21c49314fbc909c3e706929f0396cd17000601b9018b1ed1220bcf06001a01b901ef01000601b901d129f909861f8f85d1d9d112d5e9e49c9708bea4b998b9069ccdf6dedd02ea8c93889301d9a0f1eba571e6c7e8fb33dd9581951f84d9b3f30aac9de6d109929da38908afe98fa1038689e18302e5a3858b01ea85edb556000601b901ba9acf23bb88e913beb5e70a9accf90588b88f13000506b60181d88368fbf322fed121c49314ff9709c5b906929f03979301d6b770a93a951ed1220bd124001a01b901eb01000606b601d529fd09861f99df9d91d512dc9fc4d7b308c199fca7dd069edfec9d9102eb88d48d9f01d9ebcc87f9728dd8cda733eef9dda91f8fafb7ff0aafe592d50995afd4ed08b2d9d5e503878ff1cf02e69df1f701ead6aac956000601bc01d2e3cb23c7a1cd13c58fc30a9e8e9d058a978b02e5a6e5018284cf71eb81238ad521c4931586b327000701bc01989f02000601bc01a91ed1220bd506001a01bc01e30101000010d702000bdb2a8309861fa9e5cea5db12e5f095b09d08c5caa0fed306a1fadcbadf02ecc3b5d4f101dadbd3b2f772c8b1e3e93489d0e7c71f9fb0be910ab59094db099a8b9fc308b782bfcb0388d98ac102e7d6959901ebcf86a760000501d60147f7d18523d9c6e313cf968d0aa3b093058ce5c502e6decb0182c7c171eb81239cdb21c49315919d28000701d60199f101ea8f70a93ac71ed1220bdb0e001a01d601d6010200001b040518170d1b02040101121c11010405011218000701e80110bf02000be72a8f09861fc9f2b0cde712f991b6e1f108ceaaeaacbf06a8b0bcf5fb02efb8f8e49501dcbbe288f373bde490ed34befefc831fbfb2cab50abfe698e709a3c2b4ef08bfd49397038bebbca502eac6dbdd01edc0bde35b000501eb0148c1abf923fe918f13e3a3a10aadf3ff059282b902e9ce970183cda571eb8123c0e721c49315a6f128000701eb019d9502000601eb01831ed1220be706001a01eb01be01020000110701180110101016012c050d0404041000000018260a06260201010312170301021601102a000501010702f80100000bf32a9b09861fe9ff92f5f3138cb2d893c508d78bb3daab06aee69db19702f2aebbf3b901de9bf0deef74b396bdf134f4ad90bf1fdfb4d6d90acabc9cf309acf9ca9b08c8a5e6e3038efdee8902edb7a2a101efb1f59f59000601b9018b86ed24a2dbbb13f7b0b50ab8b7eb05979fad13000501b90184d38971eb8123e4f321c49315bcc50f000701b901a0b902000601b901bf1ed1220bf306001a01b901a701000502f6010bfb2aa309861fffb2a9e5fb13999e9989fd08dcf6b9f8f306b38a88adff02f4a7bdfdd101dfb1a598977581b886c93597f6c8e71ff4e0def10ad1caf4fb09b39eade308ce86f3eb03918a8fa102efacfbf901f0d2efc757000501bd0149bc98e524bb8d831484e3ed0abfbab3059adda514000501bd0185aca171eb8123fcfb21c49315cafd0f000701bd01a2d102000501bd013be71ed1220bfb07001a01bd01990101000001070081000c872aaf0986209fbf8c8e8713acbfbabbd108e5d783a6df06b9bfe8e99b02f79d818cf501e191b3ee9375f6eab3cd35cda4dda32094e2eb950adca0f98709bcd5c38f08d6d8c7b703949cc18502f29dc2bd01f2c4a78361000601b90185f3d924dfd7af1498f1810ac9fe9f059ffa9913000601b901b28571eb8124a18721c49315e0d10e000701b901a5f502000601b901a31ed1220c8706001901b901108302000504ae010c8d2ab5098620afc5bda28d13b6908b94bb08ea87a7fdd506bcdad986e902f8d7e2d4c701e281bb999176b1c3ca8f35e7fbe7c120a4e3f1a70ae1cbfb8d09c1b18de508db81b19d0395e5d9f702f3d5e5df01f3bd82e157000601bc01aae19324f1fcc514a2f7cb0acfa09505a2c8d313000501bc0186f4f771eb8124b38d21c49315ebbb0f000701bc01a7c702000601bc01c11ed1220c8d06001a01bc01f9010100000ff302000c912ab9098620ba9f88da9113bcc5ebcfd708ecfceb8cf906beeccec59d02f9d4a3d9d301e2cc95b5e576d8d4aebb35f9e0c3d520afb9f5b30ae593a79109c4c3bfc908ddf1f7e10396ebeac302f4d0d2cb01f48dbff560000601b901c3aa8f24fe95a914a9d1a70ad2e1b905a4a7cf13000601b901a1c371eb8124bf9121c49315f2d70e000701b901a8d302000601b901d51ed1220c9106001a01b901f201020000000c972abf098620caa5b9ee9713c696bca8c108f1ad8fe3ef06c287bee2eb02fb8f85a1a501e3bc9ce0e37793adc4fd3694b7cdf320bfbafbc50aeabea99709c99f8a9f08e29ae1c70398b583b502f688f5ed01f5869bd30192def8a54ae897c92590babf14b3d7f10ad883af05a6f68902d5c1830187e4b571eb8124d19721c49315fdc10d94e706dab703aaa501ea8f7ad13cf321b9220c970b930a9b0983038101e701a5694d372321150f0b07050301130fe7010101bc00350101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xf950200051e018d021a0101180a2609030506082b1302010110050200000f8b020100000f811f00050601f30100052601d902410401010107030e182308020101011701170a0404040301181b00052201d10100052201cd020505010706190c0c072502010118110713020103141700055101cb0100050601ad0100052301a902060b0402015c0101010118060c040117010212050ea7020300000ea71e000506019b01000506018d020100000e8b021824100c0c0d020102013d010b010e050200000e811d00050601f70100050601f1020100000deb02010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block35 (.nil))
      36 214 0x10ed0200050601e50100050601d90100054c01c102082e010127020501012603090c0404010101120510bf0203000010ab0214030246140304111c1901020c0510a9020b0403161a181601010f071710080103100504000010460005720110850200050601fb0100050601f50100050601e90100051f01dd020f0304010116033015022f1604010e050fdb1400053b01d70100050601c90100050601c30100050601ad0100050601a7020100000f9f020d02020102061215031557211b170115030112050f9d020300000f9b02012600470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block34 (.nil))
      17 1323 0x107008111f702000b9529bd09861deec5e6919511f5c3bda3f30892c1cab39d05fcc194b6d102dbc0c3bbdf01d0c0a8bdb96d9bcc87e731d2ae9ae91de4cef6bf09f6efd29508e389b8ad0884d0eda502f6ade88f02d6f0a4b701e0ced8890192f9a1f34aefc8832284958d14b5d9bb0ad98aa5069dfc8102f5b1ad7cbb8f71ffb764debf21ca9521c4931492f309949d06929f0386df0197000601be01e91ed1230b9506001a01be01f60102000011ed02000b9929c109861df99fb1c99911fbf99ddf8f0895b78dc2c105fed389f58502dcbd84c0eb01d18b82da8d6dc2dcec9331e492f6fd1defa4facb09fab6fe9908e69bea910887c1b3e902f7b3f8db02d7eb91a301e19f959d0193adf58f4b8ab1df2290adf114bd81f70adcf4e906a099f502f6b7917ce7db72a8a36582cb21d69921c493149a8f0997c106929f0387eb0198000501ef0137fd1ed1230b9907001a01ef01ec010200001e0e0a1818110202160416030a030401010201010101160000000601191901180e0819010b0c0f0703012f000c06b5019f29c709861e89a5e2dd9f1285c9eeb7f90899e7b299b70681edfa92d302ddf7e688bd01d1fb8a858b6dfdb682d531feea819b1dffa680dd09ffe2809f08eaf7b4e7088bea9dcf02f8fd91cd02d9a3b4c501e297f0fb0193fcf1f94bb2d0a922a2d38714c7fed10ae2d4cf06a3c6e302f7ffe77daacd72e5c565b8dd21e89f21c49314a4f9099cb706929f0389bd018e000601d1019b1ed1230b9f06001a01d101dd010100001242210901040141030103010c12000b04e401a729cf09861e9ed8f9cda71292b5afaeb1089fd2b8b7ff068691e58fbb02dff0e892d501d390bebeb36ecbd7cbad32a2b3b9c31e94d288f50a86f0d8a708f19c98af0891cbaad702fb89b2e502db998e9d01e3b8eba30194e698b14be8a3e122bb84cf14d6cfc90aeaa9d706a882cb02fa8baf7e83e573b79d6680f52280a721c49314b3b109a2ff06929f038bd5018e000601be01c31ed1230ba706001a01be01c90101000011c102000bab29d309861ea9b2c585ab1298eb8fe9cd08a2c7fbc7a30688a3dacdef02e0eda997e101d3db98db876ef2e8afd932b49895d71e9fa88d810a8ab884ab08f4aeca930894bbf19b02fc8fc3b102dc93fb8901e489a8b701959aebcd4c838dbd22c79db314ddf8850aee949b06aaa0bf02fb91937eb0b173e08966a581228cab21c49314bacd09a6a306929f038ce10198000601bf01d71ed1230bab06001a01bf01c00102000001070081000bad29d509861eaedfaae1ad129c8680879b08a482dd8ef50689acd5ad8902e1abc9daa701d480c5e9b16f86b0e1ef32bd8ac3e11ea4d38f870a8c9bdaad08f5f7e3850895f494bd02fcd2cbd702dcd1b1bf01e4b1c7810195b5959b4c90c2ab22cda9e514e1cca30af089bd06abafb902fbd4857ec6d773f4bf66b7872292ad21c49314be9b09a7f506929f038da70199000601e701e11ed1230bad06001a01e701bb01010000020118130202012f250c0d0803010e0000000701010a0f161703130203260a1301051028000a01c2010bb329db09861ebee5dbf5b312a5d6d0e08508a8b381e5eb068cc7c5cad702e2e6aba1f901d4f0cd94af6fc189f8b132d7e1cdff1eb4d495990a91c6dcb308fad3addb089a9cfea302fe9be4c902de89d4e101e5aaa2df01968492854cb8e0f522dfcefb14ecc8fd0af5e9a306aedca702fd9cdb7f89c974b1e166ed9922a4b321c49314c98509aceb06929f038ef901d6b770a938ff1ed1230bb30b930a9b0983038101e701a5694d372321150f0b070503011311ad010101b800190101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1427,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 268 0xf950200051c018d02382b16020104181110010703030210000537010f8b020100000f830800056601f502084d17012506031008030a050ef31000053501d90215040714041e3f14040c0d0d00093501d30218200b250d040202030a2301010110041200074101d10100054101cd02190201161a0d0216063a110101010e1100055701cb0100050601ad0100052501a9022b0517010d010a1817011818021001010101010214050ea7020300000ea720000506019b01000506018d020100000e8b021111020b011818110402010c2d0b0201010112050200000e812100052101f9020c0c070107050c482e010c080202010110050df7020300000df1020100000deb02012400430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1427,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block38 (.nil))
      36 215 0x10ef0200050601e50100050601d90100054b01c1021802072603181816190a080403010e0510bf0203000010ab020202050201a7262114040101010c0510a90218170111060d1b0205013102070403060102120504000010450005740110850200050601fb0100050601f50100050601eb0100052301dd021b01180b081d11072f01020803030106010112050fdb1800053901d70100050601c90100050601c30100050601ad0100050601a7020100000f9f020204110a1b13660f020601301103040110050f9d020300000f9b02012400470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block37 (.cons rankEight1155Head1307component_02Block36 (.nil)))
      22 131 0x11f90200050601ef0100053f01df0206060201010101151a0f0a5f19110105012401080202161900053b01cd02010119090a04280202021a0117011108100511cb0203000011c31c00050601bd0201000011af02061701150a0a0716250204080c0502000011951b00050601ff0100050601fb0201000010f102010900290101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block40 (.cons rankEight1155Head1307component_02Block39 (.nil)))
      22 173 0x11f90200050601ef0100053701e10204070a0d01181106016a3b0c060a0e1100055601cd020401030101190f02195e19060e0b1819100511cb1600052101c30201000011bf02200d1001181503181602070109040103100511bd0203000011b10213011e1701061802090501011810070a0c04120502000011953c00050601ff0100050601fb0201000010f3020e0f031206170b0e14010201121707160201120510f102032000290101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1882 0x1b0318182803020201180412010c010108041200000001012a0f0e015d0c070d131c080d0e25000b01db01832ba7098609bcddf7e2d706f9aba4d0f303949fa7f69d01f2c5feadab7f8697c2b539dff3b5bb22d39286bd0bc6b0d7bf0a9ab9c28709aff9d1f303b3bdebad038ffdf0d10285a58d9b4a000a01db01cbb8a703000901db01d3f5e103000601db01e4ad75c28927968321b88f17c0b50e000701db01c7e902000601db018f21ad200d8306001a01db01d101010000060904020318180b1c0301051813051910000000150a0308020a4603040130060e010103102a000b05e901852ba9098609be9896a99106fab3ee9e950394ddb28ddb01f2eb9e889d7f99d8f28339e8e2cb8d22d8bb93bb0bc893dbe90a9c8292e109b1b1f59503b480dbcb0390bba7870285cd9dad0192aaa58944a4e6d127d1c2c157000901b001d4e4f703000501b00190facb75d48f279c8521b88f17c4830f000701b001c8af02000501b001419921ad200d8507001a01b001cf010100000eb302000d9d2bc1098609cfd384f6c907879ae1bdad039ac6aca7c301f6aa9acaf5018183e9adab3ad398cee52398a8afa30bddb88fe10aaee9db9909c2d59cad03baa39eb303969cb48f0289aedf8578cfb6eb59000501ad01f4b29303000901ad01a3a3cb03000601ad0185b377acd727e49d21b88f17efab0e000701ad01cef702000601ad019121ad200d9d06001a01ad01b201000605e101a12bc5098609d2c7c283bd0789abf4d7f1039bc2c0d6bf01f6f4da80d90181aaec8cc73ae4f6fa8923a2fac99f0be0fe98b50ab1fafccd09c5c5e2f103bba8feef039797a0fb0289feffa978f3f48744a4e6d125ffedcf57000901ad01a4efe703000601ad01b1ef77d0e327f0a121b88f17f6c70e000801ad018301000601ad01a521ad200da106001a01ad01ad01000605d801a32bc7098609d481e0c9f7078ab4bea593039c80caedfd01f799f9dbcb0181beadbc953aede68fdb23a8a3d69d0be2e19cdf0ab3c3cda709c6fe869303bbebef8d0397d4d7b1028aa78fbb798692d54f000501d90185cbad03000901d901a5d5f503000501d90193c88d77e2e927f6a321b88f17fa950f000701d901d0c902000601d901af21ad200da306001a01d901ab0101000008010501041d181303026c020a11071e0d06120000000301010101010b250513050e0202012a051a122e000a0987010dad2bd10986078fdfaea7bd039eb6fde3b301f8d498a28501829ff4aa9b3b9a91fbf523c2f197930bebd0b2b10abbaee0e909ce97b6bd03bebaa0a3039a87e7bf01f684d7d979e1abdb4a000501ae01a2a08303000901ae01a9d4bb03000501ae0194b7a378bd872894ad21b88f188c9b0f000701ae01d3a702000501ae0142e121ad1f0dad07001a01ae019f01000803f6010e9302000db92bdd0986079692e7f78903a1abbaf0a701fab3d6c3b1018394fcc7ef3bcfacfde123e2e7e5870bf6a2ccad0ac4e2c58509d6e98a8903c1cbc1d7039cf8ae8301f7e1e8b57acee3af44a4e6d126c4d2b712cfedb909e0d7e705aeb98f02d4c6bf0195bcd779a9ab28b8b921b88f18a1ef76000701a401d6cb02000601a4019d21ad1f0db906001a01a4019201000506ab010dbb2bdf098607979bb1c4ab03a1e9c587e501fad8f69ea30183a8bdf7bd3bd89c93b323e890f2850bf885d0d70ac6ab95df32000601a401c28eb1f504000601a401c0f3f0e904000901a401c6cd9903000901a401c0f8df0195d2f50189b9b95c91d128bebb18a5bd14000701a401d79102000601a401a721ad1e0dbb06001a01a4018f01010000000dc52be90986079cc6a1c6d503a49ff7fd9b01fc9394e4dd01848a84e5c33c84c7ffcd2482deb2fb0c80f4e6a90ace96a9a138000601a501c4dce38b04000601a501b29ad6c304000901a501d8ebe703000901a501c3c6a10196c28b018a9fc75c91d128dcc518b7c314000701a501d9ef02000501a50143d921ad1e0dc507001901a5010e85010104000701a501fd02000dcd2bf1098603a698a0db9301fda893d0a50184d88aa3fb3ca884d695249882e6f30c8880f7d10ad4b8ec892f0006019f01c6e8a483040007019f0183fcfb030009019f01e7b7bf030009019f01c5d18901979b83018af19f5c91d128f4cd18c5fb140007019f01dc87020006019f018121ad1d0dcd06001a019f01fc010009019f01f702000dd32bf7098601fe97f2e0fb018592ceb2e53cc2d2978b24a7fe8ded0c8daa84cf0ad992de97290006019f01c8b0f4dd040006019f01b3d2f9e5040009019f01f2b0a1030009019f01c799970197dddd018baec15c91d12986d318d0e5140007019f01ddd9020005019f01449f21ad1c0dd307001a019f01f601020000010700810df102000dd92bfd098601ff87d1f1d10185cd92c1cf3cdd9fd88124b7f9b4e70c92d391cd0addecd0a50880a883bf03c9f9c5b702d5b8819501b4a1f6cf5d8fa39d30e3b78318fda9830da6e0bb069acf9303c8e1a50198a0b7018bebe35c91d12998d918dbcf0d94e706d88303dfab01e9bb7aa537cb21ad1c0dd90b8f0a9b0983038101e701a5694d372321150f0b07050301130df0010201a2002b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block42 (.nil))
      29 2230 0x907031d4712150401040116020d0005120124081c1005020b0e24090101010d000d11e701ab2acf098613df95fa9bd108fcdbb7c6df06cab1fe899b02fef3e7ecf501e5df8b8e9378abdb93cd36d9d7fda320e981cb950af8ab998709d5bde38f08f0cdc29b039cbfa18502faef968901f7bfc78350000601ce01e384b525bff7af14d598bd0ae9c9e305adda9913000601ce01928571c295258dab21b88f16a1cd0e000701ce01afe102000601ce01d721ad210cab06001a01ce01cf01010000060102010101220d09107304191716041500080d87010fc902000caf2ad3098613e5c9b3eb9d08ffcff4d3d306ccc391a3df02ffeffc9bf101e6a9cac3f778d2ddf2e936ebb6a8c720f3d3e5910afbf1a1db09d8cf84c308f3be88df039dc581c102fbea82f501f88fe7a755000501b6014bfbcdb125cc8be314dbf2990aed8b8705afb8c514000501b60189bec171c2952599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601c801000501b601b302000cbd2ae1098613fbfdbdc1e70989e7cac0e906d3ff94c0cd0383a2c3c0a301e8aea8c09579dba7c08b37a9c0c0852198f3c0830b88a6c08109e3cbb9b908fdc7ffcd03a199939302ff97ffef01faa8d8a554000601b601d1cce325f6d39914f3ac9b0af9afc505b5c2df13000501b6018ada9371c29525c3bd21b88f16c28b0f000701b601b4d702000601b601b121ad210cbd06001a01b601b2010200000fad02000cc12ae509861482b0f791b3098cdc87cddd06d690a7db9103849ed7ef9f01e8f8e7f5f97a82aa9fa737bb9eeba921a3c5d9ff0b8becc8d509e6dcdaed0980b8c69103a29ef3cf038092ecdb01faf8f8c95a000501b3014cea95df2682e7cd14fa85f70afcf0e905b7a18b14000601b30186cf71c29525cfc121b88f16c9a70e000701b301b5e302000601b301c521ad210cc106001a01b301ac01000605cf01c72aeb0986148bfe8dc8e509918ae3a18b06d9aa84c2f70385d8f6b5d901e9e8c786cf7abceeae9137d5ecac9f21b3c180f90b9195d5d309ebb6ccfb0984e1aff703a3e7c4a90381cb8ffd01fbf1a8ff50000601b3018f83992695869b15848cc10b8292df05b9eecd13000601b301c9a971c29525e1c721b88f16d4910e000801b301b501000601b301e321ad210cc706001a01b301a301000601b301c92aed0986148f97eab0cb0992c581e7c506dab2ce909903869780cd9701ea8de6e1c17ad0afdddf37dedbc1f121b8ea8df70b92f8d9fd09ecff9dd5098699d39903a4aab4c7038288c6b301fc99b99150000601b3019ba7d7269b90b51587b9af0b83f3b105badde313000501b3018bdfc771c29525e7c921b88f16d7df0f000701b301b7fb02000501b3013eed21ad210cc907001a01b301a1010006049c01cd2af109861495cba480970995b9bef4b906dcc3e1aadd03879394fc9301ead8a697a57af7b2bcfb37f0b9ed9521c3bca7f30b96bee2d109f090bf8909898a99dd03a5b09583038383b39f01fce9d9b550000601b601b3f0d326a7a4e9158e938b0b87b4d505bcbc8f13000601b6018c8371dae725f3cd21b88f16defb0e000701b601b98702000601b6018121ad210ccd06001a01b6019b010100000f9302000cd32af70986149f98bab7c90999e89ac7e706dfddbe92c30388cdb3c2cd01ebc885a7fb7bb1f6cbe5388b87ae8b21d3b7ceed0b9be7efcf09f4eab197098db383c303a6f8e5dd0384bbd6c101fde289eb5a000601b301d8de8d26b9c3b707000a01b30189d102000601b301cedd7290f92685d321b88f16e9e50e000701b301bad902000601b3019f21ad210cd306001a01b3019201020000000cd52af9098614a2b2979faf099ba2b98ea106e0e687dfe503898bbdda8b01ebeda582ed7bc5b7fbb33893f6c3dd21d8e0dbeb0b9dcaf3f909f6b381f1098eeba6e503a7bbd5fb0384f98cf701fe8a99fd57000501b3014de582cb26bfcdd108000901b301bff8e703000501b3018ce4fb72a2ff268bd521b88f16edb30f000701b301bb9f02000601b301a921ad210cd506001a01b3018f01000506ab010cdb2aff098614abffadd6e1099fd194e1cf06e3ffe4c7cb038ac5dca0c501ecdd8493c37bfffc8a9d38aec484d321e8dc82e50ba2f480f709fb8cf3ff09939490cb03a984a6d50386b1b09901ff82cab351000501e5014e89f08526d1ec9f08000901e501c2c6a903000501e5018da7d572d991269ddb21b88f16f89d0f000701e501bcf102000601e501c721ad210cdb06001901e5010f8701010000010401020201012e05155d1d0112060e0a0c0508140000007305290718150102082201050c0a0201102f000b039301e52b89098614bbfffddddf09a6f4adc1f106e9aad4c9f5038cfc8f95fb01ee97a2d9fd7ce1c2f8a338daeff0ed2283a9c3db0babe396c90a82f887c1099aadc0f503abd2d7eb0388e4c0a70280cb9b8d50000901b60126f09fa104000901b601c6f29703000501b6018e96eb73b3af26bbe521b88f178aa30f000701b601bfcf02000501b6013ff921ad210ce507001a01b601f9010100000edf02000cf92b9d098614dc819debdb09b5badf82b506f480b4cec90391e8f580e701f18bdfe6f17ea4d0d4af39b3c7c9a122b8c4c5c70bbdc1c1ed0a92ceaec509a8e0a1c903b0efba97038dcae0c30283dcbcc15a000a01dd01ad85a503000901dd01cfc9f303000501dd018ff59774e7eb26f7f921b88f17aeaf0f000701dd01c58b02000601dd01dd21ad210cf906001a01dd01de0102000015030101182109060a0b1b1815040e00000002012f011366051201110c1219010e26000a01ba010cff2ba3098614e5ceb4a38d09b9e9bad5e306f79a91b6af0393a393c7a101f1fbbef7c77edf94e39939ce958a9722c8bfecc10bc2eaceeb0a97a8a0d309ad898baf03b2b88af1038f8383e50284d4ecf70192aaa58944a4e6d127bfa3f312cfedb909e0d7e705d297b502d4c6bf0190b7f1759dfd2789ff21b88f17b9990d94e706d88303c6dd01e9bb7aa540fb21ad210cff0b8f0a9b0983038101e701a5694d372321150f0b07050301130ed7010101b000310101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block43 (.nil))
      30 2617 0xbc929ed09861eeec585bbfd12c2a9b6bdcb08b5b5decac506968de7bf9902e791f4ee9701d7bdf9a8c170efd7f6df33a790d8f11ee4a3cef70aa1b6c4fd0988d6f0d508aa8882990382f2a5c702e3adabb301e891b09158000601bd018988d7239683b513b182af0a93cab1058392e302e2b7990180d0c771c29522e6c921b88f14f0df27000701bd0194fb02000601bd01ed1ed1220bc906001a01bd018501010300070af3010bcb29ef09861ef3eff5bea712c5c393a5b108b6effd90ff069796b18cbb02e7cfff85d501d7e39983b3718399a6ad33afffeec31ee9ccdbf50aa399c9a7098a9fc1af08abc0a5bb0383b595e502e3eae1e901e8b9c0a357000601bc0195ad95239c8dcf13b4af9d0a95ab83058481f902e2f4bb0180e6e571c29522eccb21b88f14f4ad27000701bc0195c102000501bc0139f71ed1220bcb07001901bc01118102000507d001f902000bcf29f309861efec5d5c2fb12cbf6ccf4fd08b9e4ba9df30699a7c4a6ff02e8cc93b4d101d8add8b99771aa9c85c933c1de99e71ef49ef5f10aa6dfd1fb098db0e2e308aeb0ebff0384baf6a102e4e5ced501e989e0c75a000601bc01adf69123a8a28313bb88f90a98eca70585e0a502e3eeff018193a171c29522f8cf21b88f14fbc927000701bc0196cd02000601bc018b1ed1220bcf06001a01bc01f801000501bc01f502000bd129f509861f83f0c5c5a512cf90a9dce308bb9ed8e4ad069ab08df4a102e98a9dcc8f01d8d2f8948971bdddb59733cacdafb91ef9c882ef0aa8c2d6a5098ef9b3bd08afe98fa10384fde6bf02e5a3858b01e9b1f0d95a000601bc01ba9acf23aeac9d13beb5e70a9accf90586cfbb02e4aca10181a9bf71c29522fed121b88f14ff9727000701bc01979302000601bc01951ed1220bd106001a01bc01f40102000010ed02000bd529f909861f8ec6a5c9f912d5c3e3acaf08be9395f1a1069cc1a18ee502ea86b1fb8b01d99db7c9ed71e4e094b333dcabdadd1f849a9ceb0aac88def909928ad4f108b2d9d5e5038683c6fb02e69df1f701ea8290fd60000601e301d2e3cb23bac0d113c58fc30a9e8e9d0588ade702e5a6e50181d5fb71c295238ad521b88f1586b327000701e301989f02000601e301a91ed1220bd506001a01e301ec01020000072f040c181212180d0605010c00000005030d0d131c011602180e09140104011026000a0f80010bdb29ff09861f9ec6f5d0f712df90f9e3e108c2c1f1c4cf069fdafdf6cb02ebc0d0c1c501da8d96dac3729fa4a39d33f6f99bd31f9495c3e50ab1b1ebf70996e4c6ff08b782bfcb0387cc97d502e7d6959901eafac1b357000501b90147f7d18523ccdf9f13cf968d0aa3b093058afba902e6decb018298d571c295239cdb21b88f15919d28000701b90199f101e9bb70a93ac71ed1220bdb0e001a01b901df01000504de010be72a8b09861fbec895def312f2aba6d2c508cb9fa8ebab06a68eb7c69702eeb58dceb901dbecd4fbef7394acc0f134ac949dbf1fb48c91d90abc8485f309a098ab9b08bfd49397038addb98902eac6dbdd01eceba29f57000501bc0148c1abf923f19cbb13e3a3a10aadf3ff059096ad02e9ce9701839e8971c29523c0e721b88f15a6f128000701bc019d9502000601bc01831ed1220be706001a01bc01c70101000010b102000bf32a9709861fdec9b5ecef1385c5d3c1a908d3fce0928706acc1f195e302f1a9cadbad01ddcc939d9b7489b4dec534e1af9fab1fd482dfcd0ac6d69fef09a9cc8fb708c8a5e6e3038deedabd02edb7a2a101eedc838b60000601e9018b86ed2495d9d713f7b0b50ab8b7eb0595b1b113000601e901a3bd71c29523e4f321b88f15bcc50e000701e901a0b902000601e901bf1ed1220bf306001a01e901b00102000017040201480c080f2012020403030e000000100202010f0912230f0301300c070501102800070aa601010700810000000bfb2a9f09861ff3f4f5f6971392acc6e0c108d9e5daabef06b0e497caeb02f3a1f3b9a501dee19288e374d7ba9cfd3584ebf5f31fe9a793c50acde2b19709afeed29f08ce86f3eb038ffa9bb502efacfbf901effcc3d35e000501b90149bc98e524ae82bf1484e3ed0abfbab30598ee8914000501b90184fcb571c29523fcfb21b88f15cafd0f000701b901a2d102000501b9013be71ed1220bfb07001a01b901a101000601b901872aab09862093f696849313a5c6f3cfa508e2c391d2cb06b797d19ab702f696b0c69901e0c0d0aa8f75ccc2bad135ba86f7df20899de1b90ad8b4cb9309b9a2b6bb08d6d8c7b703938bbce902f29dc2bd01f1eda4bf56000601b90185f3d924d2bfdb1498f1810ac9fe9f059e898d13000601b90181e971c29524a18721b88f15e0d10e000701b901a5f502000601b901a31ed1220c8706001a01b9018b01010000000c8d2ab1098620a3f6e68b9113af948a86d708e6f1eda5f906bab1ae829d02f7d0cf8cd301e1b0afbae5768786c9bb35d4d4b8d520999988b30addddd89109bdfca8c908db81b19d0394d48dc302f3d5e5df01f2e5d4f55d000601bc01aae19324e4dea914a2f7cb0acfa09505a0d6cf13000601bc01c4c371c29524b38d21b88f15ebbb0e000701bc01a7c702000601bc01c11ed1220c8d06001901bc011081010100000ffb02000c912ab5098620aeccc68fe513b5c7c3d6a308e9e6aab2ed06bcc2c19ce102f8cce3bbcf01e1faeef0c976ae89a8d735e6b2e3f920a3eba2af0ae1a3e0e509c18dc9fd08ddf1f7e10395d9edff02f4d0d2cb01f3b5f59961000601bc01c3aa8f24f0f2dd14a9d1a70ad2e1b905a2b4fb13000501bc0186f0ff71c29524bf9121b88f15f2d70f000701bc01a8d302000601bc01d521ad220c9106001a01bc01fa01000501bc01f102000c972abb098620becd9696e313bf94da8dd508ee9586869b06bfdc9e84c702fa8782828901e2eace819f76e8cdb7c1368180a4ef20b3e6c9a90ae6ccede309c5e7bc8b08e29ae1c70397a2bed902f688f5ed01f4aea5cf5a000501bc014ae897c9258391ab14b3d7f10ad883af05a582bd14000501bc0187b3d971c29524d19721b88f15fdc10f000701bc01aaa502000501bc013cf321ad220c9707001a01bc01f001000501bc01e302000c9f2ac3098620d3f8d6a08b13cbfbcdaced08f3fe80a08306c3fec4b9cf02fbffaae08101e3ffccece777b6d2f5f936a4bcfbb720c98afda10aedd8ff8b09cc89fef308e7fbeecf0399adffd102f7fecfc501f5cee6975a000601bc0199a9c1259bba9314c18ba90adf85f705a8bf9513000601bc018cd171c29524e99f21b88f168bf90e000701bc01acbd02000601bc019b21ad220c9f06001a01bc01e2010200000fdd02000ca32ac7098620deceb6a4df13d2af86fcb908f6f2bdacf706c68fd7d49302fcfbbf8efd01e4ca8ca2cb77ddd5d59536b69ba6db20d3dd979d0af19f87df09cf9ba0a708eaecb593039ab3e08d02f8f9bcb101f69f86bb0192aaa5894bb1f2bd25a7cec714c7e5850ae2c79b05aa9dc102d4c6bf0188b98d71c29524f5a321b88f1693950d94e706d88303adc901e9bb7aa53daf21ad220ca30b8f0a9b0983038101e701a5694d372321150f0b07050301130fdc010201bf00390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0xf9d02000506019501000506010501a0010f890200051e01fb02060f071413020101012e010607070402101300052001e10100055001d9020b08370a05120204020202010119150119021400061a01d302080b0402171208111f182401060201010101121500051601d10201010104081656210301040403010e1100052601b30100050601af0100050601ad0100051a01a10210010d0a1c18291f0c0108040c050200000e93150005060191020100000e870700052101ff02140c0c2701100c010101011811130c0110050dfd020300000df7020100000df102012400430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block45 (.nil))
      36 189 0x10f70200050601ef0100051c01e3021d1e1603071111072d0308050a020e1100052401c90100050601b30100051e01a3023009012d01010118120301010e0406021005020000108d0201000010831f00050601fd0100050601f30100050601e50100050601df0100053b01d1020e0903180e101209081d021701021302010112050200000fcb02080a050c0e180410100702031811071910050fc9020300000fb53600050601af0100050601a5020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block44 (.nil))
      21 1664 0x1a050104141b010b0d13020101091c0705191200080cc501128702000b9329b709861ddebfb4fd8f11ebf2eccb890cdfadbba3ab088e91a5dca705f9a6a4998302da85e1f48d01cfd0a192bb6ce0f2f1a531b7d790cb1dd4cdf0ad09f1c4d08f08deadedd7088398ca8302f4e4cf9d02d6b2ee8101dfd5fcab0192def8a54ac7a9b921f1eff714aadce10ad3aabf069ced8702f3e8d77bf89d71eb8164ccb921c49321b88f148fa50992cb0193000501bb019901000601bb01df1ed1240b9306001a01bb018601000607db019529b909861de3eaa4ffb911ef8cc9b2ef088fcbc4a2e105faaeede6a502dac3ec8bcb01cff5c0edad6cf4b4a0f331c0c6a69d1dd9f6fdab09f3a7d4b908dff6beb10884d0eda502f5a7bfbb02d6f0a4b701dffe8cbd0192f9a1f34ad4d9bf21f7fa9114aeafd70ad59f89069dfc8102f4abb17c8ebb71ffb764debf21ca9521b88f1492f309949d06929f0386df018e000601c201e91ed1230b9506001901c2011281010100000107008111f702000b9929bd09861deec085848d11f5c08382bb0892c081afd505fcc08180e902dbc080bac701d0c080a3916d9bb7808f31d2a4d1c11de4c997a709f6eddd8d08e387dfe50887c1b3e902f6ad9ff702d7eb91a301e0ceace10193adf58f4aefb9cb22848ec514b5d5c30ad9889d06a099f502f5b0e57cbaf772a8a36582cb21d69921b88f149a8f0997c106929f0387eb019d000501d10137fd1ed1230b9907001a01d101f6010200001c14020a17300113300201030c12000b07f0019f29c309861dfec0d58b8b11ff8d99b9ed0896eedd838305ffd9dde8cf02dcfa9f818101d1afdfb3e76dd5fb8ef931ecf292b71df4c4bea109fc96ea8b08e7e1d1f3088bea9dcf02f7f5f0d102d9a3b4c501e1c6dd970193fcf1f94b97c9dd2296ad9314c0cea50adee5fb06a3c6e302f6f8f37cfdd172e5c565b8dd21e89f21b88f14a4f9099cb706929f0389bd018e000601bb019b1ed1230b9f06001a01bb01e701000604c801a729cb09861e93ec9594b3128bf48cd985089cd7d79ceb0683fc849dd702def2c7def901d2c4de9faf6ea480cdb13290aee8ff1e89e8f2990a83a2fbb308ee8494db0891cbaad702fa81b1c902db998e9d01e2e79ddf0194e698b14bcd89f522aed5fb14cf99fd0ae6b8a306a882cb02f983db7dd6c973b79d6680f52280a721b88f14b3b109a2ff06929f038bd5018e000601d201c31ed1230ba706001a01d201d30101000013050e1b05151c0d240810010c12000704e40111cb02000bab29cf09861e9ec1f599871292a7c6a8d1089fcc94a9df06868d97b89b02dfeedc8df501d38f9dd5936ecb83accd32a28d94a31e94bb8c950a86e9848708f195b68f0894bbf19b02fb87928502dc93fb8901e3b7be8301959aebcd4be7ea8122baeaaf14d6bfe90aeaa1b706aaa0bf02fa898f7e838573e08966a581228cab21b88f14bacd09a6a306929f038ce10193000601bb01d71ed1230bab06001a01bb01ca01020000000bad29d109861ea3ece59bb11295c1a390b708a186b2f099068795e185bd02e0ace6a5b301d3b4bdb0856edec4dc9b32aafca9f51e99e499930a88cc88b108f2de86e90895f494bd02fbca82a302dcd1b1bf01e3dfce950195b5959b4bf59a8722c0f4c914da92df0aec968106abafb902facbe97e99a373f4bf66b7872292ad21b88f14be9b09a7f506929f038da70195000601bb01e11ed1230bad06001a01bb01c501000503a4010bb329d709861eb3edb5a2af129f8eb9c7e908a5b58ec3c7068aafbdeda302e1e784ebed01d4a49cc0db6f9988eb8532c5c9eaeb1ea9dfc08d0a8df595af08f7b7f8f7089a9cfea302fd92d2fd02de89d4e101e4d7fecb01968492854c9daa9922d3939714e58bc10af1f3df06aedca702fc93f77edbfd74b1e166ed9922a4b321b88f14c98509aceb06929f038ef9018f000501e90138ff1ed1230bb307001a01e901b7010100001a06030f0a14020119160101121e0d010a01120000000f1001012e05180f09180e09010f04030102122e000a01be010bbf29e309861ed3eed5b0ab12b2a8e6b6cd08ae92c5eaa30690e2f7bcef02e4dbc1f8e101d683dae287708e9188d932fae4ecd71ec9d68e810a98c7afab0980ebdd9308a2eed1ef0380a3f4b102e0fa9ba501e6c8dfb768e6f19946cbd2a122f7d0b313a0a2890a8ae79704fee6f502d4c6bf7fe1b167d9bd22c8bf21b88f14ded909b6d706929f03929d01d6b770a939bb1ed1220bbf0b8f0a9b0983038101e701a5694d372321150f0b0705030113119b010101b400210101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1423,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 265 0xf9d02000506019501000506010501b3010f890200051e01fb02050202011a14041760081104270e0f01101300051a01e10100054601d9021b01220b011a1835060b01020c0f00051601d502022d04220b01012c07070c0102011000061601d1020b0b190c301814030108010806020e1100052c01b50100050601af0100050601ad0100053d01a1021131060a0e0409040202031814030109050b12050200000e95021d0101011830060a0104181b0d030106010112050e93020300000e91020100000e87020100000dff0215073018070604010101012b080f060410050dfd5900051901f9021117012310130201012a140407010e050df7020300000df102011c00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1423,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block48 (.nil))
      36 211 0x10f70200050601ef0100052001e302040708100d0a19130201010118170a0d02130006730110cb0200050601b30100052f01a5021e0101153d070402172f02020c0510a30207040b102f0113021b11060109030c011005040000108f0201000010833000050601fd0100050601f30100050601e50100050601df0100053d01d1020102180f07021811041b041409070601010112050200000fcb02132117010a0e0d040601131604030214020112050fc9020300000fb53800050601af0100050601a7020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block47 (.cons rankEight1155Head1307component_02Block46 (.nil)))
      24 159 0x1289020301031104041a11180402161b0b09020102120512870203000012831f00050601f90100052301eb0224181701180b04060101012f010c02050204120511e91800051f01d70100051f01cd02010d1116020810110403140418190e0511cb0203000011c71a00050601b90100051c019f021205020e081a151a17021e070b010e0502000011870201000011830201000010fb020125002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block50 (.cons rankEight1155Head1307component_02Block49 (.nil)))
      24 171 0x12890212040901181701180d13101802140201100512870203000012851d00050601f90100051f01eb02060f11101910070118180a0b02020e0511e91400051f01d70100051f01cd0272030316130418034602020c02090e0511cb0203000011c91a00050601bb0100051f019f020204010301010101b905180f060e0d020110050200001189020100001185021701180c1906020318310a0511830203000010fb020137002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1916 0xee902000d852b9b098614d4f7d8c5d109b29f90fcdf06f1d2c8979b0390dfdafef501f0b9b6cc937df9c195cd399ffadba322ace39d950bb9cbdf870a8f92f98f09b1b1f59503afdbd3850390bba787028383e58355000907c601279fcdaf04000901b301cdd49903000501b3018fc48575d48f279c85218e8117c4830f000701b301c8af02000501b30141992183210d8507001a01b301e801020000010700810ecb02000d9d2bb3098609c3c48198a706fea9abc5830396c1ab888d01f3f4809ebb7fe1aae5a53a89aadccb22ec8084ad0bced5ac8f0aa1e2e9d709c2d59cad03b5f6a39d03969cb48f0286e0c8ab77b7c3e55c000501e201c4d3bd03000901e201a3a3cb03000601e201cc9d77acd727e49d218e8117efab0e000701e201cef702000601e201912183200d9d06001a01e201ca0102000006030103012f02018702070a0e051304130101120000007302021908102d02011817010c0602012c000505fc010b038901a12bb7098609c6b4e99cf30780b7e6e1ff0397bca389d101f4bde1ec97018087fcb2c93a9af2dce722f6c4eaf10bd296f8fb0aa4f091e309c5c5e2f103b6fadba1039797a0fb0287b083c777dbd3894f000501b001d080c103000901b001a4efe703000501b00191f8a177d0e327f0a1218e8117f6c70f000801b0018301000601b001a52183200da106001a01b001c501000508fd01c302000da32bb9098609c7ed9d9f990781bf84b0bd0397f9df8ab301f4e2d2d38501809ba5999b3aa3d6dcf522fbe79e930bd3f7dfb10aa6b6e5e909c6fe869303b7bcf7a30397d4d7b10287d7e19577eddadb53000501d901d5d78303000901d901a5d5f503000601d9018ea377e2e927f6a3218e8117fa950e000701d901d0c902000601d901af2183200da306001a01d901c2010200000451090e240b0107060703010112000505ff01300a0c0218280303021701170a07080f000d038701ad2bc3098609cf87a1aad70786e398b8f3039aad8b8e9d01f69b86d5ab0180fbf19ab53acfcaddbb2396939ebd0bdcdbdfbf0aae988a8709ce97b6bd03ba8883ad039a87e7bf01f684d7d978c880f543cee79f25f287cd57000901a801a9d4bb03000501a80192fcad78bd872894ad218e81188c9b0f000701a801d3a702000501a80142e12183200dad07001a01a801b7010006038201b92bcf0986078d8eca8fe7039d9df392e901f7f8abbebf0181efe682a13b84a2de8f23b5e1d2890be7a0c6830ab7c082ab09d6e98a8903bd95abb9039cf8ae83028b8ce6ef45000a01da01948ed903000901da01aeb98f03000601da0180b979a9ab28b8b9218e8118a1ef0e000701da01d6cb02000601da019d21831f0db906001a01da01a90101000010031503161a1401020f0a1305060c03010101011400000002011820101201030218060607031a01102e000b02f601bb2bd10986078e95e7dea5039ddbaf93cb01f89d9ca5ad0182838ee8f33b8d86de9d23bb8485ab0be981acb90ab986d6b109d8a1adab03bdd7c7bb039db5e4b9028bb4c4bd0190f281e743cee79f2699e59b12b8b3b709d4b3a905af9f9d02d199d1019496bb79bbb128bebb218e8118a5bd72000701a401d79102000601a401a721831f0dbb06001a01a401a701010000000dc52bdb09860793b9fbe6db03a08edb97b501f9d5d0a7d30182e3daea8d3bb8fadee323d5b085d50bf1e5acc70ac0e7facf38000601ce01c0a2d3c504000601ce01b29ad6c304000901ce01b9dfa903000901ce01bf8dcf019584c5018a9fc75c91d128dcc518b7c314000701ce01d9ef02000501ce0143d921831e0dc507001a01ce019b01010000151a07300510190217010b0a03120005120112010e03012412150201300c0c010e0f000a0588010dcd2be309860797d6f2a0d303a284cb9abd01fae993c38b0183b0fe84d53bdc8adf9b23eab9d2dd0bf8e8c69f0ac782cae732000601a101c2abc3cd04000701a10183fcfb03000901a101c898d103000901a101c195e70195dccd018af19f5c91d128f4cd18c5fb14000701a101c0ed02000901a1011e0dcd03001a01a10193010100000e8d02000dd32be9098603a3bcff9ce301fbd7e5f7d50183eaf8b8cb3bf6b6dfc523faa0ecc30bfe8af9c10acbd6c6f935000601a101c3f297d304000601a101b3d2f9e504000901a101d383cf03000901a101c2dbf901969ed3018baec15c91d12986d318d0e514000701a101c2b302000b01a101d301001a01a1018c01000501a1018702000dd92bef098603a4f5b39f8901fcc6b8ac9f0184a4f2ecc13c90e2dfef248a8886a90c83adace30ad0aac38b2f0006019b01c5b8ebd9040007019b01a1f6cf030009019b01ddeecd030009019b01c4a28b0196e0d9018bebe35c91d12998d918dbcf140007019b01c3f9020009019b011d0dd903001a019b0186010200000e8102000ddf2bf5098601fdb58ae0e90184deeda0b73cab8ee0992499efa08f0c88cfe0850ad4febf9d07f69e8cd103c6ffbfdf02d28a849b01b4f0f3b95c9a819330a680cd18e8d9cb0d9680950692e6bd03c5e89d0197a2df018ca9855c91d129aadf18e6b90d94e706cfcd03c5bf01e795798b378521831c0ddf0b810a9b0983038101e701a5694d372321150f0b07050301130e800102019e002b0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block52 (.nil))
      26 2175 0xfe502000caf2ac5098620d58a8a89f513ccd2ecb99308f4a5d499fd06c49bcee8b102fc8cc6ddff01e487c4859977bae6d88736a6aed6c920ca9c80df0aee89aaf509ccb4db8d08f3be88df0399bc9eaf02fbea82f501f5d7abe95b00050c90014bfbcdb1259cdfed08000901cb01a8d6eb03000501cb018891af70b39b2599af218e8116a8e90f000701cb01b0ed02000501cb013deb2183220caf07001a01cb01e4010200000b0402052c186c0b1911130704020e14000704ca010fcf02000cbd2ad3098613e2eadaa9a908feb0c0aa8706cbce9e8de302ffbaeae3ad01e689d9d59b78c284a6c536e3ead7ab20ef8ce7cd0afaaef7ef09d7a3a7b708fdc7ffcd039d8be2bd02ff97ffef01f7edbb8b70d4d58559000501b901c6f1d703000901b901aed9b103000601b901abbd70cab725c3bd218e8116c28b0e000701b901b4d702000601b901b12183210cbd06001a01b901ce01020300060bf8010fc902000cc12ad7098613e9968c809d0981a1a8aed306cddcd9aadf0380b5e2e4f101e6d3bba2f778e8d5f3e936f5b2d7c720f9d1ce910afdf0c4db09dab0cfc30980b8c691039e909ac1038092ecdb01f8bcf6a770f8e4a959000501b201d2f6e303000901b201b0b5c503000501b20189d7c170eec325cfc1218e8116c9a70f000701b201b5e302000601b201c52183210cc106001a01b201c801000607d901c72add098613f2d796c2cb0985cac4b5c506d0f2b296990381ee96e79701e7c28dd7c179a2d0a7df378fded7f12189b8e7f70b8392f7fd09df84cbd50984e1aff7039fd6eec70381cb8ffd01f9b48f9171aefb9f54000501de01e4feb503000901de01b2ffe303000601de0199c771a4d525e1c7218e8116d4910e000801de01b501000601de01e32183210cc706001a01de01bf010100000c11192019030304041913120a020e0000001e020301151b0e140901250f021302021028000b01e201c92adf098613f5ecefae85098782f8b7eb06d1f9cfe4d70382abd2e7f901e7e6febeaf79b5f98eb13798c2d7ff218edb9b990b84f3deb309e0cb9fdb098699d39903a0998ac9038288c6b301f9dbecdf71c182f154000501e201eb80fb03000901e201b3eded03000601e201afc971b6db25e7c9218e8116d7df0e000701e201b7fb02000501e2013eed2183210cc907001a01e201bb01010000060103010116023f1b064203010101182a1b10010a01160000001e0f051201150374030132170c2c000a0ba6010ccd2ae3098613fc98a184f90989f3e0bcb706d4888b81d30383a6cae9bd01e8b0e08c8b79dccadbd537aa8ad89b2199a081dd0b88b5ab9f09e3d8c7e709898a99dd03a19dc2cd038383b39f01faaba7fb71e5929543cee79f25f786875d000901b201b5ca8103000501b2018adbcd71dae725f3cd218e8116defb0f000701b201b98702000601b201812183210ccd06001a01b201b5010006049a01d32ae909861485d9abc7a7098e9cfcc3a906d79de3ed8d0384defeebe301e99fb2c0d57a96c58fcb37c4b6d8c521a9879bc30b8dd7dec109e8acc3f9098db383c303a2e496d30384bbd6c101fba2c0e5729ba98b54000501b501898dd903000901b501b8949f03000601b5019dd37290f92685d3218e8116e9e50e000701b501bad902000601b5019f2183210cd306001a01b501ad010100000fab02000cd52aeb09861488ef84b2e1098fd5b0c5cf06d8a581bbcb03859cbaecc501e9c4a3a7c37aa9edf69d37cd9ad8d321aea9cee50b8fb8c4f709e9f397ff098eeba6e503a3a6b2d50384f98cf701fbca9eb372adb0dd5e000501b3018f909f03000901b301b982a903000601b301b3d572a2ff268bd5218e8116edb30e000701b301bb9f02000601b301a92183210cd506001a01b301aa0100050786010cdb2af109861492b08ef58f0993feccccc106dbbadaa7850386d4eeeeeb01eab2f5dc8d7ae3e8aa9337e7c6d8fd21be90e8cb0b94daf89909eec7949109939490cb03a4ed86db0386b1b09901fcc1b79d51000a01b301a197f103000901b301bbccc703000501b3018bf5db72d991269ddb218e8116f89d0f000701b301bcf102000601b301c72183210cdb06001a01b301a101000602ea01e52afb098614a29ccb8eb1099b98d0d7ff06e0deeeafbb0389889af2d501ebeba9deb37bc4b4abad3893bad9c321d8bce8f50b9dbef8a709f6a8b8af099aadc0f503a7b892e50388e4c0a701fe888ba350000a01b701bfa4cf03000901b701bff2f903000501b7018ce3e573b3af26bbe5218e81178aa30f000701b701bfcf02000501b7013ff92183210ce507001901b7010f930101000001070081000cf92b8f098614c1f5c3c0f509a9ccd8eefb06eba796c0a7038deef2faa901eedc91e2ff7d85ccade138eba2dacf228d94e9c90baf86f8c30a85eb80eb09a8e0a1c903acceaaf9038dcae0c3028195b3af5c000901b30126fbbe8b04000901b301c8bfdd03000501b3018ebff974e7eb26f7f9218e8117aeaf0f000701b301c58b02000601b301dd2183210cf906001a01b301f701010000000cff2b95098614cbb6ce83a309adf5f4f5ed06eebcefabe1038fa7a6fccf01efcae497c97dbfc6e1d73985cedaf9229cfc83af0bb4a9abe50a8abefcfd09ad898baf03ae94feff038f8383e502828ccc9957000a01b6018dc5dd03000901b601cb89fb03000601b60181ff759dfd2789ff218e8117b9990e000701b601c6dd02000501b60140fb2183210cff07001a01b601ef010100000eeb02000d832b99098614d1e1ffda9709b0e6dcfab906f0cbaac8dd0390a29efe9301f094c5e5a57de698aefb399796db9522a7c0e9f30bb7eaf8d10a8dcca58909aff9d1f303af99b783038ffdf0d10282dc87b50190f281e743cee79f2799cae912b8b3b709d4b3a905cce68f02d199d1018fae8375c289279683218e8117c0b50d94e706cfcd03c7e901e795798b418f2183210d830b810a9b0983038101e701a5694d372321150f0b07050301130eea010201b900310101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block53 (.nil))
      30 2296 0xbd129e709861edce6dafe8b12b7d79cfeed08b0cac7ae830692c7deffcf02e5c3c2ba8101d6c28ea2e770aee8fff93389d2d1b71ed2cb97a10a9bc3dd8b0983bbecf308afe98fa1038193f9d102e5a3858b01e78bfc9758000601b901ba9acf2381e89313beb5e70a9accf90580a19513000601b90186d170b39b22fed1218e8114ff970e000701b901979302000601b901951ed1220bd106001a01b901950100050c9d010bd529eb09861ee7af838ef712be82ced5e108b3bbafb2cf0694d69a9ccb02e6bebabbc501d78beff0c370d5bacd9d339b9ad1d31edd8ffde50a9f85a9f70986c994ff08b2d9d5e5038298b1d502e69df1f701e7dbb7b357000601bc01d2e3cb238ded9f13c58fc30a9e8e9d0581fda913000601bc01b2d570b39b238ad5218e811586b30e000701bc01989f02000601bc01a91ed1220bd506001a01bc01050c9d01118102000bdb29f109861ef79bbfa89912c7c3d9988f08b7e4cbb9c10697ebf3888502e7f6eebdeb01d7fac2a58d718fb5819333b5c6d1fd1eecf797cb0aa4a7dd99098b9d919108b782bfcb0383df85db02e7d6959901e8d2d09d5b000501bd0147f7d185239ff4f113cf968d0aa3b0930584c7c714000501bd0180f4db70b39b239cdb218e8115919d0f000701bd0199f102000501bd013ac71ed1220bdb07001901bd011180010204000801bd01e729fd09861f96f4b7dadd12dac5ee9ceb08c0b783c7a5069e97a4def902eae7d6c2b701d9d7e78ea17283a9e8ff33ea9ed2d11f8cc5cb970aaeecc3dd0994c589b508bfd493970386ecade702eac6dbdd01eac181f156000501bd0148c1abf923c4849513e3a3a10aadf3ff0589dc8314000501bd0181f8e770b39b23c0e7218e8115a6f10f000701bd019d9502000601bd01831ed1220be706001a01bd01e701000501bd01070081000bf32a8909861fb6cdb08da112edc883a1c708c989bbd58906a4c2d6b5ed02edd8bec78301dbb58bf7b572f79ed0eb349ef6d3a51fac93fee30ab9b1aaa1099ded81d908c8a5e6e30389f9d5f302edb7a2a101ecafb3c55b000601d6018b86ed23e893b913f7b0b50ab8b7eb058ef0bf13000501d60182fcf370b39b23e4f3218e8115bcc50f000701d601a0b902000601d601bf2183220bf306001a01d601cf01010000011915011415040202011813050e010405011218000701e40110c102000bfb2a9109861fcbde80aef912fa9ee6cfaf08ceeb8bdea106a8dfccefe502efceaeca8b01dcc8cf92ed73c4c1ebb334c286d3dd1fc19dcbeb0ac0b4c3f909a487d1f108ce86f3eb038c82c5fb02efacfbf901edcea9fd5b000501e30149bc98e524809dd11484e3ed0abfbab30592a8e714000501e30183d4fb70b39b23fcfb218e8115cafd0f000701e301a2d102000501e3013be72183220bfb07001a01e301c001020000030c01181612061a1305250c0c0000000403030101060a08182b031a170d0b021026000b098601872a9d09861febb6f8e1bd138da0fbd48b08d7bdc3ec8506af8afec6d902f2bf96ced701dea5f3fc8174b8b6d39f34f6ded4b11fe0ebffb70acaf9aabd09adafca9508d6d8c7b7038f8fee8702f29dc2bd01efbcdbd156000601bc0185f3d924a4acf51498f1810ac9fe9f0597bda313000501bc0184d98770b39b24a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001a01bc01a901010000109f02000c8d2aa309861ffba3b4fadf1396e28696b908dbe6dff2f706b2a0d7b29302f3f7cad0fd01df94c6b0cb74f2b1879535918ad4db1ff0d3999d0ad09bdddf09b283c6a708db81b19d0390d6c28d02f3d5e5df01f0b3f4bb60000601b901aae19324b6b4c714a2f7cb0acfa095059a87c113000601b9019b8d70b39b24b38d218e8115ebbb0e000701b901a7c702000601b901c12183220c8d06001a01b9019e01020000000c912aa709862085ebdd8bcb139d8db7edad08ded7c7f7c306b4af92cf8f02f4f2c2d2c101dfdea7fea7759982d4b935a2d2d4f71ffb97ffe10ad3ddaacb09b590eeb308ddf1f7e10391dafa9102f4d0d2cb01f183afd75d000601b901c3aa8f24c2b9d314a9d1a70ad2e1b9059be3d513000501b90185c79170b39b24bf91218e8115f2d70f000701b901a8d302000601b901d52183220c9106001a01b9019701000601b901972aad09862095d899a4ed13a6cec2afdb08e380e3feb506b7c4ebbac902f6aaf6d4e701e0ccfab2f175d2fd88af35bcfed5a1208aff99c70ad8ffdded09b9e4eac508e29ae1c70393a1ce9702f688f5ed01f1fac8c156000501b9014ae897c924d4c1a514b3d7f10ad883af059eadf314000601b901899770b39b24d197218e8115fdc10e000701b901aaa502000501b9013cf32183220c9707001901b901108d02000504d8010c9f2ab5098620aae8e9c6c513b3a5a5ddc308e8e2b487cd06bbe1e1f4c102f8a0e6d7ef01e1e0bdcea976a0a0a2f735e08ed5d920a088e6cf0ae082f7c509bfffbadd08e7fbeecf0395aabe9f02f7fecfc501f399bef957000601bc0199a9c124eccbbd14c18ba90adf85f705a1e69b13000501bc0186e19f70b39b24e99f218e81168bf90f000701bc01acbd02000601bc019b2183220c9f06001a01bc01ff010100000ff902000ca32ab9098620b5b191d7b113b9d0d7b4b708ebd39c8c9906bdf09d91bd02f99bded9b301e2aa9f9c8576c6f1f09b35f1d6d5f520aacdcd930ae3c4c4b109c38ce2e908eaecb5930396aef6a302f8f9bcb101f3e8fa9560000601e301b1f2bd24f8d0c914c7e5850ae2c79b05a3c2af13000601e3018da370b39b24f5a3218e811693950e000701e301adc902000601e301af2183220ca306001a01e301f8010200003f0916020a0e13020201160218021502100000003501071315010145010201010c26000a01c0010cab2ac1098620cac1e1f98913c6a7bae29f08f1b4ec95b106c28d93cbb502fb91cedcbb01e3bde2b7bd7794958ae33694e6d6ad20bfd79a9b0aeac7de8909c9a7b38108f0cdc29b0398b7e6ab02faef968901f587f0cd0190f281e74be384b52590dae112b8b3b709d4b3a905a6fad702d199d10187e5ab70b39b258dab218e8116a1cd0d94e706cfcd03afe101e795798b3dd72183220cab0b810a9b0983038101e701a5694d372321150f0b07050301130feb010101b600330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block54 (.nil))
      22 1854 0x1f0301010a0e17190f04021a010f210f00090eab01129d02000b9929af09861dc8f2a992a311def7e5be950cd68cb69a8f08889f96eddb05f4fda1ea8702d88ab2a4c901ceb9b7e2df6c91f2c6813193e2ceaf1dbf87fbe909eaada9a308d881bbcb0887c1b3e902f2d5e99902d7eb91a301deb3bf8f658be2c144e29d8721d9a0eb12e0cddf09e9bb8104e896fd02d6f8e97b9e9970b39b21d699218e81149a8f018c000701ba0187eb02000501ba0137fd1ed1230b9907001a01ba019c01020000128d02000b9f29b509861dd8dee5abc511e8b8f080c3088cc8b2f4cd05f892fad5c102d9c2e6a6ef01cfa88a97a96ccbecf9f731ae8eced91dceef95cf09efcfdcc508dcd5b7dd088bea9dcf02f49cbd9f02d9a3b4c501dfaad7f965c1f9b745878ac121eba8bd12ead4a909eedcf704eae19b02d8b0cf7be09f70b39b21e89f218e8114a4f9018b000701d30189bd02000601d3019b1ed1220b9f06001901d301128c01020000690d010f070318080d0102160101181816031219000b01cf01a729bd09861dedefb5cd9d11f58fd3aeab0892aa82fde505fcaff18fb902dbb8d6a9f701d0bbcdb2e16d999094bf31d19ecf911de3f8e2d709f6d2f69d08e2f087f50891cbaad702f6a5ada702db998e9d01e0c9ceb1668a97ff45b89cb92283b2d512f887e109f5dfbf04ee99c302daa5d77cb8a770b39b2280a7218e8114b3b10181000701cf018bd502000601cf01c31ed1220ba706001a01cf01f701010000090d02161a1503181701051003190e14000b01e301ab29c109861df8b7ddde8911fbbb85859f08959aeb82b105febeacacb502dcb3ceabbb01d185af80bd6dbfe1e1e331e2e6cfad1deebdc99b09fa94c38908e5fdb0810894bbf19b02f7a9e5ab02dc93fb8901e19989cd66aea7a345d0e5b5228fb7e112fee1bd09f9a0e304eff5d702dba09b7ce4ab70b39b228cab218e8114bacd0181000701e3018ce102000601e301d71ed1220bab06001a01e301ed0101000015010102011817011303021106012b071304120000000f0c120318210e013f0602020c28000a09a5010bad29c309861dfddbf1e6bf11fed0ddf0d90896d39f84d705ffc5c9faf302dcf18aac9d01d1aa9fe7ab6dd38ac8b531ebcacfbb1df3dffcbd09fbf5a9bf08e7c484870895f494bd02f7ec81ad02dcd1b1bf01e1c0e79b66c0aef545dd89f32295baa713828eab09fb81b504f0e3e102dbddbd7cfaad70b39b2292ad218e8114be9b0182000701cc018da702000601cc01e11ed1220bad06001a01cc01e901010000051d28160a2e0a040b020a10000801d001db02000bb329c909861e8dc8adffe1128891e8b387089afcbb8bc90682dba2e6ad02dea9beaec301d298f29bf56e8d84fcab3285f6cfe51e83c796a30a8197dce108ec988099089a9cfea302f9b2d5b302de89d4e101e2b8808566f6c5eb4681f7ad22a7c1f9138c94f50a80a3ab04f3adff02dd95a37dbcb370b39b22a4b3218e8114c9850185000701d1018ef902000501d10138ff1ed1220bb307001a01d101da01020000080117021403161604142c0701020e14000804ca01bf02000bbf29d509861eada1a6b2a5129b93fdb7e308a3cef399ad068986d4bda102e19aa6b38f01d3f69785896f80f9e49732baced0b91ea395c9ef0a8bdcc3a508f5bff8bd08a2eed1ef02fcbffdbf02e0fa9ba501e4a6b1d95a000501b80146cbd2a122cbd19d13a0a2890a8ae79704f8c2bb02e084ef7ec0bf70b39b22c8bf218e8114ded927000701b801929d01e79570a939bb1ed1220bbf0e001a01b801be01000504ca010bc929df09861ec7d68adcb312ab80b9d18508aae8f7a4eb068eaae8c5d702e3cdd2b6f901d5aecb87af6fe1c5e5b132e6c2d0ff1ebdc1ca990a94c0c3b308fda19cdb08aa88829902ff8b89c902e3adabb301e5ed85df57000601bf018988d722e9ddfb13b182af0a93cab104fce8ed02e2b7997faec970b39b22e6c9218e8114f0df26000701bf0194fb02000601bf01ed1ed1220bc906001a01bf01a7010100000107008111a302000bcb29e109861eccfa9ee4e912ae9692bcbf08aca1aba791068fb286949502e48b8eb7db01d5d3bbee9d6ff4eecc8332efa6d18d1ec2e3fdbb0a96a1a9e908fee7f0e108abc0a5bb02ffcda5cb02e3eae1e901e694e3ad64000601d30195ad9522efe0c113b4af9d0a95ab8304fdd6f702e2f4bb7fc4cb70b39b22eccb218e8114f4ad26000701d30195c102000501d30139f71ed1220bcb07001a01d301a201020000110328071801150101010f20160201011016000701c001119b02000bcf29e509861ed7c2c6f5d512b4c1c493b308af9293abdd0691c0c1b19102e58686b99f01d69d9dbbf9709bc099a73380eed1a91ecda8e3ff0a99e2f6d50981f598ed08aeb0ebff0380d1ddcf02e4e5ced501e6e49ec90190f281e747adf69122fbe5cd13bb88f90a98eca704ffb38b02e3eeff7ff0cf70b39b22f8cf218e8114fbc90d94e706cfcd0396cd01e795798b3a8b1ed1220bcf0b810a9b0983038101e701a5694d372321150f0b0705030113119a010201b900250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xfaf0200050601ad0100050601a3020100000f950700050601f90100050601f10100050601ed0100050601eb0100050601cb0100051e01c702100601101d1b011601191305050c04041200063a01c50100051c01b9023103300f081504180202050807011000063a01ab0100051e01a90214010806014809060206190a07030419101300051c019d0100051c019502071207141c1c13011803090702040e050200000e8f170005060189020100000e8102010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block56 (.nil))
      37 247 0x11010005590111830200050601e90100050601d10100053b01c30204110817111b0202031614060a0b0202100510c10203000010ad02290617021815030906020501010c0c250b2e000601a60110a102000506019901000506018f0201000010810700050601fb0100051e01ed025607141d30020605010b00077001100100055601e70100053c01d10206010e0a1204020c06061102020101191811070114050fcf1a00051701cb02100e030118530c0311070c0d0c050fc9020300000fc1020100000fbd02090a0b0f79030505040402060c050200000fb702130a010426150f3015030c010602010101011205024800490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1409,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0xfaf0200050601ad0100050601a3020100000f950700051d01fb0210081811072d03120402151c0c050ef91200053101f30100050601ed0100050601eb0100053b01cd020c12010e1e1c01130202011817010b060202030114050ecb020300000ec702071101181719130b1218090705042f00061c01c50100051c01b9021b013018130101290a090701070f00071c01ab0100051c01a90214040b09041601310501060903010e11000520019d01000520019502300d0a01120618130202013009030802010212050200000e8f1b0005060189020100000e8302010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1409,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block58 (.nil))
      37 291 0x110100057d0111830200056b01eb0201021817100d09041f15010216010101100510e91600051701d302120b4a050f02110a150219010c0510d11200051901c30204060e1d042f0101151c110202040e0510c10203000010ad02440413051818070e030414170102070c032c000601940110a102000506019b01000506018f0201000010810700050601fb0100051a01ed020536180c0a093205020601020c0f00056201e70100054201d102040203010118041301041448130f0005120112050fcf0400051f01cb0207030005050102010101010910441a540e28380114050fc9020300000fc1020100000fbf02451b0810041004060b050218180207030c0112050200000fb902180118042b0f0306013204030a0203011005024c00490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block55 (.cons rankEight1155Head1307component_02Block57 (.nil)))
      27 795 0x12b90200050601af01000506010501b501129f02030106150149011827020103010101011005129d02030000128f1d0005019401fb020d0c1d0115031102020201171801110104010101140511f91a00051f01f1021302020318171201170501011701110402011801140511ef1a00053501eb02190101010e2001191701111d070702070202120502000011dd0219012f08111302020118180213010102100511db3000051b01c10202041803181105620e080116032f0101100511bf1600052301a90100050601a502010000119d020a1f1701080f5d340e1605080c05119b020300001199020120002501010e04d4010b8f29a509861daebdc4e89511cf8ba9a4f30ccae3c2888908818592e29d05efd98de1d102d5d786a0df01cd8183e0b96bb1a6c4e730e7eecde91da4dbfbbf09e1c9a99508d0a097ad0880a883bf02f08add8f02d5b8819501dceceb890192aaa58949cef98321bb948d1489f2bb0ac291a5069acf9302ef90ad7ab08f71c29564a8ad21b88f218e81148889098fa706929f03858d0195000601c401cb1ed1240b8f06001a01c401b70101000012ad02000b9329a909861db985ecf98111d5b6dafbe70ccfa78a8fa50883f5fae6e905f1e7c8fecd02d6d1fea2a301cdcae5ae956bd7f8928b30f9b6ce851dafa0e28309e58af68108d3adbfb9088398ca8302f18f959302d6b2ee8101ddbca6a50192def8a549e9b7b721c7999914918f8f0ac5f5d1069ced8702f094b97adc9371eb8164ccb921c493218e81148fa50992cb0198000501c4019901000601c401df1ed1240b9306001a01c401ac0102000012a702000b9529ab09861dbeaa8181b711d8ccb3e7a10cd1c8ee92f30885aeaee98f05f2eee6cd8b02d78fbaa38501cdefd695836beba0f8dd31829ace931db4c395a509e6ebdcb708d4f493bf0884d0eda502f1d1b19502d6f0a4b701dde483f30192f9a1f349f6d6d121cd9bdf1494ddb90ac7e7e7069dfc8102f0d6bf7af29571ffb764debf21ca95218e811492f309949d06929f0386df01d6b770a937e91ed1240b950b810a9b0983038101e701a5694d372321150f0b070503011312a6010201c7000d0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block60 (.cons rankEight1155Head1307component_02Block59 (.nil)))
      27 220 0x12bb0200050601af0100050601a902010000129f021a0401130629011304051a11091501011005129d02030000128f2200057e01fb020b0e2f090b020101010b0d1802130103100511f91600051501f102020b3c730417021b0e090a0511ef1000053101ed020b1b0b17280633090106010202020101100502000011dd02070f012f19010f080c25021501010e0511db2c00051701c1020a08052e1803180612020e090c0511bf1200052501ab0100050601a502010000119d0206070e202f03110502180a0704040e05119b02030000119902012200330101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2278 0xf8302000cff2b8b098614b8dcbbecc509a5b5d5b1ab06e89ee9a497038cbcc790b901edf19189ef7ccdc5f2f138d1e5cbbf21fdf093d90ba9fadbf30a81aad19b09ad898baf03ab8e9b89038f8383e50280a2909f55000a01b301ea82bb03000901b301c680ad03000601b3018089759dfd2789ff20eff717b9990e000701b301c6dd02000501b30140fb20e5210cff07001901b3010f8202000602e901832b8f098614bf828cb6b109a8a3eeafff06eaabaee7bb038db6cfbad501eebaafd6b37cf3f4b3ad38e39dd1c32288abb0f50badb990a70a84b590af09aff9d1f303ac91dae5038ffdf0d10280f183a350000a01b601f5fccf03000901b601c7daf903000601b601abe575c28927968320eff717c0b50e000701b601c7e902000601b6018f20e5210d8306001a01b601fd0100050de801fb02000d852b91098614c294f4dba709a9dafaefa906ebb1d1c98d038df3d3cfe301eedefefcd57d878bd3cb38ebf9d4c5228dc8ffc30baf98aac10a85faaff909b1b1f59503acd3bad30390bba787028198bce554000a09ea01fbf9d903000901ac01c8c89f03000501ac018ec1d375d48f279c8520eff717c4830f000701ac01c8af02000501ac01419920e5210d8507001a01ac01fa01000609ea019d2ba9098609baf090e7a106f7fcf2dce50393d085cd8b01f296b6c7ed7eeda2d6b339d4c9f8dd22ccacaeeb0bc48ee4f90a98b9aaf109c2d59cad03b2e8b8fb03969cb48f0284f1eefd76cb83f34e000501d401a2c6db03000901d401a3a3cb03000601d401c7fb77acd727e49d20eff717efab0e000701d401cef702000601d4019120e5200d9d06001a01d401db0101000004055f143f050960110105020c00000016031106010e0a730530110403010e24000b0dd001a12bad098609bddea9e5f506fa89b8a0890394ca8df7a701f2dfd594b17f93d196ef39e681fee122d6e7cc870bc7cd99ad0a9bc3ea8509c5c5e2f103b3ebf8d7039797a0fb0285c0e28176eef2af4e000501b301ade9b703000901b301a4efe703000501b30190f3d777d0e327f0a120eff717f6c70f000801b3018301000601b301a520e5200da106001a01b301d701010000010700810ed502000da32baf098609bf95b6a59f06fb8fdb81db039587928cb501f384a4bad37fa6e8b78d39eede81e322dc859ad50bc9acb3c70a9d8989cf09c6fe869303b4add8c50397d4d7b10285e89bc37780e9cd5c000501b001b3bae503000901b001a5d5f503000601b00189c577e2e927f6a320eff717fa950e000701b001d0c902000601b001af20e5200da306001a01b001d401000501b001c902000dad2bb9098609c6a8f4e1f10780af88e9f50397b8a6f5fb01f4bbb0f9fd018086dcd8a33a9aaa90ed22f699a3db0bd288b6c90aa4e3a7c109ce97b6bd03b6f6b7eb039a87e7bf0287adbb8d77dabde353000501b101cfd1cb03000901b101a9d4bb03000501b10191f6eb78bd872894ad20eff7188c9b0f000701b101d3a702000501b10142e120e5200dad07001a01b101c801000501b101bb02000db92bc5098609cef3bfdded0786d4d9b3e1039aa6bff4cf01f6978cdfc90180f9e899d73aced2a2f92395cafbaf0bdcc3d3e50aae82e4fd09d6e98a8903ba80f6ff039cf8ae8302899a94994f000a01ab01f1b9df03000901ab01aeb98f03000501ab0192f9ff79a9ab28b8b920eff718a1ef0f000701ab01d6cb02000601ab019d20e5200db906001a01ab01ba01000501ab01b902000dbb2bc709860787dafc95b3039ae3c489dd01f6bbdc85eb01818cffb9f53ad7aea5fb239ae8c9fd0bdea2edff0aafc884c709d8a1adab03bac2d6ed039db5e4b90289c1cddb49000901ab0125f78b8d04000901ab01af9f9d03000601ab018fed79bbb128bebb20eff718a5bd0e000701ab01d701000607f70143a720e51f0dbb07001a01ab01b8010005059401ad02000dc52bd10986078cfaa9fdcd039d94d8f3a301f7f2e8c5950181ecf3db8b3b82fab58523b4fcd3830be6fef1810ab7a2a2b909dfbaddd503bd8bb693039fe8f4c7028b86eda5018feeb1e14391b0e92693a1f3560008058d0105b39de3040005058d0193fd937a95cf28dcc520eff718b7c30f000701a401bee502000901a4011f0dc503001a01a401ac01020000000dcd2bd90986079193b58495039f88e9c7db01f985a5de9d0182b9d0dc833ba5eac18d23c9f38dbb0bedfbd9e90abdb7a0e138000601a401bf92b5cb04000701a40183fcfb03000901a401b1f0a703000901a401bdfde10194d4cb018af19f5c91d128f4cd18c5fb14000701a401c0ed02000b01a401cd01001a01a401a301000505a8010dd32bdf09860794a69da98b03a0bff6878501f9f393d1830182f396bcdd3bbffeca9323d9cbf9a50bf399a8b70ac286ffbf32000601a101c0d7d59504000601a101b3d2f9e504000901a101bcd1b903000901a101bfc2bf01959695018baec15c91d12986d318d0e514000701a101c2b302000901a1011e0dd303001a01a1019d010100000e9702000dd92be5098603a1f782c6af01fae181c3e90183acdc9db73bda92d39923e9a4e58f0bf8b6f7850ac6d6de9d07ef84dca703c29cf4df02cfd6f48d01b4a1f6cf5bc69fd52ffa90cb18c7b2cb0d8a84c3068d9bdb03c1879d0195d7df018bebe35c91d12998d918dbcf72000701a101c3f902000b01a101d901001a01a10196010200000e9102000ddf2beb098603a3ae8f85d901fbceefb6cf0183e6a1fe913bf4a6dc9f23f8fdd0f90bfdd4c5d30acba6bcfb09f296a88f03c3e294a903a687b88501fd9e88837b9ae2d14d000501c20196caa503001101c2019699a95c91d129aadf18e6b90c000701c201c5bf02000901c2011d0ddf03001901c2010e90010200000903051917017607131e1101030213011000000005131f240202030202011813090e02020201122d000a0199010df12bfd0986018592f3a09f3cc2e2f7b124a88894b70c8dadb1bd0ad995d99509ff90e5c103c8b1f38703aab0a1eb01ffe9e18d7cbc93df4391b0e924c5fbcb12a7d39109cbd08f04ae81c102cee7a70197de875c91d129e0f11986f70d94e706c9cb03ca9101e5c3789d36d320e51b0df10af70a9b0983038101e701a5694d372321150f0b07050301130dfd0101018f00370101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block62 (.nil))
      26 2202 0x1070081000ca32aaf09862097f7d2fbc713a7fafeca9108e3cf96d09f06b7feaa98db02f6c587c5b501e0dcd1a9d375db98a88d35c0dcc0e3208d9df3d50ad9dfa6c709bab9a4cf08eaecb5930393bde1c502f8f9bcb101f28bbac36e859acd60000501bb01d788ef03000901bb019edcd903000601bb0192c56fcd8d24f5a320eff71693950e000701bb01adc902000601bb01af20e5220ca306001a01bb018d01010000108102000cab2ab7098620acf58a9caf13b4c69fdde908e9abc8cdc706bc97b59fa302f8b99899ed01e1ef8ec2db76a7f5a98535e3cccceb20a294ae8d0ae0dc8faf09c0cea2f708f0cdc29b0395c4e0fd02faef968901f3a9a0cb6eccf7c564000501b801eefd9703000901b801a291f103000501b80186e9fd6fcd8d258dab20eff716a1cd0f000701b801afe102000601b801d720e5220cab06001901b80110800200060aca01af2abb098620b7b3e5ece313baebf0a7d508ec99e1cc9b06bea3fae2c702f9b3a0c48901e2b8ad8f9f76cea3e9c135f584d2ef20accfcba90ae49ac3e309c3d8e28b08f3be88df0396c8a0d902fbea82f501f3f893cf6ef0e6814391b0e924faf7ab62000901b501a3ecbd03000501b5018795d96fcd8d2599af20eff716a8e90f000701b501b0ed02000501b5013deb20e5220caf07001a01b501f901000504cc01e302000cbd2ac9098613d0efcaaa8f08f69bb987c106c5cfee8e8502fcdebdd7eb01e4b8d89b8d77d4c6cb9336b288e7fd20d19ef1cb0af0b4fb9909cebdbf9108fdc7ffcd039a94bfdb02ff97ffef01f68ca69d6feea8d358000501b501a4e2f103000901b501a9e9c703000601b501aedb70cab725c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501e20100050adb01dd02000cc12acd098613d7959af3fb08f989d2869506c7dcb3d1a902fdd8c6828701e581f6e7d177faf58bcf36c3c0ee8120dbda8ee70af3f3afcd09d1c7fea50980b8c691039b97ffb7038092ecdb01f6db99a17092978f58000501e201b0dd8503000901e201abc49303000501e20188dab770eec325cfc120eff716c9a70f000701e201b5e302000601e201c520e5210cc106001a01e201dc01020000060201010201012a0211097501042809180112000000200301181605111403041913020f0c01102c000b039101c72ad3098613e0cdd3e2dd08fdaef7c49306caef9bf69f02ff8fd2c1b101e5efe4dab778b4baeca936ddd4f78720ebb2fad10af990fe9b09d697dd830984e1aff7039cdd9f810381cb8ffd01f7d1c5e770c7fce954000501b501c2d4a303000a01b5018c8502000601b5019c8171a4d525e1c720eff716d4910e000801b501b501000601b501e320e5210cc706001a01b501d3010005039101d102000cc92ad5098613e3e0bc87d308fee68483bd06cbf5bed7f102ffccd6d6bf01e694b480d978c7d28cc736e6b0fa8920f0d0c99f0afaf098b509d7dcfccd098699d399039d9efeef038288c6b301f7f8ffa970d9f48758000501dc01c8d1ad03000901dc01aef9ab03000601dc01b1ef71b6db25e7c920eff716d7df0e000701dc01b7fb02000501dc013eed20e5210cc907001a01dc01d00102000011011c021003050a0c0213053d0605011000000011010519110264030a0a02010c26000a08dc010ccd2ad9098613ea868cd1bf0981d49d829106ce82849b950380c6df80db01e6ddd2cd9d78ee80cd8336f7e9808d20fb8be6bb0afeaecce909dae7bbe109898a99dd039ea2becb038383b39f01f8c7f2ad70fde2c355000501b501d4cbc103000901b501b0d3f703000501b50189ddcb71dae725f3cd20eff716defb0f000701b501b98702000601b5018120e5210ccd06001a01b501c9010100000fc102000cd32adf098613f3bec5c0a10985f9c2c08f06d194ecc08b0381fdebc08501e7cbc0c08379a7c6addd3791fd8993218ae4d2a50b83cc9bb709dfb79abf098db383c3039fe7de950384bbd6c101f9be9ef371b3c89d5e000501b201e6c2df03000901b201b39be903000601b2019f957290f92685d320eff716e9e50e000701b201bad902000601b2019f20e5210cd306001a01b201c001000505ee010cd52ae1098613f6d1ade5970987b0ceffb906d29b8fa1dd0382baefd59301e7f08fe6a579baddcdfb379ad98c95219082a0f30b85abb5d109e0fcba89098eeba6e503a0a9be830384f98cf701f9e5d8b571c5bfbb55000501cc01ecbfe903000901cc01b4898f03000601cc01b58372a2ff268bd520eff716edb30e000701cc01bb9f02000601cc01a920e5210cd506001a01cc01bd010100001519043f08190413010e020701010e14000704ab010fb502000cdb2ae70986148089e6d3f9098bd5f4bdb706d5adf7c6d30383f1fc94bd01e8ddfdd98b79f4a3aed537b4ed959b219fdb8cdd0b8ac9849f09e5cc98e709939490cb03a1eeddcd0386b1b09901fadc84fb55000901b60125feb78704000901b601b6d18103000501b6018af6cd72d991269ddb20eff716f89d0f000701b601bcf102000601b601c720e5210cdb06001a01b601b4010200000fa702000ce52af10986148fe7f08cc70992e9b2fa8906dacda5aeed0386a390fe8301ea958a98b57ad497cfeb37e0b9a4a521b9ef95e30b93a587a109eda6b6d9099aadc0f503a4b7bcf30388e4c0a701fca1a4c55a000a01ba019ca8b903000901ba01baf3bf03000501ba018be3f373b3af26bbe520eff7178aa30f000701ba01bfcf02000501ba013ff920e5210ce507001a01ba01a601020000010700810f8b02000cf92b85098614afa482fde309a190aff3ad06e58c80ffa1038b85bad18f01ed83a397897c9480929738b7d1c2b921ee97a7ef0ba4dd8da509fcdaf2bd09a8e0a1c903a9c8fbbf038dcae0c301ffabe3d9018feeb1e14391b0e926d88b9d12a7d39109cbd08f05c3b8bb02cee7a7018dbebf74e7eb26f7f920eff717aeaf0d94e706c9cb03c58b01e5c3789d40dd20e5210cf90af70a9b0983038101e701a5694d372321150f0b07050301130f8a010201bd00310101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block63 (.nil))
      27 2132 0x11b302000bcf29db09861ebbd2cee38312a3e4e2bbb508a7c589ecbb068bf6f693e702e2c1d8cee901d4dacee2bf6fb5c7dea132d2c3c28f1eb1c28e890a90c0da8308f9dcf6ab08aeb0ebff02fdf4a7b902e4e5ced501e592caef5b000601bb01adf69122dc83cb13bb88f90a98eca704faee9d02cee7a77efcb96fcd8d22f8cf20eff714fbc926000701bb0196cd02000601bb018b1ed1220bcf06001a01bb01b20102000011af02000bd129dd09861ec0f1fccb9d12a6f7cae0ab08a8fc96abe5068cfd98f5b902e2fedce3f701d4ff9e88e16fc8defebf32db9fc5911eb6dfdcd70a929ff49d08fba295f508afe98fa102feb687a702e5a3858b01e5ba84b160000601e201ba9acf22e280d513beb5e70a9accf904fbdbc313000501e20192a76fcd8d22fed120eff714ff970e000701e201979302000601e201951ed1220bd106001a01e201ae010200002c02021404180e0a0f040511130b010d0b01120000000517140d101323120c0d0a26000a0c8b010bd529e109861ecbb0d89bd112ad9d9baa9708abeaafaab9068f89deb8dd02e3f8e58e9301d5c8bcd5a56fef8dbefb32ecd7cb951ec19af9f30a95dea8d108feacd58908b2d9d5e502ffb9c78302e69df1f701e688f7b557000601bb01d2e3cb22edfae913c58fc30a9e8e9d04fdb68f13000501bb01be836fcd8d238ad520eff71586b30e000701bb01989f02000601bb01a91ed1220bd506001a01bb01a501010000119902000bdb29e709861edb8ee1d49f12b6d5d498f908b08fd4e8b706929cc6ddd302e5aff1cdbd01d6b6aac88b70a8d39fd53386ebd49b1ed0f3e5dd0a9afbf79f0982fcb3e708b782bfcb0380fee6cd02e7d6959901e6ffa3fb60000501b80147f7d18522fff28713cf968d0aa3b09304fffe8102cee7a77fffcd6fcd8d239cdb20eff715919d27000701b90199f102000501b9013ac71ed1220bdb07001901b90111980200050684010be729f309861efacaf4c5bb12c9c6c5f6bd08b8da9fe4b30698c297a7bf02e89e8acc9101d89286add7719bdee18933bb93e6a71ef0a5bdb10aa5b794bb098c9bf1a308bfd49397038489a5e102eac6dbdd01e8ebfd8757000501bc0148c1abf923a3e0c313e3a3a10aadf3ff05858de514000501bc018182e16fcd8d23c0e720eff715a6f10f000701bc019d9502000601bc018320e5220be706001a01bc01ff0101000010e702000bf329ff09861f9a8787b6d712dcb7b7d48108c1a4eae0af069ee7e7f1ab02eb8ca3cae501d9ede293a3728eeaa2bd33efbbf8b31f8fd795850aaff2b1d70995bbaedf08c8a5e6e3038793e4f502edb7a2a101ead8d69360000601bd018b86ed23c7ceff13f7b0b50ab8b7eb058a9dc913000601bd0185f56fcd8d23e4f320eff715bcc50e000701bd01a0b902000601bd01bf20e5220bf306001a01bd01e60102000001070081000bfb2a8709861faf84bed7bf12e982d8e7d908c7819cddd706a380f2f7f302ed80b49f9d01db809facab72dbc7a3b53492ac84bb1fa4cdcfbd0ab6ef9abf099bd0ad8708ce86f3eb03899ae4ad02efacfbf901ebf6bc9b61000501d20149bc98e523dfc3a71484e3ed0abfbab3058dd2e114000501d20182ddad6fcd8d23fcfb20eff715cafd0f000701d201a2d102000501d2013be720e5220bfb07001a01d201d701010000240c020a1c250201010318101c050e14000806a301c102000c872a9309861fcec0d1c8db12fbf3cac59d08cfcbe7d9d306a9a6c3c1df02efeecd9df101dcdbfb91f773ced2e4e934c6d496c71fc3ffa7910ac1aab7db09a4efeac308d6d8c7b7038ca5a3c102f29dc2bd01ede395a75a000601b90185f3d92483b1e31498f1810ac9fe9f0592e2c513000501b90183e0c16fcd8d24a18720eff715e0d10f000701b901a5f502000601b901a320e5220c8706001a01b901c001000506a2010c8d2a9909861fde9edb81a91385ac83b3ff08d3f18d97d106acb9abe6d502f1a5d9dd9b01ddc9e984dd748898c5c334e0e89fcd1fd3d892fb0ac6c886a909a9bfc9a108db81b19d038deac38b02f3d5e5df01eed9c1ed57000601b901aae1932495a98107000901b90195aab703000601b901a28b6fcd8d24b38d20eff715ebbb0e000701b901a7c702000601b901c120e5220c8d06001a01b901b501010000000c912a9d09861fe8ddb6d1dd138bd1d3fdeb08d6dfa696a506aec5f1a9f902f29fe287b701de9387d1a174aec785ff34f2a0a5d11fde93b0970aca86badd09acca88b508ddf1f7e1038eee82e702f4d0d2cb01efa8b4f15d000601db01c3aa8f24a1a39507000901db0197858303000501db0184cde76fcd8d24bf9120eff715f2d70f000701db01a8d302000601db01d520e5220c9106001a01db01ad010100000f040511023530120604020d02040e0000001a22102d2f05061e000a0395010c972aa309861ff8bbc08aab13958a8ceccd08db84cbd4a306b1d8d9ceef02f3d6eec6e101df80f5c48774e88ce6d9358cb4aed71fedec9c810acfa489ab09b199e79308e29ae1c70390b3a2b102f688f5ed01f09ee1b7018feeb1e14ae897c924b39ab364000901d50199ccf503000601d5018fb16fcd8d24d19720eff715fdc10e000701d501aaa502000501d5013cf320e5220c9707001a01d501a30101000003060403081218186018180f07020f0601031218000701c001109502000c9f2aab0986208db8f7ab9313a1d5ae80a508e0e0fdd1cb06b5f1e4d5b702f5caff9b9901e093b2dd8f75b4e9e7d135afa4badf2082e2d6b90ad6a0f29309b7aee5bb08e7fbeecf0392baa1e902f7fecfc501f1bcc7bf6de1ac914391b0e924cb8edb12a7d39109cbd08f059d828d02cee7a70185e6e96fcd8d24e99f20eff7168bf90d94e706c9cb03acbd01e5c3789d3d9b20e5220c9f0af70a9b0983038101e701a5694d372321150f0b07050301131094010201b9002f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block64 (.nil))
      26 2168 0x6e0602011405170116021701080d0219110401031415000b0af3018f299b09861d93e794dcc311bf8ad99df50cbfac9b95af07f9e1fa81fb05eaae9ddfa702d3a0d3aba901cbc6e599ff6acfdfd6e130bbc2e1cf1d8a8ebac909d8da93c308c8b583eb0880a883bf02edbcabf902d5b8819501dba49aaf63d6a3a144a4e6d1219ce18b12cfedb909e0d7e704dfc4dd02d4c6bf79c0f96fcd8d21b88f20eff71488890187000701d801858d02000601d801cb1ed1230b8f06001a01d801d30101000001010e0901180810710205180c0c02171016000801d601c902000b93299f09861d9ea5f0acf711c5b0a9e7e10cc3ebd4dcb307fcd09380cf05ecbae3a2cb02d49adbd5c501cc9083e6c36af68e979d30ccfae7d31d94c9d7e509dc98c7f708cbbfc2ff088398ca8302eebfebd502d6b2ee8101dbf38db363fa91dd44bdafcd21a8db9f12d6c79509e4998b04e19fa902d5c18379ecd56fcd8d21c49320eff7148fa5018b000801d6019901000601d601df1ed1230b9306001a01d601c8010200001f0302150c1d1b010303321201040e14000707c60112c302000b9529a109861da3c59e959111c8c3928cd70cc68bb1bff507fe879fbff905edc186849d02d4d7dfead301ccb4d38ce56b89a5b7bb30d5d6ead51d99e7a6b309ddf7e29108cd84e2c90884d0eda502ef81cbc302d6f0a4b701dc9ac6f5648c88fb44c9d48b21aed8a912d9f48309e5f9dd04e28ccf02d5fea57a82c36fcd8d21ca9520eff71492f3018c000701bd0186df02000601bd01e91ed1230b9506001a01bd01c20100060991019929a509861dae83f9e5c511cee8e2d6c30ccacaeb86f90880f5b8becd05efcdcbc7c102d5d1e894ef01ccfdf1d9a96bafd3f7f730e78ef0d91da4a2c3cf09e1b696c508d08fa1dd0887c1b3e902f0858b9f02d7eb91a301dce9b9f964aff7b744e29d8721bad2bd12e0cddf09e9bb8104e3e79b02d6f8e97aae9f6fcd8d21d69920eff7149a8f0187000701bd0187eb02000501bd0137fd1ed1230b9907001a01bd01b70100050c99010b9f29ab09861dbde2839e9311d8a19bc5a50cd1aa81b1bf08859addfccb05f2e0b3ecb702d788f4d49901cdebdfcc8f6be999d8d13181a2f9df1db3fbafb909e6d3e59308d4df80bb088bea9dcf02f1caaae902d9a3b4c501dddfe6bf64e5dd9145878ac121ccc9db12ead4a909eedcf704e6af8d02d8b0cf7aefe96fcd8d21e89f20eff714a4f90188000701ba0189bd02000601ba019b1ed1230b9f06001a01ba01a701010000129302000ba729b309861dd2dfbabefb11e4ecbcd8fd088af78ff9f305f6f9bef2ff02d8fd85a8d101cefe9ce5976cb5f6d9c931a49385e71dc8f1e9f109edd0cdfb08daf3fee30891cbaad702f3d1aaa102db998e9d01defdccc765adba8945b89cb921e4be8312f887e109f5dfbf04e9e4a502daa5d77bc7a16fcd8d2280a720eff714b3b1018b000701ba018bd502000601ba01c31ed1220ba706001a01ba019201020000128902000bab29b709861ddd9e968faf11eb928da2e9088de5a8f8c705f98684b6a302d9f78dd2ed01cfc7bbb1db6cdca59a8531b5cb8beb1dd3ad878d09f18f82af08ddfebdf70894bbf19b02f4d4e9fd02dc93fb8901dfccbfcb65d1a8c545d0e5b521f0b89712fee1bd09f9a0e304ebbef102dba09b7bf2fd6fcd8d228cab20eff714bacd018b000701d1018ce102000601d101d71ed1220bab06001a01d101880102000016020d092e050f040202012b1109030115000c069601ad29b909861de2bdc3f7c911eea4f5c7df088f9cb5b7f105fa8ca797f502dab491e7fb01cfec8ad7fd6cefbcbaa331bea78eed1dd8cad5db09f2ee9cc908dfc3ddc10895f494bd02f596c9eb02dcd1b1bf01dff3f98d65e39fe345dd89f321f6b5a113828eab09fb81b504ecac9702dbddbd7c88eb6fcd8d2292ad20eff714be9b0181000701d2018da702000601d201e11ed1220bad06001901d20112830101000014040a020c3f040508230502080d010116000804c50111f502000bb329bf09861df29bcdb09711f7ddaeb6c10893c1daf5ef05fd9f8fbceb02dbeb9ea7a501d0d9f8cae36da9829afd31d8bb97f31de8a3c1c509f88beb9708e493bc9f089a9cfea302f6dbe9b502de89d4e101e0eaa5d3669985bd4681f7ad2288acbf138c94f50a80a3ab04eef48902dd95a37ccab56fcd8d22a4b320eff714c9850186000701b8018ef901e5c370a938ff1ed1220bb30e001a01b801f401020000000bbf29cb09861e91d7e0a1b3128acea09485089c8ca5f1eb0683c4e086d702ded9b7a5f901d2b5d4b0af6e9c8ddcb1328ce3a9ff1e87d599990a82c788b308edb2f9db08a2eed1ef02f9e6a8c902e0fa9ba501e2d6fedf5d000501bb0146cbd2a122ac9afb13a0a2890a8ae79704f483ed02cee7a77dcdc96fcd8d22c8bf20eff714ded927000701bb01929d02000601bb01bb1ed1220bbf06001a01bb01d70101000011c102000bc929d509861eabf4c5aab5129aaca9ccd308a39fe4aebd0688e48deef102e18acc8fbf01d3ece0efd96efc81fdc732b8afb9891ea1e9a29f0a8ba38bb508f58d97cd08aa88829902fcaf87ef02e3adabb301e49c9ea960000601d2018988d722ca8cad13b182af0a93cab104f8a6ab13000501d201baef6fcd8d22e6c920eff714f0df0e000701d20194fb02000601d201ed1ed1220bc906001a01d201c0010200004e080a160216020f04053006020b03031016000a01bf010bcb29d709861eb193f392cf129dbf91f1c908a4d6f0ede70689eab0d0c302e1c7d0a4cd01d491b095fb6f8f999de532c18bbc8b1ea786f0ed0a8d82a5cf08f6d2b79708abc0a5bb02fcf0e7dd02e3eae1e901e4c3d7eb018feeb1e14795ad9522d089b713b4af9d0a95ab8304f993d102cee7a77ed0dd6fcd8d22eccb20eff714f4ad0d94e706c9cb0395c101e5c3789d39f71ed1220bcb0af70a9b0983038101e701a5694d372321150f0b070503011311bb010101b5002b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,2,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 211 0xfb70216050c1d18041b110702080d01010e050fb51500052301a9020100000f8d021302011c12021c060308071701180b08020412050f8b020300000f852400050601ff0100050601fd0100050601dd0100053b01d90216010115031e120f092f031303010e050200000ed702120202031f0d04290302010128080c050501010114050ed5020300000ecb3600050601bd0100050601b90100050601af0100050601a501000506019f010005060199020100000e93020100000dff02370a075c03190e17060401010c05021d00430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block66 (.nil))
      36 219 0x11810200050601e90100050601d90100051d01c30202021121230705012f0e05080c0510c11200053d01b70100050601b10201000010a5021406121d01042b0910110a090b021600057e011097022f011804050206020201010132070808100510951700051701910227360709030504330b0a02020c05108f0203000010831800050601fb0100050601e50100050601df0100051e01d5020101426704040904022f0203090b0101101300051c01d30100051c01cb0212033402181602191113010407010e050200000fc3020100000fbf02011f00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1399,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xfb7021d02010a1c0a18150310081d08040202030112050fb51900052101a9020100000f8d0215040b141813160202031816020b0d0110050f8b020300000f852200050601ff0100050601fd0100050601df0100053101d9021403160e214b0105060607010c050200000ed702040b291b141b1906070404040c050ed5020300000ecb2c00050601bd0100050601bb0100050601af0100050601a501000506019f010005060199020100000e93020100000dff0204030301150304140c0c0d040202032c04040504040501021805022900430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1399,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block68 (.nil))
      36 217 0x11810200050601e90100050601d90100051f01c3020d01030301033a26151b100701010e0510c11400053b01b70100050601b10201000010a5021601031841040b0918060a0d01020e050200001097022e062502021601041503050310010e05109530000517019102190502250b2e0212061712080c05108f0203000010831800050601fd0100050601e50100050601df0100051e01d50238100305250404030722070903040801101300051a01d30100051a01cd022e1c160b29180202050804040c050200000fc3020100000fc102011d00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block65 (.cons rankEight1155Head1307component_02Block67 (.nil)))
      33 448 0x12ff0200055301d7020701010a090432110202181b11080e0512d51400051d01cb020a0e0e081a270207180a0e020c0303020102120512c91800051701c5020101010604261619181c13030c0512c30203000012bb1800050601ab01000506019501000506018b020100001287020403031817010e080211062901071801100512851c00051d01f7020a0608020e0a170118110e111a1102010201120511f51800052901db0100050601c30100052301bf02150401010f0a17010e1a03020201141b0119120511bd0203000011b51e00050601b10201000011a902020307181117070170160a180d0207031005020000119b020121003701010801c2010b81298d09861cef8bd4838d11a986ff9bbb0cafce91dce107efe0a2c6d505e382aab3e902cff5b697c701c9c6ba8e9169c9bcf58f2ffebeccc11ce5bf94a709ccbfdc8d08bdd0a6e507f69e8cd102e9f08cf702d28a849b01d99087e162d8e0cf43cee79f20f2f5c512b8b3b709d4b3a904d9c7d302d199d178a7f76fcd8d218e8120eff713eee70d94e706c9cb0381a301e5c370a937851ed1230b810af70a9b0983038101e701a5694d372321150f0b070503011312fb010101ba00070101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block70 (.cons rankEight1155Head1307component_02Block69 (.nil)))
      33 242 0x12ff0200055d01d7020e07040201180e0919171801110711040301120512d51800051d01cb021104012909230d170118020f030101010101120512c91800051d01c7020e1101181701181007011503180904040503120512c30203000012bb1e00050601ab01000506019701000506018b02010000128702060b0415044a0809171907010c0512851800051501f70201070116111402023a100a0511f51000052301db0100050601c30100051d01bf0207031c150d150e13082208070c0511bd0203000011b51800050601b10201000011a90212070730180b05200817020807010e05020000119b02011f003f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2419 0xfa102000d832afd0986149da2a3a9930998f8a7a9fd06df8bb6b8b10388a88d8dff01ebb1d4d5997ba69a88873885dda6c921d09eb0df0b9adfbaf509f3f1eb8d09aff9d1f303a6d0ceaf038ffdf0d101fdc9fbe955000a01db01b5efed03000901db01bec6eb03000601db01c1af75c28927968320b9e517c0b50e000701db01c7e902000601db018f20af210d8306001a01db01a0010200000506010303081614046e422103010e0000001d081b040c17011e100218010c24000a158b010d852aff098614a0aff49bf5099aad86a3fb06e08ffc89a70388e4ace1a901ebd5e7d3ff7bb991dce1388eaafbcf21d5b3b0c90b9cbbe5c309f5b4c5eb09b1b1f59503a791c1f90390bba78701fdf0f4af51000902e60126bbe38b04000901b201bfb2dd03000501b2018cd6f975d48f279c8520b9e517c4830f000701b201c8af02000501b201419920af210d8507001901b2010f9d0200060493019d2b97098614c5d3befd8d09aba5f9dbe306ecc6bfd4af038eb7a8c9a101ef87cbc5c77d9cadd59938f5cef8972293afaec10bb18fe4eb0a87d586d309c2d59cad03ad9cacf103969cb48f0281c49af77587ddd95400050c9801f6f98d03000901b401c9c1b503000501b4018ed9f177acd727e49d20b9e517efab0f000701b401cef702000601b4019120af210d9d06001a01b401fd01010300070aea01f902000da12b9b098609ae8fb7cfdf06eecfcaf69b038fafe7eff501efcff1c3937dc29cfecd3986eaa2a3229dd9ae950bb4c8ba870a8adabc8f09c5c5e2f103ae9e9485039797a0fb0282928c834e000a01ad01828ed103000901ad01cb999903000601ad01858577d0e327f0a120b9e517f6c70e000801ad018301000601ad01a520af200da106001a01ad01f801000606eb01a32b9d098609afc496c9dd06efd490c791038fec87c39f01eff484c1f97dd594d3a7398fb7f7a922a2eeadff0bb6a4e4d50a8c9d96ed09c6fe869303aedf87cf0397d4d7b10282b984c94a000a01ad0187d9b303000901ad01cc858b03000501ad018f9acf77e2e927f6a320b9e517fa950f000701ad01d0c902000501ad0142af20af200da307001a01ad01f50100060eac01ad2ba7098609b6cbf1abd306f4eaecdbdf039299a5e3f101f1a8e3bbf77eb3eafae939babca0c722bcd7ad910bbef2b9db0a93eadcc309ce97b6bd03b1a3c9c1039a87e7bf0283fbdfa74a000a01b001a3cf9d03000901b001a9d4bb03000501b0019086c178bd872894ad20b9e5188c9b0f000701b001b8cd02000b01b001ad01001a01b001e901000505b501db02000db92bb3098609bf88ab87c706fb868ec1a3039582e3d7ed01f381d5b4db7fa5b8f78539ee8e9eeb22dbd5ac8d0bc99cb9af0a9cfafcf709d6e98a8903b4a8fefd039cf8ae830285e5b2cb4e000a01b001c58fe903000901b001aeb98f03000601b00187fd79a9ab28b8b920b9e518a1ef0e000701b001bbd902000b01b001b901001a01b001da01000501b001d902000dbb2bb5098609c0bd8a81c506fc8ad492990395bf83ab9701f3a5e8b3c17fb8b0cbdf39f6dbf3f122e0eaabf70bcaf8e3fd0a9ebdd7d509d8a1adab03b4e9f2c7039db5e4b902868cab914e000a01b101cadacb03000901b101af9f9d03000501b101919dc779bbb128bebb20b9e518a5bd0f000701b101bc9b02000b01b101bb01001a01b101d801000507ec01cd02000dc52bbf098609c7c4e4e3bb0781a1b0a6e70397eca1cbe901f4dac7adbf01809786f3a13aa1e09d8f22fad3ab890bd3c6b9830aa68b9dab09dfbaddd503b7aeb4b9039fe8f4c70287cf85ef018e81bba342a2e8bb25e6d0b55c000801a70105b39de304000601a70189b97a95cf28dcc520b9e518b7c30e000701a401bee502000901a401200dc503001a01a401cc01000603f601cd2bc709860785b3c6eabf0399dda0999101f5eb93a8d70180e2e5c6893ac496f1a7238fa7aab10bdab7e3bb0aac9688a309e59beadd03b9b282e103a1dece9f01fad2aef978b0c6c949000501a701e798ff03001101a70192dfe15c91d128f4cd18c5fb0c000701a701c0ed02000b01a701cd01001a01a701c301000503f601bd02000dd32bcd09860788c197dda1039b91ff938f01f6d7cca58901819bccc4973addfff0b9239ee6a9ef0bdfcce3a50ab0de98bd09e9c4d4c303baf4ddbf03a396f1c101fbc0f7a778e5d3d742a2e8bb23f6fee155001201ab01a0bf5c91d12986d318d0e50b000701ab01c2b302000b01ab01d301001a01ab01bc01020000010700810eb702000dd92bd30986078bcee8d083039cc6de8d8d01f7c485a1bb0181d4b3c2a53af7e8efcb23aea5a9ad0be4e1e38f0ab5a6a8d709ededbea903bcb7b89d03a4cf94e301fcafbfd5799ae0e557000501a40186e4c303001101a40193e19d5c91d12998d918dbcf0c000701a401c3f902000b01a401d901001a01a401b601000603e001df2bd90986078edcb9c2e5039dfbbd878b01f8b0be9ded01828d9ac0b33b91d1eedd23bde4a8eb0be9f6e2f90ab9eeb8f109f296a88f03bdfa92fb03a687b88501fd9e888379cfedf349000501a10196caa503001101a10194a1fb5c91d129aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101af010100000e9d02000df12beb098603a299d9f58501faf5e993830183b7cfbadd3bdf8cec9323eca1a7a50bf9b5e2b70ac7c6e9bf09ff90e5c103c2c2a39503aab0a1eb01ffe9e18d7aef959d4d0005019b01c5fbcb030011019b0195e4955c91d129e0f11986f70c0007019b01ca91020009019b011d0df103001a019b019c010200000e9702000df72bf1098601fbe2a28fb50183f0b6b8eb3bf8f5eba523fbe0a6e30bfecae2a10acc8ef9d90a83b9cfa703c484fdf303abe8c58d0280d8a9bb7ba4a2ab470005019801d5e1ad030012019801a4f35c91d129f2f71991e10b0007019801cbd702000b019801f701001a0198019601020000000dfb2bf5098601fcaac88d81018496a5e29f3c8a9195b124868aa6b70c8283b7bd0acf94af950a86aa95eb03c586e58703ace3b1f90281a284af7bc7d5df440005019201e0a599030012019201d0875c91d129fefb1998fd0b0007019201ccdb0200090192011c0dfb03001a019201910100050192010dfd2bf709860184a99db6f93c92deeab7248b9fa6a10c83dfe28b0ad0d789f30a87e2b98d03c5c7d8d103ada0e8af0281c6f1e97bd9afb942a2e8bb24e5c78f1289bfb309bbeaad04a6eac302cabff50196e5d15c91d12a84fd199ccb0d94e706bee103cd9d01e2c976d735f920af1b0dfd0ae50a9b0983038101e701a5694d372321150f0b07050301130e8f0101018f003d0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block72 (.nil))
      34 2790 0x602f701912a8b09861fb4aa8b839712ec99a09bc108c8ba8380ef06a488b5b3eb02edbe8180a501dba59a99e372eef5abfd349b92b6f31fa9f1bac50ab8d0be97099d97b79f08ddf1f7e10389dd92b502f4d0d2cb01ec9ea4d36bb0d6bd5a000501bb01e5c7bf03000901bb018ec18903000501bb0182f3b56e95a724bf9120b9e515f2d70f000701bb01a8d302000601bb01d520af220c9106001a01bb01d701000502f701cd02000c972a9109861fc3ee9fc18112f5c292f3e708ccd89feee906a79686a6cd02eef2dffaa301dc91d3969573a7dcaa8b34b4fbb6851fb9b0ba830abde5be8109a1dfc7b908e29ae1c7038b9fed9302f688f5ed01ed938ea56be5e3cb42a2e8bb23f7a19966000901bc019184df03000501bc0183b4936e95a724d19720b9e515fdc10f000701bc01aaa502000501bc013cf320af220c9707001a01bc01cc01020300080ac1019f2a9909861fd8c99093b91381f8d6beef08d2ab9bd6e106aba89ceaa502f0e3dec7cb01dda29f91ad73f3bafcf334d7b28a9d1fce84b9ab0ac4d6e8b909a7eab2b108e7fbeecf038da3bbbb02f7fecfc501eeaef0bd6caccab35a000501bb018eee9103000901bb0194b4a703000601bb018abb6ebbdd24e99f20b9e5168bf90e000701bb01acbd02000601bb019b20af220c9f06001a01bb01bd010005069801b702000ca32a9d09861fe2f6c8bcd5138893f8a4b308d594d9cadd06adb1a88c9102f1dc9dee9f01ddeac58ef97499aaa6a734e8cdb4a91fd8aeb8ff0ac88fbdd509aaefe7ed08eaecb593038ea5a2cf02f8f9bcb101eefce1c96ccffde75e000501bf019ad4cd03000901bf01968c8b03000501bf0184b5cf6edfe924f5a320b9e51693950f000701bf01adc902000601bf01af20af220ca306001a01bf01b6010203000607ca0110a902000cab2aa509861ff7d1b98f8d1394cabbefbb08dae7d5b2d506b1c3becfe902f3cd9cbbc701defb918a9174e588f98f358b8488c11fed82b8a70acf80e88d09b0fad2e508f0cdc29b0390a8f0f702faef968901f098c3e16d96e4cf5f000501e601b2a1c503000901e60199bbd303000601e6018bf76fa881258dab20b9e516a1cd0e000701e601afe102000601e601d720af220cab06001a01e601a8010200001d04010129061a0510010131020a05010102010101011600000008260a1770080c2812040a2a000a1186010caf2aa909862081fef1b8a9139ae5ddd4ff08ddd193a6d106b3ccc9f1d502f4c5dbe29b01dfc3b787dd758af8a2c3359c9fb2cd1ff7acb7fb0ad2b9bda909b48088a108f3be88df0391aad88b02fbea82f501f0e6b4ed6dba98835b000501b801be888103000901b8019b93b703000501b80185b78b6fcc8d2599af20b9e516a8e90f000701b801b0ed02000501b8013deb20af220caf07001a01b801a101000605db01bd2ab7098620a69df6c8cb13b0c593f8ad08e7c2abfcc306baecb1a88f02f7ebb9a9c101e1c0bbffa7768fbdf3b935d8bf85f7209bbfb6e10adebfe7cb09bed383b308fdc7ffcd0394f1819102ff97ffef01f2f780d76eb68bf95a000501bb01e7aed303000901bb01a186d503000601bb01ce9170cab725c3bd20b9e516c28b0e000701bb01b4d702000601bb01b120af220cbd06001a01bb018901010000108302000cc12abb098620b0cbaef1e713b6e0b5ddf108eaabe9f0bf06bcf5bcc9fb02f8e3f8d09501e288e1fcf376b5ad9ced35e9dab08320a5e9b6b50ae1f8bce709c1d8b8ef0980b8c6910395f2e8a5038092ecdb01f3c4f1e36ed9bfad42a2e8bb24f3958f6c000901b201a2deb903000501b20186f9a570eec325cfc120b9e516c9a70f000701b201b5e302000601b201c520af220cc106001901b201108202000605cf01c72ac1098613c089a8b69708eeca86deb906c0838dbcdd02fa98d7ca9301e2f59af9a576ee949afb3683c3af9520b5a8b5f30ae78dbcd109c6a0c9890984e1aff70397b5c3830381cb8ffd01f4b9dbb56f8eccbb54000501b60184eee903000901b601a5a28f03000601b601ba8371a4d525e1c720b9e516d4910e000801b601b501000601b601e320af210cc706001a01b601f901000a05cf01c92ac3098613c396f9a8f908effee5d8b706c187d38dd302fad4f79dbd01e399adf88b77818befd5368c91849b20babdb5dd0ae8e9e79f09c7e3a3e7098699d3990397f6b6cd038288c6b301f4e0d3fb6fa0a69554000501b2018ae28703000901b201a68e8103000601b201cfcd71b6db25e7c920b9e516d7df0e000701b201b7fb02000501b2013eed20af210cc907001a01b201f501000608b901cd2ac7098613c9b29b8ebd08f2e8a3ccb306c390deafbf02fbcdb6c49101e3e1d3f5d777a6fb9989369dacaea720c4e7b5b10aeca2bcbb09cae8d9a309898a99dd0398f89de1038383b39f01f5aec5876fc3d9c954000501b50196c8c303000901b501a7e5e503000501b50187fae171dae725f3cd20b9e516defb0f000701b501b98702000601b5018120af210ccd06001a01b501ef010005049e01e702000cd32acd098613d2db8de6e308f786c0baad06c69eafa2a102fd8295be8f01e4ce8cf28977dfe2979736b795adb920d4a6b4ef0af1b7bca509cfb0e9bd098db383c3039abaf8bf0384bbd6c101f6a3aed96ff8e6d758000501b201a8a29d03000901b201aaa9bb03000601b201bbbf7290f92685d320b9e516e9e50e000701b201bad902000601b2019f20af210cd306001a01b201e6010006049f01d52acf098613d5e8ded9c508f8bb9fb4ab06c7a2f4f39702fdbeb591b901e4f29ff0ef77f2d9ebf136bfe382bf20d9bbb4d90af393e6f309d0f3c49b098eeba6e5039afbec890384f98cf701f6caa79f708ac0b154000501b701ae95bb03000901b701ab95ad03000501b70188d18972a2ff268bd520b9e516edb30f000701b701bb9f02000601b701a920af210cd506001a01b701e30101000001070081000cdb2ad5098613df91d1b1eb08fcd9bca2a506cab0c5e5f902fef3948bb701e5ded8eda178abc0e9ff36d9cc81d120e8fab4970af8a8e6dd09d5bbd4b509939490cb039cbec6e70386b1b09901f7bf90f15b000a01b601bfef9503000901b601add98303000601b60191e772d991269ddb20b9e516f89d0e000701b601bcf102000601b601c720af210cdb06001a01b601d9010100000fcb02000ce52adf098613eed5e5efd50983e197849b06cfc7a1fac70381a0b2ac8901e793b7e79f798a9791c13784d0aaef2182e3b3a90b80f6bbe309dd899a8b099aadc0f5039f8388d90388e4c0a701f981ebcf5a000901b30125ddafab04000901b301b1f4bd03000501b30189fdd973b3af26bbe520b9e5178aa30f000701b301bfcf02000501b3013ff920af210ce507001a01b301ca01020000000cf92af30986148dde8eeba90991f0ccc88706d9f4daa3e30385faeeedad01e9fcf5db9b7ac7c3e0c537dad8fdab21b6b5b1cd0b9291e5ef09eca4a5b709a8e0a1c903a48c8cbd038dcae0c301fc87a18b57000a01b30198afd703000901b301baabb103000501b3018bd5bd74e7eb26f7f920b9e517aeaf0f000701b301c58b02000601b301dd20af210cf906001a01b301ad01000501b3010cff2af9098614978781c3cf09968ee9b68106dd82ab96c50387afcde7ab01eae9aed7cd7b80aaded337f4c1fcbd21c5f4b18b0b97a6e5d909f0ecb5d109ad898baf03a5cee79b038f8383e501fcfc8add018e81bba342a2e8bb26aa89b11289bfb309bbeaad05bcef8702cabff5018c969b759dfd2789ff20b9e517b9990d94e706bee103c6dd01e2c976d740fb20af210cff0ae50a9b0983038101e701a5694d372321150f0b07050301130fa5010101b000410101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block73 (.nil))
      29 2313 0x12a702000bb329ad09861dc0fe9fbac511da98c689c308868b949bcd05f3b2ecd8c102d7aeb1b3ef01ce829dd2a96bf4fd9ef73186d099d91db796c2cf09e7dcebc508d5d88edd089a9cfea302f1f2da9f02de89d4e101ddf882f95b000601bb0181f7ad21d09fbd138c94f50a80a3ab04e6f29b02cabff57afd9f6e95a722a4b320b9e514c98526000701bb018ef902000501bb0138ff1ed1220bb307001a01bb01a601020000128902000bbf29b909861de086c8b69911eceaabba8f088ec7cdf7c105f9ce8ebe8502da97efa7eb01cfdb8fcb8d6ce6cb9b9331baa297fd1dd694c1cb09f286eb9908dee8af9108a2eed1ef02f4f88fdb02e0fa9ba501dfe1d69d60000501bb0146cbd2a121f3d2f113a0a2890a8ae79704ebf9c702cabff57bfedb6e95a722c8bf20b9e514ded927000701bb01929d02000601bb01bb20af220bbf06001901bb01128802000507cd01f102000bc929c309861df9f8959d9f11fcaebff7f90895cfa8d9b705fee4ead2d302dcc58dc8bd01d18feec58b6dc5a1c2d531e5a6c19b1deffdc0dd09fad4c09f08e6b5f4e708aa88829902f7bcd1cd02e3adabb301e1a4b0fb5a000601b8018988d72291938713b182af0a93cab104f0958102cabff57ceacd6e95a722e6c920b9e514f0df26000701b80194fb02000601b801ed20af220bc906001a01b801f001020000000bcb29c509861dff8ef1b1ed11ffbc90eadb08978487d3b505ffe9b0a3c902dd81ad9be701d1b481c3f16dd89997af31edf496a11df592c0c709fcb0eaed08e7f8cfc508abc0a5bb02f7fdc59702e3eae1e901e1cba9c15d000601bb0195ad95229786a513b4af9d0a95ab8304f180f313000501bb0180976e95a722eccb20b9e514f4ad0e000701bb0195c102000501bb0139f720af220bcb07001a01bb01eb010005039f01e302000bcf29c909861e89bca9db891285d7b2d09f0899edc5c7b10681f2bbc5b502ddf9ecc2bb01d1fca7c1bd6dfe88c0e331ff8fc0ad1dffbcc09b09ffe9c08908eafe858108aeb0ebff02f8ffacab02e4e5ced501e2999acd5a000601e401adf69122a2ece113bb88f90a98eca704f2d8d713000501e401abab6e95a722f8cf20b9e514fbc90e000701e40196cd02000601e4018b20af220bcf06001a01e401e201020000181817220707011817010707010403010101120000000a1a1b185a16160703091d0b0c28000a0af6010bd129cb09861e8ed385efd71288e583c381089ba2a4c1af0682f78196ab02deb68c95e501d2a0bac0a36e918095bd3287dd95b31e84d1c0850a81c5ead708ecc0dfdf08afe98fa102f9c09ff502e5a3858b01e2c0939357000601bb01ba9acf22a8dfff13beb5e70a9accf904f3c4c913000501bb01c0f56e95a722fed120b9e514ff970e000701bb01979302000601bb019520af220bd106001a01bb01dd0101000011d502000bd529cf09861e9980be98f3128f80a5a8c5089e8be2b5ab0685808cb89702dfaecbbcb901d2e8e0bdef6eb6efbef13298f8bfbf1e8efbbfd90a84febff308efc6959b08b2d9d5e502fac2878902e69df1f701e38e849f60000601bb01d2e3cb22b4c6bb13c58fc30a9e8e9d04f59cad02cabff57dec896e95a7238ad520b9e51586b326000701bb01989f02000601bb01a920af220bd506001a01bb01d4010005038c01c702000bdb29d509861ea8c4d2d6dd1298a99880eb08a2a9ffa3a506888dddaaf902e0e3aab6b701d3d599baa16eefd6bcff32b2e1bed11e9ebabf970a8a93bfdd08f48ea5b508b782bfcb02fc84e1e702e7d6959901e482edf15a000501d10147f7d18522c6a09513cf968d0c000501d101f7e08302cabff57eace76e95a7239cdb20b9e515919d16000701d10199f102000501d1013ac720af220bdb07001a01d101c6010200000208060d0518181717022b020312000a038c01ad02000be729e109861ec7ccfbd2b112aafafdb1b708aae6b8ff99068ea8ff90bd02e3cce8aab301d5ae8bb3856fe1a4b99b32e6b3bcf51ebdb8be930a94bdbfb108fd9ec5e908bfd4939702ff8a97a302eac6dbdd01e5ecc195018e81bba348c1abf922e9d3c913e3a3a109bbeaad04fce7af02cabff57faea36e95a723c0e720b9e515a6f10186000701bb019d9502000601bb018320af220be706001a01bb01ac01020000119302000bf329ed09861ee6d5a4ce8512bdcce2e28308b3a2f2db8d0694c4a0f68102e6b6a69eaf01d786fdabe970d2f2b5b7339a85bb991edcb6bd8f0a9ee7bf850986aee69d08c8a5e6e303828fccdf02edb7a2a101e7d694b969a794f764000501d1018d86fd03000901d10181eedb03000501d10180afdf6e95a723e4f320b9e515bcc50f000701d101a0b902000601d101bf20af220bf306001a01d10192010005038c0106110a260207010b0d301701010e0e000703a401118302000bfb29f509861efbb095a0bd12ca83a6ad8b08b8f5eec3850698d6b7b9d902e8a7a4ebd701d897c9a781719ed1889f33bcbc8fb11ef18abcb70aa5d8e9bd098cb9d19508ce86f3eb0384939b8702efacfbf901e8f1f6d169edfbdf5f000501bb01a4d3f503000901bb01859ea303000501bb018186876e95a723fcfb20b9e515cafd0f000701bb01a2d102000501bb013be720af220bfb07001901bb0111820102000010eb02000c872a8109861f9ab8be9c9112dcd58bddd708c1b2a89ef9069ef1d99f9d02eb90e2dfd301d9f0bb9fe572909f84bb33f08e8dd51f9088bbb30ab082e9910995c9f1c908d6d8c7b7038798d0c302f29dc2bd01eadbc9f56ad895fb65000501e801c887a903000901e8018aa5cf03000601e80187c36e95a724a18720b9e515e0d10e000701e801a5f502000601e801a320af220c8706001a01e801ea010200001b040419041429020201180210050201120712000000110a0201302d021306050a0801160201102c000a01bf010c8d2a8709861fa9fcd2d9fb12e5fdfeb5fd08c5d0c58cf306a1ffaa91ff02ecc5c1d9d101dadcf49c9772c98682c93489f78ce71f9fc7baf10ab597e8fb099a9281e308db81b19d0388dbaba102f3d5e5df01ebd0b3c76b8da38942a2e8bb23d9e1831289bfb309bbeaad058ce9a502cabff50182c8a16e95a724b38d20b9e515ebbb0d94e706bee103a7c701e2c976d73cc120af220c8d0ae50a9b0983038101e701a5694d372321150f0b070503011310df010101b500310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xfaf0200050601a70100050601a3020100000f9f02481811040307011c0902011825070201010112050200000eff2100051f01fb021d0403044411031a0213051001080e050ef9020300000ef71a00050601eb0100050601dd0100050601db0100050601cf0100050601c50100050601bf0100050601b70100050601b101000506019d010005060197010005060193020100000e9102010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block75 (.nil))
      36 201 0x118502080501080e2d1d0118170d020a010e0511831500054901ed0100051c01e102221a0e0a11071106151c03030f040e1100054501d90100050601cf0100050601bf0100050601b90100053301ab02100530041434031718020a0510a90203000010a302150101010a0e070f01310409040304011005020000108b0201000010853400050601fb0100051f01f90218041815032108190611050b0e020e050ff7020300000ff11a00050601e90100050601e50100050601db020100000fcd02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1381,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block76 (.nil))
      36 181 0x13b702010000138d02030203021811070e041c02150201180d0b011b0005620113810200050601fb0100050601ef0100050601df0100050601c90100050601bf0100050601b90100050601a902010000128b0700050601f30100050601ef0100050601e50100052001e1020c0633060118170114041106010d04020204120502000011d71b00050601c90201000011af0212030403184302021405090f16010101100511ad02030000119502012400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1381,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xfb10200050601a70100050601a3020100000f9f020f050a020c0c30182907090705040e050200000eff1d00052101fb02060501010c241107172a1a010101010210050ef91600054901f90100050601eb0100050601dd0100050601db0100050601cf0100050601c50100050601bf0100052501b90218233602010101010112060d080101011007010114050eb7020300000eb120000506019f010005060197010005060193020100000e9102010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1381,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block78 (.nil))
      36 274 0x1185021203031f11180d04020431020a090301100511831700053901ed0100053901e102190219161411060105010b0b02180907081300077301db021f2e03180b0a01022a060a0b02020e0510d91400052301cf0100052301c10217010d0a0118180f0204010101300a060801120510bf1800051d01b90100053701ab020c070303122f1424170e0b010c0510a90203000010a3020b0b03021603182c031921070104010101011205020000108d0201000010853800050601fb0100052101f902110402153004130202200e0313021000052d01f70100052d01f30100050601e90100050601e5020100000fdd020514180c0c1602160101230d0a0b030110050fdb020300000fcd02012400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1381,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block79 (.nil))
      36 177 0x13b702010000138d021c1818170e040401010118040d04050707030204140502000013812400050601fb0100050601f10100050601df0100050601c90100050601bf0100050601b90100050601a902010000128b0700050601f30100050601ef0100050601e50100051a01e1020f281602070a072f0a030c010c0502000011d71500050601c90201000011af021f011230060b0b020b0d18020e070101100511ad02030000119502012400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block74 (.cons rankEight1155Head1307component_02Block77 (.cons rankEight1155Head1307component_02Block80 (.nil))))
      22 1832 0xa0a0113d7020104000703b0010af728f109861ca5d4d2d0a110fcffcb96c70c9091feebc507dbdcf3d08905d4aac3dced02c99efbf08301c5c5e3f6b567bcf7b1eb2f84b6a2a51c9ca0c7e309b48aeda108a886ecd907ef84dca702e2d7cef302cfd6f48d01d4e7e2c5018feeb1e146f7f697209f9eb913acabef0a9190f1068d9bdb02e1e1d975f5f36fcd8d62cfe520eff720b9e513dce108fbcf06bee102fec50195000501c40136d31ed1240af707001a01c401d30101000013b502000b8128fb09861cbfc69fb7a7118cc3dfd4b10c9b9e8dbca307e2e4ceb1ff05d9c19ff1bb02cbcc9a90d501c6fac2f0b3689bcdd9ad2fafbacbc31cb689c6f509bcd8c2a708afd4b2af07f69e8cd102e59c90e502d28a849b01d6aabda30190f281e747b8e9e120bcdecf13be85c90a9ab3d70692e6bd02e4a5af76e1e570b39b63aa83218e8120b9e513eee70983e906bee10381a3019e000601ef01851ed1240b8106001a01ef01b4010200000404011701267409041924010b010e000000060c040203181304012c0301170c0d150301122a000a0c91010b8f298909861ce3e5a4c7c911a2a395f7df0caae2a1fa8d07ecd5e787f105e0e187a7f502cef1f7d7fb01c8f7c7e7fd69a093aaa32febda9eed1cda9cc5db09c8deecc908baa7adc10880a883bf02e8e2b9eb02d5b8819501d8bb898d0192aaa5894893d8af20e685a113d6e9c70aa7b199069acf9302e7eac177f8eb71c29564a8ad21b88f20b9e5148889098fa706bee103858d0195000601c401cb1ed1240b8f06001901c4011389020005098801ff02000b93298d09861cee92dcf0e511a8beb7dda30caf9aa7e79907efbfa4fbed05e2ea92c9e102cfeab6fecf01c9bfede5c969c682d3d72ffcf5c8f91ce4c6c5af09cc97c1e508bdace2fd088398ca8302e9e4a0ff02d6b2ee8101d988fa990192def8a548add3b320f1ebdd13ddf3eb0aab8bf5069ced8702e8ebfd78a3ff71eb8164ccb921c49320b9e5148fa50992cb0192000501c4019901000601c401df1ed1240b9306001a01c401fe01000501c401f902000b95298f09861cf3a9b985b311abcc88d0850cb1b6aadddf07f0f483f5eb05e3eed89ad702d0a6d6d1f901c9e480e4af69d8faa8b13085c39dff1ce9dbc59909cdf3ecb308beefbddb0884d0eda502eaa594c902d6f0a4b701d9aff2df0192f9a1f348bad0f520f7defb13e1b8fd0aacf9a3069dfc8102e9acdb78b9c971ffb764debf21ca9520b9e51492f309949d06bee10386df01e2c970a937e91ed1240b9501a4001a01c101f801000501c101ed02000b99299309861cfdd6f1aecf11b1e7aab5c90cb5eeb0caeb07f3ddc1e9e705e5f7e3bcc302d19f95f8cd01caaca6e1fb69fee9d1e53096dec88b1cf485c4ed09d1acc1cf08c1f4f3970887c1b3e902eba6fbdd02d7eb91a301d9fde3eb60000601c101d4cbf92183c5b713e8c3a109e9bb8104dbf7d102d6f8e978e4dd6e95a721d69920b9e5149a8f0d94e706de850387eb01eb8d76d737fd1ed1230b993b001a01c101ec01000501c101dd02000b9f299909861d8d9b85ecb911bb909d8def0cbcc2b9aebd07f7fbded7e105e985b4afa502d2d3f4f2cb01cb98dfdead6ab7d0cff330b0c7c79d1d83c4c4ab09d6c1c1b908c6bd83b1088bea9dcf02ece9d6bb02d9a3b4c501daf2cdbd60000502fe0148fbc4bf21959f9113f392d709eedcf704debba702d8b0cf79a5bb6e95a721e89f20b9e514a4f90d94e706e1d30389bd01ec8b76d7389b1ed1230b9f3c001a01c001dc0102000012c702000ba729a109861da1f5f6bef111c7c6e0d8f70cc5b2c588d507fdcedabfd905ed97caf2fd02d4c4f3bff301cca9abd9c56b83afa2db30d2fe9bb51d9898c3d309ddb2ebf108ccc7eea90891cbaad702eeeda4e302db998e9d01dc8eafd56486c49b45b89cb921acec8912f887e109f5dfbf04e1eaef02cabff579fbe36e95a72280a720b9e514b3b10d94e706e6bb038bd501edb376d738c31ed1230ba701a6001a01be01c601000502ff010bab29a509861daca3aee88d11cde282bebb0cc9eacaf5e10880b898b3d505efa0d694e902d5bdb2e6c701ccf1d1d7916ba99ecc8f30e499c5c11da2c2c3a709e0ebc18d08cfcda3e50894bbf19b02efef8bf702dc93fb8901dcdca0e15d000601c101d0e5b521b8d2c512fee1bd09f9a0e304e3c2d313000501c101a6f76e95a7228cab20b9e514bacd0d94e706e8ef038ce101ee8776d738d71ed1230bab23001a01c101bb0101000012b702000bad29a709861db1ba8afcdb11d0efd3b19d0ccc86cdeca70881ecf7add305f0a59be5df02d5f9d2b9f101cd95e4d5f76bbc96a0e930ece79ac71da7d7c39109e2c7ebdb08d18ffec30895f494bd02f0afffc102dcd1b1bf01dd8399a7018e81bba345dd89f321bec5e313828eab09fb81b504e4aec502cabff57abcc16e95a72292ad20b9e514be9b0d94e706bee1038da701e2c976d738e11ed1230bad0ae50a9b0983038101e701a5694d372321150f0b070503011312b6010201c400290101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2038 0xf8902000da12b93098614bccca4aae909a79784f0c706e9c48c8ea3038d87d6faed01ee9e9ac9db7ce594828538dcc3a3eb2284a8af8d0bac8dbaaf0a839db5f709c5c5e2f103abdf91fd039797a0fb0280d2d7cb55000a01b301828ed103000a01b30186f102000601b3019afd77d0e327f0a120a1dd17f6c70e000701b301d001000601b30142a52097210da107001a01b3018801000604a701a32b95098614bfd7ceb1fb09a8cadde89506eac7efbba9038dc3c9f88701eec292e1d17cf7fdd1cf38e58ac8812289b9c4e70bade8c1cd0a84df80a509c6fe869303ac9fd5b70397d4d7b10280f9b3a150000a01c40187d9b303000901c401c7f29303000501c4018eb0b777e2e927f6a320a1dd17fa950f000701c401b68302000901c401210da303001901c4010f850101000034260804090b01023a0604060c1300070791010ef902000dad2b9f098609afcd9abe9b06efdae09cc7038fef88ea8901eff5ebd99f7dd68ddfc1398feefcef22a38fb1a90bb6afe5e30a8ca6f48b09ce97b6bd03aee2a6d9039a87e7bf0282bafdcf4f000a01b001a3cf9d03000901b001a9d4bb03000501b0018f9bd978bd872894ad20a1dd188c9b0f000701b001b8cd02000b01b001ad01001a01b001f8010200000eeb02000db92bab098609b883b08bef06f5f1b4aaeb0392d6bad9a501f1cdbce8e37ec787bcfd39c39ad5f322c1f6b3c50bc0d291970a95b0b29f09d6e98a8903b1e5bbb5039cf8ae830284a3a3d354000a01ad01c58fe903000901ad01aeb98f03000601ad019cb579a9ab28b8b920a1dd18a1ef0e000701ad01bbd902000b01ad01b901001a01ad01ea010006078201bb2bad098609b9b78983bd06f6f597d7f1039392add6bf01f1f1b580d97ed9f18cc739cbe1fa8922c787c99f0bc2ad98b50a96f1fccd09d8a1adab03b2a5feef039db5e4b90284c9ffa94a000a01ad01cadacb03000901ad01af9f9d03000501ad0190b1ef79bbb128bebb20a1dd18a5bd0f000701ad01bc9b02000b01ad01bb01001a01ad01e70100060b8401c52bb7098609c0b9c5d9c306fc8888b98f0395bdecc8c101f3a58df8a77fb8819ab939f6c6aef722e0ddb5e10bcaf4bccb0a9eb9f0b309dfbaddd503b4e8d091039fe8f4c702868bc9d7018d9894eb41f1d6c325e6d0b557000801b00105b39de304000601b0019d917a95cf28dcc520a1dd18b7c30e000701ad01bee502000901ad01200dc503001a01ad01db01000505cc01d302000dcd2bbf098609c688a9b7fb07809795eda70397adb8bda901f4b4eed7ff018083a7d8e13a98e3bfcf22f5a28cc90bd1e0d9c30aa4c099eb09e59beadd03b6eaddf903a1dece9f01fad2aef977d7a5a153000501d001e798ff03001101d00191f2f95c91d128f4cd18c5fb0c000701d001c0ed02000901d0011f0dcd03001a01d001d201020000070e0103010513183016080f1b010e0000000103010c010c4301020218180c0705011028000b06e601d32bc509860783a2bff4b90398e191b4f701f5a0d79fe10180bbe4c7bf3ab2b9ac912384d5cdd70bd6f1ef9d0aa984f8f509e9c4d4c303b8aca8a703a396f1c101fbc0f7a7788c8aff41f1d6c323f6fee151001201ab01b3a75c91d12986d318d0e50b000701ab01c2b302000b01ab01d301001a01ab01cb01010000010700810ec502000dd92bcb09860786ade9fbcb039a94eaacc501f68cbfe7c30180f4a1b69d3acc8f98d32394898ee50bdc8384f70aadc9d7ff09ededbea903b9edf2d503a4cf94e301fcafbfd578c0f0dd57000501a40186e4c303001101a40192f3d55c91d12998d918dbcf0c000701a401c3f902000b01a401d901001a01a401c401000602c501df2bd109860789b99482dd039bc8c3a49301f6f8a8afa50181acdea4fb3ae5e5859523a3bccff30be1949ad10ab28eb78909f296a88f03bbafbd8303a687b88501fd9e888378f5d6bb49000501a10196caa503001101a10193b4835c91d129aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101bd010100000eab02000df12be30986039fe3ce8afd01f9bbe286cb0182d694f1953bb2e6cadb23d1d7939d0bf0c7dbdf0abfdcd4a709ff90e5c103bff49c8d03aab0a1eb01ffe9e18d7a9487d54d0005019e01c5fbcb030011019e0194f58d5c91d129e0f11986f70c0007019e01ca9102000b019e01f101001a019e01aa01020000000df72be9098603a197a782cb01faa7cacead01838ed1dff33bccbcb79d23e18ad4ab0bf5d8f1b90ac4a1b3b10a83b9cfa703c1b5e6bb03abe8c58d0280d8a9bb7ac8edb34a000501cc01d5e1ad03001201cc01b5bb5c91d129f2f71991e10b000701cc01cbd702000901cc011d0df703001a01cc01a3010100001d0401010111071818050d04012b06030c041700050101011800000030061805190f0201120613070e090e14000a02b7010dfb2bed098601faefbafe990183b4a4ff873bddcaffc923ebacffdf0bf98efff50ac7a4c88d0a86aa95eb03c2b6edaf03ace3b1f90281a284af7aec86c73e0005019801e0a599030012019801e0af5c91d129fefb1998fd0b0007019801ccdb02000b019801fb01001a0198019f0100050198010dfd2bef098601fb93b3968f0183c78eced13be692a3df23f0be95b90bfaea87930ac8e692bb0a87e2b98d03c2f7b0e903ada0e8af0281c6f1e97afdd39141f1d6c324e5c78f11fc8bfb09b4e7e504a3d28b02c8caed0195f5e95c91d12a84fd199ccb0d94e706b9f903cd9d01e1a175ff35d120971c0dfd0add0a9b0983038101e701a5694d372321150f0b07050301130e9d0101019500330101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block82 (.nil))
      24 1938 0xcc92abb098620ad95db918713b4d9e9f0d108e9b4bbe1df06bc9df8d09b02f8bc93f5f501e1f0f2ad9376a8ecd4cd35e482eca320a2b4f4950ae0e6fc8709c0d7ee8f098699d3990395c7fa85038288c6b301f3ab96836ecde78d5c000501b201efa2af03000901b201a2979903000501b20186eb8571b6db25e7c920a1dd16d7df0f000701b201b7fb02000501b2013eed2097220cc907001a01b201870100050fe2010ccd2abf098613baf0bdfef508ec9bedd0fb06bea5bfaaa702f9b3f9f0a901e2b8e2dcff76cebff3e135f591b4cf20acd79fc90ae49d8ac309c3db82eb09898a99dd0396c980f9038383b39f01f3f8cdaf6ef180a15500050eb001fb808b03000901dc01a3eddd03000601dc0195f971dae725f3cd20a1dd16defb0e000701dc01b98702000601dc01812097210ccd06001901dc011081010100000a08180a1418180513150303090d0e0000001004011614062e17110a0c020a25000d04f401d32ac5098613c492bc94ab08f0b6f8b7e506c1b0e9b1b902fae7d2e7f701e3a4cba4e17786fce2bf368ee7a19120bc8ae0d70ae9aea09d09c89fe1f5098db383c303988acba70384bbd6c101f4ece0b16fa5e5ff54000501b5018cccd503000901b501a6afc303000601b501d6a77290f92685d320a1dd16e9e50e000701b501bad902000601b5019f2097210cd306001a01b501f701000504f501f502000cd52ac7098613c79de69bbd08f1ead1afb306c2b4ccdebf02fba3c5e59101e3c8c3bcd77799e6b2893697aec5a720c19bf6b10aeb89a7bb09c9e1aca3098eeba6e50398cb8ee10384f98cf701f593bc876fb7b2c958000501e10192bbc303000901e101a79ae503000501e10187ebe172a2ff268bd520a1dd16edb30f000701e101bb9f02000601e101a92097210cd506001a01e101f40102000013022a03032a0402021906120c030103050112000000010103271408170101011818170229000c01df01db2acd098613d0bfe4b0f308f685dc969d06c5bff6e5d102fcd79edcdf01e4b4ac84b977d2a3a0e736b184b1e920d0cfb7bf0af09abd9509cea68bad09939490cb039a8cd98f0386b1b09901f687cf8950000a01df01a48802000a09be01a9dccb03000501df0188ac8f72d991269ddb20a1dd16f89d0f000701df01bcf102000601df01c72097210cdb06001a01df01eb010100001204030e0a100c0d160301040133090d10000000400304144108021a110a120102010e28000b039901e52ad7098613dff8b6d4cd08fd8898eca306cad2e7c6ef02ff82ddcee101e5e884fc8778b0b3aed936dbe8e6d720eaa5a4810af8e1e1ab09d5edff93099aadc0f5039ccfaab10388e4c0a701f7c999b750000a01b601c1b2b303000901b601adf4f503000501b6018997b173b3af26bbe520a1dd178aa30f000701b601bfcf02000501b6013ff92097210ce507001a01b601db010005039901bf02000cf92aeb098613fee9db9c81098b8d9298af06d4f8c989ab0383d9dbb2e501e8cfb6eba379ecd3cabd37b1b1d0b3219dd0fd850b89f0a9d709e4fde6df09a8e0a1c903a1d4ccf5038dcae0c301faccae9354000901e30125fc86ff04000901e301b6a5c903000501e3018aedf574e7eb26f7f920a1dd17aeaf0f000701e301c58b02000601e301dd2097210cf906001a01e301be0102000017030e212e1b0c0c06010e040c000000090d03050315182c0102010b0d150201030f01020202162c000a04c6010cff2af1098614888bd9b1b7098fa89cff9906d883f390bd03858db4aab301e9bb9fb3857aa590b99b37cb87bcf521ad84be930b8f81bfb109e9c2c5e909ad898baf03a39697a3038f8383e501fbc0c19551000a01b6018dd3c903000901b601b8e7af03000601b601aea3759dfd2789ff20a1dd17b9990e000701b601c6dd02000501b60140fb2097210cff07001a01b601b5010100000fb102000d832af50986148ea2adbfdb09928fceeeb506da8bb9eac90386859aa4e701ea838fe2f17acae3d8af37dc9685a121b7a6e9c70b92b7cded09ecc5dac509aff9d1f303a4979e97038ffdf0d101fc8df8c15a000a01b30199b1a503000901b301babdf303000601b301d99775c28927968320a1dd17c0b50e000701b301c7e902000601b3018f2097210d8306001a01b301b001020000000d852af709861491add7c6ed0993c3a7e68306db8f9d97cf0386c18da28101eaa787fae77addcda7f937e4dda9b721bcb7ffa10b9492d58b09ee87a4f309b1b1f59503a4d7e1d10390bba78701fcb4d49757000901dd01269fa09304000901dd01bba99503000501dd018beed175d48f279c8520a1dd17c4830f000701dd01c8af02000501dd0141992097210d8507001a01dd01ad0101000001341809060404010f20070609040e0000000f0105183b0d5e021206182820010e26000a01ba010d9d2b8f098614b6b5d09cc509a4afd381ab06e7bcc5b497038c8ff180b901edd6aa99ef7cbfc0e2f138cbb4dbbf21fa8683d90ba8d7abf30a809aa19b09c2d59cad03aade8b8903969cb48f028085a09f018d9894eb41f1d6c324f6f98d11fc8bfb09b4e7e505c5b0ad02c8caed018df08977acd727e49d20a1dd17efab0d94e706b9f903cef701e1a175ff42912097210d9d0add0a9b0983038101e701a5694d372321150f0b07050301130f8d010101b000270101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block83 (.nil))
      28 2280 0xbf329e509861ecfe9eabbfd12aff2d9bdcb08ad85cbcac5068ffbc8bf9902e4acc3ee9701d5e7c2a8c16fffaef6df32f489d8f11ec5d2cef70a979bc4fd08ffd3f0d508c8a5e6e302fff1a5c702edb7a2a101e6aab09168d98a9f41f1d6c322f383b564000801ba0104fe92e302c8caed7fd0c76dc3cf23e4f320a1dd15bcc517000701bb01a0b902000601bb01bf2097220bf306001a01bb01a701010000119702000bfb29ed09861ee4b5adc0f512bca081da9308b2d4afa8fd06948ad5f3b102e69c8fe2ff01d6f7a3889970cad5b5873396a6e9c91eda97a5df0a9e87e1f50985da9a8d08ce86f3eb0381f3b3af02efacfbf901e7c59ee9699fbcc764000501bb018abeed03000901bb0181bfeb03000501bb0180a6af6dc3cf23fcfb20a1dd15cafd0f000701bb01a2d102000501bb013be72097220bfb07001901bb01119602000501bb01ff02000c8729f909861f83a6d288a912cee3fe84ff08bb8ac4f6d1069aa1aa81d502e983c1d29b01d8cef497dd71bbcf92c333c9d2c2cd1ef8fea7fb0aa8aa8da9098ee3d8a108d6d8c7b70384f6c88b02f29dc2bd01e9adc4ed6a8988835e000501bb01add88103000901bb0186c3b703000601bb01a78b6dc3cf24a18720a1dd15e0d10e000701bb01a5f502000601bb01a32097220c8706001a01bb01fe01000501bb01f302000c8d29ff09861f92dfa4ac8312d885fc9ab508bfa5cfddbb069dacd488e702eab79ac9e901d9badcdfbf71f48c81a133e3a8af8f1f88b1e9890aadbba3830993a8b7ab08db81b19d0386b892b902f3d5e5df01eaa1d7ef6abdede15e000501bb01bfa4cb03000901bb0189859d03000501bb0181e7b96dc3cf24b38d20a1dd15ebbb0f000701bb01a7c702000601bb01c12097220c8d06001a01bb01f20100050cd201eb02000c912a8309861f9d8585eebf12de9cd0a8d908c28d81ccd7069fb49ae2f302ebaf80c49d01da82cd8fab7299dfa0b533f4b6f7bb1f92d494bd0ab0f1b1bf0996abcc8708ddf1f7e10387b999ad02f4d0d2cb01eaef8f9b6ae186f55e000501ea01cb82a703000901ea018adbe103000601ea0192ad6dc3cf24bf9120a1dd15f2d70e000701ea01a8d302000601ea01d52097220c9106001a01ea01ea010200000b1101311e100218051201020a05010102010102140000000a0508011818131403030219180e07042d000c06a401972a8909861facbdd8929912e7becebe8f08c6a88cb3c106a2bfc4ea8502ece2d9bbeb01daeeb5d78d72d29c8f93348e8ce3fd1fa287d5cb0ab682c799099af0ab9108e29ae1c70388fae3db02f688f5ed01ebe3a29d6b95ecd35a000501cf01dccef103000901cf018d9dc703000501cf0182d2db6df3c524d19720a1dd15fdc10f000701cf01aaa502000501cf013cf32097220c9707001a01cf01df010100000e070219462a0314040301020c12000807de01d102000c9f2a9109861fc1899b979112f3ebf6dad708cbf6f091f906a6ced29e9d02eed2a5b0d301dbfe96b6e5739dc2cdbb34b0a9f4d51fb6ccacb30abceee49109a0f6d4c908e7fbeecf038afcf1c302f7fecfc501ecfe90f56bdc9efb5e000501b801f48aa903000901b80190cacf03000601b801a8c36ebbdd24e99f20a1dd168bf90e000701b801acbd02000601b8019b2097220c9f06001a01b801d00100050999010ca32a9509861fcbaefcd9cd12fa82cae8fb08cedea2819506a8d698f8a902efca8bab8701dcc686e6d173c395eccf34c1b8bd811fc0eed7e70ac0a4f2cd09a3f9e9a508eaecb593038bfdf8b702f8f9bcb101edcbc8a16bffb88f41f1d6c323ffe88563000901bb0192a19303000501bb0183d3b76edfe924f5a320a1dd1693950f000701bb01adc902000601bb01af2097220ca306001a01bb01c90101000010bb02000cab2a9d09861fdffabfdec51386aff385c308d4ad85dfcd06ace5a6acc102f1b9d79fef01ddd5e7c6a9748ebcaaf734e3d5cdd91fd5b3aecf0ac7918fc509aa8092dd08f0cdc29b038e80869f02faef968901eee6b6f96cc5eab764000501e20197a3bd03000901e20195ce9b03000601e201a99f6fa881258dab20a1dd16a1cd0e000701e201afe102000601e201d72097220cab06001a01e201ba0102000006021816360e061305070e040c0000000a040202040c21121b02012f110303031026000a0683010caf2aa109861feaa0a1a181138cc6c793e708d794b7cee906aeeced86cd02f2b1bd9aa301de9dd7f69574b48fca8b34f4e496851fdfd5da830acac79e8109ad83a7b908f3be88df038f818d9302fbea82f501efb3eea56ce983cb5b000501b801a3819903000901b80197a4df03000501b80184d4936fcc8d2599af20a1dd16a8e90f000701b801b0ed02000501b8013deb2097220caf07001a01b801b301010000000cbd2aaf0986208ea4b6c9d313a295edc5e508e0fea6948b06b687a4c1f702f5d4e286d901e099a19dcf75b7f2f79135b0d7939f2083cdf1f90ad6c4d0d309b7ceaffb08fdc7ffcd0392c4e5a902ff97ffef01f1c2efff6de49bd161000501d101cc899b03000901d1019d93cd03000501d10185eaa970cab725c3bd20a1dd16c28b0f000701d101b4d702000601d101b12097220cbd06001a01d1019b010100000207121e1f08041918060f0201010e14000702fb01109502000cc12ab309862098ca988c8f13a8acc1d48908e3e5d883a706b88eeb9c8302f6ccc8818d01e0e191cdbb75ddc696a535c1e5dbcb208df09dad0ad9fadf8f09bad1c4d70980b8c6910393c5ec9d038092ecdb01f290a7ab6e87b4e55f000501bb01d7e6f703000901bb019eea9103000601bb01959d70eec325cfc120a1dd16c9a70e000701bb01b5e302000601bb01c52097220cc106001a01bb019401020000108b02000cc72ab9098620a882eaafe913b1cebfe9bf08e880e2ea9106bb9a95a39502f880a0f8db01e1ccfa959d769683858335dbbbc88d209da3debb0adf8bf4e909bf96a3e10984e1aff7039587b6cb0381cb8ffd01f384baad6ebc9ac341f1d6c324e9b3c111fc8bfb09b4e7e505a1abf702c8caed0186d5cb71a4d525e1c720a1dd16d4910d94e706b9f903b7b501e1a175ff3ee32097220cc70add0a9b0983038101e701a5694d372321150f0b0705030113108a010201be00350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block84 (.nil))
      21 2027 0x1a03012f0f190701012905010f0b0e0f000b0cd801ab299d09861d96c28f8fc511c0daefbcc30cc0c0f498f907fac0c9f8cd05eaf3cfe9c102d3c098d2ef01cbd9dbcba96ad9d4c5f730c083c2d91d8ce8c1cf09d9cdc0c508c99afbdd0894bbf19b02eddea99f02dc93fb8901dbb8cbf95c000601d90192eed3219fecbd13f9c18b09f9a0e304dffd9b13000501d901cc9f6dc3cf228cab20a1dd14bacd0d94e706e8ef038ce101ee8775ff38d72097230bab23001a01d901d3010100001f04163f020302020219180f040302011016000804d601cf02000bad299f09861d9bd4fff0e311c3e699c3d50cc2dba4c2cf07fbf4a2f09b05ebf7b396c702d3fc8bd08901cbfdd3e39f6aecbe95c130c8cae6ef1d91f9d7a909dba8c7e308cadcc68b0895f494bd02ee9eecd902dcd1b1bf01dbdfa7cf60000501c101499fe2c521a5dbab13fd83cd09fb81b504e0e8bd02c8caed79e1d96dc3cf2292ad20a1dd14be9b0d94e706ea89038da701eeb175ff38e12097230bad3c001a01c101ce0102000012bf02000bb329a509861dab8dd294bd11cd8897d98b0cc9aab5bfd108808fadd78505ef82dd9dd902d5afe4c7d701cce9bcab816ba4fb849f30e2a0d3b11da1ad98b709e0b9ddbd08cfa1a595089a9cfea302efe0b78702de89d4e101dcd3bad166000601b80181f7ad21b7a7f5138c94f50a80a3ab04e3aaa302c8caed7aa2876dc3cf22a4b320a1dd14c9850d94e706edd7038ef901efaf75ff38ff2097230bb33b001a01b801be010006038f01bf29b109861dc9fef6dbf111dfcc9483f70888c5c3a4d905f599b1abfd02d89796b6f301cec18dbac56c95f4e1db3195ccacb51dc0949ad309eadc88f108d8aae3a908a2eed1ef02f2e3cbe302e0fa9ba501debbe0d556000501d70146cbd2a121dac18913a0a2890a8ae79704e8adef02c8caed7ba2e36dc3cf22c8bf20a1dd14ded927000701d701929d02000601d701bb2097220bbf06001a01d7019f010005038f01040102010502121602165c14090118180e0a0114140007038901128702000bc929bb09861de3ddaac28711ef84e6a7d1088fc7fffadf05faaca28d9b02dac2d5a8f501cff4e6b2936cf484efcd31c0b0e1a31dd9ea879509f3a3ad8708dff2d78f08aa88829902f5a69d8502e3adabb301dffdab835b000601b8018988d721f7ebaf13b182af0b000501b801ecc69903000501b8018e856dc3cf22e6c920a1dd14f0df0e000701b80194fb02000601b801ed2097220bc906001a01b8018601020000000bcb29bd09861de8f09ba3a511f29090aee30890fbd8f2ad05fbb085baa102dafec8a68f01d098deca896d86eebf9731c8f885b91ddefb9cef09f4feb4a508e1b4a1bd08abc0a5bb02f5e6e0bf02e3eae1e901e0a486d95d000601d10195ad9521fdda9d13b4af9d0b000501d101edb1bb03000501d101a3bf6dc3cf22eccb20a1dd14f4ad0e000701d10195c102000501d10139f72097220bcb07001901d101128101010000060c0402092402021701174702010e15000804f301f902000bcf29c109861df395fce5e111f8a6e4bd870893e38ae1c905fdb7cc94ad02dbf6aea0c301d0e0cef9f56dacc1deab31da86cde51de99dc8a309f8b4c2e108e4b7b69908aeb0ebff02f6e7e7b302e4e5ced501e0f1be855a000601bc01adf6912289b7f913bb88f90b000601bc0187ff02000501bc01ceb36dc3cf22f8cf20a1dd14fbc90e000701bc0196cd02000601bc018b2097220bcf06001a01bc01f801000a04f301d129c309861df8a8edc6ff11fbb28ec499089596e3d99705febbafc1b302dcb2a19ddd01d184c791eb6dbfabadf531e2cdf1fb1deeaeddfd09fa8fc9ff08e5f980c708afe98fa102f7a8aaed02e5a3858b01e19899db56000601e401ba9acf228fa6e713beb5e70b000501e401eff3a102c8caed7ce3ed6dc3cf22fed120a1dd14ff9716000701e401979302000601e401952097220bd106001a01e401f3010100004305171234120913120704010c00000001040b120313012c051815030b01020702021228000a04cd010bd529c709861e82cecf89bb1281c8e2d2bd0897fe95c8b30680c2f69bbf02ddaa87989101d1ccb7c1d76de4fecd8931f3dcbaa71df8d189b109fdc5d8bb08e8fc95a308b2d9d5e502f8a9b1e102e69df1f701e1e5d18757000601d301d2e3cb229b84c313c58fc30b000501d301f1c9e503000501d3018ee16dc3cf238ad520a1dd1586b30e000701d301989f02000601d301a92097220bd506001a01d301e901010000140604052a01181812030317010e0a011016000702fb0111dd02000bdb29cd09861e9287a1ad95128aeae0e7f3089c99a0af9d0683cea0a2d102dedde08fdf01d2b8a089b96e9dbbbbe7328db2a6e91e8884cabf0a82d6ee9508edc0f4ad08b782bfcb02f9eafc8f02e7d6959901e2d9e489018d9894eb47f7d18522acd18d13cf968d6c000501bb01f48bcb02c8caed7dcf8f6dc3cf239cdb20a1dd15919d16000701bb0199f102000501bb013ac72097220bdb07001a01bb01dc0102000001070081000be729d909861eb0f8c5f4c9129daedd92df08a4cfb5fcf10689e4f4b0f502e1c591fefb01d48ff198fd6f8eb599a332c0ddffed1ea6ebccdb0a8cf999c908f6cab2c108bfd4939702fcee90eb02eac6dbdd01e4c28a8d67efbee341f1d6c322cfeaa111fc8bfb09b4e7e504f98f9702c8caed7ecfeb6dc3cf23c0e720a1dd15a6f10d94e706b9f9039d9501e1a175ff3b832097220be70add0a9b0983038101e701a5694d372321150f0b070503011311c1010101be00270101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0xfc10200051e01b70206020104010f0a160673311213070302101300052801b30100050601af01000522018f021501010a0c1a011404130202013005070504030114050200000f8b020100000f872300052501fb020908030331100810010202032903040c0308010114050ef91a00054b01eb0100050601e90100050601dd0100050601d50100053901cd022004041319042504131d030d0a020e1100054701c7021207180f122005010115170103100601010112050ec5020300000ebf1e00050601ad0100050601a5020100000ea102261121070104031813040c010104070110050200000e9f02012100430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block86 (.nil))
      36 256 0x11990201000011810800050601f50100050601ed0100053d01e10205040110061a2e010512270a01010e1100054701d302010203020301010101181105021761112d0a11040103160510d11c00054d01cb0100050601bd0100052001b502070f0504150315031104330a0201010901011205020000109d1b0005270197021f040116020f040518090805010130021201010101011605109502030000108d2200050601890201000010830700051e01f9021409033418180b0b0217010903010408101300051c01f7020100000fed0223010e0a0a0d101a05012d07090d0e050200000fdd02010301321809081f0e060102010d0b011005023100470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block87 (.nil))
      36 307 0x13d10200052201a7021a0703180f070210060215021603180d010307011405020000139b1d0005060195020100001389021a03071e281a1503180d050102010201100502000012f71f00055701e10211191332240e0102110201010e00055d01df0100051d01d7020f091603141c110612071811020201010101120512d51800051b01d102090a04030c0c181815030b1e040f0508100512cf1600052501c10100050601a3020100001289021a0405191823012b1312010201010e0512870203000012852000055f01fb0202083601090e611830190a0511f91000051501f702290502170121310d01010a0511f51000052f01ed020101041b542d0103040202040c0502000011df020a0b05021817230b0311031b0f030404100511dd0203000011c30201000011a902013800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1373,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0xfc10200051e01b9020d04071822021d040329100304060102101300052601b30100050601af01000520018f021801011008060d05180d040718180907010814000559010f8b020100000f870800052101fb021705381014020119040d0501040d080110050ef91600054d01ed0100050601e90100050601dd0100050601d50100053b01cd021311372301012d0201090106030101010102121500054901c7020605010118041301181305300d06020410050ec5020300000ebf1c00050601ad0100050601a5020100000ea10215040403181c2c1404110402010903040302030114050200000e9f02012500430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1373,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block89 (.nil))
      36 260 0x11990201000011810800050601f50100050601ed0100053b01e302190601181811120b01012a0401070310101300054701d302140301020e0a18180b060502111e030e0702120510d11800054f01cb0100050601bd0100052401b7020204040005280117010c0c64040f010a0e1701090d031605020000109f160005250197024818180d01030202020118110a0a0403020101011405109502030000108d20000506018b0201000010830700052001f902640d051a140418182b0507020b0101010101121500051c01f7020100000fed0216071b17200f0117020c0c090a060e050200000fdf020b0603010314042d03040f3e0701050101011205023300470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1373,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block90 (.nil))
      36 351 0x13d30200051e01a7021504012a051b110616100b090a0202021200052401139b020005060195020100001389020402110106180246420501300a0c0217000601dd0112f90218072e0d0e1503151b1302010f00051901f70100051901e1021504150428101230020f030201020e0512df1400051901d7020304460c070202030a0d01131d010e0512d51400051b01d1020c0201011801131b62171808130e0504100512cf1600052101c10100050601a3020100001289022711121c4901030b07040a0512870203000012850201000011fb02190a1e07010e0a110202022e03020f050201120511f93900051b01f7020a0804021204021107181816240b0301100511f51600053301ed021a060a081e0a0d0e0407181a07030c01100502000011df0224100b0b1a170116021802040b010601100511dd2e00051901c50214241107110718081014030118010e0511c30203000011ab02011c00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block85 (.cons rankEight1155Head1307component_02Block88 (.nil)))
      22 1757 0x14af0201000013f302140301481203031206090f0d09010101100513ef02031f000a05950114ad02000ae528d709861be2ada4c4ab10d4ceafc2cd0bf3a5d8e6b707c9afa19ea305c6efbac0ef03fbe1f2f7bd02c38fe0b4e101c1efed868765c6e3e4d92e94c4d0d71bd98fca81099ddac3ab0894a3d19307e28a9ef502dc8bf0b102cbae8aa701d0edc3b7018e81bba345cf96bd1fd2c4b312fea98509f9839b0683959102db989373ddb16e95a761adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c970a935f91ed1250ae501ab001901da0114ac010200000e3802150201180a0b03030907060e15000703b20113ef02000af728e909861c90d79bafb910f0b4aa82ef0c87938bddbd07d680c1d2e105d091b8d6a502c7aaeb9bcb01c4b3a6ddad66f09ab0f32ee1c6969d1c87aa8dab09ad8e84b908a1f1eeb107ef84dca702e0d0cfbb02cfd6f48d01d3c9fcbd018feeb1e146c3a9bf2087aa91139dffd70a89cf89068d9bdb02dfdbb1759ebb6fcd8d62cfe520eff720a1dd13dce108fbcf06b9f902fec50199000501c40136d31ed1240af707001a01c401ee0102000013cf02000b8128f309861caab5cf95cf10ffecfca6c90c9296fdadeb07dd82fea8e705d5a4a9b7c302c9d6aa8dcd01c5e6ffd4fb67ceaabee52f8caacb8b1ca0fff9ed09b5d5a8cf08a9b9e29707f69e8cd102e393a0dd02d28a849b01d58bc6eb0190f281e74783ecf920a4d4b713afcca10a92eaff0692e6bd02e29d977689dd70b39b63aa83218e8120a1dd13eee70983e906b9f90381a301e1a170a937851ed1240b8101aa001a01ea01ce0102000002161b0118040f02031602170d0106020301120000001103011816560502051305010c28000b04e4018f298109861cceb9e4bea11195bca2d8c70ca1cfcfd1c507e6ececee8905dcbee0f2ed02ccf9cefa8301c7e2c8fcb568d28debeb2fc89dc8a51cc4f891e309c1d2dba108b484ead90880a883bf02e6d6f8f302d5b8819501d79ac8c55c000601be01de989720cddcb913c89def09e0d7e704d49fbf02d4c6bf779ff36dc3cf21b88f20a1dd1488890d94e706d88303858d01e9bb75ff37cb1ed1230b8f3b001a01be01a301000601be0193298509861cd8dfc680dd119bd2f6e6eb0ca684b0a4f107e9d49edda505dec6a7ccf902cdf1b4f4b701c8aab9aca168f7e18aff2fd9ac90d11ccf9abd9709c588e9dd08b787ffb5088398ca8302e7d7ffe702d6b2ee8101d7e7fff15c000501be0147f7fffb20d9ba9513cfa2f309e4998b04d5f68302d5c18377cae76dc3cf21c49320a1dd148fa50d94e706dab703869901ea8f75ff37df1ed1230b933c001a01be019701010000000b95298709861cddf2b6e1fb119edea0edfd0ca89ee0cec707eb87f7d4f305dfca8af9ff02ceada7f1d101c8ceb1c497698acadac92fe1f3b4e71cd4abd2f109c6e3f0fb08b8c9c9e30884d0eda502e898c3a102d6f0a4b701d88edbc763000601e80184f3ed20dfa98313d2e5b509e5f9dd04d6e1a502c8caed77e0a16dc3cf21ca9520a1dd1492f30d94e706dbd10386df01eab975ff37e91ed1230b953b001a01e8019101010000022e1d0b0b2d03020d0803010c000000090c04050f391502010b0d03151503011026000a04e2010b99298b09861ce89898a4b711a4f4f4fca10cacd3c1a1f307edefa9c48f05e1d1d1d48b02cfa58dec8501c996a1f48369b09df9dd2ff381fd931cdecdfea509ca99ffb708bbccdebf0887c1b3e902e999ca9502d7eb91a301d8dc92f35d000601c5019edbd120eb86df13d9eab909e9bb8104d8b7e913000501c5018b956dc3cf21d69920a1dd149a8f0d94e706de850387eb01eb8d75ff37fd1ed1230b9923001901c5011385010100000107008112f502000b9f299109861cf7d0eac89111ae96f391d70cb3a2d29ef507f28ab4aaf905e4dcfbdb9d02d0d8e6e3d301ca828abbe569e8dae8bb308cd7e9d51cee81bfb309cfab959108c091bdc9088bea9dcf02eadb94c302d9a3b4c501d9d0a5f5018d9894eb48c5b7a720fcd3a913e4b1ff09eedcf704daf9cf02c8caed78cbc36dc3cf21e89f20a1dd14a4f90d94e706e1d30389bd01ec8b75ff389b1ed1230b9f01ac001a01d801f4010200001b030b0d17181204021918020a0702041016000701c50112df02000ba7299909861d8c9cadcd8911bac49bae9f0cbc8c93c5cd07f7d99889b105e8ec898fb502d2c8b2d8bb01cb91eb9bbd6ab481a6e330aef4faad1d82c6969b09d697b28908c697e7810891cbaad702ecdda2ab02db998e9d01daeb94cd63bcaca345b89cb921948ee112f887e109b4e7e504dea6d702c8caed79a1ab6680f52280a720a1dd14b3b109a2ff06b9f9038bd501e1a175ff38c31ed1230ba70add0a9b0983038101e701a5694d372321150f0b070503011312de010201be00250101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_02Block93 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_02Block81 (.cons rankEight1155Head1307component_02Block71 (.cons rankEight1155Head1307component_02Block61 (.cons rankEight1155Head1307component_02Block51 (.cons rankEight1155Head1307component_02Block41 (.cons (rankEight1155Head1307component_02Block31 hcut01) (.cons rankEight1155Head1307component_02Block30 (.cons rankEight1155Head1307component_02Block29 (.cons rankEight1155Head1307component_02Block92 (.cons rankEight1155Head1307component_02Block91 (.nil)))))))))))
      34 138 0x14b10201000013f3020b01022208050116021302320a070801100513ef02031f000c6a0111eb02121e0807110a2102151b0d0c02010e0511e91500052301db0100050601c70100051d01bf020131010d02100a020230011b0c0511bd0203000011b91800050601ab0201000011910700050601fb0100050601f70201000010ed02010900410101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1307component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1307component_02Block93 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H2_R2_H2_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1307,1,false)] 1449 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1307,1,false)] 1369 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1307component_02_closed hcut01)
