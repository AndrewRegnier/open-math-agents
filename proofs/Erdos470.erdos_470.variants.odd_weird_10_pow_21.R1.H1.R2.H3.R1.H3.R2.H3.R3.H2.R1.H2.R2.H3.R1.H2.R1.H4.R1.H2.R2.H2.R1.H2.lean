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
  private theorem rankEight1155Head1307component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      9 456 0xa12010902e501ff020100000cf907000802df010601a9010cff02000cd52cbd098603bf9de5d7df028cabbd81b9018cc7c4c3e73ff1fc9ee926aae492bf0ce3cc86950ba5b0ccad098eeba6e503e1e5c48f0384f98cf702a189dc890183b2fba74de582cb29a5faef159bc6c30b8eb79d0586c7d30383f7e501a0978f72a2ff268bd52685d316edb371000701a001bb9f02000601a001a91ed11e0cd506001a01a001fe0102000001070081000cdb2cc30986028daace9bb7018d8a90cba940909ee88726bcf8f1d10ce9d2fb9b0baaddb28330000601ba01e3c9e68104000701ba0192d6e70183f19be908000501ba01b9c3a103001201ba01e38102000701ba0185d302001901ba01d301001801ba01f701000801ba010a0a01070b01f70202000801a0010cdb2cc50986028dd599b5d1018da0b7fdcf409ab0dc8126c383d0e70cebd6c5cd0bacc2e4a509939490cb03e496a1b70386b1b09902a2c0c7a1018486898f4e89f08529c08a9715a5cd8d0b93d9930588f9fd0385afcb01a0fcb772d991269ddb268bd516f89d0d94e706929f03bcf101d6b770a93fc71ed11d0cdb0cd50a9b0983038101e701a5694d372321150f0b07050301130cf501010199000f0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 678 0xd3b018b0100052f018502080707020e0b1038070e03100810080110050d83020318001026010d9302000506018d0202000602e4010100000d83020107001105ac010ccd2cab098607cd819383ab03baa3b798e50289aeedf5a3018b809580bd3f97acbab325f4b4a3850cd1bc8bd70b95aeb8df09898a99dd03dcba92f5038383b39f029defd8930181f8cafd4db3f0d328ebb195158e938b0b87b4d50583af9b038282dd019eb3f571dae725f3cd25e7c916defb0aab9506929f03b9877c000601a201811ed11f0ccd06001a01a2019101010000000cd32cb1098603bbf681d6bb028aad9acdbd018bc2acb4e33fb5b78cad2686bad49b0cd7be9c890b9ad78181098db383c303de9d80ab0384bbd6c1029ef7e6cd0182b6baa34dd8de8d28feea8b159899d50b8cd6cb0585e1c50383bac3019effab7290f92685d325e7c916e9e573000701a501bad902000601a5019f1ed11e0cd306001a01a5018b010100000d8902000cd52cb3098603bcbc9ac0ad028ad7a9c09b018bd8b49bc53fbfbad2ab268cbce4cd0cd9bef6ef0b9cb9eeb7098eeba6e503dee8cfbd0384f98cf7029fa5968b0182cb8a854de582cb2985a7dd159bc6c30b8eb79d0586c7d30383f7e5019f98bd72a2ff268bd525e7c916edb376000701a901bb9f02000601a901a91ed11e0cd506001a01a9018801000801a9010d8302000cdb2cb9098603be8ee4fe83028bd5d698b5018c9acbcfeb3fddc5a4a5269ec395e30cdfc187a10ba1e2b6d909939490cb03e0cbbcf30386b1b09902a0ada4c5018388f9ab4e89f0852998e0d315a5cd8d0b93d9930588f9fd0385afcb019fe3f372d991269ddb25e7c916f89d0d94e706929f03bcf101d6b770a93fc71ed11e0cdb0cc90a9b0983038101e701a5694d372321150f0b07050301130d82010200000107008101a900110101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 972 0x1951018702120403080f01071910110202020118250406010114050d8502031c001e38010506019501000506018f01000506018d020100000d85020109000506da010101001607f3010d9902000cc92ca5098607c9b1ef95a103b8d0ecdb8f0288b0c19d89018abdfdcc973ef9a1e8b925e2adf1ef0ccbb9fba50b9085f0bd098699d39903dad7a5bf038288c6b3029ce7c9d90181badbd74d9ba7d72b93c99d1587b9af0b83f3b10581e2ff03818899019de8bf71b6db25e7c925e1c716d7df0aa7f106929f03b7fb0180000501a8013eed1ed11f0cc907001a01a8019801000506b4010ccd2ca9098607cbe6aba28503b9dd8883eb028984d1cf8d018aea8697933f8da5dbfd25eeb09dcb0ccfbadf990b93cb839109898a99dd03dbeeabdb038383b39f029dc29a9d0181e3f4d34db3f0d32ba1a6f1158e938b0b87b4d50583af9b038282dd019e9adb71dae725f3cd25e1c716defb0aab9506929f03b9877c000601a201811ed11f0ccd06001a01a2019301000601a201d32caf098603bbafb180f5028a82ea9a93018bac9387cd3fababc9a32680b3df950cd5bbf5870b98f2df8f098db383c303ddd0f5850384bbd6c1029eca93830182a1da8d4dd8de8d2bb5f3af159899d50b8cd6cb0585e1c50383bac3019ee6857290f92685d325e1c716e9e56c000701a201bad902000601a2019f1ed11e0cd306001a01a2018d01010000000cd52cb1098603bbf5bed5a3028aacf2b395018bc297ad8b3fb5adc3852686b4f5830cd7bca7810b9ad5a8b9098eeba6e503de9cb8930384f98cf7029ef7bba50182b6a6cb4de582cb2bbce299159bc6c30b8eb79d0586c7d30383f7e5019eff9372a2ff268bd525e1c716edb373000701a901bb9f02000601a901a91ed11e0cd506001a01a9018b01010000010700810d8502000cdb2cb7098603bdc7e7d2ad028bab8afe9b018c84a49dc53fd3b3b0ab2698b8b6cd0cddbdbcef0b9ffd84b709939490cb03dfff81bd0386b1b099029fffb48b4d0006019f0189f0852bd1aed715a5cd8d0b93d9930588f9fd0385afcb019fcabd72d991269ddb25e1c716f89d270007019f01bcf1020006019f01c71ed11e0cdb060019019f010d84010200000cfb02000ce52cc10986028cfdb3fba5018cf2b9d8fb4085bd919526b6bea3f30ce7bfb6d10ba8e9f389099aadc0f503e2f8d1830388e4c0a702a1e1fdb501a5a099914ec7a6bb2bf3d8e915b6adb30b9cbcad058cf8c30387e1f501a0c88373b3af26bbe525e1c7178aa30d94e706929f03bfcf01d6b770a93ff91ed11d0ce50cc70a9b0983038101e701a5694d372321150f0b07050301130cfa010201a300190101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1151 0xda30218263302022e02010101090a0f000501010112050da1020300000d9f0b000506019b01000506019501000506019301000506018d0202000608a9010101001a09c201190c08280b020c070301310905010406101100070997010da102000cc72c9d098607c4c8f6fbd903b6b8b689d7028788a0b9810189e5ecb69f3ed19a81b125caa99ab70cc3b8b3bd0b88fbcb950984e1aff703d8a999870381cb8ffd029bb2a8d10180e8a9df4d8f83992af88df515848cc10b8292df0580fcf10380caf7019d848771a4d525e1c725cfc116d4910aa69f7a000501ab01b501000601ab01e31ed11f0cc706001a01ab01a001000501ab019f02000cc92c9f098607c5e2cba79703b6fea29db90287b294c4ef0189fbe697f13edb9796bf25d0a7c0d90cc5b7eaf30b8adda89b098699d39903d8f4b889038288c6b3029bdfbb9f0180fcecb14d9ba7d72afef9bb1587b9af0b83f3b10581e2ff03818899019d9d8971b6db25e7c925cfc116d7df0aa7f106929f03b7fb7f000501ab013eed1ed11f0cc907001a01ab019e010200000d9b02000ccd2ca3098607c895f3fe9303b889fac4fd028885fcdccb018aa7d9db953eef91c0db25dca48d9d0cc9b6d9df0b8ea0e2a709898a99dd03da8af68d038383b39f029cb9e0bb0181a5f1d54db3f0d32b8cd0c7158e938b0b87b4d50583af9b038282dd019dcf8d71dae725f3cd25cfc116defb0aab9506929f03b9870185000601a801811ed11f0ccd06001a01a8019a0100050591010cd32ca9098607cbe2f180cd03b9dbbf80a3028983d98095018ae9c7808b3f8d89808525ee9f80830ccfb580810b93c5f9b9098db383c303dbecd3930384bbd6c1029dc198a50181e3b9cb4dd8de8d2ba19399159899d50b8cd6cb0585e1c50383bac3019e9a937290f92685d325cfc116e9e573000701a801bad902000601a8019f1ed11f0cd306001a01a8019301000601a801d52cab098607ccfcc5ac8b03baa1ab94850289adcd8c83018affc0e1dd3f9786959325f49da6a50cd1b4b7b70b95a7d6bf098eeba6e503dcb7f2950384f98cf7029deeaaf30181f7fc9d4de582cb2ba7fedf159bc6c30b8eb79d0586c7d30383f7e5019eb39572a2ff268bd525cfc116edb372000701a201bb9f02000601a201a91ed11f0cd506001a01a2019101010000000cdb2cb1098603bbf2efcfab028aaba9afcd018bc1ae86d33fb4fdd4bd268698998b0cd7b2ddd90b9accedd109939490cb03de99cf9b0386b1b099029ef5e2dd460006019f0189f0852bbcc1b115a5cd8d0b93d9930588f9fd0385afcb019efe9b72d991269ddb25cfc116f89d270007019f01bcf1020006019f01c71ed11e0cdb06001a019f018b010100000d8102000ce52cbb0986028bfcedeaf3018caf8eeeed3fe6efbe8326a48fd8b50ce1aff2e70ba3b5beef099aadc0f503e191eaa50388e4c0a702a0d7bfe301a4d19ca74ec7a6bb2bdedb8f15b6adb30b9cbcad058cf8c30387e1f5019ffba573b3af26bbe525cfc1178aa30d94e706929f03bfcf01d6b770a93ff91ed11d0ce50cc10a9b0983038101e701a5694d372321150f0b07050301130d80010201a2001b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block2 (.cons rankEight1155Head1307component_01Block1 (.cons rankEight1155Head1307component_01Block0 (.cons rankEight1155Head1307component_01Block3 (.nil)))))
      16 596 0xda30211040202031106010f210d04071826020106010114050da1020300000da121000506019b01000506019501000506019301000506018d010005260183020103001001010d33018902010300052d016d0602030d0802301701191808030204040412050d8502031800151c010100000d85020100000cff02010d000c0481010d8702000cd32cb5098603bd83a381c7028b81fbb491018beedf8f8f3fc9ce92c12692c8bea70cdbc2ea8d0b9e9fc4e5098db383c303dfb596f70384bbd6c1029fd38de10182dffacf4dd8de8d298befd7159899d50b8cd6cb0585e1c50383bac3019fb1f77290f92685d325f3cd16e9e571000701a901bad902000601a9019f1ed11e0cd306001a01a9018601000801a9010d8502000cd52cb7098603bdc9d296c1028bac97daa7018c84edf8b93fd3d4f0f72698ccc3e10cddc496cb0ba082fab3098eeba6e503e080fe910384f98cf702a080cbd70182f4d0f94de582cb2992afb1159bc6c30b8eb79d0586c7d30383f7e5019fcb9172a2ff268bd525f3cd16edb371000701a901bb9f02000601a901a91ed11e0cd506001901a9010d8401020000010700810cff02000cdb2cbd098603bf9cdfd5af028caaeccce9018cc79ab4b73ff1e98c9926aad8d48f0ce3c89c850ba5ad9b9d09939490cb03e1e4b3df0386b1b09902a18985b90183b2d3f74e89f08529a5eebf15a5cd8d0b93d9930588f9fd0385afcb01a096df72d991269ddb25f3cd16f89d0d94e706929f03bcf101d6b770a93fc71ed11e0cdb0ccd0a9b0983038101e701a5694d372321150f0b07050301130cfe010201ad001b0101000100
      (by decide) ⟨800, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1597,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1306 0x10700810dad02000cc12c93098607bec8d1a2a303b3db99a6ed0285b6dbfddb0188f88bce853e9fa897eb25acb1db8d0cb9bb9eaf0b8092f9f70980b8c69103d5b0fdfd038092ecdb0299d0cbcb018081dcc54cea95df2ad5f49714fa85f70afcf0e904fecac702ff9391019c86fd70eec325cfc125c3bd16c9a70aa1a906929f03b5e30184000601a801c51ed11f0cc106001a01a801ac010006078301c72c99098607c294baeef503b5ac9ae0fb0286b49086fd0189b9e3eba33ebd968ded25bea6eedb0cbfb7cfc90b85b6b8c10984e1aff703d79292eb0381cb8ffd029ad7d88d0180bf90e34d8f83992aeab0a115848cc10b8292df0580fcf10380caf7019cd1eb71a4d525e1c725c3bd16d4910aa69f75000501da01b501000601da01e31ed11f0cc706001a01da01a5010100001302030a09051701180f02020101030933080401140000001f0102322705020217011701100303032d000c078101c92c9b098607c3adde88bb03b5f1f0c9d50286ddf6dfb30189cfd6caad3ec7908ac325c4a39ff50cc1b6b5a70b8797cdaf098699d39903d7dd99e5038288c6b3029b84dca30180d3cced4d9ba7d72af199cf1587b9af0b83f3b10581e2ff03818899019ceae571b6db25e7c925c3bd16d7df0aa7f106929f03b7fb7b000501ab013eed1ed11f0cc907001a01ab01a3010100000d9f02000ccd2c9f098607c5e0a4bbc703b6fd9c9b890287b1c4909f0189fbbc88c13edb8483ef25d09c82a90cc5b480e30b8ad9f78b09898a99dd03d8f3a7d9038383b39f029bdee4cf0180fcc5814db3f0d32afeecab158e938b0b87b4d50583af9b038282dd019d9cd971dae725f3cd25c3bd16defb0aab9506929f03b9870185000601ab01811ed11f0ccd06001a01ab019e01000501ab019902000cd32ca5098607c9ac8e889903b8ce9dd5970288aef899c1018abd94a5df3ef8f1f9f125e29195f70ccbb0b1fd0b8ffdb5d5098db383c303dad4bcc70384bbd6c1029ce5f19149000601ab01d8de8d2b93a8b5159899d50b8cd6cb0585e1c50383bac3019de7c77290f92685d325c3bd16e9e527000701ab01bad902000601ab019f1ed11f0cd306001a01ab0198010200000d9702000cd52ca7098607cac5b1a1df03b993f3bdf10288d8def1f7018ad38784e93f82ebf6c725e88dc7910ccdaf97db0b91decac3098eeba6e503db9fc3c10384f98cf7029d92f5a74f000501a2014de582cb2b9a91e3159bc6c30b8eb79d0586c7d30383f7e5019e80c172a2ff268bd525c3bd16edb328000701a201bb9f02000601a201a91ed11f0cd506001a01a2019601020000000cdb2cad098603bae4f4f7ff0289d692fb99018b94dfa2873fa0d9ecc925fa82dadf0cd3abc8f50b9782898d09939490cb03dd80d8af0386b1b099029e9a81e946000601d20189f0852baecded15a5cd8d0b93d9930588f9fd0385afcb019ecbaf72d991269ddb25c3bd16f89d27000701d201bcf102000601d201c71ed11e0cdb06001a01d2018f010100000122030c180e0104010102190b0d090303030102010101011800000018180a0e180b0503051704150c0309011032000a01a3010ce52cb70986028ba794b5a7018c829cfdb93fd2bbdbf72697f0d0e10cdda5c5cb0b9fe7f1b3099aadc0f503dff7fb910388e4c0a7029ffb96d701a49cc98b4ec7a6bb2bd0dcd315b6adb30b9cbcad058cf8c30387e1f5019fc89173b3af26bbe525c3bd178aa30d94e706929f03bfcf01d6b770a93ff91ed11d0ce50cbd0a9b0983038101e701a5694d372321150f0b07050301130d8501010199001d0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1583,2,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 66 0xdc30200050601bd0100050601b70100050601b50100050601b10100050601a90100050601a70100050601a1010005060195020100000d8102010900250101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block6 (.nil))
      21 1405 0xcbd2c8109860a8cb8bee9c907b3e594bcad03aee894f8c30282bebfe1f50187b382f6ab3dc5deb5e524f6d2a0a30ca7c68ae10af0a8be9908fdc7ffcd03d08dbfb302ff97ffef0296bba6857ec9bfeb4cd1cce32a98bff914f3ac9b0af9afc504fcfeab02fe98cd019aa6b370cab725c3bd2599af16c28b0a9e8506929f03b4d70182000601b001b11ed1200cbd06001a01b001c101000503ff01bd02000cc12c8509860a8fd6ecd5bd07b69582f1f103aff2a49cbf028391afaad90187deb7a2c73dd9bc84892582bdcf9f0cabbf9ab50af3e6eecd0980b8c69103d1a2a4ef038092ecdb029794c9a97ef28a874cea95df2aa683ad14fa85f70afcf0e904fecac702ff9391019ad7ef70eec325cfc12599af16c9a70aa1a906929f03b5e30184000601a701c51ed1200cc106001a01a701bc01000605a501c72c8b098607b9dce8c29703b1c1bb92b902848dd6d7ef01889fc5e4f13df788b9bf25949ed5d90cb1b4f1f30af984b79b0984e1aff703d381bd890381cb8ffd02989abe9f7faef9b14d8f83992abaa8bb15848cc10b8292df0580fcf10380caf7019ba28971a4d525e1c72599af16d4910aa69f74000501a801b501000601a801e31ed11f0cc706001a01a801b501000605a601c92c8d098607baf4dfdcf903b286c2e4b70284b78ebca10188b59ffaff3e80f7a0d1259a94ad970cb3b1b9dd0afae3cfb5098699d39903d3cbefe7038288c6b30298c78ff145000601ab019ba7d72ac18a951587b9af0b83f3b10581e2ff03818899019bbae771b6db25e7c92599af16d7df0aa7f106929f03b7fb30000501ab013eed1ed11f0cc907001a01ab01b301000505a601af02000ccd2c91098607bda4ce92bd03b390d288b3028589fe85850188e0d4a79b3e94d4eef525a5ffdc930cb7aac9b10afea1ffe909898a99dd03d4e0d5a3038383b39f0299a0b39549000601ab01b3f0d32acecdc9158e938b0b87b4d50583af9b038282dd019beca371dae725f3cd2599af16defb0aab9506929f03b98730000601ab01811ed11f0ccd06001a01ab01ae01000505a001a902000cd32c97098607c0ecb3e2e303b4dfe8fead028686a5b29b0189a1e2e9c53eb2a1a4ab25b7e0e2cd0cbda0a0ef0b83bfc8b7098db383c303d6bfedbd0384bbd6c1029aa6a88b49000601a801d8de8d2ae2f2d7159899d50b8cd6cb0585e1c50383bac3019cb6bd7290f92685d32599af16e9e50ab08b06929f03bad930000601a8019f1ed11f0cd306001a01a801a801020000000cd52c99098607c284aafdc503b5a4f0d0ab0286afdd96cd0189b7bcffd33ebc908bbd25bdd6ba8b0cbf9ce8d90b859ee0d1098eeba6e503d78aa09b0384f98cf7029ad2f9dd4c000501a8014de582cb2ae9d4b1159bc6c30b8eb79d068f8c870383f7e5019ccf9b72a2ff268bd52599af16edb328000701a801bb9f02000601a801a91ed11f0cd506001a01a801a501010000000cdb2c9f098607c5cc90cdeb03b6f487c6a50287ac84c3e30189f8cbc1fd3ed9dcc0f325cfb7c0c50cc592c0970b8abca99f09939490cb03d8e9b8b50386b1b099029bd8eed34c000601a50189f0852afdf9bf15a5cd8d0b93d9930588f9fd0385afcb019d99b572d991269ddb2599af16f89d27000701a501bcf102000601a501c71ed11f0cdb06001a01a5019f010100000d9502000ce52ca9098603b9cdade09b0288fb9bb9dd018ae58eb0c33f8b86c4cd25ed83f5fb0ccf81a7a90b9398a2a1099aadc0f503dbddb68b0388e4c0a7029db886ed01a2e4a5e94ec7a6bb2b9fe28115b6adb30b9cbcad058cf8c30387e1f5019e958b73b3af26bbe52599af178aa30d94e706929f03bfcf01d6b770a93ff91ed11e0ce50caf0a9b0983038101e701a5694d372321150f0b07050301130d94010200000d81020201090f190f210b01b500050101010e050cff02030700270101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1585,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block4 (.cons rankEight1155Head1307component_01Block5 (.nil)))
      20 159 0xf7501018709181806070404031817010503090202020101141600057601a1010019760110101701181107170118110106031402101100207c010dad0200050601a70100052401a5020201020302010f0a450101193c030203020116273c17000636010d9f020005060199010005060197010005060191020100000d8702090900050f010b163d01012f0f0102010102010101011605021300270101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1773 0xdd702000caf2bef098609fdeff0c3ff07a98de3cbbb03a9fad096d501ffc9c9dab30185efd7afad3cecf995c324c1af8cf50c95e584a70ae0cfe4af08f3be88df03caeff6e502fbea82f50293a9c7a37d92f1ed4bfbcdb129dbd0cf14dbf2990aed8b8705fae6f902faebdf0198c7e56fcc8d2599af258dab16a8e90a92c706929f03b0ed0185000501e5013deb1ed1200caf07001a01e501d601000504c10104010008010101510b035c040130540108041600000002020102010f0a1818303f0702091b0c070507061425000b09ea01bd2bfd09860a8996bbf5ad07b1b2ce89a103addce9a78f0281eaf2b1890187879db8973db1eabcb924ead9bdef0ca3c8bfa50aece694bd08fdc7ffcd03cef7b1bf02ff97ffef0295e19dd97ea0c7d74cd1cce32a8aed9d14f3ac9b0af9afc504fcfeab02fe98cd0199f4bf70cab725c3bd258dab16c28b0a9e8506929f03b4d70180000601ad01b11ed1200cbd06001a01ad01c501000609e501c12c8109860a8cb3e3def107b3e1da9af503aee6cbf4fb0282bdc792fd0187b2c3dfa33dc5c1d9ed24f6c182db0ca7c0abc90af0a3b4c10980b8c69103d08be6eb038092ecdb0296baa48d7ec984e34cea95df2a98aca114fa85f70afcf0e904fecac702ff9391019aa5eb70eec325cfc1258dab16c9a70aa1a906929f03b5e30180000601af01c51ed1200cc106001a01af01c1010009048601bb02000cc72c87098607b7a8acb5b303b0b59fe9dd0283b9c6a5eb0187f3bd99f53de384c5fb25889ca9fd0cadb48dff0af5bfa4c70984e1aff703d1eab6ed0381cb8ffd0297bfeddb49000601af018f83992aaccae715848cc10b8292df0580fcf10380caf7019aefed71a4d525e1c7258dab16d4910aa69f2a000501af01b501000601af01e31ed11f0cc706001a01af01ba010203000702d701b902000cc92c89098607b8bff2be9d03b0fa9190d30283e2f0d6e501888990adbb3decf094d5258e908cb30cafb084910af79df4c9098699d39903d2b4d1c3038288c6b30297ecb0f549000601a8019ba7d72ab3aaa91587b9af0b83f3b10581e2ff03818899019b88c371b6db25e7c9258dab16d7df0aa7f106929f03b7fb30000501a8013eed1ed11f0cc907001a01a801b80100050899010ccd2c8d098607baeefecff103b283f3debf0284b5c5b8d90188b4b6d4c73e80c7b2892599f7d19f0cb3a7f0b50afadb94cd09898a99dd03d3c986ef038383b39f0298c5b7a946000601af01b3f0d32ac0e9ad158e938b0b87b4d50583af9b038282dd019bb9ef71dae725f3cd258dab16defb0aab9506929f03b98730000601af01811ed11f0ccd06001a01af01b301000905d401ad02000cd32c93098607beb5d0eaaf03b3d2c7d3a10285b1c4cbc70188f5b08f993e9e8a9e9725abd2f8c10cb99bd2eb0afff784d3098db383c303d5a7d6f10384bbd6c10299cb80f749000601ab01d8de8d2ad587f3159899d50b8cd6cb0585e1c50383bac3019c83f17290f92685d3258dab16e9e50ab08b06929f03bad930000601ab019f1ed11f0cd306001a01ab01ac010200000dab02000cd52c95098607bfcd96f39903b497b8fa970285daeefcc101898b83a2df3ea7f5ecf125b1c6daf70cbb97c8fd0b81d5d4d5098eeba6e503d5f1f1c70384f98cf70299f7c4914f000501d8014de582cb2adbe7b5159bc6c30b8eb79d068d8ee30383f7e5019c9cc772a2ff268bd5258dab16edb328000701d801bb9f02000601d801a91ed11f0cd506001a01d801aa01020000230110110f171002020101030e0a180d0b01120000001107180e0a181206300c010303040101102c000a03ee010cdb2c9b098607c393e98dd703b5e68ceef90286d6ee8faf0189cbfcddb13ec5b8d8ff25c3a282990cc18babb30b86f1c4db09939490cb03d7d0c1c90386b1b099029afd8ddf46000601a20189f0852af085fb15a5cd8d0b93d993069080ed0385afcb019ce6c972d991269ddb258dab16f89d27000701a201bcf102000601a201c71ed11f0cdb06001a01a201a301010000000ce52ca5098603b8bec3b1c70288a5c28491018ab89cbf8f3ef6d2e2c125e0e4eea70ccaf6fa8d0b8fcad4e5099aadc0f503dac3c6f70388e4c0a7029cdbdde1460005019d014ec7a6bb2b91e3c515b6adb30b9cbcad0694e9d30387e1f5019de1f773b3af26bbe5258dab178aa3280007019d01bfcf020005019d013ff91ed11e0ce507001a019d019901010000010700810d8502000cf92cb90986018c90dc82cb3fd986f5c5269beac6c30cdece97c10ba0fcf4f909a8e0a1c903e0a9d1d3038dcae0c302a098fde501a2afd2cd4fc293a72bd59ed915d7edff0bae82e1069ebb9f038cc6c9019fd8d374e7eb26f7f9258dab17aeaf0d94e706929f03c58b01d6b770a940dd1ed11c0cf90cab0a9b0983038101e701a5694d372321150f0b07050301130d84010201a000290101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block9 (.nil))
      23 110 0xdd90200051e01c7021212161a181601012306040c04020208101300053e01c30100050601bb0100050601b90100050601b50100050601ad0100050601ab0100052001a502070409020131090d1a181302030d0602030112050200000d9b020100000d85020123002b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block10 (.nil))
      23 190 0xdd90200052401c702030102040202010119110414055e1901010118210c04161900057801c30100052101bd020318181e080304011a1810010104010210050dbb1600053701b90100050601b50100053101af02020006090101010005030102010120380821320102020201010202012e620120050dad020300000dad1e00052001a502370604070729040c1706031503170a09060112050200000d9b020100000d87021818100f08020e111204011a0c050d85020334002b0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1947 0xcab2be3098609f497f987b307a280bf96bf03a6dda8ad9101fdd1cbb4d70184ede4ba893cb1f3bda7249df8beb10c89fdbfbb0ad69884a308f0cdc29b03c7b2d6e102faef968902919eb4877c99bac94be384b529b393c314d598bd0ae9c9e305f582e502f9f19b0197b3e16fa881258dab24f5a316a1cd0a8fa306929f03afe10182000601b001d71ed1200cab06001a01b001e501000502de01e102000caf2be7098609f7b394ec9707a4ae86e0b303a7e6b1cedd01fea3eac8eb018598eed6f53cc5bdf8fb24a9d8aefd0c8df2e4ff0ad9d383c708f3be88df03c8c6abed02fbea82f50291f780db7cc1ddb54bfbcdb129c0c9e714dbf2990aed8b8705f6f8a102faebdf0197e4ed6fcc8d2599af24f5a316a8e90a92c706929f03b0ed0184000501ae013deb1ed1200caf07001a01ae01e00100060cc401bd2bf509860a82d2b68cf507accdc1a38903abc69284a70280c3d7cfb10186afd2bbef3d8a82c9e124d2e7f9870c9bcda8ad0ae5e1c18508fdc7ffcd03cccb95d702ff97ffef0294ad8d814b000601b101d1cce329efc7e514f3ac9b0af9afc505fdd3b302fe98cd019990d770cab725c3bd24f5a316c28b0a9e8506929f03b4d730000601b101b11ed1200cbd06001a01b101cf01000505b901cb02000cc12bf909860a85edd1f1d907aefb88ecfd03accf9ba5f3028195f6e3c50186dadcd8db3d9dcd85b524dec7e9d30c9fc2cdf10ae99cc0a90980b8c69103cddeeae3038092ecdb029585d9d54f000501b2014cea95df29fcfe8914fa85f70afcf0e905ffc8ef02ff93910199c1e370eec325cfc124f5a316c9a70aa1a906929f03b5e331000601b201c51ed1200cc106001a01b201ca010203000608b601000cc72bff09860a8ad6bbc8ef07b2bfb49beb03ae9ce998a5028291a5c1e301879bac83fd3dbafcdef324f097d2c50ca5b2c6970aeeb4ff9f0984e1aff703cfbcaab50381cb8ffd02968accd34d000601ae018f83992a918fbf15848cc10b8292df0682b9890380caf7019a8bb571a4d525e1c724f5a316d4910aa69f2a000501ae01b501000601ae01e31ed1200cc706001a01ae01c301000601ae01c92c8109860a8ca489bba107b3d69880e503aee1ade98b0282bab58bed0187b0f192b33dc4e1fcdd24f687caeb0ca7ad98f90af092bef1098699d39903d08694fb038288c6b30296b6f2fd4b000601a8019ba7d72a97ead11587b9af0b83f3b10683b3e703818899019aa3fb71b6db25e7c924f5a316d7df0aa7f106929f03b7fb30000501a8013eed1ed1200cc907001a01a801c101010000000ccd2c85098607b683dfcad903afeab78ad702838cd4a0810187dbfbaf9f3dd8acb8b12581e7bbb70caba2bebd0af3cdbe9509898a99dd03d199ea87038383b39f02978fbfd14c000601ab01b3f0d32aa5a0f5158e938b0b87b4d50685a9a3038282dd019ad58771dae725f3cd24f5a316defb0aab9506929f03b98730000601ab01811ed11f0ccd06001a01ab01bd01000506f901b702000cd32c8b098607b9c88af9c703b1b884fd8902848882fe9f01889ccadac13df5dc91ef2593b7a4a90cb192b6e30af8e5fd8b098db383c303d2f7a9d90384bbd6c1029894b2cf49000601ab01d8de8d2ab9b2ab159899d50b8cd6cb068899bd0383bac3019b9ed97290f92685d324f5a316e9e50ab08b06929f03bad930000601ab019f1ed11f0cd306001a01ab01b6010200000db502000cd52c8d098607badeeedec103b1fcc9cdef0284b192c8a90188b28fe8f73dffc1afd92599a79ccf0cb38d89c50afac3bcdd098eeba6e503d3c1949f0384f98cf70298c0d8f94f000501d8014de582cb2ac08dbd159bc6c30b8eb79d0689949b0383f7e5019bb79f72a2ff268bd524f5a316edb328000701d801bb9f02000601d801a91ed11f0cd506001a01d801b401020000090a0201010113100c0a0f110301034204010101140000000403020201140413117f1d2803060e2c000a04a8010cdb2c93098607bea39a8daf03b3ca97c0a10285acc1a6c70188f2df94993e9cf1899725aaf785c10cb8fd81eb0affdbfbd309939490cb03d59ed3f10386b1b0990299c5cbf746000601af0189f0852ad49ef315a5cd8d0b93d993068c84b50385afcb019c80f172d991269ddb24f5a316f89d27000701af01bcf102000601af01c71ed11f0cdb06001a01af01ad01010000010700810da302000ce52c9d098607c4958d869103b6a0eed49f0286fa8f98f90189deb8dca73ecdeb9ea925c8a6deff0cc2e29fd50b88afb9ed099aadc0f503d88fe8cf0388e4c0a7029ba38bc9530005019c014ec7a6bb2af5e6cd15b6adb30b9cbcad0690ea8b0387e1f5019cfbcf73b3af26bbe524f5a3178aa3280007019c01bfcf020005019c013ff91ed11f0ce507001a019c01a201020000000cf92cb10986028a95aafddd018bb5ebecc33fafdfc8cd26838691fb0cd6acdba90b99d6b6a109a8e0a1c903ddf2928b038dcae0c3029ede8aed01a1c6ac954fc293a72bb8f68115d7edff0bae82e1069ab5b7038cc6c9019ef18b7da9b126f7f924f5a317aeaf0d94e706929f03c58b01d6b770a940dd1ed11d0cf90ca30a9b0983038101e701a5694d372321150f0b07050301130d8d010100000d87021003020208092030090202040c050d850203070920080402012001020102040302010212050d83020501cd00310101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block12 (.nil))
      27 104 0xde70200050601e10100050601d10100050601cd0100050601c50100050601c30100050601bf0100050601b70100050601b50100052001af021b020101020c020d1602290718180b0c010112050200000da31b000506018f020100000d8902010900330101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block13 (.nil))
      27 117 0xde70200050601e30100050601d10100050601cd0100050601c50100050601c30100050601bf0100050601b70100050601b50100053301af02281336072d030701010c03010c050200000da50208130815037020290403100101070e050da3020300000d8f020100000d8902013600330101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2217 0xdf502000ca32bd7098615d0e7b9aaa909eac6a5d987079af7e8b8e303a3c28cc8ad01fbdaedf89b0183ecc5e3c53bf7948aab23fad8eccd0bfe9dceef0acbe786b708eaecb59303c3f7d7bd02f8f9bcb1028f94ce8b7ba0d2854bb1f2bd298af0d714c7e5850ae2c79b05efa2b102f7fc930196a0bd6edfe924f5a324e99f1693950a88db06929f03adc9018b000601b001af1ed1210ca306001a01b001f401000506ed01eb02000cab2bdf098609f0fad19def079fd1b384eb03a5d3c5dfa501fcfef6d2e30184c2be92fd3c9e9c9ff3249290f9c50c8685d3970ad2dae49f08f0cdc29b03c69ea1b502faef96890290c5add37bf0fdbd4be384b529a5d4bf14d598bd0ae9c9e305f38c8902f9f19b019782b56fa881258dab24e99f16a1cd0a8fa306929f03afe10184000601ad01d71ed1200cab06001a01ad01ea01000602de01af2be3098609f494e780a307a1fe98aaef03a6dca2aae101fdd0fb80870184edbaaad93cb1e0aad7249ded80810c89f9d5ab0ad694d39308f3be88df03c7b1c6b102fbea82f502919dddb77c9993994bfbcdb129b386b314dbf2990aed8b8705f580f502faebdf0197b3b16fcc8d2599af24e99f16a8e90a92c706929f03b0ed0180000501b1013deb1ed1200caf07001a01b101e501000502df01d502000cbd2bf1098609ffb0b398d907aa9afaeffd03aabae6b2f301fff08a9ec5018683ecfddb3cf68ed0b524c6ef96d30c97cfdcf10ae29f97a908fdc7ffcd03cbb587e302ff97ffef0293d384d54f000601ae01d1cce329e1f58914f3ac9b0af9afc505fbd9ef02fe98cd0198dee370cab725c3bd24e99f16c28b0a9e8506929f03b4d730000601ae01b11ed1200cbd06001a01ae01d4010006049001c12bf509860a82cac8fb8d07acc7e0968103abc3c2feaf0280c28ecbe90186aee995b73d89d2db9924d2cb9d8f0c9bc3df850ae5d9869d0980b8c69103ccc8acdf038092ecdb0294abb4b94b000501b1014cea95df29efa6fd14fa85f70afcf0e905fdcedb02ff939101998fdf70eec325cfc124e99f16c9a70aa1a906929f03b5e331000601b101c51ed1200cc106001a01b101cf01000509e201c902000cc72bfb09860a87b1e9cedb07b08af88f8703ad90cdefc90281bd958fdf0186efa3b9813da6f8ebaf24e495a6e90ca1b1e2a30aeaefeccb0984e1aff703cea5a4990381cb8ffd0295affc8f4f000601b1018f83992a83b1eb15848cc10b8292df0680bdfd0380caf70199d99971a4d525e1c724e99f16d4910aa69f2a000501b101b501000601b101e31ed1200cc706001a01b101c801000505de01c702000cc92bfd09860a88fef4bff507b1a1aae28903add4fc95a70281e697a6b1018784e1c4ef3db0daf0e124ea83aa870ca3abe3ad0aeccce485098699d39903ceeef6d7038288c6b30295dc94814f000601a8019ba7d72a8a8ae51587b9af0b83f3b10681b8b3038188990199f1d771b6db25e7c924e99f16d7df0aa7f106929f03b7fb30000501a8013eed1ed1200cc907001a01a801c601000605d801cd2c81098607b3ce90888d03aeddd8e0e30282b89bd3d50187afdddccb3dc49efbc524f5dfb0c30ca79fe5c10af086d2f909898a99dd03d0829bd3038383b39f0296b4c3e545000601d601b3f0d32a97bcd9158e938b0b87b4d50683ad9f038282dd019aa2d371dae725f3cd24e99f16defb0aab9506929f03b98730000601d601811ed11f0ccd06001a01d601c101010000150c03181829010301011910061b0e0000000101191701180f0401020101280305130501122a000a07fc010cd32c87098607b791a8819303b0aae3d1fd0283b3a297cb0187f09880953de1c58bdb2587a9ba9d0cad8de8df0af59db9a7098db383c303d1df938d0384bbd6c10297b98bbb46000601af01d8de8d2aabc7c7159899d50b8cd6cb06869cc10383bac3019aec8d7290f92685d324e99f16e9e50ab08b06929f03bad930000601af019f1ed11f0cd306001a01af01bb01010000010700810db902000cd52c89098607b8a7dad49503b0ef91f7db0283dca4ae9d018885d68c833deba7918d258d97bdbb0caf87e9e90af6fab0e1098eeba6e503d2a8e5cb0384f98cf70297e5a3ad53000501ab014de582cb2ab2a0c1159bc6c30b8eb79d068796f70383f7e5019b84cb72a2ff268bd524e99f16edb328000701ab01bb9f02000601ab01a91ed11f0cd506001a01ab01b8010200000db302000cdb2c8f098607bbeaf2cd9b03b2bc9ce8f50284d7aaf2930188c690afcd3e88cda1a3259ee1c7950cb4f5ed870afc91978f09939490cb03d485dd850386b1b0990298e9eb834f000601a80189f0852ac6abaf15a5cd8d0b93d993068a86990385afcb019bce8572d991269ddb24e99f16f89d27000701a801bcf102000601a801c71ed11f0cdb06001a01a801b201000602c701e52c99098607c1daefeca503b59284a5cb0286a4b5e3ad0189b1c6eaf33eb9b7bc9d25bc87d7ab0cbed7f2b90b84e1ecb1099aadc0f503d6f5f9bb0388e4c0a7029ac6e2bd450005019f014ec7a6bb2ae7e89115b6adb30b9cbcad068eeaa70387e1f5019cc8bb73b3af26bbe524e99f178aa3280007019f01bfcf020005019f013ff91ed11f0ce507001a019f01a701000502b5019302000cf92cad09860289becbc5e1018b88b3e1bf3f9b8bf29125f6d3f7d70cd29bfd9d0b968396f509a8e0a1c903dcd6b2a7038dcae0c3029e80d1b13d0006019601c293a72baae1d515d7edff0bae82e10698b2c3038cc6c9019ebda77d80c526f7f924e99f17aeaf270007019601c58b020006019601dd1ed11d0cf906001a0196019201020000000cff2cb30986018bc8ee85893fb8b282a726889e81b10cd88a80bb0b9b99fda309ad898baf03deb3a9e1038f8383e5029f85998701a191d8f94fe780e12bbeecc315e1f4c90bb3a4d7069ba1e5038dfeaf019f86e17d80c52789ff24e99f17b9990d94e706929f03c6dd01d6b770a940fb1ed11c0cff0c9f0a9b0983038101e701a5694d372321150f0b07050301130d8b010100000d87020b08010708210c020101081d04080e050201af00390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block15 (.nil))
      31 131 0xdf70200050601ed0100050601e70100050601d50100050601d10100050601cb0100050601c70100050601c30100053501bd02151c03090f0a320c170f030502010e050200000dbb0203020101015e01120711030103190e050db9020300000db33000050601a901000506019301000506018d020100000d89020109003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block16 (.nil))
      31 127 0xdf70200050601ed0100050601e70100050601d70100050601d10100050601cb0100050601c90100050601c30100053101bd022840280807110304050d0a050200000dbb020d04071417310201191107070e040e050db9020300000db32c00050601a901000506019301000506018d020100000d89020109003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1559,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2381 0xca32bcf098615c2d68beef109e48fee8fbf07969cd9a4fb03a1affa859501fab6afcff3018396b1a9ed3bcfff938323e3998bb50bf6b383e70ac4f187ef08eaecb59303c1d0ada502f8f9bcb1028de3b4e37ad08cad4bb1f2bd28f0848f14c7e5850ae2c79b05ebb7b902f7fc930195bea56edfe924f5a324d1971693950a88db06929f03adc90188000601ad01af1ed1210ca306001a01ad01ff010006118001ab2bd7098609eac081cae7079af39ae1c303a3c080c3cd01fbd9cd8efb0183ebf1c4e53bf6ede58b23fac1efed0bfe95facf0acbe0a49708f0cdc29b03c3f5b6dd02faef9689028f93a0eb7ba083a54be384b5298ad6b714d598bd0ae9c9e305ef9ed102f9f19b01969fdd6fa881258dab24d19716a1cd0a8fa306929f03afe10180000601b501d71ed1200cab06001a01b501f501000904ce01f102000caf2bdb098609edd88ba8bb079d9ebbbfe703a4c883e2e901fcab9beebf018496d1d2a13c8aa58e8f248696a2890c8287b6830acf97f2ab08f3be88df03c587fbb902fbea82f5028feb96ef4f000501b5014bfbcdb12997ffcb14dbf2990aed8b8705f1929d02faebdf0196d0b96fcc8d2599af24d19716a8e90a92c706929f03b0ed31000501b5013deb1ed1200caf07001a01b501f00102030007039901df02000cbd2be9098609f8ecadb0a107a5b5ee89e503a8a48f908b01fec8efbced0185aca281b33ccea6dddd24aefdd1eb0c8fd4c5f90adb9ac3f108fdc7ffcd03c988ebfb02ff97ffef02929ef3fd4f000601e401d1cce329c6cfd114f3ac9b0af9afc505f7e6e702fe98cd0197fafb70cab725c3bd24d19716c28b0a9e8506929f03b4d730000601e401b11ed1200cbd06001a01e401de010200001c0101100818200902010101011916010d010101040401011800000024210f0c1f0201011e1002080a0302031032000b08c401c12bed098609fc84b78df507a7e18ee88903a9ac92afa701ff9abe9cb10185d7828eef3ce1de86e124bad284870c93c681ad0aded292850980b8c69103ca9bb0d7038092ecdb0292f6ea814b000501b5014cea95df29d3f8e514fa85f70afcf0e905f9dab302ff93910198abd770eec325cfc124d19716c9a70aa1a906929f03b5e331000601b501c51ed1200cc106001a01b501d9010009049401d302000cc72bf309860a80e8c5dab307aba1fff5bf03aaf8979e91028094f4abd701869792a3893cfef184a724cc90cfb10c99b09abb0ae3e5c7a30984e1aff703cbf797e10381cb8ffd0293fadb874f000601b1018f839929e7f6c315848cc10b8292df05fcc7e50380caf70198f4e171a4d525e1c724d19716d4910aa69f2a000501b101b501000601b101e31ed1200cc706001a01b101d2010005048e01d102000cc92bf509860a82b4cac99d07acb7d0a4d103abbc98eddf0280bddbdbb90186acc2a9e73d88ccd8e924d1fae8bf0c9ba8f8950ae5c1aead098699d39903ccc0ba8f038288c6b30294a6d6894f000601ae019ba7d729eecb8d1587b9af0b83f3b105fdc1cb0381889901998d8f71b6db25e7c924d19716d7df0aa7f106929f03b7fb30000501ae013eed1ed1200cc907001a01ae01d0010006078301cd2bf909860a85ccd4a6f107aee2f182f503acc49c8cfb02818faabafd0186d7a2b7a33d9c8481ed24ddcf9adb0c9f9ab3c90ae8f8fcc109898a99dd03cdd2feeb038383b39f0294fecc8d4b000601af01b3f0d329fbf4a1158e938b0b87b4d505ffb597038282dd0199bdeb71dae725f3cd24d19716defb0aab9506929f03b98730000601af01811ed1200ccd06001a01af01cb01010000010700810dc502000cd32bff098607b2a3e290ab03ae90a0fbe5028289e0caa3018797b2cbbd3db996ffb324ef8de6850ca584ccd70aee8cb1df098db383c303cfaee5f50384bbd6c1029682bd9353000601ab01d8de8d2a8ff1ff159899d50b8cd6cb0682a2c90383bac3019a86f57290f92685d324d19716e9e50ab08b06929f03bad930000601ab019f1ed11f0cd306001a01ab01c4010200000dc302000cd52c81098607b3b9b2bfbd03aed4a2cbb30282b2c7fa850187ace2d29b3dc2f2d3f524f4f7ff930ca6fdaab10aefe898e9098eeba6e503cff888a30384f98cf70296aeb8954f000501d0014de582cb2a96c6c9159bc6c30b8eb79d06839caf0383f7e5019a9fa372a2ff268bd524d19716edb328000701d001bb9f02000601d001a91ed11f0cd506001a01d001c2010200001d0514180c0c130203181006010811011000000001105018150101030c0b0a24000a06a8010cdb2c87098607b6faa3ccf303b0a0a7ba9d0283acfe89ab0187ecf2e6b53de085d1bb2586b6cabd0cace7c3bf0af4fbce8709939490cb03d1d3efad0386b1b0990297b2a99b46000601ab0189f0852aaac4a715a5cd8d0b93d993068689e10385afcb019ae8ad72d991269ddb24d19716f89d27000701ab01bcf102000601ab01c71ed11f0cdb06001a01ab01bb010100000db102000ce52c91098607bce6b5b8cd03b2f4afc8a30284f982f8950188d7e3888b3e90cff88525a3c9c8830cb6c398810afdc6d1b9099aadc0f503d4c29b930388e4c0a702998e90a54f0005019c014ec7a6bb2acbeb9915b6adb30b9cbcad068aeadf0387e1f5019be2937caeed26bbe524d197178aa3280007019c01bfcf020005019c013ff91ed11f0ce507001a019c01b001020000000cf92ca509860288918cd5e9018aadc3cbb73ef1e4c59925ddefc38f0cc9fac1850b8edcd89d09a8e0a1c903da9ef2df038dcae0c3029cc5deb9400006019c01c293a72b8eb8fd15d7edff0bae82e10694acdb038cc6c9019dd5df7caeed26f7f924d19717aeaf270007019c01c58b020006019c01dd1ed11d0cf906001a019c019b010005019c010cff2cab098602898bc2e58f018aedd3dfd13f8ef7c2df25efae8eb90ccfe4da930b93f08dbb09ad898baf03dbfad9e9038f8383e5029dc9cfbf3a0006019601e780e12ba2b6db15e1f4c90bb3a4d706979a8d038dfeaf019e9ee97caeed2789ff24d19717b999270007019601c6dd02000501960140fb1ed11d0cff07001a019601950100050196010d832caf0986018b98b3ed8d3fa2aeebe325fb82c0d50cd3d695c70b97a7dbcf09aff9d1f303dd8d9ec5038ffdf0d1029ea1c5c301a0a8b2c14fffc9dd2bafdfef15e8cea50bb6e5fb06998dd9038ef8f3019ecfc57caeed27968324d19717c0b50d94e706929f03c7e901d6b770a9418f1ed11c0d830c970a9b0983038101e701a5694d372321150f0b07050301130d910101019300390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block18 (.nil))
      33 389 0xe85020100000e810800050601f70100050601f10100055401e1020c0130011816012c02030c0302061000055a01df0100053301db02025304010205010a0f1106010c0108010102121500055c01d502011e0523021701181809080403010e050dd31400052701d10100050601cd0100052101c702190f4409041b0f0218020c000501010110050dc5020300000dc30b00051c01bd021a01311816010d090a10010c010c0e050200000db117000506019d010005060197020100000d93020109003601010801bc010e8502000c9f2bcb098615bbd4a9d48509e0f7e4b1eb0793f1b8c6d703a0a7f6e5f901f9e4e0f0af0182ebd19cb13bbcc7e9ff23d7c4d9990bf2c1c8b30ac1b9b9db08e7fbeecf03c0bde8c902f7fecfc5028d8bbedf7aa890f14b99a9c128e2dafb14c18ba90adf85f705e9c3ed02f781cf01958dc96ebbdd24e99f24d197168bf90a85b706929f03acbd01d6b770a93d9b1ed1210c9f0c970a9b0983038101e701a5694d372321150f0b07050301130e84010201b400070101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block19 (.nil))
      33 203 0xe87020100000e810800050601f70100050601f10100055a01e102070461010b020c110402011008010e050ddf1400053b01db0215040202141f0e0a0d0402020101012808090f01141700056001d502040403184003010101010f1b070b02030105010214050dd31a00052301d30100050601cd0100051d01c70204041327100b0c012e0b10010c050dc5020300000dc51800051e01bd020e070710032e1c010101290f0107080110050200000db319000506019d010005060197020100000d93020109003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1553,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2269 0x1009012e022901030101010821040315010101011415000701e1010dfd02000cab2bd1098615c685d9d58f09e5d485ecc10797acc8c78503a1f1acceeb01faddcdfc8d0183aaf88a933bd9aaf8fd23e8e6c8cb0bf8a298990ac6c4b49108f0cdc29b03c296e6db02faef9689028e8dd79d56000601da01e384b528f6b7f114d598bd0ae9c9e305ecacc702f9f19b0195d5db6fa881258dab24bf9116a1cd0a8fa306929f03afe130000601da01d71ed1210cab06001a01da01fc010200002412060f090a09020d21050d0b010e000000011108212002010101010d0c16040a0d27000c079e01af2bd5098609e8eac6c6cd0799d6d5efc103a2f8ececef01fbaef4c1a90183d5c38ff73becd8d8d923f4b59bcf0bfc91dec50ac9faa9dd08f3be88df03c3a8e39f02fbea82f5028ee5a1f94b000501b1014bfbcdb12983dabd14dbf2990aed8b8705ee9f9b02faebdf0196869f6fcc8d2599af24bf9116a8e90a92c706929f03b0ed31000501b1013deb1ed1200caf07001a01b101f701000502df01e702000cbd2be3098609f3f9a981f707a1ea84bd9303a6d38dd5fd01fdcbbbb3cb0184eac9e4953cb0b8e7db249d88be9d0c89d894df0ad5f785a708fdc7ffcd03c7a7d78d02ff97ffef029197e7bb4f000601ae01d1cce329b293c714f3ac9b0af9afc505f4f0c102fe98cd0197b08d70cab725c3bd24bf9116c28b0a9e8506929f03b4d730000601ae01b11ed1200cbd06001a01ae01e601000607a201c12be7098609f78fe9dc8307a49491e5cf03a7dacdf48101fe9ce1f8e701859594e9f93cc3e6c7b724a8d791a10c8dc7db8b0ad9acfaf30980b8c69103c8b9d3d1038092ecdb0291efb2974b000501b1014cea95df29bfb69314fa85f70afcf0e905f6e39502ff93910197e0d170eec325cfc124bf9116c9a70aa1a906929f03b5e331000601b101c51ed1200cc106001a01b101e1010100000ddb02000cc72bed098609fbf1cae39507a7d3a5e2a903a9a5eea18701ff96dbe0d10185d585b2cf3ce0eb978124ba8d8de70c93af84cd0adebdeba50984e1aff703ca94ceb70381cb8ffd0292f2e2a155000601b2018f839929d3aa8515848cc10b8292df05f9cf930380caf70198a9b771a4d525e1c724bf9116d4910aa69f2a000501b201b501000601b201e31ed1200cc706001a01b201da0102030008079301c92bef098609fdbceb909b07a8e8acb6c703a9e9ceb08901ffbfaf839f0185eaaaf5c13ceac286ef24bff4b7a90c95a6e7e30ae098e68b098699d39903caddccd9038288c6b302939ec7cf4b000601dc019ba7d729d9fbab1587b9af0b83f3b105fac8bd038188990198c1d971b6db25e7c924bf9116d7df0aa7f106929f03b7fb30000501dc013eed1ed1200cc907001a01dc01d701010000080a010301011847190510030c0903011000000018070509010b1b301818030904030303102a000a0ad1010ccd2bf309860a80d3abeaa707ab92b9df8303aaf18ece8d028090d5c8bb018694f5fba53cfdefe6cb24cbc38aad0c9996ae8f0ae3cedbd709898a99dd03cbefc99d038383b39f0293f692ab4c000601b501b3f0d329e79df7158e938b0b87b4d505fcbb91038282dd0198f29d71dae725f3cd24bf9116defb0aab9506929f03b98730000601b501811ed1200ccd06001a01b501d301000905b101cd02000cd32bf909860a85b58cf1b907aed1cddbdd03acbcaefb9302818acfb0a50186d4e6c3fb3d9af4b69524dcf986f30c9efdd7d10ae8dfcc89098db383c303cdcac4830384bbd6c10294f9c2b54f000601a801d8de8d29fb91e9159899d50b8cd6cb05ffa78f0383bac30199bb837290f92685d324bf9116e9e50ab08b06929f03bad930000601a8019f1ed1200cd306001a01a801cc01000507e7010cd52bfb098607afe6d4affb03ad808f8a950281b3a2d2f30186ea8c86ed3da4cba68324e2e0b0b50ca0f5bae70aeabac6ef098eeba6e503ce93c2a50384f98cf70295a5a7e346000501a8014de582cb2a81e38f159bc6c30b8eb79d0680a0b90383f7e50199d3a572a2ff268bd524bf9116edb328000701a801bb9f02000601a801a91ed11f0cd506001a01a801c901010000000cdb2c81098607b3a5e8acd503aecbafb79b0282ad9cbadd0187a9fccfc33dc1cff5cd24f496acfb0ca6dce4a90aefcbb7a109939490cb03cfeebd8b0386b1b0990296a8d7ed4c000601ac0189f0852a95d78115a5cd8d0b93d99306838cb70385afcb019a9c8b7bf1cb269ddb24bf9116f89d27000701ac01bcf102000601ac01c71ed11f0cdb06001a01ac01c301000801ac01000ce52c8b098607b98f89d1eb03b19e9082a50283f8bce7e3018894b89dfd3df282a4f325919afcc50cb0b3d4970af8929d9f099aadc0f503d2dbb4b50388e4c0a7029883d2d347000501a9014ec7a6bb2ab6edbf15b6adb30b9cbcad0687eb890387e1f5019b95b57bf1cb26bbe524bf91178aa328000701a901bfcf02000501a9013ff91ed11f0ce507001a01a901b7010103000701a901a302000cf92c9f098603b6c3d198b902878efdc1ef0189e9afbaf13ed2e783bf25cba49bd90cc3e1b3f30b899fe99b09a8e0a1c903d8b5a389038dcae0c3029bb9c89f43000601a301c293a72af99abb15d7edff0bae82e10691a8ad038cc6c9019d88897bf1cb26f7f924bf9117aeaf27000701a301c58b02000601a301dd1ed11e0cf906001a01a301a201020000010700810d9d02000cff2ca50986028888f7a9d9018aa9a083c73eefebd38925dcda989f0cc9c8ddb50b8eb0d9cd09ad898baf03da909def038f8383e5029cbcf8a9470006019f01e780e12b8d8ead15e1f4c90bb3a4d7069494ab038dfeaf019dd0ef7bf1cb2789ff24bf9117b999270007019f01c6dd020005019f0140fb1ed11d0cff07001a019f019c010200000d9902000d832ca909860288da9deef5018ad3eb89ab3f8399b2e525e8a8eba30ccdb8a3e10b91e6cf9909aff9d1f303dba29ab3038ffdf0d1029d94c385019fd9b5d74fffc9dd2b9ab0f915e8cea50bb6e5fb069686ff038ef8f3019e81b37bf1cb27968324bf9117c0b50d94e706929f03c7e901d6b770a9418f1ed11d0d830c910a9b0983038101e701a5694d372321150f0b07050301130d98010201a200350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 165 0xe9902000506018d020100000e890700053901ff021e192d111b0202030605080202020e050dfd020300000df902270c270201010202010c0c11070c01020208122e00053001e70100050601e30100050601db0100050601d90100051e01d5021b0213241305090903023f010205010210050200000dcd1900050601cb0100050601c50100050601b90100050601a301000506019d020100000d9902010900410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 203 0xe9902000506018f020100000e890700053901ff02185204073201020c030403010c050dfd1200056301f90211040501010a3e10010202032d01020908020204141700053001e90100050601e30100050601dd0100050601d90100053501d5020201011918160c06050219180908040410050200000dcf021c14014407180a0e0e0702020c050dcd2a00052d01cb0100050601c50100050601b90100052101a502151a3903020402021b070a130406010210050da3020300000d9d020100000d9902012400410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1549,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2278 0xe8302000cab2bcd098615bef8b5a09309e2b6de82fd0794fdbcb5b103a0e7ca80ff01fa8af99a990182ffd1e3873bc5d3dbc923dcff83df0bf4aaabf50ac387948d08f0cdc29b03c182b1af02faef9689028db4d0e956000601e401e384b528e8f8ed14d598bd0ae9c9e305eab5eb02f9f19b0195a4af6fa881258dab24b38d16a1cd0a8fa306929f03afe130000601e401d71ed1210cab06001901e4010e8201020000041d150301870403022b0203080e030e000000050403020108040c18018d0201271c02020101122d000b04c501af2bd1098615c5f4b6adf709e5cc98dad90797a6e7b9fd03a1eeddc8f301fadc84f8c50183aa8ee3db3bd8fb8ab523e8c9ecd30bf898cef10ac6bbf9a908f3be88df03c293fde302fbea82f5028e8bfed551000501ae014bfbcdb128f6978914dbf2990aed8b8705eca7ef02faebdf0195d4e36fcc8d2599af24b38d16a8e90a92c706929f03b0ed31000501ae013deb1ed1210caf07001a01ae01fd01000604bf01bd2bdf098609f0d7a68ddb079fb7be8a8703a5c7e284c901fcf7ee82df0184bee4a6813c9cc4eeaf24918fdbe90c85dac9a30ad2b4dbcb08fdc7ffcd03c691c99902ff97ffef0290bddf8f4b000601b101d1cce329a4c0eb14f3ac9b0af9afc505f2f6fd02fe98cd0196fe9970cab725c3bd24b38d16c28b0a9e8506929f03b4d730000601b101b11ed1200cbd06001a01b101eb01000508d001e702000cc12be3098609f3ece0e5b707a1e0e98ed303a6cef5ccbd01fdc8f9e18b0184e9a1a6d53cafec9d9b249cdac4dd0c89c8ec9f0ad5e9c0e70980b8c69103c7a395cd038092ecdb0291958cfb4f000501e0014cea95df29b1df8714fa85f70afcf0e905f4e98102ff93910197aecd70eec325cfc124b38d16c9a70aa1a906929f03b5e331000601e001c51ed1200cc106001a01e001e6010200001b041a03300408020104041918050705010301010101160000000505184701150303060d020315010e2e000a0dc2010cc72be9098609f8ccf8e98107a59ee9d5c503a899d2f8ab01fec2cbaecd0185a8fce7d33ccce7a3bd24ae8ae28b0c8faea0d90adaf8d8d10984e1aff703c8fdc89b0381cb8ffd02929891dd4c000601ae018f839929c5ccb115848cc10b8292df05f7d4870380caf70197f79b71a4d525e1c724b38d16d4910aa69f2a000501ae01b501000601ae01e31ed1200cc706001a01ae01df010006049101c92beb098609fa97d694ef07a6b3bf97eb03a8dd9cdca501feeb919de30185be9ba7fd3cd6bafaf324b3f096c50c91a5b2970adcd38b9f098699d39903c9c6aeb5038288c6b30292c3e8d34b000601b5019ba7d729cc9bbf1587b9af0b83f3b105f8cd890381889901988fb571b6db25e7c924b38d16d7df0aa7f106929f03b7fb30000501b5013eed1ed1200cc907001a01b501dd010103000709bc01d902000ccd2bef098609fdad90eccb07a8dcea9cb703a9e4b0a49901ffbc9cfc8f0185e8d8a8d13ce9e2a9df24bfbaffb90c9593d5930ae087f0bb09898a99dd03cad7fae9038383b39f02939b96bf4f000601ae01b3f0d329d9b9db158e938b0b87b4d505fabf8d038282dd0198bfe971dae725f3cd24b38d16defb0aab9506929f03b98730000601ae01811ed1200ccd06001a01ae01d801000605b201d32bf509860a828da8f09507ac9aeae3a903abaf8dd0870280b5eec9d10186a8b3e9cf3d86ddb08124d0eb9ce70c9af989cd0ae59788a5098db383c303ccb2adb70384bbd6c102949e9ba14b000601ae01d8de8d29eda785159899d50b8cd6cb05fdaa930383bac3019988b77290f92685d324b38d16e9e50ab08b06929f03bad930000601ae019f1ed1200cd306001a01ae01d101010000000cd52bf709860a83d8869c8307adafc0a5cf03abf2d7b4810280deb4b8e70186bdd2a9f93d90b187b724d6d0d1a10c9cf09b8b0ae6f1baf3098eeba6e503ccfb93d10384f98cf70294c9f29752000501ab014de582cb29f3f693159bc6c30b8eb79d05fea3950383f7e50199a0d17bc8df268bd524b38d16edb328000701ab01bb9f02000601ab01a91ed1200cd506001a01ab01cf010100000dc902000cdb2bfd098607b0edc0ecc103adbdb4dfef0281d88686a90186fdadeaf73dadac8dd924e880eecf0ca2d5cfc50aec80d2dd09939490cb03ced5c69f0386b1b0990295ccf6f94f000601ab0189f0852a87e3bd15a5cd8d0b93d99306818e9b0385afcb0199e99f7bc8df269ddb24b38d16f89d27000701ab01bcf102000601ab01c71ed11f0cdb06001a01ab01c8010200000dbd02000ce52c87098607b6d4ecb7ff03b08fa5d3d10283a2e3b2970187e7c6acc93dddcec2e72584fbf4f10caca9a6fb0af4c4cfe3099aadc0f503d1c1c5a10388e4c0a70297a7a9c74f000501a2014ec7a6bb2aa8ef8315b6adb30b9cbcad0685eba50387e1f5019ae2a17bc8df26bbe524b38d178aa328000701a201bfcf02000501a2013ff91ed11f0ce507001a01a201bc01000503f8010cf92c9b098603b5b387bb950286b89e89f30189bbf7afed3ebe93ad8325bef281b50cbfd0d5e70b85ccc9ef09a8e0a1c903d799c3a5038dcae0c3029adc8ee340000601b301c293a72aeb868f15d7edff0bae82e1068fa5b9038cc6c9019cd4a57bc8df26f7f924b38d17aeaf27000701b301c58b02000601b301dd1ed11e0cf906001a01b301a7010100000c0a0101121532043f0304060c12000702c7010da102000cff2ca109860287b1efd7b50189fbd2f0eb3edb8eb3a525d0a29ee30cc5b68aa10b8adbe1d909ad898baf03d8f3f5f3038f8383e5029bdf93c53e000601a301e780e12afef3b915e1f4c90bb3a4d7069290bf038dfeaf019d9cf37bc8df2789ff24b38d17b99927000701a301c6dd02000501a30140fb1ed11d0cff07001a01a301a001020000010700810d9d02000d832ca50986028882fbb5e1018aa68ff1bf3eeeb5e29125dbed87d70cc9a4ad9d0b8e90c6f509aff9d1f303da85c2a7038ffdf0d1029cb6c1b1019fa4e2bb4fffc9dd2b8c91d515e8cea50bb6e5fb069482c3038ef8f3019dcda77bc8df27968324b38d17c0b50d94e706929f03c7e901d6b770a9418f1ed11d0d830c8d0a9b0983038101e701a5694d372321150f0b07050301130d9c010201a600350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1549,2,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 195 0xea702000506019f01000506019301000506018f020100000e830700051a01ff020a110e182f250c11010402010c0f00052a01ed0100050601e90100052401e10217010d241812010214180403020a0611000601010116050200000ddf0800050601d90100050601d30100050601d10100050601c90100050601bf0100050601a9020100000da30211130530181e10010115010101010e050da1020300000d9f021a010130180c030301020101190c1a010204030114050d9d02033b00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 223 0xea702000506019f01000506019301000506018f020100000e850700052001ff0210221608160f040718110705030302040701121500052401ed0100050601e90100051e01e1020f03082b1b150203180a0707090c030110050200000ddf1900052501db021d331f0604030201010f0915030d03010302010214050dd91a00053d01d30100050601d10100050601c90100050601bf0100050601a9020100000da302110402021b17081c010104062a070f040101020214050da1020300000d9f020d0407240c2d021801040d06090d020210050d9d02033d00450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block20 (.cons rankEight1155Head1307component_01Block17 (.cons rankEight1155Head1307component_01Block14 (.cons rankEight1155Head1307component_01Block11 (.cons rankEight1155Head1307component_01Block8 (.cons rankEight1155Head1307component_01Block7 (.cons rankEight1155Head1307component_01Block23 (.cons rankEight1155Head1307component_01Block22 (.cons rankEight1155Head1307component_01Block21 (.nil))))))))))
      33 572 0xc972bbd098615a38e91f68b09d5e3c2aa85078bda85fcd9039ccbebb8d701f7c78da2810181d680ed9f3af8c69ab123aedda9b70be4f4b8bd0ab5b6e89508e29ae1c703bcbcf88702f688f5ed028ad7e1d1799ca0df4ae897c928b48af514b3d7f10ad883af05e2efa302f58cc70193e3876df3c524d19724bf9115fdc109feef06929f03aaa50188000501b6013cf31ed1210c9707001a01b60197010100000e8d02000c9f2bc5098615b18ae1e8f309dc90c3de9d0790aea0cdd1039edaebf4df01f8e9daacb90182ab96f8e73b9fa1d9e923c5facfbf0becd3c5950abca2d3ad08e7fbeecf03bee0f18f02f7fecfc5028c86f78979ebf0a74b99a9c128ced08d14c18ba90adf85f705e6d4cb02f781cf0194c48f6ebbdd24e99f24bf91168bf90a85b706929f03acbd0190000601b3019b1ed1210c9f06001a01b3018c01020000000ca32bc9098615b88989e2a709dfa784b8a90792d8adf68d039fe2ac92e301f9bb80f1d50182d5e1fecb3bb2cfb9c523d1c9a2c30bf0c38bc10abfd8c8f908eaecb59303bff2edd302f8f9bcb1028cdec1e57a93d88b4bb1f2bd28dbf2d914c7e5850ae2c79b05e8c79f02f7fc930194f4d36edfe924f5a324bf911693950a88db06929f03adc901d6b770a93daf1ed1210ca30c910a9b0983038101e701a5694d372321150f0b07050301130e870101b500134c010dc30200050601bf0100050601b70100050601b50100050601b10100050601a90100050601a70100050601a1010005060197020100000d81020109003f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1543,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2405 0xe8b02000cab2bc7098615b4a4bed0d909ddcae2a4d70791b6ea9af3039f98f68c9d01f98efa87ab0182bed8a8b53ba890efbb23cba3dcbd0beeb6c9bf0abdeba48708f0cdc29b03bfa3e1ad02faef9689028caf879b56000601b401e384b528d4daa714d598bd0ae9c9e305e7c3e102f9f19b0194daad6fa881258dab24a18716a1cd0a8fa306929f03afe130000601b401d71ed1210cab06001a01b4018a010006049301af2bcb098615bb9d85bd8509e0ded3f8eb0793df81e9d703a09fc6d2f901f9dfddcbaf0182e980a1b13bbbaed4ff23d6e8e6990bf2a2f7b30ac19eb0db08f3be88df03c0b4e5c902fbea82f5028d8689df51000501ae014bfbcdb128e1f1fb14dbf2990aed8b8705e9b4ed02faebdf01958ac96fcc8d2599af24a18716a8e90a92c706929f03b0ed31000501ae013deb1ed1210caf07001901ae010e850200051283010cbd2bd9098609ebe4a1dfb1079bebd4bdb503a3f6e0cabb01fbfab9f9bd0183fd8c88e33bfed6f8ad23ff9ac89b0bffde98890acd919d8108fdc7ffcd03c4b0b4ab02ff97ffef028fb6d2cd4c000601b101d1cce3299084e114f3ac9b0af9afc505f080d702fe98cd0196b3ab70cab725c3bd24a18716c28b0a9e8506929f03b4d730000601b101b11ed1200cbd06001a01b101f301000502df01ef02000cc12bdd098609eef893b3c5079e93ec8c9903a4fdb1919701fccb9dbdc10184a7b481df3c91f4ddf1248adfd1f70c83cac5fd0ad0c4a9d50980b8c69103c5c1b8c7038092ecdb02908dd5914f000501ae014cea95df299d9cb514fa85f70afcf0e905f1f1e302ff93910196e3c770eec325cfc124a18716c9a70aa1a906929f03b5e331000601ae01c51ed1200cc106001a01ae01ee010006079a01c72be3098609f3d5fdf1e307a1d08fc2af03a6c7a9fba101fdc4b2e3c70184e6eff7993caee1b697249c87a0c10c89ad8aeb0ad5d0fcd30984e1aff703c79afef10381cb8ffd02919098f74b000601b1018f839929b0fff315848cc10b8292df05f4dbb50380caf70197abf171a4d525e1c724a18716d4910aa69f2a000501b101b501000601b101e31ed1200cc706001a01b101e701000504bb01e502000cc92be5098609f59ff6dbed07a2e49ba9e103a78ad29ecf01fdece4c5c90184fc83f3d73cb8b0a8f924a1e9e5af0c8ba3a1e50ad7aac2fd098699d39903c7e3c0ff038288c6b30291bbda994f000601b1019ba7d729b7cbdd1587b9af0b83f3b105f5d3fb038188990197c3ff71b6db25e7c924a18716d7df0aa7f106929f03b7fb30000501b1013eed1ed1200cc907001a01b101e4010005079201e102000ccd2be9098609f8b3e8b08107a58cb2f8c503a891a2e5ab01febdc889cd0185a6abecd33ccbce8ebd24adaeef8b0c8f8fcfd90adaddcfd109898a99dd03c8f4c59b038383b39f029292dcdd4f000601d901b3f0d329c4e3b1158e938b0b000501d90183af9b03000501d90197f49b71dae725f3cd24a18716defb0aab9506929f03b98718000601d901811ed1200ccd06001a01d901e0010200001d130194011412090d0c010a0000001702021701210f0f050201010c0c131805011227000a0af0010cd32bef098609fd91d2ee9f07a8c8d6aedb03a9db9bcfb501ffb6ddafd30185e5e7e28d3ce8bae6e324bed6bdd50c94f294c70adfeaa2cf098db383c303cace8bc50384bbd6c1029395a0c34c000601b101d8de8d29d8c6ef159899d50ac9fe9f0585e1c502f1a2b70198bcc57290f92685d324a18716e9e50ab08b06929f03bad930000601b1019f1ed1200cd306001a01b101d9010100000dd702000cd52bf1098609fedbcbd8a907a9dce2968d03aa9ec3f2e301ffdf8f91d50185fafbdecb3cf289d9c524c4b982c30c96e8abc10ae1c3e8f9098eeba6e503cb96cdd30384f98cf70293c0e1e555000501a8014de582cb29df92d9159bc6c30b8eb79d05fba79f0383f7e50198d4d37b8bbd268bd524a18716edb328000701a801bb9f02000601a801a91ed1200cd506001a01a801d601020000000cdb2bf7098607ad9985cca303abe8bcdced0280d8a4b7db0186bab7d4853d8ef6b1eb24d5e0d18d0c9ccaf0af0ae6d0bbf709939490cb03ccf093fd0386b1b0990294c3a5cb4c000601af0189f08529f2f69715a5cd8d0b93d99305fe90f10385afcb01999cfd7b8bbd269ddb24a18716f89d27000701af01bcf102000601af01c71ed11f0cdb06001a01af01cf010103000605c0010dc502000ce52c81098607b2fdc0d19d03aeb9868dd30282a29da1e50187a49bc2bb3dbf80efd524f2cda9b30ca699e3910aef909bc9099aadc0f503cfdadec30388e4c0a702969cebf54a000501a5014ec7a6bb2a93f1a915b6adb30b9cbcad0682ebcf0387e1f5019a95c37b8bbd26bbe524a187178aa328000701a501bfcf02000501a5013ff91ed11f0ce507001a01a501c401000501a501af02000cf92c95098603b3da98ef9f0285b68ef5f90188f7e39fa73e9f95eba925aca6d9ff0cb9b7c8d50b808fdaed09a8e0a1c903d5aff3cf038dcae0c30299cff8c943000601a501c293a72ad5e7cd15d7edff0bae82e1068ca18b038cc6c9019c86cf7b8bbd26f7f924a18717aeaf27000701a501c58b02000601a501dd1ed11e0cf906001a01a501ae01000501a501a902000cff2c9b098603b5a491d9a90286afa49bff0189b79f94e13ebc82c3cf25bdcea8c90cbf9a8dc30b859cadeb09ad898baf03d789b9f9038f8383e5029ad2bcaf430006019f01e780e12ae9cb8b15e1f4c90bb3a4d7068f8add038dfeaf019ccef97b8bbd2789ff24a18717b999270007019f01c6dd020005019f0140fb1ed11e0cff07001a019f01a8010200000da502000d832c9f098602878087e0830189e1c78ddd3ecfa0a99325c993b2a50cc386bbb70b88cfbabf09aff9d1f303d89abe95038ffdf0d1029ba9bef343000501ca014fffc9dd2af6e2df15e8cea50bb6e5fb0690fbe9038ef8f3019cff957b8bbd27968324a18717c0b528000701ca01c7e902000601ca018f1ed11d0d8306001a01ca01a401020000170a1a0a0f2b3b07050201040c00000023010b0c01180b17080302010a02310c1026000701a701010700810000000d852ca109860287a8b9c2850189f6db8a9b3ed8ef9bf525cef5f7930cc4fcd2b10b8aa980e909b1b1f59503d8e380a30390bba787029bd58095019ed5e5d1508bee9b2afdaec915ebfb930bb8c6cd0691f4af038fb695019d97a37b8bbd279c8524a18717c4830d94e706929f03c8af01d6b770a941991ed11d0d850c870a9b0983038101e701a5694d372321150f0b07050301130da1010101a000370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1543,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 150 0xea702000506019b01000506019701000506018b020100000e870700050601f50100050601ef0100050601e90100050601e70100050601e10100051c01db0205060d0c132b05020318240902020e050200000dd71700050601d10100050601c50100050601af0100050601a90100050601a5020100000da3021105011910081602360b0501010d060203011205021d00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1543,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xea702000506019d01000506019701000506018d020100000e870700050601f50100050601f10100050601e90100050601e70100050601e10100051c01db021406181404071b0e2d050e0302040e050200000dd91700050601d10100052101c7026f062310180b020407280106010f090110050dc5020300000db11c00050601a90100050601a5020100000da302060405010c0409140418170130040507030202021405021f00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1531,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2304 0xcaf2bbf098615a5eea3dba109d783cab58f078ccfb6c98b039d8198e78501f7e78ef1830181e6e39cdd3b8095ea9323b3a6d9a50be6b7c8b70ab6e39fbf08f3be88df03bcf6b59502fbea82f5028afa9ff353000501ae014bfbcdb128b9a7df14dbf2990aed8b8705e3cee914000501ae0193f6956fcc8d2599af23fcfb16a8e90a92c706929f03b0ed18000501ae013deb1ed1210caf07001a01ae01950100060db401bd2bcd098609e1fe9982dd0794d481a49103a0d4ddd69f01f9ffd1e6f90182f9dbcea73bc2fb8ca923dbb0a0ff0bf3e5b5d50ac2ca9fed08fdc7ffcd03c0ee8acf02ff97ffef028da8b9c94b000601b101d1cce328e78ccd14f3ac9b0af9afc505ea948b13000601b1019dcf70cab725c3bd23fcfb16c28b0a9e8506929f03b4d717000601b101b11ed1200cbd06001901b1010e83020005038d01ff02000cc12bd1098609e58ef8cfe10796f9f287a503a1daa89acb01facfe4f6ad0183a3d9b7f33bd685df9d23e6e9ecab0bf7cdf9b90ac5f9fbb10980b8c69103c1fdfebb038092ecdb028dfee5bd4f000501dc014cea95df28f4979114fa85f70afcf0e905ec83a714000501dc0195cdbb70eec325cfc123fcfb16c9a70aa1a906929f03b5e318000601dc01c51ed1200cc106001a01dc01fe010200000e051d182d032b0301010c0203020514000508fb011b0402020118180c0c1701180512011910000c079f01c72bd7098609e9e88883a7079ab2db9c8303a3a2d8818d01fbc881cdbb0183e2d696a53bf2d5dbcb23f8809dad0bfdaadf8f0acb81c4d70984e1aff703c3d5ec9d0381cb8ffd028f80a7ab4b000601b1018f83992987e6f715848cc10b000501b10180fcf103000601b101959d71a4d525e1c723fcfb16d4910aa69f11000501b101b501000601b101e31ed1200cc706001a01b101f701000502e301f502000cc92bd9098609ebb0b7e9e9079bc5d3cdcd03a3e5bda3a301fbf08b95950183f7d58b8b3bfc9b858523fddd83830bff9f81810accd9b2b9098699d39903c49de693038288c6b3028fabbda54f000601b2019ba7d7298eac991587b9af0b000501b20181e2ff03000601b201ad9371b6db25e7c923fcfb16d7df0aa7f106929f03b7fb17000501b2013eed1ed1200cc907001a01b201f40102000001070081000ccd2bdd098609eec197b6ed079debc4b0e103a4eb87e7cf01fcc09ea4c90184a1d2f4d73c8fa5d7f9248996ceaf0c8387c4e50ad0898dfd09898a99dd03c5add9ff038383b39f029081e99956000601b101b3f0d3299bb6dd158e938b0b000501b10183af9b03000501b10196dcff71dae725f3cd23fcfb16defb0aab9506929f03b98718000601b101811ed1200ccd06001a01b101ef01000508e001e902000cd32be3098609f39aa6eab307a1a4adc5bf03a6b3b7ce9101fdb8bafbd70184e0cfd3893cabf5d4a7249aacffb10c88e4aabb0ad590d7a3098db383c303c785c7e10384bbd6c1029183ab874f000601b101d8de8d29af86c3159899d50abfbab30585e1c502eeb2eb0197a4e17290f92685d323fcfb16e9e50ab08b06929f03bad930000601b1019f1ed1200cd306001a01b101e801000508d401e702000cd52be5098609f4e2d6d0f507a2b7a5f78903a6f69cf0a701fde0c4c3b10184f5cec7ef3cb5bafde124a089e5870c8ad8ccad0ad6e8c585098eeba6e503c7cdc1d70384f98cf70291aec1814f000501da014de582cb29b5cbe5159bc6c30b8eb79d05f5afb30383f7e50197bcd77a90f9268bd523fcfb16edb328000701da01bb9f02000601da01a91ed1200cd506001a01da01e601020000020701021b18390d0229030103010e000000070102020c0c180c0c0a0e18181303031028000b01e001db2beb098609f9bbe684bb07a5f08f8be703a8beccd6e901fed8e19abf0185b4cba6a13cd28afa8f24b1a096890c90b5b2830adbf08eab09939490cb03c9a5afb90386b1b0990292b082ef4b000601da0189f08529c99bcb15a5cd8d0b93d99305f8969d0385afcb019884b97a90f9269ddb23fcfb16f89d27000701da01bcf102000601da01c71ed1200cdb06001a01da01df010100000b2419180e0a2d0a090202010101010110000000180a01010b0d4103020218050e0202030a080203142e000a06c3010ce52bf5098607abcee983d903ab8cc781d70280a191818101869dc5ee9f3d81e5c9b124cdf092b70c99fadbbd0ae4a7b395099aadc0f503cc8d91870388e4c0a7029487f0d146000501a8014ec7a6bb29e9f5f515b6adb30b9cbcad05fceca30387e1f50198fc877a90f926bbe523fcfb178aa328000701a801bfcf02000501a8013ff91ed11f0ce507001a01a801d301000601a801f92c89098607b78c9cf3bd03b0a8bbd7b30283b1f0ce850187efbafe9b3de19ae7f52587908b930cad85aeb10af595fce909a8e0a1c903d1dcd4a3038dcae0c30297b7cc9545000601a201c293a72aabaac915d7edff0bae82e1068698af038cc6c9019aeba37a90f926f7f923fcfb17aeaf27000701a201c58b02000601a201dd1ed11f0cf906001a01a201bd01010000000cff2c8f098603b1f0ebbdf50284aa8da5930188aeb7dccd3dfdeae4a32598a6bc950cb2e294870afa9dc68f09ad898baf03d3b4c285038f8383e50298b98e8346000601a501e780e12abefaaf15e1f4c90bb3a4d70688ff99038dfeaf019bb3857a90f92789ff23fcfb17b99927000701a501c6dd02000501a50140fb1ed11e0cff07001a01a501b7010100000db302000d832c93098603b2f6b682a10284faa0b4c70188d8b5c6993e90f5b79725a3e087c10cb6cad7eb0afdcda1d309aff9d1f303d4c4b5f1038ffdf0d102998fb9f749000501a5014fffc9dd2acc84f315e8cea50bb6e5fb068aeeb5038ef8f3019be2f17a90f927968323fcfb17c0b528000701a501c7e902000601a5018f1ed11e0d8306001a01a501b2010200000db102000d852c95098603b3b99ba4b70285a2a9fca10188edb4baff3e9abae0d125a9bced970cb8bef9dd0affa58fb509b1b1f59503d58cafe70390bba7870299bacff1019db7ebfd508bee9b2ad2ca9515ebfb930bb8c6cd068be683038fb695019bfae77a90f9279c8523fcfb17c4830d94e706929f03c8af01d6b770a941991ed11e0d850bfb0a9b0983038101e701a5694d372321150f0b07050301130db0010201a800330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1531,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xeb70200050601ad0100050601a701000506019d010005060197010005060185020100000e810700051e01f9020f020105193c03020302011609111505101300053201f70100050601f10100050601eb0100050601e70100053a01e102020303081118180f020202151b030c0506021400061a01d502020201580102020101010c0c11060e02020812050200000dbf1b00050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1531,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xeb902111105020f0f080a1719181008010e050eb7020300000ead1b00050601a701000506019d010005060197010005060185020100000e810700051a01f90240010601180a0707090708010c0f00053001f70100050601f10100050601eb0100050601e90100053601e1021b02100b181301150202023a040407011200061801d5020f060401010d4c030202190d1408040410050200000dbf1900050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block27 (.cons rankEight1155Head1307component_01Block26 (.cons rankEight1155Head1307component_01Block25 (.cons rankEight1155Head1307component_01Block24 (.cons rankEight1155Head1307component_01Block28 (.cons rankEight1155Head1307component_01Block29 (.cons rankEight1155Head1307component_01Block30 (.nil))))))))
      16 1414 0x1414010eb5020100000eaf02010a000c079e018d2ba9098615809caba48f09c5f5cdedc1078089b98c850397a799f9eb01f4b18fc98d018081acdd933a97f1b5fd22f4ddd3cb0bd1c9f1990aa4ac859108db81b19d03b6e481db02f3d5e5df0287a2b49d77d5bad34aaae19327f1e8f114a2f7cb0acfa09505d9b3c702f2da9d0191f0db6d99a724b38d24a18715ebbb09f6d506929f03a7c70186000601b301c11ed1210c8d06001a01b301b3010103000605eb01ad0986158794f290bb09c989bfc1d50782b1d0dae90398adeac0c701f581f38d910180abd4d68f3aab8f9bc12380a2dda70bd5b69f8d0aa7df91e53b000605eb01b7f585f704000605eb0187f9b6e177fd81cf4ac3aa8f27ff80c510000905eb01dba4d303000605eb01a0f702000705eb01a18702001805eb011a01b301ad01010000000c9708000604b801c9dcb2fd09cde7a9fff30785edf490ff0399f7e3aad101f5fb88b3970180eb90cbc93ac7fbf3e72391caabf10bdb98e3fb0aacebe4e336000605ee01b9cecca104000605ee0188fbfac778b8ac8908000505ee0192e48303000905ee01de8ea503000505ee0192e9a103000705ee01a18702001905ee018701001e04b8019b01000505f201bb0986159fbaea8bd509d48f8da89b078abea3aec7039c8584b88901f79ccfbb9f0181bfe0bdc13aeeb7beef23a8d4bfa90be2f1bfe30ab3d1fe8b3b000605f201bbf0d4d904000605f2018aa9ffcf7987ba8108000505f201ad93ab03000905f201e1f0bd03000505f20193c9d903000705f201a18702001805f2011a01b7019a01000505f2019501000505f201bf098615a6b3b0f88109d7a2fefcaf078ce6bafdab039d8bd4fee501f7edb2ffa30181ea88b6bd3b81d5a4b323b499c9850be6ddedd70ab7858adf3b000605f201bd81d8f504000605f2018b818293019ed5e5d109000505f101baaaff03000905f101e3e1c903000505f10193f9f503000705f101a18702001905f1018701001801cb019401001d05f1010c912bb309861591d2ae86c909cdeba0c8e70785f0e4d7c30399f98aedcd01f5fbecf4fb0180ebc59ee53ac893eb8b2391d8d9ed0bdb9dc8cf0aacf0829708ddf1f7e103b9d080dd02f4d0d2cb0288fce6eb78b8dda54ac3aa8f2892f4b714a9d1a70ad2e1b905de90d102f3d4e10192e9dd6dbdb324bf9124b38d15f2d709f9f906929f03a8d30187000601b601d51ed1210c9106001a01b601a5010100000e9d02000c972bb90986159c8cafdb9f09d2cbb8ccb10789aee59eb5039bc3e899bb01f6f5bec2bd0181aba0dfe33ae58ef1ad23a388f79b0be182fd890ab1ff9a8108e29ae1c703bbaab3ab02f688f5ed0289ffebcd78f4a5a34ae897c928a6e1e114b3d7f10ad883af05e0fbd702f58cc70193b2ab6df3c524d19724b38d15fdc109feef06929f03aaa50190000501ba013cf31ed1210c9707001a01ba019c01020000010700810e9302000c9f2bc1098615aa84b1f6e709d8f6adfbe9078e81bba7cd039dd28fa9a301f897d5ff950182809ae18b3b8bddcf8523ba9ec9830be8dfc3810ab8e8e4b908e7fbeecf03bdcdcc9302f7fecfc5028baec7a579c3dacb4b99a9c128c19e9914c18ba90adf85f705e4dfdf02f781cf019493936ebbdd24e99f24b38d168bf90a85b706929f03acbd0194000601b6019b1ed1210c9f06001a01b60192010200000e8d02000ca32bc5098615b180b384cb09dc8be8d3c50790aae6ac99039ed9a2f19701f8e8e1ddc10182aad7e1df3b9f84fdf123c5e9b1f70beccde5fd0abc9dc9d508eaecb59303bedf98c702f8f9bcb1028c85f59179ebb59f4bb1f2bd28cebcb514c7e5850ae2c79b05e6d1e302f7fc930194c3c76edfe924f5a324b38d1693950a88db06929f03adc901d6b770a93daf1ed1210ca30c8d0a9b0983038101e701a5694d372321150f0b07050301130e8c010201b9001d0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1523,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2153 0xe8f02000cbd2bc5098615afccddb9eb09dbba939aa5078feef4bdf9039ebe86b3b701f8d8b785a10182a290d1ff3b9b9399d123c3bedc970bebea9edd0abbc5ccb508fdc7ffcd03bec1eee702ff97ffef028bf4a8f156000601e201d1cce328cbe79514f3ac9b0af9afc505e6a18313000601e201b9e770cab725c3bd23e4f316c28b0a9e8506929f03b4d717000601e201b11ed1210cbd06001a01e2018e010200001c011910081215020201010101191f070104050114000000260101030302170118090f170113051817021230000b07a801c12bc9098609dec8e6e2c9079293a0d9ad039fc2f7cbc301f9a894c6f50182cbf2b1ab3bae918ae523cef0d3a30befd09be10abef387990980b8c69103bfd182b3038092ecdb028cca9b854b000501b1014cea95df28d8e8f914fa85f70afcf0e905e88e13000602df0194e9b370eec325cfc123e4f316c9a70aa1a906929f03b5e318000601b101c51ed1200cc106001a01b10189010100000e8302000cc72bcf098609e39ee48eff0795c9e382bb03a18aa1afd501fa9fe0e9b301838ac580ad3bcacdf4c323dffbc5f50bf5a997a70ac3f79faf0984e1aff703c1a7dfe50381cb8ffd028dcb86a355000601ae018f839928ecabcf15848cc10b000501ae0180fcf103000601ae01b0e571a4d525e1c723e4f316d4910aa69f11000501ae01b501000601ae01e31ed1200cc706001901ae010e8202000602f301c92bd1098609e4e68df3910796dbf9909503a1ccd9fbdb01fac7cfca9d01839fb5f0833bd48ced8d23e5d4c1bb0bf79c95e90ac5cdfce1098699d39903c1efa9cb038288c6b3028df5ffad4b000601c5019ba7d728f2ecc11587b9af0b000501c50181e2ff03000601c501c8cb71b6db25e7c923e4f316d7df0aa7f106929f03b7fb17000501c5013eed1ed1200cc907001a01c501ff01010000161a15030e080106280317020c1200070385010dfb02000ccd2bd5098609e7f4e1bbb5079980a5abc903a2d1cb93e701fb97ad8bf10183c997cfaf3be78adea123f186b8c70bfb8292ed0ac8fbb7c509898a99dd03c2febd97038383b39f028ecbf1c150000601ae01b3f0d328ffeea5158e938b0b000501ae0183af9b03000501ae0195f89771dae725f3cd23e4f316defb0aab9506929f03b98718000601ae01811ed1200ccd06001a01ae01fa01000605e101d32bdb098609eccadee7eb079cb6e7d4d703a498f4f7f901fc8ef9aeaf018487ea9eb13c83c7c7ff248291ab990c80db8eb30acdffcfdb098db383c303c4d59ac90384bbd6c1028fccdcdf4b000601d601d8de8d2993b0fb159899d50ab8b7eb0585e1c502ecbde30196bfc97290f92685d323e4f316e9e50ab08b06929f03bad930000601d6019f1ed1200cd306001a01d601f3010100001f1d1804072002022e0318010c00000002050c33120401020102010130190e24000a09cc010cd52bdd098609ee9288cbfd079dc8fde2b103a4dbadc3ff01fcb6e88f9901849cdb8e873c8d86c0c92487eaa6df0c82ce8cf50acfd6ad8d098eeba6e503c59ce4af0384f98cf7028ff7d5e94c000501ae014de582cb2999f1ed159bc6c30b8eb79d05f1b4eb0383f7e50196d7af79bfa1268bd523e4f316edb328000701ae01bb9f02000601ae01a91ed1200cd506001a01ae01f1010006048501db2be3098609f2e885f8b307a0ffc08bbf03a6a2d7a89101fdaeb4b1d70184dbaddd893ca9c3aaa72498f599b10c88a788bb0ad4dac5a309939490cb03c6f3c1e10386b1b0990290f8c1874b000601af0189f08529adb4c315a5cd8d0b93d99305f499e50385afcb01979ee179bfa1269ddb23e4f316f89d27000701af01bcf102000601af01c71ed1200cdb06001a01af01e9010103000705a401df02000ce52bed098607a6daaed08103a8eef2a4af01fef5de95e90185c3e28bb73cd8fe859924b5b2838f0c91e681850add8c989d099aadc0f503c9d9b2df0388e4c0a70292cf9eb949000501a8014ec7a6bb29cdf8fd15b6adb30b9cbcad05f8ecdb0387e1f5019895df79bfa126bbe523e4f3178aa328000701a801bfcf02000501a8013ff91ed11f0ce507001a01a801de01020000000cf92c81098607b2908bd98503ae87a89ceb028284b1de8d018794cae8933db7f3bafd24eeabd6cb0ca4e3f2990aedefbe9109a8e0a1c903cfa594db038dcae0c30295fcd99d4c000601a801c293a72a8f81f115d7edff0bae82e1068292c7038cc6c9019a83db79bfa126f7f923e4f317aeaf27000701a801c58b02000601a801dd1ed11f0cf906001a01a801c701010000000cff2c87098607b5c6ce829303afced280fd0282fbfe80cb0187d39db7953dd4b0a4db24ffb6c99d0caabceddf0af2f3d6a709ad898baf03d0fbf28d038f8383e50296fdc4bb4c000601a501e780e12aa2c4c715e1f4c90bb3a4d70684f7c1038dfeaf019acb8d79bfa12789ff23e4f317b99927000701a501c6dd02000501a50140fb1ed11f0cff07001a01a501c1010100000dbd02000d832c8b098603b0d3c399890283cbdbc29f0187fcff96c13de7ae95ef258ae8c0a90caea2eae30af6a1918b09aff9d1f303d28b85d9038ffdf0d10297d3b6cf49000501a9014fffc9dd2aafc6ab15e8cea50bb6e5fb0686e5bd038ef8f3019afad979bfa127968323e4f317c0b50d94e706929f03c7e901d6b770a9418f1ed11e0d833d001a01aa01bc01000901aa01bb02000d852c8d098603b195fbe58f0283f3caa389018891f086973df0ed8eb92590c1bbef0cb095e9a50af7f7eebd09b1b1f59503d2d2cfbf0390bba7870297feafd9019ccec5c5508bee9b2ab6879d15ebfb930bb8c6cd0687dcbb038fb695019b92bf79bfa1279c8523e4f317c4830d94e707949703c8af01f9ef0182f141991ed11e0d850bf30a9b0983038101e701a5694d372321150f0b07050301130dba01020000010700810da302301b19040c070104020101010c050da1020301be00330101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1523,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0xeb902060219380e16043108050eb7020300000eb31500050601a70100050601a30100050601910100051c018b02170318090a2e0501310c010406020e050200000e83020100000e811d00051b01fd021204261f280925011a010a050dfb1000055e01f50100052101f3020501020501011801940d071304301d0d05010212050200000deb1c00050601df0100050601c90100050601c30100050601bf020100000dbd021503301808060102020201011818010c0302070114050dbb020300000da302012800430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1523,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 245 0xeb9020101010101101f11085e17092703021710050eb71700051901b30100051901a9022d02100f1204400c08050ea7020300000ea31400050601910100051e018b021005040402171a2c02012e0c0a02010310050200000e85020100000e811f00052501fd020103010201030601114f1841030f3b100a16010214050dfb1a00053b01f50100051c01f3021b1503170170010610090a130b090e050200000deb1700051f01e10210390b0604020117190d080201010e050ddf1400052b01c90100050601c30100050601bf020100000dbd0204062722113601040903010402020e050dbb020300000da302012200430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block35 (.cons rankEight1155Head1307component_01Block36 (.nil)))
      21 1581 0xeed0200050601db0100050601d1020100000ecd02020701020c4a0b0212064502010c3035070112050ecb0203200005068601180da1010bfb2b83098614bec5d0ed9d09a888b0b1d306ea979af9df038dadbae5f101eeb4f089f77cf183ece938e1f68ec72287c6ef910bad97cfdb0a8497c2c308ce86f3eb03ac87ebc102efacfbf90280eb8da774df9da949bc98e526f589e31484e3ed0abfbab305c7cac569000501b2018ea8c16bf6f123fcfb23e4f315cafd09e7f306929f03a2d118000501b2013be71ed1210bfb07001a01b201eb0100050bdb010c872b8f098614d38cdee3f109b1b4ab8abf06f1849fcbfb0390bc8eae9501f0a488cef37deea98aed399aefe28322a9dcd4b50bb8c9c6e70a8e9ff2ef08d6d8c7b703afb5a6a502f29dc2bd0282ece3e375d4adad4a85f3d9279c8f8f1498f1810ac9fe9f05cd94b969000601b901b7a56ce39524a18723e4f315e0d109f1df06929f03a5f517000601b901a31ed1210c8706001a01b901d901000907ba01d102000c8d2b95098614ddb0a5df9b09b68aa8b6f506f4bae1f589039283b892a701f19bd4f1b17eacfbd9ef39b7accbe122bae7c7870bbea2c2ad0a93a48b8508db81b19d03b18c83d702f3d5e5df0283edcf81768ef5af4aaae19327afd1e514a2f7cb0acfa09505cff9b36c000501cf018ffed76d99a724b38d23e4f315ebbb09f6d506929f03a7c718000601cf01c11ed1210c8d06001a01cf01d0010200000401015010183a09020201153119100403031218000802fd01cb02000c912b99098614e49daab1b709b998fbff9906f6df8e90bd039388a9aab301f1ebb2b3857ed6ddb99b39caaabcf522c699be930bc288bfb10a96d1c5e908ddf1f7e103b29b97a302f4d0d2cb0284c3c19576b5fadb4ac3aa8f27bcd3c914a9d1a70ad2e1b905d1e7af6c000601b601aea36dbdb324bf9123e4f315f2d709f9f906929f03a8d317000601b601d51ed1210c9106001a01b601ca010200000ec302000c972b9f098614eec0f1ace109bdeef9abcf06fa95d0b9cb0394cfd38ec501f2e2fed5c37f95b0889d39e6e7a6d322d7a4b0e50bc7e1baf70a9bd5ddff08e29ae1c703b3f1f4d502f688f5ed0285c4acb35a000501c8014ae897c927d0969f14b3d7f10ad883af05d4cca914000501c80190f5d56df3c524d19723e4f315fdc109feef06929f03aaa518000501c8013cf31ed1210c9707001a01c801c2010200002b0114042f01182c04010a10000705de010eb702000c9f2ba7098614fc9afad19909c48ca0bc9706fedea8f0b30396d9b5bedd01f482b9d8eb7fe8f3c6f53a8ce388fb22ee889efd0bcfadb4ff0aa2b0d3c708e7fbeecf03b6909bed02f7fecfc50286f090db55000601b40199a9c127ea99e714c18ba90adf85f705d8a8a113000501b40191d4ed6ebbdd24e99f23e4f3168bf90a85b706929f03acbd18000601b4019b1ed1210c9f06001a01b401b601000602ef01a32bab0986158387ffa3b509c79af484bb078182d58be70397dea6d6e901f4d2979abf018092d5a6a13a9fe0fa8f22f9ba96890bd393b2830aa5de8eab08eaecb59303b79fafb902f8f9bcb10287c682ef51000601bb01b1f2bd27f79bcb14c7e5850ae2c79b05da969d13000601bb0184b96edfe924f5a323e4f31693950a88db06929f03adc917000601bb01af1ed1210ca306001a01bb01b101010000010700810ea702000cab2bb309861590e288c7ed09cdb89b95830785cbadc2cf0399e889878101f5f1d29de70180e698e4f93ac5dcdcb723909e84a10bdadfac8b0aacb983f308f0cdc29b03b9bdd6d102faef96890288f1e7975f000601b401e384b528919f9314d598bd0ae9c9e305ddf29513000501b40192e3d16fa881258dab23e4f316a1cd0a8fa306929f03afe118000601b401d71ed1210cab06001a01b401a601020000000caf2bb709861597cf8d9a8909d0c6eedda70787efd9de83039aecfa9f8d01f6c1afdfbb01818ffac4a53ad8dacdcb239bcffbad0bdec5a98f0aafe6bed708f3be88df03baccea9d02fbea82f50289c7d9ab019ccec5c54bfbcdb1289ea0f714dbf2990aed8b8705dfe09102ecbde30193939d6fcc8d2599af23e4f316a8e90a92c706929f03b0ed01d6b770a93deb1ed1210caf0bf30a9b0983038101e701a5694d372321150f0b07050301130ea1010101b700270101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block34 (.cons rankEight1155Head1307component_01Block31 (.cons rankEight1155Head1307component_01Block32 (.cons rankEight1155Head1307component_01Block33 (.nil)))))
      20 1220 0x73501c702130207180d01220d04050108280f0801010112050ec502031a00141e010ecf0200050601c5020100000ec1020800100a85010c872b97098614e0fdecbcc909b7dc8eb2e706f5d4cee9c30392c9afbbcd01f1c5cfd6fb7ec2f8fce539c1abad8b22c0e6e7ed0bc0a2a2cf0a95868c9708d6d8c7b703b1d7aedd02f29dc2bd02849ae8eb76a3bba54a85f3d927b6beb71498f1810ac9fe9f05d0f6d102f1a2b7019097dd6ce39524a18723fcfb15e0d109f1df06929f03a5f50186000601b901a31ed1210c8706001a01b901cd010103000702ee01c502000c8d2b9d098614eba8a7fae309bcb59de6ad06f98db7fea1039491dfa28f01f2bdecae897f81f5db9739ddfba9b922d1fd98ef0bc5ff88a50a9a8dd5bd08db81b19d03b3af9cbf02f3d5e5df02859caad976deaad74aaae19327ca8e9d14a2f7cb0acfa09505d3ddbb02f2da9d0190dfbf6d99a724b38d23fcfb15ebbb09f6d506929f03a7c70189000601b501c11ed1210c8d06001a01b501c4010200000ebf02000c912ba1098614f299faa49f09bfc5fdb3b106fbb3a8e1b5039597a9e6bb01f38dffbdbd7fabf3c4e339f185fcad22ddb6e49b0bc9e7cc890a9dbdb18108ddf1f7e103b4bf90ab02f4d0d2cb0285f2d6cd7785caa34ac3aa8f27d798e114a9d1a70ad2e1b905d5ccd702f3d4e101918fab6dbdb324bf9123fcfb15f2d709f9f906929f03a8d3018f000601b901d51ed1210c9106001a01b901be010203000602ed010eb702000c972ba7098614fcc4b5e2b909c49f8ce6f706feec91f6930396dfd9ccfd01f4869c94cb7feaf0a3953a8dd5f8db22eecd959d0bcfc4b1df0aa2c4faa708e29ae1c703b696fe8d02f688f5ed0286f498bb77c0b9d54ae897c927eae8c714b3d7f10ad883af05d8b3c102f58cc70191d78d6df3c524d19723fcfb15fdc109feef06929f03aaa5018a000501b4013cf31ed1210c9707001a01b401b601020000000c9f2baf0986158aa7dab5b109cac0cc80ff0783b7f3bcbb0398eaeed5d501f5a6c2b3b30180beebf6ad3ab3eb9ec32385c0abf50bd795b9a70aa9a4b1af08e7fbeecf03b8b6e5e502f7fecfc50288a0f0a358000601b80199a9c12884fdcf14c18ba90adf85f705dc91f913000601b801b6e56ebbdd24e99f23fcfb168bf90a85b706929f03acbd17000601b8019b1ed1210c9f06001a01b801ab0101000001070081000ca32bb30986159199acdeed09cdd1abce830785dde49fcf0399f0b99a8101f5f6d5c2e70180e8e9dff93ac6f5f1b72390f9f7a10bdafdfd8b0aacd48cf308eaecb59303b9c6d9d102f8f9bcb10288f79c975c000601b401b1f2bd2892889314c7e5850ae2c79b05de819513000501b40192e6d16edfe924f5a323fcfb1693950a88db06929f03adc918000601b401af1ed1210ca306001a01b401a501000501b4010cab2bbb0986159efcd1b1e509d3f2eae88b078aa9c5e5f7039bfbcea2d901f796fbe1cf0181bce5b3913aed8b979f23a7ed8df90be2cf84d30ab3b3c3fb08f0cdc29b03bbe6c1a902faef9689028aa3f3ff019db7ebfd4be384b528ac9d9b14d598bd0ae9c9e305e1dfcd02eeb2eb0193c6a96fa881258dab23fcfb16a1cd0a8fa306929f03afe101d6b770a93dd71ed1210cab0bfb0a9b0983038101e701a5694d372321150f0b07050301130e9b010101b100250101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1511,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2417 0xea102000cbd2bb90986159a85e3edff09d1d48abdd10788d7a1a4d5039b9c83bf9b01f6ddcef2dd01819ee097c33adfb7adcd239fd4b4fb0bdff1bca90ab0fecfa108fdc7ffcd03baffc58b02ff97ffef0289e68fed56000601b701d1cce328a2ef8114f3ac9b0af9afc505e0b4b713000601b701a48b70cab725c3bd23c0e716c28b0a9e85110005128101d701000601b701b11ed1210cbd06001a01b701a0010200000e9b02000cc12bbd098615a0ebf3fdab09d4dfcbfee5078af9a6d4b9039c9feed4f701f7acdbffe10181c897e7bf3af2a28c9123aafaedd70be3d3cf9d0ab4a8d8f50980b8c69103bc8dc8a7038092ecdb028abbabb15b000501dc014cea95df28afe3d514fa85f70afcf0e905e2a0c314000501dc0193d3a770eec325cfc123c0e716c9a70aa1a9120005129601e301000601dc01c51ed1210cc106001a01dc019a0102000004012e0a1501090202020242010301010101120000001d1c1b090f0e02030421101502020e2a000a10d2010cc72bc3098609d9b0eea0c3078eacaedc8f039de5cfb5c101f8a3afd3a7018286ab9fb93b8ec299f723bbf4c2e10be9a6ebcb0ab9a7e7b30984e1aff703bde2cd910381cb8ffd028bbb94d74c000601b1018f839928c392d315848cc10b8292df05e582d513000601b1019a9171a4d525e1c723c0e716d4910aa69f11000501b101b501000601b101e31ed1200cc706001a01b1019301000502df019102000cc92bc5098609daf6cf818d078fbdb1b481039ea7c580af01f8caf699e901829b8787b73b97f7c99923c1c7df8f0beb97f5850abafcec9d098699d39903bea9cedf038288c6b3028be5e2b94f000601ae019ba7d728c9ccfd1587b9af0b83f3b105e5f8db13000601ae01b1df71b6db25e7c923c0e716d7df0aa7f106929f03b7fb17000501ae013eed1ed1200cc907001a01ae019001000602df01cd2bc9098609de8290c2a10791dfb6e3e5039fabb0968b01f99a83a6ed0182c4bed7b33baae2a7dd23ccee97eb0beefa87f90abea6f5f109898a99dd03bfb7d1fb038383b39f028cbafdfd4b000601b101b3f0d328d6c1d1158e938b0b000501b10183af9b03000501b10194e0fb71dae725f3cd23c0e716defb0aab9506929f03b98718000601b101811ed1200ccd06001a01b1018b010100000e8502000cd32bcf098609e2d3b2e3ff079592beebbb03a0f190f6d501fa90d6fab3018382d28fad3bc782b5c323dde7ecf50bf4cda4a70ac3a684af098db383c303c18cd6e50384bbd6c1028dbae7a355000601ae01d8de8d28e9f0cf159899d50b000501ae0185e1c503000601ae01a7e57290f92685d323c0e716e9e50ab08b06929f03bad917000601ae019f1ed1200cd306001a01ae0184010006049401d52bd1098609e49993c4c90796a3c1c3ad03a1b386c1c301fab89dc0f5018397adf7ab3bd0b7e4e523e3bb89a30bf6beade10ac4fb8999098eeba6e503c1d3d8b30384f98cf7028de5b5854b000501b5014de582cb28f0aaf9159bc6c30c000509b00186c7d303000509b00195bfb372a2ff268bd523c0e716edb30ab1dd06929f03bb9f18000601b501a91ed1200cd506001901b5010e8102000905b801fb02000cdb2bd7098609e8eab5e6a70799d6c9cb8303a2f8e7a28d01fbaef194bb0183d5c1afa53becd7f2cb23f4b4dead0bfc91ca8f0ac9fa97d709939490cb03c3a8dd9d0386b1b099028ee59eab4f000601b10189f0852983d9f715a5cd8d0b93d99305ee9f910385afcb0196869d78c4dd269ddb23c0e716f89d27000701b101bcf102000601b101c71ed1200cdb06001a01b101fa01000505b301ef02000ce52be1098609f0c799c999079fabd782bd03a5c2b398b301fcf4d1f5850184bd8cb79b3c9be2def52490d4ec930c85c6f9b10ad2a3afe9099aadc0f503c68be5a30388e4c0a70290baa3954f000501a8014ec7a6bb29a3fdc915b6adb30b9cbcad05f2edaf0387e1f50196fca378c4dd26bbe523c0e7178aa30d94e706929f03bfcf31000506ca013ff91ed1200ce507001a01a901ee01000505ae010cf92bf5098607aad5f1f1b103aad5cb84ff02808093b69901868ca2c7873cf9f8b7c924c99587df0c98b1d7f50ae2f5e08d09a8e0a1c903cbd1f5af038dcae0c30293e4ace946000601a901c293a729e4c4ed15d7edff0bae82e105fc89eb038cc6c90198e8af78c4dd26f7f923c0e717aeaf27000701a901c58b02000701a901dd1ed11f0cf906001a01a901d701000506ed010cff2bfb098607ae88f9f98703ac9babe5c90280f6e789df0186cab5ff813d9698c5af24da8edce90c9e84f4a30ae7f4eecb09ad898baf03cda6fa99038f8383e50294e4968f46000601b001e780e129f7f3eb15e1f4c90bb3a4d705feebfd038dfeaf0199af9978c4dd2789ff23c0e717b99927000701b001c6dd02000601b00140fb1ed11f0cff07001a01b001d101010000010700810dcd02000d832bff098607b0aaffa8eb03ad9f96fba50281c5f496e30186f3edcefd3da983a3f324e5b595c50ca1e787970aeb9ef89f09aff9d1f303ceb4fdb5038ffdf0d10295b9b1d353000501ac014fffc9dd2a84e8bf15e8cea50bb6e5fb0680d889038ef8f30199deb578c4dd27968323c0e717c0b528000701ac01c7e902000701ac018f1ed11f0d8306001a01ac01cc010200000dcb02000d852c81098607b1bc8280dd03ade18cc6930281edbadda5018788c9b6fb3db2b8d39524eb88b1f30ca3d890d10aecf3fd8909b1b1f59503cefbff830390bba7870295e3ffb54f0005019d01508bee9b2a8ba2e915ebfb930bb8c6cd0681ce8f038fb6950199f68378c4dd279c8523c0e717c4830d94e7078cfb03c8af01f7f30181ed41991ed11f0d853e001a019c01ca01020000000d9d2c9909860285c889abbd0189819796e33ea3b98aad25aeef869b0cbaa582890b80f0b78109c2d59cad03d5d092ab03969cb48f0299e3a4cd40000601cc019fa48328a0bc8b07000901cc01a3a3cb03000601cc0191ab78c4dd27e49d23c0e717efab0aece506929f03b4bd17000901cc011d0d9d03001a01cc01b101010000200102013021060202010101010a0f12030201110301030118000000040e09090618186015022908100701011032000a019d010da12c9d09860189aacee6df3eb6a3e8f125ba95bef70cbe8794fd0b849ac0d509c5c5e2f103d6de95c7039797a0fb029ab8c091019bb0cbf151b7ecff28acd2a713e3a3a10aadf3ff05a4efe702e9ce97019cc0c778c4dd27f0a123c0e717f6c70af08906929f03b5c101d6b770a93b831ed11c0da10be70a9b0983038101e701a5694d372321150f0b07050301130dad0101019300370101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1511,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 154 0xec50200050601b90100050601b50100050601a101000506019d0100051c019502020501131a0d20040318181502020e050200000e9317000506018d010005060185020100000e830700050601fb0100050601ef0100050601d90100050601d30100050601cd0100050601cb0100050601b3020100000daf021d0704101c180e010202010101010118081f020601011605022100430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block40 (.nil))
      22 1703 0x1b020202022302020a29040219180c050401010214000000019018180a080201020114040c16090501102a000a0ea0010bf32aef0986149ca4b9d2910998bf8ec89f06dee1bdf0db03889584edb501eba69cc1d37ba09b908d388380d8e321cecd9bd50b9a99dec709f3b49ccf08c8a5e6e303a6bc89c502edb7a2a101fdbdd2c3739c82cd498b86ed26b480ef13f7b0b50ab8b7eb05bea4d969000501b5018cbac56baed923e4f323c0e715bcc509e1ab06929f03a0b918000601b501bf1ed1210bf306001901b5010f8b02000502eb01ff02000bfb2af7098614a9f0d9f0e9099ed691cac706e3a5c8d0a3038a9cdb98ed01ecc4b6dbdb7bf38ab08538a8d695eb21e59a8d8d0ba1de84af09fa88aff708ce86f3eb03a8d88ffd02efacfbf901fee889cb73e9bec549bc98e526cdea971484e3ed0abfbab305c1fcf16c000501b6018d98fd6bf6f123fcfb23c0e715cafd09e7f306929f03a2d118000501b6013be71ed1210bfb07001a01b601fe01000804a201000c872b83098614bea38a9eed09a7f8d68e8306ea8bd8dfcf038da89cda8101eeb1de82e77cefb19ff938e196b1b722878db7a10bad84bd8b0a8486ccf308d6d8c7b703ac8299d102f29dc2bd0280e7dc9774ddd8b94a85f3d926f4c8931498f1810ac9fe9f05c7c1956a000601b601a6d16ce39524a18723c0e715e0d109f1df06929f03a5f517000601b601a31ed1210c8706001a01b601eb010005078f01e302000c8d2b89098614c8bca2b5ef09acc9f8afe106edbee0e7a5038eedfdbacb01efa8b1d6ad7dadc4d7f338fdb6bf9d2298878cab0bb2d7d9b90a8985dbb108db81b19d03add79ebb02f3d5e5df0281e7c5bd54000601b601aae1932787f79114a2f7cb0acfa09505caa3a713000501b6018eedbb6d99a724b38d23c0e715ebbb09f6d506929f03a7c718000601b601c11ed1210c8d06001a01b601e201000502f001dd02000c912b8d098614cfa2b2c59b09afd5b9f0f506efe0e69789038ff1e8d0a701eff7bee3b17dd6fca7ef3990a19de122a3adc5870bb6b9ecad0a8cafe58508ddf1f7e103aee5a1d702f4d0d2cb0282bce18154000601ba01c3aa8f2794ebe514a9d1a70ad2e1b905cc8fb313000601ba019cd76dbdb324bf9123c0e715f2d709f9f906929f03a8d317000601ba01d51ed1210c9106001a01ba01dc01020000010700810ed502000c972b93098614d9bbcadc9d09b4a6dc92d306f393ee9edf0391b7c9b0f101f0ee92b6f77e958fdfe939acc1abc722b4a79a910bbc8d88db0a91aef3c308e29ae1c703b0baa6c102f688f5ed0283bccaa75e000501b6014ae897c927a89ae314b3d7f10ad883af05cef1c514000501b6018fe3c16df3c524d19723c0e715fdc109feef06929f03aaa518000501b6013cf31ed1210c9707001a01b601d4010005049f01c902000c9f2b9b098614e787eafaf509babddf94fb06f7d7f8fea70393bf9fdca901f28cacd0ff7ee7feffe139d296e8cf22caf48bc90bc3d1aec30a988386eb08e7fbeecf03b2d6acf902f7fecfc50284e781af54000601b30199a9c127c2848b14c18ba90adf85f705d2c9dd13000601b301c1f96ebbdd24e99f23c0e7168bf90a85b706929f03acbd17000601b3019b1ed1210c9f06001a01b301c801000504a0010ca32b9f098614ededfb8aa109bdc9a0d68f06f9f9feae8b0394c38af28501f2dbb9de837f91b6cfdd39e581c79322d69ac4a50bc7b3c1b70a9bad90bf08eaecb59303b3e4b09502f8f9bcb10285bc9cf351000601b601b1f2bd27cef8df14c7e5850ae2c79b05d4b5e913000501b60190f1956edfe924f5a323c0e71693950a88db06929f03adc918000601b601af1ed1210ca306001a01b601c3010100000eb902000cab2ba7098614fbba9ba8f909c3e0a3d8b706febe898dd30396cae19dbd01f3f9d3f88b7fe4a5efd53a8ad7849b22ece7b5dd0bcef7e79f0aa281a3e708f0cdc29b03b680b6cd02faef96890286e6d3fb5a000601b701e384b527e8e28714d598bd0ae9c9e305d88e8113000601b701cfcd6fa881258dab23c0e716a1cd0a8fa306929f03afe117000601b701d71ed1210cab06001a01b701b8010200000eb302000caf2bab09861582a0abb8a509c6ebe599cb0780e08ebdb70397ceccb39901f4c8e1858f01808dddbfd13a9dc1e2df22f88deeb90bd2d9fa930aa5abadbb08f3be88df03b78eb9e902fbea82f50287bbefbf019bb0cbf14bfbcdb127f5d6db14dbf2990aed8b8705d9fa8d02e9ce970191fee96fcc8d2599af23c0e716a8e90a92c706929f03b0ed01d6b770a93deb1ed1210caf0be70a9b0983038101e701a5694d372321150f0b07050301130eb2010201ba00290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1511,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xec50200050601bb0100050601b50100050601a101000506019d0100052201950273020912120625040401021818050b010203010214050200000e931d000506018d010005060187020100000e830700051f01fd023d0901011335040c0601171a06130e050dfb1400052f01f10100050601d90100050601d30100052301cf02030103010101010e0e14176111030103410812050dcd020300000dcd1e00050601b3020100000daf02370e1b10011e1c0a020603010c05021700430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block42 (.cons rankEight1155Head1307component_01Block41 (.cons rankEight1155Head1307component_01Block43 (.nil))))
      18 129 0xf8d020e07113a162a11040301020203010e050200000f811800177201d7020c050602190e0a2f01180d1b03020101010112050ed502031a00245b010f8d02050102040e0d1701018d02190c17010504030112050200000eff1d00050601ed0100050601e50100050601df0100050601d5020100000ecb02010900210101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1499,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2679 0xa03181712070f040401121504180501101100080a8201c502000caf2b9f098614ecf1c9d6c109bd90dbd5ef06f9d0c39ceb0394b09ec7a501f2d092aae37f8bc0bafd39e2a8f7f322d4cbe1c50bc6eecb970a9af09c9f08f3be88df03b3d089b502fbea82f50285b085d354000501b4014bfbcdb127cd8cbf14dbf2990aed8b8705d4948914000501b40190eab56fcc8d2599af239cdb16a8e90a92c706929f03b0ed18000501b4013deb1ed1210caf07001a01b401c4010006078a01bd2bad09861584beeaa29309c7ee81e0fd0781bfce8bb10397fa80caff01f4e2e6e09901809bafdd873aa3dbc1c922fbea8ddf0bd3f8d9f50aa6b7d28d08fdc7ffcd03b7bd9baf02ff97ffef0287d7f6e951000601b701d1cce327f9f6ed14f3ac9b0af9afc505dac7eb13000601b7018eaf70cab725c3bd239cdb16c28b0a9e8511000511f701d701000601b701b11ed1210cbd06001a01b701b1010100000ead02000cc12bb10986158b9e85eecf09caf6b19b810783dfaccfc50398fce5deab01f5b1a3b8cd0180c4bd9dd33ab6b38dbd238785888b0bd7d782d90aa9deaad10980b8c69103b8ca8e9b038092ecdb0288acbbdd5b000501b7014cea95df2886deb114fa85f70afcf0e905dcb28714000501b70192bd9b70eec325cfc1239cdb16c9a70aa1a912000511de01e301000601b701c51ed1210cc106001a01b701ac01000501b701a502000cc72bb709861595acefa1a909cfc2f8b28707878efab5e3039ac0fdbbad01f6a6febd9b01818291bec53ad2b6bfab2397edbfcd0bdda4bfef0aaed8afb70984e1aff703ba9dbabd0381cb8ffd0289aba38b55000601b7018f83992899f9d715848cc10b8292df05df91b113000601b70183bd71a4d525e1c7239cdb16d4910aa69f11000501b701b501000601b701e31ed1210cc706001a01b701a401000501b701a302000cc92bb909861598dcbd87c709d187908f8907889ee9d7ed039b82b0858301f6ce9ce9b5018196d89eeb3adbe2a5a5239dbafce30bdf93d4a10ab0abdbd9098699d39903bae3f3f3038288c6b30289d5c5c555000601b1019ba7d728a0adb91587b9af0b83f3b105e086bf13000601b1019af371b6db25e7c9239cdb16d7df0aa7f106929f03b7fb17000501b1013eed1ed1210cc907001a01b101a2010200000e9d02000ccd2bbd098609d48fbfc98d078abec89c81039c859598af01f79cd9c1e90181bfe5dfb73aeeb9f19923a8d5f78f0be2f1fd850ab3d2b49d09898a99dd03bbf0e6df038383b39f028aaa8ab955000601ae01b3f0d328ad94fd158e938b0b87b4d505e1f0db13000501ae0193c9df71dae725f3cd239cdb16defb0aab9506929f03b98718000601ae01811ed1200ccd06001a01ae019c01000602f301d32bc3098609d8dc86e093078dee96829f039dc9acf5b101f892b4c6b70181fdba80a93b8abda38723b9beaed10be8bfba9b0ab8ccb983098db383c303bdc493810384bbd6c1028ba8f1e74b000601c501d8de8d28c0b0a3159899d50b8cd6cb05e4d08513000601c501908177ca992685d3239cdb16e9e50ab08b06929f03bad917000601c5019f1ed1200cd306001a01c5019501010000060101191c12561e050b3e010c1200070da4010e9302000cd52bc5098609daa09ebd95078efe85a4a9039e8adfbf8701f8b9d2f2d101829280e0cf3b93e9898123bf8bebe70beaaececd0aba9fe5a5098eeba6e503be8accb70384f98cf7028bd394a150000501ae014de582cb28c6e485159bc6c30b8eb79d05e5c59314000504880194a7b777ca99268bd5239cdb16edb30ab1dd06929f03bb9f18000601ae01a91ed1200cd506001a01ae0192010006048901db2bcb098609deece5d49b0792add38ac7039fcef79c8901f9afadf79f0182cfd581c13bafecbaef23cff4a3a90beffc8be30abf99ea8b09939490cb03bfddf8d90386b1b099028cd1fbcf4b000601ae0189f08528d9ffab15a5cd8d0b93d99305e8a4bd0385afcb0194edd977ca99269ddb239cdb16f89d0d94e706929f03bcf13000050880013fc71ed1200cdb07001901af010e8b01010000000ce52bd5098609e6c1dca5a50797fcffb4f903a295f48cb701faf3c5d4a10183b6b6e2ff3bdec7b8d123ebf7d5970bf9a7f1dd0ac7bac7b5099aadc0f503c2be97e70388e4c0a7028ea5a7f153000501ac014ec7a6bb28fa829515b6adb30b9cbcad05ecee830387e1f50195e2e777ca9926bbe5239cdb178aa328000701ac01bfcf02000601ac013ff91ed1200ce507001a01ac01ff01000502d501e902000cf92be9098607a39bd889dd03a7a3eded9301fdfbf58ea5018583faa5fb3cbbfdb49524a3feb8f30c8bffbdd10ad7fc828909a8e0a1c903c7fed683038dcae0c30291cc80b549000601a901c293a7278aede307000901a90194f5cf03000501a90197cd8377ca9926f7f9239cdb17aeaf0f000701a901c58b02000701a901dd1ed11f0cf906001a01a901e801000507e5010cff2bef098607a6cba5effb03a8e885ca9501fef1d092f30185c1cec6ed3cd880e68324b4e6f0b50c91ccfae70adcf686ef09ad898baf03c9d282a5038f8383e50292cae7e346000601ac01e780e1279cfcc507000901ac0197a7f903000601ac0193a577ca992789ff239cdb17b9990e000701ac01c6dd02000601ac0140fb1ed11f0cff07001a01ac01e1010100000ddd02000d832bf3098607a8eb84b48f03a9eaeaddc101ffc08ceba70185eadc87b93cead8b1f724c081eae10c95aba3cb0ae09cdfb309aff9d1f303cadef591038ffdf0d102939facd74f000501ac014fffc9dd27a986b108000901ac0198f49503000601ac01c29177ca99279683239cdb17c0b50e000701ac01c7e902000701ac018f1ed11f0d8306001a01ac01dc01000501ac01db02000d852bf5098607a9faf3d69903aaac9da79701ffe7ab97c10185ffa2e7df3cf48497f124c5cfa7f70c979ab7fd0ae1f08bd509b1b1f59503cba5aec70390bba7870293c9cf91019a92d29d508bee9b27af8ba756000901a50199daa303000501a50198d9c777ca99279c85239cdb17c4830d94e70785df03c8af01f5f70180e941991ed11f0d8525001a01a401da01000501a401c102000d9d2c8d098603b0bcfc9b9f0283be97a9f90187f5f3eba73de491dfa92588f185ff0cadd0acd50af5d89eed09c2d59cad03d1f2dfcf03969cb48f0297c4ecc97f8882e747f7d18527f7c6af4f0009019e01a3a3cb030005019e019af2cf77ca9927e49d239cdb17efab0aece506929f03b4bd180009019e011e0d9d03001a019e01c0010200000dbd02000da12c91098602848cd482ad01889f81abf33df6e9ab9d25948c80ab0cb1aed5b90af8fef7b109c5c5e2f103d2ffd2bb039797a0fb029899b1bd7faeb9b347000501a20183d09b03000901a201a4efe703000601a201a1bb77d0e327f0a1239cdb17f6c70af08906929f03b5c117000b01a201a101001a01a201bc01020000010700810dbb02000da32c9309860284b3f2aec70188b3c88c993e809591972599d9bdc10cb39de9eb0afad2a3d309c6fe869303d3c68bf10397d4d7b10298c3d3f77fc1d4d947f7d1852889d59113cf968d0aa3b09305a5d5f502e6decb019bb8f177e2e927f6a3239cdb17fa950af1db06929f03b68301d6b770a93ac71ed11d0da30bdb0a9b0983038101e701a5694d372321150f0b07050301130dba010201a5003b0101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1499,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xed70202020f22180f0101050131050707020410050200000ecb1a00051f01c7021b0701012b161c191306011503010e050ec51400053d01b30100050601af0100050601a70100050601a301000506019f0100050601970100051f01950202000501010103307f1116141e010e050e93020300000e8d020100000e811900050601e90100050601e30100050601df0100050601db0100050601c30100050601bf020100000dbb02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block45 (.nil))
      23 1721 0xbe72ad709862195ea949a8f13f3bfd8f6890985fa85c1a706d1959dd2830381fe81eb8d01e7cbcdf3bb79a7cdb0a5379280a1cb218ae6c7ad0b83cced8f09dfb7e2d708bfd49397039fe7f69d02eac6dbdd01f9beadab71b3cee548c1abf925e6c4f713e3a3a10aadf3ff05b39c9170000501d3018a9f9d6ac2b523c0e7239cdb15a6f109d7bf06929f039d9518000601d301831ed1220be706001a01d301b3010100000f0a0401200c042e011916010d050404101600070a9d010f9f02000bf32ae3098621b7c69e98bb1487ddabdbbd098f9393efb306d7f4b99ebf038586b1a59101e9b783fcd77aa2f5f28937ca8785a721acb7b6b10b8ee7e7bb09e9abeca308c8a5e6e303a38ecee102edb7a2a101fbbbfc8772a6f2c9498b86ed268cfbc313f7b0b50ab8b7eb05b8dae573000501b5018babe16baed923e4f3239cdb15bcc509e1ab06929f03a0b918000601b501bf1ed1220bf306001a01b5019e010200000f9302000bfb2aeb098614959be2f4b50995a3f2e3bb06dcb3f6a6e703878bfbcbe901ead3fdadbf7af590f3a137efb69d8f21c2edab890b96a4b98309eff99dab08ce86f3eb03a5a8b4b902efacfbf901fce585ef72f3dfe149bc98e526a6cacb1484e3ed0abfbab305bcaf9d72000501b3018c89b96bf6f123fcfb239cdb15cafd09e7f306929f03a2d118000501b3013be71ed1210bfb07001901b3010f920200050aa0010c872af7098614a9b9b5d9e9099ebd8191c706e39391f3a3038a94ab85ed01ecbfb3b6db7bf0b9b58538a7bd80eb21e4be9a8d0ba1bfb3af09f9eda6f708d6d8c7b703a8cf8cfd02f29dc2bd01fee2d4cb51000601b30185f3d926cd81971498f1810ac9fe9f05c1edf113000601b30195fd6ce39524a187239cdb15e0d109f1df06929f03a5f517000601b301a31ed1210c8706001a01b301ff01000601b3018d2afd098614b3c89f8cc309a389c8a8cd06e6c2dfd9c1038bd8c2e2ef01edb58ebba97cae8dd5f738c3c0b2d921f5a6d1cf0ba78cf0c509fee7abdd08db81b19d03aaa2b99f02f3d5e5df01ffe1bbf950000601b301aae19326e09cbd14a2f7cb0acfa09505c4cd9b13000501b3018ddc9f6d99a724b38d239cdb15ebbb09f6d506929f03a7c718000601b301c11ed1210c8d06001a01b301f501000601b301912b81098614baa7bad8ff09a691f7e2d106e8e2be9dd5038cdba7f69b01ee83cb93dd7cd79b96c338d697fecd2280c1cbfb0baaeb99a90a828e84a108ddf1f7e103abafac8b02f4d0d2cb0280b680ed50000601b301c3aa8f26ed848114a9d1a70ad2e1b905c6b7b713000601b3018b8b6dbdb324bf91239cdb15f2d709f9f906929f03a8d317000601b301d51ed1210c9106001a01b301ef01000601b301972b87098614c4b6a48bd909aadebef9d706ec928c83f3038e9fbfd39d01eef9a698ab7d94efb7b538f29bb0bb2291aa83bd0bb0b8d6bf0a8788898708e29ae1c703ad82d8ad02f688f5ed0281b4e89b50000501b3014ae897c927809fa714b3d7f10ad883af05c996e114000501b3018ed1ad6df3c524d197239cdb15fdc109feef06929f03aaa518000501b3013cf31ed1210c9707001a01b301e701010000000c9f2b8f098614d1f4dba4d109b0ef9deddf06f0d1c98c9b0390a589f9f501f0969fc9937de78ab8cd3997cac8a322a7dff8950bb7f5a8870a8dd5ba8f08e7fbeecf03af9cbe8502f7fecfc50282ddf28357000601e70199a9c12799eeaf14c18ba90adf85f705cceb9913000601e701af856ebbdd24e99f239cdb168bf90a85b706929f03acbd17000601e7019b1ed1210c9f06001a01e701db010100000b390d1016010b0c1901031401010e0000000102041a00070101011e0d1107056c071d31140b000501010601b9010000000ca32b93098614d8d3f6f18d09b3f7cda7e306f2f1a7d0af0391a7ef8da101f0e4dca1c77e9097f99939aaa2949722b2faf2c10bbbd3d0eb0a90fc92d308eaecb59303b0a9b0f102f8f9bcb10283b2b6f754000601ba01b1f2bd27a6d5f314c7e5850ae2c79b05ced5b513000501ba018fddf16edfe924f5a3239cdb1693950a88db06929f03adc918000601ba01af1ed1210ca306001a01ba01d501010000010700810ecb02000cab2b9b098614e692ae8a8509ba88ac9beb06f7b0e4d8d70393adb9b3f901f281d5d2af7ee2b2fab139cfd1abff22c9b0e7990bc390a2b30a97c9c3db08f0cdc29b03b2c396c902faef96890284dbc0df019a92d29d4be384b527c0a4fb14d598bd0ae9c9e305d2a9ed02e6decb0190bbc96fa881258dab239cdb16a1cd0a8fa306929f03afe101d6b770a93dd71ed1210cab0bdb0a9b0983038101e701a5694d372321150f0b07050301130eca010201bd002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1499,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 214 0xed702041c030d09021107710619210104090210050200000ecd02040201183e08021828090a050ecb2900051b01c702040601042a022502020601160218100910050ec51600053b01b30100050601af0100050601a70100050601a501000506019f0100050601970100051d01950213061822143e0301021303010c050e93020300000e8d020100000e811e00050601e90100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd027102352306070d0b0f07010110040101010212050dbb02032000430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block47 (.cons rankEight1155Head1307component_01Block46 (.cons rankEight1155Head1307component_01Block48 (.nil))))
      20 116 0x965011708011501020b0d18111f1d13010e0f000867019501000b6701f90100050601f301003267010fb50200052101a1020f0402041b181c080a0119151702010210050f9f020300000f93020100000f812200050601f70100050601f10100050601e9020100000edd02010900270101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1493,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2970 0xca32b8d098614ce86f4e4c309af8ee3d0cd06efacfca1c1038fdaa19aef01efe9adc3a97dcfc8cdf7398cf2bad922a1ab89cf0bb5e3d8c50a8be3d3dd08eaecb59303aecbf19f02f8f9bcb10282adc3f952000601b701b1f2bd2792c4bd14c7e5850ae2c79b05cbe59b13000601b701949f6edfe924f5a3238ad51693950a88db06929f03adc917000601b701af1ed1210ca306001a01b701df01000a08c301ab2b95098614dbbeb7bacb09b59cb0bdc506f3ea92be990391dee5bf9701f185d6bfc17ea1b9bfdf39b28ebff122b7d5bff70bbd9cbffd0a92add3d508f0cdc29b03b0e4c6c702faef96890283d5f79150000601ba01e384b527ac86b514d598bd0ae9c9e305cfb7e313000501ba018ff1c76fa881258dab238ad516a1cd0a8fa306929f03afe118000601ba01d71ed1210cab06001a01ba01d301000908c401cf02000caf2b99098614e29a98e5cf09b8a396f48106f688ddccc50392e187d1ab01f1d3eafdcd7ecab1f8d339c4dcc2bd22c2eadb8b0bc0f8f3d90a95d2d3d108f3be88df03b1f0f19b02fbea82f50284aa90dd54000501b6014bfbcdb127b8e7b114dbf2990aed8b8705d1a18714000501b60190a09b6fcc8d2599af238ad516a8e90a92c706929f03b0ed18000501b6013deb1ed1210caf07001a01b601ce010200000ebb02000cbd2ba7098614f9dbadbc9d09c2fafdb2d306fdf3e4bedf0396a8ff90f101f3e5b2d6f77fd9d7bfe93a85edcbc722e9f4fa910bcdfca8db0aa19493c308fdc7ffcd03b5dc86c102ff97ffef0286d0eaa75a000601b401d1cce327e5bae314f3ac9b0af9afc505d7d1c513000601b401c3c170cab725c3bd238ad516c28b0a9e8506929f03b4d717000601b401b11ed1210cbd06001a01b401ba010006078a01c12bab09861580b78ee7a109c681e3e98f078092afcd8b0397aba1a38501f4b3c79583018082cff8dd3a98bbce9322f58a95a50bd1d8dcb70aa4b993bf0980b8c69103b6e8b195038092ecdb0287a583f351000501b4014cea95df27f29bdf14fa85f70afcf0e905d9bae914000501b40191f29570eec325cfc1238ad516c9a70aa1a906929f03b5e318000601b401c51ed1210cc106001a01b401b501000601b401c72bb10986158ac0e0e7e709cacbfdbae90783c0a0a2cd0398eed4bea301f5a8e5f2950180c084ce8b3ab4b0d2852385e9fe830bd7a3aa810aa9b0d3b90984e1aff703b8baf1930381cb8ffd0288a3aaa551000601b4018f83992885ad9915848cc10b8292df05dc98df13000601b401b89371a4d525e1c7238ad516d4910aa69f11000501b401b501000601b401e31ed1210cc706001a01b401ad0100050b92010cc92bb30986158deed1bda909cc8fb0d6870784cfc5e9e30399afe5c7ad01f5cff0919b0180d4c0eac53abdd7d3ab238bb4cbcd0bd991c3ef0aab8393b7098699d39903b98186bd038288c6b30288cdb78b52000601b8019ba7d7288bddd71587b9af0b83f3b105dd8db113000601b801cfbd71b6db25e7c9238ad516d7df0aa7f106929f03b7fb17000501b8013eed1ed1210cc907001a01b801ab0101030007109f010ccd2bb709861594cab2e8ad09cf96978cc30786ee90f88f039ab287d9c101f69e84cfa70180fdb9a3b93ad0a5d5f72396c9e6e10bdcedf7cb0aaea893b309898a99dd03ba8db191038383b39f0289a1d0d752000601b501b3f0d32898bed3158e938b0b87b4d505def6d513000506fc0192fe91778cf725f3cd238ad516defb0aab9506929f03b98701d6b770a93f811ed1210ccd24001a01b601a501010300070497019f02000cd32bbd098609d3e0b0de9d078a9c81cdd1039bf5baf4df01f793a3acb90181baedf8e73aec9ad9e923a7a9cfbf0be2b8c5950ab39fd3ad098db383c303bbdff18f0384bbd6c1028a9ff7894f000601af01d8de8d28abd08d159899d50b8cd6cb05e1d4cb0383bac30193c48f778cf72685d3238ad516e9e527000701af01bad902000701af019f1ed1200cd306001a01af019e01000605c701d52bbf098609d5a3e3f9bb078baba794e7039cb6cbfde901f7baadcbbf0181cfaa95a13af5c1db8f23acf49d890be4a6df830ab4f293ab098eeba6e503bca686b90384f98cf7028aca83ef4b000501b2014de582cb28b280cb159bc6c30b8eb79d05e2c99d0383f7e50193dbb9778cf7268bd5238ad516edb328000701b201bb9f02000701b201a91ed1200cd506001a01b2019b010100000e9502000cdb2bc5098609d9edfdcb95078ed997eaa9039df9ff998701f8afcca8d101828cdeeacf3b91b6df8123bdd485e70be9f1accd0ab9e9d3a509939490cb03bdf8c6b70386b1b099028bc8aaa155000601b60189f08528c5928515a5cd8d0b93d99305e5a7930385afcb0194a1b7778cf7269ddb238ad516f89d27000701b601bcf102000701b601c71ed1200cdb06001a01b6019401000801b6010e8902000ce52bcf098609e1befdd3ab0794a5d3ce9703a0bfd4c6b901f9f2ffc3ef0182f38bf8f13bbff9e5bf23d9c989d90bf398adf30ac286939b099aadc0f503c0d7b1890388e4c0a7028d9aea9f50000501b0014ec7a6bb28e584bb15b6adb30b9cbcad05e9eead0387e1f501959689778cf726bbe5238ad5178aa328000701b001bfcf02000601b0013ff91ed1200ce507001901b0010e8802000906d201f102000cf92be30986079fbecb95f303a5caffa19d01fcf9e5faab0184bfe695b53c9cfff2bb2491b391bd0c85e6b0bf0ad2bf938709a8e0a1c903c69586ad038dcae0c30290bfea9b49000601a901c293a726f6eacd07000901a90194f5cf03000501a90196ffad778cf726f7f9238ad517aeaf0f000701a901c58b02000701a901dd1ed11f0cf906001a01a901f001020000000cff2be9098607a2ecbbebb503a78eb2bcbb01fdef84d7bd0184fd9aeae33cb8f4f6ad24a292fa9b0c8bb0fe890ad7b6d38109ad898baf03c7e7c6ab038f8383e50291be90cd4c000601a901e780e12788f08b07000901a90197a7f903000601a901c5ab778cf72789ff238ad517b9990e000701a901c6dd02000601a90140fb1ed11f0cff07001a01a901e901010000000d832bed098607a58b86f9e103a890d4cecf01febd9995c90185a693a3d73ccbc2f8f924ada895af0c8f8db1e50adadbd2fd09aff9d1f303c8f3f0ff038ffdf0d1029292aa990199c3d5b34fffc9dd2794f3df59000901ab0198f49503000501ab0197f3ff778cf7279683238ad517c0b50f000701ab01c7e902000701ab018f1ed11f0d8306001a01ab01e5010100000de302000d852bef098607a69aacc0f703a8d1e5d7d901fee4a3b4cf0185bacfc0913cd4e9fa9f24b2f2e2f90c90fbcbd30adcae92fb09b1b1f59503c9ba86a90390bba7870292bcb6ff7ce1a4d153000501a5019af5c903000901a50199daa303000501a501988ba9778cf7279c85238ad517c4830f000701a501c8af02000601a50141991ed11f0d8507001a01a501e201000502ce01c902000d9d2c87098603aedfb2c4d10282b99ea9970187b0a295c93dc4be89e724f5f285f10ca7a681fb0af08c92e309c2d59cad03d08486a103969cb48f0296b5d0c77ec6f68947000501a901e38bc103000901a901a3a3cb03000601a901a3a177acd727e49d238ad517efab0e000701a901cef702000701a9019122ff1e0d9d06001a01a901c801000802c8010dc502000da12c8b098603afe1d4d6e5028387b2e7a30187d99acebd3dd78c8cb3258187a1850cab82b5d70af3b192df09c5c5e2f103d190b0f5039797a0fb029789ea937eed98fd480005019f01ef8f95030009019f01a4efe7030006019f01d1f577d0e327f0a1238ad517f6c70e0008019f0183010007019f01a522ff1e0da106001a019f01c4010200000dc302000da32c8d09860283aebd86a90187edd6eaf73de0b38dd92586d1eecf0cacf0cfc50af583d2dd09c6fe869303d1d6c69f0397d4d7b10297b3f6f97f80aab747d2e3cb27f590ff13c58fc30a9e8e9d05a5d5f502e5a6e5019ae99f77e2e927f6a3238ad517fa950d94e707829103d0c901f4f90180a742af22ff1d0da30bd50a9b0983038101e701a5694d372321150f0b07050301130dc2010200000107008101a800410101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1493,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 141 0xee10200050601d50100050601cf0100050601bd0100050601b70100050601af0100050601ad0100050601a701000506019f01000506019d010005060195020100000e890700050601f10100050601eb0100050601e70100050601e50100050601cb020100000dc70201042c181105012d040f03010202010110050dc5020300000dc302012400430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1493,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block50 (.nil))
      20 1569 0x1004070101174a090321031104040e0f000708fa010fd302000bdb2ac5098620e3a0859ccd13d5939cddfb08f894affc9506c786b49fa902fdb1bad48701e4eabce5d177eed0cdcf36bdf68c8120d8ada0e70af2e4b5cd09d0c9d4a508b782bfcb039aedf1b702e7d6959901f6c1f7a1019a92d29d5295fd8b25acf38516b4c5830bdec8dd06c587af0399e5a50188ccb777ca9969d691239cdb238ad515919d09cdd306929f0399f10194000501b8013ac71ed1230bdb07001a01b801d201000504a9010be72ad109862184eaebf3e113e9a6c0df870981a8e39fc906cde295caad0380b8a18ac301e6d4fa9ff578e9b9f8ab36f5e093e520f9ecf2a30afdf9d0e109dab8d49908bfd49397039e92f1b302eac6dbdd01f8bec48570f9c1eb48c1abf925d395f913e3a3a10aadf3ff05b0b9ff6f000501b80189d8b36ac2b523c0e7238ad515a6f109d7bf06929f039d9518000601b801831ed1220be706001a01b801bd01000504a4010bf32add098621a6b5d2caf513fdb9e4e093098abd96c2fd06d4bdf6f5b10383bf87c0ff01e8bfb7da9979e4a3a38737adca9bc9219bacc3df0b898eebf509e4a7d48d08c8a5e6e303a1b7f1af02edb7a2a101fabb90e971ecaac7498b86ed25f9b8ed13f7b0b50ab8b7eb05b5f5eb6f000501b9018ae4af6baed923e4f3238ad515bcc509e1ab06929f03a0b918000601b901bf1ed1220bf306001a01b901a901010000010700810f9d02000bfb2ae50986148af1a7b69b0990cae3aff506d8fb8d92890385c3cbe5a701e9dbe0d6b17ab69494ef37d2e6a0e121b1d6fa870b90c7d3ad09eaf1d48508ce86f3eb03a3d0c6d702efacfbf901fbe3c48172b8f0af49bc98e52692fae51484e3ed0abfbab305b9c8b376000501b3018bc1d76bf6f123fcfb238ad515cafd09e7f306929f03a2d118000501b3013be71ed1210bfb07001a01b3019c01000507b3010c872af10986149f84cbb7a70999df96d3a906dfd6eebd8d0388cab29be301ebc69e90d57bb0fdbfcb388ad0a8c521d396cbc30b9bdceec109f4e0d3f908d6d8c7b703a6f5c6d302f29dc2bd01fde090e551000601b30185f3d926b99dd91498f1810ac9fe9f05bf849f13000501b3018ccdd36ce39524a187238ad515e0d109f1df06929f03a5f518000601b301a31ed1210c8706001901b3010f8901010000000c8d2af7098614a98e9db7ed099ea9b0a58306e384df92cf038a8de5b78101ecbbbcede77beeb294f938a6c5acb721e3f6b4a10ba1a7bc8b09f9d893f308db81b19d03a8c886d102f3d5e5df01fedeb79758000601e101aae19326ccaf9314a2f7cb0acfa09505c1e29513000601e10193d16d99a724b38d238ad515ebbb09f6d506929f03a7c717000601e101c11ed1210c8d06001a01e101ff010100000c1c1c1e0f0403010114190307050c01100000000301100c301301121d01041202010202102a000a04a6010c912afb098614afe9fee2f109a1b096dbbf06e5a3aaa0fb038b9087c99501ed89d1abf37c97aacded38b993af8321ef8bcfb50ba583efe709fcfd93ef08ddf1f7e103a9d4b1a502f4d0d2cb01ffb2d0e351000601b601c3aa8f26d9908f14a9d1a70ad2e1b905c3cbb913000501b6018dc2a56dbdb324bf91238ad515f2d709f9f906929f03a8d318000601b601d51ed1210c9106001a01b601f9010100000ef102000c972b81098614b9f3d0e3b709a5fab0ad9906e8d19af6bd038cd3bae4b301edfef089857cd4dfa39b38d588b2f521ffebb8930baacebdb10a81f4d3e908e29ae1c703aba6f1a302f688f5ed0280b0f7955a000501b6014ae897c926eca1c914b3d7f10ad883af05c6a9af14000601b60188a36df3c524d197238ad515fdc109feef06929f03aaa517000501b6013cf31ed1210c9707001a01b601f0010200000ee502000c9f2b89098614c7ab93b9bf09ac87fd9a9106ed8eb19395038ed7ff88db01ef9b99859d7da6d0958338faa4b88d229695eebb0bb287a4e90a88bed3e108e7fbeecf03adbfc6cb02f7fecfc50281d9aaad0199c3d5b34b99a9c12785e3c114c18ba90adf85f705c9fbf702e5a6e5018ee5cb6ebbdd24e99f238ad5168bf90a85b706929f03acbd01d6b770a93d9b1ed1210c9f0bd50a9b0983038101e701a5694d372321150f0b07050301130ee4010201b900270101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1493,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xed50200051f01d10216062503081008110608110c24010e050ecf1400053901bd0100050601b70100050601af0100050601ad0100050601a70100052101a1021202280818150304081d07140201010110050e9f020300000e9d1c0005060197020100000e890700051b01f3020d0825063701410205010a050df11000053101eb0100050601e70100050601e50100050601cb0100051f01c7020d050101770808020403040c08010e050dc5020300000dc5020100000dbb024804080c0c1904071816011207010e050db902033500430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block53 (.nil))
      22 125 0xfd50201020202030101012304081306613018150412050fd31900052201bf0100050601ab0100051c019f020b070a260187011d2b07020a050f9d020300000f8b020100000f811d00052001fb026a07072f01180f09180a071005020302030112050200000ef31b00050601e7020100000ee1020109002b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1489,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2938 0xedb02000cab2b91098614d4b19385cf09b1ff88d48106f1bb86acc50390d582f1ab01f0b381ddcd7df69398d3399eb7a2bd22abedfb8b0bb9a4d3d90a8ef0b3d108f0cdc29b03afd0919b02faef96890282fcf0dd55000601ba01e384b5279ec7b114d598bd0ae9c9e305cdc18713000601ba01c09b6fa881258dab22fed116a1cd0a8fa306929f03afe117000601ba01d71ed1210cab06001a01ba01da01020300060dfa010ed502000caf2b95098614db8acdc58309b584e9888d06f3d8ef97810391d6f8adaf01f180fbb4e97e9efdccb739b0fef49922b6ffac8f0bbcffe4850a9294a39d08f3be88df03b0dc8bdf02fbea82f50283d0edb955000501b3014bfbcdb127aba3fd14dbf2990aed8b8705cfa9db14000501b3018feedf6fcc8d2599af22fed116a8e90a92c706929f03b0ed18000501b3013deb1ed1210caf07001a01b301d401000608b301bd2ba3098614f2c3daa2f909bfd8fabeb706fbc19e8bd303959dd3bfbd01f391e5a68b7fadf281d539f1f9d29b22ddfc97dd0bc9fedd9f0a9dd1e9e708fdc7ffcd03b4c5f8cd02ff97ffef0285f6e1fb50000601b301d1cce327d7e88714f3ac9b0af9afc505d5d88113000601b30191cd70cab725c3bd22fed116c28b0a9e8506929f03b4d717000601b301b11ed1210cbd06001a01b301c101000601b301c12ba7098614f99d94e2ad09c2dedaf2c306fddf86f68f03969fc8fbc101f3dfdefda77fd6dcb5b93a84c1a3f722e98dc8e10bcdd9edcb0aa0f5d9b30980b8c69103b5d1f391038092ecdb0286caded750000501b4014cea95df27e4c4d314fa85f70afcf0e905d7c0d514000501b40191c09170eec325cfc122fed116c9a70aa1a906929f03b5e318000601b401c51ed1210cc106001a01b401bb01000601b401c72bad09861583a3acc1bb09c7a7abc0d507818be495e90397e2b995c701f4d4d5c091018093fc838f3aa0acdec122f9e7d2a70bd3a2c68d0aa5ebc0e50984e1aff703b7a3eaf70381cb8ffd0287c8d9e151000601b4018f839927f7cfc515848cc10b8292df05da9dd313000601b40185f776e48b25e1c722fed116d4910aa69f11000501b401b501000601b401e31ed1210cc706001a01b401b301000601b401c92baf09861586d089e19509c8ea9bdadb07829ad8cb870398a3b3f3c901f4fbd2abdf0180a8b19d813aa9d0c7af22ffb0aae90bd5908ea30aa7bdb8cb098699d39903b7e9e899038288c6b30287f2d88f51000601b4019ba7d727fdfdeb1587b9af0b83f3b105db91fd13000506f201929d9976e48b25e7c922fed116d7df0aa7f106929f03b7fb01d6b770a93eed1ed1210cc924001a01b401b101000511a3010ccd2bb30986158da9c4a0c909cbeffc8ee70784b8c1b5c30399a5a9afcd01f5c9cc82fb0180d19bd0e53abc98998b238ac1dbed0bd8eb9ecf0aaae1a89709898a99dd03b8f5e2dd038383b39f0288c6d4eb52000601b101b3f0d3288adab7158e938b0b87b4d505dcfad1038282dd0192cbdd76e48b25f3cd22fed116defb27000701b101b98702000601b101811ed1210ccd06001a01b101ab01000502df01a502000cd32bb9098609d0b8ccdcf90787e59ed59d039ae899c9d301f6bec2c5e501818ebb9ebb3ad883d3d5239b9be5b30bdeb3f7910aafd78fc9098db383c303bac7dac30384bbd6c10289c4cff54f000601ae01d8de8d289de5a9159899d50b8cd6cb05dfd7cf0383bac3019391c376e48b2685d322fed116e9e527000701ae01bad902000601ae019f1ed1200cd306001a01ae01a401000602df01d52bbb098609d1fbbcf6ff0788f4938abb039ba994a7d501f6e5bfb1b30181a2f0b8ad3ae1a7bcc323a0e4bdf50be0a1bfa70ab1a987af098eeba6e503bb8dd7e50384f98cf70289eecea34b000501b1014de582cb28a493cf159bc6c30b8eb79d05e0cbf90383f7e50193a8e576e48b268bd522fed116edb328000701b101bb9f02000601b101a91ed1200cd506001a01b101a1010100000e9b02000cdb2bc1098609d6c48dc591078ca0f0aa95039cec84c1db01f7dab5f49d0181e09086833afd92f78d23b1bec7bb0be5ea97e90ab69eeee109939490cb03bcdfcfcb0386b1b099028aecc9ad55000601ae0189f08528b79ec115a5cd8d0b93d99305e3a8f70385afcb0193eecb76e48b269ddb22fed116f89d27000701ae01bcf102000601ae01c71ed1200cdb06001a01ae019a01000602e301e52bcb098609de92bec7af0791ebb6b4ab039fb0ea97e501f99da68ea30182c69a87bd3babc683b323cdaa82850bef8e80d70abeb8c5df099aadc0f503bfbdc1f50388e4c0a7028cbec1934b000501b5014ec7a6bb28d785ff15b6adb30b9cbcad05e7eec914000501b50194e2f576e48b26bbe522fed1178aa30f000701b501bfcf02000501b5013ff91ed1200ce507001901b5010e8d01010000010700810df702000cf92bdf098609edafa0cbeb079d80c2c8d703a4bab5c3f901fca386c2af018492ae8ab13c88ac9bff248580f7990c81d5d2b30aceebf3db09a8e0a1c903c4f9a6c9038dcae0c3028fe2b0df01998f82974fc293a726e9bde967000901a70194f5cf03000501a70196cbc976e48b26f7f922fed117aeaf0f000701a701c58b02000601a701dd1ed1200cf906001a01a701f601000507e7010cff2be5098607a0ad9fe8b103a5fda5ddff01fd97fd85990184cfcdd8873ca497d6c92495db80df0c879eaaf50ad3e1db8d09ad898baf03c6cb9eaf038f8383e50290e0abe97bfd9fc747ba9acf26fbbd8f52000901aa0197a7f903000601aa0191af76e48b2789ff22fed117b9990e000701aa01c6dd02000501aa0140fb1ed11f0cff07001a01aa01ef010100000deb02000d832be9098607a2cb88d2ed03a6ff9b9a8301fde5f6dcb50184f8b88beb3cb6dfa8a524a0ecb1e30c8af9bba10ad785cad909aff9d1f303c7d798f3038ffdf0d10291b4a8c57ca3b5ab53000501aa0187bcd303000901aa0198f49503000601aa01bff376e48b27968322fed117c0b50e000701aa01c7e902000601aa018f1ed11f0d8306001a01aa01ea01000501aa01e902000d852beb098607a3d9fd888b03a7c095f88501fe8cf3c88301858ceda5dd3cc083919324a6b58aa50c8ce783b70ad8d7c2bf09b1b1f59503c89d96950390bba7870291dea6f37cb6c09d4d000501a4018dbcb503000901a40199daa303000501a40197d79576e48b279c8522fed117c4830f000701a401c8af02000501a40141991ed11f0d8507001a01a401e801000501a401cf02000d9d2c83098603adcbd6e09d0281e0cdd3ab018781ebdcb53dafb0fbbb24e99db0bd0ca389e5bf0aecaee08709c2d59cad03cee4f5ad03969cb48f0295d6939b7e9bc2f547000501a401d5b9cd03000901a401a3a3cb03000501a40199eead77acd727e49d22fed117efab0f000701a401cef702000601a4019122f31e0d9d06001a01a401ce01000501a401cb02000da12c87098603aecdcc9ca10282aec7aac70187aad690993dc1f8cd9724f4aee1c10ca6e4f5eb0aefd2cfd309c5c5e2f103cff0eff1039797a0fb0296aa8ff77ec1d8d947000501a401e1b99103000901a401a4efe703000601a4019cf177d0e327f0a122fed117f6c70e000801a4018301000601a401a522f31e0da106001a01a401ca010200000dc902000da32c89098603af8ec6faa30282d5c496950187bf8baa8b3dcb9cb68524f9f7ba830ca8d2be810af1a4c7b909c6fe869303d0b6ed930397d4d7b10296d48ea57ed4e3cb47ba9acf27e7b8f3550009019501a5d5f50300050195019ab49377e2e927f6a322fed117fa950f0007019501d0c9020006019501af22f31e0da306001a019501c801020000000dad2c9309860188a595abc53df9cfc2ab2595e2f4cd0cb1f6a6ef0af9be9eb709ce97b6bd03d394dfbd039a87e7bf01f684d7d97fb49a8547ba9acf2885b7dd13beb5e70a9accf905a9d4bb02e4aca1019ba8bd78bd872894ad22fed1188c9b0d94e706ffdd03d3a701f4a57ffb42e122f31c0dad0bd10a9b0983038101e701a5694d372321150f0b07050301130dbd0101019800430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1489,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xedb0200050601d50100050601c30100050601bd0100050601b50100050601b30100050601ad0100050601a50100050601a301000506019b020100000e8f0700050601f70100050601f10100050601ed0100050601e90100050601cf0100050601cb0100050601c9020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1489,2,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block56 (.nil))
      24 72 0xfe70200050601db0100050601c70100050601b10100050601a5010005060191010005060189020100000f810700050601f90100050601ed020100000ee7020109002f0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1489,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 160 0xedd0200052301d70241020401071001301107181305100601010112050ed5020300000ec31e00050601bd0100050601b50100050601b30100050601ad0100050601a70100050601a301000506019d020100000e8f0700051d01f9020910080f01480b25100302040c050df7020300000df11800050601ed0100050601eb0100050601d10100050601cb0100050601c9020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block57 (.cons rankEight1155Head1307component_01Block55 (.nil)))
      25 1847 0xfe502000bd52abb098620c7a1daa9a713c4ade9b2b108f0c3aff3ff06c1b9f8bbbb02faebe5a6d501e3a789cab37788a3bfad368fb385c320bcb89cf50ae9bdb4a709c8ad94af08b2d9d5e503988f86e502e69df1f701f4efb7a30199c3d5b351cfe7e1258d80cf16a1b3c90bd4c5d706c1dac1039787af0187d7e5778cf7699fff238ad522fed11586b309c8dd06929f03989f0194000601c001a91ed1230bd506001a01c001e40102000001070081000bdb2ac1098620d881acc7e913ceb48191bf08f58c80c29106c4e6d5db9502fcaed5c0db01e49c808d9d77c5c38d8336ab9ec08d20cd92a6bb0aef868ce909cda2fbe108b782bfcb0399e0fecb02e7d6959901f5edb2ad019a92d29d51f9e68f25a08bc116aceda70bdac5b906c587af0398d8e101889dcb77ca9969d691239cdb22fed115919d09cdd306929f0399f1019a000501bb013ac71ed1230bdb07001a01bb01d901000505e401c502000be72acd098620f9c0d184ed13e2c0b0cfdb08fe9da1deb506cbc0909ac902ffb4b5f4e701e685ed92f178c082a8af36e2f5b5a120eec6b9c70afa97bded09d78ecac508bfd49397039d84ee9702eac6dbdd01f7e9a8c170d2e3ef48c1abf925c6a1a513e3a3a10aadf3ff05aecdf372000501bb0189a9976ac2b523c0e722fed115a6f109d7bf06929f039d9518000601bb01831ed1220be706001a01bb01c401000501bb01b102000bf32ad90986219afff5c1f113f6cce08df70987aec2fad906d299cad9fd0382ba96a8f301e7efda98c579bac1c3db379accaab5218ffaccd30b85a8eef109e0fa99a908c8a5e6e303a0a8dde302edb7a2a101f9e59ed571c5a59b498b86ed25ecb78913f7b0b50ab8b7eb05b487ef72000501bb018ab4e36baed923e4f322fed115bcc509e1ab06929f03a0b918000601bb01bf1ed1220bf306001a01bb01b001000504a401a302000bfb2ae1098621b1aa8deac91483ffd58cdf098dba83e2f106d6d59caef50384be81a0fb01e98bcdc6fd7a8c96aba337bfdbcded21a69daedb0b8cdf8fc909e7c1f8c108ce86f3eb03a2c0d2eb02efacfbf901fb8d988d7291d0e349bc98e52685f0a11484e3ed0abfbab305b7d99772000501b3018b91eb6bf6f123fcfb22fed115cafd09e7f306929f03a2d118000501b3013be71ed1220bfb07001a01b301a2010006049f01872aed098614988c84cafb0996cba4ff9506ddaed6eea90387c3e1d58701eaf5baccd17b86d5c6cf37f7b2c38121c7d1c1e70b97f0c0cd09f1adc7a508d6d8c7b703a5e4c2b702f29dc2bd01fd898ea150000601b60185f3d926ac86851498f1810ac9fe9f05bd939313000601b6019db76ce39524a18722fed115e0d109f1df06929f03a5f517000601b601a31ed1210c8706001a01b6018f010100000f8702000c8d2af3098614a2929caa89099b93f5cda706e0dbb48e83038986d1ef8d01ebeab18fbb7bc3f594a538939dfdcb21d8abcbad0b9db9998f09f6a3aed708db81b19d03a7b6ba9d02f3d5e5df01fe8789ab5a000601b601aae19326bf90f714a2f7cb0acfa09505bff09113000501b6018ce39d6d99a724b38d22fed115ebbb09f6d506929f03a7c718000601b601c11ed1210c8d06001a01b60186010200000f8102000c912af7098614a8ebd6e9bd099e99d681b306e2f99cf8bf038a88c7ab9101ecb8aae6d77becdfc88938a5e5cfa721e3bcfcb10ba194a9bb09f9c79ea308ddf1f7e103a8c2b4e102f4d0d2cb01fedb86875a000601b301c3aa8f26cbedc314a9d1a70ad2e1b905c1d8e513000601b30191e16dbdb324bf9122fed115f2d709f9f906929f03a8d317000601b301d51ed1210c9106001901b3010f8001020000000c972afd098614b2f1eec8cb09a2e2a6cfc506e6a5fa9899038bcbb7c59701edada1a9c17ca9ff95df38c1d189f121f49785f70ba6dd81fd09febd85d508e29ae1c703aa94acc702f688f5ed01ffd9819158000501b3014ae897c926def8b514b3d7f10ad883af05c4b5e314000501b3018dd7c76df3c524d19722fed115fdc109feef06929f03aaa518000501b3013cf31ed1210c9707001a01b301f701000601b3019f2b85098614c0a4e3c7b309a8ede7b7dd06eae1cbed91038dcfa2bd9f01eec994d7f97cfbd3fda738e6e0ada9228ab9e7ff0bae93a2d50a8584e4ed08e7fbeecf03acaca1cf02f7fecfc5028180fac950000601b30199a9c126f8b1cd14c18ba90adf85f705c8878b13000601b301b4cf6ebbdd24e99f22fed1168bf90a85b706929f03acbd17000601b3019b1ed1210c9f06001a01b301eb01000501b3010ca32b89098614c6fe9e86e709abf3c7ebe906ecffb4d7cd038ed197f9a301ef978eaf957da4beb18b38f9a7ff852295cb99830bb1eeb3810a88a8d4b908eaecb59303adb89c9302f8f9bcb10281d4f7a501998f82974bb1f2bd27858e9914c7e5850ae2c79b05c9efdf02e4aca1018ee3936edfe924f5a322fed11693950a88db06929f03adc901d6b770a93daf1ed1210ca30bd10a9b0983038101e701a5694d372321150f0b07050301130ee5010101b000310101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block49 (.cons rankEight1155Head1307component_01Block44 (.cons rankEight1155Head1307component_01Block39 (.cons rankEight1155Head1307component_01Block38 (.cons rankEight1155Head1307component_01Block37 (.cons rankEight1155Head1307component_01Block54 (.cons rankEight1155Head1307component_01Block52 (.cons rankEight1155Head1307component_01Block51 (.nil)))))))))
      24 179 0xfd50201050500050101013001186a0703010101010b251105020118050fd3020300000fbf1b00050601ab01000506019d01000506018b020100000f810700051c01fb020c02193a0e0a0e44011b550407010e050200000ef31700053601e70100067001286c010eed0200050601db020100000ed30204300a1e04020202250a160301010e050ed11a00051b01cd021504020507112b05160218101801070110050ecb020300000ec502011e00270101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1487,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2524 0xebf02000cc12ba5098614f5d097dff309c18d96b79d06fcc5b2cad10395d9dce7df01f3b5eaf1b97fc0e2d3e739fac48ee922e38fa2bf0bcbdab6950a9f93fcad0980b8c69103b586d48f038092ecdb02869dcc8955000501ca014cea95df27ddd98d14fa85f70afcf0e905d6c3cb14000601ca01a78f70eec325cfc122f8cf16c9a70aa1a906929f03b5e317000601ca01c51ed1210cc106001a01ca01be010200002606110121060404011c1e0f0c12000704d6010eb702000cc72bab098614ffd4d2aea509c5d582c3cb06fff1c68fb703979cabc19901f4aacda78f7ffdf7ddd13a96aae4df22f3e6bcb90bd1a294930aa488f7bb0984e1aff703b6d8a7e90381cb8ffd02879bb1bf55000601b7018f839927f0e0db15848cc10b8292df05d9a08d13000508e60191ece976cfd525e1c722f8cf16d4910aa69f06929f03b7b501d6b770a93ee31ed1210cc724001a01b701b601000501b701b502000cc92bad0986158380e5f38b09c797d19d85078180a1fbd90397dd9b89d701f4d1c3b981018092a9b69f3a9fcd81b122f9ae9ab70bd38fb3bd0aa5dacb95098699d39903b79e9987038288c6b30287c5a8d155000601b7019ba7d727f78df51587b9af0b83f3b105da94a3038188990192848776cfd525e7c922f8cf16d7df27000701b701b7fb02000501b7013eed1ed1210cc907001a01b701b401000501b701af02000ccd2bb109861589d98cfcd709ca9ceecff907839dd9d49d0398defa9ad301f59fafdce50180bb8ce7bb3ab291bad52384bdd6b30bd6e9f2910aa8fdf2c909898a99dd03b8a9fbc3038383b39f02889996f555000601e801b3f0d32883e8a9158e938b0b87b4d505dbfccf038282dd0192b2c376cfd525f3cd22f8cf16defb27000701e801b98702000601e801811ed1210ccd06001a01e801ae010200000e0502030e0a181101061601012d02140501120000000a01010101300118540f1004011e1101130203011430000a0ff5010cd32bb709861593ddc7cb8909cee4dadca70786c9ed9983039aa1c8f48d01f6949292bb0180f8a1f1a53acdf890cb239594f0ad0bdcb1d08f0aadf2edd7098db383c303b9fbcf9d0384bbd6c1028996fcab52000601b101d8de8d2896eff7159899d50b8cd6cb05ded9910383bac30192f89d76cfd52685d322f8cf16e9e527000701b101bad902000601b1019f1ed1210cd306001a01b101a701000502df01a502000cd52bb9098609d0a7a9b5e10787d8c985a5039ae2b8bccb01f6bb88a4ad01818cd3c9f33ad79aad9d239adcceab0bde9eefb90aafc4c1b1098eeba6e503bac1c0bb0384f98cf70289c0f3bd4f000501ae014de582cb289d9d91159bc6c30b8eb79d05dfcda70383f7e501938fbb76cfd5268bd522f8cf16edb328000701ae01bb9f02000601ae01a91ed1200cd506001a01ae01a401000602df01db2bbf098609d4ef95c28f078b84dcca8b039ca587968501f7afeada830181c9e8d3dd3af381839323abb3e8a50be3e6cdb70ab4b9bcbf09939490cb03bc9394950386b1b099028abed8f34b000601b10189f08528b0a4df15a5cd8d0b93d99305e2a9e90385afcb0193d59576cfd5269ddb22f8cf16f89d27000701b101bcf102000601b101c71ed1200cdb06001a01b1019d010100000e9102000ce52bc9098609dcbc9f81b10790cea7e7b5039ee9b580bb01f8f2b9b3bd0182afe18ee33ba1ac92ad23c79abe9b0bed88ea890abcd1df81099aadc0f503bef0caab0388e4c0a7028c90accd0198f4d8c94ec7a6bb28d086e115b6adb30b9cbcad05e6eed76e000501ad0194c9ab76cfd526bbe522f8cf178aa30f000701ad01bfcf02000501ad013ff91ed1200ce507001901ad010e9002000502d7010cf92bdd098609ebd6b1fff5079be1bea28903a3f290d5a701fbf7d6e6b10183fbd284ef3bfe82b0e123fee7ea870bffcda3ad0acd82a48509a8e0a1c903c4abb6d7038dcae0c3028fb3d4817baee0af50000501aa01e2e7b703000901aa0194f5cf03000601aa01b1d776cfd526f7f922f8cf17aeaf0e000701aa01c58b02000601aa01dd1ed1200cf906001a01aa01f9010100000df302000cff2be30986079f8dd1e6ef03a5b4dfaee101fcecb99c870184b8e78ed93c99e986d7248fbf84810c859581ab0ad1f79f9309ad898baf03c5fd8ab1038f8383e50290b1b9b77be7f79947adf69126f4e3d15b000901a70197a7f903000501a70196f7b176cfd52789ff22f8cf17b9990f000701a701c6dd02000501a70140fb1ed11f0cff07001a01a701f201000507d3010d832be7098607a1ab89bfb303a6b6bebfdd01fdbaa5bfeb0184e1cabff53cacadbffb249acebffd0c88efbfff0ad59ac6c709aff9d1f303c788eced038ffdf0d1029185a7db7c8e86b54a000501a70180e18d03000901a70198f49503000601a701a5ed76cfd527968322f8cf17c0b50e000701a701c7e902000601a7018f1ed11f0d8306001a01a701ed01000601a701852be9098607a2b9e5abd503a6f7ae889b01fde19bd1dd0184f5fc98c33cb5cfdccd24a0969dfb0c8adcdfa90ad6ec9aa109b1b1f59503c7cede8b0390bba7870291af9eed7ca18e8349000501a10186dfeb03000901a10199daa303000501a10197bd8b76cfd5279c8522f8cf17c4830f000701a101c8af02000501a10141991ed11f0d8507001a01a101eb01010000000d9d2c81098603ad81e8ee830281b4a5a8b50186ead0bfeb3da4eab4a524e2f385e30ca0fbd7a10aeac086d909c2d59cad03ce95acf303969cb48f0295a6b4c57e85e9ab4a000501a801ced0d303000901a801a3a3cb03000501a80199d3f377acd727e49d22f8cf17efab0f000701a801cef702000601a8019122ed1e0d9d06001a01a801d101010000010700810dcd02000da12c85098603ae83c7feff02828291cc99018793b3f1873db7aeedc924ee82c1df0ca4d695f50aede3ae8d09c5c5e2f103cfa18faf039797a0fb0295faa2e97eabf8c751000501a401dace8f03000901a401a4efe703000601a40182af77d0e327f0a122f8cf17f6c70e000801a4018301000601a401a522ed1e0da106001a01a401cc01000501a401cb02000da32c87098603aec4b7c7bd0282a987de8b0187a7e5c9d53dc0d18a9b24f3ca9fdd0ca6c3b59f0aefb581e709c6fe869303cfe780cd0397d4d7b10296a499fb7ebf8095470005019801e0cced030009019801a5d5f50300050198019a99cd77e2e927f6a322f8cf17fa950f0007019801d0c9020006019801af22ed1e0da306001a019801ca010200000dc102000dad2c91098601888dde84db3deefc99b5258fb0f5d30cafe5d1f10af7cda4a909ce97b6bd03d2c4b6e3039a87e7bf01f684d7d97f9ea69b47adf69127fec6c313bb88f90a98eca705a9d4bb02e3eeff019b8de378bd872894ad22f8cf188c9b0d94e706fec303d3a701f3fb7fe542e122ed1c0dad0bcf0a9b0983038101e701a5694d372321150f0b07050301130dc00102019b00390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1487,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xedf0200052001d902170215043f01010718071105060107020202121500054b01c50100050601c10100052301b9021d0402190728011102020219170a0602070112050eb7020300000eb51e00050601b10100051c01a902020501021f061e6c0c092d0c02110e050200000ea717000506019f020100000e930700050601fb0100050601f30100050601ef0100050601ed0100050601d30100051f01cf020b090301010118180c2d0f1815040e050dcd020300000dcd020100000dc102012200430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block61 (.nil))
      32 2545 0xbd12ab5098620b6c2888ae513baa7d1d3a308ebfadfa5ed06be8d9b9be102f9a8f58ccf01e2b29387c976cb83f1d735f3c7caf920abde93af0ae3f4dbe509c3b7acfd08afe98fa10396bd8eff02e5a3858b01f3f1bc9901998f829751a5e9b324f9f5dd1695f9eb0bcec5f506bfbccd0395b5fd018791ff76e48b68fbf322fed122f8cf14ff9709c5b906929f0397930191000601bf01951ed1230bd106001a01bf01ef01000505f601e902000bd52ab9098620c1d59ec5b913c0fff8dcef08eefffcd8e106c0aad2f4a502faaad49dcb01e2ffffabad76f3e7a2f336868c849d20b6edcfab0ae7cf9ab909c6dad4b108b2d9d5e50397c8f1bb02e69df1f701f4c5aabd0199c3d5b351c1e3bf2586d091169dc9d70bd2c58906c1dac10396c1b10187c0bb778cf7699fff238ad522f8cf1586b309c8dd06929f03989f0193000601bc01a91ed1230bd506001a01bc01060eb2010bdb2abf098620d2b2809db713cb84b3aba108f3c7e8e58f06c3d6e6b98b02fbeda2f78501e3f4e1e18377b0fcacdd36a1f2da9320c7c4e9a50aed96f8b709cbcfcfbf08b782bfcb03999ac59502e7d6959901f5c38ff3019a92d29d51ebdad12599d7df16a981b90bd8c3e706c587af039892bf0188869577ca9969d691239cdb22f8cf15919d09cdd306929f0399f10190000501bf013ac71ed1230bdb07001a01bf01dd01000805ea010fc902000be72acb098620f3ebc3cdb313df8da8c88508fcd7c0fdeb06caaf8dc2d702fef2c0a9f901e5dea6ccaf78aba6c0b136d9c085ff20e8f39d990af8a6b4b309d5b9c5db08bfd49397039cbdecc902eac6dbdd01f7bedadf70bfb4f148c1abf925bfe6fb13e3a3a10aadf3ff05add7ed73000501bc018991c96ac2b523c0e722f8cf15a6f109d7bf06929f039d9518000601bc01831ed1220be706001a01bc01c8010203000704ab010bf32ad709862195a586fdaf13f3969de4e90985e79996c706d187b4cca30381f7dddced01e7c7ebb7db79a5d0d48537918db1eb218aa1d18d0b83b5f0af09dfa3bbf708c8a5e6e3039fe193fd02edb7a2a101f9baa5cb71b1e2c5498b86ed25e5f69713f7b0b50ab8b7eb05b390f16f000601bc019cfd6baed923e4f322f8cf15bcc509e1ab06929f03a0b917000601bc01bf1ed1220bf306001a01bc01b3010100000fa702000bfb2adf098621abcbb3f2d71480c6ebf881098bf1d3fcaf06d5c2a3fdab0383fb9bfee501e8e3c3ffa379f797b6bd37b696a4b321a0c0c9850b8aeaedd709e5ea8adf08ce86f3eb03a1f8d8f502efacfbf901fae2829360000501b30149bc98e525ffaaff1484e3ed0abfbab305b6e1c914000501b3018af9f56bf6f123fcfb22f8cf15cafd09e7f306929f03a2d118000501b3013be71ed1220bfb07001a01b301a601000608bf01872aeb09861494cfe194e5099581ac958b06dc9acb86f7038780b9b1d901eacd88eacf7af1c1ca9137ede3d09f21c1eefcf90b95faa9d309efd480fb08d6d8c7b703a59c80a902f29dc2bd01fcddccff50000601b70185f3d926a5ba9b1498f1810ac9fe9f05bc9acd13000601b70185a96ce39524a18722f8cf15e0d109f1df06929f03a5f517000601b701a31ed1210c8706001a01b701930100080a9e01000c8d2af10986149ed49be3970999c998a1b906dfc6decbdd0388c3888b9301ebc1eba0a57baed6d3fb3889caa69521d2c696f30b9bc287d109f4c8fc8908db81b19d03a6edd48302f3d5e5df01fddbb2b552000601b301aae19326b8c1e914a2f7cb0acfa09505bef78f13000601b301cb836d99a724b38d22f8cf15ebbb09f6d506929f03a7c717000601b301c11ed1210c8d06001a01b3018901010000000c912af5098614a5acc2ece3099cceb5d4ad06e1e496a4a10389c4e79c8f01ec8fd7c4897bd7ba8597389c8edfb921ddd5d2ef0b9f9cc6a509f7eca3bd08ddf1f7e103a7f9b6bf02f4d0d2cb01feafa0d957000601b601c3aa8f26c59c9d14a9d1a70ad2e1b905c0dfbb13000501b6018cf9bf6dbdb324bf9122f8cf15f2d709f9f906929f03a8d318000601b601d51ed1210c9106001901b6010f83010100000efb02000c972afb098614afb0fdbb9509a196a1e0db06e590a9e987038b87b5f5c901ed84b9f9df7c94cf8f8138b7f5b5af21eeacece90ba4e4a4a309fce19ecb08e29ae1c703a9cb8a9902f688f5ed01ffad868f5b000501b6014ae897c926d8a3eb14b3d7f10ad883af05c3bbfd14000501b6018dbf996df3c524d19722f8cf15fdc109feef06929f03aaa518000501b6013cf31ed1210c9707001a01b601fa01000501b601ef02000c9f2b83098614bce1cbcead09a7a0dcc6c306e9cb999a8f038d8af497c101eea092c1a77ce695f1b938dcfea7f72284cbe4e10bac99a1cb0a83a7edb308e7fbeecf03abe2cf9102f7fecfc50280d4e2d754000601b60199a9c126f1d8d314c18ba90adf85f705c78cd513000601b6019c916ebbdd24e99f22f8cf168bf90a85b706929f03acbd17000601b6019b1ed1210c9f06001a01b601ee010200000ee902000ca32b87098614c3b9f2d7f909aaa5f9f9b706ebe8d0f2d3038e8cd3a8bd01eeedfee58b7d8ef9a2d538efc2e19b228fdba0dd0baff3e09f0a86cb94e708eaecb59303aceeb1cd02f8f9bcb10281a8d0fb5a000601b301b1f2bd26feb38714c7e5850ae2c79b05c8f58113000501b3018ecacd6edfe924f5a322f8cf1693950a88db06929f03adc918000601b301af1ed1210ca306001a01b301e801000504cc010cab2b8f098614d0eac0eb9109b0b0b4df9f06f0a3c0a3db03909091cab501f089d7acd37de0c0858d3994cbd3e322a5fa98d50bb7a8ddc70a8d91e3cf08f0cdc29b03af85f6c502faef96890282d0adc351000601df01e384b52797e7ef14d598bd0ae9c9e305ccc5d913000601df01a7c56fa881258dab22f8cf16a1cd0a8fa306929f03afe117000601df01d71ed1210cab06001a01df01dd010100001a1d13270403011911060102070d010210000000091d160101102030060e010102010e28000a02f4010caf2b93098614d7c2e7f4dd09b3b5d2929306f2c0f7fc9f039191f0dbb101f0d7c3d0b77e89a3b6a939a7908d8722b189d4d10bbb839c9b0a90b58b8308f3be88df03b091d98102fbea82f50283a49be751000501ba014bfbcdb127a4c2a314dbf2990aed8b8705ceae8514000501ba018fd6816fcc8d2599af22f8cf16a8e90a92c706929f03b0ed18000501ba013deb1ed1210caf07001a01ba01d701010000010700810ec502000cbd2ba1098614eef7f0d6a709be87f984a906faa7faf28d0394d7fdd6e301f2e7fecdd57f97ffa2cb39e7ffd5c522d7ffe6c30bc7fff7c10a9bf0d4f908fdc7ffcd03b3faf1d302ff97ffef0285c9dde50198f4d8c94cd1cce327d0fed914f3ac9b0af9afc505d4db9f02e3eeff0190f8d370cab725c3bd22f8cf16c28b0a9e8506929f03b4d701d6b770a93eb11ed1210cbd0bcf0a9b0983038101e701a5694d372321150f0b07050301130ec4010201bd003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1487,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xedf0200053701d90204011e1602087d0a0712210707020e1100055c01c7020202020b0e0217011404641103300e0b10050ec51600051d01c10100051d01b902032d19025c0a0f1b0e0c0d0a0c050eb7020300000eb71800050601b10100051e01a9021009031811070a1f05023009030b010110050200000ea719000506019f020100000e930700050601fb0100050601f30100050601ef0100050601ed0100050601d30100052101cf020d04070803251019043101010705090410050dcd020300000dcd020100000dc302012400430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block63 (.cons rankEight1155Head1307component_01Block62 (.nil)))
      26 78 0xff10200050601eb0100050601df0100050601c90100050601b50100050601a901000506019501000506018b020100000f850700050601fd0100050601f1020100000eeb02010900330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block65 (.cons rankEight1155Head1307component_01Block64 (.nil)))
      26 97 0xff30200050601eb0100050601df0100051f01cb02040105121904020e02641b0118310e050fc9020300000fb51a00050601a901000506019501000506018b020100000f850700050601fd0100050601f1020100000eeb02010900330101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1483,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2258 0xebb02000cc92ba9098614fbe29e96f709c3f2bca1d906fecbb4dcfd0396d0e9b5f301f3fda5d3c57fe699e8db3a8bc5f5b522eda9f9d30bcf8dfdf10aa294f0a9098699d39903b686fae3038288c6b30286eac9d555000601b4019ba7d727e9ae891587b9af0b83f3b105d898ef038188990191d1e376a6e925e7c922eccb16d7df27000701b401b7fb02000501b4013eed1ed1210cc907001a01b401ba010006049f01cd2bad09861582b89eb4f309c6f6d3d29d0780e88a91d10397d29bf0df01f4caf790b901808eef94e73a9e83fde922f8b5cbbf0bd2e799950aa5b787ad09898a99dd03b792ad8f038383b39f0287be9b8951000601b401b3f0d327f6848d158e938b0b87b4d505da80cb038282dd0192808f76a6e925f3cd22eccb16defb27000701b401b98702000601b401811ed1210ccd06001a01b401b501000508d1010cd32bb30986158cb99ee1ed09cbbcf6db830784938aa0cf039994a7c98101f5bfb1abe70180cbef96f93ab9e18ab723898786a10bd8ad828b0aaaaaa9f3098db383c303b8e3b8d10384bbd6c10288bbd59752000601b701d8de8d28898593159899d50b8cd6cb05dcdc950383bac30192c5d176a6e92685d322eccb16e9e527000701b701bad902000601b7019f1ed1210cd306001a01b701ad01000502e501ab02000cd52bb50986158fe49ef0eb09ccff82b3a50785a1b4faf90399d580e6b701f5e69a8aa10180e099ecff3ac3808ed1238eccef970bda99cfdd0aabfbb5b5098eeba6e503b9a991e70384f98cf70288e5bdf155000501ae014de582cb288fb095159bc6c30b8eb79d05ddd0830383f7e50192dce776a6e9268bd522eccb16edb328000701ae01bb9f02000601ae01a91ed1210cd506001a01ae01aa01020000000cdb2bbb098609d1c5a5bc8b0788ccb589f7039b978cbed901f6dad4a5cf01819d99ef913adedd9b9f239f9ea9f90bdfdfb8d30ab0eed7fb09939490cb03bafa9da90386b1b0990289e2f7ff52000601b10189f08528a2b19b15a5cd8d0b93d99305e0abcd13000501b10193a2a976a6e9269ddb22eccb16f89d0f000701b101bcf102000601b101c71ed1200cdb06001a01b101a3010100000e9702000ce52bc5098609d98fdff5b5078e948acdc9039ddacad1e701f89cdffdf1018282ef9daf3b8cf8b0a123bafbb6c70be8febced0ab98491c5099aadc0f503bdd6db970388e4c0a7028bb483c10198c085ad4ec7a6bb28c288a515b6adb30b9cbcad05e4eef36e000501b00194969776a6e926bbe522eccb178aa30f000701b001bfcf02000501b0013ff91ed1200ce507001901b0010e9602000508c901ff02000cf92bd9098609e8a4d4e8890799a3b5d4ed03a2e1c6f88301fba0f7aeb50183ce99f9eb3be9aedaa523f2b5cfe30bfbbcc5a10ac9af84d909a8e0a1c903c38fd6f3038dcae0c3028ed69ac57b84a3ab53000501d701d5bad303000901d70194f5cf03000501d70195fdf376a6e926f7f922eccb17aeaf0f000701d701c58b02000601d701dd1ed1200cf906001a01d701fe010200001901130530130201011916010107070403010102140000001b06120a3c0217011804010705082b000b08bb010cff2bdf0986079cceb5e3eb03a4a3d2d0a501fc95b1c9e301848b99fbfd3c858be6f32483878ac50c8182ae970acea2a79f09ad898baf03c4e0e2b5038f8383e5028fd3d4d37bbda6bd4a000501a701e7b0d503000901a70197a7f903000601a701c3b576a6e92789ff22eccb17b9990e000701a701c6dd02000501a70140fb1ed11f0cff07001a01a701f701000508af010d832be30986079eeb8b98bf03a5a5858b9101fce38386d70184b3efa8893c97c9efa7248e92dcb10c84dbc9bb0ad1c4bea309aff9d1f303c5ec94e1038ffdf0d10290a7a6877be3a8c94a000501cf01f3aa8103000901cf0198f49503000501cf0196f1e176a6e927968322eccb17c0b50f000701cf01c7e902000601cf018f1ed11f0d8306001a01cf01f30101000001181409130906040518120519010e00000002093f1402012308011b02010c24000b05c501852be50986079ff9b5f2e903a5e5dea8c701fd89ebe5910184c899fe8f3ca0e8f3c12493d8c5a70c86c8978d0ad395c9e509b1b1f59503c6b1edf70390bba7870290d18ee17bf6a9cf4795ad9526f9a6d751000901a40199daa303000501a4019788f776a6e9279c8522eccb17c4830f000701a401c8af02000501a40141991ed11f0d8507001a01a401f1010100000dd702000d9d2bfd098603abee8d89cf0280dbd4d2c90186bc9a86d73d8fdda5f924d69eb0af0c9cdfbae50ae6e2d3fd09c2d59cad03ccf69bff03969cb48f0294c6f7997ddab6974d000501a801c0fedf03000901a801a3a3cb03000601a8019eff77acd727e49d22eccb17efab0e000701a801cef702000601a8019122e11e0d9d06001a01a801d601020000010700810dd302000da12c81098603acefbfc4bb0281a9a68fbd0186e4efb2e33da29baead24e1aa829b0ca0b8d6890aea84eb8109c5c5e2f103ce81ceab039797a0fb02959ac8cd7e80b8a351000501a401ccf88b03000901a401a4efe703000601a401cdab77d0e327f0a122eccb17f6c70e000801a4018301000601a401a522e11e0da106001a01a401d2010200000dd102000da32c83098603adb098e1f10281d08eedf70186f99a88e93dabbab2c724e6efeb910ca2a5a3db0aebd5f6c309c6fe869303cec7a7c10397d4d7b10295c4b1a77e93b9a94d000501c901d2f4e103000901c901a5d5f503000501c90199e4c177e2e927f6a322eccb17fa950f000701c901d0c902000601c901af22e11e0da306001a01c901d0010200000b03011407180612482e01012b04080f0102120000000c09010101520915021c061002030e2a000a01a2010dad2c8d09860283929ac6990187deefb7873dd9d5c7c92582ccf7df0cabc4a7f50af3ebb08d09ce97b6bd03d1a3e5af039a87e7bf01f684d7d97ef2bec74795ad9527f0e48f13b4af9d0a95ab8305a9d4bb02e2f4bb019ad8af78bd872894ad22eccb188c9b0d94e706fc8f03d3a701f3a77fb942e122e11d0dad0bcb0a9b0983038101e701a5694d372321150f0b07050301130dc50101019800310101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1483,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block67 (.nil))
      31 2421 0x20e161a18160101180b08050209080301021200000019010101010118141c1826090d09010101011229000a11d1010be72ac7098620e8c1a8debf13d8a798b8d908f9cbffbcd706c88d8892f302fdeed5949d01e58f99bfab7881eef0b536c6d5a7bb20ddcce4bd0af4c4a1bf09d28fbc8708bfd49397039bafe9ad02eac6dbdd01f6e9bf9b7098d6f548c1abf925b2f2a713e3a3a10aadf3ff05abebe16f000501d70188e2ad6ac2b523c0e722eccb15a6f109d7bf06929f039d9518000601d701831ed1220be706001a01d701cf01010000130e0d023b060202020116170309010504040101141a00070ffb010fbb02000bf32ad309862189efa9f4ab13eca99992cd0982d8c5cea306cee388b0ef0380f2ecc4e101e6f88df68778fbeef4d936fe8fc0d720feefda810affcff3ab09dbf6819308c8a5e6e3039ed280b102edb7a2a101f8e4b3b7718add99498b86ed25d8f4b313f7b0b50ab8b7eb05b1a2f573000501b90189edb16baed923e4f322eccb15bcc509e1ab06929f03a0b918000601b901bf1ed1220bf306001a01b901ba01000505df010bfb2adb098621a08e8082f313f9d599cec50988e0f4afab06d39cb39a970382f5d1bab901e893b0efef79cd99ccf137a38bd1bf219586fdd90b8782a9f309e2baaf9b08ce86f3eb03a0e8e58902efacfbf901fa8bd69f57000501b60149bc98e525f2a0bb1484e3ed0abfbab305b4f2ad14000501b6018aca896bf6f123fcfb22eccb15cafd09e7f306929f03a2d118000501b6013be71ed1220bfb07001a01b601ad010100000f9b02000c872ae70986148dd79aa8b90991edbac0f706d9f2b3b8930385f9e8eafd01e9fca5a6cb7ac799d19537dac5eadb21b6a9f39d0b928dfbdf09eca0f4a708d6d8c7b703a48afc8d02f29dc2bd01fc86cabb5a000601b60185f3d92698a2c71498f1810ac9fe9f05baa9c113000501b6018bd58d6ce39524a18722eccb15e0d109f1df06929f03a5f518000601b601a31ed1210c8706001a01b6019a010200000f9102000c8d2aed09861497d89ad5b30996b3ddc9dd06dd9db3c7910387bbf4c39f01eaf0dfc1f97b8499d3a737f6a2f7a921c6fbadff0b97d3e4d509f19496ed08db81b19d03a5dc87cf02f3d5e5df01fd8484c95a000601ba01aae19326aba3cd14a2f7cb0acfa09505bd858b13000601ba019acf6d99a724b38d22eccb15ebbb09f6d506929f03a7c717000601ba01c11ed1210c8d06001a01ba0190010203000608b9010f8b02000c912af10986149eae9af3af0999b7f4faa106dfba88fbe50388bda6fe8b01ebbeb0feed7baceeffb33888e0ffdd21d286ffeb0b9bacfff909f4b6adf108ddf1f7e103a6e7b9fb02f4d0d2cb01fdd7d5fd55000601b301c3aa8f26b7f9d114a9d1a70ad2e1b905beece713000501b3018cc8fb6dbdb324bf9122eccb15f2d709f9f906929f03a8d318000601b301d51ed1210c9106001a01b3018a01020000000c972af7098614a8af9ba0a9099dfe98838706e2e5898ae30389ffb2d6ad01ecb2eb9a9b7be9ef81c538a4be8cab21e2d8bacd0ba0f2e8ef09f9a9d0b708e29ae1c703a8b8c5bd02f688f5ed01fed5908b57000501b3014ae897c926cafad714b3d7f10ad883af05c1c8b114000601b3018ebd6df3c524d19722eccb15fdc109feef06929f03aaa517000501b3013cf31ed1210c9707001901b3010f8102000601b3019f2aff098614b5db9bdca109a486c6e48f06e79eb3f48b038c8297cc8501edce8e94837cbb99d9dd38c9ba9d9321f8efdea50ba8a59fb709ffedfebf08e7fbeecf03aacfaa9502f7fecfc501fffcb2f350000601b30199a9c126e4a6df14c18ba90adf85f705c597e913000501b3018deb956ebbdd24e99f22eccb168bf90a85b706929f03acbd18000601b3019b1ed1210c9f06001a01b301f501000601b301a32b83098614bcb19bfa9d09a78ade94d306e9bb89a8df038d83ca86f101ee9bdfd0f77ce3ef85e938dbf8a5c72283fbb0910babfebadb0a839095c308eaecb59303abdadcc102f8f9bcb10280d084a750000601b301b1f2bd26f0fce314c7e5850ae2c79b05c6ffc513000601b30199c16edfe924f5a322eccb1693950a88db06929f03adc917000601b301af1ed1210ca306001a01b301ef01000601b301ab2b8b098614c9dd9cb69509ad938cf5db06edf4b49287038f86aefcc901efb782cadf7db599de813980f4b6af229a92d3e90bb3b0f1a30a89d4c3cb08f0cdc29b03adf1c19902faef96890281f7a78f50000601b301e384b5278aa8eb14d598bd0ae9c9e305cacefd13000501b3018ef6996fa881258dab22eccb16a1cd0a8fa306929f03afe118000601b301d71ed1210cab06001a01b301e301000604ca01af2b8f098614d0b39cd49109b097a4a69f06f09189c6db039087e1b7b501f084d487d37dddef8a8d3993b2bee322a59ea5d50bb78a8cc70a8cf6dacf08f3be88df03aefcf3c502fbea82f50282caf8c350000501ba014bfbcdb12796feef14dbf2990aed8b8705ccb6d914000501ba018fa4c56fcc8d2599af22eccb16a8e90a92c706929f03b0ed18000501ba013deb1ed1210caf07001a01ba01dd01010000010700810ecb02000cbd2b9d098614e7e09dbd8309bae5f6908d06f7f5b4bf810393ccd285af01f294b19ce97eec99e4b739d48bdc9922cc87848f0bc482ac850a98aeab9d08fdc7ffcd03b2e4e3df02ff97ffef0284efd5b95e000601dd01d1cce327c3abfd14f3ac9b0af9afc505d2e1db13000601dd01c6df70cab725c3bd22eccb16c28b0a9e8506929f03b4d717000601dd01b11ed1210cbd06001a01dd01ca01020000180705183f02021d0f04090d0301020210000000262106010c1f0518181402030c26000a02ed010cc12ba1098614eeb69ddaff09bdea8dc0d106fa9289f3d50394ce84c09b01f2e282d9dd7f94ef90c339e6c9e4cd22d792d5fb0bc7dbc7a90a9bd0c2a10980b8c69103b3f0968b038092ecdb0285c3a6ed51000501b3014cea95df27d0828114fa85f70afcf0e905d4c9b702e2f4bb0190f58b76a6e925cfc122eccb16c9a70aa1a906929f03b5e301d6b770a93ec51ed1210cc13d001a01b301c501000501b3010cc72ba7098614f8b79e87f909c2b0b0c9b706fdbd8a82d30396909098bd01f3d6bcf58b7fd1ef92d53a82a6f19b22e7e490dd0bcda1b09f0aa0c3e4e70984e1aff703b5c1a1cd0381cb8ffd0286c0e0fb0198c085ad4d8f839927e3838715848cc10b8292df05d7a5810380caf70191bacd76a6e925e1c722eccb16d4910d94e706fc8f03b7b501f3a77fb93ee31ed1210cc70bcb0a9b0983038101e701a5694d372321150f0b07050301130ebd010101b000390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1483,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0xee50200050601df0100053501cd02360a081811351301030102010c050ecb020300000ec70213020d12160218110403131a0911010110050200000ebf3000050601bb0100050601b70100050601af0100050601ad0100050601a5010005060199020100000e810700051801f9020f04070131183f1608040c00061801f50100051801f3020102042525610c2a12190a050200000dd91300050601d30100050601d1020100000dc70213040202011701180414140201010825030c010a01011605022100430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block69 (.nil))
      27 162 0xffd0200051e01f9020601010119060c06090e5d1b31021304101300052201f10100050601e70100053d01d1020801040005170118721e120b0c080e050200000fbd02110202010119170116100102030201010e041b0f0c0116050fbb2900052901af01000506019b010005060193020100000f8d02031811340e0b0220070206020c050f8b020300000f831e00050601f7020100000ef102010900350101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1483,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 238 0xee50200050601e10100053f01cd02060d0301332d2c010303100d0005210110050ecb020300000ec702400302020c0d180f09110205181701050b010302010216050200000ebf2800050601bd0100050601b70100050601af0100050601ad0100050601a5010005060199020100000e810700052001f9020405010811100817120402012a0609080701121500051801f50100051801f30208500908180f09030d090a050200000dd91300052101d5020b2a071015030106010f09150311070110050dd3020300000dd3020100000dc7021104072010290301130811070405030702041205023800430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block71 (.nil))
      27 164 0xffd0200052201f90218071912062302040403181f0204040202020101141700052201f30100050601e70100053301d102150b0608023817310901040307010e050200000fbd0214330407160217030c0802010c050fbb2800053101af01000506019d010005060193020100000f8d021306010f020710200d040401010130070906010214050f8b020300000f832600050601f7020100000ef102010900350101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block66 (.cons rankEight1155Head1307component_01Block60 (.cons rankEight1155Head1307component_01Block59 (.cons rankEight1155Head1307component_01Block58 (.nil)))))
      28 89 0xfe70200051d01dd021a061826170901010a2618010c050fdb020300000fc71800050601b30100050601a5010005060191010005060189020100000f830700050601f90100050601ed020100000ee702010900370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1481,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2405 0xec102000cc72ba5098614f4e8c3f4e309c0de87ccad06fca2ebfca10395ca82c48f01f3acb4dc897fbbeaed9739f8a4f7b922e1e2faef0bcba0fea50a9ee19bbd0984e1aff703b4f5debf0381cb8ffd028693b8d955000601b3018f839927dc949d15848cc10b8292df05d6a7bb0380caf70191a1bf7692b325e1c722e6c916d49127000801b301b501000601b301e31ed1210cc706001a01b301c001000604a001c92ba7098614f892faa8ed09c29ff1e48306fdb0fe8dcf03968ad0cc8101f3d396e0e77fd09281f93a81c2afb722e7a7e9a10bcd8da38b0aa0b282f3098699d39903b5bbabd1038288c6b30286bd9a9750000601b6019ba7d727e2be931587b9af0b83f3b105d79b95038188990191b8d17692b325e7c922e6c916d7df27000701b601b7fb02000501b6013eed1ed1210cc907001a01b601bd010100000eb902000ccd2bab098614fee7e7918109c5a3c693af06ffcda2b0ab03978becdbe501f4a0daeaa37ff8e0abbd3a93fd9fb322f2b1c6850bd0e5ecd70aa3d3d1df09898a99dd03b6c6c5f5038383b39f028790dd935a000601b701b3f0d327ef91ff158e938b0b87b4d505d982c9038282dd0191e6f57692b325f3cd22e6c916defb27000701b701b98702000601b701811ed1210ccd06001a01b701b8010200000eb102000cd32bb109861588e78aad9f09c9e984dab10782f7d8e4b50398cdd6f3bb01f59580f8bd0180b5d5e9e33aafd5c7ad238380919b0bd6aadb890aa8c68881098db383c303b897adab0384bbd6c102888e81cd5b000601b401d8de8d28828fe1159899d50b8cd6cb05dbddd70383bac30192acab7692b32685d322e6c916e9e527000701b401bad902000601b4019f1ed1210cd306001a01b401b001000602e901d52bb30986158c91c0e1a909cbaaeef287078485eaf5e303998ea4fbad01f5bbe2fd9b0180c9fcfec53ab8f2ffab2388c4ffcd0bd896ffef0aaa96efb7098eeba6e503b8dcfabd0384f98cf70288b7e38b51000501b5014de582cb2888b9d7159bc6c30b8eb79d05dcd1b114000501b50192c3bd7692b3268bd522e6c916edb30f000701b501bb9f02000601b501a91ed1210cd506001a01b501ad0100080490010ea702000cdb2bb9098609cff0adb9890787b0a1a9ed039ad08f938301f6b0898bb5018186f2bceb3ad4cba7a5239993cae30bdddbeea10aaf89a5d909939490cb03baade1f30386b1b0990289b587c550000601ae0189f085289bb7b915a5cd8d0b93d99305dfacbf13000601ae0188f37692b3269ddb22e6c916f89d0e000701ae01bcf102000601ae01c71ed1200cdb06001a01ae01a601000505bd010ce52bc3098609d7b9c0afb7078cf6fc80d3039d9395babd01f7f1f3a38b0181ecb6a4d53b82debf9b23b4ebf2dd0be6f9a69f0ab79daae7099aadc0f503bd89e3cd0388e4c0a7028b85eefb0198a5dbdf4ec7a6bb28bb898715b6adb30b9cbcad05e3ef8165000501ad0193fccd7692b326bbe522e6c9178aa30f000701ad01bfcf02000501ad013ff91ed1200ce507001a01ad01990100050785010cf92bd7098609e6cbe69c93079884b1ae9f03a299a289b101faf5c7d2b70183b7bdf4a93bdf84ef8723ec9cc2d10bf9b4969b0ac7c5b58309a8e0a1c903c2c1e781038dcae0c3028ea7bde77aef84e950000501b401cee4a103000901b40194f5cf03000501b40195e4817692b326f7f922e6c917aeaf0f000701b401c58b02000601b401dd1ed1200cf906001901b4010e81010104000701b401fb02000cff2bdd098609eb91a4e395079baee7e2a903a3db8ca18701fbe9ede0d10183f4b3b2cf3bfadd978123fceb8de70bfef984cd0accb7eba509ad898baf03c492ceb7038f8383e5028fa4e2a17ba7fe8f53000501ae01e0d79703000901ae0197a7f903000601ae01a9b77692b32789ff22e6c917b9990e000701ae01c6dd02000501ae0140fb1ed1200cff07001a01ae01fa01020000010700810df702000d832be10986079dcb8c858503a4dca8b0eb01fcb7b1ea8d01849d81dc933c8d9886fd2487f4eacb0c82d1ce990acfd9ba9109aff9d1f303c59de8db038ffdf0d1028ff8a59d7bcdf9d357000501a701eccebb03000901a70198f49503000601a701d7db7692b327968322e6c917c0b50e000701a701c7e902000601a7018f22db1f0d8306001a01a701f601020000000d852be30986079ed99e96b303a59cf6b8dd01fcde93eeeb0184b1a8f0f53c96b5befb248db9d8fd0c84bdf2ff0ad1aaa1c709b1b1f59503c5e3b5ed0390bba7870290a286db7be0f7b5478988d726f2ca8d58000901cf0199daa303000501cf0196eeed7692b3279c8522e6c917c4830f000701cf01c8af02000501cf01419922db1f0d8507001a01cf01f301010000090a0a012a2a0501300606020a010e000000040703010201010e0a17170277012f0d0c01122a000b02ec019d2bfb098603aba49f97b50280afaca7d30186a4feea8d3d8596dee324cff485d50c9ad1acc70ae4f3facf09c2d59cad03cca6d3c503969cb48f02949798c37dc4dccd43000501a101ba95e503000901a101a3a3cb03000601a10184c577acd727e49d22e6c917efab0e000701a101cef702000601a1019122db1e0d9d06001a01a101d901010000000da12bff098603aca5bba7990280fcf0b18f0186cdcd93d13d97d1cedf24dafde2b90c9ea9f6930ae895c9bb09c5c5e2f103cdb1ede9039797a0fb0294eadbbf7dead8914a000501cb01c68d8903000901cb01a4efe703000601cb01b2e977d0e327f0a122e6c917f6c70e000801cb018301000601cb01a522db1e0da106001a01cb01d501010000480118050d010301011815030e0801021000000001170b0e052404020d3a02010c26000a02de010da32c81098603ace689af8b0281a3d2b5ed0186e1f4a8b33da0ef86dd24e0c2d0eb0ca0969af90ae9e6b0f109c6fe869303cdf7bafb0397d4d7b1029594bcfd7dfdd5f3440005019e01cc88db030009019e01a5d5f5030005019e0199c9fb77e2e927f6a322e6c917fa950f0007019e01d0c9020006019e01af22db1e0da306001a019e01d3010100000dc902000dad2c8b09860282e5bccdc30187c7b8909d3dcf829ed324fc9af8e50ca9b3d2f70af1fab5ff09ce97b6bd03d0d3bcd5039a87e7bf01f684d7d97edccadd478988d727e9f2f513b182af0a93cab105a9d4bb02e2b799019abdd578bd872894ad22e6c9188c9b0d94e706faf503d3a701f2fd7fa342e122db1d0dad0bc90a9b0983038101e701a5694d372321150f0b07050301130dc8010200000dbd020d0101110808170402020108081b020410050201b900370101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1481,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block74 (.nil))
      26 2135 0xfbf02000bf32ad10986218494bbafe913e8f2d6e9bf0981919bea9106cdd0f2a3950380b0b3f8db01e6d09f959d78e6fe858336f4d0c88d20f996debb0afddcf4e909da9fa3e108c8a5e6e3039e8ab6cb02edb7a2a101f8b9baad70f79ac3498b86ed25d2b3c113f7b0b50ab8b7eb05b0abf773000501bc0189d5cb6baed923e4f322e6c915bcc509e1ab06929f03a0b918000601bc01bf1ed1220bf306001a01bc01be010200000fb102000bfb2ad90986219aafa68b8113f69cb0b9e7098798c4c8e906d289bae8cd0382b2ec98a301e7eba7a89579b89ad88b3799c6a885218faa98830b858e888109e0e2c1b908ce86f3eb03a0a0eb9302efacfbf901f9e0c0a560000501e10149bc98e525ebdb991484e3ed0abfbab305b3fadf14000501e1018ab2936bf6f123fcfb22e6c915cafd09e7f306929f03a2d118000501e1013be71ed1220bfb07001a01e101b0010200001c1307121808250201120617010216011000000019023201181003160f1e0a010c2600050101070c9e0100000c872ae50986148a9af6f2a30990a3c1d6ed06d8dea7d0e10385b6c0c7cf01e9d3f3c4c97ab285d4d737d0f6f7f921b0c7aeaf0b9097e4e509eac7adfd08d6d8c7b703a3c2b9ff02f29dc2bd01fbdb899953000601b30185f3d92691d6dd1498f1810ac9fe9f05b9b0fb13000501b3018bbcff6ce39524a18722e6c915e0d109f1df06929f03a5f518000601b301a31ed1210c8706001a01b3019d01010000000c8d2aeb098614949a9a8ec10994e9809def06dc88de84eb0386f8aadfa501eac899d2e37aeefb92fd37eccf9ff321c195f9c50b95dcd39709efb9e49f08db81b19d03a593a1b502f3d5e5df01fcd8add357000601e101aae19326a4d4bf14a2f7cb0acfa09505bc8c8913000601e10182b56d99a724b38d22e6c915ebbb09f6d506929f03a7c717000601e101c11ed1210c8d06001a01e1019301000509b2013d1508040101010f09250404040e00000010031d300a050402013c05030102010101011224000b07d101912aef0986149aef86f6d50997ecd4cd9b06dea582a7c70387f9c6ef8901eb95dddc9f7b97c9bcc137ff8a8fef21cc9fd6a90b99b59ce309f2dbb38b08ddf1f7e103a69ebbd902f4d0d2cb01fdabf0cf50000601b601c3aa8f26b1a8ab14a9d1a70ad2e1b905bdf3bd13000601b601b0d96dbdb324bf9122e6c915f2d709f9f906929f03a8d317000601b601d51ed1210c9106001a01b6018d010100000f8502000c972af5098614a4eeaa92f3099cb293949d06e1cfb8dbd10389bbb186df01ec8a83eab97bd4befae7389ae2b7e921dceea1bf0b9efa8b9509f7cde9ad08e29ae1c703a7efa38f02f688f5ed01fea995895a000501ba014ae897c926c4a68d14b3d7f10ad883af05c0cecb14000501ba018cf68f6df3c524d19722e6c915fdc109feef06929f03aaa518000501ba013cf31ed1210c9707001901ba010f840102040006069b010ef902000c9f2afd098614b29883e39b09a2b9bbf2f506e68881a189038bbde9a6a701eda58bfdb17ca5dbcdef38bfd897e121f381db870ba6ab9ead09fe91878508e7fbeecf03aa85d7d702f7fecfc501ffd09b8155000601c80199a9c126ddcde514c18ba90adf85f705c49db313000501c8018dd2d76ebbdd24e99f22e6c9168bf90a85b706929f03acbd18000601c8019b1ed1210c9f06001a01c801f801020000240c01210c02014701010a100007039a010ef302000ca32b81098614b8ecf0cbaf09a5bd90a2a106e8a4a5c3e5038cbf85b68b01edf2d086ed7ccea9f7b338d29387dd21fe8bb7eb0baa83e7f90a81b2d5f108eaecb59303ab90f1fb02f8f9bcb10280a3ddfd55000601b601b1f2bd26eaa1d114c7e5850ae2c79b05c684e713000601b60180fb6edfe924f5a322e6c91693950a88db06929f03adc917000601b601af1ed1210ca306001a01b601f2010200000ee702000cab2b89098614c696ca9bd709abc4b980f906ecdcee899d038ec1bdd5d301ef8dd899e57d9fc6cabb38f788e7d522949ef1b30bb1b4fb910a87f5f3c908f0cdc29b03ada7a6c302faef96890281cae3f55a000601e301e384b52783c9a914d598bd0ae9c9e305c9d3cf13000501e3018eddc36fa881258dab22e6c916a1cd0a8fa306929f03afe118000601e301d71ed1210cab06001a01e301e6010200002704051818180513181502010506060103010102140000000810180c0c2f01091715070902020e2c000a04a7010caf2b8d098614ccebb783eb09aec88db0a506eef992abf9038fc2d9e5b701efdb9ca3a17dc894f3ff3989c3d7d1229fa8ce970bb58dc4dd0a8b97c2b508f3be88df03aeb2c0e702fbea82f502829ea6f151000501b7014bfbcdb127909d9514dbf2990aed8b8705cbbb8314000501b7018f8be76fcc8d2599af22e6c916a8e90a92c706929f03b0ed18000501b7013deb1ed1210caf07001a01b701e10101000001070081000cbd2b9b098614e494b3f0b109b994f4d5ff06f6dc91a5bb039386fc9cd501f1eacac4b37ed6a785ad39ca91dfc322c68ad2f50bc283c6a70a96cd96af08fdc7ffcd03b299dce502ff97ffef0284c2d1a35b000601b601d1cce327bcc2cf14f3ac9b0af9afc505d1e4f902e2b7990190ade57692b325c3bd22e6c916c28b0a9e8506929f03b4d701d6b770a93eb11ed1210cbd3c001a01b601cd010100000ec902000cc12b9f098614eae9a0d8c509bc98c985ab06f8f8b5c89703948898acb901f2b88ecdef7efef5aef139dccccfbf22d194afd90bc5dc8ff30a99eee59b0980b8c69103b3a4f789038092ecdb028596949f0198a5dbdf4cea95df27c996bb14fa85f70afcf0e905d3ccad02ff93910190dc897692b325cfc122e6c916c9a70d94e706faf503b5e301f2fd7fa33ec51ed1210cc10bc90a9b0983038101e701a5694d372321150f0b07050301130ec8010201b900330101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1481,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xee3020807391501010118160101020d020501011400067b010ecf0200050601c90100050601c10100050601bf0100050601b90100050601b10100050601af0100050601a701000506019b020100000e830700051f01fd02080f022b02042d03061211130b020e050dfb020300000df71a00050601f50100052001db021f020101010b132a1402011918030909031300072001d70100052001d50212063121060203010101180a08040a0d040112050200000dc9020100000dbd02012300430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block76 (.nil))
      30 197 0x10890201000010810800050601fd0100050601f50100050601eb0100052301d502020403183b0402041b0a0c010d050105010112050fd3020300000fc11e00050601b301000522019f024701181829040101011602090807050e0202010114170005180195020100000f8f02111a014203021f1d020c0a050200000f87020100000efb026301040b020102020101300e03080e050ef93200051f01f502110705190c18130202011818090303020302010214050ef3020300000ee9020122003b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1481,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xee302482a04021f0a020203070d0421090612000601a9010ecf0200050601cb0100050601c30100050601bf0100050601bb0100050601b30100050601af0100052701a902080e010910182302040304300b02030103010101010116050ea7020300000e9b020100000e832800053a01fd02040501180e0506181533140102020e050dfb1400051b01f9021a1c14260204020101181f060301040410050df7020300000df51c00051e01db020811030b081d2b021b10080907030501101300051801d70100051801d502341c180612240f0c09010a050200000dcb020100000dbf02011b00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block78 (.nil))
      30 191 0x10890201000010810800050601fd0100050601f50100050601eb0100052101d5023602082818181107090401050202010110050fd3020300000fc11c00050601b30100051e019f0202020318181807101912050901070801101300051c0197020100000f8f02110301020202192c161e11060a100e050200000f87020100000efb020a0202030f211814041f0a150a010e050ef93600051b01f502041f07112e0116031501010c0501070110050ef3020300000ee902011e003b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1471,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2629 0x10700810ed102000cc72b9b098614e2df8194f509b8c2badafb06f69fd5dca70392ebbe9ea901f1da8bdeff7ecdd5b1e139c69b96cf22c3dd8dc90bc19f84c30a95f4aceb0984e1aff703b1fc8ef90381cb8ffd0284b0efaf59000601b3018f839927b9ea8b15848cc10b8292df05d1b3dd13000601b301a3f975aca525e1c722c8bf16d4910e000801b301b501000601b301e31ed1210cc706001a01b301d0010006049f01c92b9d098614e686c782bb09ba82fdafd506f7aced80e90393abd4bac701f280cca3917ee1eb808f39cfb0d1c122c99d97a70bc389dd8d0a97c3dfe5098699d39903b2c19ff7038288c6b30284daace150000601b6019ba7d727c08ec51587b9af0b83f3b105d2a6d313000601b601baf775aca525e7c922c8bf16d7df0e000701b601b7fb02000501b6013eed1ed1210cc907001a01b601cd010005078101c902000ccd2ba1098614ecd5d2ddc709bd8482d98906f9c79bc9ed0394ac80f38301f2cdcdabb57f8a969ceb39e1dbc7a522d49daae30bc6df8ea10a9ae2c5d909898a99dd03b3cbc1f3038383b39f0285ada7c554000601b601b3f0d327ccd7b9158e938b0b87b4d505d48cbf13000501b60190e8f375aca525f3cd22c8bf16defb0f000701b601b98702000601b601811ed1210ccd06001a01b601c80100050a8601c102000cd32ba7098614f6cca4a69909c1c5cad79706fceee1b7b30395ecc3c7dd01f3c18ef7eb7fc6d787f539fd9bf7fb22e4ddc7fd0bcc9f97ff0a9fd0dec7098db383c303b59af4ed0384bbd6c10286a9dfdb54000601b301d8de8d27dfc4e7159899d50b8cd6cb05d6e5a113000601b301aded75aca52685d322c8bf16e9e50e000701b301bad902000601b3019f1ed1210cd306001a01b301c00100050a80010cd52ba9098614f9f3ea93df09c3868dabf106fdfbf8dbf50396acd9e3fb01f3e7cfbbfd7fdaecd6a33a86b1b2ed22ea9dd1db0bce89f0c90aa1a091c1098eeba6e503b5e085eb0384f98cf70286d39d8d51000501b4014de582cb27e5e9a1159bc6c30b8eb79d05d7d89714000501b40191c4eb75aca5268bd522c8bf16edb30f000701b401bb9f02000601b401a91ed1210cd506001a01b401bd01000601b401db2baf09861583eabbdcb109c7c7d5a9ff0781a3bec9bb0397ed9cb8d501f4db9188b3018097adc1ad3aa1f1e3c322faddeef50bd3c9faa70aa68eaaaf09939490cb03b7afb8e50386b1b0990287cfd5a351000601ae0189f08527f8d6cf15a5cd8d0b93d99305dab0f913000601ae0189e575aca5269ddb22c8bf16f89d0e000701ae01bcf102000601ae01c71ed1210cdb06001a01ae01b501000508c0010ce52bb9098609cf8aa2d1c10786e5b38085039aae8bc5eb01f69bd3dd8d0180fc99c9933acfdd89fd23969e9fcb0bdcdfb5990aae9ba991099aadc0f503ba898ddb0388e4c0a702899f889d0197a28bd94ec7a6bb28988cf115b6adb30b9cbcad05deefc765000501b00192fcdb75aca526bbe522c8bf178aa30f000701b001bfcf02000501b0013ff91ed1200ce507001a01b001a9010005038b019102000cf92bcd098609de8fbda0c50791e99bed99039fafe9e09701f99cd986c10182c5f1d8df3babb3d6f123cd9f80f70bef8aaafd0abeb5a6d509a8e0a1c903bfbcb7c7038dcae0c3028cbdee917a84ec9f53000501db01adb4a703000901db0194f5cf03000501db0194e2c775aca526f7f922c8bf17aeaf0f000701db01c58b02000601db01dd22bd200cf906001a01db01900102000015042f0623030104051d1306060604010101120000001a0502010218210f200a1d0118010e2a000a0bd1010cff2bd3098609e2d1859ed3079590e1dadf03a0f0acb4f101fa909ad2f7018382b2c3e93bc6f487c723dddf9e910bf4cab4db0ac3a3bfc309ad898baf03c18beac1038f8383e5028dbaa6a77abdb4a950000501b001bf97e103000901b00197a7f903000601b001a7c175aca52789ff22c8bf17b9990e000701b001c6dd02000501b00140fb22bd200cff07001a01b00189010100000e8502000d832bd7098609e5d28ac8870797ab90a3e303a1f0d8edad01fadd9bdb9b0183aadde0c53bd99efdab23e8dfb1cd0bf89fe5ef0ac6c2a5b709aff9d1f303c2968cbd038ffdf0d1028e8da18b7ae38f8559000501b001cb84dd03000901b00198f49503000601b001d5bd75c28927968322c8bf17c0b50e000701b001c7e902000601b0018f22bd200d8306001a01b00184010200000e8302000d852bd9098609e792cd9ce10798b8a7c8a503a2b0ef89cb01fb83dc9fad0183bef3aef33be2b4b89d23ee9fbbab0bfa8abeb90ac891d8b109b1b1f59503c2db9dbb0390bba787028eb6debd7af5fcb346cbd2a126d0fb9b61000901a70199daa303000501a70195ecbb75d48f279c8522c8bf17c4830f000701a701c8af02000501a701419922bd200d8507001901a7010e8202000507bd010d9d2bf1098607a5d6befebd03a8b2f9dcb301fed1e2d1850185b0f6db9b3cd0b5faf524b0a0b0930c908ae5b10adbcabbe909c2d59cad03c998e9a303969cb48f0292a8bf957cd89cdb4a000501a70198898303000901a701a3a3cb03000601a70180a377acd727e49d22c8bf17efab0e000701a701cef702000601a7019122bd1f0d9d06001a01a701e701000601a701a12bf5098607a7f0edc7c103a9b3a694ef01ff9ee3d9a90185d9a1f7f73ce2e0f0d924bba0c3cf0c93e096c50adee9a1dd09c5c5e2f103caa38b9f039797a0fb0292fbb9f97cfdf7b749000501a101a3f5ff03000901a101a4efe703000601a101ae9f77d0e327f0a122c8bf17f6c70e000801a1018301000601a101a522bd1f0da106001a01a101e301010000000da32bf7098603a9f3bcb18d01ffc5a49dbb0185edb7c6a53cebf6abcb24c0e0cdad0c95caef8f0ae0b8d4d709c6fe869303cae89c9d0397d4d7b10293a4f7ab7d90e4e54a000501a401a9ecbd03000901a401a5d5f503000501a40198c59d77e2e927f6a322c8bf17fa950f000701a401d0c902000601a401af22bd1e0da306001a01a401e1010100000dd702000dad2c81098603acb4abbea3028185e6f2950186d2a3ce8b3d99e1d28524dca0fe830c9ee0aa810ae8c5d3b909ce97b6bd03cdc1f193039a87e7bf01f684d7d97def87cb46cbd2a127c7bcf313a0a2890a8ae79705a9d4bb02e084ef0199b89378bd872894ad22c8bf188c9b750007019501d3a702000501950142e122bd1e0dad07001a019501d6010005019501cb02000db92c8d09860187cba5a49f3dd0e2b3b124fda1b8b70ca9e0bdbd0af2a28595230006019501d0e0d787040007019501979383030009019501aceb93030009019501cfc695019ac2870189a5835c91d128b8b918a1ef140007019501d6cb0200060195019d22bd1b0db906001a019501ca010200000dc902000dbb2c8f09860187dfbaf2cd3dd9f7eea32582e1c2950cabcb96870af3f1b88f08a2eed1ef03d1a5e88502e0fa9ba501c7b4e3b960a1aaad32b683f319b0cde90de098ab06b5b68303d08b8f019ad9850189b9b95c91d128bebb18a5bd0d94e706f4f303d79101f1ab7eb543a722bd1b0dbb0bbf0a9b0983038101e701a5694d372321150f0b07050301130dc801020198003b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1471,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block80 (.nil))
      32 2539 0x108702000bd52aa909862094f1c0a6c913a690f3b0df08e2e4e2fef106b7b0a6baf502f6a1cbd4fb01e0c7adb2fd75d085bfa335bbd3f9ed208a98e2db0ad8ddcbc909b9c6d4c108b2d9d5e5039397c6eb02e69df1f701f1f4c48d6dfae4e347d2e3cb24d3cca113c58fc30a9e8e9d059e9d9773000601b80185eb699fff238ad522c8bf1586b309c8dd06929f03989f17000601b801a91ed1220bd506001901b801108602000505fe010bdb2aaf098620a5b79dcaa713b087c4f9b108e7a6aafcff06bad7eca8bb02f7e28ea9d501e1baeeffb3768cc6aaad35d794aac3209ad8fff50ade9dd5a709beb4edaf08b782bfcb0394e6f9e502e7d6959901f2f0fca36eb3aced47f7d18524e6b9cf13cf968d0aa3b09305a0f5f96f000501b80186cae569d691239cdb22c8bf15919d09cdd306929f0399f118000501b8013ac71ed1220bdb07001a01b801fb01000505ff010be72abb098620c6c2d891e313c3f4e88ad508f0a9baf99b06c1a6f883c702fae393d38901e3a1f2989f7785c880c1368e958bef20bbd9baa90ae99de8e309c8919f8b08bfd49397039885dfd902eac6dbdd01f4e9eccf6fa4bd8148c1abf9258c94ab13e3a3a10aadf3ff05a6a7bd6f000501bc0187d4d96ac2b523c0e722c8bf15a6f109d7bf06929f039d9518000601bc01831ed1220be706001a01bc01e5010100000fd102000bf32ac7098620e7ce92d99f13d7e28b9bf908f9accaf5b706c7f683ded302fde498fcbd01e588f5b18b77fec9d6d536c595ed9b20dcd9f4dd0af49dfc9f09d1edd0e708c8a5e6e3039ba4c5cd02edb7a2a101f6e2dcfb60000601d2018b86ed25b1ef8713f7b0b50ab8b7eb05abd98113000501d20188decd6baed923e4f322c8bf15bcc509e1ab06929f03a0b918000601d201bf1ed1220bf306001a01d201d0010200000104021b180b030a6b0c01300c0d0e14000704d2010fc302000bfb2acf098620fdd5e4b3c713e580a2d29108ffaed5c89f06ccaae0f0db02ffe4f1edb501e6a2f7c1d378cfa0908d36e9ebd8e320f2da9bd50afbc8dec709d8ab9ccf08ce86f3eb039db989c502efacfbf901f888d2c35b000501b90149bc98e525cb80ef1484e3ed0abfbab305afa4d914000501b90189bac56bf6f123fcfb22c8bf15cafd09e7f306929f03a2d118000501b9013be71ed1220bfb07001a01b901c20100050ebb010c872adb0986219ee19efb8313f8edc5e3b50988b1e5c4bb06d2f9eccbe70382e5f796e901e889fadabf79c8a1e6a137a0ecba8f2193dad6890b86c8f28309e287ceab08d6d8c7b703a0d7efb902f29dc2bd01fa81c2ef57000601b30185f3d925f0dbcb1498f1810ac9fe9f05b4d69d13000501b3018ac4b96ce39524a18722c8bf15e0d109f1df06929f03a5f518000601b301a31ed1220c8706001a01b301af0100060392018d2ae109861482e497ac87098cf3adc2c906d6a1b2b9ad0384a6b9ebc301e8fdbca6f57a84e2d1ab37bcaceae521a49af3a30b8c88fbe109e6f5e79908db81b19d03a2a7a2b302f3d5e5df01fafdfb8550000601df01aae1932683c8f914a2f7cb0acfa09505b7aeff13000601df0189b36d99a724b38d22c8bf15ebbb09f6d506929f03a7c717000601df01c11ed1210c8d06001a01df01a5010100000a021b161a0b060417020a0b1c020e000000012808170114010101010b25031005011028000a0baa010c912ae509861489b3a38793098ff4b2ebfd06d8bbe182b10385a6e6a3ff01e9cabdaf997aad8dee8737ced7e0c921af9b86df0b8fdeacf509ea94cd8d08ddf1f7e103a3b1c4af02f4d0d2cb01fbd0f5e951000601b301c3aa8f269091ed14a9d1a70ad2e1b905b994eb13000601b301b7af6dbdb324bf9122c8bf15f2d709f9f906929f03a8d317000601b301d51ed1210c9106001a01b3019f01000601b301972aeb09861493a9f4cfe50994b5faea8b06dbe3a6eff70386e7a8f8d901eabdfefbcf7ae9ced99137ea98919f21bfdba3f90b959eb6d309ef82e5fb08e29ae1c703a580f7a902f688f5ed01fccdadff50000501b3014ae897c926a2ff9b14b3d7f10ad883af05bbedcd14000501b3018bfca96df3c524d19722c8bf15fdc109feef06929f03aaa518000501b3013cf31ed1210c9707001a01b3019501000601b3019f2af3098614a0c88c85fd099ab885bcf306e0988481ff0388e881e9d101ebd8818c977bbaa592c9388eedfce721d5dbcaf10b9cc998fb09f5c0b1e308e7fbeecf03a795bba102f7fecfc501fdf3a3c750000601b30199a9c126bc918314c18ba90adf85f705bfb9a513000501b3018cd8a16ebbdd24e99f22c8bf168bf90a85b706929f03acbd18000601b3019b1ed1210c9f06001a01b3018901000604a101a32af7098614a79797e189099db98ae6a706e2b2b2cb830389e8aea28d01eca58294bb7be2d0afa538a198f2cb21e0dbdead0ba09eca8f09f8df97d708eaecb59303a89fdd9d02f8f9bcb101fec69eab50000601b701b1f2bd26c8d9f714c7e5850ae2c79b05c19f9113000601b701869d6edfe924f5a322c8bf1693950a88db06929f03adc917000601b701af1ed1210ca306001901b7010f8302000a01b701ab2aff098614b4b5af97a109a3bb95b98f06e6e78fdd8b038be987938501edbf84a5837cb3a6e8dd38c5eede9321f6dc85a50ba7c9acb709ff9ce3bf08f0cdc29b03aab4a19502faef968901ffec93f350000601b701e384b526e1ebdf14d598bd0ae9c9e305c4eae902e084ef018de2956fa881258dab22c8bf16a1cd0a8fa306929f03afe101d6b770a93dd71ed1210cab3c001a01b701f70101000001070081000caf2b83098614bb84baf2ad09a6bc9ae2c306e981bea68f038ce9b3cbc101ee8c85ada77cdbd285b938d899d3f72281dc98e10bab9eddcb0a82bbc9b308f3be88df03abbec39102fbea82f50280bf8ed75b000501b3014bfbcdb126eeb4d314dbf2990aed8b8705c6d0d502faebdf018e909175aca52599af22c8bf16a8e928000701b301b0ed02000501b3013deb1ed1210caf07001a01b301f101010000000cbd2b91098614d299a3f19709b0ffedb3b906f0dde1a5dd0390aacf919301f099c98aa57de8e9a9fb3998aff09522a89cdcf30bb889c9d10a8de7ae8908fdc7ffcd03afa2ba8302ff97ffef0282e1bcb557000601b601d1cce3279ab3e914f3ac9b0af9afc505ccf58f02fe98cd018fb18375aca525c3bd22c8bf16c28b27000701b601b4d702000601b601b11ed1210cbd06001a01b601dd010100000ed902000cc12b95098614d8e8afcca309b480f2dced06f2f88feee10391aafbc9cf01f0e6ca92c97e9194c6d739aadae5f922b39cf0af0bbbdefae50a918693fd0980b8c69103b0acdbff038092ecdb0283b4b7990197a28bd94cea95df27a6fcdd14fa85f70afcf0e905cedafb02ff9391018fdeff75aca525cfc122c8bf16c9a70d94e706f4f303b5e301f1ab7eb53ec51ed1210cc10bbf0a9b0983038101e701a5694d372321150f0b07050301130ed8010201b9003d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1471,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 140 0xedf0200050601d90100050601d10100050601cf0100050601c90100050601c10100050601bf0100050601b70100050601ab01000506019301000520018b0201010101011815031178042d050105070b0212050200000e87020100000e852100050601e90100050601e50100050601e30100050601d70100050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1471,2,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block82 (.nil))
      34 176 0x109f02000506019b01000506019502010000109102060f021915012f02171007031104011700053501108f0203000010890800050601fd0100050601e70100050601d30100052301c502130204030e460b010b25090303020501010112050fc3020300000fb11e00050601a70100052201a102130101061f39020501191601010f02040101010114050200000f971d000506018b020100000f850700050601f9020100000ef302010900410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1471,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 163 0xedf0200050601db0100052101d302020e091c0c1904020301013d0301060210050ed1020300000ecf1c00050601cb0100050601c30100050601bf0100050601b70100050601ab01000506019301000522018b0229110a041826050201010118210801010202010114050200000e87020100000e852300050601e90100050601e50100050601e30100050601d90100050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block84 (.nil))
      34 166 0x10a102000506019d01000506019502010000109102080a070a0b011a0a0e13020101310f06010101011405108f0203000010892600050601fd0100050601e70100050601d30100051b01c5020e122c173a010d0203010a050fc3020300000fb11600050601a70100051e01a1021701183c04310707020701020201010210050200000f9719000506018b020100000f850700050601f9020100000ef302010900410101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block73 (.cons rankEight1155Head1307component_01Block72 (.cons rankEight1155Head1307component_01Block70 (.cons rankEight1155Head1307component_01Block68 (.cons rankEight1155Head1307component_01Block79 (.cons rankEight1155Head1307component_01Block77 (.cons rankEight1155Head1307component_01Block75 (.nil))))))))
      18 1706 0x108702000bcb2aa9098620958ea5e7f113a6a296d7f708e2ecd090d906b7b687c7fd02f6a49adaf301e0c8f6b6c575d0eee5db35bc83e8b5208ab5bed30ad8e794f109b9cf8fa908abc0a5bb03939aafe302e3eae1e901f1f69cd50198c085ad50d289c724d3ed8915ff8e9f0bc2cac106bc8fdf039294a9018686e376a6e968c5e122eccb22e6c914f4ad09c0c306929f0395c10194000501bf0139f71ed1230bcb07001901bf01108602000501bf01ff01000507e401ad098620a09bdb95bd13acf783c08b08e5f0a4c08506b9d2abead902f7a5b6ead701e196bac08175f9bd8f9f35cebed8b12095bf9bb70adcbfdebd09bcf0de9540000707e401a5ca8703000707e401c9dfd103000607e401edf59b24e0c0f51686da930bc6c7cd0f000607e4019f950186b58706000a07e401e6c902001807e4011a01bf01fe010203000706a501d101000606a501e2b5eca313b0a1b9f49508e7b28ed7db06bae0bdfc8702f7e684f2c901e1bd9cc4df768de4a48135d7dc90af209b8489e90adeac83a309bec1c5cb3b000608930194eb9799040006089301f2f3c18f04000508930150fbeb8524e6eaeb168ac08d0bc8c69310000508930193e4cb0186cc9907000a089301e6c9020019089301c901001b06a50106089301b3098620b0efeb99ef13b6f6a6dca908eab5e3878706bcfce29ee302f8e7a182ad01e28ae0ce9b76b6b2cdc535ea9780ab20a68de6cd0ae284ccef09c1e394b740000608930195f6b1bd040007089301c7848b03000608930197d6d924f3bed716928c810bccc39f0f000508930194efb70186fabd07000a089301e6c90200180893011a01bb01f3010005089301e9010005089301b9098620c1c3fb9ea113c0f5c9f8c708eefba1ce8906c0a798d2ed02faa98b9a8301e2ff86dcb576f3a88beb3685efa8a520b6dcb1e30ae7c9bba109c6d5cad940000608930197c798f3040007089301c4a8c56f93b5ab07000508930186bcb9030009089301a5bfbf03000501d70187bff3030007089301e6c90200180893011a01d701e8010200006f04030101220e14040903050402011c14170101141a000801d301d302000be72ac5098620e2ec9ba78513d4f490b18308f8869edc8d06c6fc85bb8102fdacdfc9af01e4e7d2f8e977ed9388b736bd9ff89920d7f9c88f0af2d3988509d0bab79d08bfd49397039ae8e7df02eac6dbdd01f6bef1b97085a7f748c1abf925acb7fd13e3a3a10aadf3ff05aaf5db02e2b7990188cadf6ac2b523c0e722e6c915a6f109d7bf06929f039d95018f000501d7013b831ed1220be70bc909001801d701d201001c06bc010ffb02000bcf2aaf098620a5e5a6b2e713b0a39784f108e7b2f399bf06bae187d6fb02f7e6a6b39501e1bdb0d1f3768deee7ed35d7e0f583209b86f9b50adeacfde709bec2b1ef08aeb0ebff0394ebbba502e4e5ced501f2f3d6e30198f4d8c950fbf2a124e6ee8f168ac2890bc8c79706beadd30393e4ef0186cca576cfd568e9ed22f8cf22eccb14fbc909c3e706929f0396cd0194000601ee018b1ed1230bcf06001a01ee01fa01020000750101151c27040301011602090a05020a0502020301160000001202161b13140303020c0a3003010e2e000a04ba010bd12ab1098620abacfbf6b913b3ce9793ef08e8f4fef1e106bbefb2b1a502f8a6ffd0cb01e1e499b0ad76a299bdf335e0fff99d20a0cce2ab0ae099cbb909c093bdb108afe98fa10395b194bb02e5a3858b01f39dbfbd01998f82975189eabf24ed9991168ea8d70bcac68906bfbccd0394aab10186e3bb76e48b68fbf322fed122eccb14ff9709c5b906929f0397930190000601bc01951ed1230bd106001a01bc01f701010000000bd52ab5098620b6bca6fddd13baa497b1eb08ebf996a2a506be8c87e5f902f9a8b28bb701e2b1eaeda176caeee9ff35f3be81d120abd8b4970ae3f2e6dd09c3b5d4b508b2d9d5e50396bcc6e702e69df1f701f3f190f10199c3d5b351a5dafb24f9ef951695f5f30bcec3ed06c1dac10395b5b5018791e7778cf7699fff238ad522eccb1586b309c8dd06929f03989f0196000601bb01a91ed1230bd506001a01bb01ef010100000fe502000bdb2abb098620c793a7c8d313c4a597dee508f0bfb9ab8b06c1b787f4f702faeabde3d901e3a6a588cf7787eeec91368f9b8e9f20bca9eef90ae9b8cfd309c8a8f6fb08b782bfcb03988dd2a902e7d6959901f4eecaff6fa6d0d147f7d185258cf09b13cf968d0aa3b09305a6b4cd02e2f4bb0187d7a969d691239cdb22eccb15919d09cdd306929f0399f101d6b770a93ac71ed1220bdb0bcb0a9b0983038101e701a5694d372321150f0b07050301130fe4010201be00190101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1459,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2356 0xccd2b95098614d6f387869b09b391b1dff506f2a6ad8289039185e5f5a701f0d0a3c6b17e85bda4ef39a5b390e122b0858a870bbad783ad0a908e848509898a99dd03b084d6d7038383b39f02839cb48152000601b301b3f0d327a3aae5158e938b0b87b4d505ce98b313000501b3018fd1d774b1e125f3cd22a4b316defb0f000701b301b98702000601b301811ed1210ccd06001a01b301db01000605e601d32b9b098614e0dfa9eac509b7ce9ed3ab06f5cab8ce970392c4dfc6b901f1c2ecc3ef7ec1bef8f139c0d6e5bf22c0b489d90bc091adf30a94f7939b098db383c303b1d2b1890384bbd6c1028497ea9f50000601ca01d8de8d27b684bb159899d50b8cd6cb05d0eead13000601ca01968974b1e12685d322a4b316e9e50e000701ca01bad902000601ca019f1ed1210cd306001a01ca01d3010100002c181e0f0101141b140303010c12000710b8010ed102000cd52b9d098614e483b5b6d309b98d98a4bd06f6d6bcbcf1039384b2e1bf01f1e984edd97ed5bfbfc739c9e2d78922c5eeb49f0bc1fa91b50a96c4edcd098eeba6e503b296f9ef0384f98cf70284c0fca955000501b6014de582cb27bca2ad159bc6c30b8eb79d05d1e0ab14000601b601acef74b1e1268bd522a4b316edb30e000701b601bb9f02000601b601a91ed1210cd506001a01b601d0010200000ec902000cdb2ba3098614edefd89afd09bdca8597f306f9fac888ff0394c3acb2d101f2dbcdeb977f91c193c939e586abe722d69db3f10bc7b4bbfb0a9badfce309939490cb03b3e4d4a10386b1b0990285bcb2c75a000601b30189f08527cefc8315a5cd8d0b93d99305d4b6a513000501b30190f1a174b1e1269ddb22a4b316f89d0f000701b301bcf102000601b301c72299210cdb06001a01b301c801000506ea010ce52bad098614fea49297c309c584e5adcd06ffb6dbb2c1039781ccb9ef01f49ac7bca97ff5c3f4f73a92c1e3d922f1c188cf0bd0c0adc50aa3b2c0dd099aadc0f503b6bbc09f0388e4c0a702878a8cf901968492854ec7a6bb27ee91bd15b6adb30b9cbcad05d8f09b6a000501ad0191e39f74b1e126bbe522a4b3178aa30f000701ad01bfcf02000501ad013ff92299210ce507001a01ad01bb01000601ad01f92bc1098609d3faa5d981078aaf8285c5039bfe8cc8ab01f798badecd0181bdc9b7d33aedb8d3bd23a888b28b0be2d890d90ab3bbc8d109a8e0a1c903bbe9989b038dcae0c3028aa5c1dd7985b5934f000501ad0185adfb03000901ad0194f5cf03000501ad0193c79b74e7eb26f7f922a4b317aeaf0f000701ad01c58b02000601ad01dd2299200cf906001a01ad01a301000501ad010cff2bc7098609d8b792ccb7078dd38dd1d3039dbd8699bd01f88b83dc8b0181f9cb8bd53b88dca89b23b8b7b1dd0be892bb9f0ab8a4d7e709ad898baf03bdb6f2cd038f8383e5028ba0f7fb79bdc29550000501ad0196feed03000901ad0197a7f903000601ad018bcd759dfd2789ff22a4b317b9990e000701ad01c6dd02000501ad0140fb2299200cff07001a01ad019b01000607f901832bcb098609dbb585eedb078feb95af87039ebcaccfc901f8d7b4afdf0182a1cc99813b9af48baf23c3ac86e90bebe482a30abbc08ccb09aff9d1f303bec08499038ffdf0d1028bf39c8f79e2f5c14f000501b001a2dfb903000901b00198f49503000601b001b99975c28927968322a4b317c0b50e000701b001c7e902000601b0018f2299200d8306001a01b00197010100000e9502000d852bcd098609dcf3ffbfed0790f7999de1039efbffeacf01f8fdccd9c90182b5ccdfd73ba3fffcf923c8e6b1af0bedcce5e50abd8de6fd09b1b1f59503bf84ccff0390bba787028c9cae9979f5cf9759000501a701a8cfdf03000901a70199daa303000501a70194cfff75d48f279c8522a4b317c4830f000701a701c8af02000501a70141992299200d8507001901a7010e9402000603fb019d2be50986079e87c7ce9903a4f7e6af9701fcc7f0cfc10184a5d3afdf3c918ecff1248aa2aff70c83b68ffd0ad0b2a3d509c2d59cad03c5bbb6c703969cb48f02908a87917bd6839f49000501aa01ef93a703000901aa01a3a3cb03000501aa0196e1c777acd727e49d22a4b317efab0f000701aa01cef702000601aa019122991f0d9d06001a01aa01f901000506d501f502000da12be9098607a09fcfabcd03a5f78ce5a301fd94a1a3950184cdd4bd8b3ca3a6b38524959785830c8787d7810ad3cdd8b909c5c5e2f103c6c4c893039797a0fb0290dcaba57bfbb6cb4681f7ad26faf3f355000901aa01a4efe703000601aa018f9377d0e327f0a122a4b317f6c70e000801aa018301000601aa01a522991f0da106001a01aa01f4010200000df302000da32beb098607a1abd39aa703a6b6e080a901fdbab9ccff0184e1d583e13cacb2a4cf249ad1afc90c88f0bac30ad59bb2eb09c6fe869303c78990f90397d4d7b1029185bdaf7c8e90a153000501a10180e49903000901a101a5d5f503000501a10197a5f977e2e927f6a322a4b317fa950f000701a101d0c902000601a101af22991f0da306001a01a101f201020000000dad2bf5098603a8f58087c701fef9b39e910185c5d7e58f3cd9eddcc124b5f584a70c91fcac8d0add9ff6e509ce97b6bd03c9dffcf7039a87e7bf01f684d7d97cebd0cf4681f7ad279e95d7138c94f50a80a3ab05a9d4bb02dd95a3019897f778bd872894ad22a4b3188c9b720007019801d3a702000501980142e122991e0dad07001a019801e701010000000db92c8109860280dec5998d0186bddb8d933d90b585fd24d6d383cb0c9cf181990ae6f295912c000601c801ccfbb1db04000701c801c795a703000901c80192aef703000901c801cbe2910199a0db0189a5835c91d128b8b918a1ef14000701c801d6cb02000601c8019d22991c0db906001a01c801db010100001b02160c030c180f04040118180c03040501120000002201014e040902010101120618160201102c000a01b2010dbb2c830986028184ddc2f70186d1dbd3e93d99c0f7c724dc8dae910c9ed9e4db0ae8bfefc3089a9cfea303cdbffac102de89d4e101c5e4c6e55fbce8c93281b0d719968dd50dd1eaaf06aedca703cca6c30199b7c10189b9b95c91d128bebb18a5bd0d94e706edd703d79101efaf7db143a722991c0dbb0bb30a9b0983038101e701a5694d372321150f0b07050301130dd9010100000dcf0219130404581f040e08050dcd020301a800390101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block87 (.nil))
      32 2425 0xbf32abb098620c5acfbbe9313c39afda5a508f080d09ccb06c188ff8cb702fad5c5b49901e399dcec8f7781a4b8d1368c9c99df20bac48fb90ae8ec859309c7e5a0bb08c8a5e6e30397f78ae902edb7a2a101f4e186bf58000601b9018b86ed258ae9db13f7b0b50ab8b7eb05a68f8d13000501b90187cfe96baed923e4f322a4b315bcc509e1ab06929f03a0b918000601b901bf1ed1220bf306001a01b901e701000513c5010bfb2ac3098620db9dc8e49b13d0ababd5dd08f5fcb6e19306c5b98ec79f02fcd492a0b101e4b2be93b777d1a6d3a936b0cbe08720d0adb9d10af08f939b09ce9c8a8308ce86f3eb039a89ae8102efacfbf901f685cee757000501bc0149bc98e525a3e1a31484e3ed0abfbab305a9d78514000501bc0188ab816bf6f123fcfb22a4b315cafd09e7f306929f03a2d118000501bc013be71ed1220bfb07001a01bc01d9010100000fc502000c872acf098620fc86bcdda713e483f19eb108fef690c7ff06cc81a5dfbb02ffd285c2d501e697d08eb378c9a9fbad36e79389c320f18bb8f50afb83e8a709d7eea8af08d6d8c7b7039da4e2e502f29dc2bd01f7fcbba360000601e90185f3d925c994cf1498f1810ac9fe9f05af82f913000601e901b3e56ce39524a18722a4b315e0d109f1df06929f03a5f517000601e901a31ed1220c8706001a01e901c401020000080202030828290619180f0402010102100000001b02091018180f060101011817010e050501122c000b0eed018d2ad50986218cbaf6d9ed13edf09482db0983b2fdbbb506cfa5b1abc9038190ff93e701e78a998bf17985abcfaf3782b6dea12181bab8c70b80be92ed09dcd7b7c508db81b19d039ef2bd9702f3d5e5df01f8f7f1c156000601ce01aae19325dbeea514a2f7cb0acfa09505b1d8f313000501ce0189f8976d99a724b38d22a4b315ebbb09f6d506929f03a7c718000601ce01c11ed1220c8d06001a01ce01bb010100001204010105060c022f10020202034801101600070d9a010fb502000c912ad9098613f4b8ab9af70986b0f0ddd906d1bdb988fd038290a5c9f301e7d6c9dfc579adacdcdb3794cec1b5218caf8dd30b848fd9f109dff2eca908ddf1f7e1039ffbcee302f4d0d2cb01f9ca95d555000601b601c3aa8f25e8aa8914a9d1a70ad2e1b905b3bcef13000505e0018aa5e36dbdb324bf9122a4b315f2d709f9f906929f03a8d318000601b601d51ed1210c9106001a01b601b401000502f001ab02000c972adf098613fea4cdffa1098aedddd18f06d4e1c4d58b0383cf9f9b8501e8c992dd8379e9aeb0dd37aff29693219cde8da50b89ca84b709e4dbfbbf08e29ae1c703a1c9a99502f688f5ed01fac5cbf354000501ba014ae897c925fb83df14b3d7f10ad883af05b692e902f58cc7018aea9574b1e124d19722a4b315fdc128000701ba01aaa501d6b770a93cf31ed1210c970e001a01ba01aa01000902f0019f02000c9f2ae70986148bb4fcafd90990e9c495d706d991d48ff30385cdec879d01e9e1f484ab7ab9b0cbb537d4a1dcbb21b2c7b7bd0b90ed92bf09eb92e58708e7fbeecf03a3dbccad02f7fecfc501fbea949b54000601b60199a9c12693fba714c18ba90adf85f705b9dae102f781cf018bc5ad74b1e124e99f22a4b3168bf927000701b601acbd02000601b6019b1ed1210c9f06001a01b6019e01000502f0019902000ca32aeb09861491fd93c7f50993e7b7b7fb06dba9dbeda70386cd92bda901eaaea4d7ff7ae1b1d8e137e6b9bfcf21bdbc8cc90b94bed9c309eeae99eb08eaecb59303a4e4ddf902f8f9bcb101fcbcb8af54000601ba01b1f2bd26a0b78b14c7e5850ae2c79b05bbbedd02f7fc93018bf2f974b1e124f5a322a4b316939527000701ba01adc902000601ba01af1ed1210ca306001a01ba019801000802f0010f8d02000cab2af30986149f8dc1f8ad0999e39dfcc306dfd9eba88f0388cbdfa9c101ebc785ffa77bb1b3f3b9388ae985f721d3a5b6e10b9be1e7cb09f4e583b308f0cdc29b03a6f7819102faef968901fde180d755000601b601e384b526b9aed314d598bd0ae9c9e305bf86d513000601b601ce9174b1e1258dab22a4b316a1cd0e000701b601afe102000601b601d71ed1210cab06001a01b6018c010200000f8702000caf2af7098614a5d5d990c9099ce1919ee706e1f1f385c30389cb85dfcd01ec93b6d2fb7bd9b580e5389d80e98b21de9a8bed0b9fb3aecf09f880b89708f3be88df03a88092dd02fbea82f501feb3a4eb5a000501b7014bfbcdb126c5eab714dbf2990aed8b8705c0ead114000501b7018cfbdd74b1e12599af22a4b316a8e90f000701b701b0ed02000501b7013deb1ed1210caf07001901b7010f86010204000601b701000cbd2b85098614bcd2aaa5ab09a799e4d6e506e9c68e8cb9038d88cc9cf701ee9ee0f7e17ce5b8efbf38dcd484912284b2b5d70bac90e79d0a83a0b0f508fdc7ffcd03abe090a702ff97ffef0280d3a3b152000601ba01d1cce326f1bbd514f3ac9b0af9afc505c788c313000601ba019ba774b1e125c3bd22a4b316c28b0e000701ba01b4d702000601ba01b11ed1210cbd06001a01ba01f101010000010700810eed02000cc12b89098614c39ac1bdc709aa97d7f98906ebde95e9ed038e87f2d38301eeeb91cbb57d8db9fceb38eeebe7a5228fa78ae30bafe2aea10a86bbe5d90980b8c69103ace9a1f3038092ecdb0281a5c7c55e000501b3014cea95df26fdf7b914fa85f70afcf0e905c8ecbf14000501b3018ec8f374b1e125cfc122a4b316c9a70f000701b301b5e302000601b301c51ed1210cc106001a01b301ec01020000000cc72b8f098614cd86e4a1f109aed4c4ecbf06ef82a1b5fb038fc6eca49501efdddac8f37dc9bbd0ed398a8fbc83229fd68ab50bb59cd8e70a8ba4f4ef0984e1aff703aeb6fca50381cb8ffd0282a0fde357000601df018f83992790d18f15848cc10b8292df05cbc2b913000601df018da574b1e125e1c722a4b316d4910e000801df01b501000601df01e31ed1210cc706001a01df01e3010100000d101206210204030103014303020101100000000b0d06291415031d1806060902020e28000a01ba010cc92b91098614d0aaefedff09b093bebdd106f08ea5a4d5039086bfbf9b01f083f2f2dd7dddbc97c339939badcd22a590b4fb0bb785bca90a8cf2cfa1098699d39903aefbc58b038288c6b30282ca8fed01968492854d9ba7d72796ef811587b9af0b83f3b105ccb4b702dd95a3018fa48b74b1e125e7c922a4b316d7df0d94e706edd703b7fb01efaf7db13eed1ed1210cc90bb30a9b0983038101e701a5694d372321150f0b07050301130ee1010101b000370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1459,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xeed0200050601e50100051e01e3020507040204021702204f09140201010110050200000edd1900050601d50100052101d302100d07181e1d0802012b0210010b010110050ed1020300000ecb1c00050601bd0100050601a501000506019d010005060199020100000e970700050601fb0100050601f70100050601f50100050601e90100050601dd020100000ddb0209081b0406120c0c130202012b02030b0d0112050200000dd102012300430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1459,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block89 (.nil))
      36 211 0x10b90200052101b5020f320f080d0802032904030a09020301100510b31600051d01ad0100051d01a9020d012b0501161722111501030c0510a70203000010a10201000010951e00050601ff0100050601e90100050601db0100050601c70100053a01bd021941071302032d01020208090201010210050200000fb702030301010101032a060b019b130711050310050fb52f00051f01ad0100051f01a102140b09043041070c0303010203010e050f9f020300000f9b1a000506018d020100000f87020100000ef302010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1459,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xeef0209050107123017012b1b02010c050eed1300054501e50100051c01e3021c0d0a01300f08310702060107021000050181010edd0200050601d50100052301d302370e030f1a0302010116190102020d03040112050ed1020300000ecb1e00050601bd0100050601a501000506019d010005060199020100000e970700050601fb0100050601f70100050601f50100050601e90100050601dd020100000ddb021f2d290405010d170508030312010e050200000dd102011f00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1459,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block91 (.nil))
      36 252 0x10b90200052301b5020a0403050101181107074115010210060102120510b31800051f01ad0100051f01a902150404031503071f09192f1702010e0510a70203000010a10201000010952000050601ff0100050601e90100050601db0100050601c70100053901bd0207012f022f081111100704010101010110050200000fb70215040b2c15031103020117170205120310050fb52e00051f01ad0100051f01a1020a0601132d2018070f01010a0b040e050f9f1400051f019b020100000f8f020d05020102120718161a2a0501190e050f8d020300000f89020100000ef5020d190230061210081808090403010e050ef302033b00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1453,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2240 0xedb02000cd52b97098614d98b9b888d09b490dde0e306f383deadaf0391b09fa0a101f0e9dfc6c77e92e8f49939abbba99722b3d6e5c10bbbf2a1eb0a91979bd3098eeba6e503b0b2b3f10384f98cf70283b7ebf755000501b6014de582cb27a7bef3159bc6c30b8eb79d05cee4b514000501b6018fe0f173f4bf268bd52292ad16edb30f000701b601bb9f02000601b601a92287210cd506001a01b601da01000508d901d302000cdb2b9d098614e2f2a6baa309b8cb9d8eed06f6a68ce8e10392eeb4afcf01f1dbec9cc97ececafcd739c6d0cff922c3fd96af0bc1a9dce50a95fde5fd09939490cb03b1ffa1ff0386b1b0990284b2e19954000601e10189f08527ba8edd15a5cd8d0b93d99305d1b8fb13000501e10190a4ff73f4bf269ddb2292ad16f89d0f000701e101bcf102000601e101c72287210cdb06001a01e101d201020000090e120106120102010134010f060e00000013030202210d032803010412041a100327000d0aa8010ce52ba7098614f39e8ee39d09c08286dbd306fbdfafcbdf0395abacf3f101f39a81abf77fb2998ae939f3f490c722df92bd910bcab0e9db0a9dfe8cc3099aadc0f503b4d4d9c10388e4c0a70285ffcfa751000501b1014ec7a6bb27d993e315b6adb30b9cbcad05d5f0c514000501b1019196c173f4bf26bbe52292ad178aa30f000701b101bfcf02000501b1013ff92287210ce507001a01b101c501000502de01ad02000cf92bbb098609ceefd9f59f0786d1f591db039aa59dfcb501f696abcad30180f9b5a78d3acebb91e32395bd8ad50bdcbf83c70aadfed9cf09a8e0a1c903b9ffc8c5038dcae0c3028999abc30195b5959b4fc293a728979def15d7edff0bae82e105dedfd968000501ad0192f9c574e7eb26f7f92292ad17aeaf0f000701ad01c58b02000601ad01dd2287200cf906001a01ad01ac0100050a99010cff2bc1098609d3aa99a3a90789f4a3cd8d039be3b38be301f788b8a0d50181b597afcb3ae9d0b8c523a5e3bbc30be1f6bec10ab2e5a3f909ad898baf03bbccb6d3038f8383e5028a94a0e578fdc98b50000501b00182f2b303000901b00197a7f903000601b001bdd3759dfd2789ff2292ad17b9990e000701b001c6dd02000501b00140fb2287200cff07001a01b001a5010100000ea102000d832bc5098609d6a6c3c285078c8b97f4d9039ce296c0d701f7d4c0da810181dd83b59f3afbded2b123b0d2b1b70be5c690bd0ab5ff809509aff9d1f303bcd58087038ffdf0d1028ae699d179a2e8df59000501b4018ecce703000901b40198f49503000501b40193eb8775c2892796832292ad17c0b50f000701b401c7e902000601b4018f2287200d8306001a01b401a00102030006068e010e9f02000d852bc7098609d7e4d8d1b3078d96d288bf039da1c89b9101f7fac4f6d70181f0f9b8893b84e5dfa723b689ecb10be7adf9bb0ab7cbeea309b1b1f59503bd99a4e10390bba787028b8f968779b5b8c954000501aa0194ba8103000901aa0199daa303000501aa019481e175d48f279c852292ad17c4830f000701aa01c8af02000501aa0141992287200d8507001a01aa019e010200000e8302000d9d2bdf0986079aa08bf68703a39a9cd8c901fbc2f7cedf0183e081da813bf1bafaaf23f7a3afe90bfd8be5a30acae697cb09c2d59cad03c3ccdd9903969cb48f028efaeb8f7b94f6c153000501d701dad8b903000901d701a3a3cb03000601d701929977acd727e49d2292ad17efab0e000701d701cef702000601d7019122871f0d9d06001901d7010e820102000001030f093f040413031a040308010406100000001e051201182f1207160203010206070202022c000c01d901a12be30986079cb7809dd303a499808dbd01fc8f80888b018487eddfd53c83c9949b248292a5dd0c80dbb79f0acdfff3e709c5c5e2f103c4d5a6cd039797a0fb028fcce3fb7bba969549000501d901e6b2ed03000901d901a4efe703000601d901bfcd77d0e327f0a12292ad17f6c70e000801d9018301000601d901a522871f0da106001a01d901fd01010000050a040a0d4705010115031d0a0301030102120000007003052b05181201020201180b0705140501122e000a06aa010da32be50986079dc2bab1b903a4d8b1e7f701fcb584a4e101849be3e2bf3c8cd0a1912487c9e0d70c82c3a09d0acfcce1f509c6fe869303c599cba70397d4d7b1028ff5e0b17bcce5ff45dd89f326eca08752000901ae01a5d5f503000501ae0196d6a777e2e927f6a32292ad17fa950f000701ae01d0c902000601ae01af22871f0da306001a01ae01fb01010000010700810df102000dad2bef098607a2fbdd94b703a795aaac9901fdf399b48f0184ffb1f0d13cb9f3e1df24a2df87b90c8bcaad930ad7cd88bb09ce97b6bd03c7ef82e9039a87e7bf01f684d7d97ca9f59145dd89f32789c28913828eab09fb81b505a9d4bb02dbddbd0197c7e978bd872894ad2292ad188c9b7f0007019e01d3a7020005019e0142e122871f0dad07001a019e01f001020000000db92bfb098603aa91d4caf501ffd7b2e0930185f6f681cd3cf09eafa324c3abe9950c96b9a3870ae19a9d8f320007019e0188df85030007019e01df96b9030009019e018590e9030009019e01c9f08f0198d0850189a5835c91d128b8b918a1ef140007019e01d6cb020006019e019d22871d0db906001a019e01e3010006019e01bb2bfd098603aad186a5af01fffdb6fce901868aec84b73cf9a5bc9924c8e3a48f0c98a18c850ae2e78b9d2b0006019201cbcd83df040006019201c4fcb8bb04000901920188edcb030009019201cab49d0198e6df0189b9b95c91d128bebb18a5bd140007019201d791020006019201a722871d0dbb06001a019201e10100050192010dc52c8709860186eeba92c93da6c8fce724e3f8caf10ca1a898fb0aeae7b1e30895f494bd03cea2bba102dcd1b1bf01b29ad6c35f8ac7d731e78789199bbdb50dcad3b106abafb903cd88e30199d8a1018a9fc75c91d128dcc518b7c30d94e706ea8903d9ef01eeb17cef43d922871b0dc50bad0a9b0983038101e701a5694d372321150f0b07050301130dd70101018f00310101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1453,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block93 (.nil))
      34 2848 0x108902000be72aa909862093c4df9ed913a5a99fc5cf08e2b5d4948106b78ddfecc502f691f1b1ab01e0bdf79dcd75cb8dd8d335b9b4e2bd2088ecbb8b0ad8a493d909b993f3d108bfd49397039386d19b02eac6dbdd01f1eab0dd5b000501bc0148c1abf924d287b113e3a3a10aadf3ff059e818714000501bc0186809b6ac2b523c0e72292ad15a6f109d7bf06929f039d9518000601bc01831ed1220be706001901bc01108802000501bc01f302000bf32ab5098620b49caff0cd13b8f7b6a9fb08ebaad2f09506bdd2bce3a902f98e9bd08701e2a290c9d176c2d1e9cf35efdfb08120a9b99ce70ae39389cd09c2e188a508c8a5e6e30396a0adb702edb7a2a101f3e09ba15a000601bc018b86ed24f7a78513f7b0b50ab8b7eb05a3aa9313000601bc0188b76baed923e4f32292ad15bcc509e1ab06929f03a0b917000601bc01bf1ed1220bf306001a01bc01f201000501bc01e502000bfb2abd098620ca81bafcc513c680f097c308f1a3a7adcd06c280a5b2c102fb8be2b9ef01e3baa1bca97792a9f4f73693fbe3d920bf9788cf0aeab2adc509c994c0dd08ce86f3eb0398b1c09f02efacfbf901f5848cf95a000501bc0149bc98e5259091bd1484e3ed0abfbab305a6f09b14000501bc0187e39f6bf6f123fcfb2292ad15cafd09e7f306929f03a2d118000501bc013be71ed1220bfb07001a01bc01e401000501bc01d102000c872ac9098620ead98bceb913d9cf86fbef08fa98a689e106c8c582a9a502fe888cd8cb01e59ebae8ad7889ee85f336caa6b19d20dfe3eaab0af5a1a3b909d2e1d5b108d6d8c7b7039bcb9cbb02f29dc2bd01f6f9f7bd5a000601bc0185f3d925b5b1911498f1810ac9fe9f05ac99a713000507ba0188ebbb6ce39524a1872292ad15e0d109f1df06929f03a5f518000601bc01a31ed1220c8706001a01bc01d001000508f001c702000c8d2acf098620fb84f3f7b313e3b692ae8508fed2e5b7eb06cbe7b0e4d702ffc6a1e7f901e690c7beaf78c5d08eb136e5bbd7ff20f08a9b990afad8deb309d7c89fdb08db81b19d039d988ac902f3d5e5df01f7f4ecdf5a000601b901aae19325c880fb14a2f7cb0acfa09505aeeded02f2da9d0189afc973f4bf24b38d2292ad15ebbb27000701b901a7c701d6b770a93cc11ed1220c8d0e001a01b901c60100060d8c01912ad309862185f7b9bdaf13e9faefa4e90981cf8fd6c706cdfea58ca30380c5859ced01e6dccff7db78edbc948536f7c9f1eb20faf9918d0afea8b0af09dae1fbf708ddf1f7e1039ea0d3fd02f4d0d2cb01f8c6e5cb56000601df01c3aa8f25d4b69714a9d1a70ad2e1b905b0d0f102f3d4e10189dcfd73f4bf24bf912292ad15f2d727000701df01a8d302000601df01d51ed1220c9106001a01df01bf01010000104c160101160b0c02010b010104040410000000180f09150309091408052d0216010e28000a0fc7010c972ad9098613f3e1fad6ff098689cf84d106d1a0d3c7d50382839aac9b01e7cedccddd79a99e9cc33792df98cd218b9fc1fb0b83dfeba909dfc8c6a108e29ae1c7039fedc28b02f688f5ed01f9c1daed51000501b3014ae897c925e7868114b3d7f10ad883af05b3a5b702f58cc7018aa18b73f4bf24d1972292ad15fdc128000701b301aaa502000501b3013cf31ed1210c9707001a01b301b501000601b3019f2ae109861480ebb4c4c7098c82a3c28906d5cebc96ed038480e1968301e8e6edc0b579f8f6a7eb37b6fbcca521a0fdade30b8aff8fa109e5fbfed908e7fbeecf03a1fed4f302f7fecfc501fae5ccc550000601b30199a9c125fff0b914c18ba90adf85f705b6ebbf02f781cf018afbf373f4bf24e99f2292ad168bf927000701b301acbd02000601b3019b1ed1210c9f06001a01b301a901000609f401a32ae509861487b091bbab098efecde0e506d7e5b0beb90384ffc4caf701e9b2f5f9e17aa0e2adbf37c989e69121abeca3d70b8ecee19d09e995daf508eaecb59303a3879ea702f8f9bcb101fbb7c5b150000601b601b1f2bd268ca5d514c7e5850ae2c79b05b8cec313000501b6018ba9a773f4bf24f5a32292ad1693950f000701b601adc902000601b601af1ed1210ca306001a01b601a3010100000f9702000cab2aed09861494b9cba8f30994f7a29e9d06dc93998dd10386fd8bb4df01eacb86ecb97af0bab8e737eda699e921c1ca8fbf0b95ee859509efc993ad08f0cdc29b03a598b18f02faef968901fcdbb7895a000601b601e384b526a5908d14d598bd0ae9c9e305bc94cb13000601b601848f73f4bf258dab2292ad16a1cd0e000701b601afe102000601b601d71ed1210cab06001a01b60196010200000f9102000caf2af10986149afea89fd70997f3ccbcf906deaa8db59d0387fbeee9d301eb978fa5e57b98a6bebb37ffb4b3d521ccb985b30b99bdd79109f2e2efc908f3be88df03a6a0fac302fbea82f501fdadaff55a000501b6014bfbcdb126b1c5a914dbf2990aed8b8705bdf7cf14000501b6018cb1c373f4bf2599af2292ad16a8e90f000701b601b0ed02000501b6013deb1ed1210caf07001901b6010f9002000501b601fd02000cbd2aff098614b1eeedbfb509a2a6e0a8bb06e5faa4bfe7038bb7cae2e901eda1aceebf7ca3e0d2a138bee68e8f21f2bda2890ba694b68309fdfcf2ab08fdc7ffcd03a9fefbb902ff97ffef01ffcc96ef54000601b601d1cce326dcffcb14f3ac9b0af9afc505c4929d13000601b601d0b973f4bf25c3bd2292ad16c28b0e000701b601b4d702000601b601b11ed1210cbd06001a01b601fc01000501b601f702000cc12b83098614b8b3cab69909a5a38ac79706e89198e7b3038cb6ae97dd01ededb5a7eb7ccbccd7f538d0f4a7fb21fdac97fd0ba9e487ff0a8196cec70980b8c69103ab87c4ed038092ecdb02809e8fdb54000501b6014cea95df26e9b4e714fa85f70afcf0e905c5f5a114000501b6018dfded73f4bf25cfc12292ad16c9a70f000701b601b5e302000601b601c51ed1210cc106001a01b601f6010200000eef02000cc72b89098614c29ad5e8af09a9ddc9f5a106ebb3c7a2e5038df4c3a78b01eedfc1fded7d87aee0b338ec89cedd228dd2c8eb0baf9bc2f90a85fd98f10984e1aff703acd4b2fb0381cb8ffd02819984fd5a000601b3018f839926fc84d115848cc10b8292df05c8c9e713000601b301c1fb73f4bf25e1c72292ad16d4910e000801b301b501000601b301e31ed1210cc706001a01b301ee01020000000cc92b8b098614c5bd84a3e109ab9bdf84cf06ecbf81b6cb038eb3f581c501ef85c69ac37d9ba4e39d38f590dbd322938a83e50bb183abf70a87ca86ff098699d39903ad98d7d5038288c6b30281c281b357000601b3019ba7d727829f9f1587b9af0b83f3b105c9bba913000501b3018ed8d573f4bf25e7c92292ad16d7df0f000701b301b7fb02000501b3013eed1ed1210cc907001a01b301eb01000601b301cd2b8f098614cc81e19ac509ae9889a3ab06eed5f5de97038fb2d8b6b901efd1ced3ef7dc390e8f139879ef5bf229df8f9d90bb4d2fdf30a8ae3e39b09898a99dd03aea1a189038383b39f028293fa9f50000601b301b3f0d3278ed4bb158e938b0b87b4d505cb9ead13000601b301868973f4bf25f3cd2292ad16defb0e000701b301b98702000601b301812287210ccd06001a01b301e501000501b3010cd32b95098614d5e8ecccdb09b2d2c8d1b506f1f8a499c90390f0edc5e701f0c3dba9f17dfef2f1af39a2b49ca122ae9faac70bba8ab8ed0a8fcaadc5098db383c303afee8f970384bbd6c102838eefc10195b5959b4dd8de8d27a1a4a5159899d50b8cd6cb05cdf2f302dbddbd018fca9773f4bf2685d32292ad16e9e50d94e706ea8903bad901eeb17cef3f9f2287210cd30bad0a9b0983038101e701a5694d372321150f0b07050301130edd010101b000410101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1453,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0xef90200050601ef0100050601ed0100050601e70100050601df0100050601dd0100050601d50100052401c7020611020107112420020101181601010902020402020416050200000eaf1f00050601a70100050601a101000506019f020100000e830700054f01ff02151f0b3107010101012a05020d0c0e1100051a01fd02210101141d29041b0f0203040d050102010312050200000df30204372414020201092006140203010e050df1020300000de53400050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1453,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block95 (.nil))
      36 176 0x10c50200052301c1026f0206270801070f02010b08020231160201120510bf1800052301b90100052301b5020205320b061c0201181501010106060b0101120510b30203000010ad1e00050601a102010000108b0700050601f50100050601e70100050601d30100050601c90100050601c10100051c01b70215350e1703030402161b0d0407010e050200000fab1700050601a5010005060199020100000f93020100000efd02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1453,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xef90200050601f10100050601ed0100050601e70100050601df0100050601dd0100050601d50100052201c701000601010201180f080118481f100106290a100f00053a010eaf0200050601a70100050601a301000506019f020100000e850700055101ff02110417081823090201010b0d0e0a09010a030101141700051801fd02130c18180b050102020211011f09030d10050200000df3020c0702021b4507141002051a0c050df1020300000de53000050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1453,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block97 (.nil))
      36 172 0x10c50200051f01c10205023018461a2a064712191707010e0510bf1400052101b90100052101b502070f020e0a162f2c0502020b06020103100510b30203000010ad1c00050601a102010000108b0700050601f50100050601e70100050601d30100050601c90100050601c10100051e01b9023b290f0502010108260101020701060910050200000fab1900050601a5010005060199020100000f93020100000eff02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block86 (.cons rankEight1155Head1307component_01Block85 (.cons rankEight1155Head1307component_01Block83 (.cons rankEight1155Head1307component_01Block81 (.cons rankEight1155Head1307component_01Block88 (.cons rankEight1155Head1307component_01Block90 (.cons rankEight1155Head1307component_01Block92 (.nil))))))))
      20 2077 0xb0a01cd0201030007039601cb02000bbf2a8709861fb7918586df12edf0cfeab908c99bf5def706a4d09ace9302edded1f4fd01dbb8e4accb72f9968b95349fe790db1facd7bd9d0ab9c7e9df099e80f2a708a2eed1ef038a80a68d02e0fa9ba501ecb3b0bb0197a28bd94ee6bae923e8e0c715beed910ba0f68f06b5b6830388fda70182ff8d75aca567d9bd22c8bf22a4b314ded909b6d706929f03929d0193000601bf01bb1ed1230bbf06001a01bf01ca010005039601b702000bc92a9109861fd2bde5d6a912fea589e6ff08d0d6d5f4d106aa8cadf7d502f09cf1fc9b01dcf7ddfddd73dd98ecc334cda2c8cd1fc7fb91fb0ac2d3dba909a685b6a14600060af0018cd7928b0400060af001ee818aed0400060af001ab83cf2487f68115d1c6e70baadbf90f00050af0018bd3a10183f18b07000a0af001a4b30200180af0011a01d701b6010200000a1601041602150210040401182f0114000a039201b302000bcb2a9309861fd7f9f8ffeb1381c995b38d08d295cfc5e306ab98b1e6af02f0dcc597a101dd9df6a7c773f199b39934d6aeba971fcdb5bcc10ac4bcbeeb09a7d390d34600060ad5018d9bdaf10400060ad501eeaa9cf70400050ad5014fb8defd248e93f315d5a5c50bacd6db1000050ad5018c97d3018487f107000a0ad501a4b30200180ad5011a01bb01b2010005038e01ab0100050ad5019709861fe2f29fd2ef138891accba908d593c2e88706adb0b9c3e302f1dbebcdad01ddeaa6fb9b74999ac0c534e8c69dab1fd8aa91cd0ac88e85ef09aaeec5b74000060ad5018ea4ecbd0400060ad501eefcc18b6ccfef8547adf691249acfd713bb88f90a98eca705968bb11c000601d301b5bd0200070ad901a4b30200150ad901220bcf03001a01d301aa01020000390114040b060401010d210c06040501101600080adb01a70100050adb019909861fe8aeb2fcb1138bb5b897b708d6d2bcb99906aebcbdb2bd02f29bbee8b301de90bfa58574ad9b879b34f1d28ef51fdde4bc930ac9f6e9b109acbc9fe94000060adb018ee9b5a30400060adb01efa5d3956ce2c8db47ba9acf24a0edc913beb5e70a9accf90596fdaf1c000601bb01cca30200070adf01a4b30200150adf01220bd103001a01bb01a601020000109f02000bd50b000604cc01a6d9cfb51391fdcfafd308d9d0afdbbd06b0d4c58ff102f39ae59ebf01dedceff8d974d59c94c73583e9f2891fe8d9919f0acdc8b0b509afd7d4cd08b2d9d5e5038ff2c6ef02e69df1f701eff7f7a96d87fc8747d2e3cb24ada9ad13c58fc30a9e8e9d0598e1ab67000501b80184f9ef699fff238ad522a4b31586b309c8dd06929f03989f18000601b801a91ed1220bd506001a01b8019e01000502f4010bdb020005068f0183db93cbfb139be9f293fd08de8d9ccef306b3f8d0dbff02f4d9deefd101dfcfb8f69775919de8c9359f8dc6e71ff98890f10ad382dafb09b4c0e3e308b782bfcb0391c0a1a102e7d6959901f0f3adc76dc0898947f7d18524c0838313cf968d0aa3b093059bb7a568000501bc0185bea169d691239cdb22a4b315919d09cdd306929f0399f1180006069301c71ed1220bdb0bb308001803980193010100000ffd02000be72aaf098620a4c487c58713afc2b7dcd108e786f6b5df06bac0e7f49b02f7d7d291f501e1b4caf1937689a190cd35d5d4f0a32099e690950addf7b08709be93828f08bfd493970394dbd68502eac6dbdd01f2ea9a83019684928548c1abf924e5b6af13e3a3a10aadf3ff05a0e39902dd95a30186c7856ac2b523c0e722a4b315a6f109d7bf06929f039d950196000501dc013b831ed1220be70bb309001701dc010ffc02000b06b0011a06a7010bc92a9d09861ff3e685df8d1392a3d09fbb08d9e1d382d506b0e19adfe902f3a0c6abc701dee0aa9a9174d783e98f3584d398c11fe998a8a70acdddb88d09afeaa2e508aa888299038ff8e0f702e3adabb301effbd3e10198a5dbdf4ffec6cb24adf1c515e8aac30bb6d39d06bb80e5038ef3e50184fbf77692b368b3db22e6c922c8bf14f0df09bef106929f0394fb0190000601bc01ed1ed1230bc906001a01bc019d01010000000bcb2a9f09861ff9a7fa95d71395cb968d8108dba295d7af06b1eeb284ab02f3e0dcc7e501df86eadea374eb99b7bd358de8d3b31feed8b2850acfc890d709b1b9d5df08abc0a5bb0390bdf1f502e3eae1e901f0a591930198c085ad508cb0b124b495ff15ec8d990bb8d08706bc8fdf038fb8df018592f576a6e968c5e122eccb22c8bf14f4ad09c0c306929f0395c10196000501bf0139f71ed1230bcb07001a01bf019901010000109302000bcf2aa309862084abe382eb139c9aa1e88d08dea39b80e306b488e0cdaf02f4e18980a101dfd3ebe6c77593c4d49935a093c9971ff9d8c5c10ad39dc1eb09b4d8bbd308aeb0ebff0391c893f102e4e5ced501f0f88bf70198f4d8c950a883fd24c0def315f3d2c50bbcc9db06beadd30390c2d30185c0f176cfd568e9ed22f8cf22c8bf14fbc909c3e706929f0396cd0199000601d9018b1ed1230bcf06001a01d901920102000001011602182007040301010b0d16110404021218000701c401108f02000bd12aa509862089edd7b9b5139fc1e7d5d308dfe3ddd5bd06b595f7f1f102f5a19f9cbf01dffaacaad975a7daa2c735a9a984891fff98cf9f0ad5889ab509b6a7eecd08afe98fa103928da4ef02e5a3858b01f1a1c9a901998f829750b5ede324c783ad15f7b59b0bbec6c506bfbccd039187cd0185d7ef76e48b68fbf322fed122c8bf14ff9709c5b906929f03979301d6b770a93a951ed1230bd10bbf0a9b0983038101e701a5694d372321150f0b0705030113108e010201bd00190101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1451,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2779 0xcc72b87098614becbfbd59909a88ba0f89706ea99a99cb3038daeb5d2dd01eeb5b9e4eb7cf1aabaf538e287d4fb2287d1b2fd0bad9b90ff0a849acfc70984e1aff703ac88efed0381cb8ffd0280ebdcdb52000601b6018f839926f595e715848cc10b8292df05c7cca113000601b601a8ed73e08925e1c7228cab16d4910e000801b601b501000601b601e32281210cc706001a01b601f10100050a8401ef02000cc92b89098614c1ede0b5d709a9c994c6f906eba4cae79d038deddc97d301eedbb7a7e57d859cfcbb38eb8d95d5228d87f3b30baf82d1910a85e799c9098699d39903accd88c3038288c6b3028194d1f554000601b3019ba7d726fbafa91587b9af0b83f3b105c8bdcf13000601b301bfc373e08925e7c9228cab16d7df0e000701b301b7fb02000501b3013eed2281210cc907001a01b301ee01000605ed01cd2b8d098614c8b1a9f6d309acc4fbe4bd06edbb8dfcf1038eeca9a1bf01efa7b2add97dad81ffc738fd9897892297f4f49f0bb2d1d1b50a8980adcd09898a99dd03add5b9ef038383b39f0281e6bca950000601ca01b3f0d32787e2ad158e938b0b87b4d505caa0ab13000501ca018eecef73e08925f3cd228cab16defb0f000701ca01b98702000601ca01812281210ccd06001a01ca01e9010100000c03361d06042409010518010c120007149b010ee102000cd32b93098614d296d8988d09b0fed6d0e306f0dcf2ddaf0390aa9cf0a101f099aaf6c77de8d9c4993998a8d99722a898b5c10bb88891eb0a8de68bd3098db383c303afa283f10384bbd6c10282e19bf755000601b601d8de8d279aaef3159899d50b8cd6cb05ccf4b513000601b601b0f173e0892685d3228cab16e9e50e000701b601bad902000601b6019f2281210cd306001a01b601e0010200000edf02000cd52b95098614d5b8bcf8cb09b2bcca9fc506f1e894a8990390e9c3b59701f0bfa8b9c17dfccc85df39a1ae99f122adcef5f70bb9efd1fd0a8fb2d5d5098eeba6e503afe69cc70384f98cf702838a91915a000501ba014de582cb27a0c8b5159bc6c30b8eb79d05cde5e314000501ba018fc7c773e089268bd5228cab16edb30f000701ba01bb9f02000601ba01a92281210cd506001a01ba01de01000811a4010ed702000cdb2b9b098614df9deb9a8509b6f6a58beb06f589f988d70392a7b783f901f1b1a182af7eb8a3cab139bcbedbff22bdf2b7990bbfa692b30a9498b3db09939490cb03b1b2e6c90386b1b099028484f0df55000601b30189f08527b394fb15a5cd8d0b93d99305d0b9ed13000601b3018bc973e089269ddb228cab16f89d0e000701b301bcf102000601b301c72281210cdb06001a01b301d60100050491010ce52ba5098614efc6e2fcbb09beabe795d506fac2a0fee90394e3f7dcc701f2ef94d1917f9be0928f39e9da9fc122d982f9a70bc8abd38d0a9c97a5e5099aadc0f503b487e1f70388e4c0a70285d1bae151000501ae014ec7a6bb27d294c515b6adb30b9cbcad05d4f0d314000501ae0190fcf773e08926bbe5228cab178aa30f000701ae01bfcf02000501ae013ff92281210ce507001a01ae01c9010005048b010cf92bb9098609cd96eba9a90785b2f0eb8d0399dcf98de301f5eafbeed50180e2d9a1cb3ac491a6c5238fa3fdc30bdab6d4c10aac9589f909a8e0a1c903b9b1d8d3038dcae0c30288eacee501959aebcd4fc293a7289093d915d7edff0bae82e105ddde9f65000501b00192dfd374e7eb26f7f9228cab17aeaf0f000701b001c58b02000601b001dd2281200cf906001a01b001af01000505b101a902000cff2bbf098609d1d0c695cf0788d4d5cbcb039b9aecdcc501f6dcf4b7c301819eb0e69d3adfa1e8d3239fc7bee50bdfed94f70ab0fae7ff09ad898baf03bafea2d5038f8383e50289e5aeb378e8a0dd45d0e5b525fc98f55b000901ad0197a7f903000601ad01a3d5759dfd2789ff228cab17b9990e000701ad01c6dd02000501ad0140fb2281200cff07001a01ad01a801000606d501832bc3098609d4ccadb393078aeb98e19f039c99b9e6b101f7a8efbdb70181c695e9a93af1acea8723aab4bfd10be3bc959b0ab493fc8309aff9d1f303bc86d481038ffdf0d1028ab798e7798db9e94f000501ad0187f1a103000901ad0198f49503000601ad01d18175c289279683228cab17c0b50e000701ad01c7e902000601ad018f2281200d8306001a01ad01a301000601ad01852bc5098609d68aa181f5078bf6baac89039cd8e0aba701f7ceed80b10181da88aaef3afab2aae123afeb80870be5a3d5ad0ab5e0c68509b1b1f59503bccaecd70390bba787028ae08e8179a086af4f000501a7018dddb703000901a70199daa303000501a70193e7d775d48f279c85228cab17c4830f000701a701c8af02000501a70141992281200d8507001a01a701a101010000000d9d2bdd09860798fdcdae8103a2d0aee6af01fb96cfa3e90183c8e6bdb73be6f4b39923f0f9858f0bfafdd7850ac8f7be9d09c2d59cad03c2fd94df03969cb48f028ecb8cb97aff9cf750000501aa01d3efbf03000901aa01a3a3cb03000501aa0195f7df77acd727e49d228cab17efab0f000701aa01cef702000601aa019122811f0d9d06001a01aa0185010100000e8102000da12be10986079b9490c3d503a3cefbf09b01fbe2caa9dd0183f0cbc0c33bf8ffb4cd23fbe685fb0bfeccd7a90acc90d2a109c5c5e2f103c485c68b039797a0fb028f9cf6ed7ba4b68353000501aa01dfc7eb03000901aa01a4efe703000601aa01a58b77d0e327f0a1228cab17f6c70e000801aa018301000601aa01a522811f0da106001901aa010e8002000503f201ff02000da32be30986079c9fb28ebf03a48ea2b59101fc88c7ecd7018484be82893c8284f5a724819cc6b10c80b497bb0acddd9ca309c6fe869303c4c9dee10397d4d7b1028fc5ec877bb782c945d0e5b526e5b48155000901a701a5d5f503000501a70196bbe177e2e927f6a3228cab17fa950f000701a701d0c902000601a701af22811f0da306001a01a701fe01020000000dad2bed098607a1d7da84d103a6cae38ddf01fdc6bbbbb90184e7fac9e73cafa0b8e9249cad88bf0c89b9d8950ad5dc8ead09ce97b6bd03c79eda8f039a87e7bf01f684d7d97c9481a745d0e5b52782d0ef12fee1bd09f9a0e305a9d4bb02dba09b0197ad8f78bd872894ad228cab188c9b78000701a101d3a702000501a10142e122811f0dad07001a01a101f3010100000de702000db92bf9098603a9c6caaba301ffaaaccd950185dfa9d38b3ce5c1bd8524bcf48b830c94a6d9810adfa7cab935000701a101b7ee9303000701a101bcc1bf03000901a10180dc8f03000a01a1019fb90198b5930189a5835c91d128b8b918a1ef13000701a101d6cb02000601a1019d22811d0db906001a01a101e601000501a101e502000dbb2bfb098603aa85f0f09901ffd0aa908f0185f39c94d13ceec6fddf24c2aacbb90c968e99930ae0f494bb2f0006019b01cafc86e9040006019b01c4d9dead040009019b0184b89d030009019b01c9e3bb0198cbe90189b9b95c91d128bebb18a5bd140007019b01d791020006019b01a722811d0dbb06001a019b01e4010200000ddb02000dc52c85098602818e9ddef10186d6d8dcaf3d9be2c1a124ddbb8dc70c9f93d9ed0ae8f386c50894bbf19b03cdd1829702dc93fb8901b29ad6c35ef9e7b131dea3ef199784e30dc8a18706aaa0bf03ccb7c50199bd97018a9fc75c91d128dcc518b7c30d94e706e8ef03d9ef01ee877cd943d922811c0dc50bab0a9b0983038101e701a5694d372321150f0b07050301130dda010200000107008101a4003d0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block100 (.nil))
      27 1986 0xfe902000bfb2abb098620c4a2e184d313c2c88782e508efdaf7c78b06c0edad80f702fac8fd97d901e39297f4cf76fdab8091368ab6ba9f20b9baa2f90ae8be8bd309c7bcd2fb08ce86f3eb0397e9c6a902efacfbf901f4d8f6ff5b000501e70149bc98e52589cc9b1484e3ed0abfbab305a5f8cd14000508a20187cba96bf6f123fcfb228cab15cafd09e7f306929f03a2d118000501e7013be71ed1220bfb07001a01e701e801020000110c0401010118181810081215090d08031600050df701030f09091f050216031a080207060e000c03ce01872ac7098620e4f4d0c9bf13d692e3c5d908f8cead9fd706c7b0f6c1f302fdc4e4b59d01e4f68986ab77f4da89b536c0d7bebb20da81a5bd0af3ab8cbf09d1888f8708d6d8c7b7039b82daad02f29dc2bd01f6ceb69b56000601e50185f3d925aee5a71498f1810ac9fe9f05aba0e102f1a2b70188d3ad73e08924a187228cab15e0d127000701e501a5f501d6b770a93ca31ed1220c870e001a01e501d301010000070101151c2d020118160f0602040e0000000b0f0c0f2306010101330d06010101011028000b01e9018d2acd098620f59dc8abf513dff891e79308fd88888bfd06cad2dba2b102ff82d883ff01e5e881cf9978b0b1ce8736dbe880c920eaa4e6df0af8e1ccf509d5eded8d08db81b19d039ccfa4af02f3d5e5df01f7c995e956000601e901aae19325c1b1ed14a2f7cb0acfa09505adf4eb02f2da9d018997af73e08924b38d228cab15ebbb27000701e901a7c702000601e901c11ed1220c8d06001a01e901c901010000170b011905132a01030119180207060202020202140000001c05020109541b13040d020801020e2c000b0aa701912ad1098621808e98989913e6bbdba88f098083efa9c106cce99eb885038081a58deb01e6b3fcd58d78d896d19336edf381fd20f591e7cb0afcb0cd9909d987819108ddf1f7e1039dd7d5db02f4d0d2cb01f89b809d56000601b701c3aa8f25cde4f114a9d1a70ad2e1b905afd7c702f3d4e10189c4db73e08924bf91228cab15f2d727000701b701a8d302000601b701d51ed1220c9106001a01b701c30101000001070081000c972ad7098613f0a189c9c90984bdca95e706d08b8398c30381bf98dccd01e7a5f59dfb7993ee95e5378983c48b2185b5a8ed0b81e78dcf09ddecdf9708e29ae1c7039fa49fdd02f688f5ed01f995dfeb5b000501b6014ae897c925e0b1b714b3d7f10ad883af05b2abd102f58cc7018a88dd73e08924d197228cab15fdc128000701b601aaa502000501b6013cf31ed1210c9707001a01b601b9010100000fad02000c9f2adf098613fda89ccbc1098ab598d0ef06d4b889c3eb0383bcb2f0a501e8bdeba9e379e3b89bfd37ad99c6f3219b8faac50b89858e9709e49f879f08e7fbeecf03a1b582b502f7fecfc501fab9b4d35a000601b60199a9c125f997bf14c18ba90adf85f705b5f18913000501b6018ae3b573e08924e99f228cab168bf90f000701b601acbd02000601b6019b1ed1210c9f06001a01b601ac01000501b601a702000ca32ae309861483ebe68cbd098db0ffeeb306d6ceccd9bf0384bafffa9101e989e6afd77a8b9d9f8937bfa4c8a721a5fcabb10b8cd48ebb09e7b89ba308eaecb59303a2bdb3e102f8f9bcb101fb8b9f8754000601b601b1f2bd2685cac314c7e5850ae2c79b05b7d3e513000601b60190e173e08924f5a3228cab1693950e000701b601adc902000601b601af1ed1210ca306001a01b601a601000501b6019b02000cab2aeb09861490f2f98eb50993a8cea9bb06dafbd384e70386b89a8de901eaa1dcbbbf7adae7a5a137e3bacb8f21bbd6ad890b93f28f8309edeac3ab08f0cdc29b03a4ce96b902faef968901fcaef3ef54000601b601e384b5269eb0cb14d598bd0ae9c9e305bb999d13000501b6018bebb973e089258dab228cab16a1cd0f000701b601afe102000601b601d71ed1210cab06001a01b6019a010200000f9502000caf2aef09861497b6c2cfb10996a4b5c6ff06dd92969abb0387b6e797d501eaedd7c1b37b82cca8ad37f5c5ccc321c6c3adf50b97c18fa709f183d7af08f3be88df03a5d6c7e502fbea82f501fd80dea35a000501b3014bfbcdb126aae3cf14dbf2990aed8b8705bcfbf914000501b3018c98e573e0892599af228cab16a8e90f000701b301b0ed02000501b3013deb1ed1210caf07001901b3010f9401020000000cbd2afd098614aea383f2e309a0d5deeead06e4e181a6a1038af1f4fa8f01ecf7c696897c8dedf39738b4ec91b921ecc0f0ef0ba495d0a509fc9bddbd08fdc7ffcd03a9b3f4bf02ff97ffef01ff9f92d958000601df01d1cce326d6969d14f3ac9b0af9afc505c395bb13000601df01b7bf73e08925c3bd228cab16c28b0e000701df01b4d702000601df01b11ed1210cbd06001a01df01ff0101000010020c05131e30110718090301020404010112000000311f661601191703060907010c28000a01ba010cc12b81098614b4e6cdb3df09a3d1c68bf106e6f7c4bbf5038bf0c283fb01edc3c19bfd7cb5d2f6a338c6f792ed21f7adf1db0ba7e4d0c909ffb4f1c10980b8c69103aabca5eb038092ecdb01fff0fd8d01959aebcd4cea95df26e2c9a114fa85f70afcf0e905c4f89702dba09b018de4eb73e08925cfc1228cab16c9a70d94e706e8ef03b5e301ee877cd93ec51ed1210cc10bab0a9b0983038101e701a5694d372321150f0b07050301130ef9010101b0002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1451,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 163 0xefb0204020128070118090602020101010101170111140b0116050200000ef32000050601f10100050601eb0100051f01e3020836012d1b0612040708010103010e050ee1020300000edf1a00050601d70100050601cb0100050601b10100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e7020100000ddb02010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1451,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block102 (.nil))
      36 199 0x10c90200050601c50100050601bd0100050601b90100050601b10201000010a50211082e19260d050a020106010c05020000108f1b00052101f9026e0304022e311a0b0605020f0205010210050ff7020300000feb1c00054a01d5020207180c03091871011e1808040101030404121500051801cb0213021d160208100f0207300d02020602101300051201c50224144201250c0507030a0a050200000fbb1300050601af0100050601a901000506019d010005060197020100000f8102010900450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1451,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 185 0xef30200050601f10100050601eb0100052101e3021a0302190b0d1817270901030a04050310050ee11600052101e10100052101d902130104141303022e0131060a0104030110050ed7020300000ecb1c00050601b10100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e70100050601dd020100000dd50214090101010d0b18290501010f1d0411070112050dd302032000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1451,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block104 (.nil))
      36 207 0x10c50200050601bd0100050601b90100050601b10201000010a502181c1704581907300602010c0301160005019b01108f0200051b01f9021d0f04062e05080705030a050ff7020300000feb1600054601d702015702060110080a1007020e0e00062c01cd0248070e0102141b030502040202040301101300051401c502092a257001070e06042108080c050200000fbb1500050601af0100050601a901000506019d010005060197020100000f81020100000efd0207112d63110204012f03020508080e05021f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block101 (.cons rankEight1155Head1307component_01Block103 (.nil)))
      24 2030 0x1185020c020703183e070d2402020f05010101100502000010f70201000010dd02012200050101080fc60120160319080f1916040c06020101011000000019060c1f021601012d0f0b021f000c0c9201ad29ed09861ef08ecc859512c3a2adcff308b5ecdac79d0696b68f9ad102e7a49e97df01d7c8f8c1b970f5b983e733a9dfdee91ee5ecd2bf0aa1f9c6950989928cad0895f494bd038386848f02dcd1b1bf01e89d9c890195b5959b4db4b4832397e98d158ea5bb0b87bea506abafb9038285ad0180d78f73f4bf66b7872292ad228cab14be9b09a7f506929f038da7018f000601bc01e11ed1230bad06001901bc01118302000602fc01b329f309861f80b7c3e7cb12cd87dbf1ad08baa6b5b3c30699d7f3fb8f02e8e291e6c101d8baf18aa771b190c8b933c4f0a0f71ef69093e10aa7b086cb098df7eab3089a9cfea30384d2ce9102de89d4e101e997fbd701968492854ddda99d23aab5d31599b9e50b8daabb06aedca70383d1b301819b9174b1e166ed9922a4b3228cab14c98509aceb06929f038ef9018f000501c00138ff1ed1230bb307001a01c001f50101000001070081000bbf29ff09861fa189b3acb712e0d2b8b4a108c399eb8c8f06a09bbdbc8b02ebddf9848501da9ee29c8372a8bfd1dd33fb91a5931f96d796a50ab29d87b70997c3a6bf08a2eed1ef0387ebe29502e0fa9ba501eb8dbaf30197a28bd94eaf93d123cfcedf15afe2b90b9982e706b5b6830386e9bf0182a39575aca567d9bd22c8bf228cab14ded909b6d706929f03929d019a000601b801bb1ed1230bbf06001a01b801db01010000000bc92a8909861fbca2fafb9112f0fbb096d708cacfad95f906a5d3e5b29d02ee9ab9dcd301dbdcd5eae5738bfc99bb34a8ace8d51fb1e7d8b30abba2c891099fc298c908aa888299038ac0ddc302e3adabb301ecda84f56bcbeafb478988d723eecea913b182af0a93cab1058fe6cf75000601bb0194c368b3db22e6c9228cab14f0df09bef106929f0394fb17000601bb01ed1ed1220bc906001a01bb01c701000507da01c302000bcb2a8b09861fc1dba2f1a312f49d94f79508cc8da0e4db06a6df86fd8702eed9e0a1c901dc82d3addf739feedb8134b1b2a9af1fb79e98e90abd8a88a309a18ee2cb08abc0a5bb038b84f69902e3eae1e901ed82fa8f6bdeb7c14795ad9523f4e7eb13b4af9d0a95ab830590d7fd72000601bb01ab9968c5e122eccb228cab14f4ad09c0c306929f0395c117000501bb0139f71ed1220bcb07001a01bb01c201000501bb01bb02000bcf2a8f09861fcccbf2ddc712fae0deb89108cf8988829f06a8f5ca92db02efd8adabb501dcceceb3d373c7d3de8d34c3bdaae31fc28b99d50ac0d988c709a4a7f6cf08aeb0ebff038c8da7c502e4e5ced501edd4e4c36c83d0cd47adf69124819aef13bb88f90a98eca70592bad972000601bb01d8c568e9ed22f8cf228cab14fbc909c3e706929f0396cd17000601bb018b1ed1220bcf06001a01bb01ba01000501bb01b702000bd12a9109861fd2849ad3d912fe82c398cf08d0c6fbd18106aa80ebddc502f097d3f0ab01dcf4cbf6cd73dbc69fd334ccc2ebbd1fc7c1da8b0ac2c0c8d909a5f4c0d108afe98fa1038cd1c09b02e5a3858b01edfdd9dd6c969d9347ba9acf2487b4b113beb5e70a9accf90593ac8772000501bb0183ef9b68fbf322fed1228cab14ff9709c5b906929f03979318000601bb01951ed1220bd106001a01bb01b60102000010af02000bd52a9509861fdcf4eabffd1384c68cd9cb08d3c2e2eec506ac97aef39902f196a0fa9701ddc0c6fcc17483aba2df34decdecf11fd2aedaf70ac68fc8fd09a98dd4d508b2d9d5e5038dd9f1c702e69df1f701eecfc4916cbbb69f47d2e3cb2493e7b513c58fc30a9e8e9d05958ee378000601ee019cc7699fff238ad5228cab1586b309c8dd06929f03989f17000601ee01a91ed1220bd506001a01ee01ae010200000203070006010101173d060401550604013d18070103030a0705011c0000000f09272e02160318140101030c25000a04cd010bdb2a9b09861fed9de2a2b3138eabbafb8508d7fcbddaeb06afb993d3d702f2d494c8f901deb2bfc5af74bf82e7b134f9deaeff1fe2d29c990acbc689b309adf3b2db08b782bfcb038fa6bbc902e7d6959901efcaa3df6cf39bf147f7d18524a6b3fb13cf968d0aa3b0930597e2ed6f000501bc0184e0c969d691239cdb228cab15919d09cdd306929f0399f118000501bc013ac71ed1220bdb07001a01bc01a301010000108d02000be72aa70986208defd1e79f13a1f697bdf908e0eff3b3b706b5fcdd94d302f5cffbe6bd01e096b0d78b75b6b1f0d535afffb39b2083999edd0ad6b38a9f09b7beeee708bfd493970392bfcfcd02eac6dbdd01f1bfe2fb60000501d20148c1abf924cbcd8713e3a3a10aadf3ff059d8b8114000501d20185e8cd6ac2b523c0e7228cab15a6f109d7bf06929f039d9518000601d201831ed1220be706001901d201108c010200000102331813011c0802091b0101010e15000701c1010ff702000bf32ab3098620aec1c1ac8b13b5c0f480ed08e9e3a98c8306bcc0a6d5cf02f8cbe3848101e1faa1e8e776ade0f9f935e6a0b7b720a3e0a1a10ae1a08b8b09c18aaaf308c8a5e6e30395d8e3d102edb7a2a101f3b5a29701959aebcd498b86ed24f0e69313f7b0b50ab8b7eb05a2b39502dba09b0186f0d16baed923e4f3228cab15bcc509e1ab06929f03a0b901d6b770a93bbf1ed1220bf30bab0a9b0983038101e701a5694d372321150f0b07050301130ff6010201ba00290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block107 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block99 (.cons rankEight1155Head1307component_01Block94 (.cons rankEight1155Head1307component_01Block96 (.cons rankEight1155Head1307component_01Block98 (.nil)))))
      19 1547 0x10f302020202025d040218300d0b0a0b0102510907121600053901db02161a070f0220090601370a0402020e0510d90203000000190008059f01f3020a020c2907150318180e0802050c0602100502000010d9021a000b0cc30117012e1f0d043102070b040101010e0000000c19031701210c02191817020c1f000a0c9a010bb329f509861f85f3d7918d12d0abe7bdbb08bbe5af84d5069ae3f7e9e902e9a1e581c701d8e189b49171c5918f8f33cdfc92c11efbcabea70aa998ea8d098fc5c4e5089a9cfea303859796f702de89d4e101e9c18de101968492854deb84cb23b0d3c5159d98c30b8fa59d06aedca7038495e50181b1f774b1e166ed9922a4b32292ad14c98509aceb06929f038ef90190000501c00138ff1ed1230bb307001a01c001f10101030008099b01bf2a8109861fa6cba7e38112e3f9fea1e708c4daade0e906a1a8d4e0cd02ec9e8fa0a301dac5a2e09572bcd5a08b3484a6e0851f9c97a0830ab487e081099992d9b908a2eed1ef0388b0f39302e0fa9ba501ebb6f8a50197a28bd94ebcfdb723d5f39915b3c58f0b9affd106b5b6830387aeb90182ba9375aca567d9bd22c8bf2292ad14ded909b6d706929f03929d018f000601bb01bb1ed1230bbf06001a01bb01d70101000010c302000bc92a8b09861fc1e9d5d1f712f4a5e6cae108cc9197adcf06a6e1f7c3cb02eedb87e4c501dc83b7efc373a0a3ae9d34b1caa0d31fb7acc6e50abd8eecf709a192ffff08aa888299038b86aad502e3adabb301ed83e6b36bdee8dd478988d723f4f89f13b182af0a93cab10590daa978000601d501abd568b3db22e6c92292ad14f0df09bef106929f0394fb17000601d501ed1ed1220bc906001a01d501c201020000110e100d45032e01010b0102010403010116000a039001bf02000bcb2a8d09861fc7a2f8b4f512f7c895869308cdcfacbcfd06a7edb1d7b102ef9ab9beff01dca9bc8c9973b499b18734bad1adc91fbce481df0abef6d5f509a2dfee8d08abc0a5bb038bcacfaf02e3eae1e901edace2e96bf1b8c74795ad9523fb92ed13b4af9d0a95ab830591cbeb72000601bb01c2af68c5e122eccb2292ad14f4ad09c0c306929f0395c117000501bb0139f71ed1220bcb07001a01bb01be010005039001b702000bcf2a9109861fd295bdfaf112fe8cf1fcf708d0cbd6dbd906aa84a5fefd02f0999cf3f301dcf5c4c5c573dc85b6db34ccdfc7b51fc7d2f7d30ac2c6a7f109a5f9caa908aeb0ebff038cd398e302e4e5ced501edfedbd56c96d89b47adf6912487c88913bb88f90a98eca70593aeef72000501d50183efe368e9ed22f8cf2292ad14fbc909c3e706929f0396cd18000601d5018b1ed1220bcf06001a01d501b6010200001405021b2124032b020101010c04010403011218000704b70110b302000bd12a9309861fd7cee0ddef1381afa0b8a908d289ebeb8706ab8fe092e302f0d8cecead01dd9bc8e29b73effbb9c534d5e6d4ab1fcd8ab2cd0ac4ae90ef09a7c6b8b708afe98fa1038d97bdbd02e5a3858b01eea7d88b6ca9a88547ba9acf248de2d713beb5e70a9accf90594a0b173000601bb0186bd68fbf322fed12292ad14ff9709c5b906929f03979317000601bb01951ed1220bd106001a01bb01b20102000010ab02000bd52a9709861fe2c1a6a3eb1387f3fdaf8d08d5869689e306ada6d4baaf02f1d7b283a101dde7d19bc77497e7bf9934e7f4ee971fd7f9a8c10ac7fde2eb09aae094d308b2d9d5e5038ea086f102e69df1f701eef9d0f76ccec7d947d2e3cb249a97f313c58fc30a9e8e9d059683b578000601bc01b3f1699fff238ad52292ad1586b309c8dd06929f03989f17000601bc01a91ed1220bd506001a01bc01aa0102000001070081000bdb2a9d09861ff2ed8ecce51391db88e1a308d9c0d5b7ed06b0c982f5e102f395c792cf01ded9ddf1c974d3c9c7d735838a94f91fe89fd9af0acdb59de509afc6defd08b782bfcb038fecf4ff02e7d6959901eff4c6996d86b79747f7d18524ace7dd13cf968d0aa3b0930598d7fb02dbddbd0184f7ff69d691239cdb2292ad15919d09cdd306929f0399f101d6b770a93ac71ed1220bdb0bad0a9b0983038101e701a5694d372321150f0b0705030113109f010101bf00250101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_01Block108 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_01Block107 (.cons rankEight1155Head1307component_01Block106 (.cons rankEight1155Head1307component_01Block105 (.nil))))
      12 65 0x1185020c02010119171101075f101b041a0910100502000010f90201000010df02121d020611090c19022e1b010c0510dd0203000010c902013900150101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1307component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1307component_01Block108

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H2_R2_H2_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1307,1,false)] 1449 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1307component_01_closed
