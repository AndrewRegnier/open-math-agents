import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R2_H3_R1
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
  private theorem rankEight1155Head1237component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2077 0x60cd901a72b8d098613ebd3dbf5b30982b1d8a9dd06cec6c9a7910380e5f2e39f01e6f0aba1f978f7e5f3a736fca2d7a920fde1cdff0affa0c4d50aa1fbf68309dfb4e7d903b5fed281039fe6f7f301bbdaeca577b9e7e93bb3a3b558000501ac0188a18f03000d01ac0191cf8162b0a32b83a71ecf9712b8a30bddff0692e102e4a501d6c91b000601ac01210ea703001a01ac01a50100060ccd01b72b9d0986098cbcf1f58d06d5f9b9f881038494a5fcaf01e8f2c9fde979ff88a3b737b9e0ed9921a2d3db8f0b8bc6c9850aadb9ced309eaa887c903b9e8c4f103a3b882c301bdace6d578bfb5d93bf5dbe552000501af019bac9f03000d01af0192f1f162b0a32bb3b71ecf9712ccf30beb8f0699d102e4a501d8b91b000801af01b701001a01af019101010000108102000ec52bab09860995a6d8a78706dcb5fcbee303878cf2e2ad01ead4c4ee9b7af5b6adc537efc7a0ab21c2f7c6cd0b96a7ecef0ab7bfcc9909f3ecf3bb03bd9599b303a6cefbe901bee4c1df79b4a9eb3cafed8f5c000501ac01ac85fd03000e01ac0180b362b0a32bddc51ecf9712def90cbac9069fd314000501ac018b01000801ac01c501001901ac01108002000602db01cb2bb1098609998af1f3a906df9986dd8d0388aea5fbe301ebb5b0b0d57ba8939fcb3886cec8c521d0e2abc30b9af68ec10abbe6ddb709f7f88fb503beccf4bd03a7fdafe701bfb39fd179e6b7853cc8e2a152000501af01b39a9303000e01af01bdbd62b0a32befcb1ecf9712e6d70cbac906a29d02e4a501dae51a000801af01cb01001a01af01f901000509ec01f502000ecf2bb50986099bcdd8a69506e185e2f1a9038999f2e28701ebf5f887d17bc9fbebcf3895fe8e8121d9feeee70b9dffcfcd0abed693cb09fad4f7b103bfc7b19903a8f1d2bb01bfe7de9d7a87eac13cd9b0ad56000501ac01b7fcf703000e01ac01e69962b0a32bfbcf1ecf9712ebeb0bfee711000801ac01a101000801ac01cf01001a01ac01f401000604c701d12bb70986099cef8bbfcb06e1fc90fbb70389cfd9959901ec969bf38f7bdaf091d1389dd5f0df21decd90b90b9fc4b0930ac08deed509fc83abaf03c084cfc703a9abe3e501c081fdc37a98c49f3ce1d7b352000509d401baaea903000d01d60194fac762b0a32c81d11ecf9712eeb50c80b912000801d601bf01000801d601d101001a01d601f10101000015040b0e181817011619010f11000601d60108130513131d17011e120a08060d000c0af0010ed52bbb0986099fb1f1f2b706e3e8ed8fd3038abba5fbbd01ecd6e3ca8b7bfcd8ddd538ad85b69b21e7e9d3dd0ba2cdf19f0ac2fda4e909fee093ab03c0ff8ca303aaa086b901c0b6bc8f74a081e13cf2a5bf53000501c501cddbd703000e01c501a3a362b0a32c8dd51ecf9712f3c90c83dd11000701c501dbfb02000801c501d501001a01c501ed01010000200418123104011d010c12030912000909ac010feb02000ed72bbd098609a0d3a58bed06e4df9b99e1038af18caecf01ecf787b5c97c8dcd83d738b4dd98f921ecb7f5af0ba492d1e50ac4b4fff30a808ec7a903c1bcaad103aada97e301c0d0dbb574afef9b3cfaccc557000501a601cffdcd03000d01a60195b7d162b0a32c93d71ecf9712f6930c85af12000701a601dc9902000601a601200ed703001a01a601ea010005059f010ee12bc7098606e9af81cca7038cfe8caea901ee98baceff7ce292c1e138db9486cf2283bf9dc90babeab4c30acbcbc7a50a86f6cb9f03c3eec2b703acfceeb501c1d3f7f374ff92bd49000901aa01dba79b03000d01aa01969db762b0a32cb1e11ecf971383850c8d110008059301ddaf02000801aa01e101001a01aa01df0101000001070081000eed2bd3098606eef59688fb038fc0f2e19501efda91d3f37dc7cca5ed3989a2d783229f94e7b50bb586f7e70ad499e9e10a8f8d839303c6ddf8cb03afd9d6b101c2f1b3d775dea39953000901a601e8f2df03000e01a60197cb62b0a32cd5ed1ecf971392c10c97b511000701a601dee302000801a601ed01001a01a601d101000503e9010ef32bd9098606f1d8a0a7a50390e2a5facb01f0bafd96ad7dfaa997f339a0a9ff9d22acffccab0bb9d599b90ad8c0faff0a93989f8d03c895d3d503b1888aaf01c3c091c9768debc749000901a901efd8c103000d01a90197d4d562b0a32ce7f31ecf97139a9f0c9cab12000701a901dfbd02000801a901f301001a01a901cb010100000fc502000ef92bdf098606f4bbaac5cf039283d9948101f19be8d8e77ead8689f939b7b1a7b722baeab1a10bbea3bb8b0adce88c9d0a97a3bb8703c9cdaedf03b2b6bead01c48eefbb76bdb3f5520008019a0110f6bea304000d019a019891df62b0a32cf9f91ecf9713a1fd0ca1a1120007019a01e097020006019a011f0ef903001a019a01c401020000000f8b2bf1098601f3beaba0957fc59ce08b39fcc7a08522e4aae0830bcc8ea0810ae9ddbff72b0006019a01cdf4bffd040006019a01c5fb899177cc8cff080009019a018aefc903000e019a01c8fd62b0a32db08b1ecf9713b9970e000b019a01a5010008019a018b01001a019a01b101010000000f8d2bf3098601f3decf8bd37fd691868d3a849f82e322e8f981d50bcdd380c70aeb959b8106f7d9cbe903ceb1deab02a7f399a301c695a8b777dbfab93b9785871af399c9118d91bf08ba938103ebf1af02a790e90199ddab62b0a32db68d1ecf9713bbe10cbac9068feb02e4a501e2c36ffd32f31ec51d0f8d0a9709d50983038101e701a5694d372321150f0b07050301130faf010100000c0d02091215082505190f0f0f010102100000001f04072a183010070607050502010e01c2003c0101000100
      (by decide) ⟨915, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block0 (.nil))
      29 2244 0x11df02000dad2a9309861eeedd88b8a712c2b7ebbbb108b5bca59aff069692cebebb02e7948cb3d501d7bfa185b370f0afe4ad33a7b8d0c31ee4bbc9f50aa1bec3a709cab5c2a1098ca684d30398e7968b03848cd6f101e8ee80f76fbf86833b97858721a2809167001101bc0187f58b62b0a32894ad09000601bc010af9f503001101bc01ad01001a01bc01de01000a0be001b92a9f09861f8abbeee7cb12d38aa8f1ad08bd84d8b3c3069bd8e2fb8f02e9d6f2e6c101d980f88aa771d5e9c8b933d5c7a0f71f809193e10aaadb86cb09d383e4dd0994bcbcc7039bd6cc9f0386e9beed51000601bb01a3a0b703001901bb0188ef9f62b0a328b8b909000701bb0183e102001101bb01b901001a01bb01c901000502f301c702000dbb2aa109861f8f8bd59a9112d5edb38fd708bea68bccf9069ccf91859d02ea8cd999d301d9a19bf5e571e6ddeebb33dd9f83d51f84dfb5b30aac9fe79109d4bbbfe70995eaf0c5039c93eacd0387a3d09701b1c58f9570b3fa955e00090a9f0191f5df03000e01b80183cd62b0a328bebb08000701b80185b302001101b801bb01001a01b801c601000604be01c52aab09861fa69ad596ef12e3dce6a7a908c4cd8bcc8706a19ef7b7e302ec99d999ad01dac2cf8f9b72bba3acc53483d5f1ab1f9be6ddcd0ab3f7c9ef09dbd28799099cd2f4bb039ec682b30389c6a6e901b1d4eedf7187baeb3b9ca4f55e000501bb0193acfd03000d01bb0189e9b362b0a328dcc509000701bb018dcd02001101bb01c501001a01bb01b50101000011a902000dcd2ab309861fb8d9eee18712eee98fa0d108c9d2d8b1df06a4f8afe09b02edf0f2e5f501dbc3debd9372fef4c4cd34a2b4fca31fae9fe4950aba8acc8709e1b0f3c109a28cc4b303a0bafbeb038baeec9101b2bdebf771caa1e33bbfa3fd68000501cb019cf2c503000e01cb01baeb62b0a328f4cd08000701cb01949502000f01cb01220dcd03001a01cb01a8010200001112192d0405181305040e0303010e14000704ab01119f02000dd32ab9098612f792adfbcf08cdb6f1fe8106a7dbb9fec502ef92a5ffab01dca4c9ffcd73b1d1b6d334b9bca4bd1fbc8ac98b0abed8edd909e5d884df09a697e0ad03a1f2d6f5038cdda08f01b38cc9e971fcaefd3bd9c3a35d000501b201a486db03000d01b2018af7f562b0a32986d309000701b201998b02001101b201d301001a01b2019e0100050d96010dd92abf098612ffbbccd6cd08d19b8bcaa306aabec49cef02f0b3d998e101dd85b5c28773e4aea8d934d0c3ccd71fc9f5ae810ac3a78fab09e9ff95fd09aaa2fca703a3aab1ff038e8bd48d01b3dba7db72aebc973bf3e2c959000501b201ab9af103000e01b201b4ff62b0a32998d908000701b2019e8102001101b201d901001a01b2019501000604af01df2ac509861387e4ebb1cb08d4ffa596c506ada1cebb9902f1d58cb29701dde6a184c174978b9adf34e7caf4f11fd7e092f70ac7f5b0fd09eea6a79b09aeae98a103a4e28d89038fba888b01b4aa85cd72e0c9b13c8e81ef58000501c701b2af8703000d01c7018bf28962b0a329aadf09000701c701a2f702001101c701df01001901c701118b010100001e03021539101a0130010a11000704c90110f102000df12ad7098613a0e0c7c2c508e0abf1fbab06b5caed969702f5b9a5feb901e088e3cbef75afa1f0f135ace0edbf2081a0c1d90ad5e095f309fb9bdaf509bacfec8f03a9899ea70393c5a48501b6969fa373f6f0ff3cdcdfe15d000501b601c7ebc903000e01b601a9a762b0a329e0f108000701b601b1d902001101b601f101001a01b601f001000805fd01000df72add098613a989e69dc308e4908bc7cd06b8adf7b4c102f6dad997ef01e0e9cf8ea975e1fee2f735c3e895d9208f8ba6cf0adaaeb7c509ffc2ec9309bedb888903aac0f9b10394f3d88301b6e4fd9574a8fe9956000901b201ceffdf03000d01b2018de6b162b0a329f2f709000701b201b6cf02001101b201f701001a01b201e701010000000dfb2ae1098613aecffada9708e6d2f1fab906ba9ad3c8dd02f7c6a5fe9301e1aa96e5a57683e7aefb35d397db952098a7e9f30addb7f8d10a82b2a2a709c1b7f08503abbbb68d0395e7fad701b799bbe174cab1d55b000901e001d3e2c303000e01e0018f8d62b0a329fefb08000701e001b9f302001101e001fb01001a01e001e10101000004020213061815680c01060e3402030210000000211215182b0202011107280104020101102a000a05dc010dfd2ae3098613b1b384f8c108e7f4a593ef06bb9181d2eb02f7fc8cb1a501e1cabad0e37694dbd4fd35daefbdf3209cf68bc50adefcd9970a83e9fdb109c2e6a48303abf8d4bb0396a28c8101b7b3db8774db8bb355000901b501d693f503000d01b5018ea3bb62b0a32a84fd09000701b501bbc502001001b5010dfd02001a01b501df0101000010cf02000e892aef098613c285c2aebd08efbcd8acb306c0d7968fbf02fabef2e49101e38c91d5d776fa95b9893688fe8ea720b8cbd5b10ae8999cbb0a8cb89fed09cafcdbf703aee88acf0398fef3fd01b8d196eb75bfa5e75e000901b901e4bca103000d01b9018f9dcf62b0a32aa98909000701b901c5b102001101b9018901001a01b901ce010200000107008110c102000e932af9098613cff4f5c68f08f5e3d8abc106c5a6fcc28502fccbf2e3eb01e4adc4ef8d77cedaf79336afb4fbfd20cfd2fdcb0aeff0ff990a93cee79f09d1e4dfed03b19aa2b5039ba1cacf01b9d4b3a97692e6bd62000901b501f0b39b03000e01b50183b562b0a32ac79308000701b501cdcb02001101b5019301001a01b501c00102000010b102000e9f2b85098613e0c7b2fc8b08fdac8bc48506caed90fed902ff8ed996d701e5ef9bf48178b494db9f36ddc3ccb120eba8c7b70af98dc2bd0a9c9d89db09d9fb97e103b489d8c9039dfeb2cb01baf1ef8d76f780f13b9785871af399c910fedbc708ba938103ebf1af02a790e90190fdc962b0a32aeb9f1ecf9712afc10bd7b7068feb02e4a501d5e36ffd32f31ec5210e9f0a9709d50983038101e701a5694d372321150f0b070503011310b0010201b800390101000100
      (by decide) ⟨854, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block1 (.nil))
      28 2409 0xcc129a709861cf587ef8ee311acd1c2d5d507f1b0d8be9b05e49b969cc702d0baf2ea8901c9f091d99f69dfa7dfc13088b4fcef1cebb9b1a909cebde5e308fcf58c8508c2dc8dbf02fefcaed702ebc9af9501e5e49c8158000901b70186d5df03000901b701fcd0b303000501b701a9d770eec325cfc11ecf9716c9a70e000813b701e301000601b701c51ec5220cc106001a01b701bd01010000000cc729ad09861d82f7a2a6b511b4fae1b0d307f594f28abd05e6fea0baf102d1dca683bf01cad0fd9bd96a9284d1c7309fbca5891cf9a4969f09d38c87b509819c9da308c6e7a9b90380b489e102ecf7e39301e6d2b9875d000901ba0196c39903000a01ba0181e502000501ba01e6e171a4d525e1c71ecf9716d4910e000801ba01b501000601ba01e31ec5220cc706001a01ba01af0101000013ab02000cc929af09861d87c788d8fb11b7ddebcefd07f6b6a5a3f305e7f4cec4ff02d2928cb6d101caf1a187976aa2f8f7c930a79487e71cfdf2b7f109d4d0e7fb0982d3f8ad08c895ddb70380f1a88f02edb1f4bd01e6f7988960000901be019be7d703000801be0104ffe7cb02a790e97ffb8f71b6db25e7c91ecf9716d7df17000701bf01b7fb02000501bf013eed1ec5220cc907001a01bf01aa01020300060f8d0113a102000ccd29b309861d90e6d5be8711bda4808bd107f8f98bd6df05e9e1aad99b02d2fdd99cf501cbb1e8de936ac4e1c3cd30b6c3cda31d878efb9509d7daa9870985c3aec108caf2c5b30381ebe4eb02eea6979101e7c0d68d5b000901b801a6b0d303000901b80181b39703000601b801a3eb71dae725f3cd1ecf9716defb0e000701b8019fed02000b01b801cd01001a01b801a0010006038b01d329b909861d9ed688d5d911c5cd9ee6cf07fcdda5a38105ecc4b4f7c502d49f8cb6ab01cc92d4a0cd6af7beb5d330cdcaf5bd1d94f9e08b09dca8cad90989eabfdf08cefde1ad0383a3bff502efd4cb8f01e8aef39356000901d301b69e8d03000901d30183e4c903000601d301e0f57290f92685d31ecf9716e9e50e000801d301b301000b01d301d301001a01d3019301010000191d11061e0e040118040e050110050410160007039901138f02000cd529bb09861da3a5ef889f11c8b0a984f907fdfed8bcb705edbae381d302d4d4f2e9bd01ccb2f88c8b6b88b2dbd530d5a2d89b1d99c881dd09ddedab9f098ba29ae908d0ac95ab0383e0dea302f08edcb901e8d3d2955b000901b801bbc2cb03000901b80184ca02000604d30180f5a372a2ff268bd51ecf9716edb30f000701b801a1f502000b01b801d501001a01b8018e010005098e010cdb29c109861db195a29ff111d0d9c7dff70881e2f288d905f09ded9ffd02d5f6a682f301cd93e3cec56bbb8fcddb30ecaa80b51da7b2e6d309e2bbccf1098fc9ac8708d4b7b1a5038598b9ad02f1bd90b701e9c1ef9b57000901e001cbb08503000901e00186fbe103000501e00181b2ad72d991269ddb1ecf9716f89d0f000701e001a3bb02000b01e001db01001901e00113810101000021030402062429020203181a090b020110000000161907122b05090702070a25000a0bdb010ce529cb09861dc8a4a29ccf11dec8faf7c9088889f287e705f4edd3d2c302d883a682cd01ceb596e7fb6c8fd58be53192e0ee8b1dbeba8eed09ea93afcf0996dff3b908db9fb59b0387cad19302f3dfe78901eaf9caa57ee89d8f5b000508e701e5e6bb03000801bb01058af8df04000501bb0182989373b3af26bbe51ecf97178aa30f000701b801a68502000901b801220ce503001a01b801eb0101000012c102000cf929df09861df6c2a2968b11faa7e1a6ed0894d7f2868305fe8da0b7cf02dc9da6828101d0f7fd9ae76db8e087f931dfcec9b71decc8dfa109f9c2f58b09a58d829d08e8efbd87038caf80df02f8a594ad01e1e38c9b6c8ce8f764000501ce01a0b8cd03001101ce0183e3df5799ff26f7f917aeaf0c000701ce01ab9902000b01ce01f901001a01ce01c0010200000c030302290718181811050213060e14000708d30112b502000cff29e509861e84b1d5addd1282d18081eb0898bc8bd2a50680f0aad5f902ddbed99bb701d1d8e8dda16debbcf9ff31f6d5f1d11dfab3c49709fe9196dd09a9b493bb08ecfad981038de6dbe902f9d3c8ab01e2cbdecd6cbef6915f000501b801afb28b03001201b801a0e95799ff2789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801b401000501b801ad02000d8329e909861e8dd1a292e912889794bebf089afef285910682dd86ea9502deaaa681db01d299b0b49d6e8da5c683328685b78d1e83d087bb0a819ad7e909aca3c9cf08efd7c0fd038ee198c502fac7eaff01e391c0996ce0a9cd5e000501b801b9addf03001201b801c9c55799ff27968317c0b50b000701b801ade302000b01b8018301001a01b801ac0102000012a902000d8529eb09861e92a188c5af128afa9edce9089ca0a59ec70683d3b4f4a302dee08cb4ed01d2b9d49fdb6e9e99ec85328ddd99eb1e889ea98d0a82dfb8af09addba4d908f185f4fb038f9eb6f302fb81fca901e3b4b0ff6cf183ab64000501b501beabc903001101b50184ddf35799ff279c8517c4830c000701b501aea502000b01b5018501001901b50112a802000504a6010d9d2a8309861ec9ded5a3f712ac9f99c8e108abb18bcfcf068edfddedcb02e3e5d99ac501d5bd82a9c36fe98db49d32e9fabad31ebfc9bce50a9598bef709bef7e9d10981b2e4e30394fda39b0380bbcca101e6d6fac76eb9b8933b97858720fa91c163001201b901d29b5799ff27e49d17efab0b000701b901b4bd02000b01b9019d01001a01b901fb0101000001070081000da12a8709861ed2fea2898312b1e5ae85b508adf3f282bb0690ccba81e702e4d1a680e901d5fdca80bf708af680a132f9aa808f1ec8e680890a98a2808309c1e79fe509848fccdf0395f7dff70381afeef501e79cdc936edaebcf65000501b801848d9503001101b80186faf75799ff27f0a117f6c70c000701b801b5c102000b01b801a101001a01b801f30101000011f102000da32a8909861ed7ce88bbc912b4c8b8a3df08af95a59bf10691c2e88bf502e5878cb3fb01d69dedebfd709beaa6a3338181e2ed1ecdb4a1db0a99e6e0c909c39efaef0985be80dd0396b4fea50381ea809f01e7bfccf96eebc5ad3b97858721898aff1091f5df08ba938103ebf1af02a790e901878fa55799ff27f6a317fa950cbac9068feb03b68301d5e36ffd32f31ec5210da30a9709d50983038101e701a5694d372321150f0b070503011311f0010201bb00370101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block2 (.nil))
      27 1969 0x2a05140e211928090809000a069d010bf328d909861bc0dfd5dbb910c0b9b3b6ef0be4f292b9bd07c09a8bdee105c0939192a502c088d99fcb01c0859bf9ad64cbf094f32ddcd5f29d1bb7cd91ab0992c4b0b908c4f8abff088dcaa28d02eca88ed502d9ee8baf01dacba2b363adecdd61000501c4018fa49f03000901c401ddcea903000501c4018fd56baed923e4f31ecf9715bcc50e000701c401a0b902000601c401bf1ec5230bf306001901c40115950101040007038401fd02000bfb28e109861bd39eefa5d110cbc5dcb0970bece8d4a2b507c59fd8c4b905c3ecc9badd02c1dff2ec9301c186aba7a5658fc1acfb2dfbb4fd951bca8697f30998d7b2d108cad798a7089383f28502ee9d888d02dbd6d0d701dbde9ebb63f0d3d564000501c001a5c6c703000901c001e0e5c102a790e979e18d6bf6f123fcfb1ecf9715cafd16000701c001a2d102000501c0013be71ec5230bfb07001a01c001fc010005069901d902000c8728ed09861beefdd5d4f510dc9899e6930bf8dab6ffe907cce88bdcfd05c9b2ddf7b102c4a2d99eff01c2c882ac9965f4fb91872ea9c3cdc91be5dbe1df09a1f3f5f508d3a5bae3089b9aa9f902f18cbea102deb3b8d301ddbad8c760000901c401c6fa8303000901c401e5c8a502a790e97adba16ce39524a1871ecf9715e0d116000701c401a5f502000601c401a31ec5230c8706001a01c401d8010203000607ec0114c702000c8d28f309861bfced88ecc710e4c1b8c1910bfed3a8aec307d0cca5a99f05cc95e895db02c5c48cb8b501c3a8edeed366a7d8838d2ec0caf5e31bf3c6c6d509a6c297c708d7cccc81089fa5c5f302f2c499ab02dfe1ecd101dea8f5cd61000901d501d7d3e103000901d501e7f9d703000501d50198ab6d99a724b38d1ecf9715ebbb0e000701d501a7c702000601d501c11ec5230c8d06001a01d501c60102000010020118052b7602150f1b0504010e14000b09ca019128f709861c868cd5d1d310ea87ccfde50c82cec9a2ff07d38f8bdc8b05ce82c4a9f702c6afd99ed901c3e9b5c5cf66c9c0cf912ecffabb9f1bfce389f909a9cbd8d308dabc829508a282adef02f3bed68702e0d68fa501def2b3d15c000901c001e2e4f503000901c001e9c5a303000501c001c1876dbdb324bf911ecf9715f2d70e000701c001a8d302000601c001d51ec5230c9106001a01c001bb0101000014ab02000c9728fd09861c93fc88e9a510f2b0ebd8e30c88c7bad1d907d6f3a5a8ad05d0e5cec8a102c7d18cb88f01c4caa1888966fc9dc1972ee781e3b91c8acdeeef09ae99faa508dee393b308a68dc9e902f4f6b19102e284c3a301dfe0d0d766000801c00121f3bed304000901c001ebf6d502a790e97bfe916df3c524d1971ecf9715fdc116000701c001aaa502000501c0013cf31ec5230c9707001a01c001aa01020000149502000c9f298509861ca6bba2b3bd10fdbd94d28b0c90bdfcbad107dbf8f28e8505d4bf86f0d902c9a8a684d701c5cbb0b68167bfeed99f2f85e0eeb11c9d86f5b709b4acfcbd08e4c1ffdb08abc799e102f6ebaac902e3ed88cb01e0f3ccdf66000901bd0189e0fb03000901bd01ef8ded03000501bd01cfc96ebbdd24e99f1ecf97168bf90e000701bd01acbd02000601bd019b1ec5230c9f06001a01bd019401020000000ca3298909861cafdaef98c9118383a98edf0c94b99daf8d07debbd8c0f105d6abe384f502ca93f2eafb01c68bf88cfd67e1d7a5a32f9590b3ed1ca6a3b8db09b7b6bdc908e7b1b5ef08aea481dd02f7e5e7a502e4e1ab9f01e1bd8ae363000901d60194f28f03000901d601f0d9b902a790e97cf8a56edfe924f5a31ecf9716939516000701d601adc902000601d601af1ec5230ca306001901d60114890101000003240c2205040202012b05020406070616000601d60101070081000013f502000cab299109861cc29a88e2e1118e8fd2888707e3c1a5a6c905da859badad02cbeb8cb7c301c78d87baf568a5a8bdab2fb3efbee51cb8dcbfa309bdc9bfe108ed90a29708b3ddd1d502f9dae0dd02e6c9f0c701e2d086eb61000901d201ab94b703000901d201f3f0d103000501d201c9dd6fa881258dab1ecf9716a1cd0e000701d201afe102000601d201d71ec5220cab06001a01d201f4010200000e0b0203180b0c0712171801181305011016000701e00113eb02000caf299509861ccbb9d5c7ed1193d5e6c4db07e6848bd9b505dbf1f7c1c902ccd6d99de701c7cdcf91f168c79189af2fc39f84a11cc1f982c709c0d380ed08efffd8ab08b6bab9d102fad59db902e7be939b01e399c4ef7ee89d8f3b97858722b6a5cb67000901df01f5bc9d02a790e97df2b96fcc8d2599af1ecf9716a8e916000701df01b0ed02000501df013deb1ec5220caf07001a01df01ea0102000006041f14050b085e1207131e03090c01100000000b1927014f1303060e020a24000a01be010cbd29a309861cebe8a2a9d711a78bae998107eeedf28baf05e2aeba88ab02cfcfa683e501c9afca82a369bdbf93bd2ff985b7b31ce29cee8509cbb4a4d708fa85d5f108bfffa5c302fe81f1fb02ead58cc101e59addfd6897e4f33b97858720fc8ce31091f5df08ba938104fb84e702a790e97f80fb70cab725c3bd1ecf9716c28b0cbac9068feb03b4d701d5e36ffd3eb11ec5220cbd0a9709d50983038101e701a5694d372321150f0b070503011313c7010101b4002d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block3 (.nil))
      21 2161 0x2202160218081013020219250701030f000503e101135010011c09050901010a0b000a0bbb010602a6011a9ef6d5f2a70fdfadcd91b10b9fc592c3a30794898be4ff059fe4c4b0bb03dfecb0ebe102b1add9a1d5029ff49da78701b79bb5c7b30182ef81d7c93c000501ea013d8991ed9105001901e5010503d4010a01e0010503d4010501db0101c5fd9af701b1c58f950194fad197018db4eed57ee89d8f5ee5a88359feddd950d9ccdb45c1e1cf41ff88fd3b97858731d3c5dd34003501af013301001b01af0117930101020401010203190205090601490501011009060c02020218054edce481d6f50bad289309865ffc89e2ad2bcfd5f2c31a9699f7f508dcddfda70892dab8a107ddf286d302dbc8e88b02c9fbacf101d0c5a4ed56000501f901c1e1cf1fccb88112fad4e709b6dcdb04c1e3b702c98dd373c78b6dd9f12292ad1ecf9714be9b26000701f9018da702000601f901e11ec51c0bad06001a038701c901030000100f010210222c01030a0e1604110514000907e80116fb020004000701e301ace68989f90fe7d6ebecaf0ba5be83f1fd0797eda5b1a105a2c7cecee503e1ea81a5ff02b2cf8cbb8b02a18cb3fd9901b7fca189ed0183b497d09760aee6d4b33da9b5d8cf2be6dd9add4a001401980106f7d9cbe905000a01930102a7f399a3050042018e01290bb303001a02dd01fa010bbf024f86b29b9deb0bb3289909861aa484dceb08e1ac9ef9089781c9bf07e1fda2cd02dd80c39502cba9e0ef01d1b3c1f37ee89d8f45e6c0d11fdd91df1384d7b909bbdac504c494e902cabbcd7484956e93ef22a4b31ecf9714c9855f000701cf018ef902000501cf0138ff1ec51a0bb307001901cf010bbd01040000000bbf28a509861ac8c4efb99d0ff8a9a9a2ab0bb1afe6cfb1079fb5d8c9e505a88de38bb903e5e5a29abb02b591f2edf702a3bce1a9bd01b9bdf88ee10184bec3c1b36194a0b8bf2c94ebeb911abfdaa6d708eac8e29d089fcfebfb07ea93dac102dfeff9a902ce86c8eb01d38ffbff7ee89d8f46affed51ffec59b1398dcdd09c5d69904c8f7cd02cd97c174fea96f87eb22c8bf1ecf9714ded901a1000701c901929d02000601c901bb1ec5260bbf06001a01c901cb01000601c901c928af09861adfd3efb5fb108698dcb9fd0bbba3f8f2c707a5dcd8c8f305acddc9bdff03e98bfdd0ed02b79ef2edd102a5bab1e3db01badfaba89761e8e5f6c92cbba2d8e71ad6e1cef108f2a0c4fb08a6e6b3ad07f0fbdeb702e2a2918f02d0a99fbd01d4c7d78960cf90a76c000501c9019ab08d03000901c901ccf4cb03000501c901e48f68b3db22e6c91ecf9714f0df0e000701c90194fb02000601c901ed1ec5250bc906001a01c901a501010000000bcb28b109861ae4a3d5e8c11088fbe6d8a70bbda1c9ace507a6fe8be2a905add3f7c88d03e9e0c38ef702b7d4d9a0e302a5ed8ed5e101baffcf93d561f9da9ccb2cc2fabbc51adbaff0c308f3e5a5c108a89e8eb707f2aa92b502e2dfafbd02d0e3b0e701d4ecb68b60dfea8573000501dd019ff8d703000901dd01cddab102a790e975f8bd68c5e122eccb1ecf9714f4ad16000701dd0195c102000501dd0139f71ec5250bcb07001a01dd019d010100000703021107181008151b05070c0f09011016000a089d010bcf28b509861aedc3a2cdcd108ec1fb94fb0bc19ceaa1a107a9c0f2959505afc0d3dca903eb89ce8b8b02b8c0a6878701bbc096ead1629bc2e8cf2cd2aa81811ae4ccb3e708f6eee6cd08ab8dc4cb07f586fab102e3d9ec9902d1d7d3bb01d5b5f48f61819dc167000501c601ab89eb03000901c601cfa5fd03000501c601a19968e9ed22f8cf1ecf9714fbc90e000701c60196cd02000601c6018b1ec5240bcf06001a01c6018f01010000168902000bd128b709861af2938980931091a585b3a50bc39abadbbf07aae2a5aecb05b0b781e6b703ebde93c99502b8f68cba9901bbe0bad68f62acb78ed12cda81e3df1ae99ad5b908f8b3c79308acc59fd507f6b5aeaf02e4978ac702d291e4e501d5dad3916191f79f70000501c301b0d2b503000901c301d08be303000501c301b5c768fbf322fed11ecf9714ff970e000701c301979302000601c301951ec5240bd106001901c3011688020005058d010bd528bb09861afbb2d5e59f1096eb99eff90bc795dbcffb07ada58be1b705b2a3ddfad303ed879ec5a902b9e1d9a0bd01bca182ad8b62ce9fdad52ce9b1a99b1af2b798dd08fbbd889f08afb4d5e907f99296ab02e591c7a302d38687b901d6a4919561b3aadb67000501f401bbe3c903000901f401d1d7af02a790e976dea3699fff238ad51ecf971586b316000701f401989f02000601f401a91ec5240bd506001a01f401f90101000001030b0806043f1d18020c05010202011016000514011d0a242e020311071214060202010e000011000801dc01e502000bdb28c109861b89a288fcf1109f94b8caf70bcd8eccfed507b189a5add905b586e898fd03ef84eeffc702bb838cb9f301bd81edefc56380fcccdb2d80b8d1b51b80a1fdd309808ba9f108b3dbe78707fd9db2a502e6c9a2ad02d4b4bbb701d792ae9b61e5b7f56a000501d601ccbda703000901d601d488e102a790e9779bad69d691239cdb1ecf9715919d16000701d60199f102000501d6013ac71ec5240bdb07001a01d601e401020000041002022f23170e19020a0a01020e14000701c50115bd02000be728cd09861ba580efac9510afe6f680f30bd980afdc8907b8d1d8c69d05baccfcd5d102bdc5f2ecdf01bec3c4f4b963e6b6b0e72daec7a1e91b9bf7c7bf0989a7ed9508bcaa89c30885b3ea9902e9b8d8c102d791a3b301d8eee8a762c9d2a93b97858720edf0e31091f5df08ba938104d8ebc502a790e97895c16ac2b523c0e71ecf9715a6f10cbac9068feb039d9501d5e36ffd3b831ec5230be70a9709d50983038101e701a5694d372321150f0b070503011315bc010201be00230101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block4 (.nil))
      22 2827 0x15042604031b180a04071e0b09020e0f000904b4010504ab010602f10119a28c899dc50f94bab8dec30aea85969ef906f283a5b6cd18000602d90103ce81dcdfd306000602d30102959ad19fe506000602cd017e80bc9a8b05000502c8013ae6cfa5e305001902c3010504b7010a02be010504b7010502b90101becfb5b505000604b7018fb6849501889493ef09000504b701a2b19956d2d2bb50d9ccdb42f78abd3fc591e73b9785872fe7ac872db1b1a52aa2df851eb690b31cf0f0e91cd7cdd11b9dd0e31af399c919aeb98312a0bd8511aa90bf1091f5df0d84f4df0cb0b0ad0bc3d48d09c7ef9b0989f0a108ba9381068ae9d705e3b09505b0d1f504aca6f50490908f03ebf1af02cde49302bcf08902a790e90183002101b9014801001b01b901198f0101020410060a0a0a033f0b040121100110054be6a49bd8cf0af727dd09860586e8e89fc102a6818cbcef01b0b3edf1a95cb3c5dff72a809488d91999d8ebcf08b39dcec507ebfa9d9307b98d8b8902ced3b4b102bdd9d98301c8e59fb77ee89d8f42f78abd1eb690b312a0bd850989f0a104aca6f502bcf0896fa1b169d08320eff71ecf9713dce1018b0006029a0102fec5030005029a0136d31ec51f0af707001a03c401c701030000020103151605147c161a020c06020201150006178701010700810000000018dd02000c000601fe0119b99b899aa30fa2a9ebf6950af3f9a8c28f06f8aaa5b5db18000601e60103d1a8b8968506000601e001029798a1da8306000601da017ef3e0e38d05000501d5013b9cb5d8f505001901d0010503a7010a01cb010503a7010501c60101bffde9b305000603a70190b9a0d3018990ddc97ee89d8f5bf5f1ef57a1f5dd15003901aa012f0b8103001a039f01dc010caf024cabd19bcee90b8127e70986058bb8ced28702a88e8cbcc901b1d5a18adf5d888b9e812aa6caf6af19b0e093e908baf5b1a307f390e4c507bff58eff02d185cc9702bffcafd501ca9cfac17ee89d8f43b4a8eb1ed1fba512b196e3099297a704b0a3f302bf91ff7087976ab0d5218e811ecf9713eee77b000701f50181a302000601f501851ec51f0b8106001a039f01ae010400001899020009000601f70119d9c9d5fc8d0fb5dfb3cabb0b81e8dbd9e10781948be7d518000601df0103d5f89ec8cb06000601d9010299fbabf8ad06000601d30101809593fcc306000501cd013be7ded3db05001901c801050cf8010a01c301050cf8010501be0101c1f1fefd0500060cf80191f0fbdd018abf91c709003d01aa012d0b8f03001a039a0198010c8d024d8cdd81f4a70b8f27f509860591f59198e902ab86d9a2c701b3b79bfb915dfeb9a88f2adcb1a9c119d183ffa708c5d6d58d07fd96e28b07c9b9faf102d4b2a0d902c393a8fb01cc9e93cf50000501f0018a86c51ef8f7ab12c8c7cd099de7c904b5ecbd02c2a7f17195d96bb7fb21b88f1ecf9714888926000701f001858d02000601f001cb1ec51f0b8f06001a039a018c010400000e0901041202430201012e05030f020101011218000a06a3010601d90119e2e9a2e1990fbba5c8878f0b85e3fcce9d0783d6f29ac118000601c10103d7a1a9c4df06000601bb01029ae0e5dcb906000601b5010180c3a2ccf706000501af013bfda19baf05006501aa012701001b01aa011885020005038101a8bbe8a3cb0b9327f909860593e1edad8502abf2a688eb01b3f7e3d28d5ea0a1f4932aebe0eefd19daa0c2cb08c8e09699088086989f07cc96e2ed02d5acddb502c487cbcf01cce7d1d34a000501d701a2c5f11f8488bf12cf9ed909a190e504b7b88902c39bed71beb56bdecf21c4931ecf97148fa526000801d7019901000601d701df1ec51f0b9306001901d7010c820200050a8101fd020003000601d90119e7b98993df0fbe88d2a5b90b87e1cd88bb0784f8a5b3f70594d89bb79303d7f5ef82e924000601b501029b93c2cebf06000601af010180daa9f59106000501a9013c8882bf9905006501a401270b9503001a03a201fc010c87024db6ab9bbb9d0b9527fb098602aca88cbbfd01b49887bdcb5eb1969a952af3b8d1db19deeee49d08caa4f6df0881bdf3a907cdc596eb02d5e9fbe302c4c1dcf901cd8cb0d54a000501fe01aee5c71f89d18912d2ca9f09a2e5b304b89def02c3d5eb71d2e36bf1f921ca951ecf971492f326000701fe0186df02000601fe01e91ec51e0b9506001a03a201fe0104000011031d0f2112050118180d0601010202100000000601030609251a28022c010a25000b039d010601d90119f0d8d5f8eb0fc3cee6e28d0b8bdcedfcf70787bb8be6e30596c4f7cbaf03d99ef9fefd24000601b501029bf8fcb2cb06000601af01018188b8c5c506000501a9013c9dc586ed05006501a401270b9903001a03cf01e9010bfb024dd28a81eac10b9927ff098602ad93d9a2a101b4d8cf94c75ed2fee6992b82e8979719e88ba7c108cdaeb7eb0884ada9bd07d0a1fee702d6e4b8bf02c5b5ffcd01cdd5eed94a000503e401c7a4f31f94e29d12d9a1ab09a68ecf04b9e9bb02c4c9e771fbbf6c98cd21d6991ecf97149a8f26000702ab0187eb02000502ab0137fd1ec51e0b9907001a03e401f401030000110b0a051201950218250c0a0000000f15031818130520060901010c21000a06e2010602a00119fec88990bd0fcbf885bd8b0b91d5dfabd1078b9fa5b3850599a881e9d903db9ccab99b24000601fc01029d919388dd06000601f6010181cdcebe9306000501f0013cbde8f2ab05001901eb010506e2010a01e6010506e2010501e10101c48985ad05000506e2010193c2f68d018c86bad77ee89d8f5df0b3f1598fdfc350d9ccdb44ec83f541add78f3b97858726003501b901320b9f03001a039001cf010d0406010904031f06030c0006010101050c030c1216054dfbd89bb1b70b9f2885098602aeb58cbbd701b5b9bad7815f85dbd89f2b99efbfb119f5f68cb708d1fcd9bd0888d4badb07d4ad9ae102d89c93c902c6e4b3cb01cec48bdf7ee89d8f44ec83f51fa5bbfb12e3a3fd09ab8cb904bc9aed02c5f7e172b8c96cd2cb21e89f1ecf9714a4f978000701d70189bd02000601d7019b1ec51e0b9f06001a02f501e70103000017ad020009000601d9011a9187a2dad50fd784aeb6b30b99cca194c90790a4f298dd059d81ba929103ddeee0b1c302b08ca6889f029edc86d0f530000601a9010182a9ebdefb06000501a3013ce8ee81d3050065019e01270ba703001a03b401ac010bdb024eb395e88fff0ba7288d098601b6baca84f95fc9acf0a72bb8cecaa91a88af92ff08d88fdbd5088eb3a78307d9e6ead902da918d8102c8ccf8f301cfd787e74400050296019d82cd1fbbdea312f0d29509b1def104bfb28502c7dfd9738a816d9ff32280a71ecf9714b3b12600070296018bd5020006029601c31ec51d0ba706001a03b401d6010400001a0305022e02100805130e220c010b011000000001080f0a0f13020c14031801180f0505102a000a038d010601ed011a9aa6efbfe10fdccac2f3870b9dc7c289850792e7d8cbc9059eee96a6ad03df97ebadd702b0f7f2eec3029fc1c0b58130000601bd010182d7faafaf06000501b7013cfeb0c9a705001901b20106f7d9cbe905000a01ad0102a7f399a305000501a80101c5daaa9101b1c58f950a003d019e012b01001b019e01179b010bcf024ecef4cebfa30bab2891098601b6fb91dbf55feb95bcab2bc7fe8fe51a91cbd6a308db999ce10891a2dd9707dcc3d2d502db8bc9dd02c9c19bc701d0a0c5eb7ee89d8f45b5c1f91fc6efb712f7a9a109b5888d04c0fdd102c8d3d573b2dd6dc6c7228cab1ecf9714bacd0cbac9068feb038ce101d5e36ffd38d71ec51d0bab0a9709d50983038101e701a5694d372321150f0b07050301130bcd010301a200230101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 236 0x10d10200052301c3021801020513190f01081102021b0c07071601120510c11800051f01b30100051f01a9021b0819210f1106014302010101010e0510a70203000010950201000010832000050601fb0100050601f70100050601f50100053f01ef021102290817010f060102300d04020101030112050200000fed021b010403010424071006141f170103120101010114050feb3400052101e10100052101d50203020110090b0d483f0405181804130210050fd3020300000fcd1c00050601c70100050601b50100050601b1020100000fa10203032009086c1b09300d08040c05021700430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block6 (.nil))
      36 307 0x12c5020414160218101f0129070c0d0c0512c31300051901b9020e021818291717070e01010307010e0512b51400051901b1021602010f090c0c290729020203010e0512af0203000012ad021003055c1843050b0b301a190c0512ab2b00051f01ff0100051f01f7020806031621080f17022f010414010e0511f51400052301f30100050601e10100051d01cd020d020202192868120627051d0c0511cb1200052b01c90100050601b90100050601ab0100051f01a102100f040a371f012d0102030905080e05119f02030000119702010000118f2000053e01f302230118170127020501150411060103060a020301140510f11a00051901eb021d03030513191813020a0906171c0e0510e90203000010e50201000010e1021003012f012b02030f090b1a04080e05023200450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block7 (.nil))
      36 298 0x158102093618121e0f0517010103010c0514ff1300052101dd0100053e01cb0208071701041460290106180a020c0f0a100514c91600051d01bf02120414020602170104131602191802110501120514bd0203000014af1e000506019902010000148d0700055f01f9020803020101560a530970030306010e0513f7020e180204063f02310d08010101010e0513f50205000013ef0222114503140405070c010a0513eb3c00054101cb020b0707570503190e05030f0107010201100502000013c11900050601b30100050601ad0100051d01a5021306024d10030123190507010c0513a31200051f0197020100001393021e022b091013010c111f050909020e05138f0203000013850201000012ef02121e040f08012b161219010407010e05023800450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block8 (.nil))
      36 400 0x18e30216021106191101170402011503180c050602120518e1020b0b050104040d470102013002140201100518df02050000189d02010000188b020a0342047a18110104020309020b0e0518870203000018815300053c01ef021008130106141c110613060f0902020905050101141700051a01d5021d010612060e2211060f09190d0503010201121500051c01b10201000017a1020a171f290617021a0a01010503030e0502000017990241060111041a2a0402190c0514080301100502000016ff023b03081a11073018070c050d050202010101120516fb4c00051d01cf0100051d01ab021e0b0d0a24010f09191602010c0516a91200052101a302010000169302130f02181511080218120512070210071005169102030000168d2200050601ff0201000015e9020e0102010119430512063018160247030c0b120515e7021a08161c06120e03010303132a0502030101120515e50205000015c102161e100709250201141c0d0c0c0515bd02030000159902091d0f2e05022a06020c09020c05159702036500450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block5 (.nil))
      20 2453 0x1dfd020004000601d80117cdb5a388b106000601d2010a8ef2a1a89506000c01cc0103afd0e0b88706000601c6010282fda0a1d106000601c00175dbebe0df05000501bb0136f7d4b5d705006501b601270a9b03001a03ad01fc010f8b0246e89fe999930a9b278109860e94ece1ebb706b882f2a59904dca4a0cebd0292d6a68cb301a4e6fda18556a9e08b9b279ececaf517c5c8e09307ecc2f5b107a9f7bfc706fab6b3e502b8d2bfed02a8e7bbf701bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108bdbc9d0487dca102a884e567f8ed62d6f71edb9b1ecf9712b6dd08b09306929f02e5b101d6b76aa733871cff210a9b019c001a03ad01fe01040000390a0104180c0c151a0118081210030102011218000a03a90199020003000601dd0117e99489b7d506000601d7010a9ae48485c906000c01d10103b3cc81acc306000601cb010285adcdcdf506000601c50176e697d1fb05000501c00137b89c8cd305001901bb010503a9014c01b601280aa703001a03d20198010ecf0247bbbc9ca6ff0aa7278d09860ea5bf9fa1b306bfcba5bddd04e1eab58b910295998cbf9f01a6a8d4a5f9578f99efa727ccdd9ba917e19ea9ff07f5dfb8d507b2c5e2830782ccebd902bbc1f68102abc4a3f301bda7c6e75686abe93f8d97cd1cd7b9a3119aef9508c7b7f1048cbf8502aae0d968f38163caf31effa71ecf9712ccb108b9ff0699bb02e8d501d8b36aa733c31cff210aa7019c001a03d201cc010400001d01301301040e05052e020e0a010e1400090486011d89020004000602860117ede3efea9b0600060280010a9ce1d4bfe706000c01fa0103b4a0c6eacd06000601f4010285e0aabffb06000601ee0176fd9efa9505000501e90137c2fdb0bd05001901e401050791010a01df01050a9c010501da0101b3ff86ab0500060a9c0187b6bfcb0180c8bbb17ee89d8f569785c751e8a5e550d9ccdb3f99b7a33bffd7b921003501b6013101001b01b6011d88010ec50247c9abcfbed10aa9278f09860ea8a2a9bfdd06c0ecd8d79304e2e0e3959f0295cef2f2b101a6c8f891b757a08e95a927d4b4fe8717e5eccbd107f7a4999b07b3fdbd8d0783fb9fd702bbff94af02abfeb59d01bdcca5e9569785c73f99b7a31cdd81ed119e9adb08c98cbf048da4eb02ab9ad76987af63de9d1f85a91ecf9712cfff08bbd1069ad502e99b01d8dd6aa733cd1cff210aa9019d001a03d701c40104000008060604181701180e0a0e06040c0c020b0303010401160000000604031b1303011501661203330f03042f000818010101020d080302182b02030c261105011011000c10d4010601d80117fbd3a381ed06000601d2010aa2dac5eec106000c01cc0103b69e97a4eb06000601c6010286f8c1968d06000601c00177c2b4f2e305000501bb0137e3a19bfb05006501b6012701001b01b6011cd9010eb70247f2f9e985c70aaf279509860eb0cbc89adb06c4d0f2a3b504e5c3edb3c90296f0a68be701a7a9e3d3f157d2eb87af27ebbca6a117f3d7b0c707fbf2baed07b8a4ceab078886bbd102bdb6efb902adace99b01bebac2ef7ee89d8f3fbe96a51ceddbcb11a89dad08ce8aa9048fd69d02acc8d169c4b964989b1f97af1ecf9712dae908c0c7068feb02eaed01d5e36aa733eb1cff210aaf019d001901db010eac010300001aed02000a000601dd0118ca9fefdd930edfdff69ea50ac4b29dccbf12000c01cb0103c1bbb4c49506000601c501028dd6eca8f306000601bf017acab19e9d05000501ba01399a96fd8505001901b50105038b014c01b001280ad103001a03b401ec010db90249dedfcf97b90ad127b7098606da88d8d3cb04f59ffcdfb7029e82f2f19901abcec4f78f59f2a48dd128ee90b4df18c289ecb9089683a49307d0d7dad5079f9bafaf02c5c7f3c702b5898fe501c3ab929156000503c9018eb0db1dccadb511e181d308eaa8d7049d98e302b4a2af6c9ec766e0e51ffdd11ecf971398970cbac906b2dd02f49301dfa56ffd35951cff200ad13b001a03c901b601000503c901c70200030006029b0118d88fa2f4e50ee88994f9a30acaab8efb9912000c02890103c3b984feb3060006028301028eef82ff8506000601fd017b8fc796eb05000501f80139babae8c305001901f3010506e2010a01ee010506e2010501e90101baa1a8d505000606e2018c928fb5018585c1cf7ee89d8f599795b954d4fb9b50d9ccdb41b38fdd3e8b8dc721003501c501310ad703001a039b01c6010604060117210102010101010118010606040202030116054a88ade8deaf0ad727bd098606ddecf29fed04f88386fde1029fa4a68acf01acafb0b9c95aa580ffd7298597dcf918cff4d1af089ad1c5e507d4feebf307a3a6cba902c6ffced102b6b7c3e301c499af976b000501d601b38fdd1ddd879311eb84a508efa6c1049fca9502b5d0a96cdbd1679ae3208fd71ecf9713a3810cbac906b6ab02f5e501e0a36ffd35b31cff200ad73b001a038601a3010400001aa3020009000601d80118e5fed68cb70ef0b2b3d4a10ad0a480a9f312000c01c60103c5b6d5b8d106000601c00102908799d59706000601ba017bd4dd8fb905000501b50139daded48105006501b0012701001b01b0011aa2010d9d024ab1fc82a5a50add27c3098606e1d18bec8f04fae6919c8b02a0c5d9a48501ad909bfc835ad7ddf1dd299c9f859318dddfb6a5089f9fe7b707d9a5fd9107a7b1e7a302c8b7a9db02b7e5f7e101c587cc9d7ee89d8f41d7eedf1dede0f111f586f708f4a4ab04a1fbc702b6fea36d98db67d4e120a1dd1ecf9713adeb0cbac9068feb02f7b701d5e36ffd35d11cff200add0197001902a7010d9101040000110f02022d024405151601050c13000a03d9010602a70118f8bdefd6cf0efbbedccdc90ad89ac292eb12000c02950103c888ebb0f9060006028f010291d28d9daf0600060289017cb0fab0a10500050284013a85e3e3a905001901ff0106f7d9cbe905000a01fa0102a7f399a305000501f50101bc95be9f01b1c58f95018dc9eabf0186b3f5cd7ee89d8f5a8c89cb55c3f9b150d9ccdb4288edb73edcbfb53b9785872f98ce952ce6d1ef2aa2df853c003501c1013501001b01c10119f3010404030509021019170b020903030101010212054ae9b9cf83ed0ae527cb098606e6d6d8d1e704febfc9c4c302a29cf2f0cd01ae91aba9fb5b9baf89e529bafe908b18f098bced08a5b2e9cf07df84e9b907acebb79b02caaca39302b9cebd8901c69ac8a57ee89d8f4288edb71e8483991282b58f08faf6e304a592df02b8e69b6dea9368a28920b9e51ecf9713bca30cbac906bee102f9cf01e2c96ffd35f91ec5200ae50a9709d50983038101e701a5694d372321150f0b07050301130cf9010301c5001f0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1303,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 259 0x10d10200052101c302080b094404061002130518030e010601100510c11600052101b30100052101a902080d070b0c011c081a0a1816020b0d01100510a70203000010950201000010832200050601fb0100050601f70100050601f50100056f01ef02041b0e020818070e0231090807010e050200000fed021403050c08110707220205390e020e050feb2a00051d01e30211050414042d030d0a01182404010402010112050fe11800051d01d50214050601182f01070a05010118180b06030512050fd3020300000fcd1e00050601c70100050601b50100050601b3020100000fa102151b1106051404110501011813050902010506021405021f00430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1303,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block11 (.nil))
      36 301 0x12c5021f1319010315073012030a0512c31100051701b9020c18052a1502030411240f010c0512b51200051901b1020710012b041203180319160218010e0512af0203000012ad020b0b1a0c391b11030f0602060c0512ab2b00051f01ff0100051f01f7020411033030140f010b0102060e030e0511f51400052701f30100050601e10100052101cd020d371814010201230505030a02050404100511cb1600052901c90100050601b90100050601ab0100051d01a10260070c0118170504050906010c05119f02030000119902010000118f1e00053801f30216040d2318140412060401140c0510f11200051b01eb021207031b0113161c032e020b08020301100510e90203000010e50201000010e3021104160518040b091503181701090b051005023600450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1303,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block12 (.nil))
      36 318 0x1581021d01060808042e02150231020f010601100514ff1700051f01dd0100053401cb026413010625011c28080e0c0214010e0514c91400051501bf02060729240c0c0c1b14020a0514bd0203000014af16000506019902010000148f0700056301f9020d030e0804560c1f0a0502010c0513f702070203010c190c1404600a122b0109090601120513f50205000013ef020a02161a14570a01070501020c0513eb4000053f01cb022e020b0804121c02161b02070c02011100067b0113c10200050601b30100053a01af0205091c13012f050b0917011006010101100513ad1600051901a5020805070a1e37010414150d020b020e0513a31400051d01970201000013930205090a2402042b19120f0a060c05138f0203000013850201000012ef02051604130516131f11020e01070205011005023800450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block13 (.nil))
      36 393 0x18e302090202160215093f012f02020c0518e10207021c010a50040614020a0406030e0518df02050000189f02010000188b020616023d0209121a0409080106010e0518870203000018834b00053001ef0219060d050741070a0e1a02050c040e1100051401d5020224142041050601080601010c0f00052001b30201000017a10213074b031304010b0d170102070109010302121b00051e0199020701020101010114030118026e13041b060a0e1602011605020000178102180105022d03231d290207070c0516fb3000051901d10100051901ab020a3c15100c110831080516a90e00051d01a302010000169502021a13072b2f0207070802050c05169102030000168d1e00050601ff0201000015e9020e0c1337110204010b041f04080c0201100515e70215010402180b25110203013109010d02100515e50205000015c1020b0b01020f07020d150c193a0f010e0515bd02030000159b0217051e02101811061916170102010e051599021f2a06071e040701181803160c05159702057600450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block10 (.cons rankEight1155Head1237component_11Block9 (.cons rankEight1155Head1237component_11Block14 (.nil))))
      21 1843 0x80adb01e3c3a88997cf4bebe2d8b2c50c00060ae101439d8fe2bf890600060ae10116b4aff695830e94ece1ebb706b882f2a59904dca4a0cebd0292d6a68cb301a4e6fda18551fa8784a1279ececaf516acf6a4893300050ae00107b9d28c830500060adb01a8e7bbf70400050adb0178b283bd0400560adb0185010100000500080ade01e5ceda8be8ab4cc4f3aecdb90c00060ae40143ec90cce38d0600060ae40116cedaeef6af0ea5bf9fa1b306bfcba5bddd04e1eab58b910295998cbf9f01a6a8d4a5f952daaf878527ccdd9ba916c798bc8d3300050ae30107c2b2e9af0500060ade01abc4a3f30400050ade0178b283bd0400560ade01a1010100000500080ae101e5fba2b6f5e54cd3e0e7d1f70c00060ae70143f9a68993e30600060ae70116d38cd8b1a10ea8a2a9bfdd06c0ecd8d79304e2e0e3959f0295cef2f2b101a6c8f891b752eab5dceb27d4b4fe8716cbc8eae33300050ae60107c3edcea10500060ae101abfeb59d0400050ae10178b283bd0400560ae10191010100001ce3020800080ade01e780fbb89e934d80a992dfb10c00060ae40144a0e6bea5e50600060ae40116e0a294e1f70eb0cbc89adb0c000701d401e5c3edb3c90296f0a68be701a7a9e3d3f1539ac9de9d27ebbca6a116d8d9f6e52000050ae30107c89dfcf70500060ade01adace99b04005f0ade01e201000501d401f502000ad127b7098601ecf6c99582ed4efceddcabcf49dedfcf97b94680d3c0e19b18ca9fefdd9317aaf195cb890edfdff69ea534000701d401f59ffcdfb7029e82f2f19901abcec4f78f55abbb90e328ee90b4df17a390909b089683a49307e185b08902c5c7f3c702b5898fe501c3ab929139000501d4018eb0db1dccadb511e181d308eaa8d7049d98e302b4a2af6c9ec766e0e51ffdd11ecf971398970cbac906b2dd02f49301dfa56ffd35951cff260ad13b001a01d401f401000501d401cf02000ad727bd098601edfca296ab9b4fa9b687b9894a88ade8deaf46a893f5f39d18d88fa2f4e517b886d1fbdf0ee88994f9a309c9c5a1b1fb04f88386fde1029fa4a68acf01acafb0b9c955dbcf9295298597dcf917b0a19c9d089ad1c5e507e5b5dedf02c6ffced102b6b7c3e301c499af977ee89d8f41b38fdd1ddd879311eb84a508efa6c1049fca9502b5d0a96cdbd1679ae3208fd71ecf9713a3810cbac906b6ab02f5e501e0a36ffd35b31cff260ad701b4001902bd011ace010204000907c201fb02040514032101182c1e080e010c0f000a07c601190d18041411070e02051b190c000507c6010902081004133001171f030706030e0f002907ca011e8502000a9b2781098601efd597cae1b54ff1dd98f5e74acbefb7fbe146e89fe9999318eecfe7fecb17cdb5a388b10ef5c9beb2ad06e3febfa2c304fcc394e68f02a1aa958bc101adccbfeda756a9e08b9b29aacc93f717c5c8e09308a28f9dcb07ecc2f5b102b8d2bfed6b000601d401bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108bdbc9d0487dca102a884e567f8ed62d6f71edb9b1ecf9712b6dd08b09306929f02e5b101d6b76aa733871cff260a9b44001901d4011e8402000501d401a102000aa7278d098601f1eeebddbbe950cfcec9e9a34ba3c498ecc547bbbc9ca6ff198bec88a49717e99489b7d50f878dd1e2c106ebfac889ef0582af9ba0eb02a3fe9883a501af98c1cee3578f99efa729db95dbf317e19ea9ff08abeadf9707f5dfb8d502bbc1f6816a000701d401a7c6e75686abe93f8d97cd1cd7b9a3119aef9508c7b7f1048cbf8502aae0d968f38163caf31effa71ecf9712ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa743001a01d401a0010200001d9102000aa9278f098601f29de4b5f5c750dfa1bcd1ed4bb292a8ffab47c9abcfbed11990dbb8aab917ede3efea9b0f8a83d4ffef06eda4c9c5e10583abf1d5a502a4b6edeccb01afbac1f4ad57a08e95a929e3a1fd9d17e5eccbd108adb9ffb907f7a4999b02bbff94af70000601d101bdcca5e9569785c73f99b7a31cdd81ed119e9adb08c98cbf048da4eb02ab9ad76987af63de9d1f85a91ecf9712cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa944001901d1011d9001020000000aaf2795098601f3aacebfa2e1518e9a958bcb4bddfcd9b7dd47f2f9e985c7199fa9c8bd9f17fbd3a381ed0f92e5ded7f90a8af780b3d90586a1f4f2d302a5e0efa8bd01b0a0c2e58b57d2eb87af29fbc6e19b17f3d7b0c708b2a7e09f07fbf2baed02bdb6efb902b7d8839101bebac2ef7ee89d8f3fbe96a51ceddbcb11a89dad08ce8aa9048fd69d02acc8d169c4b964989b1f97af1ecf9712dae908c0c7068feb02eaed01d5e36aa733eb1cff260aaf0a9709d50983038101e701a5694d372321150f0b07050301131ce1010100001af301d900050601cd020100001aa90201000019f90216021913061811071613070202110301100519f7020300001997021204193f09161a010c0603040c051995020402191b0e0a181105010113050d050402011205199102055200270101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1833,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1967 0x109702000eb72b9b0986098ad88dc59706d4d1d6ddb30383c884c1dd01e8c4e98deb79e78cb1f537aeeeadfb219c8f81fd0b89afd5ff0aabb59a8909eaa887c903b991de8303a3b882c301bd87ccef78a7dfbb3bf5db5600060fbc0197fbad03000d01d60192d583629cf92bb3b71ec99512ccf30beb8f0699140005038201d8b902000801d601b701001a01d60196010200000518182d020118130a01060b0112000504ae016524071008091b0c1805131205020e0f000b0cc901c52ba909860993c095fae506db8cf6c0b90386c087a8f701eaa6b7cbe17adda39bbf37e4ca989121bcacc1d70b948eeb9d0ab5b99afb09f3ecf3bb03bcbddea903a6cefbe901bebf83ed799cbcd13cafed8f52000501ac01a8d1e703000d01ac0193e3a9629cf92bddc51ec99512def90cbac9069fd315000501ac018b01000801ac01c501001901ac01108502000601ac01cb2baf09860997a3d0b6ab06ddefbafd970387e19ae7b901eb87908aef7b8ff691f137fbccfcbf21ca94cad90b98dc98f30ab9dfbff509f7f88fb503bdf595a703a7fdafe701bf8dd2a379cebfff3cc8e2a152000501ac01afe4c903000e01ac01a0a7629cf92befcb1ec99512e6d70bfbc311000701ac01dae502000801ac01cb01001a01ac01fd01010000000ecf2bb309860999e5f7b3af06dfdbe8d0ab0388ccd2bbe501ebc7cb8aa37bb1d88bbd388af9bfb321d3afa6850b9be58cd70abcceadf109fad4f7b103beefb9fb03a8f1d2bb01bfc286c779efecf33cd9b0ad59000501c501b4c6b503000e01c501c8fb629cf92bfbcf1ec99512ebeb0bfee711000801c501a101000801c501cf01001a01c501f901010000110c0d2206081c010118150318010e14000708ad010ff702000ed12bb50986099b878af1f106e0d1ffb9f5038982aea5fb01ebe7e8c9fd7bc2c988a33892cfe0ed21d7fcd3db0b9da9c6c90abe85e4ef09fc83abaf03bfaccca503a9abe3e501bfdca0d97a80c3ad3ce1d7b357000509c901b6f7ab03000d01af0194dda5629cf92c81d11ec99512eeb50c80b912000801af01bf01000801af01d101001a01af01f6010005048401f302000ed52bb90986099dc9b1eef506e2bead8d890389ede5faa701eca8a3c9b17be4ab81ef38a1fca3e121e197af870ba0b2baad0ac0f4d2eb09fee093ab03c0a6f0f903aaa086b901c090d4fd74a081e13cf2a5bf56000501ac01cddbd703000e01ac0185f9629cf92c8dd51ec99512f3c90c83dd11000701ac01dbfb02000801ac01d501001a01ac01f201020000000ed72bbb0986099eeac5adb706e3b4c3f6d3038aa3c1e4bd01ecc8c1898b7bf59bfed538a9d2c59b21e5e4dcdd0ba1f6f49f0ac2ac89e90a808ec7a903c0e483a303aada97e301c0aaef8f74afef9b55000901a901cffdcd03000e01a9019aa3629cf92c93d71ec99512f6930c85af11000701a901dc9902000601a901200ed703001a01a901ef01000505cb01e502000ee12bc5098606e883b686c5038cb08cf7ab01ede9d4c7cd7cc9d0eed338d081ecbd21fce7c18b0ba9cd95d90ac9c19cdf0a86f6cb9f03c395def503acfceeb501c1adf1e974ff92bd4c000901a901dba79b03000d01a90195fff5629cf92cb1e11ec9951383850c8dc912000701a901ddaf02000801a901e101001a01a901e401000501a901d702000eed2bd1098606edc8bf8081038ef2b3f4af01efab85c5e97daef6dbb738fe87b5992298b7d38f0bb2e7f1850ad28de6d30a8f8d839303c684ccf103afd9d6b101c2cb8ed575dea3994c000901a901e8f2df03000d01a90196f9f1629cf92cd5ed1ec9951392c10c97b512000701a901dee302000801a901ed01001a01a901d601000505bd01d102000ef32bd7098606f0ab83bcdf039093c7b2f101f08bde84f77de1c9d1e939958a99c722a69fdc910bb7b59edb0ad6b48bcd0a93989f8d03c7bc83ef03b1888aaf01c399dd8b768debc74c000901d001efd8c103000e01d001b6ef629cf92ce7f31ec995139a9f0c9cab11000701d001dfbd02000801d001f301001a01d001d001000502f3010d171707440424070401010c000000140202012c09131201052b0a110101011020000a0485010ef92bdd098606f38dc7f9bd0391b4daf1b301f0ecb6c4857e949cc89b39ac8cfdf522b487e5930bbc82ccb10adadab0c70a97a3bb8703c8f3baed03b2b6bead01c3e8abc176bdb3f549000801a30110f6bea304000d01a30197f3ed629cf92cf9f91ec99513a1fd0ca1a112000701a301e09702000601a3011f0ef903001a01a301c9010100000fb702000f8b2bef098603959895acf901f38ec081af7fac95abb139f195aaff22ddc080990bc9ead5b30ae7cd9fb534000701a10199dfe703000701a101d496e377cc8cff07000901a1018aefc903000e01a101aae7629cf92db08b1ec99513b9970cb08311000801a101a501000601a1011e0f8b03001a01a101b601020000010700810fb502000f8d2bf1098601f3aeddc1897fbd86a89739f8ebccb922e28dadef0bcbaf8fa50ae984d6b306f6ab97eb03cdd6f29102a7b987f901c5eeb0f577dbfab93b8bb4e51aedf58b118d91bf08b8beb303eb90dd02a6d6eb0199bf91629cf92db68d1ec99513bbe10cb1d5068ed102e3df01e2c36fe732e91ebf1d0f8d0a9509d50983038101e701a5694d372321150f0b07050301130fb4010200000fa302320808011f040203010402020c050201b800330101000100
      (by decide) ⟨916, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block16 (.nil))
      32 2380 0x11e502000dad2a9109861ee8d4ef8ac512bee68fb9c308b3e8ccebcd0694f7afe8c102e6cdc4a3ef01d794f5e2a970da998ef7339daea9d91edeb5b2cf0a9fbcbbc509c8c4c893098ca684d3039896edb103848cd6f101e8ee80f76fa992993b8bb4e521a2809167001101b80187dab1629cf92894ad09000601b8010af9f503001101b801ad01001a01b801e401000602f301b92a9d09861f84ae9be9f112cfb5aaa5f708bbafc1e2d9069abcb8e1fd02e98feba0f301d8d6a6e0c571bfbefbdb33cbb3f2b51efa85c4d30aa8d796f109d19192870994bcbcc7039b85dbad0386e9beed51000601bb018d98f503001a01bb01d4ad629cf928b8b908000701bb0183e102001101bb01b901001a01bb01cf01000502f301cd02000dbb2a9f09861f88fd8df9e312d297eee2d508bcd0d5a19b069bb2cfcbc702e9c5c78b8901d8f6c4a09f71d0aff8c133d38a93ef1efed2f2a90aaa9bd0e309d2c8c9850995eaf0c5039bc2edd70387a3d09701b1a29eaf709defaf5e00090a8e018edf02000e0a8e0188e8d7629cf928bebb09000701b80185b302001101b801bb01001a01b801cc01000605f501c52aa909861fa087c8c99d12e084c592ab08c2f6b6d9e506a081c1dbb902ebd2929df701da97d7dee172a4e4e8bf33f9b9bb911f95d5d6d70ab1f1f29d09d9dddbfb099cd2f4bb039df4c9a90389c6a6e901b1b1faed70f19fd13b90d3cf5e000501bb019096e703000d01bb0189cea9629cf928dcc509000701bb018dcd02001101bb01c501001a01bb01bb0101000011af02000dcd2ab109861fb2c39188e512eb8ed785a308c7fb84d3ed06a3da9d81e102eda981c6cf01db98cdddc972e8a8dbd7349892c0f91fa88b8daf0ab883d9e509dfbbb7f309a28cc4b3039fe992d1038baeec9101b29ae3b571b3f9b93bb3cbe768000501b90199dabf03000e01b9019fd1629cf928f4cd08000701b901949502000f01b901220dcd03001a01b901ae010200000107008111a502000dd32ab7098612f3b6a4bbbd08cbdebf8fb306a6bce1bebf02eeca95859101dbf9a69cd7739afbd28934af95a5a71fb5f396b10abcd187bb09e3e1dced09a697e0ad03a1a0c9cf038cdda08f01b2e9b1eb71e5fce73bcde5f966000501c901a0eda103000d01c9018adccf629cf92986d309000701c901998b02001101c901d301001a01c901a4010200000609031b031e41140b0d04020c12000708d901119b02000dd92abd098612fbddf1f1d708cfc1f9caf906a99fa5fb9d02efeba8c3d301dcd9fedbe573cdcec8bb34c69889d51fc3db9fb30ac19eb59109e88881e709aaa2fca703a2d880cd038e8bd48d01b3b880a1729880953be8808b5d000501b201a8808303000e01b20199cd629cf92998d908000701b2019e8102001101b201d901001a01b2019a01000602e701df2ac30986138485bfa7f108d3a5b486bf06ac81eab7fb02f18cbc829501ddbad79af37480a1beed34dd9aee831fd1c3a8b50ac5ebe2e709ecaea6e109aeae98a103a48fb7cb038fba888b01b486ced772ca83c33c829a5700060a8a01af92e503000d01b5018bd6cb629cf929aadf09000701b501a2f702001101b501df01001901b5011191020005049901f702000df12ad50986139cfca7cabf08decfe3b99106b4a9b7ee9502f4eff6bddb01dfdce0d89d75989aa28335a2a39b8d1ffafbc3bb0ad3d3ebe909f9a195cf09bacfec8f03a8b5dcc50393c5a48501b5f2b9f973e08dcd3cd0e8d35c000501b201c4cb8b03000e01b2018dc5629cf929e0f108000701b201b1d902001101b201f101001a01b201f60100050a8a010df72adb098613a5a3f580d908e2b39df4d706b78bfcaaf302f69189fc9d01e0bdb997ab75caed98b535b9a5ffbb2088e3ccbd0ad8a199bf09fdc7bac909bedb888903a9ed93c30394f3d88301b6c188af749290fb55000901b201cbdded03000e01b201cac3629cf929f2f708000701b201b6cf02001101b201f701001a01b201ed01000504bf010dfb2adf098613aae8fdfa9508e4f5c4f1db06b8f8a9fe8702f6fcc1d0c901e0fdf496df75eccf928135c8d2c2af2091fea7e90adbaa8da30a80b6a8c509c1b7f08503aae7b8970395e7fad701b6f5bcd374b3bdef55000901b501d0bfd903000d01b5018df397629cf929fefb09000701b501b9f302001101b501fb01001a01b501e701000505f101e502000dfd2ae1098613adcbc2b6f308e696d8b09d06b9eec0e7d102f7b29dbadf01e19e91d6b975fdc08ee735d0a8e3e92096cbd5bf0adceec7950a81eddfc309c2e6a48303aba4cac10396a28c8101b78fd6e574c494a958000901d801d2f0cf03000d01d8018e87c1629cf92a84fd09000701d801bbc502001001d8010dfd02001a01d801e4010200001b040306143f011f01200b0202020e0000001f13044e2a0b0a0403030a22000a05d2010e892aed098613be9adda3a708edddcda7a906bfb3c9e18d02f9f4c4b7e301e2dfc2d4d576e2e5fbcb35feaeacc520b29be7c30ae689a2c10a8abaa9b709cafcdbf703ae93b8bd0398fef3fd01b8acf3d175a89b8555000901b201e1969303000e01b20181bd629cf92aa98908000701b201c5b102001101b2018901001a01b201d301000601b201932af7098613cc87b3d2fd08f483aedff306c482bbf0ff02fc818fcad101e480d6939777b79aebc936a4ddd3e720c99ecbf10aeddfc3fb0a91cfbcad09d1e4dfed03b0c5948f039ba1cacf01b9aff6ab75fbcba73b8bb4e558000501b201ed8ae103000d01b2018fe78f629cf92ac7931ec99512abf30bcdcb068ed115000501b201b901000801b2019301001a01b201c501010000000e9f2b83098613dcd6cebfb108fbcaa3d6ff06c9c7c4eabb02fec3b6c7d501e5c28791b3789cc0d8ad36d2e39cc320e4eeddf50af6fa9fa70a9a9c86a109d9fb97e103b3b4828b039dfeb2cb01bacd939776dfd2833b92879d1aedf58b10fbb0a567000d01b50190e18b629cf92aeb9f1ec99512adfb0bd7b7068fa902e3df01d5d11b000801b5019f01001a01b501b50101000010ab02000ea72b8b098613e7e0e0b2a90980cef1d18706cda0a090e303809aa5f0ad01e6c2fd909b78e084cbc536f1bca2ab20f7a494cd0afd8c86ef0a9ff9e29909dfb4e7d903b5a8cbb3039fe6f7f301bbb5fbdf77a2abeb3bb3a3b51aedf58b1184f3fd08b8beb303eb90dd02a6d6eb0191b2b3629cf92b83a71ec99512b8a30bddff0692e102e3df01d6c96fe732e91ebf210ea70a9509d50983038101e701a5694d372321150f0b070503011310aa010201b8003d0101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block17 (.nil))
      24 2140 0xcc929ad09861d81eca4f08111b4a7afdce707f4eefeb5e905e6e2bac9cd02d1cfd4e7a301cac9b2f1956a8e88af8b309dd5a1851cf899c78309d2dded810980f18af708c895ddb70380a5d8fd02edb1f4bd01e6c9e8cb58000901d4019be7d703000801d40104fee9f102a6d6eb7fe1fd71b6db25e7c91ec99516d7df17000701d5019ee902000b01d501c901001a01d501b1010100001503062907181503181602040809010101011218000801d101a902000ccd29b109861d8b8a898fe511b9ecb8d6a307f7b1a5b2ed05e8cee89ce102d2bb8cbbcf01cb89edf0c96aafeaa8d730ad81e3f91d81b4a2af09d5e6e0e50983dff8f308caf2c5b303819ffdd102eea6979101e79398975a000901d101a6b0d303000901d10180b59503000601d1018ad171dae725f3cd1ec99516defb0e000701d1019fed02000b01d101cd01001a01d101a80102000015061b16021013250f1b010301020e1400080387019b02000cd329b709861d98f6dfbfbb11c294868cbd07fb94dfeeb305ebb1acd9bf02d3dc9ffa9101cbeac6afd76ae2bd9f8930c484c8a71d8f9cabb109dab48ebb0988869ded08cefde1ad0382d7b4cf02efd4cb8f01e8819fc95a000901b801b69e8d03000901b80182e68b03000601b801c7cf7290f92685d31ec99516e9e50e000801b801b301000b01b801d301001a01b8019a0100050f98010cd529b909861d9dc5d1cfad11c4f6cac99b07fcb5f3acf505eca7c3c38902d491fbe4a701cc8ae3efb16af3ae9bef30cbdae9e11d93e9d98709dbf8c8ad0989bdd4eb08d0ac95ab038394c6f902f08edcb901e8a5f7af57000901cf01bbc2cb03000901cf0183cb02000604f10180dbf972a2ff268bd51ec99516edb30f000701cf01a1f502000b01cf01d501001a01cf01950101000004122c1e060f0f1b1802070111000807f001138902000cdb29bf09861dabb2a7ff8311cd9e97ffb5088099ade8bb05ef8a87ffe702d5b38fa2e901ccebbcaebf6ba68192a130e2ddce8f1da1d1e28909e0c5f683098de3f9e508d4b7b1a50384cbfdf702f1bd90b701e993fee15b000901e601cbb08503000901e60185fcd303000601e60198f772d991269ddb1ec99516f89d0e000701e601a3bb02000b01e601db01001901e60113880102000021010614110601182a1e0d0506010e0000000b070701041805131816022d031201020202122b000a0689010ce529c909861dc2bce2cebd11db8aeeaf8b0886bf8fa18505f3d8fa8fd902d7bfdab5d701ce8ccfed816bfab6829f31898cf5b11db8d4c6b709e89c97bd0994f98cdb08db9fb59b0386fdd9c902f3dfe78901eacbb5df7ecfa7fd5b000508f601e5e6bb03000801bc010589f8ed04000501bc0181fec973b3af26bbe51ec995178aa30f000701b901a68502000901b901220ce503001a01b901f101000902ee010cf929dd09861df0d1d7edb111f6e49b8eb708938ad2929905fcf6deafbd02dbd8f0dbb301d0cef6ea856da39fe29b31d5ebc3f51de6da8f9309f7c8dab109a3a3b2c708e8efbd87038be190ed02f8a594ad01e1e38c9b6bf7cab55b000501b501a0b8cd03001101b50183c9ed5799ff26f7f917aeaf0c000701b501ab9902000b01b501f901001a01b501c701000504cd010cff29e309861dfebeae9d8711ff8be8c4d10896ee8ccddf05ffd9a2ec9b02dcfa8499f501d1afcfa9936dd5f2d8cd31eceea8a31df4c2989509fc96888709a7c9d7c108ecfad981038d98c7eb02f9d3c8ab01e2cbdecd6ca9cde35b000501b901afb28b03001201b90186eb5799ff2789ff17b9990b000701b901acdf02000a01b9010cff02001a01b901bb0101000001070081000d8329e709861e87dc92bceb1284d0f1be8d0899b0b3cae30681c5d0bfaf02dde5bbeea101d1f08aa8c76df7d4d29931fc9aeb971dfddcf3c109ff9efbeb09aab8c5bd08efd7c0fd038e92ecbf02fac7eaff01e391c0996ccafad765000501df01b9addf03001201df01afbf5799ff27968317c0b50b000701df01ade302000b01df018301001a01df01b3010005039401131643041b100802030707010301011000000014281718110101062708070d0c20000a05e1010d8529e909861e8cab84ccdd1287b3b5faeb089ad1c789a50682bbe7a8f902de9b97d8b701d290a7e8a16e88c5ceff3283f18cd11e82aaa1970a80e3b5dd09abeffcbb08f185f4fb038ecffee902fb81fca901e3b4b0ff6cdbd1915b000501b501beabc903001101b50184c3e95799ff279c8517c4830c000701b501aea502000b01b5018501001a01b501af01010000000d9d2a8109861ec3ddde8bb512a8d1ebd3d308a9dfb0f7bd068dc5f99bf102e39fe5d2bf01d59389e4d96fd391a8c732dffc9e891eb9cac59f0a9398ecb509bd8990a30981b2e4e30394addae10380bbcca101e6d6fac76ea3dec93b8bb4e520fa91c169001201b801b7e15799ff27e49d17efab0b000701b801b4bd02000b01b8019d01001901b80112810101000011fb02000da12a8509861eccfbc2ab9912ae96f4cd8f08aca1d7f4c1068fb2a6ef8502e48b9da6eb01d5d3c4e48d6ff4f3a29332efa8e0fd1ec2e5a0cb0a96a1e09909bff7fe9f09848fccdf0395a7ffb50381afeef501e79cdc936ec58bbd65000501b801848d9503001201b801e0b55799ff27f0a117f6c70b000701b801b5c102000b01b801a101001a01b801fa0102000011f702000da32a8709861ed1cab4bb8b12b0f9b989ed08adc2ebb3830690a8bdd8cf02e4c0f9918101d5f3e2a3e77085e49ef932f6ff82b71ec7b2cea10a97e69a8b09c1afb59d0985be80dd0395e591df0381ea809f01e7bfccf96ed5e1f73b8bb4e521898aff108edfed08b8beb303eb90dd02a6d6eb0186f4df5799ff27f6a317fa950cbac9068ed103b68301d5b96fe732e91ebf210da30a9509d50983038101e701a5694d372321150f0b070503011311f6010201bb002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block18 (.nil))
      26 2105 0xc2e43161a01030f030201010c00000001190116020b0d4830181817011d000c09ac010b28df09861bcde7c284a310c8a4c19c950beabed3948f07c3e286afdb05c2e1c0b48702c1a0d7bac901c0e0b4bcdf64fbd2ac812df2b188af1bc4d0d1e90996f09ba308c8ffaac5089383f28502edd58e9702dbd6d0d701dbb388c163dd83ef60000501da019f81a503000901da01dfedf302a6d6eb79c9976bf6f123fcfb1ec99515cafd16000701da01a2d102000501da013be71ebf230bfb07001901da01158501010000071003231f1c0101130419021613000507d80106068001000014e102000c8728eb09861be9c0eee3cf10d8f3dc88c90bf6ae8af3eb07cba8fba6e705c8a6c9adc302c3e2feb7cd01c2a1e5bafb65e0f898e52ea0b6d18b1be0a0e3ed09a08af6cf08d1cbf4b9089b9aa9f902f0c3fc9302deb3b8d301dd8f97a563000901bd01c0ae02000a0f9901e4cfdf02a6d6eb7ac3936ce39524a1871ec99515e0d116000701bd01a5f502000601bd01a31ebf230c8706001a01bd01e00100050f99010c8d28f109861bf7adc593a510e19ba9bee30bfca5e6e3d907cf8cb5e2ad05cb898deaa102c58491f68f01c382bdfa896693cb8f972eb7b9b5b91bee88ecef09a4d8a4a508d5f299b3089fa5c5f302f1fbb39102dfe1ecd101ddfd9ed75d000901bd01d184d303000901bd01e780d503000501bd0180916d99a724b38d1ec99515ebbb0e000701bd01a7c702000601bd01c11ebf230c8d06001a01bd01cf01010000000c9128f509861c80cba9b38910e6e0b2b89f0c80a0a483cd07d1cedcdfb105ccf5bbbdb502c5efc9cabb01c3c2f8f9bd66b5ad88e32ec6e5f8ad1bf7a3c89b09a7e1988908d8e187af08a282adef02f2f5d7e502e0d68fa501dec6cea363000901c001dc93cf03000901c001e8cbf903000501c001a8e56dbdb324bf911ec99515f2d70e000701c001a8d302000601c001d51ebf230c9106001a01c001c30101000014b302000c9728fb09861c8eb7ffe2df10ef87ffeeb90c8697fff3bb07d5b2979af705cfd7fffa9302c790dd88fd01c4a3d1b8cb66e7ffff952edde8dcdb1c858bd19d09acaec5df08dd87aca908a68dc9e902f4ad8ee302e284c3a301dfb4d5d566000909a501ecea8903000901c401eafcef02a6d6eb7be5e36df3c524d1971ec99515fdc116000701c401aaa502000501c4013cf31ebf230c9707001a01c401b201000807e701149d02000c9f298309861ca0f3c8a2a710fa9291e1b10c8e8cfab3a307dab6e594ff05d3b0dba0bb02c8e7ccb1d501c5a4c7b7b367abc3f2ad2efcc1e2c31c97c187f509b2c0ada708e2e588a108abc799e102f6a1d88b02e3ed88cb01e0c7b4ed61000901d50183888103000901d501ee93b703000501d501b78b6ebbdd24e99f1ec995168bf90e000701d501acbd02000601d5019b1ebf230c9f06001a01d5019c010200001022121e0a0e12060f09080b05010e14000a098a010ca3298709861caa91acc28b10ffd79adaed0c9287b7d39707dcf98c928305d59d88f3cf02c9d384868101c5e582b6e767cda5ebf92f8beea5b71ca0dbe3a109b5c9a18b08e5d3f69d08aea481dd02f79bfcdf02e4e1ab9f01e190e4b95d000901da018e96fd03000901da01efdedb02a6d6eb7cdfdf6edfe924f5a31ec99516939516000701da01adc902000601da01af1ebf230ca306001901da011491010100000c08050a012901160217010629010f0405011219000707b10113fd02000cab298f09861cbcccf581d3118ae1accde50c99fcb292ff07e1fdda8c8b05d8f5e499f702cba9f3aed901c6e5f8b5cf6890e9df912faac7ab9f1cb39199f909bbdb88d308ebb1d29508b3ddd1d502f990c68702e6c9f0c701e2a3c3d161000901ba01a4b4f503000901ba01f2f5a303000501ba01b1876fa881258dab1ec99516a1cd0e000701ba01afe102000601ba01d71ebf230cab06001a01ba01fc01000501ba01f302000caf299309861cc5ead9a1b71190a6b5c7a107e4c081898f05dae291ed8b02cc95ab838501c7a6b3b58368b2cbd8dd2fb9f3ee931cbcabf5a509bee3fcb708eea0c09108b6bab9d102fa8aeadb02e7be939b01e2ecf39d5a000801ba0122afc3f104000901ba01f4c0c702a6d6eb7dd9db6fcc8d2599af1ec99516a8e916000701ba01b0ed02000501ba013deb1ebf220caf07001a01ba01f201000502f801cf02000cbd29a109861ce692f890d511a3d894f0b307eda889bedd05e19db1d09102cf8dadea9f01c98881f2f969a8e2c2a72fefcfd8a91cdcc9b4ff09c9c391d508f8a4c18308bfffa5c302fdb6eb8102ead58cc101e4edd9e75a000801be0120fc8ce304000901be01fa888502a6d6eb7ee88170cab725c3bd1ec99516c28b16000701be01b4d702000601be01b11ebf220cbd06001a01be01ce010200000107008113c502000cc129a509861cefb0dcb0b911a99d9de9ef07efeab0bbe105e389dfa3a502cff8e5becb01c9c8bcf2ad69cac4bbf32ffefc9b9d1ce5e490ab09cccc85b908fb93aeff08c2dc8dbf02feb18fd502ebc9af9501e5b789b364000901ba0186d5df03000901ba01fbd3a903000501ba0190d570eec325cfc11ec99516c9a70e000701ba01b5e302000601ba01c51ebf220cc106001a01ba01c40102000013b702000cc729ab09861cfd9db2e08f11b1c4eba08907f3cdeaf7a705e5eca3e08302d199f8fd8d01caa995b1bb69fd97b2a53095feffcb1cf3cc99ad09d199b38f08ffb9d3f908c6e7a9b902ffe8c6d302ecf7e39301e6a590e57ecfa7fd3b8bb4e52196c399108edfed08b8beb304fe849f02a6d6eb7fcdd371a4d525e1c71ec99516d4910cbac9068ed103b7b501d5b96fe73ee31ebf220cc70a9509d50983038101e701a5694d372321150f0b070503011313b6010201bd00310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block19 (.nil))
      20 1815 0x609170208760e0a02010a0b000a059701d502000bbf28a309861ac3a8e2a7c70ff598bafe910baf91bcb5c3079dffbddc9f05a78893d4db03e585e9bcc102b4d594c9b502a383bfa4a701b999bfc5d30184a4bfd6a96181958c8d2c8c959ce31ababff7d508e8ead2c7089e80b98107ea93dac102dfaae8ab02ce86c8eb01d2e6becd7ecfa7fd46a294ef1ff8a0e11394fa8709c5d69904c884d702cd97c174e7ab6f87eb22c8bf1ec99514ded9019d000701cc01929d02000601cc01bb1ebf260bbf06001a01cc01d40102000016af02000bc928ad09861adab39cf78110838591ade70bb983d5c5a507a4a59f94e905abd785e4cd03e8abf1ecb702b6e1dfdca302a580ddf4a101babad3849561d5c9fc8b2cb2c4c4851ad1c2dc8308f0c0f48108a595cbf707f0fbdeb702e1dcc3fd02d0a99fbd01d49df5cb60bc92c576000501e10194869703000a01e10180f102000501e101ccfd68b3db22e6c91ec99514f0df0e000701e10194fb02000601e101ed1ebf250bc906001a01e101ae010200000a09041905130408041b05173112000d05ca01cb28af09861adf828f86f31085e7d5eac50bbb80f4959f07a5c6b2d3ab05accd9cce9703e980a6dcb502b797bbc6b902a5b3b0ead301badaf0c3ef61e6baf8f12cba9ae5bf1ad69089d908f285adf308a6cd82f507f2aa92b502e299d6a702d0e3b0e701d4c2cdb160cce8ff6c000501e40199cdd503000901e401cce6c302a6d6eb75e1a768c5e122eccb1ec99514f4ad16000701e40195c102000501e40139f71ebf250bcb07001a01e401a7010100000a100c101206120618152c040312000b03e901169902000bcf28b309861ae89ff3a6d7108bacdee4810bbefbb1b59307a888d9d0af05aeb9caa1ab03eaa990bcb102b882f39ae502a698d6d7b701bb9babc3a362889cf2bd2cc9c7a8b31adfaae58508f58ea1d708a9bbf0f107f586fab102e393fafb02d1d7d3bb01d58bfcfd60ee95f371000501f101a4dcd103000901f101ceb1e703000501f10189fb68e9ed22f8cf1ec99514fbc90e000701f10196cd02000601f1018b1ebf250bcf06001a01f1019801020000121d0f1805020201062a0c010b12000512010e090126080521031809181701010e0f000f03e401d128b509861aeceee5b6c9108e8fa3a0df0bc0f8d0858d07a9a9ed8ef105afafe18af503eafdc5acaf02b8b8cf84fb01bbbbc982fd62998defa32cd19dc9ed1ae3f892db08f6d2dbc908aaf3a7ef07f6b5aeaf02e3d18da502d291e4e501d5b0d4e360feecad66000501ef01aaa48f03000901ef01cf97b903000501ef019ea568fbf322fed11ec99514ff970e000701ef01979302000601ef01951ebf240bd106001a01ef019101010000040d051a0611012f01062503050b040710000000360f0317180126090118032904010e28000a06d2010bd528b909861af68cc9d6ad1093d4ac9a9b0bc4f38da58107abec948bf505b19c8ede8903eca6af8cab02b9a486d9a701bbfc8482b162baefe8ef2ce0ca8ce11aed92ee8708f9dbcfad08ade295eb07f99296ab02e4cbb1f902d38687b901d5fa84af61a099a167000501f501b5b38b03000901f501d0e2dd02a6d6eb76c6f9699fff238ad51ec9951586b316000701f501989f02000601f501a91ebf240bd506001901f501168301010000150d0608051f2f0110081808050902011000000003010413052a660c0306010203300e08102b0007039c01010700810000000bdb28bf09861b83f9a08683109bfbf9d0b50bcaeae994ef07afcfcec7bb05b3fed39ae703eea3cddca502bac59a97e901bcdcdcc1bf62edc2dfa12cf7ccf18f1afafaf78908fea8fd8308b288bae507fd9db2a502e682e8f702d4b4bbb701d6e88be161d29ccf6e000501bd01c689c503000901bd01d393d303000501bd0183f769d691239cdb1ec99515919d0e000701bd0199f102000501bd013ac71ebf240bdb07001a01bd01ed01010000000be728cb09861b9fd2cce5af10accb94bce90bd6daa0f4cb07b796c3bec705b9c3dc94a302bd87c194ed01be9e8dbfdb63d2e8cc852da5d2b9eb1b96cb898d0987c3d8af08bad584d90885b3ea9902e8f1d6f302d791a3b301d8c49ac562b6a3ab3b8bb4e520e7b6b96f000901d601d7f5bf02a6d6eb77fdf36ac2b523c0e71ec99515a6f116000701d6019d9502000601d601831ebf230be706001a01d601c50101000023011611081712071120020c05060e14000701c501159f02000bf328d709861bbbabf9c4db10bd9aafa99d0be2c9d8d4a707beddb8b5d305bf88e58ddf02bfc9e891f101bfdfbebdf764b88eb8e92dd3d882c71bb29b9b910990deb3db08c3a1cecd088dcaa28d02ebe0c4ef02d9ee8baf01daa0a9a9639aaa873b8bb4e52188e3ad108edfed08b8beb304dcd7ab02a6d6eb78f7ef6baed923e4f31ec99515bcc50cbac9068ed103a0b901d5b96fe73bbf1ebf230bf30a9509d50983038101e701a5694d372321150f0b0705030113159e010201be00210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block20 (.nil))
      20 2979 0x107008118e9020008000601d80119b49b90baf90f9fa9f0a3af0af1e78786fd06f6fbe1caa118000601c00103d0cd82acff06000601ba010296e1b4ce9906000601b4017edae9af9705000501af013b90e4afcf05006501aa01270b8103001a03d701e8010cbd024c9cd1b1b0eb0b8127e50986058ab8d08be502a7d3f5ee8b01b1b2ad8eed5cf5e6efb32a9ea38fdd19abe1efeb08b9a0cff907f1ca90bf07bff58eff02d0c3b09502bffcafd501c9f59cf350000503e601a789d11ecbf8df12adc8b9099297a704afb5e902bf91ff6ff1956ab0d5218e811ec99513eee726000702ad0181a302000602ad01851ebf1f0b8106001a03e601b401040000070b080e0a0c65090802020505010e14000a0dec010602a90119d4c3afaa970fb2dbcfccc10affd3ddb6d306ffe3e9ffef18000602910103d59bf4bcf1060006028b010299c3f98af70600060285017ffbfcedd90500050280013bdbfec4a105001901fb01050aad010a01f601050aad010501f10101c1f1fefd0500060aad0191d4a787018abf91c77ecfa7fd5cd8c7b35890f3f350c9dfa143fcd6bf40d0d4ff3b8bb4e530c6e2ad2e9585ed2a9ab7ff1ef2ed911db0a6d139003101b901360b8f03001a03a601a3010d010304230c0904060109040c060c0610054cfdca8dfec50b8f27f309860590f3efeeeb02aacbf8d5a501b393fbcce35debfdd8fd2ad3fef9f319cbffafc508c3ffe59707fbce91b107c9b9faf102d3efb0bb02c393a8fb01cbf683bd7ecfa7fd43fcd6bf1ef2ed9112c4f4d7099de7c904b4fda702c2a7f170ffbb6bb7fb21b88f1ec995148889018a000701ed01858d02000601ed01cb1ebf1f0b8f06001a0397019101030000220a25032d011a1609050801020213000806c5011891020004000601d90119dde193c9fb0fb8a0d8c5fd0b83ce9ad6c70782a690fcf318000601c10103d6c4de9ced06000601bb01029aa99ef7db06000601b5010180aa82b6b506000501af013bf1bceedd05006501aa01270b9303001a03ae0190010c8d024d99a3baddf10b9327f709860592e09dc1ff02abb7b0a9d101b3d4b6cc975e8ddfd2c92ae3abbce719d59a8af108c788d8fb07febcffad07cc96e2ed02d4e9d58f02c487cbcf01ccbfb3895000050284019591831efdfc8d12cbcabb09a190e504b6c8cb02c39bed71a88f6bdecf21c4931ec995148fa526000802840199010006028401df1ebf1f0b9306001a03ae0188010400006e08021402071217200210180d0c0e00000023011503181318010301181b09020a26000906db010107008100000007000601d90119e2b085d9ed0fbb839d82db0b85cbb9a6c10783c7a4bbb518000601c10103d799938ceb06000601bb01029adbf1ee8d06000601b5010180c1859ae306000501af013bfc9c83fb05006501aa012701001b01aa011887010c87024da790918dc70b9527f909860593d6b4abc902abed8c93e701b3f4d48bf15e9ed0cfaf2aeb81dea119d9e7b8c708c8cd92ed07fff4b6ab07cdc596eb02d5a6e7b902c4c1dcf901cce48aef51000503bf01a1aea51f83c3cb12cef5ad09a2e5b304b7ae9d02c3d5eb71bcb96bf1f921ca951ec9951492f3260007029b0186df020006029b01e91ebf1f0b95060019029b010c83010300002413031a1815141504060d0704010e15000806eb01f5020003000602870119ebcde9f9d10fc0c8a5fc970b89c5f6c6b5078689cbb8b90595c2e1fedd03d8c1fcece724000601e301029bc197daf106000601dd010180ef8ae3bf06000501d7013c91daaeb705001901d2010506eb010a01cd010506eb010501c80101c3a0b2fb05000606eb0192d7a9e1018bbbdba17ecfa7fd5dabf7d558e0979550c9dfa144b9e8e9418ae6a921003501a401310b9903001a039201f4010bfb024dc2e9bdecf30b9927fd098602acd8c3e89301b4b58f8ba55ec0b2c8fb2afaaea19519e38293f308cbd686d10882e3a4a707d0a1fee702d6a18c8d02c5b5ffcd01cdadbabb4a000501ee01b9e8e91f8ed2c712d5cb9109a68ecf04b8f9c102c4c9e771e58d6c98cd21d6991ec995149a8f26000701ee0187eb02000501ee0137fd1ebf1e0b9907001a039201fa010400000213063e05020102180b0d0e080101011016000a0ffc010601d90119f9bac0a9a70fc8eff3b2b10b8fbdd2b6a30789ed85f3ff0598a5a6bbbb03dabf9bbce124000601b501029cd990be8706000601af010181b49390c906000501a9013cb1f7ee9105006501a401270b9f03001a03d901d9010bf3024decafc0fbf50b9f2883098602adf9d7a6d501b595e7cab35ef385bfad2b91b185c319f0ea9cf508d0a3b4a7088789c9a107d4ad9ae102d7d8c38b02c6e4b3cb01ce9bc1ed7ecfa7fd44dec0cf1f9fa98112dfcbe709ab8cb904bbaab702c5f7e172a28b6cd2cb21e89f1ec99514a4f975000702b50189bd02000602b5019b1ebf1e0b9f06001a03e401ec010300001420111b150116041701060701050402150006160173011704011818060d02020130140401101100090cd40117b702000400060298011a8bf688e8ef0fd3fa85a5a90b97b2ccf68b078ef1d3ee87059bfe81e1e303dd90eefcd902afd0c6cfad029ea3dc97cf30000601e8010182909ea28106000501e2013cdcf4c38905001901dd010503b1010a01d8010506a8010501d30101c594c8c505000706a8018ee0df018cea8f9f08000506a801a0d4eb59cf95ab07000506a8018fb5d741dc989707003501af01310ba703001a038801b6010407130d030d050103010102032a0401010112054ea3e29abacd0ba7288b098601b696ddc99b5fb6c9b2c52bb08a8bab1a839fd3cd08d6b59bef088ce7a59907d9e6ead902d9cd8cb302c8ccf8f301cfaea18555000501d9018fb5d71fb5c6f912ecf7af09b1def104bec0ff02c7dfd972f3b36d9ff32280a71ec99514b3b126000701d9018bd502000601d901c31ebf1d0ba706001a02f701db0100050999010601de011a9593ed88d30fd9bf8e9ee50b9bad8a95ff0791b3faeb8b059deaafb4f703deb9d8dcd502b0bbfea3d9029f898284b330000601ae010182bea3eadd06000501a8013cf2b2edc505001901a3010502f7014c019e01280bab03001a03b801a5010bd5024ebfbbc799f90bab288f098601b6d798c8cf5fd8abac912bbfb6ce9f1a8cbaaef908d9be8fd3088fd6939507dcc3d2d502dac7b18702c9c19bc701cff7d0d144000503b801a7f09b1fc0d5f512f3cd9309b5888d04c08ca302c8d3d5739c876dc6c7228cab1ec99514bacd260007029a018ce1020006029a01d71ebf1d0bab06001a03b801d20103000000060006029f011a99e2df98c50fdca1d2dbc30b9daaa8e5f90792d58ea9cd059ee0c69ec103df8e8dccd302b0f1da8def029fbbd4fae530000601ef010182d5a6cf8b06000501e9013cfd9282e305001901e40106f6ab97eb05000a01df0102a7b987f905000501da0101c5fd9af701b1a29eaf0194ddaf95018db4eed57ecfa7fd5ed2d89959feddd950c9dfa145b48dbd41ff88fd3b8bb4e531c9e5872f91cfc72a9ab7ff1fc69db31dffc9f31ddfbcd1480031019e01370bad03001a02f5019d010bcf024ecda89dc9cf0bad2891098601b6f7b688a95fe99ca8f72bc78cefd91a9187dccf08db82c9c508918dca9307ddf286d302db84c3b102c9fbacf101d09ca8b744000501d701b48dbd1fc69db312f6f88509b6dcdb04c0f1f502c98dd373b0b16dd9f12292ad1ec99514be9b26000701d7018da702000601d701e11ebf1d0bad06001a02ea01ce010300001785020009000601d9011aa7cfb5c89b0fe4c9a091dd0ba3a284d5e70796b8c8e59305a1c38adb9f03e18bac9ccd02b292edccb102a0d3cdddfb01b7d88ec7b701839aaefc95609bef9fa93d9dafc2bd4600650193012701001b0193011784010bc9024ef6eea0d8d10bb3289709862bde8fd4871a9eefe5d108dfcff79b0895b3ef8d07e1fda2cd02dcbbfaaf02cba9e0ef01d18aafe97ecfa7fd45d8e5a31fd6f3ed1380f8db09bbdac504c3a2eb02cabbcd73edaf6e93ef22a4b31ec99514c9850cbac9068ed1038ef901d5b96fe738ff1ebf1b0bb30a9509d50983038101e701a5694d372321150f0b07050301130bc20104019700250101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block21 (.nil))
      21 2624 0x5030114051104020114030160182c060b030402020116000000090766020409081f13030a25000a1dba010601dd0117c8e3d490c306000601d7010a8cf3ed99af06000c01d10103aefbf9dde506000601cb010282caafb8a306000601c50175c4dbb0ed05000501c00136eceef4d505001901bb01050395014c01b6012801001b01b6011e8d010f8b0246daaafcb1c90a9b26ff09860e9288cc89f506b6e0ffd5fb04dbadc483a70292a0aac7a901a4c6ccddff5698e592e12796f3e5cf17c0f8d6c907eafdc7c307a8bf9ca506fab6b3e502b89589b702a8e7bbf701bba69fa15591b18f3eb7b58b1cb0bb851183bd8308bdbc9d0486f69302a884e567e4b762d6f71edb9b1ec99512b6dd08b09306929f02e5b101d6b76aa733871cff210a9b019d00190294010f860103040006078a011da9020004000602920117e4bd80efef060006028c010a98e3a4f98b06000c02860103b2f6b6fdd90600060280010284faa0fecf06000601fa0176ceec8b8105000501f50137ada9f48905001901f0010503dc010a01eb010503dc010501e60101b3dc95c501b1a29eaf018781d7df0180afc69f7ecfa7fd55f5b7eb51d8b8ab50c9dfa13f80e4d73bf487973b8bb4e52d80c7f52ae597b538003501b601340aa703001a03ac01a8010ed50247adb782cfcd0aa7278b09860ea2d7e6f6a906bea7f4cd8704e0f2ccfce30294e2d1c4ad01a687fddc9b56fe8affc527c4f9aeab17dcc8e8cd07f498a2ef07b18be6990782ccebd902bb83f7b302abc4a3f301bd82ae8555f5b7eb3f80e4d71cd1e7f91197beaf08c7b7f1048bd7ff02aae0d968deb363caf31effa71ec99512ccb108b9ff0699bb02e8d501d8b36aa733c31cff210aa7019c001a03ac01d40104000014041501010102741a3b0b030c12000910a2011d99020004000601e20117e98bf2ffe106000601dc010a9ae0c3c98506000c01d60103b3caebedd706000601d0010285acf3f58106000601ca0176e5eeefaf05000501c50137b88989a705001901c0010503af010a01bb010503af014201b6012901001b01b6011d98010ecf0247bba3d8ffa30aa9278d09860ea5baabb38706bfc9888bc904e1e8e3e6ad029598adaec301a6a89b9bf5578efbfcab27cccfcfe517e19696a307f5dcdce107b2c39d970783fb9fd702bbc189dd02abfeb59d01bda785eb56868ea53f8d81f91cd7afb7119ae9a108c98cbf048cbdd102ab9ad768f2dd63de9d1f85a91ec99512cfff08bbd1069ad502e99b01d8dd6aa733cd1cff210aa9019d001a03b401cc01040000060c0b013004171801180d010a010e14000509010107008104000506b3010601e70117f6f8c9afb706000601e1010aa0d89fb8f306000c01db0103b5c88abdd106000601d5010286c4ecd89706000601cf0177aaf79cb905000501ca0137d8a6c98105001901c5010506b9010a01c00102a7b987f905000501bb0101b4e7d8dd05003d01b6012a01001b01b6011ce9010eb70247e4e9dc8ea50aaf279309860eade1f8e9a106c3acc2c78f04e4cba8a38b0296b9c0ed8501a788f3db8357c1cef2dd27e3d2b49317eefe9fa507faaa8ab707b6e9c291078886bbd102bcf8c0db02adace99b01be958d9d7ecfa7fd3fb1d9df1ce885f111a4e9f708ce8aa9048eeec702acc8d169afdb64989b1f97af1ec99512dae908c0c7068ed102eaed01d5b96aa733eb1cff210aaf019d001901d6010eb4010300001afb02000a000601d80118c5b5ddbdc90edced84f1df0ac2a9a8888d12000c01c60103c0e38dadaf06000601c001028da1eeb4e906000601ba017ab2a6c6c705000501b501398ef8b1ff05006501b001270ad103001a03a301fa010dc50249d0a198b8db0ad127b5098606d8e08dedf104f4a4aca5f5029dcad9f9fb01abace995fd59e0cfbca328e68ceced18bda1a7db0894b5e2c907cf97e8ef079f9bafaf02c587f8a502b5898fe501c384e1e356000501f30181cba11dc6c58f11ddc38908eaa8d7049caeb902b4a2af6c89a566e0e51ffdd11ec9951398970cbac906b2dd02f49301dfa56fe735951cff200ad13b001a03a301bd010400001a08100a1503140301171d140d0504031016000806ba01d5020003000601dd0118d3a2b3ed9f0ee594d2a7f90ac8a183f7fb12000c01cb0103c2e0abfda906000601c501028eb9e797ff06000601bf017af7aef3d105000501ba0139af95f1d905001901b5010506ba014c01b001280ad703001a038301d4010dad0249f9e79bc7dd0ad727bb098606dcc3c8a9b704f786f0e2d3029eebedb8bd01ac8dc1d58b5a93a2b2d528fd8fd19b18cb89b0dd089983909f07d3be8de907a3a6cba902c6bfafa302b6b7c3e301c3f2e99556000501d301a6a3871dd79bc911e7c3df08efa6c1049edfaf02b5d0a96cc6a3679ae3208fd71ec99513a3810cbac906b6ab02f5e501e0a36fe735b31cff200ad73b001a038301aa01000509d2010601d80118e18f8a9cf50eedbc9fde930ace98dfe7e912000c01c60103c4ddcacda306000601c001028fd1dffb9506000601ba017bbcb7a0db05000501b50139cfb3b1b305006501b001270add03001a03b701af010d9d024aa3ad9ed6df0add27c1098606e0a782e4fd04f9e9b59fb102a08d80f6ff01acee9a94995ac5f5a987299492b5c918d8f1b9df089dd0bdf507d7e4b2e307a7b1e7a302c7f6e6a102b7e5f7e101c4e0f0c7560005028701cafaed1de7f28311f1c4b508f4a4ab04a190a502b6fea36d83a167d4e120a1dd1ec99513adeb26000705a501f7b702000505a50135d11cff200add07001a03b7019701030000140202090f04062519160f0c0c12000516010e091707120104141107141e120301011011000906aa011a81020004000601dd0118f3cad2dcbd0ef8c6b1d18b0ad68ddaa7d112000c01cb0103c7af9e8d9b06000601c50102919cabd4dd06000601bf017c98c2b29305000501ba0139fab086ab05001901b50106f6ab97eb05004c01b0012801001b01b0011a80010d83024adadff895b70ae527c9098606e5abd0df8504fdc290c5d902a1e3f09fd701adef9093815b89b99c9f29b2ebbbb118eba6f0b708a3e2a5bd07ddc28edb07acebb79b02c9ebafc902b9cebd8901c5f3cfdf7ecfa7fd41fbeff51dfe8ffb11feeffd08faf6e304a4a6ed02b8e69b6dd4c968a28920b9e51ec99513bca30cbac906bee102f9cf01e2c96fe735f91ebf200ae50197001901ee010d8001040000461a1502011606141107170107020f0110170007038501199d020004000601d801199d90d5ebbf0f91bd99f3d90ae7f4edf79b06f0d68091d718000601c00103cda6f9fd8906000601ba010294e495fe9f06000601b4017de7dbb9b105000501af013adb88c5b905006501aa012701001b01aa01199c010cd3024bd7b281c2bd0af727db09860585e9ddfbf302a5c7aadb9d01b09199d0ab5ca1b1ffb529f7f3e8bb1994df8bbd08b1caaebf07eab4fdc907b98d8b8902ce91d4c302bdd9d98301c8bde5f57ecfa7fd42e9f7a71eb093a9129cf1ff0989f0a104abb9cf02bcf0896f8bc369d08320eff71ec99513dce10cbac9068ed102fec501d5b96fe736d31ebf1f0af70a9509d50983038101e701a5694d372321150f0b07050301130cce010401ae00230101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0x10d70216070d11311105011801250209010e1200052c01c90100050601b90100050601ad010005060199020100001087020c1f12041819011702250606140005560110810200050601fb0100051e01f9020601042a0601830108330907060c050ff71300055501f50100050601f30100050601e70100050601d90100050601d30100051a01cb0203032c011801093e0d040b010c050200000fb9020100000fb70211071818040c040d0806011817011301040112050fb5020300000fa702013a00430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block23 (.nil))
      36 250 0x12cb020503040201100f050c18304503301603100512c91700052101bf0201000012b7020a071f181c1003012b03021005010102100512b50203000012b3020317051829031c0e0604040906060e0502000012853800050601fd0100050601f90100050601e70100050601d30100050601cf0100051d01bf021b2107111101032e010412070c0511bd1200051d01b10201000011a70214030712161a1810231401010c0511a518000519019d0203192c1204040210081706040d030e05119b0203000011951a00050601f90100050601ef0201000010eb020e0401010a26186410030117250d0e0510e90203000010e702012200450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block24 (.nil))
      36 321 0x1589021509050104141719080d0101310c010103040301140502000014e502130104181a2708171005051204030e0514e3022608100a170114041817110807060b01100514e10205000014d34c00050601c70100050601b70201000014a102092e03270603182a020103010c05149f1800051901950202041e26130c0314011d0a0705010e05149302030000148102171c2d22110c010305040a0513fd2900052701f50100050601d30100052101c9020d041b14041404750201110715030e0b100513c71600052301bb0100050601b50100053801ab021e32181507042f09060303010c0513a91200051b019d021c061e14140411030404270809020a011005139b02030000139902010000138b02091b2501090f151b0c0c020e08010e0513890203000012f50211151e2f11081a0a0103060101010e05024d00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block25 (.nil))
      36 451 0x18ef02231801181613040a0c0401240c010e0518ed1500051501a90249060210070f023315010a0518a510000517019702080a1813042e021d041d0a020c05189102030000188d02080404021501190f0a150316170f060303011205188b021e1104022e0d0507021a0b0902013e000502aa0117fb021d0301031001303303190d0506010e0517f51500051901df02151f070e091002111c0224090e00052d01dd0203000017bd02150e0f0a130401121b19021a12050e0517b90205021a120702060182062a041604010e0517b70205000017ab3400050601a30201000017890700051f01d902021c010612185f0f2d0c01020a0d0e0516d71400052101b30201000016ad021102030e1d06011812060f0122140201100516a91c000517019d02060b251a11062908021202030c05169b020300001697020101051202181848290204010c1e180710051695021f052f19071001171306020a0101030810050400001687021f122f0712250604030301010c0502000015f302070b032002186e09311206010c0515f10202081430060e0304290a020b010b0e0504000015c90201000015a30208100230141718051701030b03080e05159f0203019b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1301,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0x10d702064f040e040101200f0a020902010101101400052c01c90100050601b90100050601ad010005060199020100001087020228251817070f03080107090c0502000010811b00050601fb0100051f01f90214042d020129041b0408080409100e050ff71400056301f50100050601f30100050601e70100050601d90100050601d30100052201cd0202050601181408141601190b080e02050601010114050200000fb9020100000fb7020c01050708030904171911050101181404040d030201010118050fb5020300000fa702014800430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1301,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block27 (.nil))
      36 248 0x12cb0213012f010c1f04012d0302020c090e0512c91500052101bf0201000012b7020e07050228080c100f042c050a0d0101100512b50203000012b3021c042902052b01181a02050703060e0502000012853800050601fd0100050601f90100050601e70100050601d30100050601cf0100052101bf020b0d3011110a020101300b0801020102100511bd1600051f01b10201000011a7020b190b022a0612050133090804010e0511a51a000517019d022c18140407113603060702010c05119b0203000011951800050601f90100050601f10201000010eb020c030d59071401031c150a0510e90203000010e702011e00450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1301,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block28 (.nil))
      36 344 0x15890216105901180c0b030701020408010e0502000014e502080216190104081d0730020e07020e0514e302010402141b081104080b1306180907070101120514e10205000014d34800050601c90100050601b70201000014a102190104020e08190c1e07301602010e05149f1a00051b0197022408061404071111043303090407010110051493020300001481020b020a020c17251719170109010c0102100513fd3100051901f7020c2b010e090e200201182a0501010e0513f51400052101d30100052101c902040d1d19011813040118040a0a041302100513c71600052501bb0100050601b50100053401ad02160402130302181817012316010f0e0513a914000515019f0223091b300f02200603100a05139b02030000139902010000138b02061e062c0418072801030d0206010e0513890203000012f5020d0105011105021a741802180f0910091005024900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1301,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block29 (.nil))
      36 482 0x18ef020e040e17310c091407180a0701020203100518ed1700051901a90217170d2511021b140f01060602010e0518a5140005170197021e0d0d0e3919180204030f010c05189102030000188d020516030b05781f250e1204010c05188b020e0b01022336060127090207010d0101100504000017fb0214050e361f1206020701070502010e0517f55400051b01df020c0218070d0406120c0933020e020502100517dd0203000017bd021f0d05371601181903030a0104010201100517b902100b0116020d0a1504110b111d070c04100517b70205000017ab4c00050601a302010000178b020c1b1f2c121d0f06020101010c0517891800051901db0202020403181118067516200808070e0516d71400051d01b50201000016ad02171b100811190501122313010c0516a91800051d019d020d02020318081048481811070208040901011205169b020300001697020c2b30020306130f21020a0516950212090401111906161303030b0e1802070108060114050400001689020701031b41070216440418281711020f100502000015f302151b080f04010a0e1104331602010e0515f1027303020b2518120501131c01030601070107120504000015cb0201000015a3020c1206101605050c1d3309100c05159f020301a700450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block22 (.cons rankEight1155Head1237component_11Block26 (.nil)))
      21 1316 0x709d00101ee99be85bde14fb394d794cb4a91b9e6e6dd1300060b890118db93a2a29f06000709b101e9f1fafaf906ded6dae6b704f8d0d3d3d3029fc7c8f7bd01acc4c5ae8b1d000509c801298a9cda9b05000509cd01089bd2c59f05000509c8010509d2010501d4014209d2012601001c09d201b9010100001e9702000a9b26ff098601eef78ac7f3fd4fd2ae97fbff4aaecacac48946daaafcb1c918e4ee98ec8317c8e3d490c30eefdbdbdab506e1a9d89dbb04fac99ec8e702a0b8c889e901ad88ab9fbf5698e592e1299aaeef8f17c0f8d6c9089eefe38307eafdc7c302b89589b770000601d101bba69fa15591b18f3eb7b58b1cb0bb851183bd8308bdbc9d0486f69302a884e567e4b762d6f71edb9b1ec99512b6dd08b09306929f02e5b101d6b76aa733871cff260a9b44001a07fe019601020000000aa7278b098601f18ff08f96d150affadab29b4b85fcf5dc8d47adb782cfcd1981fefcc9af17e4bd80efef0f8198fdf8e906e9a2d0c2c70580b2ffa8a302a38bc5c0ed01aed3dcf3db56fe8affc529cae5adeb17dcc8e8cd08a8c7bcaf07f498a2ef02bb83f7b36d000701d10182ae8555f5b7eb3f80e4d71cd1e7f91197beaf08c7b7f1048bd7ff02aae0d968deb363caf31effa71ec99512ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa743001a01d101b101000601d101a9278d098601f1bed6b0b1df50bfc7bae5f54b94c5a7cae347bba3d8ffa31986ecb7eea117e98bf2ffe10f848deea8c706eacc8f9e890581afa4e2ed02a3c4858a8301aef5cfecb5578efbfcab29d2eeb8a517e19696a308aa968ba107f5dcdce102bbc189dd66000601d101bda785eb56868ea53f8d81f91cd7afb7119ae9a108c98cbf048cbdd102ab9ad768f2dd63de9d1f85a91ec99512cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa944001901d1011da101010000000aaf2793098601f2cb8994838950eeaddc81834bc09ebd96e547e4e9dc8ea51995b4e9dcf717f6f8c9afb70f8cecbfb7e10a86fc91a9c10584a49592cb02a4edc3e5c501afdba8d6c357c1cef2dd29eb89d7d317eefe9fa508af81f7f707faaa8ab702bcf8c0db02b6ddd2b901be958d9d7ecfa7fd3fb1d9df1ce885f111a4e9f708ce8aa9048eeec702acc8d169afdb64989b1f97af1ec99512dae908c0c7068ed102eaed01d5b96aa733eb1cff260aaf01b80019038b011cf1010100001b810800052601db0210010106110601170102100601840c0e040c08050614051ad5020300001ab7020100001a87021d05021601090918071731020c04040310051a83021208080215021918300e170506010e051a810205000019a3021a0819191602040d1e010b0d0c01010307011205199d02036e001f0101071a011a0202020210221716030e071b020a01070512001400060390011eb1020004000601d80117bfc5eff0df06000601d2010a88f9aff9bb06000c01cc0103add38ffde906000601c6010281e589cbbf06000601c0017596d5e89105000501bb0136d7b0ca9905006501b6012701001b01b6011eb0010f9d0246bed1cfd29d0a9726fb09860e8cc3c390b906b49ed8d8f704d9c196b0930291b4f2f2fd01a48691decb55f78399952787c7a2db17b7ddfb9d07e7f4d3df07a5d0aea906f7d9cbe902b79ae4e302a7f399a301badcefd554f0849b3e9efac71ca5ac8910fce79f08ba93810485aaef02a790e967bbe362b0a31ecf971ec99512afc108acef068feb02e4a501d5e36aa732f31cff210a970a9509d50983038101e701a5694d372321150f0b07050301130f98010401ba00050101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1833,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2072 0x107008110a102000eb72b97098609878ec4e5ab06d28290a8970382afc1ccb901e7e9a7adef79b794cef1379989afbf218f85cfd90b8581eff30aa7acb0f509eaa887c903b7e490a703a3b882c301bcbd99a377f8b2ff3bf5dbe55b000501dc01919902000e0fc501929ba761f6a52bb3b71ebd9112ccf30beb8f0699d102e2d301d8b91b000801dc01b701001a01dc01a00102000072010104062121201017070609020101100000001d250402130517160201140413050a090402122c000b08b901c52ba50986098ff391a2a106d8baeac3e50385a6b0b68b01e9ca9d86ed7aacfcf7b337ced087dd21af96b7eb0b8fdce7f90ab1acb8bf09f3ecf3bb03bb8ee89503a6cefbe901bdf4888978ece29d3cafed8f52000501ac01a1e9bb03000e01ac01a99561f6a52bddc51ebd9112def90bf6cd11000801ac018b01000801ac01c501001a01ac018f01000601ac01cb2bab09860993d58dbcaf06db9ca3bdab0386c784bee501eaaacfbfa37adfbbf6bd37e5c9e4b321bcf989850b94a8add70ab5d184f109f7f88fb503bcc5d6fb03a7fdafe701bec2b7c7799ed1f33cc8e25100060cbd01a8f9b503000d01ac0193e5fb61f6a52befcb1ebd9112e6d70bfbc312000701ac01dae502000801ac01cb01001a01ac0187010006048701cf2baf0986099696b5cde306dd87f48eaf0387b291efa101eaeaf18fc77b8190cb9937f4f0a29721c69094c10b97b086eb0ab8bee2bd09fad4f7b103bdbfcbbf03a8f1d2bb01bef6d79b79bff1d73cd9b0ad52000501af01add9b103000e01af018ebf61f6a52bfbcf1ebd9112ebeb0bfee711000801af01a101000801af01cf01001a01af018301010000108102000ed12bb109860997b789d6bd06ddfddcb6f10387e7d8c7bf01eb8b81f7d97b91faf5c737fcc3c18921cadbda9f0b98f3f3b50ab9f5d1a309fc83abaf03bdfcc5e103a9abe3e501bf90e78579d0c1c93ce1d7b35c000509e201b089af03000e01ac01a2e161f6a52c81d11ebd9112eeb50c80b911000801ac01bf01000801ac01d101001901ac01108002000605df01d52bb509860999f8b1e7f106dfe9ad87f50388d2e5f7fb01ebcba3c7fd7bb3cfcaa3388be9feed21d3f2e5db0b9bfbccc90abce3aeef09fee093ab03bef6baa503aaa086b901bfc586d974a081e14e000901ac01cddbd703000e01ac01cba561f6a52c8dd51ebd9112f3c90c83dd11000701ac01dbfb02000801ac01d501001a01ac01fb01000508b6010ed72bb70986099b9985f0cb06e0df95b0b7038988acd09901ebebb4b08f7bc4b9f4d13893bd9ddf21d8beabb90b9dbfb9930abe9a9dd50a808ec7a903bfb3b4c703aada97e301bfdf96c374afef9b4f000901da01cffdcd03000d01da0194dfc761f6a52c93d71ebd9112f6930c85af12000701da01dc9902000801da01d701001a01da01f901010000040501021404490c0c47010f094b0c060301120000002307181117050201151a010216010e2a000a099b010ee12bc1098609a1bcaa9c8d06e5ac9efb81038b948e89af01ed8c88b8e97c98cdc8b738b9ddb89921efb8888f0ba592d8850ac5acc7d30a86f6cb9f03c1e497f103acfceeb501c0e1e5d574ff92bd4f000901ad01dba79b03000d01ad0195c4f161f6a52cb1e11ebd911383850c8dc912000701ad01ddaf02000601ad01200ee103001a01ad01ed01010000010700810fe102000eed2bcd098606eaef90ee8d038dd5b69ae301eecceda9d57cfdcbc6cb38e7d0f1c5228afdaac30baea9e3c10acdf5e0b73e000601a601c4d1f5bd04000601a601c1fec4d175dea39908000901a601e8f2df03000e01a601bebd61f6a52cd5ed1ebd911392c10c97b511000701a601dee302000801a601ed01001a01a601e001000502e3010ef32bd3098606edd0c9e7d3038ef68aa3bd01efad9fe28b7db08ac5d538fecace9b2298dffbdd0bb2f5a99f0ad29aace931000601bd01c688e4a304000601bd01c2ccf48f768debc708000901bd01efd8c103000d01bd0196fba361f6a52ce7f31ebd91139a9f0c9cab12000701bd01dfbd02000801bd01f301001a01bd01d9010100002103121e17102111110508020c1200070586010fd302000ef92bd9098606f0b282e199039096deac9701f08dd29ac17de2c9c4df3995c4aaf122a6c2ccf70bb7c0eefd0ad6bef99b35000601a001c7bfd38904000601a001c39ba3cd76bdb3f508000801a00110f6bea304000d01a00197b88961f6a52cf9f91ebd9113a1fd0ca1a112000701a001e09702000601a0011f0ef903001a01a001d201000503d8010f8b2beb09860393f8dac6a501f2aee9c3e37efa86c1fd39dab1c0f322cfeac0c50bc5a3c0970ae3acdeb12b000601a001cbe49fbb04000701a00186b28777cc8cff07000901a0018aefc903000d01a00198eebb61f6a52db08b1ebd9113b9970cb08312000801a001a501000801a0018b01001a01a001bf01010000000f8d2bed09860394aea19ec301f2cefaabf57f8af0ecab39e284dfe522d4b686a30bc6e7ace10ae4e3cd97310006019801cca199dd040006019801c5a0c1f177dbfab90800090198018d91bf08b595970700090198019982dd61f6a52db68d1ebd9113bbe10cb1d5120007019801e2c30200060198011e0f8d03001a019801bd010100000fad02000f9d2bfd0986018091c3bf9b3a9f9ed6f522f992b4930bd38691b10af09ac3c706f3ceafef03d088ebed02a6c4e5a501c6f1c0c15ce895c93af494a11ae3ac8f119fa0ef08b881fb03e9cfb902a5e2ef019aa4ed61f6a52de69d1ebd9113d0b10994b9068c9d02e2d301d4e56fbb32d51eb31c0f9d0a9109d50983038101e701a5694d372321150f0b07050301130fac0102019b00330101000100
      (by decide) ⟨916, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block32 (.nil))
      33 2522 0x128302000da32a8309861ec5c38cba8f12a9dbbad68908aa9df7e1a7068df3e8f28302e3b4d2cb8d01d59fcb93bb6fd9d890a532e2f9c1cb1ebbafa7ad0a93e58d8f09bdd0a9f90985be80dd0394c5b8d30381ea809f560005039a016eaa9b8b040019039a0186bfd35799ff27f6a317fa950cbac9068c9d03b68315000b0ab501a301001901bb0112820200050ab501f102000dad2a8d09861edcc4bcaf8112b7c2d7b5e708b0c19c8ce90692c0f2bccd02e5c0b484a301d6c09f9c9570adebe48b338999dc851ed2a984830a9bb8ac8109c4e2d3f7098ca684d30396f69bfd03848cd6f101e8ee80f76efdaac53af494a121a2809166001101e20187a4fd61f6a52894ad09000601e2010af9f503001101e201ad01001a01e201f0010200000c4828020e0a150603060b020c00000004010e130f030f1d011830010c2200050101060fd9010000000db92a9909861ef892f5eebd12c88bad8f8b08b88594c185069883e4afd902e881dc95d701d881848d817192e9e29f33b78d95b11eedeea6b70aa4cfb7bd09cdabecdb0994bcbcc70399e3f9c90386e9beed55000601bb01e189f103001a01bb019ec961f6a528b8b908000701bb0183e102001101bb01b901001a01bb01db01000505e301d902000dbb2a9b09861efcdfffb98712caece688d108b9a5e8c9df0698f9ccd89b02e8b7a2edf501d8a194f59371a3d48ccd33bee0b4a31ef2b9ec950aa693a48709cee2dbc10995eaf0c5039aa0f3eb0387a3d09701b0dcbce36ff1d9e35e000909f90188b402000e09f90188b2eb61f6a528bebb09000701b80185b302001101b801bb01001a01b801d8010006079201c52aa509861f93e1afadf912d8d482e8af08bfc98cf5a1069dc6d6a2e502eac384a78b01d9c1e8fded71f7e7e0b333e580cedd1f89b3c8eb0aade6c2f909d5f585bf099cd2f4bb039cd1d7950389c6a6e901b0ec938970c4e99d3af9b1835e000501b80189eabb03000e01b801989561f6a528dcc508000701b8018dcd02001101b801c501001a01b801c701000601b801cd2aad09861fa695d5d8a112e3d9e6cec708c4cbdd988906a19df7c4ed02ec999f888301dac2ac9eb572bb9189eb3483cdcaa51f9be1dfe30ab3f5f5a109dbd0c0d709a28cc4b3039ec5c09d038baeec9101b1d4d2b17187a8e53b9c9bbb5e000501b80193aab303000d01b80189e99d61f6a528f4cd09000701b801949502001101b801cd01001a01b801b90100050fcd010dd32ab309861fb3fcf2b7ff12ebfe91bb9908c8add9b29706a3ffb0beb302edb9f390dd01dba2ded6eb72edd088f5349ac7a6fb1fa9c4b0fd0ab8c1baff09dff58d8909a697e0ad039ffcaf83038cdda08f01b2a381ef71b998bb3bb6aba55f000501b5019abaad03000e01b501a68361f6a52986d308000701b501998b02000f01b501220dd303001a01b501af0101000011a702000dd92ab9098612f4a2bca7eb08cc8fd5cca506a6e0e9b7f902eedac799b701dc83918fa173a08f87ff34b1c183d11fb7a782970abd8d80dd09e499d9bb09aaa2fca703a1b39de9038e8bd48d01b2f1b1ad71eb88913bd0bb8f62000501b501a1caa703000d01b5018ae2e961f6a52998d909000701b5019e8102001101b501d901001a01b501a601020000119d02000ddf2abf098612fcc6e794bd08cff1d1e6b306a9c2a2b1bf02effb9ba29101dce3c3c7d773d2ce878934c8bae0a71fc589d3b10ac1d8c6bb09e8bea5ed09aeae98a103a2ea8ccf038fba888b01b3bfe0eb729cf7e73beacaf962000501b201a8daa103000d01b2018b9fcf61f6a529aadf09000701b201a2f702001101b201df01001a01b2019c010006049c01f12ad109861395b3e7dab308db97c6b4dd06b1e6cd9e9102f3dd97bc9f01df84daf0f974ea8b84a7358da7f6a91feeb1c6ff0acfbb97d509f5ac8b8309bacfec8f03a78ed9810393c5a48501b5aaefa573b2c6e93cb8fab758000501b501be8a8f03000d01b5018cd68161f6a529e0f109000701b501b1d902001101b501f101001901b50111810101000010f902000df72ad70986139dd892c78508def9c2ceeb06b4c88697d702f4fdebc4f901dfe58da9af759cca83b135a4a1d2ff1ffc9498990ad486ddb309f9d0d7b509bedb888903a8c5c7e70394f3d88301b5f99ee373e4b6bf5f000901b501c59a8903000e01b50192e761f6a529f2f708000701b501b6cf02001101b501f701001a01b501f80102000010f302000dfb2adb098613a39b84ba9108e1baeae09f06b6b3d6e8db02f5e8f8f5b501e0a5aef9d375be9ed88d35b3c890e32085aba3d50ad78eb6c709fcbeb58109c1b7f08503a9bfbcab0395e7fad701b6adbeb77485d6a35e000901b201c9fa8503000e01b201bbab61f6a529fefb08000701b201b9f302001101b201fb01001a01b201f201000505dd010dfd2add098613a5fcbdb3d708e2dbbee8f906b7a9bf919d02f69ebfcdd301e0c5bfe1e575cf8982bb35bb9bafd52089f6e9b30ad8d2a39109fdf5a3e709c2e6a48303a9fcb6cd0396a28c8101b6c7cea17496a69555000901b901ccaa8303000d01b9018dcfcd61f6a52a84fd09000701b901bbc502001001b9010dfd02001a01b901ef010103000701b901df02000e892ae9098613b6c5938cfb08ea9fb79d9506bcecb184a902f8dfe7df8701e286a4d2d176b48780cf35e98ee98120a5bc8be70ae1e9aecd0a86bebccb09cafcdbf703acea94990398fef3fd01b7e4ad9d74fa85c158000901b901dac9f703000d01b9018ec99961f6a52aa98909000701b901c5b102001101b9018901001a01b901de01000901b901d102000e932af3098613c4acafecd908f0c2dbc8d706c1b9bacef302faebc9989d01e3a6f8dbab77889ad4b5368faf83bb20bcb5e8bd0ae9bccdbf0a8dd0e6c909d1e4dfed03af9af7c3039ba1cacf01b8e6fcaf75cd94fb3af494a15c000501b901e6b9ed03000d01b9018faec361f6a52ac7931ebd9112a4d70bcdcb068c9d02e2d301d4e51b000801b9019301001a01b901d0010200000107008110c102000e9f2aff098613d4f585c5fd08f886d3fcf306c6fcacc1ff02fdacf1a9d101e4e7ddcc9777ed98d2c936bda2bce720d7fb8af10af2d3d8fb0a9699ffad09d9fb97e103b288d58f039dfeb2cb01ba83dbab76b0f4a73b92879d66000501b201f4d9e103000e01b201a88f61f6a52aeb9f1ebd9112adfb0bd7b7068fa902e2d301d5d11a000801b2019f01001a01b201c001020000000ea72b87098613dffae9ac9508fd89a49fdb06cad3cde48702ff838c8ac901e5e8a0ecdf78b0c1fc8136dbefb8af20eaa9a1e90af8e38ba30a9bf5bac509dfb4e7d903b3fcbe97039fe6f7f301baec9ad376f3b3ef3bb3a3b51ae3ac8f10fe99d908b5959703e9cfb902a5e2ef0190f99761f6a52b83a71ebd9112b8a30bddff0692e102e2d301d6c96fbb32d51eb3210ea70a9109d50983038101e701a5694d372321150f0b070503011310b5010101b5003f0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block33 (.nil))
      26 2151 0x1070081000cc729a709861cf1e9d3d3c311aad8fefef507f0bfdcd0fb05e3c8aaaaa702d0959ef0a901c9d9c5dcff69d3bcf3e1308384b4cf1ce89c9fc909cdb48ac308fbf4c1a508c6e7a9b902fed1c0b702ecf7e39301e5cac0a15c000901ba0196c39903000a01ba01899302000501ba019bb771a4d525e1c71ebd9116d4910e000801ba01a701000b01ba01c701001a01ba01c501000506ad01c102000cc929a909861cf6b6dd9e8d11adbab7f8bb07f1e0b0d9d505e4be92d2e902d0cae5c8c701c9f9d6c59169e4a79e8f308ad7d3c11cece7e5a709cef7f78d08fdabb08b08c895ddb702ff8ebad902edb1f4bd01e5ef89cf5a000901ba019be7d703000901ba01fceebd03000501ba01afd971b6db25e7c91ebd9116d7df0e000701ba019ee902000b01ba01c901001a01ba01050cc90113b702000ccd29ad09861cffd0f0b3a111b2fda9ebc707f4a1d8eb8905e6a9e3a3ed02d1b5f2f98301cab9f895b56a85fbf2eb3099fe91a51cf5fef0e309d1ffd0a10980998dd708caf2c5b3038088af9d02eea6979101e6b89cab5b000901d201a6b0d303000801d20104feb99102a5e2ef7fd89d71dae725f3cd1ebd9116defb17000701d3019fed02000b01d301cd01001a01d301b601020000040d022b0a061211010501181206120715000801e70113a902000cd329b309861d8db88d92ff11bba1d4d89907f883d5859705e98b9c9db302d2d6c781dd01cb9aaacdeb6ab8baf1f530b0f7edfb1d83e1c1fd09d6cb95ff0984bdda8908cefde1ad0381bf9e8302efd4cb8f01e7a5f8b55b000901e601b69e8d03000901e60180e98f03000601e60195837290f92685d31ebd9116e9e50e000801e601b301000b01e601d301001a01e601a80102000031171319030119100303020507010b14000504d90107040401181601300112140a0c0406031011000b04d501d529b509861d928596ddc911be838dd1df07f9a4a98df105ea8184c5f502d38c8dd9fb01cbbabbb5fd6ac9a59ca330b8cb8ced1d88ad87db09d88f82c90985f4c8ef08d0ac95ab0381fc98a502f08edcb901e7cac1e356000901bb01bbc2cb03000901bb0181ceb903000601bb01a9a572a2ff268bd51ebd9116edb30e000701bb01a1f502000b01bb01d501001a01bb01a301010000139702000cdb29bb09861d9fecb3bda711c6a7b8beb107fd86a5a7ff05ece2bdbfbb02d4ace1e2d501cc9aedeeb36afbe49bad30cfc4e9c31d968fd8f509dcdac8a7098a9995a108d4b7b1a50383b3878b02f1bd90b701e8b89ded60000901b801cbb08503000901b80183feb703000501b80180e68b72d991269ddb1ebd9116f89d0f000701b801a3bb02000b01b801db01001901b80113960200050ad7010ce529c509861db6ede3b29911d48ed59e8f0883a9c9d3c105f1afc78a8502d6b8c39beb01cdbbc1f78d6bcff7ef9330f5e583fd1dad89b5cb09e4ade7990991abbf9f08db9fb59b0385e3eab502f3dfe78901e9ef8cd37e9dbdd93af494a121e5e6bb63000801e2010587f98904000501e20181cbb573b3af26bbe51ebd91178aa30f000701df01a68502000901df01220ce503001a01df01ff010100001a010201134c0106120411010415010110000000030f0a166e180b011e1e0c010c26000a08fc010cf929d909861de4f0c39bfd11efdd8eddcb088ff092aac505fac9da9f9902dad0868e9701cffcea88c16cf89f96df31c2a5b8f11ddafceef709f3d4a4fd099fd0939b08e8efbd87038ac5b18902f8a594ad01e1e38c9b6bcd8db15b000501cc01a0b8cd03001201cc0196895799ff26f7f917aeaf0b000701cc01ab9902000b01cc01f901001a01cc01d501010000190512231313040130041210000a05f401c902000cff29df09861df2d7dffbdb11f881b9ca9d0893d28ec4d305fdab9398df02dbf0da96f101d0dd9cc0f76daade95e931d99f95c71de8dfc09109f89feadb09a3f4dfcd08ecfad981038bfc9fef02f9d3c8ab01e2cbdecd6bfefd875e000501b801afb28b03001201b801d2ef5799ff2789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801c801000501b801c102000d8329e309861dfbf1f390ef11fdc4abbda9089693b6d68705ff96e3e9e302dcdbe7c7ad01d19dbe919b6dccb2eac531e8c5d3ab1df1f6cbcd09fba7c3ef09a6e2bd9908efd7c0fd038cf694b302fac7eaff01e391c0996ca09ceb5e000501b801b9addf03001101b80183fbb35799ff27968317c0b50c000701b801ade302000b01b8018301001a01b801c001000501b801bd02000d8529e509861e80befcdbb91280a5e4b6ef0897b48adee106808ccc92a502dd91ae9fcb01d1bdcef9ad6ddd9d94f331f098f29d1df6c291ab09fcebb0b909a899abff08f185f4fb038db38ed502fb81fca901e3b4b0ff6cb0ecdd5e000501b801beabc903001101b801848fd55799ff279c8517c4830c000701b801aea502000b01b8018501001a01b801bc01020000128f02000d9d29fd09861eb7dbefdab112a1b78fe9b708a6bbfbc799068b92aff8bd02e293fec2b301d4bf98db856fa799919b32cbffe4f51eadccd6930a8f99c7b109b9abddc70981b2e4e303938ec9ed0380bbcca101e6d6fac76df8abb53af494a120fa91c16c001201cc0182ed5799ff27e49d17efab0b000701cc01b4bd02000b01cc019d01001a01cc018e0102000011091404450713011c0c06030c12000701bd01128702000da12a8109861ec0f682efc512a6fa81dcc308a8fda3d8cd068cfe80c9c102e2ff8bf2ef01d4ffbaaba96fc8ede5f732dba6a2d91eb6e3e1cf0a92a1a0c509bc99bb9309848fccdf039488beb10381afeef501b0dcbce36e99cb993af494a11ae3ac8f1088b48908b5959703e9cfb902a5e2ef0186abb15799ff27f0a117f6c70cbac9068c9d03b5c101d4e56fbb32d51eb3210da10a9109d50983038101e701a5694d372321150f0b07050301131286010201b6002d0101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block34 (.nil))
      27 2276 0x1001281e040b0d172c0301020c000b06af010be728c709861b94f687d7e310a693d1b4d50bd28e83a5cf07b4a099af9b05b7b19b91c703f0da818cc502bc8adde58901bdd39ed69f63abcd82c12d93e8e9ef1b8bf28ca90983fbaee308b7aafb850885b3ea9902e7e3d3d702d791a3b301d7eeff81628fc5af67000501bd01dac1e503000901bd01d689b302a5e2ef77ced76ac2b523c0e71ebd9115a6f116000701bd019d9502000601bd01831eb3240be706001a01bd01d70100050fcf010bf328d309861bb0c4c1979f10b6dca78df90bddf8e589fb07bbe491e3b705bcf48d84d302becc85f6bd01bf9483c78b6490cb80d52dc1dca39b1ba7b7aedd098d92ba9f08bff493e9088dcaa28d02ead1b1a302d9ee8baf01d9cab79562f3a4db6100050fc901fbe1c903000901dc01dae9af02a5e2ef78c8a36baed923e4f31ebd9115bcc516000701dc01a0b902000601dc01bf1eb3230bf306001a01dc01af010100001c02210b041615020201171b030f010410160005039501010700810000159702000bfb28db09861bc2f8e7c1c710c1e28af4910be5ead0f7c307c0e6e2869f05c0cbaea6db02c0a2a0d7b501c094c6e7d364d3f4aa8d2de0a99ee31bb9e5c5d50993a1ecc708c5cfcf81089383f28502ecc59aab02dbd6d0d701dadcdccd67000901bd0191f6e103000901bd01ddfed702a5e2ef7999ab6bf6f123fcfb1ebd9115cafd16000701bd01a2d102000501bd013be71eb3230bfb07001901bd0115960200060af9018728e709861bdec7a1818310d2aae0cdb50bf1d5b2dbef07c8aadababb05c68ea099e702c2e3c8e8e901c1d5abd8bf65b8f2a8a12e8e9cd88f1bd5aae889099cb8f88308ce98e7e5089b9aa9f902efb2f7f702deb3b8d301dcb894e15c000901d301b396c503000901d301e2ded303000501d30192f76ce39524a1871ebd9115e0d10e000701d301a5f502000601d301a31eb3230c8706001a01d301f101010000090e070345010118191602010c12000b06a9018d28ed09861becaebde0e110dacf8bba870bf7cae3ce8507cc8cd6d4c905c8efd993ad02c4849cf1c301c2b5de90f565ebb1a7ab2ea596b4e51be38db9a309a184bde108d2bdb497089fa5c5f302f0e9e6dd02dfe1ecd101dda5f0eb5c000901c001c3e6b703000901c001e58ed103000501c001cfdd6d99a724b38d1ebd9115ebbb0e000701c001a7c702000601c001c11eb3230c8d06001a01c001df01000506a901d502000c9128f109861bf5c8d0f5f510e091fdad930bfbc3d9c4e907cecdfee5fd05cadba9e4b102c4efaaa1ff01c2f5ffe199668d85fc872eb4bcf2c91beca4c4df09a48c96f508d5ab91e308a282adef02f1e3dba102e0d68fa501ddef83c760000901c001cef18303000901c001e6d9a502a5e2ef7af8a16dbdb324bf911ebd9115f2d716000701c001a8d302000601c001d51eb3230c9106001a01c001d401000501c001c302000c9728f709861c83afedd5d310e8b6a899e50c81b98ab6ff07d2affb808b05cdbce2ddf702c68ffeaad901c3d6b299cf66bfc4fb912ecbb6cf9f1bfa8795f909a8d7dcd308d9cfde9508a68dc9e902f39aca8702e284c3a301dedcdfd160000901c001dfc0f503000901c001e989a302a5e2ef7bb5876df3c524d1971ebd9115fdc116000701c001aaa502000501c0013cf31eb3230c9707001a01c001c20102000014ad02000c9f28ff09861c95e493fffb10f3bc8bfffd0c89aaf6a4c707d7b2cba2f305d19483ffff02c7e6998bd101c4d6f5ba976782eea4c92eea83cae71c8cb5acf109aee78efb08dfab99ad08abc799e102f58eb38f02e3ed88cb01dfef858966000907d401f5d68d03000901e901ec9ecb03000501e901868f6ebbdd24e99f1ebd91168bf90e000701e901acbd02000601e9019b1eb3230c9f06001a01e901ac010200001a040302171a0414141501190503090d10000000141e16062b0414050c0c0a0c02010e28000a07af010ca3298309861c9efea7958f10f8fefdf3890c8da3ec9bab07d9f3f3b4a705d2ffd4d18302c8d1a6bc8d01c597978abb67a4c2f9a52ef9aa88cb1c95ccb8ad09b1eee88f08e298f6f908aea481dd02f688a7d302e4e1ab9f01e0b897e55d000901c00180e0d903000901c001ede99f03000501c001aed36edfe924f5a31ebd911693950e000701c001adc902000601c001af1eb3230ca306001a01c001a101010000148d02000cab298b09861cb1b2cdbfb7118484e1d9a10c9595d888f307def6c3d78f05d6d6f5f38b02caa7c19d8501c697daab8367e7eca2dd2f97f784931ca7facfa509b7fe9ab708e7f4b29108b3ddd1d502f7fc90db02e6c9f0c701e1cabd9d66000901bd0196f5f103000901bd01f0fec702a5e2ef7cffdb6fa881258dab1ebd9116a1cd16000701bd01afe102000601bd01d71eb3230cab06001a01bd018c01020000000caf298f09861cbacce0d4cb1189c7d3ccad0c998ecdffd707e1b7ebe8c305d8c2c6c48f02cb92cecdc101c6d7fbfba76889c0f7b92fa79dc1f71cb191dae109bb85f3cb08eae28fdd08b6bab9d102f8f6859f02e7be939b01e293cff963000801b70122a280bd04000901b701f2c99b02a5e2ef7da89f6fcc8d2599af1ebd9116a8e916000701b701b0ed02000501b7013deb1eb3230caf07001901b701148102000601b701bd299d09861cdae8a3ded1119cf1e29f9707ea9cb8a5b905defba0dfdd02ce89bdb79301c8b8f1d4a568ffa99ffb2fdce49a951cd1a2c2f309c5e0ebd108f4e297a708bfffa5c302fca0dd8d02ead58cc101e493d1bb56000801b70120fc8ce304000901b701f88ec103000501b701b68d70cab725c3bd1ebd9116c28b0e000701b701b4d702000601b701b11eb3220cbd06001a01b701dd01000501b7010cc129a109861ce482b6f3e511a2b4d492a307ecdde0b6ed05e0e6f1b0e102cef4cae7cf01c8f993a4c969a0fdf4d72fec8ad7f91cdab9ceaf09c8e8c4e508f7cff4f308c2dc8dbf02fd9ad1d102ebc9af9501e4dce4977e9dbdd93af494a12186d5df1088b48908b5959704f9d99502a5e2ef7eded170eec325cfc11ebd9116c9a70cbac9068c9d03b5e301d4e56fbb3ec51eb3220cc10a9109d50983038101e701a5694d372321150f0b070503011313d3010101b400350101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block35 (.nil))
      26 2694 0x1000601de0119ef9faedafb0fc2dfcf9cfd0b8b8db8cbc7078788c6f5f305969fefdeff03d984bdc3ed24000601ba01029be98ba8db06000601b4010181819cb5b506000501ae013c9a95e5dd05001901a90105039c014c01a401280b9f03001a03bd01ef010bfb024dcdde8c90f10b9f27ff098602ad82ecfcd101b4cec1b1975ecdd98dc92b80b491e719e6d2bdf108ccf0e9fb0883f3e6ad07d4ad9ae102d6d1a28f02c6e4b3cb01cdcaae894a000503bd01c3ba831f93838d12d89bbb09ab8cb904b9c9cb02c5f7e171f58f6cd2cb21e89f1ebd9114a4f926000702990189bd0200060299019b1eb31e0b9f06001a03bd01f70103000010060418090b2f0202011816020e07020116000b09d20117cd020004000601ff011a81d3d585a30fcde5b383950b92ffa4b98f078c8b9798db0599f791818703dbd58c938524000601db01029db387a58306000601d5010181dd83a88d06000501cf013cc581c5f505001901ca01050693010a01c501050693010501c00101c594c8c501b0dcbce30193d4bbd3018cea8f9f7e9dbdd95dfbc8ef59cf95ab20003901a4012f0ba703001a02f801cc01000502f80184faff8fe90ba72887098602aed987ddc901b5cf84d1df5f9182b7812b9f818daf19f980d4e908d3809ca30889cfa1c507d9e6ead902d8c58b9702c8ccf8f301cedcd3c17e9dbdd944f49beb1fa998a512e5c1e309b1def104bcdef302c7dfd972c6976d9ff32280a71ebd9114b3b16f000701d4018bd502000601d401c31eb31e0ba706001a02f201e6010400000006000601d9011a8aede89ab70fd3a8a4f6a10b96f89aaff3078eccbfaa8f059be2e1d28b03dcfdb3bad102afc4958e85029e9885a39730000601a90101828af6e1b906000501a3013cdab7b681050065019e01270bab03001a02ff01bb010be7024ea0c9b8cfa50bab288b098601b68fa6a2835fb2d78bdd2baea7cb931a8297e0a508d687f5b7088cbcff9107dcc3d2d502d9beffdb02c9c19bc701cfa5e69d44000501e1018cccdf1fb4a2f112ec94f709b5888d04bea9c702c8d3d572eedb6dc6c7228cab1ebd9114bacd26000701e1018ce102000601e101d71eb31d0bab06001a02ff01dd0103000017b3020009000601e3011a8fbaf1e5810fd689ddefe70b98f4d5aba5078fed93b2e9059cd8c9facd03ddd1c78eb702aff9dbe6a3029ecac4a2a130000601b3010182a1f0be8f06000501ad013ce592ae8705001901a8010503bc010a01a30102a6c4e5a5050042019e01290bad03001a03b701b2010bdb024eaeb0d5af830bad288d098601b6afb78a955fc3c1b68b2bb5faea851a86e3a68308d7cbe281088df3edf707ddf286d302d9fbf9fd02c9fbacf101cfcaafcb44000502990198e5991fb9e89712efbec109b6dcdb04bf8ef102c98dd37382fd6dd9f12292ad1ebd9114be9b2600070299018da7020006029901e11eb31d0bad06001a03b101d9010400000e073108200603310c01060301020e000000011f2b077305050d1e190a2200071a01141011131811020301161b020a02050203011213000a07f1010601de011a9da28ec4df0fdeae88dcb90b9eea869dbb0793cf8fccf7059fba82f49303dfce8289e902b19aafeefd029fe2819fbf01b78fe9c2cb0182e6ddd4913c000501a2013d85a39699050019019d0106f3ceafef05004c0198012801001b0198011799010bcf024ed7e6abce9d0bb3289309865ff680b5952bccf4c6db1a94c5f79d08dc97a7df089298baa907e1fda2cd02dbb2e8e302cba9e0ef01d0b88bd57e9dbdd945bdaec71fcab88912f9bb9f09bbdac504c1beef02cabbcd73bfe36e93ef22a4b31ebd9114c9856a000701d2018ef902000501d20138ff1eb31c0bb307001901d2010bcc0103000016e902000bbf289f09861ab8f0c8849b0feef6deb5dd0baad4e881e7079b9388819305a4fcf4e79f03e3c6f880cd02b3dbd880b102a290fb99fb01b8d0ceb3b70183f0b8809560dafeb3a92bfae880871ab08b99d108e5aeb39b089ae1d38d07ea93dac102dea0c6af02ce86c8eb01d293c3e95fc387c73af494a11febd7ed0185000901cc01c69eeb02a5e2ef74b9af67d9bd22c8bf1ebd9114ded916000701cc01929d02000601cc01bb1eb3260bbf06001a01cc01e801000501cc01c302000bc928a909861acff1f7f98d0ffcddfb95bb0bb4c38eeae107a1b6acacd505a9c9feb1e903e6ebdaa3cb02b5e7b9b9c702a48db695ad01b9f1a2bc9161af92878f2ca1889ac11ac784f6a708ed81d28d08a1f3fd8b07f0fbdeb702e0d1a9d902d0a99fbd01d3cab2cf6096978170000501cc0187b2ab03000a01cc0199bd02000501cc019ed968b3db22e6c91ebd9114f0df0e000701cc0194fb02000601cc01ed1eb3250bc906001a01cc01c201000504f701bb02000bcb28ab09861ad4bf81c3d70fffbfb48f810bb6bfc9e69307a2d780b5af05aabfe6daab03e7bfedf7b102b69d8091e502a4bff594b701ba91b3a4a361bffcb1bd2ca8dbb9b31acbd0bc8508eec5bed708a3aaebf107f2aa92b502e18ea3fb02d0e3b0e701d3eefbfd60a6e6f370000501df018cf7d103000901df01cafee703000501df01b2fb68c5e122eccb1ebd9114f4ad0e000701df0195c102000501df0139f71eb3250bcb07001a01df01ba010200001a03410e140d0f1701020a0d0c12000a06be010bcf28af09861addd994d8eb108582a6828d0bbab8bfdcf707a598a8c6e305acabb7abaf03e8e8959efd02b7888dc2a102a5a4f392cb01bad1d4f4c761e1d186992cb881f7971ad4e7c7c108f1cd97eb08a698c9bd07f586fab102e28898bf02d1d7d3bb01d4b88ed960c886d76d000501cc0198829d03000901cc01ccc9bb03000501cc01dbbf68e9ed22f8cf1ebd9114fbc90e000701cc0196cd02000601cc018b1eb3250bcf06001a01cc01ab0101000016a502000bd128b109861ae2a69ea3b51087e3defbd30bbcb4fad8a907a6b8fccfbd05ada19fd3f103e9bca8f2e302b7bdd49abf02a5d7b291d501baf1e5dcd961f2bbb0c72cbfd596891ad9b38d9f08f39184b508a7cfb8a307f6b5aeaf02e2c592e102d291e4e501d4dcd88760d8d6c976000501c6019dc7c303000901c601cdaee502a5e2ef75efe168fbf322fed11ebd9114ff9716000701c601979302000601c601951eb3250bd106001a01c601a401020000169702000bd528b509861aebc0b1b8c9108da6d0eedf0bc0adf0cf8d07a8faa4e0f105af8cf0a4f503eae4d09aaf02b8a8e1cafb01bbb287acfd62949085a32ccefbd3ed1ae2ca98db08f698ddc908aabd95ef07f99296ab02e3bf87a502d38687b901d5a5eae360f9f6ad70000501dc01a8d28f03000901dc01cef9b903000501dc0198a5699fff238ad51ebd911586b30e000701dc01989f02000601dc01a91eb3240bd506001a01dc019601020000180204161a0e19021d022e030c12000901cd01168102000bdb28bb09861af9a7ce98a71095cafbdbb10bc6a3a1c1a307acdca0faff05b1eea99ebb03ece18b95e102b9c9b5d3d501bc92b9e5b362c6cf84ad2ce5f5b0c31af0ace9f508fae4a3a708aee1e2a107fd9db2a502e4f5f68b02d4b4bbb701d693c6ed61abe6833af494a120b9a2811088b48908b5959704d1a9b702a5e2ef76d58b69d691239cdb1ebd9115919d0cbac9068c9d0399f101d4e56fbb3ac71eb3240bdb0a9109d50983038101e701a5694d372321150f0b07050301131680010201c4002d0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block36 (.nil))
      24 2962 0x1b97020004000601ec0118bbe1b8feb50ed787a298d30abe97bcffa912000c01da0103bfb2beffe306000601d401028cb7f2ccd506000601ce017a8291979b05000501c90138f8bb9bf305001901c40105039a010a01bf0105039a010501ba0101b9b8d6a3050005039a013d01b0012b01001b01b0011b96010dcd0249b3a4aafb9f0ad127b1098606d68ef8a2bd04f2ad8bb2f1029cdaa88bbf01aae9b1d3d959bda699c728d685dd8918b3d09e9f08919adfb507cc9885a3079f9bafaf02c48881e102b5898fe501c2b881877e9dbdd940e880ad1dbaf4c311d6c5f508eaa8d7049ad9e502b4a2af6bdee166e0e51ffdd11ebd911398970cbac906b2dd02f49301dfa56fbb35951cff200ad10197001a03ac01cb010400001af1020009000601fe0118c9c8d5de930edfabcd85a50ac48cedf1bf12000c01ec0103c1aef9fb9506000601e601028dcfafc9f306000601e0017ac6fead9d05000501db013998cc848505001901d601050aaa010a01d101050aaa010501cc0101baa1a8d50500060aaa018bbfc2c3018585c1cf7e9dbdd958e2cd9f54d4fb9b15003901b0012f0ad703001a03a001f0010db90249dcda819ab90ad727b7098606d9f0f4bccb04f58ec4acb7029dfafc949901abc9e48c8f59efe598d128ecffb9df18c1b2efb90895e6a59307d0bcd1d507a3a6cba902c5bef0c702b6b7c3e301c3a5dd9156000501f0018cc9db1dcbc4b511e0c2d308efa6c1049d89e302a5e2ef6c9bc761f6a5208fd71ebd9113a38108e1af068c9d02f5e52f0006058b01b31cff200ad706001a03a001b80104000014060204020811015b0302180c07030315000b03a001cb020003000601d80118d7aff2bdf10ee7cff7f1f70aca829ee3d512000c01c60103c3abb4f6c706000601c001028ee6ecc79106000601ba017b8bebc39f05000501b50139b8dcec9705006501b001270add03001a039b01ca010dad024a868fd7b9d30add27bd098606ddd2f0d6d904f7effda5fd029f9bd09cf301acaa96c4c55aa2a497db2983f996b518cf95c0d3089ab1eaf107d4e19e8707a7b1e7a302c6f5dfad02b7e5f7e101c493b99b56000501eb01b193891ddc94a711eabfb108f4a4ab049fb9e102b6fea36cd8ad67d4e120a1dd1ebd9113adeb0cbac906b9f902f7b701e1a16fbb35d11eb3200add3b001a039b01a5010400000617021a0118180e02070118120402011016000903c5011a9b020004000601d30118e9e498e8990ef2d5dbd88f0ad1f48ad19d12000c01c10103c5fc83c5df06000601bb010290b0e8c3b906000601b5017be7d2b5f705006a01b0012601001b01b0011a9a010d9d024abdaccab8cb0ae527c5098606e2d5c0f9c104fbc79ec88502a0f1eafdeb01adaad9e58d5ae5cdc19329a2c691fd18e1c3d7cb08a0c19d9907dabcd99f07acebb79b02c8e9c8b502b9cebd8901c5a5ded37e9dbdd941e1f4f11df2a9bf11f7e5d908faf6e304a2cf8902b8e69b6da9b568a28920b9e51ebd9113bca30182000702d301f9cf02000502d30135f91eb3200ae507001902d3010d8d010400000402020215020621060413022d130b01100000001a011004030118181602170118030c0501020101142f000712011c140633011820060a010a0b000c13d00106029201199399ef87b30f8bc2dc9e850ae3d49da7df12000c02800103cbf1b4b7f506000601fa010293f79fbb9306000601f4017db699f7fd05000501ef013ac3fb84e505001901ea010503d8010a01e5010503d8010501e00101becfb5b505000603d8018ee1bfe301889493ef7e9dbdd95aeccbbf56d2d2bb50aa84ad42cfd0fb3fc591e73af494a12fcb95a12db1b1a52d003501b001340af703001a03c401b5010cdb024bb9cdcd96990af727d7098606edfbb5c7eb0583ebc9b4d702a4d3e797f901afcbf18eaf5bfd8abeb129e7b3a7ff198aebcb9908aea3eeb307e7aabeb507b98d8b8902cd8e94e702bdd9d98301c7eef2f17e9dbdd942cfd0fb1ea499951295dbf30989f0a104a9df8302bcf0896edfe769d08320eff71ebd9113dce10181000602940102fec503000502940136d31eb3200af707001a03be01da0103000021171e17010e0a100a0a020901010e1400090ce0011981020004000601fe0119aa9b9efca50f99a9f8fde30aedc2c490d906f49ed9f3ad18000601e60103cf9696daf306000601e0010295f3dab6c506000601da017ea8fac7ab05000501d5013af9c1dd8305001901d0010503a6010a01cb010503a6010501c60101bffde9b30500050cde01018fe48ef5018990ddc97e9dbdd95bbfdaf957a1f5dd16003901aa012f01001b01aa011980010cc1024bfed1dcf4ef0b8127e109860588b8d2ffa102a6dfc8d18f01b0ecc597895cd19e92972a8dd3c2b919a1e5a7ef08b5f78da507eebce8b307bff58eff02cfbef89102bffcafd501c9a5e1d751000501e5018ccb9d1ebff3d312a6abe5099297a704add9d502bf91ff6fc5916ab0d5218e811ebd9113eee726000701e50181a302000601e501851eb31f0b8106001a038f01c00104000018bb020009000601e70119cab6e286ab0facd487d0cd0afba9e0f0b706fd83a6b0a318000601cf0103d3e3a0a5bd06000601c9010298d593b08b06000601c3017fc9ced08505000501be013bc4bea5ad05001901b90105068a010a01b40105068a010501af0101c1f1fefd05003d01aa012a0b8f03001a02fd01ba010c9f024cdfa4a693810b8f27ef0986058ef1ad9aef02a9d6b7bae101b2cdbaf0875dc786bad92ac39a9ad719c1f6908108c0d285ab07f8bceffd07c9b9faf102d2e9cfff02c393a8fb01cba5e39950000501d301e1f6b31ee6d8dd12bdceeb099de7c904b39efb02c2a7f170d2ff6bb7fb21b88f1ebd9114888926000701d301858d02000601d301cb1eb31f0b8f06001a02fd019d010400000006000601d80119d3d0f59bbf0fb296f9c3d90affa2d6e79b06ffc4cec1d718000601c00103d58bc7cd8906000601ba010299ba91ae9f06000601b4017ff7c289b105000501af013bd9f495b905006501aa01270b9303001a038801a7010c97024cfaf2dfd2bd0b9327f309860590dcfdebf302aac1c4eb9d01b38ddcc0ab5de8db8fb52ad2c0d8bb19cb8d9bbd08c3d9debf07fbaacdc907cc96e2ed02d3e3c4c302c487cbcf01cbeef5f57e9dbdd943faa7a71ef1e3a912c4a1ff09a190e504b4e9cf02c39bed70fbc36bdecf21c4931ebd91148fa57b000801de019901000601de01df1eb31f0b9306001a0388019301000506c0010601e30119d89dfee6890fb4f8b2bd9f0b819f91e2cd0780e5a2cab118000601cb0103d5dfdba0ef06000601c5010299ecd0ada906000601bf0101808ebbe68706000501b9013be4cf8dbf05001901b4010503ae010a01af010503ae014201aa01290b9503001a03b8019d010c91024d88d9fcb29b0b9527f509860591d2e694b502aaf78bc3bb01b3adeda8bd5df9c5b9e32ada93f7ad19cfd8e19b08c59dcb8907fce1bcaf07cdc596eb02d4a0bee502c4c1dcf901cc93bfa3500005028e0186bfe11ef7a8cf12c7cbc909a2e5b304b5cef902c3d5eb718fe56bf1f921ca951ebd911492f3260007028e0186df020006028e01e91eb31f0b9506001a03b8018e01030000090f0a271d0202151b0d0a1000051001211b1304191712040d1d08020c0d000a0399010601ed0119e1b891fb9d0fbabba4b0ab0b859887d9b10783a6cadbe518000601d50103d78882c8bb06000601cf01029ad1ceabbd06000601c9010180bcaf9fb306000501c3013bfa84fdcb05001901be0106f3ceafef05000a01b90102a6c4e5a505000501b40101c3a0b2fb01b0dcbce30a003d01aa012b01001b01aa01188b010c87024da4a8b5f1d70b9927f909860593beb6e5b902abe298f3f701b3ee8ef8e15e9b9a8ebf2ae9bab59119d8efecd708c8a5a49d07ffcf99fb07d0a1fee702d59ab3a902c5b5ffcd01ccdcd1ff7e9dbdd9449ef0d51f82b39b12ce9edd09a68ecf04b799cd02c4c9e771b8a96c98cd21d6991ebd91149a8f0cbac9068c9d0387eb01d4e56fbb37fd1eb31f0b990a9109d50983038101e701a5694d372321150f0b07050301130c85010301ae00270101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 270 0x10e1021704247c0107131609090d010c0510df1300051901d3021c041202130914110402112216010e0510d11400051901c3020d0304130120141829030b0908010e0510c11400051f01b90100053901a3020610041d185f191006021b0c01090e0510a102030000109102370d1c15032f01090f180d062700050101010100053801108b0200050601850201000010830700050601ff0100050601fd0100053b01f10201181106051e0b010101181403030208010c12050200000fe302060b0201031104041830180f0702150410050fe13000052101db0100052101d50216031404130d093713010405070a010210050fd3020300000fc11c00050601bf020100000faf02010900430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block38 (.nil))
      36 266 0x12d90207033018070d0102190c09100b010e0502000012cd0218180e0504141c01181606090a020e0512c92b00052d01c30100050601bf01000506019102010000128902061c141c0e0502030c0c070c05031006100512870203000012870206010122266410181c0410050c0512850203000011f33900052f01df02110303311004130f121717030c0511dd02050d07100818061e0205021b22030a02100504000011db2a00050601cb0100050601bd0100050601b30100050601a901000506019f0201000011850217110811071004170104181814050e0511830203000010fb2000050601f50201000010f3021a0a1701180410171706270504010e0510f102031c00450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block39 (.nil))
      36 244 0x159b021b042f0530170127030205010c0515990202120419270901240c0d010304040e0515970205000014f52c00053001e302151c4b111b06090303080a0514e11000051501d9021e15031e2943070203010a0514d70203000014c71600050601b10100051801a502127303170601101801080a05020000148f0201000014851900050601e10100050601d70100051f01c90208062a0502185f171604100f0d050e0513c71400052301c30100050601bb0100053301ad0234151902070d01023e0209010c0513a90203000013a7023a04061c06121818131b02020b0c0e05020000139902010000138302013600450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block40 (.nil))
      36 279 0x1987020126182f01110501011a0a0606010e051914000501d40118c10200050601ad0100050601a3020100001891023c1101041a2624020801010206030e0502000017f51d00051f01d1020e0a1202040e0a2d03060c2013040e0517cf0203000017c11a00050601b702010000179f0214220f051602150102121d040b0307011005179b0202061807100129071303021a0a0101040601120504000016ef3600050601c70100050601bf0100052101b1020201310e086204142b04010507020a01100516ad0203000016a91c000506019b020100001685020621390301022c04020c020503010e0516831a00051d01db022604021a021503180e0304030f0918021304120515d90203000015b502012000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block37 (.nil))
      15 1889 0x60204041815010101182209020318020a0101091400063001320c6f11030117010311031009010e00080ad00104031a13040116323e050201010120100212010201011617000c14b1010601f50117b1d999c18906000601ef010a8381d489cd06000c01e90103abd5f1adef06000601e3010280cd90e8a906000601dd0174d1cdbb8705000501d80136b7938abf05001901d301050dbf010a01ce010510e4010501c90101b1a29eaf05000610e40184e1b8997ecfa7fd08003d01b6012d0a9503001a03c801e701000503c801958bccc39b0a9526f509860e849bf5da9f06b0bb9e9db104d6ded1f3b5029093dfb4bb01a3a5b99fbd55c4b0a2e326f0c4bead17a9f5f29b07e3a7a68907a1aa89af06f6ab97eb02b5e3ade502a7b987f901b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b8beb30482f9f902a6d6eb66fee5629cf91ec9951ebd9112abf308ab9d068ed102e3df01d5b96aa732e91cff210a950196001a03c801b30103000004041911020202010c0c600e08010126060204120401161c00062001020202131c1603140413041b0c020301030101140000000018000803aa01d5020003000601d80117b6a6a38bd306000601d2010a84fe8f84ff06000c01cc0103acaa8581d506000601c6010280ffcfe7b306000601c00174e8c797dd05000501bb0136c1ee82c505006501b601270a9703001a03aa01d4010fb50246a2f2e9a2f90a9726f709860e86fdaed3e506b1dbf2a68b04d7d4ba9bf70290c9a68cd901a3c5ca87cf55d59acd9126f897dd9f17aec1b7f907e4eb92d307a2e0f89506f7d9cbe902b6a0a88702a7f399a301ba93b1d154ced0df3e86bb9b1c9a9af510f6909308ba93810483dfa302a790e967938762b0a31ecf971ebd9112afc108acef068feb02e4a501d5e36aa732f31cff210a97019c001a03aa01aa01040000260402020215031818130301010b19020a020605010b161c000703a2011eb1020004000601d80117bfc0b6a0e706000601d2010a88f784fbe306000c01cc0103add2aca9a106000601c6010281e4cde5c706000601c0017596bad18905000501bb0136d7a3f2d105006501b6012701001b01b6011eb0010f9d0246bec1a2e2b50a9b26fb09860e8cc0a0c6f106b49d9ab7bf04d9c08aecfb0291b4b3bd9501a485ebd7f355f6efa1ed2787be9b8317b7d8c3b507e7f2ebe707a5ced5e106fab6b3e502b79a9ccb02a8e7bbf701badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708bdbc9d0485a9f702a884e567bbcb62d6f71edb9b1ebd9112b6dd08b09306929f02e5b101d6b76aa733871cff210a9b019d001901ee010f980104000002020202180217012b0e0f0c081d0e15000a06b101cb020003000601d80117db8eefe0a306000601d2010a94e1e6e08f06000c01cc0103b1cba2a08506000601c601028493c7e08306000601c00176a094fd8d05000501bb013797c5c2f505006501b601270aa703001a039101ca010eed024791accfa0e90aa7278709860e9d88f6a09506bbe192ebdb04df82fce0870293f5dbcec901a5c6d0c8df56dbeda08127b5b1d4af17d39de5e907f189f7a307ae97eec50782ccebd902ba87fa9702abc4a3f301bcb7fcc155d3cfef3ee7feeb1cc6c5a51190dce308c7b7f1048a89f302aae0d968b59763caf31effa71ebd9112ccb108b9ff0699bb02e8d501d8b36aa733c31cff210aa7019c001a039101e5010400001dbb020009000601dd0117dfdbf9aaed06000601d7010a96dea1dbc106000c01d10103b29fb5f3eb06000601cb010284c686df8d06000601c50176b78ed9e305000501c00137a2a0bafb05001901bb010503a5014c01b601280aa903001a03ca01ba010ee102479f93ec80c70aa9278909860e9feaaf99db06bd81e6f4b504dff8e588c90294aba2a6e701a5e6e1b0f156ecd7caaf27bd84f3a117d7e9abc707f2cde3ed07afceddab0783fb9fd702bac4f4b902abfeb59d01bcdcc5ef55e49fe13ef497a51ccc8acb119486ad08c98cbf048aef9d02ab9ad768c9b963de9d1f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6aa733cd1cff210aa9019c001a03db01dd0104000009025617010e241101050a10000903ce011d8b020004000602930117edc3968acb060006028d010a9cd3d2cdd706000c02870103b49bf0ef9d0600060281010285ddc3dcab06000601fb0176fbfbefe505000501f60137c2b1a38d05001901f10106f3ceafef05000a01ec0102a6c4e5a505000501e70101b4e7d8dd01b0dcbce30187b585fb0181939ae77e9dbdd956968fb75297ee9350aa84ad24003901c7013001001b01c7011d8a0105040601100f03150103020101110904050f120547c8c9c29fe10aaf278f09860ea88eda86ad06c0e3e38ec304e2da9e828f0295cbf6afc101a6c793e9a7579f96c9b927d3fecff717e5cbfce107f799a9cb07b3f3a9dd078886bbd102bbfbe39f02adace99b01bdcaa1f97e9dbdd93f98e0d31cdcdabd119e838b08ce8aa9048d9f9b02acc8d169869f64989b1f97af1ebd9112dae908c0c7068c9d02eaed01d4e56aa733eb1cff210aaf0a9109d50983038101e701a5694d372321150f0b07050301130ec5010401cb00150101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1297,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 283 0x10e1020410030d080445031c0c080315010e0510df1500051b01d302081008141811030413050e0a18030d09100510d11600051b01c302010713190b0d0f091814040211020301100510c11600051f01b90100053501a30219010c051c02141b0119170a0e020e0510a102030000109302291f170f09010d0b3006030b04010e05020000108b3000050601850201000010830700050601ff0100050601fd0100056701f1020c3923080e01012c0403010503050302010212050200000fe302500b0c010e071b1b090903010c050fe12c00051901dd020902012505030418740e261602010e050fdb1400051701d5020c44042c2b040109020904010c050fd3020300000fc31800050601c1020100000faf02010900430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1297,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block43 (.nil))
      36 302 0x12d902190714042f120204012b050908040301100502000012cd020e090302111e05081f051404130e0d03100512c92f00051901c5021e0a10170e1606020518170110090e0512c31400052501c101000506019102010000128b022f1f140a07040323090301090b050e05128702030000128702260e0a1c14041004170908090c0512853100056601f50100053101df020a0702280c2e02010c0c2f020c0511dd02030a1a0b0129040201181802070903010102120504000011db2c00050601cb0100050601bd0100050601b30100050601a90201000011a1021702010d0b460101130429090c05119f020300001185020f11410304121b1f040808010c0511830203000010fb3500050601f50201000010f302030319180408160e300a0c030c0510f102031a00450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1297,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block44 (.nil))
      36 315 0x159b021501021c0c053004031701041413040210051599020804181901180b0a02010f01011f0910100515972c00054d01f70213070604101701041202110717191801100514f51600054b01e502040e04020a0c021304011817011204021819120514e3020c0218180d0b303b0d151902030f0601100514e10205000014d902230c01081018161601030a0e30010e0514d70203000014c74c00050601b10100051e01a502120b1b170d0c060a0304012d050708081200056f0114910201000014850800050601e10100050601d70100052101c9021f01180e0603190b0a02171a02080e01100513c71600052301c50100050601bb0100053601ad023003040a0608581f270a09100c0513a90203000013a70201833319020301021916020306010607021005020000139b02010000138302013900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1297,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block45 (.nil))
      36 319 0x1987020a0205070b0c2f02170112051b0f070110051916000501fe0118c10200050601ad0100050601a5020100001891022208041a180a06080a0704031205190207090601140502000017f52300051f01d3021505022e1a180b091705020412010e0517cf1400051f01c10201000017b9020b120e040c00052c011e0c0303010e0517b702030000179f02130403141023010b0d1804050f010e05179b021308031802171702301a070108030301100504000016ef3a00050601c70100053801c1023e020804141504020104041030010e0516bf1400051901b102050d0a1a073001390106010502010e0516ad0203000016a91a000506019b02010000168502080501040f051719111f1602020806020304120516831e00051901dd02050b0508170118121004220313030e0515d90203000015b502011c00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block42 (.cons rankEight1155Head1237component_11Block41 (.nil)))
      23 1276 0x1ef102000a9526f5098601ecafe3caa3cb4ee5a198e19949c8dba8f59f46958bccc39b18c2f3e2fcb517b1d999c1890edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d955c4b0a2e328e1f5d38917a9f5f29b0893caddb507e3a7a68902b5e3ade56b000601d101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b8beb30482f9f902a6d6eb66fee5629cf91ec9951ebd9112abf308ab9d068ed102e3df01d5b96aa732e91cff260a9544001a01d101f001020000000a9726f7098601ecdea587f1894ef4e1d7fb8349d798a1cce546a2f2e9a2f918c7ddb5eef717b6a6a38bd30ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c355d59acd9128e9f8b1d317aec1b7f908959889f707e4eb92d302b6a0a8876d000701d10193b1d154ced0df3e86bb9b1c9a9af510f6909308ba93810483dfa302a790e967938762b0a31ecf971ebd9112afc108acef068feb02e4a501d5e36aa732f31cff260a9743001a01d101dd01000601d1019b26fb098601edbba8838c854f93e2d6aed749f49292fbf146bec1a2e2b518d1b0dbd3fb17bfc0b6a0e70ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9755f6efa1ed28f9fdeee717b7d8c3b50898b2e2fb07e7f2ebe702b79a9ccb66000601d101badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708bdbc9d0485a9f702a884e567bbcb62d6f71edb9b1ebd9112b6dd08b09306929f02e5b101d6b76aa733871cff260a9b44001901d1011eb901010000000aa72787098601efd2b0f4dcf94ff0e5d1c9d34acaffe789954791accfa0e918eeaacd838717db8eefe0a30ef5b394ced106e3f4aca3df04fcbbdc9a9b02a1a6e48bf501adcabc879356dbeda08129aa8ea6a317d39de5e908a282ee8707f189f7a302ba87fa976e000701d401b7fcc155d3cfef3ee7feeb1cc6c5a51190dce308c7b7f1048a89f302aae0d968b59763caf31effa71ebd9112ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa743001a01d401d3010100001dc302000aa92789098601f080f2b2aab75080a690e3bd4ad9bcdfe0db479f93ec80c718f3949ff5c917dfdbf9aaed0ef8a5dff9df06e59ce5e5f104fdb79ffdf502a1def7a1fb01adec94adfd56ecd7caaf29b29184ed17d7e9abc708a3d09ac907f2cde3ed02bac4f4b970000601d401bcdcc5ef55e49fe13ef497a51ccc8acb119486ad08c98cbf048aef9d02ab9ad768c9b963de9d1f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa944001a01d401c2010200001d9302000aaf278f098601f18cb6eb92f150aee7ceb0fb4b84f3c9e7ad47c8c9c29fe11981d198cd8f17edc3968acb0f80fdc1fb8909ff88de92e90580a9eba98302a387b0e48d01aed19da2bb579f96c9b929ca99a0cb17e5cbfce108a8b8a08f07f799a9cb02bbfbe39f02b4e9b9a101bdcaa1f97e9dbdd93f98e0d31cdcdabd119e838b08e9b4eb048d9f9b02acc8d169869f64989b1f97af1ebd9112dae908c0c7068c9d02eaed01d4e56aa733eb1cff260aaf0a9109d50983038101e701a5694d372321150f0b07050301131d92010200001b9d01db00050601f7020100001ad102122f070c05061405121e02060604060110051acf020300001aa10215030218020a0706011106161b29070110051a9f0203000019bb021103010312140a131636011107010e0519b902240e0733111509140708030506010e050462002b0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block48 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block15 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1237component_11Block31 (.cons rankEight1155Head1237component_11Block30 (.nil))))))
      23 1472 0x1ebb02000a9726fb098601e2bdcf87efa14bbf9aada58b46bed1cfd29d4382e4e9dddd17bfc5eff0df16abcca39f9f0e8cc3c390b906b49ed8d8f704d9c196b0930291b4f2f2fd01a48691decb51d9f9d8d52787c7a2db16a495c6dd07e7f4d3df07b6dcc29f02b79ae4e302a7f399a301badcefd575000501d1019efac71ca5ac8910fce79f08ba93810485aaef02a790e967bbe362b0a31ecf971ec99512afc108acef068feb02e4a501d5e36aa732f31cff260a973b001a01d101ba01000603a5019b26ff098601e396ce9ccfbd4bdcefb49abf46daaafcb1c9439d8fe2bf8917c8e3d490c316b4aff695830e9288cc89f506b6e0ffd5fb04dbadc483a70292a0aac7a901a4c6ccddff51fa8784a12796f3e5cf16acf6a48907eafdc7c307b9d28c8302b89589b702a8e7bbf701bba69fa178b283bd3eb7b58b1cb0bb851183bd8308bdbc9d0486f69302a884e567e4b762d6f71edb9b1ec99512b6dd08b09306929f02e5b101d6b76aa733871cff260a9b01b0001901d4011e97010100001db302000aa7278b098601e5a1cbdaf0914cb5eec8fadb47adb782cfcd43ec90cce38d17e4bd80efef16cedaeef6af0ea2d7e6f6a906bea7f4cd8704e0f2ccfce30294e2d1c4ad01a687fddc9b52daaf878527c4f9aeab16c798bc8d07f498a2ef07c2b2e9af02bb83f7b302abc4a3f301bd82ae857b000501d10180e4d71cd1e7f91197beaf08c7b7f1048bd7ff02aae0d968deb363caf31effa71ec99512ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa73b001a01d101b201020000000aa9278d098601e5ce8ba5a09f4cc4d98cb5b547bba3d8ffa343f9a68993e317e98bf2ffe116d38cd8b1a10ea5baabb38706bfc9888bc904e1e8e3e6ad029598adaec301a6a89b9bf552eab5dceb27cccfcfe516cbc8eae307f5dcdce107c3edcea102bbc189dd02abfeb59d01bda785eb78b283bd3f8d81f91cd7afb7119ae9a108c98cbf048cbdd102ab9ad768f2dd63de9d1f85a91ec99512cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa901b7001901d4011da1010100001cf302000aaf2793098601e6d3ca84b0c94cf198d6e5c347e4e9dc8ea544a0e6bea5e517f6f8c9afb716e0a294e1f70eade1f8e9a13b000701d401e4cba8a38b0296b9c0ed8501a788f3db83539ac9de9d27e3d2b49316d8d9f6e507faaa8ab707c89dfcf702bcf8c0db02adace99b01be958d9d7ecfa7fd3fb1d9df1ce885f111a4e9f708ce8aa9048eeec702acc8d169afdb64989b1f97af1ec99512dae908c0c7068ed102eaed01d5b96aa733eb1cff260aaf79001901d4011cf2010200001b8302000ad127b5098601ecc882f4e2b74eedabd1cbbd49d0a198b8db4680d3c0e19b18c5b5ddbdc917aaf195cb890edced84f1df3b000701ee01f4a4aca5f5029dcad9f9fb01abace995fd55abbb90e328e68ceced17a390909b0894b5e2c907e185b08902c587f8a502b5898fe501c384e1e339000501ee0181cba11dc6c58f11ddc38908eaa8d7049caeb902b4a2af6c89a566e0e51ffdd11ec9951398970cbac906b2dd02f49301dfa56fe735951cff260ad13b001901ee011b82010200001adb0212041109071118110403181802070806010112051ad51f0005029a010add27c1098601eed380b3838b4fc6aae6abd94aa3ad9ed6df46cfd4ab859f18e18f8a9cf517c59c8eacb50eedbc9fde9309c7d4bdab8104f9e9b59fb102a08d80f6ff01acee9a9499568be393c7299492b5c917bdb2a89f089dd0bdf507e9e68db502c7f6e6a102b7e5f7e101c4e0f0c77ecfa7fd41cafaed1de7f28311f1c4b508f4a4ab04a190a502b6fea36d83a167d4e120a1dd1ec99513adeb0cbac9068ed102f7b701d5b96fe735d11cff260add0a9509d50983038101e701a5694d372321150f0b07050301131ab7010100001a87020a070106110104190108050913041b18021712051a83026e0a110519011818160a030d02070d0310051a810205000019a3021501062d2c0601110622010f0c05199d0203029700310101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1849,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2058 0x109f02000ec52b9f0986098abfca9dbb06d4bfd8c8e70383bfee89e901e8bff59fbf79e4c3c1a137add8ef8f219bb5a9890b8991e3830aab99a4e509f3ecf3bb03b988b6f703a6cefbe901bd83ceb378a59acf3cafed8f57000501ac0197ccf903000d01ac0192d1f761bca72bddc51eab8b12def90bf6cd12000801ac018b01000801ac01c501001a01ac019e0100051287010ecb2ba50986098e9fa985b506d79fc09dc90384dfe381e701e99feecdf17a96e4cdaf37c4c580a121a98fe6c70b8ddacced0aafbbacab09f7f88fb503babeb9b903a7fdafe701bdd1cfbd78d6ece13cc8e2a153000501af019ed802000f04b5018eb961bca72befcb1eab8b12e6d70bfbc311000701af01dae502000801af01cb01001a01af019701000504b5019302000ecf2ba909860990df92f5b106d98a85abb50385cab0fcbb01e9dfea97bd7ab8a5aae337d3e2b6ad21b2a1ba9b0b90e0be890ab2a7b1af09fad4f7b103bbb7e5e503a8f1d2bb01be85d09978f7f8ed3cd9b0ad56000501da01a3b5eb03000e01da01b6e561bca72bfbcf1eab8b12ebeb0bfee711000801da01a101000801da01cf01001a01da0192010200001d2602030f061815061803020b090e0000001c030505131806120f040319011e0c01050129000c08b401d12bab09860991ff87edaf06d9ffa7f2ab0385ffd7f9e501e9ffe7fca37ac985d9bd37dbb191b321b6eaa4850b92a3b6d70ab3ddb3f109fc83abaf03bbf4bbfb03a9abe3e501be9fd0c77988bef33ce1d7b352000509f401a5e4b503000e01ac01cafb61bca72c81d11eab8b12eeb50c80b911000801ac01bf01000801ac01d101001a01ac018f01000509f4010ed52baf09860994bef1ddab06dbe9ed80970386eaa5f4b901eabfe3c5ef7aeac6b6f137eacec7bf21bffbf7d90b95a9a7f30ab6c9b8f537000601af01bcede8a704000701af01d3d1a374a081e107000901af01cddbd703000d01af0193f3a761bca72c8dd51eab8b12f3c90c83dd12000701af01dbfb02000801af01d501001a01af018b01010000108902000ed72bb109860995dee6d5a906dcdf8fc78d03879fccf1e301eadfe1aad57afba6e5cb37f29da2c521c4c4e1c30b96eca0c10ab7ffbbb740000601af01bdaabebd04000601af01beedd1d174afef9b08000901af01cffdcd03000e01af0187bd61bca72c93d71eab8b12f6930c85af11000701af01dc9902000801af01d701001901af01108802000501af01fd02000ee12bbb0986099bfeafad9f06e1a9bca9db0389aa8fe4b501ebffd6a2d37bcf88cf8d3898a6e9e321dbb0f2d50b9ebafbc70abf8dc8813a000601a901bfd9edab04000601a901bfefd3b774ff92bd08000901a901dba79b03000d01a90194ecab61bca72cb1e11eab8b1383850c8dc912000701a901ddaf02000601a901200ee103001a01a901fc01000501a901ef02000eed2bc7098606e6e98bd39f038be9f9d4b101edbfc8ffb77cb3cae7a938c5ff8c8721f6e5edd10ba7cccf9b0ac7d1d78d34000601a901c2c5f2af04000701a9018bd5cb75dea39907000901a901e8f2df03000d01a90195e5af61bca72cd5ed1eab8b1392c10c97b512000701a901dee302000801a901ed01001a01a901ee010005078201e902000ef32bcd098606e9c8f3a881038d89eeccaf01ee9fc2ade97ce5ebf3b738dceb9d992284c0ab8f0bac95b9850acbf3ded334000601d201c3fbf4f104000601d201c1d9d6d5768debc708000901d201efd8c103000e01d201a1f161bca72ce7f31eab8b139a9f0c9cab11000701d201dfbd02000801d201f301001a01d201e8010200001301030702391a05121d100a0c000000120a3006012c0401090f1007010c040304021228000a01cc010ef92bd3098606eca8dafce3038ea9e3c4ad01eeffbbdc9b7d988cffc538f3d7aeab22929ae8cd0bb0dea2ef0ad095e69931000601c601c5b1f7b304000601c601c2a7d7df76bdb3f508000801c60110f6bea304000d01c60196deb361bca72cf9f91eab8b13a1fd0ca1a112000701c601e09702000601c6011f0ef903001a01c601e1010100000201181514061701190f0b0a05080e000000040303124b2f04080f040a22000a0585010f8b2be50986039289c2aca701f19fa7e7b17eaef0a3ef39b89be1e122bbaaa1870bbeb8e0ad0adcfbfceb2b000601a001c9d3fef904000701a00191dafd77cc8cff07000901a0018aefc903000e01a00193f961bca72db08b1eab8b13b9970989cf11000701a001e2a502000801a0018b01001a01a001cd01010000000f8d2be709860392bee9a9d101f1bfa5cc977ebfd0d2c939bfeabce722bff38af10bbffbd8fb0adeb1ffad31000601a101ca90d58f04000601a101c4abdbab77dbfab908000901a1018d91bf08b097ad07000901a10198a88f61bca72db68d1eab8b13bbe1098ae912000f01a1011e0f8d03001a01a101cb01010000010700810fbb02000f9d2bf7098601f3bf93f2c77fc5d3c89939fce0959722e4b9d9c10bcc939deb0ae9e293bd320006019d01cdf686bf040006019d01c5fbde9b5cb19af3080009019d019fa0ef08b382b907000a019d01c9bf61bca72de69d1eab8b13d0b10994b9110011019d019d01001a019d01ba010200000fb902000f9f2bf9098601f3df91d7ad7fd6b3f6f33a84aef09d22e982c3ab0bcdd696b90aeb9895ff06efc393f503ceb2dcd502a596b1a701c695dec95cbdac913ad1a3bb1ad3bed511a1c2e508b48fd303e7adc302a4b4f50199ddd561bca72dec9f1eab8b13d2fb0995d30688cf02e18101d3e76ef932b71ea11d0f9f0a8b09d50983038101e701a5694d372321150f0b07050301130fb8010201a000310101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block49 (.nil))
      30 2316 0x11eb02000dbb2a9509861eeab4a9d7fd12bfec9981cb08b4a5c5c6c50695a488ab9902e6e1ecc29701d7a18df4c170e0caaadf33a0a1e4f11ee094a2f70aa086e0fd09c989f79b0995eaf0c50398adfd890387a3d09701aff3eab16fafb9b15f00080ab7010ffef203000e0ab70187e28961bca728bebb09000701bc0185b302001101bc01bb01001a01bc01ea010203000803a401c52a9f09861f81a889c58312cdcb9fa9b508bac58e9ebb0699eeb58de702e8ecafb4e901d8c182ecbf71b4ac94a133c6abac8f1ef780b4890aa7d5bc8309d09883e5099cd2f4bb039addabf70389c6a6e901b083b7b3708297cf3ad6bd915e000501e80180a7f903000d01e80188c6f761bca728dcc509000701e8018dcd02001101e801c501001a01e801d90101000036060b1f060f0404012b0503010c03020103120000000c021d0e0d15110402011617180229000e08f501cd2aa709861f93d1bccfbb12d8cabdfcbd08bfc4e1feb3069dc3bfa9bf02eac1cbaa9101d9c0f9ffd771f7adcf8933e4e698a71f89a3dbb10aade19ebb09d5f08ded09a28cc4b3039cd084cf038baeec9101b0ebb8eb70c4afe73af9925d00060d8e0189e2a103000e01bc0197cf61bca728f4cd08000701bc01949502001101bc01cd01001a01bc01cb01010300060d8e01000dd32aad09861fa1b0c2f7a512e0e9f4fae308c3a4c0e6ad06a0a3a6fea102ebe1c0a28f01daa0f3ae8972a9cedb9733fbd2a9b91f96fe98ef0ab2aa88a509da9295b309a697e0ad039e868791038cdda08f01b1b9b9f570f681f93b9393a760000501bb0190edff03000d01bb0189d49161bca72986d309000701bb01998b02001101bb01d301001a01bb01c101000507b301b902000dd92ab309861faf8fc99f8f12e989abf98908c7849fcea706a3838ed38302ed81b59a8d01db80ecdcbb72dbefe7a53492bebacb1fa4d8d6ad0ab6f2f28f09deb49cf909aaa2fca7039fbc89d3038e8bd48d01b287baff71a7d48b3bad93d562000501b50197f9dd03000e01b50190d361bca72998d908000701b5019e8102000f01b501220dd903001a01b501b801000501b501af02000ddf2ab9098612f1a8e2f7af08cae3feb6a106a5e2f6a7e502eea1aa928b01dbe0e68aed738e90f3b334a9aacbdd1fb2b393eb0abbbbdbf909e2d6a4bf09aeae98a103a0f28c95038fba888b01b2d5bc8971d9a69d3bc794835c000501b5019f85bb03000d01b5018acd9561bca729aadf09000701b501a2f702001101b501df01001a01b501ae01020000119302000df12acb0986138a8787f2a108d6839aee8f06ae82ada68b02f28188fa8501de80d2968374a4f497dd34edeeff931fdbc2cca50ac99699b709efbcbb9109bacfec8f03a59493db0393c5a48501b4bfbfa772ee9cd33c95958d62000501b201b4a8d503000e01b20182db61bca729e0f108000701b201b1d902001101b201f101001a01b2019201000508e6010df72ad109861392a6bef0c708d9e2f9d68906b0e294faed02f3a0fdf28301dee0cbc4b574d795a3eb3584db90a51fe99d89e30acddf83a109f3dec2d709bedb888903a6ca969d0394f3d88301b58dc0b1739feee555000901dc01bbb4b303000e01dc01bf9d61bca729f2f708000701dc01b6cf02001101dc01f701001a01dc0189010100001604051d180c020a184401040c0000000e03020315360c1e47011719351201011026000a09f8010dfb2ad509861397e68e9a8b08dca2e3c68506b2ccda88d902f48bcbecd701dfa0c78e8174f8d6819f3593f8c6b11ff2aeddb70ad0e4f4bd09f6cac7db09c1b7f08503a7c3c2c90395e7fad701b5c1c18d73c0faf155000901b501c091c703000e01b501e7c961bca729fefb08000701b501b9f302001101b501fb01001a01b5018301010000118102000dfd2ad70986139ac5f5eeed08ddc2d8be8306b3c1fccfcf02f4c0f2ea8101dfc0c4f2e77589b6aff9359bc7a1b71ff6f7c7a10ad2a7ed8b09f880ca9d09c2e6a48303a88098df0396a28c8101b5dbc1bb73d1c0f75e000901b501c2c09103000d01b5018cfbdf61bca72a84fd09000701b501bbc502001001b5010dfd02001901b501118002000501b501ef02000e892ae3098613ab84e3ebb908e582968df706b981cbf99302f780dcd9fd01e180b7cfcb75edf8c89535c99fc3db2092acc29d0adbb9c0df0a80c4d9a909cafcdbf703aaec9de30398fef3fd01b6f7c3cf74b4e59b3ad1a3bb5c000501b501d0d7cd03000d01b5018df4e361bca72aa9891eab8b1299ed0bc5b10688cf02e18101d3e71b000801b5018901001a01b501ee0102000010e102000e932aed098613b8e3ea93a308eba1dee5ed06bdcbf8dbe102f98b9fcccf01e2a0acc7c976c1dab1d735efa98af920a998d3af0ae3889be50a87d2e5f309d1e4dfed03ad9bccd1039ba1cacf01b7f9c5b57587c3b93ae09cf962000501b901dcc0bf03000d01b9018ed9d161bca72ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b9019301001a01b901e0010200000107008110d102000e9f2af9098613c9a2d88fef08f2e19cb5e106c38bc885a502fbcb89bccb01e3e09fa4ad77a69cc9f3369d81ad9d20c4cdceab0aec99efb90a9096f4ff09d9fb97e103b087d1d5039dfeb2cb01b995c7c975eae7dd3b92879d66000501b201ead7fb03000d01b2018fd2d561bca72aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d11b000801b2019f01001a01b201d001000502e7010ea72b81098613d4a1f6e2f708f7e0f095d906c6e0d2a0fd02fda0a5b1f301e4e096b7c577e99e84db36bbbc99b520d6f0f5d30af2a5d1f10a95eeff8709dfb4e7d903b1faaaad039fe6f7f301b9fdc98176acfff53bb3a3b51ad3bed510f492a361000d01b50190a3ad61bca72b83a71eab8b12b8a30bddff0692e102e18101d6c91b000801b501a701001a01b501c50101000010b102000eb72b91098613eaa0b489870981e097d5c906ce8ae6d8ad0380cadd9cc301e6e084ddf578efa0faab36f8b1f1e520fbb7c4a30afebd96e10aa19f939709eaa887c903b5dfdbdd03a3b882c301bbcdcbf177b1b0a53bf5dbe51ad3bed5118786f308b097ad03e7adc302a4b4f50191c4dd61bca72bb3b71eab8b12ccf30beb8f0699d102e18101d8b96ef932b71ea1210eb70a8b09d50983038101e701a5694d372321150f0b070503011310b0010201b800390101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block50 (.nil))
      30 2474 0xcc729a109861ce0dc8580d111a0b79ccd9707ebeac797b905e092b499dd02cece97dd9301c8e28e9ea56994f595fb2fe6ccc4951cd794a8f309c7dc8dd108f6cce5a708c6e7a9b902fceef78d02ecf7e39301e4c2c7bb58000901be0196c39903000a01be0190c102000501be01d08d71a4d525e1c71eab8b16d4910e000801be01a701000b01be01c701001a01be01db01000808ec0113d702000cc929a309861ce5a6b1e39f11a39784a1f907ed8abc8fb705e187d6e0d302cf83bedabd01c9828c838b69a5d5c4d52fee9b9f9b1cdbdd92dd09c99f869f08f882e7e908c895ddb702fdabcda302edb1f4bd01e4e6fb955b000901b7019be7d703000901b701f9f5af02a4b4f57ee4a371b6db25e7c91eab8b16d7df16000701b7019ee902000b01b701c901001a01b701d601000602f101cd29a709861ceebb8ba8bb11a8d6d3cbbd07efcaa5ffb305e2f29beebf02cfee8cd59101c9c287ccd769c796a2892ffdb8d5a71ce4eee6b109cca4f7bb08faeeeced08caf2c5b302fea4f9cf02eea6979101e5afe2c956000901ba01a6b0d303000901ba01fbbf8b03000501ba018ccf71dae725f3cd1eab8b16defb0e000701ba019fed02000b01ba01cd01001a01ba01cd0101000013bf02000cd329ad09861cfc9a91d0a511b0f68ac9e307f3aa84e7ad05e5d283c3a102d18e81cd8f01caa280fb8969f9b7ae973094a4e6b91cf2c9a3ef09d0ede1a508ff90f4b308cefde1ad02ffdafc9102efd4cb8f01e69cfdd760000901b701b69e8d03000901b701fdedd503000501b701c9917290f92685d31eab8b16e9e50e000801b701b301000b01b701d301001a01b701be01000511e1010cd529af09861d80e4beb2f311b3d5f29ec507f4c9f9dfab05e6c7a68a9702d1c3a8cab901cac1fedfef6a8a97dcf1309bf3c1bf1cf7928dd909d2b0d9f30980c6f6f508d0ac95ab038097d2a702f08edcb901e6c1b1b157000901cd01bbc2cb03000801cd0104fed203000504c1017fdda772a2ff268bd51eab8b16edb30f000701ce01a1f502000b01ce01d501001a01ce01b9010100000d010c2a0513182a051205030c12000a109b010cdb29b509861d8ec3c4dadd11bbf5a99ceb07f8a9d8c7a505e9a78ddef902d2e39dc2b701cba1f88ea16abcb8e8ff30b2dfd2d11d84eccb9709d6f9c3dd0984e8febb08d4b7b1a50381cdd4e902f1bd90b701e7aeccbf57000901b801cbb08503000901b80181818d03000601b80199e972d991269ddb1eab8b16f89d0e000701b801a3bb02000b01b801db01001a01b801ab01000508ee010ce529bf09861da5b7a4c7e311c9d4afc4d507fec9a19f9b05edf1bac1c702d4ede0b58901ccc1ed869f6b909ad2c130d8e999ef1d9bd8dca909dec89ee3098bf78b8508db9fb59b0383fd83d702f3dfe78901e8e4cf817dd2dea35b000508ee01e5e6bb03000801bc010584f9b304000501bc0180fed773b3af26bbe51eab8b178aa30f000701b901a68502000a07b6010ce502001901b901139502000a01b901f929d309861dd39ee4a1ef11e592bc94a9088b88b2cf8705f7869486e302d982e69aad01cf81d6f69b6cb7dea5c531a4fca8ab1dc9b0fecd09ede5d4ef099a93a49908e8efbd870388dbe1b302f8a594ad01e1e38c9b6b8db1eb5a000501b901a0b8cd03001101b90182c8b35799ff26f7f917aeaf0c000701b901ab9902000b01b901f901001a01b901e9010103000704c1010cff29d909861de0fdeac9d911edb1f392cf088ee891b78105f9e5fbdbc502daa2db92ab01cfe1d0a4cd6ce9ffb1d331bbe8b9bd1dd78bbc8b09f2aebed9099eb5abdf08ecfad981038a91e3f502f9d3c8ab01e2cbdecd6bbf83fd5b000501d001afb28b03001201d00184f55799ff2789ff17b9990b000701d001acdf02000a01d0010cff02001a01d001dd010100000a030103010108102905562004300c0d101600070a9f0112d502000d8329dd09861dea92c48ef511f2f1c2bc930891a7fba6fd05fbd0c0e9b102db8da98cff01d0a1cbee996d8bc08f8731cb85efc91de09d8fdf09f5b4aff509a1a1b0e308efd7c0fd038b8b90a102fac7eaff01e391c0996be090895f000501b801b9addf03001201b801ada15799ff27968317c0b50b000701b801ade302000b01b8018301001a01b801d40102000012d102000d8529df09861deedcf0f1c311f5d1aa90f50892c7f09efb05fcc5e3b0a702dbc2d08aa901d0c1c9d2ff6d9ca0bde131d2d4cacf1de4e5f9c909f6f7a8c309a2d7b3a508f185f4fb038bc7e6b702fb81fca901e3b4b0ff6bf0d68f64000501b901beabc903001101b90183c1b75799ff279c8517c4830cbac90688cf03aea515000901bc01210d8503001a01bc01d001000a04af019d29f709861ea5d98a90eb1296cf868a8d08a1c6ebbee30687c58283af02e0c2a3eaa101d3c1af8cc76ee5a4ee9932ae858f971e9bcfefc10a899acfeb09b3dfd1bd0981b2e4e303919ff0bf0380bbcca101e6d6fac76db79ed73ad1a3bb20fa91c162001201b801b3bf61bca727e49d08000701b801ece502001101b8019d01001a01b801a101010000000da129fb09861eaeede3d687129c8ed5b3d108a486d5aedf0689afc7919b02e1acf1e4f501d481aad6936f86e5cbcd32bda2c5a31ea4e1c3950a8ca0c18709b6cbd6c109848fccdf0392999ceb0381afeef501e79cdc936dd8aae361000501bb01848d9503001201bb01dbeb61bca727f0a108000701bb01f08902001101bb01a101001a01bb019901010000129702000da329fd09861eb3b890b8d5129eeebd88b308a5a6caa6dd068aa4e9d89102e1e298e29f01d4a1a8baf96f97c5faa732c4f1a0a91ea9aaacff0a8de3b9d509b881d9830985be80dd0392d5f3810381ea809f01e7bfccf96de8f0e93ad1a3bb21898aff6c001101bc0185f08161bca727f6a309000701bc01f1db02001101bc01a301001a01bc0196010203000601bc01000dad2a8709861ecaabf0a5db12accdc3b09d08abc692fed3068eef96badf02e3ecdbd4f101d5c19db2f76feba7e3e932eafae7c71ec096be910a95b294db09bf8fe5cd098ca684d3039585a1ef03848cd6f153000501bf016ebbcf8704001901bf0186d4ef61bca72894ad09000601bf010af9f503001101bf01ad01001901bf011283010100000107008111ef02000db92a9309861ee5e9fcf5af12bd8cb1ace908b385d0cec70694aee5e4a302e6acc5c4ed01d781908fdb70cfe9fc853398d389eb1edbcbb98d0a9ec3e8af09c7d3f4d90994bcbcc70397f1a6f30386e9beed01aff3eab16f9ef3ab3ad1a3bb1ad3bed50ffef2b308b097ad03e7adc302a4b4f50187cdf361bca728b8b91eab8b1299ed0b83e10688cf02e18101d3e76ef932b71ea1220db90a8b09d50983038101e701a5694d372321150f0b070503011311ee010201c300390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block51 (.nil))
      24 1822 0x140907302e1e080c030d05040c0000000d1d331d040c470148111d031c000c01d3018728e109861bce90ecad9110c8bda7b4d70bead0aeb7f507c3eda997f905c2e9e2bc9d02c1a4b8b2d301c0e2d584e564fce9bfbb2df2f5e2d51bc4f9eeb30996fdfa9108c98c94e7089b9aa9f902edd9b1cd02deb3b8d301dbb5d0fb5c000901d3019fb38703000901d301dff58102a4b4f579cacd6ce39524a1871eab8b15e0d116000701d301a5f502000601d301a31ea1230c8706001901d301158b0101000017100931130203041a200a010c13000b01d5018d28e709861bdbeff2d4fb10d0dcdeb2fd0bf0c29eedc707c7cd87fff305c5c9ca90ff02c2c4adaad101c1c2ceb39765af8acbc92e89e1f3e71bd2d4abf1099bc6e3fb08cdae9cad089fa5c5f302ef8fb48f02dfe1ecd101dca2ec895c000901d501aff98d03000901d501e2a3cb03000501d501878f6d99a724b38d1eab8b15ebbb0e000701d501a7c702000601d501c11ea1230c8d06001a01d501f90101000022081304051413053010050201010e14000b04e4019128eb09861be584cc9a9710d69caddcc10bf4b8e9e6d307ca8cf1efef05c7b48f9eeb02c3aefba5a501c282c9fce365d0cba8fd2e98ffa9f31bdbe5ffc5099eccd59708d09aa1b108a282adef02f088e0bb02e0d68fa501dcebd3bd5c000901bd01bafd9103000901bd01e3eda703000501bd01afbb6dbdb324bf911eab8b15f2d70e000701bd01a8d302000601bd01d51ea1230c9106001a01bd01ed01000604e4019728f109861bf2e3d2c28110debbe4dae70bfaaada9ca507cdecd0d7e905ca93f6f3cd02c4cef09da301c2e2c3ab956682ecb58b2eafebbb851be9c0bd8309a395bf8108d4bca8f708a68dc9e902f1bee2fd02e284c3a301ddd8eecb5c000901c001cbc39703000901c001e69bf102a4b4f57aebfd6df3c524d1971eab8b15fdc116000701c001aaa502000501c0013cf31ea1230c9707001a01c001db0101000014c502000c9f28f909861c858d85ccb910e9bb83adef0c8297f08ebd07d2eca4b7e105cde9818fa502c6a48c92cb01c3e2babead66c5edeff32ecea6a79d1bfbe3e4ab09a9a1a1b908da94b2ff08abc799e102f3b1bbd502e3ed88cb01deeabdb366000901e701e1cb9f03000901e701e9afa903000501e701bcd56ebbdd24e99f1eab8b168bf90e000701e701acbd02000601e7019b1ea1230c9f06001a01e701c4010200000510220e1a03050c240d0b010c000000150404011810020e101818160e0b01011026000a07e8010ca328fd09861c8ea1df91d510eefad2d7b30c868ebb87c907d5ac8ea7dd05cfd3c69d9102c78eda8d9f01c4a2b687f966e7aecda72eddc3dda91c84f5b7ff09aca792d508dd80b88308aea481dd02f4aae88102e4e1ab9f01dfb3a4e75d000906a401eccfa303000901bd01eaf98502a4b4f57be5816edfe924f5a31eab8b16939516000701bd01adc902000601bd01af1ea1230ca306001a01bd01b901000601bd01ab298509861ca0cb929c8d10f9f9f1aabb0c8dfbd0f9e107daabe287d505d3a8d0b8e902c8e3f682c701c5a2ad9b9167aab0888f2efbfec9c11c9798dfa709b2b2f58d08e2d8c28b08b3ddd1d502f69dc0d902e6c9f0c701e0c4f3cf5c000901bd0182d7ab03000901bd01ee8cbd03000501bd01b5d96fa881258dab1eab8b16a1cd0e000701bd01afe102000601bd01d71ea1230cab06001a01bd01a301010000000caf298909861ca9dfebe1a910ffb9c0d3ff0c91f29bf2ed07dcebcbf7d105d59395c6d502c9cec3fd9b01c5e2a8e4dd67cbf0e5c32f8b9bffcd1ca0aab2fb09b5b8e6a908e5c4c78f08b6bab9d102f796ed8502e7be939b01e18ddb8363000801d801228ddbaf04000901d801efd69902a4b4f57cde856fcc8d2599af1eab8b16a8e916000701d801b0ed02000501d8013deb1ea1230caf07001901d801149901010000020b040201110718146417011303021802171219000501d60101070081000013f502000cbd299709861cc9e8a593cb1192d896a5ad07e5cafebfc305dbc887b78f02ccc3d4eac101c7c299a6a768c193acb92fc0c2fcf71cc0a897e109c08db2cb08efbed8dd08bfffa5c302fabfc89f02ead58cc101e38cc4f961000801d20120fc8ce304000901d201f5989b02a4b4f57deb9f70cab725c3bd1eab8b16c28b16000701d201b4d702000501d2013eb11ea1220cbd07001a01d201f401020000180e21011008060f031818020c0802011016000701bf0113eb02000cc1299b09861cd2fcfed8e7119897e5cef107e88ae8afbf05ddb2ccc4fb02cdaea2e59501c88294eff368e2d489ed2fcfe0b3831cc9b9ebb509c393a3e708f2aadde108c2dc8dbf02fbb8f4cb02ebc9af9501e3d5acad7dd2dea33ad1a3bb2186d5df0ffef2b308b097ad04f6e1f702a4b4f57e93cb70eec325cfc11eab8b16c9a70cbac90688cf039ce101d3e76ef932b71ea1220cc10a8b09d50983038101e701a5694d372321150f0b070503011313ea010201b800290101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block52 (.nil))
      25 2645 0x111a080a12041c0301151d0c0a010e0f000a069a010601d90119fbb4e0f58d0fca8686f9bb0b90a8f2d6e1078ab1a688d50598d7acfde903dae2fbc7cb24000601b501029ceeca91ad06000601af010181bdf393c306000501a9013cb6bea2db05006501a401270bab03001a02f801db01000502f801f29ea2dfa70bab2885098602ae90b7adc701b5a3bae8915efa98db8f2b94d186c119f2e3eaa708d0f6ce8d0887d7a18b07dcc3d2d502d7f2b5d902c9c19bc701ceab86cf44000501d401e3d7c51fa1d6ab12e180cd09b5888d04bbd5bd02c8d3d572aad96dc6c7228cab1eab8b14bacd26000701d4018ce102000601d401d71ea11e0bab06001a02f801ed010300000006000601d90119ffff8dd7db0fcce5eece9d0b92a49893a7078bd19b80d30599cccfc4df03dbb6ddb18d24000601b501029da0eb9dbb06000601af010181d4dfa4d506000501a9013cc192eefd05006501a401270bad03001a03a201d3010bf3024dfffda987910bad2887098602aec5deaaf101b5c3b8ccf75f8af989e92b9c9fe1c719f7acd49108d2b9c6db08898da3cd07ddf286d302d8af8bef02c9fbacf101cecfbaa97dd2dea344efe8e31fa798ad12e4a89b09b6dcdb04bcbaab02c98dd372beef6dd9f12292ad1eab8b14be9b75000701fe018da702000601fe01e11ea11e0bad06001a039c01e901030000140602022d030b0706150317190d010b1000000008101c02032b05080d032d0425000b0388010601d9011a8dde93ffc50fd585a5ccc30b989688c8f9078fb0f9e8cd059cacb799c103ddb282edd302afe5d3a2ef029eb7cec1e530000601a901018299a3d88b06000501a3013ce190d3e3050065019e01270bb303001a038801b9010be7024ea99abbfecf0bb3288d098601b6a3b1fba95fbd9a95f72bb38bf2d91a858791cf08d782b0c5088dafab9307e1fda2cd02d9e58eb102cba9e0ef01cfbcd5b77dd2dea345949cbd1fb7deb312ee9f8509bbdac504bee8f502cabbcd72fbb16e93ef22a4b31eab8b14c9856f000701ea018ef902000501ea0138ff1ea11d0bb307001901ea010bdc0103000001031009306a0e18160411060c13000b0bbe01bf289909861aa99ca0cf990fe5c493c98f0ba3f9e9b49d0796f0b7b8c105a1ec86c38503e1a8cde6df02b2a5bd92eb02a0e5958ab901b7e3a4d88d0183a2acbef760a1dcae933da18c9daf2be0e494fd1aa0bc8ccb08e09484990895f3ba9f07ea93dac102dcd193b502ce86c8eb01d1978bd35f8abfbd77000501d501d8eabf03000901d501c3c68902a4b4f573f4b567d9bd22c8bf1eab8b14ded916000701d501929d02000601d501bb1ea1270bbf06001901d5011787010bc90202000016e102000bc928a309861ac09080bc9f0ff3a399f0f90bade2a4e2fb079d908090b705a6b6b3a5d303e4cbb6f6a902b4b08085bd02a2e0bac6ff01b98399d08b018494c994d160f5be97d52c86eddc9b1ab7a89ddd08e7e2df9f089d81c6e907f0fbdeb702df80c2a302d0a99fbd01d2cd8e955fdd9ddb0180000501cc01f4b4c903000901cc01c7beaf03000501cc01d9a368b3db22e6c91eab8b14f0df0e000701cc0194fb02000601cc01ed1ea1260bc906001a01cc01e00102000016d902000bcb28a509861ac4daad9eed0ff68381c5db0bafddca9fc1079eaff588b505a7abd5ecc903e59f98dfeb02b4e5a782e702a392dbd38d01b9a397b4f161869ec6af2c8ebcb7a11abbf187c708e9a5d7ed089eb7c9ab07f2aa92b502dfbd98b902d0e3b0e701d2f1c1ef5fede3e13ad1a3bb1ff9f6cb7e000901c901c8a39d02a4b4f574edb968c5e122eccb1eab8b14f4ad16000701c90195c102000501c90139f71ea1250bcb07001a01c901d8010006039501cf28a909861acdef86e4890ffbc2d0ef9f0bb3d49598cd07a0efdef8b105a9969afab503e6c6dcb2ef02b5cff4fdbb02a3f79deba901b9e392febd61a7dfa3e32c9dd9edad1ac582db9b08ecabc98908a1a3ceaf07f586fab102e0b6c4e502d1d7d3bb01d3baa9a3608eefed6c000501cc0184facf03000901cc01c9ecf903000501cc0195e568e9ed22f8cf1eab8b14fbc90e000701cc0196cd02000601cc018b1ea1250bcf06001a01cc01c90101000016c302000bd128ab09861ad2b9b3c6d70ffea2b8c4810bb5cfbad59307a28fd3f0af05aa8bbdc1ab03e79abe9cb102b6859bfae502a4a9bef7b701ba8390e3a361b8bfd2bd2ca5a8c8b31ac9cbc58508edeec1d708a2d9d0f107f6b5aeaf02e0f39afb02d291e4e501d3dedcfd609fb5f376000501c9018abcd103000901c901cad1e703000501c901a9fb68fbf322fed11eab8b14ff970e000701c901979302000601c901951ea1250bd106001a01c901c201000507f7010bd528af09861adbce8d8bf31083e287edc50bb9c685ce9f07a4cfbde0ab05abf682cf9703e8c281efb502b6efe9f5b902a58e818fd301bac38cacef61da80aff12cb4c5febf1ad2dd98d908f0f4b2f308a5c5d5f507f99296ab02e1ecc7a702d38687b901d4a7c4b160c0c1ff6d000501c30195c0d503000901c301cc9bc302a4b4f575d2a7699fff238ad51eab8b1586b316000701c301989f02000601c301a91ea1250bd506001a01c301b301010000000bdb28b509861ae9ad93b3dd108c81beebeb0bbfb7f683f107a8af9cc8a505aed5eaa3f903eabda7abfb02b88fdeedb701bba385dba1628ca1bbff2ccbb28fd11ae0b7d69708f5bd9cdd08a9e7ddbb07fd9db2a502e3a2c9e902d4b4bbb701d594dfbf60f294916d000501eb01a686db03000901eb01ceca8d02a4b4f5768ee969d691239cdb1eab8b15919d16000701eb0199f102000501eb013ac71ea1240bdb07001901eb01169d01010000011a0f0601022b050f05041803090c01100000003006300e1a081d1201010a25000a04ca010be728c109861b84eba083b1109cc0ace8b70bcb9bd6ef9507afeeda989905b495b9cdbd03eeb3f2a58702bacfc8ddb301bce2f8b88562f0e3d49b2cf98ab1f51afbecd19308fecef0b108b2abecc70885b3ea9902e68eceed02d791a3b301d6ef95db61d5b8b567000501c001c792e703000901c001d3a7a102a4b4f57787ed6ac2b523c0e71eab8b15a6f116000701c0019d9502000601c001831ea1240be706001a01c001f30101000015cb02000bf328cd09861ba0a9acd38510acff9ae5830bd6ffb7dab907b7ae97e88d05b9d588f78102bd8fb2cdaf01bea2eb94e963d5a5ecb72da6e2d4991b97a1cc8f0987e0c48508baeffbd3088dcaa28d02e8fad3f102d9ee8baf01d8c9cbf762b8dcd96a000501c001e89ef303000901c001d884b503000501c00180f16baed923e4f31eab8b15bcc50e000701c001a0b902000601c001bf1ea1230bf306001a01c001ca0102000015b102000bfb28d509861bb2d2dfddbd10b7feb9b88b0bdeeccdccd107bcadebc88505bdaa9392d902bee4cec2d701bfa2e2a8816498a7a79f2dc59dc0b11ba9c4f3b7098deca6bd08c0c885db089383f28502eaedacc902dbd6d0d701d9db9adf7dd2dea33ad1a3bb20fea6fb0ffef2b308b097ad04db97ed02a4b4f578d1c96bf6f123fcfb1eab8b15cafd0cbac90688cf03a2d101d3e76ef93be71ea1230bfb0a8b09d50983038101e701a5694d372321150f0b070503011315b0010201c3002f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block53 (.nil))
      22 3191 0x606021502011a3e20020e08020d000b18c0011af50200040006028a0118c8e18eefab0edeedbc8fcd0ac3e0bd9db712000c01f80103c1a094b4bd06000601f201028dc6bfb98b06000601ec017ac2f9f78505000501e7013996db84ad05001901e2010503b5010a01dd010503b5010501d80101bb89fb8705000603b5018bbaf6db0185d0a1857dd2dea358dfd7975584c3c915000503b5018ab7b33eadfead3ad1a3bb0b003501b001320add03001a03c901f4010dbb0249daa3acce810add27b7098606d9d4d5c1a304f4f9e9afef029df1c795e101abc4918d8759eceabdd928ebd3a7d718c0cbcb810895c3eeab07d09cbefd07a7b1e7a302c5b494ff02b7e5f7e101c39fa6997dd2dea3418ab7b31dcac7dd11dff7eb08f4a4ab049cf7fb6e000502990197ff61bca720a1dd1eab8b13adeb08e6a50688cf02f7b7170006029901d11ea1200add06001a03d801ba010400000006000602ad0118db8ac1f9e30ee9ecdae2d50acbcdd38fcf12000c029b0103c3ef9bdac5060006029501028f8fc3e9c3060006028f017b9eaabbcd050005028a0139c1adb5b50500190285010506db010a0280010506db010501fb0101bc95be9f05000606db018ca2f8930186b3f5cd7dd2dea359a1efaf55c3f9b14ffabbff41bafcab3edcbfb53ad1a3bb2ee0fdb12ce6d1ef29f0f4e11de0cfe51cc1a8bb1c86feb73d003101bf013701001b01bf011ac3010904040211200603051002050b0e020110054a919fc5eda90ae527bf098606ded4a9a19b04f8cef3cbc7029fc6e38b8901acc488a09f5aafebf8c1298a8e93ef18d2eef2a9089bcfd0e307d5f4c98507acebb79b02c7a6edd702b9cebd8901c4b0f5817dd2dea33edcbfb51de0cfe5118dcbbd08b097ad04a08bb302a4b4f56ce8d761bca720b9e51eab8b13bca308eced0688cf02f9cf019a000501d30135f91ea1200ae507001901d3010da10200050383010601d8011984a7d4f1a10f82caffddc70adda3a4b0c512000c01c60103c9e18c909706000601c0010292d3edd6c106000601ba017cebf7d5ef05000501b5013aa1a6e3e705006501b001270af703001a03c901db010cf9024b8cf6fed3e30af727d1098606e9f3c5d9890580eeaac9ed02a3a6c1f38301aee3f4abb55bc6cf9ceb29ced2c7a518fbfeaae308a9aa8ea107e2dadfd707b98d8b8902cbc8f59d02bdd9d98301c6f8c6ab56000503c301a897b91e92a1f7128afae10989f0a104a7979102bcf0896e9e9d69d08320eff71eab8b13dce126000602990102fec503000502990136d31ea1200af707001a03c301ed010005159e0106029e01199b9bb4dea70f90aa8685b10ae78bdfdfa306f0938eb0ff18000602860103cd83f59fe10600060280010294cf93938706000601fa017dde94abc905000501f5013ad6cde19105001901f0010503f7010a01eb010503f7010501e60101bffde9b305000603f7018f8efd97018990ddc909000503f70189c48357a1f5dd4ffabbff42e4edcf3fffa3913ad1a3bb2fdaa9dd2ddaf4c31f000503f701adec811d8ba79f1ccfe5eb0b003101aa013701001b01aa0119a5010cd3024bd1d29e9af50b8127db09860585b8d7acbb02a5b184e5d501b083e9a3b35c9ab186ad29f4dc8ec31992eabbf508b0f8e9a707e9e8eca107bff58eff02cdf8a48b02bffcafd501c8aec8ed7dd2dea342e4edcf1eadec81129bc0e7099297a704ab8fb702bf91ff6f838b6ab0d5218e811eab8b13eee77c000702f90181a302000602f901851ea11f0b8106001a04a301d2010300001a040103021501021830180f02090a02060512180005160107130e081a140415110703180f0801011011000c0ab8010602ca0119bba3ee90c90fa3c8dbd6df0af4eae6878d06f8f2c0f8f118000602b20103d1cea282af06000602ac010297aefae7e906000602a6017efe89a3c705000502a1013ba19df6ff050019029c01050788010a029701050ab8010502920101c1f1fefd0500060ab80190c4ffd9018abf91c77dd2dea35bfdaead5890f3f31500050ab801b9e6a140d0d4ff0700050ab80196fff32e9585ed0700050ab801d4ba8f1db0a6d11cf499c51bd9b6db1ad3bed51990c68712b2d68911d097970ffef2b30d91f4ab0ccbc7b50bb688c909d1b397099de7c908b097ad0690f2833f002901aa01420b8f03001a038001dd010caf024cb1ebcab1db0b8f27e90986058bedc99cf502a8a695d2fb01b1e3d9e4fd5d8fd3cda32aaa838bed19b2e8a0db08bbcdb5c907f3e2fdef07c9b9faf102d1a0ffa502c393a8fb01caadb2e350000501d601b9e6a11ed4ba8f12b2d689099de7c904b0d1b902c2a7f17090a56bb7fb21b88f1eab8b14888926000701d601858d02000601d601cb1ea11f0b8f06001a038001ae0103000018cb020009000601d80119c4b8c7d5e50fa988ab80a30af8e1b1809906fbb2aae8ed18000601c00103d2f5e5d5b306000601ba01029893bd808506000601b4017fabe1c5eb05000501af013bb6c78fc305006501aa01270b9303001a039b01ca010cab024ccda9d781af0b9327ed0986058dd88eaae102a990e3cdcf01b2a3d5aec95db194aad72ab9a0c1f919bbf9f4af08bed3a6e507f6cf82f307cc96e2ed02d29aabd102c487cbcf01caf69a9750000501f101d288dd1edfbe9312b9a5a509a190e504b29b9502c39bed70b8d16bdecf21c4931eab8b148fa526000801f1019901000601f101df1ea11f0b9306001a039b01a50104000074042f1917120507130c01010a12000903af0118c1020004000601dd0119c982f4b8b30fabe892d5850afadcd6bcdf06fcd29fe0eb18000601c50103d3c9c7bef506000601bf010298c5de8c9306000601b9017fc2cdd6fd05000501b4013bc19bdbe505001901af010503b0014c01aa01280b9503001a03f901c0010ca3024cdb88dda9990b9527ef0986058ecdb0f1d702a9c68acaf901b2c3d393af5dc1f4d9b12ac0ef9cff19c0c2de9908c0969fb307f88585b507cdc596eb02d2d781e702c4c1dcf901cb9acdf150000503f901de99fb1ee5809512bcccf309a2e5b304b3808302c3d5eb70cce76bf1f921ca951eab8b1492f326000702cf0186df02000602cf01e91ea11f0b9506001a03f901a0010400000201142218181502011802150112000714012b1d050b0e0c0104010c0c1818010e0f000c09f0010602a60119d297cdfdcf0fb1a7e1fec90afed3a1b5eb06ff9289d0e7180006028e0103d4f18b91f90600060288010299aaa0a4af0600060282017ff0a5f9a105000501fd013bd6c4f4a905001901f80106efc393f505000a01f30102a596b1a705000501ee0101c3a0b2fb01aff3eab10191c781bf018bbbdba17dd2dea35cd08ccb58e097954ffabbff43f6bcb7418ae6a93ad1a3bb30c2ab952ebec98b29f0f4e11ef084991dcadd871d8e99f31bf2abed1ad3bed550003101aa01390b9903001a03aa01ad010c97024cf6c6e9f8ed0b9927f309860590b7f5ffc302aab0d8c5cd01b383cedcfb5de3b5b6e52ad08cd38b19c9d4b1ed08c39c90cf07faf18ab907d0a1fee702d3d0ae9302c5b5ffcd01cbe3b5a57dd2dea343f6bcb71ef0849912c39c8f09a68ecf04b4c9df02c4c9e770f5936c98cd21d6991eab8b149a8f7b000702800187eb02000502800137fd1ea11f0b9907001a03a40196010300001112062b181105170225010106020201100000000f0817160410040b2703180c020b0e28000a05f7010601d90119dff6d4a5b90fb9c798fcef0b84c591ebbd0782f1e8b8e1059397ddd4a503d6ecb0cebf24000601b501029ac183c8d906000601af010180b4eaacd706000501a9013bf6c2d98f05006501a4012701001b01a4011891010c8d024d9fe3fcf0ab0b9f27f9098602abd0cdbdcb01b3e3c88bad5e95d6c2f32ae6f8e49d19d7aeefab08c7e4fab907ff9391ff07d4ad9ae102d586b0d502c6e4b3cb01ccd0d0b34b000501d4019af0911f80ca9f12cd92f909ab8cb904b6f8a902c5f7e171b1d56cd2cb21e89f1eab8b14a4f926000701d40189bd02000601d4019b1ea11e0b9f06001901d4010c8802000502f8010601d90119f2a087aff10fc4c6b7cff70b8cb2a7ddd50787f1bc98d90596ece7effd03d9bbb7f4c724000601b501029c8a87f99106000601af010181909af19f06000501a9013ca1958a9705006501a4012701001b01a40117ed010bfb024dd6e0968fd30ba72881098602ada5e9b2f301b4e3bf9ec55ed8d7fddb2b85b3d0b519e9d296d308cdf0dcf10884eb9c8707d9e6ead902d6f989ad02c8ccf8f301cde29f9b7dd2dea344cbb5891f96d2a712dab1b109b1def104ba8be102c7dfd97282ad6d9ff32280a71eab8b14b3b10cbac90688cf038bd501d3e76ef938c31ea11e0ba70a8b09d50983038101e701a5694d372321150f0b07050301130bf6010301a800270101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,true⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block54 (.nil))
      15 2192 0x1818019005080c0e05011d0a0c000903d6011f8d020004000601e20117a8b6eff48106000601dc0109ff859dd6a506000c01d60103aaacb4c7b706000701d001ffe7b991a105000601ca0174a3b19f8f05000501c50136a1ca978705001901c0010503d5010a01bb010503d5014201b6012901001b01b6011f8c010fc90245f9a4cfdc830a9726f109860dfed48ff8e706adf7d8d9e904d4f1affdcd028fa7f2f3a301a2e4dec59555a2bddb8b26e190b58517a0d6d38307e09cf181079eb9e6f706f7d9cbe902b4e8ccfd02a7f399a301b9a594cb549cc3c53de1dc991c89c19710ec8dc108ba93810481adf102a790e966d5fd62b0a31ecf971eab8b12afc108acef068feb02e4a501d5e36aa732f31cff210a97019d001a03f001c6010400001e020214061802131105052612060714000507b0010e040332011b0c04290309190c0d00071601090301031009012a06260a1802170e0f000c14bf010601fd0117b1cbc9b99d06000601f7010a82fbe8cfb106000c01f10103abd3f89abb06000601eb010280cbfba9bd06000601e50174d189c1b305000501e00136b6f3afcb05001901db01050788010a01d601050788010501d10101b28af0e105000610ea0184e0eaed7f9a87b37dd2dea354bdcfd150f9a7cf14003901b6012f01001b01b6011ee7010fb5024694e2dcabd70a9b26f509860e8493dfa2ab06b0b7c2c9e504d6dbf58bb9029092c0edf701a3a4da8ee155c3feb8bf26f0adeb9117a9e8a6d707e3a2e29d07a1a5ebfb06fab6b3e502b5e1f9a902a8e7bbf701b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08bdbc9d0482f7cd02a884e566fea962d6f71edb9b1eab8b12b6dd08b09306929f02e5b101d6b76aa733871cff210a9b019d001901da010fb301030400060ab3011dff020004000601d80117cd89d688f106000601d2010a8edfc9bad506000c01cc0103afcac393c706000601c6010282f9c1f29106000601c00175da92a89f05000501bb0136f6eef99705006501b601270aa703001a03e201fe010f8b0246e79d829ad30aa7278109860e94d2cd9ef706b7f78099d904dc9bc4b4fd0292d2aaddf301a4e4ccebc556a8c0d0db279e868db517c59da1d307ecb4b5f107a9e9fb870782ccebd902b8cdfead02abc4a3f301bbc8b29b55a0f3f53ec2e6891cb5d1a71186cab108c7b7f10487d4e102aae0d967f7ad63caf31effa71eab8b12ccb108b9ff0699bb02e8d501d8b36aa733c31cff210aa7019c001a03e201ff010400000904020a15111e170203150f0c020b0601051200000004032905030215036b08051b1806030306042d000803cc010e06061b192f0f0502021313010601041011000a0db5010601e70117d1d482ebbf06000601e1010a90daeef79b06000c01db0103b09ea4fd8906000601d5010283abe2fe9f06000601cf0175f0feb9b105000501ca013781c3c5b905001901c5010503b7010a01c0010509e2010501bb0101b3ff86ab05003d01b6012a0aa903001a03ad01ed010ef90246f4fc88c2bd0aa9278309860e97b2b4f3d906b996f591d704dd90e6fbf3029387d1db9d01a584cad0ab56b9a0ffb527a5d4e8bb17c9e68bbd07edf7aebf07ab9ffdc90783fb9fd702b98ad4c302abfeb59d01bbece5f555b1b9fb3ecef7a71cbb93a91189f1ff08c98cbf0488b9cf02ab9ad7688bc363de9d1f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6aa733cd1cff210aa9019c001a03ad01f6010300000204022f020114581527160a040202040401121800090a81011dbd020004000601dd0117dfb38993a906000601d7010a96ccdfaced06000c01d10103b299cab9cf06000601cb010284c2c6a2c906000601c50176b5c2ece705000501c00137a1c1aa9f05001901bb010506ab014c01b6012801001b01b6011dbc010ee102479e999bb9fb0aaf278909860e9fd1ebf1ff06bcf6d3f9d104dff0ced0d50294a7c6d39b01a5e4c3fedd56ebc28bc327bcc0f9cd17d7c0c8fb07f2c098a907afc2858f078886bbd102bac0d78502adace99b01bcda81837dd2dea33ef3ab811ccbd9af1193e8e908ce8aa9048ae89902acc8d168c88564989b1f97af1eab8b12dae908c0c70688cf02eaed01d3e76aa733eb1cff210aaf019d001901ed010ede010400000304020a04090126091930080e030e15000506d80101070081000000001bc302000c000601d30118ada3829fd70eceaece93810ab7fcdcb29312000c01c10103bda9c9bbb106000601bb01028b98f8f0b706000601b50179b9f1909905006a01b001260ad103001a03bd01c2010df1024987e986df850ad127ab098606d29597f1af04efba9a86ab029bb1dda5e501aa849eb0a35988a8a5bd28bdfb85b318a596d085088cb29ad707c7d8aff1079f9bafaf02c2c88ffb02b5898fe501c1c4effd56000503cc01c1cfff1da9bbd111cc8a9708eaa8d704989ae702b4a2af6b9efb66e0e51ffdd11eab8b1398970cbac906b2dd02f49301dfa56ef935951ea1200ad13b001a03cc01e1010400000006000602a10118bb8288c7c10ed6ce8591a70abdeecce7e512000c028f0103bfa4eef7f7060006028901028cafdc94e106000602830179feb5c3cf05000501fe0138f6dd9fc705001901f90106efc393f505000a01f40102a596b1a705000501ef0101baa1a8d501aff3eab1018aecf5d1018585c1cf7dd2dea358ae858554d4fb9b4ffabbff40e683d93e8b8dc73ad1a3bb2ea4a79b2cacc0c538003501bf013401001b01bf011b9b01040103021a071c02011109050a050202100549b18699d6c30ad727b1098606d5f4f6d9a904f29a81db8d029cd1d29de301aae497ded559bac9b1cb28d4e796c518b2f18dc30890fb84c107cbfab7b707a3a6cba902c3fe92bd02b6b7c3e301c2b28b8b7dd2dea340e683d91dba81d711d6818108efa6c1049ac9b102b5d0a96bdbbd679ae3208fd71eab8b13a3810cbac906b6ab02f5e501e0a36ef935b31ea1200ad70a8b09d50983038101e701a5694d372321150f0b07050301130dcd010301c300190101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0x10f10200050601e30100052101d3020f0217081c0722010101290502041302100510d10203000010c91c00050601b30100050601a1010005060199010005060195010005220193022d13080413011007011501010130020b030701011405020000108d02010000108b2300050601ff0100050601f10100050601eb020100000fe3021d060b532c070408010407010c050200000fd1020c171c043b0c191a08050fcf020f02020504062512181f14040d0a010110050400000fcf02701019271403310f010107010c050fcd5100051901bd020b04141408101d031814070c09010e050fbb020300000fbb02011c00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block56 (.nil))
      35 307 0x12ed0212050217100915021120021401020e0512eb1500051d01e1026f09150304100301181701042c040e030103120512df1800051d01d90219012d05180f020601180901020b010d0b01120512d51800051f01d50100051f01a502051220100811020101290a0414010e0512a302030000129d1a0005060199020100001287020d0301031305042c163218010c0512851800051901f1020410031004051c291919010202150e0511ef1400051d01ed0100054c01dd02121d0e0f2c1b19060b0105020c0511db1200052f01cf02023001061301541b3b0a010605011000064701c5020e0305020e0847330f02020401010e0511c30203000011bb1a00050601b101000506019501000506018d020100001187020c0119011804271a0311070c010c0e05020000118302011f00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block57 (.nil))
      36 301 0x15b502010000158f021a0302050e04061c1418081017010d090201121c00055c01fd020e0508292e010115031a0a0507010e0514fb1400051f01f102100207151b011804140e0a18020a060301010101140514ef0203000014e12000050601c90100051e01bd02060a042b011305173001020b04050102100502000014a702010000149d1f00055101f90211031e0f0503012b0414052402040601100513f7020401011605140f030a780c1d140c0e0513f50205000013ef021502190f091811020302110502180d040701120513eb4600052101df0100052101db020c01072602040b040b5e1c1818160201100513d91600052d01d10100050601c30100050601bd0201000013af0213050418040f050e1e011b1301061007100513ad02030000139902012400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block58 (.nil))
      36 314 0x19ab0200053601e3021a041b1205040e0a17012010020a0a010101120518e10228021305300f0702200508012500054b01df0100054b01d10201000018c7021d01054f0f02012e020c010901020e0518c10203000018b302181a04111b14042b05020f0105020e0518b1021909030c150318300401070a02010e0518af020500001897020c020a153102112f080205060b015b00063b01f30100051f01e10206230d2d1a010f090a02010104070e0517dd0203000017d90201000017bf020617041f0c081113090318020b0c0e05020000178d022d0312061701100817011107180d04050201120517890203000016e55300050601dd0100050601cf0100050601c70100050601b90201000016a30201000015f7020104020f2019100104020117190d040301010102140502000015cf02012b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1291,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 259 0x10f10200050601e30100052101d30231030711170111050101300208020805100510d10203000010c91c00050601b30100050601a1010005060199010005060195010005200193021435040e1e0501090f01150601050707011300063801108d02010000108b0800050601ff0100050601f10100050601eb020100000fe5020d06191701100c130118150307020802050112050200000fd1020c0a0310130d110711071815030c090410050fcf021501030b0917050c0518330403060e0210050400000fcf020b0d01181401070f1a0101012c0f0c0210050fcd6300051901bd021c01070f1d2904031701170a030d0e050fbb020300000fbb02011c00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1291,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block60 (.nil))
      35 326 0x12ed02120a04180a260f09141b010208090204100512eb1700051d01e1024118070c0804061211040201181816010101120512df1800051b01d9020d250b0c010b0c10060219210a010401100512d51600052301d50100052301a50207070c0c1404180a0b1106040b0d0a060801120512a302030000129d1e000506019902010000128702780f2510040b0a02240d020208040801100512851c00051b01f10243050414180f14060502181b13010101100511ef1600051f01ef0100054e01dd02061911060d1f0301012801021d010e0511db1400052f01cf02240c0a090b27010505010d0101010e1100054d01c5021c22020c0c1d03340205090107010e0511c30203000011bb1a00050601b101000506019501000506018d02010000118702040d020104040f1c01111f1818090b01010101011405020000118302012500450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1291,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block61 (.nil))
      36 294 0x15b50201000015910207110601180204116b08040215270c01100502000014fd0204071a0b0c30121d041402010c0514fb3100051b01f1022405060512020c0c0c0c181818020f08100514ef0203000014e11c00050601c90100052901bf021003131e3611290601020a0514bd0219130a192c04151c02070b050c0504000014a902010000149d2a00054b01f902640d1f0f091404150317190b07030301100513f7021508034812040e1d030d030b01010e0513f50205000013ef02090518290160190e29090f010c0513eb4000051f01df0100051f01db0219020302180d201407141b1101080e0513d91400052b01d10100050601c30100050601bf0201000013af02040f030211130b310c270e0502010e0513ad02030000139902012200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,2,true⟩,⟨1291,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block62 (.nil))
      36 340 0x19ad0200053601e5027107161a072801130518021005020e0518e10208040116031107020f040360170128120e01120518df2b00054f01d10201000018c70203020e0a0a0d191107300207010804010101120518c10203000018b3020e08042b062b0315061a0f080c0518b10206190718181818130308030902020201100518af020500001897020517031e120a0d161b02070b02030e6000054101f30100051f01e10208171620170101111f09090303010e05171300055e0117d90201000017bf0204060806151b0d0b1601011701130502070d01021405020000178d020a02060e094d0101161a090106060201100517893900052101e50100052101df021d03220b031712051703220601040301100516dd0203000016cf1c00050601c70100050601b90201000016a30201000015f90278110715030821070a0e16020207010f100502000015cf02012700450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1237component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,true⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block55 (.cons rankEight1155Head1237component_11Block59 (.nil)))
      25 2173 0x70dec0101e9bcaaad9ef74de9b8e4b4fd48d58dbf839b1300060fa501189caf9581890600060dcd010ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd1e00050de40128a1edfead0500050de9010886e2e6890500050de401050dee010501d101420dee012601001c0dee01cf01010300090ff00101ea98bfb3ff934e889591aab148f1e595e2c7130006128b0118a5f787a0ed0600060fd1010ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef11e00050fe80128b1e0c1a10500050fed010889f9d9ed0500050fe801060ff701b1fcc7030043128a012601001c10bf01a9010100001f9702000a9726f1098601eac6c9f7afa14e97c3a7e58b49809181929d45f9a4cfdc8318aadb80b0df17a8b6eff4810ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb55a2bddb8b28b9d9e2db17a0d6d383088bc593df07e09cf18102b4e8ccfd70000701d101a594cb549cc3c53de1dc991c89c19710ec8dc108ba93810481adf102a790e966d5fd62b0a31ecf971eab8b12afc108acef068feb02e4a501d5e36aa732f31cff260a9743001a0ac9019601000604f6019b26f5098601eba2defe8fbd4eb69fd4dabf499ce8d7f1c94694e2dcabd718b4a2f2d0c317b1cbc9b99d0ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff55c3feb8bf28c9cca5cf17a9e8a6d7088edc87c307e3a2e29d02b5e1f9a966000601d101b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08bdbc9d0482f7cd02a884e566fea962d6f71edb9b1eab8b12b6dd08b09306929f02e5b101d6b76aa733871cff260a9b44001a01d101f101010000000aa72781098601edb79e92b0914f92b4dbbadb49f2efdc8fcd46e79d829ad318d0fac9afef17cd89d688f10ee3e392b6a906dbf2f18d8704f6cbdbbce3029ed0fb84ad01abfdb09c9b56a8c0d0db28f9a3eeab17c59da1d30898a0e2ef07ecb4b5f102b8cdfead6d000701d401c8b29b55a0f3f53ec2e6891cb5d1a71186cab113000501d40187d4e102aae0d967f7ad63caf31effa71eab8b12ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa72b001901d4011e87010100001df702000aa92783098601ede5a8d5e09f4fa1e2f1f5b54a819bc7bfa346f4fc88c2bd18d5dec2bfe117d1d482ebbf0ee6d2a7f38706dd99e3cbc904f7c68da6ad029f88cbeec301ac9ee0dbf556b9a0ffb529819d8fe517c9e68bbd0899ec9ce107edf7aebf02b98ad4c371000601d101bbece5f504000501d101cef7a71cbb93a91189f1ff0b000501d10188b9cf02ab9ad7688bc363de9d1f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa92b001a01d101f601020000000aaf2789098601eeefc89ff0c94fcfedb5a5c34aac9f89cea5479e999bb9fb18e48aadefb717dfb38993a90eef9fe8a9a137000601d40104fab5a2e38b02a0afbead8501ad82f29b8356ebc28bc3299988f49317d7c0c8fb089ececab707f2c098a902bac0d78502b1fcc7f901bcda81837dd2dea33ef3ab811ccbd9af1193e8e908defeb3048ae89902b196eb68c88564989b1f97af1eab8b12dae908c0c70688cf02eaed01d3e76aa733eb1cff260aaf7a001901d4011dc5010100001bcb02000ad127ab098601f4fefb99a2b751d4feb38bbd4ca088aaf8db4987e986df8519b5adb8fdc918ada3829fd70fa081d5b1df09f3a1bceb81058ad5f1e5f502a7e19cb9fb01b1baaad5fd5988a8a5bd2aa096aced18a596d08508b9d1a2c9088cb29ad702c2c88ffb02b5898fe501c1c4ef7a000506a00140c1cfff1da9bbd111cc8a9708eaa8d704989ae702b4a2af6b9efb66e0e51ffdd11eab8b1398970cbac906b2dd02f49301dfa56ef935951ea1260ad13c001902ae011bca010200001ba3020100001afb021e061101041901291f14040208040301060112051af9020300001acb0201000019e1020133001f01011003d5010601d801179ad7e9cc9706000601d20109f993ada0d306000c01cc0103a8b18f8af106000701c601fed0d5ecf705000601c00173deecebd905000501bb013681ccb2a105006501b601270a9103001a04a201c5010feb0245d087bce4c50a9126eb09860df6b4d8fac106aa97f9f1ef04d291c8a8eb028e87fdfba501a284e596e354f09ccefd26caa4a3f31792fc95c507dbd48797079a97dfb106f3ceafef02b3b2cabb02a6c4e5a501b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708b5959703feffa702a5e2ef6699bb61f6a51ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56aa732d51cff210a91019c001a04b701e2010300000a02040603012b05300e05052005010204030101141a000518010604010104090b0423201d18020a0205030312130005100130082d04390c010201010a000000000f000c03f4010602ba0117a3ecc391b306000602b40109fd89f899df06000c02ae0103a9d8d2ddf506000702a801ffb598859305000602a201748cc58dfd050005029d013696f5cae505001902980106efc393f505000a02930102a596b1a7050005028e0101b1a29eaf01aff3eab1018492e9e37ecfa7fd7dd2dea3548bfdbf50c9dfa14ffabbff3dd5cafb3b8bb4e53ad1a3bb2c86a3a12a9ab7ff29f0f4e11c83ff951aedf58b1ad3bed51ab6fbc719a9bb994f003101cb013901001b01cb011f9f0101020103020213220c37040601020d19180801040301160545ebc5c9b4990a9526ef09860dfbf4a8a48506acd7e3e1eb04d3fc8db6d7028ef2cbf5f901a2c4e0e0af5591ddacb126d9c1d9ff179c8de99907ded9f8b3079d83e4b506f6ab97eb02b4abf6e702a7b987f901b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308b8beb30480c98302a6d6eb66c1e7629cf91ec9951eab8b12abf308ab9d068ed102e3df01d5b96aa732e91cff210a950a8b09d50983038101e701a5694d372321150f0b07050301130fcf010301cf000b0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1237component_11Block64 (.cons rankEight1155Head1237component_11Block63 (.nil)))
      25 1769 0x1fd102000a9126eb098601dfdaa9fc93e94ac8e3a9b1a345d087bce4c542dba4b4cbdb179ad7e9cc97169eb6e6eec90df6b4d8fac106aa97f9f1ef04d291c8a8eb028e87fdfba501a284e596e354f09ccefd26caa4a3f31792fc95c507dbd4879707b2ac93c902b3b2cabb02a6c4e5a501b8b7f9bd75000501d101bda8bf1bf8fb9110e296d708b5959703feffa702a5e2ef6699bb61f6a51ebd911eab8b12a4d708a7f9068c9d02e2d301d4e56aa732d51cff260a913b001a01d101d001000606ca019526ef098601e0b2d1c9cecd4ae69b98c4ef45ebc5c9b49942f5cfadad8717a3ecc391b316a79ab9e4ad0dfbf4a8a48506acd7e3e1eb04d3fc8db6d7028ef2cbf5f901a2c4e0e0af5591ddacb126d9c1d9ff179c8de99907ded9f8b307b5a1ddad02b4abf6e702a7b987f901b980e0f170000501d101d5cafb1c83ff9510e8e5f308b8beb30480c98302a6d6eb66c1e7629cf91ec9951eab8b12abf308ab9d068ed102e3df01d5b96aa732e91cff260a953b001a01d101a901000606ca019726f1098601e0dee5b0abff4af4f7908ed545f9a4cfdc834382e4e9dddd17a8b6eff48116abcca39f9f0dfed48ff8e706adf7d8d9e904d4f1affdcd028fa7f2f3a301a2e4dec59555a2bddb8b26e190b58517a0d6d38307e09cf18107b6dcc29f02b4e8ccfd02a7f399a301b9a594cb70000501d401e1dc991c89c19710ec8dc108ba93810481adf102a790e966d5fd62b0a31ecf971eab8b12afc108acef068feb02e4a501d5e36aa732f31cff260a973b001901d4011f97010100001ef302000a9b26f5098601e1b78cfde6e34b92aeffa2a14694e2dcabd7439d8fe2bf8917b1cbc9b99d16b4aff695830e8493dfa2ab06b0b7c2c9e504d6dbf58bb9029092c0edf701a3a4da8ee155c3feb8bf26f0adeb9117a9e8a6d707e3a2e29d07b9d28c8302b5e1f9a902a8e7bbf701b9edfbff78b283bd3df9fed51c94c59b10f2dcdd08bdbc9d0482f7cd02a884e566fea962d6f71edb9b1eab8b12b6dd08b09306929f02e5b101d6b76aa733871cff260a9b01bb001a01d401f2010200001e8902000aa72781098601e3c083e6978f4bead6ccdd8546e79d829ad343ec90cce38d17cd89d688f116cedaeef6af0e94d2cd9ef706b7f78099d904dc9bc4b4fd0292d2aaddf301a4e4ccebc552daaf8785279e868db516c798bc8d07ecb4b5f107c2b2e9af02b8cdfead02abc4a3f301bbc8b29b7a000501d101c2e6891cb5d1a71186cab108c7b7f10487d4e102aae0d967f7ad63caf31effa71eab8b12ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa73b001901d1011e8801020000000aa92783098601e3ec97ccf4c14bf9b2c4a6eb46f4fc88c2bd43f9a68993e317d1d482ebbf16d38cd8b1a10e97b2b4f3d906b996f591d704dd90e6fbf3029387d1db9d01a584cad0ab52eab5dceb27a5d4e8bb16cbc8eae307edf7aebf07c3edcea102b98ad4c302abfeb59d01bbece5f578b283bd3ecef7a71cbb93a91189f1ff08c98cbf0488b9cf02ab9ad7688bc363de9d1f85a91eab8b12cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa901b8001a01d101f701010000000aaf2789098601e4f0d3818cd74ca5c6ab849d479e999bb9fb44a0e6bea5e517dfb38993a916e0a294e1f70e9fd1ebf1ff37000701d401dff0ced0d50294a7c6d39b01a5e4c3fedd56ebc28bc327bcc0f9cd17d7c0c8fb07f2c098a907c89dfcf702bac0d78502adace99b01bcda81837dd2dea33ef3ab811ccbd9af1193e8e908ce8aa9048ae89902acc8d168c88564989b1f97af1eab8b12dae908c0c70688cf02eaed01d3e76aa733eb1cff260aaf79001901d4011dc5010100001bcb02000ad127ab098601eadfa3d3c0a94e9fe19beae34987e986df854680d3c0e19b18ada3829fd717aaf195cb890eceaece93813b000701da01efba9a86ab029bb1dda5e501aa849eb0a35988a8a5bd28bdfb85b318a596d085088cb29ad707e185b08902c2c88ffb02b5898fe501c1c4effd7dd2dea340c1cfff1da9bbd111cc8a9708eaa8d704989ae702b4a2af6b9efb66e0e51ffdd11eab8b1398970cbac906b2dd02f49301dfa56ef935951ea1260ad179001901da011bca010200001ba3020100001afd02000add27b7098601ece89abbf0d54ef888e9a5c749daa3acce8146cfd4ab859f18c8e18eefab17c59c8eacb50edeedbc8fcd09bea0c9889f04f4f9e9afef029df1c795e101abc4918d87568be393c728ebd3a7d717bdb2a89f0895c3eeab07e9e68db502c5b494ff02b7e5f7e101c39fa6997dd2dea3418ab7b31dcac7dd11dff7eb08f4a4ab049cf7fb02a4b4f56c97ff61bca720a1dd1eab8b13adeb08e6a50688cf02f7b701d3e76ef935d11ea1260add0a8b09d50983038101e701a5694d372321150f0b07050301131afc010200001acb0201000019e3020101ea002f0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1237component_11Block66 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1237component_11Block65 (.cons (rankEight1155Head1237component_11Block48 hcut03 hcut04) (.cons rankEight1155Head1237component_11Block47 (.cons rankEight1155Head1237component_11Block46 (.nil)))))))
      30 1824 0xa9526f5098601e1b890a8def74b92dae2f4fd46958bccc39b42f5cfadad8717b1d999c18916a79ab9e4ad0e849bf5da9f06b0bb9e9db104d6ded1f3b5029093dfb4bb01a3a5b99fbd51c9f382ef26f0c4bead169fe5988707e3a7a68907b5a1ddad02b5e3ade502a7b987f901b9eee8a378b283bd3dfaa2e11c94d5cf10f2e6c908b8beb30482f9f902a6d6eb66fee5629cf91ec9951ebd9112abf308ab9d068ed102e3df01d5b96aa732e91cff260a9501b2001a01d401f1010100001edf02000a9726f7098601e1e4beb1d4ad4ba1bfbb9c8f46a2f2e9a2f94382e4e9dddd17b6a6a38bd316abcca39f9f0e86fdaed3e506b1dbf2a68b04d7d4ba9bf70290c9a68cd901a3c5ca87cf51d9f9d8d526f897dd9f16a495c6dd07e4eb92d307b6dcc29f02b6a0a88702a7f399a301ba93b1d17a000501d40186bb9b1c9a9af510f6909308ba93810483dfa302a790e967938762b0a31ecf971ebd9112afc108acef068feb02e4a501d5e36aa732f31cff260a973b001a01d401de010200001ebb02000a9b26fb098601e2bd9ac3bf994bbf88ebeab346bec1a2e2b5439d8fe2bf8917bfc0b6a0e716b4aff695830e8cc0a0c6f106b49d9ab7bf04d9c08aecfb0291b4b3bd9501a485ebd7f351fa8784a12787be9b8316acf6a48907e7f2ebe707b9d28c8302b79a9ccb02a8e7bbf701badcc4ad7a000501d1019eec8f1ca5a5c110fce3a708bdbc9d0485a9f702a884e567bbcb62d6f71edb9b1ebd9112b6dd08b09306929f02e5b101d6b76aa733871cff260a9b3b001901d1011eba01020000000aa72787098601e4c7aef8ffdd4c97e4fdd59f4791accfa0e943ec90cce38d17db8eefe0a316cedaeef6af0e9d88f6a09506bbe192ebdb04df82fce0870293f5dbcec901a5c6d0c8df52daaf878527b5b1d4af16c798bc8d07f189f7a307c2b2e9af02ba87fa9702abc4a3f301bcb7fcc178000501d101e7feeb1cc6c5a51190dce308c7b7f1048a89f302aae0d968b59763caf31effa71ebd9112ccb108b9ff0699bb02e8d501d8b36aa733c31cff260aa73b001a01d101d301000601d101a92789098601e4f3dd81f5934ca6c9d5fcb1479f93ec80c743f9a68993e317dfdbf9aaed16d38cd8b1a10e9feaaf99db06bd81e6f4b504dff8e588c90294aba2a6e701a5e6e1b0f152eab5dceb27bd84f3a116cbc8eae307f2cde3ed07c3edcea102bac4f4b902abfeb59d01bcdcc5ef78b283bd3ef497a51ccc8acb119486ad08c98cbf048aef9d02ab9ad768c9b963de9d1f85a91ebd9112cfff08bbd1069ad502e99b01d8dd6aa733cd1cff260aa901b0001a01d101c301010000000aaf278f098601e5f8e79cd5b54cd2f7def1e747c8c9c29fe144a0e6bea5e517edc3968acb16e0a294e1f70ea88eda86ad37000701d401e2da9e828f0295cbf6afc101a6c793e9a7539ac9de9d27d3fecff716d8d9f6e507f799a9cb07c89dfcf702bbfbe39f02adace99b01bdcaa1f97e9dbdd93f98e0d31cdcdabd119e838b08ce8aa9048d9f9b02acc8d169869f64989b1f97af1ebd9112dae908c0c7068c9d02eaed01d4e56aa733eb1cff260aaf79001901d4011d93010100001b9f02000ad127b1098601ebeaf6b4a1cb4ecea7bc8b9949b3a4aafb9f4680d3c0e19b18bbe1b8feb517aaf195cb890ed787a298d33b000701da01f2ad8bb2f1029cdaa88bbf01aae9b1d3d955abbb90e328d685dd8917a390909b08919adfb507e185b08902c48881e102b5898fe501c2b881877e9dbdd940e880ad1dbaf4c311d6c5f508eaa8d7049ad9e502b4a2af6bdee166e0e51ffdd11ebd911398970cbac906b2dd02f49301dfa56fbb35951cff260ad179001901da011b9e02000501da01f7020100001ad302000add27bd098601edf58ae9e28f4fa783cdf6854a868fd7b9d346cfd4ab859f18d7aff2bdf117c59c8eacb50ee7cff7f1f73a000701d401f7effda5fd029f9bd09cf301acaa96c4c5568be393c72983f996b517bdb2a89f089ab1eaf107e9e68db502c6f5dfad02b7e5f7e101c493b99b39000501d401b193891ddc94a711eabfb108f4a4ab049fb9e102b6fea36cd8ad67d4e120a1dd1ebd9113adeb0cbac906b9f902f7b701e1a16fbb35d11eb3260add3b001a01d401d2010200001aa302000ae527c5098601efa6c38db7e74fe296af92cd4abdaccab8cb4784aa9cc7f718e9e498e89917d6e3b497fd0ef2d5dbd88f09c3f2f59d8d04fbc79ec88502a0f1eafdeb01adaad9e58d56cbfdeadf29a2c691fd17cef3e2f708a0c19d9907efd1a0fd02c8e9c8b502b9cebd8901c5a5ded37e9dbdd941e1f4f11df2a9bf11f7e5d908faf6e304a2cf8902b8e69b6da9b568a28920b9e51ebd9113bca30cbac9068c9d02f9cf01d4e56fbb35f91eb3260ae50a9109d50983038101e701a5694d372321150f0b07050301131aa20102000019bd02020117230e58200f07020a270c0519bb020b0509140301110718170115031a0e0203010201140519b90206040805010413012b180514041802070f01120506029b00390101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1237component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1237,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1237component_11Block66 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false)] 1309 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1237,1,false)] 1281 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1237component_11_closed hcut01 hcut02 hcut03 hcut04)
