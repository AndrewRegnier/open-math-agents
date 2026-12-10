import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2_H4_R1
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
  private theorem rankEight1155Head1297component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1451,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2276 0xcdb2b91098614caf5bab2cf09add8a6978106eea793bbc5038f9db7b2ab01efc4ee84cd7dbcb9d1d339849a99bd229c8fdc8b0bb4859ed90a9498b3db098a9995a103b1b2e6c90383b3878b028484f0df52000601b301bdb4cf27b394fb1590dfe70b88e2f905d0b9ed13000601b3018bc972eedb269ddb228cab16f89d0e000701b301bcf102000601b301c72281210cdb06001a01b301eb01000505ee010ce52b9b098614db8eb4b0f109b586c6adbf06f3da91bafb0391d7c28f9501f181a7d5f37e9f94e3ed39b189b98322b785d5b50bbd81f1e70a9c97a5e50991abbf9f03b487e1f70385e3eab50285d1bae1019488dba74dfaaef127d294c515a1afd90b91bdc705d4f0d36a000501b00190fcf773b3af26bbe5228cab178aa30f000701b001bfcf02000501b0013ff92281210ce507001a01b001dd010103000610b301000cf92baf098609c3e386dabb06fec08db9e70396cbd7c8e901f3fa9af8bf7fe4cb88a13a8ae7f88f22ecf1c8890bcefb98830aac9589f9099fd0939b03b9b1d8d3038ac5b1890288eacee578b0bb8b50000501b001ead4b303000901b0018feead03000501b00192dfd374e7eb26f7f9228cab17aeaf0f000701b001c58b02000601b001dd2281200cf906001a01b001c301000504b801bd02000cff2bb5098609c898b3cead0781ded986a1039888919a8f01f4eba3f68901809fe893973aa5ddf1b922fd8590ef0bd4acb0a50ab0fae7ff09a3f4dfcd03bafea2d5038bfc9fef0289e5aeb378e8a0dd458cccdf25fc98f55b000901db01929eab03000601db01a3d5759dfd2789ff228cab17b9990e000701db01c6dd02000501db0140fb2281200cff07001a01db01bc010200001b04050e16092a04010103300f020101030101011400000008020131040f067b261a08010c2a000b09cb01832bb9098609cb91a6f0f90783f38bb99d039985e2a5d301f5b6d4c9e50180c7a69abb3ab7d797d52387e7c1b30bd7f7eb910ab493fc8309a6e2bd9903bc86d481038cf694b3028ab798e7798db9e94f000501ad0187f1a103000901ad0193e8ff03000601ad01d18175c289279683228cab17c0b50e000701ad01c7e902000601ad018f2281200d8306001a01ad01b701010000000d852bbb098609cccde0c29f0784fda4d2db0399c4caebb501f5dcacf3d30180db859e8d3ac0d3eae3238d98d9d50bd9ddc8c70ab5e0c68509a899abff03bccaecd7038db38ed5028ae08e8179a086af56000501aa018dddb703000901aa0194cea903000501aa0193e7d775d48f279c85228cab17c4830f000701aa01c8af02000501aa0141992281200d8507001a01aa01b501000503fb019902000d9d2bd309860791f7d384c3039fb6b1b0cd01f9a0d0e9fb0182c7f9c9e53bacabd08b23cde6fced0befa2a9cf0ac8f7be9d09b9abddc703c2fd94df03938ec9ed01f1ef92db7aff9cf74d000501aa01d3efbf03000901aa019e8ea103000501aa0195f7df77acd727e49d228cab17efab0f000701aa01cef702000601aa019122811f0d9d06001a01aa0198010200000e9502000da12bd7098607948c85b7bf03a0b482bc9101f9ec81bdd70182efb7d1893bbea4f6a723d8c9adb10bf2ede4bb0acc90d2a109bc99bb9303c485c68b039488beb101f2b8a5b77ba4b68353000501a701dfc7eb03000901a7019fd8f503000601a701a58b77d0e327f0a1228cab17f6c70e000801a7018301000601a701a522811f0da106001a01a7019401000602ce01a32bd909860795969ed0fd03a0f2eb81f301fa91d9e7c501838396d4db3bc7a1c9b523ddfac5d30bf4d3c1f10acddd9ca309bdd0a9f903c4c9dee10394c5b8d301f2dceee57bb782c9458cccdf26e5b48112ec94f709efc1e905a0be9f02d8cc910196bbe177e2e927f6a3228cab17fa9571000701a701d0c902000601a701af22811f0da306001a01a70191010100000e8702000dad2be30986079ac99cd0b303a3acf5dedd01fbce93b8eb0183e5f1e6f53bf490e8fb23f8f0befd0bfdd094ff0ad5dc8ead3b000601a401c79eda8f04000601a401c38d94ab04000801a40118eab3bb04000901a401c687ad0197ad8f0187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e122811e0dad07001901a4010e8602000506bc010db92bef098607a186b3e9a703a6a5e981a901fdb0a5b3ff0184dcabfce13ca9fcdbcf249997d0c90c88b2c5c30adfa7cab932000701c901b7ee9303000701c901cfb48d03000901c90180dc8f03000a01c9019fb90198b59301889ec95bb7b328b8b918a1ef13000701c901d6cb02000601c9019d22811e0db906001a01c901f901010000010102010102010c0c041301018b020212073112000000040121013c2c060c0c010a27000a04f4010dbb2bf1098603a6e4d1c78b01fdd5fddded0184f08b80b33cb2f9aedd249ec8e8eb0c8a98a2f90ae0f494bb2c000601a101cafc86e904000601a101afe9c3f704000901a10184b89d03000901a101c9e3bb0198cbe90188b2eb5bb7b328bebb18a5bd14000701a101d79102000601a101a722811d0dbb06001a01a101f7010100000ded02000dc52bfb098603a99edca3f501ff92b7af930185d2e692cd3cdfe8cea324b9bee2950c9394f6870ae8f386c5350006019b01cdd18297040006019b01b0ec9389040009019b019784e3030009019b01ccb7c50199bd97018998955bb7b328dcc518b7c3140007019b01d9ef020005019b0143d922811d0dc507001a019b01ec010200000de502000dcd2c8309860280a998d6cb0186a1e2a1953d83db9adb24cf83c39d0c9aabebdf0aefa5aecd2f0006019301cfe1e4ef040006019301b1d4d2b1040009019301a5f59b030009019301cec7cd019a97ef0189e99d5bb7b328f4cd18c5fb140007019301dc870200060193018122811c0dcd06001a019301e401020000010700810ddf02000dd32c8909863d9ed1948524df978c830c9fdd84810af48b8cd3088cbcff9103d1aeaef102d9beffdb01b2a381ef5e9ce8d331adc98d19b189c50dbafcd506a486fd03d093d3019adbf1018aa6835bb7b32986d318d0e50d87f506e8ef03ddd901ee877cd9449f22811a0dd30bab0a910983038101e701a5694d372321150f0b07050301130dde0102019600370101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1451,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block0 (.nil))
      29 2236 0x1d02331406050a040301010612180906040612000803a6010fdb02000c912ac7098620dfe5abbf8b13d389cda5ed08f79bd1d78306c6adef8ccf02fd899b9d8101e4d2a9f7e777e1fdcaf936b89696b720d4f3daa10af1d19e8b09d987819108d5ab91e3039dd7d5db02f1e3dba101f89b809d5b000501bc0149faabed25cde4f11495ddb50ac8aaeb05afd7c702f0e8e30189c4db72eedb24bf91228cab15f2d728000701bc01a8d301d4e56fbb3cd51eb3220c910e001a01bc01da010005068801d102000c972acd098620effea5bdad13dce5b08b9b08fbd0fecaf506c9ccbad98902fec5d4eea701e5c3b2f5b1789d9ad5ef36d38c8fe120e587a3870af782b6ad09ddecdf9708d9cfde95039fa49fdd02f39aca8701f995dfeb5a000601e3019ef59b25e0b1b7149fda930acdc7cd05b2abd102f29f95018a88dd72eedb24d197228cab15fdc127000701e301aaa502000501e3013cf31eb3220c9707001a01e301d0010200001703062a210602010102030934030801100000000a010119060a08180c0b1918020e03040101122c000b0eb9019f2ad5098613e9dfdebd830981c2e5908d06cdf59fbf810380c0f785af01e6da949ce978ec96e4b736f6fedc9920facc848f0afe99ac8509e49f879f08dfab99ad03a1b582b502f58eb38f01fab9b4d350000601b301cfd78325f997bf14ad80bb0ad4c3a505b5f18902f492ad018ae3b572eedb24e99f228cab168bf927000701b301acbd02000601b3019b1eb3210c9f06001a01b301c301000605d201a32ad9098613f09cf5d5f70984bbd8b2d906d089d1f1fd0381bec890f301e7a5c4f0c57993d4ebdb3788f882b52185aeb4d30b81e4e6f109e7b89ba308e298f6f903a2bdb3e102f688a7d301fb8b9f8750000501b6014ae887f72685cac314b3d3cf0ad8819105b7d3e502f58bf9018b90e172eedb24f5a3228cab16939528000701b601adc902000601b601af1eb3210ca306001a01b601bd010005078501b102000cab2ae1098613fd97a487df098aadbef7f106d4b2b6d7f50383b9eaa7fb01e8bca697fd79e2d0faa337aceaceed219af395db0b88fbdcc909edeac3ab08e7f4b29103a4ce96b902f7fc90db01fcaef3ef54000601b60198e9df269eb0cb14c0f9f70adefce905bb999d02f6ff91018bebb972eedb258dab228cab16a1cd27000701b601afe102000601b601d71eb3210cab06001a01b601b0010200000fab02000caf2ae509861483d4bba0d3098da6b29abd06d6c6e98af10384b7bbb3bf01e987d6ebd97a8a8f81c737bee3f58921a5d5c69f0b8cc797b509f183d7af08eae28fdd03a5d6c7e502f8f6859f01fd80dea35a000501b3014bb19ad326aae3cf14c7cd8b0ae2bad505bcfbf914000501b3018c98e572eedb2599af228cab16a8e90f000701b301b0ed02000501b3013deb1eb3210caf07001a01b301aa01020000000cbd2af30986149aaaccb7e90997cdc5d3c706de8e99bda30387ef979bed01eb8fc190db7b94a89b8537fdccbaeb21cbadf08d0b998fa5af09fc9bddbd08f4e297a703a9b3f4bf02fca0dd8d01ff9f92d957000601b30186c5e926d6969d14def0910aeed38f05c395bb13000601b301b7bf72eedb25c3bd228cab16c28b0e000701b301b4d702000601b301b11eb3210cbd06001a01b3019501000601b301c12af7098614a0e7e3d0dd099ac6b8f69306e0a2cbf09f0388ece8a7b101ebdaf1e4b77bbbe6a2a9388fc5e18721d690a0d10b9cdae09b09ffb4f1c108f7cff4f303aabca5eb02fd9ad1d101fff0fd8d50000601b3019ef6dd26e2c9a114e5c3a50af290fb05c4f89713000501b3018de4eb72eedb25cfc1228cab16c9a70f000701b301b5e302000601b301c51eb3210cc106001a01b3018f01000507b4010cc72afd098614aac3c6b68b099efbe5ea8506e3c197bcd9038aa9a1f8d701eccbfae2817bf783ad9f38aabbdab121e6a3e9b70ba28bf8bd0a849acfc708fbf4c1a503ac88efed02fed1c0b70280ebdcdb51000601b601c3c08b26f595e714efc0830af7addd05c7cca113000601b601a8ed72eedb25e1c7228cab16d4910e000801b601b501000601b601e31eb3210cc706001a01b60187010100000f8502000cc92aff098614ade29282c509a0b89fbbab06e4cbb0d697038ae88abeb901ecf1d38bef7c8ae2b0f138b3b8adbf21ebd581d90ba3f1d5f30a85e799c908fdabb08b03accd88c302ff8ebad9028194d1f55a000601b601cfd8c526fbafa914f2e9cd0af98cd305c8bdcf13000601b601bfc372eedb25e7c9228cab16d7df0e000701b601b7fb02000501b6013eed1eb3210cc907001901b6010f8402000501b601ff02000ccd2b83098614b49fa99bb909a3b192ddf706e6dfe38993038be5dbc9fd01edbd83dfcb7cb2a0b89538c5b1d3db21f6b7b29d0ba7bd90df0a8980adcd0980998dd703add5b9ef038088af9d0281e6bca954000501b6014ce889b92787e2ad14f9bce10afccabf05caa0ab14000501b6018eecef72eedb25f3cd228cab16defb0f000701b601b98702000601b601811eb3210ccd06001a01b601fe010200000ef702000cd32b89098614bdfb8c80e709a7e6bfd1e906e9feaed5cd038da2959ba301eeae8cdd957cedbdc38b38e0a7cd852286cafb830baceea9810a8de68bd30984bdda8903afa283f10381bf9e830282e19bf75a000601df018cd2e7279aaef31583b9bf0b81e7a105ccf4b513000601df01b0f172eedb2685d3228cab16e9e50e000701df01bad902000601df019f2281210cd306001a01df01f6010200001504051e090904230403022e020611021000000003052801060105135d191901270a0e28000a01ba010cd52b8b098614c199d7cda109a9a2f9a38f06eb88c7ef8b038de0fde18501eed3e587837d819cc6dd38e9a4a093228bfc93a50baed486b70a8fb2d5d50985f4c8ef03afe69cc70381fc98a502838a9191019488dba74d98eba127a0c8b51586e3890b83c69705cde5e302d8cc91018fc7c772eedb268bd5228cab16edb30d87f506e8ef03bb9f01ee877cd93fa92281210cd50bab0a910983038101e701a5694d372321150f0b07050301130ef3010101b000310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1451,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block1 (.nil))
      25 2083 0xbc929ff09861f9db9f3d3f312debcabe5c508c29bb6e8ab069fbee3f79702ebb3e7cdb901da85be94ef729ba0c7f133f58ee6bf1f9388f0d90ab182faf3099fc298c908a1f3fd8b038ac0ddc302e0d1a9d901ecda84f56bcbeafb46c3bbc523eecea9139e84cd0a89d1d3058fe6cf70000601f00194c368b3db22e6c9228cab14f0df09bef1068c9d0394fb17000601f001ed1eb3220bc906001a01f0010510c201770116021403010e09010f04020201150313050d090316000000100202011e110117092817010e070329001103a001cb2a8109861fa2ecf1d3a912e1daf7b1ff08c3d7f0b9d106a0c8fd90d502ebf2d0939b01daab96bedd72aeffcbc333fe8bb9cd1f98ba88fb0ab2e8d8a909a18ee2cb08a3aaebf1038b84f69902e18ea3fb01ed82fa8f6bdeb7c146cfd3ff23f4e7eb13a1ae970a8bb0c90590d7fd6e000601b801ab9968c5e122eccb228cab14f4ad09c0c3068c9d0395c117000501b80139f71eb3220bcb07001a01b801dd01000603a001cf2a8509861fadd2edd29512e8988ecaf308c6d0e3dc9d06a2ddafc3d102ecf0a19edf01daf6c792b972d6bdd2e7349084dfe91fa39cb9bf0ab6b4939509a4a7f6cf08a698c9bd038c8da7c502e28898bf01edd4e4c36c83d0cd46e884f324819aef13a881ab0a8eeeb50592bad96e000601e801d8c568e9ed22f8cf228cab14fbc909c3e7068c9d0396cd17000601e8018b1eb3220bcf06001a01e801d50101000009010c011702240c2d070f0716010e0000000b0d1b160101174503090b01020101011028000e09c4010bd12a8709861fb385ebd1cb12ebb6da97ad08c88d9dadc306a3e7c8dd8f02edaf89e4c101db9c9fbca772ea9cd6b9349981b2f71fa8cdd1e10ab899f0cb09a5f4c0d108a7cfb8a3038cd1c09b02e2c592e101edfdd9dd6c969d9346f49dad2487b4b113abaaf50a90cdab0593ac876f000501b80183ef9b68fbf322fed1228cab14ff9709c5b9068c9d03979318000601b801951eb3220bd106001a01b801d10100050bb2010bd52a8b09861fbdebe7d0b712f1f3f1b0a108cb8690d08f06a5fbfb908b02eeacdaf08501dbe7d090837391dadddd34aafad9931fb3b082a50abbe5abb709a98dd4d508aabd95ef038dd9f1c702e3bf87a501eecfc4916cbbb69f478ccea12493e7b513b1fe890a948b9705958ee36f000601bc019cc7699fff238ad5228cab1586b309c8dd068c9d03989f17000601bc01a91eb3220bd506001a01bc01c901000a01bc01db2a9109861fce84e1ced912fbcfd495cf08cfbbbdc48106a99ac6dcc502efe994c1ab01dcd8d98dcd73ccf7e8d334c5f0d2bd1fc3c3cb8b0ac196c3d909adf3b2db08aee1e2a1038fa6bbc902e4f5f68b01efcaa3df6cf39bf147b197cf24a6b3fb13bbfae70a99a7f90597e2ed6e000501bd0184e0c969d691239cdb228cab15919d09cdd3068c9d0399f118000501bd013ac71eb3220bdb07001a01bd01bd01010300070592010be72a9d09861feeb6d5cb9d138f8799e0ab08d8a697abe506afd7ddf5b902f2e287e3f701debaeb88e174c3b1febf34fbdcc5911fe3eadcd70acbf8f49d09b7beeee708b7aafb850392bfcfcd02e7e3d3d701f1bfe2fb57000501eb0147faaaab24cbcd8713cff4a30aa3e1bd059d8b8114000501eb0185e8cd6ac2b523c0e7228cab15a6f109d7bf068c9d039d9518000601eb01831eb3220be706001a01eb01a501010000180217010a2618181305040305030404150006160119011b0117011810050219141306010101011213000a0596010bf32aa90986208ee8c9c7e113a2bedfab8708e190f193c906b694f58ead02f5dafb86c301e09cfd83f575b9ec94ab35b1c8b7e5208491eea30ad6dba4e109c18aaaf308bff493e90395d8e3d102ead1b1a301f3b5a29757000601bc01c3bd8724f0e69313e3eddf0aae9b8105a2b39513000501bc0186f0d16baed923e4f3228cab15bcc509e1ab068c9d03a0b918000601bc01bf1eb3220bf306001a01bc018f01010000108102000bfb2ab1098620a4b4c1c5b913afb98ddcef08e782d7d8e106babdd9f4a502f7d69d9dcb01e1b3deabad7688e8a2f335d5bb849d2099d6cfab0addf29ab909c7bcd2fb08c5cfcf810397e9c6a902ecc59aab01f4d8f6ff60000501ed0148f49eef2589cc9b13f194870ab596d905a5f8cd14000501ed0187cba96bf6f123fcfb228cab15cafd09e7f3068c9d03a2d118000501ed013be71eb3220bfb07001901ed011080010200001014164603011812010508050601040110000000040d03020219111705031719170d08020201122d000701f101010700810000000c872abd098620c4e6b5c1fd13c2f0d3a7cb08efedb1c0c506c0faf18d9902facf90c09701e395f0a6c176ffa2b8df368ba6f6f120b9fde0f70ae8d4cafd09d1888f8708ce98e7e5039b82daad02efb2f7f701f6ceb69b5e000601ed01bdb1cb25aee5a714858dc30abfd09d05aba0e113000501ed0188d3ad72eedb24a187228cab15e0d109f1df068c9d03a5f518000601ed01a31eb3220c8706001a01ed01eb0101000015010305291a130301190b0d070b01030102120000000b03021803152c020101151901010b05030301021430000a01c0010c8d2ac3098620d4ffafc09f13ccccb68cf908f4a2deb4b706c499bcd9d302fc8bca91bd01e486f9a48b77babfc3d536a69cf09b20ca91a9dd0aee85e39f09d5eded8d08d2bdb497039ccfa4af02f0e9e6dd01f7c995e9019488dba749e1faf925c1b1ed148f8aa10ac4ecff05adf4eb02d8cc91018997af72eedb24b38d228cab15ebbb09f6d5068c9d03a7c701d4e56fbb3cc11eb3220c8d0bab0a910983038101e701a5694d372321150f0b07050301130fe1010101b600290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1451,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xf87020100000f810800050601f70100052001f50201110806060c0629011818050e0101010102121500052d01ed0100050601df0100050601c50100050601bf0100051b01b902150a010194111f1d09060103010c050200000eb716000506019b010005060195010005060193020100000e890700050601fb0100051e01f9020512090c38020101180b0d030e05010210050200000def1900050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1451,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block3 (.nil))
      37 222 0x10d70200051e01d30214050115030e0931090f16070f0201021200062a01cb0100050601bf0100050601a7020100001091021a02180909062b020318250105020301100502000010831f00055301ed021d0631180b0602010101010c16030506010d0705141700051601e3022301160c0e1610010202024008040e1100053501dd0202071e1218111f0b0a0c07010501010110050fdb020300000fd31c00051a01c50217061a140a0b0501013d08040c050200000fbf1500050601b30100050601ad010005060197010005060191020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1451,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 189 0xf87020100000f810800050601f90100051e01f5020f090101151b2c260707090a02020101101300052c01ed0100050601df0100050601c50100050601bf0100051a01b90212010204010b3a3117020a100c050200000eb715000506019b010005060195010005060193020100000e890700050601fb0100052201f90219010101072603180d040202032f0a070105010214050200000def1d00050601e7020100000de1020c0b180830191811130d0a050ddf02031800430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1451,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block5 (.nil))
      37 258 0x10d90200052201d3020d080201060f0310082d02191809040402020103141700053901cb01000506010501b10110a9020f020d12182c0319181302040c0510a70203000010910207182206080602090402010e2b102800057e0110830200056201ef020e020118101223010125050710071000054101ed02202b3d020601040308010a050400000fe50212070433061101080c02011911100a020301122700053701dd0219031602220e0d081b1503050a08010110050fdb020300000fd31c00051c01c702311b180d0b0d0902170307030c010e050200000fbf1700050601b30100050601ad010005060197010005060193020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1447,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2443 0xefb02000cd52b87098614b9fbadc69509a5fdf1e5db06e8d3e4c287038cd4d0ccc901edffc9fadf7cd58eae8138d59de6af21fff8a3e90baad2e1a30a8be9c9d90985f4c8ef03aecdedf30381fc98a50282aedbc555000601ba0198eba12792dbb91586e3890b83c69705cbe8bf13000601ba0194f372c697268bd52280a716edb30e000701ba01bb9f02000601ba01a921f5210cd506001a01ba01fa01000902f001f302000cdb2b8d098614c3d3d9bb9b09aab1d79af506ebf19de989038e90c7dea701eef0ab85b17d9096c5ef38f08a9fe122908693870bb08286ad0a90cdcf97098a9995a103b099efdd0383b3878b0283a98feb54000601b601bdb4cf27a5a1b71590dfe70b88e2f905cebbd113000501b6018fd8dd72d991269ddb2280a716f89d0f000701b601bcf102000601b601c721f5210cdb06001a01b601f201000502e901e502000ce52b97098614d3e6f7fea509b1ddaaf3cb06f1a2a7ffb70390c9e3d19901f0aca2978f7df2ceedd1399ce9d4df22aaf2ccb90bb8fbc4930a98c9d8a90991abbf9f03b2edf2e30385e3eab50284f591d50193d4bbd34dfaaef127c4968915a1afd90b91bdc705d2f0ef6d000501b30190c9e373b3af26bbe52280a7178aa30f000701b301bfcf02000501b3013ff921f5210ce507001a01b3010911bf010ecb02000cf92bab098609c0b4d2a4f706fc84bcac930395bc9bb6fd01f3a490bacb7fb7bfbd9539f6a8bedb22e0cbbf9d0bcaeebfdf0aa8c1eacd099fd0939b03b895f8ef038ac5b18902888d95a97885fe8753000501af01dda7cf03000901af018feead03000601af01abef74e7eb26f7f92280a717aeaf0e000701af01c58b02000601af01dd21f5200cf906001a01af01ca01000505cf01c302000cff2bb1098609c4e8b7da9106ffa1f5d3950396f892c8db01f494f1c59d7ff2c7d5833a9194f88d22f0d9aebb0bd09de4e90aada5f08b09a3f4dfcd03b9e1fad9038bfc9fef028987c9cf78bdd08152000501ad01eee5f903000901ad01929eab03000501ad0192efd9759dfd2789ff2280a717b9990f000701ad01c6dd02000501ad0140fb21f5200cff07001a01ad01c201000605ca01832bb5098609c7e0a5fdcd0781b5c6c2c10397f5b7a9ef01f4e087cca9018099f7e4f73aa387f3d922fbb7f8cf0bd3e7fdc50ab0bdf3df09a6e2bd9903bae9fbf5038cf694b30289d9979378e2dbfd44f49beb25faba9557000901ad0193e8ff03000601ad019cf575c2892796832280a717c0b50e000701ad01c7e902000601ad018f21f5200d8306001a01ad01bd01010000000d852bb7098609c99c9d8fab0782bfaefa970398b489dab901f585d2cfef0180adcfecf13aac81b1bf2380e79dd90bd5cd89f30ab289f5c909a899abff03bbadfcc3038db38ed5028a81fdf578f5a1fb56000501c60180a4a303000901c60194cea903000501c60193b3c375d48f279c852280a717c4830f000701c601c8af02000501c601419921f5200d8507001a01c601bb010100001d040201181810170306170130010e14000706f6010e9f02000d9d2bcf098609daebb2e493078fb594969f039ea3e6a1b101f8c8d6fab7018299f0cca93b97b3978723c19edad10beb8a9e9b0ac59a8bc109b9abddc703c1de83eb03938ec9ed01f1ef92db7ad3e9e354000501aa01c69dcb03000901aa019e8ea103000601aa01c2eb77acd727e49d2280a717efab0e000701aa01cef702000601aa019121f5200d9d06001a01aa019e010200000e9b02000da12bd309860791c8e585cb039fa18b82c501f993ed81c30182c1a0dc9d3ba9a692d323cbfda4e50beed4b6f70ac8b28f9509bc99bb9303c2e68587039488beb101f2b8a5b77af8f5df53000501a701d1f1e703000901a7019fd8f503000501a70195f08777d0e327f0a12280a717f6c70f000801a7018301000601a701a521f51f0da106001a01a7019a01000602ce01a32bd509860792d2cdbda1039fdfddb38f01f9b9b885890182d4f8e4973bb29fd0b923d1acc9ef0bf0b9c3a50ac9fe90ff09bdd0a9f903c3aa85d50394c5b8d301f2dceee57b8bbbdd44f49beb26d7dbf512e5c1e309ec83fd05a0be9f02d7d2c5019686d577e2e927f6a32280a717fa9571000701a701d0c902000601a701af21f51f0da306001a01a70197010100000e8d02000dad2bdf0986079883d7d3cf03a298f9a68101faf5af96e70183b7b18bf93bdeff85b723ec9983a10bf9b3818b0ad1fa9a913b000601a401c5fe88db04000601a401c2c8a8a704000901a401e1d1f703000901a401c4e7910196f7db0187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e121f51e0dad07001901a4010e8c01020000000db92beb0986079ebecaa1d303a590e7c9bd01fcd6f1ac8b0184adc1bbd53c94d7f89b248cb4e1dd0c8491cb9f0adbc2a58d39000701d001968caf03000701d001cfb48d03000901d001f7f2db03000901d001c7fe8d0197ffaf01889ec95bb7b328b8b918a1ef14000701d001d6cb02000601d0019d21f51e0db906001a01d001ff01010000040f33021817010f0911071503010e0000000419151b080b020101013a08010301021028000a0582010dbb2bed0986079fc8b2d9a903a5cfb9fa8701fcfcbcafd10184c199c3cf3c9dd1b6812491e486e70c85f6d7cd0add8ea6f732000601a101c9da8cfd04000601a101afe9c3f704000801a10118fbcdc104000901a101c8c1f7019895fd0188b2eb5bb7b328bebb18a5bd14000701a101d79102000601a101a721f51e0dbb06001a01a101fd010100000df302000dc52bf7098603a888d5ecf901feb8b3c1af0185a3d1ebb13ccab0eaff24acd0c0990c8ef095b30ae58ab089350006019b01ccae9083040006019b01b0ec9389040009019b018e93bf030009019b01cb958901998783018998955bb7b328dcc518b7c3140007019b01d9ef020005019b0143d921f51d0dc507001a019b01f2010005019b01eb02000dcd2bff098601ffcedfcfc70185f2b28b993cee96e29724c28dd4c10c9684c6eb0aebbab7b1290006019501cebe92bb040006019501b1d4d2b10400090195019cfed7030009019501cda4b10199e1bb0189e99d5bb7b328f4cd18c5fb140007019501dc870200060195018121f51c0dcd06001a019501ea010200000de502000dd32c8509860186adbaa3873d89839bc924d29bc3df0c9bb3ebf50af09ebcef0889cfa1c503d08a94a502d8c58b9701b2a381ef5dfbc8ef319c93f119a88f890db69cd906a1eba103ceefef019aa5a5018aa6835bb7b32986d318d0e50d87f506e6bb03ddd901edb37cad449f21f51b0dd30ba70a910983038101e701a5694d372321150f0b07050301130de40102000001070081019e00370101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1447,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block7 (.nil))
      32 2712 0xbf32aa509862083be8482d5139bd8b5ceb308de85a480dd06b3f2e79a9102f4d78c809f01dfcdedccf97590b3a8a7359edd92a91ff8eb8aff0ad2f983d509bddcf08f08bff493e90394c9d08502ead1b1a301f2dfb08358000601bc01c3bd8724e3e4af13e3eddf0aae9b8105a0c59913000501bc0186c1856baed923e4f32280a715bcc509e1ab068c9d03a0b918000601bc01bf1eb3220bf306001a01bc019701010000108902000bfb2aad0986209982acdc8d13a8ce9aeabb08e3f580c7d506b89a88f8e902f6d1d5c2c701e0e499db9175df93c88f35c2c389c1208ea89fa70ada8db58d09c48cf7b708c5cfcf810396d9d2bd02ecc59aab01f482cb8b60000501b90148f49eef24fcc1d713f194870ab596d905a489b114000501b901879bbd6bf6f123fcfb2280a715cafd09e7f3068c9d03a2d118000501b9013be71eb3220bfb07001901b901108801020000000c872ab9098620b9a8e9e2a113bbfef2d4c708ecdccbb28906bed4fbc6ed02f9c9c3e68301e2c5dbf0b576d5a3f7eb35f89bfca520aec3fde30ae4ebffa109cdd582b308ce98e7e50399f1d69102efb2f7f701f5f7b3d75e000601bd01bdb1cb25a1cdd314858dc30abfd09d05a9afd513000508db0188a39172c69724a1872280a715e0d109f1df068c9d03a5f501d4e56fbb3ca31eb3220c8724001a01bd01f3010103000804b5018d2abf098620c9bc88a5ab13c5d79ec9cd08f190b0e7a306c1f2b4edef02fb85baf7e101e3b6bcfb877790ac8fd9369388b5d720bed1ed810aea9ba4ab09d2b987f108d2bdb497039bbdd7fb02f0e9e6dd01f6f1e7fd56000601bc01e1faf925b493d1148f8aa10ac4ecff05ac82e702efef970188e6fb72c69724b38d2280a715ebbb27000701bc01a7c702000601bc01c11eb3220c8d06001a01bc01e901000505e801e302000c912ac3098620d49e9cd28713cc929197d108f4889f8adf06c48685dd9b02fc82dfd8f501e481d3829377b7dc9fcd36a4fbb1a320c9b0b7950aede5bd8709d5d18bc508d5ab91e3039cc5d99702f1e3dba101f7c3b5c15a000501bc0149faabed25c0c2a51495ddb50ac8aaeb05ade4f302f0e8e30189949772c69724bf912280a715f2d728000701bc01a8d302000601bc01d51eb3220c9106001a01bc01e201000505e201d902000c972ac9098620e4b1bb959113d5eabd8cd708f8bc84bff906c7a3bf849d02fdbed6ead301e4f2b48ce577f2e4b7bb36bfe7ead520d9bea6b30af394e29109dab5918308d9cfde95039e91db8102f39aca8701f8bde9e75a000601bd019ef59b25d388a3149fda930acdc7cd05b0b88502f29f950189d88172c69724d1972280a715fdc127000701bd01aaa502000501bd013cf31eb3220c9707001a01bd01d80102000001070081000c9f2ad1098620f9f5e3eec913e2e0a2a8df08feabe186f106cbcae0e2f502ffb9a0acfb01e688e09afd78c1c4d7a336e3cde1ed20eefbbadb0afaa993c909e0e598ab08dfab99ad03a0a1ddb902f58eb38f01f9e184ef61000601b301cfd78325ebe5cb14ad80bb0ad4c3a505b3fc9d02f492ad018ab2b972c69724e99f2280a7168bf927000701b301acbd02000601b3019b1eb3220c9f06001a01b301cb0100060ab601a32ad5098613e99b94f6e30981a3cfaaad06cddeb1d2a10380b6c58e8f01e6d3f6a28978e8f4e79736f5c0ddb920f9da84ef0afdf3aca509e3fd9bff08e298f6f903a1a9ded502f688a7d301fab2d2b350000501b6014ae887f725f8949f14b3d3cf0ad8819105b5dea902f58bf9018adfd572c69724f5a32280a716939528000701b601adc902000601b601af1eb3210ca306001a01b601c5010100000fb902000cab2add098613f690fa92eb098793abf1a506d285d3b0f90382b18ed0b701e7eaa2b0a179b7d586ff3799a6d4d1218f9799970b8587dddd09eaada3a708e7f4b29103a3b9e18d02f7fc90db01fbd5edbb5a000601b60198e9df2690f1c714c0f9f70adefce905b9a2c113000601b601ba8d72c697258dab2280a716a1cd0e000701b601afe102000601b601d71eb3210cab06001a01b601b801000502fe01b302000caf2ae1098613fccbece0ef098a8b9a94e106d499a4a0a50383aeb3b1cb01e8b5b8b7ad79df8596f337ab99d09d2199f5e3ab0b88d1f6b909edc5a6fb08eae28fdd03a4c1e2a902f8f6859f01fca7baff54000501c8014bb19ad3269da09b14c7cd8b0ae2bad505bb84cd14000501c8018be7a972c6972599af2280a716a8e90f000701c801b0ed02000501c8013deb1eb3210caf07001a01c801b2010200001502034c1412061008190a10000704d0010f9d02000cbd2aef0986149399fdf1fd0994aedc90f306dbddffa5ff0386e4f485d101eabcc5d0977ae8edcec937e9ec80e721bfc0e6f10b9595ccfb09f8d9b3e108f4e297a703a89de6cb02fca0dd8d01fec58aad55000601b60186c5e926c8c3c114def0910aeed38f05c19bf713000601b60185cb72c69725c3bd2280a716c28b0e000701b601b4d702000601b601b11eb3210cbd06001a01b6019c01000501b6019702000cc12af309861499d4f0c0810997a6cab4af06ddf1d095ab0387e298e6e501eb87dbd7a37b909ddebd37fbdefcb321ca9fb1850b98dfe5d709fbf1b7b508f7cff4f303a9a5e7e702fd9ad1d101ff96d7f154000601b6019ef6dd26d4f29514e5c3a50af290fb05c2fe8313000601b601b2e772c69725cfc12280a716c9a70e000701b601b5e302000601b601c51eb3210cc106001a01b60196010200000f8f02000cc72af9098614a3ad9cb587099bdaafe9c906e18f89bcad03899e8ff8c301ebf8bce1f57bcba5f6ab3896cbb5e521daada0a30b9e8f8ae10a80d5bcf308fbf4c1a503aaf1e9d102fed1c0b70280918c975a000601e301c3c08b26e7b89314efc0830af7addd05c5d19513000501e3018df6d172c69725e1c72280a716d4910f000801e301b501000601e301e31eb3210cc706001a01e3018e01020000040202012a0612060f0202022905051103010301140000001f050c421001191b0908020101010e2c000a04a0010cc92afb098614a6cad5dc89099d96a6fba706e298f1f4830389dce2a98d01ec9e87e5bb7bdefdfea5389fc4f3cb21dfdcc5ad0b9ff4978f0a82a1bedd08fdabb08b03abb5ea9f02ff8ebad90280b9f2f951000601b301cfd8c526edcfbd14f2e9cd0af98cd305c6c29b13000601b3018d9f72c69725e7c92280a716d7df0e000701b301b7fb02000501b3013eed21f5210cc907001a01b3018b01000601b301cd2aff098614ad85c8aa8d09a08e959ee306e4acc2e3af038ada878aa101ece99decc77c86ae8e9938b1b7ef9721eabb8fc10ba3beafeb0a85b9c2b10980998dd703acbdebbb038088af9d02818bc0bd50000501b3014ce889b926f9fe9114f9bce10afccabf05c8a4a714000601b301babb72c69725f3cd2280a716defb0e000701b301b98702000601b3018121f5210ccd06001901b3010f8502000501b3010cd32b85098614b6ddf49f9309a4c1fad3fd06e7c9fc8ab1038c95fe9bff01edd9fef7997cc1b6a68738cca4a8c921fac8fedf0ba8edd4f50a8a9dc7ef0984bdda8903ae89eda50381bf9e83028285f4e30193d4bbd34d8cd2e7278cc48f1583b9bf0b81e7a105caf7b902d7d2c5018efea572c6972685d32280a716e9e50d87f506e6bb03bad901edb37cad3f9f21f5210cd30ba70a910983038101e701a5694d372321150f0b07050301130efd010101b0003d0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1447,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xf8d021918090e015f050d051a08100313020110050200000f871a00050601ff0100050601fd0100050601f30100050601e70100052501cd021603181804140702080302010118130103010c0d14050ecb1a00052d01c50100050601bf0100050601bd0100052101a102060805071818090f13022b04040c0c0110050e9f020300000e9b1c000506019901000506018f020100000e810700051c01ff0213042b020407200206151c03090d0e050200000df51700050601eb020100000de502010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1447,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block9 (.nil))
      37 192 0x10e10201200906010c0c0f0206011811070910100510df0203000010dd0212071817010c0c090806010e1a06020d0b01123100051401d3020b030405023f041e2405140c0c0502000010c71500050601b10100050601055b01108b0200050601f50100050601eb0100050601e50100050601db0100050601cd0100050601c70100050601bb0100050601b301000525019f021b0204010a0c043007040802030e22150101010114050f9d020300000f99020100000f9102012800470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block8 (.nil))
      21 2051 0x2020101210c0308046c1602181402020d0c120000000e09012c030f120e022d020d0a030e25000b0b8201ab29dd09861ec1d795dddd12a7b4a6d1eb08a997e382a5068d91b7c5f902e387f6abb701d584e0cda16fcbd189ff32dcc7e1d11eb7c4d4970a92c1c6dd0984acaea7088cbcff910381b9ba8d02d9beffdb01e7a2bcbb019488dba74d8bbee923859cc7158391910b81d28f06a486fd0380b9a70180938d72eedb66a581228cab2280a714bacd09a6a3068c9d038ce1018f000601bf01d71eb3230bab06001a01bf01ad0101000011a902000bad29df09861ec7889ff48b12aad1dff8ed08aad3da9483068e9b9ffdcf02e3c6c8dc8101d5aaabd0e76fdfa991f932e5c19fb71ebcf3f9a10a94a6d38b0985f8b091088df3edf70381fdbadb02d9fbf9fd01e7cba39d0194a2eb914d998bdf238bb3f11586ebf70b83cae906a594eb0380fd910180a9db7382fd66b7872292ad2280a714be9b09a7f5068c9d038da70199000601d701e11eb3230bad06001a01d701a801020000180b0108242b02020231041301010114000909d301119b02000bb329e509861ed79bbeb79512b4aa8bedf308af87bfc99d0691b8d9a4d102e582bfeddf01d69b8cdbb9709ab1a9e73380add8e91ecd81e8bf0a99d5f895098adcb5cf089298baa90383c9bcc502dbb2e8e301e8c5d7c30194f19acf4dc1f2c1239df9ef1591fca90b89b4f706a8beb50382c8cf0180edc573bfe366ed9922a4b32280a714c98509aceb068c9d038ef90194000501bb0138ff1eb3230bb307001a01bb019a01020000118102000bbf29f109861ef7c1fbbda912c7dae3d7ff08b7ef8ab3d10697f3cbf2d502e7faae919b01d7fccef0dd7190c1d9c333b686cbcd1eed9dc6fb0aa4b4c2a90994a4c0cb089ae1d38d0386e1c09902dea0c6af01eabac08f6ac991c14686c1a323c385eb138db4db0a80f7850589c9fd78000501bb0181f59967d9bd22c8bf2280a714ded909b6d7068c9d03929d18000601bb01bb1eb3220bbf06001901bb01118002000501bb01eb02000bc929fb09861f92b7aead8f12d7ee829b8908bf9ade8ca7069da4d6898302eab3ca848d01d9b8c682bb71f2fa81a533e2e680cb1f888a80ad0aadae808f099ca0c9dd08a1f3fd8b0389b5c39f02e0d1a9d901ec86c1f96ba5efb746c3bbc523e1fabd139e84cd0a89d1d3058dff9b72000601bb01e69f68b3db22e6c92280a714f0df09bef1068c9d0394fb17000601bb01ed1eb3220bc906001a01bb01ea0102000010e702000bcb29fd09861f97e8b8c3bd12db8bbbc28b08c0d6d59e85069eaebec0d902eaf29cb4d701d9de9186817286d2899f33ebdfbeb11f8db9a5b70aaf938cbd099deccbc708a3aaebf10389f9c3ed02e18ea3fb01ecafa8db6bb8b5b546cfd3ff23e891e713a1ae970a8bb0c9058ef0a178000501d50182fced68c5e122eccb2280a714f4ad09c0c3068c9d0395c118000501d50139f71eb3220bcb07001a01d501e6010200007104010101091f070116150401181813050117000801e30110df02000bcf2a8109861fa2caccf09912e1c6ae908f08c3cec3c1c106a0c28fb08502ebefc195eb01daa9a78d8d72ae82999333fdd2b9fd1f9897efcb0ab2dda59909a184cf9b08a698c9bd038b81c58902e28898bf01ed80f69f6bddc1b146e884f323f4c0bb13a881ab0a8eeeb50590d2ad73000601e201aa8968e9ed22f8cf2280a714fbc909c3e7068c9d0396cd17000601e2018b1eb3220bcf06001a01e201de0102000007181a035319010106050a00000028030202010e070314040328051818080d041226000a069e010bd12a8309861fa7fbd786c712e4e3e7b79108c58abad39f06a1cbf7e7db02ecae93c6b501dacef290d372c1daa18d3486cbf7e31f9dc794d50ab4c2b1c709a2d0d18508a7cfb8a3038bc5c5d702e2c592e101eda9dd816bf087af46f49dad23fad7e513abaaf50a90cdab0591c3b36f000601ea01c0d768fbf322fed12280a714ff9709c5b9068c9d03979317000601ea01951eb3220bd106001a01ea01d9010100000a14140430110416051601010d040404100000000603010415161958211107031b0c0901102a000704b801010700810000000bd52a8709861fb2ddebb3a312eb9eda859508c882a8f6db06a3dfc8d78702edabb8a7c901db9a8897df72e98ab1813498bef3af1fa8a5dee90ab88ccaa309a5e8d4d908aabd95ef038ccdc6f302e3bf87a501edfbaac56c9593ab478ccea1248786b913b1fe890a948b970593a5bf76000501b90183edf3699fff238ad52280a71586b309c8dd068c9d03989f18000601b901a91eb3220bd506001a01b901d101010000000bdb2a8d09861fc2f189f6ad12f4f785fa9b08ccb68eabf506a6fd81fe8902eee7afb9a701dc8ae9a2b173a492c8ef34b3abace11fb8b3ce870abdbbefad09aaccda9708aee1e2a1038e99c8dd02e4f5f68b01eef5deeb5d000601bc01b197cf2499ccb713bbfae70a99a7f90595f8d113000501bc0184b1dd69d691239cdb2280a715919d09cdd3068c9d0399f118000501bc013ac71eb3220bdb07001a01bc01c50101000010af02000be72a9909861fe397c6fcc11388a7dde4a708d59dd996a906adb7f4cc8d02f1df9ddce301ddecabb7d5749aa2f8cb34e9849fc51fd8cfacc30ac89ab9c109b494e59308b7aafb850391b1ccb102e7e3d3d701f0eac7b70193d4bbd347faaaab24bed8b313cff4a30aa3e1bd059b9ef502d7d2c50185b9b16ac2b523c0e72280a715a6f109d7bf068c9d039d9501d4e56fbb3b831eb3220be70ba70a910983038101e701a5694d372321150f0b070503011310ae010201bf00290101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1447,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xf870200050601ff0100050601fd0100051f01f5020f050f0916061216020119111c040e050ef31400052501e70100052501cd020203010302011207100878150214051c0c01070114050ecb1a00052f01c50100050601c10100050601bd0100052301a102160a181008150318180a070703110201010112050e9f020300000e9d1e000506019901000506018f020100000e810700052001ff02671d240a0e130202012c030109090102020212050200000df51b00050601ed0100050601e7020100000de10230152b03020101191107100701010e050ddf02031c00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1447,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block12 (.nil))
      36 198 0x10dd022c1d01180d041e180102070108030312000601a80110d5020107013f081b170111200a0510d30204020419071b0e141c210c0102010e0504000010c92700050601b101000506019b02010000108b0700050601f70100050601eb0100050601e50100050601db0100050601cd0100050601c70100050601bb0100050601b50100051d019f021e02170143110c0d0b0512020c050f9d020300000f99180005060191020100000f8d02010b0d201c170b2609070401010101011005021b00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block14 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1297component_02Block2 (.cons rankEight1155Head1297component_02Block4 (.cons rankEight1155Head1297component_02Block6 (.nil)))))
      14 726 0x11a3020403182e080902060115240701080e12000569019501000b6901e50100055d01e102120407031817201127110504050f0005150110df020703190617310711160b050602010101100504160012540111a1020101190e0702011719180e04050e04020204120502000011931c00050601f90100050601e30201000010df020602020227090115610d2514110407011005021b001204ec010219010e0a1814043d01010202010102010112000000221404031f02380408040c010c23000a04b7010bad29e309861ed1f08fdbff12b19089b79908adcd8ff6970690b08392b302e4c4affcdd01d5f5e9caeb7086ee94f532f7bddafb1ec7d89cfd0a97f2deff0989928cad088df3edf7038386848f02d9fbf9fd01e89d9c890194a2eb914db4b4832397e98d158ea5bb0b87bea506a594eb038285ad0180d78f7382fd66b7872292ad228cab14be9b09a7f5068c9d038da70190000601bc01e11eb3230bad06001a01bc019f01000601bc01b329e909861ee28989daa112baebec9cc708b282bcea890693cecedeed02e680e9ce8301d6e6f2c8b570c28b9feb3392b3d4a51ed7ebe5e30a9da3f7a1098df7eab3089298baa90384d2ce9102dbb2e8e301e997fbd70194f19acf4ddda99d23aab5d31599b9e50b8daabb06a8beb50383d1b301819b9173bfe366ed9922a4b3228cab14c98509aceb068c9d038ef9018f000501b80138ff1eb3230bb307001901b801119102000501b8010bbf29f509861f82bafdd6e512cea3b1e7a308baed96d1ed069a8be5f7e102e8f9dcf0cf01d8c984c3c971b8c5b5d733c89fc6f91ef892f7af0aa886a7e50997c3a6bf089ae1d38d0387ebe29502dea0c6af01eb8dbaf36aeeec9d4686c1a323cfcedf138db4db0a80f785058bafe902d8cc910182a39567d9bd22c8bf228cab14ded909b6d7068c9d03929d01d4e56fbb39bb1eb3220bbf0bab0a910983038101e701a5694d372321150f0b070503011310f7010101b500130101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2005 0x10700810ed102000cff2ba9098609be88bff1d906faa8aeecfd0394d895a5f301f2e88ce3c57f9886d8db39e88385b522d881e9d30bc880cdf10aa5fc80a309a3f4dfcd03b7a9aae1038bfc9fef0287cc808777e8aec957000501de01d4808103000901de01929eab03000601de0187e1759dfd2789ff21e89f17b9990e000701de01c6dd02000501de0140fb21dd200cff07001a01de01d001020000080209040d241812040101181809060401010301140000000203011910020678130505131619012c000d0a8101832bad098609c0fea496f506fcbabcd5890395d4e1b2a701f3b2edd1b17fbf9af9ef39f9e9abe122e2d8e7870bcbc8a2ad0aa991e39709a6e2bd9903b8b0cbdd038cf694b302889d93eb788da0a54e000501af01dfcbfd03000901af0193e8ff03000601af01b4dd75c28927968321e89f17c0b50e000701af01c7e902000601af018f21dd200d8306001a01af01cb01000504b301c902000d852baf098609c2b996a9c306fdc3c3c98f03969387b8c101f3d89e88a77fd2e58ab93a82dcbef722e884a5e10bcdac8ccb0aaadcd4d109a899abff03b8f49c9b038db38ed50288c5dddd789fd99344c3ba8325e5b1fb5a000901ad0194cea903000501ad0192cb9b75d48f279c8521e89f17c4830f000701ad01c8af02000501ad01419921dd200d8507001a01ad01c801000604b4019d2bc7098609d3fbf088eb078ab096b9d7039bfed082f901f798e39baf0181bdded1b13aedc2a4ff23a88e96990be2da87b30abddfa68909b9abddc703bf9fe28303938ec9ed01f1ef92db79fd83bb4f000501d701aaf9e303000901d7019e8ea103000501d70194d98377acd727e49d21e89f17efab0f000701d701cef702000601d7019121dd200d9d06001a01d701ab01010000140c01021911070626012e0302130514000505df010601010712122e08260a17020c0d000b05cf01a12bcb098609d6f1d4ae87078cc2a4a1e3039cfb9c8fad01f7e3c4899b0181e4f2f2c53affa8cbab23b2e593cd0be6a1dbef0ac0f588fd09bc99bb9303c0a782ff039488beb101f2b8a5b77aa1f5974f000501b001b6c5df03000901b0019fd8f503000601b00185ff77d0e327f0a121e89f17f6c70e000801b0018301000601b001a521dd200da106001a01b001a7010100000ea502000da32bcd098609d8acc6c0d5078dcbab95e9039db9c295c701f888f4c0910181f8bd838f3b889bdec123b890d2a70be885c68d0ac2bffab709bdd0a9f903c0ead3bd0394c5b8d301f2dceee57ab4ae8544c3ba8326bcabdd12d89bbb09e588a505a0be9f02d5dfad01959cbd77e2e927f6a321e89f17fa950181000701a401d0c902000601a401af21dd200da306001a01a401a40100050990010dad2bd709860792f8cdda87039ff180b4c901f9c3e6d2df0182daafd6813bb4dbbeaf23d2ea8be90bf0f8d9a30acab6b1d932000601a401c3bce5f304000601a401c1bed09f04000901a401d08eef03000901a401c2a6d901968cf30187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e121dd1e0dad07001a01a4019901010000000db92be309860799aef792ab03a2e6e4d9e501fba4899ca30183cfecb9bd3bea8eb1b323f2ef84850bfbcfd6d70ad3f7dab538000601ce01c6d2c8e704000701ce01cfb48d03000901ce01e69ff303000a01ce01bbb5019793e701889ec95bb7b328b8b918a1ef13000701ce01d6cb02000601ce019d21dd1e0db906001a01ce018b010100001819092711011c0c11060a060c000000020402010204190b24661002232402011026000a06a5010dbb2be50986079ab7fe86b103a3a58adfff01fbc9b9d3990183e3b6ca873bf381c4c923f89ac2df0bfdb3c0f50ad5c2cbef32000601a101c79699a504000601a101afe9c3f704000901a101e9f88903000901a101c5feef0197aaa50188b2eb5bb7b328bebb18a5bd14000701a101d79102000601a101a721dd1e0dbb06001901a1010e89010100000dff02000dc52bef098603a5dcc8ff8101fd84abe5e70184c5a99cf93c9fc1a4b72492f3fca10c86a6d48b0addb9839136000601a501c9e8abdb04000601a501b0ec938904000801a50118fcb0f704000901a501c8d09101989adb018998955bb7b328dcc518b7c314000701a501d9ef02000501a50143d921dd1d0dc507001a01a501fe01000901a501f702000dcd2bf7098603a7d5e197e901fe99edc1bf018593d1dfa13cc38df18f24a8a1f7890c8db5fd830ae3e4c8f92f0006019f01cbf6edd3040006019f01b1d4d2b1040009019f018b91cf030009019f01caddf90198f4d30189e99d5bb7b328f4cd18c5fb140007019f01dc87020006019f018121dd1d0dcd06001a019f01f601020000010700810df102000dd32bfd098601ff89fee6a10185ceb090ff3cdde7aad124b8a4b3970c92e1bbdd0ae8c59da7330006019501cdc1df8d040007019501a381ef030009019501969a91030009019501cca8a70199b88d018aa6835bb7b32986d318d0e5140007019501ddd90200060195019f21dd1c0dd306001a019501f0010200000deb02000dd92c8309860186898ec2dd3cf8c0e49324c8a6efa50c988cfab70aeda5f1d50883f3e6ad03cf8cd0c702d6d1a28f01b2f1b1ad5db989a730f9a9b919a1a2d30dacdce1069db3e903cdf2d50199fbc7018ae2e95bb7b32998d918dbcf0d87f506e1d303dfab01ec8b7bd544bd21dd1b0dd90b9f0a910983038101e701a5694d372321150f0b07050301130dea01020198002f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block15 (.nil))
      29 2219 0xfd502000ca32acd098620eda7b5de8d13db97d3b8bb08faf3bd99d506c987f192e902fea6bf88c701e5b0d985917893b4de8f36ced293c120e2b1a5a70af690b78d09dd879db708e298f6f9039f82b4bd02f688a7d301f981b98b5b000501b7014ae887f725dda7d714b3d3cf0ad8819105b1f3b114000501b70189fdbd71f58f24f5a321e89f1693950f000701b701adc902000601b701af1eb3220ca306001a01b701d40100080ed101000cab2ad5098613e884a6a9830980df85e48d06cdac8ce38103809fd7a1af01e6c69ae0e978e1dda0b736f29ee09920f7dfa08f0afd9fe08509e3b2e39f08e7f4b29103a190f6b502f7fc90db01faa3e0d352000601b30198e9df25f5f3bf14c0f9f70adefce905b5b58913000501b3018ad7b571f58f258dab21e89f16a1cd0f000701b301afe102000601b301d71eb3210cab06001a01b301c701000601b301af2ad9098613eebacfe1a70983d4ea89a906cfbe9acb8d03819ca3ade301e790fbced57988f1c1cb37848586c52182b69dc30b80e7b4c109e6c8c69308eae28fdd03a29897b102f8f6859f01faf4f4b750000501b3014bb19ad3268299b314c7cd8b0ae2bad505b795f514000501b3018b84b171f58f2599af21e89f16a8e90f000701b301b0ed02000501b3013deb1eb3210caf07001a01b301c101000601b301bd2ae709861484f8e0e6a5098df1898bcb06d6fdcaf7b70384d0add99901e996cecf8f7a91f8b5d137c2ab8cdf21a7e6d4b90b8da29c9309f1d4e0a908f4e297a703a5f1cae302fca0dd8d01fd90f9d550000601b30186c5e926ad9e8914def0910aeed38f05bda8ef13000601b301a1e371f58f25c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b301ab01000604b201c12aeb0986148baf8a9ec90990e6edb0e706d98fd8dfc30385ccf9e5cd01e9e1afbcfb7ab98cd6e537d491b38b21b2bdd1ed0b90e9f0cf09f4eac39d08f7cff4f303a6f8ebdf02fd9ad1d101fde28db950000601cc019ef6dd26b9c3fd14e5c3a50af290fb05bf89db13000501cc018ccedf71f58f25cfc121e89f16c9a70f000701cc01b5e302000601cc01c521dd210cc106001a01cc01a5010100000801301261100e2e020e04010412000904ca010f9d02000cc72af10986149580c8b2ff099597c3e8d106dcaaedbbd5038787ebf89b01ead1c0e1dd7af3eb88c337eeeaeccd21c2c08dfb0b9695afa909f9cb97cb08fbf4c1a503a8c3dd9902fed1c0b701fedbeb8f55000601b301c3c08b26cbfceb14efc0830af7addd05c1dafd13000601b301929971f58f25e1c721e89f16d4910e000801b301b501000601b301e321dd210cc706001a01b3019c01020000000cc92af3098614989bdd8f910996d2b5fb9f06ddb3f4afdb0387c691feb501eaf6f198d37b87b5998d37f7ddffe321c7ebccd50b97f999c709fb96898508fdabb08b03a987add702ff8ebad901ff84b58157000601b301cfd8c526d28fe514f2e9cd0af98cd305c2cbb313000601b301a8d771f58f25e7c921e89f16d7df0e000701b301b7fb02000501b3013eed21dd210cc907001a01b301990100050996010ccd2af70986149ed286c7b50999c89aa0bb06dfc68297e70388c2de8ae901ebc1d286bf7baec9baa13889c4a68f21d2c2ca890b9bc0ee8309feabebf90980998dd703aa8eced3038088af9d01ffd5c8e551000501e3014ce889b926deb5d914f9bce10afccabf05c4ac9f14000501e3018dd5d371f58f25f3cd21e89f16defb0f000701e301b98702000601e3018121dd210ccd06001a01e30193010100001b040f0c0218180f04051813050408050501010114000000163302181204012c050b070302022b000c068101d32afd098614a8a3c4dbeb099df8f0d8a506e2e196f3f90389fdd09db701ecb1e3aba17be9a7ebff38a49ddfd121e2c586970ba0ecacdd0a838cc0a70984bdda8903abd9c08d0381bf9e830280cfa6bb50000601b6018cd2e726f0eec71583b9bf0b81e7a105c6fdc113000601b601998d7290f92685d321e89f16e9e50e000701b601bad902000601b6019f21dd210cd306001a01b6018b010100000f8902000cd52aff098614abbed9b7fd099fb3e2eaf306e3ea9de7ff038abbf6a3d101ecd793e2977bfcf1fcc938ad90f2e721e7f0c4f10ba2d096fb0a84d7b1e10985f4c8ef03ac9d90cb0381fc98a50280f7f0ad5a000601b60198eba126f781c11586e3890b83c69705c7edf713000601b601afcb72a2ff268bd521e89f16edb30e000701b601bb9f02000601b601a921dd210cd506001a01b60188010200000f8102000cdb2b85098614b59097ccb309a3e4b9a2dd06e785b2c491038bf6e8b69f01edc7a586f97cb7d0aea738c7eaaca921f7f380ff0ba7fbd5d50a89b8868f098a9995a103ade882850383b3878b0281f1ce835a000601ba01bdb4cf2789baaf1590dfe70b88e2f905cabf9913000501ba018ef38572d991269ddb21e89f16f89d0f000701ba01bcf102000601ba01c721dd210cdb06001901ba010f8001020000010700810ef302000ce52b8f098614c597ff998d09ab8af3ffe306ecb2d588af038eaea6d5a101ef829799c77d99c3819938f4aa8c972292ccbac10bb0eee8eb0a91aebdb10991abbf9f03b0ba94bb0385e3eab50283bcbfbd0192ebfcab4dfaaef127a8999115a1afd90b91bdc705cef1a778000501da018fe3bb73b3af26bbe521e89f178aa30f000701da01bfcf02000501da013ff921dd210ce507001a01da01f20102000024240c1301130616040e0b010c0000000b0f130503091e040101341202010e24000a01b9010cf92ba3098614e5a7ceb2c109b9d7e9b9ef06f78d9a90eb03939da393a501f1f7fbbee37edda8a6fd39cda9cbf322c7ffadc50bc2d58f970aa19babf5099fd0939b03b5deb9a7038ac5b1890286d2a2b177b183ff44c3ba8325c2ce8712d89bbb09e588a5058feead02d5dfad0191c4a774e7eb26f7f921e89f17aeaf0d87f506e1d303c58b01ec8b7bd540dd21dd210cf90b9f0a910983038101e701a5694d372321150f0b07050301130ed7010101af00310101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block16 (.nil))
      32 2637 0x119302000bbf29e909861ee1cff78ab112bac9c7b9b708b1f2f1f7990693c397e8bd02e5fbd0d2b301d6e3e3cb8570c0baa19b3391d4d4f51ed7b2e6930a9d90f7b1098de6f4e3089ae1d38d0384ccfca102dea0c6af01e994cac769fddc894686c1a323a9f483138db4db0a80f7850585fea573000501bb018199a167d9bd22c8bf21e89f14ded909b6d7068c9d03929d18000601bb01bb1eb3220bbf06001901bb01119202000501bb01fd02000bc929f309861efcb2a3dfc712cad1af869108b999acd49f0698f0baacdb02e8b38ef1b501d89ed5ddd371a2acf48d33be94b4e31ef28c9fd50aa6848ac70995ddac8508a1f3fd8b03879f8ed702e0d1a9d901eadfbc816ad9f8af46c3bbc523c8d2e5139e84cd0a89d1d3058ab0b372000601bb0189d768b3db22e6c921e89f14f0df09bef1068c9d0394fb17000601bb01ed1eb3220bc906001a01bb01fc0102000010f902000bcb29f509861f81dfc6a3e512cdecc3e2a308bad49ee6ed0699f9c1a0e102e8f1b4f7cf01d8c48694c971b5f784d733c787c7f91ef7b7deaf0aa7e7f4e50997a89dbf08a3aaebf10387e2df9502e18ea3fb01eb8885f36aecb19d46cfd3ff23cee5df13a1ae970a8bb0c9058ba0e978000601bc01a09568c5e122eccb21e89f14f4ad09c0c3068c9d0395c117000501bc0139f71eb3220bcb07001a01bc01f8010203000706a1010bcf29f909861f8cba8baca112d4a2ed9ac708bdca838c89069c8bcf88ed02e9ee81848301d98ee782b571dd8ba5eb33d8edeea51f828edbe30aabafc9a1099abe80b308a698c9bd0388ea809102e28898bf01ebd999d76b91a2f946e884f323db8bd313a881ab0a8eeeb5058d81d56f000601b801cd9168e9ed22f8cf21e89f14fbc909c3e7068c9d0396cd17000601b8018b1eb3220bcf06001a01b801ef01000601b801d129fb09861f91e7adf0bf12d7be81f6d908bf84f59ed7069d94d5fcf302eaaca78a9d01d9b497b9ab71f0d5b6b533e1e181bb1f87ba9abd0aad93b3bf099c88f1ed08a7cfb8a30389add0cf02e2c592e101ec81e3c96ba3dbe746f49dad23e19ecd13abaaf50a90cdab058df28b6e000501b90182e3cf68fbf322fed121e89f14ff9709c5b9068c9d03979318000601b901951eb3220bd106001a01b901eb01000509b0010bd529ff09861f9cc1f2f8fb12ddf4abaefd08c1fad9c3f3069fa6e3e4ff02eba8f396d101d9fef8a7977297e9d7c933f3c7a7e71f929197f10ab0db87fb099f9ed4e108aabd95ef038ab4f1cb02e3bf87a501ecd2f7ad57000601c0018ccea123edc4c113b1fe890a948b97058fd2f713000601c00190cb699fff238ad521e89f1586b309c8dd068c9d03989f17000601c001a91eb3220bd506001a01c001e301000806ba0110d702000bdb2a8509861facc9dac5d512e7c5e9c3b308c6abaffbdd06a2c1f8c19102ece3e5a99f01daef89cbf972d2c889a7348ea0e1a91fa293d3ff0ab686c6d509a3ffa98f08aee1e2a1038bffe38502e4f5f68b01edccd5835b000601f301b197cf23fffdaf13bbfae70a99a7f90592a49913000501f30183d48569d691239cdb21e89f15919d09cdd3068c9d0399f118000501f3013ac71eb3220bdb07001a01f301d6010200001c01010a043a0c03040203300206040304040118000518010101012b040118130101010127060103130302011415000501010704c60100000be72a9109861fccd9a9df8912fae8e5ec9f08cf8cdcebb106a8f8a1f9b502efd9c9cebb01dccfac95bd73c884ece334c3d3d4ad1fc298cc9b0ac0ddc48909adc0d1eb08b7aafb85038f95c5f902e7e3d3d701efc090af59000501ce0147faaaab24a4ef8b13cff4a30aa3e1bd0597c6dd14000501ce0184daf96ac2b523c0e721e89f15a6f109d7bf068c9d039d9518000601ce01831eb3220be706001a01ce01bf010100000c410b073108030b01020a10000708fb0110a902000bf32a9d09861fece8f8f8bd138e8be2958b08d7ee89db8506afaecbb1d902f2cfadf3d701deafcedf8174bdc1d09f34f986c7b11fe29dc4b70acbb4c1bd09b781fac708bff493e90392aba8ed02ead1b1a301f1b3cbdb5b000601b901c3bd8724c9e0e713e3eddf0aae9b81059ce9a113000507a70185e1ed6baed923e4f321e89f15bcc509e1ab068c9d03a0b918000601b901bf1eb3220bf306001a01b901a801000508fb010bfb2aa5098620829e8389b5139af8b585d308ddd9d2a5bd06b3d2e781f102f4c8c68cbf01dfc590bad9758bea92c7359cd394891ff7cbbf9f0ad2c3eab509bdadc0af08c5cfcf810394b9eae502ecc59aab01f2d5f3a357000501bd0148f49eef24e2accf13f194870ab596d905a0aaf902ebcc810186bbe571f58f23fcfb21e89f15cafd28000701bd01a2d101d4e56fbb3be71eb3220bfb0e001a01bd01990101000001070081000c872ab1098620a2add2a2e913ae9bb1aebf08e6baff959106ba8990ba9502f7beaab1db01e1a5b3849d7681a6f68335d286878d2097d0b7bb0add9ae7e909c6eee98b08ce98e7e50397cfcdd902efb2f7f701f4c9aecf61000601b901bdb1cb25879eab14858dc30abfd09d05a5cdbd02eeb8e50187c2d971f58f24a18721e89f15e0d127000701b901a5f502000601b901a31eb3220c8706001901b901108301010000000c8d2ab7098620b2b5b9efc313b7ecefc2f508eaebd5ccfb06bda4a596a702f8f99cc4a901e295c4a8ff76bc85a7e135ecdfc0cf20a7d2f3c90ae2c6a6c309cbcfbdb908d2bdb49703999abf9302f0e9e6dd01f5c38ca55e000601bc01e1faf92599d799148f8aa10ac4ecff05a89edf02efef970188869371f58f24b38d21e89f15ebbb27000701bc01a7c702000601bc01c11eb3220c8d06001a01bc01f9010100000ff302000c912abb098620bd8ffef7ff13bea398fb9908ede1b9f29706bfb6b2feb302f9f5e8d0dd01e2e0a596eb76e399c8f535fec5e6fb20b2a9f0fd0ae68dfaff09cee5a0ad08d5ab91e3039aa1e08f02f1e3dba101f694a08960000501bc0149faabed25a5fd8d1495ddb50ac8aaeb05a9ffcb02f0e8e30188b38f71f58f24bf9121e89f15f2d728000701bc01a8d302000601bc01d51eb3220c9106001a01bc01f2010200000fe902000c972ac1098620cd97e6c4d913c7f4d78fcf08f29290aa8106c2d1c7dac502fbb0dae3ab01e3d0b6bbcd779df7fad336999fa0bd20c2acad8b0aebb9b9d909d3c5f4db08d9cfde95039becd1c902f39aca8701f78dfddf60000601d4019ef59b25b8b5fb149fda930acdc7cd05acd0ed13000501d40188f6c971f58f24d19721e89f15fdc10f000701d401aaa502000501d4013cf31eb3220c9707001a01d401e80102000002020101193b01030402023d050202041016000701c1010fdb02000c9f2ac9098620e2ccf0d5d113d4e1aa809708f7fdd8f4b906c6f5e3aadd02fda9f2fc9301e4e5f897a577eca0bcfb36bcebed9520d7daa7f30af2c8e2d109d9f1bac308dfab99ad039dfb93c102f58eb38f01f8b0a5a70192ebfcab4acfd78325d181e314ad80bb0ad4c3a505b092c502d5dfad0189d0c171f58f24e99f21e89f168bf90d87f506e1d303acbd01ec8b7bd53d9b1eb3220c9f0b9f0a910983038101e701a5694d372321150f0b07050301130fda010201ba00390101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 272 0xf950200051e018d0202020106060c121e1731050e0202011100063f010f8b020100000f810800056601f502680f19180711070a0501012b0515030110050ef31600052f01d9020c050710360b0204020202141f0d0b01101300052d01d302211b150230011807111601020c050ed1020300000ecd0221331f0c020101080326031401010e2800052a01cb0100050601ad0100052401a9020a0806012d0308100e03020202011816011502010101161900052c01a701000506019b01000506018d020100000e8b020f0308012f2e020101180e0a0d060101030112050200000e812100051f01f90201010318230d5c08071e1b0414050e050df7020300000df1020100000deb02012200430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block18 (.nil))
      36 199 0x10ed0200050601e50100050601d90100053b01c10246010118150101010a1c0304030309020a01120502000010ab021105180218186e070318120c0b040202100510a90203000010350005740110850200050601fb0100050601f50100050601eb0100052301dd0202041b0e062d0501010e150a0f080201010112050fdb1800053901d70100050601c90100050601c30100050601ad0100050601a7020100000f9f0211071701152103080601181f0505020610050f9d020300000f9b02012400470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1439,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 291 0xf9702000520018d021303091914042e0112150307090b020101011400050194010f8b020100000f830800056801f5020402024407580c0d0102042820010e050ef31400053101db0277292e0305010e0b1802070705021000083101d30211072902052e01010c0b01180d0c0e050ed1020300000ecd02161e04110b140d04060f0a2107070101102c00052601cb0100050601ad0100052001a902190201230d1813020101010b2203050e02041400062c01a701000506019b01000506018d020100000e8b020f0605011405141c042c180901070302010212050200000e81020100000df902040714102c0503020141050101020e050df73a00051b01f3020e25240103010501010c31040303010110050df1020300000deb02011e00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1439,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block20 (.nil))
      36 202 0x10ef0200050601e70100050601d90100053701c102122a1301180c0a01012e0b07010103020101120502000010ab020a071005333d1905020101020c0510a902030000109b02010000108702120e16301502021306310a0510854700052901fb0100050601f50100050601eb0100051d01dd02380802360c310907010101010c050fdb1200053701d70100050601c90100050601c30100050601ad0100050601a7020100000f9f021801051202083906171a02090a040e050f9d020300000f9d02012200470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block17 (.cons rankEight1155Head1297component_02Block19 (.nil)))
      17 911 0x11cd021d05010106121701124d010711010e0511cb1500051f01c30201000011bf02170201301217010c1002110619010e0511bd0203000011b1021a081a12062905010b02150f09040b01100502000011953800050601ff0100050601fb0201000010f3026c0c260a1206130203111d0216010101100510f102031e000c01011206d7010302010101020c24187808241a030e0f0007038e0111cb02000ba729d109861ea1b0d8d7c9129483cee7df08a0b09897f10686d6c4f7f502e0908887fb01d3a39eb7fd6ed5c0daa332a6eeeeed1e97a8f5db0a87e2fcc908fae4a3ab0889cfa1c502fea1b6b902d8c58b9701e5add3ef0193d4bbd34cb9f1a522e090cb14ecf0ad0af5fdf306a1eba102fda2ab7f8bb972c6976680f52280a721e89f14b3b109a2ff068c9d038bd50193000601be01c31eb3230ba706001a01be01ca0102000011c102000bab29d509861eac8b9de085129ab9f8a08308a3a5fcbd8d0688e8d2e08102e18cd494af01d3edffa5e96efcd4fbb732b8d595991ea1fff38f0a8baad18508fdfa869f088cbcff9102ffa8d7b502d9beffdb01e5fee7d3019488dba74cd4f7f122ecb6bf14f4a0d90af9ecc706a486fd02fea99f7fb8b572eedb66a581228cab21e89f14bacd09a6a3068c9d038ce10198000601cf01d71eb3230bab06001a01cf01c0010200002416170b041a0a230d190a10000b01e501ad29d709861eb1b8c0a4a3129dd58cfc9508a4e0eecfdb0689f1d9d48702e1cafa9ac901d493afdcdf6f909f8c8132c1c8a8af1ea7abb1e90a8d8ebba308ffc4f7d9088df3edf702ffeca7f302d9fbf9fd01e6a7b1c50194a2eb914ce2bb9722f2c9b914f7f8ef0afbe3f106a594eb02feecd97fcef37382fd66b7872292ad21e89f14be9b09a7f5068c9d038da7018e000601e601e11eb3230bad06001a01e601bb01010000080b24300201121b030d0b010c00000003100401180e0901081f07320c0804011026000a01c3010bb329dd09861ec1c0a7f0fd12a7a6cb90cb08a991c587c5068d8ceeb09902e385ecad9701d583c181c16fcafdbddf32dca1e1f11eb7adedf70a92b9f9fd0984a5cc87089298baa90381b799ad02dbb2e8e301e7a18f9b0194f19acf4d8b8589238582a7158381b10b81c9ef06a8beb50380b787018092ad73bfe366ed9922a4b321e89f14c98509aceb068c9d038ef901d4e56fbb38ff1eb3230bb30b9f0a910983038101e701a5694d372321150f0b070503011311ad010101b900110101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block23 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1297component_02Block14 hcut01) (.cons rankEight1155Head1297component_02Block11 (.cons rankEight1155Head1297component_02Block10 (.cons rankEight1155Head1297component_02Block13 (.nil)))))
      17 160 0x11b1026809071e2a11051a150c0701021000110180011e010f0a06110118110718170109010d0101121300157f01057301e1020704020e0b172c02010101180f071209100510df020318001a640111af020a02190e39011e0f01010d0106020301100502000011ab02010000119d02018a060f09180f020403151a01021401021005119b0203000011833c00050601ed0201000010e9020109001d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2310 0xefd02000ce52b89098614ba9ce4cd9b09a68d8ae8f506e8def6ef89038cd9d8f8a701ee82cefbb17cd6da8fef38d5fab5e12280afed870baae5a4ad0a8bfa89970991abbf9f03aed3addd0385e3eab50282b281eb55000501b6014dfaaef127939bb715a1afd90b91bdc705cbf1d114000501b6018f96dd73b3af26bbe521d699178aa30f000701b601bfcf02000501b6013ff921cb210ce507001a01b601fc01000501b601e302000cf92b9d098614da9ba1b58709b4d29ae9c906f3b3e0bcad0391c688f8c301f0f6ebe1f57e99d6f6ab39aecab5e522b5c6a0a30bbcc28ae10a9bdebcf3099fd0939b03b3f4e9d1038ac5b1890285c68c9701929dcced4ef4a3b527d0b89315c2cfbd0ba2f2e305d4d1956d000501b50190f6d174e7eb26f7f921d69917aeaf0f000701b501c58b02000601b501dd21cb210cf906001a01b501e201000507a001db02000cff2ba3098614e3e7cda18109b980c683af06f6cd99e0ab03938097abe501f1e6c19aa37ed495fbbd39c995cfb322c5c096850bc1eadcd70aa0bcccb509a3f4dfcd03b5beeee7038bfc9fef0286bfa8f177a8b5bf58000501df01bff3c703000901df01929eab03000601df01b9e7759dfd2789ff21d69917b9990e000701df01c6dd02000501df0140fb21cb210cff07001a01df01da0102000011040410091602120c09030102010119180f04020301160000000d030201010601a30611070f1b13060e2f000b09d901832ba7098609bbf4e2e9f306f8de95a2ff0393fca0f8d101f2b0fa95977efb95a9c939daf2b5e722d091b9f10bc5b0bdfb0aa3d0d6e109a6e2bd9903b6c5c7cb038cf694b302879091ad77cd93c34e000501af01cbb9ab03000901af0193e8ff03000601af01e6cb75c28927968321d69917c0b50e000701af01c7e902000601af018f21cb200d8306001a01af01d501000502dc01d302000d852ba9098609bdaef19d9506f9e6d384a90394baa5df8701f2d696d2d17f8ed580cf39e3e0e98122d5ba8be70bc793aecd0aa59adbf709a899abff03b788f3fd038db38ed50287b8c5cb77dfc2c5449ef0d525d19c9d5a000901ad0194cea903000501ad0191fcfd75d48f279c8521d69917c4830f000701ad01c8af02000501ad01419921cb200d8507001a01ad01d201000605b4019d2bc1098609cee89e84ad0786ccb894a1039aa2dfac8f01f694ecb4890180f8d195973ace8dcfb92395a1e2ef0bdcb5f6a50ab89399ff09b9abddc703bdb188d503938ec9ed01f1ef92db79bbf6dd4f000501b00196bef503000901b0019e8ea103000601b00189d577acd727e49d21d69917efab0e000701b001cef702000601b0019121cb200d9d06001a01b001b5010100000eb102000da12bc5098609d1dcbaeaf10788ddb3d6f5039b9ee8f8fb01f6dfa5aefd01819fd0c3a33adfeab5ed239ff386db0bdffbd7c90abba7a4ab09bc99bb9303beb7e1b9039488beb101f2b8a5b779e0d4e159000501b001a284d903000901b0019fd8f503000601b001b6b977d0e327f0a121d69917f6c70e000801b0018301000601b001a521cb200da106001a01b001b001000501b001af02000da32bc7098609d396c99e930789e5f1b89f039bdceddfb101f784c1ecb70181b3909aa93ae8d8e98723a59bd8d10be1dec89b0abcf1a9c109bdd0a9f903befb8deb0394c5b8d301f2dceee579f383e3449ef0d526a7e7cb12ce9edd09dfebc305a0be9f02d4a8fb0194cceb77e2e927f6a321d69917fa957b000701a701d0c902000601a701af21cb200da306001a01a701ae010200000ea302000dad2bd10986078f90a69ef1039e9385dfbf01f8bed09fd9018294cecdc73b9580e98923bfe6f29f0beaccfbb50ac4e3c3af3b000601a401c1cbebe504000601a401c0d7ae9904000901a401c2fcc903000901a401c0b6af0195bce50187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e121cb1e0dad07001a01a401a2010006049901b92bdd09860795c398e6ed03a187a2c68301fa9dfb90b5018389ccd7eb3bca979ca523dfdadde30bf59e9fa10ace9fe2b331000601ca01c4dff69104000701ca01cfb48d03000901ca01d981e503000901ca01c3c9b30196c39101889ec95bb7b328b8b918a1ef14000701ca01d6cb02000601ca019d21cb1e0db906001a01ca0195010100000202010c2a21070119150f0d0c0000000e0a1e3f02011311110c05030c22000a06aa010dbb2bdf09860796cbd6c89703a1c5a7acb901fac397cdef01839d8caef13bd385cfbf23e583afd90bf7818ff30acfe9e7c932000601ab01c5a3a2c304000601ab01afe9c3f704000901ab01dcd7ff03000901ab01c48cc90196d9c30188b2eb5bb7b328bebb18a5bd14000701ab01d79102000601ab01a721cb1e0dbb06001a01ab019301010000010700810e8902000dc52be90986079bf68baee903a3fbbfacc701fbfda681910183fecae28f3bffadcfc123ffcec9a70bffefc38d0ad7dc81b73f0006019e01c7f480bd040006019e01b0ec9389040009019e01ef8781030009019e01c6dcb70197c9bd018998955bb7b328dcc518b7c3140007019e01d9ef020005019e0143d921cb1e0dc5070019019e010e8801020000000dcd2bf1098603a5f3d2c69f01fd9297f6f90184ccc9bea73ca2e79ca92494f190ff0c86fb85d50ade84968f330006019e01ca81b285040006019e01b1d4d2b1040008019e0118fddfe9040009019e01c8e98f0198a3850189e99d5bb7b328f4cd18c5fb140007019e01dc87020006019e018121cb1d0dcd06001a019e01ff010006019e01d32bf7098603a7ade0f9c101fe81edafa701858788c3b93cbdb2b5f724a4eb86e10c8ca3d7cb0ae2e2a5d12b0006019801cbcbb79b040007019801a381ef03000901980188e2b7030009019801cab2d10198e69b018aa6835bb7b32986d318d0e5140007019801ddd90200060198019f21cb1d0dd306001a019801f90100050198010dd92bfd098601fef1c2e7d50185c1c7c8cb3cd7fdcfc524b4e4fcc30c91cca9c10ae7c0b59307ffcf99fb03cd95bcb102d59ab3a901b2f1b1ad5d8799d130df99cf1993e5850da5cce7069a8a9f03cbfc930199a9b1018ae2e95bb7b32998d918dbcf0d87f506de8503dfab01eb8d7b9344bd21cb1c0dd90b990a910983038101e701a5694d372321150f0b07050301130df30101019500370101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block24 (.nil))
      30 2408 0xfff02000c912ab5098620abe5a8d4b913b3effee5ef08e984adffe106bbfad4f7a502f8ac8faacb01e1e7a2e6ad76a3e7c7f335e1ddcf9d20a184fcab0ae0aca9b909c9d4affb08d5ab91e30398c6e5a902f1e3dba101f590efff5b000501bc0149faabed2592899b1495ddb50ac8aaeb05a793cd14000501bc0187eaa971b8a924bf9121d69915f2d70f000701bc01a8d302000601bc01d51eb3220c9106001a01bc01fe01000501bc01f502000c972abb098620bbe4c788af13bdbcaad1e908edb2d999c706bf948e9ba302f9e69ddded01e2d6f89edb76dea6cd8535fca8e8eb20b0fef28d0ae5d4fbaf09ceb2bfbd08d9cfde95039a90eabf02f39aca8701f68a8cd95a000601bc019ef59b25a4b89d149fda930acdc7cd05a9e3bb13000501bc0188adbf71b8a924d19721d69915fdc10f000701bc01aaa502000501bc013cf31eb3220c9707001a01bc01f4010005069d01e702000c9f2ac3098620d18e9aa2f713caa28fe1e108f39b92e6cf06c3b685a0cb02fbdeb0f7c501e3ebea94c377aca5a99d369fe2b5d320c6a1b9e50aece0bdf709d4dad49508dfab99ad039c9e9c8702f58eb38f01f7abddd15a000601c001cfd78325bcf6f514ad80bb0ad4c3a505ada3a313000601c001878771b8a924e99f21d699168bf90e000701c001acbd02000601c0019b1eb3220c9f06001a01c001e601020000010700810fe102000ca32ac7098620dbe383f09b13d0d582a9dd08f68fafcd9306c5c780e39f02fcdabac4b101e4b6a38fb777d3a4d7a936b1bf9c8720d0f2ddd10af0a69f9b09d7eedec108e298f6f9039da4f4eb02f688a7d301f7fcc68d64000501d9014ae887f725c996a114b3d3cf0ad8819105af839714000501d90189b3eb71b8a924f5a321d6991693950f000701d901adc902000601d901af1eb3220ca306001a01d901e0010200000a1d121e152b08040c0305100005100140081815171b090a010401010c0d000a0ed6010cab2acf098613ddbae7b9d508fbf7e99a9b06c9e8f7e8c702fed2cdde8901e5cb95859f78a1a3b3c136d4f8e8ef20e695a5a90af7b1e1e309de96f39908e7f4b291039fb2a6b302f7fc90db01f99e978551000601c80198e9df25e1d4f914c0f9f70adefce905b2c2ff13000601c8018db371b8a9258dab21d69916a1cd0e000701c801afe102000601c801d71eb3210cab06001a01c801d3010100000e250d051330130518010a100008079f01cd02000caf2ad3098613e3edda81d108feec8680df06cbf9f3ab9b02ffced7aaf501e695ce809378c8a2e1cd36e6d5cfa320f0e6c9950afaf7c38709e1aafdc508eae28fdd03a0b8ff9702f8f6859f01f9eeffc154000501b6014bb19ad325edf4a514c7cd8b0ae2bad505b4a2f314000501b6018aba9771b8a92599af21d69916a8e90f000701b601b0ed02000501b6013deb21cb210caf07001a01b601cc01000501b601b702000cbd2ae1098613fa9feafdc3098982eae7cd06d3b5a3d4c1038380f8f7ef01e89a95aea979d0e0c2f737a4dab5d921968386cf0b87abd7c509ecb1a1df08f4e297a703a490b5f502fca0dd8d01fc89ed9354000601b60186c5e92698e1ff14def0910aeed38f05bab2c913000501b6018bd6f571b8a925c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b601b601000505e901b102000cc12ae509861480d2ddc5bf098bf787ce9106d5c69f97950383fd82c4db01e8e4cea99d79f7dff18337b6b79c8d21a0d4aabb0b8af1b8e909efc5ac8b08f7cff4f303a5978ed902fd9ad1d101fcdad5cf54000601b3019ef6dd26a581ab14e5c3a50af290fb05bc92bd13000601b30183d971b8a925cfc121d69916c9a70e000701b301b5e302000601b301c521cb210cc106001a01b301b001000605e901c72aeb0986148a9f89b1b90990a5b2e7f706d8dfd8bb930385b790f7fd01e9d4a3e1cb7ab29ef69537d182b5db21b0cea09d0b909a8adf09f4a3bbcd08fbf4c1a503a6e193ef02fed1c0b701fdd3f2a950000601b601c3c08b26b7b0ad14efc0830af7addd05bee2ab13000601b601c6ef71b8a925e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b601a7010100000fa502000cc92aed0986148db8c2d5b70991dfc19b9906d9e8969cbd0385f595deb301e9f9c09f857ac5decd9b37d9f0e8f521b5f6f2930b91fcfbb109f5edc0e308fdabb08b03a7a4c0a102ff8ebad901fdfca6c75a000601ca01cfd8c526bdc08314f2e9cd0af98cd305bfd2a513000501ca018cdda171b8a925e7c921d69916d7df0f000701ca01b7fb02000501ca013eed21cb210cc907001a01ca01a4010200001a19290701013004080902020c12000804b5019f02000ccd2af109861493ebb59db30994d3de81dd06dbf991df910386f19fab9f01eac3f999f97aecddfba737ebcdcfa921c0c895ff0b95c2dcd509f981cb8f0980998dd703a8ab9985038088af9d01fecd8f8354000501b6014ce889b926c9dfaf14f9bce10afccabf05c1b29914000601b6018a8571dae725f3cd21d69916defb0e000701b601b98702000601b6018121cb210ccd06001a01b6019e010200000f9702000cd32af70986149db7e189ad099982899bc306df92cb838f0388abaddec101ebb3ced2a77ba79d80b9388698e8f721d0c28be10b9aebaecb09fddfdad10984bdda8903a9f59e9b0381bf9e8301ffc6abdd5a000601b3018cd2e726dc8eb11583b9bf0b81e7a105c4828713000601b301cd9b7290f92685d321d69916e9e50e000701b301bad902000601b3019f21cb210cd306001a01b3019601000502ff010cd52af9098614a0d19aadab099abc97cee506e09b88e4b90388e9b2c4f701ebd8eb8fe17bbadcd7bf388f879c9121d5eaddd70b9cce9f9d09ffa9dfe70985f4c8ef03aab8cacd0381fc98a501ffeedffb51000601cc0198eba126e29e871586e3890b83c69705c4f28113000501cc018de3cd72a2ff268bd521d69916edb30f000701cc01bb9f02000601cc01a921cb210cd506001a01cc0193010100000c0312034b180f090a02090101020e14000701bb010f8b02000cdb2aff098614aa9dc699a5099eeac2e8cb06e3b4c288b7038aa3c0f89901ecc8c0c88f7bf59bdcd138a9d2b5df21e5e4d3b90ba1f6f1930a8487efa9098a9995a103ac82cfe30383b3878b0280e7fcd501929dcced4dbdb4cf26f4cd891590dfe70b88e2f905c7c1ef02d4a8fb018ea6e372d991269ddb21d69916f89d0d87f506de8503bcf101eb8d7b933fc721cb210cdb0b990a910983038101e701a5694d372321150f0b07050301130f8a010201b400350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block25 (.nil))
      30 2489 0x7020200050101010927010c6a0c0d0118181801140e000801d401cb02000bad29d109861ea19cd8c8b51293f7ceded308a0aaddfcbd0686d2c4f4f102e08e9fa9bf01d3a292e5d96ed4f7c7c732a6cdcf891e9794fc9f0a87dca9b508fadeadaf088df3edf702fe9fb9e502d9fbf9fd01e5acbca30194a2eb914cb9bee122dff9cf14ece2c90af5f6d706a594eb02fda0af7f8ae57382fd66b7872292ad21d69914be9b09a7f5068c9d038da70192000601d001e11eb3230bad06001a01d001ca010200000e01200d0f0c0c0c3908020203010e14000708f50111bd02000bb329d709861eb19bf6fcab129dc3facacd08a4d98996a30689ebfe98ef02e1c8addce101d491e89e876f8fb6ccd932c198e8d71ea78ef2810a8d84fbab08ffbcbcf1089298baa902ffe9befb02dbb2e8e301e6a5d8fd68d6f9f345bdaec722f2a8d112f9bb9f09f6bdc104fe85e702d4a8fb7fcdfb66ed9922a4b321d69914c98509aceb068c9d038ef9018f000501bb0138ff1eb3220bb307001a01bb01bc01000501bb01a102000bbf29e309861ed19ab3e49712b0dcd2a2c108adb5dfc9ef06909ef0e0eb02e4bccac3a501d5f1938ee37084b4d6fd32f6af9bf31ec782ddc50a97d69f970988f8dbf5089ae1d38d0382fdc9a702dea0c6af01e89892b169c593ff4686c1a3239786d5138db4db0a80f7850583a5c372000501bb0180d4a767d9bd22c8bf21d69914ded909b6d7068c9d03929d18000601bb01bb1eb3220bbf06001a01bb01a001000501bb018b02000bc929ed09861eebeebbe5b112c0dbf0d6b708b4d8a7ca990695c9a5c7bd02e6f2e2c3b301d7aba1c28570e5f38a9b33a2d79bf51ee1cdf7930aa0c4d2b10990eaf5e308a1f3fd8b0385cea7a102e0d1a9d901e9e297c76aa0ff8946c3bbc523b5d583139e84cd0a89d1d30587d5a572000601bb01c4a168b3db22e6c921d69914f0df09bef1068c9d0394fb17000601bb01ed1eb3220bc906001a01bb018a01020000118702000bcb29ef09861ef198f0cc8312c3f5a9fab508b692b5fdbb0696d1e3a8e702e7b0e7a9e901d7d0bdffbf70f9b2e1a133abc5cf8f1ee6f6c9890aa2a7c3830992b4faf908a3aaebf1038691d3d302e18ea3fb01ea8acbe56ab3ae8b46cfd3ff23bbe4d913a1ae970a8bb0c90588c59f78000501b90181dad368c5e122eccb21d69914f4ad09c0c3068c9d0395c118000501b90139f71eb3220bcb07001901b901118601020000000bcf29f309861efbedda99a712caa89cc2b108b986d2e3ff0698e2deebbb02e8acf0f6d501d89af6fab371a0b28fad33bda2b5c31ef1c7ecf50aa5eda4a70995c985a508a698c9bd038798acb702e28898bf01eadbb4a15e000601b901e884f323c8848513a881ab0a8eeeb5058aa59313000601b90187b768e9ed22f8cf21d69914fbc909c3e7068c9d0396cd17000601b9018b1eb3220bcf06001a01b901fd0100050c99010bd129f509861f81988efff912cdc1d5e6af08bac0e197a10699eb9ccce502e8eaf5dd8b01d8c093b7ed71b3f1e6b333c690e8dd1ef6f0beeb0aa7d094f90997938abb08a7cfb8a30387dbd8e902e2c592e101eb83e8bf57000501d40146f49dad23ce93db13abaaf50a90cdab058b958d14000601d4019de968fbf322fed121d69914ff9709c5b9068c9d03979317000601d401951eb3220bd106001a01d401f9010100000405050f1a01012e0101240c090c030110160007098d0110f102000bd529f909861f8becf8cd9d12d3f4c8aeab08bdb4fdfde5069bfc988fb902e9e6ffa9f701d98accb2e171daf194bf33d7edcf911f81c1e2d70aab95f69d099aa794e708aabd95ef0388e2b1cd02e3bf87a501ebd4d0fb5b000601bc018ccea123dab38713b1fe890a948b97058cf58113000501bc0182cacd699fff238ad521d6991586b309c8dd068c9d03989f18000601bc01a91eb3220bd506001a01bc01f001000501bc01e502000bdb29ff09861f9bec97819312ddc0f49aa508c1e3a997cb069f95d1b3b702eba18ddd9901d9faa1eb8f7295b099d133f2b8e8df1f91bbd8b90ab0bec893099f85a4a908aee1e2a1038aacb6e302e4f5f68b01eccdedd55a000601bc01b197cf23ece28913bbfae70a99a7f9058fc4ef13000501bc01838de369d691239cdb21d69915919d09cdd3068c9d0399f118000501bc013ac71eb3220bdb07001a01bc01e401000501bc01cd02000be72a8b09861fbbead3e8ff12f0d9cbf29908cabfffcb9706a5c8c3fbb302ee95aac3dd01dbd9ccdbeb738aaea3f534a7cf9bfb1fb1afc3fd0abb8febff09a8c1c3ad08b7aafb85038dc0c18f02e7e3d3d701eec0a7895a000501bc0147faaaab2491c08d13cff4a30aa3e1bd0594e4cb14000506940184948f6ac2b523c0e721d69915a6f109d7bf068c9d039d9518000601bc01831eb3220be706001a01bc01cc0102000010b502000bf32a9709861fdbe990d0eb1383f2a3ca8d08d39cd5fee306abfbb6c3af02f189c7aaa101ddb8f7ccc773ffacae9934dce5cf971fd1a3afc10ac5e18feb09b1fde2b108bff493e90390d4cbbb02ead1b1a301f0b2e0bd60000601bd01c3bd8724b69e9113e3eddf0aae9b81059a84a702e9d8e901859abb71b8a923e4f321d69915bcc527000701bd01a0b901d4e56fbb3bbf1eb3220bf30e001a01bd01b40102000001070081000bfb2a9f09861ff192e3ebb31390d888da8508d9858fcbeb06b09dadc8d702f381dac3f901decde9c2af74cdab8ab135809f9bff1fe6c5f7990accecd2b309b8a5f78908c5cfcf810392e1fd8302ecc59aab01f1d4b1b561000501bc0148f49eef24cedce913f194870ab596d9059dc48f02ebcc810185f48371b8a923fcfb21d69915cafd28000701bc01a2d102000501bc013be71eb3220bfb07001a01bc01a501010000109102000c872aab0986209191a0d39f13a3f0e0b1f908e1e1e5ffb706b6d0a090d302f5f5f7aabd01e0ad94b38b75c2a994d535b5b5cf9b2086b9e2dd0ad7bdf69f09c1e2968d08ce98e7e50395f687af02efb2f7f701f3c6eae960000601df01bdb1cb24f3baed14858dc30abfd09d05a2e3eb02eeb8e50186faaf71b8a924a18721d69915e0d127000701df01a5f502000601df01a31eb3220c8706001a01df0190010200003130060b041b050e040103160c00000013031703133202230a040c0d0c22000a01c0010c8d2ab1098620a190bf879513adbd8c9df308e69091999d06b9e9d9b4d102f7b085dddf01e19ce9ebb975fce899e735d080e8e92096b3d8bf0adce6c89509c6c0a5cf08d2bdb4970397c08cc502f0e9e6dd01f4c087c301929dcced49e1faf92585e9ef148f8aa10ac4ecff05a5b3d902d4a8fb0187bdc571b8a924b38d21d69915ebbb0d87f506de8503a7c701eb8d7b933cc11eb3220c8d0b990a910983038101e701a5694d372321150f0b07050301131085010101b600330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0xfa1020807120618041d0804031811060c0109020212050f9f020300000f991f0005060195020100000f8d020503030202010101011913056c2101020612180c0902010118050f8b020300000eff2a00050601e50100050601dd0100051a01d7020d1a1d141818080d100704010c0f00053a01d50100050601b70100050601b30100050601b10100050601a50100050601970100051c01950202310627030101290208110103010e050200000e89020100000e811d00050601fb020100000df502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block27 (.nil))
      36 226 0x10fb0200051d01f3024b180909300601020a0504040c0510f11200052b01e70100050601cf0100050601b70100051f01a902101c0401181601011620060b01010e0510a7020300001093020100001087021c050318410304180a05060f010c2f0005450110810200050601f70100050601e90100055401e302310612181503180c0902010903030101070112050fe11800053101d5023c0c0f0a030201012d0201020a0d0e050200000fcf020b042b0404081014010101011c14160310050fcd020300000fb93200050601b30100050601a9020100000fa702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1433,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xfa1020d0318102a0e180f09050a020501010110050f9f020300000f991d0005060195020100000f8d020c180821020201010118040d0601030d0402010214050f8b200005018001ff0100050601e50100050601dd0100051c01d70204030c05050220283907060101011000063a01d50100050601b70100050601b30100050601b10100050601a5010005060197020100000e9502010d1d1e110401012d030a040a020e050200000e8b020302010118018815060301120403170116010212050e89020300000e813b00050601fb020100000df502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1433,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block29 (.nil))
      36 224 0x10fb0200052101f3021c0a0e16021701110202020b26051202100510f11600052901e70100050601cf0100050601b70100051d01a9021104170412101529260205040c0510a70203000010930201000010870201130b1c141105320903070101010102100502000010813600050601f70100050601e90100054e01e302110303011426160354020a050fe11000053301d502010e1b0401012a040307020807010e050200000fcf020301120618180d0404260b0101021102030112050fcd020300000fb93400050601b30100050601ab020100000fa702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block26 (.cons rankEight1155Head1297component_02Block28 (.nil)))
      19 644 0x11ef0200050601db0100050601d10100053e01cd020102020201021812050117016e140e061e0d120511cb1800051b01bf02080716021808010e015424180e041c03100511bd0203000011a31c000506018d0201000011890201000010ff02010f002001010701c201ed02000b9f29c309861dfbf3e6f9f711fdc5bde2e1089693f995cf05ff9794cbcb02dcdbfddcc501d19dcbb7c36dccb9e69d31e8c8e8d31df1f8bee509fba894f708efd889950883f3e6ad02fac8838702d6d1a28f01e391ced10192ebfcab4bdb9a9b22b58bf514d387930ae8bacd069db3e902f9ca957dee8771f58f65b8dd21e89f21d69914a4f9099cb7068c9d0389bd0192000601c2019b1eb3230b9f06001a01c201ec010200000107008111d902000ba729cb09861e919dba94bf128aaba2f2d9089bfcb2e2d70683b98bd0f302ded490f69d01d2b2bdadab6e9ab8c2b5328c82b5bb1e879b86bd0a82b3d7bf08f6809ded0889cfa1c502fcd5b4cf02d8c58b9701e4b39fc90193d4bbd34c918ac322cdcacd14e1dffb0af093e506a1eba102fbd6ed7ec7cf72c6976680f52280a721d69914b3b109a2ff068c9d038bd5019c000601bb01c31eb3230ba706001a01bb01d801020000000bab29cf09861e9bf2a3e1e31290de95bad5089ef0cfc99b0685ca8793c702dfd09ac38901d2fcf6a89f6ec1b7f0c1329ddf9bef1e91ecaaa90a85f9b8e308f994a899088cbcff9102fddc8db302d9beffdb01e5848885019488dba74cac82d722d9e9f914e98caf0af480b106a486fd02fcdd997ef4b372eedb66a581228cab21d69914bacd09a6a3068c9d038ce101d4e56fbb38d71eb3230bab0b990a910983038101e701a5694d372321150f0b070503011311cf010101be000f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2258 0xcf92b99098614d2e8ae8c8b09b1a3e6b48506f0f88faed90390b6cce6d701f0a0e1a4817deccbab9f399a8afcb122a9a097b70bb8b5b2bd0a988b9dc7099fd0939b03b2d989ed038ac5b1890284e8d2db0191e9ad994ef4a3b527c2a3e715c2cfbd0ba2f2e305d2ce6a000605f10190c2ed74e7eb26f7f921ca9517aeaf0f000701e001c58b02000601e001dd21bf210cf906001a01e001e9010100000a0b0431032b03010101062a090a0303100000000910051811072f012b041101050127000d05f1010cff2b9f098614dcb1a387dd09b5d0ca8f9306f490b6ad9f0391f098dab101f1908ee9b77ea6f5bda939b4ccd68722b994b3d10bbddc919b0a9ce7d4c109a3f4dfcd03b4a2c6eb038bfc9fef0285e1c48d76fde4e355000501b501b2c0cb03000901b501929eab03000601b50185eb759dfd2789ff21ca9517b9990e000701b501c6dd02000501b50140fb21bf210cff07001a01b501e101000502e101dd02000d832ba3098614e2e1f184e909b8c3e1f6c706f6a0d0aca30392ebf5fced01f1daad97db7ecde6f48539c6a391eb22c3e1f18d0bc1a0d0af0a9ffacebd09a6e2bd9903b5a8efbf038cf694b30286b28fd977a2b5d758000501ac01be829f03000901ac0193e8ff03000601ac01b2bf75c28927968321ca9517c0b50e000701ac01c7e902000601ac018f21bf210d8306001a01ac01dc0100060c9801852ba5098609b9fdadeaa106f7a8ddabe50393a9e4ce8b01f1ffbcaeed7ee19fcfb339cf8eafdd22c988cfeb0bc382eff90aa1c48bbb09a899abff03b5ec83e9038db38ed50286dab5bf77b4de914486bfe125c3e38956000901b00194cea903000501b00191c8e975d48f279c8521ca9517c4830f000701b001c8af02000501b001419921bf200d8507001a01b001d901000508a401bd02000d9d2bbd098609cbb0bcd6d9078489f9a5fd039990949cf301f5bcf2c4c50180cac897db3ab99596b52388d9c0d30bd89deaf10ab4b5e7a309b9abddc703bc91f7e103938ec9ed01f1ef92db7990c3c953000501db0188ed8103000901db019e8ea103000501db0193d4e177acd727e49d21ca9517efab0f000701db01cef702000601db019121bf200d9d06001a01db01bc010200001104300302051313010130031402021400051401040a031a450201161702010c090201011011000a0ce3010da12bc1098609cea3d4be8d07869a93a581039a8bf1bfaf01f68790f2e90180f1b9ceb73acaebd2992393a6fe8f0bdbe2aa850ab7c8e19f09bc99bb9303bd98a0b5039488beb101f2b8a5b779b594bd50000501ad0194aed503000901ad019fd8f503000601ad0181b577d0e327f0a121ca9517f6c70e000801ad018301000601ad01a521bf200da106001a01ad01b701000601ad01a32bc3098609cfdda0b1e70787a2a0a4c3039ac9e090cd01f6aca089fb018184f2a9e53ad3d6f08b2398cddced0bddc4c9cf0ab9929e9d09bdd0a9f903bddbb4df0394c5b8d301f2dceee579c7bcf74486bfe1269a8fbf12c7cbc909dcadd705a0be9f02d3afaf019497df77e2e927f6a321ca9517fa9577000701a401d0c902000601a401af21bf200da306001a01a401b501000601a401ad2bcd0986078ccae1a28d039cff89a6e301f7e5ebfdd50181e68df2cb3affef85c523b38fb6c30be6afe7c10ac181cf9331000601a401c0ab9ab104000601a401c092c29504000901a401ba9b8503000901a401bf9693019587b10187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e121bf1e0dad07001a01a401a901000601a401b92bd909860792fbaf9f99039ff2a18e9701f9c4c788c10182dae296df3bb4f2b8f123d2f7eef70bf0fda4fd0acababd8731000601a401c3be94ad04000701a401cfb48d03000901a401d098b103000a01a401a88701968dad01889ec95bb7b328b8b918a1ef13000701a401d6cb02000601a4019d21bf1e0db906001a01a4019b010006058a01bb2bdb0986079483bc9edb03a0b08fdfb501f9e9d69fd30182ee9af28d3bbdddd6e323d89ecdd50bf2dfc4c70acc83fa8531000601a701c481a8d704000601a701afe9c3f704000901a701d3eda303000901a701c2eb850196a3d70188b2eb5bb7b328bebb18a5bd14000701a701d79102000601a701a721bf1e0dbb06001a01a70199010100000e8f02000dc52be509860799abfd9ca503a2e5b8f5cb01fba3a293ad0183cfb6baf33be9f5ec9d23f2e0a7ab0bfbcae2b90ad3f3aafb3b000601a101c6d18ea904000601a101b0ec938904000901a101e695dd03000901a101c5b9fb019793a9018998955bb7b328dcc518b7c314000701a101d9ef02000501a10143d921bf1e0dc507001a01a1018e010200000e8702000dcd2bed098603a4dcf3bac301fcb7deeff501849d99a8ab3c8da2e3e52487fba2a30c82d3e0e10ada999ef3350006019e01c8dddfd1040006019e01b1d4d2b1040009019e01f4e9a5030009019e01c7c5f30197ecd10189e99d5bb7b328f4cd18c5fb140007019e01dc87020006019e018121bf1d0dcd060019019e010e8601020000000dd32bf3098603a696bfae9d01fda78cb5ab0184d7c3bab53ca7e4bdbb2497efbebd0c87fabfbf0adef5d5ed330006019801caa79ccf040007019801a381ef03000801980118ffe7fb040009019801c98eed0198afcf018aa6835bb7b32986d318d0e5140007019801ddd9020005019801449f21bf1d0dd307001a019801ff010006019801d92bf9098601fe96b9fae1018591edccbf3cc2a6979124a7e3dad70c8da19e9d0ae3d28ce7250006019801cbf0d9cd040006019801b2f1b1ad0400090198018ae6d1030009019801cad7e70198f2cd018ae2e95bb7b32998d918dbcf140007019801dfab02000b019801d901001a019801f90100050198010ddf2bff098601ff85e7c0970185cc97dec93cdce7f0e724b7d7f6f10c92c7fcfb0ae8aec3e107fce1bcaf03cdba96cb02d4a0bee501b3bfe0eb5ce5f9ed30cde4b31995e5a70da0eceb0697eec303cca0e10199b5cb018b9fcf5bb7b329aadf18e6b90d87f506dbd103e0fd01eab97ae737e921bf1c0ddf0b950a910983038101e701a5694d372321150f0b07050301130df30101019500370101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block32 (.nil))
      32 2732 0x511f2010c8d2aad09862095cd97eca113a6c7f4dac708e2fde3cc8906b7c2d1c8ed02f6a9f6c48301e0ccadc2b575d2d4e5eb35bcecaea5208af49be30ad8fc89a109c38bc0b308d2bdb4970396aec09102f0e9e6dd01f3e8d9d757000601bc01e1faf924f8cbd3148f8aa10ac4ecff05a3c1d513000601bc018d91718fe524b38d21ca9515ebbb0e000701bc01a7c702000601bc01c11eb3220c8d06001a01bc018d01010000108702000c912ab1098620a09e99e7b513acf8c2d7d308e5f0fbb3bd06b9d2ebc7f102f7a5d3e6bf01e196cbf0d975f9c69cc735cec2ea892095c1d99f0adcc0c8b509c69ebaaf08d5ab91e30397b4e8e502f1e3dba101f4b9a5a360000501bc0149faabed2584e6cf1495ddb50ac8aaeb05a5a0f914000601bc01b9e5718fe524bf9121ca9515f2d70e000701bc01a8d302000601bc01d51eb3220c9106001901bc01108602000501bc01fd02000c972ab7098620b097dce09313b6c1b7d3a508ea9ddf8ecb06bceb92c6b702f8df9fda9901e285f9b68f76b3f0aed135e984c3df20a5b5f5b90ae1e7a79309cafaf1a908d9cfde950398fea5e302f39aca8701f5b296d55a000601bc019ef59b25978f89149fda930acdc7cd05a7efef13000501bc0187fce3718fe524d19721ca9515fdc10f000701bc01aaa502000501bc013cf31eb3220c9707001a01bc01fc01000501bc01ef02000c9f2abf098620c5b9e0d6bb13c3a2d3cdbd08f0848eddb306c18bc6c4bf02fad6da9f9101e39ab692d77781d39c89368cb1bba720bad0f0b10ae8f0a5bb09d1a0e5a108dfab99ad039b8af78b02f58eb38f01f6d3aded5a000601bc01cfd78325afc58114ad80bb0ad4c3a505abaeb713000501bc0188d68b718fe524e99f21ca95168bf90f000701bc01acbd02000601bc019b1eb3220c9f06001a01bc01ee010005039201e902000ca32ac3098620d08ae2d1cf13c9d3a1cac908f2f7a6c4e706c39be0c3c302fbd2b7c1cd01e3e4d4c0fb77a8c4d2e5369e87f78b20c59eaded0aecb4e4cf09d4b3df9d08e298f6f9039c919fdf02f688a7d301f7a3f9b95a000501d6014ae887f725bbdffd14b3d3cf0ad8819105ad8ddb14000601d60182df718fe524f5a321ca951693950e000701d601adc902000601d601af1eb3220ca306001a01d601e801020000120202082a011202040b040403010143051600090aab010fdb02000cab2acb098620e5ace6c7f713d6b4bdc4e108f8ddd693cf06c7bc94c1cb02fdc9f286c501e4f9919dc377f6a7c09d36c1b4eed320dab9a8e50af3bde2f709dad9d39508e7f4b291039e9df18702f7fc90db01f8c590d15b000601b60198e9df25d495f514c0f9f70adefce905b0cca313000501b60189dc87718fe5258dab21ca9516a1cd0f000701b601afe102000601b601d721bf220cab06001a01b601da01000501b601d502000caf2acf098613dce58bc1ed08fbd0edfb8306c9ccaec0cf02fec5cfa98101e5c3afcbe7789d98f6f936d38baab720e586e6a10af782a28b09ddeccd9108eae28fdd039fa499db02f8f6859f01f995dc9d54000501b6014bb19ad325e0b0f114c7cd8b0ae2bad505b2abc714000501b6018a88db718fe52599af21ca9516a8e90f000701b601b0ed02000501b6013deb21bf210caf07001a01b601d401000501b601bf02000cbd2add098613f38f9cb7d70985e481a4f906d18589bd9d0381f6d5e1d301e7c799ede579a5a5f6bb3790f9fbd5218a95fdb30b83b1ff9109e8eef88308f4e297a703a2faa88102fca0dd8d01fbafe4e754000601b60186c5e9268b8fa314def0910aeed38f05b8b98513000601b601a581718fe525c3bd21ca9516c28b0e000701b601b4d702000601b601b121bf210cbd06001a01b601be010005049f01b902000cc12ae1098613f9bfeab4e30988d7998cad06d395a3bca10382f2b3848f01e891b89c8979cc97ad9737a2d0b7b92194e3baef0b86f6bea509ec81f1ff08f7cff4f303a480d0d502fd9ad1d101fc80b0b354000601b3019ef6dd2697aa9f14e5c3a50af290fb05ba98a913000501b3018bd1d5718fe525cfc121ca9516c9a70f000701b301b5e302000601b301c521bf210cc106001a01b301b80100050aa8010cc72ae70986148388dfb0b5098d83fce7bb06d6adcabae70384abfef7e901e980e5e1bf7a86c1bfa137bd92918f21a4d7d7890b8c9d9d8309f0dea8f908fbf4c1a503a5ca8dd302fed1c0b701fcf9a1e551000601b601c3c08b26a9d2d914efc0830af7addd05bce79f13000601b60194d371a4d525e1c721ca9516d4910e000801b601b501000601b601e321bf210cc706001a01b601af01000504d301ad02000cc92ae909861486a186aefb098ebdc8db9506d7b5d7baa90384e9edc98701e9a5f4f8d17a99fa9acf37c5fdaf8121a9feb5e70b8dffbccd09f2a7e5f708fdabb08b03a68da1fd02ff8ebad901fda1c7cb54000601b601cfd8c526afe09714f2e9cd0af98cd305bdd6f113000601b601aafd71b6db25e7c921ca9516d7df0e000701b601b7fb02000501b6013eed21bf210cc907001a01b601ac01000504d301a702000ccd2aed0986148cd1d4ac870991b0e0c2c906d9c5f1b9ad0385e5caebc301e9f093a6f57ac0ebd1ab37d7d3eae521b4cbf3a30b91c3fbe109f5badff30980998dd703a793cad1038088af9d01fdf2939754000501e7014ce889b926bbfb9314f9bce10afccabf05bfb69514000501e7018cd7d171dae725f3cd21ca9516defb0f000701e701b98702000601e7018121bf210ccd06001a01e701a60102000076011f25050f030301012b0501031303100000000901020203060f1230030201181813030201122c000705e001010700810000000cd32af3098614969ac9a7d90995ddc49dd706dcde98b7f303879f96df9d01eadfc0ecab7afb95e3b537f295c4bb21c4c08fbd0b96eadabf09fa9796ed0984bdda8903a8dd87cf0381bf9e8301feeb84c958000601b6018cd2e726cea3cd1583b9bf0b81e7a105c2858b13000601b6019acf7290f92685d321ca9516e9e50e000701b601bad902000601b6019f21bf210cd306001a01b6019d010100000f9b02000cd52af509861499b2f0a69f0997979091b106dde6a5b7b50387dd85b0bb01eb84d083bd7b8ecebee337fb80e2ad21c9e6ee9b0b98ccfa8909fbe0d3eb0985f4c8ef03a9a09bf90381fc98a501ff93aaaf5a000601b60198eba126d4b18b1586e3890b83c69705c2f4dd13000601b601b0f972a2ff268bd521ca9516edb30e000701b601bb9f02000601b601a921bf210cd506001a01b6019a01000501b6019302000cdb2afb098614a2fbe5a1f1099bc3f3ecbf06e0feccb5fb038996d1a49501ebf3fdc8f37bc8f8d0ed3895c2bc8321d9db8ab50b9df3d8e70a80bd8ae5098a9995a103aae9d8f70383b3878b02808c9be154000601b601bdb4cf26e6d9c51590dfe70b88e2f905c5c3d313000501b6018df3f772d991269ddb21ca9516f89d0f000701b601bcf102000601b601c721bf210cdb06001a01b60192010200000f8502000ce52b85098614b2f5a89acf09a2e3efaf8106e6a78db3c5038bcbfabaab01edadc9bccd7caa9499d338c1dad1bd21f49ce48b0ba6def6d90a88acbbdb0991abbf9f03adb9bec90385e3eab50281d5d8df0191e9ad994dfaaef127859cfb15a1afd90b91bdc705c9f1ed02d3afaf018ee3c973b3af26bbe521ca95178aa30d87f506dbd103bfcf01eab97ae73ff921bf210ce50b950a910983038101e701a5694d372321150f0b07050301130f84010201b9003d0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block33 (.nil))
      32 2931 0xa03070508101503163215020f0b0e0f00070eed01128702000b9929b909861de19fdef8dd11edc69faeeb088ef1b195a505f9ecdfe4f902daa5e5dcb701cfe3bd84a16ceafbb2ff31bca0e8d11dd7ada59709f2b9e1dd08e7e5efa707ffcf99fb02f7f7a58d02d59ab3a901e1c7c9bb01929dcced4b97ede92296bdc714c0d8910adeeb8f069a8a9f02f6faa77cfe8d71b8a96582cb21d69921ca95149a8f0997c1068c9d0387eb0193000501c20137fd1eb3230b9907001901c201128602000803800111f702000b9f29bf09861df199a1f1bb11f78f94aabd08939e94f0b305fd8586e3bf02dbdfb1d09101d0d2eac9d76da5a5c58931d6e2c2a71de7a1c1b109f7e0c0bb08ecc2a6a10883f3e6ad02f9c0e28b02d6d1a28f01e2c0baed0192ebfcab4bc093cf22a8e68114cbd6e70ae4cbf9069db3e902f8c3a17dc18b71f58f65b8dd21e89f21ca9514a4f9099cb7068c9d0389bd0193000601be019b1eb3230b9f06001a01be01f60102000011e302000ba729c709861e86bba5e7e31283f0b0a4d5089984c4bf9b0681a5bae1c702ddd6ec958901d1e7a7a69f6df388b2c131fa8fb9ef1dfcbcbca909fee9bee308f2e89a990889cfa1c502fbcdb3b302d8c58b9701e3e1d2850193d4bbd34bf5f0d722c19bf914daaaaf0aeca2b106a1eba102facf997e9ab372c6976680f52280a721ca9514b3b109a2ff068c9d038bd50198000601bf01c31eb3230ba706001a01bf01e20102030008109601ab29cb09861e918ca7e2f7128aa0fea1e1089bf7dca6cf0683b5d4e0cb02ded2c9b7c501d2b1c5d4c36e99f9e99d328be5f5d31e8789f9e50a82adfdf708f5fb9495088cbcff9102fcd3dc8702d9beffdb01e4b29dd1019488dba74c90df9b22cdb6f514e1d4930af08dcd06a486fd02fbd5957ec78772eedb66a581228cab21ca9514bacd09a6a3068c9d038ce1018e000601be01d71eb3230bab06001a01be01d901000502f501d502000bad29cd09861e96b4e8e0c1128db9a5a0a7089db1a89aa90684bde1e08d02df90b888e301d2d6d4ebd56eadb2c4cb3294d193c51e8cb0d8c30a84909dc108f7c4d193088df3edf702fd96f0b102d9fbf9fd01e4dac3b70194a2eb914c9e96bd22d3c4b314e5a9850af2839b06a594eb02fc98937eddb17382fd66b7872292ad21ca9514be9b09a7f5068c9d038da70192000601b701e11eb3230bad06001a01b701d401000602f201b329d309861ea6aeabd99f1297829a9bf908a1de8bf5b70687d688ded302e0ca83fcbd01d3c682b18b6ee7dcd6d532af92ed9b1e9ca4f4dd0a89b6fc9f08fca1888d089298baa902fee0adaf02dbb2e8e301e5d3b4e968b1c6c745bdaec722e5eced12f9bb9f09f6bdc104fca1eb02d3afaf7fa0af66ed9922a4b321ca9514c98509aceb068c9d038ef9018a000501bb0138ff1eb3220bb307001a01bb01c501000504ab01ab02000bbf29df09861ec6a1b1cadb12aa9484939d08aab7d3abd3068e86d6dbdf02e3bd9be3f101d5a4ddbbf76fdcb0fae932e496a0c71ebc8dad910a9484b9db0985d9f681089ae1d38d0381f3a7ab02dea0c6af01e7c597cd699fb9a34686c1a3238abde1138db4db0a80f7850581bfd772000501b80180a6ab67d9bd22c8bf21ca9514ded909b6d7068c9d03929d18000601b801bb1eb3220bbf06001a01b801aa01000605fc01c929e909861ee0ebf6becd12ba8dc78bfb08b1d7ceee950693af97d9a902e5f2c4fa8701d6dea9afd170bdccc3cf3390aeb6811ed6cf86e70a9cefd7cd098dc9a6f708a1f3fd8b0384c38cfd02e0d1a9d901e98ed4cb69fb83c546c3bbc523a98197139e84cd0a89d1d30585edf16e000601b80195fd68b3db22e6c921ca9514f0df09bef1068c9d0394fb17000601b801ed1eb3220bc906001a01b8019301000605fd01cb29eb09861ee694b7bc9712bda5ee8ac108b3919ae1ef0694b7a4d8eb02e6b0b3cba501d783b8c6e370d1859efd339999d3f31edbf5e5c50a9ed1f797098f92e3f508a3aaebf1038586a1a702e18ea3fb01e9b6fab16a8dabff46cfd3ff23af8ed513a1ae970a8bb0c90586ddc36e000601bc01aca768c5e122eccb21ca9514f4ad09c0c3068c9d0395c117000501bc0139f71eb3220bcb07001a01bc018f01010000118702000bcf29ef09861ef0e5b9b7ab12c3d6bc87cd08b684b2c9a30696c7bed7ef02e7ac90ede101d7cdd6f58770f7f6d5d933aaf08fd71ee6c3a3810aa296b6ab0992a5ddf108a698c9bd03868cc9fb02e28898bf01ea87c5fd60000601d001e884f323bba9d113a881ab0a8eeeb50588bce713000601d001d8fb68e9ed22f8cf21ca9514fbc909c3e7068c9d0396cd17000601d0018b1eb3220bcf06001a01d001860102000003020e2011090a091c0118190c1200070aa101118302000bd129f109861ef68dfab4f512c6eee3869308b7bdfebcfd0697cfcbd7b102e7e9ffbeff01d7f2e68c99718bafb18733b3dbadc91eebea81df0aa3f8d5f50993ef9aef08a7cfb8a30386cfdea502e2c592e101eaafebe35b000501b90146f49dad23c1b78f13abaaf50a90cdab0589acb914000501b90181efa568fbf322fed121ca9514ff9709c5b9068c9d03979318000601b901951eb3220bd106001901b901118202000508e0010bd529f509861f80defcb08912cd9fb1839f08bab196a4b10699dfe5d6b502e8e5dce1bb01d8bd84babd71b2a0e7e333c5b1e9ad1ef6b7bf9b0aa7bd958909978294eb08aabd95ef0387d686f902e3bf87a501eb80b7af57000601b9018ccea123cdd28b13b1fe890a948b97058b8bdd13000601b9019bf9699fff238ad521ca951586b309c8dd068c9d03989f17000601b901a91eb3220bd506001a01b901f901000601b901db29fb09861f90d8bfa8e712d6e8a5fef108beddf9ffbf069cf88cd4fb02ea9fa8d59501d9acb1fff371eccaf9ed33dff3c3831f86abdbb50aace3f3e7099bdecbe508aee1e2a103899fc3f702e4f5f68b01ebf9a8e156000601b901b197cf23dffac513bbfae70a99a7f9058ddad313000505ee0182def769d691239cdb21ca9515919d09cdd3068c9d0399f118000501b9013ac71eb3220bdb07001a01b901ed01010000000be72a8709861fb0cbc59aa312e9fa8ff69508c7b7c1b5db06a3a8dad28702ed92c0bcc901db8b8d8adf72e19f9e813494f6f6af1fa69493e90ab7b1b1a309a597b9d908b7aafb85038cb2bdf302e7e3d3d701edeb8bc55d000501bd0147faaaab2484cbb913cff4a30aa3e1bd0592f8bf02e6ec850183e4f3718fe523c0e721ca9515a6f128000701bd019d9501d4e56fbb3b831eb3220be70e001a01bd01d50101000001070081000bf32a9309861fd0becb8bdf12fd8bf9edb908d09188ebf706a9d9a8cf9302f085d8a3fd01dce9e895cb73d5f3c29534c9faa9db1fc5fccc9d0ac1feeedf09aed0a7cd08bff493e9038fc5b7ef02ead1b1a301efdceea961000601bc01c3bd8724a99cad13e3eddf0aae9b81059896ab02e9d8e90184eaef718fe523e4f321ca9515bcc527000701bc01a0b902000601bc01bf1eb3220bf306001a01bc01bd0101000010af02000bfb2a9b09861fe5e0cf82871389ed95e7d108d5f7b8badf06adf9dccd9b02f1fd92e8f501ddfea4f29374a3d6afcd34eda7a1a31fdb97c7950ac987ed8709b4f69bc508c5cfcf810391d2899702ecc59aab01f0fe85c160000501bc0148f49eef24c1d2a513f194870ab596d9059bd4f302ebcc810185c497718fe523fcfb21ca9515cafd28000701bc01a2d102000501bc013be71eb3220bfb07001a01bc01ae01020000109902000c872aa709862085d3d4f3c3139cfeffdef508ded0fff0fb06b4aaaacaa702f4f0aad0a901dfdcfffcff7598aad3e135a2aad4cf1ffaffffc90ad3d5aac309beaf89b908ce98e7e50394e5839302efb2f7f701f2efe8a50191e9ad9949bdb1cb24e6a39914858dc30abfd09d05a0f2df02d3afaf0186ca93718fe524a18721ca9515e0d10d87f506dbd103a5f501eab97ae73ca31eb3220c870b950a910983038101e701a5694d372321150f0b07050301131098010201bf003d0101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xf9f021c0f030107020c04301402010130090404030201010116050200000f9d200005060195020100000f850700050601eb0100051a01e30209023712070e161c0e0902010c0f00052a01df0100050601db0100050601bd0100051e01b9020911190a0e140201011825070201010110050200000eb71900050601ab01000506019d01000506019b010005060191010005060187020100000e810700050601fb020100000df502010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block35 (.nil))
      37 137 0x10fd0200050601ef0100050601d70100050601bf0100050601b101000506019b01000506018f0201000010890700050601ff0100050601f10100050601eb0100052301dd02270d1107301105010102020708010102010112050fdb020300000fd71e00050601c10100050601bb0100050601b10100050601af020100000fa902010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1429,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xf9f02070b372d020e020911050b0e01010e050200000f9d180005060195020100000f0600066e01eb0100052001e30202020202031f0b1d6016020118170109030d121500052a01df0100050601db0100050601bf0100051e01b90201290c01121a0201110818090404070110050200000eb71900050601ab01000506019d01000506019b010005060191010005060187020100000e810700050601fb020100000df502010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1429,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block37 (.nil))
      37 179 0x10fd0200050601f10100050601d70100051d01c10227070f0b141104040219250c0c0510bf1200052901b101000506019b020100001091023410010201181815031807090815020118011205108f0203000010892400050601ff0100050601f10100050601eb0100052501dd02150419080f010711100105011918050e0101030114050fdb020300000fd72000050601c10100050601bb0100050601b10100050601af020100000fa902010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block34 (.cons rankEight1155Head1297component_02Block36 (.nil)))
      22 114 0x12890215080502180612160c0207020d0e1819100512870203000011f91d00050601e50100050601db0100050601d70100050601c90100050601ad0100050601970100050601910100050601890201000011850210020334190213020318060b060116031005118302031e002b0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block40 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1297component_02Block23 hcut01) (.cons rankEight1155Head1297component_02Block22 (.cons rankEight1155Head1297component_02Block21 (.cons rankEight1155Head1297component_02Block31 (.cons rankEight1155Head1297component_02Block30 (.nil))))))
      21 233 0x11ef0200050601db0100050601d302010300056e011f1107107d010208020e1a080e010e0f000570010576010d032e090b04620d0a011812080e08011000097601a301000506018d010005060189010005490181020103002401a90111cd020502012d1a59120b0311070e08020217100511cb1700052101c30201000011bf021907160f08020e0a12040201180f1909100511bd0203000011b1021005040403181601010d2201180e0703090706010101160502000011954000050601ff0100050601fb0201000010f302120304031817010f1a06260912070101100510f102031e00270101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2134 0xcff2b9d098614d8d68dfb8b09b3f8cc958506f2f284d3d90391a899b1d701f0e4f5d1817e90a59e9f39aaa899b122b2fec2b70bbbd4ebbd0a9afd98c709a3f4dfcd03b3d4b2ed038bfc9fef0285b2d1db76e8bcb556000501b601abe78d03000901b601929eab03000501b60190ebed759dfd2789ff21c49317b9990f000701b601c6dd02000501b60140fb21b9210cff07001a01b601e501010300060fac01000d832ba1098614df85c9d2df09b6eba1bcf106f581edf0f50392a3e0befb01f1af86d8fd7eb78fd9a339bbfbbfed22bdca8cdb0bbf98d9c90a9e8fcaab09a6e2bd9903b4dac3b9038cf694b30286838eef778d86e156000501b201b7a6d903000901b20193e8ff03000601b20198b975c28927968321c49317c0b50e000701b201c7e902000601b2018f21b9210d8306001a01b201df01000601b201852ba3098614e29da7bec909b8a4cc90e706f689e2bfc30392e1c485cd01f1d48f9cfb7ecac4f6e539c4e5938b22c2eff1ed0bc0fad0cf0a9fd8e39d09a899abff03b59dcbdf038db38ed50286abadb9779fabf743faa7a725bd86bf5c000901ad0194cea903000501ad0191aedf75d48f279c8521c49317c4830f000701ad01c8af02000501ad01419921b9210d8507001a01ad01dd01010000000d9d2bbb098609c9d4cbffef0782e8d9eeeb0398c6eed5a501f590f5cce30180b3c3d8fd3aaed8f9f32382b5afc50bd691e5970ab2c78df509b9abddc703bbc2afa703938ec9ed028a8e9cb178fae9ff56000501b00182848703000901b0019e8ea103000601b001baa777acd727e49d21c49317efab0e000701b001cef702000601b0019121b9200d9d06001a01b001bf01000505df01bb02000da12bbf098609ccc7a1a7db0784f8c38c870399c2b5e2c901f5db86d4df0180daae94813ac0aca0af238d80f9e90bd9d5d3a30ab5d9bfd909bc99bb9303bcc8bff3039488beb101f2b8a5b7799fb4ab53000501b0018dc3d303000901b0019fd8f503000601b001e6f377d0e327f0a121c49317f6c70e000801b0018301000601b001a521b9200da106001a01b001ba01000501b001b902000da32bc1098609ce80cbfbd1078680b7dad5039a8099a99b01f6808f98dd0180ede3b1c33ac995f3cd2392a6defb0bdbb7caa90ab7a2d8cb09bdd0a9f903bd8bc8990394c5b8d301f2dceee579b1d9c143faa7a72693a3b912c4a1ff09dacee105a0be9f02d2f2c90193fd9977e2e927f6a321c49317fa957b000701ad01d0c902000601ad01af21b9200da306001a01ad01b8010200000ead02000dad2bcb098609d59fa19f9f078ba7fee3db039cb58b8ab501f7b9b9ecd30181ceedc58d3af5a693e323ace3d8d50be4a19dc70abf90d58541000601d201bfdaf1d704000601d201bff08c9304000901d201b5eaa303000901d201bec6850194ecd70187a4fd5bb7b32894ad188c9b14000701d201d3a702000501d20142e121b91f0dad07001a01d201ac010200000515030f0801185a19023201050e01020102120000000a02021707126c342012040101010e2a000b049d01b92bd709860791d7babbaf039fa7e0b2a101f997ed84c70182c3acf6993baaa0879723ccc6b7c10beeece7eb0ac8c7eab131000601a701c2eda3bb04000701a701cfb48d03000901a701cbe3d703000901a701c1d7b10195f2bb01889ec95bb7b328b8b918a1ef14000701a701d6cb02000601a7019d21b91e0db906001a01a7019f0100050497019d02000dbb2bd909860792dfaf89fd039fe5c3f8f301f9bcf5c8c50182d6e293db3bb389dab523d1ec9cd30bf0cedef10aca9183a335000601a401c3b0abe104000601a401afe9c3f704000901a401cfb7f503000901a401c29aa3019688e10188b2eb5bb7b328bebb18a5bd14000701a401d79102000601a401a721b91e0dbb06001a01a4019c01000506cf010dc52be30986079886f6938303a29ab5da8d01faf6a09cbb0183b7eca7a53bdf99facb23eca996ad0bf9b8b28f0ad1feffdd32000601cc01c5ffd59f04000601cc01b0ec938904000901cc01e1dd8b03000901cc01c4e8dd0196f89f018998955bb7b328dcc518b7c314000701cc01d9ef02000501cc0143d921b91e0dc507001a01cc0191010100002308140306180c0c1818180b08060e0000000101010101020212063513060a50185a0601122a000a0584010dcd2beb098603a491c3f4d501fc8ac2acb3018485c19dad3c82c0c7c32481c0aaf50c80c08ea70ad8a3e3a52c000601a101c88bf6b704000601a101b1d4d2b104000901a101f0ae8303000901a101c6f4a50197d1b70189e99d5bb7b328f4cd18c5fb14000701a101dc8702000601a1018121b91d0dcd06001a01a10189010100000e8302000dd32bf1098603a5caeec8cb01fcf9dbf8ad0184bfe0f5f33c9cfdc19d2491b1daab0c85e5f3b90adcffadfb350006019f01c9d58fa9040007019f01a381ef030008019f0118fbaadd040009019f01c8bcfb019894a9018aa6835bb7b32986d318d0e5140007019f01ddd9020005019f01449f21b91d0dd3070019019f010e82020009019f01fd02000dd92bf7098601fde8f5c4a70184fa80ceb93cb7babaf724a1a389e10c8b8bd8cb0ae1daf8d1290006019f01cb9ea89b040006019f01b2f1b1ad040009019f0186a7b7030009019f01ca85d10198d79b018ae2e95bb7b32998d918dbcf140007019f01dfab02000b019f01d901001a019f01fc01020000010700810df702000ddf2bfd098601fed88f90a10185b4a0a6ff3cd1f7b4d124b194b9970c90b1bddd0ae6b6c3a707fbaacdc903cce7c18d02d3e3c4c301b3bfe0eb5cd5a9fb30c589e51991a4910d9ebced0696e0d503cbcea701999a8d018b9fcf5bb7b329aadf18e6b90d87f506dab703c5bf01ea8f7ad137df21b91c0ddf0b930a910983038101e701a5694d372321150f0b07050301130df6010201a200330101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block41 (.nil))
      36 2842 0xc8d2aab0986208febc49ee713a38da8f8f108e1b4cce5bf06b6af8dd2fb02f5e6eef79501e0a48fadf375bdcb8bed35b3a29183208594bdb50ad786e9e709c1b18de508d2bdb4970395e5d9f702f0e9e6dd01f3bd82e158000601bc01e1faf924f1fcc5148f8aa10ac4ecff05a2c8d313000501bc0186f4f770fbc324b38d21c49315ebbb0f000701bc01a7c702000601bc01c11eb3220c8d06001a01bc019101010000108b02000c912aaf0986209abad2b0f313a9bce4d0c508e4a7a28dab06b8bef6f09702f6e2b684b901e0eea0b5ef75e4b5c6f135c4f5b7bf208fe087d90adacad7f309c4c3bfc908d5ab91e30396ebeac302f1e3dba101f48dbff560000501bc0149faabed24fe95a91495ddb50ac8aaeb05a4a7cf14000601bc01a1c370fbc324bf9121c49315f2d70e000701bc01a8d302000601bc01d51eb3220c9106001a01bc018a01020000108102000c972ab5098620aab1a7cc8513b383fe948308e8d3a2898d06bbd6d4dc8102f89be0d8af01e1ddba81e9769ed59fb735dfb2b199209fd1b78f0adff0bd8509c99f8a9f08d9cfde950398b583b502f39aca8701f5869bd360000601bc019ef59b2590babf149fda930acdc7cd05a6f68913000501bc0187e4b570fbc324d19721c49315fdc10f000701bc01aaa502000501bc013cf31eb3220c9707001901bc01108002000502fc01f302000c9f2abd098620bfcfc3f09d13bfe2f5c3ab08eeb8ccd8e506bff6a796b902fa92eef2f701e2f1dc91e176ecaa95bf3682d8fe9120b4e8cbd70ae6f8999d09cfc3ede708dfab99ad039ac1a4cd02f58eb38f01f6a795fb5a000601c001cfd78325a8ec8714ad80bb0ad4c3a505aab48113000601c001bdcd70fbc324e99f21c493168bf90e000701c001acbd02000601c0019b1eb3220c9f06001a01c001f201000904b201ed02000ca32ac1098620ca9ed282a913c692b19aff08f1aba280d106c28690b3d502fb8eb6809b01e3bbed99dd779394d0c33694aca4cd20bfb495fb0aeabc87a909d2d69fcb08e298f6f9039bc7b59902f688a7d301f6f7d38f5a000501bc014ae887f725b584eb14b3d3cf0ad8819105ac92fd14000501bc0188ea9970fbc324f5a321c4931693950f000701bc01adc902000601bc01af21b9220ca306001a01bc01ec01000501bc01df02000cab2ac9098620dfbceea6c113d2f1a8caa708f790ccd0a906c6a5e2ee8d02fd85c49ae301e4d08fa9d577e0e9c6cb36b7d2f1c520d4cbaac30af1c3e3c109d8fb839308e7f4b291039dd3d6b102f7fc90db01f898cdb75a000601b60198e9df25cdb6b314c0f9f70adefce905afd0f513000601b601c3b170fbc3258dab21c49316a1cd0e000701b601afe102000601b601d721b9220cab06001a01b601de01000502f001d902000caf2acd098613d9a0e4a1fb08fa83a1f89506c8b5cc8ba902fe818ba88701e59aa0b1d17887d481cf36c9a6988120df96f4e70af587d1cd09dc8db4f708eae28fdd039ed9e6fd02f8f6859f01f8e98acb54000501ba014bb19ad325d9cf9714c7cd8b0ae2bad505b1aff114000501ba0189effd70fbc32599af21c49316a8e90f000701ba01b0ed02000501ba013deb21b9210caf07001a01ba01d8010203000708c201c302000cbd2adb098613efc6f594e1098494ccc3cf06cfecfcb1cb0381b1c496c501e79ddc8dc3798fc8d09d378789ded321849fb8e50b81b592f709e78de39508f4e297a703a2afa18702fca0dd8d01fb82e0d154000601b60186c5e92684a5f514def0910aeed38f05b7bca313000601b6018c8770fbc325c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601c2010005049f01bd02000cc12adf098613f5f6b0ecb5098787a1ebbb06d1fce5cee70382ad8ba3e901e7e7ed95bf79b6b38ba13798dd858f218eeb83890b84f9818309eaa094f908f7cff4f303a3b5b1d302fd9ad1d101fbd39de554000601b3019ef6dd2690bed914e5c3a50af290fb05b99b9f13000601b301b8d370fbc325cfc121c49316c9a70e000701b301b5e302000601b301c521b9210cc106001a01b301bc010006049f01c72ae5098613ffbdcaaff3098bb3a1e79d06d594c3bad10383e6b5f7df01e8d786e1b979f0d2e3e737b399fee9219edcb2bf0b8a9ee69509eefbdfcf08fbf4c1a503a4fecac502fed1c0b701fccbf9c350000601b601c3c08b26a2e3ef14efc0830af7addd05bbe9d913000501b6018bfbc571a4d525e1c721c49316d4910f000801b601b501000601b601e321b9210cc706001a01b601b3010100000fb102000cc92ae709861482d5a89bdd098cecccbb9306d69cb8899f0384a499beb101e8fc8fa5b77a848881a937bc83d28721a48297d10b8c80dd9b09f0c4f8c108fdabb08b03a5c1d2eb02ff8ebad901fcf4988d5a000601b601cfd8c526a8f0a114f2e9cd0af98cd305bcd99713000601b60191eb71b6db25e7c921c49316d7df0e000701b601b7fb02000501b6013eed21b9210cc907001a01b601b0010200000fab02000ccd2aeb0986148984e3f3b1098fdfa1e2ff06d8aca1a6bb03859fe0cbd501e9c6a0adb37aaaf2bcad37cdd6f8c321aecde1f50b8fc4cba709f3d7aaa50980998dd703a6c7e3b7038088af9d01fdc4d5a15a000501b3014ce889b926b5898514f9bce10afccabf05beb89314000501b3018cbeb771dae725f3cd21c49316defb0f000701b301b98702000601b3018121b9210ccd06001a01b301aa01000602ed01d32af109861492cbfdb6ef09948ba1dee106dbc3ff92a50386d98b9fcb01eab5b9f9ad7ae59294f337e893f29d21bebf91ab0b94eab0b909f8b2f4fb0984bdda8903a890fca90381bf9e8301febdb0ff50000601ba018cd2e726c7ae9b1583b9bf0b81e7a105c186cd13000601ba0181a97290f92685d321c49316e9e50e000701ba01bad902000601ba019f21b9210cd306001a01ba01a101010000010700810f9f02000cd52af309861495e3dba2d90995c4ccb2d706dccbf3e0f3038796eee69d01eadac2bdab7af8c7b2b537f0fdc5bb21c3e4f6bd0b96cca7bf09f9fc8ded0985f4c8ef03a8d484cf0381fc98a501fee5cfc95e000601b30198eba126cdbacd1586e3890b83c69705c1f68b13000601b30197cf72a2ff268bd521c49316edb30e000701b301bb9f02000601b301a921b9210cd506001a01b3019e01000504b6010cdb2af90986149faaf4e6970999f0ccaeb906dfe3d1ccdd0388d099ba9301ebc9dc89a57bb2e78afb388bbabf9521d3d6a5f30b9bf28cd109fed7d8c3098a9995a103aa9d9dc10383b3878b01ffdeaba751000601b301bdb4cf26dfdfe31590dfe70b88e2f905c4c4c513000501b3018ddac172d991269ddb21c49316f89d0f000701b301bcf102000601b301c721b9210cdb06001a01b3019501010000000ce52b83098614afa1ca81a909a18fa1d28706e58b98d5e3038b858b9bad01ed8386dd9b7c93f19ec538b7cadfab21ee939fcd0ba4dbdfef0a86c5d4fd0991abbf9f03acecc6ff0385e3eab50281a7c49957000501d0014dfaaef126fe9ddd15a1afd90b91bdc705c8f1fb14000501d0018ec9ff73b3af26bbe521c493178aa30f000701d001bfcf02000501d0013ff921b9210ce507001901d0010f870101000017010810152a0301030101300f04030101011219000701bb010eed02000cf92b97098614cf8ef4b7cd09afcccc99a306efdaa6e7ef038feeeedde101eff5dc85877dd685c5d9398feb9fd722a38d93810bb6af86ab0a96a1cdf1099fd0939b03b28b99fb038ac5b1890284b9f5fd0191cf9daf4ef4a3b527bb99d115c2cfbd0ba2f2e305d1cce702d2f2c90190a8fb74e7eb26f7f921c49317aeaf0d87f506dab703c58b01ea8f7ad140dd21b9210cf90b930a910983038101e701a5694d372321150f0b07050301130eec010201b400410101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block42 (.nil))
      24 2202 0x124030801180f0403012d06020d04020101121300070ac60111cb02000bb329d109861ea0f7c687d91293e1aa84cf08a0a0cda5810686cb8e81c502e08aef8cab01d3a08fbacd6ed3efdbd332a68fefbd1e96eff68b0a87cffcd908fad3addb089298baa902fe9be4c902dbb2e8e301e5aaa2df689eecf145bdaec722dfcefb12f9bb9f09f6bdc104fbafed02d2f2c97f89c966ed9922a4b321c49314c98509aceb068c9d038ef9018f000501bb0138ff1eb3220bb307001a01bb01ca01000501bb01af02000bbf29dd09861ec0e4f0bdfd12a6efdd8bcb08a8f8cd9cc5068cfac9d99902e2fdc4b49701d4fec2d2c16fc8af8cdf32db89e2f11eb6d2d4f70a929bc6fd09848ac387089ae1d38d0381ae96ad02dea0c6af01e79bda9b698ccbf54686c1a3238499a7138db4db0a80f7850580cce172000601bb018fad67d9bd22c8bf21c49314ded909b6d7068c9d03929d17000601bb01bb1eb3220bbf06001a01bb01ae01000501bb019902000bc929e709861edbaad3eb9b12b6e6b2a6dd08b097a2c0930692a290e29f02e5b2b695b101d6b7eda6b770a9b9a0a933879a83871ed18fced10a9b859a9b098bf8bfc108a1f3fd8b0383fdbfeb02e0d1a9d901e8e4f38d69e885e346c3bbc523a2d7a1139e84cd0a89d1d30584fa9772000501bc0180feeb68b3db22e6c921c49314f0df09bef1068c9d0394fb18000601bc01ed1eb3220bc906001a01bc019801020000119502000bcb29e909861ee0d29af4a112b9fe9092c708b1d0cd94890693aa85b0ed02e5f099dc8301d6dcf5eab570bceebdeb339083d6a51ed6b5b3e30a9ce791a1098dc1d8b308a3aaebf10384c0c89102e18ea3fb01e98d91d760000601b901cfd3ff23a8e3d313a1ae970a8bb0c90585e9d513000601b901959168c5e122eccb21c49314f4ad09c0c3068c9d0395c117000501b90139f71eb3220bcb07001a01b901940100050ced010bcf29ed09861eeba1a986ad12c0adcbea9b08b4c3a2bbf50695b9eece8902e6ebe0e9a701d7a786f2b170e3d8f8ef33a1d6fce11ee180fe870aa0aaffad0990d48a9708a698c9bd0385c6d8dd02e28898bf01e9ddceeb57000601b901e884f323b4fcb713a881ab0a8eeeb50587c8d113000601b901c1dd68e9ed22f8cf21c49314fbc909c3e7068c9d0396cd17000601b9018b1eb3220bcf06001a01b9018b01010000000bd129ef09861ef0c8f08fb312c3c5a9d68508b5fccd8feb0696c1e39cd702e7a9c4aff901d7cc8fb6af70f78e96b133aac0cfff1ee6a6e3990aa28cf6b309929da38908a7cfb8a3038689e18302e2c592e101ea85edb55d000501bc0146f49dad23bb88e913abaaf50a90cdab0588b88f14000501bc0181d88368fbf322fed121c49314ff9709c5b9068c9d03979318000601bc01951eb3220bd106001901bc0111870101000010ff02000bd529f309861efb97fea1bf12c9f4e5add908b8efa2b7d70698d1ccb9f302e8a58bbd9d01d896a0beab719df8d1b533bc93f6bb1ef0f2adbd0aa5d0e4bf0995afd4ed08aabd95ef03878ff1cf02e3bf87a501ead6aac961000601e7018ccea123c7a1cd13b1fe890a948b97058a978b13000601e70184cf699fff238ad521c4931586b309c8dd068c9d03989f17000601e701a91eb3220bd506001a01e701fe01020000130216030218290402012e020d0403010103120000001903210f300313040a060302010129000c03c801db29f909861f8b8ed3bcd112d3bbfef19708bd9ba2b3b9069be9aaa5dd02e9deb6919301d985ba8aa571d898a9fb33d6d0f0951f80e3dcf30aaaf6c9d1099a8b9fc308aee1e2a10388d98ac102e4f5f68b01ebcf86a756000601e301b197cf23d9c6e313bbfae70a99a7f9058ce5c513000506d80182c7c169d691239cdb21c49315919d09cdd3068c9d0399f118000501e3013ac71eb3220bdb07001a01e301f101010000060202010f1b0601080e02731d1f0f031000000001011b120608100a0c3216030c26000b01e501e72a8509861faafbfdf2f512e6cab1f89308c5f3a2aafd06a298e5fdb102ecd18bb8ff01dae3eda29972ccd7db87348bcae3c91fa0c6bbdf0ab5c293f509a3c2b4ef08b7aafb85038bebbca502e7e3d3d701edc0bde356000501e50147faaaab23fe918f13cff4a30aa3e1bd059282b902e6ec850183cda570fbc323c0e721c49315a6f128000701e5019d9501d4e56fbb3b831eb3220be70e001a01e501d9010100000d020101032c030110037d240c0d0b14000501e5012d0735030c09021918020c0103070e0f000a04d0010bf32a9109861fcae9a8a99912f9d8e4ff8f08cecba2a2c106a8c8a1d58502efc3e0e0eb01dcc2a0ba8d73c1978c9334c0c4d6fd1fc0a99acb0ac08dde9909acf9ca9b08bff493e9038efdee8902ead1b1a301efb1f59f57000601d401c3bd8724a2dbbb13e3eddf0aae9b8105979fad02e9d8e90184d38970fbc323e4f321c49315bcc527000701d401a0b902000601d401bf1eb3220bf306001a01d401c1010100000201010b4703030403010a091e1503011016000702fd0110b302000bfb2a9909861fe087c4cdb11386b7dcaeb708d4b0ccf29906ace7f48fbd02f1baeefbb301ddd6c2ca85748eec829b34e3eba3f51fd5c0af930ac795bab109b39eade308c5cfcf8103918a8fa102ecc59aab01f0d2efc75b000501bc0148f49eef24bb8d8313f194870ab596d9059adda502ebcc810185aca170fbc323fcfb21c49315cafd28000701bc01a2d102000501bc013be71eb3220bfb07001a01bc01b201020000109d02000c872aa509861ffff4ef83d51399c68fb5b308dd88cce9dd06b397afe79102f4adc4a39f01dfb4f5e1f97583abb3a73598e597a91ff5a38dff0ad1e184d509bcd5c38f08ce98e7e503949cc18502efb2f7f701f2c4a7830191cf9daf49bdb1cb24dfd7af14858dc30abfd09d059ffa9902d2f2c90186b28570fbc324a18721c49315e0d10d87f506dab703a5f501ea8f7ad13ca31eb3220c870b930a910983038101e701a5694d372321150f0b0705030113109c010201bf002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xfa30200051d01a102690a093f1b01190c090318010c050f9f020300000f97020100000f891e00051f01ef02130a0706260f180b0101181806130e050eed020300000ee71a00050601e10100050601df0100050601c10100050601bd0100050601bb0100050601af0100051e01a10201010501020501013017017602062a191013000526019f010005060193020100000e8b021f020318062a150318160101030d0302020212050200000e85020100000dff0221020118230d0906021807150201170210050dfd020300000df702014400430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block44 (.nil))
      37 230 0x11810200056d01f502060b071519021817011818090201010a01011400063001db0206180e0405072102060c01310b010e1100051a01c502080b0501170215300101010c0c0b1a020208120502000010b5021b021f11010f0f0c0504330b010901010101120510b302030000109f38000506019301000506018d0201000010830700050601f50100052101ef021f021b11132101010811180b0802030110050fed1600052301e10100050601db0100051d01c502101012182d010218150108130c050fc3020300000fbf1800050601b50100050601b3020100000fad02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1427,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0xfa30200052101a1020d04010203092e12301601011502010110050f9f020300000f99020100000f8b2200051f01ef021409030d21022f012d03031301020e050eed020300000ee71a00050601e10100050601df0100050601c10100050601bd0100050601bb0100050601af0100051c01a1020c0903174502011d0e0f0d01010110000622019f010005060193020100000e8b0201190d235819060d0c18090b03020e050200000e85020100000dff02060d051a300c0c0d071705040c090e050dfd020300000df9020b0805183b0c010c0b05131a0c050df702034f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1427,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block46 (.nil))
      37 234 0x11810200056c01f502170101111c01190e041f1a070107071100071901dd020704060118019f07020a240b0701060101101400051c01c5023e090b0e180a040a0d0406012d0302070b020102140502000010b502010a0c023015020116140b0c04040e0510b302030000109f36000506019501000506018d0201000010830700050601f50100052301ef0271050216020f09180d060203161a0d04060212050fed1800052701e10100050601db0100052101c5020b08020303011830180a23021502010210050fc3020300000fbf1c00050601b50100050601b3020100000fad02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block43 (.cons rankEight1155Head1297component_02Block45 (.nil)))
      23 1197 0x129902010000128f0800050601ff0100051f01eb0211010303210e012d3314020101010e0511e91400052901e10100050601db0100052301cd023e04030101221d0a173001020a0702010102120511cb0203000011b11e000506019b01000506019701000506018d0201000011890208001309b5011809a301129702000b9529b309861dd1a69bffff11e3fdaab3990cd9d9c2eddb088ac4cdba9705f6d4b8e6b302d8ec99e8dd01cef48fbeeb6cb0d1a0f531a1df8efb1dc7b988fd09ed9382ff08e389b8ad07fce1bcaf02f6ade88f02d4a0bee501e0ced8890191e9ad994aefc8832284958d14b5d9bb0ad98aa50697eec302f5b1ad7cbb8f718fe564debf21ca9521c4931492f309949d068c9d0386df0199000601c101e91eb3240b9506001a01c1019601020000000b9929b709861ddbf5aa928b11eaace68aed0cde9fffe397088db7a2e28305f8e4a283cf02d9e7e0f68101cfbea0c6e76cd7bbdbf931b3b2b5b71dd284d3a109f0d6f18b08e69bea9107ffcf99fb02f7b3f8db02d59ab3a901e19f959d01929dcced4b8ab1df2290adf114bd81f70adcf4e9069a8a9f02f6b7917ce7db71b8a96582cb21d69921c493149a8f0997c1068c9d0387eb019b000501be0137fd1eb3240b9907001901be01128b020005038f01fd02000b9f29bd09861debebffad9d11f3f3ffceab0891e3a2dde505fbfbffefb902dba18bc9f701d0adba92e16d91dbb4bf31cdefaf911de1f682d709f5fcd69d08eaf7b4e70883f3e6ad02f8fd91cd02d6d1a28f01e297f0fb0192ebfcab4bb2d0a922a2d38714c7fed10ae2d4cf069db3e902f7ffe77daacd71f58f65b8dd21e89f21c49314a4f9099cb7068c9d0389bd0192000601d1019b1eb3230b9f06001a01d101fc01020000090b01020a26302b030214060c12000a04bb010ba729c509861e818a9bd1b51280d2f6fdd30897c8cdadbd06809bd2a9f102dd9899e4bf01d1c1dca2d96ddfb0aac731f195fc891df78d979f09fd84b2b508f19c98af0889cfa1c502fb89b2e502d8c58b9701e3b8eba30193d4bbd34be8a3e122bb84cf14d6cfc90aeaa9d706a1eba102fa8baf7e83e572c6976680f52280a721c49314b3b109a2ff068c9d038bd5018f000601be01c31eb3230ba706001a01be01e70101000011df02000bab29c909861e8bd9a9e3c1128782b2d5a7089abba2d5a90682abbbc78d02de93e0f1e301d28bedaad56e869ae5cb3282e9a2c51e81d8e1c30a80c8a0c108f4aeca93088cbcff9102fc8fc3b102d9beffdb01e489a8b7019488dba74c838dbd22c79db314ddf8850aee949b06a486fd02fb91937eb0b172eedb66a581228cab21c49314bacd09a6a3068c9d038ce10198000601bb01d71eb3230bab06001a01bb01de0102000001070081000bad29cb09861e9180f0ecc7128a9a90c191089bf4cda99f0683b3b095db02ded1c4b8b501d2b0f5eed36e99d0838d328bd2f5e31e86fec6d50a82aa97c708f5f7e385088df3edf702fcd2cbd702d9fbf9fd01e4b1c78167e7fdaf4598e59922cda9e512efbec109f1a0df04f8e1b302d2f2c97ec6d766b7872292ad21c49314be9b09a7f5068c9d038da701d4e56fbb38e11eb3220bad0b930a910983038101e701a5694d372321150f0b070503011311d9010101be00170101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block48 (.cons rankEight1155Head1297component_02Block47 (.nil)))
      23 136 0x129902010000120700067101ff0100051f01eb02160118011104030d0b18270b16010e0511e91400051f01e10100053a01dd020202011a0e0a18701808181503010e0511db1400051b01cd02200c1310012801020202011821010c03100511cb0203000011b11c000506019b01000506019701000506018f020100001189020109002b0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2286 0x2310b6c130101100c0e170c0c0000000201171908100f092b0913020c1d000a10c9010cf92b93098614c7dc818ed109ac9e97e3df06ed9ed5da9b038edfb2cbf501ef9fd1c7937da8f9facd38fbabe6a32296e78a950bb2a2ae870a92ceaec5099fd0939b03b0efba97038ac5b1890283dcbcc101919afddb43e1f6b327ad85a55e000901b901cfc9f303000501b9018ff59774e7eb26f7f921b88f17aeaf0f000812f4018b01000601b901dd21ad210cf906001a01b901f3010103000611d5010eed02000cff2b99098614d19fe3e1e709b0c8d0a0e906f0b5a1a0cd0390989ae0a301f08ec3a0957de384e08b3995dfa08522a6d2e0830bb7c6a0810a97a8a0d309a3f4dfcd03b2b88af1038bfc9fef0284d4ecf776bdebd959000501b5019eb49103000901b501d297b503000601b501b7f1759dfd2789ff21b88f17b9990e000701b501c6dd02000501b50140fb21ad210cff07001a01b501ec01000501b501e702000d832b9d098614d7ccfaeecb09b3baa0c9c506f2c4a8fa99039193b5c39701f0d8b9dbc17e89e1a3df39a7ac9bf122b19ac3f70bbb88ebfd0a9ab9c28709a6e2bd9903b3bdebad038cf694b30285a58d9b76e2a8f558000501b501a9efcd03000901b50193e8ff03000601b501e4ad75c28927968321b88f17c0b50e000701b501c7e902000601b5018f21ad210d8306001a01b501e601000501b501e502000d852b9f098614dae3c6b4fd09b4f388ddf306f3cbece6ff0391d182f4d101f0fdb4f9977e9d8fc5c939b092d9e722b6beb5f10bbcea91fb0a9c8292e109a899abff03b480dbcb038db38ed50285cd9dad76f4c7c358000501b001afcdab03000901b00194cea903000501b00190facb75d48f279c8521b88f17c4830f000701b001c8af02000501b001419921ad210d8507001a01b001e4010200000ec702000d9d2bb7098609c69cead29b0780a69b80c70397b4a3c68901f4b8fbdd9f018085badbc13a99e0c0ef22f5ed8da90bd1f9d9e30aaee9db9909b9abddc703baa39eb303938ec9ed0289aedf8578cfb6eb59000501ad01f4b29303000901ad019e8ea103000601ad0185b377acd727e49d21b88f17efab0e000701ad01cef702000601ad019121ad200d9d06001a01ad01c601000607f301a12bbb098609c98ebafaf70782b5a2da930398afbea8fd01f582f298cb0180ac979f953aabadbcdb2380b4f19d0bd5bca5df0ab1fafccd09bc99bb9303bba8feef039488beb101f2b8a5b778f3f48743e1f6b325ffedcf57000901ad019fd8f503000601ad01b1ef77d0e327f0a121b88f17f6c70e000801ad018301000601ad01a521ad200da106001a01ad01c101000601ad01a32bbd098609cac7a38fa50783bce6c6f90398ed8bdab701f5a7edb6a10180bfc5c0ff3ab493fad12385d8e3970bd79dcbdd0ab3c3cda709bdd0a9f903bbebef8d0394c5b8d301f2dceee5798692d543e1f6b32685cbad12bdceeb09d790f505a0be9f02d1f8fd0193c88d77e2e927f6a321b88f17fa9577000701aa01d0c902000601aa01af21ad200da306001a01aa01bf01000601aa01ad2bc7098609d1e3abf58b0788e2b9e6f7039ba18ed1d901f6e0d5cacf0181a0acea913ae094b09f23a08c9cf90be08489d30abbaee0e937000601a401bebaa0a304000601a401bfaba08f04000901a401ad88df03000901a401bda5e90194b7a30187a4fd5bb7b32894ad188c9b14000701a401d3a702000501a40142e121ad1f0dad07001a01a401b301000601a401b92bd30986078f8fd0f3db039e92defab501f8beb8fcd3018294c2b58d3b94fba3e323bfe3c8d50beacbedc70ac4e2c58531000601a401c1cbc1d704000701a401cfb48d03000901a401c2faa303000a01a401b6850195bcd701889ec95bb7b328b8b918a1ef13000701a401d6cb02000601a4019d21ad1e0db906001a01a401a501010000000dbb2bd5098607909794e0c1039ed0acabef01f8e3b49aa90182a7f0d6f73b9de1e1d923c587bacf0becad93c50ac6ab95df38000601a701c28eb1f504000601a701afe9c3f704000901a701c6cd9903000901a701c0f8df0195d2f50188b2eb5bb7b328bebb18a5bd14000701a701d79102000601a701a721ad1e0dbb06001a01a701a30100050495019902000dc52bdf09860795bce880bf03a184afa39101fa9c9caed7018388d880893bc9e297a723dfbaf4b10bf593d1bb0ace96a9a135000601a401c4dce38b04000601a401b0ec938904000901a401d8ebe703000901a401c3c6a10196c28b018998955bb7b328dcc518b7c314000701a401d9ef02000501a40143d921ad1e0dc507001a01a4019801000505ae010dcd2be709860799daf7b3d703a2fae4e8f901fbb089a5af0183d69187b13becfc8eff23f4cabc990bfc98e9b30ad4b8ec8932000601ca01c6e8a48304000601ca01b1d4d2b104000901ca01e7b7bf03000901ca01c5d18901979b830189e99d5bb7b328f4cd18c5fb14000701ca01dc8702000501ca01448121ad1e0dcd07001a01ca018f01010000130530180b09010101010f1b05120701100000003a06120b010a01061318060c06010e28000a03e5010dd32bed098603a4b3ccfda701fc9efafeb10184909becef3c87afc8e12484b692870c81bcdbad0ad992de972c000601a101c8b0f4dd04000701a101a381ef03000901a101f2b0a103000901a101c799970197dddd018aa6835bb7b32986d318d0e514000701a101ddd902000b01a101d301001a01a10189010100000e8302000dd92bf3098603a5ecb591d501fd8decd7b30184caa6d2ad3ca1e382c32494a1e7f50c86e0cda70addecd0a5350006019f01c9f9c5b7040006019f01b2f1b1ad040008019f0118fda983040009019f01c8e1a50198a0b7018ae2e95bb7b32998d918dbcf140007019f01dfab020009019f011d0dd9030019019f010e8201020000010700810dfd02000ddf2bf9098601fdfcdeb0b5018584b1b7eb3cbc96bca524a48dbde30c8c84bfa10ae2c6c2b307f8bceffd03cbc2969102d2e9cfff01b3bfe0eb5cb48a9730b3d4c91988a1e50d99dcf10694c4f903caa9b30198e391018b9fcf5bb7b329aadf18e6b90d87f506d88303c5bf01e9bb7aa537cb21ad1c0ddf0b8f0a910983038101e701a5694d372321150f0b07050301130dfc010201a300370101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block50 (.nil))
      29 2421 0x108902000c972ab10986209ee4bda3e913ac898b95bf08e5bea7fe9106b9add9879502f794e2d4db01e18cbb999d75f49f818335cc8e8c8d209488babb0adc82e8e909c5e7bc8b08d9cfde950397a2bed902f39aca8701f4aea5cf5b000601bc019ef59b258391ab149fda930acdc7cd05a582bd13000501bc0187b3d970d2ff24d19721b88f15fdc10f000701bc01aaa502000501bc013cf31eb3220c9707001901bc01108802000501bc01fb02000c9f2ab9098620b3fb8aa3e113b8e3b9af8708eba1c8cfc906bdcbe8baad02f98b989ac301e2a0a88ff576c1d888ab35efa883e520a99882a30ae38880e109cc89fef308dfab99ad0399adffd102f58eb38f01f5cee6975a000601bc01cfd783259bba9314ad80bb0ad4c3a505a8bf9513000601bc018cd170d2ff24e99f21b88f168bf90e000701bc01acbd02000601bc019b21ad220c9f06001a01bc01fa01000501bc01f502000ca32abd098620bec6b0e3dd13bf90d0bbeb08ee9398f8a506bfdaf093f902fa86b2fdb701e2ea9ecba176e8b4cbff3680f4ffd120b3dfe6970ae6caccdd09cf9ba0a708e298f6f9039ab3e08d02f688a7d301f69f86bb5a000501bc014ae887f725a7cec714b3d3cf0ad8819105aa9dc114000501bc0188b98d70d2ff24f5a321b88f1693950f000701bc01adc902000601bc01af21ad220ca306001a01bc01f401000502fc01e702000cab2ac5098620d3dcfde3d513cbeafed5b308f3f6b9c9dd06c3f8ffc79102fbfce8c39f01e3fe8bc1f977b5edd3a736a48ef7a920c8efadff0aedcfe4d509d5bde38f08e7f4b291039cbfa18502f7fc90db01f7bfc7835a000601c00198e9df25bff7af14c0f9f70adefce905adda9913000601c001928570d2ff258dab21b88f16a1cd0e000701c001afe102000601c001d721ad220cab06001a01c001e601020000010700810fe102000caf2ac9098620dea8a4a3d113d29895e29708f6e889f2b906c68887a0dd02fcf883a69301e4c881fda577dcca96fb36b5dbf39520d3b791f30af192b0d109d8cf84c308eae28fdd039dc581c102f8f6859f01f88fe7a764000501b6014bb19ad325cc8be314c7cd8b0ae2bad505afb8c514000501b60189bec170d2ff2599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad220caf07001a01b601e0010200000fcb02000cbd2ad7098613e8b6a6cef50980f5e380fb06cdbce29aa70380a7a180a901e6cae0ccff78e48e83e136f3a9a4cf20f8b2afc90afdbbbac309e3cbb9b908f4e297a703a199939302fca0dd8d01faa8d8a55a000601e30186c5e925f6d39914def0910aeed38f05b5c2df13000501e3018ada9370d2ff25c3bd21b88f16c28b0f000701e301b4d702000601e301b121ad210cbd06001a01e301ca010200007501070b020618180f0202020318180d02030103010216000000242b0301141f1002020101010c2c000b08fc01c12adb098613eee3bddbd90983e7b3a9d706cfcbe9f3f30381a2bbe39d01e794d788ab798aeac7b53784f6a0bb2182fa93bd0b80fe86bf09e6dcdaed08f7cff4f303a29ef3cf02fd9ad1d101faf8f8c950000601cc019ef6dd2682e7cd14e5c3a50af290fb05b7a18b13000601cc0186cf70eec325cfc121b88f16c9a70e000701cc01b5e302000601cc01c521ad210cc106001a01cc01c301010000090202021b605b054203130701010e14000707b1010fbb02000cc72ae1098613f8a7a0aeef098891ebe6e106d2e2b5baa50382dba3f7cb01e883c8e1ad79c4f5acf3379fa9da9d2192e5e9ab0b86a1f8b909ebb6ccfb08fbf4c1a503a3e7c4a902fed1c0b701fbf1a8ff55000601b301c3c08b2695869b14efc0830af7addd05b9eecd13000601b301c9a971a4d525e1c721b88f16d4910e000801b301b501000601b301e321ad210cc706001a01b301ba010006049c01c92ae3098613fbbdebf5a10989cad3fb8f06d3e9f9a78b038398f1a98501e8a8c3ff8379d8a3cedd37a8909893219889dba50b88839eb709ecff9dd508fdabb08b03a4aab4c702ff8ebad901fc99b99150000601b301cfd8c5269b90b514f2e9cd0af98cd305badde313000501b3018bdfc771b6db25e7c921b88f16d7df0f000701b301b7fb02000501b3013eed21ad210cc907001a01b301b701000605fd01cd2ae709861481eb838285098cbca4a3eb06d5f98180d70384948c8bf901e8f2babaaf79ff8092b137b9dd93ff21a2d1bf990b8bc5eab309f090bf890980998dd703a5b09583038088af9d01fce9d9b550000501b6014ce889b926a7a4e914f9bce10afccabf05bcbc8f14000601b6018c8371dae725f3cd21b88f16defb0e000701b601b98702000601b6018121ad210ccd06001a01b601b1010100000fa902000cd32aed0986148baee5d59b0990e6dce0f506d98fccc7890385ccf4a0a701e9e1ac93b17ab98af7ef37d490cde121b2bd95870b90e9dcad09f4eab1970984bdda8903a6f8e5dd0381bf9e8301fde289eb5a000601b3018cd2e726b9c3b71583b9bf0b81e7a105bf89d113000601b301cedd7290f92685d321b88f16e9e50e000701b301bad902000601b3019f21ad210cd306001a01b301a801020000000cd52aef0986148ec5b19bcd09929fc4f5a306da9790b3ef03868ac1d1e101ea86a7b1877accb999d937dcf78bd721b7e187810b92cb82ab09f6b381f10985f4c8ef03a7bbd5fb0381fc98a501fe8a99fd57000601e10198eba126bfcdd11586e3890b83c69705bff8e713000501e1018ce4fb72a2ff268bd521b88f16edb30f000701e101bb9f02000601e101a921ad210cd506001a01e101a501010000040e0f0b370103011917060d0401011400051401050501011918032a02012d02010c0c011011000a02ed010cdb2af5098614988993eee30996c9fdb2ad06ddaddbfaa10387c3a9e68f01eaf5998a897b86c3ff9737f7aac5b921c7ccdcef0b97eef4a509fb8cf3ff098a9995a103a984a6d50383b3878b01ff82cab351000601b301bdb4cf26d1ec9f1590dfe70b88e2f905c2c6a913000501b3018da7d572d991269ddb21b88f16f89d0f000701b301bcf102000601b301c721ad210cdb06001a01b3019d01000501b3010ce52aff098614a7fa8dcedd099de686989306e2d3af9a9f0389f7acddb101ecae819eb77be7aba8a938a3aafb8721e28096d10ba0d5b29b0a82f887c10991abbf9f03abd2d7eb0385e3eab50280cb9b8d01919afddb4dfaaef126f09fa115a1afd90b91bdc705c6f29702d1f8fd018e96eb73b3af26bbe521b88f178aa30d87f506d88303bfcf01e9bb7aa53ff921ad210ce50b8f0a910983038101e701a5694d372321150f0b07050301130f8f010101b000350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block51 (.nil))
      33 2901 0x11f302000ba729c109861df6a887a4d911fa9884afcf0894d0df8a8105fe8881bac502dc9af583ab01d0f6c69bcd6db8809ad331dfa380bd1decaecd8b09f9ba99d908ee8494db0889cfa1c502fa81b1c902d8c58b9701e2e79ddf0193d4bbd34bcd89f522aed5fb14cf99fd0ae6b8a306a1eba102f983db7dd6c972c6976680f52280a721b88f14b3b109a2ff068c9d038bd50193000601d201c31eb3230ba706001a01d201f2010200003e0503010c0d1813051502010c1f05191016000717ac0111e902000bab29c509861e80f3ade4d51280c59bbcb30897c2afb2dd06809789949102dd968fe69f01d1c0bcd6f96ddedcdea731f0effca91df6f6b0ff09fcfce5d508f195b68f088cbcff9102fb87928502d9beffdb01e3b7be8367b0bf8d458cccdf22baeaaf12ec94f709efc1e904f68f9973000501b701838566a581228cab21b88f14bacd09a6a3068c9d038ce117000601b701d71eb3220bab06001a01b701e80100060a9c01ad29c709861e86998184d31283dbe782e50898fb97c78b06819ecd80f702ddd3dd97d901d1e5b7f4cf6df28b809131f9d6ba9f1dfc9aa2f909fede8bd308f2de86e9088df3edf702fbca82a302d9fbf9fd01e3dfce9567c2dddb4598e59922c0f4c912efbec109f1a0df04f6feaf6e000501ba0199a366b7872292ad21b88f14be9b09a7f5068c9d038da717000601ba01e11eb3220bad06001a01ba01e301000505ed01d502000bb329cd09861e9689fae4cd128d9fc9d5fb089da5d084950684b598c7a902df8cc5ac8701d2d4a9cdd16eac95e5cf329489f4811e8c85f8e70a8481fdcd08f7b7f8f7089298baa902fd92d2fd02dbb2e8e301e4d7fecb67f9b9c545bdaec722d3939712f9bb9f09f6bdc104f9cbf102d1f8fd7edbfd66ed9922a4b321b88f14c98509aceb068c9d038ef9018e000501ba0138ff1eb3220bb307001a01ba01d401000501ba01b902000bbf29d909861eb5ebeea4c112a0a78efca708a5fac0fea9068ae2afd48d02e1fe95d4e301d4b28cffd56fa0abb0cb32c8f0e7c51eabdda4c30a8ec9e1c10980ebdd93089ae1d38d0380a3f4b102dea0c6af01e6c8dfb768e6f1994686c1a322f7d0b3138db4db0a80f78504fee6f502d1f8fd7fe1b167d9bd22c8bf21b88f14ded909b6d7068c9d03929d018e000601bc01bb1eb3220bbf06001a01bc01b801000504b501a302000bc929e309861ed0a88ec4b712b09888dca108ad96c9e48f06908882f48b02e4b298cc8501d5eaf59483708192d9dd32f4f19d931ec690dea50a97b09fb70988d6f0d508a1f3fd8b0382f2a5c702e0d1a9d901e891b0915a000601bd01c3bbc5239683b5139e84cd0a89d1d3058392e313000601bd01d0c768b3db22e6c921b88f14f0df09bef1068c9d0394fb17000601bd01ed1eb3220bc906001a01bd01a20102000001070081000bcb29e509861ed5cde1e4b512b3aed4a2d308aecfb1f8bd06918fc6e0f102e4efe5fdbf01d68ff0b1d97094c0fbc732fdd7db891ecbb4d09f0a9991c5b5098a9fc1af08a3aaebf10383b595e502e18ea3fb01e8b9c0a361000601bc01cfd3ff239c8dcf13a1ae970a8bb0c9058481f913000501bc0180e6e568c5e122eccb21b88f14f4ad09c0c3068c9d0395c118000501bc0139f71eb3220bcb07001a01bc019d01010000119502000bcf29e909861ee09988a4b112b9dbebafb708b1c182a19906939ecebabd02e5eb80e0b301d6d9e6ed8570bb9dbf9b338fa4d6f51ed5fcb4930a9cd491b1098db0e2e308a698c9bd0384baf6a102e28898bf01e989e0c760000601bc01e884f323a8a28313a881ab0a8eeeb50585e0a513000601bc0193a168e9ed22f8cf21b88f14fbc909c3e7068c9d0396cd17000601bc018b1eb3220bcf06001a01bc019401020000119102000bd129eb09861ee5bedbc4af12bcf2b6f5e908b2f9eab5c70694a692a7a302e6a8ce91ed01d6fee28adb70cecbe18533988b94eb1edba0a68d0a9eb5b7af098ef9b3bd08a7cfb8a30384fde6bf02e2c592e101e9b1f0d960000501b90146f49dad23aeac9d13abaaf50a90cdab0586cfbb14000601b901a9bf68fbf322fed121b88f14ff9709c5b9068c9d03979317000601b901951eb3220bd106001a01b9019001000605ea01d529ef09861ef08a8284ab12c39fce82cd08b5ebbadea30696b59a80ef02e7a3e8f4e101d7c8d8c68770f5a8a4d933a9d890d71ee5e88a810aa1f883ab09928ad4f108aabd95ef038683c6fb02e3bf87a501ea8290fd56000601b9018ccea123bac0d113b1fe890a948b970588ade713000501b90181d5fb699fff238ad521b88f1586b309c8dd068c9d03989f18000601b901a91eb3220bd506001901b901118702000505ea010bdb29f509861efffafbe4a512cce3b0d5e308ba95f39bad0699cbe5c7a102e8dcd1898f01d8b7ca9f8971afb38a9733c48bcab91ef5d3dfef0aa79bf5a50996e4c6ff08aee1e2a10387cc97d502e4f5f68b01eafac1b357000601bc01b197cf23ccdf9f13bbfae70a99a7f9058afba913000504b1018298d569d691239cdb21b88f15919d09cdd3068c9d0399f101d4e56fbb3ac71eb3220bdb24001a01bc01fb01000505ea01e302000be72a8109861f9fdcefa49912dfeaf5fc8f08c2eae495c1069ff8fcd48502ebcea1b1eb01da95add18d72a3c8d59333f8f2bdfd1f95ab8bcb0ab1e3d99909a098ab9b08b7aafb85038addb98902e7e3d3d701eceba29f5a000501bc0147faaaab23f19cbb13cff4a30aa3e1bd059096ad02e6ec8501839e8970d2ff23c0e721b88f15a6f128000701bc019d9502000601bc01831eb3220be706001a01bc01e20102000010cb02000bf32a8d09861fbfbee2e48d12f2f2bba2bb08cbbfd58fd506a6a693e0e902eebff1dac701dbf39183917397dea08f34add9b1c11fb582b7a70abcabbd8d09a9cc8fb708bff493e9038deedabd02ead1b1a301eedc838b60000601b901c3bd872495d9d713e3eddf0aae9b810595b1b102e9d8e90184a3bd70d2ff23e4f321b88f15bcc527000701b901a0b902000601b901bf1eb3220bf306001a01b901ca01000504ae010bfb2a9509861fd4d5afe48512ffcce9bc8308d1a2f5e18d06aac4a3948102f0b6a7a0af01dd86fdf9e973e597a7b734d0f3a9991fca91ff8f0ac3b0d58509afeed29f08c5cfcf81038ffa9bb502ecc59aab01effcc3d357000501b90148f49eef24ae82bf13f194870ab596d90598ee8914000501b90184fcb570d2ff23fcfb21b88f15cafd0f000701b901a2d102000501b9013be71eb3220bfb07001a01b901bb01000504ae010c872aa109861ff4b7a3a3f91392d4aee2af08d9f7e6dba106b0f1baa0e502f3a7f7c98b01dee4e1abed74d9acf2b33585da9cdd1fe9e9aaeb0acdf8b8f909b9a2b6bb08ce98e7e503938bbce902efb2f7f701f1eda4bf57000601bc01bdb1cb24d2bfdb14858dc30abfd09d059e898d13000601bc0181e970d2ff24a18721b88f15e0d10e000701bc01a5f502000601bc01a31eb3220c8706001a01bc01a501010000109b02000c8d2aa709862084a89d83f3139c9891b5c508dea29f98ab06b48885e79702f4e0dfddb901dfd3d384ef7593b7d7f135a08dd6bf1ff9d580d90ad39caaf309bdfca8c908d2bdb4970394d48dc302f0e9e6dd01f2e5d4f560000601b901e1faf924e4dea9148f8aa10ac4ecff05a0d6cf13000601b901c4c370d2ff24b38d21b88f15ebbb0e000701b901a7c702000601b901c11eb3220c8d06001a01b9019a01020000000c912aab0986208ef3c3c3ef13a2c5a8c2a908e193efc18706b6978dc0e302f5dbfac0ad01e09dc9c09b75ba949bc535b1dad2ab20849ce4cd0ad6def6ef09c18dc9fd08d5ab91e30395d9edff02f1e3dba101f3b5f59901919afddb49faabed24f0f2dd1495ddb50ac8aaeb05a2b4fb02d1f8fd0186f0ff70d2ff24bf9121b88f15f2d70d87f506d88303a8d301e9bb7aa53cd51eb3220c910b8f0a910983038101e701a5694d372321150f0b07050301131093010101bc003f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xfab02000506010562010f9f020a0b030612440201010a2b070506010110050200000f1900065601f5020d020c0c052e3220050803010e00065601ed0100050601e90100050601e70100050601c90100050601c30100050601c10100050601b50100050601a70100050601a5010005060199010005060191020100000e8b02052c071854180b28090313030c050200000e85020100000dff020c0706022d0418160117060d1f010e050dfd02033600430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block53 (.nil))
      37 174 0x118b0200050601fd0100050601e50100050601cd0100050601bd0100050601a701000506019d01000506019502010000108b0700050601fd0100050601f70100050601e90100052501e30215072f010a07070b0a010101181106011402010214050fe11a00053501cd0100053501c5026408050202031818180a0e0711250b0110050200000fbd0209081d0204581c09050302060c050fbb020300000fb9020100000fb302013800490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1423,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xfab0200050601a9020100000f9f020b0708023028080e0a0a0704030907091800051e010f0100066901f70211060219241d071602110601020708081200066901ef020e0d131e181c3e0304040a050eed020300000ee91600050601e70100050601c90100050601c30100050601c10100050601b50100050601a70100050601a501000506019b010005060191020100000e8b021803211029070d0a01110b050703020410050200000e85020100000dff020105040304100c141457010502020e050dfd02033a00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1423,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block55 (.nil))
      37 174 0x118b0200050601fd0100050601e50100050601cd0100050601bf0100050601a701000506019d01000506019502010000108b0700050601fd0100050601f70100050601e90100051f01e30204060104140c0c0c2410081f0a080e050fe11400053b01cd0100053b01c70243030101071118181106012d030207070102020414050200000fbd0224140412044a1c130107111b15010e050fbb020300000fbb020100000fb502013e00490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block52 (.cons rankEight1155Head1297component_02Block54 (.nil)))
      25 904 0x12a90200050601a3010005060199020100001289024203010101121e180f020402011719020d020404140512872000052101f50100052101eb020301031833110711071103040b060404100511e91600052f01e50100050601d70100050601bb0100050601a50100051d01a1021a0101182917030231100a010c05119f020300001197020100001193020120002701010804e801a702000b9329ad09861dc1afc6e4ed11dab690efdb0cd2efe7bdc1088698cdbeb505f3bcdafac902d7b2ef94e701ce84f5f2f16bf6b1c8af3187a295a11db7c7d9c709e7ed9ded08deadedd707fbaacdc902f4e4cf9d02d3e3c4c301dfd5fcab0191cf9daf4ac7a9b921f1eff714aadce10ad3aabf0696e0d502f3e8d77bf89d70fbc364ccb921c49321b88f148fa50992cb0192000501c8019901000601c801df1eb3240b9306001a01c801a6010200000107008112a102000b9529af09861dc6d59a84eb11ddccdcb68d0cd5929db8f70887d1b5d2e305f4c49ee7af02d7f0bcc6a101cea9f190c76c89dfea99319088d3971dbcebcbc109e9cec3eb08dff6beb107fce1bcaf02f5a7bfbb02d4a0bee501dffe8cbd0191e9ad994ad4d9bf21f7fa9114aeafd70ad59f890697eec302f4abb17c8ebb718fe564debf21ca9521b88f1492f309949d068c9d0386df01a2000601c401e91eb3240b9506001a01c401a001020000129702000b9929b309861dd1a0c0c4e711e3f9f3c2f10cd9d789afe3088ac385fbbf05f6d3a6c0fb02d8ebd7a99501cef3e7cbf36cb0bcaded31a1d5cf831dc7b3afb509ed918fe708e387dfe507ffcf99fb02f6ad9ff702d59ab3a901e0ceace101929dcced4aefb9cb22848ec514b5d5c30ad9889d069a8a9f02f5b0e57cbaf771b8a96582cb21d69921b88f149a8f0997c1068c9d0387eb019e000501d60137fd1eb3240b9907001a01d6019601020000240915060b012b0401181a06040b01011016000701c301128702000b9f29b909861de191baa4e111edbdd69687088eedbeb8c905f9e9f287ad02daa4bfbdc301cfe2d9a4f56ceac793ab31bc8988e51dd79f85a309f2b581e108e7e1d1f30883f3e6ad02f7f5f0d102d6d1a28f01e1c6dd970192ebfcab4b97c9dd2296ad9314c0cea50adee5fb069db3e902f6f8f37cfdd171f58f65b8dd21e89f21b88f14a4f9099cb7068c9d0389bd01d4e56fbb389b1eb3230b9f0b8f0a910983038101e701a5694d372321150f0b07050301131286010201bc00110101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block57 (.cons rankEight1155Head1297component_02Block56 (.nil)))
      25 156 0x12a90200051d01a5021305010a0c021510093218190c0512a302030000129902010000128902084a111f1404050c01070a0512872d00051f01f50100051f01eb020e050701093f1207062307020e090e0511e91400053301e70100050601d70100050601bb0100050601a50100052101a10215011e080807012e01012515060205021005119f020300001197020100001193020124002f0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2147 0xf8102000d832b8f098614bdc6e7908509a7ceddb5eb06e9ecf7dad7038d9a9f91f901eea9aca4af7ceafee8b138df96ddff2285f485990bacd1acb30a8dcca58909a6e2bd9903af99b783038cf694b30282dc87b575cce0bb590005129001faeee303000901b201cce68f03000601b201ae8375c289279683218e8117c0b50e000701b201c7e902000601b2018f2183210d8306001901b2010f8002000602e101852b91098614c0d9b2d3b309a985dcebdd06eaf390f191038dd79ef99f01eecdf8fbf97cfe94d9a738e7f291a9228b91a3ff0baeb0b6d50a8f92f98f09a899abff03afdbd385038db38ed5028383e58375dee88d54000501af0180c5a503000901af01cdd49903000501af018fc48575d48f279c85218e8117c4830f000701af01c8af02000501af0141992183210d8507001a01af01fd0100050fc601df02000d9d2ba9098609ba99d5f2b506f7bdbefec90393b39cd0e701f2859196f17ee49ba4af39d0baf9a122c9f095c70bc3a5b1ed0aa1e2e9d709b9abddc703b5f6a39d03938ec9ed0286e0c8ab77b7c3e552000501ac01c4d3bd03000901ac019e8ea103000601ac01cc9d77acd727e49d218e8117efab0e000701ac01cef702000601ac01912183200d9d06001a01ac01de0100060baf01a12bad098609bd87d4de9906f9c9f1abbd0394ad9c9fb301f2ceaac6857f8ac7869b39e1f1dff522d4aad3930bc6e3c6b10aa4f091e309bc99bb9303b6fadba1039488beb101f2b8a5b777dbd3894e000501de01d080c103000901de019fd8f503000501de0191f8a177d0e327f0a1218e8117f6c70f000801de018301000601de01a52183200da106001a01de01d901010000150402032b1d0f03010202010b3403010301010114000000050e030b070206182e023b070103022c000d01da01a32baf098609bebed4948b06fad08ac1f70394ea9c86d901f2f2f79dcf7f9ddcf79139eacd939f22d9c7f1f90bc8c2d0d30aa6b6e5e909bdd0a9f903b7bcf7a30394c5b8d301f2dceee577eddadb4e000501db01d5d78303000901db01a0be9f03000601db018ea377e2e927f6a3218e8117fa950e000701db01d0c902000601db01af2183200da306001a01db01d7010100000c05040202194303130106080d031603100000000301010a25290301021a0b1907040101102a000b09c101ad2bb9098609c5d1d1a1c506ffef88b29903979b9b8b9701f4a9f6d3c17ffdcaabdf3a969693f122f3da8bf70bd19e83fd0aae988a8709c4e2d3f703ba8883ad0396f69bfd02899eb59b018fe48ef5438ccb9d25f287cd57000807eb0105a4b8f104000507eb0192fcad78bd872894ad218e81188c9b0f000701aa01d3a702000501aa0142e12183200dad07001a01aa01cb01000601aa01b92bc5098609ce9bcde4f10786949fb8f5039a8999f6fb01f685c2e0fd0180f0cdd1a33acabac7ed239389c4db0bdbd8c1c90ab7c082ab37000701aa0195abb903000701aa01cfb48d03000901aa01a489ad03000a01aa0181ab019480b901889ec95bb7b328b8b918a1ef13000701aa01d6cb02000601aa019d21831f0db906001a01aa01bd01000601aa01bb2bc7098609cfd2cd9ae307879ab8cfaf039ac699dea101f6aa8fb8c7018183e3c2993ad395fb972398a6e3c10bddb7cbeb0ab986d6b137000601a401bdd7c7bb04000601a401afe9c3f704000901a401a7d7d703000901a401bcc3b1019496bb0188b2eb5bb7b328bebb18a5bd14000701a401d701000607f30143a721831f0dbb07001a01a401bb01010000000dc52bd10986078cb9b6bfd1039cf798e2df01f7e18eeeb90181e3d0f6e73afedefbe923b2b8fdbf0be692ff950ac0e7facf38000601ab01c0a2d3c504000601ab01b0ec938904000901ab01b9dfa903000901ab01bf8dcf019584c5018998955bb7b328dcc518b7c314000701ab01d9ef02000b01ab01c501001a01ab01af010103000606cf010ea702000dcd2bd909860790d29b99b9039eeb97fff701f8f3c1cce10182b0a8babf3ba1ccc99123c7adf8d70bed8fa89d0ac782cae736000601a701c2abc3cd04000601a701b1d4d2b104000901a701c898d103000901a701c195e70195dccd0189e99d5bb7b328f4cd18c5fb14000701a701c0ed02000b01a701cd01001a01a701a6010200000ea102000dd32bdf09860793e4e6dce703a0a297b5e901f9e1a7d3bf0182e9ea8da13bbbdee38f23d785d5890bf2acc7830acbd6c6f907eebce8b303c3f297d302cfbef89101b2a381ef5bbfdaf92ff6daa718d383cf0d898cff068ce3f703c2dbf901969ed3018aa6835bb7b32986d318d0e5780007019e01c2b3020009019e011e0dd303001a019e01a001020000000dd92be5098603a1d996ebdb01facf8dda9d0183a3abe0833bd5f0fd8d23e6ddb1bb0bf7c9e5e90ad0aac38b09e499d9bb03c5b8ebd903a1b39de901fab8abbf7bd5a9814a000501ca01e3bd8903001101ca0196e0d95bb7b32998d918dbcf0c000701ca01c3f902000b01ca01d901001a01ca019901010000170202030e070347470101010c0000000601010a0a0418181204010112062b0401011228000a02c0010ddf2beb098603a39096a1cd01fbbcf3e0fb0183dcedb2e53bf083978b23f6b58ded0bfce784cf0ad4febf9d09e8bea5ed03c6ffbfdf03a2ea8ccf01fba687c97c8bbff7438ccb9d23f393af4c001101950197a2df5bb7b329aadf18e6b90c0007019501c5bf0200090195011d0ddf03001a01950193010100000e8102000df12bfd0986018589b2ab8b3cbeb9e58524a5bca3830c8cbee1810ae2fab3d309f5ac8b8303cbd3bbf103a78ed98101fdef9be77dae84d9438ccb9d24a296a112a6abe509caf8bb04add9d502cecfb30198e8f15bb7b329e0f11986f70d87f506cfcd03ca9101e795798b378521831b0df10b810a910983038101e701a5694d372321150f0b07050301130e800102000001070081019e00310101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block59 (.nil))
      29 2365 0xca32aaf09862095d1bcb8d313a6cabdeee508e2fef99b8b06b7c3bfa4f702f6aaa8b3d901e0cccbb8cf75d2e4bc9135bcf3be9f208af8bef90ad8fdbfd309c38ce2e908e298f6f90396aef6a302f688a7d301f3e8fa9558000501bd014ae887f724f8d0c914b3d3cf0ad8819105a3c2af14000601bd018da36fc59124f5a3218e811693950e000701bd01adc902000601bd01af2183220ca306001a01bd0191010103000804ac01ab2ab7098620aacdb3f9db13b394ebfc9d08e8daf6f2d306bbdca3fedf02f89ea7d0f101e1defe96f7769fbbffe935dfe18bc7209fedba910adff9e8db09c9a7b38108e7f4b2910398b7e6ab02f7fc90db01f587f0cd56000601b90198e9df2590dae114c0f9f70adefce905a6fad713000501b90187e5ab6fc591258dab218e8116a1cd0f000701b901afe102000601b901d72183220cab06001901b901108302000610cd01af2abb098620b58bafda9f13b9ba8382f908ebc8f5deb706bde8d6abd302f998a79fbd01e2a897c68b76c5e7e1d535f197f29b20aaa7f7dd0ae3b7fd9f09ccb4db8d08eae28fdd0399bc9eaf02f8f6859f01f5d7abe956000501b6014bb19ad3259cdfed14c7cd8b0ae2bad505a8d6eb14000501b6018891af6fcc8d2599af218e8116a8e90f000701b601b0ed02000501b6013deb2183220caf07001a01b601fd01000502ed01e702000cbd2ac9098613cfbc93dabb08f5c9f1d7d506c59486c8e902fcc3a5f2c701e4a8b0ab9177cc80f88f36ae97d9c120cef4cfa70aefd1c58d09d7a3a7b708f4e297a7039d8be2bd02fca0dd8d01f7edbb8b54000601b70186c5e925c6f1d714def0910aeed38f05aed9b113000601b701abbd70cab725c3bd218e8116c28b0e000701b701b4d702000601b701b12183210cbd06001a01b701e60102000001070081000cc12acd098613d5e1aae19708f8b7f0c3b906c7a0b8f5dd02fdbda5c19301e4f1c9daa577f2acd9fb36bfcec09520d9af8cf30af38fd9d109dab0cfc308f7cff4f3039e909ac102fd9ad1d101f8bcf6a75b000601b6019ef6dd25d2f6e307000901b601b0b5c503000501b60189d7c170eec325cfc1218e8116c9a70f000701b601b5e302000601b601c52183210cc106001a01b601df01000504f401d702000cc72ad3098613df998daba108fcdceee58f06cab384b98b02fef4a4f78501e5dfafe18378abeeacdd36d9e0da9320e986e9a50af8acf8b709df84cbd508fbf4c1a5039fd6eec702fed1c0b701f9b48f9154000601e301c3c08b25e4feb507000901e301b2ffe303000601e30199c771a4d525e1c7218e8116d4910e000801e301b501000601e301e32183210cc706001a01e301d60102000030051318110601041418020807040202100000001c040202260106030b0d1701181813020202122c000b01db01c92ad5098613e2abd8eecf08fe93ee9b8106cbb99dcfc502ffb1a4deab01e683fcb8cd78bf849dd336e2bc8dbd20eea4888b0afa8c82d909e0cb9fdb08fdabb08b03a0998ac902ff8ebad901f9dbecdf50000501db014ccfd8c525eb80fb08000901db01b3eded03000601db01afc971b6db25e7c9218e8116d7df0e000701db01b7fb02000501db013eed2183210cc907001a01db01d301010000040548080c030b020c180e0104060e0000000f06180516110414310615010c24000b07b301cd2ad9098613e8d0eff5ab098181ed86e506cdc5cffcb90380aba4acf701e6cd95e7e178e5afffbf36f3f2f49120f8dec5d70afdca979d09e3d8c7e70980998dd703a19dc2cd038088af9d01faaba7fb50000901b60125f7868704000901b601b5ca8103000501b6018adbcd71dae725f3cd218e8116defb0f000701b601b98702000601b601812183210ccd06001a01b601cd01000502e901c502000cd32adf098613f288d2bfb50985a6eba8bb06d0d89bbfe70381e2a3e2e901e7bafbeebf799ef1d2a1378e858e8f2188b6a2890b82e7b68309e8acc3f90984bdda8903a2e496d30381bf9e8301fba2c0e554000a01b301898dd903000901b301b8949f03000601b3019dd37290f92685d3218e8116e9e50e000701b301bad902000601b3019f2183210cd306001a01b301c401000602e901d52ae1098613f59b9e82e30986ddeadead06d1deb4d6a103829fa3ca8f01e7dfc8c68979b287c3973796e0c1b9218dd3c0ef0b84c6c0a509e9f397ff0985f4c8ef03a3a6b2d50381fc98a501fbca9eb350000a01b6018f909f03000901b601b982a903000601b601b3d572a2ff268bd5218e8116edb30e000701b601bb9f02000601b601a92183210cd506001a01b601c1010100000fb902000cdb2ae7098613fed380cced098b82e9808306d4f18099cf0383d6a3808101e8cdaecce779ebc995f937b0f2dbb7219dab9da10b89e3df8b09eec79491098a9995a103a4ed86db0383b3878b01fcc1b79d5a000a01b301a197f103000901b301bbccc703000501b3018bf5db72d991269ddb218e8116f89d0f000701b301bcf102000601b301c72183210cdb06001a01b301b801020000000ce52af10986148eaffa9dd3099295e68dbd06da8ffe89f1038687a284bf01ea84ae82d97acbb6cac737dcbbdc8921b7bdb79f0b92bf92b509f6a8b8af0991abbf9f03a7b892e50385e3eab501fe888ba357000a01e101bfa4cf03000901e101bff2f903000501e1018ce3e573b3af26bbe5218e81178aa30f000701e101bfcf02000501e1013ff92183210ce507001a01e101a901010000154b1301010101010a1d03050414130006140103020201120628080b05061a2d0201011011000a02ec010cf92b85098614ade9edbf9f09a0bbe0a8b106e4cdf9eab5038ae9a08dbb01ecf2aceebd7c8b91b3e338b3cdddad21ebe1eb9b0ba3f5f9890a85eb80eb099fd0939b03acceaaf9038ac5b189028195b3af018fe48ef5438ccb9d26fbbe8b5e000901b201c8bfdd03000501b2018ebff974e7eb26f7f9218e8117aeaf0f000701b201c58b02000601b201dd2183210cf906001a01b2018d01000501b2010cff2b8b098614b7a1d089a909a4e0deca8706e7e0c5ade3038ca09fc3ad01ede092f59b7cc4d386c538cddff7ab21fbb9c7cd0ba99397ef0a8abefcfd09a3f4dfcd03ae94feff038bfc9fef02828ccc9975a8d197438ccb9d24efc1df12a6abe509caf8bb05cb89fb02cecfb3018f81ff759dfd2789ff218e8117b9990d87f506cfcd03c6dd01e795798b40fb2183210cff0b810a910983038101e701a5694d372321150f0b07050301130f85010101af00350101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block60 (.nil))
      28 2425 0x11c502000bc929d509861ea9df9bfcd9129985f797cf08a2d493a2810688acd2b2c502e0f1b18bab01d3ddd0d3cd6ef48be2d332b4e2b8bd1e9fd4d58b0a8ac6f1d908fda19cdb08a1f3fd8b02ff8b89c902e0d1a9d901e5ed85df5b000601bb01c3bbc522e9ddfb139e84cd0a89d1d304fce8ed02dfdc8b7faec96fc59122e6c9218e8114f0df26000701bb0194fb02000601bb01ed1eb3220bc906001a01bb01c40102000011c102000bcb29d709861eaefe99ecfb129c98c2dafd08a48b92d7f30689b2ebc8ff02e1aeb0f2d101d4829dab976f87a1d3c932bdbdebe71ea4f1f3f10a8ca5fbfb08fee7f0e108a3aaebf102ffcda5cb02e18ea3fb01e694e3ad60000601b801cfd3ff22efe0c113a1ae970a8bb0c904fdd6f702e098f17fc4cb6fc59122eccb218e8114f4ad26000701b80195c101e7956fbb39f71eb3220bcb0e001a01b801c001000602f401cf29db09861eb9bc95cdbf12a2bdd9e1d908a6f991c3d7068bbf9df5f302e2a8b0c19d01d4cbb6daab6fadcdb5b532cef4d2bb1eafacb1bd0a8fe490bf0981f598ed08a698c9bd0380d1ddcf02e28898bf01e6e49ec956000601bb01e884f322fbe5cd13a881ab0a8eeeb504ffb38b02e192bd7ff0cf6fc59122f8cf218e8114fbc926000701bc0196cd02000601bc018b1eb3220bcf06001a01bc01b701000502f501b302000bd129dd09861ebedb93bde112a5d0a5a58708a8b090f9c9068cc5b78cad02e2e5b0a8c301d4f083b1f56fc0e3a6ab32d7d085e51eb4c9d0a30a91c39ae10983bbecf308a7cfb8a3038193f9d102e2c592e101e78bfc975a000501b90146f49dad2381e89313abaaf50a90cdab0580a19502e1cfa3018086d16fc59122fed1218e8114ff9728000701b901979302000601b901951eb3220bd106001a01b901b201000507ce010bd529e109861ec9998f9ea512abf5bcabe308ab9e8fe5ad068ed1e9b9a102e3dfaff78f01d5b99ce1896fe78f889732e986ecb91ebf848def0a9581afa50986c994ff08aabd95ef038298b1d502e3bf87a501e7dbb7b357000601bc018ccea1238ded9f13b1fe890a948b970581fda902e2c8ef0180b2d56fc591238ad5218e811586b327000701bc01989f02000601bc01a91eb3220bd506001a01bc01a901010000119d02000bdb29e709861ed8f688ef8b12b5ad9ef5ed08afc38e87830691e4b4fccf02e596afad8101d6a782e7e770a0d0daf933839986b71ecedbeaa10a9a9ece8b098b9d919108aee1e2a10383df85db02e4f5f68b01e8d2d09d60000601e101b197cf239ff4f113bbfae70a99a7f90584c7c702e3ffa10180f4db6fc591239cdb218e8115919d27000701e10199f102000501e1013ac71eb3220bdb07001a01e1019c010200000810181134032b0302020802020b0e0000000e311107050d010518260a010c24000a0bf6010be729f309861ef8affc90d712c89ce48a8108b88d8acaaf069889cc83ab02e884ae98e501d882cef5a37193d480bd33b7bdbab31eee8ba3850aa4d98bd70994c589b508b7aafb850386ecade702e7e3d3d701eac181f157000501bc0147faaaab23c4849513cff4a30aa3e1bd0589dc8314000501bc0181f8e76fc59123c0e7218e8115a6f10f000701bc019d9502000601bc01831eb3220be706001901bc01118302000504b101eb02000bf329ff09861f97e9efb2a312db8ca99e9508c0d7878ddb069eaee38a8702eaf2ad84c901d9de9b82df7286d7a68133ebe1eeaf1f8dbadbe90aaf93c9a3099ded81d908bff493e90389f9d5f302ead1b1a301ecafb3c55a000601bc01c3bd8723e893b913e3eddf0aae9b81058ef0bf13000501bc0182fcf36fc59123e4f3218e8115bcc50f000701bc01a0b902000601bc01bf1eb3220bf306001a01bc01ea01000507be01db02000bfb2a8709861face5e6f3ab12e7d6d7abcd08c6b384e5a306a2c7c7e3ef02ece6aca1e101daf0cde18772d3aee9d9348ecfbbd71fa2afd7810ab68ff2ab09a487d1f108c5cfcf81038c82c5fb02ecc59aab01edcea9fd5a000501b90148f49eef24809dd113f194870ab596d90592a8e714000501b90183d4fb6fc59123fcfb218e8115cafd0f000701b901a2d102000501b9013be71eb3220bfb07001a01b901da01000507be010c872a9309861fcc9fda94f712fac69cbfe108cefd81a8cf06a8ecdeeacb02efd4ab8dc501dccc99eec373c6b28f9d34c2f3efd31fc1df8fe50ac0caaff709adafca9508ce98e7e5038f8fee8702efb2f7f701efbcdbd157000601bc01bdb1cb24a4acf514858dc30abfd09d0597bda313000501bc0184d9876fc59124a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001a01bc01c30101000010b902000c8d2a9909861fdbfcd3e5dd1383fdff89eb08d3a1ffcaa506abffaaadf902f18baac3b701ddb9fff5a173fff3e1ff34dd8689d11fd1b6ec970ac5e7cedd09b283c6a708d2bdb4970390d6c28d02f0e9e6dd01f0b3f4bb60000601bd01e1faf924b6b4c7148f8aa10ac4ecff059a87c113000601bd019b8d6fc59124b38d218e8115ebbb0e000701bd01a7c702000601bd01c12183220c8d06001a01bd01b80102000001070081000c912a9d09861fe6bacfc6a1138aa39690c708d68ffeb68906ae8bdcdaed02f285aa928301de8399a4b574a69fc3eb34eebcf0a51fdbf1a9e30ac9a5e3a109b590eeb308d5ab91e30391dafa9102f1e3dba101f183afd761000501d00149faabed24c2b9d31495ddb50ac8aaeb059be3d514000501d00185c7916fc59124bf91218e8115f2d70f000701d001a8d302000601d001d52183220c9106001a01d001b101010000092319211b050e04070f03010c12000702fd0110a702000c972aa309861ff697c997871393daf8dad108dab4fcd7df06b19ea89e9b02f3bca9c7f501def0ffab9374dfe196cd3588cf8aa31febc986950acec3828709b9e4eac508d9cfde950393a1ce9702f39aca8701f1fac8c15b000601bc019ef59b24d4c1a5149fda930acdc7cd059eadf313000601bc0189976fc59124d197218e8115fdc10e000701bc01aaa502000501bc013cf32183220c9707001a01bc01a601020000109902000c9f2aab0986208b93c0d88f13a0a5a6e88908e090faafa706b5b78cf88302f5b0a8e58d01e083b289bb75acb8daa535abbcd7cb2080be81ad0ad5bfab8f09bfffbadd08dfab99ad0395aabe9f02f58eb38f01f399bef9018fe48ef54acfd78324eccbbd14ad80bb0ad4c3a505a1e69b02cecfb30186e19f6fc59124e99f218e81168bf90d87f506cfcd03acbd01e795798b3d9b2183220c9f0b810a910983038101e701a5694d372321150f0b07050301131098010201bf00350101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0xfab0200051c018f020b251709121501012a1409010e0007019f010f87020100000f830800050601ff0100050601e10100050601db0100053801d9021f05181404210206030201011f05190c101300051a01cd0216010119131d070e020118170d0108020101121500054f01bf0100050601bd0100050601b10100052101a9021d041b121e0f0203020118180d07050110050ea7020300000ea11c000506019b020100000e95021f010448070a0304082b0e0601010e050200000e83020100000dfd02080d12210b160305061929080c050dfb02033600430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block62 (.nil))
      36 169 0x10ed0200050601dd0100050601c70100050601bb0100050601b30100051f01a90208011d01470107111001071403020e0510a702030000109b1a00050601930201000010850700050601ff0100050601e90100050601e10100050601d90100053601d502180e08021404150201180b0d070204040701121500051601cf02191602300f0202110c0a110510010e050200000fc71700050601c3020100000fbb02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block61 (.nil))
      23 1938 0x16010102150308281602180a0e02110610000801f30112d902000b8f299b09861d91dcd9c4ff11bdeae8f6990cbeba81e6db07f999a4879705e9f8f8a7b302d388b6d7dd01cbb8a0e7eb6ac89197f530b887e7fb1d8884d7fd09d881c7ff08d0a097ad07f8bceffd02f08add8f02d2e9cfff01dceceb8901919afddb49cef98321bb948d1489f2bb0ac291a50694c4f902ef90ad7ab08f70d2ff64a8ad21b88f218e81148889098fa7068c9d03858d0199000601f601cb1eb3240b8f06001a01f601d8010200000603010101010810019b08040d0c2423080e041200000003010f090e09011404181817010e09022c00060ce5010604ea010000000b93299f09861d9c9ad5a5c311c48ffffcf50cc2f992a2af07fc87a2f2fb05ec85aad4a702d482b6a6a901cc81ba96ff6aeebcf9e130c9bececf1d92bf95c909dbbfdcc308d3adbfb907fbaacdc902f18f959302d3e3c4c301ddbca6a50191cf9daf49e9b7b721c7999914918f8f0ac5f5d10696e0d502f094b97adc9370fbc364ccb921c493218e81148fa50992cb0192000501df019901000601df01df1eb3240b9306001a01df01cd010100000303040101010e0a18185e100602020e061b1901141a000b099d019529a109861da1b9d395e511c7a2cbc0a30cc598dac09907fdbea2a8ed05ed8bc3eae102d4bfb68dcf01cca686eec96b81d2ead730d29a81f91d97dcb4af09dd9ee6e508d4f493bf07fce1bcaf02f1d1b19502d4a0bee501dde483f30191e9ad9949f6d6d121cd9bdf1494ddb90ac7e7e70697eec302f0d6bf7af295718fe564debf21ca95218e811492f309949d068c9d0386df0194000601c401e91eb3240b9506001a01c401c701000505fa01bd02000b9929a509861dabf7cef6a911cdc7e2c6ff0cc9d7eafbed0880aca194d105ef97f697d502d5b9b5dc9b01ccefa09ddd6ba7feccc330e3d0e8cd1da296f1fb09e0dcfba908d881bbcb07ffcf99fb02f2d5e99902d59ab3a901deb3bf8f01929dcced4a91958521d9a0eb149bfa8d0acbcc93069a8a9f02f1dacb7b9e9971b8a96582cb21d699218e81149a8f0997c1068c9d0387eb0198000501c80137fd1eb3240b9907001a01c801bc010200000107008112ad02000b9f29ab09861dbbd4c8c78f11d6ffc591890cd0b6c3d5ab0884d19fb6a705f2aac1db8302d6f0b5928d01cddd86a4bb6be1c09fa530fde382cb1db1eecead09e5fa9a8f08dcd5b7dd0883f3e6ad02f49cbd9f02d6d1a28f01dfaad7f90192ebfcab4ab8f2d321eba8bd14a6e58b0ad1a2d5069db3e902f3a0dd7be09f71f58f65b8dd21e89f218e8114a4f9099cb7068c9d0389bd01a2000601b7019b1eb3240b9f06001a01b701ac01020000000ba729b309861dd0d0c0889711e3c9f39ec1088aad9d8def05f6c3a6b4eb02d8e4b4afa501ceefb982e36cae97e2fd31a0d0cff31dc6e3c9c509ecf6c39708e2f087f50889cfa1c502f6a5ada702d8c58b9701e0c9ceb1668a97ff44f49beb2283b2d512e5c1e309ec83fd04ee99c375000501b701b8a76680f52280a7218e8114b3b109a2ff068c9d038bd517000601b701c31eb3220ba706001a01b7019701000506d0010bab29b709861ddb8ebbe8db11e9ef8aa59d088d9b9bf9d305f8cfd8e1df02d9deb3fdf101cfb8d2b1f76cd4c3c4e931b287b6c71dd19e879109f0b4d7db08e5fdb081088cbcff9102f7a9e5ab02d9beffdb01e19989cd66aea7a3458cccdf228fb7e112ec94f709efc1e904eff5d76f000501ba01e4ab66a581228cab218e8114bacd09a6a3068c9d038ce117000601ba01d71eb3220bab06001a01ba018d01010000128902000bad29b909861de0adb9d8fd11ed81d5e8cb088ed29bafc505f9d5f1f89902da9bb3e59701cfdd9f89c16ce7d9b5df31bae2e9f11dd6bba5f709f293e1fd08e7c48487088df3edf702f7ec81ad02d9fbf9fd01e1c0e79b66c0aef54598e5992295baa712efbec109f1a0df04f0e3e102cecfb37cfaad66b7872292ad218e8114be9b09a7f5068c9d038da701d4e56fbb38e11eb3220bad01a0001901df011288010200001301020119120102161c012d050c0a15000501df01060c062b1409262e0c010a0b000b01ff01b329bf09861df08ab3a9e311f6b9b8b2d50892f799d19b05fce8bdbbc702dbd2b39b8901d0cb85909f6da19b88c131d4f583ef1de69382a909f7b180e308ec988099089298baa902f9b2d5b302dbb2e8e301e2b8808566f6c5eb45bdaec722a7c1f912f9bb9f09f6bdc104f3adff02dabfa97dbcb36fc59122a4b3218e8114c985018100070280018ef902000502800138ff1eb3220bb307001a028001f901010000040518260a5a0f02010b01380507040110000000100301010201220c1918190b0c0d020b102a00071a011a070318090f0e0a0c0903181814020101011213000a01bf010bbf29cb09861e8fc4a6cbaf1289a8fdc6e9089bc19694c706838dd4c2a302dec0b286ed01d2a6d19ddb6e949eae85328999b7eb1e85c2bb8d0a81ebbeaf08f5bff8bd089ae1d38d02fcbffdbf02dea0c6af01e4a6b1d9018fe48ef54686c1a322cbd19d138db4db0a80f78504f8c2bb02ddac8d7ec0bf6fc59122c8bf218e8114ded90d87f506cfcd03929d01e7956fbb39bb1eb3220bbf0b810a910983038101e701a5694d372321150f0b070503011311db010101b500250101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1409,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 222 0xfab0200051e018f02060403161a141702010108110e130f11000636010f87020100000f830800050601ff0100050601e10100050601dd0100053201d9021302140b1829050210171203010407011200066701cd0206070e061c78150231090f010c0f00055301bf0100050601bd0100050601b10100052301a9020d0404020104262f0302012f01011005030112050ea7020300000ea31e000506019b020100000e95020c183b061e011502010904010302020410050200000e83020100000dfd0201040715031810680d231c1103010e050dfb02033a00430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1409,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block65 (.nil))
      36 212 0x10ed0200050601dd0100050601c70100050601bb0100053601b502151021121b020219081018010c0510b31200051901a9020d1328210202011816040e0502020e0510a702030000109b1a0005060195020100001087020d0a3314040c2425040205010c0510851800052501ff0100050601e90100051f01e3020b100f0a301008300a06010601010e050fe1020300000fd91a00052c01d5020206135509200910080b00051601cf0212180e0a460218090208020201010e050200000fc71700050601c3020100000fbb02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block64 (.cons rankEight1155Head1297component_02Block63 (.nil)))
      33 242 0x12db0222040005018b01210c021602011a07030504020101140512d91200053301cf020f0d181602090f182d030d0602020101100502000012cb026e04031a071101181304011602240c01100512c90203000012bf3400050601af01000506019b01000506018f02010000128b0700054901fb0221034811020203150201090f05030b020103120502000011df0204010101181701181107062801140204100511dd021a0319220e0f0f3d030601020c0504000011c74400050601c30100050601b90100050601b50100050601ad01000506019f0201000011850218080e13070f212e02050e060c050217003f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block67 (.cons rankEight1155Head1297component_02Block66 (.nil)))
      33 260 0x12db021501060d192117021818020605100005300112d90200054601d102120b011a1812060d02090a2501100702100512cf02150818031701082302032f0a04040701100504000012cb020e0b0502150330182905021104040e0512c90203000012bf4700050601af01000506019b01000506019102010000128b0700054701fd020b111502011701082601072310070801100502000011df021703021701300413160318020f020204100511dd0208130902180f2001181a07100c0504000011c74200050601c30100050601b90100050601b50100050601ad01000506019f020100001185023a26150201071e080317011808010a0203011205021d003f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2317 0xd832b85098614aaf9a295d3099f949b95bd06e3d38bb1f1038ab1b3dcbf01ecd0ebead97bf9cae2c738abd0c48921e6fd8f9f0ba2a9dab50a84b590af09a6e2bd9903ac91dae5038cf694b30280f183a374e1f5ed56000501b501d9a58503000901b501c7daf903000601b501abe575c28927968320eff717c0b50e000701b501c7e902000601b5018f20e5210d8306001a01b50193010100000f9102000d852b87098614ae88fffbb509a0c9f4acbb06e4d8aad3e7038aedfc8ee901ecf597a2bf7c8ccf9ea138b4a4828f21ec95ce890ba4879a830a85faaff909a899abff03acd3bad3038db38ed5028198bce574f3ed8b5e000510b501def6b303000901ac01c8c8020006048b018ec1d375d48f279c8520eff717c4830f000701ac01c8af02000501ac01419920e5210d8507001901ac010f9002000602df019d2b9f098609b1cea2c0a306f197a1eaef0390c4e0eae101f0a9a0c0877df184ead9399c8dead722aabbc0810bb8e995ab0a98b9aaf109b9abddc703b2e8b8fb03938ec9ed0284f1eefd76cb83f34e000501b301a2c6db03000901b3019e8ea103000601b301c7fb77acd727e49d20eff717efab0e000701b301cef702000601b3019120e5200d9d06001a01b301f101010000010700810eed02000da12ba3098609b4b9d4ee9f06f3a1e0aedb0391bdf1cfb501f0f1f7afd37e978de28d39adb4e6e322b4ecbdd50bbca494c70a9bc3ea8509bc99bb9303b3ebf8d7039488beb101f2b8a5b776eef2af5c000501ac01ade9b703000901ac019fd8f503000501ac0190f3d777d0e327f0a120eff717f6c70f000801ac018301000601ac01a520e5200da106001a01ac01ec0100060cbb01a32ba5098609b5efae859d06f4a6ffd0d10391faba81df01f196a2e7b97eaa929de739b688a4e922ba84fcbf0bbe81d4950a9d8989cf09bdd0a9f903b4add8c50394c5b8d301f2dceee57780e9cd4e000501ad01b3bae503000901ad01a0be9f03000601ad0189c577e2e927f6a320eff717fa950e000701ad01d0c902000601ad01af20e5200da306001a01ad01e9010006079d01ad2baf098609bcfbebf89306f9c19bfa9f0394a9a3fdb101f2cbfbfeb77f89a8c8a939e1a9db8722d3ffb6d10bc6d5929b0aa4e3a7c109c4e2d3f703b6f6b7eb0396f69bfd0287adbb8d018ee1bfe342cfd0fb25cfd1cb57000805f30105a4b8f104000505f30191f6eb78bd872894ad20eff7188c9b0f000701c401d3a702000501c40142e120e5200dad07001a01c401dd010100002001020127021f13020102121e15030115000804b2010ecf02000db92bbb098609c5be83828706ffe0d7c5e3039794d6abad01f4a680cd9b7ffbc3aec53a959ecfab22f392afcd0bd1868fef0aae82e4fd3b000701ad0180f6ff03000701ad01cfb48d03000901ad018e81eb03000901ad01b8edfd0192f9ff01889ec95bb7b328b8b918a1ef14000701ad01d6cb02000b01ad01b901001a01ad01ce01000501ad01cd02000dbb2bbd098609c6f3dc99850780e5f6e7d90397d19eddd701f4caac858101808ec7ea9f3a9df28db122f8aaeeb70bd2e3cfbd0aafc884c73b000601a701bac2d6ed04000601a701afe9c3f704000901a70191ccf103000901a701b9afc701938fed0188b2eb5bb7b328bebb18a5bd14000701a701d701000a0889011f0dbb03001a01a701cc01000505ca01c102000dc52bc709860786809391a7039a8088d9a901f680859bff0180edde94e13ac993c3cf2392a5a8c90bdbb78dc30ab7a2a2b907e7aabeb503bd8bb69302cd8e94e701b0ec93895aeccbbf2fcb95a118a3c48f0cfd9d8906879ed103bbf7b90193fd93018998955bb7b328dcc518b7c372000701d801bee502000b01d801c501001a01d801c0010200002001031808280a0503010101032a09090301030401011600000016020828062a2d01010104020d0202021030000a08d9010dcd2bcf0986078a959098ff039bf2aaa2d101f791b2fb970181b9f083c93aebe1bbe723a787a3f10be2ad8bfb0abdb7a0e109dbd0c0d703bf92b5cb039ec5c09d01f8dcf3ab79f9b1c34a000501a401c490bd03001101a40194d4cb5bb7b328f4cd18c5fb0c000701a401c0ed02000b01a401cd01001a01a401b701010000000dd32bd50986078da4edfee1039da883b9cf01f7feb5a2c90181f2fdb6d73b85dbf5f923b6d0e0af0be7c5cae50ac286ffbf09dff58d8903c0d7d595039ffcaf8301f9cacfb57aaf979d50000501a701d3e6e303001201a70196955bb7b32986d318d0e50b000701a701c2b302000b01a701d301001a01a701b101000503e601ab02000dd92bdb09860790b4cbe4c3039edddcd0cd01f8ebb7c9fb0182ac8ae9e53b9fd6b08b23c69a9ced0becde89cf0ac6d6de9d09e499d9bb03c29cf4df03a1b39de901fab8abbf7ae4fcf74d000501a701e3bd8903001101a70195d7df5bb7b32998d918dbcf0c000701a701c3f902000b01a701d901001a01a701aa01000503d401a502000ddf2be109860793c4a9caa503a093b5e7cb01f9d8b9f1ad0182e5989cf33bb9d0ea9d23d5e3d9ab0bf1f6c8b90acba6bcfb09e8bea5ed03c3e294a903a2ea8ccf01fba687c97b9ae2d142cfd0fb23f393af5500110198019699a95bb7b329aadf18e6b90c0007019801c5bf0200090198011e0ddf03001a019801a401000503bc010df12bf3098601fc9fc0e7c3018490c0b69d3c87c098d32484c08ee50c81c084f70ad995d99509f5ac8b8303c8b1f38703a78ed98101fdef9be77cbc93df3e0005019501a296a103001101950197de875bb7b329e0f11986f70c0007019501ca910200090195011c0df103001a01950191010100000e8b02000df72bf909860184c9cde9ab3ca1bad2e5249489cba30c86d8c3e10adde5b7f309f9d0d7b503c9f792d103a8c5c7e701fedcf7f17cf1f9b9410005018f01b1ecc7030012018f019fd15bb7b329f2f71991e10b0007018f01cbd7020009018f011b0df703001a018f018a010200000e8702000dfb2bfd09863cb2e1cef1249ebac8f70c8a93c2fd0ae0eff78709fcbeb58103cafad2ad03a9bfbcab01ffa68acd7d95e7f542cfd0fb24bca68b1295dbf309c29ded04a9df8302cc9fb50198cbad5bb7b329fefb1998fd0d87f506c9cb03ccdb01e5c3789d36d320e51a0dfb0af70a910983038101e701a5694d372321150f0b07050301130e8601020192003b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block69 (.nil))
      28 2368 0x2301150338070301020219180203100410000000100b02130627090b0d28100a0302012300070ada01060ef8010000000ca32aa509861ff8b4e9ac951395868c80f308db82e2c69d06b1d7aed5d102f3d6a0ecdf01df80c6f4b974e7f4b0e7358ca9a1e91fede5c7bf0acfa1ed9509bab9a4cf08e298f6f90393bde1c502f688a7d301f28bbac35a000501b9014ae887f724d788ef08000901b9019edcd903000601b90192c56edfe924f5a320eff71693950e000701b901adc902000601b901af20e5220ca306001a01b901a701000607bb01ab2aad0986208d9ddad2cd13a1c58397fb08e0d9c7a29506b5ecabdda902f5c8c2b68701e091f4d3d175b4869fcf35aef79a812082c7c2e70ad697ebcd09c0cea2f708e7f4b2910395c4e0fd02f7fc90db01f3a9a0cb5600050997014b98e9df24eefd9708000901bb01a291f103000501bb0186e9fd6fa881258dab20eff716a1cd0f000701bb01afe102000601bb01d720e5220cab06001a01bb019901010000109302000caf2ab109862097d293a5e913a7e4bee3bf08e3c4f9d09106b7f6eaa19502f6c1d39adb01e0dacbc39d75da8f978335c09e968d208cf8c0bb0ad9d2eae909c3d8e28b08eae28fdd0396c8a0d902f8f6859f01f3f893cf6ef0e681640005109d01faf7ab03000901b801a3ecbd03000501b8018795d96fcc8d2599af20eff716a8e90f000701b801b0ed02000501b8013deb20e5220caf07001901b8011092020006099201bd2abf098620bc89d9c98b13bdd2cfabed08edbce9f18306bf9bc58ecf02f9e9cdfb8101e2d8fbc9e776dfaeb8f935fce6c8b720b1a3f8a10ae5e1a88b09cebdbf9108f4e297a7039a94bfdb02fca0dd8d01f68ca69d6feea8d35a000501b501a4e2f103000901b501a9e9c703000601b501aedb70cab725c3bd20eff716c28b0e000701b501b4d702000601b501b120e5220cbd06001a01b501fb01000506a401f502000cc12ac3098613c3f28af7b108f0a89c9eff06c1a683d2bb02fae2dedfd501e3a1d2b9b37785b7b0ad368e8dc4c320bbd4f5f50ae99ca7a709d1c7fea508f7cff4f3039b97ffb702fd9ad1d101f6db99a17092978f58000501da01b0dd8503000901da01abc49303000501da0188dab770eec325cfc120eff716c9a70f000701da01b5e302000601da01c520e5210cc106001a01da01f401020000060e092b19160101160812080a010514000503a2010d58280a02030d0802030a0b000b039401c72ac9098613cda1a4a8d708f4c9a7e3f906c4b5e1b89d02fc98b7f6d301e48ed4e0e577bec4e3bb36a887fed520cb9eb2b30aeeb4e69109d697dd8308fbf4c1a5039cdd9f8102fed1c0b701f7d1c5e770c7fce954000501b201c2d4a303000a01b2018c8502000601b2019c8171a4d525e1c720eff716d4910e000801b201b501000601b201e320e5210cc706001a01b201eb01010000000cc92acb098613d0b1828eb908f5ff80faf706c5bb80da9302fcd580a8fd01e4b38098cb77d1c99f9536b0dbbcdb20d0b6f19d0af092a5df09d7dcfccd08fdabb08b039d9efeef02ff8ebad901f7f8ffa970d9f4875b000501e301c8d1ad03000901e301aef9ab03000601e301b1ef71b6db25e7c920eff716d7df0e000701e301b7fb02000501e3013eed20e5210cc907001a01e301e7010100003016250804012b0503010b01010202020101120000000b0b0301190f0804032602171b150301102c000a09fb010ccd2acf098613d6d0bdd9fd08f8eab3a8f306c7c5bf9dff02fdce918dd101e4fbd7889777f7d296c936c282b8e720dae7eef10af3cda4fb09dae7bbe10980998dd7039ea2becb038088af9d01f8c7f2ad51000a01b601d4cbc103000901b601b0d3f703000501b60189ddcb71dae725f3cd20eff716defb0f000701b601b98702000601b6018120e5210ccd06001a01b601e101000505d601d902000cd32ad5098613dfffd78ba308fd8bbeeded06cad59d83e102ff83eaa4cf01e5e8d9afc978b0dfc9d736dbfcf2f920eab1abaf0af8e5e3e509dfb79abf0984bdda89039fe7de950381bf9e8301f9be9ef354000a01b301e6c2df03000901b301b39be903000601b3019f957290f92685d320eff716e9e50e000701b301bad902000601b3019f20e5210cd306001a01b301d801000602ed01d52ad7098613e38fb4f18508fec19884eb06cbdabca5d702ffc0b2d6f901e68d84e7af78c3e485b136e4d0b0ff20efc9ea990afac3a3b309e0fcba890985f4c8ef03a0a9be830381fc98a501f9e5d8b550000a01ba01ecbfe903000901ba01b4898f03000601ba01b58372a2ff268bd520eff716edb30e000701ba01bb9f02000601ba01a920e5210cd506001a01ba01d501010000010700810fcd02000cdb2add098613ecbecea2ab0982e2a3c9e506ceea9a8bb90380f68bedf701e6fa878ee178fcf1b8bf36fecaeb9120ff93a6d70affdbe29d09e5cc98e7098a9995a103a1eeddcd0383b3878b01fadc84fb5e000901b30125feb78704000901b301b6d18103000501b3018af6cd72d991269ddb20eff716f89d0f000701b301bcf102000601b301c720e5210cdb06001a01b301cc010005049e010ce52ae7098613fc8da39f950989eee1bcdb06d484b6b5870383a4f5e9c901e8afe0a5df79dc87e38137a9eca1af21998de0e90b88afa0a309eda6b6d90991abbf9f03a4b7bcf30385e3eab501fca1a4c551000a01b6019ca8b903000901b601baf3bf03000501b6018be3f373b3af26bbe520eff7178aa30f000701b601bfcf02000501b6013ff920e5210ce507001a01b601bd010100000fa102000cf92afb0986149baacd98e9099887dda2c706deb8ef88a3038882c9e0ed01eb9b92d3db7b9ab4b8853880af8deb21cd82d58d0b99d69caf09fcdaf2bd099fd0939b03a9c8fbbf038ac5b18901ffabe3d9018ee1bfe342cfd0fb26d88b9d67000901b501c3b8bb03000501b5018dbebf74e7eb26f7f920eff717aeaf0f000701b501c58b02000601b501dd20e5210cf906001a01b501a0010200000f9902000cff2b81098614a4d9e6ca8f099ca8e8e7c106e1c8ccee850389b8a2f7eb01ec8894fb8d7bd3c1eb93389aa9c7fd21dccc91cb0b9eeedb990a81aad19b09a3f4dfcd03ab8e9b89038bfc9fef0280a2909f74be87b142cfd0fb24ce82a91295dbf309c29ded05c680ad02cc9fb5018e8089759dfd2789ff20eff717b9990d87f506c9cb03c6dd01e5c3789d40fb20e5210cff0af70a910983038101e701a5694d372321150f0b07050301130f98010201b800350101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block70 (.nil))
      25 2158 0x11d102000bcf29d109861e9de7c3d8c91291f1a8cedf089fb3c180f10685fb8dc4f502dfe6c0aafb01d38aa6ccfd6ec8b8e5a332a0f6f3ed1e93e0f8db0a86cafdc908f9dcf6ab08a698c9bd02fdf4a7b902e28898bf01e592caef5b000601e601e884f322dc83cb13a881ab0a8eeeb504faee9d02cc9fb57efcb96edfe722f8cf20eff714fbc926000701e60196cd02000601e6018b1eb3220bcf06001a01e601d00102000004011809030c180b0d300d0204040101100000000f010304010e1e0c0f181917010c0805102a000b04ef01d129d309861ea381e0829712958186b4c108a0e99a97ef068780ace6eb02e0a388dda501d3aed284e36edbbda0fd32a9cab1f31e98f9b7c50a88a8bd9708fba295f508a7cfb8a302feb687a702e2c592e101e5ba84b156000501d30146f49dad22e280d513abaaf50a90cdab04fbdbc314000501d30192a76edfe722fed120eff714ff970e000701d301979302000601d301951eb3220bd106001a01d301cb01010000160101133f0902110a18020a050402021016000804ee01c302000bd529d709861eadb698d5b3129ba0c2808508a3d4ccc5eb06898aebaad702e19c99c1f901d3f7a8f4af6f81c698b132baf1adff1ea3aab5990a8be3bcb308feacd58908aabd95ef02ffb9c78302e3bf87a501e688f7b55a000601b8018ccea122edfae913b1fe890a948b9704fdb68f13000501b801be836edfe7238ad520eff71586b30e000701b801989f02000601b801a91eb3220bd506001a01b801c20100050dd5010bdb29dd09861ebd84edd29d12a4cfdbb1ab08a7f5d88ae5068c9ac990b902e2d1f2d8f701d4e4ab9be16fbad3cbbf32d4ebe8911eb2f3f1d70a90fbfb9d0982fcb3e708aee1e2a10380fee6cd02e4f5f68b01e6ffa3fb57000601e401b197cf22fff28713bbfae70a99a7f904fffe8102cc9fb57fffcd6edfe7239cdb20eff715919d26000701e50199f102000501e5013ac71eb3220bdb07001a01e501b501010000030101193e0a183b08051402510c040210000000130107151503121d0106081e1c010e28000a0bf8010be729e909861edca297cbf112b7ae8e93f708b0b7ef94d90692ba84dbfd02e5bda586f301d6beafeac570aceeb1db3388e0dcb51ed286ead30a9bacf8f1098c9bf1a308b7aafb85038489a5e102e7e3d3d701e8ebfd8757000501d20147faaaab23a3e0c313cff4a30aa3e1bd05858de514000501d2018182e16edfe723c0e720eff715a6f10f000701d2019d9502000601d201831eb3220be706001a01d2019b01010000110204191706070908110119151c0e1400070aa701118302000bf329f509861efbbfc1c5c512ca8cc0f6c308b8fa869ecd0698d9c0a7c102e8a8d7b4ef01d898b4b9a9719f8997f733bcd5d0d91ef199e3cf0aa5ddf6c50995bbaedf08bff493e9038793e4f502ead1b1a301ead8d6935b000601bc01c3bd8723c7ceff13e3eddf0aae9b81058a9dc913000601bc0185f56edfe723e4f320eff715bcc50e000701bc01a0b902000601bc01bf20e5220bf306001901bc01118202000501bc01f302000bfb29fd09861f90a8b2ebfd12d6cbb88dcb08bed0eafac5069ceebdaf9902ea9af8fe9701d9a9e298c171eb9b86df33dfa3c8f11f85fbdef70aacd3f4fd099bd0ad8708c5cfcf8103899ae4ad02ecc59aab01ebf6bc9b5a000501bc0148f49eef23dfc3a713f194870ab596d9058dd2e114000501bc0182ddad6edfe723fcfb20eff715cafd0f000701bc01a2d102000501bc013be720e5220bfb07001a01bc01f201000505ee01db02000c872a8909861fafc5dce5d112e9a9eaf09708c7938284b906a38df8fadd02ed86abac9301db83e6e7a572ddb5ecfb349398bd951fa58ed7f30ab784f2d109a4efeac308ce98e7e5038ca5a3c102efb2f7f701ede395a75a000601bd01bdb1cb2483b1e314858dc30abfd09d0592e2c513000501bd0183e0c16edfe724a18720eff715e0d10f000701bd01a5f502000601bd01a320e5220c8706001a01bd01da0102000001070081000c8d2a8f09861fbf94b1e2bb12f2d984a1bd08cbb48dc9b306a69dd6e0bf02eebc84c39101dbf0e98ed77396c3a08934ad92f7a71fb4d894b10abc9db1bb09a9bfc9a108d2bdb497038deac38b02f0e9e6dd01eed9c1ed61000601b901e1faf92495a981148f8aa10ac4ecff0595aab713000601b901a28b6edfe724b38d20eff715ebbb0e000701b901a7c702000601b901c120e5220c8d06001a01b901cf01010000000c912a9309861fc9c8eab5d712f8f8bfed8108ce9fbff7af06a8a895a4ab02efb595a7e501dcb9bffea373bccc97bd34beb9f3b31fbf8992850abfd8b0d709acca88b508d5ab91e3038eee82e702f1e3dba101efa8b4f15d000501bc0149faabed24a1a3951495ddb50ac8aaeb0597858314000501bc0184cde76edfe724bf9120eff715f2d70f000701bc01a8d302000601bc01d520e5220c9106001a01bc01c70101000010bd02000c972a9909861fd997bfb2c11382a7d99ea708d2c0cbbca906abb7f38a8d02f0eaeebee301dda6c2a5d573f5d9cacb34d8b4adc51fced2cec30ac4f0efc109b199e79308d9cfde950390b3a2b102f39aca8701f09ee1b760000601bc019ef59b24b39ab3149fda930acdc7cd0599ccf513000601bc018fb16edfe724d19720eff715fdc10e000701bc01aaa502000501bc013cf320e5220c9707001a01bc01bc0102000010af02000c9f2aa109861fee80b0d8f9138ee6d0b5af08d897b098a106afccf091e502f2dd90888b01deb7f084ed74c1ebb9b334fb82a5dd1fe3b4c9eb0acbe6edf909b7aee5bb08dfab99ad0392baa1e902f58eb38f01f1bcc7bf018ee1bfe34acfd78324cb8edb1295dbf309c29ded059d828d02cc9fb50185e6e96edfe724e99f20eff7168bf90d87f506c9cb03acbd01e5c3789d3d9b20e5220c9f0af70a910983038101e701a5694d372321150f0b070503011310ae010201bf002f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block71 (.nil))
      24 2044 0x502071418121603021a191008010e0f0008058101eb02000b93299509861d81d4f1f8a511b499aae1e30cb7c8f9fcd907f4e8cdcfad05e6dde3cba102d1cdc4c58f01cac88fc3896a8db2e697309daeaeb91cf8829bef09d2d689a508cbbfc2ff07fbaacdc902eebfebd502d3e3c4c301dbf38db363fa91dd43faa7a721a8db9f12c4a1ff09dacee104e19fa902d2f2c979ecd56edfe721c49320eff7148fa5018b000801c0019901000601c001df1eb3230b9306001a01c001ea0102000012e502000b95299709861d86ef8ea1f311b7a988c7c50cb9e6bcfc9f07f69ea6e6ab05e7e382ed9702d28a8cf7b901caecbafaef6aa0b7a1f130a681ecbf1cfd9adad909d4b3c8f308cd84e2c907fce1bcaf02ef81cbc302d4a0bee501dc9ac6f5648c88fb4486bfe121aed8a912c7cbc909dcadd704e28ccf02d3afaf7a82c36edfe721ca9520eff71492f30191000701e90186df02000601e901e91eb3230b9506001a01e901e401020000150101010111053710021726010605011000000007021501335a0915151215070526000d06dc0199299b09861d91a3c6f58f11bdc8c493890cbea1c2fbab07f989d994a705e9edc1b18302d3839ddc8d01cbb591eabb6ac6c099a530b7a8e8cb1d87cbd8ad09d7eec88f08d08fa1dd07ffcf99fb02f0858b9f02d59ab3a901dce9b9f964aff7b7449ef0d521bad2bd12ce9edd09dfebc304e3e79b02d4a8fb7aae9f6edfe721d69920eff7149a8f0187000701d80187eb02000501d80137fd1eb3230b9907001a01d801050cd401170309011417040118180e08190102171011000704ef0112c902000b9f29a109861da0f29bf1f911c6f7ddc4af0cc4fa8bf9fd07fdaae4d9a105ecfd9f96e502d4b8f6f38b01cca29491ed6affcdccb330d1a3a2dd1d979594eb09dd8786f908d4df80bb0883f3e6ad02f1caaae902d6d1a28f01dddfe6bf64e5dd9144c3ba8321ccc9db12d89bbb09e588a504e6af8d02d5dfad7aefe96edfe721e89f20eff714a4f9018c000701c10189bd02000601c1019b1eb3230b9f06001a01c101c8010203000601c101000ba729a909861db5db8d98b111d3b6d4dbb70ccdf097f895088381c9b59905f1929c9ebd02d6ab98bcb301cdb3c1f1856bcbdfbb9b30f3f19af51dabf7909309e3fd85b108daf3fee30889cfa1c502f3d1aaa102d8c58b9701defdccc765adba8944f49beb21e4be8312e5c1e309ec83fd04e9e4a502d7d2c57bc7a16edfe72280a720eff714b3b10189000701c4018bd502000601c401c31eb3230ba706001a01c401b3010100000107008112a902000bab29ad09861dc08fc5ebcd11d9d690a6fb0cd2ab9df7a10885ecfbe39505f39cdae2a902d7a4a9a18701cdfc98e0d16bf1e8b2cf31859897811db6a88de709e7b884cd08ddfebdf7088cbcff9102f4d4e9fd02d9beffdb01dfccbfcb65d1a8c5458cccdf21f0b89712ec94f709efc1e904ebbef102d8cc917bf2fd6edfe7228cab20eff714bacd0195000701f9018ce102000601f901d71eb3230bab06001a01f901a80102000002170a0f170b050202020219250402020301120000000404172f02182b08130101012700080693012103300a17023c010c07030101010e0f000b05fd01ad29af09861dc5a9e2959b11dce5ee8cdd0887a2d4fa9305f4a1fa849f02d7e0f1d3b101cea0c498b76c84eceea9318debd5871dbbc0ccd109e995c49b08dfc3ddc1088df3edf702f596c9eb02d9fbf9fd01dff3f98d65e39fe34598e59921f6b5a112efbec109f1a0df04ecac9702d988f77c88eb6edfe72292ad20eff714be9b0181000701ba018da702000601ba01e11eb3220bad06001a01ba01a301010000129502000bb329b509861dd4f8b7928511e69587be83088bc3e0bf8d05f7b1d7ea8102d996caeaaf01cf8dc6bfe96cbdfaa1b731a7e68f991dcb8a898f09eeae838508e493bc9f089298baa902f6dbe9b502dbb2e8e301e0eaa5d3669985bd45bdaec72288acbf12f9bb9f09f6bdc104eef48902dabfa97ccab56edfe722a4b320eff714c985018b000701bb018ef901e5c36fbb38ff1eb3220bb30e001901bb01129402000501bb01f702000bbf29c109861df495e18bd911f8f3baa0cf089485f7c98105fdd193b5c502dc81fd98ab01d0e7cb8ecd6db09587d331dbdb83bd1dea9d828b09f8df80d908edb2f9db089ae1d38d02f9e6a8c902dea0c6af01e2d6fedf5a000601bb0186c1a322ac9afb138db4db0a80f78504f483ed02ddac8d7dcdc96edfe722c8bf20eff714ded926000701bb01929d02000601bb01bb1eb3220bbf06001a01bb01f60102000011df02000bc929cb09861e8e98eedbdf1288c28f9db9089b92b5bbf70682ebafdf9302deb0e793fd01d29da4a5cb6e8fabb2953286fcb9db1e8497bc9d0a81b2bedf08f58d97cd08a1f3fd8b02fcaf87ef02e0d1a9d901e49c9ea960000601ce01c3bbc522ca8cad139e84cd0a89d1d304f8a6ab02dfdc8b7ebaef6edfe722e6c920eff714f0df26000701ce0194fb02000601ce01ed1eb3220bc906001a01ce01de010200001404161702140419080b110d0c12000a01bf010bcb29cd09861e93b38b85ad128bd1ed839b089cc88ed2f50683f0cf818902deedafc6a701d2c1cfddb16ea2afedef328fcff7e11e89affb870a838ffead08f6d2b79708a3aaebf102fcf0e7dd02e18ea3fb01e4c3d7eb018ee1bfe346cfd3ff22d089b713a1ae970a8bb0c904f993d102e098f17ed0dd6edfe722eccb20eff714f4ad0d87f506c9cb0395c101e5c3789d39f71eb3220bcb0af70a910983038101e701a5694d372321150f0b070503011311d9010101b500270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0xfa302000506019b010005060195020100000f0600067301f30100050601ed0100050601eb0100050601df0100051d01d1020a080202122128011f0c1c090c050ecf020300000ecf1800050601c30100052601b9020101010201020800050101015c1849011406012430010b0118050200000eb31400050601ad0100050601a501000506019301000506018d020100000e8902010900430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block73 (.nil))
      36 176 0x10f50200050601dd0100050601d10100050601cb0100050601bf0100050601b10100051a01a90234041001151706310d09020d00062c01109b0201000010950800050601fd0100050601f70100051a01ed021c060216021e0f01094415010c0f00051e01e90100051e01e302050119111f541d070e1214090703010110050200000fdb1900050601d7020100000fcf02191b090122040903050444080c050fcd020300000fbf02012000450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block74 (.nil))
      36 349 0x13a30200053e01f9020304140502180e065816040931150301100512f71600051d01ed021403030f0917011816010118170310030301120512eb1800053501e70100054e01dd020a29070e045a211b2301010c0c0502000012cb02030103010217011118631408240e1007100512c92a00051901b7021b011608050c19171916150203010e0512b50203000012ab0201000012a702060c3331010129070e03040201010e0512a5020909031b17131a0102310c0105070e0504000012974900050601f90100050601e10100052501dd0226041e1304012907061211050212020101010101140511db1a00053501d30100053501cf02020306191101331b06100f0901021000063501c5020f1b020417121e210907020411020e0511c30203000011b902010000119d02100615072f01300b0d0d040601010e050200001185020a080401260207320118040e120b01011005118302034d00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1399,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xfa302000506019b010005060195020100000f060006018801f30100051d01ef0225190625020101141d1601020c050eed1200052901eb0100050601df0100052301d1020c0301020101171009185c1c290a0e06010112050ecf020300000ecf1e00050601c30100052401b90215040403230d04141102010101012e0201090307020416050200000eb31f00050601ad0100050601a701000506019301000506018d020100000e8902010900430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1399,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block76 (.nil))
      36 203 0x10f50200050601dd0100052101d30220111b01072506191206140101010101100510d10203000010cb1c00050601bf0100050601b10100051d01a9020303041b17010a0e01901709010d030e05020000109b0201000010951e00050601fd0100050601f70100051e01ed021c1808101f0901020202011818090f1100071e01eb0100051e01e50212070303310c0b010f3207070208070110050200000fdb1900050601d7020100000fcf020202351a6b0c0104101c14050c050fcd020300000fbf02012000450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block77 (.nil))
      36 362 0x13a30200054001f902040113110c01160260120501300213020101120512f71800051d01ed023b0c130518012b0202010b0704021a140201120512eb1800053701e70100055001dd021101060a0c021829073801010b010201100502000012cd02070212130a0177121d23070104040e0512c92c00051901b7020706181305162b071810020303010e0512b50203000012ab0201000012a7020304320d0c0d040601151a1108010e0512a50204031f11071602181722040401030103100504000012974b00050601f90100050601e10100052301dd020b07070a0e16020d010a080f192c02010101120511db1800053b01d30100053b01cf020b0318020b0201083045020118310e1100053f01c50219011a0b0a032906160316020904030101040102140511c30203000011b902010000119f020203040718180e03050278150318090d02011205020000118502310a0729031812050311010103010e05118302035500450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1856 0xeff02000dad2b9d098609adae9bfab906ee88a5c8dd038f8fb3fe9301efbcb8e5a57db885aefb398299db95229af5e9f30bb3d1f8d10a93eadcc309c4e2d3f703b1a3c9c10396f69bfd0283fbdfa74f000a01b00191d6e103000901b001a4b8f103000501b0019086c178bd872894ad20b9e5188c9b0f000701b001b8cd02000b01b001ad01001a01b001fe010200000ef102000db92ba9098609b5e2afd09506f49dbcc3a90391f68ff08701f193d6a9d17ea8e489cf39b5b9908122b9d5bce70bbdf1e9cd0a9cfafcf709cdabecdb03b4a8fefd0399e3f9c90285e5b2cb018cf6b1a941e1f4f125b3879d61000801dc0105a998ed04000601dc0187fd79a9ab28b8b920b9e518a1ef0e000701d901bbd902000901d901200db903001a01d901f001020000160d0a0f181101061701181701020a0d15000601d90101040a0125181502011818060f0201011211000b01d501bb2bab098609b795ddc98f06f5a180ad8b0392b1f4c38501f1b7c5f5837ebbc998dd39bdfeae9322bee5b5a50bbfccbcb70a9ebdd7d509cee2dbc103b4e9f2c7039aa0f3eb01f693df8d77919f9f4e000501d501958dcb03001101d501919dc75bb7b328bebb18a5bd0c000701d501bc9b02000b01d501bb01001a01d501ed01010000110a04043118170c19090201090a0514000503810110030b12460101092204060b03060e000c038101c52bb5098609be96c3a5f106fab2d3bdf50394dcebe1fb01f2eaf3edfd7f99c2e4a339e8d8c4ed22d8b58fdb0bc891dac90aa68b9dab09d5f585bf03b7aeb4b9039cd1d79501f7cacdf377e9dfe14e000501ac01af9db503001201ac0189b95bb7b328dcc518b7c30b000701ac01bee502000b01ac01c501001a01ac01e10100050ac301d902000dcd2bbd098609c3e3fb89d906fec0e2e4fd0396cbfeadf301f3fab29bc57fe4d7a0db3a8aedbdb522ecf4f1d30bcefca5f10aac9688a309dbd0c0d703b9b282e1039ec5c09d01f8dcf3ab78b0c6c952000501d001c490bd03001101d00192dfe15bb7b328f4cd18c5fb0c000701d001c0ed02000901d0011f0dcd03001a01d001d801020000140102020c0d161a1318180515020101100000000a070502031518290117011e18010e28000a0a87010dd32bc309860781cbaea2a30397ffaca6ed01f4e680fddb01809d86ce853aa4bd97eb22fca4db8d0bd48c9eaf0ab0de98bd09dff58d8903baf4ddbf039ffcaf8301f9cacfb578e5d3d74a000501ab01d3e6e303001201ab01a0bf5bb7b32986d318d0e50b000701ab01c2b302000b01ab01d301001a01ab01d101010000010700810ecb02000dd92bc909860784d5f9dfc90399b2da9fe701f5d1cfdff10180d5b5fbaf3abe8cf2a1238bd4c4c70bd99c96ed0ab5a6a8d709e499d9bb03bcb7b89d03a1b39de901fab8abbf799ae0e557000501a401e3bd8903001101a40193e19d5bb7b32998d918dbcf0c000701a401c3f902000b01a401d901001a01a401ca01000507b1010ddf2bcf09860787e0c59cef039ae68898e101f6bd9ec28701818de5a8d93ad7dcccd7239b84ae810bdeac8fab0ab9eeb8f109e8bea5ed03bdfa92fb03a2ea8ccf01fba687c979cfedf341e1f4f123f393af520011019e0194a1fb5bb7b329aadf18e6b90c0007019e01c5bf020009019e011e0ddf03001a019e01c3010006019e01f12be10986039f809283cf01f9808ae8c90182b6f3b0d73ba4cbdbf923c993eaaf0beddbf8e50ac7c6e9bf09f5ac8b8303c2c2a39503a78ed98101fdef9be77aef959d430005019e01a296a1030011019e0195e4955bb7b329e0f11986f70c0007019e01ca9102000b019e01f101001a019e01af010006019e01f72be7098603a0b3bffcc901f9ebd9cadf0182efa2de813bbe9bb6af23d8c3d3e90bf2ebf1a30acc8ef9d909f9d0d7b503c484fdf303a8c5c7e701fedcf7f17ba4a2ab430005019e01b1ecc7030012019e01a4f35bb7b329f2f71991e10b0007019e01cbd702000b019e01f701001a019e01a9010006019e01fb2beb098603a1ab89a2c501fab3b8e1c3018394ecfc9d3bcfa5f2d323e2e3c4e50bf6a196f70acf94af9509fcbeb58103c586e58703a9bfbcab01ffa68acd7bc7d5df430005019e01bca68b030012019e01d0875bb7b329fefb1998fd0b0007019e01ccdb02000b019e01fb01001a019e01a501010000000dfd2bed098603a1e6edf5c301fad7a8acf50183a7d28bab3bd7eb90e523e7f3bda30bf7fbe9e10ad0d789f309fdf5a3e703c5c7d8d103a9fcb6cd01ffcad3fb7bd9afb94a0005019501c1c2ed03001101950196e5d15bb7b32a84fd199ccb0c0007019501cd9d0200090195011d0dfd03001a019501a3010100000e9702000e892bf90986018498b0e5ff3c8b8ac5d12486d390970c829bdadd0ad9e7aaa70a86bebccb03c8cd8e8d03acea94990281a68c8f7cc3c9d541e1f4f124e0efb911f7e5d909b2c7c704a2cf8902c7fc9f0197e78d5bb7b32aa98919b29f0d87f506bee103d0a901e2c976d735f920af1b0e890ae50a910983038101e701a5694d372321150f0b07050301130e960102019800310101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block79 (.nil))
      31 2472 0x109d02000cc12ab109862090f0b2def513a3dd84ec9308e1d8eaf6fd06b6c9d6f9b102f5f2f8fcff01e0abaefe9975c1b0ff8735b4feffc9208698ffdf0ad7b2fff509c1d8b8ef08f7cff4f30395f2e8a502fd9ad1d101f3c4f1e36ed9bfad5f00050ebb01f39502000a0ebb01a2deb903000501bb0186f9a570eec325cfc120b9e516c9a70f000701bb01b5e302000601bb01c520af220cc106001a01bb019c010005038c019302000cc72ab7098620a0a5ac91b313acfce7a48508e5f2f4e1eb06b9d4a2b6d702f7a6a6f5f901e196fde0af75f9e0acb135ceced9ff2095c8e9990adcc2f8b309c6a0c98908fbf4c1a50397b5c38302fed1c0b701f4b9dbb56f8eccbb5e000501d10184eee903000901d101a5a28f03000601d101ba8371a4d525e1c720b9e516d4910e000801d101b501000601d101e320af220cc706001a01d101920102000007011120260702131d01040f02040e14000711b101108f02000cc92ab9098620a5b6ffa29d13b087b2e1ab08e7a6a2dae506bad7e6a0b902f7e28bc8f701e1baedabe1768cc5bbbf35d793f891209ad8e1d70ade9dcb9d09c7e3a3e708fdabb08b0397f6b6cd02ff8ebad901f4e0d3fb6fa0a6955f000501bc018ae28703000901bc01a68e8103000601bc01cfcd71b6db25e7c920b9e516d7df0e000701bc01b7fb02000501bc013eed20af220cc907001a01bc01050fcc01108902000ccd2abd098620afdaa5c3f113b69cc9dbf708ea8cfeccd906bcdeedf3fd02f8d9d4eef301e282ccc2c576b28fd9db35e89eb4b520a4f8d2d30ae1d2f0f109cae8d9a30980998dd70398f89de1038088af9d01f5aec5875b000a01b60196c8c303000901b601a7e5e503000501b60187fae171dae725f3cd20b9e516defb0f000701b601b98702000601b6018120af220ccd06001901b601108802000505d201ff02000cd32ac3098613bfbcac93e908eea788b7c706bfe9b9b1a302fa8d82e7ed01e2ee9ba4db76eabf87853681ee8eeb20b4a8bc8d0ae6e2e9af09cfb0e9bd0984bdda89039abaf8bf0381bf9e8301f6a3aed954000a01b301a8a29d03000901b301aaa9bb03000601b301bbbf7290f92685d320b9e516e9e50e000701b301bad902000601b3019f20af210cd306001a01b301fe01020000000cd52ac5098613c2c6f7d18f08efdab6b0c106c0ecfd9b8502fac8e7baeb01e3928af08d76fda49693368ab3acfd20b9b8b4cb0ae8bdbc9909d0f3c49b0985f4c8ef039afbec890381fc98a501f6caa79f57000a01b301ae95bb03000901b301ab95ad03000501b30188d18972a2ff268bd520b9e516edb30f000701b301bb9f02000601b301a920af210cd506001a01b301fb01000508c0010cdb2acb098613cbe6da898108f3f4c09baf06c3f7c8d8ab02fbfc95b3e501e3fdd9d2a377b5d3c3bd36a48387b320c8e89e850aedcdb4d709d5bbd4b5098a9995a1039cbec6e70383b3878b01f7bf90f151000a01b601bfef9503000901b601add98303000601b60191e772d991269ddb20b9e516f89d0e000701b601bcf102000601b601c720af210cdb06001a01b601f101000508bf01e302000ce52ad5098613db9bd3bbbf08faf5a5f89106c9899be99502fea78cd2db01e5b187cb9d7893cd8f8336cedd9e8d20e2b7f8bb0af692d2e909dd899a8b0991abbf9f039f8388d90385e3eab501f981ebcf54000901b60125ddafab04000901b601b1f4bd03000501b60189fdd973b3af26bbe520b9e5178aa30f000701b601bfcf02000501b6013ff920af210ce507001a01b601e201000501b601c502000cf92ae9098613fa85c6a0bb0988f6f1b1d506d3acc28ae90382fcfb90c701e897e3bd9179cfc0a68f37a491cbc12195d7ada70b879d8f8d09eca4a5b7099fd0939b03a48c8cbd038ac5b18901fc87a18b54000a01b60198afd703000901b601baabb103000501b6018bd5bd74e7eb26f7f920b9e517aeaf0f000701b601c58b02000601b601dd20af210cf906001a01b601c401000501b601bd02000cff2aef09861483a5a8d8ad098d90fb9cc306d6b78dc88f0384b0a989c101e983b29fa77a87efd3b937bde1a5f721a58796e10b8cad87cb09f0ecb5d109a3f4dfcd03a5cee79b038bfc9fef01fcfc8add018cf6b1a941e1f4f126aa89b161000901b501bcef8703000601b501969b759dfd2789ff20b9e517b9990e000701b501c6dd02000501b50140fb20af210cff07001a01b501bc010200000fb702000d832af309861489babfd2f9098ff7d78eb706d8be959bd30385a7f2afbd01e9cb91b68b7aadb9f1d537ceebe29b21afa787dd0b8fe2ad9f09f3f1eb8d09a6e2bd9903a6d0ceaf038cf694b301fdc9fbe973a1cfc75e000501b6019ced8f03000901b601bec6eb03000601b601c1af75c28927968320b9e517c0b50e000701b601c7e902000601b6018f20af210d8306001a01b601b6010203000704c7010d852af50986148cc58b909f0991ab8587b106d9c1d985b50385e3d782bb01e9ef8181bd7ac09f80e337d7b180ad21b4b7809b0b91bd808909f5b4c5eb09a899abff03a791c1f9038db38ed501fdf0f4af73b3a9a155000501b201a2b59903000901b201bfb2dd03000501b2018cd6f975d48f279c8520b9e517c4830f000701b201c8af02000501b201419920af210d8507001a01b201b301000504c9010d9d2b8d098614b1c494efe709a293acb2e906e5ec86facd038bb18ee6a301ed9dbc8a957ca1dcb68b38bdefea8521f1f6a6830ba5fce2810a87d586d309b9abddc703ad9cacf103938ec9ed0281c49af77587ddd955000501b501e5969103000901b5019e8ea103000501b5018ed9f177acd727e49d20b9e517efab0f000701b501cef702000601b5019120af210d9d06001a01b50193010100000f8f02000da12b91098614b7d9abeab309a4fa88a4dd06e7f38ece91038ca8d88c9f01ede59ba0f97cc7a6d4a738cefaa6a921fc9696ff0ba9b287d50a8adabc8f09bc99bb9303ae9e9485039488beb101f2b8a5b775ab918d5e000501e201f0a6a503000901e2019fd8f503000601e201858577d0e327f0a120b9e517f6c70e000801e2018301000601e201a520af210da106001a01e2018e010200001d040d380f0d350d08010a00000010030103170215032b02020105131305150101021428000701bd01010700810000000da32b93098614bae3f7a7d909a6adb69dd706e8f6d2b7f3038ce4bcdf9d01ee898aecab7cda8be3b538d7bfc4bb2281a68fbd0bab8cdabf0a8c9d96ed09bdd0a9f903aedf87cf0394c5b8d301f2dceee575bceae741e1f4f124f5eeaf11f7e5d909b2c7c705a0be9f02c7fc9f018f9acf77e2e927f6a320b9e517fa950d87f506bee103d0c901e2c976d742af20af210da30ae50a910983038101e701a5694d372321150f0b07050301130f8b010101b600350101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block80 (.nil))
      33 2586 0x11fd02000bd129c109861df19483b0c511f78c8283c308939cde81cd05fd8480d6c102dbdef4d5ef01d0d2c680a96da592b0f731d6d9e7d91de79ca4cf09f7dee1c508ecc0dfdf08a7cfb8a302f9c09ff502e2c592e101e2c093935b000501bf0146f49dad22a8dfff13abaaf50a90cdab04f3c4c914000501bf01c0f56da9b522fed120b9e514ff970e000701bf01979302000601bf019520af220bd106001a01bf01fc01000802fa0111f302000bd529c509861dfbb7a9d29911fda198fe8f089683b9f3c105ff8b88aa8502dcd6bdfbeb01d19aa5978d6dcadccf9331e7e4a3fd1df1bc95cb09fb94879908efc6959b08aabd95ef02fac2878902e3bf87a501e38e849f5b000601bb018ccea122b4c6bb13b1fe890a948b9704f59cad02c7fc9f7dec896da9b5238ad520b9e51586b326000701bb01989f02000601bb01a920af220bd506001a01bb01f2010005068201e502000bdb29cb09861e8aeca384d71286c0fbb681089a9dc3deaf068295d3e7ab02de89ebf4e501d285f3f9a36e838bfcbd3281b3feb31e80ebff850a80a3ffd708f48ea5b508aee1e2a102fc84e1e702e4f5f68b01e482edf15a000601bc01b197cf22c6a09513bbfae70a99a7f904f7e08302c7fc9f7eace76da9b5239cdb20b9e515919d26000701bc0199f102000501bc013ac720af220bdb07001a01bc01e401000908f8010be729d709861ea9d695e9d3129980c0a5e508a2d1d7b48b0688aaeae1f702e0f0c7e6d901d3dd91bdcf6ef3ead79132b4d3b39f1e9fcbd1f90a8ac3f0d308fd9ec5e908b7aafb8502ff8a97a302e7e3d3d701e5ecc19557000501b80147faaaab22e9d3c913cff4a30aa3e1bd04fce7af02c7fc9f7faea36da9b523c0e720b9e515a6f127000701b9019d9502000601b9018320af220be706001a01b901c901010000000bf329e309861ec8c088cecf12abc08595c908ab85eb89e7068ec081dcc302e3d7a3d8cd01d5b4af81fb6fe4c9b1e532e7f2e88b1ebeaba4ed0a94e3e1cf0986aee69d08bff493e903828fccdf02ead1b1a301e7d694b95d000601d201c3bd87238d86fd07000901d20181eedb03000501d20180afdf6da9b523e4f320b9e515bcc50f000701d201a0b902000601d201bf20af220bf306001a01d201af01010000110e03260c06290118150b0f01010e140007098601119f02000bfb29eb09861edd86d591f712b7eab38ae108b0d3a2edcf0692ce9183cb02e5c6b6a4c501d6c3edafc370afddee9d338a87e0d31ed2eb86e50a9bceacf7098cb9d19508c5cfcf810384939b8702ecc59aab01e8f1f6d1018cf6b1a948f49eef23a4d3f568000901bb01859ea303000501bb018186876da9b523fcfb20b9e515cafd0f000701bb01a2d102000501bb013be720af220bfb07001a01bb019e01020000118702000c8729f709861efbf0c7f6f312caa9f7fac508b987b6c3ab0698e3a7fe9702e8ad9296b901d89b8af3ef71a0bcc8f133bda795bf1ef1cad9d90aa5ee9df30995c9f1c908ce98e7e5038798d0c302efb2f7f701eadbc9f56ad895fb64000501bb01c887a903000901bb018aa5cf03000601bb0187c36da9b524a18720b9e515e0d10e000701bb01a5f502000601bb01a320af220c8706001901bb01118602000501bb01fb02000c8d29fd09861f8ba5c1a9b112d3c9dab2b708bda1c0ae99069bedf3bbbd02e9e0c08fb301d986d9d68571d8ebf69b33d6f6eff51f80fac3930aaafe96b1099a9281e308d2bdb4970388dbaba102f0e9e6dd01ebd0b3c76b8da3895e000501bb01d9e18303000901bb018ce9a503000601bb01c8a16da9b524b38d20b9e515ebbb0e000701bb01a7c702000601bb01c120af220c8d06001a01bb01fa010005068f01f302000c912a8109861f95c8e7cb8512d9def1ad8308c0889ca08d069df4fb8f8102ead889b5af01d9ceb8ece971feb694b733e881ac991f8b9ab48f0aaeb3bc85099d97b79f08d5ab91e30389dd92b502f1e3dba101ec9ea4d36bb0d6bd5e000501bc01e5c7bf03000901bc018ec18903000501bc0182f3b56dbdb324bf9120b9e515f2d70f000701bc01a8d302000601bc01d520af220c9106001a01bc01f2010203000601bc01000c972a8709861fa4fde0fdc312e2fed3e4f508c4a2a68afb06a0ffc6cca702ec8bb7aea901daba87ceff72b6e5c1e13481d186cf1f9aca9dc90ab3c3b4c309a1dfc7b908d9cfde95038b9fed9302f39aca8701ed938ea56be5e3cb41e1f4f123f7a19964000901bf019184df03000501bf0183b4936df3c524d19720b9e515fdc10f000701bf01aaa502000501bf013cf320af220c9707001a01bf01e7010100000107008110d902000c9f2a8f09861fb9c4adc0eb12efa981da8d08c9efddeee306a58dd5f3af02edfac9faa101dbc9c5fcc77381f9fe9934a3e5ff971faf89ffc10abaadffeb09a7eab2b108dfab99ad038da3bbbb02f58eb38f01eeaef0bd6caccab368000501d9018eee9103000901d90194b4a703000601d9018abb6ebbdd24e99f20b9e5168bf90e000701d901acbd02000601d9019b20af220c9f06001a01d901d8010200003c070203100830110202030513130401120301010101161c000804c601d102000ca32a9309861fc3e7d3e2bf12f5be98d4d908ccd6b9e0d706a794ddc6f302eef293a09d01dc91a593ab73a7c49cb534b4f0bbbb1fb9a9f0bd0abde3a5bf09aaefe7ed08e298f6f9038ea5a2cf02f688a7d301eefce1c96ccffde75e000501bb019ad4cd03000901bb01968c8b03000501bb0184b5cf6edfe924f5a320b9e51693950f000701bb01adc902000601bb01af20af220ca306001a01bb01d00102000010c302000cab2a9b09861fd8aea0a5e71381e8c6c9f108d2a3f1c4bf06aba2ecedfb02f0e1a5ec9501dda0e3c0f373f2d8d8ed34d785b4831fcde9d2b50ac4cdf0e709b0fad2e508e7f4b2910390a8f0f702f7fc90db01f098c3e16d96e4cf64000501b801b2a1c503000901b80199bbd303000601b8018bf76fa881258dab20b9e516a1cd0e000701b801afe102000601b801d720af220cab06001a01b801c2010005038b010caf2a9f09861fe2d1c6c7bb1387fdddc4bd08d58acdb6b306ada9f4c1bf02f1d8ef929101dde8c2d7d77498a2f78934e88ff0a71fd889c3b10ac88396bb09b48088a108eae28fdd0391aad88b02f8f6859f01f0e6b4ed6dba98835b000501d301be888103000901d3019b93b703000501d30185b78b6fcc8d2599af20b9e516a8e90f000701d301b0ed02000501d3013deb20af220caf07001a01d301bb010100001303022f010612132210030f070101011016000701c00110a302000cbd2aad09862086cd8cbda1139dc7edf1c708def28f858906b4c2cfa5ed02f4fbafd78301dfe3cfe7b5759be6e0eb35a3f4c3a51ffbf98ee30ad3fddaa109bed383b308f4e297a70394f1819102fca0dd8d01f2f780d76eb68bf941e1f4f124e7aed311f7e5d909b2c7c705a186d502c7fc9f0186ce9170cab725c3bd20b9e516c28b0d87f506bee103b4d701e2c976d73eb120af220cbd0ae50a910983038101e701a5694d372321150f0b070503011310a2010201b9003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block81 (.nil))
      23 2199 0x61817040118380a050c0a040c0d000b01ed0193298309861cd1f0f2a6ef1197c3de97a90ca38be7ec8b07e7e4cddc8705dd96ca87e302cda1c4c9ad01c7fac2df9b68ded3dcc52fcdf7c1ab1cc8ae8dcd09c2e4d9ef08bdace2fd07fbaacdc902e9e4a0ff02d3e3c4c301d988fa9962d5c39743faa7a720f1ebdd12c4a1ff09dacee104d9b3fb02d2f2c978a3ff6da9b521c49320b9e5148fa50187000801ed019901000601ed01df1eb3230b9306001a01ed01a1010100000f080216022019010d0117190d0404010201120000001a0603010b081b022a0105300e070103102c000b01eb0195298509861cd782c5b7d9119acea9d4cf0ca5a5d4cedd07e997fbd58105de9a8df1c502cddda99cab01c89eb2aacd68f1b8ebd32fd6bcdfbd1ccdbe868b09c4bfacd908beefbddb07fce1bcaf02eaa594c902d4a0bee501d9aff2df62e79cf14486bfe120f7defb12c7cbc909dcadd704da9fed02d3afaf78b9c96da9b521ca9520b9e51492f30187000701eb0186df02000601eb01e91eb3230b9506001a01eb019b01010000130110051a1d2b05180c010204060e000000090701030118160230130302181203010102122a000b06980199298909861ce1a5ebd9ad11a0e3c0cf9b0ca9d9ae948107ebfed7c6f505e0a195c58902ced4f2c2a701c8e691c1b169978389ef2fe7c79be11cd7ddf78709c7f4d2ad08c1f4f39707ffcf99fb02eba6fbdd02d59ab3a901d9fde3eb638ad0a5449ef0d52183c5b712ce9edd09dfebc304dbf7d102d4a8fb78e4dd6da9b521d69920b9e5149a8f0187000704c30187eb01e2c96fbb37fd1eb3230b990e001901c001130100060ae201ff02000b9f298f09861cf0dae58beb11aa83a3878d0cb0a6f4bbf707f098e1b1e305e3abe182af02d088a0bba101c9d1e0a3c769cfb2b799308196f6971ce78de0c109cd84caeb08c6bd83b10883f3e6ad02ece9d6bb02d6d1a28f01daf2cdbd63bfddb344c3ba8321959f9112d89bbb09e588a504debba702d5dfad79a5bb6da9b521e89f20b9e514a4f90d87f506e1d30389bd01ec8b76d7389b1eb3230b9f01a0001a01be01fe01000607ea01a7299709861d85a1b1cf9311b6add0fca50cb98ea7c6bf07f5e69995cb05e7b9f0a9b702d1f7b3879901cae19ed18f6a9ac6f3d130a3abeedf1cfbcdc2b909d3ef969308ccc7eea90889cfa1c502eeeda4e302d8c58b9701dc8eafd55c000501c50144f49beb21acec8912e5c1e309ec83fd04e1eaef02d7d2c579fbe36da9b52280a720b9e514b3b10d87f506e6bb038bd501edb376d738c31eb3230ba73c001a01c501e7010005039b0107008112dd02000bab299b09861d8fc4d7f0e711bcc2e7f6f10cbdc2818be307f8ccf587bf05e9c0f7fcfb02d2eefcad9501cba8fde7f36ac09191ed30b4b6ab831d85edb3b509d7a4bbe708cfcda3e5088cbcff9102efef8bf702d9beffdb01dcdca0e164000601d6018cccdf21b8d2c512ec94f709efc1e904e3c2d302d8cc917aa6f76da9b5228cab20b9e514bacd26000701d6018ce102000601d601d71eb3230bab06001a01d601dc0102000004070d30300a0e15031201030112000d01d601ad299d09861d94d6ab81d111bfcdb3b4970cbfdbedeeb507fa80a380b905eac4bbe6dd02d3aae1809301cbccedb3a56ad2f6a0fb30bcfbc9951d8afdabf309d8ff8ed108d18ffec3088df3edf702f0afffc102d9fbf9fd01dd8399a75c000601d60198e59921bec5e312efbec109f1a0df04e4aec502d988f77abcc16da9b52292ad20b9e514be9b26000701d6018da702000601d601e11eb3230bad06001a01d601d7010100000101131605022b04310e010404020e14000a07ae010bb329a309861da48ba4b48f11c8ed95ec890cc6a9b496ab07fe9aaceba705edcf87a48302d4de8ef98d01ccb8bc95bb6b8ba5cea530d6cba3cb1d9aad95ad09de8f878f08d5d88edd089298baa902f1f2da9f02dbb2e8e301ddf882f95d000501bb0145bdaec721d09fbd12f9bb9f09f6bdc104e6f29b02c7fc9f7afd9f6da9b522a4b320b9e514c98527000701bb018ef902000501bb0138ff1eb3230bb307001a01bb01c701000502f301a902000bbf29af09861dc2f597998b11dbacdadbed0886cec0c18305f3e49e9ecf02d7c4eaeb8101ce8fd9d9e76bfc84a8f93189ead8b71db98ce8a109e8aef88b08dee8af91089ae1d38d02f4f88fdb02dea0c6af01dfe1d69d5a000601b80186c1a321f3d2f1138db4db0a80f78504ebf9c702c7fc9f7bfedb6da9b522c8bf20b9e514ded926000701b801929d02000601b801bb1eb3220bbf06001a01b801a801000504ae010bc929b909861ddccdb6ed9d11eae1d48eab088dcfa69de505f8f5f1afb902d9efe289f701cfc387d2e16cd9fdf4bf31b4c4ef911dd2dcc2d709f0f4969d08e6b5f4e708a1f3fd8b02f7bcd1cd02e0d1a9d901e1a4b0fb57000601bb01c3bbc522919387139e84cd0a89d1d304f0958102c7fc9f7ceacd6da9b522e6c920b9e514f0df26000701bb0194fb02000601bb01ed20af220bc906001a01bb018f01010000128b02000bcb29bb09861de1df89fe8711edec9fcbd1088f82d496df05f9f9b5999b02daabc6dcf501cfe6f79e936cece383cd31bd8a8da31dd7ecbb9509f2cee98708e7f8cfc508a3aaebf102f7fdc59702e18ea3fb01e1cba9c160000601bb01cfd3ff229786a513a1ae970a8bb0c904f180f313000501bb0180976da9b522eccb20b9e514f4ad0e000701bb0195c102000501bb0139f720af220bcb07001a01bb018a01020000128102000bcf29bf09861dec82b09fdb11f481b6c69d0891e9b088d305fc80bcecdf02dba39082f101d0aed6b4f76d92ada1e931ce94c9c71de28cac9109f6848edb08eafe858108a698c9bd02f8ffacab02e28898bf01e2999acd018cf6b1a946e884f322a2ece113a881ab0a8eeeb504f2d8d702c7fc9f7dabab6da9b522f8cf20b9e514fbc90d87f506bee10396cd01e2c976d73a8b20af220bcf0ae50a910983038101e701a5694d372321150f0b07050301131280010201be002b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xfbf0200050601b90100051f01b702161b1006160413022112080b02040e050fb5020300000f951a0005060191020100000f8d0209372903040f1d11050204010c050200000f811b00050601f10100053401ef02090e1504300b0801010101012d0f010405010101141700051201e3020b0409071049221a010c0a0d00051e01db0100053701d3020f171c18100502151f0806020201020110050200000ecd02041b17100657120f02012f0110090e050ecb020300000ec53200050601b10100050601ab0100050601a70100050601a5020100000e9902010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block83 (.nil))
      36 202 0x11890200050601fd0100050601f50100050601e90100053e01db020c0716212f09250101010c0203060101100510d91600051d01d302460218092502110203021812050102070f01120510d11800052701c50100050601bd0100052101a50234390802052604020303060402070301100510a316000529019f0100050601950100052301910213050b0e18180c05060118071312020101011205108f02030000108b0201000010812400050601fd0100050601f50100050601e5020100000fc702010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1381,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block84 (.nil))
      36 300 0x13b10207070e210a0e17012b1309030c1000053101a50215071501020642161a0c06070c0513a302030000139f021d0502240c180b03070714180d0602010201122c00051601930212030403120519165501010407010e0502000013811700050601eb0100055701e102140204181544070b010c0e0307010e0512df1400051d01db02130501010c020a1515061701061218160201120512d91800051b01cb020e070311050218151404030e1e011b01100512c90203000012ab1c000506019301000506018d0201000012830700050601ff0100050601f50100050601e70100052501cd02480c0606090e011206090806011818040d061400052501cb0203000011b30201000011a1026b03070208010e190118170130020f03020101011405119f02032800450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1381,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 232 0xfbf0200050601b90100051f01b7021215111502141c011822060701010e050fb5020300000f951a0005060191020100000f8d020c06050101150205142f01061218091018000524010f810200050601f30100053401ef02080d03041404042a0213023c02060206101300051601e302040d040318271c0429070a0404080e1100052201db0100053b01d3021a010118300409040202032c030109020802020214050200000ecd02041b3d0403031504060f170103010e050ecb020300000ec53600050601b10100050601ab0100050601a70100050601a5020100000e9902010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1381,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block86 (.nil))
      36 198 0x11890200050601fd0100050601f50100050601e90100054001db020c0502060116020b0d14043015031801100510d91600051f01d3021b0401110714030114040c05050101330e040301140510d11a00052501c50100050601bd0100051f01a5021603330e2001190b0d05110101010e0510a314000525019f0100050601950100051f019102140902101920060b0730031203010e05108f02030000108b0201000010812000050601fd0100050601f50100050601e5020100000fc702010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1381,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block87 (.nil))
      36 286 0x13b1021207010315041919070f010b080618090e02121600053501a502020405011602011811631c0f1f1b0e0513a302030000139f020b0701043113061104020116021107090107070114300005160193020203181802760d0b1502210907010e0502000013811700050601eb0100054b01e102240217180c080301051430010c0512df1200051901db020b071e121f0f0614031c08020e010e0512d91400051501cb020b1e190c1a07130f29010a0512c90203000012ab16000506019301000506018d0201000012850700050601ff0100050601f50100050601e70100051f01cd0219040101170212062904430701010e0511cb0203000011b30201000011a1021701181701230d0d2201050b07020e05119f02033500450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block89 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_02Block68 (.cons rankEight1155Head1297component_02Block58 (.cons rankEight1155Head1297component_02Block49 (.cons (rankEight1155Head1297component_02Block40 hcut01) (.cons rankEight1155Head1297component_02Block39 (.cons rankEight1155Head1297component_02Block38 (.cons rankEight1155Head1297component_02Block78 (.cons rankEight1155Head1297component_02Block75 (.cons rankEight1155Head1297component_02Block72 (.nil))))))))))
      31 545 0xb81298309861cd2e8f381e711988bdecdf10ca3bf9f80e307e885ab80bf05ddaeca99fb02cdacb9809501c88188ccf368e28acced2fcfbf80831cc9a5e6b509c38ccce708bdd0a6e507eebce8b302e9f08cf702cfbef89101d99087e1018fe48ef548b082cb20f2f5c513dec6c30aabb79d068ce3f702e8f7e578a7f76fc59163aa83218e8120eff713eee70983e9068c9d0381a301d4e56fbb37851eb3240b8101a2001901d701139f01010000030602020e0b023074040e220c0704021017000a01c4010b8f299109861cf7a0b9a58911adf9ef969f0cb38df3fdcd07f1fd9ba1b105e4d3a587b502d0d4b3e0bb01c9ffb8d3bd69e7a9eee3308c87b2ad1cedd19e9b09cf9b8a8908c8b583eb07f8bceffd02edbcabf902d2e9cfff01dba49aaf63d6a3a143e1f6b3219ce18b12bdceeb09d790f504dfc4dd02d1f8fd79c0f96edfe721b88f20eff71488890d87f506c9cb03858d01e5c36fbb37cb1eb3230b8f0af70a910983038101e701a5694d372321150f0b070503011312f5010101ba000e01a0011289021505050b08252602010e200103170e0512871500051b01fb021f01120607093830060b020201010101100511f91600052101e50100052101dd021e010118060a051b11071815030d0804100511db0203000011d71c00050601c90100050601ad010005060197010005060193010005060189020100001185020e0c0117022e020c09020130021402011005118302031e003b0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_02Block90 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1297component_02Block89 hcut01) (.cons rankEight1155Head1297component_02Block82 (.cons rankEight1155Head1297component_02Block85 (.cons rankEight1155Head1297component_02Block88 (.nil)))))
      15 675 0x92601191f15021205021701181107090a020410000d260113fd0201000013dd020513040211180414041b16020c010b011005021c000b059b010af728e709861c89f9e6bba310ecafbdbd950c84a1f5878f07d495cabedb05cee594bf870481b5fcad8502c6dcc3bfc901c484a8bfdf66d7cc89812ed6ae9baf1c80cef6e909aaefd2a308a886ecd907e7aabeb502e2d7cef302cd8e94e701d4e7e2c5018ee1bfe346f7f697209f9eb913acabef0a9190f106879ed102e1e1d975f5f36edfe762cfe520eff720b9e513dce108fbcf06bee102fec5019b000501eb0136d31eb3250af707001a01eb01f901010000750101220c1b17190c09020e0602030110000000142e06481719304615020324000d01e5018128f109861ca3d2868fb510fbe4b6efd30c8fa394f4a907db96b09bbd05d3f6e7cff102c987badebf01c5b7d6b8d967b5c5d4c72f8188b2891c9a9ed19f09b3b4f0b508afd4b2af07eebce8b302e59c90e502cfbef89101d6aabda3018fe48ef547b8e9e120bcdecf13be85c90a9ab3d7068ce3f702e4a5af76e1e56fc59163aa83218e8120b9e513eee70983e906bee10381a30194000601e101851eb3240b8106001a01e101d90101000009014409113f010801020a0000000e07191a100219050f2118010c20000a01c4010b8f28ff09861cc7cdcc859b1191aec79cdd0c9ed88ea6e707e4fdf1ea9305db8fc2b49f02cca9fba3b101c7b2e3c8b768b989bea92fbced85871cbe8e9cd109bfafb49b08baa7adc107f8bceffd02e8e2b9eb02d2e9cfff01d8bb898d62b28fe343e1f6b320e685a112bdceeb09d790f504d7dc9702d1f8fd77f8eb6da9b521b88f20b9e51488890d87f506bee103858d01e2c96fbb37cb1eb3230b8f0ae50a910983038101e701a5694d372321150f0b070503011313ad010101ba00150101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1297component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1297component_02Block90 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] 1453 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] 1375 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1297component_02_closed hcut01)
