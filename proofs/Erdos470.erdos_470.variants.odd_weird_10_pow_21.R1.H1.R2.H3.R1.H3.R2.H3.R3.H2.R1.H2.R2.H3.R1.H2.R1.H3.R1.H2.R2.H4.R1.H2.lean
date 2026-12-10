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
  private theorem rankEight1155Head1297component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 728 0xd9102001d1c010100000d89050005048a01ff020103000d03f4018f02000cd52cb3098603bbe7e6bcdd028aa4d78aeb018bbdf0d4f53fb3b39afb26859edcfd0cd78a9eff0ba5b0ccad0985f4c8ef03e1e5c48f0381fc98a502a189dc890183b2fba74d98eba129a5faef1586e3890b83c6970581ceb90380fbef01a0978f72a2ff268bd52685d316edb370000701a501bb9f02000601a501a91eb31e0cd506001a01a5018e010200000d8907000502f701b9098603bdba88fbd3028ba2ebe3e5018bfffbc0bb3fd1b891d52697a1d7b30cdd8b9d910baaddb28329000602f701e3c9e68104000702f70192d6e70183f19be908000502f701b9c3a103001202f701e38102000702f70185d302001902f701d301001802f7018801000802f701c30986028cf58ea2db018cee8dc9854083c0aceb26b5a6ce8d0ce78cefaf0bb3d2dbbd23000602f701e6c69ebf04000602f701a3f6f8d90184d8fcd709000502f701da919f03001202f701e1bf02000702f70185d302001902f701d301001802f701fd01000802f7012114010100000cfd0206000b02c9010d8702000cdb2cbb098603be80c0e5d5028bcd8da3b3018c968d86ad3fdbc08ec3269da6bbf50cdf8ce9a70bacc2e4a5098a9995a103e496a1b70383b3878b02a2c0c7a1018486898f4dbdb4cf29c08a971590dfe70b88e2f90583feb70382b2a101a0fcb772d991269ddb268bd516f89d710007019c01bcf1020006019c01c71eb31e0cdb060019019c010d8601020000000ce52cc50986028d9fd1828d018d84b0c493408dd09efd26bbb092cb0ce99086990bb5b9c29b0991abbf9f03e79396890385e3eab502a4a58d9f0184edfab14dfaaef129e0dda915a1afd90b91bdc70587f9890384e29f01a1fb8973b3af26bbe5268bd5178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31d0ce50cd50a910983038101e701a5694d372321150f0b07050301130cfb010101a000080101060a01010700810400050101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 830 0xda5024701520a01010118010e070a11010e050da3020317001530018b01001630010da302000506019d01000506019b0100050601950202000605b9010101001406d801010700810da302000ccd2ca1098607c5c89eddc103b6f2a59eef0287aafcdfa90189f884b1f73ed9bc96d925cfa48dcf0cc58c84c50b95aeb8df0980998dd703dcba92f5038088af9d029defd8930181f8cafd4ce889b928ebb19514f9bce10afccabf04feb99102ff88d7019eb3f571dae725f3cd25e7c916defb7b000701a801b98702000601a801811eb31f0ccd06001a01a801a20100050597010cd32ca7098607c993fcf0df03b8c3a1bef10288a8add8f7018ab9dafde93ef7a9adc725e198e8910ccb88a2db0b9ad781810984bdda8903de9d80ab0381bf9e83029ef7e6cd0182b6baa34d8cd2e728feea8b1583b9bf0b81e7a10580e98f0380bf89019effab7290f92685d325e7c916e9e573000701a801bad902000601a8019f1eb31f0cd306001a01a8019b01000601a801d52ca9098607caad9ca1e903b988f5c9c70288d293ac91018acfcd978f3f81a38ac125e79586a70ccd87828d0b9cb9eeb70985f4c8ef03dee8cfbd0381fc98a5029fa5968b0182cb8a854d98eba12985a7dd1586e3890b83c6970581ceb90380fbef019f98bd72a2ff268bd525e7c916edb372000701a201bb9f02000601a201a91eb31f0cd506001a01a2019901010000000cdb2caf098603bad9f1e9c90289cfc4a5df018b91a3e3813f9f90a1af25f989e0e90cd383a0a30ba1e2b6d9098a9995a103e0cbbcf30383b3878b02a0ada4c5018388f9ab4dbdb4cf2998e0d31590dfe70b88e2f90583feb70382b2a1019fe3f372d991269ddb25e7c916f89d73000701a501bcf102000601a501c71eb31e0cdb06001a01a50193010100000d8902000ce52cb9098603bdb6969ef7028ba0c0c5e1018bfedee1bf3fd0f0f2912696f6f7d70cdcfcfd9d0baad0d9e70991abbf9f03e3c5c8cd0385e3eab502a29091fb0183f088954dfaaef129b994ed15a1afd90b91bdc70587f9890384e29f01a0e1cd73b3af26bbe525e7c9178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31e0ce50cc90a910983038101e701a5694d372321150f0b07050301130d88010201a800170101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 1016 0xdab0203000501ee010520019f02010702020f09011206185f10021f180d0a0212050200000d9d1b0005060197020200060795010101000d01010b038901c92c9b098607c1fcc0caa303b5a1a8feed0286adcbe5db0189b6ade6853ebbceffeb25bdafb38d0cbf8fe6af0b9085f0bd08fdabb08b03dad7a5bf02ff8ebad9029ce7c9d90181badbd74ccfd8c528d7f89f14f2e9cd0af98cd304fceebd02fe8f8b019de8bf71b6db25e7c925e1c716d7df72000701ab01b7fb02000501ab013eed1eb31f0cc907001a01ab01a901000505d301a502000ccd2c9f098607c4aececacf03b6acbaff8102878189e5e70189e28b9cf93ecfbfa4b725c9a5fca10cc38cd48b0b93cb83910980998dd703dbeeabdb038088af9d029dc29a9d0181e3f4d34ce889b928e4f1bb14f9bce10afccabf04feb99102ff88d7019e9adb71dae725f3cd25e1c716defb76000701de01b98702000601de01811eb31f0ccd06001a01de01a4010200000402010b0d16020b0d0908020203130524010b18000518010e040901010d0a02221f030232070506030201011415000a059e010cd32ca5098607c7f9e3cb9103b7fd95ff9f0287fea6e5f9018aa3d7afa73eeda7dba925db97e9ff0cc987f8d50b98f2df8f0984bdda8903ddd0f5850381bf9e83029eca93830182a1da8d4d8cd2e728f8a7a51583b9bf0b81e7a10580e98f0380bf89019ee6857290f92685d325e1c716e9e573000701a801bad902000601a8019f1eb31f0cd306001a01a8019d01000601a801d52ca7098607c992eacba703b8c2deffa90288a885e5ff018ab9c68ae13ef79fedcf25e1938ec90ccb86afc30b9ad5a8b90985f4c8ef03de9cb8930381fc98a5029ef7bba50182b6a6cb4d98eba128fee3f31586e3890b83c6970581ceb90380fbef019eff9372a2ff268bd525e1c716edb372000701a201bb9f02000601a201a91eb31f0cd506001a01a2019b01010000000cdb2cad098603ba93b9ffc70289a5a2e691018afb929d8f3f9588a4c125f384fca70cd181d48d0b9ffd84b7098a9995a103dfff81bd0383b3878b029fffb48b0182f48c854dbdb4cf299299dd1590dfe70b88e2f90583feb70382b2a1019fcabd72d991269ddb25e1c716f89d73000701a501bcf102000601a501c71eb31e0cdb06001a01a50195010100000d8b02000ce52cb7098603bcefa6fff9028af5fde6af018be8bbe6b13fc6e0ffff2690edb3990cdaf9e6b30ba8e9f3890991abbf9f03e2f8d1830385e3eab502a1e1fdb50183db8abb4dfaaef129b2c8e315a1afd90b91bdc70587f9890384e29f01a0c88373b3af26bbe525e1c7178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31e0ce50cc70a910983038101e701a5694d372321150f0b07050301130d8a010201a800170101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block1 (.cons rankEight1155Head1297component_01Block0 (.nil)))
      14 644 0xd26019101001826010d990200050601970202000602ea010100000d85020107001105a6010cd32cab098607cbc8afbbfb03b9cfb8be950288fcbbbef3018ae5e29aed3f8bacd28325ed9ae4b50ccf88f6e70b9e9fc4e50984bdda8903dfb596f70381bf9e83029fd38de10182dffacf4d8cd2e7298befd71583b9bf0b81e7a10580e98f0380bf89019fb1f77290f92685d325f3cd16e9e573000701a801bad902000601a8019f1eb31f0cd306001a01a8019701010000000cd52cad098607cce1ffceed03ba95a2de830289a6aeb8b5018afbdbafeb3f95a9c4a525f398f5e30cd188a7a10ba082fab30985f4c8ef03e080fe910381fc98a502a080cbd70182f4d0f94d98eba12992afb11586e3890b83c6970581ceb90380fbef019fcb9172a2ff268bd525f3cd16edb379000701a501bb9f02000601a501a91eb31f0cd506001a01a50195010100000d8f02000cdb2cb3098603bbe6e1bdcd028aa487a4fb018bbdc6eee53fb3a09b8b268593a9ed0cd786b8cf0ba5ad9b9d098a9995a103e1e4b3df0383b3878b02a18985b90183b2d3f74dbdb4cf29a5eebf1590dfe70b88e2f90583feb70382b2a101a096df72d991269ddb25f3cd16f89d76000701a301bcf102000601a301c71eb31e0cdb06001a01a3018e01020000010700810d8502000ce52cbd0986028bf5c684c5018caba4d7db3fe590d6b526a38a80d30ce183aaf10bae9ea7a30991abbf9f03e4dfb7e10385e3eab502a2ecbb8701849a83c94dfaaef129c6ad8115a1afd90b91bdc70587f9890384e29f01a194e173b3af26bbe525f3cd178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31d0ce50ccd0a910983038101e701a5694d372321150f0b07050301130d84010201a600190101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1111 0xdb30200050601b10100050601ad0202000504ab01050601a301000506019d020100000d930208001b09bb010db302000cc72c93098607bd98a4c9cb03b38b84fec5028586cfe5c30188def2f89d3e93eeb6d325a5c2a0e50cb7968af70b88fbcb9508fbf4c1a503d8a9998702fed1c0b7029bb2a8d10180e8a9df4cc3c08b28be85e714efc0830af7addd04fc899302fdd2a5019d848771a4d525e1c725cfc116d49177000801a801b501000601a801e31eb31f0cc706001a01a801b201020000000cc92c95098607beb0e2b78503b3d0acdeeb0285b09aec8d0188f4d79a933e9de1e8fd25abbad8cb0cb993c8990b8adda89b08fdabb08b03d8f4b88902ff8ebad9029bdfbb9f0180fcecb14ccfd8c528c4bfa914f2e9cd0af98cd304fceebd02fe8f8b019d9d8971b6db25e7c925cfc116d7df79000701a801b7fb02000501a8013eed1eb31f0cc907001a01a801af01000605ae01cd2c99098607c0e1de91f903b4dafc9fb7028683b0f9a10189a09fddff3eb1c8cdd125b7abc8970cbd8ec2dd0b8ea0e2a70980998dd703da8af68d038088af9d029cb9e0bb0181a5f1d54ce889b928d1b2ad14f9bce10afccabf04feb99102ff88d7019dcf8d71dae725f3cd25cfc116defb72000701ab01b98702000601ab01811eb31f0ccd06001a01ab01ab010100000da502000cd32c9f098607c4ab97daa703b6aaf3c0a9028780928cff0189e1ccc3e13ecfa2e4cf25c994efc90cc386fac30b93c5f9b90984bdda8903dbecd3930381bf9e83029dc198a50181e3b9cb4d8cd2e728e4def31583b9bf0b81e7a10580e98f0380bf89019e9a937290f92685d325cfc116e9e57c000701af01bad902000601af019f1eb31f0cd306001a01af01a401000801af010da302000cd52ca1098607c5c3d5c7e103b6f09ba0cf0287a9dd93c90189f7b0e5d73ed99696f925cf8da7af0cc584b7e50b95a7d6bf0985f4c8ef03dcb7f2950381fc98a5029deeaaf30181f7fc9d4d98eba128eb98b51586e3890b83c6970581ceb90380fbef019eb39572a2ff268bd525cfc116edb377000701ac01bb9f02000601ac01a91eb31f0cd506001a01ac01a20102000001070081000cdb2ca7098607c98d8f908f03b8c092c1c10288a6bea7a7018ab8ddcbb93ef6f0adf725e0f6cee10ccafcefcb0b9accedd1098a9995a103de99cf9b0383b3878b029ef5e2dd0182b5c4934dbdb4cf28fec4fb1590dfe70b88e2f90583feb70382b2a1019efe9b72d991269ddb25cfc116f89d7d000701a201bcf102000601a201c71eb31f0cdb06001a01a2019b01000501a2010ce52cb1098603bb9ad9a2ff0289f6b5c899018ba5d2f5873fa8b1a9c925fed0e5df0cd4f0a1f50ba3b5beef0991abbf9f03e191eaa50385e3eab502a0d7bfe301839c91ad4dfaaef1299ee4c515a1afd90b91bdc70587f9890384e29f019ffba573b3af26bbe525cfc1178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31e0ce50cc10a910983038101e701a5694d372321150f0b07050301130d910101019f001b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1310 0xdbf0203000501fe01050601b50100050601b10100050601ab0100050601a90100050601a1010005060197020100000d8302010900230b8d010cc12c8909860a9191bad79507b79defa6a903b0b0be9d870283b6d8c4d10187f1fdcecf3de2adbb812587e889e70cada2d8cd0b8092f9f708f7cff4f303d5b0fdfd02fd9ad1d10299d0cbcb018081dcc54c9ef6dd289de69d14e5c3a50af290fb04f9d99502fc9bf3019c86fd70eec325cfc125c3bd16c9a70aa1a9068c9d03b5e30182000601ab01c51eb3200cc106001a01ab01bd01000505a601b702000cc72c8f098607bae696c99f03b1fff2feb10284b391e5b70188b395c1a93dfffe92872599cbd7d10cb3999d9b0b85b6b8c108fbf4c1a503d79292eb02fed1c0b7029ad7d88d0180bf90e34cc3c08b2aeab0a114efc0830af7addd04fc899302fdd2a5019cd1eb71a4d525e1c725c3bd16d49176000801ab01b501000601ab01e31eb31f0cc706001a01ab01b6010200000db502000cc92c91098607bbfea3d4f103b2c584c9bf0284dccfc5d90188c8f2e7c73e89eeaf89259fc29c9f0cb59689b50b8797cdaf08fdabb08b03d7dd99e502ff8ebad9029b84dca30180d3cced4ccfd8c52af199cf14f2e9cd0af98cd304fceebd02fe8f8b019ceae571b6db25e7c925c3bd16d7df7c000701a801b7fb02000501a8013eed1eb31f0cc907001a01a801b401000605aa01cd2c95098607beaebdec9503b3cfa7dfdb0285afcb869d0188f4adb4833e9dcee98d25abafa5bb0cb98fe1e90b8ad9f78b0980998dd703d8f3a7d9038088af9d029bdee4cf0180fcc5814ce889b928c4b2f914f9bce10afccabf04feb99102ff88d7019d9cd971dae725f3cd25c3bd16defb72000701a801b98702000601a801811eb31f0ccd06001a01a801af01010000000cd32c9b098607c1f6e58f8b03b59edcc1850286ac84a7830189b5c5a6dd3ebb9fc09325bd92f3a50cbf86a6b70b8ffdb5d50984bdda8903dad4bcc70381bf9e83029ce5f1910181b9f99f4d8cd2e728d7d9a71583b9bf0b81e7a10580e98f0380bf89019de7c77290f92685d325c3bd16e9e579000701ab01bad902000601ab019f1eb31f0cd306001a01ab01a901000503fc01a702000cd52c9d098607c38ef29add03b5e3ee8c930286d5c287a50189cba2ccfb3ec58fdd9525c389b7f30cc18392d10b91decac30985f4c8ef03db9fc3c10381fc98a5029d92f5a70181ceb5a94d98eba128de90e11586e3890b83c6970581ceb90380fbef019e80c172a2ff268bd525c3bd16edb376000701af01bb9f02000601af01a91eb31f0cd506001a01af01a601020000010700810da102000cdb2ca3098607c6d799bdd303b7b3a2edbd0287d1fba88b018a8cbabfd53ee2e0b49b25d4ed85dd0cc6f9d79f0b9782898d098a9995a103dd80d8af0383b3878b029e9a81e901828be9c74dbdb4cf28f1b78f1590dfe70b88e2f90583feb70382b2a1019ecbaf72d991269ddb25c3bd16f89d0180000701a201bcf102000601a201c71eb31f0cdb06001a01a201a001020000000ce52cad098603ba8cfae5830289a1b089b5018af98cfeeb3f9491c5a525f2bddce30cd0e9f4a10b9fe7f1b30991abbf9f03dff7fb910385e3eab5029ffb96d70182f295f94dfaaef12991ccb115a1afd90b91bdc70587f9890384e29f019fc89173b3af26bbe525c3bd178aa30d87f5068c9d03bfcf01d4e56fbb3ff91eb31e0ce50cbd0a910983038101e701a5694d372321150f0b07050301130d95010100000d810201011010180301010101011705010309040412050cff020301c200230101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block3 (.cons rankEight1155Head1297component_01Block2 (.cons rankEight1155Head1297component_01Block4 (.nil))))
      17 110 0xdb30200050601b10100050601ad01000b4b01a5020c131801472814020301030201020e050da3020316000948019301001e4e010dab0200050601a70100051c019f02060301070f07023048090a0202020e050200000d9d170005060197020100000d8d020109001f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1583,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1773 0x2010101010f1d050c0c6a020903183110000904a701d302000cbd2bf709860a82c6dfeb9b07acc4f9bdc703abc29ff9890280c1ace29f0186aeb5f6c13d89bbb5ef24d2bda0a90c9bbf8ae30af0a8be9908f4e297a703d08dbfb302fca0dd8d0296bba6857ec9bfeb4c86c5e92a98bff914def0910aeed38f04f88ec102fba2a7019aa6b370cab725c3bd2599af16c28b0a9e85068c9d03b4d70184000601b001b11eb3200cbd06001a01b001d201000504a801cf02000cc12bfb09860a85e1f7f0f707aef2bea89303accba7fafd028193cb96cb0186d9bfe1953d9d85dadb24de9d839d0c9fb4abdf0af3e6eecd08f7cff4f303d1a2a4ef02fd9ad1d1029794c9a97ef28a874c9ef6dd2aa683ad14e5c3a50af290fb04f9d99502fc9bf3019ad7ef70eec325cfc12599af16c9a70aa1a9068c9d03b5e30184000601ae01c51eb3200cc106001a01ae01ce01000608c601c72c8109860a8acadbf9c107b2b6e5c88503ae98f3fdeb02828ef8e58d01879a8ec1933dbab591fd24efecd7cb0ca5a49d990af984b79b08fbf4c1a503d381bd8902fed1c0b702989abe9f4b000601ca01c3c08b2abaa8bb14efc0830af7addd04fc899302fdd2a5019ba28971a4d525e1c72599af16d49127000801ca01b501000601ca01e31eb3200cc706001a01ca01c70101000004021603130401018d02010e0925090301101700070382010dc502000cc92c8309860a8c98a7fcaf07b3cdc7fdab03aeddb7fee50282b887ffa30187afd3b6bd3dc49aa4b324f5dcc9850ca79eedd70afae3cfb508fdabb08b03d3cbefe702ff8ebad90298c78ff150000601ab01cfd8c52ac18a9514f2e9cd0af98cd304fceebd02fe8f8b019bbae771b6db25e7c92599af16d7df27000701ab01b7fb02000501ab013eed1eb3200cc907001a01ab01c4010005089501c102000ccd2c87098607b5fb8ce7f703afe6c080d902838aa6b3cf0187dadda1913dd7e4c99f2581bcabf90cab948ed30afea1ffe90980998dd703d4e0d5a3038088af9d0299a0b39549000501d0014ce889b92acecdc914f9bce10afccabf04feb99102ff88d7019beca371dae725f3cd2599af16defb28000701d001b98702000601d001811eb31f0ccd06001a01d001c0010200001b042c2c0803010c3701030101010e0000000e0b052d3102180e031c02020c24000a07f8010cd32c8d098607b9bfb487e903b1b48c83c7028485d4829101889bac818f3df59480c125938c80a70cb184808d0b83bfc8b70984bdda8903d6bfedbd0381bf9e83029aa6a88b46000601a8018cd2e72ae2f2d71583b9bf0b81e7a10580e98f0380bf89019cb6bd7290f92685d32599af16e9e527000701a801bad902000601a8019f1eb31f0cd306001a01a801b901010000000cd52c8f098607bad696bd8f03b1f8d084c10284aee39ca70188b0f0f6b93dfef992f72598fbf1e10cb2fed0cb0b859ee0d10985f4c8ef03d78aa09b0381fc98a5029ad2f9dd4c000601ab0198eba12ae9d4b11586e3890b83c6970581ceb90380fbef019ccf9b72a2ff268bd52599af16edb327000701ab01bb9f02000601ab01a91eb31f0cd506001a01ab01b701000502d301b102000cdb2c95098607be9abddd8103b3c69c87af0285aa90eae90188f1bfd6b73e9ca8ca9925aacbc68f0cb8eec2850b8abca99f098a9995a103d8e9b8b50383b3878b029bd8eed349000601a801bdb4cf2afdf9bf1590dfe70b88e2f90583feb70382b2a1019d99b572d991269ddb2599af16f89d27000701a801bcf102000601a801c71eb31f0cdb06001a01a801b001020000000ce52c9f098607c48ca9e7bf03b69cf08c910286f7dcedd70189dd98a1893ecda2a6a725c7fafdb10cc2d3d4bb0b9398a2a10991abbf9f03dbddb68b0385e3eab5029db886ed4c0005019f014dfaaef12b9fe28115a1afd90b91bdc70587f9890384e29f019e958b73b3af26bbe52599af178aa3280007019f01bfcf020005019f013ff91eb31f0ce507001a019f01a5010100000d9102000cf92cb30986028a92f4f3b3018bb4c9b6ad3faf95dec32682d9ebf50cd69df9a70ba4d094a5099fd0939b03e1c5b1b7038ac5b18902a0f6b7a14300050199014ef4a3b52be3b38515c2cfbd0ba2f2e306a0be930389c29b01a08cb77da89f26f7f92599af17aeaf280007019901c58b020006019901dd1eb31d0cf906001a019901900100050199018b02000cff2cb90986018bf59896ab3fccc595e52694a9c0a30cdc8deae10ba9eddcf309a3f4dfcd03e3a4c9d1038bfc9fef02a1fcac9701a1c4effb4f98ece32bf7d89315cccc9b0ba88fc506a3b195038af8cd01a0d6d17da89f2789ff2599af17b9990d87f5068c9d03c6dd01d4e56fbb40fb1eb31c0cff0caf0a910983038101e701a5694d372321150f0b07050301130d8a010200000d87020f120127040101010111170801010e050201ac002d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block7 (.nil))
      25 138 0xdd5020b02015c02270b12030103010c050dd31300052501cf0100050601c90100051f01c7020c010111071e0f620d05133b01010e050dc5020300000dc11a00052401bb0227020718181f08020302010118180c0502020101010116050200000db91f00050601b10100050601a701000506019101000506018b020100000d87020109002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block8 (.nil))
      25 136 0xdd5021d181b07070a070c0203181701020e040201010114050dd31b00052301d10100050601c90100051d01c702150103071817190d04070c3d0c050dc5020300000dc31800051c01bb023709030203201030180a170e01010e050200000db91700050601b30100050601a701000506019301000506018d020100000d89020109002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1961 0xcaf2be5098609f48cb3d1bd07a1f883ddf103a6d9bbf0bf01fdcfa3f6d90184ecc9d6c73cb1ad9089249dcea39f0c89efb6b50ae0cfe4af08eae28fdd03caeff6e502f8f6859f0293a9c7a37d92f1ed4bb19ad329dbd0cf14c7cd8b0ae2bad504f2c99b02f7f8dd0198c7e56fcc8d2599af258dab16a8e90a92c7068c9d03b0ed0182000501b1013deb1eb3200caf07001a01b101e9010008038801000cbd2bf3098609ffa7f6a8c707aa94dfa6a303aab7fce2ed01ffeeb1a1db018682fbaa853cf5dafbeb24c6d0978d0c97c5b2af0aece694bd08f4e297a703cef7b1bf02fca0dd8d0295e19dd97ea0c7d74c86c5e92a8aed9d14def0910aeed38f04f88ec102fba2a70199f4bf70cab725c3bd258dab16c28b0a9e85068c9d03b4d70182000601d701b11eb3200cbd06001a01d701d7010100001202010102180c0d0b150f0d0c310e0000007a050301012905010d020403020225000c04b801c12bf709860a82c289af9307acc1c2cd9f03abc0d8bab10280c0b589b70186adf79da93d899ef68724d2ac93d10c9bb9b19b0af0a3b4c108f7cff4f303d08be6eb02fd9ad1d10296baa48d7ec984e34c9ef6dd2a98aca114e5c3a50af290fb04f9d99502fc9bf3019aa5eb70eec325cfc1258dab16c9a70aa1a9068c9d03b5e30180000601b501c51eb3200cc106001a01b501d301010000010700810dcd02000cc72bfd09860a87a9a5f98507b084d7c7d903ad8de1fdd70281bbbae5810186eeb18a9f3da6c4edb124e3f68eb70ca1a7afbd0af5bfa4c708fbf4c1a503d1eab6ed02fed1c0b70297bfeddb59000601ae01c3c08b2aaccae714efc0830af7addd04fc899302fdd2a5019aefed71a4d525e1c7258dab16d49127000801ae01b501000601ae01e31eb3200cc706001a01ae01cc01000608da01c92bff09860a88f6afbcab07b19b899b9703add28fe9b90281e4bcd8ef018783ef83f13db0a6eabf24e9e48cd90ca3a1aef30af79df4c908fdabb08b03d2b4d1c302ff8ebad90297ecb0f54b000601d601cfd8c52ab3aaa914f2e9cd0af98cd304fceebd02fe8f8b019b88c371b6db25e7c9258dab16d7df27000701d601b7fb02000501d6013eed1eb3200cc907001a01d601c90101000015030b1916022c01034104040c000000300a02080101010412030b0b02190e24000b038901cd2c8309860a8c90c2c2f707b3c7ecc29303aedaebc0fd0282b6c0c0cb0187aeeaf7953dc3eae4db24f5c0899d0ca795addf0afadb94cd0980998dd703d3c986ef038088af9d0298c5b7a94b000501ab014ce889b92ac0e9ad14f9bce10afccabf04feb99102ff88d7019bb9ef71dae725f3cd258dab16defb28000701ab01b98702000601ab01811eb3200ccd06001a01ab01c501000504ab01bf02000cd32c89098607b78b81bccd03b0a7f584a30283b1c69c950187efa4e48b3de190dc8525878a84830cad83ac810afff784d30984bdda8903d5a7d6f10381bf9e830299cb80f749000601d8018cd2e72ad587f31583b9bf0b81e7a10580e98f0380bf89019c83f17290f92685d3258dab16e9e527000701d801bad902000601d8019f1eb31f0cd306001a01d801be010200000b0a010119180921010301011817010c010801010101160000001b0c180e1a03281301050c010c2c000a06cb010cd52c8b098607b8a1b3908b03b0eca2f0850283dac89083018884e2dddd3deaf2d993258cf882a50caefdabb70b81d5d4d50985f4c8ef03d5f1f1c70381fc98a50299f7c49146000601a80198eba12adbe7b51586e3890b83c6970581ceb90380fbef019c9cc772a2ff268bd5258dab16edb327000701a801bb9f02000601a801a91eb31f0cd506001a01a801bb01010000000cdb2c91098607bbe4c88ac503b2b9acb3ab0284d5cdebcd0188c59ccad33e8898d0bd259ec1fd8b0cb4eba9d90b86f1c4db098a9995a103d7d0c1c90383b3878b029afd8ddf4c000601ab01bdb4cf2af085fb1590dfe70b88e2f90583feb70382b2a1019ce6c972d991269ddb258dab16f89d27000701ab01bcf102000601ab01c71eb31f0cdb06001a01ab01b501000502c701ab02000ce52c9b098607c1d4c0abfb03b58f91ce950286a2d7aef30189b0d2aaed3eb982c28325bbe7f4b50cbecda6e70b8fcad4e50991abbf9f03dac3c6f70385e3eab5029cdbdde1490005019c014dfaaef12b91e3c515a1afd90b91bdc70587f9890384e29f019de1f773b3af26bbe5258dab178aa3280007019c01bfcf020005019c013ff91eb31f0ce507001a019c01aa01020000000cf92caf09860289bceab5bf018b87bdeba13f9ad6a58f25f6b3e3890cd291a1830ba0fcf4f9099fd0939b03e0a9d1d3038ac5b18902a098fde54000050199014ef4a3b52bd59ed915c2cfbd0ba2f2e3069ebb9f0389c29b019fd8d37cffdb26f7f9258dab17aeaf280007019901c58b020006019901dd1eb31d0cf906001a01990195010100000d8f02000cff2cb50986018bc7f7d8973fb7fc9cb92687fdddef0cd7ff9fa50ba698e4ff09a3f4dfcd03e288a1d5038bfc9fef02a19ec7b301a190d0a74f98ece32be9bd9f15cccc9b0ba88fc506a1ada9038af8cd01a0a2d57cffdb2789ff258dab17b9990d87f5068c9d03c6dd01d4e56fbb40fb1eb31c0cff0cab0a910983038101e701a5694d372321150f0b07050301130d8e010200000d8b0202113007300601010a1f24050c050201b000310101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block10 (.nil))
      27 142 0xdeb0200050601d90100051c01d50202071811150a5c170203241806070e1100052a01cd0100050601cb0100052401c70206050101181815020148270206010627020115020101161900051e01bf0100051e01bd022212300a050207240b0c02060202010110050200000db71900050601ab010005060197010005060191020100000d8b02010900330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block11 (.nil))
      27 142 0xdeb0200050601d90100052001d50203010203071118185e13020301181e030809121500052001cd0100050601cb0100051a01c702030230090f601f12180511030c0f00052401bf0100052401bd02150405010910100107081d04050101181807020e010116050200000db71f00050601ab010005060197010005060191020100000d8d02010900330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2217 0xdf902000cab2bd9098615d0d58dbaf709eabdfabdd9079af1d9e8fd03a3bfa8e9f301fbd998bfc50183ebd5fcdb3bf6e1a1b523fabaadd30bfe93b9f10ad69884a308e7f4b29103c7b2d6e102f7fc90db02919eb4877c99bac94b98e9df29b393c314c0f9f70adefce905f582e502f6ff910197b3e16fa881258dab24f5a316a1cd0a8fa3068c9d03afe1018b000601ad01d71eb3210cab06001a01ad01f8010006048c01af2bdd098609edd683c685079d9cfa88d903a4c7abecd701fcaae78e81018496b6819f3c8a98c6b124868eddb70c8284f4bd0ad9d383c708eae28fdd03c8c6abed02f8f6859f0291f780db7cc1ddb54bb19ad329c0c9e714c7cd8b0ae2bad504f2c99b02f7f8dd0197e4ed6fcc8d2599af24f5a316a8e90a92c7068c9d03b0ed0180000501ae013deb1eb3200caf07001a01ae01f301000510c7010cbd2beb098609f8eaa3a39f07a5b4aaf7db03a8a3b6b6b501fec8baa0d30185ac86918d3cce9a87e324aef684d50c8fd281c70ae5e1c18508f4e297a703cccb95d702fca0dd8d0294ad8d814c000601b10186c5e929efc7e514def0910aeed38f04f88ec102fba2a7019990d770cab725c3bd24f5a316c28b0a9e85068c9d03b4d730000601b101b11eb3200cbd06001a01b101e101000504bb01dd02000cc12bef098609fc82acabcb07a7dfcb97b703a9abb9b99901ff9a88ef8f0185d6e695d13ce1d1acdf24bacab4b90c93c3bc930ae99cc0a908f7cff4f303cddeeae302fd9ad1d1029585d9d54f000601ae019ef6dd29fcfe8914e5c3a50af290fb04f9d99502fc9bf30199c1e370eec325cfc124f5a316c9a70aa1a9068c9d03b5e330000601ae01c51eb3200cc106001a01ae01dc01000604bb01c72bf509860a80e6b9f88d07aba0bbc78103aaf7bdfdaf028094bee4e9018696f69cb73cfee4a49924cc88fc8f0c99add4850aeeb4ff9f08fbf4c1a503cfbcaab502fed1c0b702968accd34b000601dc01c3c08b2a918fbf14efc0830af7addd0682b98902fdd2a5019a8bb571a4d525e1c724f5a316d49127000801dc01b501000601dc01e31eb3200cc706001a01dc01d5010100001b040512062d1101041d150b0b060e0000000a090527141f02010101190c070411030402122a000b04b701c92bf709860a82b2bebca307acb68bd6ef03abbbbfbee10280bda68c870186aca69ed93d88bff6d724d1f394810c9ba6b1ab0af092bef108fdabb08b03d08694fb02ff8ebad90296b6f2fd4b000601b101cfd8c52a97ead114f2e9cd0af98cd30683b3e702fe8f8b019aa3fb71b6db25e7c924f5a316d7df27000701b101b7fb02000501b1013eed1eb3200cc907001a01b101d301000504b101cf02000ccd2bfb09860a85cac7c4cf07aee1abf6cb03acc3c2c1c502818ef4dac30186d786a39d3d9bf79bd324ddc7c3e50c9f97ebf70af3cdbe950980998dd703d199ea87038088af9d02978fbfd14f000501a8014ce889b92aa5a0f514f9bce10afccabf0685a9a302ff88d7019ad58771dae725f3cd24f5a316defb28000701a801b98702000601a801811eb3200ccd06001a01a801ce01000604ab01d32c81098607b2a29ca69503ae8fc785db028289aad09d01879796aa833db98a938d24ef868bbb0ca58283e90af8e5fd8b0984bdda8903d2f7a9d90381bf9e83029894b2cf45000601d8018cd2e72ab9b2ab1583b9bf0b81e7a1068899bd0380bf89019b9ed97290f92685d324f5a316e9e527000701d801bad902000601d8019f1eb31f0cd306001a01d801c70101000004030201020202032407027524083801010112000000160314390c07010202180a0d10080101102c000a07dc010cd52c83098607b3b7ecb68303aed3c8c78d0282b291f7bb0187acc6aca53dc2e5e5cb24f4f0a3ad0ca6fae18f0afac3bcdd0985f4c8ef03d3c1949f0381fc98a50298c0d8f946000601ab0198eba12ac08dbd1586e3890b83c6970689949b0380fbef019bb79f72a2ff268bd524f5a316edb327000701ab01bb9f02000601ab01a91eb31f0cd506001a01ab01c501000502d301bf02000cdb2c89098607b6f8dce5cd03b09fcd8ba30283acc7ed950187ecd6b38b3ddff8dd852586aeeb830cace4f9810affdbfbd3098a9995a103d59ed3f10383b3878b0299c5cbf749000601a801bdb4cf2ad49ef31590dfe70b88e2f9068c84b50382b2a1019c80f172d991269ddb24f5a316f89d27000701a801bcf102000601a801c71eb31f0cdb06001a01a801be01000503ec010ce52c93098607bce4edb4f303b2f3d4d29d0284f8ccb1ab0188d7c6beb53e90c2f9bb25a3c1e2bd0cb6c0cbbf0b88afb9ed0991abbf9f03d88fe8cf0385e3eab5029ba38bc946000501a5014dfaaef12af5e6cd15a1afd90b91bdc70690ea8b0384e29f019cfbcf7caed326bbe524f5a3178aa328000701a501bfcf02000501a5013ff91eb31f0ce507001a01a501b3010100000d9f02000cf92ca7098603b89be3e091028890d5b9d7018aada6d5893ef1d7b2a725dde7d1b10cc9f7f0bb0b99d6b6a1099fd0939b03ddf2928b038ac5b189029ede8aed490005019f014ef4a3b52bb8f68115c2cfbd0ba2f2e3069ab5b70389c29b019ef18b7caed326f7f924f5a317aeaf280007019f01c58b020006019f01dd1eb31e0cf906001a019f019e010200000d9902000cff2cad098602898b8bafb1018aedb6dbef3f8eeaa9e125efa699870ccfe288ad0b9eeef59709a3f4dfcd03dfcfd1dd038bfc9fef029fe2fdeb43000601960198ece32bcd87b715cccc9b0ba88fc5069da5d1038af8cd019fbadd7caed32789ff24f5a317b9990d87f5068c9d03c6dd30000501960140fb1eb31d0cff07001a0196019801020000000d832cb10986018b9896e0b33fa2a1cedd25fafac8eb0cd3d3c2f90ba2a9f4bb09a6e2bd9903e0e3a6e9038cf694b302a0bbcabf01a0a890ff4fb19dd72bdabddb15d39faf0babcdb10593e8ff038bf299019febe975c28927968324f5a317c0b50ad7bb068c9d03ade301d4e56fbb418f1eb31c0d830ca30a910983038101e701a5694d372321150f0b07050301130d930101019900350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block13 (.nil))
      29 126 0xdf90200050601f50100050601e30100050601df0100050601d70100052201d502020302010204290702011860182b050f02060101141700052001d10100050601c90100051a01c7020c0b01281e1a111e03070f010c050200000dbf1500050601b501000506019f010005060199020100000d9502010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block14 (.nil))
      29 121 0xdfb0200050601f50100050601e30100050601df0100050601d70100051c01d5020d0307411b02030b0d0f06020a101000062201d10100050601c90100051c01c702130708050b160a283801070106020e050200000dc11700050601b501000506019f010005060199020100000d9502010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2430 0x1070081000ca32bcd098615bbcfeb9dbb09e0f5dfa4d50793eff989e903a0a79fe1c701f9e4acd4910182ebb5ef8f3bbcbbb2c123d7bd9ea70bf2bf8a8d0acbe786b708e298f6f903c3f7d7bd02f688a7d3028f94ce8b7ba0d2854ae887f7298af0d714b3d3cf0ad8819105efa2b102f58bf90196a0bd6edfe924f5a324e99f1693950a88db0186000513e001c901000601e701af1eb3210ca306001901e7010e87010100001b04040f09012a060e01030103011918040a01040501160000000102260c2602030102020c170b1703011031000b08dc01ab2bd5098615c9cee3c68309e7a3e7b78d0798c4f6c28103a2b6cd92af01fb8794d7e90183c0da89b73be39da79923eedeb18f0bfa9fbb850ad2dae49f08e7f4b29103c69ea1b502f7fc90db0290c5add37bf0fdbd4b98e9df29a5d4bf14c0f9f70adefce905f38c8902f6ff91019782b56fa881258dab24e99f16a1cd0a8fa3068c9d03afe10186000601b101d71eb3210cab06001a01b101fd010100000df902000caf2bd9098609eabaebc0a9079aefb59e8d03a3bea3eae301fbd8c8d9d50183ebac96cb3bf6cea1c523faaefac30bfe8fd3c10ad694d39308eae28fdd03c7b1c6b102f8f6859f02919dddb755000501b1014bb19ad329b386b314c7cd8b0ae2bad505f580f502f7f8dd0197b3b16fcc8d2599af24e99f16a8e90a92c7068c9d03b0ed31000501b1013deb1eb3200caf07001a01b101f801000501b101e702000cbd2be7098609f5cbb9e0cb07a38490e0b703a79993a09901fdf5bee08f018580cbc4d13cbab9cddf24a388fbb90c8bd8a9930ae29f97a908f4e297a703cbb587e302fca0dd8d0293d384d54f000601b10186c5e929e1f58914def0910aeed38f05fbd9ef02fba2a70198dee370cab725c3bd24e99f16c28b0a9e85068c9d03b4d730000601b101b11eb3200cbd06001a01b101e601000501b101e302000cc12beb098609f8e2bde9e707a5aecfbcc303a8a0e9f8cd01fec6f2e1fb0185ab9dd1e53ccdeac88b24aed9c4ed0c8fc8c1cf0ae5d9869d08f7cff4f303ccc8acdf02fd9ad1d10294abb4b94f000601b1019ef6dd29efa6fd14e5c3a50af290fb05fdcedb02fc9bf301998fdf70eec325cfc124e99f16c9a70aa1a9068c9d03b5e330000601b101c51eb3200cc106001a01b101e201000505f901db02000cc72bf1098609fdc583f7d107a8eeadc6d503a9ecabfd9b01ffc180e4dd0185eb98e5c33ceaf3ffcd24c092b2fb0c95b0e6a90aeaefeccb08fbf4c1a503cea5a49902fed1c0b70295affc8f4f000601b501c3c08b2a83b1eb14efc0830af7addd0680bdfd02fdd2a50199d99971a4d525e1c724e99f16d4910aa69f2a000501b501b501000601b501e31eb3200cc706001a01b501da01000908ca01d902000cc92bf3098609ff90c5fc9f07aa83ccf4db03aab097a9b501ffe9dae5d3018680c1ec8d3cf4ccbce324c5fad7d50c97a8f2c70aeccce48508fdabb08b03ceeef6d702ff8ebad90295dc94814f000601de01cfd8c52a8a8ae514f2e9cd0af98cd30681b8b302fe8f8b0199f1d771b6db25e7c924e99f16d7df27000701de01b7fb02000501de013eed1eb3200cc907001a01de01d8010200000a010101180c23600a0e0a0f0b14110110000000020402032c08136613051817110301020201122c000a0ad7010ccd2bf709860a82a7ca85bb07acae8bd0e703abb7ee81e90280bb8ee7bf0186ab93f9a13d87fdb78f24d1cba1890c9b998b830af086d2f90980998dd703d0829bd3038088af9d0296b4c3e54c000501b5014ce889b92a97bcd914f9bce10afccabf0683ad9f02ff88d7019aa2d371dae725f3cd24e99f16defb28000701b501b98702000601b501811eb3200ccd06001a01b501d3010009048801cd02000cd32bfd09860a878a9093a507afede9daf903ad83b086b70281b59ceaa10186eb8f8cff3da586eed124e3848f970ca181afdd0af59db9a70984bdda8903d1df938d0381bf9e830297b98bbb4f000601ab018cd2e72aabc7c71583b9bf0b81e7a106869cc10380bf89019aec8d7290f92685d324e99f16e9e527000701ab01bad902000601ab019f1eb3200cd306001a01ab01cc01000506ce01cb02000cd52bff098607b1838988ff03adc79bb2d10281ddf6eb97018780b893c93daedfabe724e8ecb3f10ca2f9bbfb0af6fab0e10985f4c8ef03d2a8e5cb0381fc98a50297e5a3ad49000601a80198eba12ab2a0c11586e3890b83c697068796f70380fbef019b84cb72a2ff268bd524e99f16edb327000701a801bb9f02000601a801a91eb31f0cd506001a01a801ca01000506c2010cdb2c85098607b4c2e7939103af92ddb79f0282d884edf90187c0b3a7a73dcbe8e3a924faa5a1ff0ca8e1e0d50afc91978f098a9995a103d485dd850383b3878b0298e9eb8346000601af01bdb4cf2ac6abaf1590dfe70b88e2f9068a86990382b2a1019bce857c868f269ddb24e99f16f89d27000701af01bcf102000601af01c71eb31f0cdb06001a01af01c3010103000701af01b902000ce52c8f098607baad83f9af03b1e5f694a10284a3c6f2c70188ab80c8993dfca395972597aed9c10cb2ba9deb0b84e1ecb10991abbf9f03d6f5f9bb0385e3eab5029ac6e2bd49000501a9014dfaaef12ae7e89115a1afd90b91bdc7068eeaa70384e29f019cc8bb7c868f26bbe524e99f178aa328000701a901bfcf02000501a9013ff91eb31f0ce507001a01a901b801000901a901a302000cf92ca3098603b78ca7cea50287bacafbe3018a809b89fd3edd97f8f325d1c1c8c50cc5eb98970b968396f5099fd0939b03dcd6b2a7038ac5b189029e80d1b143000501a3014ef4a3b52baae1d515c2cfbd0ba2f2e30698b2c30389c29b019ebda77c868f26f7f924e99f17aeaf28000701a301c58b02000601a301dd1eb31e0cf906001a01a301a201020000010700810d9d02000cff2ca909860288b4d8fec5018ac0969ddb3efaa1b0b525e2fab6d30ccbd3bcf10b9b99fda309a3f4dfcd03deb3a9e1038bfc9fef029f859987470006019f0198ece32bbeecc315cccc9b0ba88fc5069ba1e5038af8cd019f86e17c868f2789ff24e99f17b9990d87f5068c9d03c6dd300005019f0140fb1eb31d0cff07001a019f019c010200000d9902000d832cad09860289868d80b1018aeae8aaef3f8dd2aae125eecb80870ccfc3d5ad0b9ed3ec9709a6e2bd9903dfc6cedd038cf694b3029fddc8eb019ff3f1ab4fb19dd72bcc9eb715d39faf0babcdb10593e8ff038bf299019fb7dd75c28927968324e99f17c0b50ad7bb068c9d03ade301d4e56fbb418f1eb31d0d830c9f0a910983038101e701a5694d372321150f0b07050301130d98010201a200390101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block16 (.nil))
      31 161 0xe890200052001ff021206030202021b16020e1418261402010101121500054001f90100050601e90100050601e30100050601dd0100050601d90100052801d5024201021b17190f0203020101180f0204030507050101020201011a050200000dcd2300050601cb0100050601c50100050601b90100051d01a5020c1a061c08101132020714010c050da3020300000d9d020100000d99020120003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block17 (.nil))
      31 223 0xe890200051a01ff020803331619260405010a0f010c0f00054701fb0100050601e90100050601e30100050601dd0100055001db020e0901010e0a1806521f01010c050dd91200053301d5021f0a010e0f01180f07190118061b0f0110050200000dcf020c07050128211503280106011001070110050dcd2e00052301cd0100050601c5020100000dbb020611051a090c5c1f013007120c050db91800051d01a50215020204121009310302010108101810010812050da318000517019f021f18260306011619080c05010c050d9d020300000d9b02011a003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1559,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2277 0xe8302000caf2bd1098615c2bd82dadf09e484bbb4f1079694abc8f503a1ac93e6fb01fab48bf0fd01839598c1a33bcfb9d7ed23e2efb4db0bf6a591c90acf97f2ab08eae28fdd03c587fbb902f8f6859f028feb96ef56000501dc014bb19ad32997ffcb14c7cd8b0ae2bad505f1929d02f7f8dd0196d0b96fcc8d2599af24d19716a8e90a92c7068c9d03b0ed31000501dc013deb1eb3210caf07001901dc010e82010200000b083527040517010f040202010b0102010402041400000002150b08031d1803030d05010c2b000b09ff01bd2bdf098609ef8de6dba3079ea3dcb1ef03a584ccf3e101fccfc7df870184a9d6abd93c92f8d9d7248baee9810c83e4f8ab0adb9ac3f108f4e297a703c988ebfb02fca0dd8d02929ef3fd4b000601b10186c5e929c6cfd114def0910aeed38f05f7e6e702fba2a70197fafb70cab725c3bd24d19716c28b0a9e85068c9d03b4d730000601b101b11eb3200cbd06001a01b101f101000505c101ed02000cc12be3098609f2a2e0e69f07a0ccd886db03a68bcaf7b501fda0c6c7d30184d48cca8d3ca69cfee32496f7e5d50c87d2ccc70aded2928508f7cff4f303ca9bb0d702fd9ad1d10292f6ea814f000601b1019ef6dd29d3f8e514e5c3a50af290fb05f9dab302fc9bf30198abd770eec325cfc124d19716c9a70aa1a9068c9d03b5e330000601b101c51eb3200cc106001a01b101ec01000501b101e502000cc72be9098609f78297f6d907a48a91c5fd03a7d687fcf301fe9a84e4c5018593ddf7db3cc393b6b524a8a5a0d30c8db78af10ae3e5c7a308fbf4c1a503cbf797e102fed1c0b70293fadb874f000601b101c3c08b29e7f6c314efc0830af7addd05fcc7e502fdd2a50198f4e171a4d525e1c724d19716d4910aa69f2a000501b101b501000601b101e31eb3200cc706001a01b101e4010005049001e302000cc92beb098609f8ccd4fc9707a59ecfb0b303a899c6fedd01fec2c498eb0185a8f986f53ccce5c8fb24ae89defd0c8fadf4ff0ae5c1aead08fdabb08b03ccc0ba8f02ff8ebad90294a6d6894f000601ae01cfd8c529eecb8d14f2e9cd0af98cd305fdc1cb02fe8f8b01998d8f71b6db25e7c924d19716d7df27000701ae01b7fb02000501ae013eed1eb3200cc907001a01ae01e201020000000ccd2bef098609fbe1cf879307a7c7cb859f03a9a0c582b101ff93c381b70185d3afa5a93ce089ee8724b9d2dbd10c939bc99b0ae8f8fcc10980998dd703cdd2feeb038088af9d0294fecc8d52000501b1014ce889b929fbf4a114f9bce10afccabf05ffb59702ff88d70199bdeb7bb58725f3cd24d19716defb28000701b101b98702000601b101811eb3200ccd06001a01b101dd01000504b801d702000cd32bf509860a80c18697cd07ab8584c4c103aaeb8287ef02808d819ea901869380d2f73cfd80a5d924cb8096cf0c998087c50aee8cb1df0984bdda8903cfaee5f50381bf9e83029682bd934f000601b1018cd2e72a8ff1ff1583b9bf0b81e7a10682a2c90380bf89019a86f57bb5872685d324d19716e9e527000701b101bad902000601b1019f1eb3200cd306001a01b101d601000505db01d502000cd52bf709860a828bc39d8b07ac99c2aef703abaec189d90280b5c0d2cf0186a89be2913d86d2b89f24d0e4d4f90c9af6f1d30aefe898e90985f4c8ef03cff888a30381fc98a50296aeb8954f000601d60198eba12a96c6c91586e3890b83c69706839caf0380fbef019a9fa37bb587268bd524d19716edb327000701d601bb9f02000601d601a91eb3200cd506001a01d601d4010200001b040233091e020204011615100a03140005140110091031210101042a020d05030202011011000a05c9010cdb2bfd098607afd6fbee9903acf8fe8f970281aefeefc10186e7ed8fdf3da3c8eff124e2928ff70ca0dbaffd0af4fbce87098a9995a103d1d3efad0383b3878b0297b2a99b46000601ab01bdb4cf2aaac4a71590dfe70b88e2f9068689e10382b2a1019ae8ad7bb587269ddb24d19716f89d27000701ab01bcf102000601ab01c71eb31f0cdb06001a01ab01cd010100000dc302000ce52c87098607b5bdb182a703afcab998a90282f9bbf4ff0187d1f4dbe13dd3e3cccf24ff88c7c90caaadc2c30afdc6d1b90991abbf9f03d4c29b930385e3eab502998e90a54f000501a9014dfaaef12acbeb9915a1afd90b91bdc7068aeadf0384e29f019be2937bb58726bbe524d197178aa328000701a901bfcf02000501a9013ff91eb31f0ce507001a01a901c201020000010700810dad02000cf92c9b098603b4edafaacd02868eb5fffb0189a683f3e53eb499868b25b8f5b6ed0cbdd1e7cf0b8edcd89d099fd0939b03da9ef2df038ac5b189029cc5deb94d000501a5014ef4a3b52b8eb8fd15c2cfbd0ba2f2e30694acdb0389c29b019dd5df7bb58726f7f924d19717aeaf28000701a501c58b02000601a501dd1eb31e0cf906001a01a501ac01000501a501a702000cff2ca1098603b6b7ecb08b028787f49ced0189e5d5a1b33ed18fbddd25caa2f1eb0cc3b6a5f90b93f08dbb09a3f4dfcd03dbfad9e9038bfc9fef029dc9cfbf43000601c40198ece32ba2b6db15cccc9b0ba88fc506979a8d038af8cd019e9ee97bb5872789ff24d19717b9990d87f5068c9d03c6dd30000501c40140fb1eb31e0cff07001a01c401a6010200000d0101020d5f4b22301f0f0101010e00000033030927100303011e1307120c24000a02bf010d832ca509860287d8f385b9018a908bbfe73ee4b3e2e925d5ebeebf0cc7a3fa950b97a7dbcf09a6e2bd9903dd8d9ec5038cf694b3029ea1c5c33a0006019c01b19dd72bafdfef15d39faf0babcdb106998dd9038bf299019ecfc575c28927968324d19717c0b50ad7bb068c9d03ade3300006019c018f1eb31d0d8306001a019c01a1010005019c010d852ca70986028881b2b9df018aa5a6cf813eee85f5af25dbd0ace90cc99ae4a30b9983c2d909a899abff03ddd6c0f3038db38ed5029ecdc0c5019f8bb2834fbdb6912bb6b4b915d6c8f90badaca7069a87bf038caeff019ee7f375d48f279c8524d19717c4830ad98d068c9d03aea501d4e56fbb41991eb31d0d850c970a910983038101e701a5694d372321150f0b07050301130d9f0101019900330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1559,2,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 171 0xe99020005060193010005060189020100000e850700052001f30211050101180931040102071718070b0202041400063e01ed0100050601e70100050601e30100050601df0100050601d70100050601d50100052001cf020602070c1f05301824020102020f00053001120100053001c30100050601ad0100050601a7020100000da3020101180738020501011817080602020101020101010116050200000da1020127003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 198 0xe990200052101950201030101022c0710661a180d0a090d0410050e93020300000e89020100000e852200051d01f30209020101012b0401900b25060b08011100063a01ef0100050601e70100050601e50100050601df0100050601d90100050601d70100051c01cf020c100702481818090103040202040e1100053d01c30100051f01af022003371f0a40050317490d0a01010e050dad020300000da7020100000da30211040707210f1e04030201110326070910050200000da102013a003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1553,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2538 0xe9b02000ca32bbf098615a389d8d0b509d5e1bfc7bb078bd8c89ae7039ccb9597e901f7c6d9c1bf0181d5e5dfa13af8b9f18f23aed5f7890be4f1fd830abfd8c8f908e298f6f903bff2edd302f688a7d3028cdec1e57a93d88b4ae887f728dbf2d914b3d3cf0ad8819105e8c79f02f58bf90194f4d36edfe924f5a324bf911693950a88db0185000513b201c901000601b701af1eb3210ca306001a01b7019a01000501b7019102000cab2bc7098615b0f8d0eced09dc88a4e0830790a89af9cf039ed88ca08101f8e887ace70182aaa8b5f93b9eefbbb723c5dcbda10becc9bf8b0ac6c4b49108e7f4b29103c296e6db02f7fc90db028e8dd79d55000601b70198e9df28f6b7f114c0f9f70adefce905ecacc702f6ff910195d5db6fa881258dab24bf9116a1cd0a8fa3068c9d03afe130000601b701d71eb3210cab06001a01b70190010200000e8b02000caf2bcb098615b7f08cfb8909df9bd7aca70792d084a983039fdec7e48d01f9b8dea2bb0182d4c9e1a53bb28aa0cb23d19fe0ad0bf0b5a08f0ac9faa9dd08eae28fdd03c3a8e39f02f8f6859f028ee5a1f95b000501b1014bb19ad32983dabd14c7cd8b0ae2bad505ee9f9b02f7f8dd0196869f6fcc8d2599af24bf9116a8e90a92c7068c9d03b0ed31000501b1013deb1eb3210caf07001901b1010e8a02000501b101f902000cbd2bd9098609ea9fc8b7a5079adbb58ef903a3b59892b701fbd38ebea10183e8beb8ff3bf5a882d123f9cb9b970bfdeeb3dd0ad5f785a708f4e297a703c7a7d78d02fca0dd8d029197e7bb4f000601b10186c5e929b293c714def0910aeed38f05f4f0c102fba2a70197b08d70cab725c3bd24bf9116c28b0a9e85068c9d03b4d730000601b101b11eb3200cbd06001a01b101f801000501b101f502000cc12bdd098609edb2fb83c9079d839ebead03a4bbd3d6c301fca3e5b3f5018492dfe4ab3c88c2e7e524858ebea30c81da94e10ad9acfaf308f7cff4f303c8b9d3d102fd9ad1d10291efb2974f000601b1019ef6dd29bfb69314e5c3a50af290fb05f6e39502fc9bf30197e0d170eec325cfc124bf9116c9a70aa1a9068c9d03b5e330000601b101c51eb3200cc106001a01b101f401000501b101ed02000cc72be3098609f29086f5ff07a0befcc5bb03a685acfcd501fd9ce7e4b30184d291e5ad3ca5aaffc32496b3b2f50c87bbe6a70adebdeba508fbf4c1a503ca94ceb702fed1c0b70292f2e2a14f000601b101c3c08b29d3aa8514efc0830af7addd05f9cf9302fdd2a50198a9b771a4d525e1c724bf9116d4910aa69f2a000501b101b501000601b101e31eb3200cc706001a01b101ec010200000deb02000cc92be5098609f3d9e09c9107a1d2f19d9503a6c8cadedb01fdc5939f9d0184e7a2bb833caef8b28d249c9584bb0c89b1d6e90ae098e68b08fdabb08b03caddccd902ff8ebad902939ec7cf55000601ae01cfd8c529d9fbab14f2e9cd0af98cd305fac8bd02fe8f8b0198c1d97af8a125e7c924bf9116d7df27000701ae01b7fb02000501ae013eed1eb3200cc907001a01ae01ea01000602e301cd2be9098609f6ed92e8b507a3fadaccc903a7cf86a2e701fe95ea94f1018591c3e6af3cc29397a124a7d8a7c70c8d9db7ed0ae3cedbd70980998dd703cbefc99d038088af9d0293f692ab4b000501b5014ce889b929e79df714f9bce10afccabf05fcbb9102ff88d70198f29d7af8a125f3cd24bf9116defb28000701b501b98702000601b501811eb3200ccd06001a01b501e501010000010700810ddf02000cd32bef098609fbca9edaeb07a7b6b8d3d703a998dfc8f901ff8eecc5af0185d0f5e7b13cdefbaeff24b8fd9c990c92ff89b30ae8dfcc890984bdda8903cdcac4830381bf9e830294f9c2b559000601ae018cd2e729fb91e91583b9bf0b81e7a105ffa78f0380bf890199bb837af8a12685d324bf9116e9e527000701ae01bad902000601ae019f1eb3200cd306001a01ae01de01000602df01d52bf1098609fd93f880fd07a8caadabb103a9dbfdaaff01ffb79880990185e686bd873ce8c8e1c924bedeeddf0c94f4f9f50aeabac6ef0985f4c8ef03ce93c2a50381fc98a50295a5a7e34b000601b10198eba12a81e38f1586e3890b83c6970680a0b90380fbef0199d3a57af8a1268bd524bf9116edb327000701b101bb9f02000601b101a91eb3200cd506001a01b101db01000506ef01d502000cdb2bf709860a81f183f3b307ac868bb2bf03aba5d6d1910280b09ab0d70186a5b8be893d85b0f9a724d083e2b10c9ad6cbbb0aefcbb7a1098a9995a103cfeebd8b0383b3878b0296a8d7ed4f000601a801bdb4cf2a95d7811590dfe70b88e2f906838cb70382b2a1019a9c8b7af8a1269ddb24bf9116f89d27000701a801bcf102000601a801c71eb3200cdb06001a01a801d401000506dd010ce52c81098607b1e9d2e98103adf5ebbbaf0281f9f3d6e901878f8beab73db5b3f69924ecebfa8f0ca4a3fe850af8929d9f0991abbf9f03d2dbb4b50385e3eab5029883d2d346000501a2014dfaaef12ab6edbf15a1afd90b91bdc70687eb890384e29f019b95b57af8a126bbe524bf91178aa328000701a201bfcf02000501a2013ff91eb31f0ce507001a01a201c901000502f4010cf92c95098603b396958feb02858da6a38d0188e2b2c3933e95b9effd25a6bca9cb0cb7bee3990b899fe99b099fd0939b03d8b5a389038ac5b189029bb9c89f40000501d2014ef4a3b52af99abb15c2cfbd0ba2f2e30691a8ad0389c29b019d88897af8a126f7f924bf9117aeaf28000701d201c58b02000601d201dd1eb31e0cf906001a01d201b3010100001708030101213a03010123010b010f04040212000000160401100701461a0b0b021501010101102c000a03ea010cff2c9b098603b4dfeeb5fd028686a8d3cb0189a1e4c4953eb2a287db25b7e19e9d0cbda0b4df0b8eb0d9cd09a3f4dfcd03da909def038bfc9fef029cbcf8a940000601a20198ece32b8d8ead15cccc9b0ba88fc5069494ab038af8cd019dd0ef7af8a12789ff24bf9117b9990d87f5068c9d03c6dd30000501a20140fb1eb31e0cff07001a01a201ad01010000000d832c9f098603b5e6a9fa890286d6ffc99f0189cc85efc13ec5bcecef25c3a4c1a90cc18c95e30b91e6cf9909a6e2bd9903dba29ab3038cf694b3029d94c385460006019f01b19dd72b9ab0f915d39faf0babcdb1069686ff038bf299019e81b375c28927968324bf9117c0b50ad7bb068c9d03ade3300006019f018f1eb31e0d8306001a019f01a9010100000da702000d852ca109860286ffab84890189e196c5973ecf8a9fb925c98692ef0cc38286a50b93c1c9ff09a899abff03dbeb98d5038db38ed5029dc0a8b3019ebd82c54fbdb6912ba1829f15d6c8f90badaca7069780a9038caeff019e99d57af8a1279c8524bf9117c4830ad98d068c9d03aea501d4e56fbb41991eb31d0d850c910a910983038101e701a5694d372321150f0b07050301130da6010201a2003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xead0200051e01a1021a0801161a170215030920140602030110050200000e9b190005060191020100000e8d0700050601fb0100050601f50100050601ed0100050601eb0100050601e70100050601df0100050601dd0100050601d70100050601cb0100050601b50100051c01af020b040204034817011f0e0b0f01010e050200000dab020100000da902011f00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xead0200052001a10215020b101106111c020101220e02070c1200077d010e9d020005060191020100000e8d0700050601fb0100050601f50100050601ef0100050601ed0100050601e70100052101e1021d030c0c112c0402020328190402010110050ddf020300000ddd1c00050601d70100050601cb0100050601b50100052001af02101d0803102016011504180906020202030112050200000dab020100000da902012300430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1555,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block18 (.cons rankEight1155Head1297component_01Block15 (.cons rankEight1155Head1297component_01Block12 (.cons rankEight1155Head1297component_01Block9 (.cons rankEight1155Head1297component_01Block6 (.cons rankEight1155Head1297component_01Block5 (.cons rankEight1155Head1297component_01Block21 (.cons rankEight1155Head1297component_01Block20 (.cons rankEight1155Head1297component_01Block19 (.nil))))))))))
      31 596 0xc9f2bc1098615a6d1b6e0cf09d7b0d38981078cf0bcf5c5039d909bd8ab01f7f090cecd0181ebbfc7d33b82a8c3bd23b4cbc28b0be6eec0d90ac1b9b9db08dfab99ad03c0bde8c902f58eb38f028d8bbedf7aa890f14acfd78328e2dafb14ad80bb0ad4c3a505e9c3ed02f492ad01958dc96ebbdd24e99f24d197168bf90a85b7068c9d03acbd0188000601ba019b1eb3210c9f06001a01ba0197010103000601ba010e9302000ca32bc5098615adcca9df9309dac5cd93fd078f99b8cab1039e9799dbff01f8c18fb799018295f5e6873b95cce8c923c094bedf0beadc94f50ac4f187ef08e298f6f903c1d0ada502f688a7d3028de3b4e37ad08cad4ae887f728f0848f14b3d3cf0ad8819105ebb7b902f58bf90195bea56edfe924f5a324d1971693950a88db068c9d03adc9018b000601b801af1eb3210ca306001a01b801920102000001070081000cab2bcd098615bbc28fdc9b09e0efc1a9f50793ebaff48903a0a595e3a701f9e38d88b10182eae2a2ef3bbc95b2e123d7a6b8870bf2b7bdad0acbe0a49708e7f4b29103c3f5b6dd02f7fc90db028f93a0eb019f8bb2834b98e9df298ad6b714c0f9f70adefce905ef9ed102f6ff9101969fdd6fa881258dab24d19716a1cd0a8fa3068c9d03afe101d4e56fbb3dd71eb3210cab0c970a910983038101e701a5694d372321150f0b07050301130e870101ba00135c010dbf0200050601b90100050601b70100050601b10100050601ab0100050601a90100052201a3020208010202010101304f019808111f010110050da1020300000d97020100000d83020125003b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1549,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2419 0xcab2bc3098615a9f2a6f7f909d8ee91d9b7078dfbb7d2d3039dcfb0c8bd01f89683c58b0181ffacc2d53b8babc19b23ba80c0dd0be8d5c09f0ac387948d08e7f4b29103c182b1af02f7fc90db028db4d0e953000601b70198e9df28e8f8ed14c0f9f70adefce905eab5eb02f6ff910195a4af6fa881258dab24b38d16a1cd0a8fa3068c9d03afe130000601b701d71eb3210cab06001a01b70195010100000e9102000caf2bc7098615b0e7bebba509dc80bfa6cb0790a2bfbeb7039ed5bfe29901f8e6bfee8f0182a9bff6d13b9ebffbdf23c5bffdb90becbfff930ac6bbf9a908eae28fdd03c293fde302f8f6859f028e8bfed55b000501b1014bb19ad328f6978914c7cd8b0ae2bad505eca7ef02f7f8dd0195d4e36fcc8d2599af24b38d16a8e90a92c7068c9d03b0ed31000501b1013deb1eb3210caf07001901b1010e900200050ba501ff02000cbd2bd5098609e780def4d10798ab9af7d503a2aaf4fc9b01fb8092fddd0183bd83ecc33be1c7c8cd23edde91fb0bf9f4dba90ad2b4dbcb08f4e297a703c691c99902fca0dd8d0290bddf8f4f000601ae0186c5e929a4c0eb14def0910aeed38f05f2f6fd02fba2a70196fe9970cab725c3bd24b38d16c28b0a9e85068c9d03b4d730000601ae01b11eb3200cbd06001a01ae01fe01000605e701c12bd9098609ea938cc1e5079ad2a2e3b903a3b18495f701fbd0cfa6e10183e797a0bf3bf4dc839123f99dced70bfddf9a9d0ad5e9c0e708f7cff4f303c7a395cd02fd9ad1d10291958cfb4b000601da019ef6dd29b1df8714e5c3a50af290fb05f4e98102fc9bf30197aecd70eec325cfc124b38d16c9a70aa1a9068c9d03b5e330000601da01c51eb3200cc106001a01da01f901010000031701051318100302033607080101021500050cc501020e160e184404070e010101010e0e000a0cc9010cc72bdf098609eeeed0f5c3079e8ceec58f03a4fa9afcc101fcc9a9e4a70184a6b4aeb93c91badaf7248abce9e10c83bef8cb0adaf8d8d108fbf4c1a503c8fdc89b02fed1c0b702929891dd4c000601ae01c3c08b29c5ccb114efc0830af7addd05f7d48702fdd2a50197f79b71a4d525e1c724b38d16d4910aa69f2a000501ae01b501000601ae01e31eb3200cc706001a01ae01f1010006048d01c92be1098609f0b7e7dc8d079fa0b2bb8103a5bda2c9af01fcf1c7f8e90184bbbe88b73c9b84f89924909cc88f0c85b498850adcd38b9f08fdabb08b03c9c6aeb502ff8ebad90292c3e8d34b000601b101cfd8c529cc9bbf14f2e9cd0af98cd305f8cd8902fe8f8b01988fb57acfdd25e7c924b38d16d7df27000701b101b7fb02000501b1013eed1eb3200cc907001a01b101ef010005048d01eb02000ccd2be5098609f3ca95a9a107a1c7baa6e503a6c3b1e38b01fdc284a1ed0184e5d1bcb33cae99b2dd249bdc84eb0c899ed6f90ae087f0bb0980998dd703cad7fae9038088af9d02939b96bf4f000501ae014ce889b929d9b9db14f9bce10afccabf05fabf8d02ff88d70198bfe97acfdd25f3cd24b38d16defb28000701ae01b98702000601ae01811eb3200ccd06001a01ae01ea01020000000cd32beb098609f8a5d9dcff07a5828688bb03a88cc8c9d501febadedfb30185a4eecaad3ccaf88ac324acfb9ff50c8efeb5a70ae59788a50984bdda8903ccb2adb70381bf9e8302949e9ba152000601ae018cd2e729eda7851583b9bf0b81e7a105fdaa930380bf89019988b77acfdd2685d324b38d16e9e527000701ae01bad902000601ae019f1eb3200cd306001a01ae01e301000508b0010cd52bed098609f9eef0c3c907a695c9fead03a8cfd096c301fee2fcf3f50185b9f8a4ab3cd4c2a7e524b2dafea30c90f3d4e10ae6f1baf30985f4c8ef03ccfb93d10381fc98a50294c9f2974c000601b10198eba129f3f6931586e3890b83c69705fea3950380fbef0199a0d17acfdd268bd524b38d16edb327000701b101bb9f02000601b101a91eb3200cd506001a01b101e1010100000ddb02000cdb2bf3098609fecab4f7a707a9d095e08303aa98e6fd8d01ffdbd7b1bb0185f995b2a53cf1a0ffcb24c3fa99ad0c96d3b38f0aec80d2dd098a9995a103ced5c69f0383b3878b0295ccf6f955000601ab01bdb4cf2a87e3bd1590dfe70b88e2f906818e9b0382b2a10199e99f7acfdd269ddb24b38d16f89d27000701ab01bcf102000601ab01c71eb3200cdb06001a01ab01da01000502da01cf02000ce52bfd098607afb1e9adbd03ace88cfdb30281a4ee98850186e2c5f49b3da19491f524e0d8f1930ca09dd0b10af4c4cfe30991abbf9f03d1c1c5a10385e3eab50297a7a9c749000501af014dfaaef12aa8ef8315a1afd90b91bdc70685eba50384e29f019ae2a17acfdd26bbe524b38d178aa328000701af01bfcf02000501af013ff91eb31f0ce507001a01af01ce01020000010700810db902000cf92c91098607baf590c8b103b286d8fdff0284b79be5990188b5a6f8873e80fab6c9259a96a0df0cb3b28af50b85ccc9ef099fd0939b03d799c3a5038ac5b189029adc8ee353000501a5014ef4a3b52aeb868f15c2cfbd0ba2f2e3068fa5b90389c29b019cd4a57acfdd26f7f924b38d17aeaf28000701a501c58b02000601a501dd1eb31f0cf906001a01a501b8010200000db302000cff2c97098603b3cfefe4c90285aff6a2df0188f4c486813e9dd98eaf25abb5bbe90cb991e9a30b8adbe1d909a3f4dfcd03d8f3f5f3038bfc9fef029bdf93c549000601d20198ece32afef3b915cccc9b0ba88fc5069290bf038af8cd019d9cf37acfdd2789ff24b38d17b9990d87f5068c9d03c6dd30000501d20140fb1eb31e0cff07001a01d201b2010200001e0c0903241a01040301310707050204100000000b010c0d0c1707060a090419180709030501122c000a02cb010d832c9b098603b4d5fefea5028680b2cbe301899ed7b9fd3eb0edc8f325b6f4f8c50cbcfca8970b8e90c6f509a6e2bd9903da85c2a7038cf694b3029cb6c1b140000601a201b19dd72b8c91d515d39faf0babcdb1069482c3038bf299019dcda77acfdd27968324b38d17c0b50ad7bb068c9d03ade330000601a2018f1eb31e0d8306001a01a201ad01000501a2010d852c9d098603b59986cb930286a8d0e0a50189b3e193fb3ebab7e69525bcd4d6f30cbef1c7d10b8feaf9c309a899abff03dacea8c1038db38ed5029ce298a7019e88e2f14fbdb6912b92e0e315d6c8f90badaca70694fbc5038caeff019de5c17acfdd279c8524b38d17c4830ad98d068c9d03aea501d4e56fbb41991eb31e0d850c8d0a910983038101e701a5694d372321150f0b07050301130dab0101019f00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1549,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0xeb10200050601a70100050601a1010005060197020100000e910700050601ff0100050601fb0100051c01f3023a01020402012e010d01050302020e1100055001f10100050601eb0100050601e50100050601e30100050601db0100050601cf0100050601b90100050601b3020100000daf0216013116020e01020301010101181106010904020204030118050200000dad02012900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 183 0xeb30200050601a70100050601a3010005060197010005060193020100000e810700050601fb0100052401f30210050407181107180d03010302010115180c07010602161900056301f10100050601ed0100050601e50100050601e30100050601db0100050601d10100052501bb021504010101180c04082d03180d1b01040101010114050db9020300000db3020100000daf020e040403111c0201180d040718210703050112050200000dad02014200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1543,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2429 0x605ce01ab2bbd0986159fa8e888cb09d486f58fc5078ab8a2d899039c82a7859701f79afde9c10181bef2d5df3aee85c9f123a8b6c5f70be2e7c1fd0abdeba48708e7f4b29103bfa3e1ad02f7fc90db028caf879b51000601b70198e9df28d4daa714c0f9f70adefce905e7c3e102f6ff910194daad6fa881258dab24a18716a1cd0a8fa3068c9d03afe130000601b701d71eb3210cab06001a01b7019d010100000e9902000caf2bc1098615a69ac8dbcf09d797db9e81078cde989ec5039d87f3dfab01f7eb929fcd0181e8f196d33b8190c4bd23b3f0a98b0be6d08dd90ac19eb0db08eae28fdd03c0b4e5c902f8f6859f028d8689df5b000501b1014bb19ad328e1f1fb14c7cd8b0ae2bad505e9b4ed02f7f8dd01958ac96fcc8d2599af24a18716a8e90a92c7068c9d03b0ed31000501b1013deb1eb3210caf07001a01b10198010200000e8702000cbd2bcf098609e292c0d0d30794e2f3d4df03a0dbc09af101fa83d9dcf70182fbebf9e93bc3f6f1c723dbfac4910bf3fe96db0acd919d8108f4e297a703c4b0b4ab02fca0dd8d028fb6d2cd55000601ae0186c5e9299084e114def0910aeed38f05f080d702fba2a70196b3ab70cab725c3bd24a18716c28b0a9e85068c9d03b4d730000601ae01b11eb3200cbd06001a01ae018601000605f501c12bd3098609e5a3a6df8f079788e99b8b03a1e18cf58501fad3ee93830183a5eabadd3bd781ec9323e7b4a7a50bf7e6e2b70ad0c4a9d508f7cff4f303c5c1b8c702fd9ad1d102908dd5914b000601b2019ef6dd299d9cb514e5c3a50af290fb05f1f1e302fc9bf30196e3c770eec325cfc124a18716c9a70aa1a9068c9d03b5e330000601b201c51eb3200cc106001901b2010e810101000001070081000cc72bd9098609e9fcbff4e9079ac1d9c4cd03a3a9bffca301fbcc8ce4950183e4e89c8b3bf3d2a48523f8cafc830bfdc3d4810ad5d0fcd308fbf4c1a503c79afef102fed1c0b702919098f757000601e401c3c08b29b0fff314efc0830af7addd05f4dbb502fdd2a50197abf171a4d525e1c724a18716d4910aa69f2a000501e401b501000601e401e31eb3200cc706001a01e401f90101000027020202081318111602020101030c0c1502010c0c011600000005351d0623000509fd01012d03010c09020101120a000b09f501c92bdb098609ebc4f2fc87079bd4d4a7e303a3eca6a9ad01fbf496ff9b0183f9e7bcc53bfd97e1ab23fea7edcd0bffb7f9ef0ad7aac2fd08fdabb08b03c7e3c0ff02ff8ebad90291bbda994b000601b101cfd8c529b7cbdd14f2e9cd0af98cd305f5d3fb02fe8f8b0197c3ff7a92f725e7c924a18716d7df27000701b101b7fb02000501b1013eed1eb3200cc907001a01b101f701000502df01f302000ccd2bdf098609eed5d98ac3079dfac9ee8f03a4f1f383c101fcc4abb5a70184a3e5fdb93c90a2dbf72489e1d0e10c83a0c5cb0adaddcfd10980998dd703c8f4c59b038088af9d029292dcdd4f000501ae014ce889b929c4e3b114f9bce10afccabf05f7c58702ff88d70197f49b7a92f725f3cd24a18716defb28000701ae01b98702000601ae01811eb3200ccd06001a01ae01f201000602df01d32be5098609f3aef2a09d07a1b3ba97d103a6baa68adf01fdbcca86b90184e2e3dee73cacf393e9249af8a5bf0c88fdb7950adfeaa2cf0984bdda8903cace8bc50381bf9e83029395a0c34b000601b1018cd2e729d8c6ef1583b9bf0b81e7a105faaed90380bf890198bcc57a92f72685d324a18716e9e527000701b101bad902000601b1019f1eb3200cd306001a01b101eb01000502df01e902000cd52be7098609f4f7a5a7bb07a2c6b4fae703a6fd8cb7e901fde4d4a1bf0184f7e2ffa13cb6b8d18f24a0d597890c8af1dd830ae1c3e8f90985f4c8ef03cb96cdd30381fc98a50293c0e1e54f000601ae0198eba129df92d91586e3890b83c69705fba79f0380fbef0198d4d37a92f7268bd524a18716edb327000701ae01bb9f02000601ae01a91eb3200cd506001a01ae01e801000602d901db2bed098609f9d0bebd9507a5ffa5a4a903a8c5bfbf8701fedcf2f2d10185b6e0e0cf3cd389898124b1ebebe70c90cececd0ae6d0bbf7098a9995a103ccf093fd0383b3878b0294c3a5cb4b000601ab01bdb4cf29f2f6971590dfe70b88e2f905fe90f10382b2a101999cfd7a92f7269ddb24a18716f89d27000701ab01bcf102000601ab01c71eb3200cdb06001a01ab01e1010100000dd702000ce52bf7098607abde8b949703ab93bfa0b90280a5a5f9ef01869fdd82f13d82e4bbbf24cebca3d90c9a948bf30aef909bc90991abbf9f03cfdadec30385e3eab502969cebf54f000501a8014dfaaef12a93f1a915a1afd90b91bdc70682ebcf0384e29f019a95c37a92f726bbe524a187178aa328000701a801bfcf02000501a8013ff91eb31f0ce507001a01a801d601020000000cf92c8b098607b79bd6f3f303b0afbee39d0283b68c88ab0187f1d5c7b53de29ba0bb2587dd93bd0cad9f86bf0b808fdaed099fd0939b03d5aff3cf038ac5b1890299cff8c94c000501d8014ef4a3b52ad5e7cd15c2cfbd0ba2f2e3068ca18b0389c29b019c86cf7a92f726f7f924a18717aeaf0d87f5068c9d03c58b31000601d801dd1eb31f0cf906001a01d801bf0101000004040120102301030404011e120909040102120000001c0102041831120102021916020e02010201010101021632000a03ed010cff2c91098603b1f7f1eabb0284aeaad9bd0188b0d3a8e33dfeebd8ad2598f3e89b0cb2fbf8890b859cadeb09a3f4dfcd03d789b9f9038bfc9fef029ad2bcaf40000601a20198ece32ae9cb8b15cccc9b0ba88fc5068f8add038af8cd019ccef97a92f72789ff24a18717b9990ad497068c9d03acdf30000501a20140fb1eb31e0cff07001a01a201b901000601a201832c95098603b2fdbec4cf0284febf8fc90188dad1e9d73e91f6d2f925a4adcbaf0cb6e4c3e50b88cfbabf09a6e2bd9903d89abe95038cf694b3029ba9bef33f000601a201b19dd72af6e2df15d39faf0babcdb10690fbe9038bf299019cff957a92f727968324a18717c0b50ad7bb068c9d03ade330000601a2018f1eb31e0d8306001a01a201b501000501a2010d852c97098603b3c0a4f1d90285a6c9aacf0188efd18a913e9bbc909f25aa8abcf90cb8d8e9d30b8aa980e909a899abff03d8e380a3038db38ed5029bd58095019dbab3b34fbdb6912afdaec915d6c8f90badaca70691f4af038caeff019d97a37a92f7279c8524a18717c4830ad98d068c9d03aea501d4e56fbb41991eb31e0d850c870a910983038101e701a5694d372321150f0b07050301130db30101019f00370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1543,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 149 0xebb0200050601af0100050601a901000506019f010005060199010005060187020100000e830700050601fb0100051e01f9026c0201010106313017011503110202041200063c01f30100050601ed0100050601eb0100050601e30100050601d70100050601c10100051e01bb02170201010118041418460101020f060210050200000db7020100000db502012100430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1543,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 152 0xebb0200050601af0100050601ab01000506019f01000506019b010005060189020100000e830700050601fb0100051e01f902120e18200e1801010414110403090f01101300053e01f50100050601ed0100050601eb0100050601e30100050601d90100050601c10100052001bb021801040201180c0c300d0b1011070302030112050200000db7020100000db502012300430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block25 (.cons rankEight1155Head1297component_01Block24 (.cons rankEight1155Head1297component_01Block23 (.cons rankEight1155Head1297component_01Block22 (.cons rankEight1155Head1297component_01Block26 (.cons rankEight1155Head1297component_01Block27 (.cons rankEight1155Head1297component_01Block28 (.nil))))))))
      15 1012 0xb0a01bb020103000705e901b902000c912ba9098614fcf8ce829b09c4b6e9a3f506fefdc4d6890396e7cde1a701f48afbbab17fedaeb0ef3a8ee6c4e122efa3f6870bcfe1a7ad0aacf0829708d5ab91e303b9d080dd02f1e3dba10288fce6eb78b8dda549faabed2892f4b71495ddb50ac8aaeb05de90d102f0e8e30192e9dd6dbdb324bf9124b38d15f2d709f9f9068c9d03a8d30189000601b601d51eb3210c9106001a01b601b801000505ea01b101000504b401af09861587a8b1a79d09c992add7d30782b890b7df0398b0e4c7f101f583d5f7f70180accbbee93aabc59cc72380c391910bd5c185db0ab1ff9a813b000604b401bbaab3ab04000604b40189ffebcd78f4a5a308000504b401a6e1e103000904b401e0fbd703000604b401b2ab02000704b401b38d02001804b4011a01b301b0010203000604e201b70986159592e0adf509cfb788f1fb078786a08fa7039abd82fba901f6a4cec9ff018180f2a6e13ad1ee91cf2397c28ac90bdd9683c30ab8e8e4b93b000604e201bdcdcc9304000604e2018baec7a579c3dacb08000504e201c19e9903000904e201e4dfdf03000604e201939302000704e201b38d02001804e2011a01b701a5010100000ea102000ca30b000603ac0187f7f1a109d2c9b6bf8f0789ada7fb8b039bc392958501f6f58af3830181ab85dadd3ae582cc9323a381c7a50be180c2b70abc9dc9d508e298f6f903bedf98c702f688a7d3028c85f591019e88e2f14ae887f728cebcb514b3d3cf0ad8819105e6d1e302f58bf90194c3c76edfe924f5a324b38d1693950a88db068c9d03adc90180000603ab01af1eb3210ca30c8d08001801ca01a0010203001603ab010eab02000c972bb30986158ea3a4a5e109cca7a7e2cf0784e18c8ccb0399b7e2cbc501f5d4d4e0c30180d781dd9d3abee9c1d3238c8c8de50bd9aed9f70ab5b6e89508d9cfde9503bcbcf88702f39aca87028ad7e1d1799ca0df4a9ef59b28b48af5149fda930acdc7cd05e2efa302f29f950193e3876df3c524d19724bf9115fdc109feef068c9d03aaa5018b000501e1013cf31eb3210c9707001a01e101aa010200000e0801040115051817192f0e06020314000514011e0909440801010e0a180304020d02011011000a01ba010c9f2bbb0986159c929cc29909d2ce8cfb970789b0deebb3039bc4d9d3dd01f6f682cbeb0181abc4b3f53ae59f8bfb23a392d3fd0be1869bff0abca2d3ad08dfab99ad03bee0f18f02f58eb38f028c86f78979ebf0a74acfd78328ced08d14ad80bb0ad4c3a505e6d4cb02f492ad0194c48f6ebbdd24e99f24bf91168bf90a85b7068c9d03acbd01d4e56fbb3d9b1eb3210c9f0c910a910983038101e701a5694d372321150f0b07050301130e9f010101b000150101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1531,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2284 0xe9702000cbd2bc3098615a8f6efacd909d8b68488d7078dd2a58ef3039dbcd6d89d01f88ae79bab0181f9bc94b53b88d5c3bb23b8b3a8bd0be8918dbf0ac2ca9fed08f4e297a703c0ee8acf02fca0dd8d028da8b9c956000601b80186c5e928e78ccd14def0910aeed38f05ea948b02fba2a701959dcf70cab725c3bd23fcfb16c28b0a9e852a0005129e01d701000601b801b11eb3210cbd06001a01b801960100080eb401000cc12bc7098615afe1e29f8d09dbc3db99e3078ff5f68aaf039ec19eb3a101f8daabebc70182a390ef993b9bcdbe9723c3e1d8c10bebf5f2eb0ac5f9fbb108f7cff4f303c1fdfebb02fd9ad1d1028dfee5bd53000601b1019ef6dd28f4979114e5c3a50af290fb05ec83a702fc9bf30195cdbb70eec325cfc123fcfb16c9a70aa1a9068c9d03b5e330000601b101c51eb3210cc106001a01b1019101000502df018b02000cc72bcd098609e0989df3b50793abafc3c903a08889fbe701f9d1d2e3f10182e1cff7af3bb881b6a123d4e7a0c70bf1cd8aed0acb81c4d708fbf4c1a503c3d5ec9d02fed1c0b7028f80a7ab4f000601ae01c3c08b2987e6f714efc0830af7addd05eeea9102fdd2a50196959d71a4d525e1c723fcfb16d4910aa69f2a000501ae01b501000601ae01e31eb3200cc706001a01ae018a0100050e9f010cc92bcf098609e1df89bbfb0794bd9881a703a0caade9a901f9f9b58bff0182f6baa4e13bc1bdb3cf23dabeb8c90bf3bfbdc30accd9b2b908fdabb08b03c49de69302ff8ebad9028fabbda54c000601b101cfd8c5298eac9914f2e9cd0af98cd305efe1df02fe8f8b0196ad937999ab25e7c923fcfb16d7df27000701b101b7fb02000501b1013eed1eb3200cc907001a01b10187010100000e8302000ccd2bd3098609e4ece0cd870796e0e8fce303a1cef5c4ad01fac8f9dc9b0183a08effc53bd4b5aeab23e5ece8cd0bf7a4a2ef0ad0898dfd0980998dd703c5add9ff038088af9d029081e99955000501da014ce889b9299bb6dd14f9bce10afccabf05f1d0fb02ff88d70196dcff7999ab25f3cd23fcfb16defb28000701da01b98702000601da01811eb3200ccd06001901da010e820200050a9b01040202021b18181305180e09010a0b0202120000000a023309170b0a29011306010c22000b039101d32bd9098609e9c1a3a6d9079a96a2b5fd03a395e18cf301fbc0a0d4c50183dece87db3bf0e9a6b523f6f2b0d30bfcfbbaf10ad590d7a30984bdda8903c785c7e10381bf9e83029183ab874b000601b1018cd2e729af86c31583b9bf0b81e7a105f4b7e50380bf890197a4e17999ab2685d323fcfb16e9e527000701b101bad902000601b1019f1eb3200cd306001a01b101fb01000505e701f902000cd52bdb098609eb888eef9f079ba88af3db03a3d884fab501fbe882fcd30183f3b8b58d3bfaa5a3e323fcc9c8d50bfeededc70ad6e8c5850985f4c8ef03c7cdc1d70381fc98a50291aec1814f000601e00198eba129b5cbe51586e3890b83c69705f5afb30380fbef0197bcd77999ab268bd523fcfb16edb327000701e001bb9f02000601e001a91eb3200cd506001a01e001f801000505e1010101131d29030101250a0307050706100000001408030202060f1c12060c080201192b010202011428000a09b4010cdb2be1098609efdcd1c8f1079eddc4acf503a59ef0c2fb01fcdfa9f4fd0184b1f7bda33c96d99bed248dcf90db0c84c585c90adbf08eab098a9995a103c9a5afb90383b3878b0292b082ef4c000601ae01bdb4cf29c99bcb1590dfe70b88e2f905f8969d0382b2a1019884b97999ab269ddb23fcfb16f89d27000701ae01bcf102000601ae01c71eb3200cdb06001a01ae01f101000601ae01e52beb098609f7beebb3cf07a4b6cee1cb03a7eaa3e6c501fea695bdc301859a8ba09d3cc6858ed324aa8388e50c8e8182f70ae4a7b3950991abbf9f03cc8d91870385e3eab5029487f0d14b000501a8014dfaaef129e9f5f515a1afd90b91bdc705fceca30384e29f0198fc877999ab26bbe523fcfb178aa328000701a801bfcf02000501a8013ff91eb3200ce507001a01a801e501010000000cf92bff098607afe8e3caf703ad818aadd90281b3eccecf0186eab2e6913da4dcf49f24e2eaf8f90ca0f8fdd30af595fce9099fd0939b03d1dcd4a3038ac5b1890297b7cc954c000501ab014ef4a3b52aabaac915c2cfbd0ba2f2e3068698af0389c29b019aeba37999ab26f7f923fcfb17aeaf0d87f5068c9d03c58b31000601ab01dd1eb31f0cf906001a01ab01cf010005059501c902000cff2c85098607b39e9d849103aec7f5f69f0282ab93c6f90187a8f1eea73dc190eca924f3f0c0ff0ca6d095d50afa9dc68f09a3f4dfcd03d3b4c285038bfc9fef0298b98e8349000601af0198ece32abefaaf15cccc9b0ba88fc50688ff99038af8cd019bb3857999ab2789ff23fcfb17b9990ad497068c9d03acdf30000501af0140fb1eb31f0cff07001a01af01c801020000010700810dc502000d832c89098607b5c1edffcd03afccbdd1a30282fad897950187d2c6c98b3dd488e78524ff9ef1830caab4fb810afdcda1d309a6e2bd9903d4c4b5f1038cf694b302998fb9f753000601a501b19dd72acc84f315d39faf0babcdb1068aeeb5038bf299019be2f17999ab27968323fcfb17c0b50ad7bb068c9d03ade330000601a5018f1eb31f0d8306001a01a501c4010200000dc302000d852c8b098603b08ee1bee50283a2babfa30187e7b0f6bd3dddc4e4b32584f689850caca7add70affa58fb509a899abff03d58cafe7038db38ed50299bacff14900050196014fbdb6912ad2ca9515d6c8f90badaca7068be683038caeff019bfae77999ab279c8523fcfb17c4830ad98d068c9d03aea531000501960141991eb31e0d8507001a019601c201020000000d9d2ca309860189e1ad97953ecf94c4db25c98ca99d0cc3848ddf0b93c3b4cd09b9abddc703dbebe6ef03938ec9ed029dc0d7a9019c9dd4b750cfdbc928e4d5cf13f194870ab596d9059e8ea102ebcc81019e99ef7999ab27e49d23fcfb15cafd0aece5068c9d03b4bd01d4e56fbb3be71eb31c0d9d0bfb0a910983038101e701a5694d372321150f0b07050301130da9010100000da5020407010f110c0427060309080c050201ad00370101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1531,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 160 0xebb0200050601b10100050601ab01000506019901000506019301000506018b010005060189020100000e850700052a01fd02080603020202020118181813020318110202030e01020301010101011c1f00051c01fb0100051c01f30204261818181601010602050803010e050200000de71700050601d10100050601c90100050601c50100050601c30100050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1531,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xebb0200050601b10100050601ab01000506019901000506019301000506018d010005060189020100000e850700051601fd020f1a012058090808080b00051e01fb0100051e01f3020b070402012e022d1b070b0f0b02010210050200000de71900050601d10100050601cb0100051d01c70215263204030201010c0a171c0c050dc5020300000dc31800050601ab020100000da702010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block33 (.cons rankEight1155Head1297component_01Block34 (.nil)))
      19 1389 0xee30200050601db0100050601d5020100000ecd0201300115031105011f0f140601010e050ecb020300000ec1022100100bca010804af01e302000c872b8d098614ccd3e0a49b09aebdabe1f506eef1a08c89038fbf8ecba701efd988e0b17dc784caef3989828ae1229f81a0870bb580b5ad0a95868c9708ce98e7e503b1d7aedd02efb2f7f702849ae8eb76a3bba549bdb1cb27b6beb714858dc30abfd09d05d0f6d102eeb8e5019097dd6ce39524a18723fcfb15e0d109f1df068c9d03a5f50189000601b201a31eb3210c8706001a01b201e201000604b0018d2b93098614d6f48ccfe909b391eebbc706f2a6d9c5a3039185fa93ed01f0d0afd8db7e85c3d38539a5b682eb22b086e88d0bbad7cdaf0a9a8dd5bd08d2bdb49703b3af9cbf02f0e9e6dd02859caad976deaad749e1faf927ca8e9d148f8aa10ac4ecff05d3ddbb02efef970190dfbf6d99a724b38d23fcfb15ebbb09f6d5068c9d03a7c70185000601b201c11eb3210c8d06001a01b201d901000604b101912b97098614dddeffc29d09b69fc5ccd306f4caaac0df03928ac1eef101f19ff4a8f77eaf98ade939b8adfdc722bbb598910bbebcb2db0a9dbdb18108d5ab91e303b4bf90ab02f1e3dba10285f2d6cd7785caa349faabed27d798e11495ddb50ac8aaeb05d5ccd702f0e8e301918fab6dbdb324bf9123fcfb15f2d709f9f9068c9d03a8d30185000601cc01d51eb3210c9106001a01cc01d3010100002317022b03021502012b020315040e140007078c010ecb02000c972b9d098614e7ffabedeb09baf488a6a506f7ffe3f9f90393d1adb7b701f2979ba1a17eedd7b5ff39d4e1f5d122ccbae0970bc493cadd0aa2c4faa708d9cfde9503b696fe8d02f39aca870286f498bb55000601b3019ef59b27eae8c7149fda930acdc7cd05d8b3c102f29f950191d78d6df3c524d19723fcfb15fdc109feef068c9d03aaa530000501b3013cf31eb3210c9707001a01b301ca010006049d019f2ba5098614f5d591d2d309c18fb6c8bd06fcc785f0f10395dabcedbf01f3b6a4c1d97fc180ebc739fad1eb8922e397c09f0bcbdd95b50aa9a4b1af08dfab99ad03b8b6e5e502f58eb38f0288a0f0a350000601b301cfd7832884fdcf14ad80bb0ad4c3a505dc91f902f492ad0192b6e56ebbdd24e99f23fcfb168bf90a85b7068c9d03acbd30000601b3019b1eb3210c9f06001a01b301bf010005049e010ca32ba9098614fcc084c58709c49d8dd9c906feead6ecad0396df84c8c301f485e991f57fead5c6ab3a8dc9e5e522eec5f0a30bcfc1fae10aacd48cf308e298f6f903b9c6d9d102f688a7d30288f79c9751000501b7014ae887f72892889314b3d3cf0ad8819105de819502f58bf90192e6d16edfe924f5a323fcfb1693950a88db068c9d03adc931000601b701af1eb3210ca306001a01b701b9010100000eaf02000cab2bb10986158a95eaa9ef09cab8bbfbe10783b1f8e3a50398e893fecb01f5a4f2b2ad0180bdfefbf33ab3b9db9d2385a2d0ab0bd78bc5b90ab3b3c3fb08e7f4b29103bbe6c1a902f7fc90db028aa3f3ff5b000601b40198e9df28ac9d9b14c0f9f70adefce905e1dfcd02f6ff910193c6a96fa881258dab23fcfb16a1cd0a8fa3068c9d03afe130000601b401d71eb3210cab06001a01b401ae01020000000caf2bb50986159180dd9ca309cdc6938ced0785d5c9dee10399ecdbd9cf01f5f4b782c90180e7d3d6d73ac6b1d5f92390d180af0bdaf0aae50ab6e39fbf08eae28fdd03bcf6b59502f8f6859f028afa9ff3019c9dd4b74bb19ad328b9a7df14c7cd8b0ae2bad505e3cee902f7f8dd0193f6956fcc8d2599af23fcfb16a8e90a92c7068c9d03b0ed01d4e56fbb3deb1eb3210caf0bfb0a910983038101e701a5694d372321150f0b07050301130ea9010101b700230101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1523,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2098 0x190f021d1a0f0403010118180c07020410000808d4010e9302000cc92bc7098609db9b98bbf3078fd89abcff039eb3ddbed101f8d29ebf9701829ef1bfc93b99d6bfe723c2cdbff10bebc4bffb0ac5cdfce108fdabb08b03c1efa9cb02ff8ebad9028df5ffad50000601ae01cfd8c528f2ecc114f2e9cd0af98cd305ebeaf702fe8f8b0195c8cb78c8a325e7c923e4f316d7df27000701ae01b7fb02000501ae013eed1eb3200cc907001a01ae019201000602df01cd2bcb098609dea6e5cedf0791faa8b19b039fb7ccc4f501f9a1adf6930182c8aaabcd3bacc1e5a323cdf4a3950befa6e1870ac8fbb7c50980998dd703c2febd97038088af9d028ecbf1c14b000501b1014ce889b928ffeea514f9bce10afccabf05edd8f302ff88d70195f89778c8a325f3cd23e4f316defb28000701b101b98702000601b101811eb3200ccd06001a01b1018d010100000e8702000cd32bd1098609e2f899ab810795adbd9fc503a0fdb38eab01fa988588cd018386bfcdd33bc8e2ddbd23deeeb88b0bf4fa92d90acdffcfdb0984bdda8903c4d59ac90381bf9e83028fccdcdf55000601ae018cd2e72993b0fb1583b9bf0b81e7a105f0bded0380bf890196bfc978c8a32685d323e4f316e9e527000701ae01bad902000601ae019f1eb3200cd306001a01ae01860100050a9a010cd52bd3098609e4bdfff4b70796bec499d303a1bfaad1bd01fabfcce48b01839b9c83d53bd298b09b23e4c1e9dd0bf6eba39f0acfd6ad8d0985f4c8ef03c59ce4af0381fc98a5028ff7d5e94c000601b50198eba12999f1ed1586e3890b83c69705f1b4eb0380fbef0196d7af78c8a3268bd523e4f316edb327000701b501bb9f02000601b501a91eb3200cd506001901b5010e83010104000701b501fd02000cdb2bd9098609e98fb3d0d90799f1d987fd03a385919af301fbb6a3f6c50183d9b1a5db3beeb9a8b523f5bbfed30bfcbed4f10ad4dac5a3098a9995a103c6f3c1e10383b3878b0290f8c1874f000601b501bdb4cf29adb4c31590dfe70b88e2f905f499e50382b2a101979ee178c8a3269ddb23e4f316f89d27000701b501bcf102000601b501c71eb3200cdb06001a01b501fc010009068801f102000ce52be3098609f0ecb4bfe7079fc6fbeac303a5cee6eacd01fcfc8abffb0184c0ffb3e53c9dc5c68b2491dcf6ed0c85f4a7cf0add8c989d0991abbf9f03c9d9b2df0385e3eab50292cf9eb94f000501d6014dfaaef129cdf8fd15a1afd90b91bdc705f8ecdb0384e29f019895df78c8a326bbe523e4f3178aa328000701d601bfcf02000501d6013ff91eb3200ce507001a01d601f001020000120c3012060b0a3a0701020201010314000514011802020304010c3f0e0302201019010f000d01d201f92bf7098607aaf1c1afcf03aae2928a81028087d7d2e70186909bcff93cfbde81b724ca9ee7a10c98dfcd8b0aedefbe91099fd0939b03cfa594db038ac5b1890295fcd99d45000501d2014ef4a3b52a8f81f115c2cfbd0ba2f2e3068292c70389c29b019a83db78c8a326f7f923e4f317aeaf0d87f5068c9d03c58b31000601d201dd1eb31f0cf906001a01d201d901000501d20103170106121815031334020c0000000119240c0a05030101020243010202011020000a06e8010cff2bfd098607aea4d69df903aca7f8d3b70280feaee5a10186ceb0f1ff3d97fef9d124db98fc970c9eb2fedd0af2f3d6a709a3f4dfcd03d0fbf28d038bfc9fef0296fdc4bb46000601ab0198ece32aa2c4c715cccc9b0ba88fc50684f7c1038af8cd019acb8d78c8a32789ff23e4f317b9990ad497068c9d03acdf30000501ab0140fb1eb31f0cff07001a01ab01d3010100000dcf02000d832c81098607b0c6e4929503adabe7d9db0281cdbe9c9d0186f7e9de833daaea9f8d24e6bfdfbb0ca2959fe90af6a1918b09a6e2bd9903d28b85d9038cf694b30297d3b6cf4f000601af01b19dd72aafc6ab15d39faf0babcdb10686e5bd038bf299019afad978c8a327968323e4f317c0b50ad7bb068c9d03ade330000601af018f1eb31f0d8306001a01af01ce01020000010700810dcd02000d852c83098607b1d7eb8ca303adeddf9ced0281f585f7db01878cc694853db49ff1eb24ec93918d0ca486b0af0af7f7eebd09a899abff03d2d2cfbf038db38ed50297feafd9530005019c014fbdb6912ab6879d15d6c8f90badaca70687dcbb038caeff019b92bf78c8a3279c8523e4f317c4830ad98d068c9d03aea5310005019c0141991eb31f0d8507001a019c01cc01020000000d9d2c9b09860285cfe2c1c30189859b9c9d3ea5a3d2d325affbe4e50cbad3f6f70b8c88cf9509b9abddc703d9adc58703938ec9ed029c81dcd1400006019601cfdbc928c9b1e70700090196019e8ea1030006019601b08778c8a327e49d080007019601ece5068c9d03b4bd0800090196011d0d9d03001a019601b301000502da010da12c9f09860189aed488a13eb88ef88f25bba2c8890cbeb698830b8fb689f909bc99bb9303dabcd8d3039488beb1029cd7cee534000601c401e88cbd28d5d4b307000901c4019fd8f503000601c401dfd378c8a327f0a108000701c401f089068c9d03b5c108000901c4011c0da103001a01c401af0101000022011819180f030103010923170201020101120000000b090202110124120a09020219051312030201011430000a0197010da32ca109863ec1c4caed25c0f5f9db0cc0a7a8c90b918ce7ab09bdd0a9f903db84a2b90394c5b8d3029d82c7ef019bb5958f50f4a4f728dbe5d913e3eddf0aae9b8105a0be9f02e9d8e9019df7b978c8a327f6a323e4f315bcc50af1db068c9d03b68301d4e56fbb3bbf1eb31b0da30bf30a910983038101e701a5694d372321150f0b07050301130dad0101018d002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1523,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0xec702122d030b0802010101141f0c02081100050195010ebb0200050601b70100050601a301000506019f010005060197010005210195020d050116032f5521010218210c01010210050e93020300000e8f1c0005060187020100000e850700056c01ff021f020f6c180b0901010101010c050dfd1200051d01f30218280811071104010117130601120102030112050df1020300000ddb021a01013020090202072c0d0802020e2e00051c01d50215043201180e010101020203180f130b0101010114050200000dd11d00050601cd0100050601b50100050601b1020100000daf02110645130101020202101a0715040e05021900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block37 (.nil))
      26 2070 0xf8102000bfb2af9098614aabda1e897099ef8f88cb906e3bf8ba2dd038aa8a8849301eccbb1cfa57bf6dd84fb38aaaaa59521e699aff30ba288bad10a8497c2c308c5cfcf8103ac87ebc102ecc59aab0280eb8da774df9da948f49eef26f589e313f194870ab596d905c7cac502ebcc81018ea8c16bf6f123fcfb23e4f315cafd09e7f3068c9d03a2d1018a000501b5013be71eb3210bfb07001901b5010f800200050ae401ef02000c872b85098614bef09efe9309a89bdfc4fd06eaa5b4ffb1038db3f596ff01eeb8dff4997cf387c98738e2ec95c922888dd9df0badaf9df50a8e9ff2ef08ce98e7e503afb5a6a502efb2f7f70282ece3e375d4adad49bdb1cb279c8f8f14858dc30abfd09d05cd94b902eeb8e5018fb7a56ce39524a18723e4f315e0d109f1df068c9d03a5f50189000601b201a31eb3210c8706001a01b201ee0100060c9d018d2b8b098614c989ddc99109aced93a19f06edd8c9eddb038ef9dbe0b501efafb786d37db19ceb8d38ff8d8de3229987eed50bb382cfc70a93a48b8508d2bdb49703b18c83d702f0e9e6dd0283edcf81768ef5af49e1faf927afd1e5148f8aa10ac4ecff05cff9b302efef97018ffed76d99a724b38d23e4f315ebbb09f6d5068c9d03a7c70185000601b301c11eb3210c8d06001a01b301e50100060c9f01912b8f098614cff087a5e509aff8e0b48b06effad7e1f7038ffdcae6d901effec6bdcf7ddad5d7913991f8b39f22a4aed1f90bb6e4f0d30a96d1c5e908d5ab91e303b29b97a302f1e3dba10284c3c19550000501d00149faabed27bcd3c91495ddb50ac8aaeb05d1e7af02f0e8e30190aea36dbdb324bf9123e4f315f2d709f9f9068c9d03a8d331000601d001d51eb3210c9106001a01d001df01010000260a090518160101090f16020b01090201011218000701e4010ed702000c972b95098614da89c5f0e309b4ca9490ad06f3adecd0a10391c3b1b08f01f0f59dd0897e98eaf99739ae99abb922b5a8e6ef0bbcb8a2a50a9bd5ddff08d9cfde9503b3f1f4d502f39aca870285c4acb355000601e3019ef59b27d0969f149fda930acdc7cd05d4cca902f29f950190f5d56df3c524d19723e4f315fdc109feef068c9d03aaa530000501e3013cf31eb3210c9707001a01e301d601020000150a021b0c0c13051103011b1404140301011200000006010802010106120c0c17601c1530012b000c01e1019f2b9d098614e7d699aa8b09bae1aeb68506f7f288b8d90393cb8fbcd701f293bcbe817eebdcd19f39d3eff6b122cbf6adb70bc3fce4bd0aa2b0d3c708dfab99ad03b6909bed02f58eb38f0286f090db50000601e101cfd78327ea99e714ad80bb0ad4c3a505d8a8a102f492ad0191d4ed6ebbdd24e99f23e4f3168bf90a85b7068c9d03acbd30000601e1019b1eb3210c9f06001a01e101cb01010000200e021806110113051818020c0104140005140106100301010a0e18092301032f0d07061011000a08c0010ca32ba1098614eebcc386df09bdecfbc8f106fa9496acf50394cefec2fb01f2e2cbf4fd7f9595bda339e6db9bed22d79d90db0bc7df85c90aa5de8eab08e298f6f903b79fafb902f688a7d30287c682ef51000501b6014ae887f727f79bcb14b3d3cf0ad8819105da969d02f58bf9019284b96edfe924f5a323e4f31693950a88db068c9d03adc931000601b601af1eb3210ca306001a01b601c5010100000ebb02000cab2ba9098614fc8996c08709c48495eec906fed8b295ad0396d6dccfc301f480eae2f57fe88795ab3a8cb1e6e522edead7a30bcfa3c7e10aacb983f308e7f4b29103b9bdd6d102f7fc90db0288f1e7975a000601b70198e9df28919f9314c0f9f70adefce905ddf29502f6ff910192e3d16fa881258dab23e4f316a1cd0a8fa3068c9d03afe130000601b701d71eb3210cab06001a01b701ba01000501b701b502000caf2bad09861582efc09cdb09c78fe381b50780fac089c90397dacbd5e701f4cffa99f1018091c081af3a9f9d8ca122f991bac70bd385e8ed0aafe6bed708eae28fdd03baccea9d02f8f6859f0289c7d9ab55000501b7014bb19ad3289ea0f714c7cd8b0ae2bad505dfe09102f7f8dd0193939d6fcc8d2599af23e4f316a8e90a92c7068c9d03b0ed31000501b7013deb1eb3210caf07001a01b701b4010200000ea302000cbd2bbb0986159ad5d2a18109d1f8b183af0788f1f0e0ab039ba890abe501f6e4f09aa30181a2c6fbbd3ae194cfb323a0d996850be09ddcd70abbc5ccb508f4e297a703bec1eee702fca0dd8d028bf4a8f15b000601b40186c5e928cbe79514def0910aeed38f05e6a18302fba2a70194b9e770cab725c3bd23e4f316c28b0a9e85068c9d03b4d730000601b401b11eb3210cbd06001a01b401a201020000000cc12bbf098615a1bbfbfdd509d583fe969b078b93fed4c7039cabffb28901f7b3ffd19f0181cbffe7c13af3fff4ef23abfff9a90be3fffde30abef3879908f7cff4f303bfd182b302fd9ad1d1028cca9b8558000601ae019ef6dd28d8e8f914e5c3a50af290fb05e88eff02fc9bf30194e9b370eec325cfc123e4f316c9a70aa1a9068c9d03b5e330000601ae01c51eb3210cc106001a01ae019d01000501ae010cc72bc5098609d9d5b1f2bd078ec793c2f1039df1e5fbbf01f8aad6e3d901828a9589c73b90a0ed8923bcfa8e9f0be9d3afb50ac3f79faf08fbf4c1a503c1a7dfe502fed1c0b7028dcb86a3019bb5958f4cc3c08b28ecabcf14efc0830af7addd05eaf3f902fdd2a50195b0e571a4d525e1c723e4f316d4910aa69f068c9d03b7b501d4e56fbb3ee31eb3200cc70bf30a910983038101e701a5694d372321150f0b07050301130e95010101ab00310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1523,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 270 0xec702111f0e261001110a210803050c050200000ebd1600050601b70100050601a501000506019f0100050601970100052501950218190730120102031305160101020b070201010114050e93020300000e8f200005060189020100000e850700056801ff020a010619144c0f0204030a0d01010e050dfd1400051901f30205040402144902011910070116030e050df11400054d01db0202040202020e0b181376041b170109070702121500051601d5021602271a08060d010103181d13010e050200000dd11700051d01cf020635027818180b0d040b01090c050dcd020300000db51800050601b1020100000daf02170d100414181106011817010309010406021205021d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block32 (.cons rankEight1155Head1297component_01Block29 (.cons rankEight1155Head1297component_01Block30 (.cons rankEight1155Head1297component_01Block31 (.cons rankEight1155Head1297component_01Block36 (.cons rankEight1155Head1297component_01Block35 (.nil)))))))
      18 902 0xee50200050601db0100050601d50100053f01cd0202040403160f0a711702060118120610080112050ecb020300000ec1020120000e01011e14010ec9020100000ec302010a000b0789010c8d2b9f098614ebd3d399ed09bcc8f7a38306f99bf188cf039498a7e18101f2c1e4d3e77f83fdeef939def3b2b722d2c59ea10bc6978a8b0aa4ac859108d2bdb49703b6e481db02f0e9e6dd0287a2b49d77d5bad349e1faf927f1e8f1148f8aa10ac4ecff05d9b3c702efef970191f0db6d99a724b38d24a18715ebbb09f6d5068c9d03a7c70186000601b201c11eb3210c8d06001a01b201c701000601b201912ba3098614f2c5b3ecf109bfd9ddb1bf06fbc1e6cefb03959df4bb9501f391f989f37fadfcafed39f1fead8322ddff81b50bc9ffd5e70aa7df91e508d5ab91e303b7f585f702f1e3dba10287f9b6e177fd81cf49faabed27ff80c51495ddb50ac8aaeb05dba4d302f0e8e30192a0f76dbdb324bf9124a18715f2d709f9f9068c9d03a8d30185000601b201d51eb3210c9106001a01b201c101000601b201972ba9098614fcf084e9b709c4b2f6c79906fefad6f8bd0396e6a7c2b301f48a97db857fecfa919b3a8ecee4f522ef95d6930bcfdcc7b10aacebe4e308d9cfde9503b9cecca102f39aca870288fbfac778b8ac894a9ef59b2892e483149fda930acdc7cd05de8ea502f29f950192e9a16df3c524d19724a18715fdc109feef068c9d03aaa50185000501b4013cf31eb3210c9707001a01b401b901010000000c9f2bb10986158ad3c68fbf09cad4c2e4910783c6c285950398f1c0f6db01f5aac0c79d0180c0f793833ab4e4da8d2386899cbb0bd7addee90ab3d1fe8b08dfab99ad03bbf0d4d902f58eb38f028aa9ffcf58000601b701cfd78328ad93ab14ad80bb0ad4c3a505e1f0bd02f492ad0193c9d96ebbdd24e99f24a187168bf90a85b7068c9d03acbd30000601b7019b1eb3210c9f06001a01b701ad010100000ea902000ca32bb509861591c5a6e2c309cde5a8f2cd0785ecb7cbc10399f78dd0ef01f5fad4fda90180eaf5d3f73ac7efd4d92391c2ffcf0bdb96aac50ab7858adf08e298f6f903bd81d8f502f688a7d3028b818293019dbab3b34ae887f728baaaff14b3d3cf0ad8819105e3e1c902f58bf90193f9f56edfe924f5a324a1871693950a88db068c9d03adc901d4e56fbb3daf1eb3210ca30c870a910983038101e701a5694d372321150f0b07050301130ea8010201ba00210101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1511,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2827 0xecd02000cab2b9d098614e6f698e1ab09bab5dcdae506f7d288a0b90393bcc9c8f701f28adfabe17ee793bbbf39d1e5f89122cad6e1d70bc3c7cb9d0aa281a3e708e7f4b29103b680b6cd02f7fc90db0286e6d3fb55000601b60198e9df27e8e28714c0f9f70adefce905d88e8113000601b601cfcd6fa881258dab23c0e716a1cd0a8fa3068c9d03afe117000601b601d71eb3210cab06001a01b601cc01000505dc01c702000caf2ba1098614edd5d4ddaf09bdbe9af0a106f9f1f1c9e50394bfb3d08b01f2d99efced7f90a2c1b339e4be9ddd22d5f291eb0bc7a685f90aa5abadbb08eae28fdd03b78eb9e902f8f6859f0287bbefbf54000501b4014bb19ad327f5d6db14c7cd8b0ae2bad505d9fa8d14000501b40191fee96fcc8d2599af23c0e716a8e90a92c7068c9d03b0ed18000501b4013deb1eb3210caf07001a01b401c601000607a601bd2baf09861585a3e6cfbd09c89bf4bbb30781e1a29abf039889a6e99101f4ebfdd8d70180a09796893aa5f3a1a722fd91fab10bd4b0d3bb0ab0fecfa108f4e297a703baffc58b02fca0dd8d0289e68fed51000601b70186c5e928a2ef8114def0910aeed38f05e0b4b713000601b701a48b70cab725c3bd23c0e716c28b0a9e85110005128001d701000601b701b11eb3210cbd06001a01b701b301000507a001af02000cc12bb30986158c83a2cbc109cba4b2d0ef0784818bc3eb03998c90f0a501f5babda9e30180c9a69bfd3ab8cbc6f32388adaac50bd88f8e970ab4a8d8f508f7cff4f303bc8dc8a702fd9ad1d1028abbabb155000601bb019ef6dd28afe3d514e5c3a50af290fb05e2a0c313000501bb0193d3a770eec325cfc123c0e716c9a70aa1a912000511e801e301000601bb01c51eb3210cc106001a01bb01ae01020300060cc8010ea702000cc72bb90986159692bcc5c709cff18ff1890787b0e9c1ed039ad0affb8301f6b09ce3b5018186fce4eb3ad4cfffa5239996b2e30bdddce6a10ab9a7e7b308fbf4c1a503bde2cd9102fed1c0b7028bbb94d756000601b701c3c08b28c392d314efc0830aa3e1bd04fc89931300050f8e01949a9171a4d525e1c723c0e716d4910aa69f12000501b701b501000601b701e31eb3210cc706001a01b701a6010200000ea502000cc92bbb09861599c29ac3c909d1b5aefbe70788c0de96c3039b91e4fecd01f6d7bccbfb01819bc4a7e53addfc928b239ee48aed0bdfcc83cf0abafcec9d08fdabb08b03bea9cedf02ff8ebad9028be5e2b95b000601c901cfd8c528c9ccfd14f2e9cd0af98cd305e5f8db02fe8f8b0194b1df77ced725e7c923c0e716d7df27000701c901b7fb02000501c9013eed1eb3210cc907001a01c901a4010200001a0f0d06450306121d140a1000071088010e9f02000ccd2bbf098615a0a1d6bfcd09d4bded91a3078ae0c7bfef039c94cf85e101f7a5fc9d870181c4d3add93af0d4b7d723a9ffbb810be3aabeab0abea6f5f10980998dd703bfb7d1fb038088af9d028cbafdfd56000501ae014ce889b928d6c1d114f9bce10afccabf05e7e4e702ff88d70194e0fb77ced725f3cd23c0e716defb28000701ae01b98702000601ae01811eb3210ccd06001a01ae019e01000602df01d32bc5098609d98acab1bd078e90a5bdf1039dd8ee90bf01f89bdbd6d9018282a9f6c73b8cd8f08923bae8c39f0be8f896b50ac3a684af0984bdda8903c18cd6e50381bf9e83028dbae7a34b000601b1018cd2e728e9f0cf1583b9bf0b81e7a105eac6f90380bf890195a7e577ced72685d323c0e716e9e527000701b101bad902000601b1019f1eb3200cd306001a01b10197010100000e9502000cd52bc7098609dacee9bc9b078fa09a92c7039e9aa3948901f8c2fbbf9f018296f1b9c13b968582ef23c0b69ba90beae7b3e30ac4fb89990985f4c8ef03c1d3d8b30381fc98a5028de5b58555000601ae0198eba128f0aaf91586e3890b83c69705ebbcff0380fbef0195bfb377ced7268bd523c0e716edb327000701ae01bb9f02000601ae01a91eb3200cd506001a01ae01940100050bed010cdb2bcd098609df9bc6dcb50792cff890c9039fdec29ee701f9b8daf8f10182d4c882af3bb289bba123d19fa3c70bf0b58bed0ac9fa97d7098a9995a103c3a8dd9d0383b3878b028ee59eab4c000601ae01bdb4cf2983d9f71590dfe70b88e2f905ee9f910382b2a10196869d77ced7269ddb23c0e716f89d27000701ae01bcf102000601ae01c71eb3200cdb06001a01ae018d01000601ae01e52bd7098609e6f0e2928b07989fbfb7f703a2a5cbb0d901fafcfa83cf0183bbadd1913be0e6999f23eda3dbf90bf9e19ed30ad2a3afe90991abbf9f03c68be5a30385e3eab50290baa3954b000501a8014dfaaef129a3fdc915a1afd90b91bdc705f2edaf0384e29f0196fca377ced726bbe523c0e7178aa30d87f5068c9d03bfcf31000506d3013ff91eb3200ce507001901a9010e8102000601a901f92beb098607a3bece86d303a7b3ddd4bd01fe85b8998b018588f8eed53cbe9fd59b24a5acccdd0c8cb9c49f0ae2f5e08d099fd0939b03cbd1f5af038ac5b1890293e4ace945000501a9014ef4a3b529e4c4ed15c2cfbd0ba2f2e305fc89eb0389c29b0198e8af77ced726f7f923c0e717aeaf28000701a901c58b02000701a901dd1eb31f0cf906001a01a901e901010000000cff2bf1098607a6eeac84d503a8f7fcdf9b01fefb97d2dd0185c6cfb7c33cdaa48dcd24b695d4fb0c92879ca90ae7f4eecb09a3f4dfcd03cda6fa99038bfc9fef0294e4968f4c000601b00198ece329f7f3eb15cccc9b0ba88fc505feebfd038af8cd0199af9977ced72789ff23c0e717b99927000701b001c6dd02000601b00140fb1eb31f0cff07001a01b001e301010000010700810ddf02000d832bf5098607a98e95ae8103a9fae6e6af01ffc9d7a3e90185efdebdb73cecfcb39924c1b1858f0c95e5d7850aeb9ef89f09a6e2bd9903ceb4fdb5038cf694b30295b9b1d353000601ac01b19dd72a84e8bf15d39faf0babcdb10680d889038bf2990199deb577ced727968323c0e717c0b527000701ac01c7e902000701ac018f1eb31f0d8306001a01ac01de01000501ac01dd02000d852bf7098607aa9e8a82d703aabc9be9f901fff0f78caf018684a680b13cf6a8c5ff24c6fedd990c97d4f4b30aecf3fd8909a899abff03cefbff83038db38ed50295e3ffb549000501a6014fbdb6912a8ba2e915d6c8f90badaca70681ce8f038caeff0199f68377ced7279c8523c0e717c4830d87f5078cfb03c8af01f7f30181ed41991eb31f0d853e001a01a501dc01000501a501c302000d9d2c8f098603b0cd9894f10283c7f4f2f70187fb80a3e93de6baa7c7258aa2fe910cae8bd4db0b80f0b78109b9abddc703d5d092ab03938ec9ed0299e3a4cd430006019f01cfdbc928a0bc8b070009019f019e8ea1030006019f0191ab77ced727e49d080007019f01ece5068c9d03b4bd080009019f011e0d9d03001a019f01c2010005019f01bf02000da12c930986028496b4c4830188a48fa9dd3df992cd932595beaea50cb1ea8fb70b849ac0d509bc99bb9303d6de95c7039488beb1029ab8c0913d0006019f01e88cbd28acd2a7070009019f019fd8f5030006019f01c0c777d0e327f0a1080007019f01f089068c9d03b5c108000b019f01a101001a019f01be010200000dbd02000da32c9509860284bdd4acc90188b8d6ecd73e82bedff9259b8c86af0cb3d9ace50b85efc5bf09bdd0a9f903d7a597950394c5b8d3029ae38df3019a98b69350f4a4f728b2ddb513cff4a30aa3e1bd05a0be9f02e6ec85019cd89577e2e927f6a323c0e715a6f10af1db068c9d03b68301d4e56fbb3b831eb31d0da30be70a910983038101e701a5694d372321150f0b07050301130dbc010201a2003f0101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1511,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xed9020101611836050604010101184411040810050200000ecd1a00050601c90100050601b50100050601b10100052101a9022c101821060205010117011e0b04030110050ea71600052301a50100052301a1020e070402190f090c0c0f020601122706020812050e9f020300000e991e000506019701000506018f020100000e830700050601eb0100050601e50100051f01e10201010e0a301302010130120202040e050ddf020300000ddd1a00050601c30100050601bf020100000dbd02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1511,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xed902080a04020e0b14300201190f120c020210050200000ecf1a00050601c90100050601b50100050601b10100052101a902010203010d1218165e192d0c0b01060110050ea71600051d01a70100051d01a102023b0605030d09012f0104160c050e9f020300000e9918000506019701000506018f020100000e830700050601eb0100050601e50100051b01e1020a010211241008180a3f0a050ddf020300000ddf1600050601c50100050601c1020100000dbf02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block42 (.cons rankEight1155Head1297component_01Block43 (.nil)))
      22 1410 0xfa30203000601fa010100000f830500050601f90100050601f30100050601eb020100000edf020800220bf7010bf32ae5098621b8e6dcd4951488bdd198f3098fbef6ae9d06d894c5ddd1038594fce4df01e9bfe4bcb97aa7c0e8e737cc91e9e921add7bfbf0b8f9d959509f3b49ccf08bff493e903a6bc89c502ead1b1a301fdbdd2c3739c82cd48c3bd8726b480ef13e3eddf0aae9b8105bea4d902e9d8e9018cbac56baed923e4f323c0e715bcc509e1ab068c9d03a0b9018c000601b501bf1eb3220bf306001a01b501a1010100000f9502000bfb2aed09861495fcc990fb0995cff2d99506dcd498b0a903879ad0f38701eadce3ded17af9def4cf37f1c2b58121c48e9fe70b96da8acd09fa88aff708c5cfcf8103a8d88ffd02ecc59aab01fee889cb73e9bec548f49eef26cdea9713f194870ab596d905c1fcf102ebcc81018d98fd6bf6f123fcfb23c0e715cafd09e7f3068c9d03a2d1018f000501b3013be71eb3210bfb07001a01b3019401000604a701872af9098614aa9afd8587099ee9ad99c906e3b3d4acad038aa38f88c301ecc8a2d1f57bf58c86ab38a9cba5e521e5e0b0a30ba1f5bae10a8486ccf308ce98e7e503ac8299d102efb2f7f70280e7dc9750000601ba01bdb1cb26f4c89314858dc30abfd09d05c7c19502eeb8e5018ea6d16ce39524a18723c0e715e0d109f1df068c9d03a5f530000601ba01a31eb3210c8706001901ba010f81010104000701ba01f902000c8d2aff098614b4aa96ff8d09a3b68ab9e306e6e3b2aaaf038be7ae93a101edbe828bc77cb2e2cf9938c5cfde9721f6c9b8c10ba7c392eb0a8985dbb108d2bdb49703add79ebb02f0e9e6dd0281e7c5bd54000601ba01e1faf92787f791148f8aa10ac4ecff05caa3a702efef97018eedbb6d99a724b38d23c0e715ebbb09f6d5068c9d03a7c730000601ba01c11eb3210c8d06001a01ba01f801020000010700810ef302000c912b83098614bb89d2fb9109a6bec8cf9f06e9839bd3db038cea989ab501ee8cc1dcd37cdbf1d58d38d8a883e32281e4e8d50baba1cdc70a8cafe58508d5ab91e303aee5a1d702f1e3dba10282bce1815e000501b30149faabed2794ebe51495ddb50ac8aaeb05cc8fb302f0e8e3018f9cd76dbdb324bf9123c0e715f2d709f9f9068c9d03a8d331000601b301d51eb3210c9106001a01b301f201020000000c972b89098614c598ecf59709ab8ba5efb906ecb2f9d1dd038eaeb7a59301ef82a196a57d99c89dfb38f4acbc952292cdf0f30bb0efa5d10a91aef3c308d9cfde9503b0baa6c102f39aca870283bccaa757000601b3019ef59b27a89ae3149fda930acdc7cd05cef1c502f29f95018fe3c16df3c524d19723c0e715fdc109feef068c9d03aaa530000501b3013cf31eb3210c9707001a01b301e90100050392010c9f2b91098614d2d7e4ed9f09b19ca29ab106f0f2cca4b50390b48bb3bb01f09fa0b8bd7debe6a9e33999dd87ad22a984d19b0bb8ac9b890a988386eb08dfab99ad03b2d6acf902f58eb38f0284e781af51000601df01cfd78327c2848b14ad80bb0ad4c3a505d2c9dd02f492ad0190c1f96ebbdd24e99f23c0e7168bf90a85b7068c9d03acbd30000601df019b1eb3210c9f06001a01df01dd010100000b1a160c11040201011908170c060e00000001021a1b220801020201220a100804011028000a01ba010ca32b95098614d9b7a0e9a309b4a4e0afed06f392b5cde10391b6f5bacf01f0ede089c97e94f5afd739acb5acf922b4a081af0bbc8ad5e50a9bad90bf08e298f6f903b3e4b09502f688a7d30285bc9cf3019a98b6934ae887f727cef8df14b3d3cf0ad8819105d4b5e902f58bf90190f1956edfe924f5a323c0e71693950a88db068c9d03adc901d4e56fbb3daf1eb3210ca30be70a910983038101e701a5694d372321150f0b07050301130ed7010101b000250101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1513,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block41 (.cons rankEight1155Head1297component_01Block39 (.cons rankEight1155Head1297component_01Block38 (.cons rankEight1155Head1297component_01Block40 (.nil)))))
      18 140 0x76901f101001369010d04270503081615020101013007060404041213000a6501011e0f02091013010101013a0403060101011213001e67010f830200050601ef0100050601e70100050601e1020100000ed9021702151e2108041a0711010810010e050ed7020300000ecd022702010618110706050d1601011816010d0b01011405023800230101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1499,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2507 0xec102000cc12ba7098614f6cac999ad09c1c4e78bc306fcee98b38f0395eca2aec101f3c0fb82a77fc6ccd0b939fd9798f722e4dadbe10bcc9e9ecb0aa9deaad108f7cff4f303b8ca8e9b02fd9ad1d10288acbbdd55000601b7019ef6dd2886deb114e5c3a50af290fb05dcb28702fc9bf30192bd9b76d58b25cfc1239cdb16c9a70aa1a92a0005129601e301000601b701c51eb3210cc106001a01b701c001000504a601b902000cc72bad09861580cfbec2bb09c68cedefd507809abfc0e90397aef9fac701f4b5e2e391018083e4c08f3a98ff91c122f5b2d7a70bd1e69d8d0aaed8afb708fbf4c1a503ba9dbabd02fed1c0b70289aba38b55000601b801c3c08b2899f9d714efc0830af7addd05df91b102fdd2a5019383bd76d58b25e1c7239cdb16d4910aa69f2a000501b801b501000601b801e31eb3210cc706001a01b801b801000804a601000cc92baf09861583fbe5d09509c7cfc5bbdb0781a9a1f0870397efecbec901f4dcdad8df0180989790813aa2a1e4af22fafad5e90bd3d3c7a30ab0abdbd908fdabb08b03bae3f3f302ff8ebad90289d5c5c553000601b701cfd8c528a0adb914f2e9cd0af98cd305e086bf02fe8f8b01939af376d58b25e7c9239cdb16d7df27000701b701b7fb02000501b7013eed1eb3210cc907001a01b701b5010100000eb102000ccd2bb30986158ad4b3ebc909cad4f4d3e70783c6e6cec30398f1d1c6cd01f5aacac3fb0180c0fcafe53ab4e78a8b23868ad2ed0bd7ae9bcf0ab3d2b49d0980998dd703bbf0e6df038088af9d028aaa8ab95b000501b7014ce889b928ad94fd14f9bce10afccabf05e1f0db02ff88d70193c9df76d58b25f3cd239cdb16defb28000701b701b98702000601b701811eb3210ccd06001a01b701b0010200000ea902000cd32bb909861594d9a994d709cf9cfbb7f90786f38ddc9d039ab4a992d301f69fb2a4e50180fe949fbb3ad0cf82d52396e2ceb30bdcf69a910ab8ccb9830984bdda8903bdc493810381bf9e83028ba8f1e75b000601b5018cd2e728c0b0a31583b9bf0b81e7a105e4d0850380bf890194908176d58b2685d3239cdb16e9e527000701b501bad902000601b5019f1eb3210cd306001a01b501a8010009038201a702000cd52bbb098609d0dfd383ff078881f08bbb039af59bd6d501f6c6aa9ab3018192c6efad3ad9f1d5c3239caaccf50bdee3c4a70aba9fe5a50985f4c8ef03be8accb70381fc98a5028bd394a14f000601cd0198eba128c6e4851586e3890b83c69705e5c5930380fbef0194a7b776d58b268bd5239cdb16edb327000701cd01bb9f02000601cd01a91eb3200cd506001a01cd01a6010200001204032907180f02020201010117012903010301141a00070db1010e9f02000cdb2bc1098609d5a7d9e891078bae979995039cb7f3a2db01f7bb91fb9d0181cfdedf833af5d9ce8d23ad82c8bb0be4abc2e90abf99ea8b098a9995a103bfddf8d90383b3878b028cd1fbcf50000601b501bdb4cf28d9ffab1590dfe70b88e2f905e8a4bd0382b2a10194edd976d58b269ddb239cdb16f89d0d872900050bfb01bcf10200050893013fc71eb3200cdb07001a01b6019e01000801b6010e9302000ce52bcb098609dcf58fe4af0790f88385ab039efcaff6e501f8fde9c7a30182b5dbeebd3ba486ecb323c8eac1850bedce95d70ac7bac7b50991abbf9f03c2be97e70385e3eab5028ea5a7f150000501b6014dfaaef128fa829515a1afd90b91bdc705ecee830384e29f0195e2e776d58b26bbe5239cdb178aa328000701b601bfcf02000601b6013ff91eb3200ce507001901b6010e9202000905b401fb02000cf92bdf098609ec8ffbdceb079c8bdaddd703a485a99ef901fc8398dfaf018481d68db13c80e1a8ff2480bab2990c8093bbb30ad7fc8289099fd0939b03c7fed683038ac5b1890291cc80b54f000501a9014ef4a3b529ba87e915c2cfbd0ba2f2e305f6818f0389c29b0197cd8376d58b26f7f9239cdb17aeaf28000701a901c58b02000701a901dd1eb3200cf906001a01a901fa01000507f3010cff2be50986079fb881ebb103a5c880eaff01fcf880c0990184beedfd873c9cc9a1c9249192addf0c85dbb9f50adcf686ef09a3f4dfcd03c9d282a5038bfc9fef0292cae7e346000601a90198ece329cda38f15cccc9b0ba88fc505f8e0b9038af8cd019893a576d58b2789ff239cdb17b99927000701a901c6dd02000601a90140fb1eb31f0cff07001a01a901f301000507e6010d832be9098607a1d5c6c9ed03a6c9e5f38301fdc5f0abb50184e7d39ceb3caf8ec7a5249ca2aae30c89b68ea10ae09cdfb309a6e2bd9903cadef591038cf694b302939facd746000601ac01b19dd729da8ad315d39faf0babcdb105facad5038bf2990198c29176d58b279683239cdb17c0b527000701ac01c7e902000701ac018f1eb31f0d8306001a01ac01ef010100000ded02000d852beb098607a2e4a8f98b03a78ad8b78501fdece8a1830184fc85ecdd3cb8b19a9324a1eaa9a50c8ba3b8b70ae1f08bd509a899abff03cba5aec7038db38ed50293c9cf914f000501aa014fbdb69129e0beb515d6c8f90badaca705fbbfe3038caeff0198d9c776d58b279c85239cdb17c4830d87f50785df03c8af01f5f70180e941991eb31f0d853e001a01a901ec01000902cd01d302000d9d2c83098603ad95b6e79d0281c087a4ab0186f0e5abb53da7d0fcbb24e4ca97bd0ca1c3b2bf0af5d89eed09b9abddc703d1f2dfcf03938ec9ed0297c4ecc90198fbd79750cfdbc927f7c6af50000901a4019e8ea103000501a4019af2cf77acd727e49d09000701a401ece5068c9d03b4bd08000b01a4019d01001a01a401d2010200000dcf02000da12c87098603ae979befa102828df78fc7018799cacb993dba96a29724efda94c10ca59e86eb0af8fef7b109bc99bb9303d2ffd2bb039488beb101f2b8a5b77faeb9b34d000501a80183d09b03000901a8019fd8f503000601a801a1bb77d0e327f0a108000701a801f089068c9d03b5c108000b01a801a101001a01a801ce01020000010700810dcd02000da32c89098603aed88eb3a30282b4ef85950187adfd9b8b3dc3b8f58524f5a293830ca78bb1810afad2a3d309bdd0a9f903d3c68bf10394c5b8d301f2dceee57fc1d4d9510005019c0189d591030009019c01a0be9f030005019c019bb8f177e2e927f6a3090007019c01f1db068c9d03b683080009019c011e0da303001a019c01cc01020000000dad2c9309860283f7c6d19b018893faaac53df1e693ab25918a8bcd0cb0ae83ef0b82f380fd09c4e2d3f703d6a6aaff0396f69bfd01f493ddcb0180a1dd9747b197cf28a7eddf13bbfae70a99a7f905a4b8f102e3ffa1019cadff78bd872894ad239cdb15919d0af9f5068c9d03b8cd01d4e56fbb3ac71eb31d0dad0bdb0a910983038101e701a5694d372321150f0b07050301130dc10101019f00390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1499,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xee10200050601db0100051c01c7020b060412202a42020402010103010e050200000ec31700050601bb0100050601b70100050601b30100050601ab0100050601a7020100000ea102111f2c040e05020101141a021002070110050e9f020300000e932200052101fd020202010e060c1008210202024502010210050dfb1600052701f50100050601f10100050601ef0100051b01d50209020c0f1813791b30020a050dd3020300000dcf1600050601cd020100000dc302010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block47 (.nil))
      29 2116 0xfcb02000be72acd098620f5ac84fbed13e080e9b0db08fd8c81adb506cad5cde5c902ff8480b9e701e5e8e6d5f178b0e6c5af36dc8088a120eab39ec70af8e6b4ed09dfb7e2d708b7aafb85039fe7f69d02e7e3d3d701f9beadab71b3cee547faaaab25e6c4f713cff4a30aa3e1bd05b39c9102e6ec85018a9f9d6ac2b523c0e7239cdb15a6f109d7bf068c9d039d950190000601e601831eb3220be706001a01e601ca01020000183021080402191005030d0901020e00000016030101010203060f150f0c184301020228000c0ef8010bf32ad909862196e78c84f113f48ad482f709869c8ef5d906d1ae9c80fd038289afd1f301e7d2b697c579ab96a4db3793cff9b5218be395d30b83f6b1f109e9abeca308bff493e903a38ecee102ead1b1a301fbbbfc8772a6f2c948c3bd87268cfbc313e3eddf0aae9b8105b8dae502e9d8e9018babe16baed923e4f3239cdb15bcc509e1ab068c9d03a0b9018c000601bb01bf1eb3220bf306001a01bb01b5010100000fa902000bfb2ae1098621ad8ebbb5c91481bbf0b9df098ca6eda5f106d5e9a5bdf503848cf9e1fb01e8ee95edfd79fce0e4a337b8dac4ed21a2838fdb0b8babdac909eff99dab08c5cfcf8103a5a8b4b902ecc59aab01fce585ef72f3dfe148f49eef26a6cacb13f194870ab596d905bcaf9d78000501b3018c89b96bf6f123fcfb239cdb15cafd09e7f3068c9d03a2d118000501b3013be71eb3220bfb07001a01b301a801000608ed01872aed09861495c5db8bfb0995b6faee9506dcc1f3d9a9038792a8fa8701ead7e5afd17af790c3cf37f0aab68121c3b386e70b96bbd7cd09f9eda6f708ce98e7e503a8cf8cfd02efb2f7f701fee2d4cb50000601e501bdb1cb26cd819714858dc30abfd09d05c1edf113000601e50195fd6ce39524a187239cdb15e0d109f1df068c9d03a5f517000601e501a31eb3210c8706001a01e501950101000026190c110103010119090a050d0402021500060aa001100302062b2d050f150b0d0705010e0f00070aa401010700810000000c8d2af30986149fcad0b5890999ff81d2a706dfee9ae7830388d580c68d01ebcccd90bb7bb4a8b3a5388c92aecb21d48b82ad0b9c83d68f09fee7abdd08d2bdb49703aaa2b99f02f0e9e6dd01ffe1bbf958000601b301e1faf926e09cbd148f8aa10ac4ecff05c4cd9b13000501b3018ddc9f6d99a724b38d239cdb15ebbb09f6d5068c9d03a7c718000601b301c11eb3210c8d06001a01b3018b010006078801912af7098614a6a39ed0bd099d84b0eab306e28bdfc5bf0389d6e5ce9101ec9abcfbd77bdd8dd389389ed7d4a721df9affb10b9fdeaabb0a828e84a108d5ab91e303abafac8b02f1e3dba10280b680ed50000501b60149faabed26ed84811495ddb50ac8aaeb05c6b7b714000601b6018b8b6dbdb324bf91239cdb15f2d709f9f9068c9d03a8d317000601b601d51eb3210c9106001901b6010f85010100000efd02000c972afd098614b0a893f9cb09a1ccb7cec506e5b886d399038b99bd9a9701ed8fa4dcc17c9aa5c2df38babfccf121eff2faf70ba5a6a8fd0a8788898708d9cfde9503ad82d8ad02f39aca870281b4e89b5b000601b6019ef59b27809fa7149fda930acdc7cd05c996e113000501b6018ed1ad6df3c524d197239cdb15fdc109feef068c9d03aaa518000501b6013cf31eb3210c9707001a01b601fc01000501b601f102000c9f2b85098614bdd9b0b0b309a7d795fedd06e9f3909091038d9d87aa9f01eeab84b2f97cebf082a738dfca98a9228692f4ff0bacdbd1d50a8dd5ba8f08dfab99ad03af9cbe8502f58eb38f0282ddf28354000601b601cfd7832799eeaf14ad80bb0ad4c3a505cceb9913000601b601af856ebbdd24e99f239cdb168bf90a85b7068c9d03acbd17000601b6019b1eb3210c9f06001a01b601f0010200000eeb02000ca32b89098614c4b1fecbe709aadcc596e906ec90d4eecd038e9eecb2a301eef8f49e957d94d5a28b38f28fbe852291a2f2830bb0b6a6810a90fc92d308e298f6f903b0a9b0f102f688a7d30283b2b6f75a000501b3014ae887f727a6d5f314b3d3cf0ad8819105ced5b514000501b3018fddf16edfe924f5a3239cdb1693950a88db068c9d03adc918000601b301af1eb3210ca306001a01b301ea01020000000cab2b91098614d1e39b82cf09b0e7a3c78106f0cbdeabc50390a2b6c2ab01f094d3f4cd7de69fe1d339979a89bd22a7c2ec8b0bb7ebced90a97c9c3db08e7f4b29103b2c396c902f7fc90db0284dbc0df57000601b30198e9df27c0a4fb14c0f9f70adefce905d2a9ed13000601b301bbc96fa881258dab239cdb16a1cd0a8fa3068c9d03afe117000601b301d71eb3210cab06001a01b301df0100050398010caf2b95098614d8bbe99e8309b3ecd2df8d06f2e9a38a810391a49bcaaf01f0e2c3dfe97e8f8581b739a9dfaf9922b2d2e98f0bbbc6a3850a9af09c9f08eae28fdd03b3d089b502f8f6859f0285b085d351000501e5014bb19ad327cd8cbf14c7cd8b0ae2bad505d4948914000501e50190eab56fcc8d2599af239cdb16a8e90a92c7068c9d03b0ed18000501e5013deb1eb3210caf07001a01e501d90101000005111b0c0c0c0c110402010f1a0410080316000516011c02180611010a1e070130040808020101011213000a01ba010cbd2ba3098614eff1fafdf909bebfb7f3b706fad0d3d4d30394eabda6bd01f2f38b978b7f9de7b0d539ead1f39b22d9cadedd0bc8c3ca9f0aa6b7d28d08f4e297a703b7bd9baf02fca0dd8d0287d7f6e90198fbd7974c86c5e927f9f6ed14def0910aeed38f05dac7eb02e3ffa101928eaf70cab725c3bd239cdb16c28b0a9e85068c9d03b4d701d4e56fbb3eb11eb3210cbd0bdb0a910983038101e701a5694d372321150f0b07050301130ec5010101b000310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1499,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0xee10200050601db0100051c01c902231c091514040316021a060107090e050200000ec31700050601bb0100050601b70100050601b30100050601ab020100000ea9021106011e0d1d1106191404060f040e050ea71a00051701a1020f09230b0613170101240e170c050e9f020300000e95020103072c120a6d0b1f1117020c050e932900051901fd0202040730185c0f010b18011c0b0a0e050dfb1400052d01f50100050601f10100050601ef0100052101d50206040205042b0d641f0118140417010110050dd31600052301d1020100000dcf02210c1c0d04030201011811070b050106010112050dcd020300000dc302012600430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block49 (.cons rankEight1155Head1297component_01Block48 (.nil)))
      21 87 0xfcb0200051a01b7020a021912240b0303310d09030e00062001ab010005060197020100000f8d02301f1d090804020735020a020c050200000f871b00050601ff0100050601f3020100000eed02010900290101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1493,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2412 0xcc72ba7098614f5edffc0f509c19adceefb06fccfaac0a70395de9efaa901f3b8c5e2ff7fc298ade139fb96dacf22e3c0e9c90bcbeaf8c30aa9b0d3b908fbf4c1a503b8baf19302fed1c0b70288a3aaa552000601b301c3c08b2885ad9914efc0830af7addd05dc98df02fdd2a50192b8937698a525e1c7238ad516d4910aa69f2a000501b301b501000601b301e31eb3210cc706001a01b301c101000601b301c92ba9098614f998cb96bb09c2dcd0dbd506fdddc3dce903969ef09ec701f3dfa9df917fd6c0c48f3a84b4cdc122e985fba70bcdd7a98d0aab8393b708fdabb08b03b98186bd02ff8ebad90288cdb78b50000601b301cfd8c5288bddd714f2e9cd0af98cd305dd8db102fe8f8b0192cfbd7698a525e7c9238ad516d7df27000701b301b7fb02000501b3013eed1eb3210cc907001a01b301bf010006068101cd2bad098614ffede2c1c709c5e0b8b58906fff9f695ed0397a092e78301f4acf1d7b57fff90f0eb3a96f0b3a522f4909ee30bd1b08aa10aaea893b30980998dd703ba8db191038088af9d0289a1d0d750000501b7014ce889b92898bed314f9bce10afccabf05def6d502ff88d70192fe917698a525f3cd238ad516defb28000701b701b98702000601b701811eb3210ccd06001a01b701b9010100000eb302000cd32bb309861589edc5c29909caa693fb970783a4c1ebb30398e286d3dd01f5a19dcbeb0180bc89b3f53ab2ca8bfb2384dfd3fd0bd6f59bff0ab39fd3ad0984bdda8903bbdff18f0381bf9e83028a9ff7895b000601b4018cd2e728abd08d1583b9bf0b81e7a105e1d4cb0380bf890193c48f7698a52685d3238ad516e9e527000701b401bad902000601b4019f1eb3210cd306001a01b401b201020000000cd52bb50986158d989197df09cbe887e7f10784b2db87f50399a2d7f7fb01f5c881c7fd0180d0b1caa33abbe7feed238aa4e5db0bd8e1ccc90ab4f293ab0985f4c8ef03bca686b90381fc98a5028aca83ef58000601e20198eba128b280cb1586e3890b83c69705e2c99d0380fbef0193dbb97698a5268bd5238ad516edb30d87f5068c9d03bb9f30000508f6013fa91eb3210cd507001a01e301af010100001b02010a13132b02011a1f071100050e820102120000000a0101180c1a0a0f0502021818020a0802010101141a000a05f1010cdb2bbb098609d0ade3adff0787dda6ddbb039ae4cbe4d501f6bcadbcb301818daa8dad3ad7c1d7c3239af49af50bdea6dea70ab9e9d3a5098a9995a103bdf8c6b70383b3878b028bc8aaa14c000601af01bdb4cf28c592851590dfe70b88e2f905e5a7930382b2a10194a1b77698a5269ddb238ad516f89d27000701af01bcf102000701af01c71eb3200cdb06001a01af01a701000601af01e52bc5098609d7f7a6cdc1078da4a4ec85039da7e299eb01f7fea1a98d0181f2f2fd933b85d795fd23b6cdf3cb0be7c4d1990ac286939b0991abbf9f03c0d7b1890385e3eab5028d9aea9f4b000501af014dfaaef128e584bb15a1afd90b91bdc705e9eead0384e29f019596897698a526bbe5238ad5178aa328000701af01bfcf02000601af013ff91eb3200ce507001a01af019b01000504bc010cf92bd9098609e78aad8cc50798b2a1899903a2ae8f849701fb828982c10183be84dcdf3be28292f123ee81a4f70bfa80b6fd0ad2bf9387099fd0939b03c69586ad038ac5b1890290bfea9b4c000501b6014ef4a3b529a4e9a715c2cfbd0ba2f2e305f2fce10389c29b0196ffad7698a526f7f9238ad517aeaf28000701b601c58b02000701b601dd1eb3200cf906001901b6010e8301010000010700810dfd02000cff2bdf098609ebd088d2d3079bdcecdedf03a3f082f0f101fbf6b4f6f70183fafd9fe93bfddbebc723fed0da910bffc5c8db0ad7b6d38109a3f4dfcd03c7e7c6ab038bfc9fef0291be90cd5a000601d70198ece32788f08b07000901d701929eab03000601d701c5ab7698a52789ff238ad517b9990e000701d701c6dd02000601d70140fb1eb3200cff07001a01d701fc010200000201180c2814220b03020d0301030102100000001c010205180c1e060a06030202240b1b102a000a07fa010d832be30986079df99f97e303a4f1a5b9ad01fcc3fcef9b0184a3cdccc53c9097d1ab2489dafdcd0c839ea9ef0adadbd2fd09a6e2bd9903c8f3f0ff038cf694b3029292aa9946000601a901b19dd72794f3df07000901a90193e8ff03000501a90197f3ff7698a5279683238ad517c0b50f000706b001c7e902000606b001418f1eb31f0d8307001a01a801f701010000000d852be50986079f87b8b4a503a5b1f6ddcb01fceae0ebad0184b7f5e2f33c99b5c49d248fa08fab0c858adab90adcae92fb09a899abff03c9ba86a9038db38ed50292bcb6ff0198ada7d94fbdb691279af5c959000901a40194cea903000501a401988ba97698a5279c85238ad517c4830ad98d068c9d03aea518000901a4011f0d8503001a01a401f5010100000ddb02000d9d2bfd098603abb9c690b30280bc90bd850186abd7ef9b3d889ca6f524d1dde4930c9b9fa1b10af08c92e309b9abddc703d08486a103938ec9ed01f1ef92db7ec6f6894d000501a401e38bc103000901a4019e8ea103000601a401a3a177acd727e49d08000701a401ece5068c9d03b4bd08000b01a4019d01001a01a401da01000501a401d702000da12c81098603acbae8d8ef028189d8b5a90186d4a89bf73d9ad88cd924dce887cf0c9ef882c50af3b192df09bc99bb9303d190b0f5039488beb101f2b8a5b77eed98fd47000501a401ef8f9503000901a4019fd8f503000601a401d1f577d0e327f0a108000701a401f089068c9d03b5c108000b01a401a101001a01a401d601000501a401d502000da32c83098603acfbb9fd8d0281b0bcb1bb0186e8d0b2a53da3f5ffcb24e2ad99ad0ca0e4b38f0af583d2dd09bdd0a9f903d1d6c69f0394c5b8d301f2dceee57f80aab7478ccea127f590ff13b1fe890a948b9705a0be9f02e2c8ef019ae99f77e2e927f6a3238ad51586b30af1db068c9d03b68301d4e56fbb3aa91eb31e0da30184001a019c01d4010005019c01cb02000dad2c8d09860282f2b09e950187ce99a28b3dd28bbe8524fe86f2830caa82a6810afda092d308aabd95ef03d4b5b0f102e3bf87a501aeb2d59160f9f6ad32e4b7f319c6b3c50db188db06bbaa8303d399d3019bddf10187a4fd5bb7b32894ad188c9b0d87f507829103d3a701f4f90180a742e122ff1c0dad0bd50a910983038101e701a5694d372321150f0b07050301130dca010200000dbd021601010f01101d010111100305010402010112050201b300370101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1493,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block52 (.nil))
      30 2432 0xc20020209010504260f0c0d0c0d0007069b010feb02000bdb2abb098620c393baaea713c1f289b5b108efb3ed80ff06c0d0d8bcbb02fabbf9d5d501e38aafb3b376f99ef6ad3688c89ec320b8ababf50ae88eb9a709d0c9d4a508aee1e2a1039aedf1b702e4f5f68b01f6c1f7a17086d98f47b197cf25acf38513bbfae70a99a7f905aafe9302e3ffa10188ccb769d691239cdb238ad515919d09cdd3068c9d0399f10190000501bb013ac71eb3220bdb07001a01bb01ea01000501bb01d502000be72ac7098620e4bdaf85e313d5f1cfb6d508f8bfa48d9b06c7a5efe7c702fdbfe1af8901e4f3879c9f77f38ffcc136bffbcfef20d9ca96a90af398dce309dab8d49908b7aafb85039e92f1b302e7e3d3d701f8bec48570f9c1eb47faaaab25d395f913cff4a30aa3e1bd05b0b9ff72000501bb0189d8b36ac2b523c0e7238ad515a6f109d7bf068c9d039d9518000601bb01831eb3220be706001a01bb01d401000501bb01c102000bf32ad309862185e7a3dd9f13e9f195b7f90981cadb99b706cdfb8792d30380c3c988bd01e6dbdf858b78ed8182d536f7af819b20fae980dd0afea3809f09e4a7d48d08bff493e903a1b7f1af02ead1b1a301fabb90e971ecaac748c3bd8725f9b8ed13e3eddf0aae9b8105b5f5eb72000501bc018ae4af6baed923e4f3238ad515bcc509e1ab068c9d03a0b918000601bc01bf1eb3220bf306001a01bc01c0010200000fb302000bfb2adb0986219c839c97c713f79bc48e910987d2aacc9f06d2b3ec84db0382c68e99b501e7f6eef5d379bea1dc8d379ca6cce32190fdc7d50b85d4c2c709eaf1d48508c5cfcf8103a3d0c6d702ecc59aab01fbe3c48160000501e30148f49eef2692fae513f194870ab596d905b9c8b314000501e3018bc1d76bf6f123fcfb238ad515cafd09e7f3068c9d03a2d118000501e3013be71eb3220bfb07001a01e301b2010200002201011818232d0e010102070309011400070bd7010d020a2c04032d18150201030908030210000c0bd701872ae70986148b9b8a8fb50990dde1d8bb06d98983afe70385c9f5f2e901e9dfc6debf7ab892e2a137d3d9fe8f21b29cb2890b90dee68309f4e0d3f908ce98e7e503a6f5c6d302efb2f7f701fde090e550000601b301bdb1cb26b99dd914858dc30abfd09d05bf849f13000501b3018ccdd36ce39524a187238ad515e0d109f1df068c9d03a5f518000601b301a31eb3210c8706001a01b3019f01000601b3018d2aed098614959aed90870995a3bd9ec906dcb3cf85ad03878be9dfc301ead3f2d2f57af58ba5ab37efb3d6e521c2ebe7a30b96a3f7e109f9d893f308d2bdb49703a8c886d102f0e9e6dd01fedeb79750000601b301e1faf926ccaf93148f8aa10ac4ecff05c1e29513000601b30193d16d99a724b38d238ad515ebbb09f6d5068c9d03a7c717000601b301c11eb3210c8d06001a01b301950100050bdb010c912af10986149bf084bb930998a7a4f7fd06ded081beb103888d8ca7ff01eba1bacb997b9ddbd2873881efbcc921cdf68adf0b99fcd8f509fcfd93ef08d5ab91e303a9d4b1a502f1e3dba101ffb2d0e351000501b60149faabed26d9908f1495ddb50ac8aaeb05c3cbb914000501b6018dc2a56dbdb324bf91238ad515f2d709f9f9068c9d03a8d318000601b601d51eb3210c9106001a01b6018f010100000f8702000c972af7098614a5efe7bbe5099ced80be8b06e1facd93f70389cf8094d901ec95e6bfcf7bdad49591389dc9959f21dec5bff90b9fc1ead30a81f4d3e908d9cfde9503aba6f1a302f39aca870280b0f7955a000601b6019ef59b26eca1c9149fda930acdc7cd05c6a9af13000601b60188a36df3c524d197238ad515fdc109feef068c9d03aaa517000501b6013cf31eb3210c9707001901b6010f8602000501b601fb02000c9f2aff098614b39a9691fd09a2f4cff0f306e6b3b285ff038bd1c5a5d101edb0f6b0977cabf4eec938c2c0e0e721f4da86f10ba6f3acfb0a88bed3e108dfab99ad03adbfc6cb02f58eb38f0281d9aaad54000601b601cfd7832785e3c114ad80bb0ad4c3a505c9fbf713000501b6018ee5cb6ebbdd24e99f238ad5168bf90a85b7068c9d03acbd18000601b6019b1eb3210c9f06001a01b601fa01000501b601f502000ca32b83098614b9efadbd8909a5f8b7caa706e8cfe4bf83038cd2e7ee8d01edfebea8bb7cd4c59ba538d4fcc6cb21ffe4aaad0baacc8e8f0a8be3d3dd08e298f6f903aecbf19f02f688a7d30282adc3f954000501b6014ae887f72792c4bd14b3d3cf0ad8819105cbe59b14000601b601949f6edfe924f5a3238ad51693950a88db068c9d03adc917000601b601af1eb3210ca306001a01b601f401000501b601e902000cab2b8b098614c799dc93a109ac8086fd8f06ed88c9b18b038ed5acff8501ef99ce99837da5e5f4dd38f9f492932295f8f1a50bb1fdd0b70a92add3d508e7f4b29103b0e4c6c702f7fc90db0283d5f79154000601b60198e9df27ac86b514c0f9f70adefce905cfb7e313000501b6018ff1c76fa881258dab238ad516a1cd0a8fa3068c9d03afe118000601b601d71eb3210cab06001a01b601e8010200000ee302000caf2b8f098614cdeef3bead09af83eed6c306efa4fbea8f038fd6cfc7c101efe79691a77dceb6a1b9398caff7f722a18394e10bb5d6b1cb0a95d2d3d108eae28fdd03b1f0f19b02f8f6859f0284aa90dd5a000501e3014bb19ad327b8e7b114c7cd8b0ae2bad505d1a18702e2c8ef0190a09b6fcc8d2599af238ad516a8e90a92c7068c9d03b0ed31000501e3013deb1eb3210caf07001a01e301e20102000004021b10061a0f04051818060c01030101011200000002021105032c18010101012e0a0b0501102c000a02f1010cbd2b9d098614e59985959709b9d199cfb906f788acb1dd03939b88c59301f1f6d1f6a57edccfbdfb39cd819c9522c7e790f30bc2cd85d10aa19493c308f4e297a703b5dc86c102fca0dd8d0286d0eaa751000601b70186c5e927e5bae314def0910aeed38f05d7d1c502fba2a70191c3c17698a525c3bd238ad516c28b0a9e85068c9d03b4d730000601b701b11eb3210cbd06001a01b701cf0101000001070081000cc12ba1098614ebee9cc0a309bcd581a8ed06f9a4deeae103949cab8dcf01f2c499eec97f859fead739dfbd81f922d2f1b4af0bc6a5e6e50aa4b993bf08f7cff4f303b6e8b19502fd9ad1d10287a583f30198ada7d94c9ef6dd27f29bdf14e5c3a50af290fb05d9bae902fc9bf30191f2957698a525cfc1238ad516c9a70aa1a9068c9d03b5e301d4e56fbb3ec51eb3210cc10bd50a910983038101e701a5694d372321150f0b07050301130ec9010101ba00390101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1493,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xee50200051e01d1026a0d1d13011415030201011808100217101300054201cb0100050601c30100050601c10100050601bb0100050601b30100050601b10100052401a9021f02010107120c0c140d0602040318080d030d04070116050200000e9d020100000e852500050601fd0100051c01f9021f0c0618130202010c31020207010e050200000df71700050601dd0100050601d70100050601d50100050601cb020100000dbf02010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1493,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xee50200052201d1026609090e02080612181818180903050301010102141700053c01cb0100050601c30100050601c10100050601bb0100050601b50100050601b10100051e01a9026d040718110205080f1504181809040c10050200000e9d020100000e851f00053b01ff02202c230604071305200306080c050dfd020300000df90209090601141c180b0204060129040c0202040302010216050200000df73600050601dd0100050601d90100050601d70100050601cb020100000dbf02010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block53 (.cons rankEight1155Head1297component_01Block54 (.nil)))
      25 107 0xfed02040f020318222418170201190c050feb020300000fd71900050601c10100050601b50100051e01a10201183c0203010301011918020908020410050200000f97190005060191020100000f870700050601fb0100050601f5020100000eeb02010900330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1495,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block46 (.cons rankEight1155Head1297component_01Block45 (.cons rankEight1155Head1297component_01Block44 (.cons rankEight1155Head1297component_01Block51 (.cons rankEight1155Head1297component_01Block50 (.nil))))))
      23 175 0xfcd0200052601b7020f0a04030612152e01010101011810080904030102020301181b00052201ab01000b62018d02061b0418180f09201801070107010e050200000f871700050601ff0100050601f30100054001ed01002c76010fa3020005060197020100000f830700053601fb02110b071f02081701480f020403010e050ef91400051701f50207010e011603462b050216030c050ef3020300000eeb020100000edf02012000290101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1489,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1942 0xcd52bb109861585f9e790d309c8c380aabd0781fdf7daf1039896aae3bf01f4f3e6bbd90180a4a3b1c73aa7e1c58922fea0f69f0bd4e0a7b50ab1a987af0985f4c8ef03bb8dd7e50381fc98a50289eecea353000601b40198eba128a493cf1586e3890b83c69705e0cbf90380fbef0193a8e575efe1268bd522fed116edb327000701b401bb9f02000601b401a91eb3210cd506001a01b401b501000601b401db2bb70986158ff693a0fd09cd8794b1f30785a7b18aff0399d7dc90d101f5e7eabd970180e18781c93ac3b1dde7238eead1f10bdaa3c5fb0ab69eeee1098a9995a103bcdfcfcb0383b3878b028aecc9ad51000601ae01bdb4cf28b79ec11590dfe70b88e2f905e3a8f70382b2a10193eecb75efe1269ddb22fed116f89d27000701ae01bcf102000601ae01c71eb3210cdb06001a01ae01ad0100050c88010ce52bc1098609d4ce8b93cd078aecbbb0c1039c9a83dbef01f7a99beaa90181c6ad86f73af1b7b1d923aabaeacf0be3bea3c50abeb8c5df0991abbf9f03bfbdc1f50385e3eab5028cbec1934c000501dc014dfaaef128d785ff15a1afd90b91bdc705e7eec90384e29f0194e2f575efe126bbe522fed1178aa328000701dc01bfcf02000501dc013ff91eb3200ce507001a01dc01a1010100000601191a1811152c080501010c0000000c0f010101151b28020302010e0a16020c0a0102142a000a0391010cf92bd5098609e3dbf8d7810795f6cffbc503a19ed2f2ab01faabfec4cd018390f991d33bcdc2d9bd23e1db9c8b0bf5f3ded90aceebf3db099fd0939b03c4f9a6c9038ac5b189028fe2b0df4c000501b1014ef4a3b526e9bde908000901b1018feead03000501b10196cbc975efe126f7f922fed117aeaf0f000701b101c58b02000601b101dd1eb3200cf906001a01b10189010100000e8302000cff2bdb098609e8a08cdeb70799a089abd303a2e0849fbd01fba082c68b0183cddce1d53be992f29b23f2a4f7dd0bfbb6fd9f0ad3e1db8d09a3f4dfcd03c6cb9eaf038bfc9fef0290e0abe955000601da0198ece326fbbd8f07000901da01929eab03000601da0191af75efe12789ff22fed117b9990e000704da01c6dd02000504da0140fb1eb3200cff07001901da010e820102000008090402020b080608102a04010118180c070519000505fb011201020207043e10030518180c020a0110000c01d601832bdf0986079bbbdaa18703a3e0fabdc901fbedaff1df0183f69f97813bfbc8adaf23fdabb4e90bff8ebca30ad785cad909a6e2bd9903c7d798f3038cf694b30291b4a8c545000601d601b19dd72787bcd307000901d60193e8ff03000601d601bff375efe127968322fed117c0b50ad7bb068c9d03ade317000b01d6018301001a01d601fd0101000003061806122d03180412010115020101100000004701230d18100201020201121d010316102a000b04a701852be10986079cc9c2dbe103a4a1b5cccf01fc9486c7c901848ac0b1d73c84e38af92482eed3af0c80fa9be50ad8d7c2bf09a899abff03c89d9695038db38ed50291dea6f30197f988854fbdb691278dbcb552000901aa0194cea903000501aa0197d79575efe1279c8522fed117c4830ad98d068c9d03aea501d4e56fbb3a951eb31f0d8524001a01aa01fb010100000de102000d9d2bf9098607a9efa89c9903aaa6fb819701ffe496cdc10185fdcef1df3cf3a3edf124c595c1f70c978795fd0aecaee08709b9abddc703cee4f5ad03938ec9ed01f1ef92db7e9bc2f546f49dad27d5b9cd13abaaf50a90cdab059e8ea102e1cfa30199eead77acd727e49d22fed117efab7b000701a101cef702000601a1019122f31f0d9d06001a01a101e0010200000ddd02000da12bfd098603aba7f19fa30280b1c3f9950186a691a78b3d85d9a98524d09bff830c9aded5810aefd2cfd309bc99bb9303cff0eff13f000601d201c6e79dd504000901d201a6dec50da0bddb07000501d201ced6d3019a9cf10186abb15bb7b327f0a117f6c714000801d2018301000601d201a522f31d0da106001a01d201dc010200001a01020a0f17011e0c0201010119250501020301140000001c011912210f01020231070b0102010101011230000a03c9010da32bff098603abe8acaea90280d89aceff0186bab2c1e13d8ef486cf24d5df9dc90c9ccab4c30af1a4c7b909bdd0a9f903d0b6ed93360006019801c7859cbf040009019801aac78f0da2bdd1070005019801cf9cb9019ab4930186bfd35bb7b327f6a317fa95140007019801d0c9020006019801af22f31d0da306001a019801d9010006019801ad2c890986028299cbfc9101879fd8c78f3dbcf9dac124f1afb6a70ca5e5928d0af9be9eb7250006018c01d394dfbd040006018c01aeb2d591040009018c01bdd2810dacbd9f070005018c01d1f9b7019ba8bd0187a4fd5bb7b32894ad188c9b140007018c01d3a7020005018c0142e122f31c0dad07001a018c01cf010005018c010db92c9509863df49a8bfd2592c2edcb0cb0ebcf990b83a9ed9b08a7cfb8a303d6b8cf8902e2c592e101afcfb48d60d8d6c932d382d719d4c5bd0de88caf06b98ea703d59c9b019cb48901889ec95bb7b328b8b918a1ef0d87f506ffdd03d6cb01f4a57ffb439d22f31a0db90bd10a910983038101e701a5694d372321150f0b07050301130dc301010189002b0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1489,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block58 (.nil))
      27 2275 0x1b0217022a15040301011808030a18041000090384019d02000c8d2ae90986148ea5d5ccdb0992918fd1b506da8cc799c9038685dac5e701ea83b6a9f17acaf7f1af37dc9f9ca121b7acaac70b92b9b8ed09f6a3aed708d2bdb49703a7b6ba9d02f0e9e6dd01fe8789ab54000601b601e1faf926bf90f7148f8aa10ac4ecff05bff09113000501b6018ce39d6d99a724b38d22fed115ebbb09f6d5068c9d03a7c718000601b601c11eb3210c8d06001a01b6019c0100050384019702000c912aed09861494f8c8acf7099593f2abd906dca8988efd038786d0e3f301ead0e3d5c57af3baa6db37eed4d7b521c2b2e7d30b9690f7f109f9c79ea308d5ab91e303a8c2b4e102f1e3dba101fedb868754000501ce0149faabed26cbedc31495ddb50ac8aaeb05c1d8e514000601ce0191e16dbdb324bf9122fed115f2d709f9f9068c9d03a8d317000601ce01d51eb3210c9106001a01ce019601020000141b1a12060906040301221e02040314000907b0010f8d02000c972af30986149ef4f4bda10999d886b38f06dfd1d1bf8b0388c882918501ebc4e7d7837bb09df6dd388aa4f09321d2fcc3a50b9bd496b709febd85d508d9cfde9503aa94acc702f39aca8701ffd9819155000601b6019ef59b26def8b5149fda930acdc7cd05c4b5e313000501b6018dd7c76df3c524d19722fed115fdc109feef068c9d03aaa518000501b6013cf31eb3210c9707001a01b6018c010200000f8102000c9f2afb098614ac9ad9fdd9099fddcbe7d706e488f3a9f3038ac9eecd9d01ecdfc2aeab7c81a2e1b538af8fe6bb21e989bdbd0ba38394bf0a8584e4ed08dfab99ad03acaca1cf02f58eb38f028180fac95a000601b601cfd78326f8b1cd14ad80bb0ad4c3a505c8878b13000601b601b4cf6ebbdd24e99f22fed1168bf90a85b7068c9d03acbd17000601b6019b1eb3210c9f06001901b6010f8002000507b701fb02000ca32aff098614b2edccddf509a2e0aec1fb06e6a4c49fa7038bcae4eba901edacefd9ff7ca9e596e138c1c5a1cf21f48ffac90ba6dad3c30a88a8d4b908e298f6f903adb89c9302f688a7d30281d4f7a554000501b3014ae887f727858e9914b3d3cf0ad8819105c9efdf14000501b3018ee3936edfe924f5a322fed11693950a88db068c9d03adc918000601b301af1eb3210ca306001a01b301fa0100050c8b010cab2b87098614c093b29ead09a8e5f3f6c306eadbe68a8f038dccd1a7c101eec7cab1a77cfaea81b938e6b097f7228a9cf4e10bae89d1cb0a8ef0b3d108e7f4b29103afd0919b02f7fc90db0282fcf0dd51000601b30198e9df279ec7b114c0f9f70adefce905cdc18713000601b301c09b6fa881258dab22fed116a1cd0a8fa3068c9d03afe117000601b301d71eb3210cab06001a01b301ef01010000000caf2b8b098614c6e6a4fec909abe8d6d0e706ecf7b6ffc3038ecdc7c5cd01ef94f7dcfb7da3acb6e538f8e5d38b2295a3b1ed0bb1e190cf0a9294a39d08eae28fdd03b0dc8bdf02f8f6859f0283d0edb957000501e1014bb19ad327aba3fd14c7cd8b0ae2bad505cfa9db02e1cfa3018feedf6fcc8d2599af22fed116a8e90a92c7068c9d03b0ed31000501e1013deb1eb3210caf07001a01e101e9010100000c0a023c130203270c0909040c00000018040301020101183a0c021d060c19011026000501010601b9010000000cbd2b99098614de88b6cfab09b6b2b08ce506f4d8929ab9039290e5aef701f1a3d6b5e17eb194f1bf39b9a0e29122bbfa87d70bbed3ad9d0a9dd1e9e708f4e297a703b4c5f8cd02fca0dd8d0285f6e1fb54000601ba0186c5e927d7e88714def0910aeed38f05d5d88102fba2a7019191cd75efe125c3bd22fed116c28b0a9e85068c9d03b4d730000601ba01b11eb3210cbd06001a01ba01d501010000010700810ed102000cc12b9d098614e4dba9afc709b9b592e78906f6f3e38fed039391dbcd8301f1f183e1b57ed9d7a6eb39cbd69da522c780c4e30bc2aaeca10aa0f5d9b308f7cff4f303b5d1f39102fd9ad1d10286caded75e000601b6019ef6dd27e4c4d314e5c3a50af290fb05d7c0d502fc9bf30191c09175efe125cfc122fed116c9a70aa1a9068c9d03b5e330000601b601c51eb3210cc106001a01b601d001000504d301c902000cc72ba3098614eed7d5bff109bdf9a6eebf06fa9d9cbffb0394d38cfa9501f2e587e2f37f96baf6ed39e7a6b68322d7caa0b50bc7ee8ae70aa5ebc0e508fbf4c1a503b7a3eaf702fed1c0b70287c8d9e154000601e701c3c08b27f7cfc514efc0830af7addd05da9dd302fdd2a5019285f775efe125e1c722fed116d4910aa69f2a000501e701b501000601e701e31eb3210cc706001a01e701c8010200000101030102020101031106191305680f01300a0f140000001f0202131632030201161802030d020104021230000a04a7010cc92ba5098614f2818eefff09bfbad89bd106fbab84fad5039593c8899b01f38bdeb8dd7faadc91c339f0c193cd22dd8dbefb0bc9d9eaa90aa7bdb8cb08fdabb08b03b7e9e89902ff8ebad90287f2d88f51000601b601cfd8c527fdfdeb14f2e9cd0af98cd305db91fd02fe8f8b01929d9975efe125e7c922fed116d7df27000701b601b7fb02000501b6013eed1eb3210cc907001a01b601c5010100000ec102000ccd2ba9098614f8d481d09b09c2bdbaf5f506fdc6d5f089039694bea7a701f3d98be4b17fd39ec6ef3a82f6cee122e893fc870bcdb1a9ad0aaae1a8970980998dd703b8f5e2dd038088af9d0288c6d4eb5a000501b7014ce889b9288adab714f9bce10afccabf05dcfad102ff88d70192cbdd75efe125f3cd22fed116defb0d87f5068c9d03b98701d4e56fbb3f811eb3210ccd3d001a01b701c0010200000eb902000cd32baf09861582d0ade0c509c781cefdab0780f08fa0970397d5efd4b901f4cd8fe5ef0180908296f13a9ec6e7bf22f8ddd7d90bd2f4c7f30aafd78fc90984bdda8903bac7dac30381bf9e830289c4cff50197f988854d8cd2e7289de5a91583b9bf0b81e7a105dfd7cf0380bf89019391c375efe12685d322fed116e9e50d87f506ffdd03bad901f4a57ffb3f9f1eb3210cd30bd10a910983038101e701a5694d372321150f0b07050301130eb8010201ba00330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1489,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 230 0xeeb0200051e01d70217011404180414090e01180b0d0d0a021200062401d10100050601c90100051e01c7022319073a041b0c090203040902040103101300053201c10100050601b90100050601b70100050601af0100050601a3020100000e8b02030401021820251b060e04191400051a010e830200053a01ff023f0d2f1206011106010315010c0f00052001fd02020402050006010101181107185c150104012a07110602181000052801e10100050601dd0100052201db021206010f0405240c0c050402013007060402020414050200000dd1020100000dc502012500430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1489,2,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block60 (.nil))
      26 116 0xfff0200050601f30100050601dd0100050601c90100050601bb0100050601a70100051f019f0209190a180e150c2006010c0a01020e050f9d1400051f0197020100000f8f020f0206101b3401170217011302040e050f8d020300000f832000050601fd020100000ef102010900330101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1489,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 266 0xeeb0200053f01d7020e09021f4601010f1e01010a070103020102121500054101d3020e080702081110080e1e0201011818100105010214050ed1020300000ecb2000052201c702370e03180f090f09140101010118160101090808141700053601c30100050601bb0100050601b70100050601af0100050601a3020100000e8b0213211e120412011405160101050b070210050200000e831f00053c01ff020e0b3f0c0e070101010a0e160101090b0401121500051c01fd021807011404182907181104030505060105011400082801e30100050601dd0100052201db0210070c0c1918080b02031818020707010402010114050200000dd1020100000dc502012500430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block62 (.nil))
      26 137 0xfff0200050601f50100050601df0100050601c90100051d01bd0211083f0206011c0a031708010c050fbb1200051f01a90100051f019f020f04060e030830110106430202020e050f9d140005230199020100000f8f0216010f0208063b073502060301040101010112050f8d020300000f832400050601fd020100000ef102010900330101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block57 (.cons rankEight1155Head1297component_01Block56 (.cons rankEight1155Head1297component_01Block55 (.nil))))
      27 107 0xfed020202041b30070906012816020205020110050feb020300000fd71d00050601c30100050601b50100051a01a10206190423690e020816230e020c050200000f97150005060191020100000f890700050601fd0100050601f7020100000eeb02010900350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1487,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2369 0xec902000cc92ba3098614eeb5b0dce109bde9dbfbcf06fa91e5c9cb0394cdf3fec501f2e1f8e5c37f94e9f89d39e6c7b6d322d791a0e50bc7db8af70aa5dacb9508fdabb08b03b79e998702ff8ebad90287c5a8d155000601b301cfd8c527f78df514f2e9cd0af98cd305da94a302fe8f8b0192848775dbbf25e7c922f8cf16d7df27000701b301b7fb02000501b3013eed1eb3210cc907001a01b301c8010006078501cd2ba7098614f5879197c509c0ebfc96ab06fcad85dd970395ced487b901f3af98eaef7fbda5b1f139f8f9dcbf22e295ead90bcbb1f8f30aa8fdf2c90980998dd703b8a9fbc3038088af9d02889996f550000501b3014ce889b92883e8a914f9bce10afccabf05dbfccf02ff88d70192b2c375dbbf25f3cd22f8cf16defb0d87f5068c9d03b98731000509e2013f811eb3210ccd07001a01b301c30100050bb3010cd32bad098614ff81e1efdb09c5afacbeb506ffd5f5fac903978fe494e701f4a388f2f17ff9fec8af3a94c595a122f2dcd9c70bd0f49ded0aadf2edd70984bdda8903b9fbcf9d0381bf9e83028996fcab51000601b7018cd2e72896eff71583b9bf0b81e7a105ded9910380bf890192f89d75dbbf2685d322f8cf16e9e527000701b701bad902000601b7019f1eb3210cd306001a01b701bb01000505cd01b902000cd52baf09861582aad28d8d09c6f0bccbe30780e3c684af0397d09499a101f4c9d8f5c701808e9ca5993a9ddea89722f89efec10bd2dfd4eb0aafc4c1b10985f4c8ef03bac1c0bb0381fc98a50289c0f3bd55000601b70198eba1289d9d911586e3890b83c69705dfcda70380fbef01938fbb75dbbf268bd522f8cf16edb327000701b701bb9f02000601b701a91eb3210cd506001a01b701b801000501b701b102000cdb2bb50986158ca5a2e5a309cbb3ecf3ed07848cb6a1e1039991a4a6cf01f5bdc8fdc90180caf5bbd73ab9a9e0f92388e5edaf0bd8a1f9e50ab4b9bcbf098a9995a103bc9394950383b3878b028abed8f355000601b101bdb4cf28b0a4df1590dfe70b88e2f905e2a9e90382b2a10193d59575dbbf269ddb22f8cf16f89d27000701b101bcf102000601b101c71eb3210cdb06001a01b101b0010005049001a502000ce52bbf098609d2f9bdb6d30789d0c6d2df039bd394bcf101f6fed98af70181b08a8be93ae7a7bfc723a4b1a6910be1bb8cdb0abcd1df810991abbf9f03bef0caab0385e3eab5028c90accd4f000501ae014dfaaef128d086e115a1afd90b91bdc705e6eed70384e29f0194c9ab75dbbf26bbe522f8cf178aa328000701ae01bfcf02000501ae013ff91eb3200ce507001a01ae01a401020000000cf92bd3098609e284debc9f0794d8e7b4db03a0d6f4e9b501fa80f9a5d30182fab3ac8d3bc3a2fce323dbc897d50bf3edb2c70acd82a485099fd0939b03c4abb6d7038ac5b189028fb3d48152000501b1014ef4a3b526e2e7b708000901b1018feead03000601b101b1d775dbbf26f7f922f8cf17aeaf0e000701b101c58b02000601b101dd1eb3200cf906001a01b1018b010100000e8502000cff2bd9098609e6c88ee4a9079881d7d28d03a29884f6e301faf4e9add50183b78cc2cb3bdeeeb5c523ec8f86c30bf9afd7c10ad1f79f9309a3f4dfcd03c5fd8ab1038bfc9fef0290b1b9b755000601b10198ece326f4e3d107000901b101929eab03000501b10196f7b175dbbf2789ff22f8cf17b9990f000704a901c6dd02000504a90140fb1eb3200cff07001a01b10184010200000e8102000d832bdd098609e9caaeff85079a9cf7e5d903a398e4ffd701fbc289b3810183dfc7fc9f3bf1a0dbb123f793d0b70bfd86c5bd0ad59ac6c709a6e2bd9903c788eced038cf694b3029185a7db0197def89b4fb19dd72780e18d62000901d10193e8ff03000601d101a5ed75dbbf27968322f8cf17c0b50ad7bb068c9d03ade317000901d101200d8303001901d1010e80010200001804141503541d0204011206180d010b100000001d014305130202180a0f07120c27000b06e701852bdf0986079baac7efbf03a3d995849101fbe8d9b5d70183f3e5d9893bfab9eea723fcd5f5b10bfef1fcbb0ad6ec9aa109a899abff03c7cede8b038db38ed50291af9eed7ca18e8349000501a70186dfeb03000901a70194cea903000501a70197bd8b75dbbf279c8522f8cf17c4830ad98d068c9d03aea501d4e56fbb3a8b1eb31f0d8524001a01a701fd01000506d2010d9d2bf7098607a8ce88e58703a9ddd5b9c901ffb899d5df0185e6cab3813ce8e7d1af24bef1b0e90c94fb90a30aeac086d909b9abddc703ce95acf303938ec9ed01f1ef92db7e85e9ab46e884f327ced0d313a881ab0a8eeeb5059e8ea102e192bd0199d3f377acd727e49d22f8cf17efab72000701a501cef702000601a5019122ed1f0d9d06001a01a501e3010103000702c601df02000da12bfb098603aadeb5c2bd028085b9db8b01868f85ecd53cfb99f79b24c9f5fadd0c98d1fe9f0aede3ae8d09bc99bb9303cfa18faf39000701a101c586cb03000901a101a2b1db0d9e9a8507000601a101878d019a82af0186abb15bb7b327f0a117f6c713000801a1018301000601a101a522ed1d0da106001a01a101de010200000ddd02000da32bfd098603ab9ee5c6f70280ac89dde10186a3a3c9bf3d84b38a9124cfb89fd70c9abdb59d0aefb581e709bdd0a9f903cfe780cd3f000601a501c6e380a104000901a501a699d10da099cf07000501a501cecce7019a99cd0186bfd35bb7b327f6a317fa9514000701a501d0c902000601a501af22ed1d0da306001a01a501dc01020000010700810dd302000dad2c87098603ade0d5dd990281ed99eb8f018788b899d13db2b0e8df24eb83d8b90ca3d6c8930af7cda4a939000601c001d2c4b6e304000601c001aeb2d59104000901c001b9a19f0daa97c107000501c001d1a9a9019b8de30187a4fd5bb7b32894ad188c9b14000701c001d3a702000501c00142e122ed1d0dad07001a01c001d20102000023011236360d0203070804060c0000000101010613180c0c0c04030401111d02040c0306142a000a0199010db92c930986018881eac6cd3de9c7daa3258c91b6950caedb92870b81b79ac508a698c9bd03d5e7de9702e28898bf01afcfb48d60c886d732caa88919d090e30de5dcb106b880b903d4cbc5019c999701889ec95bb7b328b8b918a1ef0d87f506fec303d6cb01f3fb7fe5439d22ed1b0db90bcf0a910983038101e701a5694d372321150f0b07050301130dc50101018f00350101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1487,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block65 (.nil))
      33 2424 0x1070081000be72ac1098620d3ced98fd913cbe2b5bccf08f3f2c6ed8106c3f691e9c502fbfbc2a4ab01e3fda7e2cd77b5b9b3d336a3f797bd20c8e18e8b0aedcb84d909d5b9c5db08b7aafb85039cbdecc902e7e3d3d701f7bedadf70bfb4f147faaaab25bfe6fb13cff4a30aa3e1bd05add7ed74000501bb018991c96ac2b523c0e722f8cf15a6f109d7bf068c9d039d9518000601bb01831eb3220be706001a01bb01df01000507b901cb02000bf32acd098620f4e7bbb5cd13dfd7d6ecfb08fcf9a7bd9506cac7f2a4a902fefde2bf8701e5e587f2d178aeebe0cf36db8e898120e9eeebe70af8cfcecd09dfa3bbf708bff493e9039fe193fd02ead1b1a301f9baa5cb71b1e2c548c3bd8725e5f69713e3eddf0aae9b8105b390f172000601b9019cfd6baed923e4f322f8cf15bcc509e1ab068c9d03a0b917000601b901bf1eb3220bf306001a01b901ca0100050edc010bfb2ad50986218af7fcf9c513ecfb97e2c30982fde7f2cd06cefeb2cbc10380ffa2d0ef01e6ffc7fda978ffe2d3f736fff2d4d920fff7ffcf0afffdaac509e5ea8adf08c5cfcf8103a1f8d8f502ecc59aab01fae2829357000501b30148f49eef25ffaaff13f194870ab596d905b6e1c914000501b3018af9f56bf6f123fcfb22f8cf15cafd09e7f3068c9d03a2d118000501b3013be71eb3220bfb07001a01b301bd010006039201872ae109861480f0b992ef098c84c8c2e106d5d09386a5038481c2ebcb01e8e7a88dad79f99580f337b789c69d21a185ddab0b8b81f4b909efd480fb08ce98e7e503a59c80a902efb2f7f701fcddccff50000601df01bdb1cb26a5ba9b14858dc30abfd09d05bc9acd13000601df0185a96ce39524a18722f8cf15e0d109f1df068c9d03a5f517000601df01a31eb3210c8706001a01df01a9010100000c08071d072904020118180d0b12000508ee010202010101010c0c390f1847144f13041011000b0da9018d2ae70986148aeb89eb850990c7f8eaeb06d8f983a3d70385c2d2f8f901e9db9895af7ab5ee97b137d2d4feff21b1cccc990b90c499b309f4c8fc8908d2bdb49703a6edd48302f0e9e6dd01fddbb2b550000601b301e1faf926b8c1e9148f8aa10ac4ecff05bef78f13000601b301cb836d99a724b38d22f8cf15ebbb09f6d5068c9d03a7c717000601b301c11eb3210c8d06001a01b3019f0100050da9010c912aeb09861491bceaa5e90993ca9985c706db94a3b7a30386c3b381ed01eaa8b89adb7adea9d18537e587a4eb21bcd1968d0b949b87af09f7eca3bd08d5ab91e303a7f9b6bf02f1e3dba101feafa0d951000501b60149faabed26c59c9d1495ddb50ac8aaeb05c0dfbb14000501b6018cf9bf6dbdb324bf9122f8cf15f2d709f9f9068c9d03a8d318000601b601d51eb3210c9106001a01b601990100050a91019102000c972af10986149bb7bafdff09988dc9add106debd93d4d5038884c38f9b01eb9ca8a2dd7b9b82e7c33880d2ddcd21cd9884fb0b99ddaca909fce19ecb08d9cfde9503a9cb8a9902f39aca8701ffad868f54000601b6019ef59b26d8a3eb149fda930acdc7cd05c3bbfd13000501b6018dbf996df3c524d19722f8cf15fdc109feef068c9d03aaa518000501b6013cf31eb3210c9707001a01b60190010200000f8502000c9f2af9098614a8dafbf3c7099e9289e38906e2f3d3fbed038a8683a18301ecb6e8adb57bebf9daeb38a5b7a9a521e3a198e30ba18b88a10a83a7edb308dfab99ad03abe2cf9102f58eb38f0280d4e2d75a000601b601cfd78326f1d8d314ad80bb0ad4c3a505c78cd513000601b6019c916ebbdd24e99f22f8cf168bf90a85b7068c9d03acbd17000601b6019b1eb3210c9f06001901b6010f8402000504bc01ff02000ca32afd098614afacdcaeab09a194a9fde506e58ef48fb9038b86e3a9f701ed8488b2e17c94b594bf38b7e9cf9121eea5e2d70ba4e1f69d0a86cb94e708e298f6f903aceeb1cd02f688a7d30281a8d0fb54000501ba014ae887f726feb38714b3d3cf0ad8819105c8f58114000501ba018ecacd6edfe924f5a322f8cf1693950a88db068c9d03adc918000601ba01af1eb3210ca306001a01ba01fe01000501ba010700810ef302000cab2b85098614bcd09da3f309a798eab39d06e9c5b4b6d1038d88a3bbdf01ee9ec8bdb97ce5ac87e738dcce9ae92284aef6bf0bac8fd2950a8d91e3cf08e7f4b29103af85f6c502f7fc90db0282d0adc358000601cc0198e9df2797e7ef14c0f9f70adefce905ccc5d913000601cc01a7c56fa881258dab22f8cf16a1cd0a8fa3068c9d03afe117000601cc01d71eb3210cab06001a01cc01f2010200000101190b2d0405040101440302010e14000704cf010eed02000caf2b89098614c3a1fdded709aa9b8acdf906ebe0d4ca9d038e8983c4d301eeebe8c2e57d8de7c1bb38ef80c0d5228fb3c0b30bafe6c0910a90b58b8308eae28fdd03b091d98102f8f6859f0283a49be755000501b6014bb19ad327a4c2a314c7cd8b0ae2bad505ceae8502e192bd018fd6816fcc8d2599af22f8cf16a8e90a92c7068c9d03b0ed31000501b6013deb1eb3210caf07001a01b601ec010200000ed902000cbd2b97098614dac08facb509b4e2fbabbb06f3c0858ee70391cbd3e3e901f0fa98d5bf7e9bb7cba139afb0c58f22b683c3890bbcd6c1830a9bf0d4f908f4e297a703b3faf1d302fca0dd8d0285c9dde55a000601b30186c5e927d0fed914def0910aeed38f05d4db9f02fba2a70190f8d375dbbf25c3bd22f8cf16c28b0a9e85068c9d03b4d730000601b301b11eb3210cbd06001a01b301d801020000000cc12b9b098614e191efe79909b7e59bc69706f5dba5a2b30392ccb3ecdd01f1c7b8daeb7ec3f384f539c1e2eafb22c1888cfd0bc0adaeff0a9f93fcad08f7cff4f303b586d48f02fd9ad1d102869dcc8957000601e5019ef6dd27ddd98d14e5c3a50af290fb05d6c3cb02fc9bf30191a78f75dbbf25cfc122f8cf16c9a70aa1a9068c9d03b5e330000601e501c51eb3210cc106001a01e501d3010100000f040b320c1203010101260503010111040412000000720202012c0e1f01021d1502010c04030501122e000a01ba010cc72ba1098614eb8cc0bfaf09bca8cbeea106f98495bfe503948dc3fa8b01f2bba8e2ed7f80cc9bb339ddaea3dd22d1cefbeb0bc5efd3f90aa488f7bb08fbf4c1a503b6d8a7e902fed1c0b702879bb1bf0197def89b4cc3c08b27f0e0db14efc0830af7addd05d9a08d02fdd2a50191ece975dbbf25e1c722f8cf16d4910aa69f068c9d03b7b501d4e56fbb3ee31eb3210cc70bcf0a910983038101e701a5694d372321150f0b07050301130ecb010101b000390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1487,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xeef020d02020f0a0b0c19140101010130180110050eed020300000edb1d00050601d50100052401cd021302040101190f09270203010101010c0c171204030118000554010ecb0200050601c50100050601bd0100050601bb0100050601b30100050601a501000506018d010005060187020100000e810700052401ff021502021b280c0d0900060101012e010e020205010216050200000de51000051f01e1021507260a180810240c08070402040e050ddf020300000ddf1a00050601d3020100000dc7020306020117013b0802031305180d0a021005021b00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1487,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 231 0xeef020103060f0a17012906190a2402010e050eed020300000edb1b00050601d50100051c01cd021b300c010802190b0d09050801020e050200000ecb1700050601c50100050601bd0100050601bb0100050601b30100050601a701000506018d010005060187020100000e830700051e01ff020c01021819230d270902070b0201010112000558010de50200052301e1020d010405013123020406010a1a090102180112050ddf1800051d01df020100000dd5021f11750209030204030201020c050dd3020300000dc7020d0404010130011c0d070f09210803051005023200430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block66 (.cons rankEight1155Head1297component_01Block67 (.nil)))
      28 656 0x108b0201000010830800050601f70100050601e10100050601cd0100050601bf0100050601ab0100052201a1022907100807111811040316021701060204010b0114050200000f9b1d0005060193020100000f850700050601ff020100000ef502060611019718111002060502010c050ef302031b002801010e04be01108902000bd12aab09862096e1a4f4ef13a7a0e2f9a908e3a695da8706b7e0a0fde302f6b7b1f3ad01e0d4b7c59b75d6f2b6c535bee2c7ab208c87f7cd0ad9ada7ef09c3b7acfd08a7cfb8a30396bd8eff02e2c592e101f3f1bc996eede19746f49dad24f9f5dd13abaaf50a90cdab05a3d9fb73000601bb0191ff68fbf322fed122f8cf14ff9709c5b9068c9d03979317000601bb01951eb3220bd106001a01bb018801020000108102000bd52aaf098620a1e9c5d6eb13adf2c3b48d08e6a8b5f4e306b9fbc191af02f7b891fca101e1a1d7cac775ffadf09935d194ed9720978cc1c10add8495eb09c6dad4b108aabd95ef0397c8f1bb02e3bf87a501f4c5aabd6f93f0b3478ccea12586d09113b1fe890a948b9705a5c2a778000501bc0187c0bb699fff238ad522f8cf1586b309c8dd068c9d03989f18000601bc01a91eb3220bd506001901bc0110800102000001070081000bdb2ab5098620b2b5f6e9e513b7ed948ca308eaebe69ced06bda4b1aee102f8f9a289cf01e295c7d2c976bc8786d735ece0a5f920a7d3b0af0ae2c6bae509cbcfcfbf08aee1e2a103999ac59502e4f5f68b01f5c38ff36fcd879d47b197cf2599d7df13bbfae70a99a7f905a89ee902e192bd0188869569d691239cdb22f8cf15919d09cdd3068c9d0399f101d4e56fbb3ac71eb3220bdb0bcf0a910983038101e701a5694d372321150f0b07050301130ff5010101c0000d0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block69 (.cons rankEight1155Head1297component_01Block68 (.nil)))
      28 144 0x108b0201000010830800050601f70100052301e30210052c07180d04020203140415031104030112050fe1020300000fcd1e00050601bf0100050601ab0100051e01a302161b141c070a0401012b08070707010110050200000f9b190005060193010005060187020100000f81020100000ef5020f0206013e11060406170c0d18020e050ef302032200370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1483,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2474 0x17011521180f0405110502180c0d0e000805fa010ecf02000cc92b9f098614e79df4b6a509bac7e3bbcb06f7dfa6e7b70393c2cbe99901f28eadbf8f7ee985c5d139d2d3fcdf22cb98e4b90bc3ddcc930aa294f0a908fdabb08b03b686fae302ff8ebad90286eac9d555000601b301cfd8c527e9ae8914f2e9cd0af98cd305d898ef02fe8f8b0191d1e375b2fb25e7c922eccb16d7df27000701b301b7fb02000501b3013eed1eb3210cc907001a01b301ce0100050bbd010ccd2ba3098614ededb0a69909bdc8fed79706f9f9e5b7b30394c2ffc7dd01f2dbb2f7eb7f91b387f539e4fff7fb22d699c7fd0bc7b397ff0aa5b787ad0980998dd703b792ad8f038088af9d0287be9b8951000501b3014ce889b927f6848d14f9bce10afccabf05da80cb02ff88d70192808f75b2fb25f3cd22eccb16defb28000701b301b98702000601b301811eb3210ccd06001a01b3010612f4010cd32ba9098614f7e4ca8e8709c28ae7c0c906fda1c3afad039683cd95c301f3cefb8cf57fcdf7abab3a80c1f0e522e6dadda30bccf3c9e10aaaaaa9f30984bdda8903b8e3b8d10381bf9e830288bbd59751000601b6018cd2e7288985931583b9bf0b81e7a105dcdc950380bf890192c5d175b2fb2685d322eccb16e9e527000701b601bad902000601b6019f1eb3210cd306001a01b601c1010005039401bf02000cd52bab098614fb8ca8868109c3cbb58eaf06feaee2d7ab0396c3e784e501f3f5bde9a37fe28e8cbd3a89d7eeb322ec9b8f850bcedeafd70aabfbb5b50985f4c8ef03b9a991e70381fc98a50288e5bdf154000601de0198eba1288fb0951586e3890b83c69705ddd0830380fbef0192dce775b2fb268bd522eccb16edb327000701de01bb9f02000601de01a91eb3210cd506001a01de01be0102000009020202092a6c3c0f08010a020d0e00000012050218182807010e08021719010e26000a0fe8010cdb2bb10986158583c1edef09c88d9df7e10781d6c0cfa5039884b4d2cb01f4e985fead01809ed2aff33aa599e79d22fcdca4ab0bd49ee1b90ab0eed7fb098a9995a103bafa9da90383b3878b0289e2f7ff52000601b101bdb4cf28a2b19b1590dfe70b88e2f905e0abcd0382b2a10193a2a975b2fb269ddb22eccb16f89d27000701b101bcf102000601b101c71eb3210cdb06001a01b101b701000502e301ab02000ce52bbb098609cfd0a1fcdf078798dd979b039ac5b5fef501f6a9d3cc93018183c495cd3ad387dba323989e9d950bddb4df870ab98491c50991abbf9f03bdd6db970385e3eab5028bb483c14f000501b2014dfaaef128c288a515a1afd90b91bdc705e4eef30384e29f0194969775b2fb26bbe522eccb178aa328000701b201bfcf02000501b2013ff91eb3200ce507001a01b201aa0102000001070081000cf92bcf098609ded6aa86db07929d96a787039fc7b8d7c901f9aaeee7df0182cda7e1813baee3c3af23cfa28ee90befe0daa30ac9af84d9099fd0939b03c38fd6f3038ac5b189028ed69ac50197aad8c74ef4a3b526d5bad363000901b0018feead03000501b00195fdf375b2fb26f7f922eccb17aeaf0f000701b001c58b02000601b001dd1eb3200cf906001a01b00191010100000e8b02000cff2bd5098609e39892f08d0795c4f49f8103a18886a5af01fa9eb6fce9018389ec84b73bcaa5bc9923dfe3a48f0bf5a18c850acea2a79f09a3f4dfcd03c4e0e2b5038bfc9fef028fd3d4d37bbda6bd59000501b001e7b0d503000901b001929eab03000601b001c3b575b2fb2789ff22eccb17b9990e0007048701c6dd02000504870140fb1eb3200cff07001a01b0018a010200000e8702000d832bd9098609e699ae8bd90797dfb2eefd03a288ba83f301faebbcb5c50183b299c6db3bdcd1b7b523eae487d30bf8f6d7f10ad1c4bea309a6e2bd9903c5ec94e1038cf694b30290a7a6877be3a8c959000501ad01f3aa8103000901ad0193e8ff03000501ad0196f1e175c28927968322eccb17c0b50ad7bb068c9d03ade318000b01ad018301001a01ad018601000605a801852bdb098609e7d9fbd9bf0798ecd296fb03a2c8d3f39501fb91ff91f30183c6b0a7ed3be5e7b58323f0a4b9b50bfae1bde70ad395c9e509a899abff03c6b1edf7038db38ed50290d18ee17bf6a9cf46cfd3ff26f9a6d757000901aa0194cea903000501aa019788f775d48f279c8522eccb17c4830ad98d068c9d03aea501d4e56fbb39f71eb3200d8524001901aa010e83010100000de902000d9d2bf3098607a68bc9f6e303a8cb8aaaad01fee09fe69b0185b8c1b5c53cd3ef98ab24b2a98ecd0c90e384ef0ae6e2d3fd09b9abddc703ccf69bff03938ec9ed01f1ef92db7ddab69754000501aa01c0fedf03000901aa019e8ea103000601aa019eff77acd727e49d22eccb17efab0e000701aa01cef702000601aa019122e11f0d9d06001a01aa01e801000501aa01e502000da12bf7098607a8a688c6df03a9cbbe88f101ffada59ef70185e0eef7e93ce69b93c724bda9f2910c94b8d0db0aea84eb8109bc99bb9303ce81ceab039488beb101f2b8a5b77e80b8a346cfd3ff27ccf88b13a1ae970a8bb0c9059fd8f502e098f10199cdab77d0e327f0a122eccb17f6c775000801a7018301000601a701a522e11f0da106001a01a701e4010200000de302000da32bf9098607a9b3a7eedd03aa8bd7f89301ffd3e7fba50185f585d8fb3cefb1919524c2eaa3f30c96a3b6d10aebd5f6c33b0006019e01cec7a7c1040006019e01c69ec7e5040009019e019dbed50d9bd1cb070005019e01cdadc30199e4c10186bfd35bb7b327f6a317fa95140007019e01d0c9020006019e01af22e11e0da306001a019e01e201020000000dad2c83098603acccd9a4bd028194b5c98b0186d9f7bed53d9d9f859b24deac9cdd0c9fb9b49f0af3ebb08d320006019201d1a3e5af040006019201aeb2d591040009019201b0bfdb0da5cc85070005019201d0898d019ad8af0187a4fd5bb7b32894ad188c9b140007019201d3a702000501920142e122e11d0dad07001a019201d7010006019201b92c8f09860187d38085c13dd4a2f6ef24ffaec7a90caaba97e30afdd1f5991f0006019201d4c5fcb3040007019201cfb48d030009019201c7a7af03000a019201aa99019be3b301889ec95bb7b328b8b918a1ef130007019201d6cb0200060192019d22e11b0db906001a019201cb0100050192010dbb2c9109860187e796e6d33dddb8f4bd2584eef98b0caca4fdd90affa380db08a3aaebf103d58bd5c902e18ea3fb01afe9c3f760a6e6f332b8f2ed19cb8dfd0de0fcb506b5e4dd03d3efdb019bfac90188b2eb5bb7b328bebb18a5bd0d87f506fc8f03d79101f3a77fb943a722e11b0dbb0bcb0a910983038101e701a5694d372321150f0b07050301130dc90101018f00370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1483,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block71 (.nil))
      29 2117 0xfc502000bfb2ad1098620ffc5e8909913e690a4f08f08fff090e1c106ccdae1d08502fffadaf5eb01e6b083ad8d78d68df99336ecfad9fd20f4c9cfcb0afc98c59909e2baaf9b08c5cfcf8103a0e8e58902ecc59aab01fa8bd69f5b000501bc0148f49eef25f2a0bb13f194870ab596d905b4f2ad14000501bc018aca896bf6f123fcfb22eccb15cafd09e7f3068c9d03a2d118000501bc013be71eb3220bfb07001a01bc01c401000501bc01b102000c872add098621a0d393bfdd13f9fed8bfeb0988f3e2b4a506d3aa9dbff90382fbf691b701e89793d7a179cf96bfff37a3fecbd12195cbfa970b8799a8dd09eca0f4a708ce98e7e503a48afc8d02efb2f7f701fc86cabb5a000601b601bdb1cb2698a2c714858dc30abfd09d05baa9c113000501b6018bd58d6ce39524a18722eccb15e0d109f1df068c9d03a5f518000601b601a31eb3220c8706001a01b601b001000501b601a702000c8d2ae309861483f5f2a7d9098db5cb9dd706d6d1fbb7f30384bcc3df9d01e98adbecab7a8bdae3b537bfc0c4bb21a68d8fbd0b8cd9dabf09f19496ed08d2bdb49703a5dc87cf02f0e9e6dd01fd8484c954000601b601e1faf926aba3cd148f8aa10ac4ecff05bd858b13000601b6019acf6d99a724b38d22eccb15ebbb09f6d5068c9d03a7c717000601b601c11eb3210c8d06001a01b601a601000504b701a102000c912ae70986148ac5ae97cd0990b6e6b9a306d8ecba87ef0385bcf7bde101e9d7e1a5877ab488a5d937d1ecbfd721b18df3810b90afa6ab09f4b6adf108d5ab91e303a6e7b9fb02f1e3dba101fdd7d5fd54000501b30149faabed26b7f9d11495ddb50ac8aaeb05beece714000501b3018cc8fb6dbdb324bf9122eccb15f2d709f9f9068c9d03a8d318000601b301d51eb3210c9106001a01b301a001020000000c972aed09861494bcc7ffbb0994f8cfa2d506dc9497ffe90386fdc58bc701eacba9ba917af0ccc98f37edaeb8c121c1cf88a70b95efd88d09f9a9d0b708d9cfde9503a8b8c5bd02f39aca8701fed5908b57000601ce019ef59b26cafad7149fda930acdc7cd05c1c8b113000601ce018ebd6df3c524d19722eccb15fdc109feef068c9d03aaa517000501ce013cf31eb3210c9707001a01ce0197010100000509271813030216020b0d1102040114000904f5010f8b02000c9f2af5098614a1dbbfdfa3099afb85d9ed06e0c9959fe10388feacc8cf01ebe5b4abc97bc1a7cdd7389286aef921d7d0cfaf0b9d9aefe509ffedfebf08dfab99ad03aacfaa9502f58eb38f01fffcb2f355000601b601cfd78326e4a6df14ad80bb0ad4c3a505c597e913000501b6018deb956ebbdd24e99f22eccb168bf90a85b7068c9d03acbd18000601b6019b1eb3210c9f06001a01b6018a010200000f8502000ca32af9098614a8aafbcf97099dfca0f5b906e2e3d3efdd0389fee0a79301ecb2b9e4a57be9d58ffb38a4b2aa9521e2d1b2f30ba0f0bbd10a839095c308e298f6f903abdadcc102f688a7d30280d084a75a000501df014ae887f726f0fce314b3d3cf0ad8819105c6ffc514000601df0199c16edfe924f5a322eccb1693950a88db068c9d03adc917000601df01af1eb3210ca306001901df010f84010200000202121e0327030102010101060c1e130501120000001601021816021821271304020c29000b01df01ab2b81098614b5c9f3aeff09a3fed7acd106e798d18fd5038bffc7e49b01edccc4d5dd7cbab094c338c98aa0cd21f8d2f9fb0ba89bd3a90a89d4c3cb08e7f4b29103adf1c19902f7fc90db0281f7a78f50000601df0198e9df278aa8eb14c0f9f70adefce905cacefd13000506a0018ef6996fa881258dab22eccb16a1cd0a8fa3068c9d03afe118000601df01d71eb3210cab06001a01df01f90101000004052d03181502010a0d140414060e0000000915150e0d051201140202182c0202011028000b04c101af2b85098614bc99af9ef309a6fff2c89d06e9b38fdfd1038cfffbc2df01ee99ca8eb97ce2ddd6e738dbb69be92283d3ddbf0babf19f950a8cf6dacf08eae28fdd03aefcf3c502f8f6859f0282caf8c350000501b3014bb19ad32796feef14c7cd8b0ae2bad505ccb6d902f7f8dd018fa4c575b2fb2599af22eccb16a8e90a92c7068c9d03b0ed31000501b3013deb1eb3210caf07001a01b301f301000601b301bd2b93098614d3afc0e6c909b1c491e8e706f18feaf7c30390c1b0cdcd01f0a79d94fb7deffcfee5399bd08b8b22aa96b9ed0bb8dce8cf0a98aeab9d08f4e297a703b2e4e3df02fca0dd8d0284efd5b950000601b30186c5e927c3abfd14def0910aeed38f05d2e1db02fba2a70190c6df75b2fb25c3bd22eccb16c28b0a9e85068c9d03b4d730000601b301b11eb3210cbd06001a01b301df010005038e010cc12b97098614d9fefcd6bd09b4c5ad84b306f3aaa9c7bf0391c1e4ac9101f0f4a2cdd77e98aac18939adfc86a722b5979db10bbcb2b4bb0a9bd0c2a108f7cff4f303b3f0968b02fd9ad1d10285c3a6ed51000601db019ef6dd27d0828114e5c3a50af290fb05d4c9b702fc9bf30190f58b75b2fb25cfc122eccb16c9a70aa1a9068c9d03b5e330000601db01c51eb3210cc106001a01db01d901010000180b01301d2a0c0a020302150c0000000e03020c172516023009030a02010e24000a01ba010cc72b9d098614e3f696beab09b98795ede506f6d287bfb9039382b1f9f701f1e7eae2e17ed4eee4bf39c9bdff9122c5d8b2d70bc1f2e69d0aa0c3e4e708fbf4c1a503b5c1a1cd02fed1c0b70286c0e0fb0197aad8c74cc3c08b27e3838714efc0830af7addd05d7a58102e098f10191bacd75b2fb25e1c722eccb16d4910aa69f068c9d03b7b501d4e56fbb3ee31eb3210cc70bcb0a910983038101e701a5694d372321150f0b07050301130ed1010101b000310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1483,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 169 0xee10200050601db0100053301d3020c070417432a040905070c010c0f00054101d1021d07241e04020b061f0f021807010e050ecf020300000ecb1a00050601c30100050601c10100051c01b902050602072c08145e1702014305010e050200000eab17000506019301000506018d010005060187020100000e850700050601eb0100050601e50100050601e30100050601d90100050601cd020100000dcb02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block73 (.nil))
      31 183 0x10950201000010910215020202190e04060a1f0431020d0403020101011405020000108b2400050601ff0100050601e90100050601d30100050601c70100050601b30100050601a90100050601a3010005060199020100000f8d020e0301030201240c2c0201010b0d0f0204030c0a010216050f8b020300000f87020100000efb021803020401010110063d030502034502010112050200000ef5020b02060118182f01240502040f0102081005025c003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1483,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xee10200050601db0100053d01d3020601181206180d07020101041004170a0f01121500054701d1020c090101013d160b010126070101030e070212050ecf020300000ecb1e00050601c30100050601c10100051e01b902020d040a140c101103020131050b080110050200000ead19000506019301000506018d010005060189020100000e850700050601eb0100050601e70100050601e50100050601d90100050601cd020100000dcb02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block75 (.nil))
      31 204 0x109702071e081b08020c170102181816030e051095020300001093020a0b40040302012f04050207030203011005020000108b3300050601ff0100050601e90100052101d5020206011808201507020101181811070110050fd31600053701c70100050601b30100050601a90100050601a3010005060199020100000f8d02160c3e1b012f01050804010303010e050f8b020300000f87020100000efb021507301107280805020a02020334000616010ef5020a0d171c1e0b060f1f0c080502010e050214003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1481,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2505 0x1d01220c02120b0a03010301192504020101030114000000180f0a560c0b010405030a030c25000a0bc2010cc92b9d098614e3d296a38709b8f6e79bc906f6c687b6ad0392fcf7dec301f1e4c7ebf57ed393acab39c8da9fe522c59cc6a30bc1deece10aa0b282f308fdabb08b03b5bbabd102ff8ebad90286bd9a9751000601b601cfd8c527e2be9314f2e9cd0af98cd305d79b9502fe8f8b0191b8d1759ed925e7c922e6c916d7df27000701b601b7fb02000501b6013eed1eb3210cc907001a01b601d101000504a301cd02000ccd2ba1098614eaa0bfedc309bbf7bff7cd06f8e095a4c10393fd95a7ef01f2b1bffea97efbb9f2f739db8385d922d09bb6cf0bc5b3e7c50aa3d3d1df0980998dd703b6c6c5f5038088af9d028790dd9354000501ba014ce889b927ef91ff14f9bce10afccabf05d982c902ff88d70191e6f5759ed925f3cd22e6c916defb28000701ba01b98702000601ba01811eb3210ccd06001a01ba01cc01000811e4010ec502000cd32ba7098614f495fe9d9d09c0b8c581d306fc87aa89df0395bdc1d5f101f3a4f499f77fb7f3dce939f6c09ec722e0d9df910bcaf39fdb0aa8c688810984bdda8903b897adab0381bf9e8302888e81cd55000601b3018cd2e728828fe11583b9bf0b81e7a105dbddd70380bf890192acab759ed92685d322e6c916e9e527000701b301bad902000601b3019f1eb3210cd306001a01b301c401000602ea01d52ba9098614f7bd9382bb09c1f8f1afd506fd94b180e90395fdd0bac701f3cbb0a3917fcc87808f39ffd4d1c122e69997a70bccdddd8d0aaa96efb70985f4c8ef03b8dcfabd0381fc98a50288b7e38b50000601b70198eba12888b9d71586e3890b83c69705dcd1b10380fbef0192c3bd759ed9268bd522e6c916edb327000701b701bb9f02000601b701a91eb3210cd506001a01b701c101000502e501bb02000cdb2baf09861581b2d1b29509c6b9f6b9db0780bbc5e6870397bdfce8c901f4bee4bedf018088c0ea813a9b91eaaf22f6d7bfe90bd29d95a30aaf89a5d9098a9995a103baade1f30383b3878b0289b587c555000601ae01bdb4cf289bb7b91590dfe70b88e2f905dfacbf0382b2a1019388f3759ed9269ddb22e6c916f89d27000701ae01bcf102000601ae01c71eb3210cdb06001a01ae01ba01000602de01e52bb9098609cdfbd49fe50785fce8b9b90399fec6dff701f5ff90ece10180eda19abf3ac8f7e991239294d8d70bdbb1c89d0ab79daae70991abbf9f03bd89e3cd0385e3eab5028b85eefb019790c8dd4dfaaef128bb898715a1afd90b91bdc705e3ef810384e29f0193fccd759ed926bbe522e6c9178aa378000701b001bfcf02000501b0013ff91eb3200ce507001a01b001ad01000504b4019502000cf92bcd098609dcff8febf90790ffade09d039effdaced301f8ffe9c8e50182b6e1fbbb3ba4c3e6d523c98f8ab30beddaae910ac7c5b583099fd0939b03c2c1e781038ac5b189028ea7bde77aef84e953000501ad01cee4a103000901ad018feead03000501ad0195e481759ed926f7f922e6c917aeaf0f000701ad01c58b02000601ad01dd1eb3200cf906001a01ad019401000504b4010cff2bd3098609e1c094f5ff0794a6c2c5bb03a0c086fcd501f9f39de4b30182f39be5ad3bc080ffc323d9cdb2f50bf399e6a70accb7eba509a3f4dfcd03c492ceb7038bfc9fef028fa4e2a17ba7fe8f50000501d701e0d79703000901d701929eab03000601d701a9b7759ed92789ff22e6c917b9990e000704ae01c6dd02000504ae0140fb1eb3200cff07001a01d7018d0101000009015c010318080b02020d090312000512011910430a052f01060c01020201010e0f000a0aab010d832bd7098609e4c0edd2830796c0d0b3cf03a1c0a4c68101fac095f6e701839bc2abf93bd2a9e5b723e4cca3a10bf6eee18b0acfd9ba9109a6e2bd9903c59de8db038cf694b3028ff8a59d7bcdf9d350000501b001eccebb03000901b00193e8ff03000601b001d7db75c28927968322e6c917c0b50ad7bb068c9d03ade317000b01b0018301001a01b00189010100000e8702000d852bd9098609e6819a80850797cdd7aad903a280b3aad701fae6d280810183afd5cf9f3bdbbe98b123ea8bdbb70bf8d99ebd0ad1aaa1c709a899abff03c5e3b5ed038db38ed50290a286db7be0f7b546c3bbc526f2ca8d61000901a70194cea903000501a70196eeed75d48f279c8522e6c917c4830ad98d068c9d03aea501d4e56fbb39ed1eb3200d8524001901a7010e8602000507c7010d9d2bf1098607a4eaaabfd103a881e4e2df01feb4a2eeb90185a1bcf6e73cc9b2fbe924ac84fdbf0c8ed6ff950ae4f3facf09b9abddc703cca6d3c503938ec9ed01f1ef92db7dc4dccd4a000501a701ba95e503000901a7019e8ea103000601a70184c577acd727e49d22e6c917efab0e000701a701cef702000601a7019122db1f0d9d06001a01a701eb01000601a701a12bf5098607a784b8ade503a98282ac8b01ff819b80ed0185c9e3bdb33cdbdbe1dd24b783edeb0c92abf9f90ae895c9bb09bc99bb9303cdb1ede9039488beb101f2b8a5b77dead89146c3bbc527c68d89139e84cd0a89d1d3059fd8f502dfdc8b0199b2e977d0e327f0a122e6c917f6c771000801a4018301000601a401a522db1f0da106001a01a401e701010000000da32bf7098607a891bfa4ef03a9c29190e101ffa7d78a870185ddf6e0d93ce4f094d724bcc3a6810c9496b7ab0ae9e6b0f138000601a101cdf7bafb04000601a101c5fcabc704000901a1019991970d99adc907000501a101ccddf10199c9fb0186bfd35bb7b327f6a317fa9514000701a101d0c902000601a101af22db1e0da306001a01a101e5010100000ddb02000dad2c81098603ac82db888f0280e883b8890186c2d791973d92d693b924d880beef0c9daaeaa50af1fab5ff350006019b01d0d3bcd5040006019b01aeb2d591040009019b01ac8ef90da3a6a7070005019b01cfb8ff019abdd50187a4fd5bb7b32894ad188c9b140007019b01d3a7020005019b0142e122db1d0dad07001a019b01da010200000dcf02000db92c8d09860282ceebefa50187bbcae4fb3dc9d0c59524f8fd8ff30ca8a9dad10afbdfa2c32f0006019901d3f58bc1040007019901cfb48d030009019901c2f2d5030009019901d2d9c3019bc8c101889ec95bb7b328b8b918a1ef140007019901d6cb0200060199019d22db1c0db906001a019901ce01020000010700810dcd02000dbb2c8f09860187cfde88a13dd2e4f88f24febcc8890caa9498830afdb089f908a1f3fd8b03d4bad8d302e0d1a9d901afe9c3f76096978132b0989f19c6d8cf0ddeccb706b4d6ef03d39ef9019bdfd30188b2eb5bb7b328bebb18a5bd0d87f506faf503d79101f2fd7fa343a722db1b0dbb0bc90a910983038101e701a5694d372321150f0b07050301130dcc0102019c00370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1481,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block77 (.nil))
      36 2726 0x108d02000bd52aa90986209194cbab8d13a3f2e0b3bb08e1e2daaed506b6d0f5bbe902f5f69e8fc701e0adabd69175c2b5ad8f35b5bb94c12086bd8ca70ad7bf848d09c1e394b708aabd95ef0395f6b1bd02e3bf87a501f3c7848b6edabc85478ccea124f3bed713b1fe890a948b9705a2e4b173000501bb0186fabd699fff238ad522e6c91586b309c8dd068c9d03989f18000601bb01a91eb3220bd506001a01bb018c01020000108102000bdb2aaf098620a1d8b3a5a313ade89ee39508e6a3dfb8db06b9f88aa18702f7b6cabdc901e1a0dff1df75feef978135d0f8adaf2096fbb4e90adcfebca309c6d5cad908aee1e2a10397c798f302e4f5f68b01f4c4a8c56f93b5ab47b197cf2586bcb913bbfae70a99a7f905a5bfbf78000501d50187bff369d691239cdb22e6c915919d09cdd3068c9d0399f118000501d5013ac71eb3220bdb07001901d501108001020000150401010101010a26180c0a010109330c011219000712ee010feb02000be72abb098620c2e08399cf13c1d39bc2c908efa5e9cce706c0c6b3ebc302fab7a399cd01e387c8a8fb76f7e2eae53687f2df8b20b7f885ed0ae7fdaccf09d0bab79d08b7aafb85039ae8e7df02e7e3d3d701f6bef1b97085a7f747faaaab25acb7fd13cff4a30aa3e1bd05aaf5db73000501b90188cadf6ac2b523c0e722e6c915a6f109d7bf068c9d039d9518000601b901831eb3220be706001a01b901ea01000512e9010bf32ac7098620e3e7d38dfb13d5be98a1fd08f8a7f3e0f306c794ddb5ff02fdb7fbf5d101e4eeb0e09777f0d6bec936beed90e720d8f4d6f10af2fc9cfb09da9fa3e108bff493e9039e8ab6cb02ead1b1a301f8b9baad57000601c001c3bd8725d2b3c113e3eddf0aae9b8105b0abf713000501c00189d5cb6baed923e4f322e6c915bcc509e1ab068c9d03a0b918000601c001bf1eb3220bf306001a01c001d5010103000701c001c902000bfb2acf098620f9ecdddbc313e2daebb6f508fea9a598fb06cbc8f992a702ffb8b788a901e688a184ff78c1a3cbe136e3bedccf20eef2b7c90afaa692c309e0e2c1b908c5cfcf8103a0a0eb9302ecc59aab01f9e0c0a55a000501c00148f49eef25ebdb9913f194870ab596d905b3fadf14000501c0018ab2936bf6f123fcfb22e6c915cafd09e7f3068c9d03a2d118000501c0013be71eb3220bfb07001a01c001c801020000010700810fb502000c872adb0986219af4adcfef13f6c5e896a90987abafad8706d297a2dce30382b98fe4ad01e7ef89bc9b79ba979fc5379ab98eab218fef88cd0b85a582ef09eac7adfd08ce98e7e503a3c2b9ff02efb2f7f701fbdb899964000601b601bdb1cb2691d6dd14858dc30abfd09d05b9b0fb13000501b6018bbcff6ce39524a18722e6c915e0d109f1df068c9d03a5f518000601b601a31eb3220c8706001a01b601b401000501b601ab02000c8d2ae109861480bba6c683098becb4b78d06d5beb7c2810383f9bc92af01e8e2bdd7e979f6d189b737b5f6a79921a0adb18f0b8ae4bb8509efb9e49f08d2bdb49703a593a1b502f0e9e6dd01fcd8add354000601b601e1faf926a4d4bf148f8aa10ac4ecff05bc8c8913000601b60182b56d99a724b38d22e6c915ebbb09f6d5068c9d03a7c717000601b601c11eb3210c8d06001a01b601aa01000501b601a502000c912ae50986148789d090bf098eed8d939106d7d8c5b0950384f9d9dbdb01e9afb5ea9d7a9ef7d08337c89f8d8d21abaca1bb0b8eb9b5e909f2dbb38b08d5ab91e303a69ebbd902f1e3dba101fdabf0cf54000501b60149faabed26b1a8ab1495ddb50ac8aaeb05bdf3bd14000601b601b0d96dbdb324bf9122e6c915f2d709f9f9068c9d03a8d317000601b601d51eb3210c9106001a01b601a401000501b6019b02000c972aeb09861490ff8ec0990993ae929d9706daffda95b30386ba8689dd01eaa2ea85eb7adbb1b9f537e3dca5fb21bbeac9fd0b93f8edff09f7cde9ad08d9cfde9503a7efa38f02f39aca8701fea9958954000601b6019ef59b26c4a68d149fda930acdc7cd05c0cecb13000501b6018cf68f6df3c524d19722e6c915fdc109feef068c9d03aaa518000501b6013cf31eb3210c9707001a01b6019a01000501b6018f02000c9f2af30986149e9be1d5910999afc3d59f06dfb3f5f1db0388bac19cb501ebbcdaaad37babfec78d3888adf1e321d1e8aad50b9ba2e3c709fe91878508dfab99ad03aa85d7d702f58eb38f01ffd09b8154000601b601cfd78326ddcde514ad80bb0ad4c3a505c49db313000501b6018dd2d76ebbdd24e99f22e6c9168bf90a85b7068c9d03acbd18000601b6019b1eb3210c9f06001a01b6018e010200000f8902000ca32af7098614a4ea8b9fcd099cb09cb1a306e1ce83dfef0389badee5e101ec89d2bd877bd4a58dd9389ad6d7d721dce79b810b9ef7deab0a81b2d5f108e298f6f903ab90f1fb02f688a7d30280a3ddfd5a000501b6014ae887f726eaa1d114b3d3cf0ad8819105c684e702dfdc8b018e80fb6edfe924f5a322e6c91693950a88db068c9d03adc931000601b601af1eb3210ca306001901b6010f8802000501b601fd02000cab2aff098614b286deb4c509a2b1cde9ab06e6829fbc97038bbb99f8b901eda3c2e1ef7ca4f29af138bfa8a3bf21f2e4fbd90ba6a1d3f30a87f5f3c908e7f4b29103ada7a6c302f7fc90db0281cae3f554000601b60198e9df2783c9a914c0f9f70adefce905c9d3cf02f6ff91018eddc3759ed9258dab22e6c916a1cd0a8fa3068c9d03afe130000601b601d71eb3210cab06001a01b601fc01000501b601f702000caf2b83098614b8d587ff8109a5b2a6c5af06e89cadaaab038cbbb7c1e501edf0baf4a37ccd98e1bd38d1d189b321fde3ec850ba9f6ced70a8b97c2b508eae28fdd03aeb2c0e702f8f6859f02829ea6f154000501b6014bb19ad327909d9514c7cd8b0ae2bad505cbbb8302f7f8dd018f8be7759ed92599af22e6c916a8e90a92c7068c9d03b0ed31000501b6013deb1eb3210caf07001a01b601f601000501b601e302000cbd2b91098614cfe799c3d309aff4dd87bd06eff7ddebf1038ffc9f82bf01effddfb4d97dda9fd8c73991dfee8922a49ff59f0bb6dffcb50a96cd96af08f4e297a703b299dce502fca0dd8d0284c2d1a354000601b60186c5e927bcc2cf14def0910aeed38f05d1e4f902fba2a70190ade5759ed925c3bd22e6c916c28b0a9e85068c9d03b4d730000601b601b11eb3210cbd06001a01b601e2010200000edd02000cc12b95098614d6b5c38e8f09b2f5b5e3c106f291ebda850390fcbccbeb01f0cad7c78d7e82c69f9339a488d3fd22af9ee5cb0bbab4f7990a99eee59b08f7cff4f303b3a4f78902fd9ad1d1028596949f5a000601ca019ef6dd27c996bb14e5c3a50af290fb05d3ccad02fc9bf30190dc89759ed925cfc122e6c916c9a70aa1a9068c9d03b5e301d4e56fbb3ec51eb3210cc13c001a01ca01dc010200000c1818780f050806241901010c12000701bb010ed502000cc72b9b098614e0ab81bde909b7b6baedc706f5b980bfa30392bce8f9ed01f1be8be2db7ebf80898539bfc5eceb22bfdd8e8d0bbff4afaf0a9ee19bbd08fbf4c1a503b4f5debf02fed1c0b7028693b8d9019790c8dd4cc3c08b27dc949d14efc0830af7addd05d6a7bb02fdd2a50191a1bf759ed925e1c722e6c916d4910d87f506faf503b7b501f2fd7fa33ee31eb3210cc70bc90a910983038101e701a5694d372321150f0b07050301130ed4010201b400410101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1481,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xee50200050601df0100053501d7020d07182d57211b1f040606020c050ed51200053901d302022c0914151f0b0a02010d0202010601101300055501cf0100052101c70218040e1218210602070b0c160212070110050ec5020300000ec31c00050601bb0100050601af01000506019701000506018f020100000e8b020602031814010704681d301c03010e050200000e891d00050601ed0100050601e90100050601e70100050601db0100050601cf020100000dcd02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block79 (.nil))
      32 121 0x10a10200050601990100050601950100050601054b0110830200052101ed021003020718180a1f1f0e070309030b0210050feb020300000fd71c00050601c90100050601b50100050601ad0100050601a501000506019d01000506018f020100000f890700050601ff020100000ef9020109003d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1481,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xee50200050601df0100053501d7020e041f102d040601041c24050c050ed51200053701d50201010f073211062a0902050403010701101300055301cf0100051f01c702030107071130300c0c060b0501020e050ec5020300000ec51a00050601bd0100050601af01000506019701000506018f020100000e8b0219171c0c0c0d08021918050c07010e050200000e891d00050601ed0100050601e90100050601e70100050601dd0100050601cf020100000dcd02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block81 (.nil))
      32 205 0x10a3021601012d032907071001170115040e0510a115000525019b01000525019702040301010101183e0a12063710010d09312f02011405109502030000108f0201000010832600051f01ed02010128071a0d04040316021805140e050feb1400051f01d90100053a01cb021107201030180d09010e020701020e050fc91400051b01b7021506190a26150118110906070404020210050fb5020300000fad1c00050601a701000506019d010005060191020100000f8b0700050601ff020100000ef9020109003d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block70 (.cons rankEight1155Head1297component_01Block64 (.cons rankEight1155Head1297component_01Block63 (.cons rankEight1155Head1297component_01Block61 (.cons rankEight1155Head1297component_01Block59 (.cons rankEight1155Head1297component_01Block76 (.cons rankEight1155Head1297component_01Block74 (.cons rankEight1155Head1297component_01Block72 (.nil)))))))))
      20 1981 0x60f8d01cf2aa50986208694f3e1f5139da692a19308dee2e5b1fd06b4b7b0e0b102f4f6a1e5ff01dfe0c7bd99759a99a08735a3978ec91ffbc188df0ad3eb82f509bec2b1ef08a698c9bd0394ebbba502e28898bf01f2f3d6e36eb4caad46e884f324e6ee8f13a881ab0a8eeeb505a0fdb96e000601e701cca568e9ed22f8cf22eccb14fbc909c3e7068c9d0396cd17000601e7018b1eb3220bcf06001a01e7019301010000040203180b0309010801850201300c010c1000000002151b0b0d0b0803021818020a070402102b000a07a9010bd12aa70986208bd790a9eb13a0cdf0998d08e0a3b2ffe306b5c4d088af02f5b6bbd5a101e0878a99c775aeb0819935acad8c97208181bac10ad5d5e8eb09c093bdb108a7cfb8a30395b194bb02e2c592e101f39dbfbd6ec7cbb346f49dad24ed999113abaaf50a90cdab05a1f1a76f000501bb0186e3bb68fbf322fed122eccb14ff9709c5b9068c9d03979318000601bb01951eb3220bd106001a01bb018f010100001089070005068401ab09862096dbc9b9d713a79dac898108e3a4ce9baf06b7df8ed8ab02f6b6efb3e501e0d48fd2a375d6ddc3bd35bed987b3208c829e850ad9abb4d709c3b5d4b540000606840196bcc6e7040006068401f3f190f16eedcdbf478ccea124f9ef95100009068401a3d98303000601b80191e7020007068401eccb0200180684011901b80110880200070684010604cc01a29f91b913b194c5f0ef08e7e6b784e106bb86ecd0a502f7f7bd81cb01e1c7d7e7ad7693a1e6f335da9b809d209cc3b3ab0adeebe6b909c8a8f6fb3b0006068401988dd2a9040006068401f4eecaff6fa6d0d10800050684018cf09b030009068401a6b4cd03000501b80187d7a9030007068401eccb0200180684011a01b801fd01010000000be72abd098620c8afcac0fd13c582f9c0cb08f0ea88d7c506c1d6a8c09902faf8d89d9701e3aee891c1778caaaddf36919ef1f120bdc5ddf70ae9ecc9fd09d28fbc874900060687019bafe9ad040006068701f6e9bf9b7098d6f5080005068701b2f2a7030009068701abebe103000501bf0188e2ad030007068701eccb0200180687011a01bf01e701000807bf010fd302000bf32ac9098620e9bcf5f0c113d8f1ad90a708f9eddaaaa906c8a5e4b08d02fdf9f3b8e301e595f8bbd57885b2f4cb36c8a2e3c520dec888c30af4edadc109dbf681934700060680019ed280b1040006068001f8e4b3b7718add99080005068001d8f4b3030009068001b1a2f502e098f10189edb10b0007068001eccb020019068001cb01001801d501d201001e08f3010ffd02000bd52ab1098620a7b0c3e5b513b19d8f89d308e7eaa9e1bd06bb89daadf102f7f8e3a0bf01e1c8bbc6d97693d686c735dab2e089209cd1d39f0adef0c6b509c8ad94af08aabd95ef03988f86e502e3bf87a501f4efb7a36fa781ed478ccea1258d80cf13b1fe890a948b9705a6b6f973000501b80187d7e5699fff238ad522fed11586b309c8dd068c9d03989f18000601b801a91eb3220bd506001a01b801fc01000602f301db2ab7098620b7ffe2d5fb13bb99bb99fd08ecaebde8f306beb393ddff02f9ba94cdd101e2bcbfc89776d0b9d6c935f682f8e720ad9baef10ae4b3e4fb09cda2fbe108aee1e2a10399e0fecb02e4f5f68b01f5edb2ad6fe0a2c347b197cf25a08bc113bbfae70a99a7f905a993f76e000501bb01889dcb69d691239cdb22fed115919d09cdd3068c9d0399f118000501bb013ac71eb3220bdb07001a01bb01f101000504b001dd02000be72ac3098620d99ea0b78713cf9293bad108f5b6e5f7df06c58686be9b02fcbcf7a7f501e4a4c7cb9377ca80f6cd36ada3aaa320ceaee6950aefbaa28709d78ecac508b7aafb85039d84ee9702e7e3d3d701f7e9a8c170d2e3ef47faaaab25c6a1a513cff4a30aa3e1bd05aecdf372000501b80189a9976ac2b523c0e722fed115a6f109d7bf068c9d039d9518000601b801831eb3220be706001a01b801dc01000504ab010bf32acf098620fabcde989313e38aebdba508febf8e86cb06cbd8f99eb702ffbfda829901e68ccfce8f78c3c896d136e4c3dbdf20efc29db90afac0df9309e0fa99a908bff493e903a0a8dde302ead1b1a301f9e59ed571c5a59b48c3bd8725ecb78913e3eddf0aae9b8105b487ef6f000501bd018ab4e36baed923e4f322fed115bcc509e1ab068c9d03a0b918000601bd01bf1eb3220bf306001a01bd01c70101000001070081000bfb2ad709862190d187ae9b13f0b0d19bdd0984c4d3bb9306d0909b899f0381c1c6beb101e7a7aaa5b77994cd81a93789aed2872185cf97d10b81efdd9b09e7c1f8c108c5cfcf8103a2c0d2eb02ecc59aab01fb8d988d61000501b60148f49eef2685f0a113f194870ab596d905b7d99714000501b6018b91eb6bf6f123fcfb22fed115cafd09e7f3068c9d03a2d118000501b6013be71eb3220bfb07001a01b601b9010100000fa702000c872ae309861484a9a9bcb1098dccfbc9ff06d6e38de9bb0384c4a998d501e98fb2a8b37a8e94a1ad37c0cf83c321a6e2cef50b8cf69aa709f1adc7a508ce98e7e503a5e4c2b702efb2f7f701fd898ea10197f9888549bdb1cb26ac868514858dc30abfd09d05bd939302e1cfa3018c9db76ce39524a18722fed115e0d109f1df068c9d03a5f501d4e56fbb3ca31eb3210c870bd10a910983038101e701a5694d372321150f0b07050301130fa6010201b900250101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1471,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2603 0xee302000cc92b93098614d1d7bfc2f109b0e1f9fbbf06f0c7eac0fb0390a0d3a99501f093cbcbf37de5d8aded3996f9cf8322a7afafb50bb7e58fe70a97c3dfe508fdabb08b03b2c19ff702ff8ebad90284daace155000601b601cfd8c527c08ec514f2e9cd0af98cd305d2a6d302fe8f8b0190baf774b9af25e7c922c8bf16d7df27000701b601b7fb02000501b6013eed1eb3210cc907001a01b601e201000508e901dd02000ccd2b97098614d8a08dd29509b3e08699db06f2e084c6870391a08288c901f0e0819edf7e8ddc8a8139a992caaf22b2a4dfe90bbbb6f5a30a9ae2c5d90980998dd703b3cbc1f3038088af9d0285ada7c554000501ba014ce889b927ccd7b914f9bce10afccabf05d48cbf02ff88d70190e8f374b9af25f3cd22c8bf16defb28000701ba01b98702000601ba01811eb3210ccd06001a01ba01dc01020300060399010ed502000cd32b9d098614e28d82e98b09b89d98c78506f684abcdd90392df8897d701f1d2d1db817ec9e1d49f39c4b883b122c2d4e8b70bc0f1cdbd0a9fd0dec70984bdda8903b59af4ed0381bf9e830286a9dfdb55000601df018cd2e727dfc4e71583b9bf0b81e7a105d6e5a10380bf890191aded74b9af2685d322c8bf16e9e527000701df01bad902000601df019f1eb3210cd306001a01df01d4010200001601012408240b0202310d0209010e0000000b0d140412161a0302191c10010101021028000a12c0010cd52b9f098614e5b1a9f0dd09b9dc9ed69306f790b8d09f03939edfc7b101f1f8ecc4b77edde3c2a939cdc4c18722c88fc0d10bc2dac09b0aa1a091c10985f4c8ef03b5e085eb0381fc98a50286d39d8d51000601b70198eba127e5e9a11586e3890b83c69705d7d89713000501b70191c4eb74b9af268bd522c8bf16edb30f000701b701bb9f02000601b701a91eb3210cd506001a01b701d101000808a701000cdb2ba5098614ef9e9f87d309be99b183bd06fab4dfd7f10394dde5d6bf01f2ebbd80d97f99e98cc739e8e9fa8922d8bfc99f0bc89598b50aa68eaaaf098a9995a103b7afb8e50383b3878b0287cfd5a352000601b301bdb4cf27f8d6cf1590dfe70b88e2f905dab0f913000601b30189e574b9af269ddb22c8bf16f89d0e000701b301bcf102000601b301c71eb3210cdb06001a01b301c901000509c5010ce52baf098614ffd3e2aded09c5d4cfcf8306fff1a0e4cf03979c9ac58101f4aac38fe77ffdf2b2f93a96a8aeb722f3e582a10bd1a1d68b0aae9ba9910991abbf9f03ba898ddb0385e3eab502899f889d01968df9cb4dfaaef128988cf115a1afd90b91bdc705deefc76a000501b00192fcdb74b9af26bbe522c8bf178aa30f000701b001bfcf02000501b0013ff91eb3210ce507001a01b001bd010100000ea502000cf92bc3098609d4cb8ce68f078aeaa2fe8b039c9984a28501f7a8cfae830181c684ffdd3af1a5979323aaaff4a50be3bad1b70abeb5a6d5099fd0939b03bfbcb7c7038ac5b189028cbdee917a84ec9f59000501b001adb4a703000901b0018feead03000501b00194e2c774e7eb26f7f922c8bf17aeaf0f000701b001c58b02000601b001dd22bd200cf906001a01b001a401000501b0019d02000cff2bc9098609d9889f93b9078e8eca85dd039dd88ab19301f89b9feaa50182828ac9fb3b8ccad09523badffcf30be8f5a9d10ac3a3bfc309a3f4dfcd03c18beac1038bfc9fef028dbaa6a77abdb4a953000501b001bf97e103000901b001929eab03000601b001a7c1759dfd2789ff22c8bf17b9990e000701b001c6dd02000501b00140fb22bd200cff07001a01b0019c010200000e9902000d832bcd098609dc86abb1d50790a6e48ae9039ed7b990c701f8e7d5bd910182aa8ea68f3b9ee3cbc123c5d5ada70becc78f8d0ac6c2a5b709a6e2bd9903c2968cbd038cf694b3028e8da18b7ae38f8559000501ad01cb84dd03000901ad0193e8ff03000601ad01d5bd75c28927968322c8bf17c0b50e000701ad01c7e902000601ad018f22bd200d8306001a01ad019801000602db01852bcf098609ddc5b1c0e30791b2f18daf039f9790c0a101f98df0a6c70182be9094993ba7f0899723cb9085c10beeb081eb0ac891d8b109a899abff03c2db9dbb038db38ed5028eb6debd7af5fcb34686c1a326d0fb9b57000901ae0194cea903000501ae0195ecbb75d48f279c8522c8bf17c4830f000701ae01c8af02000501ae01419922bd200d8507001901ae010e9501010000010700810dfb02000d9d2be70986079ec48dabf703a593a8fcd901fcd8b297cf0184aea6bd913c9585ed9f248cd0a7f90c849ae2d30adbcabbe909b9abddc703c998e9a303938ec9ed01f1ef92db7cd89cdb58000501a70198898303000901a7019e8ea103000601a70180a377acd727e49d22c8bf17efab0e000701a701cef702000601a7019122bd1f0d9d06001a01a701fa01000606a501a12beb098607a0dca7b18303a692d7dc8d01fda4e7eabb0184d6aa99a53ca79ee8cb2497c5d8ad0c87ecc88f0adee9a1dd09bc99bb9303caa38b9f039488beb101f2b8a5b77cfdf7b749000501a701a3f5ff03000901a7019fd8f503000601a701ae9f77d0e327f0a122c8bf17f6c70e000801a7018301000601a701a522bd1f0da106001a01a701f5010005068a010da32bed098607a1e8b4b3c903a6d2af8be701fdcb82d3f10184eaac87af3cb0aba6a1249d80b0c70c89d5baed0ae0b8d4d709bdd0a9f903cae89c9d0394c5b8d301f2dceee57d90e4e54686c1a327a9ecbd138db4db0a80f78505a0be9f02ddac8d0198c59d77e2e927f6a322c8bf17fa9572000701a101d0c902000601a101af22bd1f0da306001a01a101f3010100000de902000dad2bf7098603a990e3faa901ff8a88e2ff0185ceb5ade13cdde9dacf24b8a5e9c90c92e1f8c30ae8c5d3b9350006019b01cdc1f193040006019b01c5e5b0bf040009019b01969b8f030009019b01cca8b90199b8930187a4fd5bb7b32894ad188c9b140007019b01d3a7020005019b0142e122bd1d0dad07001a019b01e8010005019b01dd02000db92c8309860280efa9dbc30186c6c0c29d3d94b4ccd324d985fae50c9dd7a8f70af2a28595290006019b01d0e0d787040007019b01cfb48d030009019b01aceb93030009019b01cfc695019ac28701889ec95bb7b328b8b918a1ef140007019b01d6cb020006019b019d22bd1c0db906001a019b01dc010200000ddb02000dbb2c850986028195c4c4f90186dac2b0a73d9dc18aa924dec0d2ff0c9fc09bd50af3f1b88f2f0006018c01d1a5e885040006018c01afe9c3f7040009018c01b0cde9030009018c01d08b8f019ad9850188b2eb5bb7b328bebb18a5bd140007018c01d791020006018c01a722bd1c0dbb06001a018c01da01020000000dc52c8f09863dcaffbed724f9e68c810ca8ccd9ab0afbfeb6f1089ae1d38d03d3ffbcfb02dea0c6af01b0ec93895fc387c73284d39919c3bb970dd2dcc106af91c903d2e3f1019bcbfb018998955bb7b328dcc518b7c30d87f506f4f303d9ef01f1ab7eb543d922bd1a0dc50bbf0a910983038101e701a5694d372321150f0b07050301130dcf0101018f003b0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1471,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block84 (.nil))
      23 1842 0xfbd02000c8d2ad70986218ecff3c6e313ef96abddd50983fec2b69b06cfdce3f4c70381aa96928901e799a6f19f798da0c7c137868394ef2183ced9a90b819a9de309e6f5e79908d2bdb49703a2a7a2b302f0e9e6dd01fafdfb855b000601e101e1faf92683c8f9148f8aa10ac4ecff05b7aeff13000601e10189b36d99a724b38d22c8bf15ebbb09f6d5068c9d03a7c717000601e101c11eb3220c8d06001a01e101bc010203000609d501180c0c060601020405010e0000001003041926100c1500050101012d021801011207000b039701912adb098613f5def9ecf90986fcced4b706d1f4fdf9d30382a9c4f1bd01e7e5dcc48b79b5a4a3d537989c909b218ec489dd0b84ec839f09ea94cd8d08d5ab91e303a3b1c4af02f1e3dba101fbd0f5e950000501b60149faabed269091ed1495ddb50ac8aaeb05b994eb14000601b601b7af6dbdb324bf9122c8bf15f2d709f9f9068c9d03a8d317000601b601d51eb3210c9106001a01b601b501000504ca01ad02000c972ae1098613ffcbef83ef098bb9e181e106d599a581a50383e8cb80cb01e8d8ad80ad79f1a9edf337b3c1c99d219ef492ab0b8aa6dbb909ef82e5fb08d9cfde9503a580f7a902f39aca8701fccdadff54000601e1019ef59b26a2ff9b149fda930acdc7cd05bbedcd13000506a6018bfca96df3c524d19722c8bf15fdc109feef068c9d03aaa518000501e1013cf31eb3210c9707001a01e101ac010200002d02100915020112061101030101011818071118000506a6011a05081301311502311004050c0d000b0392019f2ae90986148cdd8ba2b70991b5f9be9906d9c9d98bbd0385e7a8bfb301e9f198a6857ac1b1a69b37d7f3bff521b4def3930b91caa6b109f5c0b1e308dfab99ad03a795bba102f58eb38f01fdf3a3c750000601b301cfd78326bc918314ad80bb0ad4c3a505bfb9a502f492ad018cd8a174b9af24e99f22c8bf168bf90a85b7068c9d03acbd30000601b3019b1eb3210c9f06001a01b3019f010006039201a32aed09861493a5d9b1db0994b485dcb506dbe1f390c90386e6d79ee701eabdcdf8f17ae9b582af37ea8cbba121bfd4a3c70b959c8bed09f8df97d708e298f6f903a89fdd9d02f688a7d301fec69eab50000501df014ae887f726c8d9f714b3d3cf0ad8819105c19f9102f58bf9018d869d74b9af24f5a322c8bf1693950a88db068c9d03adc931000601df01af1eb3210ca306001a01df0199010100000f04030212061821060427090203180110000000050303290d2715031704090403060e28000b039201ab2af5098614a0b6f5d0a3099ab09e98ed06e092a79ae10388e5b4ddcf01ebd6b99ec97bb9bcbad7388ebeb1f921d5bf84af0b9cbfd6e509ff9ce3bf08e7f4b29103aab4a19502f7fc90db01ffec93f350000601b30198e9df26e1ebdf14c0f9f70adefce905c4eae902f6ff91018de29574b9af258dab22c8bf16a1cd0a8fa3068c9d03afe130000601b301d71eb3210cab06001a01b3018d01010000000caf2af9098614a6ffc3dfc7099daeaab78906e2aac19fed0389e4e3bd8301eca2eef1b57be1c096eb38a0d7ada521e0b4b4e30ba091bca10a82bbc9b308eae28fdd03abbec39102f8f6859f0280bf8ed757000501df014bb19ad326eeb4d314c7cd8b0ae2bad505c6d0d502ddac8d018e909174b9af2599af22c8bf16a8e90a92c7068c9d03b0ed01d4e56fbb3deb1eb3210caf3d001901df010f8701010000130504101c180f03010301012e10030201010301140000000f092d030312033003160a29000b01e301bd2b87098614bdfdd5958509a7e7d5a0eb06e9ff9cb1d7038da2c78af901eeaeaad3af7cedcd99b138e0aedcff2286cf9e990bacefdfb30a8de7ae8908f4e297a703afa2ba8302fca0dd8d0282e1bcb550000601e30186c5e9279ab3e914def0910aeed38f05ccf58f02fba2a7018fb18374b9af25c3bd22c8bf16c28b27000701e301b4d702000601e301b11eb3210cbd06001a01e301f30101000003041d18180e01041b0d0a02010903070501120000001f1c3109010c01011818090901030102102c000a02f0010cc12b8b098614c4c6a3a4a909aae5e1bf8706ec97b6b6e3038ea1f5eaad01eefae0a69b7d95d0f5c538f2c7d8ab2291c4cecd0bb0c1c4ef0a918693fd08f7cff4f303b0acdbff02fd9ad1d10283b4b79951000601b6019ef6dd27a6fcdd14e5c3a50af290fb05cedafb02fc9bf3018fdeff74b9af25cfc122c8bf16c9a727000701b601b5e302000601b601c51eb3210cc106001a01b601ed010100000ee502000cc72b91098614ceb398bb9f09afa2f3ecb106efbbddbeb5038fe0fbf9bb01efedb0e2bd7dd1d6bfe3398ded91ad22a1f4d79b0bb5fc9d890a95f4aceb08fbf4c1a503b1fc8ef902fed1c0b70284b0efaf01968df9cb4cc3c08b27b9ea8b14efc0830af7addd05d1b3dd02fdd2a50190a3f974b9af25e1c722c8bf16d4910d87f506f4f303b7b501f1ab7eb53ee31eb3210cc70bbf0a910983038101e701a5694d372321150f0b07050301130ee4010201b900290101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1471,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xeef0213024b0f062b04010201030903020701101400054501e70100050601e30100050601df0100053901d7021209012f01080721300c0a0101010e050ed5020300000ed3021401040208271a11050101181311010a010112050200000ecb3400050601bf0100050601a501000506019f010005060199020100000e970700050601fb0100050601f70100050601f50100050601eb0100050601dd0100050601db020100000dd102010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1471,2,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block86 (.nil))
      36 252 0x10b90200051e01b50276020e151f061106300109040406011100071e01ad0100051e01a902180a0e24040206191809040404010201100502000010a10201000010970204010101182a06541509040101090d022f02120510953600052701ff0100050601eb0100052101dd020b0309170c0e1701170a20071302030110050fdb020300000fc71c00050601bf0100051c01b70212050a18031602300c151a020b0f00073801ad0100051c01a1021b07020e021818110631040909031000061c019b020100000f8f02021f10011363120533031301011500061c010f89020100000ef5020f0101062f16080d0601280818010e05021a00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1471,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xeef02230508041418181503150314040603101300064701e70100050601e50100050601df0100055601d702140104070c1d070b23012f01010f0602010112050ed51800053301d5022a0a1818062a1007030704010502030110050200000ecd0217011816020b09040d0602030f09181910050ecb020300000ebf3400050601a701000506019f01000506019b020100000e970700051d01fd02100e01101f1a0d04470106020c050dfb020300000df71800050601f50100050601eb0100050601dd0100050601db020100000dd102010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block88 (.nil))
      36 300 0x10bb0200051e01b7020b04010101101d1b1503180d02120f0110050200001018000501b40110ab023b08011503480f01060101010c0510a9020901040216011a2d031811100803022300055e0104000010a3020206020809381601012d030d04020115000501bb01140510a1040005190197020d01040729111e081818120301030e0510950203000010811a00050601eb0100052301dd0211040403161a06120a08052b14020601010112050fdb020300000fc91e00050601bf0100051c01b9021104050812184813030b070107011000061c01af0100051c01a1020d051a15032e0207111806030d031000061c019b020100000f8f0207100107270a22050116210208081600051c010f89020100000ef50220082818070a3c010e01010101010e05021a00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block89 (.cons rankEight1155Head1297component_01Block87 (.cons rankEight1155Head1297component_01Block85 (.nil))))
      22 1830 0xbc92a9309861fd4c6ce95e712ffc3fbd9f108d19ef2b4bf06aac1a99dfb02f0b4fbbc9501dd8696f0f373e4e1a8ed34d0dae4831fca83a2b50ac3abe0e709afeaa2e508a1f3fd8b038ff8e0f702e0d1a9d901effbd3e16d89d4cf46c3bbc524adf1c5139e84cd0a89d1d30598ebd370000501e80184fbf768b3db22e6c922c8bf14f0df09bef1068c9d0394fb18000601e801ed1eb3220bc906001a01e801b70101000006040101130546025b0103180144040804010802010116000000041519010b1f03032f06090d0c2c000a0def010bcb2a9509861fda838fa2c51382e8a2e1c308d2ddf8c3cd06abcdb6a0c102f0f4d2ebef01ddacb1daa973f8e396f734d9e7a1d91fcfbdfacf0ac594d3c509b1b9d5df08a3aaebf10390bdf1f502e18ea3fb01f0a591936d9cc1fd46cfd3ff24b495ff13a1ae970a8bb0c90599dec96f000601b80192f568c5e122eccb22c8bf14f4ad09c0c3068c9d0395c117000501b80139f71eb3220bcb07001a01b801b301010000000bcf2a9909861fe4fc91bc811389b0f0f0e708d5dc84e1e906ade5d0a5cd02f1f481cba301ddf8e7ad9574a0e6f38b34ec809d851fdab3ab830ac8e6b98109b4d8bbd308a698c9bd0391c893f102e28898bf01f0f88bf76dc29cd946e884f324c0def313a881ab0a8eeeb5059bc4b575000601ea01c0f168e9ed22f8cf22c8bf14fbc909c3e7068c9d0396cd17000601ea018b1eb3220bcf06001a01ea01ab010100000504020d2427041a180f010603010101100000000b010a050e2119181814010303090706102a000501010701be0100000bd12a9b09861feab8d2c8df138cd597f8b908d79b8af0f706aef1dda89302f2b3d8fafd01de9f8296cb74b4e8e19534f58cdadb1fdfee839d0acacfabdf09b6a7eecd08a7cfb8a303928da4ef02e2c592e101f1a1c9a96dd58a8746f49dad24c783ad13abaaf50a90cdab059cb7ab71000501bc0185d7ef68fbf322fed122c8bf14ff9709c5b9068c9d03979318000601bc01951eb3220bd106001a01bc01a70101000001070081000bd52a9f09861ff5b1d4e29b13939de687dd08da99978f9306b189f7ad9f02f3b387dab101deebb7e9b774dcecbda93587a5d6871feae3b3d10acea1919b09b9c6d4c108aabd95ef039397c6eb02e3bf87a501f1f4c48d6dfae4e3478ccea124d3cca113b1fe890a948b97059e9d9779000601d10185eb699fff238ad522c8bf1586b309c8dd068c9d03989f17000601d101a91eb3220bd506001a01d1019f01010000580303041d090f0a0701010202020e14000704c401109502000bdb2aa509862085e79888b5139d8adb9ed308ded6a9bcbd06b4ae9eb4f102f4f28de9bf01dfde88a5d97598f287c735a2cb8f891ffb93bc9f0ad3dbe9b509beb4edaf08aee1e2a10394e6f9e502e4f5f68b01f2f0fca36eb3aced47b197cf24e6b9cf13bbfae70a99a7f905a0f5f973000501b80186cae569d691239cdb22c8bf15919d09cdd3068c9d0399f118000501b8013ac71eb3220bdb07001901b80110940200050681010be72ab1098620a6d29ed4e913b0e4c5ccbf08e7d0ce979106baf6ecc49502f7f09a87db01e1c3a99e9d7690fd9c8335d996818d209bf3cdbb0aded199e909c8919f8b08b7aafb85039885dfd902e7e3d3d701f4e9eccf6fa4bd8147faaaab258c94ab13cff4a30aa3e1bd05a6a7bd6f000501bc0187d4d96ac2b523c0e722c8bf15a6f109d7bf068c9d039d9518000601bc01831eb3220be706001a01bc01fd010100000fe902000bf32abd098620c7bda5a19d13c4beaffaab08f0caf2f1e506c1bfbad3b902faeea6a5f701e3a8ca96e1778988b0bf368fe0f39120bcd3ded70ae9c6ca9d09d1edd0e708bff493e9039ba4c5cd02ead1b1a301f6e2dcfb60000601d101c3bd8725b1ef8713e3eddf0aae9b8105abd98113000501d10188decd6baed923e4f322c8bf15bcc509e1ab068c9d03a0b918000601d101bf1eb3220bf306001a01d101e8010200000604022e0301810a0301230d1a0c13000702fd010fdb02000bfb2ac5098620ddafa9d49513d1cfcc98f308f6c78bae9d06c5efeeddd102fced83e4df01e4c1b5bcb977d98fe8e736b492e9e920d2bebfbf0af0ea959509d8ab9ccf08c5cfcf81039db989c502ecc59aab01f888d2c35b000501bc0148f49eef25cb80ef13f194870ab596d905afa4d914000501bc0189bac56bf6f123fcfb22c8bf15cafd09e7f3068c9d03a2d118000501bc013be71eb3220bfb07001a01bc01da010200000fc702000c872ad1098620fe9ab0a0c913e5a9b6c6df08ffc1b088f106ccb8bcecf502ffeb9082fb01e6a6d6b4fd78d19afda336eadddbed20f39ed0db0afbdfc5c909e287ceab08ce98e7e503a0d7efb902efb2f7f701fa81c2ef01968df9cb49bdb1cb25f0dbcb14858dc30abfd09d05b4d69d02ddac8d018ac4b96ce39524a18722c8bf15e0d109f1df068c9d03a5f501d4e56fbb3ca31eb3220c870bbf0a910983038101e701a5694d372321150f0b07050301130fc6010201bf00290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1459,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2741 0xef702000cc92b87098614bc918acfbd09a6fc90bbb306e9b0ae9abf038cfedae99101ee98e9d8d77ce2ab968938db9fa1a72283c5fab10babecd3bb0a8cf2cfa108fdabb08b03aefbc58b02ff8ebad90282ca8fed55000601b601cfd8c52796ef8114f2e9cd0af98cd305ccb4b713000601b601a48b73bfe325e7c922a4b316d7df0e000701b601b7fb02000501b6013eed1eb3210cc907001a01b601f601000501b601f102000ccd2b8b098614c2d2eafe9109a9f78ddc9f06ebc6a3d4db038dfd84c9b501eee4cfc5d37d8a858c8d38eda59ce3228eaff7d50bafbad2c70a908e84850980998dd703b084d6d7038088af9d02839cb48154000501b6014ce889b927a3aae514f9bce10afccabf05ce98b314000501b6018fd1d773bfe325f3cd22a4b316de0e000815be01b98702000601b601811eb3210ccd06001a01b601f001000509fb01e902000cd32b91098614ccb5bbc48f09aeafc9cdc106eee793ec85038fbac399eb01efd6a8a98d7dc5cbfd933988ae95fd229ecef3cb0bb4efd1990a94f7939b0984bdda8903b1d2b1890381bf9e83028497ea9f54000601b3018cd2e727b684bb1583b9bf0b81e7a105d0eead13000601b301968973bfe32685d322a4b316e9e50e000701b301bad902000601b3019f1eb3210cd306001a01b301e801000605e801d52b93098614cfd6abdbb909afed889df706eff28ec993038ff9d889fd01effc9b9fcb7dd9b8f8953991b193db22a483f29d0bb6d6d0df0a96c4edcd0985f4c8ef03b296f9ef0381fc98a50284c0fca950000601b30198eba127bca2ad1586e3890b83c69705d1e0ab13000601b301acef73bfe3268bd522a4b316edb30e000701b301bb9f02000601b301a91eb3210cd506001a01b301e50100050b93010cdb2b99098614d9b8fca1b709b4a5c48f9906f392fee0bd0391b796dab301f0edf483857e94ffe99b39acba8cf522b4a2ee930bbc8bcfb10a9badfce3098a9995a103b3e4d4a10383b3878b0285bcb2c751000601ba01bdb4cf27cefc831590dfe70b88e2f905d4b6a513000501ba0190f1a173bfe3269ddb22a4b316f89d0f000701ba01bcf102000601ba01c71eb3210cdb06001a01ba01dd0100080b87010ed102000ce52ba3098614e9ddad968909bbd8fda1a706f8c9e4b2830393f2ff8b8d01f2abb2d3bb7ef8a0d0a539d9c981cb22cfabe7ad0bc58ecd8f0aa3b2c0dd0991abbf9f03b6bbc09f0385e3eab502878a8cf90194f19acf4dfaaef127ee91bd15a1afd90b91bdc705d8f09b6e000501c80191e39f73bfe326bbe522a4b3178aa30f000701c801bfcf02000501c8013ff92299210ce507001a01c801d00102000018220c1a0e010405260509020f020101101600070fd5010eb702000cf92bb7098609cabfefc5c30783b7afd58f0398eacfecc101f5a6aff4a70180bee29eb93ab3e6eaf72385bdd9e10bd794c8cb0ab3bbc8d1099fd0939b03bbe9989b038ac5b189028aa5c1dd7985b59354000501ad0185adfb03000901ad018feead03000501ad0193c79b74e7eb26f7f922a4b317aeaf0f000701ad01c58b02000601ad01dd2299200cf906001a01ad01b601000505b7010cff2bbd098609cef8abb6e50786d89fecb9039aa88ebcf701f69888d7e10180faa98fbf3aceefe4912395dcd5d70bdcc9c79d0ab8a4d7e709a3f4dfcd03bdb6f2cd038bfc9fef028ba0f7fb79bdc29550000501b00196feed03000901b001929eab03000601b0018bcd759dfd2789ff22a4b317b9990e000701b001c6dd02000501b00140fb2299200cff07001a01b001af010100000eab02000d832bc1098609d1f3a8d7d10788ee95a6d5039ba6b89d9b01f6e3eec4dd0181a28385c33ae0f5dfcd23a0c6d2fb0be097c6a90abbc08ccb09a6e2bd9903bec08499038cf694b3028bf39c8f79e2f5c159000501b001a2dfb903000901b00193e8ff03000601b001b99975c28927968322a4b317c0b50e000701b001c7e902000601b0018f2299200d8306001a01b001aa01000501b001a902000d852bc3098609d3b0e7a8870789f99083e3039be5cd8dad01f789e1bb9b0181b5f080c53ae9f8ddab23a5fbd1cd0be1fec5ef0abd8de6fd09a899abff03bf84ccff038db38ed5028c9cae9979f5cf9753000501aa01a8cfdf03000901aa0194cea903000501aa0194cfff75d48f279c8522a4b317c4830f000701aa01c8af02000501aa0141992299200d8507001a01aa01a8010200000e8d02000d9d2bdb09860796fcd0e18b03a1dbc7cf8501fad0c4c9830183a48bc4dd3bd69cc29323e6f7c1a50bf7d2c0b70ad0b2a3d509b9abddc703c5bbb6c703938ec9ed01f1ef92db7bd6839f53000501a701ef93a703000901a7019e8ea103000501a70196e1c777acd727e49d22a4b317efab0f000701a701cef702000601a7019122991f0d9d06001a01a7018c01000603f901a12bdf0986079992c69ba703a2d9f1afa901fb9caab5ff0183cbe5bae13be8a2bdcf23f1e1bec90bfba0bfc30ad3cdd8b909bc99bb9303c6c4c893039488beb101f2b8a5b77bfbb6cb45bdaec726faf3f351000901a7019fd8f503000601a7018f9377d0e327f0a122a4b317f6c70e000801a7018301000601a701a522991f0da106001a01a7018701000603f001a32be10986079a9dc0f8b503a399869fbb01fbc29dacbd0183dfd2b5e33bf1a5bbad23f796bd9b0bfd87bf890ad59bb2eb09bdd0a9f903c78990f90394c5b8d301f2dceee57c8e90a145bdaec72780e49912f9bb9f09f6bdc105a0be9f02dabfa90197a5f977e2e927f6a322a4b317fa9571000701ab01d0c902000601ab01af22991f0da306001901ab010e850101040007058201fb02000dad2beb0986079fd4a6c9fb03a5d4eed09501fcffdbfcf30184c2f39ced3c9eb4b08324929fb6b50c868abce70add9ff6e5350006019e01c9dffcf7040006019e01c496ecb3040008019e0118fbf6c3040009019e01c8c7e5019897f70187a4fd5bb7b32894ad188c9b140007019e01d3a7020005019e0142e122991e0dad07001a019e01fa01000504f0010db92bf7098603a8cfebf18101fee38dc3e70185ba80fef93cd4c6a2b724b2ddaea10c90f4ba8b0ae6f295912c0006019e01ccfbb1db040007019e01cfb48d030009019e0192aef7030009019e01cbe2910199a0db01889ec95bb7b328b8b918a1ef140007019e01d6cb020006019e019d22991d0db906001a019e01ed01010000000dbb2bf9098603a98f80e19301ff8980baa50185cdedf9fb3cddc9a09524b892acf30c92dbb9d10ae8bfefc3320006019b01cdbffac1040006019b01afe9c3f7040009019b01968dd5030009019b01cca6c30199b7c10188b2eb5bb7b328bebb18a5bd140007019b01d791020006019b01a722991d0dbb06001a019b01eb010100000de102000dc52c8309860280c6bf8adb0186b18ee1853d8ad894eb24d39ba68d0c9bdeb7af0af0c4b3bd2f0006019901d096e6bf040006019901b0ec9389040009019901a8e7ab030009019901cefcbd019aa9bf018998955bb7b328dcc518b7c3140007019901d9ef02000501990143d922991c0dc507001a019901e001020000010700810dd902000dcd2c8b0986018780c2cd8d3daee48be324e8efa0d50ca2fab5c70af6fb9d85089298baa903d2a989d702dbb2e8e301b1d4d2b15edfa89b31d0b3c519b7e2a30dc4bccd06a8beb503d18e85019b84d70189e99d5bb7b328f4cd18c5fb0d87f506edd703dc8701efaf7db1448122991b0dcd0bb30a910983038101e701a5694d372321150f0b07050301130dd80102019c003f0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block91 (.nil))
      31 2267 0xbf32ab1098620a5bdd4d1f913b08bb2e4af08e7a88bb9a106bad990f6e502f7e2d9938b01e1bb9bf1ed768cddecb335d79f82dd209adfb4eb0ade9fe6f909c7e5a0bb08bff493e90397f78ae902ead1b1a301f4e186bf58000601b901c3bd87258ae9db13e3eddf0aae9b8105a68f8d13000501b90187cfe96baed923e4f322a4b315bcc509e1ab068c9d03a0b918000601b901bf1eb3220bf306001a01b901ff0100050efb010bfb2ab9098620bb98eb989113bd8ef3c1d708ed9e85faf906bf84fbeb9d02f9dfacd3d301e2d2e7cbe576dc91d8bb35fbaaf9d520b0b3afb30ae5bbe59109ce9c8a8308c5cfcf81039a89ae8102ecc59aab01f685cee757000501bc0148f49eef25a3e1a313f194870ab596d905a9d78514000501bc0188ab816bf6f123fcfb22a4b315cafd09e7f3068c9d03a2d118000501bc013be71eb3220bfb07001a01bc01f101000507e901dd02000c872ac5098620dbe1cd81b513d0d494cdd308f68efdddbd06c5c6dc99f102fcdaa9f4bf01e4b69992d977d39fbac736b1bcec8920d0f1a79f0af0a5e2b509d7eea8af08ce98e7e5039da4e2e502efb2f7f701f7fcbba35a000601d001bdb1cb25c994cf14858dc30abfd09d05af82f913000601d001b3e56ce39524a18722a4b315e0d109f1df068c9d03a5f517000601d001a31eb3220c8706001a01d001dc01020000220942013b010603010101010c12000704e4010fd302000c8d2acb098620ec85fdf68713dab6e593d108fac7b9cedf06c8e7ccb19b02fe97e8c4f501e5a7f1f693788ee6abcd36ccc5e5a320e190a3950af5dae18709dcd7b7c508d2bdb497039ef2bd9702f0e9e6dd01f8f7f1c15b000601bd01e1faf925dbeea5148f8aa10ac4ecff05b1d8f313000502fa0189f8976d99a724b38d22a4b315ebbb09f6d5068c9d03a7c718000601bd01c11eb3220c8d06001a01bd01d2010203000801bd01912acf098620f6f3c9999313e0f8c5c2a508fdc2b6efcb06cafdc1ebb702ff9692a59901e5f3d7e38f78b6c0a1d136decbe0df20ebfaa0b90af9a8e09309dff2eca908d5ab91e3039ffbcee302f1e3dba101f9ca95d556000501bd0149faabed25e8aa891495ddb50ac8aaeb05b3bcef02f0e8e3018aa5e373bfe324bf9122a4b315f2d709f9f9068c9d03a8d331000601bd01d51eb3220c9106001a01bd01cb0101030006068c01000c972ad50986218797fa8de513eadb9688a30981faf2e0ed06ce9eb282e10380d3d0f5cf01e6e5b0c6c978f28792d736f9d4d9f920fc999caf0afedddee509e4dbfbbf08d9cfde9503a1c9a99502f39aca8701fac5cbf358000601e3019ef59b25fb83df149fda930acdc7cd05b692e913000507bc018aea9573bfe324d19722a4b315fdc109feef068c9d03aaa518000501e3013cf31eb3220c9707001a01e301c101010000060404011602180e090130360805054501031200000006014a0310020e0d1501020c04030501102c000b08eb019f2add098613f7ded6e5cb0987f0eda2c506d2ca9cf7990382d0a4b69701e7fcfca0c179c1bafedf379de0d0f12191ed96f70b85f9dcfd09eb92e58708dfab99ad03a3dbccad02f58eb38f01fbea949b50000601b601cfd7832693fba714ad80bb0ad4c3a505b9dae102f492ad018bc5ad73bfe324e99f22a4b3168bf927000701b601acbd01d4e56fbb3d9b1eb3210c9f0e001a01b601b5010100000faf02000ca32ae1098613fea0b7949f098aebeac3b106d4e092b1b50383cece96bb01e8c8e28dbd79e994f4e337afe6ccad219cd7949b0b89c7dc8909eeae99eb08e298f6f903a4e4ddf902f688a7d301fcbcb8af5a000501b6014ae887f726a0b78b14b3d3cf0ad8819105bbbedd02f58bf9018bf2f973bfe324f5a322a4b316939528000701b601adc902000601b601af1eb3210ca306001a01b601ae010200000fa302000cab2ae90986148ba3f7f1c70990e1e5858906d98bfda5ed0385cba1d78301e9e0ade7b57ab8c8e0eb37d3f2c3a521b2ab8ee30b90e3daa109f4e583b308e7f4b29103a6f7819102f7fc90db01fde180d75a000601ba0198e9df26b9aed314c0f9f70adefce905bf86d502f6ff91018cce9173bfe3258dab22a4b316a1cd27000701ba01afe102000601ba01d71eb3210cab06001a01ba01a201020000010700810f9d02000caf2aed09861491e5d8a09b0993dce2a5f506dba1f2e0890386c9cbb7a701eaac93d4b17ae0a2d6ef37e5f8bee121bd958c870b94b1d9ad09f880b89708eae28fdd03a88092dd02f8f6859f01feb3a4eb5e000501b3014bb19ad326c5eab714c7cd8b0ae2bad505c0ead102f7f8dd018cfbdd73bfe32599af22a4b316a8e928000701b301b0ed02000501b3013deb1eb3210caf07001a01b3019c01020000000cbd2afb098614a8cbe9c3c1099e8b98d8ef06e2eecdebeb038a83ddc8a501ecb5b891e37beb9db3fd38a58daef321e38882c50ba182d6970a83a0b0f508f4e297a703abe090a702fca0dd8d0280d3a3b157000601b30186c5e926f1bbd514def0910aeed38f05c788c313000601b3019ba773bfe325c3bd22a4b316c28b0e000701b301b4d702000601b301b11eb3210cbd06001a01b301870100050392010cc12aff098614af8dc9f29509a18695f9db06e584c3a687038b8287a8c901ed819dfedf7c92f7aa8138b793aaaf21edf1ffe90ba4d0d5a30a86bbe5d908f7cff4f303ace9a1f302fd9ad1d10281a5c7c551000601df019ef6dd26fdf7b914e5c3a50af290fb05c8ecbf13000501df018ec8f373bfe325cfc122a4b316c9a70f000701df01b5e302000601df01c51eb3210cc106001901df010f8101010000110405300c0c1101030219130e0a0501100000000102020a1218692004180c0c12070e29000a01ba010cc72b85098614b8f09ab89309a5bed1eafd06e8a5b3bdb1038cbfc5f8ff01edf2f6e2997ccebe9b8738d29ca3c921fe90fbdf0baa85d3f50a8ba4f4ef08fbf4c1a503aeb6fca502fed1c0b70282a0fde30194f19acf4cc3c08b2790d18f14efc0830af7addd05cbc2b902dabfa9018f8da573bfe325e1c722a4b316d4910d87f506edd703b7b501efaf7db13ee31eb3210cc70bb30a910983038101e701a5694d372321150f0b07050301130ef9010101b000350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1459,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 205 0xefb02170101180602040c290202010105141a160112050200000ef91c00050601f30100050601eb0100050601e70100050601df0100053c01d3020d09170437010b020318290303020e050ed11400051d01b9020303020402010414111e015421162905070112050eb7020300000eb11e00050601ad0100050601a901000506018d010005060189020100000e870700050601fb0100050601ef0100050601ed0100050601e3020100000ddb020720091818080f0114041808010a0202010112050dd902032000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1459,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block93 (.nil))
      36 203 0x10cf0200050601c70100051d01c3020e01121d0b0508162c130c010c0510c10203000010bb1800050601af02010000109702101c1c180f02102110030b010c0502000010811b00050601f30100050601df0100052101d50266051b0a1818160101151a010c0b1000054901d30100054901cd0100050601c30100051c01b70224302306020202190f0304040a0d0e050200000fb11700050601a501000521019f023c3b0303030301151b0e01020501010110050f9d020300000f89020100000f8302012400450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1459,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 227 0xefb0214050201070f320d02020718180908041300063a010200000ef90500050601f30100050601eb0100050601e70100050601df0100054001d3021904030e081a180d040601180b1508050101010114050ed11a00051b01b90213020318182902030101330a0406010110050eb7020300000eb11c00050601ad0100050601ab01000506018f010005060189020100000e870700052101fd021122010a0e18080b020101191810080110050dfb020300000def1c00050601ed0100050601e3020100000ddb020404223f012e030d0301030201020e050dd902031c00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1459,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block95 (.nil))
      36 251 0x10cf0200050601c70100052101c302040201190f207601020d0b1a13020101100510c10203000010bb1c00050601af020100001099020b050c2a041e0220210b03020c0502000010811b00050601f30100050601df0100057101d502020402020101090e0c26710611390e050fd31400051b01cf0201011806240668090401022e1305010210050fcd1600051b01c5020e0b032612101502012509010110080110050fc31600054101b7021c220e180809060106121701090502030201010214050200000fb11d00050601a50100051f019f020808050619141c30111a010103010e050f9d020300000f89020100000f8302012200450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block92 (.cons rankEight1155Head1297component_01Block94 (.cons rankEight1155Head1297component_01Block96 (.nil))))
      21 1530 0x10e902000729010508260901110817101e03020b040701101100082d0108028101e70201000010d3020307120617121a021b1105010d02040301010101140510d102030023000b0afc01bf29fd09861f98ad8289dd12dbb4ce85eb08c0e9af8ea5069ebc9a81f902eaf8baafb701d9e1efe9a17288ccedff33ecd1bdd11f8dfdd8970aafa9f2dd099e80f2a7089ae1d38d038a80a68d02dea0c6af01ecb3b0bb01968df9cb4ee6bae923e8e0c715beed910ba0f68f06af91c90388fda70182ff8d74b9af67d9bd22c8bf22a4b314ded909b6d7068c9d03929d018f000601d301bb1eb3230bbf06001a01d301e5010100001903010118160214090a04050c2913011016000804cd01d102000bc92a8709861fb3befea1bb12ebd8fefabd08c89ce8a0b306a3f2ffd3bf02edb4a2e09101db9faeb9d772ebedd5893499e0b2a71fa986d1b10ab8acf0bb09a685b6a108a1f3fd8b038cd7928b02e0d1a9d901ee818aed6c97e28346c3bbc52487f681139e84cd0a89d1d30593b5b772000501bb0183f18b68b3db22e6c922a4b314f0df09bef1068c9d0394fb18000601bb01ed1eb3220bc906001a01bb01d001000501bb01cd02000bcb2a8909861fb8f5e3f38112eef9ef91e708c9daa6f0e906a4fdfab0cd02edf3b7d0a301dbc5a1b09572ffdad08b34a2e3b0851faebbd0830aba93f08109a7d390d308a3aaebf1038d9bdaf102e18ea3fb01eeaa9cf76caabbd946cfd3ff248e93f313a1ae970a8bb0c90594a7b572000601bb0187f168c5e122eccb22a4b314f4ad09c0c3068c9d0395c117000501bb0139f71eb3220bcb07001a01bb01cc010005039201c502000bcf2a8d09861fc3e3af968d12f5bbcfc0bb08ccd5a491d506a793efeae902eef1e1b0c701dc91879d9173a7b4c68f34b4e9abc11fb9a5cda70abde1ef8d09aaeec5b708a698c9bd038ea4ecbd02e28898bf01eefcc18b6ccfef8546e884f3249acfd713a881ab0a8eeeb505968bb172000601d701b5bd68e9ed22f8cf22a4b314fbc909c3e7068c9d0396cd17000601d7018b1eb3220bcf06001a01d701c4010200006e080119160101180b0a010101150309180e0101141a000704d90110c102000bd12a8f09861fc99a94e7d312f8dcbfd7e508ce92e2e28b06a89eeac7f702efb0f6a0d901dcb6fa93cf73bba1c19134bdeca99f1fbedacbf90abfc8eed309acbc9fe908a7cfb8a3038ee9b5a302e2c592e101efa5d3956ce2c8db46f49dad24a0edc913abaaf50a90cdab0596fdaf73000601bb01cca368fbf322fed122a4b314ff9709c5b9068c9d03979317000601bb01951eb3220bd106001a01bb01c001000501bb01b902000bd52a9309861fd487e08adf12ff9ea086b908d18de082f706aab4e0829302f0afa080fd01dd82e080cb73e2fbb79534cff2a4db1fc9c4c99d0ac396eddf09afd7d4cd08aabd95ef038ff2c6ef02e3bf87a501eff7f7a96d87fc87478ccea124ada9ad13b1fe890a948b970598e1ab72000501bb0184f9ef699fff238ad522a4b31586b309c8dd068c9d03989f18000601bb01a91eb3220bd506001a01bb01b80102000010ad02000bdb2a9909861fe4ac90ffb1138980f0ccb708d5c69bf49906add5d099bd02f1ecded1b301ddf4b8e485749ec2a89b34eafb9df51fd9e3c5930ac8cbecb109b4c0e3e308aee1e2a10391c0a1a102e4f5f68b01f0f3adc76dc0898947b197cf24c0838313bbfae70a99a7f9059bb7a578000501e30185bea169d691239cdb22a4b315919d09cdd3068c9d0399f118000501e3013ac71eb3220bdb07001a01e301ac010200000b0b010b0c1a2f01161005050d0c0e00000003100f0e0f120f1501022d0219010e26000a01c0010be72aa509862084f4f2e8d5139cc691d8b308deb793d6dd06b497b0c89102f4e7dbf29f01dfd7eaaaf97595d08aa735a18d90a91ffaa1bcff0ad3b5e9d509be93828f08b7aafb850394dbd68502e7e3d3d701f2ea9a830194f19acf47faaaab24e5b6af13cff4a30aa3e1bd05a0e39902dabfa90186c7856ac2b523c0e722a4b315a6f109d7bf068c9d039d9501d4e56fbb3b831eb3220be70bb30a910983038101e701a5694d372321150f0b07050301131095010101b600210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1453,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2602 0xccd2b85098614b7ec99d48f09a582d1bdc106e7f9b39c85038cabc5e9eb01ede6f6d98d7cc899cd9338cfaec5fd21fcb5c3cb0ba9bcc1990a8ae3e39b0980998dd703aea1a189038088af9d028293fa9f52000501cc014ce889b9278ed4bb14f9bce10afccabf05cb9ead14000601cc0186897382fd25f3cd2292ad16de0d000815bc01b98702000601cc01811eb3210ccd06001a01cc01fb010100002b0517492b040114041304010f0a0e14000715c6010ef302000cd32b8b098614c1c9d7f1d109a9b8e290df06eb98c7fb9b038de8a0daf501eed893d0937d83c191cd38eaa99fa3228ccbf9950baeeed3870a8fcaadc50984bdda8903afee8f970381bf9e8302838eefc155000601b3018cd2e727a1a4a51583b9bf0b81e7a105cdf2f313000601b301ca977382fd2685d32292ad16e9e50e000701b301bad902000601b3019f1eb3210cd306001a01b301f201000605cb01d52b8d098614c4e8ecd0e709aaf5bd81e906eca2f9c5cd038ea794aba301eefdf2cd957d97a3d38b38f3a7bd852291fe8b830bb0d4d9810a91979bd30985f4c8ef03b0b2b3f10381fc98a50283b7ebf750000601b30198eba127a7bef31586e3890b83c69705cee4b513000501b3018fe0f17382fd268bd52292ad16edb30f000701b301bb9f02000601b301a92287210cd506001a01b301ef01000508a2010cdb2b93098614cec6aaeea909afabcdd58706efc28ea4e3038fe3ef9cad01efef8fc49b7dd2cb97c5398ea296ab22a294c0cd0bb686eaef0a95fde5fd098a9995a103b1ffa1ff0383b3878b0284b2e19951000601b601bdb4cf27ba8edd1590dfe70b88e2f905d1b8fb13000501b60190a4ff7382fd269ddb2292ad16f89d0f000701b601bcf102000601b601c72287210cdb06001a01b601e7010005049201db02000ce52b9d098614dee292ca9709b6db948ab906f4f68698dd03929eb1ae9301f1abeab5a57eb5b7defb39bb99ab9522bd8f99f30bbf8588d10a9dfe8cc30991abbf9f03b4d4d9c10385e3eab50285ffcfa70194a2eb914dfaaef127d993e315a1afd90b91bdc705d5f0c56d000501af019196c173b3af26bbe52292ad178aa30f000701af01bfcf02000501af013ff92287210ce507001a01af01da010005088a01c102000cf92bb1098609c5baa0f59d06ffddf680d1039793b5d1df01f4a5a097b97ffb90ede73a9587d4e922f384ccbf0bd181c4950aadfed9cf099fd0939b03b9ffc8c5038ac5b189028999abc378c5d9cd4598e59925f1aae55a000901ad018feead03000501ad0192f9c574e7eb26f7f92292ad17aeaf0f000701ad01c58b02000601ad01dd2287200cf906001a01ad01c001000502dd010cff2bb7098609c9f0b1c8bb0782fd8adfe70398d090c2e901f596bd8ebf0180b6b8b2a13ab082ae8f23839b82890bd6b3d6830ab2e5a3f909a3f4dfcd03bbccb6d3038bfc9fef028a94a0e578fdc98b50000501b00182f2b303000901b001929eab03000601b001bdd3759dfd2789ff2292ad17b9990e000701b001c6dd02000501b00140fb2287200cff07001a01b001b9010005048401b502000d832bbb098609cce9e7aacf078591edf4cb0399cdf7e3c501f5e1fb88c30180ddfdb59d3ac1fee9d3238dffa5e50bd9ffe1f70ab5ff809509a6e2bd9903bcd58087038cf694b3028ae699d179a2e8df53000501ad018ecce703000901ad0193e8ff03000501ad0193eb8775c2892796832292ad17c0b50f000701ad01c7e902000601ad018f2287200d8306001a01ad01b401000605a801852bbd098609cea6c29bd907869c9fbefd039a8cebb3f301f687da85c50180f1dff6db3acafd87b52393b1b7d30bdbe5e7f10ab7cbeea309a899abff03bd99a4e1038db38ed5028b8f968779b5b8c94f000501a70194ba8103000901a70194cea903000501a7019481e175d48f279c852292ad17c4830f000701a701c8af02000501a70141992287200d8507001a01a701b10100060983019d2bd50986079398f2bbd5039fffd6f89b01f9cccde1dd0182defe88c33bb6e7eccd23d48b8dfb0bf1aeafa90acae697cb09b9abddc703c3ccdd9903938ec9ed01f1ef92db7b94f6c149000501aa01dad8b903000901aa019e8ea103000601aa01929977acd727e49d2292ad17efab0e000701aa01cef702000601aa019122871f0d9d06001a01aa0195010100000e9102000da12bd909860795add5d0b903a0fdbe98f701fa988bdbe1018386c38bbf3bc8e4a89123deefb1d70bf4fabb9d0acdfff3e709bc99bb9303c4d5a6cd039488beb101f2b8a5b77bba969553000501aa01e6b2ed03000901aa019fd8f503000601aa01bfcd77d0e327f0a12292ad17f6c70e000801aa018301000601aa01a522871f0da106001a01aa0190010200000e8f02000da32bdb09860796b8879aeb03a1bcb1e9a501fabdead8e301839aa5ccfd3bd1e2c5f323e4a1c3c50bf6e0c1970acfcce1f509bdd0a9f903c599cba70394c5b8d301f2dceee57bcce5ff4598e59926eca08712efbec109f1a0df05a0be9f02d988f70196d6a777e2e927f6a32292ad17fa957b000701a401d0c902000601a401af22871f0da306001a01a4018e01000603ea01ad2be50986079bebff8ee503a3f6f3fb8b01fbfac5c9ed0183fd9294b33bfed9dadd23ff9c9ceb0bffdedef90ad7cd88bb31000601a501c7ef82e904000601a501c3afcaad04000801a50118eee49d04000901a501c6d7bb0197c7e90187a4fd5bb7b32894ad188c9b14000701a501d3a702000501a50142e122871e0dad07001901a5010e8301010000010700810df702000db92bf1098603a6f0a9dd9f01fddcffb7f90184f3e19da73cb4cf8da9249fc987ff0c8ac382d50ae19a9d8f3a000701a10188df8503000701a101cfb48d03000901a1018590e903000901a101c9f08f0198d08501889ec95bb7b328b8b918a1ef14000701a101d6cb02000601a1019d22871d0db906001a01a101f6010200000df502000dbb2bf3098603a7af9dadcd01fe82deb4fb018587c3dee53cbdcdab8b24a4fb99ed0c8ca988cf0ae2e78b9d350006019e01cbcd83df040006019e01afe9c3f7040009019e0188edcb030009019e01cab49d0198e6df0188b2eb5bb7b328bebb18a5bd140007019e01d791020006019e01a722871d0dbb06001a019e01f401020000000dc52bfd098603a9e9dfbfb301ffbfb9a6850185eab0a69b3ceac4bff524bff5f3930c95a7a6b10aeae7b1e3320006019801cea2bba1040006019801b0ec93890400090198019bbdb5030009019801cd88e30199d8a1018998955bb7b328dcc518b7c3140007019801d9ef02000501980143d922871d0dc507001a019801e901010000000dcd2c8509860280d6b59a8d0186b9baac933d8ebdb6fd24d5bebacb0c9cbfbe990af19aea9b088df3edf703d0b3ce8902d9fbf9fd01b1d4d2b15eadb8c531b6a3db19aab0bd0dbdacd306a594eb03cf999b019ab3890189e99d5bb7b328f4cd18c5fb0d87f506ea8903dc8701eeb17cef448122871c0dcd0bad0a910983038101e701a5694d372321150f0b07050301130de1010100000ddb020101010111103024040503081809040410050dd9020301b6003f0101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1453,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block98 (.nil))
      31 2565 0xb04181701185a271a0d0d0405030e00000016030203300f1f171b03100401010e2100050101070bf60100000be72a9f09861ff4869cf2cb1392b6f7dead08d9eab6b6c306b0e7d2ca8f02f3a3bce7c101dee28af1a774d7f9c1b9358588d7f71fe9b8b4e10acde891cb09b993f3d108b7aafb85039386d19b02e7e3d3d701f1eab0dd59000501b90147faaaab24d287b113cff4a30aa3e1bd059e818714000501b90186809b6ac2b523c0e72292ad15a6f109d7bf068c9d039d9518000601b901831eb3220be706001a01b901a101000504ae010bf32aab09862094bdecaaa713a5f1f499b108e2d6d7dcff06b7a5fc88bb02f69cf2c9d501e0c4c4dfb375cec8caad35bafe8ac32089e59ff50ad8ccb5a709c2e188a508bff493e90396a0adb702ead1b1a301f3e09ba157000601bc01c3bd8724f7a78513e3eddf0aae9b8105a3aa9313000601bc0188b76baed923e4f32292ad15bcc509e1ab068c9d03a0b917000601bc01bf1eb3220bf306001901bc01108b02000505e701fd02000bfb2ab3098620aa8dcbfa8f13b2eec7968908e8c9c3a1a706bbcfc2b28302f898c18b8d01e1dbc0d3bb769dd2d0a535def781cb209fade7ad0adfe4cd8f09c994c0dd08c5cfcf810398b1c09f02ecc59aab01f5848cf95a000501b90148f49eef259091bd13f194870ab596d905a6f09b14000501b90187e39f6bf6f123fcfb2292ad15cafd09e7f3068c9d03a2d118000501b9013be71eb3220bfb07001a01b901fc0100060ecf01872abf098620cac59bb1eb13c6a9c3d18d08f1b5e4c7e306c28debf0af02fb91f6eda101e3bdfac1c77794a1d9993694ecb49720bfdad2c10aeac8f0eb09d2e1d5b108ce98e7e5039bcb9cbb02efb2f7f701f6f9f7bd56000601b901bdb1cb25b5b19114858dc30abfd09d05ac99a713000501b90188ebbb6ce39524a1872292ad15e0d109f1df068c9d03a5f518000601b901a31eb3220c8706001a01b901e701000601b9018d2ac5098620dae1838dd913d08781eecf08f5ebf59b8106c5ad80cfc502fcced1deab01e4af97b8cd77cfc99dd336afe78dbd20cff1888b0aeffb82d909d7c89fdb08d2bdb497039d988ac902f0e9e6dd01f7f4ecdf56000601b901e1faf925c880fb148f8aa10ac4ecff05aeeded13000601b901afc97382fd24b38d2292ad15ebbb09f6d5068c9d03a7c717000601b901c11eb3220c8d06001a01b901dd010006068701912ac9098620e5c8f2f5cd13d6c5abacfb08f8e5aafd9506c7c1e3e4a902fdccb8ff8701e4fad5b2d177f78ea0cf36c1e3c98120dad5abe70af3c78ecd09dae1fbf708d5ab91e3039ea0d3fd02f1e3dba101f8c6e5cb56000501e10149faabed25d4b6971495ddb50ac8aaeb05b0d0f114000508ea0189dcfd7382fd24bf912292ad15f2d709f9f9068c9d03a8d301d4e56fbb3cd51eb3220c9124001a01e101d701000501e10104050802262b0516021808040d0e0000001404090301012d030c0804010c1e000a0cec010c972acf098620f5e4dad1bb13e0a2e9cabd08fd9bbbd0b306cae0f8c3bf02ff8993f09101e5ebf2a9d778b2b5e58936dcdea2a720eaebe1b10af8f9a0bb09dfc8c6a108d9cfde95039fedc28b02f39aca8701f9c1daed57000601b6019ef59b25e78681149fda930acdc7cd05b3a5b702f29f95018aa18b7382fd24d1972292ad15fdc127000701b601aaa502000501b6013cf31eb3220c9707001a01b601cd01000505d301c102000c9f2ad7098613ed9fbcc79509838ea794db06cf8abeed87038184e2b1c901e782ee9ddf7981bfeb813780d799af2180b4a8e90b8091b8a309e5fbfed908dfab99ad03a1fed4f302f58eb38f01fae5ccc554000601b701cfd78325fff0b914ad80bb0ad4c3a505b6ebbf02f492ad018afbf37382fd24e99f2292ad168bf927000701b701acbd02000601b7019b1eb3210c9f06001a01b701c001000805d301000ca32adb098613f3dde685c1098687dcf6ef06d19fa281eb038282c9d2a501e7ceac97e379a984edfd3792d3d4f3218b98ccc50b83ddc49709e995daf508e298f6f903a3879ea702f688a7d301fbb7c5b152000501b3014ae887f7268ca5d514b3d3cf0ad8819105b8cec302f58bf9018ba9a77382fd24f5a32292ad16939528000701b301adc902000601b301af1eb3210ca306001a01b301b901000601b301ab2ae309861480dab98299098bfac8bb9706d5c8e8abb30383fe9893dd01e8e5a88beb79f88ef3f537b6cccbfb21a0e193fd0b8af5dbff09efc993ad08e7f4b29103a598b18f02f7fc90db01fcdbb78950000601b30198e9df26a5908d14c0f9f70adefce905bc94cb02f6ff91018c848f7382fd258dab2292ad16a1cd27000701b301afe102000601b301d71eb3210cab06001a01b301ad01010000000caf2ae70986148798e2c0c5098ef3fe9dab06d7ddcbc0970384fbffb4b901e9b0e685ef7a9fd3f6f137c8c987bf21abc5b7d90b8ec1e7f309f2e2efc908eae28fdd03a6a0fac302f8f6859f01fdadaff557000501b6014bb19ad326b1c5a914c7cd8b0ae2bad505bdf7cf02f7f8dd018cb1c37382fd2599af2292ad16a8e928000701b601b0ed02000501b6013deb1eb3210caf07001a01b601a701000504a3019302000cbd2af50986149df2f3dadf09999cfab4f106dfa6a6c8f50388b4a8e6fb01ebb8fef0fd7baa85c1a33887bcd7ed21d1a4b4db0b9b8c91c909fdfcf2ab08f4e297a703a9fefbb902fca0dd8d01ffcc96ef54000601ba0186c5e926dcffcb14def0910aeed38f05c4929d13000601ba01d0b97382fd25c3bd2292ad16c28b0e000701ba01b4d702000601ba01b11eb3210cbd06001a01ba019201020000010700810f8d02000cc12af9098614a4b19d998b099c96b0978506e1bb89ddd90389b29087d701ec84bceb817bd1cac49f3899b993b121dc88d8b70b9ed89dbd0a8196cec708f7cff4f303ab87c4ed02fd9ad1d102809e8fdb5e000601b3019ef6dd26e9b4e714e5c3a50af290fb05c5f5a113000501b3018dfded7382fd25cfc12292ad16c9a70f000701b301b5e302000601b301c51eb3210cc106001a01b3018c01000502e9010cc72aff098614ae8edbb6cd09a0ccc0eaa306e4da9ebcef038aeeeaf8e101ecf5d9e2877c8cf288d938b4b3ecd721ec9f8e810ba48aafab0a85fd98f108fbf4c1a503acd4b2fb02fed1c0b702819984fd51000601b601c3c08b26fc84d114efc0830af7addd05c8c9e713000601b601c1fb7382fd25e1c72292ad16d4910e000801b601b501000601b601e31eb3210cc706001a01b60183010100000f8102000cc92b81098614b1adf095e309a2899bdbad06e5e4d087a1038baddec98f01ed9bb8df897ca0d4ca9738bdb28ab921f1d19fef0ba5f0b5a50a87ca86ff08fdabb08b03ad98d7d502ff8ebad90281c281b30194a2eb914ccfd8c527829f9f14f2e9cd0af98cd305c9bba902d988f7018ed8d57382fd25e7c92292ad16d7df0d87f506ea8903b7fb01eeb17cef3eed1eb3210cc90bad0a910983038101e701a5694d372321150f0b07050301130f80010201b9003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1453,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 141 0xf830200050601fd0100052101f5020506151c26030202031810080f02070110050ef3020300000ef11c00050601e90100050601dd0100050601c30100050601bb0100050601b50100050601b3010005060197010005060193010005060191020100000e850700050601f70100050601f50100050601eb0100050601e3020100000ddd02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1453,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block100 (.nil))
      37 186 0x10d3020724321903180e03060102040506020203011500062c01cf0100050601c70100050601055c0110a3020b271502010f0619011911050e01050401021205020000108d1c00050601ff0100050601e90100050601df0100050601d90100051e01cf02160e042c27020516041206020906070110050200000fc31900050601bb0100050601af0100050601a9010005060193020100000f8f02180102071d210318290403010c050f8d020300000f8502012000470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1453,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 154 0xf830200050601fd0100051d01f50222090102010f021f030b0b010c050ef3020300000ef31800050601e90100050601dd0100050601c30100050601bb0100050601b70100050601b3010005060197010005060193010005060191020100000e850700051d01f90203041404180c1b280a1708010c050df7020300000df71800050601eb0100050601e3020100000ddd02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,2,true⟩,⟨1453,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block102 (.nil))
      37 233 0x10d302120409360404020118160207020a02020101120502000010cf1c00050601c70100050601bb0201000010a5023a160e02110718181701180f06040e0510a302020205010108103007112f0109040301050101011405040000108d3600050601ff0100050601eb0100050601e10100050601d90100051e01cf021c06420d01030401180217010801040c10050200000fc31900051f01bd0214181503040e06581e0101182f020e050fbb1400052d01af0100050601a9010005060195020100000f8f02010718180f0f0b071814010201070a0810050f8d020300000f8502012400470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1297component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,true⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block99 (.cons rankEight1155Head1297component_01Block101 (.nil)))
      17 1554 0x118f0200050601f50201000010df02140203161b29070c0507250803010e0502000010db021812050116324104030e200205050704030112053200080ceb010b058c01b329eb09861ee7bfefabe712be8cdcb3f108b3bffbbabf0694d9c9bbfb02e6bffebe9501d78ce5bef370d5f89aed339bb6d2831edda0e4b50a9f8af6e7098fc5c4e5089298baa903859796f702dbb2e8e301e9c18de10194f19acf4deb84cb23b0d3c5159d98c30b8fa59d06a8beb5038495e50181b1f773bfe366ed9922a4b32292ad14c98509aceb068c9d038ef9018f000501bb0138ff1eb3230bb307001901bb01118d02000506f001f302000bbf29f709861f87f7bee3c312d1c7d8eef508bcac9ce0fb069b97f2faa702e9b9b4a0a901d8ef9facff71ccc7a3e133d1ac84cf1efdcdcfc90aa9ef9ac3099992d9b9089ae1d38d0388b0f39302dea0c6af01ebb6f8a56b81d9cb4686c1a323d5f399138db4db0a80f785058ca2df72000501e90182ba9367d9bd22c8bf2292ad14ded909b6d7068c9d03929d18000601e901bb1eb3220bbf06001a01e901f20102000006040101160201a5011505180d09030e0000000b080202190e09010e014e010101180128001003cc01c92a8109861fa2fb96a7a512e1e3c0cae308c3dbe396ad06a0cbeaeea102ebf3f6b28f01daabfa9e8972afb3eb9733fea399b91f98c8a8ef0ab2edb8a509a192ffff08a1f3fd8b038b86aad502e0d1a9d901ed83e6b36bdee8dd46c3bbc523f4f89f139e84cd0a89d1d30590daa96e000601e401abd568b3db22e6c92292ad14f0df09bef1068c9d0394fb17000601e401ed1eb3220bc906001a01e401dd0101000017030117012d0101010b0d1f050d0e0000000e070219090c0201151901012216040d1028000a07d8010bcb2a8309861fa8af8e9b9f12e582d5a9f908c598be87b706a1d69cb8d302ecb2ea82bd01dad1d99b8b72c396acd53487a1b79b1f9dfabadd0ab4d3be9f09a2dfee8d08a3aaebf1038bcacfaf02e18ea3fb01edace2e96bf1b8c746cfd3ff23fb92ed13a1ae970a8bb0c90591cbeb6f000601e801c2af68c5e122eccb2292ad14f4ad09c0c3068c9d0395c117000501e80139f71eb3220bcb07001a01e801d9010100002f2904040d09030e0705030e05010e000000050a0f0e08021816320e0401020101021028000705f401010700810000000bcf2a8709861fb396fe839312ebc0fee8a508c891f3e9cb06a3eaffcdb702edb0d1a39901db9d97958f72eadbafd134999df2df1fa8dedeb90ab89fca9309a5f9caa908a698c9bd038cd398e302e28898bf01edfedbd56c96d89b46e884f32487c88913a881ab0a8eeeb50593aeef76000501bb0183efe368e9ed22f8cf2292ad14fbc909c3e7068c9d0396cd18000601bb018b1eb3220bcf06001a01bb01d10101000010cd02000bd12a8909861fb8caf5f78d12eee093c7bb08c9cecedad506a4f5b197e902edefc4f3c701dbc2f6929172febdf18f34a29c90c11fae90f0a70aba85d08d09a7c6b8b708a7cfb8a3038d97bdbd02e2c592e101eea7d88b6ca9a88546f49dad248de2d713abaaf50a90cdab0594a0b178000601bb0186bd68fbf322fed12292ad14ff9709c5b9068c9d03979317000601bb01951eb3220bd106001a01bb01cc01000501bb01c502000bd52a8d09861fc3b2e5df8112f59ebd85e708ccc884bce906a78a94accd02eeedac94a301dc8eb48c9573a682f48b34b498cc851fb8f594830abdd1dc8109aae094d308aabd95ef038ea086f102e3bf87a501eef9d0f76ccec7d9478ccea1249a97f313b1fe890a948b97059683b572000601bb01b3f1699fff238ad52292ad1586b309c8dd068c9d03989f17000601bb01a91eb3220bd506001a01bb01c40102000010b902000bdb2a9309861fd3cecdbaef12fefbfba3a908d0fe95908706aaa9a98be302f0aa8785ad01dcffd1839b73e1aab8c534cf93a5ab1fc98bc9cd0ac383edef09afc6defd08aee1e2a1038fecf4ff02e4f5f68b01eff4c6996d86b79747b197cf24ace7dd13bbfae70a99a7f90598d7fb02d988f70184f7ff69d691239cdb2292ad15919d09cdd3068c9d0399f101d4e56fbb3ac71eb3220bdb0bad0a910983038101e701a5694d372321150f0b070503011310b8010201be001f0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1297component_01Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1297component_01Block97 (.cons rankEight1155Head1297component_01Block90 (.cons rankEight1155Head1297component_01Block83 (.cons rankEight1155Head1297component_01Block82 (.cons rankEight1155Head1297component_01Block80 (.cons rankEight1155Head1297component_01Block78 (.cons rankEight1155Head1297component_01Block104 (.cons rankEight1155Head1297component_01Block103 (.nil)))))))))
      15 618 0x118f0200050601f50201000010e102032f010e0a0d0404021915020e0301060101120510df0209040b200825041f11070904010201040301120504000010dd0241050111033529180706030d01020e05024a001001010802f801cb2a9f09861ff5ce9e8a931393aef8b9a508daa0fcc8cb06b18fd2e8b702f3b5d4989901deecffa88f74ddd4fcd13587d595df1feafff3b90aceaad19309b9cf8fa908a3aaebf103939aafe302e18ea3fb01f1f69cd50197aad8c750d289c724d3ed8915ff8e9f0bc2cac106b5e4dd039294a9018686e375b2fb68c5e122eccb22e6c914f4ad09c0c3068c9d0395c1018f000501b80139f71eb3230bcb07001a01b8019f01000502f4010bcf2aa309862080d0e3b0f71399fda283e108dda1d5a4cf06b3a9e0d6cb02f4b5f1e1c501dfb9f7bac37585fbc39d3599fdfbd31ff5fee3e50ad1ffcbf709bcf0de9508a698c9bd0394a5ca8702e28898bf01f2c9dfd16ea1c2df46e884f324e0c0f513a881ab0a8eeeb505a089a36f000601bc01b58768e9ed22f8cf22e6c914fbc909c3e7068c9d0396cd17000601bc018b1eb3220bcf06001a01bc01970101000001070081000bd12aa509862086928684a9139da4b6e8ff08dee281d2d106b4b6e7cdd502f4f680c69b01dfe0b3c3dd759a8ee6c335a392aecd1ffbbe9bfb0ad3ea89a909bec1c5cb08a7cfb8a30394eb979902e2c592e101f2f3c18f6eb4c0c146f49dad24e6eaeb13abaaf50a90cdab05a0fcfd02dfdc8b0186cc9968fbf322fed122e6c914ff9709c5b9068c9d03979301d4e56fbb3a951eb3220bd10bc90a910983038101e701a5694d372321150f0b07050301131093010101bf001b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1297component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1297,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1297component_01Block105

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2_H4_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1297,1,false)] 1453 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1297component_01_closed
