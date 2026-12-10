import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1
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
  private theorem rankEight1155Head1319component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1447,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2255 0x1303011905060c2b010301191809080401010101140000006909050138101331030116030c25000b04cd01d32b9b098614e38af6a89509b8d6b5e3db06f6aea7b8870392f291f6c901f1de8ae0df7ecfe1888139c794ecaf22c4a68de90bc1b7afa30a8a9dc7ef09988cceef03ae89eda50388849aa5028285f4e350000601b601b485a1278cc48f15b18d890b99dc9705caf7b913000501b6018efea574bef12685d32280a716e9e50f000701b601bad902000601b6019f21f5210cd306001a01b601cf010100000ecd02000cd52b9d098614e6afb1a48309ba95c4f98d06f7babb8c810393b1eca8af01f284a7b1e97ee3e3efb739d0a1e19922c9e1878f0bc3a0ad850a8be9c9d90999c6cad903aecdedf30388c298f30282aedbc55a000601ba01c0b8972792dbb915b4bdef0b9bbef105cbe8bf13000601ba0194f374bef1268bd52280a716edb30e000701ba01bb9f02000601ba01a921f5210cd506001a01ba01cc01020300060aa4010ec502000cdb2ba3098614f09ce297cd09bed2f2b9a306fadef687ef0394f0fbbde101f2f6fda5877f9feca5d939ebc8bfd722da91f3810bc8dba6ab0a90cdcf97099df4be9703b099efdd0389fc94dd0283a98feb55000501d8014ee5d0f927a5a1b715bed0a10ba0e6ff05cebbd114000501d8018fd8dd74bef1269ddb2280a716f89d0f000701d801bcf102000601d801c721f5210cdb06001a01d801c4010200002907261c031d1a06070401050c0000001c03050627030e140a010101011236011026000a0ef6010ce52bad098609c68ebea49d07809bd8abd10397afbfb6df01f4b68cbab9018083faaae73a998987e922f5b8d1bf0bd1e89b950a98c9d8a909a596a9a903b2edf2e3038cb28de30284f591d54c000501c5014fa3cfc727c4968915cfc49f0ba9d4c105d2f0ef14000501c50190c9e374bef126bbe52280a7178aa30f000701c501bfcf02000501c5013ff921f5200ce507001a01c501b7010100002405133015031701140c10010c12000802f5019f02000cf92bc1098609d585d5fa91078b959cf395039cacc7a8db01f7b4aae59d0181cc96b5833af48a988d23ac868ebb0be48284e90aa8c1eacd09b3d9ffcd03b895f8ef03919dffef02888d95a94f000601ae019fcce32881ffad15f1ac9b0bbbafc505dbdbab13000601ae01abef74e7eb26f7f92280a717aeaf0e000701ae01c58b02000601ae01dd21f5200cf906001a01ae019e01000504a6010cff2bc7098609d9c383baa7078eb9d7ef83039debd6be8d01f8a780d8bb0182889eeba53b8fb0f6cb23bcb6faad0be9bcfe8f0aada5f08b09b887f38b03b9e1fad90392d7fbd9028987c9cf4c000601c701c4e5c52894c5ab07000901c701deaebd03000501c70192efd9759dfd2789ff2280a717b9990f000701c701c6dd02000501c70140fb21f5200cff07001a01c701970101000022011918081f01050201171801190e1400070abd010e9302000d832bcb098609dcc1a1e58b0790d1ff96f7039eeb8ba1d901f8f3b9facf0182b0a4ba913ba1cae09f23c7acecf90bed8ef9d30ab0bdf3df09bafbeadf03bae9fbf50393d3f8f50289d9979350000601b101ddcbb128a0f3ff07000901b101e090c903000601b1019cf575c2892796832280a717c0b50e000701b101c7e902000601b1018f21f5200d8306001a01b10192010200000e9102000d852bcd098609de80b0fabd0791de92eaf1039faae5d3bf01f999d6cbd90182c4a7a1c73baad7d58923cce7e69f0beef7f7b50ab289f5c909bcb5e6c903bbadfcc3039491f7c3028a81fdf501969587d550e9fea728a78ba962000901a701e181cf03000501a70193b3c375d48f279c852280a717c4830f000701a701c8af02000501a701419921f5200d8507001901a7010e9002000603ff019d2be50986079eeffedaa903a5a7a2a98701fce4ae98d10184b4c8facf3c97f2cf81248eab95e70c84e3dccd0ac59a8bc109cdedb4c103c1de83eb0399f9e6eb028debcf8d7ad3e9e349000501ae01c69dcb03000901ae01a9bd9703000601ae01c2eb77acd727e49d2280a717efab0e000701ae01cef702000601ae019121f51f0d9d06001a01ae01f501010000010700810df102000da12be9098607a188a6829d03a6a6d78cd301fdb0e7bae50184dccec9bb3caa8cb8d52499a188b30c88b5d8910ac8b28f9509d0e1ac9503c2e68587039af5e487028ebd9cd17af8f5df57000501aa01d1f1e703000a01aa018ba302000501aa0195f08777d0e327f0a12280a717f6c70f000801aa018301000601aa01a521f51f0da106001a01aa01f0010200000def02000da32beb098607a294b9d69703a6e6b1beb901fdd7848bef0184f0d1b0f13cb399adbf249edc81d90c8a9ed5f30ac9fe90ff09d29ba7ff03c3aa85d5039bb3e2d5028ee683b37b8bbbdd53000501a101d7dbf503000901a101abf2a903000601a10186d577e2e927f6a32280a717fa950e000701a101d0c902000601a101af21f51f0da306001a01a101ee01020000000dad2bf5098603a9a4f5b7b701ff9693a1a10185d4dfb5ff3ce0d9f5d124ba82e0970c93abcadd0ad1fa9a9109d9bd939103c5fe88db039de9dbdb0290b2859d7be899d34689e9fd26f4eebb520009019b01aff5c7030005019b0196f7db78bd872894ad2280a7188c9b0f0007019b01d3a7020005019b0142e121f51e0dad07001a019b01e3010006019b01b92c8109860280fbbf87dd0186ccf0a2c33d97a7b2cd24dae4b7fb0c9ea1bda90adbc2a58d09e298fa8d03c9968caf03a0ddd3af0292a6ede97cd7bdc73d0005019b0197eb8f030009019b01b4dfeb030005019b0197ffaf79a9ab28b8b92280a718a1ef0f0007019b01d6cb020006019b019d21f51d0db906001a019b01d7010005019b010dbb2c8309860281a1dbd8e70186e0f389f93da0b4a7b724e09fb1a10ca08abb8b0add8ea6f709e3d2f5f703c9da8cfd03a19bd1fd01faaa97cb7cea83c54689e9fd279dd59d138ea8c50a81b3db05b5c6f102ddbcd3019895fd79bbb128bebb2280a718a5bd0da4a306e6bb03d79101edb37cad43a721f51d0dbb0ba70aa70983038101e701a5694d372321150f0b07050301130dd501010198002f0101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1447,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block0 (.nil))
      32 2376 0xfd502000bfb2ac3098620def5e0f2cb13d2c6d3dead08f6fd9ab6c306c697c6ca8f02fcff88e7c101e4cc9ef1a777dee5c1b936b6dcd7f720d484b4e10af1ac91cb09c48cf7b708d89686b70396d9d2bd02f2dcd7bd01f482cb8b5b000601b90192c4d924fcc1d7149caa810acbe59f05a489b102f1e1b701879bbd74bef123fcfb2280a715cafd27000701b901a2d101edb371ad3be71ef5220bfb0e001a01b901d401000602f501872acf098620ffe2aec99713e6a1b5c5c108fff7f5b6ef06cce0bcc1eb02fffda792a501e6b1cad7e378d6f6adfd36edaa94f320f4e68cc50afca2849709cdd582b308e0f1edb30399f1d69102f5d0cf9101f5f7b3d756000501bc014adcf69d25a1cdd314b0cee50ad6b5bb05a9afd514000601bc01a39174bef124a1872280a715e0d10e000701bc01a5f502000601bc01a31ef5220c8706001a01bc01bf01000502ef01b702000c8d2ad50986219098d5b4bd13f08ee6b98b0984b5a2f78506d084f7bdd90381bcb6a7d701e7a4a0cb817992fee49f3788d0f3b1218596f8b70b81dcfdbd09d2b987f108e59fe0f1039bbdd7fb02f78acafb01f6f1e7fd5a000601b301828eff25b493d114bae1970adbddc905ac82e713000501b30188e6fb74bef124b38d2280a715ebbb0f000701b301a7c702000601b301c11ef5220c8d06001a01b301b601000602e901912ad9098613f6d7dcb0e70987b3c1a1e906d29d9ee5cd0382bbeb8ba301e7f0d9ed9579bb84b38b379aeadd8521908ceb830b85aef98109d5d18bc508e893d8c5039cc5d99702f886c89701f7c3b5c150000601b6019af4eb25c0c2a514c1c2e30adfa2fd05ade4f313000601b601949774bef124bf912280a715f2d70e000701b601a8d302000601b601d51ef5210c9106001a01b601af010100000fa702000c972adf09861480c58da4b1098bf0eee1ff06d5c1d9e1bb0383fafaa0d501e8e3afe0b379f78ce9ad37b691bbc321a0bdd6f50b8ae9f2a709dab5918308ecc1cc83039e91db8102f9c0c48101f8bde9e75a000601b301c08dcd25d388a314cbd5950ae4cb8b05b0b88513000501b30189d88174bef124d1972280a715fdc10f000701b301aaa502000501b3013cf31ef5210c9707001a01b301a601020000000c9f2ae70986148dd6f993e90991edabb7c706d9f2a8b1a30385f9e3e7ed01e9fca2a4db7ac798878537dac58eeb21b6a9bc8d0b928de9af09e0e598ab08f2a9bbab03a0a1ddb902fbb8beb901f9e184ef57000501b3014bf1d9a525ebe5cb14d998ad0aebd5f305b3fc9d14000601b301b2b974bef124e99f2280a7168bf90e000701b301acbd02000601b3019b1ef5210c9f06001a01b3019901000601b301a32aeb098614949fef8bc50994ebc9e2ab06dc8acfd9970386f998cbb901eac8dbc6ef7aef9dd5f137ecdef8bf21c19faed90b95dfe4f309e3fd9bff08f59db2ff03a1a9ded502fcb4bbd501fab2d2b350000601b3018abf9125f8949f14dff9f90aef9ba705b5dea913000501b3018adfd574bef124f5a32280a71693950f000701b301adc902000601b301af1ef5210ca306001a01b3019301000601b301ab2af3098614a1b1dafafd099ae886b7f306e0bb9ea8ff0388f88292d101ebe1ce8b977bbfa8f3c9389192cbe721d78b93f10b9d83dbfb09eaada3a708fb85a2a703a3b9e18d02feacb68d01fbd5edbb50000601b301bc8ae92690f1c714edbd910af6a68f05b9a2c113000601b301ba8d74bef1258dab2280a716a1cd0e000701b301afe102000601b301d71ef5210cab06001a01b30187010006039601af2af7098614a7fad0f2d9099de6a4e2d706e2d3c5d0f30389f7b6f69d01ecae87adab7be7aec2b538a3acb5bb21e28186bd0ba0d5d7bf09edc5a6fb08fdf999fb03a4c1e2a902ffa8b3a901fca7baff50000501e3014cd4f0d5269da09b14f49edd0af9ebc305bb84cd14000501e3018be7a974bef12599af2280a716a8e90f000701e301b0ed02000501e3013deb1ef5210caf07001901e3010f81010100001504021b180810060804010401300c0604010119000505ff01200f06161902012c1105040101020e0f000b068301bd2b85098614bef9edd5db09a8a08ef8b506eaa8cf9cc9038db5afd2e701eeb9cfe4f17cf3c296af38e386e7a122889dd7c70badb4c7ed09f8d9b3e109888efce103a89de6cb0382daa9cb01fec58aad50000601b301abd58f26c8c3c1158bf4a70b869eb905c19bf713000601b30185cb74bef125c3bd2280a716c28b0e000701b301b4d702000601b301b121f5210cbd06001a01b301ed01000601b301c12b89098614c5c2e3cdb709ab9eada39906ecc0f6c4bd038eb4e4b6b301ef868987857d9bc7e59b38f5a0d0f5229393ca930bb186c3b109fbf1b7b5098b82f4b503a9a5e7e70383d6a6e701ff96d7f150000601b301c4bafb26d4f2951592d5f30b89e3ed05c2fe8313000601b301b2e774bef125cfc12280a716c9a70e000701b301b5e302000601b301c521f5210cc106001a01b301e701000504d0010cc72b8f098614cfb094c18109afdbdae3af06efe5b1c0ab038ff3f3cbe501eff8defaa37dd7d09bbd3990c7afb322a3c4b6850bb6c1bcd70a80d5bcf3098fb0e7f303aaf1e9d1038590a2d10280918c9751000601b601e9d3dd26e7b893159ce8a50b8f8bfb05c5d19513000501b6018df6d174bef125e1c72280a716d4910f000801b601b501000601b601e321f5210cc706001a01b601df010100000edd02000cc92b91098614d2d4cfbcef09b19ae9f8e106f0f1c594a50390b3cdfdcb01f09efbcbad7debd382f33999d4a49d22a8ffafab0bb8aabab90a82a1bedd0990eae3dd03abb5ea9f0385cea19f0280b9f2f95a000501e7014df686d326edcfbd15a0998b0b90eed505c6c29b14000601e7018d9f74bef125e7c92280a716d7df0e000701e701b7fb02000501e7013eed21f5210cc907001a01e701dc010200001102050c0c182106040301101c02031103010301140000002403200134030102010118181102020101021230000a01ba010ccd2b95098614d99dc5b4cb09b49988a3c506f389ecbc990391b382e19701f0ebb4edc17e93d8d1df39abee8df122b3f5a1f70bbbfcb5fd0a85b9c2b10993dedbb103acbdebbb0386ca9ebb02818bc0bd01969587d54e8eecbf26f9fe9115a6fad70b94b48905c8a4a702ddbcd3018ebabb74bef125f3cd2280a716defb0da4a306e6bb03b98701edb37cad3f8121f5210ccd0ba70aa70983038101e701a5694d372321150f0b07050301130ed7010101b000390101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1447,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 273 0xeef020101012f011503660c030234090504020101121600052a01e90100050601e10100050601df0100053601d90222015c020102090f1401050a0702031100074f01d102140108041a010e2209080601151819031200063701cf0100055001c7020c02300315025f1701012a1803050e050ec51400053101b902200301171603180908261805010a010110050200000ea102060f101818070a0601141b1204040e050e9f2c0005250199020100000e950271050101181206180603080501010c0c180f090114050e93020300000e932600050601f70100051f01f30212070f2130170115020a030408010e050df1020300000df11a00050601e50100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1447,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block2 (.nil))
      36 169 0x10c70200050601b30100050601af0100050601a70100052101a30202030102040326225423010610250d01100510a102030000101b00055801108f0200053401f9020903070419180501050604040c0f00051a01e30202010102010206042501175f13370c010b0112050200000fd51b00050601c10100050601b70100050601b10100050601a701000506019b010005060195010005060189020100000f8302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block1 (.nil))
      26 2197 0x60dde01ab29f309861f83f785dbfb12cf949d83fd08bba0bbdef3069ab1b4abff02e98ae99fd101d8d3a5c69771bdf598c933cad896e71ef9cec0f10aa8c4eafb0984acaea7089e87ada70381b9ba8d02dfad8f8d01e7a2bcbb0196ca98e14d8bbee923859cc7158391910b81d28f06b1d8db0380b9a70180938d74e88d66a581228cab2280a714bacd09a6a30699bb038ce1018f000601bc01d71ef5230bab06001a01bc01ef01000511aa010bad29f509861f89b3e7ffdd12d2b8d7ffeb08bcdfcaf4a5069bbdc7fff902e9cac3d1b701d8f9c297a171d1f7ffff33d3e58bd11eff89ba970aaaade8dd0985f8b091089fc1a9910381fdbadb02dfeb8ddb01e7cba39d0196e4e1a74d998bdf238bb3f11586ebf70b83cae906b2e8fd0380fd910180a9db74fcdb66b7872292ad2280a714be9b09a7f50699bb038da70190000601d501e11ef5230bad06001a01d501eb0101000013042d031917012b01190f00050cb2010807d501df02000bb329fb09861f99ea8eeb8312dca688f3b508c19cf8b4bb069ee282fbe702eb89d2e6e901d9ec988abf728e80b6a133ef8bea8f1f8fbaa6890aafe8e283098adcb5cf08a3ef9ccf0383c9bcc502e1a589c501e8c5d7c30197b4baf94dc1f2c1239df9ef1591fca90b89b4f706b699e30382c8cf0180edc575bac566ed9922a4b32280a714c98509aceb0699bb038ef90193000501bf0138ff1ef5230bb307001a01bf01de01000501bf01c502000bbf2a8709861fbad6dcc1cf12f080eadac908ca97d3b4e706a5aaf8f3c302ee87f191cd01dbd1c3f0fb738691a2e534a5d9a78b1fb09bfded0abaded4cf0994a4c0cb08accb83cb0386e1c09902e499819901eabac08f0198d3ee9d4e93c08523c385eb15a89d8d0b95899306bcfbaf0385dfcb0181f59976b69967d9bd22c8bf2280a714ded909b6d70699bb03929d0193000601bf01bb1ef5230bbf06001a01bf01c401000501bf01b102000bc92a9109861fd686c7f4b91380b791c5ef08d1d39f9fe106aae7db97a502f0c6b58acb01dd90d386ad73ea9fa7f334d399ef9d1fcbc2dcab0ac3ebc9b9099ca0c9dd08b3eceedd0389b5c39f02e6cefa9f01ec86c1f90199d8d8fb4ed7c0d323e1fabd15bae38b0b9ee4d506c2ccd90388b2dd0182e69f779d9f68b3db22e6c92280a714f0df09bef10699bb0394fb0193000601bf01ed1ef5230bc906001a01bf01b001000501bf01ad02000bcb2a9309861fdbc3aa989b1383dbccc1dd08d392aeb59306abf3eeeb9f02f1868fbcb101ddb6efd7b773fea28fa934dca6e4871fd0fdd5d10ac5d4c79b099deccbc708b5a6eac70389f9c3ed02e78cf8ed01ecafa8db0199f3a1c14ee58dc923e891e715bebdf10ba0ddaf06c3dcfb0388f6c70182fced77b1ed68c5e122eccb2280a714f4ad09c0c30699bb0395c10193000501bf0139f71ef5230bcb07001a01bf01ac0102000010a502000bcf2a9709861fe6bceedfdf138aa4c2b9b908d690ccdff706ae8c96939302f285c49ffd01de83a8f9cb74a6a7de9534eec0cddb1fdbf3c89d0ac9a6c2df09a184cf9b08b89ae29b038b81c58902e888f68901ed80f69f019aa8b2cd4f80a7b523f4c0bb15c5f3bd0ba4cee306c5fdbf0389fe9b0183aa8977db8968e9ed22f8cf2280a714fbc909c3e70699bb0396cd0199000601d9018b1ef5230bcf06001a01d901a4010200000a0203160230150101010a210215040115000a06c80110a102000bd12a9909861febf9d183c1138dc8fdb5a708d7cfdbf5a906af98a9e78d02f2c59ed1e301dea9c5cad574baaac5cb34f7cdc2c51fe1aec1c30acb8fc0c109a2d0d18508b9d4de85038bc5c5d702e8c6f4d701eda9dd81019ac2fb934f8df4ab23fad7e515c9cea30ba6c7bd06c78de1038ac2850183c0d777efd768fbf322fed12280a714ff9709c5b90699bb0397930194000601b801951ef5230bd106001a01b801a001020000000bd52a9d09861ff6f395cb85139491f3ad8308dacdfaa08d06b1b0d18f8102f3c4d3b5af01def5feece974e2b094b73589e7ac991feca4b48f0acee1bc8509a5e8d4d908bcc8d5d9038ccdc6f302e9c2f1f301edfbaac56c9593ab48a6fd97248786b913dc8aef0aaa91f10593a5bf75000501bc0183edf3699fff238ad52280a71586b309c8dd0699bb03989f18000601bc01a91ef5220bd506001a01bc01990101000001070081000bdb2aa309862087a9bcb6ab139dffa4a0cd08df8ba7e0a306b4d58c8aef02f583e2cae101dfe8d4e087759eb8cad935a58e8ad71ffcd5a0810ad49cb5ab09aaccda9708c0f6c997038e99c8dd02eafceddd01eef5deeb6ccce5a548cc95f92499ccb713e69da10aafb9ff0595f8d179000501e50184b1dd69d691239cdb2280a715919d09cdd30699bb0399f118000501e5013ac71ef5220bdb07001901e501108d010100000e2215032d010220121002110005120110000000100e1817011840081401010101010e13000b01eb01e72aaf098620a8968a8cf713b1da8687e108e88682e0cf06bb9e8282cb02f88280f5c501e1ce80c6c37696c9b79d35dbdbc7d3209db6f7e50adf92a7f709b494e59308c9d2b0930391b1ccb102edf0e5b101f0eac7b756000601eb0196c7bd24bed8b313fac2850aba8a9b059b9ef513000501eb0185b9b16ac2b523c0e72280a715a6f109d7bf0699bb039d9518000601eb01831ef5220be706001a01eb01f7010100000f020c010b0d180827012e010e08010115000616011d04020103150c1c0817012709020a0b01011213000a01c0010bf32abb098620c982d7e3c313c5b4e7eef508f180dde0fb06c1e6f7faa702fb809fa0a901e3b3acacff778edaa3e13692a984cf20be98cfc90aea889ac309bddcf08f08d2ae978f0394c9d08502f0e4dd8501f2dfb08301969587d549e0f98124e3e4af148ee6e90ac4dab705a0c59902ddbcd30186c1856baed923e4f32280a715bcc509e1ab0699bb03a0b901d8b371ad3bbf1ef5220bf30ba70aa70983038101e701a5694d372321150f0b07050301130fe1010101b6002b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1447,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 277 0xeef02050e0a1811030b06040532090a0203011300067501e90100050601e10100050601df0100053001d902160119081427020316190a0b01040e1100051401d1020902060f02600f0a300513010c0f00053901cf0100055601c70212030416020a0919040d0404033d0b0110050ec51600053501b90271072c04180d04072d0309080203010210050200000ea1021104040318111f0e0304031826020502010112050e9f300005250199020100000e95021104060114040b0d25040601180810040c06010214050e93020300000e932600050601f70100052301f3020f0404030d0a0118181304012b051001070112050df1020300000df11e00050601e50100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1447,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block5 (.nil))
      36 176 0x10c70200050601b30100050601af0100050601a70100051f01a3021702011a12060e080218300313030e0510a102030000101900056101109102010107406116010f220a0e010c05108f020300000ff9020b0d16202a0f09210e020a2500051401e5020309101a16143602070601090c050200000fd71500050601c30100050601b90100050601b10100050601a901000506019b010005060195010005060189020100000f8302010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1439,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2079 0x402012f01180f060101010b0d15100610000601e3012319140a25030218130203021001050f000c0690010cdb2b9b098614e1b9db80f509b7f7a9aefb06f5e8c980a70392d2b8baa901f1cb88a2ff7ec5e5ede139c2d19acf22c1caa9c90bc0c3b8c30a89b8868f099df4be9703ade882850389fc94dd0281f1ce8351000501d0014ee5d0f92789baaf15bed0a10ba0e6ff05cabf9914000501d0018ef38573ecb9269ddb21e89f16f89d0f000701d001bcf102000601d001c721dd210cdb06001a01d001d10101000015010318090f1813010101200c0303130516000908e0010ec502000ce52ba5098614f1e4b28dcb09bfadd0fac506fba1bbaf9903958f9afe9701f3899098c17fa9ad86df39eff1c8f122dcdddef70bc9c9f4fd0a91aebdb109a596a9a903b0ba94bb038cb28de30283bcbfbd55000501ae014fa3cfc727a8999108000901ae01cef1a703000501ae018fe3bb73ecb926bbe521e89f178aa30f000701ae01bfcf02000501ae013ff921dd210ce507001a01ae01c40100050a82010cf92bb9098609ce9aa091d9078693a08cfd039a88e085f301f685a083c50180f0bbb8db3acab2a5b5239384c9d30bdbd6edf10aa19babf509b3d9ffcd03b5deb9a703919dffef0286d2a2b14c000a01b101e5d6d503000901b101d7d5c303000501b10191c4a774e7eb26f7f921e89f17aeaf0f000701b101c58b02000601b101dd21dd200cf906001a01b101ab010100000ea502000cff2bbf098609d2d4b7f29f0789b5b1c2db039bc6e7fbb501f6f7a4e3d30181ac99ae8d3ae5c5dae323a3a9e9d50be18df8c70aa5fc80a309b887f38b03b7a9aae10392d7fbd90287cc808755000501dc01050b8c01f88fc303000901dc01daa6e503000601dc0187e1759dfd2789ff21e89f17b9990e000701dc01c6dd02000501dc0140fb21dd200cff07001a01dc01a4010200000a0b04010430182b02030c0702140714000514010102030b27180c0b0130060c0401010110000000140008049c01832bc3098609d5d0c7dda3078bcc92bbef039cc5c2c9e101f7c3a7f9870181d482d1d93af7d2d3d723ae97ff810be4ddaaab0aa991e39709bafbeadf03b8b0cbdd0393d3f8f502889d93eb4b000a01ae0184b5b703000a01ae0187d102000601ae01b4dd75c28927968321e89f17c0b50e000701ae01c7e902000601ae018f21dd200d8306001a01ae019f01000601ae01852bc5098609d78ecfd2e5078cd7c2f8b9039d84eff0f701f7e9a9c3e10181e7f7a3bf3b80d9909123b3cf89d70be6c5839d0aaadcd4d109bcb5e6c903b8f49c9b039491f7c30288c5dddd0195aae5bd45d89ea5288ac8b158000901a701dcf88703000501a70192cb9b75d48f279c8521e89f17c4830f000701a701c8af02000501a701419921dd200d8507001a01a7019d01000605c0019d2bdd09860799e088cfb103a2fd8fc6ff01fbb1bcc4990183d6eef9873beda6e5c923f4e489df0bfca1adf50abddfa68909cdedb4c103bf9fe2830399f9e6eb028cacd4b579fd83bb49000501c401aaf9e303000901c401a9bd9703000501c40194d98377acd727e49d21e89f17efab0f000701c401cef702000601c4019121dd1f0d9d06001901c4010e810101000002010201180c0c18080b02031818130203011219000707de010dfd02000da12be10986079bf6e9c8c503a3fbea95ab01fbfdbfd9cd0183fed89cd33bffb3debd23ffd29f8b0bfff0dfd90ac0f588fd09d0e1ac9503c0a782ff039af5e487028cfde8997aa1f5974e000501ae01b6c5df03000a01ae018ba302000601ae0185ff77d0e327f0a121e89f17f6c70e000801ae018301000601ae01a521dd1f0da106001a01ae01fc01020000010700810dfb02000da32be30986079d829a858f03a4bb97bcc101fca3c1a4a7018492cceeb93c88ba9af7248589a9e10c81d8b8cb0ac2bffab709d29ba7ff03c0ead3bd039bb3e2d5028da6b28b7ab4ae8557000501a701bcabdd03000901a701abf2a903000501a701959cbd77e2e927f6a321e89f17fa950f000701a701d0c902000601a701af21dd1f0da306001a01a701fa0100050581010dad2bed098607a2bb8cb48103a6f7fa80af01fde1c999e90184f69487b73cb5dac99924a09cdf8f0c8adef5850acab6b1d909d9bd939103c3bce5f3039de9dbdb028ef1a3c57b90caab4a000501a101d9a9d303000901a101aff5c703000501a101968cf378bd872894ad21e89f188c9b0f000701a101d3a702000501a10142e121dd1f0dad07001a01a101ef01000601a101b92bf9098603a9f489ebb301ffc5d2da850185edcff29b3cec81b3f524c0e79f930c95cd8ab10ad3f7dab509e298fa8d03c6d2c8e703a0ddd3af0290e4def17bff9fbf45d89ea526fc8dc74b000901a101b4dfeb03000601a10193e779a9ab28b8b921e89f18a1ef0e000701a101d6cb02000601a1019d21dd1e0db906001a01a101e301010000000dbb2bfb098603aab3b792c901ffebd4a4df018681c4c4813cf587f0af24c69ea9e90c97b4e3a30ad5c2cbef09e3d2f5f703c79699a503a19bd1fd01faaa97cb7c91d8ad4a000501980181f3c5030009019801b5c6f103000501980197aaa579bbb128bebb21e89f18a5bd0f0007019801d791020006019801a721dd1e0dbb06001a019801e1010100000dd702000dc52c8509860186e58bdcff3da2a89ed124e1b1df970ca0bb9fdd0addb9839109eaf4e18903c9e8abdb03a3d1cb8301fbe493b57cedf4d345d89ea5279ef1bb1380e5ad09faa8f305b9ca8f02dbc5ab01989adb7a95cf28dcc521e89f18b7c30da4a306e1d303d9ef01ec8b7bd543d921dd1c0dc50b9f0aa70983038101e701a5694d372321150f0b07050301130dd60102019b002f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1439,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block7 (.nil))
      28 2355 0xc8d2acd098620f8e080dce513e286b3d1a308fe82f4c7ed06cbace6c5e102ffabd1c2cf01e680cac1c978bda0f7d736e1d4e4f920ede689af0af9f7ade509cbcfbdb908e59fe0f103999abf9302f78acafb01f5c38ca558000601bc01828eff2599d79914bae1970adbddc905a89edf13000601bc01869373ecb924b38d21e89f15ebbb0e000701bc01a7c702000601bc01c11ef5220c8d06001a01bc01c5010100000fbf02000c912ad109862183d1e5bac913e8cad6bcdf0980ff84b2f106cdc3c7bef50380aaac90fb01e6cccdd6fd78e58a9ba336f3e1dded20f8d49edb0afdc6dfc909cee5a0ad08e893d8c5039aa1e08f02f886c89701f694a08960000601d0019af4eb25a5fd8d14c1c2e30adfa2fd05a9ffcb13000601d001b38f73ecb924bf9121e89f15f2d70e000701d001a8d302000601d001d51ef5220c9106001a01d001be0102000006030301030101090d1a7219030144040101121800070a9a010fb502000c972ad7098613f2b18addf90985b99c93b706d0e5d8f4d30381e8b486bd01e7bed2b78b79a0e890d5378ef5939b2188f9bedd0b82fdea9f09d3c5f4db08ecc1cc83039becd1c902f9c0c48101f78dfddf55000601b601c08dcd25b8b5fb14cbd5950ae4cb8b05acd0ed13000501b60188f6c973ecb924d19721e89f15fdc10f000701b601aaa502000501b6013cf31ef5210c9707001a01b601b401000501b601a902000c9f2adf098613ffb9d0b4f1098bb1bbe9bf06d5939ae6fb0383e5e9a39501e8d6d8e1f379f0bad7ed37b38f8583219ed5e9b50b8a9ccde709d9f1bac308f2a9bbab039dfb93c102fbb8beb901f8b0a5a754000501b6014bf1d9a525d181e314d998ad0aebd5f305b092c514000601b601d0c173ecb924e99f21e89f168bf90e000701b601acbd02000601b6019b1ef5210c9f06001a01b601a8010200000fa302000ca32ae309861485fdf3a0ad098eadcbd4c306d7a9fbe08f0384e4c3f1c101e9a2dbf7a77a98a3fbb937c59bfdf721a9c3fee10b8debffcb09dd879db708f59db2ff039f82b4bd02fcb4bbd501f981b98b5a000601b3018abf9125dda7d714dff9f90aef9ba705b1f3b113000501b30189fdbd73ecb924f5a321e89f1693950f000701b301adc902000601b301af21dd210ca306001a01b301a20100060bcf01ab2aeb0986149386b8f7a50994a5ebaacb06dbd7bdd2b70386e1f98e9901eabae2a28f7ae7f6c2d137e9b5efdf21bfa0a9b90b958ae39309e3b2e39f08fb85a2a703a190f6b502feacb68d01faa3e0d350000601b301bc8ae925f5f3bf14edbd910af6a68f05b5b58913000501b3018ad7b573ecb9258dab21e89f16a1cd0f000701b301afe102000601b301d721dd210cab06001a01b3019501000601b301af2aef09861499cadbe2e10997a1fb95cf06ddee9ecbcb0387e0d3dcc501eb86e5b7c37b8fdfe69d37fbc2e8d321ca8ebee50b98da94f709e6c8c69308fdf999fb03a29897b102ffa8b3a901faf4f4b750000501b3014cd4f0d5268299b314f49edd0af9ebc305b795f514000501b3018b84b173ecb92599af21e89f16a8e90f000701b301b0ed02000501b3013deb21dd210caf07001901b3010f8f02000601b301bd2afd098614b0b9d5daf309a1d4b2cc9d06e5bdf1f3d1038b9c90eedf01ed90f0c2b97c9b90a2e738baf08fe921f09089bf0ba5b0839509f1d4e0a909888efce103a5f1cae30382daa9cb01fd90f9d550000601b301abd58f26ad9e89158bf4a70b869eb905bda8ef13000601b301a1e373ecb925c3bd21e89f16c28b0e000701b301b4d702000601b301b121dd210cbd06001a01b301fb01000508e9010cc12b81098614b6fdf8c6af09a4d0c2b7a106e7d4d2ece5038c9aebbd8b01eddcf3d7ed7cc2f9c6b338ccfd88dd21fafe9eeb0ba8ffb4f909f4eac39d098b82f4b503a6f8ebdf0383d6a6e701fde28db951000601e101c4bafb26b9c3fd1592d5f30b89e3ed05bf89db13000501e1018ccedf73ecb925cfc121e89f16c9a70f000701e101b5e302000601e101c521dd210cc106001a01e101f501010000190301163c06030102022c0e030703010101120000001809013902021915020d020604010e2a000a078f010cc72b87098614c0e4ace7c909a98ada97e706eaf6e4a2c3038dd8f3b2cd01eecef8b7fb7cfed7bbe538e890be8b228ba3beed0baeb6bfcf09f9cb97cb098fb0e7f303a8c3dd99038590a2d101fedbeb8f51000601b601e9d3dd26cbfceb159ce8a50b8f8bfb05c1dafd13000601b601929973ecb925e1c721e89f16d4910e000801b601b501000601b601e321dd210cc706001a01b601ed010100000eeb02000cc92b89098614c486be9da709aac8e28da906ec8294df8d038e98a0d9e301eef4fa82d57d92cc8dcb38f196fac52290dac9c30bb09e98c109fb9689850990eae3dd03a987add70385cea19f01ff84b5815a000501b6014df686d326d28fe515a0998b0b90eed505c2cbb314000601b601a8d773ecb925e7c921e89f16d7df0e000701b601b7fb02000501b6013eed21dd210cc907001a01b601ea01000501b601e502000ccd2b8d098614cacae188e309adc4f1f8ad06ee98f5d8a1038f96fba88f01efc0fd98897dbab5b1973983a3f3b9229bc8deef0bb3edcaa509feabebf90993dedbb103aa8eced30386ca9ebb01ffd5c8e554000601b6018eecbf26deb5d915a6fad70b94b48905c4ac9f13000501b6018dd5d373ecb925f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001a01b601e4010200000edd02000cd32b93098614d4b195a9fd09b1ff89d8f306f1bb878dff0390d5839dd101f0b381f8977df693a6c9399eb7a8e722abedfef10bb9a4d4fb0a838cc0a709988cceef03abd9c08d0388849aa50280cfa6bb5a000601b301b485a126f0eec715b18d890b99dc9705c6fdc113000601b301998d73ecb92685d321e89f16e9e50e000701b301bad902000601b3019f21dd210cd306001a01b301dc01020000000cd52b95098614d7d3a6dfdb09b3bd91ceb506f2c6b7cac9039194b0c4e701f0d983c2f17e8a87f8af39a7bde5a122b1a589c70bbb8caded0a84d7b1e10999c6cad903ac9d90cb0388c298f30280f7f0ad0195aae5bd4ec0b89726f781c115b4bdef0b9bbef105c7edf702dbc5ab018eafcb73ecb9268bd521e89f16edb30da4a306e1d303bb9f01ec8b7bd53fa921dd210cd50b9f0aa70983038101e701a5694d372321150f0b07050301130ed9010101b600350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1439,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block8 (.nil))
      28 2364 0xbad29ed09861ef3b58f928512c59fefbe8308b6dff8bf8d06978acfea8102e7cad2eaaf01d7dffebfe97181c2a1b733af9e8f991ee992898f0aa386838508ffc4f7d9089fc1a99102ffeca7f302dfeb8ddb01e6a7b1c50196e4e1a74ce2bb9722f2c9b914f7f8ef0afbe3f106b2e8fd02feecd97fcef374fcdb66b7872292ad21e89f14be9b09a7f50699bb038da70190000601db01e11ef5230bad06001a01db01fd01000509ba0117100702010e08020f04020101012d110703011414000703ac0110f102000bb329f309861f83dfe69edb12cf86a3df9d08bb9a909fd3069aace19fdf02e988dadff101d8d2839ff771bda096e933cab1c4c71ef9b7a9910aa8bd8ddb0984a5cc8708a3ef9ccf0381b799ad02e1a589c501e7a18f9b0197b4baf94d8b8589238582a7158381b10b81c9ef06b699e30380b787018092ad75bac566ed9922a4b321e89f14c98509aceb0699bb038ef90194000501bf0138ff1ef5230bb307001a01bf01f00102000010d702000bbf29ff09861fa4b594b88712e2d38ca1d108c48ebfe0df06a0f1848b9b02ec84eacaf501dab68ce09372b4dc81cd3480d8afa31f9a81e9950ab3aba387098de6f4e308accb83cb0384ccfca102e499819901e994cac70198d3ee9d4ddc98ed23a9f483159992b50b8d95eb06bcfbaf0383cbe3018199a176b69967d9bd22c8bf21e89f14ded909b6d70699bb03929d0199000601ec01bb1ef5230bbf06001a01ec01d601020000450102180f0202020201121e0b0204040316000506a00106100110020a0f0804151601310f080210000c06a001c92a8909861fbfd1d0a2c112f2fde3aea708cbc4e7aca906a6a9f6ba8d02eec1cd8ee301dbf494d5d57398a39acb34adf8ddc51fb5959ec30abcb1dfc10995ddac8508b3eceedd03879f8ed702e6cefa9f01eadfbc810199d8d8fb4e9fe9ab23c8d2e515abcba30b96eabd06c2ccd903869d85018289d7779d9f68b3db22e6c921e89f14f0df09bef10699bb0394fb018f000601c001ed1ef5230bc906001a01c001c101000a02f801cb2a8b09861fc58ac2d1b312f69ff4e48508cd82efa1eb06a7b5a6f6d702ef80fab5f901dc9a96a0af73ac97ecb134b6ff99ff1fbacca9990abe99b8b30997a89dbf08b5a6eac70387e2df9502e78cf8ed01eb8885f30199f3a1c14eadacd123cee5df15afa3b90b98e1e706c3dcfb0386e0bf0182a09577b1ed68c5e122eccb21e89f14f4ad09c0c30699bb0395c1018f000501b80139f71ef5230bcb07001a01b801bd01000607d101cf2a8f09861fcffca7af9712fce497cfc108cffeff8cef06a9cc87efeb02efffd584a501dce699b5e373d4818ffd34c98c92f31fc5babec50ac1e8ea97099abe80b308b89ae29b0388ea809102e888f68901ebd999d76b91a2f94881e4b523db8bd313d1f8bd0aa4e9e3058d81d56e000601bc01cd9168e9ed22f8cf21e89f14fbc909c3e70699bb0396cd17000601bc018b1ef5220bcf06001a01bc01b50101000001070081000bd12a9109861fd5b599de89138086a9859f08d1bd8782b106aad7b8acb502f0bf82abbb01dd8c9b80bd73e7f5e1e334d292cfad1fcaf1c99b0ac3d0c389099c88f1ed08b9d4de850389add0cf02e8c6f4d701ec81e3c96ba3dbe7488e97ab23e19ecd13d5a9a30aa6ccbd058df28b79000501e80182e3cf68fbf322fed121e89f14ff9709c5b90699bb03979318000601e801951ef5220bd106001a01e801b101010000170a0201181827040301010901021f120b0112000000140b050309081c18140202032d090f01102c000a07cb010bd52a9509861fe0a6febbed1386cacbf0db08d4b996edb506acee99a5c902f1bddcf9e701ddd89e95f1748fdf85af34e49fc8a11fd5dfdec70ac79ff4ed099f9ed4e108bcc8d5d9038ab4f1cb02e9c2f1f301ecd2f7ad6bc8cdc348a6fd9723edc4c113dc8aef0aaa91f1058fd2f76f000601bc0190cb699fff238ad521e89f1586b309c8dd0699bb03989f17000601bc01a91ef5220bd506001a01bc01a901010000109f02000bdb2a9b09861ff0d1d5c8c31390b18091f508d8f3aecdfb06b090aadba702f2fbe4efa901decaa2f5ff74cbbcfae134ffb2fdcf1fe684fec90accd6ffc309a3ffa98f08c0f6c997038bffe38502eafceddd01edccd58360000501b90148cc95f923fffdaf13e69da10aafb9ff0592a49914000502f20183d48569d691239cdb21e89f15919d09cdd30699bb0399f101d8b371ad3ac71ef5220bdb24001a01b9019e01020000000be72aa709862091a783e1ef13a3fde8d4a908e1e7de8f8706b6d4cdc6e302f5f7f4daad01e0aeacb69b75c2f8e5c535b5d9e8ab2086cfbecd0ad7c594ef09adc0d1eb08c9d2b093038f95c5f902edf0e5b101efc090af5d000601b90196c7bd24a4ef8b13fac2850aba8a9b0597c6dd02ecf7930184daf973ecb923c0e721e89f15a6f127000701b9019d9501ec8b71ad3b831ef5220be70e001901b901108702000601b901f32ab3098620b1fcb1fb9b13b7cad196dd08eadc8dd09306bd98f0b29f02f8f484c5b101e292b5f6b776bab4d0a935ec80d38720a799fed10ae2b3aa9b09b781fac708d2ae978f0392aba8ed02f0e4dd8501f1b3cbdb56000501b90149e0f98124c9e0e7148ee6e90ac4dab7059ce9a114000501b90185e1ed73ecb923e4f321e89f15bcc50f000701b901a0b902000601b901bf1ef5220bf306001a01b901f1010005039e010bfb2abb098620c7dffbb6e313c4d396edd508f0d4ada69b06c1c6b2a4c702faf1b9e28901e3aabca19f778a8797c136909ac4ef20bcf6a9a90ae9d28de309bdadc0af08d89686b70394b9eae502f2dcd7bd01f2d5f3a357000601e50192c4d924e2accf149caa810acbe59f05a0aaf913000501e50186bbe573ecb923fcfb21e89f15cafd0f000701e501a2d102000501e5013be71ef5220bfb07001a01e501e301010000040202151c181102020101011813031701010101140000000c0b0d4f032d010c10010a28000a01c0010c872ac7098620e8b5a9d08f13d89fffb08908f9c8dce7a706c88ad5908302fdedc9cd8d01e58ec5e1bb7881c382a536c6c1afcb20ddc0e9ad0af4c0a38f09c6eee98b08e0f1edb30397cfcdd902f5d0cf9101f4c9aecf0195aae5bd4adcf69d25879eab14b0cee50ad6b5bb05a5cdbd02dbc5ab0187c2d973ecb924a18721e89f15e0d10da4a306e1d303a5f501ec8b7bd53ca31ef5220c870b9f0aa70983038101e701a5694d372321150f0b07050301130fcf010101b6002f0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1439,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0xef70200051a01ef021114620d0b023202060b03010c0f00053201ed0100050601e70100050601df0100050601db0100053b01d302110718231c0202020101012e010e070201021400064101c7020b060f27051d0602071818130202010110050ec5020300000ead1c00050601a50100052001a102080d1b390e01060e0415030804010602030112050200000e9f020100000e832100054201ff022403020601181814040b0a03111805010115030114050dfd1a00051d01fd0218052d220a0902031404170a08020101030112050dfb020300000df11e00050601e50100050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1439,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block10 (.nil))
      36 186 0x10c3020e0502010208270130260a0d09010101101400052801bf0100050601b70100050601b30100051c01ab02040401013c180237030d010502040e0502000010a10201000010891d00050601f30100050601e50100051e01d102170b012f02180f0226040f120e000624010200000fc70500050601c10100052101b7020f021805141e11043e0102060201010110050fb5020300000fab1c00050601a3010005060197020100000f91020100000efd02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1439,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xef70200051a01ef02162a0e1b03020111081d0c0d00072c01ed0100050601e70100050601df0100050601db0100053301d3026c01040524371f10080908080c0f00054101c7020e040f10063704041b140f0706010e050ec5020300000ead1a00050601a70100052201a1021202020229081e0f010119150c0403010202030114050200000e9f020100000e832300053c01ff020303041418175d14080c0c1b0b02080110050dfd1600051b01fd021001040401020a26181826070316010210050dfb020300000df11c00050601e50100050601e3020100000dd902010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1439,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block12 (.nil))
      36 219 0x10c502070a01010501180e2241060a0b020102101400054801c1021602180709056311054406010c0510bf1200051b01b90100053101b50218180207190f09103d0c0a0510b30203000010ad023a07050f20130516021b210807010e0502000010a10201000010893200050601f50100050601e50100051e01d1020b02031818700f0f010b2402090d010210050200000fc71900050601c10100052101b7021628200a140201011818030e0302010210050fb5020300000fab1c00050601a5010005060197020100000f91020100000efd02010f00450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block9 (.cons rankEight1155Head1319component_02Block11 (.cons rankEight1155Head1319component_02Block13 (.nil))))
      13 507 0x95a01120612051405012b0201011916150202010112130007520111810200075201060d031c1810080f0912280707010e0f002054018d02010000118502021811191e18171207010a0511831600052101ff0201000010f3020a0d05410716021811070c0901010101100510f10203000010d902230007039f010e039901118b02000ba729e709861ee38ab885af12bbb9bb9ce908b2a5e0dec70693e8beb4a302e68ccaf4ed01d6edf9dfdb70c5e4ac8533948ad9eb1ed8ece98d0a9dcef8af08fae4a3ab089b93b5d302fea1b6b902deb191f101e5add3ef01969587d54cb9f1a522e090cb14ecf0ad0af5fdf306afb89702fda2ab7f8bb974bef16680f52280a721e89f14b3b109a2ff0699bb038bd50193000601cf01c31ef5230ba706001a01cf018a01020000090101143257241236010a10000a01c2010bab29eb09861eedfc9ce39312c1fdde88a508b5a1f0c9cb0695ff9fadb702e78ba5c39901d7b9fcf58f70edcdcfd133a697d2df1ee3dafeb90aa19eaa9308fdfa869f089e87ada702ffa8d7b502dfad8f8d01e5fee7d30196ca98e14cd4f7f122ecb6bf14f4a0d90af9ecc706b1d8db02fea99f7fb8b574e88d66a581228cab21e89f14bacd09a6a30699bb038ce101d8b371ad38d71ef5230bab0b9f0aa70983038101e701a5694d372321150f0b07050301131181010101b8000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1433,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2321 0xee502000cd52b8f098614ccce9eecbd09aebaeb8eb306eeefb4f9bf038fbea3da9101efd8c8cfd77dc6e2ff893988f2e8a7229ef88bb10bb4fdaebb09ffa9dfe70999c6cad903aab8cacd0388c298f301ffeedffb55000601b601c0b89726e29e8707000901b601c4f28103000501b6018de3cd73aecf268bd521d69916edb30f000701b601bb9f02000601b601a921cb210cd506001a01b601e401000508db01dd02000cdb2b95098614d6afb5cff309b2f2d2c79d06f28fe79ad10390fbc697df01f0ca90c1b97e82a183e739a3f7dee922af94d2bf0bbab1c6950a8487efa9099df4be9703ac82cfe30389fc94dd0280e7fcd554000502ff014ee5d0f926f4cd8908000901d101c7c1ef03000501d1018ea6e373aecf269ddb21d69916f89d0f000701d101bcf102000601d101c721cb210cdb06001a01d101dc01020000050b0101071002182e011913050f030102020101141a000805d801cf02000ce52b9f098614e6d1b0f5cd09baa4fefba306f7c5e5d1ef0393b6ffd3e101f287b2ff877ee5b38bd939d0fff9d722ca99c9810bc3b398ab0a8bfa899709a596a9a903aed3addd038cb28de30282b281eb75b9d2a558000501ae01939bb703000901ae01cbf1d103000501ae018f96dd73b3af26bbe521d699178aa30f000701ae01bfcf02000501ae013ff921cb210ce507001a01ae01ce01000502df010cf92bb3098609c989d7e3af0782b1e2c0ab0398adf2cbe501f581f7faa30180abd79bbd3aab90afb32380a3b6850bd5b6bcd70a9bdebcf309b3d9ffcd03b3f4e9d103919dffef0285c68c974c000a01b101d0b89303000901b101d4d19503000501b10190f6d174e7eb26f7f921d69917aeaf0f000701b101c58b02000601b101dd21cb200cf906001a01b101b5010100000eaf02000cff2bb9098609cdc1bf9c990785d294e1bd0399eb9589b301f5f3bfec850180e795a09b3ac695a5f52390bffd930bdaead4b10aa0bcccb509b887f38b03b5beeee70392d7fbd90286bfa8f155000a01ae01e2e79503000901ae01d7a18303000601ae01b9e7759dfd2789ff21d69917b9990e000701ae01c6dd02000501ae0140fb21cb200cff07001a01ae01ae01000606f301832bbd098609d0bc8497b50787e7e0f7c9039ae9ac87e701f6bf9ab7f101818ee9a3af3ad898caa1239ba8acc70bdeb88eed0aa3d0d6e109bafbeadf03b6c5c7cb0393d3f8f502879091ad4b000a01c701ef86c103000a01c70180f702000601c701e6cb75c28927968321d69917c0b50e000701c701c7e902000601c7018f21cb200d8306001a01c701a90101000022010c4c060218181003010203010e14000709ca010ea702000d852bbf098609d1f9a6d5830788f2c782cf039ba8b7c78101f6e587dde70181a2d3a4f93ae19a9cb723a0dcc4a10be09eec8b0aa59adbf709bcb5e6c903b788f3fd039491f7c30287b8c5cb0194db8beb55000509b601f5969703000901aa01d9f002000607ed0191fcfd75d48f279c8521d69917c4830f000701aa01c8af02000501aa01419921cb200d8507001a01aa01a601000501aa018b02000d9d2bd709860795f490879703a19dc1bdb901faaba7a4ef018390cbb7f13bcdadf6bf23e1cee0d90bf5efcaf30ab89399ff09cdedb4c103bdb188d50399f9e6eb028b9db8b379bbf6dd4d000501aa0196bef503000901aa01a9bd9703000601aa0189d577acd727e49d21d69917efab0e000701aa01cef702000601aa019121cb1f0d9d06001a01aa018a01000501aa018702000da12bdb0986079889dc9da303a29bd8bbed01faf781f0db0183b89fbb853bdfb19aeb23ecb7908d0bf9bd85af0abba7a4ab09d0e1ac9503beb7e1b9039af5e487028beea0ef79e0d4e14d000501aa01a284d903000a01aa018ba302000601aa01b6b977d0e327f0a121d69917f6c70e000801aa018301000601aa01a521cb1f0da106001a01aa0186010200000e8502000da32bdd0986079994c2a8a903a2dae3fb8701fb9cef96d10183cc89bccf3be8b2ed8123f1eba7e70bfba3e2cd0abcf1a9c109d29ba7ff03befb8deb039bb3e2d5028c96d58d79f383e353000501a701a7e7cb03000901a701abf2a903000501a70194cceb77e2e927f6a321d69917fa950f000701a701d0c902000601a701af21cb1f0da306001901a7010e8401020000000dad2be70986079ecac0dfc703a5969db78901fcda91d49f0184af9bc4c13c95bb87ef248cf09ea90c84a5b4e30ac4e3c3af09d9bd939103c1cbebe5039de9dbdb028de0daa37aceeeed51000501a401c4d68503000901a401aff5c703000501a40195bce578bd872894ad21d699188c9b0f000701a401d3a702000501a40142e121cb1f0dad07001a01a401f9010100000ded02000db92bf3098603a890e2b2a501febda1b7e30185a697cdfd3ccbc4f4f324ada9acc50c8f8de4970ace9fe2b309e298fa8d03c4dff69103a0ddd3af028fd393d77bbd88f94d000501a401e7a7b103000901a401b4dfeb03000601a401c39179a9ab28b8b921d69918a1ef0e000701a401d6cb02000601a4019d21cb1e0db906001a01a401ec010200000deb02000dbb2bf5098603a8cfedf1bf01fee38eddd90185ba81cfc73cd4c6c78924b2ddc49f0c90f4c1b50acfe9e7c909e3d2f5f703c5a3a2c303a19bd1fd01faaa97cb7bcfb7fb45b385c326ed8aa355000901c901b5c6f103000501c90196d9c379bbb128bebb21d69918a5bd0f000701c901d79102000601c901a721cb1e0dbb06001a01c901ea01020000110a042f34010d07051503060f040e000000110101011d0c0c05130e020305111f120502122a000a02ae010dc52bff09860280a0b19ba701869d93d7b93d81cee1f724cde2bae10c99f693cb0ad7dc81b709eaf4e18903c7f480bd03a3d1cb8301fbe493b57caba38545b385c32789f8dd12f6d2fb09f580e505b9ca8f02da8bed0197c9bd7a95cf28dcc521d69918b7c3660007018c01d9ef020005018c0143d921cb1d0dc507001a018c01df010005018c010dcd2c8709863da5d5aacf24e3b399c90ca19188c30ade84968f0890fdd2ed03ca81b28502daff9bcf01c4a595b95ed19ee731c983f918fddfe90dc2bba106a7c6a903c8e98f0198a385018c94bb5cfdf528f4cd18c5fb0da4a306de8503dc8701eb8d7b93448121cb1a0dcd0b990aa70983038101e701a5694d372321150f0b07050301130dd70101018900350101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1433,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block15 (.nil))
      35 2831 0x50ab1010be72aa10986208093df81c91399d8d2cddf08dd9182d1f106b39dc699f502f4b0abc5fb01dfb6cda9fd75849ca8a3359998c0ed1ff5c1f3db0ad1eba6c909a8c1c3ad08c9d2b093038dc0c18f02edf0e5b101eec0a78957000601b90196c7bd2491c08d13fac2850aba8a9b0594e4cb02ecf7930184948f73aecf23c0e721d69915a6f127000701b9019d9502000601b901831ef5220be706001901b901109302000601b901f32aad098620a0d7d5ccfd13ad9b8094cb08e680d1c3c506b9deaadc9902f7aaf0c19701e199dd8dc175fb98b1df35cfa2adf12095fb81f70adcd3d5fd09b1fde2b108d2ae978f0390d4cbbb02f0e4dd8501f0b2e0bd56000501b90149e0f98124b69e91148ee6e90ac4dab7059a84a714000601b9019abb73aecf23e4f321d69915bcc50e000701b901a0b902000601b901bf1ef5220bf306001a01b901fd01000508f2010bfb2ab5098620b6afcfa9f513ba9cc9999308ebf5dbb9fd06be89c388b102f9a79ebdff01e2b192a59976cac0b88735f3a8f6c920abcbe0df0ae3eecaf509b8a5f78908d89686b70392e1fd8302f2dcd7bd01f1d4b1b557000601d40192c4d924cedce9149caa810acbe59f059dc48f13000501d40185f48373aecf23fcfb21d69915cafd0f000701d401a2d102000501d4013be71ef5220bfb07001a01d4010512e1011502010213320311020201022e0e0b02101100071484010fdb02000c872ac1098620d6f3c5f5a913cddef6dfff08f4e5aaabd106c4caa7cad502fca1e3b99b01e494a288dd77c1bcc1c336a9b2e3cd20cc84eefb0aeed6faa909c1e2968d08e0f1edb30395f687af02f5d0cf9101f3c6eae95b000501bc014adcf69d24f3baed14b0cee50ad6b5bb05a2e3eb14000501bc0186faaf73aecf24a18721d69915e0d10f000701bc01a5f502000601bc01a31ef5220c8706001a01bc01da01000501bc01d102000c8d2ac7098620e795c19b8313d7c08dc3b508f99d91e4bb06c7ead9ebe702fddf85f6e901e585e9fabf77fcfac6a136c4b7da8f20dca1b6890af48b928309c6c0a5cf08e59fe0f10397c08cc502f78acafb01f4c087c35a000601bc01828eff2585e9ef14bae1970adbddc905a5b3d913000601bc01bdc573aecf24b38d21d69915ebbb0e000701bc01a7c702000601bc01c11ef5220c8d06001a01bc01d001000501bc01cb02000c912acb098620f281be89bf13de80f285d908fc97d6dfd706ca80a681f302fedd9cf59d01e5d1c4c6ab78a4cec9b536d6bafebb20e789e5bd0af7d8ccbf09c9d4affb08e893d8c50398c6e5a902f886c89701f590efff5a000601b6019af4eb2592899b14c1c2e30adfa2fd05a793cd13000501b60187eaa973aecf24bf9121d69915f2d70f000701b601a8d302000601b601d51ef5220c9106001a01b601ca01000505d601c102000c972ad1098613e7e288e98f0980cfbe98c106cda0d8a38503809abfb2eb01e6c38cb88d78e08cce9336f1bff4fd20f7a6accb0afd8ce49909ceb2bfbd08ecc1cc83039a90eabf02f9c0c48101f68a8cd954000601b701c08dcd25a4b89d14cbd5950ae4cb8b05a9e3bb13000501b70188adbf73aecf24d19721d69915fdc10f000701b701aaa502000501b7013cf321cb210c9707001a01b701c001000a08bf019f2ad9098613f4e3d1edd70986c4c88ef906d1cbf0cf9d038296edafd301e7dac1cfe579afb4d4bb3795c6bdd5218cf78bb30b84a7d99109d4dad49508f2a9bbab039c9e9c8702fbb8beb901f7abddd150000501b3014bf1d9a525bcf6f514d998ad0aebd5f305ada3a314000601b301878773aecf24e99f21d699168bf90e000701b301acbd02000601b3019b21cb210c9f06001a01b301b301010000000ca32add098613fba4b6affb0989bf8d8a9506d3e1bce5a903839584ae8701e8a69c9bd179d788d7cf37a7c9e2812197dfbae70b87f593cd09d7eedec108f59db2ff039da4f4eb02fcb4bbd501f7fcc68d57000601b6018abf9125c996a114dff9f90aef9ba705af839713000501b60189b3eb73aecf24f5a321d6991693950f000701b601adc902000601b601af21cb210ca306001a01b601ad010005049f01a102000cab2ae509861488a5ffb4c3098fb49780cd06d88cd591c1038591b2aaef01e9bdd1b3a97aa6b0ddf737cbd0aad921adb099cf0b8f9088c509de96f39908fb85a2a7039fb2a6b302feacb68d01f99e978554000601b601bc8ae925e1d4f914edbd910af6a68f05b2c2ff13000601b6018db373aecf258dab21d69916a1cd0e000701b601afe102000601b601d721cb210cab06001a01b601a0010200000f9b02000caf2ae90986148ee6e3f6e70992aedbfbe906daa2a1a7cd03868fc9a9a301ea89abff957ace84e18b37ddd3cf8521b898c9830b92ddc38109e1aafdc508fdf999fb03a0b8ff9702ffa8b3a901f9eeffc15a000501b3014cd4f0d525edf4a514f49edd0af9ebc305b4a2f314000501b3018aba9773aecf2599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b3019a01000605d601bd2af7098614a5c9c3dee5099cdbcdab8b06e1edebf4f70389c999e3d901ec92a988cf7bd8eaec91389cdf8e9f21de85eef90b9faccfd309ecb1a1df09888efce103a490b5f50382daa9cb01fc89ed9350000601b601abd58f2698e1ff158bf4a70b869eb905bab2c913000501b6018bd6f573aecf25c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b60185010100000f8102000cc12afb098614ac8aa8a189099fd692a6a706e483b88b83038ac7b0e28d01ecde83d4bb7c80beefa538aee2b2cb21e8ee9ead0ba2fa8a8f09efc5ac8b098b82f4b503a5978ed90383d6a6e701fcdad5cf5a000601b701c4bafb26a581ab1592d5f30b89e3ed05bc92bd13000601b70183d973aecf25cfc121d69916c9a70e000701b701b5e302000601b701c521cb210cc106001901b7010f800102000001070081000cc72b81098614b5ebbf84bf09a48df9df9106e7a3eaac95038c84d39fdb01edcfcbc69d7cbbfcf48338c9e7a98d21f98ae5bb0ba8aea1e909f4a3bbcd098fb0e7f303a6e193ef038590a2d101fdd3f2a95c000601b601e9d3dd26b7b0ad159ce8a50b8f8bfb05bee2ab13000601b601c6ef73aecf25e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b601f701000502e901f502000cc92b83098614b98bf1a5d109a5cb9c9cdf06e8aed0b79b038cc3dedef501edf5b8ec937ccfe6f5cd38d2e8fba321febefd950baa94ff8709f5edc0e30990eae3dd03a7a4c0a10385cea19f01fdfca6c754000501b3014df686d326bdc08315a0998b0b90eed505bfd2a514000501b3018cdda173aecf25e7c921d69916d7df0f000701b301b7fb02000501b3013eed21cb210cc907001a01b301f401000502e9010ccd2b87098614bfccd5e7f509a8c5e197fb06eac49ccda7038dc1f5dda901eec193b7ff7cf7baf8e138e4ec9fcf2289a7acc90bade2b9c309f981cb8f0993dedbb103a8ab99850386ca9ebb01fecd8f8351000601b6018eecbf26c9dfaf15a6fad70b94b48905c1b29913000601b6018a8573aecf25f3cd21d69916defb0e000701b601b98702000601b6018121cb210ccd06001a01b601ef010100000ee702000cd32b8d098614c9adeccbab09acfdc8d0e506ede4ceeeb9038eff989af701efb2dba9e17db2f8fdbf38fff196912299c3f3d70bb396d19d09fddfdad109988cceef03a9f59e9b0388849aa501ffc6abdd0194db8beb4eb485a126dc8eb112f6d2fb09f580e505c4828702da8bed018dcd9b73aecf2685d321d69916e9e50da4a306de8503bad901eb8d7b933f9f21cb210cd30b990aa70983038101e701a5694d372321150f0b07050301130ee6010201b900430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1433,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 186 0xef90200050601f70100050601f10100050601e90100050601e50100050601dd0100052101d10239081d02060f0714181818100403010110050ecf1600052d01b70100050601af0100050601ab0100052101a90208050601181c14150d0e140102010c0d10050ea7020300000e8d1c0005060187020100000e850700050601fb0100050601ed0100050601eb020100000de10223011f1118080108040101012c03050801040202030116050200000dd902012700430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1433,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block17 (.nil))
      36 155 0x10cd0200050601c50100051e01c102020b1417018a040312330201010c0510bf0203000010b91900050601ad0201000010950700050601ff0100050601f10100052301dd0206020718181167060209062f020b0309010112050fdb020300000fd31e00050601cb0100050601c30100050601b50100050601af0100050601a301000506019d010005060187020100000f8302010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1433,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block16 (.nil))
      23 2076 0x1070081000b9f29d909861ebcfc97bd9112a4cac1a4d708a7f3a9a7f9068c98eb8c9d02e2d18de2d301d4e3eed4e56fbab3efbb32d4ddb2d51eb2eb9eb30a90f98a9108efd889950895abc6ab02fac8838702dcb997b901e391ced10195aae5bd4bdb9a9b22b58bf514d387930ae8bacd06aaf78f02f9ca957dee8773ecb965b8dd21e89f21d69914a4f9099cb70699bb0389bd0194000601c2019b1ef5230b9f06001a01c201ab0101000001070081119902000ba729e109861ed2d4919a8912b1cc8aa99f08ade8b39eb10690c483b8b502e4cdbbdfbb01d5fba3ecbd7089dbf5e332f8e3fbad1ec8bbfd9b0a9893ff8908f6809ded089b93b5d302fcd5b4cf02deb191f101e4b39fc901969587d54c918ac322cdcacd14e1dffb0af093e506afb89702fbd6ed7ec7cf74bef16680f52280a721d69914b3b109a2ff0699bb038bd5019c000601bb01c31ef5230ba706001a01bb01980100050ee5010bab29e509861eddc08e88c512b88ceeebc308b0e2f899cd0692d9cfcec102e5cbd2ddef01d6c6feb8a970b1aff8f7338ae79fd91ed3a4accf0a9be1b9c508f994a899089e87ada702fddc8db302dfad8f8d01e58488850196ca98e14cac82d722d9e9f914e98caf0af480b106b1d8db02fcdd997ef4b374e88d66a581228cab21d69914bacd09a6a30699bb038ce1018f000601bb01d71ef5230bab06001a01bb018f01000601bb01ad29e709861ee2f68cbfe312bbada18cd508b2a09ad79b0693e4b5d9c702e68ade9d8901d6ecebde9f70c599fac13393e8f1ef1ed8d8c4a90a9dc896e308fadeadaf089fc1a99102fe9fb9e502dfeb8ddb01e5acbca30196e4e1a74cb9bee122dff9cf14ece2c90af5f6d706b2e8fd02fda0af7f8ae574fcdb66b7872292ad21d69914be9b09a7f50699bb038da7018e000601bb01e11ef5230bad06001901bb01118b02000601bb01b329ed09861ef39887e5bd12c58eb7f08b08b6d8829085069784e7fad902e7c880dad701d7deb3d0817180d7ff9f33aeede8b11ee8f58bb70aa2fcaebd08ffbcbcf108a3ef9ccf02ffe9befb02e1a589c501e6a5d8fd0197b4baf94ce1f2ff22f2a8d114f7e5970afbd9c906b699e302fee9f17fcdfb75bac566ed9922a4b321d69914c98509aceb0699bb038ef9018e000501bc0138ff1ef5230bb307001a01bc01fd01010000000bbf29f909861f93dbfeb0f112d8d0e5b6f708bfc7d181d9069dc5ccbcfd02eac2c5d5f301d9c1c3b3c571f7d488db33e4f7d5b51f89ae99d30aade4ddf10988f8dbf508accb83cb0382fdc9a702e499819901e89892b10198d3ee9d4db2dbbb239786d5158deab30b879fad06bcfbaf0381fcf50180d4a776b69967d9bd22c8bf21d69914ded909b6d70699bb03929d01d8b371ad39bb1ef5230bbf01a2001a01bb01e30101000010cf02000bc92a8309861faee9f6c58712e8f2e0dcd108c6f9fdb5df06a2fbcaf49b02ecfdff91f501dafee5f19372dae690cd3491fff0a31fa4b390950ab6e6b0870990eaf5e308b3eceedd0385cea7a102e6cefa9f01e9e297c76aa0ff8947dccbd323b5d58313c7e68b0a9fc1d50587d5a502e5d7dd0181c4a173aecf22e6c921d69914f0df018c000701bb0194fb02000601bb01ed1ef5220bc906001a01bb01ce01000501bb01cb02000bcb2a8509861fb49ff4fca512ec9392fde308c8b79ff3ad06a486b0ffa102edbd8ad18f01dba4d3978972eed09297349b81c2b91fa9e7a7ef0ab8cd8da50992b4faf908b5a6eac7038691d3d302e78cf8ed01ea8acbe56ab3ae8b47e8fec923bbe4d913cb96f10aa1a4af0588c59f02e695c70181dad373aecf22eccb21d69914f4ad0186000701bb0195c102000501bb0139f71ef5220bcb07001a01bb01ca010005038a01c302000bcf2a8909861fbf8bf1eae112f2d3f7c08708cbb1e4eec906a69bfd95ad02eebba1cfc301dbf0ade2f57396a495ab34ad84e6e51fb4cfd7a30abc9ac7e10995c985a508b89ae29b038798acb702e888f68901eadbb4a16ad88c8f4881e4b523c8848513d1f8bd0aa4e9e3058aa59302e7919b018287b773aecf22f8cf21d69914fbc90186000701cf0196cd02000601cf018b1ef5220bcf06001a01cf01c201020000080518182a1e1404110204020c12000704b80110bf02000bd12a8b09861fc4c1f0a1ff12f5f4a9e19908ccef87ac9706a7a6e3a0b302eefaad8edd01dc969b88eb73aa8e96f534b686b8fb1fba83eefd0abe81a4ff0997938abb08b9d4de850387dbd8e902e8c6f4d701eb83e8bf6aeabb91488e97ab23ce93db13d5a9a30aa6ccbd058b958d02e7cf8501829de973aecf22fed121d69914ff970187000701bc01979302000601bc01951ef5220bd106001a01bc01be01000501bc01b702000bd52a8f09861fcfaded90bb12fcb58ea3bd08cfe9cca7b306a9bcafb6bf02eff8c48d9101dce1f5d4d773d1e29a8934c889dda71fc4ec9eb10ac1cedfbb099aa794e708bcc8d5d90388e2b1cd02e9c2f1f301ebd4d0fb5a000601bc01a6fd9723dab38713dc8aef0aaa91f1058cf58102e8cad90182cacd73aecf238ad521d6991586b327000701bc01989f02000601bc01a91ef5220bd506001a01bc01b60102000010ab02000bdb2a9509861fdfcfe8b695138696a586f308d4a1b3e09d06acdce1d7d102f1b5e6cadf01ddd3bdc6b9748da09ee734e38ed3e91fd588e5bf0ac782f795099f85a4a908c0f6c997038aacb6e302eafceddd01eccdedd50194db8beb48cc95f923ece28913e69da10aafb9ff058fc4ef02ea849701838de373aecf239cdb21d69915919d0da4a306de850399f101eb8d71ad3ac71ef5220bdb0b990aa70983038101e701a5694d372321150f0b070503011310aa010201bf002b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1433,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xef90200050601f70100050601f10100050601e90100050601e70100050601df0100051d01d102100719480f140a01020311050c050ecf1200052d01b70100050601b10100050601ab0100052101a9020f041e0107360406010c2103070a060210050ea7020300000e8d1c0005060189020100000e850700050601fb0100050601ed0100050601eb020100000de1020904010101181810130605011907010d0c1012050200000dd902012300430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1433,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block20 (.nil))
      36 179 0x10cd0200050601c50100052301c102180a08061701181003020101010b25021601120510bf1800052901b90100050601ad02010000109702080d031811061214040501012d0102100504120510950203000010812400050601f10100051f01dd021903450e020202051a18020610010e050fdb020300000fd31a00050601cd0100050601c30100050601b50100050601af0100050601a301000506019d010005060189020100000f8302010900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block19 (.cons rankEight1155Head1319component_02Block18 (.cons rankEight1155Head1319component_02Block21 (.nil))))
      17 97 0x11af021f10191701121b031816021602010e0511ad02031700094401930100064401053201810100050601e7010024440111ad02000506019b01000506019102010000118d0700050601ff0100050601e50201000010d1020109001f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2595 0xef702000ccd2b83098614b8a3a3d28109a59bd682af06e88be19bab038cb3f280e501edebf7cda37ccae9a8bd38d0c792b321fd918b850ba9db83d709f5badff30993dedbb103a793cad10386ca9ebb01fdf2939755000601b6018eecbf26bbfb9307000901b601bfb69503000501b6018cd7d17385b325f3cd21ca9516de0e000815d701b98702000601b6018121bf210ccd06001a01b601f601000507af01ef02000cd32b89098614c280fc8c9f09a9d1f2cbb106ebaafed9b5038df0d0eebb01eedd96f5bd7d86928ce338ebc2b4ad228da7ec9b0baf8da48909fa9796ed09988cceef03a8dd87cf0388849aa501feeb84c954000601b301b485a126cea3cd07000a01b301858b02000601b3019acf7385b32685d321ca9516e9e50e000701b301bad902000601b3019f21bf210cd306001a01b301ee01000507aa010cd52b8b098614c5a099caa909ab8ed1b98706ecb5b398e3038eafc5e8ad01ef82f6d89b7d99f583c538f4c0eaab2292da8ccd0bb0f3aeef09fbe0d3eb0999c6cad903a9a09bf90388c298f301ff93aaaf51000504c6014ec0b89726d4b18b08000901b201c2f4dd03000601b201b0f97385b3268bd521ca9516edb30e000701b201bb9f02000601b201a921bf210cd506001a01b201eb01000507a5010cdb2b91098614cefdf284c709afc4ee828906efd4d0d6ed038feca4d68301eff49680b57dd59de7eb398fbc8ca522a2f0ede30bb6a5cfa10a80bd8ae5099df4be9703aae9d8f70389fc94dd02808c9be174b48ccf55000508c801e6d9c503000901e401c5c3d303000501e4018df3f77385b3269ddb21ca9516f89d0f000701e401bcf102000601e401c721bf210cdb06001a01e401e30101000003011b0f0603185a1c1a18070e01010210000000110b0301024a15010211041b0c040306102a00050101060dbb010000000ce52b9b098614df9a85baf909b6f4c8a6b706f588d793d30392a6edb7bd01f1b0f4ee8b7eb88cb9d539bcb49a9b22bdec8fdd0bbfa4859f0a88acbbdb09a596a9a903adb9bec9038cb28de30281d5d8df758fd6f158000501b001859cfb03000901b001c9f1ed03000501b0018ee3c973b3af26bbe521ca95178aa30f000701b001bfcf02000501b0013ff921bf210ce507001a01b001d501000506e401bd02000cf92baf098609c5d3fcef9306fff0e48d9f03979bfefab101f4aab2c9b77ffde9dda93a96a4b68722f3e2d3d10bd1a0f19b0a988b9dc709b3d9ffcd03b2d989ed03919dffef0284e8d2db4e000a01b101c2a3e703000901b101d2cea103000501b10190c2ed74e7eb26f7f921ca9517aeaf0f000701b101c58b02000601b101dd21bf200cf906001a01b101bc01000506de01b502000cff2bb5098609ca8a99b89507839081cba90398d8dde88701f59bd1f1d10180b992c1cf3ab19fd8812383f9b4e70bd6d391cd0a9ce7d4c109b887f38b03b4a2c6eb0392d7fbd90285e1c48d4f000a01ae01d4cca103000901ae01d59d9703000601ae0185eb759dfd2789ff21ca9517b9990e000701ae01c6dd02000501ae0140fb21bf200cff07001a01ae01b401000606d701832bb9098609cd83d793c10785a4eaca850399d6c7dbeb01f5e791b78d0180e0d8af933ac39cc3fd238eddf5cb0bda9fa7990a9ffacebd09bafbeadf03b5a8efbf0393d3f8f50286b28fd94b000a01ae01e0e79d03000901ae01d6fcbb03000601ae01b2bf75c28927968321ca9517c0b50e000701ae01c7e902000601ae018f21bf200d8306001a01ae01af01000601ae01852bbb098609cec0b681970786af9f89b3039a95bcd5dd01f68cf199eb0180f4bba5f53acc9af9fb23949095fd0bdc85b1ff0aa1c48bbb09bcb5e6c903b5ec83e9039491f7c30286dab5bf0194a5fadf459a9fd727e6f4db58000901a701d7ec8d03000501a70191c8e975d48f279c8521ca9517c4830f000701a701c8af02000501a701419921bf200d8507001a01a701ad0100060989019d2bd309860793ac9581db03a088b88cb501f9d1eebad30182e1deb78d3bb88881e323d4eb9ad50bf1ceb3c70ab4b5e7a309cdedb4c103bc91f7e10399f9e6eb028abdfb877990c3c949000501aa0188ed8103000901aa01a9bd9703000501aa0193d4e177acd727e49d21ca9517efab0f000701aa01cef702000601aa019121bf1f0d9d06001a01aa0191010100000e8d02000da12bd709860795c0fe80b703a186a2809901fa9dae808f018389a4a4d13bca84eddf23dfcfdbb90bf59ac9930ab7c8e19f09d0e1ac9503bd98a0b5039af5e487028b8ec6d379b594bd53000501aa0194aed503000a01aa018ba302000601aa0181b577d0e327f0a121ca9517f6c70e000801aa018301000601aa01a521bf1f0da106001a01aa018c010200000e8b02000da32bd909860796cbb2bfe503a1c596fa8b01fac38de2ed01839d879bb33bd383a3dd23e581fbeb0bf780d3f90ab9929e9d09d29ba7ff03bddbb4df039bb3e2d5028bb6ecb979c7bcf753000501a7019a8fbf03000901a701abf2a903000501a7019497df77e2e927f6a321ca9517fa950f000701a701d0c902000601a701af21bf1f0da306001901a7010e8a02000603f301ad2be30986079bffb8fccb03a3ffdfdbc501fbffecd0c30183fff5ed9d3bfffbb1d323fffd9de50bffff89f70ac181cf9309d9bd939103c0ab9ab1039de9dbdb028d80a9b77aa3879949000501a401b6f3d103000901a401aff5c703000501a4019587b178bd872894ad21ca95188c9b0f000701a401d3a702000501a40142e121bf1f0dad07001a01a401ff010100000df302000db92bef098603a6f99db6f101fde2aba0f70184f6c7b5e93cb5f1f5c724a0aae0910c8ae3cadb0acababd8709e298fa8d03c3be94ad03a0ddd3af028ef28c9b7b90f9f54d000501a801d9b8cd03000901a801b4dfeb03000601a8018dad79a9ab28b8b921ca9518a1ef0e000701a801d6cb02000601a8019d21bf1e0db906001a01a801f201020000010700810df102000dbb2bf1098603a7b892b0e301fe888b83d501858aaaaccb3cbef0abc524a5dd80c30c8cc9d5c10acc83fa8509e3d2f5f703c481a8d703a19bd1fd01faaa97cb7ba3a2af510005019b01df99b7030009019b01b5c6f1030005019b0196a3d779bbb128bebb21ca9518a5bd0f0007019b01d791020006019b01a721bf1e0dbb06001a019b01f001020000000dc52bfb098601ffc4e9f1ab0185ed98feb53cebe8b9bb24c0d8a2bd0c95c88bbf0ad3f3aafb09eaf4e18903c6d18ea903a3d1cb8301fbe493b57bfeecd1459a9fd726fbfdc912eff1af09f1bbb105b9ca8f02d99099019793a97a95cf28dcc521ca9518b7c36c0007019201d9ef02000501920143d921bf1d0dc507001a019201e50100050192010dcd2c8309860186bca4d9bd3d8fe291b324d6a1a4850c9ce0b6d70ada999ef3088e89db9903c8dddfd102da839eb301c3df84b55eafb6eb31b7a8f518f4e9a50dbdd0fd06a5a5e503c7c5f30197ecd1018c94bb5cfdf528f4cd18c5fb0da4a306dbd103dc8701eab97ae7448121bf1b0dcd0b950aa70983038101e701a5694d372321150f0b07050301130ddd0101018f003d0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block23 (.nil))
      26 2296 0x180101240c1813052b0c01070402020f000509b401102b071718041503160c0205020401011011000a07d3010bfb2ab1098620aae4dccc8113b3a2eae0e708e8e1a4f1e906bbe0f8f5cd02f8a0b6fba301e1e0a0fd9576a091a38b35e087ed8520a084db830ae081c98109b4f69bc508d89686b70391d2899702f2dcd7bd01f0fe85c157000601bc0192c4d924c1d2a5149caa810acbe59f059bd4f313000501bc0185c4977385b323fcfb21ca9515cafd0f000701bc01a2d102000501bc013be71ef5220bfb07001a01bc01f7010100000fe302000c872abd098620cb9d83b8e513c6de9bd5a308f1cdde83ed06c29fb3f1e102fb99f4d6cf01e3c2dfcdc97796e2ebd73695feb0f920c0b29daf0aeae689e509beaf89b908e0f1edb30394e5839302f5d0cf9101f2efe8a560000501bc014adcf69d24e6a39914b0cee50ad6b5bb05a0f2df14000501bc0186ca937385b324a18721ca9515e0d10f000701bc01a5f502000601bc01a31ef5220c8706001a01bc01e201000507df01d902000c8d2ac3098620dbb996ef9713d0bbf48fc108f683faccef06c5bed1afeb02fcd6d3c4a501e4b3fef5e377d28bcffd36b0f9d2f320d0c8fec50af098aa9709c38bc0b308e59fe0f10396aec09102f78acafb01f3e8d9d75a000601bd01828eff24f8cbd314bae1970adbddc905a3c1d513000601bd018d917385b324b38d21ca9515ebbb0e000701bd01a7c702000601bd01c11ef5220c8d06001a01bd01d8010203000801bd01912ac7098620e6a1a3e8e313d6faaf8bd508f8fdb8a89b06c7d3baaec702fdd4bdb88901e4ffbebb9f77f9d1bdc136c2f6beef20dbadbfa90af3e4bfe309c69ebaaf08e893d8c50397b4e8e502f886c89701f4b9a5a356000601bd019af4eb2584e6cf14c1c2e30adfa2fd05a5a0f913000601bd01b9e57385b324bf9121ca9515f2d70e000701bd01a8d302000601bd01d521bf220c9106001a01bd01d10101000001070081000c972acd098620f6bdb79f9513e0d887c5f308fdb3d4f19d06caf2d7ecd102ff919ca5df01e5f0dde3b978b4faa1e736ddf1e0e920ebc4a0bf0af996e09509cafaf1a908ecc1cc830398fea5e302f9c0c48101f5b296d561000601db01c08dcd25978f8914cbd5950ae4cb8b05a7efef13000501db0187fce37385b324d19721ca9515fdc10f000701db01aaa502000501db013cf321bf220c9707001a01db01c7010100000444070d0b1a18060b0403010c00000008040203020101530c01095643370e24000b069f019f2ad5098613edd4fdbe9b0983a6d0a7f506cf9ca9ea8903818cf08da701e787dceeb1798485fcef3781ebb8e121818da2870b80af8bad09d1a0e5a108f2a9bbab039b8af78b02fbb8beb901f6d3aded50000501ce014bf1d9a525afc58114d998ad0aebd5f305abaeb714000501ce0188d68b7385b324e99f21ca95168bf90f000701ce01acbd02000601ce019b21bf210c9f06001a01ce01bb0101000015020c010a04041e2a040119181601021016000704d2010fb502000ca32ad9098613f493b8baaf0986a08e83a106d1b192e8e503828ada818b01e7d39cb3ed79abcbeab33793e8a4dd218bf1e2eb0b83fba0f909d4b3df9d08f59db2ff039c919fdf02fcb4bbd501f7a3f9b955000601b6018abf9125bbdffd14dff9f90aef9ba705ad8ddb13000601b60182df7385b324f5a321ca951693950e000701b601adc902000601b601af21bf210ca306001a01b601b401000501b601a902000cab2ae10986148190aeb2d7098c9389b9f906d5dae4e69d038486ade8d301e8ea9bbee579fad7c5bb37b7e1fcd521a1bae4b30b8b93cc9109dad9d39508fb85a2a7039e9df18702feacb68d01f8c590d154000601b601bc8ae925d495f514edbd910af6a68f05b0cca313000501b60189dc877385b3258dab21ca9516a1cd0f000701b601afe102000601b601d721bf210cab06001a01b601a8010200000fa302000caf2ae509861487cee9aeeb098f8cc795a506d7efcde4f903858497dcb701e9b5db84a17aa29db2ff37c9dee8d121ac9fa5970b8edfe1dd09ddeccd9108fdf999fb039fa499db02ffa8b3a901f995dc9d5a000501e5014cd4f0d525e0b0f114f49edd0af9ebc305b2abc714000501e5018a88db7385b32599af21ca9516a8e90f000701e501b0ed02000501e5013deb21bf210caf07001a01e501a201020000050104300201021854210201210c03061216000516011a09191206180b0a010106131317030201011213000a05d6010cbd2af30986149ea9b7e1b10999b5df94ff06dfb8bda0bb0388bccab1d501ebbdf9b7b37bacd1f2ad3888d3e2c321d1ff87f50b9baaada709e8eef88309888efce103a2faa8810382daa9cb01fbafe4e751000601b301abd58f268b8fa3158bf4a70b869eb905b8b98513000601b301a5817385b325c3bd21ca9516c28b0e000701b301b4d702000601b301b121bf210cbd06001a01b3018d010005049c010cc12af7098614a4e7f2ddc5099caf9cf0ab06e1cda69f970389bab4a5b901ec89b8fcef7bd497dff1389ad0cebf21dce3c8d90b9ef6c2f309ec81f1ff098b82f4b503a480d0d50383d6a6e701fc80b0b351000601b601c4bafb2697aa9f1592d5f30b89e3ed05ba98a913000501b6018bd1d57385b325cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001901b6010f87010100000eff02000cc72afd098614aec5cb97e309a0e5b9b9ad06e4ecc3dda1038af793938f01ecfad8a5897c8fc0c49738b5cbf0b921ecfaa9ef0ba4a8e3a509f0dea8f9098fb0e7f303a5ca8dd3038590a2d101fcf9a1e55b000601b301e9d3dd26a9d2d907000901b301bce79f03000601b30194d37385b325e1c721ca9516d4910e000801b301b501000601b301e321bf210cc706001a01b301fe01020000000cc92aff098614b1e4e8d5ed09a2a298a78306e5f6f89ccf038bb6888d8101eda0b887e77ca3a3baf938becaa6b721f2accaa10ba68eee8b09f2a7e5f70990eae3dd03a68da1fd0385cea19f01fda1c7cb0194a5fadf4df686d326afe09712eff1af09f1bbb105bdd6f102d99099018caafd7385b325e7c921ca9516d7df0da4a306dbd103b7fb01eab97ae73eed21bf210cc90b950aa70983038101e701a5694d372321150f0b07050301130efb010101b600310101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block24 (.nil))
      26 2197 0x605f601ab29e109861ed2c2d9cc9112b1c1cfadd708ade3d2cef90690c0c58f9d02e4cbf0efd301d5faaa8fe570899c94bb32f8c6fdd51ec8aacbb30a988e999108f5fb9495089e87ada702fcd3dc8702dfad8f8d01e4b29dd10196ca98e14c90df9b22cdb6f514e1d4930af08dcd06b1d8db02fbd5957ec78774e88d66a581228cab21ca9514bacd09a6a30699bb038ce1018e000601be01d71ef5230bab06001a01be019901010000119502000bad29e309861ed7f6e088f712b4e0ecebe108afa0b1bccf0691caf9cecb02e58ae5e9c501d6a089f2c3709cff8b9d3381c5b3d31ecddcebe50a99f4a3f708f7c4d193089fc1a99102fd96f0b102dfeb8ddb01e4dac3b70196e4e1a74c9e96bd22d3c4b314e5a9850af2839b06b2e8fd02fc98937eddb174fcdb66b7872292ad21ca9514be9b09a7f50699bb038da70198000601be01e11ef5230bad06001a01be01940100050e8f018702000bb329e909861ee892f3bfa912bebec5a5ff08b3d6ce85d10694ea978cd502e6c7c4d79b01d791a99add70d8a7efc3339cc0d5cd1eddf3ccfb0a9fa6c4a908fca1888d08a3ef9ccf02fee0adaf02e1a589c501e5d3b4e90197b4baf94cc6bca322e5eced14f0a7db0af7e48506b699e302fde18d7fa0af75bac566ed9922a4b321ca9514c98509aceb0699bb038ef901d8b371ad38ff1ef5230bb3019e001901bb0111860102000010ed02000bbf29f509861f88cb9aac8d12d1f9f69abb08bcc38797d5069ba8d288e902e9c182b2c701d8f3e7eb9171cef9b88f33d2b799c11efea18fa70aaa8b858d0985d9f68108accb83cb0381f3a7ab02e499819901e7c597cd699fb9a3479ecd85238abde113b6f28d0a96d4930581bfd702e3a2cb0180a6ab7385b322c8bf21ca9514ded9018d000701bc01929d02000601bc01bb1ef5220bbf06001a01bc01ec010203000706b6010bc929ff09861fa3cfbadc8b12e29689d0ed08c3f2e1bc8306a0dcd8c5cf02ebfbcb948101dab0c6d8e772b1e889f933ffafa7b71f999cb1a10ab389bb8b098dc9a6f708b3eceedd0384c38cfd02e6cefa9f01e98ed4cb69fb83c547dccbd323a9819713c7e68b0a9fc1d50585edf102e5d7dd018195fd7385b322e6c921ca9514f0df0183000701de0194fb02000601de01ed1ef5220bc906001a01de01d7010100002119021301310306101a07120c0000000a34140412062b13060301010c22000b06bf01cb2a8109861fa983c198f112e5b5a78ef708c5afc0a9d906a1e78d84fd02ecbac08df301dad6a6bbc572c5cb80db3488adddb51f9eced1d30ab4efc5f1098f92e3f508b5a6eac7038586a1a702e78cf8ed01e9b6fab16a8dabff47e8fec923af8ed513cb96f10aa1a4af0586ddc302e695c70181aca77385b322eccb21ca9514f4ad0182000701b80195c102000501b80139f71ef5220bcb07001a01b801d301000601b801cf2a8509861fb3ebce92bd12ebf3e28b8b08c8a8fe858506a3fbf683d902edb8aa81d701dba1e6818172ed90ee9f349aaac9b11fa9b392b70ab8bbdbbd0992a5ddf108b89ae29b03868cc9fb02e888f68901ea87c5fd6ab1fcf34881e4b523bba9d113d1f8bd0aa4e9e30588bce702e7919b0181d8fb7385b322f8cf21ca9514fbc90182000701b80196cd02000601b8018b1ef5220bcf06001a01b801cb01000508ad010bd12a8709861fb99fd4cfa312ef92ffc99508c9e5dcf2db06a586aac38702edf79efbc901dbc7c5e3df7380f3e58134a3a8ffaf1faee5b2e90abaa1e6a30993ef9aef08b9d4de850386cfdea502e8c6f4d701eaafebe36ac4a5ad488e97ab23c1b78f13d5a9a30aa6ccbd0589acb902e7cf850181efa57385b322fed121ca9514ff970183000701eb01979302000601eb01951ef5220bd106001a01eb01c70101000022010116021418040f020202023102110516000501fb0118081a022d030a0c022f011305010e0f000701e901010700810000000bd52a8b09861fc487e1c8ef12f5d1bac5a908ccdf9ace8706a79b93c1e302eef588efad01dc9385a99b73a8b9d2c534b5a5ebab1fb9c9f3cd0abdedfbef09978294eb08bcc8d5d90387d686f902e9c2f1f301eb80b7af5e000601e501a6fd9723cdd28b13dc8aef0aaa91f1058b8bdd02e8cad901829bf97385b3238ad521ca951586b327000701e501989f02000601e501a91ef5220bd506001a01e501bf010100000a0d1916042d0201211112050c000000060c1c0514043027060204090702010101011228000b03a501db2a9109861fd4a3f4ffa112ffaf92ffc708d195b7978906aabab0ffed02f0b1e7dd8301dd84a4d1b573e3e2b6eb34d0a18da51fc9e0d4e30ac3a09ca1099bdecbe508c0f6c99703899fc3f702eafceddd01ebf9a8e156000501bc0148cc95f923dffac513e69da10aafb9ff058ddad302ea84970182def77385b3239cdb21ca9515919d28000701bc0199f101eab971ad3ac71ef5220bdb0e001a01bc01b301010000109d02000be72a9d09861ff4dc9bec851392eac3f48308da81f0a98d06b0f8ebfc8102f3aba5b8af01dee6e3a1e974dab3ffb7358697d1991fea8e978f0ace84dd8509a597b9d908c9d2b093038cb2bdf302edf0e5b101edeb8bc560000601e90196c7bd2484cbb913fac2850aba8a9b0592f8bf13000501e90183e4f37385b323c0e721ca9515a6f10f000701e9019d9502000601e901831ef5220be706001a01e9019c0102000011070101180a3d011813040d010204030102120000001602180e0a08101701062a0213020101102c000a01c0010bf32aa90986209594c2d8e913a6a5f4e8bf08e2eea9bb9106b7b7a6f89502f6a4e393db01e0c9a1f29d75d185c88335bc8e958d208abbd9bb0ad8e99de909aed0a7cd08d2ae978f038fc5b7ef02f0e4dd8501efdceea90194a5fadf49e0f98124a99cad148ee6e90ac4dab7059896ab02d990990184eaef7385b323e4f321ca9515bcc50da4a306dbd103a0b901eab97ae73bbf1ef5220bf30b950aa70983038101e701a5694d372321150f0b07050301131085010101b6002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 142 0xf810200050601fd0100050601f90100050601ef0100050601ed0100050601e50100052201d702020202190611012b010201012a0609030104060214050200000ebd1d00050601b70100050601b10100050601af01000506019301000506018f01000506018d020100000e810700050601f30100050601f10100050601e7020100000ddf02010900430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block26 (.nil))
      36 258 0x10d5020101110e11016c1d01052f020c010b011300062401cd0100050601c90100053601c1020f04061701082f10011818020c0306021200061801b50215030e0a171814022d060506060401031200056a01109f02010000108702100d3303012e0101180b06070903010a01011b00061a01f9020a100101181206111e010b0d160906090102121500053001e50100050601db0100050601d30100050601c90100053701bd026c3c18070a02050b0308021703150101101300053b01b702070a0205121c023016020e150c020e050fb5020300000fab1a00050601a5020100000f8f02184203020101180a0407060113020e050200000f8902011f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1429,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xf810200050601ff0100050601f90100050601f10100050601ed0100050601e50100052001d7020b06290a010318183009030503010101010112050200000ebf1b00050601b70100050601b10100050601af01000506019301000506018f01000506018d020100000e810700050601f50100051f01f30218181c080c100401010129011f010e050df1020300000de7020100000ddf02012200430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1429,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block28 (.nil))
      36 302 0x10d502150202031f1118182d030907010105021300062401cd0100050601c90100053601c1021f010f07241b0406012e0206030c01031200061801b502141002080f011716010119210701071100061e01109f0201000010890212030318160a021b0a012c0402070f01101a00051c01f902151f070b05190d0301040101011818090c010102141700055601e50100050601db0100056b01d50220131d0711070a05121f010c0c010e050fd31400051b01cb0206281a18150306081b0413040201010110050fc91600053101bd0232080226170118180603070502020e1100054101b7024702040d02010201191802090505030110050fb5020300000fab1c00050601a5020100000f8f02200c0c0711250402021b180906020501010112050200000f8902012300450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block25 (.cons rankEight1155Head1319component_02Block27 (.nil)))
      18 655 0x11c702030203020119090d761605011602120c06010b01140502000011b71e00050601a501000506019b0100050601970201000011890700050601ef0201000010d9020109001001011004f20117020203220d012b05180e05040e07010103120000000502110717040e0604171915030f09011027000a04bb010b9929cf09861ea1ee9fa8fb1294a8c5fefd08a0c0fcf3f30686e2ecd4ff02e095d4a6d101d3a6cc97976ed7a1e7c932a7d597e71e97e6a7f10a87f7b7fb08e7e5efa70890fdd2ed02f7f7a58d02daff9bcf01e1c7c9bb0194db8beb4b97ede92296bdc714c0d8910adeeb8f06a7c6a902f6faa77cfe8d73aecf6582cb21d69921ca95149a8f0997c10699bb0387eb018f000501bb0137fd1ef5230b9907001a01bb01c301010000000b9f29d509861eb28ab2dfad129e869eb99b08a4f799bcf5068a828a938902e1d2b394a701d497ebbfb16f92cacbef32c2d0b9e11ea7fd89870a8da9d8ad08ecc2a6a10895abc6ab02f9c0e28b02dcb997b901e2c0baed0195aae5bd4bc093cf22a8e68114cbd6e70ae4cbf906aaf78f02f8c3a17dc18b73ecb965b8dd21e89f21ca9514a4f9099cb70699bb0389bd0195000601be019b1ef5230b9f06001a01be01b50101000011a302000ba729dd09861ec7daccd2c512ab8394b1c308aaea94f3cd068eabdc90c102e3ce86fbef01d5aeeacaa96fe1d6a6f732e6ca91d91ebdc68acf0a94c283c508f2e89a99089b93b5d302fbcdb3b302deb191f101e3e1d28501969587d54bf5f0d722c19bf914daaaaf0aeca2b106afb89702facf997e9ab374bef16680f52280a721ca9514b3b109a2ff0699bb038bd501d8b371ad38c31ef5230ba70b950aa70983038101e701a5694d372321150f0b070503011311a2010201c1000f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2421 0xcd32b87098614beaac3ecd909a7fc87c8d706ea8e96cef3038da9ad989d01eeb2b4dbab7cefded4b538e1ab83bb228799e8bd0bad88cdbf09f8b2f4fb09988cceef03a890fca90388849aa501febdb0ff52000505c9014eb485a126c7ae9b08000a01b50186cd02000601b50181a972f0e52685d321c49316e9e50e000701b501bad902000601b5019f21b9210cd306001a01b501f101000505c901ef02000cd52b89098614c1c996f99f09a9b8c4ceb106eb98b2a8b5038de896efbb01eed88ddcbd7d83be85e338eaa7ebad228ccb8d9b0baeeeaf8909f9fc8ded0999c6cad903a8d484cf0388c298f301fee5cfc973e8afe758000501b501cdbacd03000901b501c1f68b03000601b50197cf72f0e5268bd521c49316edb30e000701b501bb9f02000601b501a921b9210cd506001a01b501ee01000508a401e702000cdb2b8f098614cba5909ef109adedfbdfbf06eeb785b4fb038fa4d3f59501efc998dff37dbedc99ed39859ea383229cdefbb50bb49fd3e709fed7d8c3099df4be9703aa9d9dc10389fc94dd01ffdeaba7749f9fa958000501b201dfdfe303000901b201c4c4c503000501b2018ddac172f0e5269ddb21c49316f89d0f000701b201bcf102000601b201c721b9210cdb06001a01b201e60100050490010ce52b99098614dbbeafddcf09b59cacfc8106f3ea8ff4c50391dee4a9ab01f185d5e5cd7ea1b990d339b28eaabd22b7d5b38b0bbd9cbbd90a86c5d4fd09a596a9a903acecc6ff038cb28de30281a7c49974fad99755000506e701fe9ddd03000901ad01c8f1fb03000501ad018ec9ff73b3af26bbe521c493178aa30f000701ad01bfcf02000501ad013ff921b9210ce507001a01ad01d9010005088e010cf92bad098609c3f98fb58506fed0a4f3d90396d38591d701f3fecff1817fe6f2fe9f3a8beeb9b122edc2a2b70bcf968bbd0a96a1cdf109b3d9ffcd03b28b99fb03919dffef0284b9f5fd4b000a01b101bb99d103000901b101d1cce703000601b101a8fb74e7eb26f7f921c49317aeaf0e000701b101c58b02000601b101dd21b9200cf906001a01b101bf01000502df01b902000cff2bb3098609c8aec6c6930781eef8809f03988fc297b101f4efdaf4b70180a29192a93aa6e4f18722fdd690d10bd4c7b09b0a9afd98c709b887f38b03b3d4b2ed0392d7fbd90285b2d1db4f000a01ae01cdbee703000901ae01d49ba103000501ae0190ebed759dfd2789ff21c49317b9990f000701ae01c6dd02000501ae0140fb21b9200cff07001a01ae01b8010006048901832bb7098609cba7c0d1c7078483afb3a303998d95c5ed01f5bb8cf6db0180c9cff5853ab8dec0eb2388b8da8d0bd892f3af0a9e8fcaab09bafbeadf03b4dac3b90393d3f8f50286838eef4b000a01b101d9d7cb03000901b101d5fa9d03000601b10198b975c28927968321c49317c0b50e000701b101c7e902000601b1018f21b9200d8306001a01b101b301000505a901b102000d852bb9098609cce3fdd7a107858dcb8ce50399cbff9d8b01f5e0e5f7ed0180ddafa6b33ac1dba8dd238de9feeb0bd9f8d4f90a9fd8e39d09bcb5e6c903b59dcbdf039491f7c30286abadb901948bb299458dece127dfe3fd5c000901aa01d6e9db03000501aa0191aedf75d48f279c8521c49317c4830f000701aa01c8af02000501aa01419921b9200d8507001a01aa01b0010200000e9502000d9d2bd1098607928897befd039fbdf3b3f301f9a59285c50182caa7f6db3badb587b523ceb9b7d30befbde7f10ab2c78df509cdedb4c103bbc2afa70399f9e6eb028a8e9cb178fae9ff53000501a70182848703000901a701a9bd9703000601a701baa777acd727e49d21c49317efab0e000701a701cef702000601a7019121b91f0d9d06001a01a7019401000603f801a12bd5098607949ccef28103a0bbc6e2af01f9f0c487e90182f1e6d9b73bbfaed79923d99c818f0bf389ab850ab5d9bfd909d0e1ac9503bcc8bff3039af5e487028aded9c5799fb4ab49000501a7018dc3d303000a01a7018ba302000601a701e6f377d0e327f0a121c49317f6c70e000801a7018301000601a701a521b91f0da106001a01a7018f01000603f201a32bd709860795a6eacbc303a0fab0b9cd01fa969d88fb018385c68ae53bc8abbf8b23decda5ed0bf4ef8ccf0ab7a2d8cb09d29ba7ff03bd8bc899039bb3e2d5028b86f88f79b1d9c149000501aa0193a3b903000901aa01abf2a903000501aa0193fd9977e2e927f6a321c49317fa950f000701aa01d0c902000601aa01af21b91f0da306001a01aa018d010100000e8302000dad2be10986079ad9f58b8d03a3b4c0ede301fbd2da8ed50183e8a381cb3bf59bc6c523f9c3ddc30bfdebf4c10abf90d58509d9bd939103bfdaf1d7039de9dbdb028cd091817a8d93af53000501a101b082b703000901a101aff5c703000501a10194ecd778bd872894ad21c493188c9b0f000701a101d3a702000501a10142e121b91f0dad07001901a1010e8201020000000db92bed098603a6adbaf99701fdb4f095c10184dedfa9df3cab88b5f12499ebb9f70c88cebdfd0ac8c7eab109e298fa8d03c2eda3bb03a0ddd3af028ec1c8bd7afaf2b34b000501a101d2c19b03000901a101b4dfeb03000501a10195f2bb79a9ab28b8b921c49318a1ef0f000701a101d6cb02000601a1019d21b91e0db906001a01a101f501010000000dbb2bef098603a6eca4d0b501fddac996d30184f2bedb8d3cb4859de3249f9cded50c8ab49fc70aca9183a309e3d2f5f703c3b0abe103a19bd1fd028ee9e7877b8d97c94a0005019e01d8a181030009019e01b5c6f1030006019e0188e179bbb128bebb21c49318a5bd0e0007019e01d791020006019e01a721b91e0dbb06001a019e01f3010100000de902000dc52bf9098601ff97869cad0185d59bd1f33ce0f5a59d24ba9396ab0c93b187b90ad1feffdd09eaf4e18903c5ffd59f03a3d1cb8301fbe493b57be8d1b7458dece126f4ffff12ecc0c909efd8d705b9ca8f02d8d2af0196f89f7a95cf28dcc521c49318b7c36f0007019501d9ef02000501950143d921b91d0dc507001a019501e8010005019501e102000dcd2c8109860186a49997ab3d84e8c4e524cfd8a9a30c9ac88de10ad8a3e3a5088ccfdfaf03c88bf6b702d9c59fe501c3bbfbf35e9ec2ed31aebbb318f0ae830dbb9beb06a495c303c6f4a50197d1b7018c94bb5cfdf528f4cd18c5fb0da4a306dab703dc8701ea8f7ad1448121b91b0dcd0b930aa70983038101e701a5694d372321150f0b07050301130de0010200000ddb022d070c10100a019d0005010101100e010104070101030116050dd9020311003d0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block31 (.nil))
      34 2557 0x108b02000bf32aa70986208fb2f99edf13a2ebaf92b908e1a595b6f706b6a3e5869302f5e1dcbcfd01e0a184a4cb75bbfc939535b2c488db2084dc859d0ad6f481df09acf9ca9b08d2ae978f038efdee8902f0e4dd8501efb1f59f5b000501b90149e0f98124a2dbbb148ee6e90ac4dab705979fad14000501b90184d38972f0e523e4f321c49315bcc50f000701b901a0b902000601b901bf1ef5220bf306001901b901108a02000504b1010bfb2aaf098620a4ffa39d8713afe5fbc4d108e79789cddf06baccd3ec9b02f7dd8399f501e1b7e8a993768af9d8cd35d6b7a8a3209aa198950ade8b888709b39eade308d89686b703918a8fa102f2dcd7bd01f0d2efc757000601bc0192c4d924bb8d83149caa810acbe59f059adda513000501bc0185aca172f0e523fcfb21c49315cafd0f000701bc01a2d102000501bc013be71ef5220bfb07001a01bc01fb01000505ee01e702000c872abb098620c5b1e29ac313c39dee8ff508f081f7effb06c189fa85a702fad5fda5a901e399feafff7781b680e1368ca497cf20bac8f4c90ae8edd1c309bcd5c38f08e0f1edb303949cc18502f5d0cf9101f2c4a7835a000501bc014adcf69d24dfd7af14b0cee50ad6b5bb059ffa9914000601bc01b28572f0e524a18721c49315e0d10e000701bc01a5f502000601bc01a31ef5220c8706001a01bc01e601000505e801dd02000c8d2ac1098620d5cb81d9a113ccf9e7b5c708f4b7af818906c4a8cd91ed02fc92baab8301e48b89b3b577bcd494eb36a79acfa520cadce2e30aee9ef6a109c1b18de508e59fe0f10395e5d9f702f78acafb01f3bd82e15a000601b901828eff24f1fcc514bae1970adbddc905a2c8d313000501b90186f4f772f0e524b38d21c49315ebbb0f000701b901a7c702000601b901c121b9220c8d06001a01b901dc010006079801912ac5098620e0b196d8b513d3b78dced308f7b0a98cbd06c6bd84c4f102fd908dd9bf01e4d6bbb5d977e492f7c736b9949f8920d5bfac9f0af1eab9b509c4c3bfc908e893d8c50396ebeac302f886c89701f48dbff556000601bd019af4eb24fe95a914c1c2e30adfa2fd05a4a7cf13000601bd01a1c372f0e524bf9121c49315f2d70e000701bd01a8d302000601bd01d521b9220c9106001a01bd01d50101000001070081000c972acb098620f0cab6979313dd9386f4a508fbe5e09dcb06c9dbd7d1b702fecccadf9901e5c7c6b98f789fb18bd136d48ad6df20e5d39ab90af79bde9309c99f8a9f08ecc1cc830398b583b502f9c0c48101f5869bd361000601b601c08dcd2590babf14cbd5950ae4cb8b05a6f68913000501b60187e4b572f0e524d19721c49315fdc10f000701b601aaa502000501b6013cf321b9220c9707001a01b601cb01000505d501bf02000c9f2ad3098613ea8dd3a6bd0981d7d4b4b306ce84c6b7bf0380c7f1bc9101e6deaabdd778eeaed18936f7fdf6a720fb98adb10afeb2e4bb09cfc3ede708f2a9bbab039ac1a4cd02fbb8beb901f6a795fb54000501b6014bf1d9a525a8ec8714d998ad0aebd5f305aab48114000601b601bdcd72f0e524e99f21c493168bf90e000701b601acbd02000601b6019b21b9210c9f06001a01b601be01000501b601b902000ca32ad7098613f0caf9bfc90984d0cebfe706d098fdeac30381c5c4eacd01e7a9dcbffb7995edb3e53789f7c68b2185faf6ed0b81fea7cf09d2d69fcb08f59db2ff039bc7b59902fcb4bbd501f6f7d38f54000601b6018abf9125b584eb14dff9f90aef9ba705ac92fd13000501b60188ea9972f0e524f5a321c4931693950f000701b601adc902000601b601af21b9210ca306001a01b601b8010200000fad02000cab2adf098613fdc5c5f1e1098ac2c2d6cf06d4c1ecd0cb0383c0ebc7c501e8c0c0c4c379e4eaf99d37adeae5d3219bc089e50b8995adf709d8fb839308fb85a2a7039dd3d6b102feacb68d01f898cdb75a000601b301bc8ae925cdb6b314edbd910af6a68f05afd0f513000601b301c3b172f0e5258dab21c49316a1cd0e000701b301afe102000601b301d721b9210cab06001a01b301ac010006068001af2ae30986148482ec8aed098dbbbce28306d6d6a483cf0384bebef68101e98bf2c6e77a8ca9dbf937bfe4b5b721a6a2d3a10b8ce0f18b09dc8db4f708fdf999fb039ed9e6fd02ffa8b3a901f8e98acb50000501b6014cd4f0d525d9cf9714f49edd0af9ebc305b1aff114000501b60189effd72f0e52599af21c49316a8e90f000701b601b0ed02000501b6013deb21b9210caf07001a01b601a50100050397019102000cbd2af10986149ad9b1e2d70997e2e889f906de9de5f69d0387f6a2d8d301eb93e1cee57b96c5b5bb37fece8cd521cbfbd4b30b99a99c9109e78de39509888efce103a2afa1870382daa9cb01fb82e0d154000601e101abd58f2684a5f5158bf4a70b869eb905b7bca313000601e1018c8772f0e525c3bd21c49316c28b0e000701e101b4d702000601e101b121b9210cbd06001a01e1019001020000050301020201010306082272120b01300c050602140000000718301302030a0b0e080e100c2a000b04c801c12af5098614a196d7fbe3099adbe295ad06e0b29da9a10388f3f6878f01ebdf93d1897bbe8498973890c7dcb921d6de9def0b9cf4dfa509eaa094f9098b82f4b503a3b5b1d30383d6a6e701fbd39de550000601b601c4bafb2690bed907000901b601b99b9f03000601b601b8d372f0e525cfc121c49316c9a70e000701b601b5e302000601b601c521b9210cc106001a01b6018b010100000f8302000cc72afb098614aaf2d1a1b5099f9199a6bb06e3d0f0b5e7038ab0b38ce901ecd09ed4bf7bf9a2aca138abbe948f21e6f28c890ba2a6848309eefbdfcf098fb0e7f303a4fecac5038590a2d101fccbf9c35a000601b301e9d3dd26a2e3ef07000901b301bbe9d903000501b3018bfbc572f0e525e1c721c49316d4910f000801b301b501000601b301e321b9210cc706001901b3010f8201020000000cc92afd098614ae91a4adfb09a0cdd6ac9506e4db8c8fa9038aef9ce48701ecf5f7d5d17c8d81ddcf38b4bafc8121eca3b0e70ba48be5cd09f0c4f8c10990eae3dd03a5c1d2eb0385cea19f01fcf4988d58000501df014df686d326a8f0a108000901df01bcd99703000601df0191eb72f0e525e7c921c49316d7df0e000701df01b7fb02000501df013eed21b9210cc907001a01df01ff0101000006183f04052705030904010a01010e00000001012d056c120d050a0e15050a0804011028000a01ba010ccd2b81098614b4cecac78709a3c6d0b7c906e6efc3c2ad038becf092c301edc1a9d7f57cb4c0c0ab38c6b4cbe521f785faa30ba7d7a8e109f3d7aaa50993dedbb103a6c7e3b70386ca9ebb01fdc4d5a101948bb2994e8eecbf26b5898512ecc0c909efd8d705beb89302d8d2af018cbeb772f0e525f3cd21c49316defb0da4a306dab703b98701ea8f7ad13f8121b9210ccd0b930aa70983038101e701a5694d372321150f0b07050301130ef9010101b0003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block32 (.nil))
      28 2470 0x107008111c902000b9929cd09861e9cb8a0f1dd12918893ddeb089f83dab6a50685d886c9f902dfd6c8e7b701d380def1a16ec3b7e5ff329ed3c5d11e92b290970a8690dadd08e69bea910890fdd2ed02f7b3f8db02daff9bcf01e19f959d0194db8beb4b8ab1df2290adf114bd81f70adcf4e906a7c6a902f6b7917ce7db73aecf6582cb21d69921c493149a8f0997c10699bb0387eb0197000501be0137fd1ef5230b9907001a01be01c80102000011bb02000b9f29d309861eacd1c0b0bb129ae48d83bd08a3b991c7b30688f6d9d6bf02e19385ed9101d3f1e9f4d76efed5fa8932b9c9fda71ea2c5feb10a8bc1ffbb08eaf7b4e70895abc6ab02f8fd91cd02dcb997b901e297f0fb0195aae5bd4bb2d0a922a2d38714c7fed10ae2d4cf06aaf78f02f7ffe77daacd73ecb965b8dd21e89f21c49314a4f9099cb70699bb0389bd0198000601bb019b1ef5230b9f06001a01bb01ba01000512b3010ba729db09861ec29deaaee312a7ded9b5d508a9ab85de9b068d9fc8bcc702e38eacca8901d588cdf99f6fcdd3bfc132ddbd9cef1eb88b91a90a92d985e308f19c98af089b93b5d302fb89b2e502deb191f101e3b8eba301969587d54be8a3e122bb84cf14d6cfc90aeaa9d706afb89702fa8baf7e83e574bef16680f52280a721c49314b3b109a2ff0699bb038bd5018f000601d901c31ef5230ba706001a01d901a7010100000c09030e370311020203180e0703130102010101141a000b04df01ab29df09861ecd83ffadf712ae9bffcee108aca3ffe9cf068fb3ffefcb02e48bfff8c501d5d3fffbc36ff592a29d32efb6ecd31ec2eddae50a96a4c8f708f4aeca93089e87ada702fc8fc3b102dfad8f8d01e489a8b70196ca98e14c838dbd22c79db314ddf8850aee949b06b1d8db02fb91937eb0b174e88d66a581228cab21c49314bacd09a6a30699bb038ce1018e000601bf01d71ef5230bab06001a01bf019d01000a06a801ad29e109861ed2b789edc112b1bad2dba708ade0bcefa90690be9bc98d02e4cae9cfe301d5f9d8fcd57088f1d3cb32f8b3d4c51ec89effc30a988aaac108f5f7e385089fc1a99102fcd2cbd702dfeb8ddb01e4b1c7810196e4e1a74c90c2ab22cda9e514e1cca30af089bd06b2e8fd02fbd4857ec6d774fcdb66b7872292ad21c49314be9b09a7f50699bb038da7018e000601bb01e11ef5230bad06001a01bb019901000607e101b329e709861ee2d0a9ac9f12bb96cc80f908b295f480b70693dceed5d302e687a6d5bd01d6eae4808b70c48fe7d53393aa8c9b1ed8b2eddd0a9dbbcf9f08fad3addb08a3ef9ccf02fe9be4c902e1a589c501e5aaa2df0197b4baf94cb8e0f522dfcefb14ecc8fd0af5e9a306b699e302fd9cdb7f89c975bac566ed9922a4b321c49314c98509aceb0699bb038ef901d8b371ad38ff1ef5230bb3019a001901e201118b010100000a0508170217012e0101181302050f040103120000000f12021c241d310d0d0226000c01cc01bf29f309861f8382e8a9db12cecebecc9d08bb80e2a2d3069a9a94eedf02e980a0e0f101d8ccfa86f771bacc8fe933c996fbc71ef8daca910aa89e98db09848ac38708accb83cb0381ae96ad02e499819901e79bda9b698ccbf5479ecd85238499a713b6f28d0a96d4930580cce102e3a2cb01808fad72f0e522c8bf21c49314ded90182000701cc01929d02000601cc01bb1ef5220bbf06001a01cc01f1010100001e2829030b360e0302010a10000a0ab6010bc929fd09861f9e829ce7cd12dee7de8afb08c2af93bf95069fcd9faea902ebbab1958701da89b78cd1729da986cf33f68783811f93d181e70ab19b80cd098bf8bfc108b3eceedd0383fdbfeb02e6cefa9f01e8e4f38d69e885e347dccbd323a2d7a113c7e68b0a9fc1d50584fa9702e5d7dd0180feeb72f0e522e6c921c49314f0df0183000701bc0194fb02000601bc01ed1ef5220bc906001a01bc01db01000a01bc01cb29ff09861fa3b5a7a79712e286b197c108c3ebd0c4ef06a0d7bb87eb02ebf99aeca501daaf908de372b188b7fd33ff83eaf31f9982a6c50ab380e297098dc1d8b308b5a6eac70384c0c89102e78cf8ed01e98d91d769faaaf947e8fec923a8e3d313cb96f10aa1a4af0585e9d502e695c70181959172f0e522eccb21c49314f4ad0182000701bc0195c102000501bc0139f71ef5220bcb07001a01bc01d70101000001070081000bcf2a8309861fae9bbca6ab12e8c3d7b0cd08c6e4cad0a306a2ebf2baef02ecf6ee9ae101dafac2908772d8c79ad93490fdbad71fa3e4f0810ab6cca5ab0990d48a9708b89ae29b0385c6d8dd02e888f68901e9ddceeb6a9ef5a54881e4b523b4fcb713d1f8bd0aa4e9e30587c8d102e7919b0181c1dd72f0e522f8cf21c49314fbc9018d000701b90196cd02000601b9018b1ef5220bcf06001a01b901cf01000601b901d12a8509861fb3cec6e5f512ebe2aabd9308c8a187d5fd06a3f68e94b102edb5d7f1ff01dba09b919972eca6cc873499faa2c91fa99694df0ab8b286f509929da38908b9d4de85038689e18302e8c6f4d701ea85edb556000601b9018e97ab23bb88e913d5a9a30aa6ccbd0588b88f02e7cf850181d88372f0e522fed121c49314ff9727000701b901979302000601b901951ef5220bd106001a01b901cb01000601b901d52a8909861fbeb4dbe58912f29fd0d69f08cb9a81e1b106a68ac5c7b502eeb3aba0bb01dbebcd93bd7393e5aee334abf3f2ad1fb3f8de9b0abbfdca890995afd4ed08bcc8d5d903878ff1cf02e9c2f1f301ead6aac956000601b901a6fd9723c7a1cd13dc8aef0aaa91f1058a978b02e8cad9018284cf72f0e5238ad521c4931586b327000701b901989f02000601b901a91ef5220bd506001a01b901c301010000000bdb2a8f09861fcecdfba3e712fbfbc9fbf108cfcfb8f2bf06a9a998d3fb02efefe8a69501dcdcd896f373cf83c2ed34c6eaaa831fc48cccb50ac1aeeee7099a8b9fc308c0f6c9970388d98ac102eafceddd01ebcf86a75d000501d40148cc95f923d9c6e313e69da10aafb9ff058ce5c502ea84970182c7c172f0e5239cdb21c49315919d28000701d40199f101ea8f71ad3ac71ef5220bdb0e001a01d401b7010100003e0a2f010e16050301010101110730011016000701c10110a102000be72a9b09861fef80baa1a3138fb3bcc79508d8baa794db06afe6beed8702f2e8e2b1c901debeee9ddf74c5bfeb8134fcd799af1fe4b4a8e90acc91b8a309a3c2b4ef08c9d2b093038bebbca502edf0e5b101edc0bde301948bb2994996c7bd23fe918f13fac2850aba8a9b059282b902d8d2af0183cda572f0e523c0e721c49315a6f10da4a306dab7039d9501ea8f7ad13b831ef5220be70b930aa70983038101e701a5694d372321150f0b070503011310a0010201ba00310101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 146 0xf810200052601fb021d05010b0e240c09060202010101010118040d070d08030118050200000ef32100050601f10100050601e90100050601db0100050601c10100050601b90100050601b50100050601b301000506019701000506019101000506018f020100000e850700050601f70100050601f50100050601eb0100050601e3020100000ddb02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block34 (.nil))
      37 145 0x10d10200050601cd0100050601c50100050601b90201000010a30205010111051a20090202440403010e0510a102030000108d2000050601fd0100050601e90100050601df0100050601d70100050601cd0100050601c10100050601bb0100050601ad0100050601a7010005060193020100000f8d0243081106170b0c0515020a050200000f8502011b00470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1427,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 140 0xf810200052001fd02150407084d0406012207060109010501080112050200000ef31b00050601f10100050601e90100050601db0100050601c10100050601bb0100050601b50100050601b301000506019701000506019101000506018f020100000e850700050601f70100050601f50100050601eb0100050601e3020100000ddd02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1427,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block36 (.nil))
      37 193 0x10d3020702020201010118580206400844110b1801120510d11900052b01cf0100050601c7010005060105600110a302040716130403302d0108060408010e0510a102030000108d1b00050601ff0100050601e90100050601df0100050601d90100052301cf020a0301010101191701602d0314040e031f0112050fcd020300000fc11e00050601bb0100050601af0100050601a9010005060193020100000f8d0206141829040335080301020203010e050200000f8502011f00470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block33 (.cons rankEight1155Head1319component_02Block35 (.nil)))
      20 342 0x11d50200050601cb0100050601bd0100050601a90100052101a10222270202021a011206080601020202041005119f02030000119b02010000118d0201000010f3021a1202041106012d020108100e0f1301100502000010df0204030102260c150401a61703010c0510dd0203000010db0201012a010519130201010d0c0f1e0301100510d902036f001c01010801c40111d302000b9529c909861e91d28bf2c9128acaedc4df089c8ae0aaf10683c3cf96f502ded8f5b8fb01d2b5aceefd6e9bf983a3328cd9f5ed1e87cfc6db0a82c597c908e389b8ad088e89db9902f6ade88f02da839eb301e0ced8890194a5fadf4aefc8832284958d14b5d9bb0ad98aa506a5a5e502f5b1ad7cbb8f7385b364debf21ca9521c4931492f309949d0699bb0386df01d8b371ad37e91ef5230b950b930aa70983038101e701a5694d372321150f0b070503011311d2010201bc00070101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block39 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block22 (.cons rankEight1155Head1319component_02Block14 (.cons hcut01 (.cons rankEight1155Head1319component_02Block4 (.cons rankEight1155Head1319component_02Block3 (.cons rankEight1155Head1319component_02Block6 (.cons rankEight1155Head1319component_02Block30 (.cons rankEight1155Head1319component_02Block29 (.nil)))))))))
      19 192 0x11c702160302071014061817211207070103020102120502000011b91c00050601a501000506019b0100050601970201000011890700050601ef0100055a01db021a0717010a0b14030301181817020e0510d91400180191010d4a01f3020b0e01020a2006110715032807011207100510f1020318000b35016d0404031807100118150101011205011811070114150011310110f10200050601ed0201000010e102290708100e0918011701260901090f01100510df02031e001d0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2161 0x50bad01e102000ce52b95098614d48784a2fb09b1ebf6a79506f1ad81b6a90390ced28d8701f0af97d4d17df492becf399dc2cb8122aba7f9e70bb98da8cd0a82f887c109a596a9a903abd2d7eb038cb28de30280cb9b8d74d0dde358000509f401f09fa103000901b001c6f202000607a0018e96eb73b3af26bbe521b88f178aa30f000701b001bfcf02000501b0013ff921ad210ce507001a01b001e001000501b001c702000cf92ba9098609c0c3b4c0e906fc8fa6c0cd0395c191c0a301f3a78ac0957fb985c08b39f782c08522e181c0830bcb80c0810a92ceaec509b3d9ffcd03b0efba9703919dffef0283dcbcc14e000a01b001ad85a503000901b001cfc9f303000501b0018ff59774e7eb26f7f921b88f17aeaf0f000701b001c58b02000601b001dd21ad200cf906001a01b001c601000505f001bf02000cff2baf098609c4f7a0e28f06fface4ea8b0396fd8af68501f497ecfa837ff48eb3dd3a91efa39322f18fc8a50bd0afedb70a97a8a0d309b887f38b03b2b88af10392d7fbd90284d4ecf74e000a01ae01bfa3f303000901ae01d297b503000601ae01b7f1759dfd2789ff21b88f17b9990e000701ae01c6dd02000501ae0140fb21ad200cff07001a01ae01be0100050f8a010d832bb3098609c7ef93cdd30781c0b985df0397fab199f101f4e383f5f701809bbf80e93aa3e2bac722fbeea3910bd3fa8bdb0a9ab9c28709bafbeadf03b3bdebad0393d3f8f50285a58d9b4c000a01e201cbb8a703000901e201d3f5e103000601e201e4ad75c28927968321b88f17c0b50e000701e201c7e902000601e2018f21ad200d8306001a01e201b9010100001504092a02180b0803010130050c0201010412000000030201011301051701051373032b0715010101011430000b078c01852bb5098609c9ab8d83b50782caa393c90398b984abe701f588cfb3f10180af97a7af3aacdc86a123819dd0c70bd5df9aed0a9c8292e109bcb5e6c903b480dbcb039491f7c30285cd9dad0193d6a18d44f586f527d1c2c158000901b001d4e4f703000501b00190facb75d48f279c8521b88f17c4830f000701b001c8af02000501b001419921ad200d8507001a01b001b7010100000e9b02000d9d2bcd098609dafabe88cd078fc09cb9c1039ea8ea82ef01f8cbd99ba901829bbaf5f73b988f92d923c1d5f1cf0beb9cd0c50aaee9db9909cdedb4c103baa39eb30399f9e6eb0289aedf8578cfb6eb59000501aa01f4b29303000901aa01a9bd9703000601aa0185b377acd727e49d21b88f17efab0e000701aa01cef702000601aa019121ad200d9d06001a01aa019a01000501aa019702000da12bd109860791d3f0d595039fa690a6db01f996f0979d0182c2ebc3833baa82aa8d23ccb4ccbb0beee6eee90ab1fafccd09d0e1ac9503bba8feef039af5e4870289feffa978f3f48744f586f525ffedcf55000a01aa018ba302000601aa01b1ef77d0e327f0a121b88f17f6c70e000801aa018301000601aa01a521ad1f0da106001a01aa0196010200000e9502000da32bd309860792dddae2ff039fe4e3b8d101f9bcbbd5970182d6c3e9c93bb2fbf5e723d1e3f9f10bf0cbfdfb0ab3c3cda709d29ba7ff03bbebef8d039bb3e2d5028aa78fbb798692d553000501ae0185cbad03000901ae01abf2a903000501ae0193c88d77e2e927f6a321b88f17fa950f000701ae01d0c902000601ae01af21ad1f0da306001a01ae019401000501ae010700810e8902000dad2bdd098607988eeda89103a29e83929f01faf8b58af90183b8fdaaa73bdfdbf0a923ecd0dcff0bf9c5c9d50abbaee0e909d9bd939103bebaa0a3039de9dbdb028befe09579e1abdb51000501d301a2a08303000901d301aff5c703000501d30194b7a378bd872894ad21b88f188c9b0f000701d301d3a702000501d30142e121ad1f0dad07001901d3010e8801020000010501040410395a12070401230d050d050212000000080b03160601281f132f07010c29000a06a3010db92be90986079ec9e9fb8d03a595f5fde301fcd9f9fed50184af8f91cb3c95b5b6c5248cecedc30c84a4a4c10ac4e2c58509e298fa8d03c1cbc1d703a0ddd3af028de0c1817acee3af4a000501a101c4d2b703000901a101b4dfeb03000601a101bcd779a9ab28b8b921b88f18a1ef0e000701a101d6cb02000601a1019d21ad1f0db906001a01a101fb01010000000dbb2beb098603a5d4c98fd901fcffc5bccf0184c2e7b8913c9eaf829f24929c9af90c8689b3d30ac6ab95df09e3d2f5f703c28eb1f503a19bd1fd028e88d1937ae181fd4a000501a401cab09503000901a401b5c6f103000501a40195d2f579bbb128bebb21b88f18a5bd0f000701a401d79102000601a401a721ad1e0dbb06001a01a401f9010100000def02000dc52bf5098603a88de8e9a701febbbef2b10185a5a0f8ef3ccb8efce124ad88fe870c8f82ffad0ace96a9a109eaf4e18903c4dce38b03a3d1cb8301fbe493b57bbc9b8344f586f526e784eb12e5defd09ec93a305b9ca8f02d7d6db0196c28b7a95cf28dcc521b88f18b7c3750007019b01d9ef020005019b0143d921ad1e0dc507001a019b01ee010005019b01e702000dcd2bfd098601ffd1ecea990185f48293873ceef5abc924c2c6b3df0c9697bbf50ad4b8ec89290006019501c6e8a483040006019501c2f5eaef040009019501e7b7bf030009019501c5d18901979b83018c94bb5cfdf528f4cd18c5fb140007019501dc870200060195018121ad1c0dcd06001a019501e6010200000de102000dd32c8309860186af8b86d93d89e28ed724d2d4bc810c9bc6e9ab0ad992de970889dbe7db03c8b0f4dd02d8c9a2c901b5a689d95dfcdaf1319ce0af18f2b0a10db6b1c706a1f4ff03c799970197dddd018cd2a55cfdf52986d318d0e50da4a306d88303ddd901e9bb7aa5449f21ad1b0dd30b8f0aa70983038101e701a5694d372321150f0b07050301130de00102019800330101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block40 (.nil))
      31 2371 0xc912ac1098620d4d0fcb7d913ccb0cad4cf08f4968ad58106c49098f1c502fc87ae9cab01e484b5aacd77b995ebd336a5cfdfbd20c9e3868b0aedf6acd909c18dc9fd08e893d8c50395d9edff02f886c89701f3b5f59958000601e4019af4eb24f0f2dd14c1c2e30adfa2fd05a2b4fb13000501e40186f0ff72c7c924bf9121b88f15f2d70f000701e401a8d302000601e401d521ad220c9106001a01e401dd010100001e062e1d0305043d0308010101010e000000050603010433018a0219060d0517020e27000b11c801972ac7098620e4e4b4878f13d68985d18908f8c9f6f6a706c7add79b8302fdc3a7d28d01e4f597e4bb77f49edfa536c0bcc2cb20d9f18ead0af3a5da8f09c5e7bc8b08ecc1cc830397a2bed902f9c0c48101f4aea5cf56000601b601c08dcd258391ab14cbd5950ae4cb8b05a582bd13000501b60187b3d972c7c924d19721b88f15fdc10f000701b601aaa502000501b6013cf321ad220c9707001a01b601d301000505d601c702000c9f2acf098613e2fefef78108feb9dccdaf06cbd4ffd2ab02ffbdf499e501e68bc5dca378c2fff9bd36e4a2f1b320efaec4850afaba96d709cc89fef308f2a9bbab0399adffd102fbb8beb901f5cee69754000501b6014bf1d9a5259bba9314d998ad0aebd5f305a8bf9514000601b6018cd172c7c924e99f21b88f168bf90e000701b601acbd02000601b6019b21ad210c9f06001a01b601c601000505d601c102000ca32ad3098613e9b9fbc9fd0981b1cfb8f306cde8d3edff0380bb9abdd101e6d6dcd89778eab0c6c936f69688e720fa8d9ef10afe84b4fb09cf9ba0a708f59db2ff039ab3e08d02fcb4bbd501f69f86bb54000601b7018abf9125a7cec714dff9f90aef9ba705aa9dc113000501b70188b98d72c7c924f5a321b88f1693950f000701b701adc902000601b701af21ad210ca306001a01b701c001000a05d601ab2adb098613f6aff4eff50987a1b58ffb06d28ffca5a70382b5e785a901e7ed8acfff79b991e0e13799fcb7cf218fcad4c90b8598f1c309d5bde38f08fb85a2a7039cbfa18502feacb68d01f7bfc78350000601b301bc8ae925bff7af14edbd910af6a68f05adda9913000601b301928572c7c9258dab21b88f16a1cd0e000701b301afe102000601b301d721ad210cab06001a01b301b30100050d9e010caf2adf098613fceaf1c2f1098a99a7fbbf06d4a3d0c0fb0383b38da99501e8b8a1cbf379e0c2aded37abefcf83219aa9afb50b88e38fe709d8cf84c308fdf999fb039dc581c102ffa8b3a901f88fe7a751000501b6014cd4f0d525cc8be314f49edd0af9ebc305afb8c514000501b60189bec172c7c92599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad210caf07001a01b601ad01000504a3019902000cbd2aed09861493b9a5e5a30994bcf9f3ed06dbe8b7a1e10386e9d3a6cf01eabfb1fdc97aeaacbbd737eac2e0f921bff4edaf0b95a6f9e509e3cbb9b909888efce103a19993930382daa9cb01faa8d8a554000601b601abd58f25f6d39907000901b601b5c2df03000501b6018ada9372c7c925c3bd21b88f16c28b0f000701b601b4d702000601b601b121ad210cbd06001a01b60198010200000f9302000cc12af109861499f4a2b89f0997b4ecdfb106ddfc8bbdb50387e6f9cabb01eb8ac8f9bd7b91dd88e337fcb5f8ad21cad3c89b0b98f1988909e6dcdaed098b82f4b503a29ef3cf0383d6a6e701faf8f8c95a000601b701c4bafb2682e7cd07000901b701b7a18b03000601b70186cf72c7c925cfc121b88f16c9a70e000701b701b5e302000601b701c521ad210cc106001a01b701920102000001070081000cc72af7098614a3ccddb4d9099be8d980d706e199c9e6f30389a2f3809d01ebfbabb3ab7bcce5fcb53897a2dbbb21dae1d0bd0b9ea0c5bf09ebb6ccfb098fb0e7f303a3e7c4a9038590a2d101fbf1a8ff5b000601b601e9d3dd2695869b07000901b601b9eecd03000601b601c9a972c7c925e1c721b88f16d4910e000801b601b501000601b601e321ad210cc706001a01b60189010100000f8702000cc92af9098614a6ea9bde97099da4d2b6b906e2a3b3f4dd0389e1c6929301eca0f6f1a57be0bea2fb38a09ca79521e090fdf30ba085d4d109ecff9dd50990eae3dd03a4aab4c70385cea19f01fc99b9910193d6a18d4df686d3269b90b567000901b201badde303000501b2018bdfc772c7c925e7c921b88f16d7df0f000701b201b7fb02000501b2013eed21ad210cc907001a01b2018601000602fd01cd2afd098614ada598b19309a09cc5a1fd06e4b78890b1038adeecb5ff01ecec8ded997c87eef08738b28fbec921eaefd8df0ba3cff2f509f090bf890993dedbb103a5b095830386ca9ebb01fce9d9b572f5eebb54000501cb01a7a4e903000901cb01bcbc8f03000601cb018c8372c7c925f3cd21b88f16defb0e000701cb01b98702000601cb018121ad210ccd06001901cb010f810101000015031206140427040203300c0b020e1500070396010ef902000cd32b83098614b6fdd3adcd09a4d0b1c3a306e7d4c6b9ef038c9ae5ebe101eddcf0a7877cc2f7e3d938ccfca1d721fafde1810ba8ffa0ab09f4eab19709988cceef03a6f8e5dd0388849aa501fde289eb73accaa559000501b201b9c3b703000a01b20189d102000601b201cedd72c7c92685d321b88f16e9e50e000701b201bad902000601b2019f21ad210cd306001a01b201f801020000000cd52b85098614ba9b91d78b09a68caaf98506e8deb0c7d9038cd9b8fdd701ee82bbe5817cd6d08a9f38d5f5edb12280ad8eb70baae4afbd09f6b381f10999c6cad903a7bbd5fb0388c298f301fe8a99fd73bee8f35b000501e301bfcdd103000901e301bff8e703000501e3018ce4fb72c7c9268bd521b88f16edb30f000701e301bb9f02000601e301a921ad210cd506001a01e301f5010100002d1506021219021b1b06010502020204100000000402020102010119090a05018a060510031819122d000a01b9010cdb2b8b098614c3f3ccd3c509aac0979aab06ebfbeef197038e95b2b3b901eef39e9eef7d91d8fdf138f0e2d0bf2290bb96d90bb093dcf309fb8cf3ff099df4be9703a984a6d50389fc94dd01ff82cab373f5c4dd44f586f526d1ec9f12e5defd09ec93a305c2c6a902d7d6db018da7d572d991269ddb21b88f16f89d0da4a306d88303bcf101e9bb7aa53fc721ad210cdb0b8f0aa70983038101e701a5694d372321150f0b07050301130eed010101af00350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block41 (.nil))
      30 2771 0x11b102000ba729d709861eb7a4a5e79f12a195e3bdf908a6ace7b3b7068b87a194d302e28ef7e6bd01d4bc94d78b6fa5cdf0d532cba3b39b1ead959edd0a8f878a9f08ee8494db089b93b5d302fa81b1c902deb191f101e2e79ddf01969587d54bcd89f522aed5fb14cf99fd0ae6b8a306afb89702f983db7dd6c974bef16680f52280a721b88f14b3b109a2ff0699bb038bd501d8b371ad38c31ef5230ba7019f001a01b701b001000602f501ab29db09861ec286caf1c312a7d0e090f508a9a4da9efb068d9af5b0a702e38c9e8aa901d587abd2ff6fccfebde132dd96cacf1eb7f3f9c90a92d1a8c308f195b68f089e87ada702fb87928502dfad8f8d01e3b7be8367b0bf8d46a2cfe922baeaaf13958a910a84f98f04f68f9902deb8a77e838572c7c9228cab21b88f14bacd0181000701be018ce102000601be01d71ef5220bab06001a01be01a7010103000610ca0111a302000bad29dd09861ec7b7ddb6d512aaee9ebab308aae0d3d4dd068ea4dfbe9102e3caf19c9f01d5acf790f96fe0d6e4a732e69096a91ebda3a6ff0a94b6b7d508f2de86e9089fc1a99102fbca82a302dfeb8ddb01e3dfce9567c2dddb46af82df22c0f4c91398baf70a86dbe904f6feaf02def6917e99a372c7c92292ad21b88f14be9b0186000701b7018da702000601b701e11ef5220bad06001a01b701a201000602f101b329e309861ed7cb95868b12b4c6d9b6ed08af94bff6830691c29de7cf02e586ead28101d69dd9cae7709bdfd7f93380fcf9b71ecdb1afa10a99e5e58b08f7b7f8f708a3ef9ccf02fd92d2fd02e1a589c501e4d7fecb67f9b9c546d49bc122d3939713a2cda90a8c83f704f9cbf102e0afcf7edbfd72c7c922a4b321b88f14c9850181000701ba018ef902000501ba0138ff1ef5220bb307001901ba01119502000502f201fb02000bbf29ef09861ef7f284a4f712c7f7cfafe108b7fc98b8cf0697fd9abacb02e7feddbdc501d7ff9ebec37191f1bf9d33b6d6bfd31eedcdbfe50aa4c4bff70980ebdd9308accb83cb0380a3f4b102e499819901e6c8dfb768e6f199479ecd8522f7d0b313b6f28d0a96d49304fee6f502e3a2cb7fe1b172c7c922c8bf21b88f14ded90185000701b801929d02000601b801bb1ef5220bbf06001a01b801fa01000510d0010bc929f909861f92e7e0fed112d88b86ff9708bfa7f7c5b9069daeacffdd02eab7fd979301d9bb97f4a571f4aafffb33e3b6ba951f88baa2f30aadbe8bd10988d6f0d508b3eceedd0382f2a5c702e6cefa9f01e891b09169c28a9f47dccbd3239683b513c7e68b0a9fc1d5058392e302e5d7dd0180d0c772c7c922e6c921b88f14f0df0183000701bb0194fb02000601bb01ed1ef5220bc906001a01bb01e50101000010e102000bcb29fb09861f9898f3c3e312dba8c5a8d508c0e3f0fb9b069eb8978dc702eaf6d0a98901d9e0e3b29f728883a6c133ecb085ef1f8de9d0a90aafa39ae3098a9fc1af08b5a6eac70383b595e502e78cf8ed01e8b9c0a369d4a8ed47e8fec9239c8dcf13cb96f10aa1a4af058481f902e695c70180e6e572c7c922eccb21b88f14f4ad018c000701d40195c102000501d40139f71ef5220bcb07001a01d401e001020000160904190e0a27040419170f070101021016000804c601d902000bcf29ff09861fa2fb98ce8712e1e3c1fbd108c3dbe3e6df06a0cbeba99b02ebf3f6ccf501daabfaae9372afb3f3cd33fea39da31f98c8ab950ab2edb987098db0e2e308b89ae29b0384baf6a102e888f68901e989e0c75a000601bc0181e4b523a8a28313d1f8bd0aa4e9e30585e0a502e7919b018193a172c7c922f8cf21b88f14fbc927000701bc0196cd02000601bc018b1ef5220bcf06001a01bc01d801000501bc01d502000bd12a8109861fa8acab939912e58180a58f08c597dd9cc106a1d5d5b78502ecb2c9deeb01dad1c5ec8d72c38c9a9334879ce8fd1f9df7d8cb0ab4d2c899098ef9b3bd08b9d4de850384fde6bf02e8c6f4d701e9b1f0d95a000601bc018e97ab23aeac9d13d5a9a30aa6ccbd0586cfbb02e7cf850181a9bf72c7c922fed121b88f14ff9727000701bc01979302000601bc01951ef5220bd106001a01bc01d401000504dc01cd02000bd52a8509861fb38ed09dbd12ebbbfcf88b08c88fd0888506a3e9a9d2d902edaff082d701db9cdce88172eabce79f34999080b11fa8d6b3b70ab89ce6bd09928ad4f108bcc8d5d9038683c6fb02e9c2f1f301ea8290fd5a000601ce01a6fd9723bac0d113dc8aef0aaa91f10588ade702e8cad90181d5fb72c7c9238ad521b88f1586b327000701ce01989f01e9bb71ad3aa91ef5220bd50e001a01ce01cc01020000020d01182f360c1d02010a10000801d201c102000bdb2a8b09861fc3a287ecf312f594b7f4c508ccc3bca9ab06a786e7fc9702eeebe9b8b901dc8dbfa1ef73a5c5daf134b3fce3bf1fb8e4bbd90abdcc93f30996e4c6ff08c0f6c9970387cc97d502eafceddd01eafac1b35a000501d20148cc95f923ccdf9f13e69da10aafb9ff058afba914000501d2018298d572c7c9239cdb21b88f15919d0f000701d20199f102000501d2013ac71ef5220bdb07001a01d201c00102000004171e18060d0401390a010202010e14000707b20110a902000be72a9709861fe3c8f78bdf1388c5adedb908d5ab94ebf706adc1e4cf9302f1e3dca3fd01ddef8495cb749bd7c29534e9d6a9db1fd980cc9d0ac8aaeedf09a098ab9b08c9d2b093038addb98902edf0e5b101eceba29f5b000601bc0196c7bd23f19cbb13fac2850aba8a9b059096ad13000501bc01839e8972c7c923c0e721b88f15a6f10f000701bc019d9502000601bc01831ef5220be706001a01bc01a801020000109302000bf32aa309862083efe6aacb139bf6a3e6ad08de92edaec306b3fce1a28f02f4dbcf8fc101dfd0c989a77591e9a9b9359fafeff71ff99cdce10ad389c9cb09a9cc8fb708d2ae978f038deedabd02f0e4dd8501eedc838b60000501bd0149e0f9812495d9d7148ee6e90ac4dab70595b1b114000601bd01a3bd72c7c923e4f321b88f15bcc50e000701bd01a0b902000601bd01bf1ef5220bf306001a01bd01920102000001070081000bfb2aab09862099b4b0bf9313a8ec9d8ca508e482d385cb06b8a489d9b702f6d69bd79901e0e6f7818f75e0cac3d135c3969edf208eda92b90ada9e869309afeed29f08d89686b7038ffa9bb502f2dcd7bd01effcc3d361000601bc0192c4d924ae82bf149caa810acbe59f0598ee8913000501bc0184fcb572c7c923fcfb21b88f15cafd0f000701bc01a2d102000501bc013be71ef5220bfb07001901bc011083010100000fef02000c872ab7098620b9db9fddff13bc9d93859908eceaabc89706bedf86acb302f9ce8ec2dd01e2c8bbf4eb76d6dcaaf535f8efe4fb20aef6a2fd0ae4fce0ff09b9a2b6bb08e0f1edb303938bbce902f5d0cf9101f1eda4bf61000501bc014adcf69d24d2bfdb14b0cee50ad6b5bb059e898d14000601bc0181e972c7c924a18721b88f15e0d10e000701bc01a5f502000601bc01a321ad220c8706001a01bc01ee010200000fe502000c8d2abd098620c9eed7adb513c5f5ce81d308f19e97e9bd06c1fcc4d5f102fb8a87f8bf01e3b99eaed97791e59ec73693dcc88920bf84ab9f0aeaac8eb509bdfca8c908e59fe0f10394d48dc302f78acafb01f2e5d4f50193d6a18d4b828eff24e4dea914bae1970adbddc905a0d6cf02d7d6db0186c4c372c7c924b38d21b88f15ebbb0da4a306d88303a7c701e9bb7aa53cc121ad220c8d0b8f0aa70983038101e701a5694d372321150f0b07050301130fe4010201bf00390101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xf89020100000f830800052101fb02040d041b141915052a0709030505010210050ef9020300000ef71c00052201ef02060101012f2408010101011702110103030d0b01141700052e01e10100050601c90100050601c10100050601bb0100051c01b90215020d4d020202191305050c040410000545010e9d020005060197010005060195020100000e8b021d06011830090107031c090813090101010112050e89020300000dfd02340904181503110601180c0105070e050200000dfb3a00050601f10100050601e9020100000de302010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block43 (.nil))
      37 185 0x10db020c010804031828081829051b0c0510d91300052101d70100050601cf0100053601c302191e042309151b1701010a0510c11000051b01ab021c183f02072603010602050a02040101100510a902030000101b0005540110850200050601f10100050601e70100050601df0100051e01d5020501270a18130201021627040402010110050200000fc91900050601c30100050601b50100050601af01000506019b010005060195020100000f8b02010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1423,2,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block44 (.nil))
      21 143 0x11e502071107170118110501011204020e07100b01121600054501df020c0e1701110601180f0206010a0d1603020c01020602160511dd0203000011d52200052401c7020f0304011a110401021204021302020118180c010408160502000011b31f00050601a90100050601a50201000011970700050601fd0100050601e70201000010e302010900270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1423,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 231 0xf89020100000f830800051f01fb0218180c1f020102181404020905090e050ef91400053b01f90100053b01ef02070b1f160d2516021104030906060301101300054501e3020b0e02010410341601131e0d04030201010112050ee1020300000ec91e00050601c10100050601bb0100051c01b90226031701181302031f0a07090e020e050200000e9d170005060199010005060195020100000e8b02040407080c180f1a020101021917190110050e89020300000dfd020d04570a011601190a0404080c050200000dfb3600050601f10100050601e9020100000de302010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1423,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block46 (.nil))
      37 218 0x10db0213040b09140404032e0202080c010101100510d91700052301d70100050601cf0100053c01c3020d0404032f01152f110803190c0510c11200051f01ab020827010d0b110501011811050101050b06010101140510a902030000101f00056b0110870223061701070e0315010101161911020710051085020300000ff11d00050601e70100050601e10100052001d7020b061f0f082e1b0a0e09030401030201010112050200000fc91b00050601c30100050601b50100050601af01000506019b010005060195020100000f8b02010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block47 (.nil))
      21 133 0x11e502030a0c171a0117081115050709040201101400053d01df02090906011008130202011807110505080601120511dd0203000011d51e00052001c7020203140720100d0404181904070701060101120502000011b31b00050601ab0100050601a50201000011970700050601fd0100050601e70201000010e302010900270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block49 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1319component_02Block39 hcut01) (.cons rankEight1155Head1319component_02Block38 (.cons rankEight1155Head1319component_02Block37 (.nil))))
      22 143 0x11d50200050601cb0100050601bd0100050601a90100051f01a102191807130f0a14010402310a08070e05119f02030000119b02010000118f0201000010f30206070129010612040218041418090f01100502000010df02150501011008182504020202011f24020301120510dd0203000010db02111f201f08012903031207010c0510d902036e00290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2209 0xedf02000cf92b9b098614da83c4a9a909b4c7b6aa8706f3abec8de30391c2bce3ad01f0f4d7d59b7e98c6a6c539ae88d7ab22b59ee7cd0bbcb4f7ef0a85eb80eb09b3d9ffcd03acceaaf903919dffef028195b3af55000a0ecf01fbbe8b03000901e101c8bfdd03000501e1018ebff974e7eb26f7f9218e8117aeaf0f000701e101c58b02000601e101dd2183210cf906001a01e101de01020000150504100417012a01030118011804110301120000001e300609090115030102300218010e2a000a0395010cff2ba1098614e3cfe595cf09b8f5dcc48106f6c5a1dcc50392fcc9c1ab01f1e4ac8dcd7ed384e8d339c8d3d2bd22c598cb8b0bc1ddc3d90a8abefcfd09b887f38b03ae94feff0392d7fbd902828ccc9951000a01b0018dc5dd03000901b001cb89fb03000601b00181ff759dfd2789ff218e8117b9990e000701b001c6dd02000501b00140fb2183210cff07001a01b001d7010005038f01d302000d832ba5098609bbe9f5fffd06f8d69ae6b10393f8d1ffff01f2aee4b3997efa83ea8739dab0a4c922cfe9e2df0bc5a3a0f50a8dcca58909bafbeadf03af99b7830393d3f8f50282dc87b54e000a01df0199cae903000901df01cce68f03000601df01ae8375c289279683218e8117c0b50e000701df01c7e902000601df018f2183200d8306001a01df01d201020000640b040203040e1b1b1401330c05020201010101140000000b010c0105101a06050112182e0e0b2c000d05e501852ba7098609bda482ddfb06f9ded7aba70394b6d69fa901f2d480c5ff7f8dc3aae139e39ecdcf22d592aec90bc7868fc30a8f92f98f09bcb5e6c903afdbd385039491f7c3028383e5834a000909df01279fcdaf04000901b001cdd49903000501b0018fc48575d48f279c85218e8117c4830f000701b001c8af02000501b00141992183200d8507001a01b001cf010100000eb302000d9d2bbf098609cedd9bc5e30786c4ade6af039a9f8997a101f692d2a7c70180f7bdb3993acdcaba972394f9bcc10bdca8beeb0aa1e2e9d709cdedb4c103b5f6a39d0399f9e6eb0286e0c8ab77b7c3e559000501ad01c4d3bd03000901ad01d7fd9103000601ad01cc9d77acd727e49d218e8117efab0e000701ad01cef702000601ad01912183200d9d06001a01ad01b2010006078701a12bc3098609d1d1b581df0788d5a6f09b039b9b91d5f501f6dd8acd9301819ebcb4cd3adfa78ca3239fcad4950bdfee9c870aa4f091e309d0e1ac9503b6fadba1039af5e4870287b083c777dbd3894f000501ad01d080c103000901ad01d9d9a503000501ad0191f8a177d0e327f0a1218e8117f6c70f000801ad018301000601ad01a52183200da106001a01ad01ad01010000000da32bc5098609d38bc1dfdd0789dde3b591039bd995f59f01f782a6dff90181b1fbf5a73ae895b5a923a4f39fff0be1d18ad50aa6b6e5e909d29ba7ff03b7bcf7a3039bb3e2d50287d7e19577eddadb56000501d501d5d78303000901d501abf2a903000601d5018ea377e2e927f6a3218e8117fa950e000701d501d0c902000601d501af2183200da306001a01d501ab01010000245901020101010f1a03030104090c0110000000630903010303010178080f010c090202102a000a0999010dad2bcf0986078f88928ddf039e8fab91f101f8bcb3bdf7018293b9b8e93b94bd82c723bfbe9b910beabfb3db0aae988a8709d9bd939103ba8883ad039de9dbdb02899eb59b78c880f5449ea2bb25f287cd52000901ae01aff5c703000501ae0192fcad78bd872894ad218e81188c9b0f000701ae01d3a702000501ae0142e121831f0dad07001a01ae019f0100080480010e9302000db92bdb09860795bafdaba303a183c4cded01fa9bdcaedb018388b6bd853bc9d2f8eb23dfb1e28d0bf590cbaf0ab7c082ab09e298fa8d03bd95abb903a0ddd3af028b8ce6ef79b4aee14e000501aa01948ed903000901aa01b4dfeb03000601aa0180b979a9ab28b8b9218e8118a1ef0e000701aa01d6cb02000601aa019d21831f0db906001a01aa0192010200000e9102000dbb2bdd09860796c3b9f09903a1c1c8ed9701fac0f8c1c101839bf5fddf3bd2c1a1f123e4daadf70bf6f3b9fd0ab986d6b109e3d2f5f703bdd7c7bb03a19bd1fd028bb4c4bd79c6b6b353000501a80199e59b03000901a801b5c6f103000501a8019496bb79bbb128bebb218e8118a5bd0f000701a801d79102000601a801a721831f0dbb06001a01a801900100050593010dc52be70986079bede8c8e703a3f7de89e901fbfb859fbf0183fdb3c1a13bfee8ef8f23ffa5a9890bffe1e3830ac0e7facf09eaf4e18903c0a2d3c503a3d1cb83028cfb98c346000a01a901b695e503000901a901b9ca8f03000601a90184c57a95cf28dcc5218e8118b7c30e000701a901d9ef02000501a90143d921831f0dc507001901a9010e85010104000701a901fd02000dcd2bef098603a5efef879101fd8ff5ead70184cbb1c4893ca2a293a72494c7d8b10c86ed9dbb0ac782cae709f0dcd0b103c2abc3cd03a5c9c5bb028e9a8efb43000a01a301ccefed03000901a301bce6a703000501a30195dccd7adde728f4cd218e8118c5fb0f000701a301c0ed02000901a3011e0dcd03001a01a301fc01000901a301f702000dd32bf5098601fdffcaa389018585f086973cbced8eb924a4c1bbef0c8c95e9a50acbd6c6f909f58ac3ef03c3f297d303a783c1a5028f91a7e501929ca5a3449ea2bb26ddf3b312ce89b309dfe0ad05bf9bb902d4a5f501969ed37b93f92986d3218e8118d0e56a0007019f01c2b3020009019f011d0dd303001a019f01f601020000010700810df102000dd92bfb098601feef9edbbb0185c0aec8a53cd7b889cb24b4bb9fad0c91beb58f0ad0aac38b07ffc684f503c5b8ebd902d597aca701b5f5e3ab5d86aeff30dee1e118ddeecd0da5bdc9069a839103c4a28b0196e0d9018d908f5cfdf52998d918dbcf0da4a306cfcd03c3f901e795798b378521831c0dd90b810aa70983038101e701a5694d372321150f0b07050301130df0010201a200330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block50 (.nil))
      31 2349 0xff102000c972ab9098620bbbfaccf8113bda68195e708eda8c6ace906bf8cd5dccd02f9e2ece4a301e2d4f4bc9576dd9ec48b35fbeafc8520b0d9e4830ae5c8cc8109b9e4eac508ecc1cc830393a1ce9702f9c0c48101f1fac8c15b000601bc01c08dcd24d4c1a507000901bc019eadf303000601bc01899771b7a724d197218e8115fdc10e000701bc01aaa502000501bc013cf32183220c9707001a01bc01f001000501bc01e302000c9f2ac1098620d0e8e7b1b913ca8bd7d0ef08f390f9a4e106c3aec7f0a502fbdafde1cb01e3e9e587ad77ab9cc6f3369fa4a09d20c5fc93ab0aecd486b909bfffbadd08f2a9bbab0395aabe9f02fbb8beb901f399bef95a000501bc014bf1d9a524eccbbd08000901bc01a1e69b03000501bc0186e19f71b7a724e99f218e81168bf90f000701bc01acbd02000601bc019b2183220c9f06001a01bc01e2010200000fdd02000ca32ac5098620dbbdc4e2d513d0bec2eeb308f68592e0dd06c5bfc0fa9102fcd786a09f01e4b49dacf977d29bc8a736b180f2a920d0cdaaff0af099e3d509c38ce2e908f59db2ff0396aef6a302fcb4bbd501f3e8fa9501929ca5a34c8abf9124f8d0c96d000901da01a3c2af03000601da018da371b7a724f5a3218e811693950e000701da01adc902000601da01af2183220ca306001a01da01dc01020000082a07016f51162b37010a0000000a0609271003020101191813020221000e0ec701ab2acd098613dda499a9bb08fbedc5d8d506c9e1b38de902fecf979dc701e5c98df89178a099cb8f36d4ba96c120e5efdaa70af7a59e8d09c9a7b38108fb85a2a70398b7e6ab02feacb68d01f587f0cd6fb290a354000501cf0190dae103000901cf01a6fad703000501cf0187e5ab71b7a7258dab218e8116a1cd0f000701cf01afe102000601cf01d72183210cab06001a01cf01cf010100000b080201010116021818171e010d05170101121800070cf9010fc902000caf2ad1098613e3d784c6ff08fee1df94d106cbf2ac97d502ffcb9fdc9b01e693c69ddd78c798ccc336e696e8cd20f0c0f1fb0afaeafba909ccb4db8d08fdf999fb0399bc9eaf02ffa8b3a901f5d7abe96fd69fc759000501b2019cdfed03000901b201a8d6eb03000501b2018891af71b7a72599af218e8116a8e90f000701b201b0ed02000501b2013deb2183210caf07001a01b201c8010006049901bd2adf098613fa88fbeead0988f8b8a6c306d3add3fa8f0382fdbdb7c101e8988ba1a779cfd591b937a49b87f72195dd84e10b879f81cb09d7a3a7b709888efce1039d8be2bd0382daa9cb01f7edbb8b70d4d58554000501b201c6f1d703000901b201aed9b103000601b201abbd71b7a725c3bd218e8116c28b0e000701b201b4d702000601b201b12183210cbd06001a01b201b3010006049901c12ae309861480bbe78bf1098becd1e2bf06d5becd83fb0383f9c5f69501e8e2c3c6f379f6d492ed37b5f7da8321a0ae9cb50b8ae4dee709dab0cfc3098b82f4b5039e909ac10383d6a6e701f8bcf6a770f8e4a954000501b501d2f6e303000901b501b0b5c503000501b50189d7c171b7a725cfc1218e8116c9a70f000701b501b5e302000601b501c52183210cc106001a01b501ad010005049901a502000cc72ae90986148a8887f89709909af7fcb906d8d882d2dd0385b3d2d49301e9d297ffa57ab192d4fb37d0c2d59521b0a7fff30b908daad109df84cbd5098fb0e7f3039fd6eec7038590a2d101f9b48f9171aefb9f58000501b201e4feb503000901b201b2ffe303000601b20199c771b7a725e1c7218e8116d4910e000801b201b501000601b201e32183210cc706001a01b201a4010006049901c92aeb0986148da1bdc6f90991d584dab706d9e0bf97d30385f1d6f3bd01e9f7b4928b7ac4d295d537d9b0fe9b21b5d0cbdd0b91f0999f09e0cb9fdb0990eae3dd03a0998ac90385cea19f01f9dbecdf71c182f154000501b201eb80fb03000901b201b3eded03000601b201afc971b7a725e7c9218e8116d7df0e000701b201b7fb02000501b2013eed2183210cc907001a01b201a1010006049901cd2aef09861493d4a8e4bd0994c99e96b306dbf1b8a1bf0386eddfb29101eac1ecb7d77aebd1978937eb8dd0a721c0a1e3b10b95b5f6bb09e3d8c7e70993dedbb103a19dc2cd0386ca9ebb01faaba7fb71e59295449ea2bb25f786875c000901b501b5ca8103000501b5018adbcd71dae725f3cd218e8116defb0f000701b501b98702000601b501812183210ccd06001a01b5019b010100000f9302000cd32af50986149da0c9d0e30998f7c4b0ad06df8aedf0a10388a7ec908f01ebb1c0f0897ba68fd9973885d8cbb921d09bc6ef0b9adec2a509e8acc3f909988cceef03a2e496d30388849aa501fba2c0e5729ba98b5e000501b201898dd903000901b201b8949f03000601b2019dd37290f92685d3218e8116e9e50e000701b201bad902000601b2019f2183210cd306001a01b2019201020000000cd52af7098614a0b9ff9fc5099ab1d18eab06e093aab5970388e5f0afb901ebd6dd82ef7bb9cf99f1388ec6f4bf21d5c492d90b9cc1b0f309e9f397ff0999c6cad903a3a6b2d50388c298f301fbca9eb372adb0dd5b000501b2018f909f03000901b201b982a903000601b201b3d572a2ff268bd5218e8116edb30e000701b201bb9f02000601b201a92183210cd506001a01b2018f0100050394010cdb2afd098614aa86a08beb099edff7a8a506e3ace083f9038a9ffd8db701ecc6b1bba17bf48ddbff38a991efd121e5bdf6970ba1e9fcdd09eec79491099df4be9703a4ed86db0389fc94dd01fcc1b79d72e3c7d355000501e201a197f103000901e201bbccc703000501e2018bf5db72d991269ddb218e8116f89d0f000701e201bcf102000601e201c72183210cdb06001901e2010f8701010000040203181818090105040401171810040204120000001f1d0511021813020219150801110101102d000a01b9010ce52b87098614ba85ac95d509a682b6fe9b06e8d78edcc7038cd692aa8901ee80be999f7cd5cb9fc138d5b9bcef228088f1a90baad8a5e309f6a8b8af09a596a9a903a7b892e5038cb28de301fe888ba373bdeded449ea2bb26bfa4cf12ce89b309dfe0ad05bff2f902d4a5f5018ce3e573b3af26bbe5218e81178aa30da4a306cfcd03bfcf01e795798b3ff92183210ce50b810aa70983038101e701a5694d372321150f0b07050301130ef9010101af00350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block51 (.nil))
      28 2487 0xbb329d509861eb0f98e80c5129daf88b3c308a4cfc9d1cd0689e582e6c102e1c598c5ef01d48ff590a96f8eb7a0f732c0def7d91ea6ec94cf0a8cf9b1c508ec98809908a3ef9ccf02f9b2d5b302e1a589c501e2b8808566f6c5eb46d49bc122a7c1f913a2cda90a8c83f704f3adff02e0afcf7dbcb371b7a722a4b3218e8114c9850183000703a1018ef901e79571ad38ff1ef5220bb30e001a01e901b70101000004010201010114021a165c1a0301182401010a01140000000505240704010e1b0619180e06020102102e000b098801bf29e109861ed0f7a6949912b0c7ca8c8f08adac9685c1069097ee848502e4b9b281eb01d5ef9e818d7083b4a59332f5f4edfd1ec6dfdbcb0a97cac99908f5bff8bd08accb83cb02fcbffdbf02e499819901e4a6b1d967e2f3d7479ecd8522cbd19d13b6f28d0a96d49304f8c2bb02e3a2cb7ec0bf71b7a722c8bf218e8114ded90da4a306f4f303929d01f1ab798b39bb1ef5220bbf0196001a01b8019b010006098a01c929eb09861eebcb8fcf9f12c0c6d695f908b4ced5dbb70695c29cdcd302e6efc79ebd01d7a9aadf8b70e4f1e8d533a29cbb9b1ee1aad6dd0aa0b8f29f08fda19cdb08b3eceedd02ff8b89c902e6cefa9f01e5ed85df56000601bc01dccbd322e9ddfb13c7e68b0a9fc1d504fce8ed13000501bc01aec971b7a722e6c9218e8114f0df0e000701bc0194fb02000601bc01ed1ef5220bc906001a01bc018501010300070aef010bcb29ed09861ef0f5bea7ed12c3e08be4db08b688e2b9b50696cad9a1c902e7adcbbde701d7cec6f1f170f8b1a9af33ab8ae4a11ee6d3a2c70aa29be0ed08fee7f0e108b5a6eac702ffcda5cb02e78cf8ed01e694e3ad57000501bb0147e8fec922efe0c113cb96f10aa1a4af04fdd6f714000501bb01c4cb71b7a722eccb218e8114f4ad0e000701bb0195c102000501bb0139f71ef5220bcb07001901bb01118102000507cf01f902000bcf29f109861efbca9bd98912ca92f7829f08b8fcfbf5b10698dbd2abb502e8a9d3fcbb01d898ff97bd719fb0aae333bce7b6ad1ef1a4ba9b0aa5e1be890981f598ed08b89ae29b0380d1ddcf02e888f68901e6e49ec95a000601bb0181e4b522fbe5cd13d1f8bd0aa4e9e304ffb38b02d4a5f57ff0cf71b7a722f8cf218e8114fbc926000701bc0196cd02000601bc018b1ef5220bcf06001a01bc01f801000501bc01f502000bd129f309861f80f4cab1d712cdacacd18108bab788d3af0699e48ef0ab02e8e7d89be501d8be9baaa371b2efebbd33c5d5dfb31ef6cd86850aa7c4acd70983bbecf308b9d4de85038193f9d102e8c6f4d701e78bfc975a000601bc018e97ab2381e89313d5a9a30aa6ccbd0580a19513000601bc0186d171b7a722fed1218e8114ff970e000701bc01979302000601bc01951ef5220bd106001a01bc01f401000501bc01ed02000bd529f709861f8bc9a7e2f312d3df97eec508bdaba28fab069bf587fa9702e9e3e0dab901d988d3cfef71d9eeecf133d7b2b1bf1f819e9dd90aab8a89f30986c994ff08bcc8d5d9038298b1d502e9c2f1f301e7dbb7b35a000601e301a6fd97238ded9f13dc8aef0aaa91f10581fda913000601e301b2d571b7a7238ad5218e811586b30e000701e301989f02000601e301a91ef5220bd506001a01e301ec0102000010020401011108160218151a190d0204020412000000030509241b0e0a3907090a26000a0aca010bdb29fd09861f9bc8b3ecdd12ddabb8daeb08c1d9c8a9a5069f8ebdc8f902eb9dedb8b701d9f8a888a17294adaeff33f1fdacd11f919881970ab0b2d5dd098b9d919108c0f6c9970383df85db02eafceddd01e8d2d09d57000501b90148cc95f9239ff4f113e69da10aafb9ff0584c7c714000501b90180f4db71b7a7239cdb218e8115919d0f000701b90199f102000501b9013ac71ef5220bdb07001a01b901df01000504dc010be72a8909861fbbc6cc80b112f0c3fab3b708cab694dd9906a5c1a8e6bd02ee9286f4b301dbd7d0f9857389aab39b34a793a2f51fb18bc8930abb83edb10994c589b508c9d2b0930386ecade702edf0e5b101eac181f157000601bc0196c7bd23c4849513fac2850aba8a9b0589dc8313000501bc0181f8e771b7a723c0e7218e8115a6f10f000701bc019d9502000601bc01832183220be706001a01bc01c70101000010b102000bf32a9509861fdbc4e494851383dcbc8c8308d392e1918d06abf494848102f186a0b0af01ddb6f9e9e973fea7b7b734dca999991fd0ff8f8f0ac5d58585099ded81d908d2ae978f0389f9d5f302f0e4dd8501ecafb3c560000501e70149e0f98123e893b9148ee6e90ac4dab7058ef0bf14000501e70182fcf371b7a723e4f3218e8115bcc50f000701e701a0b902000601e701bf2183220bf306001a01e701b001020000110420131503131b1a0d09010112000512010e050428091805100e0a1b1503010e0f000705f201010700810000000bfb2a9d09861ff0ee9ef6bd1390c292c78b08d8fb94898506b0968697d902f2feb1add701decbeab58174cca5ba9f34ffe2bdb11fe6a1beb70acce0bfbd09a487d1f108d89686b7038c82c5fb02f2dcd7bd01edcea9fd5e000601b90192c4d924809dd1149caa810acbe59f0592a8e713000501b90183d4fb71b7a723fcfb218e8115cafd0f000701b901a2d102000501b9013be72183220bfb07001a01b901a101000601b901872aa909862090ecb78a9113a3dad49fd708e1d7e0bcf906b6c8f1b59d02f5f2cae9d301e0ab93a5e575c1a2bebb35b4f8b3d520869585b30ad7b1d79109adafca9508e0f1edb3038f8fee8702f5d0cf9101efbcdbd156000501b9014adcf69d24a4acf514b0cee50ad6b5bb0597bda314000501b90184d98771b7a724a187218e8115e0d10f000701b901a5f502000601b901a32183220c8706001a01b9018b01010000000c8d2aaf098620a0ebc393fb13ada6f58bfd08e68686d6f306b9e2a783ff02f7acd7c7d101e19ae7de9775fbe180c935cfc3aee720968ee8f10adcdaa2fb09b283c6a708e59fe0f10390d6c28d02f78acafb01f0b3f4bb5d000601bc01828eff24b6b4c714bae1970b000501bc019a87c103000601bc019b8d71b7a724b38d218e8115ebbb0e000701bc01a7c702000601bc01c12183220c8d06001901bc011081010100000ffb02000c912ab3098620abc0a0c59713b3d9e0a9c108e8faa092ef06bbf3a08deb02f8a8e086a501e1e5a083e376a2e081fd35e1a080f320a0e080c50ae0a0809709b590eeb308e893d8c50391dafa9102f886c89701f183afd701929ca5a34b9af4eb24c2b9d312ce89b309dfe0ad059be3d502d4a5f50185c79171b7a724bf91218e8115f2d70da4a306cfcd03a8d301e795798b3cd52183220c910b810aa70983038101e701a5694d372321150f0b07050301130ffa010201c000350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 209 0xf9d0200050601950100050601050192010f890200051c01fb021a133e0b013304050404020301021000061c01e10100051c01d902170f4a01030315041a02080702040e1100052001d30100052001d1021a01051417051d0802010101011529060204121500052e01b30100050601af0100050601ad0100052201a102710601140418100815031815030d02020302010214050200000e931d0005060191020100000e870700051d01ff020913280418170117160714010c050dfd020300000df7020100000df102012000430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block53 (.nil))
      36 187 0x10f70200050601ef0100052401e302340d050119170118080e01010c0c0e09010d04040301161900052201cb0100050601b30100051c01a30211040201182a0d040b1918010d0c0e05020000108f0201000010831d00050601fd0100050601f30100050601e50100050601df0100053301d1020c2d071411070c1e050412040c050200000fcb02080608411106171702080a0403010e050fc9020300000fb52e00050601af0100050601a5020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block54 (.nil))
      25 153 0x1293020100001289021502190c0506010e0a0a0b01013102150101120512870203000012832500050601f90100051b01eb020e022b147f1a011817020a0511e91000051b01d70100051b01cd02030501210e310f0a141d0a0511cb0203000011c71600050601b90100051c019f021d070624101d02020203300d04080e0502000011890201000011830201000010fb020125002f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1409,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 256 0xf9d020005060195010005060105019b010f890200051a01fb020d180b09041818141c0702100e00061a01e10100051a01d9020a400d0b181805010a0104040c0f00051c01d50100051c01d1020504030c0c3b0b01151b0a0804040e1100052c01b50100050601af0100050601ad0100053901a102060b0501011814181b01300902060202030112050200000e95020b0d150304210404032c120901010e050e93020300000e91020100000e87020100000dff02080d0303190b0d1812010203152b010810050dfd5500051901f9020b0920121e1532010409040304010e050df7020300000df3021a16490d1d070a020c010a050df102032b00430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block56 (.nil))
      36 216 0x10f70200050601ef0100051c01e30212200d0c0118172b0807010707011000057f0110cb0200050601b30100053f01a5022a220301180c0104050101181806070301040202140510a3020b02040302010106121205011205016a0d013009010c02011805040000108f0201000010834000050601fd0100050601f30100050601e50100050601df0100053501d1022012301106041b180901060106020e050200000fcb021d3007060406151705020b0404040e050fc9020300000fb53000050601af0100050601a7020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block57 (.nil))
      25 192 0x129502010000128902011b02010d0b16730106181a06080108100512870203000012852300050601f90100052501eb0204020b081e0a1f02020219181003100005010101140511e90500052101d70100052101cd02240e1514040113040318160202061001100511cb0203000011c91c00050601bb0100051e019f0273340116021701180802070603070f0110050200001189020100001185020329011b035e1303010201111f1001010502120511830203000010fb02013e002f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block58 (.cons rankEight1155Head1319component_02Block55 (.cons rankEight1155Head1319component_02Block52 (.nil))))
      19 1444 0x129102000b8f29b109861dd0fec5c5c911e3e5c3a9df0cd9c8c2b08d088ab9e4b5f105f6ccc18df502d8e8cc91fb01cef1fabdfd6cafc094a331a19d94ed1dc791bfdb09ed85eac908d0a097ad0889dbe7db02f08add8f02d8c9a2c901dceceb890193d6a18d49cef98321bb948d1489f2bb0ac291a506a1f4ff02ef90ad7ab08f72c7c964a8ad21b88f218e81148889098fa706cfcd03858d0199000601dc01cb1ef5240b8f06001a01dc019001020000170b1a17011701200c190201020a0c011016000704d901128702000b9329b509861ddbd3a2f6e511ea98aec7a30cde91b3c599088dadfdf1ed05f8ddba97e102d9e4d4d0cf01cfbcb2e3c96cd6bf95d731b2f9e6f91dd1e2d7af09f0cbc7e508d3adbfb9088ccfdfaf02f18f959302d9c59fe501ddbca6a501948bb29949e9b7b721c7999914918f8f0ac5f5d106a495c302f094b97adc9372f0e564ccb921c493218e81148fa50190000801bb019901000601bb01df1ef5240b9306001a01bb018601000607d5019529b709861de0fdd1cfb311edb1e49685088ee88acfeb05f9e5f6dcd702daa2d8eff901cfe1cef6af6ce9fed6b131bbe88fff1dd78ba39909f2aeb6b308d4f493bf088e89db9902f1d1b19502da839eb301dde483f30194a5fadf49f6d6d121cd9bdf1494ddb90ac7e7e706a5a5e502f0d6bf7af2957385b364debf21ca95218e811492f30185000701be0186df02000601be01e91ef5230b9506001901be011281010100000107008111f702000b9929bb09861debd2af80cf11f3e4cfb3c90891dca48be705fbf6efe6c302db9ee1aecd01d0ac879bfb6d90fdd7e531cdc4e28b1de1dcbaed09f5f493cf08d881bbcb0890fdd2ed02f2d5e99902daff9bcf01deb3bf8f658be2c145b385c321d9a0eb12f6d2fb09f580e504e896fd02da8bed7b9e9971b7a721d699218e81149a8f0190000701d50187eb02000501d50137fd1ef5220b9907001a01d501f6010200000602020101171603165c14050401140424090301141a000a05fc010b9f29c109861dfbd1bb8ab911fdb0f09fef08968acaa5e105ff90a5b5a502dcd8ee8ccb01d19bdbd4ad6dcbbc99f331e88fdd9d1df1d69eab09fb9cdfb908dcd5b7dd0895abc6ab02f49cbd9f02dcb997b901dfaad7f965c1f9b745d89ea521eba8bd1380e5ad09faa8f304eae19b02dbc5ab7be09f71b7a721e89f218e8114a4f90182000701b70189bd02000601b7019b1ef5220b9f06001a01b701e701000504be010ba729c909861e90faf5ecf1128a96c6daf7089bf2fd9dd90683b297c8fd02ded0ff89f301d2b0cc9fc56e99ba9cdb328bc981b51e86f8cdd30a82a899f108e2f087f5089b93b5d302f6a5ada702deb191f101e0c9ceb1668a97ff4689e9fd2283b2d5138ea8c50a81b3db04ee99c302ddbcd37cb8a771b7a72280a7218e8114b3b10182000701d0018bd502000601d001c31ef5220ba706001a01d001d3010100000301012c041503080b03321701010e14000702f60111cb02000bab29cd09861e9bcfd39e8d1290c9b1f8bb089ee796d9d50685c390d2e902dfcd87c8c701d2fb84c5916ec0b99e8f329da5d3c11e91c9e5a70a85edf78d08e5fdb081089e87ada702f7a9e5ab02dfad8f8d01e19989cd66aea7a346a2cfe9228fb7e113958a910a84f98f04eff5d702deb8a77ce4ab71b7a7228cab218e8114bacd0186000701b7018ce102000601b701d71ef5220bab06001a01b701ca01020000000bad29cf09861ea0fa81f6db1293e2e7c79d08a0a1a3b7d30686cbcd97df02e08b8be7f101d3a0a0d7f76ed3f8dee932a693fcc71e96f2b1910a87d0e5db08e7c48487089fc1a99102f7ec81ad02dfeb8ddb01e1c0e79b66c0aef546af82df2295baa71398baf70a86dbe904f0e3e102def6917cfaad71b7a72292ad218e8114be9b0da4a306cfcd038da701e79571ad38e11ef5220bad0b810aa70983038101e701a5694d372321150f0b070503011311c5010101ba00210101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2596 0xf9b02000cdb2af309861497cab78fbd0996adbbfbb306dd98e7dabf0387b9e9a99101eaefbf98d77b83c5d68937f5fce1a721c6e4bab10b97cc93bb09e5cc98e7099df4be9703a1eeddcd0389fc94dd01fadc84fb71fba59559000508e701feb78703000901b901b6d18103000501b9018af6cd72d991269ddb20eff716f89d0f000701b901bcf102000601b901c720e5210cdb06001a01b9019a01000814d8010f8d02000ce52afd098614a7baffc383099dc9aeaa8d06e2beaac1810389ede4e3af01eca8a2eee97be4aad2b738a1fc8e9921e197a28f0ba0b2b68509eda6b6d909a596a9a903a4b7bcf3038cb28de301fca1a4c572d4f9ab59000501b3019ca8b903000901b301baf3bf03000501b3018be3f373b3af26bbe520eff7178aa30f000701b301bfcf02000501b3013ff920e5210ce507001901b3010f8c0200050bbe010cf92b91098614c79c90aa8f09ac819387c106ed89b08e85038ed5dbd7eb01ef99ea9b8d7da5f4cb9338f9fae7fd2295fcf1cb0bb1fefb9909fcdaf2bd09b3d9ffcd03a9c8fbbf03919dffef01ffabe3d951000a01b301d88b9d03000901b301c3b8bb03000501b3018dbebf74e7eb26f7f920eff717aeaf0f0008138b018b01000601b301dd20e5210cf906001a01b301f101000504ce010cff2b97098614d0dfd5afb909b0abbe89f706f09ff1e59303908ebfadfd01f088d99bcb7ddffdfc953994adcfdb22a5e8969d0bb7a2dcdf0a81aad19b09b887f38b03ab8e9b890392d7fbd90280a2909f51000a01b601ea82bb03000901b601c680ad03000601b6018089759dfd2789ff20eff717b9990e000701b601c6dd02000501b60140fb20e5210cff07001a01b601e901000504c801e502000d832b9b098614d78cd8ddd509b39d85b69b06f2aef2f4c7039189d7928901f0d2cdf19f7e86d9c7c139a5fa94ef22b0afd9a90bbae59de30a84b590af09bafbeadf03ac91dae50393d3f8f50280f183a354000a01e501f5fccf03000901e501c7daf903000601e501abe575c28927968320eff717c0b50e000701e501c7e902000601e5018f20e5210d8306001a01e501e40102000004020318300f0402020a0902170202011816000516010203300f0910030104052802010c090201011213000a0ff7010d852b9d098614daa39ab4e309b4d5e98cad06f3b6b3bca10391c7a3848f01f0f7c89c897e9a87ad9739aee0b7b922b5d3baef0bbcc6bea50a85faaff909bcb5e6c903acd3bad3039491f7c3028198bce551000a09b601fbf9d903000901ad01c8c89f03000501ad018ec1d375d48f279c8520eff717c4830f000701ad01c8af02000501ad01419920e5210d8507001a01ad01e101000609b6019d2bb5098609c5ff959685078090ba98d90397aab1dcd701f4b3849e81018082acf19f3a98abd6b122f580cdb70bd1d5c4bd0a98b9aaf109cdedb4c103b2e8b8fb0399f9e6eb0284f1eefd76cb83f34f000501b001a2c6db03000901b001d2e7e703000601b001c7fb77acd727e49d20eff717efab0e000701b001cef702000601b0019120e5200d9d06001a01b001c301000505b701bf02000da12bb9098609c8f0dcc2a907829fbba88d0398a5c9c0e301f4fcf8f3d50180a988bccb3aa9f89bc522ffc890c30bd59885c10a9bc3ea8509d0e1ac9503b3ebf8d7039af5e4870285c0e28176eef2af53000501b001ade9b703000901b001d4c2b303000501b00190f3d777d0e327f0a120eff717f6c70f000801b0018301000601b001a520e5200da106001a01b001be01000501b001bd02000da32bbb098609caa9c098bb0783a6fbefe70398e395b2e901f5a1f39ebf0180bcb6a2a13ab2debe8f2384ebf2890bd6f9a6830a9d8989cf09d29ba7ff03b4add8c5039bb3e2d50285e89bc37780e9cd53000501b001b3bae503000901b001d5afd903000601b00189c577e2e927f6a320eff717fa950e000701b001d0c902000601b001af20e5200da306001a01b001bc01000507f001b102000dad2bc5098609d1c5b2c7950788ccbed6a9039b9790ed8701f6dad6f4d101819d9b9ecf3adeddeb81239f9ed9e70bdfdfc8cd0aa4e3a7c109d9bd939103b6f6b7eb039de9dbdb0287adbb8d77dabde353000501a701cfd1cb03000901a701aff5c703000501a70191f6eb78bd872894ad20eff7188c9b0f000701a701d3a702000501a70142e120e5200dad07001a01a701b001000602d101b92bd10986078ef9c284c5039e88d899ab01f8b8b4f5cd018291ae80d33b93c3babd23bef5a38b0beaa78bd90aae82e4fd09e298fa8d03ba80f6ff03a0ddd3af02899a949978c6899749000501aa01f1b9df03000901aa01b4dfeb03000501aa0192f9ff79a9ab28b8b920eff718a1ef0f000701aa01d6cb02000601aa019d20e51f0db906001a01aa01a301000503f401a102000dbb2bd3098607908182cc9f039ec6a48bb101f8ddafa0b70182a4dbe6a93b9ca9dd8723c49984d10bec88ac9b0aafc884c709e3d2f5f703bac2d6ed03a19bd1fd0289c1cddb78d880b543e0a3ed25f78b8d55000901a801b5c6f103000601a8018fed79bbb128bebb20eff718a5bd0e000701a801d79102000501a80143a720e51f0dbb07001a01a801a001000506af010dc52bdd09860795a6c5b2e103a0fa9fc5cf01fa9692f6c9018385c0e2d73bc8a989f923decbecaf0bf4eecee50ab7a2a2b909eaf4e18903bd8bb69303a3d1cb83028b86eda546000a01a20193a1f303000901a201b9ca8f03000501a20193fd937a95cf28dcc520eff718b7c30f000701a201bee502000901a2011f0dc503001a01a2019501010000000dcd2be5098603a2f0cf8de701fba9fca1f10183d2f7f9af3bebc294a123f3daf2c70bfbf3d0ed0abdb7a0e109f0dcd0b103bf92b5cb03a5c9c5bb028ca4d3ad46000a01a501a9e7ab03000901a501bce6a703000501a50194d4cb7adde728f4cd20eff718c5fb0f000701a501c0ed02000b01a501cd01001a01a5018d010100000e8702000dd32beb098603a4a9b2e3f901fc98eba2af01848d81aab13c85f4fbff2483c697990c8197b2b30ac286ffbf09f58ac3ef03c0d7d59503a783c1a5028d9afff3019197bac543e0a3ed26badbb512bd95b509d6f2eb05bf9bb902d1f0e3019596957b93f92986d320eff718d0e576000701a101c2b302000901a1011e0dd303001a01a10186010200000e8102000dd92bf1098603a5e296ba8b01fd87daa2ed0184c78adbb33ca0a7e3dd2493b1bbeb0c86bb93f90ac6d6de9d350006019f01c29cf4df040006019f01b5f5e3ab040009019f01c7b2cb030009019f01c1879d0195d7df018d908f5cfdf52998d918dbcf140007019f01c3f9020009019f011d0dd9030019019f010e8001020000010700810dfb02000ddf2bf7098601fdf6c9a3ab018581948cb53cbadacbbb24a39ce0bd0c8bdef5bf0acba6bcfb07f8a499e303c3e294a902d2e1b3a101b6c5bcfd5cb1eb8930b2be9718d293dd0d99b3ef0694b1e703c2cbfb019699a9018dcdf95cfdf529aadf18e6b90da4a306c9cb03c5bf01e5c3789d36d320e51c0ddf0af70aa70983038101e701a5694d372321150f0b07050301130dfa010201a3003f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block60 (.nil))
      26 2242 0x100b03210f1813031a1203030d0202020101030114000000120103200e37051003170a0d02010e27000b01e401912aa90986208e8fdef3b113a289b8f8b708e0f8d4889906b68392fdbd02f5d2f1adb301e09890e88575b7a7a49b35b0b4e1f52083b9a1930ad6bde0b109acca88b508e893d8c5038eee82e702f886c89701efa8b4f16ce3e9bf5a000501e401a1a39503000901e40197858303000501e40184cde770d0a124bf9120eff715f2d70f000701e401a8d302000601e401d520e5220c9106001a01e4018f0101000014040e081802130530020d01081200050c830101210b071e1502011810080f060102011011000b01de01972aaf0986209e80a7a6f713abccfdfde108e5a2ff8acf06b999d4d4cb02f78bd583c501e186ffe8c375f1b0d59d35cae7c9d32093a4c5e50adbe1c1f709b199e79308ecc1cc830390b3a2b102f9c0c48101f09ee1b76d99cf995a000501de01b39ab303000901de0199ccf503000601de018fb170d0a124d19720eff715fdc10e000701de01aaa502000501de013cf320e5220c9707001901de0110850101000011070a1c0a0427051818031202020e0000000310020d5203450201020a23000a0fe7010c9f2ab7098620b396b2c0ff13b8a784da9908eb868de39706bdb7d6f3b302f98284cbdd01e29ae993eb76bee7ebf535ee80d3fb20a8b3cbfd0ae2e6c3ff09b7aee5bb08f2a9bbab0392baa1e902fbb8beb901f1bcc7bf6de1ac915b000501bb01cb8edb03000901bb019d828d03000501bb0185e6e970d0a124e99f20eff7168bf90f000701bb01acbd02000601bb019b20e5220c9f06001a01bb01f701000504a501f102000ca32abb098620bde1b88e8313bed48888b508edf7d58fbb06bfc6d882e702f9fd9cafe901e2e4dde9bf76e5c3b7a135ffcd998f20b2fb8f890ae6a9858309bab9a4cf08f59db2ff0393bde1c502fcb4bbd501f28bbac36e859acd5e000501b801d788ef03000901b8019edcd903000601b80192c570d0a124f5a320eff71693950e000701b801adc902000601b801af20e5220ca306001a01b801f001000605d401ab2ac3098620d2f7c3a88b13cbae8ee4ed08f3dae3e88306c3e4daa1cf02fbf3cbf88101e3f8c794e777b2facdf936a2e6a3b720c88a95a10aedae878b09c0cea2f708fb85a2a70395c4e0fd02feacb68d01f3a9a0cb6eccf7c55a000501b201eefd9703000901b201a291f103000501b20186e9fd70d0a1258dab20eff716a1cd0f000701b201afe102000601b201d720e5220cab06001a01b201e301010000000caf2ac7098613d1db92938908f6ccab94a706c5f3dbb18302fceee3dc8d01e4c2bbeabb77d9d699a536b4b2e8cb20d2d1d8ad0af0f0c88f09c3d8e28b08fdf999fb0396c8a0d902ffa8b3a901f3f893cf6ef0e68143e0a3ed24faf7ab63000901b501a3ecbd03000501b5018795d970d0a12599af20eff716a8e90f000701b501b0ed02000501b5013deb20e5210caf07001a01b501dd01000508ce01c702000cbd2ad5098613e7f8ddf4eb0980d9e4efa506cda89fa6f903809df6fab701e6c59496a178e196e0ff36f1fedad120f7cc83970afd99abdd09cebdbf9109888efce1039a94bfdb0382daa9cb01f68ca69d6feea8d358000501b501a4e2f103000901b501a9e9c703000601b501aedb70d0a125c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501c601000504b201c102000cc12ad9098613eea5e1a3870983cbac9bc906cfb7a0b6ad0381998edec301e78f88ebf57987f2acab3783cb9fe5218293c6a30b80dbece109d1c7fea5098b82f4b5039b97ffb70383d6a6e701f6db99a17092978f58000501b201b0dd8503000901b201abc49303000501b20188dab770eec325cfc120eff716c9a70f000701b201b5e302000601b201c520e5210cc106001a01b201c001000604b201c72adf098613f7e9a6a8b10987f5d79dff06d2cde28dbb0382d1f2b4d501e7fdf7ecb379c1fbddad379dfe87c32191feeaf50b85ffcea709d697dd83098fb0e7f3039cdd9f81038590a2d101f7d1c5e770c7fce954000501cb01c2d4a303000a01cb018c8502000601cb019c8171a4d525e1c720eff716d4910e000801cb01b501000601cb01e320e5210cc706001a01cb01b7010100001818151803090a03012f110801010e14000705d6010fb502000cc92ae1098613faffe7ffbf0989aebaf49106d3d5a2d59503838fbea6db01e8a2f2979d79d5a9c38337a6e4aa8d2197a2ccbb0b87e0eee909d7dcfccd0990eae3dd039d9efeef0385cea19f01f7f8ffa970d9f48759000501b501c8d1ad03000901b501aef9ab03000601b501b1ef71b6db25e7c920eff716d7df0e000701b501b7fb02000501b5013eed20e5210cc907001a01b501b4010200000faf02000ccd2ae509861481acebaddb098ca082a0b506d5e4a3e4c903848ad68ae701e8ece6ecf179fc858eaf37b8b0efa121a1ea8fc70b8ba3afed09dae7bbe10993dedbb1039ea2becb0386ca9ebb01f8c7f2ad70fde2c35e000501b201d4cbc103000901b201b0d3f703000501b20189ddcb71dae725f3cd20eff716defb0f000701b201b98702000601b2018120e5210ccd06001a01b201ae01000502e7010cd32aeb0986148af0b0b3850990caada2eb06d8fae5bbd70385c3b9e0f901e9dbd5edaf7ab68ebfb137d2e3d6ff21b1d5b4990b90c791b309dfb79abf09988cceef039fe7de950388849aa501f9be9ef371b3c89d55000501b501e6c2df03000901b501b39be903000601b5019f957290f92685d320eff716e9e50e000701b501bad902000601b5019f20e5210cd306001a01b501a5010100000fa302000cd52aed0986148e86f28a9309928390f8fd06da82a683b103868185d2ff01ea80d098997ac9bca58737dbc9f9c921b6f995df0b92a8b1f509e0fcba890999c6cad903a0a9be830388c298f301f9e5d8b571c5bfbb43e0a3ed25ecbfe912bd95b509d6f2eb05b4898f02d1f0e3018ab58372a2ff268bd520eff716edb30da4a306c9cb03bb9f01e5c3789d3fa920e5210cd50af70aa70983038101e701a5694d372321150f0b07050301130fa2010201b800310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block61 (.nil))
      30 2616 0x11e502000bab29c309861e809690878b12808da39ded0897a8f8df83068084b6b4cf02dd8dd2f58101d1bbb1dfe76ddc87e2f931efd4feb71df699b2a109fcdde68b08ddfebdf7089e87ada702f4d4e9fd02dfad8f8d01dfccbfcb5b000611eb01c4959921f0b89714a9eec10a84f98f04ebbef102deb8a77bf2fd70d0a1228cab20eff714bacd26000701bb018ce102000601bb01d71ef5220bab06001a01bb01e401000a068101ad29c509861e85bbd2edcd1283a3e4f4fb0898e1dcb59506818bf6fca902ddcb9ee78701d1e0ac8ad16defb5c8cf31f8bba1811dfbbd93e709febf86cd08dfc3ddc1089fc1a99102f596c9eb02dfeb8ddb01dff3f98d65e39fe346af82df21f6b5a11398baf70a86dbe904ecac976e000501ba0188eb70d0a12292ad20eff714be9b0e000702f5018da701e5c371ad38e11ef5220bad0e001a01ba01df010005068201d102000bb329cb09861e95ac9ba193128ce7a9faa5089d8c87b7cb0684a2b8d3b702df8482bd9901d2cf9b8b8f6ea9bef9d13292ee88df1e8ba8b8b90a83e2e89308e493bc9f08a3ef9ccf02f6dbe9b502e1a589c501e0eaa5d3669985bd46d49bc12288acbf13a2cda90a8c83f704eef48902d1f0e37ccab570d0a122a4b320eff714c9850da4a306edd7038ef901efaf789d38ff1ef5220bb3019a001a01bb01d0010005068301b502000bbf29d709861eb58dac889f129feeb484f908a5e0ddbcb7068acfbc81d302e1f5c9e9bd01d4acf98c8b6f9dd1dbd532c7d3d89b1eaaff81dd0a8eaaab9f08edb2f9db08accb83cb02f9e6a8c902e499819901e2d6fedf5a000601d1019ecd8522ac9afb13b6f28d0a96d49304f483ed02d1f0e37dcdc970d0a122c8bf20eff714ded926000701d101929d02000601d101bb1ef5220bbf06001a01d101b4010200000603011813280d300c07020101020e14000708f801119f02000bc929e109861ecfc8fa88e912afdefcb8bf08acfccfeb91068ff4fee89502e4a9c5a3db01d5e5dce29d6ffeb6d88332f3d3858d1ec5b1e9bb0a9790cde908f58d97cd08b3eceedd02fcaf87ef02e6cefa9f01e49c9ea95b000601bc01dccbd322ca8cad13c7e68b0a9fc1d504f8a6ab13000501bc01baef70d0a122e6c920eff714f0df0e000701bc0194fb02000601bc01ed1ef5220bc906001a01bc019e01020300070c95010bcb29e309861ed4eebcefab12b2f5be8fcd08aeb5b3c1a30690fcbfafef02e4e79195e101d68ad78d877091e4bdd932fcb9a7d71ecad5cb810a98f1eeab08f6d2b79708b5a6eac702fcf0e7dd02e78cf8ed01e4c3d7eb57000501bb0147e8fec922d089b713cb96f10aa1a4af04f993d114000501bb01d0dd70d0a122eccb20eff714f4ad0e000701bb0195c102000501bb0139f71ef5220bcb07001a01bb019901010000119102000bcf29e709861edfb9c2bcaf12b9a2c1bde908b1a6faedc706938bc0bfa302e5e2a8f9ed01d6d4cbe2db70b8c08985338e85eceb1ed59d8e8d0a9cb4afaf08f9dcf6ab08b89ae29b02fdf4a7b902e888f68901e592caef60000601bb0181e4b522dc83cb13d1f8bd0aa4e9e304faee9d02d1f0e37efcb970d0a122f8cf20eff714fbc926000701bb0196cd02000601bb018b1ef5220bcf06001a01bb019001000501bb018d02000bd129e909861ee4df85a2f112bcb98394f708b2dfdec3d90694938186fd02e69ff4ebf301d6f9c68dc570cbedeedb3396ec8fb51edac0efd30a9e95cff108fba295f508b9d4de8502feb687a702e8c6f4d701e5ba84b15a000601bb018e97ab22e280d513d5a9a30aa6ccbd04fbdbc313000501bb0192a770d0a122fed120eff714ff970e000701bb01979302000601bb01951ef5220bd106001a01bb018c01020000118502000bd529ed09861eefaa8aeff512c2e686c39308b5d1a5effd0696a28296b102e79b8ccfff01d7c3bae39970f2c9ba8733a8b8d4c91ee588b2df0aa1d890f508feacd58908bcc8d5d902ffb9c78302e9c2f1f301e688f7b560000601b801a6fd9722edfae913dc8aef0aaa91f104fdb68f13000501b801be8370d0a1238ad520eff71586b30e000701b801989f02000601b801a920e5220bd506001901b8011184020006038c01db29f309861eff9ad3a3bb12cca9cbc8bd08b9fbd0f2b30699b8c3edbf02e8d3f0a69101d8b2a9e3d771acd2eb8933c2ebbca71ef4f3d7b10aa6fbf2bb0982fcb3e708c0f6c9970380fee6cd02eafceddd01e6ffa3fb56000501d30148cc95f922fff28713e69da10aafb9ff04fffe8102d1f0e37fffcd70d0a1239cdb20eff715919d27000701d40199f102000501d4013ac720e5220bdb07001a01d401f7010100000f04040105283002191402010f0503031016000704d80110df02000be729ff09861f9efbe48ac712dfb0d5d39108c2d0a6f79f069fe5c79bdb02ebc5b7d2b501da9087e4d372a0e5cd8d33f7d18be31f94caa0d50ab1c3b5c7098c9bf1a308c9d2b093038489a5e102edf0e5b101e8ebfd875b000601b90196c7bd23a3e0c313fac2850aba8a9b05858de513000501b9018182e170d0a123c0e720eff715a6f10f000701b9019d9502000601b9018320e5220be706001a01b901de0100050696010bf32a8b09861fbedcf4f1d312f2b7dfdde508cba4fcfc8b06a692cac9f702eeb6fefed901dbede5e5cf7394f8af9134acb6db9f1fb4a0e9f90abc8af8d30995bbaedf08d2ae978f038793e4f502f0e4dd8501ead8d69357000501b90149e0f98123c7ceff148ee6e90c000501b9018a9dc903000601b90185f570d0a123e4f320eff715bcc50e000701b901a0b902000601b901bf20e5220bf306001a01b901c701010000000bfb2a9309861fd3f3808bdb12ff91e6ba9d08d1888bd4d306aab0cce8df02f0adaec6f101dd81cf90f773e2afc5e934cfcfe5c71fc9aff0910ac38ffadb099bd0ad8708d89686b703899ae4ad02f2dcd7bd01ebf6bc9b5d000601e90192c4d923dfc3a7149caa810b000501e9018dd2e103000501e90182ddad70d0a123fcfb20eff715cafd0f000701e901a2d102000501e9013be720e5220bfb07001a01e901b7010100003c10022b05060802020203030c00000005010301181e121401032b02010e070401011228000702ff01010700810000000c872a9f09861ff3d490f2e7139298f0c4f108d9dce1d9bf06b0ddd096fb02f39ef5f39501dedfad91f374d6c2a7ed3584b5b5831fe986b9b50acdd7bde709a4efeac308e0f1edb3038ca5a3c102f5d0cf9101ede395a7019197bac54adcf69d2483b1e36b000901bb0192e2c503000501bb0183e0c170d0a124a18720eff715e0d10f000701bb01a5f502000601bb01a320e5220c8706001a01bb01a101010000109702000c8d2aa509862083c4d9a6ad139bdcb5ca9b08de878cdbf506b3f491ee8902f4d7d9c9a701dfce9c92b17590cbd8ef359ee89ce11ff8f1de870ad2fb9fad09a9bfc9a108e59fe0f1038deac38b02f78acafb01eed9c1ed6cbffb8343e0a3ed2495a98112bd95b509d6f2eb0595aab702d1f0e30184a28b70d0a124b38d20eff715ebbb0da4a306c9cb03a7c701e5c3789d3cc120e5220c8d0af70aa70983038101e701a5694d372321150f0b07050301131096010201be00370101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 156 0xfa70200050601a501000506019d020100000f8f021a21071804043d0d08050f8d020300000ef31a00050601eb0100050601e50100052301e302018907181205010b06020201010118150c0404070114050200000ec51e00050601c10100050601bf0100050601b30100050601a50100050601a301000506019701000506018f010005060189020100000e81020100000dfb02010f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block63 (.nil))
      37 232 0x11870200050601f90100051f01e10208144701080f191802020d0105020e0510df0203000010c91a00050601bb0100052001a302700105010129062f0119070f01010d080103121500051e0199020100001091021d0201010252083401010e0402020202180005320110870201010c1b08022b0201010116022401040404121600051801f9020f011520141601011811070d0701030110050200000ff31900050601e50100050601df0100050601c90100050601c30100050601b9020100000fb7021203060130220209022a070906020202030112050fb5020300000fb102012600490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block64 (.nil))
      28 234 0x12d7020102030403110718124e260a12052a08100512d51700052301af0100054001a502150601111e01110601153002010e04030301120512a31800051d019f021713050111070413120711041b02100301031205129d0203000012950201000012852400052901f1024104011a1502190e010202020318180c0302010102020101180511ef1e00053501e70100050601e10100050601d30100050601b70100053c01a1021d06171a0c0211090102020219180e0703011205119f18000519019d0216041802181512020716130415070e05119b02030000119302010000118f02012200350101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1399,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xfa90200050601a501000506019d020100000f8f020902020d0e180f09304103043016020110050f8d020300000ef32200050601eb0100050601e70100051a01e302091919270402032a0f020d010c050200000ec51500050601c10100050601bf0100050601b30100050601a50100050601a301000506019701000506018f010005060189020100000e83020100000dfb02010f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1399,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block66 (.nil))
      37 243 0x11870200050601fb0100051f01e10234062205031401031818050903080e0510df0203000010c91a00050601bb0100053001a50201a5020106120b06030201013015040e0510a3020a0205041b240a0c0c2f0c0404080e050400001099020100001093020d04191d01040a1d0201011702110709070912050200001087020c0120112802010202192101060107015c00061801f9021f0a1b0b0d040103023001090703040210050200000ff31900050601e50100050601df0100050601c90100050601c30100050601b9020100000fb702190810183a0d01020806060101010e050fb5020300000fb102012200490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block67 (.nil))
      28 237 0x12d702070501011205011132020211081111070701120512d51900051b01af0100053401a5020a07300502600a0902040a0512a310000519019f02151e011811150a17011a0d0603010e05129d0203000012950201000012852000051d01f1020618073c1b021a08090203010c0511ef1200052301e70100052301e3020101182f010d0103020201021c0d1a020301120511e11800052701d30100050601b70100053e01a102150404032d03590401011202030101011005119f1600051d019d020502020202160102110718581e0c0c2a01081205119b02030000119302010000118f02012600350101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block68 (.cons rankEight1155Head1319component_02Block65 (.cons rankEight1155Head1319component_02Block62 (.nil))))
      19 1329 0x2260c2e0309030b011305190c0d000b03a50181299909861d9182959ea111bdb4bff8c70cbe939bb1c507f980cbce8905e9e6ead2ed02d380999a8301cbb3a8dcb56ac5c68beb30b6f1a8a51d87aab1e309d7e3bba108bdd0a6e507ffc684f502e9f08cf702d597aca701d99087e101929ca5a348b082cb20f2f5c513dec6c30aabb79d069a839102e8f7e578a7f771b7a763aa83218e8120eff713eee70983e906cfcd0381a301e79571ad37851ef5240b8101a0001a01c801d3010100000107008112ad02000b8f29a709861db688e8ebef11d3d28bdaa90cce83e3e58b08838e85a98705f19baec8e302d6afacb8ad01cdb681889b6bcd86d3c530f4bd9aab1daca4dccd09e48c9eef08c8b583eb0889dbe7db02edbcabf902d8c9a2c901dba49aaf0193d6a18d498c88e5219ce18b13f7d3ed0ab8cab306a1f4ff02ecc2eb79c0f972c7c964a8ad21b88f20eff7148889098fa706c9cb03858d01a2000601dd01cb1ef5240b8f06001a01dd01ac010200001a0901151109012b040117190908040101021218000a07ef010b9329ab09861dc0d3eeb8f311d9ff8f88c50cd2c8c1cf9f0885ffccd5ab05f3aaafd89702d7aac49cb901cdfff5ddef6bf3e29ef1318689dfbf1db6ec9fd909e7cedff308cbbfc2ff088ccfdfaf02eebfebd502d9c59fe501dbf38db301948bb29949a6af9121a8db9f13fee9f90abcaba706a495c302edc5ff79ecd572f0e564ccb921c49320eff7148fa50992cb018f000501d6019901000601d601df1ef5240b9306001a01d601a101010000210f2c3202020c0601040a10000704d701129d02000b9529ad09861dc5f9b19fb511dd95d0dfd30cd4eaf0c4a90887b8b0abbd05f4b1f09ff102d7e8908ebf01cea4f088d96c879084c7318ef082891dbc90819f09e9b080b508cd84e2c9088e89db9902ef81cbc302da839eb301dc9ac6f50194a5fadf49b3c2a721aed8a91482b4ff0abe9be106a5a5e502ee87c97a82c37385b364debf21ca9520eff71492f309949d06c9cb0386df0199000601c101e91ef5240b9506001a01c1019c01000504d1010b9929b109861dd0c4b6ecb911e3c2d48def0cd9afceaebd088aa9f7d7e105f6c0f1afa502d8e3a7f2cb01ceeee4dead6cadebcff331a0bcc79d1dc6d7c4ab09ecf2c1b908d08fa1dd0890fdd2ed02f0858b9f02daff9bcf01dce9b9f90194db8beb49cde8d321bad2bd1489cb8b0ac1fcd506a7c6a902ef8add7aae9f73aecf6582cb21d69920eff7149a8f0997c106c9cb0387eb0195000501be0137fd1ef5240b9907001a01be019101010000128302000b9f29b709861de0b4ff9fff11ed86999399088ed4a2da9705f9d7b386b302da9c8bc8dd01cfddd3deeb6ce7f580f531baefaefb1dd6c2e8fd09f296a2ff08d4df80bb0895abc6ab02f1caaae902dcb997b901dddfe6bf0195aae5bd49f5a29521ccc9db1494ac9d0ac7ce8306aaf78f02f0cfbb7aefe973ecb965b8dd21e89f20eff714a4f9099cb706c9cb0389bd0198000601d2019b1ef5230b9f06001901d20112820102000015032d0202012d07200b01190c13000701c30111ef02000ba729bf09861df5cb8aba8711f9e09fefd10894b7b1b2df05fdf5b5a59b02dc92bb90f501d0f1bd8a936db5ac97cd31de88b9a31debd1ef9509f99ba58708daf3fee3089b93b5d302f3d1aaa102deb191f101defdccc701969587d54aa9eeed21e4be8314a2d8b50acf8feb06afb89702f2d5e37bc7a174bef16680f52280a720eff714b3b109a2ff06c9cb038bd501e5c371ad38c31ef5230ba70af70aa70983038101e701a5694d372321150f0b070503011311ee010201bc001f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2298 0x604020311150901018b0202171a0c0c01100000000d2803061815010118010a0e18010e24000a14df010cff2b85098614aee2d2c4ab09a0f2d487e506e4f69bc1b9038afbc6d7f701ecfdaab4e17c90f1d2bf38b69cb19121edaad0d70ba4b8f09d09f0ecb5d109b887f38b03a5cee79b0392d7fbd901fcfc8add51000a01b301aa89b103000a0ded01ef8702000601b301969b759dfd2789ff20b9e517b9990e000701b301c6dd02000501b30140fb20af210cff07001a01b3018b01000601b301832b89098614b5859af6ff09a3dfbae4d106e781dea7d5038bf593cc9b01edc6a5addd7cb78dbcc338c7cbf8cd21f7e0e1fb0ba7f5cba909f3f1eb8d09bafbeadf03a6d0ceaf0393d3f8f501fdc9fbe950000a01b301b5ef02000a08b601bec6eb03000601b301c1af75c28927968320b9e517c0b50e000701b301c7e902000601b3018f20af210d8306001a01b301850100060cba01852b8b098614b896bf90a909a595ee938706e887bfdae3038cb1fa86ad01edeae2ea9b7cca9bb1c538d0a3dcab21fcfbeacd0ba9d3f8ef09f5b4c5eb09bcb5e6c903a791c1f9039491f7c301fdf0f4af50000a09df01bbe38b03000a0caf01b2dd02000501af018cd6f975d48f279c8520b9e517c4830f000701af01c8af02000501af01419920af210d8507001901af010f8302000502db01e502000d9d2ba3098609b6a2d6c08f06f4ccd0c08b03928bc7c08501f1a0c4c0837eafc2addd39b8c1899322bbc0d2a50bbec09bb70a87d586d309cdedb4c103ad9cacf10399f9e6eb0281c49af77587ddd952000501ac01a2aca103000901ac01c9c1b503000501ac018ed9f177acd727e49d20b9e517efab0f000701ac01cef702000601ac019120af200d9d06001a01ac01e401000608b001a12ba7098609b98fbd9cfb06f6d893a6a703938594b4a901f1e9bfb8ff7ed5de97e139c9f0d0cf22c5f6e3c90bc1fcf6c30a8adabc8f09d0e1ac9503ae9e9485039af5e4870282928c8375ab918d4e000501af01adcef503000901af01cb999903000601af01858577d0e327f0a120b9e517f6c70e000801af018301000601af01a520af200da106001a01af01df010100000edd02000da32ba9098609bac5f0cbb106f7ddf4d9b50393c1faeebb01f28dfcf5bd7ee8ec8ce339d2c8b4ad22cb91ec9b0bc3dba4890a8c9d96ed09d29ba7ff03aedf87cf039bb3e2d50282b984c975bceae758000501c801b3a09f03000901c801cc858b03000501c8018f9acf77e2e927f6a320b9e517fa950f000701c801d0c902000501c80142af20af200da307001a01c801dc010200000d0c011602271b040112071812040102101600070ca2010ed102000dad2bb3098609c1d5f1b3bf06fcfadbd8fb0395f1fb919501f3c4b0a3f37fc8b1d5ed39fdffa78322e59997b50bccb387e70a93eadcc309d9bd939103b1a3c9c1039de9dbdb0283fbdfa74f000a01b101cfb6f103000901b101d0a0c503000501b1019086c178bd872894ad20b9e5188c9b0f000701b101b8cd02000b01b101ad01001a01b101d001000501b101c302000db92bbf098609ca9ca5ca8307839da48bcf0398dee1ee8101f59fa18ee70180bb8593f93ab28dfdb72384bbcba10bd6e9998b0a9cfafcf709e298fa8d03b4a8fefd03a0ddd3af0285e5b2cb4f000a01b101f19eed03000901b101b4dfeb03000601b10187fd79a9ab28b8b920b9e518a1ef0e000701b101bbd902000b01b101b901001a01b101c201000501b101c102000dbb2bc1098609cbd2d8f8b90784a385bedd03999bc8a89301f5c3decba50180ce9388fb3abae5e1952389d6d3f30bd8c7c6d10a9ebdd7d509e3d2f5f703b4e9f2c703a19bd1fd02868cab914f000901ab0125f6f09704000901ab01b5c6f103000501ab01919dc779bbb128bebb20b9e518a5bd0f000701ab01bc9b02000901ab01200dbb03001a01ab01c001000505aa01b502000dc52bcb09860789bfecbea3039bcbc8caed01f6fa91f9db0181add8d2853ae69cd3eb23a3ddff8d0be19faaaf0aa68b9dab09eaf4e18903b7aeb4b903a3d1cb830287cf85ef49000a01a8019386e903000901a801b9ca8f03000601a80189b97a95cf28dcc520b9e518b7c30e000701a801bee502000b01a801c501001a01a801b401000605a001cd2bd30986078dd6f28adb039dbee2b3b501f88c87ebd30181fa90a68d3b88fbe2e323b8caa1d50be898e0c70aac9688a309f0dcd0b103b9b282e103a5c9c5bb0288eae88745000a01a801a9cc9103000901a801bce6a703000501a80192dfe17adde728f4cd20b9e518c5fb0f000701a801c0ed02000b01a801cd01001a01a801ab01010000000dd32bd909860790e896a485039ef595e1eb01f8f9c0a18d0182b3ba85933ba3838dfd23c89bbbcb0bedb3e9990ab0de98bd09f58ac3ef03baf4ddbf03a783c1a50289dfd1d94c000a01af01bac08f03000901af01bf9bb903000601af01a0bf7b93f92986d320b9e518d0e50e000701af01c2b302000b01af01d301001a01af01a501010000010700810e9f02000dd92bdf09860793f9babdaf03a0abc990a101f9e6f8d6c70182ece3e4993bbd8ab99723d7ecd5c10bf2cef1eb0ab5a6a8d709f9b8b7ad03bcb7b89d03a8bdbd8f028ad4bbab018fa8adcf42f0d9c726cbb48d60000801a40105c1d0cb04000501a40193e19d7bca8b2998d920b9e518dbcf0f000701a101c3f902000901a1011f0dd903001a01a1019e010200000e9902000ddf2be5098603a1e1fcbed701fad4b18c810183a68dc39f3bd791e4b123e7bdefb70bf7e9fabd0ab9eeb8f109fde6aaeb03bdfa92fb03a9f7b8f901ffc7d5af79cfedf34d0005019201c18c9903001101920194a1fb5cfdf529aadf18e6b90c0007019201c5bf0200090192011d0ddf03001a0192019801020000000df12bf709860184d28ae0b13ca5a7e5ff2496b1bd990c87bb94b30ac7c6e9bf0a8af085a503c2c2a39503aea5acb7028296b4a17aef959d42f0d9c724f0f597129ede9f09c6fac104abf1ef02cdc4a90195e4955cfdf529e0f11986f70da4a306bee103ca9101e2c976d735f920af1b0df10ae50aa70983038101e701a5694d372321150f0b07050301130e85010100000dff0201030f0110100d03100b020b0106010110050dfd02031d0c470c0102010c0f050d03010e050dfb020501c3003b0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block70 (.nil))
      32 2647 0x10b902000c912a9709861fd99ee8e0931382ac8bd3a508d2c2cb8ecb06abb9aec6b702f0ebc3da9901dda6f5b68f73f5f4aed134d8c0c3df1fced9f5b90ac4f3a793099d97b79f08e893d8c50389dd92b502f886c89701ec9ea4d36bb0d6bd5f000501b801e5c7bf03000901b8018ec18903000501b80182f3b56f96e324bf9120b9e515f2d70f000701b801a8d302000601b801d520af220c9106001a01b801b801000610a201972a9d09861fe8f59ddee5138bdff89fa308d6e5e599ed06aecad2dfe102f2a1f788cf01de94adebc974af9e8dd734f2c7eef91fdeab8faf0aca8eafe509a1dfc7b908ecc1cc83038b9fed9302f9c0c48101ed938ea56be5e3cb42f0d9c723f7a19962000901b8019184df03000501b80183b4936f96e324d19720b9e515fdc10f000701b801aaa502000501b8013cf320af220c9707001a01b801ad0100061384019f2aa509861ffde8b9dcfd1398a58984cb08dcbfb2d3c506b2e1d8ac9902f49590f19701dfa6a3ddc174fbd5e1df3595a6fdf11ff397b1f70ad187e5fd09a7eab2b108f2a9bbab038da3bbbb02fbb8beb901eeaef0bd6caccab35a000501bb018eee9103000901bb0194b4a703000601bb018abb6f96e324e99f20b9e5168bf90e000701bb01acbd02000601bb019b20af220c9f06001a01bb019f01010000109902000ca32aa909862088a287dc89139ec7d1b79f08dfac99b0b106b4ed9b92b502f58edde5bb01dfef9ed6bd75a1f1cbe335a6d6c5ad1ffdcdc39b0ad4c4c18909aaefe7ed08f59db2ff038ea5a2cf02fcb4bbd501eefce1c96ccffde764000501bb019ad4cd03000901bb01968c8b03000501bb0184b5cf6f96e324f5a320b9e51693950f000701bb01adc902000601bb01af20af220ca306001a01bb019801020000108b02000cab2ab10986209d95a3daa113ab8ce29cc708e585e6ea8906b984a0deed02f781f7ce8301e18194c8b575eea99feb35c9b5d4a52092b9e5e30adbbdf7a109b0fad2e508fb85a2a70390a8f0f702feacb68d01f098c3e16d96e4cf64000501bc01b2a1c503000901bc0199bbd303000601bc018bf76fa881258dab20b9e516a1cd0e000701bc01afe102000601bc01d720af220cab06001a01bc018a01000a05f101af2ab5098620a7cef1d9ad13b1afaacf9b08e7f2cdc6f506bb8fe3c58902f7fbc4c2a701e1ca8fc1b17694c589ef35dae59be1209ceff7870adefad2ad09b48088a108fdf999fb0391aad88b02ffa8b3a901f0e6b4ed6dba98835a000501cb01be888103000901cb019b93b703000501cb0185b78b6fcc8d2599af20b9e516a8e90f000701cb01b0ed02000501cb013deb20af220caf07001901cb011083010100001301082815036012031a190414011400080681010fed02000cbd2ac3098613c7a8a880c108f1efb58bef06c2b88daaeb02fba591d9a501e3c9bde8e3779aa6bcfd3697cbd5f320c1adb3c50aeb8f919709bed383b309888efce10394f181910382daa9cb01f2f780d76eb68bf959000501b501e7aed303000901b501a186d503000601b501ce9170cab725c3bd20b9e516c28b0e000701b501b4d702000601b501b120af210cbd06001a01b501ec01000501b501e702000cc12ac7098613cdcaf0b39508f4dc9be8db06c4c3d0918702fc9edecdc901e492b8e1df77c0c2a78136a8fb9daf20cbe3c4e90aeecbeca309c1d8b8ef098b82f4b50395f2e8a50383d6a6e701f3c4f1e36ed9bfad42f0d9c724f3958f60000901b501a2deb903000501b50186f9a570eec325cfc120b9e516c9a70f000701b501b5e302000601b501c520af210cc106001a01b501e6010200000fdd02000cc72acd098613d6fedcff9308f8ffb5f3fd06c7d4f4aab102fdd591fbff01e4fff1979977f9ec868736c382c8c920dbb4dedf0af3e6f4f509c6a0c989098fb0e7f30397b5c383038590a2d101f4b9dbb56f8eccbb5e000501b60184eee903000901b601a5a28f03000601b601ba8371a4d525e1c720b9e516d4910e000801b601b501000601b601e320af210cc706001a01b601dc0102000001070081000cc92acf098613da908198bd08fab5e9a2b306c8dad5ddbf02fe91f8b69101e5a4aed3d7788cf9fb8936cbdaaca720e0cfe7b10af5c5a2bb09c7e3a3e70990eae3dd0397f6b6cd0385cea19f01f4e0d3fb6fa0a6955f000501e0018ae28703000901e001a68e8103000601e001cfcd71b6db25e7c920b9e516d7df0e000701e001b7fb02000501e0013eed20af210cc907001a01e001d901010000040102011e13270404011619100202020202120000001c0701181404060f03182f0103160e2a000a08bb010ccd2ad3098613e0b2c9cb9108fda2cfff9f06cae698c3db02ff8bc5aab501e5eda9ccd378b395e58d36dd89f3e320eb85f8d50af981fdc709cae8d9a30993dedbb10398f89de10386ca9ebb01f5aec5876fc3d9c955000501b50196c8c303000901b501a7e5e503000501b50187fae171dae725f3cd20b9e516defb0f000701b501b98702000601b5018120af210ccd06001a01b501d301000502e701cb02000cd32ad9098613e9e6b6978f0981c5ea8ac106cdf7bcdd850380c1f8d8eb01e6dae2828d78ecbfc49336f7919efd20fad792cb0afe9d869909cfb0e9bd09988cceef039abaf8bf0388849aa501f6a3aed96ff8e6d758000501b201a8a29d03000901b201aaa9bb03000601b201bbbf7290f92685d320b9e516e9e50e000701b201bad902000601b2019f20af210cd306001a01b201ca01000602e701d52adb098613ecf7dab0b90982fc9db8f706cefd9e90930380fedf92fd01e6ff9fbecb78ffcdb99536ffe982db20fff29b9d0afffbb3df09d0f3c49b0999c6cad9039afbec890388c298f301f6caa79f708ac0b154000501b501ae95bb03000901b501ab95ad03000501b50188d18972a2ff268bd520b9e516edb30f000701b501bb9f02000601b501a920af210cd506001a01b501c7010100000fbf02000cdb2ae1098613f6abc6fcb709879fb7c49906d28ec2a9bd0382b592c1b301e7ecd7f48579b8f7989b3799f0adf5218fc3b5930b8596bcb109d5bbd4b5099df4be97039cbec6e70389fc94dd01f7bf90f170bfcdbf5e000501b301bfef9503000901b301add98303000601b30191e772d991269ddb20b9e516f89d0e000701b301bcf102000601b301c720af210cdb06001a01b301be01020000000ce52aeb0986148681fbfb89098eafb8aca706d7aba9a9830384e592e48d01e9a38ba2bb7a98bce1a537c5a7a0cb21a9cae0ad0b8deea08f09dd899a8b09a596a9a9039f8388d9038cb28de301f981ebcf57000901b30125ddafab04000901b301b1f4bd03000501b30189fdd973b3af26bbe520b9e5178aa30f000701b301bfcf02000501b3013ff920af210ce507001a01b301af01000501b3010cf92aff098614a5aee5f8ad099ccfb9fcc306e1e4f7a88f0389c593a9c101ec8ff1ffa77bd7c7f3b9389c9585f721ddd9b6e10b9f9de7cb09eca4a5b709b3d9ffcd03a48c8cbd03919dffef01fc87a18b018fa8adcf42f0d9c72698afd7129ede9f09c6fac105baabb102cdc4a9018bd5bd74e7eb26f7f920b9e517aeaf0da4a306bee103c58b01e2c976d740dd20af210cf90ae50aa70983038101e701a5694d372321150f0b07050301130f93010101b0003d0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block71 (.nil))
      29 2306 0xbb329b909861de3d4fff5b911eeffe6acef088fc5dd88e105faaacce4a502dac1f4adcb01cff4ac9bad6cf3e6b2f331c0a2f49d1dd9e1dfab09f3a0cab908d5d88edd08a3ef9ccf02f1f2da9f02e1a589c501ddf882f958000501b80149fdabd321d09fbd1496c68b0a8c83f704e6f29b02cdc4a97afd9f6f96e322a4b320b9e514c9850da4a306edd7038ef901efaf76d738ff20af220bb33c001901b80112810200060de201bf29c509861e8381e9f2dd1281e7bfc4eb08988c919fa50680cd9596f902ddaedb8ab701d1cf9d86a16de6b9f0ff31f4b1cad11df984939709fdd6dbdd08dee8af9108accb83cb02f4f88fdb02e499819901dfe1d69d56000501bb014acb9cdf21f3d2f114abe4f70a96d49304ebf9c702cdc4a97bfedb6f96e322c8bf20b9e514ded927000701bb01929d02000601bb01bb20af220bbf06001a01bb01e30101000011cd02000bc929cf09861e9d91ecf0bb1291bdf4c3bd089f9c9287b30685e9fc96bf02dfdedbad9101d385d0b4d76ec5ffba89329fe8bda71e938bbeb10a86aebfbb08e6b5f4e708b3eceedd02f7bcd1cd02e6cefa9f01e1a4b0fb60000601b801dccbd32291938713c7e68b0b000501b801f0958102cdc4a97ceacd6f96e322e6c920b9e514f0df16000701b80194fb02000601b801ed20af220bc906001a01b801cc01000604c801cb29d109861ea2aed3f0811294cf98dce708a0d2c5b5e90686efddc9cd02e09bc1e7a301d3aa8df1956ed98daf8b32a8c0a1851e98a6c7830a888ced8108e7f8cfc508b5a6eac702f7fdc59702e78cf8ed01e1cba9c156000501d50147e8fec9229786a513cb96f10c000501d501f180f303000501d50180976f96e322eccb20b9e514f4ad0e000701d50195c102000501d50139f720af220bcb07001a01d501c70101000001030914160101181601190b1902080101011218000804c401bf02000bcf29d509861eace8a1ef8d129af1e18fbb08a3bfac92d50688fba0afe902e1958edbc701d3f388ea916effa9998f32b9efe8c11ea2dcd8a70a8bc9c88d08eafe858108b89ae29b02f8ffacab02e888f68901e2999acd5a000601bb0181e4b522a2ece113d1f8bd0b000501bb01f2d8d703000501bb01abab6f96e322f8cf20b9e514fbc90e000701bb0196cd02000601bb018b20af220bcf06001a01bb01be01000504c401bb02000bd129d709861eb28588eed3129e8385a8e508a4f5dfc18b068a8181e2f702e1d1f595d901d497c6a6cf6f92b78e9132c2c7cc9f1ea7f7e0f90a8da7f5d308ecc0dfdf08b9d4de8502f9c09ff502e8c6f4d701e2c093935a000601b8018e97ab22a8dfff13d5a9a30b000501b801f3c4c903000501b801c0f56f96e322fed120b9e514ff970e000701b801979302000601b8019520af220bd106001a01b801ba01020000000bd529db09861ebcbed6eddf12a4a5cddbb908a7e2c69df7068c8cc4c99302e2cbc289fd01d4e0c19fcb6fb8d2f89532d3f793db1eb2adf29d0a90e4d0df08efc6959b08bcc8d5d902fac2878902e9c2f1f301e38e849f5d000601d101a6fd9722b4c6bb13dc8aef0b000501d101f59cad02cdc4a97dec896f96e3238ad520b9e51586b316000701d101989f02000601d101a920af220bd506001a01d101b10101000003180a210410041d1304010b0b030e140007039f0111a502000bdb29e109861ecc958becb112add9baa7b708ac85e0a999068f9de8e2bd02e481f5b8b301d5cdf9d5856ff1fcd79b32edfebef51ec1ff8c930a95ffd9b108f48ea5b508c0f6c99702fc84e1e702eafceddd01e482edf1018fa8adcf48cc95f922c6a09513e69da16c000501ba01f7e08302cdc4a97eace76f96e3239cdb20b9e515919d16000701ba0199f102000501ba013ac720af220bdb07001a01ba01a401020000118b02000be729ed09861eebc1f5e9d512c0c193bfb308b4cc94bfdd0695c0b1959102e6eedc959f01d7a8eabff970e4d095a733a28d95a91ee1a1bfff0aa0b5ead508fd9ec5e908c9d2b09302ff8a97a302edf0e5b101e5ecc19568bcfadb42f0d9c722e9d3c96c000801e30104fce7af02cdc4a97faea36f96e323c0e720b9e515a6f117000701e4019d9502000601e4018320af220be706001901e401118a010200000e0205031817141b012e100a01010e00000016050405181403011518023f010405011029000a0696010bf329f909861f8aeedfe6f912d3a8ecd7af08bd92c8d6a1069be2f9c7e502e9dbc2f28b01d983dbaaed71d7a3d3b333d69bebdd1f80c3f3eb0aaaebfbf90986aee69d08d2ae978f03828fccdf02f0e4dd8501e7d694b969a794f75b000501b8018d86fd03000901b80181eedb03000501b80180afdf6f96e323e4f320b9e515bcc50f000701b801a0b902000601b801bf20af220bf306001a01b801f101000504d7010bfb2a8109861f9fe1fbe59112dfedfdbcd708c2ec968ff9069ff9ff949d02ebcedcdad301da95d19ce572a3dba7bb33f8fafad51f95b096b30ab1e5b291098cb9d19508d89686b70384939b8702f2dcd7bd01e8f1f6d169edfbdf5b000501bb01a4d3f503000901bb01859ea303000501bb018186876f96e323fcfb20b9e515cafd0f000701bb01a2d102000501bb013be720af220bfb07001a01bb01e10101000010cb02000c872a8d09861fbf8ee5e2b512f2d5d6d4d308cbb2caa6bd06a69cc7c6f102eebbc3b7bf01dbf0c287d97396aee5c734ad89d1891fb4d2ca9f0abc9bc3b50995c9f1c908e0f1edb3038798d0c302f5d0cf9101eadbc9f56ad895fb64000501e401c887a903000901e4018aa5cf03000601e40187c36f96e324a18720b9e515e0d10e000701e401a5f502000601e401a320af220c8706001a01e401ca010200002001090c061818180f28050a01020e0000001335141205031a03090c09100c24000701c301010700810000000c8d2a9309861fcee59ae18712fc89c3a0d108cfd5e4b1df06a9adebe09b02eff1f6e5f501dcddfabd9373cfd8c4cd34c790fca31fc4a3e4950ac1b6cc87099a9281e308e59fe0f10388dbaba102f78acafb01ebd0b3c76b8da38942f0d9c723d9e183129ede9f09c6fac1058ce9a502cdc4a90182c8a16f96e324b38d20b9e515ebbb0da4a306bee103a7c701e2c976d73cc120af220c8d0ae50aa70983038101e701a5694d372321150f0b070503011310bf010101bc00310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xfb10200050601950100051b018d0218180190171004050d020105040c050200000f15000578010f850200050601e70100050601e10100050601df0100052301d30206021f13110c5f050d0402010b1c0812070112050ed11800053701c50100050601c30100050601b70100050601ad0100050601a70100051f01a1021128032d08020518180a070403010e050e9f020300000e9b1a0005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block73 (.nil))
      36 187 0x10f5026b03034d2210110402010d0407010e1200052401e50100050601cd0100051e01c1020105191701240a012a01130106010301100502000010bb1900050601af0100050601a101000506019b01000506018d0201000010850700051f01ef0206021f0a0c0e0c5e06140e0a1c150e050fed020300000fe91a00050601df0100050601db0100052001d5021c0b03061c0f1a02020219180c010802010112050200000fcd1b00050601c9020100000fc102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1381,2,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block74 (.nil))
      36 240 0x13ab02011b0311060c012301290601020c0a01100513a902030000138d0216140a18121803030c0c0e090306050c102f00052001e50100052001d9020e0301060e0a172d0102010b04210d0a0101120502000012d31b00050601c90100052101b7023e0a15031206181502010e0906110201100512b50203000012a31c00050601990100050601930201000012830700050601e70100050601cf0100050601cb0100052101c10212070312120c0e1d0218140702110501100511bf1600052501bd0100050601b30201000011a702080303012d03601e1215031617040e0511a502030000118d02012200450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1381,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 162 0xfb102000506019501000518018d024e2319140501090609010a050200000f89020100000f851900050601e70100050601e10100050601df0100051d01d302342b0203150a0e03021203020c050ed11200053701c50100050601c30100050601b70100050601ad0100050601a70100051f01a10202020402013028060101291806020e050e9f020300000e9b1a0005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1381,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block76 (.nil))
      36 208 0x10f5021702181503301105040702090410000601a20110e50200050601cd0100053501c302010201021107240a026c051f16021108100510c102191d02180c0c060704040101012d0c070702120504000010bb3000050601af0100050601a101000506019b01000506018d0201000010850700052101ef020416023015030e1a010403020803040810050fed020300000fe91c00050601df0100050601db0100051c01d50211260208481809010304020401010e050200000fcd1700050601c9020100000fc102010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block77 (.nil))
      36 240 0x13ad021f01060908182c0202013009010c0201100513a902030000138d020a0c020a0b031701120613020201300207010e01143300052001e50100052001d9021a1817012906010414100502010207090601120502000012d31b00050601c90100051f01b902052903170e040619150c010602070e0512b50203000012a31a00050601990100050601930201000012850700050601e70100050601cf0100050601cb0100051d01c1020c091b0b0c18310f0c0e05030c0511bf1200052701bd0100050601b50201000011a7021207041b110717012907170d05040301100511a502030000118d02012400450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block78 (.cons rankEight1155Head1319component_02Block75 (.cons rankEight1155Head1319component_02Block72 (.nil))))
      22 1868 0x1f040c0b02182f011701090f020a08030111000909f50113a902000af728fd09861cc6f4ee83851190f9a8b5830c9eb28acab907e4e5d8988d05dafde2e78102cca1f2ddaf01c7adf884e968b6c4fcb72fbbd9c4991cbdb5dc8f09bf91f48508a886ecd907f8a499e302e2d7cef302d2e1b3a101d4e7e2c561000501ed0146f7f697209f9eb913acabef0a9190f10694b1e702e1e1d975f5f370d0a162cfe520eff720b9e513dce108fbcf06c9cb02fec501e5c371ad36d31ef5240af73f001a01ed01a801020000140519032d0413041702081d0502040110000000150505270d0118173103090308020e28000b03ae0181298709861ce184f180e311a0cfddb3d50ca9cb9e92cf07ebf5d9809b05e09ac9e6c702ced1f3808901c8e4abb39f69968ac5c12fe790b6ef1cd7bd87a909c7e9d7e308afd4b2af07ffc684f502e59c90e502d597aca701d6aabda35c000501c10147b8e9e120bcdecf13be85c90a9ab3d7069a839102e4a5af76e1e571b7a763aa83218e8120b9e513eee70983e906cfcd0381a301e79571ad37851ef5240b813f001901c101138902000609bd018f299509861d85cec1fdcd11b6c8dae4fb0cb9a1d391a107f5f2c0c59505e7c2f3cca902d1fbc0978701cae3d9dad16a9bebf8cf30a3f6f1811cfbfac3e709d3fe96cd08baa7adc10889dbe7db02e8e2b9eb02d8c9a2c901d8bb898d5c000601ed0193d8af20e685a113d6e9c70aa7b19906a1f4ff02e7eac177f8eb72c7c964a8ad21b88f20b9e5148889098fa706bee103858d01e2c971ad37cb1ef5240b8f3e001a01ea01e1010100001903010a0f2e0213020230010d0107010216000504e901030e02020214301a1703250d0c0d000a0aca010b93299909861d90888ffcd911bceba397cf0cbddef4c7dd07f8dfa7a28105e9ceb6b2c502d2f58d8bab01cbacd4d3cd6ac287e2d330b5a6b8bd1d86b0d58b09d7baf1d908bdace2fd088ccfdfaf02e9e4a0ff02d9c59fe501d988fa995d000601c101add3b320f1ebdd13ddf3eb09efd8d704d9b3fb13000501c101a3ff6f96e321c49320b9e5148fa50da4a306dab703869901ea8f76d737df1ef5230b9323001a01c101d501000507ca01d102000b95299b09861d95a4f6fc9f11bffcc7b0f90cbffdc5a2fb07fa95dad0b705ead497e5d302d3b1f3c5bd01cbd192908b6ad595d7d530bdfe9c9b1d8bcbdddd09d9999f9f08beefbddb088e89db9902eaa594c902da839eb301d9aff2df60000601be01bad0f520f7defb13e1b8fd09f1bbb104da9fed13000501be01b9c96f96e321ca9520b9e51492f30da4a306dbd10386df01eab976d737e91ef5230b9523001a01be01d001000603990199299f09861d9fdec4fbab11c69f8fe3cd0cc4bae6d9b707fd82c1ada305ecdfdacbef02d4abc0b9e101cc9a8d89876afbb1c1d930cfade3d71d9681ef8109dcd5faab08c1f4f3970890fdd2ed02eba6fbdd02daff9bcf01d9fde3eb5c000601db01d4cbf92183c5b713e8c3a109f580e504dbf7d102cdc4a978e4dd6f96e321d69920b9e5149a8f0da4a306de850387eb01eb8d76d737fd1ef5230b993b001a01db01c501010000050516020f060315631501181a02110104011218000705f10112b502000b9f29a509861dafb4f9f9fd11cfd2fcafcb0ccb96d8eb910881a5dbb8c505eff0fee59902d5e1f3e89701cd87c5bec16bb4dba0df30e9b58ef11da5d388f709e1f182fd08c6bd83b10895abc6ab02ece9d6bb02dcb997b901daf2cdbd61000501b80148fbc4bf21959f9113f392d709faa8f304debba714000501b801a5bb6f96e321e89f20b9e514a4f90da4a306e1d30389bd01ec8b76d7389b1ef5230b9f23001a01b801b401000504ab010ba729ad09861dc4a895f89511dc988d94f30886ffa8f29d05f48884b1d102d7d58dd0df01ce99bbb0b96c8192f4e7318c949de91dbabfabbf09e8eab99508ccc7eea9089b93b5d302eeeda4e302deb191f101dc8eafd557000601b801afbac721acec891481a79f0a81b3db04e1eaef02cdc4a979fbe36f96e32280a720b9e514b3b10da4a306e6bb038bd501edb376d738c31ef5220ba73b001a01b8019f01010000000bab29b109861dcee1e3f7a111e2bad5c7c70889ec8fcf8905f693c797ed02d8cedac58301cee2b6a9b56ca7aedeeb319dc3e5a51dc4f5bce309eca794a108cfcda3e5089e87ada702efef8bf702dfad8f8d01dcdca0e15d000601bb01c9b5cb21b8d2c51488b1c30a84f98f04e3c2d313000501bb01a6f76f96e3228cab20b9e514bacd0da4a306e8ef038ce101ee8776d738d71ef5220bab23001a01bb019501010000129102000bad29b309861dd3fecaf6e711e5cbf9e0f1088ba2c2fdbf05f799a8cafb02d98bc0ff9501cf86f3e5f36cbabcd3ed31a69bc9831dca90c5b509ee85c1e708d18ffec3089fc1a99102f0afffc102dfeb8ddb01dd8399a7018fa8adcf49d6b38d21bec5e3148bf6d50a86dbe904e4aec502cdc4a97abcc16f96e32292ad20b9e514be9b0da4a306ea89038da701eeb176d738e11ef5220bad0ae50aa70983038101e701a5694d372321150f0b07050301131290010201be00290101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 1918 0xeef02000da12b9f098609b28ef6b78306f1c6d6eccf0390daa7bd8101f0b697d7e77df7e7eaf9399f97f6b722aca7faa10bb9b7fe8b0a839db5f709d0e1ac9503abdf91fd039af5e4870280d2d7cb4f000a01b401adcef503000a01b40186f102000601b4019afd77d0e327f0a120a1dd17f6c70e000801b4018301000601b401a52097200da106001a01b401ee0100090bac01ed02000da32ba1098609b3c4a2c5c906f2cbd588ad039196e0ecc301f0daba8df57e8ae7caab39a7e9a1e522b1bf94a30bbb9586e10a84df80a509d29ba7ff03ac9fd5b7039bb3e2d50280f9b3a14e000a01ad01b3a09f03000901ad01c7f29303000501ad018eb0b777e2e927f6a320a1dd17fa950f000701ad01d0c902000501ad0142af2097200da307001a01ad01ec01000604d201ad2bab098609baceff8ea706f7e4cc93830393c4ffda8d01f28fe69cbb7ee9e6a7a539d2fffacb22cbb396ad0bc3e6b28f0a8ca6f48b09d9bd939103aee2a6d9039de9dbdb0282bafdcf4a000a01e101cfb6f103000901e101cc8abd03000501e1018f9bd978bd872894ad20a1dd188c9b0f000701e101b8cd02000b01e101ad01001a01e101df010100007301010201200c021a0f04021b2b010103011200000006020102021813010311070173030218180c08051430000b09ec01b92bb7098609c38f87e5cb06fe82c1b9b70396afd7f79901f3e9b4e18f7fdbe4e3d13a86e7fedf22eabeb2b90bce94e6930a95b0b29f09e298fa8d03b1e5bbb503a0ddd3af0284a3a3d34a000a01c401f19eed03000901c401b4dfeb03000601c4019cb579a9ab28b8b920a1dd18a1ef0e000701c401bbd902000b01c401b901001a01c401d101000502ec01011b1701060908660e4d010c0c000708a9010ecf02000dbb2bb9098609c4c4b3f49106ff87bfd5950396ec91a6db01f48dd7979d7feee4c3833a8fb9aa8d22efd5ccbb0bcff1eee90a96f1fccd09e3d2f5f703b2a5feef03a19bd1fd0284c9ffa94f000501a8010509ae01f6f09703000901a801b5c6f103000501a80190b1ef79bbb128bebb20a1dd18a5bd0f000701a801bc9b02000901a801200dbb03001a01a801ce01000602d301c52bc309860784a0b6dfeb03999ab094a501f5c383a5e30180cde39ffd3abad082f32389c9cec50bd8c39a970a9eb9f0b309eaf4e18903b4e8d09103a3d1cb8302868bc9d745000a01ab019386e903000901ab01b9ca8f03000601ab019d917a95cf28dcc520a1dd18b7c30e000701ab01bee502000b01ab01c501001a01ab01c301000502d301bb02000dcd2bcb09860788b4afcee3039b8c95d2ad01f6d48cfe9b018199e29dc53add95b0ab239ea6b6cd0bdfb7bcef0aa4c099eb09f0dcd0b103b6eaddf903a5c9c5bb0287a6b8af49000a01a801a9cc9103000901a801bce6a703000501a80191f2f97adde728f4cd20a1dd18c5fb0f000701a801c0ed02000b01a801cd01001a01a801ba01000507f1010dd32bd10986078bc3aaa1fd039cc1c1e0f301f7c0f4a0c50181d2e1bbdb3af789b2b523adec84d30be4ced6f10aa984f8f509f58ac3ef03b8aca8a703a783c1a502889acbb146000a01ab01bac08f03000901ab01bf9bb903000601ab01b3a77b93f92986d320a1dd18d0e50e000701ab01c2b302000b01ab01d301001a01ab01b3010100000ead02000dd92bd70986078ed2a4f597039df6edefb901f8addbc2ef01828be0d9f13b90fdb4bf23bdb1d2d90be9e5f0f30aadc9d7ff09f9b8b7ad03b9edf2d503a8bdbd8f02898edeb3018ebe8bb742bf8def26cbb48d5c000801ae0105c1d0cb04000501ae0192f3d57bca8b2998d920a1dd18dbcf0f000701ab01c3f902000901ab011f0dd903001a01ab01ac0102030007048501a702000ddf2bdd09860791e19fc8b1039fac99fdff01f99ac2e5990182c4dff8873baaf1b6c923ccf7a0df0beefd8af50ab28eb78909fde6aaeb03bbafbd8303a9f7b8f901ffc7d5af78f5d6bb4d000501c201c18c9903001101c20193b4835cfdf529aadf18e6b90c000701c201c5bf02000901c2011e0ddf03001a01c201a6010200000601010b0e0f0918171819190c000000020201021a1107175b16082f0c0c01011026000a03d0010df12bef098601fbe0f8cc970183efddd2c93bf8cdbce723fbc88af10bfec2d8fb0abfdcd4a70a8af085a503bff49c8d03aea5acb7028296b4a17a9487d542bf8def24f0f59746001101980194f58d5cfdf529e0f11986f70c0007019801ca9102000b019801f101001a0198019301010000000df72bf5098601fccddfeec10184a8dcf0df3c92c1bef1248b8dd8f70c83d9f2fd0ac4a1b3b10a8f9df8e303c1b5e6bb03afdfa8a1028385fec77ac8edb344000501990180edc1030012019901b5bb5cfdf529f2f71991e10b0007019901cbd70200090199011c0df703001a0199018d01010000010700810e8902000dfb2bf909860184cedcafc33ca3e495cd2495bc8cfb0c879484a90ac7a4c88d0a9291f0b703c2b6edaf03b0dba5bd0283d0b08b7aec86c742bf8def258bbddd12919b8709bfefd904a8d5d702cbcd810195e0af5cfdf529fefb1998fd0da4a306b9f903ccdb01e1a175ff35d120971b0dfb0add0aa70983038101e701a5694d372321150f0b07050301130e880102019c00310101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block80 (.nil))
      26 2060 0x1304010105022a181302010218170e0503020113000518010202020201020219030f061503710205271908011415000b04e001c72ac5098613c8b2f5a5db08f2aeb5a8b506c2e6a78cc902fbba91e2e701e3d68ad4f177a0f3a6af369acbd7a120c393e7c70aebdbf7ed09bf96a3e1098fb0e7f3039587b6cb038590a2d101f384baad6ebc9ac354000501cf01e9b3c103000901cf01a1abf703000601cf01d5cb71a4d525e1c720a1dd16d4910e000801cf01b501000601cf01e32097210cc706001a01cf01ed0101000009011816011102061104010109101503180112180008069001eb02000cc92ac7098613cbc1eff8f508f3e3e1b6fb06c3eba5a8a702fbf6cb92a901e3faad8aff77b3f385e136a39d82cf20c8ab81c90aedb980c309c0d7ee8f0990eae3dd0395c7fa850385cea19f01f3ab96836ecde78d58000501b501efa2af03000901b501a2979903000501b50186eb8571b6db25e7c920a1dd16d7df0f000701b501b7fb02000501b5013eed2097210cc907001a01b501ea010200000fe502000ccd2acb098613d1dfe59fa908f6ceb9d48706c5f5a1dfe302fcefbdf1ad01e4c2f1f79b77d9f2c4c536b4bfd9ab20d2d9b5cd0af0f391ef09c3db82eb0993dedbb10396c980f90386ca9ebb01f3f8cdaf6ef180a142bf8def24fb808b66000901dc01a3eddd03000601dc0195f971dae725f3cd20a1dd16defb0e000701dc01b98702000601dc01812097210ccd06001a01dc01e401020000060f021b360b04010101210f100205021500050bdd01030302121f1865120630140c0c000a0bdb010cd32ad1098613db8cd598f708faeebdffd906c9849cb2fd02fea4e9fff301e5afd999c57892f1e2db36ceb3dbb520e29f83d30af68aabf109c89fe1f509988cceef03988acba70388849aa501f4ece0b16fa5e5ff55000501b2018cccd503000901b201a6afc303000601b201d6a77290f92685d320a1dd16e9e50e000701b201bad902000601b2019f2097210cd306001a01b201db01000604b201d52ad3098613de9bcfec9108fca3ea8e9f06ca899acedb02fee1a3afb501e5d3fbcfd378a5f1c28d36d78586e320e7b69dd50af7e7b4c709c9e1aca30999c6cad90398cb8ee10388c298f301f593bc876fb7b2c954000501cd0192bbc303000901cd01a79ae503000501cd0187ebe172a2ff268bd520a1dd16edb30f000701cd01bb9f02000601cd01a92097210cd506001a01cd01d701010000020d121701200a04010112062b0203011016000708dd010fcf02000cdb2ad9098613e7c8bfe5df0980c3eeb9f106cd9895a1f5038096cfbdfb01e6c0e2f1fd78def0e0a336f0f988ed20f6fbebdb0afcfecec909cea68bad099df4be97039a8cd98f0389fc94dd01f687cf896fec98a759000501b301a4888d03000901b301a9dccb03000501b30188ac8f72d991269ddb20a1dd16f89d0f000701b301bcf102000601b301c72097210cdb06001a01b301ce01020000000ce52ae3098613f793a585e10987cecb82cf06d2b18caccb0382c4eeabc501e7f68f80c379bdefbd9d379c8fe1d32190efede50b85cff9f709d5edff9309a596a9a9039ccfaab1038cb28de301f7c999b757000a01b301c1b2b303000901b301adf4f503000501b3018997b173b3af26bbe520a1dd178aa30f000701b301bfcf02000501b3013ff92097210ce507001a01b301bf01000601b301f92af709861496a8efc5e50995e484948b06dce2fac1f70387a1ac86d901eae0e79dcf7afbecf79137f2bd939f21c4d7f1f90b96f2d0d309e4fde6df09b3d9ffcd03a1d4ccf503919dffef01faccae9350000a05f101fc86ff03000901b301b6a5c903000501b3018aedf574e7eb26f7f920a1dd17aeaf0f000701b301c58b02000601b301dd2097210cf906001a01b301a301000501b3010cff2afd0986149fd5dfbfb3099a8488bfdd06dff1f595910388d6d8959f01ebcdcebff97bb4ec95a7388cb195a921d49dbfff0b9c89ead509e9c2c5e909b887f38b03a39697a30392d7fbd901fbc0c19551000a01b3018dd3c903000901b301b8e7af03000601b301aea3759dfd2789ff20a1dd17b9990e000701b301c6dd02000501b30140fb2097210cff07001a01b3019b01000504be010d832b81098614a5f3d4e5e7099ceee0dce906e1fbf1cccd0389cfcaf4a301ec9693ac957bdaebd48b389dd3ec8521decbf4830b9fc3fc8109ecc5dac509bafbeadf03a4979e970393d3f8f501fc8df8c151000a01b60199b1a503000901b601babdf303000601b601d99775c28927968320a1dd17c0b50e000701b601c7e902000601b6018f2097210d8306001a01b60195010100000f9302000d852b83098614a982cfb981099ea48cebaf06e380efe8ab038a8c84a3e501ecbab5e2a37bedebb3bd38a6a597b321e3e38e850ba1a184d709ee87a4f309bcb5e6c903a4d7e1d1039491f7c301fcb4d4975a000901d501269fa09304000901d501bba99503000501d5018beed175d48f279c8520a1dd17c4830f000701d501c8af02000501d50141992097210d8507001901d5010f920102000001020101010118137b080c0c092003171000000003020206155a1c0216030a25000a01b4010d9d2b9b098609afa49e99f706efbcdab593038fe1b4ddfd01efedd2ebcb7dd1e8ac95398df59fdb22a1f9c69d0bb5fdecdf0a809aa19b09cdedb4c103aade8b890399f9e6eb028085a09f018ebe8bb742bf8def25a2aca112919b8709bfefd905c5b0ad02cbcd81018df08977acd727e49d20a1dd17efab0da4a306b9f903cef701e1a175ff42912097200d9d0add0aa70983038101e701a5694d372321150f0b07050301130ef3010101aa002b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block81 (.nil))
      27 2018 0xbfb29f909861f88cc96a9a912d1fac0cbff08bcc3a8ffd1069ba8eaeed502e9c18dd59b01d8f3eeccdd71cefcfdc333d2b8e7cd1efea28afb0aaa8baea90985da9a8d08d89686b70381f3b3af02f2dcd7bd01e7c59ee9699fbcc75c000501e8018abeed03000901e80181bfeb03000501e80180a6af6ec4ab23fcfb20a1dd15cafd0f000701e801a2d102000501e8013be72097220bfb07001a01e801f5010100000b2716011916010126020510091200070eaf01070743182d010101020d030302020e0f000f04fa01872a8509861fa7e1e0e9ad12e4d4a0bf9b08c583b1d6f506a1c6e0958902ecabe5f2a701dacdbd91b172c0fbb9ef3486a0ebe11f9dada7870ab4b9e2ad098ee3d8a108e0f1edb30384f6c88b02f5d0cf9101e9adc4ed6a8988835a000501cf01add88103000901cf0186c3b703000601cf01a78b6ec4ab24a18720a1dd15e0d10e000701cf01a5f502000601cf01a32097220c8706001a01cf01dd01010000170307181818240c0e05020411000809be0110d302000c8d2a8b09861fb7acc689af12ee8190b8e908c9a3b682c706a4d5dae8a302ede19280ed01dbbaa4b3db72f9fad88534a094edeb1facf2f58d0ab9d0fcaf0993a8b7ab08e59fe0f10386b892b902f78acafb01eaa1d7ef6abdede15f000501bb01bfa4cb03000901bb0189859d03000501bb0181e7b96ec4ab24b38d20a1dd15ebbb0f000701bb01a7c702000601bb01c12097220c8d06001a01bb01d201000506a201cb02000c912a8f09861fc1deb49edb12f49f85df9d08cc8e8e9fd306a6dfd79fdf02eeda84dff101dc82e99ff7739ffa96e934b1b7c4c71fb7a1a9910abd8b8ddb0996abcc8708e893d8c50387b999ad02f886c89701eaef8f9b6ae186f55e000501f001cb82a703000901f0018adbe103000601f00192ad6ec4ab24bf9120a1dd15f2d70e000701f001a8d302000601f001d52097220c9106001a01f001ca010200000805031404182e02180e080e0104030115000809d10113031d0e0706280301191404030e050101011213000501010701be0100000c972a9509861fd1a999bedd12fdcbf5d8eb08d0ae92cba506a9eed1f2f902f08fb0eeb701dcefd0c2a173d8f9b4ff34cbabc6d11fc6e6f7970ac2a2a7dd099af0ab9108ecc1cc830388fae3db02f9c0c48101ebe3a29d6b95ecd35d000501bc01dccef103000901bc018d9dc703000501bc0182d2db6ec4ab24d19720a1dd15fdc10f000701bc01aaa502000501bc013cf32097220c9707001a01bc01bf0101000001070081000c9f2a9d09861fe68cf5e9b5138a87e0a5d308d683c385bd06ae82cae1f102f28196acbf01de80da9ad974a4f8b2c734edf0f4891fdbc3df9f0ac996cab509a0f6d4c908f2a9bbab038afcf1c302fbb8beb901ecfe90f56bdc9efb65000501bb01f48aa903000901bb0190cacf03000601bb01a8c36ec4ab24e99f20a1dd168bf90e000701bb01acbd02000601bb019b2097220c9f06001a01bb01b10101000010ab02000ca32aa109861ff0bee3fee11390a5d5cc8708d8ee9ba2c906b08cc799ad02f2fa898bc301dec99f86f574caf7f1ab34ff93cae51fe5f293a30accd0dbe109a3f9e9a508f59db2ff038bfdf8b702fcb4bbd501edcbc8a16bffb88f42bf8def23ffe8856c000901bb0192a19303000501bb0183d3b76edfe924f5a320a1dd1693950f000701bb01adc902000601bb01af2097220ca306001a01bb01aa01020000109d02000cab2aa909862085a2c0a9b9139ce1c098ef08dec3cbdce106b4a0c088a502f4ebeec9cb01dfdaa8dfad7596f6eef335a1d8f89d1ffacefbab0ad3c4feb909aa8092dd08fb85a2a7038e80869f02feacb68d01eee6b6f96cc5eab764000501e00197a3bd03000901e00195ce9b03000601e001a99f6fa881258dab20a1dd16a1cd0e000701e001afe102000601e001d72097220cab06001a01e0019c0102000006020d03302e1a170102040b04040e00000013330d1211010d24100305010c24000b03a501af2aad0986208fd4aebee513a2ffb5bfa308e1aea3f9ed06b6aabcbfe102f5e4e1a8cf01e0a2edcbc975bcf6add735b2fbcef92084fdafaf0ad6ff8fe509ad83a7b908fdf999fb038f818d9302ffa8b3a901efb3eea56ce983cb5a000501bb01a3819903000901bb0197a4df03000501bb0184d4936fcc8d2599af20a1dd16a8e90f000701bb01b0ed02000501bb013deb2097220caf07001901bb011095010100000fff02000cbd2abb098620b482f089bf13b8e89085d908eba3d8dfd706bdcdb081f302f98bf2f59d01e2a0dec6ab76c1f4c9b535efb4febb20a99fe5bd0ae38accbf09b7ceaffb09888efce10392c4e5a90382daa9cb01f1c2efff6de49bd165000501ea01cc899b03000901ea019d93cd03000501ea0185eaa970cab725c3bd20a1dd16c28b0f000701ea01b4d702000601ea01b12097220cbd06001a01ea01fe010200001c1015031815032e0403050b01010101100000000f041a030e350202011814040c02040301010101142e000a01bf010cc12abf098620beb4de9eeb13bf8685ac8d08ee8eb0fce306bfd7acb9af02fa84e5d4a101e2e9a3b2c776e7f488993680d7d59720b3ce99c10ae6c4ddeb09bad1c4d7098b82f4b50393c5ec9d0383d6a6e701f290a7ab6e87b4e542bf8def24d7e6f712919b8709bfefd9059eea9102cbcd810186959d70eec325cfc120a1dd16c9a70da4a306b9f903b5e301e1a175ff3ec52097220cc10add0aa70983038101e701a5694d372321150f0b07050301130ff7010101b5002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block82 (.nil))
      25 2354 0x12b702000ba729a509861daeb58ce98d11cf86a1a5bb0ccadff39ae1088182ec9cd505efd7b5e1e902d5d6a489c701cd80c8ec916bb187d78f30e7e0cac11da4d3c6a709e1c6c28d08c697e781089b93b5d302ecdda2ab02deb191f101daeb94cd6100060ba601f986ef21948ee113f2bc870a81b3db04dea6d713000501c501a1ab6ec4ab2280a720a1dd14b3b10da4a306e6bb038bd501edb375ff38c32097230ba723001a01c501b6010200000107008112ad02000bab29a909861db8e6fafeb911d5a496cbef0ccf99ebc8bd0883edc4b9e105f1e1b299a502d6cf96e8cb01cdc98dd8ad6bd78795f330f983a19d1daf81faab09e580d3b908c99afbdd089e87ada702eddea99f02dfad8f8d01dbb8cbf96a000502ef014992eed3219fecbd13f9c18b0a84f98f04dffd9b14000501b701cc9f6ec4ab228cab20a1dd14bacd0da4a306e8ef038ce101ee8775ff38d72097230bab23001a01b701ac0100060fe301ad29ab09861dbdfff2898f11d8b3919f890885a2f0c8a705f2e6b0b58302d78bd0988d01cdedb08ebb6bea86f5a53181d4cccb1db49994ad09e6dddc8f08cadcc68b089fc1a99102ee9eecd902dfeb8ddb01dbdfa7cf63f1928146af82df21a5dbab1398baf766000501b801e0e8bd02cbcd8179e1d96ec4ab2292ad20a1dd14be9b0da4a306ea89038da701eeb175ff38e12097220bad2b001a01b801a701000606f201b329b109861dcdcad7a99111e1e08198d70889c2f4f3f905f5f5ab889d02d8c0fca6d301ceda97b0e56ca38693bb319bc8ced51dc3dee2b309ebf4f69108cfa1a59508a3ef9ccf02efe0b78702e1a589c501dcd3bad156000501e60146d49bc121b7a7f513a2cda90c000501e601e3aaa302cbcd817aa2876ec4ab22a4b320a1dd14c9850da4a306edd7038ef901efaf75ff38ff2097220bb32b001901e60112970101000004022e031208750218090c110b13000503ea010603031a0e0819015d1107021504180f060412000c01ea01bf29bd09861dece0a1e99511f4b9e18bf3089282fdcb9d05fc93a0aed102dbabd4c3df01d0b3e5f5b96d9584cfe731cfb0d2e91de2e9febf09f6a3aa9508d8aae3a908accb83cb02f2e3cbe302e499819901debbe0d556000601ea019ecd8521dac18913b6f28d0b000501ea01e8adef02cbcd817ba2e367d9bd22c8bf20a1dd14ded909b6d706b9f903929d1f000601ea01bb2097220bbf06001a01ea01f90101000071020202150404142b030218180d04040316000516011303050e071a1405140301180912120201011213000b01ea01c929c709861e86dcf59ec3128484c6abf508998dda93fb0681ac97b9a702ddd9f3b1a901d1e99283ff6df483ace131fac7abcf1dfcde80c909fef4d5c308dff2d78f08b3eceedd02f5a69d8502e6cefa9f01dffdab8356000601ea01dccbd321f7ebaf13c7e68b0b000501ea01ecc69903000501ea018e856ec4ab22e6c920a1dd14f0df09bef106b9f90394fb17000601ea01ed2097220bc906001a01ea01e1010100000118170f0a060902040318160101030902030402010116000000051102153201140201013f0702010e2e000a0ab0010bcb29c909861e8bf5eca999128793c0ff8f089ac386a2c10682b195d58502de96ace0eb01d28db4ba8d6e87838c93328398d6fd1e81f59acb0a80d1de9908e1b4a1bd08b5a6eac702f5e6e0bf02e78cf8ed01e0a486d957000501b80147e8fec921fdda9d13cb96f10c000501b801edb1bb03000501b801a3bf6ec4ab22eccb20a1dd14f4ad09c0c306b9f90395c117000501b80139f72097220bcb07001a01b801dd01000601b801cf29cd09861e96a7dabec5128db1b6a5c3089daddebfcd0684bb928cc102df8f9fbfef01d2d5f9a6a96ead82caf73294bbadd91e8ca3cecf0a848befc508e4b7b69908b89ae29b02f6e7e7b302e888f68901e0f1be8556000601b80181e4b52289b7f913d1f8bd0b000601b80187ff02000501b801ceb36ec4ab22f8cf20a1dd14fbc909c3e706b9f90396cd17000601b8018b2097220bcf06001a01b801d301000507b9010bd129cf09861e9bc0d1c99b1290c0b0f8dd089ee38ace930685c090a89f02dfcbd8efb101d2fa9bdcb76ec082aaa9329d8cd9871e91bae8d10a85e8f89b08e5f980c708b9d4de8502f7a8aaed02e8c6f4d701e19899db018ebe8bb7488e97ab228fa6e713d5a9a368000501ba01eff3a102cbcd817ce3ed6ec4ab22fed120a1dd14ff9709c5b906b9f90397931f000601ba01952097220bd106001a01ba01cf0101000011c702000bd529d309861ea5f2bfdec71296dea69f9108a1cde2eb9f0687ca8cdfdb02e0c4cbceb501d3c2e0c8d36ee681e98d32aeafafe31e9be99cd50a89a389c708e8fc95a308bcc8d5d902f8a9b1e102e9c2f1f301e1e5d18766d18dc964000501ba019b84c303000901ba01f1c9e503000501ba018ee16ec4ab238ad520a1dd1586b30e000701ba01989f02000601ba01a92097220bd506001a01ba01c60102000011b902000bdb29d909861eb5bda4fec912a08b9698df08a5ede796f1068ad987b2f502e1f9f7dcfb01d4afc7eafd6f9f8187a332c8a3b1ed1eabaeeadb0a8ebaa3c908edc0f4ad08c0f6c99702f9eafc8f02eafceddd01e2d9e4896785f3a764000501d601acd18d03000901d601f48bcb02cbcd817dcf8f6ec4ab239cdb20a1dd15919d16000701d60199f102000501d6013ac72097220bdb07001a01d601b80102000006030101020101180b0805125a1e010520101801141a000702f601119f02000be729e509861ed4d2efbecd12b2e4f68bfb08aeadefee950690f6fcd9a902e4e4cffa8701d68996afd17090ffc3cf32fc8bb6811ecaba86e70a98e8d7cd08f6cab2c108c9d2b09302fcee90eb02edf0e5b101e4c28a8d67efbee35f000501b701cfeaa103000901b701f98f9702cbcd817ecfeb6ec4ab23c0e720a1dd15a6f116000701b7019d9502000601b701832097220be706001a01b7019e01020000000bf329f109861ef3e8b9fed112c5bed5ff9708b6edf8c5b9069794f1ffdd02e7cfa8979301d7e2e4f4a57182fdfffb33aff3ba951ee9c5a2f30aa3978bd108ffd3f0d508d2ae978f02fff1a5c702f0e4dd8501e6aab09168d98a9f42bf8def22f383b512919b8709bfefd904fe92e302cbcd817fd0c76ec4ab23e4f320a1dd15bcc50da4a306b9f903a0b901e1a175ff3bbf2097220bf30add0aa70983038101e701a5694d372321150f0b07050301131185010101ba002f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 237 0xfa502000506019d010005060197020100000f950700051c01f5020d070426140a7501023c010305041000062801f10100050601ed0100050601e10100053d01d3020203180b010309480414050b08010e1100057301d102210206070f091404100404090803020101181809080816050ecf1c00053601c50100050601bb0100050601b50100050601af0100054001a90201010101071213050189030102012804040c0d12050ea7020300000e95022201311809030301010202030411031b1103010114050200000e8f020100000e8b020b0701041b0938031903161304040e050e8902035600430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block84 (.nil))
      36 329 0x10f70200054e01e102110303031818110433160c0d01010e0510df02150807162f03040e0401012c040d010b102600055001d50208072a052a05010110080e08100305010101120510d30203000010cd1e00053301c3020a11192608020a0902011a1818010e0510c1021b0202050424360216190a04030104020101120504000010b32e00050601ad01000506019f0201000010970210070310080e1b07480c010307020e0502000010811d00055701f9020f0701011647010101161002051004060101121500051c01f1020f03021d0f0107052a0119170d01060101010102141700053901ed02090803011b061222070202031602171a10050feb1600053d01e70100051e01dd022101130718130511020230030311030210050200000fdb020100000fd10203021805062611050131020f04040e050fcf020300000fc302013a00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1373,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block85 (.nil))
      36 262 0x13a7021b03031b17151b1915030d0401070e0502000012fd1800050601f10100050601eb0100054001e102030e0a172a0414041a010c02050201011200051d01df0100051d01cf020d04021918160254160c020e240c04050101120512cd0203000012b91e00050601af0100050601ab02010000129b0700055201fd020a08011e1613071304012914010701031200061801e502010101171a0c09035c1a0209290b0b01101300051c01df020e04050910172f0101090f17010c010702010101140502000011d71d00050601d30100050601c90100050601bb0201000011a10204110a15020118541d040711011a021104021205119f02030000118902012600450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1373,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 246 0xfa502000506019d010005060197020100000f950700052201f502110501191305180d0405010115170d0206030401141700053b01f10100051f01ef021301032408111d031107041817020e050eed1400053301e10100053301d302221214040e02080d04072d0c0f010e1100056001d1021b042c1503050b0d1f1415010c050ecf1200053101c50100050601bd0100050601b50100050601af0100053701a9020e0f010101180e22152b081503010e050ea7020300000e950201011917010b0d580c11020d1c110f0110050200000e8f020100000e8b02051103042b01010101191803010f020410050e8902034f00430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1373,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block87 (.nil))
      36 319 0x10f90200055401e10215020512061c140a07050130110203020101120510df02171a0c01340716021802070206010502102a00054e01d50201011404300d04020214180106020e0501010101140510d30203000010cd2000052f01c302120102040a2105111f16022f01010e0510c1021f010e09020b0a010101300207100e0504000010b32a00050601ad01000506019f020100001097020f02045c1f1401030905020107150006340110810200054f01f90201061813011c040d1b04210307020301101300051601f10211041c03221f05021811100e01011000063701ed0216022e1a0d041f15030204070404010310050feb1600053b01e70100051c01dd021d030c0c181804110339050205040e050200000fdb020100000fd1021e18021815021202050d0b1803160e050fcf020300000fc302013800450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1373,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block88 (.nil))
      36 245 0x13a70211191d2604060b0d0118090702040102130005018c0112fd0200050601f10100050601eb0100053a01e1020a0d1317061816010113170601110602100512df1600051901cf021306120617170c0b0101092b070f0e0512cd0203000012bb1a00050601af0100050601ab02010000129b0700054a01fd022b0825040105260b0207090204011000062e01e502080501141c1270080615071402070907101300051601e10215070a020c16020a210203390a060e0502000011d71700050601d30100050601c90100050601bb0201000011a1020901023018162b07050d03040c05119f02030000118902012000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block83 (.cons rankEight1155Head1319component_02Block86 (.cons rankEight1155Head1319component_02Block89 (.nil))))
      21 1523 0x71401c701000c140114810201000013c502010a000a03b80113ff02000ae528e309861c82feb388f710e898d1ebe10c81a3f1a8b307d2a2bcbccf05cdb2f0cecb0480b6d0b89102c68bbee9c501c3d3d8f2c366be908b9d2ecae4b3d31bf9d5ebe509a8c7a3f70894a3d19307eb9abfa902dc8bf0b102ceb3bfe301d0edc3b75ef7cd9945cf96bd1fd2c4b312fea98509f9839b7b000501c401db989373ddb16f96e361adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c971ad35f91ef5250ae52a001a01c401fe0102000013c302000af728f509861cb1dee2e8fd11849fa1d8cb0c95a8cef69107df82c9bfc505d6dfe0c89902caabc3959701c69a8ed9c167e98de5df2f98c0b9f11ca8a6d5f709b88cf1fd08a1f1eeb107f8a499e302e0d0cfbb02d2e1b3a101d3c9fcbd66000501eb0146c3a9bf2087aa91139dffd70a89cf8910000501eb01dfdbb1759ebb70d0a162cfe520eff720a1dd13dce108fbcf06c9cb02fec501e5c371ad36d31ef5240af72a001a01eb01c2010200001a0720130c0c1502012d020e04040301100000000e04061811071038180f08020c26000a09ad010b8128ff09861ccbdbb69eab1193ea86f8cd0ca0b9bbe8b707e68da688a305dbf8d7d2ef02ccd9e282e101c7cfbae88768c88cc2d92fc3d792d71cc29ad88109c0de9dab08a9b9e29707ffc684f502e393a0dd02d597aca701d58bc6eb5d000601c10183ecf920a4d4b713afcca10a92eaff0685dead02e29d977689dd71b7a763aa83218e8120a1dd13eee70983e906cfcd0381a301e79571ad37851ef5240b813e001901be0113a301010000000b8f298d09861cf089f7e98511a9d2e1bf830cb084a188b907f082daee8d05e39bcb958102d080f3cfaf01c9cdabe2e969cd8adeb7308090c2991ce6bd8e8f09cce9da8508b484ead90889dbe7db02e6d6f8f302d8c9a2c901d79ac8c564000601c101de989720cddcb913c89def09ec93a304d49fbf13000501c1019ff36ec4ab21b88f20a1dd1488890da4a306d88303858d01e9bb75ff37cb1ef5230b8f23001a01c101f90101000012ef02000b93299109861cfabbe5feb111aff0d6e5b70cb4be99b69507f2edb38b9905e5a5c7ccbd02d0f9e6aeb301ca95f0cf8569f38a9d9b3091b398f51cf0ebc29309d0a3ebb108b787ffb5088ccfdfaf02e7d7ffe702d9c59fe501d7e7fff166000501c50147f7fffb20d9ba9513cfa2f309efd8d704d5f68314000501c501cae76ec4ab21c49320a1dd148fa50da4a306dab703869901ea8f75ff37df1ef5230b9323001a01c501ee01000801c50112e902000b95299309861cffd4dd898711b2ffd1b8d10cb6db95cd8307f4a2df99df05e6aac5e89b02d1b69fddf501caba9385936a8689fccd309a84c4a31cf682dc9509d280f48708b8c9c9e3088e89db9902e898c3a102da839eb301d88edbc761000601c20184f3ed20dfa98313d2e5b509f1bbb104d6e1a502cbcd8177e0a16ec4ab21ca9520a1dd1492f30da4a306dbd10386df01eab975ff37e91ef5230b953b001a01c201e8010203000701da010b99299709861d8a86cb9eb311b99dc6df850cbb958dfadf07f78db7b6eb05e8b4c29fd702d2af92bcf901cb82d7f1af6aac89bbb130aba79aff1d80b1909909d5bb85b308bbccdebf0890fdd2ed02e999ca9502daff9bcf01d8dc92f35d000601df019edbd120eb86df13d9eab909f580e504d8b7e913000501df018b956ec4ab21d69920a1dd149a8f0da4a306de850387eb01eb8d75ff37fd1ef5230b9923001a01df01dd010100002003011e110117010f04181c030a020502041218000501ca0101070081000012cd02000b9f299d09861d99d1b0beb511c2cab6d8d30cc1ec82bfa907fbadbbe2bd05ebc3bcf2f102d3e4becbbf01cbefbf93d96ae588d9c730c59b9d891d8ff6de9f09dad29fb508c091bdc90895abc6ab02eadb94c302dcb997b901d9d0a5f5018ebe8bb748c5b7a720fcd3a913e4b1ff09faa8f304daf9cf02cbcd8178cbc36ec4ab21e89f20a1dd14a4f90da4a306e1d30389bd01ec8b75ff389b2097230b9f0add0aa70983038101e701a5694d372321150f0b070503011312cc010201c500230101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2047 0xefb02000da12b99098609aceec1aac906edd9c9c1ad038efa95e3c301efafd9eef57db1af89ab38ff95b2e522998ceba30bb384a3e109fdcfd1a509d0e1ac9503a9eff0b7039af5e48701ffc390a14f000a01ad01adcef503000901ad01c3f99303000601ad01cbb777d0e327f0a1208fd717f6c70e000701ad01b5c102000b01ad01a101001a01ad01fa01020000000da32b9b098609aea388819b06eeddfdabc7038fb6adab8901efd3e8809f7dc4a498c13987e1f3ef229ea192a90bb4e0b0e309ff90afaf09d29ba7ff03aab08fe5039bb3e2d501ffe9d6a351000a01ad01b3a09f03000901ad01c4e3f903000501ad018de0e577e2e927f6a3208fd717fa950f000701ad01b68302000b01ad01a301001a01ad01f70100060aa101ad2ba5098609b5a9e9b2b506f3f480bec90391e3a390e701f188aed6f17ea2ede4af39b2e0b9a122b886d5c70bbdacf1ed0a86d485e109d9bd939103acf1accb039de9dbdb0281aab4ad4a000a01b001cfb6f103000901b001c8f9f703000501b0018ecbcb78bd872894ad208fd7188c9b0f000701b001b8cd02000b01b001ad01001a01b001eb01000505e301dd02000db92bb1098609bde591baa106fa8eb7bbe50394ccb0be8b01f2e183beed7f94acbfb339e6abbfdd22d780bfeb0bc7d5bff90a8fd8ba9d09e298fa8d03aff2e8df03a0ddd3af028391d8b94e000a01b001f19eed03000901b001cdfadb03000601b001cbdf79a9ab28b8b9208fd718a1ef0e000701b001bbd902000b01b001b901001a01b001dc010200000edb02000dbb2bb3098609bf99d890f306fb92eba5ff039588c885d101f38591d0977fa7a1cec939eef880e722dc94e6f10bc9b1ccfb0a919998a709e3d2f5f703b0b3888d03a19bd1fd0283b89ebb54000501b5010509f101f6f09703000901b501cee5c103000501b5018fe18d79bbb128bebb208fd718a5bd0f000701b501bc9b02000b01b501bb01001a01b501da01020000010700810ecf02000dc52bbd098609c6a0b9c28d0780a8eeb9810397b5bdebaf01f4b9d8a6e9018085eb9ab73a99f6c69922f5faaa8f0bd1fe8e850a98dceed909eaf4e18903b2f4a4f303a3d1cb830284f8fcc559000a01ce019386e903000901ce01b9ca8f03000501ce0190cbf37a95cf28dcc5208fd718b7c30f000701ce01bee502000901ce01200dc503001a01ce01ce010200001b0501010154080249030a00000011031917012a030201120c021c0d0e22000b039101cd2bc509860784babde1e90399a69c89c701f5ca90ec910180d1bfd78f3abca8cac1238acbc6a70bd8eec28d0a9edfe78109f0dcd0b103b4f5a2ab03a5c9c5bb02869394cd45000a01ab01a9cc9103000901ab01bce6a703000601ab01a1ab7adde728f4cd208fd718c5fb0e000701ab01c0ed02000b01ab01cd01001a01ab01c5010100000ebf02000dd32bcb09860787c7d9a0b7039adae2e09901f6b6bba08f01818a9f84d13ad68e8ddf239a88bbb90bde82e9930aa3a2819f09f58ac3ef03b6b680b503a783c1a5028786e6d34f000a01e601bac08f03000901e601bf9bb903000501e60191e1b57b93f92986d3208fd718d0e50f000701e601c2b302000b01e601d301001a01e601be01020000110a040511020401180525040101181e060801020101160000001f000508010301010102010101010118421e43051602401b05011a16000b05b201d92bd10986078ad4f4df85039c8fa9b6eb01f7a2e5d48d0181c2feb2933aeff3d0fd23a9c5b0cb0be39790990aa7e49bbd09f9b8b7ad03b7f6debf03a8bdbd8f0287fab8d9018deeb1e54299f58d26cbb48d52000801a70105c1d0cb04000601a701a1bf7bca8b2998d9208fd718dbcf0e000701a401c3f902000901a4011f0dd903001a01a401b701000601a401df2bd70986078de2909dd3039dc3f08dbd01f88f90888b0181fbdddfd53b89d9949b23b982a5dd0be8abb79f0aaca6b5db09fde6aaeb03b9b7bcc903a9f7b8f901ffc7d5af78b284f1490005019e01c18c99030011019e0192e1c95cfdf529aadf18e6b90c0007019e01c5bf020009019e011e0ddf03001a019e01b1010006019e01f12be9098603a1e1c491b301fad48fa4850183a5fbe89b3bd789ddf523e7b985930bf7e8acb10ab9ed84b50a8af085a503bdf9d6e703aea5acb7028296b4a179cfddbf4299f58d24f0f5974b0012019801a1e75cfdf529e0f11986f70b0007019801ca910200090198011d0df103001a0198019d01000602e001f72bef098601fbc0b9d8830183dedb95dd3bf0efa19323f6f5faa50bfcfcd3b70abeaf9ed30a8f9df8e303bfbab4f103afdfa8a1028385fec77a84a5d94299f58d2580edc145001101c80194e1f15cfdf529f2f71991e10c000701c801cbd702000b01c801f701001a01c801970101000019041306300e0502031101061503180110000000010101010625061811020505070c2c020201122c000a02b1010dfb2bf3098601fc88d5fad7018484c5b4893c8288a3a724819ec8b10c80b4edbb0ac1b0dae70a9291f0b703c0baf3cd03b0dba5bd350006019201a7ab9503001a0192018ccd5cfdf529fefb1998fd0b0007019201ccdb0200090192011c0dfb03001a019201930100050192010dfd2bf50986018497bac39f3c8ad4e4b12486b2efb70c8290fabd0ac2f1b8f10a93cbeca103c0fb92fb03b199a48b01c6cddfa77ab8edf34299f58d1e8be3e3128788d509bac7cb04a6a0c502ca93c30195a1fb5cfdf52a84fd199ccb0da4a306b6ab03cd9d01e0a375bd35b320851b0dfd0ad70aa70983038101e701a5694d372321150f0b07050301130e910101018f00330101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block91 (.nil))
      24 2030 0xcc72abf098613bdba87c2d108edb1d4efdf06bf93ad969b02f9e5f1cff501e2d6dde39376de98decd35fca2c2a320b0fb8e950ae5d3da8709b9eec7e3098fb0e7f30393a4eda1038590a2d101f1fcc1c76dfeb58956000501e101d4e78303000901e1019eb3a503000601e1018aa171a4d525e1c7208fd716d4910e000801e101b501000601e101e32085210cc706001a01e101fb0101000018010116072b1302400902010c0000000304040203010201011818018d020105130c031d05142b000b05fa01c92ac1098613c0c7a3819f08eee69bc6b106c097e180b502faa28997bb01e2faebf4bd76f18dede33684ef83ad20b68fb59b0ae7afe78909bbafa5ed0990eae3dd0393e58ccf0385cea19f01f2a387c96e8ff7e754000501b201dad2cd03000901b2019f9e8b03000601b2019fcf71b6db25e7c9208fd716d7df0e000701b201b7fb02000501b2013eed2085210cc907001a01b201f701000608f901cd2ac5098613c6e1d9febb08f1cfa8f3d506c2a0c8d4e902fb9ab8a6c701e3c38897917796f88c8f36968885c120c0b883a70aeae8818d09beb0e2810993dedbb10394e5cbab0386ca9ebb01f2f093cd6eb2fda354000501b501e6a9e103000901b501a0f3d703000501b50186caab71dae725f3cd208fd716defb0f000701b501b98702000601b501812085210ccd06001a01b501f1010100000fe902000cd32acb098613d089acbaa508f5ecfcf7cb06c5ade493b702fccefefd9901e4afb2cb8f77cfd7b9d136afedc8df20cff4f8b90aeffca89309c2f2fc9f09988cceef0396a6a9b50388849aa501f3e3e5d36ee7c5bd5e000501b501f7ecbf03000901b501a3b48903000601b5018ab57290f92685d3208fd716e9e50e000701b501bad902000601b5019f2085210cd306001a01b501e8010200000fe502000cd52acd098613d396c7f8f308f7a1c3ce9d06c6b297fdd102fd8b96c4df01e4d3c0dcb977e2ccc8e736b8ba89e920d5899fbf0af1d8b59509c4b3daa90999c6cad90396e6c8e30388c298f301f48aabd56ef9889b4299f58d24fdd88966000901de01a49eef03000601de019fe372a2ff268bd5208fd716edb30e000701de01bb9f02000601de01a92085210cd506001a01de01e401020000100c0101122322040533090504020101100000001c030554080202180b1d030401010e28000a07bf010cdb2ad3098613dcbe9ab4dd08fbbf97d29306c9bfb3bc9f02febfdd9bb101e5bfeb90b7789babf6a936d29fcd8720e4c694d10af6ecdc9b09c8f5f4c7099df4be970398a7a6ed0389fc94dd01f4fdfddb6fadd0b555000501cc018f9ae703000901cc01a6dfa103000501cc0187dfed72d991269ddb208fd716f89d0f000701cc01bcf102000601cc01c72085210cdb06001a01cc01db01010000742a0a0e031a03021817011206010e14000705f5010fcd02000ce52add098613ec80a3ede30982c5f983ad06ced5b6cfa10380ecd3818f01e6f4b1e78978f9f5c29736fd9e92b920feabd7ef0affb99da509d0b9caf909a596a9a9039ae8c3d3038cb28de301f6bedbe555000a01b301acb4d903000901b301aaf59f03000501b30188cad373b3af26bbe5208fd7178aa30f000701b301bfcf02000501b3013ff92085210ce507001a01b301cc01020000000cf92af10986148b84b6dfef0990d3bbe5e106d981bcf5a50385c6becccb01e9ddbf94ad7ab788d9f337d39b9d9d21b1f6deab0b90d29fb909dfc0f7dd09b3d9ffcd039feafd9f03919dffef01f9c097f957000a01b301e6e8bd03000901b301b3a19b03000601b301a09f74e7eb26f7f9208fd717aeaf0e000701b301c58b02000601b301dd2085210cf906001a01b301af01000501b3010cff2af709861494ac899bd90994f18fe9d706dc8ed8b3f30386fb85a39d01eac9e9c8ab7aefe887b537ed80e0bb21c1b3d3bd0b95e6c6bf09e48391fb09b887f38b03a1abdba90392d7fbd901fab3e9ff51000a04c101f8ab9b03000901b301b5e1cd03000501b3018ae0a9759dfd2789ff208fd717b9990f000701b301c6dd02000501b30140fb2085210cff07001a01b301a7010006038e01832afb0986149ac6c098f50997da9d96fb06de97c088a70387f3b4b2a901eb9285eaff7b95d2a5e137fe99e2cf21cbdca1c90b999ee0c309e784ce8f09bafbeadf03a2ac9a850393d3f8f501fb80f68350000a01db018482af03000901db01b7b79903000601db018b8575c289279683208fd717c0b50e000701db01c7e902000601db018f2085210d8306001a01db01a101010000021b100711021506010101180e090d0d10000000052d05171f28010118010a24000a02ed010d852afd0986149dd3dbd7c309998ee3edcd06df9bf3f2c10388afcbf9ef01ebb693fca97ba8c7b4f73886e6a3d921d0f0c8cf0b9afaedc509e8c5ac9909bcb5e6c903a2ecb9b3039491f7c301fba7bc8551000901b3012689edf904000901b301b8a1ff03000501b3018ba0b375d48f279c85208fd717c4830f000701b301c8af02000501b30141992085210d8507001901b3010f9f02000501b3010d9d2b95098614c2f2a5c6eb09aa85b3fda506ebd0e1ecf9038e81e6d4b701eee7bdcca17d8bc4eaff38edfcb0d1228ee49d970bafcc89dd09face959109cdedb4c103a8efb1db0399f9e6eb01fef6849d018deeb1e54299f58d25a2aca1128788d509bac7cb05c2a3c702ca93c3018da0db77acd727e49d208fd717efab0da4a306b6ab03cef701e0a375bd42912085210d9d0ad70aa70983038101e701a5694d372321150f0b07050301130eff010101b0002b0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block92 (.nil))
      28 2136 0x119502000bf329eb09861ee2c3ddd0b312bb8f84fd8508b292bcb8eb0693daaca9d702e6869492f901d6ea8c8baf70c3e1e1b133939594ff1ed8a6a6990a9db7b7b308facfd8bf08d2ae978f02fe9ac89502f0e4dd8501e5a9c4f3689ec29d5f000501ba01dfc0df03000901ba01fbade903000501ba0189956e86c123e4f3208fd715bcc50e000701ba01a0b902000601ba01bf2085220bf306001a01ba019401020000118502000bfb29f309861ef79bea9cbb12c7c3f2f7bd08b7e4d793b30697ebfbd2bf02e7f6f2b19101d7fac4d0d7718fb69e8933b5c799a71eecf7c2b10aa4a7ebbb0980d2d0e708d89686b703809bc5cd02f2dcd7bd01e6c3dcfb68e4cd954299f58d22f6ef876c000801ba0104fed98102ca93c37fdecd6e86c123fcfb208fd715cafd17000701bb01a2d102000501bb013be72085220bfb07001901bb01118402000509b301ed02000c8729ff09861f969ffd8ec712da9397ef9108c09fff9b9f069e86b2cfdb02eadfffdeb501d9d399b8d37280f4f98d33e9929fe31f8bf1acd50aaed0b9c70989d785a308e0f1edb303839d81e102f5d0cf9101e8ab818769cdddc95e000501b80199f4c303000901b80183d9e503000501b80180dee16e86c124a187208fd715e0d10f000701b801a5f502000601b801a32085220c8706001a01b801ec0100050e9f010c8d2a8509861fa5e286c7cd12e3baeaaafb08c4bdd39f9506a193ce8ea902ec94c6b58701dabfc3ecd172b9d4a6cf3482f7e3811f9baea1e70ab3e4e0cd098e999fc108e59fe0f10384dddfeb02f78acafb01e99ed38d6a82a5e35b000501e601abb7a103000901e601869a9703000601e6019eeb6e86c124b38d208fd715ebbb0e000701e601a7c702000601e601c12085220c8d06001a01e601e1010100001b1b12060a0e1302020d021d0503151400050b94011e010317030f091313080211071815041011000b07f601912a8909861fb08e8cedd112e9d5a1a89708c7a6e0ccb906a39cb5e2dd02ed8cf5c49301db87e08fa572dfbec4fb349490e5951fa5d6eff30ab79cfad109919adbd508e893d8c50385de9ec702f886c89701e9ebdf916aa5ab9f5a000501bb01b78eb503000901bb0187efe303000501bb0181c9c76e86c124bf91208fd715f2d70f000701bb01a8d302000601bb01d52085220c9106001a01bb01d9010005039f01cf02000c972a8f09861fbfd096a6d712f2fcf3e48108cbc4b4d0af06a6a9d1a1ab02eec1bc9ae501dbf48ac3a373989df2bd34adf6a8b31fb593e5850abcb1a1d70995dcf5f308ecc1cc8303879efcd102f9c0c48101eadfb1976ad9f3b95e000501e401c8d19303000901e4018ab09503000601e40189d16e86c124d197208fd715fdc10e000701e401aaa502000501e4013cf32085220c9707001a01e401ce01020000022f021c0f010117041b0f0105010e0000002d041c130518120611050222000904db01010700810000000c9f2a9709861fd4a8a2f2df12ffb1e1deb908d196cfaaf706aabba0ca9302f0b29ab8fd01dd84c388cb73e3f2af9534d0a8acdb1fc9e5819d0ac3a1d5df099bdfee9b08f2a9bbab03899ffa8902fbb8beb901ebf9c99f6b9ffeb162000501bb01dfffbb03000901bb018ddbad03000501bb0182df896ebbdd24e99f208fd7168bf90f000701bb01acbd02000601bb019b2085220c9f06001a01bb01bf0101000010b902000ca32a9b09861fded4a998e31385cc98dbd508d3ffdcd89b06acc4889ec702f1aac9c88901ddccdfab9f7489dccdc134e1c1aeef1fd48dcfa90ac6d9efe3099ee1aaaf08f59db2ff038aa0b8e502fcb4bbd501ecc6d5a36bc383ed4299f58d23ebd6cf6c000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001a01bb01b80102000010ab02000cab2aa309861ff3acb5e4eb13928186d68d08d9d1f7b2e306b0d5d7c7af02f39ba7e6a101dedd97f0c774d5b18a993583f3b3971fe8deebc10acdcaa3eb09a4e4a2d708fb85a2a7038ca1b69d02feacb68d01ede0edab6c898ee564000501e1018384f703000901e10192dc9103000501e10183df9d6fa881258dab208fd716a1cd0f000701e101afe102000601e101d72085220cab06001a01e101aa0102000022020f0712085a080a03020202040e0000000805310c0701a406030e0604010c25000a04ca010caf2aa709861ffdd8bc8aef13989bbdd3a908dcbb84e08706b2debf9be302f493d6f5ad01dfa5b4939b74fb9ba8c535958cb5ab1ff387b9cd0ad182bdef09a7e5deeb08fdf999fb038da1f4f902ffa8b3a901eeadf9af6cac94a15b000501b8018edc8b03000901b80194b1dd03000501b8018489f96fcc8d2599af208fd716a8e90f000701b801b0ed02000501b8013deb2085220caf07001a01b801a301010000000cbd2ab5098620a1f2d28ffd13adf7fe89cb08e6aaf3bec506b9fdaa839902f7b8fbea9701e1a2978cc175ffcf92df35d1a3fcf1209795caf70add8798fd09b2aaf1b109888efce10390e3d0bb0382daa9cb01f0bbe3bd6da6e7b361000501d301b7cd9103000901d3019a9da703000601d3019fbb70cab725c3bd208fd716c28b0e000701d301b4d702000601d301b12085220cbd06001a01d3018b010100001f0518050b071306131d180e050203011016000701c001108502000cc12ab9098620ac9ed8b68113b492b586e708e99480ebe906bc8691d7cd02f8b1aaf9a301e1eab3af9576a5b9b18b35e2bcff8520a1be99830ae0bfb38109b5acadc5098b82f4b50391e48f970383d6a6e701f188efc16dc9ecef4299f58d24c3a4a5128788d509bac7cb059bf2f302ca93c30185ca9770eec325cfc1208fd716c9a70da4a306b6ab03b5e301e0a375bd3ec52085220cc10ad70aa70983038101e701a5694d372321150f0b07050301131084010201b900310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block93 (.nil))
      25 2298 0x2b180e0a120501101b07020e040101011011000801d601df02000b9f299709861d89a6d9b1df11b8e482b7b90cbaec81debb07f6f3a481f705e8a1abbd9302d2a6b6d5fd01cafdbab3cb6aa9aae49530aa87e7db1cffd1be9d09d59b94df08bbb0e99b0895abc6ab02e990a38902dcb997b901d8d6c89f62becfb145d89ea520ea9abb1380e5ad70000501d601d8a8ad03000501d60188896e86c121e89f208fd714a4f90da4a306e1d30389bd01ec8b75bd389b2085230b9f23001a01d601de01020000052f191008090e011802120103010e140007098b0112c902000ba7299f09861d9dfee5fde711c598f0b1f10cc3daf4ece307fcc5bedcbf05ecb2fae5fb02d49794f49501cc8df2f8f36af4ffa0ed30ccb9ec831d94a2dab509dc8bc8e708c1b3e1c3089b93b5d302eb91a0c102deb191f101d9f0e0a76384daa94689e9fd2181c8e3138ea8c571000501c101dbd3c502ca93c378ddc16e86c12280a7208fd714b3b10da4a306e6bb038bd501edb375bd38c32085230ba72b001a01c101c801000501c101bf02000bab29a309861da8aaeca3eb11cbb3a7af8d0cc892aeb3f707ffaecc89e305eebbe2baaf02d58fc483a101ccd68f9bc76b9ae9bf9930ddd2ee971d9ecba8c109dfc3e2eb08c4b59dd7089e87ada702ec91df9d02dfad8f8d01dabdecab60000601c101a2cfe9218d9ff713958a910b000501c101dda99103000501c101889d6e86c1228cab208fd714bacd0da4a306e8ef038ce101ee8775bd38d72085230bab23001a01c101be0102000012b902000bad29a509861dadc0efb6ed11cec0c2eddb0ccaae8b97c10880e392e0b505efc096a4c902d5cbdbcae701ccfa9dacf16baddeceaf30e69fafa11da3dfcfc709e19fefed08c5f5fbe1089fc1a99102ecd1fecb02dfeb8ddb01dae4b2ad66000601bc01af82df21938bc11398baf70b000501bc01de93f703000501bc019dcb6e86c12292ad208fd714be9b0da4a306ea89038da701eeb175bd38e12085230bad23001a01bc01b80100080ac101000bb329ab09861dbd82f8eff311d7e895a9c5088580e6e4ab05f2cdb1e39702d780a2a1b901cde6c7e0ef6be6bdfbf1318084f2bf1db39cc4d909e6b496f308cab895ff08a3ef9ccf02ee92dcd502e1a589c501dbd884b358000501bb0146d49bc121a4ce9f13a2cda90c000501bb01e0d4a902ca93c379ddd566ed9922a4b3208fd714c98509aceb06b6ab038ef91f000501bb0138ff2085220bb307001a01bb01a901010000128b02000bbf29b709861ddc878be1ff11eab7baa199088dbc8eec9705f8e7e8e0b302d9e9afcedd01cfbf9cc8eb6cd7fcd6f531b3cff8fb1dd296aefd09f0dce4ff08d3bccabb08accb83cb02f19498e902e499819901ddbfa8bf018deeb1e5479ecd8521c7d3db13b6f28d71000501ba01e5d58d02ca93c37adde967d9bd22c8bf208fd714ded909b6d706b6ab03929d1f000601ba01bb2085220bbf06001901ba01128a020005098801f302000bc929c109861df5f59bc18911f9f9c3da9f0894c2f09db105fdfdebf3b502dc96a5b4bb01d0f3e39fbd6db6c6a2e331decebead1debfbf29b09f9a9a68908db80a0ed08b3eceedd02f3d5b5cf02e6cefa9f01df8086c965aec8e75e000501d101e4edcd03000901d101e9eb8b03000501d101c8cf6e86c122e6c9208fd714f0df09bef106b6ab0394fb17000601d101ed2085220bc906001a01d101f201000506900101181519020f040202210c031603011010000b038501cb29c309861dfb8b9ed48b11fd86df98ed0895f7b6f48305ff829fddcf02dcd2bcfc8101d197f1b0e76dc9bbb1f931e79affb71df19099a109fb85b38b08dcc0fef708b5a6eac702f495d4fd02e78cf8ed01dfa6cccb65c08bc55a000501ba01ead99703000901ba01ead5f102ca93c37bddfd6e86c122eccb208fd714f4ad09c0c306b6ab0395c11f000501ba0139f72085220bcb07001a01ba01ed010005038501e502000bcf29c709861e85b7a4fa8f1283a19696890898e0c4a1a706818b87b28302ddcaec8b8d01d1e08dd3bb6defa5d0a531f8b481cb1dfbb8e7ad09febdcd8f08dfc2bb8b08b89ae29b02f59693d902e888f68901dff3d8cf65e391815e000501cb01f6b0ab03000901cb01ecabbd03000501cb0188d96e86c122f8cf208fd714fbc909c3e706b6ab0396cd17000601cb018b2085220bcf06001a01cb01e4010200002f0201176528250d02010a10000a05f0010bd129c909861e8acda88d911286aeb1d4d7089a958af7f906828fbb9c9d02de8783d2d301d2849be4e56e829adfbb328180c2d51e80cd8eb30a8099da9108e183999508b9d4de8502f5d6b38702e8c6f4d701e09a9ed165f4d3df4299f58d21fc9bf563000901ba01ed96a303000501ba019e876e86c122fed1208fd714ff9709c5b906b6ab03979317000601ba01952085220bd106001a01ba01df0101000011d702000bd529cd09861e94f9aeb395128cc8e8d1f3089cfe98a59d068498a2f0d102deffb2e1df01d2ccb887b96ea884fde7329299c4e91e8af5dcbf0a83d1f49508e484d5a908bcc8d5d902f6d6f1e302e9c2f1f301e0e7aad56697d99b64000501be0187f38903000901be01eeebef02ca93c37cc8e36e86c1238ad5208fd71586b309c8dd06b6ab03989f1f000601be01a92085220bd506001a01be01d6010200000107008111c902000bdb29d309861ea4bbb7ec9b1295f0bb8ddd08a19beca9930687a5beaf9f02e0b3f9b8b101d3b8e2bbb76ee0e4aba932abff88871e9ab2d1d10a88e69b9b08e8c6efc708c0f6c99702f897cfed02eafceddd01e1dafcdb66cca1b568000501ba0199b5e703000901ba01f1aca102ca93c37d88ed6e86c1239cdb208fd715919d09cdd306b6ab0399f11f000501ba013ac72085220bdb07001a01ba01c80102000011af02000be729df09861ec3bfcadea712a8bfe085b108a9d794b0ff068dbff5acbb02e39d86e5d501d591b7a3b36fd2a386ad32dfca8ec31eb9acbbf50a938ee9a708f1cba48308c9d2b09302fb998c8102edf0e5b101e3c2a0e767b5b1e94299f58d22bcbba3128788d509bac7cb04f6ad8502ca93c37e89816e86c123c0e7208fd715a6f10da4a306b6ab039d9501e0a375bd3b832085220be70ad70aa70983038101e701a5694d372321150f0b070503011311ae010201bd002f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xfb10200050601a90100050601a3020100000fa1022a1e0414170111060130030e0206160005019b010f810200050601fd0100050601f90100050601ed0100050601df0100050601dd0100053501d102092d031814031911061009010c050ecf020300000ec7020504061b070105012c05030909020101102a00052001c10100052001b9020730180f04020201180f080d010405010101121500052801b301000506019f010005060199020100000e95022201012e230a04290c05040407010e050200000e9302011f00430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_02Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block95 (.nil))
      36 238 0x11870200050601ef0100050601e30100051c01db02050101081026211702180d0a01011000064201d10100052001c10204020202012f0201115b21030810160e010c121500052201bb0100050601ad0100051c01a50220441102020316171001050202020e05020000108d020100001087020e3201140718181107020a040302030110051085020300000ffd3800051e01fb021b02060725052e0101141b010d0803011200062a01f30100050601eb0100050601e7020100000fdd02121b042118010702020101310d08010310050200000fcf020d0803040c05120d482607040c050fcd02033200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block96 (.nil))
      36 246 0x13bb02000506018f0201000013830700050601ff0100055901f3021105013116080b0103010218180e0803100512f11600051d01e102151a011107131a020118070e030311020102120512df1800051b01cb020b0b100a17012f011816020904040701100512c91600052701c10100050601bb0201000012ad021e0618170118040d07080f190e030503100512ab02030000128d2200050601f50100052301f1021d04030e083211040201150304140c070402120511ef1800051d01e70100051d01e3021d36012a0303090f240704020c0511e10203000011d91800050601cb0100050601b102010000119702010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1367,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 210 0xfb10200050601a90100050601a3020100000fa1021d0314010304140b0d13020330050a0a10050200000f811f00050601fd0100050601f90100050601ed0100050601df0100050601dd0100053301d102190304481102010103340d0205010e050ecf020300000ec702040c350318130e03050601010c2800052001c10100052001b9020904050119041407710c0b01160218090c041400062c01b301000506019f010005060199020100000e95020c1f0d0c340402013505070314000501010112050200000e9302010a00430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1367,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block98 (.nil))
      36 269 0x11870200050601ef0100050601e30100052001dd0203010201010101012c010e09750631090f01121500055901d10100053501c302120302050f1d18110501012f010d040201010301140510c10209040402191303140262242f0f010e0504000010bb3000050601ad0100051e01a502071102011b01120660153309010c02011005020000108d020100001087020e3a0f09070a050101181701030e030510051085020300000ffd3a00052001fb021a06240b1916010104080a02110702070f1300072c01f30100050601eb0100050601e7020100000fdf02020405011911021d6015021310170707010112050200000fcf021404220d0d0c1802020c01080c050fcd02033400470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1367,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block99 (.nil))
      36 232 0x13bb02000506018f0201000013850700050601ff0100055101f302100207040201230d121e181701160102100512f11600051901e30214074104020117190907030202020e0512df1400051701cd020212050737041f08080809100c0512c91200052501c10100050601bd0201000012ad020c02120512070a0d0113024503040e0512ab02030000128d2000050601f50100051f01f10207110e170d0b17010106270217030e0511ef1400051d01e70100051d01e302151609161a0d04072e0f0b010c0511e10203000011d91800050601cb0100050601b102010000119702010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block94 (.cons rankEight1155Head1319component_02Block97 (.nil)))
      21 1600 0x14b302120304012f03181107121b01020e0902100514b1020300001497021a04140a410401020c07040125010a01100502000013db02060e0901181601011517031002080e0513d902034a000e0d86011a0502010214041304010e06100b0118180e06051415000b01f001dd28d509861bdecff1be9d10d2aff7a5ab0bf1d98c88b107c8ad87d6e505c68ffd8cb903fb9dd9adbb02c2e4ad9cf701c1d5e7f7e165b991efbf2e8eab84911bd5b3b5d7099cbbe79d0889d8c8d107e5b2d08102d8c8989b02ccbbc5ab01cedec1dd5dfcb59344f4eb9f1fa9bcb112e5d7b709ec8fa976000501f001d7d5d172c79b6ec4ab60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a171ad35d11ef5250add2a001a01f001af010100003e081a18151107020118090f0d0a0101100000001d0124072c070214170518010c26000a09ae010ae528dd09861bf3a7fe8aa510dee4e59fe30bfac7ff96d907cdffa2b1ad05caa1ccb5a103fe97ffdcf302c4d58bbb8f01c2e6a0bd896684e6ac972eb0dd88b91bea84d1ef09a3ac9ba5088fdbc0f907eb9abfa902dac995d302ceb3bfe301cff8d9e55ec2c08b45a89df71fc0ead912f3d9cf09f3bb9177000501c801d9d5f9739cd36f96e361adaf20b9e5208fd713bca308eced06bee102f9cf01e2c971ad35f91ef5250ae52a001901c80114930101040007038c01d702000af728ef09861ca1ee9ab5b710fadbdcd3a10c8ec1c296f307dad89ebd8f05d3c99ef18b02c8f2dfbf8501c5ab9fd98367af84b4dd2efe8dd2931c98bbb1a509b2e990b7089da28fd307f8a499e302df8baff102d2e1b3a101d2d3cff760000601c4019beffd1ff5b2f313939ec50a83fddb0f000501c401de96d374dcf170d0a162cfe520eff7208fd713dce108fbcf06c9cb02fec501e5c371ad36d31ef5240af72a001a01c401d6010005038901b702000b8128f909861cbbdcaa94c1118a9de68ca70c99cc9288e507e1deffeea905d8dfa2848d02cb9fd5a4e301c6dfe6afd5688dce80cb2fa98c97c51cb2a0f4c309bbb5d1c108a4e5e68507ffc684f502e1ccccd702d597aca701d494ae8160000501c80146dc8fab2092cce513a4e1a30a8d94bd0682adc702e0d78575c7d771b7a763aa83218e81208fd713eee70983e906cfcd0381a301e79575bd37851ef5240b813f001a01c501b60102000001070081138d02000b8f298709861cdff6c099cf119ffaa6c2c90ca98e9bc1eb07ebceeecce705dffe8cebc302cec4fa99cd01c8dcc9a8fb699281eae52fe5a3df8b1cd6af85ed09c7baaccf08afaaf8cb0889dbe7db02e58ea89902d8c9a2c901d6a2988f6a000601c101b6888520bbbdeb13bda58d09ec93a304d1d1fd02ca93c376dd996e86c121b88f208fd71488890da4a306d88303858d01e9bb75bd37cb1ef5230b8f3b001a01c1018c01020000138102000b93298b09861ceaa2c6bfd311a694ddbfe50cadc5d588ff07eeb7fbfa8b05e286f4bff702cfbda9a8d901c9a4e5cbcf69b7ec89912ff6bce19f1ce0d7d3f909caf2c6d308b2acb4df088ccfdfaf02e68ee6f502d9c59fe501d6efa49366000601be01cfe1b120c794ff13c4a69909efd8d704d3a7c913000501be0187f56e86c121c493208fd7148fa50da4a306dab703869901ea8f75bd37df2085230b9323001901be01138001020000000b95298d09861cefb8c9d2d511a9a1f8feb30cafe1b1ecc907efecc2d0dd05e38ba8aa9102cff9c0f09f01c9c8f3dcf969cae198a72fff89a2a91ce5ebfaff09ccced3d508b3ed92e9088e89db9902e6cf86a302da839eb301d795ea9564000601d601dcce8720cd80c913c7e6df09f1bbb104d492af13000501d6019da36e86c121ca95208fd71492f30da4a306dbd10386df01eab975bd37e92085230b9523001a01d601fb01010000082b07171404141d0e01040101040e14000a01c5010b99299109861cf9e4cff8d911afbcaffbcf0cb498ebb3dd07f2d5cffe8105e5948ffec502d0f1efffab01ca918fffcd69f0cbb6d33090a2a4bd1cf094c98b09d086edd908b6eecefd0890fdd2ed02e7cfc4ff02daff9bcf01d7e2f699018deeb1e547f6a7b320d8d7dd13cee7eb09f580e504d5e7fb02ca93c377c7ff6e86c121d699208fd7149a8f0da4a306de850387eb01eb8d75bd37fd2085230b990ad70aa70983038101e701a5694d372321150f0b070503011312ef010101bb00210101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_02Block102 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_02Block90 (.cons rankEight1155Head1319component_02Block79 (.cons rankEight1155Head1319component_02Block69 (.cons rankEight1155Head1319component_02Block59 (.cons (rankEight1155Head1319component_02Block49 hcut01) (.cons rankEight1155Head1319component_02Block48 (.cons rankEight1155Head1319component_02Block45 (.cons rankEight1155Head1319component_02Block42 (.cons rankEight1155Head1319component_02Block101 (.cons rankEight1155Head1319component_02Block100 (.nil)))))))))))
      26 909 0x14b302181a110401011911040201161703020807040202140514b10203000014970219051a110402012e01011105111204040701120502000013db021e011915021d0904041901190a0b0301100513d9020352001006fc0173040f080217011503130401131a030d050103010115000504f9010e0504172915480902020a0b000b0585019329c309861e81b8ecb3eb1280eef49f8d0897d5a999e30680a4fc8aaf02dd9cb8b3a101d1c4a1ebc76de0daef9931f1e3be971df7bbd8c109fd93f2eb08deadedd7088ccfdfaf02f4e4cf9d02d9c59fe501dfd5fcab01948bb2994ac7a9b921f1eff714aadce10ad3aabf06a495c302f3e8d77bf89d72f0e564ccb921c49321b88f148fa50992cb0188000501d2019901000601d201df1ef5230b9306001a01d201e1010100002005180902011803043716010c12000703b40111dd02000b9529c509861e86e9fef8fd12848cb2c8cb089991a2cfc50681aee6989902dddb8bc59701d1e9eda9c16df4b395df31fadd89f11dfceb85f709fef981fd08dff6beb1088e89db9902f5a7bfbb02da839eb301dffe8cbd0194a5fadf4ad4d9bf21f7fa9114aeafd70ad59f8906a5a5e502f4abb17c8ebb7385b364debf21ca9521b88f1492f309949d0699bb0386df0193000601be01e91ef5230b9506001a01be01dc0102000011d302000b9929c909861e91cca483a1128ac7af9bc7089c8995bb890683c2bab3ed02ded8b1e98301d2b584a5b56e9be3e2eb328cd0a1a51e87c9e0e30a82c3a0a108e387dfe50890fdd2ed02f6ad9ff702daff9bcf01e0ceace10194db8beb4aefb9cb22848ec514b5d5c30ad9889d06a7c6a902f5b0e57cbaf773aecf6582cb21d69921b88f149a8f0997c10699bb0387eb0198000501f50137fd1ef5230b9907001a01f501d2010200001a05030101160c0e171204020113052502040201021a00051a010401010301020101080c1c72120b011404180c0309011617000a01c2010b9f29cf09861ea1dfdbd2d712949fea988108a0bd81dcaf0686dff8ddab02e094ab9ee501d3a5e6dfa36ed6ecd6bd32a7bd84b31e97d7e9850a87f2cdd708e7e1d1f30895abc6ab02f7f5f0d102dcb997b901e1c6dd970195aae5bd4b97c9dd2296ad9314c0cea50adee5fb06aaf78f02f6f8f37cfdd173ecb965b8dd21e89f21b88f14a4f9099cb70699bb0389bd01d8b371ad389b1ef5230b9f0b8f0aa70983038101e701a5694d372321150f0b070503011311c3010101b8002d0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1319component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1319component_02Block102 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1449 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1363 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1319component_02_closed hcut01)
