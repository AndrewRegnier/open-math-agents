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
  private theorem rankEight1155Head1319component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 408 0x924010204174c0201230502070f0502010e00052401092501ed020100000ce7021305070201013c0d0c180c13021a01011005021b000a01d401d52cc90986028ee6eac2fd018decdcafa340bd8789ed26d7ead2db0cf2ce9bc90ba5b0ccad0999c6cad903e1e5c48f0388c298f302a189dc890183b2fba74ec0b8972be6a98d15b4bdef0b9bbef1058cbfbf0387bfd901a0978f72a2ff268bd52685d316edb30ab1dd0699bb03bb9f6f000601c801a91ef51d0cd506001a01c801eb010100001c0152030201020c0005010101190b0a0c0a020102011600000021020d071b0216020e020304010a3206010202021423000a0197010cdb2ccf098640dbcd9cc326ea94ddf50cf8dc9fa70baaddb283099df4be9703e3c9e6810389fc94dd02a292d6e70183f19be94ee5d0f92bfb89a315bed0a10ba0e6ff058ef4d10388f99701a0e38172d991269ddb2685d316f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51b0cdb0cd30aa70983038101e701a5694d372321150f0b07050301130ce5010100000000019100080c01010700810400070101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 621 0x2626010cff0200050601f90100050601f7020100000cf102080011059101010700810cff02000ccd2cb7098603beab99c4d9028be6dc8fcf018ca3c2c5913fe1cce59f26a0faeff90ce0a8fad30b95aeb8df0993dedbb103dcba92f50386ca9ebb029defd8930181f8cafd4e8eecbf2ba898ff15a6fad70b94b4890589a3a70385c8b1019eb3f571dae725f3cd25e7c916defb0aab950699bb03b9877e000601a201811ef51e0ccd06001a01a201fe01020000000cd32cbd098603bfffdbbfc7028ce69da691018ce6a7dd8f3ffffae4c126b396bca70ce6b2948d0b9ad7818109988cceef03de9d80ab0388849aa5029ef7e6cd0182b6baa34eb485a12bbce8e115b18d890b99dc97058bd8b9038781ef019effab7290f92685d325e7c916e9e50ab08b0699bb03bad97c0006019c019f1ef51e0cd306001a019c01f7010006019c01d52cbf0986028d90ddd8a7018cfcc9bab9408a8a8ef726b99fd5e10ce8b59ccb0b9cb9eeb70999c6cad903dee8cfbd0388c298f3029fa5968b0182cb8a854ec0b8972bc3d8d715b4bdef0b9bbef1058cbfbf0387bfd9019f98bd72a2ff268bd525e7c916edb30ab1dd0699bb03bb9f6f0006019c01a91ef51d0cd506001a019c01f5010005019c010cdb2cc50986028e909eeee9018dbfaed2b740a8b88e9926cbbba28f0ceebeb6850ba1e2b6d9099df4be9703e0cbbcf30389fc94dd02a0ada4c5018388f9ab4ee5d0f92bd8a8b915bed0a10ba0e6ff058ef4d10388f997019fe3f372d991269ddb25e7c916f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51d0cdb0cc90aa70983038101e701a5694d372321150f0b07050301130cef0101019900130101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 903 0xd87021f01171918070a0302010118180b05050101010114050d8502031d000b42010f040501011f0b050129070a2f07060101011213002040010d85020100000d810800051e01fb023c050711020201011916010c0208030110050200000cf9020100000cf30220001306f401010700810d8502000cc92cb1098603bcd6d7c9eb028ae79af98d018be0ddad933fc39ee5fd268edfa3cb0cda9fe1990b9085f0bd0990eae3dd03dad7a5bf0385cea19f029ce7c9d90181badbd74df686d32b93c99d15a0998b0b90eed50587d59b0384ccdd019de8bf71b6db25e7c925e1c716d7df0aa7f10699bb03b7fb7e000501a5013eed1ef51e0cc907001a01a50184010200000d8102000ccd2cb5098603bde497d6b7028bbc8e9aa1018c8d99dcff3fd7ba9ed1269aefdf970cdea59fdd0b93cb83910993dedbb103dbeeabdb0386ca9ebb029dc29a9d0181e3f4d34e8eecbf2ba1a6f115a6fad70b94b4890589a3a70385c8b1019e9adb71dae725f3cd25e1c716defb0aab950699bb03b9877f000601d801811ef51e0ccd06001901d8010d80010200000401050103010201183c0c183e0201030103182430010b01180000002801250b0d0e0203032f020803020c011033000a03e7010cd32cbb098603bfb8b7e9a9028cbbbb8bff018ccff4a4e13ff5e3b3cf26ad88b8c90ce4adbdc30b98f2df8f09988cceef03ddd0f5850388849aa5029eca93830182a1da8d4eb485a12bb5f3af15b18d890b99dc97058bd8b9038781ef019ee6857290f92685d325e1c716e9e50ab08b0699bb03bad976000601a2019f1ef51e0cd306001a01a201f901000601a201d52cbd098603bfff97efcf028ce5f4dcc9018ce692bcd73ffff18ff926b390d6af0ce6b09ce50b9ad5a8b90999c6cad903de9cb8930388c298f3029ef7bba50182b6a6cb4ec0b8972bbce29915b4bdef0b9bbef1058cbfbf0387bfd9019eff9372a2ff268bd525e1c716edb30ab1dd0699bb03bb9f750006019c01a91ef51e0cd506001a019c01f7010005019c010cdb2cc30986028de5a1cea7018da8ed84b9409e9aa4f726c5a9afe10cecb8bacb0b9ffd84b7099df4be9703dfff81bd0389fc94dd029fffb48b0182f48c854ee5d0f92bd1aed715bed0a10ba0e6ff058ef4d10388f997019fcabd72d991269ddb25e1c716f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51d0cdb0cc70aa70983038101e701a5694d372321150f0b07050301130cf10101019900150101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 955 0xd38018901002a38010d8f02000506018d020103000502ff010100000d810500050601ff020100000cf90208001807f6010cc72ca9098607cdb6c09e9d03babbd7b0d30289bdb4b6e5018b87e4cdbb3f9ae7f4d525f6beacb30cd294e4910b88fbcb95098fb0e7f303d8a99987038590a2d1029bb2a8d10180e8a9df4de9d3dd2af88df5159ce8a50b8f8bfb0586ee9503848ef3019d848771a4d525e1c725cfc116d4910aa69f76000501ab01b501000601ab01e31ef51f0cc706001a01ab018d010100000d8b02000cc92cab098607ced1c9949303bb8295cefd0289e7d9e2cb018b9df895953fa4f0e6db25fcc3d79d0cd496c7df0b8adda89b0990eae3dd03d8f4b8890385cea19f029bdfbb9f0180fcecb14df686d32afef9bb15a0998b0b90eed50587d59b0384ccdd019d9d8971b6db25e7c925cfc116d7df0aa7f10699bb03b7fb0185000501a5013eed1ef51f0cc907001a01a5018a01000501a5018702000ccd2caf098603bc8f928bd1028abca4ba97018bca9fa4c93fb982cae72688ceacf10cd89a8efb0b8ea0e2a70993dedbb103da8af68d0386ca9ebb029cb9e0bb0181a5f1d54e8eecbf2b8cd0c715a6fad70b94b4890589a3a70385c8b1019dcf8d71dae725f3cd25cfc116defb0aab950699bb03b98779000601a501811ef51e0ccd06001a01a50186010200000d8102000cd32cb5098603bde2cce6cf028bbb94bdc9018c8cd9fbd73fd79da0f9269adeadaf0cde9fb9e50b93c5f9b909988cceef03dbecd3930388849aa5029dc198a50181e3b9cb4eb485a12ba1939915b18d890b99dc97058bd8b9038781ef019e9a937290f92685d325cfc116e9e50ab08b0699bb03bad97f000601a9019f1ef51e0cd306001901a9010d8001020000010700810cff02000cd52cb7098603bea98b84f9028be5b9e9af018ca2edc3b13fe1a692ff26a0e3d8990ce0a19db30b95a7d6bf0999c6cad903dcb7f2950388c298f3029deeaaf30181f7fc9d4ec0b8972ba7fedf15b4bdef0b9bbef1058cbfbf0387bfd9019eb39572a2ff268bd525cfc116edb30ab1dd0699bb03bb9f01840006019c01a91ef51e0cd506001a019c01fe01020000000cdb2cbd0986028ce4a9ece1018ce5a89abf3fffc0e99126b2f3d8d70ce6a6c89d0b9accedd1099df4be9703de99cf9b0389fc94dd029ef5e2dd01a692d9e34ee5d0f92bbcc1b115bed0a10ba0e6ff058ef4d10388f997019efe9b72d991269ddb25cfc116f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51d0cdb0cc10aa70983038101e701a5694d372321150f0b07050301130cf70101019f00190101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1112 0xd9902000506019301000506019101000506018d010005060185020100000d8302010900050893010101001a09ac010d9902000cc12c9f098607c7af93d0cf03b7dba099810287e9f9dbe7018a9982e6f93ee8bbbab725d8a3d6a10cc88bf28b0b8092f9f7098b82f4b503d5b0fdfd0383d6a6e70299d0cbcb018081dcc54dc4bafb2ad5f4971592d5f30b89e3ed0584b9830382d5b5019c86fd70eec325cfc125c3bd16c9a70aa1a90699bb03b5e30180000601a801c51ef51f0cc106001a01a8019801000507e9010cc72ca5098607caff99cfa903b9ae97a4870288e8c195d1018adba89dcf3f86ccbc8125eaadf0e70cce8fa5cd0b85b6b8c1098fb0e7f303d79292eb038590a2d1029ad7d88d0180bf90e34de9d3dd2aeab0a1159ce8a50b8f8bfb0586ee9503848ef3019cd1eb71a4d525e1c725c3bd16d4910aa69f76000501a801b501000601a801e31ef51f0cc706001a01a8019101000601a801c92ca7098607cc99f0f9c703b9f4befd89028992d8fe9f018af1b4dac13f90d291ef25f0b1a4a90cd090b6e30b8797cdaf0990eae3dd03d7dd99e50385cea19f029b84dca30180d3cced4df686d32af199cf15a0998b0b90eed50587d59b0384ccdd019ceae571b6db25e7c925c3bd16d7df0aa7f10699bb03b7fb7b000501a8013eed1ef51f0cc907001a01a8018f01010000000ccd2cab098607cecf9fce8303bb818eaf8d0289e788cfbb018b9dcdd4a53fa4ddbdcb25fcb88bad0cd492d98f0b8ad9f78b0993dedbb103d8f3a7d90386ca9ebb029bdee4cf0180fcc5814e8eecbf2afeecab15a6fad70b94b4890589a3a70385c8b1019d9cd971dae725f3cd25c3bd16defb0aab950699bb03b9870182000601a901811ef51f0ccd06001a01a9018b010103000701a9018502000cd32cb1098603bcd485ba93028ae5d089a5018bdff38afb3fc2eebf95268ec2a5f30cda968cd10b8ffdb5d509988cceef03dad4bcc70388849aa5029ce5f1910181b9f99f4eb485a12b93a8b515b18d890b99dc97058bd8b9038781ef019de7c77290f92685d325c3bd16e9e50ab08b0699bb03bad979000601a9019f1ef51e0cd306001a01a9018401020000010700810d8302000cd52cb3098603bd9aad9395028b8fe7f1f3018bf5ffc7ed3fccf495832694c5d9b50cdc979de70b91decac30999c6cad903db9fc3c10388c298f3029d92f5a70181ceb5a94ec0b8972b9a91e315b4bdef0b9bbef1058cbfbf0387bfd9019e80c172a2ff268bd525c3bd16edb30ab1dd0699bb03bb9f01830006019f01a91ef51e0cd5060019019f010d82010200000cfd02000cdb2cb90986028c8eafabdd018cb8a4fec33feb8596cd26a6cff3fb0ce29ad1a90b9782898d099df4be9703dd80d8af0389fc94dd029e9a81e901a5ddc8d74ee5d0f92baecded15bed0a10ba0e6ff058ef4d10388f997019ecbaf72d991269ddb25c3bd16f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51d0cdb0cbd0aa70983038101e701a5694d372321150f0b07050301130cfc010201a3001b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block3 (.cons rankEight1155Head1319component_01Block2 (.cons rankEight1155Head1319component_01Block1 (.cons rankEight1155Head1319component_01Block0 (.nil)))))
      16 455 0x101c010d1d01f50100050601f3020100000ced0208000e03d8010cd32cc10986028dbbe1dab5018d938ecdeb4094a9c6a526bfb2c3e30ceabbc1a10b9e9fc4e509988cceef03dfb596f70388849aa5029fd38de10182dffacf4eb485a12bcad3c515b18d890b99dc97058bd8b9038781ef019fb1f77290f92685d325f3cd16e9e50ab08b0699bb03bad9700006019c019f1ef51d0cd306001a019c01f3010006019c01d52cc30986028de6afcfe3018da9b7b5fd409ebc8cf326c5bdd4c50cecbf9c970ba082fab30999c6cad903e080fe910388c298f302a080cbd70182f4d0f94ec0b8972bd1c5d315b4bdef0b9bbef1058cbfbf0387bfd9019fcb9172a2ff268bd525f3cd16edb30ab1dd0699bb03bb9f6f0006019601a91ef51d0cd506001a019601f10100050196010cdb2cc90986018decb1eeb340bcf3e0dd26d7df86eb0cf2caacf90ba5ad9b9d099df4be9703e1e4b3df0389fc94dd02a18985b90183b2d3f74ee5d0f92be69bfd15bed0a10ba0e6ff058ef4d10388f99701a096df72d991269ddb25f3cd16f89d0ab6d30699bb03bcf101d8b371ad3fc71ef51c0cdb0ccd0aa70983038101e701a5694d372321150f0b07050301130ceb01010193001d0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1583,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1418 0x10700810dad02000cbd2c8d098607bcbf81d4c103b2e2baf7ef0284eea3aea90188d292c2f73e8e88b5d925a28586cf0cb681d7c50af0a8be9909888efce103d08dbfb30382daa9cb0296bba6857ec9bfeb4dabd58f2a98bff9158bf4a70b869eb90683bfff0381d9e1019aa6b370cab725c3bd2599af16c28b0a9e850699bb03b4d70183000601aa01b11ef51f0cbd06001a01aa01ac01000505dd01a902000cc12c91098607bef1d5979503b3edecc4db0285c1f4a99d0188fdf9f1833ea1fd9c8d25adfeaabb0cb9ffb8e90af3e6eecd098b82f4b503d1a2a4ef0383d6a6e7029794c9a97ef28a874dc4bafb2aa683ad1592d5f30b89e3ed0685b7ab0382d5b5019ad7ef70eec325cfc12599af16c9a70aa1a90699bb03b5e37e000601e001c51ef51f0cc106001a01e001a8010200000f04030101131d0b2401181501010907040612000000020101190f210a06030301011b1202010c060201010101011834000a0996010cc72c97098607c2bdd2bb9303b5bef6f7fd0286bfade1cb0189bfd4f6953ebfecb5db25bff4a09d0cbffc8adf0af984b79b098fb0e7f303d381bd89038590a2d102989abe9f46000601a801e9d3dd2abaa8bb159ce8a50b8f8bfb0688aaad03848ef3019ba28971a4d525e1c72599af16d4910aa69f2a000501a801b501000601a801e31ef51f0cc706001a01a801a101000606cb01c92c99098607c3d6fc9cbd03b684cfdeb30286e9969f850189d5c8cd9b3ec9e6e8f525c5f0f2930cc1fafbb10afae3cfb50990eae3dd03d3cbefe70385cea19f0298c78ff145000501ab014df686d32ac18a9515a0998b0b90eed50689a6830384ccdd019bbae771b6db25e7c92599af16d7df0aa7f10699bb03b7fb31000501ab013eed1ef51f0cc907001a01ab019f010100000d9b02000ccd2c9d098607c689cfdf9103b79081ab9f0287bce799f9018a81affba73edddbcfa925d1ea95ff0cc5f8dcd50afea1ffe90993dedbb103d4e0d5a30386ca9ebb0299a0b3954f000601ab018eecbf2acecdc915a6fad70b94b489068b9daf0385c8b1019beca371dae725f3cd2599af16defb0aab950699bb03b98730000601ab01811ef51f0ccd06001a01ab019a01000501ab019502000cd32ca3098607c9d5cd838f03b8e18bdec10288baa0d2a7018ac38b80b93efbcae8f725e3e08be10ccbf5aecb0b83bfc8b709988cceef03d6bfedbd0388849aa5029aa6a88b49000601ab01b485a12ae2f2d715b18d890b99dc97068e90b1038781ef019cb6bd7290f92685d32599af16e9e50ab08b0699bb03bad930000601ab019f1ef51f0cd306001a01ab0194010200000d9302000cd52ca5098607caeef6e4b903b9a6e4c4f70288e4898fe1018ad8fed7bf3f85c59c9125e9dcddd70ccdf49f9d0b859ee0d10999c6cad903d78aa09b0388c298f3029ad2f9dd4f000601a201c0b8972ae9d4b115b4bdef0b9bbef1068f8c870387bfd9019ccf9b72a2ff268bd52599af16edb30ab1dd0699bb03bb9f30000601a201a91ef51f0cd506001a01a2019201020000000cdb2cab098603baf7eef8990289e1c2c88f018b9ad9dcd13fa3b4b5df25fbd2d3b90cd3f0f1930b8abca99f099df4be9703d8e9b8b50389fc94dd029bd8eed3460005019c014ee5d0f92afdf9bf15bed0a10ba0e6ff0691ff890388f997019d99b572d991269ddb2599af16f89d0ab6d30699bb03bcf1310006019c01c71ef51e0cdb06001a019c018b010005019c010ce52cb50986028bb2ccfbb1018c889c8fef3fd598b5e12699c1ed870cddeba4ad0b9398a2a109a596a9a903dbddb68b038cb28de3029db886ed01a4a3cced4fa3cfc72b9fe28115cfc49f0ba9d4c10696e9b7038baea9019e958b73b3af26bbe52599af178aa30da4a30699bb03bfcf01d8b371ad3ff91ef51d0ce50caf0aa70983038101e701a5694d372321150f0b07050301130d810101019900210101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block6 (.nil))
      20 143 0xdaf02120403180f0910080d08022f010108030204040414050dad02031d000b6801130807100e7c040201180f12060107021011000b6b019d01003c6b010dad0200050601a90100052101a30206020102030201010b0c011701972a0c09020212050200000da11c000506019b01000506019501000506019301000506018d020100000d8302010900250101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1605 0xcaf2bfb09860a89cdd39a9b07b1db89e8c703adef9bde890281f5f7859f01878d81b3c13db4bae8ef24eca3a5a90ca48be1e30ae0cfe4af08fdf999fb03caeff6e502ffa8b3a90293a9c7a37d92f1ed4cd4f0d529dbd0cf14f49edd0af9ebc305fae6f902fea8fb0198c7e56fcc8d2599af258dab16a8e90a92c70699bb03b0ed0182000501a7013deb1ef5200caf07001a01a701c101000605d601bd2c89098607ba89d3808503b1d5ebc5eb028499f3dd8d0188a5f9c9933df9fd89fd2595fe9fcb0cb1ffb5990aece694bd09888efce103cef7b1bf0382daa9cb0295e19dd97ea0c7d74dabd58f2a8aed9d158bf4a70b869eb90681c6bb0381d9e10199f4bf70cab725c3bd258dab16c28b0a9e850699bb03b4d77a000601af01b11ef51f0cbd06001a01af01b101010000010700810dad02000cc12c8d098607bcbbc3aba903b2e0f088870284eda9d1d10188d1d2e1cf3e8debb88125a1f3d4e70cb5fbf1cd0af0a3b4c1098b82f4b503d08be6eb0383d6a6e70296baa48d53000601a801c4bafb2a98aca11592d5f30b89e3ed0683bd970382d5b5019aa5eb70eec325cfc1258dab16c9a70aa1a90699bb03b5e330000601a801c51ef51f0cc106001a01a801ac01020000000cc72c93098607c086abec9f03b4b1b6ebb10285eabac0b701899398c6a93eabd0fd8725b3e3e4d10cbbf6cc9b0af5bfa4c7098fb0e7f303d1eab6ed038590a2d10297bfeddb4c000601d801e9d3dd2aaccae7159ce8a50b8f8bfb0686afa103848ef3019aefed71a4d525e1c7258dab16d4910aa69f2a000501d801b501000601d801e31ef51f0cc706001a01d801a50101000004010113051809031d02021b150101080e0412000000190e0c0f1b061402020e0a1305021403102c000b06fc01c92c95098607c19fa481f103b4f6f98cbf02869495bad90189a98592c73eb5c8948925b9debf9f0cbdf4eab50af79df4c90990eae3dd03d2b4d1c30385cea19f0297ecb0f545000501a8014df686d32ab3aaa915a0998b0b90eed50687aacf0384ccdd019b88c371b6db25e7c9258dab16d7df0aa7f10699bb03b7fb31000501a8013eed1ef51f0cc907001a01a801a301000506f0010ccd2c99098607c3d194ad9503b681fdcedb0286e7cbaf9d0189d4deab833ec9b6c28d25c5d3f4bb0cc1f1a6e90afadb94cd0993dedbb103d3c986ef0386ca9ebb0298c5b7a946000601ab018eecbf2ac0e9ad15a6fad70b94b4890689a1ab0385c8b1019bb9ef71dae725f3cd258dab16defb0aab950699bb03b98730000601ab01811ef51f0ccd06001a01ab019f010100000d9902000cd32c9f098607c79bfcee8b03b7d2c4b2850287e4dc9e83018a96a48fdd3ee79c879325d7c484a50cc7ec81b70afff784d309988cceef03d5a7d6f10388849aa50299cb80f74f000601ab01b485a12ad587f315b18d890b99dc97068c93b5038781ef019c83f17290f92685d3258dab16e9e50ab08b0699bb03bad930000601ab019f1ef51f0cd306001a01ab019801000501ab019702000cd52ca1098607c8b4f583dd03b89886d39302888eb798a5018aac90dbfb3ef1939e9525ddbedef30cc9ea9fd10b81d5d4d50999c6cad903d5f1f1c70388c298f30299f7c49149000601a501c0b8972adbe7b515b4bdef0b9bbef1068d8ee30387bfd9019c9cc772a2ff268bd5258dab16edb30ab1dd0699bb03bb9f30000601a501a91ef51f0cd506001a01a50196010200000d9102000cdb2ca7098603b9e8cdb6bd02898bc8878b018aedd6c0d53f8ef8e39b25efaeeedd0ccfe4fa9f0b86f1c4db099df4be9703d7d0c1c90389fc94dd029afd8ddf49000501cd014ee5d0f92af085fb15bed0a10ba0e6ff069080ed0388f997019ce6c972d991269ddb258dab16f89d0ab6d30699bb03bcf131000601cd01c71ef51e0cdb06001a01cd0190010200001a010402010101151b2c0101010113110b0d07061400000002020202030f0e1610040601891f190e2d000a01a3010ce52cb10986028adc8eeab5018bdaf5bdeb3fc0ccd6a5268d94b3e30cd9dc91a10b8fcad4e509a596a9a903dac3c6f7038cb28de3029cdbdde101a3eebbe14fa3cfc72b91e3c515cfc49f0ba9d4c10694e9d3038baea9019de1f773b3af26bbe5258dab178aa30da4a30699bb03bfcf01d8b371ad3ff91ef51d0ce50cab0aa70983038101e701a5694d372321150f0b07050301130d850101019900250101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block8 (.nil))
      21 102 0xdc30200050601b30100050601ad0100050601a70100051c01a5020105130555124811360b131102010e050200000da1170005060199010005060197010005060191020100000d870247190c0c09170c01010101140411091303011205021d00270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block9 (.nil))
      21 129 0xdc30200050601b30100052501af02290403170118180b010104020202010d0a01300114050dad020300000da72000051e01a5020b01063048150101010904010201060210050200000da119000506019b010005060199010005060191020100000d87021516162117021917010702040202020203011205021d00270101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1819 0xdd102000cab2bef098609ffeaaac69f07aac5b8e6db03aace8e97b501fffbd5a7d3018689f5ea8d3cf8efdee324c8c385d50c9896acc70ad69884a308fb85a2a703c7b2d6e102feacb68d02919eb4877c99bac94cbc8ae929b393c314edbd910af6a68f05f582e502fdada70197b3e16fa881258dab24f5a316a1cd0a8f7e00050ea401afe102000601ad01d71ef5200cab06001a01ad01d001000604a501af2bf309860a8389a9cd9307acf5e2e39f03abd8b8c4b10280ced58fb70186b5b2d7a93d8cd19c8724d4b0ddd10c9c909f9b0ad9d383c708fdf999fb03c8c6abed02ffa8b3a90291f780db7cc1ddb54cd4f0d529c0c9e714f49edd0af9ebc305f6f8a102fea8fb0197e4ed6fcc8d2599af24f5a316a8e90a92c70699bb03b0ed0180000501cd013deb1ef5200caf07001a01cd01cb01010000040219300b060102010101180117010f04030201141a000704b3010dbb02000cbd2c8109860a8eb5e6a5a907b59ef5d78d03afbccce1e30282f194bad50187cdc7d5cb3dd1e6b2c524fdf0d1c30ca9faf0c10ae5e1c18509888efce103cccb95d70382daa9cb0294ad8d8150000601ab01abd58f29efc7e5158bf4a70b869eb905fdd3b30381d9e1019990d770cab725c3bd24f5a316c28b0a9e850699bb03b4d730000601ab01b11ef5200cbd06001a01ab01ba010200000db702000cc12c85098607b7cf9fd3d103b0c6f78edf0283c494a2b90187f984c2e73de5c7efe92589dea9bf0cadf4e3950ae99cc0a9098b82f4b503cddeeae30383d6a6e7029585d9d54f000601a801c4bafb29fcfe891592d5f30b89e3ed05ffc8ef0382d5b50199c1e370eec325cfc124f5a316c9a70aa1a90699bb03b5e330000601a801c51ef51f0cc106001a01a801b601000509ff010cc72c8b098607bb97deceb703b296b6d2990284c0d3fe8f0188ba9fe6d13e839a8bdf259bc2edb90cb3ebcf930aeeb4ff9f098fb0e7f303cfbcaab5038590a2d102968accd346000601d901e9d3dd2a918fbf159ce8a50b8f8bfb0682b98903848ef3019a8bb571a4d525e1c724f5a316d4910aa69f2a000501d901b501000601d901e31ef51f0cc706001a01d901af0101000006010301012f01870503010c2504080c01100000004811071818100303020e0a13020201061102122d000a08ad010cc92c8d098607bcaff3ccd903b2dbcbe8d70284ea93f2810188cffe9d9f3e8d8aeab125a1b9d9b70cb5e8c8bd0af092bef10990eae3dd03d08694fb0385cea19f0296b6f2fd46000501ab014df686d32a97ead115a0998b0b90eed50683b3e70384ccdd019aa3fb71b6db25e7c924f5a316d7df0aa7f10699bb03b7fb31000501ab013eed1ef51f0cc907001a01ab01ad01000505d901a902000ccd2c91098607bee09dc99d03b3e5f695d30285bd93d9e50188fbbb8abb3ea0eca7d525ada7b1b30cb9e2bb910af3cdbe950993dedbb103d199ea870386ca9ebb02978fbfd149000601de018eecbf2aa5a0f515a6fad70b000501de0189a3a703000501de019ad58771dae725f3cd24f5a316defb0aab950699bb03b98718000601de01811ef51f0ccd06001a01de01a8010200000c060403150318100809060404012f0e05010301010116000000180a181036020e0c170e060203010e2e000705a801010700810000000cd32c97098607c2a8dcc48303b5b5b5d98d0286b9d3b5bb0189bcd6aea53ebebec3cb25bf8bf5ad0cbfd9a78f0af8e5fd8b09988cceef03d2f7a9d90388849aa5029894b2cf4d000601a801b485a12ab9b2ab15b18d890b000501a8018bd8b903000601a8019ed97290f92685d324f5a316e9e50ab08b0699bb03bad917000601a8019f1ef51f0cd306001a01a801a101000601a801d52c99098607c3c0f1c2a503b5facaefcb0286e393a9ad0189d2b4e4f33ec8afa29d25c582e1ab0cc1d6a0b90afac3bcdd0999c6cad903d3c1949f0388c298f30298c0d8f945000601a801c0b8972ac08dbd15b4bdef0b000501a8018cbfbf03000501a8019bb79f72a2ff268bd524f5a316edb30ab1dd0699bb03bb9f18000601a801a91ef51f0cd506001a01a8019f01010000000cdb2c9f098607c789b0bd8b03b7ca8ab3850287dfd38583018a93d088dd3ee681be9325d6e7a5a50cc7cd8cb70affdbfbd3099df4be9703d59ed3f10389fc94dd0299c5cbf74c000501a5014ee5d0f92ad49ef315bed0a10aef9ba7058ef4d102fbb5ff019c80f172d991269ddb24f5a316f89d0ab6d30699bb03bcf131000601a501c71ef51f0cdb06001a01a50199010100000d8f02000ce52ca9098603baa3f4a3bb0289af92c8bd018b80a899e33f97b597ad25f4b9c19b0cd1bdeb890b88afb9ed09a596a9a903d88fe8cf038cb28de3029ba38bc901a38499c94fa3cfc72af5e6cd15cfc49f0ba9d4c10690ea8b038baea9019cfbcf73b3af26bbe524f5a3178aa30da4a30699bb03bfcf01d8b371ad3ff91ef51e0ce50ca30aa70983038101e701a5694d372321150f0b07050301130d8e010201a800290101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block11 (.nil))
      23 123 0xdd10200050601cd0100052501bd021f0201011915031809030901010118181502010114050dbb020300000db72000050601b10100051a01af02152b0c1811061206091f080d00071a01a90100051a01a3020d020d0c5d21060c010901020c050200000da115000506019b020100000d8f020109002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block12 (.nil))
      23 127 0xdd30200050601cd0100051f01bd020301111e08184503060c010203010e050dbb020300000db71a00050601b10100051c01af020f011008170110501f1104220c170e1100052001ab0100052001a30209040403140429190a00050101012d0c0f0112050200000da10c000506019b020100000d91020109002b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1567,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2023 0x504021a011304145f19040b0e13110d100000000a01010f0903090c08101003030e0c181825000d05e801a32be3098609f68dadb1c307a3b4baf18f03a7af8f90c101fe82d5f0a7018587bfa2b93cbdcba6f724a4f9fde10c8ca8d4cb0acbe786b708f59db2ff03c3f7d7bd02fcb4bbd5028f94ce8b7ba0d2854c8abf91298af0d714dff9f90aef9ba705efa2b102fbb5ff0196a0bd6edfe924f5a324e99f1693950a88db0699bb03adc90180000601ad01af1ef5200ca306001a01ad01df0100060ebb01ab2beb098609fcc99cffcb07a893c8bbb703a9c389d59901ffa89fb38f0185de9cd1d13ce581b0df24bccdd0b90c9499f0930ad2dae49f08fb85a2a703c69ea1b502feacb68d0290c5add37bf0fdbd4cbc8ae929a5d4bf14edbd910af6a68f05f38c8902fdada7019782b56fa881258dab24e99f16a1cd0a8f7900050eb001afe102000601b001d71ef5200cab06001a01b001d501000504bb01d102000caf2bef098609ffe794e6cf07aac38fa0cb03aacd86f7c501fffb8494c3018689cba99d3cf8dcb5d324c8b7b9e50c9892bdf70ad694d39308fdf999fb03c7b1c6b102ffa8b3a902919dddb77c9993994cd4f0d529b386b314f49edd0af9ebc305f580f502fea8fb0197b3b16fcc8d2599af24e99f16a8e90a92c70699bb03b0ed0184000501ae013deb1ef5200caf07001a01ae01d001000604b601bd2bfd09860a8b8ff88f9d07b2e9c782d103aeaffdafdf02829ce4e9b90187a1aedbe73dbddb86e924f1e9eabf0ca5f8ce950ae29f97a909888efce103cbb587e30382daa9cb0293d384d54b0006038801abd58f29e1f589158bf4a70b869eb905fbd9ef13000501dd0198dee370cab725c3bd24e99f16c28b0a9e850699bb03b4d718000601dd01b11ef5200cbd06001a01dd01bf0100050bd20151040201030102010101220b0f0c0e000508ee011b01010108510302021701140201170110000e04ae01c12c8109860a8eadeff6a107b5998de7e503afb9fad28b0282efc9caed0187ccddb3b33dd1b68bdd24fdd3d3eb0ca9f19bf90ae5d9869d098b82f4b503ccc8acdf0383d6a6e70294abb4b97dcdf4f74dc4bafb29efa6fd1592d5f35b000501ab0184b98303000601ab018fdf70eec325cfc124e99f16c9a70aa1a90699bb03b5e317000601ab01c51ef5200cc106001a01ab01bb01000504a901b502000cc72c87098607b8e0b7ffc303b188f6c5cd0283ebe0dcfb01888de3b6e53deefed38b258fb2b1ed0cafe690cf0aeaefeccb098fb0e7f303cea5a499038590a2d10295affc8f49000601a801e9d3dd2a83b1eb159ce8a50b000501a80186ee9503000601a801d99971a4d525e1c724e99f16d4910aa69f11000501a801b501000601a801e31ef51f0cc706001a01a801b401020000000cc92c89098607b9f89bb28d03b1cdf596e3028495938dd50188a3bae2cb3df8ec95c52595a7a6c30cb1e2b7c10aeccce4850990eae3dd03ceeef6d70385cea19f0295dc94814c000501d6014df686d32a8a8ae515a0998b0c000501d60187d59b03000501d60199f1d771b6db25e7c924e99f16d7df0aa7f10699bb03b7fb18000501d6013eed1ef51f0cc907001a01d601b1010100000f0402022539030c151b0510000704ac0104010a3e10030203180b100d0201020201011213000b04aa01cd2c8d098607bca7e297a103b2d7f2b98f0284e7f7ef890188cee9ba973e8cc79ab925a1918fef0cb5db85a50af086d2f90993dedbb103d0829bd30386ca9ebb0296b4c3e545000601ab018eecbf2a97bcd915a6fad70b000501ab0189a3a703000601ab01a2d371dae725f3cd24e99f16defb0aab950699bb03b98717000601ab01811ef51f0ccd06001a01ab01ad010100000da702000cd32c93098607bfef8caeff03b4a6eeacd10285e48f819701898fefbdc93eaa8fe1e725b2efedf10cbbcff9fb0af59db9a709988cceef03d1df938d0388849aa50297b98bbb4f000601ab01b485a12aabc7c715b18d890b000501ab018bd8b903000501ab019aec8d7290f92685d324e99f16e9e50ab08b0699bb03bad918000601ab019f1ef51f0cd306001a01ab01a6010200000da502000cd52c95098607c186efe1c903b4ebecfde702868dc1b1f10189a5c6e9af3eb3fda4a125b8e4e2c70cbdcca0ed0af6fab0e10999c6cad903d2a8e5cb0388c298f30297e5a3ad4f000601d401c0b8972ab2a0c115b4bdef0b000501d4018cbfbf03000601d40184cb72a2ff268bd524e99f16edb30ab1dd0699bb03bb9f17000601d401a91ef51f0cd506001a01d401a401020000180b2a26040124030412040403010e0000000802193908010201021a06190b0105011028000a02d7010cdb2c9b098607c4ce99f9a703b6bae8f1a9028789d8c3ff0189e6ccece13ed1c5ebcf25cac3c0c90cc3c195c30afc91978f099df4be9703d485dd850389fc94dd0298e9eb8346000501a2014ee5d0f92ac6abaf15bed0a10aebd5f3058ef4d102fabaab019bce8572d991269ddb24e99f16f89d0ab6d30699bb03bcf131000601a201c71ef51f0cdb06001a01a2019d01010000000ce52ca5098603b993e287970288d8d4b7c1018ad381c7df3f82e9b7f125e88c87f70ccdaed7fd0b84e1ecb109a596a9a903d6f5f9bb038cb28de3029ac6e2bd01a2cf88bd4fa3cfc72ae7e89115cfc49f0ba9d4c1068eeaa7038baea9019cc8bb73b3af26bbe524e99f178aa30da4a30699bb03bfcf01d8b371ad3ff91ef51e0ce50c9f0aa70983038101e701a5694d372321150f0b07050301130d93010100000107008101ab002b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 175 0xde1021008301808021b0a1801050b081000074c01d70100050601d30100050601c10100051e01bd020f060404451602020201012815040701101300052201b50100050601b30100051c01af027816270b11011e111005050203010e1100052a01a90100050601a701000524019f02150405010107082108100d04051a1e0304030106010116050200000d95020100000d810209080f10113710012a01020201010e050cff02033a00310101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block15 (.cons rankEight1155Head1319component_01Block14 (.nil)))
      26 147 0xde10211070c0c11130c0f02030201350d0701101400053001d70100050601d10100050601c10100052401bd020e080119182a05012905010109030511000501010102160300052001b50100050601b30100051a01af020204020910041429031c300d00072101a70100050601a5020100000d9f02040201019c20030c1e140407010c050200000d9502011e00310101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1559,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2282 0xdef02000c9f2bd7098615d4f1b3c4f909ecb3c5fcb7079ca5e6c1d303a49197a9bd01fc8aa7cc8b018485b39bd53c82ba989b2481bcc1dd0c80beeb9f0ac1b9b9db08f2a9bbab03c0bde8c902fbb8beb9028d8bbedf7aa890f14bf1d9a528e2dafb14d998ad0aebd5f305e9c3ed6e000601ad018dc96ebbdd24e99f24d197168bf90a85b70699bb03acbd17000601ad019b1ef5210c9f06001a01ad01ee01000604ba01a32bdb098609efcfafa3db079ed3e6f88703a59abab6c901fcdcd6a0df0184b0c5c8813c9688acaf248d9ecde90c84b4efa30ac4f187ef08f59db2ff03c1d0ada502fcb4bbd5028de3b4e37ad08cad4c8abf9128f0848f14dff9f90aef9ba705ebb76200060bc80195bea56edfe924f5a324d1971693950a88db0699bb03adc918000601dd01af1ef5200ca306001a01dd01e90101000011041316170c010a0701030101310e011500060bc80103021601092701110302320b030203061011000b079a01ab2be3098609f68781f2a307a3afe7e4ef03a7ad80d0e101fe81b3ca87018586eaa0d93cbda4d4d724a4e2e6810c8ca0f7ab0acbe0a49708fb85a2a703c3f5b6dd02feacb68d028f93a0eb7ba083a54cbc8ae9298ad6b714edbd910af6a68f05ef9ed163000601b0019fdd6fa881258dab24d19716a1cd0a8f1000050e9001afe102000601b001d71ef5200cab06001a01b001df010005079501db02000caf2be7098609f9a2eb99c707a5dde89ba303a8b6a3dded01fed3e29edb0185b1fccd853cd0f2e8eb24b0c4f28d0c9096fbaf0acf97f2ab08fdf999fb03c587fbb902ffa8b3a9028feb96ef7bc7fee14cd4f0d52997ffcb14f49edd0af9ebc305f1929d67000501ae0196d0b96fcc8d2599af24d19716a8e90a92c70699bb03b0ed18000501ae013deb1ef5200caf07001a01ae01da01000602e301bd2bf509860a84c49be38507adfee9d9d903ac96decbd70280f485c7810186c8fce89f3d95c4afb124d9dc9cb70c9df489bd0adb9ac3f109888efce103c988ebfb0382daa9cb02929ef3fd4b000601b501abd58f29c6cfd1158bf4a70b869eb905f7e6e713000501b50197fafb70cab725c3bd24d19716c28b0a9e850699bb03b4d718000601b501b11ef5200cbd06001a01b501c90100090a8901c502000cc12bf909860a87e0858aa907b0acea908d03ada081d8e30281c6b49bd50186f48f94cb3da992c3c524e5bea8c30ca1ea8dc10aded29285098b82f4b503ca9bb0d70383d6a6e70292f6ea814f000601a801c4bafb29d3f8e51592d5f30b89e3ed05f9dab313000601a801abd770eec325cfc124d19716c9a70aa1a90699bb03b5e317000601a801c51ef5200cc106001a01a801c401000609fd01c72bff098607b3f1eae1db03aeedf6acb50282c1fa9ad30187b4ead78d3dc6c7e1e324f791bad50ca7db93c70ae3e5c7a3098fb0e7f303cbf797e1038590a2d10293fadb8745000601da01e9d3dd29e7f6c3159ce8a50b000501da0186ee9503000501da0198f4e171a4d525e1c724d19716d4910aa69f12000501da01b501000601da01e31ef51f0cc706001a01da01bd010100001d0a0103021b0c0c1817011503180b0e100000000b0202010201012f02186017010a0d0a0f0c0c01142e000b04aa01c92c81098607b588eafcf503afb2c7f2fb0282eb91c4fd0187cab3eda33dd0aeebed24fd82c0db0ca9d695c90ae5c1aead0990eae3dd03ccc0ba8f0385cea19f0294a6d68945000501ab014df686d329eecb8d15a0998b0c000501ab0187d59b03000601ab018d8f71b6db25e7c924d19716d7df0aa7f10699bb03b7fb17000501ab013eed1ef51f0cc907001a01ab01bb010100000db702000ccd2c85098607b7b6ebb3a903b0bbeb80870283bdc099d10187f5c699cf3de3fd80812588e4cce70cadcc99cd0ae8f8fcc10993dedbb103cdd2feeb0386ca9ebb0294fecc8d4f000601ab018eecbf29fbf4a115a6fad70b000501ab0189a3a703000501ab0199bdeb71dae725f3cd24d19716defb0aab950699bb03b98718000601ab01811ef51f0ccd06001a01ab01b6010200000db102000cd32c8b098607bafbec84f703b289dfd3d90284b98698cf0188b6a1dc913e81b29e9f259ab7def90cb3bd9fd30aee8cb1df09988cceef03cfaee5f50388849aa5029682bd934f000601d401b485a12a8ff1ff15b18d890b000501d4018bd8b903000601d40186f57290f92685d324d19716e9e50ab08b0699bb03bad917000601d4019f1ef51f0cd306001a01d401b00102000017012c1d0b04040301010b010c180d020406120000002912471a0b0d0a03020602020c28000a0596010cd52c8d098607bc92eca09103b2ceb19a9f0284e29dc2f90188cbeaf2a73e8b99a8a925a0a8e4ff0cb5b8a1d50aefe898e90999c6cad903cff888a30388c298f30296aeb89546000601a801c0b8972a96c6c915b4bdef0b000501a8018cbfbf03000601a8019fa372a2ff268bd524d19716edb30ab1dd0699bb03bb9f17000601a801a91ef51f0cd506001a01a801ad01000503e7010cdb2c93098607bfd7ecf1df03b49ca5edf10285dde3c1f701898cc6b4e93ea8cec6c725b1fbf7910cbba9a7db0af4fbce87099df4be9703d1d3efad0389fc94dd0297b2a99b46000501a9014ee5d0f92aaac4a715bed0a10ae4cb8b058ef4d102f8c383019ae8ad72d991269ddb24d19716f89d0ab6d30699bb03bcf131000601a901c71ef51f0cdb06001a01a901a701010000010700810d9d02000ce52c9d098603b6f3bdcecf0287abd895c90189f8b4a3d73ed9d1f8f925cfb195af0cc590b1e50afdc6d1b909a596a9a903d4c29b93038cb28de302998e90a54d00050196014fa3cfc72acbeb9915cfc49f0ba9d4c1068aeadf038baea9019be29373b3af26bbe524d197178aa3280007019601bfcf0200050196013ff91ef51e0ce507001a0196019c01020000000cf92cb10986018bd09081b33fbbd8dddd268a9bd1eb0cd8dec5f90b8edcd89d09b3d9ffcd03da9ef2df03919dffef029cc5deb901a1e4e6a5509fcce32b8eb8fd15f1ac9b0bbbafc50694acdb039098cd019dd5df7dc18126f7f924d19717aeaf0da4a30699bb03c58b01d8b371ad40dd1ef51c0cf90c970aa70983038101e701a5694d372321150f0b07050301130d870101019900330101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block17 (.nil))
      29 163 0xdef0200050601eb0100051e01e1021b0204331206110601090f1519010101101300054301db0100050601cb0100051d01c7021a01072a2f01220d0107050d0c050dc5020300000dbf1800052001bd0201020425020c2902020318180b010702031300072601b90100050601b10100052001af02040303180c0c121c012e030c01010102070112050200000da91b000506019d020100000d8902010900390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block18 (.nil))
      29 178 0xdf10200050601eb0100051a01e1024a1a04070e0231090a0203010c0f00054701dd0100050601cb0100052301c7020b02040f10150311076a060810200609090112050dc51800055f01bf0100051e01bd02060203302803021802120f010701071100072401b90100050601b10100051e01af0209040601121d052702020130090e010110050200000da9020100000d9f0267050b2f02300d0b181503010c050d9d020300000d8902013800370101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1553,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2208 0x11c0c0c27041b0c0902120405010e0000002b101c0403011818010e0a010c1f000b07a701a32bd5098615d1a1f7f7e309eae0f0d9ad079b8ba7fda103a3cafaf38f01fbe096c5890183efaaa4973bf8b690b923fbba89ef0bfebe83a50abfd8c8f908f59db2ff03bff2edd302fcb4bbd5028cdec1e57a93d88b4c8abf9128dbf2d914dff9f90aef9ba705e8c79f69000501b00194f4d36edfe924f5a324bf911693950a88db0699bb03adc918000601b001af1ef5210ca306001a01b001f101000502de01e702000cab2bdd098609f195adc8a5079fe4ffa3f903a5dcb9edb701fd84a2dba10184c5a4bbff3c9fbf8fd12492f2d6970c86a69cdd0ac6c4b49108fb85a2a703c296e6db02feacb68d028e8dd79d7ae3a7d34cbc8ae928f6b7f114edbd910af6a68f05ecacc767000501ae0195d5db6fa881258dab24bf9116a1cd0a8f1100050ea101afe102000601ae01d71ef5200cab06001a01ae01e601000608ce01af2be1098609f4afcbffe107a291eaf7a503a6e599aacb01fdd6a8e6ad0184f0a1c7f33cb383cf9d249ecefcab0c8a9aa9b90ac9faa9dd08fdf999fb03c3a8e39f02ffa8b3a9028ee5a1f94b000501b1014cd4f0d52983dabd14f49edd0af9ebc305ee9f13000605f50196869f6fcc8d2599af24bf9116a8e90a92c70699bb03b0ed18000501b1013deb1ef5200caf07001a01b101e101000504c401d102000cbd2bef098609ffcbb6c1f307aaaee3daff03aac3e7c0d101fff5be8d97018686d7b1c93cf7b3ade724c7d281f10c97f0d5fb0ad5f785a709888efce103c7a7d78d0382daa9cb029197e7bb4f000601b501abd58f29b293c7158bf4a70b869eb905f4f0c113000601b501b08d70cab725c3bd24bf9116c28b0a9e850699bb03b4d717000601b501b11ef5200cbd06001a01b501d001020300060d8f010dcd02000cc12bf309860a82e5d4f9af07acdbcfaeab03abccc6fde50280c7c498a30186b1d4bdbd3d8af7edb324d3aea8850c9be4e2d70ad9acfaf3098b82f4b503c8b9d3d10383d6a6e70291efb29750000601de01c4bafb29bfb6931592d5f30b89e3ed05f6e312000601de0197e0d170eec325cfc124bf9116c9a70aa1a90699bb03b5e318000601de01c51ef5200cc106001a01de01cc010200000504010202010101017306460215322e0301120000006e09190b0d1206150101013010030303102c000b08b501c72bf909860a87cd82ccc907b09ef0ebad03ad99d699c30281c2cda8f50186f2908fab3da89ecce524e4f8e1a30ca1d2f5e10adebdeba5098fb0e7f303ca94ceb7038590a2d10292f2e2a14b000601b101e9d3dd29d3aa85159ce8a50b000501b10186ee9503000601b101a9b771a4d525e1c724bf9116d4910aa69f11000501b101b501000601b101e31ef5200cc706001a01b101c501000505ac01c302000cc92bfb09860a899a91e8a707b1b5a6d58303adde85f88d0281ebd0aebb018787ced5a53db280eccb24eae6f4ad0ca3ccfc8f0ae098e68b0990eae3dd03caddccd90385cea19f02939ec7cf4f000501ab014df686d329d9fbab15a0998b0c000501ab0187d59b03000601ab01c1d971b6db25e7c924bf9116d7df0aa7f10699bb03b7fb17000501ab013eed1ef5200cc907001a01ab01c2010005089d01bf02000ccd2bff098607b3e292a8af03aee6e5b5a10282bdd6b9c70187b2cbe1993dc5c5ac9724f6c39ac10ca7c188eb0ae3cedbd70993dedbb103cbefc99d0386ca9ebb0293f692ab49000601a8018eecbf29e79df715a6fad70b000501a80189a3a703000501a80198f29d71dae725f3cd24bf9116defb0aab950699bb03b98718000601a801811ef51f0ccd06001a01a801be01020000000cd32c85098607b7a5b3e5b103b0b3f4d0ff0283b8dfca990187f387b3873de2ec8bc925888dd3df0cadaf9bf50ae8dfcc8909988cceef03cdcac4830388849aa50294f9c2b54c000601a801b485a129fb91e915b18d890b000501a8018bd8b903000601a801bb837290f92685d324bf9116e9e50ab08b0699bb03bad917000601a8019f1ef51f0cd306001a01a801b701010000000cd52c87098607b8bbe9cf8703b0f8a4afc90283e1e2cfdf018888c5f9813decceabaf258dfbe6e90cafa9a2a30aeabac6ef0999c6cad903ce93c2a50388c298f30295a5a7e34c000601ab01c0b8972a81e38f15b4bdef0b000501ab018cbfbf03000501ab0199d3a572a2ff268bd524bf9116edb30ab1dd0699bb03bb9f18000601ab01a91ef51f0cd506001a01ab01b5010005038301af02000cdb2c8d098607bbff8b8c8903b2c5b3cba70284dcebe0b10188c981caef3e89f58ae1259fc6a0870cb597b5ad0aefcbb7a1099df4be9703cfeebd8b0389fc94dd0296a8d7ed49000501d8014ee5d0f92a95d78115bed0a10c000501d8018ef4d103000501d8019a9c8b72d991269ddb24bf9116f89d0ab6d30699bb03bcf118000601d801c71ef51f0cdb06001a01d801ae01020000185e0101230802010407020e0c00000002020202020102020c0d0c0b066d100b010119181504162c000a0382010ce52c97098607c1ef989cb703b59ba2a4990286a9fafc8f0189b4baa8d13ebae0a9df25bcecffb90cbef9d5930af8929d9f09a596a9a903d2dbb4b5038cb28de3029883d2d3460005019f014fa3cfc72ab6edbf15cfc49f0adfa2fd0592f7ef02f789c5019b95b573b3af26bbe524bf91178aa3280007019f01bfcf020005019f013ff91ef51f0ce507001a019f01a3010100000d8f02000cf92cab09860289c499b3cb018b8babe4953f9cb6e7db25f7babe9d0cd2be94df0b899fe99b09b3d9ffcd03d8b5a38903919dffef029bb9c89f01a1958cd3509fcce32af99abb15f1ac9b0bbbafc50691a8ad039098cd019d88897d839726f7f924bf9117aeaf0da4a30699bb03c58b01d8b371ad40dd1ef51d0cf90c910aa70983038101e701a5694d372321150f0b07050301130d8e010200000d890209081008080704020201071c0204070110050d8502120102031015130718060b0502020e050d83020500000107008101d600310101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 162 0xe830200050601f70100052001f3021201010203180c0c1e09020715011703181300076c01e90100050601e30100050601d30100050601cd0100052201c7020f020106011818240a0119180e01020101020301141700053801c50100050601bf0100050601b90100050601b70100050601af0100052001a5020101134105030101010f1b0c07080201010112050200000d8f020100000d89020123003d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 207 0xe830200053701f9021d02172002100d080101014602010e050df7020300000df302020b040a4817011d0602030102020301102c00053401e90100050601e30100050601d30100050601cd0100052201c7020355040402191005020105060204010102020101141700053401c50100050601c10100050601b90100050601b70100050601b10100051c01a502020417043b061c0318090a0104010e050200000d9117000506018b020100000d8702130201010115030736040501013d04021800050101011605020400410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1549,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2560 0xe8702000c972bc5098615b584ade6bb09ddf6ac8bd50791d6e4cce9039fa7b9aec701f997d5cf910182c3a0d48f3baa9abdc123ccc38ba70beeebd98d0ab1ff9a8108ecc1cc8303bbaab3ab02f9c0c4810289ffebcd78f4a5a34bc08dcd28a6e1e114cbd5950ae4cb8b05e0fbd76e000501e70193b2ab6df3c524d19724b38d15fdc109feef0699bb03aaa518000501e7013cf31ef5210c9707001901e7010e8601020000220119300a040702010a0e1703060b0401011200000010020101010101193011030101171207120305011431000a14ae010c9f2bcd098615c38ce0cea309e4a8dabaed0796aef5c4e103a1b89e93cf01fabbabd8c9018398fec0d73bd196cbf923e3f3faaf0bf6d1a8e50ab8e8e4b908f2a9bbab03bdcdcc9302fbb8beb9028baec7a579c3dacb4bf1d9a528c19e9914d998ad0aebd5f305e4dfdf6a000601ba0193936ebbdd24e99f24b38d168bf90a85b70699bb03acbd17000601ba019b1ef5210c9f06001a01ba01fb01010300070caa01f702000ca32bd1098615ca90fa829709e7c1f1d2b90798dafe80dd03a2c0d0c69301fb8d96dda50183c3edb6fb3be4d4d39523efccb1f30bfac490d10abc9dc9d508f59db2ff03bedf98c702fcb4bbd5028c85f59179ebb59f4c8abf9128cebcb514dff9f90aef9ba705e6d1e36d000501b10194c3c76edfe924f5a324b38d1693950a88db0699bb03adc918000601b101af1ef5210ca306001a01b101f6010200000ded02000cab2bd9098609edf4a081d1079db38ef8d503a4d1b5ab9b01fcb0ece6dd018499cba3c33c8bd0e1cd2486fda0fb0c82a9e0a90ac387948d08fb85a2a703c182b1af02feacb68d028db4d0e955000601ae01bc8ae928e8f8ed14edbd910af6a68f05eab5eb13000601ae01a4af6fa881258dab24b38d16a1cd0a8f1000050dc101afe102000601ae01d71ef5200cab06001a01ae01ec01000602df01af2bdd098609f18db7999d079fdf97b4d103a5d9e7dddf01fd82d7ebb90184c4ba99e73c9f8ee8e92492d5d8bf0c869cc8950ac6bbf9a908fdf999fb03c293fde302ffa8b3a9028e8bfed54b000501b1014cd4f0d528f6978914f49edd0af9ebc305eca71300060c930195d4e36fcc8d2599af24b38d16a8e90a92c70699bb03b0ed18000501b1013deb1ef5200caf07001a01b101e701000502df01d702000cbd2beb098609fca5c8abe707a7f9b586c303a9b7988ecd01ffa18ebbfb0185dabeb7e53ce3a8828b24bbcb9aed0c93eeb3cf0ad2b4dbcb09888efce103c691c9990382daa9cb0290bddf8f4f000601ae01abd58f29a4c0eb158bf4a70b869eb905f2f6fd13000501ae0196fe9970cab725c3bd24b38d16c28b0a9e850699bb03b4d718000601ae01b11ef5200cbd06001a01ae01d601000602df01c12bef098609ffbedfc3b307aaa5bdc2bf03aabfcac19101fff2f9c0d7018685adae893cf6e689a724c7a3d2b10c97e19bbb0ad5e9c0e7098b82f4b503c7a395cd0383d6a6e70291958cfb4b000601b101c4bafb29b1df871592d5f30b89e3ed05f4e98113000601b101aecd70eec325cfc124b38d16c9a70aa1a90699bb03b5e317000601b101c51ef5200cc106001a01b101d1010005048701cb02000cc72bf509860a84a4c2a6e507ade7ca9cb903ac8c968cf70280edda87e10186c5d3dfbf3d9483949124d8e8a5d70c9dcdb79d0adaf8d8d1098fb0e7f303c8fdc89b038590a2d102929891dd4f000601ae01e9d3dd29c5ccb1159ce8a50b000501ae0186ee9503000501ae0197f79b71a4d525e1c724b38d16d4910aa69f12000501ae01b501000601ae01e31ef5200cc706001a01ae01ca01000605b001c92bf709860a85f18df2cb07aefdcebab703acd0afa699028196cfca8f0186db8b9ad13d9de297df24ded4c1b90c9fc6eb930adcd38b9f0990eae3dd03c9c6aeb50385cea19f0292c3e8d34b000501a8014df686d329cc9bbf15a0998b0c000501a80187d59b03000601a8018fb571b6db25e7c924b38d16d7df0aa7f10699bb03b7fb17000501a8013eed1ef5200cc907001a01a801c701000607f101cd2bfb098607b1a9d6f6b303add8e1d8dd0281e8baceeb018785fa90f53db1a09efb24eaacf8fd0ca3b9d2ff0ae087f0bb0993dedbb103cad7fae90386ca9ebb02939b96bf45000601ab018eecbf29d9b9db15a6fad70b000501ab0189a3a703000501ab0198bfe971dae725f3cd24b38d16defb0aab950699bb03b98718000601ab01811ef51f0ccd06001a01ab01c3010005048201bd02000cd32c81098607b4ebe3d0ad03afa5ada4c30282e39b95f50187c6a0c2ab3dcebda9e524fbf1cca30ca9a5eee10ae59788a509988cceef03ccb2adb70388849aa502949e9ba149000601af01b485a129eda78515b18d890b000501af018bd8b903000601af0188b77290f92685d324b38d16e9e50ab08b0699bb03bad917000601af019f1ef51f0cd306001a01af01bc01020000010700810dbb02000cd52c83098607b681e7eeab03afe9c6bde502838c90d8a30187dbd7fdbd3dd89cadb32581dde8850cab9fa2d70ae6f1baf30999c6cad903ccfb93d10388c298f30294c9f29753000601a801c0b89729f3f69315b4bdef0b000501a8018cbfbf03000601a801a0d172a2ff268bd524b38d16edb30ab1dd0699bb03bb9f17000601a801a91ef51f0cd506001a01a801ba01000602d301db2c89098607b9c3f4c8a503b1b69289cb028486f19fad01889bfeaef33df5b9b89d2593a2bbab0cb18bbeb90aec80d2dd099df4be9703ced5c69f0389fc94dd0295ccf6f945000501ab014ee5d0f92a87e3bd15bed0a10c000501ab018ef4d103000501ab0199e99f72d991269ddb24b38d16f89d0ab6d30699bb03bcf118000601ab01c71ef51f0cdb06001a01ab01b301000503dd01a902000ce52c93098607bfb289de9b03b48b9087f50285d3bceb9301898793d6cd3ea694caa325b0bfc6950cbaeac2870af4c4cfe309a596a9a903d1c1c5a1038cb28de30297a7a9c7490005019c014fa3cfc72aa8ef8315cfc49f0adbddc90592f7ef02f68df1019ae2a173b3af26bbe524b38d178aa3280007019c01bfcf020005019c013ff91ef51f0ce507001a019c01a801020000000cf92ca709860288ecd482df018addbea6813f87caeeaf25eaf9dbe90ccea8c9a30b85ccc9ef09b3d9ffcd03d799c3a503919dffef029adc8ee34000060196019fcce32aeb868f15f1ac9b0bbbafc5068fa5b9039098cd019cd4a57cd9fb26f7f924b38d17aeaf270007019601c58b020006019601dd1ef51d0cf906001a0196019301010000000cff2cad0986018b9de4d7b73fa4e7f99925fcbeaf8f0cd494e5850b8adbe1d909b887f38b03d8f3f5f30392d7fbd9029bdf93c501a0dffbc750c4e5c52afef3b915fbbecd0bc0d7d3069290bf0391d28b019d9cf37cd9fb2789ff24b38d17b9990da4a30699bb03c6dd01d8b371ad40fb1ef51c0cff0c8d0aa70983038101e701a5694d372321150f0b07050301130d8d010100000d89021c2c0f20030102020204010101010e050201af003f0101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1549,2,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xe01000576010e870200052201fd020b0109010101110502410730020f03010101010114050200000df71d00050601ed0100050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100050601bd0100050601bb0100050601b50100050601a901000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 148 0xe0100050181010e870200053301fd021202021803181518010119100701091010050200000df9020a230b03166216012b1f0a050df7020300000ded2e00050601e90100050601d70100050601d30100050601cb0100050601c90100050601c50100050601bf0100050601bb0100050601b50100050601ab01000506019501000506018f020100000d8b02010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1543,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2662 0xe8f02000c972bbf098615aab5abf1d109d98cce90df078e91e3fb9b039dd9c4daf501f89c8fd093018282c591cd3b8ce59fa323baeff9950be8fad3870aacebe4e308ecc1cc8303b9cecca102f9c0c4810288fbfac778b8ac894bc08dcd2892e48314cbd5950ae4cb8b05de8ea56e000501b30192e9a16df3c524d19724a18715fdc109feef0699bb03aaa518000501b3013cf31ef5210c9707001a01b3018e010006049a019f2bc7098615b8b6e2878909dfbbe6e0a70792e7cbad83039fe9a2a08d01f9bf94c6bb0182d7f8bda53bb3ce84cb23d2959cad0bf0dcb48f0ab3d1fe8b08f2a9bbab03bbf0d4d902fbb8beb9028aa9ffcf7987ba814bf1d9a528ad93ab14d998ad0aebd5f305e1f0bd69000601b601c9d96ebbdd24e99f24a187168bf90a85b70699bb03acbd17000601b6019b1ef5210c9f06001901b6010e8302000509f001ff02000ca32bcb098615bfb7bd91e509e2d3b3888b079592bf85f703a0f19182d901fa90d781cf018382d293913bc782b79f23dde7edf90bf4cda4d30ab7858adf08f59db2ff03bd81d8f502fcb4bbd5028b81829379af80fd4c8abf9128baaaff14dff9f90aef9ba705e3e1c96d000501b10193f9f56edfe924f5a324a1871693950a88db0699bb03adc918000601b101af1ef5210ca306001a01b101fe01000510b501f502000cab2bd3098609e982cbd7d30799e8a6b7df03a380eec7f101fbb3dbf7f70183d885bee93bedeb9cc723f58d91910bfcaf85db0abdeba48708fb85a2a703bfa3e1ad02feacb68d028caf879b4f000601ae01bc8ae928d4daa714edbd910af6a68f05e7c3e113000501ae0194daad6fa881258dab24a18716a1cd0a8f1100050de501afe102000601ae01d71ef5200cab06001a01ae01f40100060cbd01af2bd7098609ec9a97ffb7079c939a90d303a488ddaabd01fc859eb38b018482df94d53c819fcf9b2480dfe2dd0c809ff69f0ac19eb0db08fdf999fb03c0b4e5c902ffa8b3a9028d8689df4b000501ae014cd4f0d528e1f1fb14f49edd0af9ebc305e9b4ed14000501ae01958ac96fcc8d2599af24a18716a8e90a92c70699bb03b0ed18000501ae013deb1ef5200caf07001a01ae01ef01000604ad01bd2be5098609f7ace38ad507a4a9af87e903a7e4a183c701fea2c7829101859899818f3cc59780c124a9c180a70c8deb808d0acd919d8109888efce103c4b0b4ab0382daa9cb028fb6d2cd4b000601cd01abd58f299084e1158bf4a70b869eb905f080d713000601cd01b3ab70cab725c3bd24a18716c28b0a9e850699bb03b4d717000601cd01b11ef5200cbd06001a01cd01dd010100000704023027010301030123050402030e01040303141a00070ec9010dd902000cc12be9098609fac4afb2b907a6d4a2e0dd03a8ec8fe69301fef489bda50185c2f2d6fb3cd8cbb39524b593d1f30c91dbf0d10ad0c4a9d5098b82f4b503c5c1b8c70383d6a6e702908dd59150000601b201c4bafb299d9cb51592d5f30b89e3ed05f1f1e313000501b20196e3c770eec325cfc124a18716c9a70aa1a90699bb03b5e318000601b201c51ef5200cc106001a01b201d801000a049101c72bef098609ffa7e1ee8f07aa94d0a68b03aab7f5fa8501ffeead9683018682f997dd3cf5d9ff9324c6cfcca50c97c599b70ad5d0fcd3098fb0e7f303c79afef1038590a2d102919098f74b000601ae01e9d3dd29b0fff3159ce8a50b8f8bfb05f4dbb513000601ae01abf171a4d525e1c724a18716d4910aa69f11000501ae01b501000601ae01e31ef5200cc706001a01ae01d1010006048b01c92bf109860a80f3c8828107abaa8a92c503aafbedabab0280978eb3cd018698a682d33cffb498bd24ccb8f58b0c99bdd1d90ad7aac2fd0990eae3dd03c7e3c0ff0385cea19f0291bbda994b000501b1014df686d329b7cbdd15a0998b0b90eed505f5d3fb14000601b101c3ff71b6db25e7c924a18716d7df0aa7f10699bb03b7fb17000501b1013eed1ef5200cc907001a01b101cf01000506dc01cb02000ccd2bf509860a848b94a9e507add4fdebb903ac83dc8df70280e8d0eee10186c2ffd8bf3d92e8cb9124d88bc6d70c9daec29d0adaddcfd10993dedbb103c8f4c59b0386ca9ebb029292dcdd4f000601ac018eecbf29c4e3b115a6fad70b000501ac0189a3a703000501ac0197f49b71dae725f3cd24a18716defb0aab950699bb03b98718000601ac01811ef5200ccd06001a01ac01ca010203000602d401000cd32bfb098607b195abb0e703adcfc2a1e90281e2f4c7bf0187838699a13daff7978f24e9c7c1890ca397eb830adfeaa2cf09988cceef03cace8bc50388849aa5029395a0c347000601a801b485a129d8c6ef15b18d890b000501a8018bd8b903000601a801bcc57290f92685d324a18716e9e50ab08b0699bb03bad917000601a8019f1ef51f0cd306001a01a801c301010000000cd52bfd098607b2aae59da103ae93b9d38f02828bd5e589018798b384973db9d1b0b924efb0e9ef0ca590a3a50ae1c3e8f90999c6cad903cb96cdd30388c298f30293c0e1e54c000601af01c0b89729df92d915b4bdef0b000501af018cbfbf03000501af0198d4d372a2ff268bd524a18716edb30ab1dd0699bb03bb9f18000601af01a91ef51f0cd506001a01af01c101010000010700810dbb02000cdb2c83098607b5eb92e2cf03afdf9fe781028385f9bde70187d8b9c4f93dd6dffcb72580ece4a10caaf9cc8b0ae6d0bbf7099df4be9703ccf093fd0389fc94dd0294c3a5cb53000501a8014ee5d0f929f2f69715bed0a10ad6b5bb058ef4d102f4d4b301999cfd72d991269ddb24a18716f89d0ab6d30699bb03bcf131000601a801c71ef51f0cdb06001a01a801ba01000504ff010ce52c8d098607bbd6b480f103b2b2f4ddbf0284d1dfd1d90188c399dbc73e87a2fb89259dfbb09f0cb4d3e5b50aef909bc909a596a9a903cfdadec3038cb28de302969cebf5460005019f014fa3cfc72a93f1a915cfc49f0ba9d4c10682ebcf038baea9019a95c37c9c9126bbe524a187178aa3280007019f01bfcf020005019f013ff91ef51f0ce507001a019f01af010100000d9b02000cf92ca109860287e9abf9bd018a98da88e33ee8a8f8ad25d898c89b0cc88898890b808fdaed09b3d9ffcd03d5aff3cf03919dffef0299cff8c9430006019f019fcce32ad5e7cd15f1ac9b0bbbafc5068ca18b039098cd019c86cf7c9c9126f7f924a18717aeaf270007019f01c58b020006019f01dd1ef51d0cf906001a019f019a010005019f019502000cff2ca709860288e3cfd29b018ad8e0c9c53f85b7c4ab25e9d4c2cd0ccdf1c0ef0b859cadeb09b887f38b03d789b9f90392d7fbd9029ad2bcaf3d0006019901c4e5c52ae9cb8b15fbbecd0bc0d7d3068f8add0391d28b019ccef97c9c912789ff24a18717b999270007019901c6dd02000501990140fb1ef51d0cff07001a01990194010200000d9102000d832cab0986018b83ba9fb13f98ebf6ff25f5a794990cd1e2b1b30b88cfbabf09bafbeadf03d89abe950393d3f8f5029ba9bef301a090a1f550ddcbb12af6e2df1682a0990bc49d870690fbe90392cddf019cff957c9c9127968324a18717c0b50da4a30699bb03c7e901d8b371ad418f1ef51c0d830c870aa70983038101e701a5694d372321150f0b07050301130d900102019c00410101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1543,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 156 0xe9702000506018f020100000e850700050601ff0100050601f50100050601f10100050601df0100052301db0205020c0c180406020c600f0204031815031912050dd91800053701d30100050601d10100050601cd0100050601c50100050601c30100051f01bd0273051719270206010711150318010e050dbb020300000db11a000506019b010005060195020100000d9102010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1543,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 158 0xe99020005060191010005060185020100000e810700050601f50100050601f10100050601df0100052301db020d030106010b1d02062302041f180a0b020212050dd91800053901d30100050601d10100050601cd0100050601c50100050601c30100052101bd020e0402021b070d2b060b280d0301060210050dbb020300000db11c000506019d010005060195020100000d9102010900450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block19 (.cons rankEight1155Head1319component_01Block16 (.cons rankEight1155Head1319component_01Block13 (.cons rankEight1155Head1319component_01Block10 (.cons rankEight1155Head1319component_01Block7 (.cons rankEight1155Head1319component_01Block5 (.cons rankEight1155Head1319component_01Block4 (.cons rankEight1155Head1319component_01Block22 (.cons rankEight1155Head1319component_01Block21 (.cons rankEight1155Head1319component_01Block20 (.cons rankEight1155Head1319component_01Block25 (.cons rankEight1155Head1319component_01Block24 (.cons rankEight1155Head1319component_01Block23 (.nil))))))))))))))
      31 616 0xe8f02000c912bbf098615aabe87d8cd09d990c9a8a3078e94d7f2ef039ddaede2e101f89cf58887018282faa2d93b8cfdb2d723bafeb8810be8ffbdab0aacf0829708e893d8c503b9d080dd02f886c8970288fce6eb78b8dda54b9af4eb2892f4b714c1c2e30adfa2fd05de90d102f68df10192e9dd6dbdb324bf9124b38d15f2d709f9f90699bb03a8d3018b000601c001d51ef5210c910c8d08001801c0018e01000e02fa010e8102000c972bc9098615bc8eaf89d709e19295b2f9079484e5839d03a0b0dcbbd301f9ea84a3e50182eeb380bb3bbde8d1d523d8a597b30bf2e1dd910ab5b6e89508ecc1cc8303bcbcf88702f9c0c481028ad7e1d1799ca0df4bc08dcd28b48af514cbd5950ae4cb8b05e2efa36e000501ba0193e3876df3c524d19724bf9115fdc109feef0699bb03aaa518000501ba013cf31ef5210c9707001901ba010e8001020000010700810df702000c9f2bd1098615ca9bb4fddf09e7c6d2a1f10798debca9f503a2c29bb5fb01fb8e90b9fd0183c4ad98a33be4f1d0ed23efdde3db0bfac9f6c90abca2d3ad08f2a9bbab03bee0f18f02fbb8beb9028c86f78979ebf0a74bf1d9a528ced08d14d998ad0aebd5f305e6d4cb02f789c50194c48f6ebbdd24e99f24bf91168bf90a85b70699bb03acbd01d8b371ad3d9b1ef5210c9f0c910aa70983038101e701a5694d372321150f0b07050301130df6010201be001066010d9902000506019301000506019101000506018d020100000d870208050602010111080711080f17010e0b181912050d85020300000d85020f080e0b2504060118180a0501010401010212050d83020300000cfd020143003b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1531,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2443 0xe8f02000ca32bbf098615aa84c3b18109d8f6b5f3af078e81c190ab039dd291fbe501f897d7caa30182809bcbbd3b8bddffb323ba9ee6850be8dfccd70aacd48cf308f59db2ff03b9c6d9d102fcb4bbd50288f79c9756000601b7018abf912892889314dff9f90aef9ba705de819513000501b70192e6d16edfe924f5a323fcfb1693950a88db0699bb03adc918000601b701af1ef5210ca306001a01b7018e010200000e8502000cab2bc7098615b7f880a1d909df9fa383d70792d2d5b5f3039fdfe1819d01f9b9ba9aab0182d4f9f5b53bb2a092bb23d1acf1bd0bf0b9d0bf0ab3b3c3fb08fb85a2a703bbe6c1a902feacb68d028aa3f3ff5b000601b401bc8ae928ac9d9b14edbd910af6a68f05e1dfcd13000601b401c6a96fa881258dab23fcfb16a1cd0a8f1000050eb301afe102000601b401d71ef5210cab06001901b4010e84020006049301af2bcb098615bef1deda8509e2b3d9cbeb0794fb9fc8d703a0e6c8c3f901fa8aabc2af0182ffa98ab13bc5c19bff23dcf3f7990bf4a6d2b30ab6e39fbf08fdf999fb03bcf6b59502ffa8b3a9028afa9ff351000501ae014cd4f0d528b9a7df14f49edd0af9ebc305e3cee914000501ae0193f6956fcc8d2599af23fcfb16a8e90a92c70699bb03b0ed18000501ae013deb1ef5210caf07001a01ae01ff01010000000cbd2bd9098609edbb98c8b1079d89a38ab503a4beb2edbb01fca5b88ebd018493ce93e33c88f4fdad2485accb9b0c81e499890ac2ca9fed09888efce103c0ee8acf0382daa9cb028da8b9c952000601b101abd58f28e78ccd158bf4a70b869eb905ea948b13000601b1019dcf70cab725c3bd23fcfb16c28b0a9e850699bb03b4d717000601b101b11ef5200cbd06001a01b101ed01000504bd01e902000cc12bdd098609f0cfcf90c5079fb1ed9d9903a5c59ab09701fcf6a9b6c10184bdfda8df3c9c9686f12490f3d0f70c85d19afd0ac5f9fbb1098b82f4b503c1fdfebb0383d6a6e7028dfee5bd4f000601ae01c4bafb28f497911592d5f30b89e3ed05ec83a713000501ae0195cdbb70eec325cfc123fcfb16c9a70aa1a90699bb03b5e318000601ae01c51ef5200cc106001a01ae01e80100060aa001c72be3098609f5aea0fce307a2eedcb9af03a78fb5d4a101fdefd3b2c70184fdc488993cb987d59724a29e99c10c8bb4ddeb0acb81c4d7098fb0e7f303c3d5ec9d038590a2d1028f80a7ab4b000601de01e9d3dd2987e6f7159ce8a50b8f8bfb05eeea9113000601de01959d71a4d525e1c723fcfb16d4910aa69f11000501de01b501000601de01e31ef5200cc706001a01de01e1010100001a07010101590301021e0e03010d0503010201180005038f0110081c1d0c020218180c090101020e0f000b038d01c92be5098609f6f8bca0ed07a48381c2e103a7d2e9b5cf01fe988c86c9018592dbd2d73cc2d899f924a881dcaf0c8dab9ee50accd9b2b90990eae3dd03c49de6930385cea19f028fabbda54b000501b1014df686d3298eac9915a0998b0b90eed505efe1df14000601b101ad9371b6db25e7c923fcfb16d7df0aa7f10699bb03b7fb17000501b1013eed1ef5200cc907001a01b101df010005038d01db02000ccd2be9098609fa8cf2e98107a6abcbd5c503a8d9d0f8ab01fee8fdaecd0185bd8ae7d33cd5f9a3bd24b3c8e28b0c9198a0d90ad0898dfd0993dedbb103c5add9ff0386ca9ebb029081e9994f000601dc018eecbf299bb6dd15a6fad70b94b48905f1d0fb13000501dc0196dcff71dae725f3cd23fcfb16defb0aab950699bb03b98718000601dc01811ef5200ccd06001a01dc01da010200001801041d14170f010405181104020109080403011400000003020c242f010e08180e0b020c2a000a09ac010cd32bef098609feebc4d59f07a9e8baf1db03aaa3ec9cb501ffe2a7aad30185fcd1c78d3cf2eaf1e324c4f3aad50c96fbe3c70ad590d7a309988cceef03c785c7e10388849aa5029183ab874c000601b101b485a129af86c315b18d890b000501b1018bd8b903000601b101a4e17290f92685d323fcfb16e9e50ab08b0699bb03bad917000601b1019f1ef5200cd306001a01b101d3010100000dd102000cd52bf109860a80b5dff9a907aafcdffb8d03aae79ffde302808adffed5018691e991cb3cfcbbb6c524cad6edc30c98f2a4c10ad6e8c5850999c6cad903c7cdc1d70388c298f30291aec18155000601ab01c0b89729b5cbe515b4bdef0b000501ab018cbfbf03000501ab0197bcd772a2ff268bd523fcfb16edb30ab1dd0699bb03bb9f18000601ab01a91ef5200cd506001a01ab01d001000501ab01cb02000cdb2bf7098607aeb9cf97a303acb1bba1ed02818489fadb0186d1aff1853d99ad84eb24dc81b68d0c9ed5e7af0adbf08eab099df4be9703c9a5afb90389fc94dd0292b082ef49000501ab014ee5d0f929c99bcb15bed0a10acbe59f058ef4d102f1e1b7019884b972d991269ddb23fcfb16f89d0ab6d30699bb03bcf131000601ab01c71ef51f0cdb06001a01ab01ca01000503f601bf02000ce52c81098607b49f88c69d03af82be88d30282cea59ee50187bba5e5bb3dc9bfdcd524f8f384b30ca8a6ac910ae4a7b39509a596a9a903cc8d9187038cb28de3029487f0d149000501a2014fa3cfc729e9f5f515cfc49f0ba9d4c105fceca3038baea90198fc877ba0bd26bbe523fcfb178aa328000701a201bfcf02000501a2013ff91ef51f0ce507001a01a201be01020000000cf92c95098603b4a4c3d69f0285e2dbe6f901898f91cea73ea9e58ca925b2d6a0ff0cbbc7b5d50af595fce909b3d9ffcd03d1dcd4a303919dffef0297b7cc9546000601a9019fcce32aabaac915f1ac9b0bbbafc5068698af039098cd019aeba37ba0bd26f7f923fcfb17aeaf27000701a901c58b02000601a901dd1ef51e0cf906001a01a901a9010103000602c8010da302000cff2c9b098603b5eedefaa90286dc85e2ff0189ced8ade13ec6d6dacf25c480e9c90cc1aaf8c30afa9dc68f09b887f38b03d3b4c2850392d7fbd90298b98e83440006019f01c4e5c52abefaaf15fbbecd0bc0d7d30688ff990391d28b019bb3857ba0bd2789ff23fcfb17b999270007019f01c6dd020005019f0140fb1ef51e0cff07001a019f01a2010200000d9f02000d832c9f09860287acf78b830189f987c2dd3ed9f7e49325cfc7efa50cc597fab70afdcda1d309bafbeadf03d4c4b5f10393d3f8f502998fb9f7019ef0eed150ddcbb12acc84f31682a0990bc49d87068aeeb50392cddf019be2f17ba0bd27968323fcfb17c0b50da4a30699bb03c7e901d8b371ad418f1ef51d0d830bfb0aa70983038101e701a5694d372321150f0b07050301130d9e010200000107008101a800370101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1531,2,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 212 0xea902130202020309020904430202013b0d0110050200000ea10204030927180b010702020c01240b060810050e9f020300000e95350005060191010005060185020100000e810700050601ef0100050601eb0100050601e30100052201e10213050101181305270206011c1201011501010101141700051c01db0100051c01d5021302060702341d010102032e011a0e050200000dd31700050601cb0100050601c10100050601ab020100000da5021903081018071005113101011302030110050da3020300000d9f02012400450101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1531,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xea1020c090404112208200502014107010e050e9f020300000e951b0005060191010005060187020100000e810700050601ef0100050601eb0100050601e30100052201e102170530180d030402010117070f050e0201020301141700051a01dd0100051a01d502083e021503180d0b090408040c050200000dd31500050601cb0100050601c10100050601ab0100052501a5020a0b05010113051e12140101010118140316030114050da3020300000da1020100000d9f020e080330081010020102010101170e1b080112050d9d02033f00430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block30 (.cons rankEight1155Head1319component_01Block31 (.cons rankEight1155Head1319component_01Block32 (.nil))))
      14 949 0x82a01052401a90218301d022f72072d32020a050e000807f4010804fb01b7020100000eaf0201000a000b039801872ba3098614f9b0aea6cd09c2e7b7faa306fde5ba8cef0396a2bda8e101f3e1beb2877fd7d1b8d93a84f6bcd722e9adbe810bcde4bfab0a95868c9708e0f1edb303b1d7aedd02f5d0cf9102849ae8eb76a3bba54adcf69d27b6beb714b0cee50ad6b5bb05d0f6d168000601b60197dd6ce39524a18723fcfb15e0d109f1df0699bb03a5f517000601b601a31ef5210c8706001a01b601b5010100000ead02000c8d2ba909861583e6fbfb8f09c7c689e6c10781a2a9a9850397ecd8cceb01f4dae8ae8d0180979898933aa1e88afd22fad886cb0bd3c882990a9a8dd5bd08e59fe0f103b3af9cbf02f78acafb02859caad976deaad74b828eff27ca8e9d14bae1970adbddc905d3ddbb73000501e30190dfbf6d99a724b38d23fcfb15ebbb09f6d50699bb03a7c718000601e301c11ef5210c8d06001a01e301ac010200000901090409030d160218183f020202010201120000002202160a1a0e100301020119150f0c01102c000a04c3010c912bad0986158ae0dab3bb09cadac0aed50783caf3bbe90398f3c08fc701f5abd9d6910180c1c7ad8f3ab58994c123869f8ca70bd7b5848d0a9dbdb18108e893d8c503b4bf90ab02f886c8970285f2d6cd7785caa34b9af4eb27d798e114c1c2e30adfa2fd05d5ccd76a000601d2018fab6dbdb324bf9123fcfb15f2d709f9f90699bb03a8d317000601d201d51ef5210c9106001a01d201a701010000051615040113026115021b180802090201010101141a000702f2010e9f02000c972bb30986159597a887fd09cfb9929af3078787e2d7ff039abddbb3d101f6a583d2970181818e8cc93ad1fae2e72397c9d4f10bdd98c6fb0aa2c4faa708ecc1cc8303b696fe8d02f9c0c4810286f498bb77c0b9d54bc08dcd27eae8c714cbd5950ae4cb8b05d8b3c16e000501b70191d78d6df3c524d19723fcfb15fdc109feef0699bb03aaa518000501b7013cf31ef5210c9707001a01b7019e010200000e9502000c9f2bbb098615a38ae4f8d509d5e1ffab9b078bd8f6fdc7039ccbaab98901f7c6e6a29f0181d5ecb6c13af8bcf5ef23aed7e0a90be4f2cae30aa9a4b1af08f2a9bbab03b8b6e5e502fbb8beb90288a0f0a3019ef0eed14bf1d9a52884fdcf14d998ad0aebd5f305dc91f902f1e1b70192b6e56ebbdd24e99f23fcfb168bf90a85b70699bb03acbd01d8b371ad3d9b1ef5210c9f0bfb0aa70983038101e701a5694d372321150f0b07050301130e94010201ba00190101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1523,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2707 0x7041d161a15030c0c13011804010e000000150a020219061218100302031d0e1106030201011427000a1793010c9f2bb309861594edbc99dd09cfa68fdd930786f9e9b39f039ab7aff4b101f6a19cdfb70180ff8f87a93ad186ec872397848dd10bdd81af9b0aa2b0d3c708f2a9bbab03b6909bed02fbb8beb90286f090db52000501b7014bf1d9a527ea99e714d998ad0aebd5f305d8a8a114000501b70191d4ed6ebbdd24e99f23e4f3168bf90a85b70699bb03acbd18000601b7019b1ef5210c9f06001a01b7019f01000502eb019b02000ca32bb70986159be2c7c5e909d2b8b7e5c70789a0ed97a3039bbdbda1ed01f6f1d7fadb0181a9a1f1853ae49b84eb23a2c3b68d0be0ebe7af0aa5de8eab08f59db2ff03b79fafb902fcb4bbd50287c682ef55000601b4018abf9127f79bcb14dff9f90aef9ba705da969d13000601b40184b96edfe924f5a323e4f31693950a88db0699bb03adc917000601b401af1ef5210ca306001a01b4019a010006049c01ab2bbf098615a9ccde9e8109d8dd87f6af078deef4dfab039dc9d7fce501f892ceb1a30181fdc7c4bd3b8ac3b6b323b9c287850be8c0d7d70aacb983f308fb85a2a703b9bdd6d102feacb68d0288f1e79751000601b701bc8ae928919f9314edbd910af6a68f05ddf29513000501b70192e3d16fa881258dab23e4f316a1cd0a8f1100050ddb01afe102000601b701d71ef5210cab06001a01b7018f010100000e8b02000caf2bc3098615b0c1e9ca8d09dbefaffee3079095f8c3af039ecfe5aaa101f8e389ccc70182a7daae993b9dd7cf9723c581afc10becab8feb0aafe6bed708fdf999fb03baccea9d02ffa8b3a90289c7d9ab5b000501b1014cd4f0d5289ea0f714f49edd0af9ebc305dfe09114000501b10193939d6fcc8d2599af23e4f316a8e90a92c70699bb03b0ed18000501b1013deb1ef5210caf07001901b1010e8a0200050ef001f902000cbd2bd1098609e6efbc9c9907989ec5e1bd03a2a59489b301fafcd8ec850183bb9ca09b3be0dea5f523ed9efd930bf9dfd4b10abbc5ccb509888efce103bec1eee70382daa9cb028bf4a8f14f000601ae01abd58f28cbe795158bf4a70b869eb905e6a18313000601ae01b9e770cab725c3bd23e4f316c28b0a9e850699bb03b4d717000601ae01b11ef5200cbd06001a01ae01f801000602df01c12bd5098609ea81e4a4cd079ac5c9c5c103a3aba1b6ef01fbcd9487a90183e5af89f73bf3f2bed923f8dea5cf0bfdca8cc50abef38799098b82f4b503bfd182b30383d6a6e7028cca9b854b000601b101c4bafb28d8e8f91592d5f30b89e3ed05e88eff13000501b10194e9b370eec325cfc123e4f316c9a70aa1a90699bb03b5e318000601b101c51ef5200cc106001a01b101f301000502df01ed02000cc72bdb098609eedda0b19b079e808f9bc703a4f4b5bb8901fcc5ecf09f0184a4cba8c13c90d0e3ef2489fda2a90c83a9e0e30ac3f79faf098fb0e7f303c1a7dfe5038590a2d1028dcb86a34f000601ae01e9d3dd28ecabcf159ce8a50b8f8bfb05eaf3f913000601ae01b0e571a4d525e1c723e4f316d4910aa69f11000501ae01b501000601ae01e31ef5200cc706001a01ae01ec01000602df01c92bdd098609f0a6b4b5b5079f93d18dc903a5b7bc91e701fcee8abdf10184b9d4ddaf3c9a9af0a1248fdcf6c70c859efced0ac5cdfce10990eae3dd03c1efa9cb0385cea19f028df5ffad4b000501b1014df686d328f2ecc115a0998b0b90eed505ebeaf714000601b101c8cb71b6db25e7c923e4f316d7df0aa7f10699bb03b7fb17000501b1013eed1ef5200cc907001a01b101e9010005048d01e502000ccd2be1098609f3b8dcbde907a1bad4f1cd03a6bdc9bfa301fdbec5d9950184e3e7c78b3cadaf8985249b9c9f830c8989b5810ac8fbb7c50993dedbb103c2febd970386ca9ebb028ecbf1c14f000601ae018eecbf28ffeea515a6fad70b94b48905edd8f313000501ae0195f89771dae725f3cd23e4f316defb0aab950699bb03b98718000601ae01811ef5200ccd06001a01ae01e4010006048d01d32be7098609f89498cab707a4f59ac7d303a886ddc3bd01feb79ec28b0185a383e5d53cca8dae9b24acbb9bdd0c8ee9899f0acdffcfdb09988cceef03c4d59ac90388849aa5028fccdcdf4b000601ae01b485a12993b0fb15b18d890b99dc9705f0bded13000601ae01bfc97290f92685d323e4f316e9e50ab08b0699bb03bad917000601ae019f1ef5200cd306001a01ae01dd010006048701d52be9098609f9ddacced107a688dcb9d503a8c9e49a9b01fedfbc8fdd0185b88d9ac33cd3d7bacd24b29aeffb0c90dea5a90acfd6ad8d0999c6cad903c59ce4af0388c298f3028ff7d5e94b000601b101c0b8972999f1ed15b4bdef0b000501b1018cbfbf03000501b10196d7af72a2ff268bd523e4f316edb30ab1dd0699bb03bb9f18000601b101a91ef5200cd506001a01b101db010100000dd502000cdb2bef098609feb8e8db9f07a9c3a28fdb03aa92f89eb501ffd894f8d30185f7a9b98d3cf0b5dfe324c3b9ecd50c96bdf9c70ad4dac5a3099df4be9703c6f3c1e10389fc94dd0290f8c18755000501a8014ee5d0f929adb4c315bed0a10ac4dab7058ef4d102efea8f01979ee172d991269ddb23e4f316f89d0ab6d30699bb03bcf131000601a801c71ef5200cdb06001a01a801d401000506ba010ce52bf9098607afa4ebc9e503ace299d08b0281a1a8fced0186e0d8c1b33da0a89ddd24e09891eb0ca08885f90add8c989d09a596a9a903c9d9b2df038cb28de30292cf9eb946000501a2014fa3cfc729cdf8fd15cfc49f0ba9d4c105f8ecdb038baea9019895df7ace8526bbe523e4f3178aa328000701a201bfcf02000501a2013ff91ef51f0ce507001a01a201c901010000000cf92c8d098603b280dcb3b70284b3d185a10188b3b6d1ff3e808d99d12599d4dc970cb39c9edd0aedefbe9109b3d9ffcd03cfa594db03919dffef0295fcd99d46000601a9019fcce32a8f81f115f1ac9b0bbbafc5068292c7039098cd019a83db7ace8526f7f923e4f317aeaf0da4a30699bb03c58b01d8b371ad40dd1ef51e0cf93c001a01aa01b301010000010700810dad02000cff2c93098603b3c9f0b7d10285aca9ee970188f2d2f0c93e9cebbee725aaf3d8f10cb8fbf2fb0af2f3d6a709b887f38b03d0fbf28d0392d7fbd90296fdc4bb4d000601a601c4e5c52aa2c4c715fbbecd0bc0d7d30684f7c10391d28b019acb8d7ace852789ff23e4f317b99927000701a601c6dd02000601a60140fb1ef51e0cff07001a01a601ac01000501a601a902000d832c97098603b4cffde58d0285fce589bb01899ce5daa53eafffd7cb25b6b381ad0cbce6ab8f0af6a1918b09bafbeadf03d28b85d90393d3f8f50297d3b6cf43000601a001ddcbb12aafc6ab1682a0990bc49d870686e5bd0392cddf019afad97ace8527968323e4f317c0b527000701a001c7e902000701a0018f1ef51e0d8306001a01a001a8010200000da702000d852c9909860286a582d78d0189b1ef8f933eb9c9e3fd25bc92d5cb0cbedbc7990af7f7eebd09bcb5e6c903d2d2cfbf039491f7c30297feafd9019e86ccb950e9fea72ab6879d1685d0ff0bc5ffe10687dcbb03938bc9019b92bf7ace85279c8523e4f317c4830da4a307949703c8af01f9ef0182f141991ef51d0d850bf30aa70983038101e701a5694d372321150f0b07050301130da6010201a3003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1523,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 151 0xeab0200052001a1020101480605010903181a040b03010101010112050200000e9b1b0005060191020100000e8b0700050601f90100050601f50100050601ed0100050601eb0100050601e70100050601df0100050601dd0100050601d50100050601cb0100050601b50100051d01af020e091017015e1931080d03010c050dad020300000da9020100000da702012000430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1523,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 153 0xead0200051c01a1020240181007111504040309050a010e050200000e9b170005060191020100000e8d0700050601fb0100050601f50100050601ed0100050601eb0100050601e70100050601df0100050601dd0100050601d70100050601cb0100050601b50100052301af02061105033b0204020203182302030104030112050dad020300000dab020100000da902012600430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block34 (.cons rankEight1155Head1319component_01Block35 (.cons rankEight1155Head1319component_01Block36 (.nil))))
      14 880 0xd2801bb01001b2801d50100050601c30201030005038a010100000eb50201070012079e010ed302000bfb2b8f098614d6cfd68cf109b381a791bf06f29ac7aefb039180b7db9501f0cd87e9f37e83e5cfed39a4d18d8322afcaa1b50bbac3b5e70a8497c2c308d89686b703ac87ebc102f2dcd7bd0280eb8da7019ef0eed155ceaf8d26f589e317acd2d50c9dbdcb06dee3ab03aaf9c3018ea8c17ba0bd6bf6f123fcfb23e4f315cafd09e7f30699bb03a2d1018e000501b5013be71ef5220bfb07001a01b501d201000501b501c102000c872b9b098614ebaef8919509bcb89faadb06f98fd2db87039492dfe3c901f2beb9bbdf7f829e8d8139de8dd7af22d2889ae90bc682dea30a8e9ff2ef08e0f1edb303afb5a6a502f5d0cf910282ece3e375d4adad4adcf69d279c8f8f14b0cee50ad6b5bb05cd94b96c000601b501b7a56ce39524a18723e4f315e0d109f1df0699bb03a5f517000601b501a31ef5210c8706001a01b501c001000501b501b902000c8d2ba1098614f5dec993a709c193dbb7a906fcca98b18d0395dbf3e7e301f3b792a4d57fc1baabcb39faebfcc522e3a797c30bcbe2b2c10a93a48b8508e59fe0f103b18c83d702f78acafb0283edcf81768ef5af4b828eff27afd1e514bae1970adbddc905cff9b36c000501b5018ffed76d99a724b38d23e4f315ebbb09f6d50699bb03a7c718000601b501c11ef5210c8d06001a01b501b801000501b501b302000c912ba5098614fcd3d4bfb309c4a683bfdd06fef19c95910396e281959f01f487cdbff97febcd95a73a8e8095a922eee6bfff0bcfccead50a96d1c5e908e893d8c503b29b97a302f886c8970284c3c19576b5fadb4b9af4eb27bcd3c914c1c2e30adfa2fd05d1e7af6c000601b601aea36dbdb324bf9123e4f315f2d709f9f90699bb03a8d317000601b601d51ef5210c9106001a01b601b2010200000eab02000c972bab0986158783a5c1c509c981bfccab0782abe1eb970398ab9599b901f580a6a8ef0180aae9b3f13aaadebabf238085bcd90bd5acbef30a9bd5ddff08ecc1cc8303b3f1f4d502f9c0c4810285c4acb376f0c2dd4bc08dcd27d0969f14cbd5950ae4cb8b05d4cca902efea8f0190f5d56df3c524d19723e4f315fdc109feef0699bb03aaa501d8b371ad3cf31ef5210c970bf30aa70983038101e701a5694d372321150f0b07050301130eaa010201b900190101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1511,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2568 0xca32bab09861586afcde58509c8dbbad0eb07828fefa1d703989ebe9af901f4f8d8c3af0180a6eba9b13aa8f6ccff22fefaae990bd4fe8fb30a9bad90bf08f59db2ff03b3e4b09502fcb4bbd50285bc9cf353000601b7018abf9127cef8df14dff9f90aef9ba705d4b5e913000501b70190f1956edfe924f5a323c0e71693950a88db0699bb03adc918000601b701af1ef5210ca306001a01b701ab01000504c501a102000cab2bb3098615948beb98bd09cef9dfa2b30786d9a3ddbf039aa8cab69101f698acd3d70180fabbfb893acef8aca72395e1e7b10bdccba2bb0aa281a3e708fb85a2a703b680b6cd02feacb68d0286e6d3fb55000601b401bc8ae927e8e28714edbd910af6a68f05d88e8113000601b401cfcd6fa881258dab23c0e716a1cd0a8f1000050eac01afe102000601b401d71ef5210cab06001a01b401a001000607a901af2bb70986159af9f9f29909d288f1cb970788fdfdfbb3039badd0c3dd01f6e896dbeb0181a4a4a3f53ae1f99bfb23a195c3fd0be0b1ebff0aa5abadbb08fdf999fb03b78eb9e902ffa8b3a90287bbefbf51000501da014cd4f0d527f5d6db14f49edd0af9ebc305d9fa8d14000501da0191fee96fcc8d2599af23c0e716a8e90a92c70699bb03b0ed18000501da013deb1ef5210caf07001a01da019b0101000012030202011c120226010405301501010101120000000f1b3d1a02190c07040115040c28000a11eb010cbd2bc5098609dcfdf1d9f50790feb9e489039effa5f3a701f8ffc9f8b10182b6d1b2ef3ba4bca2e123c98ac8870bedd8edad0ab0fecfa109888efce103baffc58b0382daa9cb0289e68fed4c000601b101abd58f28a2ef81158bf4a70b869eb905e0b4b713000601b101a48b70cab725c3bd23c0e716c28b0a9e850699bb03b4d717000601b101b11ef5200cbd06001a01b10189010100000e8502000cc12bc9098609e08d8482d90793a39481fd03a084ac80f301f9cfb480c50182e0b9dbdb3bb7bd92b523d4bea4d30bf1bfb6f10ab4a8d8f5098b82f4b503bc8dc8a70383d6a6e7028abbabb155000601b501c4bafb28afe3d51592d5f30b89e3ed05e2a0c313000501b50193d3a770eec325cfc123c0e716c9a70aa1a90699bb03b5e318000601b501c51ef5200cc106001901b5010e8402000901b501fd02000cc72bcf098609e4e3dfbfef0796da9baeeb03a1cbf595a501fac7938ce301839f9698fd3bd3feb9f323e5cbefc50bf799a5970ab9a7e7b3098fb0e7f303bde2cd91038590a2d1028bbb94d74f000601b501e9d3dd28c392d3159ce8a50b8f8bfb05e582d513000601b5019a9171a4d525e1c723c0e716d4910aa69f11000501b501b501000601b501e31ef5200cc706001a01b501fc01020000010700810dfb02000cc92bd1098609e6aba8d4a10797ecc8bde503a28eb89c8b01faef8890ed0183b48aadb33bddbef1dd23eba5ddeb0bf98cc9f90abafcec9d0990eae3dd03bea9cedf0385cea19f028be5e2b959000501ae014df686d328c9ccfd15a0998b0b90eed505e5f8db14000601ae01b1df71b6db25e7c923c0e716d7df0aa7f10699bb03b7fb17000501ae013eed1ef5200cc907001a01ae01fa01000602df01cd2bd5098609e9babafd85079a91a2dbd903a393bea9d701fbbef299810183ddf2d69f3bf0bfe1b123f6d9bab70bfcf393bd0abea6f5f10993dedbb103bfb7d1fb0386ca9ebb028cbafdfd4b000601b1018eecbf28d6c1d115a6fad70b94b48905e7e4e713000501b10194e0fb71dae725f3cd23c0e716defb0aab950699bb03b98718000601b101811ef5200ccd06001a01b101f501000502df01ef02000cd32bdb098609ee9196ba9b079dc8aa88c703a4db87be8901fcb6d1a59f01849ccf93c13c8d8188ef2487e785a90c82cd81e30ac3a684af09988cceef03c18cd6e50388849aa5028dbae7a34f000601ae01b485a128e9f0cf15b18d890b99dc9705eac6f913000601ae01a7e57290f92685d323c0e716e9e50ab08b0699bb03bad917000601ae019f1ef5200cd306001a01ae01ee01000506f6010cd52bdd098609efd8dfcecd079edad797c103a59dcac4ef01fcdec6a9a90184b1c3a7f73c96c1c0d9248dc0f3cf0c84c0a6c50ac4fb89990999c6cad903c1d3d8b30388c298f3028de5b5854c000601b101c0b89728f0aaf915b4bdef0b9bbef105ebbcff13000501b10195bfb372a2ff268bd523c0e716edb30ab1dd0699bb03bb9f18000601b101a91ef5200cd506001a01b101eb010100000de502000cdb2be3098609f4afbb8be307a291dec4af03a6e593d9a101fdd6a5b5c70184f09fe5993cb382e897249ecebec10c8a9a94eb0ac9fa97d7099df4be9703c3a8dd9d0389fc94dd028ee59eab55000501c5014ee5d0f92983d9f70800090496018ef4d103000502f00196869d72d991269ddb23c0e716f89d0ab6d30699bb03bcf118000601c501c71ef5200cdb06001a01c501e4010200000201010101220509602407051701181304021218000706c8010dd902000ce52bed098607a7edc08f9103a9b1e2fb9f01ff9deec9f90185d8e4cba73ce2c4ffa924bb8fe5ff0c93daccd50ad2a3afe909a596a9a903c68be5a3038cb28de30290baa3954a000501ab014fa3cfc729a3fdc915cfc49f0ba9d4c105f2edaf038baea90196fca379d2b126bbe523c0e7178aa30da4a30699bb03bfcf01d8b371ad3ff91ef51f0ce53d001a01ac01d801000501ac01c302000cf92c81098607b3a583a4d503aecb81bf9b0282ad80f2dd0187a9ee97c33dc1c9adcd24f492b4fb0ca6dbbca90ae2f5e08d09b3d9ffcd03cbd1f5af03919dffef0293e4ace949000601a6019fcce329e4c4ed15f1ac9b0bbbafc505fc89eb13000501a60198e8af79d2b126f7f923c0e717aeaf0f000701a601c58b02000701a601dd1ef51f0cf906001a01a601c2010200000dbd02000cff2c87098603b092cad3cd0283a4dffefb0187e8cad4e53dde8ad58b25859fffed0cacb5aacf0ae7f4eecb09b887f38b03cda6fa990392d7fbd90294e4968f49000601a301c4e5c527c595b907000901a3019db3bd03000601a301af9979d2b12789ff23c0e717b9990e000701a301c6dd02000601a30140fb1ef51e0cff07001a01a301bc01020000000d832c8b098603b197d0e1990283f4ca878f018892b2fdd13df18bc4df2590d3dcb90cb09bf4930aeb9ef89f09bafbeadf03ceb4fdb50393d3f8f50295b9b1d346000601a301ddcbb127d1abd507000a01a30181c902000601a301deb579d2b127968323c0e717c0b50e000701a301c7e902000701a3018f1ef51e0d8306001a01a301b701000501a3010d852c8d098603b1da93e7ff02849cbf8b990188a7a792873dfacbfcc92596adcadf0cb28f98f50aecf3fd8909bcb5e6c903cefbff83039491f7c30295e3ffb5019ce7999550e9fea727d7b6e313fac2850aba8a9b059fe8cf02ecf7930199f68379d2b1279c8523c0e717c4830da4a3078cfb03c8af01f7f30181ed41991ef51e0d850be70aa70983038101e701a5694d372321150f0b07050301130db5010101a0003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1511,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xebd0200050601b30100050601ad0100050601a301000506019d020100000e8b023f010104332405060113050f021305030201010114050200000e852300052101ff020203180c0c081006040d013c0505010210050dfd1600053901fb0100050601f70100050601ef0100050601ed0100050601e50100052101db0206180108102f010c1b0207060c01020410050dd9020300000dc31c00050601bd0100050601b9020100000db702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1511,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xebf0200050601b30100050601ad0100050601a301000506019d020100000e8b02031803182207110e17060b0302040e050200000e851d00053a01ff0202020101250c23020404020118060a1d030112050dfd1800051701fd020f0d0b19741a01010d3902010c050dfb1200053301f70100050601ef0100050601ed0100050601e70100052101db0208050404031404073604072d0317010110050dd9020300000dc51c00050601bd0100050601b9020100000db702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block38 (.cons rankEight1155Head1319component_01Block39 (.cons rankEight1155Head1319component_01Block40 (.nil))))
      18 1279 0x136001cd020d0a160a0f02070f1602010130100302030112050ecb02031a000549010b04010101080e270b1601012907130202021213001b43010ef30200050601e70100050601d50100050601cb020100000ec7021906121820090302013a0f010c050ec502031a0014010106049e01000bf32afb098614b4869db0b509a3a5dee7bb06e6d7b4bae7038be1f4f7e901edbadfe1bf7cb187bfa138c4ec918f21f68dd7890ba7af9d8309f3b49ccf08d2ae978f03a6bc89c502f0e4dd8501fdbdd2c3019e86ccb954bf9bc126b480ef1785cda90c8983f706daa2a303a5afcf018cbac57ace856baed923e4f323c0e715bcc509e1ab0699bb03a0b9018b000601b201bf1ef5220bf306001a01b201f101000501b2010bfb2b83098614c1e2bae3ed09a9c483b98306eba0e8f6cf038dec81938101eedab3f1e77d84d890f938eaedf0b7228cf590a10baefcb08b09fa88aff708d89686b703a8d88ffd02f2dcd7bd01fee889cb73e9bec54a92c4d926cdea97149caa810acbe59f05c1fcf169000501b2018d98fd6bf6f123fcfb23c0e715cafd09e7f30699bb03a2d118000501b2013be71ef5210bfb07001a01b201e501010000000c872b8f098614d6ace6f18109b2f1bab3af06f28ef7d0ab0390fb93bbe501f0c9f28aa37e82918bbd39a3f0bfb322af90a6850bbab08cd70a8486ccf308e0f1edb303ac8299d102f5d0cf910280e7dc9774ddd8b94adcf69d26f4c89314b0cee50ad6b5bb05c7c1956f000601b901a6d16ce39524a18723c0e715e0d109f1df0699bb03a5f517000601b901a31ef5210c8706001a01b901d3010103000701b901cb02000c8d2b95098614e0d1fcf7cb09b7c895f0c506f5c5fefd990392c2dcd09701f1c1d196c17ec0edc8df39c0b1e6f122c09df0f70bc089fafd0a8985dbb108e59fe0f103add79ebb02f78acafb0281e7c5bd7597e5b34b828eff2787f79114bae1970adbddc905caa3a76c000501ba018eedbb6d99a724b38d23c0e715ebbb09f6d50699bb03a7c718000601ba01c11ef5210c8d06001a01ba01ca01020000010700810ec502000c912b99098614e7c08bd1a709bad7a899a906f7ead99b8d0393c7e2dde301f291bb9ed57eead5f1cb39d3b2d6c522cbd1cdc30bc3f0c4c10a8cafe58508e893d8c503aee5a1d702f886c8970282bce1815e000601b6019af4eb2794ebe514c1c2e30adfa2fd05cc8fb313000601b6019cd76dbdb324bf9123c0e715f2d709f9f90699bb03a8d317000601b601d51ef5210c9106001a01b601c401000501b601bd02000c972b9f098614f1e5a1d7f109bfae83d6bf06fba1e0c7fb03958fabf29501f3899aaaf37fa9b2aeed39eff3fe8322dcdf98b50bc9cab2e70a91aef3c308ecc1cc8303b0baa6c102f9c0c4810283bccaa754000601b601c08dcd27a89ae314cbd5950ae4cb8b05cef1c513000501b6018fe3c16df3c524d19723c0e715fdc109feef0699bb03aaa518000501b6013cf31ef5210c9707001a01b601bc010200000eb102000c9f2ba7098614ffc1bf8ba909c5cca8a88706ffeb9583e3039799b88dad01f4a8eebb9b7ffd8380c53a95f5ddab22f3c6d1cd0bd197c5ef0a988386eb08f2a9bbab03b2d6acf902fbb8beb90284e781af019ce799954bf1d9a527c2848b14d998ad0aebd5f305d2c9dd02ecf7930190c1f96ebbdd24e99f23c0e7168bf90a85b70699bb03acbd01d8b371ad3d9b1ef5210c9f0be70aa70983038101e701a5694d372321150f0b07050301130eb0010201b900210101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1499,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2569 0xeb302000cab2ba7098614fecaf892f909c596b6ceb706ffc3d2dbd3039787bcefbd01f49e8af68b7ff7b0b1d53a93ada29b22f281c7dd0bd0d5ed9f0a97c9c3db08fb85a2a703b2c396c902feacb68d0284dbc0df55000601b701bc8ae927c0a4fb14edbd910af6a68f05d2a9ed13000601b701bbc96fa881258dab239cdb16a1cd0a8fa30699bb03afe117000601b701d71ef5210cab06001a01b701b201000501b701ad02000caf2bab09861585b28a9aa509c8a2b397cb0781e683b3b703988bbbdd9901f4eda3eb8f0180a0ee99d13aa69ae8df22fda9d8b90bd4b8c8930a9af09c9f08fdf999fb03b3d089b502ffa8b3a90285b085d355000501b7014cd4f0d527cd8cbf14f49edd0af9ebc305d4948914000501b70190eab56fcc8d2599af239cdb16a8e90a92c70699bb03b0ed18000501b7013deb1ef5210caf07001a01b7010513b3010e9b02000cbd2bb90986159d9b89b3ff09d38ca797d10789deade6d5039bd9b7dd9b01f782bb84dd0181b286c5c33ae89a9fcd23a4f692fb0be1d286a90aa6b7d28d09888efce103b7bd9baf0382daa9cb0287d7f6e956000601b401abd58f27f9f6ed158bf4a70b869eb905dac7eb13000601b4018eaf70cab725c3bd239cdb16c28b0a9e850699bb03b4d717000601b401b11ef5210cbd06001a01b4019a01000608a801c12bbd098615a4829bbbab09d698a3e0e5078c80debeb9039cddb6caf701f7d1d3f9e10181dbc4adbf3afb87e69123b09ea3d70be5b4e19d0aa9deaad1098b82f4b503b8ca8e9b0383d6a6e70288acbbdd51000601ae01c4bafb2886deb11592d5f30b89e3ed05dcb28713000501ae0192bd9b70eec325cfc1239cdb16c9a70aa1a90699bb03b5e318000601ae01c51ef5210cc106001a01ae019501000601ae01c72bc3098609daea9ecec3078fb4a7c28f039ea3b4efc101f8c8b9a9a7018299e189b93b97ac8ff723c19abce10beb88e9cb0aaed8afb7098fb0e7f303ba9dbabd038590a2d10289aba38b4b000601ae01e9d3dd2899f9d7159ce8a50b8f8bfb05df91b113000601ae0183bd71a4d525e1c7239cdb16d4910aa69f11000501ae01b501000601ae01e31ef5200cc706001a01ae018d01000606f501c92bc5098609dcb09cf38d0790c5bfee81039ee5b4a6af01f8f085e3e90182aebffdb73ba0e2f39923c6eec58f0becfa97850ab0abdbd90990eae3dd03bae3f3f30385cea19f0289d5c5c54b000501b1014df686d328a0adb915a0998b0b90eed505e086bf14000601b1019af371b6db25e7c9239cdb16d7df0aa7f10699bb03b7fb17000501b1013eed1ef5200cc907001a01b1018b010100000e8702000ccd2bc9098609dfbc99bca10792e7f0c5e5039fe9b3948b01f9bf9ed8ed0182d7fde5b33bb3d0b9dd23d296d5eb0bf0dcf1f90ab3d2b49d0993dedbb103bbf0e6df0386ca9ebb028aaa8ab955000601b1018eecbf28ad94fd15a6fad70b94b48905e1f0db13000501b10193c9df71dae725f3cd239cdb16defb0aab950699bb03b98718000601b101811ef5200ccd06001901b1010e860200050cbb01ff02000cd32bcf098609e48e94a9ff07969bb9c9bb03a1afb1b8d501fab68488b30183969ac1ad3bcff4e3c323e392eef50bf6b0faa70ab8ccb98309988cceef03bdc493810388849aa5028ba8f1e74f000601b501b485a128c0b0a315b18d890b99dc9705e4d0851300050493019490817290f92685d3239cdb16e9e50ab08b0699bb03bad901d8b371ad3f9f1ef5200cd324001a01b601fe0102030007049401fd02000cd52bd1098609e5d492cec90797acd1f5ad03a1f1b0efc301faddd0c2f50183aaf9b5ab3bd9abc6e523e8e6f7a30bf8a2a7e10aba9fe5a50999c6cad903be8accb70388c298f3028bd394a14f000601af01c0b89728c6e48515b4bdef0b9bbef105e5c5930387bfd90194a7b778d6dd268bd5239cdb16edb327000701af01bb9f02000701af01a91ef5200cd506001a01af01fc01020000000cdb2bd7098609eaa68dbca7079ae09af98303a3b7af948d01fbd4b5f2bb0183e99691a53bf5cff0cb23f9e390ad0bfdf6b08f0abf99ea8b099df4be9703bfddf8d90389fc94dd028cd1fbcf52000501af014ee5d0f928d9ffab15bed0a10ba0e6ff05e8a4bd0388f9970194edd978d6dd269ddb239cdb16f89d28000701af01bcf102000701af01c71ef5200cdb06001a01af01f5010005048c010ce52be1098609f28484f39907a0b694d4bd03a681aca6b301fd9ab497850184d0f0d59b3ca4e1e0f5249687ba930c87ad93b10ac7bac7b509a596a9a903c2be97e7038cb28de3028ea5a7f14c000501b0014fa3cfc728fa829515cfc49f0ba9d4c105ecee8314000501b00195e2e778d6dd26bbe5239cdb178aa30f000701b001bfcf02000601b0013ff91ef5200ce507001a01b001e901000905d901d302000cf92bf5098607abe2888bb103ab95a6caff0280a6b0e0990186a0a5dd873d8385c1c924ced08ddf0c9a9ad9f50ad7fc828909b3d9ffcd03c7fed68303919dffef0291cc80b549000601ad019fcce329ba87e915f1ac9b0bbbafc505f6818f13000501ad0197cd8378d6dd26f7f9239cdb17aeaf0f000701ad01c58b02000701ad01dd1ef51f0cf906001a01ad01d2010203000604a901000cff2bfb098607af95d18f8703acdba4efc902819d968fdf0186dec2b9813d9fa9ebaf24dfcca6e90c9feee2a30adcf686ef09b887f38b03c9d282a50392d7fbd90292cae7e3019bc7e5f150c4e5c5279cfcc554000901a8019db3bd03000601a80193a578d6dd2789ff239cdb17b9990e000701a801c6dd02000601a80140fb1ef51f0cff07001a01a801cb01010000000d832bff098607b1b881e6eb03addfa3dda50281ecaf84e301878880a0fd3db297b1f324eaf4b7c50ca3d1bd970ae09cdfb309bafbeadf03cadef5910393d3f8f502939facd77d8e9ff950000501d401a986b103000a01d40181c902000601d401c29178d6dd279683239cdb17c0b50e000701d401c7e902000701d4018f1ef51f0d8306001a01d401c7010100006c03040209421302121f0101120201020101120000003a094d150101111703060c0d0c28000a02e4010d852c81098607b2c99a92dd03aea1a39493028293fbbfa501879cdf94fb3dbbce959524f0c8bff30ca5c2ead10ae1f08bd509bcb5e6c903cba5aec7039491f7c30293c9cf917da1bb9f4a0005019d01af8ba7030009019d019fe8cf030005019d0198d9c778d6dd279c85239cdb17c4830f0007019d01c8af020006019d0141991ef51f0d8507001a019d01c501010000010700810dad02000d9d2c990986018995d284e33eacdfbcad25b4b9a49b0cbc938c890af5d89eed09cdedb4c103d1f2dfcf0399f9e6eb0297c4ecc97f8882e748cc95f927f7c6af13e69da10aafb9ff05a9bd9702ea8497019af2cf78d6dd27e49d239cdb17efab0da4a30785df03cef701f5f70180e9429123911c0d9d0bdb0aa70983038101e701a5694d372321150f0b07050301130dac010200000da902110f0110051602020d04070603040c0110050201b8003f0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1499,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 134 0xebf0200050601b30100050601af01000506019b01000506019701000506018f01000506018d010005060187020100000e810700050601fd0100050601f70100050601eb0100050601d30100050601cd0100050601c90100052001c702200d031701181818180f020202030308060812050200000dad020100000da902012300430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block42 (.nil))
      20 1540 0xf9902000be72ae3098621bce7f3a4eb148af1c5968d0990caf0f2e306d8fb9787af0385c3d0a6a101e9dbe3b0c77ab695ca9937d2e6f39721b1d7abc10b90c7e3eb09dfb7e2d708c9d2b093039fe7f69d02edf0e5b101f9beadab019ce799955394e4b925e6c4f716d78fe10bf0d7bf06d3c0d7039eddd7018a9f9d79d2b16ac2b523c0e7239cdb15a6f109d7bf0699bb039d950194000601b901831ef5230be706001a01b90198010200000f8502000bf32aef0986149fa6fbac910999eee6ce9f06dfe2a98edb0388cfccefb501ebc9ae8fd37bb2cf828d388bafc6e321d3cfddd50b9beff4c709e9abeca308d2ae978f03a38ecee102f0e4dd8501fbbbfc87019e86ccb953e9a9ad268cfbc316ee96f50bfce1ab06daa2a303a283a3018babe17ace856baed923e4f3239cdb15bcc509e1ab0699bb03a0b90193000601b901bf1ef5220bf306001901b9010f84010204000705fd01f902000bfb2af7098614acf59fbae909a086dfe0c706e4a78abea3038ad7cacaed01ece7dff9db7c85cad28538b18ad3eb21ea9fff8d0ba3b5aaaf09eff99dab08d89686b703a5a8b4b902f2dcd7bd01fce585ef72f3dfe14a92c4d926a6cacb149caa810acbe59f05bcaf9d6c000501b3018c89b96bf6f123fcfb239cdb15cafd09e7f30699bb03a2d118000501b3013be71ef5210bfb07001a01b301f801000607b401872b83098614c1aad5d0ed09a9aad5bc8306eb8e9cc5cf038de3c7948101eed5aad8e77d828489f938e9d3a7b7228c98b1a10baeddbb8b09f9eda6f708e0f1edb303a8cf8cfd02f5d0cf9101fee2d4cb50000501b6014adcf69d26cd819714b0cee50ad6b5bb05c1edf114000601b60195fd6ce39524a187239cdb15e0d109f1df0699bb03a5f517000601b601a31ef5210c8706001a01b601e5010100000edd02000c8d2b89098614cbc5b0dbef09adfcd0a9e106eec1e5c9a5038fa9c5b8cb01efcc9088ad7dc0a0e5f33985f7d19d229d94caab0bb4b1c3b909fee7abdd08e59fe0f103aaa2b99f02f78acafb01ffe1bbf95a000601db01828eff26e09cbd14bae1970adbddc905c4cd9b13000501db018ddc9f6d99a724b38d239cdb15ebbb09f6d50699bb03a7c718000601db01c11ef5210c8d06001a01db01dc0102000068020909126215030a08030101020e000000184201032e070d03010301010c24000a05dd010c912b8d098614d2acc2e39b09b188ccf2f506f0e496a1890390adc4a6a701f09ba8fdb17de9decdef3998e597e122a8bcdb870bb8949ead0a828e84a108e893d8c503abafac8b02f886c8970280b680ed51000601ba019af4eb26ed848114c1c2e30adfa2fd05c6b7b713000601ba018b8b6dbdb324bf91239cdb15f2d709f9f90699bb03a8d317000601ba01d51ef5210c9106001a01ba01d701010000010700810ecf02000c972b93098614dcc79dee9d09b5dac7e0d306f497dfa4df0391f3c2caf101f1928eacf77ea7fba9e939b589c1c722b9b8f4910bbde8a6db0a8788898708ecc1cc8303ad82d8ad02f9c0c4810281b4e89b5e000601b601c08dcd27809fa714cbd5950ae4cb8b05c996e113000501b6018ed1ad6df3c524d197239cdb15fdc109feef0699bb03aaa518000501b6013cf31ef5210c9707001a01b601ce010200000ec302000c9f2b9b098614ea95c1fcf509bbf2c0f2fb06f8dcc0d4a70393fbc0a6a901f2b0c096ff7efaf6f9e139dae4cecf22d08995c90bc5addcc30a8dd5ba8f08f2a9bbab03af9cbe8502fbb8beb90282ddf2835a000501b3014bf1d9a52799eeaf14d998ad0aebd5f305cceb9914000601b301af856ebbdd24e99f239cdb168bf90a85b70699bb03acbd17000601b3019b1ef5210c9f06001a01b301c201020000000ca32b9f098614f0fcd484a109befebdbc8f06fafef1ac8b0394ffbf948501f2ffd98c837fa4b4e1dd39edd2959322dbb1a6a50bc990b7b70a90fc92d308f59db2ff03b0a9b0f102fcb4bbd50283b2b6f7019bc7e5f14c8abf9127a6d5f314dff9f90aef9ba705ced5b502ea8497018fddf16edfe924f5a3239cdb1693950a88db0699bb03adc901d8b371ad3daf1ef5210ca30bdb0aa70983038101e701a5694d372321150f0b07050301130ebd010101b600250101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1499,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xebf0200050601b50100050601af01000506019d01000506019701000506018f01000506018d010005060189020100000e810700051d01ff0209020249160109100a0608190c050dfd1200052701f70100050601eb0100052101d502110402010c0c181e0f0201170117120810050dd31600054101cd0100050601c9020100000dc702060d020340080c0902010b240a030c0110050200000daf021f013010081002010101010108220616030112050dad020300000da902013e00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block44 (.cons rankEight1155Head1319component_01Block43 (.cons rankEight1155Head1319component_01Block45 (.nil))))
      20 148 0xd018601fb0211070612180e20320a03040601010e050ef9020316001173010130010414110501012d03051101010f00077301d102110619073f260c0d040501020c050ecf020314002862010f9b020100000f870800050601f90100050601e70100050601df0100051e01d9020f02050119112b0601020309270c0c0110050200000ecf020100000ec502012100250101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1493,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1906 0xe8f02000ccd2bc3098609dabd88dbef078f9397baeb039e94adc9a501f8bfb4f8e301829583acfd3b9598e5f323bff5a3c50bead1e1970aaea893b30993dedbb103ba8db1910386ca9ebb0289a1d0d750000601af018eecbf2898bed315a6fad70b94b48905def6d50385c8b10192fe917898f325f3cd238ad516defb27000701af01b98702000701af01811ef5200ccd06001a01af018e01000508eb010cd32bc9098609df8cd3a1f10792c581a9f5039fd9c6b5fb01f9b5ddb9fd0182d38098a33bb1aed0ed23d0e8e3db0bf0a2f6c90ab39fd3ad09988cceef03bbdff18f0388849aa5028a9ff7894c000601ae01b485a128abd08d15b18d890b99dc9705e1d4cb038781ef0193c48f7898f32685d3238ad516e9e527000701ae01bad902000701ae019f1ef5200cd306001a01ae018701010000000b2bcb098609e0d1ec8ec70793d5cfa4a303a09ba484ed01f9dd95cfdb0182e7d4bc853bbae0c9eb23d6b9f98d0bf293a8af0ab4f293ab0999c6cad903bca686b90388c298f3028aca83ef51000601dd01c0b89728b280cb15b4bdef0b9bbef105e2c99d0387bfd90193dbb97898f3268bd5238ad516edb327000701dd01bb9f02000701dd01a91ef5200cd506001901dd010e85010100001608040101240c2618250e0412000601ef010f09040301020218181e2a080f010c0902021213000b01d901db2bd1098609e5a1b6d4c9079787b993ad03a1e0bcf1c301fad3be90f50183a5d1a7ab3bd6f6b4e523e7adb9a30bf7e4bde10ab9e9d3a5099df4be9703bdf8c6b70389fc94dd028bc8aaa14b000501d9014ee5d0f928c5928515bed0a10ba0e6ff05e5a79314000501d90194a1b77898f3269ddb238ad516f89d0f000701d901bcf102000701d901c71ef5200cdb06001a01d901fd0101000007020b39011b18070903030101010e0000001a020311071d2c1c18050709020225000b05dd010ce52bdb098609ecfbb2f3f7079cdabef79303a4a990fbfd01fc98d6fdcb01848cf6da953c85f091db2483c3a49d0c8196b6df0ac286939b09a596a9a903c0d7b189038cb28de3028d9aea9f4c000501ac014fa3cfc728e584bb15cfc49f0ba9d4c105e9eead14000501ac019596897898f326bbe5238ad5178aa30f000701ac01bfcf02000601ac013ff91ef5200ce507001a01ac01f101000505d601db02000cf92bef098607a880cabedf03a9bab990f101ffa388d6f70185dbc1bfe93ce3e3cbc724bbeefa910c93faa8db0ad2bf938709b3d9ffcd03c69586ad03919dffef0290bfea9b49000601ac019fcce329a4e9a715f1ac9b0bbbafc505f2fce113000501ac0196ffad7898f326f7f9238ad517aeaf0f000701ac01c58b02000701ac01dd1ef51f0cf906001a01ac01da01000505c901d502000cff2bf5098607abb2b4ade903aaffd1fdc7028099b19891018699beab8f3cfff9b6c124cce2baa70c99cbbe8d0ad7b6d38109b887f38b03c7e7c6ab0392d7fbd90291be90cd019af88c9f50c4e5c529b7fae115fbbecd0bc0d7d305f5dad762000601a801c5ab7898f32789ff238ad517b9990e000701a801c6dd02000601a80140fb1ef51f0cff07001a01a801d401000506c9010d832bf9098607add3d0a2c503ac838d9bab0280e8a1c3cd0186c2e6f2d33d92dda8bd24d884e58b0c9daca1d90adadbd2fd09bafbeadf03c8f3f0ff0393d3f8f5029292aa997cce93974a000501d60194f3df03000a01d60181c902000501d60197f3ff7898f3279683238ad517c0b50f000701d601c7e902000701d6018f1ef51f0d8306001a01d601cf010100001b020101010133180e01040f2401010f04061200000013030518182a01040108340505030e2a000a04fa010d852bfb098607aee49e9cf303acc4eaea9d02818fd9d9ab0186d7bb96b53d9c8fa1bb24ddd5fabd0c9f9cd3bf0adcae92fb09bcb5e6c903c9ba86a9039491f7c30292bcb6ff7ce1a4d14a0005019f019af5c9030009019f019fe8cf030005019f01988ba97898f3279c85238ad517c4830f0007019f01c8af020006019f0141991ef51f0d8507001a019f01cd010100000db502000d9d2c9309860284e8fbde930188cfaec3cd3e8ce6cda325a1a3fb950cb5e1a9870af08c92e309cdedb4c103d08486a10399f9e6eb0296b5d0c77ec6f689470005019901e38bc1030009019901a9bd97030006019901a3a17898f327e49d238ad517efab0e0007019901cef70200070199019122ff1d0d9d06001a019901b4010005019901b102000da12c9709860188f8d78b913e9fcabf9f25acc6a5f90cb9c28cd30af3b192df09d0e1ac9503d190b0f5039af5e487029789ea937eed98fd3b0005019301ef8f9503000a0193018ba3020006019301d1f57898f327f0a1238ad517f6c70e000801930183010007019301a522ff1c0da106001a019301b0010200000daf02000da32c9909863ea8fcb89d25b297bbab0cbbb2beb90af583d2dd09d29ba7ff03d1d6c69f039bb3e2d50297b3f6f97f80aab748a6fd9727f590ff13dc8aef0aaa91f105abf2a902e8cad9019ae99f7898f327f6a3238ad517fa950da4a307829103d0c901f4f90180a742af22ff1b0da30bd50aa70983038101e701a5694d372321150f0b07050301130dae01020196002b0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1493,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block47 (.nil))
      32 2395 0xf8f02000bf32ae909861494f7aaa9ff099593aac1d106dca7e3b8d5038786b8eb9b01ead0d5a6dd7af3b2e3c337eed1a1cd21c2b0e0fb0b9690a0a909e4a7d48d08d2ae978f03a1b7f1af02f0e4dd8501fabb90e971ecaac749e0f98125f9b8ed148ee6e90ac4dab705b5f5eb6d000501b5018ae4af6baed923e4f3238ad515bcc509e1ab0699bb03a0b918000601b501bf1ef5210bf306001a01b5018e010200000f8302000bfb2af1098614a2bed1e6a7099ba88df4a906e0ea9ba28d03898dafa6e301ebeeb5fdd57bc683f2cb38949985c521d8f5b6c30b9dd1e7c109eaf1d48508d89686b703a3d0c6d702f2dcd7bd01fbe3c48172b8f0af4a92c4d92692fae5149caa810acbe59f05b9c8b372000501b3018bc1d76bf6f123fcfb238ad515cafd09e7f30699bb03a2d118000501b3013be71ef5210bfb07001901b3010f8202000608fe01872afd098614b6e9cd80e309a4c7a380ad06e7cdef80a1038c97e1808f01eddb8780897cc1fdc99738ccc4dbb921fadcb6ef0ba8f492a509f4e0d3f908e0f1edb303a6f5c6d302f5d0cf9101fde090e550000501b6014adcf69d26b99dd914b0cee50ad6b5bb05bf849f14000501b6018ccdd36ce39524a187238ad515e0d109f1df0699bb03a5f518000601b601a31ef5210c8706001a01b601ef01000504df01e702000c8d2b83098614c0ff8ace8109a996edc6af06eaffd8efab038ddcf9ece501eed1afc1a37cfffab4bd38e8dac6b3228bcff7850baec5a7d709f9d893f308e59fe0f103a8c886d102f78acafb01fedeb79754000601c801828eff26ccaf9314bae1970adbddc905c1e29513000601c80193d16d99a724b38d238ad515ebbb09f6d50699bb03a7c717000601c801c11ef5210c8d06001a01c801e6010200003c3008330d09080502010a10000701e2010ee102000c912b87098614c7e2deac9509aca19f9fdb06eda0f4e487038ee0b58ac901efa09fecdf7da9a2fc8138fbbeb8af2296f2a1e90bb2a68ba309fcfd93ef08e893d8c503a9d4b1a502f886c89701ffb2d0e355000601e1019af4eb26d9908f14c1c2e30adfa2fd05c3cbb913000501e1018dc2a56dbdb324bf91238ad515f2d709f9f90699bb03a8d318000601e101d51ef5210c9106001a01e101e00102000011041b063d1d13030f02040201030e000000030d03021e090c090f140202330907040101122a000b0bdc01972b8d098614d1f89bf9b309b0f0e9e5dd06f0d2ded3910390a5cdf79f01f096c8adf97de79fe7a73997d4a3a922a7e5e1ff0bb7f7a0d50a81f4d3e908ecc1cc8303aba6f1a302f9c0c4810280b0f79550000601b601c08dcd26eca1c914cbd5950ae4cb8b05c6a9af13000601b60188a36df3c524d197238ad515fdc109feef0699bb03aaa517000501b6013cf31ef5210c9707001a01b601d7010100000ecd02000c9f2b95098614dfbfc3b5db09b785cd98b506f59596bcc90392acc4b2e701f1b4a984f17eb9f0f6af39bd9c87a122beaab7c70bbfb8e7ed0a88bed3e108f2a9bbab03adbfc6cb02fbb8beb90281d9aaad5a000501b6014bf1d9a52785e3c114d998ad0aebd5f305c9fbf714000501b6018ee5cb6ebbdd24e99f238ad5168bf90a85b70699bb03acbd18000601b6019b1ef5210c9f06001a01b601cc010005079201c702000ca32b99098614e6a39793ef09ba8ffef1e106f7b6b2b1a50393afffd0cb01f28399b0ad7ee399bdf339cffff99d22c9cce2ab0bc399cbb90a8be3d3dd08f59db2ff03aecbf19f02fcb4bbd50282adc3f954000601b3018abf912792c4bd14dff9f90aef9ba705cbe59b13000601b301949f6edfe924f5a3238ad51693950a88db0699bb03adc917000601b301af1ef5210ca306001a01b301c601000602ed01ab2ba1098614f3eabed09709c0a4e2a4b906fbf8ea9add0395b6f68c9301f3a0fa87a57fb5eaccfb39f5c7dd9522e091b7f30bcadb92d10a92add3d508fb85a2a703b0e4c6c702feacb68d0283d5f79150000601ba01bc8ae927ac86b514edbd910af6a68f05cfb7e313000501ba018ff1c76fa881258dab238ad516a1cd0a8fa30699bb03afe118000601ba01d71ef5210cab06001a01ba01bb01000902ee01b702000caf2ba5098614face92aeab09c3af93fde506fe9a868fb90396bab1a9f701f3efeab2e17fdf9394bf3a88abcf9122ebb3e2d70bcebbf69d0a95d2d3d108fdf999fb03b1f0f19b02ffa8b3a90284aa90dd54000501b4014cd4f0d527b8e7b114f49edd0af9ebc305d1a18714000501b40190a09b6fcc8d2599af238ad516a8e90a92c70699bb03b0ed18000501b4013deb1ef5210caf07001a01b401b601020000000cbd2bb309861592aaf7b7f109ce93c1f6bf07868ea7e7fb039a86c0d29501f683f3caf30180efe18eed3aca899e832392ebf8b50bdbced2e70aa19493c309888efce103b5dc86c10382daa9cb0286d0eaa758000601bb01abd58f27e5bae3158bf4a70b869eb905d7d1c513000601bb01c3c170cab725c3bd238ad516c28b0a9e850699bb03b4d717000601bb01b11ef5210cbd06001a01bb01a301010000010700810e9f02000cc12bb7098615998ecb968509d19df3cfeb0788afc3dcd7039b89fbeff901f6d2e3f6af01819989d6b13adced8fff239e8ea3990bdfafb6b30aa4b993bf098b82f4b503b6e8b1950383d6a6e70287a583f35f000601b101c4bafb27f29bdf1592d5f30b89e3ed05d9bae913000501b10191f29570eec325cfc1238ad516c9a70aa1a90699bb03b5e318000601b101c51ef5210cc106001a01b1019e010200000e9702000cc72bbd098609d5edbe95ed078be1adcbe1039ccf94dccf01f7c98cb7c90181d786c1d73af982faf923af81e3af0be580cbe50aa9b0d3b9098fb0e7f303b8baf193038590a2d10288a3aaa555000601de01e9d3dd2885ad99159ce8a50b8f8bfb05dc98df13000601de01b89371a4d525e1c7238ad516d4910aa69f11000501de01b501000601de01e31ef5200cc706001a01de01960102000016020b171a2601041d25060202020e00000020020119151b0f0701010e1d0c0b020101010101142c000a01b5010cc92bbf098609d7b2d782c3078cf1fbc68f039d90f2abc101f7f0c4cda70181ebdae5b93b82b4f3f723b4d2f8e10be6f0fdcb0aab8393b70990eae3dd03b98186bd0385cea19f0288cdb78b019af88c9f4df686d3288bddd715a0998b0b90eed505dd8db102e8cad90192cfbd71b6db25e7c9238ad516d7df0aa7f10699bb03b7fb01d8b371ad3eed1ef5200cc90bd50aa70983038101e701a5694d372321150f0b07050301130e93010101ab00370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1493,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xec90200050601bd0100050601b70100050601a501000506019f0100050601970100051c019502120610061b14150301033d0202080e050200000e91170005060189020100000e870700053801ff023c07020101010f1e03181107300c01080202121500051801f30204010202010c396316011d20010a0101101300052601dd0100050601d50100050601d10100051a01cf02201308311815031805040f010c050200000db51500050601b1020100000daf02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1493,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xec90200050601bd0100052301b902011c1418130101010101181601011007010112050eb71800051f01a50100051f01a102083c230a060106120e07170201020e050e9f020300000e991a00051e0195020d04062d240302040f210709020b020110050200000e91190005060189020100000e870700053601ff0211011e3b02030106260b09080101010103011400064201f302080207150a1c55050101090304090e1100052c01dd0100050601d50100050601d10100052001cf02152a0b02041817013009020101040301020212050200000db51b00050601b1020100000daf02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block48 (.cons rankEight1155Head1319component_01Block49 (.nil)))
      21 471 0xfb90200050601a5010005060191020100000f830700050601f10100050601e9020100000ee3020c21091f0f020619160101090602050310050ee1020300000ed9020f02021534130201010c22030d0a010110050200000ecd02013c001c01010c0388010fb702000bdb2ad109862189e2abede113eca1b3f5870982d580a9c906cee0bbfcad0380f1d5b8c301e6f7b3a1f578fbbfb6ab36fdf9f5e520fee2e0a30affcbcae109d0c9d4a508c0f6c997039aedf1b702eafceddd01f6c1f7a1019bc7e5f15295fd8b25acf38516b4c5830bdec8dd06ccdf8b0399e5a50188ccb778d6dd69d691239cdb238ad515919d09cdd30699bb0399f10194000501bf013ac71ef5230bdb07001a01bf01b6010200000fa302000be72add098621abd4cec4c51480ccaf8fc3098bf495b5cd06d5c48fdac10383fc8791ef01e8e484a4a979f7b98cf737b6a5cbd921a0c9e0cf0b8aedf5c509dab8d49908c9d2b093039e92f1b302edf0e5b101f8bec485019ce7999552ea96d725d395f916cbc0af0beaccb106d3c0d7039d89990189d8b379d2b16ac2b523c0e7238ad515a6f109d7bf0699bb039d9501d8b371ad3b831ef5230be70bd50aa70983038101e701a5694d372321150f0b07050301130fa2010201c2000b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1489,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 1952 0xe9502000ccd2bbf098609d792fdc6a3078cdadc88ef039d86a9ece101f7ea998e870181e8b1dcd93b80f3d8d723b3df82810be6caabab0aaae1a8970993dedbb103b8f5e2dd0386ca9ebb0288c6d4eb50000601ae018eecbf288adab715a6fad70b94b48905dcfad10385c8b10192cbdd77efd725f3cd22fed116defb27000701ae01b98702000601ae01811ef5200ccd06001a01ae019401000602df01d32bc5098609dbe0fd9cbd07908bb194f1039ecaff89bf01f8e09985d90182a699a7c73b9cffef8923c4ccdc9f0bec99c9b50aafd78fc909988cceef03bac7dac30388849aa50289c4cff54b000601b101b485a1289de5a915b18d890b99dc9705dfd7cf13000601b10191c377efd72685d322fed116e9e50e000701b101bad902000601b1019f1ef5200cd306001a01b1018d010100000e8b02000cd52bc7098609dda5d2b99b07919bcdc3c7039f8cc6938901f987c3d89f0182bae6c0c13ba6aecbef23ca9bfaa90bee89a8e30ab1a987af0999c6cad903bb8dd7e50388c298f30289eecea355000601ae01c0b89728a493cf15b4bdef0b9bbef105e0cbf913000601ae01a8e577efd7268bd522fed116edb30e000701ae01bb9f02000601ae01a91ef5200cd506001a01ae018a01020000000cdb2bcd098609e1f3d28fb50794cca2cfc903a0d19bafe701f9fdc3cff10182f8ce8baf3bc2bae2a123db89d4c70bf3d8c6ed0ab69eeee1099df4be9703bcdfcfcb0389fc94dd028aecc9ad52000501e0014ee5d0f928b79ec115bed0a10ba0e6ff05e3a8f714000501e00193eecb77efd7269ddb22fed116f89d0f000701e001bcf102000601e001c71ef5200cdb06001901e0010e83010100006f04021f0c08171004051818060f03150005039d01050e01023229030201010f090e07020d060302021415000b038501e52bd7098609e9cafc9f8b079a9db0b8f703a398fedfd901fbc298eccf0183dfd088913bf1a4b29f23f795eaf90bfd87a3d30abeb8c5df09a596a9a903bfbdc1f5038cb28de3028cbec1934b000501ab014fa3cfc728d785ff15cfc49f0ba9d4c105e7ee13000604a60194e2f577efd726bbe522fed1178aa30f000701ab01bfcf02000501ab013ff91ef5200ce507001a01ab01f7010100000de102000cf92beb098607a5bfcc8bd303a8a8c5bfbd01fecbc3a68b0185add481d53ccef7d29b24afae97dd0c8fe4dd9f0aceebf3db09b3d9ffcd03c4f9a6c903919dffef028fe2b0df4f000601d4019fcce32996d4fb15f1ac9b0bbbafc505f0f9ed13000501d40196cbc977efd726f7f922fed117aeaf0f000701d401c58b02000601d401dd1ef51f0cf906001a01d401e0010200000a0401040d0f25241815031305010e0000001c0304180b360301020101181414080127000b04d2010cff2bf1098607a8f0a197d503a9ed9adc9b01ffc1c39ddd0185ebbbccc33ceb83e8cd24c09bf1fb0c95b3fba90ad3e1db8d09b887f38b03c6cb9eaf0392d7fbd90290e0abe9019ac2fb9350c4e5c529a9dfed15fbbecd0bc0d7d305f3d6eb5f000601a70191af77efd72789ff22fed117b9990e000701a701c6dd02000501a70140fb1ef51f0cff07001a01a701d901000604c501832bf5098607ab90d9f58103aaf0a8efaf02809098c2e9018694d5feb73cfde1a29924cbbaae8f0c9993ba850ad785cad909bafbeadf03c7d798f30393d3f8f50291b4a8c57ca3b5ab49000501d50187bcd303000a01d50181c902000601d501bff377efd727968322fed117c0b50e000701d501c7e902000601d5018f1ef51f0d8306001a01d501d5010100007501010b1a330202010101010d0c081018011200000017023012060f0304012c051303030e2a000b01d501852bf7098607aca0f6a3d703abb1eff8f90280b7c395af0186a9a397b13d878ffeff24d189cc990c9b8399b30ad8d7c2bf09bcb5e6c903c89d9695039491f7c30291dea6f37cb6c09d49000501c9018dbcb503000901c9019fe8cf03000501c90197d79577efd7279c8522fed117c4830f000701c901c8af02000501c90141991ef51f0d8507001a01c901d301010000040101332902010112090b070c0c0601100000001303151a062904020130100301020102102a000a03d2010d9d2c8f098602848fc2f3f70188a0c1c2e93df7c0d8c72594c0b5910cb1c091db0aecaee08709cdedb4c103cee4f5ad0399f9e6eb0295d6939b7e9bc2f53e0005019b01d5b9cd030009019b01a9bd97030005019b0199eead77efd727e49d22fed117efab0f0007019b01cef7020006019b019122f31d0d9d06001a019b01b9010006019b01a12c9309860284de9899830188c9dbf4dd3e8a9e9293259fdef1a50cb59fd0b70aefd2cfd309d0e1ac9503cff0eff1039af5e4870296aa8ff77ec1d8d93d0005019501e1b99103000a0195018ba30200060195019cf177efd727f0a122fed117f6c70e000801950183010006019501a522f31d0da106001a019501b50100050195010da32c9509860188dea98dd73e93cceef925a5ae8faf0cb78fafe50af1a4c7b909d29ba7ff03d0b6ed93039bb3e2d50296d48ea57ed4e3cb488e97ab27e7b8f313d5a9a30aa6ccbd05abf2a902e7cf85019ab49377efd727f6a322fed117fa950da4a306ffdd03d0c901f4a57ffb42af22f31c0da30bd10aa70983038101e701a5694d372321150f0b07050301130db301010192002b0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1489,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block52 (.nil))
      33 2677 0xfbf02000bdb2acd098620feb6b8b6ed13e5baa1eddb08ffc983e0b506ccbe8ba4c902ffedd6cae701e6a89aacf178d281ceaf36eb8cafa120f3bacfc70afbe8efed09cda2fbe108c0f6c9970399e0fecb02eafceddd01f5edb2ad019bc7e5f151f9e68f25a08bc116aceda70bdac5b906ccdf8b0398d8e101889dcb78d6dd69d691239cdb22fed115919d09cdd30699bb0399f10194000501bc013ac71ef5230bdb07001a01bc01be0100050d87010be72ad9098621a09d8baf8113f9dea0b5e70988e5838ce906d39fb5bccd0382f78184a301e8949a9c9579cdd0e48b37a3a4dc8521959684830b8787ac8109d78ecac508c9d2b093039d84ee9702edf0e5b101f7e9a8c1019ce7999552cde2eb25c6a1a516c3e0e30be6c4fd06d3c0d7039bfbc50189a99779d2b16ac2b523c0e722fed115a6f109d7bf0699bb039d950190000601b801831ef5230be706001a01b801a9010005148a010bf32ae5098621c283dea795148e829efdf309928182b99d06da80dfd4d1038680abbddf01ea809a8bb97ac99ff9e737dbbd88e921b6f1b8bf0b92a5e89509e0fa99a908d2ae978f03a0a8dde302f0e4dd8501f9e59ed571c5a59b49e0f98125ecb789148ee6e90ac4dab705b487ef6f000501b5018ab4e36baed923e4f322fed115bcc509e1ab0699bb03a0b918000601b501bf1ef5220bf306001a01b50195010100000f8902000bfb2aed0986149bc4f3adfb099893d7ac9506dec1d18fa9038886c7e48701eb9dc4d5d17b9bd4ddcf3880f7fc8121cdaeb0e70b99e4e5cd09e7c1f8c108d89686b703a2c0d2eb02f2dcd7bd01fb8d988d7291d0e34a92c4d92685f0a1149caa810acbe59f05b7d99772000501b6018b91eb6bf6f123fcfb22fed115cafd09e7f30699bb03a2d118000501b6013be71ef5210bfb07001901b6010f88020005038601f702000c872af9098614afe8f1f68709a1afd6d8c906e5a2fba7ad038b8ff29dc301ed89c4c4f57c97a3f3ab38b990a8e521ef89e5a30ba583a1e109f1adc7a508e0f1edb303a5e4c2b702f5d0cf9101fd898ea154000501d0014adcf69d26ac868514b0cee50ad6b5bb05bd939314000601d0019db76ce39524a18722fed115e0d109f1df0699bb03a5f517000601d001a31ef5210c8706001a01d001f6010200000202010101181818090604020c0225160102121800070fd2010eed02000c8d2aff098614b9faf19a8d09a5fdd6aee306e8d3d0b3af038cd4c7baa101edffc4bcc77cd58bbe9938d59cbf9721fff7bfc10baad2bfeb09f6a3aed708e59fe0f103a7b6ba9d02f78acafb01fe8789ab55000601b601828eff26bf90f714bae1970adbddc905bff09113000501b6018ce39d6d99a724b38d22fed115ebbb09f6d50699bb03a7c718000601b601c11ef5210c8d06001a01b601ec01000501b601e702000c912b83098614c0dc9bb29109a98780e89f06eaf48990db038dd7d5cdb501eece99e1d37cfea5f08d38e7f9f8e3228b95fbd50baeb1fec709f9c79ea308e893d8c503a8c2b4e102f886c89701fedb868754000601b6019af4eb26cbedc314c1c2e30adfa2fd05c1d8e513000601b60191e16dbdb324bf9122fed115f2d709f9f90699bb03a8d317000601b601d51ef5210c9106001a01b601e601000501b601df02000c972b89098614caee9ad69709add580beb906eea4de9cdd038f9caaea9301efc499d9a57dbc8dbafb3984868f95229c83d5f30bb4819cd109febd85d508ecc1cc8303aa94acc702f9c0c48101ffd9819154000601b601c08dcd26def8b514cbd5950ae4cb8b05c4b5e313000501b6018dd7c76df3c524d19722fed115fdc109feef0699bb03aaa518000501b6013cf31ef5210c9707001a01b601de01000501b601d302000c9f2b91098614d8b0ef869f09b3e7d5b1b106f2e5cfd7b50391a2c790bb01f0e1c4a3bd7e8ec29ee339a9c182ad22b2c0ce9b0bbbc09a890a8584e4ed08f2a9bbab03acaca1cf02fbb8beb9028180fac954000501b6014bf1d9a526f8b1cd14d998ad0aebd5f305c8878b14000601b601b4cf6ebbdd24e99f22fed1168bf90a85b70699bb03acbd17000601b6019b1ef5210c9f06001a01b601d2010005078a01cd02000ca32b95098614df92999ea309b6f0ffeaed06f58688b4e10392a5d5a3cf01f1b099c8c97eb7dcd0d739bc9ebbf922bddf8aaf0bbf9fd8e50a88a8d4b908f59db2ff03adb89c9302fcb4bbd50281d4f7a554000601b3018abf9127858e9914dff9f90aef9ba705c9efdf13000501b3018ee3936edfe924f5a322fed11693950a88db0699bb03adc918000601b301af1ef5210ca306001a01b301cc01000602e901ab2b9d098614ecd4edceab09bd83d4dde506f9c6f9efb90394abf1c9f701f2cdc492e17f8a91b4bf39e1d9af9122d49c82d70bc6ded69d0a8ef0b3d108fb85a2a703afd0919b02feacb68d0282fcf0dd50000601b601bc8ae9279ec7b114edbd910af6a68f05cdc18713000601b601c09b6fa881258dab22fed116a1cd0a8fa30699bb03afe117000601b601d71ef5210cab06001a01b601c101000502ea01bd02000caf2ba1098614f3b697e6af09c08cff97a106fbe7b2cce50395aeffdd8b01f39c99b7ed7fb3abe6b339f4b6e8dd22dfbabeeb0bcabe94f90a9294a39d08fdf999fb03b0dc8bdf02ffa8b3a90283d0edb954000501b4014cd4f0d527aba3fd14f49edd0af9ebc305cfa9db14000501b4018feedf6fcc8d2599af22fed116a8e90a92c70699bb03b0ed18000501b4013deb1ef5210caf07001a01b401bc01000604a201bd2baf0986158b8aebbabd09caedd3e0b30783d8f993bf0398f9f1a09101f5afc3f9d70180c3c895893ab5fdf2a72386e591b10bd7ccb0bb0a9dd1e9e709888efce103b4c5f8cd0382daa9cb0285f6e1fb51000601b701abd58f27d7e887158bf4a70b869eb905d5d88113000601b70191cd70cab725c3bd22fed116c28b0a9e850699bb03b4d717000601b701b11ef5210cbd06001a01b701a9010100000ea502000cc12bb309861591ec95d2c109cdf6fe99ef0785f9b1f0eb0399fcffb3a501f5fe999ee30180ece2c6fd3ac8dbabf3239283cdc50bdbabef970aa0f5d9b3098b82f4b503b5d1f3910383d6a6e70286caded75b000601b701c4bafb27e4c4d31592d5f30b89e3ed05d7c0d502e7cf850191c09170eec325cfc122fed116c9a70aa1a90699bb03b5e301d8b371ad3ec51ef5210cc13c001a01b701a4010200000e9d02000cc72bb90986159bfe94f6c709d2c4fdf0890789aa86fced039bc1d4d08301f6f49996b50181aaca91eb3ae4e7c2a523a2f1a7e30be0fb8da10aa5ebc0e5098fb0e7f303b7a3eaf7038590a2d10287c8d9e15b000601b401e9d3dd27f7cfc5159ce8a50b8f8bfb05da9dd303848ef3019285f777efd725e1c722fed116d49127000801b401b501000601b401e31ef5210cc706001a01b4019c01020000000cc92bbb0986159faeea82c909d489d38ce7078abaa3abc3039c839bd9cd01f79bc3e8fb0181bf97aae53aee969f8b23a8c0c5ed0be2eaeccf0aa7bdb8cb0990eae3dd03b7e9e8990385cea19f0287f2d88f019ac2fb934df686d327fdfdeb15a0998b0b90eed505db91fd0384ccdd01929d9977efd725e7c922fed116d7df0da4a306ffdd03b7fb01f4a57ffb3eed1ef5210cc90bd10aa70983038101e701a5694d372321150f0b07050301130e99010101b7003f0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1489,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xecf0200050601c30100050601bd0100050601ab0100050601a501000506019d01000506019b01000506019701000506018f01000506018d020100000e850700051c01f9021a44060f090c0c170403090207011000061c01e10100051c01db020b020101010c2418480c0106020f00073501d70100053501d50212231103062102050218181401010102101300051701bb020c0101010c0d11019005010d2712040e050200000db7020100000db502012000430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1489,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 183 0xecf0200050601c30100050601bf0100050601ab0100050601a701000506019f01000506019b01000506019701000506018f01000506018d020100000e850700051c01f9020b03183015022406020401090e021000063a01e30100051e01db02090402110148061918090b0101010101101300051c01d70100053001d502171b180820191c03020e060101010e1100051401bb02011808041c441809060108010c050200000db7020100000db502011d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block53 (.cons rankEight1155Head1319component_01Block54 (.nil)))
      23 336 0xfcb0241043318060509010101012a0401010f0205010214050fc9020300000fbf2100050601ab010005060197020100000f8b0700050601f70100052501ef0211020202020118172408020318060c031901010114050eed020300000ee92000050601df020100000ed5020109002401010801db010c070203180e060f5301140302010e0f000701c4010fc902000bd52ac7098620edc38efae313dba8a2c9d508fafb848a9b06c98db698c702fea981ae8901e5b29ab59f78949a83c136cf8098ef20e2ccf5a90af699d1e309c8ad94af08bcc8d5d903988f86e502e9c2f1f301f4efb7a3019af88c9f51cfe7e1258d80cf16a1b3c90bd4c5d706c9aea5039787af0187d7e57898f3699fff238ad522fed11586b309c8dd0699bb03989f01d8b371ad3aa91ef5230bd50bd10aa70983038101e701a5694d372321150f0b07050301130fc8010201bd00070101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block46 (.cons rankEight1155Head1319component_01Block41 (.cons rankEight1155Head1319component_01Block37 (.cons rankEight1155Head1319component_01Block33 (.cons rankEight1155Head1319component_01Block29 (.cons rankEight1155Head1319component_01Block26 (.cons rankEight1155Head1319component_01Block27 (.cons rankEight1155Head1319component_01Block28 (.cons rankEight1155Head1319component_01Block51 (.cons rankEight1155Head1319component_01Block50 (.nil)))))))))))
      23 461 0xfb90200050601a5010005060191020100000f850700050601f10100050601e9020100000ee30207070307161a100817010d021a041b0110050ee1020300000ed9020405020e4e1c0d0b090205030202010110050200000ecf02013c00240101100a010e9d020104000702f1010c8d2bb509861598f3c896eb09d191cfada50788a6c2dcf9039b85efe4b701f6d0a9bca1018197e4faff3adca2a0d1239de1ad970bdfa0b9dd0aa4ac859108e59fe0f103b6e481db02f78acafb0287a2b49d01a0dffbc757e0e6df27f1e8f117f7bef70cc4d7e906e8f5dd03b5d2910191f0db7cd9fb6d99a724b38d24a18715ebbb09f6d50699bb03a7c7018b000601b601c11ef5220c8d06001a01b6019b010100000e9702000c912bb90986159ff4a3a1c709d4a99bd589078ad1b6b5ed039c8ddec78301f7a1ebf7b50181c2bed0eb3aefd6d3a523a9b3fee30be391aaa10aa7df91e508e893d8c503b7f585f702f886c8970287f9b6e177fd81cf4b9af4eb27ff80c514c1c2e30adfa2fd05dba4d302f4d4b30192a0f76dbdb324bf9124a18715f2d709f9f90699bb03a8d301d8b371ad3cd51ef5210c910c870aa70983038101e701a5694d372321150f0b07050301130e96010201b900250101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1487,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2535 0xead02000cbd2bad09861587bae5bbe309c99adcd5ad0782bea1e9a10398b3c9c78f01f585ac91890180adbbd8973aabf89cb92380e1ddef0bd5cb9fa50a9bf0d4f909888efce103b3faf1d30382daa9cb0285c9dde556000601e401abd58f27d0fed9158bf4a70b869eb905d4db9f13000506a90190f8d370cab725c3bd22f8cf16c28b0a9e850699bb03b4d701d8b371ad3eb11ef5210cbd24001a01e401ac010200001503070301161b2d1a1801090c0102011000000009281503180b0a0201180a0e0a0208010202122c000b01e001c12bb10986158e9afaf0df09cca3c3bef10784dea8faf50399b6c194fb01f5d3f3f2fd0180d6ceffa33abed2b9ed238bfea2db0bd9aa8bc90a9f93fcad098b82f4b503b586d48f0383d6a6e702869dcc8951000601e001c4bafb27ddd98d1592d5f30b89e3ed05d6c3cb0382d5b50191a78f77db8925cfc122f8cf16c9a727000701e001b5e302000601e001c51ef5210cc106001a01e001a7010100000f0403010a3e0a06040419171004020410000000120703023519020803290c0c0a030e28000a12e1010cc72bb709861598ab9b809909d0f0dddd9707888eb3d5b3039afaf4c9dd01f6c9dfc5eb018194abf9f53adad9e5fb239ce989fd0bdef8adff0aa488f7bb098fb0e7f303b6d8a7e9038590a2d102879bb1bf52000601b701e9d3dd27f0e0db159ce8a50b8f8bfb05d9a08d03848ef30191ece977db8925e1c722f8cf16d49127000801b701b501000601b701e31ef5210cc706001a01b7019f01000502e5019d02000cc92bb90986159bdba5dad709d2b59191f907899eb79e9d039bbcb0b0d301f6f183b6e50181a8f5cdbb3ae486f4d523a2b7acb30be0e7e4910aa5dacb950990eae3dd03b79e99870385cea19f0287c5a8d155000501ae014df686d327f78df515a0998b0b90eed505da94a30384ccdd0192848777db8925e7c922f8cf16d7df28000701ae01b7fb02000501ae013eed1ef5210cc907001a01ae019c01000602df01cd2bbd098609d5bdf7fbbd078bbebeaff1039cbfa7febf01f7bfcb98d90181d288f4c73af6e1928923add3f19f0be4c6d0b50aa8fdf2c90993dedbb103b8a9fbc30386ca9ebb02889996f54b000601b1018eecbf2883e8a915a6fad70b94b48905dbfccf13000601b101b2c377db8925f3cd22f8cf16defb0e000701b101b98702000601b101811ef5200ccd06001a01b1019701000502df019102000cd32bc3098609da8b9299e3078eeec98aaf039e83dbb3a101f8b5b6ebc701828fe5ef993b92e8be9723bebed8c10bea94f2eb0aadf2edd709988cceef03b9fbcf9d0388849aa5028996fcab4f000601ae01b485a12896eff715b18d890b99dc9705ded99113000501ae0192f89d77db892685d322f8cf16e9e50f000701ae01bad902000601ae019f1ef5200cd306001a01ae0190010006049401d52bc5098609dbcfc5cec5078ffeccd399039ec5979a9701f8dcdadcc10182a4afc2df3b9c95ccf123c48cfaf70bec84a8fd0aafc4c1b10999c6cad903bac1c0bb0388c298f30289c0f3bd4b000601b101c0b897289d9d9115b4bdef0b9bbef105dfcda713000601b1018fbb77db89268bd522f8cf16edb30e000701b101bb9f02000601b101a91ef5200cd506001a01b1018d010100000e8702000cdb2bcb098609e09cdfeceb0793aed7add703a089cacef901f9d2c6afaf0182e28cbdb13bb89cf8ff23d4f7e2990bf1d2cbb30ab4b9bcbf099df4be9703bc9394950389fc94dd028abed8f355000501b5014ee5d0f928b0a4df15bed0a10ba0e6ff05e2a9e914000501b50193d59577db89269ddb22f8cf16f89d0f000701b501bcf102000601b501c71ef5200cdb06001901b5010e8602000907f801fb02000ce52bd5098609e7f2e0f4d50798fee999e903a2d0f5d1c701fb96f9e4910183c8fcdf8f3be6fec2c123f0ff8ea70bfaffda8d0abcd1df8109a596a9a903bef0caab038cb28de3028c90accd4f000501a8014fa3cfc728d086e115cfc49f0ba9d4c105e6eed714000501a80194c9ab77db8926bbe522f8cf178aa30f000701a801bfcf02000501a8013ff91ef5200ce507001a01a801fa01000508fc010cf92be9098607a49f8cf28d03a7dfcbd6e301fe9fe0cdd5018596dda2cb3cc4c1d5c524a98de6c30c8dd9f7c10acd82a48509b3d9ffcd03c4abb6d703919dffef028fb3d48146000601ab019fcce3298fcae515f1ac9b0bbbafc505eff8b313000601ab01b1d777db8926f7f922f8cf17aeaf0e000701ab01c58b02000601ab01dd1ef51f0cf906001a01ab01e301000503fd01dd02000cff2bef098607a7cf97cccb03a9a3ff8bc501ff95cca0c30185d4ba9d9d3ce0c981d324b9f8cde50c93a899f70ad1f79f9309b887f38b03c5fd8ab10392d7fbd90290b1b9b7019aa8b2cd50c4e5c529a2d2b315fbbecd0bc0d7d305f2d4f562000501ab0196f7b177db892789ff22f8cf17b9990f000701ab01c6dd02000501ab0140fb1ef51f0cff07001a01ab01dc01000803f001000d832bf3098607a9ef9ede9f03aaa6f6d9b101ffe49482b70185fdcdc4a93cf3a39f8724c59592d10c9787869b0ad59ac6c709bafbeadf03c788eced0393d3f8f5029185a7db7c8e86b54b000501a70180e18d03000a01a70181c902000601a701a5ed77db8927968322f8cf17c0b50e000701a701c7e902000601a7018f22ed1f0d8306001a01a701d701010000000d852bf5098607aaffa2a78903aae8b2c0a702808bb7f3b10186929797ef3cfcd0ade124cae3b5870c98f6bcad0ad6ec9aa109bcb5e6c903c7cede8b039491f7c30291af9eed7ca18e83500005019e0186dfeb030009019e019fe8cf030005019e0197bd8b77db89279c8522f8cf17c4830f0007019e01c8af020005019e01419922ed1f0d8507001a019e01d5010100000dbd02000d9d2c8d09860283e2e6bee90188898b82b73decedde99258e8ed28f0cafafc6850aeac086d909cdedb4c103ce95acf30399f9e6eb0295a6b4c57e85e9ab47000501a201ced0d303000901a201a9bd9703000501a20199d3f377db8927e49d22f8cf17efab0f000701a201cef702000601a2019122ed1d0d9d06001a01a201bc01020000010700810db902000da12c9109860284b1aea0dd0188b29ea9c33dffc7fbcd2599ab96fb0cb38eb2a90aede3ae8d09d0e1ac9503cfa18faf039af5e4870295faa2e97eabf8c74b0005019701dace8f03000a0197018ba302000601970182af77db8927f0a122f8cf17f6c70e000801970183010006019701a522ed1d0da106001a019701b8010200000db702000b2c9309860188c6e7fd893e88f58aa7259ef9b9b10cb4fde8bb0aefb581e709d29ba7ff03cfe780cd039bb3e2d50296a499fb7ebf80954881e4b527e0cced13d1f8bd0aa4e9e305abf2a902e7919b019a99cd77e2e927f6a322f8cf17fa950da4a306fec303d0c901f3fb7fe542af22ed1c0da30bcf0aa70983038101e701a5694d372321150f0b07050301130db60102019a00370101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1487,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block58 (.nil))
      26 2152 0x50ccc010bdb2acb098620f8e0bedbb313e286d8ea8508fe8385bbeb06cbacf2f8d702ffabd793f901e680cdf2af78bda2dab136e1d5cbff20ede6c7990af9f7c2b309cbcfcfbf08c0f6c99703999ac59502eafceddd01f5c38ff3019bc7e5f151ebdad12599d7df16a981b90bd8c3e706ccdf8b039892bf0188869578d6dd69d691239cdb22f8cf15919d09cdd30699bb0399f10190000501bf013ac71ef5230bdb07001a01bf01c1010100000fad02000be72ad70986219ac1a9e49f13f6a79988f909879db9f8b706d28d88add30382b4bdfdbd01e7eca5988b79b8dccfd53799e4a49b218fbc95dd0b8594879f09d5b9c5db08c9d2b093039cbdecc902edf0e5b101f7bedadf019ce7999552bfc8f525bfe6fb16bff0fd0be4c1a306d3c0d7039bb4db018991c979d2b16ac2b523c0e722f8cf15a6f109d7bf0699bb039d950199000601b801831ef5230be706001a01b801ac0100050e8c010bf32ae3098621bca294ed8b148ac7d9a7ed0990b7eeb58306d8ed9de2cf0385bda4e78101e9d7fcbde77ab496c4f937d1f2fcb721b191e4a10b90b0cc8b09dfa3bbf708d2ae978f039fe193fd02f0e4dd8501f9baa5cb71b1e2c549e0f98125e5f697148ee6e90ac4dab705b390f16f000601b9019cfd6baed923e4f322f8cf15bcc509e1ab0699bb03a0b917000601b901bf1ef5220bf306001a01b9019901000809ce010f8d02000bfb2aeb09861498888491e50996c9bc888b06ddadac85f70387c39482d901eaf58c81cf7b86bd939137f7a7b79f21c7caedf90b97eea4d309e5ea8adf08d89686b703a1f8d8f502f2dcd7bd01fae2829371fe80fd4a92c4d925ffaaff149caa810acbe59f05b6e1c96d000501e5018af9f56bf6f123fcfb22f8cf15cafd09e7f30699bb03a2d118000501e5013be71ef5210bfb07001901e5010f8c01020000010a0f1804120d08100d1701020a0c15000504d1011905180c240b07070005010101180e0d110301011409000b04c901872af7098614aca8c4b0d9099fe3f0c4d706e48dc1baf3038acbfaec9d01ece0e3a7ab7c81f788b538afb68fbb21e9a0bcbd0ba38ae9bf09efd480fb08e0f1edb303a59c80a902f5d0cf9101fcddccff50000501b6014adcf69d26a5ba9b14b0cee50ad6b5bb05bc9acd14000601b60185a96ce39524a18722f8cf15e0d109f1df0699bb03a5f517000601b601a31ef5210c8706001a01b601f9010100000ef102000c8d2afd098614b6b8e4c09309a4b18ae2fd06e7bdcc95b1038c90aea0ff01edd6cefa997cbfd4838738cbbdbbc921fa8ba3df0ba8d98bf509f4c8fc8908e59fe0f103a6edd48302f78acafb01fddbb2b55a000601b601828eff26b8c1e914bae1970adbddc905bef78f13000601b601cb836d99a724b38d22f8cf15ebbb09f6d50699bb03a7c717000601b601c11ef5210c8d06001a01b601f0010200000eeb02000c912b81098614bd98f9f58f09a7b9f1ccc106e9ddd3a785038d93a5eeeb01eea596dc8d7ce8e7aa9338de97d8fd2285a7e8cb0bacb7f89909f7eca3bd08e893d8c503a7f9b6bf02f886c89701feafa0d95a000601dd019af4eb26c59c9d14c1c2e30adfa2fd05c0dfbb13000501dd018cf9bf6dbdb324bf9122f8cf15f2d709f9f90699bb03a8d318000601dd01d51ef5210c9106001a01dd01ea010200001d04031818110601180922040102160110000000731c1e13100137090b0202010c26000a07da010c972b87098614c7a99a84c909ac878beae706ed8dde81c3038ed7d9a3cd01ef9b82aefb7da6c4a4e538fa9f858b229692cfed0bb2869acf09fce19ecb08ecc1cc8303a9cb8a9902f9c0c48101ffad868f51000601e701c08dcd26d8a3eb14cbd5950ae4cb8b05c3bbfd13000501e7018dbf996df3c524d19722f8cf15fdc109feef0699bb03aaa518000501e7013cf31ef5210c9707001a01e701e1010100001e0b0d093d0130010506010106020202100000000f0d031d1202041816021813050602040a03122c000501010601b9010000000c9f2b8f098614d4e9c4eec109b298d9bdef06f1cdeca4eb0390ddc8bfa501f0b891f2e37df8eaf2fd399fd3bff322accbd9c50bb9c3f3970a83a7edb308f2a9bbab03abe2cf9102fbb8beb90280d4e2d754000501ba014bf1d9a526f1d8d314d998ad0aebd5f305c78cd514000601ba019c916ebbdd24e99f22f8cf168bf90a85b70699bb03acbd17000601ba019b1ef5210c9f06001a01ba01d501010000010700810ed102000ca32b93098614dbc9daa3bd09b5a1c0a7b306f3edf3b6bf0391e0c08d9101f186d9d4d77ea1fe9a8939b2addda722b7e89eb10bbda2dfbb0a86cb94e708f59db2ff03aceeb1cd02fcb4bbd50281a8d0fb5e000601cc018abf9126feb38714dff9f90aef9ba705c8f58113000501cc018ecacd6edfe924f5a322f8cf1693950a88db0699bb03adc918000601cc01af1ef5210ca306001a01cc01d001020000140f19063f0826030101110402020e14000702ee010ec502000cab2b9b098614e98a858db509bbb38dfabb06f8ae81d9e70393e6afa8e901f2a3e998bf7ef4a4e8a139d7e2988f22cea1a8890bc4e0b8830a8d91e3cf08fb85a2a703af85f6c502feacb68d0282d0adc355000601b301bc8ae92797e7ef14edbd910af6a68f05ccc5d913000601b301a7c56fa881258dab22f8cf16a1cd0a8fa30699bb03afe117000601b301d71ef5210cab06001a01b301c401020000000caf2b9f098614efea9ac2b109bebbf4e3ff06face88ebbb0394e9a6f6d501f2f2b0fab37f9db88fad39eabcb5c322d9bdecf50bc8bfa4a70a90b58b8308fdf999fb03b091d98102ffa8b3a90283a49be7019aa8b2cd4cd4f0d527a4c2a314f49edd0af9ebc305ceae8502e7919b018fd6816fcc8d2599af22f8cf16a8e90a92c70699bb03b0ed01d8b371ad3deb1ef5210caf0bcf0aa70983038101e701a5694d372321150f0b07050301130ebf010101b600330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1487,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 185 0xed10200051f01c70211070c0c11151506073a020702040e050ec5020300000ec11a00050601ad0100054001a9020f020403041418160b0601010202011a180809020204161900051c01a102080d01012d0418061101181305030e030201010114050200000e9f1d000506019901000506019101000506018f020100000e870700050601fb0100050601e50100050601dd0100050601d90100050601d70100050601bd0100050601b9020100000db702010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1487,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 208 0xed30207040203182d02611145030502010e050ed11500051b01c702140701121e2b020318070a090e07010110050ec5020300000ec11c00050601af0100052e01a90201010d0c10241319210c01030e00061401a1020f08060a5701160310110f010c050200000e9f15000506019901000506019301000506018f020100000e890700052101fd021b19080808230204061925040301030110050dfb020300000de51c00050601df0100050601d90100050601d70100050601bd0100050601b9020100000db702010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block59 (.cons rankEight1155Head1319component_01Block60 (.nil)))
      24 554 0xfd50217020316022a061302020f1b0502051413000536010fcd0200050601c30100050601af01000506019b020100000f8d0700051e01fb0217020330150314010201210f0314011100072401f10100050601eb020100000ee3021801032a061c0b020202270e11020317000618010ed70212060f3108090602071817010c010b0110050216002401010a2f01150318182d270502020307050c010e0000001304010a010d18181532010a0208020101011225000a0386010bd12ac1098620dccfe5bed913d196a3a5cf08f6ad84b48106c5dce18cc502fce4ac91ab01e4bc9abdcd77d6b2b8d336b2f482bd20d1df9b8b0af0cab3d909c3b7acfd08b9d4de850396bd8eff02e8c6f4d701f3f1bc99019ac2fb9351a5e9b324f9f5dd1695f9eb0bcec5f506c78de10395b5fd018791ff77efd768fbf322fed122f8cf14ff9709c5b90699bb0397930190000601c301951ef5230bd106001a01c301d301010000010700810fcd02000bd52ac5098620e7f08996fd13d7f6b8dacb08f9b5eb9dc506c7fce89e9902fde7a3df9701e58ae29fc177ffc5dfdf36c5ce9ff120dcfbdff70af4a99ffd09c6dad4b108bcc8d5d90397c8f1bb02e9c2f1f301f4c5aabd019af88c9f51c1e3bf2586d091169dc9d70bd2c58906c9aea50396c1b10187c0bb7898f3699fff238ad522f8cf1586b309c8dd0699bb03989f01d8b371ad3aa91ef5230bd50bcf0aa70983038101e701a5694d372321150f0b07050301130fcc010201c600090101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block62 (.cons rankEight1155Head1319component_01Block61 (.nil)))
      24 184 0xfd50208011a180809070e070118021107090d020112050200000fcf02150718160208101104031613070b0203010812050fcd020300000fc33900050601af01000506019b020100000f8f021f11183015020125010801010f020501010112050f8d020300000efb020b4e18180404080104020a0d02010e3400052001f30100050601ed020100000ee302301c5f0c0d1b071a040803010c050200000ed7021306060108560f210b0a020201010e05022d002f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1483,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2540 0xeb302000cbd2ba9098615809ad9beaf09c5f4eebfa1078088f394e50397a6fa958b01f4b0fcbfed018081a2deb33a97ecf0dd22f4daf6eb0bd1c8fcf90a98aeab9d09888efce103b2e4e3df0382daa9cb0284efd5b956000601b401abd58f27c3abfd158bf4a70b869eb905d2e1db0381d9e10190c6df77b1ed25c3bd22eccb16c28b27000701b401b4d702000601b401b11ef5210cbd06001a01b401b20100050e9a010cc12bad09861586f8c5ad9b09c8fcce88f50782a8978f890398a9c4d8a701f4ffa99bb10180aaa7efef3aaac0d5e122fff3cd870bd5a6c4ad0a9bd0c2a1098b82f4b503b3f0968b0383d6a6e70285c3a6ed52000601b401c4bafb27d082811592d5f30b89e3ed05d4c9b70382d5b50190f58b77b1ed25cfc122eccb16c9a727000701b401b5e302000601b401c51ef5210cc106001a01b401ad0100050e8d010cc72bb30986159185a793bd09cdc89db7b30785d78d86bf0399edb4bd9101f5f4eca4d70180e7efca893ac6beada72390d8ceb10bdaf2efbb0aa0c3e4e7098fb0e7f303b5c1a1cd038590a2d10286c0e0fb52000601b701e9d3dd27e38387159ce8a50b8f8bfb05d7a58113000601b701bacd77b1ed25e1c722eccb16d4910e000801b701b501000601b701e31ef5210cc706001a01b701a501000502ef01a302000cc92bb509861594b49d8af309cf8c8d9c9d0786e6df83d1039aaed9dedf01f69c82d2b90180fcb292e73acfe89fe92396a4f9bf0bdce1d3950aa294f0a90990eae3dd03b686fae30385cea19f0286eac9d555000501b8014df686d327e9ae8915a0998b0b90eed505d898ef14000501b80191d1e377b1ed25e7c922eccb16d7df0f000701b801b7fb02000501b8013eed1ef5210cc907001a01b801a20102000001070081000ccd2bb90986159b9288f9df09d293ece5f107898682fdf5039bb1a4a1fb01f6eaafadfd0181a5b7a4a33ae2bc84ed23a1bdcfdb0be0bf9ac90aa5b787ad0993dedbb103b792ad8f0386ca9ebb0287be9b895c000601b1018eecbf27f6848d15a6fad70b94b48905da80cb13000601b101808f77b1ed25f3cd22eccb16defb0e000701b101b98702000601b101811ef5210ccd06001a01b1019d010005038b019702000cd32bbf098609d6dfbc94af078cb4f8f5ab039cf59486e501f7dff2b7a30181e2fefebd3afeb9dcb323b2a2d1850be68bc5d70aaaaaa9f309988cceef03b8e3b8d10388849aa50288bbd5974f000601da01b485a12889859315b18d890b99dc9705dcdc9513000601da01c5d177b1ed2685d322eccb16e9e50e000701da01bad902000601da019f1ef5200cd306001a01da0196010200001f1e181304340902010202060c00000016032c2108080301020101032a0201060c071228000a0c9a010cd52bc1098609d8a3abf999078dc4caf2bd039db6b9a8b301f88788e5850181f7c1c79b3b87e3cef523b7eefc930be7faa9b10aabfbb5b50999c6cad903b9a991e70388c298f30288e5bdf14c000601b101c0b897288fb09515b4bdef0b9bbef105ddd08313000501b10192dce777b1ed268bd522eccb16edb30f000701b101bb9f02000601b101a91ef5200cd506001a01b10193010100000e8d02000cdb2bc7098609dceefba7d70790f3c0e9f3039efaa98d9d01f8fccbeeab0182b589a1b53ba3e1a6bb23c8d3fdbd0bedc6d4bf0ab0eed7fb099df4be9703bafa9da90389fc94dd0289e2f7ff55000501b1014ee5d0f928a2b19b15bed0a10ba0e6ff05e0abcd14000501b10193a2a977b1ed269ddb22eccb16f89d0f000701b101bcf102000601b101c71ef5200cdb06001a01b1018c010200000e8102000ce52bd1098609e4c2aa9fe90796c1dadbcd03a1c0e3b5a301fac0bbd39501839bd68d8b3bd2b2e38523e4d1d5830bf6f0c7810ab98491c509a596a9a903bdd6db97038cb28de3028bb483c155000501ab014fa3cfc728c288a515cfc49f0ba9d4c105e4eef314000501ab0194969777b1ed26bbe522eccb178aa30f000701ab01bfcf02000501ab013ff91ef5200ce507001901ab010e8002000501ab01e902000cf92be5098607a1de8ebf8103a6cdd885af01fdc89b9ce90184e8efe4b73cafd5dc99249ccd848f0c89c4ac850ac9af84d909b3d9ffcd03c38fd6f303919dffef028ed69ac549000601ab019fcce32981b6b915f1ac9b0bbbafc505edf5bf13000501ab0195fdf377b1ed26f7f922eccb17aeaf0f000701ab01c58b02000601ab01dd1ef51f0cf906001a01ab01e8010200000de302000cff2beb098607a58d84b6b703a891c7ea9901febddea68f0185a6b7bed13ccbd3b3df24adb285b90c8f90d7930acea2a79f09b887f38b03c4e0e2b50392d7fbd9028fd3d4d30199f3a1c150c4e5c52994b7bf15fbbecd0bc0d7d305f0d18968000601a701c3b577b1ed2789ff22eccb17b9990e000701a701c6dd02000501a70140fb22e11f0cff07001a01a701e201020000000d832bef098607a7aca8b0db03a99492adb501ff8c8b81d30185cfbcd08d3cdea798e324b8cadbd50c92ee9ec70ad1c4bea309bafbeadf03c5ec94e10393d3f8f50290a7a6877be3a8c950000501a701f3aa8103000a01a70181c902000501a70196f1e177b1ed27968322eccb17c0b50f000701a701c7e902000601a7018f22e11f0d8306001a01a701dd01000601a701852bf1098607a8bbfaaded03a9d5b7cf8301ffb3a1afb50185e3ff98eb3ce7d18ba524be9786e30c94dd82a10ad395c9e509bcb5e6c903c6b1edf7039491f7c30290d18ee17bf6a9cf47e8fec926f9a6d751000901a1019fe8cf03000501a1019788f777b1ed279c8522eccb17c4830f000701a101c8af02000501a101419922e11f0d8507001a01a101db01000601a1019d2c89098603afe4f6e2ab028389add4cd0187da9e81d33dd7c7e9bd2581ab8c8b0cab8eaed90ae6e2d3fd09cdedb4c103ccf69bff0399f9e6eb0294c6f7997ddab697430005019b01c0fedf030009019b01a9bd97030006019b019eff77b1ed27e49d22eccb17efab0e0007019b01cef7020006019b019122e11e0d9d06001a019b01c101000502e0010da12c8d09860283d7dab091018883a3938f3dea9bcec1258cc3e2a70caeebf68d0aea84eb8109d0e1ac9503ce81ceab039af5e48702959ac8cd7e80b8a33e000501c501ccf88b03000a01c5018ba302000601c501cdab77d0e327f0a122eccb17f6c70e000801c5018301000601c501a522e11d0da106001a01c501bd010100000d03015701030103012d010201130501100000000401052b28030506280c0d020c26000a01a2010da32c8f09860283fef0ddf3018897e5dbed3df3c5c1832592908db50cb0dad9e70aebd5f6c309d29ba7ff03cec7a7c1039bb3e2d50295c4b1a77e93b9a947e8fec927d2f4e113cb96f10aa1a4af05abf2a902e695c70199e4c177e2e927f6a322eccb17fa950da4a306fc8f03d0c901f3a77fb942af22e11d0da30bcb0aa70983038101e701a5694d372321150f0b07050301130dbb0101019800370101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1483,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block64 (.nil))
      29 2147 0x1409161a0b0403010201010c0b02181701011200080f8f010fc902000bdb2ac7098620edb4cba4bf13db9fc6e2d908faf788f2d706c98ac2a0f302fea7d8a69d01e5b1b4fdab7893e4f2b536cee885bb20e2beb6bd0af694e7bf09c8a8f6fb08c0f6c99703988dd2a902eafceddd01f4eecaff019bc7e5f151cfc3d5258cf09b16a1a9dd0bd4c0c306ccdf8b039785fb0187d7a978d6dd69d691239cdb22eccb15919d09cdd30699bb0399f10194000501c0013ac71ef5230bdb07001a01c001c80100080be801000be72ad30986218f89e6cedb13efb98aaf9d09848ea7cfd306cfe8ae8fdf0381afb7eff101e79cbb8ff7798ef4a6e93786e3b4c7218488b9910b81adbddb09d28fbc8708c9d2b093039bafe9ad02edf0e5b101f6e9bf9b019ce7999552a3958925b2f2a716b891b10be0b9ef06d3c0d7039aa7870188e2ad79d2b16ac2b523c0e722eccb15a6f109d7bf0699bb039d950191000601e801831ef5230be706001a01e801b3010100002108040219182406020201010b030a180d050401010116000000380f091917010208010b02010c2c000a0be2010bf32adf098621b0df81f8f71483d2cdfbe1098da5c6accf06d6c699fecb0384b797b9c501e987c1a2c37a8a83db9d37bedee3d321a5d2bbe50b8cc693f709dbf6819308d2ae978f039ed280b102f0e4dd8501f8e4b3b7718add9949e0f98125d8f4b3148ee6e90ac4dab705b1a2f56f000501b50189edb16baed923e4f322eccb15bcc509e1ab0699bb03a0b918000601b501bf1ef5220bf306001a01b5019f010100000f9302000bfb2ae7098614918ea5d9b90993b585bff706db84e1f3930386bcacbffd01eaa49ad9cb7adc8dfe9537e486addb21bc83e89d0b9481a2df09e2baaf9b08d89686b703a0e8e58902f2dcd7bd01fa8bd69f71d6e1b14a92c4d925f2a0bb149caa810acbe59f05b4f2ad72000501b6018aca896bf6f123fcfb22eccb15cafd09e7f30699bb03a2d118000501b6013be71ef5210bfb07001a01b60192010200000f8102000c872af3098614a5a7e9a5fd099ccca49cf306e1e2cde1ff0389c48c89d101ec8fa0ec977bd79db2c9389c81dce721ddcdeaf10b9f99f8fb09eca0f4a708e0f1edb303a48afc8d02f5d0cf9101fc86cabb5a000501b6014adcf69d2698a2c714b0cee50ad6b5bb05baa9c114000501b6018bd58d6ce39524a18722eccb15e0d109f1df0699bb03a5f518000601b601a31ef5210c8706001901b6010f8002000501b601f702000c8d2af9098614afb4cb8c9f09a197f3cbb106e591c3d9b5038b87fbeebb01ed84e3f5bd7c94e58ce338b7ffb4ad21eeb2ec9b0ba4e6a48909f19496ed08e59fe0f103a5dc87cf02f78acafb01fd8484c954000601b601828eff26aba3cd14bae1970adbddc905bd858b13000601b6019acf6d99a724b38d22eccb15ebbb09f6d50699bb03a7c717000601b601c11ef5210c8d06001a01b601f6010200000ef102000c912afd098614b692b6fb8b09a49fd3958506e7b0e7d3d9038c8ac6b1d701edd390d1817cbdea9e9f38cad399b121f9cbc2b70ba8c3ebbd09f4b6adf108e893d8c503a6e7b9fb02f886c89701fdd7d5fd5a000601b3019af4eb26b7f9d114c1c2e30adfa2fd05beece713000501b3018cc8fb6dbdb324bf9122eccb15f2d709f9f90699bb03a8d318000601b301d51ef5210c9106001a01b301f001020000000c972b83098614c09f98e1ad09a8eba2c3c306eadfddcb8f038dceb696c101eec8d3daa77cfbb1f8b938e6d0f0f7228ab0c3e10bae9096cb09f9a9d0b708ecc1cc8303a8b8c5bd02f9c0c48101fed5908b57000601b601c08dcd26cafad714cbd5950ae4cb8b05c1c8b113000601b6018ebd6df3c524d19722eccb15fdc109feef0699bb03aaa517000501b6013cf31ef5210c9707001a01b601e7010100000edd02000c9f2b8b098614cddaf0bf8509aefae1d6eb06ef9ea5bfd7038fd3cb9cf901efe5ad91af7dcdbc9bb1398bf8baff22a0e1f0990bb5cba5b309ffedfebf08f2a9bbab03aacfaa9502fbb8beb901fffcb2f35a000501ba014bf1d9a526e4a6df14d998ad0aebd5f305c597e914000501ba018deb956ebbdd24e99f22eccb168bf90a85b70699bb03acbd18000601ba019b1ef5210c9f06001a01ba01dc01020000010700810ed702000ca32b8f098614d4b8dcadf109b282c1a0bf06f1bdc9b9fb0390d695e09501f0b3d9ecf37df6c1aced399ecca08322abfac6b50bb9a8ece70a839095c308f59db2ff03abdadcc102fcb4bbd50280d084a75e000601e3018abf9126f0fce314dff9f90aef9ba705c6ffc513000601e30199c16edfe924f5a322eccb1693950a88db0699bb03adc917000601e301af1ef5210ca306001a01e301d601020000080b02071416022f0118150314010314000501f1013b0b02181809010e100304012b03021502021213000b01db01ab2b97098614e1f4b48bc909b89280b3e706f5fc91aec30392dbaae6cd01f1d0b3a3fb7ec8cbcfe539c3f3ea8b22c2abf2ed0bc0e3fbcf0a89d4c3cb08fb85a2a703adf1c19902feacb68d0281f7a78f50000601db01bc8ae9278aa8eb14edbd910af6a68f05cacefd13000501db018ef6996fa881258dab22eccb16a1cd0a8fa30699bb03afe118000601db01d71ef5210cab06001a01db01cb010100000102180c1e2f070813160a0000001609160f102d01011603180a0b0102011024000a01ba010caf2b9b098614e8d29ffab509bb99dffdbb06f89bb5a8e70393ddf5a9e901f29edfffbf7ef1d0e1a139d6c7cf8f22cdc4c9890bc4c1c3830a8cf6dacf08fdf999fb03aefcf3c502ffa8b3a90282caf8c30199f3a1c14cd4f0d52796feef14f49edd0af9ebc305ccb6d902e695c7018fa4c56fcc8d2599af22eccb16a8e90a92c70699bb03b0ed01d8b371ad3deb1ef5210caf0bcb0aa70983038101e701a5694d372321150f0b07050301130ec5010101b000330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1483,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 216 0xed902010118042c08102e020f09010c050ed7020300000ecd021302070612121e0f021d0217010a020203040301142f00051601c702361c1a1402012a0e0501070201021000063a01b50100050601af0100050601a70100050601a501000506019f0100050601970100051c0195021e0b040912150b040106020201010e050200000e8d020100000e811d00050601eb0100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd0209060206140104180b0d13010101010121080711030301011805022300430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1483,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xed90206190d090f021a03010101170215130910050ed7020300000ecd020d0b0a1f03020115040f0e140c2b00051a01c702150202030b030a162b061921060101050102121500053c01b50100050601af0100050601a70100050601a501000506019f0100050601990100051e01950207183b0204041a1201030c040102080110050200000e8f020100000e811f00050601eb0100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd021e01190d231103030118130b0304040304011205021d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block65 (.cons rankEight1155Head1319component_01Block66 (.nil)))
      26 765 0xfe10200055a01dd0202060116020e761607112c0b0501010110050fdb1600053901d502320a24021105010129070506040202020103121500053d01cb02710302010130180906020106160b0e011302030114050fc9020300000fb52000051e01a1021602051f180c0c0e320502010d02020810050200000f95020100000f811f00050601f90100050601f30100050601e9020100000edd020109002b01010801d701df02000bcf2abb098620cbdfaffaa313c78683969508f1dfea95db06c2acd6b28702fb9ff8dcc901e3c6aeeadf7798d5be813696ecd6af20c0f4b3e90aeafc91a309bec2b1ef08b89ae29b0394ebbba502e888f68901f2f3d6e3019aa8b2cd50fbf2a124e6ee8f168ac2890bc8c79706c5fdbf0393e4ef0186cca577db8968e9ed22f8cf22eccb14fbc909c3e70699bb0396cd0193000601d7018b1ef5230bcf06001a01d701de01020000131d182304040302180a02021806020315000801eb010fdb02000bd12abd098620d1adc9ebfd13cab4f98dcb08f3a3d9fac506c3bca8af9902fbe19dfe9701e3edc598c177ad9886df36a096c8f120c6c0def70aeceaf4fd09c093bdb108b9d4de850395b194bb02e8c6f4d701f39dbfbd019ac2fb935189eabf24ed9991168ea8d70bcac68906c78de10394aab10186e3bb77efd768fbf322fed122eccb14ff9709c5b90699bb0397930194000601ea01951ef5230bd106001a01ea01da01020000030c081c230303040101010e290e0301100000000301020102020113050f097815020d3d102a000a01c3010bd52ac1098620dcc9fdcfb113d192e4fcb708f6abb9c49906c5dbcca9bd02fce3e8c1b301e4bbf1f48577d69d989b36b2eaadf520d1d9b5930af0c8bcb109c3b5d4b508bcc8d5d90396bcc6e702e9c2f1f301f3f190f1019af88c9f51a5dafb24f9ef951695f5f30bcec3ed06c9aea50395b5b5018791e77898f3699fff238ad522eccb1586b309c8dd0699bb03989f01d8b371ad3aa91ef5230bd50bcb0aa70983038101e701a5694d372321150f0b07050301130fd3010101b9000d0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block68 (.cons rankEight1155Head1319component_01Block67 (.nil)))
      26 169 0xfe10200057f01dd021a1a0a37010102030711080f01021202010212050fdb1800052901d5020113021f022c0201290809100c0f00054801cb0216112e04061911090f080a050fc91000051b01b7020f01012d14631a0101120402220c020110050fb5020300000fa3021102021906180c19040e2801090e010110050200000f95020100000f833a00050601f90100050601f30100050601e9020100000edf02010900330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1481,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2960 0xca32b8d098614d0f09db38b09b0b381dd8506f0a5b4bbd903909180c9d701f08a99f9817de0e2f69f3994dbc1b122a683dab70bb7abf3bd0a81b2d5f108f59db2ff03ab90f1fb02fcb4bbd50280a3ddfd52000601ba018abf9126eaa1d114dff9f90aef9ba705c684e713000601ba0180fb6edfe924f5a322e6c91693950a88db0699bb03adc917000601ba01af1ef5210ca306001a01ba01d9010103000602f0010ecf02000cab2b95098614dea9cbcad309b6c1b9d0bd06f4e39998f1039295e8c5bf01f1a6d8a9d97eb2df83c739b9fcd38922bcb1989f0bbee5ddb50a87f5f3c908fb85a2a703ada7a6c302feacb68d0281cae3f555000601b601bc8ae92783c9a914edbd910af6a68f05c9d312000613b0018eddc36fa881258dab22e6c916a1cd0a8fa30699bb03afe118000601b601d71ef5210cab06001a01b601ce01000504a401c902000caf2b99098614e586a2d6b709b9c8d5ca9906f7828bc7bd0393989cc3b301f1f4f7c2857edbdd8a9b39cccd9bf522c7c7f7930bc2c2d2b10a8b97c2b508fdf999fb03aeb2c0e702ffa8b3a902829ea6f154000501b7014cd4f0d527909d9514f49edd0af9ebc305cbbb8314000502ee018f8be76fcc8d2599af22e6c916a8e90a92c70699bb03b0ed01d8b371ad3deb1ef5210caf24001a01b701c801000a04a501bd2ba7098614fccad3bfd509c4a1f7b49b06feee9beac70396e0d2bc8901f486e4d79f7feb96a1c13a8de79aef22eed7c3a90bcfc7ebe30a96cd96af09888efce103b299dce50382daa9cb0284c2d1a350000601b701abd58f27bcc2cf158bf4a70b869eb905d1e4f90381d9e10190ade5779d9f25c3bd22e6c916c28b27000701b701b4d702000601b701b11ef5210cbd06001a01b701b501000504a601b102000cc12bab09861583a7aacbb909c7a993adf707818d8e99930397e386b9fd01f4d583efcb01809494a8953aa0b7e3db22f9eea29d0bd3a4e0df0a99eee59b098b82f4b503b3a4f7890383d6a6e7028596949f55000601b701c4bafb27c996bb1592d5f30b89e3ed05d3ccad13000501b70190dc89779d9f25cfc122e6c916c9a70f000701b701b5e302000601b701c51ef5210cc106001a01b701b0010200000ea902000cc72bb10986158db2ad9d8f09cbf3fda4c10784bbb9df850399a6d4b6eb01f5cab2d48d0180d1d1b2933abcb0d0fd238ad0b0cb0bd8f090990a9ee19bbd098fb0e7f303b4f5debf038590a2d1028693b8d95b000601b801e9d3dd27dc949d159ce8a50b8f8bfb05d6a7bb13000601b801a1bf779d9f25e1c722e6c916d4910e000801b801b501000601b801e31ef5210cc706001a01b801a80100080ca701000cc92bb309861590e0d8e38109cdb7cba1af0785caf2f6ab0399e7eeb5e501f5f1c2a0a30180e690b5bd3ac5d8f5b323909be0850bdadecad70aa0b282f30990eae3dd03b5bbabd10385cea19f0286bd9a9753000501b7014df686d327e2be9315a0998b0b90eed505d79b9514000601b701b8d1779d9f25e7c922e6c916d7df0e000701b701b7fb02000501b7013eed1ef5210cc907001a01b701a501000502e501a102000ccd2bb709861597bdafeee509d0bee79b8b0787e9e5a4f7039aeaa2b3d901f6bfe1b8cf01818f8ebc913ad8a9be9f239bb2bef90bdebbbfd30aa3d3d1df0993dedbb103b6c6c5f50386ca9ebb028790dd9355000601ae018eecbf27ef91ff15a6fad70b94b48905d98212000609b80191e6f5779d9f25f3cd22e6c916defb0f000701ae01b98702000601ae01811ef5210ccd06001a01ae01a001000602df01d32bbd098609d589d191d5078b9890eae9039cadf0b0c701f7b5909d910181cccbc68f3af4a2abc123ac94cda70be486ef8d0aa8c6888109988cceef03b897adab0388849aa502888e81cd4b000601b101b485a128828fe115b18d890b99dc9705dbddd713000601b101acab779d9f2685d322e6c916e9e50e000701b101bad902000601b1019f1ef5200cd306001a01b10199010100000e9702000cd52bbf098609d6cd9f8ec3078ca7ca828f039cef8aafc101f7dc9fe9a70181e18ac9b93afdcacff723b1dffce10be5f5a9cb0aaa96efb70999c6cad903b8dcfabd0388c298f30288b7e38b55000601ae01c0b8972888b9d715b4bdef0b9bbef105dcd1b113000501ae0192c3bd779d9f268bd522e6c916edb30f000701ae01bb9f02000601ae01a91ef5200cd506001a01ae01960100050beb010cdb2bc5098609db9889858d078fd5f5c881039eb2d8acaf01f8d1cecde901829ec7d3b73b99c3bd9923c2c28b8f0bebc0d9850aaf89a5d9099df4be9703baade1f30389fc94dd0289b587c54c000501ae014ee5d0f9289bb7b915bed0a10ba0e6ff05dfacbf14000601ae0188f3779d9f269ddb22e6c916f89d0e000701ae01bcf102000601ae01c71ef5200cdb06001a01ae018f01000601ae01e52bcf098609e2ea8ef5b30795a393bcbf03a0f8daa79101fa959ccad701838582e4893bc88cf3a723debaf8b10bf4e8fdbb0ab79daae709a596a9a903bd89e3cd038cb28de3028b85eefb4b000501a8014fa3cfc728bb898715cfc49f0ba9d4c105e3ef8114000501a80193fccd779d9f26bbe522e6c9178aa30f000701a801bfcf02000501a8013ff91ef5200ce507001901a8010e8301010000000cf92be3098607a0bdcfa5bb03a684de9cd501fd9cb8c4b30184d1f985ad3ca59fdfc32496acd2f50c87b9c6a70ac7c5b58309b3d9ffcd03c2c1e78103919dffef028ea7bde74d000601ab019fcce328faaca315f1ac9b0bbbafc505ecf48513000501ab0195e481779d9f26f7f922e6c917aeaf0f000701ab01c58b02000601ab01dd22db1f0cf906001a01ab01eb010100000de502000cff2be9098607a3ebfaebad03a7c8ac99c301fe91e7a8f501858fb68fab3cc198cce524a78ee1a30c8d84f5e10accb7eba509b887f38b03c492ceb70392d7fbd9028fa4e2a10199d8d8fb50c4e5c5298daa8515fbbecd0bc0d7d305efcf9368000601aa01a9b7779d9f2789ff22e6c917b9990e000701aa01c6dd02000501aa0140fb22db1f0cff07001a01aa01e4010005048001e102000d832bed098607a68aed99f903a8cae097b701fee086c1a10185b8b495ff3cd3e995d124b2a5c0970c90e1eadd0acfd9ba9109bafbeadf03c59de8db0393d3f8f5028ff8a59d7bcdf9d34d000501ae01eccebb03000a01ae0181c902000601ae01d7db779d9f27968322e6c917c0b50e000701ae01c7e902000601ae018f22db1f0d8306001a01ae01e001000901ae01df02000d852bef098607a79aa6b19f03a98bfa96b101ff87968db70185ccf399a93cdd91ba8724b7f0efd10c92d0a59b0ad1aaa1c709bcb5e6c903c5e3b5ed039491f7c30290a286db7be0f7b547dccbd326f2ca8d55000901a8019fe8cf03000501a80196eeed779d9f279c8522e6c917c4830f000701a801c8af02000501a801419922db1f0d8507001a01a801de01020000010700810dc502000d9d2c87098603af9ab289e90282dcd19fbf0187c2e7c1a13dccf4ef8f24faf9a9890ca8fde3830ae4f3facf09cdedb4c103cca6d3c50399f9e6eb02949798c37dc4dccd510005019e01ba95e5030009019e01a9bd97030006019e0184c577acd727e49d22e6c917efab0e0007019e01cef7020006019e019122db1e0d9d06001a019e01c4010005019e01c102000da12c8b09860283aaf0b7eb0187ebe5c7f53ddfc5b7fb25869087fd0cacdad7ff0ae895c9bb09d0e1ac9503cdb1ede9039af5e4870294eadbbf7dead891410005019e01c68d8903000a019e018ba3020006019e01b2e977d0e327f0a122e6c917f6c70e0008019e0183010006019e01a522db1d0da106001a019e01c0010200000dbf02000da32c8d09860283d2808481018880a4cb9f3de8eddcb1258bdbb7b70caec992bd0ae9e6b0f109d29ba7ff03cdf7bafb039bb3e2d5029594bcfd7dfdd5f347dccbd327cc88db13c7e68b0a9fc1d505abf2a902e5d7dd0199c9fb77e2e927f6a322e6c917fa950da4a306faf503d0c901f2fd7fa342af22db1d0da30bc90aa70983038101e701a5694d372321150f0b07050301130dbe010201a100430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1481,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 120 0xedb0200050601cf0100050601cb0100050601b70100050601b10100050601ab0100050601a70100050601a301000506019b010005060199010005060191020100000e850700050601ed0100050601e70100050601e10100050601df0100050601c50100050601c1020100000dbf02010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1481,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block70 (.nil))
      26 2212 0x1070081000bcb2ab5098620baf4e2a59513bcf9a1aff308ed949ae79d06befde0bad102f9dc88f7df01e2d0ebe1b976db8de3e735faeefee920b08fb2bf0ae5afe69509b9cf8fa908b5a6eac703939aafe302e78cf8ed01f1f69cd50199f3a1c150d289c724d3ed8915ff8e9f0bc2cac106c3dcfb039294a9018686e377b1ed68c5e122eccb22e6c914f4ad09c0c30699bb0395c10195000501bf0139f71ef5230bcb07001a01bf01e901000508ff01e302000bcf2ab9098620c68f9e8e9113c3d5f8bbd708f09bb6e0f906c19cd2e99d02fadebcf5d301e39f8af9e577848beabb368dbfc7d520bba691b30ae98cdb9109bcf0de9508b89ae29b0394a5ca8702e888f68901f2c9dfd1019aa8b2cd50edf59b24e0c0f51686da930bc6c7cd06c5fdbf03939f950186b58777db8968e9ed22f8cf22e6c914fbc909c3e70699bb0396cd0193000601bf018b1ef5230bcf06001a01bf01e2010200000fdf02000bd12abb098620cbdcbc82cf13c784a481c908f1df84dde706c2ac8c80c302fb9fd6f4cd01e3c69ac5fb7798caede53696e7ec8b20c0f1c0ed0aeafb95cf09bec1c5cb08b9d4de850394eb979902e8c6f4d701f2f3c18f019ac2fb9350fbeb8524e6eaeb168ac08d0bc8c69306c78de10393e4cb0186cc9977efd768fbf322fed122e6c914ff9709c5b90699bb0397930199000601bc01951ef5230bd106001a01bc01de010006038d01d52abf098620d6f6f7ebcb13cde0fb8dad08f4e6a0d7c306c4cafeaf8f02fca28af2c101e494b9dea777c1c8f4b936a9b8b4f720cc889fe10aeed88acb09c1e394b708bcc8d5d90395f6b1bd02e9c2f1f301f3c7848b019af88c9f5197d6d924f3bed716928c810bccc39f06c9aea50394efb70186fabd7898f3699fff238ad522e6c91586b309c8dd0699bb03989f018f000601d101a91ef5230bd506001a01d101d7010100000c210a05151b051102010a1000070cf3010fcd02000bdb2ac5098620e7ded1c98513d7ebfddf8308f9b18ace8d06c7f9a9f58102fde5d8efaf01e589e8c2e977ff85feb736c5b1a29920dceaae8f0af4a3ba8509c6d5cad908c0f6c9970397c798f302eafceddd01f4c4a8c5019bc7e5f151c1b8972586bcb9169dbdef0bd2bef106ccdf8b0396bfd90187bff378d6dd69d691239cdb22e6c915919d09cdd30699bb0399f10194000501bc013ac71ef5230bdb07001a01bc01cc01000504aa010be72ad109862189ae8583f913ec828382af0982c6debba106ced68180e50380ecf4e98b01e6f4c68bed78fa8092b336fda2fcdd20feaecaeb0affba98f909d0bab79d08c9d2b093039ae8e7df02edf0e5b101f6bef1b9019ce799955294fb9325acb7fd16b4a1cb0bdeb69506d3c0d70399e09d0188cadf79d2b16ac2b523c0e722e6c915a6f109d7bf0699bb039d950190000601b801831ef5230be706001a01b801b701000508c0010bf32add098621aafdb8beed14809888a5db098bdcb2a8b506d5b2d88cc90383f490e2e701e8dfa3d4f179f4faa6af37b594d7a1219ff2e7c70b8ad0f7ed09da9fa3e108d2ae978f039e8ab6cb02f0e4dd8501f8b9baad70f79ac349e0f98125d2b3c1148ee6e90ac4dab705b0abf76f000501b60189d5cb6baed923e4f322e6c915bcc509e1ab0699bb03a0b918000601b601bf1ef5220bf306001a01b601a3010100000f9702000bfb2ae50986148dd1b6bda30991eaea9bed06d9f0bce9e10385f8f8decf01e9fbe285c97ac6f6b3d737dab5e8f921b6a0a5af0b928ae1e509e0e2c1b908d89686b703a0a0eb9302f2dcd7bd01f9e0c0a55a000601b30192c4d925ebdb99149caa810acbe59f05b3fadf13000501b3018ab2936bf6f123fcfb22e6c915cafd09e7f30699bb03a2d118000501b3013be71ef5210bfb07001a01b30196010006049f01872af1098614a1e7bbe0cf099b80be898106e0cd93f5c503898094d8ab01ebe6bfcecd7bc1f0c7d33892a7c3bd21d7e4c28b0b9da1c0d909eac7adfd08e0f1edb303a3c2b9ff02f5d0cf9101fbdb899950000501b6014adcf69d2691d6dd14b0cee50ad6b5bb05b9b0fb14000501b6018bbcff6ce39524a18722e6c915e0d109f1df0699bb03a5f518000601b601a31ef5210c8706001901b6010f83010100000efb02000c8d2af7098614abf2beb2a5099fcba7ffcb06e3fbbfbbb7038ac3e2d59901ecdbeeb38f7bffadd1d138aea0b0df21e8c6d0b90ba2ecf09309efb9e49f08e59fe0f103a593a1b502f78acafb01fcd8add35b000601b601828eff26a4d4bf14bae1970adbddc905bc8c8913000601b60182b56d99a724b38d22e6c915ebbb09f6d50699bb03a7c717000601b601c11ef5210c8d06001a01b601fa010200000ef502000c912afb098614b2cf95be8909a2d2c3f9a706e69ab1ea83038bc696d38d01edaa8dcbbb7ca8abd8a538c0f0f9cb21f3ddafad0ba6c9e58f09f2dbb38b08e893d8c503a69ebbd902f886c89701fdabf0cf5a000601b3019af4eb26b1a8ab14c1c2e30adfa2fd05bdf3bd13000601b301b0d96dbdb324bf9122e6c915f2d709f9f90699bb03a8d317000601b301d51ef5210c9106001a01b301f401020000000c972b81098614bcda988fdf09a79dadeff106e9c8ddaff5038d89e4cffb01ee9fbcaffd7ce5e8e2a338dce9e6ed2284bfbddb0bac9594c909f7cde9ad08ecc1cc8303a7efa38f02f9c0c48101fea9958957000601b301c08dcd26c4a68d14cbd5950ae4cb8b05c0cecb13000501b3018cf68f6df3c524d19722e6c915fdc109feef0699bb03aaa518000501b3013cf31ef5210c9707001a01b301eb01000501b3010c9f2b89098614ca93c6a7a709adabe5e3a906ee86c28d8d038f8ecccbe301efbbfae0d57db7e4efcb39828af8c5229aecfbc30bb3cefec109fe91878508f2a9bbab03aa85d7d702fbb8beb901ffd09b810199d8d8fb4bf1d9a526ddcde514d998ad0aebd5f305c49db302e5d7dd018dd2d76ebbdd24e99f22e6c9168bf90a85b70699bb03acbd01d8b371ad3d9b1ef5210c9f0bc90aa70983038101e701a5694d372321150f0b07050301130edf010101b000330101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1481,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 162 0xedb0200052101d10223182b02030d0803110402011007010110050ecf020300000ecb1c00050601b70100050601b30100050601ab0100050601a70100050601a301000506019b010005060199010005060191020100000e850700050601ed0100050601e70100050601e30100050601df0100052101c7020f080d010b14042f311003020101010110050dc5020300000dc1020100000dbf02012400430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block72 (.cons rankEight1155Head1319component_01Block71 (.nil)))
      27 103 0xfeb0200050601e30100050601e10100050601d90100051f01cf021c2303220f0204010119260901010e050fcd020300000fb91a00050601a5010005060199020100000f850700050601fb0100050601f50100050601ed020100000ee102010900350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block74 (.cons rankEight1155Head1319component_01Block73 (.nil)))
      27 105 0xfeb0200050601e50100050601e10100050601d90100052101cf020704010119160218150316131c02010110050fcd020300000fb91c00050601a5010005060199020100000f850700050601fd0100050601f70100050601ed020100000ee102010900350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1471,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2505 0xec102000cc12ba1098614f191a4e2cf09bf87ede78106fb85e1cbc5039582cfa2ab01f381c994cd7fa5b2c1d339ee8ba9bd22dbd3cc8b0bc99beed90a918693fd098b82f4b503b0acdbff0383d6a6e70283b4b79955000601b601c4bafb27a6fcdd1592d5f30b89e3ed05cedafb13000501b6018fdeff76b69925cfc122c8bf16c9a70f000701b601b5e302000601b601c51ef5210cc106001a01b601c001000504a001b902000cc72ba7098614fb93cbcda909c3cedcc68706feb19999e30396c4f497ad01f3f692c19b7fe2babac53a89ec83ab22eca79bcd0bcee2b3ef0a95f4aceb098fb0e7f303b1fc8ef9038590a2d10284b0efaf54000601b301e9d3dd27b9ea8b159ce8a50b8f8bfb05d1b3dd13000601b301a3f976b69925e1c722c8bf16d4910e000801b301b501000601b301e31ef5210cc706001a01b301b801000609ef01c92ba9098614febf839bc709c59181bb8906ffbfd6b3ed039785d5e98301f49d80a5b57ff6e7e2eb3a938ca1a522f1ede0e30bd0cfa0a10a97c3dfe50990eae3dd03b2c19ff70385cea19f0284daace150000501b7014df686d327c08ec515a0998b0b90eed505d2a6d314000601b701baf776b69925e7c922c8bf16d7df0e000701b701b7fb02000501b7013eed1ef5210cc907001a01b701b5010100000eb102000ccd2bad0986158595f2b88309c895cba58d0781dcd0e881039887998caf01f4eadbede901809fc2b3b73aa5ccdd9922fcfaeb8f0bd4a8f9850a9ae2c5d90993dedbb103b3cbc1f30386ca9ebb0285ada7c55b000601b7018eecbf27ccd7b915a6fad70b94b48905d48cbf13000501b70190e8f376b69925f3cd22c8bf16defb0f000701b701b98702000601b701811ef5210ccd06001a01b701b0010200000ea902000cd32bb30986158f9899a2dd09ccdcba849307858888b69f0399c9be81b101f5dfa59ab70180dccaaca93ac1adb787238dcebad10bd9efbe9b0a9fd0dec709988cceef03b59af4ed0388849aa50286a9dfdb5b000601b201b485a127dfc4e715b18d890b99dc9705d6e5a113000601b201aded76b6992685d322c8bf16e9e50e000701b201bad902000601b2019f1ef5210cd306001a01b201a801000a02e701d52bb5098609ce9edef995078696c5d0a9039a8a9fd38701f68692fed10180f0f7d4cf3acacdd581239394ffe70bdbdcaacd0aa1a091c10999c6cad903b5e085eb0388c298f30286d39d8d4b000601b501c0b89727e5e9a115b4bdef0b9bbef105d7d812000609c00191c4eb76b699268bd522c8bf16edb30f000701b501bb9f02000601b501a91ef5200cd506001a01b501a501000802e7010e9f02000cdb2bbb098609d2e5cdd89b0789c1fd9ec7039bccc4c88901f6fadcab9f0181adffcdc13ae6aeaeef23a3e8cfa90be1a2efe30aa68eaaaf099df4be9703b7afb8e50389fc94dd0287cfd5a350000501b2014ee5d0f927f8d6cf15bed0a10ba0e6ff05dab0f914000601b20189e576b699269ddb22c8bf16f89d0e000701b201bcf102000601b201c71ef5200cdb06001a01b2019e01000806e301000ce52bc5098609dab186a1a5078f8aafa0f9039e90ace0b701f8bd81a0a1018293e296ff3b94cfc4d123bfc9a9970beac38ddd0aae9ba99109a596a9a903ba898ddb038cb28de302899f889d4d000501b5014fa3cfc728988cf115cfc49f0ba9d4c105deef1300060ae40192fcdb76b69926bbe522c8bf178aa30f000701b501bfcf02000501b5013ff922bd200ce507001901b5010e91010104000705b101fb02000cf92bd9098609e9c7f7b3b9079a9b93a5dd03a397fd919301fbc1cb8aa50183dfa7a9fb3bf191f09523f78adcf30bfd83c9d10abeb5a6d509b3d9ffcd03bfbcb7c703919dffef028cbdee914f000601a8019fcce328d6f9b515f1ac9b0bbbafc505e7ece313000501a80194e2c776b69926f7f922c8bf17aeaf0f000701a801c58b02000601a801dd22bd200cf906001a01a801fa01020000000cff2bdf0986079dc6caf3fb03a4daa2869501fcb694b6f301849cafa2ed3c8cf2ca832487deacb50c82ca8ee70ac3a3bfc309b887f38b03c18beac10392d7fbd9028dbaa6a70198d3ee9d50c4e5c528e9e6e315fbbecd0bc0d7d305eac5c565000601aa01a7c176b6992789ff22c8bf17b9990e000701aa01c6dd02000501aa0140fb22bd1f0cff07001a01aa01f3010100000def02000d832be30986079fe3c5a88f03a5dbe5a9c101fd83efffa70184c589f3b93c9fb385f72492ebb6e10c86a3e7cb0ac6c2a5b709bafbeadf03c2968cbd0393d3f8f5028e8da18b7ae38f8553000501aa01cb84dd03000a01aa0181c902000601aa01d5bd76b69927968322c8bf17c0b50e000701aa01c7e902000601aa018f22bd1f0d8306001a01aa01ee010200000ded02000d852be5098607a0f282c29903a69cc6fb9701fdaadde3c10184d9b79bdf3ca8d3a3f12498b1fbf70c8890d3fd0ac891d8b109bcb5e6c903c2db9dbb039491f7c3028eb6debd7af5fcb3479ecd8526d0fb9b5b000901a8019fe8cf03000501a80195ecbb76b699279c8522c8bf17c4830f000701a801c8af02000501a801419922bd1f0d8507001a01a801ec01020000010700810dd302000d9d2bfd098603aca5dacf9f0280fd8395f90186cdd6ffa73d97d68ba924db80b9ff0c9eaae8d50adbcabbe909cdedb4c103c998e9a30399f9e6eb0292a8bf957cd89cdb51000501cf0198898303000901cf01a9bd9703000601cf0180a377acd727e49d22c8bf17efab0e000701cf01cef702000601cf019122bd1e0d9d06001a01cf01d2010200002f0b0e18180e050201010117180107020e02120000001c1a300e04050118160206010b070e2a000a03e4010da12c81098603ada79df2cb0281cadedead0186f6b1cff33daa96c79d24e68dc4ab0ca284c1b90adee9a1dd09d0e1ac9503caa38b9f039af5e4870292fbb9f97cfdf7b744000501a101a3f5ff03000a01a1018ba302000601a101ae9f77d0e327f0a122c8bf17f6c70e000801a1018301000601a101a522bd1e0da106001a01a101cd01000601a101a32c83098603ade7ffc4a10281f1ccc2c701878adef8993db3b6e59724ebd489c10ca3f1adeb0ae0b8d4d709d29ba7ff03cae89c9d039bb3e2d50293a4f7ab7d90e4e5430005019b01a9ecbd030009019b01abf2a9030005019b0198c59d77e2e927f6a322c8bf17fa950f0007019b01d0c9020006019b01af22bd1e0da306001a019b01cb010005019b010dad2c8d09860283b3f1b7c90187f0c1c1d73de1d7faf92587b4e3af0cad91cbe50ae8c5d3b909d9bd939103cdc1f193039de9dbdb0294f4aaa57def87cb479ecd8527c7bcf313b6f28d0a96d49305aff5c702e3a2cb0199b89378bd872894ad22c8bf188c9b0da4a306f4f303d3a701f1ab7eb542e122bd1d0dad0bbf0aa70983038101e701a5694d372321150f0b07050301130dc10101019800390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1471,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block76 (.nil))
      29 2157 0x220c02090f1813051818070102070404100000000410051818180308010b01300b010c011025000b01e601e72ac7098620ece39d8e8f13daeedea28908fae0f0d5a706c8fa9fb68302fea0a5c78d01e5acfcf7bb7891bbaca536cde0e5cb20e1eda3ad0af5f9e18f09c8919f8b08c9d2b093039885dfd902edf0e5b101f4e9eccf6fa4bd814996c7bd258c94ab13fac2850aba8a9b05a6a7bd6e000501e70187d4d96ac2b523c0e722c8bf15a6f109d7bf0699bb039d9518000601e701831ef5220be706001a01e701c90101000015020202022f0218110202030b0b020e07031801140000001918131301060f150e0118010c2a000a04d8010bf32ad30986218e95c99cbb13eef3abf7bd0983eece93b306cfd18ed2bf0381a4efb19101e7968fd0d7798bcb9e893785a299a7218394c2b10b8186ebbb09d1edd0e708d2ae978f039ba4c5cd02f0e4dd8501f6e2dcfb57000501b90149e0f98125b1ef87148ee6e90ac4dab705abd98114000501b90188decd6baed923e4f322c8bf15bcc509e1ab0699bb03a0b918000601b901bf1ef5220bf306001a01b901b501000507bb010bfb2adb098621a4b791a68313fca18ab0b50989f7e1e7bb06d48b83bae70383a7f5f7e901e8b1c6e1bf79dd80bfa137aaa3918f2199aed7890b88ba9d8309d8ab9ccf08d89686b7039db989c502f2dcd7bd01f888d2c357000601b60192c4d925cb80ef149caa810acbe59f05afa4d913000501b60189bac56bf6f123fcfb22c8bf15cafd09e7f30699bb03a2d118000501b6013be71ef5220bfb07001a01b601a70100050399019502000c872ae709861490a5d885e9099385bfa5c706dae1f2d7a30386acbfe1ed01ea9ad9badb7ad790b18537e1e4c4eb21bad5f68d0b93c7a7af09e287ceab08e0f1edb303a0d7efb902f5d0cf9101fa81c2ef54000501e3014adcf69d25f0dbcb14b0cee50ad6b5bb05b4d69d14000501e3018ac4b96ce39524a18722c8bf15e0d109f1df0699bb03a5f518000601e301a31ef5210c8706001a01e30194010200000f040104212502161a15031102020301100000001602181305180b0802032f0c070102020101122c000b0aa5018d2aed0986149aa7fef0c30997ccae84cd06de8daaa5c10387eee4d6ef01eb8fa2e7a97b9498a9f737fdc59ed921cba9c5cf0b998decc509e6f5e79908e59fe0f103a2a7a2b302f78acafb01fafdfb8550000601b601828eff2683c8f914bae1970adbddc905b7aeff13000601b60189b36d99a724b38d22c8bf15ebbb09f6d50699bb03a7c717000601b601c11ef5210c8d06001a01b6018b010100000f8502000c912af1098614a0feee8cff099ad0f7eed106e0aaa4d9d50388f0a7fa9b01ebdcfeafdd7bbcf2fac3389085dacd21d6b6cffb0b9ce7c5a909ea94cd8d08e893d8c503a3b1c4af02f886c89701fbd0f5e95a000601b3019af4eb269091ed14c1c2e30adfa2fd05b994eb13000601b301b7af6dbdb324bf9122c8bf15f2d709f9f90699bb03a8d317000601b301d51ef5210c9106001901b3010f8401020000000c972af7098614ab8194f7d9099f97e6cdd706e3d5dca7f3038ab2ccef9d01ecd1c7dcab7bf9faf3b538abe6b4bb21e78a9fbd0ba2ae8abf09ef82e5fb08ecc1cc8303a580f7a902f9c0c48101fccdadff58000601b301c08dcd26a2ff9b14cbd5950ae4cb8b05bbedcd13000501b3018bfca96df3c524d19722c8bf15fdc109feef0699bb03aaa518000501b3013cf31ef5210c9707001a01b301fb01000507bc010c9f2aff098614b8aef3b0d109a5a0faa1df06e88fd1909b038cb5d3b5f501edecfeed937ccbb094cd38d0e7aca321fda4b4950ba9e1bc8709f5c0b1e308f2a9bbab03a795bba102fbb8beb901fdf3a3c751000501b6014bf1d9a526bc918314d998ad0aebd5f305bfb9a514000504a2018cd8a16ebbdd24e99f22c8bf168bf90a85b70699bb03acbd18000601b6019b1ef5210c9f06001a01b601ef010100000eeb02000ca32b83098614bf85e2cd8d09a8a5c48be306eaaccbc4af038db796d9a101eebadab5c77cf48ae59938e3a7e8972288b1bec10badbb94eb09f8df97d708f59db2ff03a89fdd9d02fcb4bbd501fec69eab5a000601b6018abf9126c8d9f714dff9f90aef9ba705c19f9102fbb5ff018d869d76b69924f5a322c8bf16939527000701b601adc901d8b371ad3daf1ef5210ca30e001a01b601ea01000501b601df02000cab2b8b098614ccb3c1868509aeaed7dfeb06eee6c0acd7038fba9d9ff901efd691c6af7dc5c086b13988a8dfff229ecbd3990bb4eec6b309ff9ce3bf08fb85a2a703aab4a19502feacb68d01ffec93f354000601b601bc8ae926e1ebdf14edbd910af6a68f05c4eae902fdada7018de29576b699258dab22c8bf16a1cd27000701b601afe102000601b601d71ef5210cab06001a01b601de010200000ed902000caf2b8f098614d38ab0a2c109b1b3a1c9ef06f183bae0eb0390bbe0c3a501f0a3ed8ee37dee9ad6fd399ae99bf322a9d8ddc50bb8c89f970a82bbc9b308fdf999fb03abbec39102ffa8b3a90280bf8ed75a000501e7014cd4f0d526eeb4d314f49edd0af9ebc305c6d0d514000501e7018e909176b6992599af22c8bf16a8e90f000701e701b0ed02000501e7013deb1ef5210caf07001a01e701d801020000070a04040130290401010118160101090602020101010102180000001905140c0f2903033503060902020e30000a01ba010cbd2b9d098614eabab5c69309bc83a3fcfd06f8e8e797b10394818bfeff01f2b3edcc997efcd7f18739dbcaedc922d0c6c1df0bc5c295f50a8de7ae8909888efce103afa2ba830382daa9cb0282e1bcb50198d3ee9d4dabd58f279ab3e9158bf4a70b869eb905ccf58f02e3a2cb018fb18376b69925c3bd22c8bf16c28b0da4a306f4f303b4d701f1ab7eb53eb11ef5210cbd0bbf0aa70983038101e701a5694d372321150f0b07050301130ec5010101b000310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1471,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xee10200050601db0100051e01c7021708290b0d1005023607050302010111000666010ec10200050601b90100050601b70100050601b10100050601ab0100050601a701000506019f020100000e930700050601fb0100050601f50100050601f10100050601ed0100050601d30100051e01cf02080101021605240c5c1306033d05060110050200000dcd020100000dc302012100430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1471,2,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block78 (.nil))
      30 147 0x10830200050601ff0100050601f70100050601f30100050601eb0100050601e10100053301cb0201b70506070e0410150b010a0e00051a01b7020f0202020230010e0a09060201053d090301121500052401a9010005060197020100000f8d021006050204031719120618181514070110050200000f871f00050601fd0100050601f1020100000eeb020109003b0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1471,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 169 0xee10200050601db0100052001c7026b05070b261815030f20010907040201010112050200000ec31b00050601bb0100050601b70100050601b30100050601ab0100050601a7020100000ea102222a1908191f0d0508050e9f020300000e931a00050601fb0100050601f50100050601f10100050601ef0100050601d30100051c01cf02041215102503011f2104030107010e050200000dcd020100000dc302011f00430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block80 (.nil))
      30 167 0x10830200050601ff0100050601f70100050601f30100051f01ed0202311811040307230402100601020e050feb020300000fe11a00053801cb02030107181848410725080304050c01010101121500051801b7020301400a171702110403090404050201101300052001ab010005060197020100000f8d021e0f0b133002010230090e020c050200000f871b00050601fd0100050601f1020100000eed020109003b0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block75 (.cons rankEight1155Head1319component_01Block69 (.cons rankEight1155Head1319component_01Block63 (.cons rankEight1155Head1319component_01Block57 (.cons rankEight1155Head1319component_01Block56 (.cons rankEight1155Head1319component_01Block55 (.nil)))))))
      29 104 0xfcb020f192e19270304050f0502010c050fc9020300000fc11900050601ab010005060197020100000f8b0700050601f90100052101ef020618180d21010124090101060b06010210050eed020300000ee91c00050601e1020100000ed502010900390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1459,1,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2561 0x2704051701090f0513100102020318180a0d0101140000000c0d020d1a3c18160e0601020101010128000b10fc010cc72b9b098614e5a1f0879509b9d59bd4db06f78ba5ad8703939cb3f1c901f1f7b8dddf7edd85ab8139cd99d9af22c7f5e8e90bc2d1f8a30a8ba4f4ef098fb0e7f303aeb6fca5038590a2d10282a0fde351000601b601e9d3dd2790d18f159ce8a50b8f8bfb05cbc2b913000601b6018da575bac525e1c722a4b316d4910e000801b601b501000601b601e31ef5210cc706001a01b601cb010005049c01c902000cc92b9d098614e8c9e9ac9b09bb95f5d9f506f898cde4890393dcd1f3a701f29dfdf8b17ef19db2ef39d6b0a2e122cdb6c8870bc4bcedad0a8cf2cfa10990eae3dd03aefbc58b0385cea19f0282ca8fed54000501b3014df686d32796ef8115a0998b0b90eed505ccb4b714000601b301a48b75bac525e7c922a4b316d7df0e000701b301b7fb02000501b3013eed1ef5210cc907001a01b301c8010006049c01cd2ba1098614ef99dbf6a709be97a9e4a906fab39ed28d0394dd8df6e301f2eb88add57f99cdc2cb39e8ddb5c522d8b886c30bc892d7c10a908e84850993dedbb103b084d6d70386ca9ebb02839cb48150000601b3018eecbf27a3aae515a6fad70b94b48905ce98b313000501b3018fd1d775bac525f3cd22a4b316defb0f000701b301b98702000601b301812299210ccd06001a01b301c301010000000cd32ba7098614f991c7e5b909c2d9b7f3f706fddb97f79303969de7fbfd01f3ded7fdcb7fd695da953a84a191db22e8faa49d0bcdd3b6df0a94f7939b09988cceef03b1d2b1890388849aa5028497ea9f57000601b601b485a127b684bb15b18d890b99dc9705d0eead13000601b601968975bac52685d322a4b316e9e50e000701b601bad902000601b6019f2299210cd306001a01b601bb01000502ea01b902000cd52ba9098614fcb9c18abf09c49a91f99106fee8c0ae950396de85fddb01f4859d989d7feaade2833a8db7db8d22eebb83bb0bcfbeabe90a96c4edcd0999c6cad903b296f9ef0388c298f30284c0fca954000601b401c0b89727bca2ad15b4bdef0b9bbef105d1e0ab13000601b401acef75bac5268bd522a4b316edb30e000701b401bb9f02000601b401a92299210cd506001a01b401b8010006049601db2baf09861586b1acf9d109c8dca088df078290b9d39b03989ee082f501f4f8ece8930180a6f5f9cd3aa8fbb7a322fefda1950bd4ff8b870a9badfce3099df4be9703b3e4d4a10389fc94dd0285bcb2c751000501b1014ee5d0f927cefc8315bed0a10ba0e6ff05d4b6a514000501b10190f1a175bac5269ddb22a4b316f89d0f000701b101bcf102000601b101c72299210cdb06001a01b101b1010005049001a502000ce52bb9098609d09fe2a2e10787d383e6a5039adff68bcb01f6b9c6edad01818beea0f33ad6eca69d239ac0fdab0bde95d4b90aa3b2c0dd09a596a9a903b6bbc09f038cb28de302878a8cf94f000501b1014fa3cfc727ee91bd15cfc49f0ba9d4c105d8f09b14000501b10191e39f75bac526bbe522a4b3178aa30f000701b101bfcf02000501b1013ff92299200ce507001a01b101a4010200000e8d02000cf92bcd098609dfa6e6d6e50792d8988cb9039fe2a29cf701f9bafaf7e10182d5deefbf3bb2ce849123d1c8b5d70bf0c2e79d0ab3bbc8d109b3d9ffcd03bbe9989b03919dffef028aa5c1dd55000601ae019fcce328acbcb115f1ac9b0bbbafc505e1e48713000501ae0193c79b75bac526f7f922a4b317aeaf0f000701ae01c58b02000601ae01dd2299200cf906001a01ae018c010005048a010cff2bd3098609e3e8f4e6b307968091b1bf03a1a2fca29101faaecac7d7018392a787893bce91e0a723e28ad3b10bf683c6bb0ab8a4d7e709b887f38b03bdb6f2cd0392d7fbd9028ba0f7fb4c000601b101c4e5c528bf968715fbbecd0bc0d7d305e4ba8113000601b1018bcd75bac52789ff22a4b317b9990e000701b101c6dd02000501b10140fb2299200cff07001a01b10185010100000e8102000d832bd7098609e6eaa8f0e707989ae29fc303a2a3b8a5cd01fafbd4fcfb0183bad796e53be0bef38b23ed8c91ed0bf9d9b0cf0abbc08ccb09bafbeadf03bec084990393d3f8f5028bf39c8f55000601ab01ddcbb128cbd1eb1682a0990bc49d8705e69dfd13000601ab01b99975c28927968322a4b317c0b50e000701ab01c7e902000601ab018f2299200d8306001901ab010e8002000506ef01ff02000d852bd909860799a88ad6c503a2e3d6a7ab01fba29a97cd0183ceef9ed33be9d5bcbd23f2ccf18b0bfbc4a5d90abd8de6fd09bcb5e6c903bf84ccff039491f7c3028c9cae990197b4baf950e9fea728d1efdd1685d0ff0bc5ffe105e78ffb62000501a70194cfff75d48f279c8522a4b317c4830f000701a701c8af02000501a701419922991f0d8507001a01a701fe01000506dc010d9d2bf1098607a6c7efeadd03a8e6bebc9301fef0d8d7a50185c18ffcfb3cd7e4ad9524b4d5e7f30c91c7a2d10ad0b2a3d509cdedb4c103c5bbb6c70399f9e6eb02908a87917bd6839f4a000501d101ef93a703000901d101a9bd9703000501d10196e1c777acd727e49d22a4b317efab0f000701d101cef702000601d1019122991f0d9d06001a01d101e3010100002001030f0915032403040518240502020301120000001e170118280818110502080407030102102c000a058c010da12bf5098603a9e6fabfcf01ffbde38cc90185e9c08cd73cea91bff924bfd7a6af0c959d8ce50ad3cdd8b909d0e1ac9503c6c4c893039af5e4870290dcaba57bfbb6cb46d49bc126faf3f34c000a01a4018ba302000601a4018f9377d0e327f0a122a4b317f6c70e000801a4018301000601a401a522991e0da106001a01a401df010100000ddd02000da32bf7098603aaa798c1ad01ffe4a8a79b0185fdd894c53cf3a889ab24c59885cd0c978881ef0ad59bb2eb09d29ba7ff03c78990f9039bb3e2d5029185bdaf7c8e90a14d000501a80180e49903000901a801abf2a903000501a80197a5f977e2e927f6a322a4b317fa950f000701a801d0c902000601a801af22991e0da306001a01a801dc01020000010700810dd302000dad2c81098603ace8aeca830281a582acb50186e2d0bbeb3da198f8a524e0dbe1e30ca09ecba10add9ff6e509d9bd939103c9dffcf7039de9dbdb0292d397e17cebd0cf5100050198019e95d7030009019801aff5c70300050198019897f778bd872894ad22a4b3188c9b0f0007019801d3a702000501980142e122991e0dad07001a019801d2010200000dc702000db92c8d09860187dbe0eaff3dd8a0b0d12581e09d970caba089dd0ae6f2959109e298fa8d03ccfbb1db03a0ddd3af01fa84fee97ddbead346d49bc127c1b7bb13a2cda90a8c83f705b4dfeb02e0afcf0199a0db79a9ab28b8b922a4b318a1ef0da4a306edd703d6cb01efaf7db1439d22991c0db90bb30aa70983038101e701a5694d372321150f0b07050301130dc60102019b00370101000100
      (by decide) ⟨803, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1459,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block83 (.nil))
      33 2705 0x108902000bd12aa50986208de0a3fbd513a1ecfbfdb308e0ebdba1dd06b5f9d3ff9102f5cec98b9f01e095c5b9f975b5f9dba735afe5efa9208389f5ff0ad6adfcd509acbc9fe908b9d4de85038ee9b5a302e8c6f4d701efa5d395019ac2fb934fe1f18724a0edc915e0c1df0bb2c78106c78de1038de4e90184cca377efd768fbf322fed122a4b314ff9709c5b90699bb0397930194000601bf01951ef5230bd106001a01bf018801000511b4018102000bd52aa909862098e5b8a1e913a8bceec7bf08e3ed8fac9106b894a4ed9502f6cf858edb01e0e2cfef9d75dea9eb8335c293828d208e8bb4bb0ada83e6e909afd7d4cd08bcc8d5d9038ff2c6ef02e9c2f1f301eff7f7a9019af88c9f4ffda7e324ada9ad15e7ff9b0bb6bcc506c9aea5038eedcd0184f9ef7898f3699fff238ad522a4b31586b309c8dd0699bb03989f0193000601c001a91ef5230bd506001901c0011080010204000801c001db2aaf098620a9ad96db8713b2b4dab6d108e8af9dbbdf06bbbc9e929b02f88fdf93f501e1d69fbf93769af282cd35ddd6dea3209ecdd2950adfc4c68709b4c0e3e308c0f6c9970391c0a1a102eafceddd01f0f3adc7019bc7e5f150a6b9ed24c0838315f39bb50bbcaceb06ccdf8b0390bae30185bea178d6dd69d691239cdb22a4b315919d09cdd30699bb0399f1018f000501bc013ac71ef5230bdb07001a01bc01f50101000001070081000be72abb098620cabcd3cdc313c6a4b294f508f1b3b9dafb06c28c90dca702fb91939ea901e3bdbedeff779482b1e13694de96cf20bfd28dc90aeac684c309be93828f08c9d2b0930394dbd68502edf0e5b101f2ea9a836eb0a38d4996c7bd24e5b6af13fac2850aba8a9b05a0e39979000501b90186c7856ac2b523c0e722a4b315a6f109d7bf0699bb039d9518000601b901831ef5220be706001a01b901df01000601b901f32ac7098620ebcc90bfff13da9489f39908fab7d5fa9706c8dc83a6b302fe92c7a8dd01e5a4ddfeeb788d92e0f536cbe5cefb20e0d6c8fd0af5c7c2ff09c7e5a0bb08d2ae978f0397f78ae902f0e4dd8501f4e186bf56000501b90149e0f981258ae9db148ee6e90ac4dab705a68f8d14000501b90187cfe96baed923e4f322a4b315bcc509e1ab0699bb03a0b918000601b901bf1ef5220bf306001a01b901cb01000501b9010bfb2acf09862181d6b98ca713e7b3ef87b10980babe8eff06cd91a582bb038093bfafd501e6bef2e9b378ddf380ad36f0bff4c320f6d9c5f50afcf397a709ce9c8a8308d89686b7039a89ae8102f2dcd7bd01f685cee757000601b30192c4d925a3e1a3149caa810acbe59f05a9d78513000501b30188ab816bf6f123fcfb22a4b315cafd09e7f30699bb03a2d118000501b3013be71ef5220bfb07001a01b301bd0100050ebe010c872adb098613fba3c6e5d50989bedaae9b06d3e197ccc7038394f3ba8901e8a692899f79d783afc137a7c7acef2197de81a90b87f4d5e309d7eea8af08e0f1edb3039da4e2e502f5d0cf9101f7fcbba351000501b6014adcf69d25c994cf14b0cee50ad6b5bb05af82f9140005049f0189b3e56ce39524a18722a4b315e0d109f1df0699bb03a5f518000601b601a31ef5210c8706001a01b601a901000502e901a102000c8d2ae1098614859bb2d4e7098e80e8bde906d78990f1cd0384d5cdbfa301e999e1d9957a93cbc78b37c38b898521a8a09f830b8db5b58109dcd7b7c508e59fe0f1039ef2bd9702f78acafb01f8f7f1c154000601b301828eff25dbeea514bae1970adbddc905b1d8f302f68df10189f89775bac524b38d22a4b315ebbb27000701b301a7c702000601b301c11ef5210c8d06001a01b301a00100060aa201912ae50986148beba59ef30991829cc89d06d9a3e1dfd10385d689c2df01e9e6ec8eb97abbfbd6e737d5b89be921b3a1ddbf0b918b9f9509dff2eca908e893d8c5039ffbcee302f886c89701f9ca95d550000601b6019af4eb25e8aa8914c1c2e30adfa2fd05b3bcef02f789c5018aa5e375bac524bf9122a4b315f2d727000701b601a8d301d8b371ad3cd51ef5210c910e001a01b60199010100000f9102000c972aeb09861495e3918e850995c4aad7eb06dccbdb84d7038796e3c7f901eadabbdeaf7af8c3eeb137f0fbf7ff21c3e3fb990b96cbfeb309e4dbfbbf08ecc1cc8303a1c9a99502f9c0c48101fac5cbf35a000601b601c08dcd25fb83df14cbd5950ae4cb8b05b692e913000501b6018aea9575bac524d19722a4b315fdc10f000701b601aaa502000501b6013cf31ef5210c9707001a01b60190010200000f8502000c9f2af3098614a382f6a29d099bc792ecd306e180fce0df038997dbcef101ebf4d0c8f77bc9a48de93895d69dc721d9e6f8910b9df7d2db09eb92e58708f2a9bbab03a3dbccad02fbb8beb901fbea949b5a000501b6014bf1d9a52693fba714d998ad0aebd5f305b9dae114000601b601c5ad75bac524e99f22a4b3168bf90e000701b601acbd02000601b6019b1ef5210c9f06001901b6010f8402000504cd01ff02000ca32af7098614a9d2e8eca9099ec8c6f78706e39bcdcee3038a9897d2ad01ecc1dafe9b7bf1d49dc538a883b0ab21e4e8b6cd0ba1cdbcef09eeae99eb08f59db2ff03a4e4ddf902fcb4bbd501fcbcb8af54000601c9018abf9126a0b78b14dff9f90aef9ba705bbbedd13000501c9018bf2f975bac524f5a322a4b31693950f000701c901adc902000601c901af1ef5210ca306001a01c901fe01020000090e01018f01290605080d0a11000801ce01f302000cab2aff098614b6f2ce80c109a4cbaf8bef06e7d0efaaeb038c998fd9a501eddbefe8e37cc2b4bcfd38ccddd5f321faebb3c50ba8f9919709f4e583b308fb85a2a703a6f7819102feacb68d01fde180d754000601ce01bc8ae926b9aed314edbd910af6a68f05bf86d513000601ce01ce9175bac5258dab22a4b316a1cd0e000701ce01afe102000601ce01d71ef5210cab06001a01ce01f20102000010020f0102160218061119090f1305191016000704a4010eed02000caf2b83098614bdc2c0cacd09a7cce396a306e9ebc098ef038d99cbdce101eea8fa9e877ceae4ccd938df8ae8d72285ecf2810baccefbab09f880b89708fdf999fb03a88092dd02ffa8b3a901feb3a4eb55000501b6014cd4f0d526c5eab714f49edd0af9ebc305c0ead114000501b6018cfbdd75bac52599af22a4b316a8e90f000701b601b0ed02000501b6013deb1ef5210caf07001a01b601ec010200000ed902000cbd2b91098614d4da91cdf709b291d9bad906f1c8db99fd0390db9de8f301f0b6ded8c57df88d83db399fa8eab522acb28cd30bb9bbaef10a83a0b0f509888efce103abe090a70382daa9cb0280d3a3b15a000601b301abd58f26f1bbd5158bf4a70b869eb905c788c313000601b3019ba775bac525c3bd22a4b316c28b0e000701b301b4d702000601b301b11ef5210cbd06001a01b301d801020000000cc12b95098614dbaa84988309b5938dc58d06f3e3ac88810391dbd9ecaf01f183e98de97ea0bd93b739b1d5fd9922b7b3cb8f0bbd9199850a86bbe5d9098b82f4b503ace9a1f30383d6a6e70281a5c7c50197b4baf94dc4bafb26fdf7b91592d5f30b89e3ed05c8ecbf02e0afcf018ec8f375bac525cfc122a4b316c9a70da4a306edd703b5e301efaf7db13ec51ef5210cc10bb30aa70983038101e701a5694d372321150f0b07050301130ed3010101b600410101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1459,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xeef020202051829060160060b0501240c190110050eed020300000edb1d00050601d50100051a01cd02082702131a01010d270411010c050200000ecb1500050601c50100050601bd0100050601bb0100050601b30100050601a701000506018d010005060187020100000e810700050601ff0100050601e50100052001e102060201010230140672040101210f0117010112050200000ddf1b00050601d3020100000dc702010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1459,2,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block85 (.nil))
      34 146 0x10ad0200050601990100051f01970232080218111e0d0c180f030102040e05109502030000108f1a000506018b0201000010830700050601f70100050601e10100050601cd0100050601bf0100050601ab0100050601a101000506019b010005060193010005060187020100000f81020100000ef502130f010c0d0c0c302907041103010e050ef302032200430101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1459,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xeef0272060721501503020b02020501020e050eed020300000edb1b00050601d50100052001cd02151d140423020407180e070309030104060212050200000ecb1b00050601c50100050601bd0100050601bb0100050601b30100050601a701000506018f010005060187020100000e830700050601ff0100050601e50100051c01e102010202013c68080e1d19030e06020e050200000ddf020100000dd5020119300b010503012b13050302040e050dd3020300000dc702013800430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block87 (.nil))
      34 194 0x10af02000506019b01000525019702130103031817011f080701170217010d040106011405109502030000108f20000506018b0201000010830700053c01f90204021b0d030503187137110204020e050ff71400051d01e3021f0b0618180612182901030201080807010112050fe1020300000fcd1e00050601bf0100050601ab0100050601a301000506019d010005060193010005060187020100000f81020100000ef5020c060432120717012904120504010e050ef302032200430101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1453,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2545 0xed302000cc92b97098614ddcf9cb4c509b698afe9ab06f4c589bc970392888ff8b901f19ebce1ef7eaeb89af139b882a3bf22bb9afbd90bbeb3d3f30a87ca86ff0990eae3dd03ad98d7d50385cea19f0281c281b355000501b3014df686d327829f9f15a0998b0b90eed505c9bb1300061193018ed8d574fcdb25e7c92292ad16d7df0f000701b301b7fb02000501b3013eed2287210cc907001a01b301d2010006068001cd2b9b098614e49bd0d5b909b9989983f706f6dec5c79303938888abfd01f1eb9ecdcb7ed6d38a9539caa5e1db22c696d49d0bc287c6df0a8ae3e39b0993dedbb103aea1a1890386ca9ebb028293fa9f50000601e1018eecbf278ed4bb15a6fad70b94b48905cb9ead13000601e101868974fcdb25f3cd2292ad16defb0e000701e101b98702000601e101812287210ccd06001a01e101cd01010000052e1a050a020202031810080c0d0e00000023011803151401031003020101012e051501122a000a08de010cd32ba1098614ee8e9f86e709bdd7f6ebe906fa84dfd7cd0394c7fcf9a301f2deb1af957f92fbb18b39e5daff8522d6d099830bc7c5b3810a8fcaadc509988cceef03afee8f970388849aa502838eefc151000601b601b485a127a1a4a515b18d890b99dc9705cdf2f313000601b601ca9774fcdb2685d32292ad16e9e50e000701b601bad902000601b6019f2287210cd306001a01b601c501000505c801c302000cd52ba3098614f1b4b997a109bf97ebb98f06fb91bddd8b039587f9938501f384e2a5837fa788e8dd39eeecde9322dc8e85a50bc9afacb70a91979bd30999c6cad903b0b2b3f10388c298f30283b7ebf754000601b601c0b89727a7bef315b4bdef0b9bbef105cee4b513000501b6018fe0f174fcdb268bd52292ad16edb30f000701b601bb9f02000601b601a92287210cd506001a01b601c201000505c301bb02000cdb2ba9098614fba787c8cf09c3d7c9a18106feb7d7edc50396c7ede0ab01f3f7f586cd7fe3b18fd33a8aa1fbbd22ecc7ca8b0bceed98d90a95fde5fd099df4be9703b1ffa1ff0389fc94dd0284b2e19954000501ae014ee5d0f927ba8edd15bed0a10ba0e6ff05d1b8fb14000501ae0190a4ff74fcdb269ddb2292ad16f89d0f000701ae01bcf102000601ae01c72287210cdb06001a01ae01ba01000508c5010ce52bb3098609cb9790a3bf0783f7ae88fb039987dae19501f5b7e9d3f30180c7f4a5ed3ab7fad7832387fce7b50bd7fef7e70a9dfe8cc309a596a9a903b4d4d9c1038cb28de30285ffcfa74c000501ae014fa3cfc727d993e315cfc49f0ba9d4c105d5f0c514000501ae019196c174fcdb26bbe52292ad178aa30f000701ae01bfcf02000501ae013ff92287200ce507001a01ae01ad01000504bf010cf92bc7098609da969ea8bb078ef6dabfe7039e87b4e2e901f8b7d2eebf018290fad2a13b93ac8e8f23bee7a2890beaa2b6830aadfed9cf09b3d9ffcd03b9ffc8c503919dffef028999abc34c000601b1019fcce328979def15f1ac9b0bbbafc505dedfd913000501b10192f9c574fcdb26f7f92292ad17aeaf0f000701b101c58b02000601b101dd2287200cf906001a01b10195010100000e8f02000cff2bcd098609ded5fc90ad07929cf4d0a1039fc7a9b08f01f9aae5d0890182cda2f9973baee1abb923cfa0e6ef0befe0a2a50ab2e5a3f909b887f38b03bbccb6d30392d7fbd9028a94a0e555000601e001c4e5c528a9edd915fbbecd0bc0d7d305e1b49f13000601e001bdd3759dfd2789ff2292ad17b9990e000701e001c6dd02000501e00140fb2287200cff07001a01e0018e010200000e07040518162a020201010101180e1e010101021400000070030401240c0c1a0a18180a0a020201102e000a0ab6010d832bd1098609e1d5e5aaf90794b6b0db9d03a0c7a1e3d301f9f7c7bbe50182f5bde8bb3bc184e9d523da9cbfb30bf3b495910ab5ff809509bafbeadf03bcd580870393d3f8f5028ae699d14c000601ae01ddcbb128b6a2f51682a0990bc49d8705e39712000603ff0193eb8775c2892796832292ad17c0b50f000701ae01c7e902000601ae018f2287200d8306001a01ae018901000603ff01852bd3098609e395d9f89f0795c38ee0db03a1879dfdb501fa9df8b1d3018389cba08d3bca96c8e323dfdaabd50bf59e8ec70ab7cbeea309bcb5e6c903bd99a4e1039491f7c3028b8f96870196e4e1a750e9fea728bcbdc31685d0ff0bc5ffe105e488e564000501aa019481e175d48f279c852292ad17c4830f000701aa01c8af02000501aa0141992287200d8507001901aa010e87020005059901ed02000d9d2beb098607a2dbf7a2c303a786f0b2cd01fdeac3b7fb0184faecbbe53cb7ebbe8b24a1c0beed0c8b95bfcf0acae697cb09cdedb4c103c3ccdd990399f9e6eb028efaeb8f7b94f6c14d000501a701dad8b903000901a701a9bd9703000601a701929977acd727e49d2292ad17efab0e000701a701cef702000601a7019122871f0d9d06001a01a701ec01000506a9010da12bef098607a4f5b3adbf03a886e8e69101feb7a5a3d70185a387ab893cca8efca724acbc97b10c8ee9b2bb0acdfff3e709d0e1ac9503c4d5a6cd039af5e487028fcce3fb7bba96954a000501a701e6b2ed03000a01a7018ba302000601a701bfcd77d0e327f0a12292ad17f6c70e000801a7018301000601a701a522871f0da106001a01a701e701000601a701a32bf1098607a68291b2fd03a8c6e4fff301feddd699c50185b794e2db3cd3a0dbb524b1fa83d30c90d3abf10acfcce1f509d29ba7ff03c599cba7039bb3e2d5028ff5e0b17bcce5ff46af82df26eca08751000901a101abf2a903000501a10196d6a777e2e927f6a32292ad17fa950f000701a101d0c902000601a101af22871f0da306001a01a101e501010000000dad2bfb098603ab86d280dd02809dcae6eb01869bd7f8f53d80f9b6fb24cdafa0fd0c99e58aff0ad7cd88bb09d9bd939103c7ef82e9039de9dbdb0291c2cebf7ca9f5914a0005019e0189c289030009019e01aff5c7030005019e0197c7e978bd872894ad2292ad188c9b0f0007019e01d3a7020005019e0142e122871e0dad07001a019e01db010100000dcf02000db92c870986028283f0a9ff018794a8c6e13db7e3f1cf24eea2aac90ca4e0e3c30ae19a9d8f09e298fa8d03cb88df8503a0ddd3af0293b8b9837d99d48d470005019c01acd1a5030009019c01b4dfeb030006019c01d08579a9ab28b8b92292ad18a1ef0e0007019c01d6cb020006019c019d22871d0db906001a019c01ce01020000010700810dcd02000dbb2c8909860187a8b5feb33dc0f5d0dd24f3e096eb0ca6cadcf90ae2e78b9d09e3d2f5f703cbcd83df03a19bd1fd01faaa97cb7daca3f746af82df27b2bebf1398baf70a86dbe905b5c6f102def6910198e6df79bbb128bebb2292ad18a5bd0da4a306ea8903d79101eeb17cef43a722871c0dbb0bad0aa70983038101e701a5694d372321150f0b07050301130dcc0102019f00370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1453,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block89 (.nil))
      31 2223 0xfd702000bf32ac1098620daa7b491e113cfe4b8f18708f5dc99edc906c5a1bdd0ad02fcc9b3a4c301e4ac8595f577cdf6c2ab36af87a9e520cfb7cca30aefe7eee109c2e188a508d2ae978f0396a0adb702f0e4dd8501f3e09ba15b000501d10149e0f98124f7a785148ee6e90ac4dab705a3aa9314000601d10188b76baed923e4f32292ad15bcc509e1ab0699bb03a0b917000601d101bf1ef5220bf306001a01d101d6010200000b021b15019003141c060607060c13000801d201c902000bfb2ac9098620f0a68cffb913dcfda1b2ef08fbdbeca2e106c9d4b5e6a502fec9a48bcb01e5c5c8edad789eaca0f336d3cea69d20e5aefdab0af78fd4b909c994c0dd08d89686b70398b1c09f02f2dcd7bd01f5848cf95a000601d20192c4d9259091bd149caa810acbe59f05a6f09b13000503880187e39f6bf6f123fcfb2292ad15cafd09e7f30699bb03a2d118000501d2013be71ef5220bfb07001a01d201c8010200000518171f0b04023a06020210000b0ec4010fb502000c872ad509862191a492a3fd13f0e2be95cb0984dba7f2c506d0a0ea87990381c98da69701e7abeeb0c17996fceedf378ab8e0f12186a286f70b828bacfd09d2e1d5b108e0f1edb3039bcb9cbb02f5d0cf9101f6f9f7bd5b000501b6014adcf69d25b5b19114b0cee50ad6b5bb05ac99a702f4d4b30188ebbb74fcdb24a1872292ad15e0d128000701b601a5f501d8b371ad3ca31ef5220c870e001a01b601b401000501b601ab02000c8d2adb098613fad58cc6f909899b85dab706d3c78497d303838981f3bd01e89f81928b79d3a595d537a5edfe9b2196dbcbdd0b87c9999f09d7c89fdb08e59fe0f1039d988ac902f78acafb01f7f4ecdf54000601b601828eff25c880fb14bae1970adbddc905aeeded13000601b601afc974fcdb24b38d2292ad15ebbb0e000701b601a7c702000601b601c11ef5210c8d06001a01b601aa010005049f01a502000c912adf09861481a1c0e7ed098c9aeef58306d5e0c0a2cf038488faa78101e8ebe2fde779fbc084f937b891bcb721a1d7a4a10b8b9d8c8b09dae1fbf708e893d8c5039ea0d3fd02f886c89701f8c6e5cb54000601b3019af4eb25d4b69714c1c2e30adfa2fd05b0d0f113000501b30189dcfd74fcdb24bf912292ad15f2d70f000701b301a8d302000601b301d51ef5210c9106001a01b301a401000605d501972ae50986148b948f999b0990daccdcf506d986dab3890385c8eef4a701e9def5dfb17ab7e8abef37d3c6d9e121b290e9870b90daf8ad09dfc8c6a108ecc1cc83039fedc28b02f9c0c48101f9c1daed50000601b601c08dcd25e7868114cbd5950ae4cb8b05b3a5b713000601b601a18b74fcdb24d1972292ad15fdc10e000701b601aaa502000501b6013cf31ef5210c9707001a01b6019b010100000f8f02000c9f2aed09861498acf7db830996da9f928d06ddb9d2c9810387c8dfdbaf01eaf8b9b6e97b889e8ab737f88dd69921c8889a8f0b9882de8509e5fbfed908f2a9bbab03a1fed4f302fbb8beb901fae5ccc55a000501b6014bf1d9a525fff0b914d998ad0aebd5f305b6ebbf14000501b6018afbf374fcdb24e99f2292ad168bf90f000701b601acbd02000601b6019b1ef5210c9f06001a01b6018e010200000f8902000ca32af10986149ef9abfbf70999da88acd906dfd38ed3fd0388c8d88ef301ebc59ba2c57bb0b8f9db388ab194b521d383f2d30b9bd6d0f109e995daf508f59db2ff03a3879ea702fcb4bbd501fbb7c5b15a000601b6018abf91268ca5d514dff9f90aef9ba705b8cec313000501b6018ba9a774fcdb24f5a32292ad1693950f000701b601adc902000601b601af1ef5210ca306001901b6010f88010200000efd02000cab2af9098614ac9294bddf099fd9dae1f106e48686e9f5038ac8c8f5fb01ecdedef9fd7c80eed8a338aef890ed21e8fba3db0ba2feb6c909efc993ad08fb85a2a703a598b18f02feacb68d01fcdbb7895b000601b301bc8ae926a5908d14edbd910af6a68f05bc94cb13000601b301848f74fcdb258dab2292ad16a1cd0e000701b301afe102000601b301d71ef5210cab06001a01b301fc01020000000caf2afd098614b2dec8ded309a2d9c3fcbd06e69fc2f4f1038bc8c1a9bf01edabc0e5d97ca989c7c738c19bcf8921f3f6fc9f0ba6d2a9b509f2e2efc908fdf999fb03a6a0fac302ffa8b3a901fdadaff557000501b3014cd4f0d526b1c5a914f49edd0af9ebc305bdf7cf14000501b3018cb1c374fcdb2599af2292ad16a8e90f000701b301b0ed02000501b3013deb1ef5210caf07001a01b301f701000601b301bd2b8b098614c9e9ffd1e909ad98f499c706edf8d59ba3038f88a6dded01efb8979edb7db5e7cd85398197e8eb229aa7f28d0bb3b7fbaf09fdfcf2ab09888efce103a9fefbb90382daa9cb01ffcc96ef50000601b301abd58f26dcffcb158bf4a70b869eb905c4929d13000601b301d0b974fcdb25c3bd2292ad16c28b0e000701b301b4d702000601b301b11ef5210cbd06001a01b301e30100050396010cc12b8f098614d0b6b3f2dd09b098ddb49306f09291a69f0390889f91b101f084f98ab77dde82bca93993bba78722a5a3cad10bb78bee9b0a8196cec7098b82f4b503ab87c4ed0383d6a6e702809e8fdb51000601e301c4bafb26e9b4e71592d5f30b89e3ed05c5f5a113000501e3018dfded74fcdb25cfc12292ad16c9a70f000701e301b5e302000601e301c52287210cc106001a01e301dd01010000020402020101022c05771301050b20110704010114000000140d081315141d02300a090203010e2c000a01ba010cc72b95098614daa982a48b09b4d8bb9c8506f3b8abb6d90391c893ded701f0f88bec817e9aaae39f39aef0c4b122b5dd8fb70bbcc9dabd0a85fd98f1098fb0e7f303acd4b2fb038590a2d102819984fd0196e4e1a74de9d3dd26fc84d1159ce8a50b8f8bfb05c8c9e702def691018ec1fb74fcdb25e1c72292ad16d4910da4a306ea8903b7b501eeb17cef3ee32287210cc70bad0aa70983038101e701a5694d372321150f0b07050301130ed5010101b000350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1453,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xee50200050601df0100052001d7021605120717011316071818020f0302011200082601d50100050601cf0100052001c70210050807390f120102011a11070a020b0101121500053a01c50100050601bd0100050601af01000506019701000506018f020100000e8b0218012c0418070d01010101141c0904050102030114050200000e892300050601ed0100050601e90100050601e70100050601dd0100050601cf020100000dcd02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1453,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block91 (.nil))
      36 220 0x10bb0200050601a70100052301a30206020101010101301206303a0c020c022219120510a11800051f019b0100051f019702070716320f0207271408020102010e05109502030000108f0201000010832000052001ed020507010201015c0301183c08020108590d0c12050200000fd91b00053e01cb02131f18180e010205021602210206070110050fc91600051d01b702110403182b0e0204020402150b0a0601180112050fb5020300000fad1e00050601a701000506019d010005060191020100000f8b0700050601ff020100000ef902010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1453,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xee50200050601df0100051a01d70204150d0e101904320109040c0c0f00052401d50100050601cf0100051e01c70202011811060104720e05370510010102101300053801c50100050601bd0100050601af010005060197010005060191020100000e8b020809063d1d0302011915010101090706010212050200000e892100050601ed0100050601e90100050601e70100050601dd0100050601d1020100000dcf020a02122b0c0c08010201410303020e050dcd02031c00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1453,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block93 (.nil))
      36 206 0x10bb0200050601a70100051d01a3020a06051f140a292a160702010c0510a11200051f019b0100051f0197024b160a0e010117190102080b03010e05109502030000108f0201000010832000051c01ed0212030502302504052108080109100e050200000fd91700053a01cb02025815033802020d02060a050fc91000051f01b7022d0318180a1f020201010118110301030211020414050fb5020300000fad2000050601a701000506019d010005060191020100000f8b0700050601ff020100000ef902010900450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block90 (.cons rankEight1155Head1319component_01Block92 (.cons rankEight1155Head1319component_01Block94 (.nil))))
      23 1748 0x10d302240517012d020129060802070105010210050216000705a001d30201010101191206740a100101181d0c081005021500062d0107040117020917040c77012d03070e0410000000080d01022e0115043a0b0101010c09022400120ccc01b32a8109861faab1eda4a112e69df4e2c708c5df86c48906a289fca0ed02eccaacec8301dadfe7dab572cac8cdeb348acfc6a51f9ffcc3e30ab5a9c1a1098fc5c4e508a3ef9ccf03859796f702e1a589c501e9c18de10197b4baf94deb84cb23b0d3c5159d98c30b8fa59d06b699e3038495e50181b1f775bac566ed9922a4b32292ad14c98509aceb0699bb038ef9018f000501bf0138ff1ef5230bb307001a01bf01d10101000010b902000bbf2a8d09861fcbaff2c8e512fa8391c5a308cedec293ed06a8d6b0c1e102efca9686cf01dcc68d9dc973c3999bd734c1ba80f91fc0efcdaf0ac0a599e5099992d9b908accb83cb0388b0f39302e499819901ebb6f8a50198d3ee9d4ebcfdb723d5f39915b3c58f0b9affd106bcfbaf0387aeb90182ba9376b69967d9bd22c8bf2292ad14ded909b6d70699bb03929d0199000601bf01bb1ef5230bbf06001a01bf01b8010005039401a502000bc92a9709861fe6eea1d1f3138ac29497c508d69e8996ab06ae9686dd9702f28a8387b901de8681eaef74a7dcb1f134ef92dcbf1fdca4ead90ac9b6f8f309a192ffff08b3eceedd038b86aad502e6cefa9f01ed83e6b30199d8d8fb4f81a29123f4f89f15c694f90ba4e0a706c2ccd9038a82ff0183abd5779d9f68b3db22e6c92292ad14f0df09bef10699bb0394fb0193000601d501ed1ef5230bc906001a01d501a4010200000d032d0f0979100a1602130104010e140008039201a102000bcb2a9909861fecadf7eda9138de8aea7ff08d7ddfde3d106afa2e4e2d502f2c9ffa19b01deacb2e0dd74bbe9e9c334f8a4bbcd1fe1e2d6fb0acba0f2a909a2dfee8d08b5a6eac7038bcacfaf02e78cf8ed01edace2e90199f3a1c14f8ef6a323fb92ed15c9f1db0ba6da8506c3dcfb038ac78d0183c2af77b1ed68c5e122eccb2292ad14f4ad09c0c30699bb0395c10193000501bf0139f71ef5230bcb07001a01bf01a00100050392019902000bcf2a9d09861ff7ada4a4951394b4e2c8f308dadde6fe9d06b1bca0edd102f3c9f7d4df01def994ccb974e484d8e7358ac7f9e91fecdeafbf0acef4e59509a5f9caa908b89ae29b038cd398e302e888f68901edfedbd5019aa8b2cd4faa9ec72487c88915d1ab9f0baacdc106c5fdbf038bcfa90183efe377db8968e9ed22f8cf2292ad14fbc909c3e70699bb0396cd0193000601d3018b1ef5230bcf06001a01d30198010200001108040d0804130f3e0e0a190c12000704e401109502000bd12a9f09861ffcecfabfcb1397dafcd9ad08dc9ddbcbc306b2c8fef38f02f489f3eec101df9fc5c2a774f89290b93593d9d8f71ff29c9be10ad0dedecb09a7c6b8b708b9d4de85038d97bdbd02e8c6f4d701eea7d88b019ac2fb934fb7f2d9248de2d715d588810bacc79f06c78de1038c93b7018486bd77efd768fbf322fed12292ad14ff9709c5b90699bb0397930194000601bf01951ef5230bd106001a01bf019401020000108d02000bd52aa309862087eca6f6b7139ea7b0faa108df9dc4e68f06b4e2bafe8b02f589eca28501dfeca7ae8375a0acffdd35a5fd97931ffd97f4a50ad4b2d1b709aae094d308bcc8d5d9038ea086f102e9c2f1f301eef9d0f7019af88c9f4fd39afd249a97f315dcc1c50bb0badb06c9aea5038d9bd30184b3f17898f3699fff238ad52292ad1586b309c8dd0699bb03989f0199000601b801a91ef5230bd506001a01b8018c01020000000bdb2aa909862098aba9c8d913a899ffabcf08e3dda2ce8106b888d58ec502f6c9e0efab01e0dfba8fcd75dcd5a6d335c1b2b4bd208dd1b98b0ad9f0bdd909afc6defd08c0f6c997038fecf4ff02eafceddd01eff4c6996d86b79748cc95f924ace7dd13e69da10aafb9ff0598d7fb75000501ed0184f7ff69d691239cdb2292ad15919d09cdd30699bb0399f118000501ed013ac71ef5220bdb07001901ed011081010100001104031d3c020202011e190c030101011000000004100503090c3f0702181806060403040101122d000701c401010700810000000be72ab5098620b9a9aeed9d13bbff9c8eab08ecdcde9de506bed589afb902f9c9ca89f701e2c5dfd2e176d5a5f4bf35f89cef9120aec4c2d70ae4ec969d09b993f3d108c9d2b093039386d19b02edf0e5b101f1eab0dd0196e4e1a74996c7bd24d287b113fac2850aba8a9b059e818702def6910186809b6ac2b523c0e72292ad15a6f109d7bf0699bb039d9501d8b371ad3b831ef5220be70bad0aa70983038101e701a5694d372321150f0b07050301130feb010101bd00250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1319component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1451,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2557 0x20115330908010301010a25010d010901021200000001180b0a040303121601330a0b020e25000501010601b9010000000cc92b95098614d9fbd88cd309b4c3edeebd06f3a99daef10391c1a4cfbf01f0f3fcafd97e9896bdc739adf2f98922b591e29f0bbcb0cbb50a85e799c90990eae3dd03accd88c30385cea19f028194d1f554000501ba014df686d326fbafa915a0998b0b90eed505c8bdcf14000601ba01bfc374e88d25e7c9228cab16d7df0e000701ba01b7fb02000501ba013eed2281210cc907001a01ba01d501010000010700810ed102000ccd2b99098614e0c6f7cabf09b7c393b99106f5c2a7ee950392c186bddb01f1c0d0d89d7ec0aaa28339c0939b8d22c08bc3bb0bc083ebe90a8980adcd0993dedbb103add5b9ef0386ca9ebb0281e6bca95e000601b6018eecbf2787e2ad15a6fad70b94b48905caa0ab13000501b6018eecef74e88d25f3cd228cab16defb0f000701b601b98702000601b601812281210ccd06001a01b601d00100050a8c01c902000cd32b9f098614eab7e6e7a109bc828be98f06f8e7f7cd8b039480d9a38501f2b3cf95837efcc7f8dd39dbc3ce9322d0c295a50bc5c0dcb70a8de68bd309988cceef03afa283f10388849aa50282e19bf754000601e501b485a1279aaef315b18d890b99dc9705ccf4b513000601e501b0f174e88d2685d3228cab16e9e50e000701e501bad902000601e5019f2281210cd306001a01e501c8010200003a0704023d0c1201030124040603071210000000110b03020101091c081c15020118181003030102142e000a11ae010cd52ba1098614edddb6c69709bdc1deceb906f9f4bcecdd0394c0ca9a9301f2d9f9a9a57f90d1eafb39e4d3df9522d5ff85f30bc7aaacd10a8fb2d5d50999c6cad903afe69cc70388c298f302838a919151000601b301c0b89727a0c8b515b4bdef0b9bbef105cde5e313000501b3018fc7c774e88d268bd5228cab16edb30f000701b301bb9f02000601b301a92281210cd506001a01b301c501000601b301db2ba7098614f7cea5e2f909c280d6feb706fd9a8ccbd30396809cffbd01f3ccf7e68b7fccefc1d53a8084929b22e6b5d7dd0bcce79d9f0a9498b3db099df4be9703b1b2e6c90389fc94dd028484f0df50000501ae014ee5d0f927b394fb15bed0a10ba0e6ff05d0b9ed14000601ae018bc974e88d269ddb228cab16f89d0e000701ae01bcf102000601ae01c72281210cdb06001a01ae01bd0100050c8b010ce52bb1098609c9bef4f9890782d8e6e9ed0398bfd1d38301f58ccacbb50180b1a0fceb3aadd4e7a52381e68ae30bd5f7aea10a9c97a5e509a596a9a903b487e1f7038cb28de30285d1bae14c000501b1014fa3cfc727d294c515cfc49f0ba9d4c105d4f0d314000501b10190fcf774e88d26bbe5228cab178aa30f000701b101bfcf02000501b1013ff92281200ce507001a01b101b101000502df019902000cf92bc5098609d8bbb0eead078dd69ba6a1039dbebafa8f01f88bf096890181fa83f3973b88f691b923b8c6f0ef0be897d0a50aac9589f909b3d9ffcd03b9b1d8d303919dffef0288eacee54f000601ae019fcce3289093d915f1ac9b0bbbafc505ddde9f13000501ae0192dfd374e88d26f7f9228cab17aeaf0f000701ae01c58b02000601ae01dd2281200cf906001a01ae01980100050490010cff2bcb098609dcfaa99eab0790fbeb8597039efe8ddfb901f8feeed2ef0182b6a1c9f13ba4a6c4bf23c8fdc2d90bedd4c0f30ab0fae7ff09b887f38b03bafea2d50392d7fbd90289e5aeb34c000601b101c4e5c528a2e09f15fbbecd0bc0d7d305e0b2a913000601b101a3d5759dfd2789ff228cab17b9990e000701b101c6dd02000501b10140fb2281200cff07001a01b10191010100000e8d02000d832bcf098609dff9cee8ff079394f5c4bb039ffdefcdd501f9cbc2fbb30182deb5aead3bb6c6e6c323d3f7a3f50bf1a7e1a70ab493fc8309bafbeadf03bc86d4810393d3f8f5028ab798e755000601b101ddcbb128af93a31682a0990bc49d8705e2958513000601b101d18175c289279683228cab17c0b50e000701b101c7e902000601b1018f2281200d8306001a01b1018c010200000e8b02000d852bd1098609e1b9a1cea90794a1bae48d03a0bde0c4e301f9f1ed8fd50182f2bfa0cb3bbfd6f7c523d9b494c30bf391b1c10ab5e0c68509bcb5e6c903bccaecd7039491f7c3028ae08e810196ca98e150e9fea728b5ace51685d0ff0bc5ffe105e386b36e000501a70193e7d775d48f279c85228cab17c4830f000701a701c8af02000501a70141992281200d8507001901a7010e8a02000603fb019d2be9098607a1b7f9dfe503a6bcabda8b01fdbde782ed0184e3b5fbb33cad98c3dd249b8edbeb0c8984f3f90ac8f7be9d09cdedb4c103c2fd94df0399f9e6eb028ecb8cb97aff9cf749000501aa01d3efbf03000901aa01a9bd9703000501aa0195f7df77acd727e49d228cab17efab0f000701aa01cef702000601aa019122811f0d9d06001a01aa01ef010100000deb02000da12bed098607a3d1849f8903a7bc8dc8a701fe8abbabb101858bc9dfef3cbfb8e5e124a688bd870c8cd894ad0acc90d2a109d0e1ac9503c485c68b039af5e487028f9cf6ed7ba4b68353000501aa01dfc7eb03000a01aa018ba302000601aa01a58b77d0e327f0a1228cab17f6c70e000801aa018301000601aa01a522811f0da106001a01aa01ea010200000de902000da32bef098607a4ddc9bedb03a7fbfebfb501feb0e5bfd301859fd3d28d3cc8c8f6e324abc5add50c8ec1e4c70acddd9ca309d29ba7ff03c4c9dee1039bb3e2d5028fc5ec877bb782c946a2cfe926e5b4815b000901a101abf2a903000501a10196bbe177e2e927f6a3228cab17fa950f000701a101d0c902000601a101af22811f0da306001a01a101e801020000000dad2bf9098603aabbb392fb01fff0b8a4fd018684858da33cf699cbed24c6f5e0db0c97d1f5c90ad5dc8ead09d9bd939103c79eda8f039de9dbdb029192b6897c9481a74a0005019b0182d0ef030009019b01aff5c7030005019b0197ad8f78bd872894ad228cab188c9b0f0007019b01d3a7020005019b0142e122811e0dad07001a019b01dd010006019b01b92c8509860281d6b59ec90186fcc0bad73dacfab1f924e7e384af0ca2cbd6e50adfa7cab909e298fa8d03cab7ee9303a0ddd3af029387f5a57d83cccb3d0005019b01a5d9f3030009019b01b4dfeb030006019b01b59379a9ab28b8b9228cab18a1ef0e0007019b01d6cb020006019b019d22811d0db906001a019b01d1010005019b010dbb2c8709860281fcdfb2eb018790caacf53db68ac2fb24ed9ff4fd0ca4b5a6ff0ae0f494bb09e3d2f5f703cafc86e903a19bd1fd01faaa97cb7d96999146a2cfe927abc68913958a910a84f98f05b5c6f102deb8a70198cbe979bbb128bebb228cab18a5bd0da4a306e8ef03d79101ee877cd943a722811d0dbb0bab0aa70983038101e701a5694d372321150f0b07050301130dcf0101019800370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1451,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block96 (.nil))
      30 2403 0xbe72ab3098620b3cdcda2bb13b8c894e1bd08eb959589b306bdc2dca0bf02f98787839101e29deaced776c0b1e08935eedcb7a720a8ead4b10ae2f8f1bb09b7beeee708c9d2b0930392bfcfcd02edf0e5b101f1bfe2fb58000601c00196c7bd24cbcd8713fac2850aba8a9b059d8b8113000501c00185e8cd6ac2b523c0e7228cab15a6f109d7bf0699bb039d9518000601c001831ef5220be706001a01c001ef01010300070ac201db02000bf32abf098620d4c5ead7d713cca9f39b8108f49385e9af06c48dfbdeab02fc86accde501e483e7c8a377b8ed8dbd36a5bd9db320c9d7f8850aedf2d2d709c18aaaf308d2ae978f0395d8e3d102f0e4dd8501f3b5a2975a000501d40149e0f98124f0e693148ee6e90ac4dab705a2b39514000501d40186f0d16baed923e4f3228cab15bcc509e1ab0699bb03a0b918000601d401bf1ef5220bf306001a01d401da010005098201191816020e050518150209040705011010000805fe01cd02000bfb2ac7098620eac0d3d0bf13d9c0b296d908fa91d0fed706c8c090dcf302fe85f0aa9d01e59d9099ab788994d6b536c9fde1bb20dfcbbabd0af59993bf09c7bcd2fb08d89686b70397e9c6a902f2dcd7bd01f4d8f6ff5a000601bc0192c4d92589cc9b149caa810acbe59f05a5f8cd13000502f20187cba96bf6f123fcfb228cab15cafd09e7f30699bb03a2d101d8b371ad3be71ef5220bfb24001a01bc01cc01000501bc01b902000c872ad30986218bb8f185db13eda290d09d09838fc1ded306cf8bb09adf03818595f4f101e7838d92f77981d083e93780dec7c72180b8de910b8092f4db09d1888f8708e0f1edb3039b82daad02f5d0cf9101f6ceb69b5a000501b6014adcf69d25aee5a714b0cee50ad6b5bb05aba0e102f4d4b30188d3ad74e88d24a187228cab15e0d128000701b601a5f502000601b601a31ef5220c8706001a01b601b801000501b601af02000c8d2ad9098613f792ffecff0987ceba8ed106d2b0fff9d50382c4e8da9b01e7f68bcfdd79bdeddac3379c8efacd2190efaffb0b85cfe5a909d5eded8d08e59fe0f1039ccfa4af02f78acafb01f7c995e954000601b601828eff25c1b1ed14bae1970adbddc905adf4eb13000601b60197af74e88d24b38d228cab15ebbb0e000701b601a7c702000601b601c11ef5210c8d06001a01b601ae010005038601a902000c912add098613fdde9faaeb098acddfd9a506d4ca8ab8f90383c4cac8b701e8c2dff8a179e681beff37aeaf9cd1219be991970b89a385dd09d987819108e893d8c5039dd7d5db02f886c89701f89b809d54000601d0019af4eb25cde4f114c1c2e30adfa2fd05afd7c713000501d00189c4db74e88d24bf91228cab15f2d70f000701d001a8d302000601d001d51ef5210c9106001a01d001a8010200000202010408211b1104010119180c070401011218000708de010f9f02000c972ae309861487cf8ec7cd098f8cd889a306d7efda97ef0385849dade101e9b5deb5877aa29f95d937c9dfcfd721ac9fe3810b8edff6ab09ddecdf9708ecc1cc83039fa49fdd02f9c0c48101f995dfeb55000601b601c08dcd25e0b1b714cbd5950ae4cb8b05b2abd113000601b60188dd74e88d24d197228cab15fdc10e000701b601aaa502000501b6013cf31ef5210c9707001a01b6019e01000502f0019302000c9f2aeb09861494e5cdc3a509958ba39ecb06dca1ef96b7038783e18a9901eacf87868f7af2c6ded137eea093df21c293a5b90b9686b79309e49f879f08f2a9bbab03a1b582b502fbb8beb901fab9b4d354000501ba014bf1d9a525f997bf14d998ad0aebd5f305b5f18914000501ba018ae3b574e88d24e99f228cab168bf90f000701ba01acbd02000601ba019b1ef5210c9f06001a01ba019201020000010700810f8d02000ca32aef0986149bb0ed819109988ac8e99f06debaf9d5db038883c2f8b501eb9bdbaed37b9adac38d3880c0b5e321cd8d86d50b99d9d7c709e7b89ba308f59db2ff03a2bdb3e102fcb4bbd501fb8b9f875e000601b6018abf912685cac314dff9f90aef9ba705b7d3e513000601b60190e174e88d24f5a3228cab1693950e000701b601adc902000601b601af1ef5210ca306001a01b6018c010200000f8102000cab2af7098614a8c7abfce9099e8993fec706e2ed8ed4a3038a8386d4ed01ecb583ffdb7beb828c8538a580f9eb21e380c98d0ba18098af09edeac3ab08fb85a2a703a4ce96b902feacb68d01fcaef3ef5a000601b601bc8ae9269eb0cb14edbd910af6a68f05bb999d13000501b6018bebb974e88d258dab228cab16a1cd0f000701b601afe102000601b601d71ef5210cab06001901b6010f8002000501b601fb02000caf2afb098614af92cbbad509a188b9c99b06e5869993c7038b82e8c38901ed81d8a89f7c9395f0c138b7a19bef21edfaaaa90ba4d3b8e309f183d7af08fdf999fb03a5d6c7e502ffa8b3a901fd80dea354000501b6014cd4f0d526aae3cf14f49edd0af9ebc305bcfbf914000501b6018c98e574e88d2599af228cab16a8e90f000701b601b0ed02000501b6013deb1ef5210caf07001a01b601fa010005038201e702000cbd2b89098614c699f9d38f09abc5fd8ec106ecddfdf185038ec1ff84eb01ef8dffb68d7d9fdb909338f79292fd2294a4becb0bb1b6ea9909fc9bddbd09888efce103a9b3f4bf0382daa9cb01ff9f92d954000601cc01abd58f26d6969d158bf4a70b869eb905c395bb13000601cc01b7bf74e88d25c3bd228cab16c28b0e000701cc01b4d702000601cc01b12281210cbd06001a01cc01e6010200001a030402011815090622221018010e14000702f1010ee102000cc12b8d098614cce59990fb09aec5a2d99506eef788b0a9038fc1e0f38701efdad3ded17dc7eef4cf3989b2b581229f9e9fe70bb58a8acd09ffb4f1c1098b82f4b503aabca5eb0383d6a6e701fff0fd8d55000601b601c4bafb26e2c9a11592d5f30b89e3ed05c4f89713000501b6018de4eb74e88d25cfc1228cab16c9a70f000701b601b5e302000601b601c52281210cc106001a01b601e0010200000ed902000cc72b93098614d6d688addd09b3849b899306f29cd88f9f039181b3d8b101f0cdd29bb77e848ccba939a4e2e88722afd4f1d10bbac6fb9b0a849acfc7098fb0e7f303ac88efed038590a2d10280ebdcdb0196ca98e14de9d3dd26f595e7159ce8a50b8f8bfb05c7cca102deb8a7018ea8ed74e88d25e1c7228cab16d4910da4a306e8ef03b7b501ee877cd93ee32281210cc70bab0aa70983038101e701a5694d372321150f0b07050301130ed8010201b900390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1451,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xee90200051d01e3020b040306064f3508040902020c050ee11200053501db0100053501d702110235210d091113050a030c0c0f00053701d3021a02160209271132020c03030204030110050ed1020300000ecb1c00051c01c7020a02112024301302030c010605010e050200000ebf1700050601b301000506019b01000506019301000506018f020100000e8b0700050601f10100050601ed0100050601eb0100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,true⟩,⟨1451,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block98 (.nil))
      36 235 0x10bf0200051d01ab02331f182b030101040d0601010c0510a90203000010a718000506019f01000506019b01000506019302010000108702111f0a07050229060a0405010201020110050200000ff11f00053e01dd020b0d062a0c09031105021817010f020810050fdb1600051d01cf02070e020113031a181501010f1b130a01010112050fcd1800052b01bb0100050601b10100050601ab0100051f01a1021a031d02123102121a070b0c01010e050f9f140005230195020100000f8f02720302014206060b05010d0c15021002070112050f8d020300000f83020100000efd02012c00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1451,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0xee90200052101e3024b0c05030101011702070a060314020110050ee11600053901db0100053901d7020403180408101811041b0a0e090b0401101300053d01d30211010619110715141d0218070901070110050ed1020300000ecb1c00052201c7020d0202071816020b0d181602150309050502030114050200000ebf1d00050601b301000506019b01000506019301000506018f020100000e8d0700050601f10100050601ed0100050601eb0100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,2,true⟩,⟨1451,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block100 (.nil))
      36 237 0x10bf0200052301ab020704010218170e0b070e3002011302010201120510a90203000010a71e000506019f01000506019b01000506019302010000108702051a1810130105051a18070208080e050200000ff11d00053a01dd02110301031c0a33041320130203010e050fdb1400051b01cf020d0402040101012e1a302b020101010110050fcd1600053101bb0100050601b10100050601ab0100052501a102130801181107061211050101180e02050302160114050f9f1a00051f0195020100000f8f021902050e1a01110e1106311305010e050f8d020300000f83020100000efd02012800450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block97 (.cons rankEight1155Head1319component_01Block99 (.cons rankEight1155Head1319component_01Block101 (.nil))))
      22 1650 0x71201d901000b1201e50201000010d70201000a000804ce01e302000bad29f909861f94b394b6c912d9858ca0df08bfdfb48ef1069dd7848af502eacabc84fb01d9c6a482fd71fa92efa333e688c9ed1f8a8592db0aae81dbc90989928cad089fc1a991038386848f02dfeb8ddb01e89d9c890196e4e1a74db4b4832397e98d158ea5bb0b87bea506b2e8fd038285ad0180d78f74fcdb66b7872292ad228cab14be9b09a7f50699bb038da70193000601bc01e11ef5230bad06001a01bc01e201020000000bb329ff09861fa4efa3919712e2f5fbbdc108c49eacbeef06a0fcd3e9eb02ec8a8eeaa501dab9a2bfe372b6b0c5fd3481b8fcf31f9abbe4c50ab3becc97098df7eab308a3ef9ccf0384d2ce9102e1a589c501e997fbd70197b4baf94ddda99d23aab5d31599b9e50b8daabb06b699e30383d1b301819b9175bac566ed9922a4b3228cab14c98509aceb0699bb038ef90196000501bf0138ff1ef5230bb307001a01bf01d50101000010bd02000bbf2a8b09861fc5e7c0c6b312f6d7d9f78508cd9c9d9eeb06a7c7f3a7d702ef89b4b4f901dc9f9fb9af73aeebf3b134b899e2ff1fbba988990abeb8adb30997c3a6bf08accb83cb0387ebe29502e499819901eb8dbaf30198d3ee9d4eaf93d123cfcedf15afe2b90b9982e706bcfbaf0386e9bf0182a39576b69967d9bd22c8bf228cab14ded909b6d70699bb03929d0199000601d301bb1ef5230bbf06001a01d301bc010200004417011503231704050301020c12000707e30110a902000bc92a9509861fe1a183ddb5138793e8d1d308d4dabb99bd06ad86cdc5f102f1c8e988bf01dddef29ed974939daec734e5eab8891fd6d9bb9f0ac7c8beb5099fc298c908b3eceedd038ac0ddc302e6cefa9f01ecda84f50199d8d8fb4ef3aca723eecea915c2aeff0ba2e1e106c2ccd90389bdc9018394c3779d9f68b3db22e6c9228cab14f0df09bef10699bb0394fb0194000601bf01ed1ef5230bc906001a01bf01a801000501bf01a502000bcb2a9709861fe6dfddfbcf138ab9b8b0c908d69a8dfee706ae9392e5c302f288d9ffcd01de859cb2fb74a7a7a0e534eefac98b1fdc96abed0ac9b28ecf09a18ee2cb08b5a6eac7038b84f69902e78cf8ed01ed82fa8f0199f3a1c14f80fe8523f4e7eb15c68b8d0ba4db9306c3dcfb038a81cb0183ab9977b1ed68c5e122eccb228cab14f4ad09c0c30699bb0395c10193000501bf0139f71ef5230bcb07001a01bf01a401000501bf019d02000bcf2a9b09861ff1dd92b883139184d7eeb508d999b3c9bb06b0ac9da4e702f388bbede901ded1f0dbbf74cfbb85a135819aeb8f1fe7908d890acd85af8309a4a7f6cf08b89ae29b038c8da7c502e888f68901edd4e4c3019aa8b2cd4f9ca1c124819aef15cdc3a90ba8cdf706c5fdbf038b89cf0183d8c577db8968e9ed22f8cf228cab14fbc909c3e70699bb0396cd0193000601bf018b1ef5230bcf06001a01bf019c01000501bf019902000bd12a9d09861ff79becd69d1394aaa7cdab08dad986aee506b1b8e2c4b902f3c8ace4f701def89aefe174e3c4f7bf358aaafc911fecccfdd70aceeeff9d09a5f4c0d108b9d4de85038cd1c09b02e8c6f4d701edfdd9dd019ac2fb934fa9f39f2487b4b115d19fb70baac7a906c78de1038bcdd10183ef9b77efd768fbf322fed1228cab14ff9709c5b90699bb0397930193000601bf01951ef5230bd106001a01bf019801020000109102000bd52aa10986208299a192d1139af5c78b9708ddd8abf9b906b3d1ed83dd02f4c88ed39301dfc4ef98a5758bd8dbfb359ccb9e951ff7c6def30ad2c29fd109a98dd4d508bcc8d5d9038dd9f1c702e9c2f1f301eecfc491019af88c9f4fc596db2493e7b515d8d7d30baeba8d06c9aea5038cd5d501849cc77898f3699fff238ad5228cab1586b309c8dd0699bb03989f0199000601e201a91ef5230bd506001a01e20190010200001719240b011715050d010a010c0000001f05240b010c1c0302021909050a08111026000a01bf010bdb2aa709862092d5afed9f13a4e6b6a7f908e297a4a9b706b6f7bce2d302f687e1b8bd01e0b7edd58b75c7f6b2d535b7fbd19b2087fdb0dd0ad7ff909f09adf3b2db08c0f6c997038fa6bbc902eafceddd01efcaa3df6cf39bf148cc95f924a6b3fb13e69da10aafb9ff0597e2ed02deb8a70184e0c969d691239cdb228cab15919d09cdd30699bb0399f101d8b371ad3ac71ef5220bdb0bab0aa70983038101e701a5694d372321150f0b07050301131085010101b500230101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1319component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1319component_01Block102 (.cons rankEight1155Head1319component_01Block95 (.cons rankEight1155Head1319component_01Block82 (.cons rankEight1155Head1319component_01Block81 (.cons rankEight1155Head1319component_01Block79 (.cons rankEight1155Head1319component_01Block77 (.cons rankEight1155Head1319component_01Block88 (.cons rankEight1155Head1319component_01Block86 (.cons rankEight1155Head1319component_01Block84 (.nil))))))))))
      21 1681 0xbbf2a9309861fdc8988cffb138485b8affd08d3a5b0f2f306ac81e88fff02f18cbafbd101ddbad6ca977480a194c934dd9adae71fd1c39cf10ac5ebdefb099e80f2a708accb83cb038a80a68d02e499819901ecb3b0bb0198d3ee9d4ee6bae923e8e0c715beed910ba0f68f06bcfbaf0388fda70182ff8d76b69967d9bd22c8bf22a4b314ded909b6d70699bb03929d0191000601bc01bb1ef5230bbf06001a01bc01ab01010000000bc92a9d09861ff7d5fbafad1394cd96e99b08dae8f38cf506b1c4b2a38902f3cdd184a701defbb0cfb174e599bbef358b8bc9e11fed86f9870acf82a8ad09a685b6a149000604d3018cd7928b04000604d301ee818aed04000604d301ab83cf2487f68115d1c6e70baadbf90f000504d3018bd3a10183f18b07000a04d301a4b302001804d3011a01c30197010008098d01109502000504cf019f09861ffd98c5c2b71397f5908ea108dca9cd928f06b2d1dada8b02f48def868501dfa1f5ea8374f9b1c3dd3594a293931ff2c7d8a50ad0ed9db709a7d390d340000604cf018d9bdaf104000604cf01eeaa9cf704000504cf014fb8defd248e93f315d5a5c50bacd6db10000504cf018c97d3018487f107000a04cf01a4b302001804cf011a01bf019401020000108d07000504cf01a3098620889dd9e8cb139ec582d8ad08dfab819cc306b4ecabc88f02f58eab89c101dfef809fa775a1e1d3b935a6cfa5f71ffdc996e10ad4c387cb09aaeec5b740000604cf018ea4ecbd04000604cf01eefcc18b04000504cf014fd495d9249acfd715dce3810bb0cc9f10000504cf018da0b70184b5bd07000a04cf01a4b302001904cf01b301001801d1018c010016098a01108102000bc92aa909862099a5aeeaa113a8e39c8cc708e3fec6fa8906b8a189aeed02f6d4ecfe8301e0e68e98b575e093cfeb35c2fda4a5208ecb95e30ada9987a109afeaa2e508b3eceedd038ff8e0f702e6cefa9f01effbd3e10199d8d8fb4ffec6cb24adf1c515e8aac30bb6d39d06c2ccd9038ef3e50184fbf7779d9f68b3db22e6c922c8bf14f0df09bef10699bb0394fb0194000601bf01ed1ef5230bc906001901bf01108002000501bf01fd02000bcb2aab0986209eede0ecd313ac8ed3dae508e5c0ebef8b06b9afc6c8f702f795cecfd901e18cfbfccf75f4c0f89135cc9dc29f209491daf90adc85f3d309b1b9d5df08b5a6eac70390bdf1f502e78cf8ed01f0a591930199f3a1c1508cb0b124b495ff15ec8d990bb8d08706c3dcfb038fb8df018592f577b1ed68c5e122eccb22c8bf14f4ad09c0c30699bb0395c10193000501bf0139f71ef5230bcb07001a01bf01fc010200000ff502000bcf2aaf098620a9fec4f1b713b2e5c2f7a108e8c5b5d98f06bbccc0fd8b02f89791f38501e1dad7c583769d9bc8dd35deddfe93209f9ee5a50adfdfccb709b4d8bbd308b89ae29b0391c893f102e888f68901f0f88bf7019aa8b2cd50a883fd24c0def315f3d2c50bbcc9db06c5fdbf0390c2d30185c0f177db8968e9ed22f8cf22c8bf14fbc909c3e70699bb0396cd0199000601bc018b1ef5230bcf06001a01bc01f401000504bb010bd12ab1098620afc6f6f3e913b690fac5bf08ea87dace9106bcdafe979502f8d7f3c4db01e281c5a99d76b1c8f18335e7fe9c8d20a4e5aabb0ae1ccb8e909b6a7eecd08b9d4de8503928da4ef02e8c6f4d701f1a1c9a9019ac2fb9350b5ede324c783ad15f7b59b0bbec6c506c78de1039187cd0185d7ef77efd768fbf322fed122c8bf14ff9709c5b90699bb0397930190000601c001951ef5230bd106001a01c001f10101000001070081000bd52ab5098620bad7daf8cd13bce7e9e1fb08ed8ca4b89506bef7f8cba902f9d9b6e88701e2cfa0f1d176daa3c1cf35fabed88120aff2b4e70ae5a691cd09b9c6d4c108bcc8d5d9039397c6eb02e9c2f1f301f1f4c48d019af88c9f50d1c1af24d3cca115fefac70bc2c09906c9aea5039291c1018685eb7898f3699fff238ad522c8bf1586b309c8dd0699bb03989f019a000601bf01a91ef5230bd506001a01bf01e9010100000fdf02000bdb2abb098620cbb0f0ffe313c6ea90ccd508f1d393979b06c2a3b099c702fb9bdbdd8901e3c3ea9e9f7797abbac136969fb1ef20c0c684a90aeaecd6e309beb4edaf08c0f6c9970394e6f9e502eafceddd01f2f0fca3019bc7e5f150fafee124e6b9cf168aa2c90bc8b6d706ccdf8b0393e0af0186cae578d6dd69d691239cdb22c8bf15919d09cdd30699bb0399f101d8b371ad3ac71ef5230bdb0bbf0aa70983038101e701a5694d372321150f0b07050301130fde010201c200270101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1319component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1319,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1319component_01Block103

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H3_R2_H2_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1319,1,false)] 1449 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1319component_01_closed
