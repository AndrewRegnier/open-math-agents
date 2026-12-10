import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H2_R2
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
  private theorem rankEight1155Head1307component_03Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2139 0xda12b8d098614b192b780fb09a1fcdee99506e5dbbd80a9038ba9caa38701ed98f9aed17c9fada4cf38bce6858121f1a3cfe70ba5e19acd09fdcfd1a509c5c5e2f103a9eff0b7039797a0fb01ffc390a152000a01b301828ed103000901b301c3f99303000601b301cbb777d0e327f0a1208fd717f6c70e000701b301b5c102000b01b301a101001a01b3019301000605ed01a32b8f098614b49c83f7b109a3afd39eff06e6ded6d2bb038be59bdfd501edbcddb9b37cb28cb0ad38c5a8c4c321f6b1f5f50ba7bba7a709ff90afaf09c6fe869303aab08fe50397d4d7b101ffe9d6a350000a01b00187d9b303000901b001c4e3f903000501b0018de0e577e2e927f6a3208fd717fa950f000701b001b68302000901b001210da303001a01b00191010100000f8502000dad2b99098609aaae99ac9106ebeed6ed95038e8fb38edb01eeefd1ef9d7d8fe7eb8338eff5828d228ff9b4bb0baffde6e90a86d485e109ce97b6bd03acf1accb039a87e7bf0281aab4ad54000a01ad01a3cf9d03000901ad01c8f9f703000501ad018ecbcb78bd872894ad208fd7188c9b0f000701ad01b8cd02000b01ad01ad01001901ad010f840200060a9001b92ba5098609b2dfd3ef8d06f281f0da810390f59bfaaf01f0c6aaafe97e80a2b1b739a383ff9922aecf998f0bba9ab3850a8fd8ba9d09d6e98a8903aff2e8df039cf8ae83028391d8b94a000a01dd01c58fe903000901dd01aeb98f03000601dd01cbdf79a9ab28b8b9208fd718a1ef0e000701dd01bbd902000b01dd01b901001a01dd01f501010000140201012a0133032703120304010102010112000000100602161b0325030202430201010102102c000b05e801bb2ba7098609b492c8a4f706f3858aac930391b0edb6fd01f0ea8ebacb7e9381bd9539abc6bedb22b3ddbf9d0bbbf4bfdf0a919998a709d8a1adab03b0b3888d039db5e4b90283b89ebb4a000a01ad01cadacb03000901ad01af9f9d03000501ad018fe18d79bbb128bebb208fd718a5bd0f000701ad01bc9b02000b01ad01bb01001a01ad01f301000601ad01c52bb1098609bb918eb28906f8958ac6ed0393db84e68301f29d82f0b57ef0dcf7eb39d692fca522cda4fde30bc4b6ffa10a98dceed909dfbaddd503b2f4a4f3039fe8f4c70284f8fcc5018cc9988141cce98925e6d0b557000801ac0105b39de304000501ac0190cbf37a95cf28dcc5208fd718b7c30f000701a901be01000a0bf501200dc503001a01a901e70100050bf5010dcd2bb9098609c0dce089b106fca1f18fb50395c9cad8bb01f3ac939bbd7fbbd9a6e339f89cfaad22e1de969b0bcb9fb2890a9edfe78109e59beadd03b4f5a2ab03a1dece9f01fad2aef97794aca34f000501b001e798ff03001201b001a1ab5c91d128f4cd18c5fb0b000701b001c0ed02000b01b001cd01001a01b001dd01010000010700810ed702000dd32bbf098609c4f5bdaaef06ffabbe85eb0396fcbf8ea501f497bfbbe37ff3f6c9fd3a91e4b8f322f18988c50bd0add8970aa3a2819f09e9c4d4c303b6b680b503a396f1c101fbc0f7a777c8f4bd41cce98923f6fee164001101d90191e1b55c91d12986d318d0e50c000701d901c2b302000901d9011f0dd303001a01d901d601020000018d120f060c1205310203010d05010e0000001003010213071729020102020112061305100102030101011831000a08ee010dd92bc509860782b58afca10398afb3c48f01f582ebdc890180ac93ed973aababf7b92380b3faef0bd5bbfea50aa7e49bbd09ededbea903b7f6debf03a4cf94e301fcafbfd577fdbcd74a000501a70186e4c303001201a701a1bf5c91d12998d918dbcf0b000701a701c3f902000b01a701d901001a01a701cf01000502cb01c902000ddf2bcb09860785bed7f2d70399e2a7f9f901f5ee97fcaf0180e4b190b13ac4f3b5ff238fdeed990bdacaa4b30aaca6b5db09f296a88f03b9b7bcc903a687b88501fd9e888378b284f14d000501a40196caa503001101a40192e1c95c91d129aadf18e6b90c000701a401c5bf02000b01a401df01001a01a401c80100050587010df12bdd0986078edbbed5f9039dfb859bb701f8b09cdda101828d88f9ff3b91c9f1d123bddfc4970be9f596dd0ab9ed84b509ff90e5c103bdf9d6e703aab0a1eb01ffe9e18d79cfddbf4a000501a101c5fbcb03001201a101a1e75c91d129e0f11986f70b000701a101ca9102000901a1011e0df103001a01a101b5010100000eaf02000df72be30986039fadf9d1a101f99bc8fdc70182c5a69d993bab91b09723cd8ab6c10bef83bceb0abeaf9ed30a83b9cfa703bfbab4f103abe8c58d0280d8a9bb7a84a5d941cce98924d5e1ad55001101a10194e1f15c91d129f2f71991e10c000701a101cbd702000b01a101f701001a01a101ae01000501a101ab02000dfb2be7098603a0a59ccabd01f9e391938b0182eae4b4d53bbc96af9b23d7a782dd0bf2b7d69f0ac1b0dae70a86aa95eb03c0baf3cd03ace3b1f93e000601a101a7ab9503001a01a1018ccd5c91d129fefb1998fd0b000701a101ccdb02000b01a101fb01001a01a101aa010200000ea902000dfd2be9098603a0e0ee878b01fa86f59ded0182fdc3c0b33bc4d8eedd23dcb5a8eb0bf491e2f90ac2f1b8f10a87e2b98d03c0fb92fb03ada0e8af4400050192017ab8edf304001901920195a1fb5c91d12a84fd199ccb0d94e706b6ab03cd9d1500090195011d0dfd03001a019501a801020000000e892bf509860183edfe86e73bf7e7ebe923fb8b8dbf0bfeaeaf950acbf5edad0a90b48cd903c3fccf8f03b091aef301c4e6bb9b7ba1fea741cce9891de8dea711f285b109afc5ef04a19fe102c793870196a28f6d86ad2aa989208fd713a3810bc5b106b6ab02f5e501e0a375bd35b320851c0e890ad70a9b0983038101e701a5694d372321150f0b07050301130e9b0101019800370101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block0 (.nil))
      25 2200 0x1a0a10360216012c050e050203010e0f000804f001a302000cc12aad09862086c9a6ffed139dc5caccdb08def18ad1b506b4c1ee99c902f4fb83c5e701dfe3b5a9f1759bd8f1af35a3ee9ca11ffbf5aac70ad3fcb8ed09b5acadc50980b8c6910391e48f97038092ecdb01f188efc16dc9ecef5e000501bb01c3a4a503000901bb019bf2f303000501bb0185ca9770eec325cfc1208fd716c9a70f000701bb01b5e302000601bb01c52085220cc106001a01bb01a201020000109902000cc72ab309862095f9a7cffb13a6e2b1affd08e389e7f2f306b7cbbb8fff02f6adf7fbd101e0cee1ca9775d3f694c935bdb5dae7208ba09cf10ad98adefb09b9eec7e30984e1aff70393a4eda10381cb8ffd01f1fcc1c76dfeb58964000501e201d4e78303000901e2019eb3a503000601e2018aa171a4d525e1c7208fd716d4910e000801e201b501000601e201e32085220cc706001a01e2019801000503b501032a08260504011818080a0302010110000000060d051911011b1b083e02010c20000a108f010cc92ab50986209b89a7ead513a9ebfea6b308e4bcdca8dd06b8ced4e29102f6e9c9b89f01e0f2c5d4f975e6d5a0a735c5f89aa92090aec2ff0adae4ebd509bbafa5ed098699d3990393e58ccf038288c6b301f2a387c96e8ff7e75b000501d301dad2cd03000901d3019f9e8b03000601d3019fcf71b6db25e7c9208fd716d7df0e000701d301b7fb02000501d3013eed2085220cc907001a01d30195010100000b121916010116080f0101190f0905141016000801d5018f02000ccd2ab9098620a5a9a8a08913afff98939f08e7a2c594b106bad58886b502f7e0ecb1bb01e1ba8deabd768c93b7e335d6fd99ad209acb8f9b0ade99858909beb0e28109898a99dd0394e5cbab038383b39f01f2f093cd6eb2fda35e000501cf01e6a9e103000901cf01a0f3d703000501cf0186caab71dae725f3cd208fd716defb0f000701cf01b98702000601cf01812085220ccd06001a01cf018e0102000004020202031d10031873020102180c041d04121800070ce801108502000cd32abf098613b99bfef6c108ebbba2b5ef06bdded4fceb02f993e0e7a501e2a5ba8ae376c4b0dafd35f0c4d7f320a9f681c50ae3a7ab9709c2f2fc9f098db383c30396a6a9b50384bbd6c101f3e3e5d36ee7c5bd59000501b201f7ecbf03000901b201a3b48903000601b2018ab57290f92685d3208fd716e9e50e000701b201bad902000601b2019f2085210cd306001a01b2018401020000000cd52ac1098613bca5cbecf708ecee96ebd906bee1eecefd02f9cfb2a3f301e2c99e95c576d78fe6db35f98797b520af84a7d30ae581b7f109c4b3daa9098eeba6e50396e6c8e30384f98cf701f48aabd56ef9889b5b000509fc01fdd88903000901b601a49eef03000601b6019fe372a2ff268bd5208fd716edb30e000701b601bb9f02000601b601a92085210cd506001901b6011081010100000ff902000cdb2ac7098613c5c2b2d09908f186f48d9706c1ebbbc5b302fb82a6d9dd01e3b4cab5eb778fad89f53692ced5fb20beaf99fd0aea8fddff09c8f5f4c709939490cb0398a7a6ed0386b1b09901f4fdfddb5b000a01b6018f9ae703000901b601a6dfa103000501b60187dfed72d991269ddb208fd716f89d0f000701b601bcf102000601b601c72085210cdb06001a01b601f801000501b601e902000ce52ad1098613d4f2b3a0a708f885ba9aa906c6fbbbe08d02fdacbe88e301e4e7beebd577ed88c4cb36bd9b93c520d7f6d8c30af2d29dc109d0b9caf9099aadc0f5039ae8c3d30388e4c0a701f6bedbe554000a01b601acb4d903000901b601aaf59f03000501b60188cad373b3af26bbe5208fd7178aa30f000701b601bfcf02000501b6013ff92085210ce507001a01b601e801000502f001cb02000cf92ae5098613f3d2b4c0c3098682c6b4cd06d19bbc95c1038280ece6ef01e7cda7d7a979a8bfb9f73792b48ed9218b85d5cf0b83d79cc509dfc0f7dd09a8e0a1c9039feafd9f038dcae0c301f9c097f954000a01ba01e6e8bd03000901ba01b3a19b03000601ba01a09f74e7eb26f7f9208fd717aeaf0e000701ba01c58b02000601ba01dd2085210cf906001a01ba01ca01000802f0010fc302000cff2aeb098613fcef9ba3e5098a9ba3d68b06d4a5898bf70383b3e19cd901e8b8d3f7cf79e0dcdd9137abfbcd9f219ab0c7f90b88e5c2d309e48391fb09ad898baf03a1abdba9038f8383e501fab3e9ff55000901b60125f8ab9b04000901b601b5e1cd03000501b6018ae0a9759dfd2789ff208fd717b9990f000701b601c6dd02000501b60140fb2085210cff07001a01b601c2010200000fbd02000d832aef0986148382b590d1098d818cc1df06d6abbcb09b0384ab8495f501e9809c8d937a869af4cd37bd80cca321a4cd94950b8c99dc8709e784ce8f09aff9d1f303a2ac9a85038ffdf0d101fb80f6835a000a01b7018482af03000901b701b7b79903000601b7018b8575c289279683208fd717c0b50e000701b701c7e902000601b7018f2085210d8306001a01b701bc0102000001070081000d852af1098614868c828787098eb480f7c906d7aed682ad0384e6d5d2c301e9a48097f57a98fa80ab37c5c38be521a9dbbaa30b8df3e8e109e8c5ac9909b1b1f59503a2ecb9b30390bba78701fba7bc855b000901b3012689edf904000901b301b8a1ff03000501b3018ba0b375d48f279c85208fd717c4830f000701b301c8af02000501b30141992085210d8507001a01b301b901000501b3010d9d2b89098614aaff9d948f099f96f5fdc106e3d589dc85038ab2a7a9eb01ecd1b1998d7bf9ef8d9338abe185fd21e78783cb0ba2ad819909face959109c2d59cad03a8efb1db03969cb48f01fef6849d018cc9988141cce98924f6f98d11f285b109afc5ef05c2a3c702c79387018da0db77acd727e49d208fd717efab0d94e706b6ab03b4bd01e0a375bd35b32085210d9d0ad70a9b0983038101e701a5694d372321150f0b07050301130f99010101b0002f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block1 (.nil))
      31 2273 0x11ed02000bdb29c709861e81999cadff1280dbf7b5990897ccd9989706809ed2bcb302dd99c8b2dd01d1c2c584eb6ddfe79af531f1aef4fb1df79c92fd09fd89b0ff08e8c6efc708b782bfcb02f897cfed02e7d6959901e1dafcdb66cca1b55f000501b70199b5e703000901b701f1aca102c793877d88ed6d86ad239cdb208fd715919d16000701b70199f102000501b7013ac72085220bdb07001a01b701ec01000504a8010be729d309861e9ff99dce9b129395c4fbdd089ffe93db930686b1eca99f02dfffb19eb101d3999dc5b76ed0a1e1a932a4bdf2871e95f1f7d10a87a5fd9b08f1cba48308bfd4939702fb998c8102eac6dbdd01e3c2a0e767b5b1e95b000501b701bcbba303000901b701f6ad8502c793877e89816d86ad23c0e7208fd715a6f116000701b7019d9502000601b701832085220be706001a01b701d101000505e5010bf329df09861ebed99eeeb712a5cf92c2a108a8afce9e8f068cc586968b02e2e59a8a8501d4eff686836fc0dca7dd32d7ccef931eb4c7dca50a91c2c9b708facfd8bf08c8a5e6e302fe9ac89502edb7a2a101e5a9c4f3689ec29d5b000501ba01dfc0df03000901ba01fbade903000501ba0189956d86ad23e4f3208fd715bcc50e000701ba01a0b902000601ba01bf2085220bf306001a01ba01b70101000011a702000bfb29e709861ed3999fd99f12b1f5c69bf908adfb9ff5b70690d1ecded302e4d3dffcbd01d5ff86b18b708bd8d6d532f9d6ed9b1ec980f4dd0a98aafc9f0980d2d0e708ce86f3eb03809bc5cd02efacfbf901e6c3dcfb68e4cd9541cce98922f6ef876c000801b70104fed98102c793877fdecd6d86ad23fcfb208fd715cafd17000701b801a2d102000501b8013be72085220bfb07001a01b801a601020000000c8729f309861ef1f9a0f9bb12c4af93e2bd08b6acdab8b30696e586cbbf02e7b9c8e89101d7d5def1d770fc939d8933ace5eaa71ee7d6d9b10aa2c7c8bb0989d785a308d6d8c7b703839d81e102f29dc2bd01e8ab818769cdddc961000501bc0199f4c303000901bc0183d9e503000501bc0180dee16d86ad24a187208fd715e0d10f000701bc01a5f502000601bc01a32085220c8706001a01bc018d01000a0695018d29f909861f81a9a1c9c912cdcbfac5df08bac5b7d9f10699eed3c1f502e8ecbd9dfb01d8c18b91fd71b4b0c0a333c6ada8ed1ef781cbdb0aa7d5eec9098e999fc108db81b19d0384dddfeb02f3d5e5df01e99ed38d6a82a5e35a000501b801abb7a103000901b801869a9703000601b8019eeb6d99a724b38d208fd715ebbb0e000701b801a7c702000601b801c12085220c8d06001901b80111810200050b9c010c9129fd09861f8bc9a1fefd12d3df94b2cb08bdaba0c5c5069bf586e69902e9e3e0979701d988d3a7c171d9eed7df33d7b2a7f11f819e97f70aab8a87fd09919adbd508ddf1f7e10385de9ec702f4d0d2cb01e9ebdf916aa5ab9f5b000501bb01b78eb503000901bb0187efe303000501bb0181c9c76dbdb324bf91208fd715f2d70f000701bb01a8d302000601bb01d52085220c9106001a01bb01f901000504dd01ef02000c972a8309861f9af9a2cf8b12dcfbfb95ed08c1c3fde783069efed3dccf02eb96d4cd8101d9f3ffc7e772928bfaf933f0f9e6b71f90c98aa10ab098ae8b0995dcf5f308e29ae1c703879efcd102f688f5ed01eadfb1976ad9f3b95e000501e601c8d19303000901e6018ab09503000601e60189d16df3c524d197208fd715fdc10e000701e601aaa502000501e6013cf32085220c9707001a01e601ee010200000f040401100818120f0c0101191701051004120000001e2d0211081501010112061404190e2a000b04df019f2a8b09861fafb9a3b9f312e9a2aeefc508c78fcfbeab06a38bbaa59702ed859abfb901db838ff2ef72dd88a9f1349383e4bf1fa582a2d90ab780e0f3099bdfee9b08e7fbeecf03899ffa8902f7fecfc501ebf9c99f6b9ffeb15a000501bc01dfffbb03000901bc018ddbad03000501bc0182df896ebbdd24e99f208fd7168bf90f000701bc01acbd02000601bc019b2085220c9f06001a01bc01df0101000001070081000ca32a8f09861fb9d9a3efa712efb5c8dcb108c9f5b8a9ff06a591edc9bb02edfcbdb8d501dbcad888b37382c6c1ad34a488e3c31faf9eeef50abab4faa7099ee1aaaf08eaecb593038aa0b8e502f8f9bcb101ecc6d5a36bc383ed41cce98923ebd6cf6d000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001a01bb01d70101000010c902000cab2a9709861fce99a4da8f12fbdbfcb68908cfc18a81a706a99ed4928302efeb83ab8d01dcd9e8b3bb73cdc2f0a534c692e1cb1fc3d887ad0ac19dad8f09a4e4a2d708f0cdc29b038ca1b69d02faef968901ede0edab6c898ee564000501e8018384f703000901e80192dc9103000501e80183df9d6fa881258dab208fd716a1cd0f000701e801afe102000601e801d72085220cab06001a01e801c8010200001d19080f11061503010138050b010e000000070a03020101010f0611180a1701301203020101142c000b01e401af2a9b09861fd8b9a58fc31381ef96a2f508d2a6f2ecfb06aba587b6a702f0e2a6a4a901dda1b0c8ff73f38187e134d797e0cf1fcdf4d3c90ac4d1c6c309a7e5deeb08f3be88df038da1f4f902fbea82f501eeadf9af6cac94a15a000501e4018edc8b03000901e40194b1dd03000501e4018489f96fcc8d2599af208fd716a8e90f000701e401b0ed02000501e4013deb2085220caf07001a01e401c101010000031b051310170202021b18020a0703010101120000001008260a0f1a3403051201010c28000a01bf010cbd2aa909861ffca9a6cab91397b2b0dfef08dc8ba1e5e106b2bbbaf5a502f483e0cccb01df9bed94ad74f69ad9f33592e99d9d1ff1d8deab0ad0c89fb909b2aaf1b108fdc7ffcd0390e3d0bb02ff97ffef01f0bbe3bd6da6e7b341cce98924b7cd9111f285b109afc5ef059a9da702c7938701859fbb70cab725c3bd208fd716c28b0d94e706b6ab03b4d701e0a375bd3eb12085220cbd0ad70a9b0983038101e701a5694d372321150f0b070503011310a9010101b500350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block2 (.nil))
      28 2657 0x13b702000b8f28fb09861cbeb994b7a3118bef8ca1950c9ae1d1f38f07e2be919adb05d9a5848b8702cbbfb0b3c901c6f2e9ebdf6897c9dd812fadd087af1cb4fceae909bca9cea308afaaf8cb0880a883bf02e58ea89902d5b8819501d6a2988f61000601c501b6888520bbbdeb13bda58d09e0d7e704d1d1fd02c7938776dd996d86ad21b88f208fd71488890d94e706d88303858d01e9bb75bd37cb1ed1230b8f3b001a01c501b6010009038601ab02000b9328ff09861cc8d994ecd7119282a68e810c9f93f6d39307e5a3fa86af05dbabb7afab02ccb6d3ace501c7bab281a368bd87f4bd2fbed586b31cbf99b78509bfdde7d708b2acb4df088398ca8302e68ee6f502d6b2ee8101d6efa49360000601c101cfe1b120c794ff13c4a69909e4998b04d3a7c913000501c10187f56d86ad21c493208fd7148fa50d94e706dab703869901ea8f75bd37df1ed1230b9323001a01c101aa0102000013a502000b95298109861ccde99587b111958bf384b70ca1ad89839507e6d6eebc9905dcaed181bd02ccf2a4e9b301c7de968c8568cfe7809b2fc797c5f51cc4a7dd9309c1b7f4b108b3ed92e90884d0eda502e6cf86a302d6f0a4b701d795ea9566000601c501dcce8720cd80c913c7e6df09e5f9dd04d492af13000501c5019da36d86ad21ca95208fd71492f30d94e706dbd10386df01eab975bd37e91ed1230b9523001a01c501a40102000001070081139902000b99298509861cd88995bce5119b9f8cf1a30ca5dfade39907e9bcd7a7ed05deb584a5e102cde9c7e2cf01c8a5dea1c968f5a597d72fd89cc4f91ccec4a9af09c4ec8de508b6eecefd0887c1b3e902e7cfc4ff02d7eb91a301d7e2f6996a00060ade01f6a7b320d8d7dd13cee7eb09e9bb8104d5e7fb02c7938777c7ff6d86ad21d699208fd7149a8f0d94e706de850387eb01eb8d75bd37fd1ed1230b993b001a01d80198010200000e0d03160211070a040a1701181602191016000a10ca010b9f298b09861ce7b9968cf311a4bbf3d4c50cacaae4f39f07edd5b4c9ab05e1bed19c9702cf9cbc98b901c9918ac1ef69adc2baf12ff1e483bf1cddef9bd909c9fab3f308bbb0e99b088bea9dcf02e990a38902d9a3b4c501d8d6c89f5d000601d3019cedb520ea9abb13d9a9bd09eedcf704d8a8ad13000501d30188896d86ad21e89f208fd714a4f90d94e706e1d30389bd01ec8b75bd389b2085230b9f23001901d30113870101000005030f37151e1a0c0a010a1100080bfe01f102000ba7299309861cfbf996f7db11b0e2a7ae9d0cb58faeb3a707f3a186a0d305e5cbb7e4df02d18b828af101caa09aecf769f8bee9e93093ee81c71cf2a8b49109d0e2e6db08c1b3e1c30891cbaad702eb91a0c102db998e9d01d9f0e0a760000601be01d0a08d2181c8e313e7abd509f5dfbf04dbd3c502c7938778ddc16d86ad2280a7208fd714b3b10d94e706e6bb038bd501edb375bd38c32085230ba73b001a01be01f001000605fb01ab299709861d869997ad8f11b6f5c19b890cb9c1d393ab07f686ef8ca705e7d1eb898302d282a5848d01cae7e382bb6a9dfd81a530a4f380cb1cfcc580ad09d497808f08c4b59dd70894bbf19b02ec91df9d02dc93fb8901dabdecab5c000601c101e9f9b9218d9ff713eeace109f9a0e304dda99113000501c101889d6d86ad228cab208fd714bacd0d94e706e8ef038ce101ee8775bd38d72085230bab23001a01c101e501000505f501e102000bad299909861d8ba997c7e911b9ff8e91bf0cbbdae5c3ad07f7b9e3c29105e8d584db9502d2bdf6c0db01cb8bc78d9d6ab0dc8d8330adb5c08d1d81d3a6bb09d5f18ce908c5f5fbe10895f494bd02ecd1fecb02dcd1b1bf01dae4b2ad60000501c10148f6e68f21938bc113f1eda709fb81b504de93f714000501c1019dcb6d86ad2292ad208fd714be9b0d94e706ea89038da701eeb175bd38e12085230bad23001a01c101e001000501c101d102000bb3299f09861d9ad99897f711c39bf4f4e10cc2a69cd3b307fbd2c0e3cf05ebded1d1cb02d3f0eaf6c501cbf6f3adc36ae8f9b09d30c6fcfed31d90fe98e509daffb2f708cab895ff089a9cfea302ee92dcd502de89d4e101dbd884b360000601bb0181f7ad21a4ce9f138c94f50b000501bb01e0d4a902c7938779ddd56d86ad22a4b3208fd714c98509aceb06b6ab038ef91f000501bb0138ff2085230bb307001a01bb01d001000504ae01b102000bbf29ab09861db9b999b89311d5d5c2bba5088483fba6cb05f1f1ebbeb702d6d6d3e29901cdcdcbee8f6bd9b3f6d130fa8bfbdf1dafd3fdb909e59bff9308d3bccabb08a2eed1ef02f19498e902e0fa9ba501ddbfa8bf5a000501b80146cbd2a121c7d3db13a0a2890c000501b801e5d58d02c793877adde96d86ad22c8bf208fd714ded916000701b801929d02000601b801bb2085220bbf06001a01b801b001000507b7010bc929b509861dd3899abdd511e585c38bb3088b82c1b3dd05f781ebd99102d980eb919f01cf80c0a3f96cb78fb1a731a4d8b9a91dc99bbbff09eddebed508db80a0ed08aa88829902f3d5b5cf02e3adabb301df8086c957000601bb018988d721e4edcd13b182af0b000501bb01e9eb8b03000501bb01c8cf6d86ad22e6c9208fd714f0df0e000701bb0194fb02000601bb01ed2085220bc906001a01bb019701010000129302000bcb29b709861dd8999ad8af11e88f9081e9088cb5b5e9c705f88585aba302d9bcbccded01cfa4a4aedb6cc9eebd8531ad9af8eb1dcea9e28d09efb8cbaf08dcc0fef708abc0a5bb02f495d4fd02e3eae1e901dfa6cccb60000601bb0195ad9521ead99713b4af9d0b000501bb01ead5f102c793877bddfd6d86ad22eccb208fd714f4ad16000701bb0195c102000501bb0139f72085220bcb07001a01bb019201020000128902000bcf29bb09861de2b99b8de311eea2a9eed5088f9b9ed59b05fa8bb8cfc702dab3dfc78901cfebecc49f6cefacd4c131be9ff7ef1dd8c6aea909f2ece4e308dfc2bb8b08aeb0ebff02f59693d902e4e5ced501dff3d8cf60000601cf01adf69121f6b0ab13bb88f90b000501cf01ecabbd03000501cf0188d96d86ad22f8cf208fd714fbc90e000701cf0196cd02000601cf018b2085220bcf06001a01cf018801020000030101181d1305012a0c0c190c12000702fa01128502000bd129bd09861de7c99ba8bd11f1abf6e58b0890ce938b8505fb8ed2a1d902daefb183d701d08fd0cf816d828be09f31c6e2b7b11dddd4d4b709f4c6f1bd08e183999508afe98fa102f5d6b38702e5a3858b01e09a9ed1018cc9988147ba9acf21fc9bf513beb5e76c000501ba01ed96a303000501ba019e876d86ad22fed1208fd714ff970e000701ba01979302000601ba01952085220bd106001901ba0112840102000011fb02000bd529c109861df1e99bddf111f7bf90d1f70893b3fbf6d905fd9585c5fd02dbe6d3fcf301d0d798e4c56da7c9f7db31d7e7b6b51de7f1a0d309f7fb8af108e484d5a908b2d9d5e502f6d6f1e302e69df1f701e0e7aad56697d99b41cce9892287f38911f285b109afc5ef04eeebef02c793877cc8e36d86ad238ad5208fd71586b30d94e706b6ab03989f01e0a375bd3aa92085220bd50ad70a9b0983038101e701a5694d372321150f0b070503011311fa010201be00350101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xfc502150202130804100417011106011818090802050114050fc3020300000fbf2100050601bb01000506019b010005060197010005060193020100000f870700050601f70100051e01f502240e2221080304131a02010309020a01101300053d01e90100050601df0100053701d902070104031017190662110303052b011910050ed7020300000ed10215183f09020101031404180d0b010e050200000ecb3200050601b70100050601b10100050601ad0100050601ab020100000e9d02010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block4 (.nil))
      36 271 0x119102010000118502120105080c4305183015010264110301100511831d00053901fd0100050601f10100053301e1020149080e020f09140301050f040f00073301db0208291c0101170211071303030c0510d91200054b01cb0100054b01c5020304290e14151b1502010d0308011000061601ab022e0403026c2301300408010406021000063501a502170101190b1e1a021902170102170e0510a314000535019b02010000109702491415040101010a0e0f080e04080e0502000010910221030f20012209020101171c13040e05108f3000051b0187021910080c0506012e0101300304050706100510850203000010831c00050601fb0100050601eb020100000fcd02010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1367,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block5 (.nil))
      36 192 0x13bb0200050601ad0100050601a702010000139d02120618090e0124060302230e0e0901011005139b02030000138b0204320118040f050a221d0a0513893100051701f302120f0e011815191f0c0205010c0512f10203000012e91800050601e30100050601d30100050601b301000506019b01000506019501000506018b020100001287020717010b060748230d2e041501010e0512850203000011fd2000050601ef0100050601d50100050601b90201000011a902010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1367,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xfc502120723130c190b01161a15040c050fc31300052301bf0100052301bd021e0101041413110c0d0406011602170b0e0112050fbb020300000f9b1e0005060197010005060193020100000f870700050601f70100051c01f502240c0e100e020101141c09020d010e1100054701e90100050601df0100054101d9020b060f28180b0d181403010a06010204010112050ed7020300000ed1020b06040201181301041815020130090701040101010116050200000ecb3c00050601b70100050601b10100050601ad0100050601ab020100000e9d02010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1367,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block7 (.nil))
      36 276 0x11910201000011850206051517190618041416021701010e0511831b00053f01fd0100050601f10100053901e1021c01131d0311070b06042d06090705041200067e01db020c142e1a120102021702060b07130501100510d91600054501cb0100054501c502031e3a08300207030b020a0d00051601ab020211241f10151b010903010404040e1100053501a50211161b110915020c0d1802170c0510a312000539019b02010000109702021f180a0b03600a0c02181404090f01100502000010910264130c0d14041202041503181a090d011005108f3400051b018702240c11070c2201011619010508040602100510850203000010851c00050601fb0100050601eb020100000fcd02010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block8 (.nil))
      36 215 0x13bb0200051f01af021a2a0304012504060118111804040e0513ad1400051f010501ad01139d0209050101220a047718310a0602070e05139b02030000138b020304010102020108090619018e13360101100513893100051701f5020e06181728130a1b010909070c0512f10203000012e91800050601e30100050601d30100050601b501000506019b01000506019501000506018d020100001287020b03160220020e15020114011d170e0512850203000011fd2000050601ef0100050601d50100050601b90201000011a902010900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2429 0xfc702000d852aeb098613faeaacc7a10989a4da898f06d3ce8eed8b03838c9e838501e8a0f8b58379d4a6d8dd37a6a8ee932196fef5a50b87d4fcb709e383b3bf09b1b1f59503a18191950390bba78701fa9aa3f355000a02e901f4bbdf03000901b301b59ae903000501b3018ad29575d48f279c851ffdd117c4830f000701b301c8af02000501b30141991ff3210d8507001a01b301c601000605fc019d2b830986149fc8ea8bd90999fe98f9d706dfedce83f30388d4ddd39d01ebccb898ab7bb49db7b5388c8db0bb21d48883bd0b9c82d6bf09f582898709c2d59cad03a780d8ad03969cb48f01fde6e89b50000501b601050cdf01f6f98d03000901b601bf96e103000601b601d1ad77acd727e49d1ffdd117efab0e000701b601b4bd02000b01b6019d01001a01b601a5010005039301a102000da12b87098614a5d8c9d78d099ce2b8e1e306e1f2edf2af0389cbbdcba101ec93d893c77bd9c6c799389d88e69721de9ef0c10b9fb4faeb09f881ecd309c5c5e2f103a880cef1039797a0fb01feb3c8f754000a01dd01828ed103000901dd01c0ebb503000501dd018cfbf177d0e327f0a11ffdd117f6c70f000701dd01b5c102000b01dd01a101001a01dd01a001020000121002051003121c4c1303010c0000000b0e05062a2c021a12050113010201021026000a12dd010da32b89098614a8e0b9bce7099e94c8d5e906e2f5bde9cd038a86edc7a301ecb7a891957bec9b8f8b38a5c6c18521e3aaa7830ba18e8d8109f9c1deb909c6fe869303a8c0ca930397d4d7b101fed9f9a551000a01b60187d9b303000901b601c1d5df03000601b601919377e2e927f6a31ffdd117fa950e000701b601b68302000b01b601a301001a01b6019d010100000f9102000dad2b93098614b887e8b9a909a58f989a8706e882cdbde3038cafddb3ad01ede9b8859b7cc9c1f6c538cffb87ab21fce3b7cd0ba9cbe7ef0a818197b709ce97b6bd03ab80b2bd039a87e7bf028099eb8b5a000a01ad01a3cf9d03000901ad01c5e9b103000501ad018dfbbd78bd872894ad1ffdd1188c9b0f000701ad01b8cd02000901ad01210dad03001a01ad0190010006049101b92b9f098609adbbf7d2ab06ee92ad8997038f93fd9bb901efbf97f6ef7db9bda5f13982eda8bf229ba7fed90bb3e2d4f30a8a80c29b09d6e98a8903ae809689039cf8ae830282808d9f4a000a01b001c58fe903000901b001aeb98f03000501b0018efb8979a9ab28b8b91ffdd118a1ef0f000701b001bbd902000b01b001b901001901b0010f81020005049101ff02000dbb2ba1098609aeee87c6b106ef94fd80b5038fcfad97bb01efe2e7f4bd7dcc91ede3398bab83ad22a0b3b59b0bb5bbe7890a8bc0b48109d8a1adab03aec091ab039db5e4b90282a6bdcd4e000a01b401cadacb03000901b401af9f9d03000601b40190ab79bbb128bebb1ffdd118a5bd0e000701b401bc9b02000b01b401bb01001a01b401fe010203000705b601f302000dc52bab098609b5e8d78acf06f4a28cd4cb0391f89d83c501f194f7e8c37ea9b8d59d39b5dfc9d322b9ecc5e50bbdf9c1f70a92ffecff09dfbaddd503b0fff9d5039fe8f4c70283e6afb34e000a01ad01e6d0b503000901ad01b39de303000501ad018ffad57a95cf28dcc51ffdd118b7c30f000701ad01bee502000b01ad01c501001a01ad01f201000602d901cd2bb3098609bbb196dae706f8acccb1c30393e5dcf3cd01f2a3b7defb7ef48af4e539d7d6b58b22ce9a9fed0bc4de8acf0a98ffb49709e59beadd03b2ffe6dd03a1dece9f0284fff0eb018bfa9b9741a7fbcf25fcfbbd57000801af0105b6b69b04000501af0190cfdd7adde728f4cd1ffdd118c5fb0f000701ac01c0ed02000901ac01200dcd03001a01ac01e9010100000ee302000dd32bb9098609bfc7c6b6f906fbb4bc979d039597ece7d301f38ea7d7e57fac88ccbb39f18fc5d522ddbcc3b30bc9e9c1910a9dbf89c909e9c4d4c303b4bfd8c303a396f1c101fbc0f7a77785ddfb41a7fbcf23f6fee160001201a9018fc35c91d12986d318d0e50b000701a901c2b302000b01a901d301001a01a901e201000603fb01d92bbf098609c3ddf6938b06febcabfcf70396c9fcdbd901f3f997d0cf7fe486a4913a8ac8d69f22ecdee6f90bcef4f7d30aa1fedefb09ededbea903b5ffcaa903a4cf94e301fcafbfd577ba88d14e000501ab0186e4c303001101ab0191cfa95c91d12998d918dbcf0c000701ab01c3f902000901ab011f0dd903001a01ab01db01000906b801d502000ddf2bc509860781c49be2d10397fc8ccfdf01f4e487c9b901809c83fbe73aa481e6e922fc818abf0bd480ae950aa6beb4ad09f296a88f03b7bfbc8f03a687b88501fd9e888377eeb3a74d000503e90196caa503001101a701928f8f5c91d129aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701d4010200000ec102000df12bd70986078adbeb93df039c92bcabf101f7a4d7b3f70181c3fd82e93af0ad98c723a9e7f5910be3a2d1db0ab3fdb4c309ff90e5c103bbff91c103aab0a1eb4a000601a4018bb3a903001901a40193cec15c91d129e0f11986f70c000701a401ca9102000b01a401f101001a01a401c00100050588010df72bdd0986078de3daf9b9039dc4cc9ff701f88fc7ace10181fbfadabf3b89e6a99123b98a98d70be8ae889d0ab8bd89f50a83b9cfa703bdbf83a703abe8c58d41000503e10179bfddff04000803e10112019e018ea75c91d129f2f71991e10d94e706b2dd03cbd714000b01a101f701001a01a101b901000601a101fb2be10986039ebbac97fb01f8d6e7a7fd0182a1a3eaa33b9ae1deed23c3a185db0bebe0acc90abbbcedc10a86aa95eb03bebef9eb03ace3b1f90281a284af79e2cfe343000501a101e0a59903001201a101b8eb6cc98b29fefb08000701a101b9f302001101a101fb01001a01a101b501010000000dfd2be30986039ef6dc93fd01f8fab7a5cb0182b3f8b2953ba39fb9db23c8acbc9d0bedb9bedf0abcfcdfa70a87e2b98d03befef58d03ada0e8af0281c6f1e979f488d541a7fbcf24e5c78f52001101a20194ce8d6cc98b2a84fd09000701a201bbc502000f01a2011e0dfd03001a01a201b301010000010700810ea702000e892bef098601fad097979f0183a3f3e1c13bd691daef23e6f183a90bf7d0abe30ac5fc8a8b0a90b48cd903c1fed8d903b091aef301c3f7f2ed7adcde8141a7fbcf1dd7fe8111e7fee709aaa3f9049eedb702c5dba10195cdd96cc98b2aa9891ffdd11398970bc5b106b2dd02f49301dfa574fb35951ff31d0e890ad10a9b0983038101e701a5694d372321150f0b07050301130ea6010201a5003d0101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block10 (.nil))
      23 1839 0x1105010107253003011009171601020f000901eb0110a702000cc72aad09862083efe4f08d139bf6a2f6bb08de92ecfbd506b3fce0fce902f4dbcefec701dfd0c8ff917591e9a48f359fafedc11ff99cdba70ad389c98d09b4c6ebe50984e1aff70391c2a3f70381cb8ffd01f0f4c8e16dc0cfcf5f000501ea01c09ac503000901ea019bbad303000601ea01bef771a4d525e1c71ffdd116d4910e000801ea01b501000601ea01e31ff3220cc706001a01ea01a601000504e0010202020305250618100502310c03010304010114000000080c07182b020315031701100304010127000c04d801c92aaf09862088fcf4c4a3139efe92dc9508dfc4fcefdb06b4ffb0f48702f596fefac901dff498fcdf75a4bdec8135a7edc8af1ffea891e90ad4e2dba309b686ddcb098699d3990392829f99038288c6b301f19af98f6dd288c15a000501bb01c682eb03000901bb019ca4fd03000601bb01d49971b6db25e7c91ffdd116d7df0e000701bb01b7fb02000501bb013eed1ff3220cc907001a01bb01a30100050b8a019d02000ccd2ab3098620939793eccf13a58df2a7c908e2a99cd7e706b784d0e2c302f68ddef2cd01e0bbb8f7fb75c9e6fbe535b8e8fe8b2088befeed0ad894ffcf09b986c19709898a99dd03938295dd038383b39f01f1e7d9eb6df4faa55e000501bb01d1d3b703000901bb019df9d103000501bb0185fedd71dae725f3cd1ffdd116defb0f000701bb01b98702000601bb01811ff3220ccd06001a01bb019c01020000109302000cd32ab9098620a2bec2e99113aea5c1d8d708e6bfccb3f906ba8cc0c89d02f7bfeee6d301e1a6a8f0e57681e4d3bb35d2a28ed52097e1a2b30adda0b69109bdc696c9098db383c30394c287c30384bbd6c101f2daeaf56ea9a4fb64000501e301e38ca903000901e301a0b8cf03000601e301bec37290f92685d31ffdd116e9e50e000701e301bad902000601e3019f1ff3220cd306001a01e30192010200001101321308011805150312020c000000130811041a010f03061501010103281e25000c01ed01d52abb098620a7cbd2bda713b1adb1beb108e7f1dca7ff06bb8f90bfbb02f7fb9ee2d501e1c9f8eeb37694b99bad35dadfe9c3209cecd8f50adef9c8a709bf8688af098eeba6e503958282e50384f98cf701f3819ba356000a01e701e8f4cf03000901e701a1a2f903000501e70186d3e572a2ff268bd51ffdd116edb30f000701e701bb9f02000601e701a91ff3220cd506001a01e7018f01010000171336040b0202020201290a0207030301020101010116000000160702141e02100915021908101502021030000b04ca01db2ac1098613bac580efbf08ec888c849106be9780a59502f9adaed6db01e2b4e8e79d76ccb6f38335f498fa8d20ac8efcbb0ae484fee909c3c5dde109939490cb0396c1f4cb0386b1b09901f3f4acad50000901ba0124faadc104000901ba01a3e1f703000601ba0193cb72d991269ddb1ffdd116f89d0e000701ba01bcf102000601ba01c71ff3210cdb06001901ba01108501010000010700810ff702000ce52acb098613c9ecafec8108f382dbc8af06c3a48ff9ab02fbd69ec2e501e3e6f8dba377a9dddabd369ecdc0b320c5c88d850aecc2d9d709cb8596df099aadc0f5039981dcf50388e4c0a701f5b49e935f000a01b30197b6ff03000901b301a7f5c903000501b30187fdf573b3af26bbe51ffdd1178aa30f000701b301bfcf02000501b3013ff91ff3210ce507001a01b301f601020000000cf92adf098613e8bb8de5850980f7fad0eb06cdbeafa1d70380a7fe9af901e6cb98c3af78e4aba9b136f3b6ccff20f8baae990afdbe8fb309da8488db09a8e0a1c9039e81adc9038dcae0c301f8b481df57000a01dd01d1c9fb03000901dd01b09ced03000501dd0189d2c974e7eb26f7f91ffdd117aeaf0f000701dd01c58b02000601dd01dd1ff3210cf906001a01dd01d7010100000a0c03030723201818121b0201010e000000070315122e03041603160e0301090e26000a01db010cff2ae5098613f1d2dd969309858eaaacfd06d0c69f87b10381da8e8eff01e7b688bc99799ca98187378cefddc92187dcd1df0b82c9c5f509dec3de8d09ad898baf039fc19faf038f8383e501f9a792e951000a01db01e382ed03000901db01b2dbeb03000601db0192af759dfd2789ff1ffdd117b9990e000701db01c6dd02000501db0140fb1ff3210cff07001a01db01cf0101000010041003040618081f04010115062908100000000c0d0427102718032f020a24000a01ba010d832ae9098613f7e2bce1c70987f2ca958906d2cbbef5ed0382d0ee878301e7fda8b7b579c1d290eb379deb93a52191f3bee30b85fbeaa109e1c3c1d909aff9d1f303a0c195f3038ffdf0d101f9f3f3c5018bfa9b9741a7fbcf25eed3b911e7fee709aaa3f905b4b0bf02c5dba1018abcf375c2892796831ffdd117c0b50d94e706b2dd03c7e901dfa574fb418f1ff3210d830ad10a9b0983038101e701a5694d372321150f0b07050301130fc9010101b000250101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block11 (.nil))
      32 2532 0xbd529bb09861de183e8b2a711edb5bed1b1088ee9e2a4ff05f9e794f0bb02daa3a0e1d501cfe1fa87b36cea95a2ad31bbf2b2c31dd791b7f509f2b0bda708df8d95af08b2d9d5e502f584b1e502e69df1f701dfe984a365dea4ed41a7fbcf21f4e1cf64000901b701ec8df903000501b70182e56cc98b238ad51ffdd11586b30e000701b701989f02000601b701a91ff3220bd506001901b701128b020006039801db29c109861df0ab97aee911f6cd8e82bf08938092819105fcef84d69502dbd5b0d5db01d0ccea809d6da292fa8331d5abc38d1de6b3dbbb09f7bbf3e908e3cceae108b782bfcb02f6c4a3cb02e7d6959901e0dc95ad6692cfc35a000501e101869ac103000901e101eeccf702c5dba17cc2cb6cc98b239cdb1ffdd115919d16000701e10199f102000501e1013ac71ff3220bdb07001a01e101050abc01080103010145035411130537010a01011000000005051316070e20171b030c0a0c21000a138a010be729cd09861e8ef9f5a7ed1288fcace4db089bacf1b9b50682fee4a1c902deb9d0bde701d2a2c9f1f16e928ea9af32889de4a11e84f8a2c70a81d2e0ed08eccc95c508bfd4939702f9c4879702eac6dbdd01e2c2b7c166fba4ef5b000501b701a98ca503000901b701f3caf302c5dba17dc2976cc98b23c0e71ffdd115a6f116000701b7019d9502000601b701831ff3220be706001a01b701e101000508db010bf329d909861eadc8d3a0f1129babcbc6f708a3d9d0f1d906898ec3ecfd02e19df0a5f301d3f8a9e3c56f8289d8db32bb9085b51ea3bce9d30a8be9cdf108f5cbc0a908c8a5e6e302fcc3eae302edb7a2a101e4a8d9d567e3fa9b5b000501ba01cbfe8903000901ba01f8c8ef02c5dba17ec1e36cc98b23e4f31ffdd115bcc516000701ba01a0b902000601ba01bf1ff3220bf306001a01ba01c701000502f601b702000bfb29e109861ec1fd91f1c912a7cb8adddf08a9a290c1f1068d9983c9f502e38bb095fb01d586e9d9fd6fccdbf8a332dd86f0ed1eb7eac3db0a92ce96c908fbcb87c108ce86f3eb02fec3d7eb02efacfbf901e5c29b8d68a9dde341a7fbcf22e39fa166000801bb0104fbf29702c5dba17f96eb6cc98b23fcfb1ffdd115cafd17000701bc01a2d102000501bc013be71ff3220bfb07001a01bc01b601000a08dd018729ed09861ee0cbefeacd12b9faa9bffb08b1ceeffa950693a8e395a902e5efcffe8701d6dcc9cbd170bcd7a7cf338ff992811ed6af8ae70a9ce583cd0984cab2a508d6d8c7b70381c3bbb702f29dc2bd01e7a8bda16992b38f5a000501bb0186918503000901bb0180f09303000601bb0196b76ce39524a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb019d01000508dd019102000c8d29f309861eeff39ee78f12c391f8f18908b5e59fd6a70696b0d2fb8302e7a1dff28d01d7c7b9c4bb70f4d4ffa533a9b2a2cb1ee5d1aead0aa1f0ba8f09898a87d708db81b19d038383ad9d02f3d5e5df01e89bceab69c6dde55e000501bb0197c9f703000901bb0183af9103000501bb0180d69d6d99a724b38d1ffdd115ebbb0f000701bb01a7c702000601bb01c11ff3220c8d06001a01bb019001020000118902000c9129f709861efa8dbe8fbb12c9a1d8bcbd08b8c9bfbeb30698b5f2e9bf02e898bfea9101d88ed9bfd77199fe8f8933baadd8a71eefe89bb10aa5a2debb098c89eba308ddf1f7e1038483a3e102f4d0d2cb01e8e8af8769e9cfc964000501b801a39ac303000901b8018583e503000601b80180e16dbdb324bf911ffdd115f2d70e000701b801a8d302000601b801d51ff3220c9106001901b801118802000607b6019729fd09861f89b4ed8bfd12d2b9a7edcb08bcdfef9ac5069bbde2cf9902e9cacfde9701d8f9c9b8c171d1fbe6df33d3e6e8f11eff8abef70aaaae94fd0990c9c0d508e29ae1c70385c395c702f688f5ed01e9dbc0916a9dfa9f5a000501b801b4d3b503000901b80187c2e303000501b80181c0c76df3c524d1971ffdd115fdc10f000701b801aaa502000501b8013cf31ff3220c9707001a01b801fd01010000000c9f2a8509861f9de9abdcd512ded8e784b308c2a8aeeadd069fc8a2ac9102ebb88fce9f01da8889aef9729cce86a733f5ddd4a91f93b898ff0ab192ddd50996c987ed08e7fbeecf0387c382cf02f7fecfc501eaf581c96ae3dde761000501bb01cbf4cd03000901bb018aec8b03000601bb0195cf6ebbdd24e99f1ffdd1168bf90e000701bb01acbd02000601bb019b1ff3220c9f06001a01bb01ed01000505fe01e702000ca32a8909861fa883cb858112e4e8c6cfe708c58cced2e906a1cdc29acd02ecaeefc6a301dacfa9aa9572c1f7968b3486d98a851f9dcf86830ab4c582810999c8ebb908eaecb5930388c2f99302f8f9bcb101ebc1e2a56b86cfcb5e000501bc01d7c59903000901bc018cc0df03000501bc0182c0936edfe924f5a31ffdd11693950f000701bc01adc902000601bc01af1ff3220ca306001a01bc01e60102000001070081000cab2a9109861fbcb889d5d912f18885e6cf08cad58ea38106a5d881f7c502ee9cafb6ab01dbdde9a0cd738cc9b5d334a8cff5bd1fb1fce08b0abba9cad9099fc8b2d108f0cdc29b038ac2e69b02faef968901ecdba3dd6bccb39365000501cf01eee6b103000901cf018fea8703000601cf01959b6fa881258dab1ffdd116a1cd0e000701cf01afe102000601cf01d71ff3220cab06001a01cf01d7010100001105011702043c031d2e01020c12000704b30110d102000caf2a9509861fc6d2a8fe8512f797e5b28308cdb9ae8b8d06a7dda1e68102ef938faeaf01dca5899be973b1f2c5b734b9cbab991fbc93cd8f0abedbef8509a2c8969d08f3be88df038bc2dcdf02fbea82f501eda884b96befa4f741a7fbcf23fab6fd67000901b80191bedb03000501b80183bfdf6fcc8d2599af1ffdd116a8e90f000701b801b0ed02000501b8013deb1ff3220caf07001a01b801d001000502f3010cbd2aa309861feaae96cb9f138ccef3f9f908d7989db7b706aeefd1a8d302f2b2df92bd01de9eb98b8b74b4c2bcd534f4fba79b1fdfe3cadd0acacbee9f09ad87b2e708fdc7ffcd038f82bbcd02ff97ffef01efb4d6fb6ce9b3955b000501bb01a3918703000901bb0197a78103000601bb01d4cd70cab725c3bd1ffdd116c28b0e000701bb01b4d702000601bb01b11ff3220cbd06001a01bb01b70101000010b102000cc12aa709861ff4c8b5f3cb1392ded3c5ad08d9fcbd9fc306b0f4f1978f02f3a9bf8ac101dee5d986a774d9ebccb93585f6dcf71fe9fab7e10acdfe92cb09b08796b30980b8c691039082b291038092ecdb01f081b7d76d8ca4f941a7fbcf24aee1d311e7fee709aaa3f90598fbd502c5dba10184ff9170eec325cfc11ffdd116c9a70d94e706b2dd03b5e301dfa574fb3ec51ff3220cc10ad10a9b0983038101e701a5694d372321150f0b070503011310b0010201be003d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,1,true⟩],1423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block12 (.nil))
      25 2534 0x13cb02000b8f28f509861caeb8c4b0a51182a1f5e9e30c93f3d494d907de8fb5c7ad05d68ba7a3a102ca8591ed8f01c6838adb8967dd85ce972f9382c6b91ca581c3ef09b780c1a508aad186bd0880a883bf02e3c5d7bf02d5b8819501d5a9e7d961000601c1018df7f320a99f9d13b2acab09e0d7e704cf84bb13000501c1019abf6cc98b21b88f1ffdd11488890d94e706d88303858d01e9bb74fb37cb1ed1230b8f23001a01c101ca01000501c101bf02000b9328f909861cb8d2e3d8d11188b1d5b5970c98a3bd81b507e0f3d5afb905d890c791dd02cafbf1e59301c6caaad6a56882aeddfb2fa3fdfc951caf98b0f309bab2e5d108add0ea89088398ca8302e4c5ce8302d6b2ee8101d5f6c8b560000601c101a7c2e720b4efe913b9a9bf09e4998b04d0d98f13000501c101c5836cc98b21c4931ffdd1148fa50d94e706dab703869901ea8f74fb37df1ff3230b9323001a01c101be0102000013b902000b9528fb09861cbddff3ace7118bb9c59af10c9abbb1b7e307e2a5e5a3bf05d9939788fb02cbb7a1e19501c6edfad3f3689583a5ed2facbbd7831cb4a3e7b509bc8bf7e708af90dbef0884d0eda502e585c9a502d6f0a4b701d69cf8e366000601d901b4a8a120bad88f13bce88909e5f9dd04d1c3b902c5dba176daa56cc98b21ca951ffdd11492f30d94e706dbd10386df01eab974fb37e91ff3230b953b001a01d901b80102000006011704080f011618010117190216011016000801db01ad02000b9928ff09861cc7fa92d5931191c9a4e6a50c9eeb9aa4bf07e58a858bcb05db98b6f7b702ccae81d99901c7b59acf8f68baacb5d12fbdb78cdf1cbebad4b909bfbe9c9308b290bfbb0887c1b3e902e685bfe902d7eb91a301d6e9d9bf60000601db01cdf39520c6a8db13c3e59d09e9bb8104d3988d13000501db0184e96cc98b21d6991ffdd1149a8f0d94e706de850387eb01eb8d74fb37fd1ff3230b9923001a01db01ac01000509c301120a18130510050201170118020a0504041212000701d501139b02000b9f298509861cd7a1c1d1d5119ae0f497b30ca5b2f7c7c907e9a0b4e7dd05dea0a6dd9102cde091cd9f01c8a08ac7f968f2aa8da72fd6f09da91ccddcf7ff09c4c9d2d508b6d094ed088bea9dcf02e7c5b1cf02d9a3b4c501d7dceac961000501d40147f4a3c320d7e1cd13cea0fb09eedcf704d5d78b02c5dba177c4cf6cc98b21e89f1ffdd114a4f90d94e706e1d30389bd01ec8b74fb389b1ff3230b9f3c001a01d401050cb4011708051c13011817123204020c0d000a0ddc010ba7298d09861cebd680a2ad11a780b3ae9b0cae92c9a18107eee8f4b7f505e2aae6ba8902cfcdd1bda701c9aecabeb169bcfcacef2ff8e788e11ce28ad28709cbae9bad08bccfdc850891cbaad702e9c59ed702db998e9d01d8f6ac815d000601c101b89cb920ef82e512f887e10b000501c101d980b303000501c10199d76cc98b2280a71ffdd114b3b10d94e706e6bb038bd501edb374fb38c31ff3230ba723001901c10113830101000012f902000bab299109861cf5f09fcad911ad9092f9cf0cb2c2b28ddd07f1cd94a08105e4b086a8c502d0c4b1b5ab01c9f5eab9cd69e2a5bcd33089e2bebd1ceca1bf8b09cee0bfd908bfcfbfd10894bbf19b02eac5959b02dc93fb8901d9c38cdd67000601c101d0e5b520fad3b112fee1bd0b000501c101dad58703000501c101c49b6cc98b228cab1ffdd114bacd09a6a306b2dd038ce117000601c101d71ff3230bab06001a01c101f801000501c101f302000bad299309861cfafdaf9eef11b09882dfa90cb4daa6c48b07f2ffa4948705e5b2d69fe302d0ffe1b1ad01ca99bab79b69f4fa84c53092a099ab1cf1acf5cd09d0b9d1ef08c18fb1b70895f494bd02eb8590bd02dcd1b1bf01d9e9bd8b60000501c10145dd89f32180bbd713828eab0c000501c101dbbfb102c5dba178d9bd6cc98b2292ad1ffdd114be9b09a7f506b2dd038da71f000601c101e11ff3230bad06001a01c101f201000506a401e302000bb3299909861d8aa4de9bb111b9afd290b70cbba283e79507f795d3f09905e8bac685bd02d2b1f1a5b301cb84aab0856aacf7dc9b30abd9a9f51d80cf999309d5c588b108c5cf86e9089a9cfea302ecc582a302de89d4e101dadcce9560000601d10181f7ad2191f4c9138c94f50b000501d101ddfeaf02c5dba17999a36cc98b22a4b31ffdd114c98509aceb06b2dd038ef91f000501d10138ff1ff3230bb307001a01d101e20102000008250318090f16010706240216010e140008039301c302000bbf29a509861da8f3bc94b511cbdef0f2d307ffc2b3a8bd05eecaa5d0f102d596918dbf01ccda8aa1d96b9cf38bc730decbcb891d9f93e09f09dfdbf5b508ceceb1cd08a2eed1ef02efc4e5ef02e0fa9ba501dcc2f0a9018bfa9b9746cbd2a121b4e6ad13a0a2896b000501bb01e2fcab02c5dba17a98ef6cc98b22c8bf1ffdd114ded909b6d706b2dd03929d1f000601bb01bb1ff3220bbf06001a01bb01c20102000001070081000bc929af09861dc2b58ab9a311db869fef950886bd82ecdb05f3d7b5a58702d7bf80f9c901ce8c9a95df6bfa99f38131898091af1db8ccf0e909e899d0a308d68deacb08aa88829902f284ce9902e3adabb301de82e28f64f5cfc165000501d701d1efeb03000a01d7018ffd02000501d70183996cc98b22e6c91ffdd114f0df0e000701d70194fb02000601d701ed1ff3220bc906001a01d701a9010100000202010101010112060513018b0102172707020301141b000704b00112a502000bcb29b109861dc7c29a8db911de8e8fd4ef0887ef92e0e105f4da859ca502d7fab0f5cb01ceafea93ad6c8ceebaf33191bdec9d1dbdd8a7ab09e9f2e2b908d7cddcb108abc0a5bb02f2c4c9bb02e3eae1e901dea992bd658788b35f000501ba01d7d89103000901ba01e7faa703000501ba0198bb6cc98b22eccb1ffdd114f4ad0e000701ba0195c102000501ba0139f71ff3220bcb07001a01ba01a401020000129b02000bcf29b509861dd1dcb9b5e511e49defa0a3088ad3b2c8ed05f6dfa58ae102d8f190edcf01cef78a8ec96cb297cad731a2b9a1f91dc7ef94af09eda586e508dacdbffd08aeb0ebff02f3c4bfff02e4e5ced501def5f39965a9fa9764000501b701e3a8dd03000901b701e9cefb03000501b701c2ff6cc98b22f8cf1ffdd114fbc90e000701b70196cd02000601b7018b1ff3220bcf06001a01b7019a01020000000bd129b709861dd6e9c989fb11e7a5df85fd088c85c2bcf305f7e1f581ff02d9acc0e9d101cf9ada8c976cc4ec92c931aaf6fce71dccfacaf109eefe98fb08dc8db1e308afe98fa102f484bba102e5a3858b01df9ca3c765bbb38941a7fbcf21e9918311e7fee709aaa3f904eab9a502c5dba17bd8a16cc98b22fed11ffdd114ff970d94e706b2dd03979301dfa574fb3a951ff3220bd10ad10a9b0983038101e701a5694d372321150f0b07050301131295010101ba002f0101000100
      (by decide) ⟨711, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xfd10222151b140103050c020401010c1000051601cb021420060a183014040d01070201010e1100052c01c90100050601a70100050601a301000520019f02070101181102050f040517012f0d0109010212050200000f931b0005060183020100000f810700052101f5021301010303010f071a5b050c0504020210050ef31600052d01eb0100050601e30100050601dd0100052101d70202011804041414110401011914100c0110050ed5020300000ec31c00050601bb0100050601b70100050601b5020100000ea902060202030101102018482c0404131904110412050ea702032000430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block14 (.nil))
      36 240 0x119f02000506019302010000118b0700050601ff0100050601f10100050601e90100053801db0214030101140a122f2905031602010e0510d91400051901d3021203041704092f101818080d02020e0510d11400052501b90100050601b30100053301a9020b080615041206142e060f1011010e0510a70203000010a502200329380f09180606010b010c28000522019f01000506019502010000109102130f0a18181304290403010c010c0e05020000108702072709210802020101011812040e01010702010114050200000ff9021a060338091b1d16010116030c050ff7020300000fdb02015200470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1361,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block15 (.nil))
      36 244 0x13cf0200050601c10100050601bb0201000013af021106170215020f040d0e0218160302150101120513ad1e000517019f02060c1f04131d1904140d0b010c05139b02030000138702031f300710010b24011601020c0513852900052501fb0100050601f70100050601e50100054901c502061b1a0b19041501080512c30e00051701ad02140e0802020201300e0901010c0512ab1200051901a702720509210714041104031c1402170e0512a502030000129d1a000506019901000506018f0201000012810700051e01e5020301060e140a2d0718180c0103010602100502000011c90201000011b902012100450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1361,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 232 0xfd102250c0421040401021811060a0a020103101400051601cb0213060118042916023102090205091000062801c90100050601a70100050601a30100051c019f0204040314190b030d601107390f010e050200000f93170005060183020100000f810700051f01f50204040311480401170318100601020e050ef31400052d01eb0100050601e50100050601dd0100052101d702070508030d20100c300b0c010b06070110050ed5020300000ec31c00050601bb0100050601b70100050601b5020100000ea9020303010204041a013b0121035c4c0b010b0212050ea702032000430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1361,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block17 (.nil))
      36 245 0x119f02000506019301000506018b0201000011810700050601f10100050601e90100053901db021103140413042f01010b1e0716030e0510d91400051a01d3020314041104031801860a18020f05030e0510d11500052701bb0100050601b30100053701a9021d14160125050501191a080803010201100510a70203000010a5021d03223304010401010e200b0d030e2c000526019f010005060195020100001091021204011a182b02030c1d0301020a04040305120502000010890213062a0903012e0101181e030a02020210050200000ff902010623040801303c040107010c050ff7020300000fdb02015200470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1361,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block18 (.nil))
      36 258 0x13cf0200050601c30100050601bd0201000013b10201022d100d770217220703060c0513ad1800051f019f021d030d050618180d040202010101200808090f011405139b02030000138702301a0a06080a0707200d050412010e0513853300052b01fb0100050601f70100050601e50100055301c70209040d0a02110402180118090d030e0512c31400051b01ad020a0e0d170b2a04031701180c0a010101100512ab1600051901a7020b0b0d0e1317041304032f0314030e0512a502030000129d1a000506019901000506018f0201000012810700051e01e5021702121d021811071713060207040408100502000011cb0201000011b902012100450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block13 (.cons rankEight1155Head1307component_03Block16 (.cons rankEight1155Head1307component_03Block19 (.nil))))
      17 1057 0x1b40012e04012d02011f13070905020c0019400115910200050601fb0100050601dd02010000149d0201000013fb02120419131c1406010e08270c0c05021d001708b9010ad728bd09861b9fc98dfbbd10acc5bbca8b0bd6d698a2d107b793f8968505b9c1e998d903f29cddb69b02bd86d2dcd702aaf7d1d3dd01be9dcb9e810187f0c8839363d2c5f19f2da5c2d6b11b96c1cdb70987c0c4bd0880d4949507d880a88702d5c6dc8702c8808dad01ccf79dd15d93a4df44a7df9b1f86b6f512d0d49309e18dcd05fbacbb02d4d59571c7876d86ad60af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a370a935b31ed1270ad701b2001901d001158d0101000014f702000add28c309861baef0bcf7ff10b5dd8afb990bdd9df5c5db07bbaaa7f29705bcc9d8feb303f4b4d1ecc902beb8e2d0dd02ac9fcadadf01bf88bb96eb648ac3c8f52dbefbe6fb1ba5e3f0fd098ccbfaff088593e9c707dca991ed02d786cded02c9b8b0cf01cdeaaedb73000501d00144ce8fc91f97efe712db8ff109e6cbaf05fed9a902d694c77286ed6dc3cf60e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a170a935d11ed1260add3f001a01d001f601000501d001d902000ae528cb09861bc3a4fbc8d710c1fcca92810be5fdc79f9307c0f2e7c2af05c0d498dbab03f7a9ed8ab102c0a6a2c0e502adffc1b9b701c096fb8da364d595e8bd2de0f2d2b31bba91cb850993b0c3d7088b93b0df07e28a9ef502d986baf502cbae8aa701cf83f0936c000601ca0181a5b11faf90ff12e98a9909edf3870683959102d893df72dbf56e95a761adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c970a935f91ed1260ae53e001a01c701d801020000149902000af728dd09861bf19b88be9d10ddc3b8a5ab0bf9d4df88b107cdb5f6d6e505c9ebe88cb903fdf1caadbb02c4bcd29cf701c2d7caf7e165fd8eefbf2ead9e84911be7f8b5d709a2d2e79d0898d2b0f507ef84dca702ddc690a702cfd6f48d01d1dda3b16c000501ec0145f4b6bb1fe3bbd51388bdb309cbd08f04c588c302cee7a7749ba76cc98b20eff71ffdd113dce10d94e706c9cb02fec501e5c374fb36d31ed1240af73c001901ec011498010200000503010c210318181503180c01010a0110000000100110081c09572e0101030c09180316102b000a01c5010b8128e709861c8adcd6e38b10eceae7a1ed0c84cca5989707d4b0c69b8305cef8f7e0cf02c6e5c2898101c489daebe766dab5d6f92ed7d2cab71c81b1c6a109ab90c28b08a091e9f307f69e8cd102e085f8d102d28a849b01d39d9597018bfa9b9746b4b1dd2080c5931399f6a509d4b3a904c99c9502c5dba17585d16cc98b218e811ffdd113eee70d94e706cfcd0381a301e79574fb37851ed1230b810ad10a9b0983038101e701a5694d372321150f0b070503011313f7010101bb001b0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2305 0xda32ae7098613e7e493c6990980d0b7b79706cda1b197b303809ae7e7dd01e6c3a4d7eb78e099a7f536f1c5d7fb20f7a9e7fd0afd8df7ff09d9d9bec709c6fe8693039df394ed0397d4d7b101f8abbfdb52000a01b70187d9b303000901b701a5d5f503000501b70189cded69edf527f6a31f97af17fa950af1db069ea303b68318000b01b701a301001a01b701e701000813ae01000dad2af1098613f6dac993d70987b4e788f906d29e98b19d0382bca2add301e7f0fb81e579bb95e2bb379af2cfd5219091c9b30b85b0c39109e180fbc909ce97b6bd03a0aafec3039a87e7bf01f9e6cbf552000901dd0125a3cf9d04000901dd01b48bcf03000501dd018ab5c378bd872894ad1f97af188c9b0f000701dd01b8cd02000b01dd01ad01001a01dd01d9010100001b041d1827060b101102031307010e0000006c07031a0513181402022c0411080e26000a1497010db92afd09861488cf89bdbb098fc6ed84d506d89aade9e9038597cf81c701e9c1afb4917aa8ab8f8f37ccc292c121adf4bea70b8fa6ea8d09e9e3c4e509d6e98a8903a3a196f7039cf8ae8301fbc78de151000a01b601f7efd703000901b601b8f9d303000601b601b1f779a9ab28b8b91f97af18a1ef0e000701b601bbd902000b01b601b901001a01b601c901000505c701c702000dbb2aff0986148bcd9499e10990f4c3aecf06d999dc88cb0385d1c18fc501e9e48dbcc37abac4819d37d4e4ddd321b2efd1e50b90fac5f709eb9ed0ff09d8a1adab03a3dfc5d5039db5e4b901fbecc3b354000501b3010502e501fd9bf503000901b301b9e1a903000501b3018bc6d579bbb128bebb1f97af18a5bd0f000701b301bc9b02000b01b301bb01001a01b301c601000606ef01c52b890986149ac3c9e79f0997d8f380b106de96c3a2b50387f2fbd5bb01eb91e3e6bd7b95c0bbe337fe91d5ad21cbd7b39b0b999d918909f2c68e8109dfbaddd503a697afab039fe8f4c701fda7cfcd0188bad7e93fd78fb12497f98b5d000801b20105bde7d704000501b2018caeab7a95cf28dcc51f97af18b7c30d94e7069ea303bee518000b01b201c501001a01b201b901000601b201cd2b91098614a6bbf4d8b7099d8fcca89906e293fc9dbd0389dac48db301ec9cdc88857bdea4849b389f9c81f521dfc481930b9fec80b109f8b2bee909e59beadd03a890eaa303a1dece9f01fad2aef973d685db3fd78fb123e7985b001301ac0181a369edf528f4cd08000701ac01949502000f01ac01210dcd03001a01ac01af010006088b01d32b97098609a198cfa68706e59286f9e3038b889ab7ad01ed84f6a19b7c94eedac538b883e3ab21eeb5bbcd0ba4e793ef09fce3e3b709e9c4d4c303a9cbf6bd03a396f1c145000601af0189898503001a01af01bfbd69edf52986d308000701af01998b02001101af01d301001a01af01a7010100000fa102000dd92b9d098609a5a1d2a3f506e89091d689038cb5f0e1a701eded90bab17ccbb9b0ef38d0ebc4e121fda6f6870ba9e2a7ad0a8195888509ededbea903ab8782d703a4cf94e34f000601af01bc8caf03001901af018dfdd769edf52998d909000701af019e8102001101af01d901001a01af01a0010200000f9902000ddf2ba3098609a9aad5a1e306eb8e9cb2af038de3c78ba101eed5aad3c77d8284879938e9d3a697228c98b0c10baeddbaeb0a85c6acd309f296a88f03acc28ef103a687b8854f000501ac0174ef8fd904001901ac018ebbf169edf529aadf09000701ac01a2f702001101ac01df01001a01ac019801000602db01f12bb5098609b5c5de9bad06f488bcc7a10391ecca898f01f18df99f897ea5e48a9739b48acab922b8ecdfef0bbdcef5a50a92da9abd09ff90e5c103b0f3b3bf03aab0a1eb45000601af018899d703001901af018ff6bf69edf529e0f109000701af01b1d902001101af01f101001901af010f83010100000efd02000df72bbb098609b9cee1999b06f786c7a3c703939aa0b38901f1f693b89f7edcaee0c139ccf2abef22c7de9aa90bc2ca88e30a978bbf8b0a83b9cfa703b2aebfd903abe8c58d50000601a601bb9d8103001a01a601b4d969edf529f2f708000701a601b6cf02000f01a601200df703001a01a601fc01000506c2010dfb2bbf098606f985a3e18b03948e84cf8501f2bbcfc9837f80e0c4dd39ddb7c29322d1d4c1a50bc5f1c0b70a9a81d7bf0a86aa95eb03b3ab9d9503ace3b1f940000601a601dd9f9d03001a01a601de9569edf529fefb08000701a601b9f302001101a601fb01001a01a601f701000501a6010dfd2bc1098606fa84d1ffed0394c7f6dd8301f2deadd1b57f92f9b6eb39e5da8da522d6cfd4e30bc7c59ca10a9bbce3d90a87e2b98d03b3e9cbf303ada0e8af40000501a70176eea0ab04001901a70190f2f369edf52a84fd09000701a701bbc502001001a7010dfd02001a01a701f501000601a701892bcd0986078080e7b8b90397a3a3b0f701f4aee283e10180808ee3bf3a97a9d09122f4b2c9d70bd1bbc39d0aa49facf50a90b48cd903b6dfe4a703b091aef340000501a70177d4a6ff04001901a70191efa769edf52aa98909000701a701c5b102001101a7018901001a01a701e701000503ea010e932bd709860784fdced2a30399c4ddf6ed01f5dcb8addb0180db8b9e853ac0d6c7eb238d9aab8d0bd9de8eaf0aabc6e9f70a97cdbd8303b997cdfd03b2c4bf8141000501a80178a9acc504001901a80192d6fd69edf52ac79309000701a801cdcb02000f01a8011f0e9303001a01a801dd01010000010700810ed102000e9f2be30986039ca08acae101f7acece0870181c8a0cad93af2a68ad723aafda0810be3d4b5ab0ab4a9b3930aa09f90cf03bc8de6b103b5b585c501bf85ae93798fb3993fd78fb1550005019b01af849903000d019b0193d3b169edf52aeb9f090007019b01d7b702000f019b011e0e9f03001a019b01d001020000000ea72beb098601f8b7e581cf0182918493913b93b0b79f23bee9edf90beaa3a4d30aba95e3fb0aa6809dd703be87a1a903b7aadf9d01bf95b2ed79d3b7d13fdcbbcf1cf986ff11b0bee7098cb9870491a5c902bdc9df0194a6a969edf52b83a71f97af12dae90bddff069ea302eaed01d9db728533eb1f8d1d0ea70aaf0a9b0983038101e701a5694d372321150f0b07050301130ec70101019e003f0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block21 (.nil))
      32 2788 0x11b102000cab29ef09861ed7e6c5e7a712b4d790a4b108af9bfbe1ff0691c7dae1bb02e589a9a0d501d69f98e0b3709cc3e9ad3381aabbc31ecdccd6f50a99eef2a70981ffe2af08f0cdc29b0380d5a0e502faef968901e6e6ada368f4abed3fd78fb122fc8ecf67000801b70104ffb8f902bdc9df7ff1e56fa881258dab1f97af16a1cd17000701b801afe102000601b801d71f8d220cab06001a01b801b001000604ae01af29f309861ee1e0949afb12bad3a5dcfd08b1f7a8b5f30693c6b79eff02e5fd8dbcd101d6e4d4f19770c0f5cdc93391efd1e71ed7c2fdf10a9d96a9fb0984f5fae308f3be88df0381d1fea102fbea82f501e7b198c76996ae895a000501bb0187ba8303000901bb018188a503000501bb01809ba16fcc8d2599af1f97af16a8e90f000701bb01b0ed02000501bb013deb1f8d220caf07001a01bb01a901010000118f02000cbd2a8109861f84c9e6cfe112cfc5f0e38708bbb784dbc9069ac1faf6ad02e992ac9ec301d8d7e7abf571c0a3ecab33cbe1dfe51efaa186a30aa8e0ace1098f93d09908fdc7ffcd038586c5b302ff97ffef01e9b790856a8db5eb64000501bb01af91f903000901bb0186ddff03000601bb01acb370cab725c3bd1f97af16c28b0d94e7110005139401d701000601bb01b11f8d220cbd06001a01bb018e01020000118702000cc12a8509861f8ec3b583b512d5c2869bd308be92b1afbd069cc0d7b3f102ea8690babf01d99da3bcd971e4d5d0c733dca6f6891f8497ad9f0aac87e4b5099289e8cd0980b8c691038683a2ef038092ecdb01ea81fba96aafb88764000501b801babdad03000901b80188adab03000501b80181d5ef70eec325cfc11f97af16c9a70d94e7120005139301e301000601b801c51f8d220cc106001901b801118602000608fd01c72a8b09861f9db9ead0f312debca6b0c508c29bb4adab069fbee2909702ebb3e6e4b901da85bdd5ef729ba0a6f133f58ed7bf1f9388e7d90ab182f7f30996bb8d9b0984e1aff70387beaf890381cb8ffd01eaf29c9f6ae2bbb15a000501bb01cbbebb03000901bb018ae4ad03000601bb01948971a4d525e1c71f97af16d4910e000801bb01b501000601bb01e31f8d220cc706001a01bb01fb0101000010f902000cc92a8d09861fa2b6d1eadd12e1bab18ceb08c3c98ad7a506a0be90aef902ebedd8f2b701daa89bdea172adb998ff33fdb1a2d11f9883fb970ab2d6d3dd0997f699b5098699d3990387fcdde7038288c6b301eb97d1f16af3bcbf64000501d301d1949503000901d3018bcc8303000601d301a8e771b6db25e7c91f97af16d7df0e000701d301b7fb02000501d3013eed1f8d220cc907001a01d301f80102000013030101220c020e0f0e0233160101011016000807c501f102000ccd2a9109861facb0a09eb112e7b6c6c5b708c6a4b7ab9906a2bcececbd02ece1bd8eb301daedd7ef8572d1eafd9b348df6b8f51fa1faa2930ab5fe8bb1099aecb1e909898a99dd0388f9bba3038383b39f01ebe2bd956b95bedb5e000501bb01dcbfc903000901bb018d9baf03000501bb0182d2a371dae725f3cd1f97af16defb0f000701bb01b98702000601bb01811f8d220ccd06001a01bb01f001000501bb01e702000cd32a9709861fbba6d5ebef12f0b0e6daa908caadbaa98706a5baf7c8e302ee8f93b8ad01dbd5f2889b7388b5d3c534a6de9aab1fb0ebdccd0abaf99eef099f9dd6b7098db383c3038ab4c7bd0384bbd6c101ecd2de8b6bc8c2855e000501bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc01e60102000010e302000cd52a9909861fc0a3bd85d912f3aef1b6cf08cbdb90d38106a6baa5e7c502eec985c6ab01dbf8d090cd739acec5d334af80e5bd1fb5e6f08b0abcccfad909a0d8e2d1098eeba6e5038af2f69b0384f98cf701ecf893dd60000901c00123f396b104000901c00190ba8703000601c001a59b72a2ff268bd51f97af16edb30e000701c001bb9f02000601c001a91f8d220cd506001a01c001e20100080a9c0110d902000cdb2a9f09861fcf99f2d39712fca991cbc108cfe493d0ef06a9b8b0c3eb02eff6dbf0a501dce0eaa9e373d1999bfd34c7e8c6f31fc4d8aac50ac1c88e9709a58a879f09939490cb038cae82b50386b1b09901ede8b4d35b000a01b9018497bf03000901b90192f18903000501b90183e3b572d991269ddb1f97af16f89d0f000701b901bcf102000601b901c71f8d220cdb06001a01b901d8010006038901e52aa909861fe889f6d4a9138b9fc798ff08d6c8c3a2d106aeb597ddd502f29896b69b01de8ec0d3dd74ac95d6c334f195becd1fddc08bfb0ac9ead9a909acb1c4a1099aadc0f5038ee5ec8b0388e4c0a701efa3c0ed56000a01d001a0c48103000901d00196f7b703000501d00184cb8b73b3af26bbe51f97af178aa30d94e7069ea303bfcf18000501d0013ff91f8d220ce507001a01d001c701010000040e0507090918121b03090f1701120303011218000708c80110a702000cf92abd098613a98cb2b3fb08e491a2c69506b8aee691a902f6db8bc28701e0e9eda7d175e28ecbcf35c3efae81208f8fcee70adaafefcd09bb80bea509a8e0a1c90393d5bfb7038dcae0c301f299d9a155000a01b301d99d8503000901b3019f849303000601b3019ab774e7eb26f7f91f97af17aeaf0acfa1069ea303ab9917000b01b301f901001a01b301a6010005078d010cff2ac3098613b286d2c8ed08e89aa5c48306bbacf0edcf02f888e1ec8101e1d287c0e77698d9a1f935dcd78fb7209e8189a10adfab838b09bfb1e2f309ad898baf039590cbd1038f8383e501f389fa9751000a01b301ea9e9303000901b301a1bb9503000501b30186d8d1759dfd2789ff1f97af17b9990ad497069ea303acdf18000a01b3010cff02001a01b3019d01010000000d832ac7098613b882e881b908eaf5d297f706bdabcdab9302f8fcc687fd01e297c3d1cb76bd8b869535ed9ca5db20a7f7b09d0ae2d2badf09c2a7fba709aff9d1f303968da98d038ffdf0d101f3d4e5bb57000a01b701f5c9c703000a01b7018ac102000601b701828d75c2892796831f97af17c0b50ad7bb069ea303ade317000b01b7018301001a01b70197010103000602ed01000d852ac9098613bb80f2dddf08eca3a8c1f106beaafbc9f502f9b6b895fb01e2baa1d9fd76cfa3f8a335f5bef0ed20acf2c3db0ae4a696c909c3e387c109b1b1f5950396cbd7eb0390bba78701f3fa9b8d52000a01b601fb9fa103000a01b601f29702000501b6018796eb75d48f279c851f97af17c4830ad98d069ea303aea518000b01b6018501001901b6011093010100000ff102000d9d2ae1098613dee9f3b1a708fcc7b4b9a906caa3a6bb8d02feed91bde301e5db8abed578a9ced1cb36d8ddf6c520e8b8adc30af892e4c109d5a899f909c2d59cad039cb888d303969cb48f01f7bb9ee55b000901ba0124f6f98d04000901ba01a3a3cb03000601ba018fd369edf527e49d1f97af17efab0aece5069ea303b4bd17000b01ba019d01001a01ba01f001020000010700810feb02000da12ae5098613e4e688e9f308ffa2e18d9d06cca282f8d102ffe0f5d9df01e6a0c6cfb978ce80b5e736e9a38ce920f2aed4bf0afbba9c9509d89eb2ad09c5c5e2f1039db4e68f039797a0fb01f8868a890188bad7e93fd78fb125828ed111af8499098cb98705a4efe702bdc9df0189b98f69edf527f0a11f97af17f6c70af089069ea303b5c101d9db728533eb1f8d210da10aaf0a9b0983038101e701a5694d372321150f0b07050301130fea010201bd003d0101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block22 (.nil))
      27 2270 0x219170116025f100107060b2003130310000000202b0f040301012f010f040401010e23000a0c98010bcf299309861cf2f9bac39b11abafa38edd0cb1a1e29ce707f0e6f8d89305e3e58bda9f02d0a2a89db101c9e1b1deb769d7cae8a93084f3bb871ce9abd6d109cde3f29b08bee1b18308aeb0ebff02eaa0bb8102e4e5ced501d9ad89e762e5f8e961000501bd01f7a8a303000a01bd01988502000501bd01b88169edf522f8cf1f97af14fbc909c310000512800196cd02000601bd018b1f8d230bcf06001901bd01138502000602fe01d1299509861cf7f6a1dd8511aeadadeb830cb3b2d7ccb907f294cf828d05e4e4b9f98102d0dc9aabaf01ca848fe6e969e9e3dab7308d9686991ceea6ea8f09cfb7ce8508c09cbd9d08afe98fa102eadee9df02e5a3858b01d9d2bfb962f6f9f73fd78fb120fcfdfd68000901c101daffdb03000501c101ccdf69edf522fed11f97af14ff9709c5b9069ea303979317000601c101951f8d230bd106001a01c101ff01000a02f801d5299909861d81eff090d911b4a9c3a3cf0cb7d4c2abdd07f4effbd68105e6e396b6c502d1cffec7ab01cac9cbf7cd6a8e95bed3309ddb9cbd1cf89d918b09d2df85d908c392d5d108b2d9d5e502ebdbc79b02e69df1f701da9daadd6398fc9360000501b70188a9b103000901b701dccf8702bdc9df78f69b69edf5238ad51f97af1586b309c8dd069ea303989f1f000601b701a91f8d230bd506001a01b701f501010000000bdb299f09861d90e6a5de9711bda3e3b8c107f8f8fed3ef05e9e1a192eb02d2fdd4f1a501cbb1e690e36ac4e094fd30b6c2fdf31d878ecbc509d7da999708c7c3fa9f08b782bfcb02ed96d3b502e7d6959901db8dcbd363cbffbd61000501bb0199aabf03000901bb01df868902bdc9df79b4b569edf5239cdb1f97af15919d09cdd3069ea30399f11f000501bb013ac71f8d220bdb07001a01bb01e50100090ad2010be729ab09861daed390f99311cf98a3e2a508818b84cfcb05efddb6cbb702d5d981c59901cd829ac38f6bb1f5c1d130e892c0df1da4f1c0b909e1d0c09308d0a6c3bb08bfd4939702f08cebe902eac6dbdd01dcee8dbf64b286915b000501d201bbacdb03000901d201e3f48d02bdc9df7ab0e96ac2b523c0e71f97af15a6f109d7bf069ea3039d951f000601d201831f8d220be706001a01d201c701010000030104010f09141b61130506281802011016000704d10112ab02000bf329b709861dccbffc948f11e18ce48c8908899d8acba705f5d9cc848302d8b4ae998d01ced2cef5bb6c9f8aeea53199e283cb1dc2d4b5ad09ebc6e78f08d9898cd708c8a5e6e302f383849d02edb7a2a101dececfab65988ce55f000501b701ddaef703000901b701e8e29102bdc9df7bad9d6baed923e4f31f97af15bcc509e1ab069ea303a0b91f000601b701bf1f8d220bf306001a01b701aa0100050abe010bfb29bf09861de0b398fbb711ed858efda1088ed3e3f38f05f9d784ff8b02da9bf6d18501cfddc797836ce7eeb6dd31baecb0931dd6c183a509f295d6b708def5bdbf08ce86f3eb02f4fcbf9502efacfbf901dfe4a5f365dc919d3fd78fb121f485df63000901ba01ec80e903000501ba0180956bf6f123fcfb1f97af15cafd09e7f3069ea303a2d117000501ba013be71f8d220bfb07001901ba011297020005039901fd02000c8729cb09861dfea08496b311fef9cfa7850896e5e9eeeb05ffd39ab7d702dcf7a3a4f901d1adfbc9af6dd583e3b131ecbbf2ff1df4a3f89909fc8bfdb308e7d886db08d6d8c7b702f7f2d7c902f29dc2bd01e1c4e7df66c297f15e000501df019687fb03000901df01f0eeed02bdc9df7cfcc96ce39524a1871f97af15e0d109f1df069ea303a5f51f000601df01a31f8d220c8706001a01df01fc010200000701010e041d01291f110903070d0e000000081008290107122a1e0c020b0c24000a07ac010c8d29d109861e8d96b9e3f11287f3efbbf7089aeeececd90682d1a593fd02dea4f9cef301d29695e2c56e8bceb9db3285a3d4b51e8395b2d30a818790f108ec89aba908db81b19d02f9ade3e302f3d5e5df01e2b588d566f59b9b5b000501ba01a7898903000901ba01f3a5ef03000501ba01bae36d99a724b38d1f97af15ebbb09f6d5069ea303a7c717000601ba01c11f8d220c8d06001a01ba01ef0101000011e702000c9129d509861e97908897c5128df084f4c3089dca99c0cd0684d081d1c102df98ddeaef01d2dbd1f3a96eb0809df73295e8ead91e8d8bd9cf0a84aec8c508eeffc3dd08ddf1f7e102faaac19f02f4d0d2cb01e2fff3f967979db764000501bb01b2b4bd03000901bb01f4f59b02bdc9df7de49f6dbdb324bf911f97af15f2d709f9f9069ea303a8d31f000601bb01d51f8d220c9106001a01bb01e6010203000801bb019729db09861ea686bde5831296eaa589b508a1d39cbebb0687ce8cade702e0c6b494e901d3c3ec8cbf6ee6caf4a132aed0cc8f1e9bfd94890a89a9dc8308f3b0e8ab08e29ae1c702fbe5cdb902f688f5ed01e3f094ef67caa0e15a000501bb01c3b5cb03000901bb01f7ac9d03000501bb01a2b96df3c524d1971f97af15fdc109feef069ea303aaa517000501bb013cf31f8d220c9707001a01bb01d901000801bb01000c9f29e309861eb9f9daccab12a2e2cffacd08a789f5e6a3068bcbc5a8ef02e2adfccce101d4cee4ae876fafaebcd932cfdaf8d71eafe9e2810a8ff8cbab08f99d999308e7fbeecf02fddf88b102f7fecfc501e585ebb7688ea5995c000501be01da8cb303000901be01facaf502bdc9df7ef5b16ebbdd24e99f1f97af168bf90a85b7069ea303acbd1f000601be019b1f8d220c9f06001a01be01c9010100000107008111c102000ca329e709861ec3f3a8ffff12a8dee5b39908a9e5a2ba97068dcaa1e6b302e3a1e0e8dd01d594a0beeb6fd3e0a0f532e0a08efb1eb9e088fd0a93a082ff08fc93b1c708eaecb59302fedbe5ed02f8f9bcb101e5d0d6db68b0a7b53fd78fb122e5b7e711af8499098cb98704fc9aa102bdc9df7f9eed6edfe924f5a31f97af1693950d94e7069ea303adc901d9db72853daf1f8d220ca30aaf0a9b0983038101e701a5694d372321150f0b070503011311c0010201c100350101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block23 (.nil))
      28 2398 0x107008114f902000b8128c509861bb0f681d3f510b6fa80ff930bde8e80dae907bbf1d1f3fd05bcfe80aab103f4da809ea302bed0c5fbff01bf96dd979964928086872dc2aec8c91ba7e8dedf098da2f4f50885e0d58d07f69e8cd102d7a09caf02d28a849b01cdf9dde95dcecdc743cee79f1f9a99ed12b8b3b77b000501e301bacceb02bdc9df728faf69edf5218e811f97af13eee70d94e706cfcd0381a301e795728537851f8d240b812b001a01e3010509ec010c10020e3a0f0404010e0719020c0203040412000a06d30114c702000b8f28d309861bd3dfd488db10cbeccc859d0bed84b6a8a707c5b1ae99d305c3f9c481df03f9d6e7b88d02c1e5e4ddf101c189efd1f76591aea4e92dfca0d6c71bcac6e7910998ecf7db088ffeaac30880a883bf02dad4e3c102d5b8819501cfffd5a70188bad7e944a4e6d11fc1f1e312cfedb978000501ed01c0a2c503000501ed01a0c169edf521b88f1f97af148889098fa7069ea303858d17000601ed01cb1f8d240b8f06001a01ed01c6010200000603011d103201041115050e0b1200051201110a2115030315140415161c01010e0f000b04e2019328d709861bddd9a2bcaf10d1e8e1bde90bf1a6a187cb07c88cdaedc705c5f8a0bfa303fb8ce0ad9902c2d9c8f9ed01c1cfabe2db65b5e089852e8ce5eceb1bd4bd8e8d099c94afaf0892f4c2f7088398ca8302dbd1c0fd02d6b2ee8101d0cac0cb5ee7d7c566000501c601cd9d9703000901c601c1f1f103000501c601c9fd69edf521c4931f97af148fa50992cb11000501c6019901000601c601df1f8d240b9306001a01c601b90101000014b302000b9528d909861be2d689d69910d4e6ec9a8f0bf3b796b79d07c9bab197c105c6f7cede8503fbe7dce7df02c393bb87eb01c1f289eb8d65c7f8fb932e9588b7fd1bd9b8a1cb099de88b990894afcf910884d0eda502dc8fefdb02d6f0a4b701d0eff69d5ef8d8d370000501bd01d2f2f103000901bd01c2d9c702bdc9df73dedb69edf521ca951f97af1492f309949d069ea30386df1f000601bd01e91f8d240b9506001a01bd01b2010006099a019928dd09861beccfd889ed10dae381d2db0bf7d98196c107cc95ddebb505c8f6ab9bc902c4879fa3e701c2b7c5fbf165ecaadfaf2ea5cdcea11be3aec8c709a18fc2ed0897a5e7c50887c1b3e902dd8ccd9702d7eb91a301d1bae1c15f9adaef60000501d901de9ea503000901d901c4a8f303000501d901889769edf521d6991f97af149a8f0997c1069ea30387eb17000501d90137fd1f8d230b9907001a01d901a5010100001605030e0a18140416021205011802110516000d0aed019f28e309861bfbc68dd7ab10e3dda1e7cd0bfe8be1a5b707d09ee0e9a305cbf4b5f7ef02c5b4f5cde101c39fe0958766a2f5b5d92ebeb5afd71bf2a0838109a68ad6ab089bd78c93088bea9dcf02dec7d9b102d9a3b4c501d2ab82b75fcdde993fd78fb11fef9fb368000901c001c6dff502bdc9df74c6b169edf521e89f1f97af14a4f9099cb7069ea30389bd1f000601c0019b1f8d230b9f06001901c00114910101000013f902000ba728eb09861c8fb9aabed310efd5ccd8e50c86cfb6e3ff07d5d5ba918b05cff1eef2f702c79cbe85d901c4aad8b6cf66ebd8fe912edfbfdc9f1c868cd0f909acd9c5d308a1c3bcfb0891cbaad702e0c194a902db998e9d01d3c0d8ff6091e2d16b000501c40185f69b03000901c401c9fecd03000501c40199a969edf52280a71f97af14b3b109a2ff069ea3038bd517000601c401c31f8d230ba706001a01c401f8010200000107008113ed02000bab28ef09861c99b2f8f2a710f5d1e291b10c8af1a1c3a307d8b0e6e4ff05d1f0cbb0bb02c890a2a1d501c4f094c7b367908ae2ad2ef084f2c31c9082f7f509b080fda708a4b9d5af0894bbf19b02e1bdf1e502dc93fb8901d48bc4a360b3e4ed6e000501c00191a1cf03000901c001cbcdf903000501c001c2e569edf5228cab1f97af14bacd09a6a3069ea3038ce117000601c001d71f8d230bab06001a01c001ec01000501c001e702000bad28f109861c9eafe08c9110f8cfecedd70c8d8296f2f507d9debd8ef905d2eff9cf9d02c8ca94afd301c592f2cfe567a2a3d4bb2ef8a7bdd51c94fe8bb309b1d4d99108a5f4e1c90895f494bd02e1fca0c302dcd1b1bf01d4b0f9f560c4e5fb64000501c00196f7a903000901c001ccb5cf02bdc9df75d7c369edf52292ad1f97af14be9b09a7f5069ea3038da71f000601c001e11f8d230bad06001a01c001e60102000013d502000bb328f709861cada695d9cf1181ca8d82c90c93b4f781eb07dde7c08ce705d5ee84abc302c9f7ead9cd01c5fb8ce8fb67d8eeaae52f918f9f8b1ca3efc5ed09b6cfeccf08aaa68697089a9cfea302e3b7acdd02de89d4e101d5a19aeb60f7e9a56a000501bd01a7f8b703000901bd01ceecd102bdc9df7695dd69edf522a4b31f97af14c98509aceb069ea3038ef91f000501bd0138ff1f8d230bb307001a01bd01d401020000000bbf298309861ccb9380f4cb1193becdacad0ca09ab79fd707e5f9c688c305dbea99e48f02ccd397adc101c7cbc19ba768c683d7b92fc2dee1f71cc1d2bae109c0c693cb08b388cfb308a2eed1ef02e6adc59102e0fa9ba501d781dcd761ddeff967000501bd01c9fad303000901bd01d3dad503000501bd01929169edf522c8bf1f97af14ded909b6d7069ea303929d17000601bd01bb1f8d230bbf06001a01bd01b101000503ac010bc9298d09861ce48384f5dd11a2b582f9eb0caaef828df107ecddf5daa505e0e780fdf902cef4d1f3b701c8f997c5a169a18091ff2fec8bd9d11cdaba9c9709c8e8dedd08bab08cb508aa88829902e8e5aee702e3adabb301d8bce8f162b2f5bf61000501ef01e6a79503000901ef01d7e18302bdc9df77f9e769edf522e6c91f97af14f0df09bef1069ea30394fb1f000601ef01ed1f8d230bc906001a01ef019501010000120d050629012b04141d0c010402030101160005160111010405280706130f0602010f09171603011213000a01c4010bcb298f09861ce8ffec8fc711a5b38dd6910cacfff7bdc307ee8bcc849f05e1e6af9cdb02cfaec481b501c99bf5cdd369b399848d2ff4aea4e31cdfb5afd509cabcbac708bbeb98cf08abc0a5bb02e9a3ddc502e3eae1e901d8e29ec362c3f6cd3fd78fb120ebfcef11af8499098cb98704d8c8d902bdc9df788ec569edf522eccb1f97af14f4ad09c0c3069ea30395c101d9db728539f71f8d230bcb0aaf0a9b0983038101e701a5694d372321150f0b0705030113138f010101ba002f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xfed02780e3817011a1503020d02080c050feb1300051f01eb0100053b01dd0272031b041404141602230c0118010e050fdb020300000fcb020f0501030b0d090f2b0203181601010d0901010114050200000fc93600050601bb0100050601b10100050601a90100050601a301000506019b020100000f850700050601ff0100050601f90100050601f70100050601eb0100050601df020100000ed302060f021b042b01181813050c0501050210050ed1020300000ec902012400430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block25 (.nil))
      36 238 0x11dd02100d052210170117120717050d050201100511db1700051501cd02011c13012226161901010a0511cb0203000011c31600050601b30100050601ab0100050601910201000011890700050601ff0100050601fb0100052101f3021104062b050903050202033003090508100510f11600052701e90100050601e50100052101db0205020403181812061701041202240c01100510d91600051f01c90100051f01a902100c08040e1e1004041434020e090e0510a702030000109f1a0005060199020100001097020504210e2c02150615030c020801010110051095020300000ff302012400450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block26 (.nil))
      35 269 0x14950211040518182e100a1503020a02040601100514931700051f01fd0100051f01f1021b151b1501021602040f170402010e0513ef0203000013e91a00050601d70100050601b50100050601990201000013930210071619042f1904160b060401010e170005180189020305010f0917210e0118012401010308100502000013831900052501f90203010301110917010e0a541c08161a0c09021400052501f70100052501055e0112cb021201060f0915031817160317010c020301050101140512c91b00051901ad02061205022e73020401090f1802170e0512ab02030000129b1a00050601ff0201000011f302051a2a1b17190c03010407010c0502000011e902011d00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1327,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 185 0xfed020411031871050a101404021401020e050feb1500051f01eb0100053701dd022414180d091306191502010c09040e050fdb020300000fcb020301021904140414301809070302030110050200000fc93200050601bb0100050601b10100050601a90100050601a301000506019b020100000f850700050601ff0100050601f90100050601f70100050601eb0100050601df020100000ed3020d2b010c034e1b0301010a050ed1020300000ec902011e00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1327,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block28 (.nil))
      36 236 0x11dd0212020506121b0330011815030a0603020202120511db1900051901cd020c0b050f013411370a07040102010e0511cb0203000011c31a00050601b30100050601ab0100050601910201000011890700050601ff0100050601fb0100051f01f3020101191c1c0b02010229030306140e0510f11400052101e90100050601e50100051b01db020d0501023015011252040a0510d91000051d01c90100051d01a9024808180b0a0304141803090d0c0510a702030000109f18000506019902010000109702060301010115041804086b162c040316010212051095020300000ff302012600450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1327,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block29 (.nil))
      35 253 0x1495024105022f0b0a0811020d0c1a16010e0514931500051b01fd0100051b01f10218101f240a02010c102d0a0513ef0203000013eb1600050601d70100050601b501000506019902010000139302121a0c1701160d0c0c0d170302050c041800061801890219010514120a1304021601300a010e01100502000013831900052301f9020d0504021317030330010c0c290302010101120512f7180005200105550112cb02040201020112040231018a1d0b0e010e0512c91600051701ad020215331501011708120312040c0512ab02030000129b1800050601ff0201000011f30213020355010b01390f010a0502000011e902011b00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block24 (.cons rankEight1155Head1307component_03Block27 (.nil)))
      22 1475 0x16bd0200050601a30201000016890201000015e7020e0e04131f11040216020118020c04050101120515e50203000015a1021a03040102220e16100901181107110502011205159f4100051901fd02062d0318090c02011205191204030e0514fb1400051901cb0205030202025f0e0b4206471a11080e0514c90203000014bd0213071404120513060908150a110b08010b01120502000014b70201000014a902013c00100101180ebe0116b9020004000601e1011ab9c2d4e8850fefa7ffd8830baaf7ffe3b9079ba9ba858d05a58daac88103e3d2d5a19324000601bd0102a297fffaa506000601b7010183f3d1b7cb06000501b1013dc783efa305001901ac01050386014f01a701290ad103001a03a401b8010b9f024facc7feb88f0ad12895098602b3e393acaf01b8d58bcde960ddaad3b72bfbf0bd991ab0dd8b8f08e5c9d98507e2d6b09d07d3d7bea102cbc7badf02c6c7ea8b01c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb09bcc7955e000501fd01cad99d6e9ddf6cc98b5ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951f8d1f0ad12a001a03b9019c01000503b9019f0200030006029a011ac8b98ab5c30ff8a29fecf50bb1aadff2af079fb2bd82fb05a88bb5a4a703e5e3cad0e502b590e9d6a902a3bbdffda330000601ea010184be88dbed06000501e4013de9e1f7d505001901df0107bb9ae6df05000a01da0102beb3ccf505000501d50101c4e6bb9b01bf85ae93018edcc2fd018cc998811400050396014001bc012f0ad703001a0392019e01050402020101011009160103020403020101190401010402040403011c054fd9ab9fa0c90ad7289b098601b9bda5e6ff6193f5a9e12c94d89ecf1abfcec5c908eac4ecc307e787d4eb07d880a88702cd82c6f902c8808dad01c7e7f7af5ae9b6a142cda7e51ea3928b12958aed09c1f3b373000501d601cc93eb6edbf96d86ad60af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31f8d1e0ad72a001a02f8018f010400001685020009000601d8011ad7afc0838110819cc081e70bb7ddc081a507a3bbc080e905ab89c080cd03e7f4c080b702b6bec080a302a4dfc080a130000601a801018588c0808f06006e01a2012701001b01a2011684010b8f0250868ec089830add28a1098601baa5c0809561cac0808b2cadc080851acec0808308efc0808107ebb8f9b907dca991ed02cebdd39302c9b8b0cf01c8d898a545000501f80142f2ddb71eb49399129fa58f09c79fd110000501f801cdceb96f9a936dc3cf60e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11f8d1e0add2a001901f8010b82010400001c02140202181413040517010e0c0a070105121900050901010700810400050380010601dd011aeba2dceaa9108d94eaf2ff0bc0a195bfed07a8f299a8d105af86f8fbd503eae0b1eacf02b8a688b89b02a6b9ead9c901bbb0b8a1dd0185ebdf85e76293a3c8c33ebae88b9f460069019701280ae503001a02f901e3010af70250c1e896befb0ae528a909862ccecaaccd1ae2accdfb08f68eefa907f1a5aaa107e28a9ef502d0b78e8b02cbae8aa701c9edeeed0188bad7e943a4cfcf1ecaea8112acf2e709ceaff905e581b302cfc7a16fed8b6e95a761adaf20b9e51f97af13bca308eced06bee102f9cf01e2c9728535f91f8d1c0ae57d001901e2010af101030000120d0360011602061f0902020c13000901d301159d02000af728bb09861b9885fdd2e310a883cbb1d50bd3b9b5eccf07b58da2a29b05b8819990c703f19391f9c502bcaf8bb68902aaa58ae2c301bde986ed9f63b783cbc12d9981d0ef1b8f80fda9098580a9e307feb9988b07ef84dca702d4e8b2d902cfd6f48d01ccbed1cf5cf9c8814391b0e91efdedab12a7d391098cb98704b6c6bd02bdc9df71a7d969edf520eff71f97af13dce10d94e706c9cb02fec501e5c3728536d31f8d250af70aaf0a9b0983038101e701a5694d372321150f0b0705030113159c010201ca00170101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block32 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block20 (.cons hcut01 (.cons rankEight1155Head1307component_03Block3 (.cons rankEight1155Head1307component_03Block6 (.cons rankEight1155Head1307component_03Block9 (.nil))))))
      18 931 0x14e3026a2607080801181107101f01020b04010304121600085601c701000d560116080207113d04060120080809100e0f0017540114e3021e04021815020112060e030403110519030d02010403160514e10203000014c50201000014870201000013e7023217100205033507050106010c0513e3020342001206e70115012809012b0103181603020a0702041011000509010107008104000504f5010add28c909861bbea98f9bd910beff8990cf0be3ed86c2dd07bfc5b2d98105bfd58385c503f6cf82969f02bfecbbc8ab02adc981a6f901bff4a3decd64c380b7d32dd8d1d3bd1bb597b28b0991dd90d90889d8c8d107dca991ed02d8c8989b02c9b8b0cf01cedec1dd69000501ca0144f4eb9f1fa9bcb112e5d7b709ec8fa905fed9a902d7d5d172c79b6dc3cf60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a170a935d11ed1260add3f001a01ca01df0101000014c302000ae528d109861bd2e99086c110cba5bceaa70becd1d082e507c59184b0a905c3e1e9ce8d03f9c5f080f702c1db81bae301c183b489d5658dfce6cb2dfadbd1c51bc9d0cac30998c5c3c1088fdbc0f907e28a9ef502dac995d302cbae8aa701cff8d9e56c000501c70145a89df71fc0ead912f3d9cf09f3bb910683959102d9d5f9739cd36e95a761adaf20b9e5208fd713bca308eced06bee102f9cf01e2c970a935f91ed1250ae53f001a01c701c201000503a2010af728e309861c80f991f6eb10e6fbf1948d0c80b3f5b2f707d1db9c94e305ccfed0b1af048091a790fd02c5f3dedca101c3c5b8eac766b6d4d0992ec7b28d971bf7d1a1c109a7f0b5eb089da28fd307ef84dca702df8baff102cfd6f48d01d2d3cff763000601de019beffd1ff5b2f313939ec50a83fddb068d9bdb02de96d374dcf16fcd8d62cfe520eff7208fd713dce108fbcf06b6ab02fec501e0a370a936d31ed1250af73e001901db0114830101000001010219090e011711031d180211010202011219000701c60113e302000b8128ed09861c9ac992fcad10f6abf1e49b0c8bb1d1a38107d8d9e2a1f505d28ed0cc8902c89df68ba701c4f8ada0b16794b08aef2ef1fecae11c9198e08709b0b2f5ad08a4e5e68507f69e8cd102e1ccccd702d28a849b01d494ae81018cc9988146dc8fab2092cce513a4e1a309d4b3a904cbe6b302d199d175c7d76d86ad218e81208fd713eee70d94e706cfcd0381a301e79575bd37851ed1230b810ad70a9b0983038101e701a5694d372321150f0b070503011313e2010201bf001d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2292 0x1070081000da32ae1098613dca8c98bcf08fbb5acee8106c9b898aec502febcb9cfab01e5bdefafcd789aa886d336d1e3d4bd20e4a2998b0af6e0ddd909d48aedd109c6fe8693039c83cf9b0397d4d7b101f4ccb4b770afc4935a000501b201a8c4fb03001101b20188fe9b69b0d327f6a31f85a917fa950af1db069ad503b68318000b01b201a301001a01b201f501000601b201ad2aeb098613eb96ad85c1098295e5f6ef06ceb28f81eb0380dcccd2a501e6eae197e378f4efedfd36faf8d4f320fcfbccc50afefec49709dbae8d9f09ce97b6bd039eba84b5039a87e7bf01f684d7d9718498bd54000501b301c392d503001105d10189e5b569b0d32894ad09000605d1010af9f5069ad503b8cd09000b01b301ad01001a01b301e701000608c401b92af7098613fd80becafd098aa390e7f306d4aaea98ff0383b6b0a2d101e8ba9cfb9779e1c683c937acabbbe7219acda3f10b88ef8bfb09e48bcce309d6e98a8903a1aec4a1039cf8ae8301fab5c2c750000a01b601e389c103000901b601b5e6a503000601b601e1a179a9ab28b8b91f85a918a1ef0e000701b601bbd902000b01b601b901001a01b601d701000502e901d502000dbb2af9098613fffcec96c7098bd082d08906d5a9cedced0383f080f08301e8dce6f6b579f3d4b1eb37b4c9a2a5219fc5c7e30b8ac1eda109e5c5ecd909d8a1adab03a1eccef3039db5e4b901fadae2c554000901b30123e8b2d304000901b301b6cdbf03000501b3018af5f379bbb128bebb1f85a918a5bd0f000701b301bc01000c02e801bb01001a01b301d401000604af01c52b830986148eead090b90992b0bbd8f706daa3c5b09303869093f2fd01ea89d8decb7ace9c999537dddea2db21b89efb9d0b92dfd3df09ece98ca709dfbaddd503a4a3848d039fe8f4c701fc9582bb0187ebdaff3fb2a1f7248380ad5d000801b50105bad1c104000501b5018bdd8d7a95cf28dcc51f85a918b7c30d94e7069ad503bee518000b01b501c501001a01b501c701000505d401bd02000dcd2b8b0986149adc86bee10997e482f9cf06de9ed7bfcb0387f6d6a8c501eb9480cbc37b96d5d29d37fed5bcd321cc808ae50b99aad8f709f2d28bff09e59beadd03a69baed503a1dece9f4f000601c701938cdd03001a01c701afd569b0d328f4cd08000701c701949502001101c701cd01001a01c701bc01020000081432030170112716030a1000070ee0010fb502000dd32b91098614a3d18fa1bf099bead8b29106e19b858b950389a3c890db01ebfbdebd9d7bcd80dd833897aef08d21dae8f6bb0b9ea2fce909f780ebe109e9c4d4c303a7d5cecb03a396f1c150000601ac01c5f2c303001901ac018cedcb69b0d32986d309000701ac01998b02000f01ac01210dd303001a01ac01b401000606e501d92b970986099ff1adead306e497b2d6df038ad0b9f8f101ece3bcaef77c83abe7e938b088a3c721e9d1e2910ba39ba0db09fbafcbc309ededbea903a98feec103a4cf94e345000501ac0173f8d8a904001a01ac01abc169b0d32998d908000701ac019e8102001101ac01d901001a01ac01ad0100050bfa010ddf2b9d098609a3f883a39506e793e0a2a9038bfdabe18701edcb9aa0d17cb9d6f2cf38c8e1d78121f8bacde70ba893c4cd09ffdeaba509f296a88f03aaca8eb703a687b88546000501af0174abbe8f04001901af018de9b769b0d329aadf09000701af01a2f702001101af01df01001a01af01a5010100000f9102000df12baf098609b08c83ccdb06f088e985870390848199c901f082b3f5df7ddcd893813992edf1af22a4f590e90bb6fcb0a30a8ceacacb09ff90e5c103aef8ee9903aab0a1eb4f000601af01c3efc103001a01af01a39969b0d329e0f108000701af01b1d902001101af01f101001a01af019001000501af018902000df72bb5098609b492d9859d06f38596d0d10391b0f381df01f0ea91e7b97e93839de739abc7a4e922b3ddfcbf0bbbf4d4950a9199aaad0a83b9cfa703b0b38e8f03abe8c58d49000501af0175f6d5a704001901af018fe18f69b0d329f2f709000701af01b6cf02001101af01f701001a01af0188010200000f8502000dfb2bb9098609b6ecbcd5c906f582dfd8ad0392a4949cc301f1afa5ddf57eb79ffaab39bc82f1e522bdcec4a30bbf9a96e10a948dea990a86aa95eb03b1afa3b303ace3b1f94f000601ac0198c3eb03001a01ac018ab369b0d329fefb08000701ac01b9f302001101ac01fb01001a01ac018401000502d5010dfd2bbb098609b899aebddf06f681c49c9b0392dde4e9f501f1d1efd9937ec9aea8cd39c4a0d8a322c2c6e8950bc0ecf8870a95c88a8f0a87e2b98d03b1edae8503ada0e8af46000501a90176a9bb8d04001901a901909f8569b0d32a84fd09000701a901bbc502000f01a901200dfd03001901a9010f8102000502d001f502000e892bc7098606fbfa9fb3af0395b7c8baa101f3a1abbcc77fb684be9939f5d3bf9722e098bfc10bcaddbfeb0a9ea5c9d30a90b48cd903b4e1edf103b091aef343000601a7018f86d903001901a701919af169b0d32aa98909000701a701c5b102001101a7018901001a01a701f401000602cb01932bd109860780f49686d50397d7dbbd9b01f4ce9da4dd018090cca5c33a9ee8bfcd22f8f1f2fb0bd2fba6a90aa5c8e9a10a97cdbd8303b798a38b03b2c4bf8140000501a40177e3db8304001a01a401828b69b0d32ac79308000701a401cdcb02000f01a4011f0e9303001a01a401e9010100000edd02000e9f2bdd0986039ab1bf8dc701f69dd988910180fda2bb8f3ad09ba6c12396c3caa70bdcebee8d0aaea6a8e50aa09f90cf03ba8ce2f703b5b585c501be96e5e578c9a6cf3fb2a1f751000501a101a4fdcf03000d01a10192fdf769b0d32aeb9f09000701a101d7b702001101a1019f01001a01a101dc01020000000ea72be50986039c9881c38f01f7a880f5890181c5dbf4973af192c0b923aaa4d9ef0be3b6f3a50ab48fa8bd0aa6809dd703bc858dbf03b7aadf9d01bea6e19b798d83d73fb7cb891ce8a6d911a6b7b109879791048ef39f02bc91f90193d0bf69b0d32b83a71f85a912cfff0bddff069ad502e99b01d8dd71c333cd1efb1e0ea70aa90a9b0983038101e701a5694d372321150f0b07050301130ed3010101a4003f0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block33 (.nil))
      32 2796 0x60da401ab29e909861ec685aae2f112aa8399d4f708aab08083d9068e8188c6fd02e3bad5abf301d5a399cdc56fdbcaaedb32e3e7cfb51ebbf1afd30a93fb8ff108fce3f2a908f0cdc29b02fef6d0e302faef968901e5e0e3d568b7d09b5a000501b701e7f08903000901b701fcc6ef03000501b701a7e36fa881258dab1f85a916a1cd0a8fa3069ad503afe117000601b701d71efb220cab06001a01b701c101000604c401af29ed09861ecff99889bd12affbf4ec8b08ad89e3d485068ffed1ced902e4adf6c6d701d5e8adc4816fffe78b9f32f4a39cb11ec5e1f7b70a97a0d2bd08ffd8b29508f3be88df02fff2e68702fbea82f501e6aba3d168d9bedf3fb2a1f722f394f562000801d40104fe95a302bc91f97fd1876fcc8d2599af1f85a916a8e90a92c7069ad503b0ed20000501d5013deb1efb220caf07001a01d501b90101000013050f051b012b03011801180408030103061218000711c901119f02000cbd29fb09861ef2ced6d0c712c4e2b3fd9108b6c480ad9f0696f691a9db02e7c1aae4b501d7dab3a2d370fecbcf8d33adf3e9e31ee8abf2d50aa2e3fbc70989f091cf08fdc7ffcd0383a5b0c502ff97ffef01e8b083c369d081cd5f000501b8019ad5ef03000901b80183e7d903000501b80180e1c570cab725c3bd1f85a916c28b0d94e712000512f901d701000601b801b11efb220cbd06001a01b8019e0100060bd601c129ff09861efcc2c3f79312cadb8f94a508b99de3fdcb0698f3dab1b702e8b4cbff9901d89fc7998f71a2e8abd133beafb6df1ef29cbab90aa689be93098ce4d1bb0980b8c6910384a1c5e9038092ecdb01e8fac3bf69f1f0915a000501b801a5fadb03000901b80185b68d03000601b8018ae970eec325cfc11f85a916c9a70d94e711000512f601e301000601b801c51efb220cc106001a01b8019701010000000cc72a8509861f8bb0a7f18512d3d097f78308bda4b9b68d069bf087fd8102e9e1bde7af01d987a58ae971d993b6b733d788ea991f8185a68f0aab81e285099193b19d0984e1aff70385dbe5df0381cb8ffd01e9eaa3b96aa4d5f761000501bb01b6f1fd03000901bb0187ebdb03000601bb01c8df71a4d525e1c71f85a916d4910e000801bb01b501000601bb01e31efb220cc706001a01bb018b01010000118902000cc92a8709861f90aa9ec4ab12d6ccc5c2cd08bed1ab9ea3069ceeecc0ef02ea9b8eb4e101d9a9ef868771eba1e4d933dfa6d0d71f85fdca810aacd4c3ab0992cdd193098699d399038699f0b1038288c6b301ea8fc3b76ab5cd9964000501bb01bcc4b303000901bb0188d2f503000501bb0181ddb171b6db25e7c91f85a916d7df0f000701bb01b7fb02000501bb013eed1efb220cc907001a01bb018801020000118102000ccd2a8b09861f9a9e8beaf712dcc5a0d9e108c1ab8eeecf069eecb5c8cb02eb8eafcfc501d9ef82fcc3728fbec19d33efe29dd31f8fee91e50aaffa85f70995c290ff09898a99dd03879685d5038383b39f01eada83b36ad7bbdd64000501bb01c7e99f03000901bb018aa1a903000601bb0186d571dae725f3cd1f85a916defb0e000701bb01b98702000601bb01811efb220ccd06001901bb01118002000501bb01f702000cd32a9109861fa98befe4e912e5baa9bcbf08c5b1e4a79106a1e8e3949502ecbba1b7db01dad6e0ee9d72c5e9cc833488bbd18d1f9ed6fdbb0ab4f2a9e90999f0f0e1098db383c30388d0a5cb0384bbd6c101ebc9e3ad6b8aa1c35e000501bc01d8e0c103000901bc018cd6f703000601bc01c4cb7290f92685d31f85a916e9e50e000701bc01bad902000601bc019f1efb220cd306001a01bc01f60102000010f302000cd52a9309861fae85e6b88f12e8b6d7888908c6ded68fa706a2e7c7d88302ecf4f2858d01daf9aae9bb72d7f7faa53490d9b7cb1fa3cfa1ad0ab6c58b8f099bab90d7098eeba6e503898eb09d0384f98cf701ebef83ab60000a01bd01deb2f703000901bd018dbe9103000501bd0182d99d72a2ff268bd51f85a916edb30f000701bd01bb9f02000601bd01a91efb220cd506001a01bd01f201000905e2010cdb2a9909861fbcf3cab28112f1abdfeae708cae5abc7e906a5e3f5a3cd02eea1e3eda301dbe188db95738ea3858b34a9b2eb851fb2b88d830abbbdaf81099fd9f0b909939490cb038ac8d0930386b1b09901ecdee3a557000501bc010508df01efaa9903000901bc018ff3df03000601bc01979372d991269ddb1f85a916f89d0e000701bc01bcf102000601bc01c71efb220cdb06001a01bc01e701000502ef01d702000ce52aa309861fd5d59bd2bf138099c3e4d908d1c5e4d0d706aaddebf6f302f0c1f6f09d01dd8dfac3ab73e8eaecb534d2c7ebbb1fcb91c0bd0ac3db95bf09a6fd9087099aadc0f5038cff85ad0388e4c0a701ee99839b5a000a01b3018bc6a703000901b30193f7e103000501b30183fead73b3af26bbe51f85a9178aa30d94e7069ad503bfcf18000501b3013ff91efb220ce507001a01b301d601000508d8010cf92ab70986139df58bd8bd08df86d6e2b306b4d1d99dbf02f5829cf69101dfe7de93d7759dfabb8935a4f1eca71ffcc4a7b10ad496e2bb09b5c3cfa309a8e0a1c90391ebefe1038dcae0c301f18dc38751000a01b601c3fec303000901b6019bffe503000501b60185cce174e7eb26f7f91f85a917aeaf0acfa1069ad503ab9918000b01b601f901001a01b601b50101000010ad02000cff2abd098613a6ea94bb9b08e38dac9af506b7ce86e98902f6af8edea701e0cfbc85b175d4a5c5ef35bdcb9fe1208bad93870ad98f86ad09b9f2af8509ad898baf0393a68fd7038f8383e501f1fda3815a000a01b701d4f5e503000901b7019eb5b303000601b7018ad7759dfd2789ff1f85a917b9990ad497069ad503acdf17000a01b7010cff02001a01b701ac0102000001070081000d832ac1098613ace2efd2af08e5e78feba106b9cbcff0e502f7a2aff98b01e194cffbed75f8c2a2b335ce86ecdd20959ddaeb0adcb4c8f909bce6eef109aff9d1f30394a2a4fb038ffdf0d101f2c7e2fd5b000a01ce01e09ad103000a01ce0183e702000601ce01b3fb69b0d32796831f85a917c0b50ad7bb069ad503ade317000b01ce018301001a01ce01a5010100000701191304010f67160316030c0c15041016000704a50110a302000d852ac3098613afdf9d9df908e79481d3b706bacab4b4d302f7dc80c6bd01e1b799f78b768ad0d0d535d6a4d39b209a95fedd0ade87aa9f09bea18ee709b1b1f5950394e0afcd0390bba78701f2ed82fb0187ebdaff3fb2a1f724e5ed8762000901b501a0eb8103000501b50186c8cd69b0d3279c851f85a917c4830ad98d069ad503aea518000b01b5018501001901b50110a202000501b501ff02000d9d2adb098613d3b3c0a8f108f7aed7b5bf06c6bbeae2fb02fd8fc7e79501e4d691bdf377e3fcfbed36b98aa18320d5b9adb50af1e8b9e709cfdc8def09c2d59cad039ac9afa503969cb48f01f6ac82e36ffcdead58000501b50198c9c503000901b501a3a3cb03000601b501c0a569b0d327e49d1f85a917efab0aece5069ad503b4bd17000b01b5019d01001a01b501fe010200000ff902000da12adf098613d9ac9bc08508fa88bb85eb06c8b9b3ead702fe82e981f901e59ba5b4af788899d8b136c9c5edff20dfa9f5990af58dfcb309d2d0cddb09c5c5e2f1039bc5c4c9039797a0fb01f6f6c2df709eccf13fb2a1f723a39be911a4fdcf0987979105a4efe702bc91f90188e9c969b0d327f0a11f85a917f6c70af089069ad503b5c101d8dd71c333cd1efb210da10aa90a9b0983038101e701a5694d372321150f0b07050301130ff8010201b8003d0101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block34 (.nil))
      25 2118 0x139502000bd1298f09861ce796cfbec311a4a7968bf50cac9bfdbfaf07edcbfeb3fb05e1b7dcd9a702cf99aa91a901c98f99a3ff69acc48ce12ff1aacbcf1cddcce0c909c9eef5c308bba6d5eb08afe98fa102e98cf1f902e5a3858b01d8d4c4af62bdd9a165000501e901e9f38b03000901e901d8a2dd03000501e90186f969b0d322fed11f85a914ff9709c5b9069ad503979317000601e901951efb230bd106001a01e90194010200000112070118120673020102170113120c100000000e0603012a061017040b2a03090d0e28000a10ca010bd5299309861cf18abce58f11aa9ff1a3890cb0bbacabab07f0a5e284a705e3b5a5e18302d08ccbac8d01c9d4ad9abb69d0e0e9a53081e698cb1ce7bda8ad09cd94b88f08be9b95d708b2d9d5e502ea89879d02e69df1f701d99f84ab62dfc7e53fb2a1f720f597f769000901bd01d9f19103000501bd01b09d69b0d3238ad51f85a91586b309c8dd069ad503989f17000601bd01a91efb230bd506001901bd01138901010000000bdb299909861cfff8a0df8111b394fa85e70cb6eab2cda507f4acb7bce905e6b1d3accd02d1b9bd94a301cabc8b8c956a878bf48b309abfcc851cf6a6948309d28cdc8108c2c9f5b908b782bfcb02ebc3a79302e7d6959901da8ee4a56392adcb68000501ba01868f9903000901ba01dca6df02bc91f978ee9369d691239cdb1f85a915919d09cdd3069ad50399f11f000501ba013ac71efb230bdb07001a01ba01f90101000012db02000be729a509861d9dd3e8d2e511c4ff8bcba307fcb9e2aded05ecaaaec3e102d493a0e4cf01cc8bc6efc96af3e289d730cbf2b2f91d93f7ebaf09dbfda3e508cba7b4fd08bfd4939702eeb7e6ff02eac6dbdd01dbeea49963f7f99764000501b701a7fddd03000901b701e191fb02bc91f979e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601b701831efb220be706001a01b701da01000504c1010bf329b109861dbbafb0c6c911d6e99d90df0884c78d9ef105f2a389daf502d6ed84b4fb01cddb82d2fd6be0b89fa330fda599ed1db1c9c2db09e5edebc908d484f4c108c8a5e6e302f1aca6eb02edb7a2a101ddcde48d64ddc4e35b000501d001c9eca103000901d001e5fd9702bc91f97ae5eb6baed923e4f31f85a915bcc509e1ab069ad503a0b91f000601d001bf1efb220bf306001a01d001bd01010000150219023011020529021b0101010e14000704c50112ab02000bfb29b909861dcf978b93e111e2dad3bf870889fad4bfc905f69e9beaad02d8d3c6eac301cee5aabff56ca8f1d8ab319e9cb3e51dc5aad2a309ecb8f0e108d9edf49908ce86f3eb02f3a4d1b302efacfbf901dee2e48565a1a1eb3fb2a1f721e0b5f967000901ba01e999ff02bc91f97bb8b36bf6f123fcfb1f85a915cafd09e7f3069ad503a2d11f000501ba013be71efb220bfb07001a01ba01aa01020000128f02000c8729c509861decf2d387c511f4c4e584c3089287ffb0cd05fc96f781c102dbadaabaef01d0b4e6a3a96d95c7edf731cfcf9ad91de2fca9cf09f6a9b8c508e2cbb3dd08d6d8c7b702f699919f02f29dc2bd01e0c2a3f96686edb764000501b70182a4bd03000901b701ee859b03000501b701b49f6ce39524a1871f85a915e0d109f1df069ad503a5f517000601b701a31efb220c8706001a01b7018e010006038b018d29cb09861dfbe0b781b711fdb9ede7a108968ed4e98f05ff93a4cd8b02dcda9ca38501d19cc495836dcbf2f8dd31e8a8ce931df1e595a509fba1dcb708e6fa93bf08db81b19d02f7d3b19502f3d5e5df01e1b283f366b9d39d5a000501d401939bdf03000901d401f0bae902bc91f97cf2956d99a724b38d1f85a915ebbb09f6d5069ad503a7c71f000601d401c11efb220c8d06001901d401128101010000020205050c071818482b03021812060e060512190008038901f902000c9129cf09861e85d4a4a8831283b2c8feb50898e8b8b9bb068190edd4e702ddcdbdbde901d1e1d88bbf6df08fd5a131f8e49b8f1dfbd5dd8909fec79f8308e9eed3ab08ddf1f7e102f8cfc6b902f4d0d2cb01e1fcc3ef66dbc1e15e000501b7019ec0cb03000901b701f2899d03000501b7019bb96dbdb324bf911f85a915f2d709f9f9069ad503a8d317000601b701d51efb220c9106001a01b701f801000504c3010c9729d509861e94c288a1f5128ca7d1e193089cef8df1fd06848d9ba0b102defaafa5ff01d2c9b5fd996ea6bae0873291bdcec91e8abec8df0a83bfc2f508ee9db38d08e29ae1c702fa89e6af02f688f5ed01e2eca3e9678ea7c75b000501d201afb7ed03000901d201f4beeb02bc91f97dd9af6df3c524d1971f85a915fdc109feef069ad503aaa51f000501d2013cf31efb220c9707001a01d201eb010100001003020216033f0403023013020102011016000702f90111db02000c9f29dd09861ea8a9e2ef8d129899888fbb08a2a2d592d5068888adafe902e0e0f1dbc701d3d3ddea916eeef4998f32b2b4e8c11e9e9fd8a70a8a8ac88d08f486b2e508e7fbeecf02fc8290f702f7fecfc501e481a3e167d284cf5f000501ba01c681c503000901ba01f7dbd303000501ba01abf76ebbdd24e99f1f85a9168bf90a85b7069ad503acbd17000601ba019b1efb220c9f06001a01ba01da0102000011d302000ca329e109861eb29dd095d9129e91e3a6cf08a4fcb8e381068a85f6b7c502e1d492f6ab01d498f1e0cd6f9390f5d332c2f0b5bd1ea890a08b0a8db08ad908f6faf2d108eaecb59302fcfea69b02f8f9bcb101e4cbe3dd67f3f3933fb2a1f722d1a6b111a4fdcf0987979104f9aa8702bc91f97ed59b6edfe924f5a31f85a91693950a88db069ad503adc901d8dd71c33daf1efb220ca30aa90a9b0983038101e701a5694d372321150f0b070503011311d2010201bd00310101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block35 (.nil))
      26 2197 0x14d102000b9328d109861bcdd2f1a8a910c89890e4ff0beab5e7b5ed07c3dcb696d105c2ddb0a1d503f8e7a2bccf02c19ee7b29b01c0dfa4b7dd64fb86f2c32df28ee2cd1bc4bc87fb0996e9ada9088e98f8a1088398ca8302da88a88b02d6b2ee8101cfd1e4ed5eb0e8836b000501c601baf88103000901c601bfa3b703000501c601878b69b0d321c4931f85a9148fa50992cb11000501c6019901000601c601df1efb240b9306001a01c601d001000503a201cb02000b9528d309861bd2cce7fbcf10cb94beb0c90becc5beebeb07c589a7fee705c3dc94e5c303f9c1eaa3f902c1d8b7ffcd01c181eeb2fb658d95a0e52dfaacc98b1bc9b4abed0998bc8ecf088fd398970884d0eda502dac6b2dd02d6f0a4b701cff784eb5ec1dfa56a000501dc01c0cab703000901dc01c08ad103000501dc019bdd69b0d321ca951f85a91492f309949d069ad50386df17000601dc01e91efb240b9506001a01dc01ca0100050e9f01010415256e050f0813190215020d000806990114bd02000b9928d709861bdcc0d5a29b10d18d99c7dd0bf0e4edd7e707c7e38bcf9305c5d9dded9f03faf6f9f2cd02c2cbd99ab101c1c782a9b765b1b1fda92e8ae896871bd3a4f3d1099be1d19b0892c7d8830887c1b3e902dbc2c88102d7eb91a301d0c1c4e75ee3cde96b000501c001cbefa303000901c001c1d98502bc91f973c58169b0d321d6991f85a9149a8f0997c1069ad50387eb1f000501c00137fd1efb240b9907001a01c001bc0102000014a902000b9f28dd09861bebaeb99c8d10da82a2aabb0bf793f3f9e107cbe9e187d505c8d68bb8e902c3f8cb82c701c2aee09b9165e7dd888f2ea3c1c9c11be28ddfa709a0d9f58d0896f6b7e5088bea9dcf02dcfce7f702d9a3b4c501d1b1a4e15f96b3cf6a000501bd01dce6c503000901bd01c48ed303000501bd0182f769b0d321e89f1f85a914a4f9099cb7069ad50389bd17000601bd019b1efb230b9f06001a01bd01a801020000000ba728e509861bff9693e9a510e5f3d8d8e30bffd2d1d1d907d19da8a8ad05ccd19dc8a102c5df8db88f01c3b988888966b096c1972ec4b8e3b91bf5eeeeef09a7a4faa5089cdfb7bd0891cbaad702def592bf02db998e9d01d2c6a4d95fda90d767000501c001f3b09d03000901c001c7abbb03000501c001d5bf69b0d32280a71f85a914b3b109a2ff069ad5038bd517000601c001c31efb230ba706001a01c0018f01010000148302000bab28e909861c898a818ff110ebecb3eff70c83f280bdd507d3f78bf8d905cecee6cffd02c6d2aed2f301c3fe9bfec566d4b39ddb2ed4f4b0b51bffdfb6d309aacabcf1089fd3f7a90894bbf19b02dff1a7e302dc93fb8901d390e4d55ffbff9b3fb2a1f71ffed58972000901d601c8f9ef02bc91f974fee369b0d3228cab1f85a914bacd09a6a3069ad5038ce11f000601d601d71efb230bab06001901d6011482010200000e191e0330150f0c0204080703010e15000801d801fd02000bad28eb09861c8e83f7e39710eee8e1bbc10c8681d7f3d307d5a3fde0ef05cfcdcb93eb02c78bffa0a501c4a0e5f9e366e6c1cbfd2edd9296f31c84d7dac509ac9d9e9708a18e979f0895f494bd02e0afb2b502dcd1b1bf01d3b684d3608cf6bd64000501d80184a7bf03000901d801c9e18903000501d80193b569b0d32292ad1f85a914be9b09a7f5069ad5038da717000601d801e11efb230bad06001a01d801fc010200001a050302150102431d18050e0103010115000901d801eb02000bb328f109861c9cf1dbdd8910f7ddea9e9f0c8cb0de95cd07d9aad399b105d2c9f8dfb502c8b8f188bb01c588c3ebbd679cecd6e32ef5ebcaad1c93c0c69b09b195c28908a5bcf781089a9cfea302e1e9d2ab02de89d4e101d4a5e4cd60bfdca364000501d801959ee103000901d801cc96d702bc91f975d1ab69b0d322a4b31f85a914c98509aceb069ad5038ef91f000501d80138ff1efb230bb307001a01d801ea01000501d8010a18061254200415020118020a030a1010000704d40113c702000bbf28fd09861cbacda3d0ed1189c7fbe3db0c998eead9c107e1b7fe8ab505d8c2d3f6c902cb92d4d8e701c6d7ffcef16889c2ecaf2fa79eb1a11cb1929dc709bb8689ed08ae9ab6c508a2eed1ef02e4de929702e0fa9ba501d685a4c161a5a7ef65000501c001b78da503000901c001d181f302bc91f976cd9769b0d322c8bf1f85a914ded909b6d7069ad503929d1f000601c001bb1efb230bbf06001a01c001c601000501c001ab02000bc9298709861cd3aef4f1ab1198b5dfddcd0ca3dd9fe7b707e898b793a305ddbccac9ef02cdb2e7dbe101c884f1b78768e48ad3d92fd0b3b1d71cc9ebd18109c3a3f0ab08b5bdd69308aa88829902e794c7b102e3adabb301d7bfc4b761f9fc9964000501c001d3a9b303000a01c00185f502000501c001b4b169b0d322e6c91f85a914f0df09bef1069ad50394fb17000601c001ed1efb230bc906001a01c001aa0102000013a502000bcb298909861cd8a8ebc4d1119bb28da9970ca5ecf79db507e9c5a8fbb905debbaf8ddd02cdecb8a99301c8a7bbb2a568f69981fb2fd8d198951ccee3f4f309c4f6d1d108b6f7f68908abc0a5bb02e7d2d28302e3eae1e901d7e4e4b5628af3bb6a000501d301d8fbe903000901d301d5ed8f03000501d301c98369b0d322eccb1f85a914f4ad09c0c3069ad50395c117000501d30139f71efb230bcb07001a01d301a40102000004021305521101180f0405010c12000a01c4010bcf298d09861ce29cd8eb9d11a1aae8c0ab0caa8ca689b107ec9f8ccbe505e0b8f895b902cedfd9c3f701c8eccfa8e1699ab5debf2fe98ce5911cd8d4bcd709c89c949d08b9ecb5f508aeb0ebff02e8cee7a702e4e5ced501d8afa4b162ace1ff3fb2a1f720e4a0d511a4fdcf0987979104d7bbc302bc91f977f2a769b0d322f8cf1f85a914fbc909c3e7069ad50396cd01d8dd71c33a8b1efb230bcf0aa90a9b0983038101e701a5694d372321150f0b07050301131399010101ba002b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 158 0xffb0200052101f90211020118142f02021d110f050202030110050ff71600053b01e90100050601d90100050601d70100050601c90100050601bf0100052301b7020834140f021f10010401010103010c04030212050fb5020300000faf1e00050601a901000506019301000506018b010005060187020100000f850700050601f70100050601eb0100050601df020100000ed502010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block37 (.nil))
      36 235 0x11ef0200052001dd0201aa1202040c09040f090309020a010e0511db1500051d01d50100051d01c5020f03062a1e0c0d111e010e0b0c0511c31200051f01bd0100051f01a10217120716021001020203330e02060e05119f0203000011991a000506018f01000506018b0201000011830700050601f90100050601f50100051d01eb0208062f021007652c15030e0b0c0510e91200052b01d90100050601b90100050601af0201000010a902120a0e0a1804121703151b1008010e0510a71a00051d01a502010201160311060115033048042b04140101120510a302030000108102012000450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block38 (.nil))
      35 264 0x14ad02000506019301000506018702010000148102380c741604020f03210111040c0513fd1800051901ed024a031501010201180f09020c08030e0513eb1400051d01cb0276181109181502010e0a15010f0105020301120513c71800052501ad0100050601a90100051f019d0201100a13051602160218180214030e05139b02030000139702010000138d021c0d04020118170113051303010118040d06010d0a02160502000012fd3e00050601df0100050601c10100052301ad02120a16020411021306110601161a020d0901120512ab0203000012910201000012850201000011fb022d031701100818040f0203181803060801040201140511f902034500450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block36 (.nil))
      21 2021 0x17fd020004000601dc0119d682c4e3bd0fb3cea9a28b0b80a5d4aad1078097fbbe8518000601c40103d5b79c8e9b06000601be010299d4aabbdd06000601b801018083b69b9306000501b2013bdfbbb7ab05006801ad012801001b01ad0117fc010c87024d8287ceaab70aaf27ed098605919a8de0d902aadda994d701b39eb2a6815df1b8e99f2ad6bcdeb119cdbe85b708c4bfacbd07c5b8bc9507bb9ae6df02c1e8948702beb3ccf501c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd0496fba302c0fd956aff8769edf55dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db70a933eb1ed1200aaf0194001a03cb01fe0104000020021a1701180f020202112002020a0d1016000a11f70106028f011aaa9ba5ebc30fe690b0a6f50ba4b0a2c0af0797938aa8fb05a285bae2a703e1bae0eae524000601eb0102a0f086f3a306000601e5010183a7a685ed06000501df013da3b3f1d505001901da010503b4010a01d5010503b4010501d00101c3f7f2ed01be96e5e5018dba8cfd018bfa9b9714000506c4015a8288a15987fa8356b8f48b4281c1e541a7fbcf3fb2a1f718003801a701330ad103001a038b01d5010bab024efed1f1c2c90ad1288f098602b2b183b8a901b7ea9bd4ff60a5acfbe12be2b7accf1aa1bae7c908e0bea2c307de96daeb07d3d7bea102ca87c8f902c6c7ea8b01c684c5af5a8288a14281c1e51e80d88b1280b4ed09b789b35e000501e401c999eb6dddf96cc98b5ff8f31ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951efb1f0ad12a001a038b01aa0103000016bb020009000601e6011ab98989e5b50fef85b989d30baadfa8e2a9079b99dfe1bd05a581e8adf103e3cab8a0e324000601c20102a2938893d506000601bc010183f1b2a09b06000501b6013dc5fdecf305001901b1010503a9010a01ac010506ab014501a7012a0ad703001a03a501ba010b9f024fab9b9db09f0ad72895098602b3ddf5a0bf01b8d1f9c6d960dbd886c72bfb90e0891ab0a3d39f08e5b6c6b507e2c5bacd07d880a88702cbc1e8ef02c8808dad01c6f4a5a95ab4ee8742a6e1e31e91cfad128ac99b09bcb2c55e000501fe01cad3cd6e9bef6d86ad60af85208fd71f85a913a38108e1af06b6ab02f5e501e0a371c335b31efb1f0ad72a001a03a0019d0104000021030e061c27020202011901180c070102010101141a000907e90116a1020004000601e2011ac7f6eddfa70ff7fac1ecb10bb18eaf84a3079fa0b599ff05a7fe95f9bb03e5da8fd6e102b58ae788d502a3b689b48730000601b2010184bbbebac906000501ac013de8c7e89105001901a701050382015001a2012901001b01a20116a0010b93024fd7e4c99df50add289b098601b9b9d7b8b361928391ad2c93ea93c31abf8cbef508eaaeeaa707e6f49aaf07dca991ed02ccfc88e502c9b8b0cf01c7e485a345000601e501cc81e11ea2c6cf1294ddc909c1dbd70f000501e501cc8daf6ed9e56dc3cf60e59720a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1e0add2a001901e5010b90020005038101ff020003000601e7011adbdec8acbf1083ebf89ad90bb9cd8cdc9b07a4d3fcbad705abf9a888f303e8c4aef48902b6f1a9be9d02a58fb5df9f01bac3ffa5ab01859ea488b13c000501ab013e96d58cb905001901a60107b6f1fcf905000a01a10102bcfba9d3050046019c012a0ae503001a02e801fe010b810250939bd985bd0ae528a3098661dabccab52cb4e1adbb1ad2edcebd08f0f9efbf07ecdd9a8707e28a9ef502cef4b3ad02cbae8aa701c8f9859b0187ebdaff42fdd7891eb990a712a2a3b109c8e7ef05e1d4c502ce85876facad6e95a761adaf20b9e51f85a913bca308eced06bee102f9cf01e2c971c335f91efb1d0ae50182001901cc010aff0104000015b702000af728b509861b88a7f49a95109ecb92c2f30bccda9fc28907b0e7fce49d05b4eeb0ebd103eef3b5968302baf7fef6df02a8f8b9c0b501bcfb98fab962fdbdeae72cfeedc7e91affa891bf08ffe2db9507f9e9b9ad07ef84dca702d3a3938f02cfd6f48d01cbc8a5895cc3e2a74391b0e91eebf68d12a7d3910183000501e601b3fecb02bc91f970e68f69b0d320eff71f85a913dce108fbcf06c9cb02fec501e5c371c336d31efb250af72b001a01e601b6010200003e0602020e2007131304161b1401020215000a01e701159102000b8128bf09861ba189c5bad310adb8f6bce50bd7a8d4cfff07b7c8b5ed8b05b9e8a7bef703f2b89c9ad502bd9891f9d902ab8890f6b301bea88ae2cf63d885d2912da882c89f1b9881c4f9098880c1d308818cd8fb07f69e8cd102d5d9c8a902d28a849b01cd82c4ff5d98b6d143cee79f1f88929b12b8b3b77d000501e101b882cd02bc91f971cda969b0d3218e811f85a913eee70983e9069ad50381a31f000601e101851efb250b8106001901e101159001020000060103050f0301180b0b0192180e0802011018000901cd0114df02000b8f28cd09861bc3df8481dd10c29fb5cdeb0be696b8c9f107c182d2c6a505c0dfe799f903f7b292edfb02c0abc697b701c09a90c1a164d6ea95ff2de1d395d11bbacbc0970993c3eadd088ba4b8b50880a883bf02d98c92e702d5b8819501cf87a4f15e8ef9bf3fb2a1f71fafd39511a4fdcf0987979104bdd58302bc91f972dde769b0d321b88f1f85a9148889098fa7069ad503858d01d8dd71c337cb1efb240b8f0aa90a9b0983038101e701a5694d372321150f0b070503011314de010201c400210101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1321,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 154 0xffb0200051f01f90266122803111f020219180c0507010e050ff71400053901eb0100050601d90100050601d70100050601c90100050601bf0100052101b702060e061632300414030907010101010210050fb5020300000faf1c00050601a901000506019301000506018b010005060187020100000f850700050601f70100050601eb0100050601df020100000ed502010900430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1321,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block41 (.nil))
      36 249 0x11ef0200052701dd021703161306010413010b000501c6010115031803100303160511db0c00051f01d50100051f01c5020b060106183c35050e05020202020e0511c31400052101bd0100052101a102181c111b0d040517190203010f0302011005119f0203000011991c000506018f01000506018b0201000011830700050601f90100050601f50100051f01eb0212021b240e0d040119031a1404010e0510e91400052d01d90100050601b90100050601af0201000010a902130a0249130301011701110612060101100510a71c00051b01a5022018161a110202010112041e08050702100510a302030000108102011e00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1321,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block42 (.nil))
      35 248 0x14ad020005060193010005060187020100001481020402180b0d18581a05010c0c1809010c0201120513fd1e00051901ed0211061911040318430104021006010e0513eb1400051a01cb02040112071206018905020a0c230f010e0513c71500052301ad0100050601a90100051d019d023304191701070e3302080b040c05139b02030000139702010000138d0212070204121e011204021601012d03090709120502000012fd3800050601df0100050601c10100051d01ad020d3c190413171702030b06060c0512ab0203000012910201000012850201000011fb02019c24112c0a010310020102010c0511f902033800450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block40 (.cons rankEight1155Head1307component_03Block39 (.nil)))
      24 169 0x18810200052301d9021a040501181206180e030716140813020101120516d71800051f01bf0201000016a50210082f03210806100303190217020e0516a30203000016832000050601bb02010000159502100d372a04100901181305010c0515931800051901e30211052b01062d01120103042108080e0514e10203000014d51a00050601cf0201000014c102060c04025d0101170111080d010b0e0514bd02031c002d0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block44 (.cons rankEight1155Head1307component_03Block43 (.nil)))
      24 177 0x18810200052501d9020b0d19120512070d040601161a02080601010502140516d71a00051d01bf0201000016a50215051806222303161a080d040c0516a30203000016831e00050601bb020100001595020706311c0e061303021701190c0515931800051b01e302121d020a37110e1503040c0203020101100514e10203000014d51c00050601cf0201000014c1020c021817230d0111071502010902060103020101140514bd020322002d0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1792 0xdcd2b8909861496e6e1e0ef0996809594e106dcf7cba0a50387aadcb1cb01eae6b7b7ad7afee696f337f3e8d09d21c5bee3ab0b9794f6b909f0dcd0b109e59beadd03a5c9c5bb03a1dece9f4d000501b20172fce4b304001a01b20194bb699c9d28f4cd08000701b201949502001101b201cd01001a01b201c101000601b201d32b8f0986149fda8db2f1099a86868bbf06dff3af90fb0388d7acd99501ebce819bf37bb586dded388cbd9f8321d4a4dfb50b9c8c9fe709f58ac3ef09e9c4d4c303a783c1a503a396f1c14b000601ac01afc0ad03001901ac018cd2a5699c9d2986d309000701ac01998b02000f01ac01210dd303001a01ac01b90100050ec0010dd92b950986099e8bf7829d06e2ef9381d1038a83fd80df01ecb5cb80b97beba7a4e738a591ede921e38adbbf0ba183c99509f9b8b7ad09ededbea903a8bdbd8f03a4cf94e346000501af0173e29ca704001a01af01908f699c9d2998d908000701af019e8102001101af01d901001a01af01b101000504b201ab02000ddf2b9b098609a291e7f8fb06e5eaf6f2a7038bb0cda8a901ed9d94e4ff7ca1c7ebe138bde6bccf21f1f0d7c90ba5faf2c309fde6aaeb09f296a88f03a9f7b8f903a687b88549000501af017494f8a104001901af018dcdf9699c9d29aadf09000701af01a2f702001101af01df01001a01af01aa01000504b2019502000df12bad098609aea3badd9506eedea2c4a9038fb6be9f8701efd3f292d17dc4a9c0cf3987e4a981229ea2cbe70bb4e0eecd0a8af085a509ff90e5c103aea5acb703aab0a1eb49000601d401ad8c8f03001a01d40187b7699c9d29e0f108000701d401b1d902001101d401f101001a01d40194010200001905203a05192405040201010c00000019220206111e130618030d0305010e24000a05e9010df72bb3098609b2a9abd3f306f1da86b4ff0390e38ec6d101f0bbbbf7977dfaca87c939a0b8f7e722ad88c7f10bb9d897fb0a8f9df8e30a83b9cfa703afdfa8a103abe8c58d46000501af0175dfe88904001a01af01c5a1699c9d29f2f708000701af01b6cf02001101af01f701001a01af018d010100000f8902000dfb2bb7098609b582cca38706f3d79eaae30391d699b6ad01f180c2ba9b7e9edfe1c539b0f1acab22b6f79acd0bbcfd88ef0a9291f0b70a86aa95eb03b0dba5bd03ace3b1f94f000601af0181d08503001901af018feebd699c9d29fefb09000701af01b9f302001101af01fb01001a01af0188010200000f8702000dfd2bb9098609b6af9ccad106f4d5eaa5d503928fdeee9b01f1a385dbdd7eb0eacec339b98dc6cd22bbeec3fb0bbecfc1a90a93cbeca10a87e2b98d03b199a48b03ada0e8af4f000601ad0192c48303001a01ad01838b699c9d2a84fd08000701ad01bbc502000f01ad01200dfd03001901ad010f860102040007038501f902000e892bc5098606facdb287810394e8ffbdaf01f2f299a4e97f9dabdcb739eab6e49922d9babc8f0bc8be94850a9ca7d39d0a90b48cd903b48d9bdf03b091aef343000501d80176f7fbf704001901d80190fedf699c9d2aa98909000701d801c5b102001101d8018901001a01d801f80102000001010216031706130f030103011913110801030114000000160102021d0d04012e02141a0306122c000d038401932bcf098606ffc6adedbb039788dad4d501f49ee9ccb37ff7e1fdad3a93c3e7c322f28f8af50bd0daaea70aa3c9beaf0a97cdbd8303b6c394e503b2c4bf813f000501a80177ccbfed04001901a80191e5e5699c9d2ac79309000701a801cdcb02000f01a8011f0e9303001a01a801ed01010000010700810ee102000e9f2bdb09860399e1fba3e901f5edfd95bf0180e4a38ba13ac4ed858f238fdb83890bdac981830aaca5a5ab0aa09f90cf03b9b78cb903b5b585c501bdf1f8ab78b1f7e13fa5fdb955000501d701a1d0e103000d01d70192e1b9699c9d2aeb9f09000701d701d7b702001101d7019f01001a01d701e001020000110402011812052806010119050c02040103110101010101180000001d0619111c1a1913040104010c0205011032000a02bd010ea72be30986039bc89183a101f6f88a9bc70181accebf993ae5ddee9723a3b8a8c10be192e2eb0ab28d94d32c0006019501bbaf86f1040006019501be81f0d578f5c7d93faba5c70c0005019501a38a9f03000d01950193b3f1699c9d2b83a7090005019501b10bddff0699bb070005019501b30100060195011e0ea703001a019501d70100050195010eb72bf309860182bda5a7893ba7bfc0a723caf2f3b10beea6a6bb0abddcf3a307b5b9d9d703bf9efbe102bcbdf39d01bfd6b58579fce7c93ff291d71ce2dbf711b6b3af0985b6bf048e8d9102bbd4d70194d8e1699c9d2bb3b71effa712ccf30beb8f0699d102e8d501d8b971ad33c31ef51c0eb70aa70a9b0983038101e701a5694d372321150f0b07050301130ec70101019200330101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block46 (.nil))
      30 2573 0x118702000ccd2a8909861f94988584b912d8f4e9b5ef08bfd881afe1069dd1cde7a502eac880bacb01d9c4e6d6ad71f9afd7f333e5dbbf9d1f89ea8cab0aadf8d9b90993dedbb109898a99dd0386ca9ebb038383b39f01eaacc5bd6ac2e5b35f000501b801c0f79103000901b80189a3a703000501b80181edbb71dae725f3cd1effa716defb0f000701b801b98702000601b801811ef5220ccd06001901b8011186020006079d01d32a8f09861fa382f8b7e712e1e89587f108c3ddf2a6bf06a0cdb1d7fb02ebf4d0e29501daacb0baf372afd09eed33feb08e831f98d088b50ab2f082e709988cceef098db383c30388849aa50384bbd6c101eb9c8fe36af5c1ad5a000501b901d1eb8f03000901b9018bd8b903000601b901aba57290f92685d31effa716e9e50e000701b901bad902000601b9019f1ef5220cd306001a01b901fb01000601b901d52a9109861fa7fbf49ea112e4e3f8f8c708c58ac2ce8906a1cbfdd2ed02ecae969a8301dacef3dcb572c1db8beb3486cca8a51f9dc7b1e30ab4c2bba10999c6cad9098eeba6e50388c298f30384f98cf701ebc1a8c556000a01b901d7bcb903000901b9018cbfbf03000601b901bff372a2ff268bd51effa716edb30d94e711000510b0019f01000601b901a91ef5220cd506001a01b901f701000508fe010cdb2a9709861fb6e6e7d1cf12edd7a4cac908c990b3c4e706a4c7e1c3c302eddae6c1cd01dbb6bdc0fb72f7fbd2e5349fa0f78b1facadaded0ab9b9e4cf099df4be9709939490cb0389fc94dd0386b1b09901ecb0f2eb57000501bd010508f701e8b0b703000901bd018ef4d103000501bd0182fddd72d991269ddb1effa716f89d0d94e712000510ac01f101000601bd01c71ef5220cdb06001a01bd01ed0101030007068c010ce52aa109861fcfc3d2d1f112fcc297fdf708cfefc58ad906a9c0dda9fd02effac1d8f301dce38de8c573d2b1f3db34c8adfab51fc581fcd30ac1d5fef109a596a9a9099aadc0f5038cb28de30388e4c0a701edeaeed557000a01b60184c78903000901b60192f7ef03000501b60183e4e373b3af26bbe51effa7178aa30d94e70699bb03bfcf18000501b6013ff91ef5220ce507001a01b601db01000502e901bb02000cf92ab50986139a97fee4d308ddade896bd06b3b2d4f6f102f4b9f887bf01dfbcaeb7d975879eb5c7359ac881891ff6ab9a9f0ad28eb3b509b3d9ffcd09a8e0a1c903919dffef038dcae0c301f0dee6a954000a01b301bcf4ad03000901b3019afeab03000601b301b2ef74e7eb26f7f91effa717aeaf0acfa10699bb03ab9917000b01b301f901001a01b301ba0100050db9010cff2abb098613a38baab6d508e1b3d98d9b06b6aeb8e7c702f5e6c8af8901e0a3f89c9f75bdbefcc135b39ccfef20859196a90ad785dce309b887f38b09ad898baf0392d7fbd9038f8383e501f1ceb0cf51000a01b601cde8ab03000901b6019db3bd03000501b60185f0d9699c9d2789ff1effa717b9990ad4970699bb03acdf18000a01b6010cff02001a01b601b10101000010ab02000d832abf098613a982f2988108e48cf9dcaf06b8abd0ddab02f6d9d39ee501e0e8fedfa375e1d4d6bd35c3d584b3208effe9850adaaacdd709bafbeadf09aff9d1f30393d3f8f5038ffdf0d101f298e2935a000a01e901d98aff03000a01e90181c902000601e90199f5699c9d2796831effa717c0b50ad7bb0699bb03ade317000b01e9018301001a01e901aa01020000021924120d0101011a1304040c040101031600051601110a03010416010218031503153015020111000707b7010605d2010000000d852ac1098613abfed688d708e5b9ca83f906b9aa9cd89d02f79398d6d301e18bc280e575f3dfc3bb35cbf19ed52093f792b30adbfd869109bcb5e6c909b1b1f595039491f7c30390bba78701f2bdfaf50187d1b1b13fa5fdb924dedca961000901b2019fe8cf03000501b20186aec3699c9d279c851effa717c4830ad98d0699bb03aea518000b01b2018501001a01b201a701000601b2019d2ad9098613cfcc84d0df08f5d18ddef106c599ac9af502fcc5d9f4fb01e4a9e992fd77cce1dfa336aec3d9ed20cf8f82db0aefdaabc909cdedb4c109c2d59cad0399f9e6eb03969cb48f01f5fca48d6fe784e354000501b20191e0cb03000801b20105a3a3cb04000601b201a5eb699c9d27e49d1effa717efab0aece50699bb03b4bd17000b01b2019d01001901b201108302000508e7010da12add098613d5c3ccb28b08f8aaaeae8506c796c490d902fdb8e4e4d701e4eeefd68177f0f7b99f36befc8eb120d8fdd5b70af2ff9cbd09d0e1ac9509c5c5e2f1039af5e487039797a0fb01f4a7c6fd7088ecdf55000501b5019cb0e703001201b501cf87699c9d27f0a11effa717f6c70af0890699bb03b5c117000b01b501a101001a01b501fd01000504ce01fb02000da32adf098613d8bfb0a2e108f9d6fed5cf06c895908bcb02fdf2aa9cc501e591b2f7c3788382a69d36c798a8d320ddf4fee50af4d1d4f709d29ba7ff09c6fe8693039bb3e2d50397d4d7b101f4ccb4b77099e0dd58000501b901a1d8f503001101b90188e3d5699c9d27f6a31effa717fa950af1db0699bb03b68318000b01b901a301001a01b901fa01020000010700810fed02000dad2ae9098613e7aaa3d68f0980b6909bc106cd8e8bf28503809285b3eb01e6be839f8d78ddb8c79336f0a5abfd20f6c9cdcb0afcedef9909d9bd939109ce97b6bd039de9dbdb039a87e7bf01f684d7d970eea4d362000501e001bca1bb03001101e00189cadb699c9d2894ad09000601e0010af9f50699bb03b8cd09000b01e001ad01001a01e001ec0102000006101a180e1909181205010312040e0000001c0302020116052d1601011817010c070501122a000a04a0010db92af5098613f990fafa930988c1f288fd06d385d3d3b10382eba682ff01e88d96e89979c9f9d58737a1cec9c9219495c5df0b86dcc1f509e298fa8d09d6e98a8903a0ddd3af039cf8ae8301f7e1e8b571d3dcc755000501b501b2c5e303001201b501c6af699c9d28b8b908000701b50183e10699bb03bbd908000b01b501b901001a01b501db010100000fd902000dbb2af7098613fc8cdeeae90989eec2b0c706d4849fcea30383a4ebbaed01e8afda89db79dc84c28537a9eae3eb21998cef8d0b88aefaaf09e3d2f5f709d8a1adab03a19bd1fd039db5e4b901f886d5ef71e4d0c55e000501b201b7e7d903001101b2018adafd699c9d28bebb09000701b20185b30699bb03bc9b08000b01b201bb01001a01b201d801020000000dc52b810986148af7d29e970990cdd3f6b906d8fd9bb4dd0385c4c6d29301e9dcaab1a57ab6bae2fb37d2f7e79521b1e1bdf30b90cb94d109eaf4e18909dfbaddd503a3d1cb83039fe8f4c701bdf1f8ab72b994bb3fa5fdb923d291a711a1d0e10985b6bf048e8d9102bbd4d7018bc283699c9d28dcc51effa712ccb10b8dcd0699bb02e8d501d8b371ad33c31ef5210dc50aa70a9b0983038101e701a5694d372321150f0b07050301130fcb010101b500390101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block47 (.nil))
      27 2277 0x12b102000bfb29b709861dc9b8b19bef11dfa1eaaaa90888b2a4d98705f58ba3b8e302d890e1c8ad01cebda0f89b6c93f2e3c53194d78aab1dbfcdeccd09eac4ceef08d89686b708ce86f3eb02f2dcd7bd02efacfbf901deb7ce8b658dd2855f000501ba01d9f0d703000901ba01e8a2b102bbd4d77ba0bd6bf6f123fcfb1effa715cafd09e7f30699bb03a2d11f000501ba013be71ef5220bfb07001a01ba01b001020000129502000c8729c309861de78e9882cb11f188c1cead0890be86c6c305fb82eb9a8f02daea8297c101d08cb4c1a76d80b3f1b931c680a7f71ddd99e4e109f4b3a1cb08e0f1edb308d6d8c7b702f5d0cf9102f29dc2bd01e096e2d765f389f93fa5fdb921fbd8d36c000901e101ed8cd503000501e1019c916ce39524a1871effa715e0d109f1df0699bb03a5f517000601e101a31ef5220c8706001a01e101940102000002060e081a0f091305151e09020801021000000009011e1210081334010e07040c26000b099d018d29c909861df5f98bb5f911f9fbeda0af0894c3f7bda105fdfecf8ae502dc96d2bf8b01d0f3fea5ed6db6d4b8b331ded4f6dd1debffe0eb09f9aacaf908e59fe0f108db81b19d02f78acafb02f3d5e5df01e186acfd66a5e5f35a000501ba018cccd103000901ba01efc1e702bbd4d77cd9fb6d99a724b38d1effa715ebbb09f6d50699bb03a7c71f000601ba01c11ef5220c8d06001901ba0112870101000011ff02000c9129cd09861dffeb8382ed11fff3b581db08979d988cb505fffbe780c902dd89ddaee701d1b984e8f16ddaea92af31ef8daba11df5eeb3c709fccfbbed08e893d8c508ddf1f7e102f886c89702f4d0d2cb01e1d0dec166c7cdef65000501b70197efa503000901b701f18ff303000501b70183976dbdb324bf911effa715f2d709f9f90699bb03a8d317000601b701d51ef5220c9106001a01b701fe01000604c1019729d309861e8ed5f6b69b1288e6e0d3dd089ba38983930682f7caf19f02deb6add6b101d2a0cecdb76e918ad9a93287e1fa871e84d4afd10a81c6e59b08ecc1cc8308e29ae1c702f9c0c48102f688f5ed01e2c0a8e766faa9e95a000501d001a8e3a303000901d001f3c58502bbd4d77dc1816df3c524d1971effa715fdc109feef0699bb03aaa51f000501d0013cf31ef5220c9707001a01d001f1010100001d142b020103031007010f0913060e14000806aa01e102000c9f29db09861ea2b9e5d0831294d5f096b508a0d5caa1bb0686f1fadce702e09cc3b5e901d3aadbd3bf6ed9b68da132a8d2e38f1e98b1d5890a8890c78308f2a9bbab08e7fbeecf02fbb8beb902f7fecfc501e3d58bef67bdf9e15e000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90a85b70699bb03acbd17000601ba019b1ef5220c9f06001a01ba01e001000506ab01d902000ca329df09861eacabdd9cf7129acdb7f7e108a3aeeaf0cf0688ef92d2cb02e18fcea5c501d3efe296c36efdcbe79d32b98b97d31ea2a0a7e50a8bb5b7f708f59db2ff08eaecb59302fcb4bbd502f8f9bcb101e49fbdb367dfe1dd5e000501b701cacb9f03000901b701f8afa902bbd4d77ebcd56edfe924f5a31effa71693950a88db0699bb03adc91f000601b701af1ef5220ca306001a01b701d801000606ac01ab29e709861ec08fccb6df12a6bcc7bab908a8e1ac8ef7068ce9c2be9302e2f5e484fd01d4f9ef9ccb6fc5f79b9532d9fc80db1eb5fdcd9d0a91ff99df08fb85a2a708f0cdc29b02feacb68d02faef968901e5b4a0bb68a3b1d55a000501eb01e190c703000901eb01fbcbc103000501eb018f8d6fa881258dab1effa716a1cd0a8fa30699bb03afe117000601eb01d71ef5220cab06001a01eb01c7010100002c01020106090917011817012e020d02020202010102160000000910052f18060c051a140709050205011030000a07b8010caf29eb09861eca81c483d312acb48f9be508abbaccde8b068ee6dab3f702e3e8eef4d901d5bef5dfcf6fea8cf59132eab4b59f1ebfec9ff90a95a48ad308fdf999fb08f3be88df02ffa8b3a902fbea82f501e5fed1ff68c599d13fa5fdb922ecb39b63000801ce0104fd99cd02bbd4d77fb8a96fcc8d2599af1effa716a8e90a92c70699bb03b0ed20000501cf013deb1ef5220caf07001a01cf01bf01010000210a1c6e1b011702250804010c12000705eb0111a502000cbd29f909861eecd0a6d0e912c196cab0bf08b4f2fef3910695dcee909502e6fbd4fbdb01d7b0ccca9d70e8d8f08333a3f9ed8d1ee2afc1bb0aa0e595e909888efce108fdc7ffcd0382daa9cb02ff97ffef01e882ffad69bbc5c35f000501bb0193ecc103000901bb0182eaf703000601bb01c8cb70cab725c3bd1effa716c28b0e000701bb01b4d702000601bb01b11ef5220cbd06001a01bb01a401020000119d02000cc129fd09861ef6c29e9ddd12c78e9291eb08b7cc9fc2a50697da8685f902e7eedfebb701d7f5d38da1718ceec9ff33b4b2a1d11eec9e94970aa48a86dd098b82f4b50980b8c6910383d6a6e7038092ecdb01e8cdb0f169ddadbf64000501b8019f8f9503000901b80184b98303000501b80180f1e770eec325cfc11effa716c9a70f000701b801b5e302000601b801c51ef5220cc106001a01b8019c01020000000cc72a8309861f85ad91d18b12d081bde3ed08bbd290b983069ad5e9f6cf02e99bb0938101d8dd9cf1e771c38f90f933cd86f0b71efb8490a10aa981b08b098fb0e7f30984e1aff7038590a2d10381cb8ffd01e9bcfb976a9089b961000501b801b0839303000901b80186ee9503000601b801afd171a4d525e1c71effa716d4910e000801b801b501000601b801e31ef5220cc706001a01b8019101000501b8010cc92a8509861f8aa68db7c512d2fda1d4c308bcfee0e0cd069bd4b5f1c102e9d4f5caef01d8ffe093a971d599fdf733d5a38ad91efffbb9cf0aaad3e8c50990eae3dd098699d3990385cea19f038288c6b301e9e293f96aa0fdb73fa5fdb923b5d4bd11a1d0e10985b6bf0587d59b02bbd4d70181c49f71b6db25e7c91effa716d7df0d94e70699bb03b7fb01d8b371ad3eed1ef5220cc90aa70a9b0983038101e701a5694d372321150f0b0705030113118d010101b500330101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block48 (.nil))
      28 2310 0x149702000ba728e309861bf9dfe1cceb10e2d387ae8d0bfda985a0f707cfdff7dae305cbc6ad8faf02c59ffd9ea101c39397f8c7669cab82992ebbb6bb971bf0baa3c109a5be8beb089b93b5d30891cbaad702deb191f102db998e9d01d29dbdf75fc7cad965000501c001ed98f303000901c001c6bab503000501c001bef1699c9d2280a71effa714b3b109a2ff0699bb038bd517000601c001c31ef5230ba706001a01c0019601020000148b02000bab28e709861c83d1d999df10e8cacf8fb90c81c7cae6bb07d2b998a9f705cdc3c5859302c693888dfd01c3d89ebbcb66c0c0dc952ecbeeefdb1bfaa8f69d09a8e2fcdf089e87ada70894bbf19b02dfad8f8d02dc93fb8901d2e7efbb5fe9b2d56a000501bd01f8bbc703000a01bd0188c102000501bd01e88d699c9d228cab1effa714bacd09a6a30699bb038ce117000601bd01d71ef5230bab06001a01bd018a0100060df001ad28e909861c88cad5809910ebc6b3808f0c83d6edc99d07d3e5e8d1c105cec291808502c6cccdc5eb01c3fae1dd8d66d2cbc9932ed48b89fd1bffa09fcb09aab5b599089fc1a9910895f494bd02dfeb8ddb02dcd1b1bf01d38d889d5ffaa6d33fa5fdb91ffe8cf168000901bd01c8efc702bbd4d774fcdb699c9d2292ad1effa714be9b09a7f50699bb038da71f000601bd01e11ef5230bad06001901bd01148302000601bd01b328ef09861c97b5c8b3c710f4b9ded2910c8a84d5f1c307d7ebd9c89f05d1bdf4f0db02c7f99dedb501c4e2abc1d36788ec908d2eecdfd8e31c8e869bd509afacdec708a3ef9ccf089a9cfea302e1a589c502de89d4e101d3fcd2c360ad82cd60000501bd018f80ef03000901bd01cba4d902bbd4d775bac5699c9d22a4b31effa714c98509aceb0699bb038ef91f000501bd0138ff1ef5230bb307001a01bd01f101000601bd01bf28fb09861cb58baf9aa31186a0b5f6950c96e0a6c28f07dff7bbb5db05d7b5bcd28702cad2bebcc901c6b1bf8adf67f5ad9e812f9e88f6af1cabd293e909b99bb1a308accb83cb08a2eed1ef02e499819902e0fa9ba501d5dbe78f6192bac160000501bd01b0e8eb03000901bd01d08efd02bbd4d776b699699c9d22c8bf1effa714ded909b6d70699bb03929d1f000601bd01bb1ef5230bbf06001a01bd01cd0100050cd5010bc9298509861ccde89a9ac511958ba9a9c30ca1acd4aff907e6d6ccfbcd05dcaeb8b8c102ccf299d3ef01c7de8fb2a968cfe3bef72fc795f9d91cc4a6e2cf09c1b7cbc508b3eceedd08aa88829902e6cefa9f02e3adabb301d795e2f961e6feb761000501d501ccffbd03000a01d501929b02000501d5019d9f699c9d22e6c91effa714f0df09bef10699bb0394fb17000601d501ed1ef5230bc906001a01d501b1010100000e1b1e1e0c04030f03051f0f03010e14000b03a701cb298709861cd2e19680ff1198878d9a990ca3bbf792db07e8839da39705ddad84b3b302cdabdf8bdd01c880d2d3eb68e1eeabf52fcfb293fb1cc99e8bfd09c38a83ff08b5a6eac708abc0a5bb02e78cf8ed02e3eae1e901d7bafbdb61f7f2b560000501c401d2d0e703000901c401d4f9a103000501c401b1ed699c9d22eccb1effa714f4ad09c0c30699bb0395c117000501c40139f71ef5230bcb07001a01c401ab010100000107008113a102000bcf298b09861cdcd38dcdf3119dfed4fbc50ca7dabcd89f07eadcbdf2ab05dfaa9ca99702ce9ee9fbb901c8c5d996ef69868485f12fdfeac8bf1cd38cded909c6aef4f308b89ae29b08aeb0ebff02e888f68902e4e5ced501d885ad9f6299dab16e000501e301ddf3bb03000901e301d6c7ad03000501e301db89699c9d22f8cf1effa714fbc909c3e70699bb0396cd17000601e3018b1ef5230bcf06001a01e301a0010200001007012739181107031003010101130005069a0102152b05601320270a0a0a000b06a201d1298d09861ce1cc89b4ad11a0fab8ec9b0ca9e9dfbb8107ec898e99f505e0a8e8a48902ced8afb3a701c8e89cb8b169988ef2ef2fe886e2e11cd884888709c881adad08b9d4de8508afe98fa102e8c6f4d702e5a3858b01d8aac68162aaceaf60000501c001e3c4e503000901c001d7aeb302bbd4d777efd7699c9d22fed11effa714ff9709c5b90699bb0397931f000601c001951ef5230bd106001a01c0019b01010000139102000bd5299109861cebbe8181a111a6f280cdc70cae88a580c507eee2aee98905e2a68099ed02cfcbbaa38301c9ada2fbb569bca4cceb2ff8bf97a51ce1f2dae309cba69ea108bcc8d5d908b2d9d5e502e9c2f1f302e69df1f701d8f4f7c562ccb6ab6a000501c001eee7b903000901c001d8fcbf03000501c00198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601c001a91ef5230bd506001a01c0019001020000138102000bdb299709861cfaa8f4b4cf11afe5ac9fc90cb4b68da8eb07f2e89fdfe705e5a1e48ac302d0f88acacd01ca94ecdffb69f2c593e5309193e68b1cf0d8d6ed09d09dc7cf08c0f6c99708b782bfcb02eafceddd02e7d6959901d9e4c1eb62ff92a53fa5fdb920ffdbb772000901b701dbb1d102bbd4d778d6dd69d691239cdb1effa715919d09cdd30699bb0399f11f000501b7013ac71ef5230bdb07001901b701138001020000000be729a309861d97fedb9bab11c1cc83c3cd07faf481cda305eb99abebef02d3d1ab99e101cbe480a9876adf86a1d930c2bd83d71d8ea4cf8109da8c9aab08c9d2b09308bfd4939702edf0e5b102eac6dbdd01dbc3d6b763e4ca9962000501e501a1c3b303000901e501e09bf502bbd4d779d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d951f000601e501831ef5220be706001a01e501e101010000060102160205137810082815010b0e00000004030d012a090f0a170118140102010c0c01122a000a01be010bf329af09861db5d4c2828711d3b2dae7d10882ffe3badf05f190f3cd9b02d6aacbe8f501cdb393f2936bcbc7afcd30f3e6a1a31dabf0c79509e3faed8708d2ae978f08c8a5e6e302f0e4dd8502edb7a2a101dda2eb8364ca828d3fa5fdb921c3abaf11a1d0e10985b6bf04e5869902bbd4d77ace856baed923e4f31effa715bcc509e1ab0699bb03a0b901d8b371ad3bbf1ef5220bf30aa70a9b0983038101e701a5694d372321150f0b070503011312c3010101b4002f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,true⟩],1361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block49 (.nil))
      24 2517 0x16df020004000601dc011aa58e9697ad0fe388c0c19b0ba298ae8a810795e0fab4f505a182eaeb8903e0ddba83ab24000601b80102a0b8899bcd06000601b20101838decf5a306000501ac013d97c3f2bb05006801a701280ad103001a039801de010bb3024eefaac2c6870ad1288d098602b1f5d3bca701b7c6cbd7b16092d8b3ef2bd9f9d1e11a9cafb18708dee590ad07dcd6e98507d3d7bea102c9c7cdd702c6c7ea8b01c5de958159f0cfaf41f4dcab1dfaefe511fcf6a309b59fbd5e000501f101c8da856dc8d76cc98b5ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef51f0ad12a001a039801af010400001502010116150219021813022a0402041016000a09f2010601dc011ab3f989cadb0febfbec939d0ba8c696b2a70799e6ebabd305a3fecedbdf03e2ecdce68d24000601b80102a1daeaf0bb06000601b2010183d7eae1d506000501ac013dba8793fd05006801a701280ad703001a03f101c3010ba7024f9beb9ce0910ad72893098602b3a2a3e3f101b8ae95bbf760c8f8fae92bf2cea0c71aab95ad9108e3dcb9db07e184dcc307d880a88702cb81c9c102c8808dad01c6cddfa75aa3aba94299f58d1e8be3e3128788d509bac7cb5e000502ca01ca93c36e86c16d86ad60af85208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad72a001a03ec01a101000606e0010e08192c020201051215040c0107040f000508c3011a08022e1a30031103010c05030301011011000706c40101070081000000070006029b011ac2e3fcfe890ff4ef97e59f0baef3fedacd079decdca2b105a6fab2ccb503e4fbffc8ef02b4cef48bbb02a2fdccc5a930000601eb010184a1e8ce8706000501e5013ddccab5bf05001901e00107b5b9d9d705000a01db0102bcbdf39d05000601d601c5d583c901bdf1f8ab018ebe8bb7018d9894eb13000501c2015ad687a359ecbbe756a893e542bf8def41f1d6c33fa5fdb92fbfaebd2f8886f92d9b90bb24003801a201360add03001a02fa01a9010b95024fc8abf6fa9b0add2899098601b995dfa0bd60ff99c1e32c8ba2efad1ab9fba99b08e8d3e38907e5b2d08107dca991ed02ccbbc5ab02c9b8b0cf01c7bda9cd44000601d801bf8def1e9cd7e112919b8709bfefd90f000501d801cbcd816ec4ab6dc3cf60e59720a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51e0add2a001a02f40194010300000006000601dd011ad6c7ec97f11080dea7a7f70bb7b189e5d507a39f9dc0d905aaf4e2b7fd03e7e5d8ccc702b6b589eaf302a4d6cee19101ba9feca6c5018584bb899f3c000501a1013e8acee297050069019c012801001b019c011687010b8f025083d7c4c7d30ae528a1098661c7c4f5db2cac93d8b51acdd8ced308ef9dc4f107eb9abfa907e28a9ef502ceb3bfe302cbae8aa701c8d28cd50187d1b1b142f0d9c71eb39d89129ede9f09c6fac105e0c5cb02cdc4a96f96e36e95a761adaf20b9e51effa713bca308eced06bee102f9cf01e2c971ad35f91ef51d0ae50183001901e3010b83010300001f053018080b02141f190a11000a0283010af728b309861b8388c6b1fb109bb8aa9dfd0bcabac2dec707afb0f0a4f305b3e88e89ff03ee93c0f4ed02babafae1d102a8bef3dfdb01bcd6c9d4970186e2b4ceb562eaa6cac92cf691c4e71afa8ac2f108fe83c0fb07f8a499e307ef84dca702d2e1b3a102cfd6f48d01cba0ebc75cb1eb894391b0e91ee5f98312a7d3917f000501fd01b391a502bbd4d770d0a1699c9d20eff71effa713dce108fbcf06c9cb02fec501e5c371ad36d31ef5260af72b001a01fd01bf010100000603010e0a121e13040118250601020101011200000063120303151503180e01090315120204031302011430000a09d4010b8128bd09861b9be5b1b29d10aaa39dd1ab0bd586f0ccb107b69081eae505b8e189f0b903f1d7d099bb02bcdad5f8f702aace96c2bd01be8399fbe163c4dcebbf2d9f9ec8911b92df91d709869fdb9d07ffc684f507f69e8cd102d597aca702d28a849b01ccdae7b15d86aeff43cee79f1f828fd512b8b3b779000501dc01b794c302bbd4d771b7a7699c9d218e811effa713eee70983e90699bb0381a31f000601dc01851ef5250b8106001901dc011599010100000102183017060f1c0c010901010114000906ae01e702000b8f28cb09861bbeb493ffb310bf85d8e6850be3f1e3ffdf07bfc8b3ffeb05bfd79dccd703f6d0cbfff502bfedbbfff901bff4f0e6af64c3a8e6b12dd8e3ffff1bb5a2b3990991e0e6b30889dbe7db0880a883bf02d8c9a2c902d5b8819501cedf94df5dfcdaf16a000501c601a9c8fb03000901c601bce5ed03000501c601c7c9699c9d21b88f1effa7148889098fa70699bb03858d17000601c601cb1ef5240b8f06001a01c601e601000501c601d902000b9328cf09861bc8a68bcca710c4fda0c7b10be890a9c5a307c2a1d4ceff05c1d4b5c2bb03f885b8c1e102c0e0c6efd501c0b9f7a9b364e7bec0ad2de99cb4c31bbf9185f5099585d7a7088ccfdfaf088398ca8302d9c59fe502d6b2ee8101cfa9c6a35e9ec2ed6a000501c601b4ebcf03000901c601beb3f902bbd4d772f0e5699c9d21c4931effa7148fa50992cb19000501c6019901000601c601df1ef5240b9306001a01c601d801000501c601d302000b9528d109861bcd9f87b2e110c7f984b8870bea9fcca88507c3cea4f6c905c2d381bdad03f8dfeee2d702c19a8ca7c301c0dcbacaf564f9c9adab2df1b8cee51bc488afa30996d88fe1088e89db990884d0eda502da839eb302d6f0a4b701cfcedf855eafb6eb6a000501c601babcf903000901c601bf9aff03000501c60185b3699c9d21ca951effa71492f309949d0699bb0386df17000601c601e91ef5240b9506001a01c601d20102000014c502000b9928d509861bd790feffd510cdf0cc99b30beebe91edc907c6a7c5c5dd05c4d099b39103fa94dba4c302c28d97979f01c1a1c18df9659ddf87a72e81f183a91bcdf781ff0999fd80d50890fdd2ed0887c1b3e902daff9bcf02d7eb91a301d09990c95ed19ee770000501d601c5dfcd03000901d601c0e98b03000501d601aecf699c9d21d6991effa7149a8f0997c10699bb0387eb17000501d60137fd1ef5240b9907001a01d601c4010200004305161f131301011a15040215020e14000701c50114b102000b9f28db09861be5fbf2b38310d6e3f7ebb50bf4ebfa95ef07caadb6bcbb05c7cbfda3e702c3b9e7bee901c2898af2bf65d3ffcea12e9ac5d28f1bdcdcfe89099ef4aa830895abc6ab088bea9dcf02dcb997b902d9a3b4c501d188daef5f83fae13fa5fdb91fd6d3cb11a1d0e10985b6bf04c39e9d02bbd4d773ecb9699c9d21e89f1effa714a4f9099cb70699bb0389bd01d8b371ad389b1ef5230b9f0aa70a9b0983038101e701a5694d372321150f0b070503011314b0010201be00290101000100
      (by decide) ⟨680, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 245 0xffd0200053501ef02110202110c182a05010e221005040e050fed020300000fdf0202050119430203180f04040d010c0e2a00054801db0100050601cd0100050601c30100050601bb0100050601b30100050601ad01000506019701000524018f02481301040f1802040101011817010d0201030202010116050200000f8b020100000f89020100000efb0202041704201015032605051601020e050ef93e00053301ef021b03062f1504160101150304140d02080101121500052d01e302021d0926011601131b02011404010e050ee1020300000ed90208061508411a1610040403010c050200000ec902013000430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block51 (.nil))
      36 234 0x11e30221030e0a150201161910091b0f070e0511e11500053901db0100050601cb0100053301c3026f0205020e21371215030d0c0c0502000011a702010e320e0c0102020211200216010e0511a502030000119f2e00050601950100050601910201000011890700050601ff0100050601fb0100050601ef0100052301df0213070f1e1b11040101011816010111040103120510dd0203000010bd1e00050601b30100050601ad0201000010ab0215043018010908010401111f01090808100510a90210031601300816020f2d01030105010210050400001085020100000fff02013c00450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block52 (.nil))
      35 212 0x149b02000506018d0201000014870700050601f50100050601d10100050601b50100055801af0213060f0701010f1c0202140518021502100513ad1600051d01a5020101011503181262120702010e0603011819120513a302030000139f020f0603181817010411030424070d01050601120502000013930201000013833e00050601e50100051c01c7021401032c120a0f09320b090101010e1100052401b301000506019702010000128b021d0713010411072907111f0408010606100502000012810201000011f502012700450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1319,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0xffd0200053501ef0213060723090416192c050d0602040e050fed020300000fdf020f061f0b09040d170c2c040907092900064001db0100050601cd0100050601c30100050601bb0100050601b50100050601ad0100050601970100051c018f0205016111430804134607090a030310000572010f8b020100000f89020100000efb0213060303190b0c18161f11030b0c010110050ef92300053501ef020d16020b251328080905030403020301101300053301e3022902011c180b010815071811060c010b010112050ee1020300000ed9021504042c072b1d0b090d070701010e050200000ec902013600430101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1319,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block54 (.nil))
      36 234 0x11e3022f3e09030104141803010e0402010e0511e11500053f01db0100050601cb0100053901c302730518150201041319150318020703040504120502000011a7020e0c240c0d0404031c1301020e090e0511a502030000119f3400050601950100050601910201000011890700050601ff0100050601fb0100050601ef0100052101df020d05371112060501130402170d040801100510dd0203000010bd1c00050601b30100050601ad0201000010ab020c110f233012051a100305010c0510a9020607120402303011070902050302020210050400001085020100000fff02013800450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1307component_03Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,2,true⟩,⟨1319,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block55 (.nil))
      35 210 0x149b02000506018f0201000014870700050601f50100050601d10100050601b50100055601af021f05100430110601181802040b0103010102120513ad1800051b01a5021a041a17010425040201110716140304100513a302030000139f02190203020b2512060c0b0104350d01022d00052a0113930201000013830800050601e50100051e01c70213042324130105010408220202070f1100072401b301000506019902010000128b021105020a25190d010304072b0a0d0201100502000012810201000011f502012700450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,true⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block50 (.cons rankEight1155Head1307component_03Block53 (.nil)))
      27 875 0x18ad02010000188d021a041b1405022907110403180c020a011005188b02020303020160035706013c1d04030c0208033000065001e30201000016c9020405111e0127070218010f150a030e0516c70203000016af0215011a0e073001010114030f070311010601120516ad0214040229070e0a100503181a0b07020101011205040000168b0201000015c30204100d07018a172f02021501010c0515c102030000159d02100d19062e1502030a0d010e0a0d0408100502000014eb021a33030301290103020115110a0d05040102120514e70203000014dd01a400050601d70100050601c90201000014b50272140a1205010412020908050101300d05030301140514b1020322002601010c03d20118a9020004000601e00119c29aea96a50fa7dcf2f3e30af7e6f6d2d912000c01ce0103d2ccfcf0f306000601c8010297fafe90c506000601c2017fa0d0cdab05000501bd013bb1ae938305001901b8010503ce014f01b301290aa903001a03ce01a8010c97024cc6d0bec2ef0aa927e5098606fae4b49dad058d9efbd1a102a8f6e6df8f01b2948ab9895da8ffb0972ab5c5c4b919b9dcf5ef08bdf4a7a507bfcfbcbd07b6f1fcf902bfefe9bf02bcfba9d301bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf69b0d35d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd70a933cd1ed1210aa90199001a03ce0194010400002c190d132a1b0a01090101010c000000010504260a0e0a6f450d0a2000071a010101020216010113130678041417050e09021213000c0397010601e00119d185ddc9d30fb0d09ec5e50afe94defaff12000c01ce0103d4dc9fd3d506000601c80102999ddfe5b306000601c2017feaceb9dd05000501bd013bd3f1b4c505001901b80107b5b9d9d705004f01b3012901001b01b3011887010c87024cf39198dcf90aaf27eb098606feeaa5948b05909adfc1f702aaa3b786d901b2fbd49dcf5ddf9ff7912ace9a939f19c8c2f1f908c2ebd0d307c3fdaffb07bb9ae6df02c1a9e5a902beb3ccf501c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c3049693cd02c0befb6aeaa969edf55dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db70a933eb1ed1210aaf0aa70a9b0983038101e701a5694d372321150f0b07050301130c83010301b7000b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block57 (.cons rankEight1155Head1307component_03Block56 (.nil)))
      27 268 0x18ad02010000188d02040805010a0c01131b250c24060205021005188b0219011a110717011104151707020701040407123100054a01e30201000016c9020a08040230121704010c0707151500056a01120516c70203000016af02012a650c0705160328090a0516ad02030a4f0601180a0804040701060701011005040000168d0201000015c30217022e0d0e0d040415170401020212020201120515c102030000159d020e07010616020a190b02182a0609030a0201120502000014eb026b07053005202411030301090f010e0514e70203000014dd018700050601d70100050601c90201000014b502080101010116011a018f010a0a010321090601120514b102032100330101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1307component_03Block59 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1307component_03Block58 (.cons rankEight1155Head1307component_03Block45 (.cons (rankEight1155Head1307component_03Block32 hcut01) (.cons rankEight1155Head1307component_03Block31 (.cons rankEight1155Head1307component_03Block30 (.nil))))))
      27 174 0x16bd0200050601a30201000016890201000015e7020532161502010118010b0f1102040e0515e50203000015a102020201010101170b0e1206303a08062e02020f0105021605159f4100051901fd02340f02071613062a06010b0b02010e0514fb1400051f01cb02120401021810011f110202020112061111080601140514c90203000014bd0207030349041103121b0c080104010101100502000014b70201000014a902014000330101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1307component_03_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1307,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1307component_03Block59 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H4_R1_H2_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1307,1,false)] 1369 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1307,1,false)] 1309 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1307component_03_closed hcut01)
