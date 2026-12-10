import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1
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
  private theorem rankEight1155Head1201component_19Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1989,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2118 0xfc92bc309860980c5dcb7af06cd99c3e4ab0380979ee7e501e6c192bea378df89d7bd36f184b3b320f782d2850afd80f0d70ac798dc9538000601af01c2b2f48704000701af0183c4835a8a979b07000d01af019899b103000901af0195df875a9e9f2eeac91cf6cf14898d09aef512000901af016cff02000601af01c901001a01af019701010000119302000fcd2bc709860982ede7d58b06cef2d4c6f70380f9f7f1d901e6fcaeaacf78fe8c8a9136ff91909f20ffbdbcf90affe9e9d30ac9f3ebc940000701ac01a6cec303000701ac01b58faf5aa1a9a707000d01ac019aa6d503000a01ac0185c35a9e9f2ef6cd1cf6cf148ea109b1a911000a01ac019b01000601ac01cd01001a01ac019201000605b301cf2bc90986098481eda3f906cfdf9cf89d0381aba4b6d301e799fca0e5798dcda3bb378697bed52183daf2b30b819ea6910acba1b3a336000601ac01c3e0bbe1028fb4fb9f01c1cdf5855aacf2ad12000501ac01d6a2bd03000501ac019bada703c3979b07000601ac0198e15a9e9f2efccf1cf6cf1490eb09b2c311000a01ac01a901000601ac01cf01001a01ac018f01000601ac01d32bcd09860986a9f8c1d506d1b8addae903828dfdc0c701e7d5988d9179accfd68f3794a49bc1218c95dda70b84879f8d0acdfcc2d736000601ac01c4d4969d028fcc8dab01c1ffc0b15ac484b912000501ac01d8afe103000501ac019dbacb03c3bdd707000501ac0196bf9d5a9e9f2f88d31cf6cf1495ff09b4f712000a01ac01c501000601ac01d301001a01ac018b0100050aed010fdb2bd50986098afa8efd8d06d4eacfa0810383d3afd4af01e8cbcfe5e979ead4bbb737b0bdd599219d8bb38f0b89d991850ad3b2e1bf37000601af01c6bbcb950290d6f9f301c2e2d7895af2a8d112000501af01e4ffb903000501af01a1d59303c5a4bf07000601af018c955a9e9f2fa0db1cf6cf14a0a709b9df11000901af016dfd02000601af01db01001901af01118102000502d501fb02000fe12bdb0986098eb69fe9d706d7b0a8b3f30384e7b5a39d01e9a4b9c8ab7a999887b537c5d0e0bb21a9e3d3bd0b8df6c6bf0ad7bbb8cd3a000601a601c7e992ef0291bf8ba901c3ad888b5b9583e312000501a601eebb9b03000501a601a4e98903c6d1cd07000501a60197c5ef5a9e9f2fb2e11cf6cf14a88509bdad12000a01a601a7308b1ced200fe108001a01a601fa01000602cf01eb2be5098606dbcf92aab10386de93fbff01eab8bf97997ae6de868737e8f0c8c921bef6dedf0b94fcf4f50ade9f9f8f30000701a9018ab5850292ecd38301c4a984b95bcef18136a498d318fe9ee90ee6fb8b08aa8aa303c8f28f25000601a901a6855a9e9f2fd0eb1cf6cf14b4f709c3af11000a01a901ed01000601a901eb01001a01a901ef01000509c201ed02000fed2be7098606dcbbdadbd703878fc0c0f901ead68d8daf7af69f9fb137eff6f6ff21c39494990b96b1b1b30adfcce6e934000601a601cac4a2a302938fae9501c4c1ea8f5bdaba8712000501a60181b2df11eedb8d08ab90f50b000901a60198b9a35a9e9f2fd6ed1cf6cf14b7c109c4c912000901a6016efb02000601a601ed01001a01a601ec01000502d3010ff72bf1098606e0dac4d2950389869f99db01ebea92dc9d7bc3e59e83389396df8d21d8a79fbb0b9db7dfe90ae6b0cdab31000601ad01cce5c4b90294bcf5ef01c5bde6bd5c94a7a512000501ad019196ad11f9fdd708b0b28f0b000901ad019999b95a9e9f2ff4f71cf6cf14c4b309cacb12000501ad01cd01c9fb6fc1308b1ced1f0ff70d001a01ad01e1010100000107008110d3020010852bff098606e6d2bfab9f038bdfd6fcb101edb9b497b77cb0adcfa938c4c3a48721f5f595d10ba7a7879b0aefefc3a13e000601a001cffac18b0296aff3ed01c6ebae975ce5a6cf12000501a001a7a1e71289e1a508b7e0cd0b000901a0019aa08b5a9e9f309f851cf98314d6b909d38105e4c302d0e918000601a0018f1ced1f108506001a01a001d20102000000108f2c890986038dd6b5d59301eecdb9e6a57cfdf3cdfb38e7e38c95228b88a0f30baeadb5d10af6d3a9e331000601d001d29be3a10297ddbbc701c7e7aac55d9f93ed12000501d001b785b5129583ef08bd81e70b000a01d00180a15a9e9f30bd8f1d8b8914e3ab09d98305e4c302d2bb17000601d001ad1ced1e108f06001a01d001c701010000060d050f09180a0d13060e3b0c000000650b0701050c071813051811071701060c0102020101162c000b02e201952c8f0986038eeabba48101efa6a3c8e77dacb799f938fcf697b72297e0c1a10bb2caeb8b0afadc80f12a0006019401d3c9aafb0298c5ccfd01c8b1dbc70e0009019401c0c197129be5b508c095dd0b00090194019bb9fb5a9e9f30cf951d95f314eb8909dcd105e4c302d3b9180006019401bf1ced1e109506001a019401c1010100000010a12c9b09867e89beb1f539a79cadfb22b19181fd0bbb85d5ff0b82edaf8d25000701c201a4baaf029a95efe901c9c6bdcb0d000901c201d3b8db12a9a8c108c6bdc90b000a01c201adaf5a9e9f30f3a11dabc714fac509e3ed11000501c201b501000601c201e31ced1c10a106001a01c201b5010100000c06061101150315021405131d06090404021200000006120c0e03311917070c030201010e2a000a01ad0110a32c9d09867e98ffcb9f39aea2dcb122b5aeb7b70bbcba92bd0b849af6e706ae9ef1dd03d6dea7cd029ab8cafb01c9dfa3a174a8fdfb36a498d319d6ccd112abc98308c7c49b04f7d3d9028edadd019cc0cd5a9e9f30f9a31daf9514fd8f09e58705e4c302d5df01c9fb69e530e91ced1c10a309cf09b10983038101e701a5694d372321150f0b070503011310b30101000010af02030c04071203600420010a050201a300370101000100
      (by decide) ⟨994, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block0 (.nil))
      30 2335 0x50d97010ecb2ac509861ef6e9c1cd9512c7a5dac7f308b7d6facf9d0697e1f3c2d102e7f2a8efdf01d7f7e5a9b9718dfe9be733b4f3c6e91eecc5aabf0aa4978e9509f1e2b6ef43000601b201a5f692a504000601b201b4e9bed954b19da108000901b20184edd503000e01b201a3a55a9e9f2befcb1cf6cf12e6d708e38f11000f01b201220ecb03001a01b201c701000607c201cf2ac9098612ccb18cefd708b9ff85ecf90699bb84a59d02e8d581f9d301d8b38195e571ad80cebb33c380a3d51ef58095b30aa780879109f4bdc6a33c000601b501a6e9ece104000701b5019b8a8554c8afad07000801b5011089a0d104000e01b501c9e15a9e9f2bfbcf1cf6cf12ebeb08e5c311001101b501cf01001a01b501c101000507c201bf02000ed12acb098612cef6e683c908bb938bbbe7069aa7ccd6c302e986aebecd01d8d0cf8bfb71bcc1e7e533ca86d28b1ef99dcaed0aa8b4c3cf09f5eb8dfd40000601b201a7a3d9ff04000701b201b3efdb54d3f8b307001901b2018cdcff5a9e9f2c81d11cf6cf12eeb508e6dd12001101b201d101001a01b201be01000607c201d52acf098612d48298abad08bdbb96d9c3069c80ddb98f02e9e987c8c101d98beaf8a771dbc49ab933d893aef71f81d8b5e10aab9dbccb09f8c69db13c000701cd0197b4bb03000701cd01e5bb8754eb8abf07001a01cd0183bb5a9e9f2c8dd51cf6cf12f3c908e99111001101cd01d501001a01cd01b701000508f80109120e0a06080a14042a060b0b02011010000701dd0112b502000ed72ad1098612d6c7f1bf9f08becf9ca8b1069ceda5eab502ea9ab48dbb01d9a9b8eebd71eb85b3e333df99ddad1f85f5eb9b0aacd1f98909f9f3e58b41000601dc01a8d1a1d904000601dc01b5fea0dd54f6d3c508000d01dc01e0ccd503000a01dc0196d95a9e9f2c93d71cf6cf12f69308eaab11001101dc01d701001a01dc01b40102000015021b12062602082604060f02080e000000010e0215171e601811250b0601010e26000a0fb2010ee12adb098612e3a4afa2d908c4b3b8b2d706a18c8fe0f302ec9192e69d01dabdbebdab72b8cbb2b53482b9c5bb1f9b88f6bd0ab3d8a7bf0a80d7cbcd3d000601b201aaf2c3ef04000601b201b6fa9d8b55b0c0e308000d01b201e1c08903000901b2018df6ef5a9e9f2cb1e11cf6cf13838508f0ad12001101b201e101001a01b201a501010000000eed2ae7098612f2c6c69a8508cbabda8beb06a697c288d702eeb99e83f901dbef9282af7395d2cab134acdfdbff1fb4b9b7990abc9392b30a88e8f9e943000601b501adcdd3a304000701b5018eff8f55f5f78707000d01b501e7e7f503000901b5018eeaa35a9e9f2cd5ed1cf6cf1392c108f7c912001101b501ed01001a01b5019301010000128b02000ef32aed098612fa97d1d5db08cee7eaf8b506a8dd9b9cc902efcda3d2e701dcc7fbe4f173c49696af34c1f2e7a11fc191d7c70ac0b0c7ed0a8cf1d0f746000601b201aefb9afd04000601b201b8d9b0915698d29908000d01b201eafbeb03000a01b201a3fd5a9e9f2ce7f31cf6cf139a9f08fb9711001101b201f301001a01b2018a010005049d010ef92af309861381e8dd91b108d2a3fbe4ff06aba2f4b0bb02f0e1a9a1d501dda0e5c7b373f2d9e2ad34d785f2c31fcde9f7f50ac4cdfda70a90faa8853d000601b601b0a8e2d704000601b601b9a3e19356bbadab08000d01b601ee8fe103000901b6018fddd75a9e9f2cf9f91cf6cf13a1fd08fee512001001b6010ef902001901b6011281010104000608ad01000f8b2b8509861398dbffc4b308dcd8aeaadd06b2f3ffec9102f49dba8e9f01dfaba2eef974fea4c6a73596bf94a91ff3f2d8ff0ad1a69dd50a9d94adaf3e000701b501b1b9e503000701b50182f49957a3bee107000d01b501f7cbc303000a01b5018ae55a9e9f2db08b1cf6cf13b9970989cf11001101b5018b01001a01b501e701000502e701e502000f8d2b870986139ba1d8d8a508ddecb3f9cb06b3e0c89db702f4cee6d39901dfc8f0e58f758de5dfd1359dc5c2df1ff8908eb90ad2dada930a9ec1f58940000601b201b4eba78304000601b201bb9bd9ef57af87e708000c01b20107f8d29504000901b201919e835a9e9f2db68d1cf6cf13bbe1098ae912000901b20169e502000601b2018d01001a01b201e401000602e7019d2b97098613afcfa1f7b508e78ce0f0bb06bac58ba7e702f7d9cafae901e1b5e096bf7689efaaa135d5f8b68f2099fbba890addfebe830aa9aeb2d93c000701b501ba90f303000701b501e2879f588bd09707000d01b5018187a503000a01b501b7f35a9e9f2de69d1cf6cf13d0b10994b911000a01b501cb01000601b5019d01001a01b501cf01000502e101cd02000f9f2b99098613b294fb8ba708e8a0e6bfa906bbb1d3d98d02f88af7bfe301e1d3ae8cd57699b0c3cb35dcfee4c5209e98efc30adfb2fac10aaadbfab340000601ac01b8f3fe9104000601ac01bcfaecf55897999d08000d01ac01828df703000901ac0192cb915a9e9f2dec9f1cf6cf13d2fb0995d312000901ac016ad9308b1ced210f9f09001a01ac01cc010005048e010fb52baf098608f4fda4a2e306c4dbeff7af02fca9e1b6a101e49987a0c777c3fdda9936aac4e39720ccdcbbc10aeef493eb0ab9d18f9137000601af01bdf0afdb04000701af018bcba75996bcdf07000d01af018dd6fd03000a01af019edb5a9e9f2eaeb51cf6cf13efa909a2f111000901af016bf302000601af01b501001a01af01af0101000011a902000fbb2bb5098608f8b9b58fad06c7a1c98ba102fdbde7858f01e4f1f1838977f2c1a69736bfd7eeb920d9b4dbef0af391c9a50abdd9e69f40000601b301bf9df7b504000601b301bfd5fca959b997f108000d01b30190eaf303000901b30194d8b55a9e9f2ec0bb1cf6cf13f78709a6bf12000a01b3019d01000601b301bb01001a01b301a80102000001070081119f02000fc32bbd098608fd89cbcae506cad3ead0b902ff839998f701e5e8a8dbe178b0c68bbf36dbf1a89120eaaab1d70af8e3bb9d0ac390858706ae9ef1dd03c185acad028fb4fb9f01c0b9938159e7bc8936a498d318d6a2bd0ee6fb8b089585bb03c3979b028edadd0195a5ad5a9e9f2ed8c31cf6cf1481af09aba705e4c302d0cd01c9fb6cd5308b1ced200fc309cf09b10983038101e701a5694d372321150f0b0705030113119e010201b600390101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block1 (.nil))
      27 2152 0xdd329cd09861cf8afee888d11aecff59ebb07f2a4a9d3d505e4effcb4e902d0e1b8c6c701ca87a1f79169ebb6ac8f308df5e5c11ceee0a3a709cfcae18d09a0b4e8d70983c692a9038ae6f89d038197b0e301a999eab16bd6a0e53783abc560000501cc01b0f2b303000e01cc01a19d5a9e9f2986d31cf6cf11cbff0b998b05eed502d0cd01ccdd1a000801cc01d301001a01cc01ab01010000131708136003021602010a10000b03a101d929d309861d858cabebc711b6a180da9107f5e0bac09f05e7b5d5c8db02d1f5be95b501cae08bd9d36a99f9f88d30a388f0e31cfbb8c3d509d3e896c709a4bdbfe50987c2919b038c94bff70382c0db8901a9e49bb36c85cbcf379bc3ef5e000501bf01b7d302000e0df00183daf75a9e9f2998d91cf6cf11d3dd0b9e8105f19f02d0cd01cdb71b000801bf01d901001a01bf019d01000804d901149102000ddf29d909861d91e8e9cf8111bdf28c95e707f99ccbace905e9fbaedccd02d389c3e4a301cbb8f5bc956ac8bdc48b30b89bfc851d8890e48309d885cc8109a8c696f3098bbe908d038dc287d10383ea85af01aaaeccb56cb4f6b937b3dc9963000501e201beb5bf03000d01e2018494d15a9e9f29aadf1cf6cf11dbbb0ba2f705f3e902d0cd01ce911b000801e201df01001901e2011490010200000a181411050218181701041402021415000507c60111050f0c0a083006122a06010c0d000a07c8010df129eb09861db7fea2f9af11d4e5aec8e90883d0fdf2c705f1ccba98a302d6c5d4d0ed01cdc3b2e3db6bd488a88530f7d59deb1dae99c58d09e4ddecaf09b4e09c9d0997b28ce30391cadedf0387e684a101ac8ddfbb6dc2f6f737fca5975f000501b801d2da9103000e01b801c1df5a9e9f29e0f11cf6cf11f2d50bb1d911000801b8019f01000801b801f101001a01b801eb01000602f401f729f109861dc4dae0dce911dcb6ba84bf08878d8edf9105f49293ac9502d7d9da9fdb01ce9c9cc69d6c82cbf483318ce8a98d1dbaf1e5bb09e8fba1e909b8e8f3ab099bae8bd50392f8a6b903898faec701acd890bd6df2a1e13894bdc15e000501bc01d9bbd703000d01bc0185fbb95a9e9f29f2f71cf6cf11fab30bb6cf12000701bc01d0f902000801bc01f701001a01bc01df0101000001070081000dfb29f509861dcd98b4c9e511e1c1ecaca30889b599fced05f5eba48ee102d8bcb3a9cf01ced7b8b2c96ca1cea6d7319af585f91dc3acd0af09ebe49ae509bbc482df099e80e0a10393ec80f5038a80a08b01ad89dbe96e91e8fd38a4cddd69000607db01fcdb02000e01b801a1f55a9e9f29fefb1cf6cf11ffc70bb9f311000801b801b501000801b801fb01001a01b801d701000501b8010dfd29f709861dd1b79ec0a311e487c5c095088ac99fcbdb05f6d7ecc08702d8eddfeec901cef586a8df6cb18fc08131a1fbb4af1dc7ca85e909ed98d7a309bcf1cab9099faa8ac70394a5ee93038ab8d8ed01ada2c1bf6ea1cccb38acd5eb5f000501b801e09d9d03000d01b80186b5935a9e9f2a84fd1cf6cf1282910bbbc512000701b801d1d302000701b8010dfd02001a01b801d3010006039c01892a8309861deaf09a879711f3a9dcb7c10891c1c1a4ef05fbe39ee7eb02db95eb8ca501d0a6d9ede36d8e96d7fd31cca1caf31de0fac6c509f5d3c29709c582f8d542000601e4019780fdc704000601e401aeb7a3c36ca680e108000901e401ede0a903000d01e40187a8c75a9e9f2aa9891cf6cf1291cd0bc5b112000701e401d38702000801e4018901001a01e401bb010100001f0302282e050517010e020810060201100000001506030a1412301815030c0506020e28000a07b9010e932a8d09861e808aabd7cd1280869a9afb0897a5ddaf9506808288dea902dd8cc9e58701d1badfbcd16ddbdcd6cf31efc1b3811df68dd1e709fcd9f0cd09cbe6df9743000601b80199a29fdd04000601b801afb39ff16cf2fcdb080009038701f982f303000e01b80188dd5a9e9f2ac7931cf6cf129ebf0bcdcb11000701b801d49d02000801b8019301001a01b801a901000505fa010e9f2a9909861e99c3a79ec1128fa8b192a7089e9dff88a906858dbb868d02dfb4d582e301d2ecb381d56eb8e3eecb3299e7c9c51e8fbe92c30a8594dbc109d3f88db343000601cf019bfdaf9104000601cf01b0c881f56dcfab8708000801cf011086c5ff04000d01cf0188fc915a9e9f2aeb9f1cf6cf12adfb0bd7b712000701cf01d5d102000801cf019f01001a01cf0193010100001b2f041806171906160f05010c12000704b301138502000ea72aa109861eaabecef8b91299bf95e1ef08a2ee95c3e10688bfdccba502e0fa8796cb01d3e2eadaad6ef6e8d3f332b681839d1ea0b3e8ab0a8ae6cdb909d9aeac9b47000601bb019de4e48904000601bb01b1ab98cd6e8cf4cf08000901bb01dda2f903000d01bb0189c9895a9e9f2b83a71cf6cf12b8a30bddff12000701bb01d6c902000801bb01a701001901bb0113840102000012e902000eb72ab109861eccb59eaca912adecdf80ff08ac8ec2bad1068fa49fd5d502e484ebbe9b01d5cfda8bdd6ff2f29ec332eeb3f6cd1ec29f93fb0a968ab1a909e49ae9eb4d000601b801a1b3cdf904000601b801b2f1c5fd53bdc2e508000901b801eeeee903000d01b8018ae2f95a9e9f2bb3b71cf6cf12ccf308d78b12001101b801b701001a01b801e801020000000ec52abf09861eea8d83e9db12bfd4cf8c9d08b49ae9e2d306959c9aaedf02e6dea3a0f101d79efbc6f770dfbacfe9339fe0bbc71edfed8a910a9ff9d8db09edd9dfe106ae9ef1dd03a4c8cacb028fb4fb9f01b49f8dd7548ec28f36a498d318d6a2bd0ffea19b07e0ccd503c3979b028edadd018be9cb5a9e9f2bddc51cf6cf12def908dfc105e4c302d0cd01c9fb69e5308b1ced220ec509cf09b10983038101e701a5694d372321150f0b070503011312d1010101bb00330101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block2 (.nil))
      23 1866 0x15ff02000cff28f909861bc6a18d97e110c3e0d4db870be7a0bcc18507c1dabde3c905c1a09c9ead02c0c8e9f6c301c0abd993f564e08484ab2de5eac7e51bbd8cdea30994aef4e108e7bba59308cbfea1ed02f7e98cb102eed4e0cf5c000601e901bfc99903001801e9017cf9b15a9e9f2789ff09000701e901d49702001001e9010cff02001a01e901fe0102000002060d1e05135f1103042e030313020110000000051504280a5a1806111a0803060d27000c01e7018328fd09861bcedee184dd10c8ec8782eb0beaf1e0b8f107c482c981a505c2f9ad80f902c1abc380b701c0e6f580a164ff86b6ff2df3f7a4d11bc5c7c997099797eddd08ea96b4c708ced0f6b902f8dce6ed02efc5d29357000601e701df90b503001901e7019fed5a9e9f27968308000701e701d7bb02001101e7018301001a01e701f3010100001317120704191312210902020812000509c9011c16050128070f040618050f03020e000c07e7018528ff09861bd2fdcafb9b10cbb1e096dd0becdab2b4e707c596ced09305c3e5f5b29f02c1dcefc5b101c184c2f6b7658ec7d0a92dfafdd3871bc9e4fed10998ccaa9b08ebc3fca108cffaa0df02f996d48b02effe8af501a2ecc9f966eef48336a498d364000501ba01e6fb8b03000c01ba017db38b5a9e9f279c8509000701ba01d98d02000f01ba01230d8503001a01ba01ed0101000015ad02000d9d299709861c85efc2898310e9f68e85b507d3879282bb05cdfcda81e702c6ad8680e901c3e7ea80bf66c8d680a12ecfca808f1bfcc6808909a9c2808308fbe6d8d908dfea9ca702feccf2f302f5a3b48d01a3fcb19f68ac9fab36d490b568000501ba01f484bd03000d01ba0199f35a9e9f27e49d08000701ba01ece502001101ba019d01001a01ba01ac0102000015a302000da1299b09861c8ead95f5ff10ef81c0ad9907d5af9da09705cfd5eae4b302c78fdf8add01c4a385eceb66e7d8b2f52eddd6dcfb1c8580eafd09acaaf8ff08fec1e88d08e2bcf0f302ffc0cdaf02f694a5d101a4adfccb68cbe6c736e4d49968000501bb01f8c5c103000d01bb01c0af5a9e9f27f0a108000701bb01f08902001101bb01a101001a01bb01a201000507fa01070081000da3299d09861c92cbffecbd10f1c799c18b07d6c3a2ef8505d0c2b395d902c7c18bcfd701c4c0d3e38166f799cc9f2ee4dd8bb11c899ea0b709addfb5bd08ffefafe708e3e69b9902fffabacd02f6ccdeb301a4c6e2a168dbca9536ecf68b18d6a2bd0efae6836b000c01d2017fd3cd5a9e9f27f6a309000701d301f1db02001101d301a301001a01d3019d010100000d1a0c051001080f02061918051101021016000701e101158502000dad29a709861ca7e691bcf310fea3d7a4c507dca7bef9ab05d4e19d8c9702c9b7eaa8b901c5d4d9b1ef67c4dfcaf12f87fcf3bf1c9eb1abd909b4e5e3f30986d396a908eab4eed703829bdce302f8e6fa9d01a5c2decf69aabc9b37969fc563000501e0018688cd03000d01e00180b3e35a9e9f2894ad09000601e0010af9f503001101e001ad01001901e001158401020000060d011e1e1e3309020412010c00000001020e0a0f081201061818180f0a0e25000a06a0010db929b309861cc19f8d83e7118dc5ee9bf107e39fe0d2bf05d9eccfb3fb02cbdff5c69501c786acf6f368a1e6e2ed2fb2a38a831cb7e1ecb509bda0cee7098ee4c4c508f2acecbb0384f6ec9702fbb9cee901a6d7c0d36a8991ef37c7eaf15f000501d10193cbd903000e01d101a7975a9e9f28b8b908000701d10183e102001101d101b901001a01d101e7010100000609071a1e110f020602300414010e140008039001e302000dbb29b509861cc5bdf6faa511908bc7afe307e4b3e6a1ad05dad997e5a102cc91a28b8f01c7a3faed8968b1a7fc972fb9a9b8b91cbbffa1ef09bed58ba50990928c9f08f3d696e10385b0d9b502fbf287cb01a6f0a6a96a98f5bd37d08c61000601bb0195ec9b03000d01bb0181bab55a9e9f28bebb1cf6cf11adc90b85b305e4c302d0cd01c9fb1b000801bb01bb01001a01bb01e20102000014cb02000dc529bf09861cdad888cadb119ce885939d07ea9882abd305def881dbdf02ce8880e3f101c8b880bbf768feedfae92fdcc9a0c71cd192ad9109c5dbb9db0996f5f2e108faa4ea9f0387d1fbcb02fe8ca3b501a7eca2d76ae7e7c336caf2e368000501d501a18ee503000e01d5019acb5a9e9f28dcc51cf6cf11b9f90b8dcd05e8d302d0cd01cb8b1a000801d501c501001a01d501ca010200000103020101170205137810060243020201011218000701c00114b902000dcd29c709861cebd3b0a4d311a6fee9e2e507eee898e78b05e2aaa3a0f702cfcdb2f7d901c9aeb894cf69bcf2e0912ff8e2da9f1ce28882f909cbadabd3099cac91c908ffca93b70389b9b0c302ffee86bd01a8cfb9af6ba6f5fb36eb939b18d6a2bd0faa90ed07e0ccd503c3979b028edadd0182e7c35a9e9f28f4cd1cf6cf11c4a10b949505ec8b02d0cd01cc8369e5308b1ced220dcd09cf09b10983038101e701a5694d372321150f0b070503011314b8010201b900270101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block3 (.nil))
      32 2646 0x18e5020004000601d40119e9de8986c90fbfb8b8d0df0b88df96958d0785c899def1059592e89af503d89fdcdcaf02acc2ddf4fb029bacd19de901b4a88592fd0180e5df8dc73c00050198013c8dacb0ff050060019301260c9703001a038c01e4010cbd024dbd9a9b93db0c97289109865eb9c5dfa32af79fd9ed19e19382db08cb86abc908a0fa94cb02e0a8dc9902d7ddd8e701d3b2848f39000903d3019fe59503000901f901c9d5fd03000501f90191996df3c524d1971cf6cf15fdc10e000701f90191f702000901f9011b0c9703001901f9010cb20104000018c502000c9f2899098619fad9b0e0c10fc9cf9da0a70b9081de84e5078a98b09aa90598c589e08d03dad5f4d6f702ae889088e3029ce6dfcde101b59ebcebd50181baabbacf5ef7cac4cb3cb4e9cec72b93b993c519f288d8c308d0d89dc108a6b0b3b3088cbeb3cd06ae9ef1dd02e290919102d9bfbbef028fb4fb9f01d4bcf0d701cfa68a018c000614d9010197e2abf5019488f58b74a8fdfb60ca9bf912000501da01b4a8ad03000901da01ccd6d5028edadd75de916ebbdd24e99f1cf6cf168bf916000701da0193ff02000901da012e0c9f03001a01da01c4010ca30203000018b502000ca3289d09861a839784cdbd0fcedacfc88b0b93d381fcd1078cc0bbb885059a9e9ac2d903dbf180d49b02aeeae992d7029dc3e6e5dd01b5d9d8d8810181e4d1d1935f96ccf79f3cc8c89dab2ba1c5f0b119fac3c3b708d3c196bd08a98bc2e7088f91889902e383ebcd02dab0adb301d582a6fb0180000901c901bec9f903000901c901ce978103000501c90184cd6edfe924f5a31cf6cf1693950e000701c901958302000901c901270ca303001a01c901b401000606b801ab28a509861a9492aca7b50fd8f1b497d30b9af5c9eca9079190d1f3bd059dd0bc87f103dea798cee302b0b09ba6bf029efdf595d501b6d090b0d95fd4d1dcc72bbddfaa891a8bb9999f08d99388b508aec1e1cf0894b6b1b102e4eba0c502dc9290bb01d68d93c368000901e301d38d9103000901e301d197d903000501e301d1c56fa881258dab1cf6cf16a1cd0e000701e301978b02000b01e301ab01001a01e30195010100001503041305270419160202020c0602011016000a1195010caf28a909861a9cd08094b10fddfce6bfb70b9ec6ede4950793b8dd9199059fa9cceabd03dfc2a4cc8702b192f4b0b3029fdafcadd101b78bac9d855ff3d48f9b2bcbec86f51a93f4849308dbfc81b108b19cf18308978985fd02e5defb8102dd8381ff01d6d2c9e7690009038c01ddaedd03000901c601d2d885028edadd76f8816fcc8d2599af1cf6cf16a8e916000701c601988f02000901c601250caf03001901c601188502000504cc01d302000cbd28b709861abaa7e5d1e30fefe4d6cad50baba3abc7cf079bc584b99b05a5a1c7c3c703e3e18ec2c502b3ecac938901b8dacdd89f60e09cc0c12bfd98cbef1ab1c1faa908e5eba8e308badbe6f908a0aaae8702e8f3f7d302e08e8fad01d8c5c7e566000801c6012081a4a704000901c601d7f99f028edadd77fed370cab725c3bd1cf6cf16c28b16000701c6019bdd02000b01c601bd01001a01c601d20102000017c502000cc128bb09861ac2e5b9bedf0ff4f088f2b90baef4cfbfbb079ded8fd6f705a6fad8a69303e4fc9abfe902b4cf859cfd01b995e9c4cb60ff9ef3952c8ba5a8db1ab9fce59d08e8d4a1df08bdb6f6ad08a2fd82d302e9e7d28f02e0ff80f101d98afe8974a8fd6f000504df011f81c8ef04000801c30104d9b9cb04000501c301a58f70eec325cfc11cf6cf16c9a70e000701c0019ce102000901c001240cc103001a01c001c401000606a001c728c109861acfc1f7a2990ffcc194ae8f0bb4aec5b39d07a1a9a0c3c105a9c0b1ba8503e6e4ecbbdf02b5e38aebeb01b9eed3a78d61ade2bf932ca0b8b3fd1ac6d585cb08ecf1d79908c1bfcdbb08a6f981c502eb9599e902e2a8ab9701d4cbb3c16385e49166000501c301afabf703001101c301dee954d59325e1c716d4910b000801c301a701000b01c301c701001a01c301af0101000017a902000cc928c309861ad3e0e198d70fff86edc2810bb69797af9307a2bda692af05aaacf9ebab03e7b2b2bab102b694b7b0e501ba8ca19da361bda3d8bd2ca7bee2b31acaf2bb8508eea693d708c2ed959508a8a2abeb02ebcf878702e2e0e3f901d4eda2af6395c7df700005039a01b4979903001001d90178f28754d59325e7c916d7df0c000701d9019ee902000b01d901c901001a01d901a801000501d901120e1c351910080202020607060e0e000707e001179b02000ccd28c709861adc9eb585d31084929fe9e50bb9e8bba6ff07a4e5b1b08b05ac868acdf703e8cdbeb7d502b6f790bad901bac7bd89cf61dca68b912cb5cbbf9f1ad3ada5f908f18f8cd308c5c8a4c908aaf580b702ecc2e1c302e3d1d5bd62000504c20163b58efb04000804c2011101c10198c354d59325f3cd16defb0c8c9505e4c3039fed14000b01c401cd01001a01c4019a0102030006038101178702000cd328cd09861ae8faf2e98d108be3aba5bb0bbfa2b19ae107a8a1c29cd505aecbe3e1e902b88b9689c701bba0a6ec91628ae9d78f2ccadecac11ae085c6a708f5acc28d08c9d0fbd708aef0ffa902edf0a99d02e4faffe301d696ccd563e4b9e565000501bd01ccafc303001101bd01d29d5a9e9f2685d308000701bd01b08b02001101bd01d301001901bd0117860200050699010cd528cf09861aed99dcdfcb108ea984b9ad0bc18b8396d707a9b5c7ebc305afb8ac938f02b8bcc2cec101bbbdf4e2a7629aaaf0b92cd1e4f8f71ae4a2fbe108f6e0fecb08cafec3b108b09aa9cf02eeaa96bb02e5b3b8c501d6b8bbc363f49db336a498d31ed19ae569001001c40179e5bb5a9e9f268bd509000701c401b1dd02001101c401d501001a01c401ff010100000107008116ed02000cdb28d509861af9f69ac3851095fa8ff5830bc6c4f98ab907acf1d8d88d05b1fe85a78102b9d0c89daf01bc96dec4e962c8eebcb72ce6f884991af0fb9c8f08fafeb48508cf879abf08b496a8c102efd7de9502e6dce2eb65000601c001a3c89d03001901c0019f955a9e9f269ddb08000701c001b6d302001101c001db01001a01c001ec0102000016cd02000ce528df09861b8f90ac93bb10a2d6cdd8bd0bcfd092f68707b2d5f4e2b305b69cef9dbf02bbc7a6f69101bdaae493d76396b4bb892d8a97eca71b868ea7b1098284e2bb08d5eb818108bae4fbff02f1f980ab02e8f6fed561000501d80164f2baa304001801d8017affab5a9e9f26bbe509000701d801beed02001101d801e501001a01d801cc01020000033512060f080115030f08010c0408011016000701c501169102000cf928f309861bb9c4cfb4a710bc8fc99fb10be1e6c6cda307be9eacf6ff05bedac38abb02bfb4e4a7d501bfd2efb1b364b1c0b8ad2dd0d7bcc31bb0b4bdf5099091bfa708e3b2ce8508c882a2fb02f6bbc4d702edabb6a901a2ecc9f966909eaf36a498d318d6a2bd0ee6fb8b07e0ccd503c3979b028edadd7cbfd75a9e9f26f7f91cf6cf11adc90acfa105e4c302d0cd01c9fb69e5308b1ced230cf909cf09b10983038101e701a5694d372321150f0b07050301131690010201be00390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block4 (.nil))
      23 3655 0x40a0603012c310317190d08010101011000000011040606251805161702190c0c2100070fd5010719b501000002000601d30118c8cacff0950ededffcdcf30ac3d6ebb08912000c01c10103c19cf9908306000601bb01028dc4c8d6b506000601b5017ac289e1bb05000501b0013996a6d89305006001ab01260bcb03001a03b801d5010df10249d9dfefd0bf0bcb27c5098606d9cec4aa9d04f4f5a9c9d1029defc1b8df01abc2f488b959ec989ce728ebadf5e918c0b593bf0895bcb19507edb6efef02cf92a5a502c6fcebdb01c98afce351000503c70183d4a11ebbec8f12a3f48909c9d5970f0005028d01c690916fb6a56cdadb22eccb1cf6cf14f4ad120007028d0195c1020005028d0139f71ced1f0bcb07001a03c701ea01000519ad010602a10118d188a3dd910ee3ebaf84d70ac7a88fa7f512000c028f0103c2b8858da7060006028901028ea1cfeeb10600060283017aecaff7ff05000501fe0139aa85a6f705001401f90107d7c997dd05000503db010a01ef01028fb4fb04000601ea0101c4dbb7f905000703db0182c985018cc1a7fb08000503db01d38bc959b599b707000503db019ae6ad41c992d307000503db0180edd72eeb8da907003501ba01340bcf03001a04ab01bf01040402010220020c07040221020f0101100549f398eb97b30bcf27c9098606dbf6cfc7f904f6cebaac9d029ed29ac2d301abfe8ff4e55a8b9acfbb28f9bad2d518c8effeb30898a5aa9107f091ffa302d085ffe102c7eddd9f01c9d0b38760000504ad019ae6ad1ec6aec312aa9bf509ccfcab0f000604ad0180dd6fdce16d809f22f8cf1cf6cf14fbc911000702f10196cd02000602f1018b1ced1f0bcf06001a04ad01df01030000042808130528071b150e000c0c98010602f30118d5a78dd3cf0ee6b18898c90ac990e1a3eb12000c02e10103c385cb8bf906000602db01028ed093baaf06000602d5017b81c383a105000502d00139b3f4cea905001402cb0107d8f2c28305000504a0010a02c1010504a0010502bc0101c4fda6e705000704a0019baedb018cd9c0a574a8fdfb5be2ef9759c4cbe914000504a001a6afb341d4b7cd07000504a001898fc92ef395b707000504a001cbcfdd1dec99a31cebefdf1c91f3a10f000904a001adafeb11f48f9507000504a0018e8ff10ce59d8f07000504a001cecff509b0d18b07000504a0018f8ff905fc858707000504a001afaffb04a1df8507000504a001cfcffd02c7b983028edadd0b002101bc01480bd103001a04df01b301040403031a02010c040b020101150c050408120549fff5a8faed0bd127cb098606dd8ad596e704f7bb82ddc3029f83c787cd01ac9bddeafb5a9adbe8e52980c1818b18cd8db3ed0899d9e6cf07f1bfc6fd02d0bfecff02c8a6968101c9f38e9962000504cb01a6afb31ecbcfdd12adafeb09cecff50f000504cb01c7b9836fefff6d938122fed11cf6cf14ff9712000704cb01979302000603a301951ced1f0bd106001a04cb01d901030300060ec2011b9f02000bd527cf098618dde4e1c0cb0eebbcbac0ad0acce2859bd71c000c038c0103c4a0d7899d060006038601028fad9ad2ab0600060380017babe999e505000502fb0139c7d39d8d05001402f60107dbc596cf05000507f8010a02ec010507f8010502e70101c5c184c305000607f80190ccfa87018d89f0f974a8fdfb5c82b6b359e3b0cd4a82e7b743bdc1bf41eb81c136a498d33099d3ad2f83a5d326e2ffa91ed692911df6baef1cf5e59b1c9bc9e518d6a2bd17a1e5ff12b3d7d711faa3a90ee6fb8b0d92d0f50ce9d08b0ac9c5d109d1f78909b3edf707e0ccd506919d9d05fe8be304f7d3d904b0f0a704a39ad903c3979b02d0c3b102c8a9cf028edadd0191000601e701699fff5a9e9f56e3ed54d5930c000601db011c9cb11586b311adc910f7b70f84c90cb2eb0c8c9509c8dd07f1e707d99907829105e4c305d2bd0581c30490f904848703989f0380f502d0cd02c8b302bdaf3f000901a8015d01001b01a8011b9d014a99aea4c1e109cf27cf098606dfb2e0b4c304f99493c08f029fe6a091c101acd6f9d7a75ab9de9bb9298ecdddf718d5c89ee1089cc2dfcb07f49ad6b102d1b3c7bb02c99787c501cab8c4bd74a8fdfb43bdc1bf1ed6929112b3d7d709d1f78904f7d3d902c8a9cf7096bb6db8c5238ad51cf6cf1586b37a000701e701989f02000601e701a91ced1f0bd506001a038c01cf010300000d02130a18018c340c0202040202010e15000a039b010601d30118eac19fa4850ef38dc5fc830ad29bfb8fb906e2eef1a18d18000601bb0103c689a9859306000601b5010290b8e5b6a506000601af017beba2bbcb05000501aa0139e5a193a305006001a501260bdb03001a03be01fd010dc5024abfc3ddec8f0bdb27d5098604fbd9ecd48102a0faa5e0af01adafe3b9e95ae8a1e7b729a3e0e99918e2a0bf8f08a0e0958507f8a3adbf02d2e18f9502cac0b1eb01cba0d54a00090299011ee5f5df040009029901b390e9028edadd70d09569d691239cdb1cf6cf15919d16000702990199f10200050299013ac71ced1e0bdb07001a03be010513cb01130e040648020c0a301818361c08040310000000012044080d011e1305020a1f000a13aa010601f6011983fa9aeaf90f82afdcf3af0add8fe6f6fd06e9e792faa118000601de0103c9daccfcff06000601d8010292cffafe9906000601d2017cea94ff9705000501cd013aa0bcffcf05001401c80107e7b993a50500050399010a01be01050399010501b90101c7f1eaa105000603990192ac8d8d018ee3cbf309003d01a5012d0be703001a03ad01bf010da1024b8beed0c0eb0be727e109860580e59efbe502a3a2b0fe8b01aee1b6feed5bc5a8ffb329ce86ffdd18fbd0ffeb08a99afff90880b4dbdb02d5bc9ec902cd9386b701ccf0f8df4b000903ad0185bcfb030009028801b7d1ed028edadd71c3c96ac2b523c0e71cf6cf15a6f11600070288019d95020006028801831ced1e0be706001a03ad019f010300001a850200090006028a01199db396b1ed0f91d1f3eadb0ae883d2dec106f0dfb4d3b518000601f20103cdabf0f4eb06000601ec010294e790c68d06000601e6017de987c2e305000501e1013adbd8ebfb05001401dc0107efb1918905000506a1010a01d2010506a1010501cd0101c9bd83b505000606a10193c0ef91018ff4ddef74a8fdfb5def8cc55bcaa4bb4a82e7b744eb89994394abe721003901a5013201001b01a5011a84010d83024bd899c395c70bf327ed09860585f0d1a3c902a5cabc9be701b0938ac3f15ca2b097af29f8ad96a1199581c0c708b1d5eaed0888c689f702d897adfd02cfe5db8301cec19bcb4c000901d201a5849703000901d201bc92f1028edadd72b6fd6baed923e4f31cf6cf15bcc516000701d201a0b902000501d2013bbf1ced1e0bf307001901d2010d820104000001070081000b000601d30119aeaebe8be50f9be8d8baa30aefa69ace9906f5afcb8eed18000601bb0103cfe288efb306000601b5010296a19ef68506000601af017ebdd3efeb05000501aa013b839689c305006001a501260bfb03001a03ae01df010cf9024c8b8bbaa3af0bfb27f509860589a2f2e8e102a78feeafcf01b189c29cc95ce0b4fcd72a94c6cff919a5f796af08b7a7dce5088dfca8df02d9fee2f502d1c7be8b01cfcc88934b000903a801ba88ff030009028901bf93c903000502890183f56bf6f123fcfb1cf6cf15cafd0e00070289018adb0200090289011e0bfb03001a03a801ef01000509e90106028e0119c7e7b9d2d90fab8aefb1cf0afa9a86b5dd06fca7ece881058eaea590c503d3b3ace79f24000601ea010298b8b4bdf906000601e4017fbcc6b3b705000501df013bbeb1f5ef05001401da0107fcceb88505000503c3010a01d0010503c3010501cb0101cc8fd88105000603c30195b8e7ed0191e6d19309000503c3018cf0d15ce49caf4a82e7b745dee3d544859dab36a498d331e8a2cf1b0035019f01330c8703001a03bf01a9010cd5024cd7b6acf88b0c872881098602a9b7f9cdab01b2bb95e1cd5dbdbc94d32abeece6bd19bfa7d78b08bfe2c7d908968dd6fb02dcd9f2a902d49a92d701d19caaff45000903ca01d9d09b03000902a001c3d4cd028edadd73f7a96ce39524a1871cf6cf15e0d116000702a0018de702000902a0011d0c8703001a03ca01d4010300001903021815023114040f08010f0a0e14000906b001198f0200040006029b0119d4c3f7b6930fb2dbfaeda50affd3fca9bf06ffe3fdd4cb0590f3fea4b703d59bfee39502aacbff9c990299c3ffa1f330000601eb017ffbffd59d05000501e6013bdbffec8505001401e1010880cab6f705000503b0010a01d7010503b0010501d20101ccf5a4cb01a2ecc9f901968398ef0192af9a9174a8fdfb5fbc9bbb5d92b3c54a82e7b74681bee744a78c992c003901aa013201001b01aa01198e0104170c04170207150403060101010403030212054cfdcbe6a2b90c8d2887098601b393ffc48f5debffe0d12ad3fff1df19cbfff7b908c3fffd93089a96ae8902de87ba8302d5c3bcfd01d284bcb551000901de01e9b3e903000901de01c5f58f03000501de01b1836d99a724b38d1cf6cf15ebbb0e000701de018fad02000b02f7018d01001a02f701c7010400000006000601e30119dd81cba38f0fb7e7ad95890b83a5a0a1ab07828c88f2a70592cd8f878303d6b78ae0b902abaed8a68d029aa186b9ef30000601b3010180a6a5ebe106000501ad013befdebae905001401a80108839d8bc306ae9ef1dd0a000a019e01028fb4fb9f0500420199012901001b01990118fd010cc1024d9784e1e9ad0c91288b098601b3cf9bb0bb5e8b8293a52ae28ccecb19d4bae2ad08c6e8f68f089cf1bdbd02defb94bf02d6b4aec101d2c9f2d974a8fdfb36a498d31f90b2e30ee6fb8b07e0ccd504c7b5bb028edadd74d7bf6dbdb324bf911cf6cf15f2d70c8c9505e4c30390b101c9fb69e5308b1ced1c0c9109cf09b10983038101e701a5694d372321150f0b07050301130cbe0103019d00290101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block5 (.nil))
      18 2142 0x29010616020609091404180414180d0901021200060a94011e010102160301050d060e22181a120510000013000806cd01ed020003000601dd0117eba4b5c1c106000601d7010a9bd8e089e506000c01d10103b3f2f5adf706000601cb010285c4f9cee106000601c50176f0e5e9cf05000501c00137bd95f5c705001401bb0107b7e9a0cd05000506cd014c01b101280b9f03001a03af01ec010ef90247c1eda0c4c30b9f279909860ea6e2d3a7a706c095c8e3a904e2a0f18d8d0295b1edcbe301a6b7c1e0d55796fdefcb27d0a1f8c517e3adfbc307f6b9fec107cfccc6b302c599c29102bda38aef01c38fa7d757000501fe01858d9d1dc891d311debde509a5a6bb0f000501fe01bcb9cd6c8f9169bdef21e89f1cf6cf14a4f912000701fe0189bd02000601fe019b1ced200b9f06001a03af01f601000506d60101031a0b08052a300803070c010e0e000516012d010101176213220b06040a070104011011000c13ee010601d30117fc9fdd9bb906000601cd010aa2fba7f9bd06000c01c70103b6a98da8bf06000601c1010286ff87fed906000601bb0177c5b296d705000501b60137e4d3938f05006001b101260ba703001a03ad01b5010ee10247f4df97d2ab0ba727a109860eb0f9b7f6ef06c4e5df9ee104e5d392d2a50296f79fdfcb01a7adf9b9ad57d582d4f327ecbbb29d17f4a3d1ab07fc8bf0b907d582e59b02c780f78902bf84edf701c49a949f57000501fc01b3b1b51ddd96bb11eb8dbd09abf4e30f000501fc01be9ae56cdc896a88f72280a71cf6cf14b3b112000701fc018bd502000601fc01c31ced200ba706001a03a701da01030000360c051609480d010a010a10000703af011d9b020004000601ec011884ddb188b50eb684ea9ed30aa6cccbf1a912000c01da0103b7c499a5e306000601d4010287dc8f96d506000601ce0177efd8ad9b05000501c90137f8b1e1f305001401c40107bfe19eb105000506c9010a01ba01050d95010501b50101bff9ecbd0500050d95013d01ab012b0bab03001a039a019a010ecf02488e9893999f0bab27a5098606c78deabcbd04e7aca3b4f10297d9f8e9bf01a7e995a5d957f48587c727fac88f8917fcdebc9f07fef4e9b507d7ddf4cf02c7f4d1c502bff5dfbb01c4dfcac351000501ef01cac3c11de7d8ef11f1b5a909af9bf70f000601ef018bb16d82c56aaebb228cab1cf6cf14bacd11000701ef018ce102000601ef01d71ced1f0bab06001a039a01cd010400000403022b0202016c1e01051602100a0c0a011218000a06ca010601d8011888fc9afef30eb8cac3b2c50aa8b59ded9f12000c01c60103b891dfa4b506000601c00102888ad2e2d306000601ba017884ebb8bd05000501b5013882a189a505001401b00107c18ac8d705004c01ab012701001b01ab011d8d010ecb02489af4d0fcd90bad27a7098606c8a1f08bab04e898ebe69702988ba5aeb901a886e39bef5883c6a0f12881cebdbf1880fbf1d90880a9a5f307d98bbca902c8aebee302c0ae989d01c582a5d552000501f501d68cc71decfa8911f4c99f09b0efc10f000501f501bfc3d76d95e36ac19d2292ad1cf6cf14be9b12000701f5018da702000601f501e11ced1f0bad06001a03a001c60103000018020604182d1206030e0a180e0801021016000a03b401e7020003000601dd011895d8d8e2ad0ec09bceee9b0aadef93e18112000c01cb0103b9fab1a0ab06000601c5010289969dc6cd06000601bf0178c4a4daa305000501ba01389feeffbb05001401b50107c586c7c905000506cc014c01ab01280bb303001a03af01e6010eb70248c18a8aa7870bb327ad098606cbde80f7f504eadec4fa8902999faafda701a8dfccfeb158b289ecef2896e1c8e1188dd492870884c6dbad07dd9493b702c9dc86bd02c1d7c2c301c5eab78b74a8fdfb41f8e7d91dfcddd711fe858109b5ea9f650005028401c0ecc96dcfbd6af9c322a4b31cf6cf14c9851200070284018ef902000502840138ff1ced1f0bb307001a03af01b301040000140202080c05012e0205101b1803110515000603af01070102182f011217070f09010c0d000b06e0011c9d020004000601d80118af91d4a9a10ecfbde5e5c70ab8e2ffc8c512000c01c60103bdcbd5989706000601c001028badb38ec106000601ba0179c3979def05000501b50138db8aebe705001401b00107ccfec5ad05004c01ab012701001b01ab011c9c010e9302498db4fcfbe30bbf27b9098606d2d6a2d18904efe9f7a1ed029bc7b69b8301aa91a0c3b5598f9184eb28c187dfa518a784d2e3088d81c6a107e5a5c1d302ccb795f102c4aa978f01c7bad9f752000503d601be9dfd1e9ca4f31290fcc509bfdfdb0f000502ab01c3bead6ec2f16bea8f22c8bf1cf6cf14ded912000702ab01929d02000602ab01bb1ced1f0bbf06001902ab010e8e01040000010103090e011701175b1737060e02031017000a03c3010602960118c4abe5f9d70edc9aa3c9810ac1ee99b49312000c02840103c0cfb391b106000601fe01028d96858ab706000601f8017aacf6d69905000501f301398cb7b0e105001401ee0107d3cd98eb06ae9ef1dd0a000a01e401028fb4fb9f05000501df0101c3f5ebaf01a2ecc9f9018fb89883018bf8defd74a8fdfb5ba3e0df598782a14a82e7b742f88b9b41a7a3e536a498d32fe888812ed2f4ff26e2ffa93c003501ab013501001b01ab011be1010df10249cd83b1ed850bc927c3098606d8babedbaf04f488e198ab029dbe94f3e501aba5a692a359dcd783bd28e4a7c7b318bc97de85089487f4d707ec89a89502ced8b88702c6c4b2f901c8e8a1d174a8fdfb42f88b9b1eb6caf512a0e09309c881cd04f7d3d902c5d7eb6fa3876cc7f922e6c91cf6cf14f0df0c8c9505e4c30394fb01c9fb69e539ed1ced1f0bc909cf09b10983038101e701a5694d372321150f0b07050301130df0010301af001b0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block6 (.nil))
      18 2236 0x1000601dd0116f0a6b5d5bb06000601d70109e6fe97808706000c01d10103a2aa87d5ad06000701cb01faffd1b39b05000601c501728bbca2f505000501c001359ef9ff9d05001401bb010791bad5ff05000503d5014c01b1012801001b01b10121cb0110e90244d0f3a180b10ae526df09860ddcfdb9e6bd069ed0a5f4b304c9d4bdf7bf028a9ae1fc91019fdcedfdd753d59b91892683e9b6a716e8d8edb107cdc8a4bb07a8a3a78102b88be2ab02b0be9cd501bba0d4cd74a8fdfb3eb5c6ef1cafcee11182fc8708d9c6a70486e6d702afd8ff67e1ab659dd520b9e51cf6cf13bca308eced05e4c302f9cf018c000502b30135f91ced200ae507001a03e401e501030000140a0102011a0a1c081918190d0c0e000000040201180219150310060216100a0c030901122a00071c01040103020f09180e200101160210080e040402011415000c0ad5010601ec011796bbeeffe906000601e60109f7abf8dbad06000c01e00103a7e3fdc98f06000701da01fea2b1df8905000601d40173c9e888a705000501cf0135f7e3e1df05001401ca01079daed2d505000503dc010a01c0010503dc010501bb0101b989aa91050005118c013d01b1012b01001b01b10120a50110950245c3b3ccffbb0af726f109860df3f0dc99bf06a984d8ba9104d1a5c9b395028dd6f2e8db01a1e7aba59d54e0e5f58326c3a2d88d178ee1cebb07daa0c4e907b4bdacab02bc94b9b902b4ba9bc701bdd988ef74a8fdfb3f9dd8a51cdef9cb119fafad08e8888d048dc89d02b3d3d5698eb966c6c720eff71cf6cf13dce108fbcf05e4c302fec5018c000502a60136d31ced200af707001902a6011092010300001d010e1c12060e041d01181312070401100000002103262116011609130903030927000906fb01140202450810161d030b0a010c000606fb010107008104000503ab010601e70117abd680d09f06000601e1010a80b792c6fb06000c01db0103aae7dbc2a906000601d50102808b83daff06000601cf0174b3c7c0d105000501ca0136a990a6d905001901c5010503b0010a01c0010509f6010501bb0101bab2d4b705003d01b6012a01001b01b6011fd1010feb0246838281f0dd0b8126fb09860e80cd99fcf906aee8f4c4b704d5c4b3a9d3028fcdd1c1bd01a2fbb0f48b55aeabf3d526e6c2c09b17a3f4d9dd07e1a6f39f07bba192ed07a3fda69302beb5dbcf02b6d4b7b101bf86d0c956ebdee736a498d31cf99fcd0ee6fb8b07e0ccd50491a98b028edadd69eecf63aa83218e811cf6cf13eee70983e905e4c30381a30191000601f001851ced210b8106001a03a101e801030000071a2d010217180514040c0202050e14000a03c7010601dd0117c9ade68dd106000601d7010a8d93d0aab506000c01d10103af86c5b8e706000601cb010282d0dceef106000601c50175c7cd8fbf05000501c00136ee9bbab705001401bb0107ad9ece9d05000506c6014c01b101280b8f03001a03ba01e101000503ba01dc89b2a8f30b8f278909860e92b58a889706b6f59becb904dbbcae82dd0292a789a49301a4cad2afa5569af4a4fb2797ef859517c1c2cff307eb969ad107c4e088e302c1cad8a102b9dfc4df01c0f9cec7510005028901a8c4ed1d9e888311c59eb508fbb5950496caa502b8f79d6af5a168a7df21b88f1cf6cf148889260007028901858d020006028901cb1ced200b8f06001a03ba01b00103000011021f0e022012050708082709030e0000000e07081316021829041b0c0903010e2600071401110d014d0e0325060c0e06050c0d000c0a95010601ce0117d1ebb9facd06000601c8010a90e4f4a2a106000c01c20103b0a1d1b68b06000601bc010283ade486ed06000601b60175f1f3a68305006501b101250b9303001a039101c3010fb50246f5c2adefe70b93278d09860e97c0bcaffb06b99da78a9504dd95bee5a9029389e2ae8701a585ee9bd156b9f6d7cf27a5fbe28117c9fdbae707edff93cd07c7bb989702c2beb2dd02bad0b6a301c1bf84eb57000501e001bfd6f91da8cab711cbc6a1099bb0ff0f000501e001b9e7e96b9bdd68cda321c4931cf6cf148fa512000801e0019901000601e001df1ced200b9306001a039101a1010300001eb5020009000601e20117d68aa3f18b06000601dc010a92cdc69e9706000c01d60103b0ef97b4dd06000601d0010283dca7d2eb06000601ca01768786b1a505000501c501378be9b0cd05001401c00107b19acd8f05000503ba010a01b6010503ba014201b101290b9503001a03f601b4010f9d0247829eebd3a10b95278f09860e9a8695c3ed06bab1acd98304de828796cf0293bb8ef38101a5a3bc91e756c9b7f0f927ad8290b717ce9af0a107efb3d08b07c8e8dff102c2f89ffb02bb88ef8501c1e1dffd570005048101cb9fff1dadebd111ceda97099d84c90f000502c501baa08f6baefb68e08521ca951cf6cf1492f312000702c50186df02000602c501e91ced200b9506001a0481019a010400000511021602170118420609040b010e000000180102170118111601071910170303041028000a03dc010602a90117dec7f7de8706000602a3010a969eea968306000c029d0103b28aa3b2810600060297010284b9aeeae706000602910176b1acc7e9050005028c01379fc7ffb105001402870107b3eda1db06ae9ef1dd0a000a01fd01028fb4fb9f05000501f80101bdc986df01a2ecc9f9018ae58ff30187b4978d74a8fdfb58a98a8f5695c8f14a82e7b740e2b28b3f98acf536a498d32ea1dad12d91b2af26e2ffa91db8ae851cdcc2fb1be1839748003101bc013701001b01bc011e97010b0604270c040c130d0906020c05479bd7e79a950b99279309860e9f91c7ebd106bcd9b7f6df04dfdb97f99b02949de7fcf501a5ded7fe9356e8baa3cd27bb8eeda317d6d5db9507f29cc98707cbc3efa502c3ebfab702bbf9e0c901c2a796a174a8fdfb40e2b28b1db8ae8511d5828309a0abdd04f7d3d902bb90db6bd5b76985c921d6991cf6cf149a8f0c8c9505e4c30387eb01c9fb69e537fd1ced200b9909cf09b10983038101e701a5694d372321150f0b07050301130f8b010301c0001b0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_19Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block7 (.nil))
      15 1935 0xe040301011419020101300e0604250c10000b07d0011201e20109aed2a9febd06000c01dc01038fc68dffbf06000701d601efdda1ffd905000601d0016cfbecc5d705000501cb0132ecffba8f05001401c60106e8b9b6e505000503cb010a01bc010503cb014201b701290aa703001a03f901ab0113d90241c6c0a5f5ab0aa726a1098615eceae1fcb90d8e8cedfdef05fae2f7e7e104afaef9ffa501fea0fda2cb0198c6feaead4ff4b5fff324a9a4979d15e5c8f4ab07a1edd1b906fe9ef89b02aa8aa88902a2e8bcf701b2eccb9f5d0005048a01ceeeb51b8cc9bb10a192bd08a7c79d03efc1ad02a287e5638d8960d7f71effa71cf6cf12ccb108b9ff05e4c302e8d52f000602c201c31ced210aa706001a048a01d501030000332407190a0c030d0c010a1000051a01020306110113055f161b180705020204020101011415000f0b8001278f020004001202a10109b0bafbfab306000c029b01039093d3fe91060007029501f08be5cbd7050006028f016d90ffd0f9050005028a0132f6eee1c105001402850106e9e2e18b0500050b80010a01fb01050b80010501f60101aee0c6cf0500050b80017ff8d2a37ce9c4dd74a8fdfb51b5bfff4fb7c3814a82e7b73bdab7bb3aa097c536a498d32ad2f0e129cdec9f2c003501c8013401001b01c801278e0109090c120a0b04020202010d010210080801120541d39ce3d8e50aa926a3098615f189cbf2f70d90d2c791e105fbf6fdb6cf04b09bc2b0cb01fed2a9e7c50198e4cca4c35083f7999d24b0aac5d315e9e6a9e507a3a28df706ffccbff502aac495a702a3a0f5d901b38fa6b16f0005028a01dab7bb1b91ead510a4a6b308a995d303f0a1c302a2c08b63a0a760ead91f85a91cf6cf12cfff08bbd105e4c302e99b2f0006028a01cd1ced210aa906001a03c101c7010400000e06020301041817011811071304151902021218000516011a18185f16020104140b0d020a0b01011011000b03c10126bb020004001201d80109b5f4f1ee9506000c01d2010391fca5fa8706000701cc01f197b0afd105000601c6016dd0b8f2df05000501c1013394bcd7d705001401bc0106eddedffd05004c01b7012701001b01b70126ba0113a30241f9b29d83930aaf26a9098615fde689d6b10d98a3d2cdb705ffb38ea39904b2e19bc4bd01ffe6afb6b30199bdb6878550b2bae59b24c5bdd0f515f6beca9307a7bfc3b10783d5978302abf1dd8102a4ca9fff01b3f7b7e774a8fdfb3bfd92cd1ba1cea310ade29508ae80f503f2c28502a3e8fd63da8161a2ff1f97af1cf6cf12dae908c0c705e4c302eaed0192000502840133eb1ced210aaf070019028401139d01040000180204041708131818180e070807010502020201141b000514016f0601070b0731301606080a02010e0f000e0a81010601d30116c5f292b4cf06000601cd0109d4e7e3a8eb06000c01c701039ca2cbe2f906000701c101f7aeadbbaf05000601bb0170b7fdb2a105000501b60134bca0f5a905006001b1012601001b01b10123990111db0243d1d6b79ded0ad126cb09860dc3c4be9fc9069387eddfe704c196ea8ac30286ada4cacd019db4e2dffb52ba8f93e525bda9e68b16beb2d6ed07bfbbc7cf079adbd9fd02b3c99dff02ac89e58101b8c5c59958000503f501c1ecb31bfb82dd10e3b4eb08c9b68b03ffa4fb02aba68366a0ff63e2811ffdd11cf6cf13989708dcb905e4c302f4932f000602c401951ced200ad106001a03f501cc010300001502031206171009141c180c010407011016000514010d0b0920170275032e01031105010e0f000509010107008104000606c70122d9020004000602920116d2ced09889060006028c0109daa1d99ccd06000c028601039e8b9ddeef060007028001f8b9f89fa905000601fa0170f7b6d48705000501f50134d9eeebbf05001401f001078899adf506ae9ef1dd0a000a01e601028fb4fb9f05000501e10101b4ebbcb101a2ecc9f90184b2f4dd018195f4a374a8fdfb54a0b3815299c9ff4a82e7b73de4c7c53ca3e9bb36a498d32c90fc9f2b87a6e138003501b101340ad703001a038201d80111ad0243f7ebf0c89b0ad726d109860dcb95c9db9f0696c3feccb104c3dcc39eb50287c1aa99bb019e8dccc2bd52e8d2dfe325d2bcf1ad16cb8af79b07c3d8fd89079ee4b18b02b4f6e5d902adb38fa701b9add6cf74a8fdfb3de4c7c51c8ae6ab10ecf0cd08cea1ad0481c5bd02accef566dad9649aa7208fd71cf6cf13a38108e1af05e4c302f5e5018b000601d101b31ced200ad706001a038201ac01040000229b020009000601d30116dfab8dfbc306000601cd0109dfdbcf90af06000c01c701039ff3efdae506000701c101f9c5c383a305000601bb0171b6eff5ed05000501b60134f7bce1d505006001b1012601001b01b101229a01119b02449e81a9f2c90add26d709860dd2e6d596f5069a808fb8fb04c6a29cb2a70288d5afe8a9019ee6b6a4ff539796abe125e7cffccf16d7e397c907c7f6b2c307a2ed889902b6a4adb302aedcb9cd01ba95e88574a8fdfb3e87a2d71c9ac9f910f6acaf08d38ccf0483e5ff02adf7e76794b364d2cd20a1dd1cf6cf13adeb08e6a505e4c302f7b701c9fb69e535d11ced200add09cf09b10983038101e701a5694d372321150f0b0705030113118d010401b500170101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block8 (.nil))
      16 1746 0x2020605010103181814040414181707060a0213000703f90116197a100202020201130517031202031011000509010107008104000703da011201dd01099599aeb7c906000c01d701038788ba92c306000701d101ead1efd7f505000601cb016ad3e1a7fb05000501c60131e2e992d305001401c10106d5f6e6d105000503e5014c01b701280a8b03001a048c01f10115bd024094b1c584ff0a8b2685098615b1bb9781d50ceabd8de7b305eacaa997dd04a3bf84cd9101f8ee8ddd9f0195a8bbb7f94e9ba59da723c6cb8da915aaad87ff078e8f82d506eba18caf02a3e0aee5029cd2a29b01af86cfa35d0005048c01acefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55ed19b1eab8b1cf6cf1299ed0c8c950688cf02e18101d3e769e532b71ced210a8b3b001a048c01b80103000003040101151b010229011c0e0a0c06040201121800063f010b02020203061019012c1a020e0a0e080311000603f401180202010102010101010e05052d0314161e1801141500120eda0112028401099ad3a4abab06000c01fe010388f18c8eb906000701f801ebddbabbef05000601f2016b939ac9e105000501ed013280b788e905001401e80106d9f2e5c305000503d5010a01de010503d5010501d90101abca94a705000503d5017dcf8e9b7ac7a0e574a8fdfb4ff894d74dfee6a914000503d501cfcaf33998dc8d07003501b7013101001b01b7012a870115850240bac6feafad0a91268b098615be97d4e58f0cf28e99a38905ee86ba84a704a684dde18301fa8293ac8d019681a59abb4ec9e8e9a523dbde98cb15b785a8ad0792acb88f06efa9e3bd02a58df6bf029dfbccc101afeee0d95e000503d901cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5f89c11ebd911cf6cf12a4d70c8c95068c9d02e2d301d4e569e532d51ced210a913b001902a2011583010300006f040109131403011701180c0222020f07011219000a03d501c50200030012028801099ea4c8a39706000c028201038a8c988bdd06000701fc01ecbac1d3eb05000601f6016bbdc0e0a505000501f101329495d7cd05001401ec0106dcc5ba8f05000503d5010a01e2010507ab010501dd0101ac8df28305000607ab0180d9c77af7d1b907000507ab0197dbf34e9dcb8d4a82e7b73ae6dcff39afa68136a498d317003501b701320a9503001a03aa01c40114e30240d3fff9f6a10a95268f098615c6d5a8d28b0cf799cbcaed05f0aec5a28304a7ddeec3cf01fae4ecb6810196bcc186e74ee8eb9bf923e9eaf5b715bfc093a1079595b18b06f284f2f102a681d0fb029eecbe8501b0b496fd5d000501f301e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5faf851ec9951cf6cf12abf30c8c95068ed102e3df01d5b969e532e91ced210a953b001a03aa01e2010400000a0a11050119040c061a180e0a190e14000903d00129a3020004001201dd0109a08d9a9f8d06000c01d701038ad9de8aaf06000701d101ece9859fe905000601cb016bd2d3ebc705000501c601329e84feff05001401c10106ddeee4b505000503d6014c01b7012801001b01b70129a20114d70240e0dcb7d9db0a972691098615caf492c8c90cf9dfa4dedf05f1c2caf0f104a8cab6f4f501fb9698fafb0196da8efcfd4ef8acb5a323f0f1a3ed15c3ddc8db0796c9edc906f3b2bacb02a6bbbe99029fa4f6e701b0d6f28f74a8fdfb3af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995fc1e71ecf971cf6cf12afc10c8c95068feb02e4a501d5e369e532f31ced210a97019e001a049201d101040000110401130911010618162e040c0d1300061401040603041b16020b1b20220e02010e0f0005120119010513261c062c04080c050c0d000f03db0128e3020004001202990109a3debe96f906000c029301038bf4ea87d3060007028d01edc68cb7e50500060287016bfcfa828b05000502820132b1e3cde305001401fd0106e0c1b98106ae9ef1dd0a000a01f301028fb4fb9f05000501ee0101acf3becd01a2ecc9f97ecb8ac97bc09ab774a8fdfb50c786dd4ecbe2a34a82e7b73b89b89139d194ef36a498d32a9983c332003501c4013301001b01c40128e2010405010619051b0702170f0601020e0540fa95b3a0cf0a9b2695098615d3b1e6b5c50cfeead786c305f3ead68ecd04aaa3c7d7c101fbf8f284ef019795aae9a94f97aee7f723fefe80d915cc98b3cf0799b2e6c506f68dc9ff02a7af98d502a095e8ab01b19ca8b374a8fdfb3b89b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55fe7ab1edb9b1cf6cf12b6dd0c8c9506929f02e5b101d6b769e533871ced210a9b09cf09b10983038101e701a5694d372321150f0b070503011314b1010401c800110101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,1,true⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block9 (.nil))
      19 2196 0x30a302000801d70102d581ebb2b08301cccdf3d1b6b54499fbf0bce741cbccc0aec515eec495ba9715aaaab180e90d8f8fa6bcc105fb9e9d8fef04afdab7beeb01feb4df85a50198d2ec9ce34ffad188fd24ac8dc9f315e7a1dfc507a2b5f597078bdfc5e902a2ff8ab962000501d80101aecc9fef05000513de0199b5a51aba8ccb0fefd4ad0890c4b703e3dd9d029be48f60dfb95ecc851d001b01f8012601001c01f801a2010200000000308b02000b001201f80108f88f8ef8e906000c01f20102fdafdaa8a306000701ec01e4e9b6989505000601e6016881aff3db05000501e10130c4f49cb305001401dc0106c0e1c1f105000503aa010a01d2010503aa010501cd0101a6c6d9fd05000503aa0179f882b976fbd2c774a8fdfb0c003d01b7012e01001b01b701308a011887023ec8e9e8cddf09eb25e5098614edcdf899f50cc1e1fba99305d889cfa9fd0495f5feb8b101f2d8c58dff0191cedcd5994ca392888722d5e5a6c914e6d6b0df06f7c7baf506d5c8918f029cc2db850295cb95fb01aadb9d834dccb08d38f3df8119eee5af0fc2bce907f796c903d8fc990294eef15ecc855ca4fb1dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971c932109eb019e001902bf01188502000511e6011202c4010988bcf0d48f06000c02be010382e9d09c8506000702b801e88c96c48305000602b20169bfdbd98d05000502ad01319dddfef505001402a80106ccd5bec705000505e0010a029e010505e0010502990101a8f7bfdb05000605e001d795bf78d5adc174a8fdfb4edab0cb4ce4eeb51300050aba01dbf0b738a7eac90700050aba019d8795289cb9eb0700050aba019e909919cca4e718de9df318d6a2bd1891898d17a1e5ff0fdef08f0fade2f10ee6fb8b0b9f999d0afc8fe30ac9c5d1089fb4d10885d8af07e0ccd53b002901b7014109fd03001a038901fd0116bf023fbbaa94cce909fd25f709861593e3b1c4a30cd8d59ddc9505e2be81efdb049dc789f48701f694d5fac90193d999fcdf4daedcec8123959ec8af158cdf91e907849fdba306e1e296b902a0cbb2930299c794ed01ad93d1a54edab0cb39dbf0b71a9e90990fdef08f0885d8af03dfdddf0298e9c75ff9935dcded1e80fd1cf6cf1280cb0897c506809902dd9701d1c169e531f11ced2109fd019d001a059001be010303000901ea0102dff7d4fefb9b01d394cccc96dd46b1c499b29f43d8ba9ddfed16c893b4cacf1681e288c8b10dc4f285f9c92c000601ca0104c1d0d7a8c30286c7cacccd019dc4c6adfb52c2b185e525c18ad48b16c0d398ed07c09bddcf07a8e8b5b102aca7ef8130000501eb0101b497f5e774a8fdfb3c87fccd1ba6c4a310b0dc9508a1889b03f39c8502a0a59363ec81608cb127001b0287012601001c028701e901010000181702130202012c1c0510180312000c08ed011201f401098aa5c2d08506000c01ee010383b7969ad706000701e801e8bada908105000601e20169d4eee4af05000501dd0131a7cda6a705001401d80106cdfee8ed05000504da010a01ce010504da010501c90101a999aec905000504da017beffb9578edc5eb08003d01b7012d09ff03001a058601d50116ad023fc886d2b0a309ff25f909861598829bbae10cdb9af6f08705e3d287bec9049eb3d2a5ad01f6c682bfc30193f6e7f2f54dbe9e85ab239ca4f6e51590fcc7a30785d497e106e38fde9302a1859fb10299ffcdcf01adb6acb74eea949939e7b9bd1aa3b1b30fe284850887a6e503e0bdf50299a1ed608cb15de0cf1e86ff1cf6cf1284990899970681b302dddd01d1eb69e531fb1ced2109ff019d001a059701aa010300001a040700057b01030105111816061616020c0805140000001d0103020115061845030c120303090110220007740142010301240804032c1008020e080e0804011200064801650a01031b19491003050c0604030e000604e701130100051e01130401141c14040e060418020a060403161100051801180203010102010101151704301816160203120006049f01040f1d1616020c24020c020b0c0000000011001407bd011202b101098df6e6c7f106000c02ab010384d2a297fb06000702a501e997e1a7fd050006029f0169ff94faf3050005029a0131bbabf58b05001402950106d0d1bdb90500050498010a028b01050498010502860101a9dd8ca501a2ecc9f97ca1c6c1799df6bf74a8fdfb4f89dbb54d9385cb4a82e7b739fecbc938c9d9b736a498d329b5eceb28b4d29526e2ffa91aadf3e719dbd79918ed8e8d18d6a2bd4a003101c8013801001b01c8012c8701110512020c020d0102090601030d1008080112053fe1bfcdf7970a8325fd098615a0bfefa7dd0ce0a6a997eb05e5fa92dca504a08ce387f901f7a8dbc9b70194b283dfa14ddda0b7ff23aab1d3d11599b7b2970788bd90dd06e5eaedc702a1f8f9ed029af0bf9301adfbe2db74a8fdfb39fecbc91aadf3e70fe8abf1088ac3d103e1fea1029a92b960b2ed5e86931e93831cf6cf128bb5089cbb0683e702dee901d2bf69e5328f1ced210a8301af0019029201168301030000190103130302185a190203160218020a010c12190005140140020202012408070c21192f01010e0f000b03a0012b97020004001201e2010993b0dcbbd306000c01dc010386baf493f106000701d601eaa3ac8bf705000601d0016abece9cd905000501cb0131d8f9eba105001401c60106d4cdbcab06ae9ef1dd0a000a01bc01028fb4fb9f05004201b7012901001b01b7012b960115cf024087d587a1c50a892683098615ad9cad8b970ce7f7b4d3c105e9b6a3c8ef04a2d2bc9beb01f8bce198a501958aedc1e34e8be483fd23bfc4def315a68fd2c5078cdac69706e9f3c4d502a3a6c1c7029c99e9b901aee3f49174a8fdfb3aa1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75ebeb91ea5891cf6cf12969f0c8c950687b502e0bb01d3bd69e532ad1ced210a8909cf09b10983038101e701a5694d372321150f0b070503011315cb010401bb00130101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1953,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0x11b30200050601ab0100051d01a10217060b5a0115041b0d0104040c05119f02030000119b18000506019501000506019301000506018f02010000118502640d07101d0219230c1904080a010101100511831c00051e01fd0100051e01f30201051402051602018f103403030c0510f11300052301ef0100050601e50100051d01d5020120300807020b13180414020c0510d30203000010cb1800052001c5020f0101071804142d02011817010d02080101121500051e01b90201000010b702050504042b101a0717011804090a0101100502000010b102012100430101000100
      (by decide) ⟨976, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block11 (.nil))
      36 290 0x13c10200051e01ad021301151b040214150718080f010d090312000501bd011301000501bd0113890210012e061c181c0e0204040908010201100513851700051d01ed021d0601041410081118040116041701041104120512eb1800052301d50100053e01cb02040c08041412050f21012a0603010f030102120512c91800051b01c50201010101190a07030460301404041617100512c31600052901c10100050601bb0100053b01b902100905100418180b0a010101300409040701120512b50203000012a90202010d0b3103110103021924010308011005020000129736000506018d0201000012850700052101eb021d1004120f2402191404030f03020101100511e90203000011e91c00050601d30201000011cf02010900450101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block12 (.nil))
      36 410 0x1695020919180f18041c012401050501010e0516910203000016850215030627040113011b01301101070e0516832e00056601f902020303010f23145e161e1811070110000501830115f30202010401010710317006022e14070e0515f10227082c09111a01030a0902010c0504000015b12900050601a70201000015a30202081305041301041417151c030b070201011205159f020300001589021002061e0c04040414180f0404190d050601120515853b00053101eb0206030132721606100c0d0316020f000601a10114e7026e06041206180f090c0c182501040601100514e31700051f01cf0100051f01bd021109090f102015010129080d0a020e0514b90203000014af0201000014a302060201181006027c0e0501100404042b0101120514a102182b030218150315110a050c010501011005149f020500001495020d060627040514151214110214030e0514936500053701ef0205131b012a06180104160b0205050e0502000013e30201000013db020f011c0e160c1826050401020f040301100513d90203000013d702013a00450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block13 (.nil))
      36 311 0x19e70202020618111f54180c1c0c080c040207100519e50208081a040c0404121b020130020c03060101120519e302050000193300050190011995021e181c0f011c1301091003010c051991020300001985021a02061307181816010116010f05050c02050501140519830203000018eb3800050601cb0100050601bb01000506019b02010000188d0201090d3415021702131805010c05188b020e023a12171f04140409070202010e0518870205000017d93100050601cb0100050601b50100050601af0201000017a1020401021811270e1901180d0401070e05179b1a00051b018d020f05041701070c4a0318020d03050101100517890203000017850201000016f10205010c3467161c1a0c0604010c0516ef0203000016d302160219301503040f051818010c0516d102034c00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block14 (.nil))
      36 3520 0xb8126fb098601dff2afaaf5b34ad0e58ea79147e2f3e4a6a317f6a6cc8ce117abd680d09f0eadb0e0ee872c000701ce01e4baf5cfad0296b286f5c301a784b7acf557bfa38bab16000501ce0117eeacbda307fa8ee9e107e1a6f39f02beb5dbcf02b6d4b7b101bf86d0c91e000819cb011cf99fcd04000919cb0191a98b0295bca369eecf63aa83218e811cf6cf13eee70983e905e4c30381a31f000601ce01851ced250b8106001901ce011fdb020005039901ed02000b8f2789098601e28f8fdeb2fd4bafdaca90ff48be97f4b08d1894dda6e5af17c9ade68dd10ebfd1cabce92e000701cb01eac5ee94a30299948f94ed01a8d8efbfdb58aec6cc8516000601cb018cd9898d08849dd8af07eb969ad102c1cad8a102b9dfc4df01c0f9cec71d000501cb01a8c4ed1d9e888311c59eb508fbb5950496caa502b8f79d6af5a168a7df21b88f1cf6cf14888926000701cb01858d02000601cb01cb1ced250b8f06001a01cb01ec01000603990193278d098601e2e0bdc8c4c94bcae9edc1c348d8a29dc599189db689ecb317d1ebb9facd0ec4ed9fc1852a000701ce01eca4b595d70299f9a3e6f901a995c8d7af58ceac95b116000601ce0195aefa9908878fd3b307edff93cd02c2beb2dd02bad0b6a301c1bf84eb1d000501ce01bfd6f91da8cab711cbc6a1099bb0ff0f000501ce01b9e7e96b9bdd68cda321c4931cf6cf148fa512000801ce019901000601ce01df1ced250b9306001a01ce01cd010100001ebf02000b95278f098601e38994bdcdaf4bd8b1bf99e548e5a7b28fdf18a1e2bbaff517d68aa3f18b0ec7bb8a839334000701cb01ed93d8d6b1029aabee8fff01a9b3f5a39958de9efa8716000601cb0199d9f2df0888c8d0f507efb3d08b02c2f89ffb02bb88ef8501c1e1dffd1d000501cb01cb9fff1dadebd111ceda97099d84c90f000501cb01baa08f6baefb68e08521ca951cf6cf1492f312000701cb0186df02000601cb01e91ced250b9506001a01cb010704e701992793098601e3dac2a7defb4bf3c0e2caa948ffb1dba4eb18aabb9eb6f917dec7f7de870eccd6df87af2a000701ce01eef29fd7e5029b9182e28b01a9f0cebaed58fe84c3b316000601ce01a2afe3eb088bbacbf907f29cc98702c3ebfab702bbf9e0c901c2a796a1779cf38540e2b28b1db8ae8511d5828309a0abdd31000501ce01bb90db6bd5b76985c921d6991cf6cf149a8f12000701ce0187eb02000501ce0137fd1ced250b9907001901ce011ea102000504e701f702000b9f2799098601e4d4c786f9ad4c9c97d7d38f49a6c19984bd18b7c0b381bf17eba4b5c1c10ed4c09ecdd92e000701ce01f1c08a99f3029ca8e1dd9d01aacbd49eab59addcf1b516000601ce01afb0cdbd088fe5c4bf07f6b9fec102c599c29102bda38aef01c38fa7d71d000501ce01858d9d1dc891d311debde509a5a6bb0f000501ce01bcb9cd6c8f9169bdef21e89f1cf6cf14a4f912000701ce0189bd02000601ce019b1ced250b9f06001a01ce01f6010200001dbf02000ba727a1098601e5f7a2db9cc54cd2b69eb49749dad5ebaed518c8f1f98fc717fc9fdd9bb90edef7c8d69134000701cb01f4fd989cdb029df38b81b501abc586cdd359eda8848d16000601cb01c0dcafd50895c9bac707fc8bf0b902c780f78902bf84edf701c49a949f1d000501cb01b3b1b51ddd96bb11eb8dbd09abf4e30f000501cb01be9ae56cdc896a88f72280a71cf6cf14b3b112000701cb018bd502000601cb01c31ced250ba706001a01cb01be010006039901ab27a5098601e6c8d0c5ae914cedc5c1e4db49f4e094c3e118d1cadc96cb1884ddb188b50ee4939ddaad2a000701ce01f6dbdf9e8f029ed89fd3c101ac81dfe5a75a8d8dcdb916000601ce01c9b2a0e10898bbb5cb07fef4e9b502c7f4d1c502bff5dfbb01c4dfcac31d000501ce01cac3c11de7d8ef11f1b5a909af9bf70f000601ce018bb16d82c56aaebb228cab1cf6cf14bacd11000701ce018ce102000601ce01d71ced250bab06001a01ce01a3010100001d9702000bad27a7098601e6f1a7bab6f74cfb8d93bcfd4a81e5a98ea718d5f78dda8d1888fc9afef30ee6e1889cbb34000701cb01f7cb82dee9029f8ae9fcc701aca08cb1915a9d80b28f16000601cb01cddd99a70899f4b38d0880a9a5f302c8aebee302c0ae989d01c582a5d51d000501cb01d68cc71decfa8911f4c99f09b0efc10f000501cb01bfc3d76d95e36ac19d2292ad1cf6cf14be9b12000701cb018da702000601cb01e11ced250bad06001901cb011d96020006039901b327ad098601e7ebac99d1a94da3e488c5e34aa8f4e6edf918e2fca2a4d31895d8d8e2ad0eeecac7e2e52a000701ce01fa98eda0f702a0a2c8f7d901acfb9294cf5accd8e09116000601ce01dade82f9089e9fabd30884c6dbad02c9dc86bd02c1d7c2c301c5eab78b779cf38541f8e7d91dfcddd711fe858109b5ea9f04f7d3d902c0ecc96dcfbd6af9c322a4b31cf6cf14c98548000701ce018ef902000501ce0138ff1ced250bb307001a01ce01ef010100001ca502000bbf27b9098601e9dfb5d8868d4df591f2d7af4af793e2ad9d18fd86cbb9df18af91d4a9a10efe9dc6efb934000601cb0104ffb4c2a59302a2d286edfd01aeb19ddbcb5bac89bc9517000609cb01f4dfd69d08a6f59cdf088d81c6a102ccb795f102c4aa978f01c7bad9f71d000501cb01be9dfd1e9ca4f31290fcc509bfdfdb0f000501cb01c3bead6ec2f16bea8f22c8bf1cf6cf14ded912000701cb01929d02000601cb01bb1ced250bbf06001901cb011ca4020006039901c927c3098601ebaae8a1b28b4eb8f88b90d94bb8adc9a1fb1992e4c38ba918c4abe5f9d70f8ba2dbb9ff2a000701ce0183e0f3e8d502a4cefabb9b01afc8fcd6dd5bfbc7b3c316000601ce018ab6b0fb08ae9290a9089487f4d702ced8b88702c6c4b2f901c8e8a1d1779cf38542f88b9b1eb6caf512a0e09309c881cd31000501ce01c5d7eb6fa3876cc7f922e6c91cf6cf14f0df12000701ce0194fb02000601ce01ed1ced250bc906001a01ce01e9010005039901df02000bcb27c5098601ebd3bf96baf14ec6bfdce8fb4bc5b2ddecc1199790f4ceeb18c8cacff0950f8df0c5fc8d2e000701cb0184d097a9af02a581c4e4a101afe7a9a2c75c8bba989916000601cb018ee1a9c108afcb8deb0895bcb19502cf92a5a502c6fcebdb01c98afce31d000501cb0183d4a11ebbec8f12a3f48909c9d5970f000501cb01c690916fb6a56cdadb22eccb1cf6cf14f4ad12000701cb0195c102000501cb0139f71ced250bcb07001a01cb01de01000604e701cf27c9098601eca4ed80ccbd4ee1cf8099bf4bdfbd8781cd199fe9d7d5ef18d188a3dd910f938c9b80a92a000701ce0186aedeaae302a5e6d9b6ad01b0a482ba9b5cab9fe1c516000601ce0197b79acd08b2bd88ef0898a5aa9102d085ffe102c7eddd9f01c9d0b3871d000501ce019ae6ad1ec6aec312aa9bf509ccfcab0f000601ce0180dd6fdce16d809f22f8cf1cf6cf14fbc911000701ce0196cd02000601ce018b1ced250bcf06001a01ce010506b2011bbd02000bd127cb098601eccdc3f5d5a34eef96d1f1e14becc29bcc9319a4968999b118d5a78dd3cf0f95da85c2b72f000701ce01879e81ebbd02a699a3dfb301b0c2af86855cbb92c69b16000601ce019be2939308b3f686b10899d9e6cf02d0bfecff02c8a6968101c9f38e991d000501ce01a6afb31ecbcfdd12adafeb09cecff50f000501ce01c7b9836fefff6d938122fed11cf6cf14ff9712000701ce01979302000601ce01951ced250bd106001a01ce01bc010200001ba702000bd527cf098601ed9ef1dfe6ef4f8aa5f5a2a54c86ccc4e19f19aceeeca0b518dde4e1c0cb0f9af5dac6d334000701cb0188fcc8ecf102a6feb8b1bf01b0ff889dd95cdaf88fc716000604e401a4b8849f08b6e881b5089cc2dfcb02d1b3c7bb02c99787c501cab8c4bd779cf38543bdc1bf1ed6929112b3d7d709d1f7890587b7a702c8a9cf7096bb6db8c5238ad51cf6cf1586b348000701cb01989f02000601cb01a91ced250bd506001a01cb01a601000504e4010bdb27d5098601ee98f6bf81a14fb2fceaab8b4caddc82c0f119b9f480eafb18eac19fa4850fa2df9a8cfd2b000701cb018bcab3aeff02a89697acd101b1da8e81975d8ad0bdc916000601cb01e2a0bf8f08bb92f9fb08a0e0958502d2e18f9502cac0b1eb01cba0d5f31d000801cb011ee5f5df04000901cb01b390e90295bca370d09569d691239cdb1cf6cf15919d16000701cb0199f102000501cb013ac71ced250bdb07001901cb011b8501010000000be727e1098601f08cfffdb6855084aad4bcd74cfbfafe809519d3feaa80871983fa9aeaf90fb2b29999d108ded693b1f50590e688b39b02aac5d5a2f501b39099c8935dea8199cd4f000501ce0118fbd0ffeb08c3e8eb8708a99afff902d5bc9ec902cd9386b701ccf0f8df74a8fdfb22000501ce0185bcfb03000901ce01b7d1ed0295bca371c3c96ac2b523c0e71cf6cf15a6f116000701ce019d9502000601ce01831ced250be706001a01ce01c7010100001a8d02000bf327ed098601f28189bbeae950d5d8becea34dca99f9bfb93d96db87ddb319ee88d3959314b29ead9f910b8accece4bf05c7f180d9f902f4f286bba701b4c6a58f8f5ec9b1f5d12fbaddf4f7199581c0c708ccbedc9308b1d5eaed02d897adfd02cfe5db8301cec19bcb779cf38537d1e0ad1fa584970f96a5f507f9b2ab04bc92f10295bca372b6fd6baed923e4f31cf6cf15bcc50c8c9505e4c303a0b901c9fb69e53bbf1ced250bf309cf09b10983038101e701a5694d372321150f0b07050301131a8c010201d100450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_19Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1231,2,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block15 (.nil))
      36 3672 0x9e125db098602cae48aa3d9b501c6bc8695b5d34294828791f13fcfd6f5dac3159ac7d1f3c114d8b3e6c9bf0cdcde97c5a705e4aae7e5a9049ef4dd978d01f6e3cda1e3019488c7fad54bd5cc89b523a0c1f2c514d1c3a5bd0786c0b0c106f0c18cbf029aa1b8ef69000601d201a9add5a94cfdbe8738b9f1e319d4bfad0fb2d99b0888a2c503d59bab0299c3cd5debef5cbee11dace11cf6cf11ce870880c905efad02d5c301ccf5679b30e51c932609e144001901d201329f02000601d201eb25e5098602cdb7899df88701c887b8dee1d142d7e89fcb9b4090f0dccfa115b0a5c9c58b14edcdf899f50ce9e3ac8fed05eaa1c2cd8304a3a18edacf01f8e0c0ef810195a0a6f5e74ca392888723c4d2b4b714e6d6b0df078ddda48b06f7c7baf5029cc2db85029698e1e101aadb9d834dccb08d38f3df8119eee5af0fc2bce907f9b2ab03d8fc990295bca35ecc855cbee11dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971c932609eb01b1001901d20130a302000601d201fd25f7098602d299a0f9fc8101caf5c6fcb0e743d1ecfee5cd41869f95ee9715d7b587a4dd1593e3b1c4a30d819feae2eb05f4f799a1a504ab8acea0f901fca7dde0b70197b1b8a0a14daedcec812485d6c4d1158cdf91e9079ade8ddd07849fdba302a0cbb2930299c794ed01ad93d1a54edab0cb39dbf0b71a9e90990fdef08f0885d8af03dfdddf0298e9c75ff9935dcded1e80fd1cf6cf1280cb0897c506809902dd9701d1c169e531f11ced2609fd01b1001901d2012d9302000506ce0109ff25f9098602d2dd8792b5ab01cb9e9df1b9cd43dfb4d0bdef4193a4aab8dd15dbe1b8e89f1598829bbae10d83edd5a4f905f68ef89cb704abf9f1e1d301fcdaa889bd0197cfe4ec8b4dbe9e85ab248cf3b89b1590fcc7a3079c978b9f0785d497e102a1859fb10299ffcdcf01adb6acb74eea949939e7b9bd1aa3b1b30fe284850887a6e503e0bdf50299a1ed608cb15de0cf1e86ff1cf6cf1284990899970681b302dddd01d1eb69e531fb1ced2609ff01b2001a01d501eb010100002c9d02000a8325fd098602d3e4d3c3a7ff01cbefcbdbcb9943fac3f3eeb341adaed3cde915e4ba9befa315a0bfefa7dd0d8989aaa9953b000701d501add8b8e38701fdbfbcdbc901988cbe83df4fd5e3c581249bad9faf15dd9b92e9079f8986a30788bd90dd02a1f8f9ed029af0bf9301adfbe2db74a8fdfb39fecbc91aadf3e70fe8abf1088ac3d103e1fea1029a92b960b2ed5e86931e93831cf6cf128bb5089cbb0683e702dee901d2bf69e5328f1ced260a8379001901d5012c9c010200002bab02000a892683098602d5b0868cd3fd01cce9d0bae5cb44a39ae8f79941d4be91adbb15f1bfb0b9e915ad9cad8b970d90f2e9efbf3c000701d201b0a6a3a59501fed79bd6db0198e7c3e79d5085bbf38324b183fa8d15ea9bfcbb07a3b3fee9078cdac69702a3a6c1c7029c99e9b901aee3f49139000501d201a1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75ebeb91ea5891cf6cf12969f0c8c950687b502e0bb01d3bd69e532ad1ced260a893b001a01d201aa01000604f9018b2685098602d5f3eca58da701cd92a7afeeb144b0e2bacfbb41e1c3a5f88115f5ebe1fdab15b1bb9781d50d93c0d4b1cd31000701d201b195c6e5ef01ff89e5ffe1019985f0b3875095aed7d924b8a0edd715eec6f58107a4ecfcab078e8f82d502a3e0aee5029cd2a29b01af86cfa339000501d201acefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55ed19b1eab8b1cf6cf1299ed0c8c950688cf02e18101d3e769e532b71ced260a8b3b001901d2012b850200060ef10191268b098602d7bf9eeeb9a501ce8cac8f88e344d9b9afd8a14288d2e3d7d31682f0f6c7f115be97d4e58f0d9baa93f7f731000701d501b3e3b1a7fd0280a1c4faf30199e0f696c550c58785db24cdf7c8b515fbc7ded307a997f4f10792acb88f02a58df6bf029dfbccc101afeee0d939000501d501cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5f89c11ebd911cf6cf12a4d70c8c95068c9d02e2d301d4e569e532d51ced260a913b001901d5012a9b0101000029d702000a95268f098602d8c6eb9fabf901ceddd9f99aaf44f4c8d388e542a2dd8cecdf168bc9d9cef515c6d5a8d28b0da0c5e8fc933c000701d201b5c1f8a9b1028186d9ccff019a9dcfae9950e4eccf8724dcb1afc916849dcfdf07ac89eff5079595b18b02a681d0fb029eecbe8501b0b496fd39000501d201e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5faf851ec9951cf6cf12abf30c8c95068ed102e3df01d5b969e532e91ced260a953b001a01d201d601000604fc01972691098602d98ad1b7e5a301cf86b0eea395458290a4e18742afe2a1b7a5168ff68b92b715caf492c8c90da393d3bea131000701d501b6b19bea8b0281b9a3f685019abbfbfa8350f4dfb3dd24e3cea3931688c8c8a507adc2edb70796c9edc902a6bbbe99029fa4f6e701b0d6f28f74a8fdfb3af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995fc1e71ecf971cf6cf12afc10c8c95068feb02e4a501d5e369e532f31ced260a9779001901d50129b50101000028f502000a9b2695098602da929de8d7f701cfd7ded8b4e1459d9fc891cb42c9eccaccb11698ceee99bb15d3b1e6b5c50da8afa8c2bd3c000701d501b88fe2ebbf02829eb8c891019af8d591d75194c4fd8924f2888aa716919eb9b107b0b4e8bb0799b2e6c502a7af98d502a095e8ab01b19ca8b374a8fdfb3b89b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55fe7ab1edb9b1cf6cf12b6dd0c8c9506929f02e5b101d6b769e533871ced260a9b79001901d50128f40102000027bd02000aa726a1098602dda982fbaff301d1cbe896e9c545eecdb2a39743988bc68bd516b2d997aec715eceae1fcb90db882a7cf913c000701d201bdabb7efdb0284cdf6beb5019caee0d8d351f3f5d98d259db5bfe316aba08cd507b98ad9c707a1edd1b902aa8aa88902a2e8bcf701b2eccb9f39000501d201ceeeb51b8cc9bb10a192bd08a7c79d03efc1ad02a287e5638d8960d7f71effa71cf6cf12ccb108b9ff05e4c302e8d52f000601d201c31ced260aa706001a01d201bc01000604fc01a926a3098602ddece993e99d01d1f4bf8bf2ab45fc9583fbb943a590dad69b16b785c8f28915f189cbf2f70dbad092919f31000701d501be9adbb0b5028580c0e7bb019ccd8da4bd5283e8bde325a4d2b3ad16afcb859b07bac3d78907a3a28df702aac495a702a3a0f5d901b38fa6b139000501d501dab7bb1b91ead510a4a6b308a995d303f0a1c302a2c08b63a0a760ead91f85a91cf6cf12cfff08bbd105e4c302e99b2f000601d501cd1ced260aa906001901d501279f0101000026cb02000aaf26a9098602dfb89bdd959b01d2eec3eb8cdd46a4ebf9849f43cca098b5ed16c48addbccf15fde689d6b10dc2b9d1d7c93c000701d501c0e8c5f2c30286989fe2cd019da89387fb52b3c0ebe525baa98e8b16bccbeeed07beeecfcf07a7bfc3b102abf1dd8102a4ca9fff01b3f7b7e7779cf3853bfd92cd1ba1cea310ade29508ae80f503f2c28502a3e8fd63da8161a2ff1f97af1cf6cf12dae908c0c705e4c302eaed6d000501d50133eb1ced260aaf07001901d50126ca0102000023a702000ad126cb098602e8b8e4fce3e501d8a289b1a2a3488bade5e0e145a9f7f6a993178dfda7b8b116c5f292b4cf0deee4e4bbb73c000701d201cfcca1bebd028cf48f9cb301a1ac89918554c1e09b9b26b594baf51786a5f09307d7b7a5b107bfbbc7cf02b3c99dff02ac89e58101b8c5c59939000501d201c1ecb31bfb82dd10e3b4eb08c9b68b03ffa4fb02aba68366a0ff63e2811ffdd11cf6cf13989708dcb905e4c302f4932f000601d201951ced260ad106001901d20123a601020000000ad726d1098602ea8497c68fe301d99c8e90bcd548b484dae9c745d187b488e5179b82bc82f716d2ced098890df6cea481e139000701d201d29a8c80cb028e8bee97c501a2878ef4c354f1b8c99d26caeb95d31793a6d9e507dbe29df707c3d8fd8902b4f6e5d902adb38fa701b9add6cf779cf3853de4c7c51c8ae6ab10ecf0cd08cea1ad0481c5bd02accef566dad9649aa7208fd71cf6cf13a38108e1af05e4c302f5e56d000601d201b31ced260ad706001a01d201e501000601d201dd26d7098602ebcfca8fbbe101da9692efd78748dcdbcff2ad45f896f1e8b717a887d0cdbd16dfab8dfbc30dfeb7e3c88b31000701d201d4e7f6c2d9028fa3cd92d701a2e294d88155a190f79f26e0c1f0b117a0a7c3b707e08d96bd07c7f6b2c302b6a4adb302aedcb9cd01ba95e88539000501d20187a2d71c9ac9f910f6acaf08d38ccf0483e5ff02adf7e76794b364d2cd20a1dd1cf6cf13adeb08e6a505e4c302f7b72f000601d201d11ced260add06001901d20122a702000601d201e526df098602eddee2f1a18901dbb8eec3fa9f4992fa96d3b546acabc492cf17b9b996dbc516f0a6b5d5bb0e88ef8dd0c331000701d201d8a584c5c10290edf6b6ef01a3dbc787a955e0dc89f726fdb5bed917b1d3a5cf07e5f18cc507cdc8a4bb02b88be2ab02b0be9cd501bba0d4cd779cf3853eb5c6ef1cafcee11182fc8708d9c6a70486e6d702afd8ff67e1ab659dd520b9e51cf6cf13bca308eced05e4c302f9cf6d000501d20135f91ced260ae507001901d20121d702000501d2010af726f1098602f2c0facda58301dea6fce1c9b54a8cfef5ede747a1d9fdb1c517e0c8d4bb971796bbeeffe90ea0abcca3c108ded693b1f504e08ec48beb0294b593a8a501a5ecd8b1e356efe593fd2fbaddf4f717d8d5e2c507f2f1f69707daa0c4e902bc94b9b902b4ba9bc701bdd988ef779cf3853f9dd8a51cdef9cb119fafad08e8888d048dc89d02b3d3d5698eb966c6c720eff71cf6cf13dce108fbcf05e4c302fec501c9fb69e536d31ced260af709cf09b10983038101e701a5694d372321150f0b070503011320b1010101cf00450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1953,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0x11b30200050601ab0100051901a1020e14031d135e07090805119f02030000119b14000506019501000506019301000506018f0201000011850207050502050c0804182e010c071e1801100511831c00052101fd0100052101f302230805150318180711181404080b0501100510f11600052501f10100050601e50100051f01d50212021c050d1f1701240f080508010e0510d30203000010cb1a00051a01c502180b211803013306030705010c0f00051c01b90201000010b702110204121c020c3104051b090f010e0502000010b302011f00430101000100
      (by decide) ⟨976, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block17 (.nil))
      36 286 0x13c10200051e01ad023c0a061418130517010202050d01010112000501b5011301000501b50113890231100a04161a0b07050a030a02010e0513851500051701ed02071b041c1202121e130510090c0512eb1200052301d50100053e01cb020c0b02180c090d020a021818180301080805120512c91800051b01c502051003081118120402151b1305021601100512c31600052901c30100050601bb0100053b01b902091c040d0502120219031818090304010701120512b50203000012a902020104060e1f0418581c14021e09030d1005020000129736000506018d0201000012850700052501eb021c080704011404181817011813080e0301020101140511e90203000011e92000050601d30201000011d102010900450101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block18 (.nil))
      36 410 0x16950208030e0c13011c071d0c180909100005018101169102030000168502041214051918131b082505010c0516831900056a01f902130a18031701230c0b1a0506030f000801830115f3020103162e1603072c021105010c0515f1020c080b01180f09140e261803060207040201120504000015b32d00050601a70201000015a3020b0d0b0120030c0c0117340d020501011005159f02030000158902130b0211031c2d020112042308080e0515853500053101eb0219180c0c0a0702051008120602070f01100502000014e7020b1e0e12210d0a0412050a0b04010e0514e32c00052301cf0100052301bd020e0503041806060a0230240c040507020502120514b90203000014af0201000014a3020b0d220806141a022307060b07030301100514a1021b05181304011204021107180d0a0a0a05011205149f020500001495020e18181204091019170309010a030e0514936900053501ef02260c3903180b07020303070807010e0502000013e30201000013db020c0a0b032f18010a020f07020c010e0513d90203000013d702013800450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block19 (.nil))
      36 494 0x19e7023a0c0c1a08041811070c0a1a07120e0519e502111f0a1e080c09012c04040a0c010e0519e30205000019b102010000199702000c8d2887098601f0928bafdde9508683e59fa34cfdcbe6a2b93bd7efe989cd19d4c3f7b69313f2cff8adef0affd3fca9bf05b6c4acbb8702ebe6eccfd901b393ffc48f5debffe0d12ea6d8a68919cbfff7b908c3fffd9308a9b1c9ed02de87ba8302d5c3bcfd01d284bcb574a8fdfb36a498d31fe9b3e90ee6fb8b07e0ccd504c5f58f028edadd74b1836d99a724b38d1cf6cf15ebbb0c8c9505e4c3038fad01c9fb69e5308b1ced250c8d09cf09b10983038101e701a5694d372321150f0b07050301131996010200001985020f0b020202181826080218041e080403100519830203000018eb029d00050601cb0100050601bb01000506019b02010000188d020c1210061b19040f0401300b0d010e05188b021330081d17010b0a2402080401010e0518870205000017d93300050601cb0100050601b50100050601af0201000017a1020204110107110402010216483018150311081205179b1e00051b018d02030229040d6e16260804030706030501100517890203000017850201000016f302040916020d0a012f01131d020f010502100516ef0203000016d3021e1305020c0b050c19024d010c0516d102035000450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block20 (.nil))
      36 3500 0x1fdd02000b8126fb098601dab7f9fdf1cd48e7fdffa5ef46838281f0dd17abd680d09f16e2ee9bd2e10e80cd99fcf92f000701d501d5c4b3a9d3028fcdd1c1bd01a2fbb0f48b55aeabf3d516000601d501a3f4d9dd07e1a6f39f07c98cafe102beb5dbcf02b6d4b7b101bf86d0c971be918536a498d31cf99fcd29000919dd0191a98b028edadd69eecf63aa83218e811cf6cf13eee70983e905e4c30381a31f000601d501851ced250b8106001901d5011fdc02000501d501ed02000b8f2789098602efd6f8efba8501dccde28fd68349c4cbaff28146dc89b2a8f317c9ade68dd116ffe9b3ffaf0e92b58a889735000701ce01dbbcae82dd0292a789a49301a4cad2afa5569af4a4fb16000601ce01c1c2cff307eb969ad107d2dcf2af02c1cad8a102b9dfc4df01c0f9cec71d000501ce01a8c4ed1d9e888311c59eb5099889eb04e8a1a702b8f79d6af5a168a7df21b88f1cf6cf14888926000701ce01858d02000601ce01cb1ced260b8f06001a01ce01ec010200001ecf02000b93278d098601dd9d9294e0b749df8686f5bd46f5c2adefe717d1ebb9facd17888ccd9eb30e97c0bcaffb34000701d201dd95bee5a9029389e2ae8701a585ee9bd156b9f6d7cf16000601d201c9fdbae707edff93cd07d5bd85b302c2beb2dd02bad0b6a301c1bf84eb1d000501d201bfd6f91da8cab711cbc6a1099bb0ff0f000501d201b9e7e96b9bdd68cda321c4931cf6cf148fa512000801d2019901000601d201df1ced250b9306001a01d201ce01000604eb0195278f098602f19db0fc948701ddc4ea97a5d149eca3b2b79b47829eebd3a117d68aa3f18b178c9e99edf50e9a8695c3ed31000701cb01de828796cf0293bb8ef38101a5a3bc91e756c9b7f0f916000601cb01ce9af0a107efb3d08b07d6ed8ef502c2f89ffb02bb88ef8501c1e1dffd1d000501cb01cb9fff1dadebd111ceda97099d84c90f000501cb01baa08f6baefb68e08521ca951cf6cf1492f312000701cb0186df02000601cb01e91ced260b9506001a01cb01bf01000609cb01992793098601de949a9cb0854a86de89bad7479bd7e79a9517dec7f7de871794c1b38cf90e9f91c7ebd12a000701ce01dfdb97f99b02949de7fcf501a5ded7fe9356e8baa3cd16000601ce01d6d5db9507f29cc98707d9cda1f902c3ebfab702bbf9e0c901c2a796a174a8fdfb40e2b28b1db8ae8511d5828309a0abdd31000501ce01bb90db6bd5b76985c921d6991cf6cf149a8f12000701ce0187eb02000501ce0137fd1ced250b9907001901ce011ea1020005039901f702000b9f2799098601df8ba2a3ffd34aaeb68bfff147c1eda0c4c317eba4b5c1c117a0f698fbbf0ea6e2d3a7a72e000701cb01e2a0f18d8d0295b1edcbe301a6b7c1e0d55796fdefcb16000601cb01e3adfbc307f6b9fec107ddddbebf02c599c29102bda38aef01c38fa7d71d000501cb01858d9d1dc891d311debde509a5a6bb0f000501cb01bcb9cd6c8f9169bdef21e89f1cf6cf14a4f912000701cb0189bd02000601cb019b1ced250b9f06001a01cb01f601000604e701a727a1098601e0aa82ae94bb4ae3abba86e947f4df97d2ab17fc9fdd9bb917b1bccbb9c70eb0f9b7f6ef2a000701ce01e5d392d2a50296f79fdfcb01a7adf9b9ad57d582d4f316000601ce01f4a3d1ab07fc8bf0b907e39de4c702c780f78902bf84edf701c49a949f1d000501ce01b3b1b51ddd96bb11eb8dbd09abf4e30f000501ce01be9ae56cdc896a88f72280a71cf6cf14b3b112000701ce018bd502000601ce01c31ced250ba706001a01ce01bf010100001da502000bab27a5098601e0f9b2b39eef4afde6918aa5488e9893999f1884ddb188b517b9dfe4d8cb0eb684ea9ed334000701ce01e7aca3b4f10297d9f8e9bf01a7e995a5d957f48587c716000501ce0117fcdebc9f07fef4e9b507e5fdf7cb02c7f4d1c502bff5dfbb01c4dfcac31e000501ce01cac3c11de7d8ef11f1b5a909af9bf70f000601ce018bb16d82c56aaebb228cab1cf6cf14bacd11000701ce018ce102000601ce01d71ced250bab06001a01ce01a4010200001d9702000bad27a7098601e1a18ab5e4894b8b83bccc83489af4d0fcd91888fc9afef317bdf1b1a88d0eb8cac3b2c534000701cb01e898ebe69702988ba5aeb901a886e39bef5883c6a0f116000601cb0180fbf1d90880a9a5f307e7ae818d02c8aebee302c0ae989d01c582a5d51d000501cb01d68cc71decfa8911f4c99f09b0efc10f000501cb01bfc3d76d95e36ac19d2292ad1cf6cf14be9b12000701cb018da702000601cb01e11ced250bad06001901cb011d9602000606b301b327ad098601e29892bdb3d74bb2dbbf919d48c18a8aa7871895d8d8e2ad17caa69796d30ec09bceee9b2a000701cb01eadec4fa8902999faafda701a8dfccfeb158b289ecef16000601cb018dd492870884c6dbad07ebbe9dd302c9dc86bd02c1d7c2c301c5eab78b74a8fdfb41f8e7d91dfcddd711fe858109b5ea9f31000501cb01c0ecc96dcfbd6af9c322a4b31cf6cf14c98512000701cb018ef902000501cb0138ff1ced250bb307001a01cb01ef01000601cb01bf27b9098601e486a2ccd2f34c828bc49bd1498db4fcfbe318af91d4a9a117e38fe2f3df0ecfbde5e5c72a000709d201efe9f7a1ed029bc7b69b8301aa91a0c3b5598f9184eb16000609d201a784d2e3088d81c6a107f3ded6df02ccb795f102c4aa978f01c7bad9f774a8fdfb42be9dfd1e9ca4f31290fcc509bfdfdb31000501cd01c3bead6ec2f16bea8f22c8bf1cf6cf14ded912000701cd01929d02000601cd01bb1ced250bbf06001901cd011ca501010000000bc927c3098601e5ccdad9acf54cc49e9de4a749cd83b1ed8547e7b7a683fb18c4abe5f9d717f7e7e281a90edc9aa3c98106d8babedbaf3e000801d001be94f3e504000c01d001e4a7c7b304000601d0019487f4d704000601d001ced8b88704000701d001b8988303000901d001a0e09309c881cd07000501d001c5d7eb6fa3876cc7f922e6c91cf6cf14f0df12000701d00194fb02000601d001ed1ced250bc906001a01d001e9010005039d01df02000bcb27c5098601e5f4b2dbf28f4cd1bbc9a68549d9dfefd0bf47f3ec8bf2c118c8cacff09517fbf9aed0eb0ededffcdcf306d9cec4aa9d3a000701cd019defc1b8df05000c01cd01ebadf5e904000601cd0195bcb19504000601cd01cf92a5a504000601cd018fd0fdd904000901cd01a3f48909c9d59707000501cd01c690916fb6a56cdadb22eccb1cf6cf14f4ad12000701cd0195c102000501cd0139f71ced250bcb07001a01cd01de01000606b501cf27c9098601e6c3e2e0fcc34cebf6a0a9c149f398eb97b3488cd5d7cfcd18d188a3dd9118849cc7efef0ee3ebaf84d706dbf6cfc7f936000701d0019ed29ac2d305000b01d00128f9bad2d505000601d00198a5aa9104000701d00185ffe103000701d00182c98503000901d001aa9bf509ccfcab07000601d00180dd6fdce16d809f22f8cf1cf6cf14fbc911000701d00196cd02000601d0018b1ced250bcf06001a01d0010506b3011bbd02000bd127cb098601e6ebbae3c1dd4cf993cbeb9f49fff5a8faed48998abdbe9318d5a78dd3cf1888ae94bfb10ee6b18898c906dd8ad596e73b000801ca0183c787cd04000c01ca0180c1818b04000601ca0199d9e6cf04000601ca01d0bfecff04000701ca019baedb03000901ca01adafeb09cecff507000501ca01c7b9836fefff6d938122fed11cf6cf14ff9712000701ca01979302000601ca01951ced250bd106001a01ca01bc01000501ca01a702000bd527cf098601e7baeae8cc914d93cea2eedb4a99aea4c1e118dde4e1c0cb1890d1addeb50eebbcbac0ad2e000601ca0103fda9cba2e3029fe6a091c1018af488f29b48e1afa9c5298ecdddf713ec81a2cd089cc2dfcb06ced5e0ef02d1b3c7bb028fb4fb9f0190ccfa874a82e7b725ea85d712b3d7d709d1f78904f7d3d902c8a9cf7096bb6db8c5238ad51cf6cf1586b361000701ce01989f02000601ce01a91ced240bd506001a01ce01a6010200001b8702000bdb27d5098601e8b1f2f09bdf4dbba6a5b3f54abfc3ddec8f18eac19fa485189d8693ccfb0ef38dc5fc8334000601cb0104fbd9ecd48102a0faa5e0af01adafe3b9e95ae8a1e7b717000601cb01e2a0bf8f08a0e095850886ffdbfb02d2e18f9502cac0b1eb01cba0d5f31d000801cb011ee5f5df04000901cb01b390e9028edadd70d09569d691239cdb1cf6cf15919d16000701cb0199f102000501cb013ac71ced250bdb07001901cb011b860200050399010be727e1098601eaa082ffbafb4e8ad6aabea94b8beed0c0eb1983fa9aeaf918b5efdfaa870f82afdcf3af08c3b4c5ef8b0580e59efbe502a3a2b0fe8b01aee1b6feed5bc5a8ffb348000501ce0118fbd0ffeb08a99afff9088fa0958702d5bc9ec902cd9386b701ccf0f8df1e000901ce0185bcfb03000901ce01b7d1ed028edadd71c3c96ac2b523c0e71cf6cf15a6f116000701ce019d9502000601ce01831ced250be706001a01ce01c7010100001a8d02000bf327ed098601ec8e938eda974eda86afc8dd4bd899c395c73bd7efe989cd199db396b1ed13f2cff8adef0ae883d2dec105b6c4acbb8702ebe6eccfd901b0938ac3f15ca2b097af2ea6d8a689199581c0c708b1d5eaed0897c0ce9302d897adfd02cfe5db8301cec19bcb74a8fdfb36a498d31fa584970ee6fb8b07e0ccd504bc92f1028edadd72b6fd6baed923e4f31cf6cf15bcc50c8c9505e4c303a0b901c9fb69e53bbf1ced250bf309cf09b10983038101e701a5694d372321150f0b07050301131a8c010201d100450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1231,1,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block21 (.nil))
      36 3680 0x9e125db098602c2dc9dff87cb01c1d0f8b2d1ad40c5d2e69b8f3e899bb3dcbd14d8b3e6c9bf1497eea9f9c10cb585bdc5d905d2a5b39fd70491d794c1f301f0e1e6b59d0190bad786ab4bd5cc89b522b2c5bebb14d1c3a5bd06f0c18cbf06db86b6c1029aa1b8ef0293b0fa9101a9add5a94cfdbe8738b9f1e319d4bfad0fb2d99b07ef8ebb03d59bab0292d5b35debef5bc7911dace11cf6cf11ce870880c905efad02d5c301ccf5679b30e51c932609e101b3001901d50132a10101000030a5020009eb25e5098602c5a6fbbef2f901c397b0bfabaf4187e5bfe3e53ec8e9e8cddf14edcdf899f514acc6a9878b0cc1e1fba99305d889cfa9fd0495f5feb8b101f2d8c58dff0191cedcd5994ca392888722d5e5a6c914e6d6b0df06f7c7baf506e1f6e68b029cc2db850295cb95fb01aadb9d8371be918538f3df8119eee5af0fc2bce907f796c903d8fc990294eef15ecc855ca4fb1dcaeb1cf6cf11e08d0888e305f5af02d8a101cec769e531971c932609eb01bc001901d50130a4010200002d95020009fd25f7098602c9faa3e580ff01c5fcc8d69a9941feedc7b3b33fbbaa94cce91593e3b1c4a314d1e4dad2dd0cd8d59ddc9505e2be81efdb049dc789f48701f694d5fac90193d999fcdf4daedcec8123959ec8af158cdf91e907849fdba306eea7bbdd02a0cbb2930299c794ed01ad93d1a57c000501d501dbf0b71a9e90990fdef08f0885d8af03dfdddf0298e9c75ff9935dcded1e80fd1cf6cf1280cb0897c506809902dd9701d1c169e531f11ced2609fd3b001901d5012d94010200002ced020009ff25f9098602cabcb6bec9d501c6a4a0d8dfb3428c8af2f5913fc886d2b0a31598829bbae114d5f6a7a29f0cdb9af6f0873c000701d2019eb3d2a5ad01f6c682bfc30193f6e7f2f54dbe9e85ab239ca4f6e51590fcc7a30785d497e106efd7c59f02a1859fb10299ffcdcf01adb6acb771be918539e7b9bd1aa3b1b30fe284850887a6e503e0bdf50299a1ed608cb15de0cf1e86ff1cf6cf1284990899970681b302dddd01d1eb69e531fb1ced2609ff79001a01d201ec01000606ce018325fd098602cbc0dbf1db8101c6f3d0dde9e742a6c5c9f8cd3fe1bfcdf79715a0bfefa7dd14de99c0c1a30ce0a6a997eb31000701d201a08ce387f901f7a8dbc9b70194b283dfa14ddda0b7ff23aab1d3d11599b7b2970788bd90dd06f2b7d8a302a1f8f9ed029af0bf9301adfbe2db74a8fdfb39fecbc91aadf3e70fe8abf1088ac3d103e1fea1029a92b960b2ed5e86931e93831cf6cf128bb5089cbb0683e702dee901d2bf69e5328f1ced260a8379001901d2012c9d02000609f501892683098602cd8793feb58301c7ead8e5b9b542ce9dccbde74087d587a1c515ad9cad8b9714eacea6afe90ce7f7b4d3c131000701d501a2d2bc9beb01f8bce198a501958aedc1e34e8be483fd23bfc4def315a68fd2c5078cdac69706f6c7f4e902a3a6c1c7029c99e9b901aee3f49139000501d501a1a6db1abdd7b50ff1e7d308a9aa8d03e49ee302a2c5d560ecc75ebeb91ea5891cf6cf12969f0c8c950687b502e0bb01d3bd69e532ad1ced260a893b001a01d501ab010100002b8702000a8b2685098602cdc9a6d7fdd901c892b0e7fecf42dbbaf7ffc54094b1c584ff15b1bb9781d514eedff2ffab0ceabd8de7b33b000701d501a3bf84cd9101f8ee8ddd9f0195a8bbb7f94e9ba59da723c6cb8da915aaad87ff078e8f82d506f7f7feab02a3e0aee5029cd2a29b01af86cfa339000501d501acefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf60ffe55ed19b1eab8b1cf6cf1299ed0c8c950688cf02e18101d3e769e532b71ced260a8b3b001901d5012b86010200002a9d02000a91268b098602cf8fdee4d7db01c989b8efce9d438392fac4df40bac6feafad15be97d4e58f14fb94d8edf10cf28e99a3893c000701d201a684dde18301fa8293ac8d019681a59abb4ec9e8e9a523dbde98cb15b785a8ad0792acb88f06fc889af102a58df6bf029dfbccc101afeee0d939000501d201cfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd61b9bf5f89c11ebd911cf6cf12a4d70c8c95068c9d02e2d301d4e569e532d51ced260a913b001901d2012a9c02000603a70195268f098602d0948497e98701c9d8e8f4d8d1439dcdd1c89b40d3fff9f6a115c6d5a8d28b1583b7f28cf50cf799cbcaed31000701d501a7ddeec3cf01fae4ecb6810196bcc186e74ee8eb9bf923e9eaf5b715bfc093a1079595b18b06fee8adf502a681d0fb029eecbe8501b0b496fd39000501d501e6dcff1add9ed11084df9708b39fc903e8dfe702a59ff161dffb5faf851ec9951cf6cf12abf30c8c95068ed102e3df01d5b969e532e91ced260a953b001a01d501d70101000029b702000a972691098602d0d696f1b1dd01ca80c0f79deb43aaeafd89f940e0dcb7d9db15caf492c8c91587c9bedcb70cf9dfa4dedf3b000701d201a8cab6f4f501fb9698fafb0196da8efcfd4ef8acb5a323f0f1a3ed15c3ddc8db0796c9edc9078098b7b702a6bbbe99029fa4f6e701b0d6f28f74a8fdfb3af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb61f3995fc1e71ecf971cf6cf12afc10c8c95068feb02e4a501d5e369e532f31ced260a9779001901d20129b602000604f9019b2695098602d1dabca4c38901cacff0fca89f43c5a5d48db540fa95b3a0cf15d3b1e6b5c5158fecd7fbbb0cfeead786c331000701d201aaa3c7d7c101fbf8f284ef019795aae9a94f97aee7f723fefe80d915cc98b3cf0799b2e6c50782f8cabb02a7af98d502a095e8ab01b19ca8b339000501d20189b8911aed829f108e9af908b89aa703eb80a902a6ccff6299d55fe7ab1edb9b1cf6cf12b6dd0c8c9506929f02e5b101d6b769e533871ced260a9b3b001901d20128f502000604f901a726a1098602d4e7acbdf78d01ccbe818bc7bb4494d5d997e941c6c0a5f5ab15eceae1fcb915a8d6a3d8c70d8e8cedfdef31000701d501afaef9ffa501fea0fda2cb0198c6feaead4ff4b5fff324a9a4979d15e5c8f4ab07a1edd1b9078b9983c702aa8aa88902a2e8bcf701b2eccb9f39000501d501ceeeb51b8cc9bb10a192bd08a7c79d03efc1ad02a287e5638d8960d7f71effa71cf6cf12ccb108b9ff05e4c302e8d52f000601d501c31ced260aa706001a01d501bd0101000027a102000aa926a3098602d5a9bf97bfe301cce5d98e8cd544a1f384d9c741d39ce3d8e515f189cbf2f715ace7f0a8890d90d2c791e13b000701d201b09bc2b0cb01fed2a9e7c50198e4cca4c35083f7999d24b0aac5d315e9e6a9e507a3a28df7078cc98d8902aac495a702a3a0f5d901b38fa6b139000501d201dab7bb1b91ead510a4a6b308a995d303f0a1c302a2c08b63a0a760ead91f85a91cf6cf12cfff08bbd105e4c302e99b2f000601d201cd1ced260aa906001901d20127a002000608a301af26a9098602d6eff7a499e501cddce195dca344c9cb879ee141f9b29d839315fde689d6b115b99cd696cf0d98a3d2cdb731000701d201b2e19bc4bd01ffe6afb6b30199bdb6878550b2bae59b24c5bdd0f515f6beca9307a7bfc3b10790d9a9cf02abf1dd8102a4ca9fff01b3f7b7e774a8fdfb3bfd92cd1ba1cea310ade29508ae80f503f2c28502a3e8fd63da8161a2ff1f97af1cf6cf12dae908c0c705e4c302eaed6d000501d20133eb1ced260aaf07001901d20126cb02000508a3010ad126cb098602dfd4b596ed9b01d2ffb9c0f4dd46aabdeafc9f43d1d6b79ded16c5f292b4cf15ffc7ecdeb10dc3c4be9fc932000701d501c196ea8ac30286ada4cacd019db4e2dffb52ba8f93e525bda9e68b16beb2d6ed07bfbbc7cf07a88acbb102b3c99dff02ac89e58101b8c5c59939000501d501c1ecb31bfb82dd10e3b4eb08c9b68b03ffa4fb02aba68366a0ff63e2811ffdd11cf6cf13989708dcb905e4c302f4932f000601d501951ced260ad106001901d50123a70101000022e702000ad726d1098602e19aeda3c79d01d3f6c1c8c4ab46d295edc1b943f7ebf0c89b16d2ced09889168bfcd2ccf70dcb95c9db9f3c000701d501c3dcc39eb50287c1aa99bb019e8dccc2bd52e8d2dfe325d2bcf1ad16cb8af79b07c3d8fd8907ac9ae7f702b4f6e5d902adb38fa701b9add6cf74a8fdfb3de4c7c51c8ae6ab10ecf0cd08cea1ad0481c5bd02accef566dad9649aa7208fd71cf6cf13a38108e1af05e4c302f5e56d000601d501b31ced260ad706001a01d501e60102000022a902000add26d7098602e2e1a5b0a19f01d4edc9d093f946f9edf086d3449e81a9f2c916dfab8dfbc31698b1b8bbbd0dd2e6d596f53b000701d501c6a29cb2a70288d5afe8a9019ee6b6a4ff539796abe125e7cffccf16d7e397c907c7f6b2c307b0ab84bd02b6a4adb302aedcb9cd01ba95e88539000501d50187a2d71c9ac9f910f6acaf08d38ccf0483e5ff02adf7e76794b364d2cd20a1dd1cf6cf13adeb08e6a505e4c302f7b72f000601d501d11ced260add06001901d50122a80102000021d902000ae526df098602e4e9f096c3f701d68ca9daa8e147aee39e8dcb44d0f3a180b116f0a6b5d5bb16a8f7eaf9c50ddcfdb9e6bd3c000701d201c9d4bdf7bf028a9ae1fc91019fdcedfdd753d59b91892683e9b6a716e8d8edb107cdc8a4bb07b5ebaac502b88be2ab02b0be9cd501bba0d4cd74a8fdfb3eb5c6ef1cafcee11182fc8708d9c6a70486e6d702afd8ff67e1ab659dd520b9e51cf6cf13bca308eced05e4c302f9cf6d000501d20135f91ced260ae507001901d20121d801020000000af726f1098602e9bd98bcd1fd01d8f1c1f197cb48a5eba5dd9945c3b3ccffbb1796bbeeffe916ce969cc5970df3f0dc99bf08c3b4c5ef8b04d1a5c9b395028dd6f2e8db01a1e7aba59d54e0e5f5832ea6d8a689178ee1cebb07daa0c4e907c29c809702bc94b9b902b4ba9bc701bdd988ef74a8fdfb3f9dd8a51cdef9cb119fafad09849ef304e8a1a702b3d3d5698eb966c6c720eff71cf6cf13dce108fbcf05e4c302fec501c9fb69e536d31ced260af709cf09b10983038101e701a5694d372321150f0b070503011320b1010101d600450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1975,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2458 0x11af02000fbb2bb3098608f6cbb584a706c5f384e18302fceebcac8d01e4c2a49abb77d9c9e9a536b4ad98cb20d2cea8ad0af0efb88f0abbc2e3bd3b000601c501bec0f6bf04000601c501bfae8e9b59a6caf308000d01c5018f92b903000901c50194b9bf5a8bbd2ec0bb1cf0cd13f78709a6bf12000a01c5019d01000601c501bb01001a01c501ae01020000151501051813056f091814090c080e14000714f50111a502000fc32bbb098608fb9ad0accf06c9a4cbfecb02feb3c5b9c501e5b8c3a2c37897c1db9d36d0c0e3d320e3c0bbe50af6c093f70ac0f7f1f53b000601ac01c0a7fba704000701ac019190a359d4e5bb07000d01ac0193ac9103000a01ac0186a75a8bbd2ed8c31cf0cd1481af09aba711000a01ac01d501000601ac01c301001a01ac01a4010006048a01c92bc1098608fed684eaed06cbe9e1b4e102ffc7aca3cf01e6919ac8c978c5fbd0d736e5cfbbf920f0968aaf0afadcd8e50ac4ffdcdf36000601af01c1d59ef504000601af01c0dbb1e959f7b9b108000d01af0196bfb303000a01af01bff55a8bbd2eeac91cf0cd14898d09aef511000901af016cff02000601af01c901001a01af019d01000505b6019902000fcd2bc509860980fdd2bf8106cdc2c583c50380a9f0eaab01e6ccaa8ccd78e4f7c9d336f3d9a1bd20f8cf948b0afdc586d90ac7daa3fb3a000601af01c2c8e1a904000701af018cf2ed5a8ec6d507000d01af0198cc9f03000a01af01e6a95a8bbd2ef6cd1cf0cd148ea109b1a911000a01af019b01000601af01cd01001a01af019801020000119702000fcf2bc70986098291b9a98b06ceaef6eaf70380db938dd901e6e9f1eecf78f4b5c69136fade949f20fcebd8f90afef99dd30ac987c7c940000701ac0182c2c3028efcc2bd01c1a5d3af5a9a8da711000501ac01d191d703000501ac0199d2d503c2b9b107000501ac0195f9c35a8bbd2efccf1cf0cd1490eb09b2c312000a01ac01a901000601ac01cf01001a01ac0196010006048701d32bcb09860984b986fd9f06d087dab9db0381bdd7d4b501e7a581b2d37993b1bf8d3788e7f9e32185a4e2d50b81e1cbc70acbe28ee536000601ac01c3f684f7028f93cfe101c1d794b35ab19acb12000501ac01d39ec303000501ac019bdfc103c2dfe507000601ac019ff75a8bbd2f88d31cf0cd1495ff09b4f711000a01ac01c501000601ac01d301001a01ac0191010006048101db2bd30986098988a2a5c706d3b9a1d7a3038382e0e1ed01e89ba0badb79d1a9b18537a4fbc4eb219696f68d0b87b2a7af0ad1979d9d36000601af01c5dd89df02909e9fb901c2ba96bb5adfb59312000501af01dfebcb03000501af019ff99903c4c69d07000501af0196ecdf5a8bbd2fa0db1cf0cd14a0a709b9df12000901af016dfd02000601af01db01001a01af018701010000118102000fe12bd90986098cc3d6e3e506d5feb78db9038496c7cbf701e8f3f7e0e179ffe3a6bf37ba8a9d9121a2ecc4d70b8bceec9d0ad59f888740000601a601c78aadad0291869b9b01c384b8815b82898912000501a601e9a5b103000501a601a38cbb03c5f38707000501a60197a6ad5a8bbd2fb2e11cf0cd14a88509bdad12000a01a601a730811ce7200fe108001901a6011180020005059f010feb2be3098606da9cb092b303868cf2fcdd01ea87decaeb7acd9994f537dda2dafb21b7fb9cfd0b92d3deff0adc81ba8d31000701a601ab93af0292b3bee901c4809acb5bbbeaa311000501a601f985db0ee3f18108a8acc903c8938d0f000601a60186af5a8bbd2fd0eb1cf0cd14b4f709c3af11000a01a601ed01000601a601eb01001a01a601f501000601a601ed2be5098606db88e1f9e50386be95a08b01eaa5a6aced7adcd791b337e4a7cddd21bc97e1eb0b9487f5f90addaedddb30000601a601c9e4f4c90292d692df01c498fb8d5bc7b0f53698f3d918fc98fd11eaffc708a9b2ff22000a01a60199c95a8bbd2fd6ed1cf0cd14b7c109c4c911000901a6016efb02000601a601ed01001a01a601f301000503f3010ff72bef098606dfa6dafedf0388b4c0d0f101ebb98d96f77baa8cffe93887c08bc721d1a6ba910b9b8ce8db0ae4918fe131000601ad01cc85dacb029483b6ad01c594ddd75c81928f12000501ad018bf9a711f69fe508aed38d0b000901ad0198f9cb5a8bbd2ff4f71cf0cd14c4b309cacb12000501ad018701c9d16fc130811ce71f0ff70d001a01ad01e7010103000607b80110d9020010852bfd098606e59db7d2bd038b8db0c8b301ed8883c5857c96bee79b38b8e2aef521eeee9c930ba4fa89b10aedce898335000601a001cf9a83810295f681e701c6c281a55cd280cd12000501a001a280951286808f08b680870b000a01a00180815a8bbd309f851cf98314d6b909d38105e3a902d0e917000601a0018f1ce71f108506001a01a001d80102000000108f2c870986038d83dbf99901ee9beaaf8f7ce3f4d5d138dbfaecdf2283fcf4b90babfefc930af4b0bb8931000601a001d1bae9830297a3a5b501c7bde3ef5d8be1e712000501a001b1e0bf1291a0ad08bba0950b000901a0019ae0835a8bbd30bd8f1d8b8914e3ab09d98305e3a902d2bb18000601a001ad1ce71e108f06001a01a001cd010100000010952c8d0986038e97c2e3a301eef4c1d5957d92aecb8b38f189c5852290d2c3830bb09bc1810af8b8a5f3310006019d01d2e88cd102988ba19701c88885b50e0009019d01bb9aa5129880bf08beb3b70b0009019d019b99d15a8bbd30cf951d95f314eb8909dcd105e3a902d3b9180006019d01bf1ce71e109506001a019d01c70101000010bb020010a12c99098601f0a5f0a1a17defa2b5ff399ba6f5d122a9fde0970bb8d4cadd0b80c7fbc72e0007019701c2d3ed0299db98db01c99cc8c10d0009019701ce8df112a5c0e308c4d9fb0b000a0197018ced5a8bbd30f3a11dabc714fac509e3ed110005019701b5010006019701e31ce71d10a106001a019701ba010005019701b9020010a32c9b09867dfee0b2bd39a2abe8b322ae9aa5850bba88e1d70b81f59f95220006019701d5fcb5870299fdecd101c9b5a9830e0009019701d1a19312a7e0e908c5e0b10b000a019701a0875a8bbd30f9a31daf9514fd8f09e58705e3a902d5df170006019701e91ce71c10a306001a019701b80102000010b5020010a72c9f09867e9ddcabb939b0b5cdf722b6d3aee10bbcf18fcb0b84cfe6b106acf5c7b703d6eff7bb029ac394bd01c9e6ea877490e5d13698f3d919d7c7d712aca0f508c7ed9d04f6d0ab028ea2b7019cc6bb5a8bbd3185a71db6b11582a309e7bb05e3a902d6b301c9d169cf30f51ce71c10a709cd09b10983038101e701a5694d372321150f0b070503011310b4010200000107008101a0003d0101000100
      (by decide) ⟨987, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_19Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block23 (.nil))
      26 2062 0x50b030528322d0f060704020c0000000d02041840200612050a09010c1d000a1484010ecb2ac309861ef0b29dcfdf12c3b7dec9b908b5f6b6cff70696bd9fc39302e7a7bceffd01d7caf1a9cb70f6bbae9533aa9afddb1ee690989d0aa285b2df09efdb99ad43000601c901a59eb38f04000701c901c3f1ab549fd78307000801c9011084edd504000e01c901868f5a8bbd2befcb1cf0cd12e6d708e38f11000f01c901220ecb03001a01c901cf01010000010701480a0c01220e1801010c1200070bb10112c902000ecf2ac7098612c8c289b5e508b89e84a48b0698968391f702e88a81b6d901d88680edcf7195b7a79133b8a4e39f1eeec9a1f90aa4ede0d309f2b5e0c941000701b20191f5c303000601b201b4f5b2af54b6e4a708001a01b201acc35a8bbd2bfbcf1cf0cd12ebeb08e5c311001101b201cf01001a01b201c8010006078301d12ac9098612cb879eebfb08b9b1eb8e95069982b4f9a902e8bba3da8701d8a3c8cfd171a4f5a3cf33bfa9d6811ef2e5e6e70aa6a1f7cd09f3e384973c000601b201a6cbd6dd04000701b2018e92f154c2aaf907001a01b201bfdd5a8bbd2c81d11cf0cd12eeb508e6dd11001101b201d101001a01b201c50100050bb1010ed52acd098612d091c9d8a708bbd9b8e2a9069adb98c88d02e99de8a0e301d8ded893d571c3f19ccb33cdb3bbc51efb9ef0c30aa98aa5c109f6bdcbb33d000701b501bf999103000701b501bfd3f554d9b89d07001a01b501e6915a8bbd2c8dd51cf0cd12f3c908e99111001101b501d501001a01b501bf01000505d101bd02000ed72acf098612d2d6df8ebd08bced9fccb3069bc7caafbf02e9cf8ac49101d8fc9ff5d771d3af998933d4b8aea71effbbb5b10aaabebcbb09f7eaef8140000601b501a7f8faab04000601b501b5d8b4b754e4feef08000d01b501defe9f03000901b5018cf9ab5a8bbd2c93d71cf0cd12f69308eaab12001101b501d701001a01b501bc01000501b501ad02000ee12ad9098612dfb0ca9dab08c2d0a1dee5069fe5c3b4b902ebc5b5f4f701da9086dfe172a0e587bf33f7d0ec911f94ca8dd70ab1c3af9d09fecda18740000601b501aa99e0ad04000601b501b6d49781559ee08908000d01b501dff1bb03000901b5018dd9ad5a8bbd2cb1e11cf0cd13838508f0ad12001101b501e101001a01b501ac01020000129b02000eed2ae5098612eecfcae2af08c9c78adba106a4efeea0e502eded83c98b01dbc1b5abed72fdd8f2b334a1ee9cdd1fadf5aaeb0ab9fcb8f90a86dcf6db46000601b201acf4a7c904000601b201b7e8da8d55e487f508000d01b201e697ff03000901b2018eccc95a8bbd2cd5ed1cf0cd1392c108f7c912001101b201ed01001a01b2019a01000504ae010ef32aeb098612f69f8b84f108cd82bf99bf06a7b583d6fb02ef80eab39501dc9a8cd1f373ac92e7ed34b6fcf5831fbacaf9b50abe98fde70a8ae4e1c53d000601b501aea1cb9704000701b501b2fbd35686dbeb07000d01b501e9aba103000a01b50186975a8bbd2ce7f31cf0cd139a9f08fb9711001101b501f301001a01b5019101010000128902000ef92af1098612fdeecba7b308d0bdf3d7dd06a9fa998d9102f094d19d9f01dcf2e3f7f973daccdda734cc8bcda91fc7a0c7ff0ac2b5c2d50a8eecccaf46000601c701afceeee504000601c701b8fd9d9956a9afe108000d01c701ecbec303000901c7018fbfe55a8bbd2cf9f91cf0cd13a1fd08fee512001001c7010ef902001901c7011288010200001305022a1806050b49080a11000707850111ef02000f8b2b8309861394dd8c8ef908daf09192b706b1c9d9afd302f3d085dbbd01defce9ea8b74e5fabdd5358bb7d69b1feda1b3dd0acf8b919f0a9b848ced41000601b201b3d6d9cf04000701b201dc81eb5791abc307000d01b201f5f8a903000a01b201eccf5a8bbd2db08b1cf0cd13b9970989cf11000a01b201cf01000601b2018b01001a01b201ee01000505cb010f8d2b8509861397a2a1c58f08dc83f7fcc106b2b68b978502f481a7feeb01df9ab1cc8d74f5b8ba933592bcc8fd1ff1bdf8cb0ad0bfa8990a9cb1b0bb3d000601b201b490bae904000601b201baf4e2ad579cf29508000d01b201f6fedf03000901b20190ffe95a8bbd2db68d1cf0cd13bbe1098ae912000901b20169db02000601b2018d01001a01b201eb01000601b2019d2b95098613abcbccf6bf08e5a2aecd9106b99999d29502f78bba99db01e186efdc9d75f1a89e8335cae3df8d2093a29fbb0adbe0dfe90aa79bcdab3c000601b201b7dec4b904000701b201bae6bd57f9a7a507000c01b20107ffb28f04000a01b20199b95a8bbd2de69d1cf0cd13d0b10994b911000a01b201cb01000601b2019d01001a01b201d501010000000f9f2b97098613ae90e2acd508e6b695b79b06ba85cbb9c702f7bcdcbd8901e1a4b7be9f7680e69ac135d1e8d1ef2097bee4a90add94f6e30aa8c8f0f943000601b501b898a5d304000601b501bcd3c6ff5884edf708000d01b50180b8c503000901b50192acd35a8bbd2dec9f1cf0cd13d2fb0995d312000901b5016ad902000601b5019f01001a01b501d30101000011b702000fb52bad098613ca89ce80c708f39080c68906c3adefaaed02fbdad5c28301e3e9ccf4b577ab8ff3eb369f9ec0a520c5f8d9e30aecd2f3a10ab7baf8d306acf5c7b703bd93d2f1028efcc2bd01bee3ecd55983f6fd3698f3d918d191d70ee3f181088bff9703c2b9b1028ea2b70193fff15a8bbd2eaeb51cf0cd13efa909a2f105e3a902d08701c9d16bf330811ce7210fb509cd09b10983038101e701a5694d372321150f0b070503011311b6010201b800310101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1733,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block24 (.nil))
      33 2441 0x14d502000dc529bd09861cd4dbf083f111999dc39bf707e8c7cd8cd905dddf96b3fd02cdc2c4aef301c88ea982c568e98399db2fd2d2f4b51ccb9892d309c3ddb0f1099581c7c308faa4ea9f038780c2c102fe8ca3b501a7c9aee56ad1cca936caf2e363000501b8019df8cf03000d01b80181ffc15a8bbd28dcc51cf0cd11b9f90b8dcd05e8d302d08701cb8b1b000801b801c501001a01b801d401000604ae01cd29c509861ce5d3d497d911a3b298f4cf07ed96e8b58105e190ddd1c502cf87cdbcab01c984c88acd69a6fb8bd32feee6bfbd1cdc8aa68b09c9ae8cd9099ab6d5fb08ffca93b70388e7c7a902ffee86bd01a8acb0ed6b90cdd136eb939b5e000501bb01a6f8e703000d01bb0182cca95a8bbd28f4cd1cf0cd11c4a10b949505ec8b15000501bb018301000801bb01cd01001a01bb01c10101000014b502000dd329cb09861cf2adbfa6c711ab81d9979107f0d29cf39f05e3d5f387db02d09bb4a6b501c9dd9fb0d369d5b5818d3083f597e31ce8dff4d509cdcad1c7099ebec0e50983c692a9038a94eaf7038197b0e301a8f6d2b36bbfeecf3783abc568000501bb01add8f903000e01bb0185f75a8bbd2986d31cf0cd11cbff0b998b05eed502d08701ccdd1a000801bb01d301001a01bb01b40102000014a702000dd929d109861cff87aab5b511b2d199b9d307f48dd1b1bd05e69b88bdf102d1af9b90bf01cab5f6d6d96a83eef6c7309983f0891cf5b5c39f09d1e796b509a2c6abcf0987c2919b038bc28ec50382c0db8901a9c0f3f96bef8fcd379bc3ef68000501b801b4b98b03000e01b801bfc55a8bbd2998d91cf0cd11d3dd0b9e8105f19f02d08701cdb71a000801b801d901001a01b801a601000508d7010ddf29d709861d8be195c4a311baa0d9dc9507f7c985efdb05e8e09df48702d2c381fac901cb8ecdfcdf6ab2a8ec8130ae92c8af1d828b91e909d683dba309a6ce96b9098bbe908d038cefb2930383ea85af01aa8b95bf6c9eb0cb37b3dc995f000501bc01bb999d03000d01bc0183f9935a8bbd29aadf1cf0cd11dbbb0ba2f705f3e902d08701ce911b000801bc01df01001901bc0114990101000001070081000df129e909861db1eed6f0ed11d18f9ac3db0881fba3aab505f0afde96c902d5feb6b8e701cd98d3eef16bbdd6ccaf30edbed1a11da88bfdc709e2d9a9ed09b2e5d6f70997b28ce30390f79cfd0387e684a101abe9fa916dac93c537fca5976a000501b801cfb9d303000e01b801a5fd5a8bbd29e0f11cf0cd11f2d50bb1d911000801b8019f01000801b801f101001a01b801f301000601b801f729ef09861dbec8c1ffdb11d8dedae69d0885b6d7e8d305f2f4f3ccdf02d7929da2f101cdf1ab94f76bec90c1e93182cda9c71db4e1cc9109e6f5eedb09b6edc1e1099bae8bd50392a4c0cb03898faec701acb49bd76ddbb4c33894bdc15e000501b801d699e503000d01b80185dfcb5a8bbd29f2f71cf0cd11fab30bb6cf12000701b801d0f902000801b801f701001a01b801e701000601b801fb29f309861dc784b489cf11dde985d2c90887dea5bce705f4cdd79bc302d7f4e1e9cd01ceacbad8fb6c8b8cbae53190d78f8b1dbd9ad5ed09e9de9ccf09b9c888fd099e80e0a103939882ff038a80a08b01ace5dcdb6dfaf59738a4cddd5e000501b801dad9f103000e01b80185ff5a8bbd29fefb1cf0cd11ffc70bb9f311000801b801b501000801b801fb01001a01b801df0100050aea010dfd29f509861dcba2ad8ec911e0ae9b88df0888f28ca6f105f5ba8982f502d8a6848cfb01ceca82bafd6c9acab7a33197dc81ed1dc1b79adb09eb92b3c909baf5accb099faa8ac70393d1e499038ab8d8ed01acfebd9d6e8ad5c138acd5eb5f000501bb01dcf9f703000d01bb018699995a8bbd2a84fd1cf0cd1282910bbbc512000701bb01d1d302000701bb010dfd02001a01bb01db0101000013c502000e892a8109861de4d683aca511efcd9bcde3088fe8f5a3ad05fac4b3efa102dacdd1e18f01cffbb187896cf7bea29731c1f9b2b91ddae2b7ef09f3cbbda509c385829f4c000601b80196acabb504000601b801ae9380a96ca680e108000901b801eaba9b03000e01b8018cb55a8bbd2aa9891cf0cd1291cd0bc5b111000701b801d38702000801b8018901001a01b801c401020000000e932a8b09861df9ebe0c58711fca786dcd10895cbf7b5df05fee2acf49b02dcc3fd91f501d18f97f1936dc4f490cd31e591f0a31deff1909509fad0b08709c9e7b4a549000601d30198cd91b704000601d301af8ee2f36cf2fcdb080009038e01f5dab903000d01d30187ecb75a8bbd2ac7931cf0cd129ebf0bcdcb12000701d301d49d02000801d3019301001a01d301b10101000004010228080210086f0108171916020110160007038c01139b02000e9f2a9709861e939fb6e2e3128bc687a1d5089cc2e0b29b0683ecd7e0c702deebcae68901d2c0c6bd9f6ea1e7fbc1328fafa0ef1e899cada90a8389b9e309d1f789f947000601bb019ba7d8d304000601bb01b0a3a5ff6dcfab8708000801bb0110839add04000d01bb0188dfd35a8bbd2aeb9f1cf0cd12adfb0bd7b712000701bb01d5010009038c019f01001a01bb019a01020000138d02000ea72a9f09861ea4979af6cb1295dadcfaad08a191fbdac306879e9efe8f02e0b0d3f3c101d3b6e5c5a76edfdfedb932abc2ebf71e9a8ec0e10a88da95cb09d7ac98b14c000601d1019d8eddbb04000601d101b186a8876e8cf407000a01d101dda2f903000d01d10189acbb5a8bbd2b83a71cf0cd12b8a30bddff12000701d101d6c902000801d101a701001901d101138c010200001a0a1206080c4b0118050f0301010e15000701e10112f102000eb72aaf09861ec686e39e9b12aa8488abdd08aab0b2ab93068e81adb99f02e3bae68eb101d5a3a3d5b76fdbcfd1a932e3ea82871ebbf2e7d10a93fbcd9b09e296b5a147000601e001a0dce78b04000601e001b2ccac9753ac94cf08000901e001eeeee903000d01e0018ac68b5a8bbd2bb3b71cf0cd12ccf308d78b12001101e001b701001a01e001f0010200000c040335120204132c090e0505010e00000012212b18021b12020a1101010c24000a01bf010ec52abd09861ee3d8b2c0f112bbe89ea6f708b2bb8291d90693f88a8cfd02e693d685f301d6f29a83c570c881b8db33958ca5b51ed9bac9d30a9de8edf109ebd3aec306acf5c7b703a3f18fc1028efcc2bd01b3f9cfe553fd838d3698f3d918d191d70ffea19b07defe9f03c2b9b1028ea2b7018bccc15a8bbd2bddc51cf0cd12def908dfc105e3a902d08701c9d169cf30811ce7220ec509cd09b10983038101e701a5694d372321150f0b070503011312d9010101b500390101000100
      (by decide) ⟨866, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block25 (.nil))
      25 2226 0x1c010b25080b041916100602020d000d01db01d328cb09861ae3b0fce9c71088b6fe8c910bbcf0b5bfc307a6dee7ee9f05adbcffaedb03e9d091eac102b7caa2cfb501baf9aeafd361f6b6e28d2cc1bbe6e31adabdbdd508f3bf94c708c7ecd9e508aef0ffa902eda49df702e4faffe301d696ccd563cfd9cf66000501d501ccafc303001101d501b8f75a8bbd2685d308000701d501b08b02000f01d501240cd303001a01d5019101010000050b081038120c1213050c020a010e14000b03ac01d528cd09861ae7cef5eec1108afc93c2a70bbed8d78ae507a7f2ced8a905aea9b1968d02b7fbc4f2e301bb96f691d56285f4decb2cc8c0d9c51adeda82c308f4f3abc108c999fdb308b09aa9cf02edddff9102e5b3b8c501d6b8bbc363dfb9f93698f3d91ed19ae568001001bd0179cc915a8bbd268bd509000701bd01b1dd02001101bd01d501001901bd01178b02000506bf010cdb28d309861af4a8e0fdaf1092cbd3e4e90bc491bbeccb07abae8396c705b0eec6cca302b98fabdced01bbefcdb7db62b4aed4852cddcfb1eb1aebafd18d08f98ff0af08cda1e89d08b496a8c102ef8ba2df02e6dce2eb58000601ef018edaf703001901ef0185df5a8bbd269ddb08000701ef01b6d302001101ef01db01001a01ef01f7010100000105010101120101030118050b7e1a1803130201140000000b01090f09181814041205011d0c0701102e000a10b4010ce528dd09861b89bebe9691109fa5bef3d70bcd9ae3e4f507b19185a8f905b58cbfd19d02bb85d78dd301bd83b4a1e56381e4c2bb2d80e7efd51b80bea9b3098094e39108d4849aa308bae4fbff02f1ac88e102e8f6fed558000501d60164ddbcc904001801d6017ae5e15a8bbd26bbe509000701d601beed02001101d601e501001a01d601d7010100001a08150401151b17250c021105010e1400070edf01169b02000cf928f109861bb3e9f8c7d510b8d99591b30bdfadb3d5c907bcd789cddd05bdc8b1db9102bef2adef9f01bfab81f5f9649cd09fa72dc798eba91baadbd9ff098e9ec8d508e1c8feaf08c882a2fb02f5edd4e502edabb6a95c000501bd0165faffed04001901bd01a5e55a8bbd26f7f908000701bd01cfa102001101bd01f901001a01bd019a0100050be2010cff28f709861bc0c3e3d6c310c0a8d5b3f50be4e698b7af07c092be8bfb05c08dc791a702c08694d9a901c083d99bff64cb8a94e12ddca7c3cf1bb7b1a8c90992bb8dc308e5d0e99908cbfea1ed02f79af8b302eed4e0cf58000601bd01aaa0eb03001801bd017cdfb35a8bbd2789ff09000701bd01d49702001001bd010cff02001901bd01168902000607b2018328fb09861bc8ffd5e0b710c5b380a0a10be8b6dbcdf307c2ba8be08f05c1e6aae08b02c0e8d9a08501c0bee8e08364ea868ddd2deab1a9931bbfeab2a50995a3bbb708e8abb0b508ced0f6b902f88ebae702efc5d29357000601c001c9e1bf03001901c00185e75a8bbd27968308000701c001d7bb02001101c0018301001a01c001fd0101000015f902000d8528fd09861bcd9dcee5b110c7f895d6b70bea9efd999507c3cdf2ca9905c2d2dcc7bd02c199fbc3b301c0dcb0c28564f9c48a9b2df1b69bf51bc486f7930996d7d2b108e9d8d48308cffaa0df02f8c89c8102effe8af501a2cadb8b66d9c1e93698f3d96e000501c001e3f18103000c01c0017d99815a8bbd279c8509000701c001d98d02001101c0018501001a01c001f801000501c001b702000d9d299509861c8084fba0e910e6b696e0bf0c808290a0ad07d1bbc4c39105cce7b2a09502c5e996ebdb01c3bf8dda9d66b3abe0832ec5f0fd8d1bf6ddb1bb09a7c9e5e908f9f7ffab08dfea9ca702fdfdaab902f5a3b48d01a3daa4bd6896c5e136c8e1bf68000501ba01f0f7d703000c01ba017effb95a8bbd27e49d09000701ba01ece502000f01ba01230d9d03001a01ba01b60102000015ad02000da1299909861c88c0edaadd10ebc0c1cceb07d3e39297a505cec095eef902c6cbdbb2b701c3fa9d9ea166d2a7d8ff2ed3fae2d11bff96bb9709aab293dd08fcd2c6c708e2bcf0f302fef0eced02f694a5d101a48be5c168b686b536d9a1eb68000501bb01f5b7e303000d01bb01a5ed5a8bbd27f0a108000701bb01f08902001101bb01a101001a01bb01ac0102000001070081000da3299b09861c8cdee6afd710ee85d7838107d4f6f981af05cfacc7d6ab02c6fcfdd5e501c497e580a366e1e5d5bd2edaffd5b31c83b3808509abe6aad708fdffea9508e3e69b9902ffaace8702f6ccdeb301a4a4c68368c5e6df36e1c28118d191d70ef7d7e971000c01b7017fb9875a8bbd27f6a309000701b801f1db02001101b801a301001a01b801a701000504ab010dad29a509861ca1f4c3c8b910fadfc291ef07dad9fb93e105d3cac0dba502c8f3a986cb01c5abcbeaad67af9bc3f32efe98939d1c98c1d8ab09b2eb9db90984e29c9b08eab4eed70381cbb48902f8e6fa9d01a5a0a8cd6994c8b1378ae2ef5f000501bb0182f88703000d01bb018099895a8bbd2894ad1cf0cd11a9fb0af9f505e3a915000501bb01d101000801bb01ad01001901bb01158d0101000014f102000db929b109861cbba899e6951189fec2d6f307e1d0e4909d05d8d4ebc7d102cb9af6dadf01c6dcfab6b9688c8faee72fa8b5c3e91cb1ecf5bf09bba4a795098cf1f1ef08f2acecbb0384a5fba502fbb9cee901a6b4ebd969f38aad37bca3f369000501b80190b8ab03000e01b8018ca55a8bbd28b8b91cf0cd11aabd0b83e105e3bf14000501b801d701000801b801b901001a01b801f001020000000dbb29b309861cbfc692eb8f118cc3d88d8907e2e4cafaa705d9c19daf8302cbcc98fe8d01c6fac298bb689bcdaba52fafbab6cb1cb689baad09bcd8be8f098e9f95bd08f3d696e10384dfdcbf02fbf287cb01a6cdcc9b6a82ead737c4c48918d191d70f92d8b107defe9f03c2b9b1028ea2b701819fbf5a8bbd28bebb1cf0cd11ad870b85b305e4ad02d08701c9f569cf30811ce7220dbb09cd09b10983038101e701a5694d372321150f0b070503011314eb010101bb00310101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block26 (.nil))
      25 2454 0x1021719060c5a1210151b0203160e00080b9901199d020004000601d30119cf98f0bc990fafc290a48f0afdaf9df59d06fea9d8edc1058febb08c8503d4bab4d1df24000601af01029989b997b906000601a9017fe1b1a1f705000501a4013bcfca98af050057019f010b0cf1018d01001a038c019c010cd3024cedcad1b4cb0c8d2885098602aa8df2f9eb01b2eedec98d5dd8bddd932acb90b5fd19c6d6d3cb08c29cf1990898bbfbbb02ddbed3e902d5c3bcfd01d1d8e5bf45000901ed01e2e4db03000901ed01c4fc8d03000501ed0198e96d99a724b38d1cf0cd15ebbb0e000701ed018fad02000901ed011d0c8d03001a038601ce010005068e010601f20119d7d4e2c68d0fb4ccbb90bb0b80ffe18be10780d1a6c1d50591c493dae903d5d5a0aecb02aaf0b7c0c70299e6ad82ad30000601c20101808bced2c306000501bc013be3a4d9db05001401b70108839d8bc3050005068e010a01ad01028efcc2bd05000501a80101cdb982a701a2cadb8b019695c0b10f003d0199012c01001b019901198b010cc7024d86fea7d2a70c912889098601b3a9ee8d915df7b9d68f2ad99a9bc119cf8fdda708c5859f8d089b96c2d702deb2969d02d6b4aec101d29e8dab40000901ef0190b2e303000901ef01c6bc9103000501ef01bf9d6dbdb324bf911cf0cd15f2d70e000701ef0190b102000b0388019101001a038801c50103000003020315031806771201042606020a0d10160007058b0118f3020004000601d90119e4aecdd4fb0fbc9bfbb2fd0b86b8c5edc707848cdafff3059489a990ff03d7bdc1f9ed02ac849eaad1029af1dae2db30000601a9010180cafadbb506000501a3013c80ecbbdd050014019e010887998ab50500430199010b058a019701001a02f201f2010cbd024dad8be8fef10c97288f098601b482c5b3975ea5f3cbc92aeea8f3e719dbe5abf108c9a1e3fb089f9eadc102dfdfb9eb02d7ddd8e701d386898d3f000901d9019fe59503000901d901c8dc97028ea2b774f8eb6df3c524d1971cf0cd15fdc116000701d90191f702000901d9011c0c9703001901d9010cb901040000000c9f2897098619f5a6b1e8e30fc6b0d18bd50b8dd9cc9acf0788dbf6a89b0597baf0aec703d9f399b3c502adc9a7b889029cabc2b8c301b4f8e4bb9f01819fb5bccd5ee3ebbdc13ca8a1beb52b8abcbeef19ecd7bfa908cef2bfe308a4d3bbf9088cbeb3cd06acf5c7b702e1c6bed302d9bfbbef01d490d8e501800009029801b4a802000a08db01cbdc9f030005029801c5d36ebbdd24e99f1cf0cd168bf90e000702980193ff020009029801280c9f03001a029801d1010cab020d03011a161001010213180304020e050ca3020400000a0e02020218040e062d030410041605150112000000191305123203190e03010c06030a0e40000a0ceb010ca3289b098619fde2a3f2d70fcbbafbf8810b91aa8fb193078b83c3fcaf059993d3fdab03db8e8590b102aeabebfee5029d88b6a3b701b5b3f3ffa30181c9d2ed995f82e7b6bd3cbbfbffe12b98c6a4b319f590c98508d1daedd708a7ae8395088f91889902e2ba818702dab0adb301d4d680d174000901d301bec9f903000901d301cd9ca3028ea2b775ec876edfe924f5a31cf0cd16939516000701d301958302000901d301270ca303001a01d301c10101030008088601ab28a309861a8eda8886bf0fd5cfd1d0d90b98cb95de9b078fd2dfa4d7059cc59b9af303ddc3dcca8902aff0f58c9d029ec29df99f01b6aa9387ab01829e8dceb15fc0dfa8b52bb4d9efbb1a8682dcbd08d7abc9bf08ace391cd0894b6b1b102e4a185ef02dc9290bb01d5e0d0a96e000901cc01d38d9103000901cc01d09cab03000501cc01b8ef6fa881258dab1cf0cd16a1cd0e000701cc01978b02000901cc01260cab03001a01cc01a101010000189302000caf28a709861a9795fa90b30fdad9fcbd850b9c9bd8f4df0791faacf8eb059e9dfee9d703dedec8a6f502b0d3b9d2f9029f9f91e49301b6e5a2cbaf5fdfdba1b12bc2e3d4ff1a8ebbe69908da93f7b308afbdd8e908978985fd02e594c8a302dd8381ff01d6a5f89572000801de011fddaedd04000901de01d1dcaf028ea2b776dfa36fcc8d2599af1cf0cd16a8e916000701de01988f02000901de01250caf03001901de0118920102000023011507142d01021e11140302010e15000907e00117df02000cbd28b509861ab4e7c9b3890fecbe92b89f0ba8f5c483cd079a84fcdfb105a494dbbdb503e2fcc1abef02b3aca9cabb01b8b498f9bd60cc8d88e32bf485f8ad1aac83c89b08e481988908b8fad28b08a0aaae8702e8a8f0d902e08e8fad01d898c3cf67000801c6012081a4a704000901c601d6fcbd028ea2b777e5d970cab725c3bd1cf0cd16c28b16000701c6019bdd02000b01c601bd01001a01c601de01000501c601d102000cc128b909861abda3bbbcfd0ff1c8bda4cb0bacc6879a91079caccab3c505a5edbf8c9903e497ad88db02b48eee919701b8efa8bdc160eb8981df2c828fddf11ab4bcd1f708e6e9c5fd08bbd599a708a2fd82d302e99cb38d02e0ff80f101d8ddebbb7490e569000604cd01fb8fad03000801c60104d8bcc104000501c6018c8d70eec325cfc11cf0cd16c9a70e000701c3019ce102000b04cd01c101001a01c301d00102000017bb02000cc728bf09861ac9fda6cbeb0ff997fdc78d0bb1feebfbf7079fe7fef1e305a8b2d4c2af03e5ffced3fd02b5a2d4fba101b9c7ffe3c76199c2f7992c979eb6971ac192a0c108eb868aeb08bfdd849108a6f981c502eac9d6db02e2a8ab9701d4cbb3c162f197d370000501c401afabf703001101c401c5db54d59325e1c716d4910b000801c401a701000b01c401c701001a01c401ba0102000001070081000cc928c109861ace9b9fd0e50ffbdd92fda30bb3e78dc79907a0fbe5dbed05a99f86a9e103e6cd84c2b302b5d3f79ecf01b9e5c7c5c961a980f3d72c9ea3a8f91ac5aee5af08ecbaa1e508c18aa7df08a8a2abeb02eb83b7f502e2e0e3f901d4eda2af6380f7fd71000501c301b4979903001101c301d8f554d59325e7c916d7df0c8c9505e3a9039ee914000901c601230cc903001a01c601b30101000017a702000ccd28c509861ad6d791dad91080e7bde9cf0bb7b7d0dddd07a3a3b3b08105aaf7e9f8c503e7e7f09f9f02b6b6bbe5ab01baa0d789cd61c7fcecd32cacad8ebd1acde7ef8b08efa2cfd908c3e4eefb08aaf580b702ebf6faa902e3d1d5bd01d5b1808b63a0b8d13698f3d91ebdeddd0ee3f18107defe9f03c2b9b1028ea2b778ffa95a8bbd25f3cd1cf0cd11a9fb0aab9505e3a902d08701c9d169cf30811ce7240ccd09cd09b10983038101e701a5694d372321150f0b070503011317a6010201c900310101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block27 (.nil))
      20 2276 0x1b012641011002190505070408010e0f000903970105038e010601d30118cbf8c8a2d30ee0e1f894e50ac58f8cd7ff12000c01c10103c1daaef2d506000601bb01028de9b5deb306000601b5017ad2e9f0dd05000501b001399e8fa3c505006001ab01260bcf03001a039a01cf010005039a01e3e9d8e7f90bcf27c7098606dac3e5958b04f5cba886f7029e96ccb1d901abdaadeacf59f8bcca9128f0f8d09f18c3e1fcf90896cba9d307eec0abc902cfc08ec302c7eddd9f01c9a6bbf54b000501ef018ce9a71ec081a912a6b3ff09cafce10f000601ef0180dd6fc5c36d809f22f8cf1cf0cd14fbc911000701ef0196cd02000601ef018b1ce71f0bcf06001a039a01e7010300000e06011b051101011404751b0e0408171016000d139a011bc5020004000601d30118d096c1a7cd0ee3a78dcafb0ac6f7aea3a112000c01c10103c2a7e4e18b06000601bb01028e97efd3ed06000601b5017ae7f8c98305000501b00139a7fcc49b05006001ab01260bd103001a039001c4010df10249f0c3c3f6e70bd127c9098606dbd7cbff9504f6b7d9eea9029ec7eed58701abf7f5ccd15a87fac6cf28f7fdc38118c7fec1e70897ffc0cd07efedcf9702cff9efdd02c8a6968101c9c98feb7490e5d14398aff91ec5a1b712a9c7a109cccfff04f6d0ab02c7b9836fd8dd6d938122fed11cf0cd14ff977c000701e501979302000601e501951ce71f0bd106001a039001e2010400001baf020009000601e70118d8d2b3b1c10ee8b1b8b7a70acac7f1b9e512000c01d50103c3c2d0bdf706000601cf01028ef4e3bee106000601c9017b9295f9cf05000501c40139bbd785c705001401bf0107dbc596cf0500050cff010a01b501050cff010501b00101c5c184c305003d01ab012a0bd503001a03a701ae010dd9024a89f79a94c30bd527cd098606ddff99d3a904f890bdbd8d029faab39be301acb38590d55aa6f6bfcb298687a8c518d0b7cbc3089ae7eec107f2c896b302d0edb29102c99787c501ca8eb7d751000901fc01cfe1d303000901fc01affbd5028ea2b76fff91699fff238ad51cf0cd1586b316000701fc01989f02000601fc01a91ce71f0bd506001a03a101d7010400000e02170502010118181701160204140d0507120000000a04045808124e0e0a1830090f010e2a000a039b010601d30118e5ac9ec0af0ef080f8d9e90ad080d69bcb06e1bace91c718000601bb0103c5aaf2899906000601b501029080919f8f06000601af017bd1c282c105000501aa0139d99ee7c905006001a5012601001b01a5011b8d010dcd024ab084dbc18d0bdb27d3098604fad5d2f3a302a0be9a85ed01ad8bdcb6db5ad5b0b585299b9680eb18dd8d9a8d089f84b3af07f6d0819d02d29ad5df02cac0b1eb01caf6b3b94c000901f601dfc1fd03000901f601b29bdb028ea2b770b8df69d691239cdb1cf0cd15919d16000701f60199f102000501f6013ac71ce71e0bdb07001a039b01c6010300001e0234171218071f0507010202010e0000001d0724350601140913030e080c24000a03a1010601d30118fedff4de8b0eff9ff99eed0adaf29fdf9706e8b1b78e8318000601bb0103c8fbb59fdd06000601b501029296ecdfeb06000601af017cd09a94a505000501aa013a94aeabcd05006001a501260be703001a039c01cf010dad024afc9fde9aa10be727df098604ffdffddfcf02a2e5e7da8101aebd8b82e75bb2a49ff929c5b3b1b718f6b8b7a108a7bdbd8b07fedfd6f102d4f59cfb02cd9386b701ccc6aafd4b000801f7011eff82d104000901f701b6dbe7028ea2b771abfb6ac2b523c0e71cf0cd15a6f116000701f7019d9502000601f701831ce71e0be706001a039c01a701030000040e041a2b19021a160204090702021400051401080a03100512062e010114012708040f000c0388010601ce01199893cafbe70f8ebef9e3f10ae5e3e9a2e306efa8a08abf18000601b60103cccbf8b6a106000601b0010294adc8a0c706000601aa017dcef2a68905006501a5012501001b01a5011a93010d9d024bc8bae0f3b50bf327eb09860584eaa8cbfb02a58db5ae9501afeeb9cef35c8f988aed29efd0e283198fe3d4b508aff6c6e70886efacc502d7cfe49702cfe5db8301ce96a2c14c000901f7019ec3a503000901f701bb9bf303000501f7019f976baed923e4f31cf0cd15bcc50e000701f701a0b902000501f7013bbf1ce71e0bf307001901f7010d890103000026040617012b051503180e04010203011017000a06dd010601e20119a98baf8fcf0f98d3cfbcc90aed84efcfeb06f3f7bbb2e718000601ca0103cf81cfeff906000601c4010295e7aff6af06000601be017ea3ad87a105000501b9013af6f2f2a905001401b40107f4d6baa1050005039f010a01aa0105039f014201a501290bfb03001a03c701ed010cf9024bfba28daeed0bfb27f3098605889befe9c302a6d2bebbcd01b0e4d8d6fb5ccd8ffce52a8be4ad8b19a0d5e7ed08b5c7a2cf088ca4bafd02d9b6e8ff02d1c7be8b01cfa0f2994b000903d401b3c3dd03000902a201be9bfb028ea2b772ebff6bf6f123fcfb1cf0cd15cafd16000702a2018adb02000902a2011e0bfb03001a03d401f601030000131d172805031d0c080e0a010c12000503c501010700810000000019b702000c0006029d0119c2bf85adab0fa7f2d081cd0af7f6b993b706faeea4afa3058da69ad5ef03d2d29386bd24000601f9010297fe8bb78b06000601f3017fa285998505000501ee013bb282b6ad05001401e90107fcceb88506acf5c7b70a000a01df01028efcc2bd05000501da0101cc8fd88101a2cadb8b019599dde70191e6d1937490e5d15ef98d935ce49caf49f3b58545d0a39f44859dab2c003901b2013201001b01b20119b601450404010101240a02090611090402040204070114054cc7bd9088810c8727ff098602a8fa8c8fe101b29687a3875daa83e7d92ab681ddd719ba81858108be80acab0894b490d102dc91b09b02d49a92d701d0f0e9dd7490e5d13698f3d91fd384b10ee3f18107defe9f04c2dc87028ea2b773df9b6ce39524a1871cf0cd15e0d10c8c9505e3a9038de701c9d169cf30811ce71d0c8709cd09b10983038101e701a5694d372321150f0b07050301130cdb010401b6001f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block28 (.nil))
      20 2634 0x1002111825340d2605010a0b000a13ec010601d30117d9d0849cf506000601cd010a949081e7e906000c01c70103b1b080cda306000601c10102848399fb9506000601bb017698dda0db05000501b601379489b1b305006001b1012601001b01b1011eab010f9d02478cf08cd6df0b99279109860e9c96b5de9306bbad8ce4fd04dedce79fb10293e4aef6ff01a5bc9c949956d6b3a98727b2f4b5c917d1dfb9df07f0cabdf507c9f9ea8f02c3a8ce8502bbf9e0c901c1fee28358000501ce01d4f6811db29eaf11d1abe9099eb5b70f000501ce01bb90db6bbf856985c921d6991cf0cd149a8f12000701ce0187eb02000501ce0137fd1ce7200b9907001901ce010f95010300000007000601d30117e6a9efabe306000601cd010a99c8e6c9cf06000c01c70103b398a298c506000601c10102858ec7dbc306000601bb0176d889a9cd05000501b60137b1d193b505006001b101260b9f03001a038201ff010f8b0247b2fdce83a90b9f279709860ea3e5f680d506bee8c1a39b04e1a1fcd5c70294f895e18901a694f3ba9f5784ed9ec127c8838def17deb588a907f4e782e307ce81d4f902c4d5f1d302bda38aef01c2e6dde57490e5d140f7c9f71dc1fed911dae5cf09a3af916b000501d101bcb9cd6bf8d369bdef21e89f1cf0cd14a4f912000701d10189bd02000601d1019b1ce7200b9f06001a038201ff010300001dc9020009000601d30117f7a1d3bfcb06000601cd010aa0e9ecf6d706000c01c70103b5cdf9d29d06000601c1010286c8afb1ab06000601bb0177acc48ae505000501b60137d986968d05006001b101260ba703001a03d901c8010eed0247e5e4fabee10ba7279f09860eadfacbd9ad06c3b7dccbc304e4d3c3f38f0296bd9eeec101a78b92c2a757c2e590b927e496d8f717efa79be107fab7decb07d3b6e3b102c6bcf6bb02bf84edf701c3f1adbd57000503d901a5e4bf1dd6ff9111e7b2d709a9fc890f000502a801be9ae56cc5bb6a88f72280a71cf0cd14b3b112000702a8018bd502000602a801c31ce7200ba706001a03d901e4010400000206083a18171b060402020411000c07c0011dad020004000602920117ffddc5c9bf060006028c010aa4bab08d9b06000c02860103b6e8e5af890600060280010287a5a39c9f06000601fa0177d6e1bbb105000501f50137ece0d7b905001401f00107bfe19eb105000503be010a01e6010503be010501e10101bff9ecbd05000703be01a7868b01898df28708000503be01a4be8757a08eb307000503be01bcf1e33ffdf9bf07000503be01e2acd92dd9fbad07003501b101340bab03001a03da01ac010ed70247ff98d0dcbd0bab27a309860eb384f6c5d906c5dfaa9fd704e6aca7c1f302979fe3b59d01a7c6a286ab57e1e189b527f2a0bebb17f7e0a5bd07fda08cbf07d691aacd02c7b0b8ef02bff5dfbb01c4b6d5a957000503e701bcf1e31de1bfad11edd99b09ada2c50f000602a9018bb16cebef6aaebb228cab1cf0cd14bacd11000702a9018ce102000602a901d71ce7200bab06001a03e701d601000510cc010602c1011883fbbeceb90eb5ca8bfbef0aa6a2d1d8bd12000c02af0103b7b69b9dbf06000602a9010287d3dd91d906000602a30177ebf093d7050005029e0137f6cdf88f05001402990107c18ac8d70500050aa8010a028f01050aa80105028a0101c09bdbab01a2cadb8b018cbfe6cd0189a68ab17490e5d159b49eb157afc0e549f3b58541c8b8b540899eb93698f3d92eeaccef2de283bb26daf79b1de6dfbb1d8feaf71c8ce1a91bbae8bd18d191d7179cfadd11f0ecbd11bcd9e15c002d01be013b01001b01be011d9f01010517020e100f08090f010203030103020101011405488bf2bbebab0bad27a5098606c6f39189e104e798d9a9a50297d185d8cb01a7e3e9e8ad57f19f85f327f9a5b19d17fbfceaab07fed4a3b907d7bece9b02c7ea9a8902c0ae989d01c4d9a99f65000501e901c8b8b51de6dfbb11f0ecbd09aef5e30f000501e901bfc3d76cff896ac19d2292ad1cf0cd14be9b12000701e9018da702000601e901e11ce71f0bad06001a039401cf01030000020402020e09110c27042f16020313000a0394011cf9020004000601d3011890d5a9dda70ebd99cc9eb10aabdbb6baa312000c01c10103b99ebce8e106000601bb010288df8af28706000601b50178ab9c9cc905000501b001389495da9105006001ab01260bb303001a039101f8010ec50248b1fffd97f50bb327ab098606caaec5c7ff04e9ddeedfbb0298e4ecc2d501a8bcc18eb3589fd8fbad288eb489c31888d2b8f50882f0e8a707dbc6b98502c997bdd702c1d7c2c301c5c1a5817490e5d141eb8cab1df6bfe511faa6a309b3efbd65000501e601c0ecc96db8d76af9c322a4b31cf0cd14c98512000701e6018ef902000501e60138ff1ce71f0bb307001a039101bc01040000150112212a0213070219020e08010e14000a0395010601d30118aa88fffb830eccb8cce3b50ab6ccfffdef12000c01c10103bceeffffa506000601bb01028af5e6b2e306000601b50179a9f4aead05000501b00138cfa59e9505006001ab012601001b01ab011cad010e9f0248fe9afff1890bbf27b7098606d1a5aec4bb04eee899cbe7029b8cba96e901a9edefdabf58fccce6a128b8d1ba8f18a1fdd689088ba9f28307e3d68ed902cbf284f302c4aa978f01c7919cc552000501fe01b0b4971e9680b9128d99ef09bde2f10f000501fe01c3bead6eabf36bea8f22c8bf1cf0cd14ded912000701fe01929d02000601fe01bb1ce71f0bbf06001901fe010e96010300000505150318210906111f020c0202010302011219000a06ab010601e70118bf9edd93e50ed992b7f2a30abfd6a7f69912000c01d50103bff28da7b306000601cf01028cde87fe8506000601c9017a93bde7eb05000501c4013980c7c1c305001401bf0107d3cd98eb06acf5c7b70a000a01b501028efcc2bd05000501b00101c3f5ebaf05003d01ab012a0bc903001a039701f1010dfb0249bddc97bbaf0bc927c1098606d788b0d6ed04f38692d0e1029d82e5c7cf01ab81d6c4c959ca82d4d728dbe9f7f918b78caeaf0892aee4e507eab8c0df02ce92eaf502c6c4b2f901c8bec09351000501ec01ea95b11eb0a0ff129cfa9909c683870f000501ec01c5d7eb6f8bf56cc7f922e6c91cf0cd14f0df12000701ec0194fb02000601ec01ed1ce71f0bc906001a039701f80103000008080e0c0f09154b3018081315010e1400070386011be7020004000601d80118c3bcd698df0edbd7cda8b90ac1bec9c1bb12000c01c60103c0bfc395e906000601c001028d8cc1f3bf06000601ba017aa8ccc09105000501b501398ab4e29905001401b00107d4f6c39105004c01ab012701001b01ab011be6010df70249cab682ca9d0bcb27c3098606d89c97c0f704f3f2c4b893029db487eafd01ab9f9ea6cb59d9c0d19528e2eeeadb18bba8f39d0893e2fbdf07ebe5e4ad02cecccc8f02c6fcebdb01c8e194897490e5d142f5dc831eb5c18d12a08dbb09c7d6a504f6d0ab02c690916f9f8f6cdadb22eccb1cf0cd14f4ad0c8c9505e3a90395c101c9d169cf39f71ce71f0bcb09cd09b10983038101e701a5694d372321150f0b07050301130df3010401af00210101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block29 (.nil))
      21 2603 0x1000601dd0116cdf3e9f9bb06000601d70109d89fadb48706000c01d101039db58f91ad06000701cb01f886a2d79b05000601c50170dff8bef505000501c00134cef3fb9d05001401bb01078899adf505000503a2014c01b101280ad703001a03cb01f30111bd0243e9dbbdecb10ad726cf09860dc8abf2e2bd06959fcbb8b304c2e3fbcbbf02878ac3e891019decdbf1d752d7b69d8925cad2eaa716c6b1d9b107c290c8bb079da3d38102b4b6c6ab02adb38fa701b98790cd57000503cb01d7daef1c84fae110e9b08708cea1ad0480dad702accef566c5ab649aa7208fd71cf0cd13a38108e1af05e3a902f5e52f0006029a01b31ce7200ad706001a03cb01b90103000004021b1101011d180a32020b11000a12bb0122b5020004000602860116dacdd588a906000602800109ddd89295ed06000c01fa01039f9db0dccf06000701f401f991d0b7c905000601ee01719fa4c7e705000501e90134ecbbdd9f05001401e401078c95ace705000503ce010a01da010503ce010501d50101b5d188fb05000603ce0184e1d1fd0181debda109000503ce01be91a152c7e19549f3b5853dfaaee53cc5d8a913003501b1013101001b01b10122b401119b02448fe8ff98fb0add26d509860dcffbb384ff0698dafff6d104c5a99181d502889eaad29b019ec5b397dd5385f092c325dfe1c2cd16d387a7fb07c6ad8da907a1abbdeb02b5e3e9f902aedcb9cd01b9ef8caf7490e5d13dfaaee51c94db8b10f2e9ed08d38ccf0482fadd02adf7e766fef964d2cd20a1dd1cf0cd13adeb08e6a505e3a902f7b7018c000602e501d11ce7200add06001902e501119a010400000507030102010302061208103018181602011219000a0eea010602df0116ebc5b99c9106000602d90109e4f998c2f506000c02d30103a1d38896a706000702cd01facbb88db105000602c70171f3dfa8ff05000502c2013593f0dff705001402bd010791bad5ff05000504bc010a02b3010504bc010502ae0101b6d8c4b30500060afb0185c4d4850182bf9ec97490e5d154fd92c95385aadd49f3b5853ea8c9ad3cf2ec913698f3d92cc1c6d72bbfdfc326daf79b1ca9dbc31bd78e9f1adac4811a8cd2f518d191d7179cfadd10ffb6f510cdeef90ee3f1810c91f0af0beebcfb0ac7ac9308f3c1ab08d9c6a707defe9f05d592a705c4cfd375002901c2014301001b01c20121e3010a07071e0101120902020f020d030b020301120544c2d0abd4b30ae526dd09860dda9088ddd7069daa9b9ef904c8dad89f9d0289e3b3dfd3019fbbd29fe553c3e884bb25fbf58dd516e3f9bbb307cbfde99107a6e0cca302b7caeee102b0be9cd501baf9dc877490e5d13ea8c9ad1ca9dbc310ffb6f508d9c6a70485fae502afd8ff67cbe1659dd520b9e51cf0cd13bca308eced05e3a902f9cf019d0005028e0135f91ce7200ae507001a03c401f1010300000e0608021c3e03031602061707010b01101600060dfa01041a0e380115020a1003090a030e0e00090ab10120bd020004000601e2011791d2fac8db06000601dc0109f5a3c6e8a706000c01d60103a78becf88d06000701d001fdedc1aebb05000601ca0173b1e3c3d505000501c50135ecc885fd05001901c0010503ae010a01bb010506bf014201b6012901001b01b60120bc0110a10245b4f8efda910af726ef09860df0fec9c59d06a7dcb8d9d304d0aa98c1df028d9ee89df101a1c5d891f754cf95e4e926bba196c71789faa79107d8d3b7db07b2f88ce1079daed2d502bbd2d9cb02b4ba9bc701bdb1cfad568af5c361000501f301d8fcc103000901f3018cdaf7028ea2b768f8cb62cfe520eff71cf0cd13dce108fbcf05e3a902fec51f000501f30136d31ce7210af707001901f301109e010400000826161c103a030f03040a11000506f50101070081000000001fe702000c000601dd0117a6e8d7e1bd06000601d70109feaceee0d106000c01d10103aa8efaa09b06000701cb01ffd5e2f9dd05000601c501749bacfd9305000501c001369deaa9ab05001901bb01050391014c01b6012801001b01b6011fe6010ff70245f4ba87a4b70b8126f909860dfdd8b4d48b06adbfbaec8504d4c891c6d9028f9593ced701a2d9befc81559ccbd39f26deb9d4b1179f88ffb707dfd8aabd07b9dabee707a3fda69302bdf3bfcd02b6d4b7b101bedef2fb56d9d7953698f3d91cf39d870ee3f18107defe9f0490bb81028ea2b769d8cd63aa83218e811cf0cd13eee70983e905e3a90381a301910006028401851ce7210b8106001a03c201f3010400001ef7020009000602930117c4baa78493060006028d010a8b86d9efbf06000c02870103aeacf3a59506000602810102829af8aff306000601fb0175af93e79d05000501f60136e2e78e8505001401f10107ad9ece9d06acf5c7b70a000a01e701028efcc2bd05000501e20101bc9fdcb901a2cadb8b0189ccbeef0186bb9dbb7490e5d157c7f9bb55c8ccf749f3b585409b94e73edff4932c003501be01310b8f03001a03be01f6010a07050204200510170e0a0701010e0546cdaef58cb90b8f278709860e8fbccacfa506b5ca8ad2cb04dabeee9ab70291ee83c69901a4a8b5aa8f5688fdbad1278fdbf7df17bcd0e1b907e9c5cb9307c397b88902c187e88302b9dfc4df01c0d1beb56400050280019b94e71d97fde911c1cbbf08fbb5950495db8f02b8f79d6adf8368a7df21b88f1cf0cd148889260007028001858d020006028001cb1ce7200b8f06001a03b101bb010400001406030117010501120528031818030902080201141a000512010f041c060c4e010a1d0701020c0d000c06ba010601d30117ccf6998e8706000601cd010a8ed79d868306000c01c70103afc7df828106000601c1010282f7ec9ae706000601bb0175d9b197e905000501b60136f6c1cfb105006001b101260b9303001a03b201d701000503b201e6e2cbaa950b93278b09860e94c6f5bbd106b7f1d8a6df04dc97d1e99b0292d0c88cf501a4e3c4ee9356a7f9b3cd279de5dda317c589eb9507ecadf98707c5f1ffa502c1fbaab702bad0b6a301c196e6a1510005028101b2a28b1da2be8511c7f2830999bbdd0f0005028101b9e7e96b85b768cda321c4931cf0cd148fa512000802810199010006028101df1ce7200b9306001a03b201ab0103000005010202151b0f211701061217020e14000516010610180218041d0f16021008140202011011000b038b011ec9020004000601d30117d19492938106000601cd010a90bfbed1a506000c01c70103b09594f0b706000601c1010283a6a690a106000601bb0175eebff08f05000501b6013780aef08705006001b1012601001b01b1011ec8010fb50246f3bcb6b9830b95278d09860e978c8af1e706b985bf90e904dd8483d0cd029381eab0a301a5818cd09556b7b7b08b27a4ead08517c9a6b08307ede2908107c79fa2f302c2b58bd102bb88ef8501c1b9ba977490e5d140bde8dd1da7de9311cb85a5099b8efb04f6d0ab02baa08f6b98d168e08521ca951cf0cd1492f30c8c9505e3a90386df01c9d169cf37e91ce7200b9509cd09b10983038101e701a5694d372321150f0b07050301130fa4010401b5001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block30 (.nil))
      17 2410 0x1001202b401099caed980a506000c02ae010389ba9dd5b706000702a801ec89abb3a105000602a2016ba793dd8f050005029d013289dec58705001402980106dcc5ba8f050005049f010a028e0105049f010502890101ac8df2830500050eff017de6bfb57af7d1b97490e5d1508785b94e9dcb8d49f3b5853adabfdd39afa6813698f3d929f7bfe728fd9b9326daf79b1ad7d7931a89eeaf1994bff118d191d718cb90a5179cfadd1081b4a50fd2dbe90ee3f1810bb7eebf58002d01b7013d0a9503001a03d201e90114f50240c6c6ef82830a95268d098615c297cfd6810cf4c1afe6e705ef928a8be904a6eb8ff7cd01fab0d8d9a301969d9bcf954ed8b9918b23e2b19f8515bb83f9830793d6d38106f0cdbbf302a5c4bed1029eecbe8501b08fbf975d0005029b01dabfdd1ad7d7931081b4a508b1bffb03e7fa9502a4e2f361cbd15faf851ec9951cf0cd12abf30c8c95068ed102e3df01d5b969cf32e91ce7210a953b001a03d201f4010300000f04041801011307111d18180413010110160005180114011b1201051814040a0e0e0604020a0c1100060acb010a03bc01c9020003001201e701099e96facbc706000c01e101038a87d3c3ed06000701db01ecb7e5a8db05000601d5016bbca2b5b505000501d0013293cbe5dd05001401cb0106ddeee4b505000503bc010a01c101050ae0010501bc0101acafe0f105003d01b7012a0a9703001a03b201c80114e70240d3a0da90f10a97268f098615c6b5c8dafb0cf786c59cfd05f0a5f0f5f304a7d7c1deff01fae1fafcd10196bae3b1974ee7f78dc923e9b691e715bfa0bdf107958ae9fb06f1fadfc102a5fe9feb029fa4f6e701b0b2938d5d000501fb01e686af1adcf7a11084c7c708b3939903e8da9702a59cc161deeb5fc1e71ecf971cf0cd12afc10c8c95068feb02e4a501d5e369cf32f31ce7210a973b001a03b201e4010400001001010201010201130518130512021c150512030101161c000903c4012987020004001201dd0109a1e7bde28b06000c01d701038ba2bfa0d906000701d101ed94d993cf05000601cb016be6bfe68105000501c60132a7a6a78905001401c10106e0c1b98105000503c5014c01b7012801001b01b70129860114c90240ecd4b0aecd0a9b2693098615cef1bae4ef0cfc90f089a905f2cdbeca8704a9b0a5ade301fbc4bfc3ad0196f5f2f59b4f86f386c523f7bff7ab15c7d9c7cd0797f397ef06f4d5a6dd02a6f1e29f02a095e8ab01b0f7baf97490e5d13afd93d31ae7b7bd108aee8b08b6b9d503ea9a9b02a68fdd62859f5fe7ab1edb9b1cf0cd12b6dd0c8c9506929f02e5b101d6b769cf33871ce7210a9b019e0019028e0114c3010400000401041813130a1501320c0507010e150006230104060603171a160215020118041410040202011414000e0edc011201dd0109acd987a5d706000c01d701038ef382b79d06000701d101efabb4d4ab05000601cb016ce597f7e505000501c60132e2b5eb8d05001401c10106e8b9b6e505000503df014c01b701280aa703001a048601cd0113eb0241b8efb387e10aa7269f098615e8a59182cb0d8baff0cead05f9c4a7c6c304aebad09a8f01fdec8d97c10198a7a1c1a74fe3e6f1b924a1dda7f715e184e4e107a0aca1cb06fce4fcb102a9cca9bb02a2e8bcf701b2c7b2bd5d0005048601c2bbbf1b86f891109de1d708a7c79d03eedaa702a287e562f8bb60d7f71effa71cf0cd12ccb108b9ff05e3a902e8d52f000602cf01c31ce7210aa706001a048601e60103000002010201011801010118021628160a0c06040201140000001a01030302040d360101181826010601022e00091a0110051a011305137d14041305020c060301011213000c03e6011202840109aec1a8f0f906000c01fe01038fc0b8a5d306000701f801efd9eec9e505000601f2016cfaa6d08b05000501ed0132eca38be305001401e80106e9e2e18b05000503eb010a01de010503eb010501d90101aee0c6cf05000503eb017fde84c97ce9c4dd08000503ec01a4c8dd4fb7c38107000503ec01ce82913aa097c507003501b7013101001b01b70127af0113d90241c5c99e96cf0aa926a1098615ecc38a87c50d8df58684c305fad88eb0cd04afa78281c101fe9dafbaef0198c4e9a3a94ff3a4edf724a8e29ad915e5a1a9cf07a1e0b8c506fe929fff02aa868ad502a3a0f5d901b2ea86b35e0005048701ce82911b8c989f10a0f4f908a995d303efbaa902a2c08b638bd560ead91f85a91cf0cd12cfff08bbd105e3a902e99b2f000602c101cd1ce7210aa906001a048701d7010300000906020202020101131d16130601052a010c010c141a000510011304022a2d07280608150a0b000d07950126db020004001202a00109b3fa8dd2df06000c029a010391a8d9f0f5060007029401f0e59caa93050006028e016db9d2d8fd0500050289013389eaede505001402840106eddedffd05000503d5010a01fa010503d5010501f50101afc6939905000603d50180a8a68f7db28ddb7490e5d151d3e9db4fe5da9749f3b5853bf0d6873ac286b33698f3d92ae2e28529e684c92c003501c6013401001b01c60126da0109020502020c20050407120c0a020601100541ebd6dfc3990aaf26a7098615f99cf596b30d95c4c6a78505fe93c2eeeb04b1ec97b7d701ffb196a4f901999dc0c9af50a1dee3b124bdf0f2ff15f1f6f89907a5fcfdb307829a8ae902abb3aea302a4ca9fff01b3d282957490e5d13bf0d6871b9bf8c910aaaedf08ae80f503f1daaf02a3e8fd63c5a361a2ff1f97af1cf0cd12dae908c0c705e3a902eaed01a1000502840133eb1ce7210aaf07001902840113ad0104000023b502000a000602860116c199feeacd06000602800109d2e6c8d2a106000c01fa01039bccedc68b06000701f401f6faf4f6ed05000601ee0170a0ccb68305000501e90134b1ac999b05001401e40107849daf8306acf5c7b70a000a01da01028efcc2bd05000501d50101b485efe701a2cadb8b0183cd8ef10180cdaba57490e5d153dfcfa551ebb2e949f3b5853db586f93c81facd2c003501b1013101001b01b10123b40111db0243c3cdfcbfe70ad126c909860dc0dcb2bffb0691e496fa9504c09ee695a90285f6dcfe87019d9484cbd152a8fca7cf25b5c4928116b9dc8ae707bdf483cd07999be89702b389a2dd02ac89e58101b89f94eb7490e5d13db586f91bf59ab710dff6a108c9b68b03febad102aba683668bdd63e2811ffdd11cf0cd13989708dcb905e3a902f49301c9d169cf35951ce7200ad109cd09b10983038101e701a5694d372321150f0b070503011311da010401b500190101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_19Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,1,true⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block31 (.nil))
      19 2843 0x30d502000801d70102d4baf5f6f5e901cca3ad9493bf448be4b1b19541bdfac5efef15e9fe97a5a515aaaab180e90d8cb28dfce305f9ffc0c4ad04aee684d4a101fdffeaec8f0198b38cf4894fea80d59724a4c68fb915e2dda2ef07a0f4b6a5078bdfc5e902a2ff8ab962000501d80101aecc9fef05000514a80199b5a51aba8ccb0fefd4ad088eec8503e3dd9d029ba98d60dfb95eb8af1d001b01dd012601001c01dd01d40100060ee30130bd020004001201dd0108f6a197d3db06000c01d70102fce0b2c6c906000701d101e4b9eb90df05000601cb0167ebdf9ef105000501c60130bae896f905001401c10106c0e1c1f105000504fc014c01b7012801001b01b70130bc0118a5023ebbe8a5c9fd09eb25e3098614e9a2e1edff0cbf94edf59905d6f29ad897049586f9fcb301f2a688f2dd0191b0b8c4eb4c93a3daf522cecab4fb14e2acd2fd06f68ef0ff06d496d08d029c87c5af0295cb95fb01aab7dce94dbc9ec738e7f4a319e9b4ed0fbf9fdb07f796c903d899eb0294eef15eb8af5ca4fb1dcaeb1cf0cd11e08d0888e305f5af02d8a101cec769cf31971c932109eb019e001901d501189e010400002dbf0209000701ea0102dea1f78788b901d294adead1ef4686e4ce9ba543afac9bbc9f16bab9b3e9b515f8fafb83b90dbcd5d2a5d3068ff8b185bd04bef1f0e1f10285a890acbf019ce4f09ad95290a2b2c725aaa6f48916b2fddf9f07bbd4cab507a5f1d8b902abafdf8962000501eb0101b3cfec04000509fa013beff9b51b9bcebb10aa95bd089dd99303f1d4ad029fafcb63c4895fe5991e001b028b012601001c028b01be010200001a0d140f222d0303120102031512000c0dc4011201f8010986cbc5f98d06000c01f20103829997a8af06000701ec01e7dbf4b1e905000601e60169a9e3b9c705000501e1013193bfbcff05001401dc0106ccd5bec705000504fe010a01d2010509e4010501cd0101a8f7bfdb05000509e4017bbdb99d78d5adc17490e5d10c003d01b7012e09fd03001a038901a90116d7023fae90e9cfdb09fd25f50986158fb0a39ac90cd683aedcdf05e1a4b892f1049cd6ba9ef501f5e1bdb0fb0193babeb6fd4d9ed1bba3238df6bded1588adbedb0782e4bfc906e0ae90cb02a08fb0990299c794ed01acefd08f4eca81c139cff0851a98d5eb0fdbcd8d0885d8af03def9fd0298e9c75fe5995dcded1e80fd1cf0cd1280cb0897c506809902dd9701d1c169cf31f11ce72109fd019d001a04e301d4010303000901d40102dfaebceae5b101d2e8d7d9d6b746a2f2c8c7bd43cab0aec5e716c3bae4eccd1681e288c8b10dc289d68dfb2c000601b40104c0d8c7afa9028690fdc487019da3e4f5d152b19cbdcf25b9a49c8116bbfc90e707bed485cd07a8e8b5b102aca7ef8130000501d50101b497f5e705000504e60187fccd1ba6c4a310b0dc95089facb103f39c85029fe99963ec815ff8b31d001b01da012601001c01da0195010103000504e6011201dd010988b3e7c4af06000c01d7010382e6cd96e506000701d101e88aaea7a305000601cb0169bef291ed05000501c601319dacddd505001401c10106cdfee8ed05000504e6014c01b7012801001b01b7012d810116c7023fbaead4dec909ff25f709861593ce9c9fc30cd8c8c492f505e2b89efcfb049dc2ec86a701f692dfd4a90193d88698ff4dae8fb7e12394fbb0cf158cca83c9078498d6c306e1dbb49902a0c991b30299ffcdcf01ad92a4854ed9e1eb39dbb6d71a9df5f90fdee0af0887a6e503dfd9ff0299a1ed5ff8b35de0cf1e86ff1cf0cd1284990899970681b302dddd01d1eb69cf31fb1ce72109ff019e001a04f901c0010300002cc50208000701d40102e1c89ced80b901d491de8e99ef46db9fafb3a54480c8f4849f16d5c2fc81b51693b5c8fbb90dccf4fdcdd32c000601b40104c4a6ff99f10287e396f4bf019ea1f492d952f3a4bac725d7a7ec8916cdfea79f07c4d4e2b507aed7d0b902ae98d78930000501d50101b5a8b49f7490e5d13cb891b51bbcb6bb10bdedbd08a2d2ed03f6acad02a0dcb564bc89609ee727001b01ed012601001c01ed01c4010203000503b3011201f001098c84aadaf306000c01ea01038481b8f3d106000701e401e8e7a2929705000601de0169e98fc2b905000501d90131b1879f8105001401d40106d0d1bdb905000503eb010a01ca01050796010501c50101a9dd8ca505000607960187dae303003d01b7012c01001b01b7012cb101169b023fd49eaafca50a8325fb0986159c8a8ea9b70cddd2eeffa105e4dfecd18f049f9bcfd58b01f6f5a49b8501949395dd834dcd8bb0dd23a38596931595838da507878184b706e4b5fbb502a1bcd3e7029af0bf9301add7cbf17490e5d139f2c3fb1aa8b6950fe586f3088ac3d103e19a83029a92b9609ee75e86931e93831cf0cd128bb5089cbb0683e702dee901d2bf69cf328f1ce7210a83019e001902a1011698010300000d2b060102070f16021202350c130005140117060103011a300e081315170b0d000714010f060201170116151a3f040404010e0f00110af1012bbf020004001201dd010991bd8fbcd906000c01d7010385e9dabef306000701d101e9f2cff2c505000601cb016aa8bbcbab05000501c60131cecf818305001401c10106d4cdbcab05000503ab014c01b701280a8903001a03c201be0115e5023ffaabeca8ef0a892681098615a8e3f9b8a50ce5a2afa1e305e89ba18fad04a1e0e58ba101f8898b858f0194ebed83894dfbc5a69723b893eeb915a1d8dbef078b9dc9a506e8bde69f02a2e9f7b5029c99e9b901aebfc7d35d0005028b019597f11ab896bf0feec0d908a7ccc703e3ba8902a2899f60d8b55ebeb91ea5891cf0cd12969f0c8c950687b502e0bb01d3bd69cf32ad1ce7210a893b001a03c201df010400001201010201180c0d031411050418180c0c011218000a03dc011201f4010993a5b187fb06000c01ee010386b790ada906000701e801eaa189e7ff05000601e2016abdcaa3d105000501dd0131d8bca1d905001401d80106d5f6e6d105000503e3010a01ce010503e3010501c90101aae4c7dd05000503e3017ceadceb79fed7e708003d01b7012d01001b01b7012b990115cf02408785d7b7dd0a8b2683098615ad81f2bd9f0ce7e7c4d7f905e9af87f9b704a2cd96f2d301f8baada8bd019589b4e58b4e8b83a2d523bf98e19b15a5f5a0dd078cd1e09f06e9eb89ed02a3a3d8cf029cd2a29b01aee29bc95e0005048e01a0dec31abdb6cd0ff1d3fb08a99fe503e49a8b02a2c2ed60ebcf5ed19b1eab8b1cf0cd1299ed0c8c950688cf02e18101d3e769cf32b71ce7210a8b3b001a048e01cc0103000001010102010103151b14030113040116161d121800051a01090606030118050f04170116100a2404040202011415000d03df012aaf0200040012029f010998de95e9e106000c02990103889fb1f8cb060007029301ebacb7c8ad050006028d016afcf6acc305000502880131f68483db05001402830106d9f2e5c306acf5c7b70a000a01f901028efcc2bd05000501f40101abca94a701a2cadb8b7db4feb17ac7a0e57490e5d14fe7c4e54dfee6a949f3b5853ac3b2b93998dc8d3698f3d929e6ffbb28ed8af736003501c6013401001b01c6012aae01040c070d1003090402030c0b070a0502100540ad9398e4a70a912689098615b9dbddcc8d0cefb784fabb05eceabcb7d504a592aca8e901f9ce9492c70195e28c8b914eb9bd988f23d4a7b9c115b2caefa70790eea58d06edf2f4d702a4d0fc9d029dfbccc101afca97ab7490e5d13ac3b2b91acd96f70ffb8de108ae99bf03e6ba9102a3efd761a59d5f89c11ebd911cf0cd12a4d70c8c95068c9d02e2d301d4e569cf32d51ce7210a9109cd09b10983038101e701a5694d372321150f0b07050301131597010401ca00190101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 209 0x11b90200050601b30100053401a902211f0f0a180b0c260b010a0511a51000051901a10215030418121a080d0601301005040e05119f02030000119b1a000506019901000506019501000506018b0201000011830700050601f90100050601f70100053401eb020f02070f0104300119011d2408010e0510e91400051501db02153f171811081b0312010a0510d90203000010d11600050601cb0100050601bd0100050601bb0100050601b70201000010b50207182d03110748100818110601183d0c100510b302031e00430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block33 (.nil))
      35 294 0x13c902040c060214120e1f0b4505010c0513c71300052101b502010000139f021c010b1411120d120411210c010a01011005139b020300001391020801100811050218150328080e0307011005138f3700051701f5020709084812042a14010209010c0512f11200054c01dd02080d0102030114040b24011818180d020901121500051801d3021003011a080c080f0702480c01030801100502000012cd02071801a0010304080709180d0109020e0512c92d00052b01c90100050601c30100050601bf0100051f01b102011b16020e180a2b1104050101020e0512af02030000129d1a000506019502010000128b0700052101f3020c0404040c0815112217190c01030702100511ef0203000011ef1c00050601d90201000011d702010900450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block34 (.nil))
      35 263 0x16a102080d0717011305080f19132a010307011005169b02030000168f0201000016832300050601fd0100050601bb0100050601b10201000015ad021f0413051d23060327090c0b01010e0515ab021505090f140301100811061819030d060102120515a90205000015933700050601f50100053801f1020b02041827095c180410320501010e0514ef1400051901d90204151704011408171711090f01090e0514d70203000014c71a00050601b90100050601ab02010000149f0700053601f902151d1008140411072907150102010e0513f7021b010814040f092f2c0104030b0201040301120513f50205000013eb3100050601e30201000013df02010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block35 (.nil))
      36 407 0x19f5021d192e17041c1b0a030a0a0519f11100054d01bd02100802140418091d05030101140413070a070501140519bb021a02180f0603042a0212062401050601100519b90205000019a302021a2c120305100a13070b0107040e05199d02030000199302191701101a02040f090f210711010e0519916100056b01f90202030217160377051202042701040c090301120518f702091817190f0913030204180801030801100518f30205000018320005560118c7021a09011503060e2d042f04020b090201100502000018a9021c07030a17011830040c040418021007100518a50203000018993500051d01e5021c130b4211020104031302010c0517e11200052901d70100050601c10100052301b9020e2213042808011811020401020c03060101120517b71800051d01ad020100001797021a0a121e06120f083e0503040c05179302030000179102100417022c0911051603010813090c011005178d3300051901fd0213010501180c04260b063f0703010e0516fb0203000016dd021b3207141a14051b0406010c0c05022a00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block36 (.nil))
      36 3389 0xb8126f9098602f3f8efcf9abd01df95a9afc38b4ab1e38febd947c589ed82fb17ecadf9d6a917a6e8d7e1bd0ea7b595e6ff33000701ce01e2bcb1f7d50295beadfc9b01a6bf81fddd559ccbd39f27d286c8cd179f88ffb707f6e7dba907dfd8aabd02bdf3bfcd02b6d4b7b101bedef2fb56d9d79537bad0d51cf39d8745000918830190bb810294c8fb69d8cd63aa83218e811cf0cd13eee70983e905e3a90381a31f000601ce01851ce7260b8106001a01ce01f1010100001f8102000b8f2787098601e1b193b7d0a54b90b192c5b748a08885aeb5188ad881e4e717c4baa784930eb9ceb4a2f134000701ce01e8c4e6e0fb02989fa3899501a892e1ebf35889ea8ded16000601ce0182d78fb50880f2afe707e9c5cb9302c187e88302b9dfc4df01c0d1beb51d000501ce019b94e71d97fde911c1cbbf08fbb5950495db8f02b8f79d6adf8368a7df21b88f1cf0cd14888926000701ce01858d02000601ce01cb1ce7250b8f06001901ce011f8002000501ce01e302000b93278b098601e2829fb9f8d14babb593a89b48ba87c396a11893ad96b28b17ccf6998e870ebee7f3eaed2e000701ce01eaa2d1a3cf0299848dd68101a8cfa1e6e758a9c2bbf916000601ce018ba9b3a10883e3918b07ecadf98702c1fbaab702bad0b6a301c196e6a11d000501ce01b2a28b1da2be8511c7f2830999bbdd0f000501ce01b9e7e96b85b768cda321c4931cf0cd148fa512000801ce019901000601ce01df1ce7250b9306001a01ce01e2010200001ed302000b95278d098601e2aae5bb8ce74bb8f793d9cd48c787a28a971897d7e0d8dd17d1949293810ec1b4d3ceeb34000701cb01eb91c6c4f90299b6c2fcb701a8edc1e4a158b9aed2ff16000601cb018fd2c59708859bc1dd07ede2908102c2b58bd102bb88ef8501c1b9ba971d000501cb01bde8dd1da7de9311cb85a5099b8efb0f000501cb01baa08f6b98d168e08521ca951cf0cd1492f312000701cb0186df02000601cb01e91ce7250b9506001a01cb01d201000607fd01992791098601e2fbf1bdb5934bd3fb94bcb148e186dff28318a0acf5a68117d9d0849cf50ec6ce9396e72a000701cb01ecefb187cd029a9badc9a301a9aa81df9558d987818b16000601cb0198a4e98308888ca38107f0cabdf502c3a8ce8502bbf9e0c901c1fee2831d000501cb01d4f6811db29eaf11d1abe9099eb5b70f000501cb01bb90db6bbf856985c921d6991cf0cd149a8f12000701cb0187eb02000501cb0137fd1ce7250b9907001a01cb01b501000601cb019f2797098601e3f5c3c0f1d54bfcc195d0c7498885fccde518adacd499f717e6a9efabe30eceb4b2c2e12a000701cb01efbc90ebcb029bb2cdbcc501aa84e1d7c35988cbc69d16000601cb01a5a09ee5088cb5b4f707f4e782e302c4d5f1d302bda38aef01c2e6dde576ebaced40f7c9f71dc1fed911dae5cf09a3af9131000501cb01bcb9cd6bf8d369bdef21e89f1cf0cd14a4f912000701cb0189bd02000601cb019b1ce7250b9f06001901cb011e8902000513c4010ba7279f098601e597dbc5c2ad4cb2c997968f49bc84f89dbd18bed6fdb4bf17f7a1d3bfcb0ed8e7b1d2d92b000701ce01f2f7e5f0f3029cfca2d69d01aafde1cdab59c7fca2b516000601ce01b6c4e6bd089296f7bf07fab7decb02c6bcf6bb02bf84edf701c3f1adbd1d000501ce01a5e4bf1dd6ff9111e7b2d709a9fc890f000501ce01be9ae56cc5bb6a88f72280a71cf0cd14b3b112000701ce018bd502000601ce01c31ce7250ba706001a01ce01d1010100001db702000bab27a3098601e5e8e7c7ead94ccdcd97f8f349d684b685a918c7ac9281e317ffddc5c9bf0ede80f19ad534000701ce01f4d5d0b3c7029de18da38901abbaa1c89f59e7d4d0c116000601ce01bf978aa9089587d8e307fda08cbf02c7b0b8ef02bff5dfbb01c4b6d5a91d000501ce01bcf1e31de1bfad11edd99b09ada2c50f000601ce018bb16cebef6aaebb228cab1cf0cd14bacd11000701ce018ce102000601ce01d71ce7250bab06001a01ce010504e7011da902000bad27a5098601e691adc8feef4cdb8f98aaa549e38494f99f18cbd6dca8b51883fbbeceb90ee0cdd0fed32f000701cb01f5c4c5d4f1029e93c2c9bf01abd8c1c5d959f7c0e7c716000601cb01c3c09c9f0896c089b507fed4a3b902c7ea9a8902c0ae989d01c4d9a99f1d000501cb01c8b8b51de6dfbb11f0ecbd09aef5e30f000501cb01bfc3d76cff896ac19d2292ad1cf0cd14be9b12000701cb018da702000601cb01e11ce7250bad06001a01cb01a801000606b501b327ab098601e78affccbbb14d83d599bebb4a8a83b1d58118d8d6bb9cab1890d5a9dda70ee8b3f0aacd2a000701ce01f891a5b8ef029faae2bce101acb3a1be875aa785acd916000601ce01d0bbd281089ae99bab0882f0e8a702c997bdd702c1d7c2c301c5c1a58176ebaced41eb8cab1df6bfe511faa6a309b3efbd04f6d0ab02c0ecc96db8d76af9c322a4b31cf0cd14c98548000701ce018ef902000501ce0138ff1ce7250bb307001901ce011d81010100001cb702000bbf27b7098601e8fea3d3b4b54dd4e19be6e74ad881eb8cc518f2d5f9849718aa88fffb830ef880af82c135000601ce0104fdaae580eb02a1d9a2a3a501ade8e1aee35b868eb6fd17000501ce0118eab2bdc508a3bbbf97088ba9f28302cbf284f302c4aa978f01c7919cc51e000501ce01b0b4971e9680b9128d99ef09bde2f10f000501ce01c3bead6eabf36bea8f22c8bf1cf0cd14ded912000701ce01929d02000601ce01bb1ce7250bbf06001901ce011cb602000501ce01fb02000bc927c1098601eac981d999a34e98ab9ddde14b9980c5d0931988aaecc5b118bf9edd93e50f85808df6b72e000701ce0181d5afa7bd02a3d5ace3b301af8081a2855bd5abaa9b16000601ce018080979308aad5b2b10892aee4e502ce92eaf502c6c4b2f901c8bec0931d000501ce01ea95b11eb0a0ff129cfa9909c683870f000501ce01c5d7eb6f8bf56cc7f922e6c91cf0cd14f0df12000701ce0194fb02000601ce01ed1ce7250bc906001a01ce01fa01000504e701ef02000bcb27c3098601eaf1c7daadb94ea5ed9e8f934ba680a4c489198cd5b6ec8318c3bcd698df0f87cceddab52e000701cb0182c4a4c8e702a487e289e901af9ea19fbf5be597c1a116000601cb0184a9a98908ac8de3830893e2fbdf02cecccc8f02c6fcebdb01c8e1948976ebaced42f5dc831eb5c18d12a08dbb09c7d6a531000501cb01c690916f9f8f6cdadb22eccb1cf0cd14f4ad12000701cb0195c102000501cb0139f71ce7250bcb07001a01cb01ee01000604e701cf27c7098601ebc2d3dcd5e54ec0f19ef1f74bbfffe2abf51995aacbb9a718cbf8c8a2d30f8ce6ada2b12a000701ce0184a28f8bbb02a4ecccd6d501afdae19ab35c84efefad16000601ce018cfbccf508aefec4a70896cba9d302cfc08ec302c7eddd9f01c9a6bbf51d000501ce018ce9a71ec081a912a6b3ff09cafce10f000601ce0180dd6fc5c36d809f22f8cf1cf0cd14fbc911000701ce0196cd02000601ce018b1ce7250bcf06001a01ce01d7010100001bcd02000bd127c9098601ebeb99dde9fb4eceb39fa3a94bccffc19feb1999d595dff918d096c1a7cd0f8fb38d86af34000701ce01859184ace502a59f81fd8b01aff98197ed5c94dc86b316000601ce0191a4deeb08b0b6f4f90897ffc0cd02cff9efdd02c8a6968101c9c98feb76ebaced4398aff91ec5a1b712a9c7a109cccfff0585aa9f02c7b9836fd8dd6d938122fed11cf0cd14ff9748000701ce01979302000601ce01951ce7250bd106001a01ce01cc010200001bb702000bd527cd098601ecbca5e092a74ee9b7a0868d4be6feff87d719a2aaaaad9d18d8d2b3b1c10f94ccccceab34000701cb0186eeeeefb902a683ecc9f701b0b5c192e15cb4b4b4bf16000601cb0199f782d708b3a7d69d089ae7eec102d0edb29102c99787c501ca8eb7d71d000901cb01cfe1d303000901cb01affbd50294c8fb6fff91699fff238ad51cf0cd1586b316000701cb01989f02000601cb01a91ce7250bd506001a01cb01b601020000000bdb27d3098601edb5f7e3cee94f91fda19aa34c8dfe9be3b919afaa89a19318e5ac9ec0af0f9cb2ebfaa508db859feadd0589bbced3b702a79b8cbd9901b190a18b8f5ce3f8f9d14e000601f601a6f2b8b908b7d0e893089f84b3af02d29ad5df02cac0b1eb01caf6b3b97490e5d137bad0d51edfc1fd29000901f601b29bdb0294c8fb70b8df69d691239cdb1cf0cd15919d16000701f60199f102000501f6013ac71ce7250bdb07001901f6011b95010100001ad70204040212061712160602013c09040e051ad5020708050c0b1e2f0116011b0b010601041005040000000bf327eb098601f19cbff1c0f150b495a5eafb4da9fb8ed2c13cfda4deeb8b19e3a984f0eb14a9e1caa3d90b85ffa6d4f705c5c994a18102f3d78ace9f01b3fba0ecc75ea28b8e992fa781acef19dae08fc108c8f5afeb08aff6c6e702d7cfe49702cfe5db8301ce96a2c176ebaced37bad0d51f9ec3a50f8ffedd07f68bc304bb9bf30294c8fb729f976baed923e4f31cf0cd15bcc50c8c9505e3a903a0b901c9d169cf3bbf1ce7250bf309cd09b10983038101e701a5694d372321150f0b07050301131a9b010101fa00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1229,2,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block37 (.nil))
      36 3697 0x32d7020009e125d9098602c9daceb4ee9d01c5e9c8d2f5ab41f8c2f0fcb93fb59ec4c99b1591dfc1c38914d48d84d59d0cd7b9a7a89f05e1f791efb1049d938d8db501f5fd85fabb0193cb83c9bd4bc5edecbf2391eec8ad14cd9dfad70783c9a88906ef89fe9d0299e6dfad0295a593a901a98ab99b4cedbcf538ae938919cf94a70fafbfb10886cbef03d4b9e1029989875dd8ad5c98a91dace11cf0cd11ce870880c905efad02d5c301ccf5679b30e51c932609e101b6001901d5013201000501d50130d7020009eb25e3098602ccacc0bec0ff01c7b4a6d8da9942bc8cf2f3b33ff69d9f8ce915a7b4b584a314e9a2e1edff0ce4b9869c9505e7ebb1afdb04a1bdd7b48701f7f990bac90194e2a3bcdf4c93a3daf523b5f088af14e2acd2fd078ae39ba306f68ef0ff029c87c5af0295cb95fb01aab7dce94dbc9ec738e7f4a319e9b4ed0fbf9fdb07f796c903d899eb0294eef15eb8af5ca4fb1dcaeb1cf0cd11e08d0888e305f5af02d8a101cec769cf31971c932609eb01b6001901d50130d6010200002dc1020009fd25f5098602d18cdacfefc901caa19ce38fdf43b5def6aff540eb9af5a08f15ceb3d1e085158fb0a39ac90cfbebe4a08305f2bcd0bd8d04a9a3f6e08101fbbef094af0196f2c3a5e94d9ed1bba323f6d995991588adbedb0797ded1850782e4bfc902a08fb0990299c794ed01acefd08f4eca81c139cff0851a98d5eb0fdbcd8d0885d8af03def9fd0298e9c75fe5995dcded1e80fd1cf0cd1280cb0897c506809902dd9701d1c169cf31f11ce72609fd01bc001a01d201c001000503a70109ff25f7098602d1d0a4d1e6c301cac9e2e4a3f543c3a0f6e1a740f89ad4948515d2de9c86d71593ce9c9fc30cfeb8c4848105f3d3f0b0af04aa92ec81ab01fbf1a5bae5019790e3a3a34dae8fb7e123fdf388b3158cca83c907999781d7078498d6c302a0c991b30299ffcdcf01ad92a4854ed9e1eb39dbb6d71a9df5f90fdee0af0887a6e503dfd9ff0299a1ed5ff8b35de0cf1e86ff1cf0cd1284990899970681b302dddd01d1eb69cf31fb1ce72609ff01b2001901d5012d97010100002cc702000a8325fb098602d2d7b8d5d4b701cb9aeee6cca143dea4f7c48b41929a91fbf115dbb3b0d3fb159c8a8ea9b70d83d283cbfd3c000701d201abf0d6c3ff01fcd69087d10197cda39e974fb4d5c0c9248ca6eee715d497a8f1079c87e2fb07878184b702a1bcd3e7029af0bf9301add7cbf17490e5d139f2c3fb1aa8b6950fe586f3088ac3d103e19a83029a92b9609ee75e86931e93831cf0cd128bb5089cbb0683e702dee901d2bf69cf328f1ce7260a8379001901d2012cc602000603a701892681098602d4a296dbb9a501cc94c0ea88e34486eaf8d8a141b999aed7d315e8b38fc7f115a8e3f9b8a50d8bb8a2f7f731000701d501aebdb6a7fd01fdedaffaf30198a88396c54fe49a85db24a1f4c8b515e192ded307a0b0f4f1078b9dc9a502a2e9f7b5029c99e9b901aebfc7d339000501d5019597f11ab896bf0feec0d908a7ccc703e3ba8902a2899f60d8b55ebeb91ea5891cf0cd12969f0c8c950687b502e0bb01d3bd69cf32ad1ce7260a893b001a01d501d3010100002baf02000a8b2683098602d4e5e0ddb09f01ccbd86eb9cf94494acf989d341c6998dcbc915ecddd9eec315ad81f2bd9f0d8e8582dbf53b000701d201afacabc9a701fe9fe5a1a90198c6a393ff4ff4869ce124a98ebbcf15e5bbf0c907a1e9a5c3078cd1e09f02a3a3d8cf029cd2a29b01aee29bc939000501d201a0dec31abdb6cd0ff1d3fb08a99fe503e49a8b02a2c2ed60ebcf5ed19b1eab8b1cf0cd1299ed0c8c950688cf02e18101d3e769cf32b71ce7260a8b3b001901d2012bae0200060bd001912689098602d6b0bee3958d01cdb6d8eed9bb44bcf2fa9de941ed98aaa7ab15f9ddb8e2b915b9dbddcc8d0d95eba287ef31000701d501b1f98bada501ffb78594cb0199a1838cad50a3cae1f324bedc959d15f2b7a6ab07a692b7b90790eea58d02a4d0fc9d029dfbccc101afca97ab39000501d501c3b2b91acd96f70ffb8de108ae99bf03e6ba9102a3efd761a59d5f89c11ebd911cf0cd12a4d70c8c95068c9d02e2d301d4e569cf32d51ce7260a913b001901d5012a0100050bd00129fd02000a95268d098602d7b7d2e7838101ce87e4f181e744d7f6fb80cd428797e88f971682b2cdafdd15c297cfd6810d9b84e1cfeb36000701d501b3d6f5eff902809befe1b70199ddc387a150c3a38fff24cd8ffbd115fb89ca9707a98398dd0793d6d38102a5c4bed1029eecbe8501b08fbf9739000501d501dabfdd1ad7d7931081b4a508b1bffb03e7fa9502a4e2f361cbd15faf851ec9951cf0cd12abf30c8c95068ed102e3df01d5b969cf32e91ce7260a953b001a01d501fc01000501d501db02000a97268f098602d7fb9ce8f9fb01ceb0aaf295fd44e5b8fbb1ff429497c7838d1686dd97d6af15c6b5c8dafb0d9dd1c1b3e935000701d501b4c5eb91a30280cea587ed0199fbe384db50d38fa78524d4a9eeeb15ffb2dc8d07aabbc9af07958ae9fb02a5fe9feb029fa4f6e701b0b2938d39000501d501e686af1adcf7a11084c7c708b3939903e8da9702a59cc161deeb5fc1e71ecf971cf0cd12afc10c8c95068feb02e4a501d5e369cf32f31ce7260a973b001a01d501da01020000299902000a9b2693098602d982b0ece7ef01cf81b6f4bea94580bcfc94e342ae9784eaf9168fb2aca3d315cef1bae4ef0da2eb80fbe53b000701d501b6a3d5d3f70281b38fd4d9019ab8a2ffcf50f2e7d59124e2ddd59f168884fff907adacaad30797f397ef02a6f1e29f02a095e8ab01b0f7baf97490e5d13afd93d31ae7b7bd108aee8b08b6b9d503ea9a9b02a68fdd62859f5fe7ab1edb9b1cf0cd12b6dd0c8c9506929f02e5b101d6b769cf33871ce7260a9b79001901d501299802000501d501df02000aa7269f098602dc97ecf8b1cb01d0f4dafbb7ad45d1c8febd8f42fc95bea2bd16a9b1ea8bbf15e8a59182cb0db2b7bfd3d935000701d501bbbd959bf30283e1cfbb9d019bede2f0ab51d1f0dfb5258df988bb16a1fbebbd07b5fecebf07a0aca1cb02a9cca9bb02a2e8bcf701b2c7b2bd39000501d501c2bbbf1b86f891109de1d708a7c79d03eedaa702a287e562f8bb60d7f71effa71cf0cd12ccb108b9ff05e3a902e8d52f000601d501c31ce7260aa706001a01d501de0102000027c102000aa926a1098602dcdbb6faa8c501d19da0fccbc345df8afeeec14389959d96b316addcb4b29115ecc38a87c50db5849fb7d73b000701d501bcac8abd9d02849484e1d3019c8c82ede551e1dcf6bb259592fbd516a6a4fdb307b7b6ff9107a1e0b8c502aa868ad502a3a0f5d901b2ea86b339000501d501ce82911b8c989f10a0f4f908a995d303efbaa902a2c08b638bd560ead91f85a91cf0cd12cfff08bbd105e3a902e99b2f000601d501cd1ce7260aa906001901d50127c00102000026eb02000aaf26a7098602dea695808db301d296f38088854687d18082d743b094b9f29516badc93a68715f99cf596b30dbceabee3d13c000701d201bef8eaa19b0285aba4d4f5019ce6e2e6935291a1bbcd25aae0d5a316b3a0b39507bbe0918707a5fcfdb302abb3aea302a4ca9fff01b3d2829576ebaced3bf0d6871b9bf8c910aaaedf08ae80f503f1daaf02a3e8fd63c5a361a2ff1f97af1cf0cd12dae908c0c705e3a902eaed6d000501d20133eb1ce7260aaf07001901d20126ea02000603a701d126c9098602e7a2ffa0f3cd01d7c89993defb47edb386caa9458d9087a4eb1784b082b6f916c199feeacd0de9839b87af31000701d501cdd6b3d7e5028c84aee28b01a0e982baed549ed0c3b326a598fbdd16fcdbe3eb07d49ecbf907bdf483cd02b389a2dd02ac89e58101b89f94eb39000501d501b586f91bf59ab710dff6a108c9b68b03febad102aba683668bdd63e2811ffdd11cf0cd13989708dcb905e3a902f4932f000601d501951ce7260ad106001a01d5010503a701238102000ad726cf098602e8eddda6d8bb01d8c1eb979bbd4895f987debf45b48fa480cd1791afe1aaef16cdf3e9f9bb0df0e9bab3a936000701d201d0a393bbe3028d9bced5ad01a1c3e2b39b54ce9588c526bae6d5ab1789d799cd07d8c7ddef07c290c8bb02b4b6c6ab02adb38fa701b98790cd39000501d201d7daef1c84fae110e9b08708cea1ad0480dad702accef566c5ab649aa7208fd71cf0cd13a38108e1af05e3a902f5e52f000601d201b31ce7260ad706001901d201238002000504fc010add26d5098602eab8bbacbda901d9bbbd9ad7ff48bebf88f2d545db8ec0dcaf179eafc09ee516dacdd588a90df8cfd9dfa332000701d501d2eff39fe1028eb2eec8cf01a29ec2abc954fdd9cdd726d0b4aef91796d2cfaf07dcf0efe507c6ad8da902b5e3e9f902aedcb9cd01b9ef8caf76ebaced3dfaaee51c94db8b10f2e9ed08d38ccf0482fadd02adf7e766fef964d2cd20a1dd1cf0cd13adeb08e6a505e3a902f7b76d000601d501d11ce7260add06001901d50122c10101000021f102000ae526dd098602ecc6e3b4999101daddd59fa8d748f4c78ab89d468f8dbcac8717afd9e9b9ad16ebc5b99c910e8382d8ef9b3c000701d501d6abc8a589028ffcc3e2a701a397c2a1b155bd8aa9ef26ed9bfbe117a7f7978707e2d2b2ad07cbfde99102b7caeee102b0be9cd501baf9dc8776ebaced3ea8c9ad1ca9dbc310ffb6f508d9c6a70485fae502afd8ff67cbe1659dd520b9e51cf0cd13bca308eced05e3a902f9cf6d000501d50135f91ce7260ae507001901d50121f00102000020c902000af726ef098602f1a6fdc5c7db01ddcacba9de9d49ee998df4df47848b92bfad17d6d986958f1791d2fac8db0e9ab5b6f38908db859feadd04de91e7d1830293c2a3bc8d01a5a7e28abb54cf95e4e927ae8588cb1789faa79107efcde88f07d8d3b7db02bbd2d9cb02b4ba9bc701bdb1cfad568af5c337bad0d51cd8fcc10f8ffedd07f68bc3048cdaf70294c8fb68f8cb62cfe520eff71cf0cd13dce108fbcf05e3a902fec501c9d169cf36d31ce7260af709cd09b10983038101e701a5694d372321150f0b070503011320c8010201d900450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 242 0x11b90200050601b30100053a01a9021307110d180b08051103020131090f01100511a51600051901a102640d0308250e2819130401170e000531019f02030000119b07000506019901000506019501000506018b020100001185020108440e030502182803030101010e0511831a00052701f90100050601f70100053e01eb022b050b030a180b0d1008181803090805100510e91600051d01db02440301130517010c21031818050c03030101120510d90203000010d11e00050601cb0100050601bf0100050601bd0100050601b70201000010b5020b25150330250a0108010a0301020e0510b302031c00430101000100
      (by decide) ⟨986, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_19Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block39 (.nil))
      35 301 0x13c902090b021b131e181c1f0109010f00053a01c70100052101b502010000139f020c0d073c0c0a0a03010a2105090902051005139b020300001391021203220f03140418240b051202010e05138f3500051f01f5020f2504141811010618040f030209020308010101140512f11a00054b01dd02190118160c1c0701011916020202050b0302121500051601d302180118026e140506010a0a2c03060e0502000012cd021101110d16020c1e0501040c29090601100512c92c00052901c90100050601c30100050601bf0100051d01b102051e0a010323252e140402010c0512af02030000129d18000506019502010000128d0700052301f3020c0118140424090101010b0d18090a010401120511ef0203000011ef1e00050601d90201000011d702010900450101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block40 (.nil))
      35 305 0x16a1020905012307070210065f151804220a051005169b02030000168f0201000016832300050601fd0100050601bd0100050601b10201000015ad020a0f0119190a0d010c0c301701010e0515ab02120905180b0810010b1801181305030805020502140515a90205000015933900050601f50100053e01f102670b02041816020c0c15032e02110602100514ef1600051d01d90215051a0a0804022f19070c03021204010101120514d70203000014c71e00050601b90100050601ab02010000149f0201000013f902120d3031230b080a010501020c0513f702190104101b0b0a1903151b090d030e0513f50205000013ed021b2a08030c0a0217012f010b07040201100513eb4c00051901e502021701041e0b031719180a0608010e0513e30203000013e102011c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block41 (.nil))
      36 728 0xbfb27f3098601ecfbc593b5dd4efec1dbe79f4bfba28daeed1a000701ce01a98baf8fcf05000701ce01ed84efcfeb05000d01ce01b0e4d8d6fb5ccd8ffce50a000601ce01a0d5e7ed08b5c7a2cf089d80f49b02d9b6e8ff02d1c7be8b01cfa0f2991d000901ce01b3c3dd03000901ce01be9bfb028ea2b772ebff6bf6f123fcfb1cf0cd15cafd16000701ce018adb02000a01ce010bfb02001a01ce01f50101000019bf02000c8727ff098601eee9a3dffeb14fcde19fffbb4cc7bd9088813bcbbb839b8719c2bf85adab13eebeabdead0af7f6b993b705b5b3f4d3f502eb9b98c4ab01b29687a3875daa83e7d92e9d87e3bb19ba81858108be80acab08a5a1ada702dc91b09b02d49a92d701d0f0e9dd7490e5d13698f3d91fd384b10ee3f18107defe9f04c2dc87028ea2b773df9b6ce39524a1871cf0cd15e0d10c8c9505e3a9038de701c9d169cf30811ce7250c8709cd09b10983038101e701a5694d372321150f0b070503011319be0102000019a3020c081e2d020c0d1107180207020706011005199d0203000019930212081b1b1804131508140a0204090e051991028300056601f902230d180f02073006100101260a010e0518f7021205052039010210070d0c0207010e01100518f30205000018d90201000018c7020108041310090418300d0b02070c0301100502000018a902070623070403018e06141701020e090e0518a50203000018996700052101e5020b02160e0c0112065820181605070a05100517e11600055901d70100050601c10100053001bb02321404140f080518080917090c0517b9026b081c08111602080f01300210070e0517b70205000017ad020100001799020c07040218300a0903010510030d0c090709120517930203000017910214021c2f010b08050b010c15030907091005178d6300051b01fd0212041901041418110103070824021601100516fb0203000016dd02242301070e0135060305040102010e05022e00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block42 (.nil))
      36 3513 0x1ff302000b8126f9098602ebbc9b80dfe101da8ac3b3d38748d8ebe6c6ad45f4ba87a4b717a6e8d7e1bd16e2ee9bd2e10dfdd8b4d48b36000701cb01d4c891c6d9028f9593ced701a2d9befc81559ccbd39f16000601cb019f88ffb707dfd8aabd07c98cafe102bdf3bfcd02b6d4b7b101bedef2fb71be91853698f3d91cf39d8729000918910190bb81028ea2b769d8cd63aa83218e811cf0cd13eee70983e905e3a90381a31f000601cb01851ce7260b8106001a01cb01f201000603a0018f2787098601dc9ff1e2a7e949b5a5f68da346cdaef58cb917c4baa7849316ffe9b3ffaf0e8fbccacfa52a000701d501dabeee9ab70291ee83c69901a4a8b5aa8f5688fdbad116000601d501bcd0e1b907e9c5cb9307d2dcf2af02c187e88302b9dfc4df01c0d1beb51d000501d5019b94e71d97fde911c1cbbf099695a104e8a1a702b8f79d6adf8368a7df21b88f1cf0cd14888926000701d501858d02000601d501cb1ce7250b8f06001901d5011f8102000504f201e302000b93278b098602f08ec7c095b301dcef91a6c08549cfdb8cead746e6e2cbaa9517ccf6998e8717888ccd9eb30e94c6f5bbd135000701d201dc97d1e99b0292d0c88cf501a4e3c4ee9356a7f9b3cd16000601d201c589eb9507ecadf98707d5bd85b302c1fbaab702bad0b6a301c196e6a11d000501d201b2a28b1da2be8511c7f2830999bbdd0f000501d201b9e7e96b85b768cda321c4931cf0cd148fa512000801d2019901000601d201df1ce7260b9306001a01d201e201000604eb0195278d098602f0d0ccb8fef501dd96e188cc9349dcf5d899b146f3bcb6b98317d194929381178c9e99edf50e978c8af1e731000701cb01dd8483d0cd029381eab0a301a5818cd09556b7b7b08b16000601cb01c9a6b08307ede2908107d6ed8ef502c2b58bd102bb88ef8501c1b9ba971d000501cb01bde8dd1da7de9311cb85a5099b8efb0f000501cb01baa08f6b98d168e08521ca951cf0cd1492f312000701cb0186df02000601cb01e91ce7260b9506001a01cb01d301000607fd01992791098601dde680cce4af49f7aaeef6e5478cf08cd6df17d9d0849cf51794c1b38cf90e9c96b5de932a000701ce01dedce79fb10293e4aef6ff01a5bc9c949956d6b3a98716000601ce01d1dfb9df07f0cabdf507d9cda1f902c3a8ce8502bbf9e0c901c1fee2831d000501ce01d4f6811db29eaf11d1abe9099eb5b70f000501ce01bb90db6bbf856985c921d6991cf0cd149a8f12000701ce0187eb02000501ce0137fd1ce7250b9907001a01ce01b5010100001e8b02000b9f2797098601dedceff388d94a9efad182f347b2fdce83a917e6a9efabe317a0f698fbbf0ea3e5f680d534000701cb01e1a1fcd5c70294f895e18901a694f3ba9f5784ed9ec116000601cb01deb588a907f4e782e307ddddbebf02c4d5f1d302bda38aef01c2e6dde57490e5d140f7c9f71dc1fed911dae5cf09a3af9131000501cb01bcb9cd6bf8d369bdef21e89f1cf0cd14a4f912000701cb0189bd02000601cb019b1ce7250b9f06001901cb011e8a020006039901a7279f098601dffbaefbb9914ad3e4febddb47e5e4fabee117f7a1d3bfcb17b1bccbb9c70eadfacbd9ad2a000701ce01e4d3c3f38f0296bd9eeec101a78b92c2a757c2e590b916000601ce01efa79be107fab7decb07e39de4c702c6bcf6bb02bf84edf701c3f1adbd1d000501ce01a5e4bf1dd6ff9111e7b2d709a9fc890f000501ce01be9ae56cc5bb6a88f72280a71cf0cd14b3b112000701ce018bd502000601ce01c31ce7250ba706001a01ce01d1010100001db702000bab27a3098601e0cacebfd1ad4aee9a959b8f47ff98d0dcbd17ffddc5c9bf17b9dfe4d8cb0eb384f6c5d934000701cb01e6aca7c1f302979fe3b59d01a7c6a286ab57e1e189b516000601cb01f7e0a5bd07fda08cbf07e5fdf7cb02c7b0b8ef02bff5dfbb01c4b6d5a91d000501cb01bcf1e31de1bfad11edd99b09ada2c50f000601cb018bb16cebef6aaebb228cab1cf0cd14bacd11000701cb018ce102000601cb01d71ce7250bab06001a01cb01070ced01ad27a5098601e0f29ea1ddbb4afbb4e0c9e9488bf2bbebab1883fbbeceb917bdf1b1a88d0eb5ca8bfbef2a000701cb01e798d9a9a50297d185d8cb01a7e3e9e8ad57f19f85f316000501cb0117fbfceaab07fed4a3b907e7ae818d02c7ea9a8902c0ae989d01c4d9a99f1e000501cb01c8b8b51de6dfbb11f0ecbd09aef5e30f000501cb01bfc3d76cff896ac19d2292ad1cf0cd14be9b12000701cb018da702000601cb01e11ce7250bad06001a01cb01a90100060ced01b327ab098601e1e98dc881e54ba384c2d5f748b1fffd97f51890d5a9dda717caa69796d30ebd99cc9eb12a000701ce01e9ddeedfbb0298e4ecc2d501a8bcc18eb3589fd8fbad16000601ce0188d2b8f50882f0e8a707ebbe9dd302c997bdd702c1d7c2c301c5c1a5817490e5d141eb8cab1df6bfe511faa6a309b3efbd31000501ce01c0ecc96db8d76af9c322a4b31cf0cd14c98512000701ce018ef902000501ce0138ff1ce7250bb307001901ce011d81010100001cb702000bbf27b7098601e3d6ec94cab94bf2a486ee9348fe9afff18918aa88fffb8317e38fe2f3df0eccb8cce3b535000701ce01eee899cbe7029b8cba96e901a9edefdabf58fccce6a116000601ce01a1fdd689088ba9f28307f3ded6df02cbf284f302c4aa978f01c7919cc51d000501ce01b0b4971e9680b9128d99ef09bde2f10f000501ce01c3bead6eabf36bea8f22c8bf1cf0cd14ded912000701ce01929d02000601ce01bb1ce7250bbf06001901ce011cb602000504eb01fb02000bc927c1098601e59cfaff86ff4cb4a8ffd7d549bddc97bbaf18bf9edd93e517f7e7e281a90ed992b7f2a32e000706bb01f38692d0e1029d82e5c7cf01ab81d6c4c959ca82d4d716000606bb01b78caeaf0892aee4e507facf86a902ce92eaf502c6c4b2f901c8bec0937490e5d142ea95b11eb0a0ff129cfa9909c6838731000501cd01c5d7eb6f8bf56cc7f922e6c91cf0cd14f0df12000701cd0194fb02000601cd01ed1ce7250bc906001a01cd01fa01000606bb01cb27c3098601e5c4cae1938d4cc1c3cb86af49cab682ca9d47f3ec8bf2c118c3bcd698df17fbf9aed0eb0edbd7cda8b906d89c97c0f736000701d0019db487eafd05000c01d001e2eeeadb04000601d00193e2fbdf04000601d001cecccc8f04000701d001b38eab03000901d001a08dbb09c7d6a507000501d001c690916f9f8f6cdadb22eccb1cf0cd14f4ad12000701d00195c102000501d00139f71ce7250bcb07001a01d001ef010100001bd902000bcf27c7098601e693eaa5aba94cdbf8e1e3e349e3e9d8e7f9488cd5d7cfcd18cbf8c8a2d318849cc7efef0ee0e1f894e506dac3e5958b40000801d00196ccb1d904000c01d001f0f8d09f04000601d00196cba9d304000701d001c08ec303000701d001e4cfaf03000901d001a6b3ff09cafce107000601d00180dd6fc5c36d809f22f8cf1cf0cd14fbc911000701d00196cd02000601d0018b1ce7250bcf06001a01d001d801000501d001cd02000bd127c9098601e6bbba87b7b74ce993ad92bd49f0c3c3f6e748998abdbe9318d096c1a7cd1888ae94bfb10ee3a78dcafb06dbd7cbff9503fcbfd5c689029ec7eed587018ad797aab148d29ec0ef28f7fdc38113e7f186870897ffc0cd06cda5d7ad02cff9efdd028efcc2bd018ffdaff149f3b58525ea85d712a9c7a109cccfff04f6d0ab02c7b9836fd8dd6d938122fed11cf0cd14ff97019b000701ce01979302000601ce01951ce7250bd106001a01ce01cc010200001bb702000bd527cd098601e78ad9cbcfd34d83c8c3eff14a89f79a94c318d8d2b3b1c11890d1addeb50ee8b1b8b7a734000701cb01f890bdbd8d029faab39be301acb38590d55aa6f6bfcb16000601cb01d0b7cbc3089ae7eec10882efbfb502d0edb29102c99787c501ca8eb7d71d000901cb01cfe1d303000901cb01affbd5028ea2b76fff91699fff238ad51cf0cd1586b316000701cb01989f02000601cb01a91ce7250bd506001a01cb01b601020000000bdb27d3098601e881c8f1f3fd4dab98a5fbff4ab084dbc18d18e5ac9ec0af189d8693ccfb0ef080f8d9e931000701cb01fad5d2f3a302a0be9a85ed01ad8bdcb6db5ad5b0b58516000601cb01dd8d9a8d089f84b3af0886ffdbfb02d29ad5df02cac0b1eb01caf6b3b91d000901cb01dfc1fd03000901cb01b29bdb028ea2b770b8df69d691239cdb1cf0cd15919d16000701cb0199f102000501cb013ac71ce7250bdb07001901cb011b9502000601cb01e727df098601e9efa7bebcd14dfab7ea949b4afc9fde9aa118fedff4de8b18b5efdfaa870eff9ff99eed08c1d1c9cd8104ffdffddfcf02a2e5e7da8101aebd8b82e75bb2a49ff947000501cb0118f6b8b7a108a7bdbd8b088fa0958702d4f59cfb02cd9386b701ccc6aafd1e000801cb011eff82d104000901cb01b6dbe7028ea2b771abfb6ac2b523c0e71cf0cd15a6f116000701cb019d9502000601cb01831ce7250be706001a01cb01d701000501cb010bf327eb098601ebdd868b85a54ec9d7aeacb74bc8bae0f3b53bcbbb839b87199893cafbe713eebeabdead0ae5e3e9a2e305b5b3f4d3f502eb9b98c4ab01afeeb9cef35c8f988aed2e9d87e3bb198fe3d4b508aff6c6e70897c0ce9302d7cfe49702cfe5db8301ce96a2c17490e5d13698f3d91f9ec3a50ee3f18107defe9f04bb9bf3028ea2b7729f976baed923e4f31cf0cd15bcc50c8c9505e3a903a0b901c9d169cf3bbf1ce7250bf309cd09b10983038101e701a5694d372321150f0b07050301131a9b010101c800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1229,1,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_19Block43 (.nil))
      36 3675 0x32d9020009e125d9098602c2998fbee6c101c1a8d68c8aa740b89cd9ae8d3dfca78dffd714d48d84d59d1497eea9f9c10cb2bb82e6ab05d18f98c5e50490e980f7b901f0afddc1f701909cd1dae14bc5edecbf22abb1f79114cd9dfad706ef89fe9d06db86b6c10299e6dfad0293b0fa9101a98ab99b4cedbcf538ae938919cf94a70fafbfb107ef8ebb03d4b9e10292d5b35dd8ad5bc7911dace11cf0cd11ce870880c905efad02d5c301ccf5679b30e51c932609e101b6001901d20132d802000504f90109eb25e3098602c4e3a89af68b01c2eee4f6c6ed40faa1d297cf3ebbe8a5c9fd14e9a2e1edff14acc6a9878b0cbf94edf59905d6f29ad897049586f9fcb301f2a688f2dd0191b0b8c4eb4c93a3daf522cecab4fb14e2acd2fd06f68ef0ff06e1f6e68b029c87c5af0295cb95fb01aab7dce971be918538e7f4a319e9b4ed0fbf9fdb07f796c903d899eb0294eef15eb8af5ca4fb1dcaeb1cf0cd11e08d0888e305f5af02d8a101cec769cf31971c932609eb01b2001901d20130d70200050bc70109fd25f5098602c9b5d4daabdd01c5d3b2e9b3eb41f190f8bbf93fae90e9cfdb158fb0a39ac914d1e4dad2dd0cd683aedcdf05e1a4b892f1049cd6ba9ef501f5e1bdb0fb0193babeb6fd4d9ed1bba3238df6bded1588adbedb0782e4bfc906eea7bbdd02a08fb0990299c794ed01acefd08f72000501d501cff0851a98d5eb0fdbcd8d0885d8af03def9fd0298e9c75fe5995dcded1e80fd1cf0cd1280cb0897c506809902dd9701d1c169cf31f11ce72609fd3b001a01d5010510bd012d99020009ff25f7098602c9f7d9d3959f01c5fb82cbbff941feabc3ead33fbaead4dec91593ce9c9fc314d5f6a7a29f0cd8c8c492f536000701d2019dc2ec86a701f692dfd4a90193d88698ff4dae8fb7e12394fbb0cf158cca83c9078498d6c306efd7c59f02a0c991b30299ffcdcf01ad92a48571be918539dbb6d71a9df5f90fdee0af0887a6e503dfd9ff0299a1ed5ff8b35de0cf1e86ff1cf0cd1284990899970681b302dddd01d1eb69cf31fb1ce72609ff79001901d2012d9802000603a7018325fb098602cafbe3c4e8a301c6caa28fd8954298e0dac8873fd49eaafca5159c8a8ea9b714de99c0c1a30cddd2eeffa131000701d5019f9bcfd58b01f6f5a49b8501949395dd834dcd8bb0dd23a38596931595838da507878184b706f2b7d8a302a1bcd3e7029af0bf9301add7cbf17490e5d139f2c3fb1aa8b6950fe586f3088ac3d103e19a83029a92b9609ee75e86931e93831cf0cd128bb5089cbb0683e702dee901d2bf69cf328f1ce7260a8379001901d5012cc7010100002bd502000a892681098602ccc1f2afa4e901c7c191b5fcbf42c0b0bcd4953ffaabeca8ef15a8e3f9b8a514eacea6afe90ce5a2afa1e33c000701d201a1e0e58ba101f8898b858f0194ebed83894dfbc5a69723b893eeb915a1d8dbef078b9dc9a506f6c7f4e902a2e9f7b5029c99e9b901aebfc7d339000501d2019597f11ab896bf0feec0d908a7ccc703e3ba8902a2899f60d8b55ebeb91ea5891cf0cd12969f0c8c950687b502e0bb01d3bd69cf32ad1ce7260a893b001a01d201d401000603a7018b2683098602cd83f7a88eab01c7e8e19888cd42cdcb8882ef408785d7b7dd15ad81f2bd9f14eedff2ffab0ce7e7c4d7f931000701d501a2cd96f2d301f8baada8bd019589b4e58b4e8b83a2d523bf98e19b15a5f5a0dd078cd1e09f06f7f7feab02a3a3d8cf029cd2a29b01aee29bc939000501d501a0dec31abdb6cd0ff1d3fb08a99fe503e49a8b02a2c2ed60ebcf5ed19b1eab8b1cf0cd1299ed0c8c950688cf02e18101d3e769cf32b71ce7260a8b3b001901d5012baf010100002ac302000a912689098602ceca8692caf101c8dfd0beacf742f59aea8efd40ad9398e4a715b9dbddcc8d14fb94d8edf10cefb784fabb3c000701d201a592aca8e901f9ce9492c70195e28c8b914eb9bd988f23d4a7b9c115b2caefa70790eea58d06fc889af102a4d0fc9d029dfbccc101afca97ab39000501d201c3b2b91acd96f70ffb8de108ae99bf03e6ba9102a3efd761a59d5f89c11ebd911cf0cd12a4d70c8c95068c9d02e2d301d4e569cf32d51ce7260a913b001901d2012ac20200060d960195268d098602cfce90849df501c9aef082c593438fd080ecb140c6c6ef828315c297cfd6811583b7f28cf50cf4c1afe6e731000701d201a6eb8ff7cd01fab0d8d9a301969d9bcf954ed8b9918b23e2b19f8515bb83f9830793d6d38106fee8adf502a5c4bed1029eecbe8501b08fbf9739000501d201dabfdd1ad7d7931081b4a508b1bffb03e7fa9502a4e2f361cbd15faf851ec9951cf0cd12abf30c8c95068ed102e3df01d5b969cf32e91ce7260a953b001a01d201fd01000601d20197268f098602d09094fd87b701c9d6bfe4d1a1439ceacc9b8b40d3a0da90f115c6b5c8dafb1587c9bedcb70cf786c59cfd31000701d201a7d7c1deff01fae1fafcd10196bae3b1974ee7f78dc923e9b691e715bfa0bdf107958ae9fb078098b7b702a5fe9feb029fa4f6e701b0b2938d39000501d201e686af1adcf7a11084c7c708b3939903e8da9702a59cc161deeb5fc1e71ecf971cf0cd12afc10c8c95068feb02e4a501d5e369cf32f31ce7260a973b001a01d201db01000601d2019b2693098602d1949eeedabb01caa5dfa8e9bd43b79fe2f8bf40ecd4b0aecd15cef1bae4ef158fecd7fbbb0cfc90f089a931000701d201a9b0a5ade301fbc4bfc3ad0196f5f2f59b4f86f386c523f7bff7ab15c7d9c7cd0797f397ef0782f8cabb02a6f1e29f02a095e8ab01b0f7baf97490e5d13afd93d31ae7b7bd108aee8b08b6b9d503ea9a9b02a68fdd62859f5fe7ab1edb9b1cf0cd12b6dd0c8c9506929f02e5b101d6b769cf33871ce7260a9b79001901d201299902000601d201a7269f098602d4a0bcc3d3c701cc93bdf5b2914486bfa790db41b8efb387e115e8a59182cb15a8d6a3d8c70d8baff0cead31000701d201aebad09a8f01fdec8d97c10198a7a1c1a74fe3e6f1b924a1dda7f715e184e4e107a0aca1cb078b9983c702a9cca9bb02a2e8bcf701b2c7b2bd39000501d201c2bbbf1b86f891109de1d708a7c79d03eedaa702a287e562f8bb60d7f71effa71cf0cd12ccb108b9ff05e3a902e8d52f000601d201c31ce7260aa706001a01d201df01000601d201a926a1098602d4e2c1bcbd8901ccbb8dd7be9f4493d9f2bfb541c5c99e96cf15ecc38a87c515ace7f0a8890d8df58684c331000701d201afa78281c101fe9dafbaef0198c4e9a3a94ff3a4edf724a8e29ad915e5a1a9cf07a1e0b8c5078cc98d8902aa868ad502a3a0f5d901b2ea86b339000501d201ce82911b8c989f10a0f4f908a995d303efbaa902a2c08b638bd560ead91f85a91cf0cd12cfff08bbd105e3a902e99b2f000601d201cd1ce7260aa906001901d2012701000506ce01000aaf26a7098602d6a8d0a6f9cf01cdb1fcfde2c944bba9d4cbc341ebd6dfc39915f99cf596b315b99cd696cf0d95c4c6a78533000701d501b1ec97b7d701ffb196a4f901999dc0c9af50a1dee3b124bdf0f2ff15f1f6f89907a5fcfdb30790d9a9cf02abb3aea302a4ca9fff01b3d282957490e5d13bf0d6871b9bf8c910aaaedf08ae80f503f1daaf02a3e8fd63c5a361a2ff1f97af1cf0cd12dae908c0c705e3a902eaed6d000501d50133eb1ce7260aaf07001901d50126eb0101000023c302000ad126c9098602df8ba4acfbb101d2d3c981b0b7469bedd5e5bd43c3cdfcbfe716c199feeacd15ffc7ecdeb10dc0dcb2bffb3c000701d501c09ee695a90285f6dcfe87019d9484cbd152a8fca7cf25b5c4928116b9dc8ae707bdf483cd07a88acbb102b389a2dd02ac89e58101b89f94eb39000501d501b586f91bf59ab710dff6a108c9b68b03febad102aba683668bdd63e2811ffdd11cf0cd13989708dcb905e3a902f4932f000601d501951ce7260ad106001a01d501c201020000238102000ad726cf098602e0d1b397b7f701d3cab8a7d4e146c3bdb7f1cb43e9dbbdecb116cdf3e9f9bb168bfcd2ccf70dc8abf2e2bd3b000701d201c2e3fbcbbf02878ac3e891019decdbf1d752d7b69d8925cad2eaa716c6b1d9b107c290c8bb07ac9ae7f702b4b6c6ab02adb38fa701b98790cd39000501d201d7daef1c84fae110e9b08708cea1ad0480dad702accef566c5ab649aa7208fd71cf0cd13a38108e1af05e3a902f5e52f000601d201b31ce7260ad706001901d201238002000504fc010add26d5098602e297c281f4bd01d4c1a7cdf98b46eb8d99fdd9448fe8ff98fb16dacdd588a91698b1b8bbbd0dcffbb384ff32000701d501c5a99181d502889eaad29b019ec5b397dd5385f092c325dfe1c2cd16d387a7fb07c6ad8da907b0ab84bd02b5e3e9f902aedcb9cd01b9ef8caf7490e5d13dfaaee51c94db8b10f2e9ed08d38ccf0482fadd02adf7e766fef964d2cd20a1dd1cf0cd13adeb08e6a505e3a902f7b76d000601d501d11ce7260add06001901d50122c10101000021f102000ae526dd098602e49fd5e59ac501d5dfe6d6a9c3479ff7c7b8c144c2d0abd4b316ebc5b99c9116a8f7eaf9c50dda9088ddd73c000701d501c8dad89f9d0289e3b3dfd3019fbbd29fe553c3e884bb25fbf58dd516e3f9bbb307cbfde99107b5ebaac502b7caeee102b0be9cd501baf9dc877490e5d13ea8c9ad1ca9dbc310ffb6f508d9c6a70485fae502afd8ff67cbe1659dd520b9e51cf0cd13bca308eced05e3a902f9cf6d000501d50135f91ce7260ae507001901d50121f00102000020c902000af726ef098602e8f282a4d09701d8c4b4c996c14896e6eddceb45b4f8efda911791d2fac8db16ce969cc5970df0fec9c59d08c1d1c9cd8104d0aa98c1df028d9ee89df101a1c5d891f754cf95e4e92e9d87e3bb1789faa79107d8d3b7db07c29c809702bbd2d9cb02b4ba9bc701bdb1cfad71be91853698f3d91cd8fcc10ee3f18107defe9f048cdaf7028ea2b768f8cb62cfe520eff71cf0cd13dce108fbcf05e3a902fec501c9d169cf36d31ce7260af709cd09b10983038101e701a5694d372321150f0b070503011320c8010201d900450101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_19Block45 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1217,1,false⟩],1219,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1223,1,false⟩],1225,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1239,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1215,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1201component_19Block10 (.cons rankEight1155Head1201component_19Block16 (.cons rankEight1155Head1201component_19Block22 (.cons rankEight1155Head1201component_19Block32 (.cons rankEight1155Head1201component_19Block38 (.cons rankEight1155Head1201component_19Block44 (.nil)))))))))))
      17 2875 0x803ad01bdc6e2ffb0ef01bec488999da93fc1adb389e313000609eb010603b30113f2cff8adef06003309eb01ced5e0ef04003108b4013803ad01ed01000503ad01b101000903ad01bf8cf1e9edb501bfbaf7bfc1d33fe8fd9595f11300060cff010603b3010614a101320cff010514a101310bc8013803ad01b001001203ad01c4fab4a3bfd301c2fcd2c8bfe540fef0edbff73ec0a0eeb5f514eae0a4e7a71f000704e101c086c9a4b105d7a5f2e1ff0495acede1bb01f2b7a6a0d50191bae3e0b34c98d8e9ad22d185bbc314e3e9d6f506f6cdf2a731000504f8010503b2010501d501240587015c98a903003b03ad010d06be01c6c592a9a4c101c3f6a4cbfca741a7b6eed48d3ee7a08b91d714f7e083db9d1f000707f501c7ece8d0ab05daebd2bbe50497f9cdc5b901f3cec693f7019295c3d8e14cc89daebf22e6d3959114f0e58cd706faf7849d310005088c0106089b0195a593a9040024089b015c98a903003f06be010b01d40102c5be8caf9c9101c3a5a182ddd7418cb5d69f9d3ecda3a7f18714ef8be2d0ad14b29ead9f910cc2d3eeb09b05d8bdb295f504969bfa908901f2e9e687a70191d98a84b14ca8c8a6ef22d8a0eee114e893dc8706f886c9ad06e3e8ec915d000510f7010501d50101a6f5a1874befbdc937d1e0ad19a594c30f96a5f507f9b2ab03ceb9e50295bca35cbee15cabc327001b01da012601001c01da01eb0100070f9c011201dd0108dcedc1b5ff06000c01d70102f4a4c0bcd506000701d101dfafc0a4b305000601cb0165c491cadd05000501c6012fb0eecdc505001401c1010512cd010504e9014c01b7012801001b01b70136cb011bab023d89fec9f9f909cf25c7098614adffc3a8d30c9bccc1fee505c6dcfb8b8b048999c0d4f701ecf4a983d9018e92cbe8cf4abac08c9121ec85ee9f14a79d8ef906e2b4afd306c19cddc90295def4c3540006119601a6d2c5f54bdfd9fb37c697a7199ff3a90f9391ff07f7dee103cdd9cf029582c95cabc35a9e9f1cf6cf1cf0cd11adc907f1e705e4c302d0cd01c9fb679b308b1c932109cf44001901d5011ba50103000035af08000801d70102c8d59bcdd8e901c599c3e1e8bf41ddebf5f8953f9bcaafd4ef158998e59ca52000070de201d2a8bcdde305dfccca93ad049bb8949fa101f599c3b18f01938fa8b7894d8882f2972383d2e2b915829887ef0780ddada531000a0de2010501d801250de201e59102000601dd01160ab6011c01dd01ae01000604e9013591020004001201dd0108e2a6a697e506000c01d70102f68ce287f706000701d101e0baee84e105000601cb016683bdd3cf05000501c6012fceb6afc705001401c101050ddf010504e6014c01b7012801001b01b7013590011acf023db08c8ba6c309d525cd098614bad9aeb7c10ca39c82a1a705ca98afc9a9048bded68b8d01ee888fede3018eeba38ed54ae8fa81cb228194c6c514b3f2ddc306e6d0f4c106c5a4c8b302978c989154000707a201bac1d74c8efaf937e8eb9d19afd3d30f9ccbe507fcd8bb03cff9d50296afb35ce59122000707a201f0cd0200190e8a01cd0100180e8a01c80104000032d70208000701d40102cf89b29bbcf101c985d1aa8af74381f0b8d8fd40b9aad9a2a715bde3c8b68d2000070e8a01f1eef8a0bb05edf89fb1d504a5faa88ae901f9fdb590c70195feb9bd911d00060e8a01db87cbc10400060e8a01929b8f8d04000a0e8a010501d501160e8a0186cbef0300060e8a0189875f9bc15dd8ad08000602a501160e8a011c02a501d6010203000503ed011202b90108ed97efdbb106000c02b30102f9dda59ebb06000702ad01e2d1c9c5bd05000602a701678295e5b305000502a2013089c5f3cb050014029d01060e8d01acf5c7b7040005029301060e8d018efcc2bd040005028e01070e8d01cadb8b78e2f2810700050e8d0190e5d14cedbcf54b8dacf949f3b58538ae93891300050e8d0198f3d928a0fbab0700050e8d01daf79b19cf94a71984b9d318d191d71893e3cd17cdabb1179cfadd1b003101c8013a09e109cd0500180be501bb010201020209060110020e100906130606020112053dfca78dffd709e125d9098614d48d84d59d0cb2bb82e6ab05d18f98c5e50490e980f7b901f0afddc1f701909cd1dae14bc5edecbf22abb1f79114cd9dfad706ef89fe9d06cdb49e870299e6dfad6400070dec018ab99b4cedbcf538ae938919cf94a70fafbfb11300050cb501d4b9e10300050cb501d8ad0200070cb501f0cd0200190dec01cd0100180dec019d010303000a01010e01d601bfcfade5d3c701bfe2e8a3b2913ff6a2e190db13000606e8010601dc0113ff84de9cb506003306e801d2e5fdb504003106e8013801d601f301001001d601c7cda59181b901c4c7fcd780ef41c2d49d80a53f81b7fa9b9f1580bda8deb51f0007038a01cd8b98b8d305dd9cae82bd0499d98892f101f4b48fabbf0192d2bcb3d91d0006059201f594bd8904000603a601fdeabfb504000503a1010603b0019698e1e1040016059201fead8903000503db0196e9b15cf8bb5cbee109003d01d6010b01d40102c999d6ccf18301c5c2cdc7ddb541ebc4c2c9e73fa8dfec85c5158dcaced79714cbdfa0e3e90cd4f9c8e7c105e0e5e6f4ef049ca8c2f7eb01f5ccccfca50193adfafde34ba7a5c183238af8daf314c4f2fabb078298929706eca6a8e90298f4ddb962000501d50101a8c684ef4cceb0e13897aca519c4e5cb0fa9a3ad0883aaf303d2fc9d029897ab5db2b95cf8bb27001b0285012601001c028501f1010103000508e0011202880108e49089a5d706000c02820102f6dad8b79d06000701fc01e0e9ced4ab05000601f6016698ddf7e505000501f1012fd8abeb8d05001401ec0106b29af0cf0500050594010a01e201050594010501dd0101a3d296c305000505940177e7a48774f1c6f90800050594019ee8b34ab0fecd4a82e7b737f4bbbf36c687c136a498d317003501b7013201001b01b70134d3011aab023dbcf0c187e109d525cf098614befaeb82cb0ca5e3a6cead05cbad91c6c3048ccbe29a8f01eeb9db97c1018f8983c1a74af8c4f1b922889fa7f714b892e4e106e886a1cb06c6d2fcb10297c6a9bb0290dea5c501a7ddb2bd4c9ee8b337f4bbbf19b4f8910f9fe1d707e5b7f703d0daa7029083cf5cf8bb5ad6c51d88d51cf6cf11b8b307f6dd05e89102d29f01caf9679b30a91c932109d5019e001901d5011aa901030000329f08000801d70102cfcf9886bddb01c9afc1d0d89d438feb9af2df40c6e183d9ad15c2a0abf38f14ff90d7dff10cf4c6cdc58905ef94bac2a704a6ecef978301fab1be968d01969dd8c0bb4ce39c8ddb23e2bfdecb14f893a6d30793d9c68f06fdb18cf1029eb1dec162000501d80101abead2a74e8dc8a939a3c68d1a84c2e30fcfc1d50888a2c503dc89c50299c3cd5f9bc15debef27001b0298012601001c0298019e010200000000328502000b001202980108ef83f58d9b06000c02920102faabfcaf89060007028c01e380e49c9f0500060286016797d0bbb10500050281013093c7d7b905001401fc0106ba92eeb306ae9ef1dd0a000a01f201028fb4fb9f05000501ed0101a59dafd701a2ecc9f978fc868b7682d8f574a8fdfb4cfdbe874b8dacf94a82e7b738b9f1e33789e59d36a498d328a9acd927abc8a726e2ffa919d4bfad1984b9d342003101b7013601001b01b7013284011983023e899bb3dcbd09e125db098614d8b3e6c9bf0cb585bdc5d905d2a5b39fd70491d794c1f301f0e1e6b59d0190bad786ab4bd5cc89b522b2c5bebb14d1c3a5bd06f0c18cbf06cee4aacd029aa1b8ef0293b0fa9101a9add5a94cfdbe8738b9f1e319d4bfad0fb2d99b07ef8ebb03d59bab0292d5b35debef5bc7911dace11cf6cf11ce870880c905efad02d5c301ccf5679b30e51c932109e109cf09b10983038101e701a5694d372321150f0b07050301131982010401bb001f0101000100
      (by decide) ⟨607, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1201component_19_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1217,1,false⟩],1219,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1223,1,false⟩],1225,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1239,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1215,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1201component_19Block45 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1217,1,false)] 1219 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1223,1,false)] 1225 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1239 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1215 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1201component_19_closed hcut01 hcut02 hcut03 hcut04)
