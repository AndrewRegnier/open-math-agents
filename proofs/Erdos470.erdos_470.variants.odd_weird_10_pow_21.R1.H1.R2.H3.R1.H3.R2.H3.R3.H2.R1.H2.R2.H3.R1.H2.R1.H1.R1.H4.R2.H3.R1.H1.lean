import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R2_H3_R1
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
  private theorem rankEight1155Head1277component_07Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2137 0x1070081000da32aff09861492b382cca50993fff5c5cb06dbbbd699b70386d5a7979901eab397c18f7ae3fa83d137e7cededf21be95d2b90b94dcc6930a8c9d96ed09aaf4f1c503aedf87cf038ea6fb9701eefde3c175bceae75a000501b20191fbf703001101b2018f9acf5a82f727f6a317fa950c000811e401c901000b01b201a301001a01b201b9010100000fad02000dad2b89098614a1c9c5e88b099af2f1988506e0c397a2d90388fbd0b2d701ebe3e3b8817bc0ba979f3891d4d0b121d7b2e3b70b9d90f6bd0a93eadcc309b1f98eeb03b1a3c9c10390d384f901f0b1e9af7695aba95e000501c801abd89903001101c8019086c15a82f72894ad188c9b0c000701c801b8cd02000b01c801ad01001a01c801ac010200001c01130604101c130431040f04020e1400070394010f9d02000db92b95098614b3e4c9d69f09a396b8e1b106e6cc98c7b5038bdce8a0bb01edb7d893bd7cafbaaee338c48ef2ad21f5d5de9b0ba79cca890a9cfafcf709bab1b1ff03b4a8fefd0393bb90d501f289f0b376ffc5c559000501b201cac6f503001201b20187fd5a82f728b8b918a1ef0b000701b201bbd902000b01b201b901001a01b2019c010200000f9b02000dbb2b97098614b6e98aa8cd09a4c784d8a306e7cdd8e2ef038c97d6f2e101eddb80f8877cc1fab2d938ccc3a2d721fadbc8810ba8f3edab0a9ebdd7d509bbe5b7ed03b4e9f2c70393f792cf01f2adf1c977919f9f5e000501db01cfd9af03001101db01919dc75a82f728bebb18a5bd0c000701db01bc9b02000901db01200dbb03001a01db019a0102000001031206150201117a0203180f0b110401011200000005060301020101090916205a1d01182a0502122e000a0eb5010dc52ba1098609abba80aadd06ecd599ec91038ebe808e9f01ef8bcceef97d9ebac6a738f6c994a92293f8d8ff0bb1a89dd50aa68b9dab09c2e9d59303b7aeb4b90396a39cb101f3e1f7b777e9dfe14f000501a901e9b5d103001201a90189b95a82f728dcc518b7c30b000701a901bee502000b01a901c501001a01a9018d01000606ce01cd2ba9098609b0fcb086a506f0db9ad9f90390a9bad7b701f098f081a17de8bad5ff39989ad5d122a89080970bb885aadd0aac9688a309c8b9eccb03b9b282e1039893a49901f4f1fc8f78b0c6c940e08ddd22fdffb956001101ac0192dfe15a82f728f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001901ac010f8302000502d501fd02000dd32baf098609b58e93eafb06f3dfdbaca70391da86cea901f182eaaeff7e9ffae1e139b1b7e6cf22b7a1bdc90bbd8b94c30ab0de98bd09ccd5fe9503baf4ddbf0399c7aa8701f5ddffd178e5d3d752000501a9018db6e703001201a901a0bf5a82f72986d318d0e50b000701a901c2b302000b01a901d301001a01a901fc01000602d501d92bb5098609b99ff7cfd106f6e49bfed503938ad2c59b01f1ece4dcdd7ed7baedc339cad4f7cd22c6b2fafb0bc290fea90ab5a6a8d709d0f28fdf03bcb7b89d039afbaff501f6ca8393799ae0e54e000501ac019cee9503001101ac0193e19d5a82f72998d918dbcf0c000701ac01c3f902000b01ac01d901001a01ac01f501000508f201ef02000ddf2bbb098609bdb1dbb4a706f9e8dcd1830394bb9ebc8d01f2d6df8abb7f8efaf9a539e3f288cb22d5c4b8ad0bc796e88f0ab9eeb8f109d58ea1a903bdfa92fb039cafb5e301f7b686d579cfedf352000501a401aca5c303001101a40194a1fb5a82f729aadf18e6b90c000701a401c5bf02000901a4011f0ddf03001a01a401ee010005059a010df12bcd09860782f69ec88d0398cd82a0e301f594ce93d50180b5bb9ccb3aafc9bbc52382f8f0c30bd6a8a5c10ac7c6e9bf09e1e2d68703c2c2a39503a0cbc7ad01f9fa919b7aef959d4a000501a401dacbcd03001101a40195e4955a82f729e0f11986f70c000701a401ca9102000b01a401f101001a01a401d9010005058f010df72bd309860785fadf9abb0399fdce97d501f5fec8c1b30180ecfba8ad3ac8e6ccc323928aadf50bdbae8fa70acc8ef9d909e5fee7d103c484fdf303a1ffcd9b01fae694dd7ba4a2ab4a000501ab01ea82fb03001201ab01a4f35a82f729f2f71991e10b000701ab01cbd702000b01ab01f701001a01ab01d301010000010700810ecf02000dfb2bd709860787fddfd1af039af3abbca101f6c59a8ac7018191fbb0993ad9cfad97239c9681c10bdedcd5eb0acf94af9509e8e6f3ad03c586e58703a2f7d18f01fbae97897bc7d5df40e08ddd23f4a7ef11d4b2a563000e01a701d0875a82f729fefb1998fd0b000701a701ccdb02000b01a701fb01001a01a701ce010200000ecd02000dfd2bd909860788ff9fece9039bae9a8ec701f6e8c2ef910181a4bbb48f3ae283ddc123a19beba70be0b3f98d0ad0d789f309ea9af99b03c5c7d8d103a3b3d38901fbd2989f7bd9afb940e5d5e723f9baa911d5f4bf5f000d01990196e5d15a82f72a84fd199ccb0c0007019901cd9d0200090199011e0dfd03001a019901cc01020000000e892be50986039e8fb1fcab01f8bcb7cacd018293bbcbd33b94bdffbd23bfbee68b0beabfccd90ad9e7aaa7320006019301c8cd8e8d01fdaa9fa37cc3c9d5419da6cb2498a98511e58ac319000d01930197e78d5a82f72aa98919b29f0c000601930103d0a90300090193011c0e8903001a019301bf01010000000e932bef098601f9ed83c1bf0182effbdfa13bbec3f18f23d8dbf7890bf2f3fd830ae1b4effd07cba1cdf303cb91cfff01fedea5917d9c8a9741cbd4c924b285a711f1dcf109a081fb049a989502c2f4f30198d2ff5a82f72ac79319c4a50cee9106bee102f9cf01e2c976d735f920af1b0e930ae509fd0983038101e701a5694d372321150f0b07050301130eb5010100000ea90204142c1010030b0101010a050ea7020301ab003b0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block0 (.nil))
      27 2341 0x110c010f031e180f0404151903020d04030101011400000009040c01491503200d03150101020e2700050101070c820100000cc12a9d09861fd1babab99112fdd6a388d708d0b2ed83f906a9f28bd89d02f090f9d6d301dcf0c980e573d9b8c3bb34cbc89ed51fc6f892b30ac2a8869109c1d8b8ef08e5fed2b70395f2e8a502f7aa9bbd01f3c4f1e359000a0dbf01f39502000a0ef501a2deb903000501bc0186f9a570eec325cfc120b9e516c9a70f000701bc01b5e302000601bc01c520af220cc106001a01bc01d101000502f501c702000cc72aa309861fe0d0fdd4f71386e3e4ffe108d4c4d0e8cf06acf6ccaacb02f1c1c5cdc501dddac3aec37490f8cf9d34e4e5afd31fd689cfe50ac7adeff709c6a0c98908ea9ae4810397b5c38302f8dea1ab01f4b9dbb55a000a01b90184eee903000901b901a5a28f03000601b901ba8371a4d525e1c720b9e516d4910e000801b901b501000601b901e320af220cc706001a01b901c601000604c501c92aa509861fe5d8bede991389e8a5d28f08d5f59cdfc106adf88cc68502f1fcb49feb01ddfdec938d74a3b8d39334ed99dffd1fdb8fb9cb0ac985939909c7e3a3e708ebcee9ef0397f6b6cd02f99aa3a501f4e0d3fb56000a01bc018ae28703000901bc01a68e8103000601bc01cfcd71b6db25e7c920b9e516d7df0e000701bc01b7fb02000501bc013eed20af220cc907001a01bc01c30101000010bd02000ccd2aa909861fefe7c0f0dd138ff1a6f6eb08d8d6b4cda506affb8cfcf902f2f291c4b701dec4bddca174c8b8daff34fe82c0d11fe59b8d970accb3d9dd09cae8d9a308eeb6f5cb0398f89de102fa92a79901f5aec58760000a01d00196c8c303000901d001a7e5e503000501d00187fae171dae725f3cd20b9e516defb0f000701d001b98702000601d0018120af220ccd06001a01d001050ede0171070f0f2a16141e0f0103060c0d000804c801b302000cd32aaf09861ffefe848cc31398fee8edf508dce898b1fb06b2ffcdcfa702f4a2ddbba901dfaeb889ff74fff8e6e135979fd1cf1ff4accac90ad1b9c3c309cfb0e9bd08f2d38795039abaf8bf02fbc6ad8701f6a3aed95a000a01b901a8a29d03000901b901aaa9bb03000601b901bbbf7290f92685d320b9e516e9e50e000701b901bad902000601b9019f20af220cd306001a01b901b20100050d8e010cd52ab10986208485c595e5139c83a9c0a308de98e4a8ed06b4818deae102f4ddcc8dcf01dfd1e0eec97592b8ead7359fd481f91ff9b2b4af0ad390e6e509d0f3c49b08f4878d83039afbec8902fc82af8101f6caa79f57000a01b901ae95bb03000901b901ab95ad03000501b90188d18972a2ff268bd520b9e516edb30f000701b901bb9f02000601b901a920af220cd506001a01b901af01010000000cdb2ab7098620939c88b1cb13a590ebb7ad08e2aac88dc306b785cebd8f02f68e9884c101e0bbdb9ca775c9f8f6b935b8f192f72088c3f1e10ad896d0cb09d5bbd4b508f8a39ecd039cbec6e702fdb6b4ef01f7bf90f15d000a01d001bfef9503000901d001add98303000601d00191e772d991269ddb20b9e516f89d0e000701d001bcf102000601d001c720af220cdb06001a01d001a5010100002902031a1810080a09050c1f04010f0405011218000702fc01109502000ce52ac1098613b4a7aed39308e99dc3dffd06bc8d8fc6b102f8b4c19fff01e1eca7939976a6b98a8735e2f784c920a1e182df0ae0cb80f509dd899a8b08ffa7bbf3039f8388d902ffe2bed101f981ebcf55000902fc0125ddafab04000901b601b1f4bd03000501b60189fdd973b3af26bbe520b9e5178aa30f000701b601bfcf02000501b6013ff920af210ce507001901b601109402000905e7010cf92ad5098613d2d4b58adf08f783bb84f106c69c91d8f502fd8193d6fb01e4cdbf80fd77dfb9b1a336b782e7ed20d49ba4db0af1b3e1c909eca4a5b7098daff6bf03a48c8cbd0384bad29501fc87a18b72c98f8555000501c6018184dd03000901c601baabb103000501c6018bd5bd74e7eb26f7f920b9e517aeaf0f000701c601c58b02000601c601dd20af210cf906001a01c601f5010100001b11094e07240619080e0007078b010fed02000cff2adb098613dbe1f781e908fb959ee9c706c9a0d2aba302feb1dfcded01e5b7b9aedb7896f9bd8536d09ff8eb20e3ace28d0af6b9cbaf09f0ecb5d10991cc888903a5cee79b0385eed88301fcfc8add55000a01b60191dcfb03000901b601bcef8703000601b601969b759dfd2789ff20b9e517b9990e000701b601c6dd02000501b60140fb20af210cff07001a01b601ec01000501b601e702000d832adf098613e1eaf8a6c508fdf6b6d7ab06cba3d2e29702ffa7bcf2b901e5fe8af7ef78bbf9c4f136e188d9bf20edb8b5d90af9e891f309f3f1eb8d0994b493e503a6d0ceaf0386e6dbf701fdc9fbe9018ae09db559000501b5019ced8f03000901b501bec6eb03000601b501c1af75c28927968320b9e517c0b50e000701b501c7e902000601b5018f20af210d8306001a01b501e6010200000fe502000d852ae1098613e4efb8f8f308ffa782ce9d06cca592fdd102ffe2abc4df01e6a1b3dcb978ceb9c8e736e9bd89e920f2be9fbf0afbbfb59509f5b4c5eb0995e899d303a791c1f90387a2ddf101fdf0f4af73b3a9a15e000501b601a2b59903000801b601058ab6b504000501b6018cd6f975d48f279c8520b9e517c4830f000701b301c8af02000501b301419920af210d8507001a01b301e40102000001070081000d9d2af909861489a5c0d59b098fee91e0f506d8b795c7890385a4dba0a701e9c99d93b17aacb9f7ef37ceb1cde121af8495870b8fd6dcad0a87d586d309a6d8dffb03ad9cacf1038cf2f5a901ee91dfff7587ddd940e08ddd248ab99b67001101b2018ed9f15a82f727e49d17efab0c000701b201cef702000601b2019120af200d9d06001a01b201c1010100000fbd02000da12afd0986148faec1f9f70992cfa9ced906daba95fdfd03869ab8c4f301ea8feedcc57ad1b9ffdb37df9aaeb521b98fe8d30b9385a2f10a8adabc8f09a9c0ebd703ae9e9485038deaf99d01eed9e2ab75ab918d40e08ddd228ce9bd11d4b2a509a081fb049a989502c2f4f3018f85855a82f727f0a117f6c70cee9106bee103d08301e2c976d742a520af200da10ae509fd0983038101e701a5694d372321150f0b07050301130fbc010201b500330101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block1 (.nil))
      30 2322 0x6020131180c032111090a020504010110000809b00112a502000bdb29b709861dcfbbc3e0cb11e2f0c2a0ad088a84ccd4c305f6a5c0e08f02d8d6eef1c101cee7a8f7a76ca9f6fbb9319ed8fdf71dc5cefee109ecc4ffcb08f48ea5b5089ea0a7cd02fc84e1e702dfb5b7ef01e482edf15b000601bb01a4a4e322c6a0951395c49b0a8597c504f7e08302c2f4f37eace76bd1d1239cdb20b9e515919d26000701bb0199f102000501bb013ac720af220bdb07001a01bb01a401020000128902000be729c309861dede8ca989711f58bc68ec10892a8949def05fcaec284eb02dbb886dfa501d0bb9dd2e36d98f792fd31d1939ff31de3f1f9c509f6d0d39708fd9ec5e908a6d8cae102ff8a97a302e29dc3cb01e5ecc19560000501bf0146eca78f22e9d3c913a996a70a8fbcb904fce7af02c2f4f37faea36bd1d123c0e720b9e515a6f127000701c0019d9502000601c0018320af220be706001901c0011288010204000601ea0111ed02000bf329cf09861e8c95d0cfe31287a6c9fcd5089acbdbe79b0682b7c3a9c702de999ecd8901d28f92ae9f6e87f7aac13283cdc1ef1e8294f4a90a80dca6e30986aee69d08af90edf503828fccdf02e585cfa701e7d694b95b000601e901b4a9bb238d86fd13bce8b30a99e1ad0581eedb13000501e90180afdf6bd1d123e4f320b9e515bcc50f000701e901a0b902000601e901bf20af220bf306001a01e901ec0102000004100103041316031503170118180214021600050ddc012f270a1814030409080102020c0d000501010701bf0100000bfb29d709861ea0b3d4f4eb1293b8ccc68d08a08e8bc2e30686bdc497af02e084d996a101d39cb5c0c76ed1f7ba9932a59f83971e96ac9bc10a87b9b3eb098cb9d19508b4e185ad0384939b8702e6f5d78f01e8f1f6d159000501bd0147e4ab8323a4d3f513c9f4bb0aa0cfa505859ea314000501bd018186876bf6f123fcfb20b9e515cafd0f000701bd01a2d102000501bd013be720af220bfb07001a01bd01db0101000001070081000c8729e309861ebee0dbacb712a5d3d0b4a108a8b1d38c8f068cc6c5bc8b02e2e5f1848501d4f0aa9c836fc0f7d1dd32d7d9a5931eb4cf96a50a91c587b70995c9f1c908bd99a8c1038798d0c302e9dde2eb01eadbc9f561000601bc01acadaf23c887a913ddc6c70aaaf499058aa5cf13000601bc0187c36ce39524a18720b9e515e0d10e000701bc01a5f502000601bc01a320af220c8706001a01bc01c10101000011b502000c8d29e909861ecdf79ec89d12aee192abab08acc3b6f0e5068fcb868eb902e496bcfaf701d5daa4c9e16ff8b7ddbf32f0f6b6911ec3e0d3d70a96caf19d099a9281e308c1b5ba8b0388dbaba102eb91e8d901ebd0b3c760000601d401d0aec523d9e18313e7afcd0ab086d3058ce9a513000601d401c8a16d99a724b38d20b9e515ebbb0e000701d401a7c702000601d401c120af220c8d06001a01d401b401020000431d17011811020516021305090703061016000708fc0111ad02000c9129ed09861ed886a0dae112b4ea93d08708afa4cedec90691ce86c5ad02e58c9a9fc301d6a0f692f5709db7e5ab3381df96e51ecdeca7a30a99f9b7e1099d97b79f08c49dc5e70389dd92b502ec89eccd01ec9ea4d35b000501bc0148e8afa923e5c7bf13edf5d10ab3bdcf058ec18914000501bc0182f3b56dbdb324bf9120b9e515f2d70f000701bc01a8d302000601bc01d520af220c9106001a01bc01ac01000501bc01a102000c9729f309861ee79ce3f6c712bdf7d5c79108b3b6b2c39f0694d2c797db02e6bce696b501d78af0c0d370d4f7f18d339afca7e31edcfde4d50a9effa1c709a1dfc7b908c8b9d7b1038b9fed9302edbdf2bb01ed938ea55a000601bc018cb0bf23f7a19913f7ded70ab8d089059184df13000501bc0183b4936df3c524d19720b9e515fdc10f000701bc01aaa502000501bc013cf320af220c9707001a01bc01a001000501bc019102000c9f29fb09861efbbae89bcf12ca89d890c908b8f8e29ee70698d8c885c302e8a8a0dfcd01d89893d2fb719ef880e533bccde98b1ef1958bed0aa5dcaecf09a7eab2b108ce89eee9038da3bbbb02efadfaa301eeaef0bd5a000506840149bcb287248eee911484eadf0abfbe810594b4a714000601bb018abb6ebbdd24e99f20b9e5168bf90e000701bb01acbd02000601bb019b20af220c9f06001a01bb019001020000118902000ca329ff09861f85c9eaae9312d092d9b5a508bbd9fa8ccb069adbc8bcb702e99dfe849901d8dee59c8f71c3f888d133cdb6c9df1efba0dfb90aa98af59309aaefe7ed08d0f1fac5038ea5a2cf02f0a5fe9701eefce1c96ccffde764000501b8019ad4cd03000901b801968c8b03000501b80184b5cf6edfe924f5a320b9e51693950f000701b801adc902000601b801af20af220ca306001901b801118802000504c9010cab2a8709861f99e7eed39b12dca4dbfedd08c19ca9e893069ee1c9aa9f02eb89b8cdb101d9ec88aeb7728df898a933ef888b871f8fb886d10aafe8829b09b0fad2e508d6c291fd0390a8f0f702f29685ff01f098c3e16d96e4cf5b000501bb01b2a1c503000901bb0199bbd303000601bb018bf76fa881258dab20b9e516a1cd0e000701bb01afe102000601bb01d720af220cab06001a01bb01f90101000010f302000caf2a8b09861fa3f6f0e5df12e2addda3b908c3fdc1d5f706a0e4c9e19302ebff95f1fd01dab2d9f7cb72b2f8a09533fff0ebdb1f99c3da9d0ab396c8df09b48088a108d9aa9dd90391aad88b02f38e89f301f0e6b4ed6dba988364000501d601be888103000901d6019b93b703000501d60185b78b6fcc8d2599af20b9e516a8e90f000701d601b0ed02000501d6013deb20af220caf07001a01d601f201020000640e0501081014041818181205050f0203011218000701c10110d902000cbd2a9909861fc7abb8a6cd12f7cda1e3fb08cdd1d5969506a7ef8ba1a902ef9b9cb28701dca9f7b7d173b4b8bbcf34badfbe811fbcecbee70abef9bfcd09bed383b308e396c6db0394f1819102f6b297c901f2f780d7018ae09db540e08ddd24e7aed311d4b2a509a081fb05a186d502c2f4f30186ce9170cab725c3bd20b9e516c28b0cee9106bee103b4d701e2c976d73eb120af220cbd0ae509fd0983038101e701a5694d372321150f0b070503011310d8010201ba00350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block2 (.nil))
      26 2208 0x13db02000b9928f509861ca8c3e0aee910fedbed82bf0c91afa9a6ad07dcc183819105d4f3f9d69502c9c0abd5db01c5d9e7809d67c7b5fa832f8998c38d1c9f8edbbb09b584f3e908c1f4f39707efeae69f02eba6fbdd02cff8f7b501d9fde3eb638ad0a5439897f12183c5b712a9c0d909ccccc704dbf7d102cf899f78e4dd6fd8b521d69920b9e5149a8f018c000701e50187eb02000501e50137fd1df7230b9907001a01e501da010200000903020e3a13171b030d08040c000000031014091006022f0118180314020e24000b069a019f28fb09861cb7daa3cacf1187e9aef9c90c97efead6eb07e0d2e6e5e705d7f8baa8c302caf0f7cccd01c6c3e1adfb67fef685e52fa2b5d48b1caea098ed09ba8addcf08c6bd83b107f486f7e902ece9d6bb02d1acfda301daf2cdbd63bfddb343bc998721959f9112b3a9df09d1df8104debba702d0bce979a5bb7094a321e89f20b9e514a4f90187000701c10189bd02000601c1019b1df7230b9f06001a01c101c70101000013b102000ba7298309861ccbf8a7efd71193fbb1c3810ca0c5ecc29307e69596c1af05dbfebb96ab02ccdcb295e501c7d184c0a368c8f695bd2fc48795b31cc2b7c08509c0e7ead708ccc7eea907f9d78fa102eeeda4e302d39d858b01dc8eafd566000501c10143ec9acf21acec8912c0b5e709d8ccf904e1eaef02d2aca179fbe370e48b2280a720b9e514b3b127000701c1018bd502000601c101c31df7230ba706001a01c101b001000501c101a502000bab298709861cd687aa829b119a84b2e7dd0ca4f0edb7e707e8f6aeaf9305de81bbcd9f02cdd28fbab101c897d689b768edf69da92fd4eff6871cccc393d109c496b19b08cfcda3e507fcbf9afd02efef8bf702d49588ff01dcdca0e160000601c101849bb321b8d2c512c6fbeb09dc83f504e3c2d302d3a3fd7aa6f76bd1d1228cab20b9e514bacd26000701c1018ce101e2c96ddf38d71df7230bab0e001a01c101a401020000139f02000bad298909861cdb8eeb8bbd119d88f3ba8b0ca786adf2d107eaa6faa68505df82fbe8d902ce8cfe8cd701c8bafeee816980b6a19f2fdda4a6b11cd1c8fdb709c5edd4bd08d18ffec307fdf3a0eb02f0afffc102d4d18af901dd8399a766000601d801909be521bec5e312ca9eed09dddfb304e4aec502d3dfeb7abcc16bd1d12292ad20b9e514be9b26000701d8018da702000601d801e11df7230bad06001a01d8019e01020000061c180e0a080d0317240109010101011016000b09cc01b3298f09861ceaa5aea7a311a696b5b1950cadc6efa38f07eeb8de8adb05e287bcbb8702cfbdca83c901c9a4f99bdf69b7f6ad812ff6c1b7af1ce0dabae909caf3bea308d5d88edd08828fb2b502f1f2da9f02d68590e701ddf882f95c000601c101b49cfb21d09fbd12d487f309e2f1ed04e6f29b02d593b57afd9f6bd1d122a4b320b9e514c98526000701c1018ef902000501c10138ff1df7230bb307001901c101138d0101000012ed02000bbf299b09861d88d2b4deef11b8b1b99fa90cbac7f2848b07f6dca5d48705e890bddfe302d29ee1f1ad01caf8edf79b6aa6f6c4c530a8fbd9ab1cfefdb5cd09d4ff91ef08dee8af91088ac7d5c902f4f88fdb02d8ed9cc301dfe1d69d67000501bb0144fc9fa721f3d2f112e7d9ff09ed96e104ebf9c702d7fac97bfedb6bd1d122c8bf20b9e514ded927000701bb01929d02000601bb01bb1df7230bbf06001a01bb01ec0102000012d302000bc929a509861da1f7fa8d9911c7c7fcbb8f07fdcfa1a6c105ed97fee98502d4c58b8ceb01cca9b9ee8d6b83b6d89330d381cafd1d989ac6cb09ddb3c29908e6b5f4e70891cbf2ef02f7bcd1cd02db99a6a501e1a4b0fb60000601e901b8a1a12291938712f8898909f5e09704f0958102daa5ef7ceacd6bd1d122e6c920b9e514f0df26000701e90194fb02000601e901ed1df7220bc906001a01e901d201020000080205140417010b019b0218020c0802011000000017301905060a0101010c0b2d04010e29000701d801010700810000000bcb29a709861da6ffbb96bb11caccbd8dbd07feffed9db305ee99bf84bf02d4fff9df9101cccce2d2d76b95f6dc8930dbb5fba71d9da0b0b109df8ae5bb08e7f8cfc50892fff8dd02f7fdc59702dbd5a89f01e1cba9c15e000601d501c4a1d3229786a512fbac8b09f7bbd504f180f302dae1dd7d80976bd1d122eccb20b9e514f4ad26000701d50195c102000501d50139f71df7220bcb07001a01d501cd01010000360808010f0a3017010c0c1503020c0505160009038d0112c302000bcf29ab09861db18ebda8ff11d0d5beb2990881e1858b9705f09cbfbbb302d5f5d783dd01cd93b49beb6bbaf6e3f530ec9edbfb1da7ac83fd09e2b9abff08eafe85810895e884b902f8ffacab02dccdac9301e2999acd5b000601b801dca2b722a2ece11381f28f09faf2d104f2d8d713000501b801abab6bd1d122f8cf20b9e514fbc90e000701b80196cd02000601b8018b1df7220bcf06001a01b801c201020000000bd129ad09861db695feb2a111d3d9ff84c7088391d1828905f19dffd6ed02d6b0c5d68301cdb6dd80b56bcdb6e7eb30f4d38ca51dacb1ede309e490cfa108ecc0dfdf08979c8aa702f9c09ff502dd89ae8d01e2c093935d000501d40145e8a2e922a8dfff1385959109fcce8f04f3c4c914000501d401c0f56bd1d122fed120b9e514ff970e000701d401979302000601d401951df7220bd106001a01d401bd01010000160111081702120101050f040301013018011218000a01bf010bd529b109861dc0a580c4e511d9e380a9a30885f2e8efed05f3a1808de102d7a6a2facf01cdfdaec9c96bf2b6efd73185bbecf91db6bdc1af09e7bf95e508efc6959b089a84968302fac2878902de81b28101e38e849f018ae09db54680a3cd22b4c6bb138bdb950a80858b04f59cad02c2f4f37dec896bd1d1238ad520b9e51586b30cee9106bee103989f01e2c976d73aa91df7220bd50ae509fd0983038101e701a5694d372321150f0b070503011312b3010101b5002b0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xfc502180e220c07052314050401080c050fc31300052901bf0100050601bb0100050601af0100051d019f02090805022719190e10161b010c050f9d020300000f9d020100000f8f021d020514281c08290708050407010e050200000f853400050601ff0100050601f70100050601f10100050601db0100050601d50100051b01d10206280f21082f040318020a050ecf020300000ecf1600050601c10100050601b7020100000eab02010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block4 (.nil))
      36 254 0x11af021b0f2b070202032e01030f0204020e0511ad0203000011a31b000506019302010000118b0700050601fb0100050601f50100053501db02020604071219010a0a04160149010e0510d91400053f01d3021f010301042c04140901072b190c0e0502000010c91700050601c50100050601bf0100051d01b5020d0e1d0c1816010122150d050c0510b30203000010b11800050601a702010000109702080201020f09465d0516022c1f0f0403100510951c00051b01f902080101021702070e037419151e11050310050ff71600051b01ef02012c050204250205150318021401010110050fed020300000fe9020100000fe702012400450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1381,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block5 (.nil))
      35 271 0x13dd0200052401cb020301060810090e012e0101160217010c010103010601160502000013b31f00050601a70100050601a102010000139102010410040501230d110402011602180c020b1205138f1e00054c01ef0100050601d50100054601d10255031a180c020209080512cf021901181728040202141d0d0202060101100504000012c5022c0617191601010f0719010507060601100512c33b00052301c10201000012b702040306120c0c2009041b1811010301010101120512b51e00051901a7021e14210c0b130205181d070507010e0512a502030000128b1a00050601ef0100051c01dd020d0201183024050403170e0407010e0502000011c30201000011b702011f00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1381,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xfc5020e0801010d0c4e0a0811061402040e050fc31500051d01bf0100051d01bd020c0a02130504100e1b0437190c050fbb1200052101af01000521019f0208145f01180c0b01030804010105010210050f9d020300000f9d020100000f8f026b06070d23180e0604082807020d010210050200000f873a00050601ff0100050601f70100050601f10100050601db0100050601d50100051d01d102181701041417010f23080e010c050ecf020300000ecf1800050601c10100050601b7020100000eab02010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1381,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block7 (.nil))
      36 267 0x11af0217051830140407260807040503010e0511ad0203000011a31b000506019302010000118b0700050601fd0100050601f50100054601db020109241b5a180818180311050c0510d91200055601d502011405062a11051a16080d0203010e0510d30215120d0f091602110631090406060e0504000010c92a00050601c70100050601bf0100052101b5021f012d030f080b0704011a1703080e01100510b30203000010b11c00050601a70201000010970220181823050302030b081d0909070e0510951a00051901f9020d020504140422260e0a150318010e050ff71400051701ef0221140478110e0908081513010c050fed020300000fe9020100000fe702012000450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1381,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block8 (.nil))
      35 330 0x13df0200052001cb020b0330180f020403160f0b02070507010201120502000013b31b00050601a90100050601a30201000013910220101e0b03011b18021402010c05138f1800055001f10100050601d50100054a01d1020f070401010a0e1818182b1204050102100512cf02150402072604181731090e020c0504000012c7020a0b01021814200b0819210701010304100512c33f00052301c10201000012b7021c1813041911071712090806020301010101120512b51e00051b01a9020205010111172071060118130e010c03100512a502030000128b0201000011f102160218480b050808050803010c0511ef3300054a01df02040204010101121d02186022210510070101120511dd020d040328080b075e140b011821090601100504000011c5020b0509160d0c19170514100305150301100511c30203000011b702014d00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2120 0xfbd02000dad2b8109861492c6b79d93099488def5fd06dbc292b4b10386d89fd1ff01eab4f9b1997ae4f0ac8737e884c2c921beb5f4df0b94e7a6f50a8ca6f48b09b1f98eeb03aee2a6d90390d384f901f0b1e9af75bddc8159000501b201abd89903001101b2018f9bd95a82f72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201bc01000501b201ad02000db92b8d098614a4d3fad387099ca694ebc906e1c6d3c6ad0389b7b1cec301ec87d0fbf57bd39e9cab389a99afe521dcc2b6a30b9eebbce10a95b0b29f09bab1b1ff03b1e5bbb50393bb90d501f289f0b376a7a7bd58000501b201cac6f503001201b2019cb55a82f728b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201ac01000505ec01ab02000dbb2b8f098614a7d69b9c85099dd5dde9eb06e2c7b3ded70389f1f4cdf901ecaadfc8af7be5d0c4b138a2c7c1ff21e1c4c1990ba0c1c0b30a96f1fccd09bbe5b7ed03b2a5feef0393f792cf01f2adf1c976b8f48758000501e101cfd9af03001101e10190b1ef5a82f728bebb18a5bd0c000701e101bc9b02000901e101200dbb03001a01e101aa010200003f0401011b0a0e1d0a0402020105131811040101010116000000110e0202012a0618090d2a080c040301010101021434000a0edb010dc52b99098609a4c3cae19506e7cb94d8a9038c96c3cb8701eddaa8c6d17cc1cc8ccf38ccae9d8121facef7e70ba8efd2cd0a9eb9f0b309c2e9d59303b4e8d0910396a39cb101f3e1f7b77790f2f94f000501a901e9b5d103001201a9019d915a82f728dcc518b7c30b000701a901bee502000b01a901c501001a01a9019d010006099e01cd2ba1098609aa81eeda9d06ebce95b9d1038e80cfc8df01eee6e2f8b97d8b95ace738ede6e5e9228ed7a3bf0bafc7e1950aa4c099eb09c8b9eccb03b6eaddf9039893a49901f4f1fc8f77d7a5a140b08c9522fdffb956001101b00191f2f95a82f728f4cd18c5fb0c000701b001c0ed02000b01b001cd01001a01b001930100080999010f8d02000dd32ba7098609ae90c9d58306eed0b682cf038fb098c78101efd08edde77dc2aca4f93986f19cb7229dddc4a10bb4c9ec8b0aa984f8f509ccd5fe9503b8aca8a70399c7aa8701f5ddffd1788c8aff53000501ac018db6e703001201ac01b3a75a82f72986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac018c010200000f8502000dd92bad098609b29fa4cfe906f1d2d6cbcd0390dfe1c5a301f0b9bac3957df9c39d8b399ffbd38522ace3e5830bb9cbf7810aadc9d7ff09d0f28fdf03b9edf2d5039afbaff501f6ca839378c0f0dd58000501a9019cee9503001101a90192f3d55a82f72998d918dbcf0c000701a901c3f902000b01a901d901001901a9010f8402000603f501df2bb3098609b6adffcacf06f4d4f794cb03928faac3c501f1a2e6a8c37eb0da959d39b98689d322bbea85e50bbece81f70ab28eb78909d58ea1a903bbafbd83039cafb5e301f7b686d578f5d6bb4e000501a601aca5c303001101a60193b4835a82f729aadf18e6b90c000701a601c5bf02000901a6011f0ddf03001a01a601fd010100000ee902000df12bc5098606fddbd8efc503969e85beab01f3dee9d8cd7fd69efdd33a84a5adbd22e8fce88b0bcdd4a2d90abfdcd4a709e1e2d68703bff49c8d03a0cbc7ad01f9fa919b7a9487d552000501a601dacbcd03001101a60194f58d5a82f729e0f11986f70c000701a601ca9102000b01a601f101001a01a601e8010200000ee302000b2bcb09860780ddf9b8c30397cdcebccd01f4c895bdfb01808db5f5e53a9dafe48b22f88388ed0bd2d6adcf0ac4a1b3b109e5fee7d103c1b5e6bb03a1ffcd9b01fae694dd7ac8edb352000501a401ea82fb03001201a401b5bb5a82f729f2f71991e10b000701a401cbd702000b01a401f701001a01a401e201000503f3010dfb2bcf09860782dfb9e9970398c2d4bbb901f58eb2d6ef0180b29ac5f13aae8c88bf2382879ed90bd682b4f30ac7a4c88d09e8e6f3ad03c2b6edaf03a2f7d18f01fbae97897aec86c740b08c9523f4a7ef11c7a69d56000e01a401e0af5a82f729fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a401dd01000505a7010dfd2bd109860783e09a81c10398fd97baef01f5b1c1a3a90180c4ccedf73ab6ba9ad9238789a9cf0bd7d8b8c50ac8e692bb09ea9af99b03c2f7b0e903a3b3d38901fbd2989f7afdd39140b5d08f23f9baa911c8e7a756000d01ab0195f5e95a82f72a84fd199ccb0c000601ab0103cd9d03000a01ab010dfd02001a01ab01db01010000010700810ecf02000e892bdd09860789e4db93bd039bdca9b7b301f78498ee850181b2fade9b3ae8cf87f523a595eb930be1dcceb10ad1efd0cf09f2d39caf03c5fac5c503a69bdee501fdaa9fa37be79ecd40ecf7d35b0005019901d7f28b03000d01990196f6c55a82f72aa98919b29f0c00120199011e0e8903001a019901ce01020000000e932be70986039e80f8b4c101f8b3e1eca701828ef6a6b93b92b5e2f723bea0a1e10bea8ae0cb0ad9b7c4b532000601bf01c8bd96e701fedea5917cbf9dbf419b83a111000501bf01e4bb8903000d01bf0197e1e75a82f72ac79319c4a50c001201bf011c0e9303001a01bf01c3010100000317070d050612130101010101360d03010212000000030213061004106c120105490c28000a019a010e9f2bf3098601fa86b9b7830182fda496dd3bc4cad09323dcace3a50bf48ef6b70ae2c182c907c5d1b6bb03cbc0abc30280b6ac957da8e8fb41d2aae51da1bfdb11f3c5ed099994830497898d02c185bb0198e2c35a82f72aeb9f19d9f90cee9106b9f902f7b701e1a175ff35d120971b0e9f0add09fd0983038101e701a5694d372321150f0b07050301130eb70101019000390101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block10 (.nil))
      26 2201 0x10d702000cc92a9d09861fce8eecc3f112fbd5dadbf708cfbe9dccd906a99cc8f3fd02efea89eef301dcd99fc2c573cd9cd9db34c681b4b51fc3cdd2d30ac199f0f109c0d7ee8f08ebcee9ef0395c7fa8502f99aa3a501f3ab96835b000a01bd01efa2af03000901bd01a2979903000501bd0186eb8571b6db25e7c920a1dd16d7df0f000701bd01b7fb02000501bd013eed2097220cc907001a01bd01d60102000001070081000ccd2aa109861fd896aeb7951381da9bedf308d29dafc99d06ab9e89a4d102f0df8feddf01dd9fbcdbb973f281a9e734d6ddd8e91fcdd1e8bf0ac4c5f89509c3db82eb08eeb6f5cb0396c980f902fa92a79901f3f8cdaf61000a0ad601fb808b03000901b901a3eddd03000601b90195f971dae725f3cd20a1dd16defb0e000701b901b98702000601b901812097220ccd06001a01b901cf010006039a01d32aa709861fe7a1d1a48b138ae0fdc8ed08d6ac8ac48306aea0a9edcf02f28ed8ec8101de88e8c0e774a998a1f934efe88fb71fdcd889a10ac9c8838b09c89fe1f508f2d3879503988acba702fbc6ad8701f4ece0b156000a01e1018cccd503000901e101a6afc303000601e101d6a77290f92685d320a1dd16e9e50e000701e101bad902000601e1019f2097220cd306001a01e101c5010100000618270101020202011c0f080d05030110000000010d1301061e124b09100a24000b039e01d52aa909861feca5b29ddd138de39e91eb08d7dbd3c2a506afa18a85f902f2c99bebb701deabf78da174bbcac9ff34f896a1d11fe1da94970acb9e86dd09c9e1aca308f4878d830398cb8ee102fc82af8101f593bc8756000a01b90192bbc303000901b901a79ae503000501b90187ebe172a2ff268bd520a1dd16edb30f000701b901bb9f02000601b901a92097220cd506001a01b901c1010006039e01db2aaf09861ffbb0d58ad31396e9ffece508dbeaaebd8b06b2a3aacef702f3f8e4e9d901df95a2f2cf74f2e1c2913591a0d89f1ff0e0b4f90ad0a091d309cea68bad08f8a39ecd039a8cd98f02fdb6b4ef01f687cf8956000a01e501a4888d03000901e501a9dccb03000501e50188ac8f72d991269ddb20a1dd16f89d0f000701e501bcf102000601e501c72097220cdb06001a01e501b7010100000d020505180810181515100b02010f0a10160005098a010d430201011912050f0109010e0d000a0988010ce52ab909862094c3b9eaed13a5f5a2d9db08e2d89bb4b506b7a78bc8c902f69db3e6e701e0c4ebf0f175cedd8aaf35bb87b3a12089eaebc70ad8cea3ed09d5edff9308ffa7bbf3039ccfaab102ffe2bed101f7c999b757000902e80125c1b2b304000901b201adf4f503000501b2018997b173b3af26bbe520a1dd178aa30f000701b201bfcf02000501b2013ff92097220ce507001a01b201a701010000000cf92acd098613c48be8b3c708f0b3f5a38906c1aecdbbed02fae6d1e18301e3a3fdedb57786d49aeb368ed4e9a520bbffd8e30ae9aac8a109e4fde6df098daff6bf03a1d4ccf50384bad29501faccae9371f494fd5b000501b601e6ab9503000901b601b6a5c903000501b6018aedf574e7eb26f7f920a1dd17aeaf0f000701b601c58b02000601b601dd2097210cf906001901b601108702000507cc01ff02000cff2ad3098613cd92ca8ec108f4c2d09def06c4b0ee84eb02fc969adfa501e48da9d2e377bdeb92fd36a7df9ff320cb85f9c50aeeacd39709e9c2c5e90991cc888903a39697a30385eed88301fbc0c19554000901b60123f6f78304000901b601b8e7af03000601b601aea3759dfd2789ff20a1dd17b9990e000701b601c6dd02000501b60140fb2097210cff07001a01b601fe010200000ff902000d832ad7098613d3978ba0bd08f7a1e29ab306c6b2aeb5bf02fd8ba0de9101e4d3c6ebd777e2cfe38936b8bbc4a720d58a8fb10af1d8dabb09ecc5dac50994b493e503a4979e970386e6dbf701fc8df8c15a000a01b30181fef703000901b301babdf303000601b301d99775c28927968320a1dd17c0b50e000701b301c7e902000601b3018f2097210d8306001a01b301f80100050692010d852ad9098613d699abe9bb08f8d1ab98d506c7b38ecde902fdc5e3ddc701e4f6d5b89177f5828b8f36c0e9d6c120da8c9aa70af3aede8d09ee87a4f30995e899d303a4d7e1d10387a2ddf101fcb4d49751000a01d20187c2f103000901d201bba99503000501d2018beed175d48f279c8520a1dd17c4830f000701d201c8af02000501d20141992097210d8507001a01d201f5010100001c010118300e020301010318170d030403010101141a000701e0010fd302000d9d2af1098613fab4b2d5a309898c9783ed06d3bc90f1e103838487d6cf01e89c84cdc979d1ddebd737a593b0f92196a59daf0b87b789e50a809aa19b09a6d8dffb03aade8b89038cf2f5a9028085a09f0189f9acad40b08c9524c9f2a962000801de010593e3cd04000501de018df08977acd727e49d20a1dd17efab0f000701db01b4bd02000901db01210d9d03001a01db01d2010200002407010117040810060c15040518180f04061200000003080c01180c4725100305010c28000a02e8010da12af509861480b8f3e79f098beba980b106d5bdd1a2b50383f98dd5bb01e8e2a1e6bd79f6c2bbe337b5efd5ad21a0a9b39b0b8ae391890a839db5f709a9c0ebd703abdf91fd038deaf99d01eed9e2ab74d490c555000501b2018ce9bd03001201b2019afd5a82f727f0a117f6c70b000701b201b5c102000b01b201a101001a01b201cd010100000fcb02000da32af709861483bb94b09d098d9af1fed306d6beb1badf0384b3d0d4f101e985b0b2f77a88f4e3e937be9de7c721a5abbe910b8cb994db0a84df80a509aaf4f1c503ac9fd5b7038ea6fb9701eefde3c174e5dd8f40b08c952291fbf711c7a69d099994830497898d02c185bb018eb0b75a82f727f6a317fa950cee9106b9f903b68301e1a175ff35d12097200da30add09fd0983038101e701a5694d372321150f0b07050301130fca010201b5002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block11 (.nil))
      35 2551 0x12bd02000bdb29af09861db9c098a1d311d5d9dbade5088485efac8b05f1f39eb9f702d6d7a58ed901cdcdfcd5cf6bd9cdbf9130fa97cb9f1dafdaf9f909e59ea8d308edc0f4ad089ea0a7cd02f9eafc8f02dfb5b7ef01e2d9e4895b000601b801a4a4e322acd18d1395c49b0a8597c504f48bcb02c185bb7dcf8f6b81e9239cdb20a1dd15919d26000701b80199f102000501b8013ac72097220bdb07001a01b801bc01020000000be729bb09861dd7d6ddfbbf11e7e79ee3d9088ca3a5a1d705f7f7dfcbf302d9b6b78b9d01cfa0d4a0ab6cc7fbafb531acacb8bb1dcde7bbbd09efa2bebf08f6cab2c108a6d8cae102fcee90eb02e29dc3cb01e4c28a8d5d000501bc0146eca78f22cfeaa113a996a70a8fbcb904f98f9702c185bb7ecfeb6b81e923c0e720a1dd15a6f127000701bc019d9502000601bc01832097220be706001a01bc019f01000905f0010bf329c709861df5eda3d5ab11f9f4e299cd0894c0db97a305fdfca0ddef02dc95c987e101d0f3abeb876db6a99fd931dec1a5d71debf3fd8109f9a6d4ab08ffd3f0d508af90edf502fff1a5c702e585cfa701e6aab09157000601bb01b4a9bb22f383b513bce8b30a99e1ad04fe92e302c185bb7fd0c76baed923e4f320a1dd15bcc526000701bc01a0b902000601bc01bf2097220bf306001901bc0112830101000011f102000bfb29cf09861e89fca7bbf31285fde4bdc50899feff90ab0681ffa1bf9702ddffd585b901d1ffe69cef6dfff2bff131fff9eebf1dfffca8d909fffee2f30985da9a8d08b4e185ad0381f3b3af02e6f5d78f01e7c59ee961000501bc0147e4ab83238abeed13c9f4bb0aa0cfa50581bfeb14000501bc0180a6af6bf6f123fcfb20a1dd15cafd0f000701bc01a2d102000501bc013be72097220bfb07001a01bc01f00100050eee01d702000c8729db09861ea892ed95df12988ba7f3b908a29cb585f7068883e2d19302e0dee781fd01d3d2bde7cb6eeea0b09532b28edbdb1e9e88ea9d0a8a82f8df098ee3d8a108bd99a8c10384f6c88b02e9dde2eb01e9adc4ed5a00050bf60148acadaf23add88108000901bc0186c3b703000601bc01a78b6ce39524a18720a1dd15e0d10e000701bc01a5f502000601bc01a32097220c8706001a01bc01d6010203000801bc018d29e109861eb79e9082d512a19289ceb308a6ab9080dd068b86839a9102e28eb0809f01d4bbe9ccf96fa5b7a8a732cb9992a91ead8f8aff0a8f8583d50993a8b7ab08c1b5ba8b0386b892b902eb91e8d901eaa1d7ef6abdede15a000501bc01bfa4cb03000901bc0189859d03000501bc0181e7b96d99a724b38d20a1dd15ebbb0f000701bc01a7c702000601bc01c12097220c8d06001a01bc01c901000a04d5019129e509861ec1a5d1f5f912a796cae0af08a98aa1fda1068d87c3cae502e383b5ff8b01d58286e5ed6fca9bf8b332dbf5b6dd1eb793a0eb0a92b18af90996abcc8708c49dc5e70387b999ad02ec89eccd01eaef8f9b6ae186f55a000501b801cb82a703000901b8018adbe103000601b80192ad6dbdb324bf9120a1dd15f2d70e000701b801a8d302000601b801d52097220c9106001a01b801c101000604d5019729eb09861ed0b0f4e2ef12b09dacbba908ad98fcf887069089e493e302e4b2fefdad01d5ebb2cb9b7081b2f0c532f4ffedab1ec699c1cd0a97b395ef099af0ab9108c8b9d7b10388fae3db02edbdf2bb01ebe3a29d6b95ecd35a000501e101dccef103000901e1018d9dc703000501e10182d2db6df3c524d19720a1dd15fdc10f000701e101aaa502000501e1013cf32097220c9707001a01e101b50101000021030603262e0101012e01030a05020203011200000018410d2d031403041524000c08fe010b29f309861ee4bff8c9b712bca6aedfa108b2d7a0f18f06948ce4f58b02e69d8afb8501d6f7ecfd8370cafc90dd3396b8b6931edaa1eda50a9e8ba4b709a0f6d4c908ce89eee9038afcf1c302efadfaa301ecfe90f56bdc9efb5a000501bc01f48aa903000901bc0190cacf03000601bc01a8c36ebbdd24e99f20a1dd168bf90e000701bc01acbd02000601bc019b2097220c9f06001a01bc01a50101000001070081000ca329f709861eeec7babcdb12c2aaeff19d08b5b6b2edd306968ea5a5df02e79290f9f101d7be8a95f770efe0e0e933a794dac71ee4a683910aa1b7abdb09a3f9e9a508d0f1fac5038bfdf8b702f0a5fe9701edcbc8a16bffb88f40b08c9523ffe8856d000901b80192a19303000501b80183d3b76edfe924f5a320a1dd1693950f000701b801adc902000601b801af2097220ca306001a01b8019d01000601b801ab29ff09861f82d6bea3a312ceb3f2959508baf4d6e6db069a91a6878702e8fc9cf7c901d8cac4c7df71b9aa818133c8cda3af1ef8aeaee90aa88fbaa309aa8092dd08d6c291fd038e80869f02f29685ff01eee6b6f96cc5eab75a000501b80197a3bd03000901b80195ce9b03000601b801a99f6fa881258dab20a1dd16a1cd0e000701b801afe102000601b801d72097220cab06001a01b8018d01000601b801af2a8309861f8cde8096c712d4b8b3a79108bdd3e8e39f069c92e6b7db02e9f1a2f6b501d990e1e0d371de8ed18d33d9a9c7e31f82b2c4d50aabbbc1c709ad83a7b908d9aa9dd9038f818d9302f38e89f301efb3eea56ce983cb5a000501b901a3819903000901b90197a4df03000501b90184d4936fcc8d2599af20a1dd16a8e90f000701b901b0ed02000501b9013deb2097220caf07001901b901118502000504d4010cbd2a9109861faff8a6ea8512e9c897a68308c7a0e7d78d06a39887e28102ed8af7f2af01db86c7f7e972deeee9b73493ecc7991fa5c1918f0ab795db8509b7ceaffb08e396c6db0392c4e5a902f6b297c901f1c2efff57000a01bc01cc899b03000901bc019d93cd03000501bc0185eaa970cab725c3bd20a1dd16c28b0f000701bc01b4d702000601bc01b12097220cbd06001a01bc01eb0101000010e502000cc12a9509861fb9ffe8dda912efccd8b7ff08c9fff9d3d106a599c892d502edfffdf19b01dbcce590dd7383d3b9c334a4c8ebcd1fafc5a6fb0abac1e2a909bad1c4d708e5fed2b70393c5ec9d02f7aa9bbd01f290a7ab60000a01df01d7e6f703000901df019eea9103000601df01959d70eec325cfc120a1dd16c9a70e000701df01b5e302000601df01c52097220cc106001a01df01e401020000110501020636110e34010d0204060e000000080319180851091501010a22000a01c0010cc72a9b09861fc98b8bca9f12f8d3ba92f908ce8ed4ceb706a89be8dbd302efafc6efbd01dcb690f68b73baeab1d534bdd3a29b1fbecbc7dd0abfc3ed9f09bf96a3e108ea9ae481039587b6cb02f8dea1ab01f384baad0189f9acad40b08c9524e9b3c111c7a69d0999948305a1abf702c185bb0186d5cb71a4d525e1c720a1dd16d4910cee9106b9f903b7b501e1a175ff3ee32097220cc70add09fd0983038101e701a5694d372321150f0b070503011310d9010101b6003d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block12 (.nil))
      22 2034 0x612010a3e11040101010c020901130716011213000707f00113e302000b9f28f309861ca2cfbbe0b710fb968aa0a10c8eeb99cdf307daf2e1e08f05d3dcd8e08b02c8fbcba08501c5b0c6e08367b1e88ddd2effafa9931c999cb2a509b389bbb708c091bdc907f486f7e902eadb94c302d1acfda301d9d0a5f561000601c101bc998720fcd3a912b3a9df09d1df8104daf9cf02d0bce978cbc37094a321e89f20a1dd14a4f926000701c10189bd02000601c1019b1df7230b9f06001a01c101e201000501c101cb02000ba728fb09861cb6debfc6ff11879f8cc4990c97bae4b0db07e0b185d99705d7dfd9c1b302cae5d79ddd01c6bd8191eb67fbb1adf52fa0e7f1fb1cada4ddfd09b9e1c9ff08c697e78107f9d78fa102ecdda2ab02d39d858b01daeb94cd60000501c10143ec9acf21948ee112c0b5e709d8ccf904dea6d702d2aca179a1ab6b81e92280a720a1dd14b3b127000701c1018bd502000601c101c31df7230ba706001a01c101ca01000501c101bf02000bab28ff09861cc0e681baa3118da3cdd6950c9be2c9e28f07e39097d5db05d9e199f28702cbdadd9cc901c7839eaadf68a095fe812fb1c496af1cb7a8f3e909bd8dd1a308c99afbdd07fcbf9afd02eddea99f02d49588ff01dbb8cbf960000601c101849bb3219fecbd12c6fbeb09dc83f504dffd9b02d3a3fd79cc9f6b81e9228cab20a1dd14bacd26000701c1018ce102000601c101d71df7230bab06001a01c101be0102000013b902000bad298109861cc5e9e2b3f51190a5ee9f930c9df6bcbae907e4bfe0d3fd05dae1fa8ab102cc95a09bff01c7a6acf79968b2c8a6872fb9f2a8c91cbcaafedf09bee3d4f508cadcc68b07fdf3a0eb02ee9eecd902d4d18af901dbdfa7cf66000601c201909be521a5dbab12ca9eed09dddfb304e0e8bd02d3dfeb79e1d96b81e92292ad20a1dd14be9b26000701c2018da702000601c201e11df7230bad06001a01c201b8010203000809e601b3298709861cd4f585a0eb1199accffa8d0ca4b294c4f707e8cebbcee305dde49ad3af02cdc4e99aa101c88fd8dcc768e9df9e992fd2fcdf971ccbb19fc109c3e5dfeb08cfa1a59508828fb2b502efe0b78702d68590e701dcd3bad15c000601ea01b49cfb21b7a7f512d487f309e2f1ed04e3aaa302d593b57aa2876b81e922a4b320a1dd14c98526000701ea018ef902000501ea0138ff1df7230bb307001a01ea01a7010100001c074913051813021001050401010e0000000e09191304040f06090c02012f09100127000c06c001bf299309861cf38bcafad711abba93b0810cb1a9c4d99307f0ebf1c4af05e3e8dbe5ab02d0a3fb96e501c9e2b0a7a369d88d8ebd308591ccb31ce9bde18509cde9f5d708d8aae3a9088ac7d5c902f2e3cbe302d8ed9cc301debbe0d55c000501d90144fc9fa721dac18912e7d9ff09ed96e104e8adef02c185bb7ba2e36b81e922c8bf20a1dd14ded927000701d901929d02000601d901bb1df7230bbf06001901d901138502000506ba0104015f0218351201083424020a0b020f000804e80112eb02000bc9299d09861d8c9eafdaf111bac5b69cf70cbc8d8294d507f7d9debbd905e8ecbcdefd02d2c8ca93f301cb91f9a5c56ab488d6db30aef8a7b51d82c897d309d69887f108dff2d78f0891cbf2ef02f5a69d8502db99a6a501dffdab8361000601be01b8a1a121f7ebaf12f8898909f5e09704ecc69913000501be018e856b81e922e6c920a1dd14f0df0e000701be0194fb02000601be01ed2097230bc906001a01be01ea01020000000bcb299f09861d91a290d4c311bdc7d6e5f50cbea0f4edaf07f989a7b9fb05e9ed9cf7a702d3838d93a901cbb587f1ff6ac6bafee130b7a6b9cf1d87caa2c909d7ee8bc308e1b4a1bd0892fff8dd02f5e6e0bf02dbd5a89f01e0a486d963000601bb01c4a1d321fdda9d12fbac8b09f7bbd504edb1bb13000501bb01a3bf6b81e922eccb20a1dd14f4ad0e000701bb0195c102000501bb0139f72097230bcb07001a01bb01e50101000012db02000bcf29a309861d9ba9d2c7e711c3cc97f7f107fbe8b9b6bf05ebeedda7fb02d3f893929501cbfba58af36aeb9fceed30c882de831d91ceb8b509db9a92e708e4b7b6990895e884b902f6e7e7b302dccdac9301e0f1be8560000601e801dca2b72289b7f91381f28f09faf2d104ef87ff13000501e801ceb36b81e922f8cf20a1dd14fbc90e000701e80196cd02000601e8018b2097220bcf06001a01e801da01020000040203010201183a020c60301d130c010b0112000000050401161a1701541a0703061c0e0e0b102c000a02fb010bd129a509861da0adb3c1b911c6ceb8c0ef07fd9882b4e105ecefbdc0a502d4b2d691cb01cc9eb3d7ad6afdd1f6f330d0b0f09d1d96d0c3ab09dcf096b908e5f980c708979c8aa702f7a8aaed02dd89ae8d01e19899db57000501bc0145e8a2e9228fa6e71385959109fcce8f04eff3a102c185bb7ce3ed6b81e922fed120a1dd14ff9727000701bc01979302000601bc01952097220bd106001a01bc01d50101000001070081000bd529a909861daab4f5b4dd11ccd2f9d2eb07fff794b1a505eef0fdf0f902d5a7dc90b701cce4d0f0a16ba2b6c6ff30e18d94d11da0d4d99709e09c9ddd08e8fc95a3089a84968302f8a9b1e102de81b28101e1e5d1870189f9acad4680a3cd229b84c3138bdb950a80858b04f1c9e502c185bb7d8ee16b81e9238ad520a1dd1586b30cee9106b9f903989f01e1a175ff3aa92097220bd50add09fd0983038101e701a5694d372321150f0b070503011312cb010101bf00270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 233 0xfd50215080601180f08230705011917010e030501010114050fd31b00056b01cf0220060604181815020135040305020301011300073201cd0100050601bf0100050601af0100050601ad01000520019f02130f0101040c1c04103814040c010202070112050200000f95020100000f8f024604210804030a22010c030506020e050f8d020300000f873a00050601ff0100050601eb0100050601e30100050601df0100050601dd0100051f01d10202231018090f18220703020101010e050ecf020300000ec5020100000eb9021c0c28151701071818030d04010201011005023400430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block14 (.nil))
      36 198 0x11c502080e02111e12100f1808040d0c0511c30203000011b71900051a01a7023001090c0711031815080c00077a01119f02000506019102010000110600066e01ef0100050601e70100051c01dd020a040201040455010119210404080e1100052c01d90100050601d10100050601c70100052001c502711f150313030211040201181106010d0408121500051a01b90100051a01a9020f04110201750102181d12020c0502000010890201000010811b00050601fb020100000ff702010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block15 (.nil))
      35 286 0x13f9021d051406170f0a0f060314350c0513f70218020702011807112306040316270b01100504000013e5020b0b02591f030902020503010c0513e33c00052d01cd0100050601c10100050601bb0201000013ab020403020f0a1701116609060a240c1801100513a902030000138902030715020118187502010e08270401040201123600053f01ed02080e012210111c020129060313010102100512eb1600054101e90100050601dd0100053b01d902150501010e0a1812170601181c090b01100502000012cf0268040207031818180e0a1503170d06050101120512cd0203000012bf3600050601a10201000012850700050601f30100050601d90201000011cd02050218150327071724030c010c0511cb02031a00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1373,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xfd5020116020f0925040401011d14030d080110050fd31700056701cf02050101072816630f0817200307091000062e01cd0100050601bf0100050601af0100050601ad0100051c019f020d110e170117170119080d0309101000057e010f95020100000f8f020206151c170c0b0101180b04090d0403040112050f8d020300000f872500050601ff0100050601eb0100050601e50100050601df0100050601dd0100052101d1020e0f100412060b20020316021808030e10050ecf020300000ec5020100000eb9020c180709030512641a39020508010e05023400430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1373,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block17 (.nil))
      36 250 0x11c5021901061811071417041917010c0d0e0511c31500053501b90100053501a902090301171a0b0d0444090a02020210000501a60111a10202010e15052015071418100502020e05119f0203000011910201000011892100050601ef0100050601e70100052201dd020c270104041418130202310207010a0101010101141700053d01d90100051f01d302122e2f04180502170b09020201010e0510d10203000010c71a00051e01c502040501190e221701180b050e030c0301101300051c01bb0100051c01a9020a2642030101010b1e06010907090e05020000108b0201000010811d00050601fb020100000ff702010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1373,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block18 (.nil))
      35 297 0x13f9020d4f01020102010d2510030102010e0513f7020b07010429210a0b210e0d0903040e0504000013e702043f0912180238010d030a0513e33a00052b01cf0100050601c30100050601bd0201000013ab02041f18060a0860060f01280a18010e0513a90203000013890210020703010201300a15112f0109070501010101143600054101ef02130308170118080d0201182104040701100512eb1600053d01e90100050601df0100053701d90276022f012902020201181503020701080502120502000012cf0209040415043272041303260f0c0512cd0203000012bf3200050601a3020100001287020c04022e02182917081206010c0512850203000011f51e00050601d90201000011cd02174704130119030b0d020a0d0c0511cb02031a00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block13 (.cons rankEight1155Head1277component_07Block16 (.nil)))
      19 1362 0x15b10200050601ed0100050601c901000506019901000506018b020100001485020800190bb20115ad02000ae528b909861b90e2c098ed10a3d4d9dbdb0bd0aa9bc1c107b38f9d92b505b6c6f39ec903f08e8995eb02bbdab4b0e702a9d59f8d8d01bdb69fb6f10187a6dfcbe3639cb584af2d8cf599a11b87dff5c70982cad1ed0894a3d19307cba1cdf302dc8bf0b102c3e0c4d101d0edc3b7018ae09db545cf96bd1fd2c4b312fea98509f9839b05f1bbb702db989373ddb16bd1d161adaf20b9e520a1dd13bca308eced06809902f9cf01d1c16ddf35f91df7270ae501b7001901c60115ac02000501c601e902000af728cb09861bbe84a8dfcf10bee8feecc90be3dda3dfeb07bfbbae82e705bfcdd4f9c303f6c9e19ff902bfe98fabcd01bff2a2e6fb64c1f9ece52dd894bd8b1bb4f2d7ed0991d0f2cf08a1f1eeb107d7f682d102e0d0cfbb02c7fcd69b01d3c9fcbd6095feb341cc919f2087aa9111f1edb709afb9a904ca98a702c78fd1759ebb6d859b20eff720a1dd13dce10191000601c60102fec503000501c60136d31df7240af707001a01c601e801000504c301c502000b8128d509861bd7978dbfe910cdf4a1d9bf0beec0e19bad07c6a99afa9105c4d1b5f39503fa95cb898f02c28ddea8db01c1a1ebe59d659df5b5832e81fb988d1bcdfd8ebb0999ff84e908a9b9e29707defa9ff702e393a0dd02caa8dffd01d58bc6eb60edfda54288939920a4d4b712829cc109b882df04ceb0d102c9baf77689dd6de8fd218e8120a1dd13eee70191000701bd0181a302000601bd01851df7240b8106001a01bd01c401020000000b8f28e309861bfab1b493a710e38485d8b10bfdcc8488a307cff699edff05cbd6d79dbb02c5a7b3a4d501c397d1fcb3669ed5cdad2ebcbe97c31bf18bdaf509a5d99ea708b484ead907e8e6c8f902e6d6f8f302cdccedd301d79ac8c561e995ab42dc95f720cddcb9129991cf09c4839104d49fbf02ccddf9779ff36ef4d321b88f20a1dd148889018e000701c001858d02000601c001cb1df7230b8f06001a01c0019501010000148902000b9328e709861c84b8f686cb10e988c6eaad0c81f3e9b9d707d2d5abeac305cdd897ce8f02c69cb9a3c101c3ddef95a766c3ba9db92ecd9abbf71bfb8ff0e109a985a5cb08b787ffb507ebced4d502e7d7ffe702cec4f1c701d7e7fff1628caebf42f496db20d9ba95129fd7d309c7ba8d04d5f68302cdd5d577cae76f9cc721c49320a1dd148fa50191000801c0019901000601c001df1df7230b9306001a01c0018801020000148302000b9528e909861c89bcd7809d10ec8ae7b3ab0c8487dc92b107d484f4e8e505ced8f7e6b902c6d6fca2f701c480fde1e166d5ecc5bf2ed5c8ce911c8091fbd709aadba99d08b8c9c9e307ed82dac302e898c3a102cf80f3c101d88edbc7629dfb894380978d20dfa98312a2fad509c995cb04d6e1a502ce91c377e0a16fb0c121ca9520a1dd1492f30191000701fd0186df02000601fd01e91df7230b9506001901fd011482010200002301161717130405131b0f0c0c0000001104151a010f1c0103042d0f0602010110270007160102020f0a2606581a0702191814050e0f000a01c4010b9928ed09861c93c498f3c110f28fa8c5a70c88afc1c3e507d6e486e5a905d0dab8978d02c7cc82a1e301c4c79afad566fad195cb2ee6a4f2c51c8a9691c309ae87b0c108bbccdebf07efeae69f02e999ca9502cff8f7b501d8dc92f362c1949d439897f120eb86df12a9c0d909ccccc704d8b7e902cf899f788b956fd8b521d69920a1dd149a8f0cee9106b9f90387eb01e1a16ddf37fd1df7230b990add09fd0983038101e701a5694d372321150f0b070503011313f5010101ba001d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block21 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankEight1155Head1277component_07Block3 (.cons rankEight1155Head1277component_07Block6 (.cons rankEight1155Head1277component_07Block9 (.nil)))))
      17 1006 0x74301ad01000d430132042604040101052507120303010e0f00204501cf0201000014ab0700050601fd0201000013f10207020f04061718011818270201030301100513ef0203000013eb020124001407f50114cb02000af728d309861bd2c48e91a710cb8fa28ab10becc1e1bea307c586f89bff05c3dab683bb03f9c0cb94e102c1d7d2ded501c181b1d2b3658cf5b7ad2dfa9e8dc31bc9abd4f50998b99ca708a886ecd907d7f682d102e2d7cef302c7fcd69b01d4e7e2c560dddbab41cc919f209f9eb911f1edb709afb9a904cdcdbf02c2f4f375f5f362cfe520eff720b9e513dce108fbcf06809902fec5019b000501c60136d31df7240af707001a01c601ca0102000014a902000b8128dd09861bebe9d3bfd110daa5e5a6970bf7ada3e4b507cbf9f3eeb905c8e1f78cdd03fd8f8bf6e702c3fdfbfa9301c2b1fdc9a565e9b5cafb2ea4a3ff951be2c8e5f309a0edccd108afd4b2af07defa9ff702e59c90e502caa8dffd01d6aabda361b69bed4288939920bcdecf12829cc109b882df04d1e8f902c2f4f376e1e563aa83218e8120b9e513eee70983e90680990381a301d1c16ddf37851df7240b8101ac001901bd0114a802000504d7010b8f28eb09861c8f9e9b80bf10efc5a9e6d90c86c3e7809b07d5ce87aed705cfecb8ccf302c79a82ba9d01c4a99b89ab66eaf5e6b52edf92d1bb1c85f1cabd09acd0c3bf08baa7adc107e8e6c8f902e8e2b9eb02cdccedd301d8bb898d62b28fe342dc95f720e685a1129991cf09c4839104d7dc9702ccddf977f8eb6ef4d321b88f20b9e51488890188000701da01858d02000601da01cb1df7230b8f06001a01da01f9010100001a010201080e19012b040117250504041016000903870113ed02000b9328ef09861c99ad9d938310f5ceab8bb50c8aeee7f5ef07d8af9f9cbb05d1efb983e702c88fdfdee901c4efecd2bf678ff5eea12eeffbb28f1c8ffd9e8909afff8a8308bdace2fd07ebced4d502e9e4a0ff02cec4f1c701d988fa9962d5c39742f496db20f1ebdd129fd7d309c7ba8d04d9b3fb02cdd5d578a3ff6f9cc721c49320b9e5148fa5018c000801c0019901000601c001df1df7230b9306001a01c001ec0102000013e702000b9528f109861c9eb4de9ca510f8d2ebdde30c8d84a8b0d907d9dfeb93ad05d2f0f99fa102c8caceb18f01c59395b78967a2b5f2972ef8afe2b91c958387ef09b1d6ada508beefbddb07ed82dac302eaa594c902cf80f3c101d9aff2df62e79cf14380978d20f7defb12a2fad509c995cb04da9fed02ce91c378b9c96fb0c121ca9520b9e51492f30cee9106bee10386df01e2c96ddf37e91df7230b950ae509fd0983038101e701a5694d372321150f0b070503011313e6010201c3001b0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2093 0xdb92b8709861499a7bfb0d5099791f9f39b06dde2bfe5c70387dba8d18901eb83cbca9f7b8e898ec137fae19def21c9d3f8a90b98c6d2e30a8fd8ba9d09bab1b1ff03aff2e8df0393bb90d501f289f0b375e590f756000501b201cac6f503001201b201cbdf5a82f728b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201b901000504b401b702000dbb2b890986149ca887f2cf0998c0e0d78106dee2d7fbc5038895caf2ab01eba6c6c4cd7ba0b191d338838ad9bd21ced39c8b0b9a9bded90a919998a709bbe5b7ed03b0b3888d0393f792cf01f2adf1c975f6d3d558000501af01cfd9af03001101af018fe18d5a82f728bebb18a5bd0c000701af01bc9b02000b01af01bb01001a01af01b601000605da01c52b93098614abaaf2bcb1099faae2c9ff06e3e3d0e9bb038ab8f698d501ecd5ada8b37bfbf9a1ad38acda83c321e7cfcef50ba2c59aa70a98dceed909c2e9d59303b2f4a4f30396a39cb101f3e1f7b776cea1ab54000501d301e9b502001209f70190cbf35a82f728dcc518b7c30c000701d301be01000a0cc101200dc503001a01d301a9010100001e02032227182307080d040301020e0000006e054d162b0202020105070b01010e26000b078401cd2b9b098609a4e5fdd99706e7e4b1c1b3038ca1ff9ddd01ede19991eb7cc599adf538cdfff1fb21fbccddfd0ba999c9ff0a9edfe78109c8b9eccb03b4f5a2ab039893a49901f4f1fc8f7794aca3408c8aff22fdffb956001201ac01a1ab5a82f728f4cd18c5fb0b000701ac01c0ed02000b01ac01cd01001a01ac019f010100000f9902000dd32ba1098609a8f2b284c906eae4fa83ad038dd0e681c301eeca8a80f57cfc91b7ab38e6fca4e5228acac9a30bae98ede10aa3a2819f09ccd5fe9503b6b680b50399c7aa8701f5ddffd177c8f4bd58000501ac018db6e703001101ac0191e1b55a82f72986d318d0e50c000701ac01c2b302000b01ac01d301001a01ac0198010200000f9102000dd92ba7098609acfee6affb06ede5c2c5a7038effcce5a901efb2faefff7db389c0e138fff8d7cf2299c8b4c90bb39891c30aa7e49bbd09d0f28fdf03b7f6debf039afbaff501f6ca839377fdbcd758000501a9019cee9503001201a901a1bf5a82f72998d918dbcf0b000701a901c3f902000b01a901d901001a01a9019001000506f2010ddf2bad098609b18b9adbad06f0e68b87a10390aeb3c98f01f09bebdf897dea81ca973998f58ab922a8c69fef0bb897b5a50aaca6b5db09d58ea1a903b9b7bcc9039cafb5e301f7b686d578b284f14f000501a601aca5c303001101a60192e1c95a82f729aadf18e6b90c000701a601c5bf02000901a6011f0ddf03001901a6010f8902000502fd01f502000df12bbf098606f9e7e4cd8f0394bae7f4c101f2d6beaca77f8ee9e6b939e3eaa2f722d5bfe1e10bc795a0cb0ab9ed84b509e1e2d68703bdf9d6e703a0cbc7ad01f9fa919b79cfddbf4c000501d701dacbcd03001201d701a1e75a82f729e0f11986f70b000701d701ca9102000b01d701f101001a01d701f401020000010405121005081960130d280a0d0101100000001e0d03021812061809070201020201120608100610031630000a08ef010df72bc5098606fce8ad8f890395e9ced8a701f3bfaf9bb17fc5e1efef39fce6d5e122e4bdcd870bcc94c4ad0abeaf9ed309e5fee7d103bfbab4f103a1ffcd9b01fae694dd7a84a5d9408c8aff23ea82fb51001101a60194e1f15a82f729f2f71991e10c000701a601cbd702000b01a601f701001a01a601ed010100000ee902000dfb2bc9098606fee8ddbb850396de939aeb01f485a5908d7feab1f6933a8db9ccfd22eebc94cb0bcfbedc990ac1b0dae709e8e6f3ad03c0baf3cd03a2f7d18f01fbae97897aa7ab95408c8aff56000501a601bdbd9703000e01a6018ccd5a82f729fefb1998fd0b000701a601ccdb02000b01a601fb01001a01a601e801000503ef01e702000dfd2bcb098606ffe8f5d183039798b5bc8d01f4a8a08abb7ffcd9f9a53a95e388cb22f3bbb8ad0bd193e88f0ac2f1b8f109ea9af99b03c0fb92fb03a3b3d38901c0b4e3c77ab8edf34091cbed50000501a401befdb503000d01a40195a1fb5a82f72a84fd199ccb0c000601a40103cd9d03000a01a4010dfd02001a01a401e601000603e401892bd709860785ea86d4f70399f68383d901f5fa81e8cf0180eaca8c913ac7dbee9f2391b78ef90bdb92afd30acbf5edad09f2d39caf03c3fccf8f03a69bdee501c1d9fdab7ba1fea740c8d4b94d000501a501cdffe103000d01a50196a28f5a82f72aa98919b29f0c001201a5011e0e8903001a01a501d901010000010700810ecf02000e932be10986039c99aeaa8301f7a8e8ccb50181c6929beb3af1ab98a523aab3c1e30be3bbeba10ad3b9c3df09f9d7b9d503c6bdebf503a8c7e8c701c2e3d2e97bf9cbfd40f6c6a3550005019b01dac1db03000d019b01978cf55a82f72ac79319c4a50c0012019b011d0e9303001a019b01ce010200000ec302000e9f2bed098601f8facaaac90182b482aed73ba3a3fdf923c8af98af0bedbab2e50adcbdf89b0a828fdce903c9bfa88903abaff4a301c488eccd7ce2dcb141adceef4b0005019201e9c48703000e0192018d895a82f72aeb9f19d9f90b00140195019f01001a019501c201020000000ea72bf509860182fda2bb9f3bc4c9ecb123dcaca7b70bf48ee2bd0ae2c0f0c30a87dff4a103cbc0a5c103ad9ffc8b01c4f6fde57da8e7a941d2a9f71d9190d111f3c5cf099481c90494dde702bfd1f10198e2c16ac5fb2b83a7208fd713a3810cee9106b6ab02f5e501e0a375bd35b320851c0ea70ad709fd0983038101e701a5694d372321150f0b07050301130eb90101019800390101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block22 (.nil))
      26 2017 0x2c211a191803100301020a000000090d270d01092402161b13060c1b000b069301d32aa109861fd5bcab95e113808acd8d8708d1bf8091c906aad8ef84ad02f0bfd5b0c301dd8ccce9f573e88feeab34d29ebde51fcaf8d8a30ac3d2f2e109c2f2fc9f08f2d387950396a6a9b502fbc6ad8701f3e3e5d356000a01c001f7ecbf03000901c001a3b48903000601c0018ab57290f92685d3208fd716e9e50e000701c001bad902000601c0019f2085220cd306001a01c001d30100080c890110d102000cd52aa309861fdabda483d713838b95cf8108d2ede6f5af06abd9879aab02f0f9f7d1e501ddafc7e4a373fab7f1bd34dac7f9b31fcff7fc850ac5a7fed709c4b3daa908f4878d830396e6c8e302fc82af8101f48aabd55b000a0ac901fdd88903000901b901a49eef03000601b9019fe372a2ff268bd5208fd716edb30e000701b901bb9f02000601b901a92085220cd506001a01b901d001020000000cdb2aa909861fe9c08ecdb9138c8cef94ef08d6fa9ba0e106aed9cfdca502f2a8deb5cb01de98b8d3ad74b1affaf334f3c4ac9d1fdef5e7ab0acaa7a2b909c8f5f4c708f8a39ecd0398a7a6ed02fdb6b4ef01f4fdfddb5d000a01b9018f9ae703000901b901a6dfa103000501b90187dfed72d991269ddb208fd716f89d0f000701b901bcf102000601b901c72085220cdb06001a01b901c5010006039301e52ab309862082c4eaf387139b8fd9ded108dde49d93df06b3dac8ca9b02f4cc89dbf501dfc79fb793758cf88acd359d93d6a31ff7f29a950ad2d0de8709d0b9caf908ffa7bbf3039ae8c3d302ffe2bed101f6bedbe5560009038d0125acb4d904000901da01aaf59f03000501da0188cad373b3af26bbe5208fd7178aa30f000701da01bfcf02000501da013ff92085220ce507001a01da01b5010100000a070805044416010525070c05040202150005038d014008170113150303030a0a000a038f010cf92ac7098613b995aef29508ebb8a0f9db06bddcbaa68702f992e0a8c901e2a4ecfedf76c488aa8135f0b2aaaf20a9eaffe90ae3a3d5a309dfc0f7dd098daff6bf039feafd9f0384bad29501f9c097f971b4b9b755000501b301d2a7ff03000901b301b3a19b03000601b301a09f74e7eb26f7f9208fd717aeaf0e000701b301c58b02000601b301dd2085210cf906001a01b3019501000507b0010cff2acd098613c29788b88308efc4d5a58d06c0dd82e88102fac1c78caf01e38dddede976fb80b3b73689aedd9920b8e8eb8f0ae8a2f98509e48391fb0991cc888903a1abdba90385eed88301fab3e9ff51000a01dd01e2eac903000901dd01b5e102000604ca018ae0a9759dfd2789ff208fd717b9990f000701dd01c6dd02000501dd0140fb2085210cff07001a01dd018b0101000018011603300e0504011221060a02030110000000090417021212020a171918190c26000b07ac01832ad1098613c89899bbf708f2a2a2ecd906c2ddb393fd02fbb68bcef301e3d3d3e2c5779fd0b9db369a81d4b520c2e7b2d30aebcd90f109e784ce8f0994b493e503a2ac9a850386e6dbf701fb80f68350000a01b601edeca503000901b601b7b79903000601b6018b8575c289279683208fd717c0b50e000701b601c7e902000601b6018f2085210d8306001a01b6018501000505cf018302000d852ad3098613cb98e1fdf108f3d189d0bf06c3ddcba9fb02fbf0adf09501e3f6cedcf377b1f8bced36a2ab908320c7e6d6b50aeda29ce709e8c5ac990995e899d303a2ecb9b30387a2ddf101fba7bc8554000901b70123f3ad9304000901b701b8a1ff03000501b7018ba0b375d48f279c85208fd717c4830f000701b701c8af02000501b70141992085210d8507001901b7011082010204000801b7019d2aeb098613ef9fc895a9098482dafe8706cfdfedb1e30381abc8ffad01e79a92999b798dd8e2c537869cdbab2183de83cd0b819fabef09face959109a6d8dffb03a8efb1db038cf2f5a901fef6849d0189ac97c7408c8aff24b5b7bb5d000801b6010593e3cd04000601b601a0db77acd727e49d208fd717efab0e000701b301b4bd02000901b301210d9d03001a01b301df0101000001070081000da12aef098613f5a0d9999d0986e0a8c5d306d1e09ddddf0382a08dc1f101e7e0888df779b2a8e8e93796efd2c7218ddccb910b84c9c3db09fdcfd1a509a9c0ebd703a9eff0b7038deaf99d01eed9e2ab7492f08f5f000501af018ce9bd03001201af01cbb75a82f727f0a117f6c70b000701af01b5c102000b01af01a101001a01af01d90100050388010da32af1098613f8a1a1db9709888f8fa9b906d2e0b5f3dd0382daafe39301e8838388a579c4d0ebfb379f998e952192dbeef30b869ecfd109ff90afaf09aaf4f1c503aab08fe5038ea6fb9701eefde3c174a4b2ed55000501d90191fbf703001101d9018de0e55a82f727f6a317fa950c000701d901b68302000b01d901a301001a01d901d701010000100401010c091e181302010149120005120103031d0312781503300f040401010e0f000a01b6010dad2afb09861487a48ca4f9098ef9919cb706d7e1aee1d30384fddb89bd01e9b1e9ec8b7aa098fbd537c8e8b89b21abd8a1dd0b8ec88b9f0a86d485e109b1f98eeb03acf1accb0390d384f901f0b1e9af74fc80c3408c8aff22abd89911bdbd97099481c90494dde702bfd1f1018ecbcb5a82f72894ad188c9b0cee9106b6ab03b8cd01e0a375bd35b32085200dad0ad709fd0983038101e701a5694d372321150f0b07050301130fc9010101ac002b0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,1,true⟩],1531,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block23 (.nil))
      31 2414 0xbfb29c909861df992e5b19911fbf1d6b78f0895b3d5eac105fed0c7bd8502dcbbf1f8eb01d18aaae28d6dc2aee49331e3fdfefd1def98b2cb09fab2e6990980d2d0e708b4e185ad03809bc5cd02e6f5d78f01e6c3dcfb5800050db90147e4ab8322f6ef8708000801bb0104fed98102bfd1f17fdecd6bf6f123fcfb208fd715cafd17000701bc01a2d102000501bc013be72085220bfb07001901bc011281010104000712a9010c8729d509861e9798bac4dd128df589c2eb089dccbec1a50684d1d8c0f902df99bfc0b701d2dc8cc0a16eb09ef6ff3295f6e4d11e8d9489970a84b1addd0989d785a308bd99a8c103839d81e102e9dde2eb01e8ab818769cdddc95b000501d30199f4c303000901d30183d9e503000501d30180dee16ce39524a187208fd715e0d10f000701d301a5f502000601d301a32085220c8706001a01d301e70100050ac20107270b0118150101190420050403011010000805fc01db02000c8d29db09861ea69ba58ebf1296f6e388d908a1d8f2ecd70687d2a182f302e0c8a6a49d01d3c4fdafab6ee79780b532aef397bb1e9c91f4bd0a89b0d1bf098e999fc108c1b5ba8b0384dddfeb02eb91e8d901e99ed38d6a82a5e35e000501b801abb7a103000901b801869a9703000601b8019eeb6d99a724b38d208fd715ebbb0e000701b801a7c702000601b801c12085220c8d06001a01b801da01000607b7019129df09861eb09d96eaab129cf7f48ccd08a4b6c0b4a30689d2d1aeef02e1bceae6e101d48af3a4876f8be786d932bfc68ed71ea690bc810a8cdae9ab09919adbd508c49dc5e70385de9ec702ec89eccd01e9ebdf916aa5ab9f5a000501b801b78eb503000901b80187efe303000501b80181c9c76dbdb324bf91208fd715f2d70f000701b801a8d302000601b801d52085220c9106001a01b801d10100050fa1010c9729e509861ebfa081b48d12a5f9cdd2bb08a8c2f4dfd5068cd399f0e902e2ebd1cac701d4f3e493916fc2df908f32d8c2c1c11eb58ea7a70a91da8d8d0995dcf5f308c8b9d7b103879efcd102edbdf2bb01eadfb1976ad9f3b95b000501bb01c8d19303000901bb018ab09503000601bb0189d16df3c524d197208fd715fdc10e000701bb01aaa502000501bb013cf32085220c9707001a01bb01c50101000011b502000c9f29ed09861ed3a3e4ebe512b1fbefdaa308adfe8feeed0690d3fac8e102e4d4dacfcf01d5ffcffcc9708bff9cd732f9e8aff91ec98bb6af0a98aebce5099bdfee9b08ce89eee903899ffa8902efadfaa301ebf9c99f6b9ffeb164000501d101dfffbb03000901d1018ddbad03000501d10182df896ebbdd24e99f208fd7168bf90f000701d101acbd02000601d1019b2085220c9f06001a01d101b401020000640f05151b2a0302010c0c04141913000807b90111ad02000ca329f109861edda5d6c7d112b7fd80de9708b0dbddb6b90692d4aaf4dd02e5c99f929301d6c5c5f1a570b0cfa2fb338abba7951ed389fdf30a9bd8d4d1099ee1aaaf08d0f1fac5038aa0b8e502f0a5fe9701ecc6d5a36bc383ed408c8aff23ebd6cf67000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001a01bb01ac01020000119d02000cab29f909861ef1a9b9ffa912c3ffa2e5ff08b696f8c5d10696d58bccd502e7b2a8979b01d7d1b1dadd70f9efafc333abe195cd1ee7878cfb0aa2ad84a909a4e4a2d708d6c291fd038ca1b69d02f29685ff01ede0edab6c898ee564000501b8018384f703000901b80192dc9103000501b80183df9d6fa881258dab208fd716a1cd0f000701b801afe102000601b801d72085220cab06001a01b8019c01000602f401af29fd09861efbababdb9512ca80b3e9f308b8f4c68d9d0698d5bbf8d102e8a6ecd9df01d897a7cfb9719ebfb5e733bcb48ce91ef185d4bf0aa5d79c9509a7e5deeb08d9aa9dd9038da1f4f902f38e89f301eeadf9af6cac94a15a000501bc018edc8b03000901bc0194b1dd03000501bc018489f96fcc8d2599af208fd716a8e90f000701bc01b0ed02000501bc013deb2085220caf07001901bc0111950101000010fb02000cbd2a8b09861f9eb1f9dccf12df84afb7c908c2bc95c7e7069fd6e592c302ebbedcc2cd01da8c84a7fb729ed7cbe533f6d6ae8b1f9480ceed0ab1aaefcf09b2aaf1b108e396c6db0390e3d0bb02f6b297c901f0bbe3bd61000a01b901b7cd9103000901b9019a9da703000601b9019fbb70cab725c3bd208fd716c28b0e000701b901b4d702000601b901b12085220cbd06001a01b901fa010006038b01c12a8f09861fa8b3ebb8bb12e585c0bbbd08c599e38fb306a1d795bebf02ecb3a1859101dad1fa9cd772c3a7d2893487a9a5a71f9dff96b10ab4d587bb09b5acadc508e5fed2b70391e48f9702f7aa9bbd01f188efc156000a01d201c3a4a503000901d2019bf2f303000501d20185ca9770eec325cfc1208fd716c9a70f000701d201b5e302000601d201c52085220cc106001a01d201f3010100000b04060906074d18180c050403010e14000703a00110e902000cc72a9509861fb7b6d6829d12ee879a81ab08c9a697bae506a4d7de80b902ede287e8f701dbbaeb8be172fa9fdbbf34a0a5d8911facfd81d70ab9d4ab9d09b9eec7e308ea9ae4810393a4eda102f8dea1ab01f1fcc1c75b000a01b901d4e78303000901b9019eb3a503000601b9018aa171a4d525e1c7208fd716d4910e000801b901b501000601b901e32085220cc706001a01b901e801020000000cc92a9709861fbcb7cef09312f187e2c3a508cad4fe9ecb06a5d7f696b702ee9caa8a9901dbdde6868f738cc7ded134a8cf93df1fb1fca5b90abba9b79309bbafa5ed08ebcee9ef0393e58ccf02f99aa3a501f2a387c95d000a01ea01dad2cd03000901ea019f9e8b03000601ea019fcf71b6db25e7c9208fd716d7df0e000701ea01b7fb02000501ea013eed2085220cc907001a01ea01e50101000003010314053161150318180d06060e00000006030201015701071104018824020a0b021029000701c401010700810000000ccd2a9b09861fc6b9c0cbff12f788f3c79908cdb2cbe69706a7d8a6c2b302ef90eeccdd01dca3dbfaeb73b197e4f534b9a28afb1fbbfaecfd0abed3ceff09beb0e28108eeb6f5cb0394e5cbab02fa92a79901f2f093cd0189ac97c7408c8aff24e6a9e111bdbd97099481c905a0f3d702bfd1f10186caab71dae725f3cd208fd716defb0cee9106b6ab03b98701e0a375bd3f812085220ccd0ad709fd0983038101e701a5694d372321150f0b070503011310dd010101bd00350101000100
      (by decide) ⟨765, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block24 (.nil))
      25 2324 0x13df02000ba728f509861ca6eb91a8bd10fdd9f0e58b0c90d2bea3d107dc85f98b8505d4c8d0a1d902c9acd383d701c5cdfecf8167c19de09f2f86b0b7b11c9db6d4b709b4bcf1bd08c1b3e1c307f9d78fa102eb91a0c102d39d858b01d9f0e0a761000501c10143ec9acf2181c8e312c0b5e709d8ccf904dbd3c502d2aca178ddc16ac5fb2280a7208fd714b3b127000701c1018bd502000601c101c31df7230ba706001a01c101de01000501c101d302000bab28f909861cb0ed8384a91183db81e8ff0c94f7ef81ed07dee3c6d2d105d6c980cdd502caa197c69b01c693f4c3dd67e5ede6c32f9783aecd1ca7b59bfb09b7e789a908c4b59dd707fcbf9afd02ec91df9d02d49588ff01dabdecab60000601c101849bb3218d9ff712c6fbeb09dc83f504dda99102d3a3fd79889d6ac5fb228cab208fd714bacd26000701c1018ce102000601c101d71df7230bab06001a01c101d201000501c101cd02000bad28fb09861cb5edfbf29f1186dbcaaaf90c978ac7b0fb07e092adb6b705d7c998e3d302cadbb9e7bd01c6b6efbe8b67f895e9d52f9facea9b1cacb4bfdd09b9bc959f08c5f5fbe107fdf3a0eb02ecd1fecb02d4d18af901dae4b2ad60000601c101909be521938bc112ca9eed09dddfb304de93f702d3dfeb799dcb6ac5fb2292ad208fd714be9b26000701c1018da702000601c101e11df7230bad06001a01c101cc0102000013bb02000bb3298109861cc4f0e6bc81118fdda3f0e70c9dc2d0bea507e49ee1e1e905dac9e1a5cd02cc8aa0cba301c79fe0ad9568af8df38b2fb8a99d851cbbb2ab8309bebbb98108cab895ff08828fb2b502ee92dcd502d68590e701dbd884b366000601c501b49cfb21a4ce9f12d487f309e2f1ed04e0d4a902d593b579ddd56ac5fb22a4b3208fd714c98526000701c5018ef902000501c50138ff1df7230bb307001a01c501ba0102000001070081139902000bbf298d09861ce2f6bbcfc511a1e0d6fcc30caab2e2d8f907ecb7cab8cd05e0caf2a9c102cee7ee92ef01c8f1c28ba9699cfe85f72feaa282d91cd9ae81cf09c8ba80c508d3bccabb088ac7d5c902f19498e902d8ed9cc301ddbfa8bf6a000501be0144fc9fa721c7d3db12e7d9ff09ed96e104e5d58d02bfd1f17adde96ac5fb22c8bf208fd714ded927000701be01929d02000601be01bb2085230bbf06001901be0113980200050cbb010bc9299709861cfbfb97f59311b0e3c1c6a50cb5909cc4bf07f3a1ccabcb05e5cbeb97b702d18b99b99901caa0a8ef8f69f8c695d13093f1acdf1cf2aab4b909d0e3bc9308db80a0ed0891cbf2ef02f3d5b5cf02db99a6a501df8086c95d000601f001b8a1a121e4edcd12f8898909f5e09704e9eb8b13000501f001c8cf6ac5fb22e6c9208fd714f0df0e000701f00194fb02000601f001ed2085230bc906001a01f001fd0101000012010c021f02191601011c140c010804100000003310020318100b11030111060118170103090c01142e000b04d001cb299909861d80fc90e38911b3e48a889f0cb7a2f4f3cd07f4d0b38fb105e6cc83adb502d1c5bbdabb01cac3a3e9bd6a8aee98e3309c9ae8ad1cf7a9d89b09d2b8c88908dcc0fef70892fff8dd02f495d4fd02dbd5a89f01dfa6cccb5c000601be01c4a1d321ead99712fbac8b09f7bbd504ead5f102bfd1f17bddfd6ac5fb22eccb208fd714f4ad26000701be0195c102000501be0139f72085230bcb07001a01be01f701000601be01cf299d09861d8afe82bef511b9e59b8c930cbbc8a5d1e907f7ae80d6fd05e8ccb3d9b102d2ba809cff01cb8999de996aafbe9f8730aceddfc91d81a89fdf09d5e2dff508dfc2bb8b0895e884b902f59693d902dccdac9301dff3d8cf5c000601be01dca2b721f6b0ab1381f28f09faf2d104ecabbd13000501be0188d96ac5fb22f8cf208fd714fbc90e000701be0196cd02000601be018b2085230bcf06001a01be01ed01010000000bd1299f09861d8ffefbaceb11bce5e3ce8d0cbddafe80f707f8dce7bae305e9cccbefaf02d2f4a2bea101cbac94d8c76ac1e6a29930b5979b971d86a7c3c109d7b7ebeb08e183999508979c8aa702f5d6b38702dd89ae8d01e09a9ed163000501ce0145e8a2e921fc9bf51385959109fcce8f04ed96a314000501ce019e876ac5fb22fed1208fd714ff970e000701ce01979302000601ce01952085230bd106001a01ce01e70101000016370f03023c0302040201010c12000a0682010bd529a309861d9a80ed88d711c2e6f4d28107fbbab582af05ebccfc9bab02d3e8e780e501cbf28acda36ae6b6a8bd30c5ea92b31d90a68b8509dae283d708e484d5a9089a84968302f6d6f1e302de81b28101e0e7aad557000601cd0180a3cd2287f389138bdb950a80858b04eeebef02bfd1f17cc8e36ac5fb238ad5208fd71586b326000701cd01989f02000601cd01a92085220bd506001a01cd01dd01010000080704015d1a01042c010a10000704b60112cf02000bdb29a909861da983d7d2b911cbe8ce97ef07ffc6e9ade105eecdc4dda502d597cde4cb01ccdafbbcad6b9daeb1f330dee6c59d1d9fa3f6ab09dfe1a7b908e8c6efc7089ea0a7cd02f897cfed02dfb5b7ef01e1dafcdb5b000601bb01a4a4e32299b5e71395c49b0a8597c504f1aca102bfd1f17d88ed6ac5fb239cdb208fd715919d26000701bb0199f102000501bb013ac72085220bdb07001a01bb01ce01000501bb01b102000be729b509861dc789ace5fd11ddec81a3cb0887dfd284c505f4ced5e19902d7f59bac9701ceacdd9ac16c8b9ec4df3190dfaaf11dbd9fccf709e9dfeefd08f1cba48308a6d8cae102fb998c8102e29dc3cb01e3c2a0e75a000501bb0146eca78f22bcbba313a996a70a8fbcb904f6ad8502bfd1f17e89816ac5fb23c0e7208fd715a6f127000701bb019d9502000601bb01832085220be706001a01bb01b001020000129502000bf329c109861de58f81f9c111efefb4afa7088ff8badba905facfe6e58d02dad2e8f3e301cffebef8d56cf98ed7cb31c2d890c51ddb9ba3c309f3deb6c108facfd8bf08af90edf502fe9ac89502e585cfa701e5a9c4f30189ac97c747b4a9bb22dfc0df11bdbd97099481c904fbade902bfd1f17f89956baed923e4f3208fd715bcc50cee9106b6ab03a0b901e0a375bd3bbf2085220bf30ad709fd0983038101e701a5694d372321150f0b07050301131294010201be00310101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 202 0xfdd020301180f020501190e0601090d01040110050fdb020300000fd91d00051c01cb02102c14040b0d17011f110408010c1000062801bb0100050601b90100050601ab0100051c01a10211271c2201191106010d0201050f00062e010f9b020005060193020100000f8b0700050601f70100051c01ef02101319271d03012b0110010107040e050200000eeb1700050601e90100050601db0100052101d10205030302012c01047817151408090f0110050ecf020300000ec3020100000ebb02012400430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block26 (.nil))
      36 258 0x11c70200050601b70100051f01af021301282e0217120713070c0505010e0511ad02030000119f0201000011972000050601fd0100050601f50100051d01eb02040301020b3b5e4e0f0403010c0510e91200055c01e70100055c01e1020d251a1813190a0f03190a0510df021508072c1c1519130704090305040e0504000010d5020201161202185e1d07300c010b010e3600053b01d30203020201010108100e1b6515032e1b02100510d10203000010c91c00050601b70100051a019702161a1e0f18032904010205140c0f000520018f020100001087020403180913140809020201023c010604010112050200001085020100000fe102012900450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block27 (.nil))
      35 206 0x13fb021a072c060116210b0615020d010c0e0502000013e11800050601d50100050601cf0100050601bf01000506019b0201000013810700051e01fb0210020301270f0a262d02010d04060101100502000012f11900050601eb0100053701e102010805011805018c1813032b0601010e0512df1500051701d102070c1d140504070b321a12050c0512cf0203000012b31800050601970201000012850700050601e90201000011dd020a040354070529071001020201010101100511db0203000011d502012400450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1367,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block25 (.nil))
      22 1857 0x110c011404160b0d1a2b1101070103011000061601090118180f090f04051527080101010210110009058a0115e5020004000601d9011aedc899c5af108ec4f5dce90bc19ef8d4cb07a9c29e9ec705afc1d1f4a303eb8aa89c9902b8c0dfb4ed02a6d2fec48f01bbc0b99fdb0185f796cdc13c0005019d013ec0938ac9050065019801270add03001a02ef01e4010af70250c8d8ccd08d0add28ab0986629bd4ec852cd2b299eb1ae4d1a98d08f6f0b8af0889d8c8d107c5d1b6bb02d8c8989b02c1f0bce901cedec1dd5dfcb59340b08c951fa9bcb111c7a69d0999948304bce48702c185bb72c79b6b81e920a1dd208fd713adeb69000701d701f7b702000601d701d11df71c0add06001901d7010af20104000015c502000ae528b309861b81cbfcfd87109ac797e4d10bc9e9da918307aefdb9addf05b3c2b2cc9b03edf8c8db8102baa9e8b9f502a8aedee9e701bccca589930186db8898e962e4f4f8cd3eeee1d8b12cf3d888a31af8ceb89508fdc4e887088fdbc0f907cba1cdf302dac995d302c3e0c4d101cff8d9e55ec2c08b40e08ddd1fc0ead911d4b2a509a081fb04c08f9f02c2f4f3739cd36bd1d120b9e5208fd713bca301a90007028d01f9cf020005028d0135f91df7270ae5070019028d0115c402000509ee01091504130401171801130104180d06051000050a82011201020a262904031701180c08050e000816012e1f0e05031504190903070401010e0f000a09da010af728c509861baed4bcdaad10b5cca4b69b0bdd91f5b98107bba2d6aff505bcc48c928903f4b0d1e8ab02beb69ce5a702ac9d97becd01bf86f7d6b16489dd94ef2dbecda0e11ba5c7fa87098cc2d3ad089da28fd307d7f682d102df8baff102c7fcd69b01d2d3cff75fe098d941cc919f1ff5b2f311f1edb709afb9a904c7d0b502c78fd174dcf16d859b20eff7208fd713dce10194000601c30102fec503000501c30136d31df7250af707001a01c301ff01000604e2018128cf09861bc7d998fffb10c4cf8efffd0be7efafa4c707c28cd8a2f305c1c584ffff03f7fabab6ed02c0d9c88bd101c0b5deba9764e5a5a4c92de89ccae71bbec4acf10994ec8efb08a4e5e68507defa9ff702e1ccccd702caa8dffd01d494ae8160b7e6af428893992092cce512829cc109b882df04cbe6b302c9baf775c7d76de8fd218e81208fd713eee7018d000701c60181a302000601c601851df7240b8106001a01c601db01000504dd01ab02000b8f28dd09861beadfe781b510d9d38acdd30bf6f299eea907cbd4a7ddbd05c8c6ae99f103fcfbb3a4e302c3f1b7f4bf01c2aabb92d965e5bdbac72ea2beec891be1bfa79f09a0bfe2b508afaaf8cb07e8e6c8f902e58ea89902cdccedd301d6a2988f61b2b9c142dc95f720bbbdeb129991cf09c4839104d1d1fd02ccddf976dd996ef4d321b88f208fd71488890191000701d901858d02000601d901cb1df7240b8f06001a01d901aa0102000005050e06280c0c091b04060e18010e14000509010107008104000604ec019328e109861bf4e1d8dda110dfd49bd1c70bfb97caccc507ceb1f5a58905cac6dec5ed02c4e5fcb78301c2f0b187b5668a8dc0eb2eb391e3a51bebbdeee309a3e9faa108b2acb4df07ebced4d502e68ee6f502cec4f1c701d6efa49361d5befd42f496db20c794ff129fd7d309c7ba8d04d3a7c902cdd5d57787f56f9cc721c493208fd7148fa50187000704ed01869901e0a36ddf37df1df7230b930e001a01be019d01000504ed010b9528e309861bf9e2d1cb9710e2d4e493c10bfdaaa2fbd307cfe0dc88ef05cbc6f6dbeb02c5a09ed8a501c393ac81e3669cb5c3fd2ebbbb9ef31bf0bd92c509a5bf869708b3ed92e907ed82dac302e6cf86a302cf80f3c101d795ea955d000601c10180978d20cd80c912a2fad509c995cb04d492af02ce91c3779da36fb0c121ca95208fd71492f30cee9106dbd10386df01eab975bd37e91df7230b953b001a01c1019701010000148b02000b9928e709861c83e4c3a78310e8d5f597b50c81cfd3d9ef07d2bea9d0bb05cdc7a787e702c694e39ae901c3d9a1f6bf66c185caa12ecc8e968f1bfabbda8909a8e99e8308b6eecefd07efeae69f02e7cfc4ff02cff8f7b501d7e2f69966000601ee019897f120d8d7dd12a9c0d909ccccc704d5e7fb02cf899f77c7ff6fd8b521d699208fd7149a8f0cee9106de850387eb01eb8d75bd37fd1df7230b993b001901ee01148a010200001a1417040104250403180a020b010d0c100000000102121e18540f0c04030101141c0f070201122d000a01c5010b9f28ed09861c92e7adf0e510f1d7cedda30c8887dce79907d6caddfbed05d0c7efc9e102c7c3c9fecf01c4c292e5c966f7fdd3d72ee58ac8f91c89b9c5af09ade8c1e508bbb0e99b07f486f7e902e990a38902d1acfda301d8d6c89f0189ac97c743bc998720ea9abb12b3a9df09d1df8104d8a8ad02d0bce97888897094a321e89f208fd714a4f90cee9106b6ab0389bd01e0a375bd389b1df7230b9f0ad709fd0983038101e701a5694d372321150f0b070503011313f7010101bb00230101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1367,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 220 0xfdd0203010201030101010104580201015804020101541c0916050fdb020300000fd92300052001cb020c090303010a0a2f16073009020501050102121500052a01bb0100050601b90100050601ad0100051e01a1020f0a072b050d010901410601090e010110050200000f9b190005060193020100000f8b0700050601f70100051c01ef02040205290205761207051c190b050e050200000eeb1700050601e90100050601db0100052501d102041c030b251103010201180b110c01040101010114050ecf020300000ec5020100000ebb02012800430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1367,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block30 (.nil))
      36 292 0x11c90200050601b70100051f01af0243081805171f11010903040d000501be0111ad02030000119f0201000011990e00050601fd0100050601f70100052101eb021c03010a0c02181105020d042d0a0316100510e91600056601e70100056601e1020705020a230318150201180c0a0c0c010101120510df020935181713110b0407100a0504000010d7020b04011a14082603031818090a0101020101123e00053f01d30202040101010102191305185c081f05350301120510d10203000010c91e00050601b70100051c0197020e1101302c011b180904030601020e1100051a018f020100001089020f0405020b240e191a290c040c050200001085020100000fe302170d0c04140c0c110202010218181007010112050fe102033a00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1367,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block31 (.nil))
      35 241 0x13fb02120403163f04011c0d0d09030c010e0502000013e31800050601d70100050601d10100050601bf02010000139d02110402010f07021104030d2310090e05139b0203000013812000051a01fb02021c071b0c0a5e0c0e3011080c0502000012f11500050601eb0100053801e1027202010224254701020e07020c0512df1200051b01d102161b0118110711070f0903010d050102100512cf0203000012b51c00050601970201000012850201000011eb02120e0f0504172c02023e040302010101100511e92200051901dd020a0804020a0421380920021006010e0511db0203000011d502011c00450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block29 (.cons rankEight1155Head1277component_07Block28 (.cons rankEight1155Head1277component_07Block32 (.nil))))
      19 281 0x15e9020801020201302a0303302e32220e170310050101140515e7020a0d111d0325040718150309080103010201122f001001b6010c080501181503250b1503170102130410000501b701220c1919120302010612120602070702040101011415001301b101010c2a181205090e1a02080d01010e0f000e01af018f01002201af0115e9020f181501021817270a0909070c0515e7020701010101011602410105010e0a4601610c010c140515e50205000015c90201000015830201040102030201011841130902019a0f19100515810213101927140b011306170e0504030e0504000014df6400050601af0100051d01a1020c0419270404026b251a12050c05149f02030000149b02010000148d02012000230101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1973 0x40d0c041232011b220a010201010e0000000e12301006022b040105060b01020e21000b09f701bb2b8309861490f9f4c9990993abe3c49706dafdfc98b30386b9a196dd01eaa2adc0eb7adb91def537e3cdf0fb21bbe1f6fd0b93f5fcff0a8bc0b48109bbe5b7ed03aec091ab0393f792cf01f2adf1c975b4b3a354000501b201cfd9af03001201b20190ab5a82f728bebb18a5bd0b000701b201bc9b02000b01b201bb01001a01b201c301000502db01b702000dc52b8d0986149ff4a6efe7099a91fab2e906dffc8cfacd0388dba8e6a301ebd0b28a957bb6a6b68b388d85ea8521d4d0a6830b9c9ae2810a92ffecff09c2e9d59303b0fff9d50396a39cb101f3e1f7b7768bcfdd58000501a901e9b5d103001101a9018ffad55a82f728dcc518b7c30c000701a901bee502000901a901200dc503001a01a901b6010006049701cd2b950986099fca8cd89106e3facdc995038ac3aef2db01ecdbcfab9d7bff9daf8338ae98fe8d21e8c298bb0ba2ebb2e90a98ffb49709c8b9eccb03b2ffe6dd039893a49901f4f1fc8f76d1b3a53fe889e922fdffb956001101ac0190cfdd5a82f728f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac01ab010005049701a502000dd32b9b098609a3d49ab48f06e6f9be848b038bf1b3bc8501edc485a4837cb5f6c9dd38c787ad9321f7b7cea50ba7e7efb70a9dbf89c909ccd5fe9503b4bfd8c30399c7aa8701f5ddffd17785ddfb52000501c2018db6e703001201c2018fc35a82f72986d318d0e50b000701c201c2b302000b01c201d301001a01c201a4010200000c0f0310021e1d0a04050c111d0f0e14000704a9010f9d02000dd92ba1098609a7dea8908d06e9f8aebf81038d9fb885af01eeacbb9ce97ceccfe4b738dff5dc992286ad848f0bace4ac850aa1fedefb09d0f28fdf03b5ffcaa9039afbaff501f6ca839377ba88d153000501a9019cee9503001101a90191cfa95a82f72998d918dbcf0c000701a901c3f902000b01a901d901001a01a9019c01000509c0010ddf2ba7098609abe8b5ec8b06ecf79ef9f7038ecdbcced901ef94f195cf7da3a8ff9138f8e48b9f2295a2b9f90bb1e0e8d30aa6beb4ad09d58ea1a903b7bfbc8f039cafb5e301f7b686d577eeb3a74f000501ac01aca5c303001101ac01928f8f5a82f729aadf18e6b90c000701ac01c5bf02000b01ac01df01001a01ac0195010100000f8102000df12bb9098609b886df808506f5f3f0aad90392d7caaad701f1ce9380817ec7b4cf9f39c3af98b122c282dbb70bc0d69ebd0ab3fdb4c309e1e2d68703bbff91c103a0cbc7ad01f9fa919b798bb3a93fe889e923dacbcd60001101cd0193cec15a82f729e0f11986f70c000701cd01ca9102000901cd011f0df103001901cd010f8001020000150f2a06120c070101082b05050c010210000000012417070315180c1f1b02010c27000a0988010df72bbf098606f8f2e0e5cf039485cef48101f2b6c8f8e77efe8de9f939dc9dc7b722d0f891a10bc5d2db8b0ab8bd89f509e5fee7d103bdbf83a703a1ffcd9b40000601a601bfddff03001a01a6018ea75a82f729f2f71991e10b000601a60103cbd703000b01a601f701001a01a601f9010100000ef502000dfb2bc3098606faf2818cf30394f9d1fa9d01f2fc97c9ab7fa2c9a6b539ece791bb22daf18abd0bc8fb83bf0abbbcedc109e8e6f3ad03bebef9eb03a2f7d18f01bfb89dbb79e2cfe33fe889e956000501aa01b3d49103000e01aa01b8eb5a82f729fefb1998fd0b001401aa01fb01001a01aa01f40102030007059601f302000dfd2bc5098606fbf1d1a0c50395b3d3bdab01f39efef1cd7fb4e784d339f58bf6bd22dfedc78b0bcacf97d90abcfcdfa709ea9af99b03befef58d03a3b3d38901bfc8d6e179f488d53fedc7cb50000501a701b593c303000d01a70194ce8d5a82f72a84fd199ccb0c001301a7010dfd02001a01a701f201000501a701e502000e892bd109860781efb296b103988fdccfff01f4efeae3990180a299ba873aa6e8d4c922fdd8b2df0bd4c890f50ac5fc8a8b09f2d39caf03c1fed8d903a69bdee501c0ed93dd7adcde8140a4b19f51000501a701c48db703000d01a70195cdd95a82f72aa98919b29f0c001401a7018901001a01a701e4010200000edb02000e932bdb09860786edc2f8cb039ab1e49fc501f69defacc30180fdae919d3ad0a0cdd32396c6e1e50bdcecf5f70acdbbc38909f9d7b9d503c4bec18303a8c7e8c701c1f69bef7bb3fabb40d289a5570005019e01d0c8ad03000d019e0196b8835a82f72ac79319c4a50c0012019e011e0e9303001a019e01da01000502c0010e9f2be70986039d8dedb29901f7eedb9e8f0181eae0c6d13b81fdabdf23b4b1cdb90be6e5ef930ad6baeded0a828fdce903c7bea4cf03abaff4a301c39ad8eb7c9ccfe74188f2f9480005019f01dfc2a103000d019f0197b7cf5a82f72aeb9f19d9f90c001401a2019f01001a01a201cd01010000010700810ec502000ea72bef098601f8f9f8bf970182b3d7bfc93ba390bfe723c8a3bff10bedb6bffb0adcbab5850a87dff4a103c9be91d703ad9ffc8b01c488ac937ce2b3af41adb9b11d80e1c711e9be99098eef8f0492b2c102be9ea701988cd76a8a8d2b83a71ffdd11398970cee9106b2dd02f49301dfa574fb35951ff31d0ea70ad109fd0983038101e701a5694d372321150f0b07050301130ec4010201a500350101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block34 (.nil))
      30 2581 0xcc72a8f09861fa5e2a0ba9b12e3baf9efdd08c4bddaa79306a193d3a59f02ec94c8e2b101dabfc5a1b772b9d585a93482f88e871f9baebbd10ab3e4e99b09b4c6ebe508ea9ae4810391c2a3f702f8dea1ab01f0f4c8e158000a01bc01c09ac503000901bc019bbad303000601bc01bef771a4d525e1c71ffdd116d4910e000801bc01b501000601bc01e31ff3220cc706001a01bc01f70100050db401f502000cc92a9109861faae0b19cb512e6b9eaaad308c5ebdef0bd06a293a3b8f102eccecaa5bf01dae2acc9d972cbf2e3c7348b9cf3891fa0aaf89f0ab5b8fdb509b686ddcb08ebcee9ef0392829f9902f99aa3a501f19af98f5a000a01bc01c682eb03000901bc019ca4fd03000601bc01d49971b6db25e7c91ffdd116d7df0e000701bc01b7fb02000501bc013eed1ff3220cc907001a01bc01f401000501bc01ed02000ccd2a9509861fb4dcd2e0e912ecb7cba0bf08c8c7e8839106a492c3e09502edc2cdabdb01dba7fb9a9d72f0aea083349be6bd8d1faaa3f1bb0ab8e1a5e909b986c19708eeb6f5cb03938295dd02fa92a79901f1e7d9eb5a000a01bc01d1d3b703000901bc019df9d103000501bc0185fedd71dae725f3cd1ffdd116defb0f000701bc01b98702000601bc01811ff3220ccd06001a01bc01ec010005039001e302000cd32a9b09861fc3d78587b712f5b49cd1a108ccd1f5df8f06a791b49b8b02eef0d1f58501dc90b1938373a787badd34b4d4ec931fb999a7a50abddde2b709bdc696c908f2d387950394c287c302fbc6ad8701f2daeaf55a000a01d401e38ca903000901d401a0b8cf03000601d401bec37290f92685d31ffdd116e9e50e000701d401bad902000601d4019f1ff3220cd306001a01d401e201020000130302080d03182e023c0207010101011016000804cd01df02000cd52a9d09861fc8d595e9d112f8b38d8c9708cdfffaa8b906a89184aedd02efaad3b89301dcb398bba573b9a598fb34bcf9d1951fbe95e3f30abfb1f6d109bf8688af08f4878d8303958282e502fc82af8101f3819ba35a000a01bc01e8f4cf03000901bc01a1a2f903000501bc0186d3e572a2ff268bd51ffdd116edb30f00080ff7019f01000601bc01a91ff3220cd506001a01bc01de0102000010d502000cdb2aa309861fd7cfc8909f1381afdebcf908d28a8884b706ab8ff4e9d302f0d8d881bd01dd9bceb48b73effeb3d534d5e8809b1fcd8b99dd0ac4aeb39f09c3c5dde108f8a39ecd0396c1f4cb02fdb6b4ef01f3f4acad60000a08f601faadc103000901b901a3e1f703000601b90193cb72d991269ddb1ffdd116f89d0e000701b901bcf102000601b901c71ff3220cdb06001a01b901d4010006038a01e52aad09861ff0c69bfba11390aa90e3c708d8f09ef38906b08e85cbed02f2fadfd18301dec9d2fdb574cb938aeb34ff9ff9a51fe5f9c8e30accd398a109cb8596df08ffa7bbf3039981dcf502ffe2bed101f5b49e935600090384012597b6ff04000901d101a7f5c903000501d10187fdf573b3af26bbe51ffdd1178aa30f000701d101bfcf02000501d1013ff91ff3220ce507001a01d101c3010100002b041306170118040f030101100206150b0b0501141a000705eb0110a302000cf92ac1098613ae9ef5b0e308e6bcccd0ad06ba8aa790a102f7beeef08f01e1a5dc90897681bcb99735d28febb92097d6a6ef0add9ce2a509da8488db098daff6bf039e81adc90384bad29501f8b481df70f4ddf159000501b301bea4e903000901b301b09ced03000501b30189d2c974e7eb26f7f91ffdd117aeaf0f000701b301c58b02000601b301dd1ff3210cf906001a01b301a201000505ec010cff2ac7098613b79bc6e1c508eac6daacab06bd8997cb9702f8ecf3b9b901e28e9288ef76b895d3f135eafe9abf20a6cbdcd90ae2999ef309dec3de8d0991cc8889039fc19faf0385eed88301f9a792e951000a01b301cede8f03000901b301b2dbeb03000601b30192af759dfd2789ff1ffdd117b9990e000701b301c6dd02000501b30140fb1ff3210cff07001a01b3019901010000000d832acb098613bd99a7d7b108eda2e3beff06bf88b7f2bb02f9e0f6bfd501e2d3e0d9b376dcd190ad35fbc7e4c320b0c4d5f50ae5c1c7a709e1c3c1d90994b493e503a0c195f30386e6dbf701f9f3f3c557000a01b601d9d9d303000901b601b4b0bf03000601b601bcf375c2892796831ffdd117c0b50e000701b601c7e902000601b6018f1ff3210d8306001a01b6019301010000109102000d852acd098613c0989892a708eed0e888a906c08888868d02fa9af882e301e2f6c881d576eeeeeecb3683ecc9c520b5c192c30ae795dbc109e383b3bf0995e899d303a18191950387a2ddf101fa9aa3f35a000901d00123df97b504000901d001b59ae903000501d0018ad29575d48f279c851ffdd117c4830f000701d001c8af02000501d00141991ff3210d8507001901d0011090010200006414090906182d0318150304060208010202121900070780010fed02000d9d2ae5098613e48addd5af08fef99ef8a106cc83c9f1e502ffd38aa88b01e6989fe4ed78c9d3d9b336e7a685dd20f196e9eb0afb87cdf909f582898709a6d8dffb03a780d8ad038cf2f5a901fde6e89b0188df82e13fe889e924a0fccd62000801b2010593e3cd04000601b201d1ad77acd727e49d1ffdd117efab0e000701af01b4bd02000901af01210d9d03001a01af01ec01000505c5010da12ae9098613ea88becb9b0981d5a88af506ce82ea99890380c78daea701e6ddeeb5b178ee8f95ef36f7efcfe120fb8fe3870afeaff6ad09f881ecd309a9c0ebd703a880cef1038deaf99d01eed9e2ab73d1cfd955000501b2018ce9bd03001101b2018cfbf15a82f727f0a117f6c70c000701b201b5c102000b01b201a101001a01b201e7010100000fe502000da32aeb098613ed87af8691098383acd49f06cf82baacdb0381818ef1b501e780d5ddd37980acf48d378094b4e321808c9fd50b80848ac709f9c1deb909aaf4f1c503a8c0ca93038ea6fb9701eefde3c173e388cb5e000501b20191fbf703001201b20191935a82f727f6a317fa950b000701b201b68302000b01b201a301001a01b201e401000501b201d702000dad2af5098613fc81e1acdf0989e9c3c2f106d480cb8ef50383a396c0fb01e8aedaa6fd79dbc1cba337a9ccaded2198facedb0b88a8efc90a818197b709b1f98eeb03ab80b2bd0390d384f901f0b1e9af74baa58558000501b201abd89903001101b2018dfbbd5a82f72894ad188c9b0c000701b201b8cd02000b01b201ad01001a01b201d6010200000fc702000db92b810986148dfb848ea30991fddefaed06d9feac84e10385ff9fd3cf01e9ffc698c97ac8f480d737dba98bf921b6e5baaf0b92a1e8e50a8a80c29b09bab1b1ff03ae8096890393bb90d501f289f0b375a2fab13fe889e922cac6f511b3d491098eef8f0492b2c102be9ea7018efb895a82f728b8b918a1ef0cee9106b2dd03bbd901dfa574fb35951ff3200db90ad109fd0983038101e701a5694d372321150f0b07050301130fc6010201b500390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block35 (.nil))
      26 1935 0xbfb29c309861de8a9a3a6bf11f1e5c8b0d90890e8acc4d705fba1edbaf302daf88eec9d01d094efa7ab6d84eb88b531c8828fbb1ddeb4bcbd09f4e6e9bf08fbcb87c108b4e185ad02fec3d7eb02e6f5d78f01e5c29b8d68a9dde33fe889e922e39fa164000801cb0104fbf29702be9ea77f96eb6bf6f123fcfb1ffdd115cafd17000701cc01a2d102000501cc013be71ff3220bfb07001901cc01129301010000020a151b187804132d050a11000a0fb1010c8729cf09861e869e87f3db1283deeb929d0898fcc7fcd306819fceb0df02ddd497fef101d1e5db98f76df29dbde931f9deedc71dfc9fa89109fedfe2db0984cab2a508bd99a8c10381c3bbb702e9dde2eb01e7a8bda16992b38f5b000501bb0186918503000901bb0180f09303000601bb0196b76ce39524a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb01f701000504ae01eb02000c8d29d509861e9598ba9aa9128cdbbcc2ff089d86d5d8d106849ebeebd502df829cc89b01d2ce9191dd6ea8f6d8c33292cd9ccd1e8b94ddfb0a83dc9fa909898a87d708c1b5ba8b038383ad9d02eb91e8d901e89bceab69c6dde55e000501bb0197c9f703000901bb0183af9103000501bb0180d69d6d99a724b38d1ffdd115ebbb0f000701bb01a7c702000601bb01c11ff3220c8d06001a01bb01ea01000509a701e302000c9129d909861e9f94dbdedd1292d99db8eb089fe2deeba506869ddf92f902dff69fceb701d393dfe2a16ecdb294ff32a396e6d11e958dd7970a8784c7dd098c89eba308c49dc5e7038483a3e102ec89eccd01e8e8af8769e9cfc95e000501b801a39ac303000901b8018583e503000601b80180e16dbdb324bf911ffdd115f2d70e000701b801a8d302000601b801d51ff3220c9106001a01b801e20100050afc010c9729df09861eae8f8e85ab129bd5eee9cd08a3ececc7a306899ccfcdef02e1a4a497e101d3fc95db876f848bafd932bc8595d71ea4838d810a8c8184ab0990c9c0d508c8b9d7b10385c395c702edbdf2bb01e9dbc0916a9dfa9f5b000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001a01bb01d50101000011c502000c9f29e709861ec287d18e9312a7d1b0d5a508a9a4feeccb068d9b909cb702e38caaa49901d587b2fc8f6fcd82a8d132dd98a9df1eb7f4ffb90a92d1d5930996c987ed08ce89eee90387c382cf02efadfaa301eaf581c96ae3dde764000501d101cbf4cd03000901d1018aec8b03000601d10195cf6ebbdd24e99f1ffdd1168bf90e000701d101acbd02000601d1019b1ff3220c9f06001a01d101c4010200000a0f030a102e0217011e0f0219010e14000801d301bd02000ca329eb09861ecc83f2d2c712adcf91cb9108ac8187ff9f068f9ab0c3db02e480adaab501d5cd81ccd36ff1bde58d32ede1f3e31ec1edf8d50a95f9fdc70999c8ebb908d0f1fac50388c2f99302f0a5fe9701ebc1e2a56b86cfcb5e000501d301d7c59903000901d3018cc0df03000501d30182c0936edfe924f5a31ffdd11693950f000701d301adc902000601d301af1ff3220ca306001a01d301bc01020000130302180e0a2304040518121403040415000904e401ad02000cab29f309861edffcb5dbaf12b9cad3b6e908b1b99aa4c7069398f192a302e5e8b3b6ed01d6d89eeddb70bab4de85338ef587eb1ed5dfeb8d0a9ccaceaf099fc8b2d108d6c291fd038ac2e69b02f29685ff01ecdba3dd6bccb3935e000501d501eee6b103000901d5018fea8703000601d501959b6fa881258dab1ffdd116a1cd0e000701d501afe102000601d501d71ff3220cab06001a01d501ac01020000070e04011602180414060f031813110b010112180008038f01a502000caf29f709861ee9f8d79fe312bfc8b4acd508b495a3b79b06959891b9c702e6dcb6bd8901d79dedbe9f70def09ac1339fbed1ef1edfd8e4a90a9ff2f6e309a2c8969d08d9aa9dd9038bc2dcdf02f38e89f301eda884b96befa4f73fe889e923fab6fd66000901bc0191bedb03000501bc0183bfdf6fcc8d2599af1ffdd116a8e90f000701bc01b0ed02000501bc013deb1ff3220caf07001a01bc01a401020000118b02000cbd2a8509861f8cebcccf9912d4c0c7c98f08bdd7c3b8c1069c95c2c38502e9f2c192eb01d991c0d88d71dec0ae9333d9c094fd1f82c08ccb0aabc0849909ad87b2e708e396c6db038f82bbcd02f6b297c901efb4d6fb60000a01d401a3918703000901d40197a78103000601d401d4cd70cab725c3bd1ffdd116c28b0e000701d401b4d702000601d401b11ff3220cbd06001a01d4018a0102000002141e011c0d0401010f0a170d0b01011016000701c101118302000cc12a8909861f96e7ee93cd12dabea8befb08c0b3cccb95069e94e2eaa902eae6c4998701d9d78fa8d17282fbeacf33ea89df811f8cb985e70aaee8accd09b08796b308e5fed2b7039082b29102f7aa9bbd01f081b7d70188df82e13fe889e924aee1d311b3d491098eef8f0598fbd502be9ea70184ff9170eec325cfc11ffdd116c9a70cee9106b2dd03b5e301dfa574fb3ec51ff3220cc10ad109fd0983038101e701a5694d372321150f0b07050301131182010201ba002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block36 (.nil))
      28 2373 0x3d0408180f0202021b08100a0805010110000c12eb01a728ef09861c96f7e389fb10f494d585fd0c89ea9896c707d7daecbcf305d1b1c781ff02c7f3cee9d101c4defc8c9767878a92c92eebf8fce71c8dc8caf109af9898fb08bccfdc8507f9d78fa102e9c59ed702d39d858b01d8f6ac815c000501c10143ec9acf20ef82e512c0b5e709d8ccf904d980b302d2aca17899d76a8a8d2280a71ffdd114b3b127000701c1018bd502000601c101c31df7230ba706001a01c101f30101000013e702000bab28f309861ca0f484ceaf10fa92b5fbe90c8e8d94a1cb07dab6f5cfc705d3b0e7a9a302c8e7d1efed01c5a4cadcdb67abc5cf852efcc2c6eb1c97c1c48d09b2c0c1af08bfcfbfd107fcbf9afd02eac5959b02d49588ff01d9c38cdd66000601c501849bb320fad3b112c6fbeb09dc83f504dad58713000501c501c49b6a8a8d228cab1ffdd114bacd0e000701c5018ce102000601c501d71df7230bab06001a01c501e6010200000107008113e102000bad28f509861ca5f295b0c910fd91a6b6df0c909ed2a78d07dbe4fa98f105d4b0b7bcf502c9a1d3b2fb01c5c7b284fd67bde3ada32f84e7abed1c9cbe80db09b494d5c908c18fb1b707fdf3a0eb02eb8590bd02d4d18af901d9e9bd8b6a000601c101909be52180bbd712ca9eed09dddfb304dbbfb102be9ea778d9bd6a8a8d2292ad1ffdd114be9b26000701c1018da702000601c101e11df7230bad06001a01c101e0010005039801cf02000bb328fb09861cb4ecc7d79711868df7e7c10c96d38cb7d307dfef87f4ef05d7afa7f7eb02cacfd7fca501c6afe7fde367f4bcc7fd2f9dd5daf31cabb3b6c509b991929708c5cf86e908828fb2b502ecc582a302d68590e701dadcce9560000601d701b49cfb2191f4c912d487f309e2f1ed04ddfeaf02be9ea77999a36a8a8d22a4b31ffdd114c98526000701d7018ef902000501d70138ff1ff3230bb307001a01d701ce0102000005040f2101090e070f1b1712040413000807db0113ad02000bbf298709861cd2e1aca4b31198879ac9850ca3bc80d8df07e883a3aceb05ddad88edd702cdabe18ef901c880d3efaf68e1eefdb12fcfb2b8ff1cc99ea29909c38a8bb308ceceb1cd088ac7d5c902efc4e5ef02d8ed9cc301dcc2f0a961000501c10144fc9fa721b4e6ad12e7d9ff09ed96e104e2fcab02be9ea77a98ef6a8a8d22c8bf1ffdd114ded927000701c101929d02000601c101bb1ff3230bbf06001a01c101ac01000501c1019102000bc9299109861cebd8808fb511a781ccefd30cae93b6f4a907eee9ba9bbd05e2ab99cff102cfcde8debf01c9aed8b8d969bd83d4c72ff8eab2891ce28cd19f09cbaef0b508d68deacb0891cbf2ef02f284ce9902db99a6a501de82e28f60000601c101b8a1a121d1efeb12f8898909f5e09704e78ffd13000501c10183996a8a8d22e6c91ffdd114f0df0e000701c10194fb02000601c101ed1ff3230bc906001a01c1019001000501c1018b02000bcb299309861cf0d690f1cf11aa80bdaac90cb0a4f4f9eb07f097bee4e705e3aae9e3c302d087eaa1cd01c9d1bfe0fb69cfa1b2e530818f978b1ce7898ded09cd8384cf08d7cddcb10892fff8dd02f2c4c9bb02dbd5a89f01dea992bd60000601c101c4a1d321d7d89112fbac8b09f7bbd504e7faa713000501c10198bb6a8a8d22eccb1ffdd114f4ad0e000701c10195c102000501c10139f71ff3230bcb07001a01c1018a01020000138102000bcf299709861cfad2b2b68311affe9ea0b50cb4c7f184ef07f2f3c7f7bb05e5aa8a8ae702d0fbeda7e901ca978eb1bf69f3dcefa13091d8e18f1cf182878909d0abad8308dacdbffd0895e884b902f3c4bfff02dccdac9301def5f39966000601c101dca2b721e3a8dd1381f28f09faf2d104e9cefb13000501c101c2ff6a8a8d22f8cf1ffdd114fbc90e000701c10196cd02000601c1018b1ff3230bcf06001901c1011380020005039801fb02000bd1299909861cffd0c3989d11b2fd8edbab0cb6d9af8ab107f4a1ccc0e505e6a9da9eb902d1b5eeeaf701cab9f5d9e16a85facdbf3099fdc6911cf5fec3d709d1ffc19d08dc8db1e308979c8aa702f484bba102dd89ae8d01df9ca3c760000501d70145e8a2e921e991831385959109fcce8f04eab9a502be9ea77bd8a16a8a8d22fed11ffdd114ff9727000701d701979302000601d701951ff3230bd106001a01d701fa010200000e03080f250d22011009171603010e140008039001f102000bd5299d09861d89cce4dcd111b8faefd1970cbafcab95b507f6fdd5d3b905e8a8fac5dd02d2a9f1f19301caffc4aaa56aaab689fb30aac790951cfff7bcf309d5a7e9d108df8d95af089a84968302f584b1e502de81b28101dfe984a360000601bb0180a3cd21f4e1cf138bdb950a80858b04ec8df913000501bb0182e56a8a8d238ad51ffdd11586b30e000701bb01989f02000601bb01a91ff3230bd506001a01bb01f00102000012e102000bdb29a309861d98c797839f11c1f7c181f907fb87e3afb705eba7eb80d302d3d7f6babd01cbe7faa38b6ae18fa4d530c3b5bf9b1d8eecf2dd09daa4a69f08e3cceae1089ea0a7cd02f6c4a3cb02dfb5b7ef01e0dc95ad60000601cf01a4a4e322869ac11395c49b0a8597c504eeccf702be9ea77cc2cb6a8a8d239cdb1ffdd115919d26000701cf0199f102000501cf013ac71ff3220bdb07001a01cf01e0010200002227013029060102070806020c12000701e30112c302000be729af09861db6bbfbd0bb11d3f0e3e3bd08839bfee7b305f1a5cbf6bf02d6b3ffcd9101cdb8e694d76bcec1da8930f5929da71dacd7deb109e49d9fbb08eccc95c508a6d8cae102f9c4879702e29dc3cb01e2c2b7c10188df82e146eca78f22a98ca568000901e101f3caf302be9ea77dc2976ac2b523c0e71ffdd115a6f116000701e1019d9502000601e101831ff3220be706001a01e101c2010200000f0d24780a0d0126120508040c00000010041a0e030a051313051812060610031026000a01be010bf329bb09861dd4b0e09dd711e5ea86c581088bb09a9faf05f7a3acecab02d99088dfe501cf89d286a36cbbf48fbd31a6eefbb31dcac2ca8509ee9698d708f5cbc0a908af90edf502fcc3eae302e585cfa701e4a8d9d567e3fa9b3fe889e922cbfe8911b3d491098eef8f04f8c8ef02be9ea77ec1e36baed923e4f31ffdd115bcc50cee9106b2dd03a0b901dfa574fb3bbf1ff3220bf30ad109fd0983038101e701a5694d372321150f0b070503011312a5010101b4002f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,2,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 211 0xfe90200050601e70100050601d90100050601c90100051a01c502182b0e0b0d0805012901140c0c050200000fb91500050601af0100050601a70100051f019f021404111e160219150303011103010e050f9d020300000f97020100000f832000052001fb022f190a0a04181502012f010504080411000520010200000ef70500052301f5020f060318062a1502012d020c06020202010112050ef3020300000ee71e00050601db0100050601cf020100000ec70208030331180f02032d02040d0302070110050ec502031e00430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,2,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block38 (.nil))
      36 261 0x11d90200050601c70100055301bf02111d046015010213200b0a010c0511bd1200051901af021f09141304311817040d010303020e0511ad1400051d01a702212c06012901030101011404180310020301120511a502030000118d020100001185020f01181a110715151e020a0b01010e0511833700053301fb0100050601f70100050601ef0100050601e50100052101e1021e0d1d0b0d090f1701240c0211020301100510df1600052501d70100050601c50100051f01a50217055102060501201004090705010e0510a302030000109b1a0005060195020100001093020100000fef0216021817012204030718140602050804020212050fed02032600450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,2,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block39 (.nil))
      35 249 0x140100066501f7021d070e0501491b18110202040c0513f51200052101eb0100052101e50207010101110714046c210212041b1801100513e31600052101d30100052101af02090301020e0a14040e3a3b0b02320a0d100513ad0203000013931c000506018f0201000013830700050601fd0100051f01f302054a7206170a0f020406060501010e0512f11400051d01e30201000012c5022f02140472061514050515010c0512c30203000012a902130601090b1c0b160804032d030903010408120502000012953800052101fb0205030202020129030f06077206470101100511f90203000011ed0201000011e502012400450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block37 (.nil))
      22 2062 0x509d0010601dd011acfc2c4b1eb0ffcc1c2d18d0bb4aee6b9f707a1a9b5c7e305a9c0c0f0af03e6e4f7bdfd02b5e391eda102a489ae8bcb30000601ad010184e1ac9cc506000501a7013dfa9d95ed05006901a2012801001b01a2011697010b8f024feec7cd95c10ad7289f098601b9eed7c1c761ade4d9992ca0b9b4971ac6d5d2c108ecf1f0eb0880d4949507c1b5a4f102d5c6dc8702c0bcb6fb01ccf79dd10189ac97c744a7df9b1f86b6f512d0d49309e18dcd05e9e9dd02d4d59571c7876ac5fb60af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36ddf35b31df71e0ad70189001901dd010b8b010300000007000601e2011adebcf6d8b91085be9481ef0bbae3a0cabd07a5b3c3a3e105acbfb1aba503e8f6b5c3bf02b79196b6cb02a5adb9dbd930000601b2010185abf7a9d706000501ac013e9d84be8f05001901a70107bd9993a705005001a201290add03001a02fd01fd010b8102509bb6e489ab0add28a5098601bad78dbaad61e4bdf3f32cb9a7e39d1ad5cb88ab08f1eeadb9088593e9c707c5d1b6bb02d786cded02c1f0bce901cdeaaedb0189f9acad44ce8fc91f97efe712db8ff109e6cbaf05ed8cdf02d694c77286ed6b81e960e59720a1dd1ffdd113adeb08e6a506b2dd02f7b77c000601db01d11df71e0add06001901db010afe0103000015dd02000ae528ad09861af2b5b9e1a11091b9d5edc70bc3a998e0c507aaebd5c98905b0bdf1f9ed03ebe388a09702b8f99cc38302a7889ec6c101bbe2aadbb501868fb0e5ef62adb4eceb3ecbb8f3e72cdabaf7a51ae9bcfae308f8befea1088b93b0df07cba1cdf302d986baf502c3e0c4d101cf83f093018ae09db54581a5b11faf90ff12e98a9909edf38705f1bbb702d893df72dbf56bd1d161adaf20b9e51ffdd113bca308eced06b2dd02f9cf01b6000501f80135f91df7280ae507001a01f801dc010af7020300000810096f0a10081f070b0a13000514010e090c070b1201181731090b04010e0f000908a301159702000af728bf09861b9fa4d0d58b10acafc9ffed0bd6c6c7929707b789fedd8305b9bac3aacf03f297c2b0dd02bd83aa9f8102aaf4c1b6eb01be9bccc5e763d1c0bcf92da58684b71b969d9ca10987b4b48b0898d2b0f507d7f682d102ddc690a702c7fcd69b01d1dda3b16d000501c80145f4b6bb1fe3bbd51388bdb309afb9a904c588c302c78fd1749ba76d859b20eff71ffdd113dce127000601c80102fec503000501c80136d31df7250af707001901c80115960102000001070081000b8128c909861bb89ba4c08d10bba9fca6bb0be19dfdade107bdf095cbd505beb8d48ce903f5dfa9e4cb02bfa5b1eec701bfc9d18f9164acd5948f2dcebdfdc11baf8bcba7098fd9998d08a091e9f307defa9ff702e085f8d102caa8dffd01d39d95976e000501c30146b4b1dd2080c5931399f6a509b882df04c99c9502c9baf77585d16de8fd218e811ffdd113eee727000704c80181a301dfa56ddf37851df7240b810e001a01c301f101000601c30128d709861bdb8e99efc310d0a28fc2f50bf098afd4af07c7b2b5ccfb05c5b68596a703faddbac6e502c2bbbcc4a901c1bda4a8ff65aca5a7e12e88bfc0cf1bd1f2f3c9099ba6a6c308aad186bd07e8e6c8f902e3c5d7bf02cdccedd301d5a9e7d961000601c4018df7f320a99f9d13b2acab09c4839104cf84bb02ccddf9769abf6ef4d321b88f1ffdd11488890cee9106d88303858d01e9bb74fb37cb1df7240b8f3b001a01c401c101010000000b9328db09861be58abbb3f710d69ff0b8e10bf4bbabdfb307ca8ebedfcf05c7b5a5bdcb03fc93e3f59102c3afbfcac501c282f2f9c365d0e0e49d2e99898ad31bdbebece5099ececef708add0ea8907ebced4d502e4c5ce8302cec4f1c701d5f6c8b569000601c101a7c2e720b4efe913b9a9bf09c7ba8d04d0d98f02cdd5d576c5836f9cc721c4931ffdd1148fa50cee9106dab703869901ea8f74fb37df1df7240b933b001a01c101b301000503c501ad02000b9528dd09861bea88cc969110d99ee0f3d70bf6cce9e4f507cbbcc3a8f905c8b4f5d19d02c3e9c18dd301c2a5daa1e565e2fec2bb2ea1adefd51be0e8a9b309a0a2e39108af90dbef07ed82dac302e585c9a502cf80f3c101d69cf8e3600006028401b4a8a120bad88f13bce88909c995cb04d1c3b902ce91c376daa56fb0c121ca951ffdd11492f326000702840186df020006028401e91df7230b9506001a028401ac010200001f5f020103101b110102040401010e0000001302010a010c03172f010d0c180e0a01102800071a0114020102260a180f010302010101181206191213000a0386010b9928e109861bf484eddac510df9cc1e9c30bfaefe5eff907ce98ccbbcd05cab495f8c102c4ddc493ef01c2eba8f2a96687b9fef72eb1f7b9d91beae1a2cf09a3cb8bc508b290bfbb07efeae69f02e685bfe902cff8f7b501d6e9d9bf5d000501c10147cdf39520c6a8db13c3e59d09ccccc704d3988d02cf899f7784e96fd8b521d6991ffdd1149a8f27000701c10187eb02000501c10137fd1df7230b9907001a01c1019f01010000148d02000b9f28e709861c82ffa0819310e899939aa50c81a4a080bf07d2a2da97cb05cdb386b3b702c68bc8dd9901c3d3deeb8f66be9399d12ecae5e8df1bf9d6d8b909a8c7c89308b6d094ed07f486f7e902e7c5b1cf02d1acfda301d7dceac90188df82e143bc998720d7e1cd12b3a9df09d1df8104d5d78b02d0bce977c4cf6a8a8d21e89f1ffdd114a4f90cee9106b2dd0389bd01dfa574fb389b1df7230b9f0ad109fd0983038101e701a5694d372321150f0b0705030113148c010201c400270101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1361,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xfe90200050601e70100050601d90100050601c90100052201c50203061f0b0904185f180104080c1809020108040114050200000fb91d00050601af0100050601a701000523019f0216010118170c0d08033c05010b050101010112050f9d020300000f97020100000f832400051e01fb020809031813100c011826030708010f0110050200000ef71900051d01f5020a030b141410081c2b1005090c050ef3020300000ee71800050601dd0100050601cf020100000ec702340a09190b2510040201011818030809040112050ec502032000430101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1361,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block42 (.nil))
      36 286 0x11d90200050601c70100055d01bf0218010116021503230a0330090206020101010102140511bd1a00051d01af0201191812640c020a0a000501cf0109040a0101120511ad0900051b01a702011602150f190404020b0e1809070702100511a502030000118d02010000118502161a017e120e0a100805050f0c0511833300053101fb0100050601f70100050601ef0100050601e50100051f01e102010c2418072916010105060607010e0510df1400052701d70100050601c70100052101a5020703180d0b04141106011008210a0501100510a31600051f019d02010000109702130518181501250d0a02050202040e051095020300001093020100000fef02032a0e018601010a0e18050b0701010e050fed02033c00450101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block43 (.nil))
      35 247 0x14910200052101f7021c0414301203020f09011802080c0201100513f51600052101eb0100052101e5021901040f172316020118170110010107100513e31600051d01d30100051d01af02362208060c0c100b0a0407010c0513ad02030000139318000506018f0201000013830700050601ff0100052101f3020c0919192a050112020518030d010602100512f11600051d01055b0112c7023224050402191110010902040c0512c30203000012a90210010101191602107a0501111f0207010e01120502000012973300051e01fb020d0e01ae0316041802080806010c0511f90203000011ef0201000011e502012100450101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1361,1,false⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block41 (.cons rankEight1155Head1277component_07Block40 (.cons rankEight1155Head1277component_07Block44 (.nil))))
      21 283 0x169d02120402180d0a010610130601121d11091005169b020319001101b701171f280a170117120702080608010e051599020b0a022f02181502011107100503090807011226000801b501f7020e10181702070c1d0110010403310e0514f5020316001701a20106010614050b170601981a16010c0514a1020e0728090e1502021801180207100e21002601a901169b0201000016830800050601e102010000159b020402010102010c0e301105021848186110051599021e053123060415061106010d04080e0515970205000014f53500050601c50100050601b70100050601b10201000014a3021404031812040230410502110619020f0206120514a10212030501010e290f02151b13050c010c1005043200270101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,1,true⟩],1761,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 1842 0x10700810fc902000df12b9709860999efe898fb06dfe38892a70388cff888a901ebc9c884ff7bb2dccbe1388bb5dccf21d3d3b7c90b9bf192c30a92da9abd09e1e2d68703b0f3b3bf03a0cbc7ad4e000601af018899d703001901af018ff6bf67b6f329e0f109000701af01b1d902001101af01f101001a01af01c8010200000fc102000df72b9d0986099decf0b2fd06e2d8b0a5b10389f9d090ff01ecafb08a997be886f38738a3d4cbc921e29993df0ba0dddbf50a978bbf8b09e5fee7d103b2aebfd903a1ffcd9b4f000601dc01bb9d8103001a01dc01b4d967b6f329f2f708000701dc01b6cf02001101dc01f701001a01dc01c0010200007709101818060e0101010118120501021502120000000401051817283107010507070102012a000c0ed8010dfb2ba1098609a0c0a0c4a906e4d1a0b28d038aeae096e301ecf3a08dd57c8bcde2cb38b3e995c521ebf2a6c30ba3fbb7c10a9a81d7bf09e8e6f3ad03b3ab9d9503a2f7d18f01bad489c576dd9f9d3e9c839753000501ac01fc80ef03000e01ac01de9567b6f329fefb08000701ac01b9f302001101ac01fb01001a01ac01bb01000504ab010dfd2ba3098609a1e9f8ccff06e5cdd8b8bb038ba3a899d501ed95988fb37c9db19aad38bbf3bac321f0deeff50ba5caa5a70a9bbce3d909ea9af99b03b3e9cbf303a3b3d38901bae48e9f76eea0ab3ea1afb51ca481b910fdbbbd5b000d01af0190f2f367b6f32a84fd09000701af01bbc502001001af010dfd02001a01af01b901000504a501ab02000e892baf098609a9e489818306ebb8a8decf038df6d8ab8101eee0e899e77d8885e8f938ecb198b7228deaa8a10bafa3b88b0aa49facf509f2d39caf03b6dfe4a703a69bdee501bc84bda377d4a6ff3ed6e9e156000501d0018c85c903000d01d00191efa767b6f32aa98909000701d001c5b102001101d0018901001a01d001aa0102000010090c1e1701171f022106020c00000006022f010b07061813060a20000a0aad010e932bb9098609b0b4c1acb106f0a6c0feb5039091c0b9bb01f08ac0a2bd7de0f6ffe33994e4d1ad22a689979b0bb7addd890aabc6e9f709f9d7b9d503b997cdfd03a8c7e8c701bd8a8f9178a9acc53f83afdb53000501a6019898d303000d01a60192d6fd67b6f32ac79309000701a601cdcb02000f01a601200e9303001a01a6019f01000607c4019f2bc5098606f69191a4c90392e4f0cae701f1d690acf17ecbcbceaf39c5a2afa122c394cfc70bc186efed0ab4a9b3930a828fdce903bc8de6b103abaff4a301beaabe95798fb3993fb8ea4b000603eb01a6e2df03000d01a90193d3b167b6f32aeb9f09000701a901d7b702001101a9019f01001a01a90191010100000f8902000ea72bcd098606fa82f1be810394c790d6af01f2ddf0b3e97f92d9adb739e5cbc39922d6c6f58f0bc7c2a7850aba95e3fb0a87dff4a103be87a1a903ad9ffc8b01bf95b2ed79d3b7d13fdcbbcf56000501a401b0bee703000d01a40194a6a967b6f32b83a709000701a401ddff02000f01a4011f0ea703001901a4010f8802000501a401f702000eb72bdd098603988bd0edbf01f4edb0c1d90180a0f4ebc73aa69deb8922fdabc09f0bd4b995b50ac5eec5cb0a9380a39103c1fa979903b1808bdb01c0eb9c9d7adbc0c13e9c83974b0005019e01c3f6f703000d019e0195cc9967b6f32bb3b71f97af12dae90beb8f069ea302eaed01d9db1b0006019e011e0eb703001a019e01f6010005019e01e902000ec52beb098601f6daf8cdeb01819dacf1f53adee5edfb239fa3c1fd0bdfe195ff0ad08c9b810a9ceccc9303c5aedeab03b4a499b101c2a6a8b77bd2c8a33ea9df87450005019e01d4f88503000d019e0196ddab67b6f32bddc51f97af12def90bf6cd069fd3150005019e018b010008019e01c501001a019e01e8010200000ee302000ecb2bf1098601f7c0e0d3850181d2d7999b3af784dcf523ade99e930be4cddfb10ad4bdbfcf0aa188dddd03c6e9eac503b5d89f9f01c2f6bff97c85cbcd3ec3bba94b0005019501dc9d8b03000e0195019bc567b6f32befcb1f97af12e6d70bfbc306a29d02eaed01dae51a00060195011d0ecb03001a019501e201020000000ecf2bf509860181f69e88df3b8799a6f123b7c2b0f70be7ebbafd0ad7b3d8830aa3f0e9b903c7e6c88103b6d0a39301c3abfaa57ca7cde93ed4ce95420005018f01e18b8f03000e018f01c58167b6f32bfbcf1f97af12ebeb0bfee706a3f9140005018f01a1010006018f011c0ecf03001a018f01dd01010000000ed12bf709863b8fa3cbef23bcaefaa90be9baa8e30ad8eee49d0aa5a4efa703c8a4f6df03b78ca58d01c3c6d7bb7cb8cef73edd97cb1ca481b911e3c29108f1dbf1048592bf02b6a4d90197d9df67b6f32c81d11f97af12eeb50c80b906a4e702eaed01dbbf728533eb1f8d1b0ed10aaf09fd0983038101e701a5694d372321150f0b07050301130edb010100001d010b0d06062a1302030c1113030c0a10000000100205130611070a1b04012f050e05021001b9003c0101000100
      (by decide) ⟨880, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block46 (.nil))
      30 2442 0x150a48010a0c1e161a010a0000001e061230050d04010118180507050701101f000a11a8010ce52a8b09861f8ace87a9df12d3959dffb908bd89d3b9f7069bdcb4d59302e9d8c6bdfd01d981f78bcb71d6ac8c9533d5e5bfdb1f80a3a69d0aaae18cdf09acb1c4a108ffa7bbf3038ee5ec8b02ffe2bed101efa3c0ed57000a079701a0c48103000901b90196f7b703000501b90184cb8b73b3af26bbe51f97af178aa30f000701b901bfcf02000501b9013ff91f8d220ce507001901b901119b02000601b901f92a9f09861fbb9bf9e7db12f0aaafbe9d08caaac490d306a5b8e594df02ee8e96daf101dbd5a79cf773888eb9e934a6ccb1c71fb0e184910abaf5d6db09bb80bea5098daff6bf0393d5bfb70384bad29501f299d9a156000a01b901a89edf03000901b9019f849303000601b9019ab774e7eb26f7f91f97af17aeaf0e000701b901ab9902000b01b901f901001a01b901060fe8010cff2aa509861fc9e6c2c78d12f98aa7f7bb08cea7ccaad506a8ae8da7e902efb7eee3c701dcbb8fa29173bdb8e18f34beeba0c11fbfa6e0a70abfe2a08d09bfb1e2f30991cc8889039590cbd10385eed88301f389fa9757000a01b901b8cde903000901b901a1bb9503000501b90186d8d1759dfd2789ff1f97af17b9990f000701b901acdf02000a01b9010cff02001a01b901ed01000601b901832aa909861fd3c2f386d912fef4f89dcf08d0fafcbc8106aaa6fdb4c502f0a8fee9ab01dcfeffa5cd73e0ffd0d334ceffeabd1fc8fff38b0ac2fffbd909c2a7fba70994b493e503968da98d0386e6dbf701f3d4e5bb56000a01b901c3c2c503000a01b9018ac102000601b901828d75c2892796831f97af17c0b50e000701b901ade302000b01b9018301001a01b901070fda01852aab09861fd8b18ba6bf1381eaa0b0d908d2a4d4c4d706aba3b5baf302f0e1c6ec9d01dda0f7a7ab73f2e388b534d78a8fbb1fcdecbcbd0ac4cee9bf09c3e387c10995e899d30396cbd7eb0387a2ddf101f3fa9b8d56000501b301050cef01c8fcf303000901b301a3f29703000501b3018796eb75d48f279c851f97af17c4830f000701b301aea502000901b301220d8503001a01b301e301000601b3019d2ac3098613a4ea8295d108e298f5acdf06b6f8d6879b02f688a78ef501e0b897bc9375c88ca5cd35b885cba3208883ad950ad8818f8709d5a899f909a6d8dffb039cb888d3038cf2f5a901f7bb9ee550000a01b3018ab99b03000901b301adce9f03000601b3018fd377acd727e49d1f97af17efab0e000701b301b4bd02000b01b3019d01001a01b301bd0100060a8a01a12ac7098613aad4d2bbe508e4eca5be8b06b8f1c693f702f6f9b794d901e0fc87bfcf75ebd3959135c89a959f2091dcbff90adb9eead309d89eb2ad09a9c0ebd7039db4e68f038deaf99d01f8868a8950000a01b60195adf703000901b601af9dcb03000601b601b98f77d0e327f0a11f97af17f6c70e000701b601b5c102000b01b601a101001a01b601b7010005049701b502000da32ac9098613adc9faceef08e695fdc6e106b9edfe9aa502f7b1ff97cb01e19dffc1ad75fdb6ccf335d0a4ba9d2096c989ab0adcedd8b909d9d9bec709aaf4f1c5039df394ed038ea6fb9701f8abbfdb0185a9e29f3e9c8397249ae8a561000801b50105b085a104000501b50189cded77e2e927f6a31f97af17fa950f000701b201b68302000b07a101a301001a01b201b4010005049301a502000dad2ad3098613bc94c3aea108ece6b5f28f06bedc96ba8b02f9cce7a68501e2c7d7ca8376d6a7e3dd35f8d7f39320aee7f8a50ae4f7fdb709e180fbc909b1f98eeb03a0aafec30390d384f901f0b1e9af71c5f3fb58000501af01abd89903001101af018ab5c35a82f72894ad188c9b0c000701af01b8cd02000b01af01ad01001a01af01a401020000000db92adf098613cdd4b4a0dd08f4e0c6a69306c4c6e6e09f02fca097b7b101e493a7d4b777c0fcb2a936a995d18720cbf3b0d10aeed1909b09e9e3c4e509bab1b1ff03a3a196f70393bb90d501f289f0b372abfacf5b000501b201cac6f503001201b201b1f75a82f728b8b918a1ef0b000701b201bbd902000b01b201b901001a01b2019301010000109102000dbb2ae1098613d0c9dcb3e708f68a9eaee906c5c39ee6cd02fcd8dfbaa301e4b59fd69577d2dfea8b36b19ff68520d0dffa830af09ffe8109eb9ed0ff09bbe5b7ed03a3dfc5d50393f792cf01f2adf1c972bcfbdd5e000501b201cfd9af03001101b2018bc6d55a82f728bebb18a5bd0c000701b201bc9b02000b01b201bb01001a01b2019001020000108302000dc52aeb098613df94a5939908fcdad6da9706cab1b786b302fef3c7c8dd01e5def7deeb78abd180f536d9d3aefb20e8fee8fd0af8aaa2ff09f2c68e8109c2e9d59303a697afab0396a39cb101f3e1f7b7739281a35e000501d901e9b5d103001101d9018caeab5a82f728dcc518b7c30cee91069ea303bee515000901dc01200dc503001901dc01108201020000070e1b022e080f02012b09020d060e00000005041e1811130c18130a070704020e27000a05cf010dcd2af3098613eae9c5dfc1098281b6fcef06cea3979feb0380d5e7d4a501e6e6d7e5e378f2dedffd36f9fcc2f320fcb18ec50afee5da9709f8b2bee909c8b9eccb03a890eaa3039893a49901f4f1fc8f73d685db3e9c839722fdff5c001302e40181a367b6f328f4cd08000701b201949502001101b201cd01001a01b201f701000601b201d32af9098613f3c9be98df0985febf96f106d198bfb2f50381ffbfdcfb01e7ccbfeafd79a88987a337929bb1ed218af6eadb0b83d2a3c909fce3e3b709ccd5fe9503a9cbf6bd0399c7aa8701f5ddffd1748989853e9c8397238db6e75c001201b201bfbd67b6f32986d308000701b201998b02001101b201d301001a01b201ef01000601b201d92aff098613fca9b6d1fd0989fbc7b0f306d48de7c5ff0383a997e5d101e8b2a7f09779ddb3aec937aabaa0e72199bcc6f10b88beecfb0a8195888509d0f28fdf03ab8782d7039afbaff54b000601b201bc8caf03001901b2018dfdd767b6f32998d909000701b2019e8102001101b201d901001a01b201e701000501b2010ddf2b850986148589af8b9b098df8cfcaf506d7838fd9890384d2efeea701e9988ff5b17a92ddd5ef37c2d98fe121a882a3870b8dabb6ad0a85c6acd309d58ea1a903acc28ef1039cafb5e301bad489c574ef8fd93e9c83971ca481b910fc80ef08f1dbf1048592bf02b6a4d9018ebbf167b6f329aadf1f97af12dae90ba2f7069ea302eaed01d9db728533eb1f8d210ddf0aaf09fd0983038101e701a5694d372321150f0b07050301130fdf010101af00390101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block47 (.nil))
      29 2203 0xc9729bd09861dcd84d5d1d511e1b68097b30889afe8e7dd05f5e7aadd9102d8bacdcd9f01ced6aec7f96ca1868da7319ad49da91dc398f7ff09ebddd2d508f3b0e8ab08c8b9d7b102fbe5cdb902edbdf2bb01e3f094ef67caa0e15c000501b701c3b5cb03000901b701f7ac9d03000501b701a2b96df3c524d1971f97af15fdc10e000701b701aaa502000501b7013cf31f8d220c9707001a01b701b901000608f6019f29c509861de0bdb6d0ed11ed8ba0e3db088ed6c98ab505f9d98af6c902da9cedd8e701cfde8ecef16ce893ecaf31bafdb1a11dd6cb9dc709f29989ed08f99d999308ce89eee902fddf88b102efadfaa301e585ebb7688ea5995a000501ba01da8cb303000901ba01facaf502b6a4d97ef5b16ebbdd24e99f1f97af168bf916000701ba01acbd02000601ba019b1f8d220c9f06001a01ba01a701010000129f02000ca329c909861dea99e790b911f2f5f189ef0891a9f99be105fbd1fb83a502db8dfddecb01d0a1fed2ad6d8bdadbf331cb91fb9d1de0a4b0ab09f5b6e5b908fc93b1c708d0f1fac502fedbe5ed02f0a5fe9701e5d0d6db68b0a7b564000501b701e5b7e703000901b701fc9aa103000501b7019eed6edfe924f5a31f97af1693950e000701b701adc902000601b701af1f8d220ca306001a01b7019e01020000000cab29d109861dfdd2c88fd111fecb91d6970896d0d9beb905ffc3db9cdd02dcf09dea9301d1a9ded9a56dd2e8bafb31ebbb8f951df3d6d5f309fbf29cd10981ffe2af08d6c291fd0380d5a0e502f29685ff01e6e6ada368f4abed3e9c839722fc8ecf69000801d30104ffb8f902b6a4d97ff1e56fa881258dab1f97af16a1cd17000701d401afe102000601d401d71f8d220cab06001a01d4018d010100001d1915021809101818020a0d0c00000015000701c20100128502000caf29d509861e87aef8cf9d1284b5e1fcab0899a489cfe50681bccba9b902dde1adeff701d1edcedce16df6afaabf31fbcfd9911dfdafe8d709ff8ff89d0984f5fae308d9aa9dd90381d1fea102f38e89f301e7b198c75c000a01bd0187ba8303000901bd018188a503000501bd01809ba16fcc8d2599af1f97af16a8e90f000701bd01b0ed02000501bd013deb1f8d220caf07001901bd011284010204000801bd01bd29e309861ea9b2a2ade71298eafb81f108a2c7f28cbf0688a3d3d5fb02e0eda6849501d3db96e8f36ef2e7b0ed32b497dc831e9fa7eab50a8ab7f8e7098f93d09908e396c6db038586c5b302f6b297c901e9b7908556000a01bd01af91f903000901bd0186ddff03000601bd01acb370cab725c3bd1f97af16c28b0e000701bd01b4d702000601bd01b11f8d220cbd06001a01bd01e70101000001070081000cc129e709861eb38ed2edb3129ed5cba88508a59ba29deb068a9cc3e2d702e1deb689f901d49f86ecaf6f96aea0b132c4aca5ff1ea980fd990a8dd5d4b3099289e8cd08e5fed2b7038683a2ef02f7aa9bbd01ea81fba961000a01b901babdad03000901b90188adab03000501b90181d5ef70eec325cfc11f97af16c9a70f000701b901b5e302000601b901c51f8d220cc106001a01b901df01000601b901c729ed09861ec1d99bcce512a7b5c3e1a308a998aab7ed068d91ebf5e102e3888e92cf01d584eef1c96fcbd8c7d732dccb94f91eb7c6d9af0a92c29de50996bb8d9b08ea9ae4810387beaf8902f8dea1ab01eaf29c9f56000a01b901cbbebb03000901b9018ae4ad03000601b901948971a4d525e1c71f97af16d4910e000801b901b501000601b901e31f8d220cc706001a01b901d301000507e8010cc929ef09861ec6c7b3eccb12aaaaebf4ad08aac282c0c3068e8ea3fc8f02e3c0d695c101d5a6e6f3a76fddbbffb932e4d5b9f71ebcb3a2e10a94918bcb0997f699b508ebcee9ef0387fcdde702f99aa3a501eb97d1f157000a01bc01d1949503000901bc018bcc8303000601bc01a8e771b6db25e7c91f97af16d7df0e000701bc01b7fb02000501bc013eed1f8d220cc907001a01bc01cf0101000011c902000ccd29f309861ed0a3e4ac9712b095bc9ac108ad95b2d1ef0690879488eb02e4b1e69ba501d5ead6f6e3708182eefd32f4ea83f31ec68cb5c50a97aee797099aecb1e908eeb6f5cb0388f9bba302fa92a79901ebe2bd9560000a01d201dcbfc903000901d2018d9baf03000501d20182d2a371dae725f3cd1f97af16defb0f000701d201b98702000601d201811f8d220ccd06001a01d201c801020000070d050d0c1826030407291506010e14000703a20111bd02000cd329f909861edeeead8bc912b8f5b4d3df08b192baebf10692fcbc9bf502e5dbbea3fb01d6d0befbfd70b6ad96a3338d88f2ed1ed4d291db0a9c9bb0c9099f9dd6b708f2d38795038ab4c7bd02fbc6ad8701ecd2de8b5b000a01bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50e000701bc01bad902000601bc019f1f8d220cd306001a01bc01bc0102000011b902000cd529fb09861ee3dcc5abaf12bbeadce6e908b2bc92f4c70693f8f4a2a302e69486a6ed01d6f2b6fddb70c890ce8533959397eb1ed9bedb8d0a9dea9eaf09a0d8e2d108f4878d83038af2f69b02fc82af8101ecf893dd60000901e50123f396b104000901e50190ba8703000601e501a59b72a2ff268bd51f97af16edb30e000701e501bb9f02000601e501a91f8d220cd506001a01e501b8010200001a080228082e0212060f08030208050403011200000010021c62030c0603150201010c28000a01c0010cdb2a8109861ef2a78e8ae112c4cad5a08708b6b99b8ec90696ee9cb5ad02e7bddeafc301d7d89f82f570fdbaf5ab33adb286e51ee884b7a30aa2d6e7e109a58a879f08f8a39ecd038cae82b502fdb6b4ef01ede8b4d30185a9e29f3e9c8397248497bf10fc80ef08f1dbf10592f18902b6a4d90183e3b572d991269ddb1f97af16f89d0cee91069ea303bcf101d9db72853fc71f8d220cdb0aaf09fd0983038101e701a5694d372321150f0b070503011311ad010101b600330101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block48 (.nil))
      27 2178 0x148702000bc928ef09861c8fbba3f9cb10efd6e2afad0c86d0a1d8d707d5d5fe95c305cff2a0e58f02c79cd4dcc101c4aae684a766ebe08eb92edfc2faf71c868ec9e109acda98cb08bab08cb50891cbf2ef02e8e5aee702db99a6a501d8bce8f162b2f5bf65000501c001e6a79503000901c001d7e18302b6a4d977f9e768b3db22e6c91f97af14f0df16000701c00194fb02000601c001ed1f8d230bc906001a01c0018601020000148102000bcb28f109861c94a9bc99b110f2cc8ac2b70c88daf59d9507d6ffd69e9905d0eed8ebbd02c7d59cdfb301c4ccde868566fdc3c69b2ee7cd9ff51c8afb939309aea986b108bbeb98cf0892fff8dd02e9a3ddc502dbd5a89f01d8e29ec362c3f6cd6a000501de01ebfcef03000901de01d8c8d903000501de018ec568c5e122eccb1f97af14f4ad0e000701de0195c102000501de0139f71f8d230bcb07001901de0114800102000005111a17011814041701051302030f01031700070b9e0101070081000013f502000bcf28f509861c9e85ecd8fd10f8b6dae8cb0c8cf09ca69107d9d386afc505d2e7c8f89902c8c6ace59701c590ce89c167a18ab5df2ef7e1e9f11c94d4a5f709b1c6e1fd08bee1b1830895e884b902eaa0bb8102dccdac9301d9ad89e762e5f8e96b000501d601f7a8a303000a01d601988502000501d601b88168e9ed22f8cf1f97af14fbc90e000701d60196cd02000601d6018b1f8d230bcf06001a01d601f4010200001f021703191613041b18020a07060e14000701ee0113ef02000bd128f709861ca2f484f8e310fbac82fbd50c8efaefeacf07dafcdeb89b05d3e480fec702c8fef4e88901c5b2c68b9f67b2ededc12effec8eef1c99c0efa909b395cfe308c09cbd9d08979c8aa702eadee9df02dd89ae8d01d9d2bfb962f6f9f73e9c839720fcfdfd6d000901ed01daffdb03000501ed01ccdf68fbf322fed11f97af14ff970e000701ed01979302000601ed01951f8d230bd106001a01ed01ee0102000002020608080217010f091503370508010316000507ea01060f02031603060a08131d30150102011011000a07d6010bd528fb09861cacd0b5b8af118196d3a1e90c939096f3cb07ddd08ec9c705d5dcf18ba302c9f084eded01c5f6b68edb67d6b4dd852f9080d8eb1ca39a828d09b6b3abaf08c392d5d1089a84968302ebdbc79b02de81b28101da9daadd6398fc9361000501c00188a9b103000901c001dccf8702b6a4d978f69b699fff238ad51f97af1586b316000701c001989f02000601c001a91f8d230bd506001a01c001e30101000013d302000bdb298109861cbb9afe97e11189f6cbdb870c99b091c18507e1cd96e3c905d8d2999ead02cb99dcf6c301c6dc9e93f5688bdf84ab2fa89fc7e51cb1dfdea309bb9ff4e108c7c3fa9f089ea0a7cd02ed96d3b502dfb5b7ef01db8dcbd363cbffbd6a000501bd0199aabf03000901bd01df868902b6a4d979b4b569d691239cdb1f97af15919d16000701bd0199f102000501bd013ac71f8d230bdb07001a01bd01d201020000000be7298d09861cd8b08fd6c5119bb6bccdc30ca5f086dbf907e9c7a797cd05debce9c4c102cded8d87ef01c8a7ee9ea968f6b3d2f72fd8dda5d91cceeb96cf09c4f987c508d0a6c3bb08a6d8cae102f08cebe902e29dc3cb01dcee8dbf64b2869167000501b701bbacdb03000901b701e3f48d02b6a4d97ab0e96ac2b523c0e71f97af15a6f116000701b7019d9502000601b701831f8d230be706001a01b701b101000601b701f3299909861cf5c5a195a911acf6adbfff07f1c1b7cbd105e4a7b9ead502d0c0bd999b01c9f3bea8dd69e188a1c330899b83cd1cebf6cefb09ced29aa908d9898cd708af90edf502f383849d02e585cfa701dececfab65988ce55a000501b701ddaef703000901b701e8e29102b6a4d97bad9d6baed923e4f31f97af15bcc516000701b701a0b902000601b701bf1f8d220bf306001901b7011391020005039c010bfb29a109861d88fe8294c111b8cbce8ca707f6e897eea905e8999a848d02d2a2dda4e301cafb9eafd56aa89680cb30a9c497c51cffa8f4c309d58dd1c108def5bdbf08b4e185ad02f4fcbf9502e6f5d78f01dfe4a5f365dc919d3e9c839721f485df63000901e501ec80e903000501e50180956bf6f123fcfb1f97af15cafd0e000701e501a2d102000501e5013be71f8d220bfb07001a01e501fd01010000110f02370118300d0105020102010e0000001c2f01060212061701180e07030303100201122a000b038c018729ad09861da69393d3a511ca8bbefee307fee2a8a2ad05ee83eaaaa102d4f68db68f01ccc6eeba896b92eacf9730da81f5b91d9cb4acef09dee6e4a508e7d886db08bd99a8c102f7f2d7c902e9dde2eb01e1c4e7df66c297f15a000501b7019687fb03000901b701f0eeed02b6a4d97cfcc96ce39524a1871f97af15e0d116000701b701a5f502000601b701a31f8d220c8706001a01b701df010005038c010c8d29b309861db4dddcb2d711d2ebb7b8810882dfb0bcaf05f0f992bdab02d69fe5bee501cdacd6bfa36bc894f6bd30f2a0e4b31daafa898509e3d3add708ec89aba908c1b5ba8b02f9ade3e302eb91e8d901e2b588d566f59b9b5b000501d501a7898903000901d501f3a5ef03000501d501bae36d99a724b38d1f97af15ebbb0e000701d501a7c702000601d501c11f8d220c8d06001a01d501d101010000030201030103183017011845034c11030b0c0101141a000a01be010c9129b709861dbeba8cf2a311d8d687de950885b2e0cddb05f2f282ca8702d790f5c4c901cdf0c6c2df6bebdbe6813182b5aeaf1db4d39be909e6f189a308eeffc3dd08c49dc5e702faaac19f02ec89eccd01e2fff3f967979db73e9c839722b2b4bd10fc80ef08f1dbf104f4f59b02b6a4d97de49f6dbdb324bf911f97af15f2d70cee91069ea303a8d301d9db72853cd51f8d220c910aaf09fd0983038101e701a5694d372321150f0b070503011312c7010101b4002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block49 (.nil))
      22 2097 0x1070081000b8128a709861ae0bcbb80f31086d7bd80c50bbbd0e2b79f07a5f99bddab05acf2bf809703e99af692b502b7a8b3f4b902a5c3ada4d301bae585c5ef0185b5f1d6bd61ebe4b6f13ea1d797a52cbcd0c7bf1ad7c9f7d908f2c3a7f30885e0d58d07defa9ff702d7a09caf02caa8dffd01cdf9dde979000501ca0144d39fa31f9a99ed12dcc2db09b882df04bacceb02c9baf7728faf6de8fd218e811f97af13eee70cee9106cfcd0381a301e795728537851f8d270b813c001a01ca01ff0100060db0018f28b509861b82bfe4dfbd109b8cd6868b0bca9bab96d107af9d849a8505b3d9c7acd903ee898eb29b02bab4ac88d702a8b8d5b7dd01bcd2cdd28162e89cbd9f2cf598cab11af9c1f9b708fdeba8bd088ffeaac307e8e6c8f902dad4e3c102cdccedd301cfffd5a768000601e301dc95f71fc1f1e3129991cf0b000501e301c0a2c503000501e301a0c167b6f321b88f1f97af148889098fa7069ea303858d17000601e301cb1f8d250b8f06001a01e301c9010100001b2d02561a1d1a03060d03030c12000901e80115bb02000b9328b909861b8c9c959f8910a0f7a6ac9f0bceb0d29fcd07b1f0b4abb105b5d2b7b9b503efbaf0dfef02bba5bc8ebb02a9a3aa86a901bd96bdd5bd638be3ace32d85ad94ad1b839b8c9b09818984890892f4c2f707ebced4d502dbd1c0fd02cec4f1c701d0cac0cb6d000501e50142f496db1fcd9d97129fd7d30c000501e501c1f1f103000501e501c9fd67b6f321c4931f97af148fa50992cb11000501e5019901000601e501df1f8d250b9306001a01e501ba010203000504f0011a010414018f0115011a0e0307010e000c08a5019528bb09861b918aadbeef10a3eccebfa90bd0bba5e48b07b39a8cb48705b6ceefbfe303f093e1f6d902bbde8491ad02a9d8d4adcf01bdb8b5d79b639dc6e4c52d8db7b9ab1b8887d5cd0982d7f1ef0894afcf9107ed82dac302dc8fefdb02cf80f3c101d0eff69d68000601c70180978d1fd2f2f112a2fad50b000501c701c2d9c702b6a4d973dedb67b6f321ca951f97af1492f309949d069ea30386df1f000601c701e91f8d250b9506001a01c701b30101000015a502000b9928bf09861b9ae6ddfebb10a9d79ee5bd0bd4d0cced8707b5edbcc5b305b8c7dfccbf03f1c5c4a4ad02bccf94979101bdfca5dad763c18dd4892d9dcc83a71b91e0e8b10985f5cdbb0897a5e7c507efeae69f02dd8ccd9702cff8f7b501d1bae1c16c000601c4019897f11fde9ea512a9c0d90b000501c401c4a8f303000501c401889767b6f321d6991f97af149a8f0997c1069ea30387eb17000501c40137fd1f8d240b9907001a01c401a401020000000b9f28c509861ba9b1a6dded10b2b7979edb0bdaf0c7bac107b9eac4dfb505bbbd87dfc903f3d097e8eb02bdf8ec9fe701bee28ddff163f6b7fbaf2db5eaf2a11ba0a6c4c7098ae296ed089bd78c9307f486f7e902dec7d9b102d1acfda301d2ab82b70185a9e29f43bc99871fef9fb312b3a9df7a000501db01c6dff502b6a4d974c6b167b6f321e89f1f97af14a4f9099cb7069ea30389bd1f000601db019b1f8d240b9f06001901db01158f01010000050101190210741a18221003030314000c01db01a728cd09861bbcea87dd8510be8cb7eb830be39b95ccb907bf91a5828d05bfaee7f98103f6b3dcc49302bfdb8cabaf01bfe9ede6e964bdc5dab72dd69486991bb3d8ea8f09919dce8508a1c3bcfb07f9d78fa102e0c194a902d39d858b01d3c0d8ff6091e2d166000501db0185f69b03000901db01c9fecd03000501db0199a967b6f32280a71f97af14b3b109a2ff069ea3038bd517000601db01c31f8d240ba706001a01db01f3010100000f0203021221141c1602170113060e14000b01dd01ab28d109861bc6c6b89cd110c3f78891970be7b0bcd5b507c1e4d593b905c1a7d885dd03f7e5bef1e702c0cc9cb19301c0adddeaa564e18cc9fb2de6a8d0951bbdb1fcf30994bba9d108a4b9d5af07fcbf9afd02e1bdf1e502d49588ff01d48bc4a360b3e4ed66000501dd0191a1cf03000901dd01cbcdf903000501dd01c2e567b6f3228cab1f97af14bacd0e000701dd018ce102000601dd01d71f8d240bab06001a01dd01e5010100000e0602100a180e0416020303301401041016000a04c4010bad28d309861bcbb4d0bcb710c6ecb0a4a10be9bb9099f307c38ead9c8f05c2a4908c8b03f8beb088d102c184e4b48501c0cfd5ec8364f2f081dd2deeb2f5931bc29ec6a509968a97b708a5f4e1c907fdf3a0eb02e1fca0c302d4d18af901d4b0f9f560c4e5fb67000501bd0196f7a903000901bd01ccb5cf02b6a4d975d7c367b6f32292ad1f97af14be9b16000701bd018da702000601bd01e11f8d240bad06001a01bd01df01000601bd01b328d909861bd9ff999be910cfcca8ddbf0befdb8ae7ad07c78bb5b69105c599b89f9502c2aebcbcdb01c1b5bdf19d65a89aa9832e86d1e48d1bd0e4a2bb099af6e0e908aaa6869708828fb2b502e3b7acdd02d68590e701d5a19aeb60f7e9a560000501bd01a7f8b703000901bd01ceecd102b6a4d97695dd67b6f322a4b31f97af14c98516000701bd018ef902000501bd0138ff1f8d230bb307001a01bd01cb01000501bd010bbf28e509861bf794aadacd10e18c99cffb0bfc9b8082a107cf85c5ea9505cb8488c5a902c581ecce8701c3818dfbd16692eef7cf2eb78fc2811bedefdae709a4cff3cd08b388cfb3088ac7d5c902e6adc59102d8ed9cc301d781dcd761ddeff93e9c839720c9fad310fc80ef08f1dbf104d3dad502b6a4d977929167d9bd22c8bf1f97af14ded90cee91069ea303929d01d9db728539bb1f8d230bbf0aaf09fd0983038101e701a5694d372321150f0b070503011314a5010101ba00290101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,2,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 203 0xff902050102191401037c1404101c0d090201101400054501f10100050601e90100050601e10100051f01cb0211070614430912021701140103010e050fc9020300000fc31a00051a01bd02080502170104226a1132120c0c0f00052201bb0100050601ad0100051c01a1020f010c1417010b230101181b090d0e050200000f93020100000f8b1d00050601f90100050601eb0100050601e50100050601df0100050601dd020100000ed90207010304140811120405170118250404010101011405021f00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block51 (.nil))
      35 194 0x11e30208040219180c026a0412240c02190e0511e11500052f01d70100050601d30100050601cb0100052301bf02010202150616020e05650414181802060c05120511bd0203000011bb0201000011b102110104010a0f0c0c101b0518250c3300051601119d02171b241a0302022e0d05040403010e0502000010fb1800050601f10100050601e90100050601e70100050601bf0100050601b90100050601b70100050601a701000506019501000506019302010000108502010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block52 (.nil))
      36 257 0x148b0201000014850800056001f9021a070106018a10030202040a0513f702190104060a45041b180d010305010101100513f50205000013f30212240e3017010f150101040501010e0513ef0203000013e7027001040318090f18182f010d04080e0502000013d55b00050601b50100050601950201000013810700051a01e30203020302540408102d0407010c0502000012d51500051f01cb02060207181503780e0806142b05010e0512c90203000012bd1a00050601ab0100050601a3010005060191020100001287021b13140a100811030140040303020e0512850203000011eb02060d064405100502151315020a010e0511e902033500450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1327,2,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block53 (.nil))
      32 307 0x17d90201000017bd02010201050115031818482a0202021101061602020c0b160517b9020105181b0a6b080e0e0c2a080c0504000017a102130106120417110a11072e020d010407100502000016fb0201000016ad02161a180e11040c01140417010d050304100516a90203000016850206030315110a0e5e241204022405040410051683018500051f01cd0100053801bf0209111815032e01011602080f12080e0515bd1400051901b70202280701260a11061b0f010402010e0515b50203000015190005650115930200055901f7021c071c0d181107170118020c06020102100514f51600051b01e9020a30130302070a02020102171b0c0a01100514e71600051d01e3020503040102172b6219031701110414040301120514e10203000014cf0201000014a9020126003d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1327,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 202 0xff9021506030101181305181602180b0d09101300064901f10100050601e90100050601e10100051f01cb026c051b1c0c0c0c0506010a2618010e050fc9020300000fc31a00051e01bf020b0607140b10180d0702010101390f01101300052001bb0100050601ad0100051a01a1021705250b110718140d0e01010c050200000f93020100000f8b1b00050601f90100050601eb0100050601e50100050601e10100050601df020100000edb0219030f091104030b0c1603181803060a05011205021d00450101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1327,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block55 (.nil))
      35 214 0x11e30202040501012c018f030d0d28090c0511e11400052f01d70100050601d30100050601cb0100052301bf027503180e0a2504050214041701030d020601120511bd0203000011bb0201000011b1020d07300b2005150311060a09030101023500051801119f020910310c08040c090101013009010708100502000010fb1a00050601f10100050601e90100050601e70100050601bf0100050601b90100050601b70100050601a70100051d01970216153005151b1103030110090c05109502030000109302010000108502012000430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1327,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block56 (.nil))
      36 289 0x148b0201000014850800056901f9020d05062f0118080f01160d0d10050301100513f70222020a180218041f0c01130521090601100513f50205000013f3020b0629022e1801022107010403010e0513ef0203000013e702100207050245031701041301110709070702120502000013d76400050601b50100050601950201000013810700051c01e3021f191823080f21030407090204010e0502000012d51700052101cb02182407050c0d03010601181802151000053301c90203000012bd0700050601ab0100050601a3010005060191020100001289021817030606170604020118181403010110051287020e282b0802032415030507010c0512850205000011eb020119161a29040318020b090101010e0511e902034800450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block57 (.nil))
      32 301 0x17db0201000017bd021d1b0a080401120715020126020d1301100517b9020a0d0130180a071c1a03070702050101100504000017a102040216140616090f023207100c0502000016fb0201000016ad02220b1b181701070e031813050901040b100516a9020300001685023a0e121d010a26160211060b08030301100516837f00052301cd0100053c01bf02130203022e010122070616030a0e12030202120515bd1800051901b702120b030c0a3812181a0e030401010e0515b50203000015190005620115930200055601f7020e0c5b0401020612110403020e050202100514f51600051b01eb0201040248040d05020c0a1a02080c0201100514e71600051a01e3020b03170118018a051d1004021006010e0514e10203000014cf0201000014a9020123003d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block58 (.cons rankEight1155Head1277component_07Block54 (.cons rankEight1155Head1277component_07Block50 (.nil))))
      16 1583 0x17d5020004000601d90119ebe7f585e30fc0d7f9b6d50b89d18dcbcf078690da8d9b18000601c10103d8c5d9eec506000601bb01029bc3b5f5c306000601b5010180f08cefcd06000501af013c929789b505006501aa01270ad103001a048d01d4010bf3024dc3b7df91a90ad127f709860595c7fde7c702acdaf3af8901b4b6c59c9f5ec191fcc12afad9cfef19e39c96a908cbdedce307e2d6b09d07bd9993a702cbc7badf02bf88b18d01c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb098eef8f04a794db02b6a4d96e9ddf67b6f31ffdd11f97af13989708dcb906b2dd02f49301dfa56ddf35951df71f0ad10190001a049f01ea01040000100f031a17131a04141b0e0704010e0000001a0716021a0118140301130119060b0b102800071c010602030103011205011876180214040e0c0c06051415000a0487010602b10119fab2bde5950fc9b7f1eff30b8ff1889989078a8de2a79d18000602990103dad0adb383060006029301029ce3b4ebb5060006028d010181b8e9bcbb0600050287013cb48f8b93050019028201050487010a01fd01050487010601f801c0a4a0fd0400060ab0018edcc2fd0189ac97c709000501e4015ae9b6a157b3b1f354ec84ab42cda7e5408c8aff3e9c83972fc9c0ff2de487ed2cb8cbb51ea3928b1d9190d11cc5da9930003101bc01370ad703001a03d001b7010901030601100f0a0a02040610010d03100112054def97b9afbf0ad727fd09860598bda5fad102ae84cbb7df01b59cada1b95ef6bca3e72b92f8bee919f1e1f2bf08d0cba69507e787d4eb07c1b5a4f102cd82c6f902c0bcb6fb01c7e7f7af610006029401cda7e51ea3928b12958aed099481c904a9cbdd02bfd1f16edbf96ac5fb208fd71f97af13a3810cee9106b6ab02f5e501e0a3728535b31df71f0ad73b001a03bf01db01030000180207011a18140906080203300d090310000000031b260a1404140103130401030b01050104122c000a09c0010601e9011a88fd86c4c70fd297eaa9910b969182e6c3078e8aeac19f18000601d10103dcdb80f7c106000601cb01029e83b3e1a706000601c501018281c689a906000501bf013cd6878cf105001901ba010506a9010a01b5010506a9010601b001c190a4bf04003e01ab012a01001b01ab01179b010bcf024e9af793cdd50add28830986059bb2ce8ddb02afaea3c0b501b68295a6d35fabe6cb8d2bab97ade31a80a7ced508d5b7efc707ebb8f9b907c5d1b6bb02cebdd39302c1f0bce901c8d898a551000501d80142f2ddb71eb49399129fa58f0999948304ac82df02c185bb6f9a936b81e920a1dd1f97af13adeb0cee9106b9f902f7b701e1a1728535d11df71f0add3c001a02fd01cd0103000016f7020009000601da011a9cb5e7c3df0fdded8af5b90b9ebbd0f8bb0793b1cae3f7059fa4aea79303dfbec5d2e924000601b601029fd8dcfebf06000601b0010182e2c1c59106000501aa013d83a78f9905006601a501270ae503001a03b901f6010bbf024ed5a1b6cb9d0ae5288b098602b190c3cbfd01b789f5adcb5ff2f4aa952bcbc0c1db1a93d9f49d08dbf3a6df07f1a5aaa107cba1cdf302d0b78e8b02c3e0c4d101c9edeeed4a000502900143a4cfcf1ecaea8112acf2e709a081fb04afa1b702c2f4f36fed8b6bd1d120b9e51f97af13bca30cee9106bee102f9cf01e2c9728535f91df71e0ae53c001a03ad01bb01040000010202020313021b140454222808040a0c011218000703980116a9020004000601fc011ac895c1e1f50ff88cf4a1930bb19bc0e0e9079fa8e3b1fd05a884a6e0b103e5dec0a0a302b58dcbe5ff02a3b8d9e09501b9bbadbd990184bcd7abdb3c000501c0013de98f94b305001901bb0107a5a4afd905000a01b60102b78c8ff305000601b101c4e4b3dd01bad489c501928895dd018cc7dbe7130005019d015cf9c8810400390199012e01001b01990116a8010b95024fd8c0c5a5df0af7289d09866192f3a0872c949d8ec91abfab88df08eab982f507feb9988b07d7f682d102d4e8b2d902c7fcd69b01ccbed1cf0185a9e29f4494f0c51efdedab12cbc1cd09afb9a904b6c6bd02c78fd171a7d96d859b20eff71f97af13dce10cee9106c9cb02fec501e5c3728536d31f8d1c0af70aaf09fd0983038101e701a5694d372321150f0b07050301130b940104019d00190101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,1,true⟩],1761,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2049 0xdf12b9109860994c68fbbbd06dbef93eff10386ecdabebf01eac19cd8d97aeba7b4c737eafad28921c096b19f0b95b290b50a8ceacacb09e1e2d68703aef8ee9903a0cbc7ad47000601b301c3efc103001a01b301a39966fb8529e0f108000701b301b1d902001101b301f101001a01b301d50101030007079601cf02000df72b9709860998c0f1868b06dee2e3fbf7038895d0acd901eba6c9e7cf7ba0b2ed9138838bbd9f21ced3d7f90b9a9bf2d30a9199aaad09e5fee7d103b0b38e8f03a1ffcd9b49000501d60175f6d5a704001901d6018fe18f66fb8529f2f709000701d601b6cf02001101d601f701001a01d601ce010200001107161c0625050f1c05120501010e000000061918062201020518030f0612070e26000a10e1010dfb2b9b0986099b92dce2bf06e0dac483fb0389869ef69501ebea92c6f37bc3e592ed389396da8321d8a79cb50b9db7dee70a948dea9909e8e6f3ad03b1afa3b303a2f7d18f01b9e886837698c3eb3df8828153000501af01f297e903000e01af018ab366fb8529fefb08000701af01b9f302001101af01fb01001a01af01c9010100000fc702000dfd2b9d0986099cbbd2d0d906e1d6b487fd0389bec69af301ec8bf6f6c57bd5bea5db389b9ca8b521dd90fed30b9f85d4f10a95c88a8f09ea9af99b03b1edae8503a3b3d38901b9f881b976a9bb8d3dfdab931c93d2af10f3d1cb64000d01af01909f8566fb852a84fd09000701af01bbc502001001af010dfd02001a01af01c601000501af01b902000e892ba9098609a4b195e5f506e7bdd4a089038c90b1f7a701edd6d194b17cbfd596ef38cbbdfee121fa8bcc870ba8d999ad0a9ea5c9d309f2d39caf03b4e1edf103a69bdee501bb97d3d5778f86d93eb2c6c756000501af0182939f03000d01af01919af166fb852aa98909000701af01c5b102001101af018901001a01af01b8010200000fad02000e932bb3098609aafde38cf706eca984b493038ea9f6aefd01eeffc782cb7d9892f59538f3da86db22929cb79d0bb0dee7df0aa5c8e9a109f9d7b9d503b798a38b03a8c7e8c701bc9cd89777e3db833edef2dd5c000501ad018e9fa503000e01ad01828b66fb852ac79308000701ad01cdcb02000f01ad01200e9303001a01ad01ac01020000010700810f9f02000e9f2bbf098606f290a4cc9f0390fbe28bb101f0caa1a0b77e82a9e6a939a3fbdd8722af9784d10bbab2ac9b0aaea6a8e50a828fdce903ba8ce2f703abaff4a301bdbcaab378c9a6cf3f948e915a000501a6019ce0f903000d01a60192fdf766fb852aeb9f09000701a601d7b702001101a6019f01001a01a6019e01000509f4010ea72bc7098606f5ffe4dca70392dcff9ea901f1d1b2deff7ec98eb1e139c49296cf22c2be8dc90bc0ea84c30ab48fa8bd0a87dff4a103bc858dbf03ad9ffc8b01bea6e19b798d83d73fb7cb894d000501a601a6b7b103000d01a60193d0bf66fb852b83a709000701a601ddff02001101a601a701001a01a6019501010000000eb72bd7098606fddee4fcb703969fb9c49901f3dfd5dc8f7fd6d7c8d13a84bf89df22e98c9fb90bcdd9b5930abfe1a7ed0a9380a39103bff5e2cf03b1808bdb01bffbceeb7a94bde73df8828153000501a401b9e4a103000d01a40194f5cf66fb852bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b000601a4011f0eb703001901a4010f83010100000ef502000ec52be509860399a9ccc5ab01f5cc94a9cd0180d2c7ccd33abce6aebd238af0cf8b0bd8faefd90ac9f987a70a9ceccc9303c3a8ad8d03b4a499b101c1b5eee17b8b80d53ea9df87520005019e01cadbc303000e019e01868d66fb852bddc51f85a912def90bf6cd069fd3140005019e018b010006019e011e0ec503001a019e01f4010005019e01ef02000ecb2beb098601f6b1c1b8c3018187d3859d3ad4f799d32399adf5e50bdde4d1f70acea7e7890aa188dddd03c4e2cd8303b5d89f9f01c285d7ef7bbde6bb3ec3bba9450005019e01d1fcad03000e019e01c48366fb852befcb1f85a912e6d70bfbc306a29d02e99b01dae51a0008019e01cb01001a019e01ee010005019e01eb02000ecf2bef098601f6f58a97e70181ab85aaf93ae582b6b723a381baa10be180be8b0ad19ca6f50aa3f0e9b903c5dee2a703b6d0a39301c2baf3a37bdfd4ff3ed4ce95450005019e01d6e7c903000d019e0196eda766fb852bfbcf1f85a912ebeb0bfee706a3f9150005019e01a1010008019e01cf01001a019e01ea010005019e01e902000ed12bf1098601f796eec7b90181bcdebde73aed8884e923a7eb9cbf0be2ceb4950ad2d6c6eb0aa5a4efa703c69cecf903b78ca58d01c2d5c0fd7bf0cca13edd97cb450005019801d99d9703000e01980181f966fb852c81d11f85a912eeb50c80b906a4e7140005019801bf0100060198011d0ed103001a019801e8010005019801e502000ed52bf509860181e090e3c33afd93a1cd23b1bee0fb0be5eaa0a90ad5cb86d70aa88cfb8303c799829d03b884a98101c38adcb17c92bae53eeeaab73f0005019201de88b303000e019201ab9d66fb852c8dd51f85a912f3c90c83dd06a6c302e99b01dbfb1a00060192011c0ed503001a019201e4010200000ee302000ed72bf709863b8598efff23b6a8c3990be7b896b30ad785a6cd0aa9c180f103c7d78cef03b8c0aafb01c3a5aa8b7ca3b2873ef6f3ed1c93d2af11e0be8108ecc9b70482e79902b4f18f0197bfef66fb852c93d71f85a912f6930c85af06a7b102e99b01dc9971c333cd1efb1b0ed70aa909fd0983038101e701a5694d372321150f0b07050301130ee20102019500370101000100
      (by decide) ⟨880, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block60 (.nil))
      30 2161 0xcff2a9f09861fb7c3aab6fb12ee8ee6a0fd08c9a9d1b1f306a4daa28aff02ede39b90d101dbbbc3bd9772face81c934a0badde71fad89d1f10ab9d8c5fb09b9f2af850991cc88890393a68fd70385eed88301f1fda38158000a01bc01b8cde903000901bc019eb5b303000601bc018ad7759dfd2789ff1f85a917b9990e000701bc01acdf02000a01bc010cff02001a01bc01fd01000502f501f702000d832aa309861fc19a8adf8f12f3f686b98908cbfbbd8ea706a6d282938302eed3e9da8d01dbff8c9cbb739e80a7a534b0c5facb1fb6dd96ad0abcf4b28f09bce6eef10994b493e50394a2a4fb0386e6dbf701f2c7e2fd5a000a01b901c3c2c503000a01b90183e702000601b901b3fb75c2892796831f85a917c0b50e000701b901ade302000b01b9018301001a01b901f601000604a501852aa509861fc685baf39912f6e9d6c58f08cda4b2fcc106a7cdf2978502ef8c90feeb01dca0f0cc8d73afd9ba9334b8cbc8fd1fbbc6f8cb0abec2a89909bea18ee70995e899d30394e0afcd0387a2ddf101f2ed82fb56000901b60123c8fcf304000901b601a0eb8103000501b60186c8cd75d48f279c851f85a917c4830f000701b601aea502000901b601220d8503001a01b601f301000508e101cd02000d9d2abd09861399d597d5d708dd8fb9a6f906b39cb2c79d02f4afe8b7d301dfb6a587e57584879cbb35998ef5d51ff5bc93b30ad1e9b19109cfdc8def09a6d8dffb039ac9afa5038cf2f5a901f6ac82e354000a01b6018ab99b03000901b601aac1b903000601b601c0a577acd727e49d1f85a917efab0e000701b601b4bd02000b01b6019d01001a01b601cc0102000010c702000da12ac10986139fbcb7ede308dfe1a583ad06b59492cfa102f5a0b7818f01dff9ede78975a7b9c29735a99a92b91fff8fd7ef0ad5859da509d2d0cddb09a9c0ebd7039bc5c4c9038deaf99d01f6f6c2df5a000a01b30195adf703000a01b3018fed02000601b301e9c977d0e327f0a11f85a917f6c70e000701b301b5c102000b01b301a101001a01b301c601000604c601a32ac3098613a2b087f9e908e18a9af1c706b69082d3a302f5d8dea5ed01e09bd296db75b992d58535b19fe0eb2083f9ba8d0ad6d393af09d48aedd109aaf4f1c5039c83cf9b038ea6fb9701f79be2dd0184dccdb93df88281249ae8a55d000801e00105acf78704000501e00188fe9b77e2e927f6a31f85a917fa950f000701dd01b68302000b05f701a301001a01dd01c3010100000202011816020e5e1a060301121a070f0601120000002205032d15182a050102041002010e2a000b05f301ad2acd098613b0f298b68708e7d6e898c906bafbb2e7ad02f7f2a2ddc301e1c4c884f57691d0b3ab35d9bbe8e5209c8aa5a30aded8e1e109dbae8d9f09b1f98eeb039eba84b50390d384f901f0b1e9af718498bd54000501b601abd89903001101b60189e5b55a82f72894ad188c9b0c000701b601b8cd02000b01b601ad01001a01b601b3010100000107008110a302000db92ad9098613c2a7f8feab08efccabade506c0e2d2ffb902fac48eb9f701e38fa2a2e176fbe7a4bf3689ddbf9120b984f2d70ae8aca69d09e48bcce309bab1b1ff03a1aec4a10393bb90d501f289f0b371e9e48962000501af01cac6f503001201af01e1a15a82f728b8b918a1ef0b000701af01bbd902000b01af01b901001a01af01a201020000000dbb2adb098613c59bc98ab108f0f5a19bff06c1dec383bb02fafcb5ded501e3b186d2b3778dc0b7ad3691e38dc320bdeed4f50ae9fa9ca709e5c5ecd909bbe5b7ed03a1eccef30393f792cf01f2adf1c971fadbab5b000501b201cfd9020012038e018af5f35a82f728bebb18a5bd0cee91069ad503bc14000a01b501200dbb03001a01b5019f01010000109102000dc52ae5098613d3ddd9c6cf08f7c1eec38106c6c9f397c502fd95fa96ab01e4d9fcc0cd77e5fe95d336b9ff95bd20d5ffc08b0af1ffead909ece98ca709c2e9d59303a4a3848d0396a39cb101f3e1f7b772cfafd53df8828122e9b5d166001101dc018bdd8d66fb8528dcc509000701dc018dcd02001101dc01c501001a01dc0190010200000205011206301305141705020d040501100000000f01050c221a162b02050e0b0c26000b04c201cd2aed098613dfac99f6e708fce5c5fbe906cab9b3a7cd02fef797a9a301e5e18dff9578ace2e18b36da95cf8520e9a6c9830af8b7c38109f2d28bff09c8b9eccb03a69baed5039893a4994b000601b201938cdd03001a01b201afd566fb8528f4cd08000701b201949502001101b201cd01001901b201108502000601b201d32af3098613e8878a9af90980e0a7c6b706cdad83b3d30380a08d97bd01e6c6bb8e8b78e1ee99d536f2a6ba9b20f7e3efdd0afda1a59f09f780ebe109ccd5fe9503a7d5cecb0399c7aa874b000601b201c5f2c303001901b2018cedcb66fb852986d309000701b201998b02001101b201d301001a01b201fd0100050390010dd92af9098613f0e1fabf8b0984db89918506d0a0d3bfd90381c98385d701e7abe89d817996f9d29f378ab7a5b12186a196b70b828b87bd09fbafcbc309d0f28fdf03a98feec1039afbaff54c000501de0173f8d8a904001a01de01abc166fb852998d908000701de019e8102001101de01d901001a01de01f5010100001f01010f052512080d33060d05010e000000450116010310081002061305181812071028000a01b9010ddf2aff098613f9bceae39d0988d5eadbd306d394a3cbdf0382f1f8f3f101e89195abf779cc858ae937a2c890c72194debd910b86f4e9db09ffdeaba509d58ea1a903aaca8eb7039cafb5e301b9e8868374abbe8f3df882811c93d2af10f297e908ecc9b70482e79902b4f18f018de9b766fb8529aadf1f85a912cfff0ba2f7069ad502e99b01d8dd71c333cd1efb210ddf0aa909fd0983038101e701a5694d372321150f0b07050301130fed010101af00330101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block61 (.nil))
      28 2364 0x12bb02000c9f29bf09861dcfa1a2f39b11e2e0e1dedd0889fdb8889305f6a0a0ca9f02d8d4bdadb101cee5f1ceb76ca996f8a9319eadab871dc5b4e6d109ecbca29b08f486b2e508ce89eee902fc8290f702efadfaa301e481a3e167d284cf5f000501b701c681c503000901b701f7dbd303000501b701abf76ebbdd24e99f1f85a9168bf90e000701b701acbd02000601b7019b1efb220c9f06001a01b701ba01000513db010ca329c309861dd8f8839baf11e8c881f6e9088ccfa3e4c705f89880d2a302d9c58bf6ed01cfa9baaddb6cccc99e8531aeb8c7eb1dcf88ab8d09efd88eaf08f6faf2d108d0f1fac502fcfea69b02f0a5fe9701e4cbe3dd67f3f3935b000501b701d1a6b103000901b701f9aa8702b4f18f7ed59b6edfe924f5a31f85a916939516000701b701adc902000601b701af1efb220ca306001a01b701b101000601b701ab29cb09861deca5c3ebd711f496c2a7810891f2fb9daf05fc87c0e2ab02dba6a989e501d0b0cbeca36d93ade9bd31cecf81b31de2afb48509f68fe6d708fce3f2a908d6c291fd02fef6d0e302f29685ff01e5e0e3d568b7d09b5a000501b801e7f08903000901b801fcc6ef03000501b801a7e36fa881258dab1f85a916a1cd0e000701b801afe102000601b801d71efb220cab06001a01b8019f010006039801af29cf09861df5fca493eb11f9fde2bf8d0894c4e6f9e305fdffa0eaaf02dc96f7d3a101d0f494cbc76db6e08f9931deda9e971dec82f8c109f9abd2eb08ffd8b29508d9aa9dd902fff2e68702f38e89f301e6aba3d156000901df0122f394f504000801df0104fe95a302b4f18f7fd1876fcc8d2599af1f85a916a8e917000701e001b0ed02000501e0013deb1efb220caf07001901e0011297010100000219110601200d0218201111000504e6010b0301341305019015010b030d0d000c04d501bd29dd09861e97ebf5a0b1128ea79393b7089de39ffd990684e2b186bd02dfa18ad4b301d2e0d399856eb2d0939b329781c2f51e8de7a8930a84cd8db10989f091cf08e396c6db0383a5b0c502f6b297c901e8b083c356000a01b9019ad5ef03000901b90183e7d903000501b90180e1c570cab725c3bd1f85a916c28b0f000701b901b4d702000601b901b11efb220cbd06001a01b901f901000601b901c129e109861ea1c2d5c8c512948eb3abc308a0b58bd9cd0686da918ec102e091d99def01d3a49bf8a96ed682b8f732a78cdfd91e97baeccf0a87e8f9c5098ce4d1bb08e5fed2b70384a1c5e902f7aa9bbd01e8fac3bf56000a01b901a5fadb03000901b90185b68d03000601b9018ae970eec325cfc11f85a916c9a70e000701b901b5e302000601b901c51efb220cc106001a01b901f101000604d901c729e709861eb084e684e3129ce9a3cfd508a4afeda49b0689cde19ac702e1bacf8c8901d489c9879f6f8b8df1c132bf9dcaef1ea5f893a90a8cd2dbe3099193b19d08ea9ae4810385dbe5df02f8dea1ab01e9eaa3b956000a01e301b6f1fd03000901e30187ebdb03000601e301c8df71a4d525e1c71f85a916d4910e000801e301b501000601e301e31efb220cc706001a01e301e501010000060f12021f07121601191701020d040610000000062b091805130a35030402010c26000a0ac0010cc929e909861eb4f09698ed129fdcf3dbdb08a5d8e392b5068ac9d19ec902e1f2f6b0e701d4abadb6f16f9ce784af32c7a399a11eaae1f5c70a8ea0d1ed0992cdd19308ebcee9ef038699f0b102f99aa3a501ea8fc3b757000a01bd01bcc4b303000901bd0188d2f503000501bd0181ddb171b6db25e7c91f85a916d7df0f000701bd01b7fb02000501bd013eed1efb220cc907001a01bd01e101000a02f601cd29ed09861ebec6f6c18112a5c493f3e708a8aaceeee9068cc1b1a6cd02e2e3c4faa301d4eef696956fc099aa8b32d7aeb6851eb4b5ba830a91bcbe810995c290ff08eeb6f5cb03879685d502fa92a79901eada83b356000a01b901c7e99f03000901b9018aa1a903000601b90186d571dae725f3cd1f85a916defb0e000701b901b98702000601b901811efb220ccd06001a01b901d901010000000cd329f309861ecd8986fd9f12ae9f8497f908aca5b0b9b7068fb581b2d302e48cbae8bd01d5d4a3a58b6ff5a4e2d532efbfa19b1ec2f2e0dd0a96a6a09f0999f0f0e108f2d387950388d0a5cb02fbc6ad8701ebc9e3ad5d000a01bd01d8e0c103000901bd018cd6f703000601bd01c4cb7290f92685d31f85a916e9e50e000701bd01bad902000601bd019f1efb220cd306001a01bd01cd0101030008039101d529f509861ed1f4b791a912b192d4a3ff08adcea6a7d10690b0f1b6d502e4c4e28d9b01d5f687d4dd7086fdf5c332f7c4efcd1ec7dcc2fb0a97f496a9099bab90d708f4878d8303898eb09d02fc82af8101ebef83ab56000a01d401deb2f703000901d4018dbe9103000501d40182d99d72a2ff268bd51f85a916edb30f000701d401bb9f02000601d401a91efb220cd506001a01d401c9010100000a0a031b1806270318051001140501011016000704ba0111bf02000cdb29fb09861ee0b6c7cdc712b9edc4c89108b1c987f29f0693a4c1c2db02e5edd7fbb501d6dbb4e3d370bc89ae8d338fd5dae31ed699e9d50a9cddf8c7099fd9f0b908f8a39ecd038ac8d09302fdb6b4ef01ecdee3a55b000a02f901efaa9903000901bd018ff3df03000601bd01979372d991269ddb1f85a916f89d0e000701bd01bcf102000601bd01c71efb220cdb06001a01bd01be0102000001070081000ce52a8509861ef8cfb8b1f912c8afd584af08b895d599a106988ff1d6e502e8879cb38b01d884aad1ed7194c78cb333b7f1e2dd1eeeaad4eb0aa4e3c6f909a6fd908708ffa7bbf3038cff85ad02ffe2bed101ee99839b61000901bc01248bc6a704000901bc0193f7e103000501bc0183fead73b3af26bbe51f85a9178aa30f000701bc01bfcf02000501bc013ff91efb220ce507001a01bc01ab01010000118902000cf92a9909861fa98199fadd12e5b3f5fceb08c5aeefe7a506a1e6d1fef902ecbaa5a2b701dad696aea172c5c2c8ff3488a9f2d11f9eccab970ab4eee3dd09b5c3cfa3098daff6bf0391ebefe10384bad29501f18dc3870184dccdb93df8828123a89edf10f297e908ecc9b7059bffe502b4f18f0185cce174e7eb26f7f91f85a917aeaf0cee91069ad503ab9901d8dd71c333cd1efb220cf90aa909fd0983038101e701a5694d372321150f0b07050301131188010201bf00350101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,1,true⟩],1471,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block62 (.nil))
      30 2456 0x11002182604065f171a130713040e0f000701d50114bd02000bbf28df09861be6ff9bafbb10d7b2dd9cbd0bf5a49e828707cad19edeb305c7e69f89bf02c3c5dfca9101c2909fdfd765d7dfef892e9c9ff8a71bdddffbb1099f9ffebb08ae9ab6c5088ac7d5c902e4de929702d8ed9cc301d685a4c161a5a7ef65000501d401b78da503000901d401d181f302b4f18f76cd9767d9bd22c8bf1f85a914ded916000701d401929d02000601d401bb1efb230bbf06001a01d401bc01020000030402010c11130e0181162f050c13000a13d2010bc928e909861bff988c93ed10e5f4edd8db0bffd3bc88c107d19dec85b505ccd1cf9dc902c5dfa481e701c3b995cdf166b09dcdaf2ec4bc80a11bf5f0e6c709a7a5cced08b5bdd6930891cbf2ef02e794c7b102db99a6a501d7bfc4b761f9fc9961000501bd01d3a9b303000a01bd0185f502000501bd01b4b168b3db22e6c91f85a914f0df0e000701bd0194fb02000601bd01ed1efb230bc906001a01bd019d01000601bd01cb28eb09861c8483bca7f710e8e8bde4e10c81dcf5a3b307d2c6e1f3cf05cdcdbfa1cb02c697cba6c501c3daf9fdc366c1f6e09d2eccc1ced31bfadac8e509a8f3c2f708b6f7f6890892fff8dd02e7d2d28302dbd5a89f01d7e4e4b5628af3bb60000501bd01d8fbe903000901bd01d5ed8f03000501bd01c98368c5e122eccb1f85a914f4ad0e000701bd0195c102000501bd0139f71efb230bcb07001a01bd019701000601bd01cf28ef09861c8dda9cd08b10eecfddfced0c85efe7d99707d598cdd08305cfc59fa9cf02c78899f08101c49ec2dce766e5a985f92edcccebb71c84ae8da109ac8faf8b08b9ecb5f50895e884b902e8cee7a702dccdac9301d8afa4b162ace1ff60000501bd01e4a0d503000901bd01d7bbc302b4f18f77f2a768e9ed22f8cf1f85a914fbc916000701bd0196cd02000601bd018b1efb230bcf06001a01bd018b01000601bd01d128f109861c92c5cce49510f1c3ae88f30c87f9a0f48907d6c1c3be9d05d0c18fadd102c7c0c194df01c4c0a78cb966f78298e72ee4d2b9e91c8997efbf09addda59508bba6d5eb08979c8aa702e98cf1f902dd89ae8d01d8d4c4af62bdd9a160000501bd01e9f38b03000901bd01d8a2dd03000501bd0186f968fbf322fed11f85a914ff970e000701bd01979302000601bd01951efb230bd106001901bd01148502000507c8010bd528f509861c9c9cad8ca910f7aacea0ff0c8c8c93a9ed07d993af9ad105d2b8efb5d502c8b18fde9b01c583efebdd679ab4bec32ef4ddd6cd1c92ebb3fb09b0f991a908be9b95d7089a84968302ea89879d02de81b28101d99f84ab62dfc7e53df8828120f597f769000901c001d9f19103000501c001b09d699fff238ad51f85a91586b30e000701c001989f02000601c001a91efb230bd506001a01c001f90101000013e902000bdb28fb09861caadebdc8c7118085bec5910c92a8befac307dd8e90e59f05d5acbfc1db02c9da85ccb501c5e99cfad367cfbff78d2f8ceec1e31ca1a8dad509b5e2f3c708c2c9f5b9089ea0a7cd02ebc3a79302dfb5b7ef01da8ee4a56392adcb6a000501d401868f9903000901d401dca6df02b4f18f78ee9369d691239cdb1f85a915919d16000701d40199f102000501d4013ac71efb230bdb07001a01d401e8010200001703270211041c03350a0b020c12000709890113c702000be7298709861cc7e2dec1831191bb9f8db50c9ee1969bef07e583d3fabb05db93dfd9e702ccabf1a8e901c7b3f798bf68b9d6e8a12fbd90988f1cbea3a88909bfb6b88308cba7b4fd08a6d8cae102eeb7e6ff02e29dc3cb01dbeea49963f7f99765000501c001a7fddd03000901c001e191fb02b4f18f79e9ff6ac2b523c0e71f85a915a6f116000701c0019d9502000601c001831efb230be706001a01c001c60102000013a702000bf3299309861ce4e6ffb9bf11a2f0ffd5d90cab99edbd9b07ecf9978fd705e0fafff1f302cefddd859d01c8fed1b6ab69a3edd9b52fedb1eebb1cdb9df5bd09c989fcbf08d484f4c108af90edf502f1aca6eb02e585cfa701ddcde48d64ddc4e36a000501b701c9eca103000901b701e5fd9702b4f18f7ae5eb6baed923e4f31f85a915bcc516000701b701a0b902000601b701bf1efb230bf306001a01b701a601000504a8010bfb299b09861cf894c089e711aebfc085f107f29ceec8bf05e4eac081fb02d0defa989501ca85e2f4f369ead2a4ed308dc8a8831ceec4feb509cfc1d4e708d9edf49908b4e185ad02f3a4d1b302e6f5d78f01dee2e48565a1a1eb3df8828121e0b5f963000901b701e999ff02b4f18f7bb8b36bf6f123fcfb1f85a915cafd16000701b701a2d102000501b7013be71efb220bfb07001901b7011391020005068f010c8729a709861d9598e182a311bff5a0ce9507fa92b1dddb05ead1e09a8702d3b0e5f4c901cbd0bd92df6ad4e9968130bde9feaf1d8bbfcbe909d99599a308e2cbb3dd08bd99a8c102f699919f02e9dde2eb01e0c2a3f96686edb75b000501ba0182a4bd03000901ba01ee859b03000501ba01b49f6ce39524a1871f85a915e0d10e000701ba01a5f502000601ba01a31efb220c8706001a01ba01f30101000012e502000c8d29ad09861da3daf1bec111c8d090f2a707fe8d93a8a905edc5b0a68d02d4d9dbe2e301ccb5eaa1d56b89f4cecb30d5fae9c51d99fcf2c309ddfefbc108e6fa93bf08c1b5ba8b02f7d3b19502eb91e8d901e1b283f366b9d39d64000501b701939bdf03000901b701f0bae902b4f18f7cf2956d99a724b38d1f85a915ebbb16000701b701a7c702000601b701c11efb220c8d06001a01b701e401020000000c9129b109861dadb1d1e6d511ceb7b18ab30880deff84dd05efbd90ae9102d5caaaac9f01ccf9b380f96bada6f4a730e68686a91da3d0b6ff09e19ae7d508e9eed3ab08c49dc5e702f8cfc6b902ec89eccd01e1fcc3ef66dbc1e161000501e7019ec0cb03000901e701f2899d03000501e7019bb96dbdb324bf911f85a915f2d70e000701e701a8d302000601e701d51efb220c9106001a01e701db010100001003170f030b29031818021301030e000000750102140403151503130203061230011028000701c201010700810000000c9729b709861dbbf3e2a2f311d792a1aec50884d9e0cfab05f2b0e0ba9702d6f3a09ab901cddee08fef6be2b2acf130fe96f1bf1db28dddd909e684c9f308ee9db38d08c8b9d7b102fa89e6af02edbdf2bb01e2eca3e9678ea7c73df8828122afb7ed10f297e908ecc9b704f4beeb02b4f18f7dd9af6df3c524d1971f85a915fdc10cee91069ad503aaa501d8dd71c33cf31efb220c970aa909fd0983038101e701a5694d372321150f0b070503011312cd010101bb00330101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,1,true⟩],1409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block63 (.nil))
      22 2085 0x30915022c231f0c0809000706c801169b020004000601e9011ad0fec6c1850ffdb2aaa7830bb4ffb0c0b907a1dcd9868d05a9e68e8d8103e6ffe5c09302b5f49dd7af02a499bcf3a501b9f8f89ae90184e8d5eecb61b394a6b73dfdd2dea346001901a30107a1889e8f05000a019e0102b5d88a85050006019901c698b9cb04003e0194012a01001b019401169a010b8f024ff2fbd3c38f0b8128a109862ca2f1fa991ac891968f08edb0b28508818cd8fb07defa9ff702d5d9c8a902caa8dffd01cd82c4ff3a000601e8018893991f88929b12829cc10b000501e801b882cd02b4f18f71cda966fb85218e811f85a913eee70983e9069ad50381a31f000601e801851efb1b0b8106001901e8010b8d0104000072052207082b02031701180214010115000b0ab7010608d6018f28af09861af2ee97cdcb1091dbdafbad0bc3c1c0fcd707aafb9289c305b0c99ea98f03ebeb95d49d02b8feb0d8c102a78d8cffab01bbe5b6e8a762af84aab92cdb999ef71ae9f5c5e108f8d1eccb088ba4b8b507e8e6c8f902d98c92e702cdccedd301cf87a4f168000601cd01dc95f71fafd395129991cf0b000501cd01bdd58302b4f18f72dde766fb8521b88f1f85a9148889098fa7069ad503858d1f000601cd01cb1efb250b8f06001a01cd01050dd90115d502000b9328b309861afcc4f7f5df1097c2fb93b90bc7d4b3b2bb07adccfde5f705b2c0feb19303ed9c9190e902b9eeffa1fd02a7f7a3f0bf01bca8ffc7cb62d2b6d0952ceba4bbdb1af3c98a9d08fbedd8df088e98f8a107ebced4d502da88a88b02cec4f1c701cfd1e4ed6d000501e70142f496db1fbaf881129fd7d30c000501e701bfa3b703000501e701878b66fb8521c4931f85a9148fa50992cb11000501e7019901000601e701df1efb250b9306001a01e701d401020000070b07012e022f012b020115010101031016000905a50115cd02000b9528b509861b81b0a889e9109ab6cb9fbf0bc9ddeccdad07aef5f3d49105b3bceeb59503edf4ceef8f02baa7a6c6db02a8acafa98901bccae3f79d62e48fe3832cf3aa8a8d1af8b2ecbb08fdbbcee9088fd3989707ed82dac302dac6b2dd02cf80f3c101cff784eb0184dccdb94380978d1fc0cab712a2fad57e000501d001c08ad103000501d0019bdd66fb8521ca951f85a91492f309949d069ad50386df17000601d001e91efb250b9506001a01d001cc010203000601e20115bf02000b9928b909861b8b8788b1fd10a09debb7cb0bcdf0df839107b1c7dfb0c505b5b4cebd9903efa5caabdb02bb97f5909702a996c69a9d01bd8eacd6c16387c288df2d83b5a6f11b8286b0f70980d7bafd0892c7d88307efeae69f02dbc2c88102cff8f7b501d0c1c4e75ee3cde971000501de01cbefa303000901de01c1d98502b4f18f73c58166fb8521d6991f85a9149a8f0997c1069ad50387eb1f000501de0137fd1efb250b9907001a01de01be010200000f16170215021702220f02170c12000b03cf0115a902000b9f28bf09861b99c998ee9b10a8f8dbdbdd0bd48d8ad3e707b5c2c0fb9305b8a89ec99f03f1af83c6cd02bcc0eafeb101bdf3d9e5b763bccdc1a92d9bc692871b90c3d7d10985c19d9b0896f6b7e507f486f7e902dcfce7f702d1acfda301d1b1a4e15f96b3cf6b000501ed01dce6c503000901ed01c48ed303000501ed0182f766fb8521e89f1f85a914a4f9099cb7069ad50389bd17000601ed019b1efb240b9f06001a01ed01a80102000001021a062a0f0402192601080312000505a2011001011b060a08122c0a170f010a0e000c059001a728c709861bacf6d9bec310b4c79c8bf50bdcb2efbfaf07bae698b3fb05bc97ded9a703f490fabfe502bea28891a901befaeba3ff6483b28ce12dbbdccbcf1ba3eae0c9098bf8f5c3089cdfb7bd07f9d78fa102def592bf02d39d858b01d2c6a4d95fda90d766000501e201f3b09d03000901e201c7abbb03000501e201d5bf66fb852280a71f85a914b3b109a2ff069ad5038bd517000601e201c31efb240ba706001901e201158b0101000010020503180f171c063002040f0102011017000503b30101070081000014ff02000bab28cb09861bb6cdb9e6d710baaebca4810be0c5e1f59307bdb88490af05be8fbee1ab03f5c1f5fcb102bf92d6dae501bfbeb483a364a6e4b2bd2dcbe7e8b31badbea585098f94e1d7089fd3f7a907fcbf9afd02dff1a7e302d49588ff01d390e4d55ffbff9b3df882811ffed58979000901c301c8f9ef02b4f18f74fee366fb85228cab1f85a914bacd09a6a3069ad5038ce11f000601c301d71efb240bab06001a01c301fe01020000000bad28cd09861bbbb8e9fae110bda28cb0870be2cf9b908507bee0f9fec905bf8baee5ad03f69ab3dad702bfcafdffc301bfe098b2f564b8bdc5ab2dd3edb6e51bb2a887a30990e2d7e108a18e979f07fdf3a0eb02e0afb2b502d4d18af901d3b684d3608cf6bd6d000501e50184a7bf03000901e501c9e18903000501e50193b566fb852292ad1f85a914be9b09a7f5069ad5038da717000601e501e11efb240bad06001a01e501f7010100001a41020301011627020404020c0000000f11161408072b142206080301010e24000a01c4010bb328d309861bc9fafab6ff10c5fcfcd4990be8ebc6e0db07c2dbdbc99705c1fefef1b302c0f3f3eddd01c0c5c5c1eb64edc8fdf52debfea1fb1bc0e5adfd0995ccb9ff08a5bcf78108828fb2b502e1e9d2ab02d68590e701d4a5e4cd60bfdca33df8828120959ee110f297e908ecc9b704cc96d702b4f18f75d1ab66fb8522a4b31f85a914c98509aceb069ad5038ef901d8dd71c338ff1efb230bb30aa909fd0983038101e701a5694d372321150f0b070503011314e3010101ba00250101000100
      (by decide) ⟨704, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xfff0200050601f70100051c01ef0207021b0b0d7811072716040303020e1100053d01d90100053d01d10201071804241a062c040907010501010110050fcf1600054501cb02190110081701270701191106010607060202010114050200000fc91d00050601bb0100050601af0100051d01a10201171e1108160118181001090c050f9f020300000f97020100000f851e00050601f70100050601f10100050601ed0100050601eb0100050601e7020100000ee502010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block65 (.nil))
      35 263 0x11e90200053101e502080907182e061418250203070c0502000011dd02022f0914042d09110c010c010c0511db2600051f01d10100055301cd020d071810081617012908100306010e0511cb1400051701c1021a1c1e121d171009010216010c0511bf1200051d01af021401071841050101121d0d03020104010101120511ad02030000118b0201000011812400050601f90100050601f70100050601cf0100050601c90100050601c50100053501b702102407280118131d020a010209010e0502000010a502050119152a0207270701100601030e0510a30203000010a130000506019302010000108902332508050119150f01010203020201011005021b00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block66 (.nil))
      36 192 0x149b02000506018f0201000014890700050601fd0100050601eb0100051f01cb0215100c110b2401041b1b100101040e0513c70203000013a90201000013952000050601f70100050601e90100050601df0100053301d1020a1413080109240216032d0101020e0512cf02090f010118182e0218131101010304020101120504000012bd2e00050601b50100050601a302010000129b0201000011fd02060205010f1d03020e06640e0703300d0b01120502000011f502012900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block67 (.nil))
      36 445 0x19b50204010114030403180e0703110718180c06030301140519b31b00051b01f9020f180801162c0402010f0717030d0507100517f50203000017db0201000017bf02021602110706120b060612071a0a010a0101120502000017990201000016c9020e0301181c01012d022307070c020803100516c702030000169f0209041a14044104032501040302020e05169b7000054b01e9022d0406201f03240b01010a0515e7020301031a0f1808621001051919021304100515e52500056201d90201000015d10210061e1826050511051c0f0202020101100515cf1c00051901c3023e0a0e3802120401270406040e070e0515c10203000015ad02101c4707181101040208070a0c0515ab022e1a16020e09080b231102010c0515a9020500001591021a040615291b032d07020902090101011005020000158302102a0218230a1406011810090c05158102061206200e13040102171207030e0701100514ff0205000014fb0201000014e70212150634080904400103040101020e0502000014c1020403162d065622020e0a18030e060101100514bd0203000014a102120302040f0505170118182c030f03081005149f020301d400450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1321,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xfff0200050601f70100051a01ef020a11172e04183006030703060c0f00053701d90100053701d10213051a1e11010d020207290716030e050fcf1400054b01cb020c04280b09170516010139020105060210050200000fc91900050601bb0100050601af0100052701a102190605240701180d040401010118040f05040c05030116050f9f020300000f97020100000f852800050601f70100050601f10100050601ed0100050601eb0100050601e7020100000ee502010900430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1321,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block69 (.nil))
      35 273 0x11e90200053b01e5020d130a0217011813020101191809020501020501140502000011dd020d05031c0a0e0c0c4502010a07080e0511db3000051d01d10100054d01cd020607041430162d030f0303060c0511cb1200051901c10209031c14181133010303090504040e0511bf1400051701af020b160945011901180a0204090c0511ad02030000118b0201000011811e00050601f90100050601f70100050601cf0100050601c90100050601c50100053b01b7020a0e08041830041202110703060a0105120005410110a5020f0a04033404101301010219150310070101120510a30203000010a11f00050601930201000010890213060501310427051812050a010607021005021b00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1321,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block70 (.nil))
      36 180 0x149b02000506018f0201000014890700050601fd0100050601eb0100051d01cb020c010203165402480b1951100c0513c70203000013a90201000013951e00050601f70100050601e90100050601df0100052f01d102040d08041a1003180202010414181801100512cf0205041b3b0b16010e160c01030c0504000012bf2a00050601b50100050601a302010000129b0201000011fd02150323191d02340306010d030c0502000011f502012300450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block71 (.nil))
      36 453 0x19b50264100216011a16034802080806010e0519b31500051901fb02020102021e421203020118090f010e0517f50203000017dd0201000017bf020b0102110718200904031613060307010609120502000017990201000016c9021f171304171507110718020f04040e0516c702030000169f021902042a3005021503210701010401021005169b6e00054901e9020e2e020c0a021206290b0d080c0515e7020f6917010b0d0312010101010c0515e52300056801d90201000015d1020b0b030a080204170115331a080d0101100515cf1c00051b01c3020b0c0d2202161901110718040d010403100515c10203000015ad0213010203191503180414171613090e0515ab0208033310085c0e0903020b2e060a0e0515a902050000159102040103011713010702086a16060f09180a06080114050200001583020a0b031811071811070a08040217010a05070201140515810206300810110202140619090706010101100514ff0205000014fb0201000014e7021901022f010a2102030f071903070d03100502000014c1020e030119190a066717022d0309010807100514bd0203000014a1021b030414040e17061910070102170e05149f020301e600450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block72 (.cons rankEight1155Head1277component_07Block68 (.cons rankEight1155Head1277component_07Block64 (.nil))))
      19 1738 0x1f0401171603180e050230021502010210000603ac010107008104000503a3010601e001198acc9089eb0f86add6b98d0adffc86f1f712000c01ce0103cad482a5fd06000601c801029398e7e3cb06000601c2017d8ba3c4c505000501bd013aaff6fded05001901b8010503aa014f01b3012901001b01b30119af010cdb024b9fe4b09dc10aaf27cf098606ebcef8dfe305828f9ce8af02a3efd2f5a101af8fe4f9c75bddcda19929d98bec971982a0dac108abb5c8eb07c5b8bc9507a5a4afd902c1e8948702b78c8ff301c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd05d480a502c0fd956aff8767b6f35dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6ddf33eb1df7210aaf019a00190296010cd7010300001403011305161504010e210a040702031017000706d10117f5020004000602800119dcedc2df950fb7dba885f30b839cd3bb89078286ccb19d18000601e80103d6b49be98306000601e201029a9faaa5b506000601dc010180a5c1e2bb06000501d6013befafe19305001901d1010509d3010a01cc010509d3010501c70101bfb89dbb05000609d3018dba8cfd0188df82e1090005038a015a8288a15782a4d508003901aa012f0ad103001a038201f4010bfb024d96c8c89dbf0ad127f109860592c98dacd102abaceee5df01b3ce8fa3b95e8ab8e1e72ae1eba0e919d4a6e0bf08c6e2a09507de96daeb07bd9993a702ca87c8f902bf88b18d01c684c5af5a8288a14281c1e51e80d88b1280b4ed098eef8f04a4d5dd02b4f18f6dddf966fb851ffdd11f85a913989708dcb906b2dd02f49301dfa571c335951df71f0ad10190001a038301fa0104000017d7020009000601da0119ebafd39bb30fc0b698aa850b89b8ff8bdf078681adfbeb18000601c20103d8bdd583f506000601bc01029bbecccf9306000601b6010180edf4a3fd06000501b0013c919490e505006601ab01270ad703001a03a801d6010bf3024dc28ef9d2990ad727f709860595bcddb8d702acd5e4d3f901b4b3bcb2af5ebfc49ab12af9fc8bff19e2e4879908cbcc82b307e2c5bacd07c1b5a4f102cbc1e8ef02c0bcb6fb01c6f4a5a950000601fd01a6e1e31e91cfad128ac99b099481c904a78bab02bfd1f16e9bef6ac5fb208fd71f85a913a3810cee9106b6ab02f5e501e0a371c335b31df71f0ad73b001a03a801eb0104000013111c07190f041d180c010105060e000000041c157b16020e1f010d0a040c24000a09b5010601da0119f9f1e3d7d10fc99188ce970b8fd5aadcb50789fc8fc6b918000601c20103dac78e9ee706000601bc01029cddeef8f106000601b6010181b6a6e5bf06000501b0013cb2f8c0b705006601ab01270add03001a03a101b9010be7024dedd5ab86f30add27fd09860598b0adc4dd02adfedac29301b598e9c1a55ef4cfd2fb2b928cf79519f1a1adf308d0b5e4d107e6f49aaf07c5d1b6bb02ccfc88e502c1f0bce901c7e485a350000601f601cc81e11ea2c6cf1294ddc90999948304a9c0f902c185bb6ed9e56b81e920a1dd1f85a913adeb0cee9106b9f902f7b701e1a171c335d11df71f0add3b001a039b01dc010300001795020009000601f8011a8d9fa4a7f90fd4dfc8feaf0b97fb8fc7fd078f9fe6ffa1059c9fedd4e503dda98597ff24000601d401029eb29cdb9906000601ce01018296ea929706000501c8013cdffeaacf05001901c30107a1889e8f05000a01be0102b5d88a8505000601b901c2a0a99701b9e88683018fc49681018ae09db513003e01a5012d01001b01a5011794010bcb024ea7ddecf7eb0ae52885098602afdff7d58b01b69ffaffed5fbbb49eb32bb2a3b0dd1a84c8b6eb08d6edbcf907ecdd9a8707cba1cdf302cef4b3ad02c3e0c4d101c8f9859b4b000501f40142fdd7891eb990a712a2a3b109a081fb04acdde102c2f4f36facad6bd1d120b9e51f85a913bca30cee9106bee102f9cf01e2c971c335f91efb1e0ae53c001a039301ca01040000060404312d03301d12300130120b0d0204011218000902fe0116c5020004000601da011ab8e5d5dcd30feef099eae50baad092b9ff079b908bdf8b05a4faddf8f703e3c5b0e8d502b3dad99fd902a29083d8b330000601aa010183f081d6dd06000501a4013dc5abb9c5050066019f012701001b019f0116c4010ba7024faab18195f90af72897098601b8d082accf60dad6c8912bfad5f29f1ab080aaf908e5aae3d307f9e9b9ad07d7f682d102d3a3938f02c7fcd69b01cbc8a5890184dccdb943edb7831eebf68d12c0e0bb09afb9a904b3fecb02c78fd170e68f6d859b20eff71f85a913dce10cee9106c9cb02fec501e5c371c336d31efb1d0af70aa909fd0983038101e701a5694d372321150f0b07050301130ba2010401a3001f0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2341 0xdd92af7098613ecf4e6b8e50982faf4b18b06cefca292f70380fea6e5d901e6fefdd6cf78ffbbde9136ffe0fc9f20ffedb0f90afff9e5d309f9b8b7ad09d0f28fdf03a8bdbd8f039afbaff54d000501b20173e29ca704001a01b201908f66e78b2998d908000701b2019e8102001101b201d901001a01b201f901000605f501df2afd098613f5cdfed5f30986f4f3e19d06d1efaa9cd10382a6fbf5df01e7e49793b979b4bcf1e73797ed90e9218ea7f0bf0b84e2d09509fde6aaeb09d58ea1a903a9f7b8f9039cafb5e34b000501b9017494f8a104001901b9018dcdf966e78b29aadf09000701b901a2f702001101b901df01001a01b901f1010103000701b901db02000df12b8f0986148fd9c7ad9d0992e2f1f1d306dac8c2b9df0386a0fba5f101ea93e3c9f77ad3c0ace937e091cec721b9d7af910b939d8fdb0a8af085a509e1e2d68703aea5acb703a0cbc7ad4f000601b301ad8c8f03001a01b30187b766e78b29e0f108000701b301b1d902000f01b301210df103001a01b301da0100080cb1010fd302000df72b9509860996dcf1a1e506ddbbcac3b90387c9d0b5f701eaf8fd86e17b88c1c0bf37f89de39121c891eed70b9885fa9d0a8f9df8e309e5fee7d103afdfa8a103a1ffcd9b4a000501d70175dfe88904001a01d701c5a166e78b29f2f708000701d701b6cf02001101d701f701001a01d701d20102000004241e0102020712130716010c00000005060101010419110710019215040517021027000a10f2010dfb2b9909860999ae9bc1f106dfb2fac9f50388ba8995fb01ebbcb8d9fd7babecf8a33888a5f0ed21d1e3c3db0b9ba196c90a9291f0b709e8e6f3ad03b0dba5bd03a2f7d18f01b9c484ed7681d0853dec81cf53000501ac01eef4e703000d01ac018feebd66e78b29fefb09000701ac01b9f302001101ac01fb01001a01ac01cd01000506d9010dfd2b9b0986099ad6f0d1f706e0aed2cd930388f2a5c5fd01ebde96c3cb7bbdc2d4953890a9f7db21d6ccae9d0b9ceee4df0a93cbeca109ea9af99b03b199a48b03a3b3d38901b9d3fd977692c4833df1a9dd53000501af01f0aea503000e01af01838b66e78b2a84fd08000701af01bbc502001001af010dfd02001a01af01cb010100000fbd02000e892ba7098609a2caefb29b06e694e2e0c7038bc3cfe68901eda8c9bd9f7ca7c4fbc138c0c2a0ef21f3c1ada90ba6c0b9e30a9ca7d39d09f2d39caf03b48d9bdf03a69bdee501baf3b0bb76f7fbf73ea6bae91c8e988110feed9164000d01af0190fedf66e78b2aa98909000701af01c5b102001101af018901001a01af01bc01000501af01b102000e932bb1098609a9969982b906eaff9af0dd038ddcddd69301eed19ecda57cfff1c6fb38e8d6c395228bcdc1f30baec4c0d10aa3c9beaf09f9d7b9d503b6c394e503a8c7e8c701bbf89b9977ccbfed3ed2deb356000501a9018af6eb03000d01a90191e5e566e78b2ac79309000701a901cdcb02000f01a901200e9303001a01a901b0010200000fa302000e9f2bbd098606f0e5ab84910390ae87f69f01f09bd1c6f97de9f3eea73998eeeca922a8c2c0ff0bb89695d50aaca5a5ab0a828fdce903b9b78cb903abaff4a301bd97cebd78b1f7e13f87efbf56000501a60199b5d703000d01a60192e1b966e78b2aeb9f09000701a601d7b702001101a6019f01001a01a601a20100050a8c010ea72bc5098606f4d48b918903928ef9b6a701f1a2c8edb17eb0caddef39b8ff87e122bbe5eb870bbecccead0ab28d94d30a87dff4a103bbaf86f103ad9ffc8b01be81f0d578f5c7d93faba5c74d000501a601a38a9f03000d01a60193b3f166e78b2b83a709000501a601b10bddff0699bb07000501a601b301000801a601a701001a01a6019901010000000eb72bd5098606fcb1cbaaf90395d0dcb6b701f3b0b7baa17fbdf8bcff39f99fbed122e2acbf970bcbb9bfdd0abddcf3a30a9380a39103bf9efbe103b1808bdb01bfd6b58579fce7c93deddd8d53000501a801b6b3af03000d01a80194d8e166e78b2bb3b71effa712ccf30beb8f0699d102e8d501d8b91b000601a8011f0eb703001901a8010f87010104000701a801f902000ec52be309860398daa386c501f59cc89dc30180b9d0c09d3ab1bbeed323848aa8e50bd6d8e2f70ac7f2d6890a9ceccc9303c2d0f28303b4a499b101c190b0ef7af393bb3ea9df874b000501a801c7a7ad03000d01a80195e98366e78b2bddc51effa712def90bf6cd069fd315000501a8018b01000801a801c501001a01a801f801000902c601f302000ecb2be90986039a82f896cb01f681e1daad0180eed1d3f33ac9c8839d2392c4e8ab0bdbc1cdb90acca0c9c70aa188dddd03c48aeded03b5d89f9f01c1e08ac17ba5efb53ec3bba94b0005019e01cec6e303000e019e01a6ed66e78b2befcb1effa712e6d70bfbc306a29d02e8d501dae51a0006019e011e0ecb03001a019e01f201000502c001ef02000ecf2bed098601f6c59dadc9018191fd8bd73ad9d090f9239c96bdaf0bdedce9e50acf94c19b0aa3f0e9b903c586eb8903b6d0a39301c2959bcd7bc7d7b13ed4ce9545000501a201d3b18703000e01a201d08966e78b2bfbcf1effa712ebeb0bfee706a3f914000501a201a101000801a201cf01001a01a201ee01020000010700810eed02000ed12bef098601f6e6fb97970181a3d2e7c93ae1d497e723a0ffa7f10be0aab7fb0ad0cebd850aa5a4efa703c5c4e9d703b78ca58d01c2afe4937bd8cbaf3edd97cb4f0005019801d5e69903000d01980196e4d766e78b2c81d11effa712eeb50c80b906a4e7150005019801bf0100060198011d0ed103001a019801ec010005019801e902000ed52bf309860181c6fe9fad3af1dca5c323aad0fcf50be3c5d4a70ad3c2b4d90aa88cfb8303c6c0e6f303b884a98101c2e4f59f7bfab3ab3eeeaab73f0005019801dad0bd03000e0198018df366e78b2c8dd51effa712f3c90c83dd06a6c302e8d501dbfb1a0008019801d501001a019801e8010200000ee702000ed72bf509860181d8d3fb9f3af9e0acb123afb9e7b70be593a2bd0ad4fcb0c30aa9c180f103c6fee5c103b8c0aafb01c2ffbde57c8ba7a93ef6f3ed1c8e988111dd85cf08eaedf9048283b702b4b5a10197a2c166e78b2c93d71effa712f6930c85af06a7b102e8d501dc9971ad33c31ef51c0ed70aa709fd0983038101e701a5694d372321150f0b07050301130ee60102019b003f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block74 (.nil))
      24 2113 0xcf92a9709861fa2f8a4d6b312e1e1e2e78508c3dafeaeeb06a0cba0f7d702ebf3d4e4f901daabe689af72afa9a3b133fe9eb2ff1f98c5b8990ab2ecbdb309b3d9ffcd098daff6bf03919dffef0384bad29501f0dee6a958000a01e101a89edf03000901e1019afeab03000601e101b2ef74e7eb26f7f91effa717aeaf0e000701e101ab9902000b01e101f901001a01e1018d010100001b0403020927121a023204150c0000001d010519182303040118290b01010e24000a0ad9010cff2a9d09861fb1b7cd86f512eabafb849308c7d4fddefd06a3bea981b102ed9ca9f4ff01db90ffc69972e4aab7873496aac7c91fa6fff7df0ab7d5a7f509b887f38b0991cc88890392d7fbd90385eed88301f1ceb0cf57000a01bc01b8cde903000901bc019db3bd03000501bc0185f0d9759dfd2789ff1effa717b9990f000701bc01acdf02000a01bc010cff02001901bc011183020005069201fd02000d832aa109861fbb8cbda7a112f0a18b97c708caa6a7ff8906a5b5d987ed02ee8ce2d58301dbd4bb99b57387d5eeeb34a6b2d5a51fb0d1cce30abaf0c4a109bafbeadf0994b493e50393d3f8f50386e6dbf701f298e2935a000a01bc01c3c2c503000a01bc0181c902000601bc0199f575c2892796831effa717c0b50e000701bc01ade302000b01bc018301001a01bc01fc010005068c01f902000d852aa309861fbff6f5b7b712f39493a1a108cbcefd8f8f06a6b1b18b8b02eec4ff858501dbf69983837399abcadd34aeb6dc931fb5bab7a50abcbe92b709bcb5e6c90995e899d3039491f7c30387a2ddf101f2bdfaf55a000901e70123c8fcf304000901e7019fe8cf03000501e70186aec375d48f279c851effa717c4830f000701e701aea502000901e701220d8503001a01e701f80102000021030414180a0e0c030401041815030309030406140000000502020109074d010217250408010e2c000705f801010700810000000d9d2abb09861395f8f495d908dbb6facfd706b1fdd1b1f302f3e7d3c59d01df8afef6ab74edb099b5358ee7aebb1fefa4b5bd0acfe1bcbf09cdedb4c109a6d8dffb0399f9e6eb038cf2f5a901f5fca48d58000a01b3018ab99b03000901b301a9bd9703000601b301a5eb77acd727e49d1effa717efab0e000701b301b4bd02000b01b3019d01001a01b301d101010000000da12abf0986139bdf84a98d08de88a4efe306b3f581b8af02f4d88ca5a101dfcebac9c77590dbd199359eefbc971ff8f68ac10ad2fcd8eb09d0e1ac9509a9c0ebd7039af5e487038deaf99d01f6c6d5d157000a01b60195adf703000a01b6018ba302000601b601cf8777d0e327f0a11effa717f6c70e000701b601b5c102000b01b601a101001a01b601cb01000504bd01c902000da32ac10986139ed28cb2e708dfb0f9ffe906b4f0d9bbcd02f590a8d5a301dff098b39575a2b1ad8b35a6f3c3851ffddef5830ad4caa78109d29ba7ff09aaf4f1c5039bb3e2d5038ea6fb9701f6ebeeb30184c2f1973dec81cf249ae8a561000801b50105abf2a904000501b50188e3d577e2e927f6a31effa717fa950f000701b201b68302000b069b01a301001a01b201c801000507d001b902000dad2acb098613ad91b4e3a908e5fca3d08706b9db91cbe302f7a9b6c5ad01e198edc39b75faddf8c535cf87e5ab2095eb89cd0adcceadef09d9bd939109b1f98eeb039de9dbdb0390d384f901f0b1e9af70eea4d358000501d501abd89903001101d50189cadb5a82f72894ad188c9b0c000701d501b8cd02000b01d501ad01001a01d501b8010200001301054c0c0302031602180e06050e000000420405110127070305010a22000b039101b92ad7098613bec3e59dc508edf0a2b0ab06bfc1a1df9702f9fae0e5b901e2e3a0bcef76e4e09ff135ffa08ebf20b2e088d90ae6a082f309e298fa8d09bab1b1ff03a0ddd3af0393bb90d501f289f0b371d3dcc754000501b201cac6f503001201b201c6af5a82f728b8b918a1ef0b000701b201bbd902000b01b201b901001a01b201a7010005039401a502000dbb2ad9098613c1b6eda79f08ef98f7c0b106c0bcf9e2b502fab2fd95bb01e384fea6bd76f6b5fbe33687a495ad20b7c8f39b0ae7edd18909e3d2f5f709bbe5b7ed03a19bd1fd0393f792cf01f2adf1c971e4d0c558000501df01cfd9af03001101df018adafd5a82f728bebb18a5bd0cee910699bb03bc9b15000901e201200dbb03001a01e201a401020000120501181813050c030504101b0815011000000005150817010e0a1502010c0c110601110503122c000a04a3010dc52ae3098613cff695d7e108f5e4a190cf06c5a7b1f2cb02fccc8b85c501e4add3b6c377cee2c79d36afb8b7d320cfd587e50aeff1d7f709eaf4e18909c2e9d59303a3d1cb830396a39cb101f3e1f7b772b994bb3dec81cf22e9b5d15d001101b5018bc28366e78b28dcc509000701b5018dcd02001101b501c501001a01b5019501010000108b02000dcd2aeb098613dbc2b5fec908fb86f5d0e706c99691ffc302feacfcc5cd01e5b4cadcfb7895b9b6e536cfc8d38b20e2f8b1ed0af6a890cf09f0dcd0b109c8b9eccb03a5c9c5bb039893a49955000501b50172fce4b304001a01b50194bb66e78b28f4cd08000701b501949502001101b501cd01001a01b5018a01020000108302000dd32af1098613e49bce9bd708ff80f580f906cc899a899d02ffd5d1d5d301e699e499e578cabacabb36e7d4e7d520f1b2f1b30afb90fb9109f58ac3ef09ccd5fe9503a783c1a50399c7aa8701b9c484ed73afc0ad3dec81cf1c8e988110eef4e708eaedf9048283b702b4b5a1018cd2a566e78b2986d31effa712ccb10b998b0699bb02e8d501d8b371ad33c31ef5210dd30aa709fd0983038101e701a5694d372321150f0b07050301131082010201b8002d0101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block75 (.nil))
      30 2486 0xc9129af09861da7d9be8dbb11cb82beeebd07ff98b3ecb305eeabbfcfbf02d58891a49101ccd1d795d76b98bff98930dccbcea71d9dfa95b109dfa8dcbb08e893d8c508c49dc5e702f886c89702ec89eccd01e1d0dec166c7cdef5c000501cb0197efa503000901cb01f18ff303000501cb0183976dbdb324bf911effa715f2d70e000701cb01a8d302000601cb01d51ef5220c9106001a01cb01e101010000082a120c29012d0318010a10000b0692019729b509861db698e6bdfd11d3dbd78bcb088392b39cc505f19ec7d99902d6b0e6b49701cdb6f0d2c16bcdc18cdf30f4d7e2f11dacb4d4f709e491c6fd08ecc1cc8308c8b9d7b102f9c0c48102edbdf2bb01e2c0a8e766faa9e95a000501bb01a8e3a303000901bb01f3c58502b4b5a17dc1816df3c524d1971effa715fdc116000701bb01aaa502000501bb013cf31ef5220c9707001a01bb01d301000a07cc019f29bd09861dc9c2c6fed511dfa7f7b2b30888b587dcdd05f58da7e69102d891d7f49f01cebde7f8f96c9497fca73194e7fea91dbfd7feff09eac7ffd508f2a9bbab08ce89eee902fbb8beb902efadfaa301e3d58bef67bdf9e15a000501ba01bfa8cb03000901ba01f6e19d03000501ba0193b96ebbdd24e99f1effa7168bf90e000701ba01acbd02000601ba019b1ef5220c9f06001a01ba01c10101000012b902000ca329c109861dd397b79f8111e58e87c5e7088b86b1fce905f784d7eccd02d98290d4a301cf81a3cc956cb7c3b48b31a4f08c851dc9a9d48309ede39c8108f59db2ff08d0f1fac502fcb4bbd502f0a5fe9701e49fbdb367dfe1dd64000501ba01cacb9f03000901ba01f8afa902b4b5a17ebcd56edfe924f5a31effa716939516000701ba01adc902000601ba01af1ef5220ca306001a01ba01b80102000012a702000cab29c909861de6c197dfd911f0daa7eccf0890a986bd8105faf3b7f9c502dae38294ab01d0889af2cd6cfe9aa3d331c580a7bd1ddcccfe8b09f499d4d908fb85a2a708d6c291fd02feacb68d02f29685ff01e5b4a0bb68a3b1d564000501e401e190c703000901e401fbcbc103000501e4018f8d6fa881258dab1effa716a1cd0e000701e401afe102000601e401d71ef5220cab06001a01e401a601020000060f02191701171004052709030f0601100000001302020316160302030f24261c010e28000a0ecf010caf29cd09861df09688808511f6c0b880830892fab0dd8d05fceae8808102dbd3baf4af01d0cbd6c5e96da1c5dbb731d588b5991de69ed38f09f7b4f18508fdf999fb08d9aa9dd902ffa8b3a902f38e89f301e5fed1ff57000901b80122ecb39b04000801b80104fd99cd02b4b5a17fb8a96fcc8d2599af1effa716a8e917000701b901b0ed02000501b9013deb1ef5220caf07001901b901129d02000602f601bd29db09861e91ff90f19f128ae5f0c3f9089c9784cdb70683ccd096d302dedd81c4bd01d2b7e7a98b6e9d9dded5328da4e59b1e87fcbcdd0a82d4949f09888efce108e396c6db0382daa9cb02f6b297c901e882ffad56000a01bd0193ecc103000901bd0182eaf703000601bd01c8cb70cab725c3bd1effa716c28b0e000701bd01b4d702000601bd01b11ef5220cbd06001a01bd01ff01000a02f601c129df09861e9bd48191cb1290cc80d7ad089ee8aeedc30685c4809d8f02dfcdbaa4c101d2fba2fca76ec0c996b9329dacf2f71e91ce91e10a85efb0cb098b82f4b508e5fed2b70383d6a6e702f7aa9bbd01e8cdb0f156000a01b9019f8f9503000901b90184b98303000501b90180f1e770eec325cfc11effa716c9a70f000701b901b5e302000601b901c51ef5220cc106001a01b901f701000604b301c729e509861eaa93a9c28d1299a598f4bb08a2e2ae9dd50688b788a6e902e0f68fb4c701d3e0bcb9916ef5caaa8f32b5b987c11ea088d1a70a8ad89b8d098fb0e7f308ea9ae481038590a2d102f8dea1ab01e9bcfb9756000a01bd01b0839303000901bd0186ee9503000601bd01afd171a4d525e1c71effa716d4910e000801bd01b501000601bd01e31ef5220cc706001a01bd01eb01000a01bd01c929e709861eaefde1d2a3129c98a0fe9508a48b83addb0689b2e0aa8702e1aeabe4c901d4829aa2df6f87a0868132bdbd8eaf1ea4f1bbe90a8ca5e9a30990eae3dd08ebcee9ef0385cea19f02f99aa3a501e9e293f956000a01bd01b5d4bd03000901bd0187d59b03000601bd01c49f71b6db25e7c91effa716d7df0e000701bd01b7fb02000501bd013eed1ef5220cc907001a01bd01e70101000001070081000ccd29eb09861eb8d2d1f2cf12a1feb191c908a6dcadcde7068baa90b0c302e29ee4c4cd01d4c5d5f5fb6faacbbde532cdc59c8b1eaec390ed0a8fc185cf0993dedbb108eeb6f5cb0386ca9ebb02fa92a79901eaacc5bd61000a01b901c0f79103000901b90189a3a703000501b90181edbb71dae725f3cd1effa716defb0f000701b901b98702000601b901811ef5220ccd06001a01b901df01000601b901d329f109861ec791faa39112aad7c9aed708aad6acfdf9068e9d98ba9d02e3c7b9d4d301d5aaefb2e56fdfccd1bb32e5d1b0d51ebcfdd0b30a94a9f09109988cceef08f2d387950388849aa502fbc6ad8701eb9c8fe356000a01b901d1eb8f03000901b9018bd8b903000601b901aba57290f92685d31effa716e9e50e000701b901bad902000601b9019f1ef5220cd306001a01b901d301000504ae010cd529f309861ecbfcb2b3a712adcad1b8b108abff828dff068f98f0bdbb02e3ffd684d501d5cccd9cb36ff1a2adad32edd5b7c31ec1e6baf50a95f7bea70999c6cad908f4878d830388c298f302fc82af8101ebc1a8c557000a01bc01d7bcb903000901bc018cbfbf03000601bc01bff372a2ff268bd51effa716edb30e000701bc01bb9f02000601bc01a91ef5220cd506001a01bc01cf0101000011c502000cdb29f909861edabbdae3e912b6a3e9d5bf08aff981be9106928bf8c79502e5a8ab94db01d6b1e6d99d70a6a3c1833385e1cc8d1ed0a0fabb0a9ae0a8e9099df4be9708f8a39ecd0389fc94dd02fdb6b4ef01ecb0f2eb60000901b90123e8b0b704000901b9018ef4d103000501b90182fddd72d991269ddb1effa716f89d0f000701b901bcf102000501b9013fc71ef5220cdb07001a01b901c401020000000ce52a8309861ef2cff3b4d712c4e392868108b6c4ab8eaf0696f6b0d7ab02e7c1b984e501d7dabbe9a370fed08cbd33adf5eeb31ee8ad8f850aa2e4afd709a596a9a908ffa7bbf3038cb28de302ffe2bed101edeaeed50184c2f1973dec81cf2484c78910eef4e708eaedf90592f7ef02b4b5a10183e4e373b3af26bbe51effa7178aa30cee910699bb03a68501d8b371ad33c31ef5220ce50aa709fd0983038101e701a5694d372321150f0b070503011311b1010101bc003b0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block76 (.nil))
      27 2200 0x14c502000bbf28dd09861be1cdc0f6b510d494f3e0d30bf2fcd2d7a907c99591dabd05c6dca6caf102c38785f3bf01c1ead0abd965c485c1c72e93a5b5891bd8b0869f099dbad7b508accb83cb088ac7d5c902e499819902d8ed9cc301d5dbe78f6192bac165000501c001b0e8eb03000901c001d08efd02b4b5a176b69967d9bd22c8bf1effa714ded909b6d70699bb03929d1f000601c001bb1ef5230bbf06001a01c001c401000504ee01a502000bc928e709861bf9e1d9c7a310e2d49c91950bfda9efc38f07cfe0bbaadb05cbc6dedb8702c5a093e3c901c393a5bbdf669cb28d812ebbb9d7af1bf0bc9ae909a5bedea308b3eceedd0891cbf2ef02e6cefa9f02db99a6a501d795e2f961e6feb764000501da01ccffbd03000a01da01929b02000501da019d9f68b3db22e6c91effa714f0df0e000701da0194fb02000601da01ed1ef5230bc906001a01da01a4010200000305051346022d03020f040102010e14000501d801010700810000149f02000bcb28e909861bfecc91d7b910e5c7a49aef0bffb2f5a5bd07d18990bae105ccc2b6dea502c5d8b093cb01c3b583a5ad66ae87e8f32ec3bdde9d1bf5a585ab09a78cacb908b5a6eac70892fff8dd02e78cf8ed02dbd5a89f01d7bafbdb61f7f2b56b000501d401d2d0e703000901d401d4f9a103000501d401b1ed68c5e122eccb1effa714f4ad0e000701d40195c102000501d40139f71ef5230bcb07001a01d4019e010200000a0f1e100c230201320c09020c12000704e801149302000bcf28ed09861c88a181f7e510ebadb4aea30c83c580ea9907d3dabadaed05ceb9e6e4e102c6c8e8f3cf01c3f8bef8c966d1b3a0d72ed3c5ebf91bfef6daaf09aaa7c8e508b89ae29b0895e884b902e888f68902dccdac9301d885ad9f6299dab165000501c001ddf3bb03000901c001d6c7ad03000501c001db8968e9ed22f8cf1effa714fbc90e000701c00196cd02000601c0018b1ef5230bcf06001a01c0019201000501c0018d02000bd128ef09861c8d8bba87fb10eea0bcb7fd0c85ce86ccc707d5838feaf305cfb5bee7ff02c78185a3d101c49a9ce29766e388fcc92edbc9f2e71c83dfc4f109abf596fb08b9d4de8508979c8aa702e8c6f4d702dd89ae8d01d8aac68162aaceaf64000501c001e3c4e503000901c001d7aeb302b4b5a177efd768fbf322fed11effa714ff9716000701c001979302000601c001951ef5230bd106001a01c0018c01020000148102000bd528f309861c96e0aaa8a710f486cccbb10c89e09291a307d7d4ba8aff05d1aceeeebb02c7f1be83d501c4ddd8b5b36786b4b4ad2eebd280c31c8db199f509af90b3a708bcc8d5d9089a84968302e9c2f1f302de81b28101d8f4f7c562ccb6ab6a000501e701eee7b903000901e701d8fcbf03000501e70198f3699fff238ad51effa71586b30e000701e701989f02000601e701a91ef5230bd506001901e701148001020000021a0f061b170607092807050c0000001a0a182d110404010f0109180e0109011027000b03a001db28f909861ca59fd2d8e910fcdfe4e8bf0c8ffba3b8ad07dbceb9bb9105d49ff6f89502c99a9393db01c5c2f1f29d67bbb5c8832f83de958d1c9bebd9bb09b3f99de908c0f6c997089ea0a7cd02eafceddd02dfb5b7ef01d9e4c1eb62ff92a53dec81cf20ffdbb768000901bd01dbb1d102b4b5a178d6dd69d691239cdb1effa715919d16000701bd0199f102000501bd013ac71ef5230bdb07001a01bd01ef01000507fb010be7298509861cc29ea3b9ed118e9295a2db0c9cb1c686c107e3c2b89bb505da86878bc902cbebbdb3e701c78da4ebf168a5b7efaf2fb3f6bea11cb8e0d8c709bdcaf2ed08c9d2b09308a6d8cae102edf0e5b102e29dc3cb01dbc3d6b763e4ca9961000501e301a1c3b303000901e301e09bf502b4b5a179d2b16ac2b523c0e71effa715a6f116000701e3019d9502000601e301831ef5230be706001a01e301cd010100000b031206182b0419060d08090b020e000000090c09170b3d122b0c010a22000a04e1010bf3299109861cdf9cf49af1119fc4c5dcf70ca8e7e8d4d507ebb6b6fbd905dfec979efd02cebce7d3f301c8d7d7e5c5698fba96db2fe48ee7b51cd5d5d7d309c79cc7f108d2ae978f08af90edf502f0e4dd8502e585cfa701dda2eb8364ca828d61000501ba01c3abaf03000901ba01e5869902b4b5a17ace856baed923e4f31effa715bcc516000701ba01a0b902000601ba01bf1ef5230bf306001a01ba01ad01010000139902000bfb299909861cf2c6d4dbc911ab90e683df07f0d98bbbf105e3daf7abf502d09dd993fb01c9decf8bfd69d69186a330849f82ed1ce8f981db09cdd380c908d89686b708b4e185ad02f2dcd7bd02e6f5d78f01deb7ce8b658dd28564000501ba01d9f0d703000901ba01e8a2b102b4b5a17ba0bd6bf6f123fcfb1effa715cafd16000701ba01a2d102000501ba013be71ef5220bfb07001901ba0113980102000012fb02000c8729a509861d8fc5a5bccd11bcc396bdfb07f8cd8a9c9505e9c187bfa902d2ef83b48701cba98285d16ac093adcf30b4b7ac811d85ee80e709d7a4d5cd08e0f1edb308bd99a8c102f5d0cf9102e9dde2eb01e096e2d765f389f93dec81cf21fbd8d36d000901e701ed8cd503000501e7019c916ce39524a1871effa715e0d10e000701e701a5f502000601e701a31ef5220c8706001a01e701fa0102000010111b1206230a0201260a0303060b0210000000081a0512011813010301150614010f070201122c000a01be010c8d29ab09861d9e84cded8f11c59caedb8907fcc789cca705ecb48fc98302d497d8c48d01cc8e9bc2bb6af594c1a530ccc3c0cb1d94a8c0ad09dc8dc08f08e59fe0f108c1b5ba8b02f78acafb02eb91e8d901e186acfd66a5e5f33dec81cf228cccd110eef4e708eaedf904efc1e702b4b5a17cd9fb6d99a724b38d1effa715ebbb0cee910699bb03a7c701d8b371ad3cc11ef5220c8d0aa709fd0983038101e701a5694d372321150f0b070503011312eb010101b4002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block77 (.nil))
      25 2659 0x179f02000400060289011a8897e39ed70fd1db88ac810b95e5cf8d93078def9b88af18000601f10103dcccc584b106000601eb01029dfadccfb706000601e5010181fdcd819906000501df013cd49bb3e105001901da010503cc010a01d5010503cc010601d001c2a0a99704000603cc018fa8adcf018ae09db509003e01bc012d01001b01bc01179e0104050110011f01030204020202011508100412054e98c7a9dc850ae528830986059b9eadb9ab02afa58982e501b5fcd29ba35fa8f49abd2ba9ef80b319ffc2cd8508d59699d707eb9abfa907cba1cdf302ceb3bfe302c3e0c4d101c8d28cd562000605be01f0d9c71eb39d89129ede9f09a081fb04abf1ef02c2f4f36f96e36bd1d120b9e51effa713bca30cee9106bee102f9cf01e2c971ad35f91ef51f0ae53b001a03c801cf01000503c80119130204010a0c150203180f090c0d0f000a12a10116cf02000400060291011ab3d5dcb09d0febe6d183ab0ba8b78382b10799dd9998e505a3f7c5d6b903e2e7d6abbb02b39f88b2f702a1d7e780bd30000601e1010183d6babab306000501db013db9b4f0cb05001901d6010503ae010a01d1010503ae010601cc01c4e4b3dd04000603ae019197bac5018cc7dbe709003e01b8012d0af703001a03ae01ce01010203010302010110100d03380b0105050101100f01030607011a054f9b819590d70af72895098601b8ac9ed1e160c7f7d5bf2bf293be911aaaf28bd708e3d0d99d07f8a499e307d7f682d102d2e1b3a102c7fcd69b01cba0ebc75d0006089101e0a3ed1ee5f98312bd95b509afb9a904b391a502c78fd170d0a16d859b20eff71effa713dce10cee9106c9cb02fec501e5c371ad36d31ef51d0af73b001a038a01a70104000016a5020009000601f8011acbe9f5818b0ffaa5f9b3ed0bb2e49fee9707a0a8c2e98305a8e1fde6cf03e6a1b5a4dd02b5b896a38102a3e0ece2eb01b9d4f3e1e70184cef7a1a561a0a4a0f93df1d1a0cd46001901b201079fd498a105000a01ad0102b59c888b05000601a801c698b9cb01b9c484ed01929ca5a3018dc8a99113003e0194012d01001b01940116a4010b93024fe3bddf83a10b81289f09862c9aa7e0b71ac2fea0a108ebd4e08b07ffc684f507defa9ff702d597aca702caa8dffd01ccdae7b13a000601ef018893991f828fd512829cc10b000501ef01b794c302b4b5a171b7a766e78b218e811effa713eee70983e90699bb0381a31f000601ef01851ef51b0b8106001901ef010b92010400001302040e0a181814040e080218030b0601010201141b00070bb30115ed02000b8f28ad09861aedd2fdf2a5108ecbb1f7e30bc1a3c89ed907a9c596d9ad05afc3e5fda103eb8bedb4f302b8c1dcf38f02a6d3f4ecc501bbc184c5890185f7ccb1ab629bfca4972cd2c490b91ae4dc89ef08f6f483a50889dbe7db07e8e6c8f902d8c9a2c902cdccedd301cedf94df73000601ca01dc95f71fa9c8fb129991cf0b000501ca01bce5ed03000501ca01c7c966e78b21b88f1effa7148889098fa70699bb03858d17000601ca01cb1ef5260b8f06001a01ca01ec01020000000b9328b109861af7a7ee92d11094b1c28b970bc5b5d3e3b507ac96c0f9b905b1bb9683dd03ecbcc6cbe702b9b295d39302a7bdf793f101bc84c098a562bfa7dbfb2ce2cc9e951aeeaddef308fa8f9fd1088ccfdfaf07ebced4d502d9c59fe502cec4f1c701cfa9c6a36f000501ce0142f496db1fb4ebcf129fd7d30c000501ce01beb3f902b4b5a172f0e566e78b21c4931effa7148fa50992cb19000501ce019901000601ce01df1ef5250b9306001a01ce01dd010103000604e001000b9528b309861afc92a6a2e71097a4ca94f10bc7bed9c5e307adbf9689bf05b2b6ee86fb03ed94f397a102b9eab2839502a7f2f8a7c701bca69e81f362d0fdb7ed2cead0a5831af396c9b508fbdcede7088e89db9907ed82dac302da839eb302cf80f3c101cfcedf850184c2f1974380978d1fbabcf912a2fad57b000501cc01bf9aff03000501cc0185b366e78b21ca951effa71492f309949d0699bb0386df17000601cc01e91ef5250b9506001a01cc01d50101000015c702000b9928b709861b85e796c393109d8adaa8a50bcbd0e58abf07b090c0a9cb05b4ae9e8db703eec5ccae9502badaeae39902a8dcfacef301bce9d9d58f62f4a8efd12cfad8b2df1afce89eb908fef88a930890fdd2ed07efeae69f02daff9bcf02cff8f7b501d09990c95ed19ee776000501c601c5dfcd03000901c601c0e98b03000501c601aecf66e78b21d6991effa7149a8f0997c10699bb0387eb17000501c60137fd1ef5250b9907001a01c601c6010005039001b102000b9f28bd09861b94a6bef3d510a5e3f2c5b30bd1ebf6b1c907b48abfd9dd05b7a1a6979103f0ced290c302bc83bff39f01bdcef391f963a9aa83a72d92e4c7a91b8ba2ddff0983e0f4d50895abc6ab07f486f7e902dcb997b902d1acfda301d188daef5f83fae16a000501ca01d6d3cb03000901ca01c39e9d02b4b5a173ecb966e78b21e89f1effa714a4f9099cb70699bb0389bd1f000601ca019b1ef5240b9f06001a01ca01b00102000001070081159502000ba728c509861ba7d09fb4ad10b1b092ec9b0bda908dbb8107b9ad9499f505bb9086a48903f3b084beab02bde4b1b3a701bed5eab8b163f080f2ef2db2f4e2e11b9ec68887098a97adad089b93b5d307f9d78fa102deb191f102d39d858b01d29dbdf75fc7cad974000501c601ed98f303000901c601c6bab503000501c601bef166e78b2280a71effa714b3b109a2ff0699bb038bd517000601c601c31ef5240ba706001a01c6019401020000158702000bab28c909861bb1a58fd4d910b796a2ffcf0bdea298ffdd07bbfebeba8105bd87b6aac503f4e0ddd59f02bed4ea93ab01bf99a68bcd6493acaad32dc2fcf0bd1ba897dd8b098db2c9d9089e87ada707fcbf9afd02dfad8f8d02d49588ff01d2e7efbb5fe9b2d5700005028301f8bbc703000a02830188c1020005028301e88d66e78b228cab1effa714bacd09a6a30699bb038ce1170006028301d71ef5240bab06001902830115860102000011060d7813040d010103040201010e000000040b011e030b084d2b0202020c2500071801100f021b1719110711070f090c0b01011011000a038d010bad28cb09861bb68fc7e4ef10ba89ab89a90be0ab9ee28b07bda793ca8705be838eade303f5b98aa0d902bf8d86c3ad01bfbb83f59b64a58286c52dcb80f7ab1bad80c7cd098f8097ef089fc1a99107fdf3a0eb02dfeb8ddb02d4d18af901d38d889d5ffaa6d33dec81cf1ffe8cf16f000901c301c8efc702b4b5a174fcdb66e78b2292ad1effa714be9b09a7f50699bb038da71f000601c301e11ef5240bad06001a01c301ff01000501c3010bb328d109861bc4cef095b110c2e2c3a6b70be6c6b0899507c1a192fa9905c0f696b7bd03f7c290838702c0b5dbd3b301c0a09db28564da839a9b2de38d8bf51bbbbb87930993e982b108a3ef9ccf08828fb2b502e1a589c502d68590e701d3fcd2c360ad82cd3dec81cf208f80ef10eef4e708eaedf904cba4d902b4b5a175bac566ed9922a4b31effa714c98509aceb0699bb038ef901d8b371ad38ff1ef5240bb30aa709fd0983038101e701a5694d372321150f0b070503011314eb010101c0002d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0x10850200050601fd0100050601f50100056301dd02060204024976011614200a050fdb1000051b01d50210181404260a0b0d1803010d0302010210050fd3020300000fd1021120140301181601010b0b1703190e050fcf020602050119141b5f1702010414131204070112050400000fcd4900050601bf0100050601b30100050601a501000506019b020100000f890700053a01fb021412020103111c190218031203010e050ef91400051b01f5020d021d0f01071519031810081106010110050ef31600052301f10100052301ef021b040405240404101904021d13011106010112050eed020300000eeb020100000ee902012600430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1277component_07Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block79 (.nil))
      35 243 0x11ef0200053501eb020918061002018b0417021c0f060c0511e91300051701e3021201131e0715111b161604010c0511e10203000011d71800050601d30100050601c70100050601b501000506019102010000118502362a16022f01081015030d02020502011800067d01ff0100050601fb0100053101d5021b092f07121701290413060101010e0510d3021b020301030e08021c1f0a1b25080103100504000010cf2c00050601cb0100050601bb0100051c01a90207051807111204621101063d0b010e1100051e01a7020100001099021a0201030329081c26061601010d020a1005020000108d02012100430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block80 (.nil))
      36 292 0x14a3021b08190e092b030318160e0204030301100514a102100503240e0e2001011712070d0901021005149f02050000149702080211011e0e0a5c1643020801010e0514930203000014910201000014855100051a01f3020d05023e160b0134090505020c0f00051e01d10201000013b102131f0f092b02020110070125040601011005020000139b1f00050601fd0100051a01ef0208080537230a1108022506060c0f00055601e50100053401d7026e030104131c01061448120401020e0512d51400051501c502070228060102442809040a0512c30203000012bb1600050601a90201000012a1020d010a2a140615170418090404080e0502000012830201000011fb02110204010e060413092c130518170101100511f902033a00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,true⟩,⟨1319,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block81 (.nil))
      36 283 0x19c10202011805011107024645034105030e0502000018850201000017e7020f030104021701181204150518180c01010b123200051801c9020402022b1b04110502111c050b050601100502000017a30201000016d30271071818160218230309010711010e0516d10203000016a93800052101f10204060e08021724211c0d010301030301100515ed1600051f01e10100051f01db020218110433070e010217011206010e0515d91400052501cb0100050601b50100051f0199020f22170b1c03071503090b100c010e05159702030000158b020100001583020a18110714150103140403170102090e100515810224200904140718020b04030103010e0504000014ef4b00050601c90201000014a902010900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1319,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 254 0x10850200050601fd0100050601f50100056301dd020d03010204192308181d28090c050fdb1200051d01d502081d0b080401701f011606080c030e04030112050fd3020300000fd1020408270123063012060501020c050fcf020f060209140c0c29051a13050902010d10050400000fcd4700050601bf0100050601b30100050601a501000506019b020100000f8b0700053e01fb020c24042104040101190c050307080a02010112050ef91800051b01f502061b100c290401011f061c050101010110050ef31600052101f10100052101ef02711f0b0a030b0d11072408041104030110050eed020300000eeb020100000ee902012400430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1319,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block83 (.nil))
      35 248 0x11ef0200053401eb020c07171d260b0c0d121f0a0511e91000051901e3020f250b20180202010b0d140319010e0511e10203000011d71a00050601d30100050601c70100050601b5010005060191020100001187026b190c18180b090301160d0d0603080202041a00066501ff0100050601fb0100053301d5021101062024040b0b010c0d1701120601100510d30202010148015c0f01081521070c020101100504000010cf2e00050601cb0100050601bb0100052001a902110619130518760213051106010908020105121500051c01a7020100001099020d09022d082a01011008150507100e05020000108d02011f00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1319,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block84 (.nil))
      36 310 0x14a302040418011a1204323a08061811071504100514a1020f050502050e06450318210701080e05149f020500001497026a0d3025050402051411060109070702100514930203000014910201000014855100051c01f302090218190210065e0822051b0a0f0e1100051b01d10201000013b10209041e01240b01910b14020f010c05020000139d0230020d08131d03152d070a05139b2b00053f01fd0100052001ef023118181401030e0208110403020702060701121500055a01e50100053801d702061804140d0803181802060807020e0512d51400051901c50205021815022e17150105110107010e0512c30203000012bb1a00050601a90201000012a10244030117192b0203180614070f010e0502000012830201000011fb021106371f0402311903010a0511f902033400450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,2,true⟩,⟨1319,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block85 (.nil))
      36 301 0x19c302040b0d07041a19181815020102070106010103010102190005240118850201000017e7021d011417050215031104020116021107020707020403162000051801c902071811040d0c19010f08190207010c03100502000017a30201000016d302291607021106011107110403301105010101120516d10203000016a93c00051f01f1020f0c03300218180a081c0b0c01030e0515ed1400052101e30100052101db020e080610080a08063018220701030301100515d91600052701cb0100050601b501000521019902110601181105022a030311011a0412071005159702030000158b020100001585021e160201290402013211020102010e051581020b02011817190a090214051505020710100504000014ef4d00050601c90201000014a902010900450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1277component_07Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1277component_07Block78 (.cons rankEight1155Head1277component_07Block82 (.cons rankEight1155Head1277component_07Block86 (.nil))))
      16 1556 0x19e70204040a0610190117193e040302020e0519e50209051306011829060811160410030301102700053e01057201e702020204021601190e04050118150311070c060601140519e5021e0804020218010111071206181501021109040803060101180519e302050000000006060301151618350b0c01020a070501104e00051801260a18140413020315031701180b030504021213000b10a50119e1020004000601db0118f79ecfb9c30efadf9688f50ad7d6a286af12000c01c90103c7f28bace506000601c3010291c4ba81a306000601bd017caae097ed05000501b8013a82f193d505006801b301280aa903001a03b901e0010cf9024ae5dbeeacc90aa927c7098606e6aba1a6fb04fe9fdcd8a702a28eb5e2a901ae88d3baff5b96e8d5e129b8f5b2cf18eef9d1c908a4fdf0c307bfcfbcbd07a1889e8f02bfefe9bf02b5d88a8501bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b505d0dda302bf85bd6aacbf66fb855d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6ddf33cd1df7210aa90199001a03b901f001040000040101031701140103021462180a0905181602011400000004031e150c6619052d03090601092b000b06b1010601db011985ddf7ea850f83b8aea6830addf1b3adb912000c01c90103c9fb918f9306000601c3010292e3bdbca506000601bd017cf384d5cb05000501b8013aa4cefda305006801b3012801001b01b30119bb010ce5024b9199e7be8f0aaf27cd098606eaa5a0d78d058192e4e28102a3b78af2af01aeedecf7e95bcbe9e9b729d181c79918fdb4918f08a9e6db8507c3fdaffb07a5a4afd902c1a9e5a902b78c8ff301c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c305d480a502c0befb6aeaa967b6f35dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6ddf33eb1df7210aaf019a001901d4010cdd02000509d7010601d90119d7efb1fcfb0fb4dcb7cafd0b818b95b5c70780d8c7e7f318000601c10103d5d98791ed06000601bb010299e8d18adb06000601b50101808cd3b3b506000501af013be3e2d3dd05006501aa01270ad103001a03ae01ff010c87024d87ce95f6f10ad127ef09860591c9bd98ff02aaf2eda2d101b3aba7fb975df89b83c92ad9c6bbe719cfaaa3f108c58e8bfb07dcd6e98507bd9993a702c9c7cdd702bf88b18d01c5de958159f0cfaf41f4dcab1dfaefe511fcf6a3098eef8f04a3ebb302b4b5a16dc8d766e78b1ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951df71f0ad10190001a03af01ff010300001f0203151b0e440904010c010b1200051201220e0b0113050e0a0611013f09010e0f000a03af010601df0119e6aedaadbd0fbdb5cfe88b0b87a6a6dcd10784d2c7988518000601c70103d7e28cf49b06000601c101029b87d4c5dd06000601bb010180d4f7f19306000501b5013c85c0bdab05001901b001079fd498a105004d01ab01280ad703001a03aa01e1010bf3024db38c8f88b70ad727f509860594bcc5a2d902ac9bc2b2d701b490c1b8815ead9c979f2af1d2d0b119dde4e3b708c9f6f6bd07e184dcc307c1b5a4f102cb81c9c102c0bcb6fb01c6cddfa750000601ff0199f58d1e8be3e3128788d5099481c904a6a0c502bfd1f16e86c16ac5fb208fd71effa713a3810cee9106b6ab02f5e501e0a371ad35b31df71f0ad73b001a03aa01f001030000181301021a1304010e091b0b010604011000000013082e021817010b1d0503190c26000a0387010601da0119f4ee82ddff0fc68ee885990b8dc1b883db0788ccc6c89718000601c20103d9eb92d6c906000601bc01029ca6d880df06000601b60101819d9caef106000501b0013ca79ea6f905006601ab012701001b01ab0117c3010be7024ddeca8899fd0add27fb09860597afcdacb302adc497c2dd01b4f5daf4eb5ee29daaf52b89dee4fb19ec9fa2fd08cedfe0ff07e5b2d08107c5d1b6bb02ccbbc5ab02c1f0bce901c7bda9cd0184c2f19742bf8def1e9cd7e112919b870999948304a8d5d702c185bb6ec4ab6b81e920a1dd1effa713adeb0cee9106b9f902f7b701e1a171ad35d11ef51f0add0aa709fd0983038101e701a5694d372321150f0b07050301130be1010301af00170101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1277component_07Block88 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankEight1155Head1277component_07Block87 (.cons rankEight1155Head1277component_07Block73 (.cons rankEight1155Head1277component_07Block59 (.cons rankEight1155Head1277component_07Block45 (.cons rankEight1155Head1277component_07Block33 (.cons (rankEight1155Head1277component_07Block21 hcut04) (.cons rankEight1155Head1277component_07Block20 (.cons rankEight1155Head1277component_07Block19 (.nil))))))))))))
    30 42 0x15b10200050601ed0100050601c901000506019901000506018d02010000148702010900390101000100
    (by decide) ⟨649, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1277component_07_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1277,1,false⟩],1299,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1277component_07Block88 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1277,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1277,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1277,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1277,1,false)] 1383 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1277,1,false)] 1299 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1277component_07_closed hcut01 hcut02 hcut03 hcut04)
