import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2_H4_R1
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
  private theorem rankEight1155Head1291component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1453,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2418 0xcd52b87098614b8d49dc99d09a5b1f695d306e89c89eddf038cbba7b1f101edf0b19df77ccd93d8e938d1cee2c721fde2bb910ba9f693db0a91979bd30980c6f6f503b0b2b3f1038097d2a70283b7ebf752000501b6014ceb90bb27a7bef314faa7b30afd82ad05cee4b514000501b6018fe0f172beef268bd52292ad16edb30f000701b601bb9f02000601b601a91ea1210cd506001a01b601fd01000505ed01f502000cdb2b8d098614c2abfaa79309a9e5b7cbfd06ebb9a8e2b1038df792c3ff01eee18b8f997d88988e8738ecb9c0c9228defa6df0bafa58cf50a95fde5fd0984e8febb03b1ffa1ff0381cdd4e90284b2e19954000601b3018fc49527ba8edd15849e9d0b829c8305d1b8fb13000501b30190a4ff72d991269ddb2292ad16f89d0f000701b301bcf102000601b301c72287210cdb06001a01b301f40100050797010ce52b97098614d2be94eead09b190cfa6c306f0ea86fa8f0390b09ab7c101f09cf6a1a77deaca91b939999687f722a8da84e10bb89e81cb0a9dfe8cc3098bf78b8503b4d4d9c10383fd83d70285ffcfa70193cb858b4dcc9aab27d993e31594e4a30b8af1bd05d5f0c56a000501ac019196c173b3af26bbe52292ad178aa30f000701ac01bfcf02000501ac013ff92287210ce507001a01ac01e70100050b83010cf92bab098609bfe6fedbcf06fbcbc3a9cb0395a2aa9ec501f394ccc5c37fafae989d39f2cf96d322deafc0e50bca8feaf70aadfed9cf099a93a49903b9ffc8c50388dbe1b3028999abc378c5d9cd44efe8e325f1aae557000901d8018ce9ff03000501d80192f9c574e7eb26f7f92292ad17aeaf0f000701d801c58b02000601d801dd2287200cf906001a01d801cd0101000015030105121501082704051827050102010112000000091001040c150f3e0a2709010c28000a0fdf010cff2bb1098609c49ac091f906fee8e29e9d0396de95b0d301f485a6b6e57feab2cdbb3a8db9f4d522eebcacb30bcfbee4910ab2e5a3f9099eb5abdf03bbccb6d3038a91e3f5028a94a0e578fdc98b4f000501b00182f2b303000901b0018f98c903000601b001bdd3759dfd2789ff2292ad17b9990e000701b001c6dd02000501b00140fb2287200cff07001a01b001c5010005048d01c102000d832bb5098609c79296b6950780fca1c1a90397dbb2928701f4d0b7d7d1018091e09bcf3a9fabde8122f99a9ee70bd388dfcd0ab5ff809509a1a1b0e303bcd58087038b8b90a1028ae699d179a2e8df53000501b0018ecce703000901b00190e2a503000501b00193eb8775c2892796832292ad17c0b50f000701b001c7e902000601b0018f2287200d8306001a01b001c0010005048401bf02000d852bb7098609c8ce81c8a30782868192ef03989a80c2e101f4f680a8870180a5b782d93aa8a4d2d722fec998810bd4edddab0ab7cbeea309a2d7b3a503bd99a4e1038bc7e6b7028b8f968779b5b8c953000501ad0194ba8103000901ad0191c79303000501ad019481e175d48f279c852292ad17c4830f000701ad01c8af02000501ad0141992287200d8507001a01ad01be01000603fb019d2bcf098609da9c87a1cb078efafce5b7039e89ad8b9901f8b8e7ed8f018291c8d7d13b93cfcadf23befcc6b90beaa9c2930acae697cb09b3dfd1bd03c3ccdd9903919ff0bf01f0dff6d97b94f6c144efe8e326dad8b912e4a89b09ebb3c5059b81bb02d7bccd0196929977acd727e49d2292ad17efab77000701a701cef702000601a701912287200d9d06001a01a701a1010100000e9d02000da12bd3098607918ebc88c3039f86c9eccd01f983f98dfb0182b8f6a5e53ba5c1b48b23c9dab8ed0bedf3bdcf0acdfff3e73b000601a701c4d5a6cd04000601a701c1fffea104000901a701d8b7d103000901a701c3bee70196bfcd0185dbeb5b81a127f0a117f6c714000801a7018301000601a701a522871e0da106001a01a7019c010200000e9b02000da32bd509860792989bda89039fc5989da701f9a9c1deb10182cccd8cef3baebaa8e123cf89b2870befd8bbad0acfcce1f53b000601a401c599cba704000601a401c29da0a304000901a401dc94b303000901a401c482f50196d6a70185f0815b81a127f6a317fa9514000701a401d0c902000601a401af22871e0da306001a01a4019a01020000000dad2bdf09860797c8f9f1e703a1fea090e901fae5acf0bf0183aeff90a13bdb96f08f23e9f490890bf8d1b0830ad7cd88bb38000601a401c7ef82e904000601a401adcbb38b04000801a40118eee49d04000901a401c6d7bb0197c7e90186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e122871e0dad07001a01a4018f01000601a401b92beb0986079e83b7db8b03a4f5f6b58501fcc6e0d3830184a587fadd3c90ecac93248a8de7a50c83afa2b70ae19a9d8f31000701a40188df8503000601a401aee7b59f04000901a4018590e903000901a401c9f08f0198d0850187cdf35b81a128b8b918a1ef14000701a401d6cb02000601a4019d22871e0db906001901a4010e8102000601a401bb2bed0986079f8d97acd103a5b4c4e5df01fceca9a3b90184b8dee1e73c99e5a0e9248fbce0bf0c8594a0950ae2e78b9d310006019e01cbcd83df040006019e01af81b5cd040009019e0188edcb030009019e01cab49d0198e6df0187e2895b81a128bebb18a5bd140007019e01d791020006019e01a722871e0dbb06001a019e01ff01010000000dc52bf7098603a7edccd9a101fea894b5c701859b90e5993cc6c1e89724aaa7bec10c8e8d94eb0aeae7b1e3320006019b01cea2bba1040007019b0183b7b3030009019b019bbdb5030009019b01cd88e30199d8a10188c6f75b81a128dcc518b7c3140007019b01d9ef020005019b0143d922871d0dc507001a019b01f5010100000ded02000dcd2bff098601ffbeb6f79f0185e9ec81c13ceaa5baef24bfe3a3a90c95a18be30af19aea9b2f0006019501d0b3ce89040006019501b0ebb8eb040009019501aab0bd030009019501cf999b019ab389018997cf5b81a128f4cd18c5fb140007019501dc870200060195018122871c0dcd06001a019501ec010005019501e702000dd32c8509860186a4f0b6df3d859098f124cff08ef70c9ad084fd0af681b4c508898da3cd03d280bc9702d8af8bef01b1b9b9f55df5c987319981d919b5c6e30db5af8106a1b88903d0e5c5019af7970189d4915b81a12986d318d0e50d809706ea8903ddd901eeb17cef449f22871b0dd30bad0a8b0983038101e701a5694d372321150f0b07050301130de6010200000de1020d0211101a010203080c0b120c050ddf020301a9003d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1453,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block0 (.nil))
      25 2125 0xc912ac3098620d293aefddf13caf282cbb908f3bfbbadf706c3d0d6999302fbeabeb9fd01e3f38befcb77b08ca89536a1bfe3db20c7a6a29d0aed8ce0df09dae1fbf708d09aa1b1039ea0d3fd02f088e0bb01f8c6e5cb58000601e301cec6bf25d4b6971489e4d70ac28a8905b0d0f102ef8eb10189dcfd72beef24bf912292ad15f2d709f9f90688cf03a8d330000601e301d51ea1220c9106001a01e301e501010000191501021860080f09200b090c1200051201114c0304101c030208010a0401010e0f000b04e201972ac9098620e2a5c9c4f913d4c9dfa9af08f7f2fce4a106c6edf58de502fda6a9cc8b01e4e3e5e0ed77eb90ddb336bcaac1dd20d7b38deb0af2bbd9f909dfc8c6a108d4bca8f7039fedc28b02f1bee2fd01f9c1daed56000501c00149f2fa9925e786811493dbc10ac7a3df05b3a5b71400050891018aa18b72beef24d1972292ad15fdc109feef0688cf03aaa501d3e76ef93cf31ea1220c9724001a01c001db010103000601c0010fcf02000c9f2ad1098620f7e8c2a3f113e1bedafbf708fde2a9acd906cb94f3d3fd02ffa0e38ef301e5fa88a2c578b9ebf9db36e08e94b520eceef2d30af9cfd0f109e5fbfed908da94b2ff03a1fed4f302f3b1bbd501fae5ccc55b000601b701a3bf9125fff0b914a0f9f90ace9ba705b6ebbf02f2b5ff018afbf372beef24e99f2292ad168bf927000701b701acbd02000601b7019b1ea1220c9f06001a01b701ce0102000001070081000ca32ad5098613e7f998e59b0980d9ffd0f506cda8b2f78903809dfff0a701e6c599c3b178e199c7ef36f1fffde120f7cce5870afd99ccad09e995daf508dd80b88303a3879ea702f4aae88101fbb7c5b15b000601e501bbe1cd268ca5d514a7c9950ad1d78b05b8cec302f3af83018ba9a772beef24f5a32292ad16939527000701e501adc902000601e501af1ea1210ca306001a01e501c7010100000202021b081a0e1201030101121b031305160005160109120101010c0c18180311021a111a0410000e03b501ab2add098613f4ee94b7e30986c9ac99ad06d1cfb1bda1038298b9b38f01e7dbbc858979aff4e4973795e3d0b9218d88c9ef0b84adc3a509efc993ad08e2d8c28b03a598b18f02f69dc0d901fcdbb78950000501d0014aeca6c526a5908d14b4e7cd0ad8ced305bc94cb02f5a18b018c848f72beef258dab2292ad16a1cd28000701d001afe102000601d001d71ea1210cab06001a01d001bb0101000017020223020e27040201190118100102020417000801e6010fb502000caf2ae1098613fba8d2a1870989c182bdc906d3e2f0e0ad038395d694c301e8a6cda5f579d7a2b2ab37a7d5b9e52197e6bca30b87f7bee109f2e2efc908e5c4c78f03a6a0fac302f796ed8501fdadaff555000601e50184c98126b1c5a914bbb6e90adc8ab705bdf7cf02f69a8f018cb1c372beef2599af2292ad16a8e927000701e501b0ed02000501e5013deb1ea1210caf07001a01e501b4010200001a010201302a04012207030507050a0115000616011003031a12060626010201082317030201011213000a08c2010cbd2aef09861491f5aad1c50993e3f0bcab06dba78e9b970386cbfae9b901eaadc9d8ef7ae18283f137e6a3eabf21bdaf8cd90b94baaef309fdfcf2ab08efbed8dd03a9fefbb902fabfc89f01ffcc96ef51000601b301d9c1d326dcffcb14d2cc8b0ae89bd505c4929d13000601b301d0b972beef25c3bd2292ad16c28b0e000701b301b4d702000601b301b11ea1210cbd06001a01b3019f0100050788010cc12af309861498afe8bae90996dbc6e0c706ddbacdbea30387c997caed01eaf8daf9db7b88afd28537f895d3eb21c88cff8d0b9884aaaf0a8196cec708f2aadde103ab87c4ed02fbb8f4cb02809e8fdb51000501b6014bf1e48f26e9b4e714d99ba70aebd7b905c5f5a114000501b6018dfded72beef25cfc12292ad16c9a70f000701b601b5e302000601b601c51ea1210cc106001a01b60199010100000f9102000cc72af9098614a287c598df099b8f8896f106e0d7ecb2f503898582dcfb01ebe9b4eafd7bc3b487a3389380b1ed21d899eadb0b9db3a3c90a85fd98f108f6cce5a703acd4b2fb02fceef78d02819984fd5a000601b6019697e926fc84d114e392910af0f18f05c8c9e713000601b601c1fb72beef25e1c72292ad16d4910e000801b601b501000601b601e31ea1210cc706001a01b6019001000501b6018f02000cc92afb098614a5a4e48db1099ccaf3a8ff06e1e1cc84bb0389c3d18dd501ec8efdbbb37bd78aeead389bf9a6c321ddc8e3f50b9f98a1a70a87ca86ff08f882e7e903ad98d7d502fdabcda30281c281b354000601b601a2a98727829f9f14e6b9df0af2cf8105c9bba913000501b6018ed8d572beef25e7c92292ad16d7df0f000701b601b7fb02000501b6013eed1ea1210cc907001a01b6018e010200000f8902000ccd2aff098614abdfa1f6d5099fc2c9cd9b06e3f58ba7c7038ac0edef8901ecda8edc9f7bfeb8bcc138adeb8fef21e8a6d6a90ba2e29ce30a8ae3e39b08faeeeced03aea1a18902fea4f9cf028293fa9f5a000601b301bacbc3278ed4bb14ed88fb0af68ae505cb9ead13000601b301868972beef25f3cd2292ad16defb0e000701b301b98702000601b301811ea1210ccd06001901b3010f8801020000000cd32b85098614b5b6fed4cb09a3f68b83c506e792aa9c99038bfcd9819701edcae8cdc17cb9bcf1df38c8d5edf121f8b3c1f70ba89195fd0a8fcaadc508ff90f4b303afee8f9702ffdafc9102838eefc10193cb858b4cdeff9d27a1a4a514f6ffe50afba4bb05cdf2f302d7bccd018fca9772beef2685d32292ad16e9e50d809706ea8903bad901eeb17cef3f9f1ea1210cd30bad0a8b0983038101e701a5694d372321150f0b07050301130eff010101b7002f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1453,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block1 (.nil))
      26 2208 0x1403010c0c13042c04270a0d0108020f000506c0010f040219100a13180401181b14020e0f000b03a401bf29f109861ef5c599b0d112c6c38f9d9708b7aa92c7b90697c18589dd02e7e3b0ed9301d7eeea8ea57189a5a5fb33b2e2b4951eeba1b8f30aa3e0bdd1099992d9b90895f3ba9f0388b0f39302dcd193b501ebb6f8a56b81d9cb45dd83f123d5f39913828cd909fb80c7058ca2df6e000501b80182ba9367d9bd22c8bf2292ad14ded909b6d70688cf03929d18000601b801bb1ea1220bbf06001901b801118302000603a401c929fb09861f90b8f0a7a712d6d5a9e4b108bed5aaa1ff069cf1e3a1bb02ea9cb8e0d501d9aad5a0b371ebd7a9ad33dfbefbc31f868c96f50aacd9b2a709a192ffff089d81c6e9038b86aad502df80c2a301ed83e6b36bdee8dd4699da8723f4f89f1392d2df0a83d6810590daa96e000601ec01abd568b3db22e6c92292ad14f0df09bef10688cf0394fb17000601ec01ed1ea1220bc906001a01ec01ed010100000c0407020a0b1b012e012f010e0402020301120000000e050401181305180c05050101221a02060301011430000a0fad010bcb29fd09861f95e9cebf8512d9f2c8d98308c09195b48d069dfbc2f38102eadb8791af01d9d09df0e971ffae90b733e8b7f0991f8bbb908f0aaebeb08509a2dfee8d089eb7c9ab038bcacfaf02dfbd98b901edace2e96bf1b8c746a5eba523fb92ed1395faad0a85b3f30591cbeb6f000601b801c2af68c5e122eccb2292ad14f4ad09c0c30688cf0395c117000501b80139f71ea1220bcb07001a01b801e901000603a001cf2a8109861fa0cb8aeec112e0ad86c2a708c388ebd8a906a08f82968d02ebd8a3f2e301da9baf91d572a6dbdecb33faa9d9c51f969982c30ab288abc109a5f9caa908a1a3ceaf038cd398e302e0b6c4e501edfedbd56c96d89b46be8de12487c889139cc9c90a88efd70593aeef6e000501e80183efe368e9ed22f8cf2292ad14fbc909c3e70688cf0396cd18000601e8018b1ea1220bcf06001a01e801e101010000150d020e081a090b031602310215011400050ae20111110215031602083709160215040e000608fc010704b10100000bd12a8309861fa5fbe9869f12e3caa5b6f908c4c4d6eab706a198e1e7d302ec96f2a3bd01dac0f7e28b72bab2c5d53483a2ce9b1f9bc7fbdd0ab3eda99f09a7c6b8b708a2d9d0f1038d97bdbd02e0f39afb01eea7d88b6ca9a88546ca9eff248de2d7139ff1970a8acdc90594a0b171000601b80186bd68fbf322fed12292ad14ff9709c5b90688cf03979317000601b801951ea1220bd106001a01b801dd01010000000bd52a8709861fb0dda5b5db12ea84e3a09d08c7bcad8ed306a3aca18adf02ed948f84f101db8c8982f772e1e093e9349594b7c71fa6a5ee910ab7b7a4db09aae094d308a5c5d5f5038ea086f102e1ecc7a701eef9d0f76ccec7d946e2c1bb249a97f313a6c0b30a8e89ad059683b575000601bb01b3f1699fff238ad52292ad1586b309c8dd0688cf03989f17000601bb01a91ea1220bd506001a01bb01d501000502f801c902000bdb2a8d09861fc0efbffcf512f3dcbffe9308cbefeec4fd06a6c9bfffb102eecffa96ff01dbfce2f499739ce4c98734afff95c91fb6b2d9df0abce69df509afc6defd08a9e7ddbb038fecf4ff02e3a2c9e901eff4c6996d86b7974786f59524ace7dd13b0b79d0a93a3830598d7fb72000501bd0184f7ff69d691239cdb2292ad15919d09cdd30688cf0399f118000501bd013ac71ea1220bdb07001a01bd01c80102000001070081000be72a9909861fe193f58ba913878bf9b9ff08d4d6f1b1d106ad83fde8d502f1c7d0bb9b01ddde96d6dd7492edb3c334e5d4d1cd1fd6ccb0fb0ac7c490a909b993f3d108b2abecc7039386d19b02e68eceed01f1eab0dd61000501bc0147cfdcc924d287b113c4a4f10a9dd6af059e818714000501bc0186809b6ac2b523c0e72292ad15a6f109d7bf0688cf039d9518000601bc01831ea1220be706001a01bc01b101010000109b02000bf32aa509862081b8aa99dd139abbb2f5eb08ddbdf49ea506b3bebbd1f902f4bfa6dfb701dfbfcab9a17588f69dff359baa8dd11ff6e688970ad2a282dd09c2e188a508baeffbd30396a0adb702e8fad3f101f3e09ba160000601bc0198c3fd24f7a78513d892c50aa889db05a3aa9313000601bc0188b76baed923e4f32292ad15bcc509e1ab0688cf03a0b917000601bc01bf1ea1220bf306001a01bc019a01020000108d02000bfb2aad09862096fba2f8d513a7b0aec8b308e3ada0e6dd06b7e5ba989102f6b9e0a29f01e0d5ecfaf975d7d1baa735bf8de0a9208ca1ecff0ad9b5f9d509c994c0dd08c0c885db0398b1c09f02eaedacc901f5848cf960000501d20148c988f5259091bd13e5b0fd0aaf81a305a6f09b02d7bccd0187e39f6bf6f123fcfb2292ad15cafd09e7f30688cf03a2d131000501d2013be71ea1220bfb07001901d201108c0102000015021716010513160202021918190e15000801d401f702000c872ab9098620b79fd8878913badfe8849f08ec94a3d3b106be9ff881b502f9b1b6c6bb01e2b7a0ddbd76cddaa4e335f4e39cad20acbbc49b0ae493ec8909d2e1d5b108c98c94e7039bcb9cbb02edd9b1cd01f6f9f7bd5a000601d40191f0a925b5b19113f99ed10ab9b4cf05ac99a702ecdfe70188ebbb72beef24a1872292ad15e0d109f1df0688cf03a5f530000601d401a31ea1220c8706001a01d401f6010200000401130204090f7813020219260505011016000701c1010fed02000c8d2abf098620c7b1f2cea313c4b7c4e29508f0c7e589db06c1bd96f68702faeda1d8c901e3a7facedf7788deda81368fcdfaaf20bcc8afe90ae9c2e5a309d7c89fdb08cdae9cad039d988ac902ef8fb48f01f7f4ecdf0193cb858b49b6a48325c880fb148395bb0abecea505aeeded02ee95ad0189afc972beef24b38d2292ad15ebbb09f6d50688cf03a7c701d3e76ef93cc11ea1220c8d0bad0a8b0983038101e701a5694d372321150f0b07050301130fec010201ba002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1453,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 136 0xf8b020100000f810800050601ff0100050601f70100050601e90100050601cf0100051c01c7020b014f040318140404010f0103010e050200000ec31700050601bf0100050601a301000506019f01000506019b010005060191010005060183020100000e810700050601f70100050601ef0100050601e7020100000de102010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1453,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block3 (.nil))
      36 259 0x10df020b170a040e520e0f0d070a0502000010d71400050601cb0100050601b301000506019d02010000108f0700053a01f902060201031910041b631105320b0c1000055101f70100051901ef020a010d012d3002012809130203010e050fed1400053801e70100053801dd02011815020188092d010e01010304040e1200053901d102060402210907186c0c210f15010f000521010fcf0200053b01c90100054f01bd023e0a090602031c1503020a0406010101101300053101b7021b02062c0302180f0204021207181601010112050fb5020300000fa1020506010101307432270407010c050200000f9b320005060193020100000f8f02010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1453,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 141 0xf8b020100000f0700065e01ff0100050601f70100050601e90100050601cf0100052201c7020404021913050a040901581d010101300907080114050200000ec31d00050601c10100050601a301000506019f01000506019d010005060191010005060183020100000e810700050601f70100050601ef0100050601e9020100000de302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1453,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block5 (.nil))
      36 303 0x10df020508142c0a1918120f0a02010210000602810110d70200050601cb0100051f01b5027206081018111f170111071503010e0510b302030000109d02010000108f2000053e01f9021404180f09160218180b0c01050e020410050ff71600051d01ef020102040105011101061701070b7d171a170212050fed1800053b01e9010005019801dd02110607100218160f04040201240c07020f01121500054901d10268050404610119180d0201010402010110050fcf1600051701cb026a0e0a35091003350b0b01020c050fc91200053001bd0201010202022e1b01840c21070106021100062f01b70201011911040329041b10070105140e050fb5020300000fa1020f0703074618011911020e0807010e050200000f9b300005060193020100000f9102010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1451,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2540 0xf8102000cd52b85098614b5879ae6bb09a3e0af8bd506e782b3cce9038bf5baaec701edc6bccf917cb799d48f38c7d1bdc121f7e48ba70ba7f6d98d0a8fb2d5d50980c6f6f503afe69cc7038097d2a702838a919155000501ba014ceb90bb27a0c8b514faa7b30afd82ad05cde5e314000501ba018fc7c772aad9268bd5228cab16edb30f000701ba01bb9f02000601ba01a91ea1210cd506001901ba010f8002000902f001f902000cdb2b8b098614bedd9d8e9509a8938d9ddb06ea9f89da87038db184b4c901eeb782d2df7cf293d68138e2b7beaf2287ee8be90bada4d9a30a9498b3db0984e8febb03b1b2e6c90381cdd4e9028484f0df54000601b6018fc49527b394fb15849e9d0b829c8305d0b9ed13000601b6018bc972d991269ddb228cab16f89d0e000701b601bcf102000601b601c72281210cdb06001a01b601f801000502ef01eb02000ce52b95098614ceeccbd0ab09afbcffbbe506efceeec5b9038fe9d593f701eff2ccd8e17dd4b4aebf398f8c959122a2d48cd70bb69c849d0a9c97a5e5098bf78b8503b487e1f70383fd83d70285d1bae10193b184dd4dcc9aab27d294c51594e4a30b8af1bd05d4f0d36d000501b90190fcf773b3af26bbe5228cab178aa30f000701b901bfcf02000501b9013ff92281210ce507001a01b901ea010203000709ee01d102000cf92ba9098614ef8ba8d4d709be90e3f7f906faaeb89c9d0394daf6d2d301f2e9e0e4e57f98f5dfbb39e8b5c2d522d8a08eb30bc88ada910aac9589f9099a93a49903b9b1d8d30388dbe1b30288eacee578b0bb8b58000501af01ead4b303000901af018ce9ff03000501af0192dfd374e7eb26f7f9228cab17aeaf0f000701af01c58b02000601af01dd2281210cf906001a01af01d001000509e001c902000cff2baf098609c2c3c289ff06fdcb8ea9bb039696c0d8d501f3daa6e8b37fd3efe1ad3a839bc3c322e8aa8ef50bcdb8daa70ab0fae7ff099eb5abdf03bafea2d5038a91e3f50289e5aeb378e8a0dd44e3d7c525fc98f55a000901b0018f98c903000601b001a3d5759dfd2789ff228cab17b9990e000701b001c6dd02000501b00140fb2281200cff07001a01b001c80102030006078601000d832bb3098609c5bad6968306ffde9d87cf039793c7b28101f4a5aaeae77ffb96b7f93a958a99b722f3868fa10bd182858b0ab493fc8309a1a1b0e303bc86d481038b8b90a1028ab798e7798db9e950000501ad0187f1a103000901ad0190e2a503000601ad01d18175c289279683228cab17c0b50e000701ad01c7e902000601ad018f2281200d8306001a01ad01c301000604b201852bb5098609c6f6a09c850780e7e4b6d90397d28aded701f4caecec8101808ee9e39f3a9e81c4b122f8b48fb70bd2e6dabd0ab5e0c68509a2d7b3a503bccaecd7038bc7e6b7028ae08e8179a086af4f000501b0018dddb703000901b00191c79303000501b00193e7d775d48f279c85228cab17c4830f000701b001c8af02000501b00141992281200d8507001a01b001c1010100000ea502000d9d2bcd098609d8c198e49d078ddabcebd1039dc0b2f6df01f88d84fab90181fad1eae73b8999c7e923b8dc91bf0be89edb950ac8f7be9d09b3dfd1bd03c2fd94df03919ff0bf01f0dff6d97aff9cf744e3d7c526d3efbf12e180cd09e9d5d3059b81bb02d7808b0195f7df77acd727e49d228cab17efab0181000701d501cef702000601d501912281200d9d06001a01d501a401020000181404181812051819050101080405011000000001a513160402010219180214030c27000a0bab010da12bd1098609dbb8acf0a1078fedcbc9e5039ebdb9d08b01f8d888fced0182a1f8c1b33b9b889ddd23c3b891eb0bebe885f90acc90d2a138000701a40185c68b03000701a401dde79703000901a401d48ae703000901a401c2efa10196a58b0185dbeb5b81a127f0a117f6c714000801a4018301000601a401a522811f0da106001a01a4019f01000607d601a32bd309860790f792f8ef039efbfcfce101f8fdcafe870182b5cbecd93ba3ffc8d723c8e692810bedccdbab0acddd9ca331000601ab01c4c9dee104000601ab01c1fb848504000901ab01d7e6f503000901ab01c3b3a30196bbe10185f0815b81a127f6a317fa9514000701ab01d0c902000601ab01af22811e0da306001a01ab019d01010000010700810e9302000dad2bdd09860796a6f7e4a103a1b4cddc8f01fab9958489018397ecc5973bd0d49fb923e3cc92ef0bf6c486a50ad5dc8ead3f000601a701c79eda8f04000601a701adcbb38b04000801a70118eab3bb04000901a701c687ad0197ad8f0186d4ef5b81a12894ad188c9b14000701a701d3a702000501a70142e122811e0dad07001a01a7019201000501a7018502000db92be90986079ce0a3fedd03a4abe1e89301fc9aa18ba501848de0c8fb3c86a0a1952483e093f30c81a086d10adfa7cab935000701a701b7ee9303000601a701aee7b59f04000901a70180dc8f03000a01a7019fb90198b5930187cdf35b81a128b8b918a1ef13000701a701d6cb02000601a7019d22811e0db906001a01a70184010200000e8302000dbb2beb0986079de9ebade703a4eaa594e901fcbfe38cbf0184a1b3f4a13c8f97cc8f24898e94890c8384dc830ae0f494bb3b000601a101cafc86e904000601a101af81b5cd04000901a10184b89d03000901a101c9e3bb0198cbe90187e2895b81a128bebb18a5bd14000701a101d79102000601a101a722811e0dbb06001901a1010e82010200000df902000dc52bf5098603a7a2f5f49701fdfbad92c1018583d4ccdf3cbbeca2f124a3f494f70c8bfc86fd0ae8f386c5360006019801cdd1829704000701980183b7b30300090198019784e3030009019801ccb7c50199bd970188c6f75b81a128dcc518b7c3140007019801d9ef02000501980143d922811d0dc507001a019801f801020000000dcd2bfd098601ff91b597a90185d2a1f9f73cdfc9ced924b9ac95cf0c938edcc50aefa5aecd2c0006019801cfe1e4ef040006019801b0ebb8eb040009019801a5f59b030009019801cec7cd019a97ef018997cf5b81a128f4cd18c5fb140007019801dc870200060198018122811c0dcd06001a019801ef010006019801d32c830986028081fb9af701868d9bfbe93cfaafcfc724c9b696910c98bcdcdb0af48b8cd3250006018c01d1aeaef1040006018c01b1b9b9f5040009018c01b189c5030009018c01d093d3019adbf10189d4915b81a12986d318d0e5140007018c01ddd9020006018c019f22811c0dd306001a018c01e9010005018c010dd92c8909863d9595d0b524d9c096d30c9deadcf10af8f0ead90887d7a18b03d2faf8f302d7f2b5d901b287baff5de583813190ac9f19bc9def0db380b706a0aaef03d1dfd9019b9ff3018a90d35b81a12998d918dbcf0d809706e8ef03dfab01ee877cd944bd22811a0dd90bab0a8b0983038101e701a5694d372321150f0b07050301130de301010189003d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block7 (.nil))
      32 2559 0x109102000bfb2aab09862091a5c89fc313a3fcf892f508e1e7aafcfb06b6d4a886a702f5f7e3d4a901e0aea298ff75c2f3b7e135b5d7b0cf2086ce83c90ad7c4d6c309c7bcd2fb08c0c885db0397e9c6a902eaedacc901f4d8f6ff5b000501bc0148c988f52589cc9b13e5b0fd0aaf81a305a5f8cd1400050d880187cba96bf6f123fcfb228cab15cafd09e7f30688cf03a2d118000501bc013be71ea1220bfb07001901bc01109002000501bc01fb02000c872ab7098620b1c4a5a3ef13b7a8fce2a908eacce7a18706bd8dd4a0e302f8eef7e0ad01e28faea09b76b8e7bbc535eba3b2ab20a6e284cd0ae2a0d6ef09d1888f8708c98c94e7039b82daad02edd9b1cd01f6ceb69b5a000601bc0191f0a925aee5a713f99ed10ab9b4cf05aba0e102ecdfe70188d3ad72aad924a187228cab15e0d109f1df0688cf03a5f530000601bc01a31ea1220c8706001a01bc01fa01000508e301f102000c8d2abd098620c1d3d3e68513c0feff8a8308eeffc5b38d06c0aaaaae8102faaac1e6af01e2fff4a3e976f3e1bdb7368689b39920b6ec858f0ae7ced78509d5eded8d08cdae9cad039ccfa4af02ef8fb48f01f7c995e95a000601bd01b6a48325c1b1ed148395bb0abecea505adf4eb02ee95ad018997af72aad924b38d228cab15ebbb09f6d50688cf03a7c730000601bd01c11ea1220c8d06001a01bd01f001000a04ba01912ac1098620ccb39dbce913c7b8aba4bf08f1f6d9bf9106c2bdb98c9502fba7c8bfdb01e3caf8a69d779b8894833697f8898d20c1c885bb0aeb9881e909d987819108d09aa1b1039dd7d5db02f088e0bb01f89b809d56000601bd01cec6bf25cde4f11489e4d70ac28a8905afd7c702ef8eb10189c4db72aad924bf91228cab15f2d709f9f90688cf03a8d330000601bd01d51ea1220c9106001a01bd01e9010103000802fd01972ac7098620dcc2cbfeff13d18eadcc9908f6a9b7d19706c5da8f99b302fce392c5dd01e4bbbea9eb77d68295f536b2de89fb20d1d285fd0af0c681ff09ddecdf9708d4bca8f7039fa49fdd02f1bee2fd01f995dfeb56000501c00149f2fa9925e0b1b71493dbc10ac7a3df05b2abd102f0c3f7018a88dd72aad924d197228cab15fdc128000701c001aaa501d3e76ef93cf31ea1220c970e001a01c001df010103000601c0010fd302000c9f2acf098620f281dfacc713de8186819108fc97dfe99f06ca80acd5db02fedd9ff8b501e5d1c6aed378a4cfc38d36d6bbb5e320e78a86d50af7d8d7c709e49f879f08da94b2ff03a1b582b502f3b1bbd501fab9b4d35b000601b701a3bf9125f997bf14a0f9f90ace9ba705b5f18902f2b5ff018ae3b572aad924e99f228cab168bf927000701b701acbd02000601b7019b1ea1220c9f06001a01b701d201020300070abe010ca32ad3098613e4bab29bcd08ff8ef3f5a306cc93bbb3ef02ffdaa6d1e101e69ccab18778cbf699d936e8aa8bd720f1e687810afba282ab09e7b89ba308dd80b88303a2bdb3e102f4aae88101fb8b9f8751000601b601bbe1cd2685cac314a7c9950ad1d78b05b7d3e502f3af83018b90e172aad924f5a3228cab16939527000701b601adc902000601b601af1ea1210ca306001a01b601cb01000505fa01bf02000cab2adb098613f1ad8ad0c50984fd9c8dab06d0b9d8f0970381d4b484b901e7b2d2b5ef799ac3c6f1378c87b7bf21879e87d90b82b4d7f309edeac3ab08e2d8c28b03a4ce96b902f69dc0d901fcaef3ef54000501b6014aeca6c5269eb0cb14b4e7cd0ad8ced305bb999d02f5a18b018bebb972aad9258dab228cab16a1cd28000701b601afe102000601b601d71ea1210cab06001a01b601be010200000fb902000caf2adf098613f7e6b6eb810987f4b099af06d2cce7ceab0382d1badde501e7fdd6b8a379c1ea9dbd379df68db32191fa88850b85fe82d709f183d7af08e5c4c78f03a5d6c7e502f796ed8501fd80dea35a000601b30184c98126aae3cf14bbb6e90adc8ab705bcfbf902f69a8f018c98e572aad92599af228cab16a8e927000701b301b0ed02000501b3013deb1ea1210caf07001a01b301b801000604c401bd2aed0986148eaf91c7d3099295b6c3bd06da8fdb97f10386879296bf01ea84a4c0d97acbb1ccc737dcb9ba8921b7bc899f0b92bed8b509fc9bddbd08efbed8dd03a9b3f4bf02fabfc89f01ff9f92d950000601db01d9c1d326d6969d14d2cc8b0ae89bd505c395bb13000601db01b7bf72aad925c3bd228cab16c28b0e000701db01b4d702000601db01b11ea1210cbd06001a01db01a301010000150403111f022702020b2a190c0000001606020b2506081f022c020318010e24000a07b3010cc12af109861494e8bde28f09958ccacfc106dca2e9f68503878498efeb01eacfa8c38d7af2d8a39337eea88ffd21c29889cb0b9688839909ffb4f1c108f2aadde103aabca5eb02fbb8f4cb01fff0fd8d51000501b6014bf1e48f26e2c9a114d99ba70aebd7b905c4f89714000501b6018de4eb72aad925cfc1228cab16c9a70f000701b601b5e302000601b601c51ea1210cc106001a01b6019d010100000f9502000cc72af70986149ebec089e90999bfa8e1c706dfbfc083a30388bfe2f5ed01ebbfeec6db7badd2a58538898e90eb21d2a28a8d0b9bb683af0a849acfc708f6cce5a703ac88efed02fceef78d0280ebdcdb5a000601b3019697e926f595e714e392910af0f18f05c7cca113000601b301a8ed72aad925e1c7228cab16d4910e000801b301b501000601b301e31ea1210cc706001a01b3019401020000000cc92af9098614a1db969787099afaf2e7c906e0c987b2ad0388fea6a2c301ebe5b0c7f57bc1a5d0ab389285bbe521d7d08aa30b9d9ad8e10a85e799c908f882e7e903accd88c302fdabcda3028194d1f557000601dd01a2a98726fbafa914e6b9df0af2cf8105c8bdcf13000601dd01bfc372aad925e7c9228cab16d7df0e000701dd01b7fb02000501dd013eed1ea1210cc907001a01dd0191010100001601010f1a082f013d0c0a000000280c1305061230020a06020102020e22000702f101010700810000000ccd2afd098614a894c2b1c3099df286f3cd06e2dc9690c10389fbacfbef01ecb0b4caa97be8cca6f738a3f491d921e2ac8acf0ba0e483c50a8980adcd08faeeeced03add5b9ef02fea4f9cf0281e6bca958000601b301bacbc32787e2ad14ed88fb0af68ae505caa0ab13000501b3018eecef72aad925f3cd228cab16defb0f000701b301b98702000601b301811ea1210ccd06001a01b3018b01000501b3010cd32b83098614b1eac4d99d09a2a4e585d306e5f8ec9ddf038bb6f781f101eda0facdf77ca3c6a8e938beda92c721f2b68b910ba69283db0a8de68bd308ff90f4b303afa283f102ffdafc910282e19bf70193b184dd4cdeff9d279aaef314f6ffe50afba4bb05ccf4b502d7808b018fb0f172aad92685d3228cab16e9e50d809706e8ef03bad901ee877cd93f9f1ea1210cd30bab0a8b0983038101e701a5694d372321150f0b07050301130f83010101b0003b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1451,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 178 0xf8d0201051d240816012e020d010702010112000665010f01000577010f830200050601f90100050601ed0100052301d30215020c0f0a0e180c09020118180a0205060212050ed1020300000ecb1e00050601c50100050601c30100050601a70100051e01a10218050402311818180c0306020d010b0110050200000e9f190005060193010005060187020100000e850700050601f90100050601f10100050601eb020100000de502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1451,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block9 (.nil))
      36 163 0x10e30200051c01db02362f01050a080601181d05050802100005750110cf0200050601b70100050601a10201000010930700050601fd0100050601f30100050601eb0100050601e10100051d01d502010217042d710907122b04020c050fd3020300000fcd1800050601c10100050601bb0100050601a50100051c019f02090d0210080141060128050613030e050200000f97020100000f9302011f00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1451,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xf8f0210301104031106111f1a0a050f8d0215041d260c06080305010114041807020404070114050400000f2c0005019b010f830200051f01fb0215080a261b1502170217010809080e050ef91400051d01ed0100051d01d302271016080b071818070c05010c050ed11200055301cb0100050601c50100050601c30100050601a70100052001a102010204191d71120b020116021c050305070112050200000e9f1b0005210195021902180c0d2504020301141d1103040110050e93020300000e87020100000e852200050601f90100050601f10100050601eb020100000de502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1451,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block11 (.nil))
      36 183 0x10e50200051c01dd02130203011918291c130107090f0110000501880110cf0200050601b90100050601a10201000010930700050601fd0100050601f30100050601eb0100050601e10100053601d50201062602080b1a040718240902020e050fd31400051701cf02021b17196a0b03070b0501310c050fcd020300000fc11800050601bb0100050601a50100051c019f021325182622060b060a03090101020e050200000f97020100000f9302011f00470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block8 (.cons rankEight1155Head1291component_02Block10 (.nil)))
      22 1950 0x11b30200050601a502010000118b0700050601f50100050601f10201000010e7020109001610c20111b102000bad29dd09861ebfddebc3a512a69eda8ee308a8d3e392ad068cdfc8daa102e2f1a1868f01d4f793ea896fc4c19f9732d9a9a5b91eb5cbfcef0a91eed4a50989928cad08898da3cd038386848f02d8af8bef01e89d9c890193cb858b4db4b4832397e98d158ea5bb0b87bea506a1b889038285ad0180d78f72beef66b7872292ad228cab14be9b09a7f50688cf038da70194000601bc01e11ea1230bad06001a01bc01b00102000001070081000bb329e309861ecfed9a85bb12aff4dcb6bd08ad86c1a4b3068ffc9ee7bf02e4aceb8c9101d5e7d9edd76fffbba18932f48fa6a71ec5d5fdb10a979cd4bb098df7eab3088dafab930384d2ce9102d9e58eb101e997fbd769ffa0f945949cbd23aab5d312ee9f8509f0cd9b058687d579000501bb01819b9166ed9922a4b3228cab14c98509aceb0688cf038ef918000501bb0138ff1ea1220bb307001a01bb01a301010000118902000bbf29ef09861ef08bf789e712c3a0e185f108b5ebfdc8bf0696b5cb81fb02e7a3ff989501d7c8e5f4f370f5afa4ed33a9dba8831ee5e9feb50aa1f8d4e70997c3a6bf0895f3ba9f0387ebe29502dcd193b501eb8dbaf36aeeec9d45dd83f123cfcedf13828cd909fb80c7058bafe978000501bb0182a39567d9bd22c8bf228cab14ded909b6d70688cf03929d18000601bb01bb1ea1220bbf06001901bb01118802000501bb01f302000bc929f909861f8afaefa2e112d3b08fc88708bd95efe6c9069be5afedad02e9dccff7c301d984affaf571d7cffdab33d6affee51f80cfffa30aaaefffe1099fc298c9089d81c6e9038ac0ddc302df80c2a301ecda84f56bcbeafb4699da8723eecea91392d2df0a83d681058fe6cf72000601bb0194c368b3db22e6c9228cab14f0df09bef10688cf0394fb17000601bb01ed1ea1220bc906001a01bb01f20102000010ef02000bcb29fb09861f90aad48e9312d6cce5d5a508bed1b9eccb069ceef79cb702ea9b93a49901d9a9f1fc8f71eba3a8d133dfa7a9df1f85fdffb90aacd4d59309a18ee2cb089eb7c9ab038b84f69902dfbd98b901ed82fa8f6bdeb7c146a5eba523f4e7eb1395faad0a85b3f30590d7fd78000601b801ab9968c5e122eccb228cab14f4ad09c0c30688cf0395c117000501b80139f71ea1220bcb07001a01b801ee0100050982010bcf29ff09861f9b8a9de4f712dd8691efe108c1c8cdf8cf069f8285facb02eb9899fdc501d9f4f5fec37292c9ff9d33f195ffd31f90d9ffe50ab09dfff709a4a7f6cf08a1a3ceaf038c8da7c502e0b6c4e501edd4e4c36c83d0cd46be8de124819aef139cc9c90a88efd70592bad96f000601b801d8c568e9ed22f8cf228cab14fbc909c3e70688cf0396cd17000601b8018b1ea1220bcf06001a01b801e5010006039c01d12a8109861fa0ba82d0a912e0a2e7fcff08c38497fed106a08bcda9d502ebd6ddaa9b01da9ab7ffdd72a69daac333fa8daacd1f9687fffb0ab282d5a909a5f4c0d108a2d9d0f1038cd1c09b02e0f39afb01edfdd9dd6c969d9346ca9eff2487b4b1139ff1970a8acdc90593ac876e000501e40183ef9b68fbf322fed1228cab14ff9709c5b90688cf03979318000601e401951ea1220bd106001a01e401e1010100001702190e09191601012c030107100101100000006a0d012e051516010c22030e09020e28000a05ed010bd52a8509861fab99cca78d12e6dc9497bb08c5fbac8ad506a29edc87e902ecd3e483c701dae5bc829172cdc4818f348bfc80c11fa0e480a70ab5cc808d09a98dd4d508a5c5d5f5038dd9f1c702e1ecc7a701eecfc4916cbbb69f46e2c1bb2493e7b513a6c0b30a8e89ad05958ee36f000601b9019cc7699fff238ad5228cab1586b309c8dd0688cf03989f17000601b901a91ea1220bd506001a01b901d901000601b901db2a8b09861fbba8fae9a312f0b296bf9508caae8a9cdb06a5bbb2958702ee8fae89c901dbd68285df7388be838134a6e281af1fb0ee80e90abafa80a309adf3b2db08a9e7ddbb038fa6bbc902e3a2c9e901efcaa3df56000601b90186f59524a6b3fb13b0b79d0a93a3830597e2ed13000501b90184e0c969d691239cdb228cab15919d09cdd30688cf0399f118000501b9013ac71ea1220bdb07001a01b901cd01010000000be72a9709861fdbc7d7edcf1383de9b8ec908d393c6c0e706abf4deafc302f186c295cd01ddb78e8cfb73feb286e534dcae838b1fd18281ed0ac5d680cf09b7beeee708b2abecc70392bfcfcd02e68eceed01f1bfe2fb5d000501bc0147cfdcc924cbcd8713c4a4f10a9dd6af059d8b8114000501bc0185e8cd6ac2b523c0e7228cab15a6f109d7bf0688cf039d9518000601bc01831ea1220be706001a01bc01b501010000109f02000bf32aa309861ffbe6b4f1fb13978a9fddfd08dbf982e4f306b2ae8ac9ff02f3fdd6a1d101df989a949774f4a68ac93591fa84e71ff19682f10ad0b280fb09c18aaaf308baeffbd30395d8e3d102e8fad3f101f3b5a2970193b184dd4898c3fd24f0e69313d892c50aa889db05a2b39502d7808b0186f0d16baed923e4f3228cab15bcc509e1ab0688cf03a0b901d3e76ef93bbf1ea1220bf30bab0a8b0983038101e701a5694d372321150f0b0705030113109e010201bf00290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block14 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEight1155Head1291component_02Block2 (.cons rankEight1155Head1291component_02Block4 (.cons rankEight1155Head1291component_02Block6 (.nil)))))
      14 405 0x11a1020c0b01012e03061f0a0118120503130102011216000867018702070502180c0c1e0f02191809080601011013000b6b01ed021d0316020708361b1604070801070e1100054f01e501000f6f0108018901a10201020502180e09010e0856160e0a26191005119f020300001185020206020101150311050211075e1801012e0f0903143200052001f10201000010eb020f0909050117012d01010136070503020101120502000010e3020123000801010c01e301090b030101160215032d021909010e1602011213000701c401119f02000bb329e509861ed5a0e4a29d12b393d5e1ab08aec38fdae5069186c7a0b902e4ebdac8f701d68db6abe170939cbbbf32fd8cf8911ecb87e1d70a9982cb9d098fc5c4e5088dafab9303859796f702d9e58eb101e9c18de101949986954deb84cb23b0d3c5159d98c30b8fa59d06a4dfd7038495e50181b1f772fbb166ed9922a4b32292ad14c98509aceb0688cf038ef901d3e76ef938ff1ea1230bb30bad0a8b0983038101e701a5694d372321150f0b0705030113119e010201bd000b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1447,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2127 0xd08050f061a1912040101182704030110000601f4011c02230d2807190c0b01110205010e0f000b01e201f92ba5098614e7dce684c309bae4aeb0cd06f7f4a281c10393cc8fbaef01f29489a3a97eec84edf739d4829ad922cc81a9cf0bc480b8c50aa8c1eacd099a93a49903b895f8ef0388dbe1b302888d95a97885fe8754000501dc01dda7cf03000901dc018ce9ff03000601dc01abef74e7eb26f7f92280a717aeaf0e000701dc01c58b02000601dc01dd21f5210cf906001a01dc01d7010100000904020d0e04142b33010c010a0101011000000019040118080e02050c1a0201013d09020101122c000a118e010cff2bab098609bf95c5fa8b06fb8fe6bff703958797a8d901f384a7cbcf7fa6ea899139eedee19f22dc85d3f90bc9acc6d30aada5f08b099eb5abdf03b9e1fad9038a91e3f5028987c9cf78bdd0814f000501b301eee5f903000901b3018f98c903000501b30192efd9759dfd2789ff2280a717b9990f000701b301c6dd02000501b30140fb21f5200cff07001a01b301cf0101030007048f01cb02000d832baf098609c28bd5d5df06fda294949b039683f1f1f501f3cf9191937fce82f0cd3a80c790a322e6ddf0950bccf4d0870ab0bdf3df09a1a1b0e303bae9fbf5038b8b90a10289d9979378e2dbfd44cbb58925faba955a000901ac0190e2a503000601ac019cf575c2892796832280a717c0b50e000701ac01c7e902000601ac018f21f5200d8306001a01ac01ca010006048d01852bb1098609c3c6ddc3c906feabaafead0396c29f96c301f3f4c5f3f57fe1cfa4ab3a89bba7e522ec89fea30bced8d4e10ab289f5c909a2d7b3a503bbadfcc3038bc7e6b7028a81fdf578f5a1fb4e000501b00180a4a303000901b00191c79303000501b00193b3c375d48f279c852280a717c4830f000701b001c8af02000501b001419921f5200d8507001a01b001c7010005048b01ab02000d9d2bc9098609d58bbbe9c1078b99bcf885039caebecdeb01f7b5bf958d0181cce491933af4adc1fd23ac9ba7cb0be4898d990ac59a8bc109b3dfd1bd03c1de83eb03919ff0bf01f0dff6d97ad3e9e344cbb58926c69dcb12dab1b109e699ef059b81bb02d687870195c2eb77acd727e49d2280a717efab7b000701b101cef702000601b1019121f5200d9d06001a01b101aa01020000010700810ea702000da12bcd098609d881cbc595078dabeacca9039dab99978701f880a8dad10181f3fcf8cf3b8695f18123b6f3c3e70be7d196cd0ac8b28f9545000601aa01c2e6858704000701aa0199b98303000901aa01cbb19303000901aa01c1d0950195f0870185dbeb5b81a127f0a117f6c714000801aa018301000601aa01a521f51f0da106001a01aa01a601000602d101a32bcf098609d9bcd3b2ff078eb581b6bb039de9c6bbd501f8a5ddbdb3018287c9acad3b8f8a88c323bc9fd1f50be9b59ba70ac9fe90ff37000601a701c3aa85d504000601a701c1b6cbc904000901a701cf8bf903000901a701c293ff019686d50185f0815b81a127f6a317fa9514000701a701d0c902000601a701af21f51f0da306001a01a701a3010100000e9902000dad2bd909860793e2f3c99503a0a1a8f2db01f9e0e5ab9d0182e9c7af833bbbcefe8d23d6fc98bb0bf2a9b2e90ad1fa9a913b000601a401c5fe88db04000601a401adcbb38b04000901a401e1d1f703000901a401c4e7910196f7db0186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e121f51e0dad07001a01a40198010006048201b92be50986079a99fcc68103a397b8ceaf01fbc1a1fbe90183df91e5b73bf1888b9923f784ed8f0bfd81cf850adbc2a58d31000701bd01968caf03000601bd01aee7b59f04000901bd01f7f2db03000901bd01c7fe8d0197ffaf0187cdf35b81a128b8b918a1ef14000701bd01d6cb02000601bd019d21f51e0db906001a01bd018b010100001b121e1202010101180b050616060e1400070695010e8902000dbb2be70986079ba393b09303a3d5e5f2fd01fbe6d6decb0183f2de99953bf9fca2db23fcb0fb9d0bfee5d3df0add8ea6f736000601a101c9da8cfd04000601a101af81b5cd04000801a10118fbcdc104000901a101c8c1f7019895fd0187e2895b81a128bebb18a5bd14000701a101d79102000601a101a721f51e0dbb06001901a1010e88010200000dff02000dc52bf1098603a68dc8aa8301fda1deccb50184d4dc9beb3ca6c198a524978dc1e30c87d9eba10ae58ab089360006019e01ccae9083040007019e0183b7b3030009019e018e93bf030009019e01cb9589019987830188c6f75b81a128dcc518b7c3140007019e01d9ef020005019e0143d921f51d0dc507001a019e01fe01020000000dcd2bf9098603a886fdbcbb01feb7b1d7bd0185a38deae33cca91f6ad24acbdfa9b0c8ee9fe890aebbab7b1320006019801cebe92bb040006019801b0ebb8eb0400090198019cfed7030009019801cda4b10199e1bb018997cf5b81a128f4cd18c5fb140007019801dc870200060198018121f51d0dcd06001a019801f5010006019801d32bff098601ffa7cfffe30185ddf385fd3ce4eebcf324bcc2a4c50c94968c970af09ebcef250006019201d08a94a5040006019201b1b9b9f5040009019201a88f89030009019201ceefef019aa5a50189d4915b81a12986d318d0e5140007019201ddd90200060192019f21f51c0dd306001a019201ef0100050192010dd92c850986018698d8a1973cffcb83b924ccc6ceef0c99c29aa50af582c2ad0884eb9c8703d1d6968f02d6f989ad01b287baff5dc3f6f530ff81ab19b39fbb0daea3a3069e90bb03d0bbad019ae98f018a90d35b81a12998d918dbcf0d809706e6bb03dfab01edb37cad44bd21f51b0dd90ba70a8b0983038101e701a5694d372321150f0b07050301130de90101018f00330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1447,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block15 (.nil))
      34 2838 0x108302000c872ab3098620a68dbfddbb13b0bba69ebd08e7bdeebcb306bae98cdfbf02f7e9fa949101e1bfc9a5d7768f81e98935d8a3dea7209baf85b10adebaacbb09cdd582b308c98c94e70399f1d69102edd9b1cd01f5f7b3d75b000601bc0191f0a925a1cdd313f99ed10ab9b4cf05a9afd502ecdfe70188a3917282ad24a1872280a715e0d109f1df0688cf03a5f530000601bc01a31ea1220c8706001901bc011082020005098101f902000c8d2ab9098620b6979695c913ba8df3d9df08ebef8685f106be84d19df502f9a58281fb01e2afe7cdfd76c9e784a335f380a4ed20abb3afdb0ae3e6bac909d2b987f108cdae9cad039bbdd7fb02ef8fb48f01f6f1e7fd5a000601b901b6a48325b493d1148395bb0abecea505ac82e702ee95ad0188e6fb7282ad24b38d2280a715ebbb27000701b901a7c701d3e76ef93cc11ea1220c8d0e001a01b901f801000611c401912abd098620c0f2fabafd13c0c4fcd6cb08eee595e1c506c096fef29902faa1dccb9701e2fad193c176f0ffebdf3684e8d3f120b68bcbf70ae7aec3fd09d5d18bc508d09aa1b1039cc5d99702f088e0bb01f7c3b5c156000601b901cec6bf25c0c2a51489e4d70ac28a8905ade4f302ef8eb1018994977282ad24bf912280a715f2d727000701b901a8d302000601b901d51ea1220c9106001a01b901f101000611be01972ac3098620d0fcd0f38b13ca97ca91ed08f396adab8306c3b2c3b0cf02fbdce4b98101e3eaefbbe777abe586f9369fc59ab720c68ff6a10aecdad28b09dab5918308d4bca8f7039e91db8102f1bee2fd01f8bde9e756000501bd0149f2fa9925d388a31493dbc10ac7a3df05b0b88502f0c3f70189d8817282ad24d1972280a715fdc128000701bd01aaa502000501bd013cf31ea1220c9707001a01bd01e7010103000808f5019f2acb098620e6b499bdf313d785dc8bc508f982cce2ab06c7d79ed99702fdd699cbb901e580c2c6ef77fa96d5f136c395f8bf20dbc0aed90af3eae4f309e0e598ab08da94b2ff03a0a1ddb902f3b1bbd501f9e184ef56000601e001a3bf9125ebe5cb14a0f9f90ace9ba705b3fc9d02f2b5ff018ab2b97282ad24e99f2280a7168bf927000701e001acbd02000601e0019b1ea1220c9f06001a01e001d901010000020c0c11020401050b0180321402010e00000006070f0f2730270405010a23000a118e010ca32acf098620f18ffde3a713ddbce588b108fbf8dcbdff06c9e9ccadbb02fed2f494d501e5cbac8cb378a1afbdad36d4fea7c320e698caf50af7b2eea709e3fd9bff08dd80b88303a1a9ded502f4aae88101fab2d2b357000601b601bbe1cd25f8949f14a7c9950ad1d78b05b5dea902f3af83018adfd57282ad24f5a32280a716939527000701b601adc902000601b601af1ea1220ca306001a01b601d3010005078f01c702000cab2ad7098613eaaaf782890981e4fbf5a706ce8ea7d6830380cca9a78d01e6e0ff97bb78efe18ca536f8cf85cb20fbc983ad0afec3818f09eaada3a708e2d8c28b03a3b9e18d02f69dc0d901fbd5edbb54000501b6014aeca6c52690f1c714b4e7cd0ad8ced305b9a2c102f5a18b018bba8d7282ad258dab2280a716a1cd28000701b601afe102000601b601d71ea1210cab06001a01b601c601000501b601c102000caf2adb098613f0e1fffef50984db8bd0fb06d0a0d5aaa70381c983f0a901e7abe8dcff7996f9f3e1378ab7b4cf2186a19fc90b828b8ac309edc5a6fb08e5c4c78f03a4c1e2a902f796ed8501fca7baff54000601b60184c981269da09b14bbb6e90adc8ab705bb84cd02f69a8f018be7a97282ad2599af2280a716a8e927000701b601b0ed02000501b6013deb1ea1210caf07001a01b601c001000501b601ab02000cbd2ae909861487a2dfb3ef098ef8c2d1e106d7e0f591a50384fdc0f0cb01e9b1da90ad7aa090ddf337c8e4d99d21abd682ab0b8ec7abb909f8d9b3e108efbed8dd03a89de6cb02fabfc89f01fec58aad54000601b601d9c1d326c8c3c114d2cc8b0ae89bd505c19bf713000601b60185cb7282ad25c3bd2280a716c28b0e000701b601b4d702000601b601b11ea1210cbd06001a01b601aa01000504a301a502000cc12aed0986148dd9e8b0db0991eed2adb506d9f3a2e5c90385fa9bb9e701e9fcc3d5f17ac7a9c5af37dacd88a121b6ae9ec70b928fb4ed09fbf1b7b508f2aadde103a9a5e7e702fbb8f4cb01ff96d7f154000501b7014bf1e48f26d4f29514d99ba70aebd7b905c2fe8314000601b701b2e77282ad25cfc12280a716c9a70e000701b701b5e302000601b701c51ea1210cc106001a01b701a401000804a301000cc72af309861497acb5ebfd09969fe9f6f306dd8ee7a3ff0387b5a3a7d101eaece1fe977b828ee0c937f5a9cee721c6b2c8f10b97bbc2fb0a80d5bcf308f6cce5a703aaf1e9d102fceef78d0280918c9752000601b6019697e926e7b89314e392910af0f18f05c5d19513000501b6018df6d17282ad25e1c72280a716d4910f000801b601b501000601b601e31ea1210cc706001a01b6019b010100000f9902000cc92af50986149ac7faaab30997daf1e4dd06de97fe8e910387f3d0cc9f01eb9296e0f97b95db94a737fe9de6a921cbded6ff0b999fc7d50a82a1bedd08f882e7e903abb5ea9f02fdabcda30280b9f2f95a000601b601a2a98726edcfbd14e6b9df0af2cf8105c6c29b13000601b6018d9f7282ad25e7c92280a716d7df0e000701b601b7fb02000501b6013eed1ea1210cc907001a01b60198010200000f9302000ccd2af9098614a0ff83a79f099ad181c0b106e0aaabe2b50388f0ab95bb01ebdd80a6bd7bbcf3fbe338908695ad21d6b6f39b0b9ce7d1890a85b9c2b108faeeeced03acbdebbb02fea4f9cf02818bc0bd5a000601ba01bacbc326f9fe9114ed88fb0af68ae505c8a4a713000601ba01babb7282ad25f3cd2280a716defb0e000701ba01b98702000601ba01811ea1210ccd06001a01ba019201020000010700810f8b02000cd32aff098614aad1d0e2c1099f829989ef06e3c5f0a0eb038aabb383a501eccd9ecee37bf7d996fd38aae2dbf321e6bb9dc50ba293df970a8a9dc7ef08ff90f4b303ae89eda502ffdafc91028285f4e35e000601b301deff9d278cc48f14f6ffe50afba4bb05caf7b913000501b3018efea57290f92685d32280a716e9e50f000701b301bad902000601b3019f21f5210cd306001a01b3018a01020000000cd52b81098614aded95a0f709a0bda0f7d906e4cf878afd038ae9e0a7f301ecf2d3b1c57c8ba5cadb38b3d6f3b521ebe7abd30ba3f7e3f10a8be9c9d90980c6f6f503aecdedf3038097d2a70282aedbc557000501b3014ceb90bb2792dbb914faa7b30afd82ad05cbe8bf14000601b30194f372a2ff268bd52280a716edb30e000701b301bb9f02000601b301a921f5210cd506001901b3010f8702000601b301db2b87098614b7bfe2dc9909a4eeb8c19706e7eacbc9b3038ca4e895dd01ede2f1d9eb7cc68ae5f538ceb3b9fb21fbebd5fd0ba9a3f1ff0a90cdcf970984e8febb03b099efdd0381cdd4e90283a98feb50000601b3018fc49527a5a1b715849e9d0b829c8305cebbd113000501b3018fd8dd72d991269ddb2280a716f89d0f000701b301bcf102000601b301c721f5210cdb06001a01b301ff01000501b3010ce52b91098614c7c9b994a709ac95dfe6a906ed98bddc8d038edccacce301ef9df9c7d57da888e8cb38faf8afc52296c89cc30bb29889c10a98c9d8a9098bf78b8503b2edf2e30383fd83d70284f591d50192fd84814dcc9aab27c496891594e4a30b8af1bd05d2f0ef02d687870190c9e373b3af26bbe52280a7178aa30d809706e6bb03bfcf01edb37cad3ff921f5210ce50ba70a8b0983038101e701a5694d372321150f0b07050301130ef1010101b000410101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1447,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xf9502000521018d021f0202011107131d0f020301172d040410050f8b020300000f89020100000f812200050601f30100054f01d902150806010922031a09080501311102020202121500051801d10213021b0602042004150101360c04030110050200000ecd021b1503081411010119161a010c050ecb020300000ec93000050601ad0100050601a70100050601a501000506019b01000506018d020100000e8b02040d02021b14101f020101210d03180110050e89020300000dff2200050601f70100050601f1020100000deb02010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1447,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block17 (.nil))
      36 167 0x10ed0200050601e50100050601d70100053701c10217280a0c0c0b0605020a250111080e0510bf0203000010a902641103171f271b15030206040a012900073c01100100055a0110850200050601fb0100050601f30100050601e90100050601db0100051e01d502100b0116021c25041506110a090b010110050200000fc91900050601c10100050601ad0100050601a701000506019d020100000f9b02010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block16 (.nil))
      26 2314 0x32290a1830150316121b1c4801010e0000000f0801180f0909170b02033314020e21000b10cf01ab29d709861eafcebd818f129cc8d7e78908a4a18580a70689c2f2cd8302e1b5d7808d01d486cde6bb6f89c79da532bec3a4cb1ea5c1fcad0a8cc0d48f0984acaea70887d7a18b0381b9ba8d02d7f2b5d901e7a2bcbb0193b184dd4d8bbee923859cc7158391910b81d28f06a0aaef0380b9a70180938d72aad966a581228cab2280a714bacd09a6a30688cf038ce1018f000601bf01d71ea1230bab06001a01bf01bf0101000011bb02000bad29d909861eb4fcaf93e9129fe49ca5bf08a5dc8cee91068acc89b79502e1f484a4db01d4ac82c99d6f9d93d18332c7b7bc8d1eaaee8abb0a8ea4d8e90985f8b09108898da3cd0381fdbadb02d8af8bef01e7cba39d0193cb858b4d998bdf238bb3f11586ebf70b83cae906a1b8890380fd910180a9db72beef66b7872292ad2280a714be9b09a7f50688cf038da70199000601d301e11ea1230bad06001a01d301ba01020000070402010218150317016c09032127011500080dba0111ad02000bb329df09861ec58685cbf712a9b6e9e0e108aa8da4b7cf068de7cdf5cb02e3af8c92c501d59ca0f1c36fd7f8ec9d32e29482d31ebaf2b4e50a93d0e6f7098adcb5cf088dafab930383c9bcc502d9e58eb101e8c5d7c369d9edcd45949cbd239df9ef12ee9f8509f0cd9b0584a3d973000501b80180edc566ed9922a4b32280a714c98509aceb0688cf038ef918000501b80138ff1ea1220bb307001a01b801ac01000608d901bf29eb09861ee599b2bc9312bcdc84d7a508b2efd3cacb06949ed6f2b702e6a59bee9901d6fcddc28f70cdc3a2d13397cd8fdf1edafb89b90a9ea983930994a4c0cb0895f3ba9f0386e1c09902dcd193b501eabac08f6ac991c145dd83f123c385eb13828cd909fb80c70589c9fd6e000501b80181f59967d9bd22c8bf2280a714ded909b6d70688cf03929d18000601b801bb1ea1220bbf06001901b801119102000601b801c929f509861efffeed99d512cce5db8fb308ba96faefdd0699ccc9859102e8dcfea59f01d8b7e5aff971afc1a5a733c49285a91ef5d7cfff0aa79d9ad5099ca0c9dd089d81c6e90389b5c39f02df80c2a301ec86c1f96ba5efb74699da8723e1fabd1392d2df0a83d681058dff9b6e000601b801e69f68b3db22e6c92280a714f0df09bef10688cf0394fb17000601b801ed1ea1220bc906001a01b801fb01010000000bcb29f709861f85acdfacaf12d0819fcde908bbd282ddc7069ad5dfefa302e99babc9ed01d8dd9a92db71c38dd98533cd869ceb1efb83de8d0aa9819faf099deccbc7089eb7c9ab0389f9c3ed02dfbd98b901ecafa8db6bb8b5b546a5eba523e891e71395faad0a85b3f3058ef0a175000501bb0182fced68c5e122eccb2280a714f4ad09c0c30688cf0395c118000501bb0139f71ea1220bcb07001a01bb01f7010005099201ef02000bcf29fb09861f9088c3d1e312d6b8a8cad508bec892b99b069ce88dc3c702ea9886938901d9a883d89f71eaa6c0c133deeecbef1f85dbfaa90aacc9a8e309a184cf9b08a1a3ceaf038b81c58902e0b6c4e501ed80f69f6bddc1b146be8de123f4c0bb139cc9c90a88efd70590d2ad72000601bb01aa8968e9ed22f8cf2280a714fbc909c3e70688cf0396cd17000601bb018b1ea1220bcf06001a01bb01ee01000501bb01eb02000bd129fd09861f95b6b5e4bd12d9d3ed898b08c0839aa785069df1a4add902ead6b3b7d701d9cdb8bb8171fdf2f49f33e7e2e3b11f8b8888b70aaeadadbd09a2d0d18508a2d9d0f1038bc5c5d702e0f39afb01eda9dd816bf087af46ca9eff23fad7e5139ff1970a8acdc90591c3b372000601bb01c0d768fbf322fed12280a714ff9709c5b90688cf03979317000601bb01951ea1220bd106001a01bb01ea0102000010e302000bd52a8109861fa0929a89f112e08af685f708c2f9aa82d906a083d281fd02ebd38e80f301da98a280c572a58bdbdb33f9cb92b51f95e0a4d30ab1f5b6f109a5e8d4d908a5c5d5f5038ccdc6f302e1ecc7a701edfbaac56c9593ab46e2c1bb248786b913a6c0b30a8e89ad0593a5bf78000501b90183edf3699fff238ad52280a71586b309c8dd0688cf03989f18000601b901a91ea1220bd506001a01b901e2010005069d010bdb2a8709861fb09bf0c1ff12e9ddc3c19908c7aac1cc9706a39f96c0b302ed8e95eedd01db88c0a8eb72dff0f6f53494a7d8fb1fa5e4cefd0ab7a1c4ff09aaccda9708a9e7ddbb038e99c8dd02e3a2c9e901eef5deeb57000601bd0186f5952499ccb713b0b79d0a93a3830595f8d113000501bd0184b1dd69d691239cdb2280a715919d09cdd30688cf0399f118000501bd013ac71ea1220bdb07001a01bd01d50101000001070081000be72a9309861fd0af9db29b12fd82deb7dd08d08cf0df9306a9d69fbd9f02f084a5cab101dce8fcf9b773d5bbada934c9e0e6871fc5eda3d10ac1f9e19b09b494e59308b2abecc70391b1ccb102e68eceed01f0eac7b761000501eb0147cfdcc924bed8b313c4a4f10a9dd6af059b9ef514000501eb0185b9b16ac2b523c0e72280a715a6f109d7bf0688cf039d9518000601eb01831ea1220be706001a01eb01bd01010000121001061201181816011918020a050202020101140000000f0913052c0101010118170408010b02102e000a02fc010bf32a9f09861ff0c2caa2b71390a7f9aea108d8ef9ff28f06b08da8ba8b02f2fab5a68501dec9b9ca8374cb85e3dd34ff99f3931fe5f5f8a50accd1fdb709bddcf08f08baeffbd30394c9d08502e8fad3f101f2dfb08357000601bc0198c3fd24e3e4af13d892c50aa889db05a0c59902d687870186c1856baed923e4f32280a715bcc509e1ab0688cf03a0b930000601bc01bf1ea1220bf306001a01bc01a701010000109902000bfb2aa709862085fa92ed9f139d968ba7f908dedbbfa9b706b4b283e2d302f4f3eab8bd01dfdf8cd58b7599b7b2d535a2ead19b1ffba6b0dd0ad3e2909f09c48cf7b708c0c885db0396d9d2bd02eaedacc901f482cb8b0192fd848148c988f524fcc1d713e5b0fd0aaf81a305a489b102e9f4db01879bbd7282ad23fcfb2280a715cafd09e7f30688cf03a2d101d3e76ef93be71ea1220bfb0ba70a8b0983038101e701a5694d372321150f0b07050301131098010201bf002f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1447,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 234 0xf950200051f018d020e02090b14181404182d021006040e050f8b020300000f89020100000f812000050601f30100054f01d902200e0a0d34031c1804010c0204020e1100051801d1020a07560101010118140103070208030510050200000ecd020e03062609022903020116180311030510050ecb2e00052701c90100050601ad0100052101a902641b11182b010103181401030e07020210050ea71600052b01a501000506019b01000506018d020100000e8b0231011804100b0c05151b030510010e050e89020300000e812000050601f70100050601f1020100000deb02010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1447,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block20 (.nil))
      36 188 0x10ed0200050601e50100050601d90100053701c102110402291d0907040619181107010e0510bf0203000010a902191106192501030601390103040103041005020000103100056d0110850200050601fb0100050601f30100050601e90100053701dd02020d020118182e010d0c16021001070110050fdb020300000fd5020b09011b18161109071f090109100e050200000fc93200050601c30100050601ad0100050601a701000506019d020100000f9b02010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block19 (.cons rankEight1155Head1291component_02Block18 (.cons rankEight1155Head1291component_02Block21 (.nil))))
      16 137 0x11c3020f0505012e021602150201062307090c03011216000d6201121c0a160f0b07112e020204090a0e0f00086001950100050601ff010028600111c10207291d0201a236122f07010a0502000011bd0201000011af020b0303373a1a0902010f02080c0511ad0203000011933200050601fd0100050601f90201000010f1020109001d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1890 0x1d310105182a06180703080303010e00000006030217031007016c12120b0d1a15021023000b01d801832ba7098609bbadd4d59706f8aa82adb30393e4c6f1dd01f2a2ddddeb7ef3dbe1f539d7c0fdfb22ce8db1fd0bc4d9e5ff0aa991e39709a1a1b0e303b8b0cbdd038b8b90a102889d93eb788da0a54e000501d801dfcbfd03000901d80190e2a503000601d801b4dd75c28927968321e89f17c0b50e000701d801c7e902000601d8018f21dd200d8306001a01d801d701010000060600050cd9011b1e125a1009020309251a011200000002190217320230050b0302040c1d000b01dc01852ba9098609bce7d892d106f9b2b88dd50394a2c8869b01f2c7f883dd7f879aa6c339e0aeeecd22d3b5dbfb0bc6bcc9a90aaadcd4d109a2d7b3a503b8f49c9b038bc7e6b70288c5dddd789fd993449af09125e5b1fb56000901dd0191c79303000501dd0192cb9b75d48f279c8521e89f17c4830f000701dd01c8af02000501dd01419921dd200d8507001a01dd01d5010100001a0c1a07032e0119180705020501010410000000150510080118031513030218130502100403122c000b0af1019d2bc1098609cea081f489078697bd90ed039a8ad5fc8301f686b3cab50180f188ddeb3acad5b6a5239399d3e30bdbddf1a10abddfa68909b3dfd1bd03bf9fe28303919ff0bf01f0dff6d979fd83bb449af09126aaf9e312cd92f909dfa2a7059b81bb02d494ff0194d98377acd727e49d21e89f17efab77000701aa01cef702000601aa019121dd200d9d06001a01aa01b701000603fb01a12bc5098609d19488eefd0788a8a8d1b1039b86d8a4ff01f6d0e8969901819885e7873adcb197c9239deaa7df0bdfa3b7f50ac0f588fd37000701ad01a782ff03000701ad0190dcdb03000901ad01b9fdeb03000a01ad0191fd019585ff0185dbeb5b81a127f0a117f6c713000801ad018301000601ad01a521dd1f0da106001a01ad01b3010005059901b102000da32bc7098609d2ce8cacb70789b0deb1d3039bc4d9b9bd01f6f682bc8b0181abc4abd53ae59f889b23a392d1dd0be1869b9f0ac2bffab73b000601a401c0ead3bd04000601a401c0addad104000901a401bdd68103000901a401bfd5b701959cbd0185f0815b81a127f6a317fa9514000701a401d0c902000601a401af21dd1f0da306001a01a401b0010006059301ad2bd10986078edaeb92fd039dfadf9ff301f8b085f9c501828cfd82db3b91c4bbb523bddca3d30be9f48bf10acab6b1d931000601a401c3bce5f304000601a401adcbb38b04000901a401d08eef03000901a401c2a6d901968cf30186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e121dd1e0dad07001a01a401a501000601a401b92bdd098607958dadd4c903a0eee69ae701fa8fa3dcf1018381f49eaf3bc6d7dfa123ddce9fc70bf4c4dfed0ad3f7dab531000601a401c6d2c8e704000601a401aee7b59f04000901a401e69ff303000a01a401bbb5019793e70187cdf35b81a128b8b918a1ef13000701a401d6cb02000601a4019d21dd1e0db906001a01a4019701000605c301bb2bdf0986079695e3b4eb03a1ace7afa501fab4be82e3018395b2e2fd3bcfc5cff323e2f6c9c50bf6a7c3970ad5c2cbef31000601a701c79699a504000601a701af81b5cd04000901a701e9f88903000901a701c5feef0197aaa50187e2895b81a128bebb18a5bd14000701a701d79102000601a701a721dd1e0dbb06001a01a70195010100000e8b02000dc52be90986079bbff0969503a3e2ed95db01fbeec1c09d0183f6ebba833bfbeb838d23fdc09bbb0bff95b3e90addb983913b0006019e01c9e8abdb040007019e0183b7b3030008019e0118fcb0f7040009019e01c8d09101989adb0188c6f75b81a128dcc518b7c3140007019e01d9ef020005019e0143d921dd1e0dc507001a019e018a01020000000dcd2bf1098603a5daf1e7d301fd83aad7e50184c4e5ccbb3c9fa2c5d52492e1c3b30c86a0c1910ae3e4c8f932000601da01cbf6edd304000601da01b0ebb8eb04000901da018b91cf03000901da01caddf90198f4d3018997cf5b81a128f4cd18c5fb14000701da01dc8702000601da018121dd1d0dcd06001901da010e8101010000030401010213160805130e01040518180c06040101011600000002020202010101010119120402184828050201050c072f021839000a02bd010dd32bf7098603a794f5a58d01fdf2f9c9bb0184ffa19aa53cb9ec97cb24a2dac1ad0c8bc8eb8f0ae8c59da72c0006019801cdc1df8d040006019801b1b9b9f5040009019801969a91030009019801cca8a70199b88d0189d4915b81a12986d318d0e5140007019801ddd90200060198019f21dd1d0dd306001a019801fb0100050198010dd92bfd098601fee2c8bb910185b9dce88f3cd4b5e9c124b2d3bfa70c90f1958d0aeda5f1d507ff9391ff03cf8cd0c702d586b0d501b287baff5d81dedd30dcabc319a1a2d30da4e8fb0699dbd303cdf2d50199fbc7018a90d35b81a12998d918dbcf0d809706e1d303dfab01ec8b7bd544bd21dd1c0dd90b9f0a8b0983038101e701a5694d372321150f0b07050301130df501010195002b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block23 (.nil))
      30 2520 0x60687019f2ac3098620cf998de0cb13c98f88a0ad08f2d8a6d4c306c38582e08f02fbc88cf1c101e3debaf7a777a5a4fbb9369ccafdf720c4acfee10aec8effcb09d9f1bac308da94b2ff039dfb93c102f3b1bbd501f8b0a5a756000601bc01a3bf9125d181e314a0f9f90ace9ba705b092c502f2b5ff0189d0c171b1d524e99f21e89f168bf927000701bc01acbd02000601bc019b1ea1220c9f06001a01bc01e901000507b401e302000ca32ac7098620d9eda7a39f13cfc1cae1f908f5ccadcfb706c595eea0d302fcc48f9abd01e4a8efc38b77cca284d536aea6df9b20cefdd2dd0aefd4c69f09dd879db708dd80b883039f82b4bd02f4aae88101f981b98b5a000601b301bbe1cd25dda7d714a7c9950ad1d78b05b1f3b113000501b30189fdbd71b1d524f5a321e89f1693950f000701b301adc902000601b301af1ea1220ca306001a01b301e201000607ae01ab2acf098613dca6cfe59108fbb4bbc59f06c9b7c5a1db02febc93ecb501e5bdd8dad3789a9c978d36d1dea1e320e49efad50af6dfd3c709e3b2e39f08e2d8c28b03a190f6b502f69dc0d901faa3e0d350000501db014aeca6c525f5f3bf14b4e7cd0ad8ced305b5b58914000501db018ad7b571b1d5258dab21e89f16a1cd0f000701db01afe102000601db01d71ea1210cab06001a01db01d501010000233a07080c0308012d050a0d0c0000000601012d0c0f0b0c061003131d22000d0bd001af2ad3098613e2d992a6dd08fea8c2c09306cbc8b0e29f02ffb89695b101e6888da6b778c199a0a936e3ba838720eeefced10afaa59a9b09e6c8c69308e5c4c78f03a29897b102f796ed8501faf4f4b750000601b70184c981268299b314bbb6e90adc8ab705b795f513000501b7018b84b171b1d52599af21e89f16a8e90f000701b701b0ed02000501b7013deb1ea1210caf07001a01b701cf0101000001070081000cbd2ae1098613f989fb8ca70988bedaeea906d383a9848d0382ea9ea4e301e88cc5afd579c9cf80cb37a1bb97c5219489f4c30b86d8d1c109f1d4e0a908efbed8dd03a5f1cae302fabfc89f01fd90f9d55b000601b301d9c1d326ad9e8914d2cc8b0ae89bd505bda8ef13000601b301a1e371b1d525c3bd21e89f16c28b0e000701b301b4d702000601b301b11ea1210cbd06001a01b301b9010006049c01c12ae5098613ffbcbdcdf3098bb2e1e99d06d59494c4d10383e6a0cddf01e8d6f9fbb979f0cc89e737b396f8e9219edac8bf0b8a9e989509f4eac39d08f2aadde103a6f8ebdf02fbb8f4cb01fde28db950000501b6014bf1e48f26b9c3fd14d99ba70aebd7b905bf89db14000501b6018ccedf71b1d525cfc121e89f16c9a70f000701b601b5e302000601b601c521dd210cc106001a01b601b3010005049c01ab02000cc72aeb0986148988a1b0a5098fe0eca1cb06d8adb5e5b70385a0a48b9901e9c6c8ed8f7aab87d7d137cde0cadf21aed3c6b90b8fc6c29309f9cb97cb08f6cce5a703a8c3dd9902fceef78d01fedbeb8f54000601b3019697e926cbfceb14e392910af0f18f05c1dafd13000601b301929971b1d525e1c721e89f16d4910e000801b301b501000601b301e321dd210cc706001a01b301aa010006049c01c92aed0986148ca1c2d18b09919aefdf8506d9b5ebc5d90385dea59fd701e9ebe393817abec69c9f37d6cebbb121b3fbf0b70b91a9a5bd09fb96898508f882e7e903a987add702fdabcda301ff84b58150000601b301a2a98726d28fe514e6b9df0af2cf8105c2cbb313000601b301a8d771b6db25e7c921e89f16d7df0e000701b301b7fb02000501b3013eed21dd210cc907001a01b301a701000605fd01cd2af109861492d48592d709948ef6d9f906dbc6d7869d0386daa7c8d301eab697dee57ae5c3a5bb37e8aa9cd521beccc4b30b94eeec9109feabebf908faeeeced03aa8eced302fea4f9cf01ffd5c8e550000601b601bacbc326deb5d914ed88fb0af68ae505c4ac9f13000501b6018dd5d371dae725f3cd21e89f16defb0f000701b601b98702000601b6018121dd210ccd06001a01b601a101000502e9019902000cd32af70986149c9fe8f5890998bd8192a706dedff8a783038894ab868d01eba5e6d0bb7b9ffef3a53882f3eecb21cec5c2ad0b9a97968f0a838cc0a708ff90f4b303abd9c08d02ffdafc910280cfa6bb54000601b301deff9d26f0eec714f6ffe50afba4bb05c6fdc113000601b301998d7290f92685d321e89f16e9e50e000701b301bad902000601b3019f21dd210cd306001a01b3019801000507b1010cd52af90986149fb98a95ef0999f784cfe106dfe8ae87a50388d2ac9acb01ebcb80f6ad7bb3bdb7f3388be1df9d21d3edecab0b9bf9f9b90a84d7b1e10980c6f6f503ac9d90cb038097d2a70280f7f0ad51000501e1014ceb90bb26f781c114faa7b30afd82ad05c7edf714000601e101afcb72a2ff268bd521e89f16edb30e000701e101bb9f02000601e101a921dd210cd506001a01e10195010100000f020202161d160c05020202020118170b0f120000001201030d0d10080c2231011602010e2a000a05d7010cdb2aff098614a984edf8a1099ea58f888f06e381cfa88b038a8cafd88501ecbacfe8837bedf985dd38a6abb19321e3e6eaa50ba1a2a3b70a89b8868f0984e8febb03ade882850381cdd4e90281f1ce8351000601b3018fc4952789baaf15849e9d0b829c8305cabf9913000501b3018ef38572d991269ddb21e89f16f89d0f000701b301bcf102000601b301c721dd210cdb06001901b3010f8d01010000000ce52b89098614b983949c9f09a5c7a0bbb106e8abdc89b5038cc2b5bebb01edf4d3a5bd7ccfb1dce338d2d0e4ad21feb0bc9b0baa9094890a91aebdb1098bf78b8503b0ba94bb0383fd83d70283bcbfbd01929582c94dcc9aab27a899911594e4a30b8af1bd05cef1a771000501b5018fe3bb73b3af26bbe521e89f178aa30f000701b501bfcf02000501b5013ff921dd210ce507001a01b501ff010100000ee502000cf92b9d098614d8ffe0e49b09b48bc3a1f506f2fff5cc890391aec18ba701f0e8daa0b17e92a38aef39ab9bcae122b3c3e0870bbbebf5ad0aa19babf5099a93a49903b5deb9a70388dbe1b30286d2a2b177b183ff5e000501b501c2ce8703000901b5018ce9ff03000501b50191c4a774e7eb26f7f921e89f17aeaf0f000701b501c58b02000601b501dd21dd210cf906001a01b501e4010200000edd02000cff2ba3098614e2cbc4c6cd09b8b9cddaa306f69996ecef0392e8c4c8e101f1d8a992877eccded8d939c5e59cd722c3bcde810bc1949fab0aa5fc80a3099eb5abdf03b7a9aae1038a91e3f50287cc808777e8aec9449af09125d4808112cd92f909dfa2a7058f98c902d494ff019287e1759dfd2789ff21e89f17b9990d809706e1d303c6dd01ec8b7bd540fb21dd210cff0b9f0a8b0983038101e701a5694d372321150f0b07050301130edc010201b800390101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block24 (.nil))
      30 2431 0x131503182d020109020e0a0b000a14ee010bbf29e309861ecfb4a9a0eb12afd2cbfa8d08acf6ffcee3068ff0eed3af02e4a7d59aa101d5e4ccdcc76ffdeb9e9932f3b0df971ec59d9fc10a9789dfeb098de6f4e30895f3ba9f0384ccfca102dcd193b501e994cac769fddc8945dd83f123a9f48313828cd909fb80c70585fea56f000501b8018199a167d9bd22c8bf21e89f14ded909b6d70688cf03929d18000601b801bb1ea1220bbf06001a01b801a301000601b801c929ed09861eea86e987bd12bfd0f29e8b08b49991828506959afbb4d902e6dddb80d701d79ed09a8170dfa3f59f339fd692b11edfe6f1b70a9ff7d0bd0995ddac85089d81c6e903879f8ed702df80c2a301eadfbc816ad9f8af4699da8723c8d2e51392d2df0a83d681058ab0b36e000601b80189d768b3db22e6c921e89f14f0df09bef10688cf0394fb17000601b801ed1ea1220bc906001a01b8018d01000608e101cb29ef09861eefb0f5e8e712c2ea93bef108b5d394bfbf0696a3b194fb02e79bdc959501d7c3eabff370f2e2b9ed33a8c483831ee58f9bb50aa1dab3e70997a89dbf089eb7c9ab0387e2df9502dfbd98b901eb8885f36aecb19d46a5eba523cee5df1395faad0a85b3f3058ba0e96e000601bb01a09568c5e122eccb21e89f14f4ad09c0c30688cf0395c117000501bb0139f71ea1220bcb07001a01bb018901010000118102000bcf29f309861efa858fabbb12c99cd680bd08b8c79bbab30698b49cd5bf02e897debe9101d88e9f8bd77199dfc38933ba9fe4a71eefdfefb10aa59ffabb099abe80b308a1a3ceaf0388ea809102e0b6c4e501ebd999d76b91a2f946be8de123db8bd3139cc9c90a88efd7058d81d578000601bb01cd9168e9ed22f8cf21e89f14fbc909c3e70688cf0396cd17000601bb018b1ea1220bcf06001901bb01118002000508f901fd02000bd129f509861effaf9c8ce512ccb5f7a1a308ba819ef7ed0699bcd2b5e102e8d5dfd2cf01d8b3b9b1c971ad9e87d733c38dd4f91ef58899af0aa782dde5099c88f1ed08a2d9d0f10389add0cf02e0f39afb01ec81e3c96ba3dbe746ca9eff23e19ecd139ff1970a8acdc9058df28b72000501b90182e3cf68fbf322fed121e89f14ff9709c5b90688cf03979318000601b901951ea1220bd106001a01b901fc0100050ab6010bd529f909861f8a83b5cfb912d2e8b9e2ef08bcf5a5f2e1069bcdbdf6a502e9d1e1fbcb01d8fdedfdad71d49b90f333d4e9b69d1effd8edab0aaac8a4b9099f9ed4e108a5c5d5f5038ab4f1cb02e1ecc7a701ecd2f7ad57000501bd0146e2c1bb23edc4c113a6c0b30a8e89ad058fd2f714000601bd0190cb699fff238ad521e89f1586b309c8dd0688cf03989f17000601bd01a91ea1220bd506001a01bd01f301000a01bd01db29ff09861f9a81dbf3b712dcb49dc5a108c1a3b0ab8f069ee6df978b02eb8be5b98501d9edbcef83728ed6dedd33efb388931f8fd1eba50aaff0ceb709a3ffa98f08a9e7ddbb038bffe38502e3a2c9e901edccd58356000601bd0186f59523fffdaf13b0b79d0a93a3830592a49913000501bd0183d48569d691239cdb21e89f15919d09cdd30688cf0399f118000501bd013ac71ea1220bdb07001a01bd01e70101000001070081000be72a8b09861fb9fea8bbb312efcbe58a8508c9ffc59beb06a599a1d8d702edffecb3f901dbccdad2af7383cdfab134a4c6abff1fafc3e7990abac1a2b309adc0d1eb08b2abecc7038f95c5f902e68eceed01efc090af61000501b90147cfdcc924a4ef8b13c4a4f10a9dd6af0597c6dd140005038b0184daf96ac2b523c0e721e89f15a6f109d7bf0688cf039d9518000601b901831ea1220be706001a01b901cf01010000000bf32a9709861fd9faf583af1382e3accee908d2dbda8cc706abcbe49aa302f0f3f3aeed01ddabf8b5db73f8c5968534d9d9cfeb1fcfb5e38d0ac591f6af09b781fac708baeffbd30392aba8ed02e8fad3f101f1b3cbdb5d000601d20198c3fd24c9e0e713d892c50aa889db059ce9a102e882d30185e1ed71b1d523e4f321e89f15bcc509e1ab0688cf03a0b930000601d201bf1ea1220bf306001a01d201b7010100000e0103010a0d01182e010108340d0e140007068b0110a902000bfb2a9f09861fefa3a888d7138fc8b1d28108d8c3e882af06afedbb9bab02f2ebf880e501dec0e1cda374c6bfa8bd34fd9192b31fe4d78b850acc9d83d709bdadc0af08c0c885db0394b9eae502eaedacc901f2d5f3a35b000501bc0148c988f524e2accf13e5b0fd0aaf81a305a0aaf902d494ff0186bbe571b1d523fcfb21e89f15cafd09e7f30688cf03a2d101d3e76ef93be71ea1220bfb3d001a01bc01a801000501bc019302000c872aab0986208f9ff4d0d313a2dff996e508e19ffcf38b06b69ffddcf702f5dffefbd901e09fffb0cf75bbb6c49135b2a4b69f2084c986f90ad6edd7d309c6eee98b08c98c94e70397cfcdd902edd9b1cd01f4c9aecf5a000601bc0191f0a925879eab13f99ed10ab9b4cf05a5cdbd02ecdfe70187c2d971b1d524a18721e89f15e0d127000701bc01a5f502000601bc01a31ea1220c8706001a01bc019201020000108902000c8d2ab10986209f9e9af4d113acabdcf99708e5ce87abb906b9b99efddd02f79a82b99301e18fcea2a575f5f291fb35ccee88952094c284f30adc9681d109cbcfbdb908cdae9cad03999abf9302ef8fb48f01f5c38ca560000601b901b6a4832599d799148395bb0abecea505a89edf02ee95ad0188869371b1d524b38d21e89f15ebbb27000701b901a7c702000601b901c11ea1220c8d06001a01b901880100050393010c912ab5098620a9f2b4b7a513b2de9fbae308e8c28ea6ad06bbca8abea102f89684e28f01e1da82ee89769cef9b9735dec9e9b9209f92d8ef0adfdbc8a509cee5a0ad08d09aa1b1039aa1e08f02f088e0bb01f694a08957000601da01cec6bf25a5fd8d1489e4d70ac28a8905a9ffcb02ef8eb10188b38f71b1d524bf9121e89f15f2d727000701da01a8d302000601da01d51ea1220c9106001901da0110810101000006020800060101011813057817011404160e070501160f000701c1010ff702000c972abb098620b9f0dadba313bcaa839d9508ecf098dedb06bee3abdf8702f9d0889fc901e2c9d1dfdf76d7aae98135f993bbaf20af8bd6e90ae583f2a309d3c5f4db08d4bca8f7039becd1c902f1bee2fd01f78dfddf01929582c949f2fa9925b8b5fb1493dbc10ac7a3df05acd0ed02f0c3f70188f6c971b1d524d19721e89f15fdc10d809706e1d303aaa501ec8b7bd53cf31ea1220c970b9f0a8b0983038101e701a5694d372321150f0b07050301130ff6010201ba00350101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0xfa302000506019b010005060105018a010f8f020d0c0c0d181f1001061e0c05070d11000540010f810200050601e70100050601df0100054a01d9020f0604010101210f181730010d080202101300051601d702091f3d04300101040808020101021000061601b90218050714191b111f0e0a0607080f000640010eb50200050601b30100050601a701000506019901000506019701000506018d020100000e83020100000dfd0223011810270a0303010c310206040e050200000df702012500430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block26 (.nil))
      36 164 0x10ff0200050601f70100050601e90100050601d10100050601bb0100051d01ab02020118073e031602100703170c0510a902030000109518000506018b0201000010830700051f01f9020f0a0102300b140f0e0c1a0f07010e050ff7020300000feb1a00050601e50100050601d70100051a01d1022201190c1e15041d1d0a02080c050200000fbb1500050601b50100050601ad020100000fa902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1439,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 209 0xfa302000506019b010005060105018a010f8f02150205041606220a1818150309040301070112050200000f811c00050601e70100050601df0100054c01d9020e0402020101010d191a0811031c180908020204141700051401d7020a0f030420043731090a02040c0f00051601b9020f04072c0413100602190a1b07090e050200000eb51700050601b30100050601a701000506019901000506019701000506018d020100000e83020100000dfd02042506101d020205010118210b02010210050200000df702012700430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1439,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block28 (.nil))
      36 187 0x10ff0200050601f70100051d01eb0223180d040403200d030d0a020c0510e91200052301d10100050601bb0100051d01ab020d2311020201090c1d0511030c0510a902030000109518000506018b0201000010830700051d01f902120a10014e2c05090d0101010c050ff7020300000feb1800050601e50100050601d90100052201d102150a190a0c26080101010118180907010302010214050200000fbb1d00050601b50100050601ad020100000fa902010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block25 (.cons rankEight1155Head1291component_02Block27 (.nil)))
      17 865 0x11df0203031504301c02300a0706020c0511dd1300054101d50100050601d10100053b01c102012a05190f0202020201060c17070d0a0101120502000011a7021204012a01051204010e0506013c0c01100511a502030000118f36000506018b0201000011830208000d06c3011206b70105052f17170101151b09040d0c0d000704d90111dd02000ba729cb09861e8fbb9090f31289a3bcf0c5089bbed5edab06838be9d09702debfc7a4b901d2a69195ef6e93fce6f132898a97bf1e85b9a7d90a81e8b7f308fae4a3ab0884eb9c8702fea1b6b902d6f989ad01e5add3ef0192fd84814cb9f1a522e090cb14ecf0ad0af5fdf3069e90bb02fda2ab7f8bb97282ad6680f52280a721e89f14b3b109a2ff0688cf038bd50193000601be01c31ea1230ba706001a01be01dc0102000011d302000bab29cf09861e9a8fa9d3c7128fd5ffb291089eb2dce89f06859cd590db02dfbbc9cdb501d2f0c5e1d36ebaf9f08d329ae5f8e31e9089fbd50a85adfec708fdfa869f0887d7a18b02ffa8d7b502d7f2b5d901e5fee7d30193b184dd4cd4f7f122ecb6bf14f4a0d90af9ecc706a0aaef02fea99f7fb8b572aad966a581228cab21e89f14bacd09a6a30688cf038ce10198000601b701d71ea1230bab06001a01b701d201020000000bad29d109861e9fb9b6b4f11292efa0d2f7089fece0a5d90686a58af0fd02dff9cae1f301d395e087c56eceb8b4db32a3d3e9b51e95b2a5d30a8790e1f108ffc4f7d908898da3cd02ffeca7f302d8af8bef01e6a7b1c568d7dcab44efe8e322f2c9b912e4a89b09ebb3c504fe8abf02d494ff7fcef366b7872292ad21e89f14be9b09a7f50688cf038da70191000601e001e11ea1220bad06001a01e001cd01010000150310070243020218190d0c0c0000001304310c0309090d0121100315010e24000a01bf010bb329d709861eafb7dcd8ef129cbb84b5a908a49aeade870689beac91e302e1b3ce9fad01d485aef99b6f88f482c532be9dbbab1ea5aba3cd0a8cb98bef0984a5cc87088dafab930381b799ad02d9e58eb101e7a18f9b698f86f545949cbd238582a712ee9f8509f0cd9b0580dbe102d494ff018092ad66ed9922a4b321e89f14c98509aceb0688cf038ef901d3e76ef938ff1ea1220bb30b9f0a8b0983038101e701a5694d372321150f0b070503011311bf010101b500110101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2566 0xf9902000cdb2af90986149e98d6ada70999ae8ffda906dfb2f28f8d0388ba85a9e301ebbcb6b2d57babebddcb3888a5aac521d1e399c30b9ba188c10a8487efa90984e8febb03ac82cfe30381cdd4e90280e7fcd555000601ba018fc49526f4cd8915849e9d0b829c8305c7c1ef13000501ba018ea6e372d991269ddb21d69916f89d0f000701ba01bcf102000601ba01c721cb210cdb06001a01ba019801020000010700810f8b02000ce52b83098614ae8eb8c29909a0ccb0fb9706e4da92ebb3038aeee5d3dd01ecf5d6cbeb7c8cf0b3f538b4b38bfb21ec9ed3fd0ba48a9bff0a8bfa8997098bf78b8503aed3addd0383fd83d70282b281eb0191c781bf4dcc9aab27939bb71594e4a30b8af1bd05cbf1d177000501b2018f96dd73b3af26bbe521d699178aa30f000701b201bfcf02000501b2013ff921cb210ce507001901b2010f8a0200050499010cf92b97098614cdf9fcebfd09af88f2f6f306efa8d4a3ff038fd8a6a7d101efe896fe977dcef9e0c9398ccecee722a195c8f10bb5dcc2fb0a9bdebcf3099a93a49903b3f4e9d10388dbe1b30285c68c9776f1a8b955000501b201aecaf103000901b2018ce9ff03000501b20190f6d174e7eb26f7f921d69917aeaf0f000701b201c58b02000601b201dd21cb210cf906001a01b201ef0100050499010cff2b9d098614d7c0d1abdb09b3b4d3c2b506f2c09b8ec9039191c6c0e701f0d7aaa6f17e899694af39a78a89a122b18685c70bbb8281ed0aa0bcccb5099eb5abdf03b5beeee7038a91e3f50286bfa8f177a8b5bf55000501b501bff3c703000901b5018f98c903000601b501b9e7759dfd2789ff21d69917b9990e000701b501c6dd02000501b50140fb21cb210cff07001a01b501e701000505be01e302000d832ba1098614ddefdf80ef09b6a793f4e106f4cff580a503928d86d1cb01f1a1b797ad7eaffeb6f339b8dcb09d22bbd183ab0bbec5d6b90aa3d0d6e109a1a1b0e303b6c5c7cb038b8b90a102879091ad77cd93c358000501b201cbb9ab03000901b20190e2a503000601b201e6cb75c28927968321d69917c0b50e000701b201c7e902000601b2018f21cb210d8306001a01b201e201000606e301852ba3098614e187a5ebb909b7e0b48df706f5d7e1f9930392cae6d9fd01f1c6bdcfcb7ec3b2c89539c1c5c3db22c0f6c29d0bc0a7c0df0aa59adbf709a2d7b3a503b788f3fd038bc7e6b70287b8c5cb77dfc2c543f6bcb725d19c9d5c000901ad0191c79303000501ad0191fcfd75d48f279c8521d69917c4830f000701ad01c8af02000501ad01419921cb210d8507001a01ad01df01000601ad019d2bbb098609c98fb6bbff0782b5fda3bb0398afe7bed501f5838af2b30180aca497ad3aabb3adc32380b8b4f50bd5bdbca70ab89399ff09b3dfd1bd03bdb188d503919ff0bf01f0dff6d979bbf6dd43f6bcb72696bef512c39c8f09da88d1059b81bb02d2dfb9019489d577acd727e49d21d69917efab77000701aa01cef702000601aa019121cb200d9d06001a01aa01c101010000000da12bbf098609cc81f6eeab0784c5d795970399aba7cfb901f5cd97e2ef0180d38cb9f13abd85d4bf238b83b2d90bd98190f30abba7a4ab3e000701ad01b7e1b903000701ad01aa97bd03000901ad01acf7ad03000a01ad01a3ab0194b6b90185dbeb5b81a127f0a117f6c713000801ad018301000601ad01a521cb1f0da106001a01ad01bd01000505d001bb02000da32bc1098609cdbb9787c10785cdc48e850399e987d7eb01f5f29e9b8d0180e6c0cb933ac5eee7fd2390a8f1cb0bdae2fb990abcf1a9c13b000601ad01befb8deb04000601ad01bfc785f704000901ad01b0cdc703000901ad01bde6c10194cceb0185f0815b81a127f6a317fa9514000701ad01d0c902000601ad01af21cb1f0da306001a01ad01ba010200000eaf02000dad2bcb098609d4d9b885af078af4e4eaab039c9de881e501f7abbeb4a30181c7c5a1bd3af1fcc9b323aae4ac850be3cc8ed70ac4e3c3af41000601a401c1cbebe504000601a401adcbb38b04000901a401c2fcc903000901a401c0b6af0195bce50186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e121cb1f0dad07001a01a401ae010006049d01b92bd709860791a3f2bfbf039f90a8b49101f989e585d70182bbfe89893ba6f3bea723cac5a5b10bee978cbb0ace9fe2b331000601d201c4dff69104000601d201aee7b59f04000901d201d981e503000901d201c3c9b30196c3910187cdf35b81a128b8b918a1ef14000701d201d6cb02000601d2019d21cb1e0db906001a01d201a101010000770613182601030102031404180513140005140117171a181002030101011d25030201011011000a07cd010dbb2bd909860792abdfb8ad039fce88bcc301f9aeebbdf50182cfb29aab3bafdcd1e523cfeae4a30beff8f6e10acfe9e7c932000601a701c5a3a2c304000601a701af81b5cd04000901a701dcd7ff03000901a701c48cc90196d9c30187e2895b81a128bebb18a5bd14000701a701d79102000601a701a721cb1e0dbb06001a01a7019f01000502c5019502000dc52be309860797d38094d303a282e8e6bd01fae88bd78b0183b0b6f0d53bdbeab39b23eaa69edd0bf8e28a9f0ad7dc81b7350006019e01c7f480bd040007019e0183b7b3030009019e01ef8781030009019e01c6dcb70197c9bd0188c6f75b81a128dcc518b7c3140007019e01d9ef020005019e0143d921cb1e0dc507001a019e019401000504fb010dcd2beb098603a3f9e9888501fbfca5b8830183fe87b5dd3bff8f819323ffbc9aa50bffe9b3b70ade84968f2c000601a101ca81b28504000601a101b0ebb8eb04000801a10118fddfe904000901a101c8e98f0198a385018997cf5b81a128f4cd18c5fb14000701a101dc8702000601a1018121cb1d0dcd06001a01a1018b010100000e8502000dd32bf1098603a5b389a19b01fcebb8e0dd0184b8a3e9c33c99cabbcd248facd6fb0c858ef2a90ae2e2a5d135000601a101cbcbb79b04000601a101b1b9b9f504000901a10188e2b703000901a101cab2d10198e69b0189d4915b81a12986d318d0e514000701a101ddd902000601a1019f21cb1d0dd306001901a1010e8402000501a101ff02000dd92bf7098603a6eca9bab101fddacc89b70184f2c09da93cb485f687249f9d93d10c8ab4b19b0ae7c0b5932f0006019b01cd95bcb1040007019b0187baff030009019b0193e585030009019b01cbfc930199a9b1018a90d35b81a12998d918dbcf140007019b01dfab020005019b0144bd21cb1d0dd907001a019b01fe010200000df902000ddf2bfd098601fec9dfb2910185acdcd18f3ccec1b0c124af8dd0a70c8fd9f08d0aec9ec4d507faf18ab903cedfc1c702d3d0ae9301b2d5bc895cd08ccb30c2ab95199ee7d30d9ddd9d0696b48503cdc5d50199ecc7018acd955b81a129aadf18e6b90d809706de8503e0fd01eb8d7b9337fd21cb1c0ddf0b990a8b0983038101e701a5694d372321150f0b07050301130df80102019e003f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block31 (.nil))
      26 2266 0x602f601912aaf09862098d1fff4c313a8b199c5f508e3e7e8d9fb06b890b397a702f6cda2f3a901e0e1c891ff75dde2dee135c1f2d9cf208df882c90ad9fdabc309c9d4affb08d09aa1b10398c6e5a902f088e0bb01f590efff56000601b901cec6bf2592899b1489e4d70ac28a8905a793cd02ef8eb10187eaa970f59324bf9121d69915f2d727000701b901a8d302000601b901d51ea1220c9106001a01b9018d01010000000c972ab5098620a8c7e289b513b1f7ee85d308e893c9a5bd06bba7fa81f102f886c38cbf01e1d0dbbad97697ff92c735dcae9489209de8bf9f0adfa2eab509ceb2bfbd08d4bca8f7039a90eabf02f1bee2fd01f68a8cd95d000501bd0149f2fa9925a4b89d1493dbc10ac7a3df05a9e3bb14000501bd0188adbf70f59324d19721d69915fdc10f000701bd01aaa502000501bd013cf31ea1220c9707001901bd0110830101000001070081000c9f2abd098620bde4e4facd13bed689affb08edf8ca8a9506bfc7ade5a902f9fdc3ae8701e2e4f59bd176e5cfd7cf35ffd2e28120b2febae70ae6aa93cd09d4dad49508da94b2ff039c9e9c8702f3b1bbd501f7abddd162000601bc01a3bf9125bcf6f514a0f9f90ace9ba705ada3a313000601bc01878770f59324e99f21d699168bf90e000701bc01acbd02000601bc019b1ea1220c9f06001a01bc01f501000504fe01ef02000ca32ac1098620c8b3a6b39913c58597858f08f0eb8abcc106c1d787d78502faf983beeb01e3af828c8d778cb7fa933691a588fd20bdc9b8cb0ae9ede89909d7eedec108dd80b883039da4f4eb02f4aae88101f7fcc68d5a000601e301bbe1cd25c996a114a7c9950ad1d78b05af839713000501e30189b3eb70f59324f5a321d6991693950f000701e301adc902000601e301af1ea1220ca306001a01e301ee0102000005131119061503181b0608020512000501f7011404311001130403030119180c0d0e000c01e501ab2ac9098620ddd0a9a4b113d1e3b2afb708f6d08ba19906c5f6bbbabd02fcf083e0b301e4c39bed8577da88bf9b36b4c9d6f520d2dfb4930af0f591b109de96f39908e2d8c28b039fb2a6b302f69dc0d901f99e978556000501df014aeca6c525e1d4f914b4e7cd0ad8ced305b2c2ff14000601df018db370f593258dab21d69916a1cd0e000701df01afe102000601df01d71ea1220cab06001a01df01e101010000650e021b18180b0b010105131613070110000000180e04060c0705760229070f0926000d04cb01af2acd098613d892c084cb08f9c2cbd3c506c88695ac9902fdebc3f19701e58da8ddc17880f0e1df36c69bfdf120ddaab1f70af4b8e5fd09e1aafdc508e5c4c78f03a0b8ff9702f796ed8501f9eeffc150000601b60184c98125edf4a514bbb6e90adc8ab705b4a2f313000501b6018aba9770f5932599af21d69916a8e90f000701b601b0ed02000501b6013deb1ea1210caf07001a01b601db01000504cb01c502000cbd2adb098613eeb7afeed10983d3ad83df06cfbd8ffa9b03819be4abf501e790d5e7937988dddacd3783fc86a32182b0ea950b80e5ce8709ecb1a1df08efbed8dd03a490b5f502fabfc89f01fc89ed9354000601b601d9c1d32698e1ff14d2cc8b0ae89bd505bab2c913000501b6018bd6f570f59325c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b601c401000504cb01bf02000cc12adf098613f4e6bdc3e50986c5edb68b06d1cce9ebf7038297a4bcd901e7dae2d7cf79afc5fd913795cead9f218cfbe7f90b84a9a2d309efc5ac8b08f2aadde103a5978ed902fbb8f4cb01fcdad5cf54000501df014bf1e48f26a581ab14d99ba70aebd7b905bc92bd14000601df0183d970f59325cfc121d69916c9a70e000701df01b5e302000601df01c521cb210cc106001a01df01be01020000042514120c0703010118130503130102100000000501030401151b090c036e1240010e28000a078f010cc72ae5098613fead9283c3098af1ce81cd06d4e4b0d6c10383d0c4d5ef01e8c9f680a979e9e2b0f737b089e7d9219ceca4cf0b89cee1c509f4a3bbcd08f6cce5a703a6e193ef02fceef78d01fdd3f2a951000601b6019697e926b7b0ad14e392910af0f18f05bee2ab13000601b601c6ef71a4d525e1c721d69916d4910e000801b601b501000601b601e321cb210cc706001a01b601b5010005049f01b302000cc92ae709861481c4d8ee8d098caaee9ae306d5ec9dcfaf03848ea4dea101e8eefcb8c779fd96c29937b8f2fb9721a291e3c10b8bb0cbeb09f5edc0e308f882e7e903a7a4c0a102fdabcda301fdfca6c754000601b601a2a98726bdc08314e6b9df0af2cf8105bfd2a513000501b6018cdda171b6db25e7c921d69916d7df0f000701b601b7fb02000501b6013eed21cb210cc907001a01b601b2010200000fad02000ccd2aeb09861487f3e6c3a1098f9daecd8f06d7fbf7c18b038589e4ef8501e9b989a9837aa3fee4dd37cac5a29321acdce1a50b8ef4a0b709f981cb8f08faeeeced03a8ab998502fea4f9cf01fecd8f835a000601b301bacbc326c9dfaf14ed88fb0af68ae505c1b29913000601b3018a8571dae725f3cd21d69916defb0e000701b301b98702000601b3018121cb210ccd06001a01b301ac01000502e9010cd32af109861491babb82ff0993c98f98d106db93beabd50386c385889b01eaa89cd1dd7ade9b98c337e580dccd21bccd9dfb0b9499dfa909fddfdad108ff90f4b303a9f59e9b02ffdafc9101ffc6abdd51000601b601deff9d26dc8eb114f6ffe50afba4bb05c4828713000601b601cd9b7290f92685d321d69916e9e50e000701b601bad902000601b6019f21cb210cd306001a01b601a3010100000fa102000cd52af309861494d281edc9099582afb1e706dc9baba4c3038780e590cd01eacda389fb7af1cfa9e537ede9f08b21c1f2dced0b95fbc9cf09ffa9dfe70980c6f6f503aab8cacd038097d2a701ffeedffb0191c781bf4ceb90bb26e29e8714faa7b30afd82ad05c4f28102d2dfb9018de3cd72a2ff268bd521d69916edb30d809706de8503bb9f01eb8d7b933fa921cb210cd50b990a8b0983038101e701a5694d372321150f0b07050301130fa0010201b900310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block32 (.nil))
      29 2493 0x20010215040810140202182f01020d040511000904df0111dd02000bad29cb09861e8fa79bedd7128997c3f581089bb99eefaf068387ebfcab02debddfcfe501d2a58696a36e93b3ffbd3288e98bb31e85a5ba850a81e1e8d708fadeadaf08898da3cd02fe9fb9e502d8af8bef01e5acbca3689feced44efe8e322dff9cf12e4a89b09ebb3c504fbb5f973000501ba018ae566b7872292ad21d69914be9b09a7f50688cf038da717000601ba01e11ea1220bad06001a01ba01dc01000501ba01cf02000bb329d109861e9f9cfe82c91292de98b4df089fe4ffbaf106869fb2e6f502dff6ffe8fb01d39499befd6ecdd0b3a332a3a4c5ed1e9595f6db0a8787a7c908ffbcbcf1088dafab9302ffe9befb02d9e58eb101e6a5d8fd68d6f9f345949cbd22f2a8d112ee9f8509f0cd9b04fe85e702d2dfb97fcdfb66ed9922a4b321d69914c98509aceb0688cf038ef9018e000501bb0138ff1ea1220bb307001a01bb01ce010005069901b302000bbf29dd09861ebf88c2acad12a5ebc1b49b08a8bcc0d1f5068ccec0bc8902e2e9c09ba701d4f2c090b16fc2899aef32d89bbae11eb4f6f0870a91d2a5ad0988f8dbf50895f3ba9f0382fdc9a702dcd193b501e89892b169c593ff45dd83f1239786d513828cd909fb80c70583a5c372000501ea0180d4a767d9bd22c8bf21d69914ded909b6d70688cf03929d18000601ea01bb1ea1220bbf06001a01ea01b201020000240810150201171004022f0d04070102011600051601030808020201181503181701260a150102011213000a10c4010bc929e709861ed9cce5f9eb12b5e1a3c98d08afdae1cfe30691f5e198af02e59ea0c5a101d6abe0a9c770a38df1993384a99c971ecfb2aac10a9abbb8eb0990eaf5e3089d81c6e90385cea7a102df80c2a301e9e297c76aa0ff894699da8723b5d5831392d2df0a83d6810587d5a56f000601b801c4a168b3db22e6c921d69914f0df09bef10688cf0394fb17000601b801ed1ea1220bc906001a01b8019b01010000000bcb29e909861edef486d69112b8f8eab3d708b19481e8f90692fdce919d02e5dc80cdd301d6d0e6e1e570b6c282bb338d92afd51ed4d7e9b30a9c9da3910992b4faf9089eb7c9ab038691d3d302dfbd98b901ea8acbe56ab3ae8b46a5eba523bbe4d91395faad0a85b3f30588c59f75000501bc0181dad368c5e122eccb21d69914f4ad09c0c30688cf0395c118000501bc0139f71ea1220bcb07001a01bc019701010000118f02000bcf29ed09861ee9c2c88edd12bfa7f888eb08b486c29ba506958da882f902e6d7c0deb701d79af3d2a170ddaaa4ff339ee4d6d11edfa2e7970a9fe0f7dd0995c985a508a1a3ceaf038798acb702e0b6c4e501eadbb4a160000601bc01be8de123c88485139cc9c90a88efd7058aa59313000601bc0187b768e9ed22f8cf21d69914fbc909c3e70688cf0396cd17000601bc018b1ea1220bcf06001a01bc018e01020000118b02000bd129ef09861eeee9e8eb8312c2bfbef3b508b5bfe2b4bb06969594fbe702e795a0e6e901d7bffa8abf70f0deb6a133a7cdea8f1ee4c8a6890aa1c2e2830997938abb08a2d9d0f10387dbd8e902e0f39afb01eb83e8bf60000601bd01ca9eff23ce93db139ff1970a8acdc9058b958d13000601bd019de968fbf322fed121d69914ff9709c5b90688cf03979317000601bd01951ea1220bd106001a01bd018a010203000707c2010bd529f309861ef9b8aaa3cf12c8eeccc8c908b8b2a2e6e70698a4eeedc302e890e0f7cd01d88a86fafb7197c6d8e533b9a0918b1eef93a3ed0aa586b6cf099aa794e708a5c5d5f50388e2b1cd02e1ecc7a701ebd4d0fb57000501bc0146e2c1bb23dab38713a6c0b30a8e89ad058cf58114000501bc0182cacd699fff238ad521d6991586b309c8dd0688cf03989f18000601bc01a91ea1220bd506001901bc0111810101000010f502000bdb29f909861f89ae8cb8c112d2b5a188a708bcde83b2a9069bbcb5d88d02e9ca8190e301d8f99aa3d571d1e38ccb33d3dbcbc51eff83e0c30aaaabf5c1099f85a4a908a9e7ddbb038aacb6e302e3a2c9e901eccdedd561000601d40186f59523ece28913b0b79d0a93a383058fc4ef02d2dfb901838de369d691239cdb21d69915919d09cdd30688cf0399f130000501d4013ac71ea1220bdb07001a01d401f401020000050a1c132402011817010c050401010210160008068801dd02000be72a8509861fa999d0e2a512e5c2ca87e308c5b5c4c9ad06a1ebc3ada102ecbcc1c38f01dad7c0f58972c69bf4973488d2c0b91f9ee4d9ef0ab4f6f3a509a8c1c3ad08b2abecc7038dc0c18f02e68eceed01eec0a7895a000501bc0147cfdcc92491c08d13c4a4f10a9dd6af0594e4cb02e597c70184948f70f59323c0e721d69915a6f109d7bf0688cf039d9531000601bc01831ea1220be706001a01bc01dc0102000010c502000bf32a9109861fc985958c8912f8cff3879f08ce8d85e0b106a89ad182b502efaf81f5bb01dcb5e7c6bd73bad4dbe334bdc9b5ad1fbec5d39b0abfc1f18909b1fde2b108baeffbd30390d4cbbb02e8fad3f101f0b2e0bd60000601b90198c3fd24b69e9113d892c50aa889db059a84a702e882d301859abb70f59323e4f321d69915bcc527000701b901a0b901d3e76ef93bbf1ea1220bf30e001a01b901c401000504cc010bfb2a9909861fdea297fda11385ae8eb1c708d3f286c58906acba84e5ed02f1a682978301ddca81a7b57488a5a0eb34e0ee83a51fd3dbcee30ac6c99aa109b8a5f78908c0c885db0392e1fd8302eaedacc901f1d4b1b557000501bd0148c988f524cedce913e5b0fd0aaf81a3059dc48f02e9f4db0185f48370f59323fcfb21d69915cafd28000701bd01a2d102000501bd013be71ea1220bfb07001a01bd01b50101000001070081000c872aa509861ffe8ddca7851398bbb7b18308dcc9c7dc8d06b2e992bb8102f498c2c9af01dfa8a7f8e974fcde88b73595e4f8991ff3bcc88f0ad194988509c1e2968d08c98c94e70395f687af02edd9b1cd01f3c6eae961000601d60191f0a924f3baed13f99ed10ab9b4cf05a2e3eb02ecdfe70186faaf70f59324a18721d69915e0d127000701d601a5f502000601d601a31ea1220c8706001a01d6019f01010000070202020318300c0c6013053a0e061002011218000701c101109502000c8d2aab0986208e83bebbf713a2828bf0e108e0f5a8a7cf06b680d9a5cb02f5d1e2e2c501e097bba1c375b6fabc9d35b0a0b2d32083ad84e50ad6b9d6f709c6c0a5cf08cdae9cad0397c08cc502ef8fb48f01f4c087c30191c781bf49b6a4832585e9ef148395bb0abecea505a5b3d902ee95ad0187bdc570f59324b38d21d69915ebbb0d809706de8503a7c701eb8d7b933cc11ea1220c8d0b990a8b0983038101e701a5694d372321150f0b07050301131094010201ba00330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 157 0xfa50200050601a301000506019b020100000f8d02161a0413012a03030603080304010e050f8b020300000ef12000050601e90100050601e30100050601e10100050601c30100050601bf0100050601bd0100050601b10100050601a30100051e01a10209010830300302012c020f050501010110050200000e9519000506018d010005060187020100000e81020100000dfb02010f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block34 (.nil))
      37 205 0x11830200050601f70100052301df02120b0619140102012d021212060716011200052f01dd0100052f01c70100050601b70100050601a101000523019702070a0501011701131d1727031305040201011205109502030000108f0201000010852400050601f70100050601f10100053201e3021c08121730061916010e040501021000061601dd021a0c0c1104690b370204060b010f00072201c70100050601c10100051c01b702041331081b09041e1206070704010e050200000fb5020100000faf02011f00490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1433,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 157 0xfa70200050601a301000506019b020100000f8d021505021810080d0b1104031514041306010212050f8b020300000ef12400050601e90100050601e50100050601e10100050601c30100050601bf0100050601bd0100050601b10100050601a30100051a01a1020128381b1206050b010501020c050200000e9515000506018d010005060187020100000e81020100000dfb02010f00430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1433,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block36 (.nil))
      37 265 0x1185022318061212051911160108010c0511831300052301f70100052301df02360f01020612181815031812040202141200054401dd0100052701c70100050601b90201000010a302260b0231150101191810020301010101100510a11c00051d0197021903181502012e01191105050e0103010102120510951800051701910204081a18110402172b0402020c05108f0203000010851800050601f70100050601f10100053801e30229070a0c0218250202071808100801020c02121500051801dd02040202072a12045e0c09050131090f01101300051e01c70100050601c10100051801b70207072620023a16010f010a050200000fb5020100000faf02011b00490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block33 (.cons rankEight1155Head1291component_02Block35 (.nil)))
      20 688 0x12830200050601ed0100053b01e30212041a110d1011020401011603180d090201121500053d01df02260e0c35072909040902030101010101100511dd0203000011d11c00050601b50100051c019d021c1707180c070202112c010901020e05020000119917000506019102010000118d020109001b01010b03a1019f29bd09861dea94b6e7cd11f2f2d48afb0891a8bdbf9505fbd0f1aea902db8dbf958701d0a1d98cd16d8bc786cf31cb8983811de09f81e709f5b580cd08efd8899507ff9391ff02fac8838702d586b0d501e391ced101929582c94bdb9a9b22b58bf514d387930ae8bacd0699dbd302f9ca957dee8771b1d565b8dd21e89f21d69914a4f9099cb70688cf0389bd018e000601bb019b1ea1230b9f06001a01bb01ff010005039d010ba729c509861dffb1b9d8e511ffd0efb5a308978dbea3ed05fff0a591e102dd84bfb6cf01d1b5f2edc96dd997cbd731eeadd0f91df5b4fdaf09fcbca9e508f6809ded0884eb9c8702fcd5b4cf02d6f989ad01e4b39fc90192fd84814c918ac322cdcacd14e1dffb0af093e5069e90bb02fbd6ed7ec7cf7282ad6680f52280a721d69914b3b109a2ff0688cf038bd5018f000601e201c31ea1230ba706001a01e201eb010100000418082e583a022103010b010c000000050102010f0a140403018901020a0936011027000a01be010bab29c909861e89fffb91b11285fffd8ab70899fffed6990681ffff83bd02ddffffc7b301d1ffffde856dffffee9b31fffff7f51dfffffb9309fffffeb108f994a8990887d7a18b02fddc8db302d7f2b5d901e5848885688dbdeb44e3d7c522d9e9f912e180cd09e9d5d304fac5ff02d2dfb97ef4b366a581228cab21d69914bacd09a6a30688cf038ce101d3e76ef938d71ea1220bab0b990a8b0983038101e701a5694d372321150f0b070503011311e1010101b4000f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block39 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block22 (.cons (rankEight1155Head1291component_02Block14 hcut01) (.cons rankEight1155Head1291component_02Block13 (.cons rankEight1155Head1291component_02Block12 (.cons rankEight1155Head1291component_02Block30 (.cons rankEight1155Head1291component_02Block29 (.nil)))))))
      19 148 0x11df02120c172c0711020201181a0210070e0511dd1500053e01d50100050601d10100053801c3020303010501260101801a18210705040e0502000011a70217081502190607041f0f160102010701100511a502030000119133000506018d0100052a0183010022420111b30200050601a502010000118b0700050601f50100050601f10201000010e902010900230101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2397 0xce52aff098614a6eba68695099da591a5db06e2a3e282870389e1db8cc901eca183badf7be0c4ee8138a09fa6af21e092e3e90ba086a1a30a88acbbdb098bf78b8503adb9bec90383fd83d70281d5d8df01919380e34dcc9aab27859cfb1594e4a30b8af1bd05c9f1ed6b000501b5018ee3c973b3af26bbe521ca95178aa30f000701b501bfcf02000501b5013ff921bf210ce507001901b5010f91020005049c01f702000cf92b93098614c6cbba9be909abdcbdafc706eceebe89a3038ec9bf8fed01ef92bfbcdb7da288ef8538f89ba6eb2294f6e48d0bb1d2a1af0a988b9dc7099a93a49903b2d989ed0388dbe1b30284e8d2db76c6ebb558000501b501a19e8d03000901b5018ce9ff03000501b50190c2ed74e7eb26f7f921ca9517aeaf0f000701b501c58b02000601b501dd21bf210cf906001a01b501f6010005049c01ef02000cff2b99098614d08ed9ef8f09b086d7b2c106f084f3a5850390829d90eb01f081ab8a8d7ddc90bc933992cda6fd22a4e1cacb0bb6f5ee990a9ce7d4c1099eb5abdf03b4a2c6eb038a91e3f50285e1c48d76fde4e358000501b201b2c0cb03000901b2018f98c903000601b20185eb759dfd2789ff21ca9517b9990e000701b201c6dd02000501b20140fb21bf210cff07001a01b201ee010006049601832b9d098614d6bbc4a6d309b2f893b4bd06f293ec8cf10390fdb191bf01f0cb9dbdd97e82eaefc739a499a78922afa8e49f0bbab8a1b50a9ffacebd09a1a1b0e303b5a8efbf038b8b90a10286b28fd977a2b5d754000501b501be829f03000901b50190e2a503000601b501b2bf75c28927968321ca9517c0b50e000701b501c7e902000601b5018f21bf210d8306001a01b501e901000509d101e702000d852b9f098614d9d1f9c2b509b4b0f1b5bb06f39ba8c0e70391bafb91e901f0f096d7bf7e969889a139acffa78f22b4ccb1890bbc99bb830aa1c48bbb09a2d7b3a503b5ec83e9038bc7e6b70286dab5bf77b4de9143de99fb25c3e38960000901af0191c79303000501af0191c8e975d48f279c8521ca9517c4830f000701af01c8af02000501af01419921bf210d8507001a01af01e6010200000ec902000d9d2bb7098609c5d9d9c1a306fff4fdafef03979df395e101f4abc58d877ffeb6bdd93a96c7a7d722f3f7cb810bd1a7eeab0ab4b5e7a309b3dfd1bd03bc91f7e103919ff0bf01f0dff6d97990c3c958000501ad0188ed8103000901ad019b81bb03000501ad0193d4e177acd727e49d21ca9517efab0f000701ad01cef702000601ad019121bf200d9d06001a01ad01c8010006089401a12bbb098609c8cb95c39f078283f697db0398998796b501f4f5b7c0d30180a590f18d3aa893a7e322febee4d50bd4eaa1c70ab7c8e19f09b6cbd6c103bd98a0b50392999ceb01f1a8de8d79b594bd43de99fb2694aed512bcccf309d6cced059ccb9702d1e6b5019481b577d0e327f0a121ca9517f6c777000801aa018301000601aa01a521bf200da106001a01aa01c301000601aa01a32bbd098609ca83f3c49d07838bb2cbd10398d6d196df01f59ab0dab90180b8be8ae73ab0f9a7e92383e2b1bf0bd6cbbb950ab9929e9d37000601aa01bddbb4df04000601aa01bf82cdbb04000901aa01a7f2cb03000901aa01bcc79d019497df0185f0815b81a127f6a317fa9514000701aa01d0c902000601aa01af21bf1f0da306001a01aa01c101000602f201ad2bc7098609d19fc9c9930788b0e0cf9f039b8ac398b101f6d38edbb7018199a08ba93adcf7a887239e94b1d10bdfb1bb9b0ac181cf9337000601c801c0ab9ab104000601c801adcbb38b04000901c801ba9b8503000901c801bf9693019587b10186d4ef5b81a12894ad188c9b14000701c801d3a702000501c80142e121bf1f0dad07001a01c801b501010000180c3c1a053107060f010a000000111a050369221a12080d09010c20000a08f4010db92bd30986078eddcb86e3039dfbff9aad01f8b0e5f69b01828dafa5c53b91dba8ab23bde9fecd0be9f8d4ef0acababd8732000601a401c3be94ad04000601a401aee7b59f04000901a401d098b103000a01a401a88701968dad0187cdf35b81a128b8b918a1ef13000701a401d6cb02000601a4019d21bf1e0db906001a01a401a701000603ef01bb2bd50986078fe587bad9039eb9c99ad701f8d5df90810182a0dcbf9f3b9ac1a8b123c38dcbb70bebd9eebd0acc83fa8531000601a701c481a8d704000601a701af81b5cd04000901a701d3eda303000901a701c2eb850196a3d70187e2895b81a128bebb18a5bd14000701a701d79102000601a701a721bf1e0dbb06001a01a701a501000503e9019b02000dc52bdf098607958ab5bea703a0edbb9ca901fa8ebd90ff018381bebfe13bc6bfa8cf23ddbfcbc90bf4bfeec30ad3f3aafb35000601a401c6d18ea904000701a40183b7b303000901a401e695dd03000901a401c5b9fb019793a90188c6f75b81a128dcc518b7c314000701a401d9ef02000501a40143d921bf1e0dc507001a01a4019a01000504fe010dcd2be709860799a8a78dff03a2e3e39dd101fba2a1f8970183cef3a6c93be9d7a8e723f2cdfef10bfbc4d4fb0ada999ef3320006019e01c8dddfd1040006019e01b0ebb8eb040009019e01f4e9a5030009019e01c7c5f30197ecd1018997cf5b81a128f4cd18c5fb140007019e01dc87020006019e018121bf1e0dcd06001a019e019101010000000dd32bed098603a49cc19ecf01fc918dc5c9018488faf3d73c8489a8f92482b8e5af0c80e8a1e50adef5d5ed32000601a101caa79ccf04000601a101b1b9b9f504000801a10118ffe7fb04000901a101c98eed0198afcf0189d4915b81a12986d318d0e514000701a101ddd902000501a101449f21bf1d0dd307001a01a1018b010100000e8502000dd92bf3098603a5d59f9fcd01fcfff992fb0184c382c0e53c9ebba98b2492a3cbed0c868beecf0ae3d28ce7350006019b01cbf0d9cd040007019b0187baff030009019b018ae6d1030009019b01cad7e70198f2cd018a90d35b81a12998d918dbcf140007019b01dfab020009019b011d0dd9030019019b010e84010200000dff02000ddf2bf9098601fdeee4e0ad0184fd8a8df33cb8eda99d24a28eb2ab0c8bafbbb90ae8aec3e107f88585b503cdba96cb02d2d781e701b2d5bc895caf80bf30b180a11995e5a70d998089069499d103cca0e10199b5cb018acd955b81a129aadf18e6b90d809706dbd103e0fd01eab97ae737e921bf1c0ddf0b950a8b0983038101e701a5694d372321150f0b07050301130dfe0102019f003b0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block40 (.nil))
      29 2240 0xc972ab10986209d81e6fdc113ab818acba708e580beffa906b980ae998d02f78094ffe301e1808cccd575ede283cb35c995a4c52092a6afc30adbb7bac109cafaf1a908d4bca8f70398fea5e302f1bee2fd01f5b296d558000501b90149f2fa9925978f891493dbc10ac7a3df05a7efef14000501b90187fce370cce724d19721ca9515fdc10f000701b901aaa502000501b9013cf31ea1220c9707001901b901108b02000511f7010c9f2ab9098620b2979f8bf913b7dadfbaaf08eae3b783a106bd9e9fe8e502f8f6bd818b01e293f1b3ed76bb96eab335ecada4dd20a7b4e2eb0ae2bca0f909d1a0e5a108da94b2ff039b8af78b02f3b1bbd501f6d3aded57000601d401a3bf9125afc58114a0f9f90ace9ba705abaeb713000501d40188d68b70cce724e99f21ca95168bf90f000701d401acbd02000601d4019b1ea1220c9f06001a01d401fd0101000002020201161a28030301011d0e050c0d1016000804cb01f702000ca32abd098620bce1fb939513be87c9f1f308edd4f3859d06bfad98d0d102f9f1d181df01e2dde3e7b976e1f19de735fdf9a4e920b1fbfcbf0ae5fed49509d4b3df9d08dd80b883039c919fdf02f4aae88101f7a3f9b95a000601bd01bbe1cd25bbdffd14a7c9950ad1d78b05ad8ddb13000601bd0182df70cce724f5a321ca951693950e000701bd01adc902000601bd01af1ea1220ca306001a01bd01f601000808e801000cab2ac5098620d1f7b3a1cd13cae19ee0fb08f3b7eb899506c3cb8aa0a902fbe7f9838701e3f1c8ced177afa684cf36a191a58120c78aafe70aed83bacd09dad9d39508e2d8c28b039e9df18702f69dc0d901f8c590d158000501bc014aeca6c525d495f514b4e7cd0ad8ced305b0cca314000501bc0189dc8770cce7258dab21ca9516a1cd0f000701bc01afe102000601bc01d721bf220cab06001a01bc01e90100050a9801e302000caf2ac9098620dcc28fa8e913d18e8998bf08f6a9a78b9106c5da83889502fce38d83db01e4bbbb829d77d680b88336b2dda58d20d1d1c9bb0af0c5ede909ddeccd9108e5c4c78f039fa499db02f796ed8501f995dc9d5a000601cc0184c98125e0b0f114bbb6e90adc8ab705b2abc713000501cc018a88db70cce72599af21ca9516a8e90f000701cc01b0ed02000501cc013deb21bf220caf07001a01cc01e201020000102c1701181818180e01010302040e1400070aa6010fcd02000cbd2ad7098613e7aafddaed0980b6b9928306cd8ea9f3cf03809293868101e6be8bb6e778ddbcebf936f0a7a5b720f6cae3a10afceea18b09e8eef88308efbed8dd03a2faa88102fabfc89f01fbafe4e755000601b601d9c1d3268b8fa314d2cc8b0ae89bd505b8b98513000601b601a58170cce725c3bd21ca9516c28b0e000701b601b4d702000601b601b121bf210cbd06001a01b601cc010200000fc702000cc12adb098613edd7e892b10983a7f593ff06cf9da2dbbb03818da786d501e787fdeab37984979fad3781f3a5c3218191fcf50b80b0d4a709ec81f1ff08f2aadde103a480d0d502fbb8f4cb01fc80b0b35a000501b3014bf1e48f2697aa9f14d99ba70aebd7b905ba98a914000501b3018bd1d570eec325cfc121ca9516c9a70f000701b301b5e302000601b301c521bf210cc106001a01b301c601000604a701c72ae1098613f79b87e5d70987d28f96f906d2b3d7f79d0382c68587d301e7f6e9b7e579be9eecbb379ca5a5d52190fce3b30b85d4a19109f0dea8f908f6cce5a703a5ca8dd302fceef78d01fcf9a1e550000601ba019697e926a9d2d914e392910af0f18f05bce79f13000601ba0194d371a4d525e1c721ca9516d4910e000801ba01b501000601ba01e321bf210cc706001a01ba01bd010103000701ba01bb02000cc92ae3098613fab1bd81b909898aed97f706d3bb94ab93038383cf87fd01e89be2d1cb79d1cc869537a58ba5db2196a0b09d0b87b5badf09f2a7e5f708f882e7e903a68da1fd02fdabcda301fda1c7cb54000601ba01a2a98726afe09714e6b9df0af2cf8105bdd6f113000601ba01aafd71b6db25e7c921ca9516d7df0e000701ba01b7fb02000501ba013eed21bf210cc907001a01ba01ba01020000010700810fb502000ccd2ae709861480dea7b8fd098bfca999f306d5ca8d92ff0383fee388d101e8e5d5859779f8a6b9c937b6d7a5e721a0e7c9f10b8af7edfb09f5badff308faeeeced03a793cad102fea4f9cf01fdf293975e000601b301bacbc326bbfb9314ed88fb0af68ae505bfb69513000501b3018cd7d171dae725f3cd21ca9516defb0f000701b301b98702000601b3018121bf210ccd06001a01b301b401020000000cd32aed0986148aa1c78ca30990a6c39ced06d8e0c2aee10385b7c189cf01e9d4c0d2c97ab2ae86d737d189a5f921b0d2b0af0b909bbae509fa9796ed08ff90f4b303a8dd87cf02ffdafc9101feeb84c957000601b601deff9d26cea3cd14f6ffe50afba4bb05c2858b13000601b6019acf7290f92685d321ca9516e9e50e000701b601bad902000601b6019f21bf210cd306001a01b601ab010100000fa902000cd52aef0986148db7fca8850991dfa19deb06d9e7fee2d70385f58b89f901e9f9b9ecaf7ac5dba0b137d9efa5ff21b5f5fd990b91fcd4b309fbe0d3eb0980c6f6f503a9a09bf9038097d2a701ff93aaaf5a000501df014ceb90bb26d4b18b14faa7b30afd82ad05c2f4dd14000601df01b0f972a2ff268bd521ca9516edb30e000701df01bb9f02000601df01a921bf210cd506001a01df01a80102000014011b0c0c2704320303100203010e00000010030302181206150d0706010a0e1e131028000a01ba010cdb2af509861496fb9bfbab099689bba0e506dcfeb3feb90387ade98af701eae8a5b9e17affe2edbf37f4a1a69121c5e0e3d70b97a0a19d0a80bd8ae50984e8febb03aae9d8f70381cdd4e902808c9be101919380e34d8fc49526e6d9c515849e9d0b829c8305c5c3d302d1e6b5018df3f772d991269ddb21ca9516f89d0d809706dbd103bcf101eab97ae73fc721bf210cdb0b950a8b0983038101e701a5694d372321150f0b07050301130f9f010101b000310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block41 (.nil))
      27 2186 0xf08041b1701161603012b070d04050f00051401270910081817100404011818140103011011000a10fa010bc929e309861eced0e3f0df12af96ef90b908acdbecd8f7068fdcfab09302e49ecef2fd01d5df95decb6ffaff999532f28ba2db1ec4b9fb9d0a96e8d3df098dc9a6f7089d81c6e90384c38cfd02df80c2a301e98ed4cb69fb83c54699da8723a981971392d2df0a83d6810585edf16f000601bc0195fd68b3db22e6c921ca9514f0df09bef10688cf0394fb17000601bc01ed1ea1220bc906001a01bc01a501000504ae01a102000bcb29e509861ed3f691f4ad12b2ada4ac9b08ae94cad9f50690e4b6e48902e4dc98f3a701d6848ef8b1708eacb2ef32faf1a2e11ec9ddc8870a98c9edad098f92e3f5089eb7c9ab038586a1a702dfbd98b901e9b6fab15a000601b901a5eba523af8ed51395faad0a85b3f30586ddc313000601b901aca768c5e122eccb21ca9514f4ad09c0c30688cf0395c117000501b90139f71ea1220bcb07001a01b901a001000605ea01cf29e909861edec0edfbc912b8da8ee3df08b18686dbf10692f3afcbf502e5d7acf3fb01d6ce81abfd70b586e6a3338cbda2ed1ed4a4e1db0a9c8ca0c90992a5ddf108a1a3ceaf03868cc9fb02e0b6c4e501ea87c5fd56000601b901be8de123bba9d1139cc9c90a88efd70588bce713000601b901d8fb68e9ed22f8cf21ca9514fbc909c3e70688cf0396cd17000601b9018b1ea1220bcf06001a01b9019701000605ea01d129eb09861ee3e69bff9712bbf0c3ffc108b2bee4dcef0693faebffeb02e694f6f4a501d6f2fac5e370c8b3fffd3395a3a2f31ed9c8aec50a9dedba970993ef9aef08a2d9d0f10386cfdea502e0f39afb01eaafebe356000601bc01ca9eff23c1b78f139ff1970a8acdc90589acb913000501bc0181efa568fbf322fed121ca9514ff9709c5b90688cf03979318000601bc01951ea1220bd106001a01bc019301010000118b02000bd529ef09861eeeb0f886b312c29daeb78508b5b0a0deeb069689e4e7d702e7908af4f901d7bcecf9af70ef8eb3b133a6efa2ff1ee48fc8990aa1afedb309978294eb08a5c5d5f50387d686f902e1ecc7a701eb80b7af60000501bc0146e2c1bb23cdd28b13a6c0b30a8e89ad058b8bdd14000601bc019bf9699fff238ad521ca951586b309c8dd0688cf03989f17000601bc01a91ea1220bd506001901bc01118a0102000010ff02000bdb29f509861efea182919d12cbe0ce8aab08b9dabae1e50699a09a83b902e8c8e8f5f701d8abd8c6e171a99680bf33c1a1a3911ef3faaed70aa6d3ba9d099bdecbe508a9e7ddbb03899fc3f702e3a2c9e901ebf9a8e161000601b90186f59523dffac513b0b79d0a93a383058ddad313000509d50182def769d691239cdb21ca9515919d09cdd30688cf0399f118000501b9013ac71ea1220bdb07001a01b901fe01020000000be72a8109861f9e8196a6f112dee78db0f708c2aeeee7d9069fcd84bafd02ebbaa4f7f301da89afe1c5729da59adb33f685a3b51f93cffbd30ab19ad3f109a597b9d908b2abecc7038cb2bdf302e68eceed01edeb8bc55d000501b90147cfdcc92484cbb913c4a4f10a9dd6af0592f8bf02e597c70183e4f370cce723c0e721ca9515a6f109d7bf0688cf039d9501d3e76ef93b831ea1220be73d001a01b901e501000504f2010bf32a8d09861fbde1aabcc512f1edccd7c308cb83a2edcd06a5f9eef2c102eeabe0f9ef01dbe786fca97391b4b4f734aae9a3d91fb3a5c8cf0abbe1edc509aed0a7cd08baeffbd3038fc5b7ef02e8fad3f101efdceea957000601d00198c3fd24a99cad13d892c50aa889db059896ab02e882d30184eaef70cce723e4f321ca9515bcc527000701d001a0b902000601d001bf1ea1220bf306001a01d001cd010100001930270402191709020d03010c12000701e60110bf02000bfb2a9509861fd2f6e2cafd12fec7a1c6cb08d0e69af1c506aa97e0c29902f0a288fb9701dcfaebe3c173dee99bdf34ce81a3f11fc8b3fbf70ac2e6d3fd09b4f69bc508c0c885db0391d2899702eaedacc901f0fe85c15b000501e90148c988f524c1d2a513e5b0fd0aaf81a3059bd4f302e9f4db0185c49770cce723fcfb21ca9515cafd28000701e901a2d102000501e9013be71ea1220bfb07001a01e901be01020000141e222f01220c07080c0a000000110305181302030f1c01021502031404031203011428000703ae01010700810000000c872aa109861ff2d6f6e0d11391cde0ed9708d9bacef7b906b0c4caf9dd02f393c4fd9301ded8c2fea574d2f8b5fb3582e5a4951fe889c8f30acdadedd109beaf89b908c98c94e70394e5839302edd9b1cd01f2efe8a55e000601b90191f0a924e6a39913f99ed10ab9b4cf05a0f2df02ecdfe70186ca9370cce724a18721ca9515e0d127000701b901a5f502000601b901a31ea1220c8706001a01b901a701000503aa010c8d2aa709862082c780ebbb139b9180c0bd08dde4e8fab306b3db8095bf02f4cca2fe9101dfc7aecbd7758d808389359d97a4a71ff7f4afb10ad2d1babb09c38bc0b308cdae9cad0396aec09102ef8fb48f01f3e8d9d757000601f101b6a48324f8cbd3148395bb0abecea505a3c1d502ee95ad01878d9170cce724b38d21ca9515ebbb27000701f101a7c702000601f101c11ea1220c8d06001a01f1019d01010000060d0403160214042d020d240d02020201010301140000001c0304011818220101070202010b25030907020201011634000a01c0010c912aab0986208d91dcf2d713a1bdeaf88108e0d6a4fcaf06b5e9f8fdab02f5c7b6fee501e091a0ffa375b3dab6bd35aee3a4b32082bbc9850ad693edd709c69ebaaf08d09aa1b10397b4e8e502f088e0bb01f4b9a5a301919380e349cec6bf2584e6cf1489e4d70ac28a8905a5a0f902d1e6b50187b9e570cce724bf9121ca9515f2d70d809706dbd103a8d301eab97ae73cd51ea1220c910b950a8b0983038101e701a5694d372321150f0b07050301131095010101b6002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 165 0xfad0200050601ab020100000fa10203050201010101010f0502013d08020101540602010101192c18030e0a021e050200000f2c00065601f90100050601f10100050601eb0100050601e90100050601cb0100050601c50100050601c30100050601b70100051a01a9021d042603081a153b050803010c050200000ea715000506019d01000506019301000506018d010005060187020100000e8102010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block43 (.nil))
      37 269 0x1101000501800111810200050601e70100050601cf0100055001c102040101104b0102010117190117020e0510bf0203000010ab0213020101011e0e0103120618300c0a010101120510a902040f020a3f02020203180b150502020502011205040000109f0201000010970201062f02270205010d09030f06030d0c1005020000108d6900050601ff0100051d01f902020e111516051105320413020c050ff71200052301eb0100050601e50100051d01cf020b372d011a0412060f0201030c050fcd1200052901c90100050601bf020100000fbd02170e0b02300908020202072a0a020702030112050fbb020300000fb702010b262402030631140102020c050fb502033700490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block44 (.nil))
      21 135 0x129d02010000128d0800052401f9020e0404011713062e0201170111070d02020202020101161900054501ef0100050601e90100050601db0100053901bf02250517180113020219170f0307010e0511bd0203000011a7021601010a0e0e0801011815020135070b0101120502000011a334000506019b02010000119502010900270101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1429,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 153 0xfad0200050601ab020100000fa102061f042c2c190c01050603010c050200000f1a00065c01f90100050601f10100050601eb0100050601e90100050601cb0100050601c50100050601c30100050601b70100052001a9026d040204012010290718180907010501010112050200000ea71b000506019d01000506019301000506018d010005060187020100000e8102010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1429,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block46 (.nil))
      37 269 0x11010005790111810200050601e90100050601d10100054901c1020204010106019a200f071c080d01010e0510bf0203000010ab0215072d280307380809010a0510a9020c0c0d2311040101010a25010207070205021205040000109f4400051e019902293b1001040101010e0a1a07010a04011005020000108d0201000010811f00051f01f90202010c0d2f7001080e0a1d060d010e050ff71400052701eb0100050601e50100052101cf020202020101017741070b0e2c120c160110050fcd1600052501c90100050601bf020100000fbd02051a0414101401030107300a0e010e050fbb020300000fb7021907180810180d030106191107040d04030112050fb502033900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block47 (.nil))
      21 123 0x129d02010000128d0800051a01f9020b0a011d16120918110523100c0f00054301ef0100050601e90100050601db0100053701bf0207060106101504180117311104040e0511bd0203000011a902070b03031c1301080f18191502010910100502000011a332000506019b02010000119702010900270101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block49 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1291component_02Block39 hcut01) (.cons rankEight1155Head1291component_02Block38 (.cons rankEight1155Head1291component_02Block37 (.nil))))
      22 123 0x12830200050601ef0100053901e5020e070401020a0e0c0b012f01181011080701121500053d01df02180101400811070e0a0d0b0502120e0511dd0203000011d11a00050601b50100051e019f02070306010a25013026080209040406021005020000119b19000506019102010000118d02010900290101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2578 0xcdb2af309861493acbee2ad0994b790f2c306dbe494f68f0386e7dafbc101eabe9cfda77ae9deb5b937ea9fa3f721bfdfc8e10b959fedcb09fed7d8c30984e8febb03aa9d9dc10381cdd4e901ffdeaba752000601b3018fc49526dfdfe315849e9d0b829c8305c4c4c513000501b3018ddac172d991269ddb21c49316f89d0f000701b301bcf102000601b301c721b9210cdb06001a01b301a301000515dd010ce52afd098614a399dce893099bd1c1bafd06e188c9cdb103899b95e8ff01ebf6d9f2997bcaaf8b87389695b3c921da8cebdf0b9e84a3f50a86c5d4fd098bf78b8503acecc6ff0383fd83d70281a7c4990190f980b54dcc9aab26fe9ddd1594e4a30b8af1bd05c8f1fb6a000501d8018ec9ff73b3af26bbe521c493178aa30f000701d801bfcf02000501d8013ff921b9210ce507001901d8010f95010100004e131b1a0502050304060a00000005070d06062a15020118180214030e23000a148b010cf92b91098614c2f498f3df09aa86a2cbf106ebd1b2fbf5038e828bc3fb01eee7d3dbfd7d8bd0b6a338ee81d2ed228ee7b1db0bafcd90c90a96a1cdf1099a93a49903b28b99fb0388dbe1b30284b9f5fd76b1ccf355000501b6019ac7db03000901b6018ce9ff03000601b601a8fb74e7eb26f7f921c49317aeaf0e000812d2018b01000601b601dd21b9210cf906001a01b601f901000801b601000cff2b97098614ccb5de90e909aeafd9aac706eee79fb0a3038fbac8b8ed01efd6abbbdb7dc5cdd0853988aef5eb229ecfad8d0bb4efe4af0a9afd98c7099eb5abdf03b3d4b2ed038a91e3f50285b2d1db76e8bcb556000501b901abe78d03000901b9018f98c903000501b90190ebed759dfd2789ff21c49317b9990f000701b901c6dd02000501b90140fb21b9210cff07001a01b901f101000905ca01ed02000d832b9b098614d2e1b6f9c509b1a0d394ab06f0f5e7d3970390b5c6b1b901f0a090d0ef7deca18bf13999f7e2bf22a994d4d90bb8b1c6f30a9e8fcaab09a1a1b0e303b4dac3b9038b8b90a10286838eef778d86e158000501b501b7a6d903000901b50190e2a503000601b50198b975c28927968321c49317c0b50e000701b501c7e902000601b5018f21b9210d8306001a01b501ec01000501b501eb02000d852b9d098614d5f7a3adf309b2d990899d06f1fd8be4d10390f385addf01f0c5839bb97dffcae9e739a2dc98e922aeb7a8bf0bba92b8950a9fd8e39d09a2d7b3a503b59dcbdf038bc7e6b70286abadb9779fabf743d288dd25bd86bf60000901af0191c79303000501af0191aedf75d48f279c8521c49317c4830f000701af01c8af02000501af01419921b9210d8507001a01af01ea010005048d01cd02000d9d2bb5098609c3feeb83f506fed4bdb6890396d4f981a701f3ffe29ab17fe7bfd0ef3a8c91a4e122edd796870bcf9d87ad0ab2c78df509b3dfd1bd03bbc2afa703919ff0bf01f0dff6d978fae9ff52000501ad0182848703000901ad019b81bb03000601ad01baa777acd727e49d21c49317efab0e000701ad01cef702000601ad019121b9200d9d06001a01ad01cc010006048b01a12bb9098609c6efe4edd90780e385d8fd0397cff6f9f301f4c9c7afc501808e938cdb3a9dda91b522f89cbdd30bd2dee9f10ab5d9bfd909b6cbd6c103bcc8bff30392999ceb01f1a8de8d799fb4ab43d288dd268dc3d35700080bd501059ccb970400050bd50193e6f377d0e327f0a121c49317f6c70f000801b1018301000601b101a521b9200da106001a01b101c70101030007099501c502000da32bbb098609c8a8a1e2cb0781eaa9eab703988db5f69901f4eeb9fa8f0180a1bcead13aa6bec7df22fdbf91b90bd4bfdb930ab7a2d8cb3b000601ad01bd8bc89904000601ad01bee0b19d04000901ad01a3c58d03000901ad01bbf7cb0193fd990185f0815b81a127f6a317fa9514000701ad01d0c902000601ad01af21b91f0da306001a01ad01c401000506c301b902000dad2bc5098609cfc2d2ab8507878edec1d9039ac0f0e3d701f6a6f6ef810181828dc09f3ad2b4d7b12397ecb4b70bdda491bd0abf90d5853b000601a401bfdaf1d704000601a401adcbb38b04000901a401b5eaa303000901a401bec6850194ecd70186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e121b91f0dad07001a01a401b801000602cb01b92bd10986078dbab7aab5039db1eacdbb01f884a6aebd0181f687f3e33b878f9dad23b7bcab9b0be7e9b9890ac8c7eab131000601a701c2eda3bb04000601a701aee7b59f04000901a701cbe3d703000901a701c1d7b10195f2bb0187cdf35b81a128b8b918a1ef14000701a701d6cb02000601a7019d21b91e0db906001a01a701ab01000502cb01a902000dbb2bd30986078ec1dbbbef039defa9c9e101f8a998f987018289b1d1d93b8ff3d3d723bcdeff810be9caaaab0aca9183a335000601a401c3b0abe104000601a401af81b5cd04000901a401cfb7f503000901a401c29aa3019688e10187e2895b81a128bebb18a5bd14000701a401d79102000601a401a721b91e0dbb06001a01a401a8010006059101c52bdd09860793e690939103a0a2e4b79f01f9e1d5edf90182ea82a7a73bbbe9e3a923d78ca1ff0bf2aee0d50ad1feffdd31000601a701c5ffd59f04000701a70183b7b303000901a701e1dd8b03000901a701c4e8dd0196f89f0188c6f75b81a128dcc518b7c314000701a701d9ef02000501a70143d921b91e0dc507001a01a7019d010100000e9502000dcd2be50986079883a0d8f903a298e0a8b701faf5a098a10183b7a99eff3bdefbbcd123ec96f1970bf9b2a5dd0ad8a3e3a53b000601a101c88bf6b704000601a101b0ebb8eb04000901a101f0ae8303000901a101c6f4a50197d1b7018997cf5b81a128f4cd18c5fb14000701a101dc8702000601a1018121b91e0dcd06001a01a10194010200000e8f02000dd32beb098603a3d19d9da901fbe3f7f7ff0183f1a6b8e13bf9a8dfcf23fbfeecc90bfed4f9c30adcffadfb35000601a501c9d58fa904000601a501b1b9b9f504000801a50118fbaadd04000901a501c8bcfb019894a90189d4915b81a12986d318d0e514000701a501ddd902000501a501449f21b91d0dd307001a01a5018e01020000010700810e8902000dd92bf1098603a589da929b01fcd2cfd7dd0184aba3d2c33c93d682cd248be6e7fb0c83f7cda90ae1daf8d107f6cf82f303cb9ea89b02d29aabd101b287baff5c9ebab930a8aae71986a7b70d96d1bf06938cb703ca85d10198d79b018a90d35b81a12998d918dbcf760007019801dfab0200090198011d0dd903001a0198018801020000000ddf2bf7098601fdc1a7b7bb0184e5a0eca53cae83a5cb249bcee3ad0c899aa18f0ae6b6c3a709e2d6a4bf03cce7c18d03a0f28c9501fa91a0f37dd6b4d543d288dd23ddf2b512b9a5a509d4eefb04b29b9502d1a9f301999a8d5b81a129aadf18e6b90d809706dab703c5bf01ea8f7ad137df21b91c0ddf0b930a8b0983038101e701a5694d372321150f0b07050301130e810101019b003f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block50 (.nil))
      28 2456 0x21602300f04022e01060a020104030110000603bd010910031518051e0705310c08020101011011000703a901010700810000000c8d2aa509861ffce8e2839d1397d8bae8ab08dc9cc9a3e506b2c893cdb902f489c38bf701df9fa8a0e174f882e6bf3593d2dd911ff29884d70ad0ddac9d09c1b18de508cdae9cad0395e5d9f702ef8fb48f01f3bd82e15e000601bc01b6a48324f1fcc5148395bb0abecea505a2c8d313000501bc0186f4f770b8d124b38d21c49315ebbb0f000701bc01a7c702000601bc01c11ea1220c8d06001a01bc01a101010000109b02000c912aa909862087b1cbb1e1139e8493d18708df8dc38dc906b4d6dbf0ad02f584c184c301dfe98db5f5759ed6a2ab35a59bc9e51ffcddaca30ad49f8ee109c4c3bfc908d09aa1b10396ebeac302f088e0bb01f48dbff560000601e901cec6bf24fe95a91489e4d70ac28a8905a4a7cf13000601e901a1c370b8d124bf9121c49315f2d70e000701e901a8d302000601e901d51ea1220c9106001a01e9019a010200001e48090f181602030c040f0005010101100000000f040401090f083b051817010309090201011218000b04d801972aaf098620979ee9b7c713a7c5d8ee9108e3b6f9ec9f06b7ecc8a4db02f6bcfdf9b501e0d7e595d375d8d3bc8d35bfc8ece3208cc5a7d50ad9c1e2c709c99f8a9f08d4bca8f70398b583b502f1bee2fd01f5869bd356000501b90149f2fa992590babf1493dbc10ac7a3df05a6f68914000501b90187e4b570b8d124d19721c49315fdc10f000701b901aaa502000501b9013cf31ea1220c9707001a01b9018f01010000000c9f2ab7098620acb0bc94cf13b49d8abfc908e998edbfe706bc89d8eac302f8b2f9eacd01e1ebafbffb76a5fab3e535e2dac68b20a1cff6ed0ae0c5a7cf09cfc3ede708da94b2ff039ac1a4cd02f3b1bbd501f6a795fb5d000601bc01a3bf9125a8ec8714a0f9f90ace9ba705aab48113000601bc01bdcd70b8d124e99f21c493168bf90e000701bc01acbd02000601bc019b1ea1220c9f06001901bc011081020005039f01fb02000ca32abb098620b6f9a5c39313bac8e3a8a508ec89e7a9cb06be98a18db702f9adf7e39901e2b594d58f76cccdefd135f4a3b2df20ac959eb90ae4878a9309d2d69fcb08dd80b883039bc7b59902f4aae88101f6f7d38f5a000601e301bbe1cd25b584eb14a7c9950ad1d78b05ac92fd13000501e30188ea9970b8d124f5a321c4931693950f000701e301adc902000601e301af1ea1220ca306001a01e301fa0102000052051f02171801181b060208051200051201110803020b0d18031f093b060c010e0f000a0cf0010cab2ac3098620cc8af8a09b13c7a094f9dd08f1ebdafd9306c2b5b1d39f02fba3f3d4b101e3c8deffb77799f4e7a93697b58c8720c19fedd10aeb8acf9b09d8fb839308e2d8c28b039dd3d6b102f69dc0d901f898cdb757000501bc014aeca6c525cdb6b314b4e7cd0ad8ced305afd0f514000601bc01c3b170b8d1258dab21c49316a1cd0e000701bc01afe102000601bc01d721b9220cab06001a01bc01ed01000505db01e702000caf2ac7098620d6d3e1cedf13cdcbede2b908f4dcd4e6f706c4c3f9f69302fc9ef1ccfd01e492c494cb77c0c8a39536a8fdf8db20cbe5959d0aeeccb1df09dc8db4f708e5c4c78f039ed9e6fd02f796ed8501f8e98acb5a000601b60184c98125d9cf9714bbb6e90adc8ab705b1aff113000501b60189effd70b8d12599af21c49316a8e90f000701b601b0ed02000501b6013deb21b9220caf07001a01b601e601000501b601d102000cbd2ad5098613e3e4e4d0fb08fee7ff999506cbf6f6f0a902ffcdaab38701e694e69ed178c7ecb4cf36e6bcf58120f0d7dfe70afaf2cacd09e78de39508efbed8dd03a2afa18702fabfc89f01fb82e0d154000601b601d9c1d32684a5f514d2cc8b0ae89bd505b7bca313000601b6018c8770cab725c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601d0010005049f01cb02000cc12ad9098613ea90bdb9d70981d8f982f906ce85bf939d0380c8a8abd301e6decbb3e578eebff0bb36f885e1d520fb9d87b30afeb4ad9109eaa094f908f2aadde103a3b5b1d302fbb8f4cb01fbd39de554000501b3014bf1e48f2690bed914d99ba70aebd7b905b99b9f14000601b301b8d370eec325cfc121c49316c9a70e000701b301b5e302000601b301c521b9210cc106001a01b301ca010006049f01c72adf098613f3d282d6e1098682afe1cf06d19babc7cb038280e5a0c501e7cda393c379a8bd8a9d3792b384d3218b8582e50b83d780f709eefbdfcf08f6cce5a703a4fecac502fceef78d01fccbf9c350000601b6019697e926a2e3ef14e392910af0f18f05bbe9d913000501b6018bfbc571a4d525e1c721c49316d4910f000801b601b501000601b601e321b9210cc706001a01b601c1010005049f01bf02000cc92ae1098613f6e7ef8b8f0987baecd6c106d2a2cfd9850382bea49ceb01e7f295de8d79bbe6e893379b97bafd2190a7d6cb0b85b7f29909f0c4f8c108f882e7e903a5c1d2eb02fdabcda301fcf4988d54000601b601a2a98726a8f0a114e6b9df0af2cf8105bcd99713000601b60191eb71b6db25e7c921c49316d7df0e000701b601b7fb02000501b6013eed21b9210cc907001a01b601be010200000fb902000ccd2ae5098613fd93c7f3eb098aabe6c0a506d4b197fbf90383b9a295b701e8bbfaf3a179e2baa3ff37ace0a7d1219aecfe970b88f9d4dd09f3d7aaa508faeeeced03a6c7e3b702fea4f9cf01fdc4d5a15a000601b301bacbc326b5898514ed88fb0af68ae505beb89313000501b3018cbeb771dae725f3cd21c49316defb0f000701b301b98702000601b3018121b9210ccd06001a01b301b801000502e9010cd32aeb09861486d58d90f5098ed59d9efb06d7c784b0a70384f1df8aa901e9aad2d2ff7a9cb7bde137c78dcacf21aad4f9c90b8e9ca8c309f8b2f4fb08ff90f4b303a890fca902ffdafc9101febdb0ff51000601b601deff9d26c7ae9b14f6ffe50afba4bb05c186cd13000601b60181a97290f92685d321c49316e9e50e000701b601bad902000601b6019f21b9210cd306001a01b601af010100000fad02000cd52aed09861489eaf9c5a309908dda93ed06d8cea8c1e10385af9e86cf01e9cfc59dc97aafe19bd737cff280f921aff7cdaf0b8ffd99e509f9fc8ded0980c6f6f503a8d484cf038097d2a701fee5cfc90190f980b54ceb90bb26cdbacd14faa7b30afd82ad05c1f68b02d1a9f3018d97cf72a2ff268bd521c49316edb30d809706dab703bb9f01ea8f7ad13fa921b9210cd50b930a8b0983038101e701a5694d372321150f0b07050301130fac010201b900350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block51 (.nil))
      24 2197 0x20040a0e160230131d0309020601020210000000140c071f0101030f19350f0a0c21000b04d701b329cb09861e8f829faca3128981acb495089baf9497db068380b9bc8702debab1b2c901d2a38484df6e92ace4813288abd0af1e8580c9e90a81d5c3a308fad3addb088dafab9302fe9be4c902d9e58eb101e5aaa2df689eecf145949cbd22dfcefb12ee9f8509f0cd9b04fbafed02d1a9f37f89c966ed9922a4b321c49314c98509aceb0688cf038ef9018a000501bf0138ff1ea1220bb307001a01bf01dd010100000107008111c102000bbf29d709861eaedcdbb7ef129c84b6eea908a48281d5870689ac92a4e302e1abab9cad01d480b3c49b6f86a797c532bd8696ab1ea4d0c0cd0a8c9aeaef09848ac3870895f3ba9f0381ae96ad02dcd193b501e79bda9b698ccbf545dd83f1238499a713828cd909fb80c70580cce17c000601b9018fad67d9bd22c8bf21c49314ded909b6d70688cf03929d17000601b901bb1ea1220bbf06001a01b901c0010006069201c929e109861ec992e2ec9912abf1d4f48f08ab9cb29dc1068ed0c6fc8502e3dee689eb01d5b8f0b98d6fe6f7ed9332e8fca5fd1ebefde3cb0a94ffa199098bf8bfc1089d81c6e90383fdbfeb02df80c2a301e8e4f38d56000601e10199da8723a2d7a11392d2df0a83d6810584fa9713000501e10180feeb68b3db22e6c921c49314f0df09bef10688cf0394fb18000601e101ed1ea1220bc906001a01e101a9010100000405251704021f10020d06060c00000004040f01512f04101d000501010101000c07e801cb29e309861eceb797c3bb12af87c1a8bd08acd4ef92b3068fd7eb8dbf02e49ca5869101d5dde383d76ffaa1cb8932f1e0dca71ec4a0b7b10a96e092bb098dc1d8b3089eb7c9ab0384c0c89102dfbd98b901e98d91d756000601bc01a5eba523a8e3d31395faad0a85b3f30585e9d513000601bc01959168c5e122eccb21c49314f4ad09c0c30688cf0395c117000501bc0139f71ea1220bcb07001a01bc01a501010000119d02000bcf29e709861ed98080f1ff12b5b39a919908afc5e8fc970691e6b3b0b302e597a2fedd01d6a7c898eb70a0f586f53383a9c8fb1ecee5defd0a9aa1f4ff0990d48a9708a1a3ceaf0385c6d8dd02e0b6c4e501e9ddceeb60000601bc01be8de123b4fcb7139cc9c90a88efd70587c8d113000601bc01c1dd68e9ed22f8cf21c49314fbc909c3e70688cf0396cd17000601bc018b1ea1220bcf06001a01bc019c01020000119902000bd129e909861edea4b5c9a112b8c986c5c708b0fea5f1890692edd7c1ed02e5d4e1fb8301d6ccbae3b570b49ee4eb338c8dffa51ed488b2e30a9c82e6a109929da38908a2d9d0f1038689e18302e0f39afb01ea85edb560000601b901ca9eff23bb88e9139ff1970a8acdc90588b88f13000501b90181d88368fbf322fed121c49314ff9709c5b90688cf03979318000601b901951ea1220bd106001a01b9019801000509be010bd529ed09861ee8ed9ef7e512bef4dfaea308b3ef9fdaed0694fc9fe4e102e6cfdff3cf01d7969ff8c970daf2a0d7339dd6ebf91edecddaaf0a9fc4c8e50995afd4ed08a5c5d5f503878ff1cf02e1ecc7a701ead6aac957000501d20146e2c1bb23c7a1cd13a6c0b30a8e89ad058a978b14000601d20184cf699fff238ad521c4931586b309c8dd0688cf03989f17000601d201a91ea1220bd506001a01d2018f010100000f02020201011716212b2b02010313000801e601118302000bdb29f309861ef8dabcfdcb12c8b6a4cbad08b898d6b9c30698928c998f02e8889ce8c101d884f7d8a77194efbab933b8848ef71eeeb5d5e10aa4e79ccb099a8b9fc308a9e7ddbb0388d98ac102e3a2c9e901ebcf86a75b000601e50186f59523d9c6e313b0b79d0a93a383058ce5c513000501e50182c7c169d691239cdb21c49315919d09cdd30688cf0399f118000501e5013ac71ea1220bdb07001901e50111820102000004031d180a260526020101010c010b011000000003070110090e7c1e0a25030a08050e29000a068e010be729ff09861f98b4f9899712dbb9af85c108c0ebc3f6ef069ebde581eb02eaf996d2a501d9e2a797e37288e9edfd33ecded4f31f8e85ccc50aafacc49709a3c2b4ef08b2abecc7038bebbca502e68eceed01edc0bde357000501d60147cfdcc923fe918f13c4a4f10a9dd6af059282b902d1a9f30183cda570b8d123c0e721c49315a6f109d7bf0688cf039d9501d3e76ef93b831ea1220be73d001a01d601e9010100002c0301180c0c181701180e050101030c07061218000704b90110d302000bf32a8b09861fb88fb594e312eebcb9bfd508c9beb1b49b06a4e9bdeac702edea90bc8901dbbfd6d79f72fce4a1c134a1b99aef1fadd5c3a90ab9f1ebe309acf9ca9b08baeffbd3038efdee8902e8fad3f101efb1f59f5b000601bc0198c3fd24a2dbbb13d892c50aa889db05979fad02e882d30184d38970b8d123e4f321c49315bcc527000701bc01a0b902000601bc01bf1ea1220bf306001a01bc01d201000501bc01c302000bfb2a9309861fcda187f1eb12fb93eb918d08cfa0a587e306a986ceb0af02efe08cada101dcd3a181c773ca8b999934c4caf4971fc2e092c10ac0f5b0eb09b39eade308c0c885db03918a8fa102eaedacc901f0d2efc75a000501bc0148c988f524bb8d8313e5b0fd0aaf81a3059adda502e9f4db0185aca170b8d123fcfb21c49315cafd28000701bc01a2d102000501bc013be71ea1220bfb07001a01bc01c20102000010ad02000c872a9f09861fecfbc3fdb7138e96f5cba108d7f392c58f06afb2a7998b02f2d186978501deb0d0c18374be85ccdd34f9a5ba931fe2b089a50acbbad8b709bcd5c38f08c98c94e703949cc18502edd9b1cd01f2c4a7830190f980b54991f0a924dfd7af13f99ed10ab9b4cf059ffa9902ecdfe70186b28570b8d124a18721c49315e0d10d809706dab703a5f501ea8f7ad13ca31ea1220c870b930a8b0983038101e701a5694d372321150f0b070503011310ac010201bf002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 182 0xfb10200050601af0100050601a5020100000f060006018601fb027102020304083c1103010101131e0d0a010112050200000ef31b00052101ef021607060c0d160e05100806011811071910050eed1600052d01eb0100050601cd0100050601c90100052101c70268091e1915030603080601182c03010110050ec5020300000ebb1c00050601ad0100050601ab01000506019f010005060197010005060191010005060189020100000e8302010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block53 (.nil))
      37 230 0x1191020100001185020402050202010e0a1816602c200a0508100511831d00053301ed02120b05022d0317192906070601080301101300053d01d5023e0a2d0311130a010118110d0d020301100510d30203000010c51c00050601af0100051c01a30208020101151b185c130539020f030e11000520019d020100001091021603020d0c170127020501010b0d11070d0c1a0005260110830200050601fd0100052001ef02100101180b0d0c0c303c0903180e1704040412050200000fe91b00050601d30100050601cd0100050601c30100050601bf020100000fb902010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1427,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xfb10200050601af0100050601a5020100000f060006019301fd0204050124190b0111073009010304070110050200000ef50202010412261d06012d10030106020e050ef32c00051701ef02100c011b0a0e0e061c2d05170c050eed1200052d01ed0100050601cf0100050601c90100052101c7021d01010124010f12170201181a13030110050ec51600054101bb0100050601ad0100050601ab01000506019f010005060197010005060191020100000e8b02040201010414150214045d0f2518040c070212050e89020300000e8302012600430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1427,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block55 (.nil))
      37 229 0x119302010000118502031902070b1d1930090d02010c0511831900053701ed020a0a082d0d262e0103040307020501011200066301d501000501010203250b08105c190101011701121708140510d30203000010c51a00050601af0100052001a3021105030316021701141a01010f1a10080701121500051e019d02010000109302050d250f1604020203161a0904030108180005240110850200050601fd0100051e01ef020403070e330d04043b0104040402010110050200000fe91900050601d30100050601cd0100050601c30100050601c1020100000fbb02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block52 (.cons rankEight1155Head1291component_02Block54 (.nil)))
      23 1201 0x12ad021207020115032621010b0c12070c0b02100512ab0203000012a10201000012912300050601fd0100050601f30100050601ef0100052001df02151b17130f01090201010118170105070c01121500052001c30100050601ad0100051a01a702020c250302061702250407010c05020000119f02010000119b021c001309ad0118099b010f06010131012d0201130f0b160301021011000a08f2010b9529ad09861dbfe0898fa511d9b9d2a2e30cd296f1cfd90885e082bead05f3939bb6a102d7a080ea8f01cdf9cda6896bf0bae3973184c9a1b91db5f8e0ef09e7a8a0a508e389b8ad07f88585b502f6ade88f02d2d781e701e0ced88901919380e34aefc8832284958d14b5d9bb0ad98aa5069499d102f5b1ad7cbb8f70cce764debf21ca9521c4931492f309949d0688cf0386df0195000601c401e91ea1240b9506001a01c401a901010000129f02000b9929b109861dcaa8f2bde911dfe5ab8bbf0cd6dad5d1ad0888d0fca89105f5a1e3d99502d89afee2db01cec3b2bb9d6c978e9f833196928e8d1dc0be88bb09eaea82e908e69bea9107faf18ab902f7b3f8db02d3d0ae9301e19f959d0191c781bf4b8ab1df2290adf114bd81f70adcf4e90696b48502f6b7917ce7db70f5936582cb21d69921c493149a8f0997c10688cf0387eb019e000501bb0137fd1ea1240b9907001a01bb019e01000604af019f29b709861dda9690c3cf11e9a6f0a8c9088cfab386e705f8b7d08dc302d9d3bbd7cd01cfb28a9afb6cd18bb8e531b0bfb18b1dd0a683ed09f08cd6cf08eaf7b4e707ff9391ff02f8fd91cd02d586b0d501e297f0fb01929582c94bb2d0a922a2d38714c7fed10ae2d4cf0699dbd302f7ffe77daacd71b1d565b8dd21e89f21c49314a4f9099cb70688cf0389bd018e000601ba019b1ea1230b9f06001901ba01128f0101000011fb02000ba729bf09861defa7e3a0d711f5fea1fa810892dca6daaf05fcd4e0d3ab02dbc9b7c8e501d0c5d4c5a36d9eb2b0bd31d3d18ab31de5b0d38509f7909bd708f19c98af0884eb9c8702fb89b2e502d6f989ad01e3b8eba367b18ded44cbb58922bb84cf12dab1b109e699ef04f692f979000501ba0183e56680f52280a721c49314b3b109a2ff0688cf038bd517000601ba01c31ea1220ba706001a01ba01fa0102000011f102000bab29c309861df9f0cccf9b11fca9fae2dd0895cda0c49305fee3a8f69f02dcc4b5c1b101d18fb9dab76dc585eca931e599f7871deff5fad109fad1fe9b08f4aeca930887d7a18b02fc8fc3b102d7f2b5d901e489a8b767d5d89944e3d7c522c79db312e180cd09e9d5d304f7f1f578000501b701b0b166a581228cab21c49314bacd09a6a30688cf038ce117000601b701d71ea1220bab06001a01b701f001020000000bad29c509861dff9581a6bd11ffbfe7978b089785ddb98505ffeacd87d902dd81f4bdd701d1b4aca5816dd8afca9f31edfeadb11df598ceb709fcb2efbd08f5f7e38508898da3cd02fcd2cbd702d8af8bef01e4b1c78167e7fdaf44efe8e322cda9e512e4a89b09ebb3c504f8e1b302d1a9f37ec6d766b7872292ad21c49314be9b09a7f50688cf038da701d3e76ef938e11ea1220bad0b930a8b0983038101e701a5694d372321150f0b070503011311eb010101ba00170101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block57 (.cons rankEight1155Head1291component_02Block56 (.nil)))
      23 133 0x12ad021207060118073905030e1f03070a0602100512ab0203000012a30201000012932300050601fd0100050601f30100050601ef0100051a01e1020a171a14041304012514040c0c0f00052601c30100050601ad0100052001a9020e0209040201161a0e0a3011030d040407011205020000119f02010000119b020123002b0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2179 0x19010101010116022a06130202010b20020313061400000015092401091513020201300c050401010101122b000a01dc010cff2b93098614c583e6d49d09ab81dd9ad306ecabf7c6df038eab9f88f101ef80ac9ef77d98c7f7e938f3f293c72292aaf2910bb0e3d0db0a97a8a0d3099eb5abdf03b2b88af1038a91e3f50284d4ecf776bdebd955000501dc019eb49103000901dc018f98c903000601dc01b7f1759dfd2789ff21b88f17b9990e000701dc01c6dd02000501dc0140fb21ad210cff07001a01dc01f901010000210714181816190802030c10000505f00136100218301701181701021003020e000e05f001832b97098614cbad9c9fa909adf1d2d48706eeb9dedfe3038fa5f0f1ad01efc9f6f79b7dbf8dc4c53985b4d9ab229cecb5cd0bb4a491ef0a9ab9c28709a1a1b0e303b3bdebad038b8b90a10285a58d9b76e2a8f554000501b201a9efcd03000901b20190e2a503000601b201e4ad75c28927968321b88f17c0b50e000701b201c7e902000601b2018f21ad210d8306001a01b201f301000605e701852b99098614cec1f784ef09afa9cdb0e106efc0d2aca5038fe399e5cb01efeedca3ad7dd2b0aaf3398e95fc9d22a28d97ab0bb684b2b90a9c8292e109a2d7b3a503b480dbcb038bc7e6b70285cd9dad76f4c7c354000501af01afcdab03000901af0191c79303000501af0190facb75d48f279c8521b88f17c4830f000701af01c8af02000501af01419921ad210d8507001a01af01f101000508a701d302000d9d2bb1098609c0c98e899906fc93bdc2bd0395c384d8b301f3a89cb5857fb9d1f79b39f7a59ef522e196ac930bcb87b9b10aaee9db9909b3dfd1bd03baa39eb303919ff0bf01f0dff6d978cfb6eb52000501b301f4b29303000901b3019b81bb03000601b30185b377acd727e49d21b88f17efab0e000701b301cef702000601b3019121ad200d9d06001a01b301d20100090c8b01cf02000da12bb5098609c3b983c2cd06fea1a4dbc10396bdd6c0ef01f3f1e78da97fe097c3f73a88e7e4d922ebd7efcf0bcec7fac50ab1fafccd09b6cbd6c103bba8feef0392999ceb01f1a8de8d78f3f48743b9e6a125ffedcf5a00080c8001059ccb970400050c800193b1ef77d0e327f0a121b88f17f6c70f000801d3018301000601d301a521ad200da106001a01d301ce01020000030840541e06151b020d09010c0000001c03051808102422021803030d0401011026000a0bda010da32bb7098609c4f0fe9fa706ffa898a8830396faffb58d01f496ccb9bb7ff3baaaa53a91c987cb22f0f8d1ad0bd0a89b8f0ab3c3cda737000601aa01bbebef8d04000601aa01be9bf8e104000901aa019aea9103000901aa01bad8a70193c88d0185f0815b81a127f6a317fa9514000701aa01d0c902000601aa01af21ad1f0da306001a01aa01cb01000601aa01ad2bc1098609cc88e3eee90784cadaa6cd0399adcbfaa301f5cec796950180d3e8aa8b3abdafb685238b9cba830bd989be810abbaee0e937000601a401bebaa0a304000601a401adcbb38b04000901a401ad88df03000901a401bda5e90194b7a30186d4ef5b81a12894ad188c9b14000701a401d3a702000501a40142e121ad1f0dad07001a01a401bf01000601a401b92bcd0986078af48ff1d9039c9dc1b3d701f7aba79f810181c7b9909f3af1f787b123aae184b70be3cb81bd0ac4e2c58531000601a401c1cbc1d704000601a401aee7b59f04000901a401c2faa303000a01a401b6850195bcd70187cdf35b81a128b8b918a1ef13000701a401d6cb02000601a4019d21ad1e0db906001a01a401b101010000000dbb2bcf0986078bfb83be9b039cdaeaa7f501f7d08ccb930181dadbf6cd3afad8aaa323b081e6950be5aba2870ac6ab95df38000601a701c28eb1f504000601a701af81b5cd04000901a701c6cd9903000901a701c0f8df0195d2f50187e2895b81a128bebb18a5bd14000701a701d79102000601a701a721ad1e0dbb06001a01a701af01000502cb01a502000dc52bd9098607919dc5bce5039f8db6ed8b01f98887a7ed0182bb89f6b33ba6bed8dd23caa5ceeb0bee8cc4f90ace96a9a135000601a401c4dce38b04000701a40183b7b303000901a401d8ebe703000901a401c3c6a10196c28b0188c6f75b81a128dcc518b7c314000701a401d9ef02000501a40143d921ad1e0dc507001a01a401a40100050591010dcd2be109860795b993eeed03a182dabe8301fa9b9cd8b5018388958feb3bc9c3e4a523dfa8d5e30bf58dc7a10ad4b8ec8932000601a701c6e8a48304000601a701b0ebb8eb04000901a701e7b7bf03000901a701c5d18901979b83018997cf5b81a128f4cd18c5fb14000701a701dc8702000501a701448121ad1e0dcd07001a01a7019b010100000e9502000dd32be709860798cdeed4b303a2bad59add01fb89ccdceb0183c1fdc2f53be3e7ccfb23ef8afafd0bfaaea8ff0ad992de973b000601a101c8b0f4dd04000601a101b1b9b9f504000901a101f2b0a103000901a101c799970197dddd0189d40a000502c60186d318d0e505000701a101ddd902000901a1011e0dd303001a01a10194010200000e8f02000dd92bed098603a3f2cff7b701fbf7fce1a10183fbe5f5ff3bfe8bb5d123feeda0970bffcf8add0addecd0a507f3e2fdef03c9f9c5b702d1a0ffa501b287baff5bfdaead3096fff318fda9830d91f4ab0690f28303c8e1a50198a0b7018a90d35b81a12998d918dbcf72000701a501dfab02000b01a501d901001a01a5018e01020000010700810e8902000ddf2bf3098603a5aacad49101fce6ace5d70184b5cea9893c98af9ea7248ecfc5b10c84efecbb0ae2c6c2b309e2d6a4bf03cbc2969103a0f28c9501fa91a0f37da9a8f943b9e6a123ddf2b512b2d68909d1b39704b0d1b902d0b0ef0198e3915b81a129aadf18e6b90d809706d88303c5bf01e9bb7aa537cb21ad1d0ddf0b8f0a8b0983038101e701a5694d372321150f0b07050301130e88010201a800330101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block59 (.nil))
      30 2509 0xc972aab0986208bd8eeabd313a0cef5b3e508e0a3efc68b06b5c4fcbbf702f5b6cfecd901e08796a7cf75aeb6ad9135acaffd9f20818397f90ad5d6b2d309c5e7bc8b08d4bca8f70397a2bed902f1bee2fd01f4aea5cf58000501b90149f2fa99258391ab1493dbc10ac7a3df05a582bd14000501b90187b3d97090a524d19721b88f15fdc10f000701b901aaa502000501b9013cf31ea1220c9707001a01b9019701000601b9019f2ab3098620a0e2f6a5fb13ada1e0c9fd08e683dab8f306b9e0caedff02f7abf3bdd101e19aabd89775fbc1c6c935cfb588e72096869ef10adcd7b4fb09cc89fef308da94b2ff0399adffd102f3b1bbd501f5cee69756000601b901a3bf91259bba9314a0f9f90ace9ba705a8bf9513000601b9018cd17090a524e99f21b88f168bf90e000701b901acbd02000601b9019b21ad220c9f06001a01b9018901000602f601a32ab7098620aba7faa38f13b3cb96958908e8f3cff2a706bbeeb2878302f8a6c5a68d01e1e3f6b0bb76a28793a535e0f7cecb20a0c7e2ad0ae097f68f09cf9ba0a708dd80b883039ab3e08d02f4aae88101f69f86bb56000601bd01bbe1cd25a7cec714a7c9950ad1d78b05aa9dc113000501bd0188b98d7090a524f5a321b88f1693950f000701bd01adc902000601bd01af21ad220ca306001901bd01108301010400080bcc01ab2abf098620c0b2829db713c09e81aba108eed3bae58f06c08a80b98b02fa9be8f78501e2f78be18376ef92acdd3683fcda9320b5cae9a50ae798f8b709d5bde38f08e2d8c28b039cbfa18502f69dc0d901f7bfc78356000501b9014aeca6c525bff7af14b4e7cd0ad8ced305adda9914000601b90192857090a5258dab21b88f16a1cd0e000701b901afe102000601b901d721ad220cab06001a01b901f501000607a601af2ac3098620caf7869acb13c6c7b6f6ad08f1c3b09ec306c297e7d28f02fb96badfc101e3c0d6b9a77795d7f9b93695bf9ff720c08cace10aead9b9cb09d8cf84c308e5c4c78f039dc581c102f796ed8501f88fe7a756000601b60184c98125cc8be314bbb6e90adc8ab705afb8c513000501b60189bec17090a52599af21b88f16a8e90f000701b601b0ed02000501b6013deb21ad220caf07001a01b601ef01000507a001d902000cbd2ad1098613dcd8b2bd9708fbcb8ba7b906c9c890e9dd02fec3d98d9301e5c29beea5789ccbc5fb36d2e8949520e4f1d8f30af6fb9dd109e3cbb9b908efbed8dd03a199939302fabfc89f01faa8d8a554000601ba01d9c1d325f6d39914d2cc8b0ae89bd505b5c2df13000501ba018ada9370cab725c3bd21b88f16c28b0f000701ba01b4d702000601ba01b121ad210cbd06001a01ba01d801000807a0010fd302000cc12ad5098613e381e888a308febb80e0ed06cbd5f882e102ffbeaaf5cf01e68be6c6c978c39192d736e4aad9f920efb39caf0afabbdee509e6dcdaed08f2aadde103a29ef3cf02fbb8f4cb01faf8f8c955000501ca014bf1e48f2682e7cd14d99ba70aebd7b905b7a18b14000601ca0186cf70eec325cfc121b88f16c9a70e000701ca01b5e302000601ca01c521ad210cc106001a01ca01d201020000310414130601022f0d020a10000a08d301c902000cc72adb098613ecbff8b8f50982e2f0f6fb06ceead2e8a70380f6a5d2a901e6fa96caff78fcf9c5e136fecec2cf20ff95c1c90affdcc0c309ebb6ccfb08f6cce5a703a3e7c4a902fceef78d01fbf1a8ff54000601b3019697e92695869b14e392910af0f18f05b9eecd13000601b301c9a971a4d525e1c721b88f16d4910e000801b301b501000601b301e321ad210cc706001a01b301c801000608d301c92add098613efd4d39ebb09849aebd3d506cff1c6b4e90381b3cec6c701e79efbf79179909cac8f3787afe5c12184b6a3a70b81bce18d09ecff9dd508f882e7e903a4aab4c702fdabcda301fc99b99150000601b301a2a987269b90b514e6b9df0af2cf8105badde313000501b3018bdfc771b6db25e7c921b88f16d7df0f000701b301b7fb02000501b3013eed21ad210cc907001a01b301c501000508d3010ccd2ae1098613f5fe88e9c709878ae18d8906d1ffadcded0382aea0af8301e7e8c6cfb579b6e1f8eb3798f2aba5218ef7e6e30b84fda2a109f090bf8908faeeeced03a5b0958302fea4f9cf01fce9d9b551000601b601bacbc326a7a4e914ed88fb0af68ae505bcbc8f13000601b6018c8371dae725f3cd21b88f16defb0e000701b601b98702000601b6018121ad210ccd06001a01b601bf01000502ed01b702000cd32ae7098613ffbc999a99098bb2d1a39706d59488b3b30383e69b8bdd01e8d6f6d3eb79f0caabf537b39693fb219eda8bfd0b8a9e83ff09f4eab19708ff90f4b303a6f8e5dd02ffdafc9101fde289eb54000601b701deff9d26b9c3b714f6ffe50afba4bb05bf89d113000601b701cedd7290f92685d321b88f16e9e50e000701b701bad902000601b7019f21ad210cd306001a01b701b60102000001070081000cd52ae909861482d0f3ffdf098ceacbfff106d69afbfff50384a3c3fffb01e8fbdbfffd7a83ed92a337bbf7b6ed21a3faeddb0b8bfea4c909f6b381f10980c6f6f503a7bbd5fb038097d2a701fe8a99fd5b000501b6014ceb90bb26bfcdd114faa7b30afd82ad05bff8e714000501b6018ce4fb72a2ff268bd521b88f16edb30f000701b601bb9f02000601b601a921ad210cd506001a01b601b3010100000fab02000cdb2aef0986148c8f84b0b1099192bc95ff06d9afd6e5bb0385dbbedcd501e9ea8c84b37abdd5c5ad37d69b9fc321b3dd92f50b919f86a709fb8cf3ff0984e8febb03a984a6d50381cdd4e901ff82cab35a000601ca018fc49526d1ec9f15849e9d0b829c8305c2c6a913000501ca018da7d572d991269ddb21b88f16f89d0f000701ca01bcf102000601ca01c721ad210cdb06001a01ca01aa010200000e2a27070212060e15010c010c12000702ee010f9d02000ce52af90986149bf6caac8f0998aaa1e5c106ded298e48503888e8ba1eb01eba286e18d7b9e83c593388281cdfd21ce80fbcb0b9a80a9990a82f887c1098bf78b8503abd2d7eb0383fd83d70280cb9b8d55000501b3014dcc9aab26f09fa11594e4a30b8af1bd05c6f29714000501b3018e96eb73b3af26bbe521b88f178aa30f000701b301bfcf02000501b3013ff921ad210ce507001a01b3019c01020000000cf92b8d098614bbc5d6a3cb09a6d9ed84c506e9979ce199038cf3a4ac9701ee91fc9ac17cdedfc4df38d9ceaaf12282c8ccf70babc2eefd0a92ceaec5099a93a49903b0efba970388dbe1b30283dcbcc10190c4ffd94ec5c6d727ad85a515b5f0af0b9c9cb105cfc9f302d0b0ef018ff59774e7eb26f7f921b88f17aeaf0d809706d88303c58b01e9bb7aa540dd21ad210cf90b8f0a8b0983038101e701a5694d372321150f0b07050301130f81010101b600390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block60 (.nil))
      31 2617 0x11f702000bad29c109861df4b3c4f78111f985a9ade708948e8794e905fdd78de4cd02dc84d7dca301d0e99b84956db181fc8b31dc8cc4851deabadc8309f8e8f48108f2de86e908898da3cd02fbca82a302d8af8bef01e3dfce9567c2dddb44efe8e322c0f4c912e4a89b09ebb3c504f6feaf73000501bb0199a366b7872292ad21b88f14be9b09a7f50688cf038da717000601bb01e11ea1220bad06001a01bb01f6010203000808f001b329c709861e849b8af2df1282c3b9deb90898b5f7aaf70680ebe8ca9302ddbcd2b8fd01d1d7cb88cb6deaeaaf9531f6b0acdb1dfa9d819d09fe89d5df08f7b7f8f7088dafab9302fd92d2fd02d9e58eb101e4d7fecb67f9b9c545949cbd22d3939712ee9f8509f0cd9b04f9cbf102d0b0ef7edbfd66ed9922a4b321b88f14c98509aceb0688cf038ef9018a000501ce0138ff1ea1220bb307001a01ce01e7010100002415034104011f13021402010c12000710b50111cb02000bbf29d309861ea3ea96ea9b1295bfdabfdd08a185d7d7930687959e959f02e0acc7f2b101d3b4ab91b76edebb95a932aaf7fe871e99e1cbd10a88cb999b0980ebdd930895f3ba9f0380a3f4b102dcd193b501e6c8dfb768e6f19945dd83f122f7d0b313828cd909fb80c704fee6f502d0b0ef7fe1b167d9bd22c8bf21b88f14ded909b6d70688cf03929d018f000601b901bb1ea1220bbf06001a01b901ca01000604ae01c929dd09861ebe96e0e38d12a5a7a0bbbb08a89dbda6d5068cb7e093e902e2df94b7c701d4eca5ee916fbee9958f32d6deacc11eb485b4a70a91acbc8d0988d6f0d5089d81c6e90382f2a5c702df80c2a301e891b09156000601b90199da87239683b51392d2df0a83d681058392e313000601b901d0c768b3db22e6c921b88f14f0df09bef10688cf0394fb17000601b901ed1ea1220bc906001a01b901b30100060a9d01cb29df09861ec3b9a2e1d712a8bbfba18108a9d5b883af068dbed3e0ab02e39cbdabe501d5918b9aa36fd28bfbbd32dfbfcfb31eb9a696850a938cdcd7098a9fc1af089eb7c9ab0383b595e502dfbd98b901e8b9c0a356000601bc01a5eba5239c8dcf1395faad0a85b3f3058481f913000501bc0180e6e568c5e122eccb21b88f14f4ad09c0c30688cf0395c118000501bc0139f71ea1220bcb07001a01bc01af01000504b201a702000bcf29e309861ecdfea6deeb12aee5b0ec8d08acc5adbce3068fccbaf9af02e4978f94a101d5dad5f2c76ff8d1c89932f18295971ec3e7d9c10a96cd9deb098db0e2e308a1a3ceaf0384baf6a102e0b6c4e501e989e0c75a000601b901be8de123a8a283139cc9c90a88efd70585e0a513000601b90193a168e9ed22f8cf21b88f14fbc909c3e70688cf0396cd17000601b9018b1ea1220bcf06001a01b901a601000604b201d129e509861ed3a0e8ddb512b1fa8bd1d308adfda899bd0690d3aec5f102e4d4b888bf01d5ffbb9ed9708bf4aec732f9e3b8891ec988bb9f0a98adbeb5098ef9b3bd08a2d9d0f10384fde6bf02e0f39afb01e9b1f0d956000601bd01ca9eff23aeac9d139ff1970a8acdc90586cfbb13000601bd01a9bf68fbf322fed121b88f14ff9709c5b90688cf03979317000601bd01951ea1220bd106001a01bd01a101000a04b201d529e909861edde5ecdac912b8a3c19cdf08b0ed9dd2f10692e195def502e5cf89f0fb01d6c985f6fd70b2b9fba3338ba5fded1ed3c9fedb0a9bedffc909928ad4f108a5c5d5f5038683c6fb02e1ecc7a701ea8290fd56000501bc0146e2c1bb23bac0d113a6c0b30a8e89ad0588ade714000507a70181d5fb699fff238ad521b88f1586b309c8dd0688cf03989f18000601bc01a91ea1220bd506001a01bc019901010000118d02000bdb29ef09861eedcdb2d6a712c1e1d1cdb108b5958de8ff0695f5f0c4bb02e78784cdd501d7b7b5fbb370eca2aead33a5c9e6c31ee3aca3f50aa18ee1a70996e4c6ff08a9e7ddbb0387cc97d502e3a2c9e901eafac1b360000601b90186f59523ccdf9f13b0b79d0a93a383058afba902e2acbb018298d57090a5239cdb21b88f15919d09cdd30688cf0399f130000501b9013ac71ea1220bdb07001901b901118c02000509a8010be729fb09861f8d9cbecde312d4ddf2aed508bde4ee959b069c9fa68fc702e9f6fa878901d99496849f71dff394c133da91b7ef1f82f0eea90aabd0a4e309a098ab9b08b2abecc7038addb98902e68eceed01eceba29f57000501bd0147cfdcc923f19cbb13c4a4f10a9dd6af059096ad02e597c701839e897090a523c0e721b88f15a6f128000701bd019d9501d3e76ef93b831ea1220be70e001a01bd01f30101000001070081000bf32a8709861facebcac59f12e7da938ff908c6b4cec1b706a2c8dbdad302ece6efc0bd01daf0f68d8b72d3c3fad5348ed9899b1fa2b5b8dd0ab691e89f09a9cc8fb708baeffbd3038deedabd02e8fad3f101eedc838b61000601b90198c3fd2495d9d713d892c50aa889db0595b1b102e882d30184a3bd7090a523e4f321b88f15bcc527000701b901a0b902000601b901bf1ea1220bf306001a01b901db01010000000bfb2a8f09861fc1f5d2bfc712f4acfea69108cc94b9b49f06a6e4aa8cdb02eedc9391b501dc848bbdd373a0cf948d34b1de94e31fb7b8bfd50abd92eac709afeed29f08c0c885db038ffa9bb502eaedacc901effcc3d35d000501bc0148c988f524ae82bf13e5b0fd0aaf81a30598ee8902e9f4db0184fcb57090a523fcfb21b88f15cafd28000701bc01a2d102000501bc013be71ea1220bfb07001a01bc01cb01000503a701b502000c872a9b09861fe1c4deb7831387a99f87b508d4e499e0bb06ad8ddfd7e702f1cc88cae901dde0ebc6bf74949ffaa134e6a5e68f1fd6fd8a890ac7d4ae8309b9a2b6bb08c98c94e703938bbce902edd9b1cd01f1eda4bf5a000601eb0191f0a924d2bfdb13f99ed10ab9b4cf059e898d13000601eb0181e97090a524a18721b88f15e0d10e000701eb01a5f502000601eb01a31ea1220c8706001a01eb01b4010200001c062a02180f02020203161205030c01060612000000050303022b020201031515020115011a0c0d122e000a0392010c8d2aa109861ff1aca4b2e11390e7afb88708d98c89f6c906b0a2babdad02f38483a7c301decf9bcaf574ce88adab3580c9cee51fe6dfafa30accf58fe109bdfca8c908cdae9cad0394d48dc302ef8fb48f01f2e5d4f557000601d201b6a48324e4dea9148395bb0abecea505a0d6cf13000601d201c4c37090a524b38d21b88f15ebbb0e000701d201a7c702000601d201c11ea1220c8d06001a01d201a901010000100e110210201502013b060402020e14000701c10110a302000c912aa509861ffbf1a8aff5139790e5839308dbfbffaffd06b2b0a1d6b102f3fed58fff01df98e6a39974f4cdfa8735928c94c91ff1a0f2df0ad0b5d0f509c18dc9fd08d09aa1b10395d9edff02f088e0bb01f3b5f5990190c4ffd949cec6bf24f0f2dd1489e4d70ac28a8905a2b4fb02d0b0ef0186f0ff7090a524bf9121b88f15f2d70d809706d88303a8d301e9bb7aa53cd51ea1220c910b8f0a8b0983038101e701a5694d372321150f0b070503011310a2010201ba00370101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xfb90200050601b50100050601ad020100000f9f0271020f0e180e0a06030807161a0b090510050f9d020300000f832200053001fb023c14041104020a0e2e0516010c0f00051601f50213043324050619041f02070301010e1100052c01f30100050601d50100050601cf0100052001cd02151b14041e03070104033c0103010501010112050200000ec11b00050601b30100050601b10100050601a501000506019d010005060197010005060191020100000e8902010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block62 (.nil))
      37 208 0x110100055e01118f0200050601f50100050601dd0100050601cd0100050601b70100054001ab021104010110091829010401011817010c010405010101160502000010a50206020101020301b608010116020f010819100510a302030000109b3b000506018d0201000010850700050601f70100050601f10100050601db0100054201d50219070e04170121010704010119260305010212050fd31800051f01cb0208020b1217190903050501010b010c180908070114050fc9020300000fc7020100000fc102012800490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1423,2,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block63 (.nil))
      24 175 0x12bd0200053e01b7021205190b0d0b1c020502171207020a020a01120512b51800051b01ad020202020111062e571d0718180c060601100512ab02030000129d02010000128702210219153001010111051304030c01080301120502000011fd3c00050601f90100050601e90100052701cd02160402181106191104031811040201020c0602010101160511cb0203000011b72200050601b10100050601a90201000011a5020109002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1423,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0xfb90200052101b7020a0701010d0c1712076017012f16030110050fb51600051d01ad020100000f9f02160116440716091003020c090c050f9d020300000f831e00053801fb02160510010718130201011918090802010401121500051801f70204020403041716030e0a6618122107091200063d01f30100050601d50100053701d10214170510130604260d08030a03010e050ecf020300000ecd02050d072b050c0c16010528030a07080110050200000ec13200050601b30100050601b10100050601a701000506019d010005060197010005060191020100000e8b02141c081825043004030b040202010102010112050e8902032000430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1423,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block65 (.nil))
      37 219 0x110100055a01118f0200050601f50100050601dd0100050601cf0100050601b70100053c01ad02281f0118070c0301010f09180207010601060101140502000010a502040201140b100101840b01320f04040e0510a302030000109b37000506018d0201000010850700051f01f9020c04010101180130751b070c05190e050ff71400052b01f10100050601db0100053e01d502110104010116061a120d0407180810100601010114050fd31a00051901cb020a0c0c17051b0f012908051003010e050fc9020300000fc9020100000fc302012200490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block66 (.nil))
      24 201 0x12bd0200054001b702040218150329050101170b070403050b03020301140512b51a00051b01ad020a0402012f012d010101110511081901100512ab02030000129d020100001289020e0c1a11070a0d01080d010101300a0b0301120512870219051901280e02182f020f010c0504000011ff4d00050601f90100053401eb020b02110841060108101117090c0511e91200051701cd02060415641104330508010a010c0511cb0203000011b71800050601b30100050601a90201000011a5020109002d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block68 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block58 (.cons (rankEight1155Head1291component_02Block49 hcut01) (.cons rankEight1155Head1291component_02Block48 (.cons rankEight1155Head1291component_02Block45 (.cons rankEight1155Head1291component_02Block42 (.nil))))))
      23 1266 0xb9929b309861dcfd0939a8f11e2fcf1f6890cd8fde3d4ab088a8a9cc1a705f6a9d0d28302d8d8deeb8d01cee8b8f3bb6caac2b0a5319efba1cb1dc5e3c7ad09eccbed8f08e7e5efa707faf18ab902f7f7a58d02d3d0ae9301e1c7c9bb0191c781bf4b97ede92296bdc714c0d8910adeeb8f0696b48502f6faa77cfe8d70f5936582cb21d69921ca95149a8f0997c10688cf0387eb0196000501bb0137fd1ea1240b9907001a01bb019901000603a2019f29b909861ddfc09da4f911ecc091c9af088eb4b6c4a105f9c085ede502da91bcec8b01cfd7a4c0ed6ce4c9fdb331b9ada1dd1dd5ceadeb09f1efb9f908ecc2a6a107ff9391ff02f9c0e28b02d586b0d501e2c0baed01929582c94bc093cf22a8e68114cbd6e70ae4cbf90699dbd302f8c3a17dc18b71b1d565b8dd21e89f21ca9514a4f9099cb70688cf0389bd018e000601e7019b1ea1230b9f06001901e70112890101000022150201130518150313050c0101060103011200000018070113092d0310081403270106032b000d068001a729c109861df4d5d5b3b111f999e6b8b7089497aec89905fdddf7bdbd02dc87e4edb301d0eb89a8856db1fee49b31dcc5a1f51deadce19309f8f4a0b108f2e89a990884eb9c8702fbcdb3b302d6f989ad01e3e1d28567c3d3eb44cbb58922c19bf912dab1b109e699ef04f783ff6e000501b7019ab36680f52280a721ca9514b3b109a2ff0688cf038bd517000601b701c31ea1220ba706001a01b701f50100050681010bab29c509861dffa0b1bacd11ffc6d0effb089788eaca9505ffecf0a5a902dd82f8ee8701d1b4fbdbd16dd8d997cf31ee91a2811df5a3fae709fcb6d3cd08f5fb94950887d7a18b02fcd3dc8702d7f2b5d901e4b29dd167e8a4df44e3d7c522cdb6f512e180cd09e9d5d304f8e3a36f000501be01c78766a581228cab21ca9514bacd09a6a30688cf038ce117000601be01d71ea1220bab06001a01be01eb010100000107008111e702000bad29c709861e84c5dfbe9b1282dd868bdd0898c1c8cb930680f4acd99f02ddc0c2eeb101d1d9f4f5b76dec86b1a931f6f7a2871dfac7c7d109fe97ed9b08f7c4d19308898da3cd02fd96f0b102d8af8bef01e4dac3b767facd9944efe8e322d3c4b312e4a89b09ebb3c504f9d2f502d1e6b57eddb166b7872292ad21ca9514be9b09a7f50688cf038da70198000601ba01e11ea1220bad06001a01ba01e60102000011d902000bb329cd09861e94b5e9c985128ca0a5df83089cebe2ce8d06848ae1f58102def9a0efaf01d2c8e0c2e96ea68dfeb73291a9a2991e8ab2ae8f0a83bbba8508fca1888d088dafab9302fee0adaf02d9e58eb101e5d3b4e968b1c6c745949cbd22e5eced12ee9f8509f0cd9b04fca1eb02d1e6b57fa0af66ed9922a4b321ca9514c98509aceb0688cf038ef90194000501d20138ff1ea1220bb307001a01d201d80102000074120a17012902050c0c0e09011404011016000a01bf010bbf29d909861eb495fdded9129fa6e585cf08a5c096d481068ab7ccacc502e1eadcf1ab01d4a6b7ddcd6f9a9d98d332c68da2bd1eaa87fb8b0a8e82d3d90985d9f6810895f3ba9f0381f3a7ab02dcd193b501e7c597cd699fb9a345dd83f1238abde113828cd909fb80c70581bfd702d1e6b50180a6ab67d9bd22c8bf21ca9514ded909b6d70688cf03929d01d3e76ef939bb1ea1220bbf0b950a8b0983038101e701a5694d372321150f0b070503011311bb010101b500250101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2061 0xd02010101a31d0924100d0a0c00070f81010f8b02000d852b8b098614b4c79bf5a109a3c3a3fb8f06e6ed89a78b038bebe1a98501edc0d3ff837cb493cedd38c6a0989321f6f9dba50ba7d39eb70a8f92f98f09a2d7b3a503afdbd385038bc7e6b7028383e58375dee88d59000501b00180c5a503000901b00191c79303000501b0018fc48575d48f279c85218e8117c4830f000701b001c8af02000501b00141992183210d8507001901b0010f8a0102000001070081000d9d2ba3098609b4cd88dbd706f3affdedf30391c4adc99d01f0f5e892ab7e9991fdb539aeab8abb22b5b3b9bd0bbcbbe8bf0aa1e2e9d709b3dfd1bd03b5f6a39d03919ff0bf01f0dff6d977b7c3e55a000501af01c4d3bd03000901af019b81bb03000601af01cc9d77acd727e49d218e8117efab0e000701af01cef702000601af01912183200d9d06001a01af01eb010005088201e702000da12ba7098609b7b9aeebe306f5bb91a4af0392bde4f9a101f1bed695c77ebfa7859939bfd7c89722bfe7dec10bbff7f4eb0aa4f091e309b6cbd6c103b6fadba10392999ceb01f1a8de8d77dbd38952000501af01d080c103000901af019ccb9703000501af0191f8a177d0e327f0a1218e8117f6c70f000801af018301000601af01a52183200da106001a01af01e601000501af01e502000da32ba9098609b8efc1f3e906f6c0daffcd0392fac0d1a301f1e38d97957ed2b1c98b39c8ade78522c581f1830bc1d5fb810aa6b6e5e909b881d98303b7bcf7a30392d5f38101f1cd91e777eddadb42e4edcf25d5d7835a000807f501059db08504000507f501928ea377e2e927f6a3218e8117fa950f000701ac01d0c902000601ac01af2183200da306001a01ac01e401000506cb01d902000dad2bb3098609bffea19c8706fbdccbc7e30395aa8b89ad01f399a09f9b7fb1e69cc539f3dd81ab22df84cdcd0bcaac99ef0aae988a873a000601aa01ba8883ad04000601aa01adcbb38b04000901aa018eb3b103000901aa01b8f5870192fcad0186d4ef5b81a12894ad188c9b14000701aa01d3a702000501aa0142e121831f0dad07001a01aa01d801000606c601b92bbf098609c8c393ccab0781fe85eb97039896b199b901f4f3eaa8ef0180a4a5b3f13aa7e2babf22fea1bcd90bd4e0bef30ab7c082ab37000701aa0195abb903000601aa01aee7b59f04000901aa01a489ad03000a01aa0181ab019480b90187cdf35b81a128b8b918a1ef13000701aa01d6cb02000601aa019d21831f0db906001a01aa01c901000601aa01bb2bc1098609c9f9a6d4b1078383cfc6b50398d38cf1bb01f598a1aabd0180b7aff7e33ab0b8d9ad2383bbcf9b0bd6bec5890ab986d6b137000601a401bdd7c7bb04000601a401af81b5cd04000901a401a7d7d703000901a401bcc3b1019496bb0187e2895b81a128bebb18a5bd14000701a401d701000607f90143a721831f0dbb07001a01a401c701010000000dc52bcb098607889fc08ecb039b82d7a9c501f6ceb4b2c3018196e4cb9d3adbe7f3d3239dbeabe50bdf94e3f70ac0e7facf38000601a701c0a2d3c504000701a70183b7b303000901a701b9dfa903000901a701bf8dcf019584c50188c6f75b81a128dcc518b7c314000701a701d9ef02000b01a701c501001a01a701bb01000505ba01b302000dcd2bd30986078cb5e6fbc3039cf5c689cd01f7e090b8fb0181e38edae53afec0ef8b23b2a6f5ed0be68cfccf0ac782cae707e9e8eca103c2abc3cd02cdf8a48b01b0ebb8eb5b89c4832fdaa9dd18c898d10d81aea5068995cd03c195e70195dccd018997cf5b81a128f4cd18c5fb72000701a701c0ed02000b01a701cd01001a01a701b201000505ae01ad02000dd32bd90986078fc6c48d9d039eabd991d301f8cdb5bde501829caea6bb3b98c3cbd523c1f5adb30beba78f910acbd6c6f909da9295b303c3f297d3039e86879101f8b6ead77b9f928b4d000501a401bed8b103001201a4019ed35b81a12986d318d0e50b000701a401c2b302000b01a401d301001a01a401ac01020000000dd92bdf09860792d7a19ef7039fe1ec99d901f9badac2cf0182d5cdf2913bb2c6a89f23d1c3e4f90bf0c1a1d30ad0aac38b09deb49cf903c5b8ebd9039fbc89d301f9a485e57bd5a98150000501c801cea5b303001101c80196e0d95b81a12998d918dbcf0c000701c801c3f902000901c8011e0dd903001a01c801a5010100000a034107050a0405131b13080c0000001502061311072b0318170201100206011026000a03e7010ddf2be5098603a197ffa1df01faa7ffc7b901838eedbde73bccc984e923e1929cbf0bf5dbb4950ad4febf9d09e2d6a4bf03c6ffbfdf03a0f28c9501fa91a0f37c8bbff742e4edcf23ddf2b54c0011019b0197a2df5b81a129aadf18e6b90c0007019b01c5bf020009019b011d0ddf03001a019b019f010100000e8d02000df12bf7098601fcefeed5f70184bacca0e93c9ad19ac7248ffdc3910c85a9ebdb0ae2fab3d309efbcbb9103cbd3bbf103a59493db01fcd8f29d7dae84d94700050195018cd9bb03001101950198e8f15b81a129e0f11986f70c0007019501ca910200090195011c0df103001a0195018c0100050195018702000df72bfd09860184f3ebecbf3cb4d3f791249fcbfad70c8ac3fe9d0ae7ceafe509f3dec2d703cd9a8ff703a6ca969d01fdc68dab7de49bcf42e4edcf249ca6bd129bc0e709c5a1f904ab8fb702cd89a10199aaf75b81a129f2f71991e10d809706cfcd03cbd701e795798b378521831b0df70b810a8b0983038101e701a5694d372321150f0b07050301130e86010200000e8102010709031a031010040d0a050201a400370101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block69 (.nil))
      27 2097 0xff502000cbd2ac3098620c6b5da9d9f13c3ed82f7f908f0a5f5d9b706c1a4abd2d302fae1fcc8bd01e3a197c58b778598c2d5368dffc19b20bbccc0dd0ae999c09f09d7a3a7b708efbed8dd039d8be2bd02fabfc89f01f7edbb8b5b000601b601d9c1d325c6f1d714d2cc8b0ae89bd505aed9b113000601b601abbd70cab725c3bd218e8116c28b0e000701b601b4d702000601b601b12183220cbd06001a01b601f401000501b601ef02000cc12ac7098613ca8ebd9bad08f3929be9c306c3afbf898f02fbdbb3f8c101e3ea85c8a777abadcab9369fabfef720c680e5e10aecd5cccb09dab0cfc308f2aadde1039e909ac102fbb8f4cb01f8bcf6a754000501b6014bf1e48f25d2f6e314d99ba70aebd7b905b0b5c514000501b60189d7c170eec325cfc1218e8116c9a70f000701b601b5e302000601b601c52183210cc106001a01b601ee010200000fe502000cc72acd098613d3c0d4d0bb08f7b4d581d506c6c09c9ae902fd91c780c701e4d7aacd9177e4cd968f36b9aedbc120d5cf9da70af1efdf8d09df84cbd508f6cce5a7039fd6eec702fceef78d01f9b48f915a000601e1019697e925e4feb514e392910af0f18f05b2ffe313000601e10199c771a4d525e1c7218e8116d4910e000801e101b501000601e101e32183210cc706001a01e101e401020000120804140a0e18300409020301060e000000090a0302020734160b04012d02010c0a0102122a000b01d901c92acf098613d6d1b1e29508f8eae889db06c7c5e5f68702fdcea2d8c901e4fbe1cedf77f7d7da8136c284faaf20dae9afe90af3cde5a309e0cb9fdb08f882e7e903a0998ac902fdabcda301f9dbecdf50000601d901a2a98725eb80fb14e6b9df0af2cf8105b3eded13000601d901afc971b6db25e7c9218e8116d7df0e000701d901b7fb02000501d9013eed2183210cc907001a01d901e1010100003f0906042506230e030310031100050abe01030d0b0c140a034521030d0b000c039501cd2ad3098613dcf2ec85c908fbd78e99e706c9d0f9acc302fec7da88cd01e5c4cfd1fb789dece1e536d3b1b88b20e59dd4ed0af789f1cf09e3d8c7e708faeeeced03a19dc2cd02fea4f9cf01faaba7fb50000601ba01bacbc325f7868714ed88fb0af68ae505b5ca8113000501ba018adbcd71dae725f3cd218e8116defb0f000701ba01b98702000601ba01812183210ccd06001a01ba01db01010000010700810fd302000cd32ad9098613e6a583bad708fff9c7b1f906cce1d6be9d02fffded90d301e6b1f4d6e578d78cadbb36edb494d520f4ec8cb30afca4849109e8acc3f908ff90f4b303a2e496d302ffdafc9101fba2c0e55e000601db01deff9d26898dd914f6ffe50afba4bb05b8949f13000601db019dd37290f92685d3218e8116e9e50e000701db01bad902000601db019f2183210cd306001a01db01d20102000011041d10190f0b030218160a0f020e000000140a0a0e14042424200f01010c24000a07b1010cd52adb098613e9b5e0ccb10981afdab9ff06cde7a099bb0380bac8e8d501e6d6abd8b378ea96f1ad36f68ab3c320fa869ef50afe828aa709e9f397ff0980c6f6f503a3a6b2d5038097d2a701fbca9eb351000501b6014ceb90bb268f909f08000901b601b982a903000601b601b3d572a2ff268bd5218e8116edb30e000701b601bb9f02000601b601a92183210cd506001a01b601cf010005049b01c702000cdb2ae1098613f2e7f881bf0985d293d29106d0f7fdab950381f0dbf0db01e7c3d0dd9d79a3b6bd8337908d908d2189d4d6bb0b839c9ce909eec794910984e8febb03a4ed86db0381cdd4e901fcc1b79d54000a01b301a197f103000901b301bbccc703000501b3018bf5db72d991269ddb218e8116f89d0f000701b301bcf102000601b301c72183210cdb06001a01b301c601020000000ce52aeb09861482bbc9da81098ce0f2faaf06d693edf3ab0384a0a6a8e501e8f9e3e5a37a82eb90bd37bbbcaab321a3d7b3850b8bf2bbd709f6a8b8af098bf78b8503a7b892e50383fd83d701fe888ba3018f8efd5b000502e70126bfa4cf04000901b201bff2f903000501b2018ce3e573b3af26bbe5218e81178aa30f000701b201bfcf02000501b2013ff92183210ce507001a01b201b701000504c7010cf92aff098614a1e2ed8b85099afeb1caeb06e0cbcf83d70388ffbb98f901ebe689f5af7bc1d4b7b138929adeff21d7dcec990b9d9ef9b30a85eb80eb099a93a49903acceaaf90388dbe1b3028195b3af74f2baa155000501b501debe9903000901b501c8bfdd03000501b5018ebff974e7eb26f7f9218e8117aeaf0f000701b501c58b02000601b501dd2183210cf906001a01b5019b010100000f9302000cff2b85098614ab9584c093099fa0eae2fd06e3dcac95b1038ab5cea0ff01ecd3aefa997bfaf4838738ac9dbbc921e7aba3df0ba2b98bf50a8abefcfd099eb5abdf03ae94feff038a91e3f502828ccc9975a8d1975e000501e001efc1df03000901e001cb89fb03000601e00181ff759dfd2789ff218e8117b9990e000701e001c6dd02000501e00140fb2183210cff07001a01e0019201020000183f360504090401010101020c000000060802010104030c1e0612170118180c07020202142a000a01b9010d832b89098614b1b6bee3c709a28d90f38906e5e7bfcbed038baf85d18301ed9c9cfdb57ca1898aeb38bdc9f9a521f1dfc8e30ba5f598a10a8dcca58909a1a1b0e303af99b783038b8b90a10282dc87b575cce0bb42e4edcf24faeee3129bc0e709c5a1f90590e2a502cd89a1018fae8375c289279683218e8117c0b50d809706cfcd03c7e901e795798b418f2183210d830b810a8b0983038101e701a5694d372321150f0b07050301130f8d010101af002d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block70 (.nil))
      29 2486 0x11c502000bd129d709861eacd49be3fb129ae5ddbbfd08a3b9f0a6f30688f79f93ff02e193a5b7d101d3f1fcee976efedff0c932b9cebee71ea2c8d8f10a8bc2f2fb0983bbecf308a2d9d0f1038193f9d102e0f39afb01e78bfc975b000601bd01ca9eff2381e893139ff1970a8acdc90580a19502dffdf1018086d16f838b22fed1218e8114ff9727000701bd01979301e7956ef93a951ea1220bd10e001a01bd01c401020300070dea010bd529db09861eb78bfcf4a712a18797dfb108a6a696b6ff068b82b2cabb02e28cdce7d501d4baeaf1b36fa4f4f8ad32cafafcc31eacfcfdf50a8efeffa70986c994ff08a5c5d5f5038298b1d502e1ecc7a701e7dbb7b357000501bc0146e2c1bb238ded9f13a6c0b30a8e89ad0581fda902e0f6f50180b2d56f838b238ad5218e811586b328000701bc01989f02000601bc01a91ea1220bd506001a01bc01bb0101000011af02000bdb29e109861ec6dfcecce912aab9af94bf08aac8cfcf91068e938fdc9502e3c2efefdb01d5a88ff69d6fde94c48332e4fdd98d1ebccbb5bb0a949991e9098b9d919108a9e7ddbb0383df85db02e3a2c9e901e8d2d09d60000601bc0186f595239ff4f113b0b79d0a93a3830584c7c702e2acbb0180f4db6f838b239cdb218e8115919d27000701bc0199f102000501bc013ac71ea1220bdb07001a01bc01ae01000507a6019502000be729ed09861ee686f1fded12bd9dddfedb08b38dc1ffb50694b4c9ffc902e6af95ffe701d782d9fff170d0d3dbaf33998392a11edbe8a4c70a9ecdb6ed0994c589b508b2abecc70386ecade702e68eceed01eac181f15a000501b90147cfdcc923c4849513c4a4f10a9dd6af0589dc8302e597c70181f8e76f838b23c0e7218e8115a6f128000701b9019d9502000601b901831ea1220be706001901b90111940200050ccc010bf329f909861f85ae95aef112d0828ce8f708bbd2b4afd9069ad684a2fd02e99bbc8ff301d8dda489c571c392f2db33cd88cbb51efb8593d30aa981dbf1099ded81d908baeffbd30389f9d5f302e8fad3f101ecafb3c557000601b90198c3fd23e893b913d892c50aa889db058ef0bf13000501b90182fcf36f838b23e4f3218e8115bcc50f000701b901a0b902000601b901bf1ea1220bf306001a01b901fb01010000000bfb2a8109861f9a9dd7cfc912dcc581afdf08c1ab80cff1069eecab8ff502eb8eaaeffb01d9ef808ffd728fbd82a333efe1c6ed1f8feddddb0aaff9f4c909a487d1f108c0c885db038c82c5fb02eaedacc901edcea9fd5d000501bc0148c988f524809dd113e5b0fd0aaf81a30592a8e714000501bc0183d4fb6f838b23fcfb218e8115cafd0f000701bc01a2d102000501bc013be71ea1220bfb07001a01bc01eb01000504df01d502000c872a8d09861fb9c4fb80cd12efa9b099fb08c9eff3809506a58de5b3a902edfad1808701dbc9ca99d17381fc99cf34a3e780811faf8acce70abaae99cd09adafca9508c98c94e7038f8fee8702edd9b1cd01efbcdbd15a000601bc0191f0a924a4acf513f99ed10ab9b4cf0597bda313000501bc0184d9876f838b24a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001a01bc01d40102000010c902000c8d2a9309861fc998ccd98f12f8dbc7cf8908ce92ac98a706a89ec2c58302efb0e4888d01dcb6ef9ebb73bb9be5a534bde9dccb1fbed984ad0abfc8ac8f09b283c6a708cdae9cad0390d6c28d02ef8fb48f01f0b3f4bb60000601e701b6a48324b6b4c7148395bb0abecea5059a87c113000601e7019b8d6f838b24b38d218e8115ebbb0e000701e701a7c702000601e701c12183220c8d06001a01e701c801000503a301041b350a0401020c0e1701020a030405011200000009160318120c0f010119131902030e24000a09b0010c912a9709861fd3d0ade9bb12fefd81f2bd08d0fed2a8b306aaa9d5fbbf02f0aa9bb89101dcffdda1d773e1b0ed8934cf969aa71fc98da9b10ac384b8bb09b590eeb308d09aa1b10391dafa9102f088e0bb01f183afd757000601bc01cec6bf24c2b9d31489e4d70ac28a89059be3d513000501bc0185c7916f838b24bf91218e8115f2d70f000701bc01a8d302000601bc01d52183220c9106001a01bc01c101000506b401b702000c972a9d09861fe3a3ffc1fd1388af99a7cb08d5a18bc0c506adbab38d9902f1e0aec09701dded82a6c1749ad0b8df34e998f6f11fd8dbe0f70ac89ecafd09b9e4eac508d4bca8f70393a1ce9702f1bee2fd01f1fac8c15a000501e70149f2fa9924d4c1a51493dbc10ac7a3df059eadf314000601e70189976f838b24d197218e8115fdc10e000701e701aaa502000501e7013cf32183220c9707001a01e701b601020000110f0c1829060c0d0e0511010a020e0000001b0e0a0c081c16022709020c010a0e26000701db01010700810000000c9f2aa509861ff893c1e2d51394f28deeb308daf9d7e0dd06b1d0d9fa9102f3d39da09f01defedeacf974e6fac8a7358bf1f2a91fedc4aaff0acf96e3d509bfffbadd08da94b2ff0395aabe9f02f3b1bbd501f399bef95e000601d801a3bf9124eccbbd14a0f9f90ace9ba705a1e69b13000501d80186e19f6f838b24e99f218e81168bf90f000701d801acbd02000601d8019b2183220c9f06001a01d801a701010000040f1d22190105040101011813050f0403010101141a000704b60110a102000ca32aa909862082cba2f381139b93c891e708dde5fdf0e906b3dbedb0cd02f4ccd4d0a301dfc7ccb095758d8fd08b359d9eb0851ff7f8d0830ad2d2f08109c38ce2e908dd80b8830396aef6a302f4aae88101f3e8fa955b000601b901bbe1cd24f8d0c914a7c9950ad1d78b05a3c2af13000601b9018da36f838b24f5a3218e811693950e000701b901adc902000601b901af2183220ca306001a01b901a001000502f5010cab2ab109862097bae593d913a7d6bcd8cf08e3beca918106b7f2949dc502f6bfc3b0ab01e0d9a8b6cd75d9b9dfd335bff7abbd208ce19a8b0ad9cb88d909c9a7b38108e2d8c28b0398b7e6ab02f69dc0d901f587f0cd57000501bc014aeca6c52590dae114b4e7cd0ad8ced305a6fad714000501bc0187e5ab6fa881258dab218e8116a1cd0f000701bc01afe102000601bc01d72183220cab06001a01bc019301010000108d02000caf2ab5098620a1f2c6a48513adf7f6fc8308e6aaf0a18d06b9fda7d48102f7b8fae0af01e1a296b9e975ffcee7b735d1a3e999209795bf8f0add87958509ccb4db8d08e5c4c78f0399bc9eaf02f796ed8501f5d7abe9018f8efd974b84c981259cdfed14bbb6e90adc8ab705a8d6eb02cd89a1018891af6fcc8d2599af218e8116a8e90d809706cfcd03b0ed01e795798b3deb2183220caf0b810a8b0983038101e701a5694d372321150f0b0705030113108c010201bf00370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 181 0xf9d020005060195020100000f8f02011a11031c090817062707050c050200000f8d021508020203071118180b0105060118180b0602010101010218050f8b020300000eed3e00050601e90100050601e70100050601d90100050601cb0100050601c90100050601bd0100050601b50100050601ad0100050601a70100052401a1020907010601080c1c180906020501013908040101010116050200000e8d1f0005060187020100000e8302010900430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block72 (.nil))
      36 256 0x10ed0200050601d70100050601cb0100051a01c302170a470d021914030e0404040c0502000010b91500054c01ab0275031816021c0d0501010b0d15030c0b0101120510a9020b01052e01100a160101160211070d0c100504000010a30254070e0c080401022d050a0d0c0510a102030000109502010000108f4d00050601f70100050601f10100050601e70100056501e30206020210030a461a411d0224310502051200064701dd02040201290707117204240a1109030e1100053101d502091e1701090e01170129020512070e050fd3020300000fd10214030d0e0c0b220d013105040305070110050200000fc9020100000fb902013a00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block73 (.nil))
      34 173 0x12ef0200050601e50100050601df0100050601d30100050601c30100051d01ad02181d0705130f032f061102010c0512ab1200051f01a302010000129f02181007012904030e0901111d01020e05129d02030000128f2000052301f1021009032d031602070a040318100701021601120511ef0203000011d91e00050601d50100050601cb0100050601c70100050601bd0100050601b10201000011970201000010fd02010f00410101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1409,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 165 0xf9d020005060195020100000f8f020f0205010b0e141c0d041d230a02030110050200000f8d021b01240a0e170604021907110313010210050f8b020300000eed3a00050601e90100050601e70100050601db0100050601cb0100050601c90100050601bd0100050601b50100050601af0100050601a70100051801a102020f0c300b420a0501040a050200000e8f130005060187020100000e8302010900430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1409,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block75 (.nil))
      36 271 0x10ef0200050601d70100050601cb0100051e01c302072d030d0b151913060a050203020311000601a00110b90200055001ab0219010303041418160211010519180e070301120510a9021202043025041d0207050c0207100e0504000010a3021703041219010c1f020101192108053e00056d0110a102030000109502010000108f0e00050601f70100050601f10100050601e70100056d01e5020c0902010701101432010132070705010102121500051801df020a080303041818060f034602090e011100073501d5020f06040f240d0b130201012a06140301010112050fd3020300000fd1020c071017030f0916011918090107070110050200000fc9020100000fb902013e00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block76 (.nil))
      34 209 0x12f10200050601e50100050601df0100050601d50100050601c30100052101af020c022d0b101104010c06050311070910100512ab1600052101a302010000129f0215010302190810180b0d4104010101011005129d02030000128f2200051d01f1020a230d1648020505080303010c0511ef1200052101d90100050601d50100051b01cd021405035d03141b0115040a0511cb1000052101c70100052101bf020c0803032d0313051105023d04050102100511bd0203000011b10201000011970201000010ff02012a00410101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block77 (.cons rankEight1155Head1291component_02Block74 (.cons rankEight1155Head1291component_02Block71 (.nil))))
      27 2300 0x12ed02000b8f299509861d80bc9996a511b3bddbf3e30cb787c1d2d907f4befb9dad05e6bf9ed1a102d1bfd3df8f01cabfe5b9896a8984b097309bb0c4b91cf6e9f5ef09d2a3a7a508d0a097ad07f3e2fdef02f08add8f02d1a0ffa501dceceb890190c4ffd949cef98321bb948d1489f2bb0ac291a50690f28302ef90ad7ab08f7090a564a8ad21b88f218e81148889098fa70688cf03858d0199000601c101cb1ea1240b8f06001a01c101ec010005129d010b93299909861d8af3faa6d111b9df9697970cbbc3fdc7b507f7aba1adb905e8cab287dd02d2b98b8f9301cb88d3bca56aaf99b7fb30acdd82951d819e9af309d5dfb3d108d3adbfb907f6cf82f302f18f959302d29aabd101ddbca6a50190f980b549e9b7b721c7999914918f8f0ac5f5d106938cb702f094b97adc9370b8d164ccb921c493218e81148fa50992cb018f000501c1019901000601c101df1ea1240b9306001a01c101e101010000000b95299b09861d908feaeee711bceff3a8f10cbde29bc1e307f8e1b4b5bf05e9cffbe2fb02d2f5e6e79501cbad8abdf36ac2a3fbed30b5b3a1831d86b8adb509d7bdb9e708d4f493bf07f88585b502f1d1b19502d2d781e701dde483f301919380e349f6d6d121cd9bdf1494ddb90ac7e7e7069499d102f0d6bf7af29570cce764debf21ca95218e811492f309949d0688cf0386df019b000601c401e91ea1240b9506001a01c401db01000507d901d102000b99299f09861d9ac7cbff9311c391adcca50cc29ed7b6bf07fbcddac5cb05ebdb8f99b702d3ef9e979901cbf5f8c18f6ae8b983d130c6dfdedf1d90ecd2b909daf9c69308d881bbcb07faf18ab902f2d5e99902d3d0ae9301deb3bf8f0191c781bf4a91958521d9a0eb149bfa8d0acbcc930696b48502f1dacb7b9e9970f5936582cb21d699218e81149a8f0997c10688cf0387eb0198000501c40137fd1ea1240b9907001a01c401d0010009039c01c102000b9f29a509861daa9b9dd7d511ccc3c581b30cc8f9b1a5c907fff093dddd05eeebecab9102d5a5b19f9f01cce39dc5f96ba1d8cfa730e0e2bba91da0bb89ff09e093d8d508dcd5b7dd07ff9391ff02f49cbd9f02d586b0d501dfaad7f965c1f9b7449af09121eba8bd12cd92f909dfa2a704eae19b02cd89a17be09f65b8dd21e89f218e8114a4f9099cb70688cf0389bd0194000601d8019b1ea1230b9f06001a01d801c0010200000319141b021104031516070a02060401150008068b0112ab02000ba729ad09861dbf8adff8ad11d986b9c89b0cd1f2a98f810885c8dffdf505f38293988902d7989fffa701cdf4f9ccb16bee82deef3183bbb6e11db5a3d48709e78bf1ad08e2f087f50884eb9c8702f6a5ada702d6f989ad01e0c9ceb1668a97ff44cbb5892283b2d512dab1b109e699ef04ee99c379000501be01b8a76680f52280a7218e8114b3b109a2ff0688cf038bd517000601be01c31ea1230ba706001a01be01aa01000801be0112a102000bab29b109861dc9c2c188d911dfa7f3ebcf0888b5868e8105f58da6cec502d891d7afab01cebde7cfcd6c9497e6d33194e7f4bd1dbfd7f98b09eac7fdd908e5fdb0810887d7a18b02f7a9e5ab02d7f2b5d901e19989cd66aea7a344e3d7c5228fb7e112e180cd09e9d5d304eff5d773000501bb01e4ab66a581228cab218e8114bacd09a6a30688cf038ce117000601bb01d71ea1220bab06001a01bb01a001000807be01000bad29b309861dcedeb1d0ef11e2b8d0fda90889eb99968705f692f0a9e302d8ceb387ad01cee29ed19b6ca7a2aac5319dbe93ab1dc4f28bcd09eca683ef08e7c4848708898da3cd02f7ec81ad02d8af8bef01e1c0e79b66c0aef544efe8e32295baa712e4a89b09ebb3c504f0e3e102cd89a17cfaad66b7872292ad218e8114be9b09a7f50688cf038da7018c000601ba01e11ea1220bad06001a01ba019b01010000128d02000bb329b909861ddeb283a9b111ebeae8b2b7088e8dd2ae9905f9a3cdbbbd02da84c68fb301cfcfc3d6856ce0c1f69b31b7c0eff51dd4c0c39309f1c096b108ec988099088dafab9302f9b2d5b302d9e58eb101e2b8808566f6c5eb45949cbd22a7c1f912ee9f8509f0cd9b04f3adff02cd89a17dbcb366ed9922a4b3218e8114c98509aceb0688cf038ef901d3e76ef938ff1ea1220bb301a0001901d301128c0102000015041b020a0d180115022c16020201031017000705f50111ef02000bbf29c509861dfdd9a6dab511fecf979cd30896d2c4debd05ffc587def102dcf0ec9fbf01d1aa8ddfd96dd3818dc731ebc6a9891df3ddb29f09fbf4bbb508f5bff8bd0895f3ba9f02fcbffdbf02dcd193b501e4a6b1d95b000501bb0145dd83f122cbd19d13828cd909fb80c704f8c2bb02dbdd9f7ec0bf6f838b22c8bf218e8114ded927000701bb01929d02000601bb01bb1ea1220bbf06001a01bb01ee01000501bb01d702000bc929cf09861e97e4d9c3a3128ea2e8f595089de1a486db0684e0f8a78702dfa0b6d7c901d2e0a0e7df6eb2b5e1813296f5c3af1e8de08ee90a84cadaa308fda19cdb089d81c6e902ff8b89c902df80c2a301e5ed85df5a000601bb0199da8722e9ddfb1392d2df0a83d68104fce8ed02de8be97faec96f838b22e6c9218e8114f0df26000701bb0194fb02000601bb01ed1ea1220bc906001a01bb01d60102000011d302000bcb29d109861e9d80ca8bb91291b3c686ef089f97b78ee10685e6c282a502dfdd92afcb01d384d7e9ad6ec5c0a4f3329fcbe29d1e92faa1ab0a86a8e0b908fee7f0e1089eb7c9ab02ffcda5cb02dfbd98b901e694e3ad60000601bf01a5eba522efe0c11395faad0a85b3f304fdd6f702dec8ab7fc4cb6f838b22eccb218e8114f4ad26000701bf0195c102000501bf0139f71ea1220bcb07001a01bf01d2010200000107008111c902000bcf29d509861ea7b8ab9be51297d580aaa308a283dd9eed0687f1d5b8e102e0d6c9dfcf01d3cdc5ecc96eebd5acd732b0f89ff91e9daec6af0a89e4ece50981f598ed08a1a3ceaf0380d1ddcf02e0b6c4e501e6e49ec9018f8efd9746be8de122fbe5cd139cc9c90a88efd704ffb38b02dfc1af7ff0cf6f838b22f8cf218e8114fbc90d809706cfcd0396cd01e7956ef93a8b1ea1220bcf0b810a8b0983038101e701a5694d372321150f0b070503011311c8010201c200330101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2120 0xeff02000d9d2b99098614c7a8baa6df09ac86e0a8f106ed8dbe8cf5038ed7cae2fb01ef9af9d4fd7da6bfdda338fa9cfbed229691b0db0bb285e5c90a98b9aaf109b3dfd1bd03b2e8b8fb03919ff0bf01f0dff6d976cb83f359000501da01a2c6db03000901da019b81bb03000601da01c7fb77acd727e49d20eff717efab0e000701da01cef702000601da019120e5210d9d06001a01da01fe0102000013010101010129071d07080133140101010212000000762a0805071e01030218110718010e2a000a129c010da12b9d098609aef0bbc08506ef96deead9038fd093ead701efe3a5c0817dccb28f9f398bb9d8b122a0bc9bb70bb5bedebd0a9bc3ea8509b6cbd6c103b3ebf8d70392999ceb01f1a8de8d76eef2af4f000501b001ade9b703000901b0019ccb9703000501b00190f3d777d0e327f0a120eff717f6c70f000801b0018301000601b001a520e5200da106001a01b001f9010100000ef702000da32b9f098609b0a5a98bcf06f09baf99cb03908cb8aec501f087bbb5c37ddfaba89d39948886d322a5d1d0e50bb79b9af70a9d8989cf09b881d98303b4add8c50392d5f3810285e89bc3018e8cfbb142a897b925b3bae561000805ab01059db08504000505ab019189c577e2e927f6a320eff717fa950f000701ac01d0c902000601ac01af20e5200da306001a01ac01f601000509a201eb02000dad2ba9098609b7adcd85c106f5b2c184850392b9ef81eb01f1bca9818d7ebe89a59339bf8fedfd22bfbcdbcb0bbfe9c9990aa4e3a7c13a000601a901b6f6b7eb04000601a901adcbb38b04000801a90117f8bfc704000901a901b5e4c10191f6eb0186d4ef5b81a12894ad188c9b14000701a901d3a702000501a90142e120e51f0dad07001a01a901ea01000605a701b92bb5098609bfeadecafd06fbcea39db10395a3ca98ff01f395acc2997fafe0bb8739f2e683c922debd9bdf0bca94b3f50aae82e4fd36000701a90180f6ff03000601a901aee7b59f04000901a9018e81eb03000901a901b8edfd0192f9ff0187cdf35b81a128b8b918a1ef14000701a901d6cb02000b01a901b901001a01a901db01000601a901bb2bb7098609c19fcc96c706fcd2f3cca30395dfeedced01f3b9c2b7db7fc2d9d48539fbb4b1eb22e3d2d18d0bcbf0f0af0aafc884c707e2dadfd703bac2d6ed02cbc8f59d01af81b5cd5ab6e5e52faefebb1891ccf10cf5c5b30683d3cb03b9afc701938fed0187e2895b81a128bebb18a5bd73000701aa01d79102000b01aa01bb01001a01aa01d901010000000dc52bc1098609c8a7f090b90781ea85b6dd03988da5b09301f4eeb083a50180a1b7d0fb3aa6bc999522fdbddbf30bd4bf9ed10ab7a2a2b909d09883e503bd8bb693039addabf701f6b880e179b1d4cb56000501ab019aa4d703001101ab0193fd935b81a128dcc518b7c30c000701ab01bee502000901ab011f0dc503001a01ab01cd01000902cf01c502000dcd2bc909860785fcc6f2a50399feb7bfcb01f5ff87d9ad0180ed9cb4f33ac8f5d29d239293b1ab0bdbb190b90abdb7a0e109d5f08ded03bf92b5cb039cd084cf01f7c9cfc979f9b1c34d000501a401af8baf03001101a40194d4cb5b81a128f4cd18c5fb0c000701a401c0ed02000b01a401cd01001a01a401c401000508e6010dd32bcf098607898ab7fefb039bb3a58b9501f6ebc9b9f30181a687ffed3ae2e0dd8323a1d3d1b50be0c6c5e70ac286ffbf09da9295b303c0d7d595039e86879101f8b6ead77aaf979d4a000501ab01bed8b103001201ab0196955b81a12986d318d0e50b000701ab01c2b302000b01ab01d301001a01ab01bd0101030007058e01b702000dd92bd50986078c98a98bd1039ce892d6df01f7d88b9ab90181def3cae73afccbe7e923b193f1bf0be5dbfb950ac6d6de9d09deb49cf903c29cf4df039fbc89d301f9a485e57ae4fcf74d000501a701cea5b303001101a70195d7df5b81a12998d918dbcf0c000701a701c3f902000b01a701d901001a01a701b601000501a701b102000ddf2bdb0986078fa69a98a7039e9d80a2a901f8c4ccfaff018297df95e13b96b6f2cf23c0d491c90beaf1b0c30acba6bcfb09e2d6a4bf03c3e294a903a0f28c9501fa91a0f37b9ae2d142a897b923ddf2b555001101a1019699a95b81a129aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101b001000501a1019d02000df12bed098603a2bbc9858701fb8a929cd10183c2a1f6cf3be3f8938123ef94f1e70bfab1d0cd0ad995d99509efbcbb9103c8b1f38703a59493db01fcd8f29d7cbc93df470005019b018cd9bb030011019b0197de875b81a129e0f11986f70c0007019b01ca91020009019b011d0df103001a019b019c01000502ba019702000df72bf3098601fbf6d3fd970183fb8dc1c93bfde39de723fed591f10bffc785fb0adde5b7f309f3dec2d703c9f792d103a6ca969d01fdc68dab7cf1f9b9410005019f019ca6bd030012019f019fd15b81a129f2f71991e10b0007019f01cbd702000b019f01f701001a019f019601020000010700810e9302000dfb2bf7098601fcbeffe89b0184a0fff3c53c8efffaab2488fffccd0c82fffeef0ae0eff78709f6cac7db03cafad2ad03a7c3c2c901fe8ef4df7d95e7f54b0005019501a6d9e9030012019501cbad5b81a129fefb1998fd0b0007019501ccdb0200090195011c0dfb03001a01950192010200000e9102000dfd2bf909860184b3f98cc33c97cea8cd248e95b1fb0c84dcbba90ae2b596d109f880ca9d03cbbcb29b03a88098df01feb3a8b97da7df9342a897b924abf3bf128afae109bcccbf04a7979102cadad70198e19b5b81a12a84fd199ccb0d809706c9cb03cd9d01e5c3789d36d320e51b0dfd0af70a8b0983038101e701a5694d372321150f0b07050301130e900102019800370101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block79 (.nil))
      29 2361 0x10063c02051316010d0c0a1b0b0d00050bfa01170c01180a1a0c151b16010312020e00111398010caf2aab09862084cae1e1d3139cacedede508deabd4ec8b06b48ef9f9f702f4e3f1ced901dfd5c495cf7594b5ff9135a0c78b9f1ff9f7b9f90ad3a7e8d309c3d8e28b08e5c4c78f0396c8a0d902f796ed8501f3f893cf57000504aa014b84c98124faf7ab14bbb6e90adc8ab705a3ecbd14000501bb018795d96fcc8d2599af20eff716a8e90f000701bb01b0ed02000501bb013deb20e5220caf07001a01bb01a101010000108b02000cbd2ab9098620a8ecdecae913b28e85c6bf08e89dd3fd9106bbafacc29502f889f1a9db01e1d2ddcc9d769986ae8335dcebcf8d209e8dafbb0adfaf8fe909cebdbf9108efbed8dd039a94bfdb02fabfc89f01f68ca69d6feea8d364000501bc01a4e2f103000901bc01a9e9c703000601bc01aedb70cab725c3bd20eff716c28b0e000701bc01b4d702000601bc01b120e5220cbd06001a01bc018a0102030007109e010cc12abd098620b39b829fdd13b8a9e7dfeb08eb87af94a506bdb8cd9ff902f982bab1b701e29b89b7a176bef8dfff35ee88abd120a8b89a970ae2e888dd09d1c7fea508f2aadde1039b97ffb702fbb8f4cb01f6db99a17092978f5b000501b301b0dd02000a0eb801abc49303000501b30188dab770eec325cfc120eff716c9a70f000701b301b5e302000601b301c520e5220cc106001901b3011083020005109a010cc72ac3098613c1d3bb85ed08efa5f7f78306c0c6beaccf02fab7a7fd8101e387cb97e776f7e4aaf93687f3b6b720b7f8baa10ae7fdbe8b09d697dd8308f6cce5a7039cdd9f8102fceef78d01f7d1c5e751000a01c801c2d4a303000a01c8018c8502000601c8019c8171a4d525e1c720eff716d4910e000801c801b501000601c801e320e5210cc706001a01c801f901010000083d740e1c02180b0c020a10000805eb01f702000cc92ac5098613c4e1ac92c308f0dae5c2cd06c1cb8edbc102faf3ccc0ef01e3abe18da9778addc3f73690c1e4d920bd8defcf0ae9d9fac509d7dcfccd08f882e7e9039d9efeef02fdabcda301f7f8ffa954000a01b601c8d1ad03000901b601aef9ab03000601b601b1ef71b6db25e7c920eff716d7df0e000701b601b7fb02000501b6013eed20e5210cc907001a01b601f601000501b601f102000ccd2ac9098613cafd8eabef08f3c4c0d9e106c3d4afb9a502fbec95c8cb01e3f48cf8ad77b0cff5f336a1dec19d20c7b8daab0aed92f3b909dae7bbe108faeeeced039ea2becb02fea4f9cf01f8c7f2ad54000a01b601d4cbc103000901b601b0d3f703000501b60189ddcb71dae725f3cd20eff716defb0f000701b601b98702000601b6018120e5210ccd06001a01b601f0010005079d01e702000cd32acf098613d4a6e1d1f108f7e389bcbf06c6e2a0c5fb02fda183949501e4e0ced8f377e9bbc0ed36bbc9cc8320d6f8fab50af2a8a8e709dfb79abf08ff90f4b3039fe7de9502ffdafc9101f9be9ef354000a01b301e6c2df03000901b301b39be903000601b3019f957290f92685d320eff716e9e50e000701b301bad902000601b3019f20e5210cd306001a01b301e601000602ff01d52ad1098613d7b4d2dec708f997f7888906c7e6f0f4ed02fddda7d88301e584e4ceb577fcb4d9eb36c497faa520dc8eafe30af484e5a109e0fcba890980c6f6f503a0a9be83038097d2a701f9e5d8b550000a01cc01ecbfe903000901cc01b4898f03000601cc01b58372a2ff268bd520eff716edb30e000701cc01bb9f02000601cc01a920e5210cd506001a01cc01e3010100002c060938043304070404020102010e14000707b2010fdb02000cdb2ad7098613e0dea684c908fdb6bfeae706caf4e281c302ff9295a3cd01e5f1a6aefb78b5a0a4e536de83858b20ebcecfed0af99a9acf09e5cc98e70984e8febb03a1eeddcd0381cdd4e901fadc84fb55000901b30125feb78704000901b301b6d18103000501b3018af6cd72d991269ddb20eff716f89d0f000701b301bcf102000601b301c720e5210cdb06001a01b301da01020000000ce52ae1098613f0a3dbc3f70984bee3e4d906d08bf3ebfd0381bfcbf6f301e7a693fac57993fea1db37898aecb52185b9dad30b81e8c8f109eda6b6d9098bf78b8503a4b7bcf30383fd83d701fca1a4c5018e8cfb5b000502ea01269ca8b904000901b501baf3bf03000501b5018be3f373b3af26bbe520eff7178aa30f000701b501bfcf02000501b5013ff920e5210ce507001a01b501cb010100000faf02000cf92af50986148faec6c2d30992cfabd8bd06daba97c0f103869ab99dbf01ea8fef91d97ad1ba9bc737df9abb8921b98ff09f0b9385a5b509fcdaf2bd099a93a49903a9c8fbbf0388dbe1b301ffabe3d97488a1d75e000501b501bd8e9f03000901b501c3b8bb03000501b5018dbebf74e7eb26f7f920eff717aeaf0f000701b501c58b02000601b501dd20e5210cf906001a01b501ae01000501b501a702000cff2afb09861498d899e8d50996edf4bb9b06ddc888cdc70387cfa6e98901eafcb0f29f7b8aa5e6c137f985c5ef21c8d090a90b989adae30a81aad19b099eb5abdf03ab8e9b89038a91e3f50280a2909f74be87b158000501b501ce82a903000901b501c680ad03000601b5018089759dfd2789ff20eff717b9990e000701b501c6dd02000501b50140fb20e5210cff07001a01b501a6010200000fa102000d832aff0986149ef3fc82810999d7cfd2af06dfd1a9abab0388c7eff0e501ebc4dcdda37bb09898bd388aa2a2b321d2fafb850b9bd3d3d70a84b590af09a1a1b0e303ac91dae5038b8b90a10280f183a374e1f5ed5e000501e201d9a58503000901e201c7daf903000601e201abe575c28927968320eff717c0b50e000701e201c7e902000601e2018f20e5210d8306001a01e201a0010200001206091b0e3a150201170e0204060e0000001e044d100302121a03010210010302011028000701bd01010700810000000d852b81098614a281ed8ed7099b8cbd9df906e0d5f9da9d03898494b4d301ebe8f2d2e57bc391b1bb3892f0d0d521d890b0b30b9db090910a85faaff909a2d7b3a503acd3bad3038bc7e6b7028198bce574f3ed8b42a897b924def6b3128afae109bcccbf05c8c89f02cadad7018ec1d375d48f279c8520eff717c4830d809706c9cb03c8af01e5c3789d419920e5210d850af70a8b0983038101e701a5694d372321150f0b07050301130f9d010101b600310101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block80 (.nil))
      25 2025 0xbdb29d709861eaafef4eacf1299e5dfd9c908a2ffda85e70688cccac8c302e0fff3accd01d3e6abcdfb6ef8d3e5e532b6ebf48b1ea0f3f8ed0a8afbfdcf0982fcb3e708a9e7ddbb0380fee6cd02e3a2c9e901e6ffa3fb58000601d10186f59522fff28713b0b79d0a93a38304fffe8102cadad77fffcd6e9e9d239cdb20eff715919d26000701d20199f102000501d2013ac71ea1220bdb07001a01d201c701010000081a1503106618180204160a0b02130008039f0111ad02000be729e309861eca89dfe9ab12acb986a5cd08abbcebcba3068ee8ace1ef02e3e9cec3e101d5bfaf8f876feaaafbd932eac289d71ebff4b9810a95a6e8ab098c9bf1a308b2abecc7038489a5e102e68eceed01e8ebfd875b000501b90147cfdcc923a3e0c313c4a4f10a9dd6af05858de514000501b9018182e16e9e9d23c0e720eff715a6f10f000701b9019d9502000601b901831ea1220be706001a01b901ac0100050b9e010bf329ef09861ee994cae88712bf8cacf1d108b3f9fd90df0695848efb9b02e6d3a9daf501d798b2d09370dc8291cd339e989fa31edef4f9950a9fd1d3870995bbaedf08baeffbd3038793e4f502e8fad3f101ead8d69357000601e50198c3fd23c7ceff13d892c50aa889db058a9dc913000601e50185f56e9e9d23e4f320eff715bcc50e000701e501a0b902000601e501bf20e5220bf306001a01e50193010100000e0f36110148130401600202070b01021000000003110403060c1b2f1915110501050e28000a03a2010bfb29f709861efdf19291ef12cbc3f1a4a908b9cdb3bf87069996d0b6e302e8c4bbeaad01d8a98aa69b71a7e6f5c533c0d1d8ab1ef3cacecd0aa6c3c4ef099bd0ad8708c0c885db03899ae4ad02eaedacc901ebf6bc9b57000501b90148c988f523dfc3a713e5b0fd0aaf81a3058dd2e114000501b90182ddad6e9e9d23fcfb20eff715cafd0f000701b901a2d102000501b9013be720e5220bfb07001901b901118301010000000c872a8309861f9cfbfd90cb12de9797f0ad08c28ac584c3069fb2b2d08f02ebae9781c101da828de7a77299be8bb933f4a7edf71f92cb8ee10ab0eeafcb09a4efeac308c98c94e7038ca5a3c102edd9b1cd01ede395a75e000601e90191f0a92483b1e313f99ed10ab9b4cf0592e2c513000501e90183e0c16e9e9d24a18720eff715e0d10f000701e901a5f502000601e901a320e5220c8706001a01e901eb010100000b033018080b04190b0d0d020301030101011200000026051d130e0509160102181403041501102c000a09ab010c8d2a8909861facc1b2cff912e7c0eb96af08c6a98de7a106a2c0a3dce502ece384cd8b01daeecfc7ed72d2a9d6b3348e92f8dd1fa28baeeb0ab683e4f909a9bfc9a108cdae9cad038deac38b02ef8fb48f01eed9c1ed57000601d001b6a4832495a981148395bb0abecea50595aab713000601d001a28b6e9e9d24b38d20eff715ebbb0e000701d001a7c702000601d001c120e5220c8d06001a01d001df0101000009270b0a01020a24100405020c120008038e01d902000c912a8d09861fb6efd6a4ed12eddccdafdb08c992e8feb506a4c9c4bac902eddbcdd4e701dbb6fbb2f172f89c88af349fafd5a11facb699c70ab9bcdded09acca88b508d09aa1b1038eee82e702f088e0bb01efa8b4f15a000601bc01cec6bf24a1a3951489e4d70ac28a890597858313000501bc0184cde76e9e9d24bf9120eff715f2d70f000701bc01a8d302000601bc01d520e5220c9106001a01bc01d80102000010cd02000c972a9309861fc6b58be49b12f786a0d5dd08cdb1b1e19306a7d7b5c79f02ef90bba0b101dca3bd93b773b187d3a934b99ae0871fbbf6b9d10abed2939b09b199e79308d4bca8f70390b3a2b102f1bee2fd01f09ee1b760000501d20149f2fa9924b39ab31493dbc10ac7a3df0599ccf514000601d2018fb16e9e9d24d19720eff715fdc10e000701d201aaa502000501d2013cf320e5220c9707001a01d201cc0102000017134b0f181601011104010101010e140008038d01bf02000c9f2a9b09861fdb91d38e831383bde588b508d384e88fbb06abe9f782e702f181cdafe901ddb494e9bf73fcecb7a134dbd4998f1fd0cc8f890ac5c4858309b7aee5bb08da94b2ff0392baa1e902f3b1bbd501f1bcc7bf5a000601b901a3bf9124cb8edb14a0f9f90ace9ba7059d828d13000501b90185e6e96ebbdd24e99f20eff7168bf90f000701b901acbd02000601b9019b20e5220c9f06001a01b901be010005038d010ca32a9f09861fe5bff6e2f71389d9c7a1e108d5eec3a6cf06adf397e0cb02f1fa96b7c501ddfcc0d4c374a2dee99d34ecf0f5d31fdaf6f9e50ac8fcfdf709bab9a4cf08dd80b8830393bde1c502f4aae88101f28bbac357000601d401bbe1cd24d788ef14a7c9950ad1d78b059edcd913000601d40192c56edfe924f5a320eff71693950e000701d401adc902000601d401af20e5220ca306001a01d401b701010000040f02110a150317192f010b080203011016000701c10110a902000cab2aa709861ffa9cbe8cdf1396918bd4b908dbc1f9d4f706b285d99c9302f3eba8c6fd01df8d98aacb74eec3cd95358faaaedb1fefcccf9d0acfeeefdf09c0cea2f708e2d8c28b0395c4e0fd02f69dc0d901f3a9a0cb018e8cfbb14aeca6c524eefd9714b4e7cd0ad8ced305a291f102cadad70186e9fd6fa881258dab20eff716a1cd0d809706c9cb03afe101e5c3789d3dd720e5220cab0af70a8b0983038101e701a5694d372321150f0b070503011310a8010201ba002d0101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xfb10200050601a90100050601a3020100000f9f020302060203010317015b053b242f270a010112050200000f812100051c01fb0224090f2a1e1403010309050403010e050200000ef91700050601eb0100050601dd0100050601db0100050601cf0100050601c50100050601bf0100051f01b902050101210b04181001330a0605080e050eb71400052d01b101000506019f010005060199020100000e9502100201012b05150201740103111e0d0d10050e93020300000e9302012400430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block82 (.nil))
      36 275 0x1185020c19170f0a182405070d060203010e1200051a01ed0100053301e3020802170621020c61094c0b010c0502000010db022907181107161a180e07110208010e0510d92800052301cf0100052301c1020c0905021e1218110502180a0d010c0b0101120510bf1800051a01b90100054301ab020f1818018f250e0413080510a90203000010a502301a14040908060123030a060c070e0510a3026e03040326070f0c3a0d010d0b010e05040000108d0201000010854400050601fd0100052101f9020b0806161a2708012d040f020402010110050ff71600052b01f30100050601e90100050601e5020100000fdd02100c0106191412211912061701010e050fdb020300000fcd02012200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block83 (.nil))
      36 167 0x13b9020005060105560113830200050601fd0100050601f10100053201e1022a090d2501212503080512df0e00051901cb0223011e061829070e0703181204030e0512c90203000012bf1a00050601bb0100050601ab02010000128d0700050601f30100050601ef0100050601e50100050601e10100050601d70100050601c90201000011af021814043f040203330c0201070c0511ad02030000119702012000450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1399,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 238 0xfb10200050601a90100050601a3020100000fa1021114031c2d01010118150f0804010e050f9f021008150b181811070f05041802070205080112050400000f813400052001fb021a130541030101010712170a07050101010112050200000ef91b00050601ed0100050601dd0100050601db0100050601cf0100051b01c702021d161307642c1317070a050ec51000052101bf0100052101b9021504040318180e1707041c131502010210050eb71600052f01b301000506019f010005060199020100000e950211040230011404110301010101150304141912050e93020300000e9302012600430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1399,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block85 (.nil))
      36 305 0x1187020d1b0817015d0306030c03010c1000051e01ef0100053901e30217010d0a2a08060d020201181a070f01100502000010db020d040433100816020a09160402011801100510d92e00052101cf0100052101c1020101010111081701187206180d0b0217100510bf1600051f01b90100054c01ab0217010b0d2a1e18080101070601010e0510a90203000010a50204030a1d090414110710201206010e0510a30205070101180710010a0b5b202c04020707091205040000108d0201000010870202010f20190d040401011205021701100504120510856400051d01fd0100051d01f902100c0f390413012e02030e080c050ff71200052b01f30100050601e90100050601e7020100000fdd022d1b18180b080302081a0e0216010e050fdb020300000fcd02012200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block86 (.nil))
      36 179 0x13b902000506018f0201000013830700050601fd0100050601f10100053801e10207041a0f0801160217010d0b17110801100512df1600051701cb0204100b1818120608101719010c0512c90203000012bf1800050601bb0100050601ab02010000128d0700050601f50100050601ef0100050601e50100050601e10100050601d90100050601cb0201000011af021218080e0f0b15022a07090b02010101100511ad02030000119702012400450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block87 (.cons rankEight1155Head1291component_02Block84 (.cons rankEight1155Head1291component_02Block81 (.nil))))
      32 2734 0xb8128fd09861cc1edd2b49d118df4fe9fab0c9c9cda96b107e3b596bce505d9fcaa8ab902cbe787bef701c78ad1a5e168a48681bf2fb3a5d2911cb8b097d709bdbadd9d08bdd0a6e507e9e8eca102e9f08cf702cdf8a48b01d99087e1018f8efd9748b082cb20f2f5c513dec6c30aabb79d068995cd02e8f7e578a7f76f838b63aa83218e8120eff713eee70983e90688cf0381a30196000601c401851ea1240b8106001a01c401b501010000138b02000b8f298b09861ce68fcf9db311a3d695f8850cabe28fd5df07eda795cdeb05e19cdcd2d702cf8d8799f901c987eadcaf69a8d6b0b12fefca95ff1cdcc68d9909c9c284b308c8b583eb07f3e2fdef02edbcabf902d1a0ffa501dba49aaf0190c4ffd9498c88e5219ce18b13f7d3ed0ab8cab30690f28302ecc2eb79c0f97090a564a8ad21b88f20eff7148889098fa70688cf03858d019e000601c101cb1ea1240b8f06001901c101138a02000608fd0193298f09861cf0bdf2f2a711a9f1f891b10cb09ac3c3a307f090f0e4ff05e3a5fdb0bb02d085d0a1d501c9d096c7b369cec8e2ad3080e6f2c31ce6f0f7f509ccfafda708cbbfc2ff07f6cf82f302eebfebd502d29aabd101dbf38db30190f980b549a6af9121a8db9f13fee9f90abcaba706938cb702edc5ff79ecd570b8d164ccb921c49320eff7148fa50992cb018e000501bd019901000601bd01df1ea1240b9306001a01bd01ff01000601bd0195299109861cf5d584dce111acffe99e870cb2b6ddba8507f1c5deb0c905e4aacddfad02d0c1f4e5c301c9f4acbcf569e1c1fbab3089b5a0e51cec86ada309ced7b9e108cd84e2c907f88585b502ef81cbc302d2d781e701dc9ac6f5648c88fb43de99fb21aed8a912bcccf309d6cced04e28ccf74000501bd0182c364debf21ca9520eff71492f309949d0688cf0386df17000601bd01e91ea1230b9506001a01bd01f901000607bc0199299509861d8083a8b1d511b39bcbb7b30cb6ef91a7c907f4afb9c7dd05e6b3eebd9102d1babded9f01cabcd8a7f96a87b4ada7309ad1fda91cf6b197ff09d290b2d508d08fa1dd07faf18ab902f0858b9f02d3d0ae9301dce9b9f964aff7b743f6bcb721bad2bd12c39c8f09da88d104e3e79b02cadad77aae9f6582cb21d69920eff7149a8f0997c10688cf0387eb01d3e76ef937fd1ea1230b99019c001a01c101ed01000a01c1019f299b09861d8fc8ddf18311bcc59eddb50cbdc3df8bef07f8ce82aabb05e9c1dfc9e702d2efabb8e901cba99a88bf6ac09ff8a130b4bd888f1d85f1b88909d7a5e88308d4df80bb07ff9391ff02f1caaae902d586b0d501dddfe6bf64e5dd91449af09121ccc9db12cd92f909dfa2a704e6af8d02d494ff7aefe96e9e9d21e89f20eff714a4f90187000701c10189bd02000601c1019b1ea1230b9f06001a01c101dd0101000001070081000ba729a309861da4a5a59aeb11c8fce3908d0cc6b4c6e6f707fea1b8d8e305edd4a185af02d4e0bdc8a101ccb9f1dec76b8c84dc9930d6f6c1971d9ac78dc109de97d9eb08daf3fee30884eb9c8702f3d1aaa102d6f989ad01defdccc765adba8944cbb58921e4be8312dab1b109e699ef04e9e4a502d687877bc7a16e9e9d2280a720eff714b3b10192000701c0018bd502000601c001c31ea1230ba706001a01c001c70101000012bd02000bab29a709861daed3c8efdf11cf98c5a9b90ccaecfad4bb08818b93eff705efddc1e39302d5d986cffd01cd829dc9cb6bb1f78e9530e8939ddb1da4f1f89d09e1d0d2df08ddfebdf70887d7a18b02f4d4e9fd02d7f2b5d901dfccbfcb65d1a8c544e3d7c521f0b89712e180cd09e9d5d304ebbef102d7808b7bf2fd6e9e9d228cab20eff714bacd0191000701bd018ce102000601bd01d71ea1230bab06001a01bd01bc0100060a9601ad29a909861db3eadada9911d2a6b6b68f0ccd8994cb9d0882c081bbc105f0e292928502d695ab93eb01cda6b3bf8d6bc4f0a79330f0e1cbfd1daa87adcb09e3ad8f9908dfc3ddc108898da3cd02f596c9eb02d8af8bef01dff3f98d65e39fe344efe8e321f6b5a112e4a89b09ebb3c504ecac9702d7bccd7c88eb6e9e9d2292ad20eff714be9b0187000701b8018da702000601b801e11ea1230bad06001a01b801b701000601b801b329af09861dc3b09099c711dbd089dc910886deca9e9f05f3f0839edb02d7ca98dfb501ce92f59fd36bfddbf28d318accd6e31db9c7cdd509e8c2c4c708e493bc9f088dafab9302f6dbe9b502d9e58eb101e0eaa5d356000601b801949cbd2288acbf12ee9f8509f0cd9b04eef48902d8f2937ccab56e9e9d22a4b320eff714c98526000701b8018ef902000501b80138ff1ea1220bb307001a01b801a701000601b801bf29bb09861de2bafb98a311eea3b0a895088f9bdbe3db05fa8be5b88702dab3f3f6c901cfebf8e0df6cefb3888131bea2ecaf1dd8c88de909f2edafa308edb2f9db0895f3ba9f02f9e6a8c902dcd193b501e2d6fedf56000501b80145dd83f122ac9afb13828cd909fb80c704f483ed02dbdd9f7dcdc96e9e9d22c8bf20eff714ded927000701b801929d01e5c36ef939bb1ea1220bbf0e001901b801128902000507a1010bc929c509861dfcaed4acc511fde8e5e7c30896a3ffddcd05ffa2f7a2c102dce1aac9ef01d1a0e6aca96dce9184f731e9aad3d91df2b398cf09fbbbddc508f58d97cd089d81c6e902fcaf87ef02df80c2a301e49c9ea957000601bb0199da8722ca8cad1392d2df0a83d68104f8a6ab02de8be97ebaef6e9e9d22e6c920eff714f0df26000701bb0194fb02000601bb01ed1ea1220bc906001a01bb01f10101000011ed02000bcb29c709861e81c5e696ff1280f6d6f4990897d8eda9970680a7c7d1b302dd9dcf8ddd01d1c4fca1eb6de18a9df531f1f981fb1df7c8cdfd09fd9899ff08f6d2b797089eb7c9ab02fcf0e7dd02dfbd98b901e4c3d7eb60000601bb01a5eba522d089b71395faad0a85b3f304f993d102dec8ab7ed0dd6e9e9d22eccb20eff714f4ad26000701bb0195c102000501bb0139f71ea1220bcb07001a01bb01ec01000501bb01e302000bcf29cb09861e8bf489ebf3128792b98dc5089ac2c8c0ab0682b0e8af9702de969895b901d28da88cef6e86fccff1328395debf1e81f3b8d90a80d192f308f9dcf6ab08a1a3ceaf02fdf4a7b902e0b6c4e501e592caef5a000601bb01be8de122dc83cb139cc9c90a88efd704faee9d02dfc1af7efcb96e9e9d22f8cf20eff714fbc926000701bb0196cd02000601bb018b1ea1220bcf06001a01bb01e20102000011df02000bd129cd09861e918b9bd6ad128aa0aa9a9b089bf7b68bf50683b5b8de8902ded2bcd9a701d2b1be82b16e99f5e8ef328be48ce11e8788ee870a82adcfad08fba295f508a2d9d0f102feb687a702e0f39afb01e5ba84b160000601b801ca9eff22e280d5139ff1970a8acdc904fbdbc302dffdf17f92a76e9e9d22fed120eff714ff9726000701b801979302000601b801951ea1220bd106001a01b801de01020000000bd529d109861e9bb9bfaba11290bc8cb3c7089ee191a3890685bed9bbed02dfcb85e18301d2f9e9edb56ebfe89aeb329d80e9a51e91b3d8e30a85e6c8a108feacd58908a5c5d5f502ffb9c78302e1ecc7a701e688f7b5018e8cfbb146e2c1bb22edfae913a6c0b30a8e89ad04fdb68f02e0f6f57fbe836e9e9d238ad520eff71586b30d809706c9cb03989f01e5c3789d3aa91ea1220bd50af70a8b0983038101e701a5694d372321150f0b070503011311d5010101bb003f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2569 0xfc502000d832aed098613fdc983ec83098ac48db18d06d4c381a4810383c1af90af01e8c0e989e979e58097b737adf4b999219bc5ef8f0b8997a58509f3f1eb8d09a1a1b0e303a6d0ceaf038b8b90a101fdc9fbe973a1cfc7590006139601ed8f02000901b601bec6eb03000601b601c1af75c28927968320b9e517c0b50e000701b601c7e902000601b6018f20af210d8306001a01b601c4010203000802e801852aef09861480d1e5d685098bf6d18feb06d5c5f79cd70383fcf0aff901e8e4c3b6af79f7da96b137b6b4cfff21a0d2e3990b8af0f6b309f5b4c5eb09a2d7b3a503a791c1f9038bc7e6b701fdf0f4af73b3a9a154000501b201a2b59903000901b201bfb2dd03000501b2018cd6f975d48f279c8520b9e517c4830f000701b201c8af02000501b201419920af210d8507001a01b201c101000602e9019d2b87098614a5bafbce9d099cd4fe80d306e1e8fec4df0389c6ffaaf101ec90ffccf77bd89289e9389cb6e1c721ddedd4910b9fa4c6db0a87d586d309b3dfd1bd03ad9cacf103919ff0bf01f0dff6d97587ddd954000501b701e5969103000901b7019b81bb03000501b7018ed9f177acd727e49d20b9e517efab0f000701b701cef702000601b7019120af210d9d06001a01b701a101000802ea01000da12b8b098614abccbfa2a1099fba85be8f06e3eeeab68b038abe81ea8501ecd8b4a6837bfdc687dd38adb78f9321e887bca50ba2d7e9b70a8adabc8f09b6cbd6c103ae9e94850392999ceb0282928c8352000a01b301f0a6a503000901b3019ccb9703000601b301858577d0e327f0a120b9e517f6c70e000801b3018301000601b301a520af210da106001a01b3019b0100060ef401a32b8d098614aed5a18ca309a0ecc99ced06e4f1e0aee1038af9c389cf01ecfc8ed2c97c90a086d738b5f7a5f921ed94b0af0ba4b1bae50a8c9d96ed09b881d98303aedf87cf0392d5f3810282b984c950000501ba01050ca601f5eeaf03000901ba019db08503000501ba018f9acf77e2e927f6a320b9e517fa950f0008119801c901000501ba0142af20af210da307001a01ba0199010103000609d1010f8d02000dad2b97098614be818a9ead09a7e99bf6c306ea80ae8a8f038da389a7c101eeaed2b1a77cede281b938e0b897f72286d4f4e10bacf1d1cb0a93eadcc309bf8fe5cd03b1a3c9c1039585a1ef0283fbdfa7018ca2f89341bafcab2591d6e162000801ac0105a1a8ab04000501ac019086c178bd872894ad20b9e5188c9b0f000701a901b8cd02000901a901210dad03001901a9010f8c02000605ad01b92ba3098609b098b2aef706f091f1de9303908890e4fd01f084f0bccb7dddfdfb953993b9a0db22a5a2ad9d0bb78bb9df0a9cfafcf709c7d3f4d903b4a8fefd0397f1a6f301f4ddcac576ffc5c541bafcab22fb8ad356001201ac0187fd5b81a128b8b918a1ef0b000701ac01bbd902000b01ac01b901001a01ac01fd0100050d9a01fb02000dbb2ba5098609b1caf68dd506f194e7d6e90390c3d284c701f0a8cae9917df0d7fa8f399bf9b7c122aaafa1a70bb8e58b8d0a9ebdd7d509c989f79b03b4e9f2c70398adfd8901f581fe9f77919f9f52000501ac0180a4a903001101ac01919dc75b81a128bebb18a5bd0c000701ac01bc9b02000b01ac01bb01001a01ac01fa01000501ac01ef02000dc52baf098609b8c7c8e7ab06f6a3b5b2970392ed98a2b901f1db8ec7ef7ece99f4f139c6baa9bf22c3efe5d90bc1a5a1f30aa68b9dab09d09883e503b7aeb4b9039addabf701f6b880e177e9dfe152000501ac019aa4d703001201ac0189b95b81a128dcc518b7c30b000701ac01bee502000b01ac01c501001a01ac01ee01000505c101e502000dcd2bb7098609be91d7e2a306faaf8d94ef0394db9da0e101f2e9f7fa877f9981f0d939e8bb84d722d8a3b6810bc88be7ab0aac9688a309d5f08ded03b9b282e1039cd084cf01f7c9cfc978b0c6c952000501a901af8baf03001101a90192dfe15b81a128f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a901e401000605bc01d32bbd098609c2a9a2febd06fdb7eefef103968de0ffbf01f3d586ffd97fd18fedc73a81fbc98922e7ca929f0bcd98dbb50ab0de98bd09da9295b303baf4ddbf039e86879101f8b6ead778e5d3d74e000501c101bed8b103001201c101a0bf5b81a12986d318d0e50b000701c101c2b302000901c1011f0dd303001a01c101dd010100001b15170205170112010201010118181102061218000708f3010ed702000dd92bc309860780c0d0e8f30397c0a4de9d01f4c09685ab0180899deab53a9bbc8dbb22f6f0eebd0bd2a5cfbf0ab5a6a8d709deb49cf903bcb7b89d039fbc89d301f9a485e5799ae0e54e000501ab01cea5b303001101ab0193e19d5b81a12998d918dbcf0c000701ab01c3f902000b01ab01d901001a01ab01d601020000010700810ed102000ddf2bc909860783c9b2d2f50398f2e8bcfb01f5aba58afd0180c1abe7a33ab4fcd1ed238697cadb0bd7b2c3c90ab9eeb8f109e2d6a4bf03bdfa92fb03a0f28c9501fa91a0f379cfedf341bafcab23ddf2b55f001101a70194a1fb5b81a129aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701d0010200000ebd02000df12bdb0986078ce3d890fb039d8ab3d99501f7ecd29bf30181e9d5dded3b81be9f8323b48bdfb50be6d99fe70ac7c6e9bf09efbcbb9103c2c2a39503a59493db01fcd8f29d7aef959d530005019e018cd9bb030011019e0195e4955b81a129e0f11986f70c0007019e01ca91020009019e011e0df103001a019e01bc01000504f5010df72be10986039ebcf7b7f301f8d7e1a1c50182a1e3dadb3b9afee3b523c3b2bbd30bebe693f10acc8ef9d909f3dec2d703c484fdf303a6ca969d01fdc68dab7ba4a2ab440005019e019ca6bd030012019e01a4f35b81a129f2f71991e10b0007019e01cbd702000b019e01f701001a019e01b5010006019e01fb2be50986039fb3f9f78701f99f95fad10182c797d8cf3babff918123cdcca3e70bef99b6cd0acf94af9509f6cac7db03c586e58703a7c3c2c901fe8ef4df7bc7d5df430005019e01a6d9e9030012019e01d0875b81a129fefb1998fd0b0007019e01ccdb02000b019e01fb01001a019e01b101010000000dfd2be70986039fefbb96d101f9c2f0a7970182d9f1d7c93bb4bfa7e723d2d997f10bf0f387fb0ad0d789f309f880ca9d03c5c7d8d103a88098df01feb3a8b97bd9afb94a0005019b01abf3bf030011019b0196e5d15b81a12a84fd199ccb0c0007019b01cd9d020009019b011d0dfd03001a019b01af010100000ea302000e892bf3098601fb998eb2bb0183ca8dd1a53be7c0b0cb23f1a6d0ad0bfb8cf08f0ad9e7aaa70a80c4d9a903c8cd8e8d03aaec9de302808dded57cc3c9d541bafcab24cb8dc311ed96a309acffbd04a08bb302c6ba850197e78d5b81a12aa98919b29f0d809706bee103d0a901e2c976d735f920af1c0e890ae50a8b0983038101e701a5694d372321150f0b07050301130ea20102019e003f0101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block89 (.nil))
      27 2229 0x1d1707230810030301310c0704020e0f0008038501d302000cab2a9509861fc5ccab809d12f6c7b3b3ab08cd94e8e8e506a7c2bbe6b902ef86f8a2f701dc9de1e1e173ae88c5bf34b7ecce911fbb8dfbd70abeafa99d09b0fad2e508e2d8c28b0390a8f0f702f69dc0d901f098c3e16d96e4cf5e000501b801b2a1c503000901b80199bbd303000601b8018bf76fa881258dab20b9e516a1cd0e000701b801afe102000601b801d720af220cab06001a01b801d2010006038501af2a9909861fcfe9c6b6f912fcd8f787af08cff9f0a6a106a9c8a7d7e502effdfae28b01dce596baed73d3bcc3b334c8ecfbdd1fc5a7e3eb0ac1e2cbf909b48088a108e5c4c78f0391aad88b02f796ed8501f0e6b4ed6dba98835a000501cd01be888103000901cd019b93b703000501cd0185b78b6fcc8d2599af20b9e516a8e90f000701cd01b0ed02000501cd013deb20af220caf07001a01cd01cb0100050dc3012f010f0416022312010a0a000703a10110b302000cbd2aa709861ff3cfe6b6bb139296a3edbd08d9dbcabdb306b0dce1a4bf02f39ec3bf9101dedf8ef2d774d6b2bc893584ae9ba71fe98290b10acdd685bb09bed383b308efbed8dd0394f1819102fabfc89f01f2f780d76eb68bf95f000501b801e7aed303000901b801a186d503000601b801ce9170cab725c3bd20b9e516c28b0e000701b801b4d702000601b801b120af220cbd06001a01b801b201000604e101c12aab09861ffded81ed971398a7e7c1c108dcc0d1faef06b2e2cd95eb02f495c5fea501dfa6c3cbe374fbe6b9fd3595aec8f31ff39bf8c50ad189a89709c1d8b8ef08f2aadde10395f2e8a502fbb8f4cb01f3c4f1e36ed9bfad5a00050c9b01f3958f03000901ed01a2deb903000501ed0186f9a570eec325cfc120b9e516c9a70f000701ed01b5e302000601ed01c520af220cc106001a01ed01ab010100000405032b0515030f04052d0102020a070501120000001f01040e220f091104030e220c0b0101102c000501010704b40100000cc72ab10986208d98eaffa113a1c28cffc708e0d89d978906b5ebaeffed02f5c889dd8301e091d2d1b575b3f4b6eb35aeef8da52082c2d4e30ad6969ca109c6a0c98908f6cce5a70397b5c38302fceef78d01f4b9dbb559000a01bc0184eee903000901bc01a5a28f03000601bc01ba8371a4d525e1c720b9e516d4910e000801bc01b501000601bc01e320af220cc706001a01bc01a101000504b2019f02000cc92ab309862092a7b8dacf13a4caeee9c908e28ae0f5e706b6eea4f8c302f683cafccd01e0b5acfdfb75c6ceb5e535b7afa48b2087cfc8ed0ad7efedcf09c7e3a3e708f882e7e90397f6b6cd02fdabcda301f4e0d3fb5a000a01b9018ae28703000901b901a68e8103000601b901cfcd71b6db25e7c920b9e516d7df0e000701b901b7fb02000501b9013eed20af220cc907001a01b9019e01000605e201cd2ab70986209cc4d491ab13aadcb2bdcd08e4efe8b3a306b8f490e9ef02f6facdbbe101e0fce1d78775ec82b3d935c8afd1d72091e9b1810adba390ab09cae8d9a308faeeeced0398f89de102fea4f9cf01f5aec58756000a01bd0196c8c303000901bd01a7e5e503000501bd0187fae171dae725f3cd20b9e516defb0f000701bd01b98702000601bd018120af220ccd06001a01bd01970101000001070081000cd32abd098620abf0bda3b513b3f6d7fbd308e987b3cfbd06bbfcf2d3f102f8ad919abf01e1e7f0dcd976a490b0c735e1f0968920a1908d9f0ae0b084b509cfb0e9bd08ff90f4b3039abaf8bf02ffdafc9101f6a3aed961000a01b601a8a29d03000901b601aaa9bb03000601b601bbbf7290f92685d320b9e516e9e50e000701b601bad902000601b6019f20af220cd306001a01b6018d01010000108b02000cd52abf098613b6ffb9e5d508eab9f7ae9b06bcffe8ccc702f8e8d2ba8901e28bcb899f76b6eaafc135eab0acef20a69d81a90ae289d5e309d0f3c49b0980c6f6f5039afbec89038097d2a701f6caa79f5a000a01b601ae95bb03000901b601ab95ad03000501b60188d18972a2ff268bd520b9e516edb30f000701b601bb9f02000601b601a920af210cd506001a01b6018a01020000108102000cdb2ac5098613c099dfa3db08eed1c2cab506c088cab6c902fa9b9698e701e2f6da8ef176eef8acaf3683f0f1a120b5c3ddc70ae796c9ed09d5bbd4b50984e8febb039cbec6e70381cdd4e901f7bf90f15a000a01b301bfef9503000901b301add98303000601b30191e772d991269ddb20b9e516f89d0e000701b301bcf102000601b301c720af210cdb06001901b301108002000504c5010ce52acf098613cfc5c8b5e508f5ce95a48b06c5979891f702fcc4dcb6d901e4a99dedcf77ccbaa79136aeb1e39f20cf84a1f90aefd6e0d309dd899a8b098bf78b85039f8388d90383fd83d701f981ebcf018ca2f855000503920125ddafab04000901dd01b1f4bd03000501dd0189fdd973b3af26bbe520b9e5178aa30f000701dd01bfcf02000501dd013ff920af210ce507001a01dd01f1010100000202021b0b0c180115023d0504040e00000002020101012f010e030197170117020e27000a02ee010cf92ae3098613ee9d9ad9f90983c7bad7b706cfb4b3c8d3038197e8f2bd01e78ea5ab8b7987be9cd53783b3c79b218285aadd0b80d78e9f09eca4a5b7099a93a49903a48c8cbd0388dbe1b301fc87a18b72c98f8555000501b5018184dd03000901b501baabb103000501b5018bd5bd74e7eb26f7f920b9e517aeaf0f000701b501c58b02000601b501dd20af210cf906001a01b501d3010100000fcb02000cff2ae9098613f7b7c097ff0987df85f3d106d2bd95b2d50382caacd19b01e7f9b4b0dd79bfcc99c3379cf48bcd2191ac86fb0b85e482a909f0ecb5d1099eb5abdf03a5cee79b038a91e3f501fcfc8add72fe9c9341bafcab2491dcfb11ed96a309acffbd05bcef8702c6ba85018c969b759dfd2789ff20b9e517b9990d809706bee103c6dd01e2c976d740fb20af210cff0ae50a8b0983038101e701a5694d372321150f0b07050301130fca010201b800330101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block90 (.nil))
      24 1999 0x60f0318182704050b0805180d06040f000503b501030101011a08100184500301010d00060b8a010701be0100000bd529bf09861de9d89da7e311f2cec4e4d508919887ff9b05fbc4eca1c702db8882d58901d09eb4e69f6d89eaf2c131caa4f9ef1ddfe2fca909f5a0fee308efc6959b08a5c5d5f502fac2878902e1ecc7a701e38e849f59000501bc0146e2c1bb22b4c6bb13a6c0b30a8e89ad04f59cad02c6ba857dec896ce8d7238ad520b9e51586b327000701bc01989f02000601bc01a920af220bd506001901bc01128502000a03b801db29c509861df98486b9ed11fbe8eaa2db0895afd39bb505fecdce8bc902dcbac6b3e701d189c3ebf16dc1f8efaf31e3e5bea11def89d8c709faadf2ed08f48ea5b508a9e7ddbb02fc84e1e702e3a2c9e901e482edf156000601fc0186f59522c6a09513b0b79d0a93a38304f7e08302c6ba857eace76ce8d7239cdb20b9e515919d26000701fc0199f102000501fc013ac720af220bdb07001a01fc01050b8201051318151a0115030411280902010e000000110104051813082c01130e0e04120202102300080aee01070118172c17011a02010e030403011010000a07ce010be729d109861e97dbd8de81128e9db59ee7089ddee9d3e90684df91dfcd02df9fcdf1a301d2dfe1f7956eb294e98b3296e6c7851e8dd791830a84c7db8108fd9ec5e908b2abecc702ff8a97a302e68eceed01e5ecc19557000501bc0147cfdcc922e9d3c913c4a4f10a9dd6af04fce7af02c6ba857faea36ce8d723c0e720b9e515a6f127000701bd019d9502000601bd018320af220be706001a01bd01db0101000001070081000bf329dd09861eb6b3ab829512a0d2809af308a68e808c9d068af0d5b3d102e284d5aedf01d4b68082b96fa2b0e2e732c9e7cfe91eaca4c9bf0a8ee1c3950986aee69d08baeffbd303828fccdf02e8fad3f101e7d694b961000601bc0198c3fd238d86fd13d892c50aa889db0581eedb13000501bc0180afdf6ce8d723e4f320b9e515bcc50f000701bc01a0b902000601bc01bf20af220bf306001a01bc01c10101000011b102000bfb29e509861ecaede1efcd12acf587c2fb08abd88f8795068efcad96a902e3f2daad8701d5c4e9b4d16fed98decf32ebe8ab811ec0d899e70a95c888cd098cb9d19508c0c885db0384939b8702eaedacc901e8f1f6d160000501b90148c988f523a4d3f508000901b901859ea303000501b9018186876ce8d723fcfb20b9e515cafd0f000701b901a2d102000501b9013be720af220bfb07001a01b901b001000607de018729f109861ee9c5b493e112bfa9d2bf8708b487a5bfc906958df0eaad02e6d7e1eac301d79b87bff570ddb4d8ab339ee9b3e51edfa5d2a30a9fe1f0e10995c9f1c908c98c94e7038798d0c302edd9b1cd01eadbc9f5018ca2f8934991f0a923c887a963000901b8018aa5cf03000601b80187c36ce8d724a18720b9e515e0d10e000701b801a5f502000601b801a320af220c8706001a01b80197010006039c018d29f709861ef8f19da5eb12c8c3f7fd8d08b89ef0dbe3069896d2d4af02e88aa5c9a101d88696c5c77195c2d59933b8a9f8971eeeccaec10aa4eee4eb099a9281e308cdae9cad0388dbaba102ef8fb48f01ebd0b3c76b8da3895a000501e401d9e18303000901e4018ce9a503000601e401c8a16d99a724b38d20b9e515ebbb0e000701e401a7c702000601e401c120af220c8d06001a01e4018b01010000211803080f010c1d020202012f0410010104120000000104210e170318062a0a09060c28000a0680010c9129fb09861f838eb8dcc712ced5bbd19108bb83f8999f069a9cbec5db02e981a888b501d8cdcb9ed371baf6d38d33c9aaa5e31ef8e696d50aa8a287c7099d97b79f08d09aa1b10389dd92b502f088e0bb01ec9ea4d36bb0d6bd5b000501b801e5c7bf03000901b8018ec18903000501b80182f3b56dbdb324bf9120b9e515f2d70f000701b801a8d302000601b801d520af220c9106001901b801118302000504c1010c972a8109861f92baa1eed112d7efe18f9708bf9bc3b5b9069da5a0afdd02eab3ebe79301d9b8daa4a571f384cffb33e2eaea951f888cf2f30aadaefbd109a1dfc7b908d4bca8f7038b9fed9302f1bee2fd01ed938ea56be5e3cb41bafcab23f7a19963000901d1019184df03000501d10183b4936df3c524d19720b9e515fdc10f000701d101aaa502000501d1013cf320af220c9707001a01d101f7010100000f030101042a1a710601161f10040e14000702f80110e902000c9f2a8909861fa6f4d8dc8912e492e8b79f08c4e5d2b0b106a1b0f892b502eca1f0e5bb01dac7c3d6bd72bdeccbe33484ebc5ad1f9cc0c39b0ab495c18909a7eab2b108da94b2ff038da3bbbb02f3b1bbd501eeaef0bd6caccab35f000501b8018eee9103000901b80194b4a703000601b8018abb6ebbdd24e99f20b9e5168bf90e000701b801acbd02000601b8019b20af220c9f06001a01b801e801020000000ca32a8d09861fb191f492e512eaa4ac8ba308c7cad9eded06a3b6e483e102ed98f3a4cf01db8ef8afc972e3a0c9d73495ebf2f91fa6daabaf0ab7c8e3e509aaefe7ed08dd80b883038ea5a2cf02f4aae88101eefce1c96ccffde741bafcab249ad4cd11ed96a309acffbd05968c8b02c6ba850184b5cf6edfe924f5a320b9e51693950d809706bee103adc901e2c976d73daf20af220ca30ae50a8b0983038101e701a5694d372321150f0b070503011310e1010101bb002d0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block91 (.nil))
      26 2491 0xb8f28f909861cb6d8fdaa9911879be4e68f0c97b8b5db9d07e0afc58bc105d7decca28502cae59783eb01c6bcdacf8d67fb9d97932fa0dedbfd1cad9f9dcb09b9dfdf9908baa7adc107f3e2fdef02e8e2b9eb02d1a0ffa501d8bb898d62b28fe343b9e6a120e685a112b2d68909d1b39704d7dc9702d0b0ef77f8eb6ce8d721b88f20b9e51488890189000701bd01858d02000601bd01cb1ea1230b8f06001a01bd01c301000601bd019328fd09861cc0f698e0f5118dada8ba930c9be9c1bbe907e394ccc8fd05d9e4b893b102cbdc99c2ff01c7848fa89968a0d195872fb1df89c91cb7b985df09bd9381f508bdace2fd07f6cf82f302e9e4a0ff02d29aabd101d988fa9962d5c39743d288dd20f1ebdd12b9a5a509d4eefb04d9b3fb02d1a9f378a3ff6ce8d721c49320b9e5148fa50187000801bd019901000601bd01df1ea1230b9306001a01bd01b701000601bd019528ff09861cc684e6bca31190b68aa4950c9e8287ac8f07e4c790a7db05dae7ae8c8702cc97dae2c901c7a7e9d4df68b3ab94812fba9fa0af1cbcc5f9e909beecd3a308beefbddb07f88585b502eaa594c902d2d781e701d9aff2df62e79cf143de99fb20f7defb12bcccf309d6cced04da9fed02d1e6b578b9c96ce8d721ca9520b9e51492f30187000701bd0186df02000601bd01e91ea1230b9506001a01bd01b101000601bd0199298309861cd0a281f2ff1196c7cdf8990ca2b3938cdb07e7ac97e59705dced99fdb302cd8edda1dd01c7ef9eadeb68d8df91f52fcb9fcdfb1cc6dfe1fd09c29ff5ff08c1f4f39707faf18ab902eba6fbdd02d3d0ae9301d9fde3eb638ad0a543f6bcb72183c5b712c39c8f09da88d104dbf7d102d2dfb978e4dd6ce8d721d69920b9e5149a8f0187000701bd0187eb02000501bd0137fd1ea1230b9907001a01bd01a50100050fc8010b9f298909861cdfcdeb8589119fe1f3b69f0ca8fce4ddcd07ebc3e381b105dff5fbe7b502cec1a180bb01c8daadb3bd6990ed8ee32fe4e092ad1cd686be9b09c7acea8908c6bd83b107ff9391ff02ece9d6bb02d586b0d501daf2cdbd63bfddb3449af09121959f9112cd92f909dfa2a704debba702d494ff79a5bb6ce8d721e89f20b9e514a4f90188000703a90189bd01e2c96ef9389b1ea1230b9f0e001901c101139302000503a901fd02000ba7299109861cf488a1f2c111ac84fadea70cb1defc9ee507f18df1fca905e481d3ca8d02d0afa5fee301c9e996e5d569dbd58acb3086e0edc51ceaba8ec309ce93afc108ccc7eea90884eb9c8702eeeda4e302d6f989ad01dc8eafd560000601e801cbb58921acec8912dab1b109e699ef04e1eaef02d6878779fbe36ce8d72280a720b9e514b3b10d809706e6bb038bd501edb376d738c31ea1230ba73b001a01e801fc010200001304171a230c0a0e0124010c0c0000000310020b2602181816010118100501031026000b07f501ab299509861cfea5bda99d11b296beb2ab0cb69087ffb107f3f2f9b9e505e687bfbbb902d1a6a8bdf701cab0cbbee16a818988bf3097e19b911cf4d3f6d709d1c6d29d08cfcda3e50887d7a18b02efef8bf702d7f2b5d901dcdca0e15c000601c101e3d7c521b8d2c512e180cd09e9d5d304e3c2d302d7808b7aa6f76ce8d7228cab20b9e514bacd26000701c1018ce102000601c101d71ea1230bab06001a01c101f101000502ff01ed02000bad299709861d83b48b84cb11b59fa09cad0cb8a8cdefd707f5a5bd98c305e78ab5b48f02d1e1e9ddc101cad4a5eba76a93e387b930a0a1b1f71cf9e0eae109d3a0a3cb08d18ffec308898da3cd02f0afffc102d8af8bef01dd8399a760000501be0144efe8e321bec5e312e4a89b09ebb3c504e4aec502d7bccd7abcc16ce8d72292ad20b9e514be9b27000701be018da702000601be01e11ea1230bad06001a01be01ec01000607e901b3299d09861d92dff496d511beb9c5dab30cbef29fc0c907f9bd88b4dd05ea93979e9102d394adbc9f01cbbfb4f0f96acbf184a730b9e1f6a91d8987c6ff09d8ad97d508d5d88edd088dafab9302f1f2da9f02d9e58eb101ddf882f95c000601bb01949cbd21d09fbd12ee9f8509f0cd9b04e6f29b02d8f2937afd9f6ce8d722a4b320b9e514c98526000701bb018ef902000501bb0138ff1ea1230bb307001a01bb01db01000504f001bd02000bbf29a909861db1b7c6bae911d0ee90d6bf0881ec9eed9105f0a4daf29502d5f9b4f9db01cd95d2fc9d6bbc8cfe8330ece2ff8d1da7d4ffbb09e2c6ffe908dee8af910895f3ba9f02f4f88fdb02dcd193b501dfe1d69d5a000501d30145dd83f121f3d2f113828cd909fb80c704ebf9c702c6ba857bfedb6ce8d722c8bf20b9e514ded927000701d301929d02000601d301bb1ea1220bbf06001a01d301bc010200000e1e042a14083202020f05010c12000501e70101070081000012a302000bc929b309861dcb80cb83cf11e099f9e8c90888e8f1c6e705f5b3a8cdc302d8a2fb97cd01cec896dafb6c99cef8e53197a3f18b1dc195c3ed09eb8796cf08e6b5f4e7089d81c6e902f7bcd1cd02df80c2a301e1a4b0fb61000601e20199da87229193871392d2df0a83d68104f0958102c6ba857ceacd6ce8d722e6c920b9e514f0df26000701e20194fb02000601e201ed1ea1220bc906001a01e201a20102000002021a012f010828250602020112000512011405011c2b050b08171e060e04010e0f000a04b2010bcb29b509861dd08f98defd11e3a2dbd2cb088a9bb5a5c505f6b69ec69902d8debcb79701ceebf187c16caca8f7df319fe487f11dc6a2b7f709ece0e7fd08e7f8cfc5089eb7c9ab02f7fdc59702dfbd98b901e1cba9c157000601bb01a5eba5229786a51395faad0a85b3f304f180f313000501bb0180976ce8d722eccb20b9e514f4ad0e000701bb0195c102000501bb0139f720af220bcb07001a01bb019d01010000129502000bcf29b909861ddaacb495d911e9b49fa6cf088d80bce38105f8bc8ab7c502d9d5bef6ab01cfb3a5e0cd6cd1dcf5d331b0e4b5bd1dd0bca08b09f0948ad908eafe858108a1a3ceaf02f8ffacab02e0b6c4e501e2999acd60000601b801be8de122a2ece1139cc9c90a88efd704f2d8d713000501b801abab6ce8d722f8cf20b9e514fbc90e000701b80196cd02000601b8018b20af220bcf06001a01b8019401020000000bd129bb09861ddfbb81f18711ecbd8190d1088eb380c1df05f9bf80b09b02da918095f501cfd7808d936ce4b6f4cd31b9a4cca31dd5c9949509f1eddc8708ecc0dfdf08a2d9d0f102f9c09ff502e0f39afb01e2c09393018ca2f89346ca9eff22a8dfff139ff1970a8acdc904f3c4c902c6ba857dc0f56ce8d722fed120b9e514ff970d809706bee103979301e2c976d73a9520af220bd10ae50a8b0983038101e701a5694d372321150f0b0705030113128f010101bb00310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xfcd0200050601c70100052101c502020116320e0502020118081c0a01010110050fc3020300000fa31c000506019d01000506019b020100000f8f0215151a04210503040219140411080e050f8d1a00053501ff0100050601fd0100050601f10100050601e70100050601df0100051d01d90242051918041414042c0402170c050ed7020300000ed11800050601bd0100050601b70100050601b30100050601b1020100000ea502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block93 (.nil))
      36 226 0x119b02000506010501ab0111850207090601154c1f1e080101020c1000057f01fb0100052101eb02440812021818080d030c0c1802110204100510e91600051f01e30100051f01d502060b071602300b0a122b0c0101010e0510d31400052101cd0100052101b5020e030402012904021816010101122f08100510b30203000010ad1c00051e01a30212181602181305300404050702010101100502000010a119000506019901000506018f01000506018d0201000010830700050601f3020100000fd5022b051818170109010c0101300504080106011205021d00470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1381,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block94 (.nil))
      36 291 0x13c70200050601bb0100050601b50100050601a9010005060105650113810200051e01f5020b071632180612150b050602010101011200064101ef0100050601df0100050601bf0100053501a502170c010e52070d0c0d0305140c0512a30203000012a11800050180010112121e065c121b1f0d040810050200001297130005060193020100001289021a04122418090c02070f031815020101100512870207220d0116021104030711160d020b01102e00054a01fb02050118092106110402012e010d020a01100511f91600054801df027106130f1d0a2b1b0101041301010e0511dd020206020501193018041202370b05015f0e050601140504000011c502141d011714051502122d030501020e0511c30203000011b302014b00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_02Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1381,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xfcd0200050601c70100051f01c5020b0c01180b09042b04012d100b010e050fc31400051f01a30100051f019f0205082404041f0d300c08020101010e050f9d020300000f9b020100000f8f020b1418061e050201011b181305010e050f8d3300053301ff0100050601fd0100050601f10100050601e70100050601e10100053601d902254a021b1501050d08010a050ed71000051b01d30206110118182b0514040411031502010110050ed1020300000ebf1c00050601b70100050601b30100050601b1020100000ea502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1381,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block96 (.nil))
      36 266 0x119b02000506018f020100001187020e0b071817013014012401040a010e0502000010fb1d00052101eb0213020101140506110118781020031204100510e91600052101e30100052101d50202010b061b050d7c040201181a140201100510d31600051f01cd0100051f01b50202121e0f140603011407180214030e0510b31400055a01af0100053901a5021204010c030a1701181818180d0301040301120510a3027104010119080507041811040318210803030101140504000010a134000506019b0100051b01910205083e0a6833090407120a05108f02030000108d0201000010831c00050601f3020100000fd502062d01800e050118041d0409030c05021800470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1381,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block97 (.nil))
      36 315 0x13c70200050601bb0100050601b50100050601a901000506010501820113810200051e01f50202401504020412060118020708010601101300055e01ef0100050601df0100050601bf0100055201a702160402181701150102060b34030a0e01100512a50212050503010a043a1830090d01020e0512a30205000012a102190d1701100813020201150317010207040401030301160502000012974d000506019302010000128902040d051a1828050216030a0e1501010210051287020101171a7812040f1e07070707020e2c00054601fb020c05231331140417011305010c0511f91200054801df020f0a04311a0e07020117010b0d120601100511dd020c26180d04020504140c0b03070706010101120504000011c5021224022f100207300a04070201010e0511c30203000011b302014b00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block99 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_02Block88 (.cons rankEight1155Head1291component_02Block78 (.cons (rankEight1155Head1291component_02Block68 hcut01) (.cons rankEight1155Head1291component_02Block67 (.cons rankEight1155Head1291component_02Block64 (.cons rankEight1155Head1291component_02Block61 (.nil)))))))
      22 1140 0xb9329a709861daff2eb89bf11cff88d85d90ccbb19bcd9b0881b6cbdfd705effdaf81f302d5e7c3f59d01cd8af5c6ab6bb6bdc9b530ea9bfebb1da690e5bd09e285ccbf08deadedd707f6cf82f302f4e4cf9d02d29aabd101dfd5fcab0190f980b54ac7a9b921f1eff714aadce10ad3aabf06938cb702f3e8d77bf89d70b8d164ccb921c49321b88f148fa50992cb0190000501dc019901000601dc01df1ea1240b9306001a01dc01b9010100001b18180902010702030a26020a07040215000801dc0112b502000b9529a909861db595ad888911d38ce7eb9f0ccdd2a5cccd0882eec6bcb105f184a2ceb502d6a4ece9bb01cdafdaf2bd6bc9e0afe330f2fda1ad1dabb1c79b09e3e5ed8908dff6beb107f88585b502f5a7bfbb02d2d781e701dffe8cbd01919380e34ad4d9bf21f7fa9114aeafd70ad59f89069499d102f4abb17c8ebb70cce764debf21ca9521b88f1492f309949d0688cf0386df0199000601db01e91ea1240b9506001a01db01b4010200000e06022d04161b1602130202010e0a011016000a069f010b9929ad09861dbfdab1859d11d9b69db6ab0cd294b9cbb10885debbf5e505f39289e7b902d79fbed1f701cdf9a5cae16bf0a5fcbf3184bfe7911db5f38ad709e7a6ae9d08e387dfe507faf18ab902f6ad9ff702d3d0ae9301e0ceace10191c781bf4aefb9cb22848ec514b5d5c30ad9889d0696b48502f5b0e57cbaf770f5936582cb21d69921b88f149a8f0997c10688cf0387eb0195000501c10137fd1ea1240b9907001a01c101a901000603a0019f29b309861dcfc1f780fb11e2f4ade6fd0cd8f7d7c9c7088a86ac8bf305f6a6e4ccff02d8d7b9aed101cee7d5cf976caa8eafc9319ee3cfe71dc5d5aff109ecc78ffb08e7e1d1f307ff9391ff02f7f5f0d102d586b0d501e1c6dd9701929582c94b97c9dd2296ad9314c0cea50adee5fb0699dbd302f6f8f37cfdd171b1d565b8dd21e89f21b88f14a4f9099cb70688cf0389bd0194000601df019b1ea1240b9f06001a01df019901010000301703090b17053710020a000000031301012f1818170c0e18010c20000702f901010700810000000ba729bb09861de4cbfefba311efc798fd95088fe696fedb05fac2b2ff8702daccdcffc901cffaeaffdf6cf799c98131c1e8dbaf1ddad8b6e909f3c892a308ee8494db0884eb9c8702fa81b1c902d6f989ad01e2e79ddf678c81f144cbb58922aed5fb12dab1b109e699ef04f4b0ed02d0b0ef7dd6c96680f52280a721b88f14b3b109a2ff0688cf038bd50192000601b701c31ea1220ba706001901b701128502000501b7010bab29bf09861def9182f8b711f5f0cec8a10892d68cb88f05fcd09a988b02dbc7aee88501d0c4b5d8836d9ddf95dd31d3aba1931de599faa509f788d3b708f195b68f0887d7a18b02fb87928502d7f2b5d901e3b7be8367b0bf8d44e3d7c522baeaaf12e180cd09e9d5d304f68f9902d0b0ef7e838566a581228cab21b88f14bacd09a6a30688cf038ce101d3e76ef938d71ea1220bab0b8f0a8b0983038101e701a5694d372321150f0b070503011311fb010101b400270101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_02Block100 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1291component_02Block99 hcut01) (.cons rankEight1155Head1291component_02Block92 (.cons rankEight1155Head1291component_02Block95 (.cons rankEight1155Head1291component_02Block98 (.nil)))))
      13 530 0x14950203220d01180c0a0133080d020c10000a3d010f0e032d02012d0201180a04080202070d0312000d3d0114950211070e0a15022e0c0c0317010b0b0201100514930203000013f3023c18260502010116020f0a020b070201010112050233000701010501ec011d120601901814040e0a010b000b01eb010af728e109861bf9a9d8e1f110e2b2ceedf70bfd91ef97d507cfd1989ad905cbbbc4f9fd03ff85fab2c702c59b8888f301c3909eb8c5669ae5a3db2ebadccab51bf084acd309a5ac8ef108a886ecd907e2dadfd702e2d7cef302cbc8f59d01d4e7e2c560dddbab42a897b9209f9eb9128afae109bcccbf04cdcdbf02cadad775f5f36e9e9d20eff720b9e513dce1018e000601e50102fec503000501e50136d31ea1240af707001901e50114910101000005020201101f190510032f0e010b0e0000000e05020315033f070109231e0c25000a01c4010b8128eb09861c92f2ddaad710f1deb880810c888cccc99307d6cdeaf4af05d0ca92d5ab02c7c4cea6e501c4c2e297a366f8a79ebd2ee59dbcb31c89c4f18509adeca5d708afd4b2af07e9e8eca102e59c90e502cdf8a48b01d6aabda361b69bed42e4edcf20bcdecf129bc0e709c5a1f904d1e8f902cd89a176e1e56f838b218e8120b9e513eee70d809706bee10381a301e2c96ef937851ea1230b810ae50a8b0983038101e701a5694d372321150f0b070503011313ef010101ba00110101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1291component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1291component_02Block100 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] 1455 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] 1375 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1291component_02_closed hcut01)
