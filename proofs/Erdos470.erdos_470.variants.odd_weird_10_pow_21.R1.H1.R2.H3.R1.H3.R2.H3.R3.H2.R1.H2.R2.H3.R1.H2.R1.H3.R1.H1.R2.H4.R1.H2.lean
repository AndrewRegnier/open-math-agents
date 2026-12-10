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
  private theorem rankEight1155Head1291component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 623 0x92c01180104020107010808300b02040718210802020201011617000f24010100000d8702090f29130c2b0202060e020201010e050217000b0381019102000cdb2cb5098603bbf8b4d3b7028aaed2e5a1018bc38cf1ff3fb5e2f9d12686d4fc970cd7c6fedd0bacc2e4a50984e8febb03e496a1b70381cdd4e902a2c0c7a1018486898f4d8fc49529c08a9715849e9d0b829c830581818d0380cdbb01a0fcb772d991269ddb268bd516f89d70000701d001bcf102000601d001c71ea11e0cdb06001a01d00190010200004125150101160c120807010301020e0000000e0203010101010c0d43030101170117010c0403010202011830000d029501bf0986028c8099ef9f018cb0ef89c13fe7d5b2ef26a4cceba90ce1c4a3e30bb5b9c29b230006029501e7939689040006029501a4a58d9f0184edfab1090005029501e0dda9030011029501a1fb890300070295018bd5020019029501d50100170295010d8502000a029501091e010110180d0a196017012d02090104080201011213000822010d81021a0302020219210f1401010101150f09030c090201011605021c00062a010301040216050b08040113020201a80d09020212000000040704011818055a010c0c010c24000a01a3010ce52cc50986028cff96c8f1018cf3b0b2af4085f38ba126b6ded3c70ce7ca9bed0bbaedf6b5098bf78b8503e8f9fce70383fd83d702a5afcaf10185acf3bf4dcc9aab29f4c1c71594e4a30b8af1bd0584f9b30382fc8501a2c7e773b3af26bbe5269ddb178aa30d80970688cf03bfcf01d3e76ef93ff91ea11d0ce50cdb0a8b0983038101e701a5694d372321150f0b07050301130cff01010199000f0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1613,1,false⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 736 0xda30238091f18181103020101151405010109060107021418000b36019b01001836010da3020102150a0b0136010233120402010e050200000da1021900060396010101000504bb010101001005da0114010411173d110c0e05120401020e00000004030301131e0b0d0a060301020c241b1023000a05a7010cd32ca5098607c78989a0b903b7c9f8c8f70287dfc8abe1018a93cabbbf3ee5fef89125d6e5e1d70cc7cccb9d0b9e9fc4e508ff90f4b303dfb596f702ffdafc91029fd38de10182dffacf4cdeff9d298befd714f6ffe50afba4bb04fdedd502fedbb3019fb1f77290f92685d325f3cd16e9e573000701a801bad902000601a8019f1ea11f0cd306001a01a801a101010000000cd52ca7098607c8a1feb7bf03b88fb9bc91028889a2bdd7018aa9b6d1893eeff5f6a725dce0adb10cc9cae4bb0ba082fab30980c6f6f503e080fe91038097d2a702a080cbd70182f4d0f94ceb90bb2992afb114faa7b30afd82ad04fed2c302ff97f5019fcb9172a2ff268bd525f3cd16edb379000701ab01bb9f02000601ab01a91ea11f0cd506001a01ab019f010100000d9902000cdb2cad098607cbecddfcd103b9dffc95df028986b0f3b9018aeafb91e73f8ddaf0e925eed090bf0ccfc5b0950ba5ad9b9d0984e8febb03e1e4b3df0381cdd4e902a18985b90183b2d3f74d8fc49529a5eebf15849e9d0b829c830581818d0380cdbb01a096df72d991269ddb25f3cd16f89d7c000701a501bcf102000601a501c71ea11f0cdb06001a01a50198010200000d8f02000ce52cb7098603bcbbc0d5e1028ad6f3cd87018bd897fdd93fbfade7d7268cb58b810cd9bcaeab0bae9ea7a3098bf78b8503e4dfb7e10383fd83d702a2ecbb8701849a83c94dcc9aab29c6ad811594e4a30b8af1bd0584f9b30382fc8501a194e173b3af26bbe525f3cd178aa30d80970688cf03bfcf01d3e76ef93ff91ea11e0ce50ccd0a8b0983038101e701a5694d372321150f0b07050301130d8e010201a800130101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 952 0xdad02010400050285010100000da502060607020101010c09031818180c2405070601020301161d00051a019f02050d0402010c0903230d13021b240302070112050217000506ae010101001201010607bb010dad02000ccd2c9b098607c18cbfad9b03b4eeb488f502868f85d2930189a6adcfcd3eb4ac81a325b980e7950cbdd5cd870b95aeb8df08faeeeced03dcba92f502fea4f9cf029defd8930181f8cafd4cbacbc328ebb19514ed88fb0af68ae504fbbf8b02fda5ed019eb3f571dae725f3cd25e7c916defb77000701ab01b98702000601ab01811ea11f0ccd06001a01ab01ac010200000da702000cd32ca1098607c4d68da3c503b6beb4caab02878becaccd0189e7dda9d33ed287c1bd25caeaf48b0cc3cea6d90b9ad7818108ff90f4b303de9d80ab02ffdafc91029ef7e6cd0182b6baa34cdeff9d28feea8b14f6ffe50afba4bb04fdedd502fedbb3019effab7290f92685d325e7c916e9e57c000701e601bad902000601e6019f1ea11f0cd306001a01e601a6010200000b010408000701010117010a090401170175031818070c061a0000006b0117010c18150313051810030c0702010201020201162b000b01d601d52ca3098607c5eed1f5d303b783dfb5bd0287b5b9a08b0189fdc2c7d53edbfbac9b25d0e3cddd0cc5cbef9f0b9cb9eeb70980c6f6f503dee8cfbd038097d2a7029fa5968b0182cb8a854ceb90bb2985a7dd14faa7b30afd82ad04fed2c302ff97f5019f98bd72a2ff268bd525e7c916edb372000701d601bb9f02000601d601a91ea11f0cd506001a01d601a3010100000705470d0201042804040a0901040204100000001f010202130301440401420102020101102a000a02da010cdb2ca9098607c9b89febfd03b8d3dff6f30288b29ffac5018abef2a1db3ef9d6ecb525e2cddad30ccbc4c8f10ba1e2b6d90984e8febb03e0cbbcf30381cdd4e902a0ada4c5018388f9ab4d8fc4952998e0d315849e9d0b829c830581818d0380cdbb019fe3f372d991269ddb25e7c916f89d73000701a501bcf102000601a501c71ea11f0cdb06001a01a5019d010100000d9302000ce52cb3098603bbaeb68ecd028a82a0bbfb018babecb7e53fab9a828b2680a99aed0cd5b8b3cf0baad0d9e7098bf78b8503e3c5c8cd0383fd83d702a29091fb0183f088954dcc9aab29b994ed1594e4a30b8af1bd0584f9b30382fc8501a0e1cd73b3af26bbe525e7c9178aa30d80970688cf03bfcf01d3e76ef93ff91ea11e0ce50cc90a8b0983038101e701a5694d372321150f0b07050301130d92010200000107008101ae00130101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 993 0xdb50200050601b10100050601a90100050601a70100050601a10202000606f501010100050894010101001b08a9010cc92c95098607bdc2f1b6f103b39eb3c7bf0285929ef7d90188e4fdf5c73e96d0c18925a796da9f0cb7dcf3b50b9085f0bd08f882e7e903dad7a5bf02fdabcda3029ce7c9d90181badbd74ca2a98728d7f89f14e6b9df0af2cf8104f9f5af02fcace9019de8bf71b6db25e7c925e1c716d7df73000701ab01b7fb02000501ab013eed1ea11f0cc907001a01ab01b301000505a901af02000ccd2c99098607bff3ca969503b4a8f395db0285e5abc09d018990c1ba833eaab5838d25b3869bbb0cbbd7b3e90b93cb839108faeeeced03dbeeabdb02fea4f9cf029dc29a9d0181e3f4d34cbacbc328e4f1bb14ed88fb0af68ae504fbbf8b02fda5ed019e9adb71dae725f3cd25e1c716defb76000701ab01b98702000601ab01811ea11f0ccd06001a01ab01ae01000501ab01a902000cd32c9f098607c3bccfa58b03b5f8d2cb850286e1fead830189d1e6e0dd3ec88be69325c4edbda50cc1cf94b70b98f2df8f08ff90f4b303ddd0f58502ffdafc91029eca93830182a1da8d4cdeff9d28f8a7a514f6ffe50afba4bb04fdedd502fedbb3019ee6857290f92685d325e1c716e9e576000701ab01bad902000601ab019f1ea11f0cd306001a01ab01a801000503f801a702000cd52ca1098607c4d4fbd4dd03b6bdf2b29302878bc4d1a50189e7c8c2fb3ed1fe879525cae59df30cc3ccb4d10b9ad5a8b90980c6f6f503de9cb893038097d2a7029ef7bba50182b6a6cb4ceb90bb28fee3f314faa7b30afd82ad04fed2c302ff97f5019eff9372a2ff268bd525e1c716edb376000701a801bb9f02000601a801a91ea11f0cd506001a01a801a601020000000cdb2ca7098607c89e80e3d303b88dd1e7bd02888897be8b018aa8ede9d53eefd4ea9b25dcccbfdd0cc9c4959f0b9ffd84b70984e8febb03dfff81bd0381cdd4e9029fffb48b0182f48c854d8fc495299299dd15849e9d0b829c830581818d0380cdbb019fcabd72d991269ddb25e1c716f89d79000701a501bcf102000601a501c71ea11f0cdb06001a01a5019f010100000d9502000ce52cb1098603bae7f0eb830289d7f6f3b5018b95d6d4eb3fa1908fa525faa3a2e30cd3b6b6a10ba8e9f389098bf78b8503e2f8d1830383fd83d702a1e1fdb50183db8abb4dcc9aab29b2c8e31594e4a30b8af1bd0584f9b30382fc8501a0c88373b3af26bbe525e1c7178aa30d80970688cf03bfcf01d3e76ef93ff91ea11e0ce50cc70a8b0983038101e701a5694d372321150f0b07050301130d94010200000d81020a06011809100a01020310080701100110050cff020301c3001b0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block1 (.cons rankEight1155Head1291component_01Block0 (.cons rankEight1155Head1291component_01Block2 (.nil))))
      14 595 0xdaf020f02070d0b2d0e0204072e010110070210050dad020300000da71d00055a01a50215040402010d03381101010201010118180902020402020101021a1d000518019f0208102808250a1801080904030904040810050200000d9519000c26010d1c019b0100050601950100171c010101000501c1010100000d890206000d03fc010d9902000cd52cad098607cbef819aa103b9e180c68f02898780aa89018aeba4df973f8dede5b925eedbbcef0ccfc994a50ba5b0ccad0980c6f6f503e1e5c48f038097d2a702a189dc890183b2fba74ceb90bb29a5faef14faa7b30afd82ad04fed2c302ff97f501a0978f72a2ff268bd52685d316edb377000701a501bb9f02000601a501a91ea11f0cd506001a01a50198010200000d9302000cdb2cb3098603bbb2a6c481028a84caa8e7018bad88b9f93fabe0f7b72680d3e1a10cd5c6cb8b0baaddb2830984e8febb03e3c9e6810381cdd4e902a292d6e70183f19be94d8fc49529b9c3a115849e9d0b829c830581818d0380cdbb01a0e38172d991269ddb2685d316f89d76000701a201bcf102000601a201c71ea11e0cdb06001a01a2019201020000000ce52cbd098603be8f90c0bf028bd5f0a6d9018c9ad9a6c73fddcbc089269ec6f39f0cdfc2a6b50bb3d2dbbd098bf78b8503e6c69ebf0383fd83d702a3f6f8d90184d8fcd74dcc9aab29da919f1594e4a30b8af1bd0584f9b30382fc8501a1e1bf73b3af26bbe52685d3178aa30d80970688cf03bfcf01d3e76ef93ff91ea11e0ce50cd30a8b0983038101e701a5694d372321150f0b07050301130d87010101a500190101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1257 0xdbd0200050601bb0100050601b70100050601b10100050601ad0100050601a701000506019d0202000609c8010101001e0adb010dbd02000cc72c8d098607b8e1bff8a903b189b4ab870283ec85e6d101888df6eccf3def87bd81258fb7d7e70cafe7f2cd0b88fbcb9508f6cce5a703d8a9998702fceef78d029bb2a8d10180e8a9df4c9697e928be85e714e392910af0f18f04f990c102fbf0a7019d848771a4d525e1c725cfc116d49177000801af01b501000601af01e31ea11f0cc706001a01af01bc010203000703ff01bb02000cc92c8f098607b9f9a3c0c703b1ceb38689028495b89d9f0188a3ce9bc13df8f580ef2595accda90cb1e499e30b8adda89b08f882e7e903d8f4b88902fdabcda3029bdfbb9f0180fcecb14ca2a98728c4bfa914e6b9df0af2cf8104f9f5af02fcace9019d9d8971b6db25e7c925cfc116d7df76000701a801b7fb02000501a8013eed1ea11f0cc907001a01a801ba01000605aa01cd2c93098607bca8ead18303b2d8b0bc8d0284e89d8abb0188cefcf9a53e8cd088cb25a196b8ad0cb5dce88f0b8ea0e2a708faeeeced03da8af68d02fea4f9cf029cb9e0bb0181a5f1d54cbacbc328d1b2ad14ed88fb0af68ae504fbbf8b02fda5ed019dcf8d71dae725f3cd25cfc116defb72000701a801b98702000601a801811ea11f0ccd06001a01a801b501010000000cd32c99098607bff095a9dd03b4a7accd930285e4b4aea50189908385fb3eaa98d49525b2f598f30cbbd1ddd10b93c5f9b908ff90f4b303dbecd39302ffdafc91029dc198a50181e3b9cb4cdeff9d28e4def314f6ffe50afba4bb04fdedd502fedbb3019e9a937290f92685d325cfc116e9e579000701af01bad902000601af019f1ea11f0cd306001a01af01af01010000010700810dad02000cd52c9b098607c187f8f1fb03b4ecaba89502868de6e4f30189a5dab4ed3eb486988325b8ea8eb50cbdce84e70b95a7d6bf0980c6f6f503dcb7f295038097d2a7029deeaaf30181f7fc9d4ceb90bb28eb98b514faa7b30afd82ad04fed2c302ff97f5019eb39572a2ff268bd525cfc116edb30180000701ab01bb9f02000601ab01a91ea11f0cd506001a01ab01ac010200000da702000cdb2ca1098607c4cfa3cad503b6bba7b99b028789fe88dd0189e6e0c1c33ed1cee3cd25cac8eefb0cc3c2faa90b9accedd10984e8febb03de99cf9b0381cdd4e9029ef5e2dd0182b5c4934d8fc49528fec4fb15849e9d0b829c830581818d0380cdbb019efe9b72d991269ddb25cfc116f89d7c000701a201bcf102000601a201c71ea11f0cdb06001a01a201a601000502bb010ce52cab098603b994a180a50288d8fa99e3018ad395abfd3f82f2b6f325e891bac50ccdb0be970ba3b5beef098bf78b8503e191eaa50383fd83d702a0d7bfe301839c91ad4dcc9aab299ee4c51594e4a30b8af1bd0584f9b30382fc85019ffba573b3af26bbe525cfc1178aa36d0007019901bfcf0200050199013ff91ea11e0ce507001a0199019b010100000d8702000cf92cbf0986018cabff80f13fe5b9ddbf26a3a2d1d90ce18bc5f30bb586e1ab099a93a49903e782a0b90388dbe1b302a49af9ef01a2cf9fd74ec5c6d729dfa3d915b5f0af0b9c9cb1058ce9ff0387d99901a1f5b974e7eb26f7f925cfc117aeaf0d80970688cf03c58b01d3e76ef940dd1ea11c0cf90cc10a8b0983038101e701a5694d372321150f0b07050301130d860102019c001f0101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1597,2,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 81 0xdc90200050601c30100050601c10100050601bb0100050601b50100050601b30100050601ab0100050601a101000506018d020100000d8702060624170c3d120102040a050d8502031800250101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block6 (.nil))
      21 1377 0xdc902000cc12c8309860a8b91b0abf707b2eace8f9303aeb0bae3fd02829d89d5cb0187a1c282953dbde3e9db24f1ef8c9d0ca5faaedf0b8092f9f708f2aadde103d5b0fdfd02fbb8f4cb0299d0cbcb018081dcc54bf1e48f289de69d14d99ba70aebd7b904f6e1f702fabae1019c86fd70eec325cfc125c3bd16c9a77d000701ae01b5e302000601ae01c51ea1200cc106001a01ae01c8010006048501c72c8909860a8ffcde96c107b6b0e7998503affef4dceb028398f99e8d0187e2b3a8933ddba2fafd2583c896cb0cabedb2990b85b6b8c108f6cce5a703d79292eb02fceef78d029ad7d88d0180bf90e34c9697e928b18ccb14e392910af0f18f04f990c102fbf0a7019cd1eb71a4d525e1c725c3bd16d49178000801a801b501000601a801e31ea1200cc706001a01a801c101000603ff01c92c8b098607b7c89a9cab03b0c3ddafe50283c29eb6a30187f883dfbd3de58dabb32589bb9a850cade988d70b8797cdaf08f882e7e903d7dd99e502fdabcda3029b84dca30180d3cced4ca2a98728b7c48514e6b9df0af2cf8104f9f5af02fcace9019ceae571b6db25e7c925c3bd16d7df72000701af01b7fb02000501af013eed1ea11f0cc907001a01af01bf01000907e201bb02000ccd2c8f098607b9f780a2f703b1cdaed5d9028494e8e6cf0188a3a4ce913df8e28c9f2595a1a0f90cb1e0b5d30b8ad9f78b08faeeeced03d8f3a7d902fea4f9cf029bdee4cf0180fcc5814cbacbc328c4b2f914ed88fb0af68ae504fbbf8b02fda5ed019d9cd971dae725f3cd25c3bd16defb76000701a801b98702000601a801811ea11f0ccd06001a01a801ba01000603fb01d32c95098607bdbd99ace903b39be8cec7028590d8af910188e495f48f3e96a19dc125a6faaba70cb7d3b98d0b8ffdb5d508ff90f4b303dad4bcc702ffdafc91029ce5f1910181b9f99f4cdeff9d28d7d9a714f6ffe50afba4bb04fdedd502fedbb3019de7c77290f92685d325c3bd16e9e572000701a801bad902000601a8019f1ea11f0cd306001a01a801b301000603f501d52c97098607bed4ccb08f03b3e0d1a1c10285b9fdc7a70188f9e6abb93ea08bcdf725acedaee10cb9cf8fcb0b91decac30980c6f6f503db9fc3c1038097d2a7029d92f5a70181ceb5a94ceb90bb28de90e114faa7b30afd82ad04fed2c302ff97f5019e80c172a2ff268bd525c3bd16edb372000701ab01bb9f02000601ab01a91ea11f0cd506001a01ab01b1010100000dab02000cdb2c9d098607c29ae5ba8103b5af8b9aaf0286b5ed8fe90189bad7d1b73ebdcadf9925bec6b98f0cbfc293850b9782898d0984e8febb03dd80d8af0381cdd4e9029e9a81e901828be9c74d8fc49528f1b78f15849e9d0b829c830581818d0380cdbb019ecbaf72d991269ddb25c3bd16f89d7c000701a201bcf102000601a201c71ea11f0cdb06001a01a201aa01020000000ce52ca7098603b88796b991028884a788d7018aa6e9e6893eeeded1a725dc85cab10cc9acc3bb0b9fe7f1b3098bf78b8503dff7fb910383fd83d7029ffb96d70182f295f94dcc9aab2991ccb11594e4a30b8af1bd0584f9b30382fc85019fc89173b3af26bbe525c3bd178aa3730007019601bfcf0200050196013ff91ea11e0ce507001a0196019f01010000000cf92cbb0986018bff8e8fad3fd186b5c3269783ecf50cdd81a4a70bb1b3c1ff099a93a49903e5e6c0d50388dbe1b302a3bdc0b301a29b9efb4ec5c6d729d1f6f515b5f0af0b9c9cb1058ce9ff0387d99901a1c1d57deb9f26f7f925c3bd17aeaf0d80970688cf03c58b01d3e76ef940dd1ea11c0cf90cbd0a8b0983038101e701a5694d372321150f0b07050301130d8b01010000010700810d85020c2c0d1101101001050308010c050d83020301b400270101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block4 (.cons rankEight1155Head1291component_01Block3 (.cons rankEight1155Head1291component_01Block5 (.nil))))
      19 129 0xdbf0200051f01bd021151080203043f050403010101020e050dbb1400052901b701000b5901af020504060118200808080905010118060b1f0112050dad02031a000942019d0100052a018901002248010db50200050601b10100050601ab0100050601a70100050601a1010005060197020100000d8102010900230101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1583,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1888 0x1070081000cbd2bf1098609fccfa6ec9907a89882f1bd03a9c58cf9b301ffa9bafc850185deee909b3ce5a6b5f524bce3ed930c94a1a4b10af0a8be9908efbed8dd03d08dbfb302fabfc89f0296bba6857ec9bfeb4bd9c1d32a98bff914d2cc8b0ae89bd504f5989b02f9c1dd019aa6b370cab725c3bd2599af16c28b0a9e850688cf03b4d70186000601dd01b11ea1200cbd06001a01dd01dd010100001f021a01241b02020101030a0e1302030c0304061400000022052a1b0e020303022e020c030a2b000c08c301c12bf5098609ffe8cbb4cd07aac49595c103aacdc3e6ef01fffba8d7a9018689deb9f73cf8e58ed924c8bcd5cf0c98949cc50af3e6eecd08f2aadde103d1a2a4ef02fbb8f4cb029794c9a97ef28a874bf1e48f2aa683ad14d99ba70aebd7b904f6e1f702fabae1019ad7ef70eec325cfc12599af16c9a777000701b501b5e302000601b501c51ea1200cc106001a01b501d9010009049101d302000cc72bfb09860a84cec2a19b07ae86b0cbc703ac9a968b890280f68da09f0186ca86f8c13d968393ef24da81f2a90c9e80d0e30af984b79b08f6cce5a703d381bd8902fceef78d02989abe9f4f000601ae019697e92abaa8bb14e392910af0f18f04f990c102fbf0a7019ba28971a4d525e1c72599af16d49127000801ae01b501000601ae01e31ea1200cc706001a01ae01d2010006048b01c92bfd09860a869b94c5b507af9cb9ddc903acdeb1c1e702819f848df10186dfbf8daf3d9fe2c0a124dfeea6c70c9ffa8ced0afae3cfb508f882e7e903d3cbefe702fdabcda30298c78ff14b000601ae01a2a9872ac18a9514e6b9df0af2cf8104f9f5af02fcace9019bbae771b6db25e7c92599af16d7df27000701ae01b7fb02000501ae013eed1ea1200cc907001a01ae01cf01000605db01cd2c8109860a89b4b98de907b1c8cc81cd03ade6e8afa30281f0f1e99501878aafb78b3db3a1998524ebc78f830ca3ed85810afea1ffe908faeeeced03d4e0d5a302fea4f9cf0299a0b3954b000601af01bacbc32acecdc914ed88fb0af68ae504fbbf8b02fda5ed019beca371dae725f3cd2599af16defb27000701af01b98702000601af01811ea1200ccd06001a01af01cb01000502d7010700810dc502000cd32c87098607b58ae7b7d303afb3bad3bd0282ebd6b28b0187cad7f5d53dd0bf9e9b24fd8cabdd0ca9d9b99f0b83bfc8b708ff90f4b303d6bfedbd02ffdafc91029aa6a88b4d000601a801deff9d2ae2f2d714f6ffe50afba4bb04fdedd502fedbb3019cb6bd7290f92685d32599af16e9e527000701a801bad902000601a8019f1ea11f0cd306001a01a801c401000507fd010cd52c89098607b6a0f0c9d503aff7d68a9b028394cd9fdd0187e0908ac33dda9ecacd2582f8dffb0cabd2f5a90b859ee0d10980c6f6f503d78aa09b038097d2a7029ad2f9dd46000501d6014ceb90bb2ae9d4b114faa7b30afd82ad04fed2c302ff97f5019ccf9b72a2ff268bd52599af16edb328000701d601bb9f02000601d601a91ea11f0cd506001a01d601c101010000010118043a0103010201012f100303010301120000002418120622010b02061c18020c010e2a000a06ae010cdb2c8f098607b9e38bffdb03b1c4a8aeb502848fb1e8d30188a0b8c98d3df7bccfe32594bdfcd50cb1bfa9c70b8abca99f0984e8febb03d8e9b8b50381cdd4e9029bd8eed346000601a8018fc4952afdf9bf15849e9d0b829c830581818d0380cdbb019d99b572d991269ddb2599af16f89d27000701a801bcf102000601a801c71ea11f0cdb06001a01a801bb01010000000ce52c99098607bfd1b9d9e503b499b1c08b0285dc848ced01898bd1b1b33ea899addd25b1dc81eb0cbb9ed5f90b9398a2a1098bf78b8503dbddb68b0383fd83d7029db886ed4c0005019f014dcc9aab2b9fe2811594e4a30b8af1bd0696e9b70382fc85019e958b7cde8526bbe52599af178aa30d802a000502be01bfcf020005019f013ff91ea11f0ce507001a019f01af010100000d9b02000cf92cad09860288f5a8d5a1018ae28381ff3f89d2e9d125ec988c970cceddaedd0ba4d094a5099a93a49903e1c5b1b70388dbe1b302a0f6b7a1430006019f01c5c6d72be3b38515b5f0af0b9c9cb1058ce9ff0387d99901a08cb774e7eb26f7f92599af17aeaf0acfa12a000c019f01dd1ea11d0cf906001a019f019a010005019f019502000cff2cb309860289f08d9e97018ba2abc0c93fa6f0eee725fddda8f10cd4c9e2fb0ba9eddcf3099eb5abdf03e3a4c9d1038a91e3f502a1fcac973d00050199014ee9fab12bf7d89315bfe7990ba1b687058f98c903898edf01a0d6d1759dfd2789ff2599af17b9990ad4972b000b01990140fb1ea11d0cff07001a01990194010200000d9102000d832cb70986018bcd9beaa53fbaafc7cb2689b691ad0cd8bcdb8f0badac8da709a1a1b0e303e4b9af8d038b8b90a102a2d5cfbb01a0e59cb94f829ced2c859bc715c6b6b50ba4f1eb0590e2a5038a87e301a1888d75c2892796832599af17c0b50ad7bb0688cf03b0ed01d3e76ef9418f1ea11c0d830caf0a8b0983038101e701a5694d372321150f0b07050301130d900102019c002d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block9 (.nil))
      25 112 0xddf0200052001db021c0104011a1107180f020716022a01020301121500053201d30100050601d10100050601cd0100050601c50100050601c30100051a01bd0207022b3301280a14010201010c050200000db115000506019b010005060195020100000d91020109002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block10 (.nil))
      25 112 0xddf0200052201db021b1229020403010101191d080402100005010101140200053001d30100050601d10100050601cd0100050601c50100050601c30100051801bd022114411c0c030d0102010a050200000db113000506019d010005060197020100000d93020109002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1579,2,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 84 0xdf50200050601e50100050601df0100050601d90100050601d50100050601d10100050601cb0100050601c70100050601c10100050601b50100050601a101000506019b020100000d9702010900310101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block12 (.nil))
      27 1977 0xdf502000caf2bdf098609ee9dc2a6af079dd1b0cfab03a4df968ce501fcb98da1a301849df4d4bd3c8dcca6b324889497850c82dc87d70ae0cfe4af08e5c4c78f03caeff6e502f796ed850293a9c7a37d92f1ed4b84c98129dbd0cf14bbb6e90adc8ab704efd69902f69a8f0198c7e56fcc8d2599af258dab16a8e90a92c70688cf03b0ed0185000501b0013deb1ea1200caf07001a01b001f401000502e501e302000cbd2bed098609f9b2b2fabd07a5e99ceaf103a8bbbbd3bf01fed6f0cbd90185b3cda1c73cd1d1d58924b0fde69f0c90a9f7b50aece694bd08efbed8dd03cef7b1bf02fabfc89f0295e19dd97ea0c7d74bd9c1d32a8aed9d14d2cc8b0ae89bd504f5989b02f9c1dd0199f4bf70cab725c3bd258dab16c28b0a9e850688cf03b4d70184000601b501b11ea1200cbd06001a01b501e201020000010700810ddf02000cc12bf1098609fccad392c107a894ce858503a9c3c6b0eb01ffa8c3ea8d0185deafdc933ce58a86fd24bcd2eacb0c949bce990af0a3b4c108f2aadde103d08be6eb02fbb8f4cb0296baa48d59000501b1014bf1e48f2a98aca114d99ba70aebd7b904f6e1f702fabae1019aa5eb70eec325cfc1258dab16c9a728000701b101b5e302000601b101c51ea1200cc106001a01b101de01000501b101d702000cc72bf709860a81af83b6c707abd5d7eca303ab8fd6bced0280a380d7db01869ec3b4853d829ed1eb24ce92b18d0c9a8690af0af5bfa4c708f6cce5a703d1eab6ed02fceef78d0297bfeddb4f000601b1019697e92aaccae714e392910af0f18f04f990c102fbf0a7019aefed71a4d525e1c7258dab16d49127000801b101b501000601b101e31ea1200cc706001a01b101d6010005048a01d502000cc92bf909860a82fb93c2c907acebb0b9ad03abd3dbebc30280cbeaa6f50186b3f4d1ab3d8bfaeae524d3fcf3a30c9bfefbe10af79df4c908f882e7e903d2b4d1c302fdabcda30297ecb0f54f000601ae01a2a9872ab3aaa914e6b9df0af2cf8104f9f5af02fcace9019b88c371b6db25e7c9258dab16d7df27000701ae01b7fb02000501ae013eed1ea1200cc907001a01ae01d4010006048401cd2bfd09860a8693b3dacd07af96e1d3c103acdbe6c8ef02819dbdc5a90186ded78bf73d9fb39cd924dfd1f7cf0c9ff0d2c50afadb94cd08faeeeced03d3c986ef02fea4f9cf0298c5b7a94b000601ab01bacbc32ac0e9ad14ed88fb0af68ae504fbbf8b02fda5ed019bb9ef71dae725f3cd258dab16defb27000701ab01b98702000601ab01811ea1200ccd06001a01ab01cf01000503fe01c902000cd32c83098607b2d7ebbadf03aea7f6d4f1028297fab2f701879eeae3e93dbcc7e7c724f191be910ca5db94db0afff784d308ff90f4b303d5a7d6f102ffdafc910299cb80f749000601ab01deff9d2ad587f314f6ffe50afba4bb04fdedd502fedbb3019c83f17290f92685d3258dab16e9e527000701ab01bad902000601ab019f1ea11f0cd306001a01ab01c8010200000dc702000cd52c85098607b3edc487e903aeebfc83c70282c0e482910187b49c818f3dc6a480c124f6fc80a70ca7d4808d0b81d5d4d50980c6f6f503d5f1f1c7038097d2a70299f7c4914f000501a8014ceb90bb2adbe7b514faa7b30afd82ad04fed2c302ff97f5019c9cc772a2ff268bd5258dab16edb328000701a801bb9f02000601a801a91ea11f0cd506001a01a801c601000602d301db2c8b098607b7aecdef8703b0b88c8fc90283bba0efdf0187f4afd9813de3b8cbaf2588bbc6e90cadbec2a30b86f1c4db0984e8febb03d7d0c1c90381cdd4e9029afd8ddf45000601ab018fc4952af085fb15849e9d0b829c830581818d0380cdbb019ce6c972d991269ddb258dab16f89d27000701ab01bcf102000601ab01c71ea11f0cdb06001a01ab01bf01000503e901b502000ce52c95098607bd9b88f0b903b38ca6f8f7028587b0fbe10188dfa5ebbf3e9485c89125a5d091d70cb79adb9d0b8fcad4e5098bf78b8503dac3c6f70383fd83d7029cdbdde149000501a2014dcc9aab2b91e3c51594e4a30b8af1bd0694e9d30382fc85019de1f77cb5d926bbe5258dab178aa30d802a000502be01bfcf02000501a2013ff91ea11f0ce507001a01a201b401000503d7010cf92ca9098603b8b4dccbd302889fd193e5018ab59290bb3ef59fc1d525dff9a7b30ccad38d910ba0fcf4f9099a93a49903e0a9d1d30388dbe1b302a098fde5400006019c01c5c6d72bd59ed915b5f0af0b9c9cb1058ce9ff0387d999019fd8d374e7eb26f7f9258dab17aeaf0acfa12a000c019c01dd1ea11e0cf906001a019c019f01010000000cff2caf098602899a8e81b3018af5a5e8ad3f92b48cc325f1b8edf50cd0bdcfa70ba698e4ff099eb5abdf03e288a1d5038a91e3f502a19ec7b34000050199014ee9fab12be9bd9f15bfe7990ba1b687058f98c903898edf01a0a2d5759dfd2789ff258dab17b9990ad4972b000b01990140fb1ea11d0cff07001a01990199010100000d9502000d832cb30986018ba088a2f93fa5ecbeb725fd8df2a10cd4afa68b0ba9d6858309a1a1b0e303e39cd781038b8b90a102a1f7cde701a0b19bdd4f829ced2bf6fca315c6b6b50ba4f1eb0590e2a5038a87e301a0d48175c289279683258dab17c0b50ad7bb0688cf03afe101d3e76ef9418f1ea11c0d830cab0a8b0983038101e701a5694d372321150f0b07050301130d940102019c00330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block13 (.nil))
      27 84 0xdf70200050601e50100050601df0100050601d90100050601d70100050601d10100050601cb0100050601c90100050601c10100050601b70100050601a101000506019b020100000d9702010900330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1571,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2241 0xcab2bd3098615c3edd782cd09e4d4e1dea30796cf9d80ef03a1c6f5f4e101fac493c68701839dcda4d93bd3a390d723e5958a810bf78783ab0ad69884a308e2d8c28b03c7b2d6e102f69dc0d902919eb4877c99bac94aeca6c529b393c314b4e7cd0ad8ced304ee8cbd02f5a18b0197b3e16fa881258dab24f5a316a1cd0a8fa30688cf03afe10188000601b601d71ea1210cab06001901b6010e830200050cf201ff02000caf2bd7098615caeba495e909e7eaf995c70798f98c87a303a2cea8b1ed01fb95b1eadb0183c89481853be6cef4eb23f0e2c68d0bfaf697af0ad9d383c708e5c4c78f03c8c6abed02f796ed850291f780db7cc1ddb54b84c98129c0c9e714bbb6e90adc8ab704efd69902f69a8f0197e4ed6fcc8d2599af24f5a316a8e90a92c70688cf03b0ed018a000501b1013deb1ea1210caf07001a01b101fe01000501b101ed02000cbd2be5098609f2f8cb978507a18bd0ddd903a6a89987d701fdb1dbeb810184dd8bc49f3caaa893b12499b1d8b70c88bb9dbd0ae5e1c18508efbed8dd03cccb95d702fabfc89f0294ad8d814f000601b101d9c1d329efc7e514d2cc8b0ae89bd504f5989b02f9c1dd019990d770cab725c3bd24f5a316c28b0a9e850688cf03b4d730000601b101b11ea1200cbd06001a01b101ec01000501b101e902000cc12be9098609f68ee2cea907a3b5bfe48d03a7afcbc4e301fe82fa8fd5018587d2a0cb3cbdd3f7c524a4ff94c30c8caab1c10ae99cc0a908f2aadde103cddeeae302fbb8f4cb029585d9d54f000501b1014bf1e48f29fcfe8914d99ba70aebd7b905ffc8ef02fabae10199c1e370eec325cfc124f5a316c9a728000701b101b5e302000601b101c51ea1200cc106001a01b101e8010005068101e102000cc72bef098609faf085e19f07a6f4a6addb03a8fad7a0b501fefce7c6d30185c7bcab8d3cdad5cde324b6b3aed50c92918fc70aeeb4ff9f08f6cce5a703cfbcaab502fceef78d02968accd34f000601b5019697e92a918fbf14e392910af0f18f0682b98902fbf0a7019a8bb571a4d525e1c724f5a316d49127000801b501b501000601b501e31ea1200cc706001a01b501e001000909f901df02000cc92bf1098609fcbb91bcf107a8899df0f503a9beb0befb01ffa5b6d8fd0185dcdfd9a33ce4abbfed24bc9a8cdb0c9488d9c90af092bef108f882e7e903d08694fb02fdabcda30296b6f2fd4f000601e601a2a9872a97ead114e6b9df0af2cf810683b3e702fcace9019aa3fb71b6db25e7c924f5a316d7df27000701e601b7fb02000501e6013eed1ea1200cc907001a01e601de0102000017190c082508030102011818070502010201010201010101180000000204020301040b0d18483a080618180b0b031234000a0ae1010ccd2bf5098609ffd1a8f49507aab38cf7a903aac5e2fc8701fff6d4fdd1018687a6b5cf3cf7d7a48124c7e7c8e70c97f7edcd0af3cdbe9508faeeeced03d199ea8702fea4f9cf02978fbfd14c000601b501bacbc32aa5a0f514ed88fb0af68ae504fbbf8b02fda5ed019ad58771dae725f3cd24f5a316defb27000701b501b98702000601b501811ea1200ccd06001a01b501d9010103000706de01d302000cd32bfb09860a84b2cc878b07adf1f3c0f703ac90eed7d90280f0c2b4cf0186c790c0913d94d8fa9f24d99be2f90c9ddecbd30af8e5fd8b08ff90f4b303d2f7a9d902ffdafc91029894b2cf4f000601b101deff9d2ab9b2ab14f6ffe50afba4bb068899bd02fedbb3019b9ed97be5812685d324f5a316e9e527000701b101bad902000601b1019f1ea1200cd306001a01b101d2010005048401d102000cd52bfd09860a85fdd7e2dd07af86eb849103acd4c7f69f02819991c6f90186dcb3eea73d9eaeeca924df82c0ff0c9fd695d50afac3bcdd0980c6f6f503d3c1949f038097d2a70298c0d8f94f000501a8014ceb90bb2ac08dbd14faa7b30afd82ad0689949b02ff97f5019bb79f7be581268bd524f5a316edb328000701a801bb9f02000601a801a91ea1200cd506001a01a801d001020000000cdb2c83098607b2c5d1cddf03ae9fd3d1f1028292fefdf701879c9df8e93dbbb0c2c724f0b6db910ca5bcf3db0affdbfbd30984e8febb03d59ed3f10381cdd4e90299c5cbf74c000601ab018fc4952ad49ef315849e9d0b829c83068c84b50380cdbb019c80f17be581269ddb24f5a316f89d27000701ab01bcf102000601ab01c71ea11f0cdb06001a01ab01c9010100000dbf02000ce52c8d098607b8aea79de103b0f291eacf0283de8ad9c9018886cedfd73debddfcf9258db8b1af0caf92e5e50b88afb9ed098bf78b8503d88fe8cf0383fd83d7029ba38bc94f000501a5014dcc9aab2af5e6cd1594e4a30b8af1bd0690ea8b0382fc85019cfbcf7be58126bbe524f5a3178aa30d802a000502ce01bfcf02000501a5013ff91ea11f0ce507001a01a501be01000502ce01a902000cf92ca1098603b6978e9c8b0286f4a290ed0189dbb0adb33eccb8f1dd25c7bbddeb0cc2bec9f90b99d6b6a1099a93a49903ddf2928b0388dbe1b3029ede8aed43000601a901c5c6d72bb8f68115b5f0af0b9c9cb1058ce9ff0387d999019ef18b74e7eb26f7f924f5a317aeaf0acfa12a000c01a901dd1ea11e0cf906001a01a901a801000802c8010da302000cff2ca7098603b7e299f7dd0287ee8fc7eb018a9b9ab7f53ee9bac7fb25d8eff7fd0cc8a5a7ff0b9eeef597099eb5abdf03dfcfd1dd038a91e3f5029fe2fdeb440005019f014ee9fab12bcd87b715bfe7990ba1b687058f98c903898edf019fbadd759dfd2789ff24f5a317b9990ad4972b0005019f01c9010005019f0140fb1ea11e0cff07001a019f01a2010200000d9f02000d832cab09860288bfadecbf018ac5e194a13efce6ac8f25e4bdb4890ccc94bc830ba2a9f4bb09a1a1b0e303e0e3a6e9038b8b90a102a0bbcabf019fc99aa54f829ced2bdabddb15c6b6b50ba4f1eb0590e2a5038a87e3019febe975c28927968324f5a317c0b50ad7bb0688cf03ade301d3e76ef9418f1ea11d0d830ca30a8b0983038101e701a5694d372321150f0b07050301130d9e010200000107008101a800330101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block15 (.nil))
      29 106 0xe850200050601ff0100050601ef0100050601e90100050601e30100050601df0100051c01db02211b18180f020403260a050e05010e050200000dd31700050601d10100050601cb0100050601bf0100050601a90100050601a3020100000d9f02010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block16 (.nil))
      29 148 0xe85020100000e810800050601ef0100050601e90100050601e30100055201e1020412091808240101011910070111070110050ddf1600053101db02010935080a08170129040b010a02030110050200000dd502090a01065f0106210809080701010e050dd3020300000dd33200050601cb0100050601c10100050601ab0100050601a3020100000d9f02010900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1567,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2378 0x1a09191848080b01040c070401010e0f00070fb8010e8902000cab2bcf098615bcebc3b49109e1bcc1c69f0794a3ebe6db03a0beeb97b501f9f2c0a7d30182f2eaea8d3bbfeadee323d9c085d50bf395acc70ad2dae49f08e2d8c28b03c69ea1b502f69dc0d90290c5add37bf0fdbd4aeca6c529a5d4bf14b4e7cd0ad8ced304ee8cbd02f5a18b019782b56fa881258dab24e99f16a1cd0a8fa30688cf03afe1018b000601b301d71ea1210cab06001a01b3018801000602e401af2bd3098615c3e6eda9dd09e4d1d4cd930796ccf9e39f03a1c5f1c4b101fac3c48fb701839da3d7a93bd3909c8723e589ddd10bf7839f9b0ad694d39308e5c4c78f03c7b1c6b102f796ed8502919dddb77c9993994b84c98129b386b314bbb6e90adc8ab704efd69902f69a8f0197b3b16fcc8d2599af24e99f16a8e90a92c70688cf03b0ed0186000501b1013deb1ea1210caf07001901b1010e8302000509cc01f302000cbd2be1098609efdbd7a5a9079edcead78d03a59ec7e1e301fcdf91bad50184b1ead5cb3c96d3b2c5248dcbd1c30c84c3f0c10ae29f97a908efbed8dd03cbb587e302fabfc89f0293d384d54f000601ae01d9c1d329e1f58914d2cc8b0ae89bd504f5989b02f9c1dd0198dee370cab725c3bd24e99f16c28b0a9e850688cf03b4d730000601ae01b11ea1200cbd06001a01ae01f201000605bf01c12be5098609f2f0eaac9d07a185f8d3d103a6a5ce8edf01fdb095a2b90184dca3c2e73ca9f8efe9249995a9bf0c88b1e3950ae5d9869d08f2aadde103ccc8acdf02fbb8f4cb0294abb4b94b000501ae014bf1e48f29efa6fd14d99ba70aebd7b905fdcedb02fabae101998fdf70eec325cfc124e99f16c9a728000701ae01b5e302000601ae01c51ea1200cc106001a01ae01ed01000601ae01c72beb098609f7d0c6f6cb07a4c3cdceb703a7f097d29901fea9dafe8f01859bf8e6d13cc6f18bdf24aac3edb90c8e96cf930aeaefeccb08f6cce5a703cea5a49902fceef78d0295affc8f4b000601ae019697e92a83b1eb14e392910af0f18f0680bdfd02fbf0a70199d99971a4d525e1c724e99f16d49127000801ae01b501000601ae01e31ea1200cc706001a01ae01e5010006049101c92bed098609f99b90ba8507a5d894ccd903a8b3dae8d701fed29cf2810185b1959d9f3cd0c3eab124b0a8d9b70c908dc8bd0aeccce48508f882e7e903ceeef6d702fdabcda30295dc94814b000601b501a2a9872a8a8ae514e6b9df0af2cf810681b8b302fcace90199f1d771b6db25e7c924e99f16d7df27000701b501b7fb02000501b5013eed1ea1200cc907001a01b501e3010103000709dd01df02000ccd2bf1098609fcb0a3c0f907a881a2c99d03a9bae195d301ffa3a0d9e50185dbce8abb3ce3e9a7d524bbf2b1b30c93fbbb910af086d2f908faeeeced03d0829bd302fea4f9cf0296b4c3e54f000601ae01bacbc32a97bcd914ed88fb0af68ae50683ad9f02fda5ed019aa2d37bbcd525f3cd24e99f16defb27000701ae01b98702000601ae01811ea1200ccd06001a01ae01de010006048701d32bf709860a8190808ba707abbef7c48303ab85aad98d02809ce6b5bb01869ba3aea53d80e1c3cb24cda0f5ad0c99e0a78f0af59db9a708ff90f4b303d1df938d02ffdafc910297b98bbb4b000601ae01deff9d2aabc7c714f6ffe50afba4bb06869cc102fedbb3019aec8d7bbcd52685d324e99f16e9e527000701ae01bad902000601ae019f1ea1200cd306001a01ae01d701010000000cd52bf909860a82dac9cee107acd3bec2a503abc8edefcb0280c5a8a9ad0186b0bfe4f33d8ab4a29d24d385e1ab0c9bd7a0b90af6fab0e10980c6f6f503d2a8e5cb038097d2a70297e5a3ad52000501ab014ceb90bb2ab2a0c114faa7b30afd82ad068796f702ff97f5019b84cb7bbcd5268bd524e99f16edb328000701ab01bb9f02000601ab01a91ea1200cd506001a01ab01d501000504a701cf02000cdb2bff098607b09193bd8b03ad93b7b3850281beee85830186f09588dd3da7acbe9324e4b4a5a50ca1bc8cb70afc91978f0984e8febb03d485dd850381cdd4e90298e9eb8349000601a8018fc4952ac6abaf15849e9d0b829c83068a86990380cdbb019bce857bbcd5269ddb24e99f16f89d27000701a801bcf102000601a801c71ea11f0cdb06001a01a801ce01000506e7010ce52c89098607b5f7f6b4b503afe587a3bb028389b7c8bd0187daa399e33dd7ca97ad2581acc19b0cab8eeb890b84e1ecb1098bf78b8503d6f5f9bb0383fd83d7029ac6e2bd46000501d4014dcc9aab2ae7e8911594e4a30b8af1bd068eeaa70382fc85019cc8bb7bbcd526bbe524e99f178aa30d802a000502f901bfcf02000501d4013ff91ea11f0ce507001a01d401c301010000190401180b01330202010109120e051c15000616010701022c1e0a07030202180a05090c0b01011213000a0594010cf92c9d098603b588a784a702869ecacfb10189aebfbbef3eb885c9e125bb9cf9870cbeb4a8ad0b968396f5099a93a49903dcd6b2a70388dbe1b3029e80d1b140000601a501c5c6d72baae1d515b5f0af0b9c9cb1058ce9ff0387d999019ebda774e7eb26f7f924e99f17aeaf0acfa12a000501a501bd01000601a501dd1ea11e0cf906001a01a501ad010100000da702000cff2ca3098603b6d2f0c7e102879890ab870189ee94dfd93ed4fde5d725cccbbd810cc49994ab0b9b99fda3099eb5abdf03deb3a9e1038a91e3f5029f85998749000501a3014ee9fab12bbeecc315bfe7990ba1b687058f98c903898edf019f86e1759dfd2789ff24e99f17b9990ad4970688cf03acdf31000501a30140fb1ea11e0cff07001a01a301a601000901a301a302000d832ca709860287e99492eb018a98cdccf53ee8a3a2fb25d89594fd0cc88786ff0b9ed3ec9709a1a1b0e303dfc6cedd038b8b90a1029fddc8eb3d000601a301829ced2bcc9eb715c6b6b50ba4f1eb0590e2a5038a87e3019fb7dd75c28927968324e99f17c0b50ad7bb0688cf03ade330000601a3018f1ea11d0d8306001a01a301a201020000010700810da102000d852ca90986028891d686dd018aadea83c33ef1f681cd25ddfa80fb0cc9fe80a90ba0b0e3d109a2d7b3a503e090a19b038bc7e6b702a089e0dd019f9599c94f8eae8b2bd2f7b115c9de830ba6cfdd0591c793038ac4a5019fd09b75d48f279c8524e99f17c4830ad98d0688cf03aea501d3e76ef941991ea11d0d850c9f0a8b0983038101e701a5694d372321150f0b07050301130da0010201a600370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1567,2,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 159 0xe9502170f0c1817011302010119060d0203021003030114050200000e8b02180304020342180303300c0506020e050e89020300000e853700050601f30100050601ef0100050601e70100050601e50100050601df0100050601d90100050601d70100050601cf0100050601c50100051c01af02020501011818170d091b041118040e050200000da91700050601a3020100000da1020109003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 222 0xe95020c050b08210610021b02012908090f0110050200000e8b0246023016020f0603030a04080c050e89020300000e853100050601f50100050601ef0100050601e70100050601e50100052101e1020c05040718181810070c0508150b100110050ddf1600055301d90100050601d70100050601d10100050601c50100052001af02020102010130011502015c0c05300b09080812050200000da9020100000da5020602020101191807012302021829080110050da3020300000da302110718130511070b02040403181701080f0212050da1020355003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1559,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2303 0xe8f02000caf2bcb098615b5ddffd1c509de9f8bbcab0791f4d59b97039fb583e9b901f99fe8d8ef0182c7c383f13bac92eabf23cdd88cd90bef9daef30acf97f2ab08e5c4c78f03c587fbb902f796ed85028feb96ef56000601b50184c9812997ffcb14bbb6e90adc8ab705f1929d02f69a8f0196d0b96fcc8d2599af24d19716a8e90a92c70688cf03b0ed30000501b5013deb1ea1210caf07001901b5010e8e020009108301fd02000cbd2bd9098609e9a1efc1f10799ff9ec9f503a38ba595fb01fbb9fcd9fd0183dba8f8a33befa9f0ed23f5ffc3db0bfcd596c90adb9ac3f108efbed8dd03c988ebfb02fabfc89f02929ef3fd4f000601de01d9c1d329c6cfd114d2cc8b0ae89bd505f7e6e702f9c1dd0197fafb70cab725c3bd24d19716c28b0a9e850688cf03b4d730000601de01b11ea1200cbd06001a01de01fc0102000004050104010103180513183043050b010c3112000000130305180b25180e1d0503030c030202102c000b07a801c12bdd098609ecb4f9e885079ca6eab2d903a491d3a2d701fc8acbc881018485c6879f3c82c2e0b12481c1d3b70c80c0c6bd0aded2928508f2aadde103ca9bb0d702fbb8f4cb0292f6ea814b000501b5014bf1e48f29d3f8e514d99ba70aebd7b905f9dab302fabae10198abd770eec325cfc124d19716c9a728000701b501b5e302000601b501c51ea1200cc106001a01b501f701000907a801f102000cc72be3098609f191c9a1a3079fe29c8fef03a5db98b5e101fd83c1ed870184c4f1ddd93c9fa887d72492e4eb810c86a1ceab0ae3e5c7a308f6cce5a703cbf797e102fceef78d0293fadb874f000601ae019697e929e7f6c314e392910af0f18f05fcc7e502fbf0a70198f4e17aebfd25e1c724d19716d49127000801ae01b501000601ae01e31ea1200cc706001a01ae01f001000602df01c92be5098609f2db8eb4ad07a0f68284a103a69eafbc8f01fdabe9a4890184da80a5973ca8f4bfb92498c5f2ef0c8897a6a50ae5c1aead08f882e7e903ccc0ba8f02fdabcda30294a6d6894b000601b101a2a98729eecb8d14e6b9df0af2cf8105fdc1cb02fcace901998d8f7aebfd25e7c924d19716d7df27000701b101b7fb02000501b1013eed1ea1200cc907001a01b101ed010100000de902000ccd2be9098609f5ee98dac107a39dcded8503a7a4ddc8eb01fdfcb8928d0185849db4933cbc8daefd24a48882cb0c8c82d6990ae8f8fcc108faeeeced03cdd2feeb02fea4f9cf0294fecc8d55000601ae01bacbc329fbf4a114ed88fb0af68ae505ffb59702fda5ed0199bdeb7aebfd25f3cd24d19716defb27000701ae01b98702000601ae01811ea1200ccd06001a01ae01e80100050baa010cd32bef098609facae893df07a6d8ffca9b03a8eea2dbf501fef5aeb7930185c3c98acd3cd8f2d6a324b5ab9a950c91e3de870aee8cb1df08ff90f4b303cfaee5f502ffdafc91029682bd934c000601e601deff9d2a8ff1ff14f6ffe50afba4bb0682a2c902fedbb3019a86f57aebfd2685d324d19716e9e527000701e601bad902000601e6019f1ea1200cd306001a01e601e1010100003f0202021b0b01170d1302020118180f04040101140000001504040f0a180c0c1002010202010f091501011405011634000a09cb010cd52bf1098609fc94ada6e907a7ece5becd03a9b1b9e2a301ff9dd5ee950185d8d7d28b3ce2bf8e8524bb8ca2830c93d9b6810aefe898e90980c6f6f503cff888a3038097d2a70296aeb8954c000501b5014ceb90bb2a96c6c914faa7b30afd82ad06839caf02ff97f5019a9fa37aebfd268bd524d19716edb328000701b501bb9f02000601b501a91ea1200cd506001a01b501df010103000705c801d902000cdb2bf709860a80f0fce08707aba8979be303aafafef5ad028096cc939b01869883a8c53cffa4b5ab24ccafb9cd0c99babdef0af4fbce870984e8febb03d1d3efad0381cdd4e90297b2a99b4f000601c3018fc4952aaac4a715849e9d0b829c83068689e10380cdbb019ae8ad7aebfd269ddb24d19716f89d27000701c301bcf102000601c301c71ea1200cdb06001a01c301d8010200000c0a0131180a09210f041201030201011016000706ce010dcd02000ce52c81098607b18b94e1dd03adcaf295930281e091a6a5018781cc8dfb3dafa2cc9524e994e0f30ca386f5d10afdc6d1b9098bf78b8503d4c29b930383fd83d702998e90a54a000501ab014dcc9aab2acbeb991594e4a30b8af1bd068aeadf0382fc85019be2937aebfd26bbe524d197178aa30d802a000502d001bfcf02000501ab013ff91ea11f0ce507001a01ab01cc01000501ab01b702000cf92c95098607bcd18fedd103b2ead8d4df0284f39bccb90188d4ddd8e73e8f9ef9e925a2dfafbf0cb69fe5950b8edcd89d099a93a49903da9ef2df0388dbe1b3029cc5deb949000601a501c5c6d72b8eb8fd15b5f0af0b9c9cb10694acdb0387d999019dd5df74e7eb26f7f924d19717aeaf0acfa10688cf03ab9930000601a501dd1ea11f0cf906001a01a501b601000502ce01b102000cff2c9b098603b4b49de7e90285ec91f1bf01899489afa13eac84a18f25b482c7890cbc80ed830b93f08dbb099eb5abdf03dbfad9e9038a91e3f5029dc9cfbf43000501a9014ee9fab12ba2b6db15bfe7990ba1b68706979a8d03898edf019e9ee9759dfd2789ff24d19717b9990ad4970688cf03acdf31000501a90140fb1ea11e0cff07001a01a901b001020000010700810dad02000d832c9f098603b5bacbf4c50286bce0dfc30189bea6be9d3ebf9d90d325bfc4d6e50cbfec9cf70b97a7dbcf09a1a1b0e303dd8d9ec5038b8b90a1029ea1c5c34d000601a501829ced2bafdfef15c6b6b50ba4f1eb06998dd9038a87e3019ecfc57aebfd27968324d19717c0b50ad7bb0688cf03ade330000601a5018f1ea11e0d8306001a01a501ac010200000dab02000d852ca1098603b5fde2faf30286e58896c50189d3b585db3ec8e9c8b525c5a5ded30cc1e1f4f10b9983c2d909a2d7b3a503ddd6c0f3038bc7e6b7029ecdc0c5019ead98914f8eae8b2bb6b4b915c9de830ba6cfdd069a87bf038ac4a5019ee7f37aebfd279c8524d19717c4830ad98d0688cf03aea501d3e76ef941991ea11e0d850c970a8b0983038101e701a5694d372321150f0b07050301130daa010201a800330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1559,2,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 189 0xea502000506019f020100000e950222010b2629030201011817010507020303010101010116050200000e8f2500050601fd0100051c01f902020b010b25291f0f0209130201010e1100053201f10100050601ef0100050601eb0100050601e30100052001e1021b020613120c04121001020401010143020412050200000dd91b00052101cf020c0302335d010101080902020101010110050dcd020300000db91c00050601b10100050601ad020100000dab020109003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 276 0xea5020100000ea102120d011808102d0201180d0a0110050410050e9f020300000e9502151613180e0d040501112009050b0e050200000e913900054f01ff020402021a0902018611060130190c050dfd1300053101f902110205181018150b30090401030202041200064301f30203020219112708051b2c010201010e050df11400054301ef0100050601eb0100050601e30100055201e1022a1503280502190d140803010101010110050200000ddb02090908161a111f180809040317020e050dd92c00051b01cf02070402020229082f010f09110403180110050dcd1600052501b90100050601b3020100000daf0202010101180612281f012b0202020e050dad020300000dab020122003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1561,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block17 (.cons rankEight1155Head1291component_01Block14 (.cons rankEight1155Head1291component_01Block11 (.cons rankEight1155Head1291component_01Block8 (.cons rankEight1155Head1291component_01Block7 (.cons rankEight1155Head1291component_01Block20 (.cons rankEight1155Head1291component_01Block19 (.cons rankEight1155Head1291component_01Block18 (.nil)))))))))
      31 339 0xb040104020101190a023a011913050c03020202030116000000100a12311401020118090f1503010e29000a01ba010ca32bc7098615aef4efc8f909db929bb8b7078fd1cfedd3039eb0debdbd01f8d0b8d88b01829df98fd53b999fe49b23c2acd5dd0bebb9c79f0acbe786b708dd80b88303c3f7d7bd02f4aae881028f94ce8b7ba0d2854abbe1cd298af0d714a7c9950ad1d78b04eaf98502f3af830196a0bd6edfe924f5a324e99f1693950a88db0688cf03adc901d3e76ef93daf1ea1210ca30c9f0a8b0983038101e701a5694d372321150f0b07050301130e93010101b0000a70010dcb0200050601c30100050601c10100051f01bd0204031008200f5d0b0b04012011190e050dbb020300000db51a00050601b30100050601ad0100050601a101000506018d020100000d870215041f0c0c18060b02010101013001100402010214050d85020322003b0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1553,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2702 0xc9f2bb50986158fc9f2f7e309ccf385d9ad078598d0fda10399d181f38f01f5e3e7c5890180def9a4973ac2b790b9238ea189ef0bda8b83a50abca2d3ad08da94b2ff03bee0f18f02f3b1bbd5028c86f78979ebf0a74aa3bf9128ced08d14a0f9f90ace9ba705e6d4cb02f2b5ff0194c48f6ebbdd24e99f24bf91168bf90a85b70182000513cd01bd01000601bb019b1ea1210c9f06001a01bb01ab0100080a93010ea702000ca32bb909861596bda1c5d709d084c9b6f90787bf8b979d039ad6ede7d301f6b48ed7e501818981ccbb3ad5c6c5d52399ddc3b30bddf4c1910abfd8c8f908dd80b88303bff2edd302f4aae881028cdec1e556000601b401bbe1cd28dbf2d914a7c9950ad1d78b05e8c79f02f3af830194f4d36edfe924f5a324bf911693950a88db2a000513b401c901000601b401af1ea1210ca306001a01b401a6010006049c01ab2bc1098615a4a3fee1bf09d6a7d0f291078c8bffcb95039ce2c5d0db01f7d4dcfd9d0181dd929d833afbe5b08d23b0d6b6bb0be5c7bce90ac6c4b49108e2d8c28b03c296e6db02f69dc0d9028e8dd79d51000501b7014aeca6c528f6b7f114b4e7cd0ad8ced305ecacc702f5a18b0195d5db6fa881258dab24bf9116a1cd0a8fa30688cf03afe131000601b701d71ea1210cab06001a01b7019b010100000e9702000caf2bc5098615ab97adafb309d9b994cfdd078eb2b9e591039de8b1c59f01f8a5848ff90182879ac5a73b8ef4e5a923bc92efff0be9b0fad50ac9faa9dd08e5c4c78f03c3a8e39f02f796ed85028ee5a1f95b000601b10184c9812983dabd14bbb6e90adc8ab705ee9f9b02f69a8f0196869f6fcc8d2599af24bf9116a8e90a92c70688cf03b0ed30000501b1013deb1ea1210caf07001a01b10196010200000e8502000cbd2bd3098609e4b6c1d7a70796b985c08303a1bceb9d8d01fabe8d91bb01839ab7d2a53bd1eadfcb23e4a6b9ad0bf6e2938f0ad5f785a708efbed8dd03c7a7d78d02fabfc89f029197e7bb55000601ae01d9c1d329b293c714d2cc8b0ae89bd505f4f0c102f9c1dd0197b08d70cab725c3bd24bf9116c28b0a9e850688cf03b4d730000601ae01b11ea1200cbd06001901ae010e8402000605f101c12bd7098609e7c885b4f30798dfbfd9ff03a2c2d791d101fb8eb4a4970183c4bffac93be4fa94e723efe2f2f10bfacbd0fb0ad9acfaf308f2aadde103c8b9d3d102fbb8f4cb0291efb2974b000501e0014bf1e48f29bfb69314d99ba70aebd7b905f6e39502fabae10197e0d17aafbb25cfc124bf9116c9a728000701e001b5e302000601e001c51ea1200cc106001a01e001ff010100005604060e0102020101020b0e130301010d0c1200000076012a071810030201010118080a05081101122e000a0ee1010cc72bdd098609eca2ab81a5079c999780f903a48bb980b701fc86ef80a1018483ccb6ff3c81d1a4d12480fdc9970c80a9eddd0adebdeba508f6cce5a703ca94ceb702fceef78d0292f2e2a14c000601ae019697e929d3aa8514e392910af0f18f05f9cf9302fbf0a70198a9b77aafbb25e1c724bf9116d49127000801ae01b501000601ae01e31ea1200cc706001a01ae01f7010006049101c92bdf098609edeb8cf08b079dacb48df703a4ceaefad901fcaf82c9cf018498d0cb913c8b98ff9f2486dbe5f90c829eccd30ae098e68b08f882e7e903caddccd902fdabcda302939ec7cf4b000601b501a2a98729d9fbab14e6b9df0af2cf8105fac8bd02fcace90198c1d97aafbb25e7c924bf9116d7df27000701b501b7fb02000501b5013eed1ea1200cc907001a01b501f501010000010700810df102000ccd2be3098609f0fcd0cdd7079fd2eea7f303a5d49aef9d01fcffa9dcab0184c2d8f3b53c9ea8b4bb2492989fbd0c86888abf0ae3cedbd708faeeeced03cbefc99d02fea4f9cf0293f692ab59000601ae01bacbc329e79df714ed88fb0af68ae505fcbb9102fda5ed0198f29d7aafbb25f3cd24bf9116defb27000701ae01b98702000601ae01811ea1200ccd06001a01ae01f001000606e301d32be9098609f5d6f69a8907a38cc5ceed03a79cfcde8301fdf7e4b8b5018581e5afeb3cbaffc4a524a3b2f5e30c8be6a7a10ae8dfcc8908ff90f4b303cdcac48302ffdafc910294f9c2b54b000601ae01deff9d29fb91e914f6ffe50afba4bb05ffa78f02fedbb30199bb837aafbb2685d324bf9116e9e527000701ae01bad902000601ae019f1ea1200cd306001a01ae01e901000506d7010cd52beb098609f79fd888ef07a49fe2dbeb03a7dff2d8a501fe9ff881e3018596e9c3fd3cc4c79ef324a99192c50c8ddb86970aeabac6ef0980c6f6f503ce93c2a5038097d2a70295a5a7e34c000501b1014ceb90bb2a81e38f14faa7b30afd82ad0680a0b902ff97f50199d3a57aafbb268bd524bf9116edb328000701b101bb9f02000601b101a91ea1200cd506001a01b101e7010100000de102000cdb2bf1098609fbf9fdd5a107a7d9ba82e503a9a8d4c78b01ff98b2dded0185d5f680b33ce19eaedd24baabe8eb0c93b9a2f90aefcbb7a10984e8febb03cfeebd8b0381cdd4e90296a8d7ed55000601ab018fc4952a95d78115849e9d0b829c8306838cb70380cdbb019a9c8b7aafbb269ddb24bf9116f89d27000701ab01bcf102000601ab01c71ea1200cdb06001a01ab01e001000501ab01d502000ce52bfb098607adb9cbc3db03abf7a2aab50280e194ccd30186bf8ae58d3d9184f3e324d782f8d50c9d80fdc70af8929d9f098bf78b8503d2dbb4b50383fd83d7029883d2d349000501ab014dcc9aab2ab6edbf1594e4a30b8af1bd0687eb890382fc85019b95b57aafbb26bbe524bf91178aa30d802a000502cd01bfcf02000501ab013ff91ea11f0ce507001a01ab01d4010200000dbf02000cf92c8f098607b8f9eec5c703b194bdf1890283f2d8aa9f018891b4aec13df0d1fdef2590b198a90cb090b2e30b899fe99b099a93a49903d8b5a3890388dbe1b3029bb9c89f4f000601a201c5c6d72af99abb15b5f0af0b9c9cb10691a8ad0387d999019d888974e7eb26f7f924bf9117aeaf0acfa10688cf03ab9930000601a201dd1ea11f0cf906001a01a201be01020000000cff2c95098603b2dd9fdfef0284eb9386a90188d0c0eaf73e8da98dd925a1cbeecf0cb5eecfc50b8eb0d9cd099eb5abdf03da909def038a91e3f5029cbcf8a946000501a2014ee9fab12b8d8ead15bfe7990ba1b687069494ab03898edf019dd0ef7aafbb2789ff24bf9117b9990ad4970688cf03acdf31000501a20140fb1ea11e0cff07001a01a201b701000601a201832c99098603b3e38bd4b30285bbba99850188fac9939b3ea0b8c2f525ad88a8930cb9d88db10b91e6cf9909a1a1b0e303dba29ab3038b8b90a1029d94c3853f000601a201829ced2b9ab0f915c6b6b50ba4f1eb069686ff038a87e3019e81b37aafbb27968324bf9117c0b50ad7bb0688cf03ade330000601a2018f1ea11e0d8306001a01a201b301000501a2010d852c9b098603b4a681ced50285e3cde2b301898fcda7ad3eaa809dc325b2e6c4f50cbbcceca70b93c1c9ff09a2d7b3a503dbeb98d5038bc7e6b7029dc0a8b3019ddf97874f8eae8b2ba1829f15c9de830ba6cfdd069780a9038ac4a5019e99d57aafbb279c8524bf9117c4830ad98d0688cf03aea501d3e76ef941991ea11e0d850c910a8b0983038101e701a5694d372321150f0b07050301130db10101019f003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1553,2,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 158 0xeb90206030201010109000545010501157801012a05020c05040418050200000ead1400050601a701000506019d010005060197010005060185020100000e810700051e01f9021209072a0c0c14010101012a03020e0c10050200000df71900050601f10100050601eb0100050601e90100050601e10100050601d50100050601bf0100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xeb902090202010e0a26522d01020d0b180511010215000557010ead0200052501a90210091f101905020b02040501011815031203030114050ea7020300000e9d200005060199010005060187020100000e810700052001f90228020612061103020101170118020708070112050200000df71b00052101f3020a070202031632080d0322071309030110050df1020300000deb1c00050601e90100050601e10100050601d70100050601c10100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1549,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2192 0x3a10161a2d030508030302040c0000004e121901020a1013030202170c1d000b039101bd2bcf098609e199cde5cb07948a9fb9b703a0b399f79901f9ebc2e18f0182ef96e3d13bbe95fedf23d8c0b2b90bf2eae6930ad2b4dbcb08efbed8dd03c691c99902fabfc89f0290bddf8f4b000601b101d9c1d329a4c0eb14d2cc8b0ae89bd505f2f6fd02f9c1dd0196fe9970cab725c3bd24b38d16c28b0a9e850688cf03b4d730000601b101b11ea1200cbd06001a01b10189010100000e8502000cc12bd3098609e4aa8d92e70796aff8c9c303a1b8d9dbcd01fabbcfb6fb018399919ce53bd19f8d8b23e3f987ed0bf6d382cf0ad5e9c0e708f2aadde103c7a395cd02fbb8f4cb0291958cfb55000501e0014bf1e48f29b1df8714d99ba70aebd7b905f4e98102fabae10197aecd7a878f25cfc124b38d16c9a728000701e001b5e302000601e001c51ea1200cc106001901e0010e8401020000030404491103011616020202010c05040101010114000000730520042416052b02060e0101010101102f000b098701c72bd9098609e982ec96d10799e8bea1d503a380f9b29b01fbb3e2b7dd0183d888f2c33bedece2cd23f58e87fb0bfcafada90adaf8d8d108f6cce5a703c8fdc89b02fceef78d02929891dd4b000601cb019697e929c5ccb114e392910af0f18f05f7d48702fbf0a70197f79b7a878f25e1c724b38d16d49127000801cb01b501000601cb01e31ea1200cc706001a01cb01fd010100001601041b0c2202130401180e0a0a070403011218000707bd010dfb02000cc92bdb098609eacb8bed9f079afbaae9db03a3c3d9a4b501fbdbe8e2d30183ed868f8d3bf7b1a9e323faeab2d50bfea3bbc70adcd38b9f08f882e7e903c9c6aeb502fdabcda30292c3e8d350000601b201a2a98729cc9bbf14e6b9df0af2cf8105f8cd8902fcace901988fb57a878f25e7c924b38d16d7df27000701b201b7fb02000501b2013eed1ea1200cc907001a01b201fa0100080a8901000ccd2bdf098609eddbcb9abb079da183f9e703a4c99988e901fcabf5b8bf01849780c8a13c8abab88f2486a388890c828bd8830ae087f0bb08faeeeced03cad7fae902fea4f9cf02939b96bf4d000601b101bacbc329d9b9db14ed88fb0af68ae505fabf8d02fda5ed0198bfe97a878f25f3cd24b38d16defb27000701b101b98702000601b101811ea1200ccd06001a01b101f501000507ac01ef02000cd32be5098609f2b4aa9ea507a0d9c9d1f903a691b8dfb701fda488b9a10184d5f89dff3ca7888dd12497b888970c87e882dd0ae59788a508ff90f4b303ccb2adb702ffdafc9102949e9ba14f000601b101deff9d29eda78514f6ffe50afba4bb05fdaa9302fedbb3019988b77a878f2685d324b38d16e9e527000701b101bad902000601b1019f1ea1200cd306001a01b101ee01000508cf01ed02000cd52be7098609f3fcc9f4f307a1ecb699ff03a6d498d1d101fdcc8ee4970184eaf5bac93cb0ccd4e7249d94b2f10c89dc90fb0ae6f1baf30980c6f6f503ccfb93d1038097d2a70294c9f2974f000501ae014ceb90bb29f3f69314faa7b30afd82ad05fea39502ff97f50199a0d17a878f268bd524b38d16edb328000701ae01bb9f02000601ae01a91ea1200cd506001a01ae01ec01000508c3010cdb2bed098609f8d5a8f8dd07a5a4fbf29103a89cb8a89f01fec4a1e4f90185a9ed90a73ccd9aaaa924aea9b2ff0c8fb8bbd50aec80d2dd0984e8febb03ced5c69f0381cdd4e90295ccf6f94c000601f4018fc4952a87e3bd15849e9d0b829c8306818e9b0380cdbb0199e99f7a878f269ddb24b38d16f89d27000701f401bcf102000601f401c71ea1200cdb06001a01f401e50101000005000509010202021f0400061201210103010102020104052725010d000509010203301d03010501041b0c020b01013000000004020304011817117e010117171b0e22000a06d0010ce52bf7098607ab839adaaf03aaea97e3a102808cc1bbc7018692df9f993cfcf18e9724caf788c10c98fd82eb0af4c4cfe3098bf78b8503d1c1c5a10383fd83d70297a7a9c746000501a8014dcc9aab2aa8ef831594e4a30b8af1bd0685eba50382fc85019ae2a17a878f26bbe524b38d178aa30d802a000502d301bfcf02000501a8013ff91ea11f0ce507001a01a801d901010000000cf92c8b098607b6bfd8aaeb03b085d6d9a502839d80e8e30187e4c3bcfd3ddc9ed5f3258492b3c50cac8691970b85ccc9ef099a93a49903d799c3a50388dbe1b3029adc8ee34c000601ab01c5c6d72aeb868f15b5f0af0b9c9cb1068fa5b90387d999019cd4a57a878f26f7f924b38d17aeaf0acfa10688cf03ab9930000601ab01dd1ea11f0cf906001a01ab01c3010100000dbd02000cff2c91098607b9f89e82fd03b1cdf6aff302849593e9c50188a3bb92db3df8ecabb52595a7b3d30cb1e2bbf10b8adbe1d9099eb5abdf03d8f3f5f3038a91e3f5029bdf93c54f000501a9014ee9fab12afef3b915bfe7990ba1b687069290bf03898edf019d9cf37a878f2789ff24b38d17b9990ad4970688cf03acdf31000501a90140fb1ea11f0cff07001a01a901bc01020000010700810db902000d832c95098603b2d3b694a70284e5a0bfb10188cdb5cbef3e8bf5b9e125a0e089870cb5cad8ad0b8e90c6f509a1a1b0e303da85c2a7038b8b90a1029cb6c1b14d000601a501829ced2b8c91d515c6b6b50ba4f1eb069482c3038a87e3019dcda77a878f27968324b38d17c0b50ad7bb0688cf03ade330000601a5018f1ea11e0d8306001a01a501b8010200000db702000d852c97098603b3969686c102858da6eaa70188e2b2e8b93e95ba80f725a6bcb3e10cb7bee6cb0b8feaf9c309a2d7b3a503dacea8c1038bc7e6b7029ce298a7019dab96ab4f8eae8b2b92e0e315c9de830ba6cfdd0694fbc5038ac4a5019de5c17a878f279c8524b38d17c4830ad98d0688cf03aea501d3e76ef941991ea11e0d850c8d0a8b0983038101e701a5694d372321150f0b07050301130db6010201a8002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1549,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xebf0200050601b30100050601ad0100050601a301000506019d020100000e8b0273024b0f02010301010c0b02170d01010102070114050200000e872300054101ff021605020403300c0c0f02060118150101010e010202020301181b00054b01fd02020317250c0e010101041b0e1a05030110050dfb020300000df71c00050601ef0100050601ed0100050601e70100051e01db0212030101011c2c18150102170103150110050200000dc51900050601bd0100050601b9020100000db702010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1549,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xebf0200050601b30100050601af0100050601a301000506019d020100000e8b02041f18180608020106010a081e090d0101011a00056b010e870200053901ff020c010d24186015102309070701010e1100054f01fd02150404011406300607041d0217011104030112050dfb1800055701f70100050601f10100050601ef0100050601e70100052001db02710402011818290402010f0914040904040812050200000dc51b00050601bf020100000dbb0207291828080f14060b04080601020e050db9020300000db902012200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block28 (.cons rankEight1155Head1291component_01Block29 (.cons rankEight1155Head1291component_01Block30 (.nil))))
      16 1097 0xec70205021925130302040202031029100e12000820010ec7021302040c2727020103010218170a0602010501011405021a00063101040101010115040c3304030118010f040515030114000000130101010119090e010e09690b0302181819122b000a08c0010c912ba3098614f0c2e1999909bee494f49706faebcb88b30394f6dca6dd01f2fab7b0eb7fa1d3eef539ecb1e0fb22dad186fd0bc8f0acff0aacf0829708d09aa1b103b9d080dd02f088e0bb0288fce6eb78b8dda549cec6bf2892f4b71489e4d70ac28a8905de90d102ef8eb10192e9dd6dbdb324bf9124b38d15f2d709f9f90688cf03a8d30186000601b501d51ea1210c9106001a01b501c501000502e801bd02000c972ba9098614faecb2a1cf09c3bcf3f88106fea490e0c50396befbfdab01f3f2cab1cd7fe0cbc4d33a88ffb6bd22ebe6878b0bceccd7d90ab1ff9a8108d4bca8f703bbaab3ab02f1bee2fd0289ffebcd78f4a5a349f2fa9928a6e1e11493dbc10ac7a3df05e0fbd702f0c3f70193b2ab6df3c524d19724b38d15fdc109feef0688cf03aaa50189000501b3013cf31ea1210c9707001a01b301bc01000602ea019f2bb109861588cec9829709c9ddf2d2b90782efc380dd0398c9fbc69301f592e3dda50180b4c0b6fb3aaf91d3952382d7b1f30bd69d90d10ab8e8e4b908da94b2ff03bdcdcc9302f3b1bbd5028baec7a579c3dacb4aa3bf9128c19e9914a0f9f90ace9ba705e4dfdf02f2b5ff019493936ebbdd24e99f24b38d168bf90a85b70688cf03acbd0186000601b7019b1ea1210c9f06001a01b701b1010100000ead02000ca32bb50986158fbfd4b2bb09cceeb1ffd50785959c90e90399cfbbaac701f5e2f0b3910180debaf08f3ac29ae1c1238e9087a70bda85ad8d0abc9dc9d508dd80b88303bedf98c702f4aae881028c85f5915b000601b401bbe1cd28cebcb514a7c9950ad1d78b05e6d1e302f3af830194c3c76edfe924f5a324b38d1693950a88db0688cf03adc930000601b401af1ea1210ca306001a01b401ac01020000000cab2bbd0986159da1eb938309d38fb0da8d0789e0ceb181039bdabaf3af01f78389dee90181b2afe2b73ae8acfe9923a581b28f0be1d5e6850ac387948d08e2d8c28b03c182b1af02f69dc0d9028db4d0e958000501b4014aeca6c528e8f8ed14b4e7cd0ad8ced305eab5eb02f5a18b0195a4af6fa881258dab24b38d16a1cd0a8fa30688cf03afe131000601b401d71ea1210cab06001a01b401a101000501b4010caf2bc1098615a492f6c3a709d69ff087a9078c86a7c18d039cdffad7e301f7d396b4d50181dcaa9bcb3afbb68cc523b0ba87c30be5be82c10ac6bbf9a908e5c4c78f03c293fde302f796ed85028e8bfed5019dab96ab4b84c98128f6978914bbb6e90adc8ab705eca7ef02f69a8f0195d4e36fcc8d2599af24b38d16a8e90a92c70688cf03b0ed01d3e76ef93deb1ea1210caf0c8d0a8b0983038101e701a5694d372321150f0b07050301130e9b010101b1001d0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1543,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2605 0xeb502000ca32baf0986158583a0d5d109c88d8eecdf0781d6b5c79b039884afcef501f4e982fc9301809ed0e5cd3aa5998ba322fcdbed950bd49ecf870ab7858adf08dd80b88303bd81d8f502f4aae881028b81829356000601b401bbe1cd28baaaff14a7c9950ad1d78b05e3e1c902f3af830193f9f56edfe924f5a324a1871693950a88db2a000513d201c901000601b401af1ea1210ca306001a01b401b401000605d701ab2bb709861592decddda909ceab80b68707869fc4c9e3039a8eaae7ad01f688ccf19b0180f29c8ac53acb98b3ab2393c1ebcd0bdbeba3ef0abdeba48708e2d8c28b03bfa3e1ad02f69dc0d9028caf879b51000501b7014aeca6c528d4daa714b4e7cd0ad8ced305e7c3e102f5a18b0194daad6fa881258dab24a18716a1cd0a8fa30688cf03afe131000601b701d71ea1210cab06001a01b701a901000505d101a502000caf2bbb09861599cca4a19509d1b9f99adb0788c48c8b87039b93a8b3c901f6d8b1ebdf01819c81dd813ade9887af239ef4eae90bdfd1cea30ac19eb0db08e5c4c78f03c0b4e5c902f796ed85028d8689df55000601bb0184c98128e1f1fb14bbb6e90adc8ab705e9b4ed02f69a8f01958ac96fcc8d2599af24a18716a8e90a92c70688cf03b0ed30000501bb013deb1ea1210caf07001a01bb01a40100080e96010e9302000cbd2bc9098615b1cc938ecf09dcae9ffb810790c486afc5039ee4dffeab01f8efd398cd0182aea5bdd33ba0d6edbd23c6e7a88b0becf7e2d90acd919d8108efbed8dd03c4b0b4ab02fabfc89f028fb6d2cd56000601b101d9c1d3299084e114d2cc8b0ae89bd505f080d702f9c1dd0196b3ab70cab725c3bd24a18716c28b0a9e850688cf03b4d730000601b101b11ea1210cbd06001a01b10192010200000e8d02000cc12bcd098609dfbd98dfd50792e8cdf0e9039fe9ddcac701f9bfb893910182d88b908f3bb3d6c1c123d29aa7a70bf0de8d8d0ad0c4a9d508f2aadde103c5c1b8c702fbb8f4cb02908dd59155000501ae014bf1e48f299d9cb514d99ba70aebd7b905f1f1e302fabae10196e3c779cacd25cfc124a18716c9a728000701ae01b5e302000601ae01c51ea1200cc106001a01ae018c01000607a301c72bd3098609e493cdf6d307969fb992df03a1b199fcf101fab78fcaf7018396e3cbe93bd095ffc723e3a6e6910bf6b7ccdb0ad5d0fcd308f6cce5a703c79afef102fceef78d02919098f74b000601b1019697e929b0fff314e392910af0f18f05f4dbb502fbf0a70197abf179cacd25e1c724a18716d49127000801b101b501000601b101e31ea1200cc706001a01b10185010100000e8302000cc92bd5098609e5db8aa8fd0797b1dcf3b103a1f3d8e2ff01fadf8288990183abd6b5873bd9d5e9c923e980a5df0bf8aae1f50ad7aac2fd08f882e7e903c7e3c0ff02fdabcda30291bbda9955000601de01a2a98729b7cbdd14e6b9df0af2cf8105f5d3fb02fcace90197c3ff79cacd25e7c924a18716d7df27000701de01b7fb02000501de013eed1ea1200cc907001901de010e82010200000501030101110615020201137842060401011200000016020113053018090e01160207011001102d000a0cbb010ccd2bd9098609e8ea838dd10799d6a4b4d503a2f8d6af9b01fbaee782dd0183d5bc87c33becd5bdcd23f4b3a4fb0bfc918ca90adaddcfd108faeeeced03c8f4c59b02fea4f9cf029292dcdd4c000601b501bacbc329c4e3b114ed88fb0af68ae505f7c58702fda5ed0197f49b79cacd25f3cd24a18716defb27000701b501b98702000601b501811ea1200ccd06001a01b501fd010103000706ed01f702000cd32bdf098609edc0b8a4cf079d8d8fd6cb03a4c092e1c501fca6bebac301849494c39d3c8994fbd32485bfe3e50c81eacbf70adfeaa2cf08ff90f4b303cace8bc502ffdafc91029395a0c34f000601b101deff9d29d8c6ef14f6ffe50afba4bb05faaed902fedbb30198bcc579cacd2685d324a18716e9e527000701b101bad902000601b1019f1ea1200cd306001a01b101f6010200000df502000cd52be1098609ef87f4d6f9079e9fb3b79d03a582d1c7d301fcceb0f7e50184a987acbb3c92d4e5d5248b99a3b30c83dde1910ae1c3e8f90980c6f6f503cb96cdd3038097d2a70293c0e1e555000501ae014ceb90bb29df92d914faa7b30afd82ad05fba79f02ff97f50198d4d379cacd268bd524a18716edb328000701ae01bb9f02000601ae01a91ea1200cd506001a01ae01f401000505b6010cdb2be7098609f3dea9edf707a1d69ed99303a6ca8df9fd01fdc688afcb0184e7dfe8953caf94a3db249ca5e29d0c89b7a0df0ae6d0bbf70984e8febb03ccf093fd0381cdd4e90294c3a5cb4c000601ae018fc49529f2f69715849e9d0b829c8305fe90f10380cdbb01999cfd79cacd269ddb24a18716f89d27000701ae01bcf102000601ae01c71ea1200cdb06001a01ae01ed01000505aa010ce52bf1098609fbc3d7e9c907a7b1d1bcad03a996c7f8c301ff8dc4e1f50185d09df6ab3cded3b5e524b8e5a0a30c92f78ae10aef909bc9098bf78b8503cfdadec30383fd83d702969cebf54c000501ab014dcc9aab2a93f1a91594e4a30b8af1bd0682ebcf0382fc85019a95c379cacd26bbe524a187178aa30d802a000502da01bfcf02000501ab013ff91ea1200ce507001a01ab01e1010005059e01cb02000cf92c85098607b2e8b782e103aeafbbf5cf02829cbdc6c90187a19a92d73dbdd1d9f924f1e49caf0ca5f6dee50b808fdaed099a93a49903d5aff3cf0388dbe1b30299cff8c949000601af01c5c6d72ad5e7cd15b5f0af0b9c9cb1068ca18b0387d999019c86cf79cacd26f7f924a18717aeaf0acfa10688cf03ab9930000601af01dd1ea11f0cf906001a01af01ca01020000010700810dc502000cff2c8b098607b69fa2a4d703aff6f8a7f902839494feaf0187dff2ceb13dda9197ff2582f0db990cabd09eb30b859cadeb099eb5abdf03d789b9f9038a91e3f5029ad2bcaf53000501a2014ee9fab12ae9cb8b15bfe7990ba1b687068f8add03898edf019ccef979cacd2789ff24a18717b9990ad4970688cf03acdf31000501a20140fb1ea11f0cff07001a01a201c401020000000d832c8f098603b0fbf5f4950283e3f9f8f3018889d8a0ed3ded90ec83258ea3dab50cafb6c8e70b88cfbabf09a1a1b0e303d89abe95038b8b90a1029ba9bef346000601a201829ced2af6e2df15c6b6b50ba4f1eb0690fbe9038a87e3019cff9579cacd27968324a18717c0b50ad7bb0688cf03ade330000601a2018f1ea11e0d8306001a01a201bf01010000000d852c91098603b1beb4daa302848becb69501889ecb8a8b3df6d0d6852593fd9a830cb1a9de810b8aa980e909a2d7b3a503d8e380a3038bc7e6b7029bd58095019cdd95a14f8eae8b2afdaec915c9de830ba6cfdd0691f4af038ac4a5019d97a379cacd279c8524a18717c4830ad98d0688cf03aea501d3e76ef941991ea11e0d850c870a8b0983038101e701a5694d372321150f0b07050301130dbd010100000da502101b1d07260a010108050da3020b082607010101101003020407010e050da1020501cb003f0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1543,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 132 0xebb0200050601b70100050601ab0100050601a501000506019301000506018f010005060187020100000e850700051e01ff0207040d1f07116318041811070d09010210050200000df71900050601f50100050601ef0100050601e30100050601cd0100050601c50100050601c10100050601bf020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1543,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xebd0200050601b70100050601ab0100050601a701000506019301000506018f010005060187020100000e850700053f01ff0202020f1014040a0e0b02040302012a070907080114050200000df902050a030401010f0a1037010d33030201010212050df7020300000df73a00050601ef0100050601e30100050601cd0100050601c50100050601c10100050601bf020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block32 (.cons rankEight1155Head1291component_01Block33 (.cons rankEight1155Head1291component_01Block34 (.nil))))
      13 811 0x74101d102180e19181b1d19010d0405030c050ecf020314000530013d08030e2210081502012906010801101011001034010ed50200050601cf020100000ec7020e0901010101011e2307182b020203130101010114051e000d068f010601b601000c8d2b99098614dfa884e0bf09b6faf6c39106f58daca0950392a8fcebdb01f1b297da9d7eb8e1e08339bcdafd8d22be83b1bb0bbfabe5e90aa4ac859108cdae9cad03b6e481db02ef8fb48f0287a2b49d77d5bad349b6a48327f1e8f1148395bb0abecea505d9b3c702ee95ad0191f0db6d99a724b38d24a18715ebbb09f6d50688cf03a7c70187000601b901c11ea1210c8d06001a01b901d301010000010700810ecf02000a8b2b9d098614e695dba4ab09ba89efa7e506f7b1f3e1b90393adfab7f701f281fcd4e17ee2c7b2bf39cfdad19122c9b6b0d70bc392909d0aa7df91e508d09aa1b103b7f585f702f088e0bb0287f9b6e177fd81cf49cec6bf27ff80c51489e4d70ac28a8905dba4d302ef8eb10192a0f76dbdb324bf9124a18715f2d709f9f90688cf03a8d30193000601de01d51ea1210c9106001a01de01ce01020000150d342001250c020f0401030c000000010102190e0d0c1c02020118160e090201011228000a02ef010c972ba3098614f0ba9d8a8d09bee0a4bee306fae8df83af0394f5b6eaa101f2f9d48cc77fa19fee9939ec9a8f9722dac2efc10bc8ebcfeb0aacebe4e308d4bca8f703b9cecca102f1bee2fd0288fbfac778b8ac8949f2fa992892e4831493dbc10ac7a3df05de8ea502f0c3f70192e9a16df3c524d19724a18715fdc109feef0688cf03aaa50186000501b6013cf31ea1210c9707001a01b601c5010100000ebb02000c9f2bab098614fe95ca91e509c4fe96888b06ffb1ee85f70396ffb282d901f4999e81cf7ff4eb93913a9299b79f22f1a8edf90bd0b8a4d30ab3d1fe8b08da94b2ff03bbf0d4d902f3b1bbd5028aa9ffcf019cdd95a14aa3bf9128ad93ab14a0f9f90ace9ba705e1f0bd02f2b5ff0193c9d96ebbdd24e99f24a187168bf90a85b70688cf03acbd01d3e76ef93d9b1ea1210c9f0c870a8b0983038101e701a5694d372321150f0b07050301130eba010201b900150101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1531,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1818 0xe8702000cd32bd3098609e3d8d4b1a30795f49bdfef03a19dc6e5e101faabaabd87018390cd8dd93bcdaed7d723e1cf9b810bf5efdeab0ad590d7a308ff90f4b303c785c7e102ffdafc91029183ab8750000601b101deff9d29af86c314f6ffe50afba4bb05f4b7e502fedbb30197a4e178d1c92685d323fcfb16e9e527000701b101bad902000601b1019f1ea1200cd306001a01b10186010200000e8502000cd52bd5098609e59eca9b85079785adf1d903a1dfc3b3d701fad2f59f810183a5ab909f3bd6e587b123e7a384b70bf7e181bd0ad6e8c5850980c6f6f503c7cdc1d7038097d2a70291aec18155000501d7014ceb90bb29b5cbe514faa7b30afd82ad05f5afb302ff97f50197bcd778d1c9268bd523fcfb16edb328000701d701bb9f02000601d701a91ea1200cd506001901d7010e84010200002b1d180e0a090e011815031107010e00000011010102092501901a0c020a190c26000b01dc01db2bdb098609e9f0abd8ab079ab8e4a79703a3a5b99db901fbc9d5c4ef0183e3c597f13bf38896bf23f89ec0d90bfdb4eaf30adbf08eab0984e8febb03c9a5afb90381cdd4e90292b082ef4b000601dc018fc49529c99bcb15849e9d0b829c8305f8969d0380cdbb019884b978d1c9269ddb23fcfb16f89d27000701dc01bcf102000601dc01c71ea1200cdb06001a01dc01fd010100000304021b180c0306034823040918170118160005039d01130b3a1503010101300a060303030e0f000b038b01e52be5098609f1cdf8e99507a08ebf80a903a5efa8a38701fd8fcbaed10184cb9ba4cf3ca29885812494c1cfe70c86eb9acd0ae4a7b395098bf78b8503cc8d91870383fd83d7029487f0d14b000501ab014dcc9aab29e9f5f51594e4a30b8af1bd05fceca30382fc850198fc8778d1c926bbe523fcfb178aa30d802a0005038501bfcf02000501ab013ff91ea1200ce507001a01ab01f1010100000ddb02000cf92bf9098607abb9f4b2cd03ab8386aea302809bb7829501869ac7be8b3d80b7e28524cd87ee830c99d7fa810af595fce9099a93a49903d1dcd4a30388dbe1b30297b7cc954f000601da01c5c6d72aabaac915b5f0af0b9c9cb1068698af0387d999019aeba378d1c926f7f923fcfb17aeaf0acfa10688cf03ab9930000601da01dd1ea11f0cf906001a01da01da0102000004132217010e0102020202012f0113010104120000001c0102030218180a0e131d1102050b010c2c000c06f5010cff2bff098607aeedaae88b03acc8fc988502819297a8830186d8e1c5dd3d9cdaf19324de83aaa50c9fabe3b70afa9dc68f099eb5abdf03d3b4c285038a91e3f50298b98e8346000501a8014ee9fab12abefaaf15bfe7990ba1b6870688ff9903898edf019bb38578d1c92789ff23fcfb17b9990ad4970688cf03acdf31000501a80140fb1ea11f0cff07001a01a801d3010006048301832c83098607b18fcf8bdf03adccf5b3f10281e1acebf70187829dcae93dafc7d0c724e9aafd910ca38ea9db0afdcda1d309a1a1b0e303d4c4b5f1038b8b90a102998fb9f745000601bf01829ced2acc84f315c6b6b50ba4f1eb068aeeb5038a87e3019be2f178d1c927968323fcfb17c0b50ad7bb0688cf03ade330000601bf018f1ea11f0d8306001a01bf01cf010100000c13040a010e541f02330c0d0c120008049201cd02000d852c85098607b2a0e19dc903ae8ef281e7028288f7cdf1018796fbcdaf3db8fe80a124eefee6c70ca4ffcced0affa58fb509a2d7b3a503d58cafe7038bc7e6b70299bacff1490005019c014f8eae8b2ad2ca9515c9de830ba6cfdd068be683038ac4a5019bfae778d1c9279c8523fcfb17c4830ad98d0688cf03aea5310005019c0141991ea11f0d8507001a019c01cc01020000000d9d2c9d09860285e3f8e5a901898fe3ebf73eaa8abcd925b2ecd7cf0cbbcef2c50b93c3b4cd09b3dfd1bd03dbebe6ef03919ff0bf029dc0d7a94000060196019ffcf328e4d5cf0700090196019b81bb03000601960199ef78d1c927e49d080007019601ece50688cf03b4bd0800090196011d0d9d03001a019601b301000502da010da12ca109860189b99ff1833ebcf79c8d25be94aabb0cbfb1b8e90b96f3909109b6cbd6c103dcfbdadb0392999ceb029e97839d34000601c401b89faf28f180bb07000901c4019ccb9703000601c401c9db78d1c927f0a108000701c401f0890688cf03b5c108000901c4011c0da103001a01c401af010100003b0404030119090f1813030101050d060b0a03191400000010030f0e182a0103012f02050608010202011230000a0197010da32ca309863ec6adcbe725c3e893f10cc1a2dbfb0b98cafdf309b881d98303ddc3d4d10392d5f381029ec29997019bc1938d50c4b0cd28f795f113e5b0fd0aaf81a3059db08502e9f4db019ee1d178d1c927f6a323fcfb15cafd0af1db0688cf03b68301d3e76ef93be71ea11b0da30bfb0a8b0983038101e701a5694d372321150f0b07050301130dad0101018d00270101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1531,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0xec70200050601bd0100050601b70100050601a501000506019f0100050601970100051e019502080300053d0108100c3802010118290810050200000e8f110005060189020100000e850700053601ff0266060529180e1517040f210d00073601f3020204010101161a2b020101190e03041801010101141700051a01db0100051a01d50219161d29031309110a0510010c050200000dd11500051b01cf02181f2c020118180f06050a050dcd020300000db51600050601b1020100000daf02141124061101181b0906010203010e05021900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1531,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block36 (.nil))
      28 2235 0xeef02000c872b87098614c0babfaf9909a8f7d6fe9706eae8eabab3038dd2c7d4dd01eecb91b2eb7cfcd8acf538e79cc2fb228addf4fd0bae9fa6ff0a95868c9708c98c94e703b1d7aedd02edd9b1cd02849ae8eb76a3bba54991f0a927b6beb713f99ed10ab9b4cf05d0f6d102ecdfe7019097dd6ce39524a18723fcfb15e0d109f1df0688cf03a5f5018a000601b201a31ea1210c8706001a01b201ee0100060994018d2b8d098614cad4e2cfd309adc9b8bbbd06ee9ca0eff1038f98bdbebf01efc1f1d8d97dbaf2b4c73983bfd289229bd9b19f0bb3f390b50a9a8dd5bd08cdae9cad03b3af9cbf02ef8fb48f02859caad976deaad749b6a48327ca8e9d148395bb0abecea505d3ddbb02ee95ad0190dfbf6d99a724b38d23fcfb15ebbb09f6d50688cf03a7c70185000601b601c11ea1210c8d06001a01b601e50101000001070081000c912b91098614d1bbcfbacf09b0d5a48f8106f0bec593c503909cb6daab01f091879ccd7de4aeb9d33996acb1bd22a781848b0bb7d5d6d90a9dbdb18108d09aa1b103b4bf90ab02f088e0bb0285f2d6cd7785caa349cec6bf27d798e11489e4d70ac28a8905d5ccd702ef8eb101918fab6dbdb324bf9123fcfb15f2d709f9f90688cf03a8d30190000601dd01d51ea1210c9106001a01dd01df01010000090a0301010c150f0c031a0631190e000000010c020c0d12110d77190a11100625000c01e301972b97098614dbd5f2db8909b5a785cca706f3f1fbc9830391e2acc48d01f187e7c2bb7ea2c8c1a539b2cfc0cb22b7fcc0ad0bbda9c08f0aa2c4faa708d4bca8f703b696fe8d02f1bee2fd0286f498bb50000501e30149f2fa9927eae8c71493dbc10ac7a3df05d8b3c102f0c3f70191d78d6df3c524d19723fcfb15fdc109feef0688cf03aaa531000501e3013cf31ea1210c9707001a01e301d7010100000401011009182b020318110401010107050b1700060ab4010f070201030d250a21111f0518010e0f000b0aa2019f2b9f098614e9a3ccb18109bbbedcf3af06f8b6c490ab0393ea9efbe501f2a692caa37ef5c0cbbd39d8a8ffb322cecbe6850bc4eeccd70aa9a4b1af08da94b2ff03b8b6e5e502f3b1bbd50288a0f0a350000601b601a3bf912884fdcf14a0f9f90ace9ba705dc91f902f2b5ff0192b6e56ebbdd24e99f23fcfb168bf90a85b70688cf03acbd30000601b6019b1ea1210c9f06001a01b601cb01000504a001c702000ca32ba3098614f08ab99bfd09becac8c6f306fad8e8b3ff0394ee9897d101f2f5a88e977f9efcd0c939eb95dee722d9f3b8f10bc8d192fb0aacd48cf308dd80b88303b9c6d9d102f4aae8810288f79c9754000601b601bbe1cd2892889314a7c9950ad1d78b05de819502f3af830192e6d16edfe924f5a323fcfb1693950a88db0688cf03adc930000601b601af1ea1210ca306001a01b601c6010200000ebb02000cab2bab098614fdd892f1f509c4e29fedfb06ff9db0fba70396f68acfa901f493d395ff7ff1f4dae13a90ef9dcf22f0c2dec90bd0969fc30ab3b3c3fb08e2d8c28b03bbe6c1a902f69dc0d9028aa3f3ff5a000501b4014aeca6c528ac9d9b14b4e7cd0ad8ced305e1dfcd02f5a18b0193c6a96fa881258dab23fcfb16a1cd0a8fa30688cf03afe131000601b401d71ea1210cab06001a01b401ba01000602eb01af2baf09861584beffdcf109c7ee8bc1bf0781bfd59efb0397fa83eb9501f4e2e8d9f301809bb0dfed3aa3dbfd8322fbeab1b50bd3f8e5e70ab6e39fbf08e5c4c78f03bcf6b59502f796ed85028afa9ff351000601b70184c98128b9a7df14bbb6e90adc8ab705e3cee902f69a8f0193f6956fcc8d2599af23fcfb16a8e90a92c70688cf03b0ed30000501b7013deb1ea1210caf07001a01b701b501000505fd01a302000cbd2bbd0986159ca6fcd3a309d2d7c4a5ed0789b7d49be1039bc7ec8ccf01f6f7f487c90181acc2f1d73ae5d8caf923a3b593af0be191dbe50ac2ca9fed08efbed8dd03c0ee8acf02fabfc89f028da8b9c955000601b401d9c1d328e78ccd14d2cc8b0ae89bd505ea948b02f9c1dd01959dcf70cab725c3bd23fcfb16c28b0a9e850688cf03b4d730000601b401b11ea1210cbd06001a01b401a201000505f7010cc12bc1098615a38de9be9f09d5e3aff9b1078bd9f8bfb5039ccbe5a8bb01f7c789cbbd0181d5fef6e33af8c5aaad23aedce69b0be4f4a2890ac5f9fbb108f2aadde103c1fdfebb02fbb8f4cb028dfee5bd52000501ae014bf1e48f28f4979114d99ba70aebd7b905ec83a702fabae10195cdbb78d1c925cfc123fcfb16c9a728000701ae01b5e302000601ae01c51ea1210cc106001a01ae019d01010000000cc72bc7098609dab591b6d7078f8daef4f3039e91db929d01f8bde9f1ab01829498feb53b94e8b9bb23bfd8a2bd0beac88bbf0acb81c4d708f6cce5a703c3d5ec9d02fceef78d028f80a7ab52000601e4019697e92987e6f714e392910af0f18f05eeea9102fbf0a70196959d78d1c925e1c723fcfb16d49127000801e401b501000601e401e31ea1200cc706001a01e40195010100001b0202021a010608160c11020101031827040518000518016c0705180a0a042b0102021817011401010101011415000a02e6010cc92bc9098609dbfb87a0b907909ec186dd039ed3d7e09301f8e5b4d3a50182a8f780fb3b9e9ee99523c5ac8bf30becb9aed10accd9b2b908f882e7e903c49de69302fdabcda3028fabbda54c000601b101a2a987298eac9914e6b9df0af2cf8105efe1df02fcace90196ad9378d1c925e7c923fcfb16d7df27000701b101b7fb02000501b1013eed1ea1200cc907001a01b10193010100000e8f02000ccd2bcd098609df86f2f3fd0792c0e5aab1039fd7d0fbff01f9b4ca97990182d2b386873bb18bc8c923d0d3dedf0bf09bf4f50ad0898dfd08faeeeced03c5add9ff02fea4f9cf029081e999019bc1938d4cbacbc3299bb6dd14ed88fb0af68ae505f1d0fb02fda5ed0196dcff78d1c925f3cd23fcfb16defb0d80970688cf03b98701d3e76ef93f811ea1200ccd0bfb0a8b0983038101e701a5694d372321150f0b07050301130e8e010201b400330101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1531,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 233 0xec90200050601bd0100050601b70100050601a501000506019f0100050601970100051e0195020f11161a0f1c0203180d1407010501021200052a010e91020005060189020100000e870700053401ff0215171c0a1b040402012b0505030f0101101300051601f3020c080701061214342a06090d01020e1100052001dd0100052001d50229030418181213060518071107020707010112050200000dd11b00052301cf0227080808091414081402010130031002030112050dcd020300000db51e00050601b1020100000daf02710601040408081808101503300702101005021b00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block38 (.cons rankEight1155Head1291component_01Block37 (.cons rankEight1155Head1291component_01Block39 (.nil))))
      14 140 0x76501e90100055f01e3023011061519290a0e0a010a050ee10203120005560133111407010101012b040a0708010e000856010b0403060905041806270201390609011011001a54010ef10200050601e70100050601e1020100000ed902020202031613181f0a2303160115000616010ecd02070203160b01260f023c0c0402020e050214001b0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1523,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2554 0xeaf02000cbd2bb50986158e8e98abdb09cc9ddcc2b50784da888ec90399b4c9c0e701f5d2dfa6f10180d68194af3abeaf89a1238be985c70bd9a381ed0abbc5ccb508efbed8dd03bec1eee702fabfc89f028bf4a8f156000601b401d9c1d328cbe79514d2cc8b0ae89bd505e6a18302f9c1dd0194b9e770cab725c3bd23e4f316c28b0a9e852a0005129c01d701000601b401b11ea1210cbd06001a01b401ae01000604a301c12bb909861594f0bedbb709cfa7bfb5990786faea9ebd039ab7eabcb301f6a1bff1850180ffa1bb9b3ad18f9af523978990930bdd8385b10abef3879908f2aadde103bfd182b302fbb8f4cb028cca9b8551000501b4014bf1e48f28d8e8f914d99ba70aebd7b905e88eff02fabae10194e9b37880f125cfc123e4f316c9a70d80972b000512b601e301000601b401c51ea1210cc106001a01b401a90100050ea4010cc72bbf0986159f83f8a38109d3f693e1af078aabfdb6ab039bfcdbf5e501f797d0e0a30181bd91f5bd3aed9fb5b323a7f9a0850be2d38ad70ac3f79faf08f6cce5a703c1a7dfe502fceef78d028dcb86a352000601bb019697e928ecabcf14e392910af0f18f05eaf3f902fbf0a70195b0e57880f125e1c723e4f316d49127000801bb01b501000601bb01e31ea1210cc706001a01bb01a101000902e9019f02000cc92bc1098615a2b58bbaef09d5bb859ae1078bbcaebea5039cbeacb3cb01f7bf8185ad0181d1e288f33af6cfbe9d23adc9a5ab0be4c38cb90ac5cdfce108f882e7e903c1efa9cb02fdabcda3028df5ffad55000601ae01a2a98728f2ecc114e6b9df0af2cf8105ebeaf702fcace90195c8cb7880f125e7c923e4f316d7df27000701ae01b7fb02000501ae013eed1ea1210cc907001a01ae019e01000602e301cd2bc5098609d8c4e88dc5078ddd90ce99039dc1cdaf9701f88de1cfc10181fb82afdf3b89afcff123b8e9aff70be8a38ffd0ac8fbb7c508faeeeced03c2febd9702fea4f9cf028ecbf1c14b000601b501bacbc328ffeea514ed88fb0af68ae505edd8f302fda5ed0195f8977880f125f3cd23e4f316defb27000701b501b98702000601b501811ea1200ccd06001a01b5019901000902e3019302000cd32bcb098609dd93bcb9db07918ea3e687039f86bee8c901f983f2bedf0182b8f2ea813ba5bfeaaf23c9d9bfe90bedf395a30acdffcfdb08ff90f4b303c4d59ac902ffdafc91028fccdcdf4f000601ae01deff9d2993b0fb14f6ffe50afba4bb05f0bded02fedbb30196bfc97880f12685d323e4f316e9e527000701ae01bad902000601ae019f1ea1200cd306001a01ae019201020000000cd52bcd098609ded8adf38d07929ed4ee81039fc88fa6af01f9aba2e3e90182cdc2fdb73baeeff39923cfa9c58f0befe397850acfd6ad8d0980c6f6f503c59ce4af038097d2a7028ff7d5e952000501b5014ceb90bb2999f1ed14faa7b30afd82ad05f1b4eb02ff97f50196d7af7880f1268bd523e4f316edb328000701b501bb9f02000601b501a91ea1200cd506001a01b5018f010103000601b5010e8902000cdb2bd3098609e3a7829fa30795cfe885ef03a18d80dfe101faa1b3d38701838bb3b7d93bcb808dd723e099d5810bf5b39cab0ad4dac5a30984e8febb03c6f3c1e10381cdd4e90290f8c18750000601b5018fc49529adb4c315849e9d0b829c8305f499e50380cdbb01979ee17880f1269ddb23e4f316f89d27000701b501bcf102000601b501c71ea1200cdb06001901b5010e8802000902e001fd02000ce52bdd098609eaffb9be9d079ba1ddadd103a3d59394df01fbe6a58cb90183f2c498e73bf9f0b9e923fca9efbf0bfee3a5950add8c989d098bf78b8503c9d9b2df0383fd83d70292cf9eb94f000501ab014dcc9aab29cdf8fd1594e4a30b8af1bd05f8ecdb0382fc85019895df7880f126bbe523e4f3178aa30d802a000502da01bfcf02000501ab013ff91ea1200ce507001a01ab01fc010200000de502000cf92bf1098607a6c5c7fd9503a8e5b7fedb01fef087ff9d0185c0e5db833cd7d1928d24b4caa4bb0c91c3b6e90aedefbe91099a93a49903cfa594db0388dbe1b30295fcd99d4f000601af01c5c6d72a8f81f115b5f0af0b9c9cb1068292c70387d999019a83db7880f126f7f923e4f317aeaf0acfa10688cf03ab9930000601af01dd1ea11f0cf906001a01af01e401020000010700810ddf02000cff2bf7098607a9f6db958303aaaaa9b88d01ffe698eebb0185fed695a53cf3e1accb24c5bab4ad0c9793bc8f0af2f3d6a7099eb5abdf03d0fbf28d038a91e3f50296fdc4bb53000501e0014ee9fab12aa2c4c715bfe7990ba1b6870684f7c103898edf019acb8d7880f12789ff23e4f317b9990ad4970688cf03acdf31000501e00140fb1ea11f0cff07001a01e001de010200001a010402121b1e1401020c0d18160201100000001c0304010b07061805130a062500070101011818140201021a08000b049e01832bfb098607ac97bda4f703abadcab3d90280b4f9b8cf0186a7f6bc913d86c1be9f24d0dabef90c9af3bfd30af6a1918b09a1a1b0e303d28b85d9038b8b90a10297d3b6cf45000601a801829ced2aafc6ab15c6b6b50ba4f1eb0686e5bd038a87e3019afad97880f127968323e4f317c0b50ad7bb0688cf03ade330000601a8018f1ea11f0d8306001a01a801d901000601a801852bfd098607ada7eeacf103abef9af1bf0280dca9ddd90186bcc6cfc73d8ff1c78924d6aac49f0c9ce3c1b50af7f7eebd09a2d7b3a503d2d2cfbf038bc7e6b70297feafd9450005019c014f8eae8b2ab6879d15c9de830ba6cfdd0687dcbb038ac4a5019b92bf7880f1279c8523e4f317c4830ad98d0688cf03aea5310005019c0141991ea11f0d8507001a019c01d701000602ea019d2c9509860284b4ed9ad10188b488b8cf3e80b2b1812599eb83e70cb3a3d6cd0b8c88cf9509b3dfd1bd03d9adc58703919ff0bf029c81dcd139000601ce019ffcf328c9b1e707000901ce019b81bb03000601ce01b0877880f127e49d08000701ce01ece50688cf03b4bd08000b01ce019d01001a01ce01bd010100006902040301010102010f091818180b010c181306140000000204020305060d1d751504010d0c1819102e000a02bf010da12c990986028583cde4e50188dda8dfbb3e9392c2d525a58b8eb30cb783da910b8fb689f909b6cbd6c103dabcd8d30392999ceb029cd7cee53a0006019c01b89faf28d5d4b3070009019c019ccb97030006019c01dfd37880f127f0a1080007019c01f0890688cf03b5c108000b019c01a101001a019c01b9010005019c010da32c9b09860285aafe89ef0188f1f8f2f13e9cc2cbbf25aadb93d90cb8f3dbf30b918ce7ab09b881d98303db84a2b90392d5f381029d82c7ef019ad991d550c4b0cd28dbe5d913d892c50aa889db059db08502e882d3019df7b97880f127f6a323e4f315bcc50af1db0688cf03b68301d3e76ef93bbf1ea11d0da30bf30a8b0983038101e701a5694d372321150f0b07050301130db70101019900370101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1523,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xed3020d060501240d090c1a012c040d0c110005019f010ec90200050601c30100050601af0100050601ab0100050601a30100052301a10221022b05010a0d01090803020101111f0c0d12050e9f020300000e9b1e0005060193010005060191020100000e890700050601fd0100050601e70100050601df0100051e01db021b181e020906190c1107030202020301101300052201d90100050601bf020100000dbb020c0c10076d1a033c0307060101020e050200000db902011f00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block41 (.nil))
      20 1563 0xf8f02000bfb2af30986149eb89f98ad0999bcbcdcc306dfbdb5888f0388bee9c9c101ebbfa5dfa77badac93b93888fce5f721d297d6e10b9bb2c7cb0a8497c2c308c0c885db03ac87ebc102eaedacc90280eb8da774df9da948c988f526f589e313e5b0fd0aaf81a305c7cac502e9f4db018ea8c16bf6f123fcfb23e4f315cafd09e7f30688cf03a2d1018a000501b2013be71ea1210bfb07001901b2010f8e02000604a501872aff098614b2df92a7c109a2d9e5b4ef06e69fdbb7eb038bc8ccbca501edabc7bde37ca98d87fd38c19d9af321f3f7f6c50ba6d2d2970a8e9ff2ef08c98c94e703afb5a6a502edd9b1cd0282ece3e375d4adad4991f0a9279c8f8f13f99ed10ab9b4cf05cd94b902ecdfe7018fb7a56ce39524a18723e4f315e0d109f1df0688cf03a5f50185000601b901a31ea1210c8706001a01b901fb010103000701b901f302000c8d2b85098614bcf2cbef8b09a7a8b9e18506e9d0eecfd9038d8dbdf5d701eea1d8ad817ce6fdc29f38ddadb5b12284e886b70baca2d7bd0a93a48b8508cdae9cad03b18c83d702ef8fb48f0283edcf81768ef5af49b6a48327afd1e5148395bb0abecea505cff9b302ee95ad018ffed76d99a724b38d23e4f315ebbb09f6d50688cf03a7c70189000601ba01c11ea1210c8d06001a01ba01f201020000010700810eed02000c912b89098614c3d4f29ee709aab29cd3e906ebf1d0dfcd038e90def1a301eef0b8f7957d909de98b38f08dc78522908891830bb082db810a96d1c5e908d09aa1b103b29b97a302f088e0bb0284c3c1955e000601b301cec6bf27bcd3c91489e4d70ac28a8905d1e7af02ef8eb10190aea36dbdb324bf9123e4f315f2d709f9f90688cf03a8d330000601b301d51ea1210c9106001a01b301ec01000606a901972b8f098614cde8abe6b109af80f0ffff06efa2e3f7bb038fd5d0aad501efe6c9e6b37dce8ea3ad398c9de1c322a0f8a0f50bb5d2e0a70a9bd5ddff08d4bca8f703b3f1f4d502f1bee2fd0285c4acb350000501db0149f2fa9927d0969f1493dbc10ac7a3df05d4cca902f0c3f70190f5d56df3c524d19723e4f315fdc109feef0688cf03aaa531000501db013cf31ea1210c9707001a01db01e3010100001819210a051d100a10020a0000003c040310150d030823030218240804011024000b01e5019f2b97098614dbacf8c5e909b594b6e5c706f3e4a897a30391dc92a1ed01f1848afadb7ea0cef18539b1de84eb22b7b8b68d0bbd92e7af0aa2b0d3c708da94b2ff03b6909bed02f3b1bbd50286f090db50000601e501a3bf9127ea99e714a0f9f90ace9ba705d8a8a102f2b5ff0191d4ed6ebbdd24e99f23e4f3168bf90a85b70688cf03acbd30000601e5019b1ea1210c9f06001a01e501d7010100006809041b0a0e120611030103090f2508030112000000010216030a0a071510031d18020a06030202122e000a04a3010ca32b9b098614e28f9ef5c509b89e99d8ab06f6858aa7970392dfb39db901f1d2ebc4ef7ec9ef97f139c4be96bf22c2d8c0d90bc0f2eaf30aa5de8eab08dd80b88303b79fafb902f4aae8810287c682ef51000601b601bbe1cd27f79bcb14a7c9950ad1d78b05da969d02f3af83019284b96edfe924f5a323e4f31693950a88db0688cf03adc930000601b601af1ea1210ca306001a01b601d1010100000ec702000cab2ba3098614efd3ebd4fd09beb1dfbdf306fac6cec6ff0394e5f594d101f2f0acd9977f9cafe5c939e9feb9e722d998d5f10bc8b2f1fb0aacb983f308e2d8c28b03b9bdd6d102f69dc0d90288f1e7975a000501b3014aeca6c528919f9314b4e7cd0ad8ced305ddf29502f5a18b0192e3d16fa881258dab23e4f316a1cd0a8fa30688cf03afe131000601b301d71ea1210cab06001a01b301c601020000000caf2ba7098614f6b69284d909c1bbc2b0d706fce7b0d6f30395e996909d01f3bf8da3ab7fc5d08cb539fcdecbbb22e4b8e0bd0bcc92f5bf0aafe6bed708e5c4c78f03baccea9d02f796ed850289c7d9ab019ad991d54b84c981289ea0f714bbb6e90adc8ab705dfe09102f69a8f0193939d6fcc8d2599af23e4f316a8e90a92c70688cf03b0ed01d3e76ef93deb1ea1210caf0bf30a8b0983038101e701a5694d372321150f0b07050301130ec1010101b600270101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1523,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xed5021e01161b181104011813070205020804030115000501b8010ec90200050601c30100050601b10100050601ab0100050601a30100052301a102041d1a061d0802010119120610020401010112050e9f020300000e9b1e0005060193010005060191020100000e8b021f0108021e101011040318250406010110050e89020300000dfd2200050601e70100050601df0100051e01db020205220e250406012b03010901070801101300052601d90100050601bf020100000dbb0206041e01150201185f16032b0d01020b010212050200000db902012300430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block43 (.cons rankEight1155Head1291component_01Block42 (.cons rankEight1155Head1291component_01Block44 (.nil))))
      16 133 0xf9102000b7001f5020306061403210d5c38310a050ef31000051701ef021f17300113051112050601020c050eed020314000b5001080a37180f091602040d10070203030f002050010f8f0200050601fd0100050601f30100050601ed0100050601e5020100000ed902020201060d05184817010d04050101011005021b001f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1511,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2640 0xec102000cbd2ba9098614f8e981f0af09c2c780eda106fdcdd5fae5039697d5cf8b01f3db8095ed7fd49ec8b33a83b0e6dd22e8b6f0eb0bcdbcfaf90ab0fecfa108efbed8dd03baffc58b02fabfc89f0289e68fed55000601b601d9c1d328a2ef8114d2cc8b0ae89bd505e0b4b702f9c1dd0193a48b70cab725c3bd23c0e716c28b0a9e852a0005129301d701000601b601b11ea1210cbd06001a01b601c001000501b601bb02000cc12bad098614ffc4bec79b09c5cdd6cef506ffec94ed89039799f29aa701f4a991a9b17ffd95a1ef3a95fe83e122f3cbcf870bd1999aad0ab4a8d8f508f2aadde103bc8dc8a702fbb8f4cb028abbabb154000501b7014bf1e48f28afe3d514d99ba70aebd7b905e2a0c302fabae10193d3a77787ed25cfc123c0e716c9a70d80972b000511ff01e301000601b701c51ea1210cc106001a01b701ba01000501b701b302000cc72bb309861589cdd9c9bd09ca97d7a1b3078399f398bf0398dd9d8b9101f59eab86d70180bac7a8893ab1f1efa72384aadcb10bd6e3c9bb0ab9a7e7b308f6cce5a703bde2cd9102fceef78d028bbb94d755000601b7019697e928c392d314e392910af0f18f05e582d502fbf0a701949a917787ed25e1c723c0e716d49127000801b701b501000601b701e31ea1210cc706001a01b701b201000501b701b102000cc92bb50986158cfbb7f4f309cbdb82929d0784a992d1d103999eabb0df01f5c5b3d0b90180cf82d4e73abb98bde92389f58bbf0bd8d1d9950abafcec9d08f882e7e903bea9cedf02fdabcda3028be5e2b955000601b701a2a98728c9ccfd14e6b9df0af2cf8105e5f8db02fcace90194b1df7787ed25e7c923c0e716d7df27000701b701b7fb02000501b7013eed1ea1210cc907001a01b701b0010200000eab02000ccd2bb909861593d6f4cbdf09cee1d7f3f10786c7d1c3f5039aa0c7fbfb01f693c4e3fd0180f7f9aea33acde5daed239589e9db0bdcadf8c90abea6f5f108faeeeced03bfb7d1fb02fea4f9cf028cbafdfd5b000601ae01bacbc328d6c1d114ed88fb0af68ae505e7e4e702fda5ed0194e0fb7787ed25f3cd23c0e716defb27000701ae01b98702000601ae01811ea1210ccd06001a01ae01aa01000602df01d32bbf098609d3abd8c6af0789f5afefab039be3f2ece501f788dec1a30181b5abb4bd3ae9d9c6b323a5e8f7850be1f8a7d70ac3a684af08ff90f4b303c18cd6e502ffdafc91028dbae7a34b000601b101deff9d28e9f0cf14f6ffe50afba4bb05eac6f902fedbb30195a7e57787ed2685d323c0e716e9e527000701b101bad902000601b1019f1ea1200cd306001a01b101a301000502df01a102000cd52bc1098609d4ef83b799078b84cfa8bd039ca58192b301f7afe78b850181c9e6e19b3af38094f523abb3a6930be3e6b7b10ac4fb89990980c6f6f503c1d3d8b3038097d2a7028de5b5854f000501ae014ceb90bb28f0aaf914faa7b30afd82ad05ebbcff02ff97f50195bfb37787ed268bd523c0e716edb328000701ae01bb9f02000601ae01a91ea1200cd506001a01ae01a001000602df01db2bc7098609d9b98489d7078eb2add3f3039de8ac839d01f8a580e8ab01828798e7b53b8ef480bb23bc92b3bd0be9b0e6bf0ac9fa97d70984e8febb03c3a8dd9d0381cdd4e9028ee59eab4b000601b1018fc4952983d9f715849e9d0b829c8305ee9f910380cdbb0196869d7787ed269ddb23c0e716f89d27000701b101bcf102000601b101c71ea1200cdb06001a01b10199010100000e8d02000ce52bd1098609e189dabde90793fecaf1cd03a0adf3bfa301f9e8abd9950182edc1c78b3bbdb5898523d8869f830bf2d7b5810ad2a3afe9098bf78b8503c68be5a30383fd83d70290baa39555000501ae014dcc9aab29a3fdc91594e4a30b8af1bd05f2edaf0382fc850196fca37787ed26bbe523c0e7178aa32800070ad201bfcf02000501ae013ff91ea1200ce507001901ae010e8c02000502da010cf92be5098609f0ab87a68d079f9785ad8103a5b982b7af01fcef81bae90184ba9386b73c9ab79a99248fedf68f0c85a4d2850ae2f5e08d099a93a49903cbd1f5af0388dbe1b30293e4ace94c000601ab01c5c6d729e4c4ed15b5f0af0b9c9cb105fc89eb0387d9990198e8af7787ed26f7f923c0e717aeaf0acfa10688cf03ab9930000502d40140dd1ea1200cf907001a01ac01f5010005089001ef02000cff2beb098607a2c4e3d8b703a6fcada89901fde49b988f0184f7c58cd13cb6ab85df24a0cd83b90c8aef81930ae7f4eecb099eb5abdf03cda6fa99038a91e3f50294e4968f49000501a9014ee9fab129f7f3eb15bfe7990ba1b68705feebfd03898edf0199af997787ed2789ff23c0e717b9990d8097078cfb03c6dd01f7f30181ed40fb1ea11f0cff3e001a01a801ee01000507f8010d832bef098607a4e3a2cadb03a7fec9f3b501feb2acabd30185a0bbe68d3cc8f8a2e324abe1e1d50c8ecba0c70aeb9ef89f09a1a1b0e303ceb4fdb5038b8b90a10295b9b1d346000601a801829ced2a84e8bf15c6b6b50ba4f1eb0680d889038a87e30199deb57787ed27968323c0e717c0b50ad7bb0688cf03ade330000b01a8018301001a01a801e901000602f801852bf1098607a5f2c283ed03a8bfd8998301fed9b4f5b50185b4f792eb3cd29ef1a524b1ac90e30c90b9b0a10aecf3fd8909a2d7b3a503cefbff83038bc7e6b70295e3ffb545000501d0014f8eae8b2a8ba2e915c9de830ba6cfdd0681ce8f038ac4a50199f6837787ed279c8523c0e717c4830ad98d0688cf03aea531000901d0011f0d8503001a01d001e7010100000202010103302e01010f1c0217010202100000000b070701020217190b07110d28031d01102a000a0581010d9d2c89098603aecd83dcab0282ae9beacd0187aabfabd33dc1ee9fbd24f4a8c68b0ca6e2ecd90b80f0b78109b3dfd1bd03d5d092ab03919ff0bf0299e3a4cd40000601a2019ffcf328a0bc8b07000901a2019b81bb03000601a20191ab77acd727e49d08000701a201ece50688cf03b4bd08000b01a2019d01001a01a201cd01000601a201a12c8d098603afcfa0a7c70282fcacfe910187d3b6858f3dd4bbbcc124ffbda4a70caabf8c8d0b849ac0d509b6cbd6c103d6de95c70392999ceb029ab8c0913f000601a201b89faf28acd2a707000901a2019ccb9703000601a201c0c777d0e327f0a108000701a201f0890688cf03b5c108000b01a201a101001a01a201c901010000000da32c8f098603b090aecd950283a3b5c7f30187e7f1b1ed3ddde28b83258587d3b50cacad9be70b85efc5bf09b881d98303d7a597950392d5f381029ae38df346000501940150c4b0cd28b2ddb50800090194019db0850300050194019cd89577e2e927f6a323c0e715a6f10af1db0688cf03b6831800090194011e0da303001a019401c7010100000dbd02000dad2c9909860188ce9a91c33e8ca393cd25a0fbbefb0cb5d3eaa90b8e98ddd108b2abecc703da889f9b029cb892dd0199bd8fc1518186e328d194fb13c4a4f10a9dd6af05a1a8ab02e597c7019dce9b78bd872894ad23c0e7188c9b0d80970688cf03b8cd01d3e76ef93b831ea11b0dad0be70a8b0983038101e701a5694d372321150f0b07050301130dbc01020197003d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1511,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 136 0xedb0200050601d50100050601c10100050601bd0100050601b50100050601b10100050601ad0100050601a50100050601a301000506019b020100000e8f0700050601f70100050601ef0100050601eb0100050601e90100051c01cf02180705090304147503230f1401020e050200000dcb1700050601c9020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block46 (.nil))
      22 1653 0xbf32adf098621a4fff49af713fcccdfa9e1098a8bce9ecf06d499cab8cb0383aec4dfc501e8b5c2ecc379df8ad19d37ab9c8dd32199f7a1e50b88d2b5f709f3b49ccf08baeffbd303a6bc89c502e8fad3f101fdbdd2c3739c82cd4898c3fd26b480ef13d892c50aa889db05bea4d902e882d3018cbac56baed923e4f323c0e715bcc509e1ab0688cf03a0b9018d000601b801bf1ea1220bf306001a01b801af01000504a1010bfb2ae7098621bbb0e991df148a83d8d7b9099098f9e1f706d8d6c89d930385b2fdf5fd01e9d1e593cb7ab0f8849537d0b6c7db21b0a0de9d0b908af4df09fa88aff708c0c885db03a8d88ffd02eaedacc901fee889cb73e9bec548c988f526cdea9713e5b0fd0aaf81a305c1fcf102e9f4db018d98fd6bf6f123fcfb23c0e715cafd09e7f30688cf03a2d1018c000501b6013be71ea1220bfb07001a01b601a1010100000f8f02000c872af30986149e968edbfd0999acfb86f306dfb284f3ff0388b9d3d7d101ebbc98ce977babdc90c938889e9ee721d1def8f10b9b9fd2fb0a8486ccf308c98c94e703ac8299d102edd9b1cd0280e7dc975a000601b30191f0a926f4c89313f99ed10ab9b4cf05c7c19502ecdfe7018ea6d16ce39524a18723c0e715e0d109f1df0688cf03a5f530000601b301a31ea1210c8706001a01b3018e01000608be018d2af9098614a89fa9de9f099df6fbd9b106e2dfe39fb50389fcfec8bb01ecb1b2abbd7be98e96e338a4928aad21e2be869b0ba0ea82890a8985dbb108cdae9cad03add79ebb02ef8fb48f0281e7c5bd50000601b301b6a4832787f791148395bb0abecea505caa3a702ee95ad018eedbb6d99a724b38d23c0e715ebbb09f6d50688cf03a7c730000601b301c11ea1210c8d06001901b3010f8502000508be010c912afd098614aefae6b58b09a0fdd1bb8506e4fea291d9038aff9b93d701ecffc3bf817c9284f09f38b6dfa7b121edd2e4b70ba4c6a1bd0a8cafe58508d09aa1b103aee5a1d702f088e0bb0282bce18151000601b601cec6bf2794ebe51489e4d70ac28a8905cc8fb302ef8eb1018f9cd76dbdb324bf9123c0e715f2d709f9f90688cf03a8d330000601b601d51ea1210c9106001a01b601ff010100000ef702000c972b83098614b98481b7ad09a5c7d28dc306e8ac80bd8f038cc2c684c101edf4dd9ca77ccfb6f6b938d2d392f721feb1f1e10baa90d0cb0a91aef3c308d4bca8f703b0baa6c102f1bee2fd0283bccaa75a000501b60149f2fa9927a89ae31493dbc10ac7a3df05cef1c502f0c3f7018fe3c16df3c524d19723c0e715fdc109feef0688cf03aaa531000501b6013cf31ea1210c9707001a01b601f601000501b601eb02000c9f2b8b098614c6bafae58509abd4fdd0eb06ece8fea1d7038ec6ff9af901ef90ffc3af7da1a4a9b138f7edccff2294dbae990bb1c98fb30a988386eb08da94b2ff03b2d6acf902f3b1bbd50284e781af54000601b601a3bf9127c2848b14a0f9f90ace9ba705d2c9dd02f2b5ff0190c1f96ebbdd24e99f23c0e7168bf90a85b70688cf03acbd30000601b6019b1ea1210c9f06001a01b601ea01000501b601e502000ca32b8f098614cd96b7bbf109aedbd3b2bf06ef87bd93fb038fc99be69501efdf90d6f37dca9b82ed398abaea83229ff08cb50bb5a5aee70a9bad90bf08dd80b88303b3e4b09502f4aae8810285bc9cf354000601b601bbe1cd27cef8df14a7c9950ad1d78b05d4b5e902f3af830190f1956edfe924f5a323c0e71693950a88db0688cf03adc930000601b601af1ea1210ca306001a01b601e4010200000ed902000cab2b97098614dacdb0e9c909b4e8fef5e706f3c4baf8c30391cdd4fccd01f0fbb2fdfb7e9c88b5e539afd5a48b22b699c8ed0bbcddedcf0aa281a3e708e2d8c28b03b680b6cd02f69dc0d90286e6d3fb5a000501b3014aeca6c527e8e28714b4e7cd0ad8ced305d88e8102f5a18b0191cfcd6fa881258dab23c0e716a1cd0a8fa30688cf03afe131000601b301d71ea1210cab06001a01b301d801020000000caf2b9b098614e1a8edc0b509b7efd4d7bb06f5e2f9eae70392cff1c7e901f1c9c491bf7ec4ff8fa139c2a2c18f22c1aea7890bc0ba8d830aa5abadbb08e5c4c78f03b78eb9e902f796ed850287bbefbf0199bd8fc14b84c98127f5d6db14bbb6e90adc8ab705d9fa8d02f69a8f0191fee96fcc8d2599af23c0e716a8e90a92c70688cf03b0ed01d3e76ef93deb1ea1210caf0be70a8b0983038101e701a5694d372321150f0b07050301130ed3010101b600290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1511,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 134 0xedb0200050601d50100050601c30100050601bd0100050601b50100050601b30100050601ad0100050601a50100050601a301000506019b020100000e8f0700050601f70100050601f10100050601eb0100050601e90100051a01cf020b0c183f071308070a10020e0c050200000dcb1500050601c9020100000dbf02010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block48 (.cons rankEight1155Head1291component_01Block47 (.cons rankEight1155Head1291component_01Block49 (.nil))))
      20 75 0x75201a50100175201f90100050601ed01002c52010fb10200050601a3010005060191010005060187020100000f810700050601f70100050601eb020100000ee702010900270101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1499,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2401 0x3e1c061813050a0b0318130515040e0f00071188010ec502000cc72ba7098614f497baeff909c0b99ae1b706fc87e8fad30395bddea0bd01f3a585ad8b7fb7fcdad539f6c4a99b22e0dc98dd0bcaf4889f0aaed8afb708f6cce5a703ba9dbabd02fceef78d0289aba38b55000601b6019697e92899f9d714e392910af0f18f05df91b102fbf0a7019383bd768ee925e1c7239cdb16d49127000801b601b501000601b601e31ea1210cc706001a01b601c401000501b601c302000cc92ba9098614f7c1e4aef709c1faff89d906fd95f6e4fd0395feaaadf301f3cbe69bc57fcca3a0db39ffe1bdb522e6a0f1d30bcce0a5f10ab0abdbd908f882e7e903bae3f3f302fdabcda30289d5c5c554000601b601a2a98728a0adb914e6b9df0af2cf8105e086bf02fcace901939af3768ee925e7c9239cdb16d7df27000701b601b7fb02000501b6013eed1ea1210cc907001a01b601c201000504a101bd02000ccd2bad098614fe96b7acf309c4fec7da9d06ffb292b9d10396ffc2c8df01f499a7f8b97ff4f0ace73a929be5e922f1aaa3bf0bd0b8e1950ab3d2b49d08faeeeced03bbf0e6df02fea4f9cf028aaa8ab954000601b401bacbc328ad94fd14ed88fb0af68ae505e1f0db02fda5ed0193c9df768ee925f3cd239cdb16defb27000701b401b98702000601b401811ea1210ccd06001a01b401bc010006078301d32bb30986158895b3e9ed09c9c3f4d3830782dcbbf8cf0398c1a6f18101f58dcac3e70180b1e3fef93aadf3a2b72381f8aea10bd5fdba8b0ab8ccb98308ff90f4b303bdc4938102ffdafc91028ba8f1e751000601b701deff9d28c0b0a314f6ffe50afba4bb05e4d08502fedbb301949081768ee92685d3239cdb16e9e527000701b701bad902000601b7019f1ea1210cd306001a01b701b5010100000eb302000cd52bb50986158bbfdda8eb09cb85d8fba50783eac9e2f9039981f2feb701f5b4abb2a10180c68ac4ff3ab790b6d12387bd87970bd7e9d7dd0aba9fe5a50980c6f6f503be8accb7038097d2a7028bd394a15b000501b1014ceb90bb28c6e48514faa7b30afd82ad05e5c59302ff97f50194a7b7768ee9268bd5239cdb16edb328000701b101bb9f02000601b101a91ea1210cd506001a01b101b201000502e601ab02000cdb2bbb098609cfcb85f48b078794f3a1f7039ac3d7a6d901f6a8cdfdcf018182fe97913ad2e7f39f23988b91f90bddaeb0d30abf99ea8b0984e8febb03bfddf8d90381cdd4e9028cd1fbcf4f000601b5018fc49528d9ffab15849e9d0b829c8305e8a4bd0380cdbb0194edd9768ee9269ddb239cdb16f89d27000701b501bcf102000601b501c71ea1200cdb06001a01b501aa01020300060496010e9f02000ce52bc5098609d793fbbdb5078cdbb8b5c9039d86d3e9e701f7eab2a5f10181e8bef5af3b80f9d8a123b3e2cec70be6cbc4ed0ac7bac7b5098bf78b8503c2be97e70383fd83d7028ea5a7f150000501b1014dcc9aab28fa82951594e4a30b8af1bd05ecee830382fc850195e2e7768ee926bbe5239cdb178aa30d80970688cf03bfcf3100050490013ff91ea1200ce507001a01b2019e010200000e8702000cf92bd9098609e6a5e6d0890797e8c2dced03a28cccf08301faedfaf6b50183b3c0b1eb3bdd9da2a523eb91c7e30bf985eda10ad7fc8289099a93a49903c7fed6830388dbe1b30291cc80b555000601af01c5c6d729ba87e915b5f0af0b9c9cb105f6818f0387d9990197cd83768ee926f7f9239cdb17aeaf27000701af01c58b02000701af01dd1ea1200cf906001901af010e860200050489010cff2bdf098609eaeb93c8ef079b92ec9beb03a3ceb198a501fbe29dc1e30183f0b483fd3bf8f4def323fbdfd2c50bfecac6970adcf686ef099eb5abdf03c9d282a5038a91e3f50292cae7e34c000501b0014ee9fab129cda38f15bfe7990ba1b68705f8e0b903898edf019893a5768ee92789ff239cdb17b9990d80970785df03c6dd01f5f70180e940fb1ea1200cff3e001a01af01ff01000906fa01fb02000d832be30986079daf87f0bf03a4cfc9b39101fcafdf9ed70184998190893c8baf87a72486e984b10c82a381bb0ae09cdfb309a1a1b0e303cadef591038b8b90a102939facd749000601ab01829ced27a986b107000901ab0190e2a503000601ab01c291768ee9279683239cdb17c0b50ad7bb0688cf03ade317000b01ab018301001a01ab01fa01000506ee01f902000d852be50986079ebd95dae903a59095c0c701fcd6c08d910184ada7d68f3c94cc9bc1248caddda70c848f9f8d0ae1f08bd509a2d7b3a503cba5aec7038bc7e6b70293c9cf9149000501a8014f8eae8b27af8ba708000901a80191c79303000501a80198d9c7768ee9279c85239cdb17c4830ad98d0688cf03aea518000b01a8018501001a01a801f801020000000d9d2bfd098607abe6bbd6e103ab97a6e1cf0280a7cabac90186a0f69ed73d83aa8df924cee688af0c9aa282e50af5d89eed09b3dfd1bd03d1f2dfcf03919ff0bf0297c4ecc94c000601d6019ffcf327f7c6af07000901d6019b81bb03000501d6019af2cf77acd727e49d09000701d601ece50688cf03b4bd08000901d6011f0d9d03001a01d601dd01010000730221120b1b0104020318050e040112050212000000010201020217011701721903010629020c0a01021430000a0482010da12c81098603ac98befcbb0280f58c97bd0186c9c3aae33d95e4b6ad24d9efba9b0c9dfabe890af8fef7b109b6cbd6c103d2ffd2bb0392999ceb029899b1bd40000601a201b89faf2883d09b07000901a2019ccb9703000601a201a1bb77d0e327f0a108000701a201f0890688cf03b5c108000b01a201a101001a01a201d901010000000da32c83098603acd98b89f102819bed85f70186dde9f0e93d9f81cac724dfb493910c9fe6dbdb0afad2a3d309b881d98303d3c68bf10392d5f3810298c3d3f70198a18dad50c4b0cd2889d59153000901a3019db08503000501a3019bb8f177e2e927f6a309000701a301f1db0688cf03b68308000901a3011e0da303001a01a301d701010000010700810dcd02000dad2c8d09860282ddd1ae990187c3aacf873dcd93afc924fb8bcfdf0ca983eff50b82f380fd09bf8fe5cd03d6a6aaff039585a1ef01f38394a90180a1dd974786f59528a7eddf13b0b79d0a93a38305a1a8ab02e2acbb019cadff768ee92894ad239cdb15919d0af9f50688cf03b8cd01d3e76ef93ac71ea11d0dad0bdb0a8b0983038101e701a5694d372321150f0b07050301130dcc010200000dc1020102030b14090154022109080c050201ba00390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1499,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xee70200050601d50100050601cf0100051f01c7021936040b0206190c0b01060609040e050ec5020300000ec31a00050601bf0100050601b70100050601b50100050601ad01000506019f010005060187020100000e810700050601fb0100050601f90100050601df0100051c01db02050302020212211714052f1002080e050200000dd9020100000dcf02010c1d1f110202020118180c0901010210050dcd020300000dc102013a00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block51 (.nil))
      28 2190 0xfd902000be72ac7098620e1ed95b6bf13d4a7f3a0d908f7e3cbd4d706c6e2d18af302fda1999c9d01e4e0dbf7ab77e9c2b8b536bbccdfbb20d6faecbd0af2a8f9bf09dfb7e2d708b2abecc7039fe7f69d02e68eceed01f9beadab71b3cee547cfdcc925e6c4f713c4a4f10a9dd6af05b39c9102e597c7018a9f9d6ac2b523c0e7239cdb15a6f109d7bf0688cf039d950190000601ea01831ea1220be706001a01ea01d801020000060401010a170c01021378020201180c1405080414000000100301301c05131817010c0802010101102e000a1190010bf32ad30986218394b4acab13e8a5ec9acd0980eea5c6a306cdb7a488ef0380a4e1ece101e6c9a18e8778e3a9dcd936f2fbd8d720f89782810afdb2abab09e9abeca308baeffbd303a38ecee102e8fad3f101fbbbfc8772a6f2c94898c3fd268cfbc313d892c50aa889db05b8dae502e882d3018babe16baed923e4f3239cdb15bcc509e1ab0688cf03a0b9018c000601bb01bf1ea1220bf306001a01bb01c301000504a401b702000bfb2adb09862199aec8faf313f5cf9296c50986f5b6e7ab06d1efdbb2970382a792a2b901e7e4a4c7ef79b4c3f4f13797f0a9bf218ea9e5d90b84e3a1f309eff99dab08c0c885db03a5a8b4b902eaedacc901fce585ef72f3dfe148c988f526a6cacb13e5b0fd0aaf81a305bcaf9d02e9f4db018c89b96bf6f123fcfb239cdb15cafd09e7f30688cf03a2d1018f000501b6013be71ea1220bfb07001a01b601b6010200000fa302000c872ae709861489cd8b90b909908090d8f706d8c4aeb0930385aadaf2fd01e9cce9decb7aaeab999537cf9fa2db21afc5fb9d0b8fecd3df09f9eda6f708c98c94e703a8cf8cfd02edd9b1cd01fee2d4cb5a000601b30191f0a926cd819713f99ed10ab9b4cf05c1edf102ecdfe7018d95fd6ce39524a187239cdb15e0d109f1df0688cf03a5f530000601b301a31ea1210c8706001a01b301a20100060bad018d2aed09861493cc87cdb30994c5bdd1dd06dbeed7ef910386ecbf9b9f01eac18ca9f97aeb9eeba737eaf6dfa921c09485ff0b95b1acd509fee7abdd08cdae9cad03aaa2b99f02ef8fb48f01ffe1bbf950000601b601b6a48326e09cbd148395bb0abecea505c4cd9b02ee95ad018ddc9f6d99a724b38d239cdb15ebbb09f6d50688cf03a7c730000601b601c11ea1210c8d06001a01b60199010100000f9302000c912af10986149aa0dacbaf0997c986a2a106de8af3c3e50387edd7b68b01eb8ece86ed7b93ebf7b337fdb187dd21cb9db7eb0b9989e7f90a828e84a108d09aa1b103abafac8b02f088e0bb0280b680ed5a000601b701cec6bf26ed84811489e4d70ac28a8905c6b7b702ef8eb1018e8b8b6dbdb324bf91239cdb15f2d709f9f90688cf03a8d330000601b701d51ea1210c9106001a01b70192010203000802ea01972af7098614a49fd788a9099c8eb39b8706e1b59d82e30389afbbdead01ec82f0d29b7bd0dfc9c5389988c4ab21dbebc2cd0b9ecec0ef0a8788898708d4bca8f703ad82d8ad02f1bee2fd0281b4e89b50000501b30149f2fa9927809fa71493dbc10ac7a3df05c996e102f0c3f7018ed1ad6df3c524d197239cdb15fdc109feef0688cf03aaa531000501b3013cf31ea1210c9707001901b3010f8902000508c0010c9f2aff098614b1c8fd84a109a295c4bc8f06e5edd4ac8b038bb1ec948501ed9df48c837ca1f9e1dd38bdfd959321f1fea6a50ba5ffb7b70a8dd5ba8f08da94b2ff03af9cbe8502f3b1bbd50282ddf28351000601b701a3bf912799eeaf14a0f9f90ace9ba705cceb9902f2b5ff018faf856ebbdd24e99f239cdb168bf90a85b70688cf03acbd30000601b7019b1ea1210c9f06001a01b701fd01000a01b701a32b83098614b89dd0829d09a5998d8cd306e889f080df038cb384aef101edebb5e8f77ccac6ede938d0b7bdc721fd87d8910ba9d7f2db0a90fc92d308dd80b88303b0a9b0f102f4aae8810283b2b6f750000601b701bbe1cd27a6d5f314a7c9950ad1d78b05ced5b502f3af83018fddf16edfe924f5a3239cdb1693950a88db0688cf03adc930000601b701af1ea1210ca306001a01b701f70101000001070081000cab2b8b098614c5c6f5fe9509aba09eaddb06ecc2a7aa87038eb5b4e4c901ef86b9a2df7d9be1868138f5ac8eaf22939abbe90bb188e9a30a97c9c3db08e2d8c28b03b2c396c902f69dc0d90284dbc0df5b000501b6014aeca6c527c0a4fb14b4e7cd0ad8ced305d2a9ed02f5a18b0190bbc96fa881258dab239cdb16a1cd0a8fa30688cf03afe131000601b601d71ea1210cab06001a01b601eb010100000ee702000caf2b8f098614cc9bc8fc9109aea3e6fe9f06eedec2fedb038fb6ccffb501efd3faffd37dc4ae928d3987e6b6e3229ea3edd50bb4e1a4c70a9af09c9f08e5c4c78f03b3d089b502f796ed850285b085d35a000601b60184c98127cd8cbf14bbb6e90adc8ab705d4948902f69a8f0190eab56fcc8d2599af239cdb16a8e90a92c70688cf03b0ed30000501b6013deb1ea1210caf07001a01b601e6010200000ed302000cbd2b9d098614e3c3ebb58309b8f0a5988d06f6c1a3e7810392fae1ddaf01f1e3a184e97ed2bbfcb739c8b2c49922c584dc8f0bc1d6f4850aa6b7d28d08efbed8dd03b7bd9baf02fabfc89f0287d7f6e95a000601b301d9c1d327f9f6ed14d2cc8b0ae89bd505dac7eb02f9c1dd01928eaf768ee925c3bd239cdb16c28b0a9e850688cf03b4d730000601b301b11ea1210cbd06001a01b301d201020000000cc12ba1098614ea98beb2ff09bbf3ede8d106f8ddbfbbd50393fbf9f89b01f2b0e2e1dd7efb8988c339daececcd22d08e8dfb0bc5afafa90aa9deaad108f2aadde103b8ca8e9b02fbb8f4cb0288acbbdd0198a18dad4bf1e48f2886deb114d99ba70aebd7b905dcb28702fabae10192bd9b768ee925cfc1239cdb16c9a70aa1a90688cf03b5e301d3e76ef93ec51ea1210cc10bdb0a8b0983038101e701a5694d372321150f0b07050301130ecd010101b600350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1499,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 224 0xee90200050601d50100050601cf0100051f01c702181e180b091c18030908020101010e050ec51400053b01c50100050601bf0100050601b70100050601b50100050601ad0100052301a1020f0c01181815031203101c0601140201010112050e9f020300000e89020100000e812400052101fd021001061910120c0f0401010203291c0410050dfb1600054701fb0100050601df0100052001db02781818180b0203010202020110130a03091012050200000dd9020100000dcf020f060403140814044c0d03080806010210050dcd020300000dc302013e00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block53 (.cons rankEight1155Head1291component_01Block52 (.nil)))
      23 84 0xfdb0200051e01c5023c120e1f020718040d05010e0901010110050200000fb91900050601a501000506019b010005060195020100000f8b0700050601ff0100050601f9020100000eed020109002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block50 (.cons rankEight1155Head1291component_01Block45 (.cons rankEight1155Head1291component_01Block40 (.cons rankEight1155Head1291component_01Block35 (.cons rankEight1155Head1291component_01Block31 (.cons rankEight1155Head1291component_01Block24 (.cons rankEight1155Head1291component_01Block23 (.cons rankEight1155Head1291component_01Block22 (.cons rankEight1155Head1291component_01Block21 (.cons rankEight1155Head1291component_01Block27 (.cons rankEight1155Head1291component_01Block26 (.cons rankEight1155Head1291component_01Block25 (.nil)))))))))))))
      27 765 0x5301e08010402030922110d0c00000020020140080f0901200f010c0c010e1f000b01bb01972bad09861581e395dbfb09c6cffe9e950780cbdcc9a90397c5aa8a8701f4c3999fd101808ae8d3cf3a9c98a68122f7a896e70bd2b887cd0ab5b6e89508d4bca8f703bcbcf88702f1bee2fd028ad7e1d1799ca0df49f2fa9928b48af51493dbc10ac7a3df05e2efa302f0c3f70193e3876df3c524d19724bf9115fdc109feef0688cf03aaa50186000501bb013cf31ea1210c970c9109001801bb01b701010004000b03a3019f2bbb0986159a82f1e89509d1d2e2a3db0788d6a5f887039b9bcbb6c901f6ddada0df01819ecec8813adfafacaf239fcfcde90bdfefefa30ac1b9b9db08da94b2ff03c0bde8c902f3b1bbd5028d8bbedf7aa890f14aa3bf9128e2dafb14a0f9f90ace9ba705e9c3ed02f2b5ff01958dc96ebbdd24e99f24d197168bf90a85b70688cf03acbd0186000601ba019b1ea1210c9f06001a01ba01a301010000010700810e9f02000ca32bbf098615a0f9d5a2c109d4e5ecc9ef078afdf1e0eb039ca1f9c3a501f7adfc8ee30181c8ebd6fd3af2c89bf323ab91ddc50be3db9f970ac4f187ef08dd80b88303c1d0ada502f4aae881028de3b4e37ad08cad4abbe1cd28f0848f14a7c9950ad1d78b05ebb7b902f3af830195bea56edfe924f5a324d1971693950a88db0688cf03adc90194000601ea01af1ea1210ca306001a01ea019e01020000170401010c03212a0102010101170218070f021800051801020202030302180a0c02484602180c0a150104011415000a01bb010cab2bc7098615aee79c979909db8c819697078fcd89b2b3039eaed5dcdd01f8cf99eaeb01829da5f4f53b98f9fafb23c295fcfd0bebb1feff0acbe0a49708e2d8c28b03c3f5b6dd02f69dc0d9028f93a0eb019ead98914aeca6c5298ad6b714b4e7cd0ad8ced305ef9ed102f5a18b01969fdd6fa881258dab24d19716a1cd0a8fa30688cf03afe101d3e76ef93dd71ea1210cab0c970a8b0983038101e701a5694d372321150f0b07050301130e93010101b1002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1493,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2320 0xec702000ccd2ba7098614f3b698ddbd09c08cffcdb306fbe7b2f4bf0395aeffef9101f39c99c2d77fb3abec8939f4b6eba722dfbac0b10bcabe95bb0aaea893b308faeeeced03ba8db19102fea4f9cf0289a1d0d755000601b601bacbc32898bed314ed88fb0af68ae505def6d502fda5ed0192fe9175d2a725f3cd238ad516defb27000701b601b98702000601b601811ea1210ccd06001a01b601051399010ebf02000cd32bad098614fdb085f7e309c4d082d9ad06ff9081fda10396f080f38f01f49080c5897ff080a4973a908090b922f08089ef0bd08083a50ab39fd3ad08ff90f4b303bbdff18f02ffdafc91028a9ff78955000601b401deff9d28abd08d14f6ffe50afba4bb05e1d4cb02fedbb30193c48f75d2a72685d3238ad516e9e527000701b401bad902000601b4019f1ea1210cd306001a01b401be01000605f301d52baf09861580d8d580c509c69183ddab07809dc780970397b0abf4b901f4b6cdc5ef0180849cb6f13a9998c7bf22f5c1f7d90bd1eba7f30ab4f293ab0980c6f6f503bca686b9038097d2a7028aca83ef51000501b4014ceb90bb28b280cb14faa7b30afd82ad05e2c99d02ff97f50193dbb975d2a7268bd5238ad516edb328000701b401bb9f02000601b401a91ea1210cd506001a01b401bb01000505ed010cdb2bb50986158ad2c29aeb09cad486e9a50783c69688f90398f1acf8b701f5aab4c8a10180c0f0eeff3ab4e1ecd1238687c1970bd7ad95dd0ab9e9d3a50984e8febb03bdf8c6b70381cdd4e9028bc8aaa152000601d8018fc49528c5928515849e9d0b829c8305e5a7930380cdbb0194a1b775d2a7269ddb238ad516f89d0d8029000504b901bcf102000504b9013fc71ea1210cdb07001a01d901b301010000130406300e01040202111d030c03040401011200000009100306330c173a010f0a26000a09e8010ce52bbf098609d2998bfd9b078989ef97c7039bb383ff8901f6ebb5cc9f0181a5fdccc13ae2dbffef23a1d0e6a90be0c5cce30ac286939b098bf78b8503c0d7b1890383fd83d7028d9aea9f4c000501b2014dcc9aab28e584bb1594e4a30b8af1bd05e9eead0382fc850195968975d2a726bbe5238ad5178aa328000701b201bfcf02000601b2013ff91ea1200ce507001a01b201a7010005048e018f02000cf92bd3098609e1a396a587079491a1b4e303a0b6b28cad01f9edb7d49b0182f09787c53bbed0a6ab23d8e3b0cd0bf2f6baef0ad2bf9387099a93a49903c69586ad0388dbe1b30290bfea9b4f000601af01c5c6d729a4e9a715b5f0af0b9c9cb105f2fce10387d9990196ffad75d2a726f7f9238ad517aeaf27000709ca01c58b02000609ca0140dd1ea1200cf907001a01ae018e010005048d010cff2bd9098609e5e699b1810797b9f0bdc503a1f7b390ab01fae19ed6cd0183acebbfd33bda99cbbd23e9a8fa8b0bf8b8a8d90ad7b6d381099eb5abdf03c7e7c6ab038a91e3f50291be90cd4c000501ae014ee9fab12788f08b08000901ae018f98c903000601ae01c5ab75d2a72789ff238ad517b9990ad4970688cf03acdf17000a01ae010cff02001a01ae0187010006048601832bdd098609e8e89bb8fd0799d4fac3b103a2f88992ff01fbaeb8d8990183d5a3e5873beccab9c923f4acd5df0bfc8ef1f50adadbd2fd09a1a1b0e303c8f3f0ff038b8b90a1029292aa994b000601b101829ced2794f3df07000901b10190e2a503000501b10197f3ff75d2a7279683238ad517c0b50ad7bb0688cf03ade318000b01b1018301001a01b10183010100000e8102000d852bdf098609eaa99cbcfb079ae2bfc6a703a3b8b494a901fbd585d8ff0183e9bff7e13bf5e2f0cf23f9eec3c90bfdfa96c30adcae92fb09a2d7b3a503c9ba86a9038bc7e6b70292bcb6ff0197d38ca34f8eae8b279af5c962000901a70191c79303000501a701988ba975d48f279c85238ad517c4830ad98d0688cf03aea518000901a701200d8503001901a7010e8002000507e3010d9d2bf7098607a884fbe9af03a9bcb8a4a101ffa4a1e2c70185dc91d8993ce488859724bc84e9c10c9481cdeb0af08c92e309b3dfd1bd03d08486a103919ff0bf01f0dff6d97ec6f6894a000501a701e38bc103000901a7019b81bb03000601a701a3a177acd727e49d08000701a701ece50688cf03b4bd08000b01a7019d01001a01a701e501010000000da12bfb098607aaa085ef9b03aabd8ea6f501fff1bbe493018684c9fdcd3cf6b8f3a324c788c5950c97d897870af3b192df09b6cbd6c103d190b0f50392999ceb01f1a8de8d7eed98fd50000501cd01ef8f9503000901cd019ccb9703000601cd01d1f577d0e327f0a108000701cd01f0890688cf03b5c108000901cd011f0da103001a01cd01e1010100001b04052a110d0b040303010101390f011000000002070326241404281a01030101010e28000a04f0010da32bfd098603aafdb9a89f02809888e4f9018698e690a73cffd1aaa924cccab2ff0c99c3bbd50af583d2dd09b881d98303d1d6c69f0392d5f38101f1cd91e77f80aab746e2c1bb27f590ff13a6c0b30a8e89ad059db08502e0f6f5019ae99f77e2e927f6a3238ad51586b30af1db0688cf03b68301d3e76ef93aa91ea11e0da30181001a01a201df010100000dd502000dad2c87098603adbf90aef10281d989e8f70186fdf2ede93dadcbbdc724e893d8910ca2dbf2db0afda092d3350006019601d4b5b0f1040006019601adcbb38b040009019601c6b3c50db188db070005019601d399d3019bddf10186d4ef5b81a12894ad188c9b140007019601d3a702000601960142e122ff1d0dad07001a019601d4010005019601c902000db92c9309860187f79bde853de4de87eb25899eeb8d0caddfceaf0b878f92c7230006019001d7dab0ed040006019001aee7b59f040009019001ddaef1030009019001d6bdc7019ce9ed0187cdf35b81a128b8b918a1ef140007019001d6cb0200070190019d22ff1b0db906001a019001c8010200000dc702000dbb2c9509863dedf6bef1258ee0d8f70cafcaf2fd0b88e1d2c508a5c5d5f503d8a0c69702e1ecc7a701af81b5cd60c0c1ff32c6aee119e198e30de4d2c906b7c09103d783c5019d81970187e2895b81a128bebb18a5bd0d809707829103d79101f4f90180a743a722ff1a0dbb0bd50a8b0983038101e701a5694d372321150f0b07050301130dc60102019300350101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1493,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block57 (.nil))
      32 2412 0x100601312b031a0e1c0401020c0d00070694010fcf02000bf32acd098620f29ed4b58513de92b2d38308fc9fd19a8d06ca8690f18102fedff0b3af01e5d3909ee978a5b9a2b736d6ebbe9920e7a6f28f0af7e2a68509e4a7d48d08baeffbd303a1b7f1af02e8fad3f101fabb90e971ecaac74898c3fd25f9b8ed13d892c50aa889db05b5f5eb02e882d3018ae4af6baed923e4f3238ad515bcc509e1ab0688cf03a0b90190000601bc01bf1ea1220bf306001a01bc01ce01000501bc01c102000bfb2ad509862188adb8efbd13ebb4eef68b0982a3d5aa8506cebca4fcd90380e19cb8d701e6edc4a28178f6a9ed9f36fbcd9ab120fdaea9b70aff8fb8bd09eaf1d48508c0c885db03a3d0c6d702eaedacc901fbe3c4815a000501bc0148c988f52692fae513e5b0fd0aaf81a305b9c8b302e9f4db018bc1d76bf6f123fcfb238ad515cafd09e7f30688cf03a2d131000501bc013be71ea1220bfb07001a01bc01c0010200000fad02000c872ae1098621a9c3cfc79113ffa8c9aad7098ba9dbc1f906d58dc38e9d0383e39ec0d301e8d592a6e579efd2ddbb37b2dfe4d5219eb9bcb30b8a93949109f4e0d3f908c98c94e703a6f5c6d302edd9b1cd01fde090e560000601b30191f0a926b99dd913f99ed10ab9b4cf05bf849f02ecdfe7018ccdd36ce39524a187238ad515e0d109f1df0688cf03a5f530000601b301a31ea1220c8706001a01b301ac01020000000c8d2ae709861489a2b6c4fd098fecdecdf306d8b69296ff0385a49fc4d101e9c8f9a9977aaca795c937cea989e721aeff85f10b8fd581fb09f9d893f308cdae9cad03a8c886d102ef8fb48f01fedeb79757000601e301b6a48326ccaf93148395bb0abecea505c1e29502ee95ad018d93d16d99a724b38d238ad515ebbb09f6d50688cf03a7c730000601e301c11ea1210c8d06001a01e301a3010100001a030202010218182d0c1a0a0101190110000000180902010c170d18161a13050a0902020101122c000b0d8d01912aeb0986148ff3d4d6c10992eee0d5ef06dad19c9ceb0386a4f5c7a501ea9693aae37ad4dfbafd37e0d9f7f321ba82e1c50b93abcb9709fcfd93ef08d09aa1b103a9d4b1a502f088e0bb01ffb2d0e350000601b301cec6bf26d9908f1489e4d70ac28a8905c3cbb902ef8eb1018dc2a56dbdb324bf91238ad515f2d709f9f90688cf03a8d330000601b301d51ea1210c9106001a01b3019d01000601b301972af109861499edc1f0e70997b1e3e1e906ddf9eba5cd0387e5f6cba301eb89faad957b91b3f38b37fca39d8521cac8ab830b98edb9810a81f4d3e908d4bca8f703aba6f1a302f1bee2fd0280b0f79550000501b30149f2fa9926eca1c91493dbc10ac7a3df05c6a9af02f0c3f7018e88a36df3c524d197238ad515fdc109feef0688cf03aaa531000501b3013cf31ea1210c9707001a01b3019301000601b3019f2af9098614a78ffe93ef099db5e7f1e106e2afffb1a50389e7a2d0cb01eca4aeb0ad7be2a4bdf338a184f99d21e0cfe2ab0ba09acbb90a88bed3e108da94b2ff03adbfc6cb02f3b1bbd50281d9aaad50000601b301a3bf912785e3c114a0f9f90ace9ba705c9fbf713000501b3018ee5cb6ebbdd24e99f238ad5168bf90a85b70688cf03acbd18000601b3019b1ea1210c9f06001a01b3018701000601b301a32afd098614ade19ca5b309a0b7e9f9dd06e4cb89b791038ae7f8d39f01ecf1c8b1f97c8adce3a738b3b5e7a921ebd3bdff0ba3f194d50a8be3d3dd08dd80b88303aecbf19f02f4aae8810282adc3f950000601b301bbe1cd2792c4bd14a7c9950ad1d78b05cbe59b13000601b301949f6edfe924f5a3238ad51693950a88db0688cf03adc917000601b301af1ea1210ca306001901b3010f8102000601b301ab2b85098614bb83d8c8bb09a6bbee89d506e9819dc2e9038ce9a4d8c701ee8bfcb5917cdbcdae8f38d897c3c12281daf5a70bab9ea78d0a92add3d508e2d8c28b03b0e4c6c702f69dc0d90283d5f79150000501b3014aeca6c527ac86b514b4e7cd0ad8ced305cfb7e302e0f6f5018ff1c76fa881258dab238ad516a1cd0a8fa30688cf03afe131000601b301d71ea1210cab06001a01b301f501000601b301af2b89098614c1d4f6d9ff09a9bdf091d106eb9ca7c8d5038de9fadb9b01eed996b6dd7d8485d3c338eac8b1cd228cded0fb0baef4f0a90a95d2d3d108e5c4c78f03b1f0f19b02f796ed850284aa90dd50000601b30184c98127b8e7b114bbb6e90adc8ab705d1a18702f69a8f0190a09b75d2a72599af238ad516a8e90a92c70688cf03b0ed30000501b3013deb1ea1210caf07001a01b301ef010005068e010cbd2b97098614d8f1a097ad09b484f7adc306f2fb8add8f0391aca7e4c101f0e7b1bca77e91cad6b939aaf3b2f722b3abd1e10bbbe3f0cb0aa19493c308efbed8dd03b5dc86c102fabfc89f0286d0eaa751000601ba01d9c1d327e5bae314d2cc8b0ae89bd505d7d1c502f9c1dd0191c3c175d2a725c3bd238ad516c28b0a9e850688cf03b4d730000601ba01b11ea1210cbd06001a01ba01db010103000701ba01d702000cc12b9b098614dfc2bea8f109b786f9b5bf06f59694e2fb0392acfde79501f1b4cbbdf37eba82fbed39bda4a18322beafadb50bbfbab9e70aa4b993bf08f2aadde103b6e8b19502fbb8f4cb0287a583f354000501ba014bf1e48f27f29bdf14d99ba70aebd7b905d9bae902fabae10191f29575d2a725cfc1238ad516c9a70aa1a90688cf03b5e331000601ba01c51ea1210cc106001a01ba01d601020000010700810ecf02000cc72ba1098614e9bcabc39709bbc9fcc1b906f8bee3ebdd0393edfeeb9301f2a8b2c0a57ef6d7b3fb39d8edc69522cef4f6f30bc4fca7d10aa9b0d3b908f6cce5a703b8baf19302fceef78d0288a3aaa55e000601e7019697e92885ad9914e392910af0f18f05dc98df02fbf0a70192b89375d2a725e1c7238ad516d49127000801e701b501000601e701e31ea1210cc706001a01e701ce010200000c07042724130b12130203020d04040210000000140b0102010704231b120201010101181812010202021630000a01ba010cc92ba3098614ece4facbf909bd8afdc5b706f9cca8eed30394aea9ecbd01f2ceffc18b7f8af3c6d539e285fd9b22d4b6e4dd0bc6e7cc9f0aab8393b708f882e7e903b98186bd02fdabcda30288cdb78b0197d38ca34ca2a987288bddd714e6b9df0af2cf8105dd8db102fcace90192cfbd75d2a725e7c9238ad516d7df0d80970688cf03b7fb01d3e76ef93eed1ea1210cc90bd50a8b0983038101e701a5694d372321150f0b07050301130ecb010101b000370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1493,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xedd0200050601d70100050601cf0100051c01cd020738110202032c090505020403010e1100053201c70100050601bf0100050601bd0100050601b50100052001a90202010401013018090602300105150201010112050200000e911b0005060189010005060185020100000e830700050601e70100050601e30100051c01e10212090a150f1302010102013003160e050200000dd71700050601c9020100000dc702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1493,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xedf0200055401d9020904022611021d040502140418190e050ed71400051b01d1021113032518301601010803050106010110050ecf020300000ecd02130501201118110201340902060301010102123000053001c90100050601c10100050601bd0100050601b50100051e01a90240200b0805290718170a04040e00093c010e91020005060189010005060185020100000e830700050601e70100050601e30100051e01e10203080f0207181404470109080202030110050200000dd71900050601cb020100000dc902010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block58 (.cons rankEight1155Head1291component_01Block59 (.nil)))
      27 472 0xffb0200050601e50100052201d1020508020101072a018409031617030c0c0110050fcf020300000fc31d00050601af0100050601a50100051a019f0202070a2618111520020b0d010c050200000f95150005060189020100000f830700050601f7020100000ef1020109002701010c02f9010bdb2ab5098620aff2a785dd13b6aafde9eb08ea93c4eaa506bce3d4cdf902f8dbeca3b701e283f495a176b2e7c1ff35e8c6a9d120a590cc970ae1daeedd09d0c9d4a508a9e7ddbb039aedf1b702e3a2c9e901f6c1f7a17086d98f4786f59525acf38513b0b79d0a93a38305aafe9302e2acbb0188ccb769d691239cdb238ad515919d09cdd30688cf0399f1018c000501b8013ac71ea1220bdb07001a01b801f901000501b8010be72ac1098620d188bdddb113ca9ed89eb708f399cb829906c3b4f2dfbd02fbddeeabb301e3ebc29a8577ac90b29b369fd8f3f520c69bdf930aecdecab109dab8d49908b2abecc7039e92f1b302e68eceed01f8bec48570f9c1eb47cfdcc925d395f913c4a4f10a9dd6af05b0b9ff02e597c70189d8b36ac2b523c0e7238ad515a6f109d7bf0688cf039d9501d3e76ef93b831ea1220be70bd50a8b0983038101e701a5694d372321150f0b07050301130fe3010101b5000b0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block61 (.cons rankEight1155Head1291component_01Block60 (.nil)))
      27 113 0xffb0200050601e50100051f01d102110404150402182e0108112808010e050fcf020300000fc31a00050601af0100050601a50100051c019f0216012717010a30110502090d02010e050200000f95170005060189020100000f830700050601f7020100000ef102010900330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1489,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2318 0xecd02000ccd2ba3098614eca0d9d39909bcebfa9a9706f9b5c8c6b30394a3fe88dd01f2c8e59eeb7f87d3c0f539e0c8eefb22d3c5a8fd0bc6c1e2ff0aaae1a89708faeeeced03b8f5e2dd02fea4f9cf0288c6d4eb55000601ba01bacbc3288adab714ed88fb0af68ae505dcfad102fda5ed0192cbdd75a9fb25f3cd22fed116defb27000701ba01b98702000601ba01811ea1210ccd06001a01ba01cc01020000010700810ec502000cd32ba9098614f69792818709c1adb6ddc906fcdd8680ad0395e4bcf4c301f3bca4c5f57fc49392ab39fc88d9e522e4859ca30bcc81dee10aafd78fc908ff90f4b303bac7dac302ffdafc910289c4cff55e000601b301deff9d289de5a914f6ffe50afba4bb05dfd7cf02fedbb3019391c375a9fb2685d322fed116e9e527000701b301bad902000601b3019f1ea1210cd306001a01b301c401000602ea01d52bab098614f9becfbb8109c2edf5c9af06fdea9abeab0396a4d1ede501f3e2e4a8a37fd8a8adbd3a859dfdb322e9c598850bcdecb2d70ab1a987af0980c6f6f503bb8dd7e5038097d2a70289eecea350000501b7014ceb90bb28a493cf14faa7b30afd82ad05e0cbf902ff97f50193a8e575a9fb268bd522fed116edb30d802a000505c401bb9f02000505c4013fa91ea1210cd507001a01b701c101000502e501bb02000cdb2bb109861583b587e8ef09c7afb28ce1078191d7f8a50397e590d9cb01f4d6a3cfad018094e7fef33aa0dde89d22fa858bab0bd3acaeb90ab69eeee10984e8febb03bcdfcfcb0381cdd4e9028aecc9ad55000601ae018fc49528b79ec115849e9d0b829c8305e3a8f70380cdbb0193eecb75a9fb269ddb22fed116f89d27000701ae01bcf102000601ae01c71ea1210cdb06001a01ae01ba01000602df01e52bbb098609cef1eca7df0786d3beae9b039aa5f9b7f501f696e2bb930180f9d286cd3acec89aa32395c4f6950bdcc1d2870abeb8c5df098bf78b8503bfbdc1f50383fd83d7028cbec1934b000501b1014dcc9aab28d785ff1594e4a30b8af1bd05e7eec90382fc850194e2f575a9fb26bbe522fed1178aa328000701b101bfcf02000501b1013ff91ea1200ce507001a01b101ad010100000e9502000cf92bcf098609ddf6e0dddb0791d78b9a87039fa7caf4c901f997e092df0182c3a696813baa9cfeaf23ccc4cbe90beeec99a30aceebf3db099a93a49903c4f9a6c90388dbe1b3028fe2b0df55000601ae01c5c6d72996d4fb15b5f0af0b9c9cb105f0f9ed0387d9990196cbc975a9fb26f7f922fed117aeaf270007089c01c58b020005089c0140dd1ea1200cf907001a01ae019401000504aa010cff2bd5098609e2b89da18d0794fec8d48103a0e889e0af01fa8b9fb9e90182ffe5e7b73bc5dce99923dd84bf8f0bf4ac95850ad3e1db8d099eb5abdf03c6cb9eaf038a91e3f50290e0abe94c000501cb014ee9fab126fbbd8f08000901cb018f98c903000601cb0191af75a9fb2789ff22fed117b9990ad4970688cf03acdf17000a01cb010cff02001a01cb018d0101000014030318300908020101031806110117010112180007089d010e8902000d832bd9098609e5b99af8d9079798f1cffd03a1e8b3d2f301fad89efec50183a8909ddb3bd887b0b523e884b6d30bf881bcf10ad785cad909a1a1b0e303c7d798f3038b8b90a10291b4a8c550000601b101829ced2787bcd307000901b10190e2a503000601b101bff375c28927968322fed117c0b50ad7bb0688cf03ade317000b01b1018301001a01b10188010200000e8702000d852bdb098609e6f9d9e4bf0798a6868dfb03a2a8c8cc9501fafedee0f30183bca5b8ed3be19cd48323edc4b2b50bf9ec90e70ad8d7c2bf09a2d7b3a503c89d9695038bc7e6b70291dea6f301979f8bc74f8eae8b278dbcb562000901a70191c79303000501a70197d79575d48f279c8522fed117c4830ad98d0688cf03aea518000901a701200d8503001901a7010e8601020000000d9d2bf3098607a5c3fbf5e303a8aac3fbad01feccdbfd9b0185aea3fec53ccf9bffab24afc3ffcd0c8febffef0aecaee08709b3dfd1bd03cee4f5ad03919ff0bf01f0dff6d97e9bc2f551000501a701d5b9cd03000901a7019b81bb03000501a70199eead77acd727e49d09000701a701ece50688cf03b4bd08000b01a7019d01001a01a701eb01000601a701a12bf7098607a7dea4f1df03a9aaededf101ff99dbc1f70185d6ceb4e93ce1c6c6c724bac3f7910c93c1a7db0aefd2cfd309b6cbd6c103cff0eff10392999ceb01f1a8de8d7ec1d8d946ca9eff27e1b991139ff1970a8acdc9059ccb9702dffdf1019a9cf177d0e327f0a122fed114ff970af0890688cf03b5c101d3e76ef93a951ea11f0da10186001a01a401e7010006048701a32bf9098607a8ebb9afdd03a9eb82e79301ffc09ba4a50185eae3cffb3ceadbea9524c083f2f30c95abfbd10af1a4c7b931000601a101d0b6ed9304000601a101acc9b1a504000901a101aac78f0da2bdd107000501a101cf9cb9019ab4930185f0815b81a127f6a317fa9514000701a101d0c902000601a101af22f31e0da306001a01a101e5010100000ddb02000dad2c83098603acabebc5bd028180da908b0186cfcdd7d53d98c69c9b24dbc3dddd0c9ec19f9f0af9be9eb735000601c201d394dfbd04000601c201adcbb38b04000901c201bdd28103000901c201d1f9b7019ba8bd0186d4ef5b81a12894ad188c9b14000701c201d3a702000501c20142e122f31d0dad07001a01c201da01020000110a141f05120a0a05370e040c00000017010a02450a020101380902030201011026000a02b1010db92c8f09860282e7d8de9f0187c8ccfac13dcfc5f1ef24fcc3c4a90ca9c196e30b83a9ed9b260007019201b8cf89030006019201aee7b59f040009019201d4c5bd03000a0192019c9b019cb4890187cdf35b81a128b8b918a1ef130007019201d6cb0200060192019d22f31c0db906001a019201cd0100050192010dbb2c9109860187dce295d33dd8db95bd258283c08b0cababead90b84fbe58108a2d9d0f103d6feccab02e0f39afb01af81b5cd609fb5f332b583ed19d8ae870ddff5b506b5a5dd03d5e281019ccbab0187e2895b81a128bebb18a5bd0d809706ffdd03d79101f4a57ffb43a722f31b0dbb0bd10a8b0983038101e701a5694d372321150f0b07050301130dcb0101018f00350101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1489,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block63 (.nil))
      35 2720 0x108102000bdb2ab1098620a4e59cdeb913afd6aaebef08e78ffc99e106bac7b8f9a502f7dad488cb01e1b6b2b8ad768a9ab5f335d68c819d209a879aab0ade82b3b909cda2fbe108a9e7ddbb0399e0fecb02e3a2c9e901f5edb2ad6fe0a2c34786f59525a08bc113b0b79d0a93a38305a993f702e2acbb01889dcb69d691239cdb22fed115919d09cdd30688cf0399f10190000501d3013ac71ea1220bdb07001901d3011080010200007305093f0a050404250c0b03010403031017000714b2010feb02000be72abd098620c5f083a1fd13c3c39bc7cb08f092f5a0c506c196b3ed9902fadbd1e09701e39db186c1778399d8df368d8bd6f120bb8780f70ae982aafd09d78ecac508b2abecc7039d84ee9702e68eceed01f7e9a8c170d2e3ef47cfdcc925c6a1a513c4a4f10a9dd6af05aecdf302e597c70189a9976ac2b523c0e722fed115a6f109d7bf0688cf039d950190000601b801831ea1220be706001a01b801ea01000505e8010bf32ac9098620e6fae9e5c113d7b08ca3a708f995eea7a906c7e5aee18d02fddccfb7e301e584afd4d577fc98fbcb36c48bacc520dc86e7c30af482a2c109e0fa99a908baeffbd303a0a8dde302e8fad3f101f9e59ed571c5a59b4898c3fd25ecb78913d892c50aa889db05b487ef02e882d3018ab4e36baed923e4f322fed115bcc509e1ab0688cf03a0b9018c000601bd01bf1ea1220bf306001a01bd01d501000901bd010bfb2ad1098620fd8283bd9913e4ce828b8f08ff97e9d6c106cc9a80d98502ffdda39ceb01e69eaede8d78ccede89336e8e0bafd20f286d6cb0afbacf29909e7c1f8c108c0c885db03a2c0d2eb02eaedacc901fb8d988d57000501bd0148c988f52685f0a113e5b0fd0aaf81a305b7d99702e9f4db018b91eb6bf6f123fcfb22fed115cafd09e7f30688cf03a2d131000501bd013be71ea1220bfb07001a01bd01c701010300060ea001000c872add0986219e8cea80dd13f8baf2e6eb09889ae2dda506d2e8fbccf90382dea0f4b701e885adaca179c5ed8aff379fe090d1219386bd970b86ace9dd09f1adc7a508c98c94e703a5e4c2b702edd9b1cd01fd898ea158000601b60191f0a926ac868513f99ed10ab9b4cf05bd939302ecdfe7018c9db76ce39524a18722fed115e0d109f1df0688cf03a5f530000601b601a31ea1220c8706001a01b601b301000502e901ab02000c8d2ae309861482b1ab94d9098cdc9fa0d706d690b986f303849edfe09d01e8f8ecd3ab7a82acdcb537bb9ffbbb21a3c6b0bd0b8bece5bf09f6a3aed708cdae9cad03a7b6ba9d02ef8fb48f01fe8789ab54000601b301b6a48326bf90f7148395bb0abecea505bff09113000501b3018ce39d6d99a724b38d22fed115ebbb09f6d50688cf03a7c718000601b301c11ea1210c8d06001a01b301aa01020000000c912ae70986148980a688cd098fdd9cf8a306d8aae282ef03859f89d2e101e9c5ec98877aaad792d937cdcac2d721aec6a8810b8fc28dab09f9c79ea308d09aa1b103a8c2b4e102f088e0bb01fedb868757000601b601cec6bf26cbedc31489e4d70ac28a8905c1d8e513000601b60191e16dbdb324bf9122fed115f2d709f9f90688cf03a8d317000601b601d51ea1210c9106001a01b601a3010100000f9b02000c972aed09861492f6deb6bb09949ed9bbd506dbd29fbce90386dfc8bec701eab9abbf917ae796e48f37e98aadc121bf869ba70b9582898d09febd85d508d4bca8f703aa94acc702f1bee2fd01ffd981915a000501b60149f2fa9926def8b51493dbc10ac7a3df05c4b5e314000501b6018dd7c76df3c524d19722fed115fdc109feef0688cf03aaa518000501b6013cf31ea1210c9707001a01b6019a01000501b6018f02000c9f2af5098614a094d49ea3099aa0d4eaed06e086f1b4e10388e09ca3cf01ebd3aac8c97bb7ebd0d7388ddfbbf921d5868aaf0b9cacd8e50a8584e4ed08da94b2ff03acaca1cf02f3b1bbd5028180fac954000601b601a3bf9126f8b1cd14a0f9f90ace9ba705c8878b13000601b601b4cf6ebbdd24e99f22fed1168bf90a85b70688cf03acbd17000601b6019b1ea1210c9f06001a01b6018e010200000f8902000ca32af9098614a6e3cf9297099da1d2c2b906e2a19ab0dd0389e0c6969301eca0aa8da57be09686fb38a08a839521e08681f30ba08280d10a88a8d4b908dd80b88303adb89c9302f4aae8810281d4f7a55a000601b601bbe1cd27858e9914a7c9950ad1d78b05c9efdf02dffdf1018ee3936edfe924f5a322fed11693950a88db0688cf03adc930000601b601af1ea1210ca306001901b6010f8802000501b601fd02000cab2b81098614b481c4f9ff09a3a3cdf1d106e6d5eca8d5038be199fb9b01edbaa996dd7cb0eaf3c338c4df91cd21f685f0fb0ba7acd0a90a8ef0b3d108e2d8c28b03afd0919b02f69dc0d90282fcf0dd54000501b6014aeca6c5279ec7b114b4e7cd0ad8ced305cdc18702f5a18b018fc09b75a9fb258dab22fed116a1cd0a8fa30688cf03afe131000601b601d71ea1210cab06001a01b601fc01000501b601f702000caf2b85098614bad0bfedf309a6a4cbc99d06e8f095a4d1038ce1c3eddf01ee87a8dbb97cd995a9e738d789d8e9228185e8bf0bab81f8950a9294a39d08e5c4c78f03b0dc8bdf02f796ed850283d0edb954000601b60184c98127aba3fd14bbb6e90adc8ab705cfa9db02f69a8f018feedf75a9fb2599af22fed116a8e90a92c70688cf03b0ed30000501b6013deb1ea1210caf07001a01b601f601000501b601e302000cbd2b93098614d1e4ee83c909b0e883bbe706f0cca4d6c30390a2d6becd01f094e78bfb7de6a9e7e539979ed28b22a7c5caed0bb7ecc3cf0a9dd1e9e708efbed8dd03b4c5f8cd02fabfc89f0285f6e1fb54000601b601d9c1d327d7e88714d2cc8b0ae89bd505d5d88102f9c1dd019191cd75a9fb25c3bd22fed116c28b0a9e850688cf03b4d730000601b601b11ea1210cbd06001a01b601e2010200000edd02000cc12b97098614d8b3e8f7bd09b3e98193b306f2e6cdd2bf0391a380b19101f0e1e6d0d77e8ed49e8939a9c999a722b2c5c2b10bbbc1ebbb0aa0f5d9b308f2aadde103b5d1f39102fbb8f4cb0286caded75a000501ba014bf1e48f27e4c4d314d99ba70aebd7b905d7c0d502fabae10191c09175a9fb25cfc122fed116c9a70aa1a90688cf03b5e331000601ba01c51ea1210cc106001a01ba01dc01020000010700810ed502000cc72b9d098614e2aaa1a5ab09b8aabdd6e506f68e8b8cb90392e3bf9cf701f1d5a5f7e17ecb93efbf39c589849122c385b5d70bc181e79d0aa5ebc0e508f6cce5a703b7a3eaf702fceef78d0287c8d9e15e000601dd019697e927f7cfc514e392910af0f18f05da9dd302fbf0a7019285f775a9fb25e1c722fed116d49127000801dd01b501000601dd01e31ea1210cc706001a01dd01d4010200000301032f12610c1218180d0a01120005120126050a151601012b05020a0507010e0f000a01ba010cc92b9f098614e5d1dedfa509b9eafcc2cb06f79b9fcab70393a3d4969901f1fbe5da8f7edfa98ad139ce9ea7df22c8c5b1b90bc2ecbb930aa7bdb8cb08f882e7e903b7e9e89902fdabcda30287f2d88f01979f8bc74ca2a98727fdfdeb14e6b9df0af2cf8105db91fd02fcace901929d9975a9fb25e7c922fed116d7df0d80970688cf03b7fb01d3e76ef93eed1ea1210cc90bd10a8b0983038101e701a5694d372321150f0b07050301130ed1010101b0003d0101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1489,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 207 0xee30200050601df0100053501d702010101161a14130202021b11041c0e050ed51400053101d3020a11010414172e0e0d15030c010c0e050200000ecf1700051b01c7020f0c2b1705190e031b050a050ec51000053701c30100050601bb0100050601af01000506019701000506018f020100000e8b02712704240f020302010d1b0909100e050e89020300000e892000050601ed0100050601e90100050601e70100050601db020100000dcf0203040b190c1807110c0c18070608030110050200000dcd02012100430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1489,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xee50200050601df0100053f01d7020105041b180e21010b0d11040217010210050ed51600053d01d3021104040307111501022904021918090403010202030116050200000ecf1f00051f01c70209090314321102040730140301010e050ec51400053501c30100050601bd0100050601af01000506019701000506018f020100000e8b0220170b02122901181b0d08010c050e89020300000e891e00050601ed0100050601e90100050601e70100050601dd020100000dcf021c0f09301302010119170102070308010101010114050200000dcd02012500430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block64 (.cons rankEight1155Head1291component_01Block65 (.nil)))
      29 300 0x108d0201000010830800052101ed020805050101161a1818122a020305010210050feb020300000fd71c00050601c90100050601b50100050601ab0100050601a501000506019d01000506018f020100000f890700050601fd020100000ef7020109002c01010a01c301108d02000bd52aab098620949fe9bcd713a5dff2be8108e2cebfd6af06b79ffbbfab02f69a959ce501e0c2f391a375cddae4bd35bacc96b32089c7a7850ad8c2b7d709c8ad94af08a5c5d5f503988f86e502e1ecc7a701f4efb7a36fa781ed46e2c1bb258d80cf13a6c0b30a8e89ad05a6b6f902e0f6f50187d7e5699fff238ad522fed11586b309c8dd0688cf03989f01d3e76ef93aa91ea1220bd50bd10a8b0983038101e701a5694d372321150f0b0705030113108c010201b900090101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block67 (.cons rankEight1155Head1291component_01Block66 (.nil)))
      29 143 0x108f0201000010830800051f01ed02030316240e0828110a0b020701010e050feb1400051f01d70100053a01cb02040201120422105c191b0d2101020e050fc91400051b01b7020e0e0e0a162f02082207060a0302030110050fb5020300000fad1c00050601a701000506019d010005060191020100000f8b0700050601ff020100000ef902010900370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1487,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2363 0x13042d1019040404102315020c000000030201012e0b101101030101310c0603010101011425000a0bd5010ccd2ba1098614e8d5fa8e8709bb9bb7c0c906f89cd3afad0393debd95c301f29f8b8cf57ef1e7abab39d6d1f0e522cdcadda30bc4c3c9e10aa8fdf2c908faeeeced03b8a9fbc302fea4f9cf02889996f551000601b301bacbc32883e8a914ed88fb0af68ae505dbfccf02fda5ed0192b2c37595e525f3cd22f8cf16defb27000701b301b98702000601b301811ea1210ccd06001a01b301cf0100050fc5010cd32ba7098614f2cad885d909bfdc90dfd706fbc3c881f303959edaf59d01f392b6c6ab7fae9cc9b539f28cfebb22de87e5bd0bca82ccbf0aadf2edd708ff90f4b303b9fbcf9d02ffdafc91028996fcab51000601cc01deff9d2896eff714f6ffe50afba4bb05ded99102fedbb30192f89d7595e52685d322f8cf16e9e50d80290005078f01bad9020005078f013f9f1ea1210cd307001a01cc01c701010000070101010513300a0e1816020c0d13000808d7010ec502000cd52ba9098614f5f1ccd89f09c19caebfb106fcd0c49db50395dee4eabb01f3b8efd9bd7fc2aea8e339fba0d8ad22e3c6e89b0bcbecf8890aafc4c1b10980c6f6f503bac1c0bb038097d2a70289c0f3bd55000501b3014ceb90bb289d9d9114faa7b30afd82ad05dfcda702ff97f501938fbb7595e5268bd522f8cf16edb328000701b301bb9f02000601b301a91ea1210cd506001a01b301c401000602e401db2baf098614ffe6aacff109c5dd87debf06fff7b8effb03979f82ca9501f4ac9b92f37ffee3c6ed3a96dbe68322f483f0b50bd1abfae70ab4b9bcbf0984e8febb03bc9394950381cdd4e9028abed8f350000601b1018fc49528b0a4df15849e9d0b829c8305e2a9e90380cdbb0193d5957595e5269ddb22f8cf16f89d27000701b101bcf102000601b101c71ea1210cdb06001a01b101bd01000502df01b102000ce52bb9098609cd9e9cbd810785b8a5f9c50399dfb494ab01f5ecb8f2cd0180e3bca3d33ac4bea7bd238fbefe8b0bdabfd4d90abcd1df81098bf78b8503bef0caab0383fd83d7028c90accd4f000501ae014dcc9aab28d086e11594e4a30b8af1bd05e6eed70382fc850194c9ab7595e526bbe522f8cf178aa328000701ae01bfcf02000501ae013ff91ea1200ce507001a01ae01b001000502df010cf92bcd098609dca0c5fa850790ba808cd9039ee097a8d701f8ecf4b2810182aceddd9f3ba083aab123c6b599b70bece788bd0acd82a485099a93a49903c4abb6d70388dbe1b3028fb3d4814c000601b101c5c6d7298fcae515b5f0af0b9c9cb105eff8b30387d9990196b1d77595e526f7f922f8cf17aeaf270007079001c58b02000507900140dd1ea1200cf907001a01b10197010100000e9102000cff2bd3098609e0e19f99930793e0f4df9f03a0a0b588b101f9e09febb70182e9a2fba93bbbbeb88723d6f2a1d10bf2a68b9b0ad1f79f93099eb5abdf03c5fd8ab1038a91e3f50290b1b9b755000501ae014ee9fab126f4e3d108000901ae018f98c903000501ae0196f7b1759dfd2789ff22f8cf17b9990ad4970688cf03acdf18000a01ae010cff02001a01ae019001000605df01832bd7098609e3e1dad8c70795faed96a303a1a0c8f2ed01faad9291db018391c6ba853bcde5ebeb23e1f0a78d0bf5fae2af0ad59ac6c709a1a1b0e303c788eced038b8b90a1029185a7db4b000601e001829ced2780e18d07000901e00190e2a503000601e001a5ed75c28927968322f8cf17c0b50ad7bb0688cf03ade317000b01e0018301001a01e0018b010100000f04051818180e01040401180a090202010f04040101160000001a05030205130b0d2f01300b0c020e2e000a08f8010d852bd9098609e5a1f8b8a1079787e9b1e503a1e0d2e88b01fad3cba4ed0183a5d899b33bd6f9c5dd23e7afa9eb0bf7e58df90ad6ec9aa109a2d7b3a503c7cede8b038bc7e6b70291af9eed0197858b994f8eae8b2786dfeb59000901aa0191c79303000501aa0197bd8b75d48f279c8522f8cf17c4830ad98d0688cf03aea518000901aa01200d8503001901aa010e89020005059301ef02000d9d2bf1098607a4a3bbfbfd03a7e1c9e6f301fea0f98ac5018597ad91db3cc4e5fcb524a9a3cad30c8de198f10aeac086d909b3dfd1bd03ce95acf303919ff0bf01f0dff6d97e85e9ab46be8de127ced0d3139cc9c90a88efd7059b81bb02dfc1af0199d3f377acd727e49d22f8cf14fbc90aece50688cf03b4bd01d3e76ef93a8b1ea11f0d9d018a001a01a701ee010005058401eb02000da12bf5098607a6bdb4b38103a8e1ddd1af01feedebb0e90185bfd0d0b73cd78db09924b4a1d08f0c91b5f0850aede3ae8d09b6cbd6c103cfa18faf3f000601a401c6c586cb04000901a401a2b1db0d9e9a8507000601a401878d019a82af0185dbeb5b81a127f0a117f6c713000801a4018301000601a401a522ed1e0da106001a01a401ea01000504f2010da32bf7098607a7cab0cec303a9a1e7c6cd01ff94a4c3fb0185d3e2afe53ce0a18a8b24b9e0d2ed0c93a09bcf0aefb581e7320006019e01cfe780cd040006019e01acc9b1a5040009019e01a699d10da099cf070005019e01cecce7019a99cd0185f0815b81a127f6a317fa95140007019e01d0c9020006019e01af22ed1e0da306001a019e01e701010000000dad2c81098603abe29990e30280d4c2a3d50186b8bb8ccb3d8e83cbc524d59be0c30c9cb3f5c10af7cda4a9320006019b01d2c4b6e3040006019b01adcbb38b040009019b01b9a19f030009019b01d1a9a9019b8de30186d4ef5b81a12894ad188c9b140007019b01d3a7020005019b0142e122ed1d0dad07001a019b01dd010100000dd102000db92c8d09860282bb9996c10187b1a5c8df3dc4f9e6f124f695f0f70ca7b1fafd0b81b79ac52f0006019501d5e7de97040006019501aee7b59f040009019501d090e3030009019501d4cbc5019c99970187cdf35b81a128b8b918a1ef140007019501d6cb0200060195019d22ed1c0db906001a019501d0010200000dcf02000dbb2c8f09860187c5b7a88d3dce8dc0e324fbd4f3d50ca99ca6c70b8388ee9f08a1a3ceaf03d6adcfb502e0b6c4e501af81b5cd608eefed32acaeb319d3f8d90dddc6eb06b498c303d5919f019cb0b50187e2895b81a128bebb18a5bd0d809706fec303d79101f3fb7fe543a722ed1b0dbb0bcf0a8b0983038101e701a5694d372321150f0b07050301130dce0102019800330101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1487,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block69 (.nil))
      25 1986 0xc8d2ae1098613fef8e5bcc7098b93ffca8906d4fdccbeed0383dbffee8301e8d0e6a8b579edafbfeb37b1dbb4a5219dea85e30b89f8d7a109f4c8fc8908cdae9cad03a6edd48302ef8fb48f01fddbb2b552000601b301b6a48326b8c1e9148395bb0abecea505bef78f13000601b301cb836d99a724b38d22f8cf15ebbb09f6d50688cf03a7c717000601b301c11ea1210c8d06001a01b301ad010006039601912ae509861485c6cee1d3098e94bb89bd06d797c4f5f10384dc93d8bf01e99dd8ced97a95d2fec737c482e88921a8e88b9f0b8dcdaeb509f7eca3bd08d09aa1b103a7f9b6bf02f088e0bb01feafa0d950000601e301cec6bf26c59c9d1489e4d70ac28a8905c0dfbb13000501e3018cf9bf6dbdb324bf9122f8cf15f2d709f9f90688cf03a8d318000601e301d51ea1210c9106001a01e301a7010100001016282704031a0a0b030903010204020116000706a601200403082f23351402010a0b000501010709980100000c972aeb0986148fbbacd9a50992d594a8cb06dabeb9c8b703869cb1b89901ea9184888f7ad2889cd137dfbdf5df21b9a593b90b938cb19309fce19ecb08d4bca8f703a9cb8a9902f1bee2fd01ffad868f53000501b30149f2fa9926d8a3eb1493dbc10ac7a3df05c3bbfd14000501b3018dbf996df3c524d19722f8cf15fdc109feef0688cf03aaa518000501b3013cf31ea1210c9707001a01b3019d0100060390019f2af30986149cd6ffa3bd0998d68ba7b306def2aab6bf03889cd98d9101ebaae8d4d77ba2cf9a8938848cdda721cfa19eb10b9ab5dfbb0a83a7edb308da94b2ff03abe2cf9102f3b1bbd50280d4e2d750000601dd01a3bf9126f1d8d314a0f9f90ace9ba705c78cd513000601dd019c916ebbdd24e99f22f8cf168bf90a85b70688cf03acbd17000601dd019b1ea1210c9f06001a01dd0191010100001d19141c040f1d1802070d030c0000001303022f0118080704051818150201011026000b039c01a32af7098614a3a4e8c8c9099bd6c6e6e706e18ca2edc303899cecf7cd01ebf7dafafb7bcaf2d8e53896b4918b21da9fa3ed0b9e8ab6cf0a86cb94e708dd80b88303aceeb1cd02f4aae8810281a8d0fb50000601b301bbe1cd26feb38714a7c9950ad1d78b05c8f58102dfc1af018ecacd6edfe924f5a322f8cf1693950a88db0688cf03adc930000601b301af1ea1210ca306001901b3010f8b020006039c01ab2aff098614b0c0bb92e109a1d7bde5cf06e5c093dbcb038b9d94ccc501ed91bfc7c37c9bb9d69d38bb82f8d321f09baee50ba5b3e4f70a8d91e3cf08e2d8c28b03af85f6c502f69dc0d90282d0adc350000501e9014aeca6c52797e7ef14b4e7cd0ad8ced305ccc5d902f5a18b018fa7c57595e5258dab22f8cf16a1cd0a8fa30688cf03afe131000601e901d71ea1210cab06001a01e901ff01010000170207240f0f110401010118130507050a16000704d301280102030218182a03020118160111030103010114000c04d301af2b83098614b78ea4b7ed09a4d7f9a58306e7da8c92cf038c9da8b78101eddeb1ede77cc3dd94f938cdaaacb721fb99b4a10ba988bc8b0a90b58b8308e5c4c78f03b091d98102f796ed850283a49be750000601b30184c98127a4c2a314bbb6e90adc8ab705ceae8502f69a8f018fd6817595e52599af22f8cf16a8e90a92c70688cf03b0ed30000501b3013deb1ea1210caf07001a01b301f901010000000cbd2b91098614ce9ed4f9d709af99c9c2f906efb4f1d39d038fddedebd301efebc1f3e57dd0d9b0bb398db4a1d522a1d2c7b30bb5f0ed910a9bf0d4f908efbed8dd03b3faf1d302fabfc89f0285c9dde557000601b701d9c1d327d0fed914d2cc8b0ae89bd505d4db9f02f9c1dd0190f8d37595e525c3bd22f8cf16c28b0a9e850688cf03b4d730000601b701b11ea1210cbd06001a01b701e50101000001070081000cc12b95098614d4ecbe9ee309b29a8582ad06f1ceea8aa10390de81d68f01f0b8b49a897df8fcef97399fdbd5b922acd0ccef0bb9c5c4a50a9f93fcad08f2aadde103b586d48f02fbb8f4cb02869dcc895b000501e9014bf1e48f27ddd98d14d99ba70aebd7b905d6c3cb02fabae10191a78f7595e525cfc122f8cf16c9a70aa1a90688cf03b5e331000601e901c51ea1210cc106001a01e901df010100001a2e02091e02030101010118140103070f0101011400000009070304180118090a1502010202012b050c0b021432000a0384010cc72b9b098614dee19c96b509b6dadea1bb06f4f5dedce703929e9fb5e901f1abdfd3bf7eb5b28da139bb96e38f22bd8dd5890bbf84c7830aa488f7bb08f6cce5a703b6d8a7e902fceef78d02879bb1bf51000601ca019697e927f0e0db14e392910af0f18f05d9a08d02fbf0a70191ece97595e525e1c722f8cf16d49127000801ca01b501000601ca01e31ea1210cc706001a01ca01d7010100001f05230d21270c0b060709040c12000701bb010ed502000cc92b9d098614e28890e8fb09b89afc819506f682daf8a90392dea9ab8701f1d298e6d17ec9c3eccf39c4aabd8122c2ccd7e70bc0eef2cd0aa5dacb9508f882e7e903b79e998702fdabcda30287c5a8d10197858b994ca2a98727f78df514e6b9df0af2cf8105da94a302fcace9019284877595e525e7c922f8cf16d7df0d80970688cf03b7fb01d3e76ef93eed1ea1210cc90bcf0a8b0983038101e701a5694d372321150f0b07050301130ed4010201b4002d0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1487,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xee70200050601e10100054b01d9021c151929020718060b0b090603010101101300052d01d7020d080501184602220701041704010e050ed51400053501d1023c0639020706050d14090b090c050200000ec91500052101c702040d010302194403190801080419010210050ec5020300000ebf1c00050601b101000506019901000506019301000506018d020100000e8b02220101141c06120f06022e0807070201010212050200000def2100050601eb0100050601e90100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1487,2,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block71 (.nil))
      29 169 0x10990201000010910209361816020b030a1105010e0b010e0502000010870205071106015a250a05030a051085020300000ff13300050601db0100050601cd0100050601b90100050601af0100050601a90100051e019f020f04130130140201012319010404031100071e0193020100000f8d02170a0e13060c1701171918050606070110050200000f81020100000efb0212172b0902011824010a01010c05023500370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1487,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xee70200056801e302200c0c1103111c020202013018010e050ee11400052f01d9020605180215173b0a0706030a02040e1100053301d7020502070e041512095c15073512020e050ed51400053701d10204020202010102020104743c0b18520c030112050200000ec91b00051d01c7022d1b3011050204010c0205010c050ec5020300000ebf1800050601b301000506019901000506019301000506018d020100000e8b02090433180d0b150e0b0101090706010210050200000df11f00050601eb0100050601e90100050601df0100050601d3020100000dd102010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block73 (.nil))
      29 206 0x109b020100001093020a10081878070f0f2507010b02020e050200001087020201012f01114f1e0b04020108101703040a070214051085020300000ff13d00050601db0100050601cd0100050601b90100050601b10100050601a90100052d01a102321a240104040101310609020401020110050f9f020c040a362810180207100a050400000f93020100000f8d022907180b0d18150101011602080d03090701070114050200000f81020100000efb02080304021702291f0f0915030907060101011205026600370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block68 (.cons rankEight1155Head1291component_01Block62 (.cons rankEight1155Head1291component_01Block56 (.cons rankEight1155Head1291component_01Block55 (.cons rankEight1155Head1291component_01Block54 (.nil))))))
      28 103 0xfdb0200051e01c70204060107271910060101092809040b0110050200000fb91900050601a501000506019b010005060195020100000f8b0700050601ff0100050601f9020100000eef021b021b0d231601210805021203050e050eed02031c00370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1483,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2510 0xcc92b99098614daf4f4fca709b4fafafea906f3d1d1d48d0391d3d3d4e301f0fefeffd57e9df9b0cb39b0c2e7c522b6dba4c30bbcf3e1c10aa294f0a908f882e7e903b686fae302fdabcda30286eac9d552000601e901a2a98727e9ae8914e6b9df0af2cf8105d898ef02fcace90191d1e374edb925e7c922eccb16d7df0d802900050ac801b7fb0200050ac8013eed1ea1210cc907001a01e901db010100000201060301010101140418602e0101161a0d0b0114000000690d01010b2e0f1203022c02030413022d0006039c010701b90100000ccd2b9d098614e1c0bb83e309b7fab28dad06f5eae981a10392d3bbaf8f01f1cbd6e9897ec68f809739c2e3f4b922c1d5c5ef0bc0c797a50aa5b787ad08faeeeced03b792ad8f02fea4f9cf0287be9b8953000601b701bacbc327f6848d14ed88fb0af68ae505da80cb02fda5ed0192808f74edb925f3cd22eccb16defb27000701b701b98702000601b701811ea1210ccd06001a01b701d501000804cb01000cd32ba3098614ebb1e48efd09bcb9c4e3f306f990cc84ff03949396f6d101f2bedac7977f82afb7c939de95c7e722d28cf7f10bc684a7fb0aaaaaa9f308ff90f4b303b8e3b8d102ffdafc910288bbd59752000601e101deff9d2889859314f6ffe50afba4bb05dcdc9502fedbb30192c5d174edb92685d322eccb16e9e527000701e101bad902000601e1019f1ea1210cd306001a01e101cd01010000060404231412541f052b0401050e04021000000014040b14100d2e1a180a020802010101102a000a11a2010cd52ba5098614eed7c792db09bdf9a0abb506fa9d97dbc90394d38ae3e701f2e586bbf17f96ba9faf39e7a68ea122d7ca88c70bc7ee82ed0aabfbb5b50980c6f6f503b9a991e7038097d2a70288e5bdf151000501b3014ceb90bb288fb09514faa7b30afd82ad05ddd08302ff97f50192dce774edb9268bd522eccb16edb328000701b301bb9f02000601b301a91ea1210cd506001a01b301cb01000506f5010cdb2bab098614f8c8f09df509c2b8b381fb06fdc2fadfa7039692e6aba901f3d88a99ff7fd2dad6e13a82d7e1cf22e881bac90bcdab93c30ab0eed7fb0984e8febb03bafa9da90381cdd4e90289e2f7ff51000601b5018fc49528a2b19b15849e9d0b829c8305e0abcd0380cdbb0193a2a974edb9269ddb22eccb16f89d27000701b501bcf102000601b501c71ea1210cdb06001a01b501c301010000010700810eb702000ce52bb5098609c9f6fce7c5078381f590990398d2a9cd9701f597e5e1c10180b790dddf3ab0aac1f12383b38df70bd6bbd9fd0ab98491c5098bf78b8503bdd6db970383fd83d7028bb483c159000501ae014dcc9aab28c288a51594e4a30b8af1bd05e4eef30382fc850194969774edb926bbe522eccb178aa328000701ae01bfcf02000501ae013ff91ea1200ce507001a01ae01b601000502df010cf92bc9098609d8f490b2d9078dffe9f1fd039dd1b090f301f8979cf0c50181fffcebdb3b8bd082b523ba96b4d30be8dce6f10ac9af84d9099a93a49903c38fd6f30388dbe1b3028ed69ac54c000601b101c5c6d726d5bad307000901b1018ce9ff03000501b10195fdf374edb926f7f922eccb17aeaf0f000705b301c58b02000505b30140dd1ea1200cf907001a01b1019d010100000e9702000cff2bcf098609ddb3a3899f0791a5ccf5db039f918bd8b501f98aa0ced30182bc9da38d3ba781d5e323cacde6d50bee99f7c70acea2a79f099eb5abdf03c4e0e2b5038a91e3f5028fd3d4d355000501ae014ee9fab126e7b0d508000901ae018f98c903000601ae01c3b5759dfd2789ff22eccb17b9990ad4970688cf03acdf17000a01ae010cff02001a01ae0196010006048201832bd3098609e0b2da98a30793bee4a2ef03a090f3b2e101f9d6f8b8870182e4b2f2d93bb9a2e2d723d5c888810bf1edadab0ad1c4bea309a1a1b0e303c5ec94e1038b8b90a10290a7a6870196d18abd4f829ced26f3aa8158000901ad0190e2a503000501ad0196f1e175c28927968322eccb17c0b50ad7bb0688cf03ade318000b01ad018301001a01ad019101000603f801852bd5098609e1f2b5dfe50794cbaff9b903a0d0e79ff701f9fda4ace10182f8bddabf3bc2b3a99123db8598d70bf3d7889d0ad395c9e509a2d7b3a503c6b1edf7038bc7e6b70290d18ee17bf6a9cf46a5eba526f9a6d71395faad0a85b3f30591c79302dec8ab019788f775d48f279c8522eccb17c4830ad98d0688cf03aea501d3e76ef939f71ea1200d85018c001901a7010e8f02000503ef01f502000d9d2bed098607a1e2bc88b103a6cfd5bdff01fdc9b3a5990184e9bfb8873caff9f6c9249ce2e0df0c89cbcaf50ae6e2d3fd09b3dfd1bd03ccf69bff3f000601a401c5c4f9db04000901a401928aeb0d95d4f507000501a401cbdcfd01999eff0185b3bf5b81a127e49d17efab14000701a401cef702000601a4019122e11e0d9d06001a01a401f4010005069f010da12bf1098607a3fbd3b5c503a7cfbd98ab01fe968b8ecd018591d587d33cc29b83bd24a7dd828b0c8d9f80d90aea84eb8109b6cbd6c103ce81ceab3c000601a401c680d8b704000901a40199d8870d99d2d907000501a401cce8810199cdab0185dbeb5b81a127f0a117f6c714000801a4018301000601a401a522e11e0da106001a01a401ef01010000000da32bf3098607a5889f8c8f03a88fb185c101febcb783a70185a5dfefb93ccbabc9f724ad9a92e10c8f88dbcb0aebd5f6c338000601a101cec7a7c104000601a101acc9b1a504000901a1019dbed50d9bd1cb07000501a101cdadc30199e4c10185f0815b81a127f6a317fa9514000701a101d0c902000601a101af22e11e0da306001a01a101ed010100000de302000dad2bfd098603aacef4a7af01fffc92cae901868a95f6b73cf8feaa9924c8cbe68f0c9899a2850af3ebb08d350006019b01d1a3e5af040006019b01adcbb38b040009019b01b0bfdb030009019b01d0898d019ad8af0186d4ef5b81a12894ad188c9b140007019b01d3a7020005019b0142e122e11d0dad07001a019b01e2010005019b01d702000db92c8909860281e29a8785018782d6e59b3dafe1d0f524e9baca930ca393c3b10afdd1f599290006019b01d4c5fcb3040006019b01aee7b59f040009019b01c7a7af03000a019b01aa99019be3b30187cdf35b81a128b8b918a1ef130007019b01d6cb020006019b019d22e11c0db906001a019b01d6010200000dd502000dbb2c8b0986028288c5fbdf018796e1cd813db8f297af24eef7dae90ca4fd9ea30affa380db089eb7c9ab03d58bd5c902dfbd98b901af81b5cd5fede3e1329b83bf19cb8dfd0dd8e9d706b1fe8f03d3efdb019bfac90187e2895b81a128bebb18a5bd0d809706fc8f03d79101f3a77fb943a722e11c0dbb0bcb0a8b0983038101e701a5694d372321150f0b07050301130dd40102019e00370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1483,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block76 (.nil))
      32 2581 0x108d02000bdb2aab0986209491cda3c313a5d7aeaef508e2cacfa0fb06b79d8fbaa702f698efe0a901e0c28fecff75cda6e3e135bab4c4cf2089b98fc90ad8bddac309c8a8f6fb08a9e7ddbb03988dd2a902e3a2c9e901f4eecaff6fa6d0d14786f595258cf09b13b0b79d0a93a38305a6b4cd02e2acbb0187d7a969d691239cdb22eccb15919d09cdd30688cf0399f10190000501bc013ac71ea1220bdb07001901bc01108c02000810b601000be72ab7098620b58babc8ef13b9ba80c5a908ebc8f4ce8706bde8d5c1e302f998a6efad01e2a897a99b76c5e7d2c535f197ebab20aaa7f3cd0ae3b7fbef09d28fbc8708b2abecc7039bafe9ad02e68eceed01f6e9bf9b7098d6f547cfdcc925b2f2a713c4a4f10a9dd6af05abebe102e597c70188e2ad6ac2b523c0e722eccb15a6f109d7bf0688cf039d95018d000601d201831ea1220be706001a01d201f5010100000e090f160804042c3015010101010e14000801d401e102000bf32ac3098620d68589ee9b13cd9cd2dbdd08f4c799fb9306c4b49bc99f02fc97ddfeb101e48e9ee5b777bea8c1a936a7fb928720cb96d7d10aeeb29d9b09dbf6819308baeffbd3039ed280b102e8fad3f101f8e4b3b75a000601d40198c3fd25d8f4b313d892c50aa889db05b1a2f513000501d40189edb16baed923e4f322eccb15bcc509e1ab0688cf03a0b918000601d401bf1ea1220bf306001a01d401e0010200001305161a090f0e060103180c0c100504150009039001d302000bfb2acb098620ec80f3b1e313dab3deead508fac688999b06c8e6caa3c702fe97adb38901e5a7ceb89f788ed3e0c136ccbdabef20e18b9aa90af5d988e309e2baaf9b08c0c885db03a0e8e58902eaedacc901fa8bd69f5a000501bc0148c988f525f2a0bb13e5b0fd0aaf81a305b4f2ad14000501bc018aca896bf6f123fcfb22eccb15cafd09e7f30688cf03a2d118000501bc013be71ea1220bfb07001a01bc01d2010005039001bf02000c872ad70986218cfad1d78f13ee96b181890983c4adc6a706cfb290ab83038196e4c28d01e78dd5f4bb798794cfa53783a0d2cb2181f9fead0b80d3aa8f09eca0f4a708c98c94e703a48afc8d02edd9b1cd01fc86cabb5a000601d40191f0a92698a2c713f99ed10ab9b4cf05baa9c113000501d4018bd58d6ce39524a18722eccb15e0d109f1df0688cf03a5f518000601d401a31ea1220c8706001a01d401be01020000170202110a0a08060b1f030101014306101600070eab010fb502000c8d2add0986219db7c0e9e513f887da8ca3098883c09ced06d2d7f3aee10382d6c089cf01e880d9d2c979c3b586d7379ed2a5f92192b1b0af0b8690bae509f19496ed08cdae9cad03a5dc87cf02ef8fb48f01fd8484c95b000601b601b6a48326aba3cd148395bb0abecea505bd858b13000601b6019acf6d99a724b38d22eccb15ebbb09f6d50688cf03a7c717000601b601c11ea1220c8d06001a01b601b401000501b601af02000c912ae1098613fed3a093df098b82f7abf106d4f18adbf50383d6a7e3fb01e8cdb1bbfd79ebcad6a337b0f3b2ed219dabd1db0b89e3f0c909f4b6adf108d09aa1b103a6e7b9fb02f088e0bb01fdd7d5fd54000601b601cec6bf26b7f9d11489e4d70ac28a8905beece713000501b6018cc8fb6dbdb324bf9122eccb15f2d709f9f90688cf03a8d318000601b601d51ea1210c9106001a01b601ae01000501b601a502000c972ae709861488c4c99ef9098fc28a82b706d896eddfd303859683abbd01e9c0b59a8b7aa7eb8dd537cca5869b21ade383dd0b8fa1819f09f9a9d0b708d4bca8f703a8b8c5bd02f1bee2fd01fed5908b54000501b60149f2fa9926cafad71493dbc10ac7a3df05c1c8b114000601b6018ebd6df3c524d19722eccb15fdc109feef0688cf03aaa517000501b6013cf31ea1210c9707001a01b601a401000501b6019902000c9f2aef09861495dbd5adf10995c0f8a0bf06dcc99cb9fb038795d2e09501ead9e4ecf37af896aced37f0e7a08321c3d7c6b50b96c7ece709ffedfebf08da94b2ff03aacfaa9502f3b1bbd501fffcb2f354000601b601a3bf9126e4a6df14a0f9f90ace9ba705c597e902dec8ab018deb956ebbdd24e99f22eccb168bf90a85b70688cf03acbd30000601b6019b1ea1210c9f06001a01b6019801000501b6019302000ca32af30986149ca79bb5ad0998c0afafc306dee2b3e78f038895babac101eba6bcd6a77ba0abfcb9388388acf721ced1e7e10b9a9ba2cb0a839095c308dd80b88303abdadcc102f4aae8810280d084a754000601b601bbe1cd26f0fce314a7c9950ad1d78b05c6ffc502f3af83018e99c174edb924f5a322eccb1693950a88db0688cf03adc930000601b601af1ea1210ca306001a01b6019201000501b6018702000cab2afb098614a9bea7c4a5099ebf9dcdcb06e394e2c1b7038a9589ef9901ecbfeca98f7bf0d79bd138a7cac6df21e4c6aab90ba1c28e930a89d4c3cb08e2d8c28b03adf1c19902f69dc0d90281f7a78f54000501b6014aeca6c5278aa8eb14b4e7cd0ad8ced305cacefd02f5a18b018ef69974edb9258dab22eccb16a1cd0a8fa30688cf03afe131000601b601d71ea1210cab06001a01b60186010200000f8102000caf2aff098614b089edcbe109a1bed4dccf06e5adf9eecb038b94f1c9c501ed8cc492c37c98eceb9d38b9ebd3d321efc0cbe50ba595c3f70a8cf6dacf08e5c4c78f03aefcf3c502f796ed850282caf8c35a000601ba0184c9812796feef14bbb6e90adc8ab705ccb6d902f69a8f018fa4c574edb92599af22eccb16a8e90a92c70688cf03b0ed30000501ba013deb1ea1210caf07001901ba010f8001020000010700810eed02000cbd2b8d098614c792a2e5f309abfcd5d19d06ed868bccd1038ed49cc5df01ef98f7c3b97da5b8c1e738f9dfc0e92295ecc0bf0bb1f9c0950a98aeab9d08efbed8dd03b2e4e3df02fabfc89f0284efd5b95f000601b601d9c1d327c3abfd14d2cc8b0ae89bd505d2e1db02f9c1dd0190c6df74edb925c3bd22eccb16c28b0a9e850688cf03b4d730000601b601b11ea1210cbd06001a01b601ec01000501b601e702000cc12b91098614cddde8edaf09aefc8ce0a106ef9fa2f9e5038fd484a08b01efe5cfaced7dcdce91b3398c80cddd22a0e6e1eb0bb5ccf5f90a9bd0c2a108f2aadde103b3f0968b02fbb8f4cb0285c3a6ed54000501b6014bf1e48f27d0828114d99ba70aebd7b905d4c9b702fabae10190f58b74edb925cfc122eccb16c9a70aa1a90688cf03b5e331000601b601c51ea1210cc106001a01b601e6010200000edf02000cc72b97098614d7cf91f8c909b3bb9fb6e706f2c585fdc3039193dfe7cd01f0d8d38afb7e89eec8e539a7b2a18b22b19e93ed0bbb8a86cf0aa0c3e4e708f6cce5a703b5c1a1cd02fceef78d0286c0e0fb0196d18abd4c9697e927e3838714e392910af0f18f05d7a58102fbf0a70191bacd74edb925e1c722eccb16d4910d80970688cf03b7b501d3e76ef93ee31ea1210cc70bcb0a8b0983038101e701a5694d372321150f0b07050301130ede010201b9003d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1483,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0xeed0200050601e90100050601df0100050601dd0100052301d7020103020201010101010b1401890c09190225080301141800051c01cf0100051c01cd021c081008150311071107020a0b020e050200000ec51700052101b9020a13111f0203181601010a050204030110050eb7020300000e9f1c0005060199010005060193020100000e910700050601f50100050601f10100050601ef0100050601e50100050601d7020100000dd502010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block78 (.nil))
      31 179 0x10a5021802091205020b1f041a1818020406030208120502000010a11c000506019902010000108f0700050601f70100053a01e302130202030903241813020101231a0c0110050fe11600051901d50202020101151707177204112216030e050fd31400052301c10100052301b7021d1f0e0a060e04080403020402013b0a030112050fb5020300000fb11e00050601a701000506019b010005060193010005060187020100000f81020109003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1483,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 215 0xeef020b2702152e02020b023804010c050eed1300057e01e90100050601e10100050601dd0100052f01d902200f391102020119190810010c050ed702180502171a06230713051a070707010110050400000ecf2a00052001cd021f0e0b18250403010318080d03070208060212050200000ec51b00052301b902150613172c0403020101181601120302010212050eb7020300000e9f1e0005060199010005060193020100000e910700050601f70100050601f10100050601ef0100050601e50100050601d9020100000dd502010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block80 (.nil))
      31 191 0x10a50208050803181807111701180e08020910100502000010a11a0005060105018401108f0200055501f9020401011601021e12181008111a02030110050ff71600051b01e3021f27180a1105200b0702040a0601010110050fe11600051901d5022a180f09080d01240e02120201020e050fd31400051d01c10100051d01b7020e2a102e3c0c0601010101010c050fb5020300000fb11800050601a701000506019b010005060195010005060189020100000f83020109003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1481,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2225 0x40518180a0e482b0203180e07031801101100050bc3010109281813030217011813060c000b0bc3010cd32ba1098614e7e5aa93cf09bae89ee68106f7f78e86c50393cdb4f7ab01f294ecc7cd7eecb8eed339d499ecbd22cc8fc18b0bc48595d90aa8c6888108ff90f4b303b897adab02ffdafc9102888e81cd51000601ba01deff9d28828fe114f6ffe50afba4bb05dbddd702fedbb30192acab74d9a32685d322e6c916e9e527000701ba01bad902000601ba019f1ea1210cd306001a01ba01d1010103000708b201cf02000cd52ba3098614eb8ac4aff909bca7d9a1b706f983c1bad303948d9de0bd01f2bb91ed8b7f80c09ad539dda8e99b22d1cbd8dd0bc5eec89f0aaa96efb70980c6f6f503b8dcfabd038097d2a70288b7e38b54000501b6014ceb90bb2888b9d714faa7b30afd82ad05dcd1b102ff97f50192c3bd74d9a3268bd522e6c916edb328000701b601bb9f02000601b601a91ea1210cd506001a01b601ce010200000ec702000cdb2ba9098614f4fa9384f709c0e688d3d906fca8dbd6fd0395ccd89bf301f3ae81ddc57fbcd69edb39f8d5dfb522e2809fd30bcbaadff10aaf89a5d90984e8febb03baade1f30381cdd4e90289b587c55a000601b4018fc495289bb7b915849e9d0b829c8305dfacbf0380cdbb019388f374d9a3269ddb22e6c916f89d27000701b401bcf102000601b401c71ea1210cdb06001a01b401c601000602e501e52bb309861585b49692c909c8a3acfce70781e6dcdbc303988be4a9cd01f4edbc98fb0180a0fafae53aa6a0cf8b22fdad95ed0bd4b9dccf0ab79daae7098bf78b8503bd89e3cd0383fd83d7028b85eefb51000501b1014dcc9aab28bb89871594e4a30b8af1bd05e3ef810382fc850193fccd74d9a326bbe522e6c9178aa328000701b101bfcf02000501b1013ff91ea1210ce507001a01b101b901000502de01a102000cf92bc7098609d79df5cf83078ce2dee4cf039d89fcc58101f7ecb18fe70181e9c4b2f93b81b6aeb723b48782a10be6d7d68b0ac7c5b583099a93a49903c2c1e7810388dbe1b3028ea7bde70196b78a8f4ec5c6d726cee4a15c000901ad018ce9ff03000501ad0195e48174e7eb26f7f922e6c917aeaf0f000705df01c58b02000505df0140dd1ea1200cf907001a01ad01a001000508b1010cff2bcd098609dbdca581a5079087f980f9039ec9b780b701f8dfa180a10182a5dab6ff3b9ce3a4d123c4bbc9970bec93eddd0accb7eba5099eb5abdf03c492ceb7038a91e3f5028fa4e2a17ba7fe8f50000501b001e0d79703000901b0018f98c903000601b001a9b7759dfd2789ff22e6c917b9990ad4970688cf03acdf17000a01b0010cff02001a01b00199010100000e9502000d832bd1098609dedb99f8910792a0dfe995039fc988d2db01f9abebcb9d0182cde98f833baf819e8d23cfb3f8bb0befe6d2e90acfd9ba9109a1a1b0e303c59de8db038b8b90a1028ff8a59d7bcdf9d359000501b401eccebb03000901b40190e2a503000601b401d7db75c28927968322e6c917c0b50ad7bb0688cf03ade317000b01b4018301001a01b4019401000804a9010e9302000d852bd3098609e09ad4b3c70793ad939da303a088f1bbed01f9d290f0db0182e1f0bb853bb8909aeb23d4f0908d0bf1d085af0ad1aaa1c709a2d7b3a503c5e3b5ed038bc7e6b70290a286db7be0f7b54699da8726f2ca8d1392d2df0a83d6810591c79302de8be90196eeed75d48f279c8522e6c917c4830ad98d0688cf03aea501d3e76ef939ed1ea1200d850191001901ce010e920102000008040f07021d0b17041d180c0c1300051201180a020a0a0430140202181719010e0f000b05bc019d2beb098607a0c1fc8ecb03a686dba9c501fd9dd0b2c30184d2c8cb9d3ca5c3f3d32496c2abe50c87c0e3f70ae4f3facf09b3dfd1bd03cca6d3c53b000701a701a2ecf903000901a7018ddfa90d93b1f707000501a701cb8dcf019984c50185b3bf5b81a127e49d17efab14000701a701cef702000601a7019122db1e0d9d06001a01a701f701000505b001f302000da12bef098607a2dae2f6e703a786acfbe901fdea9afdbf0184fad7a3a13cb7e1ed8f24a1badb890c8b93c9830ae895c9bb09b6cbd6c103cdb1ede93f000601ab01c5dec1ad04000901ab0195ab9d0d97af8307000601ab0198bb0199b2e90185dbeb5b81a127f0a117f6c713000801ab018301000601ab01a522db1e0da106001a01ab01f201000805a4010df102000da32bf1098607a3e796aaf503a7c695e4fb01fe90c0a2fd01858edecfa33cc0f0e9ed24a6f6f2db0c8cfcfbc90ae9e6b0f1360006019e01cdf7bafb040006019e01acc9b1a5040009019e019991970d99adc9070005019e01ccddf10199c9fb0185f0815b81a127f6a317fa95140007019e01d0c9020006019e01af22db1e0da306001a019e01f001020000000dad2bfb098603aa85a1f2d501ffcffadeb30185f383abad3ceebbd9c324c2a3e8f50c968bf8a70af1fab5ff32000601c001d0d3bcd504000601c001adcbb38b04000901c001ac8ef903000901c001cfb8ff019abdd50186d4ef5b81a12894ad188c9b14000701c001d3a702000501c00142e122db1d0dad07001a01c001e50101000019182b0301010627010101080a050101100000000201050d2a150f350e060a24000a02c0010db92c8709860281b5dabfa70186ebafb3b93da595c5f724e38cf6e10ca184a7cb0afbdfa2c3260006019b01d3f58bc1040006019b01aee7b59f040009019b01c2f2d5030009019b01d2d9c3019bc8c10187cdf35b81a128b8b918a1ef140007019b01d6cb020006019b019d22db1c0db906001a019b01d9010100000dd702000dbb2c8909860281dbffe4e50186ffb6dfbb3daea4c2d524e8c98eb30ca2edda910afdb089f9089d81c6e903d4bad8d302df80c2a301af81b5cd5fdd9ddb3292ae8519c6d8cf0dd6bb8d06b0f0f503d39ef9019bdfd30187e2895b81a128bebb18a5bd0d809706faf503d79101f2fd7fa343a722db1c0dbb0bc90a8b0983038101e701a5694d372321150f0b07050301130dd6010200000107008101a4002f0101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1481,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block82 (.nil))
      34 2849 0x109102000bdb2aa90986208ecb888ff113a2ad84eff708e188eaf8d906b68f81cffd02f5d8a3d2f301e09baefec575b9809ddb35b197b0b52083f4b6d30ad6d1bcf109c6d5cad908a9e7ddbb0397c798f302e3a2c9e901f4c4a8c56f93b5ab4786f5952586bcb913b0b79d0a93a38305a5bfbf02e2acbb0187bff369d691239cdb22e6c915919d09cdd30688cf0399f10190000501b8013ac71ea1220bdb07001901b801109002000507ac010be72ab5098620afbf8eab9513b68ca299f308ea85c9dd9d06bcd9b688d102f8d798c9df01e2818edfb976b1aca5e735e7f19ce920a4ddc4bf0ae1c9ec9509d0bab79d08b2abecc7039ae8e7df02e68eceed01f6bef1b97085a7f747cfdcc925acb7fd13c4a4f10a9dd6af05aaf5db6f000501bc0188cadf6ac2b523c0e722e6c915a6f109d7bf0688cf039d9518000601bc01831ea1220be706001a01bc01f901000507a701e502000bf32ac1098620d0b394c6b913c9ebbfc3ef08f382a8c1e106c3a3eac1a502fbd68dc0cb01e3e6eec0ad77a9d8adf3369ecb899d20c5c6d2ab0aecc29bb909da9fa3e108baeffbd3039e8ab6cb02e8fad3f101f8b9baad5a000601bc0198c3fd25d2b3c113d892c50aa889db05b0abf713000501bc0189d5cb6baed923e4f322e6c915bcc509e1ab0688cf03a0b918000601bc01bf1ea1220bf306001a01bc01e401000502fc01d702000bfb2ac9098620e6ab98d8d113d780a8b59708f98092afb906c7d5b891dd02fdd5b0e59301e58083d6a577f9f5ddfb36c386fc9520dbb7b0f30af3e7e5d109e0e2c1b908c0c885db03a0a0eb9302eaedacc901f9e0c0a55a000501c00148c988f525ebdb9913e5b0fd0aaf81a305b3fadf14000501c0018ab2936bf6f123fcfb22e6c915cafd09e7f30688cf03a2d118000501c0013be71ea1220bfb07001a01c001d601000805e5010fc302000c872ad5098621879f9ef3f513eadfc5df930981fcf193fd06ce9feccab10380d4a5dbff01e6e5e3b79978f2a1e68736f9e0e8c920fca0bedf0afee094f509eac7adfd08c98c94e703a3c2b9ff02edd9b1cd01fbdb89995b000601bc0191f0a92691d6dd13f99ed10ab9b4cf05b9b0fb13000501bc018bbcff6ce39524a18722e6c915e0d109f1df0688cf03a5f518000601bc01a31ea1220c8706001a01bc01c2010200000fb902000c8d2adb09862197d9a281c713f4cf94b4910986bba0c69f06d1c586e6db038293e097b501e7d8d3a7d379aeb7ea8d37958ddee3218cd585d50b849cacc709efb9e49f08cdae9cad03a593a1b502ef8fb48f01fcd8add360000601b301b6a48326a4d4bf148395bb0abecea505bc8c8913000601b30182b56d99a724b38d22e6c915ebbb09f6d50688cf03a7c717000601b301c11ea1220c8d06001a01b301b80100060eb601912adf098613fb99c8ece50989ba95bd8b06d3ddedcef7038393b1e9d901e8a59df2cf79d6c6c29137a7abd89f2197cdb4f90b87ef91d309f2dbb38b08d09aa1b103a69ebbd902f088e0bb01fdabf0cf50000601b601cec6bf26b1a8ab1489e4d70ac28a8905bdf3bd13000601b601b0d96dbdb324bf9122e6c915f2d709f9f90688cf03a8d317000601b601d51ea1210c9106001a01b601b1010100000fa902000c972ae5098614858997c1e3098df8c4efad06d78387eba10384d2eca58f01e9988de3897a92dcc69737c2d8ceb921a881fbef0b8daba9a509f7cde9ad08d4bca8f703a7efa38f02f1bee2fd01fea995895a000501b70149f2fa9926c4a68d1493dbc10ac7a3df05c0cecb14000501b7018cf68f6df3c524d19722e6c915fdc109feef0688cf03aaa518000501b7013cf31ea1210c9707001a01b701a8010203000802ea019f2aed098614929e80b38b0993f6aedd8506dbb4d5bbd90386d28fc9d701eab1a2f9817ae2f9f69f37e794c1b121bdf2dab70b94d0f3bd09fe91878508da94b2ff03aa85d7d702f3b1bbd501ffd09b8150000601b301a3bf9126ddcde514a0f9f90ace9ba705c49db302de8be9018dd2d76ebbdd24e99f22e6c9168bf90a85b70688cf03acbd30000601b3019b1ea1210c9f06001a01b3019b01000602ea01a32af109861498e8b4ebdf0996f5a3d3f106ddcdbca3f50387d1e19bfb01eafdedc3fd7b8b88cea337f9b2baed21c8eb89db0b98a3d8c90a81b2d5f108dd80b88303ab90f1fb02f4aae8810280a3ddfd50000601b701bbe1cd26eaa1d114a7c9950ad1d78b05c684e702f3af83018e80fb74d9a324f5a322e6c91693950a88db0688cf03adc930000601b701af1ea1210ca306001a01b701950101000001070081000cab2af9098614a5fd9ddd87099cf38dc1c906e1ff89f4ad0389d184c0c301ec9782d9f57bdba5feab389deeade521dedbe8a30b9fc9a2e10a87f5f3c908e2d8c28b03ada7a6c302f69dc0d90281cae3f55b000501b3014aeca6c52783c9a914b4e7cd0ad8ced305c9d3cf02f5a18b018eddc374d9a3258dab22e6c916a1cd0a8fa30688cf03afe131000601b301d71ea1210cab06001a01b3018901000601b301af2afd098614acc7d295db099ff282b8b506e497f0dcc9038ad0d692e701ece3cda4f17c83b4d6af38b08ca7a121e9d497c70ba39c87ed0a8b97c2b508e5c4c78f03aeb2c0e702f796ed8502829ea6f150000601b30184c98127909d9514bbb6e90adc8ab705cbbb8302f69a8f018f8be774d9a32599af22e6c916a8e90a92c70688cf03b0ed30000501b3013deb1ea1210caf07001901b3010f8302000601b301bd2b8b098614c3cc89dc8109aaae9bd8af06ebeed8c9ab038e8fb3f2e501eeefd2aba37d8fe88abd38eff590b3228ff9bd850baffde9d70a96cd96af08efbed8dd03b299dce502fabfc89f0284c2d1a350000601b301d9c1d327bcc2cf14d2cc8b0ae89bd505d1e4f902f9c1dd0190ade574d9a325c3bd22e6c916c28b0a9e850688cf03b4d730000601b301b11ea1210cbd06001a01b301ef01000505f9010cc12b8f098614ca96be94d509adad90cf9b06ee87bfb1c7038f8f85c58901efbc9cf69f7db7f6e2c139829389ef229af1eca90bb3d0cee30a99eee59b08f2aadde103b3a4f78902fbb8f4cb028596949f51000501dd014bf1e48f27c996bb14d99ba70aebd7b905d3ccad02fabae10190dc8974d9a325cfc122e6c916c9a70aa1a90688cf03b5e331000601dd01c51ea1210cc106001a01dd01e901010000150415202601020202271f060c00000011240a051a020102022b050c090201011026000a04a3010cc72b95098614d4868ce9d309b1ebc081bd06f1acd9cdf10390cec080bf01f0af8ce6d97df48ce6c7399dc0808922aba6b39f0bb98ce6b50a9ee19bbd08f6cce5a703b4f5debf02fceef78d028693b8d951000601b6019697e927dc949d14e392910af0f18f05d6a7bb02fbf0a70191a1bf74d9a325e1c722e6c916d49127000801b601b501000601b601e31ea1210cc706001a01b601e1010100000edf02000cc92b97098614d7aba785fd09b3aafabcf306f2b98d81ff03918ea8e9d101f0d5b28c977e889492c939a6cefce722b0e2caf10bbaf698fb0aa0b282f308f882e7e903b5bbabd102fdabcda30286bd9a975a000601b301a2a98727e2be9314e6b9df0af2cf8105d79b9502fcace90191b8d174d9a325e7c922e6c916d7df0d80970688cf03b7fb01d3e76ef93eed1ea1210cc93c001a01b301de01020000000ccd2b9b098614ddf5dbbed109b6a9efb3df06f4d1f3ea9b03928dfabbf501f1a1fcd7937eb0a2eacd39b8ecf6a322bbdafa950bbec8fe870aa3d3d1df08faeeeced03b6c6c5f502fea4f9cf028790dd930196b78a8f4cbacbc327ef91ff14ed88fb0af68ae505d982c902fda5ed0191e6f574d9a325f3cd22e6c916defb0d809706faf503b98701f2fd7fa33f811ea1210ccd0bc90a8b0983038101e701a5694d372321150f0b07050301130ed9010101b600410101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1481,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 226 0xeeb0200051c01e30224281e02070d03013303050802040e1100052601e10100050601db0100053701d3020102050102071537141305451b24182312000755010ed102242e02590202030c030108010c050ecf020300000ec91900050601bb0100050601a301000506019b010005060197020100000e930700052001f90206020201010101080b06186c21022d1b0101121500052801f50100050601f10100050601e70100051c01db021d031c0a1d070b060207181818010e050200000dd9020100000dcf020e14060118071130380f010b3d010e050dcd02033200430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block84 (.nil))
      34 144 0x10b10200053601a90205020101012e010c0d16010d0c1a0d020701121500051601a502020a031830380905040a030206020e0502000010160005360110910200050601fb0100050601e70100050601d90100050601c30100050601bb0100050601b30100050601ab01000506019d01000506019701000506018b020100000f85020100000ef102010f00410101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1481,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 264 0xeeb0200051e01e3020107030e1a08101e01200a0709060604101300052001e10100050601db0100053301d3021051180d090101090b0103010c050200000ed10204141e260402020219180e0703010e050ecf020300000ec92e00050601bb0100050601a301000506019b010005060197020100000e9502111905010d152501301008010c050e931800053901f902150518300b0606012f01030d010202020101121500053b01f50100051f01f3020e070301181002111114301005040e050df1020300000de71a00051c01db020d2327021f1b09010303020201010e050200000dd9020100000dcf020d04072d320104141701080d0101010110050dcd02033400430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block86 (.nil))
      34 188 0x10b10200053a01a9020b0f01161b0e0a1503250b0908080e1100051e01a502380508100902170118160101100815030908010303011605020000109f0201000010932500050601fd0100050601e70100050601d90100052301c502110706120c0c29040201181008060205040812050fc31800052901bb0100050601b50100050601ab0100051d019f024c2205092e010111020203010c050f9d020300000f9718000506018b020100000f85020100000ef102010f00410101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block75 (.cons rankEight1155Head1291component_01Block74 (.cons rankEight1155Head1291component_01Block72 (.cons rankEight1155Head1291component_01Block70 (.cons rankEight1155Head1291component_01Block81 (.cons rankEight1155Head1291component_01Block79 (.cons rankEight1155Head1291component_01Block77 (.nil))))))))
      20 1752 0xe09010e06030118150315033207090103010101140000000b10095501191b080107030101010e27000b04ba01cf2a9f09861ff397eefe971391f4dc98c108d9cca9f3ef06b0d1c9b2eb02f399b8d1a501dedc88b0e374d4e5f4fd3583d19df31fe8caabc50acdc3b99709bec2b1ef08a1a3ceaf0394ebbba502e0b6c4e501f2f3d6e36eb4caad46be8de124e6ee8f139cc9c90a88efd705a0fdb96e00050dda0186cca568e9ed22f8cf22eccb14fbc909c3e70688cf0396cd18000601bc018b1ea1220bcf06001a01bc01a301000a0ae401d12aa109861ff8d6e9af8913959abf9c9f08db8c85bbb106b1de9589b502f3d9acbebb01df82b4a5bd74e8f0dce3358ce1e4ad1fee87bc9b0acfad948909c093bdb142000602fe0195b194bb04000702fe019dbfbd6ec7cbb307000502fe01ed999103000902fe01a1f1a703000502fe0186e3bb03000702fe01eccb02001802fe011a01b8019f010103000503aa010601c601d4de90ed139be685a3db08de8bbccab506b3f7acb6c902f4d99498e701dfcf8c8ef1759186acaf359f82f1a11ff981ddc70ad380c9ed09c3b5d4b53b000603aa0196bcc6e704000603aa01f3f190f16eedcdbf46e2c1bb24f9ef9510000903aa01a3d98303000603aa0191e702000703aa01eccb02001903aa01cb01001901c601090ae6010b01e401d12aa509862083dab69af5139be9ba909308de8d8392fd06b3f8be85b102f4d9d6b0ff01dfcfb3ea9975919b9387359f8cabc91ff987b3df0ad382bbf509c3b7acfd08a2d9d0f10396bd8eff02e0f39afb01f3f1bc996eede19746ca9eff24f9f5dd139ff1970a8acdc905a3d9fb02dffdf1018791ff68fbf322fed122f8cf14ff9709c5b90688cf039793018b000601e401951ea1220bd106001a01e40197010100000f020a2f042a04011925060101040e0000001103050e0a26150802020c25031401011028000a08fb010bd52aa90986208edc90ae8913a2b7a3b59f08e18dbed2b106b692b6bcb502f5d9ea9bbb01e09ca690bd75b9bed1e335b1b3dfad208485b99b0ad6d7938909c6dad4b108a5c5d5f50397c8f1bb02e1ecc7a701f4c5aabd6f93f0b346e2c1bb2586d09113a6c0b30a8e89ad05a5c2a702e0f6f50187c0bb699fff238ad522f8cf1586b309c8dd0688cf03989f018c000601d301a91ea1220bd506001a01d3018f010100000202031701222004010108280c0a01021016000707a901108502000bdb2aaf0986209f9ed7cae713acac81acf108e5ce97f1bf06b9b9ab8efb02f79a87fb9501e18fd1c9f375f5f3efed35cceeed832094c2c1b50adc9695e709cbcfcfbf08a9e7ddbb03999ac59502e3a2c9e901f5c38ff36fcd879d4786f5952599d7df13b0b79d0a93a38305a89ee902e2acbb0188869569d691239cdb22f8cf15919d09cdd30688cf0399f10190000501bb013ac71ea1220bdb07001901bb011084010200000fef02000be72abb098620c0a3e684a313c095bd9c9508eecfcaafdb06c08794b48702fa9ac3bac901e2f6a8bcdf76eedeac813683e588af20b5bcd1e90ae7949ba309d5b9c5db08b2abecc7039cbdecc902e68eceed01f7bedadf70bfb4f147cfdcc925bfe6fb13c4a4f10a9dd6af05add7ed02e597c7018991c96ac2b523c0e722f8cf15a6f109d7bf0688cf039d950196000601b801831ea1220be706001a01b801ee01020000000bf32ac7098620e1a8f4bddf13d3fef98bb908f7d0fcedf706c6d4fdd99302fd9afef9fd01e4dcffafcb77e7c8e89536badba3db20d6b6e29d0af292a0df09dfa3bbf708baeffbd3039fe193fd02e8fad3f101f9baa5cb71b1e2c54898c3fd25e5f69713d892c50aa889db05b390f102e882d3018a9cfd6baed923e4f322f8cf15bcc509e1ab0688cf03a0b90192000601bd01bf1ea1220bf306001a01bd01d90101000001070081000bfb2acf098620f7aca8e48713e19acbd5d108fdd1f3ecdf06cb88eec79b02ff9ba6cef501e5f6e3fc9378b88fe5cd36dfaa8ba320ecb2ed950af9bbcf8709e5ea8adf08c0c885db03a1f8d8f502eaedacc901fae2829361000501b90148c988f525ffaaff13e5b0fd0aaf81a305b6e1c902e9f4db018af9f56bf6f123fcfb22f8cf15cafd09e7f30688cf03a2d131000501b9013be71ea1220bfb07001a01b901cb01000501b9010c872adb09862198b1b79dc313f58487c4f50986d3a6aafb06d1d6d7eca703829be28ea901e7ddbaeeff79b0faa1e13796a0a6cf218dacfdc90b84b9d4c309efd480fb08c98c94e703a59c80a902edd9b1cd01fcddccff0197858b994991f0a926a5ba9b13f99ed10ab9b4cf05bc9acd02dfc1af018c85a96ce39524a18722f8cf15e0d109f1df0688cf03a5f501d3e76ef93ca31ea1220c870bcf0a8b0983038101e701a5694d372321150f0b07050301130fb7010101b600250101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1471,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2612 0xcc92b8d098614c5bba1b6ab09ab9af7f5e506ecbeb5e7b9038eb3d2d1f701ef85b1cae17d9b99fcbf38f58be7912293878ad70bb182ae9d0a97c3dfe508f882e7e903b2c19ff702fdabcda30284daace152000601b301a2a98727c08ec514e6b9df0af2cf8105d2a6d302fcace90190baf773f4b525e7c922c8bf16d7df27000701b301b7fb02000501b3013eed1ea1210cc907001a01b301ef0100050bc8010ccd2b91098614cbfffde4f709ae97a1f3d906eed5a9f6fd038fb2b5fbf301efd1b9fdc57dc385fedb398799ffb5229df5ffd30bb4d1fff10a9ae2c5d908faeeeced03b3cbc1f302fea4f9cf0285ada7c551000601e501bacbc327ccd7b914ed88fb0af68ae505d48cbf02fda5ed0190e8f373f4b525f3cd22c8bf16defb27000701e501b98702000601e501811ea1210ccd06001a01e501e901010000050102020101020108042301721e112b0b02120000002804010209100b0d2f010c0c280301020201122e000a1487010cd32b97098614d5e788aae909b2d1e0f0c706f1f7d88ea30390f0cafaed01f0c3c6c9db7dfee8828539a2afa3eb22ae9caf8d0bba89baaf0a9fd0dec708ff90f4b303b59af4ed02ffdafc910286a9dfdb51000601b601deff9d27dfc4e714f6ffe50afba4bb05d6e5a102fedbb30191aded73f4b52685d322c8bf16e9e527000701b601bad902000601b6019f1ea1210cd306001a01b601e101000504a301df02000cd52b99098614d989b6c28f09b48ff5efc106f3839296850391affccfeb01f0e9cae38d7e92de839339abb6affd22b3d3e9cb0bbbf1a3990aa1a091c10980c6f6f503b5e085eb038097d2a70286d39d8d54000501ba014ceb90bb27e5e9a114faa7b30afd82ad05d7d89702ff97f50191c4eb73f4b5268bd522c8bf16edb328000701ba01bb9f02000601ba01a91ea1210cd506001a01ba01de0100081191010ed702000cdb2b9f098614e2f0c1888109b8cab4ecaf06f6a5c0adab0392ee91cee501f1dbd7afa37ecec086bd39c6cbd4b322c3fa99850bc1a8ddd70aa68eaaaf0984e8febb03b7afb8e50381cdd4e90287cfd5a355000601b3018fc49527f8d6cf15849e9d0b829c8305dab0f90380cdbb019289e573f4b5269ddb22c8bf16f89d27000701b301bcf102000601b301c71ea1210cdb06001a01b301d60100050493010ce52ba9098614f39ca7fcbf09c0819de79106fbdee2d4950395ab89f7db01f399ecae9d7fb28e8c8339f3ef918d22df8fbdbb0bcaafe9e90aae9ba991098bf78b8503ba898ddb0383fd83d702899f889d0195b588a94dcc9aab25f293bb5e000901b00184f9b303000501b00192fcdb73f4b526bbe522c8bf178aa30f000702e001bfcf02000502e0013ff91ea1210ce507001a01b001c9010100000eb102000cf92bbd098609ceeeefdcd50786d1a7a1e9039aa4fac9c701f69696ac910180f9aa978f3aceb68ac12395ba86a70bdcbe828d0abeb5a6d5099a93a49903bfbcb7c70388dbe1b3028cbdee917a84ec9f59000501b001adb4a703000901b0018ce9ff03000501b00194e2c774e7eb26f7f922c8bf17aeaf0acfa10688cf03ab9901d3e76ef939bb1ea1200cf924001a01b001b0010200000ea902000cff2bc3098609d3a9aed9c30789f3d5b98f039be38fc8c101f788a2f8a70181b58c9ab93ae9cbaef723a5e0b5e10be1f5bccb0ac3a3bfc3099eb5abdf03c18beac1038a91e3f5028dbaa6a77abdb4a959000501ad01bf97e103000901ad018f98c903000601ad01a7c1759dfd2789ff22c8bf17b9990e000701ad01c6dd02000501ad0140fb22bd200cff07001a01ad01a801000607ed01832bc7098609d6a5d8d7b7078c8ac9c8d3039ce1f2f2bd01f7d4abab8b0181dcf89cd53afbd9c79b23b0cfaadd0be5c58e9f0ac6c2a5b709a1a1b0e303c2968cbd038b8b90a1028e8da18b7ae38f854f000501ad01cb84dd03000901ad0190e2a503000601ad01d5bd75c28927968322c8bf17c0b50e000701ad01c7e902000601ad018f22bd200d8306001a01ad01a301000601ad01852bc9098609d7e3edd6b1078d9683d0b5039da1a4c7bb01f7faafc4bd0181f0ee9de33b84e0d3ad23b686e59b0be7acf7890ac891d8b109a2d7b3a503c2db9dbb038bc7e6b7028eb6debd7af5fcb345dd83f126d0fb9b13828cd909fb80c70591c79302dbdd9f0195ecbb75d48f279c8522c8bf17c48377000701a401c8af02000501a401419922bd200d8507001a01a401a101000601a4019d2be10986079a9fbcadcd03a399f8c3a301fbc2e1f5950183dff6ab8b3bf1b5e58523f7a0a3830bfd8ae1810adbcabbe931000601a401c998e9a304000601a401c3f8ad8f04000901a401f885df0d88838107000501a401c880e9019880a30185b3bf5b81a127e49d17efab14000701a401cef702000601a4019122bd1e0d9d06001a01a4018501000601a401a12be50986079cb6b0bd9103a498dbed9f01fc8eeaa7f9018487e2ada73c83c3fda924828f97ff0c80dab2d50adee9a1dd31000701a401a38b9f03000601a401c4b3cdfb04000801a40118ffcb8b0d8bfcd508000601a4018add0198ae9f0185dbeb5b81a127f0a117f6c713000801a4018301000601a401a522bd1e0da106001901a4010e8102000603e901a32be70986079dc1eac4f303a4d88dc29d01fcb4eec1ab01849bd8aeb53c8ccb89bb2487c6d2bd0c82c29bbf0ae0b8d4d731000601a701cae89c9d04000601a701acc9b1a504000901a70183ade10d8df9bf07000501a701c9cfd70198c59d0185f0815b81a127f6a317fa9514000701a701d0c902000601a701af22bd1e0da306001a01a701ff01000503e301f502000dad2bf1098607a2fb8cebdd03a79585eb9301fdf383c0a50184ffa6b3fb3cb9eec69524a2dbf6f30c8bc9a7d10ae8c5d3b9350006019e01cdc1f193040006019e01adcbb38b040009019e01969b8f030009019e01cca8b90199b8930186d4ef5b81a12894ad188c9b140007019e01d3a7020005019e0142e122bd1e0dad07001a019e01f401020000000db92bfd098603aa91afe98701ffd79cd8d10185f6eabacf3cf0998f8124c3a8d5e70c96b89ccd0af2a28595320006019e01d0e0d787040006019e01aee7b59f040009019e01aceb93030009019e01cfc695019ac2870187cdf35b81a128b8b918a1ef140007019e01d6cb020006019e019d22bd1d0db906001a019e01e701010000000dbb2bff098603aad0e1be8501fffda0f28301868ae0bbdd3cf9a09b9324c8e090a50c98a085b70af3f1b88f320006019b01d1a5e885040006019b01af81b5cd040009019b01b0cde9030009019b01d08b8f019ad9850187e2895b81a128bebb18a5bd140007019b01d791020006019b01a722bd1d0dbb06001a019b01e5010100000ddb02000dc52c8909860281bbb5f0fd0186eeaec1a33da6c3d7ed24e3f5b4db0ca1a791c90afbfeb6f10895f3ba9f03d3ffbcfb02dcd193b501b083b7b35f8abfbd31e782e319c3bb970dcad29b06abaef303d2e3f1019bcbfb0188c6f75b81a128dcc518b7c30d809706f4f303d9ef01f1ab7eb543d922bd1c0dc50bbf0a8b0983038101e701a5694d372321150f0b07050301130dda010200000107008101a400390101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1471,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block89 (.nil))
      30 2419 0xbe72aab09862093c1fc96d313a5a7cac0e508e2b4f3a98b06b78d98eaf702f691d18dd901e0bde3eecf75cb83c69135b9b0949f2088e9d8f90ad8a39dd309c8919f8b08b2abecc7039885dfd902e68eceed01f4e9eccf6fa4bd8147cfdcc9258c94ab13c4a4f10a9dd6af05a6a7bd70000501e30187d4d96ac2b523c0e722c8bf15a6f109d7bf0688cf039d9518000601e301831ea1220be706001901e301108d010100002413030218220d0132070303040101041000000017330b03051c0129020203010c27000a069f010bf32ab7098620b499c9ffcf13b8f5dfccc908eba9f1a2e706bdd1f599c302f98dfb8bcd01e2a1fd86fb76c2c7cce535efdadd8b20a9b6b7ed0ae39292cf09d1edd0e708baeffbd3039ba4c5cd02e8fad3f101f6e2dcfb57000601bc0198c3fd25b1ef8713d892c50aa889db05abd98113000501bc0188decd6baed923e4f322c8bf15bcc509e1ab0688cf03a0b918000601bc01bf1ea1220bf306001a01bc01f70100050abf01e902000bfb2abf098620c9fed39af713c5ff98a9e108f1a2c59ecf06c1ffddb8cb02fb8bc1dfc501e3ba8decc377929fd19d3693f78dd320bf94a1e50aeab1b5f709d8ab9ccf08c0c885db039db989c502eaedacc901f888d2c35a000501bc0148c988f525cb80ef13e5b0fd0aaf81a305afa4d914000501bc0189bac56bf6f123fcfb22c8bf15cafd09e7f30688cf03a2d118000501bc013be71ea1220bfb07001a01bc01e801000501bc01d502000c872acb098620ead6a183f313d9cdadb5c508fa97c398ab06c8c4b9e79702fe87ebddb901e59ea784ef7889e3d7f136caa1d6bf20dfe180d90af5a0aaf309e287ceab08c98c94e703a0d7efb902edd9b1cd01fa81c2ef5a000601bc0191f0a925f0dbcb13f99ed10ab9b4cf05b4d69d13000501bc018ac4b96ce39524a18722c8bf15e0d109f1df0688cf03a5f518000601bc01a31ea1220c8706001a01bc01d401000508fd01cb02000c8d2ad1098620fb8287f8b113e3b4b7fbb708fed282959906cbe6e7febd02ffc680dcb301e690b3d18578c5c5db9b36e5b6faf520f087b0930afad7e5b109e6f5e79908cdae9cad03a2a7a2b302ef8fb48f01fafdfb855a000601eb01b6a4832683c8f9148395bb0abecea505b7aeff13000601eb0189b36d99a724b38d22c8bf15ebbb09f6d50688cf03a7c717000601eb01c11ea1220c8d06001a01eb01ca010200000c011843030124030512090101010e00000010030201010c053812200005010101181814010102011609000a0cef010c912ad509862185f4ccc68513e9f994aa830981ceac938d06cdfddc8e810380c4e486af01e6dcbc83e978edb1ddb736f7c5939920faf6a58f0afea7b78509ea94cd8d08d09aa1b103a3b1c4af02f088e0bb01fbd0f5e957000601ba01cec6bf269091ed1489e4d70ac28a8905b994eb02dbdd9f018bb7af6dbdb324bf9122c8bf15f2d709f9f90688cf03a8d330000601ba01d51ea1220c9106001a01ba01c3010103000609f8010fbb02000c972adb098613f3e09eeff5098688eb8ffb06d1a08aa5a7038282f985a901e7cec8cfff79a993e0e13792dab7cf218b9cd4c90b83def1c309ef82e5fb08d4bca8f703a580f7a902f1bee2fd01fccdadff55000501b30149f2fa9926a2ff9b1493dbc10ac7a3df05bbedcd02f0c3f7018bfca973f4b524d19722c8bf15fdc109feef0688cf03aaa531000501b3013cf31ea1210c9707001a01b301ba01020000000c9f2ae309861480e9d7cd8d098c81bf8be306d5cdf2c4af038480bfd9a101e8e6d9b5c779f8ebe59937b6f6e89721a0fabec10b8afe94eb09f5c0b1e308da94b2ff03a795bba102f3b1bbd501fdf3a3c757000601b301a3bf9126bc918314a0f9f90ace9ba705bfb9a502f2b5ff018cd8a173f4b524e99f22c8bf168bf90a85b70688cf03acbd30000601b3019b1ea1210c9f06001a01b301ad01000508c2010ca32ae709861487aeb3fbd9098efde989d706d7e4e6d3f30384ffa3839d01e9b2e1e8ab7aa0d7e7b537c98580bb21abe9b3bd0b8ecde6bf09f8df97d708dd80b88303a89fdd9d02f4aae88101fec69eab51000601b601bbe1cd26c8d9f714a7c9950ad1d78b05c19f9102f3af83018d869d73f4b524f5a322c8bf1693950a88db0688cf03adc930000601b601af1ea1210ca306001a01b601a7010100000f9b02000cab2aef09861494b7ecd8f10994f6bd85bf06dc92cef2fb0386fce9d79501eacaf2cdf37af0afebed37eda1b18321c1c79db50b95ed89e709ff9ce3bf08e2d8c28b03aab4a19502f69dc0d901ffec93f35a000501b6014aeca6c526e1ebdf14b4e7cd0ad8ced305c4eae902f5a18b018de29573f4b5258dab22c8bf16a1cd0a8fa30688cf03afe131000601b601d71ea1210cab06001a01b6019a01000501b6019502000caf2af30986149afcc987bd0997f2e783b306dea9c382bf0387fbcd819101eb96fb80d77b989bee8937ffafc9a721ccb692b10b99bcdbbb0a82bbc9b308e5c4c78f03abbec39102f796ed850280bf8ed754000601b60184c98126eeb4d314bbb6e90adc8ab705c6d0d502f69a8f018e909173f4b52599af22c8bf16a8e90a92c70688cf03b0ed01d3e76ef93deb1ea1210caf3c001a01b60194010200000f8102000cbd2b81098614b1ed8caac709a2a5f9fc8906e5f9d9b8ed038bb7a8d48301eda198b2b57ca3d5f5eb38bee19ea521f2baabe30ba693b9a10a8de7ae8908efbed8dd03afa2ba8302fabfc89f0282e1bcb55a000601b601d9c1d3279ab3e914d2cc8b0ae89bd505ccf58f02f9c1dd018fb18373f4b525c3bd22c8bf16c28b27000701b601b4d702000601b601b11ea1210cbd06001901b6010f80010200000efb02000cc12b85098614b8b1e8d99309a5a2a3f9fd06e890cdc8b1038cb68bfdff01ededa0e5997ccbc1f88738d0efb6c921fda9a0df0ba9e38af50a918693fd08f2aadde103b0acdbff02fbb8f4cb0283b4b7995b000501b7014bf1e48f27a6fcdd14d99ba70aebd7b905cedafb02fabae1018fdeff73f4b525cfc122c8bf16c9a728000701b701b5e302000601b701c51ea1210cc106001a01b701fa0102000001070081000cc72b8b098614c298f39f8509a9dce2f6eb06ebb2fbdfd7038df4a0fcf901eedfadb1af7d87a3fbb138ec84daff228dcfd0990baf9ac5b30a95f4aceb08f6cce5a703b1fc8ef902fceef78d0284b0efaf0195b588a94c9697e927b9ea8b14e392910af0f18f05d1b3dd02fbf0a70190a3f973f4b525e1c722c8bf16d4910d809706f4f303b7b501f1ab7eb53ee31ea1210cc70bbf0a8b0983038101e701a5694d372321150f0b07050301130ef1010101ba00390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1471,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 176 0xef30200050601f10100050601eb0100051e01e3021701180c0c1813020313051803090b0210050200000ee11900051d01d90218100c0404130802050149010c050ed7020300000ecb1800050601b10100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e70100050601dd020100000dd502070102011918090e015415031739030210050dd302031e00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1471,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block91 (.nil))
      36 176 0x10c50200050601bd0100050601b90100050601b10201000010a50212080101062a181501010c22010101090301020206021605020000108f2500052001f9020308121816020f0205021817030908020301121500052a01eb0100050601d70100050601cd0100051e01c50214060703184816020e0306010805080410050200000fbb1900050601af0100050601a901000506019d010005060197020100000f81020100000efd02010f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1471,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 201 0xef5021f0110083c0505011918060a01020201010212050ef31900054701f10100050601eb0100051e01e3020a2617010827010b0d18090b0201010110050200000ee11900052301d9022306040a0d040f090810150101011818170212050ed7020300000ecb1e00050601b30100050601ab0100050601a50100050601a3010005060187010005060183020100000e810700050601f50100050601e90100050601e70100050601dd020100000dd50213370c1701010412210414050c050dd302031a00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1471,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block93 (.nil))
      36 193 0x10c70200050601bf0100050601bb0100050601b30201000010a70201030708103b0b0119170a07010402021800051e01108f0200051e01f9020813011206202601012c0a0304040701101300052c01eb0100050601d70100050601cd0100053d01c7020d04050101480d09010111011b0c0d01010112050200000fbd020f0305020f0802181806121818100501010212050fbb020300000faf3800050601a901000506019d010005060197020100000f83020100000efd02010f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1459,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2230 0xeeb02000cdb2b93098614cd9891f28d09aedcb6d6e306ef8885fbaf038fc9bcf2a101efdfa4c4c77dcaa5b699398abfc797229ff2f7c10bb5a6a7eb0a9badfce30984e8febb03b3e4d4a10381cdd4e90285bcb2c755000601b3018fc49527cefc8315849e9d0b829c8305d4b612000605cc0190f1a172fbb1269ddb22a4b316f89d0f000701b301bcf102000601b301c71ea1210cdb06001a01b301ea01000506fc010ce52b9d098614ddb2f0c8b309b68bbee6dd06f4bbd09891039283eaa29f01f19bf2faf97ead8bbaa739b7b3e0a922baebecff0bbea3f9d50aa3b2c0dd098bf78b8503b6bbc09f0383fd83d702878a8cf901949986954dcc9aab27ee91bd1594e4a30b8af1bd05d8f09b6a000501ac0191e39f73b3af26bbe522a4b3178aa30f000701ac01bfcf02000501ac013ff91ea1210ce507001a01ac01dd01000601ac01f92bb1098609c4e9cf86d106ffa2e4d1d50396f8c5829b01f4958fe7dd7ff2d7c2c33a919c92cd22f0ddd7fb0bd09f9da90ab3bbc8d1099a93a49903bbe9989b0388dbe1b3028aa5c1dd7985b5934e000501ad0185adfb03000901ad018ce9ff03000501ad0193c79b74e7eb26f7f922a4b317aeaf0f000701ad01c58b02000601ad01dd2299200cf906001a01ad01c30100050795010cff2bb7098609c99fbaa9e70782c1ddfcc30398b593b8cd01f586a5a1fb0180adfb91e53aac95888b2380f384ed0bd5d181cf0ab8a4d7e7099eb5abdf03bdb6f2cd038a91e3f5028ba0f7fb79bdc29550000501c00196feed03000901c0018f98c903000601c0018bcd759dfd2789ff22a4b317b9990e000701c001c6dd02000501c00140fb2299200cff07001a01c001bb0101000016281e0901181138080e000704b2010eb702000d832bbb098609cc98d796cb0784d6aeeeb70399b2f2b29901f5d1de9e8f0180d5bdc6d13abe90abdf238bd6cdb90bd99cef930abbc08ccb09a1a1b0e303bec08499038b8b90a1028bf39c8f79e2f5c154000501b001a2dfb903000901b00190e2a503000601b001b99975c28927968322a4b317c0b50e000701b001c7e902000601b0018f2299200d8306001a01b001b6010200000eb502000d852bbd098609cdd5a5ccfd0785e0d7a7b10399f1e1eeff01f5f7badc990180e99ee1873ac78dfdc9239188b1df0bdb82e5f50abd8de6fd09a2d7b3a503bf84ccff038bc7e6b7028c9cae9979f5cf9745949cbd26a8cfdf12ee9f8509f0cd9b0591c79302d8f2930194cfff75d48f279c8522a4b317c4830181000701a401c8af02000501a40141992299200d8507001a01a401b401000609ad019d2bd509860792dcbcd2e9039fe49bc8c701f9bc90c5910182d6ad9e8f3bb2f1d3c123d1dde5a70bf0c9f78d0ad0b2a3d531000601d401c5bbb6c704000701d401abe0c303000901d401de80d30cfab18d07000501d401c4a4d50196e1c70185b3bf5b81a127e49d17efab14000701d401cef702000601d4019122991e0d9d06001a01d40197010100000a010202180111073009220516010101100000001f130901182b0202190b0d0a020702020101122c000a0a84010da12bd909860794f18dc4dd03a0e1fac29301fa87c9c1a50182fdefd2fb3bc4ecf79523dcc1adf30bf495e4d10ad3cdd8b932000601a401c6c4c89304000601a401c2e6c3bf04000901a401e5be8f03000a01a401adb901978f930185dbeb5b81a127f0a117f6c713000801a4018301000601a401a522991e0da106001a01a4019301000601a401a32bdb09860795fbb5fdd703a1a0e9fef901faada5ffaf018391d0edb13bcdeac8ff23e1f392990bf5fbdbb30ad59bb2eb31000601a401c78990f904000601a401c383f4fd04000901a401e99ced03000901a401c5f1eb0197a5f90185f0815b81a127f6a317fa9514000701a401d0c902000601a401af22991e0da306001a01a4019101000606a901ad2be50986079baf809ab903a3db97aef701fbe9f4b5e10183f4b6f1bf3bfadee29123fcec87d70bfef9ad9d0add9ff6e531000601a701c9dffcf704000601a701adcbb38b04000801a70118fbf6c304000901a701c8c7e5019897f70186d4ef5b81a12894ad188c9b14000701a701d3a702000501a70142e122991e0dad07001901a7010e85010100000df902000db92bf1098607a1ecf2f09503a6d4b49bdb01fdcc9faa9d0184eafe90833cb0d0cd8d249d96e1bb0c89dcf5e90ae6f295913c000601a501ccfbb1db04000601a501aee7b59f04000901a50192aef703000901a501cbe2910199a0db0187cdf35b81a128b8b918a1ef14000701a501d6cb02000601a5019d22991e0db906001a01a501f801020000010700810df702000dbb2bf3098603a793a3d8c101fdf1fbe8a70184fedfaab93cb9ce9ef724a2c8c5e10c8bc2eccb0ae8bfefc339000601a101cdbffac104000601a101af81b5cd04000901a101968dd503000901a101cca6c30199b7c10187e2895b81a128bebb18a5bd14000701a101d79102000601a101a722991d0dbb06001a01a101f6010200000ded02000dc52bfd098603a9cdd188bf01ffaeca9ed90185e1c5aec73ce6c2b88924bdc1bb9f0c94c0beb50af0c4b3bd350006019801d096e6bf04000701980183b7b3030009019801a8e7ab030009019801cefcbd019aa9bf0188c6f75b81a128dcc518b7c3140007019801d9ef02000501980143d922991d0dc507001a019801ec01020000000dcd2c8509860280c5bc97810186b0ca989f3d8ab8ffb124d388ccb70c9bd899bd0af6fb9d852c0006018c01d2a989d7040006018c01b0ebb8eb040009018c01b7e2a3030009018c01d18e85019b84d7018997cf5b81a128f4cd18c5fb140007018c01dc87020006018c018122991c0dcd06001a018c01e3010005018c010dd32c8b09863da5b1f4ef24e39df9a90ca189fde30afbe4ac9b088dafab9303d3f6e48902d9e58eb101b1b9b9f55ea79b9931b3828719c2febd0dbcbadf06a4dfd703d2db9b019bc9890189d4915b81a12986d318d0e50d809706edd703ddd901efaf7db1449f22991a0dd30bb30a8b0983038101e701a5694d372321150f0b07050301130ddd0101018900370101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1459,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block95 (.nil))
      30 2381 0x130557010102021f0f03130502010e0f000704de010fe102000c8d2ac5098620d8cccf86fd13cee195eacb08f5a0c48dc506c4f5dcce9902fcb5c1af9701e4a08dcfc177c7d6afdf36ac9bcff120cdddaff70aef9f8ffd09dcd7b7c508cdae9cad039ef2bd9702ef8fb48f01f8f7f1c15b000601c001b6a48325dbeea5148395bb0abecea505b1d8f302ee95ad0189f89772fbb124b38d22a4b315ebbb09f6d50688cf03a7c730000601c001c11ea1220c8d06001a01c001e001020000010700810fdb02000c912ac9098620e3b3e3c0c113d59f88c0a708f899e0faa906c78aadc08d02fdb3a0a8e301e4ebc6cbd577ef98e4cb36be96f3c520d8c0f8c30af2eafdc109dff2eca908d09aa1b1039ffbcee302f088e0bb01f9ca95d564000601bc01cec6bf25e8aa891489e4d70ac28a8905b3bcef02ef8eb1018aa5e372fbb124bf9122a4b315f2d709f9f90688cf03a8d330000601bc01d51ea1220c9106001a01bc01da01000504cd01d102000c972acf098620f3cec296e713defbf4c0f108fccfcc9dbf06caa9a6eafb02feefeedf9501e5dcdc85f378aabcb3ed36d98fe98320e8d6a5b50af89ce1e709e4dbfbbf08d4bca8f703a1c9a99502f1bee2fd01fac5cbf35a000501db0149f2fa9925fb83df1493dbc10ac7a3df05b692e902f0c3f7018aea9572fbb124d19722a4b315fdc109feef0688cf03aaa531000501db013cf31ea1220c9707001a01db01d001020000060304020f0c180808080f093c0d0e000000412f020105181e06020801020c24000a0fdc010c9f2ad7098613ebf7d9eca90982c285f78706ced2c8cee30380ebacd2ad01e6f3cdfe9b78f9c19dc536fd86b0ab20fe9db6cd0affb4bcef09eb92e58708da94b2ff03a3dbccad02f3b1bbd501fbea949b51000601b601a3bf912693fba714a0f9f90ace9ba705b9dae102f2b5ff018bc5ad72fbb124e99f22a4b3168bf90a85b70688cf03acbd30000601b6019b1ea1210c9f06001a01b601c3010005078b01bd02000ca32adb098613f2b5ccc2850985bba2e3eb06d0e799c0d70381e98bcbf901e7bf86faaf79a183d2b1378f81d3ff218980ff990b8380aab309eeae99eb08dd80b88303a4e4ddf902f4aae88101fcbcb8af54000601b601bbe1cd26a0b78b14a7c9950ad1d78b05bbbedd13000508be018bf2f972fbb124f5a322a4b31693950a88db0688cf03adc901d3e76ef93daf1ea1210ca324001a01b601bc01000501b601b102000cab2ae3098613ffb1b1edbd098baddcbdb306d590bba4bf0383e4c9bf9101e8d5f8f2d779f088bc8937b2f89ba7219ec890b10b8a9885bb09f4e583b308e2d8c28b03a6f7819102f69dc0d901fde180d754000501b6014aeca6c526b9aed314b4e7cd0ad8ced305bf86d502f5a18b018cce9172fbb1258dab22a4b316a1cd28000701b601afe102000601b601d71ea1210cab06001a01b601b001000501b601ab02000caf2ae709861485efa4c399098ea6f9aa9706d7a58c96b30384e2a8b8dd01e9a1b1eeeb7a97caf0f537c4f3befb21a9abd8fd0b8de3f2ff09f880b89708e5c4c78f03a88092dd02f796ed8501feb3a4eb54000601b60184c98126c5eab714bbb6e90adc8ab705c0ead102f69a8f018cfbdd72fbb12599af22a4b316a8e927000701b601b0ed02000501b6013deb1ea1210caf07001a01b601aa010200000f9502000cbd2af50986149cc7f5ef9b0998cf9ea6f506deeda7a58903889ab4e2a701eba9b9a1b17ba1f3a9ef3883e2fbe121cf8897870b9aadb2ad0a83a0b0f508efbed8dd03abe090a702fabfc89f0280d3a3b15a000601b301d9c1d326f1bbd514d2cc8b0ae89bd505c788c302f9c1dd018e9ba772fbb125c3bd22a4b316c28b27000701b301b4d702000601b301b11ea1210cbd06001a01b3019401000602e901c12af9098614a385e8c4f7099bc8bb93d906e181f896fd03899893dbf301ebf4f29dc57bc9b5dedb3895de9fb521d9ebdfd30b9df99ff10a86bbe5d908f2aadde103ace9a1f302fbb8f4cb0281a5c7c550000501b6014bf1e48f26fdf7b914d99ba70aebd7b905c8ecbf02fabae1018ec8f372fbb125cfc122a4b316c9a728000701b601b5e302000601b601c51ea1210cc106001a01b6018f010100000f8702000cc72aff098614ace2d4c5c1099ffea6b6ef06e4a0f1c1eb038ad4e292a501ece687d7e37c84d9adfd38b0d794f321ea818cc50ba3ab84970a8ba4f4ef08f6cce5a703aeb6fca502fceef78d0282a0fde35a000601b3019697e92790d18f14e392910af0f18f05cbc2b902fbf0a7018f8da572fbb125e1c722a4b316d49127000801b301b501000601b301e31ea1210cc706001a01b3018601000505e1010cc92b81098614b081cdf0af09a1baf4eda106e5ab99fae5038b93d1cf8b01ed8be495ed7c98bac8b338b9d4e6dd21efb2f0eb0ba590faf90a8cf2cfa108f882e7e903aefbc58b02fdabcda30282ca8fed51000601b301a2a9872796ef8114e6b9df0af2cf8105ccb4b713000601b301a48b72fbb125e7c922a4b316d7df0e000701b301b7fb02000501b3013eed1ea1210cc907001901b3010f8302000601b301cd2b85098614b6bfc0c68b09a4b491da8506e7bfeaecd9038c91b0c8d701edd79d92817cbffcfd9f38cbd08ab121fa96b9b70ba8dce8bd0a908e848508faeeeced03b084d6d702fea4f9cf02839cb48150000601b301bacbc327a3aae514ed88fb0af68ae505ce98b313000501b3018fd1d772fbb125f3cd22a4b316defb0f000701b301b98702000601b301811ea1210ccd06001a01b301fd01010000000cd32b8b098614c09cacc6d509a8e9fcfd9b06eadee497c7038dcdfeff8901eec8b2cc9f7cfba0ccc138e6c8ffef228aabe6a90bae8ecce30a94f7939b08ff90f4b303b1d2b18902ffdafc91028497ea9f57000601c801deff9d27b684bb14f6ffe50afba4bb05d0eead13000601c801968972fbb12685d322a4b316e9e50e000701c801bad902000601c8019f1ea1210cd306001a01c801f5010100001e090623100a070103040a10000701bb010ef302000cd52b8d098614c3bba5f1c309aaa6cbb3cd06ebe98cd0c1038e8ceebbef01eeee8f8aa97d8f81e6f738efc6d1d9228fddcacf0baff4c3c50a96c4edcd0980c6f6f503b296f9ef038097d2a70284c0fca901949986954ceb90bb27bca2ad14faa7b30afd82ad05d1e0ab02d8f2930190acef72fbb1268bd522a4b316edb30d809706edd703bb9f01efaf7db13fa91ea1210cd50bb30a8b0983038101e701a5694d372321150f0b07050301130ef2010201b400350101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1459,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xf850200050601ff0100050601f70100051e01f502020101021b0e1a0180182e01020c050ef31300053101ed0100050601df0100050601c50100050601bd0100051f01b90271040102290b041011041a1801190e050eb7020300000eb51a0005060199010005180195021e017811063403060b020a050200000e93020100000e871900050601fb0100052501f902081418182c01031811020203070208040101010114050df7020300000ded2000050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1459,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block97 (.nil))
      37 205 0x10d70200052301d3020501011304012918060118180c0208010101120510d11800052b01cb0100050601bf0100050601a702010000109102060b071404183b0d15030f0205030e05108f0203000010832000053101ed0202020119187e0b0e1112040414030e1100053901e3020f0218050220231d141d0a050fe1020300000fdb1600050601d30100051e01c5020f2618070a071816010102060403020810050200000fbf1900050601b30100050601ab010005060197010005060191020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1459,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 193 0xf85020100000f810800050601f70100051f01f50218222617012c03030806030203010e050ef31400052f01ed0100050601df0100050601c50100050601bd0100051d01b902280a11070b242d04020e08010c050eb7020300000eb71800050601990100051e0195020e120610201302020107320b0101010210050200000e93020100000e871f00050601fb0100051f01f9020604033f09040b06030d0a1918010e050df7020300000def1a00050601e5020100000ddf02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1459,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block99 (.nil))
      37 230 0x10d70200052101d3020f070f0a0118110401010c2302021007100510d11600053101cb0100050601bf0100050601a702010000109102121e050318181601010809071802040e020101011405108f0203000010832600054e01ed021a180e11110d04061918090b01010102101300054c01e3024a24080303350504030202040c050fe11200051901dd02100305090f1a171207180f0918010e050fdb020300000fd31a00051c01c5020f07011d390405140402150309100e050200000fbf1700050601b30100050601ad010005060197010005060191020100000f8902010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block96 (.cons rankEight1155Head1291component_01Block98 (.nil)))
      26 2018 0x10f90200050601e30201000010df020f021f15180c030b151c11080c0510dd02031a0005010108038e01f702000bbf29f709861f85f180a58f12d0aa99e38908bbe4d1c4a7069ae3b3a18302e9a1c5ec8d01d8e0f6dabb71c587a9a533cdf7d8cb1efbc7e8ad0aa997f88f099e80f2a70895f3ba9f038a80a68d02dcd193b501ecb3b0bb6bbaa1d545dd83f123e8e0c713828cd909fb80c7058efbc172000501bb0182ff8d67d9bd22c8bf22a4b314ded909b6d70688cf03929d18000601bb01bb1ea1220bbf06001a01bb01f6010005038e01e102000bc92a8109861fa0f2f3b4f912e0c4f8b9af08c393d9d4a106a096fdbde502ebdbf39c8b01da9dc590ed72a7edadb333faebf1dd1f96c0ddeb0ab295c9f909a685b6a1089d81c6e9038cd7928b02df80c2a301ee818aed6c97e2834699da872487f6811392d2df0a83d6810593b5b772000501d30183f18b68b3db22e6c922a4b314f0df09bef10688cf0394fb18000601d301ed1ea1220bc906001a01d301e00100050c9801010418170f140d011817010c08040110100008038801dd02000bcb2a8309861fa6a6bdd1db12e3e3f1e49d08c4d0a88ad306a1a1a5f6df02ec9ae2d8f101dac3a1cef772bbcec7e93483e9c3c71f9bf2c2910ab3fbc0db09a7d390d3089eb7c9ab038d9bdaf102dfbd98b901eeaa9cf76caabbd946a5eba5248e93f31395faad0a85b3f30594a7b572000601bb0187f168c5e122eccb22a4b314f4ad09c0c30688cf0395c117000501bb0139f71ea1220bcb07001a01bb01dc010005038801d502000bcf2a8709861fb18dd28b9f12eaa1e4b9f908c7c9c4f7b706a3b5f6e8d302ed98c1d2bd01db8edacb8b72e390fcd53495e4e79b1fa6d68add0ab7c7ae9f09aaeec5b708a1a3ceaf038ea4ecbd02e0b6c4e501eefcc18b6ccfef8546be8de1249acfd7139cc9c90a88efd705968bb172000601cd01b5bd68e9ed22f8cf22a4b314fbc909c3e70688cf0396cd17000601cd018b1ea1220bcf06001a01cd01d401020000024706180b24011305010a100008068001d102000bd12a8909861fb6c19ca88112edc0dde4e708c98693ade906a4c09fa1cd02edd7b18fa301dbb4b7899572f6f2978b349ee2b9851fac87ef830ab9ada58109acbc9fe908a2d9d0f1038ee9b5a302e0f39afb01efa5d3956ce2c8db46ca9eff24a0edc9139ff1970a8acdc90596fdaf72000601bb01cca368fbf322fed122a4b314ff9709c5b90688cf03979317000601bb01951ea1220bd106001a01bb01d001000501bb01c902000bd52a8d09861fc1a8b0e1c512f3fed0bac308cbffb09acd06a6d4f093c102eed59088ef01dbfff085a9739eb4cbf734b0dddcd91fb6ebb7cf0abcf992c509afd7d4cd08a5c5d5f5038ff2c6ef02e1ecc7a701eff7f7a96d87fc8746e2c1bb24ada9ad13a6c0b30a8e89ad0598e1ab72000501bb0184f9ef699fff238ad522a4b31586b309c8dd0688cf03989f18000601bb01a91ea1220bd506001a01bb01c801000504c601bd02000bdb2a9309861fd1c38fb7eb12fddbbcbb8d08d0b59bbde306a9f3e9beaf02f091debfa101dcf185bfc773d9d89b9934cbd6d2971fc780e4c10ac2aaf6eb09b4c0e3e308a9e7ddbb0391c0a1a102e3a2c9e901f0f3adc76dc089894786f59524c0838313b0b79d0a93a383059bb7a572000501b90185bea169d691239cdb22a4b315919d09cdd30688cf0399f118000501b9013ac71ea1220bdb07001a01b901bc01020000000be72a9f09861ff1f8cce4b713919594bca108d9a0f2848f06b0b1dc948b02f38afbac8501ded3b0b48374d09fb9dd3581c8bd931fe7abbea50acd8ebfb709be93828f08b2abecc70394dbd68502e68eceed01f2ea9a835d000501d20147cfdcc924e5b6af13c4a4f10a9dd6af05a0e39914000501d20186c7856ac2b523c0e722a4b315a6f109d7bf0688cf039d9518000601d201831ea1220be706001a01d201a5010100001f03171b0a0e0f0201031b2b050113000803a201108f02000bf32aab09862092ae8a918313a4ceecbdb508e28cc8cabb06b6efcee9e702f6849898e901e0b5dba8bf75c6e6d8a135b7baa88f2087d698890ad7f2888309c7e5a0bb08baeffbd30397f78ae902e8fad3f101f4e186bf5b000601bc0198c3fd258ae9db13d892c50aa889db05a68f8d13000501bc0187cfe96baed923e4f322a4b315bcc509e1ab0688cf03a0b918000601bc01bf1ea1220bf306001a01bc018e01020000108102000bfb2ab3098620a7fcb3848b13b1cad1e8ed08e7ff82a48306bb98f0cdcf02f7ffd68c8101e1cccda0e77695ebc1f935dbb0efb7209d9da9a10adf89e38b09ce9c8a8308c0c885db039a89ae8102eaedacc901f685cee760000501e50148c988f525a3e1a313e5b0fd0aaf81a305a9d78502d8f2930188ab816bf6f123fcfb22a4b315cafd09e7f30688cf03a2d131000501e5013be71ea1220bfb07001901e5011080010200000405160c0e181304190e040116040301100000001e0f21061213010201012d1802020e29000a01c0010c872abf098620c8b1f0b0d713c584a9ea8108f0ead8eaaf06c1d6e3a3ab02faf8f2f8e501e3aef895a3778cb2e0bd3691a2dab320bdc883850ae9edabd709d7eea8af08c98c94e7039da4e2e502edd9b1cd01f7fcbba301949986954991f0a925c994cf13f99ed10ab9b4cf05af82f902ecdfe70189b3e572fbb124a18722a4b315e0d109f1df0688cf03a5f501d3e76ef93ca31ea1220c870bb30a8b0983038101e701a5694d372321150f0b07050301130feb010101b6002b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block88 (.cons rankEight1155Head1291component_01Block87 (.cons rankEight1155Head1291component_01Block85 (.cons rankEight1155Head1291component_01Block83 (.cons rankEight1155Head1291component_01Block90 (.cons rankEight1155Head1291component_01Block92 (.cons rankEight1155Head1291component_01Block94 (.nil))))))))
      19 1736 0x10cb0200080a0110c9020104000807ca01c92a8d09861fc1e6f9d09d12f4a495e3ab08cc90b8b8e506a6e1b1f6b902eedae892f701dc83a4f1e173a099b5bf34b1c5de911fb7a9ebd70abd8df99d09afeaa2e5089d81c6e9038ff8e0f702df80c2a301effbd3e16d89d4cf4699da8724adf1c51392d2df0a83d6810598ebd36e000501b80184fbf768b3db22e6c922c8bf14f0df09bef10688cf0394fb18000601b801ed1ea1220bc906001a01b801c7010103000607e2018f09861fc7a09bf78712f7c6c3fad108cdcecdb7df06a7ecebfe9b02ef9a99e7f501dca9a98b9373b48fb6cd34bacceaa31fbce1a6950abef5e28709b1b9d5df40000607e20190bdf1f504000607e201f0a591936d9cc1fd08000507e201b495ff03000907e20199dec903000601b80192f502000707e201c8bf02001807e2011a01b801c301010300060898019309861fd292e0c4db12fe8ba0a99d08d0caf7b5d306aa83e08ddf02f098fd91f101dcf5b1bdf773dbfbb8e934ccdb82c71fc7d09b910ac2c5b3db09b4d8bbd340000608980191c893f1040006089801f0f88bf76dc29cd9080005089801c0def30300090898019bc4b503000601b801c0f1020007089801c8bf0200180898011a01b801bb010103000608c6019509861fd7cc82ebc51381adcec0c308d2898cb4cd06ab8f9a95c102f0d8aee6ef01dd9bb5d7a973eff1b9f734d5e28ed91fcd87d5cf0ac4ad9cc509b6a7eecd40000608c601928da4ef04000608c601f1a1c9a96dd58a8708000508c601c783ad03000908c6019cb7ab03000501b80185d7ef03000708c601c8bf02001808c6011a01b801b701000708c6010603ba01bec7b9991387f2aaef8f08d585b6b2c106ada68ea58502f1d79290eb01dde7be8a8d7497ddbc9334e7f0a6fd1fd7f6cacb0ac7fcee9909b9c6d4c13b000608c6019397c6eb04000608c601f1f4c48d6dfae4e308000508c601d3cca103000908c6019e9d9703000601ea0185eb02000708c601c8bf02001908c601bf01001d03ba011801010a250121060402010117022005020402020101160000000a0905131c15180101012e02041628000c05a401db01000505a401f2eaaeadd71391d9b5b58108d9bff5afaf06b0c8bcbcab02f395a78fe501ded9cad6a374d3bfbfbd358385cbb31fe89cfa850acdb4a8d709beb4edaf08a9e7ddbb0394e6f9e502e3a2c9e901f2f0fca36eb3aced4786f59524e6b9cf13b0b79d0a93a38305a0f5f902dbdd9f0186cae569d691239cdb22c8bf15919d09cdd30688cf0399f10185000603be01c71ea1220bdb0bbf08001905a4011306dc010b03d401cb2a9909861fe2daffebc1138883b38da708d58d979da906adabe6af8d02f1d9dd89e301dde984d2d57498c5bdcb34e89fcac51fd892f9c30ac886a8c109b9cf8fa9089eb7c9ab03939aafe302dfbd98b901f1f69cd56dfbc79b46a5eba524d3ed891395faad0a85b3f3059ea1ef02dec8ab018686e368c5e122eccb22e6c914f4ad09c0c30688cf0395c1018b000501ee0139f71ea1220bcb07001a01ee01af010100000e2701181602110402010b0d090a050208040a011400000063130a0d031803110301170130090e02102e000701ea01010700810000000bcf2a9d09861fedd781f4cd138ecde7c5fb08d88c8c949506afc4cd97a902f2d9aedc8701deb5cf9dd174c0d495cf34fabdc4811fe38ba8e70acbd98dcd09bcf0de9508a1a3ceaf0394a5ca8702e0b6c4e501f2c9dfd16ea1c2df46be8de124e0c0f5139cc9c90a88efd705a089a302dfc1af0186b58768e9ed22f8cf22e6c914fbc909c3e70688cf0396cd0193000601e6018b1ea1220bcf06001a01e601a701010000030601020101144d1844020209020b321a17120000000b0d0d0b030f0908071f02180c250e2a000a02f7010bd12a9f09861ff39582f9931391f381e2a508d9cbc6cfcb06b0d180cbb702f39997c59901dedbf4c38f74d4dbc1d13583ccc0df1fe8c7c0b90acdc2c09309bec1c5cb08a2d9d0f10394eb979902e0f39afb01f2f3c18f6eb4c0c146ca9eff24e6eaeb139ff1970a8acdc905a0fcfd02dffdf10186cc9968fbf322fed122e6c914ff9709c5b90688cf039793018c000601b801951ea1220bd106001a01b801a301000501b8010bd52aa309861ffe9185829f1398bdb69af908dccabbc6b706b2e9e7b3d302f498e997bd01dfa8bf8e8b74fcea99d53595eaba9b1ff3bfefdd0ad195a59f09c1e394b708a5c5d5f50395f6b1bd02e1ecc7a701f3c7848b6edabc8546e2c1bb24f3bed713a6c0b30a8e89ad05a2e4b102e0f6f50186fabd699fff238ad522e6c91586b309c8dd0688cf03989f01d3e76ef93aa91ea1220bd50bc90a8b0983038101e701a5694d372321150f0b0705030113109b010101b5001b0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_01Block102 (.cons rankEight1155Head1291component_01Block101 (.cons rankEight1155Head1291component_01Block100 (.nil))))
      10 44 0x10f90200050601e30201000010df0202010b0501971202040118180511030e0510dd02031d00110101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1291component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1291component_01Block103

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2_H4_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] 1455 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1291component_01_closed
