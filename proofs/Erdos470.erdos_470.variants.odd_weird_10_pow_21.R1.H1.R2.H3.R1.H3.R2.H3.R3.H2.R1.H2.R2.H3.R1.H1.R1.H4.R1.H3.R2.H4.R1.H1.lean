import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1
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
  private theorem rankEight1155Head1231component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2185 0xea72b87098613dfaafab4c908fce4fdbae706cab8fe91c302fef6ff93cd01e5e0ffbefb78acdb94e536da92958b20e9a4bfed0af8b6eacf0aa1fbf68309d9aeac9b03b5fed281039de4e48901bbdaeca577b9e7e93b8eb2ef5a000502df0188a18f03000d01b30191cf8161f3992b83a71ecf9712b8a30bddff0692e102e4a501d6c91b000601b001210ea703001a01b001b7010009048b01a302000eb72b9709860986e9f5b2f706d1e7a2f2930382a3a790fd01e7e1fdf0cb79b3a9c7953797aa94db218dffd99d0b84d59ddf0aadb9ced309e49ae9eb03b9e8c4f103a1b3cdf901bdace6d571eb95a13bd0c1ff56000502d801a1cc9703000d01ac0192f1f156e3ed2bb3b712ccf30cb2eb0699d102e4a501d8b91800080b9701b701001a01af01a2010005048e019102000ec52ba50986098fce9eac8506d89fe386d903859a8a8ed701e9c2ecbc817aa98e939f37ccef94b121ae8fbfb70b8fafeabd0ab7bfcc9909edd9dfe103bd9599b303a4c8cacb01bee4c1df79b4a9eb3c8aaf9d5600050dff01ac85fd03000e01ac0180b361f3992bddc51ecf9712def90cb2eb069fd314000501ac018b01000801ac01c501001a01ac0190010006048e01cb2bab09860993b08ba98b06db8190eaf70386bad98dd901eaa39beecf7adbcbc69137e3e8949f21bbf1d8f90b93fb9dd30abbe6ddb709f1e2b6ef03beccf4bd03a5f692a501bfb39fd17388f9ad3ca394f352000501b301b891ab03000e01b301bdbd61f3992befcb1ecf9712e6d70cb2eb06a29d02e4a501dae51a000801b301cb01001a01b301890101000001070081108502000ecf2baf09860995f1a9a78f06dcecda838b0387a5e38d8501eae3bbbb837afd9f92dd37f38e949321c588bfa50b9782eab70abed693cb09f4bdc6a303bfc7b19903a6e9ece101bfe7de9d73a8c0c93cb3d8d760000501af01bcd2af03000e01af01e69961f3992bfbcf1ecf9712ebeb0e000b01af01a101000801af01cf01001a01af018401020000108302000ed12bb10986099791f8a69106dde2becf950387dba88cdb01eb83cba19d7b8e88f98337fae1948d21c9d3f2bb0b98c6d0e90ac08deed509f5eb8dfd03c084cfc703a7a3d9ff01c081fdc373b8a4973cbbfac95c000501ac01bef2f103000d01ac0194fac761f3992c81d11ecf9712eeb50f000b01ac01bf01000801ac01d101001901ac01108202000508d1010ed52bb509860999d396a49506dfce87e7a90388c6b28c8701ebc3eaedd17bafdcc5cf388a87948121d2ead8e70b9bce9dcd0ac2fda4e909f8c69db103c0ff8ca303a897b4bb01c0b6bc8f73d7ebb33cccbead53000501ac01c3b3f503000e01ac01a3a361f3992c8dd51ecf9712f3c90e000a01ac01dbfb02000801ac01d501001a01ac01fd01000601ac01d72bb70986099af3e5a39706e0c3ecb3b30388fbf78bdd01ebe3fad3eb7bc0c6abf53891da93fb21d7b68bfd0b9d9283ff0ac4b4fff309f9f3e58b03c1bcaad103a8d1a1d901c0d0dbb573e7cf813cd4e09f52000501ac01c5d4b703000d01ac0195b7d161f3992c93d71ecf9712f6930f000a01ac01dc9902000801ac01d701001a01ac01fb0100050799010ee12bc1098609a196f09ea106e590e3afe5038b87d08a8b01ed84c9d2ed7c94d7abb338b7f993dd21eeaf8beb0ba4e583f90acbcbc7a50a80d7cbcd03c3eec2b703aaf2c3ef01c1d3f7f374b6c1874f000901d601d0f78103000d01d601969db761f3992cb1e11ecf971383850f000a01d601ddaf02000601d601200ee103001a01d601ef010100002a180909064821030b01111f030e0701100000001c0303010118130326070301191404170101122c000b01ce01ed2bcd098606ead3bef8a1038dc8ee888f01eec5a8b8897cf9d2919738e5eb93b92289f3beef0badfbeaa50ad499e9e10a88e8f9e903c6ddf8cb03adcdd3a301c2f1b3d7759596db48000901ce01deba8d03000e01ce0197cb61f3992cd5ed1ecf971392c10e000a01ce01dee302000801ce01ed01001a01ce01e101010000140d022308060513182f16040c0000003b02151b020219110106150201010e24000a06ae010ef32bd3098606edb4ecdcbf038ee9bd879101efa5d7ead77dac8fc48938fce493a72297d5d8b10bb2c79dbb0ad8c0faff0a8cf1d0f703c895d3d503aefb9afd01c3c091c975c4c1c549000901a901e59bd303000d01a90197d4d561f3992ce7f31ecf97139a9f0f000a01a901dfbd02000801a901f301001a01a901db01000503e901d502000ef92bd9098606f0969ac0dd03908a8c869301f086879da57ddeccf6fb3993dd939522a5b7f1f30bb792d0d10adce88c9d0a90faa88503c9cdaedf03b0a8e2d701c48eefbb75f3ecaf4c000801a00110ebfd9904000d01a0019891df61f3992cf9f91ecf9713a1fd0f000a01a001e09702000601a0011f0ef903001a01a001d401000503d8010f8b2beb09860393ebf9839901f2a795b58f7ef6858fd139d8c892df22cedebeb90bc4f4ea930ae9ddbff70a9d94adaf03cdf4bffd03b4b1b9e501c5fb89917781eced43000901a00180a1eb03000e01a001c8fd61f3992db08b1ecf9713b9970e000b01a001a501000801a0018b01001a01a001c101010000000f8d2bed09860394a1be82ef01f2c7a59ba97f86eef5f739e09b92d922d3a9f1cf0bc6b8d0c50aeb959b810a9ec1f58903ceb1deab03b4eba78301c695a8b77791d0bb49000901980182c2ad08b4f39307000901980199ddab61f3992db68d1ecf9713bbe10cb2eb120007019801e2c30200060198011e0f8d03001a019801bf010100000faf02000f9d2bfd098601808dbda8a73a9db392a922f8858aff0bd2d783d50af6d2f3d106f3b2bacb03d29bd19b02a6bbbe9901c7e7a2e7788fedab3af2a6851ae2bfeb1194c6bd08bd81bd03e9bffd02a5d9cb019b809b61f3992de69d1ecf9713d0b10994b9068feb02e4a501d5e36ffd32f31ec51c0f9d0a9709cf0983038101e701a5694d372321150f0b07050301130fae0102019b00370101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block0 (.nil))
      29 2026 0x107008111db02000dbb2a9b09861efbe2de9ac312caa1d28ff508b983d3effb0698e0c685a702e8abf1a5a901d89aaaafff71a08a80e133bd9097cf1ef1bcf4c90aa5e9d1c309d4bbbfe70990928c9f039c93eacd0385b0d9b501b0d6f28f70b3fa9563000909880187f38d03000e01b80183cd61f39928bebb08000701b80185b302001101b801bb01001a01b801da01020000000dc52aa509861f92e3b188bd12d888b7858b08bfa6deeb85069dadbd81d902eab7caa3d701d9baf9af8171f49b809f33e3af97b11f88b5f4b70aadbcd1bd09dbd287990996f5f2e1039ec682b30387d1fbcb01b1d4eedf7187baeb3b9ca4f565000501bc0193acfd03000d01bc0189e9b361f39928dcc509000701bc018dcd02001101bc01c501001a01bc01c901010300060dcb01000dcd2aad09861fa5978cfa8512e38dee968308c4a99ae78d06a184cfb28102ec8ddea2af01dabbb8c7e972b7c299b73481fb97991f9ae3c18f0ab3cbeb8509e1b0f3c1099cac91c903a0bafbeb0389b9b0c301b2bdebf771caa1e33bbfa3fd60000501b8019cf2c503000e01b801baeb61f39928f4cd08000701b801949502001101b801cd01001a01b801bb0100050fa2010dd32ab309861fb2fdf1ef9b12ebb1f7c2dd08c88b87e49306a3e5fd969f02edaeada1b101db9be7fab772e9ffcca93498f497871fa8c5dad10ab8979e9b09e5d884df09a0b4e8d703a1f2d6f5038ae6f89d01b38cc9e971fcaefd3bd9c3a35f000501b501a486db03000d01b5018af7f561f3992986d309000701b501998b02000f01b501220dd303001a01b501b10101000011a902000dd92ab9098612f3d680efb708cbecf4e19906a6c7aafabd02eecefca0b301dbfc97ad85739cbcff9b34afed96f51fb6a7f4930abce2d1b109e9ff95fd09a4bdbfe503a3aab1ff038c94bff701b3dba7db72aebc973bf3e2c962000501cf01ab9af103000e01cf01b4ff61f3992998d908000701cf019e8102001101cf01d901001a01cf01a8010200000e1909140301040e1c01300104020f0102011218000701d901119f02000ddf2abf098612fbfa8a9c9108cfcee1de9f06a9a8d8dedb02efefcb9fb501dcdcc6dfd373cefab28d34c6e696e31fc48a8dd50ac1ae84c709eea6a79b09a8c696f303a4e28d89038dc287d101b4aa85cd72e0c9b13c8e81ef5d000501d801b2af8703000d01d8018bf28961f39929aadf09000701d801a2f702001101d801df01001a01d8019e010200000d02180343030119090f110502010e000000150102181131011d240d0a22000b04c601f12ad109861394e6a6a29f08daf4a8d5b106b1cce28bb502f3d1b89cbb01defdd4f7bd74e6b2cae3358bd196ad1fedb0da9b0acf909e8909fb9bdaf509b4e09c9d03a9899ea70391cadedf01b6969fa373f6f0ff54000901b501c7ebc903000e01b501a9a761f39929e0f108000701b501b1d902001101b501f101001901b501118302000504c601fb02000df72ad70986139d8aafcef908ded695d2b706b4ae8fefd302f4f2879bbd01dfde84aa8b7598effdd535a2ca969b1ffb92f3dd0ad3dbd19f09ffc2ec9309b8e8f3ab03aac0f9b10392f8a6b901b6e4fd9574a8fe9958000901b501ceffdf03000d01b5018de6b161f39929f2f709000701b501b6cf02001101b501f701001a01b501fa01000501b501f502000dfb2adb098613a2cd8b97b508e197b3d0bb06b699d987e702f5dd919ae901e09ea3f6bf75bac3caa135b1f0968f2084a9da890ad6e39e830a82b2a2a709bbc482df03abbbb68d0393ec80f501b799bbe174cab1d558000901dc01d3e2c303000e01dc018f8d61f39929fefb08000701dc01b9f302001101dc01fb01001a01dc01f401020000100509060d193030040602070412000512010101011a13041207760c2c060b020e000b04c8010dfd2add098613a5aeb8fbd308e2b882cfbd06b78fbdd3f102f692d69abf01e0beb3dcd975cbadb0c735b9c396892088f58d9f0ad8a784b50a83e9fdb109bcf1cab903abf8d4bb0394a5ee9301b7b3db8774db8bb355000901b501d693f503000d01b5018ea3bb61f3992a84fd09000701b501bbc502001001b5010dfd02001a01b501f10101000010e102000e892ae9098613b5f6cbd58708e9fbdcc9c906bcd2999cad02f8d3f498c301e1ff92c1f576b0a896ab35e7b595e520a4b9c0a30ae1bdeae10a8cb89fed09c582f8d503aee88acf039780fdc701b8d196eb75bfa5e75e000901b901e4bca103000d01b9018f9dcf61f3992aa98909000701b901c5b102001101b9018901001a01b901e0010200000107008110d302000e932af3098613c3ddb0ca9d08f09ee7c4d306c19f9098df02fadfcd96f101e39fe1c0f77784b995e9368dd495c720bbb2c0910ae990eadb0a93cee79f09cbe6df9703b19aa2b50399a29fdd01b9d4b3a97692e6bd62000901da01f0b39b03000e01da0183b561f3992ac79308000701da01cdcb02001101da019301001a01da01d2010200001e051405182f01240b040b0b0c00000004011d16020b0d0c0c2808030f070e24000a01b9010e9f2aff098613d4a5c3a3d108f7e2c1bedf06c6e1ebe19b02fda0eb94f501e4e0c0a69377e9b3fbcd36bbc695a320d6f6f3950af2a7d1870a9c9d89db09d3f88db303b489d8c9039bfdaf9101baf1ef8d76f780f13af2a6851ae2bfeb10fedbc708b4f39303e9bffd02a5d9cb0190fdc961f3992aeb9f1ecf9712afc10bd7b7068feb02e4a501d5e36ffd32f31ec5210e9f0a9709cf0983038101e701a5694d372321150f0b070503011310c1010101af00310101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block1 (.nil))
      31 2382 0x13c302000cc929a909861cf5c1e0e8a111acf4a0bec707f1c0bda88905e4a6e094ed02d0c094b88301c9f3a5eeb569e0fbb9eb3089959aa51cebf38fe309ced185a10982d3f8ad08c2ed95950380f1a88f02ebcf878701e6f798895b000901b7018797f503000801b70104ffe7cb02a5d9cb7ffb8f71b6db25e7c91ecf9716d7df17000701b8019ee902000b01b801c901001a01b801050be601000ccd29ad09861cfedbcee18511b2b6fc878307f481dba68d05e692a9ad8102d1ab9eb7af01cab3c5bae96a82cf86b73098bb9a991cf589f68f09d1d8d2850985c3aec108c5c8a4c90381ebe4eb02ecc2e1c301e7c0d68d58000901bf0191daa903000901bf0181b39703000601bf01a3eb71dae725f3cd1ecf9716defb0e000701bf019fed02000b01bf01cd01001a01bf01b9010103000605ed0113ab02000cd329b309861d8cc2b3d69b11badb85b3dd07f7e3c8a39305e8f3d7919f02d2cbedb6b101cb93f4edb76ab58cb9a930afb49a871d82ec8fd109d6a4859b0989eabfdf08c9d0fbd70383a3bff502edf0a99d01e8aef3935b000901bb01a1bdf703000901bb0183e4c903000601bb01e0f57290f92685d31ecf9716e9e50e000801bb01b301000b01bb01d301001a01bb01aa01000501bb01a702000cd529b509861d918faad2cd11bdbcb397fb07f98497a29505e9e9bbdda902d381b2b68701cbb484d3d16ac5f69fcf30b7879a811d87b7c2e709d7e7ebcd098ba29ae908cafec3b10383e0dea302eeaa96bb01e8d3d2955a000901bb01a6df9103000901bb0184caaf03000501bb0180f5a372a2ff268bd51ecf9716edb30f000701bb01a1f502000b01bb01d501001a01bb01a601000501bb019902000cdb29bb09861d9ef68fc7e311c5e0bcc4d507fce6849f9b05eccae9c1c702d4a281b58901cc94b4869f6af8b3d2c130ce8099ef1d9599dca909dcb39ee3098fc9ac8708cf879abf038598b9ad02efd7de9501e9c1ef9b7e99bf9d5e00050da801b6c2df03000801bb010586fbe104000501bb0181b2ad72d991269ddb1ecf9716f89d0f000701b801a3bb02000a0da8010cdb02001a01b8019801020000138302000ce529c509861db5f6e2b5dd11d3c7a1b9eb0883898f9aa505f197e0bdf902d6addab3b701cdb58385a16bccc4d1ff30f49f99d11dac92dc9709e4869edd0996dff3b908d5eb81810387cad19302f1f980ab01ddfbe6cd6ae5e7cb3af2a6851fdaea8b6c001101b90182989356e3ed26bbe5178aa30c000701b901a68502000b01b901e501001901b90113820102000001070081000cf929d909861de3f88891d111ef94eba497088fcfa590b905fab1ceb6dd02dac58cb09301cff6a183a56cf4e6d0fb31c0dd99951dda84dbf309f3ac9ed109a58d829d08e3b2ce85038caf80df02f6bbc4d701e0d6f6816c8ce8f766000501b8018cb5b703001101b80183e3df56e3ed26f7f917aeaf0c000701b801ab9902000b01b801f901001a01b801d70101000012cb02000cff29df09861df1deed86e711f7b8f4d0f10893b1928dbf05fd92fc9afb02dbe5dbaf9501d0d6d0b5f36da7a483ed31d7d699831de7e6f5b509f7f7d1e709a9b493bb08e7bba593038de6dbe902f7e98cb101e1bf87b76cbef69164000501d0019ba5d103001201d001a0e956e3ed2789ff17b9990b000701d001acdf02000a01d0010cff02001a01d001ca01020000660d0203130b1113190419041406060d1016000805f401c302000d8329e309861dfaf8daffcb11fcfbd099ad0895f2b08bc305fefec5b38f02dcd0e5aec101d196f082a76dc8f7d0b931e6fc98f71df0fddbe109faff9ecb09aca3c9cf08ea96b4c7038ee198c502f8dce6ed01e284bddb6ce0a9cd5e000501b801a59b8d03001201b801c9c556e3ed27968317c0b50b000701b801ade302000b01b8018301001a01b801c201000501b801bf02000d8529e509861dffc5d1fbfd11ffdcfdfdcb089792ff8ac505fff4a9ff9902dd86aaae9701d1b6ffe8c16dd9e1b6df31eecf98f11df5c98ef709fcc384fd09addba4d908ebc3fca1038f9eb6f302f996d48b01e2a798ed6cf183ab5e000501b801aa9502001207d40184ddf356e3ed279c8517c4830c000701b801aea502000b01b8018501001a01b801be01000501b8019102000d9d29fd09861eb6e0e5d0d512a0eda3b0b308a69ab2fedd068af9e1909102e288e6aa9f01d4b8bdb2f96fa3d782a732cab398a91eacd1f4ff0a8ef0d1d509bef7e9d108fbe6d8d90394fda39b02feccf2f301e5c7dec56eb9b8935e000501b801e5d6d303001201b801d29b56e3ed27e49d17efab0b000701b801b4bd02000b01b8019d01001a01b8019001020000128902000da12a8109861ebffad3c9b912a6affef8ef08a8dbd0fce1068ce5aaa8a502e2f3f0a9cb01d4f8dcffad6fc5aacef332d9d9989d1eb5e8dbab0a91f89eb909c1e79fe508fec1e88d0395f7dff702ffc0cdaf01e68d94e96edaebcf64000501cc01efcc8f03001101cc0186faf756e3ed27f0a117f6c70c000701cc01b5c102000b01cc01a101001a01cc0188010200000f020713192d031503181405110008039901128502000da32a8309861ec4c7cac5eb12a991acdd8d08a9fc9ffbe3068ddb8ef4af02e3a9b5a9a101d598ece5c76fd694b59932e1ac98971ebab48ec10a93bc84eb09c39efaef08ffefafe70396b4fea502fffabacd01e6afeffb6eebc5ad3af2a68520f4c6ed67001201b8018fa556e3ed27f6a317fa950cb2eb068feb03b68314000901bb01210da303001901bb0112840102000011f302000dad2a8d09861edbc89db3e512b6f891d2a308b09faaf6ed0692a885f0e102e5b58ea7cf01d6b9bbe4c970aaa5b4d73387cb97f91ed1ad8eaf0a9b8f84e509cab5c2a10986d396a90398e7968b03829bdce301e7ddb7d56fbf86833af2a685218dacc36d001101e00187f58b61f3992894ad09000601e0010af9f503001101e001ad01001a01e001f2010200000d170130160114030215030315010e000000030103415c1b0817022901070c24000a01bf010db92a9909861ef795e79e9112c7c0a4abd708b7e384f0f90697eae1b99d02e7f6aca5d301d7fa9ac9e5718fa09abb33b5bd97d51eecf1c1b30aa4a5eb9109d383e4dd098ee4c4c5039bd6cc9f0384f6ec9701b0d6f28f70a3a0b73af2a6851ae2bfeb1087f38d08b4f39303e9bffd02a5d9cb0188ef9f61f39928b8b91ecf9712afc10b83e1068feb02e4a501d5e36ffd32f31ec5220db90a9709cf0983038101e701a5694d372321150f0b070503011311dd010101b500350101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block2 (.nil))
      29 2142 0x17210435020203102314010b0005100112151b1228051a01180f09010c0d000a11a3010bfb28db09861bc289c0f58310c19fa6f9b50be5baf79fef07c0c8b4cebb05c0b58cfde702c09891c4e901c08ebddcbf64d0dda4a12ddef09c8f1bb8f6c4890992fcec8308cad798a7088dfca8df02ee9d888d02d9fee2f501dbde9ebb5d000901d801a5c6c703000901d801e0e5c102a5d9cb79e18d6bf6f123fcfb1ecf9715cafd16000701d801a2d102000501d8013be71ec5230bfb07001901d8011599010100002002022f190f0816011504010213010316000901d801f502000c8728e709861bddd78adfaf10d1e7b9d2e90bf1a5a996cb07c88c8ec8c705c5f7e8c6a302c2d9afc2ed01c1cf9cc1db65b5d88a852e8ce29beb1bd4baf78d099c93d2af08d3a5bae308968dd6fb02f18cbea102dcd9f2a901ddbad8c760000901d801c6fa8303000901d801e5c8a502a5d9cb7adba16ce39524a1871ecf9715e0d116000701d801a5f502000601d801a31ec5230c8706001a01d801f4010200000f03101a060414050e1d1a0f040201011016000801d401e302000c8d28ed09861bebbdefd4c510da8bc2ffc30bf79ac291f907cbedfbc5cd05c8d996aac102c3f9fec1ef01c2afcbf4a965e895bcf72ea3db9bd91be29d90cf09a0df85c508d7cccc81089a96ae8902f2c499ab02de87ba8301dea8f5cd60000901d401d7d3e103000901d401e7f9d703000501d40198ab6d99a724b38d1ecf9715ebbb0e000701d401a7c702000601d401c11ec5230c8d06001a01d401e20102000007050b031c0e061203331a170c1200070ca00114d702000c9128f109861bf4d7ddcda910dfce9ec7ff0bfb93a88eed07ceaf99c3d105cac4dfc2d502c4e588c19b01c2efebc0dd6689e989c32eb3819bcd1bebb3f6fb09a3e6d2a908dabc8295089cf1bdbd02f3bed68702defb94bf01def2b3d161000901bd01e2e4f503000901bd01e9c5a303000501bd01c1876dbdb324bf911ecf9715f2d70e000701bd01a8d302000601bd01d51ec5230c9106001a01bd01050ab201000c9728f709861c82bec2c2bf10e7f2a7f4d90c8188c18a9b07d29186c0d705cda68da6f302c685d7c09d01c3d09af3ab66bca6bcb52ec9fa9bbb1bf99690bd09a8b285bf08dee393b308a0fa94cb02f4f6b19102e0a8dc9901dfe0d0d75e00090adc01f3bed303000901c101ebf6d502a5d9cb7bfe916df3c524d1971ecf9715fdc116000701c101aaa502000501c1013cf31ec5230c9707001a01c101c50101000001070081000c9f28ff09861c94f29eb48710f2f7df85d10c88fa8d848307d793c2bcdf05d0fd9fd79b02c7dbebbef501c4d0da8c9366ffcdd5cd2ee8c69ba31c8bc3dd9509aec19f8708e4c1ffdb08a6b0b3b302f6ebaac902e290919101e0f3ccdf67000901c00189e0fb03000901c001ef8ded03000501c001cfc96ebbdd24e99f1ecf97168bf90e000701c001acbd02000601c0019b1ec5230c9f06001a01c001af0101000014a502000ca3298309861c9e8c8caceb10f8babace8d0c8cf2f380f707d9d4e0bae305d2e8e8efaf02c8c6f5bea101c590f9d8c767a1a1a2992ef7ec9b971c94dac3c109b1c8ebeb08e7b1b5ef08a98bc2e702f7e5e7a502e383ebcd01e1bd8ae366000901c00194f28f03000901c001f0d9b902a5d9cb7cf8a56edfe924f5a31ecf9716939516000701c001adc902000601c001af1ec5230ca306001a01c001a401000501c0018f02000cab298b09861cb0bfe89eb31183bff1df850c94e4befadf07ded79cb6eb05d6bffb9fd702ca9d89bcf901c691b8f1af67e4c8bbb12f96b89aff1ca788909909b7d885b308ed90a29708aec1e1cf02f9dae0dd02e4eba0c501e2d086eb60000901c001ab94b703000901c001f3f0d103000501c001c9dd6fa881258dab1ecf9716a1cd0e000701c001afe102000601c001d71ec5230cab06001a01c0018e01020000148502000caf298f09861cb9d9d69797118982cda7c10c98dda4f7d307e198bab4ef05d8abc4b7eb02cb8893bca501c6d1d8bde368869c87fd2fa5de9af31cb09ef6c509badfd29708efffd8ab08b19cf18302fad59db902e5defb8101e399c4ef66000801ba0122b6a5cb04000901ba01f5bc9d02a5d9cb7df2b96fcc8d2599af1ecf9716a8e916000701ba01b0ed02000501ba013deb1ec5230caf07001901ba01148402000501ba01e102000cbd299d09861cd9f496fdf5119cac8de59307e9fce3adfd05dee484ccb102cdfef6b9ff01c8b2c7899968fc80d4872fdba39ac91cd0aedcdf09c5ba9ef508fa85d5f108badbe6f902fe81f1fb02e8f3f7d301e59addfd5a000901ba01e7d0d903000901ba01fb84e703000501ba0180fb70cab725c3bd1ecf9716c28b0e000701ba01b4d702000601ba01b11ec5220cbd06001a01ba01e00102000013d702000cc129a109861ce38e84f6d911a1eee9adcf07ecbe81ac8105e0cfcde4c502ceea80b9ab01c8f2e6d5cd699dd4a0d32feac99abd1cd9c5c38b09c8c1ebd908fcf58c8508bdb6f6ad02fefcaed702e9e7d28f01e5e49c8160000801e70120f2938d04000901e701fcd0b303000501e701a9d770eec325cfc11ecf9716c9a70e000701e701b5e302000601e701c51ec5220cc106001a01e701d6010200003426061818150201180b040903010e050101120000001c082d03161603190e0a050703060202102c000a01be010cc729a709861cf0f4e9ebef11aa92f2daa907f09feea98705e3b0fbc8e302d08acfb8ad01c9d396889b69d091d3c53081c29aab1ce7a7dccd09cd8d9eef09819c9da308c1bfcdbb0380b489e102eb9599e901e6d2b9877e99bf9d3af2a6852181f6db1087f38d08b4f39304ff81e502a5d9cb7fe6e171a4d525e1c71ecf9716d4910cb2eb068feb03b7b501d5e36ffd3ee31ec5220cc70a9709cf0983038101e701a5694d372321150f0b070503011313c7010101b400310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block3 (.nil))
      20 2087 0x179d02000400060287011a9cb885f6fb0fddeeb6e0fd0b9ebccbd7c70793b298f1f3059fa4e7caff03dfbeeec7ed02b190ddd0d1029fd8f5c4db01b78a84fd970182e2ccd9b53c000501cb013d83aca9dd05001901c60106f3b2bacb05000a01c10102a6bbbe9905000501bc0101c5eab78b01b0d6f28f0195c9af89018da7b9d17e99bf9d5f97b59d59f6998550a7bfc145e6c0d141f8e7d92c00350198013101001b019801179c010bcf024ed5a891e4f10bb3289309865ff2fcc1c92bcbc49de71a93dc91f108dbf485fb089781c9bf07dd9493b702dd80c39502c9dc86bd01d1b3c1f37e99bf9d45e6c0d11fdd91df1384d7b909b5ea9f04c494e902c8eeb77484956dcfbd22a4b31ecf9714c9856a000701ef018ef902000501ef0138ff1ec51c0bb307001901ef010bce0104000030130518181301041e060c0f09010e000017000803d001ed02000bbf289f09861ab885cfe1a70feeb6c9bab10baaa6fdcea3079af5f2ebff05a4e7c393bb03e3b7d4c4e102b3d1fbced502a287e5f68701b8cae3e2b30183eca2d8c960d7f7a7ad3dc3cbf6912bf9b69dc31aafa0c4f508e58aeca7089fcfebfb07e5a5c1d302dfeff9a902ccb795f101d38ffbff77000501e301affed51ffec59b1398dcdd09bfdfdb04c8f7cd02cbc8d374fea96ec2f122c8bf1ecf9714ded926000701e301929d02000601e301bb1ec5270bbf06001a01e301ec010200002004181701180f090e150c01020a0c011016000b058c01c928a909861acf86a2cfa10ffc9daeafc70bb494fcc6c507a198fde78905a9b4ba8fed03e6dca9c29702b5ddd4cd8302a48498f4c101b9ebb2e1b561ac88a6eb2c9fd59da51ac699c4e308ecddeca108a6e6b3ad07ec89a89502e2a2918f02ced8b88701d4c7d78968000501e201ed9d83209ab08d13a9b6bb09c881cd04ccf4cb02cde99575e48f6fa38722e6c91ecf9714f0df26000701e20194fb02000601e201ed1ec5250bc906001a01e201c50101000008022f0116021304010b081d021713000803ab0116bf02000bcb28ab09861ad3d399cbd30ffefedc93e50bb691afc4ff07a2b9cce68b05aaaa9edbf703e7b0bac1d502b69399ccd902a4b6d6a7b301ba8bc2c7cf61bcf28d912ca7a89d9f1acae4f7f908eea1d2d308a89e8eb707edb6efef02e2dfafbd02cf92a5a501d4ecb68b7e99bf9d46f9bcd9209ff8d713ace28109c9d59704cddab102cea2ef75f8bd6fb6a522eccb1ecf9714f4ad0198000701c90195c102000501c90139f71ec5250bcb07001a01c901be01000509fc010bcf28af09861adced87c4b71084c1b7dca10bba8a95c1f307a4faeae48f05ac95e7f48b03e8d8dcc0d102b6fea3cc8502a59bd18d9701bacbe2948361dec5d9dd2cb6ce9d931ad3fbdea508f1a99fb708ab8dc4cb07f091ffa302e3d9ec9902d085ffe101d5b5f48f61819dc16d000501e101ab89eb03000901e101cfa5fd03000501e101a19968e9ed22f8cf1ecf9714fbc90e000701e10196cd02000601e1018b1ec5250bcf06001a01e101af0101000023190118131a0c110a080101020113000c01e101d128b109861ae1b9fec0e91087a2e5c0bf0bbc86c8c0ad07a69bb9e39105ad8bccc09503e9acedc08f02b7b3e8cbdb02a5ce8ec08901baebf1fa9d61efafc0832cbea19d8d1ad8c791bb08f2ed85e908acc59fd507f1bfc6fd02e4978ac702d0bfecff01d5dad3916191f79f6c000501db01b0d2b503000901db01d08be303000501db01b5c768fbf322fed11ecf9714ff970e000701db01979302000601db01951ec5250bd106001a01db01a701000501db01072210290601160218050d02050e0e000b01ed01d528b509861aead3ecb9cd108ce5c188fb0bbfffaebda107a8dcd7e19505aef795d8a903ead58fbf8b02b89ef2cb8701bbac91c6d16291838ccf2ccdc79d811ae1ddf7e708f5f4d2cd08afb4d5e907f49ad6b102e591c7a302d1b3c7bb01d6a4919561b3aadb66000501ed01bbe3c903000901ed01d1d7af02a5d9cb76dea3699fff238ad51ecf971586b316000701ed01989f02000601ed01a91ec5240bd506001a01ed0199010100000f1903360a0b0201181d08050401010110000000050603050a203a0c032805040c26000a04d4010bdb28bb09861af8bad1aee3109589cab5d50bc5f4c7b8cf07acbec4de9b05b1d8c3bcc703ecd1c2bdc502b9bfc1ca8901bc8cc0f99f62c3c0bfc12ce4c09cef1aefc091a908fac085e308b3dbe78707f8a3adbf02e6c9a2ad02d2e18f9501d792ae9b61e5b7f567000501c601ccbda703000901c601d488e102a5d9cb779bad69d691239cdb1ecf9715919d16000701c60199f102000501c6013ac71ec5240bdb07001901c60116830101000015db02000be728c709861b94889b998f10a5d1dd8f890bd1def9afab07b4829ed8a705b79b9f858303f0caa8bab902bc80dfc88d01bdcd9fdebb63a8bba5a52d92b29ccb1b8b84c4ad0983d6ec8f08bcaa89c30880b4dbdb02e9b8d8c102d5bc9ec901d8eee8a762c9d2a93af2a68520edf0e379000901c401d8ebc502a5d9cb7895c16ac2b523c0e71ecf9715a6f116000701c4019d9502000601c401831ec5240be706001a01c401da010200000107008115b302000bf328d309861bafd5e583bb10b699efe8bd0bddc9aba68707bbc5f8d2b305bcddfacdbf02bec1fdc69101bf8dfec3d7648db68b892dc0a49ca71ba6c8f7b1098cedd2bb08c4f8abff0888c689f702eca88ed502d897adfd01dacba2b363adecdd3af2a685218fa49f1087f38d08b4f39304ddcea902a5d9cb798fd56baed923e4f31ecf9715bcc50cb2eb068feb03a0b901d5e36ffd3bbf1ec5230bf30a9709cf0983038101e701a5694d372321150f0b070503011315b2010201c700250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block4 (.nil))
      21 2955 0x10700811985020008000601d80119a9b4e7d1990f98ecbe978f0aed96d0fe9d06f482e28ac118000601c00103cf87c5d4df06000601ba010295eaf6ccb906000601b4017ea4fbdcf705000501af013af7d3abaf05006501aa012701001b01aa011984010cc7024bfc9eb6f3cb0b8127e109860588a494dd8502a6d6a0d8eb01b0e6fa828d5ccea7c4932a8ca99efd19a0ff92cb08b5d5869907f390e4c507bba192ed02d185cc9702beb5dbcf01ca9cfac17e99bf9d43b4a8eb1ed1fba512b196e3098cc0e504b0a3f302bdcbed70879769eecf218e811ecf9713eee77c000702920181a3020006029201851ec51f0b8106001a03d301c201000518eb0103021304012c04060f0205121a16031010000a0aca01bf020003000602910119c9cfa8b7f70fac95fed4e10afafdb5f3b306fce78b83cf18000601f90103d3d4bcd19106000601f3010298cca4b0d706000601ed017fc5cadbf905000501e8013bc2cdc4c105001901e3010503ba010a01de010503ba010501d90101c0f9cec705000606e40191f0fbdd0189e993c57e99bf9d5ceae68111003901c1012e0b8f03001a03ac01be01090404032015030900060adb01090706070b01030201010118054cdcedf9a7e50b8f27ef0986058edcd4f1cb02a9cd83d6c501b2c7e8cdc35dc48c909d2ac1ee9ed319c18ef8e508c0afd2f707fd96e28b07c4e088e302d4b2a0d902c1cad8a101cc9e93cf58000501eb018a86c51ef8f7ab12c8c7cd099889eb04b5ecbd02c0dfe37195d96af5a121b88f1ecf9714888926000701eb01858d02000601eb01cb1ec51f0b8f06001a0395019f0104000001070081000a000601ec0119d2e996b0db0fb1d8da9d9d0afef69bf0a706ffa8a981d318000601d40103d4fcded08d06000601ce010299b19f96bb06000601c8017ff3bcdbd505000501c3013bd882ddfd05001901be010503aa010a01b9010503aa010501b40101c1bf84eb05000503aa013d01aa012b0b9303001a03e401ab010c97024cf8bbc392910b9327f309860590c89e89df02aab88dd5f101b3888899f75de5dfdce92ad1949ec719caa5df9108c3b79fdb088086989f07c7bb989702d5acddb502c2beb2dd01cce7d1d350000503e401a2c5f11f8488bf12cf9ed9099bb0ff04b7b88902c1d39771beb56b9bdd21c4931ecf97148fa526000802ba019901000602ba01df1ec51f0b9306001a03e4019501000503e40101010110090b210474341204030d000b0afb010602a70119d7b68dad8d0fb4ba8881bb0b80f2ceeee10780c8f880d5180006028f0103d5d0efcfcb0600060289010299e3dcc9ad06000602830101808ab5dbc306000501fd013be2ddaadb05001901f8010503e7010a01f3010503e7010501ee0101c1e1dffd05000703e701bfd9cf018ab3c4c708000503e7019cf39b5889c2f307000503e701aee5c740cb9fff3af2a68530eac8c52e9196ed1300050afb0189d1891dadebd11da6abc31bd78ddb1ae2bfeb13003101aa01390b9503001a03c701a1010c91024d86a2a887a70b9527f509860591be82d5e902aaedd2d5c701b3a89880915df6c9c38f2ad8e79ec119cef192a708c4fb868d0881bdf3a907c8e8dff102d5e9fbe302c2f89ffb01cd8cb0d550000503d801aee5c71f89d18912d2ca9f099d84c904b89def02c28cf171d2e36baefb21ca951ecf971492f3260007029d0186df020006029d01e91ec51f0b9506001a03d80190010300000612161901041d0f230706021612000b0eb501188f020004000602980119e0cffba5f10fb9fce3c9f70b84ebb4ebd507838a95fed918000602800103d6f991cec706000601fa01029ac8d7af9106000601f4010180b8a7db9f06000501ee013bf892c49705001901e9010503d7010a01e4010503d7010501df0101c2a796a105000603d70192f4989b018ae58ff37e99bf9d5dbea6d758a98a8f50a7bfc144c7a4f340e2b28b21003501bb013101001b01bb01188e01020223041005041705040f0103010101010112054da1eff1f1d30b9927f909860593a9cbedfd02abd8dcd4f301b3e8b7ccc55e989d8fdb2ae88d9eb519d887f8d308c882d2f10884ada9bd07cbc3efa502d6e4b8bf02c3ebfab701cdd5eed9620005028701c7a4f31f94e29d12d9a1ab09a0abdd04b9e9bb02c380a571fbbf6bd5b721d6991ecf97149a8f26000702870187eb02000502870137fd1ec51f0b990700190287010c87010400000802160206120e0901131d1a021103011017000a03bd010601f20119eeb6e09b870fc2a0ecf6d10b8ae0cde7830786ec82fbdf05968af9d29b03d8f5c4cd8124000601ce01029be08fc7e706000601c8010180fd92dae906000501c2013c98a2aab105001901bd010503bd010a01b8010503bd010501b30101c38fa7d705000603bd0193c2f68d04003d01a4012c0b9f03001a049201f3010bfb024dcba4a0d1950b9f27ff098602acf9abd3f501b4c8e6ff935ecadac2cd2aff869ea319e5ea929508ccce86870888d4badb07cfccc6b302d89c93c902c599c29101cec48bdf7e99bf9d44ec83f51fa5bbfb12e3a3fd09a5a6bb04bc9aed02c4adb372b8c96c8f9121e89f1ecf9714a4f975000702ee0189bd02000602ee019b1ec51e0b9f06001a04a701f9010300001801011c0513181804251301070202011000000001041b022478020a0a0c021811080e28000a0ac9010602dc011a80eabc8ccf0fcda6a487c90b92d299e0eb078beebef7e70599e28c82c303dbc688caf924000602b801029daa8593af06000602b2010181d8f6daa106000502ac013cc38cdda905001902a7010507a1010a02a2010507a10105029d0101c49a949f05000707a101abf3a5018c92d7cd7e99bf9d5eb39ae95997c3b150a7bfc1459d82cd41b3b1b53af2a68531b9a6b72edbc7ef2a88bfdf1fbbdea31ddd96bb1dd5caa11c83dea91ae2bfeb199ed9b912f0d29511eb8dbd1087f38d0dbe968f0cdee5870bbcbff709f1ee8b09abf4e308b4f3936c002901b901410ba703001a039001cf0105040403090601100d0804010102030907080503100116054e82bfb4a5ed0ba72887098602aecfbfd2cd01b5c9a697fb5f8e81dbe52b9dd29e8b19f897deed08d2dd9fcf088eb3a78307d582e59b02da918d8102c780f78901cfd787e75f000501d7019d82cd1fbbdea312f0d29509abf4e304bfb28502c6949b738a816cdc892280a71ecf9714b3b126000701d7018bd502000601d701c31ec51e0ba706001a02f501e70103000017bf020009000601d9011a8a84aa85b30fd2e8ffd0850b96caffdddf078eafdcf5eb059bcdd59ad703dceeaac9f502afbac9d1f9029e8efff99330000601a901018286e8d9fd06000501a3013cd8c1f6e5050065019e01270bab03001a03c101be010be7024e9e8cfe90990bab288b098601b689c5e4af5fafd5a8b12bacf89dff1a81aec59908d5e4ecb30891a2dd9707d7ddf4cf02db8bc9dd02c7f4d1c501d0a0c5eb44000502a301b5c1f91fc6efb712f7a9a109af9bf704c0fdd102c787cf73b2dd6d82c5228cab1ecf9714bacd26000702a3018ce102000602a301d71ec51d0bab06001a03d201df010400001f010413050b0d0e041e17011802130410160005140124180a09040108230518121b03010e0f000903ab0117b702000400060288011a8ed1a181e50fd5caadb4a30b98c7b2dc99078fd0abf4ed059cc3b9e6e103ddc2bbc9b302aff08ed1cf029ec1bdac8530000601d80101829de1d9eb06000501d2013ce39cc3c305001901cd0106f3b2bacb05000a01c80102a6bbbe9905000501c30101c582a5d501b0d6f28f0194fad197018cdd88cf14003d01af012d01001b01af0117b601041403030d15040601040c0807040204070112054eabf3e385af0bad288d098601b6a9d5cac95fc0bf8ed72bb4cb9df91a85f9f8af08d7a8d2e50892dab8a107d98bbca902dbc8e88b02c8aebee301d0c5a4ed7e99bf9d45c1e1cf1fccb88112fad4e709b0efc104c1e3b702c7c1a973c78b6d95e32292ad1ecf9714be9b0cb2eb068feb038da701d5e36ffd38e11ec51d0bad0a9709cf0983038101e701a5694d372321150f0b07050301130bdb010401b300210101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block5 (.nil))
      17 1969 0x606021a1501022f010c0205021d0b030405120000000f140e161006040c0b01181809060604102700071c010501020118010e0304170301541f0513190414051415000c1584010601dd0117ece2d9e59706000601d7010a9caaa6bdd306000c01d10103b48e8ce9f106000601cb010285d5a1a5f706000601c50176f89ae2d905000501c00137c0d0e1a105001901bb0105038e014c01b6012801001b01b6011d8f010ecb0247c6a88dafc50aaf278f09860ea7d4e989c106c0c9bbb2ef04e2c6f8adeb0295c393e6a501a6c1f2a3e3579cb5e1fd27d2dea0f317e4ebe0c507f6f9a09707b8a4ceab0783d5978302bdb6efb902abf1dd8101bebac2ef7e99bf9d3fbe96a51ceddbcb11a89dad08c8de8b048fd69d02ab8e8369c4b963da811f97af1ecf9712dae908c0c7068feb02eaed01d5e369e533eb1ced210aaf019d0019029d010ec702000511ed010602b50118bafec0a7e90ed6cbf3b1bf0abded89a3ad12000c02a30103bfa4ade18f060006029d01028cafb5878906000602970179fea3e0a705000502920138f6d4f9df050019028d010503fb010a0288010503fb010502830101b8c5c59905000603fb018bc3b1c30183e8c3db7e99bf9d58e5889f53f1889715000503fb018eb0db3dc1ecb33af2a6852ec190c12bf896c92a88bfdf1dccadb51bfb82dd1bf3f0a71ae2bfeb27003101c3013801001b01c3011b9b010406011901101301011109050101020601050102140549b0fbc0f7bb0ad127b1098606d5f3faa29104f299a6bb95029cd1a8e0db01aae3feed9d59babcad8328d4e1a08d18b2edc6bb0890f9ece907d0d7dad5079adbd9fd02c5c7f3c702b3c99dff01c3ab92916a000503d0018eb0db1dccadb511e181d308e4eaf5049d98e302b2e2fd6c9ec766a0ff1ffdd11ecf971398970cb2eb06b2dd02f49301dfa56ffd35951ced200ad13b001a03d001cd010300000f1814040f08012c0424080301010e14000907ad011af50200040006028a0118c8e5a59cff0edeeffcde990ac3e2a29edb12000c01f80103c1a0e0dfc906000601f201028dc6ed9fdf06000601ec017ac38edff105000501e7013996e4dff905001901e20106f3b2bacb05000a01dd0102a6bbbe9905000501d80101b9add6cf01b0d6f28f018c928fb50184b2f4dd7e99bf9d599795b954a0b38150a7bfc141b38fdd3de4c7c53af2a68530003501b001320ad703001a03af01f4010dbb0249daafefd6fd0ad727b7098606d9d5e79f9704f4fad49fb3029df1f7dfdd01abc4ae9feb59ecf9dff528ebda9ffb18c0cfdffd0895c59fff07d4feebf3079ee4b18b02c6ffced102b4f6e5d901c499af9756000501ff01b38fdd1ddd879311eb84a508e9e5d3049fca9502b4908b6cdbd166dad9208fd71ecf9713a3810cb2eb06b6ab02f5e501e0a36ffd35b31ced200ad73b001a03af01ba01040000020401160b0e0118180b0b270a020e00000007010f09271d050b0d150f0d23000806f8010107008100000007000601d80118d6cc8a92950ee794868af30ac9d7bb9a8912000c01c60103c39d93de8306000601c001028edea5b8b506000601ba017b87f9dfbb05000501b50139b6f4c69305006501b001270add03001a03c901cf010dad024a83e49eb6bf0add27bd098606ddb7d49c9d04f7dc8283d1029f92c6dedf01aca4ddd2b95a9fb792e72982d39fe918ceb1f9bf089a90d39507d9a5fd9107a2ed889902c8b7a9db02b6a4adb301c587cc9d7e99bf9d41d7eedf1dede0f111f586f708eee0b104a1fbc702b5bd996d98db6794b320a1dd1ecf9713adeb01810007029901f7b7020006029901d11ced200add06001a03c901a70103000013183a1c0405190d03040410000503db0106010216020e0108010310055a1b031e111a1200081a0104010f09141c12010217041a0a07010210000d03c5010601d80118e8ffe683dd0ef299bd9beb0ad1c98793f112000c01c60103c5edd7dbfb06000601c0010290a89b83fd06000601ba017be3dddef305000501b50139e1def98b05006501b0012701001b01b0011a9f010d9d024abaffb28b970ae527c5098606e2ba9098a504fbb394b3f902a0e8daddb701ada59ceba15ae2deabff29a19f9fd118e0dfc69708a09fecdd07df84e9b907a8a3a78102caaca39302b88be2ab01c69ac8a557000502950188edb71e8483991282b58f08f5aed904a592df02b7a4816dea9367e1ab20b9e51ecf9713bca3260007029501f9cf02000502950135f91ced200ae50700190295010d8f01030000050d02024a18180b0d0c01010a010e00000075030c3408100105230f18010c2500071a011f03021305170108030c160313051a1402011213000a038a010601d8011992b494e39f0f8b85d9a1f90ae3a8d285fb12000c01c60103cbe2f0d7a906000601c0010293eec3cdff06000601ba017db29eddd105000501b5013ac28eabd905006501b0012701001b01b00119b9010ce5024bb79cbea9dd0af727d7098606eddfd78fb70583d79de0d302a4cac7dabd01afc6ab838b5bfa96c4d529e68a9f9b198a8692dd08ae82869f07ebfa9d9307b4bdacab02ced3b4b102bc94b9b901c8e59fb77e99bf9d42f78abd1eb690b312a0bd8509849ef304aca6f502bbabab6fa1b1698eb920eff71ecf9713dce10cb2eb068feb02fec501d5e36ffd36d31ec5200af70a9709cf0983038101e701a5694d372321150f0b07050301130cdc010301b400190101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 239 0x10e30200053d01d50203040205080c170104270301013015021200053d01d30100053d01c5021b0203030104111704181806360106020301120502000010b91b00052301a50202191106010f140a0101191a120101010101120510a318000527019301000506018d010005210187020e010201181309141503180a0d010316100510850203000010850201000010812200050601fd0100050601f10100053801e5021b0206010e0a15020118110501013d0601010202141700051601dd020c2c0c05071106130614110209010e050200000fd71700050601c30100050601c1020100000fb102010900430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block7 (.nil))
      36 345 0x12db02021d1815170102281a0601010c0512d91300051901cf0245020129062a01030215042e02010e0512cd1400051b01c7021c180f04050f090c0b19121306040101100512c30203000012c31c000506019301000506018b02010000128902180b0d270603112d0501020101010e0512870201181c0c11080203011519030d0c0e0512850205000011f53300056b01e102080d0320142b02031503180c010203050101120502000011dd02240f071a180b06073002070903010201100511db3000051501cd021306040b112c3b0b02010a0511cb1000051b01bf0201160107140b09040411050131100801100511bd1600052701b50100050601ab0201000011a1021701110818182807010f080501070c011005119f02030000118502080e0a0c1f09040c1601310d020a310005220110fd0200050601f70201000010f5021b0106151d0b0d09261904090b010e05021900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block8 (.nil))
      36 265 0x159d0211041b18170107113d01050203010e0502000014f902011818091b03031e180510040c0514f52900051901e7021f030230121507101e010f010b010e0514e31400051801db020f1801900b0c120325040308010c0514d71300052301c90100052301b302030104110918150315031817010e08010101120514b10203000014a91e00050601930201000014870700050601e30100050601d90100052001cb02120301140a130419182c03010d0401030301120502000013c71b00050601bd0100051f01af026f1b15092f01090f1602140301010e0513ad1400051f01a902010000139d022349070c020215041303020e03080e05139b02030000138502012200450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block9 (.nil))
      36 430 0x198b0274161707170111070e0a1c0a060101010101120519891900051b01c5020e0701280a2904110a18020a02040304100518c11600051701b1021a331f110403041214120a030c0518af1200051b01a70271051e1812130402130501180c060601100518a502030000189502012f020302110715020112061a0c05040101120518913300051701f902230d05371714140c01080c010c0517f50203000017d502060a040615031f0f1a15031701020b0c100502000017c30201000017bb02161810090f1c05310202110101020e0517b90202022e02121702050e0a2103010c0e0517b70205000017a36200054f01f1020a1d2509036e380416010a0516ef1000051b01cb02180b0d180e08026e090130030f050101100516c71600051901c3022101022b0103151b1306071e05070e0516bf1400051f01b30201000016ad023c3c0504110a18030903010502020e0516a91a00051d019d020e0919111f1101050111040f0e0c040303011205169b0203000016890212122e181703150306140b0803010e0502000015df0201000015b70213022405070504141106291e02010e0515b502034f00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1303,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 231 0x10e30200053501d5021d021401200e1b0219110a0d08010e0510d31400053701c5020518120a146b180d170406030a030e0502000010bb1700052101a50213012904011619010101061218030d09100510a316000527019301000506018d010005210187026c0b19180c0b010a0e2f010908060101100510850203000010850201000010812200050601fd0100050601f30100053a01e5020601020101170148184304010412321506060a06141700051801dd0211082301181106012f0a02050302030110050200000fd71900050601c30100050601c1020100000fb102010900430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1303,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block11 (.nil))
      36 366 0x12db0207052210140a0e0103300a0603060e0512d91500051701cf02010a2d04242f0d10010501020c0512cd1200051b01c702130a021801180c0804181f0e0c0b0401100512c30203000012c31c000506019301000506018d020100001289020b0a37080c04110314041502010810011005128702191c1b2c18040a1403030c010c0512850205000011f7021c141301041013060619180a07080e0511f54600053301e1021721071114150501191a070701020501100502000011dd02120204130518071c0607171903120301100511db2e00051901cd02012404182e01190d0f0c030202020e0511cb1400051b01bf02112118180a0c01141b02020a04010701100511bd1600052501b50100050601ab0201000011a1020c05160c111008150339030507010e05119f0203000011870201060b252016330609010a0502000010fd3200050601f70201000010f5020c0d030103181305040e100b010218170a0d01021405021f00450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1303,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block12 (.nil))
      36 347 0x159f0219021205151d110713031c070b0511000501d10114f9020501011304072478052f020901080601100514f51700051501e7026b3a19022523090309040a0514e31000051d01db02110104023007110d050401250c090d010101120514d71800051501cb02162831020731100206010a0514c91000051701b3020a0e0c0a1e1b291a100301030c0514b10203000014a91800050601930201000014890700054c01e5020e023b1904281b1303010c0005018601e30100051901db0212020a02460c020a02300a0704040e0513d91400053d01cb020c06240f050b0d18161a02070a060e0502000013c71700050601bd0201000013af020b0706011813340114150204050d0404100513ad1c00051901ab020a0301042c0c0c130203042a1a010e0513a914000517019d02073e08610e0106320d0b02010c05139b02030000138702071d0b096f31100806130a05138502032900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block13 (.nil))
      36 463 0x198b0205050402042b19181709100a06060201100519891700051901c50206010d230413120403181a0e02070e0518c11400051701b1020512030103173c07201004030c0518af1200051701a7020e0a021730030715121c10070c0518a50203000018950218200a0e18111105091803010c070101100518912d00051b01f9021811370c050716021807020903010201100517f51600052f01d50207062720170102171b07010608010e0502000017c502120e2d11150b021816020b0c01010e0517c30203000017bd0203030103020129040201290103020130250404020101230c2d0201110a080d02200517b902100b0c17090e1b13061809100c0517b70205000017a36c00055501f1021209161f2905010c081d02080e010e0516ef1400051b01cb0201180f01082508023109010d00053b01100516c70400051b01c3020b01020a0e1829060113051008090907100516bf1600052101b50201000016ad02102418180a0706181909070104020101100516a91c000517019f020706131c040a0201060101010c05169b0203000016890201021a020a05090a0c02181818020710100502000015df0201000015b7026a06021e1814041503041102011a1601100515b502034d00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block6 (.cons rankEight1155Head1231component_11Block10 (.nil)))
      20 1688 0x708910101eec0b1b8ccef4fc090bdc4a54acbefb7fbe113000609e30118eecfe7fecb06000707f201f5c9beb2ad06e3febfa2c304fcc394e68f02a1aa958bc101adccbfeda71d000508890129aacc93f7050005088e0108a28f9dcb050005088901050898010501d4014209e2012601001c08ac01bf010100001dd90700080a960101f0d8d6dc8acb509dc7c9ae994ba3c498ecc51300060bcf01198bec88a49706000609f7010f878dd1e2c106000701d40182af9ba0eb02a3fe9883a501af98c1cee31100050a8e0129db95dbf30500050a930108abeadf970500050a8e01050a98010501d401420a98012601001c0a9801d8010200001dc9020800070be70101f187b2a1ffc550ad90e0d5974bb292a8ffab1300060dc1011990dbb8aab90600060bc8010f8a83d4ffef06000701d10183abf1d5a502a4b6edeccb01afbac1f4ad1100050bdf0129e3a1fd9d0500050be40108adb9ffb90500050bdf01050bee010501d101420dc0012601001c0c8a01c801020000000aaf278f098601f293c4f3deb350dbeca6ca914bddfcd9b7dd47c6a88dafc5199fa9c8bd9f17ece2d9e5970f92e5ded7f90a84d5c2d09b0586a1f4f2d302a5e0efa8bd01b0a0c2e58b579cb5e1fd29fbc6e19b17e4ebe0c508b2a7e09f07f6f9a09702bdb6efb902b7d8839101bebac2ef77000506f301be96a51ceddbcb11a89dad08c8de8b048fd69d02ab8e8369c4b963da811f97af1ecf9712dae908c0c7068feb02eaed2f000606f301eb1ced260aaf06001a06f30197010100001ba3020100001afb0258081d021601051b0e090a051af9020300001ad7021617041a011008181104031707060209010112051ad50212130c1b2d18010119020604010801034a000558011aa5021e070b050f1f022f020312040c051aa102151e1202150501191107020b0b010e0504000019bf0277011811040201120615031106011b0b03060101140519bb021307172901041b17030b01060201010110050456001601010e0ab7011eb7020004000601f10117bee1b489a306000601eb010a88cea8cd8f06000c01e50103adc4e2ef8506000601df010281dcbba98306000601d9017592e0e48d05000501d40136d5c6e1f505001901cf010506fe010a01ca010506fe010501c50101b19ca8b305000606fe0185fee4c104003d01b6012c01001b01b6011eb6010f9d0246bca49c9be90a9b26fb09860e8c879f9f9506b483a5bcdb04d9ad8ab5870291abe1e9c901a480d4a5df55f493e3812786a0a1af17b6f9e0e907e7d3a0a307a9f7bfc706f68dc9ff02b8d2bfed02a7af98d501bbcb8cdb55a291b53ec3d9c91cb685e71186e9f108b89aa70487dca102a6ccff67f8ed6299d51edb9b1ecf9712b6dd08b09306929f02e5b101d6b769e533871ced210a9b019d0019028a010f9b01040000110d02020217010c09033018180d010601010201141b000514010604160d0d0a0e091d24060609020e0f000b06db011dd1020004000601d80117daaefdf3cf06000601d2010a94b8dac3eb06000c01cc0103b1bdc8ebf906000601c60102848babdaaf06000601c001769cb6e3a105000501bb013795e6aea905006501b601270aa703001a03c601d0010eed02478f8cf9daed0aa7278709860e9ccfb1f8c906bbc6ffb6e704deefe5fdc30293ecffe7cd01a5c1b38afb56d98ec8e527b492a18b17d2be93ed07f0ea86cf07b2c5e28306fe9ef89b02bbc1f68102aa8aa88901bda7c6e75c000503c6018d97cd1cd7b9a3119aef9508c28fe3048cbf8502a9a79b68f381638d891effa71ecf9712ccb108b9ff068feb02e8d52f0006029001c31ced210aa706001a03c601e8010400001a0505140443051601011a0a0701010102011218000a03b1010601f90117defbf4f08106000601f3010a96b58dc2a506000c01ed0103b291d9ebb706000601e7010284bde98da106000601e10176b3afe38f05000501dc0137a0c0fb8705001901d70106f3b2bacb05000a01d20102a6bbbe9905000501cd0101b38fa6b101b0d6f28f0187b6bfcb7ff8d2a37e99bf9d569785c71b003901b6012e01001b01b6011dbf010ee102479cf3ded0830aa9278909860e9fb0dfdce706bce7ceb5e904dfe5cac9cd0294a2c4e7a301a5e1c2f19556e9f8af8b27bbe5a18517d789c78307f2aded8107b3fdbd8d06ffccbff502bbff94af02aac495a701bdcca5e97e99bf9d3f99b7a31cdd81ed119e9adb08c3e3ad048da4eb02a9e0f56987af63a0a71f85a91ecf9712cfff08bbd1068feb02e99b01d5e369e533cd1ced210aa90a9709cf0983038101e701a5694d372321150f0b07050301130edf010301ba000d0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1833,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2101 0x120904020101220c1b2f011106011502010112000000010101010207070c1805011270020215073128000c01df01b72b95098613f1c0f7c5db0985869f88b506d0c0a7ecc90381d7b582e701e7b4b9b4f1799bbcc6af378cbeb7a12187bf87c70b82bfd7ed0aabb59a8909e49ae9eb03b991de8303a1b3cdf901bd87ccef71eb95a13bd0c157000608c201a1cc9703000d01d90192d58356e3ed2bb3b712ccf30cb2eb0699110005038f01d8b902000801dc01b701001a01dc01a701010000021101111e0610031817010f09030214100000000b030201013010680a0d0a090618020a0b02122c000a0f8b010ec52ba30986098de8eb8eff06d6f7c682bb0384cdceafd501e994fbe9b37a918a80ad37c1f8f4c321a7c8c5f50b8d9897a70ab5b99afb09edd9dfe103bcbddea903a4c8cacb01bebf83ed799cbcd13c8aaf9d5300050db101a8d1e703000d01b30193e3a961dffb2bddc51ec99512def90cb2eb069fd315000501b3018b01000801b301c501001a01b30195010103000609c101108f02000ecb2ba909860991c9f9b6b106d9d8aeb0b50385edfde7bb01e9f598a4bd7ac3bdbde337d8edb3ad21b5a8859b0b91e2d7890ab9dfbff509f1e2b6ef03bdf595a703a5f692a501bf8dd2a37388f9ad3ca394f357000501ac01b891ab03000e01ac01a0a761dffb2befcb1ec99512e6d70bfbc311000701ac01dae502000801ac01cb01001a01ac018e01020000000ecf2bad098609948ad8a5fd06dbc3c9a4b10386d8f2e1ff01eab5aba1997ae58abc8737e890b2c921bebd84df0b94e9d6f50abcceadf109f4bdc6a303beefb9fb03a6e9ece101bfc286c773a8c0c93cb3d8d759000501ac01bcd2af03000e01ac01c8fb61dffb2bfbcf1ec99512ebeb0bfee711000801ac01a101000801ac01cf01001a01ac0189010006088c01d12baf09860995ab87dde306dcb996deaf03878ead9fa101ead5b4dfc77af5f0fb9937efe1f29721c387c4c10b96ad96eb0abe85e4ef09f5eb8dfd03bfaccca503a7a3d9ff01bfdca0d973b8a4973cbbfac952000501af01bef2f103000d01af0194dda561dffb2c81d11ec99512eeb50c80b912000801af01bf01000801af01d101001a01af018701000509a6018302000ed52bb309860997ebe6cdaf06dea4b1d2ab0387f9a299e501eb95c7dca37b97bdf9bd37ff84f1b321cc9cc4850b99b496d70ac0f4d2eb09f8c69db103c0a6f0f903a897b4bb01c090d4fd73d7ebb33cccbead56000501af01c3b3f503000e01af0185f961dffb2c8dd51ec99512f3c90c83dd11000701af01dbfb02000801af01d501001a01af018201020000108102000ed72bb5098609998c96859506df99ff8ca90388aedcd78701ebb5d19ad17ba8a4b8cf3886d6b18121d0e783e70b9af7d6cd0ac2ac89e909f9f3e58b03c0e483a303a8d1a1d901c0aaef8f73e7cf8158000901af01c5d4b703000e01af019aa361dffb2c93d71ec99512f6930c85af11000701af01dc9902000801af01d701001901af01108002000501af01f502000ee12bbf0986099fae839c9306e3e682ae9f038aba8189b101ecd680d2b77bfca4f4a938acedef8721e7dbc2d10ba2c9969b0ac9c19cdf0a80d7cbcd03c395def503aaf2c3ef01c1adf1e974b6c18752000901a901d0f78103000d01a90195fff561dffb2cb1e11ec9951383850f000a01a901ddaf02000601a901200ee103001a01a901f4010200000fe702000eed2bcb098606e9a7d38a93038cfadff8fd01ee96b9c8cb7ce18bef9538dad6ecdb22839ac19d0babde95df0ad28de6d30a88e8f9e903c684ccf103adcdd3a301c2cb8ed5759596db52000901aa01deba8d03000d01aa0196f9f161dffb2cd5ed1ec9951392c10f000a01aa01dee302000801aa01ed01001a01aa01e60102000001070081000ef32bd1098606ec88bbb88d038e9b8fb0e301eef6d683d57d93bfaccb38f1cbabc52290fa80c30bb0a8d5c10ad6b48bcd0a8cf1d0f703c7bc83ef03aefb9afd01c399dd8b75c4c1c553000901a601e59bd303000e01a601b6ef61dffb2ce7f31ec995139a9f0e000a01a601dfbd02000801a601f301001a01a601df01000501a6010ef92bd7098606eee9a3e687038fbbbee8c901efd6f2bedf7dc5f2ea813988bfeaaf229ed9bfe90bb4f395a30adadab0c70a90faa88503c8f3baed03b0a8e2d701c3e8abc175f3ecaf49000801a00110ebfd9904000d01a00197f3ed61dffb2cf9f91ec99513a1fd0f000a01a001e09702000601a0011f0ef903001a01a001d901000602ee018b2be9098603939ccd8ffb01f1f7c7effd7edd8da2a339cd9da6ed22c7f7fddb0bc2d2d4c90ae7cd9fb50a9d94adaf03cd99dfe703b4b1b9e501c5d496e37781eced42000901ce0180a1eb03000e01ce01aae761dffb2db08b1ec99513b9970e000b01ce01a501000801ce018b01001a01ce01c501010000100405111a052e01011e0c060e05051400051401100303021811060110061832150201011011000a02c1010f8d2beb09860393d287cd9d01f297d1aeab7eedf3e1b539d4eee6bb22ccc2bdbd0bc49694bf0ae984d6b30a9ec1f58903cdd6f29103b4eba78301c5eeb0f57791d0bb430009019a0182c2ad08b39fc9070009019a0199bf9161dffb2db68d1ec99513bbe10cb2eb120007019a01e2c3020006019a011e0f8d03001a019a01c3010005019a010f9d2bfb098601f4989da19b7ff4a7dac53a91fae3ab22f196bbcd0bd0b293ef0af4c08ea306f284f2f103d1c084e102a681d0fb01c7c08285788fedab3ae6dcff1add9ed11194c6bd08bbaca703e8dfe702a59ff1019ae1e161dffb2de69d1ec99513d0b10994b9068ed102e3df01d5b96fe732e91ebf1d0f9d0a9509cf0983038101e701a5694d372321150f0b07050301130fb30101019700330101000100
      (by decide) ⟨916, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block16 (.nil))
      32 2368 0x5041417012704021b1113020a010e0f00080aa701f902000dad2a8b09861ed5c3e5fa9f12b3a8d6e2f908aeccd5feb706918dc7cbd302e4eef1ffbd01d68faae68b70949cc1d532fdc7929b1ecbaad7dd0a998e9d9f09c8c4c8930986d396a9039896edb103829bdce301e7ddb7d56fa992993ae6dcff218dacc366001101b80187dab161dffb2894ad09000601b8010af9f503001101b801ad01001a01b801f801000602f701b92a9709861ef18bf9c5e312c3edc8f6d508b68ef2cd9b0696cf98a7c702e7afd0ef8901d7cfe3dc9f70f983bcc133abb08fef1ee6e9d6a90aa2a39ce309d1919287098ee4c4c5039b85dbad0384f6ec9751000601bf018d98f503001a01bf01d4ad61dffb28b8b908000701bf0183e102001101bf01b901001a01bf01e301000802f70111e102000dbb2a9909861ef5d7fce7d912c6ceb1a4cf08b7afa285810697c4e5e1c502e7e58bacab01d7efed9acd7189e9fbd333b381cfbd1eebb4968b0aa3e6dcd909d2c8c9850990928c9f039bc2edd70385b0d9b501b0b496fd709defaf5f000908df0184df9703000d01b80188e8d761dffb28bebb09000701b80185b302001101b801bb01001a01b801e001000608df01c52aa309861f8cd48d91a712d4b2bb8ab108bdd18f9bff069c90e983bb02e9f0afded501d9909cd2b371ddeab7ad33d9998dc31f82a8d4f50aabb89ca709d9dddbfb0996f5f2e1039df4c9a90387d1fbcb01b1b1faed70f19fd13b90d3cf5e000501bc019096e703000d01bc0189cea961dffb28dcc509000701bc018dcd02001101bc01c501001a01bc01cf0101000001070081000dcd2aab09861f9f849a98ff12dfb5dcc29908c2d2ccfb97069fe79eebb302ebc699d3dd01da90c2cbeb72a184b3f533f7df8bfb1f94d2d3fd0ab1c69bff09dfbbb7f3099cac91c9039fe992d10389b9b0c301b29ae3b571b3f9b93bb3cbe769000501b80199dabf03000e01b8019fd161dffb28f4cd08000701b801949502001101b801cd01001a01b801c1010006079d01d32ab109861face8a3fee112e7d895cc8708c6b3dba2c906a2c88799ad02ece6c98bc301daf0df86f572d3b7f1ab348ed3cae51fa2b293a30ab690dbe109e3e1dced09a0b4e8d703a1a0c9cf038ae6f89d01b2e9b1eb71e5fce73bcde5f95e000501b501a0eda103000d01b5018adccf61dffb2986d309000701b501998b02000f01b501220dd303001a01b501b70101000011af02000dd92ab7098612effaced5f508ca94e9c9fb06a5a8efc7a702ee86f8c3a901dbd0fbc1ff7385ebaee134a5c889cf1fb091d2c90abadb9bc309e88881e709a4bdbfe503a2d880cd038c94bff701b3b880a1729880953be8808b62000501c901a8808303000e01c90199cd61dffb2998d908000701c9019e8102001101c901d901001a01c901ae0102000022140c0408052209181e0f040c1200070cd30111a502000ddf2abd098612f89d87dfe308cdf5f7f1ad06a889d7f5a102efa7a7fb8f01dcb197fd8973b89eec9734bcbcc8b91fbdf191ef0abfa5dba509ecaea6e109a8c696f303a48fb7cb038dc287d101b486ced772ca83c33c829a9d5d000501b501af92e503000d01b5018bd6cb61dffb29aadf09000701b501a2f702001101b501df01001a01b501a401020000118902000df12acf0986139184b2fdad08d999a2e7c306b0ac90ff8f02f388b6a2c101ded1edaea774cfb9a4b935819a84f71fe78fcfe10acd859acb09f9a195cf09b4e09c9d03a8b5dcc50391cadedf01b5f2b9f973e08dcd5e000901b201c4cb8b03000e01b2018dc561dffb29e0f108000701b201b1d902001101b201f101001901b20111880200050499010df72ad509861399a6ec879b08dcfab18ef506b38cf9ad8902f4a8e5daa701dfb289e9b17581ece1ef35988ec3e11ff4ef8f870ad1cfdaad09fdc7bac909b8e8f3ab03a9ed93c30392f8a6b901b6c188af749290fb55000901b201cbdded03000e01b201cac361dffb29f2f708000701b201b6cf02001101b201f701001a01b201ff0100050499010dfb2ad90986139ee8bce38f08dfbb8ffec106b4f894a18502f593dad4eb01dff29ce68d75a3b9e09335a7b1c2fd1ffe848ecb0ad4d6da990a80b6a8c509bbc482df03aae7b8970393ec80f501b6f5bcd374b3bdef55000901b501d0bfd903000d01b5018df39761dffb29fefb09000701b501b9f302001101b501fb01001a01b501f901000505cb01f702000dfd2adb098613a1c9a5918908e0dbbfb6a706b5ede1db8302f5c995928d01e092a6a4bb75b4a09fa535af8382cb2082cecead0ad69a9a8f0a81eddfc309bcf1cab903aba4cac10394a5ee9301b78fd6e574c494a958000901b201d2f0cf03000d01b2018e87c161dffb2a84fd09000701b201bbc502001001b2010dfd02001a01b201f601000505cb010e892ae7098613b28e97a4e508e89ddc858b06bbafb2b6f702f889f481d901e1d2df9acf7699879a9135dcec809f209e8dccf90adfaf99d30a8abaa9b709c582f8d503ae93b8bd039780fdc701b8acf3d175a89b8555000901b201e1969303000e01b20181bd61dffb2aa98908000701b201c5b102001101b2018901001a01b201e501000601b201932af1098613bff2a18ac708eebfc99c8906bffbb5d8ed02fa9598b48301e2f38ed2b576ed87d5eb368383bea520b5828be30ae780d9a10a91cfbcad09cbe6df9703b0c5948f0399a29fdd01b9aff6ab75fbcba73ae6dcff58000501b201ed8ae103000d01b2018fe78f61dffb2ac7931ec99512abf30bcdcb068ed115000501b201b901000801b2019301001a01b201d701010000000e9f2afd098613d0b7939ea308f681e5eaed06c5bd86b4e102fcd5f7a3cf01e4b3c7c8c977d1eed0d736b0ecbbf920d0c18aaf0af095d8e50a9a9c86a109d3f88db303b3b4828b039bfdaf9101bacd939776dfd2833aedaba71add9ed110fbb0a567000d01b50190e18b61dffb2aeb9f1ec99512adfb0bd7b7068fa902e3df01d5d11b000801b5019f01001a01b501c70101000010bd02000ea72b85098613dbbab4d68b08fb83a3ca8506c993bc9cd902feabe198d701e5b3edc281789588cd9f36cfb2bab120e2eb89b70af6a3d8bd0a9ff9e29909d9aeac9b03b5a8cbb3039de4e48901bbb5fbdf77a2abeb3b8eb2ef1add9ed11184f3fd08b39fc903e8dfe702a59ff10191b2b361dffb2b83a71ec99512b8a30bddff0692e102e3df01d6c96fe732e91ebf210ea70a9509cf0983038101e701a5694d372321150f0b070503011310bc010201b8003d0101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block17 (.nil))
      24 2117 0x13cb02000cc929a709861cefeac2da9311a9bff4e9a507effa9298cb05e395a6f8b702cffe86889901c9cbd0b88f69cc97ecd12fffdca5df1ce69de3b909ccdfa1930980f18af708c2ed95950380a5d8fd02ebcf878701e6c9e8cb5b000901ba018797f503000801ba0104fee9f102a59ff17fe1fd71b6db25e7c91ec99516d7df17000701bb019ee902000b01bb01c901001a01bb01ca01000501bb01c102000ccd29ab09861cf982c99dff11af81c5c59907f2baf1889705e580c1ecb302d0e8fb82dd01ca8be3b4eb69ede4eaf5308effa4fb1cefb2e2fd09cfe6a0ff0983dff8f308c5c8a4c903819ffdd102ecc2e1c301e79398975a000901bb0191daa903000901bb0180b59503000601bb018ad171dae725f3cd1ec99516defb0e000701bb019fed02000b01bb01cd01001a01bb01c001000501bb01b302000cd329b109861d86e6d383e111b7a3fecf8707f69bffafc905e7e1aa9aad02d289aabac301caebffeff56aa098a8ab30a5f3e3e51cfd92a2a309d4b0e0e10988869ded08c9d0fbd70382d7b4cf02edf0a99d01e8819fc95a000901e601a1bdf703000901e60182e68b03000601e601c7cf7290f92685d31ec99516e9e50e000801e601b301000b01e601d301001a01e601b201020000132a270404011d11020309090312000503ae010d010202011818116714030115110f070c011213000b039801d529b309861d8bb2d6a5d711ba84e6fd8107f7bcaee7af05e8d6f7d4ab02d2bee4f7e501cb8c89aea36ab0fee7bd30adc5a3b31d81dce28509d5f4a0d70989bdd4eb08cafec3b1038394c6f902eeaa96bb01e8a5f7af56000901b801a6df9103000901b80183cbdd03000501b80180dbf972a2ff268bd51ec99516edb30f000701b801a1f502000b01b801d501001a01b801ad01000604e201db29b909861d9996e08bb911c2a7a086ef07fb9dbd8ee105ebb7e082a502d3df94afcb01cbeca5e9ad6ae3b2a4f330c4b9e29d1d8fbca1ab09dabee0b9098de3f9e508cf879abf0384cbfdf702efd7de9501e993fee17e80d9c73ae6dcff21b6c2df62000801e0010585fcd304000601e00198f772d991269ddb1ec99516f89d0e000701dd01a3bb02000901dd01220cdb03001a01dd019f01000507f10102052b1815022a090a09040c000000150819140a1210071319050c0c1c000d01cd01e529c309861db092f0b58711d08ba9ecd10881bfaaa5df05f083e3a49b02d5eab8e1f501cd8cd5a1936bb7b2e0cd30ead1a0a31da6b0e09509e290a0870994f98cdb08d5eb81810386fdd9c902f1f980ab01ddfbe6cd6ad0e9f13ae6dcff1fdaea8b62001101cd0181fec956e3ed26bbe5178aa30c000701cd01a68502000b01cd01e501001901cd011389010100000c3606080a090f181503120501010e15000a0392010cf929d709861dde8b9188a311ebd3bdb895088e8384d3db05f99be9e88702da8181c6c901cfcdb490df6cdfb3d88131b7809caf1dd499dde909f1b39fa309a3a3b2c708e3b2ce85038be190ed02f6bbc4d701e0d6f6816bf7cab55b000501b5018cb5b703001101b50183c9ed56e3ed26f7f917aeaf0c000701b501ab9902000b01b501f901001a01b501dd0100050392010cff29dd09861debef9aee8511f3f5f6c2830891e492fb8d05fbfcd2968102dba1b0feaf01d0add0cbe96d91e795b731cdf4db991de1f99d8f09f5fddf8509a7c9d7c108e7bba593038d98c7eb02f7e98cb101e1bf87b76ca9cde35b000501dd019ba5d103001201dd0186eb56e3ed2789ff17b9990b000701dd01acdf02000a01dd010cff02001a01dd01d1010100000b051b080f012f01180c040a0e03050110000000080a1327251504180c0d0a24000a0796010d8329e109861df587a1b1f111f9b7c79df70894a4f1ead905fde7ed89fd02dc8ca5f8f301d0ede3c8c56db3b493db31dd97dab51deb8e9cd309f984def109aab8c5bd08ea96b4c7038e92ecbf02f8dce6ed01e284bddb6ccafad75b000501b501a59b8d03001201b501afbf56e3ed27968317c0b50b000701b501ade302000b01b5018301001a01b501c901000505da010d8529e309861df9d3a4d3e711fc98afcbf10895c5a1a2bf05feddbac3fb02dcc1e0b69501d18ded86f36dc49ad2ed31e4e99a831defd8dcb509fac89ee709abeffcbb08ebc3fca1038ecffee902f996d48b01e2a798ed6cdbd1915b000501b801aa95eb03001101b80184c3e956e3ed279c8517c4830c000701b801aea502000b01b8018501001a01b801c501010000129702000d9d29fb09861eb0e3cbeaef129da293f3a908a4c9dac0870689e0dbfbe302e1c39e95ad01d48edef39b6f8de8c8c532c0bb95ab1ea6d6d9cd0a8cf29def09bd8990a308fbe6d8d90394addae102feccf2f301e5c7dec56ea3dec964000501b801e5d6d303001201b801b7e156e3ed27e49d17efab0b000701b801b4bd02000b01b8019d01001a01b8019601020000128f02000da129ff09861eb9fbd2aedb12a2e3e4cf9d08a78ab9afd3068bcbf6efdf02e2ae938ff101d4cef1eff76fafb5c6e932cfde94c71eafebd9910a8ff99ddb09bff7fe9f08fec1e88d0395a7ffb502ffc0cdaf01e68d94e96ec58bbd64000501b501efcc8f03001201b501e0b556e3ed27f0a117f6c70b000701b501b5c102000b01b501a101001a01b5018e01020000000da32a8109861ebec7d5d0d112a5c4ccfd9708a8aae8e7b9068cc1c4a9dd02e2e3cdcd9301d4eefbaea56fc09c85fb32d7afd4951eb4b698f30a91bcddd109c1afb59d08ffefafe70395e591df02fffabacd01e6afeffb6ed5e1f73ae6dcff20f4c6ed1084df9708b39fc903e8dfe702a59ff10186f4df56e3ed27f6a317fa950cb2eb068ed103b68301d5b96fe732e91ebf210da30a9509cf0983038101e701a5694d372321150f0b0705030113128b010101b8002d0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block18 (.nil))
      32 2553 0xbdb28b909861af3958f90b91091f38989ef0bc3d298e2bd07ab85e19be105b0d18383a503ebf0ddcbbf02b981f5decb01bbe7c6d2ad62b092dbf32cdbd9fb9d1aea9cb0ab08f8dee5b908b288bae507f8a3adbf02e682e8f702d2e18f9501d6e88be161d29ccf68000501dd01c689c503000901dd01d393d303000501dd0183f769d691239cdb1ec99515919d0e000701dd0199f102000501dd013ac71ebf240bdb07001901dd01168d010100006f070230040c160801011816020c0c0116000c01dd01e728c509861b8edda2dbfd10a2b7fb9dcb0bcfbaa1959107b2c7fdeac505b692d3df9903efe8e0b1db02bbc2d4ce9701bda7ffc8c16394f9d6df2d89c2f8f11b85dbaef70981f3e4fd08bad584d90880b4dbdb02e8f1d6f302d5bc9ec901d8c49ac562b6a3ab66000610cb01b6b902000901d701d7f5bf02a59ff177fdf36ac2b523c0e71ec99515a6f116000701d7019d9502000601d701831ebf240be706001a01d701e3010100000503100914042e0101120501260403041016000a13a9010bf328d109861baaa5b6a7c110b2fcedb1a70bdba2a9c7e507ba8a9ab9a905bbd4a4bb8d02be83b3bde301bee8b8bed563f9e0d1cb2db7abf6c51ba19aadc3098b88e4c108c3a1cecd0888c689f702ebe0c4ef02d897adfd01daa0a9a9639aaa8761000501bd0188e3ad03000901bd01dcd7ab02a59ff178f7ef6baed923e4f31ec99515bcc516000701bd01a0b902000601bd01bf1ebf230bf306001a01bd01bb0100050682010bfb28d909861bbcd5c3af9910be808ee98f0be392af949d07bf8bd898c105bfaadaa38502bfd99db2eb01bfe8deb88d64bcface932dd5f1f4fd1bb3c4accb099196e49908c8ffaac5088dfca8df02edd58e9702d9fee2f501dbb388c15d000901c4019f81a503000901c401dfedf302a59ff179c9976bf6f123fcfb1ec99515cafd16000701c401a2d102000501c4013be71ebf230bfb07001901c40115a102000806820114fd02000c8728e509861bd89dd6fadd10cec580fceb0beefab7c6f107c6cdf4e7a505c4ecaafef902c299fca2b701c1a997aea165a1e1c8ff2e83daf2d11bcf83ab97099aabe3dd08d1cbf4b908968dd6fb02f0c3fc9302dcd9f2a901dd8f97a561000901c001c0ae9903000901c001e4cfdf02a59ff17ac3936ce39524a1871ec99515e0d116000701c001a5f502000601c001a31ebf230c8706001a01c001fc01000507bf01eb02000c8d28eb09861be681e0e0bf10d6e7ba86d90bf4eebbe09b07caaf838ed705c7cd93acf302c3baabda9d01c289b3e9ab65d49586b52e9acfb1bb1bdce2eabd099ef6a3bf08d5f299b3089a96ae8902f1fbb39102de87ba8301ddfd9ed760000901c101d184d303000901c101e780d503000501c10180916d99a724b38d1ec99515ebbb0e000701c101a7c702000601c101c11ebf230c8d06001a01c101ea010203000802fe019128ef09861bef99e7a4ab10dca98ae2cd0bf8e6bec6b707ccefe1fea305c9b8aea0ef02c4a5a0d4e101c2c9c6e68765f5e284d92ea9f2b0d71be5f7ea8109a1fda3ab08d8e187af089cf1bdbd02f2f5d7e502defb94bf01dec6cea35c000901bd01dc93cf03000901bd01e8cbf903000501bd01a8e56dbdb324bf911ec99515f2d70e000701bd01a8d302000601bd01d51ebf230c9106001a01bd01df01000607bb019728f509861bfcfdf18a8d10e4cbc3ecbb0bfedac2dfe107d0d0f0a5d505cc9996cee902c5c5d08cc701c3a9e3a19166a895c28f2ec0e6efc11bf3d7a9a709a6c7e38d08dd87aca908a0fa94cb02f4ad8ee302e0a8dc9901dfb4d5d55c00090aa601ecea8903000901c101eafcef02a59ff17be5e36df3c524d1971ec99515fdc116000701c101aaa502000501c1013cf31ebf230c9707001a01c101cd0101000001070081000c9f28fd09861c8fadfe91e510efcee5a4a30c86cac8ac9907d5d2ae84ed05cfefccb6e102c79bba81cf01c4aa899ac966ebafbed72edfacedf91c8681a8af09acd5e2e508e2e588a108a6b0b3b302f6a1d88b02e290919101e0c7b4ed67000901c00183888103000901c001ee93b703000501c001b78b6ebbdd24e99f1ec995168bf90e000701c001acbd02000601c0019b1ebf230c9f06001a01c001b70101000014ad02000ca3298109861c98c684d5d110f590b680970c8ac2cb92b507d8938cf4b905d1dae7aadd02c886aefc9301c4ea9c97a5678cfcbcfb2eeecfed951c8f96a7f309afdce2d108e5d3f69d08a98bc2e702f79bfcdf02e383ebcd01e190e4b966000901c0018e96fd03000901c001efdedb02a59ff17cdfdf6edfe924f5a31ec99516939516000701c001adc902000601c001af1ebf230ca306001a01c001ac01020000149702000cab298909861caaf691dda9118093d7b7ff0c92b2d0deed07dd94cad3d105d5b19d92d502c9dc98f19b01c5eac290dd67d096b9c32f8d95ebcd1ca1c0a6fb09b5eae2a908ebb1d29508aec1e1cf02f990c68702e4eba0c501e2a3c3d166000901bd01a4b4f503000901bd01f2f5a303000501bd01b1876fa881258dab1ec99516a1cd0e000701bd01afe102000601bd01d71ebf230cab06001a01bd019601000505e5010caf298d09861cb48e98a1951185d5a893f30c96aad3c58907dfd5a9c39d05d79cb886d102cac78debdf01c6aad58db967f1e3b7e72f9cb8eae91caad5a6bf09b8f1e29508eea0c09108b19cf18302fa8aeadb02e5defb8101e2ecf39d5d000801b70122afc3f104000901b701f4c0c702a59ff17dd9db6fcc8d2599af1ec99516a8e916000701b701b0ed02000501b7013deb1ebf230caf07001901b701148b02000601b701bd299b09861cd4a2af8ecf1198fb82d5c907e8b7f5c9e705ddd3d69cc302cdbda798cd01c88b97c1fb68e7b0f1e52fd1f3a88b1ccadee4ed09c3caa1cf08f8a4c18308badbe6f902fdb6eb8102e8f3f7d301e4edd9e756000901b701e7d0d903000901b701fa888502a59ff17ee88170cab725c3bd1ec99516c28b16000701b701b4d702000601b701b11ebf220cbd06001a01b701e701010000000cc1299f09861cddbab5d2bb119ebcd3b1bd07eaf8d4b9b305dfbef190bf02cea89c939101c8cbaabed76988fdf0892fe196a7a71cd3f3e4b109c6d1a1bb08fb93aeff08bdb6f6ad02feb18fd502e9e7d28f01e5b789b35d000801ba0120f2938d04000901ba01fbd3a903000501ba0190d570eec325cfc11ec99516c9a70e000701ba01b5e302000501ba013ec51ebf220cc107001a01ba01dd0101000013cf02000cc729a509861ceb9ebfb89d11a6df8cbbab07eed9e2e0e505e29fd9beb902cfc8cbcaf701c9abc6f9e169bbb1adbf2ff88ae6911ce1d3a3d709cb9be19d08ffb9d3f908c1bfcdbb02ffe8c6d302eb9599e901e6a590e57e80d9c73ae6dcff2181f6db1084df9708b39fc904fe849f02a59ff17fcdd371a4d525e1c71ec99516d4910cb2eb068ed1039ea701d5b96fe732e91ebf220cc70a9509cf0983038101e701a5694d372321150f0b070503011313ce010201bd003d0101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block19 (.nil))
      23 2514 0x17ff020004000601d90119e9acad96e50fbf9acea7a30b88c9eee5990785bad291ed059588efb7e103d898cfccb324000601b501029ba8afe18506000601af010180e3e794eb06000501a9013c8cb8d6c305006501a401270b9f03001a039501fe010c87024dbc8587c4af0b9f27fd098602acbe9bb0cf01b4a5aa83c95eb88ff5d72af6cd86f919e0e1b7af08caf5e7e5088789c9a107cfccc6b302d7d8c38b02c599c29101ce9bc1ed7e80d9c744dec0cf1f9fa98112dfcbe709a5a6bb04bbaab702c4adb372a28b6c8f9121e89f1ec99514a4f975000701f10189bd02000601f1019b1ebf1e0b9f06001a039501ff0104000013030e0c0a0e18090f1818080b0302011016000a06a401db020003000601d90119fbdcba9ebd0fca9defdf8b0b90b9f4b1d1078abc8ff1850598dfa59fd903dae8d1bb9b24000601b501029cf1fdd6dd06000601af010181bfb9909306000501a9013cb79ad4ab05006501a401270ba703001a039701da010bf3024df395aedbb70ba72885098602ae9485a5d701b5a5cffd815efba9f29f2b959385b119f38bb6b708d183e7bd088ce7a59907d582e59b02d9cd8cb302c780f78901cfaea1854a000501f3018fb5d71fb5c6f912ecf7af09abf4e304bec0ff02c6949b72f3b36cdc892280a71ec99514b3b126000701f3018bd502000601f301c31ebf1e0ba706001a039101ed01040000160417010f092b0103010414100a14031016000a0af7010601de011a84f4c0e2a90fcfdfc0baff0b94b1f797ed078cfceee0d1059acac093d503dc90d2b2cf02aefefaa09b029dd6e4d1c930000601ae010181eda28de706000501a8013ccccbd39f05001901a301050684014c019e01280bab03001a038d01c9010005038d018eddc2a6fb0bab2889098601b5e5e2f9dd5f9cf6f0c32ba4b684cd19fca0b5fb08d48ae7a9088fd6939507d7ddf4cf02dac7b18702c7f4d1c501cff7d0d13e000501ef01a7f09b1fc0d5f512f3cd9309af9bf704c08ca302c787cf739c876d82c5228cab1ec99514bacd26000701ef018ce102000601ef01d71ebf1d0bab06001a038d01e4010300001904010e1b060f0a15022b1b03010e14000907e80117c1020004000601d9011a89c0c4849f0fd2c0a8e8f90b96adf8cafb078e9d9e98b7059bc08dcdd303dce4d2eea902afb4b4ddbd029e89988eff30000601a90101828496ccd106000501a3013cd7a492d9050065019e01270bad03001a038601c0010be7024e9cc1cc8cdd0bad288b098601b685ecb88b5fadddafd52bac87c49b1a80eaf5dd08d5cea79f08918dca9307d98bbca902db84c3b102c8aebee301d09ca8b744000501e801b48dbd1fc69db312f6f88509b0efc104c0f1f502c7c1a973b0b16d95e32292ad1ec99514be9b26000701e8018da702000601e801e11ebf1d0bad06001a038601e0010400000006000601ed011a97a4cdea810fdae2e1f2e70b9ca1fce4a50791feacbfe9059ea0f5fbcd03dee0d4a1b702b0d4e495a3029fa0b2c7a130000601bd010182c8f4898f06000501b7013cf7add18705001901b20106f284f2f105000a01ad0102a681d0fb05000501a80101c5eab78b01b0b496fd0a003d019e012b01001b019e0117a7010bd5024ec5ede9be830bb32891098601b6e688f3955fe090ed8b2bc2fc83851a8ecab58308da98e7810895b3ef8d07dd9493b702dcbbfaaf02c9dc86bd01d18aafe97e80d9c745d8e5a31fd6f3ed1380f8db09b5ea9f04c3a2eb02c8eeb773edaf6dcfbd22a4b31ec99514c98570000701d7018ef902000501d70138ff1ebf1d0bb307001901d7010bd30103000016f702000bbf289d09861ab2ece1b5c50feba7d486c30ba88a8596f90799c0c98ecd05a3e2c6d7c103e2d8d787d302b395c384ef02a1cee7b7e501b8a6c1e9a90183d2af828b60c4f7e7f73db7c0cde32bf0e580d91aaa89b3cf08e3ade6c5089e80b98107e5a5c1d302dfaae8ab02ccb795f101d2e6becd7e000501df01a294ef1ff8a0e11394fa8709bfdfdb04c884d702cbc8d374e7ab6ec2f122c8bf1ec99514ded926000701df01929d02000601df01bb1ebf270bbf06001a01df01f60102000017120817194303040208070611000c01ef01c928a709861ac9e8f1df930ff98bddeca50bb1f68c96bf079fe2b6a5cb05a8aec9f9b703e5fcd9b29502b5a0e7b79902a3cae8eaf301b9c6f1a18f6198f8a3d12c96fcbedf1ac0fdf2b908eaffa69308a595cbf707ec89a89502e1dcc3fd02ced8b88701d49df5cb68000501ef01dfa7992094869713a5d0c109c881cd04cc80f102cde99575ccfd6fa38722e6c91ec99514f0df26000701ef0194fb02000601ef01ed1ebf250bc906001a01ef01cf010100000105182a067302030f26080c0c00000007141c2f020a0e14130603010c22000a06c9010bcb28a909861aceb4f581890ffbecc69a9f0bb3f28dc9cd07a182e5ddb105a9a497b3b503e6d0d9edef02b5d6a1f4bb02a3fd9ca8a901b9e6fadfbd61a9dee2e32c9ecdfead1ac5c8b29b08ecc2e68908a6cd82f507edb6efef02e299d6a702cf92a5a501d4c2cdb17e80d9c746ebc4bb2099cdd513a8fbb309c9d59704cce6c302cea2ef75e1a76fb6a522eccb1ec99514f4ad0194000701cc0195c102000501cc0139f71ebf250bcb07001a01cc01c70101000016b902000bcf28ad09861ad7ccfbc4f51081ae96f6930bb7ea90afe907a3c3c4ccfd05ab8fb2a7b103e7f8dae5a302b6c196eeff02a4e283a39501baa78ddc9961cbabe1872cadf0fdc91aceddb1df08efc9e5f508a9bbf0f107f091ffa302e393fafb02d085ffe101d58bfcfd60ee95f376000501c901a4dcd103000901c901ceb1e703000501c90189fb68e9ed22f8cf1ec99514fbc90e000701c90196cd02000601c9018b1ebf250bcf06001a01c901b801000503ad010bd128af09861adc98fee6eb10848effa48d0bb9e691e2f707a4e3f484e305ac84ffe1af03e8ccdba0fd02b6f6d1aca102a594b6e0cb01bac7979ac761dc92a0992cb5c2bd971ad3a7f1c108f18da5eb08aaf3a7ef07f1bfc6fd02e3d18da502d0bfecff01d5b0d4e360feecad6d000501e401aaa48f03000901e401cf97b903000501e4019ea568fbf322fed11ec99514ff970e000701e401979302000601e401951ebf250bd106001a01e401b10101000014020102140d0e05270431020a0b01011016000701d10116a302000bd528b309861ae5b185aad71089d0d080810bbdde94c99307a7a4d2f4af05adf09ad5ab03e9f4dc98b102b7e1c6a6e502a5f99ddbb701bb87aa97a361fddf9ebd2cc4e5bcb31adcbcf18508f494a5d708ade295eb07f49ad6b102e4cbb1f902d1b3c7bb01d5fa84af61a099a13ae6dcff20b5b38b1084df9708b39fc904d0e2dd02a59ff176c6f9699fff238ad51ec9951586b30cb2eb068ed103989f01d5b96fe73aa91ebf250bd50a9509cf0983038101e701a5694d372321150f0b070503011316a2010201ca00270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block20 (.nil))
      22 2888 0x4020e0603570840520a160509030e0f000a03ac010601d80118b697adebeb0ed3dae8a78d0abbe5b89bf712000c01c60103beccbdb3fd06000601c001028bfad885cb06000601ba0179e6a882c505000501b50138ebbdabed05006501b001270ad103001a03b601a9010dd90249a2c689c3c10ad127af098606d4cc9891e304f19ea2e2af029c99b2dba101aac2b883c759a8f2d79928cce2d69718ae8880c1088fadaaeb07cf97e8ef079adbd9fd02c587f8a502b3c99dff01c384e1e356000502860181cba11dc6c58f11ddc38908e4eaf5049caeb902b2e2fd6c89a566a0ff1ffdd11ec9951398970cb2eb06b2dd02f49301dfa56fe735951ced200ad13b001a03b601d4010300000b041d11041a0101802a0e0207120006120102072f0b0e2d030c030918010c0d000b1d9b011b83020004000601dd0118c3fbb7d1cd0edbfda1b0fb0ac1d9bcb5a112000c01cb0103c0c8bee78b06000601c501028d91f2bded06000601bf017aab85bf8305000501ba01398bc6ea9b05001901b5010509c1014c01b0012801001b01b0011b82010dc50249cbf2a6f4e70ad727b5098606d8ada6b99504f3ff8b90a9029db9e2938701aba2d4bed159dba694cf28e3d7958118bbe7bfe70893f7eacd07d3be8de9079ee4b18b02c6bfafa302b4f6e5d901c3f2e99557000501d301a6a3871dd79bc911e7c3df08e9e5d3049edfaf02b4908b6cc6a366dad9208fd71ec99513a3810cb2eb06b6ab02f5e501e0a36fe735b31ced200ad73b001a038301c10100050d86010601d80118d1dfc1b7af0ee49fdabae90ac7cdc0cecb12000c01c60103c2c4c09a9906000601c001028ea98cf68f06000601ba017aefe2fbc105000501b50139abd0a8c905006501b001270add03001a039c01dd010db90249f59ec4a68d0add27bb098606dc8eb4e0c704f6dff3bea3029eda91caed01ac82f0f9db5a8dd9d28528facbd3eb18c9c6ff8d0898c2aaaf07d7e4b2e307a2ed889902c7f6e6a102b6a4adb301c4e0f0c756000501ec01cafaed1de7f28311f1c4b508eee0b104a190a502b5bd996d83a16794b320a1dd1ec99513adeb26000701ec01f7b702000601ec01d11ced200add06001a039c01ae0103000015010424071804011420090704010e140007039e011aad020004000601d80118e48fcebf870eefa2fbf2d10acfbdc69b8312000c01c60103c594c2898106000601c001028ff2daebe706000601ba017bcbb4f6e905000501b50139d6b2a6b105006501b0012701001b01b0011aac010d9d024aacaeebbd950ae527c3098606e18ff2bfdf04fab6a9a69b02a0affbbff501ad8396f3935ad0f3cecd299991d2a318dbf0fe95089ed0aa8707ddc28edb07a8a3a78102c9ebafc902b88be2ab01c5f3cfdf7e80d9c741fbeff51dfe8ffb11feeffd08f5aed904a4a6ed02b7a4816dd4c967e1ab20b9e51ec99513bca30182000701f701f9cf02000501f70135f91ced200ae507001901f7010d01000510b201050504321114010319180203070a02011011000a13d5010601e201198dbbebf0ad0f888aa7909b0ae199d2e78112000c01d00103cb88c6a2ab06000601ca010293b8aa94cd06000601c4017d99cdaca305000501bf013ab6cee1bb05001901ba010503a6010a01b5010503a6014201b001290af703001a03c601c5010ce5024ba8b3c3d1870af727d5098606ecb39db5f50582d8e2b08902a49189e7a701afa3eca4b15be88e86ef29ddef8ee119858fbc8708acafe9ad07eab4fdc907b4bdacab02ce91d4c302bc94b9b901c8bde5f57e80d9c742e9f7a71eb093a9129cf1ff09849ef304abb9cf02bbabab6f8bc3698eb920eff71ec99513dce10181000602960102fec503000502960136d31ebf200af707001a03c001e2010300000e21131d010a33010a010a10000b09c1011991020004000602820119a4b7fc99fb0f95eeb0f5fd0aeb85d9e6c706f2d58accf318000601ea0103ceacc8cced06000601e4010295b4abc7db06000601de017e8c93e6b505000501d9013aec899edd05001901d4010509c3010a01cf010509c3010501ca0101bf86d0c905000609c301909cf0890188bbcbeb7e80d9c75be3ea9d56ebdee75097dbf319003901aa013001001b01aa011990010cc9024beda7f4cdf10b8127df09860587a4e5d1ff02a69cae99d101b0c49bdc975cbc8ec2c92a8486cce7199c83faf108b481a8fb07f1ca90bf07bba192ed02d0c3b09502beb5dbcf01c9f59cf351000501d301a789d11ecbf8df12adc8b9098cc0e504afb5e902bdcbed6ff19569eecf218e811ec99513eee726000701d30181a302000601d301851ebf1f0b8106001a02fd01c80100050d81010601d80119c4cc9387b50fa9948bb7d30af8e9e3cca906fbb7d6d3bd18000601c00103d2f8cbeee306000601ba0102989593f5d506000601b4017facc39e9b05000501af013bb6f4daf305006501aa01270b8f03001a038001c9010cab024ccde4b9969f0b8f27ed0986058ddc83e7f102a992c7c6bf01b2a4de90d95db1dbfcc72ab9c18a8919bc8db99f08bed9e8b507fbce91b107c4e088e302d3efb0bb02c1cad8a101cbf683bd7e80d9c743fcd6bf1ef2ed9112c4f4d7099889eb04b4fda702c0dfe370ffbb6af5a121b88f1ec9951488897b000701d601858d02000601d601cb1ebf1f0b8f06001a038001a40103000018b7020009000601d80119cde499cba10faed5dc93c70afce1e6b2c506fdf8b5c38918000601c00103d4a0cce69706000601ba010298f9faf0c106000601b4017fdaac9bef05000501af013bcca5d9e705006501aa01270b9303001a03ce01b6010c9f024ce9accce1e30b9327f10986058fc79edbed02a9fdbcc18301b2e4f18db55dd3a8faeb2ac8e489a519c5a2b8e308c1e0e8a107febcffad07c7bb989702d4e9d58f02c2beb2dd01ccbfb38950000503ce019591831efdfc8d12cbcabb099bb0ff04b6c8cb02c1d39771a88f6b9bdd21c4931ec995148fa526000802a4019901000602a401df1ebf1f0b9306001a03ce019b01040000113318161a100303040a020802010e14000506f301010700810000000018ad02000c0006028a0119d2b09ced970fb1b6c4c1c10afedde7e5d306ff98e4faef18000601f20103d4f4cda1f106000601ec010299acaeadf706000601e6017ff1a0dad905000501e1013bd6fe99a105001901dc0106f284f204000b01d70102a681d004000601d20101c1e1dffd05000703b301a2f5bd018ab3c4c708000503b3018acae15889c2f35097dbf344a1aea540cb9fff3ae6dcff17003501aa01320b9503001a03a301ac010c97024cf790d6c7c50b9527f309860590bcec95eb02aab2f6fea501b384facbe35de48fb9fd2ad0b5c8f319c9ecf8c508c3a4a89707fff4b6ab07c8e8dff102d5a6e7b902c2f89ffb01cce48aef50000503b601a1aea51f83c3cb12cef5ad099d84c904b7ae9d02c28cf171bcb96baefb21ca951ec9951492f326000701f90186df02000601f901e91ebf1f0b9506001a03b6019601040000189b0200090006028e0119dbc8a3b1830fb6f8959db50b82d5eacbef0781d9c3eabb18000601f60103d69cce99a506000601f001029a9195a8e306000601ea0101809f89d8ad06000501e4013becaf989505001901df0106f284f2f105000a01da0102a681d0fb05000501d50101c2a796a101b0b496fd0192d7a9e1018ae58ff37e80d9c75dabf7d51c003901bd012e01001b01bd01189a0104060e11120502020202020a100e01030201010214054d92d8ea93890b9927f709860592a88789e702ab9debf8e901b3c58dc8bf5e85dcb8a12adfd8c88f19d381f88908c6aba8830882e3a4a707cbc3efa502d6a18c8d02c3ebfab701cdadbabb7e80d9c744b9e8e91f8ed2c712d5cb9109a0abdd04b8f9c102c380a571e58d6bd5b721d6991ec995149a8f0cb2eb068ed10387eb01d5b96fe737fd1ebf1f0b990a9509cf0983038101e701a5694d372321150f0b07050301130c8d010401c100270101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,2,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0x10e90200051d01db021c0403490f023402010c09040c0510d91200056801c90100050601bf0100056201ab0219052b0111180401010d210205150e0510a9021516011f011001061205011917080501030912050400001099020c01100917010c05761907011a0b04083f00057a01109102115d63010f054f0b020701010c05108f02030000108d1900050601890100050601850201000010830700050601f70100050601e90100052101e30205031f12170118181305040f0101030110050fe1020300000fdb1c00050601c9020100000fc7020d341b0610010118170109040304040110050200000fb502012100430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block22 (.nil))
      36 233 0x12e1020e06040e0a081429310410070c0512df0203000012d51900051e01cd02050204141305181104032c1102020107100502000012c919000506019901000506019302010000128f0700051f01fd02140413231b0804010217190d0b010e0511f91400051f01e70100051f01e3020413611404090a0502040e0103010e0511e11400051d01d30100051d01c502131d0d14110f0930100501030c0511c31200052901bb0100050601b10100052301a7021c300414090305050101181305030b020504120511a502030000118b0201000011832400050601fd0201000010f902010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block23 (.nil))
      36 201 0x15a702010000158102110104160408141b0a04024602020e0514ff1b00051d01ef0100051d01e30203060630171918020d0304030c0514e11200051d01d10100051d01bb020e0c110801180b0d170132170c0514b90203000014b118000506019b02010000148f0700050601eb0100050601e10100050601d30100050601cd0100050601c50100050601b50100051c01b102120307180413311404100806070c0e0502000013a302010000138d0213090c030917191302022e10020306011005023100450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block24 (.nil))
      36 369 0x1997020e0406170a1d0a1502180c0d0c0b01011005199502070d021207011817011503300d090201100519912c00053c01cf0100050601bd0100053601b3023e08021105170201090f11060113031a0c0d120518b1020803042d030672090f15190410070e0518af02050000189f0201000018850201000017e1020f1006040a2617310204060902020e0517dd5000051d01cf02030305022f191701070e0316041003020101120517cb1800051901c7021a06021714071107111c1d1402010e0517c30203000017ad1a00050601fb0100053901d502111c030f320402161a030c07010f00057d0116d10200054301cd020d030a182d14052b0502020b01030503100502000016bd1900050601b70201000016a7021002082f0312060e030711060118070501090102140516a30203000016910201000015e70203050211040130027206181a14030e0515e50203000015bf02150c0318180e22151b0208020a010101100515bd02035c00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1301,2,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block25 (.nil))
      20 1267 0x1ef702000a9726f5098601ed85ccb7dfb34f81eee7f5914a91b9e6e6dd4692efedbca718db93a2a29f17b0facf948d0ee9f1fafaf906ded6dae6b704f8d0d3d3d3029fc7c8f7bd01acc4c5ae8b55c1d6b08f298a9cda9b17a997c7a7089bd2c59f07e387ed8d02b79ae4e36b000601d101badcefd554f0849b3e9efac71ca5ac8910fce79f08b4f3930485aaef02a5d9cb67bbe361f3991ecf971ec99512afc108acef068feb02e4a501d5e369e532f31ced260a9744001a01d101f601000606c7019b26f9098601ede2deebfdc74fa0f4f9a9ed4aaecacac48946aeb88187eb18e4ee98ec8317ba92d5d7f90eefdbdbdab506e1a9d89dbb04fac99ec8e702a0b8c889e901ad88ab9fbf55e3a3aeb3299aaeef8f17b2acc6eb089eefe38307e68eecf902b89589b766000601d101bba69fa15591b18f3eb7b58b1cb0bb851183bd8308b89aa70486f69302a6ccff67e4b76299d51edb9b1ec99512b6dd08b09306929f02e5b101d6b769e533871ced260a9b44001901d1011ed102000601d101a72785098601effa9688d8834ffe87adc8814b85fcf5dc8d478190bbeab71981fefcc9af17d5dae9a3bd0f8198fdf8e930000701d10180b2ffa8a302a38bc5c0ed01aed3dcf3db56c88aa99f29cae5adeb17cdebc5b708a8c7bcaf07efa3ecbd02bb83f7b32f000701d10182ae8503000501d10180e4d71cd1e7f91197beaf08c28fe3048bd7ff02a9a79b68deb3638d891effa71ec99512ccb108b9ff068ed102e8d52f000601d101c31ced260aa706001a01d101e901010000000aa92787098601f0a8dfa2e78d508dcab6a2af4b94c5a7cae3478ef4c5d0991986ecb7eea117daa6ecc5b30f848deea8c737000701d40181afa4e2ed02a3c4858a8301aef5cfecb556d8f0e8b129d2eeb8a517d2b6859908aa968ba107f0e7acb302bbc189dd2f000601d401bda785eb04000501d4018d81f91cd7afb7119ae9a108c3e3ad048cbdd102a9e0f568f2dd63a0a71f85a91ec99512cfff08bbd1068ed102e99b2f000601d401cd1ced260aa906001a01d401d9010100001da902000aaf278d098601f1b4baf194ab50bc93d0b1b94bc09ebd96e547b8a0e381bf1995b4e9dcf717e88af6ab950f8cecbfb7e13a000701d10184a49592cb02a4edc3e5c501afdba8d6c3578ba4a5e729eb89d7d317e095c4bf08af81f7f707f5b1ec9502bcf8c0db2f000601d101be958d9d7e80d9c73fb1d9df1ce885f111a4e9f708c8de8b048eeec702ab8e8369afdb63da811f97af1ec99512dae908c0c7068ed102eaed01d5b969e533eb1ced260aaf44001901d1011da801020000000ad127af098601f7cc97ad94d552c487e4b1c74db7ed8cf09b49a2c689c3c119e7f9d9d08918b697adebeb0fbeafb5e39f0a80dd8e9ed30594e591f6b502acadfcc1bb01b49bcadabd59a8f2d7992af4a489ad18ae8880c108cabab589088fadaaeb02c587f8a502b6ddd2b901c384e1e37e80d9c74181cba11dc6c58f11ddc38908f0b1f3049caeb902b5f6ab6c89a567a7b91ffdd11ec9951398970cb2eb06b2dd02f49301dfa56fe735951ced260ad10a9509cf0983038101e701a5694d372321150f0b07050301131bb1010100001b89021a1106010b25110f09210c030501010110051b8702010116021304077008450f0402010e051b85020500001ae3020100001ab30207030201010e20041066480e0405010110051aad0203000019cd022d072c1507300b020b010a0519c7020302b900250101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1301,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 246 0x10e90200051f01db0215071b1d13013015030b050503010e0510d91400056401cb0100050601bf0100055e01ab020c18013d050c1228050201010c0510a9020702040204011c200a02584d03090f0110050400001099020e0e1021031404161a110a0602010c0110050200001091020b0144210104022310010c090c05108f02030000108d59000506018b0100050601850201000010830700050601f70100050601e90100052101e30212020401180f0218061204320113020410050fe1020300000fdb1c00050601c9020100000fc7021c141503111c0201180e0603010306080303010114050200000fb502012500430101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1301,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block27 (.nil))
      36 225 0x12e1020c080b3001170104140c240315010e0512df0203000012d51b00052001cd02250c11060118170130020205070101040102120502000012c91b000506019b01000506019302010000128f0700051d01fd02194f160118160c08010501010c0511f91200051b01e70100051b01e3022c071514131b1d1005010a0511e11000051f01d30100051f01c5020f061b0418101d010119080212150e0511c31400052101bb0100050601b10100051b01a7022c2b03060f0419090d030a0511a502030000118b0201000011831c00050601fd0201000010f902010900450101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1301,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block28 (.nil))
      36 205 0x15a7020100001581020e11193010031604031a0f0106010e0514ff1b00052101ef0100052101e302120b0d0e140404080c0c053702120401100514e11600052101d30100052101bb020c02240c0b1405110615041107021403100514b90203000014b11c000506019b0201000014910700050601eb0100050601e10100050601d30100050601cf0100050601c50100050601b70100051c01b1020e09090a0a1c141701280a07030d0e0502000013a302010000138d02060d120b2e122221040305040c05022d00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1301,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block29 (.nil))
      36 392 0x19970207120401121f154605010a05199502160a12260c11040201151d070f010e0519912400053801d10100050601bd0100053201b302040301010c0d17011661172c08150101100518b1021729010106300a2605010f040c0518af0205000018a10201000018850201000017e102190a25310a0c15080304050a0c0517dd4a00051901cf020101290712067303020d030821100e0517cb1400051501c7020d1d17330f140f0b0b010a0517c30203000017ad1600054e01fd020e0815013626031e0b06010502010e0516fb1400051701d502010a0d01180a21050f2a0e020c0516d11200053d01cd02010d1d24110718180207050303010301100502000016bf1900050601b70201000016a9021202042a121e03042b05090706030e0516a302030000169302120e181811190318010217010e070301100516910203000015e902120d170211062c300f07010402010e0515e70213210b0d29050212051c070805020e0515e50205000015c10204442d01020b0c130603090d0c0515bd02037a00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block30 (.nil))
      20 1428 0xa9726f5098601e0a589c6e0894ae1d8c2a0834692efedbca742afe2a1b7a517b0facf948d168ff68b92b70e83e395f2bb06b0a1b8bfd504d6cbdcd0e902908b92eac701a3a0a4f39150f4dfb3dd26efa7a1c11688c8c8a507e387ed8d07adc2edb702b79ae4e302a6bbbe9901badcefd572000501d4019efac71ca5ac8910fce79f08b4f3930485aaef02a5d9cb67bbe361f3991ecf971ec99512afc108acef068feb02e4a501d5e369e532f31ced260a973b001a01d401f7010100001ed302000a9b26f9098601e0fd9abd9f854aff88e9dfd746aeb88187eb42c9eccaccb117ba92d5d7f91698ceee99bb0e89a4e6ceaf06b2e297afa104d8b6f7c4e50290f687e58b01a3e0b7efed5194c4fd8926fecaa0dd16919eb9b107e68eecf907b0b4e8bb02b89589b702a7af98d501bba69fa1779cf3853eb7b58b1cb0bb851183bd8308b89aa70486f69302a6ccff67e4b76299d51edb9b1ec99512b6dd08b09306929f02e5b101d6b769e533871ced260a9b01ba001901d4011ed202000501d401eb02000aa72785098601e385cda0dbf94bd799e09ed3478190bbeab743988bc68bd517d5dae9a3bd16b2d997aec70e99e9d8e28b34000701d401ddf8c8a0d90293b6e6d4d701a5a0f0e68151f3f5d98d27acb39eb116aba08cd507efa3ecbd07b98ad9c702bb83f7b302aa8aa88901bd82ae8539000501d40180e4d71cd1e7f91197beaf08c28fe3048bd7ff02a9a79b68deb3638d891effa71ec99512ccb108b9ff068ed102e8d52f000601d401c31ced260aa706001a01d401ea010200001ddb02000aa92787098601e3b1d5dbfbb74be5f1f3febd478ef4c5d09943a590dad69b17daa6ecc5b316b785c8f2890e9ccac190853a000701d101deee95dad70293eca191f901a5c0faa4af5283e8bde327b484ddff16afcb859b07f0e7acb307bac3d78902bbc189dd02aac495a701bda785eb39000501d1018d81f91cd7afb7119ae9a108c3e3ad048cbdd102a9e0f568f2dd63a0a71f85a91ec99512cfff08bbd1068ed102e99b2f000601d101cd1ced260aa906001a01d101da01020000000aaf278d098601e4b5ef8dd9f14c91faaf9dfb47b8a0e381bf43cca098b5ed17e88af6ab9516c48addbccf0ea4ecfa99f337000701d101e1cefe88d102958cd0c9df01a6a196dfb952b3c0ebe527caf99ce916bccbeeed07f5b1ec9507beeecfcf02bcf8c0db02abf1dd8101be958d9d7e80d9c73fb1d9df1ce885f111a4e9f708c8de8b048eeec702ab8e8369afdb63da811f97af1ec99512dae908c0c7068ed102eaed01d5b969e533eb1ced260aaf79001901d1011da901010000000ad127af098601eaa2fefcf18f4e8bd4fefb8549a2c689c3c145a9f7f6a99318b697adebeb178dfda7b8b10ed3dae8a78d38000701d401f19ea2e2af029c99b2dba101aac2b883c754c1e09b9b28cce2d6971786a5f093088fadaaeb07d7b7a5b102c587f8a502b3c99dff01c384e1e339000501d40181cba11dc6c58f11ddc38908e4eaf5049caeb902b2e2fd6c89a566a0ff1ffdd11ec9951398970cb2eb06b2dd02f49301dfa56fe735951ced260ad13b001a01d401b1010100001b8b02000ad727b5098601eba798aecfc94eb7ddba9ac349cbf2a6f4e745d187b488e518c3fbb7d1cd179b82bc82f70edbfda1b0fb09bbe8dda1e904f3ff8b90a9029db9e2938701aba2d4bed154f1b8c99d28e3d795811793a6d9e50893f7eacd07dbe29df702c6bfafa302b4f6e5d901c3f2e9957e80d9c741a6a3871dd79bc911e7c3df08e9e5d3049edfaf02b4908b6cc6a366dad9208fd71ec99513a3810cb2eb06b6ab02f5e501e0a36fe735b31ced260ad70a9509cf0983038101e701a5694d372321150f0b07050301131b8a010200001ae5020100001ab3020d05080e011917180b0e18020709060110051aad0203000019cd020f0d150101011e0e01031712071809090601120519c70203029500250101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block32 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1303,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1231component_11Block15 (.cons rankEight1155Head1231component_11Block14 (.nil)))))
      21 1310 0x1ec102000a9b26fb098601e1a9bcfa91e74b8de9d3b0cd46bca49c9be942c9eccaccb117bee1b489a31698ceee99bb0e8c879f9f9506b483a5bcdb04d9ad8ab5870291abe1e9c901a480d4a5df5194c4fd892786a0a1af16919eb9b107e7d3a0a307b0b4e8bb02b8d2bfed02a7af98d501bbcb8cdb779cf3853ec3d9c91cb685e71186e9f108b89aa70487dca102a6ccff67f8ed6299d51edb9b1ecf9712b6dd08b09306929f02e5b101d6b769e533871ced260a9b01b5001901d1011ec002000604f601a72787098601e3b2a3e0f5a34be68bf5d1e1478f8cf9daed43988bc68bd517daaefdf3cf16b2d997aec70e9ccfb1f8c930000701d101deefe5fdc30293ecffe7cd01a5c1b38afb51f3f5d98d27b492a18b16aba08cd507f0ea86cf07b98ad9c702bbc1f68102aa8aa88901bda7c6e739000501d1018d97cd1cd7b9a3119aef9508c28fe3048cbf8502a9a79b68f381638d891effa71ecf9712ccb108b9ff068feb02e8d52f000601d101c31ced260aa706001a01d101d901010000000aa92789098601e3deb4f285ed4bf4e6fbaccf479cf3ded08343a590dad69b17defbf4f08116b785c8f2890e9fb0dfdce737000701d401dfe5cac9cd0294a2c4e7a301a5e1c2f1955283e8bde327bbe5a18516afcb859b07f2aded8107bac3d78902bbff94af02aac495a701bdcca5e939000501d40199b7a31cdd81ed119e9adb08c3e3ad048da4eb02a9e0f56987af63a0a71f85a91ecf9712cfff08bbd1068feb02e99b2f000601d401cd1ced260aa906001a01d401c9010100001d9902000aaf278f098601e4e2e8a5b7cb4ca0f88cbd9947c6a88dafc543cca098b5ed17ece2d9e59716c48addbccf0ea7d4e989c13a000701d101e2c6f8adeb0295c393e6a501a6c1f2a3e352b3c0ebe527d2dea0f316bccbeeed07f6f9a09707beeecfcf02bdb6efb902abf1dd8101bebac2ef7e99bf9d3fbe96a51ceddbcb11a89dad08c8de8b048fd69d02ab8e8369c4b963da811f97af1ecf9712dae908c0c7068feb02eaed01d5e369e533eb1ced260aaf79001901d1011d9801020000000ad127b1098601ead18bc8d1b54e9b83edc5e749b0fbc0f7bb45a9f7f6a99318bafec0a7e9178dfda7b8b10ed6cbf3b1bf38000701d401f299a6bb95029cd1a8e0db01aae3feed9d54c1e09b9b28d4e1a08d1786a5f0930890f9ece907d7b7a5b102c5c7f3c702b3c99dff01c3ab929139000501d4018eb0db1dccadb511e181d308e4eaf5049d98e302b2e2fd6c9ec766a0ff1ffdd11ecf971398970cb2eb06b2dd02f49301dfa56ffd35951ced260ad13b001901d4011ba3010100001afd02000ad727b7098601ebd5befc83934ec794fed6b149daafefd6fd45d187b488e518c8e5a59cff179b82bc82f70edeeffcde9909bdd79787f304f4fad49fb3029df1f7dfdd01abc4ae9feb54f1b8c99d28ebda9ffb1793a6d9e50895c59fff07dbe29df702c6ffced102b4f6e5d901c499af977e99bf9d41b38fdd1ddd879311eb84a508e9e5d3049fca9502b4908b6cdbd166dad9208fd71ecf9713a3810cb2eb06b6ab02f5e501e0a36ffd35b31ced260ad70a9709cf0983038101e701a5694d372321150f0b07050301131afc010200001ad702060404040419010411032f011701180a0803030114051ad50211041005042227171c0707090c050400001aa7020a0e1601010a090d28141c090107070110051aa102070b06151b4106010f090207030a0102100504000019c10208050110071303790f230e130f010e0519bb02230a010c090517010a0e18181703070c0101010114050402e1002b0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2347 0x10c702000ea72b81098613d3d9a9998f08f7bfefe8c106c6c8b8b38502fd95a5a2eb01e4d9c9c88d77e5e3be9336b9f384fd20d5f89ccb0af1fdb4990a9bf5bac509d9aeac9b03b3fcbe97039de4e48901baec9ad376f3b3ef3b8eb2ef5d000501b601fe99d903000d01b60190f99761b9bf2b83a71ebd9112b8a30bddff0692e102e2d301d6c91b000601b301210ea703001a01b301c601000a049501b72b91098613e9d795a49f0981bef2b3b106cdf2b1e1b50380bfd0e6bb01e6d9b0bdbd78ebe2c4e336f6e6fcad20fabde49b0afe94cc890aa7acb0f509e49ae9eb03b7e490a703a1b3cdf901bcbd99a371eb95a13bd0c1ff58000502df01a1cc9703000d01b001929ba756e3ed2bb3b712ccf30cb2eb0699d102e2d301d8b918000801b301b701001a01b301b1010103000602e20110a102000ec52b9f0986098a9e84d4f306d4a78bf9ff0383b4d6f1d101e8b99ac49779e181dac937ac8cb4e7219abad2f10b88e8f0fb0ab1acb8bf09edd9dfe103bb8ee89503a4c8cacb01bdf4888978ece29d3c8aaf9d5700050de001a1e9bb03000e01af01a99561b9bf2bddc51ebd9112def90bf6cd11000801af018b01000801af01c501001a01af01a001000505ba019902000ecb2ba50986098dfdd5d0fd06d786e9bbb10384d4c79aff01e9999190997a93a1ad8737c2f7f1c921a894dddf0b8db1c9f50ab5d184f109f1e2b6ef03bcc5d6fb03a5f692a501bec2b7c77388f9ad3ca39455000602dc01b891ab03000d01b00193e5fb61b9bf2befcb1ebd9112e6d70bfbc312000701b001dae502000801b001cb01001a01b001980100080fa201000ecf2ba909860990bdb6a3d906d8f1a7e6fd0385bf928bf301e9d98aedc57ab4e18edb37d294efb521b1a68fd30b90b7aff10ab8bee2bd09f4bdc6a303bdbfcbbf03a6e9ece101bef6d79b73a8c0c93cb3d8d754000501ac01bcd2af03000e01ac018ebf61b9bf2bfbcf1ebd9112ebeb0bfee711000801ac01a101000801ac01cf01001a01ac019301010000000ed12bab09860991dda6cd8706d9e6c6fce30385f4b7c4ad01e9f987dc9b7ac5c0ffc537d9e3aeab21b5eee8cd0b91faa2ef0ab9f5d1a309f5eb8dfd03bdfcc5e103a7a3d9ff01bf90e78573b8a49755000901af01bef2f103000e01af01a2e161b9bf2c81d11ebd9112eeb50c80b911000801af01bf01000801af01d101001a01af019101010000108d02000ed52baf098609949d879fe306dbd185a8af0386df82b5a101eab981b9c77ae780e19937e980ac9721bf809ac10b958088eb0abce3aeef09f8c69db103bef6baa503a897b4bb01bfc586d973d7ebb358000901af01c3b3f503000e01af01cba561b9bf2c8dd51ebd9112f3c90c83dd11000701af01dbfb02000801af01d501001a01af018c01020000108b02000ed72bb109860995bcf7c99106dcc6a4be95038794a7eddb01ead8fea89d7af7e0d28337f0ceeb8d21c3c8f3bb0b96c2fbe90abe9a9dd509f9f3e58b03bfb3b4c703a8d1a1d901bfdf96c373e7cf8158000901af01c5d4b703000d01af0194dfc761b9bf2c93d71ebd9112f6930c85af12000701af01dc9902000801af01d701001901af01108a02000501af01ff02000ee12bbb0986099bdca997f706e190c0ab9303899ee387fd01ebf8eed1cb7bcbc086953896d7a5db21dab4b09d0b9e91badf0ac5acc7d30a80d7cbcd03c1e497f103aaf2c3ef01c0e1e5d574b6c18752000901a901d0f78103000d01a90195c4f161b9bf2cb1e11ebd911383850c8dc912000701a901ddaf02000601a901200ee103001a01a901fe010200000ff102000eed2bc7098606e6cffbadf7038bdec3dad901edb8dbe9cf7cafffab9138c4ae9f9f21f5e8c5f90ba7a2ecd30acdf5e0b70a88e8f9e903c4d1f5bd03adcdd3a301c1fec4d1759596db52000901a601deba8d03000e01a601bebd61b9bf2cd5ed1ebd911392c10c97b511000701a601dee302000801a601ed01001a01a601f001000508b1010ef32bcd098606e9afd8efa9038cfeb4848701ee98d2b5d17ce29efdcf38db99dc812283c2d0e70babebc5cd0ad29aace90a8cf1d0f703c688e4a303aefb9afd01c2ccf48f75c4c1c549000901a901e59bd303000d01a90196fba361b9bf2ce7f31ebd91139a9f0c9cab12000701a901dfbd02000801a901f301001a01a901e901000504cd01e302000ef92bd3098606ec8fb6b0db038e9ea4adb501eef8c981d37d94bed08d38f28598e322919cdbd50bb0b49ec70ad6bef99b0a90faa88503c7bfd38903b0a8e2d701c39ba3cd75f3ecaf4c000801d00110ebfd9904000d01d00197b88961b9bf2cf9f91ebd9113a1fd0ca1a112000701d001e09702000601d0011f0ef903001a01d001e20102000006090e13121e170124050c0e01010314000501ea010104021912061008541c01071217071107011213000b01d4018b2be509860391fdf5a9bf01f198ace5d97eab9dc7c739b6c7cf8922baaafc9f0bbe8ea9b50ae3acdeb12a000601d401cbe49fbb04000701d40186b2877781eced07000901d40180a1eb03000d01d40198eebb61b9bf2db08b1ebd9113b9970f000b01d401a501000801d4018b01001a01d401cf01010000470106121302020106250201010118120104100405011600000009182b030e07040118180501060a02011030000a03e5010f8d2be709860392b39ae1f901f1b8a9d4af7ebbfdb8b139be968dff22bef3d5990bbfd19cb30ae4e3cd972b0006019d01cca199dd040006019d01c5a0c1f17791d0bb080009019d0182c2ad08aff8b5070009019d019982dd61b9bf2db68d1ebd9113bbe10cb2eb120007019d01e2c3020006019d011e0f8d03001a019d01cd010100000fbd02000f9d2bf7098601f3b890c9df7fc1fcbf8139fb8a85af22e3b99ce90bcbe8b4a30af09ac3c72e000701a10188ebed03000601a101c6f1c0c15ce895c908000901a10194c6bd08b881fb07000a01a101a4ed61b9bf2de69d1ebd9113d0b10994b911001101a1019d01001a01a101bc01020000010700810fbb02000f9f2bf9098601f3d88db8b57fd2dcafeb3a82d8c4a522e881f5e30bcdaba7a10af1d1b2ad06efa9e3bd03d0c5e68f02a58df6bf01c78bd0ab5cf4ae833acfcaf31ad2dc9d1196e6ff08b98fe903e79fbb02a4acbd019ab98f61b9bf2dec9f1ebd9113d2fb0995d3068c9d02e2d301d4e56fbb32d51eb31d0f9f0a9109cf0983038101e701a5694d372321150f0b07050301130fba010201a400370101000100
      (by decide) ⟨915, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block33 (.nil))
      29 2026 0x11ed02000dbb2a9509861ee9c2ba828512bfa7efce8308b486beaf8d06958da59a8102e6d7bfbaaf01d79af2efe970dda9f1b7339ee4bf991edfa2d98f0a9fe0f38509cee2dbc10990928c9f039aa0f3eb0385b0d9b501afeee0d96ff1d9e35f0008099a010ffeb7ab04000d01e00188b2eb61b9bf28bebb09000701e00185b302001101e001bb01001a01e001ec010200002701061a27010714021a3f3a12070e0000000c121b40041915010203031323000c039801c52a9f09861f80b5c5a2fb12cd86c394fd08baa5effdf30699d7c186ff02e8e1fad4d101d8bae3999771b189a5c933c4ecf9e71ef68e95f10aa7afb1fb09d5f585bf0996f5f2e1039cd1d7950387d1fbcb01b0ec938970c4e99d3af9b1835e000501b80189eabb03000e01b801989561b9bf28dcc508000701b8018dcd02001101b801c501001a01b801db010006039801cd2aa709861f92deb4d6f312d885b99ac508bfa5b1a3ab069dacbdde9702eab790b6b901d9bad6d3ef71f488e8f133e3a6f5bf1f88b0f9d90aadbafdf309dbd0c0d7099cac91c9039ec5c09d0389b9b0c301b1d4d2b17187a8e53b9c9bbb5e000501e00193aab303000d01e00189e99d61b9bf28f4cd09000701e001949502001101e001cd01001a01e001cd0101000009030d021818143403100201021200050d9f011204041819082302020d08350c0d000a0ecc010dd32aad09861fa0bd889ded12e0a4d1dedb08c385829fb506a08c9b9fc902ebd780dfe701da9acd9ff172a6a8bbaf33fa92b2a11f968b84c70ab283d6ed09dff58d8909a0b4e8d7039ffcaf83038ae6f89d01b2a381ef71b998bb3bb6aba55f000501b8019abaad03000e01b801a68361b9bf2986d308000701b801998b02001101b801d301001a01b801c30100050d8d010dd92ab309861fae9bdbe4e712e8c3eaa2f108c6e4d39bbf06a2ebf8e0fb02ecf6f1899501dafac3ebf372d8c88ded3490fdef831fa3e58fb50ab6ccafe709e499d9bb09a4bdbfe503a1b39de9038c94bff701b2f1b1ad71eb88913bd0bb8f5f000501b501a1caa703000d01b5018ae2e961b9bf2998d909000701b5019e8102000f01b501220dd903001a01b501b90101000011b102000ddf2ab9098612f0e382e78708cac4a497c906a5cbd6a2ad02ee96e1b2c301dbdabab7f5738ae7e0ab34a7e9abe51fb1bf9aa30abb9588e109e8bea5ed09a8c696f303a2ea8ccf038dc287d101b3bfe0eb729cf7e73beacaf962000501b501a8daa103000d01b5018b9fcf61b9bf29aadf09000701b501a2f702001101b501df01001a01b501b001000501b5019502000df12acb09861389c0ccb3c908d5e3978be706adeaeee6c302f1f6b2aecd01ddfa9e9bfb74a1c6d7e534ecabe28b1fdacdbaed0ac8ef93cf09f5ac8b8309b4e09c9d03a78ed9810391cadedf01b5aaefa573b2c6e958000901b501be8a8f03000d01b5018cd68161b9bf29e0f109000701b501b1d902001101b501f101001a01b5019401020000118b02000df72ad109861391dfe4f7df08d9c2e887f106b0cacca7f502f396a2d7fb01deda94e7fd74d3e6aaa33583979eed1fe8a7c5db0acdb7ecc909f9d0d7b509b8e8f3ab03a8c5c7e70392f8a6b901b5f99ee373e4b6bf5e000901b101c59a8903000e01b10192e761b9bf29f2f708000701b101b6cf02001101b101f701001a01b1018a01020000000b2ad5098613979f9ffac308dc82c8dacd06b2b58ad3c102f480edc8ef01df9a8ec5a974f5a68bf73592b49cd91ff1b8f7cf0ad0bdd2c509fcbeb58109bbc482df03a9bfbcab0393ec80f501b6adbeb77485d6a35a000901b901c9fa8503000e01b901bbab61b9bf29fefb08000701b901b9f302001101b901fb01001a01b90185010103000601b901118302000dfd2ad709861399fefdbbf508dda2b983fb06b3aaa9e9a702f4b69381a901dfba8bb3ff758685fce1359a82dbcf1ff681d0c90ad280c5c309fdf5a3e709bcf1cab903a9fcb6cd0394a5ee9301b6c7cea17496a69559000901b901ccaa8303000d01b9018dcfcd61b9bf2a84fd09000701b901bbc502001001b9010dfd02001901b9011182010204000603940110f102000e892ae3098613aabdaec4a108e4e1dafc8f06b8e9e4ec8b02f6f5f3d48501e0f9f8cc8375eac5a1dd35c7d9d5932091b5e6a50adb91f7b70a86bebccb09c582f8d503acea9499039780fdc701b7e4ad9d74fa85c159000901b501dac9f703000d01b5018ec99961b9bf2aa98909000701b501c5b102001101b5018901001a01b501f00102000010e302000e932aed098613b89c828b9b08eb818ccaf506bdb480d98902f980aeeea701e299e8f5b176bea4d5ef35ede28fe120a8a1a3870ae2e0b6ad0a8dd0e6c909cbe6df9703af9af7c30399a29fdd01b8e6fcaf75cd94fb3acfcaf362000501de01e6b9ed03000d01de018faec361b9bf2ac7931ebd9112a4d70bcdcb068c9d02e2d301d4e51b000801de019301001a01de01e201020000450e074b1b0f0c09080301010c000000110c0211051f0b0d080f014503010e24000701bd01010700810000000e9f2af9098613c8dab393c708f2c0aec38906c2f3bbdbed02fbc08fc18301e3d9d68db577a2e3faeb369bb989a520c3d5b8e30aebf1e8a10a9699ffad09d3f88db303b288d58f039bfdaf9101ba83dbab76b0f4a73aedaba71ad2dc9d10f4d9e108aff8b503e79fbb02a4acbd0190a88f61b9bf2aeb9f1ebd9112adfb0bd7b7068fa902e2d301d5d16fbb32d51eb3210e9f0a9109cf0983038101e701a5694d372321150f0b070503011310d1010101b600330101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block34 (.nil))
      25 1870 0x13af02000cdb29b509861d8dd88192e511bbb4e78ba307f88caeeded05e991cd83e102d2d9baa4cf01cb9c89afc96ab9afc9d730b1acf2f91d8481abaf09d6d5e3e5098a9995a108cf879abf0383b3878b02efd7de9501e8b89ded5b000901b801b6c2df03000901b80183feb703000501b80180e68b72d991269ddb1ebd9116f89d0f000701b801a3bb02000b01b801db01001a01b801ae01020000000ce529bf09861da4cb8cb3db11c993bad29d07feabe0bcd305eddbe8f0df02d4e3f5bef101ccbbf9d8f76b8d8efde930d7b5adc71d9aece89109dea4a2db0991abbf9f08d5eb81810385e3eab502f1f980ab01e9ef8cd37dcf8e9b6100050cf201d0e8e103000801e4010587f98904000501e40181cbb573b3af26bbe51ebd91178aa30f000701e101a68502000a0cf2010ce502001901e101139701010000040e031b0e0a29010303062701051303100000001304290205011206110607251d010e29000b01d901f929d309861dd2b1a2f5c711e4d0e1e091088aeac3da9f05f6f0a0cadb02d8f8ebf3b501cefbdaabd36cb4cde68d31a3c6a2e31dc8c3e1d509edc1a0c7099fd0939b08e3b2ce85038ac5b18902f6bbc4d701e0d6f6816bcd8db15a000501d9018cb5b703001201d901968956e3ed26f7f917aeaf0b000701d901ab9902000b01d901f901001a01d901eb01010000770108023e13021b1a1402010c000000191d2907230e0c0803020a20000a0b95010cff29d909861de08ff6bcc111eceffaa4a7088eca94d6a905f9cffe8c8d02da98dc9ce301cfdbd0f7d56ce6edb8cb31bab1dfc51dd69decc309f289f9c109a3f4dfcd08e7bba593038bfc9fef02f7e98cb101e1bf87b76bfefd875b000501b8019ba5d103001201b801d2ef56e3ed2789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801df010005069401d702000d8329dd09861de9a4ae96bd11f2afb5a78b089189f5a98505fbbabcb7d902db83a78dd701d09bcad5816d88ad9a9f31c9ceddb11ddfaf9eb709f58fdfbd09a6e2bd9908ea96b4c7038cf694b302f8dce6ed01e284bddb6ca09ceb5e000501b801a59b8d03001101b80183fbb356e3ed27968317c0b50c000701b801ade302000b01b8018301001a01b801d60102000012d302000d8529df09861dedeeca83bb11f58f92e8bd0892a9e5d2b305fcafdbcdbf02dbb8ccc69101d0bbc7c3d76d998d8b8931d19d9ca71de3f7f7b109f6d2d2bb09a899abff08ebc3fca1038db38ed502f996d48b01e2a798ed6cb0ecdd64000501eb01aa95eb03001101eb01848fd556e3ed279c8517c4830c000701eb01aea502000b01eb018501001a01eb01d2010200000a14051317010623040101012907020406030802140000001a2206120315050f0a1217010611012c001104da019d29f709861ea4e9989fa312968bf4f99508a1a8a9c2db0687aed1d38702e0b88debc901d3bba1f3df6ee28bd58132accb8faf1e9ae0a2e90a88f5b6a309b9abddc708fbe6d8d903938ec9ed02feccf2f301e5c7dec56df8abb55a000501b901e5d6d303001201b90182ed56e3ed27e49d17efab0b000701b901b4bd02000b01b9019d01001a01b901a30101030007039f010da129fb09861eadfdcff99f129bcbaffbf908a3e88a95b70689998ffed302e1a2d8dcbd01d3fb9bd18b6f83cbb6d532bbe88d9b1ea3f1d4dd0a8bfb9c9f09bc99bb9308fec1e88d039488beb102ffc0cdaf01e68d94e96e99cb993acfcaf320efcc8f63001201b801abb156e3ed27f0a117f6c70b000701b801b5c102000b01b801a101001a01b8019b01010000129902000da329fd09861eb2c7ebe69d129eab8dbdab08a587fabee5068a8eaf94b902e1d7fe94f701d49b98bfe16f94aba7bf32c3b6cc911ea8baadd70a8dbe8f9d09bdd0a9f908ffefafe70394c5b8d302fffabacd5b000503c9016eaa9b8b04001903c90186bfd356e3ed27f6a317fa950cb2eb068c9d03b68315000901ec01210da303001a01ec0198010200006e04060e0a160218110718100a0c020305011200000070051407181810040413041910020601102c000701e401010700810000000dad2a8709861ec9baf7879312ac89e184a508aba7ac8dcb068ed8cb81b702e3e2b9af9901d5bb88e98f6fe88adbd132e9bf86df1ebfa5eab90a958cce9309c4e2d3f70986d396a90396f69bfd03829bdce301e7ddb7d56efdaac53acfcaf3218dacc36a001101e00187a4fd61b9bf2894ad09000601e0010af9f503001101e001ad01001901e001128501010000210312062f01110501290f120c0000001b010302080f4906121a010c0c010e25000a01bf010db92a9309861ee4f89e958712bcc8928cd108b2e6ce85df06949886849b02e6a29a81f501d6faf6819370ccca80cd33979680a31edada80950a9e9e808709cdabecdb098ee4c4c50399e3f9c90384f6ec9701afeee0d96fe189f13acfcaf31ad2dc9d0ffeb7ab08aff8b503e79fbb02a4acbd01889ec961b9bf28b8b91ebd9112a4d70b83e1068c9d02e2d301d4e56fbb32d51eb3220db90a9109cf0983038101e701a5694d372321150f0b070503011311ef010101b500290101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block35 (.nil))
      24 2059 0x107008114df02000c9728f109861bf1fcce99a910ddfdfbdbff0bf9fec68aed07cdd0c3efd105c9ffa99ed502c4c5c1a59b01c2dcf3fcdd65fff3cdc32eaec097cd1be8d9dafb09a2f39ea908d9cfde9508a0fa94cb02f39aca8702e0a8dc9901dedcdfd165000901d301dfc002000a0cdb01e989a302a4acbd7bb5876df3c524d1971ebd9115fdc116000701d301aaa502000501d3013cf31eb3230c9707001a01d301de01020000061c05071f59231603180c0d11000c06ba019f28f909861c84a5bdcda110e8fcf1e1c70c81ebbefcc507d2d085958905cdd4a5f5ed02c69ad7878301c3dce7b7b566c2f390eb2eccfa93a51bfafcbee309a8feeaa108dfab99ad08a6b0b3b302f58eb38f02e290919101dfef85895c000909a901f5d602000a07f201ec9ecb03000501d801868f6ebbdd24e99f1ebd91168bf90e000701d801acbd02000601d8019b1eb3230c9f06001a01d801c70101000064020607130a1830181101060f0206021016000704e30114bd02000ca328fd09861c8db9f5a79d10eebcace4ab0c85e1fbb5b107d58fe5e7e505cfbee4a1b902c785a1f7f701c49ce194e166e4b2f2bf2edc9791911c848df0d709ac84d09d08e298f6f908a98bc2e702f688a7d302e383ebcd01e0b897e561000901c00180e002000a04dc01ede99f03000501c001aed36edfe924f5a31ebd911693950e000701c001adc902000601c001af1eb3230ca306001a01c001050ddd0114a702000cab298509861c9fe2e4db9510f9bba2e9f30c8dcef4a78907da8fa78d9d05d393e0f8d102c8dab7d9df01c59cd4cfb967a7b2b5e72efad18ce91c96b0d4bf09b2909c9508e7f4b29108aec1e1cf02f7fc90db02e4eba0c501e1cabd9d61000901bd0196f5f103000901bd01f0fec702a4acbd7cffdb6fa881258dab1ebd9116a1cd16000701bd01afe102000601bd01d71eb3230cab06001a01bd01a601000604da01af298909861ca8f79cb59110fefaddecd70c91c5b0dff507dccf87dff905d4fe9fa49d02c9c582cad301c5dcceace567c8f297bb2f89ee8ad51c9fc286b309b596829108eae28fdd08b19cf18302f8f6859f02e5defb8101e293cff95c000801df0122a280bd04000901df01f2c99b02a4acbd7da89f6fcc8d2599af1ebd9116a8e916000701df01b001000607ea013deb1eb3230caf07001901df01149b010100000f3412060602102f0102040607060e000000260e0c601b031e18090a05010c25000b04d401bd299709861cc8fedfb083119298ecb6b507e5ae9a81bb05dbb2f9bce702ccba88d5e901c7bcb8b3bf68be91ada12fbf93c38f1cbfbef58909bfeaa78308f4e297a708badbe6f902fca0dd8d02e8f3f7d301e493d1bb56000901be01e7d0d903000901be01f88ec103000501be01b68d70cab725c3bd1ebd9116c28b0e000701be01b4d702000601be01b11eb3220cbd06001a01be01f7010100000107008113ed02000cc1299b09861cd2939789ff1197d8a7b99907e7edfad49705dd9db7e8b302cda4d3c6dd01c7fcb290eb68dfd18ef52fceb0c0fb1cc8d0a6fd09c2f08cff08f7cff4f308bdb6f6ad02fd9ad1d102e9e7d28f01e4dce49764000801b70120f2938d04000901b701f9d99502a4acbd7eded170eec325cfc11ebd9116c9a716000701b701b5e302000501b7013ec51eb3220cc107001a01b701ec01000507c3010cc729a109861cdff1ead0f9119ff7bffdaf07ebcdcbd0a105dffd95a9e502cec4c3f08b01c8dca8dced6991f0e1b32fe59bfddd1cd6aab1eb09c7b8e5f908fbf4c1a508c1bfcdbb02fed1c0b702eb9599e901e5cac0a157000901df0181f6db03000a01df01899302000501df019bb771a4d525e1c71ebd9116d4910e000801df01a701000b01df01c701001a01df01dd0101000007050102021b4206185b01044a0e080110000000175c3a111136190514020a24000a05eb010cc929a309861ce4bc86bdf711a2d79dbee107ecedbbf9cf05e0f2b4bfcb02cef9e9a8c501c8fca5cbc369a2d0d29d2feceabcd31cdaf38ae509c8fbd8f708fdabb08b08c2ed959502ff8ebad902ebcf878701e5ef89cf57000901b7018797f503000901b701fceebd03000501b701afd971b6db25e7c91ebd9116d7df0e000701b7019ee902000b01b701c901001a01b701d901010000000ccd29a709861cedd0be97f311a896d8c1c507efad9cccab05e2dcf2eb9702cfe4b499b901c9bc9fa8ef69c490b3f12ffc87babf1ce484bcd909cc81bef30980998dd708c5c8a4c9038088af9d02ecc2e1c301e6b89cab5d000901ba0191daa903000801ba0104feb99102a4acbd7fd89d71dae725f3cd1ebd9116defb17000701bb019fed02000b01bb01cd01001a01bb01cf0101000013c102000cd329ad09861cfbaf91deed11b0b5f185db07f38cedc8b505e5bcd0acc902d184a4c2e701ca9c95f4f169f6b086af3092f2f7a11cf1dec7c709d0ca97ed0984bdda8908c9d0fbd70381bf9e8302edf0a99d01e7a5f8b560000901bb01a1bdf703000901bb0180e98f03000601bb0195837290f92685d31ebd9116e9e50e000801bb01b301000b01bb01d301001a01bb01c00102000013bd02000cd529af09861cfff9adcbeb11b395cec78d07f4acddf1e305e6b1efc2af02d1b9c9fba101cabc92e3c76a878ff799309ac1b6971cf6a7a0c109d28d8aeb0985f4c8ef08cafec3b10381fc98a502eeaa96bb01e7cac1e37dcf8e9b3acfcaf321a6df910ffeb7ab08aff8b50581ceb902a4acbd0180a9a572a2ff268bd51ebd9116edb30cb2eb068c9d03a1f501d4e56fbb32d51eb3220cd50a9109cf0983038101e701a5694d372321150f0b070503011313bc010201be002d0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block36 (.nil))
      24 1875 0x16cd02000bcf28a909861acd8ce3c5f10ffb87d5a9f70bb3aa868bd507a0d4f89ed905a982c78dfd03e6b8d7aec702b5c6fdb4f302a3eee7cf9101b9dde4ecc561a4f7efdb2c9cb6beb51ac4a0d8d308ec8af2f108a698c9bd07f091ffa302e28898bf02d085ffe101d4b88ed960c886d771000501e40198829d03000901e401ccc9bb03000501e401dbbf68e9ed22f8cf1ebd9114fbc90e000701e40196cd02000601e4018b1eb3250bcf06001a01e401cc010200000f0c031818181829050c04080212000b08920116c502000bd128ab09861ad1d6ffb2ef0ffde7b2eba90bb5a5a4a88b07a1f4e8c88705a9f7e6a3e303e78cb6e2d902b5fca2edad02a4a187a1cf01b9fde1db9b61b5d7e0c52ca484fdab1ac8e9b1cd08edcde5ef08a7cfb8a307f1bfc6fd02e2c592e102d0bfecff01d4dcd88760d8d6c971000501cc019dc7c303000901cc01cdaee502a4acbd75efe168fbf322fed11ebd9114ff9716000701cc01979302000601cc01951eb3250bd106001a01cc01c40102000016b702000bd528af09861adaebb78ceb1083a6edee8d0bb99be0e0f707a4b4c99ae305abe2a4cfaf03e8b3f5cafd02b6e6eddea102a585c6c6cb01babddbb8c761d797c2992cb3a1fb971ad1fae3c108f0d3cbeb08aabd95ef07f49ad6b102e3bf87a502d1b3c7bb01d5a5eae360f9f6ad76000501ca01a8d28f03000901ca01cef9b903000501ca0198a5699fff238ad51ebd911586b30e000701ca01989f02000601ca01a91eb3250bd506001a01ca01b6010200000107008116a102000bdb28b509861ae8ca8ad3e5108bc686b2a30bbf8dbbb69907a8949a96ed05aec28290e103eaaf93e7b302b886de87cf01bb9dd284c96289b794d72cca8db7f91adfd4eeaf08f59ca4e508aee1e2a107f8a3adbf02e4f5f68b02d2e18f9501d693c6ed61abe68374000501c301b9a28103000901c301d1a9b702a4acbd76d58b69d691239cdb1ebd9115919d16000701c30199f102000501c3013ac71eb3240bdb07001901c30116a001020000000be728c109861b8487b1e1d9109c84b7bacf0bcaf0f0e0dd07afd3bc8f8105b481bd93c503eea5d0a09f02bac6bedaab01bcddbf9ccd62edf6b9d32cf7e4b1bd1afb89848b08feadd6d908b7aafb850880b4dbdb02e7e3d3d702d5bc9ec901d7eeff81628fc5af6e000501d501dac1e503000901d501d689b302a4acbd77ced76ac2b523c0e71ebd9115a6f116000701d5019d9502000601d501831eb3240be706001a01d501f5010100000503081002180e0a6411033c080513000c01d501f328cd09861b9fc4d8efcd10acc2e8c2fb0bd6d4a68ba107b792de879505b9c0f896a902bd869fad8701be9dacb4d163d2b5decf2da5bbab811b96bd99e70987bf88cd08bff493e90888c689f702ead1b1a302d897adfd01d9cab79562f3a4db3acfcaf320fbe1c968000901d501dae9af02a4acbd78c8a36baed923e4f31ebd9115bcc516000701d501a0b902000601d501bf1eb3230bf306001a01d501cd010100000f080f1a0d070c150102171d1412000c0587010bfb28d509861bb1edc8a3c510b7c1dec8c30bdec19efcf907bc929faccd05bd95f4edc102bedbb58eef01bf9d9fefa96495b5a1f72dc3f5a6d91ba8dffdcf098dcad4c508c5cfcf81088dfca8df02ecc59aab02d9fee2f501dadcdccd5d000901bd0191f6e103000901bd01ddfed702a4acbd7999ab6bf6f123fcfb1ebd9115cafd16000701bd01a2d102000501bd013be71eb3230bfb07001a01bd01b30100050587010c8728e109861bcdaaefb1b910c8808fd0ef0beaa4d4a7bd07c3d1c1a4e105c2d5aff0a502c19b95e1cb01c0dd8d87ad64f9f4c6f32df1cca09d1bc49493ab0996dc86b908ce98e7e508968dd6fb02efb2f7f702dcd9f2a901dcb894e15d000901e301b396c503000901e301e2ded303000501e30192f76ce39524a1871ebd9115e0d10e000701e301a5f502000601e301a31eb3230c8706001901e301158d01010000460e2605350501070a020a00000005021b030f06031271010701400a22000c01e7018d28e709861bdb89c2f8b310d09fa895850bf096aefcdf07c7b192a0eb05c5b58db1d702c2bb868af901c1bd83d3af65ac9499b12e88b7dcff1bd1ee9e99099ba4dfb308d2bdb497089a96ae8902f0e9e6dd02de87ba8301dda5f0eb5c000901e701c3e6b703000901e701e58ed103000501e701cfdd6d99a724b38d1ebd9115ebbb0e000701e701a7c702000601e701c11eb3230c8d06001a01e701fb01010000112d05191403010e041e0d05061200051201030101031d1615601403072a18010e0f000a01c4010c9128eb09861be49dfad2af10d5dee397e90bf48cebb5cb07c9f0f2f3c705c79fcbdda302c3a5d0fbed01c1fcfdb0db65cdd3fb852e97d4daeb1bdaffd08d099eaac5af08d5ab91e3089cf1bdbd02f1e3dba102defb94bf01ddef83c77dcf8e9b3acfcaf321cef1830ffeb7ab08aff8b504e6d9a502a4acbd7af8a16dbdb324bf911ebd9115f2d70cb2eb068c9d03a8d301d4e56fbb3cd51eb3230c910a9109cf0983038101e701a5694d372321150f0b070503011314ef010101ba00270101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block37 (.nil))
      24 2748 0x1000601d80119c3daa080ad0fa8cfe0809b0af8b8fbb78106fb98cec5f518000601c00103d2e8a992ab06000601ba0102988bb2a4cd06000601b4017fa88b9ca305000501af013bb4ebd1bb05006501aa01270b9303001a03a201cd010cab024ccb8ee081870b9327ed0986058dc5a0808902a9889a97a701b29ec2f4b15daebbb6ef2ab883dee119bb9bec8708beb3f9ad07fbaacdc907c7bb989702d3e3c4c302c2beb2dd01cbeef5f57dcf8e9b43faa7a71ef1e3a912c4a1ff099bb0ff04b4e9cf02c1d39770fbc36b9bdd21c4931ebd91148fa57b000801f8019901000601f801df1eb31f0b9306001a03a201a601000506cb01c5020003000601fa0119c8a4bbedab0fabafbdc1cd0afab499d3b706fcb8beefa318000601e20103d3bc88c6bd06000601dc010298bdd1f78b06000601d6017fbef6d98505000501d1013bbfbff6ad05001901cc010506cc010a01c70102a58df6bf05000501c20101c1e1dffd01afeee0d90191e9ad99018ab3c4c77dcf8e9b5ce5f9ed1c003901aa012e0b9503001a03a901c4010ca3024cd8edb3c8810b9527ef0986058ebabf95ef02a9bdbfcfe101b2bebfe3875dbf9ba7d92abfd29dd719bfe4c58108bff6ecab07fce1bcaf07c8e8dff102d4a0bee502c2f89ffb01cc93bfa350000501ff0186bfe11ef7a8cf12c7cbc9099d84c904b5cef902c28cf1718fe56baefb21ca951ebd911492f326000701ff0186df02000601ff01e91eb31f0b9506001a03a901a2010400002e0401160213021a1213010105060e00000008281814021a1106010303080702010127000b148d010601d80119d1b8f3c7a70fb0eef8c4b10afeaad68ca306fef89fc1ff18000601c00103d4e3c7aee106000601ba010299a2919c8706000601b4017feccdd2c905000501af013bd4e8c09105006501aa01270b9903001a038601b1010c9f024cf4aadad5f50b9927f309860590a4fdc1bb02aaa88ac0d501b2feb9c0b35de0db89ad2aceef9bc319c8f5f6f508c2fcd2a707ffcf99fb07cbc3efa502d59ab3a902c3ebfab701ccdcd1ff50000501dc019ef0d51f82b39b12ce9edd09a0abdd04b799cd02c380a571b8a96bd5b721d6991ebd91149a8f26000701dc0187eb02000501dc0137fd1eb31f0b9907001a03800198010300001895020009000601de0119df97c78ea10fb98e9188c70b849cb0e1c50782d7f0be89059384db82ed03d6dee5cb9724000601ba01029ab8f093c106000601b4010180b19088ef06000501ae013bf4e5aee705001901a901050384014c01a4012801001b01a4011894010c8d024d9dc6d5aae30b9f27f9098602abc7faea8301b3deb08cb55e92fadbeb2ae5dad8a519d6d081e308c7c5aba10883f3e6ad07cfccc6b302d6d1a28f02c599c29101cdcaae894b000501e001c3ba831f93838d12d89bbb09a5a6bb04b9c9cb02c4adb371f58f6c8f9121e89f1ebd9114a4f926000701e00189bd02000601e0019b1eb31e0b9f06001901e0010c8a010400000107008117f102000e000601de0119f1c0b6c2990fc48d878e8f0b8c89a9d39d0787d7b1e3c10596d9d7da8503d9ade39bdf24000601ba01029c81eeddb906000601b40101818cbdfbf706000501ae013c9fb6c2af05001901a90106efa9e3bd05004c01a401280ba703001a038c01f0010bfb024dd4c1a3c6cb0ba72881098602ad9d90cbeb01b4dea3c78d5ed5fa9f932b8494d3fd19e8f2e5cb08cdd0f7990889cfa1c507d582e59b02d8c58b9702c780f78901cedcd3c17dcf8e9b44f49beb1fa998a512e5c1e309abf4e304bcdef302c6949b72c6976cdc892280a71ebd9114b3b175000701e8018bd502000601e801c31eb31e0ba706001a038c01f80104000019281c0a151b020a020b0a10000a0af8010601d90119fad4ee9c950fc9ccc290f30b8fffe68c89078a9792b69d0598c49685d103dad5a2848324000601b501029ce6ae82b506000601af010181ba94f5bb06000501a9013cb4df8c9305006501a401270bab03001a02fb01df01000502fb01effecad4bf0bab2885098602ae87dbbcdf01b59e9da4b95ef7ba80e72b93b1d1e919f28497bf08d0d6dd95088cbcff9107d7ddf4cf02d9beffdb02c7f4d1c501cfa5e69d44000501d7018cccdf1fb4a2f112ec94f709af9bf704bea9c702c787cf72eedb6d82c5228cab1ebd9114bacd26000701d7018ce102000601d701d71eb31e0bab06001a02fb01ef0103000017d7020009000601d90119ff9f8a89930fccac9fd2a50b91fb84a8bf078bb782dfcb0599b9b59bb703dba981b89524000601b501029d98cdd4f306000601af010181d180b29d06000501a9013cbfb3b18505006501a401270bad03001a02fb01d6010bf3024dfddd9e9bb90bad2887098602aebd80f59901b5be9a938f5f8899f1d12b9b8090df19f6ccf0b908d299d093088df3edf707d98bbca902d9fbf9fd02c8aebee301cfcaafcb4a000501d70198e5991fb9e89712efbec109b0efc104bf8ef102c7c1a97382fd6d95e32292ad1ebd9114be9b26000701d7018da702000601d701e11eb31e0bad06001a02f501eb0104000017bd020009000601d9011a8cfdddd08d0fd4cbb896bb0b97ecdefde1078f96d3dbd5059c9992dce903dda49fd4cb02afdcf19ec7029eafacccad30000601a901018295c2e8c306000501a3013cdfb09fdb050065019e01270bb303001a039101bc010be7024ea6f998f0a70bb3288d098601b69e90df915fbab9c48f2bb1ebcdc11a84a6fba708d6e2a98d089298baa907dd9493b702dbb2e8e302c9dc86bd01d0b88bd57dcf8e9b45bdaec71fcab88912f9bb9f09b5ea9f04c1beef02c8eeb773bfe36dcfbd22a4b31ebd9114c9856f000701f3018ef902000501f30138ff1eb31d0bb307001901f3010bde010400000c020401050c070c0c18482f01300c0804011219000901f401178b02000bbf289909861aa8bb84de810fe589e99ee70ba3d094a8a50796d5f5d3e905a1d8cddfcd03e19adc8db702b29cd1f1a302a0dceabba101b7ddfdf79501839ec7d58f609ef8e98b3d9fa9fd872bdfc2c7851a9fdb918308dff3db81089ae1d38d07e5a5c1d302dea0c6af02ccb795f101d293c3e978000501ec0186c1a31febd7ed138db4db09bfdfdb04c69eeb02cbc8d374b9af6ec2f122c8bf1ebd9114ded926000701ec01929d02000601ec01bb1eb3270bbf06001901ec01178a010bc902030000010513182c010201141b01020a030802101a000b01e701c928a309861abfae8ffef70ff2e8bce5e10badb8abb6b3079cf5a7a2cf05a6a2e9cccb03e4bdb9929102b4a78d8bc502a2d888d7d701b8fdeea0c3018490e184f960f2d89d9d2c85cb81d31ab6c6cde508e7c299f708a1f3fd8b07ec89a89502e0d1a9d902ced8b88701d3cab2cf7dcf8e9b46c3bbc52087b2ab139e84cd09c881cd04ca99bd02cde995759ed96fa38722e6c91ebd9114f0df0199000701e10194fb02000601e101ed1eb3260bc906001a01e101e301010000040301012f020f08016e1a2002170e14000a01d0010bcb28a509861ac3f8abebf50ff5c89aa7930bafb3c9d2e9079e9597cbfd05a79888e2b103e59198c6a302b4dcb2c3ff02a38aa8aa9501b99deb8f996183b88e872c8d99c0c91abb8fa6df08e9858cf508a3aaebf107edb6efef02e18ea3fb02cf92a5a501d3eefbfd60a6e6f33acfcaf3208cf7d10ffeb7ab08aff8b504cafee702a4acbd75b2fb68c5e122eccb1ebd9114f4ad0cb2eb068c9d0395c101d4e56fbb39f71eb3250bcb0a9109cf0983038101e701a5694d372321150f0b070503011316db010101c600270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block38 (.nil))
      21 2511 0x14060413050b0d0e0801490607010a0f000c18c4010602aa0117dedbafb79106000602a4010a96a794a9f506000c029e0103b28d86e3a70600060298010284bb8488b106000602920176b28dbdff050005028d01379ff59cf70500190288010507c2010a028301050de8010501fe0101b3f7b7e70500060de80187b585fb0180c383a57dcf8e9b56968fb751e4eae94ff894d73f98e0d33bfd92cd3acfcaf32d91d7a92aebd6b729efda891cdcdabd1ba1cea31b8acdff1ad2dc9d19da9aa1198fe99f49003101b6013a01001b01b6011dc1010ee102479c928ea5b30aaf278909860e9f9d9cbad706bcdedeb1f904dfdf89be9d02949fca90d301a5dfdfd6e556e981adbb27bbaf94d517d6e98cb307f2a3849107b3f3a9dd0783d5978302bbfbe39f02abf1dd8101bdcaa1f97dcf8e9b3f98e0d31cdcdabd119e838b08c8de8b048d9f9b02ab8e8369869f63da811f97af1ebd9112dae908c0c7068c9d02eaed01d4e569e533eb1ced210aaf019d00190299010ee0010300001c03130a1806290d0c180d0c0c000000171b0105070a1819190f09010c23000806e30102030117010201311304010a0e13070c08020114140005090101070081040005039c010601d80118acc988f3ef06000601d2010ab7d6968d8b06000c01cc0103bd9cdcd9d906000601c601028b919e82cf06000601c00179b6b0c78105000501bb0138d58e908905006501b601270ad103001a03a601c7010df1024985db9adbcd0ad127ab09860ecdf8d292a906d1fcd3f18704efa89bb0e3029ba9c6d0ad01a9ffaab09b5985dfabc528bce5c2ab18a4bcf4cd088c94a6ef07cc9885a3079adbd9fd02c48881e102b3c99dff01c2b881877dcf8e9b40e880ad1dbaf4c311d6c5f508e4eaf5049ad9e502b2e2fd6bdee166a0ff1ffdd11ebd911398970cb2eb06b2dd02f49301dfa56fbb35951ced210ad1019c001a03a001e30103000002151903191313061c020a020a010e14000a0aa0010601dd0118baa7dcbae90ed697ead6bf0abdc7f0e2ad12000c01cb0103bf97faf68f06000601c501028ca7fcfa8906000601bf0179faf2fda705000501ba0138f58afedf05001901b5010506a6014c01b0012801001b01b0011b9f010dd30249aef795b0bb0ad727b1098606d5dca4ed9104f287f8f295029cc9b6f9db01aadfa0fc9d59b7fefe8328d3d0ff8d18b296ffbb0890dcffe907d0bcd1d5079ee4b18b02c5bef0c702b4f6e5d901c3a5dd9157000501ee018cc9db1dcbc4b511e0c2d308e9e5d3049d89e302b4908b6c9bc766dad9208fd71ebd9113a38126000701ee01f5e502000601ee01b31ced200ad706001a039e01cf010300000b040404120218220e1602250405021400090de0011af9020004000601d80118c886b081e30edeb7839ad50ac3b9cbb7cf12000c01c60103c1939992c506000601c001028dbedbf1c306000601ba017abfb5b3cd05000501b501399587edb505006501b001270add03001a03d101f8010dc50249d8939085a90add27b7098606d9bbf5e99b04f4e7d6b3c7029de9a7a38901abbf97c89f59ea9ed0c128eabcbbef18bff18aa90895a5d8e307d4e19e8707a2ed889902c6f5dfad02b6a4adb301c493b99b56000503e001b193891ddc94a711eabfb108eee0b1049fb9e102b5bd996cd8ad6794b320a1dd1ebd9113adeb26000702a101f7b702000602a101d11ced200add06001a03e001bc010400000006000602b50118daaf9fb5db0ee9b5f9a09d0acba6c4a9a712000c02a30103c3e296e38d060006029d01028f87dabbbb0600060297017b9ae3a6d505000502920139bfd980fd050019028d010506fd010a0288010506fd010502830101bba0d4cd05000606fd018cf6b1a90185e0bcb77dcf8e9b59d6fcbd558eeca34ff894d741e1f4f13eb5c6ef3acfcaf32efce5e32ccae9bd29efda891df2a9bf1cafcee11c97d6d51ae08c8b1ad2dc9d45003101bf013901001b01bf011ac7010d03010423190413021502020202010110054a8f8ddea1910ae527bf098606debbb78ed304f8bcd38adf029fbebd84f101acbf8b82f75aad9e93e92988f6b7c718d293ee91089bb1a4db07dabcd99f07a8a3a78102c8e9c8b502b88be2ab01c5a5ded37dcf8e9b41e1f4f11df2a9bf11f7e5d908f5aed904a2cf8902b7a4816da9b567e1ab20b9e51ebd9113bca30191000701ed01f9cf02000501ed0135f91eb3200ae507001901ed010da301030000011306020113020219542a1216020c0d16000b06e2010601d8011983cb9a8ac90f8293c2ecdf0adcfbd4a98d12000c01c60103c9d3f1b8af06000601c0010292cbf7a1e906000601ba017ce8aac9c705000501b5013a9fcfccff05006501b001270af703001a03bd01df010cf9024b8ae1ce9fdb0af727d1098606e9daaa82f10580dbebcef502a39e8e80fb01aedeeee6fd5bc3fd8ba329cdb8eded18fba28edb08a98bafc907e7aabeb507b4bdacab02cd8e94e702bc94b9b901c7eef2f17dcf8e9b42cfd0fb1ea499951295dbf309849ef304a9df8302bbabab6edfe7698eb920eff71ebd9113dce101810006028d0102fec5030005028d0136d31eb3200af707001a03b701ef01000506dc0106029201199abea5abbf0f8ff296b3d90ae6e3ebb79b06eff9dbd1d718000601fa0103ccf6cebd8906000601f4010294c795be9f06000601ee017ddac3f9b105000501e9013ad4f585b905001901e40106efa9e3bd05000a01df0102a58df6bf05000501da0101bf86d0c901afeee0d9018fe48ef50188bbcbeb7dcf8e9b5bbfdaf956ebdee74ff894d7438ccb9d3fd7c5c33acfcaf32ff6daa72dbec3f938003501aa013401001b01aa0119a9010cd5024bcfbaf082bd0b8127db09860585a687bbf302a5a8c99b9d01affedf90ab5c97dcbfb529f3c1a8bb19928dcbbd08b0d9eebf07eebce8b307bba192ed02cfbef89102beb5dbcf01c9a5e1d751000501fb018ccb9d1ebff3d312a6abe5098cc0e504add9d502bdcbed6fc59169eecf218e811ebd9113eee726000701fb0181a302000601fb01851eb31f0b8106001a03a501d4010300000f0c08043015122e03090a0000000e07290415141b0a18030902070201011024000a0384010601d80119bac5e8a6b10fa390a4fdb70af4c2befe9506f8d8edf39918000601c00103d1c0eaaa8706000601ba010297a6f2ffd106000601b4017efab4a2df05000501af013b9fc387d705006501aa012701001b01aa0118e1010cbd024cafd1b8f3930b8f27e90986058bdae1d4bd02a89dcfa6b301b1dec997855d8cfbd59b2aa8e6e0f519b28aba9308bbae93b107f8bceffd07c4e088e302d2e9cfff02c1cad8a101cba5e3997dcf8e9b43e1f6b31ee6d8dd12bdceeb099889eb04b39efb02c0dfe370d2ff6af5a121b88f1ebd911488890cb2eb068c9d03858d01d4e56fbb37cb1eb31f0b8f0a9109cf0983038101e701a5694d372321150f0b07050301130cb0010301ae00210101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 294 0x10f3021504180b34020313051c0304050d0e0510f11500054c01e50100052d01d5021b0517051133011b0a070b150c0510d3021b021f153218010f0115020207010e0504000010c92800053601b5021c0107140d1f120d1927020501020e0510b31400051701a3020804071b1c0f011f014602010c0510a11200051b019b0100051b0197020504180759210c0101020a05109502030000109316000506018f01000506018d0201000010810700050601f30100052101ed021b10091503111b020119180c090f00065301eb020300000fe50700053201d102050328091304601405041414110f00071601cf02190413052706020108040c180d0c0e050200000fbf020100000fbd020c01060118181502011601311502010110050fbb02033400430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block40 (.nil))
      35 356 0x12ef020202250c020e730d180f091404010e1200051801e3021006110a12020812190118180d050601100502000012db02011c141c09080407070b1a190c0512d92a00051901d7021403014808091b040e0a150102010e0512d51400053b01a70202051604180190271d04010a0512a50211075904110703170108050a01012000054201129f02130517481918020a09040a05129d02030000129b020100001289021c0106130234110b101507190c051287020d02050e02202b150602170e05070e3e00054101f3020e0508043d1601012e02020b04080e1100054b01ef0100052b01df02074208015f160102430104010c0511dd0212071a19260915040e1708040c0504000011d12600052001c7020f02010b2a02100816010712240103070101120502000011bd1b00050601b301000506019701000506018d01000506018702010000118502070a030418131021041602110b150e05118302031c00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block41 (.nil))
      36 296 0x15b702090b040e0a153312061802020e040201100515b5020300001593020100001581020a0225185c1b012c041103050c0514ff0211010218060c35191701020b04080e0504000014f50206042e1a040f280d020b090101015900056f0114e30210061a02370b0616020a1c0307010e0514e11500051901cb020e050401181502051813181b0a0d0e0514c91400051b01c10217010e06321702011008180509030701100514bd0203000014ab02010000149f2200053501fb020f07022f271609031809040401070e1100053701f10213040d1d092f010c0b19110205010e0513ef0203000013e11a00051e01dd022708010f091817160318170e05030301100502000013d31900050601c50100050601bf0100050601b102010000139b02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block42 (.nil))
      36 321 0x19af0200051e01e7020e04160f111814010201141e0b040701101300052201d30100050601cb0201000018b70213050e201a260717060902010a010e05020000189b1d00053b01f7022c080c0818110502340a030502010e0517f51400051c01e50208010413060115070a0180171d10050101100517e10203000017db1d00050601c1020100001791026f080115030e0a301404130401020f0403011205178d1e00051901e9021703025a060729030906040101010e0516e51400051701e102300f060207231b041209090d0c0516dd1200052301d10100052301c90210070212031c181106140507110210050101120516c70203000016bb0201000016a50201050118160101041d0c0201150324060502120516a30203000015fb0201000015d302150203021830121b030f090213020101100515cf02035e00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,true⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block39 (.nil))
      14 1706 0x1402040202131902021417020219180d0b011200060eae010e0604090c1b181501010118180e0601010101011415000e0aeb010602990117a396c5aeab06000602930109fce58bb8b706000c028d0103a9ccaebdbd060007028701ffade8d88b050006028101748998a88505000501fc013695adbdad05001901f7010503e3010a01f2010503e3010501ed0101b0b496fd05000703e301e1b8997e80d9c707000503e301be80ed5097dbf34ff894d73dfaa2e13ae6dcff1300050e9001a0bdb32a809ded29efda891c94d5cf1add9ed113003101b601360a9503001a03cf01a5010fd30245e9c3d08b810a9526ef09860dfbc0dce8cd06acc0aa98a304d3eaf4a2ef028eeae3b2e101a2c088b887558fa2f2d926d8b2e2d7179bb8888107debdadab07a1aa89af06f284f2f102b5e3ade502a681d0fb01b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b39fc90482f9f902a59ff166fee561dffb1ec9951ebd9112abf308ab9d068ed102e3df01d5b969e532e91ced210a95019c001a03e001d2010300000e43021b47090e0125310a020c1200090787011f93020004000602960117a7e0e19ba906000602900109fee0a9d4ed06000c028a0103aaa08df1cf060007028401ffe088aac905000601fe0174a083e4e705000501f90136a081e29f05001901f4010503c7010a01ef01050aad010501ea0101b0d6f28f0500060aad0184fbc8837e99bf9d7dcf8e9b54ced0df50a7bfc11400050aad0186bb9b3af2a68507003501c7013101001b01c7011f9201020704012f03090413090502050301040301120545f7a2a3d1fb0a9726f109860dfea0baa9ff06ade09ac1d104d4e093b8d5028fa088eb9b01a2e085a6dd55a082e3c326e081a1cd17a080e0fb07e080a0a907a2e0f89506f3b2bacb02b6a0a88702a6bbbe9901ba93b1d154ced0df3e86bb9b1c9a9af510f6909308b4f3930483dfa302a5d9cb67938761f3991ecf971ebd9112afc108acef068feb02e4a501d5e369e532f31ced210a9701ae001a038e01c9010400000006000601dd0117b0f598f5a506000601d7010a82d6e68dd906000c01d10103abc7ccd9f306000601cb010280c4c7cfc506000601c50174cddadeab05000501c00136b5aaac8305001901bb010506e6014c01b601280a9b03001a03bc01ed010fbb024692dfcadfef0a9b26f509860e83dff5ace306b09ffb94ad04d6cad1e4a102908ad3dc8f01a39fff848955c1c2c59726ef9e9fb917a99292ef07e38686a507a5ced5e106f68dc9ff02b79a9ccb02a7af98d501badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b89aa70485a9f702a6ccff67bbcb6299d51edb9b1ebd9112b6dd08b09306929f02e5b101d6b769e533871ced210a9b019c001a03bc01b601030000080605010202130516253f0c050203011016000515010404021610180601880c0e06040e0b0e10000e0783010601d80117ccb2c0839906000601d2010a8eba9bb89d06000c01cc0103afbe8992df06000601c6010282f285beb906000601c00175d6dfcaf705000501bb0136f5a489af05006501b6012701001b01b6011e83010f8b0246e597c089cb0aa7278109860e949ea6b58f06b7df9d8cc104dc8a8ce7850292cab4aeeb01a4dfec9c8d56a681ea93279cf598fd17c4c6a8cb07ec97b89907ae97eec506fe9ef89b02ba87fa9702aa8aa88901bcb7fcc15d000503ef01e7feeb1cc6c5a51190dce308c28fe3048a89f302a9a79b68b597638d891effa71ebd9112ccb108b9ff068c9d02e8d52f000602a801c31ced210aa706001902a8010f810103000005030226050401140262182c020a040802031219000a03da010602a20117d0fcdbf097060006029c010a90b5b9d4d306000c02960103b091e8c6f10600060290010283a4a590f7060006028a0175edcb87d905000502850136fff8aea105001902800106efa9e3bd05000a01fb0102a58df6bf05000501f60101b38fa6b101afeee0d90186e6d6bd7ff8d2a37dcf8e9b55e49fe151b5bfff4ff894d73ef497a53bdab7bb3acfcaf32cf7c7bf2ad2f0e137003501c7013401001b01c7011df3010300050101020b061d4c05020e02100d0103120546f2f693d0c50aa9278309860e96fe83f6c106b8ff8db5ef04dcffabfceb0292ffd9e7a501a4ffe98ae356b6e1dafd27a4c3d7f317c98f81c507eddaab9707afceddab06ffccbff502bac4f4b902aac495a701bcdcc5ef7dcf8e9b3ef497a51ccc8acb119486ad08c3e3ad048aef9d02a9e0f568c9b963a0a71f85a91ebd9112cfff08bbd1068c9d02e99b01d4e569e533cd1ced210aa90a9109cf0983038101e701a5694d372321150f0b07050301130ef9010301c300110101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1297,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 307 0x10f302180110080a0d19130301191d06060701100510f11700054c01e50100052f01d5020904030a1218183044010310031d1801100510d302431c0b2615022b0603060d030c0504000010c92a00053401b5023b06070e4f010107122f01010c0510b31200051701a302100b31681103043002020a0b0c0510a11200051d019b0100051d0197021f11060117120601132112030c05109502030000109518000506018f01000506018d0201000010810700050601f30100052101ed020504020114040b1e060158104b0c010110050feb020300000fe51c00053801d10226030b141701170117012b0509080305101300051a01cf020f01081c060d0518172c010409020803010212050200000fbf020100000fbd020105180715140502110727080104140110050fbb02033800430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1297,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block45 (.nil))
      35 378 0x12ef020a1a0c18230a0201230b04020503040104010102141800051801e3020c0d1f131508150205111a01090c0301120005028a0112db020a0703020101180b0a030c0c781814041603120512d91900051501d7020f2201062705150205450a0512d51000054a01a7020a07050e05031c1815020112022607060101120512a5020401170104140410100b31020707082800064801129f020802051016060a0c5e1c30020e0305011005129d02030000129b02010000128902180308096818020b09030a051287021f0c2b0a081105010d0c170102074100084301f302141107151b1531050602050701010e1100054b01ef0100052d01df02202d1904010101220e190a0511dd02030102080b06301103011b1008090f01100504000011d12800051e01c7021802040a0604111e121f1a0702060206100502000011bd1900050601b301000506019701000506018f0100050601890201000011850217042c151e0101180b0d0308060403011005118302031e00450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1297,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block46 (.nil))
      36 282 0x15b902150e01930a081c1d07050a0a0515b5020300001593020100001581020602061818230d130313071204030e0514ff02020202040119014a08093c59240d0e0504000014f50216280e2409020f0a140706010609560005019a0114e30204020116172c07180426030101020e0514e11500051501cd0211143c011804120503130a0514c91000051501c1022402480a210508010b050a0514bd0203000014ab02010000149f1c00053501fb020b06191008180c090306060c210e0101101300053301f102201f312007011802050703080c0513ef0203000013e31800051c01dd020d050218043a07320a02070402010e0502000013d31700050601c50100050601c10100050601b302010000139b02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1297,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block47 (.nil))
      36 329 0x19b10200051e01e90203021307160d1b0a181a02050d010101101300052801d50100050601cb0201000018b7020404040208020e18280106010a260207010804031405020000189b2300053601f7020b0b055e02012911060601020c0517f51200051901e50276130718050506010103010101010e0517e10203000017dd1a00050601c30201000017910214022f110e180f1f02030d1300054d01178d0200051901e902071a0a0d19170b091d09010602070e0516e51400051b01e102080e0613011c1107150318210c020101100516dd1600051901d3021406161a17010c1311040c0602010e0516d11400051901cb023a0c0218140415033003070803040e0516c70203000016bb0201000016a502101907061211072d051303010c0516a30203000015fb0201000015d3020f050a260414081017011b090c010e0515cf02035200450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block44 (.cons rankEight1155Head1231component_11Block43 (.nil)))
      23 1483 0x1faf02000a9526ef098601eb9d838992914eb4abd8b0db49c8dba8f59f45e9c3d08b8118c2f3e2fcb517a396c5aeab0edbabeecad306d888a6d0bd04f3e3fa98f1029dadb7c5bf01ab9ba1a9d9558fa2f2d928e1f5d389179bb888810893caddb507debdadab02b5e3ade56b000601d101b9eee8a354be80ed3dfaa2e11c94d5cf10f2e6c908b39fc90482f9f902a59ff166fee561dffb1ec9951ebd9112abf308ab9d068ed102e3df01d5b969e532e91ced260a9544001a01d101ae01000604f9019726f1098601ebcba7d6beab4ec3e2c7bfb949d798a1cce545f7a2a3d1fb18c7ddb5eef717a7e0e19ba90ede9eb9f5e106d9b0e092cf04f4dfbdfccb029de5cadbc501abbcf9d0c355a082e3c328e9f8b1d317a080e0fb08959889f707e080a0a902b6a0a88766000701d40193b1d154ced0df3e86bb9b1c9a9af510f6909308b4f3930483dfa302a5d9cb67938761f3991ecf971ebd9112afc108acef068feb02e4a501d5e369e532f31ced260a9743001901d4011f9b010100001ef702000a9b26f5098601eca7f0f196df4ee2d0a5dcf549f49292fbf14692dfcadfef18d1b0dbd3fb17b0f598f5a50ee483d0cbfd06dc81d396f304f6d6c5c3ff029ed5f187d101ac80aa9e9755c1c2c59728f9fdeee717a99292ef0898b2e2fb07e38686a502b79a9ccb71000601d401badcc4ad54eff0c33e9eec8f1ca5a5c110fce3a708b89aa70485a9f702a6ccff67bbcb6299d51edb9b1ebd9112b6dd08b09306929f02e5b101d6b769e533871ced260a9b44001a01d401f6010200001e8d02000aa72781098601eebdccc19ffb4fbf99c0b5a94acaffe7899546e597c089cb18eeaacd838717ccb2c083990ef5b394ced13a000701d101fcbbdc9a9b02a1a6e48bf501adcabc879356a681ea9329aa8ea6a317c4c6a8cb08a282ee8707ec97b89902ba87fa972f000701d101b7fcc103000501d101e7feeb1cc6c5a51190dce308c28fe3048a89f302a9a79b68b597638d891effa71ebd9112ccb108b9ff068c9d02e8d52f000601d101c31ced260aa706001901d1011e8c01020000000aa92783098601eeebf18ecc954fced0afc4874ad9bcdfe0db46f2f693d0c518f3949ff5c917d0fcdbf0970ef8a5dff9df38000601d40104fdb79ffdf502a1def7a1fb01adec94adfd56b6e1dafd29b29184ed17c98f81c508a3d09ac907eddaab9702bac4f4b930000601d401bcdcc5ef7dcf8e9b3ef497a51ccc8acb119486ad08c3e3ad048aef9d02a9e0f568c9b963a0a71f85a91ebd9112cfff08bbd1068c9d02e99b38000601d401cd1ced260aa906001a01d401fb010100001dcb02000aaf2789098601eff6def6d0e34ffcf4fcf0a14b84f3c9e7ad479c928ea5b31981d198cd8f17dedbafb7910f80fdc1fb893a000702a90180a9eba98302a387b0e48d01aed19da2bb56e981adbb29ca99a0cb17d6e98cb308a8b8a08f07f2a3849102bbfbe39f02b4e9b9a101bdcaa1f97dcf8e9b3f98e0d31cdcdabd119e838b08e9b4eb048d9f9b02ab8e8369869f63da811f97af1ebd9112dae908c0c7068c9d02eaed01d4e569e533eb1ced260aaf79001902a9011dca010200001bcf020206022906010b04096c480a02010e051bcd0233371c150401090308051bc902121c042906011703181a0a0103090e050600001ba70203010402180e0402010201761a260c0a0204060114051ba3020300001b8102000add27b7098601f89fa8e9c9b952dfe2f8c3934dd1eda1c4f749d8939085a919f0cf8b96fd18c886b081e30fc3c986dacb09f8eeceffcb0596c3829e9902ad92e9df9701b4d88c9fc159ea9ed0c12b82d89ff118bff18aa908cdab9ffd0895a5d8e302c6f5dfad02b6a4adb301c493b99b7dcf8e9b41b193891ddc94a711eabfb108eee0b1049fb9e102b5bd996cd8ad6794b320a1dd1ebd9113adeb0cb2eb068c9d02f7b701d4e56fbb35d11ced260add0a9109cf0983038101e701a5694d372321150f0b07050301131b80010200001acf0201000019e50223011813030226030712061802100601100519e3020302ce002b0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block49 (.cons rankEight1155Head1231component_11Block48 (.nil)))
      23 1970 0xa9526ef098601dfa0f09581cf4ab5d08780c545e9c3d08b8142a2dd8cecdf17a396c5aeab168bc9d9cef50dfbc0dce8cd06acc0aa98a304d3eaf4a2ef028eeae3b2e101a2c088b88750e4eccf8726d8b2e2d716849dcfdf07debdadab07ac89eff502b5e3ade502a681d0fb01b9eee8a3779cf3853dfaa2e11c94d5cf10f2e6c908b39fc90482f9f902a59ff166fee561dffb1ec9951ebd9112abf308ab9d068ed102e3df01d5b969e532e91ced260a9501b2001a01d401af010100001f9d02000a9726f1098601dfcce7a4bef54ac4a2b6eaa745f7a2a3d1fb42afe2a1b7a517a7e0e19ba9168ff68b92b70dfea0baa9ff06ade09ac1d104d4e093b8d5028fa088eb9b01a2e085a6dd50f4dfb3dd26e081a1cd1688c8c8a507e080a0a907adc2edb702b6a0a88702a6bbbe9901ba93b1d17a000501d10186bb9b1c9a9af510f6909308b4f3930483dfa302a5d9cb67938761f3991ecf971ebd9112afc108acef068feb02e4a501d5e369e532f31ced260a973b001901d1011f9c02000604f6019b26f5098601e0a4d5c3b9c14ae1c796bdeb4692dfcadfef42c9eccaccb117b0f598f5a51698ceee99bb0e83dff5ace306b09ffb94ad04d6cad1e4a102908ad3dc8f01a39fff84895194c4fd8926ef9e9fb916919eb9b107e38686a507b0b4e8bb02b79a9ccb02a7af98d501badcc4ad779cf3853e9eec8f1ca5a5c110fce3a708b89aa70485a9f702a6ccff67bbcb6299d51edb9b1ebd9112b6dd08b09306929f02e5b101d6b769e533871ced260a9b01b0001a01d101f701000604f601a72781098601e2aca0a0a9a54bb9b5b5b8b746e597c089cb43988bc68bd517ccb2c0839916b2d997aec70e949ea6b58f30000801d4018a8ce7850292cab4aeeb01a4dfec9c8d51f3f5d98d279cf598fd16aba08cd507ec97b89907b98ad9c702ba87fa9702aa8aa88901bcb7fcc138000501d401e7feeb1cc6c5a51190dce308c28fe3048a89f302a9a79b68b597638d891effa71ebd9112ccb108b9ff068c9d02e8d52f000601d401c31ced260aa706001901d4011e8d010100001dfd02000aa92783098601e2d897afe6cb4bc887e5a29946f2f693d0c543a590dad69b17d0fcdbf09716b785c8f2890e96fe83f6c13b000701d101dcffabfceb0292ffd9e7a501a4ffe98ae35283e8bde327a4c3d7f316afcb859b07eddaab9707bac3d78902bac4f4b902aac495a701bcdcc5ef7dcf8e9b3ef497a51ccc8acb119486ad08c3e3ad048aef9d02a9e0f568c9b963a0a71f85a91ebd9112cfff08bbd1068c9d02e99b6d000601d101cd1ced260aa906001a01d101fc01000606c701af2789098601e3dbfcde9ebd4bf3fef4dfbf479c928ea5b343cca098b5ed17dedbafb79116c48addbccf0e9f9d9cbad730000701d101dfdf89be9d02949fca90d301a5dfdfd6e552b3c0ebe527bbaf94d516bccbeeed07f2a3849107beeecfcf02bbfbe39f02abf1dd8101bdcaa1f97dcf8e9b3f98e0d31cdcdabd119e838b08c8de8b048d9f9b02ab8e8369869f63da811f97af1ebd9112dae908c0c7068c9d02eaed01d4e569e533eb1ced260aaf79001901d1011dcb02000601d101d127ab098601e9c6e5e5b0c34decf7a1e5c14985db9adbcd45a9f7f6a99318acc988f3ef178dfda7b8b10ecdf8d292a930000701d101efa89bb0e3029ba9c6d0ad01a9ffaab09b54c1e09b9b28bce5c2ab1786a5f093088c94a6ef07d7b7a5b102c48881e102b3c99dff01c2b881877dcf8e9b40e880ad1dbaf4c311d6c5f508e4eaf5049ad9e502b2e2fd6bdee166a0ff1ffdd11ebd911398970cb2eb06b2dd02f49301dfa56fbb35951ced260ad179001a01d1010504f601000ad727b1098601eacacb93e8b54e98eeb1a2e749aef795b0bb45d187b488e518baa7dcbae9179b82bc82f70ed697ead6bf32000701d401f287f8f295029cc9b6f9db01aadfa0fc9d54f1b8c99d28d3d0ff8d1793a6d9e50890dcffe907dbe29df702c5bef0c702b4f6e5d901c3a5dd9139000501d4018cc9db1dcbc4b511e0c2d308e9e5d3049d89e302b4908b6c9bc766dad9208fd71ebd9113a38126000701d401f5e502000601d401b31ced260ad706001a01d401a7010100001b8102000add27b7098601ebceb0c2a0a74ec4e5c0e08d49d8939085a945f896f1e8b718c886b081e317a887d0cdbd0edeb7839ad53a000701d101f4e7d6b3c7029de9a7a38901abbf97c89f55a190f79f28eabcbbef17a0a7c3b70895a5d8e307e08d96bd02c6f5dfad02b6a4adb301c493b99b39000501d101b193891ddc94a711eabfb108eee0b1049fb9e102b5bd996cd8ad6794b320a1dd1ebd9113adeb26000701d101f7b702000601d101d11ced260add06001901d1011b8001020000000ae527bf098601ecfe8d8095bf4effaf8087954a8f8ddea19146acabc492cf18daaf9fb5db17b9b996dbc50ee9b5f9a09d09b88be9d5d504f8bcd38adf029fbebd84f101acbf8b82f755e0dc89f72988f6b7c717b1d3a5cf089bb1a4db07e5f18cc502c8e9c8b502b88be2ab01c5a5ded37dcf8e9b41e1f4f11df2a9bf11f7e5d908f5aed904a2cf8902b7a4816da9b567e1ab20b9e51ebd9113bca30cb2eb068c9d02f9cf01d4e56fbb35f91eb3260ae50a9109cf0983038101e701a5694d372321150f0b07050301131acf0101000019e7020a080519153317050f1705020c0519e5020403051a0a0e0a0c6218320c04020203100519e302050281002b0101000100
      (by decide) ⟨649, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1849,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2030 0xec52b9909860984edeafde106d0aeb4eda50381cfa3d4cb01e7afc8ccad7998f5a1f3378ba9d59d2186e5e6ab0b82a1f7b90aab99a4e509edd9dfe103b988b6f703a4c8cacb01bd83ceb378a59acf3c8aaf9d5400050ddd0197ccf903000d01b30192d1f760ffe52bddc51eab8b12def90bf6cd12000801b3018b01000801b301c501001a01b301af010009038501a902000ecb2b9f09860988cb9ff8ef06d38cc28beb0382eeb5a8a501e88f86b1e379caf793fd37a287cef32194b7e2c50b86e7f6970aafbbacab09f1e2b6ef03babeb9b903a5f692a501bdd1cfbd7388f9ad52000901d201b891ab03000e01d2018eb960ffe52befcb1eab8b12e6d70bfbc311000701d201dae502000801d201cb01001a01d201a8010200000c0607041915082b2707020c0c010e0000000606010c1359151413010a22000a0cb0010ecf2ba30986098b89c3a0a306d4f5f5caef0383d8c18ae101e8cedaa08779eca38ad937b19bcad7219dc3e0810b89ebf5ab0ab2a7b1af09f4bdc6a303bbb7e5e503a6e9ece101be85d09973a8c0c94f000901b301bcd2af03000e01b301b6e560ffe52bfbcf1eab8b12ebeb0bfee711000801b301a101000801b301cf01001a01b301a301010300060dcd0110a102000ed12ba50986098ca8d4f3fd06d5eacfaab103848dc6fbff01e8eec4979979fcf9868737b8e5c8c921a289dedf0b8badf4f50ab3ddb3f109f5eb8dfd03bbf4bbfb03a7a3d9ff01be9fd0c773b8a49753000901ac01bef2f103000e01ac01cafb60ffe52c81d11eab8b12eeb50c80b911000801ac01bf01000801ac01d101001a01ac01a001000606d901d52ba90986098ee6f89bb106d7d482e9b50384f7d2debb01e9ae9885bd7a9ea4fce337c7f9c4ad21ab95dc9b0b8eb1f4890ab6c9b8f509f8c69db103bcede8a703a897b4bb01bed3d1a373d7ebb34e000901ac01c3b3f503000d01ac0193f3a760ffe52c8dd51eab8b12f3c90c83dd12000701ac01dbfb02000801ac01d501001a01ac019b01000601ac01d72bab098609908689ef8b06d8c8dcc8f70385acd8cfd901e9ce81fccf7aaefaf89137cfc3c29f21afdbdaf90b8ff3f3d30ab7ffbbb709f9f3e58b03bdaabebd03a8d1a1d901beedd1d173e7cf814e000901ac01c5d4b703000e01ac0187bd60ffe52c93d71eab8b12f6930c85af11000701ac01dc9902000801ac01d701001a01ac019901000601ac01e12bb509860996a1e291cd06dd909da6c10387b5f685ef01eaed93d0a97b82a8e0f737f5b5b7d921c6b9d4cf0b97bdf1c50abf8dc8810a80d7cbcd03bfd9edab03aaf2c3ef01bfefd3b774b6c1874e000901ac01d0f78103000d01ac0194ecab60ffe52cb1e11eab8b1383850c8dc912000701ac01ddaf02000801ac01e101001901ac01108d02000503fb010eed2bc10986099ddccc87e906e2ccb7e3cd0389f499ada301ecac8f9b957be6acc58b38a2f1ab8521e1ddcd830ba0c9ef810ac7d1d78d37000601a901c2c5f2af04000701a9018bd5cb759596db07000901a901deba8d03000d01a90195e5af60ffe52cd5ed1eab8b1392c10c97b512000701a901dee302000601a901200eed03001a01a901ff01000505c701f902000ef32bc7098606e5aac58293038b93ab80fd01ed8bcd80cb7c98aeb79538b9cfa4db21efafc99d0ba58feddf0acbf3ded334000601a601c3fbf4f104000601a601c1d9d6d575c4c1c508000901a601e59bd303000e01a601a1f160ffe52ce7f31eab8b139a9f0c9cab11000701a601dfbd02000801a601f301001a01a601f801000506e8010ef92bcd098606e888d2a0d9038cb2bcd4d701edeb8ae6817ccab0a99f38d0ad9eb121fd81c5b70ba9d5ecbd0ad095e69931000601a601c5b1f7b304000601a601c2a7d7df75f3ecaf08000801a60110ebfd9904000d01a60196deb360ffe52cf9f91eab8b13a1fd0ca1a112000701a601e09702000701a6010ef902001a01a601f101010000000f8b2bdf098606f0a2f9fcab03908ff1cfe501f089c496a37de0b5ffbd3994c78bb322a5f7ba850bb7a7e8d70adcfbfceb37000601d201c9d3fef904000701d20191dafd7781eced07000901d20180a1eb03000e01d20193f960ffe52db08b1eab8b13b9970989cf11000701d201e2a502000801d2018b01001a01d201dd01010000021b0908071219051811060112070e000000020105181304076c1e080907120606131028000a03f7010f8d2be1098606f197d3dbed0390c4f7c18301f0a9ae8db57df18bfaeb399c9189a522aabdb8e30bb8e9e8a10adeb1ffad31000601a301ca90d58f04000601a301c4abdbab7791d0bb08000901a30182c2ad08aafdd707000901a30198a88f60ffe52db68d1eab8b13bbe1098ae912000f01a3011f0f8d03001a01a301db010100000fcb02000f9d2bf109860393eda6caf301f2a7fdc6c57ef6bbd5db39d8e0f8b522ceedaed30bc4f9e4f10ae9e293bd34000601a701cdf686bf04000601a701c5fbde9b5cb19af308000901a70194c6bd08b382b907000a01a701c9bf60ffe52de69d1eab8b13d0b10994b911001101a7019d01001a01a701ca01020000010700810fc902000f9f2bf309860394a2acbc9101f2c7e7bdd77f8791d18939e0aaf6a722d3b3adb10bc6bbe4bb0aeb9895ff06eba18caf03ceb2dcd502a3e0aee501c695dec95cbdac913aacefe11ac2f8cf1196e6ff08b48fd303e4fef902a2ffaf0199ddd560ffe52dec9f1eab8b13d2fb0995d30688cf02e18101d3e76ef932b71ea11e0f9f0a8b09cf0983038101e701a5694d372321150f0b07050301130fc8010201aa00310101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1733,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block51 (.nil))
      31 2196 0x601bc01c52a9909861eee87d9bdb912c284cfa4ef08b5a58190e1069681c58ca502e78cab85cb01d7bacd83ad70edf7caf333a6aadc9d1ee3e6b7ab0aa1a292b909d09883e50996f5f2e1039addabf70387d1fbcb01b083b7b3708297cf3ad6bd915e000501bc0180a7f903000d01bc0188c6f760ffe528dcc509000701bc018dcd02001101bc01c501001a01bc01ed01000804d501000dcd2aa109861f80a5dcb3e112ccfd849f8708baa1c7dfc90699d4ac8aad02e8e0c2cac301d8b9f4dff571b0cfb8ab33c4d2d3e51ef5feb2a30aa7aa90e109d5f08ded099cac91c9039cd084cf0389b9b0c301b0ebb8eb70c4afe73af992f960000501b80189e2a103000e01b80197cf60ffe528f4cd08000701b801949502001101b801cd01001a01b801df0100050ad0010dd32aa709861f8dfc9eccbf12d597abfad908bdfefcdad7069cb2b9a8f302e9ffd49e9d01d999b2c5ab71e2d1aab533dbb0cdbb1f83d0aebd0aabf08fbf09da9295b309a0b4e8d7039e868791038ae6f89d01b1b9b9f570f681f93b93935e00060db40190edff03000d01e10189d49160ffe52986d309000701e101998b02001101e101d301001a01e101d5010100000f2d010201900a2909020b0a000000080a0104011204290916100406180c0d1025000b03a101d92aad09861f9bd2e0e59d12ddb1d3d6ab08c1dcb1d5e5069f90c6c7b902eb9ee5f1f701d9f8f0aae17294d39cbf33f28ec7911f91a2aad70ab0b68e9d09deb49cf909a4bdbfe5039fbc89d3038c94bff701b287baff71a7d48b3bad93d55e000501bf0197f9dd03000e01bf0190d360ffe52998d908000701bf019e8102001101bf01d901001a01bf01cb010100000107008111c302000ddf2ab309861fa9a9a2fdfb12e5cbfbb1fd08c5b9e6d0f306a1eed3e5ff02ecbdf7c5d101dad8ae909772c6d58ec93488ecc0e71f9ef4a6f10ab4fc8cfb09e2d6a4bf09a8c696f303a0f28c95038dc287d101b2d5bc8971d9a69d3bc794836c000501dc019f85bb03000d01dc018acd9560ffe529aadf09000701dc01a2f702000f01dc01220ddf03001a01dc01c20102000015031008382818020f0401010112000512010101092c0116122018050d0105010e0f000a0bc8010df12ac5098612fe9af2c4f308d0d285c29d06aa88fbc1d102f09bacc0df01dcf6e7c0b973dcdae4e734cd86ade91fc7ea9bbf0ac2ce899509efbcbb9109b4e09c9d03a59493db0391cadedf01b4bfbfa772ee9cd355000901b501b4a8d503000e01b50182db60ffe529e0f108000701b501b1d902001101b501f101001a01b501a501010000119d02000df72acb09861386b59aa0c508d4afbabdab06ace788e09702f1babe94b901ddd6a5a5ef748edcd6f134e3e4a7bf1fd5bc97d90ac79487f309f3dec2d709b8e8f3ab03a6ca969d0392f8a6b901b58dc0b1739feee55e000901b501bbb4b303000e01b501bf9d60ffe529f2f708000701b501b6cf02001101b501f701001a01b5019c01020000119702000dfb2acf0986138bf1b4ddd108d6eddde4df06aed0bc9f9b02f2a4c9f6f501de95f9949374b088cdcd34f2f8a3a31fdec895950aca98878709f6cac7db09bbc482df03a7c3c2c90393ec80f501b5c1c18d73c0faf15e000901b201c091c703000e01b201e7c960ffe529fefb08000701b201b9f302001101b201fb01001a01b2019601000505ce010dfd2ad10986138ecfc1fc9708d88cefb8b906afc595fedd02f2d9cfe89301deb5e38ba574c0dec8fb34fac2a1951fe38e93f30acbda86d109f880ca9d09bcf1cab903a88098df0394a5ee9301b5dbc1bb73d1c0f755000901b201c2c09103000d01b2018cfbdf60ffe52a84fd09000701b201bbc502001001b2010dfd02001a01b2019301000507a9010e892add0986139f8491b3bb08dfc7d9aed506b581b0bbe902f597f38fc701dff4ded69175a4e2ad8f35a7fe94c11ffeb28ca70ad4e6848d0a80c4d9a909c582f8d503aaec9de3039780fdc701b6f7c3cf74b4e59b3aacefe159000501b501d0d7cd03000d01b5018df4e360ffe52aa9891eab8b1299ed0bc5b10688cf02e18101d3e71b000801b5018901001901b50111810101000010f302000e932ae7098613acdad3cc9908e5e3b1d19706b9c8f199b302f7a190c5dd01e193f0a9eb75f89095f535cdf089fb20959085fd0adcb081ff0a87d2e5f309cbe6df9703ad9bccd10399a29fdd01b7f9c5b57587c3b93abbdffb63000501b501dcc0bf03000d01b5018ed9d160ffe52ac7931eab8b129ebf0bcdcb068a9502e18101d49d1b000801b5019301001a01b501f20102000010e302000e9f2af3098613bd8fa383bd08ed9e9bc7b306bf858bd6bf02f9dfb3ed9101e2d2ebf4d776dc93fa8935fbabfda720b0b3feb10ae5bbffbb0a9096f4ff09d3f88db303b087d1d5039bfdaf9101b995c7c975eae7dd3aedaba762000501b201ead7fb03000d01b2018fd2d560ffe52aeb9f1eab8b12adfb0bd7b7068fa902e18101d5d11b000801b2019f01001a01b201e201020000000ea72afb098613c887d7fdd508f29ae2969b06c2d7f2d4c702fbb3cbb28901e3d293d19f779eebe7c13699d3f4ef20c2cbf9a90aebc3fde30a95eeff8709d9aeac9b03b1faaaad039de4e48901b9fdc98176acfff53b8eb2ef5f000501de01f492a303000d01de0190a3ad60ffe52b83a71eab8b12b8a30bddff0692e102e18101d6c91b000601db01210ea703001a01db01d7010100002301120608023d190c0f010f02040e0000006e05021b03152e0218140103030e06021028000a01b6010eb72b8b098613ddf8c1f28508fc93efb3eb06c9fdc0d0d702fedbfabbf901e5d0e38aaf78a49bc2b136d6a3e3ff20e6fbef990af7d3fab30aa19f939709e49ae9eb03b5dfdbdd03a1b3cdf901bbcdcbf171eb95a13bd0c1ff1ac2f8cf10a1cc9708aafdd703e4fef902a2ffaf0191c4dd56e3ed2bb3b712ccf30cb2eb0699d102e18101d8b96ef932b71ea1200eb70a8b09cf0983038101e701a5694d372321150f0b070503011310c1010101ac00350101000100
      (by decide) ⟨866, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block52 (.nil))
      23 1941 0x13c502000cdb29af09861cfcb9f2dde711b18991d1f107f3b2d9bcbf05e5d8b0c5fb02d190f3949501caa3ded8f369faabc0ed3094d9cc831cf2e8fab509d0f8a8e70984e8febb08cf879abf0381cdd4e902efd7de9501e7aeccbf5b000901e001b6c2df03000901e00181818d03000601e00199e972d991269ddb1eab8b16f89d0e000701e001a3bb02000b01e001db01001a01e001c401020000301404144109020805080a000000660f1506100805131701182a020321000d09a1010ce529b909861d939fb6b1d911bedfd3eacf07f9ceb1df8105ea9ff1a3c502d39a90caab01cbc2f0accd6acdd9a9d330bacbc1bd1d89c6f48b09d8c2a6d9098bf78b8508d5eb81810383fd83d702f1f980ab01e8e4cf817d84dd993aacefe121d0e8e163000801bb010584f9b304000501bb0180fed773b3af26bbe51eab8b178aa30f000701b801a68502000a07b7010ce502001a01b801ad01010000138102000cf929cd09861dc0eabdd9bd11da8cd89c8b088685e2a48505f3aef2ded902d7accbb6d701ce8193d4816bf4b4fb9f3186afacb11db782e7b709e7d6a2bd099a93a49908e3b2ce850388dbe1b302f6bbc4d701e0d6f6816b8db1eb64000501b5018cb5b703001101b50182c8b356e3ed26f7f917aeaf0c000701b501ab9902000b01b501f901001901b50113800200050cc1010cff29d309861dcec0fff29b11e2a6fff7dd0889e3979f9305f68cfffd9f02d8cbdd8ab101cee0d1b9b76ca6b6eda9319d8da6871dc4d4e3d109ec9ca19b099eb5abdf08e7bba593038a91e3f502f7e98cb101e1bf87b76bbf83fd5b000501dd019ba5d103001201dd0184f556e3ed2789ff17b9990b000701dd01acdf02000a01dd010cff02001a01dd01f301010000171f050e052a0118160203051012000506b40110140c172a06191e060703030c0d000b04d4018329d709861dd7d081adaf11e7e39ab4e9088ca1bac6c705f7f6b3bca302d9b5e8eced01cfa0a5a7db6cc7e2e48531aca1a1eb1dcde0e18d09efa0a0af09a1a1b0e308ea96b4c7038b8b90a102f8dce6ed01e284bddb6be090895a000501b501a59b8d03001201b501ada156e3ed27968317c0b50b000701b501ade302000b01b5018301001a01b501eb01000601b5018529d909861ddc97c28af911eac1a7d3af088dc0cc9aa105f8eb8d9be502d9eaeede8b01cfc08f9eed6cd8b8dfb331b3eb9fdd1dd2a6dfeb09f0e29ff909a2d7b3a508ebc3fca1038bc7e6b702f996d48b01e2a798ed6bf0d68f5a000501b501aa95eb03001101b50183c1b756e3ed279c8517c4830cb2eb0688cf03aea515000901b801210d8503001a01b801e701000509b2010d9d29f109861e92f1caedf1128baac6c1f7089cb6a086d90683e3c295fd02dee7b5acf301d2be86b4c56ea0c0a7db328ee386b51e88eed0d30a82fa9af109b3dfd1bd08fbe6d8d903919ff0bf02feccf2f301e5c7dec56db79ed75b000501ea01e5d6d303001201ea01b3bf60ffe527e49d08000701ea01ece502001101ea019d01001a01ea01b70101000064120812181305051003181701020e0203010102140000000608221201052d020133030609020101102e000b01e201a129f509861e9c80cca9851290e6e0ff83089ef4c3ae8d0685ccf5d58102dfd1c18faf01d2fddaa2e96ec1ec9eb7329df782991e91face8f0a85fe9a8509b6cbd6c108fec1e88d0392999ceb02ffc0cdaf01e68d94e96dd8aae35a000501e201efcc8f03001201e201dbeb60ffe527f0a108000701e201f08902001101e201a101001a01e201af010100003718050c0501010c0903130815010e0000000f070206050d36131717150301070e26000a05ed010da329f709861ea0c88d86cf1293c4ee9dc908a093d581e70686c1cfb4c302e086c780cd01d39dc499fb6ed2c299e532a5c1808b1e96c0cced0a87c099cf09b881d98308ffefafe70392d5f38102fffabacd01e6afeffb6de8f0e93aacefe120f4c6ed63001101bb0185f08160ffe527f6a309000701bb01f1db02001101bb01a301001a01bb01ab01010000129902000dad2a8109861eb7add0dac112a19bb0b6a708a6afada4a9068b8990928d02e28fe4b6e301d4bcd5edd56fa5f082cb32cbb2f5c51ead9ec6c30a8f8a97c109bf8fe5cd0986d396a9039585a1ef03829bdce35b000501bb016ebbcf8704001901bb0186d4ef60ffe52894ad09000601bb010af9f503001101bb01ad01001a01bb019801020000128302000db92a8d09861ed2dad58bfd12b1cfffedcb08adea979ac50690c5aacf9902e4ce87de9701d5fbd1b8c17089f3e6df32f8eee8f11ec8c2bef70a989694fd09c7d3f4d9098ee4c4c50397f1a6f30384f6ec975b000601b8019ef3ab03001a01b801cdf360ffe528b8b908000701b80183e102001101b801b901001901b801128201020000000dbb2a8f09861ed7a295e9c712b4ae8d8c9108af89a8ee9f0691ba84aedb02e5838dcfb501d69bbbafd3709ac9e28d3380b8e6e31ecd88bdd50a99d894c709c989f79b0990928c9f0398adfd890385b0d9b501af86cfa36fafb9b13aacefe11ac2f8cf0ff4fbc908aafdd703e4fef902a2ffaf0187e28960ffe528bebb1eab8b1299ed0b85b30688cf02e18101d3e76ef932b71ea1220dbb0a8b09cf0983038101e701a5694d372321150f0b070503011311ff010101bc002d0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block53 (.nil))
      26 2230 0x1509041411062e0212130c190c0d000b0e9f019128e509861bd3e497d7b510cbefa7e7d30bed86aedca907c5b2cca3bd05c3fab7f7f102c1e699b6bf01c18a8fa0d96591beecc72dfca89a891bcacba99f0998eeb8b508d09aa1b1089cf1bdbd02f088e0bb02defb94bf01dcebd3bd5c000901bd01bafd02000a12c801e3eda703000501bd01afbb6dbdb324bf911eab8b15f2d70e000701bd01a8d302000601bd01d51ea1230c9106001901bd01158901010000000c9728eb09861be1bad9f09310d489cfc3a50bf2f4cb8bbf07c990819ecb05c6d8c596b702c385ab8a9901c1e9cd868f65c3c0ded12e938693df1bd89da5b9099db4b79308d4bca8f708a0fa94cb02f1bee2fd02e0a8dc9901ddd8eecb64000901dc01cbc39703000901dc01e69bf102a2ffaf7aebfd6df3c524d1971eab8b15fdc116000701dc01aaa502000501dc013cf31ea1230c9707001a01dc01f70101000007031834080b01050b084149200a0c011016000b09a20114e102000c9f28f309861bf3d8dce6bb10df8284bdbd0bfadcf0f58707ce8cc7edb305caabac94bf02c4d9c2cf9101c2e8f4e2d7668698cc892eb1ae8ba71beab5a0b109a3bcb5bb08da94b2ff08a6b0b3b302f3b1bbd502e290919101deeabdb361000901c101e1cb9f03000901c101e9afa903000501c101bcd56ebbdd24e99f1eab8b168bf90e000701c101acbd02000601c1019b1ea1230c9f06001a01c101e001000a0cba01a328f709861bfce7dea1cf10e4be9efac90bfed183e9eb07d0caeb94e705cc94dfd3c302c5c3ceb1cd01c3a8c8d0fb66a7c4c2e52ec0c2878b1bf3c19ded09a6c0b4cf08dd80b88308a98bc2e702f4aae88102e383ebcd01dfb3a4e75c000907d801eccfa303000901c001eaf98502a2ffaf7be5816edfe924f5a31eab8b16939516000701c001adc902000601c001af1ea1230ca306001a01c001d501000502fd01bf02000cab28ff09861c8f85e197f710efb6d3f4e10c86b9a9d3b307d5c7b1e3cf05cfe7c6d1cb02c797e5f6c501c4a7f0adc366ea9cb09d2edee9fed31c85d998e509acc8b2f708e2d8c28b08aec1e1cf02f69dc0d902e4eba0c501e0c4f3cf60000901bd0182d7ab03000901bd01ee8cbd03000501bd01b5d96fa881258dab1eab8b16a1cd0e000701bd01afe102000601bd01d71ea1230cab06001a01bd01be0100050cae010caf298309861c9894e2d38b10f4f2eeb1ed0c8aadbcc89707d885d58b8305d1d0fa90cf02c881f1d98101c4e7c49be7678bc8a6f92eedfdfab71c8ee596a109afccb28b08e5c4c78f08b19cf18302f796ed8502e5defb8101e18ddb835d000801ba01228ddbaf04000901ba01efd69902a2ffaf7cde856fcc8d2599af1eab8b16a8e916000701ba01b001000607fc013deb1ea1230caf07001a01ba01b301010000148f02000cbd299109861cb889a7e291118885cb87d707e0dfd0d4f905d881eead9d02caf59af1d301c6c6a9dde56880a286bb2fa383ebd51caecf8db309ba9aaf9108efbed8dd08badbe6f902fabfc89f02e8f3f7d301e38cc4f960000901ba01e7d0d903000901ba01f5989b02a2ffaf7deb9f70cab725c3bd1eab8b16c28b16000701ba019bdd02000b01ba01bd01001a01ba018e01020000148502000cc1299509861cc198a99da5118dc1e5c4e307e39df3fcad05d9eba1eca102cbdfa6d48f01c785fdcc8968a1cdfd972fb297e7b91cb7db8aef09bd9eaea508f2aadde108bdb6f6ad02fbb8f4cb02e9e7d28f01e3d5acad60000801e70120f2938d04000901e701f6e1f703000501e70193cb70eec325cfc11eab8b16c9a70e000701e7019ce102000b01e701c101001901e701148401020000110b050310060218124e020412010e0000001b08011206181814130905130e0901011029000501010704de0100000cc7299b09861cceeeebb6831195dc8da0b507e6fba8f7bb05dcc9af8ae702ccfeb8a7e901c7e5bbb1bf68d3cfefa12fc8f5e18f1cc5ad878909c1e4ad8308f6cce5a708c1bfcdbb02fceef78d02eb9599e901e4c2c7bb59000901e70181f6db03000a01e70190c102000501e701d08d71a4d525e1c71eab8b16d4910e000801e701a701000b01e701c701001a01e701f50101000001121d0118050e0101090c1e0d020901100000001d0a04021b18051305100201301204010101122c000a05ed010cc9299d09861cd3b6ac93cd1198ba9abefb07e89abacb9505ddbe88eaa902cdb3be998701c885a5a8d168e4a5eacf2fd0bfdf811cc9f385e709c3a6accd08f882e7e908c2ed959502fdabcda302ebcf878701e4e6fb9557000901ba018797f503000901ba01f9f5af02a2ffaf7ee4a371b6db25e7c91eab8b16d7df16000701ba019ee902000b01ba01c901001a01ba01ef01000502f501e702000ccd29a109861cdcc5adcee1119df6b4fc8707ead8ddf2c905dfa7bca9ad02ce9dc9fbc301c8c4f996f56985d1e1ab2fdfd3dae51cd2ff83a309c6aaabe108faeeeced08c5c8a4c902fea4f9cf02ecc2e1c301e5afe2c95a000901bb0191daa903000901bb01fbbf8b03000501bb018ccf71dae725f3cd1eab8b16defb0e000701bb019fed02000b01bb01cd01001a01bb01e60102000001070081000cd329a709861cea9befe7bf11a690dcd7d907eeb692edd705e285c9c7f302cfbcdbcf9d01c9a4b6fcab69b7d3d3b52ff6b1d4bb1ce0d0ffbd09caf0aabf08ff90f4b308c9d0fbd702ffdafc9102edf0a99d01e69cfdd761000901ba01a1bdf703000901ba01fdedd503000501ba01c9917290f92685d31eab8b16e9e50e000801ba01b301000b01ba01d301001a01ba01d70101000013d302000cd529a909861ceee3b0c58911a8eee9f69f07efd5a4c1b105e2faa3a7b502cff1e1c0bb01c9c4a0f3bd69c8a9cee32ffdfbd2ad1ce596fe9b09ccb2aa890980c6f6f508cafec3b1038097d2a702eeaa96bb01e6c1b1b17d84dd993aacefe121a6df910ff4fbc908aafdd704fed2c302a2ffaf7fdda772a2ff268bd51eab8b16edb30cb2eb0688cf03a1f501d3e76ef932b71ea1220cd50a8b09cf0983038101e701a5694d372321150f0b070503011313d2010201bd00310101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1471,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block54 (.nil))
      26 2435 0x17ab02000400060294011a98f0b9dadb0fdbdd89839d0b9cf9ab82a70792b5f8bbd3059ec9d8abdf03defde3d68d02b0e7a893f1029fb1ef80bb01b6f1988bf70182d0ecd1d53c000501d8013cfb8883fd05001901d30106eba18caf05000a01ce0102a3e0aee505000501c90101c7bad9f701af86cfa30195b588a9018ebc9bd57d84dd995f8abfbd5ad4eed920003901ad012f0bbf03001a038401aa01040413030805150401010202070a0f0402030106010116054ecad1ad90910bbf289309865fe5faaae92bc5cef0c71a9095dd9108dadcc9db0895f3ba9f07e5a5c1d302dcd193b502ccb795f101d1978bd37d84dd9945dd83f11fd8eabf13828cd909bfdfdb04c3c68902cbc8d373f4b56ec2f122c8bf1eab8b14ded97e000701d701929d02000601d701bb1ea11c0bbf06001901d7010bd501040000178302000bc9289d09861aafd5fdaecd0fe9b3cb9bfb0ba6dbdaa6a10798d1d0de9505a3919989a903e29ec8e28b02b2f0c5ca8702a1abf8baed01b890a9dfd10183c2c2b28360b9a893cf3db08df59b2bebc0e6811aa6f3d6e708e2a6c7cd089d81c6e907ec89a89502df80c2a302ced8b88701d2cd8e955fdd9ddb0182000501e801f4b4c903000901e801c7beaf03000501e801d9a368b3db22e6c91eab8b14f0df0e000701e80194fb02000601e801ed1ea1270bc906001901e8011782010200001501091911050c0818160119021714000803ba0116fb02000bcb289f09861ab49dbe8c970fec91d8bac10ba8d5e3e0d30799f0e2b1ef05a485f2e8eb03e2f1f6caf102b3a5cbbba502a1ddfaacf701b8b093d6e30183d9a0abd960c9fe8efd2bf38ae3f31aabb9d5c508e3e8c797089eb7c9ab07edb6efef02dfbd98b902cf92a5a501d2f1c1ef5fede3e13aacefe11ff9f6cb7f000901d201c8a39d02a2ffaf74edb968c5e122eccb1eab8b14f4ad16000701d20195c102000501d20139f71ea1260bcb07001a01d201fa0102000016eb02000bcf28a309861abdacbfc7ab0ff1cdf2f7cd0bacc9f6d5b7079caf85d9a305a5efa6a7ef03e498d29cbd02b48fd79de102a2c1fe918b01b8efe7c587018486dc9f8560ebaa85d92c829edfd71ab4c5d38108e6ecc6ab08a1a3ceaf07f091ffa302e0b6c4e502d085ffe101d3baa9a3608eefed7c000501e10184facf03000901e101c9ecf903000501e10195e568e9ed22f8cf1eab8b14fbc90e000701e10196cd02000601e1018b1ea1260bcf06001a01e101ea0102000005030118013060051e0c1d080c010e14000b03ac01d128a509861ac1f480a4f50ff4ac8096930baec4808fe9079dce97acfd05a6e48087b103e4ec8085a302b4c4dd8eff02a2f480839501b98fd1bc9960fc8081872c89e8ddc91ab98bd1df08e8aec5f508a2d9d0f107f1bfc6fd02e0f39afb02d0bfecff01d3dedcfd609fb5f36c000501cd018abcd103000901cd01cad1e703000501cd01a9fb68fbf322fed11eab8b14ff970e000701cd01979302000601cd01951ea1250bd106001a01cd01e3010103000708a9010bd528a909861acb8381e0890ff9e89ad39f0bb2b89384cd07a08cbad4b105a8cdb3c6b503e692dbd6ef02b5aee8f1bb02a3d883e7a901b9cfa5aabd619dabf7e32c98fcd9ad1ac297cf9b08ebb2c58908a5c5d5f507f49ad6b102e1ecc7a702d1b3c7bb01d4a7c4b160c0c1ff6d000501df0195c0d503000901df01cc9bc302a2ffaf75d2a7699fff238ad51eab8b1586b316000701df01989f02000601df01a91ea1250bd506001a01df01d3010100000a0d021a19021020120b26060c12000a08a4010bdb28af09861ad8d9c3f8e7108282c2aef10bb8a6afb3e307a3e9efcfbf05ababc0e4fb03e88ce591a102b6cdfac59502a4ee89bdc701baaee38ff361cfade9ed2cafdad3831acfe9cbb508eff8c3e708a9e7ddbb07f8a3adbf02e3a2c9e902d2e18f9501d594dfbf60f294916d000501ca01a686db03000901ca01ceca8d02a2ffaf768ee969d691239cdb1eab8b15919d16000701ca0199f102000501ca013ac71ea1250bdb07001a01ca01bd010103000604fd01169302000be728bb09861af486c8aaa31092b791e6950bc482e8928f07aba4d9c5db05b0e7dba28703ec80f8868502b98c9decc901bbeddedadf62b3b1ce812cdd96c6af1aeb8dc3e908f984c1a308b2abecc70880b4dbdb02e68eceed02d5bc9ec901d6ef95db61d5b8b56b000501c301c792e703000901c301d3a7a102a2ffaf7787ed6ac2b523c0e71eab8b15a6f116000701c3019d9502000601c301831ea1240be706001901c301169201020000000bf328c709861b8fb3ccdbdf10a2ebe19db90bcfdfa0f0bb07b2dfc3bbf705b6a3f5df9303eff58afae902bbcac193fd01bdacdaa5cb6397b5b2952d8ad2b9db1b86b1bc9d098290bedf08baeffbd30888c689f702e8fad3f102d897adfd01d8c9cbf762b8dcd96e000501da01e89ef303000901da01d884b503000501da0180f16baed923e4f31eab8b15bcc50e000701da01a0b902000601da01bf1ea1240bf306001a01da01e9010100000402020202193f0711093a0e3c1e060212051218000703b20115cf02000bfb28cf09861ba1d1cfd28710ade49697d10bd7c7c6da8307b7dc8a8adf05b9f6dcdd9b02bd9ed8d8f501beac82829363da8d9fcd2da8fab1a31b98c9b795098898bd8708c0c885db088dfca8df02eaedacc902d9fee2f501d9db9adf61000801dc0120fea6fb04000901dc01db97ed02a2ffaf78d1c96bf6f123fcfb1eab8b15cafd16000701dc01a2d102000501dc013be71ea1230bfb07001a01dc01ce0102000012020422090504141305171b0a0507011016000501da0101070081000015a902000c8728db09861bbcfed483c310be98e5cef50be3a3ffb8af07bf96f480fb05bfb2f79aa702bfdcfc80a901bfeafdccff64be9183e12dd6b6a4cf1bb3edafc90991a4bac308c98c94e708968dd6fb02edd9b1cd02dcd9f2a901dbb5d0fb67000901d5019fb38703000901d501dff58102a2ffaf79cacd6ce39524a1871eab8b15e0d116000701d501a5f502000601d501a31ea1230c8706001a01d501a8010200001d1701180e0a111e010c020504020e14000a01c4010c8d28e109861bcad5969ca110c6b38daac70be9929be7c507c2f4a8fc8905c29184b8ed02c0fc8dd48301c0cabbb2b564f092f5eb2ded949ea51bc1bfabe30995eab9a108cdae9cad089a96ae8902ef8fb48f02de87ba8301dca2ec897d84dd993aacefe121aff98d0ff4fbc908aafdd704e2a3cb02a2ffaf7a878f6d99a724b38d1eab8b15ebbb0cb2eb0688cf03a7c701d3e76ef93cc11ea1230c8d0a8b09cf0983038101e701a5694d372321150f0b07050301131595010101ba002b0101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block55 (.nil))
      29 3716 0x1ba5020004000601fe0118b9c0d5f1b10ed5da80aab70abd9bdbd59512000c01ec0103bf899ec78706000601e601028c9f92aad106000601e00179f6f187df05000501db0138f39b94d705001901d6010503a9010a01d1010503a9010501cc0101ba95e88505000603a9018bbaf6db0184fda5df7d84dd9958dfd79754cfddeb15003901b0012f01001b01b0011ba4010dd30249acc281d4930add27b1098606d5c097b69904f1f3aae3bd029cc087e7b301aad9d1be8559b5868e9b28d2a5d7f518b1b09b930890badeb107d09cbefd07a2ed889902c5b494ff02b6a4adb301c39fa69957000503c9018ab7b31dcac7dd11dff7eb08eee0b1049cf7fb02b5bd996c97ff6794b320a1dd1eab8b13adeb260007029901f7b7020006029901d11ea1200add06001a03c901d201000507900106029e0118cbded8e7d90ee0d2b5a4cf0ac58481bedd12000c028c0103c1d6d5ea9f060006028601028de799f2f90600060280017ad1e8eeb705000501fb01399dd388ef05001901f6010503cc010a01f1010503cc010501ec0101bba0d4cd05000603cc018ca2f8930185e0bc08000523bd0159a1efaf558eeca34fc8e9ed41bafcab3eb5c6ef3aacefe12ee0fdb12ccae9bd29d6f4b31de0cfe51cafcee11c86feb730003101b001370ae503001a03b401f1010db90249e39c8ab78b0ae527b9098606dabcde858104f5c691e1c5029e949facab01abd8f99acd59f7ddfbd328f0cdcfbd18c3c8968b0896c2dcd907d5f4c98507a8a3a78102c7a6edd702b88be2ab01c4b0f5817d84dd9941bafcab1de0cfe511ed96a308f5aed904a08bb302b7a4816ce8d767e1ab20b9e51eab8b13bca301810007028401f9cf02000502840135f91ea1200ae507001a03c701b80100051fe50187020003000602990118f4e29fb1f30ef9a1acb7c50ad6ced6cc9f12000c02870103c7c4f299b50600060281010291a9aaf5d306000601fb017c9eb6b5bd05000501f60139fd90eea505001901f101050fee010a01ec01050fee010501e70101bdd988ef0500060fee018e8cfbb10187bfcfbd7d84dd995ab6e5e5569cece14fc8e9ed42a897b93f9dd8a521003501c3013101001b01c3011a8601010204070f0102090509074d01010110100f010114054adea6de95d90af727cb098606e5d4fcf6ab04fde0b9bd9702a1f1d4a7b901adf7b2caef5b8de3d1f129b4e7bcbf18ecbe8ad908a494d8f307e2dadfd707b4bdacab02cbc8f59d02bc94b9b901c6f8c6ab6a000501ce01a897b91e92a1f7128afae109849ef304a7979102bbabab6e9e9d698eb920eff71eab8b13dce126000601ce0102fec503000501ce0136d31ea1200af707001901ce010d830200050fcd010601d301198bc7e385e50f86f7eed0a30ae0b185f09912000c01c10103cae5d7a5b306000601bb010293a3b4b08506000601b5017d908c95eb05006a01b001260b8103001a039b01cf010cf9024ba2d7a991af0b8127d5098606ebf0d598ed0582a7fa9ae102a3faf1ddcf01af96c49ec95be191bad729dad9b1f919839c84af08abded6e507e9e8eca107bba192ed02cdf8a48b02beb5dbcf01c8aec8ed7d84dd9942e4edcf1eadec81129bc0e7098cc0e504ab8fb702bdcbed6f838b69eecf218e811eab8b13eee70181000701eb0181a302000601eb01851ea1200b8106001a039501e7010300000f271701130511071701181401040e14000a0397010601d80119abbca894eb0f9a8acba68d0aee87c888f706f4cad0e2e318000601c00103cfad9882fd06000601ba01029681c1cecb06000601b4017eaf9de9c505000501af013afcb8caed05006501aa012701001b01aa011985010cc7024c82b4f8bec10b8f27e309860588d8eeb7af02a6ee9af6a101b0f5a9e0c75cd5eb9a992a8fdfa39719a385fbc108b6acd3eb07f3e2fdef07c4e088e302d1a0ffa502c1cad8a101caadb2e351000501ed01b9e6a11ed4ba8f12b2d689099889eb04b0d1b902c0dfe37090a56af5a121b88f1eab8b14888926000701ed01858d02000601ed01cb1ea11f0b8f06001a039701c2010300001203050c070419151604191a0a0206051016000a1996010601d80119b4cba9cfff0f9fc6e5e3990af1fbdafddb06f788f48a9718000601c00103d0d3f3d4c906000601ba010296e5c5b2df06000601b4017edcd9dcf105000501af013b91d4c4f905006501aa01270b9303001a02fd01f101000502fd019de1fceffd0b9327e70986058ac2a1f6b302a7d8a6d8dd01b1b4fdceeb5cf79790f52a9ef39efb19ac91f8fd08b9b0d2ff07f6cf82f307c7bb989702d29aabd102c2beb2dd01caf69a974a000501d301d288dd1edfbe9312b9a5a5099bb0ff04b29b9502c1d39770b8d16b9bdd21c4931eab8b148fa526000801d3019901000601d301df1ea11f0b9306001a02fd01b80100051692010601d80119b992eaadc90fa2a4f381df0af3f5e4b88d06f8a885ddf118000601c00103d1a7a1bdaf06000601ba01029797c7a4e906000601b4017ef3b7d6c705000501af013b9ca2c1ff05006501aa01270b9503001a03a601e7010cbd024cabb8bf88db0b9527e90986058bb6fbd5f502a88dacc9fb01b1d4e7c5fd5d87ed8ca32aa6bd9ced19b0d7f7db08baf2d2c907f88585b507c8e8dff102d2d781e702c2f89ffb01cb9acdf150000503a601de99fb1ee5809512bcccf3099d84c904b3808302c28cf170cce76baefb21ca951eab8b1492f326000701fc0186df02000601fc01e91ea11f0b9506001a03a601b301000506a801d5020003000601fe0119c2a1ebe8dd0fa7e18dbeeb0af7e9f7acf106fae6a985a518000601e60103d2cdfd8efb06000601e0010297fbcb88fd06000601da017fa0f3c9f305000501d5013bb1bebc8b05001901d0010503a3010a01cb01050ca0010501c60101c2a796a10500060ca00191c781bf018ae58ff37d84dd995cd08ccb58a98a8f15003901aa012f0b9903001a038201d4010cab024cc6e5c3ba970b9927ed0986058da0af94f902a8f7b8acb701b294bbb4a15da99982ff2ab5d198d119b9e3f59708bdf6d1dd07faf18ab907cbc3efa502d3d0ae9302c3ebfab701cbe3b5a57d84dd9943f6bcb71ef0849912c39c8f09a0abdd04b4c9df02c380a570f5936bd5b721d6991eab8b149a8f7b000701d80187eb02000501d80137fd1ea11f0b9907001a038201aa010400000006000601dd0119cff8ae81bb0faffbb59abd0afdd893dc8706fec3de80b318000601c50103d4c886c9ad06000601bf01029991d0df9b06000601b9017fe58db6f505000501b4013bd1a8b39d05001901af010508fd014c01aa01280b9f03001a038101b7010c9f024cefe98a84b10b9f27f30986058ffebcb3bf02aa96ca809101b2f3f999d75ddb9af5892accaf92a719c7b5f1b108c2bcd0bb07ff9391ff07cfccc6b302d586b0d502c599c29101ccd0d0b350000501d7019af0911f80ca9f12cd92f909a5a6bb04b6f8a902c4adb371b1d56c8f9121e89f1eab8b14a4f926000701d70189bd02000601d7019b1ea11f0b9f06001a02fb019b010300001893020009000601d90119e296b0f7e30fbaf3ea94d50b85c0b9c5cf0783c0a4cf9b0593d1a3b1c703d795bdecc524000601b501029ad9d8a7c306000601af010180c0859dcd06000501a9013bfbe0a7b505006501a401270ba703001a02fb0192010c8d024da6c392e7a90ba727fb098602abeae1c58901b3f3a0f69f5e9df2e2c12aead789ef19d9cdeca908c8c4cee30884eb9c8707d582e59b02d6f989ad02c780f78901cde29f9b4a000501d701cbb5891f96d2a712dab1b109abf4e304ba8be102c6949b7282ad6cdc892280a71eab8b14b3b126000701d7018bd502000601d701c31ea11e0ba706001a02fb0189010400001881020009000601d90119eba5b2b2f70fc0b084d1e10b89b4ccbab30785fec7f6cf0595bad6f0cb03d8bc99be9124000601b501029bbddc8bd706000601af010180edc190f906000501a9013c90fca1c105006501a4012701001b01a4011880010c87024dc1f09798e50bab27ff098602acd4eda7c501b4b2f4e4c35ebf9ed99d2af9eb85d319e2d9e9e508cbc8cdf70887d7a18b07d7ddf4cf02d7f2b5d902c7f4d1c501ceab86cf4b000503d901e3d7c51fa1d6ab12e180cd09af9bf704bbd5bd02c787cf72aad96d82c5228cab1eab8b14bacd26000702a2018ce102000602a201d71ea11e0bab06001902a2010c80010404000703ff010602b60119efecf390c10fc38e91f0a70b8baed5f4e507879dd9caa90596afb0d08d03d98fc7a6f7240006029201029befddfde1060006028c010181849f8acf0600050286013c9bca9ec705001902810106eba18caf05000a01fc0102a3e0aee505000501f70101c582a5d501af86cfa30193cb858b018cdd88cf7d84dd995df5c98759c6ee9b4fc8e9ed44efe8e341d68cc73aacefe1319981d92ef4adc529d6f4b31fa798ad1decfa891dc29acf1c92cec34c003101b701380bad03001a03b701f70107040205100f0103080a04050101100504040b0914054dcfc6d9b1c30bad2881098602ad89f398e301b4d2dedbd55ecff4d4cb2b81b583c519e79fe8c308cd8acdc108898da3cd07d98bbca902d8af8bef02c8aebee301cecfbaa97d84dd9944efe8e31fa798ad12e4a89b09b0efc104bcbaab02c7c1a972beef6d95e32292ad1eab8b14be9b018800070280018da7020006028001e11ea11e0bad06001a039e01fb010300001a17160706121302020120100c010903100000001433141801032a04120a0a24000702fd010107008100000007000601d90119fdc3b5a99f0fcba8b9cbf90b919cf2a3fb078afb8ec5b705998dbdeed303db89d0e1a902aea984ecbd029d85e3d3ff30000601a9010181c8b8f7d106000501a3013cbbb495d9050065019e012701001b019e0117dd010bf3024df8ca9ffbdd0bb32887098601b5b29cc18b5f81f6c6d52b9892fd9b19f4f1e4dd08d1d0cc9f088dafab9307dd9493b702d9e58eb102c9dc86bd01cfbcd5b77d84dd9945949cbd1fb7deb312ee9f8509b5ea9f04bee8f502c8eeb772fbb16dcfbd22a4b31eab8b14c9850cb2eb0688cf038ef901d3e76ef938ff1ea11d0bb30a8b09cf0983038101e701a5694d372321150f0b07050301130bee010301a200330101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,2,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 262 0x118502640c083004070d120204182c0210000501c10111830200054b01f50100050601e50100050601d90100051c01c50202030c281404090c32010d0201091000063901b30100055401ab021b020713140915181a011804080406010101120510a91800053101a502132405180f011e010118180d0a020e0502000010a3021b0603140a0f031008182d0609070501100510a102030000109f32000506019b01000506018f0201000010810700050601fb0100050601f50100050601e10100051e01dd0203041808070602101e032c110901010110050200000fcd020100000fcb026f0202052708011107080d02012c030110010301020216050fc902033c00430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block57 (.nil))
      35 279 0x13850200050601f70100052001ef02080d0203023018060e01250d010d04050201121500052401eb0100050601bb0100053601b3021c010713040118101603061513160b1100071801af020e0303041731040e31050409060401011005020000129d020100001287021801121e180e0701021404180e030404100512850203000012833a00053401f102100d0730140404370d190a0511ef1000051901e3020a0f0811481206160402080b01010e0511e11400053501d90100054b01cf020324100c1902052b05020b0505021000062f01c50222311504060d02032d05021202010e0511c30203000011a90215020302342203021804012506060e05020000119f30000506019902010000119702010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block58 (.nil))
      36 419 0x15d3026e080a1018210f140301180d020a0e0515cf0203000015ad021d02031a42060a050801240208012a00053001ab021a101a06110601111e05080104050102100515a91600052e019b0213140a13031a1106010e2e0603020101100515990218040218091e09161a030d0503010e05159702050000158f0207072f0f180a0b2401020a0d0c05158b4000051b01fd0223011817011c0f041302041705080c01100514fb1600054701e50227070218071001181503180c09030e040304120514e302231312040d0401180224010605010e0514e10205000014d9021104051804087a04043411060c0514d70203000014c34800050601b70100050601930201000014890700054701f9021a14050429070f151a0406010c0513f70204093014040e0a100726010201080e0504000013f3023504150411050101290205020b0106010301120502000013e94200051f01db021a142d040201320c0301030102010e0513d91400051d01d70201000013c90207041b010a253111030301010c0513c70203000013b102110304140f0e0116021818170e0407011005023200470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block59 (.nil))
      36 304 0x19d502010000198d020202041a181811071304190215020e0519891b00051901f702041e14010f6a1a130e0f0805010b0e0518f30203000018ed1a00050601db0100050601bd0100050601990201000018870700054801fd02150401020c0c111f13040c0630080e05171300054e0117e30205050b0d110601290718140418010e0517e1020104480f0d111a01020b050303010e0504000017af0201000017873100051f01ff020208180e22170115190f010307010e0516fb1400051f01ef0201000016e90201330201111c02010a28120202010e0516e51a00051801d90203071501871b1b06160b020c020c0516d71300051701c3022d1906040c082405061c15010c0516bf02030000169702100d0f560218090e010c040701010e0516950203000015ed02013300450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,true⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block56 (.nil))
      21 2767 0xe0604080f01150314041304011503180e04020202011617000906ec012087020004000601f501178ca3ba8db506000601ef0109f2fcf4aaa906000c01e90103a6a9d1b8e306000701e301fdb2cabbd505000601dd017396fef89b05000501d80135e08884f305001901d301050aae010a01ce01050aae010501c90101afeee0d90500060aae0183dee9877dcf8e9b08003d01b6012d01001b01b60120860110850245a4eaaea89f0a9126e509860dede289a1d306a6a0f8c9bd04cfa0d8b5f1028ce0a898bf01a1a0988ed954bbc3bec726b2aaa8891784cccb9f07d6eeeeb5079a97dfb106efa9e3bd02b3b2cabb02a58df6bf01b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708aff8b503feffa702a4acbd6699bb61b9bf1ebd911eab8b12a4d708a7f9068c9d02e2d301d4e569e532d51ced210a91019d001901d70110830104000001070081000b000601d8011795b2bbc8c906000601d20109f6f1879f8d06000c01cc0103a7d0ad8aaf06000701c601fe96ce9fe905000601c00173c4baebc705000501bb0135f5a3feff05006501b601270a9503001a03c401df010ff70245c097b2d9db0a9526e909860df39ea3dedf06a8df9bf0f104d18a8bf4f5028dcab3fafb01a1dfebfcfd54dcefb5a326c1bea3ed178dd8c8db07d9f2edc9079d83e4b506f284f2f102b4abf6e702a681d0fb01b980e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308b39fc90480c98302a59ff166c1e761dffb1ec9951eab8b12abf308ab9d068ed102e3df01d5b969e532e91ced210a95019c001a03c401ef010300001e01030216021301042f0118041004020a080203141a0005180101031802182c0102010e060202240601030312000d03c001cd020003000601d8011799f9fca69306000601d20109f8eb90d9bf06000c01cc0103a8a3daf39506000701c601fec8d091f305000601c00173db98e59d05000501bb0135fff1fc8505006501b601270a9703001a03e901cc010feb0245cdedf4f2b90a9726eb09860df5fcb0fda506a9feadc4cb04d1fee5d4b7028dffb9ec9901a1ffd5f48f54edc5b0d126c988a1df17929ec7b907dbb4ed93079eb9e6f706f3b2bacb02b4e8ccfd02a6bbbe9901b9a594cb549cc3c53de1dc991c89c19710ec8dc108b4f3930481adf102a5d9cb66d5fd61f3991ecf971eab8b12afc108acef068feb02e4a501d5e369e532f31ced210a97019c001a03f801e601040000152a06020217180f061e0a0107020214000707ce010e060404021610070209101305160d0d0c0d1213000b14b2011fa7020004000602900117a388fde1a7060006028a0109fcdfa3cea306000c02840103a9cab6c4e106000701fe01ffacd3f68705000601f8017488d4d8c905000501f30136958df69105001901ee010503c1010a01e9010503c1010501e40101b19ca8b305000603c10184e0eaed7ecb8ac97d84dd9954bdcfd150c786dd4fc8e9ed18003901c5013001001b01c5011fa6010207040101112603040210060b0d0301100545e99af9a3f50a9b26ef09860dfbb8cbbab106acbcd0ebff04d3e89993bb028ee9c5ced501a2bfa9e2b3558ef1a7ad26d89c9dc3179baac4f507deb8eca707a1a5ebfb06f68dc9ff02b5e1f9a902a7af98d501b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b89aa70482f7cd02a6ccff66fea96299d51edb9b1eab8b12b6dd08b09306929f02e5b101d6b769e533871ced210a9b01ac001a03d601d3010400000006000602a50117beb68292e3060006029f010a88bbdcaccf06000c02990103adbec9b9c50600060293010281d8dfa2c3060006028d01759188b2cd05000502880136d4e1e4b5050019028301050a9b010a01fe01050a9b010501f90101b2eccb9f0500060a9b0185fced817fdfeccd7d84dd9955a0f3f551a5dcb14fc8e9ed3ec2e6893bceeeb53aacefe12cd4a4ab2acaceef29d6f4b31cb5d1a71b8cc9bb1ae5e2cd1ac2f8cf19c6afa944003101b601390aa703001a03a401b901000503a401bba286b8a90aa726fb09860e8bed9af1d506b3f7bae29b04d9a4b3d0c70291a7e8f68901a3fea5ad9f55f2f58bc12785d890ef17b6cebda907e7c4e9e307a9e9fb8706fe9ef89b02b8cdfead02aa8aa88901bbc8b29b56000501ee01c2e6891cb5d1a71186cab108c28fe30487d4e102a9a79b67f7ad638d891effa71eab8b12ccb108b9ff0688cf02e8d52f000601ee01c31ced210aa706001a03a4019c010300000a0f2f1914042608020805010204040115000803a4011ea9020004000601d80117c2fdc2f0ad06000601d2010a8ab5e5e78106000c01cc0103ae91f7a2ab06000601c60102828ae194cd06000601c00175a7e6aca305000501bb0136dfafe1bb05006501b6012701001b01b6011ea8010f9d0246c8f8c8d1870aa926fd09860e8ecba8909b06b596ccb5f504da998db0890291dceee7a701a49e8fa4b15683cb86ef278da28ee117bb94bc8707e986e9ad07ab9ffdc906ffccbff502b98ad4c302aac495a701bbece5f55d000501e801cef7a71cbb93a91189f1ff08c3e3ad0488b9cf02a9e0f5688bc363a0a71f85a91eab8b12cfff08bbd10688cf02e99b2f000601e801cd1ced210aa906001901e8010f9401040000060f0104161a0e0915011b18021201041017000a06ce010601d30117d0d485898b06000601cd010a90a482969706000c01c70103b08c80dcdd06000601c1010283a0e6eaeb06000601bb0175ec8099a505006a01b6012601001b01b6011df5010f8b0246f1fc8f9ba10aaf278309860e96e5cfebed06b8f481b18304dcf79acecf0292fc80bb8101a4fdcd89e756b5ccf8f927a48088b717c8e6b8a107edcce88b07afc2858f0783d5978302bac0d78502abf1dd8101bcda81837d84dd993ef3ab811ccbd9af1193e8e908c8de8b048ae89902ab8e8368c88563da811f97af1eab8b12dae908c0c70688cf02eaed01d3e769e533eb1ced210aaf019d001901fc010efa010300001bf502000a000601fe01189e93d1bff506000601f8010ab1bfa2f6e906000c01f20103bb958bd2a306000601ec010289f386fe9506000601e60178eebdaddb05000501e10138b3c7a6b305001901dc0106eba18caf05000a01d70102a3e0aee505000501d20101b8c5c59901af86cfa3018a9ef4c70183e8c3db7d84dd9957fcb2f353f1889720003901b6012f0ad103001a03a101f4010dfb0248dabaf4bfdf0ad127a509860ec5a5b0f39306ce85adbffd04ecb790a6b1029a81e4bfff01a99ad5f39958d182aa8728a4e9e4c918968ca2df0887aee0f507c7d8aff1079adbd9fd02c2c88ffb02b3c99dff01c1c4effd5c000501eb01c1cfff1da9bbd111cc8a9708e4eaf504989ae702b2e2fd6b9efb66a0ff1ffdd11eab8b13989708dcb90688cf02f49301d3e76ef935951ced210ad13b001a039b01fa01040000181a0f08010e060418151e0b09020e14000a038a010601d80118abea93d8d30ecdbfd8cee50ab7adbfa5ff12000c01c60103bd8f958cd506000601c001028b898cd4b306000601ba0179b2d79add05000501b50138d3b19dc505006501b0012701001b01b0011bcb010df1024983bebb89f90ad727ab098606d1e2e2bb8b04ef959dc4f7029ba0f693d901a9fa93d8cf5983849c9128bbc7de9f18a3de9ef9088bf4dfd307cbfab7b7079ee4b18b02c3fe92bd02b4f6e5d901c2b28b8b7d84dd9940e683d91dba81d711d6818108e9e5d3049ac9b102b4908b6bdbbd66dad9208fd71eab8b13a3810cb2eb06b6ab02f5e501e0a36ef935b31ea1200ad70a8b09cf0983038101e701a5694d372321150f0b07050301130de5010301b400210101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1291,1,true⟩],1801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 296 0x1185020b061302041818581f0c251007020e0511831500052301f70100050601e50100053901db02100808042c290718082404010c0510d91200053b01c502480c0c3011040201080f010a0d0103060b030101141700053701b30100055201ab020f012906011519013004011001040e0510a91400053301a7020605081d0402311701210205060f0005180102000010a3020104101502050b0a1a31090b02010101100510a11a000525019f01000506019d0201000010910211030c231603150230010c0506020e05108f0203000010832000050601fb0100050601f50100050601e10100052001df02060902072f011103041601012f0a0309030112050200000fcd020100000fcb021e021818290718060f0303090407010110050fc902033800430101000100
      (by decide) ⟨900, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1291,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block62 (.nil))
      35 293 0x13850200050601f70100052001ef021e02181818070504011f180205020703051300072601eb0100050601bb0100053c01b302192c0418070b030318130707010506020101121500051c01af02040f04010414420204041415010202070c0201011600057301129d02010000128702080501301808020d1f2802010c0512850203000012831f00053401f10201040423092935041002020101010e0511ef1400051501e3022c160d2e02191b0904090a0511e11000054001d90100055601cf02100b052b01072205010118160203060b01010102141700053401c502018e13072e010113050b0d0304050503020102120511c30203000011a9020e0e2a02180b0c010207020508010e05020000119f35000506019902010000119702010900450101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1231component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1291,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block63 (.nil))
      36 414 0x15d3020617021701230c01140a0c0609070801100515cf0203000015ad021c0b0d182a0303120519020c06020102100515ab0212050702112b0517011f183e00062c01a90100052c019b02070b3204270801140f0d0a0703050e05159902030102111e0b020a620840090f010e05159702050000158f022805031701303005020a03050c05158b3e00051901fd020a0b03140415020f0a0b0d4701010e0514fb1400054501e502080d0105311804040f2d0e0608010e0514e302081d131d16021401030d0b0906010801100514e10205000014d90208060c0b0141070d0b1a10070c0514d70203000014c34600050601b90100050601930201000014890700054701f9021611071d0f091206013002170c0513f7020d020912021304012f010408240907060102120504000013f502134c02070a0203023306030504040e0502000013eb4200052301db020f070901140417011503181e141202010101120513d91800051b01d70201000013c9020e0c270a011602430b130a0513c70203000013b102060d0106150304142c180421010c02011005023000470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,2,true⟩,⟨1291,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block64 (.nil))
      36 399 0x19d702010000198d02111d0101073e02013002080b02020e0519891b00054701f902020c0a0e1701042b090e01012e030e0518f7020e040c020f05030544181c0507020601100518f30205000018ef020a0b030b071e1814161e0c0507010e051841000502a30118db0200050601bf01000506019902010000180600065401fd021305111b18150102131f12050c0517110005580117e302150401090d1c181105012e03100101040201120517e1020c0817071829041901010708090207050a01120504000017b1330005060187020100001781020c1405014a045a08102c0f0d14021600055101fb0100051901f102120d1405182d01021816020a0d020e0516ef1400051d01e9022a04021818180e03070b2401030708030301120516e51800051b01d9021f16010218180b0c0c07061a090b0201100516d71600051701c3020d0c0803012f05101c090f010c0516bf020300001697020903021c140410160401160219021601100516950203000015ef020501120d2911040f081b110107010e0515ed02034800450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,true⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block61 (.cons rankEight1155Head1231component_11Block60 (.nil)))
      25 1411 0xa9126e5098601e8abb0baf1d54db99093d0c748d58dbf839b45a4eaaea89f189caf958189178ca3ba8db50ec49ca69a9f06cdc785ddb104ec89b7b3b50299ed81f4bb01a98e9adfbd54bbc3bec728a1edfead1784cccb9f0886e2e68907d6eeeeb502b3b2cabb68000601d101b8b7f9bd53eaf1b33dbda8bf1bf8fb9110e296d708aff8b503feffa702a4acbd6699bb61b9bf1ebd911eab8b12a4d708a7f9068c9d02e2d301d4e569e532d51ced260a9144001901d101209102000601d1019526e9098601e9878ca5ade94dd7d9b78fa348f1e595e2c745c097b2d9db18a5f787a0ed1795b2bbc8c90ec9fad193db06d094eadab504edfe9b86c9029adca3c8e701a9d0fbdef154dcefb5a328b1e0c1a1178dd8c8db0889f9d9ed07d9f2edc902b4abf6e766000701d10180e0f1548bfdbf3dd5cafb1c83ff9510e8e5f308b39fc90480c98302a59ff166c1e761dffb1ec9951eab8b12abf308ab9d068ed102e3df01d5b969e532e91ced260a9543001a01d101e901000601d1019726eb098601e9b4fa9acbf34de6fe88eed149809181929d45cdedf4f2b918aadb80b0df1799f9fca6930ecce9e6d0b906d1bbdd98f704eef8ccf093029b93f4b2fd01a9f2ac9ecb54edc5b0d128b9d9e2db17929ec7b9088bc593df07dbb4ed9302b4e8ccfd66000701d101a594cb549cc3c53de1dc991c89c19710ec8dc108b4f3930481adf102a5d9cb66d5fd61f3991ecf971eab8b12afc108acef068feb02e4a501d5e369e532f31ced260a9743001a01d101d501010000000a9b26ef098601ea90d68588874e85c7acadad499ce8d7f1c945e99af9a3f518b4a2f2d0c317a388fde1a70ed2c891c9f506d489c295fb04f0edb0c3a7029c839687a901aab58d9dff558ef1a7ad28c9cca5cf179baac4f5088edc87c307deb8eca702b5e1f9a96d000601d401b9edfbff54bdcfd13df9fed51c94c59b10f2dcdd08b89aa70482f7cd02a6ccff66fea96299d51edb9b1eab8b12b6dd08b09306929f02e5b101d6b769e533871ced260a9b44001901d4011faf010100001ec302000aa726fb098601eca3e9c4bcc34ee1a396e9c149f2efdc8fcd46bba286b8a918d0fac9afef17beb68292e30ee3e392b6a93b000701d101f6cbdbbce3029ed0fb84ad01abfdb09c9b55f2f58bc128f9a3eeab17b6cebda90898a0e2ef07e7c4e9e302b8cdfead2f000701d101c8b29b03000501d101c2e6891cb5d1a71186cab10b000501d10187d4e102a9a79b67f7ad638d891effa71eab8b12ccb108b9ff0688cf02e8d51f000601d101c31ced260aa706001a01d101c201020000000aa926fd098601ecd1d7b9dacd4ef0c7e8c8ef4a819bc7bfa346c8f8c8d18718d5dec2bfe117c2fdc2f0ad0ee6d2a7f38737000701d401f7c68da6ad029f88cbeec301ac9ee0dbf55683cb86ef29819d8fe517bb94bc870899ec9ce107e986e9ad02b98ad4c32f000601d401bbece5f504000501d401cef7a71cbb93a91189f1ff0b000501d40188b9cf02a9e0f5688bc363a0a71f85a91eab8b12cfff08bbd10688cf02e99b1f000601d401cd1ced260aa906001901d4011eb1010100001dff02000aaf2783098601eddba199b4eb4f9eb5dde6f94aac9f89cea546f1fc8f9ba118e48aadefb717d0d485898b0eef9fe8a9a109ed8ed7fb9304fab5a2e38b02a0afbead8501ad82f29b8356b5ccf8f9299988f49317c8e6b8a1089ececab707edcce88b02bac0d78502b1fcc7f901bcda81837d84dd993ef3ab811ccbd9af1193e8e908defeb3048ae89902b196eb68c88563da811f97af1eab8b12dae908c0c70688cf02eaed01d3e769e533eb1ced260aaf0a8b09cf0983038101e701a5694d372321150f0b07050301131dfe010200001bfb020100001bd302040417020f2215110403020124010901010112051bcd020300001bab01ff00050601f9020100001a8d020109002f0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1231component_11Block66 (.cons rankEight1155Head1231component_11Block65 (.nil)))
      25 2142 0x209302000a9126e5098601ddc59cc7cf9149ecb497efdb45a4eaaea89f4288d2e3d7d3178ca3ba8db51682f0f6c7f10dede289a1d306a6a0f8c9bd04cfa0d8b5f1028ce0a898bf01a1a0988ed950c58785db26b2aaa88915fbc7ded307d6eeeeb507a997f4f102b3b2cabb02a58df6bf01b8b7f9bd75000501d401bda8bf1bf8fb9110e296d708aff8b503feffa702a4acbd6699bb61b9bf1ebd911eab8b12a4d708a7f9068c9d02e2d301d4e569e532d51ced260a913b001901d401209202000501d401eb02000a9526e9098601de9cd6e3a3954a89c7cbe18745c097b2d9db42a2dd8cecdf1795b2bbc8c9168bc9d9cef50df39ea3dedf06a8df9bf0f104d18a8bf4f5028dcab3fafb01a1dfebfcfd50e4eccf8726c1bea3ed16849dcfdf07d9f2edc907ac89eff502b4abf6e702a681d0fb01b980e0f174000501d401d5cafb1c83ff9510e8e5f308b39fc90480c98302a59ff166c1e761dffb1ec9951eab8b12abf308ab9d068ed102e3df01d5b969e532e91ced260a953b001a01d401ea01000501d401d702000a9726eb098601dec8b3f18d974a9891a5d9dd45cdedf4f2b942afe2a1b7a51799f9fca693168ff68b92b70df5fcb0fda506a9feadc4cb04d1fee5d4b7028dffb9ec9901a1ffd5f48f50f4dfb3dd26c988a1df1688c8c8a507dbb4ed9307adc2edb702b4e8ccfd02a6bbbe9901b9a594cb74000501d401e1dc991c89c19710ec8dc108b4f3930481adf102a5d9cb66d5fd61f3991ecf971eab8b12afc108acef068feb02e4a501d5e369e532f31ced260a973b001a01d401d6010200001fb102000a9b26ef098601df9fee8ce19b4ab5a4d9cb8945e99af9a3f542c9eccaccb117a388fde1a71698ceee99bb0dfbb8cbbab106acbcd0ebff04d3e89993bb028ee9c5ced501a2bfa9e2b35194c4fd8926d89c9dc316919eb9b107deb8eca707b0b4e8bb02b5e1f9a902a7af98d501b9edfbff779cf3853df9fed51c94c59b10f2dcdd08b89aa70482f7cd02a6ccff66fea96299d51edb9b1eab8b12b6dd08b09306929f02e5b101d6b769e533871ced260a9b01ba001901d1011fb002000603a501a726fb098601e1a69cdfdda74b8cdef59f8d46bba286b8a943988bc68bd517beb68292e316b2d997aec70e8bed9af1d530000701d401d9a4b3d0c70291a7e8f68901a3fea5ad9f55f2f58bc12785d890ef17b6cebda907e7c4e9e307b98ad9c702b8cdfead02aa8aa88901bbc8b29b39000501d401c2e6891cb5d1a71186cab108c28fe30487d4e102a9a79b67f7ad638d891effa71eab8b12ccb108b9ff0688cf02e8d52f000601d401c31ced260aa706001a01d401c3010100001eb302000aa926fd098601e1d1f9edc7a94b9ba8cf97e346c8f8c8d18743a590dad69b17c2fdc2f0ad16b785c8f2890e8ecba8909b3a000701d101da998db0890291dceee7a701a49e8fa4b15683cb86ef278da28ee117bb94bc8707e986e9ad07bac3d78902b98ad4c302aac495a701bbece5f539000501d101cef7a71cbb93a91189f1ff08c3e3ad0488b9cf02a9e0f5688bc363a0a71f85a91eab8b12cfff08bbd10688cf02e99b2f000601d101cd1ced260aa906001901d1011eb202000603a501af2783098601e2d5919785af4bc785dd81e546f1fc8f9ba143cca098b5ed17d0d485898b16c48addbccf0e96e5cfebed30000701d401dcf79acecf0292fc80bb8101a4fdcd89e756b5ccf8f927a48088b717c8e6b8a107edcce88b07beeecfcf02bac0d78502abf1dd8101bcda81837d84dd993ef3ab811ccbd9af1193e8e908c8de8b048ae89902ab8e8368c88563da811f97af1eab8b12dae908c0c70688cf02eaed01d3e769e533eb1ced260aaf79001901d4011dff02000503a501fd02000ad127a5098601e8bcc0828fd14dbeead6859b48dabaf4bfdf45a9f7f6a993189e93d1bff5178dfda7b8b10ec5a5b0f39334000701d101ecb790a6b1029a81e4bfff01a99ad5f39954c1e09b9b28a4e9e4c91786a5f0930887aee0f507d7b7a5b102c2c88ffb02b3c99dff01c1c4effd39000501d101c1cfff1da9bbd111cc8a9708e4eaf504989ae702b2e2fd6b9efb66a0ff1ffdd11eab8b13989708dcb90688cf02f4932f000603a501951ced260ad106001a01d101fc01000603a501d727ab098601e9bfd7abcdd74deac7e3ef9d4983bebb89f945d187b488e518abea93d8d3179b82bc82f70ecdbfd8cee530000701d401ef959dc4f7029ba0f693d901a9fa93d8cf54f1b8c99d28bbc7de9f1793a6d9e5088bf4dfd307dbe29df702c3fe92bd02b4f6e5d901c2b28b8b7d84dd9940e683d91dba81d711d6818108e9e5d3049ac9b102b4908b6bdbbd66dad9208fd71eab8b13a3810cb2eb06b6ab02f5e501e0a36ef935b31ea1260ad779001a01d401d3010100001bad02000add27b1098601eac2eed58bdd4e96a4f1d99f49acc281d49345f896f1e8b718b9c0d5f1b117a887d0cdbd0ed5da80aab73a000701d101f1f3aae3bd029cc087e7b301aad9d1be8555a190f79f28d2a5d7f517a0a7c3b70890badeb107e08d96bd02c5b494ff02b6a4adb301c39fa69939000501d1018ab7b31dcac7dd11dff7eb08eee0b1049cf7fb02b5bd996c97ff6794b320a1dd1eab8b13adeb26000701d101f7b702000601d101d11ea1260add06001901d1011bac01020000000ae527b9098601ebf1e38cb3e54ed0cbd9bbf749e39c8ab78b46acabc492cf18cbded8e7d917b9b996dbc50ee0d2b5a4cf09b2c0bca3b704f5c691e1c5029e949facab01abd8f99acd55e0dc89f728f0cdcfbd17b1d3a5cf0896c2dcd907e5f18cc502c7a6edd702b88be2ab01c4b0f5817d84dd9941bafcab1de0cfe511ed96a308f5aed904a08bb302b7a4816ce8d767e1ab20b9e51eab8b13bca30cb2eb0688cf02f9cf01d3e76ef935f91ea1260ae50a8b09cf0983038101e701a5694d372321150f0b07050301131af9010100001a8d020101db002f0101000100
      (by decide) ⟨646, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1231component_11Block68 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1231component_11Block67 (.cons rankEight1155Head1231component_11Block50 (.cons (rankEight1155Head1231component_11Block32 hcut03 hcut04) (.cons rankEight1155Head1231component_11Block31 (.cons rankEight1155Head1231component_11Block26 (.cons rankEight1155Head1231component_11Block21 (.nil)))))))))
      23 1457 0x1000601d80117b0facf948d06000601d2010a82d98fd1e106000c01cc0103abc8aff0cb06000601c6010280c58390ad06000601c00174cdf5e4c305000501bb0136b5b6fbdb05006501b601270a9703001a03b701ed010fbb024692efedbca70a9726f509860e83e395f2bb06b0a1b8bfd504d6cbdcd0e902908b92eac701a3a0a4f39155c1d6b08f26efa7a1c117a997c7a707e387ed8d07a5d0aea906f3b2bacb02b79ae4e302a6bbbe9901badcefd554f0849b3e9efac71ca5ac8910fce79f08b4f3930485aaef02a5d9cb67bbe361f3991ecf971ec99512afc108acef068feb02e4a501d5e369e532f31ced210a97019c001a03b701b60103000004011c13051602741210080505020a0a0216000706e0010a48046e082808040a0404050c0d000b06ce011ec9020004000601d30117ba92d5d7f906000601cd010a86d192b7fd06000c01c70103acf0b0e7ff06000601c1010281a9ea8b9906000601bb0174fbdee29705006a01b6012601001b01b6011ec8010fb50246aeb88187eb0a9b26f909860e89a4e6ceaf06b2e297afa104d8b6f7c4e50290f687e58b01a3e0b7efed55e3a3aeb326fecaa0dd17b2acc6eb07e68eecf907a8bf9ca506f68dc9ff02b89589b702a7af98d501bba69fa15591b18f3eb7b58b1cb0bb851183bd8308b89aa70486f69302a6ccff67e4b76299d51edb9b1ec99512b6dd08b09306929f02e5b101d6b769e533871ced210a9b019d001901dd010fa40200050a85010601e20117d5dae9a3bd06000601dc010a92b99aead106000c01d60103b0e8b3ce9b06000601d0010283d89efbdd06000601ca01768599db9305000501c501378afaf7ab05001901c0010506d6010a01bb010506d6014201b601290aa703001a03c001e1010ef302478190bbeab70aa7278509860e99e9d8e28b06baa4b3fe8504ddf8c8a0d90293b6e6d4d701a5a0f0e68156c88aa99f27acb39eb117cdebc5b707efa3ecbd07b18be69906fe9ef89b02bb83f7b302aa8aa88901bd82ae855c0005028a0180e4d71cd1e7f91197beaf08c28fe3048bd7ff02a9a79b68deb3638d891effa71ec99512ccb108b9ff068ed102e8d52f0006028a01c31ced210aa706001a03c001f0010300001405300b0b0a0b010319020a010704011016000518011403030802140413030230091b0e0e0404011213000b06c7011dd1020004000601d80117daa6ecc5b306000601d2010a94b59c9ddf06000c01cc0103b1bcb489f506000601c60102848ad2b99306000601c001769c8e99fd05000501bb013795d3b6e505006501b601270aa903001a03b201d0010eed02478ef4c5d0990aa9278709860e9ccac1908506bbc4e3b5eb04deee95dad70293eca191f901a5c0faa4af56d8f0e8b127b484ddff17d2b6859907f0e7acb307b2c39d9706ffccbff502bbc189dd02aac495a701bda785eb5c000503b2018d81f91cd7afb7119ae9a108c3e3ad048cbdd102a9e0f568f2dd63a0a71f85a91ec99512cfff08bbd1068ed102e99b2f000601fc01cd1ced210aa906001a03b201e8010400001da1020009000601fe0117e88af6ab9506000601f8010a9aa9a0b78906000c01f20103b3b8b5bd8306000601ec010285a1ecf1b506000601e60176e0ebd6bb05000501e10137b5dcf59305001901dc0106f284f2f105000a01d70102a681d0fb05000501d20101b3f7b7e701b0b496fd0187eac0a70180c383a57e80d9c756b891d351e4eae920003901b6012f01001b01b6011da0010ed10247b8a0e381bf0aaf278d09860ea4ecfa99f306bfa5f1dd9d04e1cefe88d102958cd0c9df01a6a196dfb9578ba4a5e727caf99ce917e095c4bf07f5b1ec9507b6e9c2910783d5978302bcf8c0db02abf1dd8101be958d9d7e80d9c73fb1d9df1ce885f111a4e9f708c8de8b048eeec702ab8e8369afdb63da811f97af1ec99512dae908c0c7068ed102eaed01d5b969e533eb1ced210aaf0a9509cf0983038101e701a5694d372321150f0b07050301130ed0010401ba00270101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1231component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1283,1,false⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1289,1,false⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1231,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1231component_11Block68 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H3_R2_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1283,1,false)] 1285 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1289,1,false)] 1291 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false),(1307,1,false)] 1309 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1309 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1231,1,false)] 1281 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1231component_11_closed hcut01 hcut02 hcut03 hcut04)
