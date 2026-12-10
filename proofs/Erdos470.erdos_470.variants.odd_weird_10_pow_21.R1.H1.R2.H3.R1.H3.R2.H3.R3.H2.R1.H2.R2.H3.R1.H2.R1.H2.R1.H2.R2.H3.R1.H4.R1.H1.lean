import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1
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
  private theorem rankEight1155Head1283component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1453,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2009 0x10700810ed702000cff2ba9098614ebe984d4af09bcd2d3c9a106f9a381c6e503949bc6c38b01f2c3ddc1ed7f85809cb339dfaed2dd22d2e8e4eb0bc6a2f6f90ab2e5a3f909978bbbf703bbccb6d30387d993fd028a94a0e578fdc98b5d000501d80182f2b303000901d8018b90f103000601d801bdd3759dfd2789ff2292ad17b9990e000701d801c6dd02000501d80140fb2287210cff07001a01d801d6010200000b0401181818100719090d01010c090215000607a30107160e0f184205090a0105010c0d000a10a6010d832bad098609bfc7fff09d06fbb4e6a7d1039597fffadf01f38eb396b97fac8ecee739f192a3e922ddbe95bf0bc9ea87950ab5ff80950999f5a09b03bcd580870388d1e089028ae699d179a2e8df4f000501c7018ecce703000901c7018cd9ad03000501c70193eb8775c2892796832292ad17c0b50f000701c701c7e902000601c7018f2287200d8306001a01c701d1010100000c0501182b1d181301020101160101011016000805cd01cf02000d852baf098609c182d683db06fcbdd8d8870395d69cd6c901f3b3de80df7fbfd5e88139fa848caf22e2e8ede90bcbcdcfa30ab7cbeea3099baa92ad03bd99a4e103898e868f028b8f968779b5b8c944b9989b2694ba8112d5b59309e3cccd058dbdcb02d5ac95019481e175d48f279c852292ad17c4837a000701aa01c8af02000501aa0141992287200d8507001a01aa01ce01000605c5019d2bc7098609d2c2dfedc30789a8b59d8f039bc0f5a4c101f6f3dffca70181aaac96b93ae4d9f2f723a2e991e10be0f8b0cb0acae697cb37000601ad01c3ccdd9904000601ad01c1c5ba9d04000901ad01d0fe8d03000901ad01c2b6cb019692990184c9d75ab98927e49d17efab14000701ad01cef702000601ad019122871f0d9d06001a01ad01b101000506e301ad02000da12bcb098609d5b88c94bf078bba99fdfb039cbdaedc9501f7beb5d0f30181d1bac8ed3af6bdc48323adbec2b50be4bfc0e70acdfff3e73b000601ad01c4d5a6cd04000701ad01a6d4cf03000901ad01d8b7d103000901ad01c3bee70196bfcd0184f1e35ab98927f0a117f6c714000801ad018301000601ad01a522871f0da106001a01ad01ac010200000eab02000da32bcd098609d6f2e2a7fd078cc38caeb1039cfbcbb7ff01f7e3e0bb990181e581e2873affafacc923b2e99adf0be6a388f50acfcce1f541000601c101c599cba704000601c101abc0c0ad04000901c101dc94b303000901c101c482f50196d6a7018585e95ab98927f6a317fa9514000701c101d0c902000601c101af22871f0da306001a01c101aa01020000120507120618141304130a13020f0a0101011218000705ba010e9f02000dad2bd709860791efc8a0bf039fb2db839101f99eb6ced70182c6e5e0893babe8b7a723cdbed4b10bef94f1bb0ad7cd88bb36000601a401c7ef82e904000601a401acc1db8304000801a40118eee49d04000901a401c6d7bb0197c7e90185ea875ab9892894ad188c9b14000701a401d3a702000501a40142e122871e0dad07001a01a4019e01020000000db92be309860798a4f6c38303a2a887aa8d01fafeb7ccbb0183bc90f7a53be193aacb23edbee6ad0bf9eaa28f0ae19a9d8f38000701a40188df8503000701a401dce1b703000901a4018590e903000901a401c9f08f0198d0850186e2ab5ab98928b8b918a1ef14000701a401d6cb02000601a4019d22871e0db906001a01a40191010006049301bb2be509860799ade8f3b903a2e6a485f701fba3e2b6e10183cfd890bf3bea85939123f2e9bed70bfbcdea9d0ae2e78b9d31000601a101cbcd83df04000601a101adf6cd9504000901a10188edcb03000901a101cab49d0198e6df0186f6b15ab98928bebb18a5bd14000701a101d79102000601a101a722871e0dbb06001a01a1018f010100000e8502000dc52bef098603a59db3d18901fcdeb8ca9f0184b1bc8ec13c96be9def248dbef8a90c84bfd2e30aeae7b1e335000601ce01cea2bba104000601ce01aef7e7eb04000901ce019bbdb503000901ce01cd88e30199d8a10187dacf5ab98928dcc518b7c314000701ce01d9ef02000501ce0143d922871d0dc507001901ce010e84010200002f190b010c0c1f0518090a0a020e03011000000017061318082401020117200f02010e29000703d901010700810000000dcd2bf7098603a796a6c0b101fdf3e3f3b70184ffd8f3a93cba85c08724a2e9d9d10c8bcdf39b0af19aea9b330006019801d0b3ce89040006019801afdf96e3040009019801aab0bd030009019801cf999b019ab3890188aae75ab98928f4cd18c5fb140007019801dc870200060198018122871d0dcd06001a019801fb010006019801d32bfd098601fee3e4b2a90185baaebef73cd4daf9d924b2e9e2cf0c90f8cbc50af681b4c5250006019801d280bc97040007019801acd9fd5dab89df070005019801b5c6e30daadce9070005019801d0e5c5019af7970188e6f95ab9892986d318d0e5140007019801ddd90200060198019f22871c0dd306001a019801f50100050198010dd92c83098601ffd3e4f19b0185f5848ac53cefb0b3ab24c2e9ebcd0c96a3a3ef0afae7feef0882d9eb9503d3cdaaa502d69df98701b0fa9d975dc2d5a130f1ff8119c0dd890dae8c97069cbcb103d2b1ef019bbba50189a38b5ab9892998d918dbcf0cf5ef06ea8903dfab01eeb17cef44bd22871c0dd90bad0a830983038101e701a5694d372321150f0b07050301130def01010195002f0101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1453,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block0 (.nil))
      30 2550 0xc972ac1098620c8a6ddb4a113c4fdd1d2c708f0e7d3d48906c1d4c5f0ed02faf7f19c8301e3aeaaaab5778c89fdeb36919096a520bdbcf3e30ae9e9d1a109dfc8c6a108cdcd8ccf039fedc28b02ef99d9c501f9c1daed58000601eb01b8abc125e786811483dda90abef3f705b3a5b702ee9fcf018aa18b71e48724d1972292ad15fdc109feef0683e703aaa530000501eb013cf31e89220c9707001a01eb01ef010100006b0b02080323022b051602180d0202020204120000000103100d0e0a2b052d02070c010101010102122e000b01e3019f2ac9098620ddd8ccfcd913d1e8ae97cf08f6d2aca28106c5f88fb2c502fcf0e48bab01e4c3d5d3cd77daa6e2d336b4d7b8bd20d2e7d58b0af0f7f1d909e5fbfed908d3a0d59703a1fed4f302f18af1dd01fae5ccc556000501e30149e8c9f925fff0b91490f1a10ac5e5ff05b6ebbf02f09097018afbf371e48724e99f2292ad168bf90a85b70683e703acbd01d2bf6ea13d9b1e89220c9f3d001a01e301e101000504d401040509010e3f0435050e01020c000512010b040c021039152e0213030201030e0f000a12c9010ca32acd098620e8b1c4e0f513d89ddcba9308f9c7d8c8fd06c889f493b102fded9dc2ff01e58eaba8997881b5958736c6bb89c920ddbd85df0af4bf81f509e995daf508d68ab9bb03a3879ea702f283bde901fbb7c5b157000601ba0180d995268ca5d51497bb9d0ac99f8305b8cec302f188bb018ba9a771e48724f5a32292ad16939527000701ba01adc902000601ba01af1e89220ca306001a01ba01db010103000601ba010fcf02000cab2ad5098613e588b8ff9b08ffb2b196f506ccadbdd58902ffe690b2a701e6a3d6d1b178cfd1f9ef36ea82abe120f2e7e7870afbcda2ad09efc993ad08dbde828303a598b18f02f3f4d68101fcdbb78955000601b701b0f7cd26a5908d14a4cf950ad0918b05bc94cb02f2f983018c848f71e487258dab2292ad16a1cd27000701b701afe102000601b701d71e89210cab06001a01b701ce0100080ce101000caf2ad9098613ebbde7a1df0982a7ddbdf106cebfa2b5f50380e2c9e9fb01e6eeaca5fd78f6e0aca336fbe5fced20fdbd97db0aff94b2c909f2e2efc908dec7e6a703a6a0fac302f4eda28d01fdadaff552000501b6014ac986e926b1c5a914ab99910ad3ca8f05bdf7cf02f3f1a7018cb1c371e4872599af2292ad16a8e928000701b601b0ed02000501b6013deb1e89210caf07001a01b601c7010005049f01b302000cbd2ae709861481f8c99acd098cc2b8c6a306d5fdc388ef03849692ece101e8f3d88e8779ffd2dcd937ba82d8d721a2e882810b8bcdabab09fdfcf2ab08e8ba85a503a9fefbb902f893acb701ffcc96ef54000601b6019dbc8b26dcffcb14c29c830adfd1dd05c4929d02f796a5018dd0b971e48725c3bd2292ad16c28b27000701b601b4d702000601b601b11e89210cbd06001a01b601b2010005049f01ad02000cc12aeb09861488adf7bd91098fb7e4ed9f06d88fa7e9db038592cca4b501e9beade2d37aa6e18f8d37cbe6a9e321adbdb2d50b8f94bbc70a8196cec708eba3e9c903ab87c4ed02f98bf8c302809e8fdb54000601b301b5cba726e9b4e714c8e5ff0ae38ae105c5f5a102f88ec9018dfded71e48725cfc12292ad16c9a727000701b301b5e302000601b301c51e89210cc106001a01b301ac010006049f01c72af109861491fdfcf0f70993e7e7a7d906dba9fefafd0386cda2b7f301eaaeaea1c57ae1b6dadb37e6bbe3b521bdbdbbd30b94bf93f10a85fd98f108efc2bfff03acd4b2fb02fac0ead502819984fd50000601b601d9e29126fc84d114d2d4f90ae8a0a705c8c9e702f9c2ff018ec1fb71e48725e1c72292ad16d49127000801b601b501000601b601e31e89210cc706001a01b601a3010005049f01a102000cc92af30986149598d482990995a2bdbb9706dcb2f1abb303878bbf93dd01ead3d98beb7af4fdf3f537efadcbfb21c2e893fd0b96a2dbff0a87ca86ff08f0f7b29103ad98d7d502fafd90db0281c281b354000601b601e5e9df27829f9f14d5f9f70ae9fce905c9bba902f9ff91018ed8d571e48725e7c92292ad16d7df27000701b601b7fb02000501b6013eed1e89210cc907001a01b601a0010005049f019b02000ccd2af70986149bce82a4dd099897e9e29306dec4d68c9f038887f8cbb101eb9eaee0b77b9c8ca6a93881919d8721cdbdc4d10b99e9ec9b0a8ae3e39b08f3e196b503aea1a18902fbf5dce7028293fa9f54000501b3014bfdf8fb278ed4bb14dcc3f30aedb5ed05cb9ead14000601b301868971e48725f3cd2292ad16defb0e000701b301b98702000601b301811e89210ccd06001a01b3019a010005078d010cd32afd098614a59e87d8c3099cc7ec9ccd06e1dfad9dc10389c2cedeef01ec8eaf9fa97bd6e1f1f7389be6d6d921ddbdcdcf0b9f94c4c50a8fcaadc508f7ffeceb03afee8f9702fdaacef902838eefc151000601b601a28fe527a1a4a514e6b2ed0af2cbb305cdf2f313000601b601ca977290f92685d32292ad16e9e50e000701b601bad902000601b6019f1e89210cd306001a01b60191010100000f8f02000cd52aff098614a8b8dee9e5099e82c2b08b06e2e89fcdf7038a80ebbad901ecb3da89cf7beaa98b9138a4d8bf9f21e2e8a5f90ba0f88cd30a91979bd308f9b4defd03b0b2b3f102fde6f4ff0283b7ebf75a000601b601ae97b327a7bef314e9d7eb0af4a7f505cee4b513000501b6018fe0f172a2ff268bd52292ad16edb30f000701b601bb9f02000601b601a91e89210cd506001a01b6018e010200000f8702000cdb2b85098614b288e49dcb09a2b2c4eac506e682f6df99038bbbc1ce9701eda3dac8c17ca4fed6df38bfadf8f121f2e8aef70ba6a2e4fd0a95fde5fd08fdd3b5b303b1ffa1ff02ff9be7910284b2e1990192d5fd834cd2ae9d27ba8edd14f3c6e50af9bdbb05d1b8fb73000501b90190a4ff72d991269ddb2292ad16f89d0f000701b901bcf102000601b901c71e89210cdb06001901b9010f8601020000010700810ef902000ce52b8f098614c28e97f3f509a9d7f3cbfb06ebafb2d1a7038df2d199a901eedeb0dbff7d86e2d4e138ebe783cf228dbde8c90baf94cdc30a9dfe8cc30984dbf08d03b4d4d9c10381c9a5af0285ffcfa7778bbba963000501b501b6e6e103000901b50180f9eb03000501b5019196c173b3af26bbe52292ad178aa30f000701b501bfcf02000501b5013ff92287210ce507001a01b501f8010200000edf02000cf92ba3098614e298ffa0c909b8a2d18ee706f688aab5c30392e0f0afcd01f1d3dd82fb7ecaaad0e539c4d9998b22c2e8dbed0bc0f89ecf0aadfed9cf0992ece5c103b9ffc8c50386a4a1eb028999abc378c5d9cd44b9989b25f1aae512d5b59309e3cccd0588e49702d5ac950192f9c574e7eb26f7f92292ad17aeaf0cf5ef06ea8903c58b01eeb17cef40dd2287210cf90bad0a830983038101e701a5694d372321150f0b07050301130ede010201b800390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1453,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 243 0xf9d02000506019301000506010501b0010f890200052101fb0206040101010606142817310c0302070110050ef91600052301df0100055401d90216011b15030a2102031e0b05011502011200056001d70100053101d3020c09030e07460203240f090504040e050200000ed1020103010e1428040d1f2405040101010110050ecf2c00052f01b30100050601af0100050601ad0100052301a1020f020501490b0a010119110601041003010112050e9f020300000e931e0005060191020100000e870700052001fd020804010101181107175d1005010618250b0112050200000df7020100000df102012300430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1453,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block2 (.nil))
      36 221 0x10f50200050601ed0100051f01e10231061e7105020f21020a060303010e0510df1400052d01c90100050601b10100052701a302090303020302010118150311076c0203061929040202160510a102030000108d0201000010832800050601fb0100050601f10100055501e3027001060d241008182d030c0102020701101300051e01dd0215020f0a1812060b080201021404150201030c02070116050200000fd10204030101010e0a1718015c1c2d1c0e050fcf020300000fc93800050601b50100050601ad0100050601a5020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block1 (.nil))
      28 2427 0x11b702000bb329dd09861ebcf7aaeae512a4c7ccf3a308a7f28085ed068c97eefbe102e2d0d5accf01d4e3cce7c96fbaa291d732d4d5aaf91eb2e6b3af0a90f7bbe5098fc5c4e50886f8c1cb03859796f702d7d2eb9901e9c18de16a91facf44ddaf8523b0d3c512dfa48d09e8e2930586f9d302d6e0cb0181b1f766ed9922a4b32292ad14c98509aceb0683e7038ef90190000501d10138ff1e89220bb307001a01d101b601020000040202012d030e1d0203162b04040e14000708ed01119b02000bbf29e909861edd829297b912b7e7d7daef08b0d284fae10692cd9d9ea502e5c681d3cb01d6c3cde5ad70afcda8f3338a809e9d1ed2e6c5ab0a9bccecb9099992d9b9088fb5eeb70388b0f39302dabccfbd01ebb6f8a56b81d9cb45a5dcd923d5f39912f3828109f38d9f058ca2df02d9c9b70182ba9367d9bd22c8bf2292ad14ded909b6d70683e703929d0190000601bb01bb1e89220bbf06001a01bb019a01000501bb018502000bc929f309861ef7e0bdd1ff12c7ed8bb19908b7f7b3dc970697f9d990b302e7fd919edd01d7fea3f8eb7191b1a6f533b6b9a8fb1eedbbfefd0aa4bed4ff09a192ffff0896bea991038b86aad502dcea8ddb01ed83e6b36bdee8dd45e282df23f4f89f1383baf709fbdbe90590daa972000601bb01abd568b3db22e6c92292ad14f0df09bef10683e70394fb17000601bb01ed1e89220bc906001a01bb018401020000118102000bcb29f509861efd8cf9c48d12cb87e2c2bb08b9b289efd5069982cbc0e902e8bbadfac701d8a3cee39171a4f8c08f33bfab91c11ef2e6d7a70aa6a29d8d09a2dfee8d0897f39ba3038bcacfaf02dda6b3e101edace2e96bf1b8c745ee8aad23fb92ed1386dff509fdb8ab0591cbeb78000601b801c2af68c5e122eccb2292ad14f4ad09c0c30683e70395c117000501b80139f71e89220bcb07001901b801118002000607b401cf29f909861f87e5f1a8a912d1bd90e4ff08bca7b696d1069b94b0a1d502e9b7e7b29b01d8eea4b7dd71cc86f2c333d18ee2cd1efdbc87fb0aa9e9ada909a5f9caa9089adcffc7038cd398e302de9effed01edfedbd56c96d89b468699c92487c889138da9f10a80f1af0593aeef6e000501b80183efe368e9ed22f8cf2292ad14fbc909c3e70683e70396cd18000601b8018b1e89220bcf06001a01b801f701000601b801d129fb09861f8d92ad9ab712d4d7e7f6a108bde28caa8f069c9da2d28b02e9f6848e8501d993cfa28371dfce8bdd33da80cb931f82e6e0a50aabccf5b709a7c6b8b7089c91f1d9038d97bdbd02dedba5f301eea7d88b6ca9a8854692a197248de2d71390ceef0a82cdf10594a0b16e000601b80186bd68fbf322fed12292ad14ff9709c5b90683e703979317000601b801951e89220bd106001a01b801f30100050bfb010bd529ff09861f97eba4fed312db8d9698e508c0d7b8d18b069eaf87b2f702eaf2bdc5d901d9dea4f6cf7286dcbe9133ebe49c9f1f8dbc90f90aaf9485d309aae094d3089efbd5fd038ea086f102dfd3f1ff01eef9d0f76ccec7d946aab0b3249a97f3139798eb0a8686f5059683b56f000601d001b3f1699fff238ad52292ad1586b309c8dd0683e703989f17000601d001a91e89220bd506001a01d001eb01010000110301163106090f2010180111000904c501df02000bdb2a8509861fa7f0d8d4fd12e4dd9bcccb08c587bb8bc506a1c9dec49902ecad93d99701dacea5b5c172c1b289df3486b9d5f11f9dbc99f70ab4beddfd09afc6defd08a39aacb3038fecf4ff02e188e49101eff4c6995a000501bc0146cec79d24ace7dd13a187e50a8b9cbb0598d7fb14000501bc0184f7ff69d691239cdb2292ad15919d09cdd30683e70399f118000501bc013ac71e89220bdb07001a01bc01de0102000010c702000be72a9109861fc7fbc081d112f7fda6b49708cde7c080b906a7ff8ce6dd02efa2c0809301dcaea6b3a573b6dda0fb34bbe4c9951fbdbcabf30abf948ed109b993f3d108abd7d99f039386d19b02e3f2c8b501f1eab0dd60000601b90196f4f124d287b113b4e5d90a95c7c7059e818702d5ac950186809b6ac2b523c0e72292ad15a6f109d7bf0683e7039d9530000601b901831e89220be706001a01b901c60100050389010bf32a9d09861fe886a7aea5138b9db19be308d6c7c4f5ad06aeb4bb89a102f297eca78f01de8ea7b18974ac88b89734f18fbcb91fddbcbdef0ac9e9bfa509c2e188a508b495868b0396a0adb702e6dcacd901f3e09ba157000501d00147dfa2c524f7a78513c8c3cd0a9ff2d305a3aa9302e5e58b018788b771e48723e4f32292ad15bcc509e1ab0683e703a0b931000601d001bf1e89220bf306001a01d001af010100002f061808070404051f0d15040c12000705ef0110a102000bfb2aa509861ffdb896f6dd1398888de0eb08dcb29dc3a506b2d884caf902f490df96b701dfa3d2daa174faa59cff3594d6ded11ff2e79f970ad0f7dfdd09c994c0dd08b9e8ced30398b1c09f02e8cdc4f101f5848cf95b000601b9018fc0fd259091bd13d5d7c50aa6e4db05a6f09b02e7d5d30187e39f71e48723fcfb2292ad15cafd09e7f30683e703a2d130000501b9013be71e89220bfb07001a01b901a001000602f501872ab10986209dc2fea3b113aba898c8b708e592a2b89906b98db2edbd02f7868bbdb301e183d3d88575efd0b49b35ca81d1f52092e7b1930adbcd90b109d2e1d5b108c2a5fbbf039bcb9cbb02ebb7a99501f6f9f7bd56000601bc01d7eed125b5b19113e9b5b90ab18fe705ac99a702eabebf0188ebbb71e48724a1872292ad15e0d109f1df0683e703a5f530000601bc01a31e89220c8706001a01bc018b01010000108102000c8d2ab7098620adc8b1f9db13b4f89dfc9d08e9c2a4f2d306bca889fedf02f8c0e1d0f101e1f3d496f776aaa5ffe935e4d78bc720a2e7ba910ae0f7e8db09d7c89fdb08c6c4d1f5039d988ac902ecec9ba701f7f4ecdf60000501b90148fc85bb25c880fb13f3a4b30ab6a5ad05aeeded02ebf2f50189afc971e48724b38d2292ad15ebbb09f6d50683e703a7c731000601b901c11e89220c8d06001901b901108001020000000c912abb098620b8a1a9ddf713bbadcc9ee108ecb7d199cf06beb9eedfcb02f9bd9b88c501e2bea9ebc376d1b4b29d35f6badcd320adbceae50ae4bef8f709dae1fbf708c9aeb699039ea0d3fd02ede4e7b301f8c6e5cb0192d5fd83499494d725d4b69713f9eeaf0ab9deb105b0d0f102eceb990189dcfd71e48724bf912292ad15f2d709f9f90683e703a8d301d2bf6ea13cd51e89220c910bad0a830983038101e701a5694d372321150f0b07050301130ff9010101bd00350101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1453,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 239 0xf9d02000506019501000506010501ae010f890200052301fb021f0f0a181815011a0d0d0b060e000501010112050ef90500052101e10100055201d902130234010a0e0b06072a06100502010110050ed71600053101d30208020c041810191f130518090b02010212000570010ed1020d02010c0c2f0111050131020f080e050ecf1500052d01b30100050601af0100050601ad0100052101a10212071405230d2c041107050b0302030110050e9f020300000e931c0005060191020100000e870700051e01fd021702191f050c041301181b060707010110050200000df7020100000df102012100430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1453,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block5 (.nil))
      36 217 0x10f70200050601ef0100051f01e1021c16170b1b0a02012e0b010707010e0510df1400052301c90100050601b30100051d01a3021d18310f080201062f0907040c0510a102030000108d0201000010831e00050601fd0100050601f10100056101e502110106018d0102161c0705030601010e1200051401dd020b0b0c0a202f010c210c0f010c050200000fd102080703351a170110080b0a030e0b0e050fcf2800051701cb020c31180f05020109280b0d010c050fc9020300000fb51800050601af0100050601a5020100000fa302010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1451,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2582 0xf9302000cd52afd098614a4eec9ddb3099cb2a1c1dd06e1cfc39f910389bbb5eb9f01ec8a86d9f97bd4c0bba7389ae38fa921dceed5ff0b9efa9cd50a8fb2d5d508f9b4defd03afe69cc702fde6f4ff02838a919155000601b701ae97b327a0c8b514e9d7eb0af4a7f505cde5e313000501b7018fc7c772a2ff268bd5228cab16edb30f000701b701bb9f02000601b701a91e89210cd506001a01b701920100080fb401000cdb2b83098614aebcf6889d09a0e1c1a6d306e4e9d282df038af5eb8cf101ecf9f3baf77c8f8bdbe938b5b3efc721ecebf6910ba4a3fcdb0a9498b3db08fdd3b5b303b1b2e6c902ff9be791028484f0df0192bc91a54cd2ae9d27b394fb14f3c6e50af9bdbb05d0b9ed6b000601b5018bc972d991269ddb228cab16f89d0e000701b501bcf102000601b501c71e89210cdb06001901b5010f890200050baf01fd02000ce52b8d098614bebfbffaa309a885cbceed06ea9595a8e1038dacc3efcf01eeb4a8dcc97cf0debcd738e1e58ff92287bcd6af0bad949ce50a9c97a5e50984dbf08d03b487e1f70381c9a5af0285d1bae176f6bdcf58000501e201b09ad703000901e20180f9eb03000501e20190fcf773b3af26bbe5228cab178aa30f000701e201bfcf02000501e2013ff92281210ce507001a01e201fc010200001b0404013014040f030104210d1504010101120000001304250404090422010202182a030202102c000a12c8010cf92ba1098614dec4d3deaf09b6cde09fa106f4ec9bf4e5039299f5b58b01f1a9939fed7eb483feb339bac7d0dd22bcde96eb0bbef4dcf90aac9589f90992ece5c103b9b1d8d30386a4a1eb0288eacee578b0bb8b55000501b201ead4b303000901b20188e49703000501b20192dfd374e7eb26f7f9228cab17aeaf0f000701b201c58b02000601b201dd2281210cf906001a01b201e10100050db5010cff2ba7098614e89380899909bafd80849706f886aad8b30393d4aad6dd01f2998080eb7eeecf9ef539d598b0fb22ccdbb6fd0bc49ebcff0ab0fae7ff09978bbbf703bafea2d50387d993fd0289e5aeb378e8a0dd44ad90cd25fc98f55d000901b3018b90f103000601b301a3d5759dfd2789ff228cab17b9990e000701b301c6dd02000501b30140fb2281210cff07001a01b301d9010103000709b401d502000d832bab098609bdf1eac7bb06fa97df9ae70394d0ce97e901f2e3c8c1bf7f95d6dfa139e6f8f18f22d7aef7890bc7e4fd830ab493fc830999f5a09b03bc86d4810388d1e089028ab798e7798db9e952000501af0187f1a103000901af018cd9ad03000601af01d18175c289279683228cab17c0b50e000701af01c7e902000601af018f2281200d8306001a01af01d401000501af01d302000d852bad098609bfac9fe98d06fba0b9bc8103958edff8af01f388ece1e97fa99abfb739efe9919922dcd8d78f0bc9c89d850ab5e0c685099baa92ad03bccaecd703898e868f028ae08e8179a086af44ad90cd268dddb712d2909509e1f08b058dbdcb02d4f0830193e7d775d48f279c85228cab17c4837a000701ad01c8af02000501ad0141992281200d8507001a01ad01d201000501ad01b502000d9d2bc5098609d0e99efce5078888f4cab9039af8b4fef701f6c89fe5e1018193c7c1bf3adaac9291239ccdd7d70bdeef9d9d0ac8f7be9d3b000601ad01c2fd94df04000601ad01c1a3adbb04000901ad01ccd2cb03000901ad01c1e79d0195f7df0184c9d75ab98927e49d17efab14000701ad01cef702000601ad019122811f0d9d06001a01ad01b401000503fe01b102000da12bc9098609d3de89c089078a9aa98ced039bf4d8c08301f792e8a6b50181bacf81eb3aec8cd2a523a7a197e30be2b5dda10acc90d2a13b000701aa0185c68b03000701aa01a6d4cf03000901aa01d48ae703000901aa01c2efa10196a58b0184f1e35ab98927f0a117f6c714000801aa018301000601aa01a522811f0da106001a01aa01b001000605a301a32bcb098609d598bee1db078ba383ae87039cb2eaa0c901f7b88cc6df0181ce92e2813af4fcf2af23accaf7e90be498fda30acddd9ca337000601a701c4c9dee104000601a701abc0c0ad04000901a701d7e6f503000901a701c3b3a30196bbe1018585e95ab98927f6a317fa9514000701a701d0c902000601a701af22811f0da306001a01a701ad010100000ea302000dad2bd509860790cec6d489039ee9c383a701f8f2c1e8b10182afe5c2ef3ba1ae92e123c79bd8870bed899dad0ad5dc8ead3b000601a701c79eda8f04000601a701acc1db8304000801a70118eab3bb04000901a701c687ad0197ad8f0185ea875ab9892894ad188c9b14000701a701d3a702000501a70142e122811e0dad07001a01a701a2010200000e9502000db92be10986079782e49ba503a1deadc6cb01fad29baaad0183a4fc83f33bd6cfd39d23e79698ab0bf7dcddb90adfa7cab93b000701ab01b7ee9303000701ab01dce1b703000901ab0180dc8f03000a01ab019fb90198b5930186e2ab5ab98928b8b918a1ef13000701ab01d6cb02000601ab019d22811e0db906001a01ab019401020000010700810e9302000dbb2be3098607988bbebcbf03a29cbfa79101faf7bfcad70183b8bfe4893bdfbff3a723ecbff8b10bf9bffdbb0ae0f494bb3f000601a401cafc86e904000601a401adf6cd9504000901a40184b89d03000901a401c9e3bb0198cbe90186f6b15ab98928bebb18a5bd14000701a401d79102000601a401a722811e0dbb06001a01a4019201000504fe010dc52bed0986079db781e2c103a4d39889ef01fcb1f4eca901849a92c4f73c8bf193d9248790d8cf0c82b09dc50ae8f386c5320006019e01cdd18297040006019e01aef7e7eb040009019e019784e3030009019e01ccb7c50199bd970187dacf5ab98928dcc518b7c3140007019e01d9ef020005019e0143d922811e0dc5070019019e010e8701010000000dcd2bf5098603a6cbdf8c8701fdc785edd10184e8a1c5cf3cafb29481249cb7d8e70c89bd9dcd0aefa5aecd33000601a101cfe1e4ef04000601a101afdf96e304000901a101a5f59b03000901a101cec7cd019a97ef0188aae75ab98928f4cd18c5fb14000701a101dc8702000601a1018122811d0dcd06001a01a101ff010100000df902000dd32bfb098603a88694add901feb6f2cecf0185a2ece6913cca82f49f24acb4f8f90c8ee6fdd30af48b8cd3350006019b01d1aeaef1040007019b01acd9fd5d9ad0e9070005019b01b189c50da8b08f070005019b01d093d3019adbf10188e6f95ab9892986d318d0e5140007019b01ddd9020006019b019f22811d0dd306001a019b01f8010200000df302000dd92c81098601ffa6dfafcd0185ddb886d33ce4d3d4bd24bcb2998b0c9490ddd90af8f0ead90881a4f98303d2faf8f302d5e1d38101b0fa9d975db2989730e9b0b719bc9def0dabdef1069bb08703d1dfd9019b9ff30189a38b5ab9892998d918dbcf0cf5ef06e8ef03dfab01ee877cd944bd22811c0dd90bab0a830983038101e701a5694d372321150f0b07050301130df20102019e003d0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1451,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block7 (.nil))
      29 2404 0x1504024b13010102013a0801050d000501e20106030213100d110180181818010c0e000b0c8a01872aaf09862097ec8fd18713a7f489b0d108e3cc84a1df06b7fc83909b02f6c481b5f501e0dc80ed9375daee94cd35c0c9aca3208d92b4950ad9dbbc8709d1888f8708c2a5fbbf039b82daad02ebb7a99501f6ceb69b56000601d201d7eed125aee5a713e9b5b90ab18fe705aba0e102eabebf0188d3ad71d08124a187228cab15e0d109f1df0683e703a5f530000601d201a31e89220c8706001a01d2018f010100001a0828180f0432070607040102011300080ab901108502000c8d2ab5098620a7eed9c38d13b1c2b5dbbb08e7fba486d506bb9691f3e902f7feb6d7c701e1cbedce917695b9b58f35db9a8cc1209d8fd4a70adf859c8d09d5eded8d08c6c4d1f5039ccfa4af02ecec9ba701f7c995e95b000501b90148fc85bb25c1b1ed13f3a4b30ab6a5ad05adf4eb02ebf2f5018997af71d08124b38d228cab15ebbb09f6d50683e703a7c731000601b901c11e89220c8d06001901b90110840200060d9b01912ab9098620b2c5e08f9113b7f6d3a2d708eaf08ec9f906bda7c6b69d02f8fada98d301e296b68ee576bcc0f5bb35ecfaccd520a7e394b30ae2cbdc9109d987819108c9aeb699039dd7d5db02ede4e7b301f89b809d56000601b9019494d725cde4f113f9eeaf0ab9deb105afd7c702eceb990189c4db71d08124bf91228cab15f2d709f9f90683e703a8d330000601b901d51e89220c9106001a01b901fd01000601b901972abf098620c2c8aa819713c1c4ffcdc108ef9faeaeef06c0c1d599eb02fab58fbaa501e386a2efe376f78c95fd3687cbacf320b7e0b4c50ae7f5bc9709ddecdf9708cdcd8ccf039fa49fdd02ef99d9c501f995dfeb56000601b901b8abc125e0b1b71483dda90abef3f705b2abd102ee9fcf018a88dd71d08124d197228cab15fdc109feef0683e703aaa501d2bf6ea13cf31e89220c973c001a01b901f301000601b9019f2ac7098620d7f6b7999f13ceadbadbf908f58983b5b706c4e4be9ed302fcadd6bcbd01e49bb3f18b77c59b96d536ab8cad9b20cd87b4dd0aef82bc9f09e49f879f08d3a0d59703a1b582b502f18af1dd01fab9b4d356000501b90149e8c9f925f997bf1490f1a10ac5e5ff05b5f18902f09097018ae3b571d08124e99f228cab168bf928000701b901acbd02000601b9019b1e89220c9f06001a01b901e5010006068701a32acb098620e2cdbde5a313d4e1d8a39508f7fdedf8db06c6f5f2e18702fda9f9fdc901e4e5fcb1df77eca2d78136bcecedaf20d7daf4e90af2c8fca309e7b89ba308d68ab9bb03a2bdb3e102f283bde901fb8b9f8756000601ba0180d9952685cac31497bb9d0ac99f8305b7d3e502f188bb018b90e171d08124f5a3228cab16939527000701ba01adc902000601ba01af1e89220ca306001a01ba01df01000908ea01d302000cab2ad3098613e1ca93b1cd08fde7c2ffa306cb98dbe5ef02ffa2c0ffe101e5fb8db38778bab1d7d936e0adedd720ed81f5810af9d5fcab09edeac3ab08dbde828303a4ce96b902f3f4d68101fcaef3ef54000601b701b0f7cd269eb0cb14a4cf950ad0918b05bb999d02f2f983018bebb971d081258dab228cab16a1cd27000701b701afe102000601b701d71e89210cab06001a01b701d2010203000607b001000caf2ad7098613e7feb0f8e90980dcadc2c706cdaa90a8a303809ee4c0ed01e6c5d5f3db78e1b9988536f28eadeb20f7d5b58d0afd9cbcaf09f183d7af08dec7e6a703a5d6c7e502f4eda28d01fd80dea352000501dd014ac986e926aae3cf14ab99910ad3ca8f05bcfbf902f3f1a7018c98e571d0812599af228cab16a8e928000701dd01b0ed02000501dd013deb1e89210caf07001a01dd01cb0101000010020501201427050a0c17100a120005120109031a0a1815010101320e0304020e0f000a08c3010cbd2ae5098613feb598b28b098af5a2ae8506d4e78890d90383d1e0e4d701e8cad3d68179ea93b99f37b0a08eb1219cf9d5b70b89d39cbd09fc9bddbd08e8ba85a503a9b3f4bf02f893acb701ff9f92d951000601b3019dbc8b26d6969d14c29c830adfd1dd05c395bb02f796a5018db7bf71d08125c3bd228cab16c28b27000701b301b4d702000601b301b11e89210cbd06001a01b301b50100050789010cc12ae909861484e9b5f9a7098dea8cf1a906d6f8bcd38d0384ce84a5e301e9959c96d57a919af9cb37c280cec521a7cd95c30b8d99dcc109ffb4f1c108eba3e9c903aabca5eb02f98bf8c301fff0fd8d51000601b601b5cba726e2c9a114c8e5ff0ae38ae105c4f89702f88ec9018de4eb71d08125cfc1228cab16c9a727000701b601b5e302000601b601c51e89210cc106001a01b601af010100000fa702000cc72aef0986148eb7e2a491099299acd69f06da92cbb6db038688b9c7b501ea8588f7d37acbe69a8d37dcd1aee321b7cab5d50b92c3bcc70a849acfc708efc2bfff03ac88efed02fac0ead50280ebdcdb5a000601b301d9e29126f595e714d2d4f90ae8a0a705c7cca113000601b301a8ed71d08125e1c7228cab16d4910e000801b301b501000601b301e31e89210cc706001a01b301a601000602ed01c92af109861491d1f187df0993d3e1f7f106db9ba5d7f50386c6cba7fb01eaaaad97fd7adfa9faa337e5c1ceed21bcf495db0b94a6dcc90a85e799c908f0f7b29103accd88c302fafd90db028194d1f550000601ba01e5e9df26fbafa914d5f9f70ae9fce905c8bdcf13000601ba01bfc371d08125e7c9228cab16d7df0e000701ba01b7fb02000501ba013eed1e89210cc907001a01ba01a301010000010700810f9f02000ccd2af509861498868ecefb0996c8ccbb9506ddacda9aa90387c2eee98701eaf4f5d8d17b86b1bacf37f7a28f8121c7c7d5e70b97ed9ccd0a8980adcd08f3e196b503add5b9ef02fbf5dce70281e6bca95e000501b3014bfdf8fb2787e2ad14dcc3f30aedb5ed05caa0ab14000501b3018eecef71dae725f3cd228cab16defb0f000701b301b98702000601b301811e89210ccd06001a01b3019e01020000000cd32afb098614a1d4baf9e5099af7eca08b06e0c6e8fdf70388fda48ad901ebe4e2b9cf7bc0fcdb913891f2ef9f21d7c4f5f90b9d96fcd30a8de68bd308f7ffeceb03afa283f102fdaacef90282e19bf70192bc91a54ca28fe5279aaef314e6b2ed0af2cbb305ccf4b502d4f083018fb0f17290f92685d3228cab16e9e50cf5ef06e8ef03bad901ee877cd93f9f1e89210cd30bab0a830983038101e701a5694d372321150f0b07050301130f95010101b600370101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1451,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 153 0xf9f020005060197010005060195020100000f8b0700050601fd0100051a01e30217030220101f221f05070b020c050200000edb1500051f01d702110405500f1914030108010807010e050ed5020300000ed31a00050601b70100050601b10100050601af0100050601a3010005060197010005060193010005060189020100000e810700050601fb020100000df302010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1451,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block9 (.nil))
      36 185 0x10fb0200050601f10100050601e50100050601cd0100052001b502040201161a18070f01010b0d0c0c0d040701121500051e01a7020100001091020b0a0e25270205210f02021101030117000652011087020303230c050190182a06010a051085020300000fff1800050601f50100050601e70100050601e10100050601d30100050601cd0100051e01b7020d061f0c0c1811070c150c0b0508030110050200000fb11900050601a9020100000fa502010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block8 (.nil))
      24 2126 0x60acc01ad29d509861ea7c5bba2ad1297dcf0ae9b08a287a7b7f50687f4a5ba8902e0d7e2bda701d3cea1beb16eec85acef32b18e88e11e9dbbd2870a89e99bad0989928cad0882d9eb95038386848f02d69df98701e89d9c8969c7bba744b9989b2397e98d12d5b59309e3cccd0583b3cb02d5ac950180d78f66b7872292ad228cab14be9b09a7f50683e7038da7018b000601bf01e11e89220bad06001a01bf01c9010103000609900111bb02000bb329db09861eb7c88594b312a1ab9cd98508a6b6c79ceb068b8eb49dd702e29297def901d4be8e9faf6fa6d0cdb132cbdee8ff1eadb8f2990a8f92fbb3098df7eab30886f8c1cb0384d2ce9102d7d2eb9901e997fbd769ffa0f944ddaf8523aab5d312dfa48d09e8e293058687d502d6e0cb01819b9166ed9922a4b3228cab14c98509aceb0683e7038ef90190000501e80138ff1e89220bb307001a01e801ba010200002201010e0a2d140202013908030103010101120000000f0a0e0a1601140419181407090a0201102c000b0c8201bf29e709861ed7cd98f8bf12b4c7f5aed908af9586e6d70691c2d1e4f302e58782a29d01d69de7e1ab709be78eb5338180a9bb1ecdb3b2bd0a99e6bbbf0997c3a6bf088fb5eeb70387ebe29502dabccfbd01eb8dbaf36aeeec9d45a5dcd923cfcedf12f3828109f38d9f058bafe96e000501b80182a39567d9bd22c8bf228cab14ded909b6d70683e703929d18000601b801bb1e89220bbf06001a01b8019f01000607a501c929f109861ef2a6e9b6c912c4cabfa0df08b6b9918ef10696ee958af502e7bddb84fb01d7d89d82fd70fdb9efa333adb1c9ed1ee88492db0aa2d6dbc9099fc298c90896bea991038ac0ddc302dcea8ddb01ecda84f56bcbeafb45e282df23eecea91383baf709fbdbe9058fe6cf6e000601bb0194c368b3db22e6c9228cab14f0df09bef10683e70394fb17000601bb01ed1e89220bc906001a01bb018901010000118502000bcb29f309861ef7d2acdccb12c7e4ce84ad08b7f3c6b0c30697f6efac8f02e7fbece5c101d7fdc1a3a77190fdcfb933b6a1e9f71eedadf2e10aa4b9fbcb09a18ee2cb0897f39ba3038b84f69902dda6b3e101ed82fa8f6bdeb7c145ee8aad23f4e7eb1386dff509fdb8ab0590d7fd78000601bb01ab9968c5e122eccb228cab14f4ad09c0c30683e70395c117000501bb0139f71e89220bcb07001901bb01118402000501bb01fd02000bcf29f709861f82a9b3a8cf12ce98ebcbc908bae8b0f3e7069a88a3eec302e8f890a6cd01d8c889e3fb71b8858fe533c882aa8b1ef881b2ed0aa880bbcf09a4a7f6cf089adcffc7038c8da7c502de9effed01edd4e4c36c83d0cd468699c924819aef138da9f10a80f1af0592bad972000601bb01d8c568e9ed22f8cf228cab14fbc909c3e70683e70396cd17000601bb018b1e89220bcf06001a01bb01fc0102000010f902000bd129f909861f87d4f6ced112d1b2faaf9708bca2e695b9069b90fe8fdd02e9b6a2879301d8edae84a571cbc8effb33d0f2ca951efdab92f30aa9e3dbd109a5f4c0d1089c91f1d9038cd1c09b02dedba5f301edfdd9dd6c969d934692a1972487b4b11390ceef0a82cdf10593ac8778000501bc0183ef9b68fbf322fed1228cab14ff9709c5b90683e703979318000601bc01951e89220bd106001a01bc01f80102000001070081000bd529fd09861f92abfd9ad512d7e797f6b308bf97d0d8dd069da2b2d29102eab2c5c89f01d9b7f6c4f971f2d0b0a733e2d38aa91f87fed2ff0aadaa9bd509a98dd4d5089efbd5fd038dd9f1c702dfd3f1ff01eecfc4916cbbb69f46aab0b32493e7b5139798eb0a8686f505958ee379000601b9019cc7699fff238ad5228cab1586b309c8dd0683e703989f17000601b901a91e89220bd506001a01b901ef01000601b901db2a8309861fa2aec78cdb12e1b5c4a19d08c3c6f0bdd306a0bcc1b5df02ebecfae9f101daa7e3a5f772ad9bd0e933fda3eac71f97fbf3910ab2d3fbdb09adf3b2db08a39aacb3038fa6bbc902e188e49101efcaa3df56000501b90146cec79d24a6b3fb13a187e50a8b9cbb0597e2ed14000501b90184e0c969d691239cdb228cab15919d09cdd30683e70399f118000501b9013ac71e89220bdb07001a01b901e301010000000be72a8f09861fc2b3daf0e712f4d29cf6f108cca5b087bf06a6f0defcfb02eee1e5ad9501dc87bce7f373a2b291ed34b2c5ab831fb7f6b3b50abda7bbe709b7beeee708abd7d99f0392bfcfcd02e3f2c8b501f1bfe2fb5d000601ec0196f4f124cbcd8713b4e5d90a95c7c7059d8b8102d4f0830185e8cd6ac2b523c0e7228cab15a6f109d7bf0683e7039d9530000601ec01831e89220be706001a01ec01cb010100000804081204061808102d1b0d0b010e000000030202020203020101011801a301040f3310020c150301162f000a02fc010bf32a9b09861fe2b8eed4f31387eef5ccc508d583efd1ab06ada4fcc49702f1d6cff0b901dde796a9ef7497c8d2f134e7e6ebbf1fd7f0f3d90ac7fafbf309c18aaaf308b495868b0395d8e3d102e6dcacd901f3b5a29757000501bc0147dfa2c524f0e69313c8c3cd0a9ff2d305a2b39502e5e58b0186f0d171d08123e4f3228cab15bcc509e1ab0683e703a0b931000601bc01bf1e89220bf306001a01bc01b30101000010a502000bfb2aa309861ff7e6fbecfb1394d7b0dafd08daedc4d7f306b1c7e5c8ff02f3cf96f2d101defca7ab9774e5d7d3c9358ba7ebe71fed97f3f10acf87fbfb09c7bcd2fb08b9e8ced30397e9c6a902e8cdc4f101f4d8f6ff0192bc91a5488fc0fd2589cc9b13d5d7c50aa6e4db05a5f8cd02e7d5d30187cba971d08123fcfb228cab15cafd09e7f30683e703a2d101d2bf6ea13be71e89220bfb0bab0a830983038101e701a5694d372321150f0b070503011310a4010201bf002b0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1451,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xfa102130c010c242c010207231f010c050f9f020300000f97190005060195020100000f8d02061a021017051430180e060102020e050f8b1a00053b01ff0100051a01e3021303200c081404131a240f010c050200000edb1500052101d7020f0406172a080d06040120020e04140110050ed51600053f01d50100050601b70100050601b30100050601af0100050601a501000506019701000521019502050112070f190811072f01060d02030110050e93020300000e89020100000e812200050601fb020100000df502010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1451,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block12 (.nil))
      36 245 0x10fb0200051f01f3020207071008180a020c30460247020e0510f10203000010e71a00050601cd0100051e01b7021f100127020401010910170102070f011013000522010501a70110910212073106120d0402020b0e0211040201090e0101140502000010870227091817010d06020101010d0b1802130301120510853500052d01ff0100050601f50100050601e90100050601e10100054a01d502010618142d0e221c02020a050fd31000051701cf021806120c0a022907380904040c050fcd020300000fb9024606290304230d02020503070101030110050200000fb33000050601a9020100000fa702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block11 (.cons rankEight1155Head1283component_02Block10 (.cons rankEight1155Head1283component_02Block13 (.nil))))
      14 116 0x11cd0278111e010a0e11060118120507090901100511cb02031900094601a30219140209411f160a01040a020c0f00054a018d0100244a0111cb0200050601bd0100051e01a1021604020a0c31100206072a050e0203011005020000118b0201000011870201000010ff02012700190101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1447,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2839 0x10700810f9d02000cd32af70986149ac1a1bca90997d7eca78706de95e0bee30387f2cee2ad01eb91c8ee9b7b95b2adc537fe8ba0ab21cbd3c6cd0b999becef0a8a9dc7ef08f7ffeceb03ae89eda502fdaacef9028285f4e359000601b301a28fe5278cc48f14e6b2ed0af2cbb305caf7b913000501b3018efea57290f92685d32280a716e90e000815c701bad902000601b3019f1e89210cd306001a01b3019c0100050786010cd52af90986149dda9fc4cf099991dfe58106df9e8ac1c50388b0caccab01ebb6dffacd7ba8ef9bd33886f8afbd21d0fbb68b0b9afebcd90a8be9c9d908f9b4defd03aecdedf302fde6f4ff0282aedbc551000601b301ae97b32792dbb914e9d7eb0af4a7f505cbe8bf13000601b30194f372a2ff268bd52280a716edb30e000701b301bb9f02000601b301a91e89210cd506001a01b3019901000601b301db2aff098614a7a599ddc1099dbfba9eef06e2b788c9eb0389eabe8aa501eca6a59fe37be3a5e5fd38a1bfdcf321e0f384c50ba0a6ac970a90cdcf9708fdd3b5b303b099efdd02ff9be7910283a98feb019288b9e94cd2ae9d27a5a1b714f3c6e50af9bdbb05cebbd169000501b2018fd8dd72d991269ddb2280a716f89d0f000701b201bcf102000601b201c721f5210cdb06001a01b2019101000510a2010ce52b89098614b7a29086ff09a4e0fbd4d106e7e0dad7d5038ca0a99c9b01ede098dddd7cc4d68cc338cde1a8cd21fbbab1fb0ba993bba90a98c9d8a90984dbf08d03b2edf2e30381c9a5af0284f591d576ccc29b55000501b501a382c303000901b50180f9eb03000501b50190c9e373b3af26bbe52280a7178aa30f000701b501bfcf02000501b5013ff921f5210ce507001901b5010f8302000504a001e902000cf92b9d098614d79bfcd9fb09b3a3fec09506f2b3fef3a903918bffc08701f0d3ffd9d17e87b6d9cf39a6a4c08122b0c98ce70bbaedd9cd0aa8c1eacd0992ece5c103b895f8ef0386a4a1eb02888d95a97885fe8758000501b901dda7cf03000901b90188e49703000601b901abef74e7eb26f7f92280a717aeaf0e000701b901c58b02000601b901dd21f5210cf906001a01b901e8010203000705c401e102000cff2ba3098614e0e6f6f2ed09b7d1d8fa8306f5ccfcfbcf0392c5f2fe8101f1c3c4fee77ec1eda3f939c0ebedb722c0c0dba10bc095c98b0aada5f08b09978bbbf703b9e1fad90387d993fd028987c9cf78bdd08158000501b201eee5f903000901b2018b90f103000501b20192efd9759dfd2789ff2280a717b9990f000701b201c6dd02000501b20140fb21f5210cff07001a01b201e001000602e101832ba7098614e798f383b909bac5bff5f706f7ddd181930393c1ead1fd01f28df397cb7ee8e7809539d2c68bdb22cb90ba9d0bc3dae8df0ab0bdf3df0999f5a09b03bae9fbf50388d1e0890289d9979378e2dbfd449581b125faba955c000901af018cd9ad03000601af019cf575c2892796832280a717c0b50e000701af01c7e902000601af018f21f5210d8306001a01af01db010100000ed902000d852ba9098609bbffb3b3f106f8e5fb83f50393ffe6bbfb01f2b38aa3fd7efca3eea339dbb39aed22d0b8a9db0bc5bdb8c90ab289f5c9099baa92ad03bbadfcc303898e868f028a81fdf578f5a1fb449581b12680a4a312cbc69909deb787058dbdcb02d3f7df0193b3c375d48f279c852280a717c4830180000701aa01c8af02000501aa01419921f5200d8507001a01aa01d801000607fd019d2bc1098609cdb69d9ba90785c9f3a58d0399e7b4b3e301f5f19fb8d50180e5fe97cb3ac5d0d0c5239096e3c30bdadcf6c10ac59a8bc137000601b101c1de83eb04000601b101c0df93f704000901b101c3fbc703000901b101c0c8c10195c2eb0184c9d75ab98927e49d17efab14000701b101cef702000601b1019121f51f0d9d06001a01b101bb01010000010700810eb702000da12bc5098609d0aa84979d0787dac7aad1039ae3ac87df01f6bbcdd1b901818cf7f3e73ad7aaeee9239ae6c2bf0bdea296950ac8b28f9545000601ad01c2e6858704000701ad01a6d4cf03000901ad01cbb19303000901ad01c1d0950195f0870184f1e35ab98927f0a117f6c714000801ad018301000601ad01a521f51f0da106001a01ad01b601000501ad01b502000da32bc7098609d1e3f7d5970788e2f1adb3039ba1a7f1dd01f6e0e4ddeb0181a0b4e1f53ae097fdfb23a08eb1fd0be084e5ff0ac9fe90ff3b000601a701c3aa85d504000601a701abc0c0ad04000901a701cf8bf903000901a701c293ff019686d5018585e95ab98927f6a317fa9514000701a701d0c902000601a701af21f51f0da306001a01a701b401000501a701a902000dad2bd10986078e8cc3bb9d039dd79383d301f89ad89be5018281e588bb3b8cb9c9d523bad5dfb30be8f1f5910ad1fa9a9135000601a701c5fe88db04000601a701acc1db8304000901a701e1d1f703000901a701c4e7910196f7db0185ea875ab9892894ad188c9b14000701a701d3a702000501a70142e121f51e0dad07001a01a701a801000501a7019b02000db92bdd09860794bebfcbe903a0caf9ffc701f9f9e2e6910182f6d29d8f3bc1c8a4c123dac4fca70bf3c1d48d0adbc2a58d35000701a701968caf03000701a701dce1b703000901a701f7f2db03000901a701c7fe8d0197ffaf0186e2ab5ab98928b8b918a1ef14000701a701d6cb02000601a7019d21f51e0db906001a01a7019a010200000e9902000dbb2bdf09860795c6e9cecb03a188f5e9c501fa9ef9f2c301838a8f8b9d3bcab5b3d323dfecebe50bf5a4a3f70add8ea6f73b000601a401c9da8cfd04000601a401adf6cd9504000801a40118fbcdc104000901a401c8c1f7019895fd0186f6b15ab98928bebb18a5bd14000701a401d79102000601a401a721f51e0dbb06001a01a401980100050693010dc52be90986079af0bbdcb503a3bee0fbbb01fbd8edb0bd0183ebbfb1e33bf6d6ffad23fab4999b0bfe91b3890ae58ab089320006019e01ccae9083040006019e01aef7e7eb040009019e018e93bf030009019e01cb9589019987830187dacf5ab98928dcc518b7c3140007019e01d9ef020005019e0143d921f51e0dc507001a019e018d01010000000dcd2bf1098603a5b6d0a3b301fcedc9e2850184b9b2ea9b3c9a8bbbf5248fd3d7930c859bf2b10aebbab7b132000601a101cebe92bb04000601a101afdf96e304000901a1019cfed703000901a101cda4b10199e1bb0188aae75ab98928f4cd18c5fb14000701a101dc8702000601a1018121f51d0dcd06001901a1010e85010100000dff02000dd32bf7098603a6f0c3e1ad01fddd8f879b0184f3e9b4c53cb4d2e9ab249fcba5cd0c8ac3e1ef0af09ebcef360006019b01d08a94a5040007019b01acd9fd5cf9defd070005019b01a88f890da3d6db070005019b01ceefef019aa5a50188e6f95ab9892986d318d0e5140007019b01ddd9020006019b019f21f51d0dd306001a019b01fe010005019b01f902000dd92bfd098601feccd4acb10185ae9ffeef3ccf9a96e124afc2f4870c8febd1ad0af582c2ad290006019501d1d6968f040006019501b0fa9d975d919e83080005019501b39fbb0da784a5070005019501d0bbad019ae98f0189a38b5ab9892998d918dbcf140007019501dfab020006019501bd21f51c0dd906001a019501f8010200000df302000ddf2c8309860185e8d6c9993ce9e1c49724bfbac2c10c9593c0eb0af9e6c7eb07febb94df03d3a297f902d4e986f501b1c7e0b15dba84e530d893a319beafed0daceeb3069997b303d286eb019bacf90189df9d5ab98929aadf18e6b90cf5ef06e6bb03e0fd01edb37cad44db21f51b0ddf0ba70a830983038101e701a5694d372321150f0b07050301130df20102019800430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1447,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block15 (.nil))
      27 2254 0xc872aab0986208cbeb2acb313a18beb818508e0bfc7f4eb06b5d9a3d5d702f5bfeda6f901e08cdb97af75b1a9d5b135add8e0ff2081e8ba990ad5f893b309cdd582b308c2a5fbbf0399f1d69102ebb7a99501f5f7b3d758000601bc01d7eed125a1cdd313e9b5b90ab18fe705a9afd502eabebf0188a39171a7f524a1872280a715e0d109f1df0683e703a5f530000601bc01a31e89220c8706001a01bc019701010000108d02000c8d2ab10986209cbba8d5f113aad6e599f708e4eda2aed906b8f2a1ddfd02f6f9e0e4f301e0fca0bcc575ebe09fdb35c8a08eb52091e088d30adba082f109d2b987f108c6c4d1f5039bbdd7fb02ecec9ba701f6f1e7fd60000501e50148fc85bb25b493d113f3a4b30ab6a5ad05ac82e702ebf2f50188e6fb71a7f524b38d2280a715ebbb09f6d50683e703a7c731000601e501c11e89220c8d06001a01e5018c010200001d010c33130b0101011818030e040103100000001708190413020306270216270c0127000c039e01912ab5098620a78eccf1c513b188e1aac308e7e189aacd06bb82f5e3c102f7f5d8b8ef01e1c6ced5a97692d9fbf735d9faacd9209cafe7cf0adee5a2c509d5d18bc508c9aeb699039cc5d99702ede4e7b301f7c3b5c156000601b9019494d725c0c2a513f9eeaf0ab9deb105ade4f302eceb990189949771a7f524bf912280a715f2d709f9f90683e703a8d301d2bf6ea13cd51e89220c913c001901b901108502000607ea01972abb098620b78bc39b8313bad3dbc3b508ec8ee3e4bb06be9bf3ebe702f9afcbf6e901e2b693fabf76cd90c6a135f4c1da8f20aca7b6890ae48d928309dab5918308cdcd8ccf039e91db8102ef99d9c501f8bde9e756000601e501b8abc125d388a31483dda90abef3f705b0b88502ee9fcf0189d88171a7f524d1972280a715fdc127000701e501aaa502000501e5013cf31e89220c9707001a01e501fb0101000017040b10182904021915060c02020501100000001b040301270a0e1d1a0316020c0d0e28000b04d2019f2ac3098620ccb28bd2ab13c7b7d3e4cd08f1f6b1dca306c2bd9bf6ef02fba7bb9ee101e3caf0ac87779b83fed93697f696d720c1c6f4810aeb97d1ab09e0e598ab08d3a0d59703a0a1ddb902f18af1dd01f9e184ef56000501bc0149e8c9f925ebe5cb1490f1a10ac5e5ff05b3fc9d02f09097018ab2b971a7f524e99f2280a7168bf928000701bc01acbd02000601bc019b1e89220c9f06001a01bc01ed01000507b201e702000ca32ac7098620d785afedff13cde9cff59908f4ea98d89706c4cdeffcb302fca3b2f2dd01e4959ec4eb77c1fddaf536a9d0b4fb20cc96d2fd0aeedcf0ff09e3fd9bff08d68ab9bb03a1a9ded502f283bde901fab2d2b35a000601b70180d99525f8949f1497bb9d0ac99f8305b5dea902f188bb018adfd571a7f524f5a32280a716939527000701b701adc902000601b701af1e89220ca306001a01b701e60102000001070081000cab2acf098613dacdc896b108fad1e6cfff06c8ef9887bb02fe9ba29ad501e5a9faf6b3788ff193ad36cd84f1c320e1b690f50af5e7b0a709eaada3a708dbde828303a3b9e18d02f3f4d68101fbd5edbb5b000601d901b0f7cd2690f1c714a4cf950ad0918b05b9a2c102f2f983018bba8d71a7f5258dab2280a716a1cd27000701d901afe102000601d901d71e89210cab06001a01d901d9010100001501102223180d1206020a0d0c00000002031609051318180c3802030c22000a08bc010caf2ad3098613e0ffc4a6fd08fdc5cdcbf306caffec8cff02ff9799eed101e5f4a98f9778b6eaefc936dedf8fe720ec85eff10af9accffb09edc5a6fb08dec7e6a703a4c1e2a902f4eda28d01fca7baff51000501b3014ac986e9269da09b14ab99910ad3ca8f05bb84cd02f3f1a7018be7a971a7f52599af2280a716a8e928000701b301b0ed02000501b3013deb1e89210caf07001a01b301d301000601b301bd2ae1098613f7aeb6e1870987daf5fdc906d2ba92a0ad0382c8fcd4c301e7f8cae5f579bf94f2ab379cdaf9e521919cfca30b85defee109f8d9b3e108e8ba85a503a89de6cb02f893acb701fec58aad50000601b3019dbc8b26c8c3c114c29c830adfd1dd05c19bf702f796a5018d85cb71a7f525c3bd2280a716c28b27000701b301b4d702000601b301b11e89210cbd06001a01b301bd010006049c01c12ae5098613fde0b2f1d3098acedcf9bd06d4cae6a5f10383c4f4a8bf01e8c2f8fed979e68ecec737aeb59889219becdb9f0b89a49eb509fbf1b7b508eba3e9c903a9a5e7e702f98bf8c301ff96d7f150000601b601b5cba726d4f29514c8e5ff0ae38ae105c2fe8313000601b601b2e771a7f525cfc12280a716c9a70e000701b601b5e302000601b601c51e89210cc106001a01b601b7010100000faf02000cc72aeb09861487abad8ac5098efcb7b3ab06d7e3e4ae970384fee7e6b901e9b2bea3ef7aa0c598f137c8fcc5bf21abe4a9d90b8ecc8df30a80d5bcf308efc2bfff03aaf1e9d102fac0ead50280918c975a000601b301d9e29126e7b89314d2d4f90ae8a0a705c5d19513000501b3018df6d171a7f525e1c72280a716d4910f000801b301b501000601b301e31e89210cc706001a01b301ae01020000000cc92aed0986148ac4ab92eb0990b6aaf1a506d8ec8eb0f90385bce3d0b701e9d7d5b0a17ab48286ff37d1e9d4d121b18c99970b90aedddd0a82a1bedd08f0f7b29103abb5ea9f02fafd90db0280b9f2f957000601b301e5e9df26edcfbd14d5f9f70ae9fce905c6c29b13000601b3018d9f71b6db25e7c92280a716d7df0e000701b301b7fb02000501b3013eed1e89210cc907001a01b301ab01000501b3010ccd2af109861490f6a7a3b70993aa91ed9906dafce2b6bd0386b8dba4b301eaa283c9857adafbe39b37e3c3f2f521bbdbf8930b93f3fdb10a85b9c2b108f3e196b503acbdebbb02fbf5dce702818bc0bd019288b9e94bfdf8fb26f9fe9114dcc3f30aedb5ed05c8a4a702d3f7df018ebabb71dae725f3cd2280a716defb0cf5ef06e6bb03b98701edb37cad3f811e89210ccd0ba70a830983038101e701a5694d372321150f0b07050301130fa5010101b000350101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1447,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xf9f020a07061f142f010c171e02060c050f9d020300000f9b190005060193020100000f850700050601e90100052301e302170b0101170832080501192103050402010112050ee11800052701dd0100050601db0100050601bd0100051b01b902241814250815051a03190a050eb7020300000eb51600050601ab01000506019d01000506019b01000506018f010005060187020100000e810700050601fb020100000df302010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1447,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block17 (.nil))
      37 174 0x10fb0200050601ef0100051c01d502082c041901041f0d21040405020f00062e0110bf0200050601af01000506019901000506018f0201000010870220030106241804171b170e0407011600061c01fd0100051c01ef02241830070f01170d0c0e010404030e1100052001e90100050601db0100051a01d5020b180d2004180b08290513010c050200000fbf1500050601b90100050601b10100050601ad020100000fa702010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1447,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block16 (.nil))
      25 2248 0xbab29cf09861e97c2f1b0a7128e8ec483b1089dd887d2ff0684da96d6bb02df9dad9bd501d2deb4ddb36eb1ba8cad3296bda8c31e8dbeb1f50a84bfbba70984acaea70881a4f9830381b9ba8d02d5e1d38101e7a2bcbb698fd5d544ad90cd23859cc712d2909509e1f08b0580dfc170000601bb01938d66a581228cab2280a714bacd09a6a30683e7038ce117000601bb01d71e89220bab06001a01bb01d70101000011d302000bad29d109861e9cecc3be911291a7c28bd7089f91fb90f90685e2c0d99d02dfdba985d301d383cbe9e56ec4f6fabb329faab7d51e92e6a1b30a86a28b910985f8b0910882d9eb950381fdbadb02d69df98701e7cba39d69a29bd344b9989b238bb3f112d5b59309e3cccd0581d0c778000601bb01a9db66b7872292ad2280a714be9b09a7f50683e7038da717000601bb01e11e89220bad06001a01bb01d201000501bb01c502000bb329d709861eace9b9e7cf129af2bca4c908a3bfd5cae70688fbbee1c302e1959cc3cd01d3f3918efb6effadc4e532b9f1e58b1ea2ddefed0a8bc9facf098adcb5cf0886f8c1cb0383c9bcc502d7d2eb9901e8c5d7c369d9edcd44ddaf85239df9ef12dfa48d09e8e2930584a3d972000501bb0180edc566ed9922a4b32280a714c98509aceb0683e7038ef918000501bb0138ff1e89220bb307001a01bb01c401000501bb01a902000bbf29e309861ecce3a6bacb12ae88b0d6ad08ac9b8abec3068fadbaf28f02e48983bfc101d5d29bd9a76ff49ad9b932ef80bff71ec2cd8ce10a9699d9cb0994a4c0cb088fb5eeb70386e1c09902dabccfbd01eabac08f6ac991c145a5dcd923c385eb12f3828109f38d9f0589c9fd72000501bb0181f59967d9bd22c8bf2280a714ded909b6d70683e703929d18000601bb01bb1e89220bbf06001a01bb01a801020000119302000bc929ed09861ee7b3c0ffdd12be85a6ffeb08b3bccbf4a50694d78cfff902e6beeed1b701d78c8f97a170d5caffff339ba28bd11edd94ba970a9f86e8dd099ca0c9dd0896bea9910389b5c39f02dcea8ddb01ec86c1f96ba5efb745e282df23e1fabd1383baf709fbdbe9058dff9b78000601b801e69f68b3db22e6c92280a714f0df09bef10683e70394fb17000601b801ed1e89220bc906001a01b801920100060ac901cb29ef09861eecdd938dc712c19ea5889108b4f6bfb29f0695dfb782db02e6fceabbb501d7b1a6a3d370e987ee8d33a48f9ae31ee2bca9d50aa0e9b8c7099deccbc70897f39ba30389f9c3ed02dda6b3e101ecafa8db6bb8b5b545ee8aad23e891e71386dff509fdb8ab058ef0a16e000501b80182fced68c5e122eccb2280a714f4ad09c0c30683e70395c118000501b80139f71e89220bcb07001a01b8018d0100050aca010bcf29f309861ef7b0b7a99b12c7d0a198dd08b7eaa6ae930697f08b889f02e7f8e28fb101d7fbd4bcb7719081caa933b5e9b9871eed8c88d10aa4aed89b09a184cf9b089adcffc7038b81c58902de9effed01ed80f69f6bddc1b1468699c923f4c0bb138da9f10a80f1af0590d2ad6f000601bc01aa8968e9ed22f8cf2280a714fbc909c3e70683e70396cd17000601bc018b1e89220bcf06001a01bc01850101000001070081000bd129f509861efcda89b78512cae99fa18308b9a499ec8d0698f8b58b8102e8b6ddf9af01d8a0ebc8e971a3beb8b733bed6c8991ef2b3f88f0aa691a88509a2d0d185089c91f1d9038bc5c5d702dedba5f301eda9dd816bf087af4692a19723fad7e51390ceef0a82cdf10591c3b379000601bc01c0d768fbf322fed12280a714ff9709c5b90683e703979317000601bc01951e89220bd106001901bc01118102000504e101f902000bd529f909861f87adadd2d912d19b9bb1cf08bc9880e881069b898990c502e9b2d5cdab01d8eb99e1cd71cab894d333d0b0e6bd1efd83d78b0aa9d6c7d909a5e8d4d9089efbd5fd038ccdc6f302dfd3f1ff01edfbaac55a000601bc01aab0b3248786b9139798eb0a8686f50593a5bf13000501bc0183edf3699fff238ad52280a71586b309c8dd0683e703989f18000601bc01a91e89220bd506001a01bc01f80102000010ed02000bdb29ff09861f97aaa3fc9712dae695cac108c0c5dba1ef069ea28798eb02eaecc98ba501d9dadf86e37284eedefd33eaf893f31f8cfba5c50aaefeb79709aaccda9708a39aacb3038e99c8dd02e188e49101eef5deeb60000501e90146cec79d2499ccb713a187e50a8b9cbb0595f8d114000501e90184b1dd69d691239cdb2280a715919d09cdd30683e70399f118000501e9013ac71e89220bdb07001a01e901ec0102000077190b0803020a0d1202020201090f180d0c12000000110535130516021815060e0103020101102c000a04b5010be72a8b09861fb7a490cf9312edfc89fca508c9a19095cb06a4d483a9b702ede0b0879901dbb9e9d18f72f9dbf3d134a086eedf1faceac2b90ab9ce969309b494e59308abd7d99f0391b1ccb102e3f2c8b501f0eac7b757000601bc0196f4f124bed8b313b4e5d90a95c7c7059b9ef502d3f7df0185b9b16ac2b523c0e72280a715a6f109d7bf0683e7039d9530000601bc01831e89220be706001a01bc01d30101000010bd02000bf32a9709861fd79dfda28f138191feae8908d1fcc589a706ab85ffba8302f0d497838d01dd98f49bbb73eec988a534d595c9cb1fccd9dfad0ac49df58f09bddcf08f08b495868b0394c9d08502e6dcacd901f2dfb08360000501b90147dfa2c524e3e4af13c8c3cd0a9ff2d305a0c59902e5e58b0186c18571a7f523e4f32280a715bcc509e1ab0683e703a0b931000601b901bf1e89220bf306001a01b901bc01020000000bfb2a9f09861fecc4c5d9b7138df5f6cfa108d7e493818f06afa7a7c58b02f2cc86ab8501deadd0cd8374bcbcc0dd34f8ca86931fe1f99da50acba8b4b709c48cf7b708b9e8ced30396d9d2bd02e8cdc4f101f482cb8b019288b9e9488fc0fd24fcc1d713d5d7c50aa6e4db05a489b102e7d5d301879bbd71a7f523fcfb2280a715cafd09e7f30683e703a2d101d2bf6ea13be71e89220bfb0ba70a830983038101e701a5694d372321150f0b070503011310ad010101bc002f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1447,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xf9f0211020204020107110e2211030418181003020101010116050f9d020300000f9b230005060193020100000f850700050601eb0100051f01e3021b1b2906152d030411061260191f0e050ee11400052d01dd0100050601db0100050601bd0100052101b9021e0a01061918181203030a261401020210050eb7020300000eb71c00050601ab01000506019d01000506019b01000506018f010005060187020100000e810700050601fb020100000df502010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1447,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block20 (.nil))
      37 209 0x10fb0200050601ef0100052001d7022504160702181602041418180404010c03130006320110bf0200050601af01000506019901000506018f0201000010870202050117020d112306011818090706010101121b00051c01fd0100051c01ef02130d123d0202072f0109050703011000063b01e90100053b01dd0218010a26180d04010202010114040c0b050d070114050fdb020300000fd502110b2c31020d0c110709020b01020e050200000fbf3600050601b90100050601b10100050601ad020100000fa702010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block19 (.cons rankEight1155Head1283component_02Block18 (.cons rankEight1155Head1283component_02Block21 (.nil))))
      17 63 0x254a01890100244a0111db0200050601d50100050601c70100050601ab010005060195010005060191010005060187020100001183020109001f0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2411 0xce52b81098614a8e7b0a0b7099e97dbe09906e2f7e5b5bd038a87f3f5b301ecb7f8e0857becc5ac9b38a5d9d9f521e3b5e9930ba191f8b10a91aebdb10984dbf08d03b0ba94bb0381c9a5af0283bcbfbd0191a18af14d8ed4a327a899911583ffdb0b828c8505cef1a76b000501b5018fe3bb73b3af26bbe521e89f178aa30f000701b501bfcf02000501b5013ff921dd210ce507001901b5010f91020005049c01f702000cf92b95098614c8caced19309acd0bb81fd06edc3c4f0b1038ef093d5ff01efa9d8cd997dae9c908738fdde9ec922989ef8df0bb2dfd2f50aa19babf50992ece5c103b5deb9a70386a4a1eb0286d2a2b177b183ff58000501b501c2ce8703000901b50188e49703000501b50191c4a774e7eb26f7f921e89f17aeaf0f000701b501c58b02000601b501dd21dd210cf906001a01b501f6010005049c01ef02000cff2b9b098614d28ee4c69509b0fb8ae5db06f0daa1c2870390a983ccc901f098cefadf7de8a9ae81399892e6af22a88ba3e90bb883e1a30aa5fc80a309978bbbf703b7a9aae10387d993fd0287cc808777e8aec958000501b201d4808103000901b2018b90f103000601b20187e1759dfd2789ff21e89f17b9990e000701b201c6dd02000501b20140fb21dd210cff07001a01b201ee010006049401832b9f098614d8bc9de9c109b3ecead2ef06f2e9b4cdeb0391a4a3c6a501f0e2c8c3e37e8f87c1fd39a9e0c0f322b2d3c0c50bbbc6c0970aa991e3970999f5a09b03b8b0cbdd0388d1e08902889d93eb788da0a554000501b501dfcbfd03000901b5018cd9ad03000601b501b4dd75c28927968321e89f17c0b50e000701b501c7e902000601b5018f21dd210d8306001a01b501e901000509da01e702000d852ba1098614dbd2fabb9709b5a5dac9b906f3f0fe93dd0391e1f3c39301f187c5a8a57ea2b6cbfb39b2c7ae9522b7f7cef30bbda7efd10aaadcd4d1099baa92ad03b8f49c9b03898e868f0288c5dddd789fd9935800050ecd01e5b1fb0300080ecd01058dbdcb0400050ecd0192cb9b75d48f279c8521e89f17c4830f000701ad01c8af02000501ad01419921dd210d8507001a01ad01e6010200000ec902000d9d2bb9098609c6d099d8b10780cbf0dab50397c5b39dbb01f4c39edebd01808aebc3e33a9c99cdad22f7a8fb9b0bd2b8a9890abddfa68941000601aa01bf9fe28304000601aa01bfd6e0ef04000901aa01b2cdbf03000901aa01be8b890194d9830184c9d75ab98927e49d17efab14000701aa01cef702000601aa019121dd1f0d9d06001a01aa01c8010006089f01a12bbd098609c9c1f9c5c50782db83e6990398c0d3979701f58d98a7c10180b1c9d7df3aade7a7f12381f197f70bd5fb87fd0ac0f588fd37000701aa01a782ff03000701aa01a6d4cf03000901aa01b9fdeb03000a01aa0191fd019585ff0184f1e35ab98927f0a117f6c713000801aa018301000601aa01a521dd1f0da106001a01aa01c301000601aa01a32bbf098609cafae9bc8f0783e2cdac8b0398fea3948501f5b2958c830180c4f8e1dd3ab6ce9593238795a6a50bd7dcb7b70ac2bffab737000601aa01c0ead3bd04000601aa01abc0c0ad04000901aa01bdd68103000901aa01bfd5b701959cbd018585e95ab98927f6a317fa9514000701aa01d0c902000601aa01af21dd1f0da306001a01aa01c1010006038001ad2bc9098609d297998d81078988bd89c5039bb2b384ab01f6eb8582cd0181a5e493d33ae2d0b7bd23a1c9ee8b0be0c3a4d90acab6b1d937000601d601c3bce5f304000601d601acc1db8304000901d601d08eef03000901d601c2a6d901968cf30185ea875ab9892894ad188c9b14000701d601d3a702000501d60142e121dd1f0dad07001a01d601b50101000016320d0c09090301010118100503020d04061200000004020302010101120611060118650e0e2719122e000a08f4010db92bd50986078fb5f6acf1039ea492f1bf01f8c8f1ddd9018299fecfc73b97b9c78923c1a2c49f0beb8bc1b50ad3f7dab532000601a401c6d2c8e704000701a401dce1b703000901a401e69ff303000a01a401bbb5019793e70186e2ab5ab98928b8b918a1ef13000701a401d6cb02000601a4019d21dd1e0db906001a01a401a701000603ef01bb2bd709860790bdbff2e3039ee1e2eead01f8edeec29b0182adadd9c53ba0a0b4ab23c6c6d2cd0bececf0ef0ad5c2cbef31000601a701c79699a504000601a701adf6cd9504000901a701e9f88903000901a701c5feef0197aaa50186f6b15ab98928bebb18a5bd14000701a701d79102000601a701a721dd1e0dbb06001a01a701a501000503e9019b02000dc52be109860795e3afd09d03a195f2ded301faa6deb8e501838e998bbb3bcca2d6d523e0fb9ab30bf5d3de910addb9839135000601a401c9e8abdb04000601a401aef7e7eb04000801a40118fcb0f704000901a401c8d09101989adb0187dacf5ab98928dcc518b7c314000701a401d9ef02000501a40143d921dd1e0dc507001a01a4019a01000504fe010dcd2be90986079a81d5e7e503a38cb2d28b01fbbad1caed0183dbd5b3b33befbe8bdd23f68bd3eb0bfcd99bf90ae3e4c8f9320006019e01cbf6edd3040006019e01afdf96e3040009019e018b91cf030009019e01caddf90198f4d30188aae75ab98928f4cd18c5fb140007019e01dc87020006019e018121dd1e0dcd06001a019e019101010000000dd32bef098603a4c5a2c8d501fca9c7f8b3018495e2d1ad3c89f2d3c32485f7fef50c81fdaaa70ae8c59da732000601a101cdc1df8d04000701a101acd9fd5cb7fba507000501a101969a910d9aa3f307000501a101cca8a70199b88d0188e6f95ab9892986d318d0e514000701a101ddd902000601a1019f21dd1d0dd306001a01a1018b010100000e8502000dd92bf5098603a5fe92bf9f01fd98bea5f90184cfefefa73ca4a79ba92495e4a9ff0c87a1b8d50aeda5f1d507f8e7cc9703cf8cd0c702d2f7eedd01b0fa9d975ccfa9db30b5d8fb19a1a2d30d9dcf8d0694e68b03cdf2d50199fbc70189a38b5ab9892998d918dbcf720007019b01dfab020005019b0144bd21dd1d0dd9070019019b010e84010200000dff02000ddf2bfb098601fe87b4d3bf018589fd8da13cbedbe38f24a5d0d5890c8cc5c7830af286c68309daf6a2d703d0d7c281039ea7b69d01f8caedab7eddd7e943e4e2f925d584f712beb2a109d7c4ff04b3b6d102d28797019abf815ab98929aadf18e6b90cf5ef06e1d303e0fd01ec8b7bd5389b21dd1c0ddf0b9f0a830983038101e701a5694d372321150f0b07050301130dfe0102019f003b0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block23 (.nil))
      29 2229 0xc972ab3098620a091f5cedb13acf193af9d08e5edcecfd306b9d0b18fdf02f7a4c4eff101e195f68ff775f999a6e935ceaeb4c72095b5b9910adcbcbddb09d3c5f4db08cdcd8ccf039becd1c902ef99d9c501f78dfddf58000601b901b8abc125b8b5fb1483dda90abef3f705acd0ed02ee9fcf0188f6c970d7dd24d19721e89f15fdc127000701b901aaa502000501b9013cf31e89220c9707001901b901108b02000511f1010c9f2abb098620b5a9b4c4c313b9cc85f5f508ebd18ea9fb06bdeed7a7a702f99b84e3a901e2a9e9a1ff76c6d5cee135f1c9e9cf20aac5f2c90ae3c1fbc309d9f1bac308d3a0d597039dfb93c102f18af1dd01f8b0a5a757000501d60149e8c9f925d181e31490f1a10ac5e5ff05b092c502f090970189d0c170d7dd24e99f21e89f168bf928000701d601acbd02000601d6019b1e89220c9f06001a01d601fd01010000150d01010e1f0201170115010119170118011218000804c701f702000ca32abf098620bff593ffb713bff9bf99a108eec2ee978f06bffdeab38b02fa96a4dd8501e2f3e2eb8376edb3e2dd368397c49320b58e8fa50ae784dab709dd879db708d68ab9bb039f82b4bd02f283bde901f981b98b5a000601b90180d99525dda7d71497bb9d0ac99f8305b1f3b102f188bb0189fdbd70d7dd24f5a321e89f16939527000701b901adc902000601b901af1e89220ca306001a01b901f601000605f701ab2ac7098620d58cd2f59f13ccd4b1dff908f4a6adf1b706c49c90cad302fc8ce4d0bd01e487d5fd8b77baf08ad536a6b2f99b20ca9ec8dd0aee8a989f09e3b2e39f08dbde828303a190f6b502f3f4d68101faa3e0d356000601bc01b0f7cd25f5f3bf14a4cf950ad0918b05b5b58902f2f983018ad7b570d7dd258dab21e89f16a1cd27000701bc01afe102000601bc01d71e89220cab06001a01bc01e90100050a9801e302000caf2acb098620dfd8b2b09313d381eb83a508f7988ddecb06c6aba3d6b702fd8884ca9901e4d1cfc68f77e1ce9ed136b880d3df20d4e6e5b90af1ccf79309e6c8c69308dec7e6a703a29897b102f4eda28d01faf4f4b75a000501cc014ac986e9268299b314ab99910ad3ca8f05b795f502f3f1a7018b84b170d7dd2599af21e89f16a8e928000701cc01b0ed02000501cc013deb1e89220caf07001a01cc01e20102000011042c3202082902060b0401021200090aa2010fcd02000cbd2ad9098613e9a0f3beff0981a69d9cd106cde0a6bfd50380b7b4b49b01e6d4b985dd78e997e4c336f5d0d0cd20f9e3c9fb0afdf6c3a909f1d4e0a908e8ba85a503a5f1cae302f893acb701fd90f9d555000601b6019dbc8b26ad9e8914c29c830adfd1dd05bda8ef13000601b601a1e370d7dd25c3bd21e89f16c28b0e000701b601b4d702000601b601b11e89210cbd06001a01b601cc010200000fc702000cc12add098613efceace2ab098497fd89e506cfefb9cbb90381b2d4adf701e79eb2cee1798ff5f8bf37879eab912184abe6d70b81b9a29d09f4eac39d08eba3e9c903a6f8ebdf02f98bf8c301fde28db95a000601b301b5cba726b9c3fd14c8e5ff0ae38ae105bf89db13000501b3018ccedf70eec325cfc121e89f16c9a70f000701b301b5e302000601b301c51e89210cc106001a01b301c601000604a701c72ae3098613f992c2d7ad0988c2ccedc306d386969d8f0382ebc4a4c101e88da8fca779ca8396b937a1d2f2f721949891e10b86ddb0cb09f9cb97cb08efc2bfff03a8c3dd9902fac0ead501fedbeb8f50000601ba01d9e29126cbfceb14d2d4f90ae8a0a705c1dafd13000601ba01929971a4d525e1c721e89f16d4910e000801ba01b501000601ba01e321dd210cc706001a01ba01bd010103000701ba01bb02000cc92ae5098613fca99fa9830989fbbce48d06d48ddfe3810383a994a1af01e8b2a5e0e979ddb2a0b737aab9e0992199bca08f0b88bee08509fb96898508f0f7b29103a987add702fafd90db01ff84b58154000601ba01e5e9df26d28fe514d5f9f70ae9fce905c2cbb313000601ba01a8d771b6db25e7c921e89f16d7df0e000701ba01b7fb02000501ba013eed21dd210cc907001a01ba01ba01020000010700810fb502000ccd2ae909861482d6d8ccaf098ced9cd1a106d69cf2eee50384a4b49b8b01e8fc9fa9ed7a8490b4b337bc87badd21a484bceb0b8c81bef909feabebf908f3e196b503aa8eced302fbf5dce701ffd5c8e55e000501b3014bfdf8fb26deb5d914dcc3f30aedb5ed05c4ac9f14000501b3018dd5d371dae725f3cd21e89f16defb0f000701b301b98702000601b3018121dd210ccd06001a01b301b401020000000cd32aef0986148c9aeec1b1099197ecb4ff06d9b3cfc0bb0385dda491d501e9eb95d7b37abe9dd2ad37d6bc82c321b3f0e7f50b91a5cda70a838cc0a708f7ffeceb03abd9c08d02fdaacef90280cfa6bb57000601b601a28fe526f0eec714e6b2ed0af2cbb305c6fdc113000601b601998d7290f92685d321e89f16e9e50e000701b601bad902000601b6019f21dd210cd306001a01b601ab010100000fa902000cd52af10986148fb1cb93870992d0dcabc906dabb9986ad03869af48ec301ea9092bbf57ad1ccdcab37dfa2efe521b994f6a30b9386fce10a84d7b1e108f9b4defd03ac9d90cb02fde6f4ff0280f7f0ad5a000601db01ae97b326f781c114e9d7eb0af4a7f505c7edf713000601db01afcb72a2ff268bd521e89f16edb30e000701db01bb9f02000601db01a921dd210cd506001a01db01a80102000024161a080a1d0106121506160c0000000b053c1e020102230c01110404010e24000a01ba010cdb2af709861498f5e188890996fbac8fa706ddd1f5d8830387d3e4858d01eaff88e9bb7b8bd9faa537f9d7b7cb21c981a1ad0b98ab8b8f0a89b8868f08fdd3b5b303ade8828502ff9be7910281f1ce830191a18af14cd2ae9d2789baaf14f3c6e50af9bdbb05cabf9902d28797018ef38572d991269ddb21e89f16f89d0cf5ef06e1d303bcf101ec8b7bd53fc721dd210cdb0b9f0a830983038101e701a5694d372321150f0b07050301130f9f010101b000310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block24 (.nil))
      29 2313 0x50f9b010bbf29db09861eb78fc1bee312a189a7a5d508a6a791ee9b068b838d8cc702e28d85fa8901d4bb83c99f6fa581efc132cb80ecef1ead80c1a90a8f8095e3098de6f4e3088fb5eeb70384ccfca102dabccfbd01e994cac769fddc8945a5dcd923a9f48312f3828109f38d9f0585fea56f000501cf018199a167d9bd22c8bf21e89f14ded909b6d70683e703929d18000601cf01bb1e89220bbf06001a01cf01bb010100000d141320100437110101031000090be50111a502000bc929e509861ed1ccf0928512b0faf6be8308adc3c1bf8d0690a8fcea8102e4c195eaaf01d5f3f3bfe97085eda1b732f7838f991ec7b5898f0a97e783850995ddac850896bea99103879f8ed702dcea8ddb01eadfbc816ad9f8af45e282df23c8d2e51383baf709fbdbe9058ab0b373000601bb0189d768b3db22e6c921e89f14f0df09bef10683e70394fb17000601bb01ed1e89220bc906001a01bb01a40100050f8b01a102000bcb29e709861ed6f2dfefbf12b491d38fd908aefcb1b5d70691b0c6aff302e4fee5e79d01d698f0a4ab70999cabb532ffe9fcbb1eccd997bd0a99c8b2bf0997a89dbf0897f39ba30387e2df9502dda6b3e101eb8885f36aecb19d45ee8aad23cee5df1386dff509fdb8ab058ba0e972000601b901a09568c5e122eccb21e89f14f4ad09c0c30683e70395c117000501b90139f71e89220bcb07001a01b901a001000605e901cf29eb09861ee1bebfaab312babf8cb38508b1ee91a2eb0693bfd9bbd702e5fa85e0f901d6e2e9edaf70bffabfb13391b7d6ff1ed7a1b4990a9d8b91b3099abe80b3089adcffc70388ea809102de9effed01ebd999d756000601b9018699c923db8bd3138da9f10a80f1af058d81d513000601b901cd9168e9ed22f8cf21e89f14fbc909c3e70683e70396cd17000601b9018b1e89220bcf06001a01b9019701000605e901d129ed09861ee6e4af87ed12bdd5e984db08b3a78199b50694c7a381c902e6b7d5dde701d787e6d1f170d3a9c9af339a9ec4a11edcc5c2c70a9eecc0ed099c88f1ed089c91f1d90389add0cf02dedba5f301ec81e3c956000601bc0192a19723e19ecd1390ceef0a82cdf1058df28b13000501bc0182e3cf68fbf322fed121e89f14ff9709c5b90683e703979318000601bc01951e89220bd106001a01bc019301010000118b02000bd529f109861ef1b08ec2e112c483a2a88708b698e186c90696d6b68dad02e7b2f5d7c301d7d1e09af570fa87ddab33abec9ee51ee78ddfa30aa2af9fe1099f9ed4e1089efbd5fd038ab4f1cb02dfd3f1ff01ecd2f7ad60000601bb01aab0b323edc4c1139798eb0a8686f5058fd2f713000601bb0190cb699fff238ad521e89f1586b309c8dd0683e703989f17000601bb01a91e89220bd506001901bb01118a0102000010ff02000b29f709861f81a1dddb8f12cdc7b89d8908bac3b0eaa70699ed92df8302e8ebe5ce8d01d8c0d6c8bb71b494fba533c6a0e6cb1ef6fa8aad0aa7d3ae8f09a3ffa98f08a39aacb3038bffe38502e188e49101edccd58360000501b90146cec79d23fffdaf13a187e50a8b9cbb0592a49902d287970183d48569d691239cdb21e89f15919d09cdd30683e70399f131000501b9013ac71e89220bdb07001a01b901fe01020000000be72a8309861fa184fc8beb12e0cfe4878d08c398d0b1e306a09acc82af02ebddc5bba101da9ec3a3c772a8afb79933fb89f6971f96d2e0c10ab29bcaeb09adc0d1eb08abd7d99f038f95c5f902e3f2c8b501efc090af5d000601b90196f4f124a4ef8b13b4e5d90a95c7c70597c6dd02e2fc9f0184daf970d7dd23c0e721e89f15a6f109d7bf0683e7039d9530000601b901831e89220be706001a01b901e5010005088d010bf32a8f09861fc0e89abcc712f3d88ff19108cbedeff99f06a6c885a5db02eecfa5a8b501dbfcaffed3739cc9f38d34aff385e31fb6abb6d50abce3e7c709b781fac708b495868b0392aba8ed02e6dcacd901f1b3cbdb57000501d00147dfa2c524c9e0e713c8c3cd0a9ff2d3059ce9a102e5e58b0185e1ed70d7dd23e4f321e89f15bcc509e1ab0683e703a0b931000601d001bf1e89220bf306001a01d001cd01010000130531220b0d0c0a0f011810000905850110bf02000bfb2a9709861fd5ffd9b2af1380b382b7e908d1d1afd3c706aae6abbda302f0c5e59bed01dd90a390db73ea869b8534d38ebaeb1fcbbbf08d0ac3e9a5af09bdadc0af08b9e8ced30394b9eae502e8cdc4f101f2d5f3a35b000601e9018fc0fd24e2accf13d5d7c50aa6e4db05a0aaf902e7d5d30186bbe570d7dd23fcfb21e89f15cafd09e7f30683e703a2d130000501e9013be71e89220bfb07001a01e901be0102000004020118080424131d0b1a0902010e0000000d09020310381402010a0f170113040210280007039f01010700810000000c872aa309861ff5e2f7e38b1393bbaea1ed08daa6cf9b8306b193e4e0cf02f3b7c5898101deee8febe774dea0d6f93587f7cab71feb94c6a10aceb1c28b09c6eee98b08c2a5fbbf0397cfcdd902ebb7a99501f4c9aecf5e000601bc01d7eed125879eab13e9b5b90ab18fe705a5cdbd02eabebf0187c2d970d7dd24a18721e89f15e0d127000701bc01a5f501d2bf6ea13ca31e89220c870e001a01bc01a701010000109d02000c8d2aa909862085d4c6fbb9139cffc496ef08ded19efee106b4aac1b2a502f4f0b4ffcb01dfdd8699ad7598adf4f335a2ac929d1ffb80f1ab0ad3d5d0b909cbcfbdb908c6c4d1f503999abf9302ecec9ba701f5c38ca560000501df0148fc85bb2599d79913f3a4b30ab6a5ad05a89edf02ebf2f50188869370d7dd24b38d21e89f15ebbb28000701df01a7c702000601df01c11e89220c8d06001a01df019c0102000011041306410602011602250c0c0000000918021b1e12240f0e0205010c22000a01c0010c912aad09862090a0a6b6ad13a3acfdba9b08e1c2feebf506b6b9d4be8902f5ebd4f9a701e0a6ffe2b175bf8c88ef35b3f9ece12085c98e870ad798afad09cee5a0ad08c9aeb699039aa1e08f02ede4e7b301f694a0890191a18af1499494d725a5fd8d13f9eeaf0ab9deb105a9ffcb02eceb990188b38f70d7dd24bf9121e89f15f2d70cf5ef06e1d303a8d301ec8b7bd53cd51e89220c910b9f0a830983038101e701a5694d372321150f0b07050301131095010101b600310101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 161 0xfad0200050601ab020100000fa10207010701010101010429020118752f040c010b0114050200000f2200065c01f70100050601ef0100050601eb0100050601e90100050601cb0100050601c50100050601c30100050601b70100052001a9020413051420220401011817010d010306010112050200000ea71b000506019b01000506019301000506018d010005060187020100000e8102010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block26 (.nil))
      37 213 0x11010005610111810200050601e70100050601cf0100053501c1022436160218110501070b030301010e0510bf0203000010a90210030306042c183015020e0902010e2a00051a019f0201000010970206032a020418150a01350a020c05020000108d1b00050601ff0100052701f9021a030501191818130202010b0c0111070c020102070116050ff71c00052901eb0100050601e50100052301cf021302020101011004450501011e1e0702020212050fcd020300000fc91e00050601bf0100050601bb020100000fb502010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1439,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 159 0xfad0200050601ab020100000fa1020c0d02020714101a1a020101300907010501010114050200000f2200065a01f90100050601f10100050601eb0100050601e90100050601cb0100050601c50100050601c30100050601b70100051e01a9020b0604090e04180e1f010101390e010110050200000ea719000506019d01000506019301000506018d010005060187020100000e8102010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1439,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block28 (.nil))
      37 258 0x110100057c0111810200050601e90100050601d10100054e01c10207070304030642163001011104010201100510bf0203000010ab020a111f190e08010108091f0611020e0510a902010a0d273400051e012e03020708050101011205040000109f0201000010990216280a13020101012d05070807010e05020000108d2c00050601ff0100051b01f9020a260c1c030230060e080a050ff71000052501eb0100050601e50100051f01cf0218300b07180a13010212020101010e050fcd1400052301c90100050601bf020100000fbd02072c0425020816031c0c01080c050fbb020300000fb7020f03031c22021624190114050c050fb502033100490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block25 (.cons rankEight1155Head1283component_02Block27 (.nil)))
      18 848 0x11f702080201140501180e6810030502121e0d0b01120502000011ed1c00050601e90100050601db0100053601bf0204013a0c5f100204054a0a0511bd1000051b01a7020e0901180c2d0f230d02020b02050102100511a50203000011a31c000506019b0201000011950208000f06ae011206a0010c1a072e0203130518180c01060102010101120000000a1817220a030119170c0307010101011027000a05e7010ba729c309861df7c984ddab11faf8cfd1cd0894fcd2dfa305fea89ac5ef02dca9c69fe101d0ffaa93876dbcccf7d931e1aecdd71dedcf958109f9efdcab08fae4a3ab07febb94df02fea1b6b902d4e986f501e5add3ef68a0b1e1449581b122e090cb12cbc69909deb78704fbb99d6f000501b7018bb96680f52280a721e89f14b3b109a2ff0683e7038bd517000601b701c31e89220ba706001a01b701f501000504a9010bab29c709861e8294e4989f1281a688f4f90897eeb2ccb70680b7add1d302dda4e699bd01d1c9a3dc8b6de3ab8bd531f2fca89b1df897b1dd09fdb2bb9f08fdfa869f0881a4f98302ffa8d7b502d5e1d38101e5fee7d368c5a3bd44ad90cd22ecb6bf12d2909509e1f08b04fd9a896f000501ba01b8b566a581228cab21e89f14bacd09a6a30683e7038ce117000601ba01d71e89220bab06001a01ba01eb0101000011e702000bad29c909861e87bad3f5d91284bce5c6cf0899a7a2c3810681bef797c502dde2b696ab01d1eea0c0cd6df6da95d331fbe395bd1dfdbbc08b09ff93ead908ffc4f7d90882d9eb9502ffeca7f302d69df98701e6a7b1c568d7dcab44b9989b22f2c9b912d5b59309e3cccd04fe8abf02d287977fcef366b7872292ad21e89f14be9b09a7f50683e7038da70194000601b801e11e89220bad06001a01b801e601020000000bb329cf09861e97aca38e87128e80fbbbd1089dd1f2a6df0684d5d3e99b02df9ba68cf501d2dd96ee936eb0e7b3cd329697dda31e8da7eb950a84b7f9870984a5cc870886f8c1cb0381b799ad02d7d2eb9901e7a18f9b698f86f544ddaf85238582a712dfa48d09e8e2930580dbe102d28797018092ad66ed9922a4b321e89f14c98509aceb0683e7038ef901d2bf6ea138ff1e89220bb30b9f0a830983038101e701a5694d372321150f0b070503011311d7010101bb00110101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block31 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block22 (.cons rankEight1155Head1283component_02Block14 (.cons hcut01 (.cons rankEight1155Head1283component_02Block4 (.cons rankEight1155Head1283component_02Block3 (.cons rankEight1155Head1283component_02Block6 (.nil)))))))
      18 78 0x94101192906010e07032907090e020c0d002b450111b902000521019d020a0e090e1801153201020c04030102011005119b0203000011870201000011830201000010fb02012a00210101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2141 0xe0b0d2707110301030119130401140103011213000701e5010ef902000cff2b95098614c78cd6e4d309abfa9096bd06ed849cf6f1038ed3b087bf01ef98b6b7d97da596b5c738f9d081892295e39a9f0bb1f6b3b50aa0bcccb509978bbbf703b5beeee70387d993fd0286bfa8f177a8b5bf59000501e401bff3c703000901e4018b90f103000601e401b9e7759dfd2789ff21d69917b9990e000701e401c6dd02000501e40140fb21cb210cff07001a01e401f801020000150321010e2d01012f02020d04010302100000000b0b1a032808120201010101140416020c0b0101142e000b05e601832b99098614cdb6ddf68709aeeaaad8c906ef929fa7ad038fce8e9dc301efe288c4f57dcbdff3ab398b94a8e522a0a5e5a30bb5b7a1e10aa3d0d6e10999f5a09b03b6c5c7cb0388d1e08902879091ad77cd93c354000501b501cbb9ab03000901b5018cd9ad03000601b501e6cb75c28927968321d69917c0b50e000701b501c7e902000601b5018f21cb210d8306001a01b501f30100050c9801f102000d852b9b098614d0cbe1bee109b0a2b7f9cf06f099a0bfcb03908bbda8c501f086f1cbc37ddf84d29d3993f6bcd322a5c78ae50bb797d8f70aa59adbf7099baa92ad03b788f3fd03898e868f0287b8c5cb77dfc2c55800050dae01d19c9d0300080dae01058dbdcb0400050dae0191fcfd75d48f279c8521d69917c4830f000701ac01c8af02000501ac01419921cb210d8507001a01ac01f00100050c8a01d302000d9d2bb3098609c1c3d7869706fcedaee2b30395ebf2acdd01f3c0de9aeb7fc6bdc4f539fd90aafb22e4d6ccfd0bcc9ceeff0ab89399ff3a000601a901bdb188d504000601a901bef0bac904000901a901a5caf903000901a901bc9cff019489d50184c9d75ab98927e49d17efab14000701a901cef702000601a9019121cb1f0d9d06001a01a901d20100060bff01a12bb7098609c4b3f1c8a306fefbb192ef0396e6d0c2e101f48ab0a8877fed8782d93a8ed4d2d722ef9998810bcfddddab0abba7a4ab36000701d401b7e1b903000701d401a6d4cf03000901d401acf7ad03000a01d401a3ab0194b6b90184f1e35ab98927f0a117f6c713000801d4018301000601d401a521cb1f0da106001a01d401cd010100001202050203220e080223033c0a010101100000001d02140910350201181815040c26000a0bd1010da32bb9098609c5ebfee9a9078082b2ab8d0397a3ffcde301f4af99aed5018080abe1cb3a97b6e6c522f4babdc30bd1be94c10abcf1a9c138000601aa01befb8deb04000601aa01abc0c0ad04000901aa01b0cdc703000901aa01bde6c10194cceb018585e95ab98927f6a317fa9514000701aa01d0c902000601aa01af21cb1f0da306001a01aa01cb01000601aa01ad2bc3098609cd84c18ec70785a5b8a4a30399d6eb84ed01f5e7a6cfdb0180e0e3bc853ac3a1c9eb238ee0f98d0bdaa0a8af0ac4e3c3af37000601a401c1cbebe504000601a401acc1db8304000901a401c2fcc903000901a401c0b6af0195bce50185ea875ab9892894ad188c9b14000701a401d3a702000501a40142e121cb1f0dad07001a01a401bf01000601a401b92bcf0986078bcfbfb5d7039cc785c6f901f7c49cf7af0181d4bff5b13af7eec0ff23aea8da990be4e2f3b30ace9fe2b331000601a401c4dff69104000701a401dce1b703000901a401d981e503000901a401c3c9b30196c3910186e2ab5ab98928b8b918a1ef14000701a401d6cb02000601a4019d21cb1e0db906001a01a401b101000601a401bb2bd10986078cd6c0cdf5039d84b4d1fb01f7e985fdfd0181e7e4d4a33b80d0d4ed23b3c9ffdb0be6c3aac90acfe9e7c931000601a401c5a3a2c304000601a401adf6cd9504000901a401dcd7ff03000901a401c48cc90196d9c30186f6b15ab98928bebb18a5bd14000701a401d79102000601a401a721cb1e0dbb06001a01a401af01000601a401c52bdb09860791f9c6c78b039fb7a0898501f9a1939f830182c89caedd3bacbbb89323cdf0bba50befa5beb70ad7dc81b731000601a401c7f480bd04000601a401aef7e7eb04000901a401ef878103000901a401c6dcb70197c9bd0187dacf5ab98928dcc518b7c314000701a401d9ef02000501a40143d921cb1e0dc507001a01a401a3010005058a010dcd2be30986079695cba88303a1acdcb58d01fab4b7b9bb018395afaaa53bcfc487cb23e2f5d1ad0bf6a79b8f0ade84968f32000601a701ca81b28504000601a701afdf96e304000801a70118fddfe904000901a701c8e98f0198a3850188aae75ab98928f4cd18c5fb14000701a701dc8702000601a7018121cb1e0dcd06001a01a7019b010100000e9502000dd32be909860799aacef0dd03a2e4e9d69301fba2f2cda50183cf9dc6fb3be9eac39523f2d9c1f30bfbc8c0d10ae2e2a5d107f4c8f5e103cbcbb79b02d1c2fccb01b0acd9fd5c86d0c3309bed9d1988e2b70d939de50691c18d03cab2d10198e69b0188e6f95ab9892986d318d0e578000701a101ddd902000501a101449f21cb1e0dd307001a01a10194010200000e8f02000dd92bef098603a49cf6f79901fc91ade18f0184898be3d13c8490fedf2482bdb2b90c80e9e6930ae7c0b59309d6d7cca103cd95bcb1039cf2c48b01f7dea8ed7de2f9994d0005019e01c4cc81030012019e01a9b15ab9892998d918dbcf0b0007019e01dfab02000b019e01d901001a019e018e01020000000ddf2bf5098603a5d584989f01fcffe8f4f90184c2fa80a73c9eb7baa92492a1a2ff0c868b8bd50aec9ec4d509daf6a2d703cedfc1c7039ea7b69d01f8caedab7e9a869f43c0cc8f25d584f712b4c3a709d2afb904b189f702d0d2e10199ecc75ab98929aadf18e6b90cf5ef06de8503e0fd01eb8d7b9337fd21cb1d0ddf0b990a830983038101e701a5694d372321150f0b07050301130e87010101a100330101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block32 (.nil))
      32 2687 0x603010101180a0e17015f0a0d0230191000080be80110a302000c912aa709861fff8dc9c9fb13998892c5fd08dcecb6fcf306b382dbc1ff02f4a492a9d101dfafa4cc977580b1d2c93597b9bce71ff4bc8af10ad1bed8fb09c9d4affb08c9aeb6990398c6e5a902ede4e7b301f590efff5b000601b9019494d72592899b13f9eeaf0ab9deb105a793cd02eceb990187eaa9709bcb24bf9121d69915f2d727000701b901a8d302000601b901d51e89220c9106001a01b901a20100060be201972aad0986208ef6dbb5bd13a2c79da08b08e194dee08506b697df8ad902f5dc9fcad701e09ddfe08175ba9fef9f35b1dff8b120849ffbb70ad6dffebd09ceb2bfbd08cdcd8ccf039a90eabf02ef99d9c501f68a8cd956000601b901b8abc125a4b89d1483dda90abef3f705a9e3bb02ee9fcf0188adbf709bcb24d19721d69915fdc127000701b901aaa502000501b9013cf31e89220c9707001a01b901970100060bdc019f2ab5098620a482f39a9513af9babc2f308e6f593e49d06bab3e3ebd102f7d1dbf6df01e1b183fab97687b2eae735d4e8c7e92099a591bf0adde1db9509d4dad49508d3a0d597039c9e9c8702f18af1dd01f7abddd156000501bc0149e8c9f925bcf6f51490f1a10ac5e5ff05ada3a302f0909701898787709bcb24e99f21d699168bf928000701bc01acbd02000601bc019b1e89220c9f06001a01bc018901010000108302000ca32ab9098620aec8ff8cc113b5c5b2d4a708e9e5aea6a906bcc1e69c8d02f8ccba8ce301e1fad687d576adfca8cb35e6acefc520a3e7dcc30ae1a2c9c109d7eedec108d68ab9bb039da4f4eb02f283bde901f7fcc68d60000601bd0180d99525c996a11497bb9d0ac99f8305af839702f188bb0189b3eb709bcb24f5a321d69916939527000701bd01adc902000601bd01af1e89220ca306001901bd01108202000a04af01ab2ac1098620c3d596f19913c299c0f78f08efc5e3aac106c0ddeafd8502fac1f6b8eb01e38dfaa28d76fb8fa4933689b5befd20b8ecf2cb0ae8a4a69909de96f39908dbde8283039fb2a6b302f3f4d68101f99e978556000601bc01b0f7cd25e1d4f914a4cf950ad0918b05b2c2ff13000601bc018db3709bcb258dab21d69916a1cd0e000701bc01afe102000601bc01d71e89220cab06001a01bc01f501000508dd01ef02000caf2ac5098620ce9ba2e3c513c8c3c888c308f2b5fdeccd06c2ebedadc102fbbcd4ceef01e3d7ccafa977a1d8e1f7369af9e6d920c3afbdcf0aebe594c509e1aafdc508dec7e6a703a0b8ff9702f4eda28d01f9eeffc15a000501b6014ac986e925edf4a514ab99910ad3ca8f05b4a2f314000501b6018aba97709bcb2599af21d69916a8e90f000701b601b0ed02000501b6013deb1e89220caf07001a01b601ee0100050cfa01d902000cbd2ad3098613ded6e185b908fcbedad3f706ca9cf5d79302feea9e9bfd01e5d9abddcb78a8d9fa9536d8a8f1db20e898c49d0af88896df09ecb1a1df08e8ba85a503a490b5f502f893acb701fc89ed9354000601b7019dbc8b2698e1ff14c29c830adfd1dd05bab2c913000501b7018bd6f570cab725c3bd21d69916c28b0f000701b701b4d702000601b701b121cb210cbd06001a01b701d80100080a8a01000cc12ad7098613e580e896ed08ffaef5968306ccaaf887cf02ffe4fcb28101e6a2fdeae778cfa3b7f936e9ed99b720f2db8fa10afbc9858b09efc5ac8b08eba3e9c903a5978ed902f98bf8c301fcdad5cf52000601ce01b5cba726a581ab14c8e5ff0ae38ae105bc92bd13000601ce0183d970eec325cfc121d69916c9a70e000701ce01b5e302000601ce01c521cb210cc106001a01ce01d10101000003141b190e03020201010a0f18110404101600070baf010fc902000cc72add098613eebff2f0fb0983d79cf99506cfbffbd0a903819d89d38701e791b8fed1798991d4cf378493d5812182beffe70b80eaaacd09f4a3bbcd08efc2bfff03a6e193ef02fac0ead501fdd3f2a955000601b301d9e29126b7b0ad14d2d4f90ae8a0a705bee2ab13000601b301c6ef71a4d525e1c721d69916d4910e000801b301b501000601b301e321cb210cc706001a01b301c8010006049c01c92adf098613f1d4f6b9d509858faa9a9b06d0c6fce8c70381dab8de8901e7b6a2859f799cb6b3c1378cf5e8ef2187e0a5a90b82cae1e309f5edc0e308f0f7b29103a7a4c0a102fafd90db01fdfca6c750000601b301e5e9df26bdc08314d5f9f70ae9fce905bfd2a513000501b3018cdda171b6db25e7c921d69916d7df0f000701b301b7fb02000501b3013eed21cb210cc907001a01b301c501010000000ccd2ae3098613f7fefdcb890987ffc4dca706d2d4ff99830382d596f48d01e7fff492bb79c2fff1a5379eba90cb2192a2f0ad0b868bd08f09f981cb8f08f3e196b503a8ab998502fbf5dce701fecd8f8357000501b6014bfdf8fb26c9dfaf14dcc3f30aedb5ed05c1b29914000601b6018a8571dae725f3cd21d69916defb0e000701b601b98702000601b6018121cb210ccd06001a01b601bf01000502e901b702000cd32ae909861481be88a597098ca7ecbfb906d5ea82e1dd03848da4959301e8eeafa6a579fcee8dfb37b8e0cc9521a286e0f30b8bacf5d109fddfdad108f7ffeceb03a9f59e9b02fdaacef901ffc6abdd54000601b301a28fe526dc8eb114e6b2ed0af2cbb305c4828713000601b301cd9b7290f92685d321d69916e9e50e000701b301bad902000601b3019f21cb210cd306001a01b301b601000505d8010cd52aeb09861484d38bedf1098ddff9e0bf06d6f183f9fb0384cad3a09501e99398acf37a9092eced37c1c2e08321a7a886b50b8d8dace709ffa9dfe708f9b4defd03aab8cacd02fde6f4ff01ffeedffb51000601b601ae97b326e29e8714e9d7eb0af4a7f505c4f28113000501b6018de3cd72a2ff268bd521d69916edb30f000701b601bb9f02000601b601a921cb210cd506001a01b601b3010100000fab02000cdb2af10986148e9296c7ff099288a1c3d106da8687c2d5038682e0c19b01ea81d3c0dd7aca8189c337dbe99bcd21b78bf6fb0b92aed2a90a8487efa908fdd3b5b303ac82cfe302ff9be7910280e7fcd55a000501ba014cd2ae9d26f4cd8914f3c6e50af9bdbb05c7c1ef14000501ba018ea6e372d991269ddb21d69916f89d0f000701ba01bcf102000601ba01c721cb210cdb06001a01ba01aa01020000010700810f9d02000ce52afb0986149dfba8b3c10999a0e3e8ef06dfa98dbbeb0388b5cbf8a501ebb9e0e1e37baab8e3fd3887d3fef321d1b2b2c50b9b90e6970a8bfa89970984dbf08d03aed3addd0381c9a5af0282b281eb0190d3c7d74d8ed4a327939bb71583ffdb0b828c8505cbf1d177000501b5018f96dd73b3af26bbe521d699178aa30f000701b501bfcf02000501b5013ff921cb210ce507001a01b5019c010200000f8102000cf92b8f098614bdcdcc8ac509a7d1e8b3ab06e9ef99ae97038d9ba2e6b901eea9fba3ef7ceba898f138dfa9c5bf2285ffa9d90bacd58df30a9bdebcf30992ece5c103b3f4e9d10386a4a1eb0285c68c9776f1a8b943c0cc8f25aecaf112b4c3a709d2afb90588e49702d0d2e10190f6d174e7eb26f7f921d69917aeaf0cf5ef06de8503c58b01eb8d7b9340dd21cb210cf90b990a830983038101e701a5694d372321150f0b07050301130f80010201b8003d0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block33 (.nil))
      29 2302 0x107008111e702000bb329c909861e879eb28af11284abeaecf708999fc7ebd90681b9a3cefd02dddfeda3f301d1ecdb95c56df5f2e6db31fbb497b51dfd9fa7d309ff8ab7f108ffbcbcf10886f8c1cb02ffe9befb02d7d2eb9901e6a5d8fd68d6f9f344ddaf8522f2a8d112dfa48d09e8e29304fe85e702d0d2e17fcdfb66ed9922a4b321d69914c98509aceb0683e7038ef90193000501cf0138ff1e89220bb307001a01cf01e6010200000805210f2b052d021501020211000804d90111cb02000bbf29d509861ea6f0d5e1f51297aa80a19308a1f097b1fd0687e3aae0b102e0d087e5ff01d3c9d1bd996ee9cfa08732b0818ec91e9ce788df0a89cd82f50988f8dbf5088fb5eeb70382fdc9a702dabccfbd01e89892b169c593ff45a5dcd9239786d512f3828109f38d9f0583a5c373000501b80180d4a767d9bd22c8bf21d69914ded909b6d70683e703929d18000601b801bb1e89220bbf06001a01b801ca01000607ce01c929df09861ec19ff3bfe312a793928cd508a988d9d79b068d86b0d9c702e382f39d8901d581dede9f6fca86fac132dbebf1ef1eb78dc4a90a92af96e30990eaf5e30896bea9910385cea7a102dcea8ddb01e9e297c76aa0ff8945e282df23b5d5831383baf709fbdbe90587d5a56e000601bc01c4a168b3db22e6c921d69914f0df09bef10683e70394fb17000601bc01ed1e89220bc906001a01bc01b301000504da01af02000bcb29e109861ec6c2f9b8f912aaa895d5af08aac0e6f8a1068e8db1f1e502e3c0a2a88b01d5a6c7e4ed6fddabd9b332e4ce85dd1ebcaee9eb0a948fcdf90992b4faf90897f39ba3038691d3d302dda6b3e101ea8acbe55a000501e50145ee8aad23bbe4d91386dff509fdb8ab0588c59f14000501e50181dad368c5e122eccb21d69914f4ad09c0c30683e70395c118000501e50139f71e89220bcb07001a01e501ae010200001b020402011818180a020c1602180d02040612000000070603132214640c031b2c0b0c28000a0c80010bcf29e509861ed18985aba512b0d29ce6e308adb181baad06909bb4a2a102e4bb80be8f01d5f099f2897083f5979732f692adb91ec6f1b4ef0a97d0bca50995c985a5089adcffc7038798acb702de9effed01eadbb4a157000601b9018699c923c88485138da9f10a80f1af058aa59313000601b90187b768e9ed22f8cf21d69914fbc909c3e70683e70396cd17000601b9018b1e89220bcf06001a01b901a50100050c80010bd129e709861ed6ac8ba4bb12b3e7a0afbd08aee98edbb30691a2b5babf02e4f8afc99101d69582f8d7709799f68932fef4c1a71ecc92dab10a99b0f3bb0997938abb089c91f1d90387dbd8e902dedba5f301eb83e8bf57000601bc0192a19723ce93db1390ceef0a82cdf1058b958d13000601bc019de968fbf322fed121d69914ff9709c5b90683e703979317000601bc01951e89220bd106001a01bc01a101010000119902000bd529eb09861ee0f29796e712ba91a7c0f108b1d9a99dbf0693b0b7eafb02e5f38ddf9501d6ded585f370bde3b3ed3390b8e9831ed6d5a5b50a9cf1e1e7099aa794e7089efbd5fd0388e2b1cd02dfd3f1ff01ebd4d0fb60000601b901aab0b323dab387139798eb0a8686f5058cf58102d0d2e10182cacd699fff238ad521d6991586b309c8dd0683e703989f30000601b901a91e89220bd506001a01b9019801000604b101db29f109861ef0dba982a912c3d0b29aff08b681d180d10696c5bbb3d502e7ab9b809b01d7cd9099dd70f7d1d0c333aadfa4cd1ee6b995fb0aa29387a9099f85a4a908a39aacb3038aacb6e302e188e49101eccdedd556000501bc0146cec79d23ece28913a187e50a8b9cbb058fc4ef02e093b301838de3709bcb239cdb21d69915919d09cdd30683e70399f131000501bc013ac71e89220bdb07001901bc01118b02000504b101f302000be729fd09861f90adccd9ad12d6cec7cf9b08bed2a0c6f5069cefc2c58902ea9bb5c2a701d9aa86c1b171ebae89ef33dfac9be11f8680f7870aacd5d2ad09a8c1c3ad08abd7d99f038dc0c18f02e3f2c8b501eec0a7895a000601bc0196f4f12491c08d13b4e5d90a95c7c70594e4cb02e2fc9f0184948f709bcb23c0e721d69915a6f109d7bf0683e7039d9530000601bc01831e89220be706001a01bc01f20102000010db02000bf32a8909861faffff0b0b112e9ccdd83b708c7a2f08d9906a399c9d6bd02ed8bd084b301db86fce98572df8ac39b3493f992f51fa5c8d8930ab7989db109b1fde2b108b495868b0390d4cbbb02e6dcacd901f0b2e0bd60000501b90147dfa2c524b69e9113c8c3cd0a9ff2d3059a84a702e5e58b01859abb709bcb23e4f321d69915bcc509e1ab0683e703a0b931000601b901bf1e89220bf306001a01b901da01020000000bfb2a9109861fc58c88958912f6a0eba69f08cd83a591b106a7b5ceb7b502ef818cb0bb01dc9aa183bd73ac9dbee334b781e2ad1fbacdee9b0abe99fa8909b8a5f78908b9e8ced30392e1fd8302e8cdc4f101f1d4b1b55d000601bc018fc0fd24cedce913d5d7c50aa6e4db059dc48f02e7d5d30185f483709bcb23fcfb21d69915cafd27000701bc01a2d101d2bf6ea13be71e89220bfb0e001a01bc01cb0101000010b502000c872a9d09861fe4deabec8d13899f80dabb08d5d3f4d7d506addfd5c8e902f1f1a6f2c701ddf797ab91749ff9f88f34ebced9c11fda95cfa70ac8dcc58d09c1e2968d08c2a5fbbf0395f687af02ebb7a99501f3c6eae960000601e501d7eed124f3baed13e9b5b90ab18fe705a2e3eb02eabebf0186faaf709bcb24a18721d69915e0d127000701e501a5f502000601e501a31e89220c8706001a01e501b401020000480b0802190213080903010305010e0000000503110430130302052802010f0701021028000a01c0010c8d2aa309861ff4c7bdd7cf1392de8bb4c908d9fc9cbae706b0f4d991c302f3a9b493cd01dee5d2befb74d9e894e53585f5958b1fe9f9bfed0acdfdeacf09c6c0a5cf08c6c4d1f50397c08cc502ecec9ba701f4c087c30190d3c7d748fc85bb2585e9ef13f3a4b30ab6a5ad05a5b3d902ebf2f50187bdc5709bcb24b38d21d69915ebbb0cf5ef06de8503a7c701eb8d7b933cc11e89220c8d0b990a830983038101e701a5694d372321150f0b070503011310a9010101b600310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xfb90200050601b50100050601ad020100000f9f0210140426350114270a040a050f9d020300000f831c00053301fb02030302063107050c60063a0818010e050ef9020300000ef5021604063b021d1809040602040c2800052c01f30100050601d50100050601cf0100052001cd021501011909131d030401040330031201010212050200000ec11b00050601b30100050601b10100050601a501000506019d01000506019701000506018f020100000e8902010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block35 (.nil))
      37 164 0x119b02010000118f0800050601f50100050601dd0100050601cd0100050601b70100052f01ab02141d140b0a05022f010d04080c0502000010a5020d0718207015291110020a0510a30203000010992a000506018b0201000010850700050601f70100050601f10100050601db0100050601d30100052101cb0205010811390305191b0309050305010210050fc9020300000fc7020100000fc102012400490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1433,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0xfb90200050601b50100050601ad020100000f9f02020407161e7b0e03182803060c050f9d020300000f831e00053d01fb02381305290401010108100b0b02030a03080112050ef9020300000ef5027103011b04100416020d04072d0309080404123200052801f30100050601d50100050601cf0100051c01cd020c190411171702020139040407010e050200000ec11700050601b30100050601b10100050601a701000506019d010005060197010005060191020100000e8902010900430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1433,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block37 (.nil))
      37 189 0x110100055701118f0200050601f50100050601dd0100050601cd0100050601b70100053901ad020c0d05012e032f07290a07030e0005010101120502000010a502110404320719050a0101162f01030e0510a302030000109b21000506018d0201000010850700050601f70100050601f10100050601db0100053601d502100107290810161a15010d0508010e050fd31400051701cb023416210a37020803010305030c050fc9020300000fc7020100000fc102012000490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block34 (.cons rankEight1155Head1283component_02Block36 (.nil)))
      20 901 0x129d020100001287020b040a181107171713071a1301030e0512851b00054301fd0100051e01f9020f0407021602600b0d0c010103060101101300054701e90100052501cd020b06011812051913020101190a0706010c0b0101140511cb0203000011b52000050601b10201000011a902120716130211021b073006070b010e0502000011a302011f001b01010b04f3019f29b509861dd2bff6cf9511e4d9c795f30cda9bb2eb89088aeec3a19d05f6f397dcd102d8fa96b5df01cefcc0d3b96cb583b1e731a3ded0e91dc8d2b0bf09edc6909508efd8899507f8e7cc9702fac8838702d2f7eedd01e391ced1679fa3df43e4e2f922b58bf512beb2a109d7c4ff04f5a6a302d0d2e17dee8765b8dd21e89f21d69914a4f9099cb70683e70389bd0190000601d6019b1e89230b9f06001a01d60199010100000e08010c03081a2f011818020a02070410160005039c01010700810000128502000ba729bd09861de7cc8eb3ed11f1add5b8db0890cef8a5b505fb8f9cbdc902daefd2e1e701d08fe4edf16d8296adaf31c6e7a0a11dddd7c6c709f4c7eced08f6809ded07febb94df02fcd5b4cf02d4e986f501e4b39fc967e8dfe7449581b122cdcacd12cbc69909deb78704f8e68b79000501ba01c7cf6680f52280a721d69914b3b109a2ff0683e7038bd517000601ba01c31e89220ba706001901ba0112840102000011fb02000bab29c109861df2929aa69911f7d7dcca8f0893bf92e7c105fd9d9eee8502dbeab0f7eb01d0d9b6fb8d6da8dfeb9331d8abc7fd1de89a91cb09f888db9908f994a8990881a4f98302fddc8db302d5e1d38101e5848885688dbdeb44ad90cd22d9e9f912d2909509e1f08b04fac5ff02d0d2e17ef4b366a581228cab21d69914bacd09a6a30683e7038ce10195000601dd01d71e89220bab06001a01dd01fa0102000006011a19180b0818111701010b010e00000010041403230e48090d040a22000a01be010bad29c309861df7b5a09faf11faece092e90894f7a088c705fea4a086a302dca7e082ed01d0fea081db6dbc84ca8531e18ddbeb1dedbbb78d09f9e992af08fadeadaf0882d9eb9502fe9fb9e502d69df98701e5acbca3689feced44b9989b22dff9cf12d5b59309e3cccd04fbb5f902d0d2e17f8ae566b7872292ad21d69914be9b09a7f50683e7038da701d2bf6ea138e11e89220bad0b990a830983038101e701a5694d372321150f0b070503011311f5010101b400110101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block39 (.cons rankEight1155Head1283component_02Block38 (.nil)))
      20 184 0x129d0201000012890204021815020e02011f18011107190e05128702012f0325040601101702060109100e0512850205000011fd3400055001f9021f192509120104181d070f010c0f00056001eb020e081a180d08020b0e18150201160201100511e91600051b01cd020c0b1b100104030a06081533020d0604100511cb0203000011b71c00050601b10201000011a90220180a0e0c0c0d02021f170102040304030105010101160502000011a502012700250101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2521 0xce52af709861496ddf8c09d0995fc93eed306dcf4d2eadf0387a9b1a4f101eae5d0e2f77afeb0b3e937f3d097c721c5b08e910b979084db0a88acbbdb0984dbf08d03adb9bec90381c9a5af0281d5d8df01909ff09b4d8ed4a327859cfb1583ffdb0b828c8505c9f1ed6b000501b5018ee3c973b3af26bbe521ca95178aa30f000701b501bfcf02000501b5013ff921bf210ce507001a01b501a3010100000f8902000cf92b8b098614b6a4f5869109a4a886d49f06e7b6fcacdb038c8dacf1b501edd4e7ddd37cbedaf48d38cb86b4e321f9ea9fd50ba8ce8ac70a988b9dc70992ece5c103b2d989ed0386a4a1eb0284e8d2db76c6ebb55e000501b201a19e8d03000901b20188e49703000501b20190c2ed74e7eb26f7f921ca9517aeaf0f000701b201c58b02000601b201dd21bf210cf906001901b2010f8802000504a0010cff2b91098614bfe0cdcea709a8cee98ca906eacaef9a8d038dc4f8aee301eec2fbb5d57cf8b4bacb38e5a3bdc52289c8bec30badedbfc10a9ce7d4c109978bbbf703b4a2c6eb0387d993fd0285e1c48d76fde4e355000501b501b2c0cb03000901b5018b90f103000601b50185eb759dfd2789ff21ca9517b9990e000701b501c6dd02000501b50140fb21bf210cff07001a01b501ff0100050aeb01fb02000d832b95098614c688b3a98b09abbe80878506ecd8918dd9038ebfaad7d701ef8cb39b817d9ef0949f38f6e1c3b1229487a8b70bb1ad8dbd0a9ffacebd0999f5a09b03b5a8efbf0388d1e0890286b28fd977a2b5d758000501b901be829f03000901b9018cd9ad03000601b901b2bf75c28927968321ca9517c0b50e000701b901c7e902000601b9018f21bf210d8306001a01b901fa010203000702e201f902000d852b97098614c99ca696bd09acf5cbc4b306eddee287bf038efcc3ec9101efb18f8dd77db28e818938ffc0c6a72299a6ddb10bb38cf4bb0aa1c48bbb099baa92ad03b5ec83e903898e868f0286dab5bf77b4de915800050bef01c3e3890300080bef01058dbdcb0400050bef0191c8e975d48f279c8521ca9517c4830f000701a901c8af02000501a901419921bf210d8507001a01a901f801000606d9019d2baf098609be90d5a4db06faaeadbd870394daf1e1c901f2e9ddeddf7f98f49b8139e8b4e9af22d89fd8e90bc88ac8a30ab4b5e7a336000601b001bc91f7e104000601b001beaca18504000901b0019cf3f503000901b001bafea30193d4e10184c9d75ab98927e49d17efab14000701b001cef702000601b0019121bf1f0d9d06001a01b001d901010000010700810ed502000da12bb3098609c0ffec9fb706fcbbcfb0d30395d5a48abd01f3b395d38b7fbfaff4d539f9f2ef9b22e2dec2dd0bcbca969f0ab7c8e19f44000701ac0198a0b503000701ac01a6d4cf03000901ac01a49dd903000a01ac01849f019481b50184f1e35ab98927f0a117f6c713000801ac018301000601ac01a521bf1f0da106001a01ac01d401000501ac01d302000da32bb5098609c2b7b7dce506fdc2a0aab9039692bd9ef701f3d7f1c5e17fd2cde1bf3a82d1f29122e7fdf7d70bcda9fd9d0ab9929e9d3a000601ad01bddbb4df04000601ad01abc0c0ad04000901ad01a7f2cb03000901ad01bcc79d019497df018585e95ab98927f6a317fa9514000701ad01d0c902000601ad01af21bf1f0da306001a01ad01d201000501ad01c702000dad2bbf098609c9cdb18fcb0782e3b58bb70398c4bb859901f58fbd838f0180b2e381d13aaead80df23829b80b90bd68980930ac181cf933b000601a701c0ab9ab104000601a701acc1db8304000901a701ba9b8503000901a701bf9693019587b10185ea875ab9892894ad188c9b14000701a701d3a702000501a70142e121bf1f0dad07001a01a701c601000507db01b902000db92bcb098607898b9ae69b039bb3d1fff501f6ebe4b3930181a6968ecd3ae2e792a323a1d7be950be0c7ea870acababd8735000601a401c3be94ad04000701a401dce1b703000901a401d098b103000a01a401a88701968dad0186e2ab5ab98928b8b918a1ef13000701a401d6cb02000601a4019d21bf1e0db906001a01a401b801000602cb01bb2bcd0986078a91ebe081039bf0eb94af01f790c0a5e90181b9b3fbb73aebc6959923a6f6f38f0be2a7d1850acc83fa8531000601a701c481a8d704000601a701adf6cd9504000901a701d3eda303000901a701c2eb850196a3d70186f6b15ab98928bebb18a5bd14000701a701d79102000601a701a721bf1e0dbb06001a01a701b501000503ef01ab02000dc52bd70986078fb380c0ff039ea2e8fad101f8c88be397018299c99bc93b97a1a3e723c193fbf10beb86d3fb0ad3f3aafb35000601a401c6d18ea904000601a401aef7e7eb04000901a401e695dd03000901a401c5b9fb019793a90187dacf5ab98928dcc518b7c314000701a401d9ef02000501a40143d921bf1e0dc507001a01a401aa01020000000dcd2bdf09860793cdc4a89703a097cdccb901f9dafbadef0182e6c0cef13bba9dafbf23d691cfd90bf285eff30ada999ef307f1df91bd03c8dddfd102d0cab0bf01afdf96e35be5ded7308ad08918f4e9a50d8ec4b1068fa8b903c7c5f30197ecd10188aae75ab98928f4cd18c5fb75000701a401dc8702000601a4018121bf1e0dcd06001a01a401a101000505a4010dd32be509860796e1b795c903a1cf9989e701fac98f85f10183a09a95af3bd4bab8a123e5efeec70bf7a5a4ed0adef5d5ed09d2b8f5eb03caa79ccf039bbdd1f901f6f1e4af7cff87e74a000501a101b4938b03001201a101afcf5ab9892986d318d0e50b000701a101ddd902000501a101449f21bf1e0dd307001a01a1019b010100000e9502000dd92beb098603a386e4c79501fbb7a2ddf30183d9f3dbed3beed7c18323f5ce8db50bfcc4d9e70ae3d28ce709d6d7cca103cbf0d9cd039cf2c48b01f7dea8ed7db6819543a8bcf325c4cc8155001101a10198f2cd5ab9892998d918dbcf0c000701a101dfab02000b01a101d901001a01a10194010200000e8f02000ddf2bf1098603a4beb084c301fca5b6b5f5018493cda2ab3c88f4c9e52485acaca30c81e48ee10ae8aec3e109daf6a2d703cdba96cb039ea7b69d01f8caedab7decfac34d000501be01c1c6bd03001101be0199b5cb5ab98929aadf18e6b90c000701be01e0fd02000901be011d0ddf03001901be010e8e010200000b0a0402010101300914060705010b013c1700051601110b03031f070c05280201230d12030201011213000a0193010df12c8309863cd7cbe48b24b4c788ed0c91c2adcf0af6c3e8cf09e7d2a5f903d296cdc503a2c68cd301fb90bae57f91e6cd43a8bcf323f088b312adf9ab09cef6b504afc1bb02cfdabd019afec55ab98929e0f11986f70cf5ef06dbd103ca9101eab97ae737e921bf1a0df10b950a830983038101e701a5694d372321150f0b07050301130dfb01010189003f0101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block41 (.nil))
      29 2418 0x10ab02000c912aa309861ff3d6b6acaf13929aa0cde908d9ddb1ddc706b0de8aefa302f39f90c9ed01dedfbd92db74d6cad9853584b99ceb1fe988de8d0acdd89faf09c69ebaaf08c9aeb6990397b4e8e502ede4e7b301f4b9a5a35b000601bd019494d72584e6cf13f9eeaf0ab9deb105a5a0f902eceb990187b9e56ff3bf24bf9121ca9515f2d727000701bd01a8d302000601bd01d51e89220c9106001a01bd01aa01000a08f801972aa909862083b9f4cfa9139bd5f995ff08de849495d106b3f1fddcd502f4d6dc879b01dfcdd0eadd7590a49fc3359ed6a5cd1ff8e6fcfb0ad2f7d4a909cafaf1a908cdcd8ccf0398fea5e302ef99d9c501f5b296d556000601b901b8abc125978f891483dda90abef3f705a7efef02ee9fcf0187fce36ff3bf24d19721ca9515fdc127000701b901aaa502000501b9013cf31e89220c9707001a01b9019f01000601b9019f2ab109862098bec7d3a113a8a5c4cbc708e3e2c28b8906b88cc1c3ed02f6cbc0d98301e0e0c0b5b575dd9bd2eb35c1d2b1a5208de4d0e30ad9f6f0a109d1a0e5a108d3a0d597039b8af78b02f18af1dd01f6d3aded56000501b90149e8c9f925afc5811490f1a10ac5e5ff05abaeb714000501b90188d68b6ff3bf24e99f21ca95168bf90f000701b901acbd02000601b9019b1e89220c9f06001a01b9019101000601b901a32ab5098620a380f1959d13aecdaaa6ab08e6d1d985e506ba99e3b7b902f7c5f381f701e1a9f89ae17683d7acbf35d390b7912098a3bad70addb6be9d09d4b3df9d08d68ab9bb039c919fdf02f283bde901f7a3f9b956000601b90180d99525bbdffd1497bb9d0ac99f8305ad8ddb13000601b90182df6ff3bf24f5a321ca951693950e000701b901adc902000601b901af1e89220ca306001901b901108b020006099501ab2abd098620b885c4999513bb9cf5dbf308ecb086fb9d06beb4a79ed102f9bad7d3df01e2bce7e5b976d0cedfe735f68cc2e920ada18ebf0ae4b5da9509dad9d39508dbde8283039e9df18702f3f4d68101f8c590d156000601d601b0f7cd25d495f514a4cf950ad0918b05b0cca313000501d60189dc876ff3bf258dab21ca9516a1cd0f000701d601afe102000601d601d71e89220cab06001a01d601fd010100002b02140718180c05020203131d060c04010212180007068d010ff702000caf2ac1098620c2c7eddb9113c1c4dbb6d708ef9f9df5f906c0c1c9929d02fab589fcd301e3869fcae576f78ab9bb3687cac8d520b7dff8b30ae7f5a89109ddeccd9108dec7e6a7039fa499db02f4eda28d01f995dc9d5b000501ba014ac986e925e0b0f114ab99910ad3ca8f05b2abc714000501ba018a88db6ff3bf2599af21ca9516a8e90f000701ba01b0ed02000501ba013deb1e89220caf07001a01ba01f601000801ba010fe102000cbd2acf098613d7cfffb4b508f9a4aea3bb06c7efffe6e702fde1ba8be901e587a2edbf77fddbb3a136c4e3dd8f20dcbbeb890af493f98309e8eef88308e8ba85a503a2faa88102f893acb701fbafe4e755000601b7019dbc8b268b8fa314c29c830adfd1dd05b8b98513000601b701a58170cab725c3bd21ca9516c28b0e000701b701b4d702000601b701b121bf210cbd06001a01b701e00102000001070081000cc12ad3098613ddf7e58f9908fc93c59e9706c9fda1dab302fedbecb4dd01e5d0dad2eb78a4978cf536d6a1e2fb20e6fad4fd0af7d3c6ff09ec81f1ff08eba3e9c903a480d0d502f98bf8c301fc80b0b35b000601b601b5cba72697aa9f14c8e5ff0ae38ae105ba98a913000501b6018bd1d570eec325cfc121ca9516c9a70f000701b601b5e302000601b601c521bf210cc106001a01b601d901000504c801d102000cc72ad9098613e7b3bdd7af0980baa7d6a106cd9194c7e5038093b7f28b01e6beeeaaed78ddf0d3b336f0beebdd20f6d8f3eb0afcf2fbf909f0dea8f908efc2bfff03a5ca8dd302fac0ead501fcf9a1e554000601df01d9e29126a9d2d914d2d4f90ae8a0a705bce79f13000601df0194d371a4d525e1c721ca9516d4910e000801df01b501000601df01e321bf210cc706001a01df01d0010200000c050402192a080f04042e03120513000604c8010e080a280f0615030101300113060e0f000b04ca01c92adb098613eac7b0c4e10981f1f393cf06ce97e5c1cb0380d0d186c501e6e3ca9dc378f18ec09d36f99deed320fbf8a8e50afed2e2f709f2a7e5f708f0f7b29103a68da1fd02fafd90db01fda1c7cb50000601b301e5e9df26afe09714d5f9f70ae9fce905bdd6f113000601b301aafd71b6db25e7c921ca9516d7df0e000701b301b7fb02000501b3013eed21bf210cc907001a01b301cd01010000000ccd2adf098613f0ef969fc50984e18a8eab06d0a587b5970381cb83afb901e7ad8282ef7997ca99f1378adbf4bf2186b792d90b8292b0f309f5badff308f3e196b503a793cad102fbf5dce701fdf2939757000501b6014bfdf8fb26bbfb9314dcc3f30aedb5ed05bfb69514000501b6018cd7d171dae725f3cd21ca9516defb0f000701b601b98702000601b6018121bf210ccd06001a01b601c7010005039701bf02000cd32ae5098613faaaeee7db098987ecc6b506d3b8faa2c9038382ceece701e89b95daf179d1a3e0af37a4f8fda1219695b1c70b87b1e5ed09fa9796ed08f7ffeceb03a8dd87cf02fdaacef901feeb84c954000601e101a28fe526cea3cd14e6b2ed0af2cbb305c2858b13000601e1019acf7290f92685d321ca9516e9e50e000701e101bad902000601e1019f21bf210cd306001a01e101be01020000050e010a10021818160101410204130006140119011603180e0a050c020544020101011011000a02f0010cd52ae7098613fdbee1d58d098abfb883e306d4bfcb9caf0383bfe881a101e8bff1cdc779e4c1cd9937add88097219bb4e6c10b8991cceb09fbe0d3eb08f9b4defd03a9a09bf902fde6f4ff01ff93aaaf51000601b601ae97b326d4b18b14e9d7eb0af4a7f505c2f4dd13000601b601b0f972a2ff268bd521ca9516edb30e000701b601bb9f02000601b601a921bf210cd506001a01b601bb010100000fb302000cdb2aed09861486faba9da3098ee69abbed06d7d3be89e10384f7b3becf01e9ae85a5c97a9e9b93d737c7f588f921ab9385af0b8eb181e50a80bd8ae508fdd3b5b303aae9d8f702ff9be79102808c9be101909ff09b4cd2ae9d26e6d9c514f3c6e50af9bdbb05c5c3d302cfdabd018df3f772d991269ddb21ca9516f89d0cf5ef06dbd103bcf101eab97ae73fc721bf210cdb0b950a830983038101e701a5694d372321150f0b07050301130fb2010201b900350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block42 (.nil))
      27 2441 0xbad29bf09861decdca8bb9311f4b7b1f0a5089281f3e1cb05fc92bba5b702dbaba6cb9901d0b3caad8f6d94f697d131cfaa8adf1de2e686b909f6a2829308f7c4d1930882d9eb9502fd96f0b102d69df98701e4dac3b767facd9944b9989b22d3c4b312d5b59309e3cccd04f9d2f502cfdabd7eddb166b7872292ad21ca9514be9b09a7f50683e7038da7018c000601b701e11e89220bad06001a01b701ff0100060c8001b329c509861dfcbfe6de8d11fdf38ab8bb0896a8d699d505ffa6ae92e902dce2f288c701d1a1de85916dcecfde8f31e9c793c11df2c4a5a709fbc1b78d08fca1888d0886f8c1cb02fee0adaf02d7d2eb9901e5d3b4e968b1c6c744ddaf8522e5eced12dfa48d09e8e29304fca1eb02cfdabd7fa0af66ed9922a4b321ca9514c98509aceb0683e7038ef9018a000501bb0138ff1e89220bb307001a01bb01f101000503a201d502000bbf29d109861e9c86e3a4811290eabbc8e7089ef69b89e90685ce93edcd02dfd28983a301d2fe85b5956ec282eb8b329e81a5851e9280e3830a8680a1810985d9f681088fb5eeb70381f3a7ab02dabccfbd01e7c597cd699fb9a345a5dcd9238abde112f3828109f38d9f0581bfd772000501e70180a6ab67d9bd22c8bf21ca9514ded909b6d70683e703929d18000601e701bb1e89220bbf06001a01e701d4010200000a0e21010c18050402010810150302171000000023270c0a0113060e0a0f04062500060bfe010704b40100000bc929db09861eb6accb88f712a0cdf9ebe108a68c94bccf068aefa8cecb02e28486e9c501d4b5d0f2c36fa2988b9d32c9dcb3d31eac9debe50a8edfa3f7098dc9a6f70896bea9910384c38cfd02dcea8ddb01e98ed4cb59000601bc01e282df23a981971383baf709fbdbe90585edf113000601bc0195fd68b3db22e6c921ca9514f0df09bef10683e70394fb17000601bc01ed1e89220bc906001a01bc01bd01000504b201b902000bcb29dd09861ebbcddfe9f512a3e1ecd99308a7c3dff9fd068bf5f9c8b102e2c19ffdff01d4daace5996fb5b5f88732d2bbb6c91eb1bda0df0a90bf8af5098f92e3f50897f39ba3038586a1a702dda6b3e101e9b6fab15a000501b90145ee8aad23af8ed51386dff509fdb8ab0586ddc314000601b901aca768c5e122eccb21ca9514f4ad09c0c30683e70395c117000501b90139f71e89220bcb07001a01b901b801000604b201cf29e109861ec69089abf112aa89d2b3f708aab2f6f4d9068e839bbbfd02e3bbd2a6f301d5a3e4cac56fdbf1d1db32e3f9bcb51ebbfc8ad30a93fed8f10992a5ddf1089adcffc703868cc9fb02de9effed01ea87c5fd56000601bd018699c923bba9d1138da9f10a80f1af0588bce713000601bd01d8fb68e9ed22f8cf21ca9514fbc909c3e70683e70396cd17000601bd018b1e89220bcf06001a01bd01af0100090985010bd129e309861ecbb19e8cef12ad9dc5a1a908abeac2b287068f89ecb5e302e3f8ebbbad01d5c8c0bd9b6fef8fbec532ecd8bfab1ec19bbfcd0a95debfef0993ef9aef089c91f1d90386cfdea502dedba5f301eaafebe357000601bc0192a19723c1b78f1390ceef0a82cdf10589acb902cfdabd0181efa568fbf322fed121ca9514ff9709c5b90683e703979330000601bc01951e89220bd106001a01bc01ab0101000011a302000bd529e709861ed5f3c7ceeb12b3c5aafc8d08aed9d9ace30691978ea9af02e4f39de4a101d691f8a2c77095cb989932fe96c5971ecbdaa9c10a999e8deb09978294eb089efbd5fd0387d686f902dfd3f1ff01eb80b7af60000601b901aab0b323cdd28b139798eb0a8686f5058b8bdd02dedefd01829bf96ff3bf238ad521ca951586b309c8dd0683e703989f30000601b901a91e89220bd506001a01b901a20100050989010bdb29ed09861ee5d785f1e512bd8183c4a308b380bbe4ed0694ab8196e102e6aae9a1cf01d7808bfac970cfa4ded73398b3cdf91edbb8c8af0a9ebdc2e5099bdecbe508a39aacb303899fc3f702e188e49101ebf9a8e157000501b90146cec79d23dffac513a187e50a8b9cbb058ddad302e093b30182def76ff3bf239cdb21ca9515919d09cdd30683e70399f131000501b9013ac71e89220bdb07001901b901119502000601b901e729f909861f859e82b7d912cff8b4d4cf08bbce80d581069ad2e6f1c502e99a809cab01d8dcb3aacd71c2d7ebd333cceddfbd1efaf5868b0aa8fcacd909a597b9d908abd7d99f038cb2bdf302e3f2c8b501edeb8bc556000601b90196f4f12484cbb913b4e5d90a95c7c70592f8bf02e2fc9f0183e4f36ff3bf23c0e721ca9515a6f109d7bf0683e7039d9530000601b901831e89220be706001a01b901fb01010000000bf32a8509861fa4e4fefdcd12e2efe5e4fb08c49bc5c59506a0facccca902ec8997978701dab8dadad172b68af8cf3481a7f1811f9ab1c3e70ab3bb96cd09aed0a7cd08b495868b038fc5b7ef02e6dcacd901efdceea95d000501e10147dfa2c524a99cad13c8c3cd0a9ff2d3059896ab02e5e58b0184eaef6ff3bf23e4f321ca9515bcc528000701e101a0b901d2bf6ea13bbf1e89220bf30e001a01e101e3010100000c0330131507130613040b030b010e000000383c0102011617050e0206010c24000a04bd010bfb2a8d09861fb9e9d281c512efbfb19ac308c9f9f3bacd06a59590b3c102edfdfbe8ef01dbcbcaa5a9738382abf734a4a3fcd91fafaf97cf0ababab2c509b4f69bc508b9e8ced30391d2899702e8cdc4f101f0fe85c157000601bd018fc0fd24c1d2a513d5d7c50aa6e4db059bd4f302e7d5d30185c4976ff3bf23fcfb21ca9515cafd27000701bd01a2d102000501bd013be71e89220bfb07001a01bd01d301000801bd01000c872a9909861fd9b0cec7b91382b6e2aaef08d2c7b8aae106abbcf68ea502f0ed92e3cb01dda7f1d5ad73f6b5b8f334d8de8e9d1fceebd5ab0ac4f99cb909beaf89b908c2a5fbbf0394e5839302ebb7a99501f2efe8a558000601c001d7eed124e6a39913e9b5b90ab18fe705a0f2df02eabebf0186ca936ff3bf24a18721ca9515e0d127000701c001a5f502000601c001a31e89220c8706001a01c001bd010100000107008110b302000c8d2a9f09861fe9948ceab3138bf2baf38508d6ee9ae2eb06aed0e8fbd702f2a4dea0f901de9685adaf74b08effb134f2fb96ff1fdec9f4990aca98d1b309c38bc0b308c6c4d1f50396aec09102ecec9ba701f3e8d9d701909ff09b48fc85bb24f8cbd313f3a4b30ab6a5ad05a3c1d502ebf2f501878d916ff3bf24b38d21ca9515ebbb0cf5ef06dbd103a7c701eab97ae73cc11e89220c8d0b950a830983038101e701a5694d372321150f0b070503011310b2010201c300330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,2,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 155 0xfb50200050601a5010005060189020100000f810700050601fd0100050601f90100050601db0100051f01d7021d0501010e0a380c0201011829080e050ed5020300000ed31a00050601c70100050601b90100050601b70100050601ad0100050601a301000506019d010005060197020100000e8f020100000dfd02060410240c04140413011815030d0304020101011405022500430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block44 (.nil))
      36 244 0x10ff0200050601e50100051a01d7020706061946080c06180d0b010c0502000010bf1500051f01b502131706070d2b02074102020101020e0510b31400051f01ad0100051f01a3027701111c03181105020c091b04150e0510a102030000109502010000108d2000050601ff0100053c01f9020102050102040101614e0c05050f042f1a17010114050ff71a00051701e3021304030408071802010119310c050fe1020300000fdb1800050601d30100052001cf0201110a18180b08021915050504030504030112050200000fc91b00050601c1020100000fbd02170d0d18080c04040508073002170e05021900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1429,2,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block45 (.nil))
      25 162 0x12b702010201040101170115030e090154350130040201140512b51b00051d01a7021310091e2702020203170110080e03050201120512a5020300001291020100001287021404010f0a15030b0605180235140e0502000012833a00050601f30100050601d70100051a01bf020707111305240c0c2402080f0c0502000011bb1500050601b10100050601ad0100050601a5020100001197020109002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1429,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 174 0xfb50200050601a701000506018b020100000f830700050601fd0100052101fb020f0e0316020c0c2d02011e0b1a02030110050ef91600051f01db0100051f01d7020f0404030e3a1102022803070f0b0e050ed5020300000ed51a00050601c90100050601bb0100050601b70100050601ad0100050601a301000506019d010005060197020100000e91020100000dfd020603010e0d100231020330090803020101011205022300430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1429,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block47 (.nil))
      36 264 0x10ff0200050601e70100051c01d7023f1b17012509010307020903010110000501df0110bf0200052101b50212070718161802080b02030e2f0f00057c0110b30200052101ad0100052101a30201062e03250404101c01040101100801100510a10203000010951c000506018d0201000010810700054f01f9020b0c020102070c05180503110c050ff71200051701e30207111f291d170907010201080c050fe11200051b01dd020808180414081d04072c01020e04070110050fdb020300000fd31c00052001cf020d0a1b06122c0201010825020a040403030212050200000fc91b00050601c1020100000fbd02080c0109381704072d020a0b03020e05021900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block48 (.nil))
      25 215 0x12b7020a0c1a1602180e030601250d080d0101100512b51700051901a7020a0e18071001040c202708030c0b0e0512a5020300001293020100001289020e02101020300d0b15030a080301020110051287020b0c011817170a0e010f210a0f010e0504000012834b00050601f50100050601d70100052f01c1021d01121f011c1412061816030c0511bf020a1c0a0d0b0a0e100302330907050301100504000011bb2a00050601b30100051f01af021a1208180e1909250b0d030701010e0511ad0203000011a5020100001199020122002f0101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2181 0xcff2b8f098614bc8ac9839109a6f995c79f06e9ae98abdb038cfddcc2b501ee989df4d37ce283bd8d38db8d9be32283bb90d50babe985c70a9afd98c709978bbbf703b3d4b2ed0387d993fd0285b2d1db76e8bcb556000501b501abe78d03000901b5018b90f103000501b50190ebed759dfd2789ff21c49317b9990f000701b501c6dd02000501b50140fb21b9210cff07001901b5010f83020005049001ff02000d832b93098614c2b19e82cd09a9e7eadea306ebbb8a80ef038df7f8f4e101eee1c8c6877d88b8a4d938ecc890d7228df88a810bafa883ab0a9e8fcaab0999f5a09b03b4dac3b90388d1e0890286838eef778d86e158000501b201b7a6d903000901b2018cd9ad03000601b20198b975c28927968321c49317c0b50e000701b201c7e902000601b2018f21b9210d8306001a01b201fe0100060dc201852b95098614c5c4c8c2ab09ab9f95a9e506ecc1c2ebb9038eb5878df701ef869deee17d9bd2d8bf38f5a5cb91229396c6d70bb187c29d0a9fd8e39d099baa92ad03b59dcbdf03898e868f0286abadb9779fabf75400050c9301bd86bf0300080c9301058dbdcb0400050c930191aedf75d48f279c8521c49317c4830f000701a901c8af02000501a901419921b9210d8507001a01a901fb01000604a2019d2bad098609bcb794b3fd06f98eeceab1039492b1bbff01f2be9dd7997f828fc68739de8788c922d2849edf0bc681b4f50ab2c78df536000601ac01bbc2afa704000601ac01be8a94a304000901ac0198c8b303000901ac01baaef50193baa70184c9d75ab98927e49d17efab14000701ac01cef702000601ac019121b91f0d9d06001a01ac01dd010005089501d902000da12bb1098609bfa5e9cb8106fb9bdebfc503958ccdeeab01f387c8a8cd7fa8c4add339efc1fdbd22dcc1988b0bc9c0b2d90ab5d9bfd93a000601cd01bcc8bff304000701cd01a6d4cf03000901cd019ff0ef03000a01cd01b4d90193e6f30184f1e35ab98927f0a117f6c713000801cd018301000601cd01a521b91f0da106001a01cd01d80102000074341c080c181802100204010c0000001303230a1a36170f010a0a20000a0cef010da32bb3098609c0dd9496c306fca297aa8f0395c9dc87c101f3ac9dd1a77fbbdee1b939f89fb7f722e1dfd4e10bcb9ff1cb0ab7a2d8cb37000601aa01bd8bc89904000601aa01abc0c0ad04000901aa01a3c58d03000901aa01bbf7cb0193fd99018585e95ab98927f6a317fa9514000701aa01d0c902000601aa01af21b91f0da306001a01aa01d501000601aa01ad2bbd098609c7f1e9908d0781c2b3bf810397fba385af01f4e3c89ce901809be2e4b73aa3f2dc9922fbf8848f0bd3fdac850abf90d58537000601aa01bfdaf1d704000601aa01acc1db8304000901aa01b5eaa303000901aa01bec6850194ecd70185ea875ab9892894ad188c9b14000701aa01d3a702000501aa0142e121b91f0dad07001a01aa01c901000601aa01b92bc9098609d0bde8d5990787e988bebd039ae9f89cb301f6bfc8918501818f819b9b3ad8a3baf5239baef0930bdebaa5b10ac8c7eab137000601a401c2eda3bb04000701a401dce1b703000901a401cbe3d703000901a401c1d7b10195f2bb0186e2ab5ab98928b8b918a1ef14000701a401d6cb02000601a4019d21b91f0db906001a01a401bb01000601a401bb2bcb09860788efc1a987039ba786b5c901f6e49db9df0181a29bcf813ae180f5af23a0cdace90be099e4a30aca9183a331000601a401c3b0abe104000601a401adf6cd9504000901a401cfb7f503000901a401c29aa3019688e10186f6b15ab98928bebb18a5bd14000701a401d79102000601a401a721b91e0dbb06001a01a401b9010006059401c52bd50986078e8fddbdf9039dd8cdb3b701f89bc885a10182829fd1ff3b8cd499d123bae5dc970be8f79edd0ad1feffdd31000601a701c5ffd59f04000601a701aef7e7eb04000901a701e1dd8b03000901a701c4e8dd0196f89f0187dacf5ab98928dcc518b7c314000701a701d9ef02000501a70143d921b91e0dc507001a01a701ad010100000ea502000dcd2bdd09860792a9c0e8a1039fcd86988f01f9ae9da8890182cf89a1973bafca83b923cfdfceef0beff59aa50ad8a3e3a507f0aa9fab03c88bf6b702d08e8ab901afdf96e35bd5a5e1308281bf18f0ae830d8c97d7068e9c8f03c6f4a50197d1b70188aae75ab98928f4cd18c5fb78000701ab01dc8702000501ab01448121b91e0dcd07001a01ab01a401020000010700810e9f02000dd32be309860795bceba7ff03a184b0e3d101fa9c9da297018388d8bcc93bc9e2b2e723dfbb84f10bf593d6fb0adcffadfb09d2b8f5eb03c9d58fa9039bbdd1f901f6f1e4af7ce8d5d1570005019e01b4938b030012019e0194a95ab9892986d318d0e50b0007019e01ddd9020009019e011e0dd303001a019e019e01000503d1010dd92be9098603a2bbdbaf9301fb8a9d9ca50183c2a7d7fb3be3fae29523ef96baf30bfab293d10ae1daf8d109d6d7cca103cb9ea89b039cf2c48b01f7dea8ed7d9fc593439cb5a525c4cc814c0011019e0198d79b5ab9892998d918dbcf0c0007019e01dfab02000b019e01d901001a019e019701010000000ddf2bef098603a3f385fad501fbf89d96b30183fbf6f3ad3bfe9391c323fef1f0f50bffd0d0a70ae6b6c3a709daf6a2d703cce7c18d039ea7b69d01f8caedab7dd6b4d54a0005019501c1c6bd030011019501999a8d5ab98929aadf18e6b90c0007019501c5bf0200090195011d0ddf0300190195010e91010100000dff02000df12c8109860185a8e4c5c33cccdc9fcd24ae8492fb0c8fac86a90af4c9a3a909e7d2a5f903d1c38be303a2c68cd301fb90bae57efb839b439cb5a523f088b312aad4ad09cd99f304aedd9d02cf9eab019ae2e35ab98929e0f11986f70cf5ef06dab703ca9101ea8f7ad137df21b91b0df10b930a830983038101e701a5694d372321150f0b07050301130dfe0102019900370101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block50 (.nil))
      33 2556 0x10a502000c972aa709861ffddbc19c9f13989da790f908dcbbeef0b706b2df8d85d302f493faa5bd01dfa5c9b08b74fba6b7d5359591bc9b1ff38abddd0ad183bf9f09c99f8a9f08cdcd8ccf0398b583b502ef99d9c501f5869bd35b000601bc01b8abc12590babf1483dda90abef3f705a6f68902ee9fcf0187e4b56fdfb924d19721c49315fdc127000701bc01aaa502000501bc013cf31e89220c9707001a01bc01a401020000109702000c9f2aaf09862092dcb1efe713a4ead18ff108e299999ebf06b6f8f0affb02f688b38a9501e0b89ed2f375c89086ed35b887a683208884b0b50ad881bae709cfc3ede708d3a0d597039ac1a4cd02f18af1dd01f6a795fb60000501e10149e8c9f925a8ec871490f1a10ac5e5ff05aab48114000601e101bdcd6fdfb924e99f21c493168bf90e000701e101acbd02000601e1019b1e89220c9f06001a01e1019601020000040813480c0c14030102040904060e0000000f0e060b05210339231702010c24000a12f6010ca32ab30986209d9cea99cb13ab91a68fad08e587eeb5c306b985e2858f02f782cfbcc101e181c9a4a775eec4eeb935c9c29af72092c1a9e10adbc0b8cb09d2d69fcb08d68ab9bb039bc7b59902f283bde901f6f7d38f57000601b90180d99525b584eb1497bb9d0ac99f8305ac92fd13000501b90188ea996fdfb924f5a321c4931693950f000701b901adc902000601b901af1e89220ca306001a01b9018f01000608c701ab2abb098620b29ddaed9313b7ded08ea508eae598e3cb06bd9fc5afb702f8f788a19901e2949ec78f76bbaebdd135ecb884df20a7bb9cb90ae2beb49309d8fb839308dbde8283039dd3d6b102f3f4d68101f898cdb756000601bc01b0f7cd25cdb6b314a4cf950ad0918b05afd0f513000601bc01c3b16fdfb9258dab21c49316a1cd0e000701bc01afe102000601bc01d71e89220cab06001901bc01108102000504a501fb02000caf2abf098620bcde9396f713be85a58de108edd3edfacf06bfacb784cb02f9f1a4d3c501e2ddc998c376e1e3a59d35fdf2f9d320b1f895e50ae5fdb1f709dc8db4f708dec7e6a7039ed9e6fd02f4eda28d01f8e98acb5a000501b6014ac986e925d9cf9714ab99910ad3ca8f05b1aff114000501b60189effd6fdfb92599af21c49316a8e90f000701b601b0ed02000501b6013deb21b9220caf07001a01b601fa01000509f201e502000cbd2acd098613d48ccecbf308f7d7988b9d06c6d9c4eed102fd9d8883df01e4de9eb5b977e89c8fe736bb8192e920d6cdbebf0af299ea9509e78de39508e8ba85a503a2afa18702f893acb701fb82e0d154000601b3019dbc8b2684a5f514c29c830adfd1dd05b7bca313000601b3018c8770cab725c3bd21c49316c28b0e000701b301b4d702000601b301b121b9210cbd06001a01b301e401000602e901c12ad1098613dab3a3cbaf08fac5eda2a106c8e6b6c3e502fe97a4b68b01e5a7c986ed788ed0f7b336ccbc87dd20e18ab7eb0af5d8e7f909eaa094f908eba3e9c903a3b5b1d302f98bf8c301fbd39de550000601b601b5cba72690bed914c8e5ff0ae38ae105b99b9f13000601b601b8d370eec325cfc121c49316c9a70e000701b601b5e302000601b601c521b9210cc106001a01b601dd01000505d301d502000cc72ad7098613e3eda38ac908feebed84e706cbf9e183c302ffcecf81cd01e695c980fb78c8a092e536e6d4b78b20f0e5eded0afaf7a4cf09eefbdfcf08efc2bfff03a4fecac502fac0ead501fccbf9c354000601b301d9e29126a2e3ef14d2d4f90ae8a0a705bbe9d913000501b3018bfbc571a4d525e1c721c49316d4910f000801b301b501000601b301e321b9210cc706001a01b301d4010006078901c92ad9098613e780cdcaa70980a397d0a906cd8099ee8d03808bdd9ae301e6ba9ea9d578dbbac6cb36efb1f1c520f684aac30afcd6e3c109f0c4f8c108f0f7b29103a5c1d2eb02fafd90db01fcf4988d50000601b301e5e9df26a8f0a114d5f9f70ae9fce905bcd99713000601b30191eb71b6db25e7c921c49316d7df0e000701b301b7fb02000501b3013eed21b9210cc907001a01b301d101000508ef010ccd2add098613eda7a2c9e3098391ece7ad06cf8d8bc3a1038185f9cd8f01e783c8fb897981efae973780ece6b92180c1a3ef0b8095e1a509f3d7aaa508f3e196b503a6c7e3b702fbf5dce701fdc4d5a151000501b7014bfdf8fb26b5898514dcc3f30aedb5ed05beb89314000501b7018cbeb771dae725f3cd21c49316defb0f000701b701b98702000601b7018121b9210ccd06001a01b701cb01010300070684010cd32ae3098613f6e1a288fd0987b7ecc9f306d2a0b682ff0382bda498d101e7f1c8f59779bbbec9c9379b8595e721909cd9f10b85b49dfb09f8b2f4fb08f7ffeceb03a890fca902fdaacef901febdb0ff51000601b601a28fe526c7ae9b14e6b2ed0af2cbb305c186cd13000601b60181a97290f92685d321c49316e9e50e000701b601bad902000601b6019f21b9210cd306001a01b601c1010100000fbf02000cd52ae5098613f9f4ccc8db0988ef9795b506d3a6eeedc90382fab2b1e701e8969e9df179ced8fdaf37a3e2d0a12195bb96c70b8793dced09f9fc8ded08f9b4defd03a8d484cf02fde6f4ff01fee5cfc95a000601b601ae97b326cdbacd14e9d7eb0af4a7f505c1f68b13000601b60197cf72a2ff268bd521c49316edb30e000701b601bb9f02000601b601a921b9210cd506001a01b601be010200000fb702000cdb2aeb09861483aecc87f5098d9596f7fb06d6ba99ada70384b1dcfda901e9849e97ff7a88a898e137bdfaffcf21a596ccc90b8cb299c309fed7d8c308fdd3b5b303aa9d9dc102ff9be79101ffdeaba75a000501b3014cd2ae9d26dfdfe314f3c6e50af9bdbb05c4c4c514000501b3018ddac172d991269ddb21c49316f89d0f000701b301bcf102000601b301c721b9210cdb06001a01b301b601020000000ce52af5098614938fa0c6cb0994a9ebf1c506dbdab5c2990386e3a3fb9701eabbc8e3c17ae8ac9bdf37e9cea3f121bfaefbf70b958fd3fd0a86c5d4fd0984dbf08d03acecc6ff0381c9a5af0281a7c49901908684bd4d8ed4a326fe9ddd1583ffdb0b828c8505c8f1fb70000501e6018ec9ff73b3af26bbe521c493178aa30f000701e601bfcf02000501e6013ff921b9210ce507001a01e601a7010100000119121203090b040701010b25031501100000001003010430200d0201120606100210030501122c000701bd01010700810000000cf92b89098614b2d0c9c3f709a2d395e4d906e69aedebfd038bc6b1f6f301edaa9dfac57ca8b4a1db38c0f4ecb521f3dfdad30ba6cac8f10a96a1cdf10992ece5c103b28b99fb0386a4a1eb0284b9f5fd76b1ccf3439cb5a5259ac7db12aad4ad09cd99f30588e49702cf9eab0190a8fb74e7eb26f7f921c49317aeaf0cf5ef06dab703c58b01ea8f7ad140dd21b9210cf90b930a830983038101e701a5694d372321150f0b07050301130f8b010101b600390101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block51 (.nil))
      22 2010 0x1e081c09031503131d1f05020302050f00050af60106100c1304011e2a032409010c0d0007068301010700810000000bcb29db09861eb6939382b312a0bed89b8508a6859cbaeb068aea9db3d702e281dee8f901d4b49fa5af6fa1bb87b132c9b28eff1eac84bc990a8ed6e9b3098dc1d8b30897f39ba30384c0c89102dda6b3e101e98d91d75e000501bc0145ee8aad23a8e3d31386dff509fdb8ab0585e9d514000601bc01959168c5e122eccb21c49314f4ad09c0c30683e70395c117000501bc0139f71e89220bcb07001a01bc01bd01000505ff01b502000bcf29df09861ec0d3cbac9712a6e5ad9ac108a8f3f1d1ef068cf78f88eb02e2fbfb9ba501d4fdc9f6e36fc7efeefd32daed83f31eb6c1b5c50a9295e7970990d48a97089adcffc70385c6d8dd02de9effed01e9ddceeb5a000601b9018699c923b4fcb7138da9f10a80f1af0587c8d113000601b901c1dd68e9ed22f8cf21c49314fbc909c3e70683e70396cd17000601b9018b1e89220bcf06001a01b901b40100050cc8010bd129e109861ec5f3e7c18912a9f8d7da9f08aaab9c9db1068dfdc7f3b502e3b989b4bb01d5a29f9fbd6fdb8aa2e332e3cabead1ebbdff29b0a93f5a68909929da389089c91f1d9038689e18302dedba5f301ea85edb557000601b90192a19723bb88e91390ceef0a82cdf10588b88f02cf9eab0181d88368fbf322fed121c49314ff9709c5b90683e703979330000601b901951e89220bd106001a01b901060cc8010bd529e509861ed0b49feaed12b09facd9db08ad99f1b4b506908ab9c8c902e4b3a5e6e701d5ebc9f0f17081bf8aaf32f585b3a11ec69cebc70a97b4a3ed0995afd4ed089efbd5fd03878ff1cf02dfd3f1ff01ead6aac957000601d101aab0b323c7a1cd139798eb0a8686f5058a978b02dedefd018284cf6fdfb9238ad521c4931586b309c8dd0683e703989f30000601d101a91e89220bd506001a01d101a7010100001704030c08042d03130422190e0113000b06c9010bdb29eb09861ee094f4a9c312b9d9ac98f508b1bff196fb06939de488a702e5ead0b2a901d6d9c9eaff70bb8ea5e1338f9de2cf1ed5f8a1c90a9cd2e0c3099a8b9fc308a39aacb30388d98ac102e188e49101ebcf86a757000501bc0146cec79d23d9c6e313a187e50a8b9cbb058ce5c502e093b30182c7c16fdfb9239cdb21c49315919d09cdd30683e70399f131000501bc013ac71e89220bdb07001a01bc019901010000118102000be729f709861effd69da6ef12cccdab97a908ba8bf0dc870699c4b987e302e8d9a5c9ad01d8b5c9df9b71aeacdcc533c3cec1ab1ef5af8dcd0aa78fd9ef09a3c2b4ef08abd7d99f038bebbca502e3f2c8b501edc0bde360000601d40196f4f123fe918f13b4e5d90a95c7c7059282b902e2fc9f0183cda56fdfb923c0e721c49315a6f109d7bf0683e7039d9530000601d401831e89220be706001901d40111800102000017012d0228020202021910030301011916000901d401e902000bf32a8309861f9f97c6a49b12dfc1aa95dd08c2d7f0a193069feb8e879f02ebc7fae0b101da91c9d3b772a1cb93a933f7ffa0871f94e5f9d10ab1ccd39b09acf9ca9b08b495868b038efdee8902e6dcacd901efb1f59f5a000501d40147dfa2c524a2dbbb13c8c3cd0a9ff2d305979fad02e5e58b0184d3896fdfb923e4f321c49315bcc528000701d401a0b901d2bf6ea13bbf1e89220bf30e001a01d401e8010200000c033018150201130f090413040101011016000701e60110d902000bfb2a8b09861fb498b6f7e312ec8ed494d508c8b59acf9b06a484f1b1c702edbcb3c58901dba49ef69f72eeb4e2c1349af589ef1fa9dfeca90ab8cacee309b39eade308b9e8ced303918a8fa102e8cdc4f101f0d2efc75b000601e5018fc0fd24bb8d8313d5d7c50aa6e4db059adda502e7d5d30185aca16fdfb923fcfb21c49315cafd27000701e501a2d102000501e5013be71e89220bfb07001a01e501d8010200000106550301011910050a050205030102100000001f0a2701030f0913020216200e060e28000a04b5010c872a9709861fd3d9dff58f12ff82d3938908d1819a94a706aaabc6b18302f0ab88dc8d01dd809eeabb73e1d399a534cfa5e8cb1fc996d8ad0ac387c88f09bcd5c38f08c2a5fbbf03949cc18502ebb7a99501f2c4a78357000601bc01d7eed124dfd7af13e9b5b90ab18fe7059ffa9902eabebf0186b2856fdfb924a18721c49315e0d127000701bc01a5f502000601bc01a31e89220c8706001a01bc01c10101000010b702000c8d2a9d09861fe3bab4b3e51388bcd2d2a308d5a799f6ed06adbef0f0e102f1e2b3a7cf01ddee9ee4c9749ba2b4d734e9be97f91fd8f28eaf0ac8a684e509c1b18de508c6c4d1f50395e5d9f702ecec9ba701f3bd82e160000501b90148fc85bb24f1fcc513f3a4b30ab6a5ad05a2c8d302ebf2f50186f4f76fdfb924b38d21c49315ebbb28000701b901a7c702000601b901c11e89220c8d06001a01b901b601020000000c912aa109861fedfaecddc9138ee3a7d1df08d895ef8df106afcbe2c5f502f2dccfd9fb01deb7c9b5fd74c1d79ca334faf98ced1fe3af87db0acbe582c909c4c3bfc908c9aeb6990396ebeac302ede4e7b301f48dbff501908684bd499494d724fe95a913f9eeaf0ab9deb105a4a7cf02eceb990187a1c36fdfb924bf9121c49315f2d70cf5ef06dab703a8d301ea8f7ad13cd51e89220c910b930a830983038101e701a5694d372321150f0b070503011310af010101bc00290101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,2,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xfb70200050601a90100051c018d02020901180b3a032f0d01090101010e050200000f85020100000f811d00050601fd0100050601df0100050601d90100051e01d7023410010523080730090402020105010110050200000ecb1900050601bd0100050601bb0100050601af0100050601a701000506019f010005060199010005060193020100000e8102010900430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block53 (.nil))
      36 204 0x11830200055c01eb0241040101010e22110f0b0202011816010d090301140510e91a00051d01db02100d07181602140c0b021b11150301030301120510d90203000010c30201110718180f02041b080d02010607040701123200053401b90100050601b10100050601a70100050601990201000010910202010119110711373809050101161a0312010201140502000010832300050601fd0100050601e70100050601df0100050601d70100050601d30100050601cd0100050601c3020100000fc102010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1427,2,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block54 (.nil))
      26 177 0x12c70200050601bd0100051f01ad0205010e21012904030b0c010e0a190e0512ab0203000012971a000506018d0201000012870218020e0a24091801010118180d040701101900053901f90100050601db0100053301c5020612070c0c0c094b2306050230190e0511c30203000011bf022f0d0206050b73053e010b010c0502000011b72e00050601b30100050601a902010000119d0210020a1e0f033028060119010c05119b02031a00310101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1427,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xfb90200050601a901000520018d020f0607141c0b05080f060213061107090f0112050200000f85020100000f812100050601fd0100050601df0100050601db0100051e01d702070b0104010d0c10130104081701391010050200000ecb1900050601bd0100050601bb0100050601af0100050601a70100052101a102010502021b0b0d0b651c04150122100110050e9f020300000e991c0005060193020100000e8102010900430101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1427,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block56 (.nil))
      36 205 0x11830200055201eb021e270b2d2f03031303010a0510e91000051b01db02080d03181a150317010a061907021601100510d90203000010c502080b04032028151b110601090301030105010101143200053001b90100050601b10100050601a7010005060199020100001091020b08060a01281830170a030406010101100502000010851f00050601fd0100050601e70100050601e10100050601d70100050601d30100050601cd020100000fc5021f0d06140278031438010a050fc3020300000fc102011e00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1427,1,false⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block57 (.nil))
      26 248 0x12c70200050601bd0100051d01ad02091f17260301060f101216030c0512ab02030000129718000506018d02010000128902020201020a081e155b1901061602181107011205128702040414012b0803700236090e01010e2e00056701f90100056701dd020d0b0c0222160f0118180a0605010102100511db1600051701c502100802300e081a0a0e1a16010c0511c30203000011c10211180e350202011804140e0602010101100511bf02100107183d040711190a0507010202020101120504000011b74700050601b30100050601a902010000119d021f0a05010f0a180a0e1503290714010101021205119b02032000310101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block59 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block40 (.cons (rankEight1155Head1283component_02Block31 hcut01) (.cons rankEight1155Head1283component_02Block30 (.cons rankEight1155Head1283component_02Block29 (.cons rankEight1155Head1283component_02Block49 (.cons rankEight1155Head1283component_02Block46 (.cons rankEight1155Head1283component_02Block43 (.nil))))))))
      23 911 0x80209023201181808030b02170116031011000801da01b502000b9929ab09861db890d8f1a711d4f0b5aab10ccef4ef9ea30883d680fbff05f1d091e3bb02d6c7aafed501cdc4b3b2b36bd4cbd7ad30f7f3edc31daeabf4f509e4e3fca708e7e5efa707f4c8f5e102f7f7a58d02d1c2fccb01e1c7c9bb0190d3c7d74b97ede92296bdc714c0d8910adeeb8f0691c18d02f6faa77cfe8d709bcb6582cb21d69921ca95149a8f0997c10683e70387eb0198000501d60137fd1e89240b9907001a01d601b401020000431d18090f0f040301012d030b0e13000803a10112a502000b9f29b109861dc7f49794a111deac8df2c70cd5d6aebfc50887fce3b48905f4e484d0ed02d7fef6bc8301ceb2c78ab56c8ea59deb319290f6a51dbe8a93e309ea83b1a108ecc2a6a107f8e7cc9702f9c0e28b02d2f7eedd01e2c0baed66fab28343e4e2f922a8e68112beb2a109d7c4ff04f3c5b702cfdabd7dc18b65b8dd21e89f21ca9514a4f9099cb70683e70389bd0195000601b7019b1e89230b9f06001a01b701a401020000000ba729b909861ddcf8ea989911eafbd9a88f088ddb91a9c105f8fec8b88502d9f3db8deb01cfc5b6d58d6cdb9cd19331b58d81fd1dd387e7cb09f182cd9908f2e89a9907febb94df02fbcdb3b302d4e986f501e3e1d28567c3d3eb449581b122c19bf912cbc69909deb78704f783ff75000501e7019ab36680f52280a721ca9514b3b109a2ff0683e7038bd517000601e701c31e89220ba706001a01e7018f01010000190219170201170a080402191802140310000000170b020c061218160233120201010e28000701c201010700810000000bab29bd09861de7bb93da9511f1a3bf82f30890caa8a49d05fb8beaabd102daee8db6df01d08eeebab96d81d8aae731c6cb87e91dddc6d1bf09f4c29b9508f5fb94950881a4f98302fcd3dc8702d5e1d38101e4b29dd167e8a4df44ad90cd22cdb6f512d2909509e1f08b04f8e3a302cfdabd7ec78766a581228cab21ca9514bacd09a6a30683e7038ce101d2bf6ea138d71e89220bab0b950a830983038101e701a5694d372321150f0b070503011312850101ba001701860111f902060209072f011817012503050c060901100502000011ef1a00050601e90100050601db0100053c01bf021904011a0e030d231f18120301030e0511bd1400051d01a702360f0d0e301302030f091501020908060101120511a50203000011a31e000506019b020100001197020109002b0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2387 0xcf92b85098614aba7f2bfc3099fa9b485cd06e3e2d0eac1038ab8bc81ef01ecd58ab4a97bfbe6fcf738acd1dbd921e7cad0cf0ba2c3c5c50a92ceaec50992ece5c103b0efba970386a4a1eb0283dcbcc176878fef56000501cb018d9af703000901cb0188e49703000501cb018ff59774e7eb26f7f921b88f17aeaf0f000812f5018b01000601cb01dd21ad210cf906001a01cb019301000502fd01090130220d01121d10040203010e0e000714a0010f8b02000cff2b8b098614b4debfece509a3cdeebd8b06e6f4eacef7038befa4e9d901edc2e2f2cf7cb5a1c29138c6e0d89f21f7a0b4f90ba7e091d30a97a8a0d309978bbbf703b2b88af10387d993fd0284d4ecf776bdebd959000501b2019eb49103000901b2018b90f103000601b201b7f1759dfd2789ff21b88f17b9990e000701b201c6dd02000501b20140fb21ad210cff07001a01b2018a010006049301832b8f098614bb82f3b5d109a6bbc08cdf06e980fbe79b038ce995aef501ee8bf39c937cdbc8c5cd38d895aba32281d9cd950bab9def870a9ab9c2870999f5a09b03b3bdebad0388d1e0890285a58d9b76e2a8f554000501b501a9efcd03000901b5018cd9ad03000601b501e4ad75c28927968321b88f17c0b50e000701b501c7e902000601b5018f21ad210d8306001a01b50105118a010f8302000d852b91098614be958d9a8709a7f2a8f4c906ea8784b3ad038da68dd1c301eeb0bbb0f57ceedc87ab38e0efd4e52286f699a30bacfcdde10a9c8292e1099baa92ad03b480dbcb03898e868f0285cd9dad76f4c7c35900050bfd01afcdab0300080bfd01058dbdcb0400050bfd0190facb75d48f279c8521b88f17c4830f000701ac01c8af02000501ac01419921ad210d8507001901ac010f8202000505b101e502000d9d2ba9098609b98492d2c106f6cfebc585039381b0f0eb01f1e79daa8d7ed4c69c9339c9abc6fd22c5cdaacb0bc1ef8e990aaee9db993a000601a901baa39eb304000601a901bdc5fadf04000901a9018ff1af03000901a901b99099019385b30184c9d75ab98927e49d17efab14000701a901cef702000601a9019121ad1f0d9d06001a01a901e401000605b201a12bad098609bbf1e4a29506f8dbfcdda90393fba1b68701f2b0add3d17efaed9fcf39dae09a8122d086c2e70bc5acebcd0ab1fafccd36000701ac01a8feef03000701ac01a6d4cf03000901ac0197979b03000a01ac0195cd0193b1ef0184f1e35ab98927f0a117f6c713000801ac018301000601ac01a521ad1f0da106001a01ac01df01000505b301dd02000da32baf098609bda8cd89ff06f9e285a9bb0394b899d8d501f2d4f5e8b37f8e80e1ad39e3bac3c322d5a38ef50bc78bdaa70ab3c3cda73a000601b001bbebef8d04000601b001abc0c0ad04000901b0019aea9103000901b001bad8a70193c88d018585e95ab98927f6a317fa9514000701b001d0c902000601b001af21ad1f0da306001a01b001dc01000907f901d102000dad2bb9098609c4bad9919106ff80b0a6950396e8f385db01f48bded09d7fede2aa833a8efe938d22efb28bbb0bcfe683e90abbaee0e93a000601ad01bebaa0a304000601ad01acc1db8304000901ad01ad88df03000901ad01bda5e90194b7a30185ea875ab9892894ad188c9b14000701ad01d3a702000501ad0142e121ad1f0dad07001a01ad01d0010200000ec302000db92bc5098609cd83ce808d0785a4e3ef810399d6c4d5af01f5e78fcce90180e0d7b4b73ac39c8c99238eddd48f0bda9f9c850ac4e2c58541000601aa01c1cbc1d704000701aa01dce1b703000901aa01c2faa303000a01aa01b6850195bcd70186e2ab5ab98928b8b918a1ef13000701aa01d6cb02000601aa019d21ad1f0db906001a01aa01c201000602d101bb2bc7098609cebab6e7f70786aaecbb93039a93bcf7fd01f68bd7e1cb0180f3eaf6953acbf6b5db2393faa09d0bdbfe8adf0ac6ab95df37000601a701c28eb1f504000601a701adf6cd9504000901a701c6cd9903000901a701c0f8df0195d2f50186f6b15ab98928bebb18a5bd14000701a701d79102000601a701a721ad1f0dbb06001a01a701bf01000502cb01b502000dc52bd10986078bc997b7ed039cc496a58301f7c2c0c9b50181d3ccbeeb3af7ba85a523ae899ce30be4d8b4a10ace96a9a135000601a401c4dce38b04000601a401aef7e7eb04000901a401d8ebe703000901a401c3c6a10196c28b0187dacf5ab98928dcc518b7c314000701a401d9ef02000501a40143d921ad1e0dc507001a01a401b401000603f601cd2bd90986078fe1b9e8b5039eb7f7afbb01f8d4e19cbd0182a09ac5e33b9aa3abad23c2fbcd9b0bebd3ef890ad4b8ec8907edc0bb8703c6e8a48302cf95bead01afdf96e35bb4b3f52ff0e4ab18e7b7bf0d87bea3068c83bb03c5d18901979b830188aae75ab98928f4cd18c5fb6e000701a701dc8702000501a701448121ad1e0dcd07001a01a701ab010100000ea502000dd32bdf09860792f3d3cceb039feee097a501f9c2b9dae30182d9d58afd3bb4b2a7f323d2d1b1c50bf0f0bb970ad992de9709d2b8f5eb03c8b0f4dd039bbdd1f901f6f1e4af7cbbf1a54384a68925b4938b5b001101ab0197dddd5ab9892986d318d0e50c000701ab01ddd902000b01ab01d301001a01ab01a401020000010700810e9f02000dd92be50986079685edb1a103a1a5c8ff8f01fab09299890183938fd0973bcec1a4b923e2a795ef0bf68d87a50addecd0a509d6d7cca103c9f9c5b7039cf2c48b01f7dea8ed7cf2cd8f570005019e01b285eb030012019e01a0b75ab9892998d918dbcf0b0007019e01dfab020009019e011e0dd903001a019e019e01020000000ddf2beb098603a2dcb1e6f901fb9dead7af0183ccca95b13be8d0a0ff23f1fcfa990bfba9d3b30ae2c6c2b309daf6a2d703cbc29691039ea7b69d01f8caedab7da9a8f94a0005019201c1c6bd03001101920198e3915ab98929aadf18e6b90c0007019201c5bf0200090192011d0ddf03001a0192019701010000000df12bfd09860184f8f9e4ff3cb6fd96d124a0fea7970c8affb7dd0af0d498dd09e7d2a5f903d09c889f03a2c68cd301fb90bae57ecdbcb74384a68923f088b312a48ab109c9e0ef04ad94e102cea687019aab9f5ab98929e0f11986f70cf5ef06d88303ca9101e9bb7aa537cb21ad1b0df10b8f0a830983038101e701a5694d372321150f0b07050301130e85010100000dff02150c200c03010808100904040c050dfd022b1f0610101e01010302030106020e050dfb020501bf003f0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block60 (.nil))
      30 2539 0xc912a9d09861fe2c3d9bffd1387f5b5d9cb08d586e9eec506ada791f39902f1d7cdfa9701dde7e1fcc17497f0a2df34e7f8ecf11fd7fbdaf70ac7fec8fd09c18dc9fd08c9aeb6990395d9edff02ede4e7b301f3b5f59958000601bc019494d724f0f2dd13f9eeaf0ab9deb105a2b4fb13000501bc0186f0ff6fb7ad24bf9121b88f15f2d70f000701bc01a8d302000601bc01d51e89220c9106001a01bc01b70101000010ad02000c972aa309861ff29edab68b1391ac8386ed08d9aba4a68306b0b9abd7cf02f38eb6e28101ded5babae774d1aae7f9358287e9b71fe7d1bfa10acd9b958b09c5e7bc8b08cdcd8ccf0397a2bed902ef99d9c501f4aea5cf60000601bc01b8abc1258391ab1483dda90abef3f705a582bd13000501bc0187b3d96fb7ad24d19721b88f15fdc10f000701bc01aaa502000501bc013cf31e89220c9707001a01bc01ac01020000109f02000c9f2aab098620879886a8f3139df4ea98c508df86c7c5ab06b4d1ce889702f58297ecb901dfe7db8def759df8eef135a4f18fbf1ffcc3efd90ad496cff309cc89fef308d3a0d5970399adffd102f18af1dd01f5cee69760000501b90149e8c9f9259bba931490f1a10ac5e5ff05a8bf9514000601b9018cd16fb7ad24e99f21b88f168bf90e000701b901acbd02000601b9019b1e89220c9f06001a01b9019e01000605e501a32aaf09862091d4dca2a713a4999de1b108e1f49994ff06b6dddfa0bb02f5fc88b1d501e0b0ebb7b375c49ff2ad35b6a5e2c32086fd87f50ad7d4ada709cf9ba0a708d68ab9bb039ab3e08d02f283bde901f69f86bb56000601b90180d99525a7cec71497bb9d0ac99f8305aa9dc113000501b90188b98d6fb7ad24f5a321b88f1693950f000701b901adc902000601b901af1e89220ca306001a01b9019701000601b901ab2ab7098620a6ce88958f13b0e284f38908e7cfbcb4a706baf681d18302f7efe9bc8d01e1c38c8abb7690edf9a535d98f88cb209befb8ad0adecfe88f09d5bde38f08dbde8283039cbfa18502f3f4d68101f7bfc78356000601b901b0f7cd25bff7af14a4cf950ad0918b05adda9913000601b90192856fb7ad258dab21b88f16a1cd0e000701b901afe102000601b901d721ad220cab06001a01b901890100060dab01af2abb098620b18ade8ec313b786b8bbf508eabd8e83fb06bd8292e9a702f8e9da81a901e28c9cb3ff76b794fce135eac3dbcf20a6a8d0c90ae28dc5c309d8cf84c308dec7e6a7039dc581c102f4eda28d01f88fe7a756000501ba014ac986e925cc8be314ab99910ad3ca8f05afb8c514000501ba0189bec16fcc8d2599af21b88f16a8e90f000701ba01b0ed02000501ba013deb21ad220caf07001901ba01108301010000010700810fed02000cbd2ac9098613cd85ecfaef08f4bcebdae106c4accefea502fc94a3f3cb01e48c95c5ad77bd9dc8f336a7bbfe9d20caf0e5ab0aeea5ccb909e3cbb9b908e8ba85a503a199939302f893acb701faa8d8a55f000601b3019dbc8b25f6d39914c29c830adfd1dd05b5c2df13000501b3018ada9370cab725c3bd21b88f16c28b0f000701b301b4d702000601b301b121ad210cbd06001a01b301ec01000602e901c12acd098613d3aaa0c3db08f7aabdaab506c6b8e096c902fd8e94b8e701e4d5a5eef177e3c4ccaf36b8f0d1a120d5a9fdc70af1e3a9ed09e6dcdaed08eba3e9c903a29ef3cf02f98bf8c301faf8f8c950000601b601b5cba72682e7cd14c8e5ff0ae38ae105b7a18b13000601b60186cf70eec325cfc121b88f16c9a70e000701b601b5e302000601b601c521ad210cc106001a01b601e5010005069c01dd02000cc72ad3098613dce0edf0fd08fbcef7e1f306c9caf9faff02fec4fda0d101e5c2fead97789cff91c936d2ffcde720e4ffe1f10af6fff5fb09ebb6ccfb08efc2bfff03a3e7c4a902fac0ead501fbf1a8ff54000601b301d9e2912695869b14d2d4f90ae8a0a705b9eecd13000601b301c9a971a4d525e1c721b88f16d4910e000801b301b501000601b301e321ad210cc706001a01b301dc010006069c01c92ad5098613dff387d5b308fd85e0c9dd06cad182c79102ff81f5c39f01e5e7c6c1f978b092d3a736dbd9f7a920ea9cadff0af8dee4d509ecff9dd508f0f7b29103a4aab4c702fafd90db01fc99b99150000601d001e5e9df269b90b514d5f9f70ae9fce905badde313000501d0018bdfc771b6db25e7c921b88f16d7df0f000701d001b7fb02000501d0013eed21ad210cc907001a01d001d901010000130102021918090c1601011b1303011815000a01e4010fd302000ccd2ad9098613e697bb9e9f08fff3b299b106ccdd93dfb502fffbe688bb01e6b0d6ebbd78d6b9d6e336ed8ecaad20f4d5c69b0afc9cc28909f090bf8908f3e196b503a5b0958302fbf5dce701fce9d9b555000501e3014bfdf8fb26a7a4e914dcc3f30aedb5ed05bcbc8f14000601e3018c8371dae725f3cd21b88f16defb0e000701e301b98702000601e3018121ad210ccd06001a01e301d20102000022012c020720090d0e18070b0401010110000000100303021517030623050219180c09020101122c000a05d6010cd32adf098613efce88cbc1098497ecd0ef06cfefadc3eb0381b2cef0a501e79eafa9e3798ff49bfd37879dc6f32184abaac50b81b98e9709f4eab19708f7ffeceb03a6f8e5dd02fdaacef901fde289eb51000601b601a28fe526b9c3b714e6b2ed0af2cbb305bf89d113000601b601cedd7290f92685d321b88f16e9e50e000701b601bad902000601b6019f21ad210cd306001a01b601c9010100000fc702000cd52ae1098613f2e0a2aff70985ced5b8d906d0f5b68ffd0381efc792f301e7c2f7bec579a387dddb378ff7f0b52189c7f6d30b8397fcf109f6b381f108f9b4defd03a7bbd5fb02fde6f4ff01fe8a99fd5a000601b301ae97b326bfcdd114e9d7eb0af4a7f505bff8e713000501b3018ce4fb72a2ff268bd521b88f16edb30f000701b301bb9f02000601b301a921ad210cd506001a01b301c601020000000cdb2ae7098613fc96efdd990989f38ff09706d487cff4b30383a6affadd01e8b0cffceb79dcc2a2f537aa86ecfb21999ddafd0b88b4c8ff09fb8cf3ff08fdd3b5b303a984a6d502ff9be79101ff82cab357000501b3014cd2ae9d26d1ec9f14f3c6e50af9bdbb05c2c6a914000501b3018da7d572d991269ddb21b88f16f89d0f000701b301bcf102000601b301c721ad210cdb06001a01b301bd01000501b3010ce52af10986148bf1f0d3a70991859bf7a906d9a5faf18d0385d789a7e301e9e7b8e4d57abca3ebcb37d5cabcc521b3acd7c30b918ef2c10a82f887c10984dbf08d03abd2d7eb0381c9a5af0280cb9b8d018fd2ad814d8ed4a326f09fa11583ffdb0b828c8505c6f29702cea687018e96eb73b3af26bbe521b88f178aa30cf5ef06d88303bfcf01e9bb7aa53ff921ad210ce50b8f0a830983038101e701a5694d372321150f0b07050301130faf010101b000390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block61 (.nil))
      29 2331 0x128102000bb329bf09861decb1f5daf711f49df9e9e10891f6abdecf05fc89fdf8cb02dba7b99fc501d0b1a2acc36d93db919d31cee3cdd31de2bbe1e509f693f5f708f7b7f8f70886f8c1cb02fd92d2fd02d7d2eb9901e4d7fecb67f9b9c544ddaf8522d3939712dfa48d09e8e29304f9cbf102cea6877edbfd66ed9922a4b321b88f14c98509aceb0683e7038ef9018f000501b70138ff1e89220bb307001901b701128002000606a701bf29cb09861e8be7f7c79312878b94c4a5089abfa0cdcb0682aeb1c1b702de958aef9901d28cd3a98f6e86d09bd1328381c6df1e81e7aab90a80cd8e930980ebdd93088fb5eeb70380a3f4b102dabccfbd01e6c8dfb768e6f19945a5dcd922f7d0b312f3828109f38d9f04fee6f502cea6877fe1b167d9bd22c8bf21b88f14ded909b6d70683e703929d018a000601e501bb1e89220bbf06001a01e501e3010100001506010230290105011d200802020e0000000f05050218031816021318110c030c0a1028000b0ae101c929d509861ea5ffceb6d51296e695bab308a1d1acd4dd0687ccdcbe9102e0c5e49c9f01d3c3bc90f96ee6b1e4a732aec596a91e9bf6a6ff0a89a7b7d50988d6f0d50896bea9910382f2a5c702dcea8ddb01e891b09156000601b901e282df239683b51383baf709fbdbe9058392e313000601b901d0c768b3db22e6c921b88f14f0df09bef10683e70394fb17000601b901ed1e89220bc906001a01b901cb01000607bd01cb29d709861eab9df9b3af1299f8af9ee908a38895bcc70688d2e58aa302e182dcbeed01d3e884a5db6ef9c5a68532b79fbfeb1ea192f38d0a8b86a6af098a9fc1af0897f39ba30383b595e502dda6b3e101e8b9c0a356000501d20145ee8aad239c8dcf1386dff509fdb8ab058481f902cea6870180e6e568c5e122eccb21b88f14f4ad09c0c30683e70395c131000501d20139f71e89220bcb07001a01d201c70101000009330c181104020b13100f0b01010e14000707d70111bf02000bcf29db09861eb5dacface312a09ce2e7d508a5f5e78c9b068adef6a2c702e1fccd848901d4b194cf9f6f9feca9c132c8d492ef1eabcc8ba90a8ec483e3098db0e2e3089adcffc70384baf6a102de9effed01e989e0c75b000601b9018699c923a8a283138da9f10a80f1af0585e0a502ddaac7018193a16fb7ad22f8cf21b88f14fbc909c3e70683e70396cd30000601b9018b1e89220bcf06001a01b901be01020000000bd129dd09861ebaf8faa9bd12a3aefccc8b08a7accff485068be4feeed902e2b9c5a6d701d4d5dce4816fb2ffeb9f32d1aebcb11eb0e8d7b70a90a2f2bd098ef9b3bd089c91f1d90384fde6bf02dedba5f301e9b1f0d95d000601bc0192a19723aeac9d1390ceef0a82cdf10586cfbb02dde6d90181a9bf6fb7ad22fed121b88f14ff9709c5b90683e703979330000601bc01951e89220bd106001a01bc01b90101000011b102000bd529e109861ec5b5d0a2f112a9d3b094f708aa9aa1c3d9068df19086fd02e3b3b5ebf301d59eed8dc56fd9a6eedb32e2e38fb51ebba1efd30a93e0cff109928ad4f1089efbd5fd038683c6fb02dfd3f1ff01ea8290fd60000601bd01aab0b323bac0d1139798eb0a8686f50588ade702dedefd0181d5fb6fb7ad238ad521b88f1586b309c8dd0683e703989f30000601bd01a91e89220bd506001a01bd01b00102000001070081000bdb29e709861ed590d198ff12b389fdc29908aebedbfb97069183a9ebb302e4ea9ed3dd01d68cc5cbeb7092e1b3f532fcf28bfb1ecaf7d3fd0a98fd9bff0996e4c6ff08a39aacb30387cc97d502e188e49101eafac1b361000501b90146cec79d23ccdf9f13a187e50a8b9cbb058afba902e093b3018298d56fb7ad239cdb21b88f15919d09cdd30683e70399f131000501b9013ac71e89220bdb07001a01b901a301000603a401e729f309861ef4c6d3859b12c5f7989cdd08b787d0ea930697a7ddb49f02e7d7f0a3b101d7e7f6c8b77185d6bea933b19085871eeaa39cd10aa3b6b49b09a098ab9b08abd7d99f038addb98902e3f2c8b501eceba29f56000601eb0196f4f123f19cbb13b4e5d90a95c7c7059096ad02e2fc9f01839e896fb7ad23c0e721b88f15a6f109d7bf0683e7039d9501d2bf6ea13b831e89220be73c001901eb0111890101000045031811070e21010c0c13040103070b0301120000001a0702012f010f0905060a02010315180c0d122f000a04d2010bf329ff09861f93fcd4f1b712d8e4b2f7a108bfd0c5d98f069dcc90fd8b02eac5c1f38501d9c3a7c58371f8cbc8dd33e5adfe931f89cee5a50aadefccb709a9cc8fb708b495868b038deedabd02e6dcacd901eedc838b57000501b90147dfa2c52495d9d713c8c3cd0a9ff2d30595b1b102e5e58b0184a3bd6fb7ad23e4f321b88f15bcc528000701b901a0b902000601b901bf1e89220bf306001a01b901f101000504d2010bfb2a8709861fa8f680e49f12e5ad9a88f908c5abe8f8b706a1e4b3add302ecb9a2fdbd01dad5c8988b72c599cfd5348897a49b1f9ec195dd0ab4eb879f09afeed29f08b9e8ced3038ffa9bb502e8cdc4f101effcc3d357000601bc018fc0fd24ae82bf13d5d7c50aa6e4db0598ee8902e7d5d30184fcb56fb7ad23fcfb21b88f15cafd27000701bc01a2d102000501bc013be71e89220bfb07001a01bc01e10101000010cb02000c872a9309861fc8ac82d0bb12f89ab4e3bd08cdf4dde7b306a888e6f6bf02efa6f4cd9101dcb0f994d773b88eda8934bcb59da71fbdecdeb10abfa49fbb09b9a2b6bb08c2a5fbbf03938bbce902ebb7a99501f1eda4bf60000601dd01d7eed124d2bfdb13e9b5b90ab18fe7059e898d02eabebf018681e96fb7ad24a18721b88f15e0d127000701dd01a5f502000601dd01a31e89220c8706001a01dd01ca0102000013060e023c141a1402010a0000000f030c490c0c0c4808402c050c20000a01c0010c8d2a9909861fd88783c6c91381d18290df08d299989ef106ab9b80daf502f0ddddb4fb01dd9ed1d2fd73f1c99fa334d6c499ed1fcdc2c2db0ac4c0ebc909bdfca8c908c6c4d1f50394d48dc302ecec9ba701f2e5d4f5018fd2ad8148fc85bb24e4dea913f3a4b30ab6a5ad05a0d6cf02ebf2f50186c4c36fb7ad24b38d21b88f15ebbb0cf5ef06d88303a7c701e9bb7aa53cc11e89220c8d0b8f0a830983038101e701a5694d372321150f0b070503011310bf010101b600310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 175 0xfb102000506019501000521018d0208020e071c040c0c110718210804030110050f8b020300000f1b000576010f850200050601e50100050601e10100050601df0100052301d302302106020204190e0801010408070301010112050ed11800053501c30100050601c10100050601b70100050601ad0100050601a70100051d01a102380d21121816010122020c190c050e9f020300000e99180005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block63 (.nil))
      36 208 0x10f3020c28080712171915010e010803010e1200051e01e30100050601cd0100051801c1022d03260901101c0403160a0502000010b91300050601af0100050601a101000506019901000506018b0201000010850700052101ef021903180b0d0e1308040201181601190110050fed1600053301e70100050601df0100050601db0100053f01d5021901010f0a0b0b020c2101010118180207080202030116050fd3020300000fcb021236012b0301010c030917010d08030110050200000fc9020100000fbf02014200450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1423,2,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block64 (.nil))
      30 194 0x12d70214050118151a0f221205010c010c0e1200051a01d30215090301180c0e2f010c0507180d04010601120502000012c71b00052101b702100c0e0a151b1812051b0a0302060101100512b50203000012a11c00050601970100050601930201000012830700050601e50100051a01cf021d07122c0a0f0203340c010c0c0502000011c91500052101c1021d07151207010d0c1106130627020701100511bf0203000011bd1c00050601b30100050601a502010000118d02010900390101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1423,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 171 0xfb10200050601950100051f018d02011f122b021b10030a06050107010e050f8b020300000f19000574010f850200050601e70100050601e10100050601df0100051f01d302060b03041813041936061c070e00053701d10100053701c50100050601c30100050601b70100050601ad0100050601a70100051f01a10219071020181104030a2e0e0101010e050e9f020300000e991a0005060187020100000e8102010900430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1423,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block66 (.nil))
      36 212 0x10f50204010102031817011602662406160a010709121600052401e50100050601cd0100051e01c10208060a0e0c1229011817010907020502100502000010bb1900050601af0100050601a101000506019b01000506018d0201000010850700051f01ef020501121f2502020710270c0203010e050fed1400052d01e90100050601df0100050601db0100053b01d50214090f170c17021106011818050a060410050fd3020300000fcd020c050407250a01041418270909070601010112050200000fc9020100000fc102013e00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block67 (.nil))
      30 205 0x12d9020114221701110401011911100606031200071801d30205010d0b2e620a0602050f2407080701100502000012c71900051b01b7020242071502040d0206010a0512b50203000012a31600050601990100050601930201000012830700050601e70100051c01cf0202301e070103051a180204030d030e0502000011cb1700051d01c102012d050d03080d04042c09170c0511bf1200052701bd0100050601b30201000011a7020f05171d01090e14050118180d040701100511a502030000118d02012400390101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block69 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1283component_02Block59 hcut01) (.cons rankEight1155Head1283component_02Block58 (.cons rankEight1155Head1283component_02Block55 (.cons rankEight1155Head1283component_02Block52 (.nil)))))
      25 1633 0x12c502000b9529a509861da8ad9acead11cbb4dce29b0cc893affd8107ffaf9ec3f505eebc9ef68902d58fdfc1a701ccd69fdab16b9af290ef30ddd6e4e11d9ecdd68709dfc4c7ad08e389b8ad07f1df91bd02f6ade88f02d0cab0bf01e0ced88901909ff09b4aefc8832284958d14b5d9bb0ad98aa5068fa8b902f5b1ad7cbb8f6ff3bf64debf21ca9521c4931492f309949d0683e70386df0199000601c101e91e89240b9506001a01c101c401020000000b9929a909861db2edd2f89111d1dbb1e1d70cccd3c88ef508829df3daf905f0c990cb9d02d689fbf3d301cd9fcaabe56bc1a6f8bb30ef91d9d51da98acfb309e383c59108e69bea9107f4c8f5e102f7b3f8db02d1c2fccb01e19f959d0190d3c7d74b8ab1df2290adf114bd81f70adcf4e90691c18d02f6b7917ce7db709bcb6582cb21d69921c493149a8f0997c10683e70387eb019b000501d50137fd1e89240b9907001a01d501b901010000221a0b2302090c031728040201030e14000b09a6019f29af09861dc2cea7b6e711db95b1a0f10cd3b3eca9e30886c3f3bdbf05f3dcbb8afb02d7c1a6bf9501ce8dcaa5f36bfaf693ed3189aa89831db8e685b509e8a281e708eaf7b4e707f8e7cc9702f8fd91cd02d2f7eedd01e297f0fb66e7f99543e4e2f922a2d38712beb2a109d7c4ff04f2d58102cf9eab7daacd65b8dd21e89f21c49314a4f9099cb70683e70389bd0190000601ba019b1e89230b9f06001a01ba01a901010000129502000ba729b709861dd7cf988aaf11e7e2db9fe9088ca19debc705f7f69eb5a302d9b5dfa3ed01cfa09fc8db6cc7dfe38531ac9ff2eb1dcddff88d09ef9ffdaf08f19c98af07febb94df02fb89b2e502d4e986f501e3b8eba367b18ded449581b122bb84cf12cbc69909deb78704f692f978000501ba0183e56680f52280a721c49314b3b109a2ff0683e7038bd517000601ba01c31e89220ba706001a01ba019401020000128b02000bab29bb09861de28fd0b49311ee89b09fa5088f8ff382cb05fa83908ab702daaffbd69901cfe9ca9a8f6cee94cad131bddae7df1dd89cf1b909f2defb9308f4aeca930881a4f98302fc8fc3b102d5e1d38101e489a8b767d5d89944ad90cd22c79db312d2909509e1f08b04f7f1f578000501e501b0b166a581228cab21c49314bacd09a6a30683e7038ce117000601e501d71e89220bab06001a01e5018a0102000018301003040c08020318130408120e000000050a13052b0104720618180306100e26000501010702f70100000bad29bd09861de7afecc98511f19cdadf830890c79dce8d05fb89c8f58102daed89efaf01d08e9fc2e96d81aefeb731c6b8a2991dddbbae8f09f4beba8508f5f7e3850882d9eb9502fcd2cbd702d69df98701e4b1c78167e7fdaf44b9989b22cda9e512d5b59309e3cccd04f8e1b302cf9eab7ec6d766b7872292ad21c49314be9b09a7f50683e7038da7018d000601ba01e11e89220bad06001901ba0112850101000011f702000bb329c309861df790c187db11fad6da9e9d0894ed9db0d305fe9cf3b4df02dca4b4baf101d0fc9fbcf76dbafe99e931e0d0d1c71ded96e49109f9dcf6db08fad3addb0886f8c1cb02fe9be4c902d7d2eb9901e5aaa2df689eecf144ddaf8522dfcefb12dfa48d09e8e29304fbafed02cf9eab7f89c966ed9922a4b321c49314c98509aceb0683e7038ef90195000501bc0138ff1e89220bb307001a01bc01f60102000001070081000bbf29cf09861e96d1ea8587128dcad99cd1089db99cf5df0684c3c8b49b02df9389d1f501d2d89fb1936eae9cd0cd329581b0a31e8ccdd0950a8499f08709848ac387088fb5eeb70381ae96ad02dabccfbd01e79bda9b698ccbf545a5dcd9238499a712f3828109f38d9f0580cce179000601d3018fad67d9bd22c8bf21c49314ded909b6d70683e703929d17000601d301bb1e89220bbf06001a01d301d9010100001e052b15030b01030402031823010c011016000a01c0010bc929d909861eb0f2f6edc1129dabaddba708a4cdf1efa90689e3e4c98d02e1c4d0cfe301d48fc9fcd56f8ea0d3cb32c0d4d4c51ea6e5ffc30a8cf7aac1098bf8bfc10896bea9910383fdbfeb02dcea8ddb01e8e4f38d01908684bd45e282df23a2d7a11383baf709fbdbe90584fa9702cf9eab0180feeb68b3db22e6c921c49314f0df09bef10683e70394fb01d2bf6ea139ed1e89220bc90b930a830983038101e701a5694d372321150f0b070503011311c1010101b600290101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2236 0x131d0e2d090102011602230107060e000000160101010b10151503170118170116031023000a14e2010d852b83098614a4aefdcd89099c95adbaa706e1baa9ef830389b1e4be8d01ec84a2d8bb7bd1bceba53899b2f6cb21dc84faad0b9ed6fe8f0a8f92f98f099baa92ad03afdbd38503898e868f028383e58375dee88d42aff0e72580c5a55d000809b901058dbdcb04000509b9018fc48575d48f279c85218e8117c4830f000701af01c8af02000501af0141992183210d8507001901af010f9d0200060488019d2b9b098614c9d9f5878109ad91ccbdaf06edf3a782ab038f85eee9e501efb6dc8ca37db585c9bd3980eba1b3229a8d94850bb3af86d70aa1e2e9d73c000601b001b5f6a39d04000601b001bbd7a1b104000901b001f1c0e103000901b001b4e4d70191cc9d0184c9d75ab98927e49d17efab14000701b001cef702000601b001912183200d9d06001a01b001fd01010000010700810ef902000da12b9f098609affbd1d39b06effce6c5c7038ffec5f18901efff90aa9f7ddafcaec1399289fdef22a4b998a90bb6e8b2e30aa4f091e344000601a901b6fadba104000701a901a6d4cf03000901a901f8ddb503000901a901b5e8e30191f8a10184f1e35ab98927f0a117f6c714000801a9018301000601a901a521831f0da106001a01a901f801000606d701a32ba1098609b1b0d49e9106f181c6a7950390baf1b4db01f0a3aab99d7dedf7e183399ad9ac8d22a9cf9abb0bb8c588e90aa6b6e5e936000601a901b7bcf7a304000601a901abc0c0ad04000801a90117fcabdf04000901a901b6aae901928ea3018585e95ab98927f6a317fa9514000701a901d0c902000601a901af21831f0da306001a01a901f5010006099d01ad2bab098609b8b9e194df06f699a58f9b0392e8cb86f501f1d8ad84937ecce0ddcd39c5e693a322c3bda5950bc194b7870aae988a8736000601ac01ba8883ad04000601ac01acc1db8304000901ac018eb3b103000901ac01b8f5870192fcad0185ea875ab9892894ad188c9b14000701ac01d3a702000501ac0142e121831f0dad07001a01ac01e901000505a901db02000db92bb7098609c0f7f0d6a306fcb5e3d8ef0395d2d09ce101f3b1c9de877fbec58cd939f9c2a8d722e2c1b2810bcbc0bbab0ab7c082ab3a000701ac0195abb903000701ac01dce1b703000901ac01a489ad03000a01ac0181ab019480b90186e2ab5ab98928b8b918a1ef13000701ac01d6cb02000601ac019d21831f0db906001a01ac01da01000501ac01d902000dbb2bb9098609c2acf3a19906fdbac3babd03968efbe0b301f3d5e3ed857fd1c0bf9b3a8291d6f522e7d7b4930bcd9d91b10ab986d6b107e3ce9c8903bdd7c7bb02cbefb48301adf6cd955ac1a5bb2fb4bea518a7d7d70cf785ad0684ad9503bcc3b1019496bb0186f6b15ab98928bebb18a5bd77000701ad01d701000607de0143a721831f0dbb07001a01ad01d8010200000ecd02000dc52bc3098609c9b68097e70782d2a2a2c30398bcd5b2cd01f58ae6b7fb0180b0a9bbe53aad9ebe8b2381c5beed0bd5ecbfcf0ac0e7facf09c8c6d6ed03c0a2d3c5039897c7cf01f4f4c4c97aa0dccd42aff0e722feaeaf61001201a40184c55ab98928dcc518b7c30b000701a401d9ef02000901a4011f0dc503001a01a401cc01000602cb01cd2bcb09860786e5a1a8fb039aae83c19501f69bcef3f30180fc9785ed3acfdbf78323969dc7b50bdcdf97e70ac782cae709ce9a9fb503c2abc3cd039a88dfe701f6859ff17ae8fb9549000501a7019384c703001101a70195dccd5ab98928f4cd18c5fb0c000701a701c0ed02000b01a701cd01001a01a701c3010100000ebd02000dd32bd109860789f3c0cde5039be3868c8b01f7889da0ed0181b5899db33ae9ca81dd23a5dfcdeb0be1f599f90acbd6c6f909d2b8f5eb03c3f297d3039bbdd1f901f6f1e4af7b9f928b53000501a401a2c59903001201a4019ed35ab9892986d318d0e50b000701a401c2b302000b01a401d301001a01a401bc01020000000dd92bd70986078d81dff2cf039d9888d78101f7f4ebcde70181edfbb4f93b83b88cb723b5a1d4a10be78b9c8b0ad0aac38b09d6d7cca103c5b8ebd9039cf2c48b01f7dea8ed7bd5a98150000501a401b285eb03001101a40196e0d95ab9892998d918dbcf0c000701a401c3f902000b01a401d901001a01a401b501000601a401df2bdd098607908fff97b9039ecd8ba1f701f8e1b9fae10182a6edccbf3b9da6979123c4e3dad70beca19e9d0ad4febf9d09daf6a2d703c6ffbfdf039ea7b69d01f8caedab7c8bbff7490005019e01c1c6bd030011019e0197a2df5ab98929aadf18e6b90c0007019e01c5bf020009019e011e0ddf03001a019e01af010006019e01f12bef098603a2ec9382d901fba7a581cf0183d1c493913beaf0b79f23f3a9edf90bfbe3a4d30ae2fab3d309e7d2a5f903cbd3bbf103a2c68cd301fb90bae57dae84d9430005019801f088b303001101980198e8f15ab98929e0f11986f70c0007019801ca910200090198011d0df103001a0198019b010006019801f72bf5098601fc93f3aec901848ab6aad73c84dec1f92482ebf4af0c80f9a6e50ae7ceafe509ebf0fcaf03cd9a8ff703a3fafee501fbfcffa37de49bcf42aff0e723ffc985450012019801aaf75ab98929f2f71991e10b0007019801cbd702000b019801f701001a01980195010006019801fb2bf9098601fcdca7ccc50184b0ad8fdb3c95fd9eb5248d97f8d30c84b2d2f10aeadbd7f109eedae0d303ce9ec7fb03a4f3caf101fcc5acf77e88aaf33d000501920189f491030012019201d6fb5ab98929fefb1998fd0b0007019201ccdb0200090192011c0dfb03001a019201910100050192010dfd2bfb09860184c3a8c29d3c9eccccd32492adfae50c868fa8f70aeca2abf709f08fd2e503cee0e3fd03a5aff0f701fce9c3e17e9ab2c542aff0e7248f89d7128d87bf09bdd9a104a7d78f02cb81890199ecfd5ab9892a84fd199ccb0cf5ef06cfcd03cd9d01e795798b378521831b0dfd0b810a830983038101e701a5694d372321150f0b07050301130e8f0101018f00390101000100
      (by decide) ⟨834, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block70 (.nil))
      31 2402 0x17010f20012b0201010118120303040902040204140000001601021d18280701200c15010601260006138a010707ba0100000cab2aa909861ffdf7a6e1811398adfdd3e708dcc3b98ee906b2e4d4c6cd02f496bddaa301dfa78bb69574fc8c8a8b3595bfd6851ff3a69a830ad18cde8109c9a7b38108dbde82830398b7e6ab02f3f4d68101f587f0cd59000601d001b0f7cd2590dae114a4cf950ad0918b05a6fad713000501d00187e5ab6fa881258dab218e8116a1cd0f000701d001afe102000601d001d72183220cab06001a01d001a701010000340c03100b1e2b192d0201010c12000711b70110a102000caf2aad09862088a6e4b18d139ecabc9dbb08dfadbea4d506b4ee9489e902f58f94e1c701dfefbfd49175a282ef8f35a6deb2c11ffdd29ea70ad4c68a8d09ccb4db8d08dec7e6a70399bc9eaf02f4eda28d01f5d7abe95b000501b9014ac986e9259cdfed14ab99910ad3ca8f05a8d6eb14000501b9018891af6fcc8d2599af218e8116a8e90f000701b901b0ed02000501b9013deb2183220caf07001a01b901a00100060ceb01bd2abb098620acccfc89b713b4ae979fa108e9a0d0b18f06bc8fb2b58b02f8b5c5bb8501e1ecf6bd8376a6e2d0dd35e389f69320a1ecada50ae0cee4b709d7a3a7b708e8ba85a5039d8be2bd02f893acb701f7edbb8b56000601bc019dbc8b25c6f1d714c29c830adfd1dd05aed9b113000601bc01abbd70cab725c3bd218e8116c28b0e000701bc01b4d702000601bc01b12183220cbd06001a01bc018901010000108302000cc12abf098620b6fcb9d9c313bacad5e8f508ec8ad5c6fb06be98f1f8a702f9ae9cc2a901e2b5aadaff76ccd9b5e135f4a8d2cf20ac98b1c90ae48890c309dab0cfc308eba3e9c9039e909ac102f98bf8c301f8bcf6a760000601b601b5cba725d2f6e314c8e5ff0ae38ae105b0b5c513000501b60189d7c170eec325cfc1218e8116c9a70f000701b601b5e302000601b601c52183220cc106001901b6011082010200000ff902000cc72ac5098613c3f5b3d7b308f0a9dda7dd06c1a7919d9102fae39f8d9f01e3a1f987f97785cbcda7368e96dda920bbdab7ff0ae99e92d509df84cbd508efc2bfff039fd6eec702fac0ead501f9b48f915b000601b701d9e29125e4feb514d2d4f90ae8a0a705b2ffe313000601b70199c771a4d525e1c7218e8116d4910e000801b701b501000601b701e32183210cc706001a01b701f801000a05d301c92ac7098613c783d2fc9d08f1dedff2d306c2abf0fedf02fb9fcad0f101e3c69396f77798c6ffe93696e68bc720c0f0ba910aeafae8db09e0cb9fdb08f0f7b29103a0998ac902fafd90db01f9dbecdf50000601b301e5e9df25eb80fb14d5f9f70ae9fce905b3eded13000601b301afc971b6db25e7c9218e8116d7df0e000701b301b7fb02000501b3013eed2183210cc907001a01b301f501000601b301cd2acb098613cda091c5f108f4c8e588bf06c4b5b0c1fb02fc98a1d89501e48ec7b4f377bebde4ed36a884e88320cb9cbeb50aeeb494e709e3d8c7e708f3e196b503a19dc2cd02fbf5dce701faaba7fb50000501b3014bfdf8fb25f7868714dcc3f30aedb5ed05b5ca8114000501b3018adbcd71dae725f3cd218e8116defb0f000701b301b98702000601b301812183210ccd06001a01b301ef010006078801d32ad1098613d6caefb4af08f8e7ece9a106c7c3cfe6e502fdcda4a38b01e4fb95e1ed77f7affcb336c1f2f2dd20dadec4eb0af3ca96f909e8acc3f908f7ffeceb03a2e496d302fdaacef901fba2c0e550000601b601a28fe526898dd914e6b2ed0af2cbb305b8949f13000601b6019dd37290f92685d3218e8116e9e50e000701b601bad902000601b6019f2183210cd306001a01b601e501000502ed01e302000cd52ad3098613d9d98ed99908fa9cefb49706c8c8afc8b302fe89cfe6dd01e59faff0eb788aabaef536cac2a0fb20dff4c6fd0af5a6ecff09e9f397ff08f9b4defd03a3a6b2d502fde6f4ff01fbca9eb354000601b701ae97b3268f909f14e9d7eb0af4a7f505b982a913000601b701b3d572a2ff268bd5218e8116edb30e000701b701bb9f02000601b701a92183210cd506001a01b701e20102000001070081000cdb2ad9098613e383ecc7d708febbf794f906cbd6ceed9d02ffbed2b1d301e68bfe9de578c39dc6bb36e4b0abd520efb6cdb30afabcef9109eec7949108fdd3b5b303a4ed86db02ff9be79101fcc1b79d5b000501b6014cd2ae9d26a197f114f3c6e50af9bdbb05bbccc714000501b6018bf5db72d991269ddb218e8116f89d0f000701b601bcf102000601b601c72183210cdb06001a01b601d9010100000fcb02000ce52ae3098613f2cb88ffe90985c5848bc706d0eeadd5a30381ecac83ed01e7c180e8db79a286c385378fbd92eb2189a4d88d0b838c9daf09f6a8b8af0984dbf08d03a7b892e50381c9a5af01fe888ba3018e9dbaef4d8ed4a326bfa4cf1583ffdb0b828c8505bff2f973000501b2018ce3e573b3af26bbe5218e81178aa30f000701b201bfcf02000501b2013ff92183210ce507001a01b201ca01020000000cf92af709861491d9c1f08d0993d79df8e306db9deba5af0386c7dfa8a101eaab85fec77adfd8bc9937e5d6e19721bd80edc10b94aaf9eb0a85eb80eb0992ece5c103acceaaf90386a4a1eb028195b3af74f2baa15b000501b201debe9903000901b201c8bfdd03000501b2018ebff974e7eb26f7f9218e8117aeaf0f000701b201c58b02000601b201dd2183210cf906001a01b201ad0100050392010cff2afd0986149b849fdecb0997f6a5d9c506deac8aca990387fce1f39701eb97d4abc17b98cad3df37ffc4ebf121ccc2f3f70b99c0fbfd0a8abefcfd09978bbbf703ae94feff0387d993fd02828ccc9975a8d19755000501e001efc1df03000901e0018b90f103000601e00181ff759dfd2789ff218e8117b9990e000701e001c6dd02000501e00140fb2183210cff07001a01e001a50101000008050301010114052f015a1b0d0e1803140212000000031d0e07032902040127090a09060e2a000a01b9010d832b81098614a1a0dea89f099ae0aaefb106e0b5ca8db50388f5b8fabb01ebe088c9bd7bbec1b8e33890e3c8ad21d6eef89b0b9cfaa8890a8dcca5890999f5a09b03af99b7830388d1e0890282dc87b575cce0bb42aff0e724faeee3128d87bf09bdd9a1058cd9ad02cb8189018fae8375c289279683218e8117c0b50cf5ef06cfcd03c7e901e795798b418f2183210d830b810a830983038101e701a5694d372321150f0b07050301130f9f010101af00350101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block71 (.nil))
      28 2456 0xbcb29c909861e8583dfdee11283829fec870898d2bd82c9068180dff9ad02ddc694abc301d1dda5e6f56dede991ab31f7deaae51dfb85b3a309feacbbe108fee7f0e10897f39ba302ffcda5cb02dda6b3e101e694e3ad58000501e60145ee8aad22efe0c11386dff509fdb8ab04fdd6f702dcb2a37fc4cb6eab8322eccb218e8114f4ad09c0c30683e70395c130000501e60139f71e89220bcb07001a01e601eb01010000060101090f300f0404170215030d010b100000000a030508280312015c1437030c050701102a000a13b9010bcf29cd09861e8fb39daeed12899edeb5db089bbcc298b506838a9fbcc902debeebb2e701d2a5da84f16e93dff6af3288fd87a11e85b1b7c70a81e5e7ed0981f598ed089adcffc70380d1ddcf02de9effed01e6e49ec957000601cf018699c922fbe5cd138da9f10a80f1af04ffb38b02ddaac77ff0cf6eab8322f8cf218e8114fbc926000701d00196cd02000601d0018b1e89220bcf06001a01d001e1010100001a5c0e18040f030103090c020c12000807ba01dd02000bd129cf09861e94cafc96f3128cacfddac5089cf1c4e3ab06848eff9e9702defb96f6b901d2c9f493ef6ea6dba8f13291ccb5bf1e8ac7b9d90a83c2bdf30983bbecf3089c91f1d9038193f9d102dedba5f301e78bfc975a000601b90192a1972381e8931390ceef0a82cdf10580a19502dde6d9018086d16eab8322fed1218e8114ff9727000701b901979301d2bf6ea13a951e89220bd10e001a01b901dc0100050ac6010bd529d309861e9efab9e6ff1292c9bca499089fdbc9f997068698bee1b302dff3edfddd01d392a8b1eb6eccd28df532a2eb91fb1e94f3bdfd0a86fbe9ff0986c994ff089efbd5fd038298b1d502dfd3f1ff01e7dbb7b357000601bc01aab0b3238ded9f139798eb0a8686f50581fda902dedefd0180b2d56eab83238ad5218e811586b327000701bc01989f01e7956ea13aa91e89220bd50e001a01bc01d301000502f901c702000bdb29d909861eaec1d69f91129bf49a92d708a3fad1d9f90689a6de869d02e1a8f0c8d301d3fef6dee56f85c4a5bb32bcd99cd51ea4b5c4b30a8c91ec91098b9d919108a39aacb30383df85db02e188e49101e8d2d09d5a000501bd0146cec79d239ff4f113a187e50a8b9cbb0584c7c702e093b30180f4db6eab83239cdb218e8115919d28000701bd0199f102000501bd013ac71e89220bdb07001a01bd01c60102000001070081000be729e509861ecdd08f8fb512aec9d5efd308acb8e19bbd068fc39ccff102e492f5debf01d5d893b8d96ff7a8d4c732f0b5b2891ec3b9d19f0a96bdf0b50994c589b508abd7d99f0386ecade702e3f2c8b501eac181f161000601bc0196f4f123c4849513b4e5d90a95c7c70589dc8302e2fc9f0181f8e76eab8323c0e7218e8115a6f127000701bc019d9502000601bc01831e89220be706001a01bc01ab01010000119302000bf329f109861eecdec7ffd912c19f91cccf08b4f6f0dd810695dfdb99c502e6fcfaf4ab01d7b1b092cd70e98d83d333a491c7bd1ee2bdde8b0aa0e9f4d9099ded81d908b495868b0389f9d5f302e6dcacd901ecafb3c560000501cc0147dfa2c523e893b913c8c3cd0a9ff2d3058ef0bf02e5e58b0182fcf36eab8323e4f3218e8115bcc528000701cc01a0b902000601cc01bf1e89220bf306001a01cc0192010200000924010218390f01080e0007038c01118302000bfb29f909861f81bdc39ff112cdd88edff708bacafb88d90699f2da9ffd02e8eea982f301d8c298cec571b4facddb33c6cf80b51ef795e6d30aa7dcccf109a487d1f108b9e8ced3038c82c5fb02e8cdc4f101edcea9fd5b000601bc018fc0fd24809dd113d5d7c50aa6e4db0592a8e713000501bc0183d4fb6eab8323fcfb218e8115cafd0f000701bc01a2d102000501bc013be71e89220bfb07001901bc0111820102000010eb02000c872a8509861fa0cbfc909512e0adcabcf308c3898aca9d06a08f98e9d102ebd8ae98df01da9bb5a8b972a6defce733faab95e91f9699f3bf0ab288d19509adafca9508c2a5fbbf038f8fee8702ebb7a99501efbcdbd161000601d001d7eed124a4acf513e9b5b90ab18fe70597bda313000501d00184d9876eab8324a187218e8115e0d10f000701d001a5f502000601d001a31e89220c8706001a01d001ea010200007311440902041918090a05010c12000707a50110df02000c8d2a8b09861fb09398c8a712e9d8a8abb108c7a892aaff06a39db88ebb02ed8db0e3d501db8883d5b372dfd194ad349499a0c31fa5dbf9f50ab79ed3a709b283c6a708c6c4d1f50390d6c28d02ecec9ba701f0b3f4bb5b000501b90148fc85bb24b6b4c713f3a4b30ab6a5ad059a87c114000601b9019b8d6eab8324b38d218e8115ebbb0e000701b901a7c702000601b901c12183220c8d06001a01b901de01020000000c912a8f09861fbac2d698b312eff4e6f58508ca9297c0eb06a5a6f7d1d702ee8687eaf901dbd0b7f3af7385c7f9b134a5b7fcff1fb087fe990abad7ffb309b590eeb308c9aeb6990391dafa9102ede4e7b301f183afd75d000601b9019494d724c2b9d313f9eeaf0ab9deb1059be3d513000501b90185c7916eab8324bf91218e8115f2d70f000701b901a8d302000601b901d52183220c9106001a01b901d701000601b901972a9509861fca89f2d0c512f99fc4e3c308ceb19fa1cd06a8b596f6c102efbb8ab5ef01dcbd86a0a973beba90f734bfa687d91fbfca84cf0abfee81c509b9e4eac508cdcd8ccf0393a1ce9702ef99d9c501f1fac8c156000601b901b8abc124d4c1a51483dda90abef3f7059eadf313000601b90189976eab8324d197218e8115fdc10e000701b901aaa502000501b9013cf32183220c9707001a01b901cb01000601b9019f2a9d09861fdee8edf0dd1385d8c1f6eb08d485a9cda506acc895fcf902f1acb8c4b701ddcdeedca1748aa7daff34e1e3c0d11fd4a28d970ac6e0d9dd09bfffbadd08d3a0d5970395aabe9f02f18af1dd01f399bef956000501b90149e8c9f924eccbbd1490f1a10ac5e5ff05a1e69b14000501b90186e19f6ebbdd24e99f218e81168bf90f000701b901acbd02000601b9019b2183220c9f06001a01b901bd01000501b9010ca32aa109861fe998abc0e9138bf580c0bf08d6efaee39106aed1d5c09502f2a58fcbdb01de96a2fa9d74b09ec08334f3829d8d1fdece91bb0aca9a85e909c38ce2e908d68ab9bb0396aef6a302f283bde901f3e8fa95018e9dbaef4a80d99524f8d0c91497bb9d0ac99f8305a3c2af02cb818901878da36edfe924f5a3218e811693950cf5ef06cfcd03adc901e795798b3daf2183220ca30b810a830983038101e701a5694d372321150f0b070503011310b5010101b600350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xfaf0200050601a7020100000fa10211030424020a180a0b3708010802010110050200000f9f021a060c04023011020202310207030506010112050200000eff3900051b01fb0219180819270c18020a010a050ef9020300000ef71600050601eb0100050601dd0100050601db0100050601cf0100050601c50100050601bf0100050601b70100050601b101000506019d010005060197010005060193020100000e9102010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block73 (.nil))
      36 204 0x1185020f0306160d132a29190102040c0511831300051f01ed0100051f01e10222010107114202011b1a110201030e0510df1400055a01d90100050601cf0100050601bf0100050601b90100054801ab02160f2808182c041103050a0510a902110416112d080401010a330106060e0504000010a3021e14161a09080402010b2203020c08010101120510a102030000108b0201000010854900050601fb0100050601f70100050601f10100050601e70100050601e50100050601db020100000fcd02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block74 (.nil))
      34 244 0x138d020404021815151d011701180c01040701100502000013811a00051a01fb020403050230111b03190a1b0c0c0f00053401ef0100050601df0100050601c90100050601bd0100052201b902010204011305021818303a0b03061002180d0804140502000012a902010000128b2300052001f302110501191104022a06010f09170d01090102121500051c01ed0100053301e5021d010e101830180f05040b020b010e0502000011df02173501060f3a160203090b020c0511dd2800052901d70100050601c90201000011af02361101150317170213020201181701110701120511ad02030000119502012600410101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1409,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xfaf0200050601a7020100000fa3021104070c0c0b251302010204280d0608010112050200000f9f0201090c1c041a0f1308210c040c050200000eff3500051f01fb02050119121e0d03050714181007020e050ef9020300000ef71a00050601eb0100050601dd0100050601db0100050601cf0100050601c50100050601bf0100050601b70100050601b101000506019f010005060197010005060193020100000e9102010900430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1409,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block76 (.nil))
      36 237 0x1185020c06110806101a1d01181c0d03020102100511831700051f01ed0100051f01e102180203092a08100e3801060c05030e0510df1400056201d90100050601cf0100050601bf0100050601b90100055001ab027106012e02170104040e0101300d06020301120510a9021e020414182902110c1a070107080e0504000010a3020f1f0f0b0b0d16010116021503090a010401120510a102030000108b0201000010855100050601fb0100052101f902050502010e070418041460164207010110050ff7020300000ff11c00050601e90100050601e50100050601db020100000fcd02010900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block77 (.nil))
      34 241 0x138d026a07040102481204270b090702030301100502000013811a00051c01fb0220050126170a01181802070e01011000062e01f10100050601df0100050601c90100050601bf0100051c01b9020d01160d0a0345021b07010b0202100005420112a902010000128b0800052001f30215032e0207110d0407180f09020601070801121500051c01ef0100053701e5021a0b033a15010210081a070906010e0502000011e1020802120a0d0b48160b04040103010102100511dd2c00052701d70100050601c90201000011af026609022f070110081601012005080319100511ad02030000119502012400410101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block78 (.cons rankEight1155Head1283component_02Block75 (.cons rankEight1155Head1283component_02Block72 (.nil))))
      27 2081 0x80518341315024a184502010a02010c100000000e0802230d0315181305180b070302021025000b03b0018f298d09861ce9bbc3adad11a5d6f59b9b0cad99c1b88107ee9befbaf505e1f2a7898902cfb3fabea701c99f96a5b169b4f3a5ef2ff591bfe11cdff0f38709cad0a6ad08d0a097ad07edc0bb8702f08add8f02cf95bead01dceceb89018fd2ad8149cef98321bb948d1489f2bb0ac291a5068c83bb02ef90ad7ab08f6fb7ad64a8ad21b88f218e81148889098fa70683e703858d0194000601bd01cb1e89240b8f06001901bd01138902000606a90193299109861cf3eb80fdb911abf3b3e4ef0cb1d2b7a3bd07f185f4d0e105e3fbe6cca502d0acd1c5cb01c9e7cac3ad69daea8af33086b09c9d1cea9cf7ab09ce89d2b908d3adbfb907f0aa9fab02f18f959302d08e8ab901ddbca6a564d5cbcb439cb5a521c7999912aad4ad09cd99f304e5ccdf74000501ef01dc9364ccb921c493218e81148fa50992cb11000501ef019901000601ef01df1e89230b9306001a01ef01fd010100001f020201230d16110419120504010c010b16000507f8010f050101030e2002082701150102180c030a12000c07e20195299309861cf982dfe5bf11af81d389d90cb3eef2999b07f2baf79bd705e580c6adf302d0e8fd899d01ca8be4d2ab69ede5bdb5308effcabb1cefb2f9bd09cfe6a8bf08d4f493bf07f1df91bd02f1d1b19502d0cab0bf01dde483f364e7d39d43a8bcf321cd9bdf12adf9ab09cef6b504e6bae902cb81897af29564debf21ca95218e811492f309949d0683e70386df0190000601c001e91e89230b9506001a01c001f701000507e201ed02000b99299709861d83b29db5cb11b59e91d3ad0cb8a7e884d707f5a4fcb1c305e78a85f18f02d1e1d490c101cad498f0a76a93dca2b930a09ea6f71cf9defde109d39fd4cb08d881bbcb07f4c8f5e102f2d5e99902d1c2fccb01deb3bf8f658be2c143c0cc8f21d9a0eb12b4c3a709d2afb904e896fd78000501bd019e996582cb21d699218e81149a8f0997c10683e70387eb17000501bd0137fd1e89230b9907001a01bd01ec01020000000b9f299d09861d92f9b9eddd11bec8efc1eb0cbefd98e5f107f9c48492a505ea98a595f902d396d6dbb701cbc0e79da16accceb9ff30ba8cb1d11d89a1849709d8b5d6dd08dcd5b7dd07f8e7cc9702f49cbd9f02d2f7eedd01dfaad7f965c1f9b743e4e2f921eba8bd12beb2a109d7c4ff04eae19b02cb81897be09f65b8dd21e89f218e8114a4f9099cb70683e70389bd0197000601bd019b1e89230b9f06001a01bd01db01000601bd01a729a509861da7d8b58df511cb81ecd5930cc7ef84bce907ff988ebdfd05eeaba49cb102d58884e9ff01ccd1cfd9996b98bc848730dcc9eac91d9df98cdf09dfa8aef508e2f087f507febb94df02f6a5ada702d4e986f501e0c9ceb1668a97ff449581b12283b2d512cbc69909deb78704ee99c374000501bd01b8a76680f52280a7218e8114b3b109a2ff0683e7038bd517000601bd01c31e89230ba706001a01bd01c50100050891010bab29a909861db287f2de8111d19eab9ee70ccca7faa8a508828293d3e905f0b4e3dfcd02d680dbf1a301cd9a83f7956bbeb2e98b30ede8c7851da8a5918309e2e1db8108e5fdb0810881a4f98302f7a9e5ab02d5e1d38101e19989cd66aea7a344ad90cd228fb7e112d2909509e1f08b04eff5d775000501eb01e4ab66a581228cab218e8114bacd09a6a30683e7038ce117000601eb01d71e89230bab06001a01eb01bb010100000b080a06252b04011825010801020e0000000501011902131d16010b0a041205010f0901122a000b04ee01ad29ab09861db79fd1c68711d4accac3d10ccec4b59e830883b7969edf05f1b9c3c19b02d6bd87b4f501cdbe9e86936bd1ae9bcd30f6b7f5a31dadbb939509e4beb18708e7c484870882d9eb9502f7ec81ad02d69df98701e1c0e79b66c0aef544b9989b2295baa712d5b59309e3cccd04f0e3e102cb81897cfaad66b7872292ad218e8114be9b09a7f50683e7038da70190000601ba01e11e89230bad06001a01ba01b50101000012a702000bb329b109861dc6e6edfe9911ddd7a8b28f0887d69dffc105f4c7e2e68502d7f289ffeb01ceaaecb38d6c8aa0b3933190a5fffd1dbcfd99cb09e9d4b39908ec9880990886f8c1cb02f9b2d5b302d7d2eb9901e2b8808566f6c5eb44ddaf8522a7c1f912dfa48d09e8e29304f3adff02cb81897dbcb366ed9922a4b3218e8114c98509aceb0683e7038ef90194000501bb0138ff1e89220bb307001a01bb01a601020000128902000bbf29bd09861de5f5a6eebd11f0ace48f8b089094adc18505fae4a1afd902dadc8f95d701d084898d816cfc84e29f31c48295b11ddc81a6b709f480b7bd08f5bff8bd088fb5eeb702fcbffdbf02dabccfbd01e4a6b1d960000601f401a5dcd922cbd19d12f3828109f38d9f04f8c2bb02d9c9b77ec0bf6eab8322c8bf218e8114ded909b6d70683e703929d2f000601f401bb1e89220bbf06001901f4011288010200000600060101010e1e03011303027304012e020d0b011600000002020201010102011813050a6b120602011503180c080401182d000a01bf010bc929c709861dffec80f6db11fff480c79d08979dbab7d305fffc8097df02dd89e8e7f101d1b98bd7f76ddaeddee931ef8efcc71df5efb19109fccfe5db08fda19cdb0896bea99102ff8b89c902dcea8ddb01e5ed85df018e9dbaef45e282df22e9ddfb1383baf709fbdbe904fce8ed02dbf6917faec96eab8322e6c9218e8114f0df09bef10683e70394fb01d2bf6ea139ed1e89220bc90b810a830983038101e701a5694d372321150f0b070503011311ef010101b5002d0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2122 0x1119120c24150101222102030c000a04a3010f8b02000da12b95098614bd9896b08309a7b9c4ad8d06e9ddb29081038d9396e4af01eea58dd5e97ce8e2cbb738de95c5992285a6c38f0bacb7c1850a9bc3ea8541000601b201b3ebf8d704000701b201a6d4cf03000901b201e2fda303000901b201b2db850190f3d70184f1e35ab98927f0a117f6c714000801b2018301000601b201a520e5200da106001a01b2018a010200000f8902000da32b97098614c0a3cbf0c909a8eda2bee706eae199a5c3038dcf8bbfcd01eec986f2fb7cfbcce0e538e6dd898b228ab7ebed0bae92cecf0a9d8989cf46000601a901b4add8c504000601a901abc0c0ad04000901a901e6c8a903000901a901b39ccf019189c5018585e95ab98927f6a317fa9514000811a001c901000601a901af20e5200da306001901a9010f8802000608c401ad2ba1098609afeff997a906eff49d918d038ffad387e301effce584d57dd9dfcbcb3991c2dcc522a48eb7c30bb6da92c10aa4e3a7c107dcc5e1af03b6f6b7eb02c9c1f5e501acc1db8359ef88ed2f89b5b317f8bfc70ceba5eb05feefc303b5e4c10191f6eb0185ea875ab9892894ad188c9b73000701c201d3a702000501c20142e120e51f0dad07001a01c201fb01000505f0010558020114041c0b04030101010d000804ae010eed02000db92bad098609b8a6ae81c506f68b8892990392e28fab9701f1d4bcb3c17ecadccbdf39c4eff3f122c2f6abf70bc0fce3fd0aae82e4fd09c089aa8103ba80f6ff0395ade3ab01f39bbbcd78c6899753000501ac01dfad8b03001101ac0192f9ff5ab98928b8b918a1ef0c000701ac01d6cb02000b01ac01b901001a01ac01ec01000501ac01eb02000dbb2baf098609b9da8c939f06f78eefa7db03939e8486b501f1f8b5d0d37eddc6e18d39cdb7b7e322c887d4d50bc2d7f1c70aafc884c709c1be9c9303bac2d6ed0395ea89b101f3bfd2b778d880b552000501ac01e4c2d103001201ac018fed5ab98928bebb18a5bd0b000701ac01d79102000b01ac01bb01001a01ac01ea01000506f801df02000dc52bb9098609c0dce2ebe106fca1f393a50395c9cbcecb01f3ac93e2ad7fbbd9cbf339f89d8b9d22e1dea0ab0bcb9fb5b90ab7a2a2b909c8c6d6ed03bd8bb693039897c7cf01f4f4c4c979b1d4cb41f3cae122feaeaf5a001101d60193fd935ab98928dcc518b7c30c000701d601bee502000b01d601c501001a01d601de0102000015012d06161001010305260a1104030110000000022907050128022b04070c0302020e28000a0bb8010dcd2bc1098609c6abdbb2c90780b18fe9ad0397b99ebbc301f4bbf8d6f501808782a1ab3a9abb9ae522f6a3c3a30bd28bebe10abdb7a0e109ce9a9fb503bf92b5cb039a88dfe701f6859ff179f9b1c350000501ab019384c703001101ab0194d4cb5ab98928f4cd18c5fb0c000701ab01c0ed02000901ab011f0dcd03001a01ab01d50101030007059701cf02000dd32bc709860783bcc5a9f30398ecfccd9d01f5a7e4aeab0180bfc0e1b53ab491e6bb2385d7bdbd0bd79d94bf0ac286ffbf09d2b8f5eb03c0d7d595039bbdd1f901f6f1e4af7aaf979d4d000501a401a2c59903001201a40196955ab9892986d318d0e50b000701a401c2b302000b01a401d301001a01a401ce01000508dc010dd92bcd09860786c7faeab9039aa0dadef701f693d085e10180f7ffa1bf3acde8b29123958bb7d70bdcaebd9d0ac6d6de9d09d6d7cca103c29cf4df039cf2c48b01f7dea8ed7ae4fcf74a000501a701b285eb03001101a70195d7df5ab9892998d918dbcf0c000701a701c3f902000b01a701d901001a01a701c7010100000ec102000ddf2bd309860789d3b0aaff039bd4b8f0d101f6ffbbdd970181b0bde1c93ae7befde723a4bfb1f10be1bfe5fb0acba6bcfb09daf6a2d703c3e294a9039ea7b69d01f8caedab7b9ae2d153000501a101c1c6bd03001101a1019699a95ab98929aadf18e6b90c000701a101c5bf02000901a1011e0ddf03001a01a101c001000502c601ad02000df12be50986039fefd3a5df01f9c2fee3b90182d9f9a1e73bb4c2e0e923d2dba0bf0bf0f3e0950ad995d99509e7d2a5f903c8b1f38703a2c68cd301fb90bae57cbc93df47000501a501f088b303001101a50197de875ab98929e0f11986f70c000701a501ca9102000b01a501f101001a01a501ac01020000010700810ea702000df72beb098603a1a3b1b7b901faaeeabaef018392b7e1f13bce99acbf23e28f9ad90bf68588f30adde5b7f309ebf0fcaf03c9f792d103a3fafee501fbfcffa37cf1f9b941f3cae123ffc98559001201a1019fd15ab98929f2f71991e10b000701a101cbd702000b01a101f701001a01a101a601000501a101a302000dfb2bef098603a29b9aedf501faf6dcf5930183b88c8ccd3bdfa8b4a323ecb1ec950bf9bba4870ae0eff78709eedae0d303cafad2ad03a4f3caf101fcc5acf77d95e7f5470005019b0189f491030012019b01cbad5ab98929fefb1998fd0b0007019b01ccdb020009019b011d0dfb03001a019b01a2010005019b01a102000dfd2bf1098601fb9ad692a50183caf6a1fb3be7eff89523f1c394f30bfb96b1d10ae2b596d109f08fd2e503cbbcb29b03a5aff0f701fce9c3e17da7df9341f3cae1248f89d711fccec94d000d018f0198e19b5ab9892a84fd199ccb0c0007018f01cd9d020009018f011c0dfd03001a018f01a0010200000e9502000e892bfd09863c9b9d8fc12490ab89a70c85b9838d0aebd4d48d09f8ccffd103cec6f1af03a899d59b01fec2ccdd7e93aac7428a909924ae8afb1282e1c109b58ad704a3e1f902c8d4af0199e4af5ab9892aa98919b29f0cf5ef06c9cb03d0a901e5c3789d36d320e51a0e890af70a830983038101e701a5694d372321150f0b07050301130e940102019200370101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block80 (.nil))
      31 2677 0x505f101bf02000cab2a9f09861fe0f09884f71386f6c1cfe108d4cd9298cf06acfceb9acb02f1c4b0ddc501dddc9d9ec37491eadf9d34e5999fd31fd6a8dfe50ac7b89ff709c0cea2f708dbde82830395c4e0fd02f3f4d68101f3a9a0cb5a000601b901b0f7cd24eefd9714a4cf950ad0918b05a291f113000501b90186e9fd6fa881258dab20eff716a1cd0f000701b901afe102000601b901d720e5220cab06001a01b901be0100060efe01af2aa309861feb969fdc8b138d8dacd0ed08d7b4cebc8306af84b9c5cf02f2bc9a948101dea48fd8e774b7bf89f934f6a8a7b71fe0cbb1a10acaeebb8b09c3d8e28b08dec7e6a70396c8a0d902f4eda28d01f3f893cf56000501bc014ac986e924faf7ab14ab99910ad3ca8f05a3ecbd14000501bc018795d96fcc8d2599af20eff716a8e90f000701bc01b0ed02000501bc013deb20e5220caf07001a01bc01b701010000109f02000cbd2ab10986208f9bbacd9113a2dda394d708e19ee1b7f906b69f8bdc9d02f5dfcb92d301e09fe0a4e575bba69fbb35b29d82d52084c4ceb30ad6ec9a9109cebdbf9108e8ba85a5039a94bfdb02f893acb701f68ca69d60000601bc019dbc8b25a4e2f114c29c830adfd1dd05a9e9c713000601bc01aedb70cab725c3bd20eff716c28b0e000701bc01b4d702000601bc01b120e5220cbd06001a01bc019e01000502fc019902000cc12ab509862099c1c2a4a513a8f48e95e308e4869ddbad06b8a6da87a102f6d7b4c98f01e0e7d2df8975e0faca9735c3ac8ab9208ee79fef0adaa2b5a509d1c7fea508eba3e9c9039b97ffb702f98bf8c301f6db99a15a000601c001b5cba725b0dd8514c8e5ff0ae38ae105abc49313000501c00188dab770eec325cfc120eff716c9a70f000701c001b5e302000601c001c520e5220cc106001a01c001980102000001070081108f02000cc72abb098620a8facde78313b296aed7b508e8a1b890bb06bbb28fc7e702f88b92dae901e1d3beb6bf7699b98aa135dd82d68f209e9b9a890adfb3de8309d697dd8308efc2bfff039cdd9f8102fac0ead501f7d1c5e764000601bc01d9e29125c2d4a314d2d4f90ae8a0a705ae8c8513000601bc019c8171a4d525e1c720eff716d4910e000801bc01b501000601bc01e320e5220cc706001a01bc018e01020000108b02000cc92abd098620ae8dd1d2cd13b5a1e497fb08e9d596a29506bcb5f6dda902f8c787b68701e1f7b7d3d176aca39fcf35e5ca9a8120a3acc2e70ae18eebcd09d7dcfccd08f0f7b291039d9efeef02fafd90db01f7f8ffa960000501cc014be5e9df25c8d1ad14d5f9f70ae9fce905aef9ab14000601cc01b1ef71b6db25e7c920eff716d7df0e000701cc01b7fb02000501cc013eed20e5220cc907001a01cc018a010200002a03091e181533090801010202020e140007039a01108502000ccd2ac1098613bbb8cf998708ecbcd2c5c906bebdc588ad02f9bef0ecc301e2bfaa8df576d1f7caab35f6d9a1e520adcf94a30ae4c586e109dae7bbe108f3e196b5039ea2becb02fbf5dce701f8c7f2ad55000a01b601d4cbc103000901b601b0d3f703000501b60189ddcb71dae725f3cd20eff716defb0f000701b601b98702000601b6018120e5210ccd06001901b601108402000504cf01fb02000cd32ac7098613c4daefdad908f0d7ecfad706c1c8fac8f302faf2cefe9d01e3ab95e5ab778ab68ab53690afedbb20bd838ebd0ae9d6afbf09dfb79abf08f7ffeceb039fe7de9502fdaacef901f9be9ef354000a01e301e6c2df03000901e301b39be903000601e3019f957290f92685d320eff716e9e50e000701e301bad902000601e3019f20e5210cd306001a01e301fa010200001104010259020203100813030203090b010112000000650c02020102050f1c0315182d031801102c000a0ba6010cd52ac9098613c7e6a59b9f08f28bcb8cb106c2cce1deb502fbaec3d9bb01e3cf8f82bd779da09fe33698f7b1ad20c294b79b0aebb1bd8909e0fcba8908f9b4defd03a0a9be8302fde6f4ff01f9e5d8b551000a01b601ecbfe903000901b601b4898f03000601b601b58372a2ff268bd520eff716edb30e000701b601bb9f02000601b601a920e5210cd506001a01b601f7010005049e01ef02000cdb2acf098613d188c5dcf108f6a6e5c1bf06c5d8979efb02fce2a1eb9501e4bafad9f377d5dedfed36b2cdfd8320d1c8b1b50af0c2e5e709e5cc98e708fdd3b5b303a1eeddcd02ff9be79101fadc84fb54000901b60125feb78704000901b601b6d18103000501b6018af6cd72d991269ddb20eff716f89d0f000701b601bcf102000601b601c720e5210cdb06001a01b601ee010005078401df02000ce52ad9098613e0c1d19fcf08fda9bc9a8106caeb9b8ac502ff8de9b3ab01e5eed8ebcd78b3f1cad336ddb3d0bd20eb9efd8b0af98aa9d909eda6b6d90984dbf08d03a4b7bcf30381c9a5af01fca1a4c5018d9ca09941f3cae1269ca8b961000901b201baf3bf03000501b2018be3f373b3af26bbe520eff7178aa30f000701b201bfcf02000501b2013ff920e5210ce507001a01b201de01000502e7010cf92aed098613ffb3e8a58b098baee9cb8506d591a2e1d90383e4f8c3d701e8d6958f8179f097a09f37b2fef7b1219ecc94b70b8a99b1bd09fcdaf2bd0992ece5c103a9c8fbbf0386a4a1eb01ffabe3d97488a1d755000501b501bd8e9f03000901b501c3b8bb03000501b5018dbebf74e7eb26f7f920eff717aeaf0f000701b501c58b02000601b501dd20e5210cf906001a01b501c101000502e701b902000cff2af309861488d688e6dd098fca84809306d89cd8a29f038598d6d5b101e9c280e6b77aa8d5e0a937ccd5c38721ae808ed10b8faada9b0a81aad19b09978bbbf703ab8e9b890387d993fd0280a2909f74be87b158000501b201ce82a903000901b201c68002000701b2018089759dfd2789ff20eff717b9990e000701b201c6dd02000501b20140fb20e5210cff07001a01b201b80100050499010d832af70986148eecf3e7e90992b1c0a3c706daa4a6cda3038690c08bed01ea89f3a0db7aceaa8b8537dde4caeb21b8a2e08d0b92e0f5af0a84b590af0999f5a09b03ac91dae50388d1e0890280f183a374e1f5ed55000501b501d9a58503000901b5018cd9ad03000601b501abe575c28927968320eff717c0b50e000701b501c7e902000601b5018f20e5210d8306001a01b501b3010100000fb102000d852af909861491f8a9a8af0993e59eb5a106dba88de2e50386ccb4e78b01eaadecbded7ae194a0b337e6ac8edd21bdb488eb0b94bc82f90a85faaff9099baa92ad03acd3bad303898e868f028198bce574f3ed8b41f3cae124def6b311fccec909b58ad7058dbdcb02c8d4af018ec1d375d48f279c8520eff717c4830186000701b201c8af02000501b201419920e5210d8507001a01b201b0010200000f9102000d9d2b91098614b781abaef709a4d28889d906e7d5e3e4fd038c9badadf301eddd9b9bc57cc38ea0db38cd86bdb521fb83f1d30ba981a5f10a98b9aaf107dcc5e1af03b2e8b8fb02c9c1f5e501baace1c759ef88ed2f89b5b317dbe7970ceba5eb05feefc303b1d7f10190c7fb0184c9d75ab98927e49d17efab0cf5ef06c9cb03cef701e5c3789d429120e5200d9d0af70a830983038101e701a5694d372321150f0b07050301130f90010201b5003b0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block81 (.nil))
      28 2300 0x11fd02000bcf29c309861df484e7b0ab11f8e9a4b6cd089481a7eaa305fdcde1bcef02dc80b7f8e101d0e6d4e2876dafd788d931dbbeecd71dea8c8e8109f8d9afab08f9dcf6ab089adcffc702fdf4a7b902de9effed01e592caef5b000601bc018699c922dc83cb138da9f10a80f1af04faee9d02ddaac77efcb96dc6e522f8cf20eff714fbc926000701bc0196cd02000601bc018b1e89220bcf06001a01bc01fc0102030008069801d129c509861df997eb9bf511fbf4d9f7930895b585fbfd05fed1c8d2b102dcbcacd3ff01d18acdff996dc2c19e8731e486b0c91def9db6df09fab4bcf508fba295f5089c91f1d902feb687a702dedba5f301e5ba84b156000601ce0192a19722e280d51390ceef0a82cdf104fbdbc302dde6d97f92a76dc6e522fed120eff714ff9726000701ce01979302000601ce01951e89220bd106001a01ce01f7010100000c180417440517011502010111000b0dee010bd529c909861e83bdf2f38912828bc4f89f08989cc29fb10680d996fdb502ddb4968abb01d1d2c0b9bd6de895c8e331f595b8ad1df9c0889b09fdead88908feacd589089efbd5fd02ffb9c78302dfd3f1ff01e688f7b557000601d501aab0b322edfae9139798eb0a8686f504fdb68f02dedefd7fbe836dc6e5238ad520eff71586b326000701d501989f02000601d501a91e89220bd506001a01d501ed010100000f08100a18080c040a0704022f02160101011218000804c901e102000bdb29cf09861e92f6feb5e7128bade5b9f1089cb7dcd4bf0683e4ccbdfb02dee7f49c9501d2beac90f36ea0d488ed328eec84831e88f482b50a82fc80e70982fcb3e708a39aacb30380fee6cd02e188e49101e6ffa3fb5a000501b80146cec79d22fff28713a187e50a8b9cbb04fffe8102e093b37fffcd6dc6e5239cdb20eff715919d27000701b90199f102000501b9013ac71e89220bdb07001a01b901e00100050dd6010be729db09861eb1e995bba3129df2a6bd9508a4ee91bedb0689fbb7bf8702e1cfb0bfc901d49683bfdf6f91d1898132c2999baf1ea7dbf6e90a8d9ed2a3098c9bf1a308abd7d99f038489a5e102e3f2c8b501e8ebfd8757000601bd0196f4f123a3e0c313b4e5d90a95c7c705858de513000501bd018182e16dc6e523c0e720eff715a6f10f000701bd019d9502000601bd01831e89220be706001a01bd01c501010300070391010bf329e709861ed0dbacc0df12b0b6e7c0b908ada4c6a8f7069092a2c09302e4b6ece2fd01d5eddaeecb7082ce899532f5c6b2db1ec6c3eb9d0a97c1a3df0995bbaedf08b495868b038793e4f502e6dcacd901ead8d69357000501d40147dfa2c523c7ceff13c8c3cd0a9ff2d3058a9dc914000601d40185f56dc6e523e4f320eff715bcc50e000701d401a0b902000601d401bf1e89220bf306001a01d401ab01010000090f0e150b02303006080301030101021016000707d101119b02000bfb29ef09861ee5a7bbef8712bce4bdc2d108b2f3beefdf0694a1bf969b02e6a6bfcff501d6fdbfe39370cdf6decd3397e4c2a31edb898e950a9eadda87099bd0ad8708b9e8ced303899ae4ad02e8cdc4f101ebf6bc9b5b000601bd018fc0fd23dfc3a713d5d7c50aa6e4db058dd2e113000501bd0182ddad6dc6e523fcfb20eff715cafd0f000701bd01a2d102000501bd013be720e5220bfb07001a01bd019a0102000001070081000c8729fb09861f8499d2f4c312cfa8fec5f508bba9f3d9fb069ab8aa97a702e98dfbf3a901d8d59791ff71bef3dee133cb91d9cf1ef9f182c90aa8d0abc309a4efeac308c2a5fbbf038ca5a3c102ebb7a99501ede395a761000601bc01d7eed12483b1e313e9b5b90ab18fe70592e2c513000501bc0183e0c16dc6e524a18720eff715e0d10f000701bc01a5f502000601bc01a320e5220c8706001901bc011181020005069301f702000c8d2a8109861f93d2deb7a112d8cb9f87c708bfc58e8f89069dc3dfd7ed02eac1da858301d9c182e9b571f7b29eeb33e4e8a5a51f89a4fce30aade1d4a109a9bfc9a108c6c4d1f5038deac38b02ecec9ba701eed9c1ed5a000501bc0148fc85bb2495a98113f3a4b30ab6a5ad0595aab714000601bc01a28b6dc6e524b38d20eff715ebbb0e000701bc01a7c702000601bc01c120e5220c8d06001a01bc01f601000501bc01ef02000c912a8509861f9df8e68eb512dee28a88d308c2accab2bd069fcbae82f102ebb9c3bbbf01da88f5a3d9729d86c9c733f5f7ad891f93c7ce9f0ab197efb509acca88b508c9aeb699038eee82e702ede4e7b301efa8b4f15a000601bc019494d724a1a39513f9eeaf0ab9deb10597858313000501bc0184cde76dc6e524bf9120eff715f2d70f000701bc01a8d302000601bc01d520e5220c9106001a01bc01ee0102000010e302000c972a8b09861fadb1f1d19312e884aacaa508c6c7e4e7cb06a2d6e3c3b702eceda1cd9901daf4e0fb8f72d5c589d1348fcdf8df1fa2fbc8b90ab6a9989309b199e79308cdcd8ccf0390b3a2b102ef99d9c501f09ee1b760000601df01b8abc124b39ab31483dda90abef3f70599ccf513000601df018fb16df3c524d19720eff715fdc10e000701df01aaa502000501df013cf320e5220c9707001a01df01e201020000020c012f02460a0308120b010c0000001d0845032d01040a080201020c22000a02fc010c9f2a9309861fc1fe80ffbb12f4b280ccbd08cc96ddaeb306a6e68099bf02eedcf4ba9101dc84c5efd773a0eddf8934b1ec88a71fb7c0ebb10abd95cebb09b7aee5bb08d3a0d5970392baa1e902f18af1dd01f1bcc7bf57000501bc0149e8c9f924cb8edb1490f1a10ac5e5ff059d828d14000501bc0185e6e96ebbdd24e99f20eff7168bf90f000701bc01acbd02000601bc019b20e5220c9f06001a01bc01d30101000010cd02000ca32a9709861fcca488d6cf12fac8ebcdc908cefe99d1e706a8edcec4c302efd4ddf0cd01dcccb8a9fb73c6c289e534c2fb908b1fc1e3bced0ac0cbe9cf09bab9a4cf08d68ab9bb0393bde1c502f283bde901f28bbac3018d9ca0994a80d99524d788ef1497bb9d0ac99f83059edcd902c8d4af018692c56edfe924f5a320eff71693950cf5ef06c9cb03adc901e5c3789d3daf20e5220ca30af70a830983038101e701a5694d372321150f0b070503011310cc010201bf00330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block82 (.nil))
      24 2087 0x90b04010c20342b0d0401040202030f00050cec011a05031a3e0108011728030302020e000c07d20193298709861cd9c9f494ff119c92dfa6990ca6b1faf6db07e9f19fd79705dedbcab7b302cdfb8ac7dd01c8b09ff7eb68fae687f52fdadcf7fb1cd084c7fd09c5ac97ff08cbbfc2ff07f0aa9fab02eebfebd502d08e8ab901dbf38db363fa91dd439cb5a521a8db9f12aad4ad09cd99f304e19fa902c8d4af79ecd564ccb921c49320eff7148fa50992cb018a000501c0019901000601c001df1e89230b9306001a01c0019b01010000139702000b95298909861cdedcf880c9119f9e94e6df0ca8ccb3b78d07eba4fde8f105dfdfb1ccf502ceb6ffa2fb01c8d49994fd698dd09da32fe3a4bbed1cd595f0db09c787a5c908cd84e2c907f1df91bd02ef81cbc302d0cab0bf01dc9ac6f5648c88fb43a8bcf321aed8a912adf9ab09cef6b504e28ccf7e000501c00182c364debf21ca9520eff71492f309949d0683e70386df17000601c001e91e89230b9506001a01c0019601020000138b02000b99298d09861ce982ffd7dd11a5b4ffe7eb0cad81a4b7f107ee8cba8ca505e1e6fff7f902cfaee8d9b701c99c8bcfa169b3a4c7ff2ff4b3c3d11cdfb8c29709cabdc0dd08d08fa1dd07f4c8f5e102f0858b9f02d1c2fccb01dce9b9f964aff7b743c0cc8f21bad2bd12b4c3a709d2afb904e3e79b7e000501bd01ae9f6582cb21d69920eff7149a8f0997c10683e70387eb17000501bd0137fd1e89230b9907001901bd01130100050b9401000b9f299309861cf8bc8b9abb11aed7a0a9bd0cb3d0cdf98707f2a7d4c1b305e4f2b5b8bf02d0e2c6eb9101ca87f7a6d769ebe38889308e8a8fa71ceeecbcb109cfcee9bb08d4df80bb07f8e7cc9702f1caaae902d2f7eedd01dddfe6bf64e5dd9143e4e2f921ccc9db12beb2a109d7c4ff04e6af8d02c8d4af7aefe965b8dd21e89f20eff714a4f9099cb70683e70389bd0192000601c0019b1e89230b9f06001a01c001f9010005089c01e302000ba7299b09861d8d889ac8e311bb84f6abd50cbcbaaffacf07f7f6cd889b05e981d28ec702d2d299d88901cb97dc9b9f6ab78bddc130b0a89eef1d83b1dfa909d6bb9fe308daf3fee307febb94df02f3d1aaa102d4e986f501defdccc765adba89449581b121e4be8312cbc69909deb78704e9e4a578000501d501c7a16680f52280a720eff714b3b109a2ff0683e7038bd517000601d501c31e89230ba706001a01d501e201020000031a15021403170219180c02070413000c08bb01ab299f09861d97aea29ff711c19be1ace10cc0efa0fbb307fade89abcf05eb89a0b9cb02d3ca838ec501cbdfced5c36adce0889d30c1b7a6d31d8dd4b0e509d9f1baf708ddfebdf70881a4f98302f4d4e9fd02d5e1d38101dfccbfcb65d1a8c544ad90cd21f0b89712d2909509e1f08b04ebbef102c8d4af7bf2fd66a581228cab20eff714bacd09a6a30683e7038ce10190000601c401d71e89230bab06001a01c401d7010103000603c90112d302000bad29a109861d9cc1a68bc111c4a796eda70cc389d9bbe507fc91e7bda905ec8d87cf8d02d485f7e9e301cc83c7f2d56aefca9dcb30c9feeac51d92e5d9c309dbccc8c108dfc3ddc10882d9eb9502f596c9eb02d69df98701dff3f98d65e39fe344b9989b21f6b5a112d5b59309e3cccd04ecac9702c8d4af7c88eb66b7872292ad20eff714be9b09a7f50683e7038da701d2bf6ea138e11e89230bad01a1001a01db01d2010200001b011006042d0201150102081018020a0c011218000701eb0112c302000bb329a709861dabfab1ce9f11cdc9b7aef90cc9d982fcfb0880ad81f2b705ef98bd8fd302d5b9d5fbbd01ccefb3ca8b6ba888ddd530e3d5b69b1da299d3dd09e0ddf19f08e493bc9f0886f8c1cb02f6dbe9b502d7d2eb9901e0eaa5d361000501e80144ddaf852288acbf12dfa48d09e8e29304eef48902d6e0cb7ccab56dc6e522a4b320eff714c98527000701e8018ef902000501e80138ff1e89230bb307001a01e801c201020000110a02010e024b03021602180d0c0e000000010a021801180f09170f08021206180110280007039d01010700810000000bbf29b309861dcaecc8d3db11e08df8b29d0888e3b6dcd305f5afa890df02d8a1929ef101cec78af8f76c9985dde9319782cdc71dc181c89109eb80c2db08edb2f9db088fb5eeb702f9e6a8c902dabccfbd01e2d6fedf5e000601bb01a5dcd922ac9afb12f3828109f38d9f04f483ed02d9c9b77dcdc96dc6e522c8bf20eff714ded926000701bb01929d01e5c36ea139bb1e89220bbf0e001a01bb01a301010000128b02000bc929bd09861de4cbdbedcd11efc783f4fb088fe68db59505fac2abfca902daccd9e78701cffae98ad16cf798c8cf31c1e8a1811ddad893e709f3c886cd08f58d97cd0896bea99102fcaf87ef02dcea8ddb01e49c9ea960000601f401e282df22ca8cad1383baf709fbdbe904f8a6ab02dbf6917ebaef6dc6e522e6c920eff714f0df26000701f40194fb02000601f401ed1e89220bc906001a01f4018a0102000012081c1d011805130b3101010a1200052401050e0e0c03163104380e0a0b000819011914040410090e110c160218010e0e000a01bf010bcb29bf09861de9dedfd99711f2d2b9b5c1089199ebc6ef05fbc69391eb02db88cec2a501d09ee2a7e36d8a82ddfd31caafe4f31ddfe9bcc509f5a3949708f6d2b7970897f39ba302fcf0e7dd02dda6b3e101e4c3d7eb018d9ca09945ee8aad22d089b71386dff509fdb8ab04f993d102dcb2a37ed0dd6dc6e522eccb20eff714f4ad0cf5ef06c9cb0395c101e5c3789d39f71e89220bcb0af70a830983038101e701a5694d372321150f0b07050301131285010101b500270101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 204 0xfbb0200050601b50100050601b3010005060193020100000f8d02082b0222090805010118180c0307010210050f8b020300000f8b2200050601fd0100052401ef02060205012a0701890201042b01040f0602010112050eed1900055701ed0100050601e10100051e01d7021005080724360501072910030202010110050200000ecf1900050601c90100050601c30100050601af0100052101a9020b0a020314041818182805030c0a010210050ea7020300000ea51c00050601a1020100000e9502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block84 (.nil))
      36 229 0x1185020909052312430111071503010c0511831300054901f90100050601f10100050601e50100052001d702020402020202287d161e0a0d010c010a120007018b0110cf0200051d01c1020d26191a012d0a0d020101010c0510bf1200052b01b90100050601a101000506019b0100051f019102090b03011236152908010d0903010e05108f02030000108d02010000108702050602040318301602500f011106490b0c0212051085020300000ffd3d00052001f9021e03182b020201061214030c02060202010112050200000ff11b00050601e1020100000fc302010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1399,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block85 (.nil))
      36 338 0x13ab02031509162c04030b0d2e02010c0513a902030000139f020602020202010b0b022e025e431409031005020000139902010000133600067101fd0100050601e50100051f01db020103022c1316030207182a0301030e0512d91400052101d50100054601c5021802150910020609021f0b0d02100601100512c30203000012a702081a1502070e046e22310a0512a5021f17010e6a070908181e070308010e05040000128d020100001289020b043918181810010501011106020e05128702020301010119181503601102092c0d070401120504000011ff7400054b01fb0205010e23270a103701010a0511f91000051701f1020502041202231e0716021f120c0511ef1200051901e3021336011710021c1b040c050102010e0511e10203000011c71a00050601ad02010000119d02030601082719070e0101012e01010c020a011205119b02032000450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1399,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0xfbb0200050601b50100050601b3010005060193020100000f8d0218041701131d04142010050b01080e050f8b020300000f8b2000050601fd0100052501ef021d1803181811020101021504110a09010301070114050eed1a00053701ed0100050601e10100053101d70252020b0b25030a05060e0a050200000ed1022c0b090f080517011818060604090e050ecf2600053001c90100050601c30100050601af0100052401a902020403020101150201911104030a0e1814010412050ea7020300000ea51f00050601a3020100000e9502010900430101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1399,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block87 (.nil))
      36 228 0x1185020f0a04030a0e0e0a0757120701010e0511831500054d01f90100050601f10100050601e50100051e01d702080d0401260a1816010b28070c020101100502000010cf1900052301c10215041703053013020318180d030102020202120510bf1800052901b90100050601a101000506019b0100051d0191020f0643051703021b151902010c05108f02030000108d02010000108702270918250a0118140301020209020206010112051085020300000ffd3b00051a01fb02090a01145001170211100c040c050200000ff11500050601e1020100000fc302010900470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1399,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block88 (.nil))
      36 383 0x13ab02070f0c250118081b2302020e03020301100513a902030000139f02670f1029271a1802070e01010c0502000013990201000013360006018101fd0100050601e70100052101db021a18040c07190d04020202330e020601100512d91600051f01d50100055401c50217193101070c0203180e0a050c080e0512c30203000012a702020402020201183a080413040341061928200a0c0201160512a5020c070401021f1118080c340904040103034700063501128d02010000128902020401051908100a0c6d0c2f0212020510051287022f0216090802040318081002070106010701120504000011ff3700055301fb021125012f011305060a0818010c0511f91200051b01f1021b182702040101011811070213010102100511ef1600051b01e302181a110601130511020219190102080f100511e11600051f01c90201000011af02021415072b0202010a0e2b0203010e0511ad02030000119d020a0b010f230e0a0f0602012e040e060101011205119b02033900450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block90 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block79 (.cons (rankEight1155Head1283component_02Block69 hcut01) (.cons rankEight1155Head1283component_02Block68 (.cons rankEight1155Head1283component_02Block65 (.cons rankEight1155Head1283component_02Block62 (.cons rankEight1155Head1283component_02Block83 (.cons rankEight1155Head1283component_02Block86 (.cons rankEight1155Head1283component_02Block89 (.nil)))))))))
      21 1715 0xa0a0113d7020104000801dd018128f509861cab9ed1cce51180abfde1a30c92c3feb39907dd9fd0b7ed05d5b9a9f5e102c9dff092cf01c5ecdcf1c967d1aac7d72f8dd994f91ca1e8d9af09b5f89de508bdd0a6e507e3ce9c8902e9f08cf702cbefb48301d99087e1018e9dbaef48b082cb20f2f5c513dec6c30aabb79d0684ad9502e8f7e578a7f76eab8363aa83218e8120eff713eee70983e90683e70381a30194000601d901851e89240b8106001a01d901d3010100000104020201180b010c1458140e02182c02031218000b01f7018f298309861ccfa3ecbdeb1195fbf4a58d0ca1fd89f5f707e789e3b3e305dcd3fc8caf02cd83a191a101c7e8adbdc768d591dd992fc9cdf0971cc5e1f6c109c1f5fceb08c8b583eb07edc0bb8702edbcabf902cf95bead01dba49aaf63d6a3a14384a689219ce18b12a48ab109c9e0ef04dfc4dd02c8d4af79c0f964a8ad21b88f20eff7148889098fa70683e703858d0190000601fb01cb1e89230b8f0af708001701fb0113a70200100bb2011816020e090115031502012d0f010105010301011400000063130101150126020a2c1c190c25000b01f50193299f09861d98ccc68fd711c1fadda3810cc1b38be29307fb899ee1af05eba8f4b6ab02d3d8b4f5e501cbe89fe0a36ae1a2f5bd30c3beb5b31d8ef2a08509daa68ad708deadedd707f0aa9fab02f4e4cf9d02d08e8ab901dfd5fcab01908684bd4ac7a9b921f1eff714aadce10ad3aabf068e9c8f02f3e8d77bf89d6fdfb964ccb921c49321b88f148fa50992cb018e000501f5019901000601f501df1e89240b9306001a01f501d5010100002608010117010810180a0904010c0c180d0103020204160000001f030221010e130203171917010c0c011030000a098a010b9529a109861d9deaf18cb111c58cf787b70cc3d2b0bc9507fcc087c99905ecaefd82bd02d495ad98b301cc8ce7f5856af4b6b79b30cc98def51d948eec9309dc84f9b108dff6beb107f1df91bd02f5a7bfbb02d0cab0bf01dffe8cbd01909ff09b4ad4d9bf21f7fa9114aeafd70ad59f89068fa8b902f4abb17c8ebb6ff3bf64debf21ca9521b88f1492f309949d0683e70386df0195000601c001e91e89240b9506001a01c001cf01000504d101c502000b9929a509861da8a7c785e511cbb1aad0a30cc890f9f09907ffadd998ed05eebb8e9ae102d58f9dddcf01ccd5f89ec96b9addbad730ddcdb1f91d9ec884af09dfc2d6e508e387dfe507f4c8f5e102f6ad9ff702d1c2fccb01e0ceace1668cabcf43c0cc8f22848ec512b4c3a709d2afb904eea6d378000501da01baf76582cb21d69921b88f149a8f0997c10683e70387eb17000501da0137fd1e89230b9907001a01da01c40102000006040518180e0862130513010301180410051218000705ed0112b502000b9f29ab09861db882c7fbf311d4e7f7fdc50cceeee7fe9f0883d293d0ab05f1cda7ff9702d6c686c5b901cdc3d0dcef6bd497fff130f7dcaebf1dae9de8d909e4dfa2f308e7e1d1f307f8e7cc9702f7f5f0d102d2f7eedd01e1c6dd9766c387b943e4e2f92296ad9312beb2a109d7c4ff04f0f49502cea6877cfdd165b8dd21e89f21b88f14a4f9099cb70683e70389bd0195000601b7019b1e89230b9f06001a01b701b401000602f101a729b309861dccfbf3eedb11e1b0df8f9d0889adb6efd305f5e5caafdf02d8b9e7cff101ced5f1aff76ca0e686e9319ac5d4c71dc390999109ebdadddb08ee8494db07febb94df02fa81b1c902d4e986f501e2e79ddf678c81f1449581b122aed5fb12cbc69909deb78704f4b0ed02cea6877dd6c96680f52280a721b88f14b3b109a2ff0683e7038bd5018a000601ba01c31e89220ba706001a01ba019f01010000129502000bab29b709861dd7b8c9e88f11e7d592d889088c9b88bfa705f7f1dbc88302d9b3d8958d01cf9f81d9bb6cc78d8aa531abfaa7cb1dcdc9b1ad09ef98bb8f08f195b68f0881a4f98302fb87928502d5e1d38101e3b7be8367b0bf8d44ad90cd22baeaaf12d2909509e1f08b04f68f9978000501b701838566a581228cab21b88f14bacd09a6a30683e7038ce117000601b701d71e89220bab06001a01b7019401020000000bad29b909861ddcd6f4e4e911eae7acbcbf088dd1f1a79105f8f7e4949502d9f0d0b7db01cfc3c9ee9d6cdaa0cc8331b4d4d18d1dd2e5fdbb09f0f7a9e908f2de86e90882d9eb9502fbca82a302d69df98701e3dfce9567c2dddb44b9989b22c0f4c912d5b59309e3cccd04f6feaf02cea6877e99a366b7872292ad21b88f14be9b09a7f50683e7038da701d2bf6ea138e11e89220bad0b8f0a830983038101e701a5694d372321150f0b0705030113128f010101ba00270101000100
      (by decide) ⟨699, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2392 0x1070081000d9d2aff09861495aed9f6e50995acc0938b06dcba9dfcf703878eeadbd901ead5d9d0cf7af684a49137efead69f21c38ce6f90b96aef7d30a87d586d309aca4ec8503ad9cacf1038ee1ced70281c49af7018bb3d6cb5b000511dd01e59602000911dd010596f0b3040005049a018ed9f177acd727e49d20b9e517efab0f000701b201cef702000601b2019120af210d9d06001a01b20105149c010faf02000da12b830986149bbbaec28909988facb5a706debeba96830388858ee78d01eb9cd5d7bb7b9b9acca53880ddc5cb21cd9ec3ad0b99dfc18f0a8adabc8f41000701af019e948503000701af01a6d4cf03000901af01bbe9e903000a01af018f8f018f85850184f1e35ab98927f0a117f6c713000801af018301000601af01a520af200da106001a01af01ae01000602e501a32b850986149ec1d8e7db0999c0e2c6b506dfc0c8a2c90388c0a0ece701ebc093daf17bade5e0af388996fda121d2a7b1c70b9bb7e5ed0a8c9d96ed3c000612d601aedf87cf02c5a39faf01abc0c0ad58db88c72ebbf29917bfaefb0cd693c105f580c903adcfed018f9acf018585e95ab98927f6a317fa9537000811bb01c901000501b60142af20af200da307001a01b601ab01000902df019f02000dad2b8f098614ade1aca3f509a0b7f19bfb06e4cb8ee1a7038ae7fb89a901ecf1c9ebff7c8addc4e138b3b693cf21ebd3d8c90ba3f19dc30a93eadcc309b7cbfd9503b1a3c9c10392c3ff8701f1c2b2d17695aba958000501a901c0abe703001101a9019086c15ab9892894ad188c9b0c000701a901b8cd02000901a901200dad03001a01a9019e01000605b101b92b9b098609a8e0b682cf06ead7e3accb038dcae7abc501eec6be80c37cfaa0bd9d38e68ee1d3228a88ede50bae82f9f70a9cfafcf709c089aa8103b4a8fefd0395ade3ab01f39bbbcd76ffc5c54e000501b001dfad8b03001201b00187fd5ab98928b8b918a1ef0b000701b001bbd902000b01b001b901001a01b0018f01010000010700810f8d02000dbb2b9d098609aa91ec93dd06ebd9f1b991038e85f9b19f01eee9fc83f97d8cebd1a738eec899a9228f91dbff0bafdb9ed50a9ebdd7d509c1be9c9303b4e9f2c70395ea89b101f3bfd2b777919f9f5c000501ac01e4c2d103001101ac01919dc75ab98928bebb18a5bd0c000701ac01bc9b02000b01ac01bb01001a01ac018c010200000f8102000dc52ba7098609b188fae9a306f0e4b7f7ef0390add3cde101f09bb295877de9e3b5d93998e7afd722a8be83810bb894d6ab0aa68b9dab09c8c6d6ed03b7aeb4b9039897c7cf01f4f4c4c977e9dfe1418786a322feaeaf60001201ac0189b95ab98928dcc518b7c30b000701ac01bee502000b01ac01c501001901ac010f8002000506f301f702000dcd2baf098609b6ced3addb06f4ecf0aa8703929a9be4c901f1a9aaa2df7eb490868139bacd8eaf22bce1bbe90bbef5e9a30aac9688a309ce9a9fb503b9b282e1039a88dfe701f6859ff178b0c6c952000501a9019384c703001101a90192dfe15ab98928f4cd18c5fb0c000701a901c0ed02000b01a901cd01001a01a901f601000606ee01d32bb5098609bae2f5e18506f7f39acfd90393cbd1f5d701f293e4ad817eebf1c29f39d3f9b5b122cbfc86b70bc3fed7bd0ab0de98bd09d2b8f5eb03baf4ddbf039bbdd1f901f6f1e4af78e5d3d74e000501ac01a2c59903001201ac01a0bf5ab9892986d318d0e50b000701ac01c2b302000b01ac01d301001a01ac01ef01000502f701e902000dd92bbb098609bef79894af06faf9c4f5ab0394fd8886e501f2fe9eb7a37fa3d2febd39eda5dcb322db96d1850bc987c5d70ab5a6a8d709d6d7cca103bcb7b89d039cf2c48b01f7dea8ed799ae0e552000501cb01b285eb03001101cb0193e19d5ab9892998d918dbcf0c000701cb01c3f902000901cb011f0dd903001a01cb01e801020000190101022a07420b1f0d0a00000005040d0101690c0310060101100305011024000a08f4010ddf2bc1098606fdffef9afd0396aebe97f301f3e8d8c1c57fdbb4badb3a86d283b522eab19bd30bce90b3f10ab9eeb8f109daf6a2d703bdfa92fb039ea7b69d01f8caedab79cfedf349000501a701c1c6bd03001101a70194a1fb5ab98929aadf18e6b90c000701a701c5bf02000b01a701df01001a01a701e101000506b401cd02000df12bd30986078792ee8bf3039ac2e0cb9d01f6a886e0ab018182d8efb53ad2d6f8bb239880fbbd0bddaafebf0ac7c6e9bf09e7d2a5f903c2c2a39503a2c68cd301fb90bae57aef959d4d000501a701f088b303001101a70195e4955ab98929e0f11986f70c000701a701ca9102000b01a701f101001a01a701cc010200000ec702000df72bd90986078a9998b1c5039bf496dcab01f792c0eacd0181babaabd33aec839fbd23a79bc68b0be2b3ecd90acc8ef9d909ebf0fcaf03c484fdf303a3fafee501fbfcffa37ba4a2ab418786a323ffc9855b001201a401a4f35ab98929f2f71991e10b000701a401cbd702000b01a401f701001a01a401c601000504fc010dfb2bdd0986078c9db4cad1039ceabae7df01f7d9bcf1b90181dfd0d3e73afcf68ee923b1ada2bf0be5e4b6950acf94af9509eedae0d303c586e58703a4f3caf101fcc5acf77bc7d5df4a000501a40189f49103001201a401d0875ab98929fefb1998fd0b000701a401ccdb02000b01a401fb01001a01a401c101000501a4010dfd2bdf0986078d9fc2d797039da5ccedb901f7fcfaf4ef0181f29be7f13b85afc6bf23b6b690d90be7bcdaf30ad0d789f309f08fd2e503c5c7d8d103a5aff0f701fce9c3e17bd9afb9418786a3248f89d711df81db56000d019e0196e5d15ab9892a84fd199ccb0c0007019e01cd9d020009019e011e0dfd03001a019e01bf01010000000e892beb098603a088b98fd501f9d1ef89b30182e1dee0ad3bb88894c323d4eba5f50bf1ceb7a70ad9e7aaa709f8ccffd103c8cd8e8d03a899d59b01fec2ccdd7cc3c9d5419da6cb24ae8afb11e58ac356000d01960197e78d5ab9892aa98919b29f0c000601960103d0a90300090196011d0e8903001a019601b3010100000ea902000e932bf5098601fb83a59ac10183bed6c4df3be2a7aaf123ee97ccf70bfa87eefd0ae1b4effd07cfe9de8d03cb91cfff01fff7beef7d9c8a9741cbd4c924c7f6d911f1dcf109a5ca85049cdbeb02c4b78d0198d2ff5ab9892ac79319c4a50cf5ef06bee102f9cf01e2c976d735f920af1b0e930ae50a830983038101e701a5694d372321150f0b07050301130ea801020199003f0101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block91 (.nil))
      23 2081 0x10203182906060a0202021b170118011011000806ad01c102000cc12aa309861fe4bdebaaef13898bc0b3a908d5cb86808706add995bbe302f1eeacd5ad01ddf5b4b39b749f8388c534eb98d5ab1fd9f599cd0ac8d1ddef09c1d8b8ef08eba3e9c90395f2e8a502f98bf8c301f3c4f1e35a000501bc01050cd401f39502000a0fbb01a2deb903000501bc0186f9a570eec325cfc120b9e516c9a70f000701bc01b5e302000601bc01c520af220cc106001a01bc01c00102000010b702000cc72aa909861ff3ddbee78913929ebfa49f08d9dfa8b3b106b0dfbfe1b502f39fe2e6bb01dedfeebdbd74d6e4c4e33584c4fcad1fe98fe49b0acddacc8909c6a0c98908efc2bfff0397b5c38302fac0ead501f4b9dbb560000a01e30184eee903000901e301a5a28f03000601e301ba8371a4d525e1c720b9e516d4910e000801e301b501000601e301e320af220cc706001a01e301b6010200001b02021d13052e01100336010c0000001707010f1c020201181502010c0705011026000b06ab01c92aab09861ff8e885a5e71395a4e9c9f108db90dec4bf06b1e1cdedfb02f3daf4ec9501df83acc0f374e9afd8ed358cfeb4831fee98d2b50acfb2f0e709c7e3a3e708f0f7b2910397f6b6cd02fafd90db01f4e0d3fb56000a01bc018ae28703000901bc01a68e8103000601bc01cfcd71b6db25e7c920b9e516d7df0e000701bc01b7fb02000501bc013eed20af220cc907001a01bc01b30101000010ad02000ccd2aaf09862082fd92a3a3139bb1be959508ddf3cae6db06b3e5ea878702f4d198f7c901dfcaa8c7df758ec68181359df1a3af1ff8aaaee90ad2e3baa309cae8d9a308f3e196b50398f89de102fbf5dce701f5aec58760000a01d20196c8c303000901d201a7e5e503000501d20187fae171dae725f3cd20b9e516defb0f000701d201b98702000601d2018120af220ccd06001a01d201ac010200000c13100817013017010f04010412000904f90110a302000cd32ab5098620929ce5dfbd13a4c4bd868b08e287ed9a8506b6ec94acd902f682cf88d701e0b4e2d28175c6a7bd9f35b79dcab12087c4f9b70ad7eca8bd09cfb0e9bd08f7ffeceb039abaf8bf02fdaacef901f6a3aed95b000a01b901a8a29d03000901b901aaa9bb03000601b901bbbf7290f92685d320b9e516e9e50e000701b901bad902000601b9019f20af220cd306001a01b901a201000606a701d52ab709862097a7ac9e9b13a7cae7abdd08e3b9a3ab9306b7eea2b99f02f6bde18eb101e0d8a0d5b775d8f2d1a935bfd78287208ccde7d10ad9c4cd9b09d0f3c49b08f9b4defd039afbec8902fde6f4ff01f6caa79f56000a01de01ae95bb03000901de01ab95ad03000501de0188d18972a2ff268bd520b9e516edb30f000701de01bb9f02000601de01a920af220cd506001a01de019f010100001b0106060d194818020d04030212000501ee010101020212061801860a0e0109240d0f000c01db01db2abd098613b0dde69cd308e7cdc5debd06baf4ccdef102f7ef979fbf01e1c2dadfd97690d48dc735d983a989209be8b29f0adecdbbb509d5bbd4b508fdd3b5b3039cbec6e702ff9be79101f7bf90f150000a01db01bfef9503000901db01add98303000601db0191e772d991269ddb20b9e516f89d0e000701db01bcf102000601db01c720af210cdb06001a01db0195010100000115151b06160107121802170c000000160501011e0d32190102181503010e24000a0788010ce52ac7098613bffdb9d8ed08eec4d4b48306bfff939dcf02fa96f1bc8101e2f490f0e776edcbf1f93683a2bfb720b594d9a10ae786f38b09dd899a8b0984dbf08d039f8388d90381c9a5af01f981ebcf018bb3d6cb418786a325ddafab5e000901b501b1f4bd03000501b50189fdd973b3af26bbe520b9e5178aa30f000701b501bfcf02000501b5013ff920af210ce507001901b501108502000502e701e702000cf92adb098613debce0d1a108fcb2f1df8f06ca94a09b8b02fee6a5f58501e5d6fd938378a7bbbadd36d7e0ec9320e7eda7a50af7f9e2b709eca4a5b70992ece5c103a48c8cbd0386a4a1eb01fc87a18b72c98f8558000501b2018184dd03000901b201baabb103000501b2018bd5bd74e7eb26f7f920b9e517aeaf0f000701b201c58b02000601b201dd20af210cf906001a01b201e601000502e7010cff2ae1098613e7cfdfc2970980c79492b906cd9acac0dd038097dc869301e6c1b79da578df9cf6fb36f18d939520f787f1f30afd82d0d109f0ecb5d109978bbbf703a5cee79b0387d993fd01fcfc8add72fe9c9355000501b50191dcfb03000901b501bcef8703000601b501969b759dfd2789ff20b9e517b9990e000701b501c6dd02000501b50140fb20af210cff07001a01b501dd010100000fd902000d832ae5098613eddcb48dbb0983aa80b4d506cf9ee6d9e903818e8091c701e788b3a4917984b39f8f37828082c1218199cea70b80b39a8d09f3f1eb8d0999f5a09b03a6d0ceaf0388d1e08901fdc9fbe973a1cfc75e000501b2019ced8f03000901b201bec6eb03000601b201c1af75c28927968320b9e517c0b50e000701b201c7e902000601b2018f20af210d8306001a01b201d801020000000d852ae7098613f0e2deb38d0984dbb6c5e306d0a0f4e6af0381c99297a101e7abf1a7c77996feb399378ab9ba972186a2bcc10b828bbeeb09f5b4c5eb099baa92ad03a791c1f903898e868f01fdf0f4af73b3a9a1418786a324a2b59911df81db09a5ca8505bfb2dd02c4b78d018cd6f975d48f279c8520b9e517c4830cf5ef06bee103c8af01e2c976d7419920af210d850ae50a830983038101e701a5694d372321150f0b07050301130fd5010101b5002b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,1,true⟩],1493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block92 (.nil))
      29 2425 0xbd529b709861dd2848cef9b11e4b5d4c2dd088ade9ae49305f6e79c969f02d8f4dea1b101cef99efab76cb3a8cca931a2fb97871dc896dad109edb29e9b08efc6959b089efbd5fd02fac2878902dfd3f1ff01e38e849f58000601b801aab0b322b4c6bb139798eb0a8686f504f59cad02c4b78d7dec896c92af238ad520b9e51586b326000701b801989f02000601b801a920af220bd506001a01b8019f0100050dd6010bdb29bd09861de1a3e0abb511edc8d3b3d3088ef2bd97bd05f9edc6bbf102daa694b2bf01cfe3d984d96ceb8a88c731bca7be891dd7b1a59f09f2bb8cb508f48ea5b508a39aacb302fc84e1e702e188e49101e482edf157000501d50146cec79d22c6a09513a187e50a8b9cbb04f7e08302c4b78d7eace76c92af239cdb20b9e515919d27000701d50199f102000501d5013ac720af220bdb07001901d501129101010000150318160101120e070404012d050d0402041219000807d501f502000be729c909861dffe387a3e911ffeed195bf08979b81fe9105fffa9b879502dd8980d4db01d1b8cd999d6ddacd818331ef808c8d1df5e6babb09fccce8e908fd9ec5e908abd7d99f02ff8a97a302e3f2c8b501e5ecc1955a000601d00196f4f122e9d3c913b4e5d90a95c7c704fce7af02c4b78d7faea36c92af23c0e720b9e515a6f126000701d1019d9502000601d1018320af220be706001a01d101f401020000031503172806030c0c17011003060e14000a10b2010bf329d509861e9ea2ae9c9d129294cef7ab089fc3c6e4e5068686efd2b902dfebecf6f701d38dc1ade16eca8ff9bf32a1d8da911e949bcfd70a86dec59d0986aee69d08b495868b03828fccdf02e6dcacd901e7d694b957000501bc0147dfa2c5238d86fd13c8c3cd0a9ff2d30581eedb14000501bc0180afdf6c92af23e4f320b9e515bcc50f000701bc01a0b902000601bc01bf20af220bf306001a01bc01d901000502f501c902000bfb29dd09861eb2ccc89795129eadf88df308a5899fa99d068a8fa884d102e1d8b58ddf01d49bb9bbb96f94bcc9e732c3beb8e91ea8bf88bf0a8dbfd895098cb9d19508b9e8ced30384939b8702e8cdc4f101e8f1f6d15a000601b9018fc0fd23a4d3f513d5d7c50aa6e4db05859ea313000501b9018186876c92af23fcfb20b9e515cafd0f000701b901a2d102000501b9013be720af220bfb07001a01b901c80100060684018729e909861ed18bef8fc912b0d3f5efdf08adb1e48ff106909bfccff502e4bba1affb01d5f0adcffd7083ffc2a332f69786ed1ec6f49ddb0a97d1b4c90995c9f1c908c2a5fbbf038798d0c302ebb7a99501eadbc9f556000601bc01d7eed123c887a913e9b5b90ab18fe7058aa5cf13000601bc0187c36ce39524a18720b9e515e0d10e000701bc01a5f502000601bc01a320af220c8706001a01bc01af0101000011a302000c8d29ef09861ee0abc2cbe312b9e6f4e0d508b1c686c39b0693a2a6f5c702e5ecd7c18901d6dae7da9f70bbe0fec1338fc3adef1ed68ee8a90a9cdaa2e3099a9281e308c6c4d1f50388dbaba102ecec9ba701ebd0b3c760000501d40148fc85bb23d9e18308000901d4018ce9a503000601d401c8a16d99a724b38d20b9e515ebbb0e000701d401a7c702000601d401c120af220c8d06001a01d401a2010200000405121a180f040401240507050e05011016000705fd01119b02000c9129f309861eeac0cfc99f12bff3c9abf908b4a8f2e5b70695a6c38ed302e6e2fbccbd01d7a1e3e18b70e0f7a6d533a0b69d9b1ee0a0c4dd0aa08aec9f099d97b79f08c9aeb6990389dd92b502ede4e7b301ec9ea4d35b000508ed01499494d723e5c7bf08000901bb018ec18903000501bb0182f3b56dbdb324bf9120b9e515f2d70f000701bb01a8d302000601bb01d520af220c9106001a01bb019a01020000118f02000c9729f909861ef9e0a385b912c986c89cef08b8bd9598e10698acedb4a502e894b1ddcb01d88c9debad7198d8e2f333b9e2c49d1eefbb8fab0aa593dab909a1dfc7b908cdcd8ccf038b9fed9302ef99d9c501ed938ea56be5e363000507b20123f7a19904000901b8019184df03000501b80183b4936df3c524d19720b9e515fdc10f000701b801aaa502000501b8013cf320af220c9707001901b801118e02000604c1019f2a8109861f8e8abd80b112d59ff1b3b708be82eddd99069cb5a5e6bd02ea80f9f4b301d99a95f98571e385b39b33dbc8a2f51f83dec8930aabf4edb109a7eab2b108d3a0d597038da3bbbb02f18af1dd01eeaef0bd6caccab35a000501b8018eee9103000901b80194b4a703000601b8018abb6ebbdd24e99f20b9e5168bf90e000701b801acbd02000601b8019b20af220c9f06001a01b801ff01000604c101a32a8509861f989fc9fded12dbacc5fedb08c0e5d9ffb5069eb9c1ffc902eaf79dffe701d9e191fff172889bdbaf33ecbb92a11f8df0a4c70aafa5b6ed09aaefe7ed08d68ab9bb038ea5a2cf02f283bde901eefce1c96ccffde75a000501d1019ad4cd03000901d101968c8b03000501d10184b5cf6edfe924f5a320b9e51693950f000701d101adc902000601d101af20af220ca306001a01d101f701010000070102100206182f1904250402020e14000704b10110e902000cab2a8d09861facc9e3f8e512e7c5ef95a308c6abb2c3ed06a2c1fab1e102ece3e696cf01daef8a8dc972d2c8abd7348ea0f0f91fa293ddaf0ab686c9e509b0fad2e508dbde82830390a8f0f702f3f4d68101f098c3e16d96e4cf5f000501b801b2a1c503000901b80199bbd303000601b8018bf76fa881258dab20b9e516a1cd0e000701b801afe102000601b801d720af220cab06001a01b801e801020000000caf2a9109861fb6def0f6a112edd2c3e0c708c98e9ee68906a4c696caed02edda8aa28301dbb68694b572f7ded3eb349f93e0a51faca5b9e30ab9b793a109b48088a108dec7e6a70391aad88b02f4eda28d01f0e6b4ed6dba988361000501b901be888103000901b9019b93b703000501b90185b78b6fcc8d2599af20b9e516a8e90f000701b901b0ed02000501b9013deb20af220caf07001a01b901e101000501b9010cbd2a9f09861fdaa8deadb31382feebe88508d2e899ddeb06abd4f9a2d702f0f888c9f901ddaeb8acaf73f9ece0b134daa5e5ff1fcfe3bd990ac5a194b309bed383b308e8ba85a50394f1819102f893acb701f2f780d7018bb3d6cb418786a324e7aed311df81db09a5ca8505a186d502c4b78d0186ce9170cab725c3bd20b9e516c28b0cf5ef06bee103b4d701e2c976d73eb120af220cbd0ae50a830983038101e701a5694d372321150f0b070503011310c7010101b600370101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block93 (.nil))
      22 2028 0xb9928fb09861cb9c7ca95971188f7dfd9c10c98d5c4add307e193c2e2ef05d8a7f59deb02cb86c0f6a501c6d0da93e36885d9f1fd2fa5c090f31cb08cf0c509bad9d09708c1f4f39707f4c8f5e102eba6fbdd02d1c2fccb01d9fde3eb638ad0a543c0cc8f2183c5b712b4c3a709d2afb904dbf7d102d0d2e178e4dd709bcb21d69920b9e5149a8f0189000701bd0187eb02000501bd0137fd1e89230b9907001a01bd01c301000609ff019f298109861cc8e79dd1b111928adecab70c9f99fab59507e5a7e5969905dbae9fc3bd02ccb7f787b301c7bb949e8568bdbbae9b2fbeecb7f51cbfa7bb9309bfe2beb108c6bd83b107f8e7cc9702ece9d6bb02d2f7eedd01daf2cdbd63bfddb343e4e2f921959f9112beb2a109d7c4ff04debba702d2879779a5bb6c92af21e89f20b9e514a4f90187000701da0189bd02000601da019b1e89230b9f06001a01da01b1010100000401010201011812146810060418111d02011218000b059401a7298909861cdd91b7cca9119ea487e0ff0ca7f597e9ed07eaedbddad105dfb6d7f5d502cea4bf9e9b01c8c98cabdd6987e7fec32fe0d296cd1cd3caf3fb09c6c3d1a908ccc7eea907febb94df02eeeda4e302d4e986f501dc8eafd55c000601d1019581b121acec8912cbc69909deb78704e1eaef02d3f7df79fbe36c92af2280a720b9e514b3b126000701d1018bd501e2c96ea138c31e89230ba70e001a01d1019901000508a001132b021f2b08170808000801d7018f02000bab298d09861ce7a6c4c9e511a4b0dcaca30caca2e6c49907edd0a9fced05e1baf48ee102cf9ae3a9cf01c99088b2c969acfea6d72ff1c585f91cdddcd0af09c9f49ae508cfcda3e50881a4f98302efef8bf702d5e1d38101dcdca0e160000601d701ad90cd21b8d2c512d2909509e1f08b04e3c2d302d4f0837aa6f76c92af228cab20b9e514bacd26000701d7018ce102000601d701d71e89230bab06001a01d7018e010200000c020337140c40020d040301010113000801ed01138902000bad298f09861cecb18b88c311a7b786d1f50caeb9cdf1af07ef81e08dfb05e2bd829ba702cfd5f5afa901c9b3c6b5ff69bfc9bae12ff9febdcf1ce2e5bec909cbccbfc308d18ffec30882d9eb9502f0afffc102d69df98701dd8399a761000601ec01b9989b21bec5e312d5b59309e3cccd04e4aec502d5ac957abcc16c92af2292ad20b9e514be9b26000701ec018da702000601ec01e11e89230bad06001901ec0113880102000002032e010712110202021603180d02040501120000001a050233130212092b0401030c0a0e2b000b01d401b3299509861cfbd0dec4dd11b0ca85c2eb0cb4fe83f8f107f39682c1a505e5c3acc0f902d187abc0b701ca9e80c0a169f7aaf6ff3093aae4d11cf280899709d0d5addd08d5d88edd0886f8c1cb02f1f2da9f02d7d2eb9901ddf882f95c000501d40144ddaf8521d09fbd12dfa48d09e8e29304e6f29b02d6e0cb7afd9f6c92af22a4b320b9e514c98527000701d4018ef902000501d40138ff1e89230bb307001a01d401f7010100001a1305162b0204191d0f02030c12000a07c7010bbf29a109861d9a9085bd9111c2f083a4d70cc286f087f507fbbec7a7f905ebd0818c9d02d3ea97e2d301cbf2f4d4e56ae6edefbb30c683b2d51d90b59eb309dae78a9108dee8af91088fb5eeb702f4f88fdb02dabccfbd01dfe1d69d5d000601b801a5dcd921f3d2f112f3828109f38d9f04ebf9c702d9c9b77bfedb6c92af22c8bf20b9e514ded926000701b801929d02000601b801bb1e89230bbf06001a01b801d70100050682010bc929ab09861db3c4e5f6e711d28fd6e0f10882b5d5fdbf05f0dac7cafb02d691f1ff9501cda4aae5f36bc3e5d3ed30f0a2c9831da9e1c5b509e3a0c1e708e6b5f4e70896bea99102f7bcd1cd02dcea8ddb01e1a4b0fb57000601bb01e282df229193871383baf709fbdbe904f0958102c4b78d7ceacd6c92af22e6c920b9e514f0df26000701bb0194fb02000601bb01ed1e89220bc906001a01bb01bd0101000012b902000bcb29ad09861db8cfacb5c511d5968186c30883e78c8ecd05f1dcd5d7c102d6cd8484ef01cdc7e8e9a96bd6b0e7f730f8dc80d91daeeab3cf09e4f8e6c508e7f8cfc50897f39ba302f7fdc59702dda6b3e101e1cba9c160000501d30145ee8aad229786a51386dff509fdb8ab04f180f314000501d30180976c92af22eccb20b9e514f4ad0e000701d30195c102000501d30139f71e89220bcb07001a01d301b80102000006041b02151a551a070111051c1202051016000702fc0112af02000bcf29b109861dc2e4b9b38111dba2d5d1e70886c9f8b0e905f3e0f1f0cd02d7c3a890a301ce8ee4f0956bfbc7908b3189cef0851db8fc908309e8a9b08108eafe8581089adcffc702f8ffacab02de9effed01e2999acd5b000601bc018699c922a2ece1138da9f10a80f1af04f2d8d713000501bc01abab6c92af22f8cf20b9e514fbc90e000701bc0196cd02000601bc018b1e89220bcf06001a01bc01ae0102000001070081000bd129b309861dc7eefff1df11dea8fff7b90887fbaec1f705f4e2fffd9302d7feba95fd01ceb2a2f3cb6c8e92a495319288a7db1dbe84fe9d09ea81d4df08ecc0dfdf089c91f1d902f9c09ff502dedba5f301e2c09393018bb3d6cb4692a19722a8dfff1390ceef0a82cdf104f3c4c902c4b78d7dc0f56c92af22fed120b9e514ff970cf5ef06bee103979301e2c976d73a951e89220bd10ae50a830983038101e701a5694d372321150f0b070503011312a9010101bf00290101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0xfdb0200050601d70100050601b50100050601b10100050601ad0100052301a102121c091815032e010104050305020202010112050f9f1800051d0191020100000f8f020507270d14110416051602190c050f8d020300000f831e00050601f90100050601f10100050601eb0100052001e3020810030128080c20011b1704010d0202030112050200000ecf1b00050601c90100050601c30100050601c10100050601b5020100000eab02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_02Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block95 (.nil))
      36 242 0x11a502000521019d021f0e030c0c09081c0317030c020503011005119b0203000011910201000011812200050601f90100052101eb0215080303010a0a04180e4b1b02011000056001e90100052101e30100050601cb0100051b01c302180e142415021b1b0e080a0510c11000053f01b90100051e01b50238281107060a081602181404050f0401101300053b01af0100052101a5020d07061217012b030119270303020101100510a30203000010a1020100001097020630291206050211060d010c0c050200001087024019070f02050119180c01050301010210050200000fe9020100000fe102015600470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1381,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block96 (.nil))
      36 290 0x13d90200050601d30100050601c70100050601b502010000139d020401020401010f2212063048060e1c191005139b1c00051901910202080e20081217190b0f100402010e05138f02030000138b020702051e2a600e0c181a0c0405020e0513892d00052f01fb0210020106011830110319091f05030202100502000012db020304021817151420041412070c0512d92a00052501c10100050601bb0100053a01b1021008020a0c02481811090c0406010e0512af1400051b01ad02120a11041b12020414011b180a070701100512ab0203000012a30201000012932200053601f70219020111120b141b02191d070a010101100511f51600051501dd02010330020118074a08080a0511db0203000011cb0201000011b102011e00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1381,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xfdb0200050601d70100051b01b7021010141c080808411f010a050fb51000052701b10100050601ad0100052101a102060f0c040b0d1417021b18080306070110050f9f1600051f0191020100000f8f020e04051a0b010c181503070739020e050f8d020300000f832000050601f90100050601f10100050601eb0100051c01e302750227220d0404012b07090807010e050200000ecf1700050601c90100050601c50100050601c10100050601b5020100000eab02010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1381,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block98 (.nil))
      36 248 0x11a50200051f019d021c1c0805220118181805060a03010e05119b0203000011910201000011812000050601fb0100051f01eb02181d0d0d5e17032e02020e0305010e0510e91400052701e30100050601cb0100052101c3020a02170129020201010118061b0c0301100510c11600053b01b90100051c01b5020b02200e07141501021315070a100e1100054101af0100051f01a50217011216201104091211070216010e0510a30203000010a1020100001097021502040104080a02182e011921040402020201011405020000108702020204031701187817010d0122090f0110050200000fe9020100000fe102015c00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1381,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_02Block99 (.nil))
      36 295 0x13d90200050601d30100050601c70100050601b502010000139d020c01311602130232010213040c05139b18000519019102180c231b160111050318050c04040e05138f02030000138d02011404080f0118070a0501011818090107050201140513893300052d01fb020c0131180b05030209121505070c0301100502000012db0207270c0e15450c0304020a0512d92800052301c10100050601bb0100053a01b10276021609291715100c05060e0c0512af1200051d01ad0204011406040c160a0d040202031818160102120512ab0203000012a30201000012952400053b01f902090502180701a10f200a010e010c0511f51300051d01dd0276021817012b020317010b0c010208080601120511db0203000011cb0201000011b302012600450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_02Block101 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1283component_02Block90 hcut01) (.cons rankEight1155Head1283component_02Block94 (.cons rankEight1155Head1283component_02Block97 (.cons rankEight1155Head1283component_02Block100 (.nil)))))
      15 1059 0x14b5020f010132080804025e140611071f0f031014000b4301e702140d11170118080e0101101f01030a040701121500133f0114b50212041b300f02191a0e030b010c0502000014930201000013e5021009190611012e01250e0d0603010e0513e3020331000e0890010201020e0a16020e0716010319180d0a010112000000160b020a350a031301010c0b19190e25000a07dd010af728d909861be3949bead910d58c90d9cf0bf3d1e7addd07c9cbaac08105c78485c8c503fbf0cd8f9f02c3998e95ab01c1f5bbd9cd65c9dc9cd32e95efdebd1bd9f69f8b099dfcdfd908a886ecd907dcc5e1af02e2d7cef302c9c1f5e501d4e7e2c560dddbab41f3cae1209f9eb911fccec909b58ad704cdcdbf02c8d4af75f5f36dc6e520eff720b9e513dce1018e000601c30102fec503000501c30136d31e89240af707001a01c301b101000604d6018128e309861bfcc8fca4af10e4abe495e90bfec3ec8fcb07d0c2b995c705cc8ecc87a303ffc1a4859902c5c0e8b1ed01c3a6f1eadb66a6d481852ec08ef4eb1bf3a2c68d09a6b697af08afd4b2af07e3ce9c8902e59c90e502cbefb48301d6aabda361b69bed42aff0e720bcdecf128d87bf09bdd9a104d1e8f902cb818976e1e56eab83218e8120b9e513eee7018d000701d60181a302000601d601851e89240b8106001901d601148f010100001805071348050c1d07020d0405010e15000704bf0113e302000b8f28f109861ca092e9dbc110f9d88c9da70c8de3bfcbe507da9cb48da905d39daedf8d02c8dee6d9e301c59fa482d567a8e28dcb2efba0fac51c96e0c9c309b2a098c108baa7adc107edc0bb8702e8e2b9eb02cf95bead01d8bb898d62b28fe34384a68920e685a112a48ab109c9e0ef04d7dc9702cea68777f8eb6fb7ad21b88f20b9e5148889018c000701bd01858d02000601bd01cb1e89230b8f06001a01bd01e201020000000b9328f509861caaa7f6d8fd10ffe4e0e8cb0c92918ea69107dcffa0afc505d5a1caf89902c9d58ae59701c5e6a089c167cdf8b5df2f8c93e9f11ca0f2a5f709b5d0e1fd08bdace2fd07f0aa9fab02e9e4a0ff02d08e8ab901d988fa9962d5c397439cb5a520f1ebdd12aad4ad09cd99f304d9b3fb02cf9eab78a3ff6fdfb921c49320b9e5148fa5018e000801bd019901000601bd01df1e89230b9306001a01bd01d501000501bd010b9528f709861cafb2bd97db1182eb8b8e9d0c94a7f5d3a707deb0d6c0d305d6a3d984df02ca909ceaf101c689de8cf767e0c3c9e92f94cda1c71ca5fb949109b7a986db08beefbddb07f1df91bd02eaa594c902d0cab0bf01d9aff2df62e79cf143a8bcf320f7defb12adf9ab09cef6b504da9fed02cfdabd78b9c96ff3bf21ca9520b9e51492f30cf5ef06bee10386df01e2c96ea137e91e89230b950ae50a830983038101e701a5694d372321150f0b070503011313cf010101ba001d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1283component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1283component_02Block101 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] 1455 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] 1375 3 (10^21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1283component_02_closed hcut01)
