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
  private theorem rankEight1155Head1283component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      10 596 0xd9f020301020202040201180f1e63063a110d01021216000a47010d8102100907280808050b0d38130701010e050cff0203000019000d03b4019f021921020d180c05020203061217010b020702010214050200000d9502011f000a31011b13040109030c5a1904010a25010d0c100000000c020c0c0b0d0b010c1501010118031c11011227000a02d7010cdb2cad098607cacf83b5a103b998a4bb8f0288dbafbd89018ad4b7ac973f83bc88b925e8bdd1ef0ccdbf9ba50bacc2e4a508fdd3b5b303e496a1b702ff9be79102a2c0c7a1018486898f4cd2ae9d29c08a9714f3c6e50af9bdbb04fd84d502fe9cb301a0fcb772d991269ddb268bd516f89d73000701a201bcf102000601a201c71e891f0cdb06001a01a2019d01010000000ce52cb7098603bbf3b0c8b1028aabd0abb7018bc1c2bba93fb586f88726869de1d10cd7b4cb9b0bb5b9c29b32000601c901e793968904000601c901a4a58d9f0184edfab109000501c901e0dda903001101c901a1fb8903000701c9018bd502001901c901d501001801c9019301010000010700810900060101070a018f01000b0a010101000601a9010d8d02000ce52cbd098603bdc5d8c5bf028ba9e8a9d9018c83cf83c73fd38cd3892698a1989f0cddb5ddb50bbaedf6b50984dbf08d03e8f9fce70381c9a5af02a5afcaf10185acf3bf4d8ed4a329f4c1c71583ffdb0b828c850580f9eb0380c98d01a2c7e773b3af26bbe5269ddb178aa30cf5ef0683e703bfcf01d2bf6ea13ff91e891e0ce50cdb0a830983038101e701a5694d372321150f0b07050301130d8c010201a3000f0101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1613,1,false⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 880 0x94201030302020f1a010e10611818210d0201101100054401a901002244010db10200052001af020102040101012d030b6d090804020727011b12050200000da71b000506019d020100000d890208000c06fb010b01da01d32c9d098607c18a80fbe103b4eda3accf02868eaee7c90189a68091d73eb497aaf925b8f4b3af0cbdd1bbe50b9e9fc4e508f7ffeceb03dfb596f702fdaacef9029fd38de10182dffacf4ca28fe5298befd714e6b2ed0af2cbb304f9f3dd02fcabeb019fb1f77290f92685d325f3cd16e9e572000701da01bad902000601da019f1e891f0cd306001a01da01af010100001104030102010101131d1817190b0c140516000516010701010101010f150c2602032b1c030201011213000a0596010cd52c9f098607c2a1fcedd703b5b2ad8ef90286b7e7efaf0189bbdafdb13ebe86b8ff25beeaa2990cbfce8bb30ba082fab308f9b4defd03e080fe9102fde6f4ff02a080cbd70182f4d0f94cae97b32992afb114e9d7eb0af4a7f504fad7fb02fce7fd019fcb9172a2ff268bd525f3cd16edb373000701ab01bb9f02000601ab01a91e891f0cd506001a01ab01ad010100000da702000cdb2ca5098607c5e9f0c3b903b781cab5f70287b49386e10189fcebc0bf3edbd3e39125d0cbeed70cc5c3fa9d0ba5ad9b9d08fdd3b5b303e1e4b3df02ff9be79102a18985b90183b2d3f74cd2ae9d29a5eebf14f3c6e50af9bdbb04fd84d502fe9cb301a096df72d991269ddb25f3cd16f89d7c000701a601bcf102000601a601c71e891f0cdb06001a01a601a60102000001070081000ce52caf098603b9dafba1c9028983b0addf018ae9b1db813f8cffa9af25ee9998e90ccfb388a30bae9ea7a30984dbf08d03e4dfb7e10381c9a5af02a2ecbb8701849a83c94d8ed4a329c6ad811583ffdb0b828c850580f9eb0380c98d01a194e173b3af26bbe525f3cd178aa3770007019601bfcf0200050196013ff91e891e0ce507001a0196019b0100050196010cf92cc30986018cc2be90853fefd6b5eb26a9b3ed8d0ce391a4af0bc080bfaf0992ece5c103ead5bfe50386a4a1eb02a6b3a6a301a2e9a7e34e87a0af2a87aa8515a4f1c70b93a9990588e4970385a2c101a390e574e7eb26f7f925f3cd17aeaf0cf5ef0683e703b98701d2bf6ea140dd1e891c0cf90ccd0a830983038101e701a5694d372321150f0b07050301130d870101019300170101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1609,1,false⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 1091 0xdbd020604000508f6010d02211801541d07450410050dbb020300000db51400050601b30100050601ad0100050601a101000506018d020100000d87020f02071808040c2a010201010118180b090201021405021f001c08ea0105040101190b31050201011b0e090d0a010212130008089d01bb02000ccd2c93098607bb9295c29303b293f2c0fd0284bf91c0cb0188b9b9f7953e82ebe4db259ba7899d0cb3e2addf0b95aeb8df08f3e196b503dcba92f502fbf5dce7029defd8930181f8cafd4bfdf8fb28ebb19514dcc3f30aedb5ed04f7c78302faf7b5019eb3f571dae725f3cd25e7c916defb76000701ab01b98702000601ab01811e891f0ccd06001a01ab01ba010200000db502000cd32c99098607bed8f8bccd03b3e2ce84a30285bb959c950188fab5e48b3ea0afdc8525ad8384830cb9d6ac810b9ad7818108f7ffeceb03de9d80ab02fdaacef9029ef7e6cd0182b6baa34ca28fe528feea8b14e6b2ed0af2cbb304f9f3dd02fcabeb019effab7290f92685d325e7c916e9e57c000701a801bad902000601a8019f1e891f0cd306001a01a801b401000603f901d52c9b098607bff0c4908b03b4a7c1f0850285e4c1908301899089dddd3eaa9bd99325b2f782a50cbbd2abb70b9cb9eeb708f9b4defd03dee8cfbd02fde6f4ff029fa5968b0182cb8a854cae97b32985a7dd14e9d7eb0af4a7f504fad7fb02fce7fd019f98bd72a2ff268bd525e7c916edb372000701a801bb9f02000601a801a91e891f0cd506001a01a801b101010000000cdb2ca1098607c3b7a78ac503b5f69db3ab0286e0c4ebcd0189d185cad33ec7dfd0bd25c4d2fd8b0cc1c6a9d90ba1e2b6d908fdd3b5b303e0cbbcf302ff9be79102a0ada4c5018388f9ab4cd2ae9d2998e0d314f3c6e50af9bdbb04fd84d502fe9cb3019fe3f372d991269ddb25e7c916f89d79000701a901bcf102000601a901c71e891f0cdb06001a01a901ab01010000010700810da102000ce52cab098603b8cee0ce950288afa0aef3018abda9aaed3ef8fbc28325e296f4b50ccbb2a6e70baad0d9e70984dbf08d03e3c5c8cd0381c9a5af02a29091fb0183f088954d8ed4a329b994ed1583ffdb0b828c850580f9eb0380c98d01a0e1cd73b3af26bbe525e7c9178aa37a0007019601bfcf0200050196013ff91e891e0ce507001a019601a001020000000cf92cbf0986018c95f0eba13fdbb3a58f269d9ee3890cdf8aa1830bbcada0830992ece5c103e9b9e0810386a4a1eb02a5d5ece701a2b5d0a74e87a0af29f9fda115a4f1c70b93a9990588e4970385a2c101a2dd817dffdb26f7f925e7c917aeaf0cf5ef0683e703b7fb01d2bf6ea140dd1e891c0cf90cc90a830983038101e701a5694d372321150f0b07050301130d8b010100001302030909031b180e01020201010101013f0402030116000000020102020402030202611d060d30302f161a01011401ca000920010d850206130709101010070108070207010e050d83020317001d0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1611,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block1 (.cons rankEight1155Head1283component_01Block0 (.nil)))
      15 532 0xda90200112601830100142601050601a10100050601970202000604900101010010049f010da702000cd52ca5098607c5ec91fa8903b782cdfda70287b4e1feb10189fd94ecef3edbe6c8e125d0d792870cc5c7dbad0ba5b0ccad08f9b4defd03e1e5c48f02fde6f4ff02a189dc890183b2fba74cae97b329a5faef14e9d7eb0af4a7f504fad7fb02fce7fd01a0978f72a2ff268bd52685d316edb377000701af01bb9f02000601af01a91e891f0cd506001a01af01a601020000010700810da102000cdb2cab098607c9b5ded8e703b8d2cdf9e90288b1c8afbf018abec4b1a13ef9c1ff8f25e2c199890ccbc0b3830baaddb28308fdd3b5b303e3c9e68102ff9be79102a292d6e70183f19be94cd2ae9d29b9c3a114f3c6e50af9bdbb04fd84d502fe9cb301a0e38172d991269ddb2685d316f89d0180000701a201bcf102000601a201c71e891f0cdb06001a01a201a001020000000ce52cb5098603bbada39ed7028a81c8ac81018babbea39f3fab8584b126809ccfb70cd5b49abd0bb3d2dbbd0984dbf08d03e6c69ebf0381c9a5af02a3f6f8d90184d8fcd74d8ed4a329da919f1583ffdb0b828c850580f9eb0380c98d01a1e1bf73b3af26bbe52685d3178aa30cf5ef0683e703bfcf01d2bf6ea13ff91e891e0ce50cd30a830983038101e701a5694d372321150f0b07050301130d95010100000d810211500701100f060803010a050cff020301ba001b0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1607,1,false⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1240 0xdc30200050601bf0202000503ae01050601b50100052401af0202010202030102060115033e0a540c1701243a01010116050200000da31f000506018f020100000d89020109001501010b05de01c92c8d09860a91cfc4f98507b7cbb2c7d903b0c596fdd70283c38de5810187f8be8a9f3de5a7edb12589cb8eb70cadeeafbd0b9085f0bd08f0f7b29103dad7a5bf02fafd90db029ce7c9d90181badbd74be5e9df28d7f89f14d5f9f70ae9fce904f5fec702f9ff91019de8bf71b6db25e7c925e1c716d7df78000808a301fb01000501a8013eed1e89200cc907001a01a801c101010000000ccd2c91098607b9fa99d09d03b1cee8ded3028495d8b8e50188a3df8bbb3df8fcd6d52595b19ab30cb1e5de910b93cb839108f3e196b503dbeeabdb02fbf5dce7029dc29a9d0181e3f4d34bfdf8fb28e4f1bb14dcc3f30aedb5ed04f7c78302faf7b5019e9adb71dae725f3cd25e1c716defb79000701ab01b98702000601ab01811e891f0ccd06001a01ab01bd01000506fb01b702000cd32c97098607bdc0b49d8303b39da3b08d028591c8b6bb0188e4d0cda53e96bbf4cb25a78aacad0cb7d8e48f0b98f2df8f08f7ffeceb03ddd0f58502fdaacef9029eca93830182a1da8d4ca28fe528f8a7a514e6b2ed0af2cbb304f9f3dd02fcabeb019ee6857290f92685d325e1c716e9e576000701ab01bad902000601ab019f1e891f0cd306001a01ab01b6010200000db502000cd52c99098607bed7e7e1a503b3e28ca0cb0285baede0ad0188faa18df33ea0a6a99d25acfdb2ab0cb9d4bbb90b9ad5a8b908f9b4defd03de9cb89302fde6f4ff029ef7bba50182b6a6cb4cae97b328fee3f314e9d7eb0af4a7f504fad7fb02fce7fd019eff9372a2ff268bd525e1c716edb37c000701da01bb9f02000601da01a91e891f0cd506001a01da01b4010200001803041a0318200702020101031816010d0501010201010218000000030301190a0e240a180131010c2e000a04ae010cdb2c9f098607c29e82ae8b03b5b0c6f2850286b6ddde830189bb92cfdd3ebde5c79325bed6c4a50cbfc7c1b70b9ffd84b708fdd3b5b303dfff81bd02ff9be791029fffb48b0182f48c854cd2ae9d299299dd14f3c6e50af9bdbb04fd84d502fe9cb3019fcabd72d991269ddb25e1c716f89d73000701af01bcf102000601af01c71e891f0cdb06001a01af01ad01010000010700810da302000ce52ca9098607c8938483b503b888d3a4bb02888598afbd018aa7a592e33eeef9cead25dc95e29b0cc9b1f6890ba8e9f3890984dbf08d03e2f8d1830381c9a5af02a1e1fdb50183db8abb4d8ed4a329b2c8e31583ffdb0b828c850580f9eb0380c98d01a0c88373b3af26bbe525e1c7178aa301800007019c01bfcf020005019c013ff91e891f0ce507001a019c01a201020000000cf92cbd0986028ba28dd2b1018bffca98ef3fd1a1dce12697949e870cdd86dfad0bbac3d0ad0992ece5c103e8ebf08f0386a4a1eb02a5a7908901a29be4c94e87a0af29f3a6ef15a4f1c70b93a9990588e4970385a2c101a2c38f7debd526f7f925e1c717aeaf0cf5ef0683e703b7b501d2bf6ea140dd1e891d0cf90cc70a830983038101e701a5694d372321150f0b07050301130d8d010100000d87024b021201101a0102030f010709040501b300061701850211031007190a010203180a0102020204030112050d8302051a001f0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1601,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 1409 0xcc72c8509860a8b95dab39d07b2ede4b6d103aeb1f3bbdf02829df8bdb90187a1fc87e73dbdfe9ae924f1fef6bf0ca5ffd2950b88fbcb9508efc2bfff03d8a9998702fac0ead5029bb2a8d10180e8a9df4bd9e29128be85e714d2d4f90ae8a0a704f59aa902f9c2ff019d848771a4d525e1c725cfc116d4917a000801b101b501000601b101e31e89200cc706001a01b101cb01000505dc01c902000cc92c8709860a8ce3b2af9307b484cfcd9f03aef6bbbab10282c78a89b70187b7c29da93dc7e3f68724f7ef93d10ca7fab19b0b8adda89b08f0f7b29103d8f4b88902fafd90db029bdfbb9f0180fcecb14be5e9df28c4bfa914d5f9f70ae9fce904f5fec702f9ff91019d9d8971b6db25e7c925cfc116d7df7c000701af01b7fb02000501af013eed1e89200cc907001a01af01c801020000010700810dc502000ccd2c8b098607b6b2a5fabb03afffcbb7d5028399ada1b30187e2cec8ad3ddbafacc32583cfcdf50cabefefa70b8ea0e2a708f3e196b503da8af68d02fbf5dce7029cb9e0bb0181a5f1d54bfdf8fb28d1b2ad14dcc3f30aedb5ed04f7c78302faf7b5019dcf8d71dae725f3cd25cfc116defb0180000701a801b98702000601a801811e891f0ccd06001a01a801c401000604a701d32c91098607b9f6e7bea503b1cda3b3cb028494e285ad0188a3a188f33df8e0be9d2595a0a5ab0cb1e08cb90b93c5f9b908f7ffeceb03dbecd39302fdaacef9029dc198a50181e3b9cb4ca28fe528e4def314e6b2ed0af2cbb304f9f3dd02fcabeb019e9a937290f92685d325cfc116e9e572000701d401bad902000601d4019f1e891f0cd306001a01d401bd0101000009010301010d3c0a0b03301503010e000000120902540107350e02020102010101011028000a06ce010cd52c93098607bb8dd2d4f303b291ebb29d0284bdf3d1ab0188b8e79eb53e82c699bb259b90c2bd0cb3daebbf0b95a7d6bf08f9b4defd03dcb7f29502fde6f4ff029deeaaf30181f7fc9d4cae97b328eb98b514e9d7eb0af4a7f504fad7fb02fce7fd019eb39572a2ff268bd525cfc116edb373000701ab01bb9f02000601ab01a91e891f0cd506001a01ab01bb01000502d301b502000cdb2c99098607bed29498dd03b3dfc3ae930285b9a8b5a50188f9b9defb3e9ff7ab9525ace199f30cb9cb88d10b9accedd108fdd3b5b303de99cf9b02ff9be791029ef5e2dd0182b5c4934cd2ae9d28fec4fb14f3c6e50af9bdbb04fd84d502fe9cb3019efe9b72d991269ddb25cfc116f89d76000701a801bcf102000601a801c71e891f0cdb06001a01a801b401020000000ce52ca3098607c4c4ac89e303b6b6aba7ad02878780b19b0189e598cac53ed0f3f3ab25ca92abcd0cc3b0e3ef0ba3b5beef0984dbf08d03e191eaa50381c9a5af02a0d7bfe301839c91ad4d8ed4a3299ee4c51583ffdb0b828c850580f9eb0380c98d019ffba573b3af26bbe525cfc1178aa3790007019f01bfcf020005019f013ff91e891f0ce507001a019f01a9010100000d9502000cf92cb70986028aa2b0a987018bbcd6a1d93fb2ed83d72684f4cf810cd6fc9aab0bb586e1ab0992ece5c103e782a0b90386a4a1eb02a49af9ef43000601990187a0af29dfa3d915a4f1c70b93a9990588e4970385a2c101a1f5b97dafc326f7f925cfc117aeaf27000f019901dd1e891d0cf906001a019901940100050199018f02000cff2cbd0986018bfda8e29f3fd09e95b12696c5a6b70cdcecb7bd0bbaabf8bd09978bbbf703e8e3fdbf0387d993fd02a5a2b1d901a1cea1af4eabb79929f2d09f15aee0c10b98bedf058b90f10386d6f701a2c0bf7dafc32789ff25cfc117b9990cf5ef0683e703b5e301d2bf6ea140fb1e891c0cff0cc10a830983038101e701a5694d372321150f0b07050301130d8e010200000d8b0213150a0d02010107190d03010c050201aa00250101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1601,1,false⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block5 (.nil))
      21 88 0xdcd0200050601c90100050601c50100050601bf0100052201bd020902090201161b180c0c0c1b021303020202030114050200000db51d00050601ab01000506019501000506018f020100000d8b02010900270101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1603,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block3 (.cons rankEight1155Head1283component_01Block2 (.cons rankEight1155Head1283component_01Block4 (.nil))))
      19 201 0xdc30200050601bf0100050601b902010300097f01af020b0101020b2701080f019118090d030e050200000da50202021b00050101011810215f081001250b1912050da30f000545018f01000545018902010300200189010dbd020301020202041b18484601012f01170210050dbb1700052c01b50100050601b30100050601ad0100052001a302010b020317010a018518012d0308110e050da1020300000d8d020100000d87020201010107111008180d0402020210091008090807011605023b00230101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1597,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1754 0xdd702000cc12bfb09860a8391a2c7cf07acfbccc5cb03abdb8bc2c50280d0a0c1c30186b69d9c9d3d8d81d2d324d4cde4e50c9c99f6f70b8092f9f708eba3e9c903d5b0fdfd02f98bf8c30299d0cbcb018081dcc54bb5cba7289de69d14c8e5ff0ae38ae104f2edcf02f88ec9019c86fd70eec325cfc125c3bd16c9a77d000701ae01b5e302000601ae01c51e89200cc106001a01ae01d601000604c501c72c8109860a87f8e590a907b0befdae8d03ada8a1dae30281cbade9d50186f6db86cb3daaa9b1c524e698eac30ca288a3c10b85b6b8c108efc2bfff03d79292eb02fac0ead5029ad7d88d0180bf90e34bd9e29128b18ccb14d2d4f90ae8a0a704f59aa902f9c2ff019cd1eb71a4d525e1c725c3bd16d49178000801e601b501000601e601e31e89200cc706001a01e601cf0101000004050102020101020f0716050b0d750201240c0c0c011600000011030102010117011107200c010101013013040233000c07a501c92c8309860a89c5fba8c707b1d5b8a6a303adecd3e2ed0281f4b2a1db01878c9aaa853db48bfbeb24ec87978d0ca482b2af0b8797cdaf08f0f7b29103d7dd99e502fafd90db029b84dca30180d3cced4be5e9df28b7c48514d5f9f70ae9fce904f5fec702f9ff91019ceae571b6db25e7c925c3bd16d7df78000701b101b7fb02000501b1013eed1e89200cc907001a01b101cd010005079f01c902000ccd2c8709860a8ce0a7d98307b482ae96cf03aef5b7f3810282c6bb91e70187b798f0f93dc7d190b724f7e3f0a10ca7f6d08b0b8ad9f78b08f3e196b503d8f3a7d902fbf5dce7029bdee4cf0180fcc5814bfdf8fb28c4b2f914dcc3f30aedb5ed04f7c78302faf7b5019d9cd971dae725f3cd25c3bd16defb7c000701a801b98702000601a801811e89200ccd06001a01a801c801000509c5010cd32c8d098607b7c5deff9103b0c2ce8b9f0283c1c8b9f90187f7d6dba73de4f8efa92589aef5ff0cade4fcd50b8ffdb5d508f7ffeceb03dad4bcc702fdaacef9029ce5f1910181b9f99f4ca28fe528d7d9a714e6b2ed0af2cbb304f9f3dd02fcabeb019de7c77290f92685d325c3bd16e9e573000701a801bad902000601a8019f1e891f0cd306001a01a801c101010000000cd52c8f098607b8dc99f7a703b1878093a90283eaccf1ff01888d95fee13deedbb9cf258f9da2c90cafdf8bc30b91decac308f9b4defd03db9fc3c102fde6f4ff029d92f5a70181ceb5a94cae97b328de90e114e9d7eb0af4a7f504fad7fb02fce7fd019e80c172a2ff268bd525c3bd16edb379000701c301bb9f02000601c301a91e891f0cd506001a01c301bf0101000024045502021b0b0b01010a020a0101011016000701dc010db902000cdb2c95098607bc9fcadfe903b2d496abc70284e5da9a910188cdd3e98f3e8c8398c125a0e8a8a70cb5cdb88d0b9782898d08fdd3b5b303dd80d8af02ff9be791029e9a81e901828be9c74cd2ae9d28f1b78f14f3c6e50af9bdbb04fd84d502fe9cb3019ecbaf72d991269ddb25c3bd16f89d77000701db01bcf102000601db01c71e891f0cdb06001a01db01b801020000019b250c05040f0912040509020101060610000000011c15281e0006010101161902070a02010203140b000a0586010ce52c9f098607c28ff1b8d703b5aa90d3f90286b2f0b2af0189b9909ab13ebcf08bff25be9087990cbfb082b30b9fe7f1b30984dbf08d03dff7fb910381c9a5af029ffb96d7460005019f014d8ed4a32991ccb11583ffdb0b828c850580f9eb0380c98d019fc89173b3af26bbe525c3bd178aa3280007019f01bfcf020005019f013ff91e891f0ce507001a019f01ad010100000d9902000cf92cb309860289cd9ce2eb018b9088fcf53f9ec9f2fb25f8dfc4fd0cd2f596ff0bb1b3c1ff0992ece5c103e5e6c0d50386a4a1eb02a3bdc0b3430006019f0187a0af29d1f6f515a4f1c70b93a9990588e4970385a2c101a1c1d57d87b726f7f925c3bd17aeaf27000f019f01dd1e891d0cf906001a019f0198010005019f019302000cff2cb90986028ac8aa8afd018bd0c6e7a33fbbf1d1ed268aaacadb0cd8e3c3c90bb6d780c909978bbbf703e7c7d5c30387d993fd02a4c4ccf53d0006019901abb79929e59da315aee0c10b98bedf058b90f10386d6f701a28cc37d87b72789ff25c3bd17b99927000e01990140fb1e891d0cff07001a01990192010200000d8f02000d832cbd0986018bfbc5ae973fcfb6e6b9269687a3ef0cdcd7e1a50bba99aaa50999f5a09b03e8dde3b70388d1e08902a59ed5a101a19ac9f34ec3c6b529f28c9715b5aabd0b9bf7e3058cd9ad0387cf9b01a2beb77d87b727968325c3bd17c0b50cf5ef0683e703b4d701d2bf6ea1418f1e891c0d830cbd0a830983038101e701a5694d372321150f0b07050301130d8e0102019c00290101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block8 (.nil))
      23 140 0xdd90200050601d10100052201cf020b06020202031e12180c0903180a1d02050101011600064d01cb0100050601c30100050601c10100054101bb0223191827020302010c04091105010d080201010114050db9020300000daf021b0111071829270005010101192504030101010214050200000d99100005060193020100000d8f020109002b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1597,1,false⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block9 (.nil))
      23 135 0xdd90200050601d10100051e01cf0219040101102118070907300a07070101101300054b01cb0100050601c30100050601c10100053f01bb020b06040402510c01101c07130101030110050db9020300000daf0211010307100818180b02040707110f0207090c02010116050200000d9b3a0005060195020100000d91020109002b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1583,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1881 0xcbd2be9098609f4dadaedc107a2b1ba8c8503a6f3c8f9eb01fddef8c98d0184f4e3dd933cb58ab5fd249fecd3cb0c8acef1990af0a8be9908e8ba85a503d08dbfb302f893acb70296bba6857ec9bfeb4b9dbc8b27e3f39314c29c830adfd1dd04f1a59302f796a5019aa6b370cab725c3bd2599af16c28b79000701b001b4d702000601b001b11e89200cbd06001a01b001ed01000509ff01e902000cc12bed098609f7f1bae49507a4dbdea7a903a7fb93cc8701feb0a5add101859fb285cf3cc8b9d48124abbc98e70c8ebeddcd0af3e6eecd08eba3e9c903d1a2a4ef02f98bf8c3029794c9a97ef28a874bb5cba727f0d3cf14c8e5ff0ae38ae104f2edcf02f88ec9019ad7ef70eec325cfc12599af16c9a77b000701b001b5e302000601b001c51e89200cc106001a01b001e801000505f601e102000cc72bf3098609fcd3cad69307a89b94d09f03a9c6c3c7b101ffaaa8c4b70185dfa7c2a93ce5c0c18724bcf3c0d10c94a6c09b0af984b79b08efc2bfff03d381bd8902fac0ead502989abe9f7faef9b14bd9e2912883e4a914d2d4f90ae8a0a704f59aa902f9c2ff019ba28971a4d525e1c72599af16d4917b000801b401b501000601b401e31e89200cc706001a01b401e001000909ef01df02000cc92bf5098609fe9efad1bd07a9b0a6ddf103aa8aa8f0bf01ffd2fef6d90185f4ced6c73cef98908924c2dba39f0c969eb6b50afae3cfb508f0f7b29103d3cbefe702fafd90db0298c78ff17fc39ebf4be5e9df288a94c714d5f9f70ae9fce904f5fec702f9ff91019bbae771b6db25e7c92599af16d7df7b000701dd01b7fb02000501dd013eed1e89200cc907001a01dd01de01000508bb01011702180e1b02020101012b0c1101100000000a06020102020b05091266030904030302011226000a0ae0010ccd2bf909860a81b5dac89107abdacaf99503ab91f3c2db0280a4abdb9d01869f9cff833d82c7ae8d24ceaae8bb0c9a8ea2e90afea1ffe908f3e196b503d4e0d5a302fbf5dce70299a0b3957febe8db4bfdf8fb2896f58314dcc3f30aedb5ed04f7c78302faf7b5019beca371dae725f3cd2599af16defb78000701b501b98702000601b501811e89200ccd06001a01b501d9010103000706de01d302000cd32bff09860a8697eaba8f07af9a81a28b03acdda3be8502819eaef2830186df92bbdd3d9fce9b9324dfe290a50c9ff685b70b83bfc8b708f7ffeceb03d6bfedbd02fdaacef9029aa6a88b4f000601b101a28fe52ae2f2d714e6b2ed0af2cbb3068e90b102fcabeb019cb6bd7bfb8d2685d32599af16e9e527000701b101bad902000601b1019f1e89200cd306001a01b101d2010005048401d102000cd52c8109860a87e39ab5b907b0af93afdd03ada188e7930281c785a4a50186f4b9cffb3da9a5ea9524e5c9f2f30ca1edfbd10b859ee0d108f9b4defd03d78aa09b02fde6f4ff029ad2f9dd4f000601a801ae97b32ae9d4b114e9d7eb0af4a7f5068f8c8702fce7fd019ccf9b7bfb8d268bd52599af16edb327000701a801bb9f02000601a801a91e89200cd506001a01a801d001020000000cdb2c87098607b3eec9d8d303aeecb8e2bd0282c188bb8b0187b4af8cd53dc6acd79b24f7819add0ca7d5de9f0b8abca99f08fdd3b5b303d8e9b8b502ff9be791029bd8eed34c000501ab014cd2ae9d2afdf9bf14f3c6e50af9bdbb0691ff8902fe9cb3019d99b57bfb8d269ddb2599af16f89d28000701ab01bcf102000601ab01c71e891f0cdb06001a01ab01c9010100000dbf02000ce52c91098607b9d8a49ced03b1bfb3b08302848cb8b6b501889ef2f1eb3df6e2e2a525948887e30cb1adada10b9398a2a10984dbf08d03dbddb68b0381c9a5af029db886ed4f000501a5014d8ed4a32b9fe2811583ffdb0b828c850696e9b70380c98d019e958b7bfb8d26bbe52599af178aa328000701a501bfcf02000501a5013ff91e891f0ce507001a01a501be01000502ce01a902000cf92ca5098603b6e5a8cb8f0287a398ad890189f3fabc973ed7cef8b925ce95e1ef0cc4dccba50ba4d094a50992ece5c103e1c5b1b70386a4a1eb02a0f6b7a143000601a90187a0af29a39a9715a4f1c70b93a9990588e4970385a2c101a08cb77bfb8d26f7f92599af17aeaf27000f01a901dd1e891e0cf906001a01a901a801000802c8010da302000cff2cab098603b8b0d8c6b902889d9bc3ef018ab3eff8f13ef4d5e5bf25dfcd89d90ccac4adf30ba9eddcf309978bbbf703e3a4c9d10387d993fd02a1fcac97440006019f01abb79929b6aaf115aee0c10b98bedf058b90f10386d6f701a0d6d17bfb8d2789ff2599af17b99927000e019f0140fb1e891e0cff07001a019f01a2010200000d9f02000d832caf09860288eec8a8b3018adebea1ad3f888583c325eb9ccef50cceb49aa70badac8da70999f5a09b03e4b9af8d0388d1e08902a2d5cfbb019fe5d7e14ec3c6b529c38bad15b5aabd0b9bf7e3058cd9ad0387cf9b01a1888d7bfb8d2796832599af17c0b50cf5ef0683e703b0ed01d2bf6ea1418f1e891d0d830caf0a830983038101e701a5694d372321150f0b07050301130d9e010200000107008101a8002b0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block11 (.nil))
      25 96 0xdef0200050601e90100050601e30100050601df0100051e01db02150101191827020401020b0d0914120210050200000dd31900050601d10100050601cb0100050601bf0100050601a90100050601a3020100000d9f020109002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1583,1,false⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block12 (.nil))
      25 157 0xdef0200050601eb0100050601e30100055201e1020e031f0711181806080a10050310070210050ddf1600053101db020204030201180115021166131f0e0a09010f12050200000dd5020c0702021a0927310d130d040c050dd32c00053301d30100050601cb0100050601c10100050601ab020100000da50202010d1f0c101501012e030d0301060210050da3020300000d9f020124002f0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1579,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2162 0xcaf2bd7098615c7d9c5b3e909e6b4ab97c70797f39791a303a291b987ed01faf0ef84db0183b583a7853bddf5eeeb23ebc6dc8d0bf997c9af0ae0cfe4af08dec7e6a703caeff6e502f4eda28d0293a9c7a37d92f1ed4ac986e929dbd0cf14ab99910ad3ca8f04ebe7c102f3f1a70198c7e56fcc8d2599af258dab16a8e90a92c70683e703b0ed0188000501b1013deb1e89210caf07001901b1010e8302000509cc01f302000cbd2be5098609f1c0aebd8507a084c49bd903a5eae4e9d701fd8cefd9810184c9e5969f3ca1c5a1b124948ffab70c86dad3bd0aece694bd08e8ba85a503cef7b1bf02f893acb70295e19dd94f000601ae019dbc8b2a8aed9d14c29c830adfd1dd04f1a59302f796a50199f4bf70cab725c3bd258dab16c28b27000701ae01b4d702000601ae01b11e89200cbd06001a01ae01f201000605bf01c12be9098609f4d68aeca907a2ae87fa8d03a6f283cee301fdde8295d50184f4a5dacb3cb4ee9dc5249fdbdec30c8ac99fc10af0a3b4c108eba3e9c903d08be6eb02f98bf8c30296baa48d4b000601ae01b5cba72a98aca114c8e5ff0ae38ae104f2edcf02f88ec9019aa5eb70eec325cfc1258dab16c9a727000701ae01b5e302000601ae01c51e89200cc106001a01ae01ed01000601ae01c72bef098609f9b6d5b39f07a5ecadc7db03a8bcf1e6b501fed7ddf0d30185b486c18d3cd1ebd7e324b18db4d50c90af91c70af5bfa4c708efc2bfff03d1eab6ed02fac0ead50297bfeddb4b000601ae01d9e2912aaccae714d2d4f90ae8a0a704f59aa902f9c2ff019aefed71a4d525e1c7258dab16d49127000801ae01b501000601ae01e31e89200cc706001a01ae01e5010006049101c92bf1098609fb81c3caf107a7818fb6f503a980c198fb01ff80a78efd0185c9a6e3a33cdbc095ed24b6f3a6db0c92a6b7c90af79df4c908f0f7b29103d2b4d1c302fafd90db0297ecb0f54b000601b501e5e9df2ab3aaa914d5f9f70ae9fce904f5fec702f9ff91019b88c371b6db25e7c9258dab16d7df27000701b501b7fb02000501b5013eed1e89200cc907001a01b501e3010103000709dc01df02000ccd2bf5098609fe979ffa9507a9aad395a903aa87dffe8701ffd1b9cbd10185f3e7a7cf3ceee9928124c2bf8ae70c969583cd0afadb94cd08f3e196b503d3c986ef02fbf5dce70298c5b7a94f000501ae014bfdf8fb2ac0e9ad14dcc3f30aedb5ed0689a1ab02faf7b5019bb9ef7bd38125f3cd258dab16defb28000701ae01b98702000601ae01811e89200ccd06001a01ae01de010006048701d32bfb09860a82f7eac18b07ace8f8e2f703abd2ce95d90280cb95a6cf0186b3c88e913d8be6cc9f24d3f0e0f90c9bfaf5d30afff784d308f7ffeceb03d5a7d6f102fdaacef90299cb80f74b000601ae01a28fe52ad587f314e6b2ed0af2cbb3068c93b502fcabeb019c83f17bd3812685d3258dab16e9e527000701ae01bad902000601ae019f1e89200cd306001a01ae01d701010000000cd52bfd09860a84c2d8d8dd07adfddad29103ac969dc89f0280f3dec4f90186c8e8b0a73d95bb8aa924d9d6d2ff0c9df29bd50b81d5d4d508f9b4defd03d5f1f1c702fde6f4ff0299f7c49152000601ab01ae97b32adbe7b514e9d7eb0af4a7f5068d8ee302fce7fd019c9cc77bd381268bd5258dab16edb327000701ab01bb9f02000601ab01a91e89200cd506001a01ab01d501000504a601cf02000cdb2c83098607b1bc809fdf03ade18bdff10281edba9ff7018788c996e93db2b8c4c724eb88a9910ca3d88ddb0b86f1c4db08fdd3b5b303d7d0c1c902ff9be791029afd8ddf49000501a8014cd2ae9d2af085fb14f3c6e50af9bdbb069080ed02fe9cb3019ce6c97bd381269ddb258dab16f89d28000701a801bcf102000601a801c71e891f0cdb06001a01a801ce01000506e6010ce52c8d098607b7a3e9cbe103b0b398dccf0283b8a8b7c90187f2eac1d73de2defaf9258885e3af0cadaccbe50b8fcad4e50984dbf08d03dac3c6f70381c9a5af029cdbdde146000501d3014d8ed4a32b91e3c51583ffdb0b828c850694e9d30380c98d019de1f77bd38126bbe5258dab178aa328000701d301bfcf02000501d3013ff91e891f0ce507001a01d301c30101000003010c0d2319030601011918090306010301010114000000040f0e1305018407140912060a0e010e2d000a0594010cf92ca1098603b5d7b2d68b0286ce84e6ed0189c7ad97b33ec3abe7dd25c280d7eb0cc0d5c7f90ba0fcf4f90992ece5c103e0a9d1d30386a4a1eb02a098fde540000601a50187a0af2bd59ed915a4f1c70b93a9990588e4970385a2c1019fd8d37bd38126f7f9258dab17aeaf27000f01a501dd1e891e0cf906001a01a501ad010100000da702000cff2ca7098603b7a2a0eddd0287c7e0c1eb018a878dfdf53ee0a9a1fb25d3b2adfd0cc6bbb9ff0ba698e4ff09978bbbf703e288a1d50387d993fd02a19ec7b349000601a301abb7992be9bd9f15aee0c10b98bedf058b90f10386d6f701a0a2d57bd3812789ff258dab17b99927000e01a30140fb1e891e0cff07001a01a301a601000901a301a302000d832cab0986028898f2febf018ab1cec2a13ef3d29e8f25defe92890ccaaa86830ba9d685830999f5a09b03e39cd7810388d1e08902a1f7cde73d000601a301c3c6b52bf6fca315b5aabd0b9bf7e3058cd9ad0387cf9b01a0d4817bd381279683258dab17c0b527000f01a3018f1e891d0d8306001a01a301a201020000010700810da102000d852cad09860288c1bc9ce9018ac6eee4b73efda6dc9925e4e4848f0ccca1ac850babb4d585099baa92ad03e3e6f1d703898e868f02a2a49181019fb280a54ecfce832bfddbe515b8cfbb0b9dd4a5058dbdcb03888bad01a0ecd77bd381279c85258dab17c4830cf5ef0683e703afe101d2bf6ea141991e891d0d850cab0a830983038101e701a5694d372321150f0b07050301130da0010201a600330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block14 (.nil))
      28 110 0xe850200050601f30100050601ef0100050601e70100050601e50100050601df0100050601d90100050601d70100050601cf0100050601c50100052001af021d0302010514300c020102021c250502020412050200000da91b00050601a3020100000da102010900350101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1579,1,false⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block15 (.nil))
      28 169 0xe850200050601f30100050601ef0100050601e70100050601e50100052101e1020f08020501011847010609070211041c10050ddf1600054b01d90100050601d70100050601d10100050601c50100051801af027c040e050111060109100a050200000da9020100000da502090a2b24150230010b02042500051f0110050da3020300000da30211020713053d040501120716010909030201010114050da102032500350101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1571,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2254 0xe8f02000caf2bcf098615b9dbec909109e086ebaa9f07939ecedadb03a082a3e3b501f9ce95bbd30182dfe6d68d3bb797b2e323d4a7d1d50bf1b7f0c70ad9d383c708dec7e6a703c8c6abed02f4eda28d0291f780db7cc1ddb54ac986e929c0c9e714ab99910ad3ca8f04ebe7c102f3f1a70197e4ed6fcc8d2599af24f5a316a8e90a92c70683e703b0ed018b000501b5013deb1e89210caf07001901b5010e8e0200090bdf01fd02000cbd2bdd098609eb8bd5dc8d079baad8bb8103a3d99cc9af01fbe8ddf8e90183f3e888b73bfabaf89923fcd6c88f0bfef298850ae5e1c18508e8ba85a503cccb95d702f893acb70294ad8d814f000601de019dbc8b29efc7e514c29c830adfd1dd04f1a59302f796a5019990d770cab725c3bd24f5a316c28b27000701de01b4d702000601de01b11e89200cbd06001a01de01fc010200000b050202020101011808102e020b0c01150318011400000001070302025e0f084c13292c10010e2c000b079701c12be1098609ee9faafcd1079dd2db9fd503a4dfe3d49b01fcb9bbe5dd01849e8d84c33c8dd7b0cd24889ae9fb0c82dea3a90ae99cc0a908eba3e9c903cddeeae302f98bf8c3029585d9d54b000601b201b5cba729fcfe8914c8e5ff0ae38ae104f2edcf02f88ec90199c1e370eec325cfc124f5a316c9a727000701b201b5e302000601b201c51e89200cc106001a01b201f7010008079701000cc72be7098609f2fceaedb707a18edfb6d303a6a9cea4bd01fdb2c8c98b0184ddc4bed53caac2859b2499c19cdd0c88c0b49f0aeeb4ff9f08efc2bfff03cfbcaab502fac0ead502968accd34d000601ae01d9e2912a918fbf14d2d4f90ae8a0a70682b98902f9c2ff019a8bb57b82e925e1c724f5a316d49127000801ae01b501000601ae01e31e89200cc706001a01ae01ef0100050de4010cc92be9098609f4c6d5bdd907a2a2e0e8fd03a6ecf1e9f301fddaf7bfc50184f2d6fcdb3cb490a1b5249fa3add30c8ab6b9f10af092bef108f0f7b29103d08694fb02fafd90db0296b6f2fd4c000601b101e5e9df2a97ead114d5f9f70ae9fce90683b3e702f9ff91019aa3fb7b82e925e7c924f5a316d7df27000701b101b7fb02000501b1013eed1e89200cc907001a01b101ed010100000de902000ccd2bed098609f7daaade9d07a4cae3cdd103a7f3b8f4df01feabd5acb901859cfbf8e73cc7acd9e924aae7cfbf0c8ea2c5950af3cdbe9508f3e196b503d199ea8702fbf5dce702978fbfd155000501ae014bfdf8fb2aa5a0f514dcc3f30aedb5ed0685a9a302faf7b5019ad5877b82e925f3cd24f5a316defb28000701ae01b98702000601ae01811e89200ccd06001a01ae01e801000509e3010cd32bf3098609fcb7eacf8307a886e7e4cf03a9bda3c58101ffa4e28fe70185dcb3b2f93ce497aeb724bc8e82a10c9484d68b0af8e5fd8b08f7ffeceb03d2f7a9d902fdaacef9029894b2cf4c000601d801a28fe52ab9b2ab14e6b2ed0af2cbb3068899bd02fcabeb019b9ed97b82e92685d324f5a316e9e527000701d801bad902000601d8019f1e89200cd306001a01d801e1010100001c0305210f101b03010117180f01040610000000260e017816011910051704010c26000a09b4010cd52bf5098609fe81d59fa507a99ae996f903aa80c78ab701ffcd9186a10185f1c5f0ff3cede5cad124c1f093970c95fadbdd0afac3bcdd08f9b4defd03d3c1949f02fde6f4ff0298c0d8f94c000601b501ae97b32ac08dbd14e9d7eb0af4a7f50689949b02fce7fd019bb79f7b82e9268bd524f5a316edb327000701b501bb9f02000601b501a91e89200cd506001a01b501df010103000701b501d902000cdb2bfb09860a82df95908b07acd6edadf703abcab1dad90280c69de9cf0186b0fdab913d8ad09f9f24d396c5f90c9bdcecd30affdbfbd308fdd3b5b303d59ed3f102ff9be7910299c5cbf74f000501af014cd2ae9d2ad49ef314f3c6e50af9bdbb068c84b502fe9cb3019c80f17b82e9269ddb24f5a316f89d28000701af01bcf102000601af01c71e89200cdb06001a01af01d801000903ff01cd02000ce52c85098607b2baf4a9c903ae9ae3b5e702829088b9f101879ad9e1af3dbad7aca124f0819ac70ca5ab88ed0b88afb9ed0984dbf08d03d88fe8cf0381c9a5af029ba38bc949000501ab014d8ed4a32af5e6cd1583ffdb0b828c850690ea8b0380c98d019cfbcf7b82e926bbe524f5a3178aa30cf5ef0683e703bfcf31000501ab013ff91e891f0ce507001a01ab01cc01000501ab01b702000cf92c99098607be8382a0ed03b3bbc6ec830285a3dddab50188ee92cdeb3e9ae5c6a525a9d6c3e30cb8c7c1a10b99d6b6a10992ece5c103ddf2928b0386a4a1eb029ede8aed49000601a50187a0af2bb8f68115a4f1c70b93a9990588e4970385a2c1019ef18b74e7eb26f7f924f5a317aeaf0acfa12a000c01a501dd1e891f0cf906001a01a501b6010200000db102000cff2c9f098603b585b1bca502869ceabde30189adca87fd3eb7d09af325bafcf6c50cbea9d2970b9eeef59709978bbbf703dfcfd1dd0387d993fd029fe2fdeb49000601a901abb7992bcd87b715aee0c10b98bedf058b90f10386d6f7019fbadd759dfd2789ff24f5a317b9990ad4972a000501a901c901000501a90140fb1e891e0cff07001a01a901b001020000010700810dad02000d832ca3098603b68bf8c7910286edc8aad70189d7ef84893ecaecd3a725c6c198b10cc295ddbb0ba2a9f4bb0999f5a09b03e0e3a6e90388d1e08902a0bbcabf4d000601a201c3c6b52bdabddb15b5aabd0b9bf7e3058cd9ad0387cf9b019febe97b82e927968324f5a317c0b50ad7bb0683e703ade330000601a2018f1e891e0d8306001a01a201ac01020000000d852ca5098603b6cf9c8cc7028795f7a1910189ed81c28f3ed4baefc125cca3a9a70cc48be38d0ba487b48d099baa92ad03e1ad91af03898e868f02a0e7f0e9019ecad1ad4ecfce832be198ed15b8cfbb0b9dd4a5058dbdcb03888bad01a084af7b82e9279c8524f5a317c4830ad98d0683e703aea501d2bf6ea141991e891e0d850ca30a830983038101e701a5694d372321150f0b07050301130da9010101a500330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block17 (.nil))
      30 392 0xe95021102070612182601020202031701130202010a050202020418050200000e8f2200050601fd0100052001f90202040101010e3813010102030a0e17100208121500052e01f10100050601ef0100050601e90100050601e30100051c01e10206043326010205020e0a111905020e050200000dd91700050601cd0100050601b70100050601b10100050601ad020100000dab020109002e01010a33011504041916190f010402021908030a031702120000001604190f08010c0a0210030401180e0a08111200002b000801b8010cab2bcb098615b2e3e3e29509dcf39689db0790f6cbf687039efbdcd8c901f8fdb7cedf0182b5c1da813ba3fafaaf23c8e3afe90bedcbe5a30ad69884a308dbde828303c7b2d6e102f3f4d68102919eb4877c99bac94ab0f7cd29b393c314a4cf950ad0918b04ea9f8502f2f9830197b3e16fa881258dab24f5a316a1cd0a8fa30683e703afe101d2bf6ea13dd71e89210cab0ca30a830983038101e701a5694d372321150f0b07050301130e93010101b000070101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1571,1,false⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block18 (.nil))
      30 217 0xe95020d0833101d010101260901090f010e050200000e911800053b01ff0209020e0f091818182e01010d0103070110050dfd1600056701f9020618160206120a0304062e03090903020101121500053401f10100050601ef0100050601eb0100050601e30100055801e10203040201090e021107741b011f1105060505030114050200000ddb0216141e080e2001290503110502010e050dd93000051d01cf021104061801300f0502011021070a0501010112050dcd020300000db91e00050601b30100050601ad020100000dab02010900390101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1567,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2403 0xe9902000cab2bc7098615abe798c6f909d9ddb9dab7078ecd8897d3039df4bdf3bd01f8aca5928b01828b8195d53b90d1fe9b23bd97cbdd0be9dd999f0ad2dae49f08dbde828303c69ea1b502f3f4d6810290c5add37bf0fdbd4ab0f7cd29a5d4bf14a4cf950ad0918b04ea9f8502f2f983019782b56fa881258dab24e99f16a1cd0a8fa30683e703afe1018b000601d901d71e89210cab06001a01d901980102000006040202012d03171601230a1a040e000000070405160e0c08273a100a22000b0e8701af2bcb098615b2dcffbea509dcf08bb3cb0790f4aabfb7039efad9919901f8fce8d78f0182b598add13ba3e894df23c8d88cb90bedc884930ad694d39308dec7e6a703c7b1c6b102f4eda28d02919dddb77c9993994ac986e929b386b314ab99910ad3ca8f04ebe7c102f3f1a70197b3b16fcc8d2599af24e99f16a8e90a92c70683e703b0ed0186000501ae013deb1e89210caf07001a01ae01930100060b8001bd2bd9098609e7f1a9abd10798fde2cad503a2d0b8b99b01fb96d588dd0183c8e9c1c33be6f5e3cd23f0f9eefb0bfafdfaa90ae29f97a908e8ba85a503cbb587e302f893acb70293d384d54b000601b5019dbc8b29e1f58914c29c830adfd1dd05fbd9ef02f796a50198dee37adadd25c3bd24e99f16c28b27000701b501b4d702000601b501b11e89200cbd06001901b5010e8101010000010700810dfd02000cc12bdd098609eb83fb84e5079ba584f2b903a3d6d3d6f701fbe798cde10183f380d9bf3bfa8bfa9123fcbaafd70bfee8e59d0ae5d9869d08eba3e9c903ccc8acdf02f98bf8c30294abb4b95a000601ae01b5cba729efa6fd14c8e5ff0ae38ae105fdcedb02f88ec901998fdf7adadd25cfc124e99f16c9a727000701ae01b5e302000601ae01c51e89200cc106001a01ae01fc01000602df01c72be3098609efdff5cac3079edff8ae8f03a59ffcc3c101fcdffdf5a70184b2a3bdb93c96ed9bf7248ddb90e10c84c985cb0aeaefeccb08efc2bfff03cea5a49902fac0ead50295affc8f4b000601b101d9e2912a83b1eb14d2d4f90ae8a0a70680bdfd02f9c2ff0199d9997adadd25e1c724e99f16d49127000801b101b501000601b101e31e89200cc706001a01b101f501000502df01f302000cc92be5098609f1a99eb78d079ff3c9c28103a5e38a92af01fd889fd7e90184c7af89b73ca0b8a7992493bbb18f0c86bebb850aeccce48508f0f7b29103ceeef6d702fafd90db0295dc94814f000601ae01e5e9df2a8a8ae514d5f9f70ae9fce90681b8b302f9ff910199f1d77adadd25e7c924e99f16d7df27000701ae01b7fb02000501ae013eed1e89200cc907001a01ae01f2010006049001cd2be9098609f4bbf090a107a29aebe9e503a6e9a5b08b01fdd8e39ced0184f1c6a1b33cb3cebddd249efbf1eb0c8aa9a5f90af086d2f908f3e196b503d0829bd302fbf5dce70296b4c3e54b000501b1014bfdf8fb2a97bcd914dcc3f30aedb5ed0683ad9f02faf7b5019aa2d37adadd25f3cd24e99f16defb28000701b101b98702000601b101811e89200ccd06001a01b101ed01000508ae01e702000cd32bef098609f997ead5ff07a5d5dfa5bb03a8b2ce9cd501fed1c8c4b30185b0e985ad3cd0afdfc324b09cd2f50c9089c6a70af59db9a708f7ffeceb03d1df938d02fdaacef90297b98bbb4f000601b101a28fe52aabc7c714e6b2ed0af2cbb306869cc102fcabeb019aec8d7adadd2685d324e99f16e9e527000701b101bad902000601b1019f1e89200cd306001a01b101e601000508a201e502000cd52bf1098609fae193c2c907a6e9b0b9ad03a8f5dbebc301fef9eaa6f50185c5f4d1ab3cd9faeae524b5fcf3a30c91fefbe10af6fab0e108f9b4defd03d2a8e5cb02fde6f4ff0297e5a3ad4f000601ae01ae97b32ab2a0c114e9d7eb0af4a7f5068796f702fce7fd019b84cb7adadd268bd524e99f16edb327000701ae01bb9f02000601ae01a91e89200cd506001a01ae01e40100050896010cdb2bf7098609ffbd8e88a707aaa4a3f58303aabf84d88d01fff2cfcebb01868597b5a53cf6dc8ccb24c79dd4ad0c97df9c8f0afc91978f08fdd3b5b303d485dd8502ff9be7910298e9eb834c000501a8014cd2ae9d2ac6abaf14f3c6e50af9bdbb068a869902fe9cb3019bce857adadd269ddb24e99f16f89d28000701a801bcf102000601a801c71e89200cdb06001a01a801dd01000602fc01e52c81098607b086b9d8bd03ad8ec8e2b30281bbf8bb850186eed1b19b3da6d3c4f524e3fef6930ca1aaa7b10b84e1ecb10984dbf08d03d6f5f9bb0381c9a5af029ac6e2bd45000501d4014d8ed4a32ae7e8911583ffdb0b828c85068eeaa70380c98d019cc8bb7adadd26bbe524e99f178aa30cf5ef0683e703bfcf31000501d4013ff91e891f0ce507001a01d401d1010100000f04020219122c050101300f030401010202120000001204031d540a1203050c020b0c28000a059b010cf92c95098607bbcae59fb103b2add0f6ff0284ceca94990188c1c5a9873e86c2b5c9259dc1b9df0cb4c0bdf50b968396f50992ece5c103dcd6b2a70386a4a1eb029e80d1b146000601a20187a0af2baae1d515a4f1c70b93a9990588e4970385a2c1019ebda774e7eb26f7f924e99f17aeaf0acfa12a000501a201bd01000601a201dd1e891f0cf906001a01a201bb01010000000cff2c9b098603b3f6f9e3c90285c7afbbdf018980e88d813ea3a3d7af25aee29ae90cbaa0dea30b9b99fda309978bbbf703deb3a9e10387d993fd029f85998746000601a501abb7992bbeecc315aee0c10b98bedf069ba1e50386d6f7019f86e17adadd2789ff24e99f17b9990ad4970683e703acdf30000501a50140fb1e891e0cff07001a01a501b5010100000db102000d832c9f098603b4fd9581a5028697f380e30189aaffa4fd3eb6b9edf325baa2dbc50cbe8bc9970b9ed3ec970999f5a09b03dfc6cedd0388d1e089029fddc8eb49000601a501c3c6b52bcc9eb715b5aabd0b9bf7e3058cd9ad0387cf9b019fb7dd7adadd27968324e99f17c0b50ad7bb0683e703ade330000601a5018f1e891e0d8306001a01a501b0010200000daf02000d852ca1098603b5c0a2d0930286c094e3a50189c08af0fb3ec084f99525c082fbf30cc080fed10ba0b0e3d1099baa92ad03e090a19b03898e868f02a089e0dd019e96f9f14ecfce832bd2f7b115b8cfbb0b9dd4a5058dbdcb03888bad019fd09b7adadd279c8524e99f17c4830ad98d0683e703aea501d2bf6ea141991e891e0d850c9f0a830983038101e701a5694d372321150f0b07050301130dae010201a800370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block20 (.nil))
      32 326 0xea502000506019b020100000e95021c05030610023017191a0a0501010202010112050200000e832100050601fd0100050601f70100050601f30100050601ef0100050601e70100050601e50100050601df0100050601d30100051e01bd020204020202021021240b0117010b240210050200000db71900050601b3020100000daf020109003501010801b8010ca32bbf0986159dfbcad8a109d3b896a88f0789fec3c88b039be887b88501f78b9e88830181b6d2e5dd3aeaa5d19323a696caa50be287c3b70acbe786b708d68ab9bb03c3f7d7bd02f283bde9028f94ce8b7ba0d2854a80d995298af0d71497bb9d0ac99f8304e78e8d02f188bb0196a0bd6edfe924f5a324e99f1693950a88db0683e703adc901d2bf6ea13daf1e89210ca30c9f0a830983038101e701a5694d372321150f0b07050301130ea3010101b000070101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1567,1,false⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block21 (.nil))
      32 157 0xea502000506019b020100000e950202070409121808105f17161c0908070118000561010e830200051f01ff02710402012028060b0433140201020e050dfd020300000df71a00050601f50100050601ef0100050601e90100050601e70100050601df0100050601d30100051e01bd020b010102320118582721050c0304070210050200000db71900050601b3020100000db1020109003d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1559,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2299 0x10700810e9f02000caf2bc3098615a4dfa69acd09d6c2cbc6a3078c9fe288ef039cebc3ece101f7da8f8e870181dffbdcd93afd89d8d723b1b982810be5e8abab0acf97f2ab08dec7e6a703c587fbb902f4eda28d028feb96ef5a000501b7014ac986e92997ffcb14ab99910ad3ca8f05f1929d02f3f1a70196d0b96fcc8d2599af24d19716a8e90a92c70683e703b0ed31000501b7013deb1e89210caf07001a01b7019e010200000e8d02000cbd2bd1098615bcebe4bdf709e1bcd0cad90794a3f6e9fd03a0bef098f301f9f2c3a8c50182f2ecb3db3bbfebbab523d9c0bcd30bf395bef10adb9ac3f108e8ba85a503c988ebfb02f893acb702929ef3fd5b000601ae019dbc8b29c6cfd114c29c830adfd1dd05f7e6e702f796a50197fafb7a8ac525c3bd24d19716c28b27000701ae01b4d702000601ae01b11e89210cbd06001a01ae018c01000608e501c12bd5098609e4cd9b958d0796c9d8988103a1c4b3dcaf01fac2d29de901839ce883b73bd2f58d9923e4f9bb8f0bf6fde9850aded2928508eba3e9c903ca9bb0d702f98bf8c30292f6ea814b000601ae01b5cba729d3f8e514c8e5ff0ae38ae105f9dab302f88ec90198abd77a8ac525cfc124d19716c9a727000701ae01b5e302000601ae01c51e89200cc106001901ae010e8702000608e501c72bdb098609e9a68b84db079a82aa9d8703a38cd981c901fbbae8cddf0183dbe1bb813befc3c9af23f68ef8e90bfcdaa8a30ae3e5c7a308efc2bfff03cbf797e102fac0ead50293fadb874b000601dc01d9e29129e7f6c314d2d4f90ae8a0a705fcc7e502f9c2ff0198f4e17a8ac525e1c724d19716d49127000801dc01b501000601dc01e31e89200cc706001a01dc01ff010100000f020403181410242f0c030102020204100000000c0e010101011305300c24090c030c0d102a000b08e101c92bdd098609eaeeb0a9f5079b959af48903a3cfbae3a701fbe2f088b10183f0dfa2ef3bf988b2e123fbebb8870bfecebdad0ae5c1aead08f0f7b29103ccc0ba8f02fafd90db0294a6d6894b000601b101e5e9df29eecb8d14d5f9f70ae9fce905fdc1cb02f9ff9101998d8f7a8ac525e7c924d19716d7df27000701b101b7fb02000501b1013eed1e89200cc907001a01b101fd01000508db01f902000ccd2be1098609edfefaf4a9079dbafca28d03a4d4fea6e301fcb2fefdd501849adaf2cb3c8c9285c52487a4b6c30c82b6e7c10ae8f8fcc108f3e196b503cdd2feeb02fbf5dce70294fecc8d4f000501cb014bfdf8fb29fbf4a114dcc3f30aedb5ed05ffb59702faf7b50199bdeb7a8ac525f3cd24d19716defb28000701cb01b98702000601cb01811e89200ccd06001a01cb01f801000501cb010604030b0d3512011816010b02090201011212000705e6010df102000cd32be7098609f2d7eae3f707a0f3cea79303a69da3cbfd01fdab95adcb0184d9d4aa953ca8e0c1db2498b9f49d0c8893a6df0aee8cb1df08f7ffeceb03cfaee5f502fdaacef9029682bd9350000601b101a28fe52a8ff1ff14e6b2ed0af2cbb30682a2c902fcabeb019a86f57a8ac52685d324d19716e9e527000701b101bad902000601b1019f1e89200cd306001a01b101f0010200000def02000cd52be9098609f4a090899107a286befe9503a6e085addb01fdd39ce89d0184eed292833cb2a5ab8d249e96b3bb0c8a87bbe90aefe898e908f9b4defd03cff888a302fde6f4ff0296aeb89555000601ae01ae97b32a96c6c914e9d7eb0af4a7f506839caf02fce7fd019a9fa37a8ac5268bd524d19716edb327000701ae01bb9f02000601ae01a91e89200cd506001a01ae01ee01000508ab010cdb2bef098609f8f8fff8df07a5bf91839b03a8a8aad2f501fecbb398930185adcbc9cd3ccef3e7a324afabf1950c8fe3fb870af4fbce8708fdd3b5b303d1d3efad02ff9be7910297b2a99b4c000501a8014cd2ae9d2aaac4a714f3c6e50af9bdbb068689e102fe9cb3019ae8ad7a8ac5269ddb24d19716f89d28000701a801bcf102000601a801c71e89200cdb06001a01a801e701010000000ce52bf9098607ab9dc4b6a503aaf693bbcb028093d8bdad018696c0d0f33cfecbf69d24cbfaadab0c99a8e4b90afdc6d1b90984dbf08d03d4c29b930381c9a5af02998e90a54c000501d8014d8ed4a32acbeb991583ffdb0b828c85068aeadf0380c98d019be2937a8ac526bbe524d197178aa30cf5ef0683e703bfcf31000501d8013ff91e891f0ce507001a01d801db01010000130101032a0f0f0f0401011b1305100501010101140000001919040c380201160d09050b08060e2c000a05ac010cf92c8d098607b6daab9cb903b091e58cf70283a4a387e10187e8aadfbf3dddfc9491258597a5d70cacb2b79d0b8edcd89d0992ece5c103da9ef2df0386a4a1eb029cc5deb946000601ab0187a0af2b8eb8fd15a4f1c70b93a9990694acdb0385a2c1019dd5df7a8ac526f7f924d19717aeaf0acfa10683e703ab9930000601ab01dd1e891f0cf906001a01ab01c5010100000dbf02000cff2c93098607ba92fda1bf03b1da8ab29102849cb9b7d70188a7a497893dfacad0a72596ace3b10cb28ef6bb0b93f08dbb09978bbbf703dbfad9e90387d993fd029dc9cfbf4f000601a901abb7992ba2b6db15aee0c10b98bedf06979a8d0386d6f7019e9ee97a8ac52789ff24d19717b9990ad4970683e703acdf30000501a90140fb1e891f0cff07001a01a901be01000901a901bb02000d832c97098603b2dfcdf5cd0284ecc8acfb0188d19fe6e53e8dd4a38b25a1e5e1ed0cb5f7a0cf0b97a7dbcf0999f5a09b03dd8d9ec50388d1e089029ea1c5c343000601a901c3c6b52bafdfef15b5aabd0b9bf7e306998dd90387cf9b019ecfc57a8ac527968324d19717c0b50ad7bb0683e703ade330000601a9018f1e891e0d8306001a01a901ba01020000010700810db902000d852c99098603b3a2afd7ab028594cfe7cd0188e69dced33e97998cbd25a7c2a18b0cb7ebb5d90b9983c2d9099baa92ad03ddd6c0f303898e868f029ecdc0c5019dafcaf94ecfce832bb6b4b915b8cfbb0b9dd4a5069a87bf03888bad019ee7f37a8ac5279c8524d19717c4830ad98d0683e703aea501d2bf6ea141991e891e0d850c970a830983038101e701a5694d372321150f0b07050301130db8010201ac00330101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1559,2,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 171 0xeb50200050601af0100050601a501000506019f01000506018d010005060189020100000e810700051e01ff0212060f0a18200405040201240c0c0904101300055101f90100051f01f30216022301093602072d03110402020e050df1020300000def1a00050601e90100050601dd0100052601c7023f020202031008181813020318090806010b09010101010118050200000dbf2100050601bb020100000db9020109003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1559,1,false⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 231 0xeb50200050601b10100050601a50100052401a10209030005010101072a018906190f080111060212050e9f020300000e8f170005060189020100000e810700052001ff021a0303140430110302010e0b11020505131300074f01fb0100052301f3020d04050119102b020202040201040b092f0212050df11800054d01f10100050601e90100050601dd0100052001c702160617011829070b0d0f020f010b0201010112050200000dc1020100000dbd021401080101010d03082010170118181910050dbb020300000dbb0214190625040619170e0406020c050db902034f003f0101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1553,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2611 0x60103010b0e1305018d010101180c210201011214000716c0010eb702000ca32bb109861585d7adb7af09c8b3abf6a10781f2b9e7e50398918ed28b01f4f0d5caed0180a2d1b3b33aa7828bdd22fde7d3eb0bd4cd9bf90abfd8c8f908d68ab9bb03bff2edd302f283bde9028cdec1e556000601b40180d99528dbf2d91497bb9d0ac99f8305e8c79f02f188bb0194f4d36edfe924f5a324bf911693950a88db2a000513a801c901000601b401af1e89210ca306001a01b401b601000604a601ab2bb909861593b391a7d709ced1b6b4f90786bbdb8d9d039a9b9291d301f690a4bde50180f69fa6bb3acd82cbd52394ceadb30bdc9a8f910ac6c4b49108dbde828303c296e6db02f3f4d681028e8dd79d51000601bb01b0f7cd28f6b7f114a4cf950ad0918b05ecacc702f2f9830195d5db6fa881258dab24bf9116a1cd0a8fa30683e703afe130000601bb01d71e89210cab06001a01bb01ab0100080df2010ea702000caf2bbd0986159aa1839feb09d1e0bbd4a50788e0abdff9039ba093f1b701f6e08bf7a10181a0869fff3ae082ebd123a081da970be080c8dd0ac9faa9dd08dec7e6a703c3a8e39f02f4eda28d028ee5a1f956000501b7014ac986e92983dabd14ab99910ad3ca8f05ee9f9b02f3f1a70196869f6fcc8d2599af24bf9116a8e90a92c70683e703b0ed31000501b7013deb1e89210caf07001a01b701a601000505c4019502000cbd2bcb098615b2a1d284b109dcd58e81ff0790e0c681bb039ef1da80d501f8f7b680b30182b2aec9ad3ba2c3dbc323c7f5b6f50beda792a70ad5f785a708e8ba85a503c7a7d78d02f893acb7029197e7bb55000601ae019dbc8b29b293c714c29c830adfd1dd05f4f0c102f796a50197b08d79ceb325c3bd24bf9116c28b27000701ae01b4d702000601ae01b11e89210cbd06001a01ae019401000608a401c12bcf098609dfe493a1ab07938596d497039ff6dbe0b901f9c79db9ef0182dc95c2f13bb5c3fbbf23d3a8e3d90bf18dcbf30ad9acfaf308eba3e9c903c8b9d3d102f98bf8c30291efb2974b000601ae01b5cba729bfb69314c8e5ff0ae38ae105f6e39502f88ec90197e0d179ceb325cfc124bf9116c9a727000701ae01b5e302000601ae01c51e89200cc106001a01ae018f01000608a401c72bd5098609e4badb90ad0796bc8fd0a103a1be9eb08f01fabef8d08901839aeff9973bd284abb923e4b5e6ef0bf6e7a2a50adebdeba508efc2bfff03ca94ceb702fac0ead50292f2e2a14b000601b101d9e29129d3aa8514d2d4f90ae8a0a705f9cf9302f9c2ff0198a9b779ceb325e1c724bf9116d49127000801b101b501000601b101e31e89200cc706001a01b10187010100000e8502000cc92bd7098609e6829de0830797ceb7f9cf03a280dfa08101fae6ecace70183afe3b5f93bdbc4bbb723ea8fbda10bf8dabf8b0ae098e68b08f0f7b29103caddccd902fafd90db02939ec7cf55000601b101e5e9df29d9fbab14d5f9f70ae9fce905fac8bd02f9ff910198c1d979ceb325e7c924bf9116d7df27000701b101b7fb02000501b1013eed1e89200cc907001a01b10184010200000e8102000ccd2bdb098609e991a2ffaf0799f388ccab03a385e0ffe501fbb6d3e6a30183d9caafbd3beec4dbb323f5c2ea850bfcc0f8d70ae3cedbd708f3e196b503cbefc99d02fbf5dce70293f692ab55000501b1014bfdf8fb29e79df714dcc3f30aedb5ed05fcbb9102faf7b50198f29d79ceb325f3cd24bf9116defb28000701b101b98702000601b101811e89200ccd06001901b1010e8002000506f101f902000cd32be1098609ede7eaeeb1079daa81c8b503a4cda3cfbb01fcaeaefcbd018498a4e5e33c8b858bad2486cfed9b0c829acf890ae8dfcc8908f7ffeceb03cdcac48302fdaacef90294f9c2b54f000601b501a28fe529fb91e914e6b2ed0af2cbb305ffa78f02fcabeb0199bb8379ceb32685d324bf9116e9e527000701b501bad902000601b5019f1e89200cd306001a01b501f80102030007049101f702000cd52be3098609efafadbe87079ebca9f1e303a58fe4bfad01fcd6a2d99b0184ad98a2c53c94c59bab248ca9c3cd0c848debef0aeabac6ef08f9b4defd03ce93c2a502fde6f4ff0295a5a7e34f000601ae01ae97b32a81e38f14e9d7eb0af4a7f50680a0b902fce7fd0199d3a579ceb3268bd524bf9116edb327000701ae01bb9f02000601ae01a91e89200cd506001a01ae01f601000505b6010cdb2be9098609f485f5ad8907a1f3a2eded03a6d7a78f8301fdcdfdefb50184ebf2d8eb3cb185cba5249db6c6e30c89e7c2a10aefcbb7a108fdd3b5b303cfeebd8b02ff9be7910296a8d7ed4c000501ae014cd2ae9d2a95d78114f3c6e50af9bdbb06838cb702fe9cb3019a9c8b79ceb3269ddb24bf9116f89d28000701ae01bcf102000601ae01c71e89200cdb06001a01ae01ef01000505b0010ce52bf3098609fbebc2bbb707a7ceecbcd303a9a3ebbebd01ff95c0bf8b0185d4b488d53ce0c69b9b24b9f6f6dd0c93a7d29f0af8929d9f0984dbf08d03d2dbb4b50381c9a5af029883d2d34c000501af014d8ed4a32ab6edbf1583ffdb0b828c850687eb890380c98d019b95b579ceb326bbe524bf91178aa30cf5ef0683e703bfcf31000501af013ff91e89200ce507001a01af01e3010103000605d8010dcd02000cf92c87098607b385ffda9f03aebcf49db10282a4c5deb70187a5b6e8a93dbfc7bb8724f2f7d6d10ca6a7f29b0b899fe99b0992ece5c103d8b5a3890386a4a1eb029bb9c89f4a000601ab0187a0af2af99abb15a4f1c70b93a9990691a8ad0385a2c1019d888979ceb326f7f924bf9117aeaf0acfa10683e703ab9930000601ab01dd1e891f0cf906001a01ab01cc010200000dc702000cff2c8d098607b6bcf8d6a903b084b6ed8702839ca0f4d10187e4919ecf3ddc87eb81258484d9e70cac81c8cd0b8eb0d9cd09978bbbf703da909def0387d993fd029cbcf8a94f000601a801abb7992b8d8ead15aee0c10b98bedf069494ab0386d6f7019dd0ef79ceb32789ff24bf9117b9990ad4970683e703acdf30000501a80140fb1e891f0cff07001a01a801c601020000000d832c91098607b8e1c9a98503b189b8cceb0283ec88ae8d01888df898933def888afd258fb886cb0cafe882990b91e6cf990999f5a09b03dba29ab30388d1e089029d94c3854c000601a201c3c6b52b9ab0f915b5aabd0b9bf7e3069686ff0387cf9b019e81b379ceb327968324bf9117c0b50ad7bb0683e703ade330000501a201418f1e891f0d8307001a01a201c101010000000d852c93098603b1cbf9bcdd028493fc8aeb0188a2ebd4f53df8c89afb259591dcfd0cb1db9eff0b93c1c9ff099baa92ad03dbeb98d503898e868f029dc0a8b3019ce287df4ecfce832ba1829f15b8cfbb0b9dd4a5069780a903888bad019e99d579ceb3279c8524bf9117c4830ad98d0683e703aea501d2bf6ea13cd51e891e0d850c910a830983038101e701a5694d372321150f0b07050301130dbf010100000da7020b070101180810040c0818030203010401ba00051701a3021201020211070e13060109081a010101030112050da1020500000107008120003d0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1553,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 133 0xebd0200051f01b9021210010b141224080201310e03080e050eb7020300000ead1a00050601a7010005060195010005060191010005060189010005060187020100000e810700050601fb0100050601f70100050601f10100050601e50100050601cd0100050601c70100050601c30100050601c1020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1553,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xeb90217011818290617020707030702170e050eb71500052101ad0100052101a9020b01030306121817311205010d04020610050ea7020300000e971c0005060191010005060189010005060187020100000e810700050601fb0100051901f9020e2125240502173308050df70e00052701f10100050601e50100052101cf020d041f1f100d090201181106010f090110050dcd020300000dc71c00050601c30100050601c10100050601a9020100000da502040b02050119180413170101082107191005021b00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1555,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block22 (.cons rankEight1155Head1283component_01Block19 (.cons rankEight1155Head1283component_01Block16 (.cons rankEight1155Head1283component_01Block13 (.cons rankEight1155Head1283component_01Block10 (.cons rankEight1155Head1283component_01Block7 (.cons rankEight1155Head1283component_01Block6 (.cons rankEight1155Head1283component_01Block25 (.cons rankEight1155Head1283component_01Block24 (.cons rankEight1155Head1283component_01Block23 (.nil)))))))))))
      35 590 0xc9f2bb3098615899a95f29d09ca80a19cd3078388dcd0df0398d5b5def101f599d3b8f70180b88d9de93ab0e38dc72383d588910bd6c782db0ac1b9b9db08d3a0d59703c0bde8c902f18af1dd028d8bbedf7aa890f149e8c9f928e2dafb1490f1a10ac5e5ff05e9c3ed02f0909701958dc96ebbdd24e99f24d197168bf90a85b70683e703acbd0188000601b6019b1e89210c9f06001a01b601b3010100000eaf02000ca32bb7098615908bb9fca909cd90ebe7870785aebdfee30399daf9a2ad01f5e9e2ae9b0180e288edc53ac3ece0ab238f8e86cd0bdaafacef0ac4f187ef08d68ab9bb03c1d0ada502f283bde9028de3b4e37ad08cad4a80d99528f0848f1497bb9d0ac99f8305ebb7b902f188bb0195bea56edfe924f5a324d1971693950a88db0683e703adc90190000601b401af1e89210ca306001a01b401ae01020000000cab2bbf0986159dee8290c109d3b280fbef0789fa80daeb039be680a9a501f78a8098e30181b6808cfd3aea8085f323a68083c50be28081970acbe0a49708dbde828303c3f5b6dd02f3f4d681028f93a0eb019dafcaf94ab0f7cd298ad6b714a4cf950ad0918b05ef9ed102f2f98301969fdd6fa881258dab24d19716a1cd0a8fa30683e703afe101d2bf6ea13dd71e89210cab0c970a830983038101e701a5694d372321150f0b07050301130ea30101b600135e010dcd0200050601cb0100050601c50100050601bf0100051e01bd02022a092509011916020503050404030110050200000db71900050601ab01000506019501000506018f020100000d8b02010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1549,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2270 0xcbd2bc7098615ab9af0b3ad09d9bae1d1c3078eb3d0918f039de8f5f0c101f8a5ad90a7018287b082b93b8efec6f723bc98dde10be9b2f4cb0ad2b4dbcb08e8ba85a503c691c99902f893acb70290bddf8f53000601b7019dbc8b29a4c0eb14c29c830adfd1dd05f2f6fd02f796a50196fe9979a6a725c3bd24b38d16c28b270008129a01d701000601b701b11e89210cbd06001a01b70199010100000e9502000cc12bcb098615b286c0f4f109dcc8e3a9bf0790d7c0a6fb039eedcbe39501f8f4faa1f30182b18997ed3ba1f8c58323c7c8a9b50bed988de70ad5e9c0e708eba3e9c903c7a395cd02f98bf8c30291958cfb5b000601b101b5cba729b1df8714c8e5ff0ae38ae105f4e98102f88ec90197aecd79a6a725cfc124b38d16c9a727000701b101b5e302000601b101c51e89210cc106001a01b1019401000501b1018d02000cc72bd1098609e19de5edb907948da8c7dd03a0b4cccf9301f9ecadfca50182efcef7fb3bbeafc29523d8cfdaf30bf2eff3d10adaf8d8d108efc2bfff03c8fdc89b02fac0ead502929891dd4f000601b101d9e29129c5ccb114d2d4f90ae8a0a705f7d48702f9c2ff0197f79b79a6a725e1c724b38d16d49127000801b101b501000601b101e31e89200cc706001a01b1018c010200000e8b02000cc92bd3098609e2e4e6d9b707959fa0d2d303a0f6f7c8bd01fa9494c58b018384bbc2d53bc7ecc19b23dea7c0dd0bf4e2c09f0adcd38b9f08f0f7b29103c9c6aeb502fafd90db0292c3e8d355000601ae01e5e9df29cc9bbf14d5f9f70ae9fce905f8cd8902f9ff9101988fb579a6a725e7c924b38d16d7df27000701ae01b7fb02000501ae013eed1e89200cc907001a01ae018a01000607c601cd2bd7098609e5f2e8b1b30797c390e8bf03a1fbcdbb9101fae3e1d6d70183ae94d8893bdae6bfa723e9d78cb10bf8c7d9bb0ae087f0bb08f3e196b503cad7fae902fbf5dce702939b96bf4b000501d8014bfdf8fb29d9b9db14dcc3f30aedb5ed05fabf8d02faf7b50198bfe979a6a725f3cd24b38d16defb28000701d801b98702000601d801811e89200ccd06001901d8010e850101000004020d10060e180f0e000501d201310d0404020101140000000f051940091d1f120814000b01de01d32bdd098609eac7eaf5ad079af8f989a103a3c2cea78f01fbdb95b1890183ecdab8973bf79dbcb923fadebdef0bfe9fbfa50ae59788a508f7ffeceb03ccb2adb702fdaacef902949e9ba14b000601de01a28fe529eda78514e6b2ed0af2cbb305fdaa9302fcabeb019988b779a6a72685d324b38d16e9e527000701de01bad902000601de019f1e89200cd306001a01de01fd01010000100102020201012b062907180e05050c0b02120000000305180a0e091e060230110302020101102c000a0ae8010cd52bdf098609ec8eebe1ab079c8af1949703a484f9a0b901fc82fbf9ef018481c782f13c80dabbbf2480b6a3d90c80928bf30ae6f1baf308f9b4defd03ccfb93d102fde6f4ff0294c9f2974c000601b101ae97b329f3f69314e9d7eb0af4a7f505fea39502fce7fd0199a0d179a6a7268bd524b38d16edb327000701b101bb9f02000601b101a91e89200cd506001a01b101fb01000505b201f502000cdb2be5098609f0e3eea5a5079fc0d9b4f903a5cbfa8cb701fcfaafd4a10184c08ce2ff3c9d91b8d12491bdd5970c85e9f1dd0aec80d2dd08fdd3b5b303ced5c69f02ff9be7910295ccf6f94f000501b1014cd2ae9d2a87e3bd14f3c6e50af9bdbb06818e9b02fe9cb30199e99f79a6a7269ddb24b38d16f89d28000701b101bcf102000601b101c71e89200cdb06001a01b101f4010200000de902000ce52bef098609f8c6f2c19b07a59ab1ebc703a897d0eb8901fec1b0c09f0185a8abd8c13cccc2b3ef24adf4d2a90c8fa6f0e30af4c4cfe30984dbf08d03d1c1c5a10381c9a5af0297a7a9c755000501a8014d8ed4a32aa8ef831583ffdb0b828c850685eba50380c98d019ae2a179a6a726bbe524b38d178aa328000706bb01bfcf02000501a8013ff91e89200ce507001a01a801e801000505aa010cf92c83098607b0cde2d8e303adaefea8ad0281cfb2989b0186f8e9c3c53daba4aaab24e6e2cccd0ca2a0eeef0b85ccc9ef0992ece5c103d799c3a50386a4a1eb029adc8ee346000601a80187a0af2aeb868f15a4f1c70b93a999068fa5b90385a2c1019cd4a579a6a726f7f924b38d17aeaf0acfa10683e703ab9930000601a801dd1e891f0cf906001a01a801d101010000000cff2c89098607b483caf9c503aef5ff94ab0282c6e5f2cd0187b7afa3d33dc7dba7bd24f7e9fe8b0ca7f8d4d90b8adbe1d909978bbbf703d8f3f5f30387d993fd029bdf93c54c000601ab01abb7992afef3b915aee0c10b98bedf069290bf0386d6f7019d9cf379a6a72789ff24b38d17b9990ad4970683e703acdf30000501ab0140fb1e891f0cff07001a01ab01cb01000503eb01c702000d832c8d098607b6a7bb8fb103affad586ff028396b384990187e188b9873ddad5a5c9258399c9df0cabddedf50b8e90c6f50999f5a09b03da85c2a70388d1e089029cb6c1b149000601af01c3c6b52b8c91d515b5aabd0b9bf7e3069482c30387cf9b019dcda779a6a727968324b38d17c0b50ad7bb0683e703ade330000501af01418f1e891f0d8307001a01af01c601020000010700810dc502000d852c8f098607b7b9b39aa703b0bd8080a90283be99ccff0187f5f583e13de492a4cf2588f1afc90cadd0bac30b8feaf9c3099baa92ad03dacea8c103898e868f029ce298a75300050191014ecfce832b92e0e315b8cfbb0b9dd4a50694fbc503888bad019de5c179a6a7279c8524b38d17c4830ad98d0683e703aea53100090191011f0d8503001a019101c401020000000d9d2ca709860189f08c84993ed5ee999725cd8ef5c10cc4afd1eb0ba4a7d8eb08c6c4d1f503e1b7f2f902a0eeabaf019caeb0a34fe0a9ab2be2968b15e08ba30bb2aabd06a0a7dd038ddd8501a087f979a6a727e49d24b38d17efab0cf5ef0683e703b4bd01d2bf6ea13cc11e891b0d9d0c8d0a830983038101e701a5694d372321150f0b07050301130dab010100000da70208050a01081b15081a01020407010e050201aa00370101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1549,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 148 0xebd0200050601b30100050601ad01000506019b01000506019501000506018f01000506018b020100000e870700053401ff021007034815030e020811070c01090102101300051601fd020e0e0a18181817010305040a01020e050200000df51700050601e90100050601d30100050601cd0100050601c90100050601c50100050601ad020100000da902010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1549,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 169 0xebf0200050601b30100050601af01000506019b01000506019701000506018f01000506018d020100000e870700053601ff02161b2e1304031e09020907030c010e1100051a01fd0219071806021029060118180901070103030112050200000df71b00050601eb0100050601d30100050601cd0100050601c90100051f01c702070b0718450210191401040601010e050dc5020300000dad020100000da902012200430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1549,1,false⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block30 (.cons rankEight1155Head1283component_01Block31 (.cons rankEight1155Head1283component_01Block32 (.nil))))
      16 1063 0xed9020901030201011737120d510101182f30010112050ed702031b00091e01c50100101e010ed70200050601cf0202000602fd010101000e08ce01010700810ed702000c912b9b098614dffafae2c109b7a0cf89ef06f5a8fea0eb0392b5c583a501f1b9dccee37ebcdb96fd39bec0dbf322bf8d9dc50bbfd9df970aacf0829708c9aeb69903b9d080dd02ede4e7b30288fce6eb78b8dda5499494d72892f4b713f9eeaf0ab9deb105de90d102eceb990192e9dd6dbdb324bf9124b38d15f2d709f9f90683e703a8d3018e000601b201d51e89210c9106001a01b201d6010006049e01972ba1098614ea9cb3c4e709bbf5d1cde906f8dee6c1cd0393fcc5efa301f2b190a9957efba0f78b39daf7d98522d094cf830bc5b1c5810ab1ff9a8108cdcd8ccf03bbaab3ab02ef99d9c50289ffebcd78f4a5a349b8abc128a6e1e11483dda90abef3f705e0fbd702ee9fcf0193b2ab6df3c524d19724b38d15fdc109feef0683e703aaa50185000501b6013cf31e89210c9707001a01b601cd01000504a001c302000c9f2ba9098614f7f3d4c7ef09c291d4fde106fda6c6eda5039685f1d4cb01f3d0aaccad7fced3a1f33a80ebd59d22e6f3e6ab0bccfbf7b90ab8e8e4b908d3a0d59703bdcdcc9302f18af1dd028baec7a554000501b60149e8c9f928c19e991490f1a10ac5e5ff05e4dfdf02f09097019493936ebbdd24e99f24b38d168bf90a85b70683e703acbd31000601b6019b1e89210c9f06001a01b601c2010200000ebd02000ca32bad098614fedfa589b309c59fd6d5dd06ffcab7839103978ac7c79f01f49ff7ddf97ff8acb7a73a93e5d3a922f2a3b1ff0bd0e190d50abc9dc9d508d68ab9bb03bedf98c702f283bde9028c85f5915a000601b40180d99528cebcb51497bb9d0ac99f8305e6d1e302f188bb0194c3c76edfe924f5a324b38d1693950a88db0683e703adc930000601b401af1e89210ca306001a01b401bc01000502eb010cab2bb50986158cb6c68cbb09cbbbda85d507849297aee9039993f3acc701f5bf9281910180cbdee28f3ab9d9cfc1238982c9a70bd8abc38d0ac387948d08dbde828303c182b1af02f3f4d681028db4d0e952000601b701b0f7cd28e8f8ed14a4cf950ad0918b05eab5eb02f2f9830195a4af6fa881258dab24b38d16a1cd0a8fa30683e703afe130000601b701d71e89210cab06001a01b701b1010100000ead02000caf2bb909861593a296cdff09cec9dbddd10786b687c4d5039a98c99f9b01f68edf92dd0180f5b7f7c33accd3cdcd2394b294fb0bdc90dca90ac6bbf9a908dec7e6a703c293fde302f4eda28d028e8bfed5019caeb0a34ac986e928f6978914ab99910ad3ca8f05eca7ef02f3f1a70195d4e36fcc8d2599af24b38d16a8e90a92c70683e703b0ed01d2bf6ea13deb1e89210caf0c8d0a830983038101e701a5694d372321150f0b07050301130eac010201ba001d0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1543,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2669 0xebb02000cab2baf09861581fbd5a3d109c6db8fbedf0780d3f1e19b0397c98594f501f4c5b6a69301808bfdfbcd3a9cdc95a322f7d0f3950bd2c5d1870abdeba48708dbde828303bfa3e1ad02f3f4d681028caf879b56000601b701b0f7cd28d4daa714a4cf950ad0918b05e7c3e102f2f9830194daad6fa881258dab24a18716a1cd0a8fa30683e703afe130000601b701d71e89210cab06001a01b701ba010200000eb502000caf2bb309861588e3f3d39d09c9e7cbebd30782f6d19bdf0398cd99a3f101f594dbfbf70180b5c2bae93aafcce0c72382faed910bd6a8f9db0ac19eb0db08dec7e6a703c0b4e5c902f4eda28d028d8689df5b000501b4014ac986e928e1f1fb14ab99910ad3ca8f05e9b4ed02f3f1a701958ac96fcc8d2599af24a18716a8e90a92c70683e703b0ed31000501b4013deb1e89210caf07001a01b401b401000602eb01bd2bc1098615a0d0ddf9e709d4d39f88e9078af09fa8cd039c9bdfd8a301f7aa9fe8950181c6f2988b3af1d6e88523aacdd8830be3c4c8810acd919d8108e8ba85a503c4b0b4ab02f893acb7028fb6d2cd51000601b7019dbc8b299084e114c29c830adfd1dd05f080d702f796a50196b3ab78ea9525c3bd24a18716c28b270008128401d701000601b701b11e89210cbd06001a01b701a101000505c8019d02000cc12bc5098615a7b8fca9b309d7dfdbb5dd078d92fee391039d9ff3e79f01f7f9c5bdf90181f0b6d7a73b84c7b3a923b5f7d1ff0be7a7f0d50ad0c4a9d508eba3e9c903c5c1b8c702f98bf8c302908dd59155000601ae01b5cba7299d9cb514c8e5ff0ae38ae105f1f1e302f88ec90196e3c778ea9525cfc124a18716c9a727000811e101e301000601ae01c51e89210cc106001a01ae019c01000602e301c72bcb098609dcb2b5f98b0790c78dfaf7039ee691fdd901f8f0bdfecf0182aeddb6913ba0f0a49f23c6f6c8f90becfcedd30ad5d0fcd308efc2bfff03c79afef102fac0ead502919098f74b000601b501d9e29129b0fff314d2d4f90ae8a0a705f4dbb502f9c2ff0197abf178ea9525e1c724a18716d49127000801b501b501000601b501e31e89200cc706001a01b5019501000805c2010e9302000cc92bcd098609ddf8d48fc50791d8bdd899039fa89c859701f99890e9c10182c3bfd5df3baaa8c9f123cccbc5f70beeeec1fd0ad7aac2fd08f0f7b29103c7e3c0ff02fafd90db0291bbda9950000601ae01e5e9df29b7cbdd14d5f9f70ae9fce905f5d3fb02f9ff910197c3ff78ea9525e7c924a18716d7df27000701ae01b7fb02000501ae013eed1e89200cc907001a01ae019201000602df01cd2bd1098609e18590bcb90793fb9d92dd03a0acb0949301f9e7b6bfa50182ed8494fb3bbd99959523d7f5bff30bf2d1ead10adaddcfd108f3e196b503c8f4c59b02fbf5dce7029292dcdd4b000501b1014bfdf8fb29c4e3b114dcc3f30aedb5ed05f7c58702faf7b50197f49b78ea9525f3cd24a18716defb28000701b101b98702000601b101811e89200ccd06001a01b1018d010100000e8702000cd32bd7098609e5d7eaffe70797afacaac303a1f2ceaacd01fadeaefffb0183abaaf3e53bd9c2868b23e8f4b6ed0bf8a6e7cf0adfeaa2cf08f7ffeceb03cace8bc502fdaacef9029395a0c355000601ae01a28fe529d8c6ef14e6b2ed0af2cbb305faaed902fcabeb0198bcc578ea952685d324a18716e9e527000701ae01bad902000601ae019f1e89200cd306001a01ae018601020000000cd52bd9098609e79e8996a10798c0dc87e503a2b4d8b28b01fb8681eaed0183c08d93b33be2faabdd23eec9b3eb0bfa98bbf90ae1c3e8f908f9b4defd03cb96cdd302fde6f4ff0293c0e1e552000601b501ae97b329df92d914e9d7eb0af4a7f505fba79f02fce7fd0198d4d378ea95268bd524a18716edb327000701b501bb9f02000601b501a91e89200cd506001901b5010e8302000904ba01fd02000cdb2bdf098609ebf0e3d9cf079bf4eb9fcb03a3faf6c8c501fbfcfaabc30183feb3f29d3bffa39cd323ffc8aae50bffedb8f70ae6d0bbf708fdd3b5b303ccf093fd02ff9be7910294c3a5cb4f000501b5014cd2ae9d29f2f69714f3c6e50af9bdbb05fe90f102fe9cb301999cfd78ea95269ddb24a18716f89d28000701b501bcf102000601b501c71e89200cdb06001a01b501fc01000905df01f102000ce52be9098609f3cffac9f107a1cbd9f1f503a6c5a8edfb01fdc398c1fd0184e69f90a33caebcd8ed249bf19bdb0c89a5dec90aef909bc90984dbf08d03cfdadec30381c9a5af02969cebf54f000501d0014d8ed4a32a93f1a91583ffdb0b828c850682ebcf0380c98d019a95c378ea9526bbe524a187178aa328000706f301bfcf02000501d0013ff91e89200ce507001a01d001f001020000040110024d0411082a0104020c000000020301021a09010e1877014701010e24000a07ec010cf92bfd098607acf9b796c903abda8db8e70280cfd4eef10186b5f5ccaf3d8cefd1a124d4c2fdc70c9c96a9ed0b808fdaed0992ece5c103d5aff3cf0386a4a1eb0299cff8c946000601af0187a0af2ad5e7cd15a4f1c70b93a999068ca18b0385a2c1019c86cf78ea9526f7f924a18717aeaf0acfa10683e703ab9930000601af01dd1e891f0cf906001a01af01d9010103000702da01d302000cff2c83098607b0adc6aeaf03ada0abcfa10281c6cdafc70186f49cab993da998c29724e5c1f4c10ca1eba6eb0b859cadeb09978bbbf703d789b9f90387d993fd029ad2bcaf49000601ab01abb7992ae9cb8b15aee0c10b98bedf068f8add0386d6f7019ccef978ea952789ff24a18717b9990ad4970683e703acdf30000501ab0140fb1e891f0cff07001a01ab01d201000502da01cf02000d832c87098607b2d0a5e8f303aea4bfde9d028295f385ab01879de0eab53dbc898dbb24f0ebeebd0ca5cecfbf0b88cfbabf0999f5a09b03d89abe950388d1e089029ba9bef349000601af01c3c6b52af6e2df15b5aabd0b9bf7e30690fbe90387cf9b019cff9578ea9527968324a18717c0b50ad7bb0683e703ade330000b01af018301001a01af01ce01000803dd010dcd02000d852c89098607b3e1d5c69503aee6c9e5db0282bdc5f09d0187b2c38a833dc5c1b38d24f6c0ebbb0ca7c0a3e90b8aa980e9099baa92ad03d8e380a303898e868f029bd580954a0005019a014ecfce832afdaec915b8cfbb0b9dd4a50691f4af03888bad019d97a378ea95279c8524a18717c4830ad98d0683e703aea5310009019a011f0d8503001a019a01cc010005019a01b302000d9d2ca10986028699a7f2f50189abde85ab3eb6e4f6e525babcc7a30cbe9497e10b9edbcce1290006019401dfc999cb029fdf8fad090006019401e0a9ab2bccbcc115e08ba30bb2aabd069d9af7038ddd85019fb8cb78ea9527e49d24a18717efab270007019401b4bd0200090194011c0d9d03001a019401b2010200000daf02000da12ca509860189d5a2c4c73ec9d5c28925c5e6c19f0cc1f7c0b50ba28ed9b508c2a5fbbf03e0da9de702a0b691f1019be0ed894ff8b8c72bd9d49515e6d59f0bb5e3c1069f8c83038ed5a9019fe8e778ea9527f0a124a18717f6c70cf5ef0683e703b5c101d2bf6ea13ca31e891b0da10c870a830983038101e701a5694d372321150f0b07050301130dae0102000001070081019d003d0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1543,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 200 0xec70202133804170118080702040309100e050200000ebb1800050601b70100050601a301000506019f01000506019701000506019301000506018f010005060187020100000e850700050601fd0100050601f10100053b01db02010204030414280816012d010212070110050200000dd5021a01010c03091829040201230a140302010212050dd3020300000dcf3600050601cd0100050601b50100050601b1020100000daf02080e0119090f1814042b02030e010206010112050dad02032000430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1543,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 284 0xec70213020308281107110601390a0f000501010112050200000ebd0800050601b70100050601a301000506019f0100050601970100051f019502060b0402301516040119071118010e050e93020300000e8f1a0005060189020100000e850700056d01ff02120d050c20180c070202011818190e050dfd1400051b01f3020d0b18180414070e0101170a0f01180110050df11600053301db021305232820180902040603010c050200000dd5020e0402020306124001030101010113051503170214050dd32e00052101d10100052101cf021903480f01010202020117010b04210110050dcd020300000db51c00050601b1020100000daf02040101041e01170118483024010b08050307010114050dad02032200430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block34 (.cons rankEight1155Head1283component_01Block35 (.cons rankEight1155Head1283component_01Block36 (.nil))))
      17 1002 0xd4e01d902110207111607022f0118290501020e050ed702031600053b01312a171f07090104020315020c0d001a4301e70100050601e10100050601d7020100000ecd020601010219020a0d195e13041b0919020504020214050ecb020322000d01010804b601e502000c8d2b91098614ceedf1bed709afbdcaedf906efcfa5ea9d038fe9eea4d301eff2dbe2e57dd4bca1bb398f8fe0d522a2d6a0b30bb69ce0910aa4ac859108c6c4d1f503b6e481db02ecec9ba70287a2b49d77d5bad348fc85bb27f1e8f113f3a4b30ab6a5ad05d9b3c702ebf2f50191f0db6d99a724b38d24a18715ebbb09f6d50683e703a7c70189000601b201c11e89210c8d06001a01b201e401020000000c912b95098614d5d68feea309b2ca879aed06f1f285a4e10390ee82b3cf01f0c281b8c97dfe80e0d739a280abf922ae809aaf0bba8088e50aa7df91e508c9aeb69903b7f585f702ede4e7b30287f9b6e177fd81cf499494d727ff80c513f9eeaf0ab9deb105dba4d302eceb990192a0f76dbdb324bf9124a18715f2d709f9f90683e703a8d3018c000601b901d51e89210c9106001a01b901df01010000010700810ed702000c972b9b098614dff2bdb5d509b79ce1de9b06f5a694bcc70392b4a0ca8901f1b8f9f99f7ebca7bfc139bea99cef22beff91a90bbfd585e30aacebe4e308cdcd8ccf03b9cecca102ef99d9c50288fbfac778b8ac8949b8abc12892e4831483dda90abef3f705de8ea502ee9fcf0192e9a16df3c524d19724a18715fdc109feef0683e703aaa50193000501cc013cf31e89210c9707001a01cc01d6010200001c010e0a08106014013d020903010e14000701e2010ecb02000c9f2ba3098614edc2fa94ed09bdb5dab88306f9ebd3b1cf0394bcc8e88101f2d7c5a4e77f8fb0bdf939e48ab3b722d5d385a10bc79bd78b0ab3d1fe8b08d3a0d59703bbf0d4d902f18af1dd028aa9ffcf55000501e10149e8c9f928ad93ab1490f1a10ac5e5ff05e1f0bd02f090970193c9d96ebbdd24e99f24a187168bf90a85b70683e703acbd31000601e1019b1e89210c9f06001a01e101ca010200000104052f01175f100e142c050c000000180219031302091b040302010101300c02050501142a000a01ba010ca32ba7098614f4ab98c4b909c0c296e4f706fc8eb2ec930395c0dcf6fd01f3a6eafacb7fb8f4fd9539f6fafedb22e0fcff9d0bcafeffdf0ab7858adf08d68ab9bb03bd81d8f502f283bde9028b818293019be0ed894a80d99528baaaff1497bb9d0ac99f8305e3e1c902f188bb0193f9f56edfe924f5a324a1871693950a88db0683e703adc901d2bf6ea13daf1e89210ca30c870a830983038101e701a5694d372321150f0b07050301130ec5010101b000190101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1531,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2653 0xec702000caf2ba7098614f3e7adddd909c0a3ac87d706fbf7e4c9f30395b6b9ad9d01f3a0d5ceab7fb5d7c1b539f5bf86bb22e08c9dbd0bcad9b4bf0ab6e39fbf08dec7e6a703bcf6b59502f4eda28d028afa9ff355000501b4014ac986e928b9a7df14ab99910ad3ca8f05e3cee902f3f1a70193f6956fcc8d2599af23fcfb16a8e90a92c70683e703b0ed31000501b4013deb1e89210caf07001a01b401c60100060cd301bd2bb50986158bbcb986db09cb8499f7b50783e9bdd7c9039981b3a7e701f5b48597f10180c5f6c3af3ab787aaa12387b7ccc70bd7e7eeed0ac2ca9fed08e8ba85a503c0ee8acf02f893acb7028da8b9c951000601b4019dbc8b28e78ccd14c29c830adfd1dd05ea948b02f796a501959dcf77f1f125c3bd23fcfb16c28b27000811e301d701000601b401b11e89210cbd06001a01b401b301000602ec01c12bb9098615929df392b709ce8dcbce99078689fbdbbd039a84c3efb301f682dbf6850180ef91d69b3ac9e58ff52392d6a3930bdbc7b6b10ac5f9fbb108eba3e9c903c1fdfebb02f98bf8c3028dfee5bd51000601b801b5cba728f4979114c8e5ff0ae38ae105ec83a702f88ec90195cdbb77f1f125cfc123fcfb16c9a727000811c601e301000601b801c51e89210cc106001a01b801ad01010300070cbe010cc72bbf0986159cb08aa48109d2dbd690af0789bad8e1ab039bc99cdae501f6f8de83a30181acfab2bd3ae5f1e8b323a3c4a5850be196e1d70acb81c4d708efc2bfff03c3d5ec9d02fac0ead5028f80a7ab52000601b401d9e2912987e6f714d2d4f90ae8a0a705eeea9102f9c2ff0196959d77f1f125e1c723fcfb16d49127000801b401b501000601b401e31e89210cc706001a01b401a50100050cb2010cc92bc10986159fe0e7a9ef09d4a0aefbe1078acaf7e3a5039c8ae4fecb01f7a089b2ad0181c1c7fbf33aefa0db9d23a993d0ab0be386c5b90accd9b2b908f0f7b29103c49de69302fafd90db028fabbda552000601bb01e5e9df298eac9914d5f9f70ae9fce905efe1df02f9ff910196ad9377f1f125e7c923fcfb16d7df27000701bb01b7fb02000501bb013eed1e89210cc907001a01bb01a3010103000609d2010e9f02000ccd2bc5098615a6c2a1b5cb09d7a9e0d2c5078cebb5e799039d8df5c69701f7eee090c10181eae38edf3b81fec0f123b4b2a6f70be6e68cfd0ad0898dfd08f3e196b503c5add9ff02fbf5dce7029081e99956000501b1014bfdf8fb299bb6dd14dcc3f30aedb5ed05f1d0fb02faf7b50196dcff77f1f125f3cd23fcfb16defb28000701b101b98702000601b101811e89210ccd06001a01b1019e01000501b1019702000cd32bcb098609dbf7eb94db07909c92ed87039ed2ceb1c901f8e4e29ddf0182a8cbeb813b9e8b99af23c5a0a8e90becb5b8a30ad590d7a308f7ffeceb03c785c7e102fdaacef9029183ab874f000601b101a28fe529af86c314e6b2ed0af2cbb305f4b7e502fcabeb0197a4e177f1f12685d323fcfb16e9e527000701b101bad902000601b1019f1e89200cd306001a01b1019601000501b1019502000cd52bcd098609ddbcc4808d0791acb1ef81039f9496d5af01f98c8dcce90182bd99b4b73ba7ba8c9923caefd48f0beea59c850ad6e8c58508f9b4defd03c7cdc1d702fde6f4ff0291aec1814f000601b101ae97b329b5cbe514e9d7eb0af4a7f505f5afb302fce7fd0197bcd777f1f1268bd523fcfb16edb327000701b101bb9f02000601b101a91e89200cd506001a01b1019401000501b1018d02000cdb2bd3098609e28acec2a30794dd8ef4ef03a0d8efc0e101fa828fda870182fb8290d93bc3c6e4d723dbddd6810bf3f4c7ab0adbf08eab08fdd3b5b303c9a5afb902ff9be7910292b082ef4f000501b1014cd2ae9d29c99bcb14f3c6e50af9bdbb05f8969d02fe9cb3019884b977f1f1269ddb23fcfb16f89d28000701b101bcf102000601b101c71e89200cdb06001a01b1018c010200000e8102000ce52bdd098609e9e28adb9d079aaea9fed103a3a0d8f3df01fbc6e8c5b90183e285ffe73bf2b1a2e923f7eaaebf0bfda3ba950ae4a7b3950984dbf08d03cc8d91870381c9a5af029487f0d155000501a8014d8ed4a329e9f5f51583ffdb0b828c8505fceca30380c98d0198fc8777f1f126bbe523fcfb178aa328000706c401bfcf02000501a8013ff91e89200ce507001901a8010e8001020000000cf92bf1098607a5d0e0929503a8b0abd9db01fed09a9c9d0185b08dde833cd0869f8d24b083dfbb0c90819fe90af595fce90992ece5c103d1dcd4a30386a4a1eb0297b7cc954d000601ab0187a0af2aabaac915a4f1c70b93a999068698af0385a2c1019aeba377f1f126f7f923fcfb17aeaf0acfa10683e703ab9930000601ab01dd1e891f0cf906001a01ab01e9010100000de302000cff2bf7098607a981bd988303a9f584c58d01ffc69ca9bb0185edf6baa53cec92f7cb24c0f1e1ad0c95d0cb8f0afa9dc68f09978bbbf703d3b4c2850387d993fd0298b98e834f000601ac01abb7992abefaaf15aee0c10b98bedf0688ff990386d6f7019bb38577f1f12789ff23fcfb17b9990ad4970683e703acdf30000501ac0140fb1e891f0cff07001a01ac01e20102000001070081000d832bfb098607aba1fb9bf703aaf8958cd9028094f387cf01869791cd913cfef0dd9f24cc90b7f90c99b092d30afdcda1d30999f5a09b03d4c4b5f10388d1e08902998fb9f750000601a801c3c6b52acc84f315b5aabd0b9bf7e3068aeeb50387cf9b019be2f177f1f127968323fcfb17c0b50ad7bb0683e703ade330000b01a8018301001a01a801dd01000601a801852bfd098607acb29a9df103abb9ddb0bf0280bc9eb6d90186abdf96c73d889fd08924d1dfe39f0c9b9ff6b50affa58fb5099baa92ad03d58cafe703898e868f0299bacff1450005019d014ecfce832ad2ca9515b8cfbb0b9dd4a5068be68303888bad019bfae777f1f1279c8523fcfb17c4830ad98d0683e703aea5310009019d011f0d8503001a019d01db010006019d019d2c95098603b1ccc0de87028494a6ebd10188a38287cf3df8d2b281259597eae70cb1dda3cd0b93c3b4cd2b0006019701dbebe6ef029dc0d7a9090006019701e0a9ab2ba189ad15e08ba30bb2aabd069781ab038ddd85019e99ef77f1f127e49d23fcfb17efab270007019701b4bd0200090197011d0d9d03001a019701c101000502dc010da12c9909860284e2fdc9e50188cc9d9abb3e8bb097d525a0b6c1b30cb5bceb910b96f3909126000601c501dcfbdadb029e97839d09000501c5014ff8b8c72bae93f115e6d59f0bb5e3c10698f0c7038ed5a9019ec9db77f1f127f0a123fcfb17f6c728000701c501b5c102000b01c501a101001a01c501bd010100002001030f09182a02010f0c0b0a030316100000001b020117014607130612021003020101102a000a019e010da32c9b098602858aa8f8ef0188e0eae3f13e94df8abf25a685ecd90cb7accef30b98cafdf308b9e8ced303ddc3d4d1029ec29997019ac5e6d55084c0952bb4d99315e9fa9d0bb7c0830699e895038f91bb019ee1d177f1f127f6a323fcfb17fa950cf5ef0683e703b68301d2bf6ea13be71e891c0da30bfb0a830983038101e701a5694d372321150f0b07050301130dbb01010194003d0101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1531,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 173 0xed902060d0c043d050101180b0d0903080101010212050ed7020300000ecd021f121501020a040a11070c2405140e050200000ec73500050601b50100050601af0100050601a70100050601a501000506019f01000506019901000506019501000506018f020100000e810700050601eb0100050601e30100050601df0100050601dd0100050601c30100050601bf020100000dbd02010c0d0c0c144203070d0b010c05021700430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1531,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xed9022d23181530020607040106020c050ed71300055301cd02100907220d0106110e0407181808010c03130006018f010ec90200050601b50100050601af0100050601a70100050601a50100052101a102360f030a0520011715020101182d030110050e9f020300000e991c000506019701000506018f020100000e830700050601eb0100050601e50100050601df0100050601dd0100050601c30100050601bf020100000dbd020b0402040e0d2010100601112904040304011205021d00430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block38 (.cons rankEight1155Head1283component_01Block39 (.nil)))
      20 1250 0xf830200050601f90100050601f30202000604bc010100000edf020600190ac9010f8102000c872aff098614b098e8e8c109a1c5bba3ef06e5b2f8a2eb038b9793e1a501ed8df2a0e37c99c884fd38ba958df321efd9bbc50ba59de9970a95868c9708c2a5fbbf03b1d7aedd02ebb7a99502849ae8eb76a3bba548d7eed127b6beb713e9b5b90ab18fe705d0f6d102eabebf019097dd6ce39524a18723fcfb15e0d109f1df0683e703a5f5018a000601b201a31e89210c8706001901b2010f8001020000000c8d2b85098614baaafffa8b09a693c5e68506e8e3d5a8d9038cdbecccd701ee83f4ae817cd7b0e19f38d6a1e6b12280c7bdb70baaed94bd0a9a8dd5bd08c6c4d1f503b3af9cbf02ecec9ba702859caad976deaad748fc85bb27ca8e9d13f3a4b30ab6a5ad05d3ddbb02ebf2f50190dfbf6d99a724b38d23fcfb15ebbb09f6d50683e703a7c7018d000601b301c11e89210c8d06001a01b301f701000507cc010c912b89098614c18cba85e709a99cf7bce906eb8493accd038ddefd94a301eed2cb8c957d80cbf48b38e8ffcc85228be694830baeccdc810a9dbdb18108c9aeb69903b4bf90ab02ede4e7b30285f2d6cd51000601b6019494d727d798e113f9eeaf0ab9deb105d5ccd702eceb9901918fab6dbdb324bf9123fcfb15f2d709f9f90683e703a8d330000601b601d51e89210c9106001a01b601f1010100000ee902000c972b8f098614cb9ed197b109adeb81feff06eeb4f0b2bb038fa3d5ffd501efc8cd99b37dbeb4d0ad39858ca4c3229cd495f50bb49c87a70aa2c4faa708cdcd8ccf03b696fe8d02ef99d9c50286f498bb5a000601b601b8abc127eae8c71483dda90abef3f705d8b3c102ee9fcf0191d78d6df3c524d19723fcfb15fdc109feef0683e703aaa530000501b6013cf31e89210c9707001a01b601e8010200000edd02000c9f2b97098614d8e1c5aee909b3fde5acc706f2f5ecbaa30391a9f78eed01f0e5fad5db7e90eaf68539aac7efeb22b391c38d0bbbdb96af0aa9a4b1af08d3a0d59703b8b6e5e502f18af1dd0288a0f0a35a000501ce0149e8c9f92884fdcf1490f1a10ac5e5ff05dc91f902f090970192b6e56ebbdd24e99f23fcfb168bf90a85b70683e703acbd31000601ce019b1e89210c9f06001a01ce01dc010200000a01030131090c035e0c0d0d1f110c14000901e0010ed702000ca32b9b098614dfc2ffbac509b7879783ab06f596aabe970392ad87d6b901f1b4d1b3ef7eba8688f139bda5d5bf22beb099d90bbfbaddf30aacd48cf308d68ab9bb03b9c6d9d102f283bde90288f79c9755000601df0180d995289288931497bb9d0ac99f8305de819502f188bb0192e6d16edfe924f5a323fcfb1693950a88db0683e703adc930000601df01af1e89210ca306001a01df01d6010200002202052b1818220d0409020901010e000000050401180c04082706010101181b15011028000a01ba010cab2ba3098614ed85f3d1fd09bd99fab0f306f9d7a6c5ff0394b3a8e5d101f2d1fef0977f8cbcaec939e2e1a0e722d4edc6f10bc6f9ecfb0ab3b3c3fb08dbde828303bbe6c1a902f3f4d681028aa3f3ff019ac5e6d54ab0f7cd28ac9d9b14a4cf950ad0918b05e1dfcd02f2f9830193c6a96fa881258dab23fcfb16a1cd0a8fa30683e703afe101d2bf6ea13dd71e89210cab0bfb0a830983038101e701a5694d372321150f0b07050301130ecb010101b0001f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1523,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2224 0xeaf02000cc92bb909861591c5dbc08709cde5c0eec90785ecc995ad0399f795cfc301f5fad9e2f50180eaf895ab3ac7f0e6e52391c3d7a30bdb96c7e10ac5cdfce108f0f7b29103c1efa9cb02fafd90db028df5ffad56000601b401e5e9df28f2ecc114d5f9f70ae9fce905ebeaf702f9ff910195c8cb77a1d925e7c923e4f316d7df27000701b401b7fb02000501b4013eed1e89210cc907001a01b401ae01020000000ccd2bbd09861598a2d2dec309d0ecebb6cd07888bc69fc1039af9cebcef01f6c8fbf1a9018193f7dff73adac288d9239cdaebcf0bdef3cec50ac8fbb7c508f3e196b503c2febd9702fbf5dce7028ecbf1c158000501ae014bfdf8fb28ffeea514dcc3f30aedb5ed05edd8f302faf7b50195f89777a1d925f3cd23e4f316defb28000701ae01b98702000601ae01811e89210ccd06001a01ae01a9010006038e01d32bc3098609d5b7eba2d3078bba81eedf039cbda3e0f101f7beaf86f70181d1b78fe93af6bbfbc723adbdca910be4bf98db0acdffcfdb08f7ffeceb03c4d59ac902fdaacef9028fccdcdf4b000601e001a28fe52993b0fb14e6b2ed0af2cbb305f0bded02fcabeb0196bfc977a1d92685d323e4f316e9e527000701e001bad902000601e0019f1e89200cd306001a01e001a1010100000202021b0a05130c1104020318180f0415000616011f1d0c070512061003020201161a031005011213000a0caf010cd52bc5098609d6fbc0c6d5078cc9c0b3e9039cfec097c701f7e5c08e910181e5f6f58f3affe4ccc123b38994a70be6addc8d0acfd6ad8d08f9b4defd03c59ce4af02fde6f4ff028ff7d5e94c000601ae01ae97b32999f1ed14e9d7eb0af4a7f505f1b4eb02fce7fd0196d7af77a1d9268bd523e4f316edb327000701ae01bb9f02000601ae01a91e89200cd506001a01ae019f01000601ae01db2bcb098609dbc6c0b2db078ff7fc8387039ec295bbc901f8daf3a3df0182a3b6a5813b9bdebfaf23c3ebf2e90bebf9a6a30ad4dac5a308fdd3b5b303c6f3c1e102ff9be7910290f8c1874b000501ae014cd2ae9d29adb4c314f3c6e50af9bdbb05f499e502fe9cb301979ee177a1d9269ddb23e4f316f89d28000701ae01bcf102000601ae01c71e89200cdb06001a01ae019701000601ae01e52bd5098609e398eae6e50795c5b4dcb903a188a3ccf701fa9ec8c7e1018389f59fbf3bcaa9d49123dfe5e5d70bf5a1f79d0add8c989d0984dbf08d03c9d9b2df0381c9a5af0292cf9eb94b000501ae014d8ed4a329cdf8fd1583ffdb0b828c8505f8ecdb0380c98d019895df77a1d926bbe523e4f3178aa328000707f501bfcf02000501ae013ff91e89200ce507001901ae010e8b02000601ae01f92be9098609f2bdbfcef907a0e0a68f9d03a694bfefd301fda5f38fe50184d6f394bb3ca7bffdd52497d9cbb30c87f399910aedefbe910992ece5c103cfa594db0386a4a1eb0295fcd99d4b000601a80187a0af2a8f81f115a4f1c70b93a999068292c70385a2c1019a83db77a1d926f7f923e4f317aeaf0acfa10683e703ab9930000501a80140dd1e89200cf907001a01a801f301000509cb010cff2bef098607a48ee1debb03a7d89593d501fe9ba6a5b3018594b2c4ad3cc3b9f0c324a8bca9f50c8dbee3a70af2f3d6a709978bbbf703d0fbf28d0387d993fd0296fdc4bb46000601ab01abb7992aa2c4c715aee0c10b98bedf0684f7c10386d6f7019acb8d77a1d92789ff23e4f317b9990ad4970683e703acdf30000a01ab010cff02001a01ab01ed010100000de902000d832bf3098607a6addee8cf03a8dace818101fee9c8b3e70185bdb28ef93cd68b92b724b3d3bea10c919bea8b0af6a1918b0999f5a09b03d28b85d90388d1e0890297d3b6cf4f000601ab01c3c6b52aafc6ab15b5aabd0b9bf7e30686e5bd0387cf9b019afad977a1d927968323e4f317c0b50ad7bb0683e703ade330000b01ab018301001a01ab01e801000502d401e702000d852bf5098607a7bd9dadd903a99beab7d701ff90d9bb810185d1f1f49f3cdfb3e3b124b99f88b70c938aadbd0af7f7eebd099baa92ad03d2d2cfbf03898e868f0297feafd949000501a9014ecfce832ab6879d15b8cfbb0b9dd4a50687dcbb03888bad019b92bf77a1d9279c8523e4f317c4830ad98d0683e703aea531000901a9011f0d8503001a01a901e601020000010700810dcd02000d9d2c8d098603afaabfc7df0282e6a691b90187c7efb3e73dcf9baee924fcaa82bf0ca9b8d6950b8c88cf9509aca4ec8503d9adc587038ee1ced7029c81dcd14d000601a001e0a9ab28c9b1e713c8c3cd0a9ff2d30596f0b302e5e58b019db08777acd727e49d23e4f315bcc50aece50683e703b4bd30000901a0011e0d9d03001a01a001cc010200000dc902000da12c91098603b0acf8b58b0283b4c89fed0187f0eefeb33de1ecd0dd2587c196eb0cad95dcf90b8fb689f935000601c701dabcd8d3029cd7cee509000501c7014ff8b8c72b9193d915e6d59f0bb5e3c10694de9f038ed5a9019ddfd377d0e327f0a123e4f317f6c728000701c701b5c102000901c7011d0da103001a01c701c8010200002d3f0b070301010118180d0604020e0000001824300a0603340107010404022400060101011402000b01c301a32c9309860283dbd9a787018885aee3d93deb95a1d7258d8ce1810caf84a0ab0b918ce7ab25000601bd01db84a2b9029d82c7ef09000601bd0184c0952b97d4cb15e9fa9d0bb7c0830695d59d038f91bb019df7b977e2e927f6a323e4f317fa9527000701bd01b68302000901bd011c0da303001a01bd01c5010100000b030104021615082f13061701190e0000001103020301021a302f110402010d0c011028000a0198010dad2c9d09860188ebedde973e99e0b6b925a986d3ef0cb8acf1a50b99bebaa508b495868b03ddea93b7029ed9a5a10199deb7dd50c0e69b2bb8998515fab3930bc08ecd069aa8930391be95019eeeb778bd872894ad23e4f3188c9b0cf5ef0683e703b8cd01d2bf6ea13bbf1e891b0dad0bf30a830983038101e701a5694d372321150f0b07050301130dbb0101018e00310101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1523,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 220 0xed9020a0323250f020302010110081105010105070a010101161a00051c01d3020501010827010c0c130101010119090f09040b01141700053e01c10100050601bb0100050601b30100050601b10100050601ab0100050601a30100052001a1020201010e140e29040318160101020a0902021400054a010e99020100000e8d0800050601f50100050601ef0100050601e90100050601e70100050601cd0100050601c9020100000dc7020a0718170111075423012c040c010404030112050200000dbd022d04170f0102120d041108140c05023100430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block42 (.nil))
      26 2088 0xfa102000bfb2aeb098621c2d2caccc3148eb1c6adf5099296c2f1fb06da90c28fa7038687c0fba901ea84c0c9ff7acbc0a6e137dcc091cf21b7c08ac90b92c083c30a8497c2c308b9e8ced303ac87ebc102e8cdc4f10280eb8da774df9da9488fc0fd26f589e313d5d7c50aa6e4db05c7cac502e7d5d3018ea8c16bf6f123fcfb23e4f315cafd09e7f30683e703a2d10190000501e2013be71e89220bfb07001a01e201a00102000004040524070104180f0301030119180b040405011400000014100a2608101106011701210f010e2c000b08e701872af7098614a2c8ac89a9099bacc2ca8706e0edb9ade303898eebc3ad01ebefa6f59b7bc6bf86c53894b3f7ab21d985c7cd0b9dd797ef0a8e9ff2ef08c2a5fbbf03afb5a6a502ebb7a9950282ece3e375d4adad48d7eed1279c8f8f13e9b5b90ab18fe705cd94b902eabebf018fb7a56ce39524a18723e4f315e0d109f1df0683e703a5f50185000601b301a31e89210c8706001a01b3018d01000601b3018d2afd098614acd3def783099ff7c2b68d06e49bf4fd81038ad2c0e7af01ece4da8ae97c83feb6b738b0adea9921e9e8a68f0ba3a2e2850a93a48b8508c6c4d1f503b18c83d702ecec9ba70283edcf8150000501b30148fc85bb27afd1e513f3a4b30ab6a5ad05cff9b302ebf2f5018ffed76d99a724b38d23e4f315ebbb09f6d50683e703a7c731000601b301c11e89210c8d06001901b3010f830200060bfe01912b81098614b3b0d695bf09a2feecfe9106e6baf28795038bd4f9d4db01edb2fc999d7cacfe818338c2ff8c8d21f4ffbabb0ba6ffe8e90a96d1c5e908c9aeb69903b29b97a302ede4e7b30284c3c19550000601b6019494d727bcd3c913f9eeaf0ab9deb105d1e7af02eceb990190aea36dbdb324bf9123e4f315f2d709f9f90683e703a8d330000601b601d51e89210c9106001a01b601fd01000507e101f502000c972b87098614bdbc89839909a7c9ecea9706e9e9add6b3038d98cef8dd01eea8afaeeb7ceabdb0f538def8fefb2285e298fd0baccbb2ff0a9bd5ddff08cdcd8ccf03b3f1f4d502ef99d9c50285c4acb354000601b601b8abc127d0969f1483dda90abef3f705d4cca902ee9fcf0190f5d56df3c524d19723e4f315fdc109fe29000507e101aaa502000501b6013cf31e89210c9707001a01b601f4010200000ee902000c9f2b8f098614caf5f7c09109add8c1fa9f06eea7a7eadb038f9dc0d3b501efc4f3cbd37dbcbcc68d39849bc2e3229c90c1d50bb485c0c70aa2b0d3c708d3a0d59703b6909bed02f18af1dd0286f090db5a000501b30149e8c9f927ea99e71490f1a10ac5e5ff05d8a8a102f090970191d4ed6ebbdd24e99f23e4f3168bf90a85b70683e703acbd31000601b3019b1e89210c9f06001a01b301e801000606ab01a32b93098614d1d2eedecd09b0dfecc2a306f0c6a4f4ef03909ff9c0e101f09395da877de5bc90d93996ece4d722a7a7d6810bb7e2c7ab0aa5de8eab08d68ab9bb03b79fafb902f283bde90287c682ef50000601e30180d99527f79bcb1497bb9d0ac99f8305da969d02f188bb019284b96edfe924f5a323e4f31693950a88db0683e703adc930000601e301af1e89210ca306001a01e301e30101000019090907170104080c1101030101191f1101120000001c030302030927290202180b0b0e05082b000c01df01ab2b9b098614df8cdd9bc509b6eec1d2ab06f5849f89970392a4eb9bb901f1afd9f6ef7eb7bba5f139bc8fa8bf22bdd5fed90bbf9cd4f30aacb983f308dbde828303b9bdd6d102f3f4d6810288f1e79750000601df01b0f7cd28919f9314a4cf950ad0918b05ddf29502f2f9830192e3d16fa881258dab23e4f316a1cd0a8fa30683e703afe130000601df01d71e89210cab06001a01df01d7010100001008043a0104040124140202010c0e00000003090209100c0c160218121e040f05011028000a05d8010caf2b9f098614e5e9d4ba8109b9f5ec9aaf06f7a39c93ab0393a7a488e501f1fdfc85a37ee0baf0bd39cee0cab322c8ed93850bc2f9dbd70aafe6bed708dec7e6a703baccea9d02f4eda28d0289c7d9ab51000501b6014ac986e9289ea0f714ab99910ad3ca8f05dfe09102f3f1a70193939d6fcc8d2599af23e4f316a8e90a92c70683e703b0ed31000501b6013deb1e89210caf07001a01b601d1010100000ebf02000cbd2bad098614fdaef5e4d309c4cfc196bd06ff8fd1f6f10396efeb87bf01f48ff3b7d97feff9b5c73a8ffd818922effe9a9f0bcfffb3b50abbc5ccb508e8ba85a503bec1eee702f893acb7028bf4a8f15a000601b4019dbc8b28cbe79514c29c830adfd1dd05e6a18302f796a50194b9e777a1d925c3bd23e4f316c28b27000701b401b4d702000601b401b11e89210cbd06001a01b401be01020000000cc12bb1098615848bed838f09c7d6ebdec10781aecf81850397f2a3f4eb01f4de95c68d018098f980933aa2cea2fd22fb95aecb0bd3dcba990abef3879908eba3e9c903bfd182b302f98bf8c3028cca9b8558000601b401b5cba728d8e8f914c8e5ff0ae38ae105e88eff02f88ec90194e9b377a1d925cfc123e4f316c9a727000701b401b5e302000601b401c51e89210cc106001a01b401b901000501b4010cc72bb70986158e979ff0e909cca1ebcac70784dd8ad0a30399b5f998ed01f5d3c8dbdb0180d6b8b0853abec895eb238bf88d8d0bd9a884af0ac3f79faf08efc2bfff03c1a7dfe502fac0ead5028dcb86a30199deb7dd4bd9e29128ecabcf14d2d4f90ae8a0a705eaf3f902f9c2ff0195b0e577a1d925e1c723e4f316d4910cf5ef0683e703b7b501d2bf6ea13ee31e89210cc70bf30a830983038101e701a5694d372321150f0b07050301130eb1010101b100310101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1523,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0xed9020604040101120205184848390d031100061601d5022d100a01290718180207010409021000063a01c10100050601bb0100050601b30100050601b10100050601ab0100050601a30100051c01a102150b2907270103021b180903090410000559010e99020100000e8d0800050601f50100050601ef0100050601eb0100050601e90100051f01cf0208091008184848130525090101010e050dcd020300000dc9020100000dc7020102020110140b09056f440306100e050200000dbd02010907070127081117011821030903011005024a00430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block44 (.cons rankEight1155Head1283component_01Block43 (.cons rankEight1155Head1283component_01Block45 (.nil))))
      18 102 0x95a01020d140708100f0918181809070701011000065a01870100053c01810100345a010fa3020100000f8f0277011204021806121302030c1d07021710050200000f852000050601ff0100050601f70100050601eb020100000ee502010900230101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1511,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2363 0xcc72bab098614f8f280a48509c2cb8be1eb06fdd0d5b6d703969983f5f901f3dbe8e0af7fd4d5acb13a83c9d9ff22e8c5e9990bcdc1f8b30ab9a7e7b308efc2bfff03bde2cd9102fac0ead5028bbb94d752000601b601d9e29128c392d314d2d4f90ae8a0a705e582d502f9c2ff01949a9176a9b525e1c723c0e716d49127000801b601b501000601b601e31e89210cc706001a01b601c3010005049e01c102000cc92bad098614fc9d89e1ab09c48d9bdae506fedf83a0b90396d9dec8f701f482d2abe17fe980bbbf3a8ce8f89122ee8be1d70bcfaecb9d0abafcec9d08f0f7b29103bea9cedf02fafd90db028be5e2b954000601b401e5e9df28c9ccfd14d5f9f70ae9fce905e5f8db02f9ff910194b1df76a9b525e7c923c0e716d7df27000701b401b7fb02000501b4013eed1e89210cc907001a01b401c0010006049f01cd2bb109861582f39cdbf709c791bbccd90780fbdef3fd0397db93eef301f4d0a5c2c5018091d6d9db3a9fa7b4b522f997d2d30bd387f0f10abea6f5f108f3e196b503bfb7d1fb02fbf5dce7028cbafdfd51000501b4014bfdf8fb28d6c1d114dcc3f30aedb5ed05e7e4e702faf7b50194e0fb76a9b525f3cd23c0e716defb28000701b401b98702000601b401811e89210ccd06001a01b401bb01000508dd010cd32bb70986158cf4b993e909cbd7ebb7c70784a6e8b1a303999da3e7ed01f5c4e2a4db0180ced887853abb858eeb2389e9bc8d0bd8cde9af0ac3a684af08f7ffeceb03c18cd6e502fdaacef9028dbae7a352000601b701a28fe528e9f0cf14e6b2ed0af2cbb305eac6f902fcabeb0195a7e576a9b52685d323c0e716e9e527000701b701bad902000601b7019f1e89210cd306001a01b701b301000502e501b102000cd52bb9098615909fc2d18f09cd99fbb0c10785b5969b850399ddfebaeb01f5ebcbf08d0180e38396933ac4a4acfd238fafb4cb0bdababc990ac4fb899908f9b4defd03c1d3d8b302fde6f4ff028de5b58555000601ae01ae97b328f0aaf914e9d7eb0af4a7f505ebbcff02fce7fd0195bfb376a9b5268bd523c0e716edb327000701ae01bb9f02000601ae01a91e89210cd506001a01ae01b001000509f4010cdb2bbf098609d1e0ab9baf0788e09fd8ab039ba08eb3e501f6e088d2a30181a084c3bd3ae08287b323a0819e850be080b4d70ac9fa97d708fdd3b5b303c3a8dd9d02ff9be791028ee59eab4c000501b1014cd2ae9d2983d9f714f3c6e50af9bdbb05ee9f9102fe9cb30196869d76a9b5269ddb23c0e716f89d28000701b101bcf102000601b101c71e89200cdb06001a01b101a9010100000e9d02000ce52bc9098609d9aafaf891078ea884e995039de3d3d2db01f8a298cb9d018285dc8f833b8e9e9e8d23bbdef8bb0be99fd2e90ad2a3afe90984dbf08d03c68be5a30381c9a5af0290baa39555000501b1014d8ed4a329a3fdc91583ffdb0b828c8505f2edaf0380c98d0196fca376a9b526bbe523c0e7178aa328000708b201bfcf02000501b1013ff91e89200ce507001a01b1019c010200000e8502000cf92bdd098609e8c09ab1d50799b7cf8ae903a2eade90c701fba6b8bd910183d18ba68f3bead6cbc123f39aada70bfbde8f8d0ae2f5e08d0992ece5c103cbd1f5af0386a4a1eb0293e4ace955000601e20187a0af29e4c4ed15a4f1c70b93a99905fc89eb0385a2c10198e8af76a9b526f7f923c0e717aeaf0acfa10683e703ab9930000501e20140dd1e89200cf907001901e2010e8401020000171b08340801010112060115050a030405011200000010020104060d0402181810030518180c020802011431000a09a0010cff2be3098609ed86ca9cc3079ce2d8c88f03a4acee89c101fc9af59fa701848e8cd3b93c86b4a5f72483ec96e10c81a487cb0ae7f4eecb09978bbbf703cda6fa990387d993fd0294e4968f4c000601a801abb79929f7f3eb15aee0c10b98bedf05feebfd0386d6f70199af9976a9b52789ff23c0e717b9990ad4970683e703acdf30000901a801200cff03001a01a801fd010006059f01832be70986079effb49bd303a5aea3afbd01fce8c8b68b0184b6e2f1d53c98f2e29b248ef887dd0c84fdad9f0aeb9ef89f0999f5a09b03ceb4fdb50388d1e0890295b9b1d345000601af01c3c6b52a84e8bf15b5aabd0b9bf7e30680d8890387cf9b0199deb576a9b527968323c0e717c0b50ad7bb0683e703ade330000b01af018301001a01af01f901010000010700810df702000d852be9098607a08de285b503a5eefe82bb01fd8fb281bd0184cb8e80e33ca29280ad2494be809b0c86ea80890aecf3fd89099baa92ad03cefbff8303898e868f0295e3ffb553000501ab014ecfce832a8ba2e915b8cfbb0b9dd4a50681ce8f03888bad0199f68376a9b5279c8523c0e717c4830ad98d0683e703aea531000b01ab018501001a01ab01f6010200000ddd02000d9d2c81098607adba87facd03abf7bde6a30280e1a58a950186bf93b68b3d9188ea8524d785a6830c9d81e2810b80f0b78109aca4ec8503d5d092ab038ee1ced70299e3a4cd4f0006019d01e0a9ab28a0bc8b13b4e5d90a95c7c70596f0b302e2fc9f019c91ab77acd727e49d23c0e715a6f10aece50683e703b4bd300009019d011f0d9d03001a019d01dc01020000000da12c85098603acf8f38c9f0281aef8a0f90186e7e9d4a73da3c7a6a924e29196ff0ca0db87d50b849ac0d5320006019d01d6de95c7029ab8c091090005019d014ff8b8c72ae5d3b515e6d59f0bb5e3c1068ec2e3038ed5a9019cc0c777d0e327f0a123c0e717f6c7280007019d01b5c102000b019d01a101001a019d01d7010006019d01a32c87098603adb9cddf9d0281d5e1ecab0186fc94e3b53dace6c4bb24e7d78fbd0ca2c7dabf0b85efc5bf2b0006019701d7a59795029ae38df309000601970184c0952aec8ddf15e9fa9d0bb7c083068fb8e9038f91bb019cd89577e2e927f6a323c0e717fa95270007019701b6830200090197011d0da303001a019701d501010000000dad2c910986028397f1e5a50187e1ecaefb3ddb82db952583b4e9f30cabe6f8d10b8e98ddd108abd7d99f03da889f9b029cb892dd0198c3b1a950c0e69b2b8cb1b115fab3930bc08ecd069487870391be95019dce9b78bd872894ad23c0e7188c9b0cf5ef0683e703b8cd01d2bf6ea13b831e891c0dad0be70a830983038101e701a5694d372321150f0b07050301130dcb010100000dbf02061a08011c020101071903020301070110050201b200390101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1511,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 192 0xee70200053501d30215010401072a1808090302011719150510050ed1020300000ecd02090b10090320151f1a0d02080c050200000ec53000050601c30100050601bd0100050601b50100050601b30100050601ab01000506019f020100000e870700051e01ff020c091f200c0f02020203200f060c070110050200000dfb1900051f01f902200201014f0305020202093d02040e050df7020300000ddd1a00050601d90100050601d70100050601cd020100000dc102010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block47 (.nil))
      29 2052 0x1070081000bf32ad70986218acc93cecf13ece0f295c90982f1ee89e706cef5d0dcc30380fba4d8cd01e6fd9681fb78fec2b1e536ffa9e88b20ffcca4ed0affeee1cf09f3b49ccf08b495868b03a6bc89c502e6dcacd901fdbdd2c3739c82cd47dfa2c526b480ef13c8c3cd0a9ff2d305bea4d902e5e58b018cbac56baed923e4f323c0e715bcc509e1ab0683e703a0b90191000601cd01bf1e89220bf306001a01cd01c1010100001e3e0201161b130501010a1000070cf0010fb502000bfb2adf098621a0eba891f713fa8d988ae10988faadedcf06d3af8883cb0382fe8fa4c501e898bcafc379cfeeee9d37a4a6e0d32195e486e50b87a1acf709fa88aff708b9e8ced303a8d88ffd02e8cdc4f101fee889cb73e9bec5488fc0fd26cdea9713d5d7c50aa6e4db05c1fcf102e7d5d3018d98fd6bf6f123fcfb23c0e715cafd09e7f30683e703a2d10190000501b6013be71e89220bfb07001a01b601b4010200000fa102000c872aeb0986148e8fd0fac50992878dc3ab06da859afe97038682af96b901ea81b5f3ef7ac9f1c8f137dbe295bf21b787d9d90b92ad9df30a8486ccf308c2a5fbbf03ac8299d102ebb7a9950280e7dc975a000601b301d7eed126f4c89313e9b5b90ab18fe705c7c19502eabebf018ea6d16ce39524a18723c0e715e0d109f1df0683e703a5f530000601b301a31e89210c8706001a01b301a001020000000c8d2af10986149890edb2b70996cdbdae9906ddb0a4bbbd0387c4bf8fb301eaf5f2d6857b86f2f69b37f7bfeff521c7d9c3930b97f396b10a8985dbb108c6c4d1f503add79ebb02ecec9ba70281e7c5bd57000501b30148fc85bb2787f79113f3a4b30ab6a5ad05caa3a702ebf2f5018eedbb6d99a724b38d23c0e715ebbb09f6d50683e703a7c731000601b301c11e89210c8d06001a01b3019701000601b301912af50986149ee780ad830999d1dda08d06dfcd808f810388c5f4b5af01ebc3c5ece97bafc994b73889feac9921d2e5b48f0b9bccbc850a8cafe58508c9aeb69903aee5a1d702ede4e7b30282bce18150000601b3019494d72794ebe513f9eeaf0ab9deb105cc8fb302eceb99018f9cd76dbdb324bf9123c0e715f2d709f9f90683e703a8d330000601b301d51e89210c9106001a01b3019101000601b301972afb098614a8e89ce4f5099e988d8afb06e2f889cca7038a8884aea901ecb882ceff7beccac1e138a5dc86cf21e3b79dc90ba192b4c30a91aef3c308cdcd8ccf03b0baa6c102ef99d9c50283bccaa750000601b301b8abc127a89ae31483dda90abef3f705cef1c502ee9fcf018fe3c16df3c524d19723c0e715fdc109fe290005079c01aaa502000501b3013cf31e89210c9707001901b3010f8702000601b3019f2b83098614b694c2da8d09a4a0cceee306e7b1c0f3af038c8aeefaa101edd3a8fcc77cbdf6fe9938cad8ff9721f9ceffc10ba8c4ffeb0a988386eb08d3a0d59703b2d6acf902f18af1dd0284e781af50000501b30149e8c9f927c2848b1490f1a10ac5e5ff05d2c9dd02f090970190c1f96ebbdd24e99f23c0e7168bf90a85b70683e703acbd31000601b3019b1e89210c9f06001a01b301fb01000507ca010ca32b87098614bcead5d4d909a7a4ece0d706e9ce9cc6f3038d8ca4a09d01eea0fc93ab7ce6cd9cb538dd97bbbb2284daf0bd0bac9ea5bf0a9bad90bf08d68ab9bb03b3e4b09502f283bde90285bc9cf351000601b60180d99527cef8df1497bb9d0ac99f8305d4b5e902f188bb0190f1956edfe924f5a323c0e71693950a88db0683e703adc930000601b601af1e89210ca306001a01b601f5010100000eeb02000cab2b8f098614ca96fbc9f109adadacc4bf06ee87d3edfb038f8f8eec9501efbca2c0f37db7f9d8ed398294b483229af2d2b50bb3d0f0e70aa281a3e708dbde828303b680b6cd02f3f4d6810286e6d3fb5a000601b601b0f7cd27e8e28714a4cf950ad0918b05d88e8102f2f9830191cfcd6fa881258dab23c0e716a1cd0a8fa30683e703afe130000601b601d71e89210cab06001a01b601ea010200000ee502000caf2b93098614d0ed8ec4bd09b0b1ccb6b306f0a4afc1bf039090c4929101f089f5d7d77de0cff7893994d2f0a722a5fec3b10bb7aa96bb0aa5abadbb08dec7e6a703b78eb9e902f4eda28d0287bbefbf5a000501ca014ac986e927f5d6db14ab99910ad3ca8f05d9fa8d02f3f1a70191fee96fcc8d2599af23c0e716a8e90a92c70683e703b0ed31000501ca013deb1e89210caf07001a01ca01e40102000009040126201c0c020a13021c0c12000701e2010ed102000cbd2ba1098614e89ad0f1c709bb80bc858906f888f0a5ed0393d5bed78301f299d8e7b57eeefde0eb39d5adc3a522cce88ee30bc4a2daa10ab0fecfa108e8ba85a503baffc58b02f893acb70289e68fed55000601e1019dbc8b28a2ef8114c29c830adfd1dd05e0b4b702f796a50193a48b76a9b525c3bd23c0e716c28b27000701e101b4d702000601e101b11e89210cbd06001a01e101d00102000015040104180f071701020f04042e1b1400051401040409190f2b1d17010c0403020201011011000a01ba010cc12ba5098614eef0e3ec9309be84dbf6fd06faa5cbf9b10394d6f3fcff01f2e7abfe997f97d3ff8739e7ebffc922d7f3ffdf0bc7fbfff50ab4a8d8f508eba3e9c903bc8dc8a702f98bf8c3028abbabb10198c3b1a94bb5cba728afe3d514c8e5ff0ae38ae105e2a0c302f88ec90193d3a776a9b525cfc123c0e716c9a70cf5ef0683e703b5e301d2bf6ea13ec51e89210cc10be70a830983038101e701a5694d372321150f0b07050301130ecb010101b000310101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1511,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 198 0xee70200053901d30252081e2b0203140417040a040103030110050ed1020300000ecd021f0e0305020f394107180a0e0904030910050200000ec53400050601c30100050601bd0100050601b50100050601b30100050601ab01000506019f020100000e870700051c01ff020d0730181302010210130a0c0a060e050200000dfb1700052301f9020d03010202021f260411040313051503180112050df7020300000ddf1e00050601d90100050601d70100050601cd020100000dc102010900430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block49 (.cons rankEight1155Head1283component_01Block48 (.nil)))
      21 83 0xfc30200052301b7025a040218180f02040201180908070c09030112050fb5020300000fa31e0005060199010005060193020100000f890700050601fd0100050601f7020100000eeb02010900290101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1513,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block46 (.cons rankEight1155Head1283component_01Block37 (.cons rankEight1155Head1283component_01Block33 (.cons rankEight1155Head1283component_01Block29 (.cons rankEight1155Head1283component_01Block26 (.cons rankEight1155Head1283component_01Block27 (.cons rankEight1155Head1283component_01Block28 (.cons rankEight1155Head1283component_01Block41 (.cons rankEight1155Head1283component_01Block40 (.nil))))))))))
      18 403 0xf830200050601f90100050601f30100050601eb0100052401df020103001001011014010ebf020104000a02f9010ec9020104000702eb010c972ba5098614f18dd7cef309bf869c989d06fb84c7efd103958289b2df01f3819f9eb97fa59cc6e739ee81abe922dbcdcdbf0bc999ef950ab5b6e89508cdcd8ccf03bcbcf88702ef99d9c5028ad7e1d1799ca0df49b8abc128b48af51483dda90abef3f705e2efa302ee9fcf0193e3876df3c524d19724bf9115fdc109feef0683e703aaa50186000501b5013cf31e89210c9707001a01b501c7010100000ebd02000c9f2bad098614fee9bbbf9b09c5a4a6d6f506ffcde9958903978c8cf2a701f4a0ee91b17ff8eab9ef3a9481ebe122f2b4a7870bd0e6e2ad0abca2d3ad08d3a0d59703bee0f18f02f18af1dd028c86f78979ebf0a749e8c9f928ced08d1490f1a10ac5e5ff05e6d4cb02f090970194c48f6ebbdd24e99f24bf91168bf90a85b70683e703acbd01d2bf6ea13d9b1e89210c9f0c910a830983038101e701a5694d372321150f0b07050301130ebc010201b800210101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1499,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2455 0xcc92ba1098614e6f4b882cf09bab4f6c78106f7d1bdabc50393bca7c2ab01f28acaf4cd7ee788e1d339d1e189bd22cad3ec8b0bc3c6ced90ab0abdbd908f0f7b29103bae3f3f302fafd90db0289d5c5c552000601b301e5e9df28a0adb914d5f9f70ae9fce905e086bf02f9ff9101939af375b19125e7c9239cdb16d7df27000701b301b7fb02000501b3013eed1e89210cc907001a01b301d3010006039801cd2ba5098614edc3e6d9ab09bdb68be2e506f9ebf7c8b90394bcd9a0f701f2d7cf93e17f8fb5d3bf39e48ce09122d5d4b9d70bc79c939d0ab3d2b49d08f3e196b503bbf0e6df02fbf5dce7028aaa8ab950000501e5014bfdf8fb28ad94fd14dcc3f30aedb5ed05e1f0db02faf7b50193c9df75b19125f3cd239cdb16defb28000701e501b98702000601e501811e89210ccd06001a01e501cd010100001702190c0c170b050303010101330c040204120000001c03051b0f062b05180f0702050709020101122e000a12da010cd32bab098614f7baecdbb509c1f7ebccbb06fd93cef3e70395fda3eee901f3cb95c2bf7fcbf8fea139ffcea28f22e695ae890bccdcba830ab8ccb98308f7ffeceb03bdc4938102fdaacef9028ba8f1e751000601b301a28fe528c0b0a314e6b2ed0af2cbb305e4d08502fcabeb0194908175b1912685d3239cdb16e9e527000701b301bad902000601b3019f1e89210cd306001a01b301c501000601b301d52bad098614fae2c486e309c3b8b69aad06fea0ec82a10396bdbcde8f01f3f1d7d2897fe08fb7973a88e48db922ebd5d4ef0bcec79ca50aba9fe5a508f9b4defd03be8accb702fde6f4ff028bd394a150000601b401ae97b328c6e48514e9d7eb0af4a7f505e5c59302fce7fd0194a7b775b191268bd5239cdb16edb32700080ed4019f01000601b401a91e89210cd506001a01b401c30100050dbc010cdb2bb309861584d9ca88ed09c7fa9684830781c8c3adcf0397fe87ac8101f4e59e80e701809cd2e1f93aa4a5cfb722fc96c9a10bd487c38b0abf99ea8b08fdd3b5b303bfddf8d902ff9be791028cd1fbcf52000501b1014cd2ae9d28d9ffab14f3c6e50af9bdbb05e8a4bd02fe9cb30194edd975b191269ddb239cdb16f89d2800080eb901f101000601b101c71e89210cdb06001a01b101bb01000502df01af02000ce52bbd098609cfbd8b89bd07878ad4f5f1039abf83d8bf01f6a5e8ced9018181c2fec73ad292e8892397d88b9f0bdd9daeb50ac7bac7b50984dbf08d03c2be97e70381c9a5af028ea5a7f14f000501ae014d8ed4a328fa82951583ffdb0b828c8505ecee830380c98d0195e2e775b19126bbe5239cdb178aa328000709ba01bfcf02000501ae013ff91e89200ce507001a01ae01ae0100050490010cf92bd1098609dec2f594b107928ef886b5039fc0fcb1bb01f9a6fdeabd0182cba3b7e33baded99ad23cedb8f9b0befc985890ad7fc82890992ece5c103c7fed6830386a4a1eb0291cc80b54c000601b10187a0af29ba87e915a4f1c70b93a99905f6818f0385a2c10197cd8375b19126f7f9239cdb17aeaf0acfa10683e703ab9930000b01b101f901001a01b10195010100000e8f02000cff2bd7098609e384d4fe870795b6cfb1e303a181c6ffad01fa9ac4999b018387e6e2c53bc9aedbab23df9c83cd0bf589abef0adcf686ef09978bbbf703c9d282a50387d993fd0292cae7e355000601b101abb79929cda38f15aee0c10b98bedf05f8e0b90386d6f7019893a575b1912789ff239cdb17b9990ad4970683e703acdf30000a01b1010cff02001a01b1018e010200000e8b02000d832bdb098609e685ea99eb0797d189ced703a281f8ddf901fae7c8b8af0183b093d4b13bdbdab1ff23ea9cd1990bf8def0b30ae09cdfb30999f5a09b03cadef5910388d1e08902939facd755000601ae01c3c6b527a986b107000901ae018cd9ad03000601ae01c29175c289279683239cdb17c0b50ad7bb0683e703ade317000b01ae018301001a01ae018a01000605aa01852bdd098609e7c6b4e7dd0798dea6dd9103a2c291cd9f01fb8e8ac7f90183c4aa8da73be4f09da923efdcf7ff0bfac9d2d50ae1f08bd5099baa92ad03cba5aec703898e868f0293c9cf914b000501ab014ecfce8327af8ba708000901ab018dbdcb03000501ab0198d9c775d48f279c85239cdb17c4830ad98d0683e703aea518000901ab01200d8503001901ab010e87010100000ded02000d9d2bf5098607a5fd848ac903a8c4bc84e701fedca482f10185b6b7b8af3cd2f6a5a124b1e0c9c70c90caeded0af5d89eed09aca4ec8503d1f2dfcf038ee1ced70297c4ecc950000601ab01e0a9ab27f7c6af07000901ab0196f0b303000501ab019af2cf77acd727e49d09000701ab01ece50683e703b4bd08000b01ab019d01001a01ab01ec01000501ab01e902000da12bf9098607a897bea7bd03a9c4ede3b301ffa9a8a2850185dee4aa9b3ce5a1fbf524bce197930c94a0b2b10af8fef7b109af8ed0a903d2ffd2bb038fda9ae3029899b1bd49000501a6014ff8b8c72883d09b13a187e50a8b9cbb0598b8ef02e093b3019ba1bb77d0e327f0a1239cdb15919d0af0890683e703b5c131000901a6011f0da103001a01a601e8010200000de702000da32bfb098607a9a4dbb5f703aa8586d2d901ffcfeab1cf0185f2fae3913ceeb7e79f24c2a1bdf90c968b94d30afad2a3d33b0006019d01d3c68bf10298c3d3f7090006019d0184c0952ac0c6f315e9fa9d0bb7c08306899cb5038f91bb019bb8f177e2e927f6a3239cdb17fa95270007019d01b683020009019d011e0da303001a019d01e601000503ce010dad2c85098603acc682ff97028190b4ffc10186d7eaffdf3d9ca4fff124dde2fff70c9fa0fffd0b82f380fd2c0006019701d6a6aaff029a9780990197a8aaf550c0e69b2ae0c9dd15fab3930bc08ecd068de5fb0391be95019cadff78bd872894ad239cdb188c9b360007019801b8cd0200090198011d0dad03001a019801db01010000000db92c9109860282f7c1dcfd0187d0f1d5a33dd3a883ed24fee4e8db0caaa1cdc90b8ce78ac92c0006019901d9cd83c3040007019901dce1b7030009019901eaccff030005019901afb0ad03d8afc9019dbac30186e2ab5ab98928b8b918a1ef180007019901bbd90200090199011c0db903001a019901cf01010000010700810dcd02000dbb2c9309860187e5888e993ddcbdef972584a58fc10cac8cafeb0b8ebab6eb08a39aacb303da93bcf902e188e49101adf6cd9560a5a6f932b88ea719eeb8ed0de0e0ff07b0bcd703d8f5eb019dd1f90186f6b15ab98928bebb18a5bd0cf5ef0683e703bc9b01d2bf6ea13ac71e891b0dbb0bdb0a830983038101e701a5694d372321150f0b07050301130dcc0102019c00370101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1499,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block53 (.nil))
      31 2253 0xfd702000bf32acb098620e8fbbfb6a313d8ca8cba9508f9dbeeb1db06c898d9be8702fdf3fa90c901e592afd6df7883c3d28136c7b682af20de86e7e90af4d7cda309e9abeca308b495868b03a38ecee102e6dcacd901fbbbfc8772a6f2c947dfa2c5268cfbc313c8c3cd0a9ff2d305b8dae502e5e58b018babe16baed923e4f3239cdb15bcc509e1ab0683e703a0b90190000601e101bf1e89220bf306001a01e101d6010200004e28030201010f0815040102161200051099012020080b2518240c06060c0b000c01e2010bfb2ad3098620ff8485d7ab13e5e8e9e7cd08ffde98e9a306cccdcdf7ef02fff4ddcde101e6acb8958778d49db5d936ec8dafd720f48883810afc82d6ab09eff99dab08b9e8ced303a5a8b4b902e8cdc4f101fce585ef57000601e2018fc0fd26a6cacb13d5d7c50aa6e4db05bcaf9d02e7d5d3018c89b96bf6f123fcfb239cdb15cafd09e7f30683e703a2d130000501e2013be71e89220bfb07001a01e201c901010000080301011901a30301220c010415020e000000010d01121e16190b0e131d010c25000a0fff010c872adf098621a090ef88f713f9d6f5ebe10988e1d8bccf06d39cfccecb0382f5f2e9c501e893c4f2c379cda48b9d37a390b3d3219589ebe50b8783a3f709f9eda6f708c2a5fbbf03a8cf8cfd02ebb7a99501fee2d4cb57000601b301d7eed126cd819713e9b5b90ab18fe705c1edf102eabebf018d95fd6ce39524a187239cdb15e0d109f1df0683e703a5f530000601b301a31e89220c8706001a01b301b501000601b3018d2ae509861483cdfbedeb098da3b8a6a506d6c4d3f9f90384b6bdb7b701e9878ba1a17a89e7b5ff37bed1f5d121a5cae0970b8cc3cadd09fee7abdd08c6c4d1f503aaa2b99f02ecec9ba701ffe1bbf950000501b30148fc85bb26e09cbd13f3a4b30ab6a5ad05c4cd9b02ebf2f5018ddc9f6d99a724b38d239cdb15ebbb09f6d50683e703a7c731000601b301c11e89210c8d06001a01b301ab01000602ea01912ae90986148a9daac4c70990a4cdc28906d8df8e96ed0385b6ef968301e9d48fc0b57ab294a7eb37d0fdcca521b0cbade30b90998fa10a828e84a108c9aeb69903abafac8b02ede4e7b30280b680ed50000601b7019494d726ed848113f9eeaf0ab9deb105c6b7b702eceb99018e8b8b6dbdb324bf91239cdb15f2d709f9f90683e703a8d330000601b701d51e89210c9106001a01b701a501000a05d001972aef0986149494b0c6d10994e6adabdf06dc86e5c29b0386f7b9e3f501eac7d5ef937aeed7d2cd37ecbf8ea321c18ca2950b95d9b6870a8788898708cdcd8ccf03ad82d8ad02ef99d9c50281b4e89b50000601b301b8abc127809fa71483dda90abef3f705c996e102ee9fcf018ed1ad6df3c524d197239cdb15fdc109fe290005078301aaa502000501b3013cf31e89210c9707001a01b3019b01000601b3019f2af7098614a1b38df489099ae8d7e3a706e0bbd9fc830388f89da18d01ebe1deadbb7bbfb1b6a5389196bbcb21d78dbdad0b9d84bf8f0a8dd5ba8f08d3a0d59703af9cbe8502f18af1dd0282ddf28350000501b30149e8c9f92799eeaf1490f1a10ac5e5ff05cceb9902f09097018faf856ebbdd24e99f239cdb168bf90a85b70683e703acbd31000601b3019b1e89210c9f06001a01b3018f01000601b301a32afb098614a882bccae5099de9ecff8b06e2d69498f70389f8ceffd901ecaee2cccf7be7dea89138a3c2929f21e28e8af90ba0da83d30a90fc92d308d68ab9bb03b0a9b0f102f283bde90283b2b6f750000601b30180d99527a6d5f31497bb9d0ac99f8305ced5b502f188bb018fddf16edfe924f5a3239cdb1693950a88db0683e703adc930000601b301af1e89210ca306001901b3010f8902000602ea01ab2b83098614b5a199f89d09a3ec97b6d306e78b88d2df038bf9b2bcf101edc8eb8af77cb8b88be938c899bfc721f88fa6910ba8858cdb0a97c9c3db08dbde828303b2c396c902f3f4d6810284dbc0df50000601b701b0f7cd27c0a4fb14a4cf950ad0918b05d2a9ed02f2f9830190bbc975b191258dab239cdb16a1cd0a8fa30683e703afe130000601b701d71e89210cab06001a01b701fd010103000704d0010caf2b87098614bbf0c8cef909a6edacd2b706e9a5c2efd3038cf9e49bbd01ee95efaa8b7ce0e4fdd538dac5969b22838ff3dd0babdad19f0a9af09c9f08dec7e6a703b3d089b502f4eda28d0285b085d351000501b3014ac986e927cd8cbf14ab99910ad3ca8f05d4948902f3f1a70190eab575b1912599af239cdb16a8e90a92c70683e703b0ed31000501b3013deb1e89210caf07001a01b301f701000504d2010cbd2b95098614d386abfebb09b1b1b6f3d506f1828ed4e90390bb92a6c701f0a3be97917dee828c8f399ade85c122a9d283a70bb8c6818d0aa6b7d28d08e8ba85a503b7bd9baf02f893acb70287d7f6e951000601b6019dbc8b27f9f6ed14c29c830adfd1dd05dac7eb02f796a501928eaf75b19125c3bd239cdb16c28b27000701b601b4d702000601b601b11e89210cbd06001a01b601e3010100000edf02000cc12b99098614d9d5dad59709b4b2cc8fb906f39cc8f1dd0391bbc4859301f0f0c2b6a57e96aefdfb39ad89dc9522b4d2d0f30bbc9bc5d10aa9deaad108eba3e9c903b8ca8e9b02f98bf8c30288acbbdd5a000601e901b5cba72886deb114c8e5ff0ae38ae105dcb28702f88ec90192bd9b75b19125cfc1239cdb16c9a727000701e901b5e302000601e901c51e89210cc106001a01e901de010200001c0144050e0503012a06080f02010e000000330d02010301011e122c02021813040d040303010101162e000701be01010700810000000cc72b9f098614e3cce0d7a109b8f4abf98f06f6c4a09d8b0392fc8ed38501f1e488e5837ed2f2a8dd39c8cb9e9322c593c5a50bc1dbecb70aaed8afb708efc2bfff03ba9dbabd02fac0ead50289aba38b0197a8aaf54bd9e2912899f9d714d2d4f90ae8a0a705df91b102f9c2ff019383bd75b19125e1c7239cdb16d4910cf5ef0683e703b7b501d2bf6ea13ee31e89210cc70bdb0a830983038101e701a5694d372321150f0b07050301130ed5010101b700350101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1499,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xee50200050601df0100052201d7026a0c010117010414180f02060112062509010101141700052201d50100050601cf0100051c01c7020602020101120646580a600c010c0e050200000ec51700050601bd0100050601af01000506019701000506019101000506018b020100000e890700050601ef0100050601e90100050601e70100050601dd0100050601d1020100000dcf021005050115043011021d18140101010210050dcd02031e00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1499,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xee50200050601e10100051c01d7021104060d1d181a02011a140409100e1100052601d50100050601cf0100052001c702070402011812060d0b1302022f020907080112050200000ec51b00050601bd0100050601b101000506019701000506019101000506018d020100000e890700050601ef0100050601eb0100050601e90100050601dd0100050601d1020100000dcf02100633180a0a020101170118030d0302030112050dcd02032000430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block54 (.cons rankEight1155Head1283component_01Block55 (.nil)))
      25 309 0xfed0200050601d90100053801cb022f071218180a0502020201010118180211020202141700051601b702240e1402020a0f02041b170102170e050200000fad1700050601a701000506019d010005060191020100000f8b0700050601ff020100000ef9020109002601010801c501010700810fed02000be72abf098620c7eed684d713c4dc80b68108f0d8aedeaf06c1c9aae7ab02faf2e4f4e501e3aba2f9a3778abcfcbd3690b2feb320bd84ff850ae9d6ffd709dfb7e2d708abd7d99f039fe7f69d02e3f2c8b501f9beadab71b3cee54796f4f125e6c4f713b4e5d90a95c7c705b39c9102e2fc9f018a9f9d6ac2b523c0e7239cdb15a6f109d7bf0683e7039d9501d2bf6ea13b831e89220be70bdb0a830983038101e701a5694d372321150f0b07050301130fec010201bd00070101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block57 (.cons rankEight1155Head1283component_01Block56 (.nil)))
      25 146 0xfef02080209040101010f09182e010e0b111c0101010114050fed1b00055501d90100052e01cb02070a1503061c24021602170a0e020e1100051201b7022117034602071a0705040a050200000fad1300050601a701000521019f0218180808280b08021b180d040202020210050f9d020300000f91020100000f8b2200050601ff020100000ef9020109002f0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1493,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2360 0x90225020c0a0c070e030131180d000501d90131400503300a070403010a0b000b069901cd2b9f098614e2ec8bd88509b8c8b3edeb06f6a483f2d70392edbbf9f901f1dba3fcaf7ecea590b139c6bfb5ff22c3f2ed990bc1a6a4b30aaea893b308f3e196b503ba8db19102fbf5dce70289a1d0d750000501cc014bfdf8fb2898bed314dcc3f30aedb5ed05def6d502faf7b50192fe9174f4ff25f3cd238ad516defb28000701cc01b98702000601cc01811e89210ccd06001a01cc01051296011f05080f0b0e18151b2b010301010e0f000704ce010ecf02000cd32ba5098614ecde86bf9b09bd87ebd6f506f9ca8295890394ada3f2a701f2ceaf91b17f8ac9b9ef39e1f2ebe122d4aba7870bc6e3e2ad0ab39fd3ad08f7ffeceb03bbdff18f02fdaacef9028a9ff78955000601b601a28fe528abd08d14e6b2ed0af2cbb305e1d4cb02fcabeb0193c48f74f4ff2685d3238ad516e9e527000701b601bad902000601b6019f1e89210cd306001a01b601ce01000508e101cd02000cd52ba7098614f08484e1cd09bec7d3cfa306fad6d6f5ef0394ed9befe101f2f4ddc3877f9ed5c7d939eb83fdd722d9e8e5810bc8cdccab0ab4f293ab08f9b4defd03bca686b902fde6f4ff028aca83ef54000601ba01ae97b328b280cb14e9d7eb0af4a7f505e2c99d02fce7fd0193dbb974f4ff268bd5238ad516edb327000701ba01bb9f02000601ba01a91e89210cd506001a01ba01cc0102030007039301c502000cdb2bad098614f9f5ffc8e309c3878bb8ad06fdfcd598a10396ad83e88f01f3e7e8d8897fdaf9f1973a86b7b3b922eaa19eef0bce8b8aa50ab9e9d3a508fdd3b5b303bdf8c6b702ff9be791028bc8aaa154000501d8014cd2ae9d28c5928514f3c6e50af9bdbb05e5a79302fe9cb30194a1b774f4ff269ddb238ad516f89d2800070cc101bcf1020005038e013fc71e89210cdb07001a01d901c4010200001b1b301104020105131305020a050602100000000501040b0d15082b181e12010c26000a0ed0010ce52bb7098609cac69392930783bbfcfc9f0398ecdbdbb101f5a7d0d0b70180bfb6b6a93ab48d8d872385d4d4d10bd79c9c9b0ac286939b0984dbf08d03c0d7b1890381c9a5af028d9aea9f4c000501b6014d8ed4a328e584bb1583ffdb0b828c8505e9eead0380c98d0195968974f4ff26bbe5238ad5178aa32800070c8101bfcf0200060c81013ff91e89200ce507001a01b501b701000902e3019f02000cf92bcb098609d9c4a2c5df078ebaccc49b039dec8bc1f501f8a7a0c193018288afc0cd3b8fb8c0a323bcbbc0950be9bec0870ad2bf93870992ece5c103c69586ad0386a4a1eb0290bfea9b4f000601ae0187a0af26f6eacd07000901ae0188e49703000501ae0196ffad74f4ff26f7f9238ad517aeaf0acfa10683e703ab9918000b01ae01f901001a01ae019e0100050494010cff2bd1098609de83daaee90791e0cae6cd039fabf3baa301f99aabd6950182c4d3ea8b3baaebf68523ccf3fa830beefbfe810ad7b6d38109978bbbf703c7e7c6ab0387d993fd0291be90cd4c000601b501abb7992788f08b07000901b5018b90f103000601b501c5ab759dfd2789ff238ad517b9990ad4970683e703acdf17000a01b5010cff02001a01b50197010008048e010e9302000d832bd5098609e183aa9fc50793f9f4a89903a0abe3b59701f9e788b9c10182ecec85df3bbd8e99f123d7eef5f70bf2cfd1fd0adadbd2fd0999f5a09b03c8f3f0ff0388d1e089029292aa9950000601b101c3c6b52794f3df07000901b1018cd9ad03000501b10197f3ff75c289279683238ad517c0b50ad7bb0683e703ade318000b01b1018301001a01b10192010200000e9102000d852bd7098609e2c39297f3079586c988ff03a0ebdbb2d101fa8db6eb97018380f893c93bc69fabe723ddacb3f10bf4b9bbfb0adcae92fb099baa92ad03c9ba86a903898e868f0292bcb6ff55000501a8014ecfce83279af5c908000901a8018dbdcb03000501a801988ba975d48f279c85238ad517c4830ad98d0683e703aea518000901a801200d8503001901a8010e9002000603fd019d2bef098607a29ec292c703a6eafb948901fdd9e3bf9f0184f289b9c13cb3ed82ef249f8e9ba90c8aafb3e30af08c92e309aca4ec8503d08486a1038ee1ced70296b5d0c745000601af01e0a9ab27e38bc107000901af0196f0b303000601af01a3a177acd727e49d08000701af01ece50683e703b4bd08000b01af019d01001a01af01f501010000010700810df102000da12bf3098607a4b7ebd49303a7eaeb8efd01fea6c0a2cb01859aa1d5953cc68fa6db24aa89979d0c8e8387df0af3b192df09af8ed0a903d190b0f5038fda9ae3029789ea9353000501a6014ff8b8c727ef8f9508000901a60198b8ef03000601a601d1f577d0e327f0a108000701a601f0890683e703b5c108000901a6011f0da103001a01a601f0010200000def02000da32bf5098607a5c4c0b4f903a8aae38cb701fecceed4a10185aeade2ff3ccfa0b8d124afc6d5970c8fecf1dd0af583d2dd3b000602b901d1d6c69f0297b3f6f909000501a2015084c09527f590ff08000901a201999d8d03000501a2019ae99f77e2e927f6a3238ad51586b30af1db0683e703b68318000b01a201a301001a01a201ee01020000000dad2bff098603aaeabaffd902808cd6cccf018692eaa8913cfcf6929f24cafa8af90c98fe83d30afda092d309b7cbfd9503d4b5b0f10392c3ff87029986b6f70196dae7db46aab0b328939a91139798eb0a8686f5059d92a302dedefd019bddf178bd872894ad238ad5188c9b0cf5ef0683e703b8cd01d2bf6ea13aa91e891e0dad0188001a019901e3010006019901b92c8b09860281f2ecf6d301878bb2fb8d3db3dcfde324ebeafed50ca3f8ffc70b878f92c7250006019901d7dab0ed040007019901dce1b7030009019901ddaef1030005019901afb0ad03d6bdc7019ce9ed0186e2ab5ab98928b8b918a1ef180007019901d6cb0200070199019d22ff1c0db906001a019901d70100050199010dbb2c8d09860282999ba8a901879fbf88f73dbcee8fd924f1a8bccf0ca5e2e9c50b88e1d2c5089efbd5fd03d8a0c69702dfd3f1ff01adf6cd955ff3fc97329ea2c919e198e30dd9daf107b0bcd703d783c5019d81970186f6b15ab98928bebb18a5bd0cf5ef07829103d79101f4f90180a743a722ff1c0dbb0bd50a830983038101e701a5694d372321150f0b07050301130dd50101019600330101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1493,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block59 (.nil))
      27 2244 0x90c02191808210401010123080201020c0108010102160000000106030101240d0311047302020124070717122d000a039a010bfb2acd098620ee90b4ba8513dbd6d2d68308fb908ea78d06c99cf0f28102feb084e2af01e5b6b687e97896b4d9b736d080d79920e39a818f0af6b3ab8509eaf1d48508b9e8ced303a3d0c6d702e8cdc4f101fbe3c48157000601b9018fc0fd2692fae513d5d7c50aa6e4db05b9c8b302e7d5d3018bc1d76bf6f123fcfb238ad515cafd09e7f30683e703a2d130000501b9013be71e89220bfb07001a01b901d3010006039a01872ad90986218f8ca391f913efbac8a4af09848efdf9a106cfe8edb6e50381afd4d38b01e79cccb1ed798efdacb33786e7c2dd21848af4eb0b81aea6f909f4e0d3f908c2a5fbbf03a6f5c6d302ebb7a99501fde090e556000601e101d7eed126b99dd913e9b5b90ab18fe705bf849f02eabebf018ccdd36ce39524a187238ad515e0d109f1df0683e703a5f530000601e101a31e89220c8706001a01e101bf010100006608070249172c04010c010604020e000000010a0e1a2213052c061202030c24000b0a97018d2adf0986219fca9abdf313f9acc38bc50988ceb5e2ab06d38eebd9970382efbccbb901e88fd7c6ef79cba1d5f137a29af8bf2194c3aed90b86ebe4f309f9d893f308c6c4d1f503a8c886d102ecec9ba701fedeb79756000501b30148fc85bb26ccaf9313f3a4b30ab6a5ad05c1e29502ebf2f5018d93d16d99a724b38d238ad515ebbb09f6d50683e703a7c731000601b301c11e89220c8d06001a01b301b501000601b301912ae3098613fff8bfd0a9098bce85d38706d5a8959ae30383efacc6ad01e8dcb4aa9b79f3b9f1c537b4bd9cab219fbeaacd0b8abfb8ef09fcfd93ef08c9aeb69903a9d4b1a502ede4e7b301ffb2d0e350000601b3019494d726d9908f13f9eeaf0ab9deb105c3cbb902eceb99018dc2a56dbdb324bf91238ad515f2d709f9f90683e703a8d330000601b301d51e89210c9106001a01b301af01000601b301972ae909861489eabab7bf09908dbdbc9106d8ce93bd950385af94bedb01e9cfbfbf9d7aafde9b8337cff0d28d21aff6e4bb0b8ffcf6e90a81f4d3e908cdcd8ccf03aba6f1a302ef99d9c50280b0f79550000601b301b8abc126eca1c91483dda90abef3f705c6a9af02ee9fcf018e88a36df3c524d197238ad515fdc109fe29000507ab01aaa502000501b3013cf31e89210c9707001a01b301a501000601b3019f2af10986149782b3c18709968cdd9dc906dd80e6c0ad0387aef4b4c301eae8f985f57b808ed2ab37f4b599e521c5ecdca30b97a49ee10a88bed3e108d3a0d59703adbfc6cb02f18af1dd0281d9aaad50000501b30149e8c9f92785e3c11490f1a10ac5e5ff05c9fbf702f09097018ee5cb6ebbdd24e99f238ad5168bf90a85b70683e703acbd31000601b3019b1e89210c9f06001a01b3019901000601b301a32af50986149dceb085eb09998cad8ea506df9a9081f90388aee4afb701ebb5d5e9a17ba8a6edff3886d7bdd121d0e7d8970b9af7f2dd0a8be3d3dd08d68ab9bb03aecbf19f02f283bde90282adc3f950000601b30180d9952792c4bd1497bb9d0ac99f8305cbe59b02f188bb018f949f74f4ff24f5a3238ad51693950a88db0683e703adc930000601b301af1e89210ca306001a01b3019301000601b301ab2afd098614aae6a98fb3099f8bccefdd06e3cce38591038aaec4a59f01eccf8faff97bf8d7a5a738ab9c85a921e6ddcfff0ba29f9ad50a92add3d508dbde828303b0e4c6c702f3f4d6810283d5f79150000601b301b0f7cd27ac86b514a4cf950ad0918b05cfb7e302f2f983018ff1c774f4ff258dab238ad516a1cd0a8fa30683e703afe130000601b301d71e89210cab06001a01b30187010006039201af2b81098614b1b2a5d49709a28b9ce0b906e5e68cc6dd038baeb4a09301ed9bec93a57ca0efc0fb38bdbea99521f1d8cbf30ba5f2eed10a95d2d3d108dec7e6a703b1f0f19b02f4eda28d0284aa90dd50000501df014ac986e927b8e7b114ab99910ad3ca8f05d1a18702f3f1a70190a09b74f4ff2599af238ad516a8e90a92c70683e703b0ed31000501df013deb1e89210caf07001901df010f8101010000120304050c0705780c02050401010e0000000e02011604520e481824240b0a0201011029000a05d6010cbd2b8f098614c8bc99c4f509acc9f4aafb06edbeddeca7038eedfc8ea901efa8b0eeff7dadc4a1e138fdb6a6cf229886fdc90bb2d7d4c30aa19493c308e8ba85a503b5dc86c102f893acb70286d0eaa751000601b3019dbc8b27e5bae314c29c830adfd1dd05d7d1c502f796a50191c3c174f4ff25c3bd238ad516c28b27000701b301b4d702000601b301b11e89210cbd06001a01b301ed01000601b301c12b93098614cf889689d909afc9c49bd706efd887adf3038fedec899d01eff58dd2ab7dd5dcbdb5398fd8cabb22a381f9bd0bb6aba8bf0aa4b993bf08eba3e9c903b6e8b19502f98bf8c30287a583f350000601b301b5cba727f29bdf14c8e5ff0ae38ae105d9bae902f88ec90191f29574f4ff25cfc1238ad516c9a727000701b301b5e302000601b301c51e89210cc106001a01b301e701010000000cc72b99098614d8fa90f0ef09b488fc84e106f2fe85d0a50391add481cb01f0e898e7ad7e9280e6f339ab8c809d22b3bab3ab0bbbe8e6b90aa9b0d3b908efc2bfff03b8baf19302fac0ead50288a3aaa557000601b601d9e2912885ad9914d2d4f90ae8a0a705dc98df02f9c2ff0192b89374f4ff25e1c7238ad516d49127000801b601b501000601b601e31e89210cc706001a01b601df010100000edd02000cc92b9b098614dca08f93a109b5c8e3fd8f06f48adab18b0391edcbff8501f18ec799837ea68cf4dd39b49d929322b8f7f1a50bbdd2d0b70aab8393b708f0f7b29103b98186bd02fafd90db0288cdb78b0196dae7db4be5e9df288bddd714d5f9f70ae9fce905dd8db102f9ff910192cfbd74f4ff25e7c9238ad516d7df0cf5ef0683e703b7fb01d2bf6ea13eed1e89210cc90bd50a830983038101e701a5694d372321150f0b07050301130edc010201b900350101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1493,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 259 0xeef021509120c04351b18020604070101011200092c01e90100050601e10100050601df0100053b01d9021b020202130632070c020201301303011200084101d1023e0306012e0824031506111b0201010110050ecf1600054301cd0100050601c50100053d01b9022406123011041b120303050109020105010112050200000ea1020b01101830170107111304010c090101010112050e9f3200051d0199020100000e95020402020513252102290514080c050e93020300000e911e00050601f70100052501f3023c0a0101180c24040b0207180b0d0f050201010114050df1020300000def2000050601e50100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block61 (.nil))
      26 162 0x108f0200055c01f9022101010d0c1e1b06020201010101010b1e091202011700073801e30206050d110746011603150101010c0105061300073e01d50208010102031206181701600c0b010612180d05030202161900052001c10100052001b7021005040101013026220a0b030d040501010112050200000fb11b00050601a701000506019b010005060195010005060189020100000f8302010900310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1493,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 279 0xeef02470504230204040201182104030105010101121600052601e90100050601e10100050601df0100053701d9020310082d1a012514080601010c0f00055a01d102100a0d010a171911060116021d090304030112050ecf1800051f01cf0100055601c7021130040315100404032e021107010e050ec51400053701b902111a120b06230201010101011602170109070302030116050200000ea1020f040f3f010d04060c24010e02090e050e9f320005210199020100000e9502450101191008141c181104051102030110050e93020300000e932200050601f70100051f01f3020f04021d20170d02010811161a010e050df1020300000df11a00050601e50100050601d9020100000dd702010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block63 (.nil))
      26 161 0x10910201022d030d6b07090503082818010e05108f020300000ff9026b1c09182e020e090118070208082a00061601e50202070809180628021719020707091000061601d70242060d0401031913060305020d030e1100051e01c30100051e01b902163814060d04260e0302070b0201010110050200000fb11900050601a901000506019b010005060195010005060189020100000f8302010900310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1489,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2590 0xee302000cc92b97098614d592c99ead09b2abacf6c306f1dbc38a8f0390e3e4a7c101f0bbefb1a77dfae581b939a0c597f722ad8ff4e10bb9dad1cb0aa7bdb8cb08f0f7b29103b7e9e89902fafd90db0287f2d88f55000601b301e5e9df27fdfdeb14d5f9f70ae9fce905db91fd02f9ff9101929d9974ccf325e7c922fed116d7df27000701b301b7fb02000501b3013eed1e89210cc907001a01b301e2010006068001cd2b9b098614dbdca4acc109b5a9f99fef06f3f48c8eeb0391e3a8b5a501f188b1ece37ea2efb8fd39b2e199f322b8878fc50bbdad85970aaae1a89708f3e196b503b8f5e2dd02fbf5dce70288c6d4eb50000501dd014bfdf8fb288adab714dcc3f30aedb5ed05dcfad102faf7b50192cbdd74ccf325f3cd22fed116defb28000701dd01b98702000601dd01811e89210ccd06001a01dd01dd010100000402020729190e0919051f0903010e0000001c0d040f240c18181808010a03030e26000a1489010cd32ba1098614e5caed81df09b9e7ebddf106f798f9d5f50393a2cec9fb01f1fb95c5fd7edeff8ca339ce8b9ced22c8b9f7db0bc2e8d2c90aafd78fc908f7ffeceb03bac7dac302fdaacef90289c4cff551000601b601a28fe5289de5a914e6b2ed0af2cbb305dfd7cf02fcabeb019391c374ccf32685d322fed116e9e527000701b601bad902000601b6019f1e89210cd306001a01b601d501000504a401d302000cd52ba3098614e8efdac8e909bba791f2c706f8a59e98a30393e2b0d0ed01f2a1b6e3db7ef384a88539d7999deb22cdf5c58d0bc4d1ecaf0ab1a987af08f9b4defd03bb8dd7e502fde6f4ff0289eecea354000601ba01ae97b328a493cf14e9d7eb0af4a7f505e0cbf902fce7fd0193a8e574ccf3268bd522fed116edb327000701ba01bb9f02000601ba01a91e89210cd506001a01ba01d201000808af010ecb02000cdb2ba9098614f2dea39e8709bfe584b0c906fbca8bdfad0395a1d6e5c301f3949abcf57faf93fbab39f2c3a0e522dea8ada30bca8db9e10ab69eeee108fdd3b5b303bcdfcfcb02ff9be791028aecc9ad55000501b4014cd2ae9d28b79ec114f3c6e50af9bdbb05e3a8f702fe9cb30193eecb74ccf3269ddb22fed116f89d0cf5ef0683e703bcf131000502e5013fc71e89210cdb07001a01b401ca01000602e501e52bb30986158396c781b909c7a1c397f7078187c2ab930397e0c187fd01f4d3c0d1cb018093ae86953aa089a5db22f9d2b09d0bd39bbadf0abeb8c5df0984dbf08d03bfbdc1f50381c9a5af028cbec19351000501b1014d8ed4a328d785ff1583ffdb0b828c8505e7eec90380c98d0194e2f574ccf326bbe522fed1178aa32800070ae601bfcf0200050ae6013ff91e89210ce507001a01b101bd01000502df01a502000cf92bc7098609d69ac0e6d3078c82afc2df039cde95ccf101f7d28cfaf70181dbe29be93afb95afc723b0a6b6910be5b7bcdb0aceebf3db0992ece5c103c4f9a6c90386a4a1eb028fe2b0df4f000601ae0187a0af26e9bde907000901ae0188e49703000501ae0196cbc974e7eb26f7f922fed117aeaf0acfa10683e703ab9918000b01ae01f901001a01ae01a40100050897010cff2bcd098609dad8b3a4d5078fa79d89e9039e9dbbe1c701f8c4f0d491018297f1ef8f3b96bfb2c123c0d99ea70beaf38a8d0ad3e1db8d09978bbbf703c6cb9eaf0387d993fd0290e0abe94c000601b101abb79926fbbd8f07000901b1018b90f103000601b10191af759dfd2789ff22fed117b9990ad4970683e703acdf17000a01b1010cff02001a01b1019d010100000e9902000d832bd1098609ddd6ffce810791bfe68ec5039f9cffefab01f991b38fcd0182bffca6d33ba8dbb4bd23cbd0b98b0beec5bdd90ad785cad90999f5a09b03c7d798f30388d1e0890291b4a8c555000601b101c3c6b52787bcd307000901b1018cd9ad03000601b101bff375c28927968322fed117c0b50ad7bb0683e703ade317000b01b1018301001a01b10198010200000e9702000d852bd3098609df96a5e2d70792cc8ad0f3039fdce1f69d01f9b7d4adab0182d481c2b53bb1e9b5bb23d18c86bd0bf0aed7bf0ad8d7c2bf099baa92ad03c89d969503898e868f0291dea6f355000501af014ecfce83278dbcb508000901af018dbdcb03000501af0197d79575d48f279c8522fed117c4830ad98d0683e703aea518000901af01200d8503001901af010e9602000901af01fb02000d9d2beb0986079fdfc0ed9b03a5d9fac8f501fd82e392930184c4c08fcd3c9f91c1a32492d7a7950c869d8d870aecaee08709aca4ec8503cee4f5ad038ee1ced70295d6939b0196a7909f4fe0a9ab27d5b9cd56000901ae0196f0b303000501ae0199eead77acd727e49d09000701ae01ece50683e703b4bd08000b01ae019d01001a01ae01fa01020000010700810df702000da12bef098607a1f889f1f703a6d9bed6d901fdcfa5cdcf0184eccac7913cb1adc39f249dcec1f90c89efc0d30aefd2cfd309af8ed0a903cff0eff1038fda9ae301efe9a9d57ec1d8d957000501aa01e1b99103000901aa0198b8ef03000601aa019cf177d0e327f0a108000701aa01f0890683e703b5c108000b01aa01a101001a01aa01f601000503e301f502000da32bf1098607a384aeb4a503a799a0ddcb01fdf5c6ebad018580cfe2f33cbabbc49d24a38a8fab0c8bd8dab90af1a4c7b909b0c3c2bb03d0b6ed93039096c0e901f08dc0bf7ed4e3cb4692a19727e7b8f31390ceef0a82cdf105999d8d02dde6d9019ab49374ccf327f6a322fed114ff970af1db0683e703b68301d2bf6ea13a951e891f0da3018a001a019e01f401000504e3010dad2bfb098603a9d88b808501ffb4ed80830185e4e9eddd3ce881c99324beb492a50c94e6dbb70af9be9eb72c0006019b01d394dfbd040006019b01acc1db83040009019b01bdd2810dd581bd07a8e6b103d1f9b7019ba8bd0185ea875ab9892894ad188c9b200007019b01d3a7020005019b0142e122f31d0dad07001a019b01e9010100000ddd02000db92c87098602819ab4b2b70186dd8994a93d9ed5cf8724df99e2d10c9fddf69b0b83a9ed9b2f0007019b01b8cf89030007019b01dce1b7030009019b01d4c5bd03000a019b019c9b019cb4890186e2ab5ab98928b8b918a1ef130007019b01d6cb020006019b019d22f31c0db906001a019b01dc010005019b01db02000dbb2c8909860281c0d5d0950186f18eb08b3da7e3d08524e4d5b0830ca1c790810b84fbe581290006018f01d6feccab040006018f01adf6cd95040009018f01d8ae87030009018f01d5e281019ccbab0186f6b15ab98928bebb18a5bd140007018f01d791020006018f01a722f31c0dbb06001a018f01da010200000dd102000dc52c9309863dd5a9d4fb24ffffb2fd0caad590ff0b8d95bbff089c91f1d903d9dcbed502dedba5f301aef7e7eb5fd38aab328d85b519ebb8f90dd581bd06b09aa503d8beff019dbfd50187dacf5ab98928dcc518b7c30cf5ef06ffdd03d9ef01f4a57ffb43d922f31a0dc50bd10a830983038101e701a5694d372321150f0b07050301130dd001020192003b0101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1489,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block65 (.nil))
      30 2409 0xfff02000be72ab5098620ac87dcb0c513b484d183c308e98ddf81cd06bc81c5d6c102f8af9fd5ef01e1e99380a976a4e5b0f735e296e7d920a1a7a4cf0ae0b7e1c509d78ecac508abd7d99f039d84ee9702e3f2c8b501f7e9a8c170d2e3ef4796f4f125c6a1a513b4e5d90a95c7c705aecdf302e2fc9f0189a9976ac2b523c0e722fed115a6f109d7bf0683e7039d950190000601b901831e89220be706001a01b901fe01000511f1010bf32ac1098620ccf8a3f7a913c7e1e2adff08f289c3fdd106c2cba0e4d502fbadebff9b01e3cedab2dd779d84d7c33698eaedcd20c28cf4fb0aebaefca909e0fa99a908b495868b03a0a8dde302e6dcacd901f9e59ed557000501e30147dfa2c525ecb78913c8c3cd0a9ff2d305b487ef02e5e58b018ab4e36baed923e4f322fed115bcc509e1ab0683e703a0b931000601e301bf1e89220bf306001a01e301e90101000022010c45040604010132110401010e00000003110202090f0344190c180701050e26000a0da5010bfb2ac9098620e2edfea6c113d4f598caa708f886dcd0a906c6fcb2ee8d02fdacf49ae301e4e7dfa9d577ed99c6cb36bda2f1c520d7fbaac30af2d3e3c109e7c1f8c108b9e8ced303a2c0d2eb02e8cdc4f101fb8d988d57000601bc018fc0fd2685f0a113d5d7c50aa6e4db05b7d99702e7d5d3018b91eb6bf6f123fcfb22fed115cafd09e7f30683e703a2d130000501bc013be71e89220bfb07001a01bc01db010100000fc702000c872ad509862183dec5eda513e8d2a9f4e3098182c1ccad06cdc68dfca10380abc0c48f01e6cda6dc8978e5b8ed9736f3f6f7b920f8e0faef0afdcafea509f1adc7a508c2a5fbbf03a5e4c2b702ebb7a99501fd898ea160000601bc01d7eed126ac868513e9b5b90ab18fe705bd939302eabebf018c9db76ce39524a18722fed115e0d109f1df0683e703a5f530000601bc01a31e89220c8706001a01bc01c601000501bc01bd02000c8d2adb0986219496e9d0d713f2c0f2ca810985c0b48aaf06d0eafbc3ab0381eae6d8e501e7c08ab5a379a1c8c0bd378fa0fab3218993e3850b8386cbd709f6a3aed708c6c4d1f503a7b6ba9d02ecec9ba701fe8789ab5a000501b60148fc85bb26bf90f713f3a4b30ab6a5ad05bff09102ebf2f5018ce39d6d99a724b38d22fed115ebbb09f6d50683e703a7c731000601b601c11e89220c8d06001a01b601bc01000501b601b702000c912adf098613f98acdd8950988bf80b3db06d383c4c8870382eaaae6c901e88cccf0df79c9d2f88137a1bcfcaf21948afde90b86d8ffa309f9c79ea308c9aeb69903a8c2b4e102ede4e7b301fedb868754000601b6019494d726cbedc313f9eeaf0ab9deb105c1d8e502eceb99018d91e16dbdb324bf9122fed115f2d709f9f90683e703a8d330000601b601d51e89210c9106001a01b601b601000501b601ad02000c972ae509861482f996adb3098cfcf2f1dd06d6a8b28f910384a9d0fb9f01e8ffb0c9f97a85e2cba737bce6ffa921a4bde5ff0b8c94ccd509febd85d508cdcd8ccf03aa94acc702ef99d9c501ffd9819154000601b601b8abc126def8b51483dda90abef3f705c4b5e302ee9fcf018dd7c76df3c524d19722fed115fdc109fe29000507bb01aaa502000501b6013cf31e89210c9707001a01b601ac01000501b601a102000c9f2aed098614908cccc9db0992fa8bc4b506dad9c498c90386a8d996e701ea98b5c0f17ad5f7baaf37e19f83a121baac9bc70b93b9b3ed0a8584e4ed08d3a0d59703acaca1cf02f18af1dd028180fac954000501b60149e8c9f926f8b1cd1490f1a10ac5e5ff05c8878b02f09097018eb4cf74ccf324e99f22fed1168bf90a85b70683e703acbd31000601b6019b1e89210c9f06001a01b601a001000501b6019b02000ca32af109861496d6a7d7ef0995f8d7ede106dcf28d9da50387a89da4cb01eae4f7fcad7afe81f1f337f3bb859d21c5a3b6ab0b978be7b90a88a8d4b908d68ab9bb03adb89c9302f283bde90281d4f7a554000601b60180d99527858e991497bb9d0ac99f8305c9efdf02f188bb018ee39374ccf324f5a322fed11693950a88db0683e703adc930000601b601af1e89210ca306001a01b6019a01000501b6018f02000cab2af9098614a3e9ddf497099bf5f0c0b906e1a39fa6dd0389a7a5c09301ebfdfcf3a57bce96e0fb3897f3899521db91ebf30b9eb0ced10a8ef0b3d108dbde828303afd0919b02f3f4d6810282fcf0dd54000601b601b0f7cd279ec7b114a4cf950ad0918b05cdc18702f2f983018fc09b74ccf3258dab22fed116a1cd0a8fa30683e703afe130000601b601d71e89210cab06001a01b6018e010200000f8902000caf2afd098614aab3b982ab099ef4bce9e506e3bbe8abb9038aa6e9cdf701eccabfaee17bf6a198bf38aa8f8b9121e68986d70ba283829d0a9294a39d08dec7e6a703b0dc8bdf02f4eda28d0283d0edb95a000501e3014ac986e927aba3fd14ab99910ad3ca8f05cfa9db02f3f1a7018feedf74ccf32599af22fed116a8e90a92c70683e703b0ed31000501e3013deb1e89210caf07001901e3010f8801020000180b190c081c080b023307020303040301021200000011030b12181810020113221101050101102d000a04a3010cbd2b8b098614c1b5b7f3f109a9afc7fabf06eb91e7fbfb038de597fe9501eed6a7fef37d82c5daed38e9f19283228caaa4b50baee3b6e70a9dd1e9e708e8ba85a503b4c5f8cd02f893acb70285f6e1fb51000601b6019dbc8b27d7e88714c29c830adfd1dd05d5d88102f796a5019191cd74ccf325c3bd22fed116c28b27000701b601b4d702000601b601b11e89210cbd06001a01b601f3010100000eef02000cc12b8f098614c7ff93828509acae94a3eb06edaab180d7038ee4dc8bf901efa2eabaaf7daad092b138fc8d93ff2297a1bf990bb2b5eab30aa0f5d9b308eba3e9c903b5d1f39102f98bf8c30286caded75a000601b301b5cba727e4c4d314c8e5ff0ae38ae105d7c0d502f88ec90191c09174ccf325cfc122fed116c9a727000701b301b5e302000601b301c51e89210cc106001a01b301ee01020000000cc72b95098614d1eddbd7a309b0ec86e1ed06f0cf9ec7e10390a482a0cf01f095ce93c97de6dfe5d73997b796f922a7d4a7af0bb7f1b7e50aa5ebc0e508efc2bfff03b7a3eaf702fac0ead50287c8d9e10196a7909f4bd9e29127f7cfc514d2d4f90ae8a0a705da9dd302f9c2ff019285f774ccf325e1c722fed116d4910cf5ef0683e703b7b501d2bf6ea13ee31e89210cc70bd10a830983038101e701a5694d372321150f0b07050301130ee5010101b600390101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1489,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xeef0200050601e70100050601e50100050601df0100051e01d70201010807211871040231020c0801010110050200000ed51900051b01cd02080f0c0e14082c182c050a050ecb020300000ebf1600050601a701000506019f01000506019b020100000e970700051f01fd0213242b010201010e0208180c0b020e050dfb020300000df71a00050601f50100050601eb0100050601df0100050601dd020100000dd102010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1489,2,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block67 (.nil))
      30 161 0x10a302070b05022e1a13021b090801060c02080102120510a1020300001097022903011b2702020233020d0201072e0005220110810200050601eb0100051c01dd023c18180f0101070e081c040a070210000546010fc90200050601bf0100050601b90100050601af0100050601a301000506019b01000506018f020100000f89020100000ef50206013f02062c05060601040601010e05021f00390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1489,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 191 0xef10200050601e70100050601e50100050601df0100051c01d7020b38310203160d0d090a010103010e050200000ed51700051d01cd020d041c1a24060d1218080d040c050ecb020300000ebf1800050601a701000506019f01000506019b020100000e990700053801fd0213030219480c0b010d0802030e090e050dfb1400051901f902070a0836130232090503060101010e050df7020300000df71a00050601eb0100050601df0100050601dd020100000dd302010900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block69 (.nil))
      30 174 0x10a30201b60a060c053001050503040502010e0510a1020300001097020e0b030d010a20230201011702170a0404082f0005740110810200050601eb0100052401dd02220e061218150312020201012e01010904070201010116050200000fc91f00050601bf0100050601b90100050601af0100050601a301000506019d010005060191020100000f8b020100000ef50204040320020d1913020201181809050901011205022300390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block58 (.cons rankEight1155Head1283component_01Block52 (.cons rankEight1155Head1283component_01Block51 (.cons rankEight1155Head1283component_01Block50 (.cons rankEight1155Head1283component_01Block64 (.cons rankEight1155Head1283component_01Block62 (.cons rankEight1155Head1283component_01Block60 (.nil))))))))
      27 704 0x1070081000bdb2aad098620969bb7faa513a6f6eeafe308e3938fa1ad06b7d2a4e5a102f6b1858b8f01e0d0cfed8975d4f2fc9735bdeeb8b9208bc2a1ef0ad9968ba509d0c9d4a508a39aacb3039aedf1b702e188e49101f6c1f7a17086d98f46cec79d25acf38513a187e50a8b9cbb05aafe9302e093b30188ccb769d691239cdb238ad515919d09cdd30683e70399f10191000501e4013ac71e89220bdb07001901e401108d010100000f132d035e0c0c01012e04080d020e000000201b0d182c0202181011030901010127000d01e601e72ab9098620b797a6d29913badae3fe8f08ec91fef3c106be9ea1aa8502f9b0d4fbeb01e2b6e6978d76cdbbcf9335f4d5a3fd20acb395cb0ae491879909dab8d49908abd7d99f039e92f1b302e3f2c8b501f8bec48570f9c1eb4796f4f125d395f913b4e5d90a95c7c705b0b9ff02e2fc9f0189d8b36ac2b523c0e7238ad515a6f109d7bf0683e7039d95018b000601e601831e89220be706001a01e601f701010000031701180c0c08070402030a33060514000514010304100930031002012f030c020802011011000a01bf010bf32ac5098620d89395aa8d13cebed9ccbb08f590eec5d506c4ea9deee902fcb0a4ecc701e49cfcc19177c684a28f36abbc8fc120cda489a70aef8c838d09e4a7d48d08b495868b03a1b7f1af02e6dcacd901fabb90e971ecaac747dfa2c525f9b8ed13c8c3cd0a9ff2d305b5f5eb02e5e58b018ae4af6baed923e4f3238ad515bcc509e1ab0683e703a0b901d2bf6ea13bbf1e89220bf30bd50a830983038101e701a5694d372321150f0b07050301130fe10101b4001370010fc5020402011f100106020f76033018010e050fc31500051d01b7020404191a170111040101100915030d04070112050fb5020300000fa31e0005060199010005060193020100000f8b0700050601ff0100050601f9020100000eed02010900350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1487,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1793 0x80208101102010103151b030f05010f00050beb0165070403351816022b0202010e02020f00060101011602000a05ef010cf92bc5098609d4c5cff78d078ae6a18281039c979ad2af01f7a7c397e90181c5bbc9b73af183e79923aa9bf18f0be3b3fb850acd82a4850992ece5c103c4abb6d70386a4a1eb028fb3d4814c000601b10187a0af26e2e7b707000901b10188e49703000601b101b1d774e7eb26f7f922f8cf17aeaf0acfa10683e703ab9917000b01b101f901001a01b101a7010100000ea102000cff2bcb098609d982dfdfcb078e8ac69bb7039dd69ff59901f89a93938f018281c0f1d13b8ca990df23bacbf0b90be8eed0930ad1f79f9309978bbbf703c5fd8ab10387d993fd0290b1b9b755000601ae01abb79926f4e3d107000901ae018b90f103000501ae0196f7b1759dfd2789ff22f8cf17b9990ad4970683e703acdf18000a01ae010cff02001a01ae01a001020000000d832bcf098609dc80eaa59f0790a2df81db039ed5ce8cb501f8e6c8bad30182a9c4b78d3b9ec281e323c5c19ad50becc0b3c70ad59ac6c70999f5a09b03c788eced0388d1e089029185a7db52000601ae01c3c6b52780e18d07000901ae018cd9ad03000601ae01a5ed75c28927968322f8cf17c0b50ad7bb0683e703ade317000b01ae018301001a01ae019b010006038901852bd1098609ddbfefc8890791aeebb4ed039f95a5988301f98ce38eb50182bdc699eb3ba7cebaa523cafbefe30beea9a5a10ad6ec9aa1099baa92ad03c7cede8b03898e868f0291af9eed01968da4c14ecfce832786dfeb58000901db018dbdcb03000501db0197bd8b75d48f279c8522f8cf17c4830ad98d0683e703aea518000901db01200d8503001901db010e99010100000c0f020113351601230c01040907031500070392010b03050303010117011d13172a050212030201011415000b02fa019d2be90986079ec0809ac503a591baa3ab01fcd7a2fbcd0184addbbad33c94e3e0bd248cbbed8b0c8493f9d90aeac086d909aca4ec8503ce95acf3038ee1ced701efa0fc817e85e9ab49000501a701ced0d303000901a70196f0b303000501a70199d3f377acd727e49d09000701a701ece50683e703b4bd08000b01a7019d01001a01a701fd01000605ed01a12bed098607a0d89980e903a690e8bac701fda3d8a3910184d5df808f3ca6fcd1c12497b197a70c87e5dd8d0aede3ae8d09af8ed0a903cfa18faf038fda9ae301efe9a9d57eabf8c749000501d301dace8f03000901d30198b8ef03000601d30182af74b8ed27f0a108000701d301f0890683e703b5c108000b01d301a101001a01d301f901010000115f01030c1110020d0507010c00000005071001371305181701100102010201010127000c05e801a32bef098607a1e4a5b3fb03a6d0bfc69501fdc9f2f6f30184e9e0e2ed3cb0898a83249cebecb50c89cecee70aefb581e709b0c3c2bb03cfe780cd039096c0e901f08dc0bf7ebf8095468699c927e0cced138da9f10a80f1af05999d8d02ddaac7019a99cd74b8ed27f6a322f8cf14fbc90af1db0683e703b68301d2bf6ea13a8b1e891f0da30186001a01a701f7010100000ded02000dad2bf9098607a7a0e3b3d503a98ef3809b01ff88f899dd0185cde9d0c33cddc7a4cd24b89195fb0c92db87a90af7cda4a93b000601cc01d2c4b6e304000601cc01acc1db8304000901cc01b9a19f03000901cc01d1a9a9019b8de30185ea875ab9892894ad188c9b14000701cc01d3a702000501cc0142e122ed1e0dad07001a01cc01ec010200001504021b1e1b03050301010140040501100000001405041911070513120202010124180d102a000b02ec01b92c85098603ac8cfdc5ef0280ee9890a90186c5f4a0f73d9491f7d924d8f194cf0c9dd0b1c50b81b79ac52b0006019801d5e7de97040007019801dce1b7030009019801d090e3030009019801d4cbc5019c99970186e2ab5ab98928b8b918a1ef140007019801d6cb0200060198019d22ed1d0db906001a019801df01000502e0010dbb2c870986028194b2e48b0186d9f683d53d9d9eb09b24deabe9dd0c9fb9a39f0b8388ee9f26000601c801d6adcfb504000601c801adf6cd9504000901c801d3f8d903000901c801d5919f019cb0b50186f6b15ab98928bebb18a5bd14000701c801d79102000601c801a722ed1c0dbb06001a01c801dd010100001e0e0103090f18180e010403010115031502010b0c02160000000b1a122c02020102020118111502020103031232000a0199010dc52c9109860187bdfef1ab3dcadccae524f9d193a30ca8c5dbe10b8ba190e1089adcffc703d98b85cb02de9effed01aef7e7eb5fc2d1b53284b6eb19e780a70dd2d4e306af8dfb03d7ede1019da4cb0187dacf5ab98928dcc518b7c30cf5ef06fec303d9ef01f3fb7fe543d922ed1b0dc50bcf0a830983038101e701a5694d372321150f0b07050301130dd30101018f00270101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block73 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1487,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block72 (.nil))
      26 2276 0xc9f2aeb0986148cd1d98e850991b0e2d7eb06d9c5f384d70385e5cbc7f901e9f093deaf7ac0ebeeb137d7d3f7ff21b4cbfb990b91c3feb30a83a7edb308d3a0d59703abe2cf9102f18af1dd0280d4e2d752000501e50149e8c9f926f1d8d31490f1a10ac5e5ff05c78cd502f09097018e9c9174b8ed24e99f22f8cf168bf90a85b70683e703acbd31000601e5019b1e89210c9f06001a01e501a3010100000603011b0f0207185418091b1f0a0214000514010104041912062a03020c0d13030e07061011000f0dd701a32aef098614939aa3c0f10994aeed9dbf06dbde8beafb0386e4f9df9501eabcc985f37ae8efb3ed37e9ece98321bfc1a5b50b9595e1e70a86cb94e708d68ab9bb03aceeb1cd02f283bde90281a8d0fb50000601b30180d99526feb3871497bb9d0ac99f8305c8f58102f188bb018ecacd74b8ed24f5a322f8cf1693950a88db0683e703adc930000601b301af1e89210ca306001a01b3019d010006039801ab2af7098614a0abb8a6c9099aab82a8e706e08ebdb7c30388e3d68dcd01ebd5b3d4fb7bb8f6bee5388e9ecb8b21d5abf9ed0b9cb9a8cf0a8d91e3cf08dbde828303af85f6c502f3f4d6810282d0adc350000601e501b0f7cd2797e7ef14a4cf950ad0918b05ccc5d902f2f983018fa7c574b8ed258dab22f8cf16a1cd0a8fa30683e703afe130000601e501d71e89210cab06001a01e50191010100001204010101200208100e13020231020a0304051800050acf010301021a0b01160e5d16030119240a031011000a0ee6010caf2afb098614a6f482d9b5099da98ceebb06e2a6d69de70389e384a4e901eca1e8fcbf7be0fa84a138a0b7bc8f21e0a1a4890ba08b8c830a90b58b8308dec7e6a703b091d98102f4eda28d0283a49be751000501b3014ac986e927a4c2a314ab99910ad3ca8f05ceae8502f3f1a7018fd68174b8ed2599af22f8cf16a8e90a92c70683e703b0ed31000501b3013deb1e89210caf07001901b3010f8b02000601b301bd2b89098614bdf2878baf09a7e2b1e2a106e9fbad83e5038da0e5f68b01eeada3c6ed7ced86b7b338e08ec7dd2286bbf7eb0bace9a7f90a9bf0d4f908e8ba85a503b3faf1d302f893acb70285c9dde550000601b3019dbc8b27d0fed914c29c830adfd1dd05d4db9f02f796a50190f8d374b8ed25c3bd22f8cf16c28b27000701b301b4d702000601b301b11e89210cbd06001a01b301f701010000000cc12b8d098614c4bad1be9b09aae0bca7f506ec93c5ea89038ea0948da701eef9d8eeb17d9589fcef38f2a7b8e12291b1a2870bb0bb8bad0a9f93fcad08eba3e9c903b586d48f02f98bf8c302869dcc8957000601b601b5cba727ddd98d14c8e5ff0ae38ae105d6c3cb02f88ec90191a78f74b8ed25cfc122f8cf16c9a727000701b601b5e302000601b601c51e89210cc106001a01b601f1010005099001e902000cc72b93098614cea7c18abd09af9dcc90b306efb7eb83bf038fdf99b09101efeca8e9d77dd18fa589398dcce2a722a1e1a1b10bb5f5e0bb0aa488f7bb08efc2bfff03b6d8a7e902fac0ead502879bb1bf54000601b601d9e29127f0e0db14d2d4f90ae8a0a705d9a08d02f9c2ff0191ece974b8ed25e1c722f8cf16d49127000801b601b501000601b601e31e89210cc706001a01b601e8010005038601e702000cc92b95098614d1cbe6a3f309b0dcd1b39d06f0c3f7b6d103909ef0bbdf01f092c3bdb97de59187e73996d99ae922a79bf6bf0bb7ded2950aa5dacb9508f0f7b29103b79e998702fafd90db0287c5a8d154000601d001e5e9df27f78df514d5f9f70ae9fce905da94a302f9ff910192848774b8ed25e7c922f8cf16d7df27000701d001b7fb02000501d0013eed1e89210cc907001a01d001e601020000310b010c0c0c11040219090f11020101030112180007039a010ee102000ccd2b99098614d894b0d6df09b3dadbf8f106f2dc909cf503919e9ed2fb01f0def8e4fd7e8d94cda339a8f28bed22b291a0db0bbbb0b5c90aa8fdf2c908f3e196b503b8a9fbc302fbf5dce702889996f555000501b6014bfdf8fb2883e8a914dcc3f30aedb5ed05dbfccf02faf7b50192b2c374b8ed25f3cd22f8cf16defb28000701b601b98702000601b601811e89210ccd06001a01b601e0010200000ed902000cd32b9f098614e281a0a38109b897ebe1af06f680b5b6ab0392dda3f5e501f1d1c8e0a37ec999f5bd39c497b5b322c2c1a0850bc0eb8ad70aadf2edd708f7ffeceb03b9fbcf9d02fdaacef9028996fcab5a000601e701a28fe52896eff714e6b2ed0af2cbb305ded99102fcabeb0192f89d74b8ed2685d322f8cf16e9e527000701e701bad902000601e7019f1e89210cd306001a01e701d80102000012090236120f0203051817080e040e000000110b01020301040c090c0c0c1e03021918160201142c000501010701b90100000cd52ba1098614e5a5c5bcb709b9d6f1849906f78cc1e9bd03939cfb81b301f1f7e3b4857edd9bd89b39cda3edf522c7fbf5930bc2d3fcb10aafc4c1b108f9b4defd03bac1c0bb02fde6f4ff0289c0f3bd53000601b701ae97b3289d9d9114e9d7eb0af4a7f505dfcda702fce7fd01938fbb74b8ed268bd522f8cf16edb30cf5ef0683e703bb9f01d2bf6ea13fa91e89210cd53c001a01b701d50101000001070081000cdb2ba7098614ef92b588d909be9480ecd706fab0e782f30394dc80a49d01f2eab3afab7f99a180b539e8c997bb22d8abf4bd0bc88ed1bf0ab4b9bcbf08fdd3b5b303bc93949502ff9be791028abed8f35b000501b6014cd2ae9d28b0a4df14f3c6e50af9bdbb05e2a9e902fe9cb30193d59574b8ed269ddb22f8cf16f89d28000701b601bcf102000601b601c71e89210cdb06001a01b601cd010100000ec102000ce52bb1098614ffc7ef87e709c5cf9b9ae906ffeda582cd03979ab3dea301f4a9b8d2957ffda9ee8b3a9687b28522f3d19e830bd19b8a810abcd1df810984dbf08d03bef0caab0381c9a5af028c90accd01968da4c14d8ed4a328d086e11583ffdb0b828c8505e6eed70380c98d0194c9ab74b8ed26bbe522f8cf178aa30cf5ef06fec303bfcf01f3fb7fe53ff91e89210ce50bcf0a830983038101e701a5694d372321150f0b07050301130ec0010201b900310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1487,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0xef30200050601eb0100050601e70100051b01e3021c0d5e19050b020304010a050ee1020300000edb1600051e01d702042a2e04100502010a0e11070d040701101300052001cf0100050601c30100051a01a9020f2f0c04020402310805020a0c050200000ea115000506019d020100000e9b0700051e01ff0223012a0618040d05010f0819010d08041200061e01fb0100051e01f90203041b141c1601012706031303010101101300052201ed0100052201e1022101010f0a142b0206010b22030309080201010114050200000ddf020100000dd5020906020418031818640d0403090b1c0b010d1205023900430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1487,2,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block74 (.nil))
      31 167 0x10af0200050601a701000506019b0201000010850700053701ef0202010400051301030101012508020122030802015002030201020102010101230e2e2605060226050fed020300000fe12900050601cd0100050601c30100050601bb0100050601b30100050601a50100051e019f021b12371502170d0a02010d040401020110050200000f93020100000f8d02040224054f120b1408050200000ef9020131003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1487,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 247 0xef30200050601eb0100050601e90100052101e3020d040f2808100b06072e01010710010110050ee1020300000edb1c00052001d7020404290a061211050117130709050601031300072601cf0100050601c30100052001a9020d041123032d0102300904010601010101011400052c010ea302000506019d020100000e9b0700052001ff0202040401011906121858100904111a080910121500051e01fb0100051e01f902180710080950290601180f0801050a0a101300051c01ef0100051c01e10212070b1f321c1f020602030201020e050200000ddf020100000dd5021b3523060e0c051403060a0a0c05022d00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block76 (.nil))
      31 180 0x10af0200050601a701000506019b0201000010850700052501ef021a03010230180d03010f1015080804030201010114050fed1a00052d01e10100050601cd0100050601c30100052101bd022e25150101131b02010a06010501010110050fbb020300000fb31c00050601a701000522019f02360b061108301301010101010d0b1107090e010114050200000f93020100000f8d0204292f06021b0d0b0905060201020e050200000ef902013b003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1483,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2475 0xccd2b95098614d184c9ab9b09b0bca1aaf506f0ac98b9890390948b8ea701f08c86d5b17de1def5ef399593efe122a6a5c3870bb7b796ad0aa5b787ad08f3e196b503b792ad8f02fbf5dce70287be9b8952000501b6014bfdf8fb27f6848d14dcc3f30aedb5ed05da80cb02faf7b50192808f7490e125f3cd22eccb16defb0cf5ef0683e703b9873100050787013f811e89210ccd07001a01b601e7010100000edf02000cd32b9b098614daee86e5c509b4f7ebe8ab06f3cfacf7970391d2cecdb901f0feaf94ef7e9dcfc7f139b0afe6bf22b6cff0d90bbceffaf30aaaaaa9f308f7ffeceb03b8e3b8d102fdaacef90288bbd5975a000601b601a28fe52889859314e6b2ed0af2cbb305dcdc9502fcabeb0192c5d17490e12685d322eccb16e9e527000701b601bad902000601b6019f1e89210cd306001a01b601de010200000edd02000cd52b9d098614de919ba3d309b6b6afa7bd06f4db898bf10392928fe2bf01f1a4bcd4d97eb1cab8c739b9b98e8922bc88d59f0bbed89cb50aabfbb5b508f9b4defd03b9a991e702fde6f4ff0288e5bdf15a000601ba01ae97b3288fb09514e9d7eb0af4a7f505ddd08302fce7fd0192dce77490e1268bd522eccb16edb327000701ba01bb9f02000601ba01a91e89210cd506001a01ba01dc0102030007049b01d502000cdb2ba3098614e7fad8ddfd09baf1f9e4f306f7fe9dc9ff0393d0d3a1d101f296e594977eedbb8ac939d4d584e722ccb382f10bc49180fb0ab0eed7fb08fdd3b5b303bafa9da902ff9be7910289e2f7ff54000501b3014cd2ae9d28a2b19b14f3c6e50af9bdbb05e0abcd02fe9cb30193a2a97490e1269ddb22eccb16f89d28000701b301bcf102000601b301c71e89210cdb06001a01b301d40100050496010ce52bad098614f8aabf94c309c2aacba0cd06fdb8eab1c103968e998aef01f3d5a8d3a97fd1a1bdf73a8283cad922e7cef9cf0bcd9aa8c50ab98491c50984dbf08d03bdd6db970381c9a5af028bb483c151000501ae014d8ed4a328c288a51583ffdb0b828c8505e4eef30380c98d019496977490e126bbe522eccb178aa328000708b601bfcf02000508b6013ff91e89210ce507001a01ae01c701000505eb010cf92bc1098609d19bee98810788ae8480c5039b89a4ddab01f6d2afd1cd018198eea4d33adce0d6bd239e86e78b0bdfacf7d90ac9af84d90992ece5c103c38fd6f30386a4a1eb028ed69ac54c000601b50187a0af26d5bad307000901b50188e49703000501b50195fdf374e7eb26f7f922eccb17aeaf0acfa10683e703ab9918000b01b501f901001a01b501ad0100080788010ea702000cff2bc7098609d5d7b8d5b7078bd198bed3039cc7e89cbd01f7c4d8918b0181d4def6d53af7fccd9b23aeb194dd0be4e5dc9f0acea2a79f09978bbbf703c4e0e2b50387d993fd028fd3d4d350000601ae01abb79926e7b0d507000901ae018b90f103000601ae01c3b5759dfd2789ff22eccb17b9990ad4970683e703acdf17000a01ae010cff02001a01ae01a60100050ca7010d832bcb098609d8d4bfd3db078de8d0e887039dc6eac6c901f890f390df0181fcd4d8813b8a8f9caf23b9a2dde90be8b69fa30ad1c4bea30999f5a09b03c5ec94e10388d1e0890290a7a6874c000601da01c3c6b526f3aa8107000901da018cd9ad03000501da0196f1e175c28927968322eccb17c0b50ad7bb0683e703ade318000b01da018301001a01da01a101010000690a02020118180f0912030317160319100000001f2b03072f19170d0204030201010e28000b05d401852bcd098609da938392ed078ef4acfce1039e86abdbcf01f8b780d0c9018290cfc8d73b9398c3f923bedbc2af0bea9ec0e50ad395c9e5099baa92ad03c6b1edf703898e868f0290d18ee10195d9cd854ecfce8326f9a6d758000901a7018dbdcb03000501a7019788f775d48f279c8522eccb17c4830ad98d0683e703aea518000901a701200d8503001a01a7019f01000601a7019d2be50986079c80fef59903a480b9d89701fc80a2cec10184809290df3c80889ef1248084f8f70c8081d2fd0ae6e2d3fd09aca4ec8503ccf69bff038ee1ced701efa0fc817ddab69745ee8aad27c0fedf1386dff509fdb8ab0596f0b302dcb2a301999eff7490e127e49d22eccb14f4ad0aece50683e703b4bd01d2bf6ea139f71e891f0d9d0186001901a4010e8302000604a301a12be90986079e98b79ecd03a4ffbc82a301fcccbdce950184a887f28b3c929aee85248af6c2830c83d296810aea84eb8131000701ab0181ceab03000701ab01a6d4cf03000901ab0199d8870d99d2d907000501ab01cce8810199cdab0184f1e35ab98927f0a117f6c714000801ab018301000601ab01a522e11e0da106001a01ab01ff01000905bb01fd02000da32beb0986079fa493b3a703a5befd97a901fcf2cb8dff0184bc82e2e13c9ba495cf2490afa6c90c85bab7c30aebd5f6c335000601d401cec7a7c104000601d401abc0c0ad04000901d4019dbed503000901d401cdadc30199e4c1018585e95ab98927f6a317fa9514000701d401d0c902000601d401af22e11e0da306001a01d401fc0102000018090f0c0c23083507020303010302020101120000002102193010010101181805040c020502102c000a0580010dad2bf5098607a4dee09ae903a7fcc380c701feb18ecd9101859fe9968f3cc8d2dbc124abcb9da70c8ec3df8d0af3ebb08d320006019e01d1a3e5af040006019e01acc1db83040009019e01b0bfdb030009019e01d0898d019ad8af0185ea875ab9892894ad188c9b140007019e01d3a7020005019e0142e122e11e0dad07001a019e01f1010006019e01b92c81098603aaf9c9feeb028095dfcc8d018697caba933cff8ac8fd24cc9ff8cb0c99b5a8990afdd1f5992b0006019e01d4c5fcb3040007019e01dce1b7030009019e01c7a7af03000a019e01aa99019be3b30186e2ab5ab98928b8b918a1ef130007019e01d6cb020006019e019d22e11d0db906001a019e01e501010000000dbb2c83098603abb98b93f10280bbed8bf70186abc5aae93d8893f0c724d1d8dd910c9b9dc9db0affa380db320006019901d58bd5c9040006019901adf6cd95040009019901cb8dfd030009019901d3efdb019bfac90186f6b15ab98928bebb18a5bd140007019901d791020006019901a722e11d0dbb06001a019901e301010000010700810dd902000dc52c8d098601878fabde973db5c2b6b924ecf4d3ef0ca4a6f1a50b87b8baa50897f39ba303d7e893b702dda6b3e101aef7e7eb5fa1dfc931f399d719de8f830dcdfbaf06acf5a703d6cba5019ceeb70187dacf5ab98928dcc518b7c30cf5ef06fc8f03d9ef01f3a77fb943d922e11b0dc50bcb0a830983038101e701a5694d372321150f0b07050301130dd80102019c00370101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1483,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block78 (.nil))
      35 2706 0x1b040301012f01230a0101010c0719030f0b1213000715e10110a102000bdb2aa309861ffad0e090fb1396b0b9d6fd08dbd09a9bf306b290939cff02f3f088ded101df90859f9774f082dfc93590819fe71ff080dff10ad0809ffb09c8a8f6fb08a39aacb303988dd2a902e188e49101f4eecaff6fa6d0d146cec79d258cf09b13a187e50a8b9cbb05a6b4cd02e093b30187d7a969d691239cdb22eccb15919d09cdd30683e70399f10190000501bb013ac71e89220bdb07001a01bb01a001020000108b02000be72aaf0986209bb0acfe8713aa83b4cbd108e4c7af96df06b8d6bc999b02f6ed8fdcf501e0f4d69e9375e7e483cd35c6b98da32090d5bb950adaf1e98709d28fbc8708abd7d99f039bafe9ad02e3f2c8b501f6e9bf9b7098d6f54796f4f125b2f2a713b4e5d90a95c7c705abebe102e2fc9f0188e2ad6ac2b523c0e722eccb15a6f109d7bf0683e7039d950195000601bc01831e89220be706001901bc01108a02000501bc01f502000bf32abb098620bc8ff9eb9313bdd6afc0a508edbec491cb06bf9ce595b702f9ea96db9901e2d9a79d8f76dfc5a7d135fcf0fadf20b1aa96b90ae5e3b29309dbf6819308b495868b039ed280b102e6dcacd901f8e4b3b75a000501bc0147dfa2c525d8f4b313c8c3cd0a9ff2d305b1a2f502e5e58b0189edb16baed923e4f322eccb15bcc509e1ab0683e703a0b931000601bc01bf1e89220bf306001a01bc01f401000508d801e702000bfb2ac3098620d1faad899b13cae381b8dd08f3b8d28e9306c3cbd5e89f02fbe89bafb101e3f1dd9cb777afb0eaa936a196998720c78da8d10aed84b89b09e2baaf9b08b9e8ced303a0e8e58902e8cdc4f101fa8bd69f5a000601bd018fc0fd25f2a0bb13d5d7c50aa6e4db05b4f2ad02e7d5d3018aca896bf6f123fcfb22eccb15cafd09e7f30683e703a2d130000501bd013be71e89220bfb07001a01bd01e6010203000801bd01872acf098620f2d9f9f6a713deb5fcadb108fcafe788ff06ca91fee4bb02fee5a2add501e5d6ae9bb378a7928ead36d7ce86c320e7e283f50af7f681a709eca0f4a708c2a5fbbf03a48afc8d02ebb7a99501fc86cabb56000601bd01d7eed12698a2c713e9b5b90ab18fe705baa9c102eabebf018bd58d6ce39524a18722eccb15e0d109f1df0683e703a5f530000601bd01a31e89220c8706001a01bd01d101000a0bb4018d2ad50986218389e0aced13e89fb9e7db0980ebb1c6b506cdb593a2c90380a3e5ece701e6c8d6daf178e382e0af36f2e9fda120f88cb1c70afdaee5ed09f19496ed08c6c4d1f503a5dc87cf02ecec9ba701fd8484c956000501b90148fc85bb26aba3cd13f3a4b30ab6a5ad05bd858b02ebf2f5018c9acf6d99a724b38d22eccb15ebbb09f6d50683e703a7c731000601b901c11e89220c8d06001a01b901c701000601b901912ad90986218dfef9fbf113eee5e2e3f70983e8b8c4d906cfcccbcbfd0381a2e896f301e794f1dac5798af8c1db3784fcccb52182fdfad30b80ffa8f109f4b6adf108c9aeb69903a6e7b9fb02ede4e7b301fdd7d5fd56000601b3019494d726b7f9d113f9eeaf0ab9deb105beece702eceb99018cc8fb6dbdb324bf9122eccb15f2d709f9f90683e703a8d330000601b301d51e89220c9106001a01b301c101000609f501972adf098613f8cfa09ea10988a483828f06d2efe08a8b0382e1abd68501e8879a9a8379c6e993dd37a098c3932193a8a8a50b86b88db709f9a9d0b708cdcd8ccf03a8b8c5bd02ef99d9c501fed5908b50000601b601b8abc126cafad71483dda90abef3f705c1c8b102ee9fcf018d8ebd7490e124d19722eccb15fdc109fe290005078b01aaa502000501b6013cf31e89210c9707001a01b601b7010100000fab02000c9f2ae709861485dbf296d9098e9e90fed706d79ed0dcf30384dfb0aa9d01e99fd099ab7a96d4d6b537c4bde1bb21a98bbabd0b8dd993bf09ffedfebf08d3a0d59703aacfaa9502f18af1dd01fffcb2f35a000501b60149e8c9f926e4a6df1490f1a10ac5e5ff05c597e902f09097018deb957490e124e99f22eccb168bf90a85b70683e703acbd31000601b6019b1e89210c9f06001a01b601aa01000501b601a502000ca32aeb0986148ca29b92f509919b97fcfb06d9b68986a70385deb2d4a901e9ebeb98ff7abecab7e137d6d0b0cf21b3fd83c90b91a9d6c30a839095c308d68ab9bb03abdadcc102f283bde90280d084a754000601b60180d99526f0fce31497bb9d0ac99f8305c6ffc502f188bb018e99c17490e124f5a322eccb1693950a88db0683e703adc930000601b601af1e89210ca306001a01b601a401000501b6019902000cab2af309861499aeed8bad099795a5f9c306dde4f9d98f0387dcb7a8c101eb84a198a77b8eb5fab937faf5cef721c9e095e10b98cadccb0a89d4c3cb08dbde828303adf1c19902f3f4d6810281f7a78f54000601b601b0f7cd278aa8eb14a4cf950ad0918b05cacefd02f2f983018ef6997490e1258dab22eccb16a1cd0a8fa30683e703afe130000601b601d71e89210cab06001a01b60198010200000f9302000caf2af70986149ff59687c9099a92acf7e706dffcb282c30388dbb9d2cd01ebd0bc97fb7bb6abdbe5388d889e8b21d4d1deed0b9c9b9fcf0a8cf6dacf08dec7e6a703aefcf3c502f4eda28d0282caf8c35a000501b3014ac986e92796feef14ab99910ad3ca8f05ccb6d902f3f1a7018fa4c57490e12599af22eccb16a8e90a92c70683e703b0ed31000501b3013deb1e89210caf07001901b3010f9202000505eb010cbd2b85098614b6eba5baab09a4c885b1e506e7ceb793b9038c9881e5f701eddb9ad6e17cc287f0bf38ccc9b39121fadf9ed70ba8f58a9d0a98aeab9d08e8ba85a503b2e4e3df02f893acb70284efd5b951000601b7019dbc8b27c3abfd14c29c830adfd1dd05d2e1db02f796a50190c6df7490e125c3bd22eccb16c28b27000701b701b4d702000601b701b11e89210cbd06001a01b701fd0101000001070081000cc12b89098614bdb1ceb6c709a7c58cb08906e9e5efbced038d9784908301eea7b5d6b57ce9fdd1eb38dedc82a52285d0e7e30bacc5cda10a9bd0c2a108eba3e9c903b3f0968b02f98bf8c30285c3a6ed5b000601b301b5cba727d0828114c8e5ff0ae38ae105d4c9b702f88ec90190f58b7490e125cfc122eccb16c9a727000701b301b5e302000601b301c51e89210cc106001a01b301f701010000000cc72b8f098614c79b8bf0f109ac80d6edbf06ed8983fafb038ed5c7cf9501ef99de95f37da5eea3ed38f9f7f9832295fb95b50bb1feb1e70aa0c3e4e708efc2bfff03b5c1a1cd02fac0ead50286c0e0fb57000601ce01d9e29127e3838714d2d4f90ae8a0a705d7a58102f9c2ff0191bacd7490e125e1c722eccb16d49127000801ce01b501000601ce01e31e89210cc706001a01ce01ef01010000160101150318270602010412022409041016000701bb010eed02000cc92b91098614cabea0aeff09adbf9aacd106ee94e08fd5038f9588e49b01efbfebd5dd7db9e994c3398381a0cd229bb3f9fb0bb3e6d3a90aa294f0a908f0f7b29103b686fae302fafd90db0286eac9d50195d9cd854be5e9df27e9ae8914d5f9f70ae9fce905d898ef02f9ff910191d1e37490e125e7c922eccb16d7df0cf5ef0683e703b7fb01d2bf6ea13eed1e89210cc90bcb0a830983038101e701a5694d372321150f0b07050301130eec010201b400410101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1483,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 238 0xef90200050601f10100051f01ef020b04061b182f010b1608040e0d010e050eed1400053d01e90100050601e10100050601dd0100050601d50100050601c90100050601af0100051f01a902772c050c0303060f06032f0118010e050ea7020300000ea31a00052201a102051830070f01011815010101020706020203010214050200000e85020100000e812300053b01ff02020102021b2f55240f1124050c050dfd020300000df3021d040201180b0b1a150101012910030102020402010116050200000de73600050601e5020100000ddb02071a032010040d070410280d0c050dd902031a00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block80 (.nil))
      33 119 0x10bb0200050601b70100050601af0201000010a3020f02190f0b333106040502080c0510a102030000108d1e00050601f70100050601e90100050601d30100050601c90100050601c30100050601b90100050601ad0100050601a7010005060199020100000f93020100000eff02010f003f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1483,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 285 0xefb0218074f04050119150101010607040301020212050ef91900052101f10100052101ef02320711180c0a1a1a050703030102010110050eed1600053101e90100050601e10100050601df0100052501d7020a011818150313020101010b0d1502110601010114050ed51a00052501c90100050601af0100051f01a902090106311818131a020c050107010e050ea7020300000ea31a00051a01a10206120434081b053009020d010c050200000e85020100000e811b00053e01ff020101010110090d0a010d0182012f030e0910050dfd020300000df302040f10140414040b02040202020e23090a02030114050200000de73900050601e5020100000ddb020f060402010709300815023115040e050dd902031c00430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block82 (.nil))
      33 157 0x10bb0200050601b70100050601af0201000010a30219020118220e130212200a0707020e0510a102030000108d2000050601f70100050601e90100053601d50201011810081c0b020727091106020e050fd31400051701cb022a1e0816020f0207300a0b040c050fc9020300000fc31800050601b90100050601ad0100050601a701000506019b020100000f95020100000eff02010f003f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block71 (.cons rankEight1155Head1283component_01Block70 (.cons rankEight1155Head1283component_01Block68 (.cons rankEight1155Head1283component_01Block66 (.cons rankEight1155Head1283component_01Block77 (.cons rankEight1155Head1283component_01Block75 (.cons rankEight1155Head1283component_01Block73 (.nil))))))))
      25 2088 0x10ad02000bd12a9d09861feaa6cda2fd138ccaaeaecb08d7969589c506aeee8fba9902f2b287839701de9e849bc174b4a6e3df34f4eedbf11fdfdc83f70acac9abfd09c3b7acfd089c91f1d90396bd8eff02dedba5f301f3f1bc996eede1974692a19724f9f5dd1390ceef0a82cdf105a3d9fb02dde6d9018791ff68fbf322fed122f8cf14ff9709c5b90683e70397930190000601bb01951e89220bd106001a01bb01ac0102000010a50700050de801a109861ff59fc9a2b1139392f8e1b708da949fcf9906b186a8a0bd02f3b1b59ab301deeab9c38574dcaaa99b358787ccf51fead1ae930ace9b8fb109c6dad4b14000060de80197c8f1bb0400070de801c5aabd6f93f0b30700050de80186d0910300090de801a5c2a70300060de801c0bb0200070de801f8cf0200180de8011a01b801a401020300060e9801a709862085d583a1bf139cffe8add908ded1afb7d706b4aacdb9f302f4f0babd9d01dfdd89beab7598afd1b535a2acf6bb1ffb81adbd0ad3d5e4bf09cbcfcfbf4000070e98019ac5950300070e9801c38ff36fcd879d0700050e980199d7df0300090e9801a89ee90300060e980186950200070e9801f8cf0200180e98011a01bb019901010000108302000be72ab3098620a6bff79fdb13b0d9c7c69d08e7cbcf88d306baf397ecdf02f7eec582f101e1c2a9b4f77690baa1e935d8f7c9c7209be1ac910adecb8edb09d5b9c5db08abd7d99f039cbdecc902e3f2c8b501f7bedadf70bfb4f14796f4f125bfe6fb13b4e5d90a95c7c705add7ed02e2fc9f018991c96ac2b523c0e722f8cf15a6f109d7bf0683e7039d950195000601d001831e89220be70bcf0800180af50182010200000c0305310414020e0b2722010c12000708eb010fed02000bf32abf098620c7aaeb9df713c4b3a6dee108f0c5eed9cf06c1bbe29fcb02faeccfc8c501e3a7c9abc37788c4f29d368fc29cd320bcc1aae50ae9c0b8f709dfa3bbf708b495868b039fe193fd02e6dcacd901f9baa5cb5b000501bc0147dfa2c525e5f69713c8c3cd0a9ff2d305b390f102e5e58b018a9cfd6baed923e4f322f8cf15bcc509e1ab0683e703a0b931000601bc01bf1e89220bf306001a01bc01ec01000501bc01df02000bfb2ac7098620dd9ce39cdf13d1c4bbc4b908f6c283e4f706c5ec93ec9302fcebabf6fd01e4c0b3facb77d8cbfd9536b3f3fedb20d2abff9d0af0e3ffdf09e5ea8adf08b9e8ced303a1f8d8f502e8cdc4f101fae282935a000601bc018fc0fd25ffaaff13d5d7c50aa6e4db05b6e1c902e7d5d3018af9f56bf6f123fcfb22f8cf15cafd09e7f30683e703a2d130000501bc013be71e89220bfb07001a01bc01de01000501bc01cb02000c872ad3098620fe87d79afb13e59e9adcfd08ffbca3b5f306ccb4de9eff02ffe9b6bcd101e6a5d3f19778d0d6cdc936eabed1e720f38bfdf10afbd9a9fb09efd480fb08c2a5fbbf03a59c80a902ebb7a99501fcddccff5a000601bc01d7eed126a5ba9b13e9b5b90ab18fe705bc9acd02eabebf018c85a96ce39524a18722f8cf15e0d109f1df0683e703a5f530000601bc01a31e89220c8706001a01bc01ca01000502fc01c102000c8d2ad90986218ebd919a8913ef8b8aa99f0983f9b39eb106cfd983b8b50381a8bbdfbb01e798a3ecbd798cdbf5e33785e3fbad2183bbfd9b0b8193ff8909f4c8fc8908c6c4d1f503a6edd48302ecec9ba701fddbb2b55a000501c00148fc85bb26b8c1e913f3a4b30ab6a5ad05bef78f02ebf2f5018ccb836d99a724b38d22f8cf15ebbb09f6d50683e703a7c731000601c001c11e89220c8d06001a01c001c001020000010700810fbb02000c912add09862199b68d99bd13f5d3d4dc8b0986f7bde48506d1f19c9ed90382a7e9f6d701e7e4d9948179b4dfbb9f3797fcecb1218eb1a7b70b84e5e2bd09f7eca3bd08c9aeb69903a7f9b6bf02ede4e7b301feafa0d964000601b6019494d726c59c9d13f9eeaf0ab9deb105c0dfbb02eceb99018cf9bf6dbdb324bf9122f8cf15f2d709f9f90683e703a8d330000601b601d51e89220c9106001a01b601ba010200000fb102000c972ae3098613ffc0c4a8ad098bb4cdccc306d595c1b88f0383e6ef99c101e8d7a98fa779f0e4e3b937b3a295f7219ee1a6e10b8aa0b7cb09fce19ecb08cdcd8ccf03a9cb8a9902ef99d9c501ffad868f01968da4c149b8abc126d8a3eb1483dda90abef3f705c3bbfd02ee9fcf018dbf996df3c524d19722f8cf15fdc109feef0683e703aaa50190000501fb013cf31e89210c970bcf09001701fb010fb0010204001801011403cb01680b0103010c0933390f130201030e0f000701e90110a102000bd52aa309861ffadef186af1396b8f783e908dbd487c7c706b292fd81a302f3f1ad97ed01df90e7f4db74f0b6b785359098deeb1ff08eec8d0ad084f9af09c8ad94af089efbd5fd03988f86e502dfd3f1ff01f4efb7a36fa781ed46aab0b3258d80cf139798eb0a8686f505a6b6f902dedefd0187d7e5699fff238ad522fed11586b309c8dd0683e703989f0190000601e801a91e89220bd506001a01e801a00102000002312403040422020d02100102010102100000000210061b18100301041815030c0205010203122c000a01bf010bdb2aa90986208b9794e9e113a0a7bfd98708e091fa85c906b5b7eac8ad02f5b0d3acc301e083cbcdf575acc68aab35abc2e1e52080c1d4a30ad5c0c6e109cda2fbe108a39aacb30399e0fecb02e188e49101f5edb2ad6fe0a2c346cec79d25a08bc113a187e50a8b9cbb05a993f702e093b301889dcb69d691239cdb22fed115919d09cdd30683e70399f101d2bf6ea13ac71e89220bdb0bd10a830983038101e701a5694d372321150f0b07050301131095010101b500130101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1481,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2333 0xee302000cd32b99098614d7a4ba86e709b3a7ebebe906f2b6e8d7cd03918da3f9a301f0d4e2af957e87eab18b39a6bbff8522b0d799830bbaf2b3810aa8c6888108f7ffeceb03b897adab02fdaacef902888e81cd55000601b301a28fe528828fe114e6b2ed0af2cbb305dbddd702fcabeb0192acab73fcdb2685d322e6c916e9e527000701b301bad902000601b3019f1e89210cd306001a01b301e201000605ff01d52b9b098614dac78697a109b4e68eb98f06f3c2acdd8b0391ccda938501f0fae9a5837e9be1e8dd39afc3de9322b68f85a50bbcdaacb70aaa96efb708f9b4defd03b8dcfabd02fde6f4ff0288b7e38b50000601e101ae97b32888b9d714e9d7eb0af4a7f505dcd1b102fce7fd0192c3bd73fcdb268bd522e6c916edb327000701e101bb9f02000601e101a91e89210cd506001a01e101df010100000404010a0e16020c1b020201010219082516000511c901191a17042b0506250508080201060e0f000a11e0010cdb2ba1098614e4aeeac8cf09b9a0f6a18106f6e4f8edc503938afce0ab01f1ecfe86cd7ed7c88fd339cadafbbd22c6b6ca8b0bc29298d90aaf89a5d908fdd3b5b303baade1f302ff9be7910289b587c551000501ba014cd2ae9d289bb7b914f3c6e50af9bdbb05dfacbf02fe9cb3019388f373fcdb269ddb22e6c916f89d28000701ba01bcf102000601ba01c71e89210cdb06001a01ba01d701010000010700810ecb02000ce52bab098614f4dbe79af109c0d8a3a3bf06fc9ecd88fb0395c88be19501f3aba0d3f37fbb9da5ed39f881d78322e1cde7b50bcb99f7e70ab79daae70984dbf08d03bd89e3cd0381c9a5af028b85eefb5e000501b1014d8ed4a328bb89871583ffdb0b828c8505e3ef810380c98d0193fccd73fcdb26bbe522e6c9178aa328000706e801bfcf02000506e8013ff91e89210ce507001a01b101ca010005049001b102000cf92bbf098609cfc6fda8bb078791f5bfe7039ac2a9e2e901f6a7e5eebf018182c7d2a13ad2cf8e8f2397fca2890bdda9b6830ac7c5b5830992ece5c103c2c1e7810386a4a1eb028ea7bde74f000601ae0187a0af26cee4a107000901ae0188e49703000501ae0195e48174e7eb26f7f922e6c917aeaf0acfa10683e703ab9918000b01ae01f901001a01ae01b001000506de010cff2bc5098609d481e590ad078ab4c1d0a1039c80ccb08f01f799fad0890181beadf9973aede6abb923a8a3e6ef0be2e1a2a50accb7eba509978bbbf703c492ceb70387d993fd028fa4e2a14c000601b101abb79926e0d79707000901b1018b90f103000601b101a9b7759dfd2789ff22e6c917b9990ad4970683e703acdf17000a01b1010cff02001a01b101a9010100000ea502000d832bc9098609d6feaaaaf9078ccbc9db9d039cffb8e3d301f7e688bbe50181e69ce8bb3afff5e9d523b393bfb30be6b195910acfd9ba910999f5a09b03c59de8db0388d1e089028ff8a59d55000601b101c3c6b526eccebb07000901b1018cd9ad03000601b101d7db75c28927968322e6c917c0b50ad7bb0683e703ade317000b01b1018301001a01b101a401000501b101a302000d852bcb098609d8bcccf89f078dd78de0db039dbeeefdb501f88c8fb1d30181fa94a08d3b88fdc8e323b8cbabd50be8998ec70ad1aaa1c7099baa92ad03c5e3b5ed03898e868f0290a286db0195bfe1a74ecfce8326f2ca8d1383baf709fbdbe9058dbdcb02dbf6910196eeed75d48f279c8522e6c917c4830ad98d0683e703aea501d2bf6ea139ed1e89200d850191001a01a701a201000501a7018702000d9d2be30986079ae1bea2c303a3b7f9b2cd01fbd4e2b7fb0183e9adbbe53bf5dabe8b23f9e9beed0bfdf8bfcf0ae4f3facf35000601a701cca6d3c504000601a701aaf2fd9304000901a7018ddfa90d93b1f707000501a701cb8dcf019984c50184c9d75ab98927e49d17efab14000701a701cef702000601a7019122db1e0d9d06001a01a70186010200000e8302000a832be70986079cf8c6adbf03a4b6e5e69101fca0f0a3d70184919cab893c87e9fca72484d997b10c81c8b2bb0ae895c9bb3b000701a401b1ede903000701a401a6d4cf03000901a40195ab9d03000a01a40198bb0199b2e90184f1e35ab98927f0a117f6c713000801a4018301000601a401a522db1e0da106001901a4010e8202000602cb01a32be90986079e848ab2fd03a4f69bfff301fcc6f799c50184a593e2db3c90f1dbb5248a9183d30c83b0abf10ae9e6b0f131000601a701cdf7bafb04000601a701abc0c0ad04000901a70199919703000901a701ccddf10199c9fb018585e95ab98927f6a317fa9514000701a701d0c902000601a701af22db1e0da306001a01a701ff010100000df502000dad2bf3098607a3bddeceb303a7b3ab80dd01fe8599e6eb018588e8f8f53cbe98b6fb24a5a8a0fd0c8cb88aff0af1fab5ff3b0006019e01d0d3bcd5040006019e01acc1db83040009019e01ac8ef9030009019e01cfb8ff019abdd50185ea875ab9892894ad188c9b140007019e01d3a7020005019e0142e122db1e0dad07001a019e01f401020000000db92bff098603aaaff09ba901ffe9c3a9ff018680b5c6e13cf4c6f1cf24c5f7aac90c97a7e3c30afbdfa2c3320006019e01d3f58bc1040007019e01dce1b7030009019e01c2f2d5030009019e01d2d9c3019bc8c10186e2ab5ab98928b8b918a1ef140007019e01d6cb020006019e019d22db1d0db906001a019e01e7010006019e01bb2c81098603aaefa6b58b02808fca9fed018694acfeb33cfdced0dd24cbaf96eb0c998fdcf90afdb089f92b0006019801d4bad8d3040006019801adf6cd95040009019801c6d8cf030009019801d39ef9019bdfd30186f6b15ab98928bebb18a5bd140007019801d791020006019801a722db1d0dbb06001a019801e501010000000dc52c8b09860281cdeced930186f88294cd3daaf5aca324e6c6b4950ca297bc870b85c48f870896bea99103d796daad02dcea8ddb01aef7e7eb5f91a6d331eacb8d19d9d6b10dcbced506abe8fd03d5fa87019cd3ad0187dacf5ab98928dcc518b7c30cf5ef06faf503d9ef01f2fd7fa343d922db1c0dc50bc90a830983038101e701a5694d372321150f0b07050301130ddb01010000021b1827040203180c0704010b010701010412000000130102322803020101010b0d150101010c040201020201011801cc00090d010dd302010400370101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block85 (.nil))
      33 2699 0x1070081108f02000be72aad09862095e8c7ed9d13a6d8ab8eab08e3859f9de506b7c88eafb902f6acb589f701e0cdecd2e175d3b8f4bf35bd99ef91208b8fc2d70ad985969d09d0bab79d08abd7d99f039ae8e7df02e3f2c8b501f6bef1b97085a7f74796f4f125acb7fd13b4e5d90a95c7c705aaf5db02e2fc9f0188cadf6ac2b523c0e722e6c915a6f109d7bf0683e7039d950194000601bc01831e89220be706001901bc01108e02000508f501f902000bf32ab9098620b6c2c191e113baa7f3f18708ebfaeeedc906be8da6d0ad02f9a8faa4c301e2b29695f576cb85c2ab35f3c8a9e520abdecca30ae3f4eee109da9fa3e108b495868b039e8ab6cb02e6dcacd901f8b9baad5a000501bd0147dfa2c525d2b3c113c8c3cd0a9ff2d305b0abf702e5e58b0189d5cb6baed923e4f322e6c915bcc509e1ab0683e703a0b931000601bd01bf1e89220bf306001a01bd01f801020300070aa2010bfb2ac1098620cca991ffb913c7b2a4b2ef08f1f3f9a2e106c2bbb6e6a502fba6d38bcb01e3cab1edad779ae3a0f33697e7a69d20c1bdfdab0aeb94d4b909e0e2c1b908b9e8ced303a0a0eb9302e8cdc4f101f9e0c0a557000601b9018fc0fd25ebdb9913d5d7c50aa6e4db05b3fadf02e7d5d3018ab2936bf6f123fcfb22e6c915cafd09e7f30683e703a2d130000501b9013be71e89220bfb07001a01b901e901000601b901872acd098620ed838ba3fd13db81ed95cb08fae9c8f2c506c980cf879902fea398a69701e5aedbb0c17892afeedf36ce95e0f120e28d86f70af684acfd09eac7adfd08c2a5fbbf03a3c2b9ff02ebb7a99501fbdb899956000601b901d7eed12691d6dd13e9b5b90ab18fe705b9b0fb02eabebf018bbcff6ce39524a18722e6c915e0d109f1df0683e703a5f530000601b901a31e89220c8706001a01b901d501000608e3018d2ad3098620fdb087f69f13e4e9d1c6f908ffa4b0dab706cca39b97d302ffe1baf3bd01e6a0f0928b78ce9695d536e9acfe9b20f2b4cbdd0afbbc999f09efb9e49f08c6c4d1f503a593a1b502ecec9ba701fcd8add356000501bc0148fc85bb26a4d4bf13f3a4b30ab6a5ad05bc8c8902ebf2f5018c82b56d99a724b38d22e6c915ebbb09f6d50683e703a7c731000601bc01c11e89220c8d06001a01bc01cb010100000fc502000c912ad709862188a3b0ad8b13ebaee9e7ed0982a0f5f58306cebaa3a2cf0380e0a7a78101e6ecfdfde778f68584f936fbbcbcb720fda4a4a10aff8c8c8b09f2dbb38b08c9aeb69903a69ebbd902ede4e7b301fdabf0cf60000601ce019494d726b1a8ab13f9eeaf0ab9deb105bdf3bd02eceb99018cb0d96dbdb324bf9122e6c915f2d709f9f90683e703a8d330000601ce01d51e89220c9106001a01ce01c4010200000804070d1b0d302e01010f0304010101101600070a8d010fbb02000c972add098613f596ce999b0986dbdddcf506d1dcefb38903829ec9f4a701e7df92dfb179b1ebabef3796d3d9e1218dcbe9870b84c3f8ad09f7cde9ad08cdcd8ccf03a7efa38f02ef99d9c501fea9958955000601b601b8abc126c4a68d1483dda90abef3f705c0cecb02ee9fcf018cf68f73fcdb24d19722e6c915fdc109fe290005078601aaa502000501b6013cf31e89210c9707001a01b601ba010200000faf02000c9f2ae509861482a0fedb83098cd4e8928d06d68affc98103849ca2dbaf01e8f7aeb6e97a81c98ab737baf2d69921a3ab9a8f0b8be3de8509fe91878508d3a0d59703aa85d7d702f18af1dd01ffd09b815a000501b30149e8c9f926ddcde51490f1a10ac5e5ff05c49db302f09097018dd2d773fcdb24e99f22e6c9168bf90a85b70683e703acbd31000601b3019b1e89210c9f06001a01b301ae01000608d701a32ae909861488e696fbf7098fd1adacd906d8a287d3fd03859b8f8ef301e9c3bca2c57aa9b7f9db37cd8294b521ae9af2d30b8fb3d0f10a81b2d5f108d68ab9bb03ab90f1fb02f283bde90280a3ddfd50000601b70180d99526eaa1d11497bb9d0ac99f8305c684e702f188bb018e80fb73fcdb24f5a322e6c91693950a88db0683e703adc930000601b701af1e89210ca306001a01b701a70101000001070081000cab2af109861495f0c7bddf0995cab7e1f106dcd097e9f5038798e7f5fb01eadbd7f9fd7af995d8a337f1a190ed21c3faa3db0b96d3b6c90a87f5f3c908dbde828303ada7a6c302f3f4d6810281cae3f55b000601b301b0f7cd2783c9a914a4cf950ad0918b05c9d3cf02f2f983018eddc373fcdb258dab22e6c916a1cd0a8fa30683e703afe130000601b301d71e89210cab06001a01b3019b01000601b301af2af50986149cb5dfded30998c6fcfcbd06dee79ff4f1038897d4a9bf01eba7e5e5d97ba184c7c73883b0cf8921cee9fc9f0b9aa3a9b50a8b97c2b508dec7e6a703aeb2c0e702f4eda28d02829ea6f150000501b3014ac986e927909d9514ab99910ad3ca8f05cbbb8302f3f1a7018f8be773fcdb2599af22e6c916a8e90a92c70683e703b0ed31000501b3013deb1e89210caf07001a01b3019501000601b301bd2b83098614b3a7f4d1e909a2faef99c706e6b7fc9ba3038bd3cfdded01edb2969edb7cacc8cd8538c2e6e8eb21f4f0f28d0ba6fafbaf0a96cd96af08e8ba85a503b299dce502f893acb70284c2d1a350000601b3019dbc8b27bcc2cf14c29c830adfd1dd05d1e4f902f796a50190ade573fcdb25c3bd22e6c916c28b27000701b301b4d702000601b301b11e89210cbd06001901b3010f8101010000000cc12b87098614b9ed8cf2dd09a5f7b4b49306e8cf84a69f038cd2bc91b101edfea48ab77cd4b7bca938d4f6a78721ffe0cad10baacaee9b0a99eee59b08eba3e9c903b3a4f78902f98bf8c3028596949f58000601d401b5cba727c996bb14c8e5ff0ae38ae105d3ccad02f88ec90190dc8973fcdb25cfc122e6c916c9a727000701d401b5e302000601d401c51e89210cc106001a01d401fb010100001b020118181d060404020101011602180c0502010104161c000704a4010ef302000cc72b8d098614c3d4f1a48b09aab29c9c8506ebf1d0b6d9038e90deded701eef0b8ec817d909de39f38f08dc4b12290888fb70bb082dabd0a9ee19bbd08efc2bfff03b4f5debf02fac0ead5028693b8d955000601b301d9e29127dc949d14d2d4f90ae8a0a705d6a7bb02f9c2ff0191a1bf73fcdb25e1c722e6c916d49127000801b301b501000601b301e31e89210cc706001a01b301f201000502e9010cc92b8f098614c6f7bdb4c509abf0bee9ab06ecfd94bc97038ed094f8b901ef96bfe1ef7da4959af138f995a3bf2295bffbd90bb1ead3f30aa0b282f308f0f7b29103b5bbabd102fafd90db0286bd9a9751000601b601e5e9df27e2be9314d5f9f70ae9fce905d79b9502f9ff910191b8d173fcdb25e7c922e6c916d7df27000701b601b7fb02000501b6013eed1e89210cc907001a01b601ef010100000eeb02000ccd2b93098614cdbcd5d5b909aeed8483f706ef949cc793038fcf81abfd01efe2cdcdcb7dcc848a95398ba4e1db22a0afd49d0bb5bac6df0aa3d3d1df08f3e196b503b6c6c5f502fbf5dce7028790dd930195bfe1a74bfdf8fb27ef91ff14dcc3f30aedb5ed05d982c902faf7b50191e6f573fcdb25f3cd22e6c916defb0cf5ef0683e703b98701d2bf6ea13f811e89210ccd0bc90a830983038101e701a5694d372321150f0b07050301130eea010201b900410101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1481,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 179 0xef50202051404071c1e03020101181514060210050ef3020300000ef11d00050601ed0100050601e30100050601e10100051e01d9020b280711070c021b17040d040201010110050200000ecb1900050601b30100050601ab0100050601a70100050601a3010005060187010005060183020100000e810700050601f70100050601e90100050601e70100050601dd020100000dd5021801150430150219150303060307020201011205021d00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block88 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block87 (.nil))
      36 135 0x10c70200050601bf0100050601bb0100050601b30100050601a702010000108f0700050601fb0100050601eb0100050601d70100050601cd0100050601c70100052101bd0213020d02282904020118160b0602060210050fbb020300000fb11c00050601a901000506019d010005060197020100000f83020100000efd02010f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block89 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1481,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xef5021b190c0c25041f070f02020411020e050ef31500054701f30100050601ed0100050601e50100050601e10100053501d90201080a1118060d351701090708010e050200000ecd0203081404181c0f0518180b0c01010e050ecb020300000eb33000050601ab0100050601a70100050601a5010005060189010005060183020100000e810700050601f70100050601e90100050601e70100050601dd020100000dd502041110200318153c070701010c05021700430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block90 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block89 (.nil))
      36 190 0x10c70200050601bf0100050601bb0100050601b30100050601a702010000109102010c0c06300d04030301300d0402020201011205108f1e00051d01fb0100051d01ed0219060e0b124c0217010b0c020c050feb1200052901d70100050601cd0100050601c70100051d01bd02202a0c0901021623080402020c050fbb1200052501b10100050601ab0100051f019f021d2b02062b0101010101301106020e050f9d020300000f97020100000f83020100000efd02012800450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block91 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1471,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2569 0xccd2b89098614bbd593a8cf09a6e0f1c18106e99cb18dc5038cf5d0c0ab01ee93b0a6cd7cdfbdefd338d9f99bbd2282e2aa8b0babcbb8d90a9ae2c5d908f3e196b503b3cbc1f302fbf5dce70285ada7c552000501cc014bfdf8fb27ccd7b914dcc3f30aedb5ed05d48cbf02faf7b50190e8f37398bd25f3cd22c8bf16de27000815b401b98702000601cc01811e89210ccd06001a01cc01fb01010000062a1817140505131106011107010e14000715c0010ef302000cd32b8f098614c5b4baad9109ab97ebfd9f06ecbc93b9db038eb2ced4b501ef84e2b2d37d9af0bf8d38f4f8f9e32292fbe2d50bb0fecbc70a9fd0dec708f7ffeceb03b59af4ed02fdaacef90286a9dfdb55000601b301a28fe527dfc4e714e6b2ed0af2cbb305d6e5a102fcabeb0191aded7398bd2685d322c8bf16e9e527000701b301bad902000601b3019f1e89210cd306001a01b301f201000605cc01d52b91098614c8d49cd9a709acd4ea91a906edc6def38d038ef1ce85e301efaac8b6d57daed6d9cb38fdf8eec52298aef5c30bb2e4fcc10aa1a091c108f9b4defd03b5e085eb02fde6f4ff0286d39d8d50000601b301ae97b327e5e9a114e9d7eb0af4a7f505d7d89702fce7fd0191c4eb7398bd268bd522c8bf16edb327000701b301bb9f02000601b301a91e89210cd506001a01b301ef01000508a3010cdb2b97098614d2b3c3dde909b18be4cdc706f0e6c19fa30390aecc99ed01f09bfac2db7dea89a9853998f8cceb22a8c8ae8d0bb8988faf0aa68eaaaf08fdd3b5b303b7afb8e502ff9be7910287cfd5a351000501b6014cd2ae9d27f8d6cf14f3c6e50af9bdbb05dab0f902fe9cb3019289e57398bd269ddb22c8bf16f89d28000701b601bcf102000601b601c71e89210cdb06001a01b601e7010005049301db02000ce52ba1098614e2d2afbad709b8bcdbb1f906f69bbabe9d0392e9c990d301f1d8f8d6e57ecd88adbb39c5f894d522c3c88cb30bc19884910aae9ba9910984dbf08d03ba898ddb0381c9a5af02899f889d0194bec6d14d8ed4a328988cf11583ffdb0b828c8505deefc70380c98d0192fcdb73b3af26bbe522c8bf178aa30181000706de01bfcf02000506de013ff91e89210ce507001a01b001da010005088501c102000cf92bb5098609c79ec8fadd078185acfc910397dfc2fe9f01f4d2f4fef901809386b6a73a9ff7a4a922f9c7c8ff0bd397edd50abeb5a6d50992ece5c103bfbcb7c70386a4a1eb028cbdee917a84ec9f53000501ad01adb4a703000901ad0188e49703000501ad0194e2c774e7eb26f7f922c8bf17aeaf0acfa10683e703ab9918000b01ad01f901001a01ad01c001000502dd010cff2bbb098609cbd5c3b6fb0784a58fa8a703999cc192a901f5c4a78aff0180ceb985e13abaf782cf2389e181c90bd8cb80c30ac3a3bfc309978bbbf703c18beac10387d993fd028dbaa6a77abdb4a950000501b001bf97e103000901b0018b90f103000601b001a7c1759dfd2789ff22c8bf17b9990ad4970683e703acdf17000a01b0010cff02001a01b001b9010005048101b502000d832bbf098609cecfbfdf8f0786baa69b8b039a9abff58501f68ff393830180f685badd3accf6ec932394c7a7a50bdc97e2b70ac6c2a5b70999f5a09b03c2968cbd0388d1e089028e8da18b7ae38f8553000501ad01cb84dd03000901ad018cd9ad03000601ad01d5bd75c28927968322c8bf17c0b50ad7bb0683e703ade317000b01ad018301001a01ad01b4010006059f01852bc1098609d08cbdf3990787c4f1d4bd039ad9bfa6b301f6b5d99785018189ebd59b3ad5f6e0f52399faba930bddfe93b10ac891d8b1099baa92ad03c2db9dbb03898e868f028eb6debd7af5fcb345a5dcd926d0fb9b12f3828109f38d9f058dbdcb02d9c9b70195ecbb75d48f279c8522c8bf17c4830ad98d0683e703aea501d2bf6ea139bb1e89200d85018c001a01a401b101000608fa019d2bd909860794c3fb859503a0cdb7f6db01f9fba1c79d0182f7b693833bc1f5da8d23dae09cbb0bf3cadee90adbcabbe931000601a701c998e9a304000601a701aaf2fd9304000901a701f885df03000901a701c880e9019880a30184c9d75ab98927e49d17efab14000701a701cef702000601a7019122bd1e0d9d06001a01a70195010100000e9102000da12bdd09860796d991f7f903a1cbb6d9b701fac6edcfa101839f82c7ff3bd3f5c3d123e5c6c2970bf797c0dd0adee9a1dd3b000701a701a38b9f03000701a701a6d4cf03000801a70118ffcb8b04000a01a7018add0198ae9f0184f1e35ab98927f0a117f6c713000801a7018301000601a701a522bd1e0da106001a01a70190010200000e8f02000da32bdf09860797e3ddb1ab03a28ab68ae501faecd3d3a30183b2e8e2bd3bdcf5b8b323eaf9d5850bf8fdf1d70ae0b8d4d73b000601a401cae89c9d04000601a401abc0c0ad04000901a40183ade103000901a401c9cfd70198c59d018585e95ab98927f6a317fa9514000701a401d0c902000601a401af22bd1e0da306001a01a4018e01000603ea01ad2be90986079d98d6d0a503a4c5b381cb01fca9d1e7ad018495e7e6f33c89f5809d2485f9b3ab0c81fde6b90ae8c5d3b931000601a501cdc1f19304000601a501acc1db8304000901a501969b8f03000901a501cca8b90199b8930185ea875ab9892894ad188c9b14000701a501d3a702000501a50142e122bd1e0dad07001901a5010e8301010000010700810df702000db92bf5098603a7bfafa9df01fe8cb5ffb901858ccd85e73cbff4bce924a6aca4bf0c8ce48c950af2a285953a000601a101d0e0d78704000701a101dce1b703000901a101aceb9303000901a101cfc695019ac2870186e2ab5ab98928b8b918a1ef14000701a101d6cb02000601a1019d22bd1d0db906001a01a101f6010200000df502000dbb2bf7098603a7feaedb8d01feb29c83bb0185a0b3a0a53cc8f4b1cb24abdfb7ad0c8ecabd8f0af3f1b88f350006019e01d1a5e885040006019e01adf6cd95040009019e01b0cde9030009019e01d08b8f019ad9850186f6b15ab98928bebb18a5bd140007019e01d791020006019e01a722bd1d0dbb06001a019e01f401020000000dc52c81098603aab9abd1f301ffef9a97c5018683b2a4db3cf5f3f9b524c6df95d30c97cab1f10afbfeb6f1320006019801d3ffbcfb040006019801aef7e7eb040009019801c3bb97030009019801d2e3f1019bcbfb0187dacf5ab98928dcc518b7c3140007019801d9ef02000501980143d922bd1d0dc507001a019801e901010000000dcd2c890986028186b2a7cd0186d2cb8ed33d99f3ccbd24dcabe18b0c9ee3f5d90b82bc82d9088fb5eeb703d69480f302dabccfbd01afdf96e35ebf8a8531bfc29b19d2c5ef0dbfef9306a6abab03d4f7d9019ca7f30188aae75ab98928f4cd18c5fb0cf5ef06f4f303dc8701f1ab7eb5448122bd1c0dcd0bbf0a830983038101e701a5694d372321150f0b07050301130de1010100000ddb024d0e0d08100d03101404010201ac000501010112050dd9020307003f0101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block92 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1471,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block91 (.nil))
      31 2575 0xb1702180a0e090a0e270804010c0e0000006a0931032e01010b0e180c0602010202220006098d01070bfe0100000be72aa309861ffa81ce998b139680fbdbed08dbbacfc18306b280a99ecf02f3e8efeb8101df8bdcd9e774ede1a8f9358efdd8b71fefb1e8a10acfe5f88b09c8919f8b08abd7d99f039885dfd902e3f2c8b501f4e9eccf59000601b90196f4f1258c94ab13b4e5d90a95c7c705a6a7bd02e2fc9f0187d4d96ac2b523c0e722c8bf15a6f109d7bf0683e7039d9530000601b901831e89220be706001a01b901a101000504ae010bf32aaf0986209abfa5d2e713a9bfc9e4f108e4a8c4b9bf06b8bfedf6fb02f6e2ec939501e0eec0f1f375e4c6c7ed35c4fd9583208fe4d9b50adacc9de709d1edd0e708b495868b039ba4c5cd02e6dcacd901f6e2dcfb57000501bc0147dfa2c525b1ef8713c8c3cd0a9ff2d305abd98102e5e58b0188decd6baed923e4f322c8bf15bcc509e1ab0683e703a0b931000601bc01bf1e89220bf306001901bc01108b02000507d001fd02000bfb2ab7098620b0938acecf13b6bed395c908ea9cbd89e706bcea9bdcc302f8dee9d8cd01e285d981fb76b3dfb1e535e8fce88b20a5b1a4ed0ae1e5e1cf09d8ab9ccf08b9e8ced3039db989c502e8cdc4f101f888d2c35a000601b9018fc0fd25cb80ef13d5d7c50aa6e4db05afa4d902e7d5d30189bac56bf6f123fcfb22c8bf15cafd09e7f30683e703a2d130000501b9013be71e89220bfb07001a01b901fc0100060ed701872ac3098620d0d0e288ab13c9fda19ecd08f38ab282a306c3a9e0b4ef02fbd8e680e101e3e8bd9a8777aac4d0d9369efca4d720c5e496810aeccc87ab09e287ceab08c2a5fbbf03a0d7efb902ebb7a99501fa81c2ef56000601b901d7eed125f0dbcb13e9b5b90ab18fe705b4d69d02eabebf018ac4b97398bd24a18722c8bf15e0d109f1df0683e703a5f530000601b901a31e89220c8706001a01b901e701000601b9018d2ac9098620e0efcde59913d3dcc8a38f08f7c1acbec106c6c9c2e18502fd95e494eb01e4d9efa68d77e5f7a09336b9fc82fd20d5fdcecb0af1ff9a9909e6f5e79908c6c4d1f503a2a7a2b302ecec9ba701fafdfb8556000501b90148fc85bb2683c8f913f3a4b30ab6a5ad05b7aeff02ebf2f5018b89b37398bd24b38d22c8bf15ebbb09f6d50683e703a7c731000601b901c11e89220c8d06001a01b901dd010006068f01912acd098620ebd9c0a38d13da9c8cfbbb08fabba8e6d506c8ded9d3e902fe93e2f7c701e5a5bbae91788dc3d58f36cbfbecc120e0e3f4a70af5cbfc8d09ea94cd8d08c9aeb69903a3b1c4af02ede4e7b301fbd0f5e956000601e9019494d7269091ed13f9eeaf0ab9deb105b994eb02eceb99018bb7af7398bd24bf9122c8bf15f2d709f9f90683e703a8d330000601e901d51e89220c9106001a01e901d7010100001502020259030401011719010b060103030112000000141c0318210304040712181203020101102c000a0cec010c972ad3098620fbf8abfffb13e3fbb3fffd08fef2a3a2f306cbfebbffff02ffd0e18bd101e696edba9778c8f6a4c936e6fbcae720f0fdacf10afaff8efb09ef82e5fb08cdcd8ccf03a580f7a902ef99d9c501fccdadff57000601b601b8abc126a2ff9b1483dda90abef3f705bbedcd02ee9fcf018bfca97398bd24d19722c8bf15fdc109fe290005078901aaa502000501b6013cf31e89220c9707001a01b601cd01000505d301c102000c9f2adb098613f0fabdb0d50984e69bf39b06d0a8e9e5c70381ccded18901e7ae85ca9f79988f8ec1378afb9def2186c9f8a90b8298d2e309f5c0b1e308d3a0d59703a795bba102f18af1dd01fdf3a3c754000501b70149e8c9f926bc91831490f1a10ac5e5ff05bfb9a502f09097018cd8a17398bd24e99f22c8bf168bf90a85b70683e703acbd31000601b7019b1e89210c9f06001a01b701c001000805d301000ca32adf098613f7ba8289810987e0989baf06d2be80d8ab0382caddb3e501e7f9d1d2a379bfdbc3bd379cfb87b32191b09e850b85e5b4d709f8df97d708d68ab9bb03a89fdd9d02f283bde901fec69eab52000601b30180d99526c8d9f71497bb9d0ac99f8305c19f9102f188bb018d869d7398bd24f5a322c8bf1693950a88db0683e703adc930000601b301af1e89210ca306001a01b301b901000601b301ab2ae709861484b98bb9d9098dd490ebd706d6e8aebdf30384c6daf99d01e990e9e2ab7a8ef4adb537c0fadabb21a6fce9bd0b8cfef8bf09ff9ce3bf08dbde828303aab4a19502f3f4d68101ffec93f350000601b301b0f7cd26e1ebdf14a4cf950ad0918b05c4eae902f2f983018de2957398bd258dab22c8bf16a1cd0a8fa30683e703afe130000601b301d71e89210cab06001a01b301ad01010000000caf2aeb0986148af8d092850990ce8d93eb06d8fdc5b0d70385c4d9dbf901e9dcb5eaaf7ab6c0e2b137d2fac3ff21b1e38f990b90cbdab30a82bbc9b308dec7e6a703abbec39102f4eda28d0280bf8ed757000501b6014ac986e926eeb4d314ab99910ad3ca8f05c6d0d502f3f1a7018e90917398bd2599af22c8bf16a8e90a92c70683e703b0ed31000501b6013deb1e89210caf07001a01b601a701000504a3019302000cbd2af9098614a1d780c79f099af980a0b106e0c7d5c2b50388fdd5b5bb01ebe58086bd7bc18c9be33891f9f5ad21d7c9939b0b9d98b1890a8de7ae8908e8ba85a503afa2ba8302f893acb70282e1bcb554000601ba019dbc8b279ab3e914c29c830adfd1dd05ccf58f02f796a5018fb1837398bd25c3bd22c8bf16c28b0cf5ef0683e703b4d701d2bf6ea13eb11e89210cbd3c001a01ba019201020000010700810f8d02000cc12afd098614a896c59fcb099df2fcc8c506e2dcecb5990389fbd4989701ecb0cc8ec17be8d8d0df38a3f9def121e2afb8f70ba0e592fd0a918693fd08eba3e9c903b0acdbff02f98bf8c30283b4b7995e000601b301b5cba727a6fcdd14c8e5ff0ae38ae105cedafb02f88ec9018fdeff7398bd25cfc122c8bf16c9a727000701b301b5e302000601b301c51e89210cc106001a01b3018c01000502e9010cc72b83098614b1f5eca48d09a2a9f784e306e5fccee1af038bb8d2aca101eda1fe9ac77ca48ba09938bef9bd9721f2c8f1c10ba698a5eb0a95f4aceb08efc2bfff03b1fc8ef902fac0ead50284b0efaf51000601b601d9e29127b9ea8b14d2d4f90ae8a0a705d1b3dd02f9c2ff0190a3f97398bd25e1c722c8bf16d49127000801b601b501000601b601e31e89210cc706001a01b60183010100000f8102000cc92b85098614b595ced0a309a3e6f598ed06e7879a9ae1038bf7d1ddcf01edc7e49ec97cb7f1bad738c7f9b1f921f7fc84af0ba7fed6e50a97c3dfe508f0f7b29103b2c19ff702fafd90db0284daace10194bec6d14be5e9df27c08ec514d5f9f70ae9fce905d2a6d302f9ff910190baf77398bd25e7c922c8bf16d7df0cf5ef06f4f303b7fb01f1ab7eb53eed1e89210cc90bbf0a830983038101e701a5694d372321150f0b07050301130f80010201b9003d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block93 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1471,2,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 137 0xf830200050601fd0100051d01f502080501191502754b01090d030c050ef3020300000ef11800050601e90100050601db0100050601c30100050601bb0100050601b50100050601b3010005060197010005060193010005060191020100000e850700050601f70100050601f50100050601eb0100050601e3020100000ddd02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block94 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1471,2,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block93 (.nil))
      37 160 0x10d30202060201172f0156240e240214010e0510d10203000010cf1b00050601c7010005060105540110a302123c17070c0b01291301010702020e05020000101700065001ff0100050601e90100050601df0100050601d90100051a01cf02170d41040304141a0a0b01010c050200000fc11500050601bb0100050601af0100050601a901000506019301000506018d020100000f8502010900470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block95 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1471,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 164 0xf830200050601fd0100052101f50230180b0302081c14020a07010101010210050ef3020300000ef31c00050601e90100050601dd0100050601c30100050601bb0100050601b70100050601b3010005060197010005060193010005060191020100000e850700052301f9027107072918080c03012c040b01050402010112050df7020300000df71e00050601eb0100050601e3020100000ddd02010900430101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block96 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1471,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block95 (.nil))
      37 226 0x10d3021a1f0e03250404310a01010a02010101100510d10203000010cf1d00050601c70100050601bb0201000010a5020b1116151d171207110718010c0510a302040715100b0d1b0503181e030606010101011205040000108d3200050601ff0100050601eb0100050601e10100050601d90100051a01cf020812080e27040f2c050d02010c050200000fc31500051f01bd02071506111e11010501011e1215040e050fbb1400052d01af0100050601a9010005060195020100000f8f0211150802180c0c0a07060130040c080110050f8d020300000f8502012400470101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block97 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩,⟨1471,1,false⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block92 (.cons rankEight1155Head1283component_01Block94 (.cons rankEight1155Head1283component_01Block96 (.nil))))
      14 1261 0x10e1023602170905180405011911041a020e0510df02040312041a07110d0404021921070801100504000010dd0219010617280908280d0b090807010e3d000a380110df0201190b0c190f020601290606040305020204120502000010db02141e12060b0c011701260901050c070110052f000909dc012d03160213020318130513051807030804010101140000000c07044909271701080422000701ea010b03b601000bc92a8509861fa8e7b3c8e512e5a4b8c5a308c5a7eb93ed06a1e1bdc1e102ecb7f986cf01dad4e29dc972c4e49bd73487ff80f91f9eb2cdaf0ab4e699e509afeaa2e50896bea991038ff8e0f702dcea8ddb01effbd3e16d89d4cf45e282df24adf1c51383baf709fbdbe90598ebd302dbf6910184fbf768b3db22e6c922c8bf14f0df09bef10683e70394fb018d000601e601ed1e89220bc906001a01e601dd010100000a020d180e060215040117191802090a030112000000090d1a10090926191b09070202020e2a000a07c3010bcb2a8709861fae9cace7df12e8c49af1b908c6e4e9a7f706a2ec88fb9302ecf6f8b7fd01dafac8a1cb72d8cab6953490fef5db1fa3e5e09d0ab6cccadf09b1b9d5df0897f39ba30390bdf1f502dda6b3e101f0a591936d9cc1fd45ee8aad24b495ff1386dff509fdb8ab0599dec902dcb2a3018592f568c5e122eccb22c8bf14f4ad09c0c30683e70395c1018c000501d30139f71e89220bcb07001a01d301d9010100003b010b030a141714091a15020c12000505f50101070081000010d102000bcf2a8b09861fb9869fa5d312ef83dfc9e508c9dee5d08b06a5819fedf702edf4f79ad901dbc694a9cf738096eb9134a2fedf9f1faecc85f90aba99acd309b4d8bbd3089adcffc70391c893f102de9effed01f0f88bf76dc29cd9468699c924c0def3138da9f10a80f1af059bc4b502ddaac70185c0f168e9ed22f8cf22c8bf14fbc909c3e70683e70396cd0196000601bb018b1e89220bcf06001a01bb01d001000501bb01cd02000bd12a8d09861fbebb98c4cd12f2a3c1f5fb08cb9be3e49506a68beba7a902eeb3f6cc8701dbebfaadd17393fd85cf34abfed4811fb3ff98e70abbffddcd09b6a7eecd089c91f1d903928da4ef02dedba5f301f1a1c9a96dd58a874692a19724c783ad1390ceef0a82cdf1059cb7ab02dde6d90185d7ef68fbf322fed122c8bf14ff9709c5b90683e7039793018f000601bb01951e89220bd106001a01bb01cc01000501bb01c502000bd52a9109861fc9a58b82c112f8e386cea708ce95e08ca906a8a1829a8d02efb1f5aee301dcb7c6b5d573bbc9bacb34bdfebdc51fbee5bec30abfccbfc109b9c6d4c1089efbd5fd039397c6eb02dfd3f1ff01f1f4c48d6dfae4e346aab0b324d3cca1139798eb0a8686f5059e9d9702dedefd018685eb699fff238ad522c8bf1586b309c8dd0683e703989f018f000601bb01a91e89220bd506001a01bb01c40102000010b902000bdb2a9709861fd9c3f6dfaf1382c2add2e908d2ccdac8c706abc0e4c6a302f0eef3c2ed01dda8f8c1db73f6fc8a8534d8fe9beb1fcefef78d0ac4ffd2af09beb4edaf08a39aacb30394e6f9e502e188e49101f2f0fca36eb3aced46cec79d24e6b9cf13a187e50a8b9cbb05a0f5f902e093b30186cae569d691239cdb22c8bf15919d09cdd30683e70399f101d2bf6ea13ac71e89220bdb0bbf0a830983038101e701a5694d372321150f0b070503011310b8010201be00190101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block98 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1459,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2137 0x50bac01d502000cf92ba9098614ed9681e79709bda1a3ddb906f9dcd5f7dd0394b5e19f9301f2d3baaca57f8d9ec7fb39e38df29522d588aaf30bc782e3d10ab3bbc8d10992ece5c103bbe9989b0386a4a1eb028aa5c1dd7985b59358000501af0185adfb03000901af0188e49703000501af0193c79b74e7eb26f7f922a4b317aeaf0f000701af01c58b02000601af01dd2299210cf906001a01af01d40100050b9e01cd02000cff2baf098609c1d3ce98bf06fcf98691fb0395f19a889501f3c3f684f37fc89394ed39fdf1b88322e590eeb50bccb0a4e70ab8a4d7e709978bbbf703bdb6f2cd0387d993fd028ba0f7fb79bdc29552000501ac0196feed03000901ac018b90f103000601ac018bcd759dfd2789ff22a4b317b9990e000701ac01c6dd02000501ac0140fb2299200cff07001a01ac01cc01000510b5010d832bb3098609c4cabfeac306ff8bfbce8f0396ee95a3c101f48ef395a77fefb69db93a8fdebbf722efebf0e10bcff9a5cb0abbc08ccb0999f5a09b03bec084990388d1e089028bf39c8f79e2f5c14f000501c801a2dfb903000901c8018cd9ad03000601c801b99975c28927968322a4b317c0b50e000701c801c7e902000601c8018f2299200d8306001a01c801c7010100001220070404191701060602070101011400090a80010ec502000d852bb5098609c685f8d3c5078095b6ac990397acd2f19701f4b4b1ddc101808387e1df3a98d4fdf122f599b1f70bd1dde5fd0abd8de6fd099baa92ad03bf84ccff03898e868f028c9cae9979f5cf9744ddaf8526a8cfdf12dfa48d09e8e293058dbdcb02d6e0cb0194cfff75d48f279c8522a4b317c4837c000701d801c8af02000501d80141992299200d8507001a01d801c4010200001208010318080d1b18120617010d07010316000508a201190830100201020219110b1301010e0f000b08a4019d2bcd098609d7cfa2bfdd078d86f79591039d9ab6959f01f7f6a0bff90181eeda95a73b83e395a923b5bbbfff0be793ead50ad0b2a3d537000601aa01c5bbb6c704000601aa01c2abe0c304000901aa01de80d303000901aa01c4a4d50196e1c70184c9d75ab98927e49d17efab14000701aa01cef702000601aa019122991f0d9d06001a01aa01a701000601aa01a12bd1098609dac69491e1078f99ecd1a5039e97b1b0cb01f8c19dd0ad018295fd9df33b95d0999d23c096c2ab0beadcebb90ad3cdd8b937000601aa01c6c4c89304000701aa01a6d4cf03000901aa01e5be8f03000a01aa01adb901978f930184f1e35ab98927f0a117f6c713000801aa018301000601aa01a522991f0da106001a01aa01a301000601aa01a32bd3098609dc81ccfae30790a3a7afaf039ed5eefea101f8e6dc98c70182a9cee2993b9ec6db9723c5c483c10becc1abeb0ad59bb2eb37000601a401c78990f904000601a401abc0c0ad04000901a401e99ced03000901a401c5f1eb0197a5f9018585e95ab98927f6a317fa9514000701a401d0c902000601a401af22991f0da306001a01a401a101010000000dad2bdd09860795d2cd85e103a18ea382cf01faa29581c901838be6b7d73bcb97a4f923e0a7c9af0bf5b7ede50add9ff6e538000601ab01c9dffcf704000601ab01acc1db8304000801ab0118fbf6c304000901ab01c8c7e5019897f70185ea875ab9892894ad188c9b14000701ab01d3a702000501ab0142e122991e0dad07001a01ab019501010000010700810e8902000db92be90986079c8badba9d03a48594d4d301fc838cb2e5018481cfd1bb3c80deb0d52480b8d0b30c8092f0910ae6f295913f000601a701ccfbb1db04000701a701dce1b703000901a70192aef703000901a701cbe2910199a0db0186e2ab5ab98928b8b918a1ef14000701a701d6cb02000601a7019d22991e0db906001a01a7018801000501a7018702000dbb2beb0986079d94e898a703a4c3d2a2a901fca8cafaff018495a195e13c89d4f2cf2485e691c90c81f7b0c30ae8bfefc335000601ce01cdbffac104000601ce01adf6cd9504000901ce01968dd503000901ce01cca6c30199b7c10186f6b15ab98928bebb18a5bd14000701ce01d79102000601ce01a722991e0dbb06001901ce010e86010200000e0700051601181e230301020d21120405011200000009110005010101026257090512491801100b000a04f6010dc52bf5098603a6fc86a6d701fde483e4810184f7b8eb9f3cb6a5bcb124a0c9d7b70c8aedf2bd0af0c4b3bd2c000601a101d096e6bf04000601a101aef7e7eb04000901a101a8e7ab03000901a101cefcbd019aa9bf0187dacf5ab98928dcc518b7c314000701a101d9ef02000501a10143d922991d0dc507001a01a101fb010100000df302000dcd2bfd098603a8f5fcddaf01fef9fe84e90185c5fefcb73cd9ffc49924b5ffdc8f0c91fff4850af6fb9d85350006019b01d2a989d7040006019b01afdf96e3040009019b01b7e2a3030009019b01d18e85019b84d70188aae75ab98928f4cd18c5fb140007019b01dc87020006019b018122991d0dcd06001a019b01f2010005019b01ed02000dd32c83098601ffeab9ddb7018680f3c9a93cf4e38a8724c6889fd10c97adb59b0afbe4ac9b290006019501d3f6e489040007019501acd9fd5ddcb4c1070005019501c2febd0db1e2f7070005019501d2db9b019bc9890188e6f95ab9892986d318d0e5140007019501ddd90200060195019f22991c0dd306001a019501ec010200000de702000dd92c8909860186bbe8969b3d8fc6cff524d690e3930c9cdaf6b10b80cdbbb10886f8c1cb03d5c4bebb02d7d2eb9901b0fa9d975df48cbf318beadf19ce9ad70db59489069fe1af03d4a8b1019c8dbb0189a38b5ab9892998d918dbcf0cf5ef06edd703dfab01efaf7db144bd22991b0dd90bb30a830983038101e701a5694d372321150f0b07050301130de60102019800330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block99 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1459,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block98 (.nil))
      28 2363 0xc972ac7098620d9c1f7cdbf13cfa7c7e1d908f5c0c3c3d706c58d97f5f302fcc096c19d01e4a6c0daab77cb83b5b536added2bb20ced2b1bd0aefc690bf09e4dbfbbf08cdcd8ccf03a1c9a99502ef99d9c501fac5cbf358000601bc01b8abc125fb83df1483dda90abef3f705b692e902ee9fcf018aea9572a09924d19722a4b315fdc109feef0683e703aaa530000501bc013cf31e89220c9707001a01bc01e301000504fa01d702000c9f2acf098620eeff8ea78713dc9988cad108fbaea6e7df06c9b382ee9b02feba8cf7f501e5bcbafb937899c9c6cd36d1b8daa320e488b6950af6d8928709eb92e58708d3a0d59703a3dbccad02f18af1dd01fbea949b5a000501e10149e8c9f92693fba71490f1a10ac5e5ff05b9dae102f09097018bc5ad72a09924e99f22a4b3168bf90a85b70683e703acbd31000601e1019b1e89220c9f06001a01e101d6010200002f041d0c020201022f0c020c0c0000000f080503040a0f1b2c01450101020e24000b01e301a32ad3098620f9ddd9d3eb13e2d1e8ff8d08fea598b9e306cbc5f8aaaf02ffb78893a101e687b88bc778c0eccf9936e3a5de9720eee3b8c10afaa192eb09eeae99eb08d68ab9bb03a4e4ddf902f283bde901fcbcb8af56000601dd0180d99526a0b78b1497bb9d0ac99f8305bbbedd02f188bb018bf2f972a09924f5a322a4b31693950a88db0683e703adc901d2bf6ea13daf1e89220ca33c001a01dd01cf0101000007070d0e02181006020b060430031306100000000a1a1b0e070e0107310d0c010c26000a0fc6010cab2adb098613efc3a9e885098492fbddeb06cfebe3a2d70381b0fec9f901e79db2acaf798fb2e0b13786ffe5ff218499bd990b81b394b309f4e583b308dbde828303a6f7819102f3f4d68101fde180d751000601b601b0f7cd26b9aed314a4cf950ad0918b05bf86d502f2f983018cce9172a099258dab22a4b316a1cd27000701b601afe102000601b601d71e89210cab06001a01b601c3010005049c01bd02000caf2adf098613f5fc8a9cc1098789edafef06d1fed8deeb0382adf9e5a501e7e8afbce379b6d5e8fd3798ece9f3218ef4bfc50b84fc959709f880b89708dec7e6a703a88092dd02f4eda28d01feb3a4eb54000501b3014ac986e926c5eab714ab99910ad3ca8f05c0ead102f3f1a7018cfbdd72a0992599af22a4b316a8e928000701b301b0ed02000501b3013deb1e89210caf07001a01b301bc010006049c01bd2aed0986148cc2dbd4930991a9fb8efd06d9c0f3f1b10385e3a984ff01e9eee5b6997ac090c78737d7aab7c921b4b387df0b91bbd7f50a83a0b0f508e8ba85a503abe090a702f893acb70280d3a3b150000601b3019dbc8b26f1bbd514c29c830adfd1dd05c788c302f796a5018e9ba772a09925c3bd22a4b316c28b27000701b301b4d702000601b301b11e89210cbd06001a01b301a7010006049c01c12af109861492fbbc88cf0994a0ece18106dbd3e9adc50386e0a4a0ab01eab9e2c6cd7ae7b3cfd337e997bbbd21bf8e8a8b0b9584d8d90a86bbe5d908eba3e9c903ace9a1f302f98bf8c30281a5c7c550000601b601b5cba726fdf7b914c8e5ff0ae38ae105c8ecbf02f88ec9018ec8f372a09925cfc122a4b316c9a727000701b601b5e302000601b601c51e89210cc106001a01b601a101000505cf019902000cc72af70986149cd0ccd7a90998d3979c8706def099c7e303889bdd89ad01ebaa9e9f9b7ba2a89cc53883fb81ab21cf96cdcd0b9ab299ef0a8ba4f4ef08efc2bfff03aeb6fca502fac0ead50282a0fde354000601b301d9e2912790d18f14d2d4f90ae8a0a705cbc2b902f9c2ff018f8da572a09925e1c722a4b316d49127000801b301b501000601b301e31e89210cc706001a01b3019801000508ba010cc92af90986149fecfcf1c7099a8ed0858906dff9d4a5ed0388da9ad78301ebcfdce7b57bb5f9e0eb388cf1c3a521d4c48ee30b9c96daa10a8cf2cfa108f0f7b29103aefbc58b02fafd90db0282ca8fed51000601b301e5e9df2796ef8114d5f9f70ae9fce905ccb4b702f9ff91018fa48b72a09925e7c922a4b316d7df27000701b301b7fb02000501b3013eed1e89210cc907001a01b3019501000601b301cd2afd098614a6a5dda683099d85c1d78d06e28cc9e2810389d795f2af01ec9ad9f7e97bdd9ce9b7389edec79921df9f918f0b9fdfdb850a908e848508f3e196b503b084d6d702fbf5dce702839cb48150000501b3014bfdf8fb27a3aae514dcc3f30aedb5ed05ce98b302faf7b5018fd1d772a09925f3cd22a4b316defb28000701b301b98702000601b301811e89210ccd06001a01b3018f01010000000cd32b83098614affaedf4dd09a1b7ec929306e5a8f9fc9f038b92cedbb101ed8b95d0b77c9891b6a938b9c28d8721efa7d4d10ba58d9c9b0a94f7939b08f7ffeceb03b1d2b18902fdaacef9028497ea9f57000601b601a28fe527b684bb14e6b2ed0af2cbb305d0eead02fcabeb0190968972a0992685d322a4b316e9e527000701b601bad902000601b6019f1e89210cd306001a01b60187010100000f8502000cd52b85098614b3979e8efb09a2f3a4fb9506e6b2b4daa9038bd18ca98701edb0d498d17cabe2facf38c2b8cf8121f4d595e70ba6f1dccd0a96c4edcd08f9b4defd03b296f9ef02fde6f4ff0284c0fca95a000601b601ae97b327bca2ad14e9d7eb0af4a7f505d1e0ab02fce7fd0190acef72a2ff268bd522a4b316edb327000701b601bb9f02000601b601a91e89210cd506001901b6010f8402000501b601fd02000cdb2b8b098614bcecaeddd509a7a5cfb69b06e9cee4f4c7038d8cc5928901eea18ff19f7ce6d7c7c138dd9c94ef2284ddd9a90bac9f9de30a9badfce308fdd3b5b303b3e4d4a102ff9be7910285bcb2c70193a3c09d4cd2ae9d27cefc8314f3c6e50af9bdbb05d4b6a56d000501b50190f1a172d991269ddb22a4b316f89d0f000701b501bcf102000601b501c71e89210cdb06001a01b501fc010200000eef02000ce52b95098614ccfa9fe0eb09aeceebc3a506eefe8acaf9038fc4f996b701efdcc8daa17dc8ef9cff3989ecded1229fc19f970bb595dfdd0aa3b2c0dd0984dbf08d03b6bbc09f0381c9a5af02878a8cf977cab4b744ddaf8525cacaff12dfa48d09e8e2930580f9eb02d6e0cb0191e39f73b3af26bbe522a4b3178aa30cf5ef06edd703bfcf01efaf7db13ff91e89210ce50bb30a830983038101e701a5694d372321150f0b07050301130eee010201b800350101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block100 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1459,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block99 (.nil))
      27 2209 0xbc929f909861f888dbaa4a112d1d4efe2c708bcb29bc489069b9ca5a0ed02e9bbb3ec8301d8f0b8dab571cd97cdeb33d1d0c6a51efde3c3e30aa9f6c1a109a685b6a10896bea991038cd7928b02dcea8ddb01ee818aed6c97e28345e282df2487f6811383baf709fbdbe90593b5b702dbf6910183f18b68b3db22e6c922a4b314f0df09bef10683e70394fb018d000601b801ed1e89220bc906001a01b801f701000511bc010bcb29fb09861f8dbcdffad312d4f19ffce508bdedd4ad8b069ca5dffef702e9f9f1b9d901d995f7a2cf71e0e9929133dac7889f1f839184f90aabdb81d309a7d390d30897f39ba3038d9bdaf102dda6b3e101eeaa9cf76caabbd945ee8aad248e93f31386dff509fdb8ab0594a7b502dcb2a3018487f168c5e122eccb22a4b314f4ad09c0c30683e70395c1018c000501bb0139f71e89220bcb07001a01bb01f301000506af01eb02000bcf29ff09861f989baba7b712dbaa80b1a108c0e4c5ff8f069eb8d5bb8b02eaf6ecd58501d9e0f4b38372888c9add33ecb48c931f8dec87a50aafa482b709aaeec5b7089adcffc7038ea4ecbd02de9effed01eefcc18b6ccfef85468699c9249acfd7138da9f10a80f1af05968bb102ddaac70184b5bd68e9ed22f8cf22a4b314fbc909c3e70683e70396cd018f000601bb018b1e89220bcf06001a01bb01ea0102000010e702000bd12a8109861f9dcad0fde912dec6b0cbbf08c29ffee891069fc290999502ebb5aaa2db01da86b2fb9d729bdddf8333f5aace8d1f9399c8bb0ab188c2e909acbc9fe9089c91f1d9038ee9b5a302dedba5f301efa5d3956ce2c8db4692a19724a0edc91390ceef0a82cdf10596fdaf02dde6d90184cca368fbf322fed122a4b314ff9709c5b90683e70397930195000601cf01951e89220bd106001a01cf01e6010200002122040c04040518171702010c12000806e001df02000bd52a8509861fa8a99caacd12e4ff90fffb08c596f0ba9506a1d585d5a902ecb2a5be8701dad1b08bd172c380e7cf348797d2811f9df4cae70ab4d1c3cd09afd7d4cd089efbd5fd038ff2c6ef02dfd3f1ff01eff7f7a96d87fc8746aab0b324ada9ad139798eb0a8686f50598e1ab02dedefd0184f9ef699fff238ad522a4b31586b309c8dd0683e703989f018f000601ea01a91e89220bd506001a01ea01de010200000d02010101084c0b1924010602020114000503a60117072c01081016022c010302120101031011000703a401010700810000000bdb2a8b09861fb8b78dade312eed4a1ced508c9c99af59b06a4f1b5efc702ededdea78901dbc1ebe49f72fdf5b4c134a1fb97ef1fadfd8ea90ab9ff84e309b4c0e3e308a39aacb30391c0a1a102e188e49101f0f3adc76dc0898946cec79d24c0838313a187e50a8b9cbb059bb7a576000501bc0185bea169d691239cdb22a4b315919d09cdd30683e70399f118000501bc013ac71e89220bdb07001a01bc01d10101000010bb02000be72a9709861fd8d2efb48f1381fec2ec8908d2adefeba706abaa96a48302f0e4cff98d01dda2e395bb73f3decea534d7c2a3cb1fce8e95ad0ac4da878f09be93828f08abd7d99f0394dbd68502e3f2c8b501f2ea9a8360000601e50196f4f124e5b6af13b4e5d90a95c7c705a0e39913000501e50186c7856ac2b523c0e722a4b315a6f109d7bf0683e7039d9518000601e501831e89220be706001a01e501ba010200001b0215031305304303022c0609030a0110000000050804080a1b0e0a1734090804010e28000a06b4010bf32aa309861ff8eed1babb1395a8e489bd08db92c4e1b306b1e2f6d8bf02f3dbc1cb9101df83dac6d774e9c7e889358d89afa71fee9f9cb10acfb589bb09c7e5a0bb08b495868b0397f78ae902e6dcacd901f4e186bf57000501d60147dfa2c5258ae9db13c8c3cd0a9ff2d305a68f8d02d6e0cb0187cfe96baed923e4f322a4b315bcc509e1ab0683e703a0b931000601d601bf1e89220bf306001a01d601a301010000190301011815031817010c110e0401150316000904df01109502000bfb2aab0986208eabe8948313a29aa4f2b508e180a885bb06b688e1d0e702f5d5b881e901e099d4e7bf75b88df9a135b0e3b78f2083d5a1890ad6c78b8309ce9c8a8308b9e8ced3039a89ae8102e8cdc4f101f685cee75b000601b9018fc0fd25a3e1a313d5d7c50aa6e4db05a9d78502e7d5d30188ab8172a09923fcfb22a4b315cafd09e7f30683e703a2d130000501b9013be71e89220bfb07001901b901109401020000000c872ab7098620aec7ca9aaf13b5c4c68fe908e9e4fcfbc706bcc1c285a302f8cca9d3ed01e1facc98db76adf7938535e6aac2eb20a3e6a88d0ae1a28daf09d7eea8af08c2a5fbbf039da4e2e502ebb7a99501f7fcbba35e000601bc01d7eed125c994cf13e9b5b90ab18fe705af82f902eabebf0189b3e572a09924a18722a4b315e0d109f1df0683e703a5f530000601bc01a31e89220c8706001a01bc01ff010100000ff502000c8d2abd098620bed5bb9dc513bf99d6dec308ee97a7b6cd06bfddf29fc102fa87e2bcef01e2eb87f1a976e8ebdff736818e88d920b3eeebcf0ae6cfcec509dcd7b7c508c6c4d1f5039ef2bd9702ecec9ba701f8f7f1c160000501e90148fc85bb25dbeea513f3a4b30ab6a5ad05b1d8f302ebf2f50189f89772a09924b38d22a4b315ebbb09f6d50683e703a7c731000601e901c11e89220c8d06001a01e901f4010200001a17011c141302022c0f0305030101021000000010030302180f092607020109012318020101122c000a01c0010c912ac1098620c9b486caa913c5d2b792ff08f18e9988d106c1f0e7dbd502fb84ddd89b01e3b68581dd77908ee8c33692fb8ccd20bec9edfb0aea98cfa909dff2eca908c9aeb699039ffbcee302ede4e7b301f9ca95d50193a3c09d499494d725e8aa8913f9eeaf0ab9deb105b3bcef02eceb99018aa5e372a09924bf9122a4b315f2d709f9f90683e703a8d301d2bf6ea13cd51e89220c910bb30a830983038101e701a5694d372321150f0b07050301130fed010101b6002d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block101 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1459,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xf9102000506010573010f870200050601fd0100050601f10100050601d50100050601cf0100050601c90100053d01c7020b0403062a0c0c15032805030908070110050ec5020300000ea9021205010a0f141c0908010202013707070201010114050200000ea53800050601a3010005060197010005060189020100000e870700051c01fd020c27100a0501230b0611020101010e050200000df51700050601ef020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block102 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,true⟩,⟨1459,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block101 (.nil))
      36 272 0x10e90200054c01e10210200812151a31090902020101010e0510df1400056e01d50218091b1503210c031701171306010e0510d3021d0202020d0c090c111b06012a1308020101120504000010bd0201000010a5021205011619011217050101090d0211040305130114050200001097021305020a0d011107180f02020203300c02090101140510950203000010816f00050601f70100051e01ef021f09060101170130180b1e070d0a1000083e01e50100050601d90100053801d1020f0607071118181602181205010805040701121500051801c5021b28040302181701320208050501010110050200000fbf1900050601a90100050601a301000506019b020100000f9702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block103 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1459,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xf930200050601050195010f870200050601ff0100050601f10100051f01d702150329031a0f04060118260502040e050ed51400052501cf0100050601c90100053701c702342b050a07031c1503030a0407010e050ec51400053f01ab02010244075e06100103181407060c010310050200000ea51900050601a3010005060197020100000e8b020d0b17190b25181119070a050e89020300000e891c00051c01fd020f0d0b09042c1903181c050a02040e050200000df51700050601ef020100000de902010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1283component_01Block104 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,2,true⟩,⟨1459,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block103 (.nil))
      36 264 0x10e90200054c01e1024903170117010a1f0601020c0a010e0510df1400056801d5020201040718180e661a1a0d0902100702100510d3020802120918602e01010a06200207060a100504000010bd0201000010a50212010103190218180b0d16170c080402010112050200001097020a0c142c201a07100102040a04020102100510950203000010816900050601f70100051c01f1020503302b020318120807080403010e1100052401e70100050601d90100053601d3020301021a40150c41040314300f0f07101200061801c5021523022611061702180904010201070110050200000fbf1900050601a90100050601a301000506019b020100000f9702010900470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block105 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block97 (.cons rankEight1155Head1283component_01Block84 (.cons rankEight1155Head1283component_01Block83 (.cons rankEight1155Head1283component_01Block81 (.cons rankEight1155Head1283component_01Block79 (.cons rankEight1155Head1283component_01Block90 (.cons rankEight1155Head1283component_01Block88 (.cons rankEight1155Head1283component_01Block86 (.nil)))))))))
      16 1301 0x10c502000bcb2a9109861fc9c1aceda912f8f481a7ff08ce9dbae3d106a8a6d5e2d502efb4bea19b01dcb98be0dd73bcb0e9c334beadbbcd1fbf81d6fb0abfd5f2a909b9cf8fa90897f39ba303939aafe302dda6b3e101f1f69cd56dfbc79b45ee8aad24d3ed891386dff509fdb8ab059ea1ef02dcb2a3018686e368c5e122eccb22e6c914f4ad09c0c30683e70395c10190000501bb0139f71e89220bcb07001a01bb01c401000501bb01bd0100050680019509861fd4b4d5a49512ffb999c8f308d199fffe9d06aabdddedd102f0b3aad4df01dd8599ccb973e49fd8e734d0bcf9e91fc9f1afbf0ac3a5e59509bcf0de95400007068001a5ca87030007068001c9dfd16ea1c2df070005068001e0c0f503000a06800189a3020006068001b587020007068001e6c90200180680011a01bb01bc010203000704c501d101000604c501eea9bfcb1382dbe5d9ad08d2d8a2cbc306abc9a1f38f02f0f2e0eec101ddaba0c2a773f89790b934d9c4d8f71fcfa99be10ac58ddecb09bec1c5cb3b000606800194eb9799040006068001f2f3c18f6eb4c0c1080005068001e6eaeb030009068001a0fcfd030006068001cc99020007068001e6c9020019068001c901001e04c501b10100050680019b09861fe4e1d1f6b71389a0fdfaa108d5d4e7e68f06ade0a9fe8b02f1f1cda28501ddf7aeae8374a085ffdd34ebd497931fda98f4a50ac8ddd1b709c1e394b740000606800195f6b1bd040007068001c7848b6edabc85070005068001f3bed7030009068001a2e4b103000506800186fabd030007068001e6c90200180680011a01bb01b0010005038a01a502000bdb2aa109861ff58ecec8d9139388e2abcf08da8fcfce8106b182f68ec502f3afefefab01dee9c38fcd74dbeca6d33586ebb4bd1feac0b98b0ace95bdd909c6d5cad908a39aacb30397c798f302e188e49101f4c4a8c56f93b5ab46cec79d2586bcb913a187e50a8b9cbb05a5bfbf02e093b30187bff369d691239cdb22e6c915919d09cdd30683e70399f1018f000601cf01c71e89220bdb0bc908001801cf01a401001804c50110b902000bcf2a9709861fd9f193a3ef1382ddbee2a908d2d985a18706abc9eaa0e302f0f381e0ad01ddabb4a09b73f8a1bbc534d9c9b2ab1fcfac84cd0ac58ed6ef09bec2b1ef089adcffc70394ebbba502de9effed01f2f3d6e36eb4caad468699c924e6ee8f138da9f10a80f1af05a0fdb902ddaac70186cca568e9ed22f8cf22eccb14fbc909c3e70683e70396cd0190000601bb018b1e89220bcf06001a01bb01b801000501bb01b502000bd12a9909861fdfabe08bb1138680d3a0b708d497c8e09906acd5c6b5bd02f1b2c2f5b301ddd1c1e085748c9cac9b34e2d2d9f51fd4e4e9930ac6f6f8b109c093bdb1089c91f1d90395b194bb02dedba5f301f39dbfbd6ec7cbb34692a19724ed99911390ceef0a82cdf105a1f1a702dde6d90186e3bb68fbf322fed122eccb14ff9709c5b90683e7039793018f000601bb01951e89220bd106001a01bb01b40102000010ad02000bd52a9d09861feaa0f9dab5138cc6fc9cd308d794cfdebd06aeecfedef102f2b1c59fbf01de9ddcdfd974b4928dc734f4e5a9891fdfd6b29f0acac7bbb509c3b5d4b5089efbd5fd0396bcc6e702dfd3f1ff01f3f190f16eedcdbf46aab0b324f9ef95139798eb0a8686f505a3d98302dedefd018791e7699fff238ad522eccb1586b309c8dd0683e703989f01d2bf6ea13aa91e89220bd50bcb0a830983038101e701a5694d372321150f0b070503011310ac010201be00190101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1283component_01Block106 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1283component_01Block105 (.cons rankEight1155Head1283component_01Block100 (.cons rankEight1155Head1283component_01Block102 (.cons rankEight1155Head1283component_01Block104 (.nil)))))
      13 230 0x72601fb01001e2601118f0200050601f90100050601f50201000010ed02010000000c000e01c3010bbf29ef09861eeda0fdf4a712c1c6fedfb108b588ffb6ff0695ecffcabb02e782ffe7d501d7b4fff1b370eafff8ad33a4fffcc31ee2fffdf50aa0ffffa7099e80f2a7088fb5eeb7038a80a68d02dabccfbd01ecb3b0bb6bbaa1d545a5dcd923e8e0c712f3828109f38d9f058efbc102d9c9b70182ff8d67d9bd22c8bf22a4b314ded909b6d70683e703929d01d2bf6ea139bb1e89220bbf0bb30a830983038101e701a5694d372321150f0b0705030113118d010101b5000d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1283component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1283,1,false⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEight1155Head1283component_01Block106

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1283,1,false)] 1455 3 (10^21)
  exact box_closedBelow_iff_raw.mp rankEight1155Head1283component_01_closed
