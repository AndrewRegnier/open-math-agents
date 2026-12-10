import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1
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
  private theorem rankEight1155Head1223component_15Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1998 0xe0e1e0627031701180e030501020e0000000c020201010513181067130c360d0e21000b05ea01d52b93098613dad0e2a59108fad3a1859f06c8f0a0e1db02fe9be0acb501e5aaa09ad3789084d78d36cd8de1e320e1bbbad50af5e993c70aa88cfb833c000701b50184a98103000701b501caffa572f7cdcb07000901b501b5d49d03000e01b501a6815fa9ab2c8dd51e80fd12f3c90c83dd11000701b501dbfb02000801b501d501001a01b501d901000502e101d702000ed72b95098613dda8e9beab08fbefd2ede506c9e2f8bfb902fecff0f9f701e5c9c3e2e178a0b5e4bf36d4c6ff9120e5f7b2d70af7a7e69d0aa9c180f140000601ac01b8c0aafb04000601ac01bce4dbc77387a48908000901ac01b7f2ef03000d01ac0192b9fb5fa9ab2c93d71e80fd12f6930c85af12000701ac01dc9902000601ac01210ed703001a01ac01d601000505de010ee12b9f09860981fdcbf8c306cea0af948f0380d4c3fdc101e6e5f5cba778f2aba7b936f9e591f720fca38ae10afee183cb0ab0c59e9737000601af01baecb4dd04000601af01bde5a8f173d5d4bf08000901af01c38c8903000d01af01939ddd5fa9ab2cb1e11e80fd1383850c8dc912000701af01ddaf02000801af01e101001a01af01c9010005038301bb02000eed2bab09860989a7f6ebe706d3d0bdc6c303838da7cecd01e8a1cafbfb79d4d1f7e537a6bcc28b21978adaed0b87d8f3cf0ab8fdc1ab3a000601d401bdd4c0b904000601d401beffd2bd74b3dbb308000901d401d0c3f503000e01d40195b95fa9ab2cd5ed1e80fd1392c10c97b511000701d401dee302000801d401ed01001a01d401ba01020000080702031136361f05080a000000060101202101061301031917010c0c011024000a0d90010ef32bb10986098cfd8ca5b906d6a8c4dfdd0384a9d9b79301e8ffb5d4a57a85e59ffb37bce89a9521a4bec2f30b8c94ebd10abd99d2f537000601af01bf88c6a704000601af01bfcce7a374e2deed08000901af01d79feb03000d01af0194d1a75fa9ab2ce7f31e80fd139a9f0c9cab12000701af01dfbd02000801af01f301001a01af01b30101000010ad02000ef92bb709860990d2a1df8b06d980cbf8f70385c68b9fd901e9dda0accf7ab6f8c89137d393f29f21b1f2aaf90b90d0e3d30ac1b5e4bf40000601a601c0bccc9504000601a601c099fc8959d8f5d108000901a601ddfbe10898c6d907000901a601958d955fa9ab2cf9f91e80fd13a1fd08fee512000f01a601200ef903001a01a601ac01020000000f8b2bc9098606e188e1c4c503899ba0d9ab01ebf6e0b5cd7bcab2c0d3389696fabd21da8de38b0b9e84cbd90ace8a999d37000601ad01c4d8dddf04000701ad0181babb5ac4f99307000901ad01f28fc3089dc59907000a01ad01c0df5fa9ab2db08b1e80fd13b9970989cf11001101ad018b01001a01ad0197010103000606bf01109502000f8d2bcb098606e1fbb9a2a30389cfb1a6ed01ec9683fddb7bdae3ce85389dd097eb21dec9db8d0b9fc39eaf0acfbe9f8b35000601a901c594dfd904000601a901c29b96dd5ad0f9c508000801a90110f4ae95089ed0ef08000901a90196d4d95fa9ab2db68d1e80fd13bbe1098ae912001101a9018d01001a01a9019401000501a9018302000f9d2bdb098606e990f79093038cf0b692fd01ee90a0becb7cddecb99538d99a82db2282a99b9d0babb8b3df0adadecdfb34000601a901c8f4efa904000601a901c3e8f8ed5bb0fcd508000901a90186a3a508a7ae9f07000901a90197f4a95fa9ab2de69d1e80fd13d0b10994b912001101a9019d01001a01a9018201020000108102000f9f2bdd098606ea83ceedf1038da4c6e0bf01eeafc486d97cee9dc6c738e0d3a0892286e5939f0bacf786b50adc92d3e93a000601a301c9b0f1a304000601a301c482d58f5bbcfd8708000801a3011188c1f708a8b9f508000901a3019888a35fa9ab2dec9f1e80fd13d2fb0995d312000f01a3011f0f9f03001901a301108002000501a301e902000fb52bf309860391e1fdb59501f187cb9ff37ea2b9d9ed39b2c8e38322b7f8bbb50bbda893e70aebcf94a32e0006019d01cec586e1040007019d019dcc855cc181ad07000d019d01b4baa7030009019d0199e3e15fa9ab2eaeb51e80fd13efa909a2f112000f019d011e0fb503001a019d01e801000502be01e302000fbb2bf9098601f1e5b5f89d7ed3cd828339c8f4bb8d22c5aca3bb0bc1e48be90aefeba5ed28000601a101cff98ccf04000601a101c6eae0eb5ce582c308000d01a101b7dda903000a01a1019fcf5fa9ab2ec0bb1e80fd13f78709a6bf11001101a101bb01001a01a101e201020000010700810fdb02000fc32c81098601f2e2c498d57f9591b7cb39e6d9b0c522d79c83c30bc7ded6c10af5bbbda5320006019201d1e994b7040006019201c7d1d1f35d95848b08000d019201bc8c810300090192019aefb75fa9ab2ed8c31e80fd1481af09aba712000f0192011d0fc303001a019201da010005019201d502000fc92c87098639fd8588cf22e4cfebc90bcc9acec30af9d7ceef06dc91ff8103d39d9aa5029edbaaab01c89ee6d95db985a139abeeef1a88a6e10fd1e48708bfaf8303dcced7029dfc81019baba55fa9ab2eeac91e80fd14898d09aef506809902dd9701d1c16ddf31f11df71b0fc909fd09c70983038101e701a5694d372321150f0b07050301130fd4010200000fd1020b01030c11040b15100c040f01010e050201a500370101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block0 (.nil))
      32 2470 0x129f02000dd32a9109861ec998c2e8f112abf58ebef708ab9dfaf9d9068ed1da94fd02e3dfa8fdf301d5b998cbc56fe78cf0db32e985edb51ebf83c1d30a958195f109ccd5fe950998dbc98f0399c7aa8703889ec38501afc392836fd9a2df3ac186811a88a6e10ffabbe96b000e01b80195875fa9ab2986d308000701b801998b02001101b801d301001a01b8019e01000607d501d92a9709861ed6d0e6e6f312b3fda48ac508aef390b3ab0691a9e1ae9702e4fbdae6b901d69783a3ef7098a098f132ffb1c5bf1eccb7a9d90a99bd8df309d0f28fdf099ce0ef8d039afbaff50389cafaaf01b090a6e9708aaffd3adae2a35e000501b80181bddb03000d01b80188d0f55fa9ab2998d909000701b8019e8102001101b801d901001a01b8019301000601b801df2a9d09861ee4898ae4f512bc85b9d69308b2c8a5ecfd069481e8c7b102e6988cceff01d6f4edfc9970c9b3c1873395dd9dc91ed9eb91df0a9df985f509d58ea1a909a0e6958b039cafb5e3038af7b1d901b0ddbbcf70bbbd9b3af4bec55e000501b80188bfcd03000d01b801898ce35fa9ab29aadf09000701b801a2f702001101b801df01001901b801128902000508fe010df12aaf09861f8cb1f6defb12d49dfab8fd08bdc7e699f3069c89fe92ff02e9eda288d101d98eae859771dcedb9c933d8e0a5e71f8286c9f10aabacedfb09e1e2d68709acf6878503a0cbc7ad038efcd7d701b2c4fa8171cee4f55b000901e0019dc5a303000e01e001c0ad5fa9ab29e0f108000701e001b1d902001101e001f101001a01e001eb01010000150401402021101404040a0000001a0f130f181b0301011917010303060d1024000a1193010df72ab509861f99ea9adcfd12dca69084cb08c19cfbd3c5069ee285ac9902eb89d3f19701d9ec98ddc1728e80e1df33ef8bfdf11f8fbab1f70aafe8e5fd09e5fee7d109b0fbad8303a1ffcd9b0390a98f8101b3928ee771fff2935b000901cd01a4c79503000d01cd018afc9b5fa9ab29f2f709000701cd01b6cf02000f01cd01220df703001a01cd01e1010100001b211218060609060201051318150301101600070fc10111db02000dfb2ab9098612e1d69eb6ff08c3d5dfa4d106a0c7b4e7d502ebf1f58c9b01daaadfeddd72aee2fcc333fdfeb8cd1f98b2a1fb0ab2e68ba909e8e6f3ad09b3d49bd703a2f7d18f03919c899d01b3c5c7ab72a0d0a759000909e401a99de103000e01b201a48f5fa9ab29fefb1e80fd1280cb0bb9f306809914000501b201c101000801b201fb01001a01b201da01000502e7010dfd2abb098612e4aea5d09908c4f2918d9706a1ba8cc5b302eca685d9dd01daca83b5eb72bf9489f53485b7d5fb1f9cee99fd0ab4a4ddff09ea9af99b09b580d38103a3b3d3890391d5c6ab01b3dfa3cd72b0ffb139b0e5bd59000501b501abc98703000d01b5018bb8895fa9ab2a84fd1e80fd1282910bbbc50680db02dd9701d1d31b000701b5010dfd02001a01b501d70101000011c502000e892ac7098612f4bed0e7b508cc9cbc80bb06a6ea9af7e702eedee9aae901dc85d8e6bf73a1badaa134b28f868f1fb7d5ea890abd9cce8309f2d39caf09bd8b9efd03a69bdee50394aeb4ff01b4f9cd99739399ed39e287c962000501b201b9cceb03000d01b2018cafe55fa9ab2aa9891e80fd1291cd0bc5b10685ef02dd9701d3871b000801b2018901001a01b201c40100050ba0010e932ad109861381f6f4e5b708d2aab58b9906aba7d1ccbd02f0e3bcaeb301dda28acf8573f3b09d9b34d7ad98f51fce81c2930ac4d5ebb109f9d7b9d509c3e9b3cf03a8c7e8c70396cde6c501b5fa9ac373e5859f3a8b8ed359000501b201c5a5a903000d01b2018d93c75fa9ab2ac7931e80fd129ebf0bcdcb068a9502dd9701d49d1b000801b2019301001a01b201b501000601b2019f2add09861392879ffcd308d9d4dffebd06b0d7dffef102f39c9fffbf01dedddfffd974d5d6edc7358484c9891fe8e9929f0acdcddbb50a828fdce909cbf3ffcb03abaff4a30399a6d59901b794c48f74c79fdb3abcb0df58000501b201d3a98d03000e01b2018ba35fa9ab2aeb9f1e80fd12adfb0bd7b7068fa902dd9701d5d11a000801b2019f01001a01b201a301000601b201a72ae50986139ce7bce1bb08dec6a7a0d506b4a2bef5e902f4ece2b5c701dfdaeea09175979ba38f35a1e9bec11ffad8f2a70ad3c8a68d0a87dff4a109d1a5dcf303ad9ffc8b039b8cc9d101b7fbb5977588dc833add9ce758000501b201dcd6a503000d01b2018edb8b5fa9ab2b83a71e80fd12b8a30bddff0692e102dd9701d6c91b000801b201a701001a01b2019701010000000eb72af5098613b2a7f6ab8b08e8a9b5e58506bbb7fce3d902f88de7a1d701e1d58ae181769aa48e9f35ddb3a9b1209eb8b2b70adfbdbbbd0a9380a39109dc8997c303b1808bdb039ed8b2c101b9c997a7768bd4d33b9ef4f75f000501b501efb0d503000d01b5018ffadb5fa9ab2bb3b71e80fd12ccf30beb8f12000701b501d8b902000801b501b701001901b50111810101000010ef02000ec52b83098613c590a8dbc108f0f092c0ef06c1dae2f3eb02fafadbc0a501e3b083d9e3778cfbebfd3691c3f6f320bddbfac50ae9f3fe970a9ceccc9347000601b501b4a499b104000601b501bafd9d9571fa99db08000901b501a3df8d03000e01b50186b15fa9ab2bddc51e80fd12def90bf6cd11000801b5018b01000801b501c501001a01b501ee01000501b501e702000ecb2b89098613cd98bea78f08f4c5a7fac106c4b2ea8d8502fc978da8eb01e48deeb28d77be8f949336a7efcefd20cb8fe2cb0aeeaff6990aa188dddd40000601b501b5d89f9f04000701b501cab1fb72a99d9507000901b501aabb8303000e01b501c29f5fa9ab2befcb1e80fd12e6d70bfbc311000701b501dae502000801b501cb01001a01b501e60102000010e102000ecf2b8d098613d2c8ccd9c308f6fe8bcbcd06c69899c8c102fcffaec3ef01e4ccb5c2a977def1aef736b6e289d920d487d2cf0af1ad9bc50aa3f0e9b946000601b901b6d0a39304000601b901bbfdeabf72c8ca9108000901b901aef8a703000e01b901ea935fa9ab2bfbcf1e80fd12ebeb0bfee711000801b901a101000801b901cf01001a01b901e0010200000107008110df02000ed12b8f098613d5a0d3f2dd08f89abdb49306c78af1a69f02fdb3bf91b101e4ebd98ab777efa2bca936be9ba78720d8c3cad10af2ebee9b0aa5a4efa706dc91ff8103b78ca58d029edbaaab01bc97c6e172d8a0cf39abeeef1a88a6e110b196f90898c6d903dcced7029dfc810191fe8d5fa9ab2c81d11e80fd12eeb50c80b906809902dd9701dbbf6ddf31f11df7210ed109fd09c70983038101e701a5694d372321150f0b070503011310de010201bc003d0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block1 (.nil))
      28 2332 0x14ad02000cd5299309861caefacf92c71182c9c98b9107dea1b8bf9f05d698c383db02ca8b92eab501c686d88cd367def7a58d2f93f0b3e31ca5c3b8d509b796bdc708f4878d8308c3ecabb902fc82af8102ebf9b99301e481b5e75b000901cf018b859903000901cf01f7dc8503000501cf01ac8172a2ff268bd51e80fd16edb30e000701cf01a1f502000b01cf01d501001a01cf01ac0100050ef70118602708010f091107040d05030d000c04d101db299909861cbcb2f390c9118ad1ded6df07e1f6cdf8f105d8f0ca9cf502cba7c4d2fb01c6e4c2e4fd68908acda32faa9c8bed1cb2f7a0db09bbd2b5c908f8a39ecd08c7f1d1b702fdb6b4ef02eda5f0bd01e4edb9a97af0a4b739abeeef219adbd762000801ba0104fa87ab029dfc817ee7ef72d991269ddb1e80fd16f89d17000701b701a3bb02000a08f7010cdb02001a01b7019d01010000148502000ce529a309861cd2e684b7f711988a82d4e107e884c783cf05ddae80f1cb02cdac97d6c501c880f4cdc368e280909d2fcfba9ed31cc9a2f8e509c38bd2f708ffa7bbf308cecfe68902ffe2bed102efc5a28301dcc394b568d585b964000501b401c0b9e303001001b4017fcbd1569bd526bbe5178aa30c000701b501a68502000b01b501e501001901b501148402000504d0010cf929b709861cffcca786d311b2facad0e507f4a0b9998b05e6a8ee9af702d1b5bdddd901cab9d89ecf6a85eb96913099f6c49f1cf5faa8f909d1fe8dd3098daff6bf08dc8c8fad0384bad29502f484858f01df9c838969f8dc9d39abeeef1ff1dbef63001201e3019395569bd526f7f917aeaf0b000701e301ab9902000b01e301f901001a01e301d5010100000401011815010b0706026413011816020316120000000608040519102006060c083f01010e2a000a109a010cff29bd09861d8d84cb84d511bb82e09cb307f7f5ced2dd05e980f5b49102d2d1efc69f01cb97c2f6f96ab6febea730b0a29ca91d83ae90ff09d6ba85d50991cc888908e091b5ab0385eed88302f5b0bcb901e083bdef6aa9e9bb5b000501b80180bfd903001201b801cf83569bd52789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801c701000502ed01bf02000d8329c109861d95ffb8ae8111c0b2eecee707faaeb2a3e905eae6a4efcd02d3ba90e1a301cbd68a87956ad7e0d98b30bf94d7851d8ca6818309d9b7ab810994b493e508e2eaa3ff0386e6dbf702f6a3b6d501e0c8bab36acac7cf5e000501b5018aacf503001101b50181f6f7569bd527968317c0b50c000701b501ade302000b01b5018301001a01b501be01020000000d8529c309861d9abcef82d711c38af5e88107fbcae48caf05ebd8fccdab02d3eea1aee501cbf5adcfa36ae891e6bd30c6cdf4b31d90e1f98509daf5fdd70995e899d308e496dba90387a2ddf102f6dcf3e301e0eaf8d56adaf6d939abeeef208fa3c369001101b801828af1569bd5279c8517c4830ca8c306809903aea515000901bb01210d8503001a01bb01b901010000138702000d9d29db09861dd09dfefadf11e3abcc96b9088a9fb9f2f705f6b999b29302d8dfe8d0fd01ceecd8b0cb6cacdf8795319ffcd4db1dc6b1999d09ece5dddf09a6d8dffb08f4abf3a1038cf2f5a902fc8ed18b5b000601bb019fabd103001901bb0183faa95fa9ab27e49d09000701bb01ece502001101bb019d01001901bb01138602000501bb01ff02000da129df09861dd998eca48b11e8dbdac8ed088cd89dc48305f89ec8edcf02d9c889ec8101cfab9fc0e76ccdc1a1f931aeef8fb71dcfa989a109efe3838b09a9c0ebd708f784e1f5038deaf99d02fd81cba755000601bb01c089e503001a01bb01a29d5fa9ab27f0a108000701bb01f08902001101bb01a101001a01bb01fe01000501bb01fb02000da329e109861dddd6a2f8e111ebb3e1e287088df4cfacc905f991a0cbad02d9fc9ab9c301cfcac388f56cddf2afab31b6a8ace51dd3e581a309f1a1d5e109aaf4f1c508f8b1999f038ea6fb9702fdbb88b555000501bb016cd0b8ef04001901bb0184b6975fa9ab27f6a309000701bb01f1db02001101bb01a301001a01bb01fa010005038e01e702000dad29eb09861df489b4a08f11f8ec85e089089482c8b7a705fdced7a08302dc80edbd8d01d0e6f4f1bb6dafe7f2a531dbc6bfcb1dea90d9ad09f8daf38f09b1f98eeb08ff8fadf10390d384f902ffdab9fb01ac83cccd6da2a4a139abeeef62000501d301d1e48703000d01d3018599f95fa9ab2894ad09000601d3010af9f503001101d301ad01001a01d301e6010200000201050116023013150c2002080101011016000705f20112cf02000db929f709861e8ef9fc9c931288fcb0f7a5089bacf3aacb0682fee5d2b702deb9d18e9901d2a2caa28f6e928ec2d132889defdf1e84f8a9b90a81d2e39309bab1b1ff098799f9ed0393bb90d50382b3a8cf01acf4e2c96e84bedd39d1cbc363000501bb01dc88fb03000e01bb0191d55fa9ab28b8b908000701bb0183e102001101bb01b901001a01bb01ce01000501bb01cb02000dbb29f909861e93b7b2f0e9128bd4b890bf089cc9a593910683f1bdb09502deede1dbdb01d2c1edea9d6ea2bfd083328fd78d8d1e89b4a1bb0a8391b5e909bbe5b7ed0988c6b1970393f792cf0382ece5dd01ad8ebeeb6e94ede739da94f962000501bb01deb4a103000d01bb0186a5cf5fa9ab28bebb09000701bb0185b302001101bb01bb01001a01bb01ca0102000012b902000dc52a8309861ea9eac4989712998cdc8ec108a2d79e9def0688aef484eb02e0f2b4dfa501d3de9fd2e36ef4b592fd32b4f59ff31e9fdff9c50a8acad39709c2e9d593098fa4c5e90396a39cb103858c97a301ae8f8c956ee6d9993a85848768000501bc01ea8cdf03000e01bc0189b15fa9ab28dcc508000701bc018dcd02001101bc01c501001a01bc01b80102000001070081000dcd2a8b09861ebbe09eeaef12a3ecf8f3a908a7c8e5c087068bf9d2fbe302e2c2f795ad01d4dbadf39b6fb5f9c8c532d2da95ab1eb1cfd9cd0a90c59def09c8b9eccb0994d6a391039893a4990386f28bdb01aef5fd9d6fa895c13aa7a9df1a88a6e10ff3b9f70898c6d903dcced7029dfc810187d9995fa9ab28f4cd1e80fd1280cb0b949506809902dd9701d1c16ddf31f11df7220dcd09fd09c70983038101e701a5694d372321150f0b070503011312a9010101bf00350101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block2 (.nil))
      25 2083 0x213a5a0c0c060c160e0d06060c0000001f050e041d0115120819181102060e1f00071a011f2e02041306130401170111070e050104011213000b07ca019128cf09861b96d28cd3db10a797d4b29d0bd2eca9ffa707b4dc9adcd305b7dd9c90df02bc9ede9ef101bddf9ef8f763b1f1dde92d96d6cdc71b8dcdc8910984c4c2db08c49dc5e7089685d2a502ec89eccd02dcd79bb701dab98dfb5c000901c0018cc48703000901c001dd9c8103000501c00185cd6dbdb324bf911e80fd15f2d70e000701c001a8d302000601c001d51df7230c9106001a01c001f10101000015df02000c9728d509861ba48ab0d1dd10af9fe9fdeb0bd8cdcbd9f107b8b1b096a505bab5a3a9f902bdbb9087b701bebd89d1a163e38585ff2dad82a5d11b9b81b097098980badd08c8b9d7b1089a8af8a302edbdf2bb02de83d2e101dba591bd66000901bd019cf39103000901bd01dfc7a7029dfc8179c1bb6df3c524d1971e80fd15fdc116000701bd01aaa502000501bd013cf31df7230c9707001a01bd01de01000609b5019f28dd09861bb6808ba4b510ba8086e2d30be0a4cdfda907bda2f7b8bd05be8082a0f102bf8bd2bdbf01bfba97f1d964a4c9bbc72dcae79b891bacf1909f098efb85b508ce89eee9089fbcd5cb02efadfaa302dfe9c79901dcb596955c000901bd01b2dcc903000901bd01e2d6af03000501bd0191a36ebbdd24e99f1e80fd168bf90e000701bd01acbd02000601bd019b1df7230c9f06001a01bd01c501000601bd01a328e109861bbefaf8cde110bfb09595870be4908f8f8507bfdbdb89c905bfe5b1dcad02bff3f3d8c301bff8df81f564c5abd6ab2dd9d9d5e51bb5e980a30991f8aae108d0f1fac508a295c49f02f0a5fe9702e0dcc1b501dcfd98c15c00090caf01bdd1a503000901bd01e49df3029dfc817ab9976edfe924f5a31e80fd16939516000701bd01adc902000601bd01af1df7230ca306001a01bd01b901010000000cab28e909861bd0f0d3a0b910ca90b1f9ef0bebe791b2bd07c4cda2abe105c3b090d3a502c1c4b68ecb01c0f5eda2ad6586f08bf32df7becb9d1bc7d8e0ab0997f2f5b908d6c291fd08a7c7a1c702f29685ff02e2c2b5ed01de8d9d9963000901d3019da7e703000901d301e7acfb03000501d30188ff6fa881258dab1e80fd16a1cd0e000701d301af01000604fe013dd71df7230cab07001a01d301a1010100005a110e0302040c20040212010c12000b01d101af28ed09861bd9ebc0c9e510cfc0c0aca30befd2d2c49907c78685fced05c595c08ee102c2acd7a9cf01c1b4b4b2c965a7d2a6d72e86b185f91bd0d0d0af099af09ae508d9aa9dd908aaa0909b02f38e89f302e3b5b08901ded59fc55c000901d101a7e1bb03000901d101e8f4bf029dfc817bb0f36fcc8d2599af1e80fd16a8e916000701d101988f02000b01d101af01001901d1011595010100001e1212010a2b161a15040a11000a0992010cbd28fb09861bf999bf9abf10e2a8f2dcd90bfd8af6c29b07cfcce2d8d705cbb8a69ef302c599cbc89d01c38fadabab669aaa84b52ebac1d3bb1beff498bd09a5a6ddbf08e396c6db08b3d793c102f6b297c902e6c7dbeb01e0d1a7df5d000901da01ccaba103000901da01eeaeed03000501da01bcc970cab725c3bd1e80fd16c28b0e000701da019bdd02000b01da01bd01001a01da01ed010100001f033101180e05010103051116040e0406011218000707b90114e302000cc128ff09861c8294acc3eb10e7d9818f8d0c80f6b7d3f707d285c6a9e305cd9dd5daaf02c681ece3a101c3cdf4bbc766bb8c9f992ec9b48e971bf8ec88c109a8a482eb08e5fed2b708b6b0829502f7aa9bbd02e7bad68701e199aa8b61000901bd01d6e4f503000901bd01eff6b1029dfc817ce4bd70eec325cfc11e80fd16c9a716000701bd019ce102000b01bd01c101001a01bd01e201000602fd01c7298509861c8fccd0c1ed10efe196dadb0c86d7d9aec107d5dadbe3b505cff5dcf3c902c79e9ecbe701c4abdf93f166ec9fc7af2edfdfe6a11c869ff0c709acdffaed08ea9ae48108bab5a89302f8dea1ab02e8e78db101e285adcd5c000901c001e6bbb303000901c001f2a1d703000501c001a0ab71a4d525e1c71e80fd16d4910e000801c001a701000b01c001c701001a01c001d101000502fd01cd02000cc9298709861c948a8796c310f2b99df3f50c88cdb9f7af07d6f78dcbfb05d0e8b4d1a702c7d2af99a901c4cb82dbff66fcd0d4e12ee79983cf1c8adbe8c909ae9ecdc308ebcee9ef08bbe1dfbd02f99aa3a502e9a0cabf01e2a9aee360000901bd01ebd89d03000901bd01f385b903000501bd01b4a571b6db25e7c91e80fd16d7df0e000701bd019ee902000b01bd01c901001a01bd01cc01000502f7010ccd298b09861c9d84f4bfef10f7e9aca6a90c8cb8fb898b07d9aff19d8705d2cde48ce302c8bad0b4ad01c589c9ec9b679db2efc52ef68bbeab1c93d3d8cd09b19bf2ef08eeb6f5cb08bebace9102fa92a79902ea93c4db01e2f1b18f5d000801ba0120f691f104000901ba01f4ccfd029dfc817ddc9971dae725f3cd1e80fd16defb16000701ba019fed02000901ba01230ccd03001a01ba01c10101000014b302000cd3299109861caabd98bdf110fff1c1f1f707dd8586d6d905d5a5eba5fd02c9d7829cf301c5e7b4c4c567cec697db2f8cb796b51ca187c0d309b5d7eaf108f2d3879508c2bff48f02fbc6ad8702ebbffc8501e3ddb4d17af0a4b739abeeef2185e8af0fd1e4870898c6d904f6f8a3029dfc817e98877290f92685d31e80fd16e9e50ca8c306809903a1b301d1c16ddf31f11df7220cd309fd09c70983038101e701a5694d372321150f0b070503011314b2010201bd002f0101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block3 (.nil))
      25 2872 0x107008118ab020008000601e80119defbcbc4950fb8fdada8f30b8490b2d4890782d0a09e9d0592ff8f8dd103d6dae69c8324000601c401029ab6bdaab506000601be010180b084cdbb06000501b8013bf4a4a49305001901b3010505ff010a01ae010505ff010501a90101c694e4af05003d01a4012a01001b01a40118aa010c97024d9cf2e2ccbf0bbf27fd098602abc5b5b4df01b3dcececb95e9294b8e72ae5ac99e919d6b48fbf08c7bc8595088ac7d5c907dee7f5eb02d8ed9cc302caa2d1f901cef4ddf57af0a4b744fc9fa71faceba912e7d9ff09b7ecb304bda1cf02c9b4eb72d3c36de6f922c8bf1e80fd14ded976000701d701929d02000601d701bb1df71e0bbf06001901d7010c9502000502f501ff020003000601d90119f5aedcebc30fc6b5d1a6f50b8ddd95c0af0788de99a8fb0597bcc5e2a703d9f4b1eae502adca88b8a9029cac9df3a330000601a90101819fdf85ed06000501a3013ca8b4f1d5050065019e01270bc903001a039b01fe010c87024de08c96c2c90bc92887098601b4f99ed4ff5ee489fbe12b8acaaccf19ecdfe7c908cef5a2c30891cbf2ef07e5c68abd02db99a6a502ccc283bf01d0a8e3e37af0a4b745b8a1a11fc88f8f12f8898909f5e097059ba1ad02cbd3bd73b7a56ec6bf22e6c91e80fd14f0df6f000701fd0194fb02000601fd01ed1df71d0bc906001a03b001ff0104000017f7020009000602940119f9ec93c0990fc98dd8c08f0b8fd2f6899d0789facb91c10598af9dc08503dac6a7addf02adfe9985eb029cddb19bb930000601e4010181b68addf706000501de013cb2ebb4af05001901d9010503b1010a01d4010503b1010501cf0101c7e3d9fb05000603b10194fffefb018ed9c0a17af0a4b75ee8dcb75ae7c09515003901b3012f0bcb03001a03d501f601010204050005010101041505530904010101100d130116054dedc4bac0cb0bcb2889098601b598c29d8d5ef4bb89932b9283c9fd19f19bdfcb08d0b3f5990892fff8dd07e6f2c1e702dbd5a89f02ccfbc0cd01d0cce4f95ee8dcb753000503c001cdc9bd03000902a201c1f89b03000502a201cb9f68c5e122eccb1e80fd14f4ad0e000702a20195c102000502a20139f71df71d0bcb07001a03c001fb010403000703e8010602a3011a82e780e9c50fcebde6f2c30b93beb79af9078cb3aee2cd059a94ccfbc103dbea92b3d302aee6baa0ef029dbfd7ebe530000601f3010181e2e28e8b06000501ed013cc7d8b9e305001901e8010506ed010a01e3010506ed010501de0101c8a8d6bf05000606ed0195b3b7bf018f8ae2ad09000506ed0189bacb5b86ed914e98f4a345dca2b742e2f29539abeeef31e6bd952fd8f68f28fae1bd1fd8be991eacf9db1df0d7f31ccefa89330031019e01380bcf03001a03a001e501000503a00188b582bccf0bcf288d098601b5d789ada95f959da3f72ba0f684d919fa93cfcf08d3b19ac50895e884b907e9cbb0bb02dccdac9302cdeebae901d194e7a55f89bacb420005028201d8be99030009028201c3bfdf029dfc8173f39368e9ed22f8cf1e80fd14fbc916000702820196cd0200060282018b1df71d0bcf06001a039a01f2010300000502180444180b0b020c0101050401011000000014151a410705180608010924000706ae0107088c01000002000601d9011a87a4b7be9b0fd195ee8bdd0b95b497e3e7078dcfe0cb93059b87a4d99f03dcbc87f6cd02af9acaeeb1029df0eb93fb01b5f6acf5b70181f98de6953c0005019d013cd28efcbd050065019801270bd103001a03ad01dd010bf3024e95eda6bad10bd1288f09865fa5ceb1a92ba8afa28719fecfc7d108d4efed9b08979c8aa707eaf7e7e502dd89ae8d02cea7f7f701d1b8e8bb5f99e9d5420005029501ddf8c7030009029501c4a3c1030005029501878d68fbf322fed11e80fd14ff970e00070295019793020006029501951df71c0bd106001a03a801ee01030000110c57270c0d0e0802010a10000a03aa01cd02000300060283011a909fa4e7c70fd6c5fcbe910b999fd8f5c3079088c49c9f059cecd494db03dddff2fcc102b082ec89b5029ed391e4a701b6b4f485d30182a5e596a95fc6b0cc8d3ce6fc81f146001901bd010503aa010a01b801029edbaaab05000501b30101c99091a501ac83cccd019680cca5018fd4d5bf7af0a4b75fbac7e95bb5f0cb4e98f4a3240039019301300bd503001a038501cc010be7024eb0ddeeb6d50bd5289309862bb7a1dce31a87c7b7d508d7ed92c7089a84968307edd0d6b902de81b28102cf9af29301d280eae75fbac7e93d000501f201e8eda303000901f201c5eb8503000501f201af81699fff238ad51e80fd1586b30e000701f201989f02000601f201a91df71b0bd506001901f2010be6010400000802302c040f070111160a010c13000906ce0117b502000bdb289909861a9dd7c8e5c90fdece9289df0b9f80fad08d0793ddd9d5f1059fc4dbadf503dfd5d3c5af02b19f9df1fb029fe6cbdce901b792deddfd0182e8e89ec75ff7c3f4a33d869fc9ff2bcdcdb4ed1a94fb9fdb08dca98ac9089ea0a7cd07f1d5fcb706dc91ff8102dfb5b7ef02d0c7a9bd01d2eceea95febd58739abeeef1ff99cad0189000901cd01c896ab029dfc8174eaef69d691239cdb1e80fd15919d16000701cd0199f102000501cd013ac71df7280bdb07001a01cd01b40102030006039001000be728a509861ab8c890e1cd0feedebda0fb0baac3be85a1079b8884c99505a4f4e9e0a903e3c194d78b02b3d881c38702a28dbfcded01b8ceb48ed160d9eac4cf2bfaa4e5811aafe2efe708e5a0facd08a6d8cae107f9e0c8b302e29dc3cb02d3a0989101d4c4f5ad60cdefc36e000501c30199fac103000901c301ccecf7029dfc8175e2cb6ac2b523c0e71e80fd15a6f116000701c3019d9502000601c301831df7250be706001901c301178501010000000bf328b109861ad3b8d8ddd10ffeeee8b8970bb68681bab507a2b2afbcb905aaa4f892dd03e7acd5e8e702b690e5949301ba8a89bfa561bc9194fb2ca6fc95951acacabff308ee98ead108af90edf50881eb94af02e585cfa702d5f986e501d69cfcb16a000901ca01bad8d503000901ca01d1c3c3029dfc8176daa76baed923e4f31e80fd15bcc516000701ca01a0b902000601ca01bf1df7240bf306001a01ca01d9010100000107008116bd02000bfb28b909861ae5aeb3b0a91089cf859cff0bbddd83dded07a7a3f6ded105adefd789d503e9f4abf4cf02b7e1a7ca9b01bb8797dfdd61fdd5cac32cc4e18acd1adcba9ffb08f493b5a908b4e185ad08879cf1d702e6f5d78f02d7defb9d01d7ad818970000901de01d0c28d03000901de01d4d2cb029dfc8177aa8f6bf6f123fcfb1e80fd15cafd16000701de01a2d102000501de013be71df7240bfb07001a01de01bc0102000005100202260406040e03031701490e140009038d01169302000c8728c509861b809efbacad1099dfb0b49b0bc99fc7938107aecea1d1f505b39fe5bc8903eddfed86ab02ba9a8b9ba701bcc2ed90b162dffc9aef2cf1b8bae11af7a1f08708fd8ba5ad08bd99a8c1088fa7bdd302e9dde2eb02dab7e9f101d985888d67000801c00120f1a0a104000901c001d9a99703000501c001a1eb6ce39524a1871e80fd15e0d10e000701c001a5f502000601c001a31df7240c8706001901c00116920102000015ff02000c8d28cb09861b8dd79faaaf10a1e7c5ffe90bcf80e8edcb07b2a3b78bc705b5f7ecd5a302bbb6bd83ed01bda0d7e8db63918fc3852d87e492eb1b84d5d88d0981c79daf08c1b5ba8b0893ace3d102eb91e8d902dbe4a19b01d9f18bcf7af0a4b739abeeef2181cfab0fd1e4870898c6d904dbd4bd029dfc8178ddd96d99a724b38d1e80fd15ebbb0ca8c306809903a7c701d1c16ddf3cc11df7230c8d09fd09c70983038101e701a5694d372321150f0b070503011315fe010201c4002d0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block4 (.nil))
      23 2823 0x1aeb020004000601d80118d48bad83ab0ee5d3ce9bcd0ac8ce8181b712000c01c60103c2efab80bd06000601c001028ec2e6cd8b06000601ba017afbbaa38505000501b50139b18a90ad05006501b001270b8103001a038501ea010db90249fca2878a810b8127bf098606dce097f5a304f79befb3ef029ef5b2d1e101ac939eb1875a96a299d928febe8bd718cbf287810899a682ab07defa9ff707b586c2d502caa8dffd02bcacebc701c698b9cb56000501d5018893991e83da9712829cc10984f88d04a58cf102bbc3d56de8fd6996c7218e811e80fd13eee726000701d50181a302000601d501851df7200b8106001a038501b501000816f6011a9b020004000601d30118f3b9abd4850ef8bc80cc830ad686a4ffb912000c01c10103c7ace1d59306000601bb0102919aede6a506000601b5017c97ec8bcb05006a01b001260b8f03001a03ac019a010d9d024adaac82fc8f0b8f27cd098606e5a6f4d18d04fdbed5c48102a1e2a6f0af01adee97a9e95b88f9f7b729b2ced99918eb95cf8f08a3dcc58507e8e6c8f907bebdc5fb02cdccedd302bfbf97a901c894c1e556000503ac01dc95f71ea9f2d9129991cf0990b7c304aac79f02bed4fb6ef4d36a9ca921b88f1e80fd14888926000701fc01858d02000601fc01cb1df7200b8f06001a03ac018d010400001a85020009000601fe0118fcb498fdb10efdec8efeb70ad9f1e6919512000c01ec0103c8d0ccdb8706000601e6010291fd94b6d106000601e0017cc4c3bbdf05000501db013a8ef4e8d705001901d6010503c3010a01d1010513f5010501cc0101c09e8ac301ac83cccd018fafe7c30189a7e2f97af0a4b75b9eb69f57b0cacd20003901b0012f01001b01b0011a84010d83024af59ccaf8930b9327d1098606e7dfd8a29904ffa484ffbd02a2cac88bb301aeacdeba855ba9dc929b29c1c193f518f48dbf9308a6d9eab107ebced4d507c196b4cf02cec4f1c702c0b291c501c8dcc4917af0a4b742f496db1eb4e7b5129fd7d30993dbf704ac8ee302bfc7cf6f9cc76ac2c521c4931e80fd148fa50182000801f2019901000601f201df1df7200b9306001901f2010d82010400000e0401260a78120402181503020c060516000b13ec010601dd011980f1cfd2870f80c49697d10adbe7c6da8312000c01cb0103c9a2c29e8106000601c5010292aea7dee706000601bf017cdaef93e905000501ba013a99ababb105001901b5010506ee014c01b001280b9503001a03cd01f9010cff024b82d4eef6950b9527d3098606e8fc8a8adf058096dcdd9b02a2fed8d8f501aecc8282935bba8d9fcd29c8fab1a318f8c9b79508a898bd8707ed82dac307c2c2ebf902cf80f3c102c0ebced301c980c5a7560005029d0180978d1ebaa1e312a2fad50995ae9104acf2c502c080f96fb0c16ad5d321ca951e80fd1492f3260007029d0186df020006029d01e91df7200b9506001a03c701fc01030000060d051008160205130f0918180d07010316000503c701030401021a1803751305180311100c0f000910b401140502010211070c0c061712010f091a0a0d1213000a109a010601d8011989ecbcfbb30f85f4a4ca850adfd387ebdf06ebb4eddbeb18000601c00103cac6ada3f506000601ba01029390ceaf9306000601b4017d87c6c3fd05000501af013aae98b0e505006501aa01270b9903001a03a101e3010cf9024b9dc5b6f2990b9927d709860581fc8c98d702a3e6f9f3f901af8ac992af5bdaefbab129d7ecebff1981c1a79908ab95e2b307efeae69f07c59bdacd02cff8f7b502c1dec8ef01c9c8c7d350000501f7019897f11ec596bf12a9c0d90998d2c504aeba8902c0f3cd6fd8b56afbef21d6991e80fd149a8f26000701f70187eb02000501f70137fd1df71f0b9907001a03a101f10103000018020f060102281b0203080e0218020a0c011200001a0008039f01c5020003000601dd011997a4e0f9b50f8dfcba95d30ae5b4a9c6a906ef8a8395bd18000601c50103ccbc8dece306000601bf010294a488a7d506000601b9017dcac9cc9b05000501b4013acdbbf8f305001901af010506bb014c01aa01280b9f03001a039a01c4010ce5024bc5eea2ec9f0b9f27dd09860584d493b1f102a583abdcbf01afe8b3ead95c8c82e2c729ee98c489198ef58f9f08afd1dab507f486f7e907c9a180cb02d1acfda302c38b809901cab4cb9550000501f001bc99871ed5c5c912b3a9df099dc99304b0e5af02c29fcb7094a36bb59921e89f1e80fd14a4f926000701f00189bd02000601f0019b1df71f0b9f06001a039a01e20104000010030218051206300e060418020a0206040112180008039c019d020003000601d80119a99abbcc8d0f98dcd6fabb0aed8babe9e106f3fbcab7d518000601c00103cf83e3f8cb06000601ba010295e8d5c8ad06000601b4017ea3f8acc305000501af013af79683db05006501aa01270ba703001a03a1019c010cd3024bfbcfb2e4a70ba727e5098605889ef2a8e902a6d3ee92c701b0e5c28b915ccdc7988f2a8bfdb9c119a0e4efa708b5cca58d07f9d78fa107ced2ddf302d39d858b02c4f0f4d101cbc4cfed7af0a4b743ec9acf1eebaf8112c0b5e709a491fb04b3f4b702c484f370e48b6c81d12280a71e80fd14b3b17b000701f7018bd502000601f701c31df71f0ba706001a03a101ce010400002202150317110701090c0216031b0b0503010101141a000706c4011989020004000601dd0119b295a8f5b90f9e8ce5acef0af0f6ecfbbd06f6b4ae88e118000601c50103d0a7cefebf06000601bf010296cafc98d906000601b9017ed0cfdcd705000501b4013b8c83898f05001901af01050389014c01aa012801001b01aa011988010cc7024c96bffae0ab0bab27e90986058a84a1e4a502a7bc8fadcb01b1a4899bad5ceea9b2f32a9aeff49d19a9dcdfab08b8c9cab907fcbf9afd07d1abccc702d49588ff02c5e3eeed01cc8cd29951000501e901849bb31ef6a3dd12c6fbeb09a7b6af04b5bbfb02c4f7c7718bff6ca7ed228cab1e80fd14bacd26000701e9018ce102000601e901d71df71f0bab06001a039301c4010400000107008118ff02000d000601e70119b6d2dfca8f0fa0e4ecc6890af2eccdc4ab06f7d0dff1a718000601cf0103d0f9c4c1b906000601c9010296fc8fc0ef06000601c3017ee6fbb4e105000501be013b96b9cbe905001901b90106dc91ff8105000a01b401029edbaaab05000501af0101c3deb3fd05003d01aa012a0bad03001a03ab01fe010cc1024ca3f89edead0bad27eb0986058af6f9c28302a7f09ffb8d01b1c3ace3bb5cfedac0a52aa2a991cb19ae98d7ad08ba889d8f07fdf3a0eb07d2d883f102d4d18af902c69dabfb01ccb0d3af500005028101909be51efbde8b12ca9eed09a988c904b69fdd02c5b0f1719ff96cbafb2292ad1e80fd14be9b2600070281018da7020006028101e11df71f0bad06001a03ab01bf010400001f1d0608180a1501020c0c180d07010410000000360604160a182e020f091503030b0a01102a000a0384010601d80119c48b83c8910fa8ed8291d70af8cdef9ef506fba5f5aaf918000601c00103d2efa58aa706000601ba0102988fc9b9b106000601b4017fa9febcff05000501af013bb5dd93f705006501aa012701001b01aa0118e1010cbd024ccca18ad8b30bb327f10986058dcf80db9d02a98cd1e3d301b2a197bbe55dafede8bb2ab8d4e9d519bbccbfb308bec4959108828fb2b507d6dda9ef02d68590e702c7c9e3a501cd9cd6f17af0a4b744b49cfb1f8c8d9512d487f309adff9704b8cb8302c6dcef71dbe76cf4a522a4b31e80fd14c9850ca8c3068099038ef901d1c16ddf38ff1df71f0bb309fd09c70983038101e701a5694d372321150f0b07050301130cb0010301ae00250101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block5 (.nil))
      18 2239 0x140414020213071516020113310d000503cf01080c041812020301140416021b150f05040112000b0de9010601dd01178efcc7f5e306000601d70109f490e7fbcf06000c01d10103a6daf7fec506000701cb01fdd094e5c305000601c50173a4b7ffcd05000501c00135e6ab99b505001401bb0106f9e3c09d05000506da014c01b1012801001b01b10120830110850245acf5d7e1a90aa926e709860defb191c6d506a6ff87fd9b04cfe5db97c7028cffd7ff8901a1b381cc9f54c5b1ccc126b6e7ffef1787a4e6a907d7e1cce307a1889e8f02b5d88a8502a8cbeadf01b9e886837af0a4b73df882811c93d2af10f297e908bcd7950482e79902a7e99d66fb8562cddf1f85a91e80fd12cfff0ca8c3069ad502e99b01d8dd6ddf33cd1cd5200aa901980019028801108101030000040210020503261d03180218020a060402011800060ac40172020215350b0c0d081c080606050e0f000b0ab0011fcb020004000601d801179cb4ebf3e506000601d20109f9f289d69906000c01cc0103a8d0d8c7b306000701c601fee3cede8505000601c00173e7bb87eb05000501bb013685cee1c305001401b60106fde8e69b05004c01b1012701001b01b1011fca010feb0245d59ec3dbaf0aaf26ed09860df7b9a792a306aad49db6ed04d2bde2b0e1028e9c89e7cf01a290eca4c954f6c4f4d726cd93d7f91794d8ceaf07dc9dc4e507a5a4afd902b78c8ff302a9f8a28901bad489c57af0a4b73e9c83971ca481b910fc80ef08c1cde3048592bf02a9959b67b6f36387891f97af1e80fd12dae90ca8c3069ea302eaed01d9db6ddf33eb1cd5200aaf0198001902a9010fe502000506ef0101191a0e030502541b211a15020e0e000a078f010602960117e8c98d939b0600060290010a9ac3f3ace706000c028a0103b3c1a6b9cd0600060284010285a79788fb06000601fe0176e3a1e19505000501f90137b6edcfbd05001901f401050ded010a01ef01050ded010501ea0101b7ac83e10500060ded0188df82e10182faf0b37af0a4b75782a4d553aba4cf4e98f4a33fe889e93d8ed6cb39abeeef2dcaabcb2bd3d09128fae1bd31003501b601350ad103001a039001ad010ed70247b9dba7b9d10ad1278f09860ea592a1bedd06bfb6eca89304e1dbb5ea9f029592a48db101a6a4c8eeb7578d87d8a927cbe0cb8717e0d3c6d107f5c6c29b07bd9993a70794dc92e502bf88b18d02b1c9b0f701bfb89dbb7af0a4b73fe889e91d80e1c711b3d49108ddc39d0492b2c102b0e3e56a8a8d65cbf71ffdd11e80fd13989708dcb906809902f4930190000601da01951df7210ad106001a039001d601030000010700811d8102000d000601d80117f681b1919d06000601d2010aa0a59587b106000c01cc0103b5b78782bb06000601c6010286bad181bd06000601c00177a6a4e9b305000501bb0137d69197cb05006501b6012701001b01b6011d80010ec50247e28493b3d70ad7279509860ead9ab78aab06c38c81e1e504e4b3bd83b90296aed5f5f701a782b3c6e157be9b80bf27e28ca39117ee87aed707fa82ba9d07c1b5a4f10798e1b8e302c0bcb6fb02b2f5e8a101c0a4a0fd5d00050290018c8aff1d9190d111bdbd9708e2b9eb0494dde702b28fe36ac5fb6685a1208fd71e80fd13a38108e1af06809902f5e52f0006029001b31df7210ad706001a03c601c001040000010403022608010114045a190201070d1e020e040401161c000518011a1701180e0a1302020113030119020a0a031213000c03bc01d5020003000601d8011883b9d58f9f06000601d2010aa686b6e1fb06000c01cc0103b7ace7cba906000601c6010287ce8af9ff06000601c00177e9a7f1d105000501bb0137f5b4dfd905006501b601270add03001a03bc01d4010eb702488aacffaddd0add279b09860eb5a2ccd5f906c6e1979bb704e78bc49cd30297cb87debd01a7e09e9f8b57efaea8d527f8b7fb9b17fbbb96dd07febeb29f07c5d1b6bb079ce6dee102c1f0bce902b4a29fcb01c190a4bf5c0005028601b08c951da1bfdb11c7a69d08e7b0b90497898d02b3bbe16b81e966becb20a1dd1e80fd13adeb260007028601f7b7020006028601d11df7210add06001a03bc01aa01040000061d02030c39160104180d0304050e140005160122170309250216010111071a110302011011000b0785011c9d020004000601d8011895afafe1f706000601d2010aadddb985b306000c01cc0103b9f4bdd79106000601c601028992d89ad706000601c00178c2d6d1f905000501bb01389f8eeac105006501b6012701001b01b6011c9c010e930248c08e8fa5e50ae527a309860ec082e9bae106cbd2debdcf04ead6a393cb02999bca94c501a8ddacbfc358b0f2de9d28969cf0d3188daaf6e50884b8fcf707cba1cdf307a298bc8902c3e0c4d102b688948301c2a0a9977af0a4b740e08ddd1db7a99311d4b2a508edf9a1049a989502b5a1896bd1d1678b8320b9e51e80fd13bca30188000702ad01f9cf02000502ad0135f91df7210ae507001902ad010e8e01040000121631090f01180614170a11000a03e3010602b10118bdd89bdbfd0ed89baa9dcb0abf819e959112000c029f0103bfd5dfb1db060006029901028ccd86849d0600060293017a8bdfead3050005028e0138fcf9c2eb05001902890106dc91ff8105000a028401029edbaaab05000501ff0101bcbba2e701ac83cccd018cc7dbe70186cef4a57af0a4b759b9a39355d58fe94e98f4a341cc919f3ee98bcd39abeeef2eed9ecd2cefd1b728fae1bd1de8b6b11cc785a31c8eabfb48003101c3013701001b01c3011ba7010204010102030e0d05094c040720060701010101140549b988d393f70af727b5098606d6d29eeac504f2deb8df99029cf0dfce9701aaf6ecc8c159c4acd6df28d99ff8f118b5c6aef70891ece4fd07d7f682d107aea8ae8302c7fcd69b02ba8dba8101c4e4b3dd7af0a4b741cc919f1de8b6b111f1edb708fcdd8b04a19a8702b9a5836d859b68b78120eff71e80fd13dce10ca8c306809902fec501d1c16ddf36d31df7200af709fd09c70983038101e701a5694d372321150f0b07050301130dd3010301c7001b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block6 (.nil))
      15 1979 0x6e08022e10080d0c1504180c010c0e00060ad7013806010402010213020215020218180e081a0c0604031617000c03d2010601dd0116cbe393ffd906000601d70109d7aabfb6dd06000c01d101039d8e95929f06000701cb01f7eef38af905000601c50170d5a8d6b705000501c00134c9f9b0ef05001901bb010503d2014c01b6012801001b01b60122c10111a50243e3a9bbff8b0a8b26c909860dc788a5cccf0694d59cdd8104c2adb799c50286f1def4ab019dddec92cd52cfd183d325c78dc7bd16c4a1de8b07c1b5f4d9078bfbc69d06e5c982a702aed3ecdf02a1edd68d01b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb08a4868f03f78edb02a18da764cfdf60af8d1eab8b1e80fd1299ed08a3830688cf02e18101d3e7698d32b71cd5210a8b019d0019029c0111a0010300000e02020202150911020343031601161500050edf011d03010219143e05091518040c0d0007180103011c050f021a1701181402021701011011000c11ca010601dd0116d99bb7fddb06000601d70109dd8be191a706000c01d101039f83f5db8d06000701cb01f982ad83bb05000601c5017198abded505000501c00134e99cf8fd05001901bb01050391014c01b601280a9103001a03c101fd01118302448bd2a7f9910a9126cf09860dcf90bb989d0698aab296d304c585beb2df02888e90dcf1019ebbd6eaf75380e4abe925ddb99fc716d1d5c69107c5f1ecdb079097d7e706e9cea8a502b087f2cd02a39a8db701b6b7f7fb52f6c2953ce7fda91bd2968710caf3d108a8fcdd03f9ba8102a2b9a5658bcd60e8b71ebd911e80fd12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5210a91019c001a03c101fe0103000021d10200090006028d0116e296a5a78706000602870109e0f7a2a38306000c02810103a0a7e0e18106000701fb01f9e4d3d3e705000601f50171c5838ee905000501f00134fe89feb105001901eb010503f1010a01e6010503f1010501e10101afa1b7e505000703f101dbb2e57d97f0ff07000503f10197a0a94fd5828b4e98f4a33cfffe8d3ab5e7f713000503f101c990f703003501b601330a9503001a03f901d00110e90244a6c2eff5950a9526d309860dd4c0c9cad1069ae395e7df04c6eaedee9b0288f6b1f7f5019efa9dfb9353a1c6c6cd25ecabdaa316dacdb69507c8ef92870792ffe3c306eca796f902b0fff6c102a48d87d301b6fffaa75397a0a93cfffe8d1bdd8ae310d1b9d508aca19103fb81c502a3abf965b3c1618ed31ec9951e80fd12abf308ab9d068ed102e3df01d5b9698d32e91cd5210a95019c001a048801e80104000004280901021303131b10090d07060e14000516010e010418481401030e1802040201010110000013000a049001bb020003000602a40116e6d3dbfbdd060006029e0109e2ed82ebf106000c02980103a0f9d6a3fb060007029201fa95e6fbfd050006028c0171dbaee6f30500050287013588c0c18b0500190282010507b6010a01fd01029edbaaab05000501f80101afc3f68701ac83cccd0182f58f877db0c2857af0a4b753a7cfb34fe4d8c94e98f4a33d8bfebf3ac1a7ad39abeeef2bd1daad29e5c0d728fae1bd3b003501c501350a9703001a03d301ba010707100508020107190e020d02060408100544b3fb93f3970a9726d509860dd798d0e3eb069bffc7d0a504c7ddc5cbf90289aac2c5b7019f99c1c3a153b1f7d3ff25f3e4f7d116df89ae9707caade4dd0794b3e9b106edd3cea302b1bbf8bb02a4c6c4e101b7a3fbbd53a7cfb33d8bfebf1be2c59110d4dcd708adf3ab03fbe5a702a3e5a365c7bb61a1e11ecf971e80fd12afc108acef068feb02e4a501d5e3698d32f31cd5210a9701ab001a03c401dd010400000e040102011a0a0b1b16020e200e01010a01121800051c011c041c1107180e0503020e0802180c010102040202011617000903a6012191020004000601d80116efcec9a58906000601d20109e6d8c3fdcd06000c01cc0103a29dc1a9ef06000701c601faf88dcca905000601c001728886978705000501bb01359dadc6bf05006501b6012701001b01b60121900110d10244ceebdbef9b0a9b26d909860ddcc8df969f069eb8aba1b104c9c2f587b5028a92e3e0bb019fd888d3bd53d2d9eee32682d7b2ad16e8819e9b07cdab8a8907979bf58d06f0acbcf702b2b3fcaf02a5b9befd01b7ebfde953c8adc73da3ffa31bedb9ed10dba2db08b197df03fdaceb02a4d7f765efaf61c7fd1edb9b1e80fd12b6dd08b09306929f02e5b101d6b7698d33871cd5210a9b019d001a03a601c8010400001a02041c2d03041001031206180a0b04101600090393012097020004000601dd01178abf91a18d06000601d70109f29b87b2e106000c01d10103a68982bbcb06000701cb01fd9f81bdad05000601c501738e8ca7c305000501c00135dbf4d6db05001401bb0106f8b788f306dc91ff810a004c01b1012801001b01b101209601108f02459fbdb3e3a70aa726e509860decd98aadbb06a5e2d694d504cef383b9e9028ccbc7b1c701a193de849154b580bf8f26afaee2c11782e8eea707d6a2fa8d079fd498a102b59c888b02a892add101b9c484ed7af0a4b73dec81cf1c8e988110eef4e708bb84fb048283b702a7aff366e78b62bad11effa71e80fd12ccb10ca8c30699bb02e8d501d8b36ddf33c31cd5200aa709fd09c70983038101e701a5694d372321150f0b0705030113108b010401b500150101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,2,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 221 0x10f10200050601e90100050601e30100053901e1020d1817120403541d06180118020d0109100510df1600056901db020f0401184502180511030d0801010101101300052c01d90100050601cd0100050601bd0100052001b70211010304042c17010a0705021e120d030702120502000010af1b00050601990100051f019702150518130302042c18110c060c020e0510950203000010850201000010832000050601eb0100050601e50100052301dd021905141502121e012d020103010d0202030112050fdb020300000fd7020100000fd302012600430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block8 (.nil))
      35 267 0x12fd0200050601e90100053a01d3021818290103010101090f1312050201010102120512cf1800051701cf020613080f05180472061c14190c0512cd1200052101bb0100052101ad02123304180e0304032a0a0d0104010101100512ab0203000012a11c000506019702010000128d0700050601ef0100054e01e502150104021404180f01081132050d0705100502000011df023c1c080c140103181104130503010e0511dd02100632180f0101050214040611010c010804120511db0205000011db4900050601c70100050601b90100051b01a702132b05131305311301050a0511a502030000119b0201000011850220050d18111e1801090309040c05118302032f00450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block9 (.nil))
      36 230 0x15cb0200050601bd0100050601a5020100001599021b0602050440182c040215020c0515971800051a01f10203030201015705031504018c1e10070e0514ef1500051901e7021c061208260e2c17010c010503040e0514e31400053701d70100050601d10100050601c70100050601b70100050601b10201000014a1021b043101032f01180c030b0f02060e05149f0203000014892000050601d90100051e01cb020f031521010c21032b040e0203030301100502000013c31900050601bd02010000138b02170321070818182f0c0a01030c05138902030000138102012000450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block10 (.nil))
      35 438 0x19a302160408021106011829060a070404180d0b011205199d1900051b018f021b07280601161c0f0a2501040401010110051915000501f40119850203021c0118117d020c07051812070e0519831500053101e9020909012d08012f01180c0e0b08040e0502000018b102060a0501021a1305182804042425000501f70118af0203000018850201000017fd02181811060112020f0d1106011c150e0517fb2100051501eb021d120904241d150a220f0a0517e91000054601e302130d0217034503150101052801040e0517e1021c2a0204070d1104031818020a010b01100504000017d30209030c13051818181f11020208060601100517cf4100051901b9021009071043020512060c0e0c0a010e0517b702030000178b021d05021e122f161b060c04030c0517892b00051701df021e1e14170511070e300208010c0516dd1200051b01c102020218131d11071202040f09020d0307100516bf1600051b019702070f1928050415030b0d18020a020a01100516950203000016830201000015f70212053018142e040813010a0515f302270403021818180a0a04161a020b01030107120504000015e302014d00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1277,2,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block11 (.nil))
      36 2471 0xa8b26c9098601e0e784c7d3df4af7d6ed9bf546e2afcbcfa943e3a9bbff8b17cbbac3efe316cbe393ffd90e93d6a8dcd506b7bec1879b04dbf28dc9c70292bfc0ad8901a4d9a6ce9f52cfd183d3279bade1ef16c4a1de8b07ebefc6e307c1b5f4d902aed3ecdf68000601d401b5cbf4b952c5b4f73cc3fc931bc1e6fd10c18acb08a4868f03f78edb02a18da764cfdf60af8d1eab8b1e80fd1299ed08a3830688cf02e18101d3e7698d32b71cd5260a8b44001a01d401cd01010000228902000a9126cf098601e1ece2bcd7cd4ba4a0e9c7ef478cbca6fecb448bd2a7f99117d9bee2aa9916d99bb7fddb0e9c8c87e68f06bba8b28bc104ded9ada2850293e2e683eb01a5bba3cf8d5380e4abe927b2d7dbfd16d1d5c69107f0c4df9907c5f1ecdb02b087f2cd70000701d401b7f7fb52f6c2953ce7fda91bd2968710caf3d108a8fcdd03f9ba8102a2b9a5658bcd60e8b71ebd911e80fd12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5260a9143001901d401228802000501d401dd02000a9526d3098601e2c5f6b5afc14bc1fce78feb47a8c4e3f3b744a6c2eff59517e2eca1a6bd16e296a5a7870ea1dac7978b06bdeefdb98504e0c8ed87d90294cfd4bdd701a5fccca58153a1c6c6cd27c29eadb116dacdb69507f3d2efbd07c8ef928702b0fff6c16a000601d401b6fffaa75397a0a93cfffe8d1bdd8ae310d1b9d514000601d40181c502a3abf965b3c1618ed31ec9951e80fd12abf308ab9d068ed102e3df01d5b9698d32e91cd5260a952a001a01d401dc0102000021c702000a9726d5098601e2f2c0b1dbbb4bd0eae5f3e947b6c982aded44b3fb93f39717e7c380e4cf16e6d3dbfbdd0ea4c1e6efc906bf92a38fe704e1c0ccfac30295868bdacd01a69da0cffb53b1f7d3ff27ca81d68b16df89ae9707f599f7cf07caade4dd02b1bbf8bb70000701d101a3fbbd53a7cfb33d8bfebf1be2c59110d4dcd713000501d101fbe5a703000501d101c7bb63c4891ecf971e80fd12afc108acef068feb02e4a501d5e3698d32f31cd5260a9723001a01d101c601000606b5019b26d9098601e3cbd4aab3af4beec6e3bbe547d2d1bfa2d944ceebdbef9b17f0f0bfe0f316efcec9a5890eaa90a6a0c506c1d8eebdab04e3b08ce0970295f2fa94b901a6dec9a5ef53d2d9eee327d9c8a7bf16e8819e9b07f8a887f307cdab8a8902b2b3fcaf66000601cb01b7ebfde904000501cb01a3ffa31bedb9ed10dba2db08c6ece303fdaceb02aacc9b65efaf63c4891edb9b1e80fd12b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b3b001901cb01219b02000601cb01a726e5098601e5d79094bb8b4cc7dadc93d948a6eaf6819d188cf8fcd5df178abf91a18d0ebafbe4b3b92a000701cb01e8fecc91930298b9c5c1fd01a8a2c3a7cb54b580bf8f28889c9bdb1782e8eea70881d2b8df07d6a2fa8d02b59c888b2f000701cb01c484ed03000501cb01ec81cf1c8e988110eef4e70b000601cb0183b702000501cb01e78b63c4891effa71e80fd12ccb10ca8c30699bb02e8d501d8b36ddf33c31cd5250aa723001a01cb01a101010000000aa926e7098601e683da90e7854cd6c8daf7d748b4ef94bbd31891cfdc93f1178efcc7f5e30ebde3848bf731000701ce01e9f6ac83fd0298effcdef301a8c397d2c554c5b1ccc1288fffc4b51787a4e6a9088399c0f107d7e1cce302b5d88a852f000601ce01b9e886837af0a4b73df882811c93d2af10f297e914000501ce0182e79902aacc9b66fb8563c4891f85a91e80fd12cfff0ca8c3069ad502e99b01d8dd6ddf33cd1cd5250aa92b001901ce01208d010100001fd502000aaf26ed098601e789b885eaf34d8392d7a3d148defbefeaf5189fd3facea7179cb4ebf3e50ec698e395b135000701d101ecddcbdcbb029a93a2b5d501a9a594d3b354f6c4f4d728a7a9bec31794d8ceaf0887eed9a707dc9dc4e502b78c8ff302abafdf8901bad489c57af0a4b73e9c83971ca481b910fc80ef08c6ece3048592bf02aacc9b67b6f363c4891f97af1e80fd12dae90ca8c3069ea302eaed01d9db6ddf33eb1cd5250aaf79001901d1011fd402000603a601d1278f098601ecffa1c7d68d4effe0c2c7af4acdc3f5cc8b47b9dba7b9d118ef96d1eed917e8c98d939b0ef5f3fdf5cf30000701d401fcd1a9fcc502a1b0cda1ab01add0aeadcd578d87d8a929abc1f2bd17e0d3c6d108a2a6e3d907f5c6c29b02bf88b18d02b1c9b0f701bfb89dbb7af0a4b73fe889e91d80e1c711b3d49108ddc39d0492b2c102b0e3e56a8a8d65cbf71ffdd11e80fd13989708dcb906809902f4936d000601d501951df7260ad106001a01d501b5010100001d8902000ad72795098601ee84ffbcd9fb4facaabef3a94af7d0d0fbad47e28493b3d718fd9af0a98f17f681b1919d0efea9dcff893a000601d20104ffb8c9d58302a2d3f2f88d01aeb2abaebb57be9b80bf29c2ebeccb17ee87aed708a6fbfc8f07fa82ba9d02c0bcb6fb02b2f5e8a101c0a4a0fd3a000601d2018c8aff1d9190d111bdbd9708e2b9eb0494dde702b28fe36ac5fb6685a1208fd71e80fd13a38108e1af06809902f5e52f000601d201b31df7260ad706001901d2011d8801020000000add279b098601ef8addb1dde94fd8f4bb9fa34ba1ddacaacf488aacffaddd198b9f8ee3c51883b9d58f9f0f86dfbc88c338000701d501829fe9adc102a3f798ceef01af94a8afa957efaea8d529da95e6d917fbbb96dd08abd194c507febeb29f02c1f0bce902b4a29fcb01c190a4bf39000601d501b08c951da1bfdb11c7a69d08e7b0b90497898d02b3bbe16b81e966becb20a1dd1e80fd13adeb26000701d501f7b702000601d501d11df7260add06001a01d501dd010100001ca502000ae527a3098601f0bd85a38dd15094acb6af9b4bd9eea694a748c08e8fa5e5199dfa8cdc8d1895afafe1f70f91fcbaeabb09c9f29bb8db0585fee8f8e902a5d0f5c2c701b096f9db9158b0f2de9d29f9a389c1188daaf6e508b1edb58d0884b8fcf702c3e0c4d102b688948301c2a0a9970180a6dfcd40e08ddd1db7a99311d4b2a508edf9a1049a989502b5a1896bd1d1678b8320b9e51e80fd13bca30ca8c306809902f9cf01d1c16ddf35f91df7260ae509fd09c70983038101e701a5694d372321150f0b07050301131ca4010200001baf021d03021a300a0b03210b06170c051bab01ed00052101f10100052101a102131118181205011701180f090e06020310051a9f020300001a8b020100001a81020a080202191237120a130d010a020e0519fb0203000019eb0204020219010e0a16021104030e090110080d0b01140519e50211051a090f1305170116010118020b0103030203140504000019cb020e04030106110712021a0217012709021106120519c70203018900450101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1277,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0x10f10200050601e90100050601e30100053501e1021f08310415010212061b010d07010e0510df1400056f01dd0209042435040318110502090c02020e1100052e01d90100050601cd0100050601bd0100052201b7026b0606190413010c0c17012f0104050b02010101140502000010af1d000506019b010005250197020c0c030401181305181514020419090205070101140510950203000010850201000010832600050601eb0100050601e50100052301dd020904180b0805175d0f091b011803010c080112050fdb020300000fd7020100000fd302012600430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1277,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block13 (.nil))
      35 263 0x12ff0200050601e90100053601d302110c0a45041908030d04050806020e0512cf1400051701cf02010b04140c2414030f1a19080c0512cd1200051f01bb0100051f01ad0232020711181818150505090305010e0512ab0203000012a31a000506019702010000128d0700050601ef0100054c01e5020a07070c0c180b170903010108260b070702120502000011df020a06081c18141c071f0a10090c0511dd021307050129270e010107290907070101100511db0205000011db4700050601c90100050601b90100051f01a7020d0114140e301814030c070204010e0511a502030000119b020100001185020b01200f08192212181602010c05118302033300450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1277,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block14 (.nil))
      36 284 0x15cb0200051d01bf02071d24110303012c040c0c010c0515bd0203000015a702010000159b021a13021d290610210a0706020c051599021b0c210407050c110403330d07020e0515974200057801f302090101011c08180c6b112b0103130201100514ef1600051901e70212260b08340118140404050807010e0514e30203000014d71a00050601d10100050601c70100050601b70100050601b10201000014a30217190817190a122c16030a0514a1020c0f181c3001101906040f070c05149f0205000014892d00050601d90100051e01cb0209020110090b0f080c74020418160615100502000013c31900050601bf02010000138b026a080501150e2514270c0111050101011005138902030000138302012400450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1277,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block15 (.nil))
      35 482 0x19a302130104022b0401150e0d141c090108071005199d1700051f018f02700206181813050b0805111f0207010601010601140519190005028b0119850204010129010302011101045a1e1a1802080f120519831900052b01e9021c020d1d191a1e060e020a0502000018b102110718083905020b2504080408010e0518af0203000018850201000017fd020a0805011507140a1f05021602121c03100517fb4700051901eb02060e061c11310115011d080b03010e0517e91400054601e3021a0402151b1602150109100d0c021601100517e1020c0214040b0c2a0601181206020702050801120504000017d3022023010c18140313210e06020c0517cf0203000017bb020834022d0201140f0a14010204010e0517b90205010707111818483018120602110402100517b702050000178b022628210a01181a0e06030a051789018400051b01df020c0904010b0932020c05061918110701100516dd1600051901c1020b010f0704180c041906013216010e0516bf14000519019902150325010b0104101b0112051c160e051695020300001685021d0b09030129061504151b010c0516830203000015f7021c140a0e151b18040e1c020909040201100515f3021606142f100c010b091f06010e010e0504000015e302015e00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1277,1,true⟩],1291,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block16 (.nil))
      36 2974 0x22cf02000a8b26c9098601d7a69ea9fb8d47e28a8dfeaf43e3a9bbff8b40f4bcd582d116cbe393ffd915d1bef1d69b0dc788a5cccf0694d59cdd8104c2adb799c50286f1def4ab019dddec92cd52cfd183d325c78dc7bd16c4a1de8b07c1b5f4d90798e2859b02aed3ecdf02a1edd68d01b5cbf4b975000501d101c3fc931bc1e6fd10c18acb08a4868f03f78edb02a18da764cfdf60af8d1eab8b1e80fd1299ed08a3830688cf02e18101d3e7698d32b71cd5260a8b3b001a01d101ce01000609f3019126cf098601d8a6a8b18cb7488ce2e5d9bd448bd2a7f991419b8ba2f9c316d99bb7fddb15deaeb6a8c10dcf90bb989d0698aab296d304c585beb2df02888e90dcf1019ebbd6eaf75380e4abe925ddb99fc716d1d5c69107c5f1ecdb079d85e5c102b087f2cd02a39a8db701b6b7f7fb70000501d101e7fda91bd2968710caf3d108a8fcdd03f9ba8102a2b9a5658bcd60e8b71ebd911e80fd12a4d708a7f9068c9d02e2d301d4e5698d32d51cd5260a913b001901d101220100070d99019526d3098601d8fbd9e0c2d348a99df5c0f144a6c2eff59541b4eaac9e8f16e296a5a78715e6f8e48a850dd4c0c9cad1069ae395e7df04c6eaedee9b0288f6b1f7f5019efa9dfb9353a1c6c6cd25ecabdaa316dacdb69507c8ef9287079ff2fb8502b0fff6c102a48d87d301b6fffaa775d798953cfffe8d1bdd8ae310d1b9d508aca19103fb81c502a3abf965b3c1618ed31ec9951e80fd12abf308ab9d068ed102e3df01d5b9698d32e91cd5260a9501b0001a01d201070d99019726d5098602ea95a9b386f701d9a6b2b89de148b7bbbdb4cb44b3fb93f39716e6d3dbfbdd15eb9dfafae70dd798d0e3eb31000701d501c7ddc5cbf90289aac2c5b7019f99c1c3a153b1f7d3ff25f3e4f7d116df89ae9707caade4dd07a1a9c5e702b1bbf8bb02a4c6c4e101b7a3fbbd39000501d5018bfebf1be2c59110d4dcd708adf3ab03fbe5a702a3e5a365c7bb61a1e11ecf971e80fd12afc108acef068feb02e4a501d5e3698d32f31cd5260a973b001a01d501c701010000219d02000a9b26d9098602eba3d1828bfb01d9fbe3e7d3fd48d3f6cd9bff44ceebdbef9b16efcec9a58915f3e8a8dcab0ddcc8df969f3b000701d501c9c2f587b5028a92e3e0bb019fd888d3bd53d2d9eee32682d7b2ad16e8819e9b07cdab8a8907a496dbab02b2b3fcaf02a5b9befd01b7ebfde975d798953da3ffa31bedb9ed10dba2db08b197df03fdaceb02a4d7f765efaf61c7fd1edb9b1e80fd12b6dd08b09306929f02e5b101d6b7698d33871cd5260a9b79001901d501219c02000501d501a302000aa726e5098602eecec7ef9b8701dbfbf7f5f6d149a9a7fcd29b459fbdb3e3a7178abf91a18d168dc7b280f70decd98aadbb35000701d501cef383b9e9028ccbc7b1c701a193de849154b580bf8f26afaee2c11782e8eea707d6a2fa8d07acde9bf702b59c888b02a892add101b9c484ed39000501d501ec81cf1c8e988110eef4e708bb84fb048283b702a7aff366e78b62bad11effa71e80fd12ccb10ca8c30699bb02e8d501d8b36ddf33c31cd5260aa73b001a01d501a201020000208f02000aa926e7098602ef95dbd6ddc901dca6d0cdd1df49b7c5c4c5f545acf5d7e1a9178efcc7f5e31691ecc8f1d90defb191c6d53b000701d201cfe5db97c7028cffd7ff8901a1b381cc9f54c5b1ccc126b6e7ffef1787a4e6a907d7e1cce307ae94e6d902b5d88a8502a8cbeadf01b9e886837af0a4b73df882811c93d2af10f297e908bcd7950482e79902a7e99d66fb8562cddf1f85a91e80fd12cfff0ca8c3069ad502e99b01d8dd6ddf33cd1cd5260aa979001901d201208e02000603a601af26ed098602f0eb978da58f01dda6dad4e38949e29e9ca18345d59ec3dbaf179cb4ebf3e5169edc8dc3ff0df7b9a792a331000701d401d2bde2b0e1028e9c89e7cf01a290eca4c954f6c4f4d726cd93d7f91794d8ceaf07dc9dc4e507b2b8c6ff02b78c8ff302a9f8a28901bad489c57af0a4b73e9c83971ca481b910fc80ef08c1cde3048592bf02a9959b67b6f36387891f97af1e80fd12dae90ca8c3069ea302eaed01d9db6ddf33eb1cd5260aaf79001901d4011fd5010100001db702000ad1278f098601e2fcbea7eff74bd494e2cffd47b9dba7b9d144b6fcb7c38317e8c98d939b16e7d492c1810ea592a1bedd3b000701d101e1dbb5ea9f029592a48db101a6a4c8eeb7578d87d8a927cbe0cb8717e0d3c6d107f5c6c29b07cad8be8102bf88b18d02b1c9b0f701bfb89dbb7af0a4b73fe889e91d80e1c711b3d49108ddc39d0492b2c102b0e3e56a8a8d65cbf71ffdd11e80fd13989708dcb906809902f4936d000601d101951df7260ad106001a01d101b601020000000ad72795098601e3fcc8af81a14bfeedbaab8b47e28493b3d744ddcb85b9f517f681b1919d16f4c3d793a70ead9ab78aab37000701d101e4b3bd83b90296aed5f5f701a782b3c6e157be9b80bf27e28ca39117ee87aed707fa82ba9d07cefc9ea702c0bcb6fb02b2f5e8a101c0a4a0fd39000501d1018c8aff1d9190d111bdbd9708e2b9eb0494dde702b28fe36ac5fb6685a1208fd71e80fd13a38108e1af06809902f5e52f000601d101b31df7260ad706001901d1011d8902000601d101dd279b098601e4fcd2b692cb4ca9c6928699488aacffaddd458499d3b0e71883b9d58f9f1781b39be5cd0eb5a2ccd5f930000701d101e78bc49cd30297cb87debd01a7e09e9f8b57efaea8d527f8b7fb9b17fbbb96dd07febeb29f07d39ffecd02c1f0bce902b4a29fcb01c190a4bf39000501d101b08c951da1bfdb11c7a69d08e7b0b90497898d02b3bbe16b81e966becb20a1dd1e80fd13adeb26000701d101f7b702000601d101d11df7260add06001a01d101dd01000601d101e527a3098601e6a7b594ff834ce2bcb1d58148c08e8fa5e545b7d7e5f9ff1895afafe1f71792c7f7a8d50ec082e9bae130000701d101ead6a393cb02999bca94c501a8ddacbfc358b0f2de9d28969cf0d3188daaf6e50884b8fcf707d8faa9d502c3e0c4d102b688948301c2a0a9977af0a4b740e08ddd1db7a99311d4b2a508edf9a1049a989502b5a1896bd1d1678b8320b9e51e80fd13bca364000701d101f9cf02000501d10135f91df7260ae507001901d1011ca501010000000af727b5098601e9a7d3aab3814de2c6b8e6ab49b988d393f746abc3cfded518bdd89bdbfd17b996c59fc70ed89baa9dcb38000701d401f2deb8df99029cf0dfce9701aaf6ecc8c159c4acd6df28d99ff8f118b5c6aef70891ece4fd07e5e5cac702c7fcd69b02ba8dba8101c4e4b3dd7af0a4b741cc919f1de8b6b111f1edb708fcdd8b04a19a8702b9a5836d859b68b78120eff71e80fd13dce164000601d40102fec503000501d40136d31df7260af707001901d4011baf010100001af302000b8127bf098601eafd8ee0fac74ea9daa0a8ed49fca2878a8146ebf1a6fa9318d48bad83ab17ced0b7d3b10ee5d3ce9bcd3b0006028d0104f79befb3ef029ef5b2d1e101ac939eb1875a96a299d928febe8bd718cbf287810899a682ab07ecf6c0b102caa8dffd02bcacebc701c698b9cb7af0a4b7428893991e83da9712829cc10984f88d04a58cf102bbc3d56de8fd6996c7218e811e80fd13eee7650007028d0181a3020006028d01851df7260b81060019028d011af2010200001aa102260404021206170112110d0b09030118021712051a9f020300001a8b020100001a8102122006181012070601121e0405100e0519fb3e000501ec010b9927d7098601eefdb6fdbfef4fd4bcff95a54b9dc5b6f2994886abded5db1989ecbcfbb318828eca9cc90f85f4a4ca85099686ec89c10581fc8c98d702a3e6f9f3f901af8ac992af5bdaefbab131e7bbd4fb1981c1a79908ab95e2b307fe85c1c902cff8f7b502c1dec8ef01c9c8c7d37af0a4b7439897f11ec596bf12a9c0d909ccccc704ff85d702c0f3cd6fd8b56afbef21d6991e80fd149a8f0ca8c30680990387eb01d1c16ddf37fd1df7260b9909fd09c70983038101e701a5694d372321150f0b070503011319eb0101000019cb020805181814040a0804021d0502060601100519c7020301e900450101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block18 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1223component_15Block7 (.cons rankEight1155Head1223component_15Block12 (.cons rankEight1155Head1223component_15Block17 (.nil))))))
      16 1684 0x23e302030008058001d5a68a9bd8b9478cd8dec8930c000605860140a79fb994ed06000605860115b7dfe8b1cf0600330bdf01909ac4cf04000f0aa80175d79895040056058001e201020000050008058301d5fbbbcb8ed547a993eeafc70c000605890140c0fec2b9b906000605890115c0aa9693930600330df2019387da9304000f0cbb0175d79895040056058301af0101000022e702080008058001d6fbc5d29fff47d3ecc68ad50c000605860140e7cd90b0ab06000605860115cd99dae5b906003310de0197abbab904000f10e30175d79895040056058001e6010203000c01010705a10101dedbc8ddcc834a9ec2f4c481468e9694f0e513000606df0117afb286faf70600060582010e82eaeac9e106afeadefecf04d6a3ce98cb028ff8f4ffc501a395acccc31e000505990126ecd9edd3050006059e01e2c595f70400050599010505a8010501d4014205a8012601001c05a801e10101000023af07000807b60101dfb4dcd6a3f74abc9ef28bfd46aa9ed1e5d113000608ef0117b8dfc5f79b0600060797010e88b9a9fadd06b2b1aaac9304d8938dfe9f0290e5e3b9b101a3d6d5a2b71e000507ae0126fca0bf8705000607b301e5d3a69b04000507ae010507b8010501d1014207b8012601001c07b801ae010203000909de0101e0babacba7e54ae8e8eeb7f746d4abad94f31300060be40117c6e3e4b1d106000609bf010e90ef89849706b69b9bb0b904dafaadd6dd02928989909301a4b8d2a3a51e000509d6012793cab99505000609db01eaa8bed104000509d6010609e501abafdf890400420be3012601001c0aad01e5010103000c04840114060602012c020110210114120a0c01050202031415000a03e901d5020003001201dd0109cbe7fc81c906000c01d7010399a2d480c306000701d101f5c7ff99f505000601cb016fcfa2c5fb05000501c601348bb2a0d305001901c1010507e2014c01bc012809ff03001a03e401d40111ef024392d7e48aff09ff26bd098616b0f2cc83d50db6f7fab5b3068daaf1e9dd04bcfda8e7910284b8fba39f019ca296e1f951edaab3a7259ab697a916a9ba8dff07b8be84d50783c3a38906ddbeb6ab02abebe183029f94e7b901b3f3edb551e39abb3bfbf9e71ba188e910adb8bf089a98f303f2b88f029eb5ab63d8835fbcb91e86ff1e80fd1284990899970681b302dddd01d1eb698d31fb1cd52209ff01a2001a03e401ea0104000003030402011817012204051b020e090e07020218000704aa010906041904160101181404160218160310000603e0011f021605141c15030e050104160e060402011213000f03fc0123a3020004001201d80109cfd3bd93a506000c01d201039ac6bf86b706000701cc01f6aaa5eaa105000601c6016ffbf9f68f05000501c10134a09fa68705006501bc012701001b01bc0123a20111db0243adc8ac87830a8326c1098616b9edb9ad810dbca888e7e7068fe3d5bae904bee2d8a2cd0285a19cbea3019ce0ddf295528e8cce8b25a9a8d28516b2b1fe8307bbbbaa810786abaee506e097a4ff02ace3e4f702a087e1d501b4bbefe15283f8cf3c93facb1babfdc510b3fec3089dbda703f3ffd3029fa7ff63fff75fe2d51e93831e80fd128bb5089cbb0683e702dee901d2bf698d328f1cd5220a8301a3001a04c001d101040000080603030101191b0a0c13011220021400072e011909150201185f17020313021813050110110007340101030103190114160105131d140301150301121300051a010e0602010301022f01012d110a130101030c0c011415001003e3010602a50116c7a5ddab83060006029f0109d5b4deedef06000c029901039cbc9fcfa5060007029301f7bddfe2e3050006028d0170befcfead05000502880134bfc2ee9505001902830106dc91ff8105000a01fe01029edbaaab05000501f90101add2c29901ac83cccd0181c189997c848adb7af0a4b752b585ed4ef6fb974e98f4a33cb7fbe139f0ebb339abeeef2b95d8b329ac83c928fae1bd1bbcaccf1aa7d3dd1a88a6e119f3b58518e79bdf4f003101b6013901001b01b60122d90111ad0243d5f19881890a8926c709860dc4b09eb3b50693b8eaf4bb04c1badfbbe70286bdcea6e9019dbec8cabf52bf9ff6a125bfd4aa8f16bfe5e68907bff7a283078ac7c0af06e49ccafd02ae97eae502a1b498ff01b5a7f3a352b585ed3cb7fbe11bbcaccf10bde7c908a2b3f503f6aaf902a0d3fd64bbe5609bff1ea5891e80fd12969f08a1b10687b502e0bb01d3bd698d32ad1cd5210a8909fd09c70983038101e701a5694d372321150f0b070503011311ac010301ba00130101000100
      (by decide) ⟨638, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2193 0xee12b8d098613c6fccdaabb08f1dbc687d506c2a9c4b8e902fb9ec282c701e3c5c19b9177989c888f3696d2c9c120c0e4dfa70aeaf6f58d0a9de89fa13e000601b201b4cdb58b04000601b201bb8ef29757a98acf08000901b201c38c8903000d01b20191948b5dfdad2cb1e11dcaeb13838508f0ad12001101b201e101001a01b201fd01000601b201ed2b99098613d6efebfcff08f8f8d3fed106c7cff9a9d502fdd2f1aa9b01e4fec3ffdd77f991aac336c2d9aacd20db9bfffb0af3ded5a90aa691a5ad3c000601ac01b7b0b78f04000701ac01a785ab57f08b8307000901ac01d0c3f503000e01ac018a8f5dfdad2cd5ed1dcaeb1392c108f7c911000f01ac01210eed03001a01ac01ed01000509d2010ef32b9f098608fcc79afa8f06caa393e28b02feed88fe8501e5db85b28378a9cbfbdd36d8dcdb9320e8b7d0a50af892c5b70aaaa5e8b337000601b301b8e1f89104000601b301bcf38ef55893cb9d08000801b30110d79feb04000d01b30192c5915dfdad2ce7f31dcaeb139a9f08fb9712001101b301f301001a01b301e5010100000107008110df02000ef92ba50986098095e1f5cd06ccf6ae9ac1038087a0d1ef01e6b7c6e4a978da86ccf736eee08bd920f5d3a0cf0afcc6b5c50aaebaabb944000601af01ba93b99304000601af01bdbf98bf58b78bb708000d01af0189e2ef03000901af019380935dfdad2cf9f91dcaeb13a1fd08fee512001001af010ef902001a01af01de010005049e01c902000f8b2bb70986098b81b6e88706d4effdc3e30383d5e7cdad01e8cd8afb9b79ebb6c0c537b0ea9dab219da691cd0b89e285ef0abaf7f4cb3a000701ac01a7fc9903000701ac01a3b59d59a1cc8507000d01ac018ed8af03000a01ac01b1995dfdad2db08b1dcaeb13b9970989cf11001101ac018b01001a01ac01c8010006049e018d2bb90986098c9bcebbf106d5e186abf50384899a93fb01e8ebf68bfd79fbca86a337b89682ed21a1da81db0b8b9e80c90abca9b5cd36000601c301bee391ef04000601c301bfbce38b59adb6e308000d01c3018fe28903000901c30194c4ef5dfdad2db68d1dcaeb13bbe1098ae912001101c3018d01001a01c301c5010100002201082604601d01181816030c1200070ae70110b302000f9d2bc909860995ed8bdac106dce9cced850387a4aec8eb01eae2cf928d7afce6b49337f2f4aefd21c4f982cb0b96fdd6990ac7b5bddd3b000701af01bcbf9f03000701af0187d1fb5a8c8cd307000d01af0198afd903000a01af01e29f5dfdad2de69d1dcaeb13d0b10994b911001101af019d01001a01af01b2010005059e01b102000f9f2bcb0986099787a3aeab06dddad5d5970387d7e18fb901eb81baa2ef7b8cf9f9f137faa094bf21c9acf2d90b98b9d0f30ac8e6fedf3a000601a601c2f7d4f504000601a601c1a0ffe95a97f7b108000d01a60199b9b303000901a60195f5f55dfdad2dec9f1dcaeb13d2fb0995d312000f01a601200f9f03001a01a601b001000606b501b52be1098606e7b6b6cedd038c8d8d989301edd4d4dba57cbed0f8fb38cb81f19521f9e7c3f30ba8cd96d10ad887c9f530000601a601c882c3a704000601a601c3b7f8a35b9a8dbb08000d01a601a5a49103000901a60197cea75dfdad2eaeb51dcaeb13efa909a2f112000a01a6019901000601a601b501001a01a6019701000607ff01bb2be7098606ea89d18793038da7a4ebfd01eeb1968dcb7cef8bca9538e185a1db228783949d0bad8186df0adc9c8cfb30000601a301c9b484a904000701a3018481ed5bbdcdd507000d01a301a8c19f03000a01a30189a95dfdad2ec0bb1dcaeb13f78709a6bf11000a01a3019d31971dc11f0fbb08001a01a3019101010000108902000fc32bef0986038ef4ef86b501efacc2d0d37dafd9e18d38feb4b7e32298d2d4d50bb2f0f1c70ae1e2918334000601a301cba0db8104000601a301c4e9b9a55becf8cd08000d01a301ace88703000901a30198d8815dfdad2ed8c31dcaeb1481af09aba712000a01a301d501000601a301c301001a01a3018801020000108302000fc92bf5098603908f86da9f01f0898482f97de094b2a73994b7e8a922a5eea4ff0bb7a4e1d50ae5f6d48934000601a301ccd29c8304000701a301b5c2ef5c90b8e707000d01a301b0859503000a01a30193835dfdad2eeac91dcaeb14898d09aef511000901a3016cff02000601a301c901001901a3011082010200000fff02000fcd2bf909860390f5ebe7bb01f0c6daa4bd7e80bbbde339a38fb3ad22aed6859b0bba9cd7890ae8d9d68d35000601a001cdc8c7af04000601a001c5e89ecb5ca88ea308000d01a001b298c903000a01a001baaf5dfdad2ef6cd1dcaeb148ea109b1a911000a01a0019b01000601a001cd01001a01a001fe01020000000fcf2bfb09860391a99eae8901f0e5c5b59f7e90cf83c139aabb98ef22b389f5a90bbbd8d1e30aea8b978f31000701d00183dd8503000701d00181ccb95cb3f98107000d01d001b3a2a303000a01d001ce855dfdad2efccf1dcaeb1490eb09b2c311000a01d001a931971dc11e0fcf08001a01d001fb010100000f0404062a070d1602021a011d0707030102120000001e0a03041913030101100206181303010118100602011632000a02b5010fd32bff098601f1a39bd6e37eb0f68efd39b992e3f322bbf1d5c50bbed0c7970aecee9993250006019401cefa88b1040006019401c6b4a8955ccbcebd08000d019401b5b5d703000901940199f5b15dfdad2f88d31dcaeb1495ff09b4f712000a019401c531971dc11d0fd308001a019401f70100050194010fdb2c8709867ef1c4a5f539d6c1f9fb22cdc195fd0bc4c0b1ff0af2b49d9b06d0828d8703d0e6df89029ad684ad01c799dfcd5cfaf9b538c4b48919d9a3a70fb5c8b108b9dcbf03d5f2e10299f887019ac4895dfdad2fa0db1dcaeb14a0a709b9df05f5af02d8a101cec76dfd31971dc11c0fdb09eb09c70983038101e701a5694d372321150f0b07050301130fef01010191003b0101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1783,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block19 (.nil))
      26 2266 0xe025604112b0b0208090007068101129d02000df72aa309861ee1c4b6ceeb12bac2d3fc8d08b1efe0ace30693c0f1a9af02e5facae4a101d6e393a2c770c09098993391c1c5971ed7a7a9c10a9d8d8deb09d4a8a9b709b0fbad83039c8db8bd0390a98f8101b0cef3d170b29b85399894b763000501b80187969303000e01b80181bd5dfdad29f2f71dcaeb11fab30bb6cf05fe9102d8a101d0f91a000801b801f701001a01b8019c01000510bc010dfb2aa709861eeaaf8ee09f12bfe988ecf908b4a48fd4b70695a382f9d302e6e1aff1bd01d7a0e9c48b70e0b7a3d533a099909b1ee08f89dd0aa085839f09d78babbb09b3d49bd7039d83e3e903919c899d01b181cfad70d2be9139a8cabb5f000501bb018be4a703000e01bb01a8e95dfdad29fefb1dcaeb11ffc70bb9f305ffed14000501bb01b501000801bb01fb01001a01bb01050dcf01129302000dfd2aa909861eeee4bae8f912c2bca3a5af08b5bea7a8a10696948be1e502e794e2b88b01d7bfd4d4ed70f0cae9b333a7c4f5dd1ee4c2f9eb0aa1c0fdf909d8bcecbd09b580d381039dbef9bf0391d5c6ab01b19afd9b70e2cfd739b0e5bd63000501bb018e8bb103000d01bb0189bcbf5dfdad2a84fd1dcaeb1282910bbbc50680db02d8a101d1d31b000701bb010dfd02001901bb01120100050dc90111ff02000e892ab509861f89a4c39d9512d2afc1f7f308bcdbb59f9d069bbac0d2d102e9c991dfdf01d8f8d7b9b971d1c08be733d3cbd6e91efefa9abf0aaaa8de9509e0e5f2c909bd8b9efd03a0a1fbc30394aeb4ff01b2b390af71c3b8fb39e287c963000501cd019bf5ed03000d01cd018ab2c35dfdad2aa9891dcaeb1291cd0bc5b10685ef02d8a101d3871b000601cd01220e8903001a01cd01fe0102000017011701181101061503181305050e061016000701e10111ef02000e932abf098612dfcfc6928108c2deabc2af069fefecdbab02ebca8ec0e501da92ef8da372a2a1e8bd33f8a6d2b31f94fdcb850ab1d4c3d709e7ddb7d309c3e9b3cf03a2c9e7f10396cde6c501b3b1f5d5729490d93a8b8ed35d000501e401a7b99f03000d01e4018b94f15dfdad2ac7931dcaeb129ebf0bcdcb12000701e401d49d02000801e4019301001a01e401ee0102000014061304120718130203181a0a02060301160005068c011f03022c031905121603141a02010e0f000705fa01010700810000000e9f2acb098612efc2e4e4c508c9fbb9b9ab06a596a1cc9702edfebde8b901dbcbf1f1ef7383978af134a4adb3bf1fafb4ebd90ababca3f309f086bddf09cbf3ffcb03a5ace9f50399a6d59901b4ca88e972f4f9fd3abcb0df6000060a8f01a3db02000e01b2018af55dfdad2aeb9f1dcaeb12adfb0bd7b711000701b201d5d102000801b2019f01001a01b201db01000601b201a72ad3098612fa8fcec69d08cee49888d306a8dac4ecdf02efcc8882f101dcc79eb4f773c3e5a1e934c1dcc9c71fc184ac910ac0ac8edb09f5ccc1e709d1a5dcf303a799c0cd039b8cc9d101b5afc0a173b5c0953add9ce758000501b201bec002000e04c4018cd9cd5dfdad2b83a71dcaeb12b8a30bddff12000701b201d6c902000801b201a701001a01b201cf01000601b201b72ae30986138fa9a289cd08d8b5d5a7a306afe38badef02f2e79cb7e101debdf7bb8774c581cfd934fcbaf5d71fe4a3ad810acc8be4ab0a80d8c9f73c000601b201aaf2edfd04000601b201b6faaf91718cbca908000901b201d0f8d303000d01b2018df6fd5dfdad2bb3b71dcaeb12ccf30beb8f12000701b201d8b902000801b201b701001a01b201b7010006039201c52af1098613a1efdb94c708e0ecfaf28906b5fac986ed02f5cefea68301e095e5b0b575b68ab7eb35afedbca520838ebde30ad6afbfa10a8ab391853c000601e001ae9185d704000701e001abf09371fa99db07000901e001a3df8d03000e01e00180d75dfdad2bddc51dcaeb12def90bf6cd11000801e0018b01000801e001c501001a01e001a3010100000c02131f031876021106191107010e0000001b180f0405060210160101181701060c0601122a000a0787010ecb2af7098613a9e9aabde908e4bbc1edc706b8cde3bfa302f6e995f9ed01e0f2a6e2db75e6c5898535c5f0eceb2090aa8e8d0adae3afaf0a8ec7d48b3d000601b201afc2c6d904000601b201b8f7f9dd72a99d9508000901b201aabb8303000e01b201bbd95dfdad2befcb1dcaeb12e6d70bfbc311000701b201dae502000801b201cb01001a01b2019b01010000000ecf2afb098613af8fdfaed508e6eff1959b06baaff58fc702f7cffb878901e1affd849f7686ec94c135d4c8b7ef209991eea90adddba4e30a91aad68f43000701b501b8f28503000701b501aad5b972c8ca9107000901b501aef8a703000e01b501e3855dfdad2bfbcf1dcaeb12ebeb0bfee711000801b501a101000801b501cf01001a01b5019501000502e7019302000ed12afd098613b1e2f9e78b08e88a88e98506bba0fdf7d902f883adcdd701e1cee895817696ffda9f35dbf49db1209dc5deb70adf979fbd0a92dc979140000601b201b0f487db04000701b201c483a772d8a0cf07000901b201b196f903000d01b2018ff6db5dfdad2c81d11dcaeb12eeb50c80b912000801b201bf01000801b201d101001a01b2019201000502e7010ed52b81098613b789aed7f708eabeb890d906bd838fc7fd02f8ea92daf301e28cbeb6c576b7a6e5db35eacbe8b520a6adbed30ae28f94f10a95bf99953d000601b501b1eab38704000601b501b9f6df8372f7cdcb08000901b501b5d49d03000e01b5019e875dfdad2c8dd51dcaeb12f3c90c83dd11000701b501dbfb02000801b501d501001a01b5018d01010000118b02000ed72b83098613b9dcc990ad08ebd8cfe4c306bdf498b08f02f99dc5a1c101e2aba9c7a776c7baabb935f1f7cdf720aae1aee10ae3cb8fcb0a96f0da9706d0828d8703b2a5c8dd029ad684ad01ba908cf17387a48938c4b48919d9a3a710b7f2ef0889e2ef03d5f2e10299f8870190b1dd5dfdad2c93d71dcaeb12f6930c85af05f5af02d8a101dc996c9931971dc1210ed709eb09c70983038101e701a5694d372321150f0b0705030113118a010201b800310101000100
      (by decide) ⟨891, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block20 (.nil))
      29 2252 0xcff29ab09861cd8c3e2c4d3119bc2a1c2e507e9ccd5878b05dec0e0c0f702cdeef1d7d901c8a8f7b4cf68f6fbc0912fd8fdfa9f1ccefee2f909c4ffcbd309818decbf08e091b5ab0380afa49502f5b0bcb953000501b70168e9fe9d04001801b7017fe5955dfdad2789ff09000701b801d49702001001b8010cff02001a01b801070ad2018329af09861ce1aebad68711a0e8d6b3d107ec8184aedf05e0a2f2919b02ced5d6e4f501c8e6cdd6936997a2cbcd2fe7d5c5a31cd7e6c39509c7f7c1870983f0eec308e2eaa3ff0381a5cfc102f6a3b6d551000601b8018aa1a903001a01b8018cc15dfdad27968308000701b801d7bb02001101b8018301001a01b80185010006099a018529b109861ce5e3e6dee111a3bbf0ec8707ed9b9c82c905e193faf9ad02cf8989abc301c985b8e6f569a7b691ab2fef81aae51cdc9ab3a309c9b3bbe10985a2afc508e496dba90381e0e59702f6dcf3e351000501bb01699ab2ef04001901bb0180a0975dfdad279c8509000701bb01d98d02001101bb018501001901bb0114810101000013cb02000d9d29c909861d9ae3f7c79911c3a2ae918f07fbd5b7f0c105ebe0e4db8502d3f1e7faeb01cbf7beb08d6ae9a0d69330c78eecfd1d9188f4cb09db82fc990995f4bbdd08f4abf3a10387a6e99f02fc8ed18b5c000601bb01dc85b703001a01bb018c9f5dfdad27e49d08000701bb01ece502001101bb019d01001a01bb01ca0102000013c302000da129cd09861da3cecfd8cd11c8c8e381fb07fe89e7989505edc2f6aba902d4d8cd888701ccb594d1d16b89c7e1cf30d5e6b8811d99f0d4e709ddfaf1cd0998d7bde108f784e1f503889d94cb02fd81cba75b000501b8016afca8c304001a01b801b3cb5dfdad27f0a108000701b801f08902001101b801a101001a01b801c20100050f84010da329cf09861da883fbe1a711cb9bfdbab107ffa3feebff05eeb3ff93bb02d58bffced501ccd3ffe2b36b99dba7ad30dd929dc31d9ea4c4f509dfb6eca7099a88fee308f8b1999f0388d8aaa102fdbb88b552000601d3018cba8903001901d30182c7a15dfdad27f6a309000701d301f1db02001101d301a301001a01d301bd01010000150105072b0104270401121b130503011016000701e20113a902000dad29d909861dbe8ed88ce911d8bc81d4bf0885a6f58f9105f2e9ab9c9502d78cfcafdb01cdee97b69d6beabd84833181ed998d1db4a7f5bb09e6e2d1e909a180c3ed08ff8fadf1038b8096cf02ffdab9fb01a9cd9c9b6bdd91e738c4b48963000501e101b5c8b103000d01e10183a9cf5dfdad2894ad09000601e1010af9f503001101e101ad01001a01e101a80102000003021b0184240f0306110a080e0c000000030c04051602100e2433060c08020e25000a0bd7010db929e509861dd8cee0c18511e8afa0a783088cc483868d05f88fe08d8102d9c1abd7af01cfa79a9ae96ccbb2a6b731adf3fa991dcedf968f09efcab28509a9a9c9f9098799f9ed038de398d30382b3a8cf01aabce5ff6cbdfb8b38e9ccd55f000501b801bfdadd03000e01b8019fd35dfdad28b8b908000701b80183e102001101b801b901001a01b8018f01000605ea01bb29e709861ddd848cc9df11eb82badfb9088dde9ad9f705f980e8f59302d9f4de9dfd01cfc685abcb6cdbc5ec9531b59fdfdb1dd393869d09f186acdf09aadb8afb0988c6b197038e9eaea90382ece5dd01aad693ed6cce8cd138f286cf5e000501bb01c281e703000d01bb0184b3a95dfdad28bebb09000701bb0185b302001101bb01bb01001901bb01138b02000505ea01f902000dc529f109861df38ee8f5a111f8a2bef9c70893e190fd8905fdb694fded02dbf5daff8301d0e09cffb56daca7c8eb31d9fadba51de996b6e309f8b292a109b1d2d085098fa4c5e90390c69ad703858c97a301abd4f9936d9ee4af399ca8b162000501bb01cdc59903000e01bb0195d75dfdad28dcc508000701bb018dcd02001101bb01c501001a01bb01f801000505ea01e902000dcd29f909861e84e49998891282efa8db9f0898c9efccb10680fab89eb502ddc3a599bb01d1dbc9c2bd6decf5dfe331f7a9f1ad1dfae5f79b09fea1fd8909b798d48d0994d6a3910392b2f1af0386f28bdb01acbab0cb6ddfaac739be909962000501bc01d6e1c103000d01bc0185e4af5dfdad28f4cd09000701bc01949502001101bc01cd01001a01bc01e80102000001070081000dd329ff09861e92849db297128ae8f884c1089c98b6c7ef0683cdd2d6eb02deddbceda501d2b88af4e36e9db0b0fd328dada1f31e8881c7c50a82d5ed9709bbad97930998dbc98f0393e4b2b103889ec38501ad86ba956e8fdf9939d7be8769000501b801ddd6df03000e01b8019fb15dfdad2986d308000701b801998b02001101b801d301001a01b801dd01010000000dd92a8509861e9fa4a1cca51292e2c7ade3089fe6fdc3ad0686a0ed8fa102dff7d4c18f01d394cca7896ecdeb829732a3b0d2b91e959d97ef0a8789dda509bfc1da99099ce0ef8d039595f3b30389cafaaf01add2c3df6ec093eb39f0ebf565000501bb01e4cbfd03000d01bb0186dab35dfdad2998d909000701bb019e8102001101bb01d901001a01bb01d10101000012c702000ddf2a8b09861eacc4a5e6b3129adc96d78508a3b5c4beeb0688f487c7d702e191ec94f901d3f18dd9af6efea5d3b132b9b482ff1ea2b8e8990a8bbdcdb309c3d69d9f09a0e6958b0396c7b4b5038af7b1d901ae9ecda96ef0c8bd3a8a99e319d9a3a70febc19b70000d01bb018795b55dfdad29aadf1dcaeb11e08d0ba2f705f5af02d8a101cec71b000801bb01df01001a01bb01c60102000012a702000df12a9d09861ed4a4b2b4dd12b2c984d2eb08aea199b1a50690edd6f0f902e4e0b390b701d686d1f0a1708fd5c6ff32fbbe94d11eca8bd9970a98d99ddd09d093e6b109acf68785039adbf7bb038efcd7d701b082ea877081e6b338ffc3b119d9a3a71080a0f50889e2ef03d5f2e10299f8870188c6bb5dfdad29e0f11dcaeb11f2d50bb1d905fbc702d8a101d09f6c9931971dc1220df109eb09c70983038101e701a5694d372321150f0b070503011312a6010201be00390101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block21 (.nil))
      24 1924 0x1070081000caf28db09861ba7edffe8c310b1c1fff1f50bda9cedd1af07b9b5a2edfb05bb95fffba702bde78bcfa901bed7ba95ff63f0eddae12db3a69dcf1b9ee3dec9098aa19fc308c9d1c3ef08aaa0909b02edf0c1a502e3b5b08901dbc3c0e362000901d501a7e1bb03000901d501e09bb90299f88779d2a56fcc8d2599af1dcaeb16a8e916000701d501988f02000b01d501af01001a01d501e90101000008080a05230206182e02270108010e14000b01d901bd28e909861bc6e3b4a5b910c488b8fcef0be7bcf1ebbd07c1ecc8b8e105c1adbdd4a502c0ceedbdcb01c0afa88bad64e1f6c2f32de6d8e49d1bbdceefab0994c4fab908d3ac8afd08b3d793c102f18ed8ff02e6c7dbeb01ddbc82995c000901d901ccaba103000901d901e5cbfb0299f8877adbff70cab725c3bd1dcaeb16c28b16000701d9019bdd02000b01d901bd01001a01d901bf01010000650f1c1701120b050805011805130c0408011218000b04d701c128ed09861bcfce8cb6ed10c9aeededdb0beba1bc97c107c4a0f7e0b505c38fcfa4c902c1b5d2cae701c0ecfeacf165829dceaf2df5b0afa11bc6b6cfc70997bcefed08d68f8d8108b6b0829502f28584ab02e7bad68701de8382cd5c000901c001d6e4f503000901c001e790d703000501c00183ab70eec325cfc11dcaeb16c9a70e000701c0019ce102000b01c001c101001a01c001b30101000015a302000cc728f309861bdcee90d0fb10d1a8bd96fd0bf0f8abd9c707c7efbedbf305c5e2e9dcff02c2cfea9ed101c1c9bfdf9765b2d89fc92e8bb3dfe71bd3d29ff1099bf0dffb08daa3d08708bab5a89302f3b6c5ad02e8e78db101deedc39b66000901c401e6bbb303000901c401e9b7e103000501c401bead71a4d525e1c71dcaeb16d4910e000801c401a701000b01c401c701001a01c401a20102000001070081159d02000cc928f509861be1a3bcd9d510d3fbd7cfb30bf2ead0efc907c989d6afdd05c6d3f2c59102c3839ce59f01c1e8aaeff965c2ebe5a72e92dfc5a91bd8868fff099dacdad508dbd5918908bbe1dfbd02f3f1db8302e9a0cabf01df9183b56a000901d301ebd89d03000901d301ea9a8f03000501d301d28371b6db25e7c91dcaeb16d7df0e000701d3019ee902000b01d301c901001a01d3019c010200004f0e0603050e17060106100311000c03bb01cd28f909861bea8e94eb8910d9a28cc09f0bf6cf9b9bcd07cbbe85d7b105c8b68495b502c3ea81f2bb01c2a68191bd65e392f0e32ea1b790ad1be0edf09b09a0a4d08908deb8938d08bebace9102f4e886af02ea93c4db01dfd883e95c000801d40120f691f104000901d401ebdeeb0299f8877bf9af71dae725f3cd1dcaeb16defb16000701d4019fed02000b01d401cd01001a01d40191010100001c02181e0d0506161402160111000801e801158102000cd328ff09861bf7ae99859710e19bdbe9c10bfca68addd307cf8cccd2ef05cb899ecdeb02c58499c6a501c382c2c3e36693cdc1fd2eb7bac0f31bee89c0c509a4d8c09708e2ccd69308c2bff48f02f699c7b102ebbffc8501e0c2c4b761000901e70185e8af03000a01e70185f502000501e701b4b17290f92685d31dcaeb16e9e50e000801e701b301000b01e701d301001901e701158001020000020d051701181206543b0113070c0704100000002319062a0e09091006120c0d0c27000a068d010cd5298109861bfbe3c58df110e3eef6a1f70bfe98aff3d507d0a6e4a6d905cbfaa7b5fd02c5b7cc8cf301c3a1add4c566a3e187db2ebee6a6b51bf2bdb0d309a694baf108e3fe979508c3ecabb902f6d4dd8702ebf9b99301e0e684d15d000901c0018b859903000901c001eee8a30299f8877cc88772a2ff268bd51dcaeb16edb316000701c001a1f502000b01c001d501001a01c001fb0101000014eb02000cdb298709861c8983c9a7ff10ebe8c5cb990c83ef9fb5db07d3f5aba29705cecdc1eeb302c6d1e3e0dd01c3fdef86eb66d49bd8f52ed4e9d6fb1bffd980fd09aac8aaff08e892da9b08c7f1d1b702f8869e8902eda5f0bd01e1d0c59f7992cb8138c4b489219adbd772000801ba0104f18fad04000501ba01838972d991269ddb1dcaeb16f89d0e000701b701a3bb02000901b701230cdb03001a01b701ea0102000014d102000ce5299109861c9f8ea5d3c110f988c9e5a707d9f8a1c5a905d382edf78d02c8d2e0c1e301c59886dad567a4fdb5cb2ef9c4d2c51c95dcb1c309b1f490c108ef8a9fa508cecfe68902faae8ab702efc5a28301dcc394b567989a8f64000501cf01c0b9e303001001cf017de5b7569bd526bbe5178aa30ca8c305f5af03a68515000901d201210ce503001a01d201d0010200000518050f0202050112761a18080e02011016000701bf01149f02000cf929a509861ccba3deaac51193c8d299c307e5fe8e8bcd05dbedc688c102ccd4da83ef01c7ccb682a968c6c0eef72fc2fac9d91cc1e392cf09c0cbdbc508fcf9a9b908dc8c8fad02fefde39302f484858f01df9c838968b9c9cb38c4b4891ff1dbef0fb5c8b10889e2ef03d5f2e10299f8877faa935dfdad26f7f91dcaeb11e08d0acfa105f5af02d8a101cec76c9931971dc1220cf909eb09c70983038101e701a5694d372321150f0b0705030113149e010201b800290101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block22 (.nil))
      29 3044 0x18d1020004000601dd0119d3edbcc6e30fb2a88addd50affaef5b0cf06ffccb3b69b0590e2d8f4c703d58fd1e5c524000601b9010299bccad6c306000601b3017ff8d0becd05000501ae013bdab6d0b505001901a9010502fd014c01a401280bcf03001a03f201d0010cab024cfbc8b5d4a90bcf27fb098602aac491928901b38fa3f19f5de9c3c7c12ad2f094ef19cba9d9a908c3e39de3088789938f07e9cbb0bb02d7d8b18502cdeebae901ce9bb7835dddf68d4e00050487019fa7af030009048701bbaa9903000502ce01a28568e9ed22f8cf1dcaeb14fbc90e000702ce0196cd02000602ce018b1dc11e0bcf06001a048701a8010400000006000602e80119d8a2e8cfbd0fb4fba5968b0b81a19ac6d10780e6cb8a850591d3e1dcd903d5e0b3c29b24000602c4010299ed85a7dd06000602be0101808ed3ef9306000502b8013be4daabab05001902b301050785010a02ae01029ad684ad05000502a90101c8cb94e101a9cd9c9b0193bf9ea7018fa3b3b37992cb815dee87d35b96c3cf4d8be9f544eaa7df42eeb1cb38c4b48931958a8d2fe1919128b0eeab1fa4d7f11eb296c51dbfecbb1cd3f0d719d9a3a7189da8cd12e2e7f7129e8dc30fb5c8b10db4a5d50d839bf90b81d8a309eacee909c6d09d0889e2ef06a0f7fd068a84c10591edbb0184002901b901440bd103001a039001c7010404020110101202040103010101010f11030204070116054d88e8b9eeb70bd127fd098602aaf7c3d8d701b3ae8f82815df9d78d9f2ada9bfab119cfddc9b708c59f98bd0888bad49107eaf7e7e502d893c6db02cea7f7f701cebef79d5dee87d363000501d701a4d7f103000901d701bc8cc703000501d701b5db68fbf322fed11dcaeb14ff970e000817b7019301000601d701951dc11e0bd106001a02fb01a30103000018b7020009000601d90119e18dc0e0f10fbaa1da86f70b8585e4f2d507839afab1d90593b5f3acfd03d781f6fbc724000601b501029acdfaca9106000601af010180badad09f06000501a9013bf9a1e19705006501a401270bd503001a038001b6010c9f024da3a8c2a2d30bd52881098602abdea8e5f301b3ebe5a3c55e99fe98db2ae8f3c5b519d8c5a9d308c8978df1088b9dd69507edd0d6b902d989f28702cf9af29301cf85f7d15e8eaadf4e000501dc01afb8f503000901dc01bdd1a30299f88772dd87699fff238ad51dcaeb1586b316000701dc01989f02000601dc01a91dc11e0bd506001a02fa019b01040000189d020009000601de0119eeadc4faff0fc29ba9b0990b8adcd4b4db0786e9c1ad970596898de5b303d8f49c91c902acf8c0b9dd029bdfaabddf30000601ae010180fce4e1f106000501a8013c988cf1f905001901a30106d0828d8705004c019e012801001b019e01189c010c91024dcb88cef0fd0bdb2887098601b4c8a6d5eb5ecab8e9f52afef6f5fb19e5e0f9fd08cccafdff088fb2999b07f1d5fcb702dabbb38902d0c7a9bd01cff0b89f5ebedfb149000501d701bfcabb03000901d701bff8ad0299f88773988969d691239cdb1dcaeb15919d16000701d70199f102000501d7013ac71dc11d0bdb07001901d7010c8e02000502ea01eb020003000601d9011a88edcdaf9b0fd28ec882dd0b968ab3b8e7078e86cfa493059bafc2d69f03dcd8e6bdcd02afacefe1b1029e828aa4fb01b681a9bab7018280f985955fabae8ca93cd5e393bd460065019301270be703001a02e501ea010bfb024e9ac8e88dd10be7289309862baafdd7871a80989ad108d5b2de9b0897db9fa707f9e0c8b302dd9eb58d02d3a0989101d1c5b9bb5f9fc8d538c4b4891fdfedc745000901d201c4c6c10299f887748e8d6ac2b523c0e71dcaeb15a6f116000701d2019d9502000601d201831dc11b0be706001901d2010bf50104000017bb02000bf3289f09861aa3add5e3b70fe281e6d5a10ba1b892bcf30795a3dd9b8f05a0d5f7c78b03e0bdb0e9d102b1e19f898502a0a4ea8c9701b7baac9f830183858da8b9608ca3aedd2bd784b8931a9acfbba508de9abeb708a084a5b30881eb94af02e081b79102d5f986e501d39abad779000901ef018090d303000901ef01c994d503000501ef0184916baed923e4f31dcaeb15bcc50e000701ef01a0b902000601ef01bf1dc1260bf306001a01ef01ba01020000031c1a0113180401180c0c0d03090e00000013013429110b02190b0e0a22000a01f7010bfb28a709861ab58386869f0fecced0b6f90ba981a794fb079a8cbbeab705a49a9ae7d303e380b7dca902b3aee9a3bd02a1e6d4d0ff01b8b5d8e28b60ccf1c5d52bf4b3ce9b1aac9efbdd08e48aa99f08a5caa9bb08879cf1d702e1ee8de902d7defb9d01d4a8bbbf69000901f10195d2db03000901f101cc9e8d0299f88775d2e96bf6f123fcfb1dcaeb15cafd16000701f101a2d102000501f1013be71dc1250bfb07001901f101179b010100000629011009191502011206061f010401050112000000160515020c1018170d0c180513010e2b000a0af0010c8728b309861acfc38ebabb0ffcc1ef89bd0bb4af86998707a1a9c9e1b305a9c0cfd8bf03e6e58288ad02b5e398cb9101b9eedbc6d761ade6e8892ca0baafa71ac6d69cb108ecf289bb08adf3afc7088fa7bdd302e4d18fed02dab7e9f101d5fdbcdb63000901ca01b5f502000a09a601d0eca10299f88776c8ed6ce39524a1871dcaeb15e0d116000701ca01a5f502000601ca01a31dc1240c8706001a01ca01ef010100000107008116db02000c8d28b909861adce392d4c91084bbbeb2df0bba85f5db8d07a4f890dcf105ac93ea90f503e8d7a79eaf02b6fdb09efb01bacb9cf8fd61dea1b9a32cb6bddfed1ad3f1ecdb08f1a5f9c908b287f2cd0893ace3d102e682d0ef02dbe4a19b01d6e7fda970000901c601c687ad03000901c601d393ab03000501c60183ef6d99a724b38d1dcaeb15ebbb0e000701c601a7c702000601c601c11dc1240c8d06001a01c601da0102000016cd02000c9128bd09861ae5cdeae5fd1089e1f3a3cb0bbdeac0879107a7acc084c505adf5fbe19903e9f8ead7db02b7e495ac9701bb88f39ac161fec8c4df2cc595aaf11adcd9ccf708f49deefd08b4eaf4d1089685d2a502e6f8fc9b02dcd79bb701d7aefddd6c000901c301d0e8b103000901c301d4d88703000501c301ab9b6dbdb324bf911dcaeb15f2d70e000701c301a8d302000601c301d51dc1240c9106001a01c301cc0100050696010c9728c309861af2edef808b1091dbc2cced0bc3c1afc99707aafb87808305b0c99699cf03ebeb8feddd02b8fead808101bbe5b4cce762af8395f92cdb98dbb71ae9f59da108f8d1df8b08b8ffb7d7089a8af8a302e8aabd9d02de83d2e101d899beab63000901bd01e0f9f703000901bd01d6ff910299f88777e69d6df3c524d1971dcaeb15fdc116000701bd01aaa502000501bd013cf31dc1240c9707001a01bd01b701010000000c9f28cb09861b84c39fa2f3109ca8acaec50bcb8ac4a19f07afe3e5cfab05b48db9ba9702bacbf79ab901bce0e18fef62efd1acf12cf8c7f1bf1afbc4ddd908fec1c9f308bec5bbdf089fbcd5cb02ea9793f502dfe9c79901d9a7bf93630009039601f6bbff03000901d601da88c903000501d601b4f56ebbdd24e99f1dcaeb168bf90e000701d60193ff02000b01d6019f01001a01d6019d0101000022021033050f07010729030213020e140007038501169102000ca328cf09861b8dadf7b4a710a1cee19fb10bceef8ecda307b29894f6ff05b5efcb8abb02bbb2dca7d501bd9eb7b1b3638ff8b8ad2d879fbcc31b84acbdf50981b9bfa708c1a8bde308a295c49f02eb8dbfa102e0dcc1b501d9eebfc761000801c00121819d8304000901c001dbcda50299f88778dca16edfe924f5a31dcaeb16939516000701c001958302000b01c001a301001901c00116900102000015f702000cab28d709861b9f83a7d78f10ac9bcb81890bd6b8a3a5ab07b780f3c6a705b9b3eeab8302bd80a6c28d01be99e3f4bb63d0c6cfa52da4ced2cb1b95fbfead0987a9aa8f08c6eec1eb08a7c7a1c702ecfa95f902e2c2b5ed01dafcc0af7992cb8138c4b489209da7e70fb5c8b10889e2ef04ded6dd0299f88779aaf96fa881258dab1dcaeb16a1cd0ca8c305f5af03978b01cec76c9931971dc1230cab09eb09c70983038101e701a5694d372321150f0b070503011315f6010201c400370101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block23 (.nil))
      20 2928 0x713100719201017011808040104070f00051afa01060901060d0203485706031503181b15030f03041415000a0ce8010601d80118d3e2becab10ee5bb8bf9b70ac8bcbfb29512000c01c60103c2e9bfe68706000601c001028ebfa6a3d106000601ba017af9eebedf05000501b50139b0ab83d705006501b001270b9503001a038601f9010dc50249fba7bbdf930b9527c1098606dcd585b79904f793d9a8bd029ef1d792b301ac91818b855a958ce19b28fdfa94f518cbc9a693089998b7b107deedb5d507c2c2ebf902caa4bcc702c0ebced301c695f19156000501d60187a5db1e83a8b51281fed30995ae9104a585e302c080f96de7c76ad5d321ca951dcaeb1492f326000701d60186df02000601d601e91dc1200b9506001a038601bc010300001ae3020009000601d80118dccd96dbe50eeae1c0eaa30acca189de9912000c01c60103c48b839fb306000601c001028fa09bc68506000601ba017ba5f59feb05000501b50139c4f2b9c305006501b001270b9903001a03b401e2010db9024a95e7c493af0b9927c5098606df89b4deed04f8f5eaf8e1029fd8bc9fcf01acced7acc95ab5b3ecd7298cd1dff918d4b186af089c90ace507e1d0b7d907c59bdacd02cb9ae7f302c1dec8ef01c6dcf1c556000503b4019efb971e8e89b91288b8ef0998d2c504a6cabf02c0f3cd6e8ef36afbef21d6991dcaeb149a8f26000702840187eb02000502840137fd1dc1200b9907001a03b401b101000503b401c1020003000602860118e9ed9af5f30ef2db9093c50ad1f7f9a09f12000c01f40103c5fda8b5b506000601ee010290b1cbb9d306000601e8017be7ffb1bd05000501e30139e3ddcaa505001901de010506de010a01d9010506de010501d40101c1ed808f05000606de018ec5a3e9018abbc99d7992cb815adad0fd588ed1c14d8be9f542c2bbb140cf808521003501b001310b9f03001a038101c0010da1024abdc7d0e1d90b9f27cb098606e2d7fbdaab04fbc985b19702a0f2d3f3b901adab98deef5ae5eebdf129a2d590bf18e1ccd6d908a0c49cf307e5e4fadf07c9a180cb02cccca8f502c38b809901c7c7b29356000501d101c2bbb11e9e9aff12929099099dc99304a8f1c902c29fcb6ec9f56bb59921e89f1dcaeb14a4f926000701d10189bd02000601d1019b1dc1200b9f06001a02fb01a0010400001a95020009000601d30118fbc2cb98db0efda7f9f59d0ad9c18df8a706e7c0daa9d318000601bb0103c8c0afa88d06000601b5010291f3b5febb06000601af017cc08cf3d505006a01aa012601001b01aa011a94010d9d024af2c7e1ca910ba727d3098604ff8da8d1df02a2c09e8df101aea6c5a1f75ba6bcd4e929c084a6c718f39c979108a6b487db07ebaafee707ced2ddf302ceb8ffcd02c4f0f4d101c8d5b2fb7992cb8142f1e6a91eb3dd87129f84d109a491fb04abfb8102c484f36f98cd6c81d12280a71dcaeb14b3b17c000702e3018bd502000602e301c31dc11f0ba706001902e3010d8a01040000100f031801190f011d18010218020a020803121900051401090b1b011509291608070c1305010e0f000c13f0010602c5011984ada3aa8f0f82ceaee6890adda5d8a4ab06e9f589d1a718000602ad0103c9e1f2e1b906000602a7010292d4aba0ef06000602a1017cec93d4e1050005029c013aa1b3ebe9050019029701050a94010a029201050a940105028d0101c3bbf5db0500060a94018fddb6fd018bcfafc17992cb815bbbbaa158ecd8b51500050a940189bbe54193fcc938c4b4892ff4bcff2ec58feb1300050a9401bebe8b1dcef2e71cdfbe991bf6a38d19d9a3a7189da8cd12a5beed11e2c4f10fb5c8b10d88bf9727002d01b9013d0bab03001a03a401ff010904040d060c04190413090b0104070110054b8d87e9fead0bab27d709860580efbaa28302a3a7839b8d01aee49bc3bb5bc6e3e0a529cedbf1cb18fc83f7ad08a9abfd8f07ee8e80eb07d1abccc702cfafaaf902c5e3eeed01c99cb3af5f000501eb0189bbe51ebebe8b12a5beed09a7b6af04adbfdd02c4f7c76fbff96ca7ed228cab1dcaeb14bacd26000701eb018ce102000601eb01d71dc11f0bab06001a039501ff010300001b0106021c130511032e011b12050e14000a0692010601d8011988e2cfb2e90f85a1c99ebf0adf97fdbaad06eb8fa1a59118000601c00103cab2d4be8f06000601ba01029384e5f28906000601b4017d829785a705000501af013aabd7c6df05006501aa01270bad03001a02fb01f5010cff024b9aa7ee98bb0bad27d909860581e0c38a9502a3dab5e1db01af8386d49d5bd6f7a68329d687d78d1980b7e7bb08aae7f7e907efbfc1ed07d2d883f102cfeac0cf02c69dabfb01c9bff3c950000501d10195a6c31ec3eecd12a8dbfb09a988c904aea28b02c5b0f16fd3cf6cbafb2292ad1dcaeb14be9b26000701d1018da702000601d101e11dc11f0bad06001a02fb01fa0103000019d7020009000601d301199682d3ccf70f8d9b98c7e10ae4eeecfcb306eedde8a0cf18000601bb0103cca4f9d49106000601b50102949695e5d706000601af017dc4a196f905006a01aa01260bb303001a03d501d6010cf9024bc287fae6e50bb327df09860584b3ddc2cb02a4f4cdb5c501afdfc886c35c87b1f79d29ec8b87d3198dd3b7e508af9be7f707f3d484f307d6dda9ef02d19c81d102c7c9e3a501caaab4977992cb8143b8e6dd1ed4809312b2b3a509adff9704b0c99502c6dcef708ed16cf4a522a4b31dcaeb14c9857b000702ab018ef902000502ab0138ff1dc11f0bb307001a03e401eb01040000140a1806102909180f090204060207041016000a09da010602a50119b0c2dc81930f9d8eb79aa50af09ccc80bf06f5faf697cb180006028d0103d089c480950600060287010296b8f5ccf30600060281017ec8b5ba9d05000501fc013b8898f98505001901f70106d0828d8705000a01f201029ad684ad05000501ed0101c694e4af01a9cd9c9b0191db81c9018dc5d9fd7992cb815cdce9dd5a89b9a14d8be9f543ffe7914286f6e538c4b48930c980c32f979dff28b0eeab3c003501b9013501001b01b901199b010404020a1a150104031b02030b02030110054c91c89483b90bbf27eb09860589da92b3b702a7a8fcdd9901b198caeb8f5ce8a799d12a9891e8df19a88ad8b908b883c89307fbfd8aff07dee7f5eb02d3ff83d502caa2d1f901cbffb5b35cdce9dd38c4b4891ef4a39f6c000901ee01b597a903000501ee0184d567d9bd22c8bf1dcaeb14ded90e000701ee01929d02000601ee01bb1dc11f0bbf06001a039201cd0103000013170105141a15031a180204080703011016000705f60118ed020004000601d80119c6cdb8acd50faaaebbb4b30af9d885eec906fbfdecbadd058e8fbebc9103d39daccfc324000601b4010298ab9ae2f506000601ae017fb6c6acfb05000501a9013bbbcbbfd305006501a401270bc903001a02f701ec01000502f701d3e8a985ff0bc927f5098602a9a9f9be9f01b2b2e2bef95db988f6a72abcece4a919be8e88ff08bfafadd50882f4d08907e5c68abd02d6a6f08302ccc283bf01cdb0f6b55dadc1bb48000501d3018f95e903000a01d301838f02000501d301e78368b3db22e6c91dcaeb14f0df0e000701d30194fb02000601d301ed1dc11e0bc906001a02f701b6010400000006000601d80119cb82e4b5af0fad81d5ece90afbcaab84cb06fd98848ec7058f80c7a4a303d3ee8eac9924000601b4010298dbd5b48f06000601ae017fccc9ddc105000501a9013bc5ef9ac905006501a4012701001b01a40118e3010cbd024ce188ada08d0bcb27f7098602a9ddac84ed01b2d1cdcfdb5dc99cbc852ac498c9eb19c2c1f98d08c0eba8af0884a6918b07e6f2c1e702d6e285d902ccfbc0cd01cdd4b6cf5dbdd38138c4b4891f94c6ab0fb5c8b10889e2ef04b9e5bd0299f88771fad968c5e122eccb1dcaeb14f4ad0ca8c305f5af0395c101cec76c9939f71dc11e0bcb09eb09c70983038101e701a5694d372321150f0b07050301130cb1010301a800230101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block24 (.nil))
      19 2183 0x706020213070e22153512050c0d000e1599010601d80117caece8bccb06000601d2010a8de5bf87d706000c01cc0103afa1eaad9d06000601c6010282e18cceab06000601c00175cf85dde505000501bb0136f1d8818d05006501b6012701001b01b6011ea1010f9d0246e0c6b9b5e10ad7278309860e93a7d8a4ad06b7a9a890c304dbe2c88c8f0292b8b885c101a4d58883a756a0aeefb9279aacc9f717c38192e107ebd5dbcb07b3eed6970798e1b8e302bbfa9cdd02b2f5e8a101bdc9aaeb7992cb813db194ed1cdcc8b710deeeb56d000502b5018d9cd103000502b50185dd60af85208fd71dcaeb13a38108e1af05f5af02f5e517000602b501b31dc1210ad706001902b5010f9001030400071288010602b60117d88cecd6d906000602b0010a93bcaec9dd06000c02aa0103b1948fc39f06000602a4010283f2bcc1f9060006029e0176918fefb70500050299013790c391ef050019029401050b99010a028f01050b990105028a0101b8faf9ad0500060b99018880babb01848ed6d77992cb8156c68df75489abc34d8be9f53fbbf9933dd3d320000503e3012daae8e92c84f29d28b0eeab1cecd9fd1c838ec11b99d8bf1ab691ab19d9a3a7189da8cd11a7cfcb10e8a2a70fb5c8b10caecb9134002d01b6013d0add03001a03b701f1010ef9024788a6c6848b0add278909860e9ba1a7cdcf06baf7ef8c8104deb5e2c4c50293d2cfd9ab01a5b1c9b5cd56d0e9c0d327b0affabd17d09ce38b07f089cbd907b883999d079ce6dee102bdabdddf02b4a29fcb01beb3ebb956c68df738c4b4891cecd9fd6800090281018fc3db0299f88769c0df60e59720a1dd1dcaeb13adeb08e6a505f5af02f7b71f0006028101d11dc1210add06001a03b701f801030000180119182d07140301120210000703c9011402040418161a1301201202021202031011000c03cd010601d80117e9e29cf9c106000601d2010a9b85c3a1e506000c01cc0103b3d796b5f706000601c6010285b4a786e106000601c00176e99db1cf05000501bb0137b9d1fdc705006501b6012701001b01b6011db5010ee10247bda6d6ecc30ae5279109860ea5ee91afa706bfe0cddba904e1fa85e58d0295a099f3e301a6acf5f8d55791b7d7cb27cddf90c517e1eca3c307f5f9b6c107bdc99da507a298bc8902bf98b4b702b688948301bfc1eca15786d48f610005029701829c8503000902970192cd930299f8876a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf1f000502970135f91dc1210ae507001a03cd01da01030000170c03221826091b0a01010901010e0000000403031d11011039150615012300080aaa010204020a0e02140301120402543c100818011213000c0dbb010601d8011891c2a9c7eb06000601d2010aac8a91e7f706000c01cc0103b9ae85f7fd06000601c6010288e8b6e1cb06000601c00178afbbe6c505000501bb01389693afed05006501b6012701001b01b6011cb5010e9f0248b4c6fcd7c10af727a309860ebddaffab8d06cacca2cde304e9f3d58eaf0298eee0efa101a8c2ba8fc758a2e7cb99288fe9a2971889bf94c108839586eb07ca86e6b707aea8ae8302c3acf7bd02ba8dba8101c281ae8b5897f28561000502a301b2d0d703000902a30199c2b10299f8876bc0bd62cfe520eff71dcaeb13dce108fbcf05f5af02fec51f000502a30136d31dc1210af707001902a3010e9a010300000b0d2639120105011a0b010b0c0000001a04030314010201130302301305060f030c0409142b000a0a82010601fa0118a7cd85f3ad0ecafb83c59b0ab5c5cbd68112000c01e80103bcc1eec7ab06000601e201028adadbf7cd06000601dc01799dccd9a305000501d70138c9c5f6bb05001901d2010506f3010a01cd01029ad684ad05000501c80101bde7da9101a9cd9c9b018bc8f3f70187ca89130005038a013d01b0012e0b8103001a038601f3010dfb0248f6e791da870b8127ad098606d0cf98f0f504eea9819789029aefddd0a701a9dcd1e3b158f3c9a7ef28b4c49de1189fc2c587088ac0ecad07d0feabc107b586c2d502c5d4e3eb02bcacebc701c3b2ef8d58e8c9e338c4b4891dcdc3a10fb5c8b10889e2ef049dae970299f8876ca2eb63aa83218e811dcaeb13eee70983e905f5af0381a3018a000601d601851dc1200b8106001a038601f9010300001b9d020009000601d80118c6c2bab0a30eddc1bcd0950ac2e5cff08f12000c01c60103c0f79ad08506000601c001028dadf6b08306000601ba017ab7e4ad8d05000501b5013991bff2f505006501b001270b8f03001a03d0019c010dd30249d3c7af90e90b8f27bb098606d986bebbdb04f4c0bef087029dd7bfbec901abb4bfd8df59e4d2908128e7f6e4af18beadd5e90894e4c7a307dad8f2cf07bebdc5fb02c8f2fbc502bfbf97a901c5abb0c356000502a001e3e5c11df396ef11f8a7a90990b7c304a2ded902bed4fb6dacc56a9ca921b88f1dcaeb14888926000702a001858d02000602a001cb1dc1200b8f06001a03d001ce010400001406020218040c02051913051824010a01011200000003010213140810083b0e17020c28000703ab011c03011802022c040f0801040e20160110110005090101070081040005038a010601dd0118cfad92c1d70ee2e7f1c1810ac6ca9a9c9312000c01cb0103c298de89b106000601c501028e8eebd2b706000601bf017ae3eb8e9905000501ba0139a687a8e105001901b50106d0828d8705004c01b0012801001b01b0011b85010dc50249ee87b7c5850b9327bf098606dbbaede3af04f6a2d0c0ab029ebea4cbe501abf295faa35a84f99bbd28f6ceafb318c795b6850897dcbcd707ddbbf4d307c196b4cf02c9e9a6f102c0b291c501c5f2b0f77992cb8141fbbafd1dfdf7f311fee1c50993dbf704a4a3b502bfc7cf6dd3f16ac2c521c4931dcaeb148fa50ca8c305f5af03869901cec76c9937df1dc1200b9309eb09c70983038101e701a5694d372321150f0b07050301130dc2010301b4001d0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1301,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block25 (.nil))
      17 2335 0x70227060616150314040e04060a0a051011000803a401ab020003000601d80116b98cba9db106000601d20109cfa9f4b19506000c01cc01039ab8d1bb8706000701c601f6a1fdd6d105000601c0016ff8969bdf05000501bb01349ebdc8d705006501b601270a9503001a03c101aa0111db0243aba5aed8930a9526c109860dbbedefdeb7068fc99bc29904becfa59fbd028598b3ebb3019cdbb8da85528ba9f29b25a887b3f516b1d19f9307bb9b8ab107868cf4d506eca796f902acd9d1c702a48d87d301b4b5e4915281969f3c91f6db1bab87b510b3b7d308aca19103f3eee302a3abf963fcc7618ed31ec9951dcaeb12abf308ab9d068ed102e3df01d5b96c9932e91cd5210a95019c001a03c101d5010400000c0b020101030f070101282048010e140009078a012393020004000601f50116bdc1e6a68b06000601ef0109d19c99c79706000c01e901039b89b397dd06000701e301f6d2b8a7eb05000601dd01708e99cca505000501d80134a8e1a3cd05001901d301050787010a01ce01050787010501c90101afc3f68705000611a5018188f5b17db0c28508003d01b6012d01001b01b60123920111cb0243b8c5b2f2a10a9726c309860dbec18a96ed0690e3b3968304bfc0ae87cf0285cbe6b281019cfaa3eae7529bbdb7f925afb399b716b6858fa107bcd7858b0787beb5d706edd3cea302ad94e79d02a4c6c4e101b4d9a4ab5291a7e53c9de1b91bb0b7f710b6d4e108adf3ab03f4d19102a3e5a364909d61a1e11ecf971dcaeb12afc108acef068feb02e4a501d5e36c9932f31cd5210a97019d001a03c701c901040000080604020202131a0104131b0513121f100000001d030318012f070d010710290303030429000803b3010e0104031504310a0b2a210b000709ec01010700810400070396010601d30116c6acbeb7bf06000601cd0109d580e3f39b06000c01c701039caaf6d18906000701c101f7b3adca9f05000601bb0170baa0adb105000501b60134bda8d9b905006001b1012601001b01b10122e30111bd0243d385bba6bd0a9b26c709860dc3e7bf87d9069397e2bdd704c1a2bfd7f30286b2cbbf9d019db7fa8cab52bbe4c3b525be8ae4bb16beecefbd07bfcefabf078aa1b7db02ae8b92c902a5b9befd01b5a0a4df580005028101b5b6f51bbb98fb10bd8efd08b197df03f695ed02a4d7f764b7c961c7fd1edb9b1dcaeb12b6dd08b09306929f02e5b101d6b76c9933871dc1200a9b3b001902810111b10103000022170201061002260505260f0f030115000c06e3010601ec0116e0ecc6ebdb06000601e60109e0aec2f7a706000c01e00103a08fc0fd8d06000701da01f9d68db1bb05000601d40171beb4d0d505000501cf0134fafefafd05001401ca0106f8b788f30500050a9e010a01c001050a9e010501bb0101b1d7e8970500050a9e013d01b1012b0aa703001a039f01dd0110f10244a2c5d4c3910aa726d309860dd3daddda9d069ab4f0b4d304c6c8f4c8df0288e6fae6f1019ef0fcf0f7539cd9e5e925ea91c5c716d9a4909107c8b6dadb0792cabde702b0ee94cd02a892add101b6f5a5fb7992cb813cfcb7a91bdbbc8710d0bdd108bb84fb03fae48102a7aff365adcd62bad11effa71dcaeb12ccb10ca8c30699bb02e8d501d8b36c9933c31dc1200aa70197001a039f01ee01030000140407031a15110802540101020404011016000803b501c9020003000601d80116e5a1f2f4b506000601d20109e2a0e88da906000c01cc0103a0e0a2d9e306000701c601fa86c882d505000601c00171d4b8819b05000501bb013585a2d5f305001401b60106f9e3c09d05004c01b101270aa903001a03b001c80110e90244afe5d8dd9f0aa926d509860dd6adf892d3069bcf8888bd04c7b9fdb0f102899aadadbf019f8fe881d953acedabc725f1bdab8916ddd8809f07c9f2d5b50793fbfee902b1a9aaa302a8cbeadf01b798e69557000501ff0188a2871be0ecc910d3dadf08bcd79503fbc6af02a7e99d65c1a362cddf1f85a91dcaeb12cfff0ca8c3069ad502e99b01d8dd6c9933cd1dc1200aa93b001a03b001e4010400000f05352d0201220b0f0a02010c1200051601041a1628050103270a0c06010201020f000d03b601218b020004000601d30116f2c1f78ec306000601cd0109e7f7d7cfaf06000c01c70103a2d2c7efe506000701c101fb97f7f6a305000601bb017296c292ed05000501b60135a48de6d505006001b1012601001b01b101218a0110d10244d7c5e5abc90aaf26db09860ddea7c7bbf5069f9dcf83fb04ca8d97e9a7028ab4c581a9019feca9b3ff53dda7fce12687c0dbcf16eaf3d0c907cea6c5c3079890c1ef02b2daeba502a9f8a28901b883a6e37992cb813dabe2a11bf0fe8f10ddb28908c1cde303fdedb902a9959b65fca56387891f97af1dcaeb12dae90ca8c3069ea302eaed01d9db6c9933eb1dc1200aaf0198001903ac0110c50104000014062c061a0f06030c020a18080501020405121900061c01040214041728061b160e02050104011010000b04ae011ed302000ad126fd098617bdcce4a2bd10000602f0010a888ecfc5d106000c02ea0103adafc5979b06000602e4010281cfdcdadd06000602de01758cfbcc9305000502d90136d2ecf0ab05001402d4010794dc92e506d0828d870a000a02ca01029ad684ad05000502c50101b7ac83e101a9cd9c9b0186e8a7a70182faf0b37992cb8155e5a4d353aba4cf4d8be9f53ef4f8df3d8ed6cb38c4b4892cf88d8d2bd3d09128b0eeab1cccb6f11be3e1c51afba1bb1a98c9d719d9a3a7189da8cd1194a0f710d5bac30fb5c8b10ca0e0d50bf3f2f90b81d8a308feb5e908ddc39d0889e2ef05dc8afd05c793c10591edbb048af5c703fbfbd303d5f2e102b9e09102b0e3e50299f887019c000601c5015ff8f35dfdad58e0c1569bd50c000601b9011cdec713989711e08d119f910ddab50f001201ad015001001b01ad011ed10146b8e6ace7b70b26fd09860e8bae88fb8b06b3dae1958504d98fadd3d902919ea0b1d701a3f8c6d18155eff49e9f2784a999b117b5e5c2b707e7a1ebbd07afda939102bac8dbdb02b1c9b0f701bcdeea9d7992cb813ef4f8df1cccb6f11194a0f708ddc39d048af5c702b0e3e568cadb65cbf71ffdd11dcaeb13989708dcb905f5af02f49301cec76c9935951dc1200ad109eb09c70983038101e701a5694d372321150f0b07050301130fa9010301b100170101000100
      (by decide) ⟨650, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,2,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 199 0x119102000506018d0201000011810700050601f10100050601e90100051f01e10208050f051815333c0b01181b11050e0510df1400052701cb0100050601c90100052101b50204140c0408181519012a070409060501100510b30203000010b31c000506019b01000506019301000506018b0100050601850201000010810700050601ff0100052001fb0238042718040301011719030a02040101030112050200000ff3020100000fed0223161b11040311041b0c100c08010e050feb02033600430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block27 (.nil))
      36 282 0x12fb0200053a01ed02040303260a0e05017804181719010e0512eb1400051b01e102150304183e0302011804181101030301100512df1600052101d50100052101cb020f01041c18180f07021f0b0203011801100512c91600052101ab0100052101a102010414191902110727090c01020306011005129d0203000012991c0005060105018d0112810200054201f102130405173821080c0f0c09010c0511ef1200054a01df020d021508090b0f6c01010a0511dd022901042012021502010828020b0c0e0504000011d32600050601bb0100053901a7021c011f170118040e0501222501010e0511a502030000119f026f2118180e04030101010f1904040d0704011205020000119902010000119502013c00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block28 (.nil))
      35 317 0x15c5021502290715041106190e020803160e0515c11500051d01b9021a0901302a02011b1008030e010202010101120515b51800051f01a70201000015a10222020f0405182e02042804020a0d0e05159f1a00051b0195021319080f0d290310071902021003010110051593020300001585021e0813081111041803180c0108040e0515810203000014ff020d020518170c1f06111e0d0109010101100502000014ef4d00050601d50100053301a3020a18018f05141503180c0501070c0514a1026e1e041816021001070a1c0a030b0a011005149f0205000014932e000506018b0201000014850700050601cf0100050601c70100050601c10201000013ad02110308230518160101300c0104080e0513a902030000139302150103010e02202c011304041b0a040601011205020000138f02013c00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block29 (.nil))
      36 248 0x19a10217073c06031419060d0405030c05199d1300051b01f30210031406041701230c0f0a240106040210051815000501c10118e90200050601d70100050601cf010005060105650118a30200050601f10100050601c10201000017a102131e28090f04040113031a0202090606101900051601f5021522054601080904041701020b0c0e0502000016df020d0104020e4f0310684301060d0a0e0516dd0203000016d13000050601bd0100050601a302010000169502100f040115010204142f011404180d0404010201140516910203000015fb0201000015ef02070f060119010b3d2402030501020e0515ed02034100450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,2,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block30 (.nil))
      36 2499 0xa9b26c7098602f0d9d48a90a901dd9c98ecbcff49deddcee9d545d1f6eefc89179ba7cfd48316c6acbeb7bf0df6e4c9b2b533000701d201d2a1c390e7028e8f9ec1e901a28992a7bf54f2c0b9a126cba8f78f1793cbe18907dbeecb8307bfcefabf02ae8b92c902a5b9befd01b5a0a4df39000501d201b5b6f51bbb98fb10bd8efd08b197df03f695ed02a4d7f764b7c961c7fd1edb9b1dcaeb12b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b3b001901d20122ef02000604f201a726d3098602f48afac791ad01dfa096aad79b4ab5b28e9d8946a3e2cdf48d17b6cbc4d1af16e0ecc6ebdb0e8793dcb0e931000701d501d7dbf490a30290ccd7d8ed01a3c7ce9bdb55d6a2f08526f8d5d5eb17aee6cd8d07e4f7c4af07c8b6dadb02b0ee94cd02a892add101b6f5a5fb7992cb813cfcb7a91bdbbc8710d0bdd108bb84fb03fae48102a7aff365adcd62bad11effa71dcaeb12ccb10ca8c30699bb02e8d501d8b36c9933c31dc1260aa779001a01d501e90101000021d502000aa926d5098602f4d396a6d1c301dfcbc0cab0f54ac3eaee90a746b1b4c8b2e317bb91c2e6a116e5a1f2f4b50e89f0f4f0c73b000701cb01d8d0a6faed029181cbf28301a3e7adc4b555e6f3a3eb27809d90a517b3ab89e307e6b983a107c9f2d5b502b1a9aaa302a8cbeadf01b798e69539000501cb0188a2871be0ecc910d3dadf08bcd79503fbc6af02a7e99d65c1a362cddf1f85a91dcaeb12cfff0ca8c3069ad502e99b01d8dd6c9933cd1dc1260aa93b001a01cb01d401000606b201af26db098601e0cdbfa9be834aef958dea8146daaab7eee517c8e3bda4f716f2c1f78ec30e9288beafe12a000701cb01dbadbfbacb0292a0a8bdc501a4c6cbbec35698e4bf9d2796f3bfd317c0f8bfe507eafdbff707cea6c5c302b2daeba502a9f8a28901b883a6e3390005039901abe2a11bf0fe8f10ddb28908c1cde303fdedb902a9959b65fca56387891f97af1dcaeb12dae90ca8c3069ea302eaed01d9db6c9933eb1dc1250aaf3b001901cb01219502000606b801d126fd098601e6ae8dc4b2fd4ce4d9ec90ff48c29bda989b1896899e888917bdcce4a2bd0ec0b8deeb9f2a000701ce01eae89fceb50299a3dfe9bb01a8e29ff2bd58b3bbafe32897b2a1ad188e84c79b0884d6ed8907e7a1ebbd02bac8dbdb02b1c9b0f701bcdeea9d39000504ed01f4f8df1cccb6f11194a0f708ddc39d048af5c702b0e3e568cadb65cbf71ffdd11dcaeb13989708dcb905f5af02f4932f000601ce01951dc1250ad106001a01ce01db010100001eab02000ad72783098601e7b08ca3c08b4d90848bead948eb91c9d49d18a3db98c6df17caece8bccb0ec8d0a8aab934000701ce01edc5b88e93029ac2bcb4fd01a9c1bdeccb56a0aeefb928ae88d0db17c38192e108899ba9df07ebd5dbcb02bbfa9cdd02b2f5e8a101bdc9aaeb39000501ce01b194ed1cdcc8b710deeeb50b000501ce018d9cd103000501ce0185dd60dfb9208fd71dcaeb13a38108e1af05f5af02f5e517000601ce01b31dc1250ad706001901ce011eaa010200001dfb02000add2789098601e8b28b82cd994dbbaeabc4b3499487b9909f18b1ad9385b517d88cecd6d90ed0e7f1e9d335000701d101f0a2d0cdf1029be19980bf01aaa0dbe6d956d0e9c0d328c4df808917d09ce38b088ddfe6b507f089cbd902bdabdddf02b4a29fcb01beb3ebb97992cb813dd3d38f1cecd9fd10e8a2a749000501d1018fc3db02a29eab69c0df60e59720a1dd1dcaeb13adeb08e6a505f5af02f7b71f000601d101d11dc1250add06001a01d101fa01020000000ae52791098601e9dfb481b4814df591ab91ab49cacfa38af747bda6d6ecc318c3c58bd8fd17e9e29cf9c10edbdcd3e8cb37000701d101f3f49bf899029db4e9e59701ab9fd989c15791b7d7cb28e2fce9f117e1eca3c30893e5e1fd07f5f9b6c102bf98b4b702b688948301bfc1eca139000501d10181d0e71d829c8510f4e7bf0b000501d10192cd9302a29eab6a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf1f000501d10135f91dc1260ae507001901d1011d01000601d1010af727a3098601ece5b09edbab4ef7908a9eb94ac5b0f1befd48b4c6fcd7c118ecbafb94ff1891c2a9c7eb0ef4a3b0a69931000601d10104fc8be5b7b302a190ffc7dd01adbdb2f7eb58a2e7cb9929a6fff7fb1889bf94c108a1b397ff08839586eb02c3acf7bd02ba8dba8101c281ae8b7cdb84bd3ee98bcd1db2d0d7119183954a000501d10199c2b102a29eab6bc0bd62cfe520eff71dcaeb13dce108fbcf05f5af02fec51f000501d10136d31dc1260af707001901d1011cbd01010000000b8127ad098601eebe83bd9bed4fbfabe9decf4b89cad5f8ab48f6e791da87198398f1fdb918a7cd85f3ad0f81f5aae4ef38000701d40180d1e3cca502a399c4c5cb01aedc8fc3ad58f3c9a7ef29cce59c9d189fc2c58708a8fad2b9088ac0ecad02c5d4e3eb02bcacebc701c3b2ef8d58e8c9e33a99b5a51dcdc3a10fefd4ad08a899f3049dae9702a29eab6ca2eb63aa83218e811dcaeb13eee70983e905f5af0381a36d000601d401851dc1260b8106001a01d401fb010100001ba502000b8f27bb098601f0edab9b8fe350a4b98985a14be988afaf8549d3c7af90e919a382e58fd718c6c2bab0a30f9581d6a3813a000702bb018780c7b6ab02a68bf1f5e501b0baaae0a359e4d290812a81d9b5b318beadd5e908b3c58ad70894e4c7a302c8f2fbc502bfbf97a901c5abb0c37cdb84bd41e3e5c11df396ef11f8a7a90990b7c304a2ded902bed4fb6dacc56a9ca921b88f1dcaeb14888964000702bb01858d02000502bb0137cb1dc1260b8f07001902bb011ba4010200001b8d020601010f0a1501930c091b0e0b0c051b8b02120c0202021502011c0e051918250a0210051b8702060806021a141a1208180f0902020905060112050600001b81020c030304020f1e03122c08021a0a0101080312050200001ae96300050601c7020100001a9d02000ba727d3098601f4f5a697c49b51d1e287ec894d8cdfed9f8d4af2c7e1ca9119d9cacf8aaf18fbc2cb98db0fb5dffc9fe909a7c9e7e2eb0591f5a9b5a302ab86e4a3ed01b3b7a2c8db5ba6bcd4e92adcb2f2eb18f39c979108c5d6fdaf08a6b487db02ceb8ffcd02c4f0f4d101c8d5b2fb7cdb84bd42f1e6a91eb3dd87129f84d109a491fb04abfb8102c484f36f98cd6c81d12280a71dcaeb14b3b10ca8c305f5af038bd501cec76c9938c31dc1260ba709eb09c70983038101e701a5694d372321150f0b07050301131a9c010200001a8702120502111b14010710070130020a0208020112051a83020a082f072b0113052401050401020e051a81028500052c01fd021e1a041c140b0606121f17020c0519fb021a1104011a0f06141f180d0504010101100519f70205000019dd02012f00450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1259,1,true⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block26 (.nil))
      16 1890 0x25e7020004001201dd0109b8ceb6a8fd06000c01d7010392efbce2ff06000701d101f1dcbe889905000601cb016defedd59705000501c60133a39185cf05001901c1010506f8014c01bc012809fd03001a03c501e60112f702428ca4fc9eeb09fd26a9098616848ca9b4f90d9c87b2b9af06818effd4a104b482bbbde50280afd59c8b0199e9b390ed50c9bfadb324cff9f1dd15fce2ddeb07a9cbc9f906f5bae8bd06dc91ff8102a793cdbf029edbaaab01b18be1d950bfc3d73b83f5f31aeac19d108cdaab0898c6d903ead2bb029dfc816290bf5fa9ab1e80fd1dcaeb1280cb0897c506809902dd9701d1c1698d31f11cd52209fd01a2001a03c501f3010400000806020401030c0c130513010414191b0a030b18000707dc0110010401170401210b0414042a1f0e000f0bb3011201d80109bac0dbbeff06000c01d2010393c09ebfd506000701cc01f28cf8d9b305000601c6016e85f185dd05000501c10133adb4e0c505006501bc012709ff03001a03da01c90112eb024299c580b8f909ff26ab09861688c1d5bdd30d9edaccf1e50682a997a88b04b4f3c4a5f70280e387e2d9019a889ea1cf50d9d2f39124d7a5d79f168196cdf907ab87c4d306f6eca9bf06ddbeb6ab02a7cee395029f94e7b901b1afa1f350cfd59d3b8fe0d11aeff1df108ff7b9089a98f303ebb4e9029eb5ab62a4955fbcb91e86ff1dcaeb1284990899970681b302dddd01d1eb698d31fb1cd52209ff01a2001a03e901e40103000017011816010130080d0318070512000603e901090499012593020004001202930109bea5a5eb8306000c028d010394e1e1f981060007028701f2ededfbe70500060281016eb1f7e6e905000501fc0133c1fc96b105001901f701050498010a01f201050498010501ed0101aceb87b30500050498017f8baae57bba97c97992cb8150eff8a94ec7f7dd4d8be9f53ba7b68d39cead9120003501cb013101001b01cb012592010607012005011d031509020a03010201100542b48588ed950a8326af09861691acadcf870da48181e2d10684ddc6cfdf04b6d5d5f69b0281c9eceff5019ac5f4c39350f9f9fecd24e5fda2a31689feae9507adffba8706f9cfabc306e097a4ff02a8c58ec102a087e1d501b1f6a2a750eff8a93ba7b68d1afad2e31096b1d5089dbda703ecf9c5029fa7ff62cbc15fe2d51e93831dcaeb128bb5089cbb0683e702dee901d2bf698d328f1cd5220a8301b2001a03f101c9010400001504051101021802240a151b0c0402020203120000000203100544010315410501011b3f2101102c0008210104020401010201010219310e180a14021901011414000c03eb011201ec0109c3fc95ad8906000c01e6010396d4878f8306000701e001f3ff9defb505000601da016ef481f8bb05000501d50133e0e7a79305001901d001050782010a01cb01050782010501c60101add2c2990500050782013d01bc012b0a8903001a03db01c10112a30242dbe595bbbf0a8926b50986169eccb1e9950dabfad18bf30688ac8dcb9d04b9a8f0aed10282e484c3df019ba2b5f5b951aab4cfe724fc80d2e9169799febf07b2b3aa9506fde3eec906e49ccafd02a9f6cfc302a1b498ff01b2e0e2f551a0acfb3bcaf6a71b8ae4a910a088ff08a2b3f503efa0cf02a0d3fd6386c3609bff1ea5891dcaeb12969f08a1b10687b502e0bb01d3bd6c9932ad1cd5220a8901a2001a03db01a0010300001e17011303020209030a1818160208040c011218000516010608020402022f1504080a1e180d0b01101100051401020101033a23030e0716040117020e0f001006d4011201d80109c5eebac38b06000c01d2010397a4e8ebd906000701cc01f4afd8c0cf05000601c6016f8a85a98105000501c10133eb8b828905006501bc012701001b01bc0124a701129d0242e98599d5cd0a8b26b7098616a381ddf1ef0daecdebc4a90689c6a59f8704ba99f996e3028397b78aad019bc1a1869b51bac895c52583acb8ab169bcdeecd07b3efa4ef06ff95afcb06e5c982a702aab1e59902a1edd68d01b384a38f51b0bec13bd6e1851b9094eb10a3a68d08a4868f03f082fd02a18da7639a9960af8d1eab8b1dcaeb1299ed08a3830688cf02e18101d3e76c9932b71cd5220a8b01a3001901fc0112930103000001070081000b001201fd0109cbc5aa859106000c01f7010399978e81db06000701f101f5c188b49d05000601eb016fcc8fbad305000501e6013489f692eb05001901e10106d0828d8705000a01dc01029ad684ad05000501d70101aedcbba101a9cd9c9b0180bcebe77ce6cef37992cb8151e0f3934fb5d58f1f003901bc012f01001b01bc0123db0111ef024390e5a6a3f70a9126bd098616b0a1e28bfd0db6c7baedcb068d94ec9ac504bced93cf990284b1cede97019c9de2b8c151eb82e6df2599afe8f116a8e9bef707b8a394fd0783a9f2d106e9cea8a502abe3a69b02a39a8db701b3eee3dd51e0f3933bfaa19f1ba0a6b110acfdb708a8fcdd03f2aa8702a2b9a563d59b60e8b71ebd911dcaeb12a4d708a7f9068c9d02e2d301d4e56c9932d51cd5220a9109eb09c70983038101e701a5694d372321150f0b070503011311ed010301c000170101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1259,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0x119102000506018d0201000011810700050601f10100050601e90100052101e1020f0d230d1417020101011c040f010316100510df1600052901cb0100050601c90100052301b5020f08161e010c050614020101012f0a030409120510b30203000010b31e000506019b01000506019501000506018b0100050601850201000010810700050601ff0100052401fb020408080411020419150317010b0c190301050707010116050200000ff3020100000fed020c08080301041103111a1d151a01040c0106010114050feb02034000430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1259,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block33 (.nil))
      36 281 0x12fb0200053901ed0210013a081a0201150413050a0e010e0512eb1400051a01e102020401041a15020b08020401901c150e0512df1500052101d50100052101cb021005070a0e11071814042d02010b0a04100512c91600051d01ab0100051d01a1020c3e0b170229020407030f010c05129d02030000129918000506010501910112830200054c01f1020d0c18220c020a0805191304010405070504120511ef1800054a01df020414160502110403581b04191a170e0511dd02051301040e02190e3c1b070b04010e0504000011d32a00050601bb0100053301a7020404091e012b013f23030a0511a502030000119f021405063005140a0d0117140e070503011005020000119902010000119702013600470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1259,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block34 (.nil))
      35 317 0x15c50212080402112a0d130302161706131100053801c10100051701b9021e320e04130401131d0909070c0515b51200052101a70201000015a10208140b083515010e0b011a09010a02011005159f1c00051d019702190106141309141103040c24030d0205010112051593020300001585020505030102141b0c018612270106090e0515810203000014ff0264110303010c0c0b0d020502030b0101100502000014ef5000050601d50100053801a3020e0c3101141005041b0b070501100801100514a1022e06141823090301041415030901080401021205149f02050000149333000506018b0201000014850700050601cf0100050601c70100050601c10201000013ad021205092c042931020d030a030c0513a902030000139302040c070940151b100107030608080e05020000138f02013600430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1259,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block35 (.nil))
      36 260 0x19a302480e0411011a13030b050202040101011005199d1700051901f3021107170118240504071418090c040e051813000501cd0118e90200050601d70100050601cf010005060105760118a30200050601f10100050601c10201000017a10202043d061321010507010105011500071601f50212071719120d11160506070206010e0502000016e1020b2508050d0b16011912060216010e0516dd2a00051901d3020c0a020c131d0b170230100107010e0516d10203000016bd1a00050601a3020100001695020804130714032a020401390205060102100516910203000015fb0201000015ef02040105011701a20203261c08010c0515ed02033c00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1259,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block36 (.nil))
      36 3296 0x22f102000a9b26c7098602e6949985efdd01d6f2c29d8feb47d0ebb4aff943d385bba6bd16c6acbeb7bf15f3e8a8dcab0dc3e7bf87d936000701d501c1a2bfd7f30286b2cbbf9d019db7fa8cab52bbe4c3b525be8ae4bb16beecefbd07bfcefabf07a496dbab02ae8b92c902a5b9befd01b5a0a4df39000501d501b5b6f51bbb98fb10bd8efd08b197df03f695ed02a4d7f764b7c961c7fd1edb9b1dcaeb12b6dd08b09306929f02e5b101d6b76c9933871dc1260a9b3b001901d50122f002000501d501eb02000aa726d3098602e9b98dcfc9b101d8ef889692b748a582dcdbbd44a2c5d4c39116e0ecc6ebdb168dc7b280f70dd3daddda34000816f301c6c8f4c8df0288e6fae6f1019ef0fcf0f7539cd9e5e925ea91c5c716d9a4909107c8b6dadb07acde9bf702b0ee94cd02a892add101b6f5a538000516f3013cfcb7a91bdbbc8710d0bdd108bb84fb03fae48102a7aff365adcd62bad11effa71dcaeb12ccb10ca8c30699bb02e8d501d8b36c9933c31dc1260aa73c001a01d501ea01000501d501d502000aa926d5098602e9ffa186c2ff01d99993eaa89948b386ce8db344afe5d8dd9f16e5a1f2f4b51691ecc8f1d90dd6adf892d335000701d501c7b9fdb0f102899aadadbf019f8fe881d953acedabc725f1bdab8916ddd8809f07c9f2d5b507ae94e6d902b1a9aaa302a8cbeadf01b798e69539000501d50188a2871be0ecc910d3dadf08bcd79503fbc6af02a7e99d65c1a362cddf1f85a91dcaeb12cfff0ca8c3069ad502e99b01d8dd6c9933cd1dc1260aa93b001a01d501d401020000219702000aaf26db098602ebd1dbabafe901da97b6e6e9bf48dd92a2a39544d7c5e5abc916f2c1f78ec3169edc8dc3ff0ddea7c7bbf53b000701ce01ca8d97e9a7028ab4c581a9019feca9b3ff53dda7fce12687c0dbcf16eaf3d0c907cea6c5c307b2b8c6ff02b2daeba502a9f8a28901b883a6e3390005039901abe2a11bf0fe8f10ddb28908c1cde303fdedb902a9959b65fca56387891f97af1dcaeb12dae90ca8c3069ea302eaed01d9db6c9933eb1dc1260aaf3b001901ce012196010200001edd02000ad126fd098601dfe2fcfddbc14acbd4a9f3eb46b8e6ace7b717bdcce4a2bd16e7d492c1810e8bae88fb8b35000701cb01d98fadd3d902919ea0b1d701a3f8c6d18155eff49e9f2784a999b117b5e5c2b707e7a1ebbd07cad8be8102bac8dbdb02b1c9b0f701bcdeea9d7992cb813ef4f8df1cccb6f11194a0f708ddc39d048af5c702b0e3e568cadb65cbf71ffdd11dcaeb13989708dcb905f5af02f4936d000601cb01951dc1250ad106001a01cb01dc010005088c010ad72783098601e0e19ffa9ce74af5dffe89cd46e0c6b9b5e117caece8bccb16f4c3d793a70e93a7d8a4ad2b000701cb01dbe2c88c8f0292b8b885c101a4d58883a756a0aeefb9279aacc9f717c38192e107ebd5dbcb07cefc9ea702bbfa9cdd02b2f5e8a101bdc9aaeb7992cb813db194ed1cdcc8b710deeeb549000501cb018d9cd103000501cb0185dd60af85208fd71dcaeb13a38108e1af05f5af02f5e517000601cb01b31dc1250ad706001901cb011eab0200050892010add2789098601e1dfc2f6de8d4b9febd29faf4788a6c6848b17d88cecd6d91781b39be5cd0e9ba1a7cdcf2b000701ce01deb5e2c4c50293d2cfd9ab01a5b1c9b5cd5493dff0cf27b0affabd16f9dffbe707f089cbd907d39ffecd02bdabdddf02b4a29fcb01beb3ebb956c68df738c4b4891cecd9fd45000901ce018fc3db0299f88769c0df60e59720a1dd1dcaeb13adeb08e6a505f5af02f7b71f000601ce01d11dc1250add06001a01ce01fb010100001dbf02000ae52791098601e387f1c7b5954bd7fb97e78747bda6d6ecc317e9e29cf9c11792c7f7a8d50ea5ee91afa734000701d401e1fa85e58d0295a099f3e301a6acf5f8d55791b7d7cb27cddf90c517e1eca3c307f5f9b6c107d8faa9d502bf98b4b702b688948301bfc1eca139000901d401829c8503000901d40192cd930299f8876a8fb761adaf20b9e51dcaeb13bca308eced05f5af02f9cf1f000501d40135f91dc1250ae507001901d4011d01000501d4011cbf02000af727a3098601e682dabcf9874cd69e94a8ad48b4c6fcd7c146abc3cfded51891c2a9c7eb17b996c59fc70ebddaffab8d35000701d401e9f3d58eaf0298eee0efa101a8c2ba8fc758a2e7cb99288fe9a2971889bf94c108839586eb07e5e5cac702c3acf7bd02ba8dba8101c281ae8b39000901d401b2d0d703000901d40199c2b10299f8876bc0bd62cfe520eff71dcaeb13dce108fbcf05f5af02fec51f000501d40136d31dc1260af707001901d4011cbe010200001bfd02000b8127ad098601e7d594e1e5f14d9cb1cba1fb48f6e791da8746ebf1a6fa9318a7cd85f3ad17ced0b7d3b10ecafb83c59b3b000701d101eea9819789029aefddd0a701a9dcd1e3b158f3c9a7ef28b4c49de1189fc2c587088ac0ecad07ecf6c0b102c5d4e3eb02bcacebc701c3b2ef8d75d7989538c4b4891dcdc3a10fb5c8b10889e2ef049dae970299f8876ca2eb63aa83218e811dcaeb13eee70983e905f5af0381a36d000601d101851dc1260b8106001a01d101fc01000609ef018f27bb098601e9fbe6aefe9f4dfecce4ffb549d3c7af90e947c5fe87ba9d18c6c2bab0a317ecd4d7e8df0eddc1bcd09530000701d101f4c0bef087029dd7bfbec901abb4bfd8df59e4d2908116000601d101beadd5e90894e4c7a307f6f4cbdf02c8f2fbc502bfbf97a901c5abb0c31d000501d101e3e5c11df396ef11f8a7a909b2e9f70f000501d101bed4fb6dacc56a9ca921b88f1dcaeb14888912000701d101858d02000601d101cb1dc1260b8f06001a01d101a501000601d1019327bf098601eacffdd7a9e34e9ad4c7e3a149ee87b7c58547dfdd90dee918cfad92c1d717f59f85caa30ee2e7f1c18130000701d101f6a2d0c0ab029ebea4cbe501abf295faa35a84f99bbd16000601d101c795b6850897dcbcd707f9e1e1a302c9e9a6f102c0b291c501c5f2b0f77992cb8141fbbafd1dfdf7f311fee1c509b69adb31000501d101bfc7cf6dd3f16ac2c521c4931dcaeb148fa512000801d1019901000601d101df1dc1260b9306001a01d1018d01010000000b9527c1098601eafa89abbfc54ea8d8b9959749fba7bbdf9347ecccd5b18f18d3e2becab117f9c49cbb850ee5bb8bf9b737000701d401f793d9a8bd029ef1d792b301ac91818b855a958ce19b16000601d401cbc9a693089998b7b107fb98ac8502caa4bcc702c0ebced301c695f1911d000501d40187a5db1e83a8b51281fed309b7f38d0f000601d40180f96de7c76ad5d321ca951dcaeb1492f311000701d40186df02000601d401e91dc1260b9506001901d4011b81010100001aeb02000b9927c5098601ebcea0d3eb894ec4e09bf9834a95e7c493af4886abded5db18dccd96dbe518828eca9cc90eeae1c0eaa33b000701d401f8f5eaf8e1029fd8bc9fcf01acced7acc95ab5b3ecd716000601d401d4b186af089c90ace507fe85c1c902cb9ae7f302c1dec8ef01c6dcf1c51d000501d4019efb971e8e89b91288b8ef09bba3f10f000501d401c0f3cd6e8ef36afbef21d6991dcaeb149a8f12000701d40187eb02000501d40137fd1dc1260b9907001a01d401ea01000501d401c902000b9f27cb098601ecccc3d0acaf4eeeebf08ee54abdc7d0e1d948acfaaccccd18e9ed9af5f3188efe8eeeef0ef2db9093c534000701d401fbc985b19702a0f2d3f3b901adab98deef5ae5eebdf116000601d401e1ccd6d908a0c49cf30882a9a1ef02cccca8f502c38b809901c7c7b2931d000501d401c2bbb11e9e9aff1292909909c0ad870f000501d401c29fcb6ec9f56bb59921e89f1dcaeb14a4f912000701d40189bd02000601d4019b1dc1260b9f06001a01d401c8010200001a9d02000ba727d3098601edf4f2a183b74fa6fbb5d6bd4af2c7e1ca9148e0b8bf95e518fbc2cb98db18a092eab1f70efda7f9f59d3a000601d10104ff8da8d1df02a2c09e8df101aea6c5a1f75ba6bcd4e917000601d101f39c979108a6b487db088883ccf702ceb8ffcd02c4f0f4d101c8d5b2fb7992cb8142f1e6a91eb3dd87129f84d109c78ecf31000601d10184f36f98cd6c81d12280a71dcaeb14b3b111000701d1018bd502000601d101c31dc1260ba706001a01d1019c01020000000bab27d7098601eec989c9aefb4fc38398baa94b8d87e9fead48fa97c8bab11984ada3aa8f18a8dd9893bb0f82ceaee6890985c0cad6c70580efbaa28302a3a7839b8d01aee49bc3bb5bc6e3e0a5318dcceedd18fc83f7ad08a9abfd8f088af0e2bb02cfafaaf902c5e3eeed01c99cb3af7992cb814389bbe51ebebe8b12a5beed09cabfb304ff85d702c4f7c76fbff96ca7ed228cab1dcaeb14bacd0ca8c305f5af038ce101cec76c9938d71dc1260bab09eb09c70983038101e701a5694d372321150f0b07050301131a870101000019fd02120d1918180b0a030d0b141408010e0519fb020d1810091c0d0717011c050904010101100519f70205000019dd0201028800450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1933,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1964 0x10e302000f8d2baf09860982fbfd9cb306cefd86bfbf0380fed4b49101e6ff9985d778ffca898936ffe7bea720fff1a5b10afffb8cbb0ab1d6dec73b000601ac01bb9cf4ed04000601ac01bdfa8dc158d2cac908000d01ac0187c0fb03000901ac0193aded5d9de72db68d1dace113bbe1098ae912001101ac018d01001a01ac01e20100060ddf019d2bbf0986098cc3d4b4a306d5feb5aeef038496c6e6e101e8f3f7a48779ffe386d937ba8a8ed721a2ecbc810b8bcee9ab0abcd7c2f736000601af01bef2c0fd04000701af01c3ae9159b0c09907000d01af019085eb03000a01af01c9fd5d9de72de69d1dace113d0b10994b911001101af019d01001a01af01cf010005038301cd02000f9f2bc10986098ddccfa7a106d6eecb9ce50384c9c58d8b01e992c387ed7a8fe696b337c1aeb8dd21a79beeeb0b8d89a4f90abe87cfbd3a000601d401bfad9abf04000601d401bfdcc29b59bc9ef308000d01d401918eb903000901d40194ddbf5d9de72dec9f1dace113d2fb0995d312000a01d401ab30e51da3200f9f08001a01d401cc01020000020203260a0612130301011502181003050212000000720103082a1302031205013018010e2a000b02fb01b52bd7098606e0c0bbd5f70388fab2b2d901ebe384d1cf7bc088c3913891be879f21d7a59df90b9d8cb4d30acd98d9bf30000601a901c4b2f39504000601a901c1f19f895abdb0d108000d01a9019ced9303000a01a901b4955d9de72eaeb51dace113efa909a2f111000901a9016bf302000601a901b501001a01a901b301000505c701ad02000fbb2bdd098606e390fd9fd9038a93ada5d701ecbee7fd817bf091f29f38a7ab85b121e4b3b6b70ba1bbe7bd0ad1a8ff9134000601d201c5e2ffdb04000601d201c2bcdba75ae0ccdf08000d01d201a086fd03000901d20196eedb5d9de72ec0bb1dace113f78709a6bf12000a01d2019d01000601d201bb01001a01d201ac01020000120c051008252301080d1e160c0000001c030b300a07011304011305170105070c011228000b0abd01c32be5098606e6d1d4d7b1038bdfa6beff01edb9978c997cb09eb18738c4bcadc921f5f181df0ba7a5d5f50ad6e9b1a930000601a601c7cde5e304000701a601a1abcf5b8fc7c707000d01a601a4a9b503000a01a601bce35d9de72ed8c31dace11481af09aba711000a01a601d501000601a601c301001a01a601a301000601a601c92beb098606e9a296a193038cf8a1b1fd01ee94fab7cb7ce0a7e09538daa9abdb2282ff9a9d0babd588df0adaf9d6fb30000601a601c8fdf2a904000601a601c3ece7ed5bb2e3d508000d01a601a7c39f03000901a60197f7a95d9de72eeac91dace114898d09aef512000901a6016cff02000601a601c901001a01a6019d01000606a901cd2bef098606eb82c1fcff038dde9dfed101eed291ff977d80adffc938e8f1ffe7228bddfff10baec9fffb0addd9f08730000601a301c9f3a5ad04000701a3019f90815bcaa18907000d01a301a9d4bb03000a01a3019ead5d9de72ef6cd1dace1148ea109b1a911000a01a3019b30e51da31f0fcd08001a01a3019901010000109702000fcf2bf10986038e919ca4fb01eef0dde2fd7d90b18fa338f096a9ed22908db2db0bb084bbc90adf89fccd34000601a301caadfeef04000701a301b8a48b5bd5ffe307000d01a301aadd8903000a01a301b1ef5d9de72efccf1dace11490eb09b2c311000a01a301a901000601a301cf01001a01a3019601000501a3019302000fd32bf50986038ef798f1cf01efadf5aac97db0b7aed738fedefdf92298ec98af0bb2f9b2e50ae1ea95d92e000601a301cba3b1f304000601a301c4eacc9f5bedbd9708000d01a301aceea503000901a30198d8f35d9de72f88d31dace11495ff09b4f712000a01a301c501000601a301d301001a01a3019201020000108b02000fdb2bfd09860390c3928af701f0a8a4b9e17df0c3edbf399bf0a69122aaa9e3d70bb8e3a19d0ae7aac7f1340006019a01cd8e97fb040006019a01c5cf9cc75c9cb7ff08000d019a01b190dd03000a019a01a6fb5d9de72fa0db1dace114a0a709b9df110009019a016dfd30e51da31e0fdb09001a019a018a01020000000fe12c83098601f18487e5937ea0cd9ccd39b1dda4a322b7b7fc950bbd92d4870aebbaedc32b0006019401cebea4c1040006019401c69ad8e55cbfd48d08000d019401b4aac703000901940199e1c15d9de72fb2e11dace114a88509bdad12000a019401a730e51da31d0fe1080019019401108302000502d7010feb2c8d09867ef0dceb8f39d692f6c122cda4faa70bc4b6fe8d0af2abaca11f000601c301d0e3e48b04000701c30198bd975cfaadcf07000d01c301b9d5cd03000a01c301c38b5d9de72fd0eb1dace114b4f709c3af11000a01c301ed30e51da31c0feb08001a01c301f90101000011010d14391707090801170d03080101100000000201020102021817010612481d1201050c011e060c071630000a0196010fed2c8f098639ddb7a0c722d1d4ad910bc5f1b9db0af3dbb8e706c9a3f8b503d19ebdcd0298b6d2e701c7b1d1a15d868ca9388af6fb19bf93950fa5f1f308bade9b03d295830297d9b5019ad6cd5d9de72fd6ed1dace114b7c109c4c905efad02d5c301ccf56efb30e51da31b0fed09e109c70983038101e701a5694d372321150f0b07050301130ff70101018c00310101000100
      (by decide) ⟨966, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1813,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block38 (.nil))
      28 2099 0x11fd02000e9f2ac1098612dcaafce5af08c19f95e8a1069ee3d4a1e502eb8ab1f88b01d9ecd194ed728e9ea9b333ef99b5dd1f8fc2b9eb0aafebbdf909e681acbd41000601b501a280b9bf04000701b50192bd9b72808fd707000901b501a4cbb103000d01b5018afcbf5d9de72aeb9f1dace112adfb0bd7b712000701b501d5d102000801b5019f01001a01b501fc01000504b001f102000ea72ac9098612e6ed838cb708c68381b49906a2a4abd9bd02ecd6ab91b301dae780a48572ceaae89b348caaddf51fa18085930ab5d5acb109ebc1ded540000601b201a3eb9fc704000601b201b3f78dc3708f88b908000901b201addea903000d01b2018bcac75d9de72b83a71dace112b8a30bddff12000701b201d6c902000801b201a701001a01b201f001000605e501b72ad9098612fbf18fdac708cfcad8cc8906a9a5dac8ed02efee9dc48301dcdbdec2b573cec3e5eb34c6cdaea51fc3fb9be30ac1a989a109f6c2c3853c000601c901a7c0ebd704000601c901b5c0ae93718cbca908000901c901c0849903000d01c9018ce6d75d9de72bb3b71dace112ccf30beb11000802fe01d8b902000801c901b701001a01c901d7010100001127240f0e191809080401030c12000708ea0111c302000ec52ae70986138ea4dadef508d7f9b4f0fb06afb6f3caa702f2d391d0a901deb1f0fcff74bed9d3e134f9cbd4cf1fe2c6ffc90acbc2aac30a80939aef41000601b501aadbdea504000601b501b6f0bad971fa99db08000901b501a3df8d03000d01b5018defa55d9de72bddc51dace112def90bf6cd12000801b5018b01000801b501c501001a01b501c201000501b501bb02000ecb2aed09861396969fbc9b08dbc4a5c9f506b287b5948902f3ec8cc3a701df8dd4a8b174eee382ef358fb8d2e11fefd598870acff1ddad0a84a3c0c140000601b501ac8beaeb04000701b501bbf6f772a99d9507000901b501aabb8303000e01b501a9eb5d9de72befcb1dace112e6d708e38f11000701b501dae502000801b501cb01001a01b501ba0102000011b502000ecf2af10986139bb7a2cfdf08ddf69baff106b3e7e0eff502f4d2898ffb01dfcaebeffd758ee9a2a3359e81a6ed1ff8b3fddb0ad2e6d4c90a8783d9cd46000701b201819def03000601b201b7ee9f8b55e6d2e308000901b201aef8a703000e01b201d0ef5d9de72bfbcf1dace112ebeb08e5c311001101b201cf01001a01b201b401000602eb01d12af30986139e87e499c108df8f96a2ef06b4d7f6ddeb02f58587b6a501dfe9b7d3e3759eecb1fd35a5a5d0f31ffce3b0c50ad4a190970a88b3e6933c000601b901adbbf7b104000701b90187b39555f2b1bd07000901b901b196f903000d01b9018ee4b15d9de72c81d11dace112eeb508e6dd12001101b901d101001a01b901b101000505ff0107008111ad02000ed52af7098613a3a8e7ad8508e1c18c88eb06b6b8a2b9d702f5eb8482f901e0a6cf9baf75bef2d1b135b3eea4ff2085c296990ad79687b30a8b93ff9f44000701b201b1aab503000701b201b9dba95689eef107000901b201b5d49d03000e01b2018bb55d9de72c8dd51dace112f3c908e99111001101b201d501001a01b201ac01020000000ed72af9098613a5f9a8f6e708e2da86fbe906b7a8b8a7cd02f69e82a9a301e0c59aff9575cef5e18b35bb92cf852089f1c9830ad8d0c3810a8cc48be543000601e201aeec83f704000601e201b8d2efb35695cdcb08000901e201b7f2ef03000d01e2018f9ef75d9de72c93d71dace112f69308eaab12001101e201d701001a01e201a901010000060c06180f0314080101220e0206040d100000000b0302021903151106313f06031818051301122c000b038e01e12b83098613b38bf0e7d108e8d6edbadf06bbd9a5cd9b02f89cf9e8f501e1de95f293769f85afcd35dfc8a1a3209fdec7950adff4ed870a93b4cac33c000601b201b191c3c104000601b201b9d0d3e556d0a78d08000801b20110c38c8904000e01b20180c15d9de72cb1e11dace113838508f0ad11001101b201e101001a01b2019b010006038e01ed2b8f098613c2eefaa29d08efecceecd306c0faa8e0df02faceefcef101e395dcc8f776ff988de9368ba29dc720b9faf8910ae8d3d2db0a9bd595e73c000601dc01b3f1dccd04000601dc01bae7cca15796dfa908001901dc0190f5cd5d9de72cd5ed1dace11392c108f7c912001101dc01ed01001a01dc018b010100000103020130170105050d013210070e0000001304300720010403012e0f020a010e26000a0497010ef32b95098613cae0beffc308f3b7bfc5cd06c3caeaaac102fbe7eac1ef01e3f1bff4a977afa1bcf736a18f9bd920c78990cf0aed8385c50a9fe5bbb93d000601b201b5a1e99304000701b201b388bf57b9fbb707001a01b201b0935d9de72ce7f31dace1139a9f08fb9711001101b201f301001901b201118302000501b2010ef92b9b098613d2d283dce908f782b09ec706c69babf4a302fd80e5b4ed01e4cda39fdb77dfaaec8536b6fc99eb20d497a98d0af1b2b8af0aa3f5e18b3d000601ac01b6d1f5d904000601ac01bbfec4dd57dd97c508000d01ac0181c7ed03000901ac0191ead95d9de72cf9f91dace113a1fd08fee512000f01ac01210ef903001a01ac01fb01000501ac010f8b2bad09860981e382a9b506ce8cf0d1c90380cbd68de701e6e0cda1f178efc6f9af36f8c394a120fbc1f2c70afec0d0ed0ab0a6d28106c9a3f8b503bae29bab0298b6d2e701bde0f9b758c6ebef388af6fb19bf93950fa5f1f30886b8ad03d295830297d9b501939aab5d9de72db08b1dace113b9970989cf05efad02d5c301ccf56bab30e51da3200f8b09e109c70983038101e701a5694d372321150f0b070503011310e5010101a900350101000100
      (by decide) ⟨906, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block39 (.nil))
      28 2295 0x13d102000dad29cf09861da091cfc99b11c6bde2f8dd07fd90b8ce9305ece9f6a89f02d4b092efb101cc9cf1dcb76afcecaaa930d082d9871d96b4e8d109dce6f89b0997cbe1a708ff8fadf10387eecb8d02ffdab9fb01a8a0e4f16aefced5388af6fb63000501bb01a5f102000e10ea0182a48d5d9de72894ad09000601bb010af9f503001101bb01ad01001a01bb01d001000501bb01b702000db929db09861dbab6dfaaef11d6a0ecb3a90884a69a808705f28af9bbe302d6e288d5ad01cdd4b8b39b6bdcff88c530fbdcd5ab1db0d199cd09e5c5ddef099fecaccb098799f9ed038acee4990382b3a8cf01a98fbd9d6bcfd5c138afe9df62000501bb01aff9f703000e01bb0199995d9de728b8b908000701bb0183e102001101bb01b901001a01bb01b60102000013b302000dbb29dd09861dbee7ccd0bd11d8f1adfd8b0885bf94f38505f2fb8fa9d902d79586fbd701cdf38497816bed82989f318380ffb11db580ccb709e78099bd09a19cb9910988c6b197038b89bddb0382ece5dd01a9a8d1a76bdfd6d338b89b8d68000501b801b29ed503000d01b80183acdb5d9de728bebb09000701b80185b302001101b801bb01001a01b801b2010006099f01c529e709861dd4dbef8cc311e683f5edf5088bbbfbb1fb05f7abfccfa702d993febba901cf8bff89ff6cbd91e6e131a7b6d1cf1dcaedcac909eea4c3c309a88cf7ef098fa4c5e9038daefda503858c97a301aaa6b5d96cafdcad38e291f35e000501bc01bdd6ab03000e01bc018ea55d9de728dcc508000701bc018dcd02001101bc01c501001a01bc019d0101000001070081000dcd29ef09861de69fa4a2fb11f0c5fc94fd08909fe6fdf305faecd486ff02dadff7d4d101d086ae99976cfd9ea5c931c4c7f9e71ddcab95f109f48eb1fb09adcdaa870994d6a391038f99e3ad0386f28bdb01ab8b86816cefe0f53983d7ab69000501bb01c6e9a303000d01bb0184dcad5d9de728f4cd09000701bb01949502001101bb01cd01001a01bb018d01010000138302000dd329f509861df3b1ec93e511f8b7c0f2a30893ead7d6ed05fdbd95d0e102dbf8f2c7cf01d0e291c4c96dada7d4d731dab4f7f91de9b9aeaf09f8bde4e509b1ddcfd90998dbc98f0390c9eff303889ec38501abd6c29f6d9fe4ab399cebb568000501d101cdd7bd03000e01d10196f35d9de72986d31dace111ce870b998b1100070b8001ccf502000801d101d301001901d101138201020000091c0c20130202010b0c25070513000901e50112f702000dd929fb09861e80c4b484cf1280a985cfc90897b5c8afe706808dd79ac302dd91edbacd01d1bdf4effb6dddb183e531f0a1f68b1df6c7c6ed09fced97cf09b5edf5ab099ce0ef8d0391f9fcb90389cafaaf01aca1febd6dcfe7e139b5ffbf63000501e401d4c5d703000d01e40185d1b95d9de72998d91dace111d3dd0b9e8105f19f02d5c301cdb71b000801e401d901001a01e401f601020000070c1905100602040e19052e04120401100000000e25120318141b10090e0304030127000c069001df2a8109861e8dd6fbf5b912889acaacef089b80b988e10682de98e4a502deaae8adcb01d299d89bad6e8dbab2f332868ef49d1e83d5dfab0a819ccab909b9fe9afd09a0e6958b0393aa88ff038af7b1d901acedbadb6dffeb9739cf93c95e000501bb01dbb3f103000d01bb01868bff5d9de729aadf1dace111dbbb0ba2f705f3e902d5c301ce911b000801bb01df01001a01bb01eb01000502f301cb02000df12a9309861eb58ed3c7f7129fef98c4e108a5e18b93cf068acfddc1cb02e1f5d986c501d4ad829dc36f9dd6c09d32c7d5eed31eab80a8e50a8eaae2f709c6af8bf309acf687850397baaed1038efcd7d701aecfefb56f8ff5b938ffc3b162000501b801effebf03000e01b801bbd15d9de729e0f11dace111f2d50bb1d905fbc714000501b8019f01000801b801f101001a01b801ca01000507cb010df72a9909861ec2a19bb8e112a7e0dda28708a9abfbecc9068da09f8bad02e38ed3f9c301d588e5c8f56fcddfefab32ddc2ece51eb88ec1a30a92da95e109cabfb1c509b0fbad830398eabb970390a98f8101af9babd36fbff8ef399894b75f000501bb01f6ecd903000d01bb0187f6975d9de729f2f71dace111fab30bb6cf05fe9102d5c301d0f91b000801bb01f701001a01bb01bf010005039d01b902000dfb2a9d09861ecb82f683fd12ad81e0b5cb08abddf1d2c5068f80cae79902e3f4d0c69701d5c5fd90c16fede68edf32ec8bc0f11ec0eda6f70a95cf8cfd09cd9fcad109b3d49bd70399dfee9b03919c899d01afcdd3e76fdffb9339a8cabb62000501e201fbb69503000e01e2019d9b5d9de729fefb1dace111ffc70bb9f305ffed14000501e201b501000801e201fb01001a01e201b8010200000501040414181826220a020a01020e00000006030c06260106030f014d030c0d0e26000a04b5010dfd2a9f09861ecfb3e3a9cb12afd2a1ffad08acf6ecc5c3068ff0e0d58f02e4a7ceecc101d5e4c8f4a76ffde99eb932f3afeaf71ec59cd9e10a9789c8cb09cecfd79709b580d381039a9ac7dd0391d5c6ab01afe6e7f16feffca539b0e5bd19bf93950ffddaf367000d01bb0188b0dd5d9de72a84fd1dace11282910bbbc50680db02d5c301d1d31b000701bb010dfd02001a01bb01b50101000012a102000e892aab09861ee9d8f38b9f12bfb5abb9f908b48ccdf7b7069591e3e8d302e6d9c4d2bd01d79c8fcb8b70ddfbfcd5339f89e79b1edfb98add0a9fe8ae9f09d6f0a2bb09bd8b9efd039cfae0e90394aeb4ff01b0fde0ad70d0839139e287c968000501bb018bb7a703000d01bb0189a5e95d9de72aa9891dace11291cd0bc5b112000701bb01d38702000801bb018901001a01bb01a001020000129102000e932ab509861effcd95c7a512ccc7f3aae308ba89b4b6ad0699c2d18ea102e8d8bc928f01d8b58abe8971ae8bcb9733c3bfb9b91ef5a688ef0aa78cd8a509dde0e19909c3e9b3cf039fa0a0b30396cde6c501b1fbc4df71a088eb3a8b8ed319bf93951096eefd0881c7ed03d295830297d9b5018a87b35d9de72ac7931dace1129ebf0bcdcb05efad02d5c301d49d6bab30e51da3220e9309e109c70983038101e701a5694d372321150f0b07050301131290010201be00350101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block40 (.nil))
      20 1655 0x26030619050b080414170118120603130211000508c2010b0601031008170105130f09121d0d0d100008180102040201181c145e060d0502100206311011000b03ad01d528f709861bdfac86d2b310d2e79dcb850bf280cbfedf07c8c6998aeb05c6a2b4c3d702c2ecddd8f901c1daebb5af65bbe2f7b12e8fc49eff1bd68fac99099cdab9b308db87b99f08c3ecabb902f3d7e8b502ebf9b99301df81bed35c000901d801edf6d503000901d801e9ef890297d9b57bc9b572a2ff268bd51dace116edb316000701d801a1f502000b01d801d501001a01d801a901010000080218170f0307140102012f030a0b021016000701d601159902000cdb28fd09861becbecec39d10dad8e2a8ab0bf7d1d8c1b107cc9189e3e505c8f2f68db902c485d8cbf701c2b6cee0e165ebeca6bf2ea5b19d911be39dc4d709a189ec9d08df97def108c7f1d1b702f587f4fb02eda5f0bd01dfeb92fd7897b5e3388af6fb1ffd82db6d000801d50104ec93e704000501d50183fb72d991269ddb1dace116f89d0e000701d201a3bb02000901d201230cdb03001901d201159801020000601602180f060201130510080f0a0e15000b01dc01e5298709861c82b2f0ffa310e7ebaa99950c8183c2db8f07d28df0a2db05cda3e3b38702c684d08bc901c3cfc9d3df66bbfbf5812ec9e6efaf1bf98ac2e909a8ae96a308e6889dcf08cecfe68902f7adb4c502efc5a28357000501d60166afa5cd04001801d6017ce5c5569bd526bbe5178aa30ca8c305efad03a68515000b01d901e501001a01d901fd010100001d243b080e081d080d010a0000000d03120204173427150a0a1e000a0ac8010cf9299b09861cae9bb5f7af118290b9fae907de87bda0c705d685bdfea302ca82bf8aed01c681bfb9db67dc9b92852f92d293eb1ca4e4bf8d09b6f6eaaf08f3e99b8b08dc8c8fad02fbf8b3d902f484858f52000601ba01cfb18103001901ba01a8d95d9de726f7f908000701ba01cfa102001101ba01f901001a01ba01c90101000014bb02000cff29a109861cbbadfde899118a81fed88f07e1d2adf9c105d8d5ffc88502cb9bb9fdeb01c6dda2e58d688ca4c1932fa8bf91fd1cb1f2d7cb09bba69d9908f7f9c0dd08e091b5ab02fda8c09f02f5b0bcb95b000501d40167ffb4b704001801d4017ee39f5d9de72789ff09000701d401d49702001001d4010cff02001a01d401ba0102000016031d050d061403110304011804140f09011218000704c30114b102000d8329a509861cc48fd8b3b5118fa381ebd307e484a3dfbd05dab6aba3f102cc81b6cabf01c79abaacd968acaae0c72fb787e6891cbad1bd9f09be9b94b508fad9d9e908e2eaa3ff02fe9df3a302f6a3b6d556000601b7019fb6db03001901b7018aa35d9de727968308000701b701d7bb02001101b7018301001a01b701b001000604c4018529a709861cc8c0c5d9831191f3c3b5b507e59d9ed2bb05dba6c191e702ccb4b4f0e901c7b98690bf68bcadf0a12fbeac908f1cbf80f08909bfd5d08308fc89e6af08e496dba902fed8cce502f6dcf3e351000501bb0168afb7ed04001801bb017f9de55d9de7279c8509000701bc01d98d02001101bc018501001901bc0114ab0101000001070081000d9d29bf09861cfd8ae59cab11b1b9d6aacd07f3c8e1b6a305e5e8c7b8ef02d198a0bce101caa893be8769fcd3acd93095e088d71cf3b9d28109d1939bab098ccafcf708f4abf3a1038498fefd02fc8ed18b5d000501d10169efc5c504001a01d10187fd5d9de727e49d08000701d101ece502001101d1019d01001a01d101f30101000011211818050b02050922061107010e14000702f80113eb02000da129c309861d85ecbfe7c711b6dad9be9107f5fad79c9f05e7c8f394db02d1fe9d89b501cae5ab85d36a9cd9cc8d30a4a8dce31cfc98b7d509d48892c7098fab968308f784e1f503858eb28102fd81cba756000601b8018fc7e903001a01b801af815d9de727f0a108000701b801f08902001101b801a101001a01b801ea01020000000da329c509861d8a9dad8d9511b9ab9b87f307f793d28f9d05e8b98982d102d2b19bafdf01cb83f6e9b96aacdcdbe730abcd86e91d80c7eabf09d5c2ce950990dba2c908f8b1999f0385c98bc302fdbb88b501a8a0e4f16a9fc8fb388af6fb19bf93950fa5f1f30881c7ed03d295830297d9b50181c2c35d9de727f6a31dace111ce870af1db05efad02d5c301ccf56bab30e51da3220da309e109c70983038101e701a5694d372321150f0b070503011313e5010101bb00230101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block41 (.nil))
      23 1979 0x60117020118201011012a0d0c000c01e9019728b909861ad7c1cac4c11081a7acdca70bb7e59ff8e507a3c0b79ea905ab8d8ef48d03e7f78ad2f702b6c092b4e301baa6be9fd561cb8290cb2cadde87c51aced284c308efc681c108b0b4b4a5089a8af8a302e5bc91b702de83d2e101d6bdd7a162000901e901bfd38503000901e901d29e930297d9b576ecb76df3c524d1971dace115fdc109feef05efad0391f71f000b01e9019701001a01e901ed010100001119064007280f07080102010c00000008030930151b11020624020b0c22000b03b7019f28c109861ae984ffdaf9108be9b383af0bbfa6dba6fd07a8a4a2eaa105aecde6abe503eab7c98cff02b88c8bce8b01bba0edaeed628b8ecfb32ccaefafdd1ae08fcfeb08f5afeff908b5f4e6bd089fbcd5cb02e7a6f7bf02dfe9c79901d7cac7d962000901ca01d4ff02000a0baf01d5a4bb03000501ca01babf6ebbdd24e99f1dace1168bf90e000701ca0193ff02000b01ca019f01001a01ca01d10101030006058b0116c502000ca328c509861af1e6daa69510918ab696f30bc387b8fe8907aad698d09d05b0ae9287d103ebd7e8aa8302b8f2889adf01bbde84f6b962ab94eee72cd9b883e91ae8eeb5bf08f8a4e79508b8d4ffc908a295c49f02e89caac302e0dcc1b501d890fff567000901e701dfd5a903000901e701d6e7cf0297d9b577e1c36edfe924f5a31dace116939516000701e701958302000901e701240ca303001a01e701c401020000060212080f09042a022f010311050e0000000a100817170115030639010504010e26000a0cd3010cab28cd09861b83aa8fbccd109bccbcbdfb0bcac8f4aca107afba849c9505b3eee9bfa902babe81b48701bcd8b485d162eba1adcf2cf6c9ac811afaac80e708fe8ed5cd08be95b1e108a7c7a1c702ea8790cb02e2c2b5ed01d99df0ad5d000901c0019da7e703000901c001d9edf703000501c001afcb6fa881258dab1dace116a1cd0e000701c001978b02000b01c001ab01001a01c001a901010000169d02000caf28d109861b8c8bea87e910a0edbfd1bf0bcea9d283ad07b1ebfa829105b5cf959b9502bba3fe80db01bd95cbcd9d638ba7cd832d8592808d1b838ae6bb098183cce908c0f5caed08aaa0909b02eafcc3cf02e3b5b08901d9e4a8c966000901e001a7e1bb03000901e001dbb18b0297d9b578d6cf6fcc8d2599af1dace116a8e916000701e001988f02000b01e001af01001901e001169c010200002002021317060f0812020401181107020f060101141b000c01da01f102000cbd28df09861baae1e78f8b10b3a18ad5ed0bdbbc99f49707ba9ad6a78305bbe0ae9ccf02be88f28d8101beebde87e763fbbdbaf92db890a6b71ba1d6caa1098b9cee8b08cac6a2d708b3d793c102ee97b69d02e6c7dbeb01dbdaedab60000901da01ccaba103000901da01e0dc910297d9b579df9d70cab725c3bd1dace116c28b16000701da019bdd02000b01da01bd01001a01da01f001020000211308181815010101131f040d060e000000170006038601000015e502000cc128e309861bb3c3c1daa710b8c28de9b10bdf9cf7cba307bccccc8cff05bdc0d9f8bb02beeeeed9d501bfa8f5cfb3649bc3daad2dc6d8fac31baab5aff5098e91e5a708cda6bbe308b6b0829502ef8ce9a102e7bad68701dca1a5c763000901c001d6e4f503000901c001e29fa503000501c00186a170eec325cfc11dace116c9a70e000701c0019ce102000b01c001c101001a01c001e40102000015d302000cc728e909861bc0d689cb9110c0b3d2c6d70be4ee848df507c097bce5f905c0919bc29d02c087e9ccd301c084d8fae564cbcd89bb2ddcc5f8d51bb7c3c8b30992c1989108d1b6e1b508bab5a89302f0bcf5e702e8e78db101dd8af9f166000901c401e6bbb303000901c401e4c48303000501c401c0e771a4d525e1c71dace116d4910e000801c401a701000b01c401c701001a01c401d2010200000107008115cd02000cc928eb09861bc586f6f0df10c3849490b90be6deb2f9bb07c1b0b7d8f705c181b1b09302c0bae7f2fd01c0a3a4decb64dbd099952de3eaa2db1bbbf2fb9d0993fbd3df08d2e6edfb08bbe1dfbd02f0f7cfa902e9a0cabf01ddae95ff6a000901d401ebd89d03000901d401e5a5cd03000501d401d4a971b6db25e7c91dace116d7df0e000701d4019ee902000b01d401c901001a01d401cc010200001004100701180a08061832170c12000703820115c102000ccd28ef09861bcde8d1bbfb10c8a597a3fd0beabf90d0c707c3e2adbef305c2e1dd8bff02c1a0e4bfd101c0e0bca69764fbd6b8c92df2b2f6e71bc4d1e0f10996f0cafb08d5c7878708bebace9102f1ed82ad02ea93c4db01ddf4ce9b61000801bd0120f691f104000901bd01e6e8e10297d9b57afbad71dae725f3cd1dace116defb16000701bd019fed02000b01bd01cd01001a01bd01c001020000000cd328f509861bdafb99ace510d096dc81a30bf0909d939907c7ad9e97ed05c5b29ed5e102c2b9dfb2cf01c1bc9fd1c965abdfe7d72e889ff4f91bd1dff9af099b9ffde508d9d7acd908c2bff48f02f39d8ef302ebbffc8501dedea2c57897b5e3388af6fb2185e8af0fa5f1f30881c7ed04e98dbf0297d9b57bb5f37290f92685d31dace116e9e50ca8c305efad03a1b301ccf56bab30e51da3230cd309e109c70983038101e701a5694d372321150f0b070503011315af010101c0002b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block42 (.nil))
      22 2500 0x160f12110204270518250505010d00052801061002151a0126050506200a0e0b0e0008160115042f131d011701040d150604010e0f000c18fb0106029a0119b9e2ebfac90fa2d4f3fcdf0af49889d98d06f8bdeef2f118000602820103d1b2d8c8af06000601fc0102979eb591e906000601f6017ef6c6d9c705000501f1013b9ddcdcff05001901ec010503dc010a01e7010506f4010501e20101c8a8d6bf05000610a9019290908b018f8ae2ad7897b5e35cfed0875b86ed914cbdb9bf4498cbe342e2f295388af6fb30dadad92fd8f68f2887e7a11effc5ad1eacf9db39003101aa01360bcf03001a039f0191010cc9024cada8c3efdb0bcf27f10986058bc6fbfef502a894cfd0fb01b1d99696fd5d8a91dba32aa7c29ded19b1a7dedb08bb8d9fc907fef0f0cd07e9cbb0bb02d4fafaef02cdeebae901ccc9e3a95cfed087388af6fb1effc5ad5c000901f501b6e5ab03000501f501adef68e9ed22f8cf1dace114fbc90e000701f50196cd02000601f5018b1da31f0bcf06001a039f01c8010300002b030212060f091817010e020818020a0b02121800070399011989020004000601dd0119be93d9a0970fa5a5b5c6c10af688b8c4d306f9d6e9e5ef18000601c50103d282e896f106000601bf010297cebec0f706000601b9017f8cb3d7d905000501b4013ba7f5fea105001901af01050398014c01aa012801001b01aa011988010cc7024cbabb8be0c50bd127f30986058cb791eceb02a8c7cdf7a501b1f7e1fae35d9a94eafd2aaee6c7f319b5d791c508bcc7db970880a0fd9307eaf7e7e502d5b5d4b102cea7f7f701ccecffb75d8ed19955000501f30184f0b303000901f301b7c6f503000501f301c1b168fbf322fed11dace114ff970e000701f301979302000601f301951da31f0bd106001a039701c4010400000521150d121b3302040d05010c12000a0eef010601e20119c6f5b3ebb30faac6b8da850af9e9969bdf06fc88dfcbeb058e97bdc8d703d3a387b3f524000601be010298aed19f9306000601b8017fb88dd3fd05000501b3013bbca8c0e505001901ae0105039e010a01a90105039e014201a401290bd503001a03a301f5010cbd024cd4e09bc2990bd527f7098602a9adcac3f901b2b4f9c2af5dba9b8ab12abdaf9bff19beb5f79908bfbcd2b3088381969f07edd0d6b902d6ab87b502cf9af29301cdb3b7d35daed3bd4e000501ff018fc6bf03000901ff01b98a890297d9b571e8b5699fff238ad51dace11586b316000701ff01989f02000601ff01a91da31e0bd506001a03a301ba01030000241404130518170f09011b1302010e140005069a0101070081000018db02000a000601e70119d487fbdc9d0fb2b7fdb7ab0affbaa2deb106ffd3d0a4e50590e7ff92b903d593b69fbb24000601c3010299beedacbd06000601bd017ff9d4ceb305000501b8013bdaf4a4cb05001901b301050697010a01ae01050697010501a90101c9f7cc8b05003d01a4012a0bdb03001a02fb01da010caf024cfc97f394d70bdb27fd098602aac6c5b6f701b390dcede15deaa4b9bf2ad39c9a9119cbc48fd708c3ec859d088791bbf107f1d5fcb702d7db93fb02d0c7a9bd01ce9d8bfd5dded6f34e000501d7019fc7d103000901d701bbaee70297d9b572a2fb69d691239cdb1dace115919d16000701d70199f102000501d7013ac71da31e0bdb07001a02f501ad0104000018a7020009000601d90119eead8bbdf10fc29b86f1f70b8adcbbe3d50786e9b1d6d905968982a5fd03d8f493f6c702acf8bb9cf3029bdfa5c79130000601a9010180fce2c39f06000501a3013c988bec97050065019e012701001b019e0118a6010c97024dcb87a2b9d30be72889098601b4c8a3c4c55ecab797db2afef696b519e5e0c0d308cccaeaf1088fb2879507f9e0c8b302dabbad8702d3a0989101cff0b4d15ebedddf49000502a101bfc9f503000902a101bff8a30297d9b57398876ac2b523c0e71dace115a6f116000702a1019d9502000602a101831da31d0be706001902a1010c93010400001616030812060b1b020231030f04020116000805bc0117f502000bf3289509861a88d29b9fc50fd1fe90acc30b95fed4e8f9078dff9388cd059baa85b9c103dcd4f1cdd302afaab182ef029dffdde1e501b5ffea9ba90181fff0b88b5faac9f5f73cd5a3b3e32baad092d919fffcf1cf08d5a9d0c50897d2d2b90881eb94af06c9a3f8b502dd9bc69302d5f986e50298b6d2e701d1c3dda501cd95b7a301a8a0e4f10195d4f9bf0192c695997897b5e35f9ee4cb5da181ed4cbdb9bf45ebf4b744b1e7e101ae000501d201dfcc9903000901d201c4c1df03000501d2018d936baed923e4f31dace115bcc50e000701d201a0b902000601d201bf1da3320bf306001a01d201f4010bfb02030000000bfb289d09861a9a95d0b5fd0fdcc096d3cb0b9dc09097910792e2fed4c5059eeadcf19903df95b087db02b0f6aa9c97029fc0839e9d01b6fa99aac10182d7a4b0d35fead6b4df2bc7e1baf11a91babcf708db93befd089d9384d108879cf1d702df86ac9b02d7defb9d01d2d0cddd78000801c9011ff4f8b104000901c901c7c8870297d9b574db9b6bf6f123fcfb1dace115cafd16000701c901a2d102000501c9013be71da3260bfb07001a01c901d501010000000c8728a909861ab4bae097d10feca3a08e970ba8e2a99cb50799f8e086b905a48be084dd03e2f68ddee702b3a8a0829302a1e0bbb8f101b8b1e081a560cae992fb2bf3bbb7951aabd6edf308e3f2a4d108a5b3cff5088fa7bdd302e1e6c5a702dab7e9f101d4a3f6b16f000901e30194fad503000901e301cc91c30297d9b575d0a76ce39524a1871dace115e0d116000701e301a5f502000601e301a31da3250c8706001a01e301a7010100000c0908180118181815030c03090510041016000a0396010c8d28af09861ac1cda888bb0ff494e4ebbd0baeb3b5df87079dc3d0dfb305a6dca1cebf03e4e6bccaad02b4c19af59102a2f0d7c69b01b98dc3acd760faf2c2892c89a8b5a71ab8e586b108e8a1d7bb08a9c3f5c70893ace3d102e396d1ed02dbe4a19b01d58dcadb69000901c601a4fbe703000901c601ceb6a103000501c6018aed6d99a724b38d1dace115ebbb0ca8c305efad03a7c717000501c6013cc11da3250c8d07001a01c6019101010000178302000c9128b309861acaaf82d3d70ff9b5e7ff810bb29493b693079ff5c6c5af05a8bccdaaab03e686dbe7b102b5a797c1e501b9cadaf4a3619af8e1bd2c97f189b31ac1c3ec8508eb96ced708aca48ed3089685d2a502e48c84f102dcd79bb701d5d482f77897b5e3388af6fb20afd1f30fa5f1f30881c7ed04cff9b50297d9b576b1f16dbdb324bf911dace115f2d709f9f905efad0390b101ccf56bab30e51da3240c9109e109c70983038101e701a5694d372321150f0b07050301131782010201c900270101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block43 (.nil))
      19 3001 0x10441107150101010c240d0105060e000615900127090f08011818100812051902020c0910000a11d7011bc7020004000601d80118bada8ab7f30ed6b686a1c50abdddbbaa9f12000c01c60103bf9f93e3b506000601c001028caca5bbd306000601ba0179fcee8fbd05000501b50138f68098a505006501b001270b9503001a039a01c6010df10249b08e9fa7d90b9527b7098606d5ea82ecab04f292828b97029cce80f9b901aae280c8ef59b9b793f128d4a4dabf18b2c99cd90890eddef307d6fe84df07c2c2ebf902c7d4d6f502c0ebced301c4ccb49359aeaefd5a000501ea01e4e4ff03000901ea01a0d7c90297d9b56cf7f564debf21ca951dace11492f309949d05efad0386df1f000601ea01e91da3200b9506001a039a01e3010400001baf020009000601ec0118c3bbe5838f0edbd789b5890ac1be9981ab12000c01da0103c0bfb380b906000601d401028d8cb899ef06000601ce017aa8c88be105000501c901398ab2dae905001901c4010503e5010a01bf010503e5010501ba0101c185c5a905000503e5013d01b0012b0b9903001a049301ae010dd90249cab3af89ad0b9927bb098606d89bf8d2a704f3f2ade783029db3fdc68d01ab9f9890bb59d9bdb3a528e2edaecb18bba882ad0893e2d68f07d9de9deb07c59bdacd02c8ca89f902c1dec8ef01c592ecaf59ceb1a15a000504a201efbb8b03000902e301a29add03000502e3019ef96582cb21d6991dace1149a8f0997c105efad0387eb17000502e30137fd1da3200b9907001a04a201d7010400001a0914051512091201050c0c140404090b01120000000c0f03120b1201181305060e041803100402122e00071c011504010e09072901130506080a180202080b01011415000a1ab9010602a90118d0ceacf3f90ee3c8ce92af0ac78fa5c3fd12000c02970103c2afe1ebff060006029101028e9cd4a799060006028b017aea8f869705000502860139a8febecf0500190281010506d7010a01fc010506d7010501f70101c1ed808f05000606d7018db4ae9b018abbc99d7897b5e359feb4d7588ed1c14cbdb9bf41feeaf340cf808521000506d70191ba892e93eddf2887e7a11dffbc9d1dafc5eb13003101bf013601001b01bf011b8b01090401061003050810040a0101032d01100549f1eb86dbeb0b9f27c1098606dbe6e9aba104f6c2efb0e5029eccf8b98b01abfafbbbed5a89c6e2b328f8daacdd18c8b69aeb08989288f907ddeec3bd07c9a180cb02c9fa96bf02c38b809901c5fcc0d959feb4d7388af6fb1dffbc9d72000901d301a4bfbb0297d9b56dd9bf65b8dd21e89f1dace114a4f9099cb705efad0389bd1f000601d3019b1da3200b9f06001a038301c50100050383010601d80118e291e28ab10eee8ad4b9b70aced0e0f29512000c01c60103c4f0a0a68706000601c001028fdcf9e3d106000601ba017bc1c2fedf05000501b50139d1e3c3d705006501b001270ba703001a03d501dd010db9024aa6b5a69f930ba727c9098606e0cad4f79904fa83c6e8bd02a098f1d2b301acf5aacb855ac9d3a19b2995ebd4f518d9f3e693089dfbf7b107e3aef5d507ced2ddf302cbe4fcc702c4f0f4d101c789b1915abeb99f5a0005098a0194e8b5030009098a01a7c5e30297d9b56ea7c76680f52280a71dace114b3b109a2ff05efad038bd51f000602a501c31da3200ba706001a03e001ae010300000006000602b50118eaf3bcd5cd0ef3abd7ccfb0ad2b1bec9a112000c02a30103c690bfc38b060006029d010290bd8cc1ed0600060297017bed9cfb8305000502920139e696869b050019028d01050495010a0288010510b8010502830101c3bbf5db05000610b8018ecba6d7018bcfafc17897b5e35adebbc358ecd8b54cbdb9bf42c5a38f4193fcc9388af6fb2fc3e29d2ec58feb2887e7a11e9fbec11dcef2e71cc2a1ab1bf6a38d19bf93951884d7c749003101bb013a0bab03001a03c801c7010103060d04130d030d2e02010c054ac0dab680e70bab27cd098606e2fccadd9504fbe3f2c4a902a0feee9f8701adb2c292d15ae9d9c0cf29a4b4a98118e2d2cbe708a0f0eecd07e68f8ee107d1abccc702ccdaafcb02c5e3eeed01c7cfe9ad610005028d01c5a38f1e9fbec11292f2a709a7b6af04a988f702c4f7c76ececb6ca7ed228cab1dace114bacd260007028d018ce1020006028d01d71da3200bab06001a03bd01a3010300000219180e0a5412080604140301180d0104071218000516010e071a1207180f1808190204080604011011000501010503a701bd020003000601dd0118efa4a9fb9b0ef5fc9996dd0ad4a1edb4e712000c01cb0103c6e0cf91cd06000601c5010290ed95f0fb06000601bf017c8389f99505000501ba0139f0afa7bd05001901b501050ca3014c01b001280bad03001a039d01bc010da1024acdecfdf1d10bad27cf098606e495c5d09304fcd488b29f02a1b1ecc5b101add18df6b75af9dcd0a929abd8d38718e781fed108a2abaa9b07e7bf9ba707d2d883f102cd95898d02c69dabfb01c7f385bb7897b5e342d181e91ea4e9c712968c9109c2b78f058cd0d102c5b0f16ee28d6cbafb2292ad1dace114be9b0181000701ed018da702000601ed01e11da3200bad06001a0397019e01040000121305190739070218020d0306010e000000170006038301000000001a9d020008000601d30118fcb6f1ec850efdedddf4830ad9f2f9f7b906e7e0b6a98d18000601bb0103c8d0fdfd9306000601b5010291fdb1fea506000601af017cc4d0f3cb05006a01aa012601001b01aa011a9c010d9d024af5a4d5c48f0bb327d5098604ffa4c9fc8102a2cae7b8af01aeacf1a1e95ba9e5ffb729c1c5d19918f490978f08a6dadd8507ebcfc0f907d6dda9ef02cec595d302c7c9e3a501c8dcd9e55b9ec08b55000501da01b4ead903000901da01ac8f9f0297d9b56f9cd366ed9922a4b31dace114c98516000701da018ef902000501da0138ff1da31f0bb307001901da010d8e010400000107008119df02000e000601d8011996dc81cdd90f8dd0e7aecf0ae59592fcdd06eef697db8118000601c00103ccb1dbd49f06000601ba0102949dea98f906000601b4017dc7dee8b705000501af013acc92d2ef05006501aa01270bbf03001a02fd01de010cf9024bc49484e98b0bbf27e109860584c5cd8fc502a4fcdd9eab01afe4b7f8cd5c89f8ddd329ed9fcdbd198eacc88b08afb9c2d907f3f08c9d07dee7f5eb02d1a5aedf02caa2d1f901cab082b95bfec6f754000501d301d4ecfd03000901d301b0d8db03000501d30191df67d9bd22c8bf1dace114ded90e000701d301929d02000601d301bb1da31f0bbf06001a02fd01ef01000506a3010601d80119acd0a489df0f9ae3af9fb90aeec6fd96bb06f4f2fe99f718000601c00103cfc2a9dce906000601ba0102968e9984bf06000601b4017eb4ffdf9105000501af013aff90f99905006501aa01270bc903001a03a601ad010cdb024c85f0ec9d9d0bc927eb09860588f6bab59302a6fbd4ddfd01b0fdb2ebcb5cda88ac952a91d59fdb19a499c69d08b6ddecdf07fae0cafb07e5c68abd02d3caeea902ccc283bf01cbe08eff5cceccd154000501fc01efc49b03000901fc01b4c0cd0297d9b570f3a968b3db22e6c91dace114f0df16000701fc0194fb02000601fc01ed1da31f0bc906001a03a601d60103000019a5020009000601fe0119b18191afad0f9db3f0e99b0af0b7ac828106f68bf98cf518000601e60103d092b9abab06000601e0010296bea2b3cd06000601da017ecaecdda305000501d5013b89aa9abb05001901d00106c9a3f8b505000a01cb010298b6d2e705000501c60101c7e3d9fb01a8a0e4f10191dde7f7018ed9c0a17897b5e35cdecde35ae7c09520003901aa012f01001b01aa0119a4010cd3024c9383b48e870bcb27ed09860589e6d0a38902a7aed384a701b19bfecfb15cea8bbbef2a98f9c9e119a8c8f98708b898a8ad07fc90d7c107e6f2c1e702d485c7eb02ccfbc0cd01cc83ab8d5cdecde3388af6fb1ef4efa10fa5f1f30881c7ed04b5a2970297d9b57186eb68c5e122eccb1dace114f4ad0ca8c305efad0395c101ccf56bab39f71da31f0bcb09e109c70983038101e701a5694d372321150f0b07050301130cd2010401ae00230101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block44 (.nil))
      21 2506 0x200602020103021816021c130118140202080604040316000000001b000618a401b7020003000602910117a5dd86b997060006028b0109fdf182e1d306000c02850103a9fb80f5f106000701ff01ffc9e6f9f705000601f9017495f4ced905000501f401369ba5ada105001901ef010503c5010a01ea010503c5010501e50101b7ac83e105000603c50185df9f950182faf0b37897b5e3558e889953aba4cf4cbdb9bf19003901c501300ad103001a03b401b60107171009050209041011020307010204100545f19793abc50ad126f309860dfd84d0d5c106ad99b0a6ef04d4ac9af1eb028f88bae2a501a2d1f087e35598ccfdfd26dcd1c4f3179dfddcc507dfa9f49707a89ada930794dc92e502b888f3b102b1c9b0f701bb9ef8b7558e88996f000501ef01afadb303000901ef0186e1f50297d9b567e0b15ff8f31ffdd11dace113989708dcb905efad02f4931f000601ef01951da3210ad106001a03a501db010400001f83020009000601f10117b2efceaa8106000601eb010a83c28fa4a506000c01e50103abebafe1b706000601df010280da8387a106000601d90174d7bbc98f05000501d40136b9f1918705001901cf010506e1010a01ca010506e1010501c50101b893bec70500060a8e0186aadbb304003d01b6012c01001b01b6011f82010fc3024698ceeafe830ad726f909860e84f695b2e706b0e4a0ffe904d6fcdcbbcd0290a1b5d5a301a3add3b39555c8d6ad8b26f2bec38517ab8bf58307e3d9a78107acaaffe50798e1b8e302b9b8fff702b2f5e8a101bc88cce155be8bcf61000501f301bfaec503000901f3018986d303000501f3019af760af85208fd71dace113a38108e1af05efad02f5e517000601f301b31da3210ad706001a03a901c1010400000818182b03010115010218030d030102020112180005090101070081040005039a010601d80117c082969aeb06000601d2010a89939be6f706000c01cc0103addbdeccfd06000601c6010281ea9f94cb06000601c001759982c3c505000501bb0136d8bcf4ed05006501b601270add03001a03a901d1010fb50246c086c2d0c10add26ff09860e8ce7da908d06b4af91d8e304d9cd9e85af0291bab0c8a101a489b6dec755f8dfdc992788abc19717b89a8dc107e888d9eb07b0bba5b7079ce6dee102bae98cbd02b4a29fcb01bcf2a18b55ee8f8560000501f301cfafd703000901f3018babb10297d9b568d5bd60e59720a1dd1dace113adeb08e6a505efad02f7b71f000601f301d11da3210add06001a03a901a801030000061807190d240d0c1c0f05010c12000a03ad010601e20117d1c5cbb1a306000601dc010a90d4d7958f06000c01d60103b09c9d878506000601d0010283aac4d18306000601ca0175f0b6bc8d05000501c5013781a1f9f505001901c0010503ad010a01bb010503ad014201b6012901001b01b6011e91010f8b0246f4d0e293e90ae5278709860e97a9e0b79506b992fda4db04dd8df5bd87029386a9e1c901a583e5eddf56b8ec9b8127a5bce9af17c9d7d8e907edf2c8a307b5fbd7cf07a298bc8902bcd3f2c502b688948301bdff91c356ae93600005029f011ce4dbef04000902bf018eb1d90297d9b569a3c561adaf20b9e51dace113bca308eced05efad02f9cf1f000502bf0135f91da3210ae507001902bf010f88010300000206061b01080a36180612020e0602011017000a0df5010602b70117f8fda383e106000602b1010aa1c7fcdd8506000c02ab0103b5eda9c9d706000602a5010286db98f981060006029f0177b58babaf050005029a0137dd85a5a7050019029501050485010a0290010507930105028b0101bcbba2e705000607930189bd9cd30186cef4a57897b5e357be9def55d58fe94cbdb9bf409484eb3ee98bcd388af6fb2de9def12cefd1b72887e7a11d94dfa51cc785a31bbfb8f71af697a119bf93951884d7c749003101c3013a01001b01c3011d8b01060106120d150b210901030201010e0547eaf7e98ba30af7279909860eaefeaecf8706c3f3cfafc904e4ffba9aad0296d19abac301a7978feff557c988a8ab27e783e3e517f182a2a307fb80e0e107c2acc8c507aea8ae8302c0e4989702ba8dba8101c0bc8ec157be9def6e000501f50194dfa503000901f501959ff30297d9b56ad39762cfe520eff71dace113dce108fbcf05efad02fec51f000501f50136d31da3210af707001a03ab01c5010300001b07021601010e0a2d0318181203010315000a06e6011cc7020004000601dd01188ef1c5bfe706000601d7010aaaf9e6f6e306000c01d10103b8fdf7d2a106000601cb010288cbc7e4c706000601c50178a2aca28905000501c001389083cbd105001901bb0105038e014c01b6012801001b01b6011cc6010ea70248acd4d0bfb50b8127a309860ebc90f6bff106c9f0b5eebf04e9b0a7bffb0298d091fa9501a8b08ae2f3589997f6ed288bb9b6831886efa0b50882a58ae707c99d87a307b586c2d502c389d7e102bcacebc701c1ec9b87588ea3c961000501f501afb6c303000901f5019987e50297d9b56bb4e163aa83218e811dace113eee70983e905efad0381a31f000601f501851da3210b8106001901f5010ea302000506db010601fa0118adc7c2c7890ecec4c1c49f0ab88caee7cd12000c01e80103bdaee4f7ef06000601e201028b9c89aea906000601dc0179bba7958705000501d70138d7b4b4bf05001901d20106c9a3f8b505000a01cd010298b6d2e705000501c80101bfd98dff01a8a0e4f1018beb8dcb0188f6c0ed7897b5e318003d01b0012e0b8f03001a03b601eb010df7024988d6c7d59b0b8f27b1098606d29f9293b104efc1c0c1b5029bb58686bb01aa869d9dbd5989ade4e328beb7dcad18a5bb849b088cbeac8907d2eddf8d07bebdc5fb02c6a4caaf02bfbf97a901c3e2dfe958feabc75a0005028601d4e3ed0300090286019eb2eb030005028601bdaf64a8ad21b88f1dace1148889098fa705efad03858d170006028601cb1da3200b8f06001a03b601f5010300000a15120801351101011804080101080315000616011f031406180e0f0c060130021203010110110009038d011bd3020004000601d80118b6a99d92a50ed3e5c4d7e30abbed8cbed912000c01c60103becf8494f306000601c001028bfc9c8cc506000601ba0179e78191ab05000501b50138ebe6f78305006501b0012701001b01b0011bd2010df10249a2fbd7b6ef0b9327b5098606d4d187f9ad04f1a1ec9da1029c9b82d38f01aac3b4e58959a9b4849728cd80b0b918ae99e9ef088fb3a3a507d5cdf89907c196b4cf02c799fdb302c0b291c501c4a99885599eadeb388af6fb1ddfb9f90fa5f1f30881c7ed049ff5ff0297d9b56ce4b364ccb921c4931dace1148fa50992cb05efad03869901ccf56bab37df1da3200b9309e109c70983038101e701a5694d372321150f0b07050301130de9010401b400210101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block45 (.nil))
      13 1590 0x1001020202031305301101050118180c090102011415000512010e05050c3c060908211018010c0d00060ad80107008103000603bd012497020004001201d80109c7b6b4b2e506000c01d2010397e7bc90f706000701cc01f4d7d7a3e105000601c6016f9c9c84cf05000501c10133f3c8e8c705006501bc012701001b01bc01249601129d0242f3fceee3c30a9726b9098616a6d4a4f6c10db0e5e2faa7068ac5c4a0a904baf7a0fe8d0283c1ec8ae3019bdadab9d551c7f2b6cb2589b481c5169f9f9ac307b58ab3c10780a7eea506edd3cea302aae2cfb702a4c6c4e101b3a1c9a151bde78f3be0c38b1b94cd8510a5fb8308adf3ab03f0d49302a3e5a363aab761a1e11ecf971dace112afc108acef068feb02e4a501d5e36bab32f31da3220a9701a30019029401128b0104000010040204020402020c320a161505061f0b0118000603cb011508197a16032f0f020301050c0d000e03cd011201e70109cb979289f106000c01e101039987dbadfb06000701db01f5b7ea81fd05000601d5016fc7f680f305000501d0013487fbab8b05001401cb0106f0acbcf705000503cd010a01c1010503cd010501bc0101b088f2cb05003d01b7012a01001b01b70123e50111f502438ea1fec5970a9b26bd098616afb5ffc1dd0db686e68deb068cf7ba86a504bcd7ccd9f90284a7e8d7b7019c97f281a151e7f8d5ff2597fcd5d116a7fe809707b7ffaadd07838887b102abd882bb02a5b9befd01b3e881bd7897b5e33bf880bf1b9fa39110acaed708b197df03f297a702a4d7f763d1bb61c7fd1edb9b1dace112b6dd08b09306929f02e5b101d6b76bab33871da3210a9b019e001a03dd01f201000603dd01010102101f310e08021701020a01010b1211000514011004010102071049022e160301010e0f000e0a96010601fd0116c9db8fa3b106000601f70109d6b9ab8f9506000c01f101039ce8b9858706000701eb01f7d8a29cd105000601e50170cb83f5df05000501e00134c592f2d705001401db0106f8b788f305000503d9010a01d1010298b6d2e705000501cc0101b1d7e89701a8a0e4f10181cef9c37ef5cab57897b5e352bdf09f50e28cb91f003901b1012f0aa703001a03b901d70111ad0243dd91adea930aa726c909860dc5e9efc8b706948d9bb89904c1f8cfedbd0286d9debdb3019dcfb8d88552c88bb49b25c3d6d1f516c29ab19307c0de90b1078ba8d2d502aeb89bc702a892add101b5bbaa91570005028801beb8db1bbfa5b510bfc9d308d2888d03f6e0e302add3d564c6c762bad11effa71dace112ccb10ca8c30699bb02e8d501d8b36bab33c31da3200aa73b001a03b901ab010300000604031604300e0e0f1c0d0b01010e140005160101031d1805101108021601012c0202011011000c06bb010601dd0116ce8bfcc8ff06000601d70109d8a9d9fadb06000c01d101039db8c8d3c906000701cb01f888abcbdf05000601c50170e0f0f3f105000501c00134cfac93f905001401bb0106f9e3c09d05000503a9014c01b1012801001b01b10122c10111a50243eaa3f5dafd0aa926cb09860dc8bab192990695a696ab9704c2e8e5dbb302878cdce3dd019dee84bbeb52d88ec3f525cafafbfb16c6c9e3fd07c298cbff078cd8df9b02aef2f58902a8cbeadf01b5dec69f58000501f801ca97b51bc4d0bb10c2e3bd08d3dee303f7c2ad02ae8e9b64da8962cddf1f85a91dace112cfff0ca8c3069ad502e99b01d8dd6bab33cd1da3200aa93b001901f80111a0010300006f010201010202060f031206180e0a18181201010203161d000a0390010601dd0116db9ec4b9e906000601d70109ddfae6bdad06000c01d101039fa8f7bf8f06000701cb01f998c7d98905000601c50171a2b7eea705000501c00134edf7f7df05001401bb0106fde8e69b06c9a3f8b50a004c01b1012801001b01b10121ff011183024491dbcdadbb0aaf26d109860dd0abf5efbf0698f187849104c5b9a7a5950288a5d7d6db019ec9e7e79d538897f38325e0e7fa8d16d3d7fcbb07c6c7fee90790e984ed02b0a381cf02a9f8a28901b6c89ac97897b5e33cedb3c31bd4d1cd10ccb0fb08d8e2e503f9e78b02afbded6594cf6387891f97af1dace112dae90ca8c3069ea302eaed01d9db6bab33eb1da3200aaf09e109c70983038101e701a5694d372321150f0b070503011310ff010301b500110101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block46 (.nil))
      15 1537 0x100406040402181206021e103004080d10000616010601040103292e221303020c0601030310000c07a70126a7020004001201d80109b4d2dfffa906000c01d2010391c69fffe306000701cc01f0f6f9ccd505000601c6016dc1da979b05000501c101338dcc9bf305006501bc012701001b01bc0126a601139b0241f0c39ffb9f0a8326a5098615faebdffeb50d96c0d398d305fecbf7a2bd04b295c6b2f101ffc3fd8bbf0199a8e4d3d950a7d399c724c0c8dd8915f3c59e9f07a6c1dfb506f2c6f0e906e097a4ff02a697d0a302a087e1d501b0c1b095509ddbdb3aeb90871adf9ec91085f8df089dbda703e984af029fa7ff61e7a35fe2d51e93831dace1128bb5089cbb0683e702dee901d2bf6bab328f1cd5220a8301a3001901ff011393010400000302060d032d05541f043001020b0604010112190008048101d1020003001201e70109baa3ecc1fb06000c01e1010393b6ceeba906000701db01f28795d9ff05000601d5016e83a191d105000501d00133ac97ffd905001901cb01050481010a01c60105079c010501c10101add2c29905003d01bc012a0a8903001a03f701d00112eb024297faf7cddd0a8926ab09861687fea7ef9f0d9eb297f5f9068296e7fbb704b4e687fcd30280dcf7febd019a84c7ff8b50d7dcc8d524d6b5db9b1680d3b6dd07aaf1929f06f6d796bb06e49ccafd02a7c7dce902a1b498ff01b1ab84bf50cddf913b8eac951aef9fdb108fc69d08a2b3f503eba98d02a0d3fd62a1e9609bff1ea5891dace112969f08a1b10687b502e0bb01d3bd6bab32ad1da3220a8901a2001a03f701e80100050797010401250e241f110a02020e02050e0e0005100117320907380c010102090a0b00051a01110202010127210116020c02070318040c0404011415000516010d01030101150317024816020e060401101100110a8b0125b5020004001201dd0109bc949badc106000c01d701039486deb9eb06000701d101f2b79f898d05000601cb016e998e8fe305000501c60133b6b1a0fb05001901c10105039b014c01bc012801001b01bc0125b40112df0242a58dbfbec70a8b26ad0986168caf9594ed0da182d9bfdb0683afe2eeb504b5d69deac902818ff6a4e7019aa393e2f150e7dfd8af24ddda85a1168582e9c707acabcded06f887a38106e5c982a702a882b6ab02a1edd68d01b1cea0cd50dde0a33b9a8aef1af4cae11092e08708a4868f03ec8ad702a18da762b5ab60af8d1eab8b1dace11299ed08a3830688cf02e18101d3e76bab32b71da3220a8b01a3001a03a001da010400000107008124e502000d001201e20109c1e5a7f09306000c01dc010395f78da5b106000701d601f3c7bb96b705000601d0016edad58a9905000501cb0133d4fd84e105001901c6010503ca010a01c1010298b6d2e705004201bc01290a9103001a03c501e40112b50242ccc59791850a9126b309861699c1dd85d70da8f49e9d810686fad3c7af04b8a6dfb4ab0282a8f197e5019afef78ea35197e987bd24f3c783b3169291828507b0db80d706fc97c8d306e9cea8a502a9b2c2f102a39a8db701b2b7f4f7518de3d93bbda6fd1b84cbf3109cadc508a8fcdd03eeafb502a2b9a562eff160e8b71ebd911dace112a4d708a7f9068c9d02e2d301d4e56bab32d51da3220a9101a2001a03c501b201040000061709162a030112110c01190c12000516011b040301181401023213031f070a02011011000b03a00124b1020004001201dd0109c5c685c79f06000c01d701039797acc2b506000701d101f4a7cdf4d305000601cb016f86af86bd05000501c60133e9afc7a505001901c10106c9a3f8b505004c01bc012801001b01bc0124b001129d0242e6eaa6f2d90a9526b7098616a2a3b7d0f30dae95a1b0c50689acc9adab04ba878b909702838eede4b9019bbc8ed5ef51b7efa6f125828fd7bf169aefe7d907b3cff7f306fef7e1df06eca796f902aaa7f5f502a48d87d301b2fead9351ade5fd3bd4e4b11b8fa1ff10a2e19908aca19103eff2c902a3abf96396f5618ed31ec9951dace112abf308ab9d068ed102e3df01d5b96bab32e91da3220a9509e109c70983038101e701a5694d372321150f0b07050301131298010401c000130101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,2,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 250 0x119f02160814110605110312380b01020601021005020000118f0201000011870214060613120414051a1818020a0104040301123400054f01ff0100050601e90100050601e50100051f01d3020f0104180f0818162a04180203010e0510d10203000010cf1a00052401b7020d020401041411040112010716010118180d02050401161900051c01af0100051c01a702010502050c4c5b20311b0a0306030e0502000010a117000506019b01000506019901000506019501000506018d020100001087021d031501053111060a0e011814050e051085020300000ffd020100000ffb021102020118450204050d2c0c0c05023600430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block48 (.nil))
      35 241 0x1387021e1a760622320603080513850f00051d01fb021a061401071c26041a170104080106040101120512f71800055901ef020310272d02210e020c010b010c0f00052a01cd0100050601c30100050601bd0100053901b902700107230d18070a0718170e05050101100502000012a502050c082e021107123101080c05010201100512a30203000012930201000012813a00050601f30100050601db0100052101c70203061503161a0e0a1701180d04020402100511c31600052901bd0100050601b70100050601b50201000011af0210082c110401024b0c0108010c0511ad0203000011ad02012000450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block49 (.nil))
      35 371 0x15d70200053701d10205080b01981f04012c130404020c0515cf1300051901c5021b3005041602130504060e250b010e0515c11400054c01b50201000015af0202083018100710060201180313010101100515ab020929200c05040211080f0b0b0b010e05040000159d020104020810142a090118240104050102100515990203000015830230090f18280502011202041816030e05158102101c140701290601160c0e0309020a01100514ff0205000014cd02180611012906011815050b0505020e0502000014bf021d072b0510081502012b040f02010503100514bd01a600051701b502040901210f2c1606160f020a0c0514b10203000014af1800053e01f702101b071304012f011006021a10070e0513f51400051f01ef021a18170118060b02010301130517010d07020102140513eb0203000013eb2000050601d50100050601bb0100050601b70100050601a102010000139102121817100504172e020412040c05138f02031a00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block50 (.nil))
      36 461 0x19ab02010000199702040405011f1001450318020c041600050392011995021205030e14181814041305180208030504031205040000198f020631020603147a18180f040401010e0519892f00051b01fd021a08134d02151a010606010104030103100518f70203000018e102130911041b2d030e0a12140b0c0518df02140401110710070130181701020b01080201120518db02050000184900062501fb02020f262a072b03040a01030602010e0517f51400052701db0100050601ad020100001797021702151209290501010e070314071204100517930203000017890201000016f30201020201020101010158070101290304305b19070b0b160516ef4300052f01d7020b02192c07150102121e020a010c0e0502000016c90219110205460110010816040a06070e0516c70203000016af020601140418146310010714050f220e0516ad020806111f0f0410211802020801050601100504000016a10201000015f50222100a132e0b14130502020806050101100515f30212050511050213151906010f09180c0101020702140515f10205000015e902040d070e09190414130413052b040201100515e702031d19167404191101070c0105070e0515e5020501bf00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block51 (.nil))
      36 2956 0xaaf26d1098602f0b5d6aeb8ed01dd86cdb5bbdb49d7c4bcbec945cb90f8abcd179985d2e3ef16db9ec4b9e90df5b6cba2a933000701ce01d1e7c3e0e3028df4f0a0ad01a1f9a9e09b54ea9bfbc526c7c6f2ab1791aac4cd07db8e96ef07c6c7fee902b0a381cf02a9f8a28901b6c89ac97897b5e33cedb3c31bd4d1cd10ccb0fb08d8e2e503f9e78b02afbded6594cf6387891f97af1dace112dae90ca8c3069ea302eaed01d9db6bab33eb1da3260aaf79001901ce01228b010100001fc102000ad126f3098601e2dbc7e3fda54bc997f6d4b747afacc9d3b317e58eedf19117a5dd86b9970ea388f590d735000701ce01e182fcb09d0294ea89fed301a68cb998e55780b6abbb27c681b6d517dd9abab307f4b3be9107dfa9f49702b888f3b102b1c9b0f701bb9ef8b739000501ce018ed6cb1cafadb310d5bac30b000501ce0186e1f5029dd2c367e0b15ff8f31ffdd11dace113989708dcb905efad02f4931f000601ce01951da3250ad106001a01ce01c0010200001f8d02000ad726f9098601e3dbbfa0f2a34bf3eab5d0e147d7cfc8f8c517f2c598a89717b2efceaa810eab8ff4fec134000701ce01e3dad1d4eb029686a58fa501a6ea96a2e357b1c2c2fd27dca9eff317eacca9c507f8eee39707e3d9a78102b9b8fff702b2f5e8a101bc88cce139000501ce01b194ed1cbfaec510deeeb50b000501ce018986d303000501ce019af760af85208fd71dace113a38108e1af05efad02f5e517000601ce01b31da3250ad706001901ce011f8c02000501ce01db02000add26ff098601e4dbb6dde7a14c9ebcf4cd8b47fff2c89dd717fffbc2df9d17c082969aeb0eb396f4ecab2e000701ce01e6b2a6f9b90297a2c09ff701a7c7f3ace157e2cedabf27f2d2a99117f7fe98d707fdaa889d07e888d9eb02bae98cbd02b4a29fcb01bcf2a18b7adebae53dd3d38f1ccfafd710e8a2a749000501ce018babb1029dd2c368d5bd60e59720a1dd1dace113adeb08e6a505efad02f7b71f000601ce01d11da3250add06001a01ce01050892011e9b02000ae52787098601e68680d9d8c94cd7aaf39dc348b5cbf1f9ef1891eed0d3a517d1c5cbb1a30ebdf5c9fee32f000701ce01e9fcc3aaa10298f2e4b68f01a8c4efba8956b8ec9b812890b2f5b917c9d7d8e90883a3e4a507edf2c8a302bcd3f2c502b688948301bdff91c356ae93cd39a3c68d1ce4dbef45000901ce018eb1d9029dd2c369a3c561adaf20b9e51dace113bca308eced05efad02f9cf1f000501ce0135f91da3250ae507001901ce011e9a010200001d9502000af72799098601e985e790b7c34dd7a2b092c149aeb4efe9a518ba91cff8b717f8fda383e10ed68ac9c8a135000701d101f283c3988b029cc7b5e88501aade86d88357c988a8ab28d3aca19317f182a2a30890d5d3b707fb80e0e102c0e4989702ba8dba8101c0bc8ec157be9def3d000501d10194dfa503000901d101959ff3029dd2c36ad39762cfe520eff71dace113dce108fbcf05efad02fec51f000501d10136d31da3250af707001901d1011d94020006089e018127a3098601eadb83cba5954e9eabeeb78749f1c4c3fcc348acd4d0bfb518d0c1c1a9c1188ef1c5bfe70ee3c0f3ffa730000701d101f6c0a6d58d029ecbe383e301abfaa1e8d5589997f6ed28f8c580c51886efa0b508988de6c10882a58ae702c389d7e102bcacebc701c1ec9b87588ea3c93d000501d101afb6c303000901d1019987e5029dd2c36bb4e163aa83218e811dace113eee70983e905efad0381a31f000601d101851da3260b8106001901d1011ccf020006089e018f27b1098601ed85c5848bbb4f81ecac83e94acfc0ecfded4988d6c7d59b18efeaf9d4cf18adc7c2c7890ef6a6c8ffc930000701d401fce298aac302a1b8a2aacd01add4fafffb5989ade4e329acce868b18a5bb849b08a2c2e7cf088cbeac8902c6a4caaf02bfbf97a901c3e2dfe958feabc73d000501d401d4e3ed03000901d4019eb2eb03000501d401bdaf64a8ad21b88f1dace1148889098fa705efad03858d17000601d401cb1da3260b8f06001a01d401f3010100001bdb02000b9327b5098601eddaea82848f4f9ea3abac854aeaadc1ebf949a2fbd7b6ef18f8e4c0ced318b6a99d92a50efbd5f3c8e53a000701d401fec7a6c2f702a2a0b4b5d901ae93b986cf59a9b4849729bbbeac9f18ae99e9ef08a5bfd5d3088fb3a3a502c799fdb302c0b291c501c4a99885599eadeb3d000501d401dfb9f903000901d4019ff5ff03000501d401e4b364ccb921c4931dace1148fa50992cb11000501d4019901000601d401df1da3260b9306001a01d401da01000501d401cf02000b9527b7098601ee85bcc180b94facbeeb80934af7e3eca2ff49b08e9fa7d918fda1a48bd518bada8ab7f30efeadc8edb334000601d40104ffb9edcf9102a2d4bdbb9f01aeb2d889f959b9b793f129c2f6bfa918b2c99cd908a6fe8cd50890eddef302c7d4d6f502c0ebced301c4ccb49359aeaefd3e000501d401e4e4ff03000901d401a0d7c9029dd2c36cf7f564debf21ca951dace11492f309949d05efad0386df1f000601d401e91da3260b9506001a01d401ce010200001bb702000b9927bb098601eedae1bef98d4fc8f5eaa8af4b92d0c1918b49cab3af89ad19869aeb85d918c3bbe5838f0f83dcf3b6cf3a000701d101819efbe7c502a3bccfc6ab01aef19690cd59d9bdb3a529d1e6e5bd18bba882ad08a9fafad90893e2d68f02c8ca89f902c1dec8ef01c592ecaf59ceb1a13d000501d101efbb8b03000901d101a29add03000501d1019ef96582cb21d6991dace1149a8f0997c105efad0387eb17000501d10137fd1da3260b9907001a01d101b601020000000b9f27c1098601efdad8fbee8b4ff3c8a9a4d94bbaf3c0b69d49f1eb86dbeb1993d195bcdf18d0ceacf3f90f8be3f3a4b937000701d10183f6d18c9302a4d8ead6fd01afcef39acb5a89c6e2b329e88f9edb18c8b69aeb08aeb69fdf08989288f902c9fa96bf02c38b809901c5fcc0d959feb4d739a3c68d1dffbc9d45000901d101a4bfbb029dd2c36dd9bf65b8dd21e89f1dace114a4f9099cb705efad0389bd1f000601d1019b1da3260b9f06001901d1011b9302000601d101a727c9098601f185a2f7dfb350acb6a7f5914bf0ccea92b54aa6b5a69f9319a5c4a3b0e718e291e28ab10f96c2c8b6f130000701d10187c0edbcfb02a6a98eed9501b0cbefa7f35cc08fd1ed16000501d10118d9f3e69308b4affbe7089dfbf7b102cbe4fcc702c4f0f4d101c789b1917897b5e339a3c68d1e94e8b50fcfc1d50897aecb04a7c5e3029dd2c36ea7c76680f52280a71dace114b3b109a2ff05efad038bd552000601d101c31da3260ba706001a01d101e501010000000bab27cd098601f1dac7f5d88750c8eda79dad4c8bb9bf80c14ac0dab680e719aebdeaaaeb18eaf3bcd5cd0f9bf1f3808d37000701d40189a5fbd5af02a791a0f8a101b18aadaec75ce0ed8c9916000601d401a686bdc108b7ace9eb08a0f0eecd02ccdaafcb02c5e3eeed01c7cfe9ad1d000501d401c5a38f1e9fbec11292f2a709a7b6af04a988f702c4f7c76ececb6ca7ed228cab1dace114bacd26000701d4018ce102000601d401d71da3260bab06001a01d401cf010100001ac502000bad27cf098601f2859ab4d4b150d788e6f1bb4c98efe9b7c74acdecfdf1d119b2facde7ed18efa4a9fb9b0f9ec9c8a4db0994dcc3db83058a98c2e1c902a7c5a9fde701b1a9ccb1f15cf19be9af31e09ee6b119aac1e2c708b8eba0ed08a2abaa9b02cd95898d02c69dabfb01c7f385bb7adebae542d181e91ea4e9c712968c9109c2b78f058cd0d102c5b0f16ee28d6cbafb2292ad1dace114be9b0ca8c305efad038da701ccf56bab38e11da3260bad09e109c70983038101e701a5694d372321150f0b07050301131ac4010200001aa3021606150101191313030403181a0a0406020112051aa10205060c021705142f11070118030e070110051a9f0205000019e5020415051701130401060b071818020c040601120519e30203000019b5020f1c14140e1501021404180c02030701100519b3020302c100450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,true⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block47 (.nil))
      13 967 0x104010202260a18710411071a0306060a0112000607c7011c19010b08030218180e180a0c020a011011000d03ee0129a7020004001201e201099e8eadf4e106000c01dc01038a84e4d1cb06000701d601ecb68997ad05000601d0016bbbbeadc305000501cb0132939d8cdb05001901c60106c9a3f8b505000a01c1010298b6d2e705004201bc012901001b01bc0129a60114d70240d2e4c1b1a709eb268d098615c6a1c0bb8d0cf6fac0a3bb05f0a0b4bed504a7d3c08be901fae091bfc70196b9d7a6914ee7addd8f23e994e4c115bf8cbca7079584948d06e285daa106d0828d8702a0d79e8b029ad684ad01ad9adeed4eddce8339de9fcf1a9f9a810fdfc2e70889e2ef03dff1b70299f8875ffd8b5dfdad1dcaeb1dace111e08d0888e305f5af02d8a101cec7698d31971cd52209eb01a3001902a90114d30104000004040204040101260c2e140416020f0302020201141b00051c0120060104040118182606030113010415021301030201161700051401120301023101140f030a18090d1b0e000011001003d9011201d80109af81d3bcd706000c01d201038fd5f1949d06000701cc01efe6ddbfab05000601c6016d80939ce505000501c10132ef80b88d05006501bc012709fd03001a03d401ff01000503d401c98bc8a8e109fd269f098615edd9988dcb0d8ecf8ebbad05fb8186c9c304afc584e98f01feab8298c10198cd81a8a74ff7c9eab924aadbdef715e6b785e107a292accb06eeb6cb9706dc91ff8102a4e7c3dd029edbaaab01afd7dbeb4fedd8a53ac7f3f91acf9db70ffcaba10898c6d903e6dfd1029dfc8161acdd5fa9ab1e80fd1dace11280cb0897c506809902dd9701d1c16bab31f11cd52209fd019c001a03d401bf0103000002022c1a020c07200b0b0a100005180110010103010315010214051719180e0a160312000618011d03010101011301010318240c0e0a1a1205120000000017000c0393011201d30109b0f282a89d06000c01cd010390a680e2df06000701c701f096e6eeb905000601c1016d96809af705006a01bc012601001b01bc0126e10113c70241d69e9099cb09ff26a1098615f28a85b3990d919fd0858f05fc9a81bcc104b0b59ad78501fede80beeb0198ebcd8c8d5087ccfa9324b28088fd15eae6b8cb07a3cce89906efe6d7dd06ddbeb6ab02a5a29d9f029f94e7b901affaf7f94ffdd9b73ad3d2d31ad4c8bd0fffc58b089a98f303e7c19b029eb5ab61c09f5fbcb91e86ff1dace11284990899970681b302dddd01d1eb6bab31fb1cd52209ff09e109c70983038101e701a5694d372321150f0b070503011313b0010301c0000b0101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1249,1,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 249 0x119f020d0c0c0c1503230d240f05010701060213000501da01118f0201000011870209141103081412040134060707020e1800054b01ff0100050601e90100050601e50100051f01d30213010c120d0d1c181818100601020e0510d10203000010cf1a00052001b7026b0603010201181104010218180b0d180910121500051a01af0100051a01a702100d0b480712100b060a05010c0502000010a115000506019b01000506019901000506019501000506018d02010000108702080d02110c110b1004170111060f0e0c080112051085020300000ffd020100000ffb020f0819030413016b0d0b2503060609011005023e00430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1249,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block54 (.nil))
      35 272 0x13870218030118120a0e100704032309040a0f100513851700051f01fb020d090418110b1103120301021816020405070702140512f71a00052f01ef02160219120611070a28070706010f00073b01cf0218190112060a020a131f0b0d10090e0512cd1400053b01c30100050601bd0100053501b9020a07010402041020121a12270e020e0502000012a5020806111d022f011701150e010a030e0512a30203000012930201000012813600050601f30100050601db0100052101c70219020419141a0e0a0101220e090a0501100511c31600052f01bd0100050601b70100050601b50201000011af020f0c01180e0a2c010101013003010c070101120511ad0203000011ad02012600450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1223component_15Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1249,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block55 (.nil))
      35 378 0x15d70200053601d1022e02221f040201230805021303010e0515cf1400051701c502010425090f0d171723010b040c0515c11200054601b50201000015af022a141019030121060f160a0515ab020b022b0523090102010414180202050903041205040000159d02192a180c0f03063109020d010c05159902030000158302020903110106180c0c770104130118100801120515810264121a1701180a0b02010c160d01030f0403120514ff0205000014cd021851041504080f03020507090c0502000014bf0224050712061818110601170111070a0b0103120514bd01a600051f01b5020b07041a0b0d1812050114040a0e090803010301140514b10203000014b12000053801f702140b0b081a0410084803070f0c0513f51200051b01ef021e020a130104080c1304011821010e01100513eb0203000013eb1c00050601d50100050601bb0100050601b70100050601a1020100001391020b0903010408081705141c18041403010c091205138f02032000430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1249,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block56 (.nil))
      36 446 0x19ab0201000019990204062a2917030512021802040a020403100519950215010618150f0c1814110d070f010e05040000198f020104022d03180a0c01190a020b0109070801120519894a00051901fd0209010410081a6e1a060b070630010e0518f70203000018e102051f18140b0d032821010a0518df02040e042c1e16011203030118020701070107120518db02050000184500062901fb021202060616020b0c19170c0a1d0701060801120517f51800052501db0100050601ad0201000017970212221506011404170b26030d03060e0517930203000017890201000016f3021b270b03181718010c0c050506060201100516ef3b00052f01d7021c012e042d030b0f0702050206010e0502000016c90212021632131603040f0b090b02010e0516c70203000016af0203370b091b011701180a060503010e0516ad020b07060d0b0f092d03181701020701040803120504000016a10201000015f5020e1c0e1004042903161a020214010e0515f30204020317633b0d0413013b1603040801100515f10205000015e9021829071104010212201402010c0515e7020103010d0c010c0c0a0e6a241a090b05100515e5020501b900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,2,true⟩,⟨1249,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block57 (.nil))
      36 3208 0x228d02000aaf26d1098602e8e0819fd29b01d8b9cdc697dd489399ecdd9f4491dbcdadbb16db9ec4b9e9169edc8dc3ff0dd0abf5efbf36000701cb01c5b9a7a5950288a5d7d6db019ec9e7e79d538897f38325e0e7fa8d16d3d7fcbb07c6c7fee907b2b8c6ff02b0a381cf02a9f8a28901b6c89ac97897b5e33cedb3c31bd4d1cd10ccb0fb08d8e2e503f9e78b02afbded6594cf6387891f97af1dace112dae90ca8c3069ea302eaed01d9db6bab33eb1da3260aaf79001901cb01228c02000507fa010ad126f3098601ddffbc9f97a349ffe9b587e145f19793abc517a5dd86b99716e7d492c1810dfd84d0d5c12b000701cb01d4ac9af1eb028f88bae2a501a2d1f087e353b5cdaa8b26dcd1c4f316e089ba8307dfa9f49707cad8be8102b888f3b102b1c9b0f701bb9ef8b7558e88993d000501cb01afadb303000901cb0186e1f50297d9b567e0b15ff8f31ffdd11dace113989708dcb905efad02f4931f000601cb01951da3250ad106001a01cb01c101000601cb01d726f9098601defcdeeb8fd54aa9caa3dac74698ceeafe8317b2efceaa8116f4c3d793a70e84f695b2e72a000701cb01d6fcdcbbcd0290a1b5d5a301a3add3b39553e4d6cdad26f2bec38516ecf4daf507e3d9a78107cefc9ea702b9b8fff702b2f5e8a101bc88cce155be8bcf3d000501cb01bfaec503000901cb018986d303000501cb019af760af85208fd71dace113a38108e1af05efad02f5e517000601cb01b31da3250ad706001901cb011f8d02000601cb01dd26ff098601dffa81b788874ad3ab92adad46c086c2d0c117c082969aeb1781b39be5cd0e8ce7da908d2a000701cb01d9cd9e85af0291bab0c8a101a489b6dec75493dff0cf2788abc19716f9dffbe707e888d9eb07d39ffecd02bae98cbd02b4a29fcb01bcf2a18b55ee8f853d000501cb01cfafd703000901cb018babb10297d9b568d5bd60e59720a1dd1dace113adeb08e6a505efad02f7b71f000601cb01d11da3250add06001a01cb0106088f010ae52787098601e1a184f1d39f4b8b81d0c6b546f4d0e293e917d1c5cbb1a31792c7f7a8d50e97a9e0b7952b000701ce01dd8df5bd87029386a9e1c901a583e5eddf54d2c1caa727a5bce9af178aeefcff07edf2c8a307d8faa9d502bcd3f2c502b688948301bdff91c356ae93cd388af6fb1ce4dbef45000901ce018eb1d90297d9b569a3c561adaf20b9e51dace113bca308eced05efad02f9cf1f000501ce0135f91da3250ae507001901ce011e9b010100001d9502000af72799098601e498ecd5bcb54c88a49cbee747eaf7e98ba317f8fda383e117b996c59fc70eaefeaecf8735000701d101e4ffba9aad0296d19abac301a7978feff555dfddb48d27e783e3e517b1b0dfd507fb80e0e107e5e5cac702c0e4989702ba8dba8101c0bc8ec157be9def3d000501d10194dfa503000901d101959ff30297d9b56ad39762cfe520eff71dace113dce108fbcf05efad02fec51f000501d10136d31da3250af707001901d1011d9402000603a5018127a3098601e5e9d0fedab34ccdf0aa9e9148acd4d0bfb546ebf1a6fa93188ef1c5bfe717ced0b7d3b10ebc90f6bff130000701d401e9b0a7bffb0298d091fa9501a8b08ae2f356ae97c49b288bb9b68317c6e3c1930882a58ae707ecf6c0b102c389d7e102bcacebc701c1ec9b87588ea3c93d000501d401afb6c303000901d4019987e50297d9b56bb4e163aa83218e811dace113eee70983e905efad0381a31f000601d401851da3260b8106001901d4011c01000604f601f502000b8f27b1098601e88df7859dfd4dafa7d789ff4988d6c7d59b47c5fe87ba9d18adc7c2c78917ecd4d7e8df0ecec4c1c49f34000701d101efc1c0c1b5029bb58686bb01aa869d9dbd5989ade4e316000601d101a5bb849b088cbeac8907f6f4cbdf02c6a4caaf02bfbf97a901c3e2dfe91d000901d101d4e3ed03000901d1019eb2eb03000501d101bdaf64a8ad21b88f1dace1148889098fa705efad03858d17000601d101cb1da3260b8f06001a01d101f401000604f6019327b5098601e8e1b8e2c3c94dcb92f696c349a2fbd7b6ef47dfdd90dee918b6a99d92a517f59f85caa30ed3e5c4d7e330000701d101f1a1ec9da1029c9b82d38f01aac3b4e58959a9b4849716000601d101ae99e9ef088fb3a3a507f9e1e1a302c799fdb302c0b291c501c4a998851d000901d101dfb9f903000901d1019ff5ff03000501d101e4b364ccb921c4931dace1148fa50992cb11000501d1019901000601d101df1da3260b9306001a01d101db01000604f6019527b7098601e98b99d196af4dd988c5dce549b08e9fa7d947ecccd5b18f18bada8ab7f317f9c49cbb850ed6b686a1c530000701d401f292828b97029cce80f9b901aae280c8ef59b9b793f116000601d401b2c99cd90890eddef307fb98ac8502c7d4d6f502c0ebced301c4ccb4931d000901d401e4e4ff03000901d401a0d7c90297d9b56cf7f564debf21ca951dace11492f309949d05efad0386df1f000601d401e91da3260b9506001a01d4010506c7011bb702000b9927bb098601e9dedbaebbfb4df4f3e4e9a949cab3af89ad4886abded5db18c3bbe5838f18828eca9cc90edbd789b58935000701d101f3f2ade783029db3fdc68d01ab9f9890bb59d9bdb3a516000601d101bba882ad0893e2d68f07fe85c1c902c8ca89f902c1dec8ef01c592ecaf1d000901d101efbb8b03000901d101a29add03000501d1019ef96582cb21d6991dace1149a8f0997c105efad0387eb17000501d10137fd1da3260b9907001a01d101b601020000000b9f27c1098601eadbfdfab4ad4e9ed4d3bc8f49f1eb86dbeb48acfaaccccd18d0ceacf3f9188efe8eeeef0ee3c8ce92af37000701d101f6c2efb0e5029eccf8b98b01abfafbbbed5a89c6e2b316000601d101c8b69aeb08989288f90882a9a1ef02c9fa96bf02c38b809901c5fcc0d91d000801d1011dffbc9d04000901d101a4bfbb0297d9b56dd9bf65b8dd21e89f1dace114a4f9099cb705efad0389bd1f000601d1019b1da3260b9f06001901d1011b9302000601d101a727c9098601ec8381b4ffc54ed6ab91d5974aa6b5a69f9348e0b8bf95e518e291e28ab118a092eab1f70eee8ad4b9b730000701d101fa83c6e8bd02a098f1d2b301acf5aacb855ac9d3a19b16000601d101d9f3e693089dfbf7b1088883ccf702cbe4fcc702c4f0f4d101c789b1911d000904f90194e8b503000904f901a7c5e30297d9b56ea7c76680f52280a71dace114b3b109a2ff05efad038bd51f000601d101c31da3260ba706001a01d101e501010000000bab27cd098601ecd6c392a5914ef296b0e1db4ac0dab680e748fa97c8bab118eaf3bcd5cd18a8dd9893bb0ef3abd7ccfb37000701d401fbe3f2c4a902a0feee9f8701adb2c292d15ae9d9c0cf16000601d401e2d2cbe708a0f0eecd088af0e2bb02ccdaafcb02c5e3eeed01c7cfe9ad1d000501d401c5a38f1e9fbec11292f2a709c0e0b904ff85d702c4f7c76ececb6ca7ed228cab1dace114bacd26000701d4018ce102000601d401d71da3260bab06001a01d401cf010100001ac502000bad27cf098601ed80a480f7f74f808c80a7fd4acdecfdf1d14987878d8cd718efa4a9fb9b18ad82af849d0ef5fc9996dd3a000701d401fcd488b29f02a1b1ecc5b101add18df6b75af9dcd0a916000601d401e781fed108a2abaa9b088ca7ad9d02cd95898d02c69dabfb01c7f385bb7897b5e342d181e91ea4e9c712968c9109c2b78f058cd0d102c5b0f16ee28d6cbafb2292ad1dace114be9b48000701d4018da702000601d401e11da3260bad06001a01d401c4010200001aa502000bb327d5098601edfdc6ccf0a94fa9eceefae34af5a4d5c48f49add5db83c918fcb6f1ec8518b9f1f3d6c30efdedddf4833a000601d40104ffa4c9fc8102a2cae7b8af01aeacf1a1e95ba9e5ffb717000501d40118f490978f08a6dadd850890cb8dc302cec595d302c7c9e3a501c8dcd9e51e000901d401b4ead903000901d401ac8f9f0297d9b56f9cd366ed9922a4b31dace114c98516000701d4018ef902000501d40138ff1da3260bb307001901d4011aa402000501d401e702000bbf27e1098601eff88be4e18d4ffdaecca0af4bc49484e98b49faf2f6f1ad1996dc81cdd918d3d0fcfb8f0f8dd0e7aecf08fca7e2e4f50584c5cd8fc502a4fcdd9eab01afe4b7f8cd5c89f8ddd330dbd6b5f7198eacc88b08afb9c2d9089992ce8f02d1a5aedf02caa2d1f901cab082b975d79895388af6fb1ed4ecfd0fa5f1f30881c7ed04b0d8db0297d9b57091df67d9bd22c8bf1dace114ded90ca8c305efad03929d01ccf56bab39bb1da3260bbf09e109c70983038101e701a5694d372321150f0b070503011319e60102000019b50201040101130302180a0e600a0e1206180b0b0201140519b3020301f000450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,true⟩,⟨1249,1,false⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1223component_15Block53 (.cons rankEight1155Head1223component_15Block52 (.nil)))
      23 2369 0x29b9020009eb268d098602ddc593e8dea101d1dcd8d8b8c745f49dc892ed4282d9d5dc8140d2e4c1b1a71680f39cc9ab15c6a1c0bb8d0d9a91f7c5cd06809fb6aba304b3b0d2c1ef02808abce3e10199d38aef874ee7addd8f24cad1e9d715bf8cbca707a8c3c8ab079584948d02a0d79e8b029eb1dec101ad9adeed4eddce8339de9fcf1a9f9a810fdfc2e70897aecb03dff1b7029dd2c35ffd8b5f9bc11dcaeb1dace111e08d0888e305f5af02d8a101cec7698d31971cd52709eb01bc001901d80129b802000510d70109fd269f098602e2c4e999a79701d4dcbf8f97c146f4958587eb42fbc2d3cbb741c98bc8a8e116a9969beebd15edd9988dcb0db2a6f78f8b068b9daac18504bbb7d2afd90283df8e95d7019beca28d814ff7c9eab9258dcb95b115e6b785e107b5f5b7bd07a292accb02a4e7c3dd029edbaaab01afd7dbeb4fedd8a53ac7f3f91acf9db70ffcaba10898c6d903e6dfd1029dfc8161acdd5fa9ab1e80fd1dace11280cb0897c506809902dd9701d1c16bab31f11cd52709fd01b8001901d801278f02000501d80109ff26a1098602e38bf2d7cbdd01d58791ce93eb4782b0c4dbf94388f8fe82bd41d69e9099cb16add2ffabbf15f28a85b3990db4feccb3d9068cb9c5d1d704bcaa99bbf3028493979b9d019c8bc190ab5087ccfa93259583a8bb15eae6b8cb07b7b3eebf07a3cce89902a5a29d9f029f94e7b901affaf7f94ffdd9b73ad3d2d31ad4c8bd0fffc58b089a98f303e7c19b029eb5ab61c09f5fbcb91e86ff1dace11284990899970681b302dddd01d1eb6bab31fb1cd52709ff01b8001a01d101f101000601d1018326a5098601d5dcb6cc8cbf479ee7c4849543a3e5d2f0c941f0c39ffb9f16b6ccc6a5c315faebdffeb50dbaadf6fcf5068ef1fbf2fb04be8fa7d4a70284fba9a6a9019cc9ff96ff50a7d399c725a3f3cecf15f3c59e9f07bab0dcc307a6c1dfb502a697d0a302a087e1d501b0c1b095509ddbdb3aeb90871adf9ec91085f8df089dbda703e984af029fa7ff61e7a35fe2d51e93831dace1128bb5089cbb0683e702dee901d2bf6bab328f1cd5260a8301b0001901d80126b502000601d8018926ab098602e5efa28f82bb01d6dcae8981bd47c9ba8380bf43cc88d295db4297faf7cddd16c482f0dcc91687fea7ef9f0dc2b4f6eadf0692c6cda4f104c0e6fcf8f5028697c4b6fb019da7dca0fd50d7dcc8d525ba9c87ed1680d3b6dd07beec81c907aaf1929f02a7c7dce902a1b498ff01b1ab84bf50cddf913b8eac951aef9fdb108fc69d08a2b3f503eba98d02a0d3fd62a1e9609bff1ea5891dace112969f08a1b10687b502e0bb01d3bd6bab32ad1da3270a8901b7001a01d801df0100050bd0010a8b26ad098602e6b6abcda78101d78780c7fde747d7d5c2d4cd43d9befccce142a58dbfbec716c8bfd499cb168caf9594ed0dc58ccc8fad0693e2e8b5c304c1d9c4858f0286cbcdbcc1019dc6fba4a750e7dfd8af25c1d49af7168582e9c707c0aab8cb07acabcded02a882b6ab02a1edd68d01b1cea0cd50dde0a33b9a8aef1af4cae11092e08708a4868f03ec8ad702a18da762b5ab60af8d1eab8b1dace11299ed08a3830688cf02e18101d3e76bab32b71da3270a8b01b8001901d40125c30101000024f302000a9126b3098601d886f884f2e54882a881d0f74481e1fbf1f342ccc597918516d5f5fed0d11699c1dd85d70dcd93cbfd970697b7b9e7b904c4b199a9dd0287e7e8cd93019ea4d8aea55197e987bd25d7fcd495169291828507c4e5ddd107b0db80d702a9b2c2f102a39a8db701b2b7f4f7518de3d93bbda6fd1b84cbf3109cadc508a8fcdd03eeafb502a2b9a562eff160e8b71ebd911dace112a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a9101bb001a01d401f201000501d401bf02000a9526b7098601d8dc9d82ebb9489edf80f993449cced0dfff42e6eaa6f2d916deefc5cad516a2a3b7d0f30dd2c2f6c6b30699eff088dd04c696a7c2910288cffad89f019ee396b4f951b7efa6f125e6ecfaa9169aefe7d907c7e2cbd507b3cff7f302aaa7f5f502a48d87d301b2fead9351ade5fd3bd4e4b11b8fa1ff10a2e19908aca19103eff2c902a3abf96396f5618ed31ec9951dace112abf308ab9d068ed102e3df01d5b96bab32e91da3260a9501b4001a01d401be0102000024a502000a9726b9098601d986efc1e7e348acfac0cda144aa84fb978542f3fceee3c316e3aca987d716a6d4a4f6c10dd59acbeb81069b8c8b99af04c788eeceab02898483dde5019f82b5b8a351c7f2b6cb25eea58db3169f9f9ac307c9a182d707b58ab3c102aae2cfb702a4c6c4e101b3a1c9a151bde78f3be0c38b1b94cd8510a5fb8308adf3ab03f0d49302a3e5a363aab761a1e11ecf971dace112afc108acef068feb02e4a501d5e36bab32f31da3260a9701ba001901d50124a40102000023f302000a9b26bd098602eaeef7bfcbb101d9dc94bfe0b748c9b1bff5bd44c4f1d0859116eca5f081db16afb5ffc1dd0ddac9f6b49d3c000701d501c8edfce6df0289ec95e8f1019fc0f3bef753c6c8d7e925fd95b3c716e4d9d29107cc9df0db07b7ffaadd02abd882bb02a5b9befd01b3e881bd7897b5e33bf880bf1b9fa39110acaed708b197df03f297a702a4d7f763d1bb61c7fd1edb9b1dace112b6dd08b09306929f02e5b101d6b76bab33871da3260a9b79001901d50123f20102000022e502000aa726c9098602ee99b0b5a6d501dbdc83b9cab3499ed6bdee914595b7cecfb5178792c4efe716c9db8fa3b10dead7f68ff13c000701d201ce9da7affb028ca4cc8a9501a0fcadd2f354a8e186ed26a9e6a68316ffbdb0b507d594bae707c0de90b102aeb89bc702a892add101b5bbaa9139000501d201beb8db1bbfa5b510bfc9d308d2888d03f6e0e302add3d564c6c762bad11effa71dace112ccb10ca8c30699bb02e8d501d8b36bab33c31da3260aa73b001a01d201e401020000000aa926cb098602eee0b9f3cb9b01dc86d5f8c6dd49acf1fdc29f45a2edf986bb178bcfa8ace916ce8bfcc8ff0dedafcbb4bf0994dcc3db8304cf8feebc95028cd8d58fdb01a19bccd69d54b98fe48326b19eb98d1783f8d5bb07d6d2f1e907c298cbff02aef2f58902a8cbeadf01b5dec69f7897b5e33cca97b51bc4d0bb10c2e3bd08d3dee303f7c2ad02ae8e9b64da8962cddf1f85a91dace112cfff0ca8c3069ad502e99b01d8dd6bab33cd1da3260aa909e109c70983038101e701a5694d372321150f0b070503011322cd010101d5002b0101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block60 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1223component_15Block18 hcut03 hcut04) (.cons rankEight1155Head1223component_15Block32 (.cons rankEight1155Head1223component_15Block31 (.cons rankEight1155Head1223component_15Block37 (.nil)))))
      19 2733 0x70dca0102ddf7f5cdcfcb01d1fb93aec9ad45feb18fc38f1400060dc901409aaff4c2c70600060dc90115b3bad1c0ed0d9c87b2b9af06818effd4a104b482bbbde50280afd59c8b0199e9b390ed2400050dc30124cff9f1dd0500050dc301050dc801078ee3f9ed0500060dc3019edbaaab0400050dc30175d7989504000d0dc30198c6d90300050dc3019dfc816290bf5fa9ab09001b0dc301270100210dc301070dc60102debe8984c99901d2a59f82df8f468cb580f5851400060dc50140a79fb994ed0600060dc50115b7dfe8b1cf0d9edaccf1e50682a997a88b04b4f3c4a5f70280e387e2d9019a889ea1cf2400050dbf0124d7a5d79f0500050dbf01050dc40107909ac4cf0500060dbf019f94e70300060dbf0175d7989504000d0dbf019a980200060dbf019eb5ab62a4955fbc08001c0dbf012701001c0dbf01d9010100000500080dc201d2f9b6ab8ad346a8bce3d8f10c00060dc80140c0fec2b9b90600060dc80115c0aa9693930da48181e2d10684ddc6cfdf04b6d5d5f69b0281c9eceff5019ac5f4c3932400050dc20124e5fda2a30500050dc201050dc701079387da930500060dc201a087e1d50400050dc20175d7989504000d0dc2019dbda70300050dc2019fa7ff62cbc15fe2d50900380dc201a10101000024d1020800070dbf0102e19cea97a99f01d3f7d9a7cbf946d2c8b7eed31400060dbe0140e7cd90b0ab0600060dbe0115cd99dae5b90dabfad18bf30688ac8dcb9d04b9a8f0aed10282e484c3df019ba2b5f5b92400050db80124fc80d2e90500050db801050dbd010797abbab90500060db801a1b498ff0400050db80175d7989504000d0db801a2b3f50300050db801a0d3fd6386c3609bff09001b0db8012701001c0db801d001020300090db80102e1e2fdcea2ed01d4a1e4fbe1db46e0cca9a0c91400060db70140f4bcd582d10600060db70115d1bef1d69b0daecdebc4a90689c6a59f8704ba99f996e3028397b78aad019bc1a1869b2400050db1012583acb8ab0500050db101050db6010798e2859b0500060db101a1edd68d0400050db10175d7989504000d0db101a4868f0300050db101a18da7639a9960af8d09001b0db101270100210db101080db401d5a087f8a381478ad7fdb6ab0c00060dba01419b8ba2f9c30600060dba0115deaeb6a8c10db6c7baedcb068d94ec9ac504bced93cf990284b1cede97019c9de2b8c12400050db4012599afe8f10500050db401050db901079d85e5c105000f0db40175d798950400560db401e90100050be001b9020200080db101d5f49fa0cec547a6dfe09a970c00060db70141b4eaac9e8f0600060db70115e6f8e48a850dbbedefdeb7068fc99bc29904becfa59fbd028598b3ebb3019cdbb8da852400050db10125a887b3f50500050db101050db601079ff2fb8505000f0db10175d798950400560db101b80102000023a1020800070dae0102e587f297fcc101d69eaaf4e4a747b4e3d1cc8d1400060dad01060db30115eb9dfafae70dbec18a96ed0985c0cad6c704bfc0ae87cf0285cbe6b281019cfaa3eae72400050dad0125afb399b70500050dad01050db20107a1a9c5e705000f0dad0175d798950400560dad01a0010203001f0dad0109fd26a9098601d8929f90fbb948868ab0a9934485a9c1cfff428ca4fc9eeb16d78deb9ad516848ca9b4f90dcdeed9f6b30697e0eed8dd04c4cfc8d2910287f5cfc89f019eacfcc4f950c9bfadb325d9f98aa915fce2ddeb07c5989bd507a9cbc9f902a793cdbf67000701d4018be1d950bfc3d73b83f5f31aeac19d108cdaab13000501d401ead2bb03000501d40190bf60dfb91e80fd1dcaeb1280cb0897c506809902dd9701d1c1698d31f11cd52609fd23001a01d401f50101000025d9020009ff26ab098601d8bdc9b0d5934894c3909cb14492fbbc8ed54299c580b8f916dbd3e9afc71688c1d5bdd30dd0cbf2b6910698ffcba49f04c5c3fbbcdb0288aac3e1b5019eccdbedd350d9d2f39125e1c0c4e3168196cdf907c6d9dac707ab87c4d302a7cee39570000701d401afa1f350cfd59d3b8fe0d11aeff1df108ff7b913000501d401ebb4e903000501d401a49560dfb91e86ff1dcaeb1284990899970681b302dddd01d1eb698d31fb1cd52609ff23001a01d401d80102000025a102000a8326af098601d9949df088c748b1b4d082ed44ae9fb18c8142b48588ed9516e4dfe5d9ab1691acadcf870dd686a3b5cd069bbd84bba304c7ace191ef028994ac93e1019f8c9abf8750f9f9fecd25f0cfb9d71689feae9507c9dcd8ab07adffba8702a8c58ec170000601d101b1f6a2a750eff8a93ba7b68d1afad2e31096b1d514000501d101ecf9c502a29eab62cbc160dfb91e93831dcaeb128bb5089cbb0683e702dee901d2bf698d328f1cd5260a832b001901d10125a002000604f6018926b5098601da969ccf95d548dcdeefdcc744d795a0c88342dbe595bbbf16f2b1e09881169eccb1e9950dde9decf4e7069f999a9de904ca89f9d1cd028ab388dfa3019febb8b99551aab4cfe72687a5e985169799febf07cea1958107b2b3aa9502a9f6cfc366000601d101b2e0e2f551a0acfb3bcaf6a71b8ae4a910a088ff14000501d101efa0cf03000501d10186c360dfb91ea5891dcaeb12969f08a1b10687b502e0bb01d3bd6c9932ad1cd5260a8923001a01d101cf01000604f6018b26b7098601dac1c6eeefaf48eb97cfcfe544e4e79b86d942e98599d5cd16f6f7deacf316a381ddf1ef0de0fb85b4c506a0b7f6e9ab04cafeacbc97028ae7fcf8b901a08b97e1ef51bac895c5268eeda3bf169bcdeecd07cfe2d3f307b3efa4ef02aab1e59902a2ff8ab901b384a38f51b0bec13bd6e1851b9094eb10a3a68d08a899f303f082fd02a29eab639a9960dfb91eab8b1dcaeb1299ed08a3830688cf02e18101d3e76c9932b71cd5260a8b01b0001901d40124b50101000023e902000a9126bd098601dbc3c5cdfcbd4996c1efa9bf458ddd8ac2db4390e5a6a3f71784c9d8ebc916b0a1e28bfd0de992cef3df06a4948ccbf104cddbc4fbf5028c86d9c3fb01a0eab5dbfd51eb82e6df26a5c3d2ed16a8e9bef707d4a790c907b8a394fd02abe3a69b02a39a8db701b3eee3dd51e0f3933bfaa19f1ba0a6b110acfdb708a8fcdd03f2aa8702a2b9a563d59b60e8b71ebd911dcaeb12a4d708a7f9068c9d02e2d301d4e56c9932d51cd5260a9101bb001a01d101e801020000000a9526c1098601dc9a9a8daff149b3b3af8ffb45a980ffc08743aba5aed893178dd5d595ad16b98cba9db10deeccfff39b06a6d1c5e2f504cfc4aad189028cf0c1f6a701a1a9f4adb1528ba9f29b26b4d2c7e116b1d19f9307d7aa8ead07bb9b8ab102acd9d1c702a48d87d301b4b5e4915281969f3c91f6db1bab87b510b3b7d308aca19103f3eee302a3abf963fcc7618ed31ec9951dcaeb12abf308ab9d068ed102e3df01d5b96c9932e91cd5260a9501b7001a01d101b701000501d1010a9726c3098601dcc5c4ad89cb49c1ec8f839945b6d2f9fedd43b8c5b2f2a117929bd3aa9f16bdc1e6a68b0df1aa98b2f906a7f0a2aeb704d0b8ddbbd3028da5b68fbd01a1c9d3d68b529bbdb7f926bc9a829b16b6858fa107d8ebcd9f07bcd7858b02ad94e79d02a4c6c4e101b4d9a4ab5291a7e53c9de1b91bb0b7f710b6d4e108adf3ab03f4d19102a3e5a364909d61a1e11ecf971dcaeb12afc108acef068feb02e4a501d5e36c9932f31cd5260a9709eb09c70983038101e701a5694d372321150f0b0705030113239f010101ce00270101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1223component_15Block61 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1231,1,false⟩],1233,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1223component_15Block60 hcut03 hcut04) (.cons rankEight1155Head1223component_15Block59 (.cons rankEight1155Head1223component_15Block58 (.nil))))))
      28 2382 0x9eb268d098602d6a1e5cca98701cdadf09498d144b9fadc889b40d2e4c1b1a73fa6c48addf115c6a1c0bb8d158cec83c9fb0cf6fac0a3bb05f0a0b4bed504a7d3c08be901fae091bfc70196b9d7a6914ee7addd8f23e994e4c115bf8cbca7079584948d0781f8d8fb02a0d79e8b029ad684ad01ad9adeed4eddce8339de9fcf1a9f9a810fdfc2e70889e2ef03dff1b70299f8875ffd8b5dfdad1dcaeb1dace111e08d0888e305f5af02d8a101cec7698d31971cd52709eb01b9001901db0129b9010100002791020009fd269f098602db9492c8838101d0a5d7f881e745b79da880cd41c98bc8a8e1409aaff4c2c715edd9988dcb15b3bad1c0ed0d8ecf8ebbad05fb8186c9c304afc584e98f01feab8298c10198cd81a8a74ff7c9eab924aadbdef715e6b785e107a292accb078ee3f9ed02a4e7c3dd029edbaaab01afd7dbeb4fedd8a53ac7f3f91acf9db70ffcaba10898c6d903e6dfd1029dfc8161acdd5fa9ab1e80fd1dace11280cb0897c506809902dd9701d1c16bab31f11cd52709fd01c2001901d80127900200050a910109ff26a1098602dbd9ded5e2ab01d0cfb8e6d4cd45c592f7c6ef41d69e9099cb40a79fb994ed15f28a85b39915b7dfe8b1cf0d919fd0858f05fc9a81bcc104b0b59ad78501fede80beeb0198ebcd8c8d5087ccfa9324b28088fd15eae6b8cb07a3cce89907909ac4cf02a5a29d9f029f94e7b901affaf7f978000501db01d3d2d31ad4c8bd0fffc58b089a98f303e7c19b029eb5ab61c09f5fbcb91e86ff1dace11284990899970681b302dddd01d1eb6bab31fb1cd52709ff3b001a01db01f10101000026b702000a8326a5098602dce4f6f1a0ff01d1a2fac3fa9945e0fe96d3b341f0c39ffb9f40c0fec2b9b915faebdffeb515c0aa9693930d96c0d398d305fecbf7a2bd04b295c6b2f101ffc3fd8bbf0199a8e4d3d950a7d399c724c0c8dd8915f3c59e9f07a6c1dfb5079387da9302a697d0a302a087e1d501b0c1b09575d798953aeb90871adf9ec91085f8df089dbda703e984af029fa7ff61e7a35fe2d51e93831dace1128bb5089cbb0683e702dee901d2bf6bab328f1cd5270a8301c1001901db0126b602000501db01e102000a8926ab098602deb5db9abefd01d2a09d8ff2cb468adf85a6994297faf7cddd40e7cd90b0ab1687fea7ef9f15cd99dae5b90d9eb297f5f9068296e7fbb704b4e687fcd30280dcf7febd019a84c7ff8b50d7dcc8d524d6b5db9b1680d3b6dd07aaf1929f0797abbab902a7c7dce902a1b498ff01b1ab84bf7b000501db018eac951aef9fdb108fc69d08a2b3f503eba98d02a0d3fd62a1e9609bff1ea5891dace112969f08a1b10687b502e0bb01d3bd6bab32ad1da3270a893b001a01db01e00102000025c502000a8b26ad098602defba7a89ea701d2c9fdfec5b14698d4d4ecbb42a58dbfbec740f4bcd582d1168caf9594ed15d1bef1d69b0da182d9bfdb0683afe2eeb504b5d69deac902818ff6a4e7019aa393e2f150e7dfd8af24ddda85a1168582e9c707acabcded0798e2859b02a882b6ab02a1edd68d01b1cea0cd0181000501d4019a8aef1af4cae11092e08708a4868f03ec8ad702a18da762b5ab60af8d1eab8b1dace11299ed08a3830688cf02e18101d3e76bab32b71da3270a8b3b001901d40125c402000501d401f302000a9126b3098601d3c7a0cabde346c2b5c3bfa142ccc5979185419b8ba2f9c31699c1dd85d715deaeb6a8c10da8f49e9d810686fad3c7af04b8a6dfb4ab0282a8f197e5019afef78ea35197e987bd24f3c783b3169291828507b0db80d7079d85e5c102a9b2c2f102a39a8db701b2b7f4f774000501d401bda6fd1b84cbf3109cadc508a8fcdd03eeafb502a2b9a562eff160e8b71ebd911dace112a4d708a7f9068c9d02e2d301d4e56bab32d51da3260a913b001a01d401f20102000024bf02000a9526b7098601d49ae2a7e3af46dea0e2cbe542e6eaa6f2d941b4eaac9e8f16a2a3b7d0f315e6f8e48a850dae95a1b0c50689acc9adab04ba878b909702838eede4b9019bbc8ed5ef51b7efa6f125828fd7bf169aefe7d907b3cff7f3079ff2fb8502aaa7f5f502a48d87d301b2fead937a000501d201d4e4b11b8fa1ff10a2e19908aca19103eff2c902a3abf96396f5618ed31ec9951dace112abf308ab9d068ed102e3df01d5b96bab32e91da3260a953b001a01d201be01000506ce010a9726b9098602e29ceffadaa301d4c4c396b69546ec96b2928742f3fceee3c316a6d4a4f6c115eb9dfafae70db0e5e2faa732000701d201baf7a0fe8d0283c1ec8ae3019bdadab9d551c7f2b6cb2589b481c5169f9f9ac307b58ab3c107a1a9c5e702aae2cfb702a4c6c4e101b3a1c9a175d798953be0c38b1b94cd8510a5fb8308adf3ab03f0d49302a3e5a363aab761a1e11ecf971dace112afc108acef068feb02e4a501d5e36bab32f31da3260a9779001901d20124a501010000000a9b26bd098602e3a8889698f701d59884f3dbe1478881d19ecb438ea1fec59716afb5ffc1dd15f3e8a8dcab0db686e68deb39000701d501bcd7ccd9f90284a7e8d7b7019c97f281a151e7f8d5ff2597fcd5d116a7fe809707b7ffaadd07a496dbab02abd882bb02a5b9befd01b3e881bd7897b5e33bf880bf1b9fa39110acaed708b197df03f297a702a4d7f763d1bb61c7fd1edb9b1dace112b6dd08b09306929f02e5b101d6b76bab33871da3260a9b79001901d50123f30101000022e502000aa726c9098602e6c9d0e8d4f301d792ca8bccc547dbc3aec49743dd91adea9316c9db8fa3b1168dc7b280f70dc5e9efc8b73c000701d501c1f8cfedbd0286d9debdb3019dcfb8d88552c88bb49b25c3d6d1f516c29ab19307c0de90b107acde9bf702aeb89bc702a892add101b5bbaa9139000501d501beb8db1bbfa5b510bfc9d308d2888d03f6e0e302add3d564c6c762bad11effa71dace112ccb10ca8c30699bb02e8d501d8b36bab33c31da3260aa73b001a01d501e40102000022cf02000aa926cb098602e78f9cf6b49d01d7bcaafa9fab47e9b8fe8ab943eaa3f5dafd16ce8bfcc8ff1691ecc8f1d90dc8bab1929908fca7e2e4f504c2e8e5dbb302878cdce3dd019dee84bbeb52d88ec3f525cafafbfb16c6c9e3fd07c298cbff07ae94e6d902aef2f58902a8cbeadf01b5dec69f7897b5e33cca97b51bc4d0bb10c2e3bd08d3dee303f7c2ad02ae8e9b64da8962cddf1f85a91dace112cfff0ca8c3069ad502e99b01d8dd6bab33cd1da3260aa909e109c70983038101e701a5694d372321150f0b070503011322ce010201d800350101000100
      (by decide) ⟨615, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1223component_15_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1231,1,false⟩],1233,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1237,1,false⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1223,1,false⟩],1231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1223component_15Block61 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H1_R2_H3_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1231,1,false)] 1233 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false),(1279,1,false)] 1281 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false)] 1281 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1223,1,false)] 1231 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1223component_15_closed hcut01 hcut02 hcut03 hcut04)
