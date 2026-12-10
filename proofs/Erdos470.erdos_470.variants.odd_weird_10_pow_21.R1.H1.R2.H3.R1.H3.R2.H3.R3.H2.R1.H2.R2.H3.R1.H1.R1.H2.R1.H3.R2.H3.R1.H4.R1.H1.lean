import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1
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
  private theorem rankEight1155Head1193component_15Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2368 0xee12b8d098613c3e0cfc29708f0a0a492b906c1a09ac0dd02fae08c869301e3a0879da57784ccf6fb368ddd939520bbb7f1f30ae992d0d10abd839dbb09d993a39b03bf8189e9039ddbe18901bfc9cdad70eabdb156000901b2018f9b870890a7df07000901b20194cee95dedf12cb1e11ea5891383850c8dc912000701b201ddaf02000801b2011a15a801118702000601b201ed2b99098613d3d19f95ab08f7bc99e6e506c6c5dfdcb902fd9488ccf701e4d8ebc7e177e5b29fbf36b9dcd49120d5eae5d70af1f8f79d0ac5c5d3ff09e184bedf03c1ecc6d503a0ac94f501c0e5b0c971c69cfd54000901b2019ca8db0896f5d307000901b20195c7d55dedf12cd5ed1ea5891392c10c97b512000701b201dee302000801b201ed01001a01b201f701000504b7010ef32b9f098613dbc9c6fef508fb8a94d0fb06c998c2aaa702feae86f0a901e5b59ddcff7895e4f3e136cfdcb4cf20e3849fc90af6ac8ac30ac9e6efa109e4fd8cc103c3a2a58b03a1d4aeeb01c1b3a29771f48ce355000901b001a2efc5089a9ccd07000a01b001848b5dedf12ce7f31ea589139a9f0c9cab11000701b001df010007038501210ef303001a01b001ef010008078701000ef92ba5098608fed88fbb9106cbeba4f89502ffc88593db01e691cff29d78c697c88336e5dc958d20f09dd9bb0afadf9de90ace888ac309e8f5daa303c4d883c103a2fcc8e101c28193e572a1fcc950000901d501a9b6af089dc3c707000901d50196c0c15dedf12cf9f91ea58913a1fd0ca1a112000701d501e09702000704ab010ef902001a01d501e701010000210a0104181818182b010301060d040210000000060d051717022b0202011d0d06140401102a000a10ed010f8b2bb709860989c1fff9d306d3e3cce1df038395fffdf101e8a6e6b1f779d7afc4e937a7dbb6c72197ea87910b87f8d7db0adaebdca937000601a701a6f596c301c3eae8cf73abcbfb0d000901a701bd8aed08a7b8b507000901a70197f5e35dedf12db08b1ea58913b9970f001401a7018b01001a01a701d101000607fe018d2bb90986098adbfe9d8506d4d4c2fbd90383c9aa89d701e8c5ccb98179e7c0b69f37af8681b1219c9d9ab70b89b4b3bd0adca1badf36000601aa01a7ad9f9501c484e3e973baf19d0d000901af01bfa2bb08a8c5b307000901af019889f55dedf12db68d1ea58913bbe10f00140488018d01001a01af01cf01000507f701bd02000f9d2bc909860994abf0b89506dbdbf4cba90386e3fae88701eabbfcf1d17ae8c7c1cf37e9dad88121bfb6b4e70b959291cd0ae7cfae8f3a000701ac019aba8503000701ac01d4bdb95c9ef28107000901ac01d0dfab08b1ada307000a01ac01ab855dedf12de69d1ea58913d0b10e001401ac019d01001a01ac01bc0100060482019f2bcb09860995c5eedbc706dccceae5a3038797a4f3ed01eadae2f8db7af8d8b38537f185a2eb21c3e9c88d0b96cdedaf0ae9858cc536000601ad01cdd7849704000601ad01c5eeb8d35cab80eb08000901ad01d2f6f908b2baa107000901ad0199bf975dedf12dec9f1ea58913d2fb0f001201ad01200f9f03001a01ad01b9010103000706bf01a102000fb52be1098606e6a6ff82e1038bcbf3f5cf01edadc5c6c97caa9292d738c1d9d9f921f49c9caf0ba6dedee50af8d49b9734000601a901d2f1b3dd04000701a9018c83f15db0a3f907000901a901eafad308bec98b07000a01a9019cdd5dedf12eaeb51ea58913efa90e001401a901b501001a01a901a001000506b9019b02000fbb2be7098606e8f9e1d0cf038ce5f2998101ee89f7dbe77cdac4e6f938d7d9bab72281b5d6a10bab91f28b0afcf5b6b934000601a601d4a7929304000601a601c8d9f5bf5dd4d0b708000901a601f1c1bd08c1f08507000901a6019bd9935dedf12ec0bb1ea58913f7870f001401a601bb01001a01a6019a01000508e7010fc32bef098606ecbdbab8b7038eb39ac89901ef858ff88f7d9b88acd138f583e5df229382a3b90bb180e1930b82ccb09131000601a001d699badb029aa7c0f101c9c1e2a75e858bdf12000501a001d585f310fa9ff508c6a3fd03d5a5b50f000601a001a9db5dedf12ed8c31ea5891481af0e001201a0011f0fc303001a01a0019101010000000fc92bf50986038fcd98ebcb01efe1c28dad7dcbbb80f3398b83c69d22a09bddab0bb5b3f4b90b86edcbb331000601a301d7cf9991029afca8d701ca8fd3f55ea9b89d12000501a301dce0e51180e6df08c9caf703d6b2b30f000501a3019ce6915dedf12eeac91ea58914898d0f001401a301c901001a01a3018b01010000108702000fcd2bf909860390b3ed839701f09f8e9bc17debdce3df3999d8dbf122a98283f70bb8ababfd0b89d9889f34000601a701d8c8adb5029bc581d301cac3caa95ec1d5f112000501a701e3aed9118595fb08cbe4f303d7ab9f0f000601a7018eb55dedf12ef6cd1ea589148ea10e001401a701cd01001a01a701860102000001070081108502000fcf2bfb09860390e7978efd01f0bdf4a2cb7dfbedd59539a183a6db22adb5979d0bb9e787df0b8b8ee6d538000701a30184f7c7029be9ae9101caddc5c35ecde4db11000501a301e6d5d31187adc908ccf1f103d7e7d50f000601a301a2c75dedf12efccf1ea5891490eb0e001401a301cf01001a01a3018401020000108102000fd32bff09860391cdeba6c901f0fbc0b0df7e9c8fb88139afd8bcaf22b69bbde90bbcdebfa30b8dfaa3c1340006019d01d9fe8beb029cb2878d01cb91bbf75ee682af120005019d01eda3c7118bdce508cf8bed03d8e0c10f0005019d019dcaeb5dedf12f88d31ea5891495ff0f0012019d011e0fd3030019019d011080020005019d01f902000fdb2c87098601f1f6d8cd877edcd2fdd939cd82e7d722c7e88b810bc2cdaeab0b93d19d99280006019701dbf0b4b3029dc3b98501cbf9a8df5f96bdd738bb8cfd19fabfaf1194bb9d08d3bfe503dad2992600060197019bb35dedf12fa0db1ea58914a0a70e000a019701d3bd6ee332ad1e9b1d0fdb0b001a019701f8010200000ff302000fe12c8d09867f8d85d1fb39e382c89522d581c4f30bc780c1d10b97f2b8bb06cef6c2d303dda692e9029eb0bebf01ccc79aad5fbaea9538bb8cfd1a84b49d119b828708d6e6df03dc87bb0299c9d3019ed7e95dedf12fb2e11ea58914a8850c81ed0687b502e0bb01ecaf6ee3419f1e9b1c0fe10a8909a90983038101e701a5694d372321150f0b07050301130ff20102019a003f0101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1791,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block0 (.nil))
      22 1829 0xe892ab509861f8495eff5f912cfa6dce0af08bba8effda1069ab7c9cae502e98dcfff8b01d8d4fce5ed71bee5f8b333cb8bb6dd1ef9eda0eb0aa8cf8af909fec6e2f3099faaaed303aa97cbd1038ab8e4f101b6d3a0b56bc9d5d95c000909bb01b383c503000d01de018dd8d1548cfb2aa98912969f0c000a07e401d3bd02000801e1018901001901e101128901010000060401010309019f0a050702060c1e0f0702180005069501020f01161a0b0d18170b0e0512020e000c07dd01932abf098612dcc4c9e5d508c1aae7ae9b069eec98ccc702eb8ea2ba8901d9eefb899f728fbaafc133efe0acef1f8fed81a90aaff9d5e30a85d3bb8109a5f3b0a103acc6beab038cd1908b01b7d588b76c96908338d4dddd58000501b501ba82a503000d01b5018ebdab5dedf12ac7931ea589129ebf0c81ed068a9502e0bb01d49d1b000801b5019301001a01b501f901000509bb01e702000e9f2acb098612ecb599b8e908c8c6dd82c706a491dde8a302edc29f80ed01dba7dfb3db72f09fd885349bdfedeb1faa9ff58d0ab8dffcaf0a8e95f1c509ade4cbe503afb1fb97038fa1c3f701b8f0ebd36cf1efcf3984e5915c000501b601c78ff903000d01b6018fb6975dedf12aeb9f1ea58912adfb0c81ed068fa902e0bb01d5d11b000801b6019f01001a01b601e6010203000801b601a72ad3098612f780a3f0a108cdaed6908f06a7d5b6d08b02ef8fc7b08501dca2f7d08373b0e39ddd34b98a99931fbbecc2a50abeceebb70a93eceb9d09b385b3bd03b1a4a3df039181e6bf01b9d8d8bb6daf84d739a4ea8958000501b601cfeeb103000d01b6019086df5dedf12b83a71ea58912b8a30c81ed0692e102e0bb01d6c91b000801b601a701001a01b601d90101000001070081000eb72ae30986138c96b8df9108d6fec8ab9f06aedce89fdb02f2aa988eb501de99a888d374b1eaa98d34f3deefe31fdf85dcd50acaacc9c70a9f9adecd09bdc782ed03b588f4ef0394c2abcf01bba8b28b6ea9aee739e4f3f963000501e201e1aba103000d01e20191a7ef5dedf12bb3b71ea58912ccf30c81ed0699d102e0bb01d8b91b000801e201b701001a01e201c1010100000d100d1f2b020318170102020805020610000000730401051210091008130202013011060101122c000b01da01c52af10986139ed9eb809308dfb4bca2fd06b4f3a3d5b102f591bee0ff01dff0f2ba9975a2e0c38735a788fbc91ffdebe3df0ad4cecbf50aa992f3c709c6e0b8a703b8b0fbed0397cae88d01bcde90c16f94b3d53a9cfccb58000501da01f0d0c303000e01da01b4ed5dedf12bddc51ea58912def90e000b01da018b01000801da01c501001a01da01ad010100000215150e130b0a03240c0b0e0c00000003151818180f06210d02030c0c22000d01de01cb2af7098613a6d292e9dd08e382b78d9306b7c686a39f02f6abbd84b101e0cda4cfb775d39397a935bd88dc87208b859dd10ad981df9b0aadb48ee909cad9868903b9e6daa30398f3828301bdac828f6fc2a3bb54000901de01f797ad03000d01de0192f1a35dedf12befcb1ea58912e6d70f000a01de01dae502000801de01cb01001a01de01a5010100004502011c142c0202181402041003030110000000360c012311010c1a0a03152e02010e28000a05d5010ecf2afb098613abf7d885b908e5b6b3d3f706b9a7f2d79302f792919bfd01e18af0ddcb75f3b4fa9535cbddf1db2093ebc49d0adbf996df0ab09fcbd509cda9b9f503badfeec70399e393a701bddff8c36fe0edff55000901b501fbc6c903000e01b50199c75dedf12bfbcf1ea58912ebeb0e000b01b501a101000801b501cf01001a01b5019f01000502e7019d02000ed12afd098613aecabad3a708e6d0b1f7a906ba98e8f18d02f7c5bba7e301e1a9d6e4d57683c5ebcb35d388bcc520989ed7c30addb4f2c10ab1d5aa8b09ced1d3eb03bb9cb8d9039a9b9bf901bdf9f3dd6ff093a158000801b2010ffdde970888b8db08000a01b201add95dedf12c81d11ea58912eeb50c81ed11000801b201bf01000801b201d101001a01b2019c01000502e7010ed52b81098613b3efffef8308e984aebe8d06bbfad5a58102f8ac8fbfaf01e1e7a2f2e976a3e7ceb735e1ddd29920a184fe8f0ae0acaa850ab4c0e6f709d1a287d703bc95ccfd039b8bad9d01beadea91708edde555000901b501828db30889d9eb07000a01b501d5fd5dedf12c8dd51ea58912f3c90c83dd11000701b501dbfb02000801b501d501001a01b5019701010000119502000ed72b83098613b6c2e2bcf108ea9eace1bf06bcebcbbefb02f8dfb9cb9501e28688f9f376b3f8bfed35e9889d8320a5b891b50ae1e885e70ab5f6c5ad09d2caa1cd03bcd2978f039bc3b5ef01bec7e5ab709e838738bb8cfd19d585f31084a581088ae6e903d5a5b50299c9d30193ea8f5dedf12c93d71ea58912f6930c85af0687b502e0bb01dc996ee332ad1e9b210ed70a8909a90983038101e701a5694d372321150f0b07050301131194010201b800290101000100
      (by decide) ⟨895, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block1 (.nil))
      32 2151 0x103304012f01181503050b05010101011011000b14b3019d29c909861d95fcc596cd11c0b18ff3fb07faadcd869505eae5dad1a902d3b9ef828701cbd5f5e7d16ad7d68bcf30bf8fee811d8ca38ee709d9b6afcd09b1f0f88f42000601b00190d0a88501debcd7e36da1c58d399de1931fe48cc50fcdf7cb19000e01b0019985548cfb27e49d17efab0b001401b0019d01001a01b001d701000611a401a129cd09861d9ee5e39a9111c5d6d58fd707fce1c9ccf905ecc7c7859d02d4a0c399d301cc93c1f5e56af7f7eebb30cde583d51d9589b5b309dcade79109b4dcb4fb42000601b30191c9bca901f0f8f0ff09000501b301af88cf1feddae90fd2d3e70b000e01b301c1a9548cfb27f0a117f6c70b001401b301a101001a01b301cf01000502e301cb02000da329cf09861da39ab29bf311c8a9b7ddc507fdfbc7f0ab05edb8bd9f9702d4d3eda5b901ccb2a7fcef6b8888dff130d58fcebf1d99bcc8d909dde9c2f309b69293b146000601b001928686bb01f19d9dbd09000501b001b7dcad1ff2c1fb0fd581f50b000d01b00185d5bb548cfb27f6a317fa950c001401b001a301001a01b001ca0100060d8c01ad29d909861db9a1bda4dd11d5c7a4e2eb0883fdbfa1a505f1ed8ca0f902d6d4bfe0b701cdcca6a0a16bd8dd96ff30f9e4c4d11dafbca99709e5948ddd09bd9eebbf42000601b30194b4f99501f2d2fbf378fed2d539e2ff83208ac5d50fe0e8bb19000d01b30186ba95548cfb2894ad188c9b0c001201b601200dad03001a01b601b501010000139d02000db929e509861dd3dd97afa911e5b7f4b5ff088b99b4f5d105f792d1bcd502d988bca79b01cf858acadd6cb9c2bfc331a5e485cd1dc9ef9cfb09edfab4a909c5e1a2834c000701b601a0b68101e293d3c708000501b60196f5b720a7b0c10feefd8f0b000e01b601b3815dedf128b8b908001a01b601b901001a01b6019c01020000139902000dbb29e709861dd891e6b18b11e88ad783ed088cb3b3998305f883c7d6cf02d9bbe6b38101cfa3f0d1e76cc9d3b0f931ad8ed0b71dcea2b0a109efb6908b09c79780b94c000601ca0197dd809301e2b5a5c509000501ca019fc99520ac97d30ff1ab9d0b000d01ca0187c7935dedf128bebb09001a01ca01bb01001a01ca019801020000343c072b05190608160705010c1200070bee01138502000dc529f109861dee98f1b9f511f5a8c489930892b5aac9fd05fcb896d8b102dbbcb8edff01d0bdeef5996d9aa7e88731d1e3c6c91de4a290df09f6e0daf509cea3d8c706cef6c2d3039a8bf2ed01e3ddbfbb78fed2d53acaebeb20c49bad0ffd91e366000e01bb01abed5dedf128dcc51ea5890b001707a601c501001901bb01138402000505ee01f502000dcd29f909861dffebadc0fd11fff3cec0cb08979da3d7c505fffbefc09902dd89e19d9701d1b98791c16ddaebaddf31ef8df1f11df5eeddf709fccfc9fd09d3fad29f08f7f4a4ff039bfe9bb502fda6e1d501b0c8b0a970ae87bd5e000901bc0186ca9b03000d01bc0188fcb55dedf128f4cd09001a01bc01cd01001a01bc01f4010203000801bc01d329ff09861e8d899ac6a31287ebf6aa95089aeb9ec1db0682ced28e8702dea3dfc0c901d295b9a6df6e8b9e828132858dd2af1e838897e90a8182dda309d89bedc108fbecf2e1039db3f9eb02fecefbcb01b196a1f770dfcfe35a000901bc018dd4c503000e01bc01b8eb5dedf12986d308001a01bc01d301001a01bc01e90101000001070081000dd92a8509861e9aa787cbc9128fe49e93df089eb999abf10685a1b4dbf502dfbddde3fb01d2f1ebbbfd6ebbd0d6a3329b8db2ed1e90a1d1db0a85b5f0c909dcbd88e308ffe5c0c3039ee9d8a102fff795c101b1e493c57191988965000901bb0194deef03000d01bb0189f5a15dedf12998d909001a01bb01d901001a01bb01dd0101000012d302000ddf2a8b09861ea7c4f4d0ef1297dcc5fda908a2879496870687f497a9e302e0d7dc87ad01d3ce9dd19b6eec83aac532b18d93ab1e9dbb8bcd0a89e983ef09e0dea4850983de8ea503a09fb6d703819fafb701b2b2859371c2e0af64000801bb01109be99904000d01bb018ab1d75dedf129aadf1ea5890c001501b801220ddf03001a01b801d20102000012b302000df12a9d09861ecf9ebbe0e112afc5bdba8708acf184d4c9068fecbf93ad02e4a5d6f1c301d5e3b490f56ffd9ba7ab32f38cb4e51ec587b9a30a9782bde109edc1f5eb098fc7f7cb03a4c0d1f9038597fd9901b49bd9fd6a9296c164001901b5018be6f9548cfb29e0f109001701b501f101001a01b501b201020000000df72aa309861edcbca8e68712b7bde5a3d108b0beffbedf0692bfa1e19b02e5bfd594f501d6bfe6a69370adcdfbcd33898c95a31ed2a0f3950a9bb5d18709f1e3918d0993c0c5ad03a5f6b0af0386c0978f01b4e9cbcb6ac086a761001a01b501a3af548cfb29f2f708001701b501f701001a01b501a70100050394010dfb2aa709861ee5a5c6e9cb12bce3aabfad08b2f2fc85c30694a18e958f02e6a6a9acc101d6fdb2b4a770cdefdeb93397e1aaf71edb8799e10a9ead88cb09f4cecdf9099690f99903a6efc4d30387b0a8b301b59dc1ff6aded0eb5b001a01df01cbd3548cfb29fefb08001701df01fb01001a01df01a1010100000f0312061c1405110117160715010e000000011d1602181007013003100103020e26000a01bc010dfd2aa909861ee9da95ebad12bfb68d8d9b08b48cfaa8f506959284af8902e6d9d3b8a701d79c98bbb170de80cfef339f8bf5e11edfbaad870a9fe8e4ad09f684acaf0997b9938f03a7ac8ee50387e8b18501b5b7bd996aedf68d38bb8cfd19d585f30fb383c50888b8db03d5a5b50299c9d3018cdfe5548cfb2a84fd12969f0c81ed0687b502e0bb01d3bd6ee332ad1e9b210dfd0a8909a90983038101e701a5694d372321150f0b0705030113129d010101b200370101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block2 (.nil))
      25 1972 0xcc128ed09861bcb8892c5b110c6d1d7f6b70be9a887f99507c3829caa9905c29b9da7bd02c180dee3b301c0cd9fa28564f1cdaa9b2dede8fbf51bc1f297930995fbb2b108f0c980db089bf68ebb02faedd5c902ded284e901d2b19cbf67a9c5f162000501ba0187848903001001ba017dfac9548cfb25cfc116c9a70c000701ba019ce102000b01ba01c101001a01ba01c301010000000cc728f309861bd8a5ffcad710cec9ffe0810beefdffe99307c6d09794af05c4edfff5ab02c29add86e501c1a9d1b7a365a1fffebd2e83e8dcb31bcf8bd185099aaec5d708f4ea9bfd089feedc9d02fca3b3ff02dffa9edf01d39692b967db8e9767000501e80195b9bf03001101e801b6ff548cfb25e1c716d4910b000801e801a701000b01e801c701001a01e801b10101000021032f0104140f0519011a0606010b1400051401070d030107111e13100701281c0301011011000b069c01c928f509861bdcdaceccb910d19ce2adef0bf0effd8ebd07c7ea95b7e105c5def68fa502c2ce8792cb01c1c8b7bead65b290eff32e8b93a79d1bd3bee4ab099beaa1b908f69ffab308a196f69302fcdffe9102e0b2a7b101d3b7e4b767ebd0f960000501bd019aa0d103001101bd01cb91548cfb25e7c916d7df0b000701bd019ee902000b01bd01c901001a01bd01ab01000502f701a102000ccd28f909861be5c3eccffd10d6c2a7c9cb0bf4d3f7d99107ca9e91fec505c7c0e2c39902c3b4dbaa9701c28683ccc165d2b2d2df2e99e8bcf11bdca58af7099ee1d8fd08f98bb79f08a3e7a9ff02fdd992b502e1a2b8d501d3fb88b3688cd6bd64000501ba01a3eef503001001ba017ef3b5548cfb25f3cd16defb0c000701ba019fed02000b01ba01cd01001a01ba01a00100050cac010cd328ff09861bf2e1d9d5a310debacfb3950bfaa9efc98f07cdec8ce8db05ca93c5918702c4ced9cdc901c2e2b5e1df6682e5a7812eafe89daf1be9bec4e909a394eca308fdacd2c108a7dff7e102ff8ef0eb02e2cad2cb01d4dffead68be9ee361000501d501b2a4ab03001101d501afeb548cfb2685d316e9e50b000801d501b301000b01d501d301001a01d5018f010100001503020f091c140b0c01121e041202011016000701d101158b02000cd5298109861bf796a8d78510e18db281830bfc9beceeb907cf868b8c8d05cb84bbab8102c58283d9af01c3819be8e96692f698b72eb792e8991bedf1d88f09a4d0c88508fee2b0f708a98891d702ffcbbafd02e382db9d01d581d0ab68cee1c565000501d001b78bbd03001001d0017fc3fd548cfb268bd516edb30c000701d101a1f502000b01d101d501001901d101158a010200000c04230d141b090f1916020112000b069a010cdb298709861c84b495dcab10e985d9eacd0c81f1e4deb707d2d485f6a305cdd79df8ef02c69c81fce101c3ddcdfe8766c3a8ecd92ecd92c8d71bfb8b928109a983dbab098383cc9908ad80dfb903818199b302e4aaf59301d5e6c6a56980a9eb61000501c201c5c0f303001201c20180b3548cfb269ddb16f89d0b000701c201a3bb02000b01c201db01001a01c201f9010103000602fa0114df02000ce5299109861c9abba0e59510f6a3c6eff30c8babd7998907d8d5fda79d05d28becfad102c89cd4b7df01c4f7cca1b96793fda3e72ef1e7bee91c918af2bf09b0aea695098a90a4a708b3c9e1870383b08c8d02e6c3a0ad01d78ee09b69d2f7d538bb8cfd1eddc4cd6d001101b80180e58d548cfb26bbe5178aa30c000701b801a68502000901b801220ce503001a01b801de0102000014ad02000cf929a509861cc6c9b6f6e91190dfa0fabf07e4d9ec899105daf58afe9502cc9df9addb01c7abc8e89d68b5a692832fbb91ab8d1cbd8ab3bb09bf83bbe90998a9d4c308c0dbe4a303888df1c102eaf3f6e101d9df94876af893a964000501b9018dcc8103001201b901aec1548cfb26f7f917aeaf0b000701b901ab9902000b01b901f901001a01b901ac0102000001070081000cff29ab09861cd3e7a3fc8f1198d7c8e48907e8a7e6f3a705ddc7edcc8302cdb7f7d18d01c887fafdbb68e5d8e6a52fd1918bcb1ccaa3edad09c3b6cf8f099ccaefe508c4d4b2850389c3cff702ec9c90d701dac48a816ba9dbcf65000501e1019c81b703001101e10182eaf7548cfb2789ff17b9990c000701e101acdf02000a01e1010cff02001a01e1019d01010000100802182307060610010127090302070c0112000000160101123c130523030a15040c28000a02f4010d8329af09861cdcd0c1ffd3119dfd8dffe507eadbe3ba8b05dfa9d9fff702ce9ecbe8d901c8c5c78bcf6985fac9912fdfe6a19f1cd38a93f909c6ae86d3099fb6acd108c7a4e5f1038abce49b02ed8ca1fb01db87adfd6bcae1935b000501b801a5cfdb03001201b801939b548cfb27968317c0b50b000701b801ade302000b01b8018301001a01b8019301010000148f02000d8529b109861ce1859181b511a0cff0cdd307ebf5e1ddbd05e09ad099f102ced1f5f4bf01c8e4ad92d969968bbac72fe790ec891cd7bda79f09c7e9e2b509a0ec8b8708c8ccffe7038af9aead02edc4aacd01dba8fffb6bdba3f538bb8cfd1faab6ed0fb383c50888b8db03d5a5b50299c9d30183a7ad548cfb279c8517c4830c81ed0687b503aea501d3bd6ee332ad1e9b210d850a8909a90983038101e701a5694d372321150f0b0705030113148e010201bb002b0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block3 (.nil))
      29 2237 0x1000601d5011a84c8aef5f70fcfc582c6e10b949f81e9b3078cf0e9f1cf059ac1d697cb03dc8aaba39102aefaf8d0c5029dd380aed701b5e3aee3c30181ebc5fdf93c00050199013ccbe4f6c1050061019401260be703001a02fb01fd010c87024e8dd98ce1e50be7289309865f9bd5ba9d2ba3ecd4d319fbf4b2e508d3fc90f708b0d6e7dd2a000601e701e5c7cd9f04000601e7018de9eddb47c1c2d320c0d8bd13c0b58b0a9bd2d514000501e701ca88fd76f09f6e82ff23c0e71ea58915a6f112000701e7019d9502000601e701831e9b1b0be706001901e7010bfe01030000060d051607120105131304011811071503011219000a06c4010bf3289f09861a9f848980c30fdfb5d299f50b9fcaf1c9af07948cdfc5fb059fe79bb3a703dfeea5ede502b1aef597a9029ff5b0a8a301b79c938dff0182efc4c0ed5ffcbae2e12bcfec95cf1a96a7a6c908dce2b7c308b9999ea15b000601c801e8b38a8b04000601c8019ababb9704000901c801d49ee70aa683f907000501c801ccd8c177e98b6ef2eb23e4f31ea58915bcc512000701c801a0b902000601c801bf1e9b250bf306001a01c801cd0101000017af02000bfb28a709861ab0d6c587cb0fea80dcd1ad0ba792e6ded70798f4d8d3c305a3aaf49b8f03e2b0f7ca9d02b2fc9dc6c102a1b6faf9ab01b897abaaa760bcfea8b92bed96c0f71aa7f3f3e108e2d1a6cb08bef097f95e000601c501eaa5b2d304000601c5019ba2a7ff04000901c501e1bacf0aacfa9107000501c501ceb89978b9d36fbdb323fcfb1ea58915cafd12000701c501a2d102000501c5013be71e9b240bfb07001a01c5010507f101000c8728b309861acb929f92970ff9f1aca4c10bb2bed6bed307a090cea7ef05a8d0b9b6eb03e694f294f102b5b09a8da502a3d9aaf2f701b9d08fd4e3619de3d0fd2c999681f31ac2a6e7c508ebb7cd9708c7b2cebd56000601c601ed90efbf04000601c6019cbe8b9b04000901c601f5a4ab0ab7abb507000501c601d187dd79b2bf70ad9f24a1871ea58915e0d112000701c601a5f502000601c601a31e9b240c8706001901c6011781010100000107008116ed02000c8d28b909861ad8b08c97bd1081e9d48e8b0bb894ceaed107a3dec9928505aba39c84d903e886efba9b02b6ca98b0d701baacc1ea8161ce96a59f2caf95e2b11acfc0a1b708efeae0bd08cbd3e9df5d000601e501eec6cdf504000701e5018bfce903000801e50113ff99990abcc48708000501e501d2afbf79eef570e59524b38d1ea58915ebbb12000701e501a7c702000601e501c11e9b230c8d06001a01e501ec010200000e32180b0d180413010d08040c0000000401010316190707037938190c22000b09b8019128bd09861ae199aa9b8110878f99a9e70bbbf8c8f9a507a692c5d8e905ad8588b8cd03e9a898a8b702b7b0ecc8a301baea8df89561eeb8888b2cbdeaf8851ad8a6c88308f2e2988108cebfa6cb4e000601bf01efbfe29904000601bf019dbff39d04000901bf0185e78d0abfff9307000501bf01d39fab7a9799718ab924bf911ea58915f2d712000701bf01a8d302000601bf01d51e9b230c9106001a01bf01dd01000509b3010c9728c309861aeeb797a0a7108f87c193b10bc1cec0e9a307a9e0c0c2ff05afd7eb86bb03eb9a95cde102b8caeaebd501bbc6c08db3629eeadcad2cd3ead8c31ae5c081f508f795aba708d2e0c1ed4f000601c201f0f5c0cf04000601c20192aac6cb04000901c2018fdbfb09e0da8507000501c201d4c78d7ad3cf71c2af24d1971ea58915fdc112000701c201aaa502000501c2013cf31e9b230c9707001a01c201c90101000016af02000c9f28cb09861b8089d3a7af1099d2cbcae90bc996b5fecb07aec8b9d0c705b39bc3eea303eddce7aa9902ba98939aed01bcc1d8a9db62dfaea2852cf19583eb1af78ccf8d08fd849aaf08d8b7bbc558000601d201f2e7e99704000701d2018ad5b303000901d2019cf7e309e78e9d07000501d201d6a6e57ba497728cf724e99f1ea589168bf912000701d201acbd02000601d2019b1e9b230c9f06001a01d201ae01020000061811280f0b2401040f04020c12000904e20116a102000ca328cf09861b88f2f1aaf3109ef890e6c50bccfab0c99f07b0fcb697ab05b4fdb0a29702bafee7b2b901bcffa4b7ef62ffd084f12cffea99bf1afff2f5d908fffbd1f308dba2f8b106cef6c2d302f3e0fdbb029aa7c0f10193badce74cff91d928aa9bc714a3c5d709eaa8a90591819702d796d17bccbb6edfe924f5a31ea5891693950188000701bd01adc902000601bd01af1e9b220ca306001a01bd01a001020000168702000cab28d709861b9ac5adb1fb10a9c39b9dfd0bd4c2a5dec707b5e4afa4f305b8c18989ff02bccc8fe1d101bdfabcd49763c093cac92d9d94c4e71b91bfc2f10985eac0fb08e0f9f289088dbbf1a902f5d3a68302d9e9a5e301cfbf96d565f3e7bb6a000501bd01b88f8903001101bd019d83548cfb258dab16a1cd0b000701bd01afe102000601bd01d71e9b220cab06001901bd0116860102000015fb02000caf28db09861ba3aecbb5bf10aee8e0b9d90bd8a6a0a99b07b898abebd705baa2f5bdf302bdb2e3f99d01beb888e2ab63e0b5adb52dabe9dabb1b9aa5e9bd0988e1f8bf08e3e5aef508908ca59502f6ccbaa702dad9b78701d082bad16694ecff38bb8cfd1fc2a7f573001001e6017cc5a7548cfb2599af16a8e90c000701e601b0ed02000501e6013deb1e9b220caf07001a01e601fa010200002428161309180f09030b050302010e00000063130111081204021e120312031812071028000a01c1010cbd28e909861bc29ef4c1ed10c1ac92dadb0be5c48daec107c0ce9fe3b505c0b9b0f3c902c09a8acbe701c08fd393f164d1abc7af2ddf93e6a11bb98bf0c7099383faed08edddc3ef0899a5dacf02f9f4c1a502dde1f3c501d1edf8c36788c0ad38bb8cfd1dfdb5e50fb383c50888b8db03d5a5b50299c9d37dd2a5548cfb25c3bd16c28b0c81ed0687b5039bdd01d3bd6ee332ad1e9b220cbd0a8909a90983038101e701a5694d372321150f0b070503011315cf010101b700310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block4 (.nil))
      21 2812 0x1a97020004000601ce0119809decc0fb0f8091f4a6fd0adbc3d389c706e8e59dcbf318000601b60103c996c6aded06000601b0010292a790cedb06000601aa017cd7cdafb505006501a501250bab03001a0389019601000503890180d9c5c2f10bab27d70986058085fc8cff02a2f789eed101aec7b98f975bb7daefc929c7ef8fe718f7f5eff108a7fccffb08868ad78902d7ae9d8302bde4fce301ce8291b545000501e401c7b2c71f9bbce911aadf9f098a99c104bae48f02bcfba972948369d3e3228cab1ea58914bacd26000701e4018ce102000601e401d71e9b1e0bab06001a0389018b010400001e041502032e14060e061e061012000b09b4011a8d020004000601ce011984d2bbc2dd0f82e4d6f4eb0addb5d0aef106e9ff9befa518000601b60103c9e79ae4fb06000601b0010292d7c3a2fd06000601aa017cedcd8ff305006501a5012501001b01a5011a8c010d9d024b8df7b2c8970bad27d909860580f6f2a6f902a3aab3fab701aee69f96a15bc7ebe0ff29cf99dad118fca9839708a9b8abdd0887c0b5bf02d7eae79502be9d85b501cea6bdf34c000501ec01d2cdf11fa0fddf11ade6d9098be6c704bbc8e902bdb39f72a89569e6b52292ad1ea58914be9b26000701ec018da702000601ec01e11e9b1e0bad06001901ec010d8601040000192b23230818090906010a11000a06af010601dd011991f0a8c8830f8adcfedeb50ae38bc89eef06edcd96d9bb18000601c50103cbd9988aa506000601bf010293e8db9fe306000601b9017dafccb1ad05000501b4013ac0f0b99505001401af0107becfde81050005039a014c01a501280bb303001a039a01ed010cf9024bb5d0f9d8890bb327df09860583c9d4f4e702a4c4b29de901afc2d1abbf5bf89eb5a129e599bb8f1989c2bd8908adebbf83088be1d0e102d9a0c5cb02bfc59fab01cf93c3ad78fed2d53ff49fef1fb1c0c111b6fd870990cdd904bdf6f702bedb8172e4cb6a9eab22a4b31ea58914c98576000701f5018ef902000501f50138ff1e9b1e0bb307001a039a01f6010300001410150101192f01160b11170c12000d0d990119b1020004000601dd0119acac82d2cf0f9acdceb1c90aeeb7b7feeb06f4e98cade718000601c50103cfbd92d4f906000601bf0102968b8b99af06000601b9017eb3caf4a105000501b4013afebcc7a905001401af0107c6c0f9c50500050395014c01a501280bbf03001a03ce01b0010cdb024c858487f7ed0bbf27eb09860588ef9a90c302a6f8aee4cd01b0fbb5d5fb5cd983dde52a9198fc8b19a3f5b0ed08b6d1e5cf0894a487a502dc8c82b702c295d39701d0edcea178fed2d540b7c3eb1fd2c68511c9a9e3099a9bfd04c2d39302c1aac573ddb76b8e9722c8bf1ea58914ded976000702a901929d02000602a901bb1e9b1e0bbf06001a03cf01d8010400000e07031805110d07170b2c0216010e14000a03dd010602960119c2b38ddbb90fa7ebbbb6ef0af7f1aab9bd06faeb83dee118000601fe0103d2d0b8e8bf06000601f8010297fd88bed906000601f2017fa1c9d6d705000501ed013bb1e6d38f05001401e80107cd89fb9305000503dd010a01de010503dd010601d901c2cee5b704000703dd01999ff503000501ca0178fed2d55fca9ff958bb8b990c00050a84018be49d40efccbd38bb8cfd3288b5a72eab928728aa9bc717003501a6013501001b01a6011981010cc1024cc799a992ab0bc927f50986058da3e992a502a8f9819fcb01b295b3f9ad5da9d894f32ab5edf29d19b9f591ab08bdfcb0b9089bb0dfb302debaf59102c4adfeb101d2a3acd7018b81b695468be49d1fee8ad3138eece50a81d7bb610006029701c29374c2916bebb122e6c91ea58914f0df11000702970194fb020006029701ed1e9b1e0bc906001a03bd01c00103000027170147100d0903050102010c00000001060101150614010c0804610c22000a0fc3010601f60119c6e7dcdd9b0faabe9e84dd0af9e3a7dee706fc8582829318000601de0103d3a18d9fcd06000601d8010298adbb92fb06000601d2017fb7c9b79505000501cd013bbc88d5bd05001401c80107ceb2958905000506a7010a01be010506a7010601b901c2f0b7b504000606a70196b39b8f04000501aa0178fed2d504003901a6012d0bcb03001a02f501f701000502f501d4b79697d10bcb27f70986058e94dfac9f02a9acababb101b2b49a80b75db9e986a92abd98bd8719bea8a4d108bfb88c9b089ce6bde902def7bfa302c4e6878301d2c7d995018b99b9ef4697f3871ff3cbc9139293df0a83b5815a000501cf01c3fa8974d6a36bfe8322eccb1ea58914f4ad12000701cf0195c102000501cf0139f71e9b1e0bcb07001a02ef01bb010300000006000601d40119cfd0fae0df0fafe3e3a0b90afdc7a2a9bb06feb8fec8f7058ff6cbe09303d4c2b68de924000601b00102998ea0bbbf06000601aa017fe3c8f89105000501a5013bd0ccda9905006101a001260bcf03001a03be01e5010cbd024ceef2f0a29d0bcf27fb098602aa92ffc2fd01b2f1e68ecb5dda8ae9952acbedd2db19c78ecb9d08c2afc3df089fd1fad502dff0d3c702c5d698a701d390b291018bc9c1a346b090db1ffecdb51398e1d30a86f08d5a0005029e01c4e9f574fec76ca3a722f8cf1ea58914fbc9120007029e0196cd020006029e018b1e9b1d0bcf06001a03be01b201030000100603180f0914040b0d0413190c0c0115000606b1010107008104000506ab01dd020003000602820119d485c9e2c10fb2b6c5eea70affb99fcee506ffd2fceca90590e7c1fa8d03d5938ac4f724000601de010299bed38fe106000601d8017ff9c8d8cf05000501d3013bdaeedcc705001401ce0107d2aae2eb050005039c010a01c401050397010601bf01c3d5adaf01a9b1a6f70197818cdd0e000501b00178fed2d5608cab8158f8a0a14cff91d910003901a001300bd103001a02f301dc010caf024cfc90dda7c30bd127fd098602aac6a9cee301b390cc95d55dea9bdacb2ad3989dc519cbc1dec308c3eb9fc108a187d98b02e0ad9dd902c68ea0f901d3b4decf018be1c4fd46bc9fc520848eab139c88cd0a88cdd35a000501d301c5a1eb7592d96cb5f922fed11ea58914ff9712000701d301979302000601d301951e9b1d0bd106001a02f301ae0104000018cb020009000601d50119dceee7e6850fb7dc8b8a830b839d9a99b9078286f9b38d0592c9aeae8103d6b4b3b39324000601b101029a9fb8b8a506000601ab010180a5c899cb06000501a5013befb2e1a305006101a001260bd503001a038b01ca010cab024d96ccb7b28f0bd52881098602abacfde6af01b3ce98a3e95e8abdbdb72ae1edb39919d4a8858f08c6e2d78508a3f395f736000601eb01e1a6b1fd04000701eb0191ccb146d4bd99208f909713a2d6c10a8c88df13000501eb01c691d775bafd6cdb9d238ad51ea5891586b312000701eb01989f02000601eb01a91e9b1d0bd506001a038501a5010400000403012e01021501025a0f0f320311031016000702f20118b1020004000601d50119ea8cd4ebab0fbfd4b2f3cd0b88f39289b70785d4f49da305959c90fbef03d8a6b0d8bd02acc6fc89e1029bb0d0b58b30000601a5010180e7c7bb85060005019f013c8e98e8ad050061019a012601001b019a0118b0010c9f024dbea5fec2810bdb2887098601b4aacab9875ebaf091d92af7ed93d719e1c1bf8108cb95eaab08a894b19906cef6c2d302e2dc90b3029aa7c0f1018cd9d7bf46f8e9d7209fd2f913accbaf0a91a1b10591819702c7b9b975f7b36d9393239cdb1ea58915919d0c81ed0687b50399f101d3bd6ee33ac71e9b1c0bdb0a8909a90983038101e701a5694d372321150f0b07050301130c980104019e00230101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block5 (.nil))
      23 2779 0x201c090c1b26150c010602060a010e0f000903a6011e91020004000601dd0117d499e2fc8d06000601d7010a91e6bcd9e106000c01d10103b0cce9c8cb06000601cb010283c7d8f8ad06000601c50175fdd6fcc305000501c0013787b9d3db05001401bb0107868f83af05000503a6014c01b1012801001b01b1011e90010f8b0246fccda8f4a70add278909860e98f5eecabb06b9efe0e7d504ddd1fa98e90293a5a0a2c701a596acfb9156c2c8a88f27a9f2a9c117ccaaffa707eee3d58d07cedaf4cf02c4f3d1c502acdaabe501c2f8cac358000501f5019288e11dc4d8ef10b3bcc908cbdcd7049c8cd902abf6af6c82c563fce520a1dd1ea58913adeb26000701f501f7b702000601f501d11bfb200add06001901f5010f880104000016040501132f0a13040d0b19020e04051017000903a2011dd3020004000601dd0117e5ec9f839506000601d7010a99aeb1ef8906000c01d10103b38fbba58306000601cb01028589a3c9b506000601c50176d5d5febb05000501c00137b0c1dd9305001401bb01078bafeb8705000506a1014c01b1012801001b01b1011dd2010eed0247b1c4dd89bf0ae5279109860ea3c0f981f306bed7d9f59d04e195d380d10294f2c8d1df01a691c597b957838bede727c79cd4e917ddf7ccbf07f4d2c49507d4b1eea702c6e5fa8d02aebacead01c489fcbb78fed2d53cbef6891ddadcc710bfdab108d290ef049f9fc102add6876cd38d64c7ad20b9e51ea58913bca30183000701e401f9cf02000501e40135f91bfb200ae507001a039501e901040000070410041e1e120e300901010c12000a1980010601d301188dc5e6938706000601cd010aaab099bf8306000c01c70103b8e5b3958106000601c1010288bcebbfe706000601bb01789bd3e2e905000501b601388cf3f2b105006001b101260af703001a039601d1010eb70248a8d1b2b9950af727a309860ebba9f0bed106c9c1cab3df04e98dfaea9b0298c0c3bbf501a8a6dbd7935894a3eacd28899bf6a31885c3fa950881ebfe8707e195c08d02cb8795af02b2b39c8f01c6d18ce957000501e501a3ec831e8ca4ed10db9dbb08e0c6a504a6a9eb02b1cdad6e88af65ef8f20eff71ea58913dce126000601e50102fec503000501e50136d31e9b200af707001a039001a8010300001c8f020009000601e70118a3ccf19bf10ec8c7ddc3f70ab3ea8bf9d512000c01d50103bbf8d9a8c706000601cf01028aaee8e59106000601c9017989d2c59f05000501c40138c09dfe9705001401bf01079de2d5fb0500050fb9010a01b501050fb9010501b00101b993ddff05003d01ab012a01001b01ab011c8e010e890248eae6d3d3d30b8127ad098606cfc3c1e4d904edc2c9ebfd029ac195f6f301a9c0d9fac558e4f8a1db28adf0ecb5189bc3dad3088996c8f107e8a2989b02cdb6888902b4cbc7a901c886eb9f78fed2d53ddbf4d51ea7e9bb10eac2dd08e8c7c304aaa1ad02b3e4fb6eed8966cca9218e811ea58913eee77d000701ea0181a302000601ea01851e9b1f0b8106001901ea010e870104000017010f21200c02011f0111010c130008039701b7020003000601d80118c2bd9aa89f0edb8b8fe4f90ac187f8fefb12000c01c60103c0ada8aaa906000601c001028d81cbb2ff06000601ba017aa3d0e8d105000501b50139888c8ed905001401b00107a6fc8bb505004c01ab01270b8f03001a039701b6010ddf0249c7b7cef8dd0b8f27bb098606d7f9b5dcb704f3d985a1d3029da8bcc9bd01ab98a4ac8b59d5eebbd528e19af89b18baa9e1dd0893b8cb9f07f29aad9502d0de8f8702b7d483e701ca85a2d151000501ec01aab3fb1eceaff510fff6f308f3e2ed04afe2a302b6ecb56ffa8767cee721b88f1ea58914888926000701ec01858d02000601ec01cb1e9b1f0b8f06001a039701db0104000048130b12300e0405012d03010c1200090fc6011b9f020004000601d80118cba6b8abe30ee0b0d580d50ac4ebf3c9cf12000c01c60103c1ced198c506000601c001028de2b0dbc306000601ba017acfd0a9cd05000501b501399cd093b505001401b00107a9ccbfa105004c01ab01270b9303001a0381019e010dd30249e1f3a983a90b9327bf098606daadb2a39b04f5baf1d5c7029e8f90e18901abd5f0ba9f59f6909ec128eff08def18c39088a90896b082e307f585ea8102d1d7a3ab02b8c4958b01cacdfbcd51000501d601c0eacf1ed9b1e1118685e708f6fcf904b1abd702b7dca170a2ab67f48b21c4931ea589148fa526000801d6019901000601d601df1e9b1f0b9306001a038101cf010400001b93020009000601d80118cfdb87adc50ee383b7cec30ac6ddf0eef912000c01c60103c29fa5cfd306000601c001028e92e3afe506000601ba017ae5d08a8b05000501b50139a6f295e305001401b00107aaf4d99705004c01ab012701001b01ab011b92010dcd0249ef919688cf0b9527c1098606dbc7b0c6cd04f6abe7efc1029ec2baecef01abf4d6c1a95a86a18ff728f79ad8d918c7c39bcf0897ebdec507f6bbc8b702d293edbd02b8fc9ddd01caf2a88b52000501d101cc85f91edef2d711898da108f8c9ff04b290b102b8949770b6bd6886dd21ca951ea5891492f326000701d10186df02000601d101e91e9b1f0b9506001a02fc01c901000502fc01fb020003000601d30118d8c4a5b1890ee8a8fcea9f0acac1ebb9cd12000c01c10103c3c0cebdef06000601bb01028ef3c8d8a906000601b5017b91cfcb8705000501b00139bbb69abf05006001ab01260b9903001a03af01fa010dc5024a89ccf0939b0b9927c5098606ddfbad8db104f88dd4a3b5029fa98f84bb01acb2a2cfbd5aa6c2f2e32985efeead18d0a9c29b089ae3968907f9a785a302d38d81e102b9ecaf8101cbbb818778fed2d53ee2bccd1ee9f4c3118f9c9508fbe48b04b3d9e502b9848370dee168ac8121d6991ea589149a8f7c000702840187eb02000502840137fd1e9b1f0b9907001a03af01bd010400001ad9020009000602860118e5e292b6af0ef0a1a4d3e90ad097e3a9cb12000c01f40103c5b2cbe39906000601ee01029084e0d58f06000601e8017bd3ceecc105000501e30139da9ca1c905001401de0107b1bddae506cef6c2d30a000a01d401029aa7c0f105000501cf0101bd8cabe101a9b1a6f70191f884d3018788e8b378fed2d55cefa5ef55f9fccf4cff91d9448daceb28003901ab01310b9f03001a039201d8010dad024ab1a6b7a38d0b9f27cb098606e1c9a7f7c704fae0b6f1a302a0c38da7ed01ad8ed4e4db5ad6f5c785299befceeb18ddc2fc8d089f96a9af07fdc8a0c502d4c2e09702bb94c8f701cca886c151000501e701848ecb1efab7a51198b2c30980cb9d04b687f302baabe5719b9768e3f721e89f1ea58914a4f926000701e70189bd02000601e7019b1e9b1f0b9f06001a039201ac010400001d0104020c0902012d3318070c060e1400070381011aad020004000601d30118f7b4cebdb70efaecaf8ba10ad7dfd8bef312000c01c10103c7f59dbfd106000601bb010291c6aba69706000601b5017cabcdeeb905000501b0013a83a4ab8105006001ab012601001b01ab011aac010d9d024ae69debb8a50ba727d3098606e6b1a1858f04fea48fd98b02a290b5d78501ae89ed81835b97b98cdd29b999fa9318ef8fc9a508a58598b708839f9a9d02d6b588df02bcf4ebbf01cdb9b8b978fed2d53fb0fbf31f90bafd11a4d0ab0986ffb504b99adb02bc8bbd71ebdf69aebf2280a71ea58914b3b10c81ed0687b5038bd501d3bd6ee338c31e9b1f0ba70a8909a90983038101e701a5694d372321150f0b07050301130d96010401af00270101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block6 (.nil))
      18 1940 0x17030702012b030202160a39030e0a031011000703c501238d020004000601dd0116c2d1b3c1eb06000601d70109d3b59689f706000c01d101039be787adfd06000701cb01f78ad19bcb05000601c50170a7df8cc505000501c00134b4d785ed05001901bb010503c9014c01b6012801001b01b601238c0111cb0243c7f49ac5c10a9b26c709860dc1cab8c18d06929699d7e304c0c3bdc0af028687b39da1019d9e8591c752ae9b899925b7f5849716bb9382c107beb180eb079fedc8d906dae0abf902b5a4c2f3029ea08ed301b9c98ec554acefab39a082f71c8efab90fcec6cf0896ee91048291bf029dc0f966e9f35f95d31edb9b1ea58912b6dd08b09305cdd502e5b101c3dd66c333871bfb210a9b019d001a03fd01c601040000180218091106043b01141c010c12000707ce01020201010101021716180313050e0a130301010c020602031a19000b03f7012285020004000602910116dd8d8dccb7060006028b0109dee185e9f306000c028501039fcb81f8d106000701ff01f9ad81959705000601f90171abddcfb905000501f40134f2a3948105001901ef010507c3010a01ea010507c3010501e50101ada9f4d905000607c30185e2a4bb7be78a9b08000507c3018ffff74ee4c0d74cff91d93eb6b39339e3a6f338bb8cfd2ccbb6e929a2ae891f003501b6013401001b01b601228402000503bb0197a7a8e5a50aa726d309860dd1bb8894a10699b28fac8f04c5e982dc8b0288bbafe485019ed6e9bc83538f80b1dd25e3f4c59316d5c5f6a507c797a7b707a8afff9d06e2d1c7bd02b88fffdf02a0f0c2bf01bba399b9558ffff739e3a6f31caffffd0fe0f3ab08a0bcb50486eddb02a090bd67e2df6085bf1effa71ea58912ccb101810007028501e8d5020006028501c31bfb210aa70600190285011182010400000e06011704121e13131d12010a0114000603cd010f0102010105000503cd012c02011b120202011209000c0acc010601d80116e1c1dcce9906000601d20109e0d3838f9d06000c01cc0103a09bd6afdf06000701c601f9ddb3e9b905000601c00171c1ddaff705000501bb0134fcc596af05006501b601270aa903001a03f401ef0111830244a4c595eacb0aa926d509860dd48deae28f069acc8dcfc104c6d9f8f6850288eed9efeb019ef5cfc38d539f91a39325eb9f8ffd16d9f989cb07c8d3839907a9e5ddd306e3f9e1b302b8ccc9f102a1a8cb9101bbc7c5f755a0c2d939eec29d1cb5c0f30fe3fae508a289bb0487d2b502a0c8b367f6f16098911f85a91ea58912cfff0187000702be01e99b02000602be01cd1bfb210aa906001a03f401f701030000021b1106135a1a05052f030b07050e00000014030304131d180c0a15280804022500080797011406060202300e0a130201012d020f03040301011415000a06fb010601fd0116eedfc9d3bf06000601f70109e6a8faff9b06000c01f10103a28dd3d58906000701eb01faeecbe69f05000601e5017283dcd1b105000501e001359bab9db905001901db010503b1010a01d6010503b1010501d10101aeb0bcd105000503b1010186ca91a37cc7998378fed2d555d28aff4fa1d5df15003901b6012f01001b01b60121af0110d90244cc9edcfabd0aaf26db09860ddc8692cbd9069e9a88b9d704c9acdbc3f3028a88d8939d019fd281d8ab53cfc3f7b526819ef0bb16e792c3bd07cd8696bf07ae86f8f506e7f2af9502ba82a8a702a2d0e58701bcb4cbb155d28aff3a90949b1cc683d50fed919308a6f0cd048a80c302a1f09568b3a760d0871f97af1ea58912dae90188000701ea01eaed01d3bd66c333eb1bfb210aaf0e001901ea0110d7010300001ef302000a000601ec0117b9de88f1c106000601e6010a86baccf9e506000c01e00103ace8eefdf706000601da010281a5a8fee106000601d40174f9d8b9cf05000501cf0136c9edc5c705001401ca0106fe9de7eb06cef6c2d30a000a01c001029aa7c0f105000501bb0101b2ecaeaf01a9b1a6f70a003d01b1012b0ad103001a03b301f2010fbb0246ad9a9ad4c30ad126fd09860e89859ef7a706b2d3eb93a904d8acb4fd8d0290f1a3dbe301a3ddc8d0d555e1e2ffcb26fdf2e8c517b1f88bc307e5fdaec107c698be8b02c28894d902aa89f7f901c19ebfcf570005028201cee4e51da3d3ab10a18fed08c28eb30497b0bd02a9a6eb6b89d9638cf91ffdd11ea589139897260007028201f493020006028201951bfb200ad106001a03b301b90104000006040102071102160101147804181a0a02060401141a0005140106041602181305150318180b010d0e0f000d0388011ec1020004000601ce0117c6fbf5f6e706000601c8010a8c90c4e9e306000c01c20103aedaeca3a106000601bc010282b6c0fbc706000601b60175bbd7db8905006501b1012501001b01b1011ec0010fb50246d4f3e1e4b50ad7278309860e90fdc6e0f106b6a1e5fdbf04daff97cafb02928ba1ff9501a4b9fae5f3569295d3ed2793f2c98317bf91c5b507eab0c1e707cab9d9ad02c3bdf38f02abb291ef01c28bc58978fed2d53bf0b6e31db4968d10aaa69b08c6f5c50499decb02aacecd6bc68f63c4ef208fd71ea58913a3810c81ed0687b502f5e501d3bd6ee335b31bfb200ad70a8909a90983038101e701a5694d372321150f0b07050301130fa0010401b500170101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,2,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 241 0x119b020005060197020100001106000601ac01fb0100056301f3020f05033001062403032e021502020e0510f11400051b01eb02040c011a051701181601010828170101100510e91600055a01d50213110414170f0220301701010c0510d302100c011f180c18070301010810250408100504000010d12a00050601bf0100050601bd0100052501a3020b0203010117191107482a050117011b010f0402140510a11a000533019d01000506019501000506018d010005060189020100001087020d030118151a01150329040204011005100510850203000010832200050601fb020100000ff502010900430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,2,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block8 (.nil))
      36 354 0x138702010d0101181602187718110803090c01100513851700051701f9021f0512060e06101d1f1808110c0512f71200051b01ed02151f220e100401031811050e03080101100512eb1600051701e10210040f0150300204060603040c0512df1200051701d7021606060e3e0705023f0105040c0512d51200052501b50100050601ab0201000012a502160409190e3603111e02140201020e0512a30203000012a1021a02010304081007050c04141834090a3100072001128d0200052001fd02210b040f091812060b0c0118180d020801011400065401e90201000011dd02161007071602170117011818020a0607100511db1c00051901c5023f010103040b112b0116321102060e0511c30203000011b1020601010615040b0d04145c1c182401030702122e00051601a90205191009185e1510091c0408010c1000061601a302340d23111a01281b04010d0202080e05020000119f02011900470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,2,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block9 (.nil))
      35 293 0x15d3021106101d04181102051813050d010704101400053101c70100053101b7021007121106010c2314060a0515b51000053101b102180222400107090f100a040707050e0502000015a502010000159502240e1e042b04172909010a05159302030000158f020b161b171a1107130a1003010c05158b4300051701fd020c0b19063d051301031903160c0514fb1200051901e302020f094206183c0c0a0e242607100e0514e11400052101b10201000014a1026c0605012b240a0b14120204020a09041005149f020300001497021b19040f040110081106010c260b020a100502000014933a00051d01db02181018086e040527080515010c0513d90203000013d31800050601cf0100050601b90100050601a102010000139b02010900430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,2,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block10 (.nil))
      36 327 0x19b7021d071503111c031811050101180804020a01120519b5020202021815017a090f04081e090f0601100519b3020500001987023a0e17190507040105030a0519834300056b01ff020f0828300e061e020901020206010e0502000018eb1700053201e3020b0308230f1826020403190e0a010e0518e1021105020c1b210a0b011a18020c0b0e0518df0205000018d10201000018b7020e08020e081a18080906151c040904010601120518b10203000018835000051f01d30215031804130129070412011408160e0517cf0203000017190005430117870200053701f1021d011a13092915050520040a01020e0516ef1400053f01e302043d1816020c0b011307090201030701100502000016cf1900050601b30201000016a5020e0405203f010514130401020a0b0101100516a302030000168b0201000015ff02012a00450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1289,2,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block11 (.nil))
      36 2230 0xa9b26c7098601e299d2c4a0c94bb39bc1b5c348ffe6b188a143c7f49ac5c118aacce5d88b16c2d1b3c1eb0ecce1a3b4ed06d1b7ed988304c0c3bdc0af029b92cf8881019d9e8591c752ae9b899928b9c293b716bb9382c1088bc0b78b07beb180eb02b5a4c2f368000601d401b9c98ec50400080baa011c8efab90400050baa0196ee91048291bf029dc0f966e9f35f95d31edb9b1ea58912b6dd08b09305cdd502e5b101c3dd66c333871bfb260a9b2f001901d4012301000509df01229102000aa726d3098601e4a3bd949acd4c8be9dc88ef49d5cba89b854497a7a8e5a518c7998db3d716dd8d8dccb70eddf5bb9f8106d99e8fa5af04c5e982dc8b029ddfafe1e5019ed6e9bc83538f80b1dd28e986e9b316d5c5f6a5089581aed707c797a7b702b88fffdf6b000701d401a399b97be78a9b3eb6b3931caffffd118399cb13000501d40186eddb03000501d401e2df65b4d11effa71ea58912ccb10e000701d401e8d502000601d401c31bfb260aa706001901d401229002000501d401fb02000aa926d5098601e4cfe4a1c4a34c9acc8b96e149e3f1bc88eb44a4c595eacb18cbfb9482f916e1c1dcce990ee0e3bf9baf06dac4bfd2a104c6d9f8f685029e96eac68b019ef5cfc38d539f91a39328f0fcf7dd16d9f989cb0896cc97f907c8d3839902b8ccc9f16a000601d401bbc7c5f77bff8df53ec2c1fd1cb5c0f31186c0c514000501d40187d2b502b09df367f6f165b4d11f85a91ea58912cfff16000701d401e99b02000601d401cd1bfb260aa906001a01d401fa0102000021bb02000aaf26db098601e5d4d9c9c1a54cc6f398c0b74a8ee3f7d29d44cc9edcfabd18daa1a7f0df16eedfc9d3bf0ee9adcb90b906deb7d0d8f704c9acdbc3f3029fbd9af2fd019fd281d8ab53cfc3f7b52988dfa2db16e792c3bd089bacd3df07cd8696bf02ba82a8a770000601cb01bcb4cbb17cc799833ee6eebb1cc683d51190b5b314000501cb018a80c302b09df368b3a765b4d11f97af1ea58912dae916000701cb01eaed01d3bd66c333eb1bfb260aaf0e001901cb0121ba01020000000ad126fd098601ebc5f2ac85db4ec1fbb9acc94c81ecc99ce319aba498b4a117b9de88f1c10f99fc8ed2c732000701cb01d8acb4fd8d02a6ec829c8301a3ddc8d0d555e1e2ffcb2a8fb796a517b1f88bc308b6a4d1a107e5fdaec102c28894d92f000601cb01c19ebfcf7fdfd7fd40b4eac51da3d3ab11c8cbcd14000501cc0197b0bd03000501cc0189d965b4d11ffdd11ea5891398970e000701cc01f49302000601cc01951bfb250ad106001a01cc01fb01000601cc01d72783098601eccae7d482dd4eeea2c6d69f4cacdf84e69519b9caaca28717c6fbf5f6e70fa2c69ac7d12a000701cc01daff97cafb02a892b2c8f501a4b9fae5f3569295d3ed2aa799c1a317bf91c5b508bb858d8707eab0c1e702c3bdf38f2f000701cc018bc5890180a7e38b40d997831db4968d11d2c0bb14000501cc0199decb02b09df36bc68f65b4d1208fd71ea58913a38116000701cc01f5e502000601cc01b31bfb250ad706001a01cc01c901000601cc01dd2789098601edcfdcfbffdf4f9ac9d3fff54cd7d1c0afc719c7f0c08fed17d499e2fc8d0fab90a6bcdb2a000701cc01ddd1fa98e902a9b8e2f5e701a596acfb9156c2c8a88f2abefbeca117ccaaffa708bfe5c8ed07eee3d58d02c4f3d1c52f000601cc01c2f8cac30180efee9940fdc3c11dc4d8ef11dcb5a915000501cb019c8cd903000501cb0182c565b4d120a1dd1ea58913adeb0e000701cb01f7b702000601cb01d11bfb250add06001901cb011e9902000601cb01e52791098601ef80f9b1a6b74fd5d390b7bd4d90ea8fe6df19daf8daccf517e5ec9f83950fb6c8b6ae932a000701cb01e195d380d102ab96ce86ff01a691c597b957838bede72aded4a5c917ddf7ccbf08c690edf507f4d2c49502c6e5fa8d02b183a7d101c489fcbb39000501cb0180d4dd1ddadcc710d1d1a508dbc2fb049f9fc102b09df36cd38d65b4d120b9e51ea58913bca326000701cb01f9cf02000501cb0135f91bfb250ae507001901cb011ddb01010000000af727a3098601f28fd9a99dbd50dac8b8b4bf4e91c1c2c2f51a85eb9696a7188dc5e693870fd0a6da8db132000701ce01e98dfaea9b02af89df8dd501a8a6dbd7935894a3eacd2ba5fba6c31885c3fa9508d4b2a1a70881ebfe8702cb8795af02b2b39c8f01c6d18ce939000501ce01a3ec831e8ca4ed10db9dbb08e0c6a504a6a9eb02b1cdad6e88af65ef8f20eff71ea58913dce126000601ce0102fec503000501ce0136d31e9b250af707001a01ce01d9010100001c9702000b8127ad098601f3ed9cebedeb51a4b4a3f9f94ed980a5e7f31a9dd5b7a2d118a3ccf19bf10fdeccedfb97340007028601edc2c9ebfd02b19f85839301a9c0d9fac558e4f8a1db2bcdc9ee95189bc3dad308dca8afd1088996c8f102cdb6888902b4cbc7a901c886eb9f78fed2d53ddbf4d51ea7e9bb10eac2dd08e8c7c304aaa1ad02b3e4fb6eed8966cca9218e811ea58913eee764000702860181a3020006028601851e9b250b810600190286011c96010200001bbd02090b04020e090130300611010c01090310051bb71d00051701a502150117060b26390d020b030b0c051ba3020300001b99020100001b8302000b9927c5098601f880f28be1f352d5d0d9a0d15084ca948dbb1ad6ee86d9e918d8c4a5b1891080f59dcfbf09c2b3aeb9fd04f88dd4a3b502b6b8c6b6db01acb2a2cfbd5aa6c2f2e32cacd39a8d18d0a9c29b08efaa9ee9089ae3968902d38d81e102b9ecaf8101cbbb818778fed2d53ee2bccd1ee9f4c3118f9c9508fbe48b04b3d9e502b9848370dee168ac8121d6991ea589149a8f0c81ed0687b50387eb01d3bd6ee337fd1e9b250b990a8909a90983038101e701a5694d372321150f0b07050301131b82010200001adf01ec00051f01b302030501140319231b220d010405020e051aad020300001a9d020100001a93021d02051235010e03190618020e010104020112051a8f0203000019f30216080519100107161a072b170c0519f102035000450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1289,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 252 0x119b02000506019702010000118b0700050601fb0100057801f302640d131d0402011816010130040d0503100510f11600051901eb020808073d05140b171405031302010e0510e91400053e01d5020d0136170c0b0114051817020c0510d302080f1f05080960131c2908010c0504000010d302010808270517011701071f0a10090e0510d13900052701bf0100050601bd0100052101a3020f031a1107180c14100d0a0a0d010101100510a116000533019d01000506019501000506018f010005060189020100001087020e08031918041408050b2808090c0301100510850203000010832200050601fb020100000ff502010900430101000100
      (by decide) ⟨938, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1289,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block13 (.nil))
      36 394 0x138902041301220c0e210201181804050e0101100513851700051901f90206171a0c160805010d1e1b010e0005018b01f70100051b01ed02100b01180a0e0c1d0104020a0d1b0e09100512eb1600051d01e1023b251818130103010b0d1501020311020102120512df1800051d01d7021106010d170c040e06100501010130170101120512d51800051701b7024f0d0a0509141b010f0602020c0512b51200051f01ab0201000012a502080d0304520b01020c0b191701010e0512a30203000012a10207240e12045f0c0c3c0502070c05020000128d3400052001fd020c0c1811050206240501170c010e07030c01121500054c01e90201000011dd0206050340160a290a12040a0511db1600051901c5021010190b04114703010301080c010e0511c30203000011b1020704010c0d18027515180423050305012b00061801a9020c0d16210711070f0218180903040504101300051601a30218300c021d041b130806070601020e0502000011a102640c131f11051d0b101701190c05119f02032a00470101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1289,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block14 (.nil))
      35 329 0x15d5020b042e03012f0118060a050302070f01101400053501c90100053501b7020204021904480e420f01044033020e0515b51400053301b102052c180d180c0c180306010607020e0502000015a502010000159502071e0c2f0c010d0b14040f0a0c05159302030000158f020d0114010318181104330901070402021005158b4900051501ff020103113708201f0a0f010a0514fb1000051701e302140a140453100805050201010c0514e10203000014b10201000014a302031834380c080908080514a102080f130e1014201c170c09010c05149f020500001499021c180b0c09100e030b1410080306010f100502000014935a00051f01dd02080201010d0a0d1e065e4a09020e0e0513d90203000013d31a00050601cf0100050601b90100050601a102010000139d020f0c080d04181817151c041301010e05139b02031c00430101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1289,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block15 (.nil))
      36 632 0x19b902000bbf27eb098601ebcfe184a7f54ec5a0ac8da74c858487f7ed46b093ace48d19acac82d2cf17badbe4a1af0f9acdceb1c906f4e98cade73b000701e201a6f8aee4cd05000c01e2019198fc8b04000601e201b6d1e5cf04000601e201dc8c82b704000601e2018a89a3d304000801e20112feaa83099a9bfd04e089f702c1aac573ddb76b8e9722c8bf1ea58914ded91f000701e201929d02000601e201bb1e9b250bbf06001901e20119b8010200001989020806124b02010216371108282f010a0f1005198302030000000bcb27f7098601edc5e5bdb6f94f97a1e9e7d34cd4b79697d119c6e7dcdd9b17d39b97bafb0faabe9e84dd08e7d4b0ba9d048e9eebf98502a9acababb1018fc2cbfe8d4b96d8c8932abd98bd8714c0afb6cb08bfb88c9b06eae5929902def7bfa3029aa7c0f1018b99b9ef47a194f925a9e0a7139293df0a9782ff0591819702c3fa8974d6a36bfe8322eccb1ea58914f4ad0c81ed0687b50395c101d3bd6ee339f71e9b240bcb0a8909a90983038101e701a5694d372321150f0b070503011318ff0101000018ed01ea00052e01e3021c1611082a07181a0a0901030c0518e10206131b02166f090d03270b090c0518df0205000018d10201000018b702620a0701030f0c1602020701020505010101120518b10203000018854c00051f01d3020108011a34141701470f32290e020e0517cf0203000017b50201000017872000053901f3020803200d052e021818020e0204030e0516ef1400053b01e3020b0805011806121813031703170103060f01120502000016cf1b00050601b30201000016a702080a1a2307341d1302010a0516a302030000168d0201000015ff02012400450101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1289,1,true⟩],1307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block16 (.nil))
      36 3340 0xa9b26c7098602dcf691e3faaf01d1ada4a2afe945e4b6e0e5a343c7f49ac5c116c2d1b3c1eb14ebf9a8c3cb0dc1cab8c18d08f7b3ff8ad704c0c3bdc0af028687b39da1019d9e8591c752ae9b899925b7f5849716bb9382c107beb180eb079fedc8d902b5a4c2f3029ea08ed301b9c98ec573000501d501a082f71c8efab90fcec6cf0896ee91048291bf029dc0f966e9f35f95d31edb9b1ea58912b6dd08b09305cdd502e5b101c3dd66c333871bfb260a9b3b001901d501239b01010000229302000aa726d3098602e0909998be8b01d3a3a8dbbeed46b6b89ebfcf4497a7a8e5a516dd8d8dccb71584b8dbdd970dd1bb8894a10981f3de95d304c5e982dc8b0288bbafe485019ed6e9bc83538f80b1dd25e3f4c59316d5c5f6a507c797a7b707a8afff9d02b88fffdf02a0f0c2bf01bba399b97c000501d501e3a6f31caffffd0fe0f3ab08a0bcb50486eddb02a090bd67e2df6085bf1effa71ea58912ccb126000701d501e8d502000601d501c31bfb260a05001a16a401229202000501d501fd02000aa926d5098602e0d4c58bf48501d3cca9baac8346c48de8e48144a4c595eacb16e1c1dcce991588c3a4a1b90dd48deae28f0983d3d8d7bd04c6d9f8f6850288eed9efeb019ef5cfc38d539f91a39325eb9f8ffd16d9f989cb07c8d3839907a9e5ddd302b8ccc9f102a1a8cb9101bbc7c5f76ffda0f539eec29d1cb5c0f30fe3fae508a289bb0487d2b502a0c8b367f6f16098911f85a91ea58912cfff01a0000701d501e99b02000601d501cd1bfb260aa906001a01d501fc0102000021bd02000aaf26db098602e2a1c8e695f301d4c7abd6f3c546ed8ec7d19744cc9edcfabd16eedfc9d3bf1594e2fdee9f0ddc8692cbd90988f3c89cfb04c9acdbc3f3028a88d8939d019fd281d8ab53cfc3f7b526819ef0bb16e792c3bd07cd8696bf07ae86f8f502ba82a8a702a2d0e58701bcb4cbb16ffda0f53a90949b1cc683d50fed919308a6f0cd048a80c302a1f09568b3a760d0871f97af1ea58912dae901a6000701cb01eaed01d3bd66c333eb1bfb260aaf0e001901cb0121bc02000507fa010ad126fd098601da80b8a3b3bb48d5bdb6bbe946ad9a9ad4c317b9de88f1c115da96cef6e10e89859ef7a709a6d2eafc8504d8acb4fd8d0290f1a3dbe301a3ddc8d0d555e1e2ffcb26fdf2e8c517b1f88bc307e5fdaec107c698be8b02c28894d902aa89f7f901c19ebfcf7fdfd7fd40b4eac51da3d3ab11c8cbcd0999ead37f000501cc01a9a6eb6b89d9638cf91ffdd11ea58913989712000701cc01f49302000601cc01951bfb250ad106001a01cc01fd01010000000ad72783098601dafbbabffafd48febe95a8ff46d4f3e1e4b517c6fbf5f6e715e6b6a8c3c70e90fdc6e0f109abf2dac1c304daff97cafb02928ba1ff9501a4b9fae5f3569295d3ed2793f2c98317bf91c5b507eab0c1e707cab9d9ad02c3bdf38f02abb291ef01c28bc5890180a7e38b40d997831db4968d11d2c0bb099f83a50186000501cf01aacecd6bc68f63c4ef208fd71ea58913a38112000701cf01f5e502000601cf01b31bfb250ad706001a01cf01cb010100001e9b02000add2789098601dbf6bcdcc2bf49a7bef4969546fccda8f4a717d499e2fc8d15f2d68290ad0e98f5eecabb09b192ca878104ddd1fa98e90293a5a0a2c701a596acfb9156c2c8a88f27a9f2a9c117ccaaffa707eee3d58d07cedaf4cf02c4f3d1c502acdaabe501c2f8cac30180efee9940fdc3c11dc4d8ef11dcb5a909a49bf70189000501ca01abf6af6c82c563fce520a1dd1ea58913adeb12000701ca01f7b702000601ca01d11bfb250add06001901ca011e01000509b9011ddd02000ae52791098601dd9abfd7f79749de959da7dd47b1c4dd89bf17e5ec9f8395168380a4a1b50ea3c0f981f32f000701ca01b3e6bab9f10294f2c8d1df0199e1e1b2d950c5bf9ac727c79cd4e91b000501ca0107f4d2c49505000601ca01c6e5fa8d04000601ca0181cffd8141adfee91ddadcc711e9d19109ab928f14000501ca01add6876cd38d64c7ad20b9e51ea58913bca312000701ca01f9cf02000501ca0135f91bfb240ae507001901ca011ddc010200001cdb02000af727a3098601e08bc6adcddd4ad997b9ef9f48a8d1b2b995188dc5e6938716a7dfb187e70ebba9f0bed135000701c701bb9389e7fb0298c0c3bbf5019be2a5caf351cbef8eed28899bf6a31b000601c70181ebfe8706cef6c2d302cb8795af0285a4a2910183a89eab429b84a31e8ca4ed1287afdb09badc8528000501c701b1cdad6e88af65ef8f20eff71ea58913dce112000601c70102fec503000501c70136d31e9b240af707001a01c701da01000606a5018127ad098601e1d8ca87efcb4b9dc3ada59948eae6d3d3d318a3ccf19bf116bc949bdd910ec8c7ddc3f72a000701ca01bf9dd2ac9d029ac195f6f3019cf0e7f4e55296c2cfbb28adf0ecb51b000601ca018996c8f104000601ca01cdb6888904000601ca018ef2cccd04000901ca0197f2bd09c3afe307000501ca01b3e4fb6eed8966cca9218e811ea58913eee712000701ca0181a302000601ca01851e9b240b8106001901ca011c97010100001bbf02000b8f27bb098601e3f7cf9febe54bfd9ab5a3f749c7b7cef8dd18c2bd9aa89f16d8de97baff0edb8b8fe4f935000701ca01c4f99ea5b3029da8bcc9bd019eb8ab95eb52ff84a9f528e19af89b1b000601ca0193b8cb9f04000601ca01d0de8f8704000701ca01a8ab8303000901ca01af839309cfbecd07000501ca01b6ecb56ffa8767cee721b88f1ea58914888912000701ca01858d02000601ca01cb1e9b240b8f06001a01ca01be01000501ca01a702000b9327bf098601e4c9d0ddc6914c98c5c9ecdb49e1f3a983a918cba6b8abe316e0f3a8c3c30ee0b0d580d52e000701ca01c6caa1daa7029e8f90e189019ef1ac8cff539cf2c3e128eff08def1b000601ca0196b082e304000601ca01d1d7a3ab04000701ca01dca1b703000901ca01b5d18709d2f9d907000501ca01b7dca170a2ab67f48b21c4931ea589148fa512000801ca019901000601ca01df1e9b240b9306001a01ca01a6010200001b9b02000b9527c1098601e4f2d1bcb3a74ca69b94918d49ef919688cf18cfdb87adc516e4fdf187e50ee383b7cec334000701c701c7b2e3b4e1029ec2baecef019f8decc8c953abe9d0d728f79ad8d91b000601c70197ebdec504000601c701d293edbd04000601c70190f69cd104000901c701b8f88109d4d79f07000501c701b8949770b6bd6886dd21ca951ea5891492f312000701c70186df02000601c701e91e9b240b9506001a01c7019a01020000000b9927c5098601e5c4d2fa8dd34cc1c6a8d9f14a89ccf0939b18d8c4a5b18916ed938290a90ee8a8fcea9f31000701ca01c983e6e9d5029fa98f84bb019fc6edbfdd53c9d7eac32985efeead1b000601ca019ae3968904000601ca01d38d81e104000701ca01aa938503000901ca01bfc5f509d892ab07000501ca01b9848370dee168ac8121d6991ea589149a8f12000701ca0187eb02000501ca0137fd1e9b240b9907001901ca011b83010100001ae102000b9f27cb098601e6bfd596d5954ceac787c7874ab1a6b7a38d18e5e292b6af16f9b2dbdd8f0ef0a1a4d3e935000701ca01cbbdabf98302a0c38da7ed01a09caef2bb53f6bd91a5299befceeb1b000601ca019f96a9af04000601ca01d4c2e09704000601ca0191f884d304000901ca01c9bae309ddaafd07000501ca01baabe5719b9768e3f721e89f1ea58914a4f912000701ca0189bd02000601ca019b1e9b240b9f06001a01ca01e001000501ca01b502000ba727d3098601e7e3d89289ed4da19db0d8cf4ae69debb8a518f7b4cebdb71789dcfdee970efaecaf8ba12e000701ca01cedfb2e2eb02a290b5d7850b000c01ca01b999fa9304000601ca01a58598b704000601ca01d6b588df04000601ca0192dff1bb04000901ca01d6d6cb09e4a19507000601ca018bbd71ebdf69aebf2280a71ea58914b3b111000701ca018bd502000601ca01c31e9b240ba706001a01ca01b401000501ca019f02000bab27d7098601e8b5d9cfe4994dbcc8c5a1b34b80d9c5c2f119809decc0fb1791f28ef6db0f8091f4a6fd2e000701ca01d0b0b697df02a2f789eed10b000c01ca01c7ef8fe704000601ca01a7fccffb04000701ca01ae9d8303000701ca0198fecf03000901ca01dda4bf098a99c107000501ca01bcfba972948369d3e3228cab1ea58914bacd12000701ca018ce102000601ca01d71e9b240bab06001a01ca019e010200001a9502000bad27d9098601e8dedaaed1af4dca9e8fc5e54b8df7b2c8971984d2bbc2dd1795fcd7bafd0f82e4d6f4eb08e7d4b0ba9d04d198f7f29902a3aab3fab7018fc2cbfe8d4b96d8c89329cf99dad114c0afb6cb08a9b8abdd06eae5929902d7eae795029aa7c0f10188b182a947a194f925a9e0a712e0cbb9098be6c704e089f702bdb39f72a89569e6b52292ad1ea58914be9b0c81ed0687b5038da701d3bd6ee338e11e9b240bad0a8909a90983038101e701a5694d372321150f0b07050301131a940102000019f502030401020201014c14164101204a080f100519f1020301e800450101000100
      (by decide) ⟨653, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block18 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1289,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1193component_15Block7 (.cons rankEight1155Head1193component_15Block12 (.cons rankEight1155Head1193component_15Block17 (.nil))))))
      15 2138 0x24e50200080dca0102d8d3b2c8cadf01cee59eabc6b944f78a8ec29314000606d8010606de0114cba4e4a1bb0600060daa0108e9b4aafc8706002b0fbb010f0fc0016ffda0f504005606d801e40102000024970208000706d50102daa0b6a2eccd01cfe0a0c88dfb45a08aedafa914000606d4010606da0114d7c4bdeea10600060fb90108eed49ac1c506002b11b2010f11b7016ffda0f504005606d40196010203000906d40102dba98e89d8c101d0b2a285e8a745bbb681f88d14000606d3010606d90114dfd9cef6e506000611b30108f2948fc59906002b1390010f11d9016ffda0f504000c11d9014a06d301e301000b06d30102dbedb9fd8ebb01d0dba2e4d5bd45c98bcc9cbf14000606d2010606d80114e3e497bb8706000613a80108f3f48a878306002b1589010f158e016ffda0f504000c13d8014a06d201cb01001206d2010706f10101dfb799d9d3994abd88c8c6b3488db59299f113000608e3011884bcb0ddfb06000606d2010eb5f183d1fd06c784eab0f30c000708e30197d6f8e5d105000b08e30127fa91a0e705000606ee01fee9ecfb04000506e9010506f8010501d1014208e8012601001c07ac01e1010103000909840101e0bc8f81d09b4ae9afd5f08948b8a7cde3a31300060ade011892e2c4cbe106000608e5010ebebb8fc78706caf7fbb7c90c00070ade0198fda992c305000b0ade012891f3cbe50500050981010883caa8e105000508fc0105098b010501d101420ae3012601001c09a7019301010300090aff0101e194dd9ca3c74b86f4b48bed48d4f3f5beef1300060cbd01189ca6d1eaa50600060ae0010ec49797bfe306cdc4dc91ad0c00070cbd0199ec9edb8f05000b0cbd0128a1dfe8b90500050afc010886dffba50500050af701050b86010501d101050b86017a8ee8f13d80d4dd1bfeb7d710d1d1a510002d0b86012601001c0b8601e1010100000500070cf50101e1c184a9cd9d4b95d6e399df48e39a89acd51300060ebd0118a188d8b9c70600060cd6010ec7859bbc9106ceeb8cbe9f0c00070eb7019aa3d9bfb505000b0eb70128a9d5f6e30500050cf2010888aae4c70500050ced01060cfc01b183a7d10400050d81017aa6eccb3d80d4dd1c83f8cd10d1d1a510002d0d86012601001c0d8601c901010300100ebc010404060402020217192d030e0a0b0c01160312000a03e70124d5020004001202910109c4a5abdfa706000c028b010396e1e3f58d060007028501f487bbf9bb05000601ff016ef7e188d505000501fa0133e2c6f2fd05001901f5010503e4010a01f0010503e4010501eb0101a9d2f8f505000603e40182f6e7cf7996d6af78fed20b000501d4014d8eb6fb4cff91d93d8ce3c738c6a8a738bb8cfd2bd2a2c528b29ce51c003501bc01340a8b03001a03cc01d40112ab0242de85b29b910a8b26b70986169facbbb3db0dacb4a3d29d0688c6a7bcd304b9bc8bf0df0282ece2bef1019ba7d4d8f751ad93fde924fda0adc71697f9e89107b2d3a2db0794bfd5a906d09edcc902b1bff1e3029adfc9c301b7a6aad553a8d99b38c6a8a71be2f3890fb68aff088a85e103fbebef029a81c965c8e35e80c31eab8b1ea5891299ed08a38305cdd502e18101960006029001b71bfb220a8b06001a03cc01aa010400000104041920030b01011302021913050c0c16000c03cc011201f90109c9fba3cfa506000c01f3010398d3e19ab706000701ed01f598d3f6a105000601e7016fb9e0aa8f05000501e2013481acfa8705001901dd010503cc010a01d801050793010501d30101aab7eeef01a9b1a6f70183c4d99d79dee1bd78fed2d517003d01bc012e01001b01bc012487011285024385def9ab830a9126bd098616accaa8b9810db4accbbbe7068c94a2a6e904bc8eeebecd028486e0e2a3019c8486ee9551ddc6d28b2593a08e8516a593a28307b786b6810798e0f0cb06d497aaab02b2f5d099029c87e3b901b893b08f53daa1c138e7faa51bf3b5eb0fbfa1ad088eecf303fe99fd029ba9ab6685995eb8b91ebd911ea58912a4d708a7f905cdd502e2d30197000601f401d51bfb220a9106001901f40112830103000004060725020c091d07020118180d050402011219000a03c2011201dd0109cddf9e99f906000c01d7010399f58a88d306000701d101f5f9b99ee505000601cb016fe5dfeb8b05000501c6013495f0fee305001901c1010503c7014c01bc01280a9503001a03d101d50111ef0243a09ad3b5cf0a9526c1098616b5b3c6bcc50db9d290d7c3068ec89eedcd04bdf0daf2c10284edb4f9ef019cc1d2fca951fde8b4f725a1f5a3d916adf9c8cf07b9fdedc5079bccadb706d6e7de9702b3eee4bd029cf7f4dd01b8dc898b53fba78538feb0f91bfeb7d70fc5b0a1089286ff03ffe3b1029c999766adbd5edddd1ec9951ea58912abf308ab9d05cdd502e3df01960006029501e91bfb220a9506001a03cb01ea010300000f04052e0c2102031305140409030604020112180005120102110a590502440415331a170c0d000b03a40123bd020004000601e70116b9e895bea706000601e10109cfd19bbfa306000c01db01039ac5debfe106000701d501f6a9ebf38705000601cf016ffbdfcbc905000501ca0134a093819105001901c50106cef6c2d305000a01c001029aa7c0f105000501bb0101ab9ce4e905003d01b6012a01001b01b60123bc0111e10243adb8c0baf50a9726c309860dbca4f3a5b1068fe29d90ff04bee1d18cbb0285a0df85d5019ce0b983b3528df9a6ad25a99feec316b2acdbf507bbb9c9a7079d828bed06d88ff88d02b4abaecf029daffdaf01b980b5c9548be9e73989cca31c83f8cd0fc8b7db0893d4850480c88b029cd18d66c1cf5ef0af1ecf971ea58912afc108acef05cdd502e4a501c3dd66c332f31bfb210a970a8909a90983038101e701a5694d372321150f0b070503011311de010401ba00150101000100
      (by decide) ⟨644, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1935,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1719 0x10cd02000f9d2bc30986098ef1b1948706d7dbd79fe30384fb90b1ad01e9b0a3b79b7a9fb184c537c8b999ab21abbbf5cd0b8ebed1ef0ae196fe853b000701af0187d4d703000701af01dedb935be7f7ab07000901af01d0dfab08acade107000a01af01cfd75db5fb2de69d1e938313d0b10e001401af019d01001a01af01cc01000501af01cb02000f9f2bc5098609908ad3d7ed06d8cc8a95e10385ae9bf2cf01e9cef791c97aafb8a7d737cfdfb4f921afecb9af0b8ff9bde50ae2cbf0973a000601a901cbc3fadd04000601a901c4f8c6f15bf3fef908000901a901d2f6f908adba8b07000901a90198e3dd5db5fb2dec9f1e938313d2fb0f001201a901200f9f03001a01a901ca01000501a901b102000fb52bdb098606e2a0baa7cb0389e09ac0c501eca08ff3c37be088aa9d38a083e4d321e082a2e50ba080e0f70af291d7dd34000601d001d0db9d9f04000701d00194e7fb5cf8d2d307000901d001eafad308b9c1d907000a01d001c09f5db5fb2eaeb51e938313efa90e001401d001b501001a01d001b001000504cb0107010f21241b21030905060b000607ad010a030a0d19050b0835180c04080d000d01d201bb2be1098606e4f1d389c5038af9bd84ab01ecfc8b82cd7c909e93d338b5f6b7bd21ed93ee8b0ba4b1a4d90af6b0ae9330000601d201d2908fb104000601d201c7e2ab955d9ce9bd08000901d201f1c1bd08bce6d707000901d2019afcb15db5fb2ec0bb1e938313f7870f001401d201bb01001a01d201a90101000012010f1e090c065e1405010e03310601100000001602161913060312021719140526000d05c901c32be9098606e8b39ee1bd038cc5eb89b301edf6d9ec857cd0bba09b38d38fa5f521fed5fd930baa9cd4b10afc83f6db30000601a901d481a7c90298ffa6fb01c8c9da8d5dcd87f512000501a901c5e0d110fa9ff508c197ff03d38de70f000501a9019bccc95db5fb2ed8c31e93831481af0f001401a901c301001a01a901a101010000109b02000fc92bef098606eb84b7c3b7038ddf8dcd9901eed2d4fb8f7d80d189d138e981f8df228be7c8b90baecd98930b80a2cd913a000601a301d5b699db0299d3dc9d01c9979da75df19edf12000501a301cdb6f71180e6df08c4bcfd03d49a910f000601a30188db5db5fb2eeac91e938314898d0e001201a3011f0fc903001a01a3019a01020000109702000fcd2bf30986038ec5a4cfdd01ef8ffcafeb7da0dfcff538f7ceaffb2294c8cffd0bb1c2efff0b838cb1b534000701a701aee5e7029a9c89f101c9caf4e35e89adfb11000501a701d480f3118595fb08c6d5d103d592b50f000601a701b0e75db5fb2ef6cd1e9383148ea10e001401a701cd01001a01a70196010203000605b101109502000fcf2bf50986038ef8b090ff01efaed08a997db0e6f38738fef4cbc92298f993df0bb2fddbf50b84c1a3c72f000601d001d6eb8bed029ac0a0db01c9e4e0c15e95b5c912000501d001d7a5f11187adc908c7e1fb03d5cec70f000601d001c4ed5db5fb2efccf1e93831490eb0e001401d001cf01001a01d00194010200006f0404060c060113050f0801160101111f050d07140000001c02010f0e1816173908070201010e2c000a04f2010fd32bf90986038fdec793c301efebf7bef57dd0f5b9ab398dc182e522a1da9ba30bb5f3b3e10b87ab87eb2b000601a001d7e3d7f9029b88ceaf01ca98b7fd5eadc4e512000501a001ddefed118bdce508c9facf03d6c6eb0f000501a0019cecf95db5fb2f88d31e93831495ff0f001401a001d301001a01a0018f01000601a001db2c8109860391aaf598cb01f0e6c6a8ad7e9192c5f339aad9f19d22b39caaab0bbbdee3b90b8cfed0b32a0006019a01d9d4f091029c99a9d701caffe6f55edde39d120005019a01eb83e51194bb9d08ceabf703d8b7b30f0006019a01bd915db5fb2fa0db1e938314a0a70e000d019a01a1328f1e891e0fdb08001a019a018701010000000fe12c87098601f1c2c1b7b77ec1a8afa939c0ccc48722c0adf5d10bc08fa79b0b919da6e92b0006019601db89e2a3029d85ee9501cbcdaa8f5f81fa873899baff19f4f2df119b828708d1d0f503d9ebe92600050191019df9a35db5fb2fb2e11e938314a8850f000d019101a7328f1e891d0fe1080019019101108101010000010700810ff702000feb2c91098639e58bce8d22d6a0c8bb0bc7b5c2e90b98a5e1c306cafdf4f103bbf8b5a301cccec4e57989c8db3fb5e3851a85abd512ccfacf08d78ec7058df9dd0298a1f1019eddc15db5fb2fd0eb1e938314b4f70c81ed0683e702dee901d2bf6eed328f1e891a0feb0a8309a90983038101e701a5694d372321150f0b07050301130ff601020195002d0101000100
      (by decide) ⟨967, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block19 (.nil))
      30 2191 0x11ed02000ea72acd098612ebdcd0cc8b08c89ebbf48506a3f49aeed902edb4e9a6d701db9fd8e48172ec83eb9f3499eabcb11fa98cd7b70ab8aef2bd0a8de6afdf09b385b3bd03afa28ff5039181e6bf01b8ea86e96daf84d739a4ea895d000501b501cfeeb103000d01b5018fb0f55db5fb2b83a71e938312b8a30c81ed0692e102dee901d6c91b000801b501a701001a01b501ec01000507b201d502000eb72add09861380e696dbdb08d1e8d092b506aaf7b29ec902f0cdc5b0e701dd94f6b6f173ecbe84af34d49c99a11fcc90f5c70ac485d1ed0a998dc0ef09bdc782ed03b384c0a50394c2abcf01bab8e4d96ea9aee739e4f3f95c000501e401e1aba103000d01e40190d1a55db5fb2bb3b71e938312ccf30f000a01e401d8b902000801e401b701001a01e401d4010200000c11191707120e05030118011a0d070101160005160118010302101f0127040302081018120410000d0fe4010ec52aeb098613939ec489b108da99c1ecff06b18a96d8bb02f3b395f9d501deebc0afb374dcf0faad3587a7dac31feae4cff50acea1c5a70aa2ffdfed09c6e0b8a703b6aacacf0397cae88d01bbedd6eb6f94b3d555000901b201f0d0c303000d01b20191ddcf5db5fb2bddc51e938312def90f000b01b2018b01000801b201c501001a01b201bf01000601b201cb2af10986139b928eaf9f08dde5a9b8b106b3dbafbab502f4ccb8bdbb01dfc7bbbebd758d86e3e3359d9aadad1ff7f69b9b0ad2d289890aa79eb6a309cad9868903b7dfbce10398f3828301bcbb9a856fc2a3bb54000901b201f797ad03000e01b20199e15db5fb2befcb1e938312e6d70e000a01b201dae502000801b201cb01001a01b201b70100050eac010ecf2af5098613a0b4bff39308e097eebffd06b5bc95a6b102f5b2cfbfff01e084e2f39975ad95aa8735abe6e4c92080d7a2df0ad5c7e0f50aaa889ac709cda9b9f503b8d888ed0399e393a701bceef1c16fe0edff55000901b501fbc6c903000e01b501c1ed5db5fb2bfbcf1e938312ebeb0e000b01b501a101000801b501cf01001a01b501b10101000011af02000ed12af7098613a385d8d58d08e1b19183e306b6acc89caf02f5e5db81a101e0a3b6cdc775bd9ccd9935b38d8097208587e6c10ad782cceb0aabbd8cd909ced1d3eb03b994aef3039a9b9bf901bd88dd9f6ff093a15e000801b5010ffdde970883d1c908000a01b501d5f35db5fb2c81d11e938312eeb50c81ed11000801b501bf01000801b501d101001a01b501ae01000501b501a902000ed52afb098613a8a88a998108e3e3d68baf06b88dae88ab02f6cbf283e501e0e0de82a375ddab93bd35c1d9b7b3208de8ee850ad9f8a4d70aaea6f0fd09d1a287d703ba8cfaff039b8bad9d01bdbcb4db708edde558000901b501828db30884f1f907000901b50192fdff5db5fb2c8dd51e938312f3c90c83dd12000701b501dbfb02000801b501d501001a01b501a801000501b501a702000ed72afd098613aaf9a2fafb08e4fcf8cf9506b8fde0fea902f6fefdc58701e0ffb1dcd175edb2b6cf35c8ffd381209299b1e70adbb390cd0aafdbe38f09d2caa1cd03bac9a185039bc3b5ef01bdd6a0b9709e838758000901b50184a5810885fea307000a01b50192855db5fb2c93d71e938312f6930c85af11000701b501dc9902000801b501d701001a01b501a601000501b5019902000ee12b87098613b88f9ee4dd08eafba5a29306bdafdfcc9f02f8feb78bb101e298d4a0b776bdd6e6a935edbedd8720a88c84d10ae2d9ac9b0ab6e49de909d993a39b03bcf6dfa3039ddbe18901bed7bb8f70eabdb158000901b5018f9b87088bbbf507000901b50193f6a35db5fb2cb1e11e93831383850c8dc912000701b501ddaf02000801b501e101001a01b5019801000501b5018902000eed2b93098613c7f6b3b0b908f292f4b8f706c2d291909302fbb0fc92fd01e3d0cabecb779e82b9953699a482db20c2af9b9d0aebbab3df0abfa1cad509e184bedf03bfe0c3c703a0ac94f501bff2c1c371c69cfd58000901b5019ca8db089285f107000901b50194eec75db5fb2cd5ed1e93831392c10c97b512000701b501dee302000801b501ed01001a01b5018801020000118102000ef32b99098613cfe9fdd6a708f5dedc84a906c5a3a9f28d02fcca9ed6e301e4acc5cdd577ce98a2cb36af96d5c520cfc0e6c30aefeaf7c10ac3c0a18b09e4fd8cc103c195b5d903a1d4aeeb01c0c084dd71f48ce35e000901b501a2efc50895aaef07000a01b501aad95db5fb2ce7f31e9383139a9f0c9cab11000701b501dfbd02000801b501f301001901b501118002000501b501f902000ef92b9f098613d7ddc7fc9508f9aac3cfdb06c7f4c2d48702fde3c19ac901e588c0dcdf77feae8c8136c589a8af20dcd2b1e90af49bbba30ac7def7c109e8f5daa303c2caa7eb03a2fcc8e101c18dc7f772a1fcc958000901af01a9b6af0898cfed07000901af0195e6eb5db5fb2cf9f91e938313a1fd0ca1a112000701af01e09702000601af01210ef903001a01af01f80102000010e302000f8b2bb1098609848dfab1f106cfe88cf9f50381afa8e5fb01e79cb289fd798eefc8a33786e1a0ed21848793db0b81ad86c90ad4bafae340000601d801c6e8fea104000601d801c2f691c55afbb2ed08000901d801bd8aed08a2bee707000a01d8019ba15db5fb2db08b1e938313b9970e001401d8018b01001a01d801e2010200001605040a261d1205013006130c000000060d0105121c0215031717020813031002011228000a01b3010f8d2bb309860985a79cf5d706d0d8bfeff30381e2b4a79d01e7bb85e4ab799ef6ebb5378e87bcbb2188b7d7bd0b82e7f2bf0ad5efecf506cafdf4f103c7a5a4a70298ffa6fb01c38ffda35b87babb3899baff19c5e0d110bfa2bb08a3cb9103d38de70298a1f10197afa75db5fb2db68d1e938313bbe10c81ed0683e702dee901d2bf6ea1328f1e89200f8d0a8309a90983038101e701a5694d372321150f0b070503011310df010101a900330101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block20 (.nil))
      31 2122 0x13b302000db929df09861dc287d2ebe311daeafec0d50886b0d0e39b05f3ceaa95c702d7baf0a18901ce89dcfa9f6bf8f3dec13188b4cdef1db89fc8a909e88ac2e309c089aa8106cafdf4f10395ade3ab01e293d3c778b6c7c739f4a0bd20a7b0c10fe5c38566000e01bb01e2ab5db5fb28b8b91e93830b00170bd301b901001a01bb01b20102000013af02000dbb29e109861dc6b9d1b9d911ddbc97a2cf0887c9f3a78105f4bedd8bc502d7edfbe2ab01cea8b0d4cd6c88fb81d3318fdae9bd1dbcd08c8b09e9c5aed909c1be9c9308ec8abbd90395ea89b102f9ae93f301adf6cd956ed78e9964000901bc01e7efdf03000d01bc0186f6b15db5fb28bebb09001a01bc01bb01001a01bc01ae0102000001070081000dc529eb09861ddcb3cabfa711ead2938cb1088dc89ff9ff05f8f0dbd9bb02d9edb5a8d501cfc1d398b36cd99fb1ad31b499f3c31dd2c2def509f0ebcaa709c8c6d6ed08f2d3bda7039897c7cf02fbc6bf8d01aef7e7eb6fa9aae765000901bb01f3cfa103000d01bb0187dacf5db5fb28dcc509001a01bb01c501001a01bb019901010000138b02000dcd29f309861dedfbc4f6ff11f596f694990892adaa899705fcb2a7b1b302dbb9e3addd01d0bca281eb6d99bcbdf531d1b2e1fb1de484edfd09f6d6f9ff09ce9a9fb508f7f4a4ff039a88dfe702fda6e1d501afdf96e36feb8ebf64000907a401fd828903000e01bb01aae75db5fb28f4cd08001a01bb01cd01001901bb01138a02000501bb01ff02000dd329f909861dfb91c0e0e111fd8ac0ba870895f991d4c905ff83c093ad02dcd385f1c301d1989d90f56dc9d2a7ab31e7a5b4e51df196b9a309fb87bde109d2b8f5eb08fbecf2e1039bbdd1f902fecefbcb01b0acd9fd709cb9a15e000901bb01848802000e05e90188e6f95db5fb2986d309001a01bb01d301001a01bb01fe01000504ae01f302000dd929ff09861e88a7bccac31284fe8adff50899c4f99ffb0681d4d8f5a702ddeca8b5a901d1f4989fff6df9e890e131fd9887cf1dfea884c909ffb881c309d6d7cca108ffe5c0c3039cf2c48b02fff795c101b0fa9d9770cde4835e000901b8018b8ea503000e01b801a38b5db5fb2998d908001a01b801d901001a01b801f201020000000ddf2a8509861e95bdb8b4a5128cf1d585e3089d90e0ebad0684a5f1d7a102df85caf98f01d2d093af896ea9fdfa9732938adab91e8bb9cfef0a83e8c5a509daf6a2d70983de8ea5039ea7b69d03819fafb701b1c7e0b170ff8ee561000901bb019294b303000d01bb0189df9d5db5fb29aadf09001a01bb01df01001a01bb01e701000507e801c702000df12a9709861ebcffabf1cb12a4ccb3f7ad08a7f497cdc3068c99bbfd8f02e2d1b2c4c101d4e484dca76fbabfb6b932d4e2d2f71eb2eeb1e10a90fa90cb09e7d2a5f9098fc7f7cb03a2c68cd3038597fd9901b3b0a9ff72938f8b5e000801bb0110a7a6dd04000e01bb0193d35db5fb29e0f11e93830b000f01b8010707e8010df102001a01b801c60102000012bd02000df72a9d09861eca95a7dbad12acbffe9d9b08abbfff98f5068eead4df8902e3ead588a701d5bfffebb16fead59fef32ead5a5e11ebffffd870a95aad4ad09ebf0fcaf0993c0c5ad03a3fafee50386c0978f01b3fded996ac086a764001a01e301cfe5548cfb29f2f708001701e301f701001a01e301bc010200001504012f19050b030301160318040f030102120000000c020201310e0762060d2f070c0d29000b0392010dfb2aa109861ed2f9a4f79912b1e2afe18f08adf2c4a0c10690cbbacb8502e4d0ec8aeb01d5fda7a08d708ae3e69332f9a1dcfd1ec8e184cb0a98a0ac9909eedae0d3099690f99903a4f3caf10387b0a8b301b4b1c4d56aded0eb5b001901b5018bf7f1548cfb29fefb09001701b501fb01001a01b501b501000506ab010dfd2aa309861ed7aba3c58f12b4b3c8c38908af8be6e4a70691bbedc18302e583f7cc8d01d69bfafabb709aeb89a53380c7f8cb1ecd91c8ad0a99db988f09f08fd2e50997b9938f03a5aff0f70387e8b18501b4cbb0b36aedf68d3899baff5f000501dd01a9ed9703000d01dd018c8bf7548cfb2a84fd128bb50c81ed0683e702dee901d2bf18000701dd010dfd02001a01dd01b1010100000a0f021b1e120b010b2c05190c000000011a0a30131d11040314010221000e039c01892aaf09861ef1d79b98d312c49add8ee508b6a3b5fb8b0696de9f84f702e7b6bcd3d901d7d3f198cf70fb96dc9133acad9e9f1ee7b4def90aa2bc9fd309f8ccffd1099faaaed303a899d59b038ab8e4f101b5e6b6e76bc9d5d938acd7c75e000501b801af8c9f03000e01b801849b548cfb2aa9891291cd0c81ed0685ef02dee901d3871700080399018901001a01bb019d01010000128d02000e932ab909861f87d1949ea112d1b0d8f8c708bca1e2ce89069b909dd2ed02e9b5f69a8301d8ed93dcb571cbbb8beb33d0eca8a51efda7b1e30aa9e2bba109ffd5baab09a5f3b0a103aac793b9038cd1908b01b6e7d1bd6c96908338d4dddd68000501de01ba82a503000d01de018de8b95db5fb2ac7931e9383129ebf0c81ed068a9502dee901d49d1b000601de01220e9303001901de01128c010200001d0707011c0a0e0612182a010512060110000000060d1e0f010830090f26040501010e29000a01b9010e9f2ac5098612e197edc4a308c3b9b1e4ed06a0b2cf96e102ebe8bba1cf01daa589fac972abe6ded733fcd1cdf91f97cac8af0ab2c3c2e50a8892e79709ade4cbe503adb0f7dd038fa1c3f701b882d7f16cf1efcf3984e59119c5e0d10fc78ff90883d1c903d38de70298a1f1018ee0dd5db5fb2aeb9f1e938312adfb0c81ed068fa902dee901d5d16ea1328f1e89210e9f0a8309a90983038101e701a5694d372321150f0b070503011311f9010101af00350101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block21 (.nil))
      25 2082 0x10031812050529020116020f021308010311000d04f401cd28f309861bd4fc9dfbff10cccac597990bedc7c3d9db07c5dc88969705c498ecb2b302c1f482dcdd01c192b4eaeb6595eaf4f52dfea4fafb1bcbe2fcfd0999a0feff08f3e196b508a3e7a9ff02fbf5dce702e1a2b8d501d3fb88b367ced3bf60000501d101a3eef503001101d101a7e7548cfb25f3cd16defb0b000701d1019fed02000b01d101cd01001a01d101bb01010000090d061c1e0d0132120201020c12000703a40115ab02000cd328f909861be29299e5e110d4be8fbd870bf39a8b878507c9a7efe1c905c6ea8594ad02c38da5a0c301c1eeaff9f565c680deab2e9497cde51bd8f4c8a3099dd1c2e108f7ffeceb08a7dff7e102fdaacef902e2cad2cb01d4dffead67fffea165000501bd01b2a4ab03001101bd01e3f9548cfb2685d316e9e50b000801bd01b301000b01bd01d301001a01bd01aa0102000015a502000cd528fb09861be6c498b3d710d78fa89f810bf58af8969307cac192a5af05c7dab88aab02c3c0b0e1e501c28d83d4a365d68881bd2e9bbde9b31bdda58c85099f8caed708f9b4defd08a98891d702fde6f4ff02e382db9d01d581d0ab6890b7976a000501e601b78bbd03001001e6017ef7ff548cfb268bd516edb30c000701e601a1f502000b01e601d501001a01e601a40102000033020619141c3008040106060c00000016010306290101181008030c0917010c0c011228000a0984010cdb298109861bf3da949db910df82f2c4ef0bfaddbfc3bd07ce8cf9f0e105caabd0eca502c4d9d3a5cb01c2e8fee3ad66869deaf32eb1b0bc9d1beab6d7ab09a3bcf2b908fdd3b5b308ad80dfb902ff9be79102e4aaf59301d5e6c6a568c1e1f961000501c101c5c0f303001001c1017fb491548cfb269ddb16f89d0c000701c201a3bb02000b01c201db01001901c201159301010400060aad0114f902000ce5298b09861c89d48da38710ec98eeaed10c8491e18f8307d48ba6c3df05ceddcfba9b02c6d98cebf501c482a1a79366d6c29acd2ed5efc6a31c80a9aa9509aae38e870984dbf08d08b3c9e1870381c9a5af02e6c3a0ad01d78ee09b6993fec73899baff1eddc4cd6d001101b8018098af548cfb26bbe5178aa30c000701b801a68502000901b801220ce503001a01b801f80102000014c502000cf9299f09861cb5c7ffaea31186c4e6829507e087ffe9db05d7c1ccd68702cad7fff8c901c6b4e6aedf67f78afa812f9eeddaaf1cac8ecfe909b9afc5a30992ece5c108c0dbe4a30386a4a1eb02eaf3f6e101d9df94876ab8b7e364000501b5018dcc8103001101b50181e0eb548cfb26f7f917aeaf0c000701b501ab9902000b01b501f901001a01b501c401000502ed010cff29a509861cc2ddfb9885118eb8b0a88307e3d3e7b58d05da92e5b88102cbf1a2bcaf01c790e1bde968a7a0e3b72fb4e0ad991cb9a09b8f09bde0898509978bbbf708c4d4b2850387d993fd02ec9c90d701dac48a816ae9e2c55b000501b8019c81b703001201b8019cfd548cfb2789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801b50101000014ad02000d8329a909861ccbc1f8b3f11193dae1ebf707e686acbcd905dbf3cba3fd02ccd7b9bef301c7ce88f2c568c7afa9db2fc3ace4b51cc281a2d309c0d5e0f10999f5a09b08c7a4e5f10388d1e08902ed8ca1fb01db87adfd6b8ad4b164000501b501a5cfdb03001201b501c589548cfb27968317c0b50b000701b501ade302000b01b5018301001a01b501ac01020000000d8529ab09861ccff3f781e71196abfacdf107e79fcf80bf05dce3fe99fb02cd8ac5809501c7ecdcccf368d7b6cced2fcad380831cc6b1e6b509c290cce7099baa92ad08c8ccffe703898e868f02edc4aacd01dba8fffb6b9b8da73899baff1faab6ed0fa9ed976d000d01de0182d98f548cfb279c8517c4830c000601de0103aea503000b05fa018501001901de0114a7010100000411300201062a26080202040c0514000614011c060c010518170112060323030601011011000a05d3010d9d29c309861d84cbe6a8ef11b5faa3e5a907f5ceedae8705e7a8e1a1e302d1efcf8fad01cadcc9899b6a988df2c530a29dcbab1cfaf893cd09d3d2dbef09aca4ec8543000601b3018ee1ced701efa0fc8178b6c7c738fbd4b11fe48cc50fc4d19919000e01b301c9d7548cfb27e49d17efab0b001401b3019d01001a01b301ef0101000013e702000da129c709861d8dafe3c4db11bb9cd5a99d07f881b2b5d305e989c78ddf02d2d5e691f101cb99f0bdf76ab89cb8e930b0ea82c71d83d99b9109d6c8b3db09af8ed0a94c000601b4018fda9ae301defffbdf6d81aa9b398cf1c511000501b401c9aacd03000d01b40184f1e3548cfb27f0a117f6c70c001401b401a101001a01b401e60102000001070081000da329c909861d91e1e292d111bdedee8b9707f99ad4f9b905e9f9fa83dd02d388f1d39301cbb8c498a56ac8a3dbfb30b8909e951d8889def309d8839fd109b0c3c2bb06cafdf4f1039096c0e901dfa1cddd6d91e3913995c08f64000501b501cbd7a703000e01b50185e9548cfb27f6a317fa950b001201b501200da303001a01b501e101000501b5010dad29d309861da7dbdb989f11cb83e9f4f907ff9981ccb705eeabf8d1d302d588ab99bd01ccd1e6dc8b6b98c88bd530dccfa89b1d9dfcb1dd09dfa9bb9f09b7cbfd9508e2f1869f0392c3ff8702f6a5d7b501acc1db836de3ffdf3899baff19c5e0d10fd7b6e90883d1c903d38de70298a1f10185ea87548cfb2894ad188c9b0c81ed0683e702dee901d2bf6ea1328f1e89210dad0a8309a90983038101e701a5694d372321150f0b070503011313cb010101b2002f0101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block22 (.nil))
      27 2053 0xc8728ad09861abba6ced4dd0ff0b0e2b2eb0babd9d8c8f1079be7cfd1a505a5baf690f903e3f39dc2fb02b3f7eff0b702a2abc4f4fd01b8e1c390a160e3eca6ff2bfeebb4d11ab2c0b99708e695bddd08c2a5fbbf56000601dd01ebb7a99504000601dd019be0ed8904000901dd01e9b5b90ab18fe707000501dd01d187dd78ea9570ad9f24a1871e938315e0d112000701dd01a5f502000601dd01a31e89240c8706001a01dd01a1010100001401050612051f213201040f02040e14000b0aeb018d28b309861ac8bccabebf0ff8a4acd8d90bb1ac9ff69b079fb3b79cd705a88c8ef2f303e5e48ad28902b59192b49d02a3bc86b19f01b9bdbe9fab61948290b52c94de87bb1abfd284bd08eac681bf08c6c4d1f554000601c201ecec9ba704000701c201aeb0a303000901c201f3a4b30ab6a5ad07000501c201d2afbf79a6a770e59524b38d1e938315ebbb12000701c201a7c702000601c201c11e89240c8d06001901c201178b020005038101fd02000c9128b709861ad1a0c7daab0ffdc6de9ccd0bb58dfa94b707a1e5fca4a305a9ecf4deef03e784d3b1bd02b5f7a9b6e101b9fae5d48761b490d6d92ca3aabed71ac8b38c8108edbbd9ab08c9aeb69952000601bf01ede4e7b304000601bf019ce287df04000801bf0113f9eeaf0ab9deb108000501bf01d39fab79ceb3718ab924bf911e938315f2d712000701bf01a8d302000601bf01d51e89230c9106001a01bf01fc0100060698019728bd09861adeb6c3c48d1085baa8c2bb0bbae0c1c1e107a5b1e3efd505acbe8dc0e903e8f5c0c0cb02b790cbfac701bad6e0e39161e4a6c08f2cb99d91c11ad5c4d7a708f1ec9d8d08cdcd8ccf4e000601c201ef99d9c504000601c2019dafcaf904000901c20183dda90abef3f707000501c201d4c78d7a8ac571c2af24d1971e938315fdc112000701c201aaa502000501c2013cf31e89230c9707001a01c201e70101000016cd02000c9f28c509861aeffebdfbe5108fff8bcaa30bc2a3f5fe9907aa96edfeed05afffd998e103ebb6d1ffb302b8dcf9ffcf01bbd1afccc962a4c3ccd72cd6b5fff91ae786e6af08f7d7cce508d3a0d59758000601da01f18af1dd04000701da018ad5b303000901da0190f1a109e78e9d07000501da01d6a6e57adadd6ebbdd24e99f1e9383168bf912000701da01acbd02000601da019b1e89230c9f06001a01da01cc010200000b103304190705062e0504060a0101011016000704c90116bf02000ca328c909861af8e2bb97d11095a1bd8e970bc685d09cb507acc9b386b905b1e0bf84dd03ecd79adee702b9c391829301bc8ed781a562c4d292fb2ce582b7951aefe7edf308facda4d108d68ab9bb06cafdf4f102f283bde90298ffa6fb0193badce74cd1a1f3289297ed1497bb9d09eaa8a9058df9dd02d796d17b82e96edfe924f5a31e9383169395018e000701bd01adc902000501bd013daf1e89230ca307001a01bd01be0102000016a502000cab28d109861b8aaab5cfa9109fe6a095ff0bcdc984d8ed07b1aebd95d105b5a28adcd502bb8fbf879b01bd89a5eadd6384ef9fc32d829ba5cd1b81a9fcfb0980b8d4a908dbde8283088dbbf1a902f3f4d68102d9e9a5e301cfbf96d565b78be93899baff1fb88f8972001101ba01d381548cfb258dab16a1cd0b000701ba01af01000c04c001ab01001a01ba01a401020000000caf28d509861b938eb2eb9510a588d1d9f30bd1aadef78907b3e1829d9d05b782f0c8d102bbf5d689df01bdc6cd9fb963a4fde5e72d90e7dce91b8a8b84bf0983aeac9508dec7e6a708908ca59502f4eda28d02dad9b78701d082bad165d7fdd567000501cc01dbe3e703001001cc017bfb8d548cfb2599af16a8e90c000701cc01988f02000b01cc01af01001901cc0116970101000013094b2302270604080f000b038a01bd28e309861bb1eca98ccf10b7c0ff87c90bdec0dae0eb07bc91f3f7e705bd95d582c302bedba6d2cd01bf9d9797fb6495b0dbe52dc3f39e8b1ba8dedeed098dca9fcf08e8ba85a50899a5dacf02f893acb702dde1f3c501d1edf8c366cb8c8f3899baff1dfdb5e568001101ba0187b7548cfb25c3bd16c28b0b000701ba019bdd02000b01ba01bd01001a01ba01eb010006038a01c128e709861bbad0a6a8bb10bce3b0cbbd0be2a2b4ff8707bec4b8ffb305bef6baeebf02bfc1bdd59101bfdabeccd764b5bfa2892dd2bfd5a71bb1bfe6b10990bff7bb08eba3e9c9089bf68ebb02f98bf8c302ded284e901d2b19cbf66ebfdfb60000501d00187848903001101d001afc3548cfb25cfc116c9a70b000701d0019ce102000b01d001c101001a01d001df010100000513070c3308010a261201060c12000a02fb010cc728ed09861bc7e6a2929d10c4d6faf1ab0be7f4fcacb107c290a0cae505c1c7d3d0b902c0dae098f701c0b6b9dbe164e5d58bbf2de8b2a8911bbed1b1d70994f0bb9d08efc2bfff089feedc9d02fac0ead502dffa9edf01d39692b9679da8dd61000501ba0195b9bf03001101ba01ebd5548cfb25e1c716d4910b000801ba01a701000b01ba01c701001a01ba01cd01000501ba010cc928ef09861bcc98a0e09310c7a893d3a50be9e5e9bbbf07c3a9c38ecb05c2b886c6b702c18debda9901c0d58db68f64f5dcaed12defd8c3df1bc381f5b90996aba79308f0f7b29108a196f69302fafd90db02e0b2a7b101d3b7e4b767ade1d33899baff1e9aa0d10fa9ed970883d1c903d38de70298a1f17dffdb548cfb25e7c916d7df0c81ed0683e7039ee901d2bf6ea1328f1e89220cc90a8309a90983038101e701a5694d372321150f0b070503011315c7010101b7002f0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block23 (.nil))
      30 3847 0x1ad7020004000601e70118e8c791b8bd0ef1f7bdd58b0ad1b0e2f3d112000c01d50103c5e5cbd19b06000601cf010290a3adb0dd06000601c9017be1c3969305000501c40139e0db8aab05001401bf0107b6dec2bd0500050390010a01b501050390010501b00101be92f3d905003d01ab012a0ba703001a03a301d6010dad024ab9d5b4a9b70ba727cd098606e2aad69b8504fba7e9f1d902a0e3c7b3d701ada2919f815ae18f909f29a0c187b118e0a784b708a08d81bd07febb94df02d4e986f502bcf4ebbf01ccbf849351000503a301b0fbf31efdf4ff11a4d0ab0986ffb504b6c7c902bc8bbd71a7f569aebf2280a71e938314b3b126000701f8018bd502000601f801c31e891f0ba706001a03a301ab010400001ac1020009000601fa0118f1ab8ed4a90ef799ef98ff0ad592bd91ed12000c01e80103c78694b0cf06000601e201029183d983c906000601dc017c8da8bbe705000501d70139f592f19f05001401d20107b9aef6a905000503a0010a01c801050c87010501c30101bed697d50500060c870192bc91a5018898fecf78b6c7c75d9ad0e911003901ab012e0bab03001a038301c0010da1024ad481abfcfb0bab27d1098606e4dd9ba2d104fd88cfddd502a1c9deb69b01addfb8d3dd5b819dd6c329af8dbecd18e9888bfb08a382d9a90881a4f98302d5e1d38102bde4fce301cd87b1e751000501d801c7b2c71f88f0a311aadf9f098a99c104b8908502bcfba971d08169d3e3228cab1e938314bacd26000701d8018ce102000601d801d71e891f0bab06001a038301a0010400000006000601dd0118f5dd8da29f0ef9eb87faf90ad783aaa0fb12000c01cb0103c7d6b8e0a906000601c5010291b3eeecff06000601bf017ca39b8ed105000501ba0139ffaee4d905001401b50107bad7900400061dec014c01ab01280bad03001a02f401b5010d9d024ae197a7e6dd0bad27d3098606e5f6bde6b704fdf982d3d302a1fce9f7bd01adfe8cae8b5b91a4f9d529b6b3da9b18edb8cfdd08a4bdc59f0882d9eb9502d69df98702be9d85b501cdabc8d151000501c901d2cdf11f8eadf511ade6d9098be6c704b8f4a302bdb39f71e48769e6b52292ad1e938314be9b26000701c9018da702000601c901e11e891f0bad06001a02ee019a01000502ee010601ce011982f3898c810f81ded2a0e70adcd5f1cea506e9c2a5b1e918000601b60103c9c7a5efb706000601b0010292c4b0a9a106000601aa017ce4f3878f05006501a5012501001b01a5011a95010d9d024b88d99ba4830bb327d909860580ca9bb5cd02a3968cbba301aeda87bd955bc1bae38b29cca6ad8518faca9b8308a8ee89810886f8c1cb02d7d2eb9902bfc59fab01ce988d8f78b6c7c73ff49fef1f9ee6eb11b6fd870990cdd904bba0fd02bedb8172a0996a9eab22a4b31e938314c98577000701ce018ef902000501ce0138ff1e891e0bb307001901ce010d8a010300000007000601d301199d9f80dfc50f91c5e6ecc30ae7fb80a8f906f0d9f4c8cd18000601bb0103cda9808dd306000601b5010294e5b3a1e506000601af017de8a2f88b05000501aa013adba9f3e305006001a501260bbf03001a03ad01d7010cf9024bd7dd829ecf0bbf27e509860585ecccf9c102a5c8d1c2ef01b091fddba95ca1e6b5f729f88bd2d91994edb1cf08b1cf90c5088fb5eeb702dabccfbd02c295d39701cff1968b78b6c7c740b7c3eb1fbfd8d711c9a9e3099a9bfd04bffab102c1aac57398bd6b8e9722c8bf1e938314ded9760007028801929d020006028801bb1e891e0bbf06001a03c101eb01000506e301a70200030006029d0119b398f9e5930f9edbe2d6a50af1afa1f4bf06f6d8a19bcb18000602850103d0bab5fc9506000601ff010296d6a0b0f306000601f9017ed5e0969d05000501f4013b8eb5b58505001401ef0107cd89fb9305000506e3010a01e5010506e3010601e001c2cee5b70400060a860195bfe1a704000501d101050a860191a6d358bb8b994cd1a1f345e282df40efccbd3899baff17003501b901320bc903001a03b501a601050402020201030d0e1b0202131005040402010114054c99caedafb90bc927ef0986058a9ecbc7b702a7c88b899901b1aba09f8f5cf28ae5d12a9ccadcdf19aae084b908b8f5ac930896bea99102dcea8ddb02c4adfeb101d1a6889d018b81b69545e282df1fdb8cf11383baf709fbdbe973000601fc01c29373fcdb6bebb122e6c91e938314f0df11000701fc0194fb02000601fc01ed1e891e0bc906001a03a201d30104000019263503020c1d14010501050c00000043051101061813040109141303160e24000a06a0010601d90119b7caf8b3890fa1acfbb89f0af3a08f83cd06f7f1c3dfb118000601c10103d18adaabef06000601bb01029786b69aa906000601b5017eebd2e98705000501b0013b98d1a8bf05001401ab0107ceb2958905004d01a601270bcb03001a038c019d010cd3024ca6e0e9999b0bcb27f10986058b8efebdb502a7fb96cabb01b1c9f3f9bd5d829288e32aa3f0f8ad19af90c89b08bab098890897f39ba302dda6b3e102c4e6878301d1ca9f87018b99b9ef45ee8aad1fe0cac31386dff509fdb8ab60000501e601c3fa897490e16bfe8322eccb1e938314f4ad12000701e60195c102000501e60139f71e891e0bcb07001a038c01ce01030000198b020009000601e80119c0aef5cef50fa6cfacfc930af781e9a1e906faa488e6fd18000601d00103d2aba38ba306000601ca010297e6e1ed9506000601c4017f97b88edb05000501bf013bad898fb305001401ba0107d182c8f505000503a3010a01b0010503a3010601ab01c3b3dbb104003e01a6012a0bcf03001a03d1018a010cc7024cc18ce0ecdf0bcf27f50986058cefe4a9b102a8e1adccff01b2879bae995da2a0cf872ab2bdafc919b7f1cfdf08bda5eff5089adcffc702de9effed02c5d698a701d292ccdb018bc9c1a3468699c91febc5e7138da9f10a80f1af60000502ab01c4e9f574b8ed6ca3a722f8cf1e938314fbc912000702ab0196cd02000602ab018b1e891e0bcf06001a03cb01c5010400000e030601180e3603011106190211050115000b0ed7010602960119c4e0f49ceb0fa9a0c5de8d0af8f2d6b0f706fbbdabaae3058de0979faf03d2fbc7bafd24000601f201029896f7d6cb06000601ec017fadaae1c505000501e7013bb7a582ed05001401e20107d2aae2eb05000b01dd01c68ea0f904000601d801d2b6e3c501c3d5adaf09000606ab0196a7909f04000501c40178b6c7c75fd38aab58f8a0a14cd1a1f34692a197419cb9e53899baff328d85b52ecb96ff289297ed28003501a0013501001b01a0011981010cc1024ccea2dcd6c10bd127f7098602a994b98ea101b2a5ef88c75db2a7f2992ab9e3cb9719bca293c108bee0dbeb089c91f1d937000601d601dedba5f304000601d6018be1c4fd4692a1971ff183b91390ceef0a82cdf114000501d601c5a1eb74ccf36cb5f922fed11e938314ff9712000701d601979302000601d601951e891d0bd106001a02f601c0010300000107008118ef02000d000601d40119cdc4f1b8d70faec2f7a2810afcd4b0cf9306fdeff0b2af058fc0fd8bab03d49c909ab124000601b0010298f7a3a9b706000601aa017fd990879905000501a5013bcbdce9e105006101a001260bd503001a039901ee010cbd024ce8ced4aa850bd527fb098602a9fad090e501b2e396bda35dd2b6b8bd2ac8b082b319c5839b8508c1d6b3d7089efbd535000704f101dfd3f1ff04000703990191ccb146aab0b31ffbfedd139798eb0a8686f513000501f901c691d774f4ff6cdb9d238ad51e93831586b312000701f901989f02000601f901a91e891d0bd506001a039901b7010005039901d5020003000601fb0119dadaeda2b90fb6b6c1c7ef0b82a6f7fcbd0781bbd7fde105929295eda503d68cfda9bf24000601d701029a87e4e5d906000601d10101809ae7ffd706000501cb013beab0c48f05001401c60107d8f3e4b905000b01c101c8a6cc9304000601bc01d3ebd5d701c4fdc7a509000603990197a8aaf504000501a80178b6c7c760a5a6f908003901a0012e0bdb03001a039901d4010cab024d9090c7e7ab0bdb2881098602ab93f2d4cb01b3bf91ccad5e82cca1f32adea2d59d19d294e6ab08c686f7b908a39aacb336000601d801e188e49104000601dd018cd9d7bf46cec79d208cb7d313a187e50a8b9cbb14000501f901c7b9b975b1916d9393239cdb1e938315919d12000701f90199f102000501f9013ac71e891d0bdb07001a039301aa0104000018a1020009000601fb0119f586e4f5fd0fc69dd693cb0b8dcc86d7910788d3a794c50597b4c7b19903d9eed7c7db02adc6b7dc97029ca8e7de9d30000601cb0101819e97f0d306000501c5013ca7d7f8eb05001401c00107e0e4fffd05000b01bb01caf6ffff04000601b601d5c4ded301c6c7b39901a8ccb0fd0198c3b1a913000501a20178b6c7c76187fcbd080039019a012e01001b019a0118a0010c91024ddf94aee1f70be7288d098601b4f787eac15ee2f7f4df2b8a87faf119ecb7fcf708cee7fefd08abd7d99f31000601d301e3f2c8b504000601d3018de9eddb4796f4f120ada9bf13b4e5d90a95c7c714000501d301ca88fd76a9b56e82ff23c0e71e938315a6f112000701d3019d9502000601d301831e891c0be706001901d3010c900104000017ef02000bf3289909861a8fb2dcc9c10fd684eadfa70b98f195b1e5078feaf6aba9059cd6f8f58d03ddd0b1e5f702aff8fce3e3029ec9ead6e101b6aefe88d50182a1c7e1cf5fc3a3c7cb3ce4ffadc72bb5eda0c51a86db93c308d7c986c108b495868b6a000601fc01e6dcacd904000601fc0199deb7dd04000901fc01c8c3cd0a9ff2d307000501fc01ccd8c177a1d96ef2eb23e4f31e938315bcc512000701fc01a0b902000601fc01bf1e89260bf306001a01fc01ee010bfb020300001408100a0c05072f01151b030b040403100000000f050110200e087802181701030c0604102d000a01d2010bfb28a109861aa0fad781990fe0c9cde78f0ba0b4c9ee9d0794d080bac105a098c4cd8503e091c3a4df02b1c5aae8eb02a08ac1fcb901b7a9ccf28d0182f992acf76083c0d4932bd3868efd1a989da2cb08ddb4b69908b9e8ced306cafdf4f102e8cdc4f10298ffa6fb019ac5e6d54cd1a1f3289297ed13d5d7c50aa6e4db058df9dd02ceb89977f1f16fbdb323fcfb1e938315cafd0c81ed0683e703a2d101d2bf6ea13be71e89250bfb0a8309a90983038101e701a5694d372321150f0b070503011317cf010101c800330101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block24 (.nil))
      19 2375 0x10302180e3a160116030c0205060e0f000907b2011d83020004000601dd0117ff97b2eaad06000601d7010aa49ca8898106000c01d10103b6dee2d8ab06000601cb0102879fa1cecd06000601c50177d483d2a305000501c00137ebbdb7bb05001401bb01079799d4ad0500050389014c01b1012801001b01b1011d82010ec50247fdc698bf870af7279d09860eb2daeba69b06c5cc99bff504e69ea3e289029799b395a701a7c2b8a6b157dfe0c4ef27f1abf0e117f79aaa8707fd88e3ad07dcc5e1af02c9c1f5e502b2b39c8f01c5dae0a358000503f201a3ec831dfaadcf10db9dbb08e0c6a504a3e1f902b1cdad6dc6e565ef8f20eff71e938313dce126000602c10102fec503000502c10136d31e89200af707001a03f201c1010400000006000602c601189591abeffb06000602c0010aadd0c9d4c706000c02ba0103b9f098c6ed06000602b4010289908edddb06000602ae0178c1c0f0b505000502a901389ec8f8dd05001402a401079de2d5fb05000504a8010a029a010504a8010502950101b993ddff05000604a8018e9dbaef0184a0b0ed78b6c7c75ac1a5bb5494cdd14cd1a1f342aff0e73ddbf4d521000504a801b4bea52c8ae5cf07000504a80195e1e91cb98be31c86ef9b1ab9d6c919c5e0d1188af4db128d87bf10eac2dd0fa9ed970cf785ad0c82f8e70af9a9b509bdd9a108e8c7c30883d1c93b002901b1014101001b01b1011cbd010e9f0248bfb483cff10b8127a709860ebff0e78ffd06cbcac692f304ead0a2afff029998ecdbd101a8dbdaea9758b084f4c92895eafae7188d8cfcf10884aefefb07e3ce9c8902cbefb48302b4cbc7a901c78fd2b578b6c7c73ddbf4d51e95e1e910eac2dd08e8c7c304a7d78f02b3e4fb6eab8366cca9218e811e938313eee70183000702d30181a302000602d301851e89200b8106001902d3010e9e010300003e0401030216021701181102050c03021f021205141b00051601221a09090302161b0e22020a020603021011000c0eb7010602b30118b3efa291b50ed2a994bdd30abae6c5bea912000c02a10103bea29794e3060006029b01028be1a7bfd506000602950179dae3b49b05000502900138e68ca0f3050014028b0107a6fc8bb505000506f2010a0281010506f2010501fc0101baff9bf105000606f2018fd2ad810185c8cae309000506f201b4b3f554ffd2bf07000506f20184a6893eaab3fb3899baff2ff0e4ab2cc2eea1289297ed1ebc91a71cdda2cd1caac6951adba8c727003101bc01380b8f03001a03a701e30101020202040c37320102040702261e0801021205499bcde6b49f0b8f27b5098606d3fbb7edbd04f0e386e9f1029bfebda4bf01aab2a4e2d959a0b7eac728c8f6bc8918abe0d79f088ecaf2b507edc0bb8702cf95bead02b7d483e701c98cf29b62000501eb01aab3fb1ebc91a710fff6f308f3e2ed04ad94e102b6ecb56fb7ad67cee721b88f1e938314888926000701eb01858d02000601eb01cb1e891f0b8f06001a039601f1010300000a03020518100818482a0612200e040515000b06d801cb020003000601d30118bcd39fada10ed7cbc681c70abec89fdcc512000c01c10103bfc2dff49706000601bb01028cc1d392c106000601b5017a86c8d9ef05000501b00138fac487e705006001ab01260b9303001a03af01ca010df10249b5f9de87e30b9327b9098606d6adfcf58904f2c3ecd5ed029ce4d4a78301aaefcc97b559c0c6b0eb28d7c2f3a518b4c1dee30891c0caa107f0aa9fab02d08e8ab902b8c4958b01c9d59fef51000503c201c0eacf1ec78ccb118685e708f6fcf904aedd9d02b7dca16fdfb967f48b21c4931e9383148fa526000802840199010006028401df1e891f0b9306001a03c201e5010400001bbf020009000602990118c1859dfb970eda9cdee3c10ac0b98cebd312000c02870103c09384a3f1060006028101028cf1e8fbf706000601fb017a9cbbacd905000501f6013984dffba105001401f10107aaf4d99705000503dc010a01e7010503dc010501e20101bbe491eb05000703dc019ff09b018690d5f178b6c7c75be5ded755adc2a514000503dc01a8bcf303003901be01310b9503001a03dc01be0105041106020e08080b02021f0101020304040301140549c38fd9f1c50b9527bb098606d7c79fb8ef04f3b49fcbeb029d97dfe8a501ab8e9ff1e359d0cdd3fd28dee98ef318b8f2a2c50892fbb69707f1df91bd02d0cab0bf02b8fc9ddd01c9f9b6d964000503d801cc85f91eccca9d11898da108f8c9ff04afc1bb02b894976ff3bf6886dd21ca951e93831492f3260007029e0186df020006029e01e91e891f0b9506001a03d801df010400001404040216020413163318040a0802011016000903ea011ba7020004000602950118c9e99b97830edfbf90a7b50ac49ae789ef12000c02830103c1b3cd83a506000601fd01028dd294cee306000601f7017ac8a0d2ad05000501f201399997e29505001401ed0107adc58d8305000503e9010a01e3010298ffa6fb05000501de0101bca7b5e701a8ccb0fd0190d3c7d70186c0dda578b6c7c75c86d0c355cc8ce94cd1a1f343c0cc8f28003901ba01310b9903001a03c001a601070403010b0a1e070912150103020202100549ddbbd1c5890b9927bf098606d9f9e4c0bb04f59585b7e7029dfdf6eae901abcbc7a6bf59f0dc9aa128edb5c68f18c1d3aa890895f18e8307f4c8f5e102d1c2fccb02b9ecaf8101cac1e4ad78b6c7c73ee2bccd1ed7c5c1118f9c9508fbe48b04b189f702b98483709bcb68ac8121d6991e9383149a8f018b000702860187eb02000502860137fd1e891f0b9907001a03b101d301040000040f01161b331503090f020c060301011016000512010f1f100a08100a3e061101010c0d000c038c010601dd0118d6ff9780e50ee7b2dacda30ac9edaeb79912000c01cb0103c3a4ba92b306000601c501028ee2d68b8506000601bf017b89f8caeb05000501ba0139b7ebbcc305001401b50107b1bddae506cafdf4f10a004c01ab012801001b01ab011b83010dc5024a84fdc582af0b9f27c5098606ddc5cc8bed04f7e69e99e1029f9799aecf01aca7c2b5c95aa0f283d72983a898f918cee4f5af089aa1d1e507f8e7cc9702d2f7eedd02bb94c8f701cbaea8eb78b6c7c73f848ecb1ee7feb71198b2c30980cb9d04b3b6d102baabe570d7dd68e3f721e89f1e938314a4f90c81ed0683e70389bd01d2bf6ea1389b1e891f0b9f0a8309a90983038101e701a5694d372321150f0b07050301130dc1010301af001b0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block25 (.nil))
      18 1862 0x428081d5e1104050a09050c0e06060b10000a07950122b5020004000602890116d3f9e98bb306000602830109daeb88bbdf06000c01fd01039ea3d893f506000701f701f8c8cebf9305000601f10170fe8cb3fd05000501ec0134dcfda0e505001901e70106cafdf4f105000a01e2010298ffa6fb05000501dd0101adcbc6d701a8ccb0fd0185acb6c77bff8df578b6c7c754eddcf34ef3e5f94cd1a1f33e9da1ff39eec29d3899baff2f003501b6013201001b01b60122b401119b0243fbedbba2990aa926cf09860dcbfca5ba850696f2d6ebeb04c3fee1e8d70287d0f2a3f9019e96f7e2af52edc4eab125d4d9bbff16ccb5d79907c491f2b307a5b6fdf106e3f9e1b302b792a9fb02a1a8cb9101bad7e5fd54eddcf339eec29d1ca4c9d10fe3fae508a289bb04859ce702a0c8b367b8fb6098911f85a91e938312cfff0188000701f201e99b02000601f201cd1bfb210aa906001901f201119a010400000c060416150801022e2c040b010705011017000b0a900121f3020004000601d80116e18fe4f59506000601d20109e0bdcfe98906000c01cc0103a094c5a38306000701c601f9d98ffbb505000601c00171bfe4acbb05000501bb0134fbd0fb9305006501b6012701001b01b60121f20111830244a3afaedfbf0aaf26d509860dd3efefdff3069abebeb79d04c6cffacad10288ea94e7df019ef2f2f1b9539ddad3e725eacc8ee916d9c7a2bf07c8c2b69507a9d5d4a706e7f2af9502b8c79c8d02a2d0e58701bbc4aabb559f87d53a90949b1cb582c70fed919308a6f0cd0487c9c102a1f09567f58d60d0871f97af1e938312dae901880007028701eaed01d2bf66c333eb1bfb210aaf0e001902870110f9010400000b0b081101182605040f0a180d010615000703b8011c020202020a0e180f12090501182f021011000e0ab4010601d80117abe1cda1eb06000601d2010a80bc8ee9f706000c01cc0103aae9afcdfd06000601c60102808c82fbcb06000601c00174b481acc505000501bb0136a9aba5ed05001401b60106fe9de7eb05004c01b1012701001b01b1011fab010fdb024683a4e7e5c10ad126f709860e80d494e18d06aeec89b7e304d5c6dca0af028fced8bda101a2fc81f1c755aed6a99926e6d5e49717a480a2c107e1aae0eb07c1d8e8d902c0c8a2f302aa89f7f901c0abaec558000501eb01cee4e51d929ab910a18fed08c28eb30494f1bf02a9a6eb6ac9f3638cf91ffdd11e938313989726000701eb01f49302000601eb01951bfb200ad106001a039c01d5010300001e0119021d12010e08022004020204051000000019000703b601f9020003000601d30117b8f7c98bcd06000601cd010a868ed697a106000c01c70103acda9cdd8b06000601c10102819cc4b7ed06000601bb0174f5d9a58305000501b60136c7ff809b05006001b101260ad703001a03b601f8010fc30246aae6dba2e70ad726fd09860e88c7df86fb06b2b7f1839504d897f582a90290e7fb818701a3d7fd80d155deec92cf26fcc8b78117b191ede707e5dba4cd07c5f7bf8f02c1fd958502abb291ef01c197f38378b6c7c73bf0b6e31da2d3af10aaa69b08c6f5c504979e9902aacecd6b868563c4ef208fd71e938313a38101820007028501f5e5020006028501b31bfb200ad706001a03b601bc01040000030b1a010f0a18180e08021410010b0110160005140103012a0403146404080c3008060b0e0f000509010107008104000603a9011ec7020004000601d30117c68dc4f5af06000601cd010a8be19dc4cb06000c01c70103aecb89ec9906000601c1010282ad85f48f06000601bb0175b7b19dc105000501b60136e6d2dac905006001b101260add03001a03dd01c6010fb50246d2a8cee08d0add278309860e90bba9ace906b683d8cec704dae98de4a30292819dc4ed01a4b3f88fdb568f81fc852792bb89eb17bea3b98d07ea8be8af07ca9695c502c3b2879702acdaabe501c284b7c157000502ac019288e11db38ca510b3bcc908cbdcd70499caf302abf6af6bc29763fce520a1dd1e938313adeb26000702ac01f7b702000602ac01d11bfb200add06001a03dd01a30104000011010a021e280205210919020b010704100000000e0a2e1a0f2910090d0101240009300105010319141008045e15020201131904020606050105161700051201650f1930150b1318100602010c0d000e038a010601d30117d7d5bfad8706000601cd010a93a4d2818306000c01c70103b18c9bab8106000601c1010283eddd99e706000601bb01768efbe8e905000501b601378fc2a8b105006001b1012601001b01b1011e87010f8b02478780be87950ae5278b09860e9b808cb4d106bae8e2dddf04deaad9bc9b0293cdcbc9f501a5aec6f99356cf9f88cd27afd3f8a317cfe5c89507eff7988707cfe9de8d02c5a39faf02aebacead01c39592e978b6c7c73cbef6891dc982ed10bfdab108d290ef049cdbeb02add6876c92af64c7ad20b9e51e938313bca30c81ed0683e702f9cf01d2bf6ea135f91bfb200ae50a8309a90983038101e701a5694d372321150f0b07050301130f83010301b500170101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,2,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0x119b02000506018b0201000011830700050601fb0100050601e50100051e01e3020b0a020419130e030c0c0a01310d06061200062a01cf0100050601cd0100050601b30100053201ad0212081812051904120115041a02090b01101300051401a302280c210114122503050201010c0f00053b019d01000506019901000535019702100d070a0d0118141b01073d04010e051095020300001093021b02280c0210054b010d060203010e050200001089020100001083020100000ff90210041408181017081801180401070b0210050ff702035300430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,2,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block27 (.nil))
      36 207 0x138d0201000013810800050601f70100050601eb0100051b01cb02170c0d370f0115280c010a0512c90203000012bf1600052001b9020f0220182608110104041701040801030801121500051c0105660112a1021b0702111c0318162f030c0104080e05020000128f1800051e01fd02150d0204100c1006271b240109010101101300052601ef0100050601d70100052001c302050507041428080b0d061216020c01030702120502000011bb1b00050601b50100050601b10100050601ab0201000011a902010900450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block28 (.nil))
      35 306 0x15e30200052101d10207040c13040218141c30020c03010601100515cf1600051f01cb0100053a01c1020420181004040927060d08090c010e0515bd1400051b01af023b0b1a04100404250718180d05050101100515ab0203000015a9020100001599026b030e14100404141c04141808110e0515970210040c021014042907141e0b05040201100504000014fd02040d05080c4a1c14150402020c0514fb5e00051b01c90100051b01bb0213021a021311452205010a0514b90203000014b10201000014ab1c00051c01f302090f0612151718010318250102090e0502000013eb1700052101e50207101914042a0302151c02020d030401100513e30203000013cf1c00050601b70100050601b302010000139d021e171012020903011818031103020e05139b02031c00450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block29 (.nil))
      36 283 0x19ad0200051c01a302120a060f0132240c18020b0605010e050200001991020100001987021412080d3d35040c01030a0519832c00051b01f5021d01040214170511071701132b040403100518f30203000018db0201000018a702380e1a0612151a0118180e0303020201100518a53700053d01f50100051e01d50217010b110a0e18181818020b01050402100502000017a70201000017910216020f4a06012f040e01030201010e05178d0203000017833800050601ed0100050601d10100052301c3026e061c14042902050e050104180d07010301120516bf0203000016a902010000169d0214061a0514180b0d17010c0b01010e05169b0203000015f102150d3e2102010e09160302170c0515ed02035000450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,2,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block30 (.nil))
      36 2529 0x22d702000aa726cd098601e2948bd1e0a54bb1aec5f5b748fe80fbd99d43eed7bfb8b718aa80a99ddf16cfc7eabdbd0eccb3b2abb906d1a2ffcdf704c38eaef2d9029b8bd599fd019df8a4888152ddbdc79f28b8c383db16c88593b7088ba780df07c2d786bd02b6d683f56b000701d401b3cf937be78a9b3e919ab11c9f8bff10f9879913000501d40184b8c903000501d401a4f564bc891effa71e938312ccb10e000701d401e8d502000601d401c31bfb260aa706001a01d401d60102000022c102000aa926cf098601e2bffe88ffcb4bbfffadd599498c968fe3d343fbedbba29918aedcdacbf116d3f9e98bb30ecf9e8393f706d2c7ea94d904c3fee1e8d7029bc2ce86f3019e96f7e2af52edc4eab128c0afdcb516ccb5d799088ceff8f107c491f2b302b792a9fb70000601d401bad7e5fd7bff8df53e9da1ff1ca4c9d110fcac9714000501d401859ce703000501d401b8fb64bc891f85a91e938312cfff0e000701d401e99b02000601d401cd1bfb260aa906001901d40122c00102000021ff02000aaf26d5098601e3c3d5aeddbd4bebf1e4f4bf49b6d5cc82f544a3afaedfbf18bcf1eed6a716e18fe4f5950ed7ddf5cdb106d6b6a9e8ff04c6cffacad1029ce7b8cdd5019ef2f2f1b9539ddad3e728d7f5e6c316d9c7a2bf0891cae1a707c8c2b69502b8c79c8d71000601cb01bbc4aabb7cc799833ec1b8e91cb582c711869b9114000501cb0187c9c102adb49b67f58d64bc891f97af1e938312dae916000701cb01eaed01d2bf66c333eb1bfb260aaf0e001901cb0121fe0200050882010ad126f7098601e9adeed9f1c34de4cfc8d0c14ba7bda1b48b198d94b5e6d917abe1cda1eb0f87f2d3bdcf2b000701cb01d5c6dca0af02a48dbf89ab01a2fc81f1c755aed6a99929ddadcabd17a480a2c108aca2dbd907e1aae0eb02c0c8a2f32f000601cb01c0abaec57fdfd7fd408eba971d929ab911be8fef14000501cc0194f1bf02adb49b6ac9f364bc891ffdd11e938313989716000701cc01f49302000601cc01951bfb250ad106001a01cc01b50100050882010ad726fd098601eab1c5ffcfb54e90c1ffefe74bd1fcddd3ad199ba9c9f18f17b8f7c98bcd0f90b2c5f7892b000701cf01d897f582a902a5b2a9d08d01a3d7fd80d155deec92cf29f4f3d4cb17b191ede708b0fdc48f07e5dba4cd02c1fd95852f000601cf01c197f3830180a7e38b40b2d1811da2d3af11c7fee915000501cf01979e9903000501cf01868564bc89208fd71e938313a3810e000701cf01f5e502000601cf01b31bfb250ad706001901cf011f81010100001ed102000add2783098601ebb59da5ada74ebcb4b78f8d4bfcbc99f2cf19a9beddfbc517c68dc4f5af0f98f2b8b0c335000701cf01dae98de4a302a6d79496ef01a4b3f88fdb568f81fc852a8cb9ded917bea3b98d08b5d8acc507ea8be8af02c3b2879702ae98d78901c284b7c10180efee9940d6e7eb1db38ca511d1ede308d194e30499caf302adb49b6bc29764bc8920a1dd1e938313adeb65000701ce01f7b702000601ce01d11bfb250add06001a01ce01d0010200001e9102000ae5278b098601ece4e782aabf4ef6f7d68e954cb590ea9ca719bcb0a3b48d17d7d5bfad870fa49cfbd2bb34000701ce01deaad9bc9b02a8b2f7cac701a5aec6f99356cf9f88cd2aabecc1c117cfe5c89508bbfc8d8d07eff7988702c5a39faf02aebacead01c39592e978b6c7c73cbef6891dc982ed10bfdab108d290ef049cdbeb02add6876c92af64c7ad20b9e51e938313bca364000701ce01f9cf02000501ce0135f91bfb250ae507001901ce011e90010200001d8b02000af7279d098601efefecf3c4954ffacefbec874db4cf9efa8d19e6efdfd3af17ff97b2eaad0fbddcd2fee935000701cb01e69ea3e28902aca1b79eed01a7c2b8a6b157dfe0c4ef2af2bedfeb17f79aaa8708ca8cc6af07fd88e3ad02c9c1f5e502b2b39c8f01c5dae0a339000501cb01a3ec831dfaadcf10db9dbb08e0c6a504a3e1f902b1cdad6dc6e565ef8f20eff71e938313dce126000601cb0102fec503000501cb0136d31e89250af707001901cb011d8a01020000000b8127a7098601f1cba987e0d350c3e382caf14dfbb983ae9b19febdd6ba89189591abeffb0fcbf1e7899f32000701cb01ead0a2afff02aeb493bfbb01a8dbdaea9758b084f4c92b99de9bad188d8cfcf108d1f99f890884aefefb02cbefb48302b4cbc7a901c78fd2b578b6c7c73ddbf4d51e95e1e910eac2dd08e8c7c304a7d78f02b3e4fb6eab8366cca9218e811e938313eee764000701cb0181a302000601cb01851e89250b8106001901cb011cc501010000000b8f27b5098601f3feca8abbdd51aa98d8e99f4edecd8ff7951a9fc4affd8718b3efa291b50fdfdc9ce4d132000701ce01f0e386e9f102b1b4e1b9f501aab2a4e2d959a0b7eac72bd0d788a318abe0d79f08dcf7e887088ecaf2b502cf95bead02b7d483e701c98cf29b39000501ce01aab3fb1ebc91a710fff6f308f3e2ed04ad94e102b6ecb56fb7ad67cee721b88f1e938314888926000701ce01858d02000601ce01cb1e89250b8f06001a01ce01eb010100001bd302000b9327b9098601f4d6aef8faa951c7baa8a8e34efaf7b88c811aa8fd92d9ab18bcd39fada10fe5b1beb5cd34000701ce01f2c3ecd5ed02b2a2d393e101aaefcc97b559c0c6b0eb2be0b0b9d718b4c1dee308e089d8ab0891c0caa102d08e8ab902b8c4958b01c9d59fef39000501ce01c0eacf1ec78ccb118685e708f6fcf904aedd9d02b7dca16fdfb967f48b21c4931e9383148fa526000801ce019901000601ce01df1e89250b9306001a01ce01d201000501ce01c702000b9527bb098601f582a1b099cf51d68b9088c54f898ccc96b71aadd9c487bd18c1859dfb970fe89c8f9e8b2e000701ce01f3b49fcbeb02b2d9cc80d701ab8e9ff1e359d0cdd3fd2be89d92b118b8f2a2c508e1d2d0bd0892fbb69702d0cab0bf02b8fc9ddd01c9f9b6d939000501ce01cc85f91eccca9d11898da108f8c9ff04afc1bb02b894976ff3bf6886dd21ca951e93831492f326000701ce0186df02000601ce01e91e89250b9506001a01ce01c601000501ce01af02000b9927bf098601f5da869ed89b51f3acdfc8894fa5b6f4aba31ab792a6e3e118c9e99b97830fedf1b0ef8709b78aef9cd504f59585b7e702b3c7bddac301abcbc7a6bf59f0dc9aa12bf7f6c3e518c1d3aa8908e4e4c0e10895f18e8302d1c2fccb02b9ecaf8101cac1e4ad78b6c7c73ee2bccd1ed7c5c1118f9c9508fbe48b04b189f702b98483709bcb68ac8121d6991e9383149a8f0c81ed0683e70387eb01d2bf6ea137fd1e89250b990a8309a90983038101e701a5694d372321150f0b07050301131bae010200001b8b020f410718181301040209030b0c051b87021e05120203022c0411041506180d0b0110051b85020500001add01fb00050601c70100050601bd020100001a9d0201000019df02010f00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1283,1,true⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block26 (.nil))
      15 2353 0x1203010413050e07010101022e151b19100000001203030b20032f32010a0a050c21000718011a03030101022f012b11020a130218041011000c0ba1011201d80109bcddb6c9ff06000c01d20103949f9298d506000701cc01f2c5f1a8b305000601c6016e9fe286dd05000501c10133b9bee9c505006501bc01270a8903001a03c601c10112eb0242a98dfe85f90a8926af0986168dd9ffacd30da1e9999ae50683deaeaf8b04b5f8b388f702819fba8fd9019aacbcbccf50ecd0b89124dff6829f1686ad9af907ace4b3d3078ee8dbd106cef6c2d302afcdc99b029aa7c0f101b694f8dd52e6ce9338bb8cfd1bccefb10fb383c50888b8db03f8d9870299c9d364f89b5dedf11ea5891e938312969f08a1b105cdd502e0bb01960006028a01ad1bfb220a8906001a03c601e0010300000c0205041913052d19020e0a090b020315000603c6010107008104000503bd011201f10109becea3d98d06000c01eb010394efb6c8af06000701e501f2f68791e905000601df016eb5d4d9c705000501da0133c3dadcff05001901d5010503c2010a01d0010503c2010501cb0101a9d2f8f505000703c201a8e6c503003d01bc012c01001b01bc0125a50112d50242b6a3f9efdb0a8b26b1098616928bfdfac90da4bab1fcdf0684f7d0f2f104b6e8e5fef50281d2c5d0fb019acb9096fd50fcd7dba324e79c9ded168adddedb07ae9f9fc907909dcde306d09edcc902b089efa1029adfc9c301b6b98fc752f7878938c6a8a71bd2ad830fb68aff088a85e103f9bda5029a81c9658ca15e80c31eab8b1e93831299ed08a38305cdd502e18101c3dd66c332b71bfb220a8b01a3001a048201d20103000005000504b3011512091618021428080401100c000a04b0011202b10109c4a0eb86b706000c02ab010396e0a3d7bd06000702a501f486c8ce8b050006029f016ef7acd285050005029a0133e2aeb7ad0500190295010507e3010a0290010507e30105028b0101aab7eeef05000607e30182f6a9df79dee1bd08000507e301a8b1eb4dbca6e107000507e3018cc6d738e7faa507000507e301d28df528caa0bf289297ed1be2e5f91a97d59319e9b7cb19c5e0d118acc6d9188af4db10d4f0af0fbfa1ad0fa9ed972f002d01bc013c0a9103001a03de01d50112ab0242dde5edad810a9126b70986169fa1f9e4ab0dacadfca2cd0688c3b8bea304b9b9fee0ef0282ebe894e1019ba78ba68751acedc4d924fd8ef0d71697efaa8107b2cfe3ab0794bca49906d497aaab02b1bee1b3029c87e3b901b7a5d48553a8b1eb38e7faa51be2e5f90fbfa1ad088eecf303fbe9ff029ba9ab65c8b35eb8b91ebd911e938312a4d7018d000702a201e2d302000602a201d51bfb220a9106001a03de01aa010300001b17010c080454150a1b100c060501050516000718010f020202010226070201161a0e1e04160211000707c3011001020101011a2f06100f0c0a270e0000000013000a03ac01a3020003001201d80109c882c5a4d306000c01d201039880ecb6f106000701cc01f4e6f4a0f705000601c6016fa391f7d905000501c10133f6e69ea105006501bc01270a9503001a03e501a201129d0242f891e580c50a9526bb098616a885f780970db1d0ade6c1068af5fdc5ef04bb9ae4cceb0283d1ff97a5019be4b2dae351ccfc8afd258bdba7f316a0d0b1c507b5c5bb970797a688bd06d6e7de9702b2b7adbf029cf7f4dd01b7ee81d953c9a3d738feb0f91bede19d0fc5b0a1089286ff03fdb2bb029c999765f0bf5edddd1ec9951e938312abf3018d000702a901e3df02000602a901e91bfb220a9506001a03e5019101040000170102010117270902010e0a300711011016000903ff012489020004001202910109c9f3b2b3e106000c028b010398d190e6cb060007028501f5978a8aad05000601ff016fb984cac305000501fa0134818291db05001901f5010503fc010a01f0010503fc010501eb0101ab9ce4e905000607980183c3ecf97aa6eccb78b6c7c753d9dccd4dea96c74cd1a1f33db0ddc13989cca33899baff2bebf9d328e2a4992c003501bc013401001b01bc012488011285024385a7e0eaa70a9726bd098616acb7f5ce8d0db4a1c6c8bb068c8fa089d504bc8b97c2e90284858ad8c7019c8386b59151dd83ae8f259381c3c116a580f5a707b780a78d0798dafacf06d88ff88d02b2f3d3c5029daffdaf01b89298c353d9dccd3989cca31bf39eef0fc8b7db0893d48503fe96d9029cd18d6684c55ef0af1ecf971e938312afc1018e0007029101e4a502000502910132f31bfb220a970700190291011284010400001d1806060c600b0305022f0201030b010502030114000000130119130102026c180c0f091809050109011231000a06f0011201e20109cdd58cd1fd06000c01dc010399f1d9c5ff06000701d601f5f7b5dd9905000601d0016fe4e9f09705000501cb013495b9f8cf05001901c60105039c010a01c10105039c014201bc012901001b01bc0123d70111ef02439fd3d8bdeb0a9b26c1098616b59bf2e9f90db9c3f88caf068ec1e591a104bdebfdaee50284eba1db8b019cc0ade9ed51fd91f4b325a1cdfadd16ade1fceb07b9f5fef9079bc4def306dae0abf902b3ec9fd1029ea08ed301b8dac69753faceb939a082f71bfe9a930fcec6cf0896ee9103ffdf95029dc0f966acd15f95d31edb9b1e938312b6dd018e0007028b01e5b1020006028b01871bfb220a9b06001a03d001eb0103000022cb0200090006029c0116cfc7eabdbd06000602960109d8fa9bacd106000c029001039dd3b3e49b060007028a01f898b8d5dd05000602840170e899e19305000501ff0134d2e1adab05001901fa0106cafdf4f105000a01f5010298ffa6fb05000501f00101ada9f4d901a8ccb0fd018592cae97be78a9b78b6c7c754dda3fd4ee4c0d74cd1a1f33e919ab139e3a6f33899baff2cb0eea333003501c5013301001b01c50122ca010701050e050d110d02010a0618070101100543eed7bfb8b70aa726cd09860dc9ab8cd88b0695d9b4a88504c38eaef2d902879de6e2d7019df8a4888152ddbdc79f25cdb3a0b116c88593b707c2d786bd07a4828bdf06e2d1c7bd02b6d683f502a0f0c2bf01bab3cf9354dda3fd39e3a6f31c9f8bff0fe0f3ab08a0bcb50484b8c902a090bd67a4f56085bf1effa71e938312ccb10c81ed0683e702e8d501d2bf66c333c31bfb210aa70a8309a90983038101e701a5694d372321150f0b070503011311a5010401c900190101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1283,1,true⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 236 0x119b02000506010501ba0111830200050601fd0100050601e50100051c01e3020a0a430405120101181b0602010d100006018c01cf0100050601cd0100050601b30100054101ad020d04140f020b0c1e0130010306010e01101300056201a502080527056f08013f0c020a0510a3020d0313302230020a020503060c05040000109d240005060199010005390197021804041413051118041b13040408010903011205109502030000109302012418141803260608060b0103010e05020000108b020100001085020100000ff9021301081c300b0903050b21090b02010210050ff702035700430101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1283,1,true⟩],1741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block33 (.nil))
      36 225 0x138f0201000013830800050601f70100050601eb0100052101cb023d0b0c0b190c210101010414240a0201100512c90203000012bf1c00051c01b902080b0203041106292c1f0e0807011000061c0105770112a1020a07231103300f09160204050b050e0502000012911800053501fd020f053e0a0a120823070707090c0f00053b01f1020a2605090c0c17010612170116010101100511ef0203000011d71c00052001c3020c0f0d0f01041418170114041803060a0501120502000011bb1b00050601b50100050601b30100050601ad0201000011a902010900450101000100
      (by decide) ⟨870, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1283,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block34 (.nil))
      35 316 0x15e50200051f01d3020a042d0c0f2218130107070706020e0515cf1400052101cd0100053c01c10213212c11090114040118090701040301100515bd1600051b01af0219071c080c2c03011602210205020601100515ab0203000015a902010000159902121301231811020103012c040d050201030112051597026a0c0213030d0d1817010c0c0b1006080701120504000014fd020e1b04080c0c0c1404320a0505030e0514fb6600051d01c90100051d01bb02046304144a0d0d2e14120c010c0514b90203000014b10201000014ab1e00051e01f302760e123b020415041701020205070801100502000013eb1900051d01e702081a0a1b111f190c110507080c0513e30203000013d11800050601b70100050601b302010000139f0201180f01082d0201180d14010c0101011005139b02031e00450101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1283,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block35 (.nil))
      36 645 0x19af02000bc927ef098601ec8fb989b7a14edabdd8bd8b4c99caedafb946edb1ece48b19b398f9e59317cf90cef6d90f9edbe2d6a506f6d8a19bcb3b0007028701a7c88b899905000c0287019ccadcdf040006028701b8f5ac93040006028701dcea8ddb04000602870195bfe1a704000902870183baf7030009028701c3c29373fcdb6bebb122e6c91e938314f0df12000702870194fb02000502870139ed1e89250bc907001902870119ae0102000019a5021301350d1409041a010a0e020701060910050200001991020100001989026a08020202150d0e04080c1104010218170a0f01140519830203000018f702000bd527fb098601ee84aaf781cd4fac8ea7d5ef4ce8ced4aa8519cdc4f1b8d717e7d08290a50faec2f7a28108e2b4c0f4df048be5a6e9d702a9fad090e5018eed8acbaf4ae9f3a1b12ac8b082b314b493e69908c1d6b3d706e6dbf7b302dfd3f1ff0298ffa6fb0196dae7db4cd1a1f325a9e0a7139798eb0a9782ff058df9dd02c691d774f4ff6cdb9d238ad51e93831586b30c81ed0683e703989f01d2bf6ea13aa91e89240bd50a8309a90983038101e701a5694d372321150f0b070503011318f60102000018db0201000018a7026b04050f03264003011810090c0518a502a600054501f50100052401d5020f07020213031c1813050a0905180207010606010101160502000017a702010000179102060e060f0904101c48090205030401011005178d0203000017834000050601ed0100050601d10100051f01c5021e0d020809101818160407020d010e0516bf0203000016a902010000169d020805180b0d470c17050108010c05169b0203000015f1021604020c0c0b0d1815100b1701050b030501120515ed02035000450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1283,1,true⟩],1319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block36 (.nil))
      36 3473 0x22d902000aa726cd098602debeb2d8e8d901d2a5b8828bcf468cbdabaec543eed7bfb8b716cfc7eabdbd1584b8dbdd970dc9ab8cd88b0981f3de95d304c38eaef2d902879de6e2d7019df8a4888152ddbdc79f25cdb3a0b116c88593b707c2d786bd07a4828bdf02b6d683f502a0f0c2bf01bab3cf9376000501d501e3a6f31c9f8bff0fe0f3ab08a0bcb50484b8c902a090bd67a4f56085bf1effa71e938312ccb126000701d501e8d502000601d501c31bfb260aa706001a01d501d801000501d501c302000aa926cf098602df82b5f092d701d2cea0a9d881469a8ae39dab43fbedbba29916d3f9e98bb31588c3a4a1b90dcbfca5ba850983d3d8d7bd04c3fee1e8d70287d0f2a3f9019e96f7e2af52edc4eab125d4d9bbff16ccb5d79907c491f2b307a5b6fdf102b792a9fb02a1a8cb9101bad7e5fd6ffda0f539eec29d1ca4c9d10fe3fae508a289bb04859ce702a0c8b367b8fb6098911f85a91e938312cfff01a0000701d501e99b02000601d501cd1bfb260aa906001a01d501c201020000228102000aaf26d5098602e0cebfb690d101d3c8d9a0bd9746c2f38ae9dd44a3afaedfbf16e18fe4f5951594e2fdee9f0dd3efefdff30988f3c89cfb04c6cffacad10288ea94e7df019ef2f2f1b9539ddad3e725eacc8ee916d9c7a2bf07c8c2b69507a9d5d4a702b8c79c8d02a2d0e58701bbc4aabb6ffda0f53a90949b1cb582c70fed919308a6f0cd0487c9c102a1f09567f58d60d0871f97af1e938312dae901a6000701d501eaed01d2bf66c333eb1bfb260aaf0e001901d5012280010200001fb702000ad126f7098602e9d2f5c2daaf01d8fec6c1cfe948aa97c0c5a34683a4e7e5c117abe1cda1eb15da96cef6e10e80d494e18d09a6d2eafc8504d5c6dca0af028fced8bda101a2fc81f1c755aed6a99926e6d5e49717a480a2c107e1aae0eb07c1d8e8d902c0c8a2f302aa89f7f901c0abaec57fdfd7fd408eba971d929ab911be8fef0994acf10190000501d301a9a6eb6ac9f3638cf91ffdd11e938313989712000701d301f49302000601d301951bfb260ad106001a01d301b601000506bc010ad726fd098602eb9eff88d8a901d9f8ffb8b4ff48d2ffe891d546aae6dba2e717b8f7c98bcd15e6b6a8c3c70e88c7df86fb09abf2dac1c304d897f582a90290e7fb818701a3d7fd80d155deec92cf26fcc8b78117b191ede707e5dba4cd07c5f7bf8f02c1fd958502abb291ef01c197f3830180a7e38b40b2d1811da2d3af11c7fee90999c2b70187000501d301aacecd6b868563c4ef208fd71e938313a38112000701d301f5e502000601d301b31bfb260ad706001901d3011f8302000601d301dd2783098602eceb88ced6a301daf3b8af9a9548fbe88fde8746d2a8cee08d17c68dc4f5af15f2d68290ad0e90bba9ace909b192ca878104dae98de4a30292819dc4ed01a4b3f88fdb568f81fc852792bb89eb17bea3b98d07ea8be8af07ca9695c502c3b2879702acdaabe501c284b7c10180efee9940d6e7eb1db38ca511d1ede3099ed70185000614ca01abf6af6bc29763fce520a1dd1e938313adeb12000701cc01f7b702000601cc01d11bfb260add06001a01cc01d101000507ee010ae5278b098601dc96d9cdcbdd49b29def999f478780be879517d7d5bfad87168380a4a1b50e9b808cb4d109b892b48ea904deaad9bc9b0293cdcbc9f501a5aec6f99356cf9f88cd27afd3f8a317cfe5c89507eff7988707cfe9de8d02c5a39faf02aebacead01c39592e90181cffd81418786a31dc982ed11df81db09a5ca850180000501ca01add6876c92af64c7ad20b9e51e938313bca312000701ca01f9cf02000501ca0135f91bfb250ae507001901ca011e91010100001d8d02000af7279d098601df8684b1fb9f4aacd6e5feb547fdc698bf8717ff97b2eaad16a7dfb187e70eb2daeba69b35000701c701bb9389e7fb029799b395a7019be2a5caf311000501c70127f1abf0e105000501c70107fd88e3ad05000601c701c9c1f5e504000601c70183a89eab41f3cae11dfaadcf11fccec909b58ad714000501c701b1cdad6dc6e565ef8f20eff71e938313dce112000601c70102fec503000501c70136d31e89240af707001901c7011d8c0200060391018127a7098601e0d28df7f9994af0d9fda8b348bfb483cff1189591abeffb16bc949bdd910ebff0e78ffd2a000701ca01bf9dd2ac9d029998ecdbd10b000c01ca0195eafae704000601ca0184aefefb06cafdf4f102cbefb4830285a4a2910184a0b0ed42aff0e71e95e1e9128d87bf09bdd9a128000501ca01b3e4fb6eab8366cca9218e811e938313eee712000701ca0181a302000601ca01851e89240b8106001901ca011c01000504d8011bed02000b8f27b5098601e2efe88d8ff74bcff884affd499bcde6b49f18b3efa291b516d8de97baff0ed2a994bdd32f000701c701c4f99ea5b3029bfebda4bf0b000c01c701c8f6bc8904000601c7018ecaf2b504000601c701cf95bead04000601c7018fd2ad8104000901c701a48ab109c9e0ef07000501c701b6ecb56fb7ad67cee721b88f1e938314888912000701c701858d02000601c701cb1e89240b8f06001a01c701ec01000609bc019327b9098601e3c1b8dca8db4beb92f48dc949b5f9de87e318bcd39fada116e0f3a8c3c30ed7cbc681c72a000701c701c6caa1daa7029ce4d4a7830b000c01c701d7c2f3a504000601c70191c0caa104000701c7018e8ab903000701c7018684bd03000901c701aad4ad09cd99f307000501c701b7dca16fdfb967f48b21c4931e9383148fa512000801c7019901000601c701df1e89240b9306001a01c701d301000601c7019527bb098601e3eaa183f58d4bf8e0abfcaf49c38fd9f1c518c1859dfb9716e4fdf187e50eda9cdee3c12a000701c701c7b2e3b4e1029d97dfe8a50b000c01c701dee98ef304000601c70192fbb69704000601c701d0cab0bf04000701c7019ff09b03000901c701adf9ab09cef6b507000501c701b894976ff3bf6886dd21ca951e93831492f312000701c70186df02000601c701e91e89240b9506001a01c701c701000601c7019927bf098601e4bbf1d38df14c93fb9bd9fb49ddbbd1c58918c9e99b978316ed938290a90edfbf90a7b52a000701c701c983e6e9d5029dfdf6eae90b000b01c70128edb5c68f05000601c70195f18e8304000601c701d1c2fccb04000601c70190d3c7d704000901c701b4c3a709d2afb907000501c701b98483709bcb68ac8121d6991e9383149a8f12000701c70187eb02000501c70137fd1e89240b9907001a01c701af01000606b4019f27c5098601e5b6aac9f3874cbce3c3a6ad4a84fdc582af18d6ff9780e516f9b2dbdd8f0ee7b2dacda308e2b4c0f4df04cbbdabf983029f9799aecf3c000c01d00183a898f904000601d0019aa1d1e504000601d001d2f7eedd04000601d00191a18af104000901d001beb2a109d7c4ff07000501d001baabe570d7dd68e3f721e89f1e938314a4f912000701d00189bd02000601d0019b1e89240b9f06001901d0011b8b010100001adf02000ba727cd098601e6d9cbe8a4cf4cf399a2e1c54ab9d5b4a9b7459d96f9cac518e8c791b8bd1789dcfdee970ef1f7bdd58b06e2aad69b8541000701d001a0e3c7b3d705000c01d001a0c187b104000601d001a08d81bd04000601d001d4e986f504000701d00188b9e903000901d001cbc69909deb78707000601d0018bbd71a7f569aebf2280a71e938314b3b111000701d0018bd502000601d001c31e89250ba706001a01d001de010200001ac902000bab27d1098601e7ab9cb7bdb34d8eb492bf914ad481abfcfb45b5d6ace49118f1ab8ed4a91791f28ef6db0ef799ef98ff06e4dd9ba2d140000801cd01c9deb69b04000c01cd01af8dbecd04000601cd01a382d9a904000601cd01d5e1d38104000701cd01bc91a503000901cd01d2909509e1f08b07000501cd01bcfba971d08169d3e3228cab1e938314bacd12000701cd018ce102000601cd01d71e89250bab06001a01cd01c801020000000bad27d3098601e7d484df89e54d9c81caadf74ae197a7e6dd45c1f686b0f718f5dd8da29f1795fcd7bafd0ef9eb87faf906e5f6bde6b73d000701cd01a1fce9f7bd05000c01cd01b6b3da9b04000601cd01a4bdc59f04000601cd01d69df98704000601cd0192d5fd8304000901cd01d5b59309e3cccd07000501cd01bdb39f71e48769e6b52292ad1e938314be9b12000701cd018da702000601cd01e11e89250bad06001a01cd01bd01000601cd01b327d9098601e8cebdd5eefb4dc4e9f1faa94b88d99ba48345e6d59397a91982f3898c8117a29cb187e30f81ded2a0e706e9c2a5b1e936000701cd01a3968cbba305000c01cd01cca6ad8504000601cd01a8ee898104000601cd01d7d2eb9904000601cd0188f98db704000901cd01dfa48d09e8e29307000501cd01bedb8172a0996a9eab22a4b31e938314c98512000701cd018ef902000501cd0138ff1e89250bb307001901cd011a9d02000501cd010bbf27e5098601eac3afc3b9a74e96bac1938d4bd7dd829ecf46b093ace48d199d9f80dfc517badbe4a1af0f91c5e6ecc306f0d9f4c8cd048be5a6e9d702a5c8d1c2ef018eed8acbaf4ae9f3a1b129f88bd2d914b493e69908b1cf90c506e6dbf7b302dabccfbd0298ffa6fb018a89a3d347a194f925a9e0a712f38281099a9bfd04e089f702c1aac57398bd6b8e9722c8bf1e938314ded90c81ed0683e703929d01d2bf6ea139bb1e89250bbf0a8309a90983038101e701a5694d372321150f0b070503011319df010101ca00450101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2611 0x107008111a502000ee12b83098613b0aea8fbe108e7b7fbaccf06bae4e2fecb02f7e7feb9c501e1beb2a2c3768eb2db9d35d7ffe3d3209b99bbe50adeb393f70ab2cfc8dd09d993a39b03bbc5989f039ddbe18901be8baefb70eabd5c000a05c6018f9b8708889ed907000901b50193bb9f5d90d72cb1e11e86ff1383850c8dc912000701b501ddaf02000801b501e101001a01b501a401000501b5019502000eed2b8f098613c08f9697ed08eeccdbc58306c08587b2cf02fa99c9978101e2f5df8de776eeb7f4f93683d3ccb720b5b294a10ae790dc8b0abb89c4b909e184bedf03beadec9303a0ac94f501bfa5f7bf71c69cfd58000901b5019ca8db088ee68507000a01b501b3935d90d72cd5ed1e86ff1392c10c97b511000701b501dee302000801b501ed01001a01b5019401000501b5018d02000ef32b95098613c7ffcce5f308f2978bd19d06c2d599ccd102fbb2aec5df01e3d1b5c3b9779ebac1e73699bdc0e920c2bec0bf0aebbfc0950abfa6c2a709e4fd8cc103bfe2968d03a1d4aeeb01bff39be171f48ce358000901b001a2efc5089289db07000901b00194ef8d5d90d72ce7f31e86ff139a9f0c9cab12000701b001dfbd02000601b001210ef303001a01b0018c01020000118502000ef92b9b098613cff083b3f908f5e1bbddb706c5a5abe6d302fccb93f4bd01e4ad8bf98b77cebd8ed536afa7b59b20cfcaecdd0aefeea49f0ac3c3c09546000601a701a2fcc8e101c0c0c08372a1fcc90d000901ac01a9b6af0895adb107000901ac0195ab875d90d72cf9f91e86ff13a1fd0f001301ac010ef902001901ac01118402000602db018b2bad09860980c0cc828506cd95e2b4d9038095c480d701e6c08f9a8178dec4f59f36f0e592b120f6eff1b70afcfad0bd0ad09ab9df36000701af01b3bdf503000701af01a8ace95ad78cb107000901af01bd8aed089f98b307000a01af01def55d90d72db08b1e86ff13b9970e001401af018b01001a01af01ed01000505ad01eb02000f8d2baf09860981d9b1b0e306ce85e8bdaf0380c8bb90a101e6ded6d6c778eec5e49936f888b99720fb9ed5c10afeb4f1eb0ad1cee3d93a000601ac01c5efcbf304000601ac01c2c28e9f5ae38f9708000901ac01bfa2bb08a0a4a507000901ac0196f2f35d90d72db68d1e86ff13bbe10f001401ac018d01001a01ac01ea01000605a7019d2bbf0986098b9fdca6d306d5869982df0383dff48cf101e8d392baf779eeccdbe937b2a2efc7219e94f6910b8a86fcdb0adcf1b3a936000601ac01c9d0bbe304000701ac019099cf5bc3a5c707000901ac01d0dfab08a983b507000a01ac0192e35d90d72de69d1e86ff13d0b10e001401ac019d01001a01ac01d701000601ac019f2bc10986098cb8c1d5b106d5f69f8bb5038492eb9cbb01e8f1d9f7bd79fecdcae337b9c696ad21a2c3da9b0b8bc19e890adea5dda336000601a601ca8cc9e104000601a601c4a9fb855bcfa8ad08000901a601d2f6f908aa8fa707000901a60198a6e15d90d72dec9f1e86ff13d2fb0f001201a601200f9f03001a01a601d501000603f501b52bd7098606dfc6e1eae70388c389c7e901ebc1ec91bf7baed78fa13889cac18f21d2c6a7890b9bc28d830aede5aae130000601a901cfa1e3cb04000601a901c6c5aad75cd3c78f08000901a901eafad308b6928d07000a01a90182cb5d90d72eaeb51e86ff13efa90e001401a901b501001a01a901bb0101000010b502000fbb2bdd098606e296f484e90389dbeef6c701ec9dc2c7917bded9dc8f389fb4b5c121dfd2d3a70b9ff0f18d0af282a8cf3a000601a601d0d68dc504000701a60192cef95cf7cfc107000901a601f1c1bd08b9b5e307000901a6019abec55d90d72ec0bb1e86ff13f7870f001401a601bb01001a01a601b401000606c501c32be5098606e5d78ca7c1038ba7cbb4ef01ed97e0b9a97c9edd97f738bcc1d0d921f18de3cf0ba5d9f6c50af7d3d0b730000601a601d2c6c5bd02988f95d701c7f9d4d15da7dad912000501a601bbc7e510fa9ff508bde5ab03d1d3b30f000601a6018ebd5d90d72ed8c31e86ff1481af0e001401a601c301001a01a601ab01000606bf01c92beb098606e8a79ec1c3038cc0b0e3cd01edf3b6eefb7ccedfe4e538d2abc58b21fe9a8fed0baa88dacf0afbf0cea530000601ad01d3faefb70298e3a9a101c8c6f8f35dcbe38b12000501ad01c39b831180e6df08c1898103d2dfa50f000601ad01cab75d90d72eeac91e86ff14898d0e001401ad01c901001a01ad01a5010100000107008110a102000fcd2bef098606ea87aad2ef038da69f82e101eeb0c5e8877ceee1c2d938e0f292d72286f7d8810bacfd9dab0afed9a2993e000601a901d4f38bb30299abba8501c8fabbdf5de3e8d712000501a901c9e2af118595fb08c3a0e503d3d7990f000501a9019bf2b35d90d72ef6cd1e86ff148ea10f001401a901cd01001a01a901a001000501a9019f02000fcf2bf1098606eaf7b0dbc5038dd99692ab01eecf8da4cd7cfee2b1d338e895b9bd228ba6bc8b0baeb7bed90b808dcc9334000601a301d5af99b10299cfc2b701c9949d955defebbd12000501a301cd86851187adc908c4acd703d493930f000601a30186b15d90d72efccf1e86ff1490eb0e001201a3011f0fcf03001a01a3019e01020000109b02000fd32bf50986038ebf84b1bf01ef8c9c9dd97d9ee48fc738f6dc8789229484849f0bb1ac81b50b82f6a08734000601a001d6a7b5ad029a97d39b01c9c7e0815e87f18912000501a001d3cdb1118bdce508c6c4bb03d58b870f000601a001aead5d90d72f88d31e86ff1495ff0e000d01a001f501000601a001d301001a01a0019a01020000000fdb2bfd098603908ae0efe701f086ba8ff17ddee7cbaf3993e9a2a122a5bf94c70bb79586ed0b88c7c7ef31000601a001d897eda5029ba7f4e301caaee5d95eb7fca112000501a001e0dc891194bb9d08caf48303d6faef0f000501a0019cfea55d90d72fa0db1e86ff14a0a70f000c01a0016dfd02000601a001db01001a01a0019101000601a001e12c8309860391a3c69ec501f0e290c5c37e8eea989d39a9d396d322b2cbc0e50bbbc3eaf70b8ce4c5dd2a0006019401d9cc979f029c948df901cafc89fb5edc84d3120005019401eac78b119b828708ce97d903d8aedd0f00050194019dba9f5d90d72fb2e11e86ff14a8850f000d019401a731fb1dfd1e0fe108001a0194018b010006019401eb2c8d09867edeeec2ff39ce83d8d122c8b5b5970bc2e791dd0b93ea97bf1e0006019401dbf8dd95029dc8b7f301cbfcf1895f9892d1120005019401faf9b912c5c4bb08d3d3930b000a0194019e955d90d72fd0eb1e86ff14b4f70e000d019401ed010006019401eb01001901940110810200050194010fed2c8f09867eeeefb1f939d5a6ffb722cce499a10bc4a1b38b0b959ec1b906c8adc18503dcb4eb93029decc0a501cc96d2bf5fa495b7388384ab19fe9d8f12c7f09d08d4df85058bf4e10297b285019eb2935d90d72fd6ed1e86ff14b7c10c81ed0681b302dddd01d1eb6efb31fb1dfd1c0fed09ff09a90983038101e701a5694d372321150f0b07050301130fff0101019100430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1803,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block38 (.nil))
      20 1706 0xe932ab509861efb9ecfddf512c9f8e3859308b8f18a8dfd0698d2f6acb102e8a5d8d9ff01d896cee999719e90f48733bc9efac91ef0f8fcdf0aa5d2fef509fbd6e4c709a5f3b0a103a99cf6ed038cd1908b01b69ed7c16c96908338d4dddd60000501b901ba82a503000d01b9018dafed5d90d72ac7931e86ff129ebf0c81ed068a9502dddd01d49d1b000601b901220e9303001a01b901990101000001070081128702000e9f2ac1098612d9d9d0a19f08c085eaa6b1069df39ae0b502ead7a3b7bb01d9cdfbd4bd71fe968de333e7f2e3ad1f8b91d59b0aaeb0c7890a8490e0a309ade4cbe503ac85cae1038fa1c3f701b7b9a0856cf1efcf3984e59166000501de01c78ff903000e01de01a7e15d90d72aeb9f1e86ff12adfb0c81ed068fa902dddd01d5d11a000801de019f01001901de011286010200001b1407380d0317011a0f04020113000503ab01100816012a04030a0b0204151805130f000d058901a72ac9098612e49a9989a708c4e8ffe1a906a1b3b3838d02eca2fff5e301dac899c6d572be99c9cb3484fffec51f9ccce5c30ab499ccc10a89e2888b09b385b3bd03adf682d9039181e6bf01b8a0a5dd6daf84d739a4ea8958000501cd01cfeeb103000d01cd018ef7d95d90d72b83a71e86ff12b8a30c81ed0692e102dddd01d6c91b000801cd01a701001a01cd01f9010100000502012f0205135f070927120c0b0114000903bd0111e102000eb72ad9098612f99baad9b708ceafaad79906a8b3e3c8bd02efbab8f2b301dcbcd5ab8573bea0c19b34bf9ab4f51fbfc386930abfebd7b10a9584d7db09bdc782ed03b1d6f2c90394c2abcf01b9eeb18d6ea9aee739e4f3f95d000501da01e1aba103000d01da019097c95d90d72bb3b71e86ff12ccf30f000a01da01d8b902000801da01b701001a01da01e001020000051218012e1703042306030315010e000000030103012d20100201170c260c24000b01e201c52ae70986138bccaa8fc508d6dcf09eab06aec48e859702f29efadfb901de92c9d2ef74aea6c9f134f291c4bf1fde8ac2d90aca83c0f30a9ef2fdb109c6e0b8a703b4fbd4bb0397cae88d01bba2db876f94b3d554000901e201f0d0c303000e01e201a3bb5d90d72bddc51e86ff12def90e000b01e2018b01000801e201c501001a01e201cb010100000d04070c06081012061304010b0d180c030a120000000d1e2a0204080e011916010105070c01102c000b01e201cb2aed09861393bce0ddcb08daa7a0aac506b194a09f9902f3b7e08e9701deeea088c174dea996df3587fbb8f11feb96eef70aceb2a4fd0aa38ffb9f09cad9868903b6affeb50398f3828301bbefffa96fc2a3bb54000901e201f797ad03000d01e20191dfb55d90d72befcb1e86ff12e6d70f000a01e201dae502000801e201cb01001a01e201c3010100000f040505010c1e090b19010101180c25100000000c0a060210082c0413020330060c03020101122c000a05d5010ecf2af109861398dd8591cf08dcd8eb888106b2f4acb0c502f49dceadab01dfabaf81cd74feaaf4d33596c286bd1ff3f4b78b0ad1a6e7d90aa5f8cf9309cda9b9f503b7a89ab10399e393a701bca3c2956fe0edff55000901b501fbc6c903000e01b50187b15d90d72bfbcf1e86ff12ebeb0e000b01b501a101000801b501cf01001a01b501bd01000502e701bb02000ed12af30986139bad97abd108ddf1d0b6df06b3e4b2b99b02f4d0c5bcf501dfc9f6be93758eabe3cd359de5ada31ff8a39b950ad2e189870aa7acf98d09ced1d3eb03b7e4a8af039a9b9bf901bcbda3cb6ff093a158000801b2010ffdde970880b7bd08000a01b2019baf5d90d72c81d11e86ff12eeb50c81ed11000801b201bf01000801b201d101001a01b201ba01000502e7010ed52af7098613a0cdbbdfd508e0a39b949b06b5c4becac702f5b6b3dc8901e08785b79f75aeadc1c135acabfaef208180e3a90ad5d5cbe30aaa95cd8109d1a287d703b8dcc4ab039b8bad9d01bcf0e6b7708edde555000901b501828db30881d7ad07000a01b501c3ab5d90d72c8dd51e86ff12f3c90c83dd11000701b501dbfb02000801b501d501001a01b501b50101000011b302000ed72af9098613a39dcdf9d708e1bc80c2f906b6b4c4d39d02f5e9aaebd301e0a5ccf3e575beaeb0bb35b3cfa1d52085afc7b30ad78fed910aabc9f6fb09d2caa1cd03b998d2a9039bc3b5ef01bd8ac7ed709e8387388384ab19bbc7e51084a5810882e39f03d1d3b30297b2850192d7a95d90d72c93d71e86ff12f6930c85af0681b302dddd01dc996df531fb1dfd210ed709ff09a90983038101e701a5694d372321150f0b070503011311b2010201b800270101000100
      (by decide) ⟨901, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block39 (.nil))
      28 1949 0xdad29cf09861d9c82c4bacb11c481c2d6ad07fc80d8bec305ec80c0f28f02d4809dbfc101cc8091d9a76aede4d9b930c996bff71d92a78ce109dbb7d9cb09b3ea88f908e2f1869f0391a3add302f6a5d7b501abfceeff6db8988b5c000901b501d195dd03000d01b50185b4d3548cfb2894ad188c9b0c00140faa01ad01001a01b801db01000601b801b929db09861db6a3fabedf11d3e2aff2b9088395b8d6f705f1a0e5a69302d6b1e89cfd01cdb7bec4cb6bcde9f39530f4eaa8db1dacbfe59d09e495a1df09bca484d508eae2a1e303948c81c702f8f68ba101ad97b7c36e9ac69f5a000901b801df9ca903000e01b801acc75d90d728b8b908001a01b801b901001a01b801c101010000000dbb29dd09861dbad498ea8d11d6b2c28cbb0884ae9e85d505f290ebaee902d6e4dfacc701cdd68681916bddeae28f30fc8dcfc11db0eec9a709e5cfc38d09bdd8aecf08ec8abbd90394c88fc502f9ae93f301adb198f96eaaf8cd61000901d301e1c88b03000d01d30186c0c55d90d728bebb09001a01d301bb01001a01d301bd01010000031d1008121904011817010c030207140009099e0113a902000dc529e709861dd0c5b0c2f311e3c39d8ec5088aaa98efab05f6c189da9702d8e3b2fab901ceeeebafef6cadef8cf131a0be91bf1dc6d8bdd909ecf2e9f309c4de80b108f2d3bda70396f4d5bb02fbc6bf8d01aeb280876efcf4b35f000901bb01eda2f503000e01bb01a4bb5d90d728dcc508001a01bb01c501001a01bb01a801000501bb019902000dcd29ef09861de286a9f0ab11ee83e5f6cd088f8daeaaa305fa81a1fcef02daaf8fb8e101cfe989a2876cedf2c8d931bdcbacd71dd893ce8109f2dbefab09caafa89908f7f4a4ff0398e58db302fda6e1d501af9985df6fbebd5d000a09af01f6d1fd03000d01bb0187f4b35d90d728f4cd09001a01bb01cd01001a01bb019801020000138d02000dd329f509861def9784f2b511f5f49cc4d30892d7deb6bd05fcd1b496f102dbc7f4e7bf01d0c4dfd7d96d9df595c731d3b5a1891de59ffa9f09f78ad3b509cecca68708fbecf2e1039a99b7ad02fecefbcb01afe6aa816fefd4f564000907f401fdd5a303000e01b801b0ad5d90d72986d308001a01b801d301001a01b8018c01000607f101d929fb09861dfca7dff4bf11fde4d392d90896a28ec2d705ffa1c6b0f302dce0da969d01d1a0b68dab6dcdf7e2b531e99f95bb1df2aca6bd09fbb9b7bf09d2e9a3f508ffe5c0c3039bcde1a702fff795c101b0b3cea370a0ebff5a000901bc0184d8c903000d01bc0188eca75d90d72998d909001a01bc01d901001901bc0113810101000001070081000ddf2a8109861e89b8baf6c91285d589e0df0899ecbecef10681f1d8caf502ddf9bfc4fb01d1fc8cc2fd6dfdfaafa331ff8989ed1dffb8d2db09ffe89bc909d786a1e30983de8ea5039d828ba103819fafb701b180f2c570d2838966000901d1018bdbef03000d01d10189a8a15d90d729aadf09001a01d101df01001a01d101f501010000050e17070c28110330040f0301020e14000803af01d502000df12a9309861eb0eacbfce7129da6adcaf108a4cbcef3bf0689e28f98fb02e1c3efd19501d48f8fe3f36f8e8295ed32c0c6e7831ea6ddd7b50a8cf4c7e709e3dd9bad098fc7f7cb03a19f898f038597fd9901b2e8dfab71e5c8a75e000901e201a0e5e103000d01e2018adc8f5d90d729e0f109001a01e201f101001a01e201d401020000052b062b0104181506010f060c00000012010104090f0c0f252010080c0b01011026000a068a010df72a9909861ebdfba6fef112a596e498f708a895feffd9068cb2a1b2fd02e2dcd4fff301d4eae699c56fbe84e2db32d6b0dbb51eb3ea83d30a91a3abf109e7fa999b0993c0c5ad03a2d3b3890386c0978f01b3b683cd7296dfb15b000801cd0110a7e98704000e01cd0198895d90d729f2f71e86ff0b001501ca01220df703001a01ca01c9010100000919531506170f0305030a100008038101c302000dfb2a9d09861ec6dbe3d5cd12aab788ccfb08aac7c9dd95068e92adc4a902e3c2c39f8701d5a7f592d16fde86c0cf32e4f7a9811ebcc7cbe70a9497eecd09eae2ed8f099690f99903a3cbcf850387b0a8b301b3e9c6b96aded0eb5e001a01b501c085548cfb29fefb08001701b501fb01001a01b501c20100050381010dfd2a9f09861ecb8c8280fb12ad879ae6fd08abe0af8bf3068f82b3ccff02e3f5baaed101d5c6bccf976fee87afc932ec9acfe71ec0f6aff10a95d28ffb09ec9797890997b9938f03a487dd830387e8b18501b483a7ef6aedf68d388384ab5f000501cc01a3dea303000d01cc018bd483548cfb2a84fd1284990c81ed0681b302dddd01d1eb18000701cc010dfd02001a01cc01bf010100000b0c271c06130e24021504010c12000701bd0112ab02000e892aab09861ee5adb8858f12bce888838908b2f58fa4a70694a2d8818302e6a7858c8d01d6fde9babb70ce8cc9a53397eeb8cb1edb8f88ad0a9eafd88f09f4d192e5099faaaed303a6f0b0f7038ab8e4f101b59df0b36bc9d5d938acd7c719bbc7e50faf8c9f0880b7bd03d1d3b30297b285018ccbf7548cfb2aa9891291cd0c81ed0685ef02dddd01d3876df531fb1dfd210e8909ff09a90983038101e701a5694d372321150f0b070503011312aa010201b600310101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block40 (.nil))
      22 1845 0xa23020712170715110a1a0214010e0f000804cc01bd02000cd328f509861bd787ef9bb510cdeb8fc3d30beeba9db0a907c6a58787bd05c4ceafebf102c28cad82bf01c1a181b4d9659dbdd8c72e81e1ee891bcdedf59f0999f9fcb508f4b7a98708a7dff7e102fc92b8ad02e2cad2cb01d4dffead67d6bdf564000501bd01b2a4ab03001101bd01b1ad548cfb2685d316e9e50b000801bd01b301000b01bd01d301001a01bd010509a30115b702000cd528f709861bdbb88dc6e310d0bba1ddd50bf0aaaab0cf07c7bdecb69b05c5beb5f4c702c2bfa4928901c1bfc8f19f65adbec7c12e898594ef1bd29cd9a9099bb49de308f5ebd38108a98891d702fccec6ab02e382db9d01d581d0ab67e6f0a365000501ba01b78bbd03001001ba017ec5ab548cfb268bd516edb30c000701ba01a1f502000b01ba01d501001a01ba01b601020000000cdb28fd09861be8c8e8c8ed10d8abd8abdb0bf5fad1b1c107cb889cc2b505c88ec88ec902c3d889c0e701c29b9fa6f165ddc194af2e9eef89a11bdfa985c7099fe381ed08fa88d0ef08ad80dfb902fe82f0a502e4aaf59301d5e6c6a5689887ad67000501d501c5c0f303001101d50181a5548cfb269ddb16f89d0b000701d501a3bb02000b01d501db01001a01d501a5010100001d020332110c0d01040910181204010215000809cb01158b02000ce5298709861bfeba80a1d310e5bcb3ade50bffab92b2ff07d18497ac8b05ccbee6b9f702c5d6dd8ed901c3b484d5cf66adc5bf912ec39fcb9f1bf592f9f909a786a8d309818ea2d108b3c9e1870380afb69b02e6c3a0ad01d78ee09b68ea8393388384ab1eddc4cd6d001001cc017fe59b548cfb26bbe5178aa30c000701cd01a68502000901cd01220ce503001901cd01158a010200001016040c1d0854222c0605070c010e15000a04db010cf9299b09861caa9cafd39f10ffdde9b1f907dcfc8cffb705d59fa390d302c9d484aabd01c5e5cfb38b67cdce94d52f8c80cf9b1ca0e6e2dd09b5ccf69f098f99c69508c0dbe4a3038588c28702eaf3f6e101d9df94876a8dfadf5b000501bc018dcc8103001201bc01ad87548cfb26f7f917aeaf0b000701bc01ab9902000b01bc01f901001a01bc01d5010100000107008114c702000cff29a109861cb7ad8ad5a91187ce9fffff07e0c6bd8bd105d7efb5aad502caece9d99b01c6c1a5e8dd67fdd0e1c32fa1eac3cd1cadf38efb09b9fbdaa90993b6c48308c4d4b2850386bcec8102ec9c90d701dac48a816abf91e968000501ce019c81b703001101ce0181e981548cfb2789ff17b9990c000701ce01acdf02000a01ce010cff02001a01ce01c6010200001c082f2d030105062401020a0b020e14000701d20114bd02000d8329a509861cc08dc7ac85118ceec4b48307e2f887e98d05d9cfc1bc8102cbd2d7f8af01c6feb4e1e9689dd2bfb72fb0b191991cb6d0d78f09bcf09d8509969f97f708c7a4e5f10387b587fd02ed8ca1fb01db87adfd6adff6c55f000501d101a5cfdb03001201d10190fd548cfb27968317c0b50b000701d101ade302000b01d1018301001a01d101bc0102000020170118040f0103300105010c01020101021218000b03b1018529a709861cc4bde5d7b3118fbed6ce8507e490ed97eb05dabfc7c4d702cc85cf87f901c79cfc9eaf68add3aeb12fb7d4b7ff1cbaffbb9909beaabeb30997d3c1f108c8ccffe70387f195fb02edc4aacd01dba8fffb6af0a8f3388384ab1faab6ed0fa3dea366000d01b80182a4fb548cfb279c8517c4830c000601b80103aea503000b01b8018501001901b80114b70101000013ff02000d9d29bf09861cf980d1dfdb11af80b1869d07f2baadc8d305e58090acdf02d0e8e4c2f101ca8bd5f4f769eddde1e9308efc89c71cefb0ec9109cfe5cedb09a8c7b9a908d8afb6ef038dc2bde302f2e592a501aaaee3cf6cb5859b38e4f6c569000501f901beb7cd03000e01f90194e3548cfb27e49d17efab0b001401f9019d01001a01f901fe0102000035010f011a060909181818130401030e0503120000001305061203132c01040a0f1815020101102c00071401121602121c0c1707020c34090c0d000a02f1010da129c309861d81e18eb6b711b4a0d5baa107f4ebf8a68f05e6e09cbe8b02d1ced2e28501cac8e4ee836a8ddfbfdd309dc2d7931cf88eb4a509d2da91b709abb08d9d08daffeadb038ebad9df02f3d5a3c901aae2a6bb6cd5e9f738f68ce95f000501b501c38f9103000e01b501bcdf548cfb27f0a117f6c70b001401b501a101001a01b501f501000501b5010da329c509861d8691ace1e511b6f0e7d4a307f684ddd4ed05e7d0a2c6e102d281c9f1cf01cae7acaac96a9de0aed730a4e5fdf91cfcbd98af09d494b2e509ace4b79708dca884d1038ef6e7dd02f48dac9b01aafc87f16ce69ca538fed7fb19bbc7e50fc5baf30880b7bd03d1d3b30297b2850184d0dd548cfb27f6a317fa950c81ed0681b302dddd01d1eb6df531fb1dfd210da309ff09a90983038101e701a5694d372321150f0b070503011313f1010101b200250101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block41 (.nil))
      27 2115 0x17a102000c8d28af09861abdefc9adeb0ff1f692b58d0bace6d6a5f7079cc1aba3e305a5fcdbbcaf03e4a29ce1fd02b495e3e1a102a2c7de87cb01b8f3bbedc760ed9fad992c838ea0971ab588c6c108e782eceb08c38fecd959000601e201ebdacef304000601e2019beffd9f04000901e201ebabef0ab290f107000501e201d2afbf78f5f370e59524b38d1e86ff15ebbb12000701e201a7c702000601e201c11dfd240c8d06001a01e201a0010200001407010811010f09290619180210010301021218000707de01179302000c9128b309861ac6d08684c70ff796b6e9910bb0c6f0a6c3079ef2f6819f05a7dce7cddb03e5c2a5b7c102b4fbd280b502a3a7e3a1a701b9b0cae6d3618da18b8d2c91d4ede31abde68ed508e9f7afc708c5f8c0cd59000601c201ecd2eaef04000601c2019ca3c08b04000901c201f1f39b0ab5c8c507000501c201d39fab799def718ab924bf911e86ff15f2d712000701c201a8d302000601c201d51dfd240c9106001901c201179202000501c201fd02000c9728b909861ad3e0e186d10fff86edb7970bb69797a7b507a2bda68db905aaacf9e7dd03e7b2b2b7e702b694b7af9301ba8ca19ca561bda3d7fb2ca7bee2951acaf2baf308eea693d108ca95bebb52000601c201ee8794e904000601c20192aac6cb04000801c20113fbde9d09e0da8508000501c201d4c78d79d9e96df3c524d1971e86ff15fdc112000701c201aaa502000501c2013cf31dfd230c9707001a01c201fc01000501c201e102000c9f28c109861ae5a1dab4891089c7b69f9f0bbdd7cba8cd07a7a0bbc8b105aded928ab503e9f2c3e2ef02b7e093edbb01bb86bf8ebd61fda793e32cc4cbfdad1adcadcb9b08f48f998908cfe6e6a352000601c201eff7cce104000701c2018ad5b303000901c20188ecf509e78e9d07000501c201d6a6e57aa9e16ebbdd24e99f1e86ff168bf912000701c201acbd02000601c2019b1dfd230c9f06001a01c201e001000501c201d302000ca328c509861aee82978ae5108ee7dad3a30bc1b7e5a99907a9d286a5ed05afcd9e9be103eb92ccb8b302b8c6828ccf01bbc3ce87c9629da8f1d72cd392caf91ae58b93af08f783dbe508d2cfba9752000601bc01f0efe8dd04000601bc0193badce704000901bc018fb4a109eaa8a907000501bc01d796d17ad1dd6edfe924f5a31e86ff16939512000701bc01adc902000501bc013daf1dfd230ca307001a01bc01d20102000016b902000cab28cd09861affc390b89d1099a8a3bbab0bc8f899aab107aeb59be0e505b38db6beb902ba91decaf701bcbdebf9e162ddacadbf2cf09fe6911af6c6a3d708fcece19d08d8a0e1ff52000601d201f2e0a0d504000701d2019aebcf03000901d2019cc2f909f0dcc107000501d201d8f6a97ba1d56fa881258dab1e86ff16a1cd12000701d201978b02000b01d201ab01001a01d201b80102000011181b147a110917010c020b11000a06a90116ab02000caf28d109861b88a3cd8ef9109ec8c7efaf0bccd8b3aafd07b0e6e6bea105b4edc2cfe502baf7ccea8b01bcfafaf2ed62fdae8bb32cfee6b3dd1affa3ebeb08ffe1a3f908db89b5f306c8adc18502f3d8bcd102988f95d70194caf3834cb2d7af288295b114a38aa509f3f6cd058bf4e102d9e6957bc9d16fcc8d2599af1e86ff16a8e90188000701bd01988f02000b01bd01af01001901bd0116aa0102000015ff02000cbd28df09861ba6f5a1bebb10b0f9c7a5bd0bd9e98ead8707b994ac85b305bafded8cbf02bddc8ed79101bed0ef9ad763edb494892db1ddc3a71b9deba8b10989f98dbb08e4f7dbc90899a5dacf02f6fd9ec302dde1f3c501d1edf8c366a293fb388384ab1dfdb5e573001101d101d5c3548cfb25c3bd16c28b0b000701d1019bdd02000b01d101bd01001a01d101fe010200000c03052414101701112512010c12000804ee01f302000cc128e309861bafd5de959710b699ebd9c10bddc9a8add307bbc5f6e2ef05bcddf99deb02bec1fcf6a501bf8dfe93e3648db5f1fd2dc0a490f31ba6c8f0c5098cedd09708e7e0afbd089bf68ebb02f7f5babf02ded284e901d2b19cbf66c2f8d764000501ba0187848903001001ba017cfdbf548cfb25cfc116c9a70c000701ba019ce102000b01ba01c101001a01ba01f201000504ee010cc728e909861bbce6b997a110be8aa2a7c70be399cfaec507bf90a6ef8905bfae8bb7ed02bfdae2a58301bfe9d4c9b564bdb8beeb2dd68e85a51bb3d59ce309919cb4a108ebfdadab089feedc9d02f9a9e4b902dffa9edf01d39692b966f48fe161000501df0195b9bf03001101df01b9b9548cfb25e1c716d4910b000801df01a701000b01df01c701001a01df01df0101000020131120020217190d0c0a000000030f019e17011717050c0801010c21000a0396010cc928eb09861bc196d7c2cf10c0dab4c1c90be589dcaeeb07c0a98c9de705c09e91c0c302c08dd9b4cd01c0889c85fb64cdb9ade52dddb1ac8b1bb88480ed0992d6d5cf08edb1d7a508a196f69302f9e5f2b702e0b2a7b101d3b7e4b76784c28f61000501d5019aa0d103001101d501cdb7548cfb25e7c916d7df0b000701d5019ee902000b01d501c901001a01d501d901010000150203052a0c0d0b0805121e130302011016000701c20115cf02000ccd28ef09861bc9f79499ab10c5fad8f5cd0be8e9f6afb707c2dad6fba305c1fe9dd1ef02c0f3c7d3e101c0c5aaff8764edbb8bd92debf7f9d71bc0e1c9810995cb98ab08f09aab9908a3e7a9ff02fade8eb302e1a2b8d501d3fb88b367a5a6eb388384ab1ea3eef50fa3dea30880b7bd03d1d3b30297b2857df5b3548cfb25f3cd16defb0c81ed0681b3039fed01d1eb6df531fb1dfd220ccd09ff09a90983038101e701a5694d372321150f0b070503011315ce010201bb00310101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block42 (.nil))
      23 2711 0x19c1020004000601d40119a987c1ebcf0f98d1a7c0c90aed839c9beb06f3f6b4eee718000601bc0103cf8189b3f906000601b6010295e785d2af06000601b0017ea399eba105000501ab013af6e9f6a905006101a601260bc903001a03ce01c0010ce5024bfb96c5c2ed0bc927eb098605889b8d95c302a6d291cfcd01b0e4bde2fb5ccd81f0e52a8bddf98b19a0d1fbed08b5c5fecf08939cdaa502dbdef3b702c4adfeb101d0d2c5a1018b81b69545c6978b1fceb98512fbef8309f7dedd60000602a801c29373ceb76bebb122e6c91e86ff14f0df11000702a80194fb02000602a801ed1dfd1e0bc906001a03db01e0010400001002040e0705100814041305041418021601120000001b000616a1010506e801b7020003000602970119adb7e096fd0f9ba1b9dacb0aeef3a99c9106f58f9a9dc518000601ff0103cfd18ddedb06000601f901029697889f9d06000601f3017eb983dfd305000501ee013b8181dfeb05001401e90107ceb2958905000503b8010a01df010503b8010601da01c2f0b7b504000703b8019deea903000501cb017886c0935efbddbd58cab0bb4cb2d7af45d299f140fae7e7388384ab1c003501b301320bcb03001a03a401b601010317130a030903041504040f050e054c88a7a0c4f70bcb27ed098605898b939e9902a78588df9701b183859fc15cdd82dfdf2a93819ff119a580dff708b7809ffd0894d1849f02dc9b81b502c4e6878301d0f6cdd3018b99b9ef45d299f11fd3f4bf12ff92d909f9bac76d000501f101c3fa8973e2b56bfe8322eccb1e86ff14f4ad12000701f10195c102000501f10139f71dfd1e0bcb07001a039701db0100050cf8010601f60119b6989cedd90fa0c1de8ecf0af2d3c39cdd06f7c0e4fb8118000601de0103d0f196b49f06000601d8010296f78db8f906000601d2017ee4d7c8b705000501cd013b95b1b2ef05001401c80107d182c8f505000b01c301c5d698a704000703b001bedeb701c3b3dbb108000703b001d1b19503000501aa017886c09304003901a6012d0bcf03001a03b801a3010cd3024ca2c8d6c98b0bcf27f10986058aeb9fafc502a7eaf6feab01b1c09498cd5cfd84bdd32aa1c7edbd19addea88b08b9f4e2d90897b9d8933c000701ed01939db103000703c501c9c1a345ea9fbd1fdeebb31385da8509fcf29b130005029201c4e9f5748ab16ca3a722f8cf1e86ff14fbc912000702920196cd0200060292018b1dfd1e0bcf06001a03c501d101030000060327053301040e050128090c12000903cd01199b0200040006028b0119bac8bb99870fa391f0a8d10af4c3d09d8306f8d9caa9df18000601f30103d1c19adf8106000601ed010297a79085e706000601e7017efac1bce905000501e2013b9fc99cb105001401dd0107d2aae2eb05000b01d801c68ea003000711b001d1e2e6e901c3d5adaf01a8898d810195eb92cb13000501bf017886c0935facf4c758f8a0a10c003901b3012f0bd103001a03a5019a0105040303010501092109040b28010e054cafd9b1cb950bd127f30986058bdba5b89b02a89dee8df501b1dedbd5935d8d85accd2aa8eb94a319b28d8c9508bbaf84870898ee828d49000601f201ddcfabaf04000601f2018be1c4fd45f6a2a31fe4a6ed1388fddb09fece8514000501f201c5a1eb749eaf6cb5f922fed11e86ff14ff9712000701f201979302000601f201951dfd1e0bd106001a039201cd0104000011030402180b0d18080e020c0c1802020f010401141a000a0985010601d90119c3a8f7efe30fa8b294dcd50af8a3ea9dcf06fb8b95879b058dbbb1c9c703d2e1a3b4c524000601b501029887959fc306000601af017fa695a5cd05000501aa013bb3f8efb505001401a50107d4fb96d705004d01a0012701001b01a0011987010cc7024cc9fae7cfa90bd527f7098602a983dcad8901b29beace9f5dad878ac12ab7b1e1ef19baead4a908bea3c6e3089bd6d68137000601ea01dec7c7ab04000701ea0191ccb1468ea7ef1fef9de1138fc5870a8285d913000501ea01c691d774c6ab6cdb9d238ad51e86ff1586b312000701ea01989f02000601ea01a91dfd1d0bd506001a038a01c3010300001a1602180a040e0d06011602180315011500080ad60118ed020004000601d40119d0b9d2f1ed0fb0a2cbaadb0afdf4919ec106fed5c593b505908bc3e3c903d4d1b0b4eb24000601b0010299979d868d06000601aa017fe7d382e305000501a5013bd2c0abfb05006101a001260bdb03001a02f501ec010cbd024cf1acf8d5c70bdb27fd098602aa9cc1dbe701b2f7c183f15ddd89d7af2acd9bd6a119c7f780c708c2d2aaed089ff3d3ef36000601d501dffbf1a504000601d5018cd9d7bf46b2b0a11fffd08f1399b0890a87999714000501d501c7b9b97582a56d9393239cdb1e86ff15919d12000701d50199f102000501d5013ac71dfd1d0bdb07001a02ef01b6010400000006000601da0119eadb88f6810fc083b8c6e70b8994dfa0a50785eaa5abe90595abe897cd03d8b1cab5b702acce8cb9a3029bb7acd3a130000601aa010180eacebd8f06000501a4013c8fcfa587050014019f0107e0e4fffd05004d019a01270be703001a038201b7010c9f024dc0919ae2830be72889098601b4aeedef955ebd8ef18b2af8efbf8519e28fd98308cbaff38108a8adcfcb30000601e801e2e4c59904000601e8018de9eddb46fac18520a0b4eb13ad868d0a91c09314000501e801ca88fd75fa996e82ff23c0e71e86ff15a6f112000701e8019d9502000601e801831dfd1c0be706001a02f7019b0103000018020703184116010205011a0a0d13000b04f5010601d5011a84fcbefa950fcfe4a5e2f30b94b5ada289078cff85c49d059acc8ccbd103dc91e4b68302aeffd796df029dd7bca0b501b5e69adab90181edc9f7bb5f9d948ae73cccde9e93460061018f012601001b018f011885010c87024e8ef5bceebf0bf3289509862ba4c3a7e919fca8b1bf08d48dbb9508b0e7cba726000601d401e5cd998d04000601d40199a18ae104000901d401c0dc910a9be78f07000501d401ccd8c176f28d6ef2eb23e4f31e86ff15bcc512000701d401a0b902000601d401bf1dfd1a0bf306001901d4010c820103000001070081000bfb289d09861a96bdb8a7cd0fdaa4eecafb0b9bf5e1a3a10791e29aff95059e8ca4eea903ded1f5e18b02b0cbb3d587029f97c6d3ed01b6e0b8ccd10182c4f1c9835fdd97c6cf3cf5bdc49b2bc1d0c3811a8de3c1e708d9f6c0cd08b6b8f38f6b0006028701e7bdd1850400060287019a8890b9040009028701cdeae90aa2d6b7070005028701ceb89977c2856fbdb323fcfb1e86ff15cafd120007028701a2d10200050287013be71dfd260bfb07001a028701e5010100001a0701021c142f011101051c11050e0000002d0303151204022b0401180c03090a0f10280007160102011a16020513291f0c050501020e0f000a01cc010c8728a909861ab0deeeabe10fea85dbe7870ba796afa5850798f6fb97c905a3acc9a2ad03e2b28fe1d702b2fcfeb2c302a1b7d6a18101b897e5b7f560bd9ce0ab2beda4abe51aa7fc9aa308e2d488e108bef2eeeb06c8adc18502eaa6a4f902988f95d7019ba2d8fd4cb2d7af288295b113e1c0ed0aacfdb3058bf4e102d187dd78b9f970ad9f24a1871e86ff15e0d10c81ed0681b303a5f501d1eb6df53ca31dfd240c8709ff09a90983038101e701a5694d372321150f0b070503011317b7010101c200250101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block43 (.nil))
      24 3318 0x1da5020004000601dd0117f5cde5f9f106000601d7010aa08f878fd506000c01d10103b5afd7dac706000601cb010286b69b839106000601c50177a4a3c79f05000501c00137d599909705001401bb01079799d4ad0500050987014c01b1012801001b01b1011da4010ed50247e0e9b1edd30af7279909860eacfbbd95f706c2fdf8f2d904e4a994b1fd0296a9fdd0f301a6ffcbb0c557bcdeabdb27e1b6c2b517edd3f4d307f9f1a6f107d9bba29b02c8beb68902b2b39c8f01c58bed9f58000501d101a3ec831deeb3bb10db9dbb08e0c6a504a287ad02b1cdad6d9b8965ef8f20eff71e86ff13dce126000601d10102fec503000501d10136d31dfd200af707001a038201d2010005038201df020003000601d301188bbefdd2d706000601cd010aa9bfc8919306000c01c70103b8bfedb0b106000601c1010288a6a883b706000601bb017891b58d9905000501b6013888909fe105006001b101260b8103001a038201de010eb70248a2bcf8f8850b8127a309860eba8c98988106c8f9f3dcaf04e8d9b2ddab0298a8d19ee501a898b0dfa3588ce2d6bd2885e784b31883bde985088194cdd707e0c0f3fd02caeafbff02b4cbc7a901c6c097997886c0933ddbf4d51e89dcdd10eac2dd08e8c7c304a5fafb02b3e4fb6dfeff66cca9218e811e86ff13eee70182000701d10181a302000601d101851dfd200b8106001a02fc01af010400001c83020009000601d30118aa90d282990eccbd97ce8f0ab6d0a3939d12000c01c10103bcf08bdbdf06000601bb01028af6ba9db906000601b50179aa9abbf705000501b00138cfb782af05006001ab012601001b01ab011c82010e890248feb1f686cb0b8f27b1098606d1a7b9a3c104eee9dd9a85029b8d938beb01a9eea5878d58fce8df9328b8de93fd18a285a5cb088bacb79907eaaf99d302ce8fddf102b7d483e701c8bcd1f752000501dd01aab3fb1eaffcf310fff6f308f3e2ed04abb6b502b6ecb56f8af167cee721b88f1e86ff14888926000701dd01858d02000601dd01cb1dfd1f0b8f06001901dd010e810200051cd6010601e20118b2f18ed8f50ed1ddbc82930abab0bd93e912000c01d00103be9094b1a306000601ca01028bd6bfb79506000601c40179d5eea4db05000501bf0138e3e6d5b305001401ba0107a9ccbfa10500050387010a01b001050cd1014201ab01290b9303001a038201e9010df7024998d3ac8adf0b9327b5098606d3d98480fd04f0c9e9abb1029bf381aaff01aaabb48099599ceabd8728c7a4e1c918aae2eddf088ea0f9f507ed97edc702cf87f9ed02b8c4958b01c984e2db51000501d701c0eacf1ebaf3e7118685e708f6fcf904acfea102b7dca16fb2ed67f48b21c4931e86ff148fa526000801d7019901000601d701df1dfd1f0b9306001a038201f401030000000b27b7098618b7a1ad84a30ed4adce9c950abca0ca948f1d000c01cb0103bee098dc8506000601c501028c86c2848306000601bf0179ebd8998d05000501ba0138edfebef505001401b50107aaf4d99705000506c4014c01ab01280b9503001a03a601dd01000503a601a5e4878ce90b9527b7098606d4f1e9afdb04f1b9efb487029ca5f8bac901aac9fbbcdf59acebac8128cec888af18af91d1e9088fdb9ba307eecc97c102cfc487eb02b8fc9ddd01c9a8eb8d4b000501fb01cc85f91ec0afa111898da108f8c9ff04ade29702b894976fc6eb6886dd21ca951e86ff1492f326000701fb0186df02000601fb01e91dfd1f0b9506001a03a601ee0103000002031d0c0c0870181814060f0712000703a60127120f02060d240130010a00000d000a039401c5020003000601d30118c081e9daff0ed9cdf2d0990ac080e494db12000c01c10103c080a1b1c906000601bb01028ce6c79ddf06000601b5017a97ac81f105000501b0013982ae91f905006001ab01260b9903001a039e01c4010df10249c085bd90fd0b9927bb098606d7a3b48d9704f399fbc5b3029d8be6d9dd01ab878ab5eb59cced89f528dd8ed5fb18b7ef99fd0892cfddff07f1b4ebb502d0bca3e702b9ecaf8101c9f0fbf17886c0933ee2bccd1ecba695118f9c9508fbe48b04afaa8302b984836feee768ac8121d6991e86ff149a8f7c000701f30187eb02000501f30137fd1dfd1f0b9907001a039e01e2010400000f0906120c0b1915031d150313010e14000909de011ba1020004000601dd0118cd92c4dd890ee1bea99e9f0ac5d18b95cd12000c01cb0103c1f0aeb1ef06000601c501028df6cf84a906000601bf017ad8e9df8705000501ba0139a0f5cebf05001401b50107b1bddae50500050386014c01ab012801001b01ab011ba0010dd30249e7b7ce979b0b9f27c1098606daede499b104f5ea8ddfb5029ea4cc88bb01abe2e0ebbd59fcefd6e328f2f8caad18c4fbc69b0896fec28907f5d1e9a302d1f0cde102bb94c8f701cadd958752000503c201848ecb1edbd8c31198b2c30980cb9d04b1d5e502baabe570aae168e3f721e89f1e86ff14a4f926000702880189bd0200060288019b1dfd1f0b9f06001a03c201d001000503c201f3020003000602990118ded3be8ac10eebfef286a70acd91bf96e512000c02870103c4b0bfdcf7060006028101028fb6d9b7e106000601fb017bb091b0cf05000501f60139c9d4f4c705001401f10107b6dec2bd0500050cd5010a01e701050cd5010501e20101be92f3d90500060cd50191ce94dd0187e8f79b7886c0935cd4d38156b791d74cb2d7af43f9e7c53fb0fbf3388384ab25003501ba01320ba703001a038b01f20104010401070a08012601290d00050ccb0110054a9bfaba9fc30ba727c9098606dfd0f9d4a904f9aaa6828d029ff0a8c6e301acdcfeddd55abcf392cb299085e5c518d6b6d6c3089ce7c7c107fba3918b02d3e185d902bcf4ebbf01cbedb6cf4e000501d101b0fbf31ef1c6ab11a4d0ab0986ffb504b4e5bd02bc8bbd70fad969aebf2280a71e86ff14b3b126000701d1018bd502000601d101c31dfd1f0ba706001a02fc01b901000502fc01dd020003000601d30118e7b3fae19d0ef19f96baab0ad0f1d997b112000c01c10103c5d0c8b2bb06000601bb01029096ded1bd06000601b5017bdbe599b305000501b00139de84c7cb05006001ab01260bab03001a039801dc010db9024ab69bf0a3d70bab27cd098606e282c4b1e504fb8ab293b902a0d696e5f701ad9a8dd6e15adcf4f0bf299eccb39118df949ed7089fdc8a9d07fe8be4ff02d4d9a1d502bde4fce301ccb5c7b351000501ed01c7b2c71efcbd9f11aadf9f098a99c104b6ada902bcfba971a2d569d3e3228cab1e86ff14bacd26000701ed018ce102000601ed01d71dfd1f0bab06001a039801ae010400001a08021c11020115160518170105070d1016000a09b7010601d80118ebe4998ccb0ef3efa8d4ad0ad2e1e697d712000c01c60103c6a0ccdd9d06000601c0010290c6e19eab06000601ba017bf1cf8de505000501b50139e89cb18d05001401b00107bad7909f05004c01ab01270bad03001a038101d1010dad024ac3accba5e10bad27cf098606e39ba9e0c304fbfab89c8f02a1898df5c101adb8d593a75aecf5dfb929a5efd9f718e3c382e108a196abcb07ffc08ef902d595afd302be9d85b501ccd9cfe551000501d601d2cdf11f81f8d911ade6d9098be6c704b7919f02bdb39f71b6d369e6b52292ad1e86ff14be9b26000701d6018da702000601d601e11dfd1f0bad06001a02fb01a8010300001ab1020009000601d80118f8f4f48ed50efbdfdfa2b30ad8b28d98c906e6e5d9ecdd18000601c00103c890d9ddc306000601ba010291d6e984f506000601b4017cb38ceafb05000501af013a86e3edd305001401aa0107becfde8105004c01a5012701001b01a5011ab0010d9d024aeadedcabff0bb327d5098604fecacab69102a2a1f3a49f01ae94abc8f95b9cf8aca729bbd9cea918f0cfaeff08a5c58fd50883dd8ce702d6c9d9cd02bfc59fab01cdc5e8fb7886c0933ff49fef1f92ab8711b6fd870990cdd904b9bd8102bedb8171f2cd6a9eab22a4b31e86ff14c9857700070280018ef902000502800138ff1dfd1e0bb30700190280010d98010400000107008119f302000e0006028f01199396aa92e90f8bc0ccbebf0ae3d2db9aad06edfaba859118000601f70103cbf0f3de8f06000601f1010293f6f8d28906000601eb017db688a5a705000501e6013ac3f2e6df05001401e10107c6c0f9c506c8adc1850a000a01d70102988f95d705000601d201c1a6cbc101a8898d81019483a5e50e000501c3017886c0935e99afa957eed0ef0c003901b7012f01001b01b70119f20104070e080a1903010101140d09030201010112054bb9c2feb8bb0bbf27e109860583eaeeea9502a4d3be81db01afcbd8b49d5bfcfdc68329e7adb78d198ae887bb08aea2d7e9088c9788c302d9b2adc102c295d39701cf9e9ba7018a89a3d3458a898d1fb38fe312ebbcd509ef93cb058bf4e102c1aac572eac16b8e9722c8bf1e86ff14ded90c81ed0681b303929d01d1eb6df539bb1dfd1e0bbf09ff09a90983038101e701a5694d372321150f0b07050301130cf9010401bb002d0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block44 (.nil))
      18 2254 0xc0303010301171307180e0a180e0a12020202011415000514011003010301130515114d010a0e050e00080acf010503f601fb020003000602a60116c6c4a8b3c106000602a00109d58aff83e506000c029a01039caeaaabf7060007029401f7b5b380e1050006028e0170bb9797cf05000502890134bde093c7050019028401050ade010a01ff01050ade010501fa0101ada9f4d90500060ade0184ddb9dd7be78a9b7886c09354bbbc814ee4c0d74cb2d7af3df8b4c539e3a6f3388384ab2c9f939f29a2ae89288295b130003501c701350aa703001a03b901fa0103070402030e0f110e0101051b0b02010201120543d3ccf99ac30aa726c909860dc3f5e585a706939ea2a5a904c1a7a1d78d0286b4e0e1e3019db9a0bad552bcbbd5cb25beb2b2c516bf84d1c307bfd6f0c107a18e948b06e2d1c7bd02b5da86d902a0f0c2bf01b9e99dcf54bbbc8139e3a6f31c93e9ab0fe0f3ab08a0bcb50482eabd02a090bd66fbd96085bf1effa71e86ff12ccb10198000701f201e8d502000601f201c31bfb210aa706001a03a801bd01040000100703010405305c03010c0702040e14000d0ac20122e5020004000601d80116caf4c6deef06000601d20109d6fb8c848b06000c01cc01039cfeaed6d906000701c601f7e5b5cdcf05000601c00170d1818c8105000501bb0134c7f7fd8905006501b601270aa903001a039f01e40111bd0243e0ddd49ccd0aa926cb09860dc6c5f79fa90694b787d48704c297a7dfe30286e7d7f1ad019dd7e7f79b52ccbcc4c525c5d5d9ab16c3b3b5cd07c19191ef07a2c2be8506e3f9e1b302b69694d702a1a8cb9101ba8da68154cbeeaf39eec29d1c99a4e50fe3fae508a289bb0483ceb302a0c8b3678fd76098911f85a91e86ff12cfff0187000701e901e99b02000601e901cd1bfb210aa906001a039f01b20104000004052c04081e07021702171a11000b0e90010601d80116d885a1e0f906000601d20109dccbb384fd06000c01cc01039eeebbd6ff06000701c601f8f5bdb49905000601c0017192bee99705000501bb0134e6bfb9cf05006501b6012701001b01b60122a101119b0244888fe5a2eb0aaf26d109860dceb6adedaf069881b7e0a104c4e7b9f9e5028880bda08b019eb3beaced52fcbf91b325dbbfcddd16d0bfe1eb07c5bff5f907a6dfbbf306e7f2af9502b7cabed102a2d0e58701baf9bf9754fd85b93a90949b1ca9d7930fed919308a6f0cd0485fa9502a1f09567cbd160d0871f97af1e86ff12dae90188000702b001eaed01d1eb66c333eb1bfb210aaf0e001902b001119001030000032f1a061101190e03070d0106020201100000000f1101171b0910031517250309010e29000712011501100c13040b0521490a0b000c0dcf010601f50117a2b9a5c28706000601ef0109fcbd908a8306000c01e90103a9bf85ae8106000701e301ffa5e9cee705000601dd017485c7a3e905000501d8013693d4bbb105001401d30106fe9de7eb05000503d9010a01c9010503d9010501c40101b2ecaeaf05000603d90188fab7cb7fdfd7fd08003d01b1012d0ad103001a03fa01d3010feb0245e7abf0c6950ad126f309860dfb88e3a7d106aca6f2fadf04d3d8a18d9b028ee2a6a8f501a2bafdb293558ccdefcd26d797e1a3179adb879507de9ead8707bed9858d02bfc8acaf02aa89f7f901bfdecde9570005048901cee4e51d86c9ed10a18fed08c28eb304939ceb02a9a6eb6a9faf638cf91ffdd11e86ff13989726000702c901f49302000602c901951bfb200ad106001a048901e901030000011602021302010214621a300705020602031218000516010c0d011c0e080c34080218020a0208031011000509010107008104000706eb010602a50117afca80c491060006029f010a828db78af506000c02990103abaf92aea70600060293010280b5f1b5b1060006028d0174c78580ff05000502880136b29bf7f7050014028301078296b5cd06c8adc1850a000a01f90102988f95d705000501f40101b3d1a4a901a8898d810189c7dbed0180a7e38b7886c09357c4f4d151d3bf874cb2d7af4098f7d53bf0b6e3388384ab2ded9ecf2ae2cbd9288295b13c003501c0013501001b01c0011f9f010204051b1104420c010309070a0609081005468ede81ccb30ad726f909860e82f999f5d706aff1a386f904d6a8b3a79d028ffb8bd7d301a396d3e7e555bcd0bcbb26ed81d5d517a7e7b3b307e2cd919107c2f682fb02c0fcd6a902abb291ef01c0cae6ff7886c0933bf0b6e31d96fc9b10aaa69b08c6f5c50495c8cd02aacecd6adba963c4ef208fd71e86ff13a3810192000701d601f5e502000601d601b31bfb200ad706001a038701cf010300001eed020009000601d80117bcdadbc69b06000601d2010a87ddde8be706000c01cc0103ad9f9faecd06000601c6010281c5f99bfb06000601c0017588c2de9505000501bb0136d0e3b4bd05001401b60107868f83af05004c01b101270add03001a039501ec010fbb0246b69092d2d10add26ff09860e8ae9d0c3dd06b3bbd3939304d8f8c5c19f029193f186b101a3f2aa9db755ecd389a92782ebca8717b4f3dfd107e6fbf59b07c79380e902c2b180a302acdaabe501c1b7809557000501e4019288e11da7aec910b3bcc908cbdcd70497f4af02abf6af6b97a363fce520a1dd1e86ff13adeb26000701e401f7b702000601e401d11bfb200add06001a039501b60104000017202d03053018020c0802010c12000a0386010601d30117ce9bd4f3d306000601cd010a8f9e928cff06000c01c70103afdfb0d9d506000601c10102838683cfb306000601bb0175dfeaafdd05000501b60136f9c2dac505006001b1012601001b01b1011eab010f9d0246ead2fedaf90ae5278709860e95aa99abe506b89ee8ce8b04dcb8dde3f70292dfcdc4d901a4ecc88fcf56acd6c591279ff8e59f17c6aeeff907ece4fad307cce4a8d102c4a1b89b02aebacead01c2c7a1dd7886c0933cbef6891dbd9cb110bfdab108d290ef049b848702add6876be79b64c7ad20b9e51e86ff13bca30c81ed0681b302f9cf01d1eb6df535f91dfd200ae509ff09a90983038101e701a5694d372321150f0b07050301130f95010301b5001b0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,true⟩],1285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block45 (.nil))
      15 1960 0x8060801011503181701090f08280d09021100070abb012815020d602301180e07021504010e000e0eb30125fb020004001201d30109b8f9bbffab06000c01cd010392fde9aab906000701c701f1e58bffef05000601c1016df3e2c5e105000501bc0133a4fae4e905006001b701260a8903001a03bb01fa01138502428ed2a3fbad0a8926ab09861684f0e1a98f0d9cc3d3ff890681aab1e8a704b496c6d5830280b8e5f88d0199eef0aebb50ccaed5a524d1a0eccb15fdc6f4ad07a9ecfc8f078bfd9ee502aed4b4f7029aa7c0f101b5cc9fe178fed2d53cc48acb1bc1edc510c18ec30888b8db03f78fd30299c9d364cff75dedf11ea5891e86ff12969f01880007028401e0bb020006028401ad1bfb210a8906001a03bb01fd010400000607010101091b08060c201a2c12000c0b8f011201f10109bae9c8ffd106000c01eb010393cdedd59b06000701e501f2958eccdd05000601df016e89ccba9305000501da0133af92ceab05001401d50106d09edcc905000503d3010a01cb010503d3010501c60101a9d2f8f505000607830181f4e5e904003d01b7012c0a8b03001a03c401dd0112f102429be2fefdb70a8b26ad09861689a0ffd4bd0d9f93e6998b0682c397978504b586ccddd90280ebdd87d7019a8db7eb8150dcafc49f24d8c493b11681f5d8b707aba79dbd078db1c8df02af90c2f5029adfc9c301b5f0a8937996d6af3cd08db11bc7a8ff10c4b299088a85e103f7f3c9029a81c964e3f55e80c31eab8b1e86ff1299ed01880007028d01e181020006028d01b71bfb210a8b06001a03c401ee010300001a03010201010118010c0903150305430d0c17000603c40106201a300513141802030a0b000e07c0011201e20109c0b9f080c306000c01dc010395bdfad5c106000701d601f3a596b3a705000601d0016ecb8a97a905000501cb0133cdda8af105001401c60106d497aaab05000503b0010a01bc010503b0014201b7012901001b01b701258b0112c90242c3959083d50a9126b309861696b1dad6c70da7849ce79106868dc7a39f04b7d6def7db028284c2b6b5019ae98ea0d3518cb2918d24eeae87e3168f8284d507afd681c70791cec6cd02b0c4ecef029c87e3b901b6dcc1a979dee1bd3cf495e31bd7dbad10ce9d9b088eecf303fa9fab029ba9ab659fef5eb8b91ebd911e86ff12a4d70189000702b401e2d302000602b401d51bfb210a9106001a03fc01c50103000008060302010101020a251801090c29160c011218000a048c011202ae0109c49a8a818f06000c02a8010396de83ab8506000702a201f4859bcd83050006029c016ef6de808d05000502970133e289ddf505001402920106d6e7de970500050490010a0288010507ba010502830101aafb92eb05000607ba0182f5ccf77a8ee8f108000507ba01a7f6e34ddaf1a507000507ba018c9baf38feb0f907000507ba01d1eefd28daa2fb288295b11be2d2a11a97c2cb19f3d0b717003101c801370a9503001a03d001d70107010410020609012010020e020802020102120542ddb6c687e90a9526b70986169f9297ada30daca4c19b950688bf9280db04b9b6eb89870282eab0d5c9019ba69d99df51acb3ef8124fcf4d5af1697dfcce907b2cac4a30794b79ac102b1bd88eb029cf7f4dd01b7a4d28d7a8ee8f13d8c9baf1be2d2a110d4e4c7089286ff03fbe797029c999765c7eb5edddd1ec9951e86ff12abf301990007028801e3df020006028801e91bfb210a9506001a03bf01ab010300001b090b14085f161918010d01060613000614010102270602022f010e04021e12050e0f000e0787011201dd0109c68a9781b506000c01d7010397ae87d5e706000701d101f4b59e99f105000601cb016f8cc7f4bf05000501c60133eca1c7b705001401c10106d88ff88d05000503aa014c01b701280a9703001a03de01bd0112a30242eac7a189f30a9726b9098616a3c2b5d8d10daef4d3b5970689d7f7afb904baa6f191dd02839da7e593019bc4e4d6a551bcb4ddfb258497fc95169c8eb0f307b484e5d10795ebc4bb02b1f996e9029daffdaf01b7c8dabf7aa6eccb3d989e951be88ddb10d8889d0893d48503fccb8d029cd18d65dbe95ef0af1ecf971e86ff12afc10188000702a701e4a502000502a70132f31bfb210a9707001a03ed019e010300000606021a290203010f06340c010c0e14000903dc01248b020004001202a00109c9eab1828106000c029a010398ce90abab060007029401f595a3b3cd050006028e016fb89bdda30500050289013480d19abb05001402840106dae0abf906c8adc1850a000a01fa0102988f95d705000501f50101abe088e501a8898d810183c2f1997ad6f3ff7886c09353d98ded4e88e18b4cb2d7af3db0a3e139a082f7388384ab2bebd0b328f2a6d537003501c6013401001b01c601248a010607073407020102190702070104020110054384e8d78e870a9b26bd098616aca2f2afad0db494f7e99b068c89c28cf504bc86fda3890284839684a7019c81f3cfb151dcb6bbef2592dec9e116a4ebf98707b6f9a8ad0798d498af02b2f1b2e5029ea08ed301b890eba37ad6f3ff3db0a3e11bf384cf10decfc90896ee9103fe92f9029dc0f96683e55f95d31edb9b1e86ff12b6dd0c81ed0681b302e5b101d1eb66c333871bfb210a9b09ff09a90983038101e701a5694d372321150f0b07050301131285010401ca00150101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,2,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0x11a70211132b04071802181803090d0c0511a502030000119719000506010501840111870200050601f10100050601ed0100052301db02060a0404101c0f20011813050c0703010101120510d91800053d01d70100050601bf0100050601b70100050601af0100050601a70100052501a302110104042907040f1c0127040401030904070101140510a10203000010a120000506019d01000506019501000506018f01000506018302010000108102010900430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block47 (.nil))
      35 358 0x139102110302191a1819180f08120205010e05138f0203000013851b00056701f90204141814200e06080c041307020d0602100512f71600051701d702020c1871010b0a01040301010c0512d51200052f01cd021303162a06040f092d050b0803010e0502000012c70218181c0c043c05020501010101010e0512c32a00052101c30100052101ad020618030c05070e210130030f04010101100512ab02030000129d0201000012890210182603031c1803010d02060c0512873300053401fd020d021d1204020e0a150317190d0307021200064e01e302018f0111071602080d0318180d04020105100511e10203000011cf0218011b07330e181701030901030104010102123100051801c7026f0d300f050b0605012f020c010a0101100502000011c10214092312023013210d0303020c0511bf020d072b040116021502011017090408010408120504000011bd4400050601b90201000011b502010900450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block48 (.nil))
      35 368 0x15e50200054a01df02670b0a1418180a0e2e02020605010704100502000015d3020e3024240411100306030a0515cf2800051701c102121a080c141f062215090b010c0515bd1200051d01bb0201000015ab021a080218070c01082b29061b0c051517000501e501158f020c2b05180f06030c0b081104090c0e05158b1500051d01db021e021c0414081011040304141404030b0803120514d71800051701cb021d021d0f070a1015020130190c0514c91200051b01c1020f09012b040110082f01042102070201100514bd1600051501bb02192b0824050b2f1301020a0514b90203000014831600053501f9021c060218060a20110304181404030f030202120513f7021a0e1413050c0221012b0401020b0606100504000013f53000050601df0100050601c50100050601c10201000013ad0208110219060a0719172f020c01080202100513a902030000139d020e0208040c080c0b300110081811010402011205139b02033b00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block49 (.nil))
      36 361 0x19bd021605161a0d020a2f0118021303010e0519bb021e180422160b050101161d090c010e0519b90205000019ab0201000019a10203041841011e0a050506020a08030e05199d02030000198f02040202021811040102185c241004140c01010803140519896600051701f302100801180e1f191a160f010b0c0518ed0203000018170005019f01188b021303020e024f052b0e0901020c0518871300051501eb020b0603023d1e131329010a0517e91000054a01bd021305120618210f1814070d0104040e0517b902180a2b150a1319041305020a01080301100504000017a7020100001797020611070e061804101b1306180d0c0e0517930203000017814b00050601e50100051d01d9020102110816021872121521070c0516d71200052301bd0201000016af02080906022c03012f01111a05020d06010102120516ad0203000016830201000015f7020d101d040413611602131d0d05070e0515f302033f00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block50 (.nil))
      36 2140 0xaaf26d1098601e28ead92cc954bafb9dbc48748fc93f7c28d18a9b1a7ebaf16d885a1e0f90ecc83fea6e909dccbb384fd04eed6d4e2a3029b84bde6ed01a9e98bbddb52fcbf91b328b7bfd7eb16d0bfe1eb088b8cdeaf07c5bff5f902b7cabed162000601cb01baf9bf977cc799833ea8bfdd1ca9d79310ffb4a514000501cb0185fa9502abc48367cbd163ec811f97af1e86ff12dae916000701cb01eaed01d1eb66c333eb1bfb250aaf0e001901cb0122ad02000606b301d126f3098601e7f3f3eccaeb4da6d1a498f94aebbbd9fcf318f993f3a9d117a2b9a5c2870efbf2abcc972a000701ce01d3d8a18d9b02a2a4dbf89301a2bafdb293558ccdefcd29bc8d9195179adb879508a5cfb6d107de9ead8702bfc8acaf2f000601ce01bfdecde97fdfd7fd3ff4efa31d86c9ed11b792db14000501cf01939ceb03000501cf019faf63ec811ffdd11e86ff1398970e000701cf01f49302000601cf01951bfb250ad106001a01cf01dd010100001fa902000ad726f9098601e8f6e29acacd4dd2a0de98ef4b95d9a7cb8519879de2c3d717afca80c4910f84abbb8f8134000701cf01d6a8b3a79d02a3c8c391e501a396d3e7e555bcd0bcbb29d3c0b9b317a7e7b3b308aaa6bed707e2cd919102c0fcd6a902aca7ef8101c0cae6ff0180a7e38b4098f7d51d96fc9b11c0fddd08caa48b0495c8cd02abc4836adba963ec81208fd71e86ff13a38165000701ce01f5e502000601ce01b31bfb250ad706001901ce011f0100050cef011ef702000add26ff098601e9f9d0c8caaf4dfdf09898e54bbff6f599971995a7d1dddd17bcdadbc69b0f8ce4cad1eb2f000701cb01d8f8c5c19f02a4ecaaabb701a3f2aa9db755ecd389a929eaf3e1d117b4f3dfd108aefdc6dd07e6fbf59b02c2b180a302acdaabe501c1b7809539000501cb019288e11da7aec910b3bcc908cbdcd70497f4af02abf6af6b97a363fce520a1dd1e86ff13adeb26000701cb01f7b702000601cb01d11bfb250add06001a01cb01f601000506b2010ae52787098601eba88eb0ca874eb884e5c3ad4bf89eb281af19a88a90d5e517ce9bd4f3d30f98868a80a32b000701cb01dcb8dde3f702a6c6decdcf01a4ecc88fcf56acd6c5912a8a8dc1f917c6aeeff908b59ca6e507ece4fad302c4a1b89b02aebacead01c2c7a1dd7886c0933cbef6891dbd9cb110bfdab108d290ef049b848702add6876be79b64c7ad20b9e51e86ff13bca364000701cb01f9cf02000501cb0135f91dfd250ae507001901cb011eb501010000000af72799098601eeb0d9bac9ad4fbaf393c38f4cf6f79aebe519d2a7dea3f717f5cde5f9f10fb1b1b8c8e132000701ce01e4a994b1fd02aab2949ac501a6ffcbb0c557bcdeabdb2ad0a7bad317edd3f4d308c3a1bef707f9f1a6f102c8beb68902b2b39c8f01c58bed9f39000501ce01a3ec831deeb3bb10db9dbb08e0c6a504a287ad02b1cdad6d9b8965ef8f20eff71e86ff13dce126000601ce0102fec503000501ce0136d31dfd250af707001901ce011dad010100001ce702000b8127a3098601f08ae6dcc8fb5083ccf498a94dbda8c6ee8319e9e2ecfa81188bbefdd2d70fbfbba7e2e735000701ce01e8d9b2ddab02acc395c5a301a898b0dfa3588ce2d6bd2af7a7d3851883bde98508cb87f781088194cdd702caeafbff02b4cbc7a901c6c097997886c0933ddbf4d51e89dcdd10eac2dd08e8c7c304a5fafb02b3e4fb6dfeff66cca9218e811e86ff13eee764000701ce0181a302000601ce01851dfd250b8106001a01ce01e6010200001c8b02000b8f27b1098601f2bc92f2c8b550e9b0fbc2e74e9fedd1a4ad1a8acf9b8c8f18aa90d282990fd395f6d48934000701cb01eee9dd9a8502afc1b1818d01a9eea5878d58fce8df932badf4dbcb18a285a5cb08d5fddf8f088bacb79902ce8fddf102b7d483e701c8bcd1f739000501cb01aab3fb1eaffcf310fff6f308f3e2ed04abb6b502b6ecb56f8af167cee721b88f1e86ff14888926000701cb01858d02000601cb01cb1dfd250b8f06001901cb011c8a01020000000b9327b5098601f393b1e6c8a15186bba2988b4ebc81afd8b91a9480bac89318b2f18ed8f50fd8e6d6aba532000701d401f0c9e9abb102b0aecb929901aaabb48099599ceabd872bbdc1cbdf18aae2eddf08d98d8f93088ea0f9f502cf87f9ed02b8c4958b01c984e2db7886c0933ec0eacf1ebaf3e7118685e708f6fcf904acfea102b7dca16fb2ed67f48b21c4931e86ff148fa564000701d501869902000601d501df1dfd250b9306001a01d501f1010100001be5020100001bcd02000b9927bb098601f496a094c88351b28adc98814ee69efda6cb1aa28aa9e29918c081e9daff0fe19fe5ee8f3a000701cf01f399fbc5b302b1d2b2abeb01ab878ab5eb59cced89f52bd4f4f3fd18b7ef99fd08dde497990892cfddff02d0bca3e702b9ecaf8101c9f0fbf139000501cf013ee2bccd1ecba695118f9c9508fbe48b04afaa8302b984836feee768ac8121d6991e86ff149a8f27000701cf0187eb02000501cf0137fd1dfd250b9907001a01cf01cc010200001ba902000b9f27c1098601f5998ec2c7e551ddda9697f74f90bccaf4dd1ab09498fc9f18cd92c4dd890fe9d8f5b0f909afc8fafded04f5ea8ddfb502b2f699c5bd01abe2e0ebbd59fcefd6e32beca89c9b18c4fbc69b08e2bb9f9f0896fec28902d1f0cde102bb94c8f701cadd95870180da9da53f848ecb1edbd8c31198b2c30980cb9d04b1d5e502baabe570aae168e3f721e89f1e86ff14a4f90c81ed0681b30389bd01d1eb6df5389b1dfd250b9f09ff09a90983038101e701a5694d372321150f0b07050301131ba8010200001af901d600050601e3020100001ad902060a05130a1810080a25011a0a020a0110051ad5020300001ab70201000019f9020a0818210d1f0401082818010c0519f70203000019c702014100450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1279,1,true⟩],1889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 195 0x11a70214190e1a0a13061d0b0601020c0511a5020300001197190005060105018f0111870200050601f10100050601ef0100051f01db021113080411040f2201010d3307020e0510d91400053101d90100050601bf0100050601b70100050601af0100053a01a90214030129111a080103112f0304020e0510a71400051b01a30208082a0e150311071701180902010c01100510a10203000010a11c000506019d01000506019501000506018f01000506018502010000108302010900430101000100
      (by decide) ⟨944, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1279,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block52 (.nil))
      35 387 0x1391020a0b02052c03191502012801021703041005138f0203000013851d00056d01f902021e0618140e0a03190a0c0508070601100512f71600051d01d9020b0e230124140c1016020901060105010101120512d51800052f01cd02040f040c0d1c2a1520060f010c0502000012c7020f0d0425070a2002012d0402090b0302100512c32a00052101c30100052101af0201090228090b05640f0b160418090a06100512ab02030000129d02010000128902010c221109150334050b04010c0512873300053201fd02020c0130010201a10f0a040a0608010e1200053301e5020c3d1c0a020107181804050702030202100511e11600057901cf02050106010b0d1802133348042c170101101300051a01c70202040304181105020c085c1d0a1118090f01120502000011c10201a8041e040a1817010205010d01010101100511bf020f190b0c011305160105280403060f01100504000011bf02202c1c060b060118150a050804010e0511bd0203000011b90201000011b502016a00450101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1279,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block53 (.nil))
      35 371 0x15e50200055401df020c040816040724051c141803060702040102120502000015d3020c072214180f05042408040907010701100515cf3000051901c10206042730051301180207010805020e0515bd1400052101bd0201000015ab0205020c080f0c0d0507110402192f01011005151b000501e001158f020e0704102d0b150327120d030c05158b1300051901db023501230804010410160609010a050e0514d71400051a01cb02050b010e0a1404018e0c28020e05020e0514c91500051901c102030218020e601216100b0d0612010e0514bd1400051901bd021b031a181e06180c1809080304010e0514b90203000014831a00053301fb021c140f07060a0a341e02010705040e0513f702220d010d0b182b0104181401030306020b03120504000013f52e00050601df0100050601c50100050601c10201000013ad02050b080b12072f310903050402020e0513a902030000139d0201042e216b090418161202070c05139b02033300430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1279,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block54 (.nil))
      36 861 0x19bf02000bcb27ed098601ebd9f3fe8c8f4ec8d1aa84854c88a7a0c4f719adb7e096fd17d39b97bafb0f9ba1b9dacb2f000e01c7018588df9704000c01c70193819ff104000601c701b7809ffd04000601c701dc9b81b504000701c7019deea903000801c70112ff92d904000901c701c3fa8973e2b56bfe8322eccb1e86ff14f4ad12000701c70195c102000501c70139f71dfd240bcb07001a01c701be01020000000bcf27f1098601ecaba483cec34ee3e1abefc14ca2c8d6c98b19b6989cedd917dbb0a8c3bf0fa0c1de8ecf31000d01e001a7eaf6feab05000c01e001a1c7edbd04000601e001b9f4e2d904000601e001dd939db104000601e00195d1b19504000901e00185da8503000901e001c4e9f5748ab16ca3a722f8cf1e86ff14fbc912000701e00196cd02000601e0018b1dfd240bcf06001a01e001ab0101000019a1021808181503180b1a0505190511030e05199d1a000503fb010bd527f7098601eda5ac8bf2914f8cb9aed0db4cc9fae7cfa919c3a8f7efe317e7d08290a50fa8b294dcd508def4cbf18b048a94a3b4e302a983dcad89018eb489d49b4acc8587c52ab7b1e1ef14ac81b0cd08bea3c6e306e480baef02dec7c7ab02988f95d701969ed5b74cb2d7af25a9e0a7138fc5870a9782ff058bf4e102c691d774c6ab6cdb9d238ad51e86ff1586b30c81ed0681b303989f01d1eb6df53aa91dfd240bd509ff09a90983038101e701a5694d372321150f0b0705030113198f0101000018f3020e112b2102160310080207010e010e0518ed0203000018bf02010000188d020e0618083808111f080a05020c05188b026b0407020a0e18140416021701130509010f120518870205000017ed02071d023f08010b0d30071108104a02130101120517e902ac00055201bd021c1e1101160211071813040109030c01100517b9020b010b190e030718181602180207010b0301120504000017a7020100001799021301020225010c1815031601010612090f01120517930203000017835300053401e7026a0d010c1c013605141818010c0516e51200051701d90206075b03010810355a2907030c0516d71200052301bd0201000016b1020a020a020a0e0c0c2e01130519030e050201120516ad0203000016830201000015f7020f0d0b3d150116030104140906070201100515f302034100450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1193component_15Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,2,true⟩,⟨1279,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block55 (.nil))
      36 3134 0x22af02000aaf26d1098602dfc1e3ebb7e501d2f4a2a6eea346a6e0e2a4e144888fe5a2eb16d885a1e0f91594e2fdee9f0dceb6adedaf0988f3c89cfb04c4e7b9f9e5028880bda08b019eb3beaced52fcbf91b325dbbfcddd16d0bfe1eb07c5bff5f907a6dfbbf302b7cabed102a2d0e58701baf9bf976ffda0f53a90949b1ca9d7930fed919308a6f0cd0485fa9502a1f09567cbd160d0871f97af1e86ff12dae901a1000701d501eaed01d1eb66c333eb1bfb260aaf0e001901d50122ae02000501d501df02000ad126f3098602e8c2ccb9cf9b01d8a7fad5e2dd488da8f1f69f45e7abf0c69517a2b9a5c28715da96cef6e10dfb88e3a7d109a6d2eafc8504d3d8a18d9b028ee2a6a8f501a2bafdb293558ccdefcd26d797e1a3179adb879507de9ead8707bed9858d02bfc8acaf02aa89f7f901bfdecde97fdfd7fd3ff4efa31d86c9ed11b792db0990d9850189000501cf01a9a6eb6a9faf638cf91ffdd11e86ff13989712000701cf01f49302000601cf01951bfb260ad106001a01cf01de010200001fab02000ad726f9098601d9a282de86ab48b680f4d7b9468ede81ccb317afca80c49115e6b6a8c3c70e82f999f5d709abf2dac1c304d6a8b3a79d028ffb8bd7d301a396d3e7e555bcd0bcbb26ed81d5d517a7e7b3b307e2cd919107c2f682fb02c0fcd6a902abb291ef01c0cae6ff0180a7e38b4098f7d51d96fc9b11c0fddd0995ecc30189000501d301aacecd6adba963c4ef208fd71e86ff13a38112000701d301f5e502000601d301b31bfb250ad706001901d3011faa02000506bd010add26ff098602ebd9bcd59b9f01da9c8ae6a9f948ded8f7b8d346b69092d2d117bcdadbc69b15f2d68290ad0e8ae9d0c3dd09b192ca878104d8f8c5c19f029193f186b101a3f2aa9db755ecd389a92782ebca8717b4f3dfd107e6fbf59b07c79380e902c2b180a302acdaabe501c1b780950180efee9940bd80871da7aec911cae8df099b80810187000501d601abf6af6b97a363fce520a1dd1e86ff13adeb12000701d601f7b702000601d601d11bfb260add06001a01d601f7010100001eb702000ae52787098602ede8dce7cdf701dbbeeaf1aee14994f8fb8fcb46ead2fedaf917ce9bd4f3d3168380a4a1b50e95aa99abe509b892b48ea904dcb8dde3f70292dfcdc4d901a4ecc88fcf56acd6c591279ff8e59f17c6aeeff907ece4fad307cce4a8d102c4a1b89b02aebacead01c2c7a1dd0181cffd8140ed8b9f1dbd9cb111d7f7b709a1efa90190000501ca01add6876be79b64c7ad20b9e51e86ff13bca312000701ca01f9cf02000501ca0135f91dfd260ae507001901ca011eb6010200001daf02000af72799098601dead838a99cb4a8f8183b39947e0e9b1edd317f5cde5f9f116a7dfb187e70eacfbbd95f735000701ca01bb9389e7fb0296a9fdd0f3019be2a5caf311000501ca0127e1b6c2b505000501ca0107f9f1a6f105000601ca01c8beb68904000601ca0183a89eab41d9a4b51deeb3bb11f5b8bd09b1a9e314000501ca01b1cdad6d9b8965ef8f20eff71e86ff13dce112000601ca0102fec503000501ca0136d31dfd240af707001901ca011dae010200001ce902000b8127a3098601dff8bb97ffcd4ad2e987ffef48a2bcf8f885188bbefdd2d716bc949bdd910eba8c98988135000701c701bf9dd2ac9d0298a8d19ee50b000c01c70185e784b304000601c7018194cdd706c8adc18502caeafbff0285a4a2910184a0b0ed4295b2b31e89dcdd1285eaeb09b9f4f528000501c701b3e4fb6dfeff66cca9218e811e86ff13eee712000701c70181a302000601c701851dfd240b8106001a01c701e80100060391018f27b1098601e295a3aba8834bb1e18eb88148feb1f686cb18aa90d2829916d8de97baff0eccbd97ce8f2a000701ca01c4f99ea5b3029b8d938beb0b000c01ca01b8de93fd04000601ca018bacb79904000601ca01ce8fddf104000701ca019983d503000901ca019ce4c509c5f7db07000501ca01b6ecb56f8af167cee721b88f1e86ff14888912000701ca01858d02000601ca01cb1dfd240b8f06001901ca011c8b010100001bf302000b9327b5098601e2e6d3b0eab74bccf190a3bd4998d3ac8adf18b2f18ed8f516e0f3a8c3c30ed1ddbc829335000701c701c6caa1daa7029bf381aaff0b000c01c701c7a4e1c904000601c7018ea0f9f504000701c70187f9ed03000701c701ccc6c103000901c701a3abf109c9afaf07000501c701b7dca16fb2ed67f48b21c4931e86ff148fa512000801c7019901000601c701df1dfd240b9306001a01c701f201000607f8019527b7098601e38fabb3cbd14bdab991999b49a5e4878ce918b7a1ad84a316e4fdf187e50ed4adce9c952a000701c701c7b2e3b4e1029ca5f8bac90b000c01c701cec888af04000601c7018fdb9ba304000601c701cfc487eb04000601c7018fe6a7f704000901c701a6cfc709cb8b9907000501c701b894976fc6eb6886dd21ca951e86ff1492f312000701c70186df02000601c701e91dfd240b9506001a01c701e501000601c7019927bb098601e3e0dbb98e854bf5c99384d749c085bd90fd18c081e9daff16ed938290a90ed9cdf2d09908def4cbf18b04c983e6e9d5029d8be6d9dd3c000c01cd01dd8ed5fb04000601cd0192cfddff04000601cd01d0bca3e704000701cd0199eae303000901cd01ad96f309cec2ed07000501cd01b984836feee768ac8121d6991e86ff149a8f12000701cd0187eb02000501cd0137fd1dfd240b9907001a01cd01cd01000601cd019f27c1098601e4dae3c1b1d34c9ea195e5f149e7b7ce979b44ec989397ad18cd92c4dd8916f9b2dbdd8f0ee1bea99e9f06daede499b136000701cd019ea4cc88bb05000b01cd0128f2f8caad05000601cd0196fec28904000601cd01d1f0cde104000601cd0190e78f8504000901cd01b781f509d3d6ab07000501cd01baabe570aae168e3f721e89f1e86ff14a4f912000701cd0189bd02000601cd019b1dfd250b9f06001901cd011ba901010000000ba727c9098601e5fdc3ccb6bb4cd4c199bce94a9bfaba9fc3459d96f9cac518ded3be8ac11789dcfdee970eebfef286a706dfd0f9d4a93e000701d0019ff0a8c6e305000c01d0019085e5c504000601d0019ce7c7c104000601d001d3e185d904000601d00191ce94dd04000901d001c490cd09dac5d307000601d0018bbd70fad969aebf2280a71e86ff14b3b111000701d0018bd502000601d001c31dfd250ba706001a01d001fb010005039d01e502000bab27cd098601e6cef3d1f8ef4cefd19ba8a54ab69bf0a3d745b5d6ace49118e7b3fae19d1791f28ef6db0ef19f96baab06e282c4b1e53a000701cd01a0d696e5f705000c01cd019eccb39104000601cd019fdc8a9d04000601cd01d4d9a1d504000701cd0181d7c903000901cd01cad7f909ddfda707000501cd01bcfba971a2d569d3e3228cab1e86ff14bacd12000701cd018ce102000601cd01d71dfd250bab06001a01cd01e40100050586010bad27cf098601e6f7cbd4da894cfd999c9e834ac3accba5e145c1f686b0f718ebe4998ccb1795fcd7bafd0ef3efa8d4ad06e39ba9e0c337000701d001a1898df5c105000c01d001a5efd9f704000601d001a196abcb04000601d001d595afd304000701d0019bb8ff03000901d001cdfbcf09dfd99107000501d001bdb39f71b6d369e6b52292ad1e86ff14be9b12000701d0018da702000601d001e11dfd250bad06001a01d001d9010100001ab902000bb327d5098601e7f1d3dcfdd74da5f19eff9d4aeadedcabff45e6d59397a918f8f4f48ed517a29cb187e30efbdfdfa2b306e6e5d9ecdd40000701e901a2a1f3a49f05000b01e90129bbd9cea905000601e901a5c58fd504000601e901d6c9d9cd04000601e90192e8dda147a194f908000501e901d7e6d109e4eccf04e089f702bedb8171f2cd6a9eab22a4b31e86ff14c9851e000701e9018ef902000501e90138ff1dfd250bb307001901e9011ab80102000019f90212060204020a0e13051818171b170e0519f70203000019c902000bc927eb098601ebb19bfbaaf54ebb89a98ea74bfb96c5c2ed46edb1ece48b19a987c1ebcf17cf90cef6d90f98d1a7c0c906f3f6b4eee7048a94a3b4e302a6d291cfcd018eb489d49b4acc8587c52a8bddf98b14ac81b0cd08b5c5fecf06e480baef02dbdef3b702988f95d70195848cf34cb2d7af25a9e0a712fbef830a9782ff058bf4e102c3c29373ceb76bebb122e6c91e86ff14f0df0c81ed0681b30394fb01d1eb6df539ed1dfd250bc909ff09a90983038101e701a5694d372321150f0b070503011319c8010201ed00450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,true⟩,⟨1279,1,false⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1193component_15Block46 (.cons rankEight1155Head1193component_15Block51 (.nil)))
      18 2110 0x26e1020300070fbe0102ecade9fb81e701daced996cdf148efc8b299fb46c6bae9858917c293cdd7832000060f9e010e8e8be1e7b50600060f9e0104da83f5f7e70291d39eaae901a498abe6bf1200050fb501278bf2868f0500060fba01e8e3ce8307a5be980800060fc4010501d5011611bf01cddbdf030005108801acbbf76493fd63ec8109001b1088012601001c108801e001020000268902000a8926ab098602ee87f79d81b501dbd1c7c4cdd3499b97ec99f146f0d8b6d39b17d09dbcf1891684f0e1a98f0e96c4f1aa9f09b8f9bbffab04dceca5e3b50292f785c4bb01a4fad08fbd50ccaed5a527a3a5aead15fdc6f4ad07edbad68907a9ecfc8f02aed4b4f771000701d501cc9fe178fed2d53cc48acb1bc1edc510c18ec308d2ef9d03f78fd302adefe564cff763ec811ea5891e86ff12969f2e000701d501e0bb02000601d501ad1bfb260a8906001a0eb301880102000025ed02000a8b26ad098602eed0d0fdd6cf01dbfd96fecdc949a9dcffc4c346fee2a5eda117d4f68ccf8b1689a0ffd4bd0e99ada195ed09bae9c8ffd104dde4b5dccf0293add2cd8101a59bb1c7e750dcafc49f27ab8be6b71681f5d8b707ef82ae8b07aba79dbd02af90c2f571000601d201b5f0a8937996d6af3cd08db11bc7a8ff10c4b29908d4cb8703f7f3c902aeabdf64e3f563ec811eab8b1e86ff1299ed2f000701d201e18102000601d201b71bfb260a8b06001a01d201ec01000604fc019126b3098602f0aade9fd69d01dd8085accdab49d5acb9c4b947a8fff3bbb317e2fffbe9911696b1dad6c70ea1e6b0d8d709c0b9f080c304e0cce5c89d0294d1b9e6d301a5fdd5f0e5518cb2918d27c2bf8ed5168f8284d507f3d9b69107afd681c702b0c4ecef67000601d501b6dcc1a979dee1bd3cf495e31bd7dbad10ce9d9b08d9dec503fa9fab02afdfcd659fef63ec811ebd911e86ff12a4d72f000701d501e2d302000601d501d51bfb260a9106001901d50125990101000024e502000a9526b7098602f1bc91e180d101ddd7a4a0cd9749f2b6e099dd47c593d1efbf17ecb19ba595169f9297ada30ea7b790aff309c49a8a818f04e2bd85bad10295bed3f7df01a6bf98e1b951acb3ef8127d28bfee91697dfcce907f6e8e69507b2cac4a302b1bd88eb72000701d501a4d28d7a8ee8f13d8c9baf1be2d2a110d4e4c713000501d501fbe79703000501d501c7eb63ec811ec9951e86ff12abf30e000701d501e3df02000601d501e91bfb260a9506001a01d501e40102000024cb02000a9726b9098602f284ebc1d5eb01de82f3dacd8d4a80fbf3c4af47d39dc189c517f189eb839716a3c2b5d8d10eaa9fc09bc109c68a9781b504e3b595b3eb0295f5a180a501a6dffa99e351bcb4ddfb27d9f2b6f3169c8eb0f307f8b0be9707b484e5d102b1f996e971000601d201b7c8dabf7aa6eccb3d989e951be88ddb10d8889d14000501d201fccb8d02abc48365dbe963ec811ecf971e86ff12afc116000701d201e4a502000607e201f31bfb260a9706001a01d201ca01000504f2010a9b26bd098602f3969f83809f01deda92ceccf94a9e869a99d347efb19fbdd117fabb8abf9b16aca2f2afad0eaff09ff2dd09c9eab1828104e5a5b5a69f0296e2bb91b101a7a1bd8ab751dcb6bbef27e9bfa78716a4ebf98707fbbfee9b07b6f9a8ad02b2f1b2e568000601d201b890eba37ad6f3ff3db0a3e11bf384cf10decfc908caa48b03fe92f91c000501d20183e563ec811edb9b1e86ff12b6dd0e000701d201e5b102000601d201871bfb260a9b06001901d201249701010000000aa726c9098602f6cab9c6ffbb01e0dfefaaccbd4af5a58e99bf48c3ecbad9f51896cee8f3a716c6c4a8b3c10ec0e2bef8b109d58aff83e504eaf694fdbb0299aa89c4d501a8e685dcb352bcbbd5cb2898a5f7c316bf84d1c30884edfea707bfd6f0c102b5da86d96f000601ce01b9e99dcf7be78a9b3df8b4c51c93e9ab10f2a5cd14000501ce0182eabd02abc48366fbd963ec811effa71e86ff12ccb116000701ce01e8d502000601ce01c31bfb260aa706001901ce0123870101000022f102000aa926cb098601e18bbee4ccb34b83eaa1c49148d1f6a9f3fb189ba7b8d1a916caf4c6deef0ec3caeee3ff09d6fb8c848b04ebeea4f6d50299e0d6cd9b01a986e794dd52ccbcc4c528a08cafcd16c3b3b5cd0886b5d6a907c19191ef02b69694d702aca7ef8101ba8da6817bff8df53e84b7ab1c99a4e510f5c9a308caa48b0483ceb302abc483678fd763ec811f85a91e86ff12cfff01a0000702f001e99b02000502f00133cd1bfb250aa907001902f00122f0010204001201010e3701051304014802164304011301020238100c0a02011415000514010406020404182618080d0d1817020e0f000601010803d8011202a10109b3a994feb906000c029b0103918ddcaa93060007029501f0d58499a5050006028f016db2a4e8cb050005028a013386b3a8a305001402850106cafdf4f106c8adc1850a000a01fb0102988f95d705000501f60101a8ccb0fd01a8898d8101818de09178b6c7c77886c0935294b1c54cd1a1f34cb2d7af3ca082993899baff388384ab2b84cadb289297ed288295b11bb1bb9719e9939d19c5e0d119bbc7e54b003101b7013801001b01b70126d10113a90241e7a092f58f0a8326a5098615f7e086a7850d94d39db18305fde081dc8d04b1c6b4bb8101ffa080c9af01999399f8e9509cac88b724bbb6f89915f0bac88f07a5be98850787e0a0f702ada08afd0298ffa6fb01b4e086cb78b6c7c73ca082991bb1bb9710b7a3c10883d1c903f4e3f10298a1f16493fd5db5fb1e93831e86ff128bb50c81ed0681b302dee901d1eb66c3328f1bfb210a8309ff09a90983038101e701a5694d372321150f0b070503011313a8010301bb00070101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block58 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1193component_15Block18 hcut03 hcut04) (.cons rankEight1155Head1193component_15Block32 (.cons rankEight1155Head1193component_15Block31 (.cons rankEight1155Head1193component_15Block37 (.nil)))))
      16 2019 0x70a820102d6c282faf2f701cdc19bb091e144c0b3e5b0cb1400060a8101060a870114c79a9bdd990da1e9999ae508e7d4b0ba9d1200070a8101819fba8fd905000b0a810124dff6829f0500050a8101050a8601078ee8dbd10500060a81019aa7c0f10400050a81010501d201bb8cfd1bccefb10fb383c50b004a0a8101d101000b0a810102d78686929cf501cdea83d7de9344ce819d9fb11400060a8001060a860114cba4e4a1bb0da4bab1fcdf08e9b4aafc871200070a800181d2c5d0fb05000b0a800124e79c9ded0500050a8001050a850107909dcde30500060a80019adfc9c30400050a80010501d201c6a8a71bd2ad830fb68aff0b004a0a8001b501000b0a800102d8d28fd89aef01cee4bccec3a944f6e9c4ebe314000609ff01060a850114d7c4bdeea10dacadfca2cd08eed49ac1c512000709ff0182ebe894e105000b09ff0124fd8ef0d705000509ff01050a84010794bca49905000609ff019c87e3b904000509ff010501d201e7faa51be2e5f90fbfa1ad088eecf30f000509ff019ba9ab65c8b35eb8b909003809ff01e501000b09ff0102d9da9686eeeb01cfb68d9ddc8d459284b4c9af14000609fe01060a840114dfd9cef6e50db1d0ade6c108f2948fc59912000709fe0183d1ff97a505000b09fe01258bdba7f305000509fe01050a83010797a688bd05000609fe019cf7f4dd04000509fe016ffda0f538feb0f91bede19d0fc5b0a1089286ff14000509fe019c999765f0bf5edddd09003809fe01b101000b09fe0102da9e999e98e901cfdef5c5a8bf459fd1ecb89514000609fd01060a830114e3e497bb870db4a1c6c8bb08f3f48a878312000709fd0184858ad8c705000b09fd01259381c3c105000509fd01050a82010798dafacf05000609fd019daffdaf04000509fd010501d20189cca31bf39eef0fc8b7db0893d4850f000509fd019cd18d6684c55ef0af09003809fd019701000b09fd0102dba69fccece501d0b0c694c1a345baecdc95e114000609fc01060a820114ebf9a8c3cb0db9c3f88caf08f7b3ff8ad712000709fc0184eba1db8b05000b09fc0125a1cdfadd05000509fc01050a8101079bc4def305000609fc019ea08ed304000509fc016ffda0f539a082f71bfe9a930fcec6cf0896ee9114000509fc019dc0f966acd15f95d309003809fc01e501001b09fc010a8926af098601dd81d7958aeb49d5f2b1d8f947a9c3cebcf342a98dfe85f917e396c4e9d1168dd9ffacd30ea1f3f68c9706bdfac1a8b904b5f8b388f70294d3c0b893019aacbcbccf50ecd0b89127c2e4d1951686ad9af907f3e0f6d107ace4b3d302afcdc99b67000701d10194f8dd78fed2d507000501d101ccefb103000501d10188b8db03f8d9870299c9d364f89b5dedf11ea5891e938312969f08a1b105cdd502e0bb23000601d101ad1bfb260a8906001a01d101cf01000601d1018b26b1098601ddadc9ccaa9149e4c399b8db47b7d8e2c7a942b6a3f9efdb17e7f2f697e316928bfdfac90ea4dec6f4d506bf9fabef9b04b6e8e5fef502958ab9a589019acb9096fd50fcd7dba327cad1a9ef168adddedb07f5a9eee307ae9f9fc902b089efa166000601d101b6b98fc778b6c7c73cb891b51bd2ad8310bdedbd088a85e103f9bda5029a81c9658ca15e80c31eab8b1e93831299ed08a38305cdd502e18101c3dd66c332b71bfb260a8b44001901d10125b302000601d1019126b7098601deb1a0f288834a90b5d0d88147e2989ee6cb42dde5edad8117f6888aa299169fa1f9e4ab0ead9eb9ae8f06c38debc3c104b9b9fee0ef0296afa3ebeb019ba78ba68751acedc4d927e297b3fd1697efaa8107fa84d79907b2cfe3ab02b1bee1b366000701d101a5d48579dee1bd3d8cc6d71be2e5f910d4f0af08dd9cb103fbe9ff02b0d99965c8b364bc891ebd911e938312a4d72e000701d101e2d302000601d101d51bfb260a9106001a01d101e301000601d1019526bb098601df8985e0c6cf4aadd7a097c547fec2c6fbb742f891e580c517ffc0ecfebd16a885f780970eb2f3daff8b06c5d7c0d18504bb9ae4cceb02979d95c5d7019be4b2dae351ccfc8afd27f1f0e5b116a0d0b1c507fd96c7bd07b5c5bb9702b2b7adbf66000601d101b7ee81d97a8ee8f13da4d5f31bede19d10dbbaab14000501d101fdb2bb02adb49b65f0bf64bc891ec9951e938312abf316000701d101e3df02000601d101e91bfb260a9506001a01d101af01000601d1019726bd098601dfb4f897e5f54abca887f7a7488cd7db85ed4385a7e0eaa718849d9eaccf16acb7f5ce8d0eb5deabe7c906c6fcab97e704bc8b97c2e90297d48eb2cd019c8386b59151dd83ae8f27f9ddbe8b16a580f5a707fedfbfcf07b780a78d02b2f3d3c566000701d1019298c37aa6eccb3db0ddc11bf39eef10dedfa913000501d101fe96d903000501d10184c564bc891ecf971e938312afc10e000701d101e4a502000501d10132f31bfb260a9707001901d101249502000501d1010a9b26c1098601e08cdd86a4c14ad9c9d7b6eb48a982839ad9439fd3d8bdeb188dd68188f316b59bf2e9f90ebbb3cdb8c506c9c680a5ab04bdebfdaee50298c2808cb9019cc0ade9ed51fd91f4b32889b6efbf16ade1fceb0881f1aff307b9f5fef902b3ec9fd102ae98d78901b8dac6977ad6f3ff3dc8ecdd1bfe9a9310e5a9a508d194e303ffdf9502adb49b66acd164bc891edb9b1e938312b6dd0c81ed0683e702e5b101d2bf66c333871bfb260a9b0a8309a90983038101e701a5694d372321150f0b070503011323e3010101ce00210101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1193component_15Block59 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons (rankEight1155Head1193component_15Block58 hcut03 hcut04) (.cons rankEight1155Head1193component_15Block57 (.cons rankEight1155Head1193component_15Block56 (.nil))))))
      23 1761 0x26e302000a8326a5098602d3edf386a18101cbf591ea93e743fcb0ce86cd41e7a092f58f15f7e086a78514bafac290b30d94d39db18308e2b4c0f4df04b1c6b4bb8101ffa080c9af01999399f8e9509cac88b724bbb6f89915f0bac88f07a5be98850787e0a0f702ada08afd0298ffa6fb01b4e086cb78b6c7c73ca082991bb1bb9710b7a3c10883d1c903f4e3f10298a1f16493fd5db5fb1e93831e86ff128bb501a1000701d501dee902000601d5018f1bfb260a8306001a01d501e201020000268b02000a8926ab098602d5b9ab94878301ccef99f2b7b544a588d0e7e7428ed2a3fbad1684f0e1a98f14c79a9bdd990d9cc3d3ff8908e7d4b0ba9d04b496c6d5830280b8e5f88d0199eef0aebb50ccaed5a524d1a0eccb15fdc6f4ad07a9ecfc8f078bfd9ee502aed4b4f7029aa7c0f101b5cc9fe178fed2d53cc48acb1bc1edc510c18ec30888b8db03f78fd30299c9d364cff75dedf11ea5891e86ff12969f01a6000701d501e0bb02000601d501ad1bfb260a8906001901d501268a0102000025ef02000a8b26ad098602d5fd9398d3d901cd97f1f598cf44b2d0d1ddc5429be2fefdb71689a0ffd4bd14cba4e4a1bb0d9f93e6998b08e9b4aafc8704b586ccddd90280ebdd87d7019a8db7eb8150dcafc49f24d8c493b11681f5d8b707aba79dbd078db1c8df02af90c2f5029adfc9c301b5f0a8937996d6af3cd08db11bc7a8ff10c4b299088a85e103f7f3c9029a81c964e3f55e80c31eab8b1e86ff1299ed01a7000701d201e18102000601d201b71bfb260a8b06001a01d201ee01000604fc019126b3098602d7c8cba6b9db01ce91f9fdbc9d44dba8d4bedf42c3959083d51696b1dad6c714d7c4bdeea10da7849ce79108eed49ac1c504b7d6def7db028284c2b6b5019ae98ea0d3518cb2918d24eeae87e3168f8284d507afd681c70791cec6cd02b0c4ecef029c87e3b901b6dcc1a979dee1bd3cf495e31bd7dbad10ce9d9b088eecf303fa9fab029ba9ab659fef5eb8b91ebd911e86ff12a4d7019c000701d501e2d302000601d501d51bfb260a9106001901d501259b0101000024e702000a9526b7098602d8d09bafd38701cee3aa82fed144f6b8d6aa9b42ddb6c687e9169f9297ada314dfd9cef6e50daca4c19b9508f2948fc59904b9b6eb89870282eab0d5c9019ba69d99df51acb3ef8124fcf4d5af1697dfcce907b2cac4a30794b79ac102b1bd88eb029cf7f4dd01b7a4d28d7a8ee8f13d8c9baf1be2d2a110d4e4c7089286ff03fbe797029c999765c7eb5edddd1ec9951e86ff12abf301a7000701d501e3df02000601d501e91bfb260a9506001a01d501e60102000024cd02000a9726b9098602d99483b49fdd01cf8c8285dfeb458480d79ff942eac7a189f316a3c2b5d8d114e3e497bb870daef4d3b59708f3f48a878304baa6f191dd02839da7e593019bc4e4d6a551bcb4ddfb258497fc95169c8eb0f307b484e5d10795ebc4bb02b1f996e9029daffdaf01b7c8dabf7aa6eccb3d989e951be88ddb10d8889d0893d48503fccb8d029cd18d65dbe95ef0af1ecf971e86ff12afc101a6000701d201e4a502000501d20132f31bfb260a9707001a01d201cc01000504f9010a9b26bd098602da9bd3bdb98901cfddb28ba29f459f90d98bb54384e8d78e8716aca2f2afad14ebf9a8c3cb0db494f7e99b08f7b3ff8ad704bc86fda3890284839684a7019c81f3cfb151dcb6bbef2592dec9e116a4ebf98707b6f9a8ad0798d498af02b2f1b2e5029ea08ed301b890eba37ad6f3ff3db0a3e11bf384cf10decfc90896ee9103fe92f9029dc0f96683e55f95d31edb9b1e86ff12b6dd019d000701d201e5b102000601d201871bfb260a9b06001901d201249901010000000aa726c9098602ddb2c3d9858d01d1d1c29be9bb45f0c0decde943d3ccf99ac316c6c4a8b3c11584b8dbdd970dc3f5e585a70981f3de95d304c1a7a1d78d0286b4e0e1e3019db9a0bad552bcbbd5cb25beb2b2c516bf84d1c307bfd6f0c107a18e948b02b5da86d902a0f0c2bf01b9e99dcf79000501d501e3a6f31c93e9ab0fe0f3ab08a0bcb50482eabd02a090bd66fbd96085bf1effa71e86ff12ccb126000701d501e8d502000601d501c31bfb260aa706001901d50123890101000022f302000aa926cb098602ddf6abddd1e301d1fa9a9ecad545fe88dfc3c743e0ddd49ccd16caf4c6deef1588c3a4a1b90dc6c5f79fa90983d3d8d7bd04c297a7dfe30286e7d7f1ad019dd7e7f79b52ccbcc4c525c5d5d9ab16c3b3b5cd07c19191ef07a2c2be8502b69694d702a1a8cb9101ba8da6816ffda0f539eec29d1c99a4e50fe3fae508a289bb0483ceb302a0c8b3678fd76098911f85a91e86ff12cfff0c81ed0681b302e99b01d1eb66c333cd1bfb260aa909ff09a90983038101e701a5694d372321150f0b070503011322f2010201d9002b0101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1193component_15_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1259,1,false⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1277,1,false⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1193,1,false⟩],1251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1193component_15Block59 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1259,1,false)] 1261 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1277,1,false)] 1279 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1293 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1193,1,false)] 1251 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1193component_15_closed hcut01 hcut02 hcut03 hcut04)
