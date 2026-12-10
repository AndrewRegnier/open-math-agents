import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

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

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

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

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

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

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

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

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def threeTailHeadOk (B : ℕ) (ss : List Slot) (p : ℕ) (hint : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let b : Box := ⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩
  !mayBeOddPrime p ||
    decide (B ≤ number b.minimum * (tailPrimeFloor b.next 2).prod) ||
    decide (2 * number (ss.map Slot.minimum) * p ≤ divisorSum (ss.map Slot.minimum) * (1 + p)) ||
    exponentCapOk B b ||
    twoTailBandOk B b hint.1 hint.2.1 hint.2.2.1 hint.2.2.2

private theorem threeTailHeadOk_closes {B p : ℕ} {ss : List Slot} {hint : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p)
    (h : threeTailHeadOk B ss p hint = true) :
    (⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩ : Box).ClosedBelow B := by
  have hp2 : 1 < p + 2 := by omega
  have ho2 : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hsize | hmin) | hcap) | hband
  · exact closeBelow_of_ranked_minimum_ge ho2 hsize
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) hmin) B
  · exact exponentCapOk_closes hp2 ho2 hcap
  · exact twoTailBandOk_closes hp2 ho2 hband

def threeTailHeadsOk (B : ℕ) (b : Box) (hints : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * hints.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  hints.zipIdx.all (fun ⟨hint, i⟩ => threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {hints : List (ℕ × ℕ × ℕ × ℕ)}
    (hodd : Odd b.next) (hok : threeTailHeadsOk B b hints = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr, hdef, hsize⟩, hheads⟩ := hok
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have hbase : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [max_eq_right h] using nextThreshold_odd b
    · simpa only [max_eq_left h] using hodd
  have hstart : Odd start := firstAllowedOdd_odd hbase 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p hlo hhi hp hop
    have hlt : p < nextThreshold b := by
      by_contra! h
      exact hhi.not_ge (firstAllowedOdd_le_prime hbase hop hp (max_le hlo h) 32)
    have hbound := threshold_odd_product_le hop hlt hdef
    have hmul := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by decide)
    let u := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    change (2 * u - s) * p ≤ s at hbound
    change ((2 * u - s) + s) * p = (2 * u) * p at hmul
    change 2 * u * p ≤ s * (1 + p)
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply closeBelow_jump_next (stop := start + 2 * hints.length)
  · exact closeBelow_of_minimum_ge hsize
  · intro p hlo hhi hp hop
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := hstart
      obtain ⟨c, hc⟩ := hop
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have hil : i < hints.length := by omega
    have hmem : (hints[i], i) ∈ hints.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hil, ?_⟩
      simp [List.getElem_zipIdx]
    have hhead := hheads _ hmem
    change threeTailHeadOk B ss (start + 2 * i) hints[i] = true at hhead
    rw [hi] at hhead
    exact threeTailHeadOk_closes hp hop hhead

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readThreeTailHints : ℕ → List ℕ → Option ((List (ℕ × ℕ × ℕ × ℕ)) × List ℕ)
  | 0, rest => some ([], rest)
  | count + 1, source => do
    let (H, rest) ← readVarNat 64 source
    let (hint, rest) ←
      if H = 0 then some ((0, 0, 0, 0), rest)
      else do
        let (Q, rest) ← readVarNat 64 rest
        let (G, rest) ← readVarNat 64 rest
        let (k, rest) ← readVarNat 64 rest
        some ((H, Q, G, k), rest)
    let (hints, rest) ← readThreeTailHints count rest
    some (hint :: hints, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (hints, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b hints = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨hints, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact threeTailHeadsOk_closes hok.1 hok.2
      · contradiction
    · exact (twoTailPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def maxIncrement (s : Slot) (room : ℕ) : ℕ :=
  if s.fixed then 0 else Nat.log s.prime room

private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all fun e =>
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss

def sharedExponentBudgetOk (B : ℕ) (b : Box) : Bool :=
  sharedExponentBudgetAux [] (exponentBudget B b) (exponentCapSlots b)

private theorem indexProduct_append (as bs : Coordinates) :
    indexProduct (as ++ bs) = indexProduct as * indexProduct bs := by
  simp [indexProduct, List.prod_append]

private theorem indexProduct_le_two {cs : Coordinates} (h : capNonabundant cs = true) :
    indexProduct cs ≤ 2 := by
  have hsum : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true h : divisorSum cs ≤ 2 * number cs)
  unfold indexProduct
  rw [coordinate_index_eq]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  by_cases hz : (number cs : ℚ) = 0 <;> simp [hz]

private theorem sharedExponentBudgetAux_sound {ss : List Slot} {xs : Coordinates}
    (hf : List.Forall₂ NumericalFit ss xs) {done : Coordinates} {room : ℕ}
    (hc : exponentCost ss xs ≤ room)
    (hok : sharedExponentBudgetAux done room ss = true) :
    indexProduct (done ++ xs) ≤ 2 := by
  induction hf generalizing done room with
  | nil => exact indexProduct_le_two (by simpa [sharedExponentBudgetAux] using hok)
  | @cons s x ss xs hx hf ih =>
    rw [sharedExponentBudgetAux, Bool.or_eq_true] at hok
    rcases hok with hcap | hsplit
    · rw [indexProduct_append]
      refine (mul_le_mul_of_nonneg_left (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two hcap
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
      have hpow : 0 < s.prime ^ e := pow_pos hp _
      have htailPos := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have hcharge : exponentCost ss xs ≤ room / s.prime ^ e :=
        (Nat.le_div_iff_mul_le hpow).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases hfix : s.fixed
        · simpa [maxIncrement, hfix] using
            Nat.le_log_of_pow_le hx.1 ((Nat.le_mul_of_pos_right _ htailPos).trans hc)
        · simp [maxIncrement, hfix, e, hx.2.2.2 hfix]
      have hbranch := List.all_eq_true.mp hsplit e
        (List.mem_range.mpr (Nat.lt_succ_of_le he))
      let y := (s.prime, s.exponent + e)
      have hhead : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (Nat.add_sub_of_le hx.2.2.1).ge
      have hbound : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, List.singleton_append] using ih hcharge hbranch
      have hmono : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply mul_le_mul_of_nonneg_left _ (coordinate_prod_nonneg done)
        exact mul_le_mul_of_nonneg_right hhead (coordinate_prod_nonneg xs)
      exact hmono.trans hbound

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next)
    (hodd : Odd b.next) (hok : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have hf := numericalFit_of_matches hnext hodd hmatch
  have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.mul_comm]
    exact hbound.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf hcost hok
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readSharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 132 :: 0 :: tail =>
    if 1 < b.next ∧ Odd b.next ∧ sharedExponentBudgetOk B b = true then
      some (true, tail)
    else none
  | _ => fallback.verify b data

def sharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readSharedExponentPruning fallback
  sound := by
    intro b data tail h
    unfold readSharedExponentPruning at h
    split at h
    · split at h
      · rename_i hok
        exact sharedExponentBudgetOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

open scoped BigOperators

namespace OddWeirdSubproblems

theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def exponentOneCoordinates (qs : List ℕ) : Coordinates :=
  qs.map fun q => (q, 1)

private theorem number_exponentOneCoordinates (qs : List ℕ) :
    number (exponentOneCoordinates qs) = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show exponentOneCoordinates (q :: qs) = (q, 1) :: exponentOneCoordinates qs from rfl]
    rw [number_cons, pow_one, ih, List.prod_cons]

private theorem divisorSum_exponentOneCoordinates (qs : List ℕ) :
    divisorSum (exponentOneCoordinates qs) = (qs.map (· + 1)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change powerSum q 1 * divisorSum (exponentOneCoordinates qs) = _
    rw [ih, List.map_cons, List.prod_cons]
    have hs : powerSum q 1 = q + 1 := by simp [powerSum, Nat.add_comm]
    rw [hs]

theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map fun q => (q, 1))) (hz : 0 < z)
    (hprod : qs.prod ≤ z ^ qs.length)
    (hlower : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map fun q => (q, 1))).Deficient := by
  have hi := (Nat.mul_le_mul_right qs.prod hlower).trans
    (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_left (divisorSum fs) (fang_multiplicative_mean hprod))
  have hsum : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (pow_pos hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using hsum

private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (heq : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have hprime (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have hordered (cs : Coordinates) :
      cs.Pairwise (fun x y => x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  exact ⟨(hprime xs).mpr (heq.symm ▸ (hprime ys).mp hv.1),
    (hordered xs).mpr (heq.symm ▸ (hordered ys).mp hv.2)⟩

private theorem number_exponentOne_dvd {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    number (exponentOneCoordinates (ys.map Prod.fst)) ∣ number ys := by
  induction ys generalizing p with
  | nil => simp [exponentOneCoordinates]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, he, ht⟩ := h
    change q ^ 1 * number (exponentOneCoordinates (ys.map Prod.fst)) ∣
      q ^ e * number ys
    exact Nat.mul_dvd_mul (pow_dvd_pow _ he) (ih ht)

def oldDecrementTailMeanOk (B : ℕ) (b : Box) (i z : ℕ) : Bool :=
  let m := number b.minimum
  let ds := decrement b.minimum i
  let k := b.remaining
  decide (0 < z ∧ number ds < m ∧ B ≤ m * (z ^ k + 1) ∧
    2 * number ds * z ^ k ≤ divisorSum ds * (z + 1) ^ k)

theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (hok : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  unfold oldDecrementTailMeanOk at hok
  obtain ⟨hz, hdec, hB, hsum⟩ := of_decide_eq_true hok
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have hymap : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have hminmap : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes hmatch.1
  have hv' : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, hminmap, hymap]
  have hxs : number b.minimum ∣ number xs := minimum_dvd hmatch.1
  have hys : number ys' ∣ number ys := number_exponentOne_dvd hmatch.2.1
  have hxsle := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) hxs
  have hyspos : 0 < number ys := number_pos (fun p hp => hv.1 p (List.mem_append_right _ hp))
  have hysle := Nat.le_of_dvd hyspos hys
  have hys'pos : 0 < number ys' :=
    number_pos (fun p hp => hv'.1 p (List.mem_append_right _ hp))
  have hbound : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using hmatch.2.2
    rw [hq]
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hxsle ((Nat.succ_le_of_lt hlarge).trans hysle))
  have hdvd : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Nat.mul_dvd_mul ((decrement_dvd _ _).trans hxs) hys
  have hlt : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Nat.mul_lt_mul_of_pos_right hdec hys'pos).trans_le (Nat.mul_le_mul hxsle hysle)
  have hnondef := not_deficient_of_tail_mean hv' hz hbound (by
    simpa only [qs, List.length_map, hmatch.2.2] using hsum)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 133 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (z, tail) ← readVarNat 64 tail
    if oldDecrementTailMeanOk B b i z then some (true, tail) else none
  | _ => fallback.verify b data

def tailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readTailMeanPruning fallback
  sound := by
    intro b data tail h
    unfold readTailMeanPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact oldDecrementTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem tailExponentPositive {ys : Coordinates} {p : ℕ} (ht : TailFits p ys) :
    ∀ y ∈ ys, 0 < y.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨q, e⟩ := y
      obtain ⟨_, _, _, _, he, ht⟩ := ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih ht x hx

theorem dropLastTailMean_closes {B z : ℕ} {b : Box}
    (hr : 0 < b.remaining) (hz : 0 < z)
    (hB : B ≤ number b.minimum * (z ^ b.remaining + 1))
    (hsum : 2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize _ hproper
  have hne : ys ≠ [] := by
    intro h
    rw [h] at hmatch
    have := hmatch.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast hne
  have hsplit : zs ++ [last] = ys := List.dropLast_concat_getLast hne
  have hlast : last ∈ ys := by
    rw [← hsplit]
    simp
  have hp : last.1.Prime := hv.1 last (List.mem_append_right _ hlast)
  have he := tailExponentPositive hmatch.2.1 last hlast
  have hsub {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have hvz : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, hsplit]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map fun y => (⟨y.1, 1, false⟩ : Slot)
  have hfits : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map fun y => ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨hvz.1 y (List.mem_append_right xs hy), rfl,
      tailExponentPositive hmatch.2.1 y (hsub hy), by simp⟩
  have hbases : slots.map Slot.minimum = ps.map (fun q => (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have hproduct : number (slots.map Slot.minimum) = ps.prod := by
    rw [hbases]
    simp [number, List.map_map, Function.comp_def]
  have hvalid : PrimeCoordinates (b.minimum ++ ps.map (fun q => (q, 1))) := by
    rw [← hbases]
    simpa only [Box.minimum, List.map_append] using minimum_valid (List.rel_append hmatch.1 hfits) hvz
  have hminDvd := minimum_dvd hmatch.1
  have hbaseDvd : ps.prod ∣ number zs := hproduct ▸ minimum_dvd hfits
  have hxsPos : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have hzsPos : 0 < number zs :=
    number_pos fun y hy => hvz.1 y (List.mem_append_right xs hy)
  have hminLe := Nat.le_of_dvd hxsPos hminDvd
  have hbaseLe := Nat.le_of_dvd hzsPos hbaseDvd
  have hpLe : last.1 ≤ last.1 ^ last.2 := by
    simpa using Nat.pow_le_pow_right hp.pos he
  have hfullBase : ps.prod * last.1 ≤ number ys := by
    rw [← hsplit, number_append]
    exact Nat.mul_le_mul hbaseLe (by simpa [number] using hpLe)
  have hroom : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hminLe ((Nat.succ_le_of_lt hlarge).trans hfullBase))
  have hlen : ps.length = b.remaining - 1 := by
    simp [ps, zs, hmatch.2.2]
  have hprefixRoom : ps.prod ≤ z ^ ps.length := by
    by_contra! hlarge
    have hzlast : z < last.1 := by
      by_contra! hlz
      apply hlarge.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hnext := (List.pairwise_append.mp hv.2).2.1.rel_dropLast_getLast hy
      exact hnext.le.trans hlz
    have hpow : z ^ b.remaining = z ^ ps.length * z := by
      have hr' : b.remaining = ps.length + 1 := by omega
      rw [hr', pow_succ]
    rw [hpow] at hroom
    exact hroom.not_gt ((Nat.mul_lt_mul_of_pos_right hlarge hz).trans_le
      (Nat.mul_le_mul_left _ hzlast.le))
  have hnondef := not_deficient_of_tail_mean hvalid hz hprefixRoom (by simpa only [hlen] using hsum)
  have hdvd : number (b.minimum ++ ps.map (fun q => (q, 1))) ∣ number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append, ← hsplit, number_append]
    exact Nat.mul_dvd_mul hminDvd (dvd_mul_of_dvd_left hbaseDvd _)
  have htailLt : number zs < number ys := by
    rw [← hsplit, number_append]
    have hpPow : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using hpLe)
    simpa using Nat.mul_lt_mul_of_pos_left hpPow hzsPos
  have hlt : number (b.minimum ++ ps.map (fun q => (q, 1))) < number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append]
    exact (Nat.mul_le_mul hminLe hbaseLe).trans_lt
      (Nat.mul_lt_mul_of_pos_left htailLt hxsPos)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

def dropLastTailMeanOk (B : ℕ) (b : Box) (z : ℕ) : Bool :=
  decide (0 < b.remaining ∧ 0 < z ∧ B ≤ number b.minimum * (z ^ b.remaining + 1) ∧
    2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1))

theorem dropLastTailMeanOk_closes {B z : ℕ} {b : Box}
    (hok : dropLastTailMeanOk B b z = true) : b.ClosedBelow B := by
  obtain ⟨hr, hz, hB, hsum⟩ := of_decide_eq_true hok
  exact dropLastTailMean_closes hr hz hB hsum

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readDropLastTailMean {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 134 :: 0 :: tail => do
    let (z, tail) ← readVarNat 64 tail
    if dropLastTailMeanOk B b z then some (true, tail) else none
  | _ => fallback.verify b data

def dropLastTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readDropLastTailMean fallback
  sound := by
    intro b data tail h
    unfold readDropLastTailMean at h
    split at h
    · obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact dropLastTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readBoundedTailPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 136 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    if boundedTailPaletteOk B b G k ceilings then some (true, tail) else none
  | _ => fallback.verify b data

def boundedTailPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readBoundedTailPalette fallback
  sound := by
    intro b data tail h
    unfold readBoundedTailPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact boundedTailPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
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

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkCofactorPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (hcuts : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (cofactorPalettePruning (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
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


namespace FangNoSevenA13D6535.Na13d6535e1ee

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 61 3 (10 ^ 21)) →
  closes [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 43 3 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 61 3 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := fun connective covered => connective covered

end FangNoSevenA13D6535.Na13d6535e1ee


namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block0 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 195 0x30504050505000501990104050703000630018b01000630018a040203000601950103051201b803f302e901a801e301841803ee6b0a1400070101051301870100053c0101860402000004050000000001810201863603a80197380187301802843401f0181601010110057f020300000405082f000730017d01000507017c0402000003050305010800810d00061601030573040100000405040508000405071000071801650201000003050405010700810d00050801060701840100050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block1 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 263 0x30504053401836301fb75019d3e02920103df5c0201020e00000004fe0501da03017e038202da01020a2a000501ac010801000510010a000003000b01cb0103056d040100000305030a0008018d010b01bf0167020000030566040800054d01040508000405070700053a015b0201a87f4140170c140187013e01020c05590203000004052a02c41a02be274a7802a003a7090a0000000107008100000132000969015f02000004055e04020000000002ee01a001c602a3028f0b038b0f0c0a0a1e0006010105040104050a00018651011c03907a03c806029a480b350402020110000000010900812000060c0100000003000811018404050a00020600810900070101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block2 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block0 (.nil))
      13 201 0x401000712010515019f040103000a3601018d0200050801018c040204000b4201050401040509030005420171010005070170040200050c0106130165020000030564040200000084040509100005018301055f01060a0107630108650107d4839902c6d6b3021adf04cb0d00062e0104000405079ba3e0cd07f0eceaef0212f503ee050300896593e7a4e9af21dbf7e1cde5020d92039c050300890405082f00071e010305030503050405080900050e0104050405080004050709000809018401000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block3 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 220 0x305030300050201050185010a24018d829901018ca40ac205040b00082b010701bf01076101030501c8b99701dd9bdd02fec59f0373f109c81300087f01040565ccc50182aef7026cb4099f0e000669010197bba3028f87e102b6f6cb0351fc0885050300890eb9a3a11cf8b98b0238fb06da2200075c01076001030559b5c50155fd089e0504008900000283a8a90286f2e301afeea10341810794050300891994d5911284e1db0214e9b52dee050300890000000001eeb0d0bf86df019fd68e90aab5021ffa058205030089040508000405075900060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block4 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 103 0x6140105000200066601061201071801070a01000100091001060e01070002000a1e01040501df97c702a6fbed020282c20ea40503008914000629010305030501f7df95028385870201cd840cdc05030089000000000405040508000405072300080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block5 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 174 0x61e010401000b1a010508018101000a2c01040508030009140102b30200082e010701000a1a01e30100062e01030503050104008108000b3c01f504010000040504050405080c00082801ed0401030008590107000405040500074d0104000405080500060101061001bf010008100107000200052101cd04010004000706010305040505000405080900051d0101ab020005080101aa0402000003050080040508000405071100060101000100
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block6 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block5 (.nil))
      14 212 0x701010501b30104050405070500090101056601830402cb0400063901c1040300000500051e01050502000573010ac90405a50500051d0105a4040304000801810104dd0200052d0104dc0402b3020100030502ae04040e0008340100800305008006000a2e01058302000508010582040204000641010395020006080194040203000510010503050405080000080007180103c3020007180180040508000405070800050f01030502a90401000003050a00071101eb0100061101ea0402030005010100018f0200000305018e040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block7 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 202 0x2000922010b01e0010ca10406930500052101069004030000000700096d010acd0200050185010acc0405ab0500051e0105a604040000000008000c1e0105830402cb020100030502c104030e000a2a01071601b5040103000b6901081801a90100081801050100051201090100075501029f04010000030700051d010405020006370101e9020300053a01e8040200000305040504050700000001a702187101b8650401c2750c060402010c050200240005040104050903000a010100030501a3040100000900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block8 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 273 0x4000633010ab102000537010ab00405a105000502900105980404000000000405070b0009019b0105019101df04010000030507000701a3018702020005018401860401c50208081020013a0507582001241c240a514001120501c102020204081020370904211a032d111b01dc0405120501bf02073500050701f7010005330108f60401be167501f5443b02d3230a201c0202010e050100030504bb0404000004050305240008600102f5020300052a01f4040200053d010405070300051a0103a902000d1a010935010305029d04010600061b01051701062101f10100062101f0040200000405040508000405070e000a01010001bd020000030501bc046102010003055e040400001600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block9 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block8 (.cons fangCompactRawcomponent_11Block7 (.cons fangCompactRawcomponent_11Block6 (.cons fangCompactRawcomponent_11Block4 (.cons fangCompactRawcomponent_11Block3 (.nil))))))
      16 118 0x4050200084c010a6f01063c010b9998d1b0cb14a5fdd6c09902098d02d7050300891dfdc79dd9d909ff97df9df30206aa029e050300892a0007140107310103050305030504050809000526011dadfecee2e709e4d4efcbcd0203c601d6050300890405080004050700000003052100150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block10 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 224 0x40506048502b8180191405f01804f5a01ef10060101011000000001b101a8182701ba019403f802ff240b2b000a33010c31010a59016304010000172d02e403b501b92804fa010201130006300100840200062c01010600810400062a0163020000040562040200001b02a23603903018019e5d050601010c00001d00083001091e0159040100000000294904c05502d201d9132a060714000633010b2501840000000055021102d80b0e20019701285b3a02010c05530203001b0005040104050a000005000519015302010004000908010405080004050700000000000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block11 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 223 0x61801000003053481041a08000633011a8004030000000700064b010701900107bd0200066a0107018001ff0100063b01fe0402810400063b01ff040403000667011ccd040ea705000527010ea60403040008370104050405070500064501e101000501830103e00401f105000501820101f00404000500071601050801bb0100092601060601051a01040002000522010a2001d90401000400050601070100050601050003050405080700071a010305029904010000030500800405080004050713000a01010001d5020000030501d4046b02010003056a040400001600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block12 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block11 (.cons fangCompactRawcomponent_11Block10 (.nil)))
      13 188 0x30504050500030504050a00084f0101cd020300051c01cc0402000501a201091a010c3201af0100083201030504050805000a1a019d040103000e7501081401018502000613010305008400000007000538017504010000030522019602cf0f02c10d53038b01e501910a0000003301eb4904d701da01c3432801e01602010c00000004050800000003050a003a00082a016d01000519016c040200000405040508000405070e00050e016102000003056004020900070101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block13 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 297 0x40504050a050005028d010a43016f04010000582202cb2c02963206018002c903a7040301010e0000000503af103101019201d603b1039f110a00002e00064201064c01000002000738016d0401000017046a01a64103d802892802070a00000002e43d02c7750802c4120b02e63018010c002800082f010801000513010405070300081f01074c01061d0163010005070162040200040005040104050a00010600810800062b01670100052b0166040200006001ba019260180501ea492101f704050c001700070401840002000526015d02000004055c0402000002e9029d48091b01b42501a003340102d05d01010110210005340101090081000000005b02736f16029c02244902be01ad0a01020c05590203001f000908010405080004050700000000000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block14 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block13 (.nil))
      11 149 0x40100054701085d010283020005080102820200085f01030500800400071601f3040100000500115101d50100085101030504050805000a3901bb04010300124e01019b020300051c019a04020000030600050201062b01000100092d01018504010000030503050084000000007b02000003057a04020000040504050800040507002500060b0103056b04010500050101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block15 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block14 (.nil))
      13 202 0x400060801dd010006019901b2dc0401d9af06000601b701d9ae04040000030508000a019a0108af04049d05000522010497020006019a01061e0107010009780107b30403df050005780103d90403000006000631010405040004050600060801040100093a01075a01970100051f010496040200000405030504050500030504050813000625018b0100050801038a04020000030500800405080004050711000701010616010305028f040189020100030501870403100005010100040553040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block16 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 238 0x3050200063301018d0200050801018c04020000030508000601d6017302018a6103c601c045273124080571020312000e01c70103056f0404000501a10106018e0175010005070174010006570104050a001701d701830c03b0018702a90101f81a147d0c010e1900050901010702000a5d01690201800289655c607b01a436111306010c050214000c5f0167010005070166040203000537010000000405080000000201d60d45097e01d848018801b21b130c000000010900810000010600810000002a0005240161010006130100800405080004050700000059020100100005040104050900000000000800
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block17 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block16 (.nil))
      13 255 0x60b01040502000c0287010e9104078b0500052101078804030400052b010721010bc90200053f010bc80405e70500051e0105e404040400097d01073b01059d0402d1020100030502ce04030e000c760102c30200064801c20402030009019101090101052e01af04704a06f86502e134019b082004810a0501000305019704030000041d00091701029f0200050801029e020008170106490101e9020300054801e8040200000305040504050700000001a9020b5f323367019c0b0d02a04818010c0501a702019002d25d35725401846c24310a0504003600050401040509000400060c01030501a3040106000501010057020000040556040200000c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block18 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 240 0x5019801b36018200189018401816102b92c020101010e13000601bb010a01d4010601c801810100050801018002000815010660017f01000507017e01000a2c01055301840100065001710100050f0170040203000638017501000507017404020005410108590101de7b029e0101946918060201010e00073e010405050300056a0100000106008104050a0000000c000a4b016902000004056804020000120497296e02af01be1b5f0c6903010c00001d0009040104050a00270a0689246d4702f36701d0030a12000509010108008104000501010519016502010004000908010405080004050700000000000c00
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block19 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block18 (.nil))
      10 129 0x40502000616010701000a1c01f7040103000d50010b3201029f04010400065301030504050805000a1a01f10100104f01093501bd046102020000030800050201052d01073101019f0203000514019e040200000305030500840b00081801018f04010000040504050800040507001000060b0103057b04010500050101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block20 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨59,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block17 (.cons fangCompactRawcomponent_11Block15 (.cons fangCompactRawcomponent_11Block12 (.cons fangCompactRawcomponent_11Block9 (.cons fangCompactRawcomponent_11Block2 (.cons fangCompactRawcomponent_11Block1 (.cons fangCompactRawcomponent_11Block19 (.nil))))))))
      20 190 0x801010644010305008004000a0197010be102000525010be00405f5050005480105f004040000030508000c018b0105f3020005080105f2020006530100800200090186010a018401950100065701940401d3020100030501ca04040d0006330104055d0300065001061901070100061f01b70100061f01b60100051f010602010b1b01019f0203000516019e04020000030503050405080c00091a01018f040100000405040508000405070f00090e0103057b04010500170101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block21 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 239 0x4050405040005100106710195020100000405070006330169022a3449028601c101bf018e1a06130a056702261d01de01bc3c2701be028d12610a050400000405040500802d00060f016102010000010500810405090000000f000601870101ad020005080101ac04020000030504050405070d000779010183021e01bb15018f02d018183a602601880830010e057f020300000405030504050700000026000848013aeef2e33cb2d2a10213dc03f8050300891cfcbca6968f40daaaab92850210a503ca0503008902f990f303f2bfd10202f6d41198050400890000000004053e000504018401000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block22 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 318 0x801bc0118c1042271019d01a10741193401bc210e0101ba570a0510050100030510b30403000004050000030506f32b0006330107018301e9020200051001e80402030005100105040200066e01cd04010000040504080005600102cf040100000600065a010305008004050707000b01db0101d1020000030501d00402000001a2fed136aa9b021c9b05dd1900085801040503a3898309f3afa10c8e91ab0375f109f613000c0198010305030504050600063201468fe4eb17aff6f907e5a7d30317c304a70503008903050ed8c89f04f2edb50201b4b20bf7250006200103050200065701040506abff95028ed5875a9cad0355b9089b1200063b0102b6b4c112eb92d916f8aa9f109cf4a305b4a6e109c1bea70646cb07bb0503008937e3b7d7018df7a8dd01aad3a3df030cd7c523e50503008939000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block23 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block21 (.nil))
      13 223 0x4050200051d01061b01065401ab020000030501aa040200000405030510000801bc0173021e019b244f404b0184214801d8302c03020e057116000801940104050a0002a47902b02416070b018d029f0102e74403020e18000509010108008100050009500169020196325d6701ba029b01f90d19010a056702190287029d317f041701a201d3010a0504000004056f670d5801a802d7244802e801b127019f15230101103f0005080104050a0300092701630201f10188712401f71b02a505080561020300000405040509000405071e0008010100590201000000000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block24 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨79,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 235 0x4050200061a010c01f401030501bd040100000305030504050e000801da017b0201000004050700053f0107610171026605287c701818610e0a01a701018b344816020112056d027a0185028e18011c029c01bf30180408080301011005040000040535000553012502f23c019c0190242416039b01bf396f3c08020102121700050901010902000a3e0169021103ad300d030392751b0e010a056702076603de6901ac01f1140d08050a0565020500250009040104050a00010500810009000929016302018951018530406d01c01f028c0a01020c056102030018000504010405070300080101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block25 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 293 0x40502000b1d01061b01eb020000030501ea040200000405030504050405071500066a018d0229560c4e0184303b02ac0c010a05018b0201c23b01018201cd02b6019201fb1c150a05018902052900051d010500003a01b510134b03ad03b101e43b018e01020c150007018a010400000006e25401831302d4018b019501d9343c670103af010e001b00053501060081000400095b017f02010000040501080081000075024201fa77018b1901eb019a12018c050a057102030000000001be7f019149038a2501d8018a01b93525130c00000002b1511201d86c360c616c02ae01b76c13530304105200093b0104050a0300072f016d0201c602018e48241e06490401902e061001d73c080201010114056b02030020000504010405070300080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block26 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block23 (.cons fangCompactRawcomponent_11Block22 (.cons fangCompactRawcomponent_11Block24 (.cons fangCompactRawcomponent_11Block25 (.nil)))))
      15 183 0x7010115450105b3020005450105b20200064501670204911c382101d16a018e1918010a0565020314000a66010646010305008004050707000c4c01950100055c0103940200065c015d020103000618010000030517e5040bf302010003050bf204031200072a0105060105000303000537010701000b0101053801c504010000050008130106f5020005230106f4020006230104050400040504050405090b0009140102830200000305028204020b00110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block27 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨67,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 175 0x40502000b1a0109180102c702000618010305040504000a01ab01030501a90400083c010405008001e749028e484f4101eb01bb02aa01910a00001700050401061e01051401095c010405019504050005590104050a0004000806010108008104000839010187023101c60f4101df183d1341028619018f01010e05018302030000040502bf6701a705be1e01b80101ab270501010c31000915017f02010004000504010405070300080101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block28 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block26 (.cons fangCompactRawcomponent_11Block27 (.nil)))
      16 216 0x40502000701ed010d10010501bc010d400120bd0410a10201000305109e04030000000075020901cb031701c57e0e01a71720000e01c501091c0109180107a702000a18010a7f0103050281040500051001090e01950201000004050700065b0101850234622b7301953101df28019c6c16030c0501830202aa01b72c1818325c019202870d0c010c057f020500000405040500800405070000006d02760188486818019d01d70102990401020c05020050000504010405090300091b016b0201a135781701955f08019a01020a050212000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block29 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 193 0x305040505edc783f3ef1cbaa0b5d1a502109f03ca0503008904051b000a0180010305030503050405080900070e0107019a010b1a010db1f1c30103b4b612c7050400890e00104a010b9e9dd78fe1f102a7e9b38ea9a5fb0206c802a305040089089a88bf0102b4d80fcd05040089000008fcdd9901028da40ec9050400893600060e01000100050a01040504050800000004050084000001090081000000007496bfa7010197880af50504008904050700040508000405072f00060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block30 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 158 0x4050a0001070081000071020000040570040200004702845c017702bd5c150f6b30010c0000003b3101b101cc5405018c0190018e011c5c18010e3b000678010770010701000b3f010835013201ec03ea3101f07d03ba1544050a0000000109008116000506018401000c2d0165020100040009040104050a004b06b91602f6014a22029a250201020c1400100101090801040508000405070000000a00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block31 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block30 (.nil))
      11 203 0x301000602010b1d01019702030005180196040200052a0103050305040508070007480103050189040100000800064c01040507030005300177020000030576040209000631011b5003a65d01f00c028304ce030d00054001010900810000010700810a000501010713017b04010300063e01053401052c01790401000001f76e160101bf02a201bb3330010a000000131101f93101d31c772f7b029b04010c270005060108000000040504050a0004050a0d00050101060f016d02000004056c04020900050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block32 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block29 (.nil))
      9 134 0x30100060201061001061801085e010750010875010305030576b08f0121c905920504008910000632010bdb8ec6f108a4c9ecfb0217df04aa050300890c86f5bab70482a793bd0214db04852200072d0107310104050305030504050809000521013a90f0d0d58913b0a5c5c783020bcf038305030089040508000405071c000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block33 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 236 0x401000d1e0103e50401fb020100030501f204030e000614010a018b0102db040104000d6701db01000d6701086501d5046b02081020042b11018012175701ff531b11010110056702030608102040443c01800f3301bd651c0e056502060000033200073d0101af020300052401ae04020000030504050900067a010187020010790103050185040100000800060201052801071a01018b0401040006270100800200083401000002000c3b017901000507017804020000040504050a0001070081000000007114000613010080040508000405070000006502010010000504010405090300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block34 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 270 0x405040501017f01b502894901a6183705f548050c00000002b801a75e424d24038e02891601840c010c2a000e01de01ac028d03b61402c201bf02951701010a0000000014000c4e010860019d01000660019c0100136001990401000058670182019201fb02dc6e03964823190d0c00001900087a010801000d7a018f01000d7a01076101018502030005140184010008760104050803000849018b0401000050068b555e018801e1710c01bb0803020c00000003ab0190243148018252474001029c018d05020e2d000506010901000510010a0001070081000000090005160104050183040106000b1901051d017b01000507017a040200000405040509000405080004050700000000001700
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block35 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block34 (.nil))
      11 164 0x63201086801069b02000501c001069a04031d5e6818029f0858225e02c0340c010e0501000305038d04041d00145801050801e101000d58010a1a01ed01000d58010b260102810401830201000305018004030000031100060201061a010a1801cb040100000305030503050405080e00050101051b01b3040100000405040508000405070e0005100101950200000305019404020b000701010004056b040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block36 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      8 255 0x3050303000502010701a701092a0101acaa8701b4fbad0201a3960be40503008912000832010701dc01077b01030503050d90c4f1c357e193b0c1020191bc0adb14000657010401000757010405040504000649010efd85e7b78af7f10bf2c6c6d0c0d5fb0aef86e6aea7f5a903029801a80503008908bf1bc998950266f209810503008900001186a99905d7b8b30259e108b53f00074001076301030561bbc9016bf7099d05040089000001adbbfd01eaa3ff01fec6d50351cd08830503008916a0f18b1adc85d902479807bf3200061b0108010005230102d182bba703e3bdb0cd0232ad06a60503008904050700040508000405071e00060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block37 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 83 0x305040504000305040505000c00071801070a010e30010a4001062201029895b302b9fb910201b78e1080050300891200082101030503050305040508090007100104050405080004050709000a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block38 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block37 (.cons fangCompactRawcomponent_11Block36 (.nil)))
      13 123 0x3050405050500071401107901054201edd9aba887089faad0edad0208b60380050300890890ea9d889102daf8df82db0207ad02e7050300892900071801073701063101030503050405080700072a011da3bce9b8af09e194a392e50205a3028c05030089040508000405071c00050701030502000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block39 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block38 (.nil))
      15 255 0x83d0105610181a10440d1050005380140d004030400050c01050405070400081a01bd0401000400050401040509030009010105019d019704028d0400052901028b040304000c01a301061d0101d885030005260101d884046c8506000525016c8204040400070101096c01318f0200054f01318e0418db0500052a0118c70404000000000800064101073d010b450107ff040489020100030503ff040300000305030503050405081900051d0104e3020005080104e204020000030500800405080004050700000014000a3301030502e70464403f038103ff40201702d039402010080402f1137c0201010116050100030501b304032900090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block40 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 210 0x40504050400073201084801ad0100061701ac01000e480101a90200063101a801000631010512010831019d04010300071d010004050804000876019101000645019001000845010405080300084901970401000003d601941d594002d00e02029e4948010c1600072b010a000109008106000731018f0202000518018e04020300061801050004050805000714010405018304010000040504050a00000f0005310101810247090187482424018e3b203701018f147b010110057f0203001c000908010405080004050700000000000c00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block41 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block40 (.nil))
      12 201 0xb0101080191010b01b60110e70408bf050005250108b304030400063201040502000869010bf502000529010bf4040681050005290105fa0200166b0105a7020005250105a60402db050005420102d3040404000b5e01064801d5020200052f01d404020300125b0102b1020000030502b004019d0201000305019804040000030519000b1a010a1801e7040100000305030503050405080e000a1801c9040100000405040508000405070e00070d01030501a3040106000701010073020000040572040200000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block42 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 129 0x40504050400061c01050004050405000c7701d1010006140104050405080500083a01cb040100000405008004050a0003a11301d61a11028f5f01de018001e848010c000022000b350107000405040500082901bb0401000001b7020800051c01b6040200040005080104050400040508070008010100040501a9040100000900
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block43 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block42 (.nil))
      13 179 0x30504050400094b0109180102af0401000003050305030b00093101051b01fd0100062f0107018f01064601c5020000030501c404020a00081401080100086201b30100066201061501000001a70400061b01a60100061b010405050004050807000531010199020300053001980402000004051201cb03a4531234023602ae3503915a0c070e00001c0005040104050a00000500071e01040501950401000700090801040508000405070700060101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block44 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block41 (.cons fangCompactRawcomponent_11Block35 (.cons fangCompactRawcomponent_11Block32 (.cons fangCompactRawcomponent_11Block31 (.cons fangCompactRawcomponent_11Block33 (.cons fangCompactRawcomponent_11Block39 (.nil)))))))
      19 147 0x801010f018f010b560107a90403df020100030503d40403000000006302254e0f10040c275a6f110a05610203000004260005390108520102d1020300051c01d00402000003060005020105310109470103050287040100000305030503050405081100061d01e10100061d01e0040200000405040508000405070e0007120101b3020000030501b204020b00150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block45 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 314 0x74f3060005018f0174f20401bf7f018017090c04514b072d0501b30402031005010003053ab904042000094801081601d3040103000e029a010512019504028d0201000305028a0403000003100006410107140102d704010000030504050a000601b701051701dd040103000d5b01d5020000030501d408000a5b010801b901054301e3040100000405070006040100800200094101bb020d01ca3c0182490729184901ef02910d02010e050217000c770101b50200067d01b40402000005000802010405080300066001a70201bd104f019060181802a101b31d1f2e02010e0501a3020300000405008004050800040507000000018d022a1a23019b3c493b7f41010a05018b02620401971371220e5f302f01010c0504004e00050401040509030008010100018902000004050188040200000e00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block46 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 154 0x40504050400061f01050004050405000760010299020006170198010006170104050200066801028f0200050801028e020006210100800405000000000405070b00054301000001f30400062c01f20100062c011d08018b1403ff0b6c240b05c53c4c08010e000000001600081f01eb0100061f01ea04020004000508010405040004050807000601010001d5020000040501d4040200000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block47 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block46 (.nil))
      13 237 0xa01ec010e01d60107bb020005410107ba0403df020100030503dd04040000030504051400074e01070101050801df040100000305030503050405080e00061b01ed0100061b01ec0100061b010c780102810200000305028004020b00081401080100086701e50401000004050700061501000001d10400061b01d00100061b0104050500040508070005320101bb0200061101ba0100061101000001b7020500052401b604020004000908010405080004050707000c01010004050199044f026c03ef115f02a10860256e048004010c0549023a3e03d7792f028101805f02150904810c0547020600003200
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block48 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 270 0x20006140150a504289b05000558012892040300000000030503050c000801ab010aa702000533010aa6046a01967f01901201bf01d9019e08010a050100030505931a000625010701de010629018d0200000305048c0402870201000305028604041400061f0107018001085301fb0100060801fa040203000c4e0104c70200065601c601000a1b0100800200064a0103d30200063301d2040203000662010948010a4601ef0401030006170106300103a5020005080103a40200061701061501000002e5020500051801e4040200053701071a01071e01040502a70401000004050080040509000405080004050717000a01010001dd020000040501dc047102010004056e040400001600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block49 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block48 (.cons fangCompactRawcomponent_11Block47 (.cons fangCompactRawcomponent_11Block45 (.cons fangCompactRawcomponent_11Block44 (.cons fangCompactRawcomponent_11Block43 (.nil))))))
      22 203 0x405000000000600050701f501000508010ff4040204000659010a550106e5020005080106e404020000040500800a0009018f010d260103b3040100000600070c010516010405090004050907000901010753010b570111bb0460400601c1356d01b2105102cf10010c050100030508dd04031c0005370105030504050806000525010787020000030507860403c90c0005240103c3040400000405040508000405070f00092701030503bb0401df020100030501dd04031000080e010405018104010600150101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block50 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 352 0x3053adacd0294849701cca6dd01b4b29f04198d04b9050300890000040557aca9c3ce913ad1bbf28ea313c5e9a684e14fb385e7a1cb0411e103df3b000616010188bc899b019bdfdb890205d88b17fc050312000c01bc01030503050305000901e80105b3f2a50e8989b7020398b811f9050310000901f6010b0190011ea9dfe72d99cacd0203dd8313b30504008912000671013c88c8ad8acced010af102f70c000610011a8d8ef50103bea012e10a000a4801019ac6d69dc6e6990107ec02be0504008907d8fab30f8cbe910202d1b410a81f0006470101f8f6befb011a9304c50504008933c5dc9aab016c89e168bd1900073a01000000000400050a01082e01040516d9a7d907c8b7f302028bcc0ec305040089000020a8dabea4bdb9010d85039a2200062a010405050300052c0102ef86bdbfcfa5c50104ce01f405040089028bacb395013cd0b34ea005040089040507000405072700060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block51 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 217 0x602010525010801000b019b01a30100062b01a201000a019b010a0004050a05000976010a01b401019f02000670019e040200001a019001b403d61f02ac3b03d524130005420103e8692c6b013101d22f01a203aa04030c0000001c029e018b02a44903ce7d0c5c050a23000d4101038a1c08019601dd3d267405c6010a0f00060c010700810004000848019501000648019404020005400100800200082d010621010a00010102b501d80c23028b5d13655c050c1200061201090081000000000405040a0006010100018902000004050188040200000e00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block52 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block51 (.nil))
      12 141 0x40502000542010830018f01000630010a006c2902c3019401f302de5101d501924404010c15000649010900810300060101054201870100061301040505000400083a017d0100063a01008004050a0002b907d50d640c5a530c6e0803020c15000501010611010185020000040501840402000c00051301040575040100060005040104050700000000000800
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block53 : (⟨[⟨3,3,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      17 210 0x20006019a01070100096e0107bf04213d0c02aa0a5d01c201a06c74180404010e050100030503df04031e00054c0105030500800405030502991003fd01ba70501b652010018c01fc08010e000000002100091f0105b7020005550105b604020400064001052c010000020009180104990401040005100105030504050506000739010305038d0400060e0104050200051501f70401000004050700071b01c50100061b01c4040200040005040104050703000601010002910200000305029004018902010003050188040400001800
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block54 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block50 (.nil))
      10 226 0x305040504050585e6c711b7b4ed0234ee06d213000b019d010827010b01aa011382e2f906abcbd3021fb5040c000572010801af0103050305030501a3c5d301e5b8c94cbdc301b9f4c10424d805b0050300891e00064f0104057eac9b018eb0890222a9059a05030089000018f098e78f0689d8cdbd02839dc4bf0cdce7cc950419fa04c32d0006150101d5ffa8c547aab8970208a8911cfd0f00063901040100073d0139d79163b7db021b9c04d1050300890305040503050405051800051e01098ec5fb14c8aba90204d4fa15da050300890405070004050719000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block55 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 233 0x30100096201028902000508010288040300054101040502000601e40101b70202ff019925380102c9161b080501b5020603933a301d01a30101d50e01900b020c050426000d6001b3020000030501b208000c6001090100062701bf0100064501be040203000759018001000a53010533010639019f022602c2396077780701e92f020a050211000c6101019d0200050801019c0402000006000602010405050300061601910100063601040502000701010532010185026b01953f01e701f927010c7f701e070c05020016000504010405070000007b0201000a0005040104050900000000000800
      (by decide) ⟨60, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block56 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨83,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 182 0x405040504000601a3010d019f01084401e10100064401e001000b650108018201d90100060182010203b53f4d702d7f04c401ce4905020c000000010900810405041a00082101c70100062101c6040203000a6a010401000b4e0101b30200061701b2010008170106330101bf020300051a01be04020300061a010a00010800810007000a1801af0100081801050100051c01000100051e010405019f0401000004050a000808010405090004050700000000000c00
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block57 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block54 (.cons fangCompactRawcomponent_11Block53 (.cons fangCompactRawcomponent_11Block52 (.cons fangCompactRawcomponent_11Block55 (.nil)))))
      16 242 0x4053ea104000521013ea0041f9505000521011f900404040006670106380108a5020005210108a404049d0201000305049204040e00064f010601aa0102fd020300051601fc040200040005040104050903000901930102eb04562840063a019d42211301cc1c050c050100030501b504031b00087e01790401000003050405030500800d00063c0105320100000200061b01d50100061b01d404020005130103050305040505000800051901bb0100061901ba01000619010405010800810000000001a9020d00051601a804020004000504010405070300070d010305019904000a0d0104056d04010500090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block58 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 346 0x305030501ccbcf6ada8aae14494a7b9e2e3cb0203fa02940503008902e29b938903c3ccf8830201a2aa0deb2c00080189010a01cd010701cb01071f0114fcb9a72c8db3ed026ca30aae0d000b0296010b019e01030533b0dfe74699f2cd4cbcf8ef037eba0b9913000769010633018bf1b3f4b78c8d02e0e5d297fab58f0202f101d8050300897ca6c3a503caacaf970276a60aea26000601ba0104010005450104b4f0ed949fc89901bca5cf86dfedb302028a01b7050300891284b2b351ead691419894db0359b809b505032c000612011f88b7b90121b0e83ca905040089000f00077801030502000a32016697f301d2c2d102599908b10504008969eeb5a8d2bdb902cbf5b7cbccbf930204ac01ed0503008903050405052d000538010291cacae8b6e5c503fe88ebbcc2b7970201c4018d05030089788f8b95068ea8e88702149ae62d9605030089040507000405073300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block59 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 120 0x305040300051a010405070300070a01104a010701000b3a0179e2b5c0e784bf28cbbcc0a2ac950203a902ce0503008901a5eba89737a3e2dd0201889c10dd2600062d010401000931010305030503050405050900071f0121dafaa90b9ea8e30270a30cc3050300890405070004050718000a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block60 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block59 (.cons fangCompactRawcomponent_11Block58 (.nil)))
      17 189 0x1201e3011cf102000003051cf0040ec502010003050eb80404000017000b01ac010b740109970432260f304001013f3d03016e0c050e050100030504cb0403000004051f000614010a7501083d0104051d8ee396c4db09daa187c1c9039e8b82c0c303078603910503008959f4a5931dfc8cb10202a18c148d05030089040504000000003600073001062a010305030504050500000900061a018afa8f0101d3f20f870504008904050700040507140005070103050200130101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block61 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 189 0x405020008450101d70200063001d604020300080191010c0702f903d45b7e018a01c56001d602010c12000c019601c50100061701c404020300066101050100064301b10100067f01b00100067f010080040502d502e71024019102b2395b01bb4206070c160007390101e3312404e201ae01b06a01d95e020c010c1200063c010800810300060101053501bf040100000405070007100109040104050a03001201010001a1030005080101a004020005000504010405070000000600
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block62 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block61 (.nil))
      14 111 0x4050200063a0170472f2201cd40101002960803824010080402010212000018000f3d010283020005080102820402000004050800053a01082401f9010006240108040104050a03000601010c1a01e1040100000405008004050405040e0008010100040501c70401000000000b00
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block63 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block62 (.nil))
      19 240 0x400050701990100053d0127980413d90500053d0113cc040404000601910103050080000500083f01050a97040105000901ac0107290105e7020005290105e60402f5020100030502f30404000003051200081d01040100075c0103a30200060801a2040200051301030503050405050700064d01c90100064d01c80100064d010405030501a8080f0503b42817120402100602010e150005160104053b68281947190203c401c14818010c11000b0101082c0102950200051901029404020005000504010405070300061301ef020000030501ee04020a0007010100019302000004050192040200000e00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block64 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 142 0x40504050400062d0105010005330107250109470102e1020300052201e0040203000822010405040504000b6b01082001cf0100082001061c01070100074f01091401a5040100000405008004050b00082f0102a10401000001d901e20148173802dc2c750b01010c0000180005040104050a000109008108000a0c0104010008010100040501fb040100000900
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block65 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],173,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block64 (.nil))
      13 172 0x40502000830010293020005080102920200081b0101080081040007018401f7010006018401f601000601840104050503000a3401d70100053e01050080040504055702ce1101d00e01a6310184029f0388220402010e1c000b0101070a01ed040100000500053201d504010000048f0a12021e01cc7801a723260a1300050d0104050a0001090081080005010105190101c1020005080101c0040200050005040104050700000000000800
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block66 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block65 (.nil))
      15 181 0x901010601a4010901a20118a9040c9702010003050c94040300000311000708010c5d01054d0107540105df020005360105de045a6424019c3e02c2744c6d1220140802020110050100030502ef04041f000513010503050405050600061f01ef0100061f01ee0100061f010405040503050080000900081b0183020000030503820402000b000504010405070300070d01030502bb040106000701010001ad020000040501ac0459020100040556040400001600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block67 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 222 0x6018a0108600107fb020005470107fa0413614202bf011f10018e4202c030080402020110050100030503fd04040000032300052b01070100062d0105038103000e4e0102e7020000030502e604020b00084b0108350103970200050801039604020400074801800405030005260100000200081401a50402000a4e010718010295040100000600060201040505000400091201f501000612010405000000000600052d01d7040100040005040104050700000001bf0201000b0005040104050903000801010001b9020000040501b8046102010004055c040400001600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block68 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],219,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 155 0x40502000846012c01a603806f039001e21f5f020c040a04010e1300071a01050002000c28010d1e01e5040103000a290105250100000003000c560104b5020300054b01b401000a1d0104050080040006330103c70200061501c6040200050d0100800405000003bd0800060d01bc0402000003870700051b0103860402040006090104050403000601010002e9020000040502e8040200000e00
      (by decide) ⟨109, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block69 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],219,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block68 (.nil))
      15 142 0x4050200054801073201039b020006320104050830019103ea0704b701a6080e050a001200064d010405050300070101093101dd040103000a1b01061a0102a3020300051601a204020300051601800405040500000700070e01cd0100060e01062601029f040100050009040104050a03000e0101051401040501f9040100070005040104050700000000000800
      (by decide) ⟨109, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block70 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block67 (.cons fangCompactRawcomponent_11Block66 (.cons fangCompactRawcomponent_11Block63 (.cons fangCompactRawcomponent_11Block60 (.cons fangCompactRawcomponent_11Block57 (.cons fangCompactRawcomponent_11Block56 (.nil)))))))
      19 165 0x4050000030537bf041be50d000522011bdf040300000000080007650109240109df0404f7050005240104ef040304000b5e01070101051201810402810201000305028004030d00063a01040100081d01061b01cf0100061b01ce0100061b0103050200051701051b0102930200050801029204030005130104050900040507070005100101d1020000030501d004020b00080e010405018704010600110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block71 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 194 0xa01c60125b7020005470125b60412df0500052e0112db040400050005019a01060801008004050405000b5f01057a01f304058104000501960104f904030400050701d3010005590111d2042e09019d0301d95b2001a001907e019a0402030e050100040508e90404200007100105180108fd02000818010500040509050009390105b104010400050d01050100052901c1010005080104c004020005000908010405090004050707000c010100040503810401c1020100040501c0040300001300
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_11Block72 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block71 (.cons fangCompactRawcomponent_11Block70 (.cons fangCompactRawcomponent_11Block69 (.nil))))
      22 209 0x40502000a0101050191010b01d70115b5020005080115b4040200000600070c01055201040509000405090700052b0106480132ff020005250132fe0419c7050005250119bf04040400074d0105040505040005260109cd020000030509cc0404e90c00053c0104e60404000004050405030503050080000000130009160105d304010005000504010405070300071701030503fd040281020100030501fe04031000082b0101db020000040501da041020402d520108350902383f3e0101011005010004056d040423000f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_11Block73 (hcut01 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_11Block72 (.cons fangCompactRawcomponent_11Block49 (.cons hcut01 (.cons fangCompactRawcomponent_11Block20 (.cons fangCompactRawcomponent_11Block28 (.nil))))))
      20 121 0x40502000848010c1d0107a9020000030507a80402000004050305040513000a5201030501ff04000a2001008002000730010c3801d301000618010742010a2001b904010000040500800900062c01070100070101080c01019904010400050101070401080004050405040509000405090d00100101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

theorem fangCompactRawcomponent_11_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangCompactRawcomponent_11Block73 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem FangNoSevenA13D6535.P8222774abb6a : FangNoSevenA13D6535.Na13d6535e1ee.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 61 3 (10 ^ 21)) → rawFangClosedBelow [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 43 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangCompactRawcomponent_11_closed hcut01)


namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block0 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 131 0x3050405080004070007700106270107e5c8d7e909aeeaf5a3020df203c0050300890305150007650105070200061601070e01063b01070100050d01030502000c1b0158eee563e6f7021cc30582050300890f00081c01062c0103050800030503050405050b00061c01090e0103050405040000840800090601840100110101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block1 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 114 0x3050405050500051001085a01085c0116d6f0eeba9523dc86f4b68702059b02860503008901e7a1a7c9f4c99902f58ee58eb6fcb302028f01a705030089040508003200082001061c0106240104050800040507070005080106140103050305010600810800050601840100050101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block2 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 185 0x40503050400061001087001063d0104053cb9b5869be93cdde0b3c5a365b4bdc9b9e10305c5028b19000570018feeb4d1019e9b949b0201e3900db10f00062d0104000000000500072d0103050200052f0105010006220107f2f9ef08e29aa5027fb40a83050300890405070004050718000508010a340104d6d5e2a1b4e6ab05aee385cfcce1b90202cf01b8050300890185a7e301c6eba1026bcb099b05030089002b000509010305030504000a06010084000000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block3 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block0 (.cons fangCompactRawcomponent_10Block1 (.nil)))
      11 109 0x610010501000552010305000004000714010508010b2c0109360106200101ba889901aca7b30201948a0af5050300891200081e010305030504050007300104050405070500070101061401040504000305008400000103008100000011000504010305080300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block4 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 197 0x405030504000b16018901000c230108000200060e01018b0200050d010501a70103057b040400075e010080040507000000710900062901000067023c3502b5053454015e311818010c0502000004050819000626010a24010617017b01000507017a0402000003050405050a00075101650201000003050305040501a75e01854b01e00206bd1905040a1a000901010630016702024c01e067580297592201f60304020c0565020300000405000000000405040004050800000000842a00050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block5 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨89,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 155 0x52001074201040502000a0183010536010d790108a4849b02e1ac8975e483032ca405f41000092f01095101050003050400081d0116aab68db3c13dadb48183eb0202e401bd11000c4801000003e6a38501a28bd703a38edd0301bff50ca71400082801050c010522010405020006180144aaca95018fc8ee97021ea604f105030089040508000000030503051c000506018401000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block6 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block3 (.cons fangCompactRawcomponent_10Block2 (.nil)))
      12 161 0x305040504000627010593f298d507dfe2c5c70211bc03db0503008903050000030504050405071e000508010a4901030504050705000a3b01d4e1fcc1dbe7b501ee89f289b991e70203ea01de050300890b86c1ebfd0b90b9b7ff02019d9f0b9128000630010401000734010305030501b8ecbd017cda09f505040089000000002bd1f9e32987a1c102589a08ab05030089040507000405072d00100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block7 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 164 0x3050200083901084901084b010984dc8ae8f30ecddfed95d10206bc02a1050300891500061401082601193e01050801061c01061e016cae9101bec2db027dde09fa0c00053b01091c01050a01070e010405080004050707000547010305030502febadf03b4a4f502abeaa70352b008870503170006290104056caeef014d8807e60a00061701010600810000000001a6e79d013d8f06f8050400891500090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block8 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 154 0x3050200061101710100050701700402000003050000000a000522016f04010000010801b7300711791001aa050135018a30181004020102141d0005080104050800000006000831010a5301030221029201897a0a03b4223332010c000000010700810000000001051d0007080106008103050a00019901f801d803010292029402ad09010a0000000405071e000607018401000d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block9 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 151 0x3050405050500052a010601880101b50200061301b40100061301051f019b0100061f019a040200000500080201052d01063d01ad0100063d01ac0402000005000a2601070e019d04010300063e01051901890401000003050700051701052b01018f0200050801018e0200061701040508000405070000007b0b000507017a040200050c01050101006f02000003056e040200000c00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block10 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 115 0x405040500057e01050002000a2b0102f10200062d01f00100062d01060101051b019301000a3701084f01028b0200050801028a040200000600051e01061a010c3401db0100061801030502000514010a1c01bf040100000305040508000405070e000a0101000305019d040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block11 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block7 (.nil))
      9 101 0x305040504000616010405030504000653010405070300050801082c01060c01070100091e01040501f2ae8f02adae850201b7e20c850503008900001600061501030578adcf010191df0adc05040089000000000305040508000405071c000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block12 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 186 0x3050200095b01b50100065b01b401000a4601070e01b70401000400051401053b019d040103000626010500030500007d0700100196017b01000507017a0100052801071501019b0200051401019a040204000a4a017901000507017804020000030503ac1803973561282501cc02029f474108010e00000000841f00063b010107008104000701010711017d010006110108220103056d040400050f0104050405070000005d0201000c000504010405090300060101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block13 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block11 (.cons fangCompactRawcomponent_10Block10 (.cons fangCompactRawcomponent_10Block9 (.cons fangCompactRawcomponent_10Block8 (.cons fangCompactRawcomponent_10Block12 (.nil))))))
      18 205 0x30502000c330102f10200061a01f00401bf020306000c170102e1020300051401e004020300082e010901000716010291040100000405040509000c000b1c01b704610202050006100103050405008406000851010305018704010000030507b101cf013001dd027914733004c0028810090e000000008400003001fa5d02c460300191018f01d10180272d6b181004030212000040000523010106008104000a2c017d01000507017c040200051201040508000405070700050e016d02000003056c040209000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block14 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 155 0x305040505007f02000003057e0402000004050405040507180009480167010006480104050400040504ec48029449019d01cd5401ea02010a001700065d01052701010081000003050a0001060b000a3a0108320103055f04010000030501831401e23002a101f601ed01bf01b10d0a00000004050a0003050000010800812a000814015902010000040509000405070c00070101008400000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block15 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 162 0x60201070186010a36019cbbe701afd6cd0268e2098b0c00083a0134a4e8c323fe9df1024a8d07d205030089040507000405071800075001030501e1f6a301e5dae10381afcb0356c608a105030089170006330168d8c30150fb07ff05040a00053601c0d3c49f018592e1b52cb0f5e7033d9b06f90503008903050405041b00071e01030573a9bb4d85a902409b078f050300890000010700811700070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block16 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 147 0x648010501000736010182d8bb01bdb2e90215b9048e050300890305000003050cd3cc898508ccdeadd7020c84038a26000760010508010001000b0e010405070300091e01030502c5ea9302c997b10201c1890cab050300891400063301030503057eb9d3010199900afe050400890000000045d8b88d179dbdaf026ca7099f05030089040507000405072d00080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block17 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 227 0x30503b25002a9181831018b1c3901a07818018f01860a0110000000001d000b01b101790100050f0178040200040005019c017701000507017604020005610103050a000403db1818611001822e01a60e0b4818010e16000c68010501010868016b026f242d221e5f0b0502c03808010c056702036e1040701c0d019e0286030a0565020500000305000000006f02000003056e04020000110355029f6017011801913836210108018778160101011400000001070081005700061401060081000005000812010a0003050a00010900810a0005010105040104050700000000000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block18 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 150 0x6400101f70200062701f6040200000500052d0105070200082f01c901000a2f0101ab0200067501aa01000675010828010401000c4201ad0100060e0107180195040100000305030503050405050e000a1c019b0100061c01040503050108008108000801010517018f0401000400050401040507000000018508000508010184040200000305080007010100030575040100000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block19 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 194 0x30513b1040005390113b00409e1020100030509d8040400001000064d010305040300072b01051d01d90100062d01061c0102cb020300051801ca01000c370107010009018c0102bd0401000003050800081d01040100085301fd0100061b01fc01000a1b010405050300063801d90100063801d804020005300103050305019101ef1c6f018e1e039801c1282017301810040510000000001e000b1f0101c1020300051a01c0040200040005040104050703000a010100030501ad040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block20 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 197 0x40502000d1201c9040103000f6801cd0100060e01075a01ad0100065a010a01a4010199021401a61a018b4b277b26273030010c05019702030000030500000187020121000e01920101850200062b0184040200000500052f01083101a90100094601073101018302030005180182040200000305030503050b0005180107160101870200081501040100093401030575040100000305040505000305008004050700000063022d01ae1602ce01014c740805020027000504010405090300060101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block21 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block16 (.cons fangCompactRawcomponent_10Block15 (.cons fangCompactRawcomponent_10Block19 (.cons fangCompactRawcomponent_10Block18 (.cons fangCompactRawcomponent_10Block17 (.nil))))))
      13 140 0x126f010517019304010300073d018400000000018707000508010186040204000636017d020100000500076901050e01750200000305740402000a000928010626010405020008460106120108140104000000000500072e010305030503050405080006230104f6828104daceeb02019cb80b8e050300890405070004050700000003051e000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block22 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 231 0x30502000b1d010601e201c50100064301c401000643010741010a1401ad0401000004050405070a000a018d0191040103000617010084020005019f01990202000514019804020000030507000501a3010862019501000562013064018802870e02dd6e1f124c01010f00051601018802ab3d18195401b0033e0182481602010e00000004050919000529010a0006e001911760493502ad6f261404010c12000d01010a300101810200082f010700534315380197018d02a10c01e32c04010c130005090101060081000500071701030577040100000305040509000405071000060101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block23 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block22 (.nil))
      14 269 0x4050000030513db0409fd0f00051f0109ed040304000a02920105fb020300051e01fa0402ff0400061e01fd0404000005000633010501000701f10105b90402dd0500054b0102dc0403000003050800091501bd0100066701bc040200000500063701053c01d7040100000406000627011153017f02010003057b04040000040c00052c0106720102b5020005080102b40200061301051f01f10100061f01f004020300062d01092901062701f70100062701f60100062701074401c90401000003050700051701052d0101d50200061901d401000619010405090004050700000001ab020d00051201aa04020000030507000a0e0101930401040007010100030569040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block24 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block14 (.nil))
      12 104 0x65401060d015f0201000004050405090a000749010e4701690202d240771c01a801a0207903bf090a0567026002b501ad02ac386704f0200f120a0565020500000305040505000105008100003500081401030503050405040008000704018401000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block25 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block13 (.cons fangCompactRawcomponent_10Block6 (.cons fangCompactRawcomponent_10Block5 (.cons fangCompactRawcomponent_10Block4 (.nil)))))
      16 147 0x4050403000616010a5d01e10100061401051201084901db040100000305070006330101bb020300053401ba04020300095e018f02775d01a701c10c019b019001525530150f0d0e050200000405081c00050101062201018b040104000e3c0104050405090006000e100100840200082401030504050500010500810000010900811000090101060701840100050101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block26 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 166 0x801ab010901000768016904010300052301050100060d01610201000000840405090a00075c0106170100000200066d0175010005070174040203000862010305010200810000670205853d01ec019f3902b7105f49190a05650203001e0006430107350101070081000001050081000b000a2f010519010c8ede850484f4d70220fe058d0503008904050400000003050405050004050720000607018401000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block27 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 355 0x56801ecbfa1afe18df303beddb8e897f6d10203be01d4140005018501bea6a7eb068594c5f902018efa0acf0f00090183010b2b010405050300051d0128c8fff5208aa5d702509907fa0d000b0297010701b9010305030501b8eabae501f091c0f75085eafd035dd408cc050300891b000601950105a0d7f4f98ef4d706b7c1cee6f2bcbd02029101a60503008902a7f9f99f62d3a8b50257cf08a827000a610110b0faaba3bdfbc10afc81dafeb991eb02746c0503008912e296894681f6830196edda8103429f07280007720101d285f8e7d5c4e14681fdcd9cc1cb0205910281050300892f9fd7f4f143eec0b2fb02159c9b2ea52800065c01040000000400053e010546ef8d64e9af0245be07b30c000629017f81cfdb2aab9ac90e8eb3c30334c506b8050300891194f4930fafc1b10210ea9e299d050300890000000003b4e7d7cf06f7f181c5020bf3dd22d605030089040507000405074600060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block28 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      8 180 0x6480105010009360176f18d27d0af02179b04a30503008903050000030505c2a1c5b309f984b791020d82039a24000701820105160106480104050305030504050709000a3b01d4f39bc99ecded01c597e9e4aba6cf02058c02800503008905ad8ef9f501e4afd3a70201d0f80ceb28000635010401000739010305030501bdad9f0197acb50201a5da0bb705030089000000001bbdeaeb3e9795b902759a09ce05030089040507000405073200080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block29 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 321 0x30503050305018f018f020386038e01d902fb290b020a00000001041c000638010b34018904010300052c01ae02670102e70e2201ab029d019201d62622010e0015000806010107008104000a49010187040100002f018f01a817492e01a930081001ab7503b1172f02100000003d01a1193e05aa0197028029173701090c3000090d01010600810400050101077e0177040100006e02810903b14701e4582501de01900c3803020e1900051c010565038f028201ab01840a01e702d8490a00120005018001094a017d01000507017c040203000c33016f01000507016e040200000305008003050a002701c7381301df29500301ca028a18010c1e0005080103050a030006010105340169023c097f02e11101ad110404010a056702027e276f094018322f6001bd0101010e0565020500270005040104050700000000000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block30 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 238 0x63f0102c9020005080102c80200082a010701f201ff0100061301fe0402000005000701b201cf0100067401ce0100067401040503050400071401ef040103000673010b01a201e1040100002c012f1901a50250180e01aa01a37c0102a00e0000000b5512019401e55301300503aa1c380c010e2d00071201085f010405040000000600053e01d30100061101d201000611010b2d01065a010305030504050507000a2b01b90100062b0106400101b10200062d01b0040200000405010800810b00060101051701a704010004000504010405070000000199080005080101980402000003050800050101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block31 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 256 0x6330128950414930500053301148a04030000000004090007350107970200050801079604020000030700076c01051201f30401fb0400062501f9040303000a4901070100063301d7020200051201d60401ef020100030501eb0404000003051100063a01030500800405000004050400000d000a1801d3010008180103050405050500072d0103050295040100000305030500800e00051d01f10100061d01f0040200040005040104050703000801010001d3020000030501d2046b02101020400580314f1004f001c31c20048101b64505fc0801120567020404081020112f058040407f048101e71804814501b304880801f60101160565020700004d00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block32 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block28 (.cons fangCompactRawcomponent_10Block27 (.nil)))
      11 142 0x2879dead302a3dcaef1020ff103c50503008903051500061001087001063c01040507cfad98da812197cac0dfab0b87ee95cab90307ae02b405030089018b86cea965bdb0e30202ade60fb72c00062e0104000000000500072e010305030503050405080006230104c8fed704cbcddd0201a9a60bc7050300890405070004050700000003051e000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block33 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 218 0x30502000801860101ff0200062a01fe01000a2a0106560102850200050801028404020400073501d30100064701d201000647010a01a10101b502306f0e115f0759780301f90c010c0501b30203000003050000019b020120000e01940101990203000512019804020000030507000b1601cd01000944010c2e01950100082e01070100061e019d040200050a0100000187020100000405040b000939010305018504010000030504050500030500800405070000006d026001b60a59611713350e01b002010c0502002c000504010405090300060101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block34 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 193 0x61e0111018301f504010300062f010569010a6b01d304010300073601061f01ab0100061f01aa010006320103050305040505000405040b00067401b50100061301b40402000004060005350101b10200066101b001000661010080040507000405040900065501070101053f019504010300063f01070003050a00300c01e34701d8092a019202cb0d19020601010110000000040509000000010600812800061c01018902000508010188040200000305040509000405070f00060101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block35 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block34 (.nil))
      14 248 0x6630104050200060192011bb902000533011bb8040ddf05000516010ddc0404000006000601860113950409cd0500051d0109ca04030400061d01050006b10400054b0106b004039905000528010398040400000600062c010401000626010f5701a7020100030501a404030000040d00055b0106760103c3020300051801c20100065d01092401bf0100083201052c019704010300073f01070101052901c90100060e01074601fd04010000030503050900051701052d01028f0200050801028e02000619010405090004050700000001cf020d00051201ce04020000030507000a0e0101ad0401040007010100030575040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block36 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block26 (.nil))
      15 160 0x51b01051f01040507030009440173040103000601820105000405040004050800055701f702ca048d300301c802870e431e0e000d36010e0101052201690402000553013701df1006bf1863019f01a2019b020a00000004050900000003050a0004050a000106008100000000290008300163010005070162040200000305040509000405070e00071401590201000003050700050401840100070101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block37 : (⟨[⟨3,3,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 214 0x764010831019f0401030008018101030501cf4202d301c003b802f7018e03b2280206010c16000b0101051d0185040103000501990109019f017b040100000305000003050181040100000405030503050405041a000735017101000507017004020000030600053b01782103c204a601c401eb760317010a0f0005080104050503000551010a0000000005000941016902000003056804020000040504050a0001010081150006230163021f3602ca3001bf780b01e517020a0561020300150005040104050703000801010003055d040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block38 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 189 0x30503050400053e01cb0100061701ca010006170108230101c50200062701c40100082701051901b504010300063701040100087701a50100061101a401000735010001af0300060d01ae0402000001a30700061701a2010006170104050503000642019501000611019401000611010080019f04000631019e0402000529010a0044042401b52d03431c2501b30514230d0e000000010900810000001d000519010189020000030501880402000c0005040104050700000000000800
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block39 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      19 248 0x646010602840104eb020005080104ea04020400080281010521018b0401031c204002500d01a0010c4b2901912e380801120501c50203000003052000082e01040100082e019b01000619019a01000611010c4401053c010305030504050507000a7c01c30100067c01605e202a470612795f0101a710040201021012000b490102ab020300055001aa04020000040571530c4f01018e27153024014801d8323e1f01840d121d0005190104051a01b8240299246701ba45643e122006010e1400120101071401029104010005000504010405070000000600051501eb04010000030507000501010001c3020000030501c2040200000e00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block40 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block39 (.cons fangCompactRawcomponent_10Block38 (.nil)))
      13 188 0x200050701c501000531010cc40406a90500054b0106a2040400000600056e01053101068b04010400063b01008000000000049d0800054301049c04020400096c010901010512019b0401d3020100030501cd0403000003051100081d0104010007440102a1020005080102a00200061b0103050305040505070005270101f3020300050e01f2040200052e01071601d504010004000504010405070300070d01030501bd04010600070101007f02000003057e040200000c00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block41 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block36 (.cons fangCompactRawcomponent_10Block35 (.cons fangCompactRawcomponent_10Block32 (.cons fangCompactRawcomponent_10Block31 (.cons fangCompactRawcomponent_10Block29 (.cons fangCompactRawcomponent_10Block30 (.cons fangCompactRawcomponent_10Block33 (.nil))))))))
      19 203 0x200063b0109010009510107970403cd0500061d01cb04030000050006750106bb020005560106ba0403a30500053401039d04040400081001054401ed04010000050006620104050903000b440102850401830201000305018204030e00082e016b0401000001870700064b018604020300082201008003050084000004050400000d000a1801ad01000618010305030504050507000a27019b0401000003050000018f020c000516018e04020004000504010405070300070d010305018304010600150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block42 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 79 0xa15016f02000003056e0402000004050d00052501073801650401000000840700051401051f01072301090d016502010000040507000e140103050405050004050800000000840e000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block43 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      9 223 0xc01ce0104050200050189010901be010701b2010d018101128d89bb0684ade909f0b4930345cb07b411000d01ca01095401050004050400081d0107fcecf3ba8113eeb6e89fab0204af01ed1100084e01061901030512e6c0d70faf9edd0264c208f30503008900000305000019000974010525010401000727010785d99d07edb7c7089081d5032fce069011000a2b01030503050305060008410101f290f6b901dab0d7bb48e5c7e90327aa05c905030089170006220175a9d1ef01959f9fc5028e82bdd7030788d81adb05030089040508000405081f00080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block44 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 280 0x4050303000c018401df01000a270107019f01e5010006019f01e4010006019f01074901bd040103000601910100800200075b01a70202043b20600c276725010183019c540b0101100501a302030000030500000191020124000a01ce01095e018d01000a1401080100084a01b904010300066e01067401018f020304340491151e01af3802870d03020c05021500083c01018b0203000516018a0100063a0103050107008106000615010305019104050005130100000405040500075a017f0201000400074b017d01000507017c040200000305040505000305008004050700000069021b0101ab275d3001f030240d0a056702023201a0551a3031018f0101ba05010c0504003a000504010405080300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block45 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 231 0x2000c4d010b87020005018f010b860405c5050005160105c30404040008160109b50404df050005160104da0200061601051201df0402b3040005200102af0403000006000922010b3201950201000305019004030a0011140199040103000b400105680102a10200066801000001e50400061b01e40100126c0101a30200061701a20100062c01093a01df0100061501de0100053a010825019f01000625019e040200051d01030508000400051501a70401000003050700061901018d0200051e01018c040200000405040509000405080f000801010071020000030570040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block46 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 256 0x2a0b90500066e01a0b80401909d0600063701909c040404000661010305099f0404d1070005200104cf040300000600092201081e01f90401bf020100030501bc04030d00117801eb040100000305070008760102f90200061101f80402000400051701029902030005500198010008650105000305000001c1024101ce0d633a41410d01af0301010c0501bf02031d000e760101bb0200062901ba0100062901052701076301028f02000d2501b70100062501b604020000030600051001051501c1040200052401062601019f0200000305019e04020000040504050405070000007f0201001b0005040104050803000a01010003057b040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block47 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 241 0x82001209904108f0500052001108c04030000040508000a019201051201e70401fb0400062101f3040303000d2101d10100062101d00401e9020100030501e804040d000c650103e7020300051601e601000627010754010740010a0197010291020300053b01900100065401000001db0400064301da04020300097f010a018301d10100061401030502000a3f0102c30200093f0107290101cd020300051001cc04020300061001070100061601db010008160104000405080500083001af040100000305040505000305008004050700000001890201001a0005040104050803000a01010003050185040100000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block48 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block42 (.cons fangCompactRawcomponent_10Block46 (.cons fangCompactRawcomponent_10Block45 (.cons fangCompactRawcomponent_10Block43 (.cons fangCompactRawcomponent_10Block44 (.nil))))))
      17 207 0x2000701e10106018001e90100061d01e80402b70400061d01b4040403000767010004bd0300062901bc0402a50400053a01029e04040000030700094c0103870200050801038604020400065d01050100086a0107440101e5047f02010003057204030000000065020113000c01010c15017902000003057804020000040504050f0008220103056d04010500062f010405070000005d0201000a0005040104050803000523015b02018009757779683d2b20210a055902030000030504050800000000841e000b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block49 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 244 0x30504050400061f016101000507016004020000030504050405070c000d01db0153025301b1372059083f017f01096115010e054f020300000190029b01970d01fc0901980801f703a028092b0005019401060100055b01050100065b015502411001d60101fb102101ff0101fa051709010e0553024501ce01fd0c08029c01bf3f1d050a054f020500002d000a5d013001f501e02a4e190286011802814e4701010e000000010800810000010600810021000532014f020103000c32014d020100007f01ab019e01c03f2202e84802b41b16030c000000010900811e0005110184000000040005040104050800000000000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block50 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 293 0x80e010a02c001054c01cf04021f154b01804f410e01a301b40a010c051300052101e704030300066201066c0106f90200051d0106f80403c1020100030503bc0404000000000405050007cd180005080107cc0200082a0104830200064801076c010a01a80102fb0200062701fa01000627010000020005190199040103000e01a401028b0200062c018a04020300096401e5010005080103e404020400075101073b010283020006130182040203000638010700020300066901029a0200061101000001df0400065801de040200000405040800073b01054401d50401000003050405050003050080040507000000019f0202e6183011245046018401010a05019d0203002b00050401040508030008010100019b0200000305019a044f020300001000
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block51 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block48 (.cons fangCompactRawcomponent_10Block47 (.nil)))
      13 162 0x30504050500040700071201056e018101000945010734017501000834010405070000006302347a02f40c535b01873e635b02010c05021900093e010767010305610401000003050900062b015902012a019201bb02d729028338043c04010c0553020300000305010500810020000504010405080000002821038e602010202102f001be01e80104030101100000000106008122000906018401000d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block52 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block25 (.cons fangCompactRawcomponent_10Block24 (.cons fangCompactRawcomponent_10Block23 (.cons fangCompactRawcomponent_10Block21 (.cons fangCompactRawcomponent_10Block20 (.cons fangCompactRawcomponent_10Block41 (.cons fangCompactRawcomponent_10Block40 (.cons fangCompactRawcomponent_10Block37 (.nil)))))))))
      17 334 0x5019401050a0200096101550201fe6a019f61443c01bf5b5507010601020e05530203000006e958485701ba05af1803ab046e21020c00000001b901a30402b92001e86201eb01ea0602010c4100050601060c010b08018401000501010a0e01050100076901061a01d90401ef020500053701ec010008370104010005370103bf0402040206101e024001a806d808182040088002d606aa02ef1006817d028316050100030501df04032b000810010000030502c70401000003050405050004050913000701880101cf020000030501ce04040d0f2037090580068001ff04814105d201ec010e05670208230006300101314e058001f50a048101fb04896675211205650215000711011010200808100d1304c0010102040810204005800404040410203f013f2004a108180f1109376f080404048101fb02010101340507000000006102013c00110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block53 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 240 0x3050405030504c20d05690207db241601aa6e5201b808010e19000701010801c901040000030005700101870403000501a50104050500750201c131018f01bb07b35d7201080571023101e7447c03ab3402bb7502b8190a050400280009019e016d01000507016c040200000305000003057104010000040560038d1e03b323019a013501ea0288070908010e2600075701000003050a0500054d0103bb6824019004ba018114019003e05804050c1300050f011021010834016502010000030503050109008100000106008100001500060c010a000105008100000009000504010405070300070101008400000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block54 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block53 (.nil))
      12 199 0x56501073201790100051301780402000004050700061f016f01000507016e04020300061f0105500105040104050903000524015d0201000000840700061c010405578a8f0198fe850223f805a905030089120006690103050405050007f4e0b1b10a8b88d0bb02149503fe1500062101070100054701028fbcbb03b9e081038b95ab0183dcb90417c604a705030089040567f18af2829701c9d3a78abdd5439be2ae94c701b7a8d2e8c6ed0410d403d0050300890107008142000708018401000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block55 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      7 345 0x305030549ad8f8fe1ecd902eac2c4f7e7a2f30203e601dd0503008901d999c10195cceb02019be10b8b2a000a5801053701aad58376d381027bc409ef0b00083e010be6928f16bed6b50257b008a60d000b028401070196010305030501938695af018385a9e52bd78df703668608fc050300891b0006720101929bb9c78ec3e530debded84ebf70202aa01ad0503008950e9cd7bb8cf025fbb08d62300067f0145979b01f3d189519b8303489707c60503008902be9c8dfab89ba301dcc0a2a486e3e10205cc028c0503008917bd8893d33bf8a5e7f102178fbb30a93c00066c01040100077001030553f6cd014bdb07dd05040089000001b88cdb01ede9c902399f06dc0504008917f1abb911cea9930212ab942b8405030089000000000490c3dbaaead59d06b7c3d0b681b1df027e700503008905d599d2ad07d881d58f020cfc97249805030089040507000405076900060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block56 : (⟨[⟨3,4,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      8 181 0x30504050400083901019dd8a734c88d0217b804bb0503008903051200073101f4e5bf990583d68ab3020e9803ac0e000701820105160106480104050305030504050709000a3b019da2f5e8bc90c701a8b4b8c4ec8eed0205c6028b0503008902d58ec8df04ce96ccf50201e3d30db328000635010401000739010305030501c2badd0199869f0201b4c60bf7050300890000000019998ec108b384eb027fda0a8405030089040507000405073200080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block57 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 137 0x305030503050405050900052801051c010c018301a50100082c010305010700810600076101086501a10100060e010757019704010000030500806601d80801d57901a27e45190130310c0000004d135f02b901b55045019c3e5606070c0000004201ef01a84c42039a150201010a00003f00090c010405040300080101000305018b040100000900
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block58 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 161 0x3050200057c018006e502cd2f0d01b201c030300194018c02f929241a30180c0802010101160000007002af3c200301bd4104039a028120010c33000a3501070081000400070a0104050400000500064601db0100062d01da0402030006180103050405050500050101051501bf04010000030503050900051901ad0100061901ac04020004000504010405070000000000019d0200000305019c040200001500
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block59 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      16 261 0x3050403000501ac01053401d10100060290010690028d33039a0802e711c0201a05c63c06850c1400073c010000000300083a01b50100063a01b40100063a010c02f33010081915211341019501c030180c0a0102120017000a019d01040504030007018501029b0200050801029a02000611010f3401030100051b010405050300061901ef0100061901ee040200000405030503050b00074001e1020200054901e0040200002324480190029f010c17057d1301f5135b18080203120000000188019d0180019101486f68018101930c010c3100070b01010800810400050101081401d104010004000504010405070000000000030501bb040100000305000000001600
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block60 : (⟨[⟨3,4,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block58 (.cons fangCompactRawcomponent_10Block57 (.cons fangCompactRawcomponent_10Block59 (.nil))))
      13 221 0x4050200057101a10401000004050408000565010601d20102ef0200061301ee0402030005018f010000000204000623010292020006018d010517019f0100067001082d0101930200066a019204020000030301d84b0297011d01e01902a1020402010e1800073a01040505000000542204680101915f1801a301963001bf28090e00000001070081000003050a00010600812a0005010109430103057f04010000030500800187020000030501860402000000007702276818310a0a1b01785f30280601010110057102030032000504010405070300080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block61 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block60 (.nil))
      13 206 0x7018c010701830109eb0200054d0109ea0404f70500061e01f5040403000732010505020007610108c10404a305000501920104a00403000003050800065501065101040504030007370104c1020005630104c00402a50202040810081801802b01950390652b306f0e2e04011205041e0006180103050405050500050101050801a104010000030503050080000000000f00051d01d104010004000504010405070000000600061b01029b0200000305029a0401950201000305018d040415000501010003056f040100000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block62 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 268 0x100030502b8df0401000000000f000601d6010701a9010d3a0105018b01030501be04040600061701071901ef0100061901ee01000a2a01066b0102fd0200061101fc04020300064a01029b0200066c019a0100066c010a01b00101e902180186210d52631501cf392f250d0c0501e50228018e622c3201016e51117f2e02010e0501e3020500000305000001bf33000d7e01085301bb01000a530102910200050801029004020400074001072a0101b70200061301b604020300062701070001c3020500051401c204020000040504000405090c00072f01019f04010000030504050500030500800405070000007d0201001a0005040104050903000a01010003057b040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block63 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 154 0x3050200072201061001dd040100000306000710010305029b04010600073601061f01d70100061f01d6010006480103050200064a010405040300062901e70100062901e604020000040600072901008004050700040504000a00052501062301b70100062301b60100082301070100050601050100061701051b0101a3020005080101a2040200000305040509000405070f00060101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block64 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block63 (.nil))
      14 200 0x1000801c10195830401ee9b0600052c0101ee8603000557010506010405040507050009590104a5020300052c01a40402950400062c019204040300061201040505030005100107dd0200063801092801870402870201000305028304030d00082f01008002000c2b01053101a30100083f0102ed020300052e01ec04020300051001050100051401093901039102000616010405090004050707000723010293040100000305080006110101dd020300050e01dc040203000701010003050189040100000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block65 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block54 (.nil))
      13 141 0x3050405050004070005160107000200091401850100083e0104050200082b0101810401000006000a19017901000507017804020000030507000513010919016f0100081901090004050700000700073301030563040100000305040501060081000000005b0257740297058b050206055902030000008404050a000084002d00060701840100050101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block66 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 319 0x305040504263d5704ef01b4018003fc302e01020c15000502b3010a0285010827015f04010000030501bf6f04e003912b01dd3007081400060280010b01da01030559040105000601eb01010902000601c50155025901c12a0195092701915f0101da455807020e05530203001a000504010405070300056e01520203be01904f204102ff0101c50188323012000517010299019103bd2102c3122a02a25e2a040101010e00000039018649265103a418226f029a0602ff2e01010110000000102059059a02e54c018201fb260d3d00053801907b265901c60294038d029f0190010a00001200054a0104000000000500074d01018301f701ee421d03028102a003ae020a00120008060101060081040006210153020100005c4976203502db720603c9029f48490c00000004050a1b000708010601010084000000000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block67 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      11 208 0x3050305030502e36702893101a00488012610010a15000c01010814018b010006140105230107019f01028104010400072a01e90100061901e8040203000634010400000300063201cd0100061101cc01000732010001dd0300062101dc04020300075a01c90401000003050405050a0005430101b5020300050e01b404020000030500800900053501c30401000045127401904503240501a05847012b01ee03041019000516010a0004050a00010800810a00050101051401030501a3040100070005040104050700000000000800
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block68 : (⟨[⟨3,5,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      17 202 0x405138f060005018101138e0401b7039102f703b07105e9058901ed404005f008040202068110050100030509c70404000003052a0008260105f30402fb020100030502f90403000003051200082801040002000a5c0106af0200060e01073c01d3040103000528010503050405050006350104930200051501049204020000040503050a00051101e9020200050c01e804020300091201d1010010260103970401000500050401040507030007120102c9040100000305080007010100030501fd040100000900
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block69 : (⟨[⟨3,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block66 (.nil))
      13 194 0x75a01083501c5040100040005060105000305040501020081000b00083e019f01000621019e0402000400090190010508019104010300050701990100061d019804020300063201030504050405000769010183020005080101820402000003050305010100810e000850017704010000040503050a0a00053b01710203826701d7018b1a0183386002ba3e03060c056d02181d02942101d201a701d83201850702010c056b0205002e000504010405070300080101000305690401000000000a00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block70 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block69 (.cons fangCompactRawcomponent_10Block68 (.cons fangCompactRawcomponent_10Block67 (.nil))))
      15 144 0x61f010656010305008004000616010c9304010400066e010c7e0106b1040399020100030503980403000003051200081a01040100070101050801b9040100000305030503050405050e00061701d70100061701d6040200050f0104050200061a01029f0200000305029e0402000c0005040104050703000a1001f50401030009010100030501950401000000000b00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block71 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      10 220 0x4050106008106000601b4015b0401000012515f01da2703fa0261080000000268114101d847171901d92f49028718010e2500056a01061801040004050a05000717010107008100050005040104050a03000b018e0153024d6e5208022420105101807f3705050e054f02030000401a2902890194029001fe10010e012700055001086c767b0901cd3103de19050b090c0f000520010405050300051601087601d302b14801900801862f4a16031000052001050401040507000000501d3301f701a147490191018a0102020c0018000b0401840100090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangCompactRawcomponent_10Block72 : (⟨[⟨3,3,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 237 0x4050200087e0101f70200062701f60402000005000601880104050200051501bd0402000601bf01063501ab0100063501aa0100065d0104052e241301fe1c04e704c164180c0c03e0302806031017000507010305000300082801a50100060d01a40402000001a10700061b01a004020300084f010400000300061b01970100061b019604020005130103050305040505070005370101890200054c010188040200000405301701cb74561704a82e021802b83028060201100000000405000004050a0001010081002c000713017f020100040005040104050703000601010077020000030576040200000c00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block73 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 165 0x30503054d6a03ae314010100201c101be029f3424070101101900050901010400810400094b01f10100061d01f00100084b01040502000a6f0102df0200062e01de0402000001ee0b0d01a5028818310402cc02c225190c170007510108320102b1020300054201b00402000003050080030504050a0003050a00184d69685b0201e63801c05f01010c2200080101090c0104050403000801010003050283040100000900
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block74 : (⟨[⟨3,4,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],177,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block73 (.nil))
      12 227 0x30502000a3a0104050400000006a90800051d0106a80403990201000305039404040e00085b01048f0203000550018e04020300050c0105008003000848010395040104000e01a00102c90200061101c80402000509010000029d0400057601029c04020400071401fd0100061e010405050000000600070a01dd040100000500054e01f50401000003050a000203047a1c02be53100d6102c2484402020110000000033201a0475937482401e501a13b13483c0a01010112003600070a010800810300061a0101c5020000030501c40402000c000504010405070300060101000100
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block75 : (⟨[⟨3,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block74 (.nil))
      19 242 0x901010701cb010b4301d704587801a542122f04311501b302010c051200053601eb040303000808010818011aa5040d9d05000518010d92040300000600085d0127870413c7050005180113c304030400067b01053901810403c10400051a0103c00403000003050405050b00052b0109890404cb050005780104c404030000040503050080000007d31000051d0107d20200084901030506f904010600062c0105bd020005170105bc040200050005040104050700000003f3080005080103f2040300050d0106110102d7020005110102d6040204000501010001b1020000030501b00459020100030558040400001600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block76 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block70 (.cons fangCompactRawcomponent_10Block65 (.cons fangCompactRawcomponent_10Block64 (.cons fangCompactRawcomponent_10Block62 (.cons fangCompactRawcomponent_10Block61 (.cons fangCompactRawcomponent_10Block56 (.cons fangCompactRawcomponent_10Block55 (.nil))))))))
      20 142 0x1a5ade6f901f2c7b3d30211a703d90503008903051500061001087001063c0104054ea8dbb8a3831a8dc992e18124eea4ab98ab03088202c2050300890183e0e7fb2bf5cda90202c8ea108d2c00062e0104000000000500072e010305030503050405080006230105f8b7c501fdbd970201b8bb0c88050300890405070004050700000003051e001d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block77 : (⟨[⟨3,3,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 174 0x305040504000a22016d040100000305040509000601a3015d010010530103055b040400054001028c020c7c1a081202fc05e8018808010c00000000840000010600811c000633015f01000507015e040203000643010105020006240157020103000b4b01053f0155040100000500081501050d0105008100005302010000000001090081000004050a00001700051b014f02010004000504010405070000050005040104050900000000000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block78 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block77 (.nil))
      14 342 0x84301063d010ad10405ab05000501820105a8020006028f010000030505b9060006018801000003ab020500051601aa040203001202aa0103890401c50201070810021e3f0101800c14114806010e60011001140501c10201010204081020402c4311017e01451a10060803140501bf02063a000507018f01000501ac01098e0404cb050005018e0104c704040000040508000b1e01f70100081e01070100071e01040002000a0186010201000901860105000305008006000601800101c50201d701c34b59011632093e2c02030c0501c10220019c246f2a01c101aa0e06020a0501bf020529000f5a01083101bd046102010003055e040300000d0008170101b7020300051401b604020300081401090100072501019f04010000030504050405070000007f0201001400050401040509000400060b0103057b04010500050101004b02182a3d1901a10186014108050200001200
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangCompactRawcomponent_10Block79 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block78 (.cons fangCompactRawcomponent_10Block76 (.cons fangCompactRawcomponent_10Block75 (.cons fangCompactRawcomponent_10Block72 (.cons fangCompactRawcomponent_10Block71 (.nil))))))
      18 189 0x305040504050a00210f04b2019c303002a001c9461101f02e02010e1c000632010536010c01a101030569040100000305019403a501f5617802e922019e1a5c18010c0000000084000003050a00010628000a3401630100055a016204020000038303d4196401c401ae02cf1a08010a00000001080081000004050a000105008126000837015d0251153501e001018f01c031019824030101b7090e05020019000504010405070300050e0159020000030558040209000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem fangCompactRawcomponent_10Block80 : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons fangCompactRawcomponent_10Block79 (.cons fangCompactRawcomponent_10Block52 (.cons fangCompactRawcomponent_10Block51 (.cons fangCompactRawcomponent_10Block50 (.cons fangCompactRawcomponent_10Block49 (.nil))))))
    17 99 0x70c010756010401000c1201950100081201080100074201018504010000030504050405070000006f0203dd124f03e2014802b55e04010a056d0201840d0d1f06e14618030805040031000504010405080300070c0103056b04010500110101000100
    (by decide) ⟨30, rfl⟩ (by decide +kernel)

theorem fangCompactRawcomponent_10_closed : (⟨[⟨3,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangCompactRawcomponent_10Block80

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem FangNoSevenA13D6535.Pc6c59e6507f3 : FangNoSevenA13D6535.Na13d6535e1ee.H2 := by
  change rawFangClosedBelow [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false), (41, 1, false)] 61 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangCompactRawcomponent_10_closed

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  exact (FangNoSevenA13D6535.Na13d6535e1ee.main FangNoSevenA13D6535.P8222774abb6a FangNoSevenA13D6535.Pc6c59e6507f3)
