import OMAStatements.S_mo_288986

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-90076.lean#L843-L3954
namespace OMA.P_mo_90076

namespace Part3

section LyndonBasis

def IsLyndon {n : ℕ} (w : List (Fin n)) : Prop :=
  w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v

private lemma list_lt_iff_lex {α : Type*} [LinearOrder α] {a b : List α} :
    a < b ↔ List.Lex (· < ·) a b := Iff.rfl

private lemma lex_append_left {α : Type*} [LinearOrder α] (u a b : List α) :
    u ++ a < u ++ b ↔ a < b := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, list_lt_iff_lex]
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (lt_irrefl x)
      | cons h' => exact ih.mp h'
    · intro h
      exact List.Lex.cons (ih.mpr h)

private lemma lex_append_right_of_same_length {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) :
    a₁ ++ b₁ < a₂ ++ b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.cons_append, list_lt_iff_lex]
      constructor
      · intro h
        cases h with
        | rel hlt => exact Or.inl (List.Lex.rel hlt)
        | cons h' =>
          rcases (ih hlen).mp h' with hlt | ⟨rfl, hb⟩
          · exact Or.inl (List.Lex.cons hlt)
          · exact Or.inr ⟨rfl, hb⟩
      · rintro (h | ⟨heq, hb⟩)
        · cases h with
          | rel hlt => exact List.Lex.rel hlt
          | cons h' => exact List.Lex.cons ((ih hlen).mpr (Or.inl h'))
        · cases heq
          exact List.Lex.cons ((ih hlen).mpr (Or.inr ⟨rfl, hb⟩))

private lemma lex_le_append_of_same_length {α : Type*} [LinearOrder α]
    {a₁ a₂ b₁ b₂ : List α} (hlen : a₁.length = a₂.length) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ ++ b₁ ≤ a₂ ++ b₂ := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rcases eq_or_lt_of_le hb with rfl | hblt
    · exact le_rfl
    · exact le_of_lt ((lex_append_left a₁ b₁ b₂).mpr hblt)
  · exact le_of_lt ((lex_append_right_of_same_length hlen).mpr (Or.inl hlt))

private lemma lex_append_of_lt_not_prefix {α : Type*} [LinearOrder α]
    {a b : List α} (hlt : a < b) (hnp : ¬ a <+: b) (c d : List α) :
    a ++ c < b ++ d := by
  induction a generalizing b with
  | nil => exact absurd List.nil_prefix hnp
  | cons x xs ih =>
    cases b with
    | nil => exact absurd hlt (by simp [list_lt_iff_lex])
    | cons y ys =>
      simp only [List.cons_append, list_lt_iff_lex] at hlt ⊢
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons h' =>
        apply List.Lex.cons
        apply ih h'
        intro hp
        exact hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

private lemma lex_prefix_le {α : Type*} [LinearOrder α] (a b : List α) :
    a ≤ a ++ b := by
  induction a with
  | nil =>
    cases b with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt List.Lex.nil
  | cons x xs ih =>
    rcases eq_or_lt_of_le ih with heq | hlt
    · rw [List.cons_append, ← heq]
    · exact le_of_lt (List.Lex.cons hlt)

private lemma lex_prefix_lt {α : Type*} [LinearOrder α] (a : List α) {b : List α} (hb : b ≠ []) :
    a < a ++ b := by
  rcases eq_or_lt_of_le (lex_prefix_le a b) with heq | hlt
  · exfalso
    have hlen := congr_arg List.length heq
    rw [List.length_append] at hlen
    have : b.length = 0 := by omega
    exact hb (List.length_eq_zero_iff.mp this)
  · exact hlt

private lemma isLyndon_singleton {n : ℕ} (a : Fin n) : IsLyndon [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u v hu hv hab => ?_⟩
  have hlen := congr_arg List.length hab
  simp only [List.length_singleton, List.length_append] at hlen
  have := List.length_pos_of_ne_nil hu
  have := List.length_pos_of_ne_nil hv
  omega

private lemma isLyndon_append {n : ℕ} {u v : List (Fin n)}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v) :
    IsLyndon (u ++ v) := by
  refine ⟨by simp [hu.1], fun a b ha hb hab => ?_⟩
  by_cases h1 : a.length < u.length
  · have hb_split : b = u.drop a.length ++ v := by
      have := congr_arg (List.drop a.length) hab
      rw [List.drop_left, List.drop_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have ha_eq : a = u.take a.length := by
      have := congr_arg (List.take a.length) hab
      rw [List.take_left, List.take_append_of_le_length (le_of_lt h1)] at this
      exact this.symm
    have hdrop_ne : u.drop a.length ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    have hlt_u : u < u.drop a.length := hu.2 (u.take a.length) (u.drop a.length)
      (by rwa [← ha_eq]) hdrop_ne (List.take_append_drop _ _).symm
    have hnp : ¬ u <+: u.drop a.length := by
      intro hp; have := hp.length_le; simp at this
      have := List.length_pos_of_ne_nil ha; omega
    rw [hb_split]
    exact lex_append_of_lt_not_prefix hlt_u hnp v v
  · by_cases h2 : a.length = u.length
    · have hb_eq : b = v := by
        have := congr_arg (List.drop a.length) hab
        rw [List.drop_left, h2, List.drop_left] at this
        exact this.symm
      rw [hb_eq]
      by_cases hpu : u <+: v
      · obtain ⟨t, ht⟩ := hpu
        have ht_ne : t ≠ [] := by
          intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
        have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
        calc u ++ v < u ++ t := (lex_append_left u v t).mpr hlt_t
          _ = v := ht
      · simpa using lex_append_of_lt_not_prefix huv hpu v []
    · have hlt_ua : u.length < a.length := by omega
      let c := a.drop u.length
      have hc_ne : c ≠ [] := by
        intro h; have := congr_arg List.length h; simp [c] at this; omega
      have hv_split : v = c ++ b := by
        have := congr_arg (List.drop u.length) hab
        rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt_ua)] at this
        exact this
      have hvb : v < b := hv.2 c b hc_ne hb hv_split
      have huv_lt_v : u ++ v < v := by
        by_cases hpu : u <+: v
        · obtain ⟨t, ht⟩ := hpu
          have ht_ne : t ≠ [] := by
            intro h; subst h; simp at ht; subst ht; exact lt_irrefl _ huv
          have hlt_t : v < t := hv.2 u t hu.1 ht_ne ht.symm
          calc u ++ v < u ++ t := (lex_append_left u v t).mpr hlt_t
            _ = v := ht
        · simpa using lex_append_of_lt_not_prefix huv hpu v []
      exact lt_trans huv_lt_v hvb

private noncomputable def stdSplitIdx {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : ℕ :=
  let S : Finset ℕ := Finset.Ico 1 w.length
  have hS : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  (Finset.exists_min_image S (fun i => w.drop i) hS).choose

private lemma stdSplitIdx_mem {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    1 ≤ stdSplitIdx w hlen ∧ stdSplitIdx w hlen < w.length := by
  have h := (Finset.exists_min_image (Finset.Ico 1 w.length) (fun i => w.drop i)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩).choose_spec.1
  exact Finset.mem_Ico.mp h

private lemma stdSplitIdx_min {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < w.length) :
    w.drop (stdSplitIdx w hlen) ≤ w.drop j :=
  (Finset.exists_min_image (Finset.Ico 1 w.length) (fun i => w.drop i)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩).choose_spec.2 j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)

private noncomputable def stdLeft {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : List (Fin n) :=
  w.take (stdSplitIdx w hlen)

private noncomputable def stdRight {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) : List (Fin n) :=
  w.drop (stdSplitIdx w hlen)

private lemma stdFactor_append {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    stdLeft w hlen ++ stdRight w hlen = w :=
  List.take_append_drop _ _

private lemma stdLeft_ne_nil {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    stdLeft w hlen ≠ [] := by
  have ⟨h1, h2⟩ := stdSplitIdx_mem w hlen
  intro h; have := congr_arg List.length h; simp [stdLeft, le_of_lt h2] at this; omega

private lemma stdRight_ne_nil {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    stdRight w hlen ≠ [] := by
  have ⟨_, h2⟩ := stdSplitIdx_mem w hlen
  intro h; have := congr_arg List.length h; simp [stdRight] at this; omega

private lemma stdLeft_length_lt {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    (stdLeft w hlen).length < w.length := by
  have ⟨_, h2⟩ := stdSplitIdx_mem w hlen
  simp [stdLeft, le_of_lt h2]; exact h2

private lemma stdRight_length_lt {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    (stdRight w hlen).length < w.length := by
  have ⟨h1, _⟩ := stdSplitIdx_mem w hlen
  simp [stdRight]; omega

private lemma stdRight_min_suffix {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length)
    {a b : List (Fin n)} (ha : a ≠ []) (hb : b ≠ []) (hab : w = a ++ b) :
    stdRight w hlen ≤ b := by
  have h1 : 1 ≤ a.length := List.length_pos_of_ne_nil ha
  have h2 : a.length < w.length := by
    rw [hab, List.length_append]; have := List.length_pos_of_ne_nil hb; omega
  have hdrop : w.drop a.length = b := by rw [hab, List.drop_left]
  rw [← hdrop]
  exact stdSplitIdx_min w hlen h1 h2

private lemma stdRight_isLyndon {n : ℕ} (w : List (Fin n)) (hlen : 2 ≤ w.length) :
    IsLyndon (stdRight w hlen) := by
  refine ⟨stdRight_ne_nil w hlen, fun a b ha hb hab => ?_⟩
  have hle : stdRight w hlen ≤ b := stdRight_min_suffix w hlen
    (a := stdLeft w hlen ++ a) (b := b)
    (by simp [stdLeft_ne_nil w hlen]) hb
    (by rw [List.append_assoc, ← hab, stdFactor_append w hlen])
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlen_eq := congr_arg List.length hab
  rw [← heq, List.length_append] at hlen_eq
  have := List.length_pos_of_ne_nil ha
  omega

private lemma stdLeft_lt_stdRight {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) (hlen : 2 ≤ w.length) :
    stdLeft w hlen < stdRight w hlen := by
  have h1 : stdLeft w hlen < w := by
    have hlt := lex_prefix_lt (stdLeft w hlen) (stdRight_ne_nil w hlen)
    rwa [stdFactor_append w hlen] at hlt
  have h2 : w < stdRight w hlen :=
    hw.2 (stdLeft w hlen) (stdRight w hlen) (stdLeft_ne_nil w hlen) (stdRight_ne_nil w hlen)
      (stdFactor_append w hlen).symm
  exact lt_trans h1 h2

private lemma stdLeft_isLyndon {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) (hlen : 2 ≤ w.length) :
    IsLyndon (stdLeft w hlen) := by
  refine ⟨stdLeft_ne_nil w hlen, fun r s hr hs hrs => ?_⟩
  set u := stdLeft w hlen
  set v := stdRight w hlen
  have huv : w = u ++ v := (stdFactor_append w hlen).symm
  by_contra hle
  push Not at hle
  have hlt_sv : w < s ++ v :=
    hw.2 r (s ++ v) hr (by simp [hs]) (by rw [huv, hrs, List.append_assoc])
  by_cases hps : s <+: u
  · obtain ⟨t, ht⟩ := hps
    have ht_ne : t ≠ [] := by
      intro h; subst h; simp at ht
      have hlen_u : u.length = r.length + s.length := by rw [hrs, List.length_append]
      have hlen_s : s.length = u.length := congr_arg List.length ht
      have := List.length_pos_of_ne_nil hr
      omega
    have hw_eq : w = s ++ (t ++ v) := by rw [huv, ← ht, List.append_assoc]
    have hlt_w_sv : s ++ (t ++ v) < s ++ v := by rwa [← hw_eq]
    have htv_lt_v : t ++ v < v := (lex_append_left s (t ++ v) v).mp hlt_w_sv
    have hv_le_tv : v ≤ t ++ v := stdRight_min_suffix w hlen hs (by simp [ht_ne]) hw_eq
    exact absurd (lt_of_lt_of_le htv_lt_v hv_le_tv) (lt_irrefl _)
  · rcases eq_or_lt_of_le hle with rfl | hlt_su
    · exact hps (List.prefix_refl _)
    · have hsv_lt_w : s ++ v < u ++ v := lex_append_of_lt_not_prefix hlt_su hps v v
      rw [← huv] at hsv_lt_w
      exact absurd (lt_trans hlt_sv hsv_lt_w) (lt_irrefl _)

private lemma stdFactor_eq_iff {n : ℕ} {u v : List (Fin n)}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : u < v) :
    let hlen : 2 ≤ (u ++ v).length := by
      rw [List.length_append]
      have := List.length_pos_of_ne_nil hu.1
      have := List.length_pos_of_ne_nil hv.1; omega
    (stdLeft (u ++ v) hlen = u ∧ stdRight (u ++ v) hlen = v) ↔
      (u.length = 1 ∨ ∃ h2 : 2 ≤ u.length, v ≤ stdRight u h2) := by
  intro hlen
  have hlen_u_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu.1
  have hlen_v_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv.1
  constructor
  · rintro ⟨_, hr⟩
    by_cases hu1 : u.length = 1
    · exact Or.inl hu1
    · right
      have h2 : 2 ≤ u.length := by omega
      refine ⟨h2, ?_⟩
      have hv_le : v ≤ stdRight u h2 ++ v := by
        have h := stdRight_min_suffix (u ++ v) hlen (a := stdLeft u h2) (b := stdRight u h2 ++ v)
          (stdLeft_ne_nil u h2) (by simp [stdRight_ne_nil u h2])
          (by rw [← List.append_assoc, stdFactor_append u h2])
        rwa [hr] at h
      by_contra hlt
      push Not at hlt
      by_cases hp : stdRight u h2 <+: v
      · obtain ⟨t, ht⟩ := hp
        have ht_ne : t ≠ [] := by
          intro h; subst h; simp at ht; rw [ht] at hlt; exact lt_irrefl _ hlt
        have hlt_vt : v < t := hv.2 (stdRight u h2) t (stdRight_ne_nil u h2) ht_ne ht.symm
        have h1 : stdRight u h2 ++ t ≤ stdRight u h2 ++ v := by rwa [ht]
        have h2' : t ≤ v := by
          by_contra hgt; push Not at hgt
          exact absurd ((lex_append_left (stdRight u h2) v t).mpr hgt) (not_lt_of_ge h1)
        exact absurd (lt_of_lt_of_le hlt_vt h2') (lt_irrefl _)
      · have h1 := lex_append_of_lt_not_prefix hlt hp v []
        simp only [List.append_nil] at h1
        exact absurd (lt_of_lt_of_le h1 hv_le) (lt_irrefl _)
  · intro hcond
    have hmin_v : ∀ a b : List (Fin n), a ≠ [] → b ≠ [] → u ++ v = a ++ b → v ≤ b := by
      intro a b ha hb hab
      by_cases h1 : a.length < u.length
      · have hb_eq : b = u.drop a.length ++ v := by
          have := congr_arg (List.drop a.length) hab
          rw [List.drop_left, List.drop_append_of_le_length (le_of_lt h1)] at this
          exact this.symm
        have ha_len : 1 ≤ a.length := List.length_pos_of_ne_nil ha
        have h2 : 2 ≤ u.length := by omega
        rcases hcond with hu1 | ⟨_, hv_le_u2⟩
        · omega
        · have hu2_le : stdRight u h2 ≤ u.drop a.length :=
            stdSplitIdx_min u h2 ha_len h1
          rw [hb_eq]
          exact le_trans hv_le_u2 (le_trans hu2_le (lex_prefix_le _ _))
      · by_cases h2 : a.length = u.length
        · have hb_eq : b = v := by
            have := congr_arg (List.drop a.length) hab
            rw [List.drop_left, h2, List.drop_left] at this
            exact this.symm
          rw [hb_eq]
        · have hlt_ua : u.length < a.length := by omega
          let c := a.drop u.length
          have hc_ne : c ≠ [] := by
            intro h; have := congr_arg List.length h; simp [c] at this; omega
          have hv_eq : v = c ++ b := by
            have := congr_arg (List.drop u.length) hab
            rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt_ua)] at this
            exact this
          exact le_of_lt (hv.2 c b hc_ne hb hv_eq)
    have hle1 : stdRight (u ++ v) hlen ≤ v :=
      stdRight_min_suffix (u ++ v) hlen hu.1 hv.1 rfl
    have hle2 : v ≤ stdRight (u ++ v) hlen :=
      hmin_v (stdLeft (u ++ v) hlen) (stdRight (u ++ v) hlen)
        (stdLeft_ne_nil _ _) (stdRight_ne_nil _ _) (stdFactor_append _ _).symm
    have hreq : stdRight (u ++ v) hlen = v := le_antisymm hle1 hle2
    have hleq : stdLeft (u ++ v) hlen = u := by
      have h := stdFactor_append (u ++ v) hlen
      rw [hreq] at h
      exact List.append_cancel_right h
    exact ⟨hleq, hreq⟩

abbrev WordAlg (n : ℕ) : Type := MonoidAlgebra ℤ (FreeMonoid (Fin n))

private noncomputable local instance (priority := 100) wordAlgLieRing (n : ℕ) : LieRing (WordAlg n) :=
  LieRing.ofAssociativeRing

noncomputable def evalWord (n : ℕ) : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ WordAlg n :=
  FreeLieAlgebra.lift ℤ (fun i : Fin n => (MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) : WordAlg n))

noncomputable def lyndonLie {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) :
    FreeLieAlgebra ℤ (Fin n) :=
  if h : 2 ≤ w.length then
    have : (stdLeft w h).length < w.length := stdLeft_length_lt w h
    have : (stdRight w h).length < w.length := stdRight_length_lt w h
    ⁅lyndonLie (stdLeft w h) (stdLeft_isLyndon w hw h),
     lyndonLie (stdRight w h) (stdRight_isLyndon w h)⁆
  else
    match w, hw.1 with
    | [a], _ => FreeLieAlgebra.of ℤ a
    | [], h0 => absurd rfl h0
    | _ :: _ :: _, _ => absurd (by simp : 2 ≤ (_ :: _ :: _).length) h
termination_by w.length

private lemma lyndonLie_singleton {n : ℕ} (a : Fin n) :
    lyndonLie [a] (isLyndon_singleton a) = FreeLieAlgebra.of ℤ a := by
  rw [lyndonLie]; simp

private lemma lyndonLie_split {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) (h : 2 ≤ w.length) :
    lyndonLie w hw =
      ⁅lyndonLie (stdLeft w h) (stdLeft_isLyndon w hw h),
       lyndonLie (stdRight w h) (stdRight_isLyndon w h)⁆ := by
  rw [lyndonLie, dif_pos h]

private lemma lyndonLie_proof_irrel {n : ℕ} {w₁ w₂ : List (Fin n)} (h : w₁ = w₂)
    (hw₁ : IsLyndon w₁) (hw₂ : IsLyndon w₂) :
    lyndonLie w₁ hw₁ = lyndonLie w₂ hw₂ := by
  subst h; rfl

noncomputable def lyndonWord {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) : WordAlg n :=
  evalWord n (lyndonLie w hw)

theorem lyndonWord_triangular {n : ℕ} (w : List (Fin n)) (hw : IsLyndon w) :
    (∀ v : List (Fin n), (lyndonWord w hw).coeff (FreeMonoid.toList.symm v) ≠ 0 →
      v.length = w.length ∧ w ≤ v) ∧
    (lyndonWord w hw).coeff (FreeMonoid.toList.symm w) = 1 := by
  classical
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind m ih =>
    by_cases h2 : 2 ≤ w.length
    · set u := stdLeft w h2
      set v := stdRight w h2
      have huL : IsLyndon u := stdLeft_isLyndon w hw h2
      have hvL : IsLyndon v := stdRight_isLyndon w h2
      have huv : u ++ v = w := stdFactor_append w h2
      have hu_lt : u.length < m := by rw [← hn]; exact stdLeft_length_lt w h2
      have hv_lt : v.length < m := by rw [← hn]; exact stdRight_length_lt w h2
      obtain ⟨hu_supp, hu_one⟩ := ih u.length hu_lt u huL rfl
      obtain ⟨hv_supp, hv_one⟩ := ih v.length hv_lt v hvL rfl
      have hB : lyndonWord w hw = lyndonWord u huL * lyndonWord v hvL -
          lyndonWord v hvL * lyndonWord u huL := by
        unfold lyndonWord
        rw [lyndonLie_split w hw h2, LieHom.map_lie]
        rfl
      have hmul_apply : ∀ (A B : WordAlg n) (z : List (Fin n)),
          (A * B).coeff (FreeMonoid.toList.symm z) =
            A.coeff.sum fun x a => B.coeff.sum fun y b =>
              if FreeMonoid.toList x ++ FreeMonoid.toList y = z then a * b else 0 := by
        intro A B z
        rw [MonoidAlgebra.mul_def]
        simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hiff : x * y = FreeMonoid.toList.symm z ↔
            FreeMonoid.toList x ++ FreeMonoid.toList y = z := by
          constructor
          · intro h; rw [← FreeMonoid.toList_mul, h]; simp
          · intro h; apply FreeMonoid.toList.injective; rw [FreeMonoid.toList_mul, h]; simp
        by_cases h1 : x * y = FreeMonoid.toList.symm z
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
      have hvu_gt : w < v ++ u := by
        have hlt_v : w < v := hw.2 u v huL.1 hvL.1 huv.symm
        have hnp : ¬ w <+: v := by
          intro hp; have := hp.length_le; rw [← huv, List.length_append] at this
          have := List.length_pos_of_ne_nil huL.1; omega
        simpa using lex_append_of_lt_not_prefix hlt_v hnp [] u
      have hBA_gt : ∀ z : List (Fin n),
          (lyndonWord v hvL * lyndonWord u huL).coeff (FreeMonoid.toList.symm z) ≠ 0 →
          z.length = w.length ∧ w < z := by
        intro z hz
        rw [hmul_apply] at hz
        by_contra hnot
        apply hz
        unfold Finsupp.sum
        apply Finset.sum_eq_zero
        intro y hy
        apply Finset.sum_eq_zero
        intro x hx
        dsimp only
        split_ifs with hxy
        · exfalso
          have hy' := hv_supp (FreeMonoid.toList y) (by simpa using Finsupp.mem_support_iff.mp hy)
          have hx' := hu_supp (FreeMonoid.toList x) (by simpa using Finsupp.mem_support_iff.mp hx)
          have hlen_z : z.length = w.length := by
            rw [← hxy, ← huv, List.length_append, List.length_append, hy'.1, hx'.1, add_comm]
          have hle_vu : v ++ u ≤ z := by
            rw [← hxy]
            exact lex_le_append_of_same_length hy'.1.symm hy'.2 hx'.2
          exact hnot ⟨hlen_z, lt_of_lt_of_le hvu_gt hle_vu⟩
        · rfl
      have hAB_ge : ∀ z : List (Fin n),
          (lyndonWord u huL * lyndonWord v hvL).coeff (FreeMonoid.toList.symm z) ≠ 0 →
          z.length = w.length ∧ w ≤ z := by
        intro z hz
        rw [hmul_apply] at hz
        by_contra hnot
        apply hz
        unfold Finsupp.sum
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        dsimp only
        split_ifs with hxy
        · exfalso
          have hx' := hu_supp (FreeMonoid.toList x) (by simpa using Finsupp.mem_support_iff.mp hx)
          have hy' := hv_supp (FreeMonoid.toList y) (by simpa using Finsupp.mem_support_iff.mp hy)
          have hlen_z : z.length = w.length := by
            rw [← hxy, ← huv, List.length_append, List.length_append, hx'.1, hy'.1]
          have hle_uv : w ≤ z := by
            rw [← huv, ← hxy]
            exact lex_le_append_of_same_length hx'.1.symm hx'.2 hy'.2
          exact hnot ⟨hlen_z, hle_uv⟩
        · rfl
      constructor
      · intro z hz
        rw [hB, MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hz
        by_cases h1 : (lyndonWord u huL * lyndonWord v hvL).coeff (FreeMonoid.toList.symm z) ≠ 0
        · rw [← hn]; exact hAB_ge z h1
        · push Not at h1
          rw [h1, zero_sub, neg_ne_zero] at hz
          have ⟨hl, hlt⟩ := hBA_gt z hz
          exact ⟨hl.trans hn, le_of_lt hlt⟩
      · rw [hB, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        have hBA_zero : (lyndonWord v hvL * lyndonWord u huL).coeff (FreeMonoid.toList.symm w) = 0 := by
          by_contra hne
          exact absurd (hBA_gt w hne).2 (lt_irrefl w)
        rw [hBA_zero, sub_zero, hmul_apply]
        rw [Finsupp.sum_eq_single (FreeMonoid.toList.symm u)]
        · rw [Finsupp.sum_eq_single (FreeMonoid.toList.symm v)]
          · rw [if_pos (by simp [huv]), hu_one, hv_one, mul_one]
          · intro y _ hy_ne
            split_ifs with hxy
            · exfalso
              have hxy' : u ++ FreeMonoid.toList y = u ++ v := by simpa [huv] using hxy
              have hy_eq : FreeMonoid.toList y = v := List.append_cancel_left hxy'
              exact hy_ne (FreeMonoid.toList.injective (by simpa using hy_eq))
            · rfl
          · intro _; simp
        · intro x hx hx_ne
          unfold Finsupp.sum
          apply Finset.sum_eq_zero
          intro y _
          dsimp only
          split_ifs with hxy
          · exfalso
            have hx' := hu_supp (FreeMonoid.toList x) (by simpa using hx)
            have hxy' : FreeMonoid.toList x ++ FreeMonoid.toList y = u ++ v := by rwa [huv]
            have hx_eq : FreeMonoid.toList x = u := by
              have := congr_arg (List.take u.length) hxy'
              rw [List.take_left' hx'.1, List.take_left] at this
              exact this
            exact hx_ne (FreeMonoid.toList.injective (by simpa using hx_eq))
          · rfl
        · intro _; simp
    · match w, hw.1 with
      | [a], _ =>
        have hB : lyndonWord [a] hw = MonoidAlgebra.single (FreeMonoid.of a) (1 : ℤ) := by
          unfold lyndonWord evalWord
          rw [lyndonLie_singleton]
          exact FreeLieAlgebra.lift_of_apply _ _
        rw [hB]
        constructor
        · intro v hv
          rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hv
          split_ifs at hv with heq
          · have hv_eq : v = [a] := by
              have := congr_arg FreeMonoid.toList heq
              simpa using this.symm
            subst hv_eq
            exact ⟨hn, le_rfl⟩
          · exact absurd rfl hv
        · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply,
            if_pos (show FreeMonoid.of a = FreeMonoid.toList.symm [a] by
              apply FreeMonoid.toList.injective; simp)]
      | [], h0 => exact absurd rfl h0
      | _ :: _ :: _, _ => exact absurd (by simp : 2 ≤ (_ :: _ :: _).length) h2

private lemma lyndon_jacobi_cmp1 {n : ℕ} {u₁ u₂ v z : List (Fin n)}
    (hu₁ : u₁ ≠ []) (hu₂ : IsLyndon u₂) (h12 : u₁ < u₂) :
    u₁ ++ u₂ ++ v < u₂ ++ z := by
  by_cases hp : u₁ <+: u₂
  · obtain ⟨t, ht⟩ := hp
    have ht_ne : t ≠ [] := by
      intro h; subst h; simp at ht; rw [ht] at h12; exact lt_irrefl _ h12
    have hlt_u2t : u₂ < t := hu₂.2 u₁ t hu₁ ht_ne ht.symm
    have hnp : ¬ u₂ <+: t := by
      intro hp2; have := hp2.length_le; rw [← ht, List.length_append] at this
      have := List.length_pos_of_ne_nil hu₁; omega
    calc u₁ ++ u₂ ++ v = u₁ ++ (u₂ ++ v) := List.append_assoc _ _ _
      _ < u₁ ++ (t ++ z) := (lex_append_left u₁ _ _).mpr (lex_append_of_lt_not_prefix hlt_u2t hnp v z)
      _ = u₂ ++ z := by rw [← List.append_assoc, ht]
  · rw [List.append_assoc]
    exact lex_append_of_lt_not_prefix h12 hp (u₂ ++ v) z

private lemma lyndon_jacobi_cmp2 {n : ℕ} {u₁ u₂ v z : List (Fin n)}
    (hu₂ : IsLyndon u₂) (hv : IsLyndon v) (h2v : u₂ < v)
    (hz_len : z.length = u₁.length + v.length) (hz : u₁ ++ v ≤ z) :
    u₁ ++ u₂ ++ v < z ++ u₂ := by
  have h2vL : IsLyndon (u₂ ++ v) := isLyndon_append hu₂ hv h2v
  have hlt_v : u₂ ++ v < v := h2vL.2 u₂ v hu₂.1 hv.1 rfl
  have hnp : ¬ (u₂ ++ v) <+: v := by
    intro hp; have := hp.length_le; rw [List.length_append] at this
    have := List.length_pos_of_ne_nil hu₂.1; omega
  have h2vu : u₂ ++ v < v ++ u₂ := by simpa using lex_append_of_lt_not_prefix hlt_v hnp [] u₂
  have h1 : u₁ ++ u₂ ++ v < u₁ ++ v ++ u₂ := by
    rw [List.append_assoc, List.append_assoc]
    exact (lex_append_left u₁ _ _).mpr h2vu
  have h2 : u₁ ++ v ++ u₂ ≤ z ++ u₂ :=
    lex_le_append_of_same_length (by rw [List.length_append, hz_len]) hz le_rfl
  exact lt_of_lt_of_le h1 h2

private def wordEquiv3 (n m : ℕ) : (Fin m → Fin n) ≃ {w : List (Fin n) // w.length = m} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv f := by ext i; simp
  right_inv w := by
    ext : 1; apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2; simp

private noncomputable instance wordFintype3 (n m : ℕ) : Fintype {w : List (Fin n) // w.length = m} :=
  Fintype.ofEquiv (Fin m → Fin n) (wordEquiv3 n m)

private noncomputable def higherWordCount {n : ℕ} (m : ℕ) (w : List (Fin n)) : ℕ :=
  letI := Classical.decPred (fun x : {x : List (Fin n) // x.length = m} => w < x.1)
  (Finset.univ.filter (fun x : {x : List (Fin n) // x.length = m} => w < x.1)).card

private lemma higherWordCount_lt {n : ℕ} {m : ℕ} {w₁ w₂ : List (Fin n)}
    (hw₂ : w₂.length = m) (hlt : w₁ < w₂) :
    higherWordCount m w₂ < higherWordCount m w₁ := by
  classical
  unfold higherWordCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hlt hx
  · have hmem := congr_arg (fun s => (⟨w₂, hw₂⟩ : {x : List (Fin n) // x.length = m}) ∈ s) heq
    simp [hlt] at hmem

private noncomputable def lyndonSpanGe (n m : ℕ) (bound : List (Fin n)) :
    Submodule ℤ (FreeLieAlgebra ℤ (Fin n)) :=
  Submodule.span ℤ {x | ∃ (w : List (Fin n)) (hw : IsLyndon w),
    w.length = m ∧ bound ≤ w ∧ x = lyndonLie w hw}

private lemma lyndonSpanGe_mono {n m : ℕ} {b₁ b₂ : List (Fin n)} (h : b₁ ≤ b₂) :
    lyndonSpanGe n m b₂ ≤ lyndonSpanGe n m b₁ := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, hl, hb, rfl⟩
  exact ⟨w, hw, hl, le_trans h hb, rfl⟩

theorem lyndon_bracket_mem_span {n : ℕ} (m : ℕ) :
    ∀ (u v : List (Fin n)) (hu : IsLyndon u) (hv : IsLyndon v),
      u.length + v.length = m → u < v →
      ⁅lyndonLie u hu, lyndonLie v hv⁆ ∈ lyndonSpanGe n m (u ++ v) := by
  induction m using Nat.strongRecOn with
  | ind m ihm =>
    -- Middle induction on higherWordCount m (u ++ v)
    suffices hmid : ∀ (c : ℕ) (u v : List (Fin n)) (hu : IsLyndon u) (hv : IsLyndon v),
        u.length + v.length = m → u < v → higherWordCount m (u ++ v) = c →
        ⁅lyndonLie u hu, lyndonLie v hv⁆ ∈ lyndonSpanGe n m (u ++ v) by
      intro u v hu hv hlen huv
      exact hmid (higherWordCount m (u ++ v)) u v hu hv hlen huv rfl
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
      -- Inner induction on u.length
      suffices hinner : ∀ (lu : ℕ) (u v : List (Fin n)) (hu : IsLyndon u) (hv : IsLyndon v),
          u.length + v.length = m → u < v → higherWordCount m (u ++ v) = c → u.length = lu →
          ⁅lyndonLie u hu, lyndonLie v hv⁆ ∈ lyndonSpanGe n m (u ++ v) by
        intro u v hu hv hlen huv hc
        exact hinner u.length u v hu hv hlen huv hc rfl
      intro lu
      induction lu using Nat.strongRecOn with
      | ind lu ihu =>
        intro u v hu hv hlen huv hc hlu
        have hlen_uv : (u ++ v).length = m := by rw [List.length_append, hlen]
        have huvL : IsLyndon (u ++ v) := isLyndon_append hu hv huv
        have h2uv : 2 ≤ (u ++ v).length := by
          rw [List.length_append]
          have := List.length_pos_of_ne_nil hu.1
          have := List.length_pos_of_ne_nil hv.1; omega
        -- Check whether (u, v) is the standard factorization of u ++ v
        by_cases hstd : u.length = 1 ∨ ∃ h2 : 2 ≤ u.length, v ≤ stdRight u h2
        · have ⟨hL, hR⟩ := (stdFactor_eq_iff hu hv huv).mpr hstd
          have heq : ⁅lyndonLie u hu, lyndonLie v hv⁆ = lyndonLie (u ++ v) huvL := by
            rw [lyndonLie_split (u ++ v) huvL h2uv]
            congr 1
            · exact lyndonLie_proof_irrel hL.symm _ _
            · exact lyndonLie_proof_irrel hR.symm _ _
          rw [heq]
          exact Submodule.subset_span ⟨u ++ v, huvL, hlen_uv, le_rfl, rfl⟩
        · push Not at hstd
          have h2u : 2 ≤ u.length := by
            have := List.length_pos_of_ne_nil hu.1; omega
          have hu2_lt_v : stdRight u h2u < v := hstd.2 h2u
          set u₁ := stdLeft u h2u
          set u₂ := stdRight u h2u
          have hu₁L : IsLyndon u₁ := stdLeft_isLyndon u hu h2u
          have hu₂L : IsLyndon u₂ := stdRight_isLyndon u h2u
          have hu_eq : u₁ ++ u₂ = u := stdFactor_append u h2u
          have hu1_lt_u2 : u₁ < u₂ := stdLeft_lt_stdRight u hu h2u
          have hu1_lt_v : u₁ < v := lt_trans hu1_lt_u2 hu2_lt_v
          have hbu : lyndonLie u hu = ⁅lyndonLie u₁ hu₁L, lyndonLie u₂ hu₂L⁆ :=
            lyndonLie_split u hu h2u
          -- Jacobi: ⁅⁅u₁, u₂⁆, v⁆ = ⁅u₁, ⁅u₂, v⁆⁆ - ⁅u₂, ⁅u₁, v⁆⁆
          have hjac : ⁅lyndonLie u hu, lyndonLie v hv⁆ =
              ⁅lyndonLie u₁ hu₁L, ⁅lyndonLie u₂ hu₂L, lyndonLie v hv⁆⁆ -
              ⁅lyndonLie u₂ hu₂L, ⁅lyndonLie u₁ hu₁L, lyndonLie v hv⁆⁆ := by
            rw [hbu]
            have := leibniz_lie (lyndonLie u₁ hu₁L) (lyndonLie u₂ hu₂L) (lyndonLie v hv)
            exact eq_sub_of_add_eq this.symm
          rw [hjac]
          refine Submodule.sub_mem _ ?_ ?_
          · -- First term: ⁅b(u₁), ⁅b(u₂), b(v)⁆⁆
            have hm2v : u₂.length + v.length < m := by
              have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
              have := List.length_pos_of_ne_nil hu₁L.1; omega
            have hmem2v : ⁅lyndonLie u₂ hu₂L, lyndonLie v hv⁆ ∈
                lyndonSpanGe n (u₂.length + v.length) (u₂ ++ v) :=
              ihm (u₂.length + v.length) hm2v u₂ v hu₂L hv rfl hu2_lt_v
            -- Linear map y ↦ ⁅b(u₁), y⁆ maps each generator b(w) into lyndonSpanGe n m (u ++ v)
            let ad1 : FreeLieAlgebra ℤ (Fin n) →ₗ[ℤ] FreeLieAlgebra ℤ (Fin n) :=
              LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) (lyndonLie u₁ hu₁L)
            change ad1 ⁅lyndonLie u₂ hu₂L, lyndonLie v hv⁆ ∈ lyndonSpanGe n m (u ++ v)
            have hmap : Submodule.map ad1 (lyndonSpanGe n (u₂.length + v.length) (u₂ ++ v)) ≤
                lyndonSpanGe n m (u ++ v) := by
              rw [lyndonSpanGe, Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨w, hw, hw_len, hw_ge, rfl⟩, rfl⟩
              change ⁅lyndonLie u₁ hu₁L, lyndonLie w hw⁆ ∈ lyndonSpanGe n m (u ++ v)
              have hu1_lt_w : u₁ < w := lt_of_lt_of_le (lt_trans hu1_lt_u2 (lex_prefix_lt u₂ hv.1)) hw_ge
              have hlen1w : u₁.length + w.length = m := by
                have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
                omega
              have hle_uw : u ++ v ≤ u₁ ++ w := by
                rw [← hu_eq, List.append_assoc]
                rcases eq_or_lt_of_le hw_ge with heq | hlt
                · rw [heq]
                · exact le_of_lt ((lex_append_left u₁ _ _).mpr hlt)
              rcases eq_or_lt_of_le hle_uw with heq | hlt
              · have hu1_lt_lu : u₁.length < lu := by rw [← hlu]; exact stdLeft_length_lt u h2u
                have hc' : higherWordCount m (u₁ ++ w) = c := by rw [← heq, hc]
                have hres := ihu u₁.length hu1_lt_lu u₁ w hu₁L hw hlen1w hu1_lt_w hc' rfl
                rwa [← heq] at hres
              · have hc_lt : higherWordCount m (u₁ ++ w) < c := by
                  rw [← hc]
                  exact higherWordCount_lt (by rw [List.length_append, hlen1w]) hlt
                exact lyndonSpanGe_mono (le_of_lt hlt)
                  (ihc (higherWordCount m (u₁ ++ w)) hc_lt u₁ w hu₁L hw hlen1w hu1_lt_w rfl)
            exact hmap (Submodule.mem_map_of_mem hmem2v)
          · -- Second term: ⁅b(u₂), ⁅b(u₁), b(v)⁆⁆
            have hm1v : u₁.length + v.length < m := by
              have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
              have := List.length_pos_of_ne_nil hu₂L.1; omega
            have hmem1v : ⁅lyndonLie u₁ hu₁L, lyndonLie v hv⁆ ∈
                lyndonSpanGe n (u₁.length + v.length) (u₁ ++ v) :=
              ihm (u₁.length + v.length) hm1v u₁ v hu₁L hv rfl hu1_lt_v
            let ad2 : FreeLieAlgebra ℤ (Fin n) →ₗ[ℤ] FreeLieAlgebra ℤ (Fin n) :=
              LieAlgebra.ad ℤ (FreeLieAlgebra ℤ (Fin n)) (lyndonLie u₂ hu₂L)
            change ad2 ⁅lyndonLie u₁ hu₁L, lyndonLie v hv⁆ ∈ lyndonSpanGe n m (u ++ v)
            have hmap : Submodule.map ad2 (lyndonSpanGe n (u₁.length + v.length) (u₁ ++ v)) ≤
                lyndonSpanGe n m (u ++ v) := by
              rw [lyndonSpanGe, Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨z, hz, hz_len, hz_ge, rfl⟩, rfl⟩
              change ⁅lyndonLie u₂ hu₂L, lyndonLie z hz⁆ ∈ lyndonSpanGe n m (u ++ v)
              have hlen2z : u₂.length + z.length = m := by
                have hlen_u : u₁.length + u₂.length = u.length := by rw [← List.length_append, hu_eq]
                omega
              rcases lt_trichotomy u₂ z with h2z | rfl | hz2
              · have hlt_uv : u ++ v < u₂ ++ z := by
                  rw [← hu_eq]; exact lyndon_jacobi_cmp1 hu₁L.1 hu₂L hu1_lt_u2
                have hc_lt : higherWordCount m (u₂ ++ z) < c := by
                  rw [← hc]
                  exact higherWordCount_lt (by rw [List.length_append, hlen2z]) hlt_uv
                exact lyndonSpanGe_mono (le_of_lt hlt_uv)
                  (ihc (higherWordCount m (u₂ ++ z)) hc_lt u₂ z hu₂L hz hlen2z h2z rfl)
              · rw [lie_self]; exact Submodule.zero_mem _
              · rw [← lie_skew]
                apply Submodule.neg_mem
                have hlt_uv : u ++ v < z ++ u₂ := by
                  rw [← hu_eq]; exact lyndon_jacobi_cmp2 hu₂L hv hu2_lt_v hz_len hz_ge
                have hlenz2 : z.length + u₂.length = m := by omega
                have hc_lt : higherWordCount m (z ++ u₂) < c := by
                  rw [← hc]
                  exact higherWordCount_lt (by rw [List.length_append, hlenz2]) hlt_uv
                exact lyndonSpanGe_mono (le_of_lt hlt_uv)
                  (ihc (higherWordCount m (z ++ u₂)) hc_lt z u₂ hz hu₂L hlenz2 hz2 rfl)
            exact hmap (Submodule.mem_map_of_mem hmem1v)

theorem lyndonLie_span_top (n : ℕ) :
    Submodule.span ℤ {x : FreeLieAlgebra ℤ (Fin n) | ∃ (w : List (Fin n)) (hw : IsLyndon w),
      x = lyndonLie w hw} = ⊤ := by
  let S : Submodule ℤ (FreeLieAlgebra ℤ (Fin n)) :=
    Submodule.span ℤ {x | ∃ (w : List (Fin n)) (hw : IsLyndon w), x = lyndonLie w hw}
  -- Show S is a LieSubalgebra (closed under bracket)!
  have hlie_mem : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨v, hv, rfl⟩
        rcases lt_trichotomy u v with huv | rfl | hvu
        · have h := lyndon_bracket_mem_span (u.length + v.length) u v hu hv rfl huv
          have hle : lyndonSpanGe n (u.length + v.length) (u ++ v) ≤ S := by
            apply Submodule.span_mono
            rintro _ ⟨w, hw, _, _, rfl⟩; exact ⟨w, hw, rfl⟩
          exact hle h
        · rw [lie_self]; exact Submodule.zero_mem S
        · rw [← lie_skew]; apply Submodule.neg_mem
          have h := lyndon_bracket_mem_span (v.length + u.length) v u hv hu rfl hvu
          have hle : lyndonSpanGe n (v.length + u.length) (v ++ u) ≤ S := by
            apply Submodule.span_mono
            rintro _ ⟨w, hw, _, _, rfl⟩; exact ⟨w, hw, rfl⟩
          exact hle h
      · rw [lie_zero]; exact Submodule.zero_mem S
      · intro a b _ _ ha hb; rw [lie_add]; exact Submodule.add_mem S ha hb
      · intro r a _ ha; rw [lie_smul]; exact Submodule.smul_mem S r ha
    · intro y _; rw [zero_lie]; exact Submodule.zero_mem S
    · intro a b _ _ ha hb y hy; rw [add_lie]; exact Submodule.add_mem S (ha y hy) (hb y hy)
    · intro r a _ ha y hy; rw [smul_lie]; exact Submodule.smul_mem S r (ha y hy)
  let L : LieSubalgebra ℤ (FreeLieAlgebra ℤ (Fin n)) :=
    { S with lie_mem' := fun hx hy => hlie_mem _ hx _ hy }
  have htop : L = ⊤ := by
    let f : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ L :=
      FreeLieAlgebra.lift ℤ fun a =>
        ⟨FreeLieAlgebra.of ℤ a, by
          change FreeLieAlgebra.of ℤ a ∈ S
          rw [← lyndonLie_singleton a]
          exact Submodule.subset_span ⟨[a], isLyndon_singleton a, rfl⟩⟩
    have hcomp : L.incl.comp f = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro a
      change L.incl (f (FreeLieAlgebra.of ℤ a)) = FreeLieAlgebra.of ℤ a
      have hfa : f (FreeLieAlgebra.of ℤ a) = ⟨FreeLieAlgebra.of ℤ a, by
          change FreeLieAlgebra.of ℤ a ∈ S
          rw [← lyndonLie_singleton a]
          exact Submodule.subset_span ⟨[a], isLyndon_singleton a, rfl⟩⟩ :=
        FreeLieAlgebra.lift_of_apply _ _
      rw [hfa]; rfl
    rw [eq_top_iff]
    intro x _
    have hx : (L.incl.comp f) x = x := by rw [hcomp]; rfl
    rw [← hx]
    exact (f x).2
  exact congr_arg LieSubalgebra.toSubmodule htop

theorem lyndonWord_linearIndependent (n : ℕ) :
    LinearIndependent ℤ (fun w : {w : List (Fin n) // IsLyndon w} => lyndonWord w.1 w.2) := by
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  let T : Finset {w : List (Fin n) // IsLyndon w} := s.filter (fun w => g w ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨w, hws, hgw⟩ := hne
    exact ⟨w, Finset.mem_filter.mpr ⟨hws, hgw⟩⟩
  obtain ⟨w₀, hw₀T, hw₀_min⟩ := Finset.exists_min_image T (fun w => w.1) hT
  have hw₀s : w₀ ∈ s := (Finset.mem_filter.mp hw₀T).1
  have hgw₀ : g w₀ ≠ 0 := (Finset.mem_filter.mp hw₀T).2
  -- Evaluate hsum at w₀!
  have heval := congr_arg (fun f : WordAlg n => f.coeff (FreeMonoid.toList.symm w₀.1)) hsum
  simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at heval
  rw [Finset.sum_eq_single w₀] at heval
  · rw [(lyndonWord_triangular w₀.1 w₀.2).2, mul_one] at heval
    exact hgw₀ heval
  · intro w hws hw_ne
    by_cases hgw : g w = 0
    · rw [hgw, zero_mul]
    · have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hws, hgw⟩
      have hle : w₀.1 ≤ w.1 := hw₀_min w hwT
      have hlt : w₀.1 < w.1 := lt_of_le_of_ne hle (fun h => hw_ne (Subtype.ext h.symm))
      have h0 : (lyndonWord w.1 w.2).coeff (FreeMonoid.toList.symm w₀.1) = 0 := by
        by_contra hnz
        have hge := ((lyndonWord_triangular w.1 w.2).1 w₀.1 hnz).2
        exact absurd (lt_of_lt_of_le hlt hge) (lt_irrefl _)
      rw [h0, mul_zero]
  · intro hnot; exact absurd hw₀s hnot

theorem evalWord_injective (n : ℕ) : Function.Injective (evalWord n) := by
  let b : {w : List (Fin n) // IsLyndon w} → FreeLieAlgebra ℤ (Fin n) :=
    fun w => lyndonLie w.1 w.2
  have hspan : Submodule.span ℤ (Set.range b) = ⊤ := by
    convert lyndonLie_span_top n using 1
    congr 1; ext x
    exact ⟨fun ⟨⟨a, h⟩, hx⟩ => ⟨a, h, hx.symm⟩, fun ⟨w, hw, hx⟩ => ⟨⟨w, hw⟩, hx.symm⟩⟩
  have hli : LinearIndependent ℤ (fun w => evalWord n (b w)) := lyndonWord_linearIndependent n
  change Function.Injective (evalWord n).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx_span : x ∈ Submodule.span ℤ (Set.range b) := by rw [hspan]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_span
  obtain ⟨c, rfl⟩ := hx_span
  have hsum0 : Finsupp.linearCombination ℤ (fun w => evalWord n (b w)) c = 0 := by
    rw [Finsupp.linearCombination_apply]
    have hmap : (evalWord n).toLinearMap (Finsupp.linearCombination ℤ b c) = 0 := hx
    rw [Finsupp.linearCombination_apply, map_finsuppSum] at hmap
    simpa [LinearMap.map_smul] using hmap
  have hc0 : c = 0 := linearIndependent_iff.mp hli c hsum0
  rw [hc0]; simp

end LyndonBasis

end Part3

namespace Part4

open scoped commutatorElement

structure TruncAlg (n d : ℕ) : Type where
  val : {w : List (Fin n) // w.length ≤ d} → ℤ

namespace TruncAlg

instance (n d : ℕ) : CoeFun (TruncAlg n d) (fun _ => {w : List (Fin n) // w.length ≤ d} → ℤ) :=
  ⟨TruncAlg.val⟩

lemma ext {n d : ℕ} {a b : TruncAlg n d} (h : ∀ w, a w = b w) : a = b := by
  cases a; cases b; congr; funext w; exact h w

instance (n d : ℕ) : Add (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w + b w⟩⟩
instance (n d : ℕ) : Zero (TruncAlg n d) := ⟨⟨fun _ => 0⟩⟩
instance (n d : ℕ) : Neg (TruncAlg n d) := ⟨fun a => ⟨fun w => -a w⟩⟩
instance (n d : ℕ) : Sub (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w - b w⟩⟩

instance (n d : ℕ) : AddCommGroup (TruncAlg n d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _

def mul {n d : ℕ} (a b : TruncAlg n d) : TruncAlg n d :=
  ⟨fun w => ∑ j : Fin (w.1.length + 1),
    a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
    b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩⟩

def one (n d : ℕ) : TruncAlg n d :=
  ⟨fun w => if w.1 = [] then 1 else 0⟩

instance (n d : ℕ) : One (TruncAlg n d) := ⟨one n d⟩
instance (n d : ℕ) : Mul (TruncAlg n d) := ⟨mul⟩

@[simp] lemma zero_apply {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (0 : TruncAlg n d) w = 0 := rfl

@[simp] lemma add_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a + b) w = a w + b w := rfl

@[simp] lemma sub_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a - b) w = a w - b w := rfl

@[simp] lemma neg_apply {n d : ℕ} (a : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (-a) w = -a w := rfl

lemma one_apply {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (1 : TruncAlg n d) w = if w.1 = [] then 1 else 0 := rfl

lemma mul_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a * b) w = ∑ j : Fin (w.1.length + 1),
      a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ := rfl

private lemma take_drop_sub {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    (l.drop i).take (j - i) = (l.take j).drop i := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < j - i
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
  · have h1 : ((l.drop i).take (j - i))[k]? = none :=
      List.getElem?_eq_none (le_trans (List.length_take_le _ _) (le_of_not_gt hk))
    have h2 : ((l.take j).drop i)[k]? = none := by
      rw [List.getElem?_drop]
      exact List.getElem?_eq_none (le_trans (List.length_take_le _ _) (by omega))
    rw [h1, h2]

private lemma mul_assoc_aux {n d : ℕ} (a b c : TruncAlg n d) :
    a * b * c = a * (b * c) := by
  apply ext; intro w
  rw [mul_apply, mul_apply]
  let L := w.1.length
  let F : Fin (L + 1) → Fin (L + 1) → ℤ := fun i j =>
    if i.1 ≤ j.1 then
      a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨(w.1.take j.1).drop i.1, le_trans (by simp) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩
    else 0
  have hL : ∑ j : Fin (L + 1), (a * b) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ = ∑ j : Fin (L + 1), ∑ i : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply, Finset.sum_mul]
    have hlen_j : (w.1.take j.1).length = j.1 := List.length_take_of_le (by omega)
    rw [← Finset.sum_filter (p := fun i : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by have hi := i.2; dsimp only at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := i.2; dsimp only at hi; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by dsimp only; omega⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      have hi : i.1 ≤ j.1 := by have h := i.2; dsimp only at h; omega
      congr 2; congr 1
      apply Subtype.ext; simp [List.take_take, Nat.min_eq_left hi]
  have hR : ∑ i : Fin (L + 1), a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      (b * c) ⟨w.1.drop i.1, le_trans (by simp) w.2⟩ = ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply, Finset.mul_sum]
    have hlen_i : (w.1.drop i.1).length = L - i.1 := by simp [L]
    rw [← Finset.sum_filter (p := fun j : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun k _ => ⟨i.1 + k.1, by have hk := k.2; dsimp only at hk; omega⟩) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h
      have := Fin.mk.inj h; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - i.1, by dsimp only; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      rw [← mul_assoc]
      congr 1
      · congr 1; congr 1; apply Subtype.ext
        have := take_drop_sub w.1 (i := i.1) (j := i.1 + k.1) (by omega)
        simpa [Nat.add_sub_cancel_left] using this
      · congr 1; apply Subtype.ext; simp [List.drop_drop]
  rw [hL, hR, Finset.sum_comm]

instance (n d : ℕ) : Ring (TruncAlg n d) where
  mul_assoc := mul_assoc_aux
  one_mul a := by
    apply ext; intro w
    rw [mul_apply, Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · simp [one_apply]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      have hne : w.1.take j.1 ≠ [] := by
        intro h; have := congr_arg List.length h
        have hlt := Nat.le_of_lt_succ j.2
        rw [List.length_take_of_le hlt, List.length_nil] at this; omega
      simp [one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    apply ext; intro w
    rw [mul_apply, Finset.sum_eq_single (⟨w.1.length, Nat.lt_succ_self _⟩ : Fin (w.1.length + 1))]
    · simp [one_apply]
    · intro j _ hj
      have hj_ne : j.1 ≠ w.1.length := fun h => hj (Fin.ext h)
      have hj_lt : j.1 < w.1.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hj_ne
      have hne : w.1.drop j.1 ≠ [] := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp [one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib a b c := by
    apply ext; intro w; simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply ext; intro w; simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul a := by apply ext; intro w; simp [mul_apply]
  mul_zero a := by apply ext; intro w; simp [mul_apply]

def InIdealPow {n d : ℕ} (m : ℕ) (a : TruncAlg n d) : Prop :=
  ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length < m → a w = 0

lemma inIdealPow_zero {n d : ℕ} (a : TruncAlg n d) : InIdealPow 0 a :=
  fun _ h => absurd h (Nat.not_lt_zero _)

lemma inIdealPow_mono {n d : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {a : TruncAlg n d}
    (ha : InIdealPow m₂ a) : InIdealPow m₁ a :=
  fun w hw => ha w (lt_of_lt_of_le hw h)

lemma inIdealPow_add {n d m : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow m a) (hb : InIdealPow m b) : InIdealPow m (a + b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma inIdealPow_sub {n d m : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow m a) (hb : InIdealPow m b) : InIdealPow m (a - b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma inIdealPow_neg {n d m : ℕ} {a : TruncAlg n d}
    (ha : InIdealPow m a) : InIdealPow m (-a) :=
  fun w hw => by simp [ha w hw]

lemma inIdealPow_mul {n d p q : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow p a) (hb : InIdealPow q b) : InIdealPow (p + q) (a * b) := by
  intro w hw
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.1 < p
  · rw [ha ⟨w.1.take j.1, _⟩ (by rw [List.length_take_of_le (Nat.le_of_lt_succ j.2)]; exact hj), zero_mul]
  · rw [hb ⟨w.1.drop j.1, _⟩ (by simp; omega), mul_zero]

lemma inIdealPow_pow {n d m : ℕ} {a : TruncAlg n d} (ha : InIdealPow m a) (r : ℕ) :
    InIdealPow (r * m) (a ^ r) := by
  induction r with
  | zero => simpa using inIdealPow_zero (1 : TruncAlg n d)
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact inIdealPow_mul ih ha

lemma inIdealPow_succ_eq_zero {n d : ℕ} {a : TruncAlg n d} (ha : InIdealPow (d + 1) a) : a = 0 := by
  apply ext; intro w
  exact ha w (Nat.lt_succ_of_le w.2)

def unitOfAug {n d : ℕ} (a : TruncAlg n d) (ha : InIdealPow 1 a) : (TruncAlg n d)ˣ where
  val := 1 + a
  inv := ∑ j ∈ Finset.range (d + 1), (-a) ^ j
  val_inv := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply inIdealPow_succ_eq_zero
      simpa using inIdealPow_pow (inIdealPow_neg ha) (d + 1)
    have hgeom : ∀ k : ℕ, (1 - (-a)) * ∑ j ∈ Finset.range k, (-a) ^ j = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h
  inv_val := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply inIdealPow_succ_eq_zero
      simpa using inIdealPow_pow (inIdealPow_neg ha) (d + 1)
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, (-a) ^ j) * (1 - (-a)) = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h

def gen {n d : ℕ} (i : Fin n) : TruncAlg n d :=
  ⟨fun w => if w.1 = [i] then 1 else 0⟩

lemma gen_inIdealPow {n d : ℕ} (i : Fin n) : InIdealPow 1 (gen (d := d) i) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  change (if w.1 = [i] then (1 : ℤ) else 0) = 0
  simp [hnil]

def magnus (n d : ℕ) : FreeGroup (Fin n) →* (TruncAlg n d)ˣ :=
  FreeGroup.lift fun i => unitOfAug (gen i) (gen_inIdealPow i)

def restrict {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : TruncAlg n d₂ →+* TruncAlg n d₁ where
  toFun a := ⟨fun w => a ⟨w.1, le_trans w.2 h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma magnus_restrict {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (g : FreeGroup (Fin n))
    (w : {w : List (Fin n) // w.length ≤ d₁}) :
    ((magnus n d₁ g : TruncAlg n d₁) w) = (magnus n d₂ g : TruncAlg n d₂) ⟨w.1, le_trans w.2 h⟩ := by
  have hhom : (Units.map (restrict h).toMonoidHom).comp (magnus n d₂) = magnus n d₁ := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    apply ext; intro w'
    simp [magnus, unitOfAug, restrict, gen, one_apply]; rfl
  have h1 := congr_arg (fun f => ((f g : (TruncAlg n d₁)ˣ) : TruncAlg n d₁) w) hhom
  exact h1.symm

lemma unit_inv_aug {n d : ℕ} (u : (TruncAlg n d)ˣ)
    (hu : InIdealPow 1 ((u : TruncAlg n d) - 1)) :
    InIdealPow 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  have h1 := congr_arg (fun a : TruncAlg n d => a w) (Units.mul_inv u)
  rw [mul_apply] at h1
  have hsum : ∑ j : Fin (w.1.length + 1),
      (u : TruncAlg n d) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ =
      (u : TruncAlg n d) w * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) w := by
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · congr 1
      congr 1; apply Subtype.ext; simp [hnil]
    · intro j _ hj; exfalso; apply hj; apply Fin.ext
      have := j.2; simp [hnil] at this; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, one_apply, if_pos hnil] at h1
  have hu1 : (u : TruncAlg n d) w = 1 := by
    have := hu w hw; simp [one_apply, hnil] at this; linarith
  rw [hu1, one_mul] at h1
  simp [one_apply, hnil, h1]

lemma magnus_aug (n d : ℕ) (g : FreeGroup (Fin n)) :
    InIdealPow 1 ((magnus n d g : TruncAlg n d) - 1) := by
  let S : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | InIdealPow 1 ((magnus n d x : TruncAlg n d) - 1)}
      one_mem' := by simp [InIdealPow]
      mul_mem' := fun {a b} ha hb => by
        change InIdealPow 1 ((magnus n d (a * b) : TruncAlg n d) - 1)
        have h : (magnus n d (a * b) : TruncAlg n d) - 1 =
            ((magnus n d a : TruncAlg n d) - 1) + ((magnus n d b : TruncAlg n d) - 1) +
            ((magnus n d a : TruncAlg n d) - 1) * ((magnus n d b : TruncAlg n d) - 1) := by
          rw [map_mul, Units.val_mul]; noncomm_ring
        rw [h]
        exact inIdealPow_add (inIdealPow_add ha hb) (inIdealPow_mono (by omega) (inIdealPow_mul ha hb))
      inv_mem' := fun {a} ha => by
        change InIdealPow 1 ((magnus n d a⁻¹ : TruncAlg n d) - 1)
        rw [map_inv]; exact unit_inv_aug (magnus n d a) ha }
  have hof : ∀ i : Fin n, FreeGroup.of i ∈ S := fun i => by
    change InIdealPow 1 ((magnus n d (FreeGroup.of i) : TruncAlg n d) - 1)
    have hval : (magnus n d (FreeGroup.of i) : TruncAlg n d) = 1 + gen i := by
      simp [magnus, unitOfAug]
    rw [hval, add_sub_cancel_left]
    exact gen_inIdealPow i
  have htop : S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of i => exact hof i
    | inv_of i => exact S.inv_mem (hof i)
    | mul x y hx hy => exact S.mul_mem hx hy
  have : g ∈ S := by rw [htop]; trivial
  exact this

lemma mul_sub_one_lead {n d m : ℕ} (hm : 1 ≤ m) {u v : (TruncAlg n d)ˣ}
    (hu : InIdealPow m ((u : TruncAlg n d) - 1))
    (hv : InIdealPow m ((v : TruncAlg n d) - 1)) :
    InIdealPow m (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        ((u : TruncAlg n d) - 1) w + ((v : TruncAlg n d) - 1) w := by
  have hid : ((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      ((u : TruncAlg n d) - 1) + ((v : TruncAlg n d) - 1) +
      ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) := by
    rw [Units.val_mul]; noncomm_ring
  have hprod : InIdealPow (m + m) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1)) :=
    inIdealPow_mul hu hv
  constructor
  · rw [hid]
    exact inIdealPow_add (inIdealPow_add hu hv) (inIdealPow_mono (by omega) hprod)
  · intro w hw
    rw [hid, add_apply, add_apply, hprod w (by omega), add_zero]

lemma inv_sub_one_lead {n d m : ℕ} (hm : 1 ≤ m) {u : (TruncAlg n d)ˣ}
    (hu : InIdealPow m ((u : TruncAlg n d) - 1)) :
    InIdealPow m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w = -((u : TruncAlg n d) - 1) w := by
  have haug : InIdealPow 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    unit_inv_aug u (inIdealPow_mono hm hu)
  have hid : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -(((u : TruncAlg n d) - 1) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [sub_mul, one_mul, Units.mul_inv]; abel
  have h1 : InIdealPow m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hid]
    apply inIdealPow_neg
    simpa using inIdealPow_mul hu (inIdealPow_zero _)
  have hid2 : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -((u : TruncAlg n d) - 1) -
      ((u : TruncAlg n d) - 1) * (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Units.mul_inv]; abel
  refine ⟨h1, fun w hw => ?_⟩
  rw [hid2, sub_apply, neg_apply, inIdealPow_mul hu haug w (by omega), sub_zero]

lemma comm_sub_one_lead {n d a b : ℕ} (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b)
    {u v : (TruncAlg n d)ˣ}
    (hu : InIdealPow a ((u : TruncAlg n d) - 1))
    (hv : InIdealPow b ((v : TruncAlg n d) - 1)) :
    InIdealPow (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = a + b →
      (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
         ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) w := by
  have hcomm_id : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [commutatorElement_def]
    simp only [Units.val_mul]
    have hvu : (v : TruncAlg n d) * (u : TruncAlg n d) *
        (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) = 1 := by
      calc (v : TruncAlg n d) * (u : TruncAlg n d) *
              (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d))
          = (v : TruncAlg n d) * ((u : TruncAlg n d) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) *
              ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by noncomm_ring
        _ = (v : TruncAlg n d) * 1 * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by rw [Units.mul_inv]
        _ = 1 := by rw [mul_one, Units.mul_inv]
    have hbr_eq : ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
        ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1) =
        (u : TruncAlg n d) * (v : TruncAlg n d) - (v : TruncAlg n d) * (u : TruncAlg n d) := by
      noncomm_ring
    rw [hbr_eq, sub_mul, hvu]
    noncomm_ring
  have hbr : InIdealPow (a + b) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
      ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) := by
    refine inIdealPow_sub (inIdealPow_mul hu hv) ?_
    rw [add_comm]
    exact inIdealPow_mul hv hu
  have h1 : InIdealPow (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]
    simpa using inIdealPow_mul hbr (inIdealPow_zero _)
  have huinv := (inv_sub_one_lead ha_pos hu).1
  have hvinv := (inv_sub_one_lead hb_pos hv).1
  have huvinv : InIdealPow 1 (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    (mul_sub_one_lead (m := 1) le_rfl (inIdealPow_mono ha_pos huinv) (inIdealPow_mono hb_pos hvinv)).1
  have hcomm_id2 : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) +
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]; noncomm_ring
  refine ⟨h1, fun w hw => ?_⟩
  rw [hcomm_id2, add_apply, inIdealPow_mul hbr huvinv w (by omega), add_zero]

end TruncAlg

def gamma (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | m + 1 => (⊤ : Subgroup G).lowerCentralSeries m

lemma gamma_zero (G : Type*) [Group G] : gamma G 0 = ⊤ := rfl
lemma gamma_one (G : Type*) [Group G] : gamma G 1 = ⊤ := rfl
lemma gamma_two (G : Type*) [Group G] : gamma G 2 = commutator G := Subgroup.top_lowerCentralSeries_one
lemma gamma_succ {G : Type*} [Group G] (m : ℕ) (hm : 1 ≤ m) :
    gamma G (m + 1) = ⁅gamma G m, (⊤ : Subgroup G)⁆ := by
  cases m with
  | zero => omega
  | succ m' => rfl

instance gamma_normal (G : Type*) [Group G] (m : ℕ) : (gamma G m).Normal := by
  cases m with
  | zero => change (⊤ : Subgroup G).Normal; infer_instance
  | succ m' => change ((⊤ : Subgroup G).lowerCentralSeries m').Normal; infer_instance

lemma gamma_antitone (G : Type*) [Group G] : Antitone (gamma G) := by
  intro a b hab
  cases a with
  | zero => exact le_top
  | succ a' =>
    cases b with
    | zero => exact absurd hab (Nat.not_succ_le_zero a')
    | succ b' => exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.succ_le_succ_iff.mp hab)

private lemma three_subgroups_le {G : Type*} [Group G] {A B C N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ N) (h2 : ⁅⁅C, A⁆, B⁆ ≤ N) :
    ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hq : ∀ H : Subgroup G, H ≤ N ↔ H.map q = ⊥ := by
    intro H
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [hq, Subgroup.map_commutator, Subgroup.map_commutator] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

lemma commutator_gamma_le_pos {G : Type*} [Group G] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⁅gamma G a, gamma G b⁆ ≤ gamma G (a + b) := by
  induction b generalizing a with
  | zero => omega
  | succ b' ih =>
    by_cases hb0 : b' = 0
    · subst hb0
      rw [gamma_one, gamma_succ a ha]
    · have hb' : 1 ≤ b' := by omega
      rw [gamma_succ b' hb']
      rw [Subgroup.commutator_comm (gamma G a)]
      apply three_subgroups_le
      · rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← gamma_succ a ha]
        calc ⁅gamma G (a + 1), gamma G b'⁆ ≤ gamma G ((a + 1) + b') := ih (by omega) hb'
          _ = gamma G (a + (b' + 1)) := by congr 1; omega
      · rw [← add_assoc, gamma_succ (a + b') (by omega)]
        exact Subgroup.commutator_mono (ih ha hb') le_rfl

lemma commutator_gamma_le {G : Type*} [Group G] (a b : ℕ) :
    ⁅gamma G a, gamma G b⁆ ≤ gamma G (a + b) := by
  cases a with
  | zero =>
    rw [zero_add, gamma_zero]
    exact Subgroup.commutator_le_right ⊤ (gamma G b)
  | succ a' =>
    cases b with
    | zero =>
      rw [add_zero, gamma_zero]
      exact Subgroup.commutator_le_left (gamma G (a' + 1)) ⊤
    | succ b' => exact commutator_gamma_le_pos (Nat.succ_pos _) (Nat.succ_pos _)

lemma commutator_gamma_succ_left {G : Type*} [Group G] (a b : ℕ) :
    ⁅gamma G (a + 1), gamma G b⁆ ≤ gamma G (a + b + 1) := by
  cases b with
  | zero =>
    rw [add_zero, gamma_zero, ← gamma_succ (a + 1) (Nat.succ_pos _)]
    exact gamma_antitone G (by omega)
  | succ b' =>
    have := commutator_gamma_le_pos (G := G) (a := a + 1) (b := b' + 1) (Nat.succ_pos _) (Nat.succ_pos _)
    exact le_trans this (gamma_antitone G (by omega))

lemma commutator_gamma_succ_right {G : Type*} [Group G] (a b : ℕ) :
    ⁅gamma G a, gamma G (b + 1)⁆ ≤ gamma G (a + b + 1) := by
  rw [Subgroup.commutator_comm, add_comm a b]
  exact commutator_gamma_succ_left b a

lemma magnus_gamma_inIdealPow (n d : ℕ) : ∀ m ≥ 1, ∀ g ∈ gamma (FreeGroup (Fin n)) m,
    TruncAlg.InIdealPow m ((TruncAlg.magnus n d g : TruncAlg n d) - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0; intro g _; exact TruncAlg.magnus_aug n d g
    · have hm' : 1 ≤ m' := by omega
      intro g hg
      rw [gamma_succ m' hm'] at hg
      have hle : ⁅gamma (FreeGroup (Fin n)) m', (⊤ : Subgroup (FreeGroup (Fin n)))⁆ ≤
          { carrier := {x | TruncAlg.InIdealPow (m' + 1) ((TruncAlg.magnus n d x : TruncAlg n d) - 1)}
            one_mem' := by simp [TruncAlg.InIdealPow]
            mul_mem' := fun {a b} ha hb => by
              have := (TruncAlg.mul_sub_one_lead (by omega) ha hb).1
              rwa [← map_mul] at this
            inv_mem' := fun {a} ha => by
              have := (TruncAlg.inv_sub_one_lead (by omega) ha).1
              rwa [← map_inv] at this : Subgroup (FreeGroup (Fin n)) } := by
        rw [Subgroup.commutator_le]
        intro a ha b _
        have h1 := ih hm' a ha
        have h2 := TruncAlg.magnus_aug n d b
        have h3 := (TruncAlg.comm_sub_one_lead hm' le_rfl h1 h2).1
        rwa [← map_commutatorElement] at h3
      exact hle hg

private structure AbQuot4 (Q : Type*) where
  val : Q

private def abQuot4AddCommGroup {Q : Type*} [Group Q] (hcomm : ∀ a b : Q, a * b = b * a) :
    AddCommGroup (AbQuot4 Q) where
  add x y := ⟨x.1 * y.1⟩
  zero := ⟨1⟩
  neg x := ⟨x.1⁻¹⟩
  nsmul n x := ⟨x.1 ^ n⟩
  zsmul z x := ⟨x.1 ^ z⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congr_arg AbQuot4.mk (mul_assoc _ _ _)
  zero_add a := by cases a; exact congr_arg AbQuot4.mk (one_mul _)
  add_zero a := by cases a; exact congr_arg AbQuot4.mk (mul_one _)
  nsmul_zero a := by cases a; exact congr_arg AbQuot4.mk (pow_zero _)
  nsmul_succ n a := by cases a; exact congr_arg AbQuot4.mk (pow_succ _ _)
  zsmul_zero' a := by cases a; exact congr_arg AbQuot4.mk (zpow_zero _)
  zsmul_succ' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot4.mk
    change q ^ (Int.ofNat (n + 1)) = q ^ (Int.ofNat n) * q
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, pow_succ]
  zsmul_neg' n a := by
    cases a with | mk q =>
    apply congr_arg AbQuot4.mk
    change q ^ (Int.negSucc n) = (q ^ (Int.ofNat (n + 1)))⁻¹
    rw [zpow_negSucc, Int.ofNat_eq_natCast, zpow_natCast]
  neg_add_cancel a := by cases a; exact congr_arg AbQuot4.mk (inv_mul_cancel _)
  add_comm a b := by cases a; cases b; exact congr_arg AbQuot4.mk (hcomm _ _)

def GrPiece (G : Type*) [Group G] (m : ℕ) : Type _ :=
  AbQuot4 (gamma G m ⧸ (gamma G (m + 1)).subgroupOf (gamma G m))

private lemma grPiece_mul_comm {G : Type*} [Group G] (m : ℕ)
    (a b : gamma G m ⧸ (gamma G (m + 1)).subgroupOf (gamma G m)) :
    a * b = b * a := by
  induction a using QuotientGroup.induction_on with | H a =>
  induction b using QuotientGroup.induction_on with | H b =>
  apply QuotientGroup.eq.mpr
  change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ gamma G (m + 1)
  have heq : (a.1 * b.1)⁻¹ * (b.1 * a.1) = ⁅b.1⁻¹, a.1⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]
  rw [heq]
  cases m with
  | zero => rw [gamma_one]; trivial
  | succ m' =>
    exact gamma_antitone G (by omega)
      (commutator_gamma_le_pos (Nat.succ_pos _) (Nat.succ_pos _)
        (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ b.2) (Subgroup.inv_mem _ a.2)))

instance grPieceAddCommGroup (G : Type*) [Group G] (m : ℕ) : AddCommGroup (GrPiece G m) :=
  abQuot4AddCommGroup (grPiece_mul_comm m)

abbrev GrLie (G : Type*) [Group G] : Type _ :=
  DirectSum ℕ (GrPiece G)

def mkGr {G : Type*} [Group G] (m : ℕ) (x : gamma G m) : GrPiece G m :=
  ⟨QuotientGroup.mk x⟩

private lemma mkGr_eq_iff {G : Type*} [Group G] (m : ℕ) (x y : gamma G m) :
    mkGr m x = mkGr m y ↔ x.1⁻¹ * y.1 ∈ gamma G (m + 1) := by
  constructor
  · intro h
    unfold mkGr at h
    exact (@QuotientGroup.eq (gamma G m) _ ((gamma G (m + 1)).subgroupOf (gamma G m)) x y).mp
      (AbQuot4.mk.inj h)
  · intro h
    exact congr_arg AbQuot4.mk
      ((@QuotientGroup.eq (gamma G m) _ ((gamma G (m + 1)).subgroupOf (gamma G m)) x y).mpr h)

private lemma mkGr_mul {G : Type*} [Group G] (m : ℕ) (x y : gamma G m) :
    mkGr m (x * y) = mkGr m x + mkGr m y := rfl

private lemma mkGr_one {G : Type*} [Group G] (m : ℕ) :
    mkGr m (1 : gamma G m) = 0 := rfl

private lemma grPiece_zero_eq_zero {G : Type*} [Group G] (x : GrPiece G 0) : x = 0 := by
  rcases x with ⟨q⟩
  induction q using QuotientGroup.induction_on with | H g =>
  change mkGr 0 g = mkGr 0 1
  rw [mkGr_eq_iff, gamma_one]; trivial

private lemma comm_conj_mod {G : Type*} [Group G] {m : ℕ}
    {c : G} (hc : c ∈ gamma G m) (g : G) :
    (g * c * g⁻¹)⁻¹ * c ∈ gamma G (m + 1) := by
  have heq : (g * c * g⁻¹)⁻¹ * c = ⁅g, c⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv]; group
  rw [heq]
  cases m with
  | zero => rw [gamma_one]; trivial
  | succ m' =>
    rw [gamma_succ (m' + 1) (Nat.succ_pos _), Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.inv_mem _ hc)

private lemma comm_mul_left_mod {G : Type*} [Group G] {a b : ℕ}
    (x₁ x₂ : gamma G a) (y : gamma G b) :
    (⁅x₁.1 * x₂.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆) ∈ gamma G (a + b + 1) := by
  have hid : ⁅x₁.1 * x₂.1, y.1⁆ = (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) * ⁅x₁.1, y.1⁆ := by
    simp only [commutatorElement_def]; group
  have hc₁ : ⁅x₁.1, y.1⁆ ∈ gamma G (a + b) :=
    commutator_gamma_le a b (Subgroup.commutator_mem_commutator x₁.2 y.2)
  have hc₂ : ⁅x₂.1, y.1⁆ ∈ gamma G (a + b) :=
    commutator_gamma_le a b (Subgroup.commutator_mem_commutator x₂.2 y.2)
  let N := gamma G (a + b + 1)
  let q := QuotientGroup.mk' N
  rw [← QuotientGroup.eq]
  change q ⁅x₁.1 * x₂.1, y.1⁆ = q (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆)
  rw [hid, map_mul (f := q) (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) ⁅x₁.1, y.1⁆,
    map_mul (f := q) ⁅x₁.1, y.1⁆ ⁅x₂.1, y.1⁆]
  have hconj : q (x₁.1 * ⁅x₂.1, y.1⁆ * x₁.1⁻¹) = q ⁅x₂.1, y.1⁆ :=
    QuotientGroup.eq.mpr (comm_conj_mod hc₂ x₁.1)
  have hcomm : q ⁅x₂.1, y.1⁆ * q ⁅x₁.1, y.1⁆ = q ⁅x₁.1, y.1⁆ * q ⁅x₂.1, y.1⁆ := by
    rw [← map_mul, ← map_mul]
    apply QuotientGroup.eq.mpr
    have heq : (⁅x₂.1, y.1⁆ * ⁅x₁.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆) = ⁅⁅x₁.1, y.1⁆⁻¹, ⁅x₂.1, y.1⁆⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [heq]
    change _ ∈ gamma G (a + b + 1)
    cases h : a + b with
    | zero => rw [gamma_one]; trivial
    | succ k =>
      have hc₁' : ⁅x₁.1, y.1⁆ ∈ gamma G (k + 1) := h ▸ hc₁
      have hc₂' : ⁅x₂.1, y.1⁆ ∈ gamma G (k + 1) := h ▸ hc₂
      exact gamma_antitone G (by omega)
        (commutator_gamma_le_pos (Nat.succ_pos _) (Nat.succ_pos _)
          (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hc₁') (Subgroup.inv_mem _ hc₂')))
  rw [hconj, hcomm]

private lemma comm_mul_right_mod {G : Type*} [Group G] {a b : ℕ}
    (x : gamma G a) (y₁ y₂ : gamma G b) :
    (⁅x.1, y₁.1 * y₂.1⁆)⁻¹ * (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆) ∈ gamma G (a + b + 1) := by
  have hid : ⁅x.1, y₁.1 * y₂.1⁆ = ⁅x.1, y₁.1⁆ * (y₁.1 * ⁅x.1, y₂.1⁆ * y₁.1⁻¹) := by
    simp only [commutatorElement_def]; group
  have hc₂ : ⁅x.1, y₂.1⁆ ∈ gamma G (a + b) :=
    commutator_gamma_le a b (Subgroup.commutator_mem_commutator x.2 y₂.2)
  let N := gamma G (a + b + 1)
  let q := QuotientGroup.mk' N
  rw [← QuotientGroup.eq]
  change q ⁅x.1, y₁.1 * y₂.1⁆ = q (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆)
  rw [hid, map_mul (f := q) ⁅x.1, y₁.1⁆ (y₁.1 * ⁅x.1, y₂.1⁆ * y₁.1⁻¹),
    map_mul (f := q) ⁅x.1, y₁.1⁆ ⁅x.1, y₂.1⁆]
  congr 1
  exact QuotientGroup.eq.mpr (comm_conj_mod hc₂ y₁.1)

private def grPieceBracket {G : Type*} [Group G] (a b : ℕ) :
    GrPiece G a →+ GrPiece G b →+ GrPiece G (a + b) :=
  let f_raw : gamma G a → gamma G b → GrPiece G (a + b) :=
    fun x y => mkGr (a + b) ⟨⁅x.1, y.1⁆, commutator_gamma_le a b (Subgroup.commutator_mem_commutator x.2 y.2)⟩
  have hf_right_mul : ∀ x y₁ y₂, f_raw x (y₁ * y₂) = f_raw x y₁ + f_raw x y₂ := fun x y₁ y₂ => by
    symm; rw [← mkGr_mul, mkGr_eq_iff]
    have hinv := Subgroup.inv_mem _ (comm_mul_right_mod x y₁ y₂)
    rwa [show ((⁅x.1, y₁.1 * y₂.1⁆)⁻¹ * (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆))⁻¹ =
        (⁅x.1, y₁.1⁆ * ⁅x.1, y₂.1⁆)⁻¹ * ⁅x.1, y₁.1 * y₂.1⁆ by group] at hinv
  have hf_right_ker : ∀ x (y : gamma G b), y.1 ∈ gamma G (b + 1) → f_raw x y = 0 := fun x y hy => by
    rw [← mkGr_one, mkGr_eq_iff]
    simp only [OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
    exact commutator_gamma_succ_right a b (Subgroup.commutator_mem_commutator x.2 hy)
  let g_right : gamma G a → GrPiece G b →+ GrPiece G (a + b) := fun x =>
    let hom : (gamma G b ⧸ (gamma G (b + 1)).subgroupOf (gamma G b)) →*
        Multiplicative (GrPiece G (a + b)) :=
      QuotientGroup.lift ((gamma G (b + 1)).subgroupOf (gamma G b))
        { toFun := fun y => Multiplicative.ofAdd (f_raw x y)
          map_one' := by
            change Multiplicative.ofAdd (f_raw x 1) = Multiplicative.ofAdd 0
            congr 1; exact hf_right_ker x 1 (Subgroup.one_mem _)
          map_mul' := fun y₁ y₂ => by
            change Multiplicative.ofAdd (f_raw x (y₁ * y₂)) =
              Multiplicative.ofAdd (f_raw x y₁ + f_raw x y₂)
            congr 1; exact hf_right_mul x y₁ y₂ }
        (fun y hy => by
          change Multiplicative.ofAdd (f_raw x y) = Multiplicative.ofAdd 0
          congr 1; exact hf_right_ker x y hy)
    { toFun := fun q => Multiplicative.toAdd (hom q.1)
      map_zero' := by change Multiplicative.toAdd (hom 1) = 0; rw [map_one]; rfl
      map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (hom (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }
  have hg_left_mul : ∀ x₁ x₂, g_right (x₁ * x₂) = g_right x₁ + g_right x₂ := by
    intro x₁ x₂; ext ⟨q⟩
    induction q using QuotientGroup.induction_on with | H y =>
    change f_raw (x₁ * x₂) y = f_raw x₁ y + f_raw x₂ y
    symm; rw [← mkGr_mul, mkGr_eq_iff]
    have hinv := Subgroup.inv_mem _ (comm_mul_left_mod x₁ x₂ y)
    rwa [show ((⁅x₁.1 * x₂.1, y.1⁆)⁻¹ * (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆))⁻¹ =
        (⁅x₁.1, y.1⁆ * ⁅x₂.1, y.1⁆)⁻¹ * ⁅x₁.1 * x₂.1, y.1⁆ by group] at hinv
  have hg_left_ker : ∀ (x : gamma G a), x.1 ∈ gamma G (a + 1) → g_right x = 0 := by
    intro x hx; ext ⟨q⟩
    induction q using QuotientGroup.induction_on with | H y =>
    change f_raw x y = 0
    rw [← mkGr_one, mkGr_eq_iff]
    simp only [OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
    exact commutator_gamma_succ_left a b (Subgroup.commutator_mem_commutator hx y.2)
  let homL : (gamma G a ⧸ (gamma G (a + 1)).subgroupOf (gamma G a)) →*
      Multiplicative (GrPiece G b →+ GrPiece G (a + b)) :=
    QuotientGroup.lift ((gamma G (a + 1)).subgroupOf (gamma G a))
      { toFun := fun x => Multiplicative.ofAdd (g_right x)
        map_one' := by
          change Multiplicative.ofAdd (g_right 1) = Multiplicative.ofAdd 0
          congr 1; exact hg_left_ker 1 (Subgroup.one_mem _)
        map_mul' := fun x₁ x₂ => by
          change Multiplicative.ofAdd (g_right (x₁ * x₂)) =
            Multiplicative.ofAdd (g_right x₁ + g_right x₂)
          congr 1; exact hg_left_mul x₁ x₂ }
      (fun x hx => by
        change Multiplicative.ofAdd (g_right x) = Multiplicative.ofAdd 0
        congr 1; exact hg_left_ker x hx)
  { toFun := fun q => Multiplicative.toAdd (homL q.1)
    map_zero' := by change Multiplicative.toAdd (homL 1) = 0; rw [map_one]; rfl
    map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (homL (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }

private lemma grPieceBracket_mk {G : Type*} [Group G] (a b : ℕ)
    (x : gamma G a) (y : gamma G b) :
    grPieceBracket a b (mkGr a x) (mkGr b y) =
      mkGr (a + b) ⟨⁅x.1, y.1⁆, commutator_gamma_le a b (Subgroup.commutator_mem_commutator x.2 y.2)⟩ :=
  rfl

private def grLieBracket {G : Type*} [Group G] : GrLie G →+ GrLie G →+ GrLie G :=
  DirectSum.toAddMonoid fun a =>
    AddMonoidHom.flip <| DirectSum.toAddMonoid fun b =>
      AddMonoidHom.flip <|
        (DirectSum.of (GrPiece G) (a + b)).compHom.comp (grPieceBracket a b)

private instance grLieBracketInst (G : Type*) [Group G] : Bracket (GrLie G) (GrLie G) :=
  ⟨fun x y => grLieBracket x y⟩

private lemma grLie_bracket_of {G : Type*} [Group G] (a b : ℕ)
    (x : GrPiece G a) (y : GrPiece G b) :
    ⁅(DirectSum.of (GrPiece G) a x : GrLie G), DirectSum.of (GrPiece G) b y⁆ =
      DirectSum.of (GrPiece G) (a + b) (grPieceBracket a b x y) := by
  change grLieBracket (DirectSum.of (GrPiece G) a x) (DirectSum.of (GrPiece G) b y) = _
  simp [grLieBracket]

private lemma directSum_of_cast {G : Type*} [Group G] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (z : GrPiece G k₁) :
    DirectSum.of (GrPiece G) k₁ z = DirectSum.of (GrPiece G) k₂ (hk ▸ z) := by
  subst hk; rfl

private lemma mkGr_cast {G : Type*} [Group G] {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : gamma G m₁) :
    hm ▸ mkGr m₁ z = mkGr m₂ ⟨z.1, hm ▸ z.2⟩ := by
  subst hm; rfl

instance grLieRing (G : Type*) [Group G] : LieRing (GrLie G) where
  add_lie x y z := congr_arg (fun f => f z) (map_add grLieBracket x y)
  lie_add x y z := map_add (grLieBracket x) y z
  lie_self x := by
    have haddL : ∀ p q r : GrLie G, ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ :=
      fun p q r => congr_arg (fun f => f r) (map_add grLieBracket p q)
    have haddR : ∀ p q r : GrLie G, ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ :=
      fun p q r => map_add (grLieBracket p) q r
    have hskew : ∀ u v : GrLie G, ⁅u, v⁆ + ⁅v, u⁆ = 0 := by
      intro u v
      induction u using DirectSum.induction_on with
      | zero =>
        change grLieBracket 0 v + grLieBracket v 0 = 0
        rw [map_zero, map_zero]; simp
      | of a u₁ =>
        induction v using DirectSum.induction_on with
        | zero =>
          change grLieBracket _ 0 + grLieBracket 0 _ = 0
          rw [map_zero, map_zero]; simp
        | of b v₁ =>
          rw [grLie_bracket_of, grLie_bracket_of]
          rcases u₁ with ⟨u₁⟩; rcases v₁ with ⟨v₁⟩
          induction u₁ using QuotientGroup.induction_on with | H g₁ =>
          induction v₁ using QuotientGroup.induction_on with | H g₂ =>
          change DirectSum.of (GrPiece G) (a + b) (grPieceBracket a b (mkGr a g₁) (mkGr b g₂)) +
            DirectSum.of (GrPiece G) (b + a) (grPieceBracket b a (mkGr b g₂) (mkGr a g₁)) = 0
          rw [grPieceBracket_mk, grPieceBracket_mk,
            directSum_of_cast (add_comm b a), mkGr_cast (add_comm b a), ← map_add, ← mkGr_mul]
          have h0 : mkGr (a + b) (⟨⁅g₁.1, g₂.1⁆, commutator_gamma_le a b (Subgroup.commutator_mem_commutator g₁.2 g₂.2)⟩ *
              ⟨⁅g₂.1, g₁.1⁆, (add_comm b a) ▸ commutator_gamma_le b a (Subgroup.commutator_mem_commutator g₂.2 g₁.2)⟩) = 0 := by
            rw [← mkGr_one, mkGr_eq_iff]
            simp only [Subgroup.coe_mul, OneMemClass.coe_one, mul_one, Subgroup.inv_mem_iff]
            rw [← commutatorElement_inv g₁.1 g₂.1, mul_inv_cancel]
            exact Subgroup.one_mem _
          rw [h0, map_zero]
        | add v₁ v₂ hv₁ hv₂ =>
          rw [haddR, haddL]
          calc _ = (⁅DirectSum.of (GrPiece G) a u₁, v₁⁆ + ⁅v₁, DirectSum.of (GrPiece G) a u₁⁆) +
                   (⁅DirectSum.of (GrPiece G) a u₁, v₂⁆ + ⁅v₂, DirectSum.of (GrPiece G) a u₁⁆) := by abel
            _ = 0 := by rw [hv₁, hv₂, add_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [haddL, haddR]
        calc _ = (⁅u₁, v⁆ + ⁅v, u₁⁆) + (⁅u₂, v⁆ + ⁅v, u₂⁆) := by abel
          _ = 0 := by rw [hu₁, hu₂, add_zero]
    induction x using DirectSum.induction_on with
    | zero => exact map_zero (grLieBracket 0)
    | of a u =>
      rw [grLie_bracket_of]
      rcases u with ⟨u⟩
      induction u using QuotientGroup.induction_on with | H g =>
      change DirectSum.of (GrPiece G) (a + a) (grPieceBracket a a (mkGr a g) (mkGr a g)) = 0
      rw [grPieceBracket_mk]
      have h0 : mkGr (a + a) ⟨⁅g.1, g.1⁆,
          commutator_gamma_le a a (Subgroup.commutator_mem_commutator g.2 g.2)⟩ = 0 := by
        rw [← mkGr_one, mkGr_eq_iff]; simp [commutatorElement_self]
      rw [h0, map_zero]
    | add x y hx hy =>
      calc ⁅x + y, x + y⁆ = ⁅x, x⁆ + (⁅x, y⁆ + ⁅y, x⁆) + ⁅y, y⁆ := by rw [haddL, haddR, haddR]; abel
        _ = 0 := by rw [hx, hy, hskew x y, add_zero, zero_add]
  leibniz_lie x y z := by
    have haddL : ∀ p q r : GrLie G, ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ :=
      fun p q r => congr_arg (fun f => f r) (map_add grLieBracket p q)
    have haddR : ∀ p q r : GrLie G, ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ :=
      fun p q r => map_add (grLieBracket p) q r
    induction x using DirectSum.induction_on with
    | zero =>
      change grLieBracket 0 _ = grLieBracket (grLieBracket 0 y) z + grLieBracket y (grLieBracket 0 z)
      simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [haddL, haddL, haddL, haddL, haddR, hx₁, hx₂]; abel
    | of a u =>
      induction y using DirectSum.induction_on with
      | zero =>
        change grLieBracket _ (grLieBracket 0 z) = grLieBracket (grLieBracket _ 0) z + grLieBracket 0 _
        simp
      | add y₁ y₂ hy₁ hy₂ =>
        rw [haddL, haddR, haddR, haddL, haddL, hy₁, hy₂]; abel
      | of b v =>
        induction z using DirectSum.induction_on with
        | zero =>
          change grLieBracket _ (grLieBracket _ 0) = grLieBracket _ 0 + grLieBracket _ (grLieBracket _ 0)
          simp
        | add z₁ z₂ hz₁ hz₂ =>
          rw [haddR, haddR, haddR, haddR, haddR, hz₁, hz₂]; abel
        | of c w =>
          have hzeroL : ∀ p : GrLie G, ⁅(0 : GrLie G), p⁆ = 0 :=
            fun p => congr_arg (fun f => f p) (map_zero grLieBracket)
          have hzeroR : ∀ p : GrLie G, ⁅p, (0 : GrLie G)⁆ = 0 :=
            fun p => map_zero (grLieBracket p)
          by_cases ha0 : a = 0
          · subst ha0
            rw [grPiece_zero_eq_zero u, map_zero, hzeroL, hzeroL, hzeroL, hzeroR, add_zero]
          by_cases hb0 : b = 0
          · subst hb0
            rw [grPiece_zero_eq_zero v, map_zero, hzeroL, hzeroR, hzeroL, hzeroL, add_zero]
          by_cases hc0 : c = 0
          · subst hc0
            rw [grPiece_zero_eq_zero w, map_zero, hzeroR, hzeroR, hzeroR, hzeroR, add_zero]
          rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases w with ⟨w⟩
          induction u using QuotientGroup.induction_on with | H g₁ =>
          induction v using QuotientGroup.induction_on with | H g₂ =>
          induction w using QuotientGroup.induction_on with | H g₃ =>
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
          have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
          -- Hall-Witt modulo N = gamma G (a + b + c + 1)
          have hwitt := commutatorElement_commutatorElement_conj_mul g₁.1 g₂.1 g₃.1
          let M := a + b + c
          let N := gamma G (M + 1)
          let q := QuotientGroup.mk' N
          have hconj_eq : ∀ {i j k : ℕ} (hi : i + j + k = M) (p : gamma G i) (r : gamma G j) (s : gamma G k),
              1 ≤ i → 1 ≤ j → 1 ≤ k →
              q ⁅⁅p.1, r.1⁆, r.1 * s.1 * r.1⁻¹⁆ = q ⁅⁅p.1, r.1⁆, s.1⁆ := by
            intro i j k hi p r s hi1 hj1 hk1
            have hpr : ⁅p.1, r.1⁆ ∈ gamma G (i + j) :=
              commutator_gamma_le_pos hi1 hj1 (Subgroup.commutator_mem_commutator p.2 r.2)
            have hrs : s.1⁻¹ * (r.1 * s.1 * r.1⁻¹) ∈ gamma G (k + 1) := by
              have hinv := Subgroup.inv_mem _ (comm_conj_mod s.2 r.1)
              rwa [show ((r.1 * s.1 * r.1⁻¹)⁻¹ * s.1)⁻¹ = s.1⁻¹ * (r.1 * s.1 * r.1⁻¹) by group] at hinv
            let d := s.1⁻¹ * (r.1 * s.1 * r.1⁻¹)
            have heq : r.1 * s.1 * r.1⁻¹ = s.1 * d := by simp [d]
            rw [heq]
            have hid : ⁅⁅p.1, r.1⁆, s.1 * d⁆ = ⁅⁅p.1, r.1⁆, s.1⁆ * (s.1 * ⁅⁅p.1, r.1⁆, d⁆ * s.1⁻¹) := by
              simp only [commutatorElement_def]; group
            rw [hid, map_mul]
            have hd0 : q (s.1 * ⁅⁅p.1, r.1⁆, d⁆ * s.1⁻¹) = 1 := by
              change (QuotientGroup.mk _ : G ⧸ N) = 1
              rw [QuotientGroup.eq_one_iff]
              have hcomm_d : ⁅⁅p.1, r.1⁆, d⁆ ∈ gamma G ((i + j) + (k + 1)) :=
                commutator_gamma_le_pos (by omega) (by omega) (Subgroup.commutator_mem_commutator hpr hrs)
              have hcomm_N : ⁅⁅p.1, r.1⁆, d⁆ ∈ N := by
                simpa only [N, show M + 1 = (i + j) + (k + 1) by omega] using hcomm_d
              exact Subgroup.Normal.conj_mem (gamma_normal G (M + 1)) _ hcomm_N _
            rw [hd0, mul_one]
          have hq_witt : q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅⁅g₃.1, g₁.1⁆, g₂.1⁆ = 1 := by
            rw [← hconj_eq (by omega) g₁ g₂ g₃ ha1 hb1 hc1,
              ← hconj_eq (by omega) g₂ g₃ g₁ hb1 hc1 ha1,
              ← hconj_eq (by omega) g₃ g₁ g₂ hc1 ha1 hb1,
              ← map_mul, ← map_mul, hwitt, map_one]
          have hq_comm : ∀ x y : G, x ∈ gamma G M → y ∈ gamma G M → q x * q y = q y * q x := by
            intro x y hx hy
            rw [← map_mul, ← map_mul]
            apply QuotientGroup.eq.mpr
            have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
              rw [commutatorElement_def, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]
            rw [heq]
            exact gamma_antitone G (by omega) (commutator_gamma_le_pos (by omega) (by omega)
              (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hy) (Subgroup.inv_mem _ hx)))
          have hq_inv : ∀ x y : G, q ⁅x, y⁆ = (q ⁅y, x⁆)⁻¹ := by
            intro x y; rw [← map_inv, commutatorElement_inv]
          have hq_leibniz : q ⁅g₁.1, ⁅g₂.1, g₃.1⁆⁆ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
            have h31 : ⁅g₃.1, g₁.1⁆ = ⁅g₁.1, g₃.1⁆⁻¹ := (commutatorElement_inv _ _).symm
            have hinv2 : q ⁅⁅g₃.1, g₁.1⁆, g₂.1⁆ = q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
              rw [hq_inv, h31]
              have h13 : ⁅g₁.1, g₃.1⁆ ∈ gamma G (a + c) :=
                commutator_gamma_le_pos ha1 hc1 (Subgroup.commutator_mem_commutator g₁.2 g₃.2)
              have h2 : q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁻¹⁆ = (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆)⁻¹ := by
                have hleft : ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁻¹⁆ =
                    ⁅g₁.1, g₃.1⁆⁻¹ * ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ * (⁅g₁.1, g₃.1⁆⁻¹)⁻¹ := by
                  simp only [commutatorElement_def]; group
                have hright : (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆)⁻¹ = q ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ := by
                  rw [← map_inv, commutatorElement_inv]
                rw [hleft, hright]
                apply QuotientGroup.eq.mpr
                have hmem : ⁅⁅g₁.1, g₃.1⁆, g₂.1⁆ ∈ gamma G M := by
                  have := commutator_gamma_le_pos (by omega) hb1
                    (Subgroup.commutator_mem_commutator h13 g₂.2)
                  simpa only [show M = a + c + b by omega] using this
                exact comm_conj_mod hmem ⁅g₁.1, g₃.1⁆⁻¹
              rw [h2, inv_inv]
            rw [hinv2] at hq_witt
            rw [hq_inv g₁.1 ⁅g₂.1, g₃.1⁆]
            have hB : ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ ∈ gamma G M := by
              have := commutator_gamma_le_pos (by omega) ha1
                (Subgroup.commutator_mem_commutator
                  (commutator_gamma_le_pos hb1 hc1 (Subgroup.commutator_mem_commutator g₂.2 g₃.2)) g₁.2)
              simpa only [show M = b + c + a by omega] using this
            have hC : ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ ∈ gamma G M := by
              have := commutator_gamma_le_pos hb1 (by omega)
                (Subgroup.commutator_mem_commutator g₂.2
                  (commutator_gamma_le_pos ha1 hc1 (Subgroup.commutator_mem_commutator g₁.2 g₃.2)))
              simpa only [show M = b + (a + c) by omega] using this
            have hBC := hq_comm _ _ hB hC
            calc (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹
                = (q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by rw [hq_witt, one_mul]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by simp only [mul_assoc]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * (q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ * q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆) *
                  (q ⁅⁅g₂.1, g₃.1⁆, g₁.1⁆)⁻¹ := by rw [hBC]
              _ = q ⁅⁅g₁.1, g₂.1⁆, g₃.1⁆ * q ⁅g₂.1, ⁅g₁.1, g₃.1⁆⁆ := by
                  rw [mul_assoc, mul_inv_cancel_right]
          change ⁅DirectSum.of (GrPiece G) a (mkGr a g₁),
              ⁅DirectSum.of (GrPiece G) b (mkGr b g₂),
               DirectSum.of (GrPiece G) c (mkGr c g₃)⁆⁆ =
            ⁅⁅DirectSum.of (GrPiece G) a (mkGr a g₁),
              DirectSum.of (GrPiece G) b (mkGr b g₂)⁆,
              DirectSum.of (GrPiece G) c (mkGr c g₃)⁆ +
            ⁅DirectSum.of (GrPiece G) b (mkGr b g₂),
              ⁅DirectSum.of (GrPiece G) a (mkGr a g₁),
               DirectSum.of (GrPiece G) c (mkGr c g₃)⁆⁆
          simp only [grLie_bracket_of, grPieceBracket_mk]
          rw [directSum_of_cast (show a + (b + c) = M by omega),
            directSum_of_cast (show b + (a + c) = M by omega), ← map_add]
          congr 1
          rw [mkGr_cast (show a + (b + c) = M by omega),
            mkGr_cast (show b + (a + c) = M by omega),
            ← mkGr_mul, mkGr_eq_iff]
          rw [← map_mul (f := q)] at hq_leibniz
          exact QuotientGroup.eq.mp hq_leibniz

abbrev WordAlg4 (n : ℕ) : Type := MonoidAlgebra ℤ (FreeMonoid (Fin n))

private noncomputable local instance (priority := 100) wordAlg4LieRing (n : ℕ) :
    LieRing (WordAlg4 n) := LieRing.ofAssociativeRing

private def wordEquiv4 (n m : ℕ) : (Fin m → Fin n) ≃ {w : List (Fin n) // w.length = m} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  left_inv f := by ext i; simp
  right_inv w := by
    ext : 1; apply List.ext_getElem
    · simp [w.2]
    · intro i hi1 hi2; simp

private noncomputable instance wordFintype4 (n m : ℕ) :
    Fintype {w : List (Fin n) // w.length = m} :=
  Fintype.ofEquiv (Fin m → Fin n) (wordEquiv4 n m)

noncomputable def grMagnusRaw (n m : ℕ) (g : FreeGroup (Fin n)) : WordAlg4 n :=
  if m = 0 then 0
  else ∑ w : {w : List (Fin n) // w.length = m},
    MonoidAlgebra.single (FreeMonoid.toList.symm w.1)
      (((TruncAlg.magnus n m g : TruncAlg n m) - 1) ⟨w.1, le_of_eq w.2⟩)

lemma grMagnusRaw_coeff {n m : ℕ} (hm : 1 ≤ m) (g : FreeGroup (Fin n)) (w : List (Fin n)) :
    (grMagnusRaw n m g).coeff (FreeMonoid.toList.symm w) =
      if hw : w.length = m then ((TruncAlg.magnus n m g : TruncAlg n m) - 1) ⟨w, le_of_eq hw⟩
      else 0 := by
  classical
  unfold grMagnusRaw
  rw [if_neg (by omega), MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hw : w.length = m
  · rw [dif_pos hw, Finset.sum_eq_single (⟨w, hw⟩ : {w : List (Fin n) // w.length = m})]
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
    · intro u _ hu
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro h; apply hu; apply Subtype.ext; exact FreeMonoid.toList.symm.injective h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hw]
    apply Finset.sum_eq_zero
    intro u _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h; have := FreeMonoid.toList.symm.injective h; rw [← this] at hw; exact hw u.2

noncomputable def grMagnusPiece (n m : ℕ) : GrPiece (FreeGroup (Fin n)) m →+ WordAlg4 n :=
  if hm : m = 0 then 0
  else
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    let F := FreeGroup (Fin n)
    let hom : (gamma F m ⧸ (gamma F (m + 1)).subgroupOf (gamma F m)) →* Multiplicative (WordAlg4 n) :=
      QuotientGroup.lift ((gamma F (m + 1)).subgroupOf (gamma F m))
        { toFun := fun g => Multiplicative.ofAdd (grMagnusRaw n m g.1)
          map_one' := by
            change Multiplicative.ofAdd (grMagnusRaw n m 1) = Multiplicative.ofAdd 0
            refine congr_arg Multiplicative.ofAdd ?_
            apply MonoidAlgebra.ext; ext x
            rw [← FreeMonoid.toList.symm_apply_apply x, grMagnusRaw_coeff hm1]
            simp
          map_mul' := fun g₁ g₂ => by
            change Multiplicative.ofAdd (grMagnusRaw n m (g₁.1 * g₂.1)) =
              Multiplicative.ofAdd (grMagnusRaw n m g₁.1 + grMagnusRaw n m g₂.1)
            refine congr_arg Multiplicative.ofAdd ?_
            apply MonoidAlgebra.ext; ext x
            rw [← FreeMonoid.toList.symm_apply_apply x, MonoidAlgebra.coeff_add, Finsupp.add_apply,
              grMagnusRaw_coeff hm1, grMagnusRaw_coeff hm1, grMagnusRaw_coeff hm1]
            split_ifs with hw
            · have h1 := magnus_gamma_inIdealPow n m m hm1 g₁.1 g₁.2
              have h2 := magnus_gamma_inIdealPow n m m hm1 g₂.1 g₂.2
              have h3 := (TruncAlg.mul_sub_one_lead hm1 h1 h2).2 ⟨_, le_of_eq hw⟩ hw
              rwa [← map_mul] at h3
            · simp }
        (fun g hg => by
          change Multiplicative.ofAdd (grMagnusRaw n m g.1) = Multiplicative.ofAdd 0
          refine congr_arg Multiplicative.ofAdd ?_
          apply MonoidAlgebra.ext; ext x
          rw [← FreeMonoid.toList.symm_apply_apply x, grMagnusRaw_coeff hm1]
          split_ifs with hw
          · have h1 := magnus_gamma_inIdealPow n m (m + 1) (by omega) g.1 hg
            exact h1 ⟨_, le_of_eq hw⟩ (by dsimp only; omega)
          · simp)
    { toFun := fun q => Multiplicative.toAdd (hom q.1)
      map_zero' := by change Multiplicative.toAdd (hom 1) = 0; rw [map_one]; rfl
      map_add' := fun q₁ q₂ => by change Multiplicative.toAdd (hom (q₁.1 * q₂.1)) = _; rw [map_mul]; rfl }

lemma grMagnusPiece_mk {n m : ℕ} (hm : 1 ≤ m) (g : gamma (FreeGroup (Fin n)) m) :
    grMagnusPiece n m (mkGr m g) = grMagnusRaw n m g.1 := by
  unfold grMagnusPiece
  rw [dif_neg (by omega)]
  rfl

noncomputable def grMagnus (n : ℕ) : GrLie (FreeGroup (Fin n)) →ₗ⁅ℤ⁆ WordAlg4 n :=
  let toAdd : GrLie (FreeGroup (Fin n)) →+ WordAlg4 n :=
    DirectSum.toAddMonoid (grMagnusPiece n)
  { toAdd.toIntLinearMap with
    map_lie' := fun {x y} => by
      change toAdd ⁅x, y⁆ = toAdd x * toAdd y - toAdd y * toAdd x
      induction x using DirectSum.induction_on with
      | zero => simp [toAdd]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [add_lie, map_add, map_add, hx₁, hx₂]; noncomm_ring
      | of a u =>
        induction y using DirectSum.induction_on with
        | zero => simp [toAdd]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [lie_add, map_add, map_add, hy₁, hy₂]; noncomm_ring
        | of b v =>
          by_cases ha0 : a = 0
          · subst ha0
            rw [grPiece_zero_eq_zero u, map_zero, zero_lie, map_zero, zero_mul, mul_zero, sub_self]
          by_cases hb0 : b = 0
          · subst hb0
            rw [grPiece_zero_eq_zero v, map_zero, lie_zero, map_zero, mul_zero, zero_mul, sub_self]
          have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
          have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
          rw [grLie_bracket_of]
          rcases u with ⟨u⟩; rcases v with ⟨v⟩
          induction u using QuotientGroup.induction_on with | H g₁ =>
          induction v using QuotientGroup.induction_on with | H g₂ =>
          change toAdd (DirectSum.of (GrPiece _) (a + b) (grPieceBracket a b (mkGr a g₁) (mkGr b g₂))) =
            toAdd (DirectSum.of (GrPiece _) a (mkGr a g₁)) *
              toAdd (DirectSum.of (GrPiece _) b (mkGr b g₂)) -
            toAdd (DirectSum.of (GrPiece _) b (mkGr b g₂)) *
              toAdd (DirectSum.of (GrPiece _) a (mkGr a g₁))
          rw [grPieceBracket_mk]
          simp only [toAdd, DirectSum.toAddMonoid_of, grMagnusPiece_mk ha1, grMagnusPiece_mk hb1,
            grMagnusPiece_mk (show 1 ≤ a + b by omega)]
          -- Compare coefficients on every word w : FreeMonoid (Fin n)!
          apply MonoidAlgebra.ext; ext w0
          rw [← FreeMonoid.toList.symm_apply_apply w0]
          set w := FreeMonoid.toList w0
          rw [grMagnusRaw_coeff (by omega), MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
          -- Helper: coefficient of product of grMagnusRaw p x₁ and grMagnusRaw q x₂
          have hmul_raw : ∀ (d p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : p + q ≤ d)
              (x₁ : gamma (FreeGroup (Fin n)) p) (x₂ : gamma (FreeGroup (Fin n)) q),
              (grMagnusRaw n p x₁.1 * grMagnusRaw n q x₂.1).coeff (FreeMonoid.toList.symm w) =
                if hw : w.length = p + q then
                  (((TruncAlg.magnus n d x₁.1 : TruncAlg n d) - 1) *
                   ((TruncAlg.magnus n d x₂.1 : TruncAlg n d) - 1)) ⟨w, by omega⟩
                else 0 := by
            intro d p q hp hq hd x₁ x₂
            classical
            rw [MonoidAlgebra.mul_def]
            simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
              Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
            by_cases hw : w.length = p + q
            · rw [dif_pos hw]
              -- LHS: only x = w.take p and y = w.drop p contribute!
              let wp : FreeMonoid (Fin n) := FreeMonoid.toList.symm (w.take p)
              let wq : FreeMonoid (Fin n) := FreeMonoid.toList.symm (w.drop p)
              have hwp_len : (w.take p).length = p := List.length_take_of_le (by omega)
              have hwq_len : (w.drop p).length = q := by simp; omega
              have hprod_eq : wp * wq = FreeMonoid.toList.symm w := by
                apply FreeMonoid.toList.injective
                simp [wp, wq, List.take_append_drop]
              have hLHS : ∑ x ∈ (grMagnusRaw n p x₁.1).coeff.support,
                  ∑ y ∈ (grMagnusRaw n q x₂.1).coeff.support,
                    (if x * y = FreeMonoid.toList.symm w then
                      (grMagnusRaw n p x₁.1).coeff x * (grMagnusRaw n q x₂.1).coeff y else 0) =
                  (grMagnusRaw n p x₁.1).coeff wp * (grMagnusRaw n q x₂.1).coeff wq := by
                have hinner : ∀ x ∈ (grMagnusRaw n p x₁.1).coeff.support,
                    ∑ y ∈ (grMagnusRaw n q x₂.1).coeff.support,
                      (if x * y = FreeMonoid.toList.symm w then
                        (grMagnusRaw n p x₁.1).coeff x * (grMagnusRaw n q x₂.1).coeff y else 0) =
                    if x = wp then (grMagnusRaw n p x₁.1).coeff wp * (grMagnusRaw n q x₂.1).coeff wq else 0 := by
                  intro x hx
                  have hx_len : (FreeMonoid.toList x).length = p := by
                    have hnz := Finsupp.mem_support_iff.mp hx
                    rw [← FreeMonoid.toList.symm_apply_apply x, grMagnusRaw_coeff hp] at hnz
                    split_ifs at hnz with hl
                    · exact hl
                    · exact absurd rfl hnz
                  by_cases hxw : x = wp
                  · subst hxw; rw [if_pos rfl]
                    by_cases hwq_supp : wq ∈ (grMagnusRaw n q x₂.1).coeff.support
                    · rw [Finset.sum_eq_single wq]
                      · rw [if_pos hprod_eq]
                      · intro y _ hy
                        rw [if_neg]; intro hmul; apply hy
                        have := congr_arg FreeMonoid.toList hmul
                        simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, wp] at this
                        have := List.append_cancel_left (by rwa [List.take_append_drop] :
                          w.take p ++ FreeMonoid.toList y = w.take p ++ w.drop p)
                        exact FreeMonoid.toList.injective (by simpa [wq] using this)
                      · intro h; exact absurd hwq_supp h
                    · rw [Finsupp.notMem_support_iff.mp hwq_supp, mul_zero]
                      apply Finset.sum_eq_zero; intro y hy
                      rw [if_neg]; intro hmul
                      have := congr_arg FreeMonoid.toList hmul
                      simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, wp] at this
                      have hy_eq : FreeMonoid.toList y = w.drop p :=
                        List.append_cancel_left (by rwa [List.take_append_drop] :
                          w.take p ++ FreeMonoid.toList y = w.take p ++ w.drop p)
                      exact hwq_supp (by rwa [show wq = y from FreeMonoid.toList.injective (by simpa [wq] using hy_eq.symm)])
                  · rw [if_neg hxw]
                    apply Finset.sum_eq_zero; intro y _
                    rw [if_neg]; intro hmul; apply hxw
                    have := congr_arg (fun l => (FreeMonoid.toList l).take p) hmul
                    simp only [FreeMonoid.toList_mul, Equiv.apply_symm_apply, List.take_left' hx_len] at this
                    exact FreeMonoid.toList.injective (by simpa [wp] using this)
                rw [Finset.sum_congr rfl hinner]
                by_cases hwp_supp : wp ∈ (grMagnusRaw n p x₁.1).coeff.support
                · rw [Finset.sum_eq_single wp (fun _ _ h => if_neg h) (fun h => absurd hwp_supp h), if_pos rfl]
                · rw [Finsupp.notMem_support_iff.mp hwp_supp, zero_mul]
                  apply Finset.sum_eq_zero; intro x hx
                  rw [if_neg]; rintro rfl; exact hwp_supp hx
              rw [hLHS, TruncAlg.mul_apply]
              -- RHS: only j = p contributes because x₁ ∈ I^p and x₂ ∈ I^q!
              have hx₁_I := magnus_gamma_inIdealPow n d p hp x₁.1 x₁.2
              have hx₂_I := magnus_gamma_inIdealPow n d q hq x₂.1 x₂.2
              rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (w.length + 1))]
              · simp only [wp, wq, grMagnusRaw_coeff hp, grMagnusRaw_coeff hq, dif_pos hwp_len, dif_pos hwq_len]
                congr 1
                · simp only [TruncAlg.sub_apply, TruncAlg.one_apply,
                    TruncAlg.magnus_restrict (show p ≤ d by omega)]
                · simp only [TruncAlg.sub_apply, TruncAlg.one_apply,
                    TruncAlg.magnus_restrict (show q ≤ d by omega)]
              · intro j _ hj
                have hj_ne : j.1 ≠ p := fun h => hj (Fin.ext h)
                by_cases hlt : j.1 < p
                · rw [hx₁_I ⟨w.take j.1, _⟩ (by rw [List.length_take_of_le (Nat.le_of_lt_succ j.2)]; exact hlt), zero_mul]
                · rw [hx₂_I ⟨w.drop j.1, _⟩ (by simp; omega), mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dif_neg hw]
              apply Finset.sum_eq_zero; intro x hx
              apply Finset.sum_eq_zero; intro y hy
              rw [if_neg]; intro hmul
              have hx_len : (FreeMonoid.toList x).length = p := by
                have hnz := Finsupp.mem_support_iff.mp hx
                rw [← FreeMonoid.toList.symm_apply_apply x, grMagnusRaw_coeff hp] at hnz
                split_ifs at hnz with hl; exact hl; exact absurd rfl hnz
              have hy_len : (FreeMonoid.toList y).length = q := by
                have hnz := Finsupp.mem_support_iff.mp hy
                rw [← FreeMonoid.toList.symm_apply_apply y, grMagnusRaw_coeff hq] at hnz
                split_ifs at hnz with hl; exact hl; exact absurd rfl hnz
              have hlen := congr_arg (fun l => (FreeMonoid.toList l).length) hmul
              simp only [FreeMonoid.toList_mul, List.length_append, Equiv.apply_symm_apply, hx_len, hy_len] at hlen
              exact hw hlen.symm
          rw [hmul_raw (a + b) a b ha1 hb1 le_rfl g₁ g₂, hmul_raw (a + b) b a hb1 ha1 (by omega) g₂ g₁]
          by_cases hw : w.length = a + b
          · have hw' : w.length = b + a := by omega
            rw [dif_pos hw, dif_pos hw, dif_pos hw']
            have h1 := magnus_gamma_inIdealPow n (a + b) a ha1 g₁.1 g₁.2
            have h2 := magnus_gamma_inIdealPow n (a + b) b hb1 g₂.1 g₂.2
            have hcomm := (TruncAlg.comm_sub_one_lead ha1 hb1 h1 h2).2 ⟨w, le_of_eq hw⟩ hw
            rw [← map_commutatorElement] at hcomm
            rw [hcomm, TruncAlg.sub_apply]
          · have hw' : w.length ≠ b + a := by omega
            rw [dif_neg hw, dif_neg hw, dif_neg hw', sub_self] }

noncomputable def freeLieToGrLie (n : ℕ) :
    FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ GrLie (FreeGroup (Fin n)) :=
  FreeLieAlgebra.lift ℤ fun i =>
    DirectSum.of (GrPiece (FreeGroup (Fin n))) 1 (mkGr 1 ⟨FreeGroup.of i, trivial⟩)

theorem freeLieToGrLie_surjective (n : ℕ) : Function.Surjective (freeLieToGrLie n) := by
  let F := FreeGroup (Fin n)
  let R : LieSubalgebra ℤ (GrLie F) := (freeLieToGrLie n).range
  have hof_deg1 : ∀ g : F, DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨g, trivial⟩) ∈ R := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 =>
      change DirectSum.of (GrPiece F) 1 (mkGr 1 1) ∈ R
      rw [mkGr_one, map_zero]; exact R.zero_mem
    | of i =>
      exact ⟨FreeLieAlgebra.of ℤ i, FreeLieAlgebra.lift_of_apply _ _⟩
    | inv_of i =>
      have hmem : DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨FreeGroup.of i, trivial⟩) ∈ R :=
        ⟨FreeLieAlgebra.of ℤ i, FreeLieAlgebra.lift_of_apply _ _⟩
      have hneg : DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨(FreeGroup.of i)⁻¹, trivial⟩) =
          -(DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨FreeGroup.of i, trivial⟩)) := by
        rw [← map_neg]; rfl
      rw [hneg]; exact R.neg_mem hmem
    | mul a b ha hb =>
      have hmul : DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨a * b, trivial⟩) =
          DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨a, trivial⟩) +
          DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨b, trivial⟩) := by
        rw [← map_add]; rfl
      rw [hmul]; exact R.add_mem ha hb
  have hof_mem : ∀ m : ℕ, ∀ x : GrPiece F m, DirectSum.of (GrPiece F) m x ∈ R := by
    intro m
    induction m with
    | zero =>
      intro x; rw [grPiece_zero_eq_zero x, map_zero]; exact R.zero_mem
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        intro x; rcases x with ⟨q⟩
        induction q using QuotientGroup.induction_on with | H g =>
        exact hof_deg1 g.1
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        intro x; rcases x with ⟨q⟩
        induction q using QuotientGroup.induction_on with | H g =>
        change DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) g) ∈ R
        rcases g with ⟨g, hg⟩
        -- Induction on closure of commutators [gamma m, ⊤]!
        have hmem_succ : ∀ y ∈ Subgroup.closure {g : F | ∃ g₁ ∈ gamma F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g},
            ∀ hy : y ∈ gamma F (m + 1), DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨y, hy⟩) ∈ R := by
          intro y hy_cl
          induction hy_cl using Subgroup.closure_induction with
          | mem y hy =>
            intro hy'
            rcases hy with ⟨a, ha, b, _, rfl⟩
            have h1 : DirectSum.of (GrPiece F) m (mkGr m ⟨a, ha⟩) ∈ R := ih (mkGr m ⟨a, ha⟩)
            have h2 : DirectSum.of (GrPiece F) 1 (mkGr 1 ⟨b, trivial⟩) ∈ R := hof_deg1 b
            have hbr := R.lie_mem h1 h2
            rw [grLie_bracket_of, grPieceBracket_mk] at hbr
            exact hbr
          | one =>
            intro _
            change DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) 1) ∈ R
            rw [mkGr_one, map_zero]; exact R.zero_mem
          | mul a b ha hb iha ihb =>
            intro hab'
            have ha' : a ∈ gamma F (m + 1) := by rw [gamma_succ m hm1]; exact ha
            have hb' : b ∈ gamma F (m + 1) := by rw [gamma_succ m hm1]; exact hb
            have hmul : DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨a * b, hab'⟩) =
                DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨a, ha'⟩) +
                DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨b, hb'⟩) := by
              rw [← map_add]; rfl
            rw [hmul]; exact R.add_mem (iha ha') (ihb hb')
          | inv a ha iha =>
            intro ha_inv'
            have ha' : a ∈ gamma F (m + 1) := by rw [gamma_succ m hm1]; exact ha
            have hneg : DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨a⁻¹, ha_inv'⟩) =
                -(DirectSum.of (GrPiece F) (m + 1) (mkGr (m + 1) ⟨a, ha'⟩)) := by
              rw [← map_neg]; rfl
            rw [hneg]; exact R.neg_mem (iha ha')
        have hg_cl : g ∈ Subgroup.closure {g : F | ∃ g₁ ∈ gamma F m, ∃ g₂ ∈ (⊤ : Subgroup F), ⁅g₁, g₂⁆ = g} := by
          have := hg; rwa [gamma_succ m hm1] at this
        exact hmem_succ g hg_cl hg
  intro y
  have hy : y ∈ R := by
    induction y using DirectSum.induction_on with
    | zero => exact R.zero_mem
    | of m x => exact hof_mem m x
    | add y₁ y₂ h₁ h₂ => exact R.add_mem h₁ h₂
  exact hy

end Part4

namespace Part5

open scoped commutatorElement

private noncomputable local instance (priority := 100) wordAlg5LieRing (n : ℕ) :
    LieRing (Part3.WordAlg n) := LieRing.ofAssociativeRing

lemma grMagnus_comp_freeLieToGrLie (n : ℕ) :
    (Part4.grMagnus n).comp (Part4.freeLieToGrLie n) = Part3.evalWord n := by
  classical
  apply FreeLieAlgebra.hom_ext
  intro i
  change Part4.grMagnus n (Part4.freeLieToGrLie n (FreeLieAlgebra.of ℤ i)) =
    Part3.evalWord n (FreeLieAlgebra.of ℤ i)
  have h1 : Part4.freeLieToGrLie n (FreeLieAlgebra.of ℤ i) =
      DirectSum.of (Part4.GrPiece (FreeGroup (Fin n))) 1
        (Part4.mkGr 1 ⟨FreeGroup.of i, trivial⟩) :=
    FreeLieAlgebra.lift_of_apply _ i
  have h2 : Part3.evalWord n (FreeLieAlgebra.of ℤ i) =
      MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) :=
    FreeLieAlgebra.lift_of_apply _ i
  rw [h1, h2]
  change DirectSum.toAddMonoid (Part4.grMagnusPiece n)
      (DirectSum.of (Part4.GrPiece (FreeGroup (Fin n))) 1
        (Part4.mkGr 1 ⟨FreeGroup.of i, trivial⟩)) =
    MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ)
  rw [DirectSum.toAddMonoid_of, Part4.grMagnusPiece_mk le_rfl]
  apply MonoidAlgebra.ext; ext x
  rw [← FreeMonoid.toList.symm_apply_apply x, Part4.grMagnusRaw_coeff le_rfl]
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hx : FreeMonoid.of i = FreeMonoid.toList.symm (FreeMonoid.toList x)
  · have hlist : FreeMonoid.toList x = [i] := by
      have h := congr_arg FreeMonoid.toList hx
      simpa using h.symm
    have hlen : (FreeMonoid.toList x).length = 1 := by simp [hlist]
    rw [dif_pos hlen, if_pos hx]
    have hval : (Part4.TruncAlg.magnus n 1 (FreeGroup.of i) : Part4.TruncAlg n 1) =
        1 + Part4.TruncAlg.gen i := by
      simp [Part4.TruncAlg.magnus, Part4.TruncAlg.unitOfAug]
    rw [hval, add_sub_cancel_left]
    change (if FreeMonoid.toList x = [i] then (1 : ℤ) else 0) = 1
    rw [if_pos hlist]
  · rw [if_neg hx]
    split_ifs with hlen
    · have hval : (Part4.TruncAlg.magnus n 1 (FreeGroup.of i) : Part4.TruncAlg n 1) =
          1 + Part4.TruncAlg.gen i := by
        simp [Part4.TruncAlg.magnus, Part4.TruncAlg.unitOfAug]
      rw [hval, add_sub_cancel_left]
      change (if FreeMonoid.toList x = [i] then (1 : ℤ) else 0) = 0
      rw [if_neg]
      intro hlist
      apply hx
      apply FreeMonoid.toList.injective
      simp [hlist]
    · rfl

theorem grMagnus_injective (n : ℕ) : Function.Injective (Part4.grMagnus n) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Part4.freeLieToGrLie_surjective n x
  obtain ⟨b, rfl⟩ := Part4.freeLieToGrLie_surjective n y
  have h1 : Part3.evalWord n a = Part3.evalWord n b := by
    rw [← grMagnus_comp_freeLieToGrLie n]; exact hxy
  rw [Part3.evalWord_injective n h1]

lemma grMagnusRaw_eq_zero_iff {n m : ℕ} (hm : 1 ≤ m) {g : FreeGroup (Fin n)}
    (hg : g ∈ Part4.gamma (FreeGroup (Fin n)) m) :
    Part4.grMagnusRaw n m g = 0 ↔ g ∈ Part4.gamma (FreeGroup (Fin n)) (m + 1) := by
  constructor
  · intro h0
    have hgm : Part4.grMagnus n (DirectSum.of (Part4.GrPiece (FreeGroup (Fin n))) m
        (Part4.mkGr m ⟨g, hg⟩)) = Part4.grMagnus n 0 := by
      rw [map_zero]
      change DirectSum.toAddMonoid (Part4.grMagnusPiece n)
        (DirectSum.of (Part4.GrPiece (FreeGroup (Fin n))) m (Part4.mkGr m ⟨g, hg⟩)) = 0
      rw [DirectSum.toAddMonoid_of, Part4.grMagnusPiece_mk hm]
      exact h0
    have hof0 := grMagnus_injective n hgm
    have hmk0 : Part4.mkGr m ⟨g, hg⟩ = 0 :=
      DirectSum.of_injective m (by simpa [map_zero] using hof0)
    rw [← Part4.mkGr_one, Part4.mkGr_eq_iff] at hmk0
    simpa [Subgroup.inv_mem_iff] using hmk0
  · intro hmem
    have hmk0 : Part4.mkGr m ⟨g, hg⟩ = 0 := by
      rw [← Part4.mkGr_one, Part4.mkGr_eq_iff]
      simpa [Subgroup.inv_mem_iff] using hmem
    rw [← Part4.grMagnusPiece_mk hm ⟨g, hg⟩, hmk0, map_zero]

end Part5
end OMA.P_mo_90076

namespace OMA.Mo288986

open OMA.P_mo_90076

theorem magnus_ker_eq_lowerCentralSeries (r k : ℕ) :
    (Part4.TruncAlg.magnus r k).ker = (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries k := by
  ext g
  rw [MonoidHom.mem_ker]
  change Part4.TruncAlg.magnus r k g = 1 ↔ g ∈ Part4.gamma (FreeGroup (Fin r)) (k + 1)
  constructor
  · intro h
    suffices aux : ∀ m ≤ k + 1, g ∈ Part4.gamma (FreeGroup (Fin r)) m from aux _ le_rfl
    intro m
    induction m with
    | zero => simp [Part4.gamma]
    | succ m ih =>
      intro hmk
      by_cases hm : m = 0
      · simp [hm, Part4.gamma]
      have hpos : 1 ≤ m := by omega
      have hg := ih (by omega)
      apply (Part5.grMagnusRaw_eq_zero_iff hpos hg).mp
      ext a
      generalize hw : FreeMonoid.toList a = w
      have ha : FreeMonoid.toList.symm w = a := by rw [← hw, Equiv.symm_apply_apply]
      rw [← ha, Part4.grMagnusRaw_coeff hpos]
      split_ifs with hlen
      · rw [Part4.TruncAlg.sub_apply, Part4.TruncAlg.magnus_restrict (show m ≤ k by omega), h]
        simp [Part4.TruncAlg.one_apply]
      · simp
  · intro hg
    apply Units.ext
    apply Part4.TruncAlg.ext
    intro w
    have hw := Part4.magnus_gamma_inIdealPow r k (k + 1) (by omega) g hg w (by omega)
    simpa [Part4.TruncAlg.sub_apply, sub_eq_zero] using hw
end OMA.Mo288986

open CategoryTheory HomologicalComplex

namespace OMA.Mo288986

open CategoryTheory.Limits

section FilteredExactness

variable {R : Type*} [Ring R]
variable {L M N QL QM QN : Type*}
variable [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [AddCommGroup QL] [Module R QL]
variable [AddCommGroup QM] [Module R QM] [AddCommGroup QN] [Module R QN]

-- Project a cycle to the quotient complex, lift a filling there, and then
-- fill the resulting cycle in the kernel by descending through its filtration.
theorem exact_of_quotient_and_filtered_kernel
    (d : L →ₗ[R] M) (e : M →ₗ[R] N) (he : e.comp d = 0)
    (qd : QL →ₗ[R] QM) (qe : QM →ₗ[R] QN) (hq : Function.Exact qd qe)
    (πL : L →ₗ[R] QL) (πM : M →ₗ[R] QM) (πN : N →ₗ[R] QN)
    (hsurj : Function.Surjective πL) (hd : πM.comp d = qd.comp πL)
    (he' : πN.comp e = qe.comp πM) (F : ℕ → Submodule R M) (m : ℕ)
    (hbot : F 0 = ⊥) (htop : LinearMap.ker πM ≤ F m)
    (hstep : ∀ p < m, ∀ x ∈ F (p + 1), e x = 0 → πM x = 0 →
      ∃ y, πL y = 0 ∧ x - d y ∈ F p) : Function.Exact d e := by
  have hde (y : L) : e (d y) = 0 := LinearMap.congr_fun he y
  have hπd (y : L) : πM (d y) = qd (πL y) := LinearMap.congr_fun hd y
  have hπe (x : M) : πN (e x) = qe (πM x) := LinearMap.congr_fun he' x
  have fill : ∀ p ≤ m, ∀ x ∈ F p, e x = 0 → πM x = 0 → ∃ y, d y = x := by
    intro p
    induction p with
    | zero =>
      intro _ x hx _ _
      rw [hbot, Submodule.mem_bot] at hx
      exact ⟨0, (map_zero d).trans hx.symm⟩
    | succ p ih =>
      intro hp x hx hex hπx
      obtain ⟨y, hπy, hy⟩ := hstep p hp x hx hex hπx
      have hh₁ : e (x - d y) = 0 := by rw [map_sub, hex, hde, sub_zero]
      have hh₂ : πM (x - d y) = 0 := by rw [map_sub, hπx, hπd, hπy, map_zero, sub_zero]
      obtain ⟨z, hz⟩ := ih (Nat.le_of_lt hp) _ hy hh₁ hh₂
      exact ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  intro x
  constructor
  · intro hx
    have hxq : qe (πM x) = 0 := by rw [← hπe, hx, map_zero]
    obtain ⟨a, ha⟩ := (hq (πM x)).mp hxq
    obtain ⟨y, hy⟩ := hsurj a
    have hker : πM (x - d y) = 0 := by rw [map_sub, hπd, hy, ha, sub_self]
    obtain ⟨z, hz⟩ := fill m le_rfl _ (htop hker)
      (by rw [map_sub, hx, hde, sub_zero]) hker
    exact ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  · rintro ⟨y, rfl⟩
    exact hde y

variable {BL BM BN : Type*} [AddCommGroup BL] [Module R BL]
variable [AddCommGroup BM] [Module R BM] [AddCommGroup BN] [Module R BN]

-- Use the differential on one block of the associated graded complex to
-- lower a cycle by one step. The lifts are restricted to the quotient kernel.
end FilteredExactness

section CubicalChains

open Finsupp

section FinitelySupportedExactness

variable {R : Type*} [Ring R] {I A B C : Type*}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C]

theorem exact_finsupp_mapRange (d : A →ₗ[R] B) (e : B →ₗ[R] C)
    (hex : Function.Exact d e) :
    Function.Exact (mapRange.linearMap (α := I) d) (mapRange.linearMap (α := I) e) := by
  classical
  intro x
  constructor
  · intro hx
    have h (i : I) : e (x i) = 0 := by
      simpa using congrArg (fun z : I →₀ C => z i) hx
    choose y hy using fun i => (hex (x i)).mp (h i)
    refine ⟨∑ i ∈ x.support, single i (y i), ?_⟩
    ext i
    by_cases hi : i ∈ x.support
    · rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simpa using hy i
      · intro j _ hj
        simp [hj]
      · exact fun hn => False.elim (hn hi)
    · have hxi : x i = 0 := notMem_support_iff.mp hi
      rw [hxi, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  · rintro ⟨y, rfl⟩
    ext i
    change e (d (y i)) = 0
    exact (hex _).mpr ⟨_, rfl⟩

theorem surjective_finsupp_mapRange (d : A →ₗ[R] B) (hs : Function.Surjective d) :
    Function.Surjective (mapRange.linearMap (α := I) d) :=
  Finsupp.mapRange_surjective d d.map_zero hs

end FinitelySupportedExactness

section IntegralLine

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def lineTranslate : (ℤ →₀ A) ≃ₗ[ℤ] ℤ →₀ A :=
  Finsupp.domLCongr (Equiv.addRight (1 : ℤ))

noncomputable def lineDifference : (ℤ →₀ A) →ₗ[ℤ] ℤ →₀ A :=
  lineTranslate.toLinearMap - LinearMap.id

noncomputable def lineSum : (ℤ →₀ A) →ₗ[ℤ] A :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

theorem lineDifference_single (i : ℤ) (a : A) :
    lineDifference (single i a) = single (i + 1) a - single i a := by
  simp [lineDifference, lineTranslate]

theorem lineSum_single (i : ℤ) (a : A) : lineSum (single i a) = a := by
  simp [lineSum]

theorem lineDifference_natural (f : A →ₗ[ℤ] B) (x : ℤ →₀ A) :
    Finsupp.mapRange.linearMap f (lineDifference x) =
      lineDifference (Finsupp.mapRange.linearMap f x) := by
  change ((Finsupp.mapRange.linearMap f).comp lineDifference) x =
    (lineDifference.comp (Finsupp.mapRange.linearMap f)) x
  congr 1
  apply Finsupp.lhom_ext
  intro i a
  have hs (j : ℤ) : Finsupp.mapRange.linearMap f (single j a) = single j (f a) :=
    Finsupp.mapRange_single (hf := f.map_zero)
  simp only [LinearMap.comp_apply, lineDifference_single, map_sub, hs]

theorem lineDifference_injective : Function.Injective (lineDifference (A := A)) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  have hs : x.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hn (Finsupp.support_eq_empty.mp h))
  let j := x.support.max' hs
  have hmem : j ∈ x.support := Finset.max'_mem _ _
  have hj : x (j + 1) = 0 := Finsupp.notMem_support_iff.mp fun h => by
    have hle := Finset.le_max' _ _ h
    change j + 1 ≤ j at hle
    omega
  have hzero := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (j + 1)
  change lineTranslate x (j + 1) - x (j + 1) = 0 at hzero
  have htr : lineTranslate x (j + 1) = x j := by simp [lineTranslate]
  rw [htr, hj, sub_zero] at hzero
  exact Finsupp.mem_support_iff.mp hmem hzero

private noncomputable def linePath (i : ℤ) (a : A) : ℤ →₀ A :=
  if 0 ≤ i then ∑ k ∈ Finset.Ico 0 i, single k a else
    -(∑ k ∈ Finset.Ico i 0, single k a)

private theorem lineDifference_interval (l u : ℤ) (h : l ≤ u) (a : A) :
    lineDifference (∑ k ∈ Finset.Ico l u, single k a) = single u a - single l a := by
  obtain ⟨n, hn⟩ := Int.le.dest h
  subst u
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (z : ℤ) (hz : l ≤ z) : insert z (Finset.Ico l z) = Finset.Ico l (z + 1) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [Int.natCast_succ, ← add_assoc, ← hstep _ (by omega),
      Finset.sum_insert (by simp), map_add, ih, lineDifference_single]
    abel

private theorem lineDifference_linePath (i : ℤ) (a : A) :
    lineDifference (linePath i a) = single i a - single 0 a := by
  unfold linePath
  split_ifs with h
  · exact lineDifference_interval 0 i h a
  · rw [map_neg, lineDifference_interval i 0 (by omega), neg_sub]

theorem exact_lineDifference_lineSum : Function.Exact (lineDifference (A := A)) lineSum := by
  have hsum : lineSum.comp (lineDifference (A := A)) = 0 := by
    apply Finsupp.lhom_ext
    intro i a
    simp [lineDifference_single, lineSum_single]
  intro x
  constructor
  · intro hx
    have hpath (z : ℤ →₀ A) :
        ∃ y, lineDifference y = z - single 0 (lineSum z) := by
      classical
      induction z using Finsupp.induction with
      | zero => exact ⟨0, by simp⟩
      | single_add i a z _ _ ih =>
        obtain ⟨y, hy⟩ := ih
        use linePath i a + y
        rw [map_add, lineDifference_linePath, hy, map_add, lineSum_single, single_add]
        abel
    obtain ⟨y, hy⟩ := hpath x
    exact ⟨y, by simpa [hx] using hy⟩
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun hsum y

end IntegralLine

section AddingAxis

private abbrev Line (A : Type*) [AddCommGroup A] := ℤ →₀ A

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

private noncomputable abbrev alongLine (d : A →ₗ[ℤ] B) : Line A →ₗ[ℤ] Line B :=
  Finsupp.mapRange.linearMap d

private noncomputable def lineConeFirst (d : A →ₗ[ℤ] B) : Line A × Line B →ₗ[ℤ] Line B :=
  (alongLine d).comp (LinearMap.fst _ _ _) + lineDifference.comp (LinearMap.snd _ _ _)

private noncomputable def lineCone (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) :
    Line A × Line B →ₗ[ℤ] Line B × Line C :=
  (lineConeFirst d).prod (-(alongLine e).comp (LinearMap.snd _ _ _))

@[simp] private theorem lineConeFirst_apply (d : A →ₗ[ℤ] B) (x : Line A × Line B) :
    lineConeFirst d x = alongLine d x.1 + lineDifference x.2 := rfl

@[simp] private theorem lineCone_apply (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (x : Line A × Line B) :
    lineCone d e x = (alongLine d x.1 + lineDifference x.2, -alongLine e x.2) := rfl

private theorem fill_lineCone (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (hde : Function.Exact d e)
    {x : Line B} {y : Line C} (h : alongLine e x + lineDifference y = 0) {v : Line B}
    (hv : alongLine e v = -y) : ∃ u, lineCone d e (u, v) = (x, y) := by
  have hvx : alongLine e (x - lineDifference v) = 0 := by
    rw [map_sub, lineDifference_natural, hv, map_neg, sub_neg_eq_add, h]
  obtain ⟨u, hu⟩ := (exact_finsupp_mapRange d e hde (x - lineDifference v)).mp hvx
  exact ⟨u, by simp only [lineCone_apply, hu, sub_add_cancel, hv, neg_neg]⟩

private theorem lineCone_exact (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (f : C →ₗ[ℤ] D)
    (hde : Function.Exact d e) (hef : Function.Exact e f) :
    Function.Exact (lineCone d e) (lineCone e f) := by
  have hde' := exact_finsupp_mapRange (I := ℤ) d e hde
  have hef' := exact_finsupp_mapRange (I := ℤ) e f hef
  rintro ⟨x, y⟩
  constructor
  · intro h
    simp only [lineCone_apply, Prod.mk_eq_zero, neg_eq_zero] at h
    obtain ⟨v, hv⟩ := (hef' (-y)).mp (by rw [map_neg, h.2, neg_zero])
    obtain ⟨u, hu⟩ := fill_lineCone d e hde h.1 hv
    exact ⟨(u, v), hu⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have h₁ : alongLine e (alongLine d u) = 0 := (hde' _).mpr ⟨u, rfl⟩
    have h₂ : alongLine f (alongLine e v) = 0 := (hef' _).mpr ⟨v, rfl⟩
    rw [← h]
    simp only [lineCone_apply, map_add, h₁, zero_add, lineDifference_natural, map_neg, h₂,
      add_neg_cancel, neg_zero, Prod.zero_eq_mk]

private theorem lineCone_exact_one (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (ε : C →ₗ[ℤ] ℤ)
    (hde : Function.Exact d e) (heε : Function.Exact e ε) :
    Function.Exact (lineCone d e) (lineConeFirst e) := by
  have hde' := exact_finsupp_mapRange (I := ℤ) d e hde
  have heε' := exact_finsupp_mapRange (I := ℤ) e ε heε
  rintro ⟨x, y⟩
  constructor
  · intro h
    change alongLine e x + lineDifference y = 0 at h
    have hz : alongLine ε (alongLine e x) = 0 := (heε' _).mpr ⟨x, rfl⟩
    have hy := congrArg (alongLine ε) h
    rw [map_add, hz, zero_add, lineDifference_natural, map_zero] at hy
    have hεy : alongLine ε y = 0 := lineDifference_injective (hy.trans (map_zero _).symm)
    obtain ⟨v, hv⟩ := (heε' (-y)).mp (by rw [map_neg, hεy, neg_zero])
    obtain ⟨u, hu⟩ := fill_lineCone d e hde h hv
    exact ⟨(u, v), hu⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have hz : alongLine e (alongLine d u) = 0 := (hde' _).mpr ⟨u, rfl⟩
    rw [← h]
    simp only [lineCone_apply, lineConeFirst_apply, map_add, hz, zero_add, lineDifference_natural,
      map_neg, add_neg_cancel]

private noncomputable def lineAugmentation (ε : B →ₗ[ℤ] ℤ) : Line B →ₗ[ℤ] ℤ :=
  lineSum.comp (alongLine ε)

private theorem lineCone_exact_zero (d : A →ₗ[ℤ] B) (ε : B →ₗ[ℤ] ℤ)
    (hex : Function.Exact d ε) (hs : Function.Surjective ε) :
    Function.Exact (lineConeFirst d) (lineAugmentation ε) := by
  have he := exact_finsupp_mapRange (I := ℤ) d ε hex
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (exact_lineDifference_lineSum (alongLine ε x)).mp hx
    obtain ⟨y, hy⟩ := surjective_finsupp_mapRange (I := ℤ) ε hs w
    have hε : alongLine ε (x - lineDifference y) = 0 := by
      rw [map_sub, lineDifference_natural, hy, hw, sub_self]
    obtain ⟨u, hu⟩ := (he _).mp hε
    exact ⟨(u, y), by simp only [lineConeFirst_apply, hu, sub_add_cancel]⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    have hz : alongLine ε (alongLine d u) = 0 := (he _).mpr ⟨u, rfl⟩
    change lineSum (alongLine ε (alongLine d u + lineDifference v)) = 0
    rw [map_add, hz, zero_add, lineDifference_natural]
    exact (exact_lineDifference_lineSum _).mpr ⟨_, rfl⟩

end AddingAxis

section CubicalResolution

structure ExactIntResolution where
  term : ℕ → AddCommGrpCat
  differential (n : ℕ) : term (n + 1) →ₗ[ℤ] term n
  augmentation : term 0 →ₗ[ℤ] ℤ
  exact_differential (n : ℕ) : Function.Exact (differential (n + 1)) (differential n)
  exact_augmentation : Function.Exact (differential 0) augmentation
  surjective_augmentation : Function.Surjective augmentation

private noncomputable def cubeBase : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of ℤ
  | _ + 1 => AddCommGrpCat.of (Fin 0 →₀ ℤ)

private noncomputable def pointResolution : ExactIntResolution where
  term := cubeBase
  differential _ := 0
  augmentation := LinearMap.id
  exact_differential _ x := by
    constructor
    · intro _
      exact ⟨0, Subsingleton.elim _ (show (Fin 0 →₀ ℤ) from x)⟩
    · intro _
      rfl
  exact_augmentation x := by
    constructor
    · intro hx
      exact ⟨0, hx.symm⟩
    · rintro ⟨y, rfl⟩
      rfl
  surjective_augmentation := Function.surjective_id

private noncomputable def axisTerm (Q : ExactIntResolution) : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of (Line (Q.term 0))
  | n + 1 => AddCommGrpCat.of (Line (Q.term (n + 1)) × Line (Q.term n))

private noncomputable def axisDifferential (Q : ExactIntResolution) :
    ∀ n, axisTerm Q (n + 1) →ₗ[ℤ] axisTerm Q n
  | 0 => lineConeFirst (Q.differential 0)
  | n + 1 => lineCone (Q.differential (n + 1)) (Q.differential n)

private noncomputable def addAxis (Q : ExactIntResolution) : ExactIntResolution where
  term := axisTerm Q
  differential := axisDifferential Q
  augmentation := lineAugmentation Q.augmentation
  exact_differential
    | 0 => lineCone_exact_one _ _ _ (Q.exact_differential 0) Q.exact_augmentation
    | n + 1 => lineCone_exact _ _ _ (Q.exact_differential (n + 1)) (Q.exact_differential n)
  exact_augmentation := lineCone_exact_zero _ _ Q.exact_augmentation Q.surjective_augmentation
  surjective_augmentation a := by
    obtain ⟨b, hb⟩ := Q.surjective_augmentation a
    refine ⟨single (0 : ℤ) b, ?_⟩
    change lineSum (alongLine Q.augmentation (single 0 b)) = a
    have hs : alongLine Q.augmentation (single 0 b) = single 0 a :=
      (Finsupp.mapRange_single (hf := Q.augmentation.map_zero)).trans (congrArg (single 0) hb)
    rw [hs, lineSum_single]

noncomputable def cubicalResolution : ℕ → ExactIntResolution
  | 0 => pointResolution
  | k + 1 => addAxis (cubicalResolution k)

-- The basis of cells distinguishes cells lying in a slice from cells with
-- their first axis oriented along the extra copy of the integer line.
def CubicalIndex : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _ + 1 => Fin 0
  | k + 1, 0 => ℤ × CubicalIndex k 0
  | k + 1, n + 1 => (ℤ × CubicalIndex k (n + 1)) ⊕ (ℤ × CubicalIndex k n)

private noncomputable def lineBasisEquiv {I : Type} {A : Type} [AddCommGroup A]
    (e : (I →₀ ℤ) ≃ₗ[ℤ] A) : (ℤ × I →₀ ℤ) ≃ₗ[ℤ] Line A :=
  (Finsupp.curryLinearEquiv ℤ).trans (Finsupp.mapRange.linearEquiv e)

noncomputable def cubicalBasisEquiv : ∀ k n,
    (CubicalIndex k n →₀ ℤ) ≃ₗ[ℤ] (cubicalResolution k).term n
  | 0, 0 => Finsupp.uniqueLinearEquiv ℤ ℤ (α := PUnit) PUnit.unit
  | 0, _ + 1 => LinearEquiv.refl _ _
  | k + 1, 0 => lineBasisEquiv (cubicalBasisEquiv k 0)
  | k + 1, n + 1 => (Finsupp.sumFinsuppLEquivProdFinsupp ℤ).trans
    ((lineBasisEquiv (cubicalBasisEquiv k (n + 1))).prodCongr (lineBasisEquiv (cubicalBasisEquiv k n)))

noncomputable def cubicalCell (k n : ℕ) (c : CubicalIndex k n) : (cubicalResolution k).term n :=
  cubicalBasisEquiv k n (Finsupp.single c 1)

private theorem lineBasisEquiv_single {I A : Type} [AddCommGroup A]
    (e : (I →₀ ℤ) ≃ₗ[ℤ] A) (j : ℤ) (i : I) (a : ℤ) :
    lineBasisEquiv e (Finsupp.single (j, i) a) = Finsupp.single j (e (Finsupp.single i a)) := by
  simp only [lineBasisEquiv, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_apply,
    Finsupp.curry_single]
  exact Finsupp.mapRange_single (hf := e.map_zero)

theorem cubicalCell_slice_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 0) :
    (show Line ((cubicalResolution k).term 0) from cubicalCell (k + 1) 0 (j, i)) =
      Finsupp.single j (cubicalCell k 0 i) :=
  lineBasisEquiv_single _ _ _ _

theorem cubicalCell_slice_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 1)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n)
      from cubicalCell (k + 1) (n + 1) (Sum.inl (j, i))) =
      (Finsupp.single j (cubicalCell k (n + 1) i), 0) := by
  change ((lineBasisEquiv _).prodCongr (lineBasisEquiv _))
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inl (j, i)) 1)) = _
  have hs : Finsupp.sumFinsuppLEquivProdFinsupp (β := ℤ × CubicalIndex k n) ℤ
      (Finsupp.single (Sum.inl (j, i)) (1 : ℤ)) = (Finsupp.single (j, i) 1, 0) := by
    apply Prod.ext <;> ext x <;> simp
  rw [hs]
  exact Prod.ext (lineBasisEquiv_single _ _ _ _)
    (lineBasisEquiv (cubicalBasisEquiv k n)).map_zero

theorem cubicalCell_axis (k n : ℕ) (j : ℤ) (i : CubicalIndex k n) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n)
      from cubicalCell (k + 1) (n + 1) (Sum.inr (j, i))) =
      (0, Finsupp.single j (cubicalCell k n i)) := by
  change ((lineBasisEquiv _).prodCongr (lineBasisEquiv _))
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inr (j, i)) 1)) = _
  have hs : Finsupp.sumFinsuppLEquivProdFinsupp (α := ℤ × CubicalIndex k (n + 1)) ℤ
      (Finsupp.single (Sum.inr (j, i)) (1 : ℤ)) = (0, Finsupp.single (j, i) 1) := by
    apply Prod.ext <;> ext x <;> simp
  rw [hs]
  exact Prod.ext (lineBasisEquiv (cubicalBasisEquiv k (n + 1))).map_zero
    (lineBasisEquiv_single _ _ _ _)

private theorem alongLine_single {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (d : A →ₗ[ℤ] B) (j : ℤ) (a : A) : alongLine d (Finsupp.single j a) = Finsupp.single j (d a) :=
  Finsupp.mapRange_single (hf := d.map_zero)

theorem cubicalAugmentation_cell (k : ℕ) (i : CubicalIndex k 0) :
    (cubicalResolution k).augmentation (cubicalCell k 0 i) = 1 := by
  induction k with
  | zero =>
    obtain ⟨⟩ := (show PUnit from i)
    change (Finsupp.single PUnit.unit (1 : ℤ)) PUnit.unit = 1
    exact Finsupp.single_eq_same
  | succ k ih =>
    obtain ⟨j, i⟩ := (show ℤ × CubicalIndex k 0 from i)
    change lineAugmentation (cubicalResolution k).augmentation (cubicalCell (k + 1) 0 (j, i)) = 1
    calc
      _ = lineAugmentation (cubicalResolution k).augmentation (single j (cubicalCell k 0 i)) :=
        congrArg (lineAugmentation (cubicalResolution k).augmentation) (cubicalCell_slice_zero k j i)
      _ = 1 := by
        rw [lineAugmentation, LinearMap.comp_apply, alongLine_single, lineSum_single]
        exact ih i

theorem cubicalDifferential_slice_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 1) :
    (show Line ((cubicalResolution k).term 0) from
      (cubicalResolution (k + 1)).differential 0 (cubicalCell (k + 1) 1 (Sum.inl (j, i)))) =
      Finsupp.single j ((cubicalResolution k).differential 0 (cubicalCell k 1 i)) := by
  let d := (cubicalResolution k).differential 0
  calc
    _ = lineConeFirst d (single j (cubicalCell k 1 i), 0) :=
      congrArg (lineConeFirst d) (cubicalCell_slice_succ k 0 j i)
    _ = _ := by rw [lineConeFirst_apply, map_zero, add_zero, alongLine_single]

theorem cubicalDifferential_axis_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 0) :
    (show Line ((cubicalResolution k).term 0) from
      (cubicalResolution (k + 1)).differential 0 (cubicalCell (k + 1) 1 (Sum.inr (j, i)))) =
      cubicalCell (k + 1) 0 (j + 1, i) - cubicalCell (k + 1) 0 (j, i) := by
  let d := (cubicalResolution k).differential 0
  calc
    _ = lineConeFirst d (0, single j (cubicalCell k 0 i)) :=
      congrArg (lineConeFirst d) (cubicalCell_axis k 0 j i)
    _ = single (j + 1) (cubicalCell k 0 i) - single j (cubicalCell k 0 i) := by
      rw [lineConeFirst_apply, map_zero, zero_add, lineDifference_single]
    _ = _ := (congrArg₂ (· - ·) (cubicalCell_slice_zero k (j + 1) i) (cubicalCell_slice_zero k j i)).symm

theorem cubicalDifferential_slice_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 2)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n) from
      (cubicalResolution (k + 1)).differential (n + 1)
        (cubicalCell (k + 1) (n + 2) (Sum.inl (j, i)))) =
      (Finsupp.single j ((cubicalResolution k).differential (n + 1) (cubicalCell k (n + 2) i)), 0) := by
  let d := lineCone ((cubicalResolution k).differential (n + 1)) ((cubicalResolution k).differential n)
  calc
    _ = d (single j (cubicalCell k (n + 2) i), 0) :=
      congrArg d (cubicalCell_slice_succ k (n + 1) j i)
    _ = _ := by simp only [d, lineCone_apply, alongLine_single, map_zero, add_zero, neg_zero]

theorem cubicalDifferential_axis_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 1)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n) from
      (cubicalResolution (k + 1)).differential (n + 1)
        (cubicalCell (k + 1) (n + 2) (Sum.inr (j, i)))) =
      (Finsupp.single (j + 1) (cubicalCell k (n + 1) i) - Finsupp.single j (cubicalCell k (n + 1) i),
        -Finsupp.single j ((cubicalResolution k).differential n (cubicalCell k (n + 1) i))) := by
  let d := lineCone ((cubicalResolution k).differential (n + 1)) ((cubicalResolution k).differential n)
  calc
    _ = d (0, single j (cubicalCell k (n + 1) i)) :=
      congrArg d (cubicalCell_axis k (n + 1) j i)
    _ = _ := by simp only [d, lineCone_apply, alongLine_single, map_zero, zero_add, lineDifference_single]

end CubicalResolution

end CubicalChains

universe v u

section ExactAugmentation

variable {C : Type u} [Category.{v} C] [Abelian C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/mo-300462.lean#L2910-L2945

noncomputable def resolutionOfExactAugmentation {X : C} (P : ℕ → C)
    (projective : ∀ n, Projective (P n)) (d : ∀ n, P (n + 1) ⟶ P n)
    (w : ∀ n, d (n + 1) ≫ d n = 0)
    (exactAt : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (w n)).Exact)
    (e : P 0 ⟶ X) [Epi e] (we : d 0 ≫ e = 0)
    (he : (ShortComplex.mk (d 0) e we).Exact) : ProjectiveResolution X where
  complex := ChainComplex.of P d w
  projective := projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨e,
    (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨he, ‹Epi e›⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 (P 1) ≫ d 0 = ChainComplex.of.d P d (0 + 1) 0 ≫ 𝟙 (P 0)
            rw [Category.id_comp, Category.comp_id]
            exact (ChainComplex.of_d P d (0 : ℕ)).symm)
          (by
            have hp : (ChainComplex.of P d w).d 1 0 ≫ e = 0 :=
              (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we
            change 𝟙 (P 0) ≫ e =
              ((ChainComplex.toSingle₀Equiv (ChainComplex.of P d w) X).symm ⟨e, hp⟩).f 0 ≫ 𝟙 X
            rw [Category.id_comp]
            exact (Category.comp_id e).symm.trans
              (congrArg (fun g : P 0 ⟶ X => g ≫ 𝟙 X)
                (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := ChainComplex.of P d w) (X := X) e hp).symm))

      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
        simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.of_d]
        exact exactAt n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end ExactAugmentation

section ResolutionPrefix

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/mo-300462.lean#L4488-L4500
private noncomputable def resolutionTail (T : Arrow C) : ℕ → Arrow C
  | 0 => T
  | n + 1 => Arrow.mk (Projective.d (resolutionTail T n).hom)

variable (P : Fin 6 → C) (d : ∀ i : Fin 5, P i.succ ⟶ P i.castSucc)

private noncomputable def resolutionTerm : ℕ → C
  | 0 => P 0
  | 1 => P 1
  | 2 => P 2
  | 3 => P 3
  | n + 4 => (resolutionTail (Arrow.mk (d 4)) n).right

private noncomputable def resolutionDifferential :
    ∀ n, resolutionTerm P d (n + 1) ⟶ resolutionTerm P d n
  | 0 => d 0
  | 1 => d 1
  | 2 => d 2
  | 3 => d 3
  | n + 4 => (resolutionTail (Arrow.mk (d 4)) n).hom

variable (hsq : ∀ i : Fin 4, d i.succ ≫ d i.castSucc = 0)

include hsq in
private theorem resolutionDifferential_sq : ∀ n,
    resolutionDifferential P d (n + 1) ≫ resolutionDifferential P d n = 0
  | 0 => hsq 0
  | 1 => hsq 1
  | 2 => hsq 2
  | 3 => hsq 3
  | n + 4 => by
    let f := (resolutionTail (Arrow.mk (d 4)) n).hom
    change (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0
    rw [Category.assoc, kernel.condition, comp_zero]

noncomputable def extendSixTermResolution {X : C} (hp : ∀ i, Projective (P i))
    (hex : ∀ i : Fin 4, (ShortComplex.mk (d i.succ) (d i.castSucc) (hsq i)).Exact)
    (e : P 0 ⟶ X) [Epi e] (he : d 0 ≫ e = 0)
    (hex₀ : (ShortComplex.mk (d 0) e he).Exact) : ProjectiveResolution X := by
  refine @resolutionOfExactAugmentation C _ _ X (resolutionTerm P d) ?_ (resolutionDifferential P d)
    (resolutionDifferential_sq P d hsq) ?_ e ‹Epi e› he hex₀
  · intro n
    match n with
    | 0 => exact hp 0
    | 1 => exact hp 1
    | 2 => exact hp 2
    | 3 => exact hp 3
    | 4 => exact hp 4
    | 5 => exact hp 5
    | k + 6 => exact Projective.projective_over _
  · intro n
    match n with
    | 0 => exact hex 0
    | 1 => exact hex 1
    | 2 => exact hex 2
    | 3 => exact hex 3
    | k + 4 => exact exact_d_f (resolutionTail (Arrow.mk (d 4)) k).hom

end ResolutionPrefix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-157395.lean#L5713-L5724
private theorem homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

theorem homology_has_order_two (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next n))]
    (z : K.X n) (w : K.X (n + 1)) (hz : K.d (n + 1) n w = 2 • z)
    (f : K.X n →ₗ[ℤ] ZMod 2) (hf : ∀ y, f (K.d (n + 1) n y) = 0)
    (hfz : f z ≠ 0) : ∃ x : K.homology n, x ≠ 0 ∧ 2 • x = 0 := by
  let j := (ComplexShape.down ℕ).next n
  have hcycle : K.d n j z = 0 := by
    apply nsmul_right_injective (n := 2) (by decide)
    change 2 • K.d n j z = 2 • (0 : K.X j)
    rw [← map_nsmul, nsmul_zero, ← hz, ← ModuleCat.comp_apply, K.d_comp_d]
    rfl
  let c : K.cycles n := K.cyclesMk z j rfl hcycle
  have hc : K.iCycles n c = z := K.i_cyclesMk z j rfl hcycle
  refine ⟨K.homologyπ n c, ?_, ?_⟩
  · intro hzero
    obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff K n c).mp hzero
    exact hfz (by rw [← hc, ← hy, hf])
  · rw [← map_nsmul, homologyπ_eq_zero_iff]
    exact ⟨w, by rw [map_nsmul, hc, hz]⟩

theorem groupHomology_has_order_two_of_resolution {G : Type} [Group G]
    (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ)
    (h : ∃ x : (P.complex.coinvariantsTensorObj (Rep.trivial ℤ G ℤ)).homology n,
      x ≠ 0 ∧ 2 • x = 0) :
    ∃ x : groupHomology (Rep.trivial ℤ G ℤ) n, x ≠ 0 ∧ 2 • x = 0 := by
  classical
  let e := groupHomologyIso (Rep.trivial ℤ G ℤ) n P
  obtain ⟨x, hx, hx2⟩ := h
  refine ⟨e.inv x, ?_, by rw [← map_nsmul, hx2, map_zero]⟩
  intro hzero
  have hi := (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  apply hx
  apply hi
  rw [hzero, map_zero]

theorem groupHomology_has_order_two_of_boundary_matrix {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    {n : ℕ} (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) :
    let K := P.complex.coinvariantsTensorObj (Rep.trivial ℤ G ℤ)
    ∀ [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next n))]
      (e₀ : K.X n ≃ₗ[ℤ] V) (e₁ : K.X (n + 1) ≃ₗ[ℤ] W)
      (d : W →ₗ[ℤ] V), (∀ a, e₀ (K.d (n + 1) n a) = d (e₁ a)) →
      ∀ (z : V) (w : W), d w = 2 • z →
      ∀ (f : V →ₗ[ℤ] ZMod 2), (∀ a, f (d a) = 0) → f z ≠ 0 →
      ∃ x : groupHomology (Rep.trivial ℤ G ℤ) n, x ≠ 0 ∧ 2 • x = 0 := by
  intro K hfree e₀ e₁ d hd z w hw f hf hfz
  apply groupHomology_has_order_two_of_resolution P n
  refine homology_has_order_two K n (e₀.symm z) (e₁.symm w) ?_ (f.comp e₀.toLinearMap) ?_ ?_
  · apply e₀.injective
    rw [hd, e₁.apply_symm_apply, map_nsmul, e₀.apply_symm_apply, hw]
  · intro a
    change f (e₀ (K.d (n + 1) n a)) = 0
    rw [hd, hf]
  · change f (e₀ (e₀.symm z)) ≠ 0
    rwa [e₀.apply_symm_apply]

section Augmentation

open Finsupp Representation MonoidAlgebra

noncomputable def sumGroupRing {G : Type*} [Group G] : MonoidAlgebra ℤ G →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun _ : G => (1 : ℤ)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

noncomputable def augmentRows {G I : Type} [Group G] :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I →₀ ℤ) :=
  Finsupp.mapRange.linearMap sumGroupRing

private abbrev A (G : Type) [Group G] := Rep.trivial ℤ G ℤ

open TensorProduct in
theorem coinvariants_augmented_column {G I : Type} [Group G] [DecidableEq I]
    (v : I →₀ MonoidAlgebra ℤ G) :
    Rep.coinvariantsTensorFreeLEquiv (A G) I
      (Coinvariants.mk _ ((1 : A G) ⊗ₜ[ℤ] v)) = augmentRows v := by
  let left : (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I →₀ ℤ) :=
    (Rep.coinvariantsTensorFreeLEquiv (A G) I).toLinearMap.comp
      (Rep.coinvariantsTensorMk (A G) (Rep.free ℤ G I) (1 : A G))
  change left v = _
  suffices h : left = augmentRows from LinearMap.congr_fun h v
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro r
  calc
    _ = Finsupp.single i (r • (A G).ρ g⁻¹ 1) :=
      Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single (A G) (1 : A G) i g r
    _ = _ := by simp [augmentRows, sumGroupRing, A]

open TensorProduct in
theorem coinvariantsTensor_map_mk {k G : Type} [CommRing k] [Group G] {A' B C : Rep k G}
    (f : B ⟶ C) (a : A') (b : B) :
    ((Rep.coinvariantsTensor k G).obj A').map f (Rep.coinvariantsTensorMk A' B a b) =
      Rep.coinvariantsTensorMk A' C a (f.hom b) := by
  change Coinvariants.mk _ (TensorProduct.map LinearMap.id f.hom.toLinearMap (a ⊗ₜ[k] b)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem coinvariants_freeLift_eq {G I J : Type} [Group G] [DecidableEq I] [DecidableEq J]
    (v : I → J →₀ MonoidAlgebra ℤ G) (x : I →₀ ℤ) :
    Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        ((Rep.coinvariantsTensorFreeLEquiv (A G) I).symm x)) =
    Finsupp.linearCombination ℤ (fun i => augmentRows (v i)) x := by
  let left : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ) :=
    (Rep.coinvariantsTensorFreeLEquiv (A G) J).toLinearMap.comp
      ((((Rep.coinvariantsTensor ℤ G).obj (A G)).map
        (Rep.freeLift ℤ G (Rep.free ℤ G J) v)).hom.comp
        (Rep.coinvariantsTensorFreeLEquiv (A G) I).symm.toLinearMap)
  change left x = _
  suffices h : left = Finsupp.linearCombination ℤ (fun i => augmentRows (v i)) from
    LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro i r
  rw [show Finsupp.single i r = r • Finsupp.single i (1 : ℤ) by simp]
  rw [map_smul, map_smul]
  congr 1
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        ((Rep.coinvariantsTensorFreeLEquiv (A G) I).symm (Finsupp.single i 1))) = _
  rw [Rep.coinvariantsTensorFreeLEquiv_symm_apply, Rep.finsuppToCoinvariantsTensorFree_single]
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        (Rep.coinvariantsTensorMk (A G) (Rep.free ℤ G I) 1 (Finsupp.single i (MonoidAlgebra.single 1 1)))) = _
  rw [coinvariantsTensor_map_mk, Finsupp.linearCombination_single, one_smul]
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (Coinvariants.mk _ ((1 : A G) ⊗ₜ[ℤ]
        (Representation.freeLift (Rep.free ℤ G J).ρ v (Finsupp.single i (MonoidAlgebra.single 1 1))))) = _
  simpa only [Representation.freeLift_single_single, map_one, Module.End.one_apply, one_smul]
    using coinvariants_augmented_column (v i)

end Augmentation

section GroupExtensions

variable {G Q : Type*} [Group G] [Group Q]

-- The coordinates on each fiber use the left-translate convention of
-- MonoidHom.fiberEquivKer. Right multiplication by the kernel stays in the fiber.
def cosetCoordinates (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) :
    G ≃ Q × π.ker where
  toFun g := (π g, ⟨(s (π g))⁻¹ * g, by simp [MonoidHom.mem_ker, hs (π g)]⟩)
  invFun q := s q.1 * q.2.val
  left_inv g := by simp
  right_inv := by
    rintro ⟨q, g⟩
    have hg : π (g : G) = 1 := g.property
    refine Prod.ext (by simp [hs q, hg]) (Subtype.ext ?_)
    change (s (π (s q * (g : G))))⁻¹ * (s q * (g : G)) = g.val
    simp [hs q, hg]

theorem cosetCoordinates_mul_kernel (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (g : G) (k : π.ker) :
    cosetCoordinates π s hs (g * k.val) = (π g, (cosetCoordinates π s hs g).2 * k) := by
  have hk : π k.val = 1 := k.property
  refine Prod.ext (by simp [cosetCoordinates, hk]) (Subtype.ext ?_)
  change (s (π (g * k.val)))⁻¹ * (g * k.val) = ((s (π g))⁻¹ * g) * k.val
  simp [hk, mul_assoc]

noncomputable def groupRingCosetEquiv (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) :
    MonoidAlgebra ℤ G ≃ₗ[ℤ] Q →₀ MonoidAlgebra ℤ π.ker :=
  (MonoidAlgebra.coeffLinearEquiv ℤ).trans
    ((Finsupp.domLCongr (cosetCoordinates π s hs)).trans
      ((Finsupp.curryLinearEquiv ℤ).trans
        (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm)))

theorem groupRingCosetEquiv_single (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (g : G) (a : ℤ) : groupRingCosetEquiv π s hs (MonoidAlgebra.single g a) =
      Finsupp.single (π g) (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a) := by
  let e : (π.ker →₀ ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ π.ker := (MonoidAlgebra.coeffLinearEquiv ℤ).symm
  simp only [groupRingCosetEquiv, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.domLCongr_single, Finsupp.curryLinearEquiv_apply,
    Finsupp.curry_single]
  exact Finsupp.mapRange_single (hf := e.map_zero)

set_option maxHeartbeats 500000 in
theorem sumGroupRing_single {H : Type*} [Group H] (g : H) (a : ℤ) :
    sumGroupRing (MonoidAlgebra.single g a) = a := by
  simp [sumGroupRing]

end GroupExtensions

section NilpotentQuotients

open S_mo_288986
open scoped commutatorElement

private abbrev lower (r k : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries k

abbrev freeNilpotentMk (r k : ℕ) : FreeGroup (Fin r) →* FreeNilpotent r k :=
  QuotientGroup.mk' (lower r k)

def freeNilpotentProjection (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    FreeNilpotent r b →* FreeNilpotent r a :=
  QuotientGroup.map (lower r b) (lower r a) (MonoidHom.id _)
    (Subgroup.lowerCentralSeries_antitone _ h)

@[simp] theorem freeNilpotentProjection_mk (r : ℕ) {a b : ℕ} (h : a ≤ b) (g : FreeGroup (Fin r)) :
    freeNilpotentProjection r h (freeNilpotentMk r b g) = freeNilpotentMk r a g := rfl

theorem freeNilpotentProjection_surjective (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    Function.Surjective (freeNilpotentProjection r h) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lower r a) q
  exact ⟨freeNilpotentMk r b g, rfl⟩

theorem freeNilpotentProjection_ker (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    (freeNilpotentProjection r h).ker =
      (⊤ : Subgroup (FreeNilpotent r b)).lowerCentralSeries a := by
  have hmap : (lower r a).map (freeNilpotentMk r b) =
      (⊤ : Subgroup (FreeNilpotent r b)).lowerCentralSeries a := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  rw [← hmap]
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lower r b) q
  constructor
  · intro hg
    exact ⟨g, (QuotientGroup.eq_one_iff g).mp hg, rfl⟩
  · rintro ⟨x, hx, hxg⟩
    rw [← hxg, MonoidHom.mem_ker, freeNilpotentProjection_mk]
    exact (QuotientGroup.eq_one_iff x).mpr hx

theorem freeNilpotent_lowerCentralSeries_eq_bot (r k : ℕ) :
    (⊤ : Subgroup (FreeNilpotent r k)).lowerCentralSeries k = ⊥ := by
  have hh : (⊤ : Subgroup (FreeGroup (Fin r))).map (freeNilpotentMk r k) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  rw [← hh, ← Subgroup.map_lowerCentralSeries]
  exact QuotientGroup.map_mk'_self (lower r k)

theorem freeNilpotentProjection_ker_central (r k : ℕ) :
    (freeNilpotentProjection r (Nat.le_succ k)).ker ≤ Subgroup.center (FreeNilpotent r (k + 1)) := by
  rw [freeNilpotentProjection_ker, ← Subgroup.commutator_top_right_eq_bot_iff_le_center,
    ← Subgroup.lowerCentralSeries_succ]
  exact freeNilpotent_lowerCentralSeries_eq_bot r (k + 1)

noncomputable def freeNilpotentOneEquiv (r : ℕ) : FreeNilpotent r 1 ≃* Multiplicative (Fin r → ℤ) := by
  let e : FreeNilpotent r 1 ≃* Abelianization (FreeGroup (Fin r)) :=
    QuotientGroup.quotientMulEquivOfEq (Subgroup.top_lowerCentralSeries_one)
  let u : FreeAbelianGroup (Fin r) ≃+ (Fin r → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin r)).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  refine e.trans { toEquiv := u.toEquiv, map_mul' := ?_ }
  exact u.map_add

@[simp] theorem freeNilpotentOneEquiv_generator (r : ℕ) (i : Fin r) :
    freeNilpotentOneEquiv r (freeNilpotentMk r 1 (FreeGroup.of i)) =
      Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
  change ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)) (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) :
      Fin r → ℤ) = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.linearEquivFunOnFinite_single]
  rfl

-- GAP writes the commutator of x and y as x⁻¹ y⁻¹ x y.
def pcCommutator {G : Type*} [Group G] (x y : G) : G := ⁅x⁻¹, y⁻¹⁆

theorem map_pcCommutator {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (x y : G) :
    f (pcCommutator x y) = pcCommutator (f x) (f y) := by
  simp only [pcCommutator, map_commutatorElement, map_inv]

theorem pcCommutator_eq_one_iff {G : Type*} [Group G] (x y : G) :
    pcCommutator x y = 1 ↔ Commute x y := by
  rw [pcCommutator, commutatorElement_eq_one_iff_commute]
  exact ⟨fun h => by simpa using h.inv_inv, Commute.inv_inv⟩

private theorem map_generator_closure {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (s : Set G) (hs : Subgroup.closure s = ⊤) :
    Subgroup.closure (f '' s) = ⊤ := by
  rw [← f.map_closure, hs, Subgroup.map_top_of_surjective f hf]

theorem commutator_le_of_generators {G : Type*} [Group G] (s : Set G) (hs : Subgroup.closure s = ⊤)
    (H : Subgroup G) [H.Normal] (h : ∀ x ∈ s, ∀ y ∈ s, pcCommutator x y ∈ H) :
    commutator G ≤ H := by
  let π := QuotientGroup.mk' H
  have hs' := map_generator_closure π (QuotientGroup.mk'_surjective H) s hs
  have hcomm : ∀ a ∈ π '' s, ∀ b ∈ π '' s, a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply (pcCommutator_eq_one_iff _ _).mp
    rw [← map_pcCommutator]
    exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy)
  have hc := Subgroup.isMulCommutative_closure hcomm
  rw [hs'] at hc
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ H
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅x, y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val (mul_comm' (⟨π x, trivial⟩ : (⊤ : Subgroup (G ⧸ H))) ⟨π y, trivial⟩)

theorem lowerCentralSeries_two_le_of_generators {G : Type*} [Group G] (s : Set G)
    (hs : Subgroup.closure s = ⊤) (H : Subgroup G) [H.Normal]
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, pcCommutator (pcCommutator x y) z ∈ H) :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ H := by
  let π := QuotientGroup.mk' H
  have hs' := map_generator_closure π (QuotientGroup.mk'_surjective H) s hs
  have hc : commutator (G ⧸ H) ≤ Subgroup.center (G ⧸ H) := by
    apply commutator_le_of_generators (π '' s) hs'
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Subgroup.center_eq_iInf hs']
    simp only [Subgroup.mem_iInf]
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hz' : pcCommutator (pcCommutator (π x) (π y)) (π z) = 1 := by
      rw [← map_pcCommutator, ← map_pcCommutator]
      exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy z hz)
    exact (pcCommutator_eq_one_iff _ _).mp hz'
  have hbot : (⊤ : Subgroup (G ⧸ H)).lowerCentralSeries 2 = ⊥ := by
    rw [show 2 = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hc
  have hm : ((⊤ : Subgroup G).lowerCentralSeries 2).map π = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective H), hbot]
  intro x hx
  apply (QuotientGroup.eq_one_iff _).mp
  have hx' : π x ∈ ((⊤ : Subgroup G).lowerCentralSeries 2).map π := ⟨x, hx, rfl⟩
  rw [hm, Subgroup.mem_bot] at hx'
  exact hx'

def n3Generators {G : Type*} [Group G] (x y z : G) : Fin 14 → G :=
  let a := pcCommutator y x
  let b := pcCommutator z x
  let c := pcCommutator z y
  ![x, y, z, a, b, c, pcCommutator a x, pcCommutator a y,
    pcCommutator b x, pcCommutator b y, pcCommutator b z,
    pcCommutator c x, pcCommutator c y, pcCommutator c z]

def freeNilpotentN3Generator (k : ℕ) (i : Fin 14) : FreeNilpotent 3 k :=
  freeNilpotentMk 3 k (n3Generators (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2) i)

@[simp] theorem freeNilpotentProjection_n3Generator {a b : ℕ} (h : a ≤ b) (i : Fin 14) :
    freeNilpotentProjection 3 h (freeNilpotentN3Generator b i) = freeNilpotentN3Generator a i := rfl

theorem freeNilpotent_generators_closure (r k : ℕ) :
    Subgroup.closure (Set.range fun i : Fin r => freeNilpotentMk r k (FreeGroup.of i)) = ⊤ := by
  change Subgroup.closure (Set.range ((freeNilpotentMk r k) ∘ (FreeGroup.of : Fin r → _))) = ⊤
  rw [Set.range_comp]
  exact map_generator_closure _ (QuotientGroup.mk'_surjective _) _ (FreeGroup.closure_range_of _)

end NilpotentQuotients

section Certificate

abbrev C4 := Fin 1001 →₀ ℤ
abbrev C5 := Fin 2002 →₀ ℤ

-- Columns of d₅ on the support of w, and rows on the support of f in every
-- other column. Both row and column indices are zero-based.
set_option maxHeartbeats 0 in
private def columns : List (ℕ × List (ℕ × ℤ)) := [
  (0, [(143, -1), (324, -1), (625, 1), (666, -1)]),
  (1, [(235, 1), (517, 1)]),
  (2, [(442, -1), (554, 1)]),
  (4, [(442, -1), (571, 1)]),
  (6, [(319, -1), (571, 1)]),
  (10, [(324, -1), (625, 1), (666, -1), (709, 1)]),
  (11, [(235, 1), (571, 1)]),
  (13, [(433, -1), (517, 1)]),
  (14, [(143, 1), (571, -1)]),
  (15, [(324, 1), (380, -1)]),
  (19, [(442, -1), (554, 1)]),
  (22, [(235, -1), (517, -1)]),
  (24, [(442, 1), (554, -1)]),
  (37, [(517, -1), (661, -1)]),
  (42, [(324, 1), (666, 1)]),
  (51, [(312, 1), (554, -1)]),
  (55, [(268, 1), (625, 1)]),
  (59, [(281, -1), (442, 1)]),
  (60, [(312, -1), (716, -1)]),
  (62, [(319, 1), (517, 1), (571, -1), (614, -1)]),
  (64, [(276, 1), (442, -1)]),
  (67, [(487, -1), (571, -1)]),
  (71, [(324, -1), (730, -1)]),
  (78, [(571, 1), (666, 1)]),
  (107, [(554, -1), (571, 1), (883, 1)]),
  (118, [(517, -1), (571, 1)]),
  (130, [(319, -1), (571, 1)]),
  (132, [(433, -1), (517, 1)]),
  (135, [(324, -1), (380, 1)]),
  (141, [(442, -1), (554, 1)]),
  (171, [(620, -1), (661, 1)]),
  (176, [(625, -1), (666, 1)]),
  (188, [(517, -1), (609, 1), (661, -1), (773, 1), (777, 1), (949, -1)]),
  (198, [(527, -1), (633, 1), (801, 1)]),
  (213, [(611, -1), (666, 1)]),
  (225, [(554, -1), (638, -1), (806, -1)]),
  (244, [(517, 1), (609, 1), (614, -1), (833, 1), (838, -1)]),
  (247, [(625, 1), (709, 1)]),
  (254, [(527, 1), (633, 1), (638, -1), (716, 1), (828, -1), (857, 1), (862, -1), (948, 1), (953, -1)]),
  (271, [(611, 1), (716, -1)]),
  (276, [(625, 1), (730, -1)]),
  (298, [(571, -1), (614, -1), (838, -1)]),
  (301, [(620, -1), (730, 1)]),
  (325, [(666, 1), (709, -1)]),
  (337, [(554, 1), (730, 1)]),
  (354, [(571, 1), (666, 1)]),
  (379, [(661, -1), (716, 1), (884, -1), (885, -1), (955, -1)]),
  (412, [(773, -1)]),
  (422, [(828, -1)]),
  (449, [(883, -1)]),
  (478, [(862, -1)]),
  (559, [(857, 1)]),
  (700, [(777, 1)]),
  (724, [(801, 1)]),
  (729, [(806, 1)]),
  (756, [(833, 1)]),
  (807, [(884, 1)]),
  (808, [(885, 1)]),
  (892, [(948, 1)]),
  (893, [(949, 1)]),
  (897, [(953, 1)]),
  (899, [(955, 1)])
]

private def rawW : List (Fin 2002) := [107, 188, 198, 225, 244, 254, 298, 379, 412, 422, 449, 478, 559, 700, 724, 729, 756, 807, 808, 892, 893, 897, 899]
private def rawZ : List (Fin 1001 × ℤ) := [(554, -1), (609, 1), (614, -1), (633, 1), (638, -1), (661, -1), (716, 1), (777, 1), (801, 1), (828, -1), (833, 1), (838, -1), (857, 1), (862, -1), (948, 1)]
private def detector : List (Fin 1001) := [143, 235, 268, 276, 281, 312, 319, 324, 380, 433, 442, 487, 517, 554, 571, 611, 614, 620, 625, 638, 661, 666, 709, 716, 730]

private def indexColumn (v : List (ℕ × ℤ)) : List (Fin 1001 × ℤ) :=
  v.map fun p => (Fin.ofNat 1001 p.1, p.2)

private def column (j : Fin 2002) : List (Fin 1001 × ℤ) :=
  indexColumn (((columns.find? fun p => p.1 == j.val).map Prod.snd).getD [])

private noncomputable def vec {n : ℕ} (v : List (Fin n × ℤ)) : Fin n →₀ ℤ :=
  (v.map fun p => Finsupp.single p.1 p.2).sum

noncomputable def certificateBoundary : C5 →ₗ[ℤ] C4 :=
  Finsupp.linearCombination ℤ fun j => vec (column j)

noncomputable def multipleChain : C5 := vec (rawW.map fun j => (j, 1))
noncomputable def torsionChain : C4 := vec rawZ

private def rawDetector := detector.map Fin.val

private def rawWeight (i : ℕ) : ℤ := if rawDetector.contains (i % 1001) then 1 else 0

private def weight (i : Fin 1001) : ZMod 2 := (rawWeight i.val : ZMod 2)

noncomputable def detectingCochain : C4 →ₗ[ℤ] ZMod 2 := Finsupp.linearCombination ℤ weight

private def pairing (v : List (Fin 1001 × ℤ)) : ZMod 2 :=
  (v.map fun p => (p.2 : ZMod 2) * weight p.1).sum

private def rawPairing (v : List (ℕ × ℤ)) : ℤ :=
  (v.map fun p => p.2 * rawWeight p.1).sum

private theorem pairing_indexColumn (v : List (ℕ × ℤ)) :
    pairing (indexColumn v) = (rawPairing v : ZMod 2) := by
  induction v with
  | nil => simp [pairing, indexColumn, rawPairing]
  | cons p v ih =>
    simp only [pairing, indexColumn, rawPairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.cast_add, ← ih, Int.cast_mul]
    simp [weight, rawWeight, Fin.ofNat]

private theorem detectingCochain_vec (v : List (Fin 1001 × ℤ)) :
    detectingCochain (vec v) = pairing v := by
  induction v with
  | nil => simp [vec, pairing]
  | cons p v ih =>
    simp only [vec, pairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih]
    simp [detectingCochain, zsmul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_pairings_zero :
    columns.all (fun v => rawPairing v.2 % 2 == 0) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem pairing_column (j : Fin 2002) : pairing (column j) = 0 := by
  unfold column
  cases h : columns.find? (fun p => p.1 == j.val) with
  | none => simp [pairing, indexColumn]
  | some v =>
    have hv : v ∈ columns := List.mem_of_find?_eq_some h
    have hmod := beq_iff_eq.mp ((List.all_eq_true.mp all_pairings_zero) v hv)
    rw [Option.map_some, Option.getD_some, pairing_indexColumn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hmod

theorem detectingCochain_certificateBoundary (y : C5) : detectingCochain (certificateBoundary y) = 0 := by
  have hcomp : detectingCochain.comp certificateBoundary = 0 := by
    apply Finsupp.lhom_ext
    intro j a
    simp [certificateBoundary, detectingCochain_vec, pairing_column]
  exact LinearMap.congr_fun hcomp y

theorem detectingCochain_torsionChain : detectingCochain torsionChain ≠ 0 := by
  rw [torsionChain, detectingCochain_vec]
  decide +kernel

private def rawImage : List (Fin 1001 × ℤ) := rawW.flatMap column

private def evaluatedRawImage : List (Fin 1001 × ℤ) := [(554, -1), (571, 1), (883, 1), (517, -1), (609, 1), (661, -1), (773, 1), (777, 1), (949, -1), (527, -1), (633, 1), (801, 1), (554, -1), (638, -1), (806, -1), (517, 1), (609, 1), (614, -1), (833, 1), (838, -1), (527, 1), (633, 1), (638, -1), (716, 1), (828, -1), (857, 1), (862, -1), (948, 1), (953, -1), (571, -1), (614, -1), (838, -1), (661, -1), (716, 1), (884, -1), (885, -1), (955, -1), (773, -1), (828, -1), (883, -1), (862, -1), (857, 1), (777, 1), (801, 1), (806, 1), (833, 1), (884, 1), (885, 1), (948, 1), (949, 1), (953, 1), (955, 1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem rawImage_eq : rawImage = evaluatedRawImage := by
  decide +kernel

private theorem boundary_on_ones (l : List (Fin 2002)) :
    certificateBoundary (vec (l.map fun j => (j, 1))) = vec (l.flatMap column) := by
  induction l with
  | nil => simp [vec]
  | cons j l ih =>
    simpa [certificateBoundary, vec, List.map_append, List.sum_append] using congrArg
      (fun v => vec (column j) + v) ih

private def sumAt {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n) : ℤ :=
  (l.map fun p => if p.1 = i then p.2 else 0).sum

private theorem vec_apply {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n) :
    vec l i = sumAt l i := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [vec, sumAt, List.map_cons, List.sum_cons] at ih ⊢
    simp [Finsupp.single_apply, ih]

private theorem sumAt_eq_zero_of_not_mem {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n)
    (hi : i ∉ l.map Prod.fst) : sumAt l i = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    simp [sumAt, Ne.symm hi.1, show (l.map fun p : Fin n × ℤ => if p.1 = i then p.2 else 0).sum = 0 from ih hi.2]

private def relevant : List (Fin 1001) := rawImage.map Prod.fst ++ rawZ.map Prod.fst

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem doubled_check :
    relevant.all (fun i => sumAt rawImage i == 2 * sumAt rawZ i) = true := by
  unfold relevant
  rw [rawImage_eq]
  decide +kernel

theorem certificateBoundary_multipleChain : certificateBoundary multipleChain = 2 • torsionChain := by
  rw [multipleChain, boundary_on_ones, torsionChain]
  change vec rawImage = 2 • vec rawZ
  ext i
  rw [Finsupp.smul_apply, vec_apply, vec_apply, two_nsmul, ← two_mul]
  by_cases h : i ∈ relevant
  · exact beq_iff_eq.mp ((List.all_eq_true.mp doubled_check) i h)
  · simp only [relevant, List.mem_append, not_or] at h
    rw [sumAt_eq_zero_of_not_mem _ _ h.1, sumAt_eq_zero_of_not_mem _ _ h.2, mul_zero]

theorem certificate_of_columns (d : C5 →ₗ[ℤ] C4)
    (hw : ∀ j ∈ rawW, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1))
    (hf : ∀ j, detectingCochain (d (Finsupp.single j 1)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1))) :
    d multipleChain = 2 • torsionChain ∧ ∀ x, detectingCochain (d x) = 0 := by
  constructor
  · rw [← certificateBoundary_multipleChain]
    have sum_eq (l : List (Fin 2002))
        (hl : ∀ j ∈ l, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1)) :
        d (vec (l.map fun j => (j, 1))) = certificateBoundary (vec (l.map fun j => (j, 1))) := by
      induction l with
      | nil => simp [vec]
      | cons j l ih =>
        have hj := hl j (by simp)
        have ht := ih (fun a ha => hl a (List.mem_cons_of_mem j ha))
        simp only [vec, List.map_cons, List.sum_cons] at ht ⊢
        rw [map_add, map_add, hj, ht]
    exact sum_eq rawW hw
  · intro x
    have h : detectingCochain.comp d = detectingCochain.comp certificateBoundary := by
      apply Finsupp.lhom_ext
      intro i r
      rw [show Finsupp.single i r = r • Finsupp.single i (1 : ℤ) by simp]
      simp only [map_smul, LinearMap.comp_apply, hf]
    exact (LinearMap.congr_fun h x).trans (detectingCochain_certificateBoundary x)

theorem solution_of_N33_resolution
    (P : ProjectiveResolution (Rep.trivial ℤ (S_mo_288986.FreeNilpotent 3 3) ℤ)) :
    let K := P.complex.coinvariantsTensorObj (Rep.trivial ℤ (S_mo_288986.FreeNilpotent 3 3) ℤ)
    ∀ [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next 4))]
      (e₄ : K.X 4 ≃ₗ[ℤ] C4) (e₅ : K.X 5 ≃ₗ[ℤ] C5) (d : C5 →ₗ[ℤ] C4),
      (∀ a, e₄ (K.d 5 4 a) = d (e₅ a)) →
      (∀ j ∈ rawW, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1)) →
      (∀ j, detectingCochain (d (Finsupp.single j 1)) =
        detectingCochain (certificateBoundary (Finsupp.single j 1))) →
      type_of% @OMA.S_mo_288986.main := by
  intro K hfree e₄ e₅ d hd hw hf
  obtain ⟨hmul, hdetect⟩ := certificate_of_columns d hw hf
  exact ⟨3, 3, 4, groupHomology_has_order_two_of_boundary_matrix P e₄ e₅ d hd
    torsionChain multipleChain hmul detectingCochain hdetect detectingCochain_torsionChain⟩

private abbrev N33 := S_mo_288986.FreeNilpotent 3 3

private abbrev n33Rank (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 14
  | 2 => 91
  | 3 => 364
  | 4 => 1001
  | _ => 2002

private noncomputable abbrev n33Term (i : Fin 6) := Rep.free ℤ N33 (Fin (n33Rank i))

abbrev N33Columns := ∀ i : Fin 5,
  Fin (n33Rank i.succ) → Fin (n33Rank i.castSucc) →₀ MonoidAlgebra ℤ N33

noncomputable def n33Differential (v : N33Columns) (i : Fin 5) :
    n33Term i.succ ⟶ n33Term i.castSucc := Rep.freeLift ℤ N33 _ (v i)

noncomputable def n33Augmentation : n33Term 0 ⟶ A N33 := Rep.freeLift ℤ N33 _ (fun _ => 1)

private theorem n33Augmentation_epi : Epi n33Augmentation := by
  apply (Rep.epi_iff_surjective _).mpr
  intro a
  refine ⟨Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 a), ?_⟩
  change Representation.freeLift (A N33).ρ (fun _ : Fin 1 => 1)
    (Finsupp.single 0 (MonoidAlgebra.single 1 a)) = a
  simp [Representation.freeLift_single_single]

private theorem rep_comp_eq_zero_of_exact {k G : Type} [CommRing k] [Group G] {U V W : Rep.{0} k G}
    (d : U ⟶ V) (e : V ⟶ W) (h : Function.Exact d.hom e.hom) : d ≫ e = 0 := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  exact (h (d.hom x)).mpr ⟨x, rfl⟩

private theorem rep_exact_of_functionExact {k G : Type} [CommRing k] [Group G] {U V W : Rep.{0} k G}
    (d : U ⟶ V) (e : V ⟶ W) (h : Function.Exact d.hom e.hom) :
    (ShortComplex.mk d e (rep_comp_eq_zero_of_exact d e h)).Exact := by
  let S := ShortComplex.mk d e (rep_comp_eq_zero_of_exact d e h)
  change S.Exact
  apply (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)).reflects_exact_of_faithful S
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact (h x).mp hx

set_option maxHeartbeats 1500000 in

theorem solution_of_N33_columns (v : N33Columns)
    (h₀ : Function.Exact (n33Differential v 0).hom n33Augmentation.hom)
    (hex : ∀ i : Fin 4, Function.Exact (n33Differential v i.succ).hom
      (n33Differential v i.castSucc).hom)
    (hw : ∀ j ∈ rawW, augmentRows (v 4 j) = certificateBoundary (Finsupp.single j 1))
    (hf : ∀ j, detectingCochain (augmentRows (v 4 j)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1))) :
    type_of% @OMA.S_mo_288986.main := by
  let d := n33Differential v
  let : Epi n33Augmentation := n33Augmentation_epi
  let hsq i := rep_comp_eq_zero_of_exact (d i.succ) (d i.castSucc) (hex i)
  let P := extendSixTermResolution n33Term d hsq (fun _ => inferInstance)
    (fun i => rep_exact_of_functionExact _ _ (hex i)) n33Augmentation
    (rep_comp_eq_zero_of_exact _ _ h₀) (rep_exact_of_functionExact _ _ h₀)
  let D : C5 →ₗ[ℤ] C4 := Finsupp.linearCombination ℤ (fun j => augmentRows (v 4 j))
  have hD (j : Fin 2002) : D (Finsupp.single j 1) = augmentRows (v 4 j) := by
    simp only [D, Finsupp.linearCombination_single, one_smul]
  let K := P.complex.coinvariantsTensorObj (A N33)
  let e₃ : K.X 3 ≃ₗ[ℤ] Fin 364 →₀ ℤ := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 364)
  let e₄ : K.X 4 ≃ₗ[ℤ] C4 := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 1001)
  let e₅ : K.X 5 ≃ₗ[ℤ] C5 := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 2002)
  have : IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next 4)) := by
    rw [ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
    constructor
    intro n hn x y hxy
    apply e₃.injective
    apply nsmul_right_injective hn
    simpa only [map_nsmul] using congrArg e₃ hxy
  refine solution_of_N33_resolution P e₄ e₅ D ?_ ?_ ?_
  · intro a
    have hd : P.complex.d 5 4 = d 4 := by
      exact ChainComplex.of_d (resolutionTerm n33Term d) (resolutionDifferential n33Term d) (4 : ℕ)
    change e₄ (((Rep.coinvariantsTensor ℤ N33).obj (A N33)).map (P.complex.d 5 4) a) = D (e₅ a)
    rw [hd]
    have h := coinvariants_freeLift_eq (v 4) (e₅ a)
    change e₄ (((Rep.coinvariantsTensor ℤ N33).obj (A N33)).map (d 4) (e₅.symm (e₅ a))) = D (e₅ a) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  · intro j hj
    exact (hD j).trans (hw j hj)
  · intro j
    exact (congrArg detectingCochain (hD j)).trans (hf j)

end Certificate
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.P_mo_90076
open scoped commutatorElement

abbrev Trunc3 := Part4.TruncAlg 3 3

def boundedWords : List {w : List (Fin 3) // w.length ≤ 3} :=
  [⟨[], by decide⟩] ++
    (List.finRange 3).map (fun i => ⟨[i], by simp⟩) ++
    (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => ⟨[i, j], by simp⟩)) ++
    (List.finRange 3).flatMap (fun i => (List.finRange 3).flatMap (fun j =>
      (List.finRange 3).map (fun k => ⟨[i, j, k], by simp⟩)))

theorem mem_boundedWords (w : {w : List (Fin 3) // w.length ≤ 3}) : w ∈ boundedWords := by
  obtain ⟨w, hw⟩ := w
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, w⟩⟩⟩⟩
  · simp [boundedWords]
  · simp [boundedWords, List.mem_finRange]
  · simp [boundedWords, List.mem_finRange]
  · simp [boundedWords, List.mem_finRange]
  · simp only [List.length_cons] at hw
    omega

def truncCoeffs (u : Trunc3) : List ℤ := boundedWords.map fun w => u w

theorem truncCoeffs_injective : Function.Injective truncCoeffs := by
  intro u v huv
  apply Part4.TruncAlg.ext
  intro w
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (mem_boundedWords w)
  have h := congrArg (fun l : List ℤ => l[i]?) huv
  simpa [truncCoeffs, hi] using h

def magnusGen (i : Fin 3) : Trunc3ˣ := Part4.TruncAlg.unitOfAug (Part4.TruncAlg.gen i)
  (Part4.TruncAlg.gen_inIdealPow i)

private def cm (u v : Trunc3ˣ) : Trunc3ˣ := ⁅u⁻¹, v⁻¹⁆
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.P_mo_90076.Part4
open scoped commutatorElement

abbrev CoeffTable := List ℤ

def tableAt (t : CoeffTable) (i : ℕ) : ℤ := t[i]?.getD 0

def tableIndex (w : {w : List (Fin 3) // w.length ≤ 3}) : ℕ :=
  boundedWords.idxOf w

theorem tableAt_truncCoeffs (u : Trunc3) (w : {w : List (Fin 3) // w.length ≤ 3}) :
    tableAt (truncCoeffs u) (tableIndex w) = u w := by
  have hw := List.getElem?_idxOf (mem_boundedWords w)
  simp [tableAt, tableIndex, truncCoeffs, hw]

private def takeWord (w : {w : List (Fin 3) // w.length ≤ 3}) (j : ℕ) :
    {w : List (Fin 3) // w.length ≤ 3} :=
  ⟨w.val.take j, (List.length_take_le' _ _).trans w.property⟩

private def dropWord (w : {w : List (Fin 3) // w.length ≤ 3}) (j : ℕ) :
    {w : List (Fin 3) // w.length ≤ 3} :=
  ⟨w.val.drop j, (by simp : (w.val.drop j).length ≤ w.val.length).trans w.property⟩

private def wordSplits : List (List (ℕ × ℕ)) :=
  boundedWords.map fun w => (List.finRange (w.val.length + 1)).map fun j =>
    (tableIndex (takeWord w j.val), tableIndex (dropWord w j.val))

private def wordSplitTable : List (List (ℕ × ℕ)) :=
  [
    [(0, 0)],
    [(0, 1), (1, 0)],
    [(0, 2), (2, 0)],
    [(0, 3), (3, 0)],
    [(0, 4), (1, 1), (4, 0)],
    [(0, 5), (1, 2), (5, 0)],
    [(0, 6), (1, 3), (6, 0)],
    [(0, 7), (2, 1), (7, 0)],
    [(0, 8), (2, 2), (8, 0)],
    [(0, 9), (2, 3), (9, 0)],
    [(0, 10), (3, 1), (10, 0)],
    [(0, 11), (3, 2), (11, 0)],
    [(0, 12), (3, 3), (12, 0)],
    [(0, 13), (1, 4), (4, 1), (13, 0)],
    [(0, 14), (1, 5), (4, 2), (14, 0)],
    [(0, 15), (1, 6), (4, 3), (15, 0)],
    [(0, 16), (1, 7), (5, 1), (16, 0)],
    [(0, 17), (1, 8), (5, 2), (17, 0)],
    [(0, 18), (1, 9), (5, 3), (18, 0)],
    [(0, 19), (1, 10), (6, 1), (19, 0)],
    [(0, 20), (1, 11), (6, 2), (20, 0)],
    [(0, 21), (1, 12), (6, 3), (21, 0)],
    [(0, 22), (2, 4), (7, 1), (22, 0)],
    [(0, 23), (2, 5), (7, 2), (23, 0)],
    [(0, 24), (2, 6), (7, 3), (24, 0)],
    [(0, 25), (2, 7), (8, 1), (25, 0)],
    [(0, 26), (2, 8), (8, 2), (26, 0)],
    [(0, 27), (2, 9), (8, 3), (27, 0)],
    [(0, 28), (2, 10), (9, 1), (28, 0)],
    [(0, 29), (2, 11), (9, 2), (29, 0)],
    [(0, 30), (2, 12), (9, 3), (30, 0)],
    [(0, 31), (3, 4), (10, 1), (31, 0)],
    [(0, 32), (3, 5), (10, 2), (32, 0)],
    [(0, 33), (3, 6), (10, 3), (33, 0)],
    [(0, 34), (3, 7), (11, 1), (34, 0)],
    [(0, 35), (3, 8), (11, 2), (35, 0)],
    [(0, 36), (3, 9), (11, 3), (36, 0)],
    [(0, 37), (3, 10), (12, 1), (37, 0)],
    [(0, 38), (3, 11), (12, 2), (38, 0)],
    [(0, 39), (3, 12), (12, 3), (39, 0)]
  ]

private theorem wordSplitTable_eq : wordSplitTable = wordSplits := by decide +kernel

def tableMul (s t : CoeffTable) : CoeffTable :=
  wordSplitTable.map fun splits => (splits.map fun (i, j) => tableAt s i * tableAt t j).sum

theorem truncCoeffs_mul (u v : Trunc3) :
    truncCoeffs (u * v) = tableMul (truncCoeffs u) (truncCoeffs v) := by
  change boundedWords.map (fun w => (u * v) w) = _
  unfold tableMul
  rw [wordSplitTable_eq, wordSplits, List.map_map]
  congr 1
  funext w
  rw [TruncAlg.mul_apply, Fin.sum_univ_def]
  simp [Function.comp_def, List.map_map, tableAt_truncCoeffs, takeWord, dropWord]

def tableOne : CoeffTable := 1 :: List.replicate 39 0

theorem truncCoeffs_one : truncCoeffs 1 = tableOne := by decide +kernel

def tableGenerator (i : Fin 3) : CoeffTable :=
  1 :: ((List.finRange 3).map fun j => if i = j then 1 else 0) ++ List.replicate 36 0

def tableGeneratorInv (i : Fin 3) : CoeffTable :=
  boundedWords.map fun w => if w.val = List.replicate w.val.length i then
    if w.val.length % 2 = 0 then 1 else -1 else 0

theorem truncCoeffs_generator (i : Fin 3) :
    truncCoeffs (magnusGen i : Trunc3) = tableGenerator i := by
  fin_cases i <;> decide +kernel

private theorem tableGenerator_mul_inv (i : Fin 3) :
    tableMul (tableGenerator i) (tableGeneratorInv i) = tableOne := by
  fin_cases i <;> decide +kernel

private def inversePolynomial (i : Fin 3) : Trunc3 :=
  ⟨fun w => if w.val = List.replicate w.val.length i then
    if w.val.length % 2 = 0 then 1 else -1 else 0⟩

theorem truncCoeffs_generator_inv (i : Fin 3) :
    truncCoeffs ((magnusGen i)⁻¹ : Trunc3ˣ) = tableGeneratorInv i := by
  have h : (magnusGen i : Trunc3) * inversePolynomial i = 1 := by
    apply truncCoeffs_injective
    rw [truncCoeffs_mul, truncCoeffs_generator, truncCoeffs_one]
    exact tableGenerator_mul_inv i
  have hi : ((magnusGen i)⁻¹ : Trunc3ˣ).val = inversePolynomial i := by
    calc
      _ = ((magnusGen i)⁻¹ : Trunc3ˣ).val * 1 := (mul_one _).symm
      _ = _ := by rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
  exact congrArg truncCoeffs hi

structure UnitTable where
  val : CoeffTable
  inv : CoeffTable

def unitTable (u : Trunc3ˣ) : UnitTable :=
  ⟨truncCoeffs u.val, truncCoeffs u.inv⟩

def unitTableMul (u v : UnitTable) : UnitTable :=
  ⟨tableMul u.val v.val, tableMul v.inv u.inv⟩

def unitTableInv (u : UnitTable) : UnitTable := ⟨u.inv, u.val⟩

def unitTableOne : UnitTable := ⟨tableOne, tableOne⟩

def unitTableGenerator (i : Fin 3) : UnitTable :=
  ⟨tableGenerator i, tableGeneratorInv i⟩

theorem unitTable_one : unitTable 1 = unitTableOne := by
  exact congrArg (fun l => UnitTable.mk l l) truncCoeffs_one

theorem unitTable_inv (u : Trunc3ˣ) : unitTable u⁻¹ = unitTableInv (unitTable u) := rfl

theorem unitTable_mul (u v : Trunc3ˣ) :
    unitTable (u * v) = unitTableMul (unitTable u) (unitTable v) := by
  change UnitTable.mk (truncCoeffs (u.val * v.val)) (truncCoeffs (v.inv * u.inv)) = _
  rw [truncCoeffs_mul, truncCoeffs_mul]
  rfl

theorem unitTable_generator (i : Fin 3) : unitTable (magnusGen i) = unitTableGenerator i := by
  unfold unitTable unitTableGenerator
  rw [truncCoeffs_generator]
  exact congrArg (UnitTable.mk (tableGenerator i)) (truncCoeffs_generator_inv i)

theorem unitTable_injective : Function.Injective unitTable := by
  intro u v h
  exact Units.ext (truncCoeffs_injective (congrArg UnitTable.val h))
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open scoped commutatorElement

def freeNilpotentMagnus (r d : ℕ) :
    FreeNilpotent r d →* (TruncAlg r d)ˣ :=
  QuotientGroup.lift _ (TruncAlg.magnus r d) (magnus_ker_eq_lowerCentralSeries r d).symm.le

@[simp] theorem freeNilpotentMagnus_mk (r d : ℕ) (g : FreeGroup (Fin r)) :
    freeNilpotentMagnus r d (freeNilpotentMk r d g) = TruncAlg.magnus r d g := rfl

theorem freeNilpotentMagnus_injective (r d : ℕ) : Function.Injective (freeNilpotentMagnus r d) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine le_antisymm ?_ bot_le
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q
  change TruncAlg.magnus r d g = 1 at hq
  exact (QuotientGroup.eq_one_iff g).mpr ((magnus_ker_eq_lowerCentralSeries r d) ▸ hq :
    g ∈ (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries d)

theorem freeNilpotentMagnus_projection {r a b : ℕ} (h : a ≤ b) (g : FreeNilpotent r b) :
    freeNilpotentMagnus r a (freeNilpotentProjection r h g) =
      Units.map (TruncAlg.restrict h).toMonoidHom (freeNilpotentMagnus r b g) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ g
  apply Units.ext
  apply TruncAlg.ext
  intro w
  exact TruncAlg.magnus_restrict h f w

theorem unitTable_pcCommutator (u v : Trunc3ˣ) :
    unitTable (pcCommutator u v) =
      unitTableMul (unitTableMul (unitTableMul (unitTableInv (unitTable u))
        (unitTableInv (unitTable v))) (unitTable u)) (unitTable v) := by
  simp only [pcCommutator, commutatorElement_def, inv_inv, unitTable_mul, unitTable_inv]

def tableCommutator (u v : UnitTable) : UnitTable :=
  unitTableMul (unitTableMul (unitTableMul (unitTableInv u) (unitTableInv v)) u) v

def pcTable (i : Fin 14) : UnitTable :=
  let x := unitTableGenerator 0
  let y := unitTableGenerator 1
  let z := unitTableGenerator 2
  let a := tableCommutator y x
  let b := tableCommutator z x
  let c := tableCommutator z y
  ![x, y, z, a, b, c, tableCommutator a x, tableCommutator a y,
    tableCommutator b x, tableCommutator b y, tableCommutator b z,
    tableCommutator c x, tableCommutator c y, tableCommutator c z] i

private theorem magnus_of (i : Fin 3) :
    TruncAlg.magnus 3 3 (FreeGroup.of i) = magnusGen i := FreeGroup.lift_apply_of

theorem unitTable_n3Generator (i : Fin 14) :
    unitTable (freeNilpotentMagnus 3 3 (freeNilpotentN3Generator 3 i)) = pcTable i := by
  fin_cases i <;>
    simp only [freeNilpotentN3Generator, freeNilpotentMagnus_mk, n3Generators, pcTable,
      Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, map_pcCommutator,
      unitTable_pcCommutator, magnus_of, unitTable_generator, tableCommutator]

def tablePow (a : UnitTable) : ℕ → UnitTable
  | 0 => unitTableOne
  | n + 1 => unitTableMul (tablePow a n) a

def tableZPow (a : UnitTable) : ℤ → UnitTable
  | .ofNat n => tablePow a n
  | .negSucc n => unitTableInv (tablePow a (n + 1))

theorem unitTable_pow (u : Trunc3ˣ) (n : ℕ) :
    unitTable (u ^ n) = tablePow (unitTable u) n := by
  induction n with
  | zero => rw [pow_zero, unitTable_one, tablePow]
  | succ n ih => rw [pow_succ, unitTable_mul, ih, tablePow]

theorem unitTable_zpow (u : Trunc3ˣ) (n : ℤ) :
    unitTable (u ^ n) = tableZPow (unitTable u) n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, unitTable_pow]; rfl
  | negSucc n => rw [zpow_negSucc, unitTable_inv, unitTable_pow]; rfl

abbrev PcWord := List (Fin 14 × ℤ)

def evalPcWord (d : ℕ) (w : PcWord) : FreeNilpotent 3 d :=
  (w.map fun (i, z) => freeNilpotentN3Generator d i ^ z).prod

def evalPcTable : PcWord → UnitTable
  | [] => unitTableOne
  | (i, z) :: w => unitTableMul (tableZPow (pcTable i) z) (evalPcTable w)

theorem unitTable_evalPcWord (w : PcWord) :
    unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 w)) = evalPcTable w := by
  induction w with
  | nil => exact unitTable_one
  | cons p w ih =>
    obtain ⟨i, z⟩ := p
    simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, unitTable_mul, map_zpow, unitTable_zpow, unitTable_n3Generator, ih]
    rfl

theorem evalPcWord_project {a b : ℕ} (h : a ≤ b) (w : PcWord) :
    freeNilpotentProjection 3 h (evalPcWord b w) = evalPcWord a w := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    obtain ⟨i, z⟩ := p
    simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, map_zpow, freeNilpotentProjection_n3Generator, ih]

theorem eq_of_unitTable_eq {u v : FreeNilpotent 3 3}
    (h : (unitTable (freeNilpotentMagnus 3 3 u)).val =
      (unitTable (freeNilpotentMagnus 3 3 v)).val) : u = v :=
  freeNilpotentMagnus_injective _ _ (Units.ext (truncCoeffs_injective h))

theorem pcCommutator_missing :
    pcCommutator (freeNilpotentN3Generator 3 3) (freeNilpotentN3Generator 3 2) =
      freeNilpotentN3Generator 3 9 * (freeNilpotentN3Generator 3 11)⁻¹ := by
  apply eq_of_unitTable_eq
  simp only [map_pcCommutator, unitTable_pcCommutator, map_mul, map_inv,
    unitTable_mul, unitTable_inv, unitTable_n3Generator]
  decide +kernel
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open scoped commutatorElement

private theorem pcCommutator_inv_swap {G : Type*} [Group G] (x y : G) :
    (pcCommutator x y)⁻¹ = pcCommutator y x := commutatorElement_inv _ _

private theorem pcCommutator_mem_commutator {G : Type*} [Group G] (x y : G) :
    pcCommutator x y ∈ commutator G :=
  Subgroup.commutator_mem_commutator (show x⁻¹ ∈ (⊤ : Subgroup G) by trivial)
    (show y⁻¹ ∈ (⊤ : Subgroup G) by trivial)

private theorem pcTriple_mem_lowerCentralSeries {G : Type*} [Group G] (x y z : G) :
    pcCommutator (pcCommutator x y) z ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  rw [show 2 = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator ((commutator G).inv_mem (pcCommutator_mem_commutator x y))
    (show z⁻¹ ∈ (⊤ : Subgroup G) by trivial)

abbrev kernel32 := (freeNilpotentProjection 3 (Nat.le_succ 2)).ker
abbrev kernel21 := (freeNilpotentProjection 3 (Nat.le_succ 1)).ker

private def commIndex (i : Fin 3) : Fin 14 := ⟨i.val + 3, by omega⟩
private def tripleIndex (i : Fin 8) : Fin 14 := ⟨i.val + 6, by omega⟩

private def basic (d : ℕ) (i : Fin 3) : FreeNilpotent 3 d := freeNilpotentMk 3 d (FreeGroup.of i)

private def comm (d : ℕ) (i : Fin 3) : FreeNilpotent 3 d :=
  ![pcCommutator (basic d 1) (basic d 0), pcCommutator (basic d 2) (basic d 0),
    pcCommutator (basic d 2) (basic d 1)] i

private theorem generator_comm (d : ℕ) (i : Fin 3) :
    freeNilpotentN3Generator d (commIndex i) = comm d i := by
  fin_cases i <;>
    simp [freeNilpotentN3Generator, n3Generators, commIndex, comm, basic, map_pcCommutator]

private def triple (d : ℕ) (i : Fin 8) : FreeNilpotent 3 d :=
  ![pcCommutator (comm d 0) (basic d 0), pcCommutator (comm d 0) (basic d 1),
    pcCommutator (comm d 1) (basic d 0), pcCommutator (comm d 1) (basic d 1),
    pcCommutator (comm d 1) (basic d 2), pcCommutator (comm d 2) (basic d 0),
    pcCommutator (comm d 2) (basic d 1), pcCommutator (comm d 2) (basic d 2)] i

private theorem generator_triple (d : ℕ) (i : Fin 8) :
    freeNilpotentN3Generator d (tripleIndex i) = triple d i := by
  fin_cases i <;>
    simp [freeNilpotentN3Generator, n3Generators, tripleIndex, triple, comm, basic, map_pcCommutator]

def kernel21Generator (i : Fin 3) : kernel21 :=
  ⟨freeNilpotentN3Generator 2 (commIndex i), by
    unfold kernel21
    rw [freeNilpotentProjection_ker, Subgroup.top_lowerCentralSeries_one, generator_comm]
    fin_cases i <;> exact pcCommutator_mem_commutator _ _⟩

def kernel32Generator (i : Fin 8) : kernel32 :=
  ⟨freeNilpotentN3Generator 3 (tripleIndex i), by
    unfold kernel32
    rw [freeNilpotentProjection_ker, generator_triple]
    fin_cases i <;> exact pcTriple_mem_lowerCentralSeries _ _ _⟩

private theorem kernel21Generator_coe (i : Fin 3) : (kernel21Generator i : FreeNilpotent 3 2) = comm 2 i :=
  generator_comm _ _

private theorem kernel32Generator_coe (i : Fin 8) : (kernel32Generator i : FreeNilpotent 3 3) = triple 3 i :=
  generator_triple _ _

private theorem pcCommutator_basic_mem {d : ℕ} (H : Subgroup (FreeNilpotent 3 d))
    (h : ∀ i, comm d i ∈ H) (i j : Fin 3) :
    pcCommutator (basic d i) (basic d j) ∈ H := by
  have inv (i j : Fin 3) (hab : pcCommutator (basic d i) (basic d j) ∈ H) :
      pcCommutator (basic d j) (basic d i) ∈ H := by
    rw [← pcCommutator_inv_swap]
    exact H.inv_mem hab
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h 0
    | exact h 1
    | exact h 2
    | exact inv _ _ (h 0)
    | exact inv _ _ (h 1)
    | exact inv _ _ (h 2)
    | simp [pcCommutator]

private theorem triple_basic_mem (H : Subgroup (FreeNilpotent 3 3))
    (h : ∀ i, triple 3 i ∈ H) (i j : Fin 3) :
    pcCommutator (comm 3 i) (basic 3 j) ∈ H := by
  have missing :
      pcCommutator (comm 3 0) (basic 3 2) = triple 3 3 * (triple 3 5)⁻¹ := by
    rw [← generator_comm, ← generator_triple, ← generator_triple]
    exact pcCommutator_missing
  have missingMem : pcCommutator (comm 3 0) (basic 3 2) ∈ H :=
    missing ▸ H.mul_mem (h 3) (H.inv_mem (h 5))
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h 0
    | exact h 1
    | exact h 2
    | exact h 3
    | exact h 4
    | exact h 5
    | exact h 6
    | exact h 7
    | exact missingMem

private theorem pcTriple_basic_mem (H : Subgroup (FreeNilpotent 3 3)) [H.Normal]
    (h : ∀ i, triple 3 i ∈ H) (i j k : Fin 3) :
    pcCommutator (pcCommutator (basic 3 i) (basic 3 j)) (basic 3 k) ∈ H := by
  have inv (i j : Fin 3)
      (hab : pcCommutator (pcCommutator (basic 3 i) (basic 3 j)) (basic 3 k) ∈ H) :
      pcCommutator (pcCommutator (basic 3 j) (basic 3 i)) (basic 3 k) ∈ H := by
    let π := QuotientGroup.mk' H
    have hc : Commute (π (pcCommutator (basic 3 i) (basic 3 j))) (π (basic 3 k)) := by
      apply (pcCommutator_eq_one_iff _ _).mp
      rw [← map_pcCommutator]
      exact (QuotientGroup.eq_one_iff _).mpr hab
    apply (QuotientGroup.eq_one_iff _).mp
    change π (pcCommutator (pcCommutator (basic 3 j) (basic 3 i)) (basic 3 k)) = 1
    rw [← pcCommutator_inv_swap (basic 3 i) (basic 3 j), map_pcCommutator, map_inv]
    exact (pcCommutator_eq_one_iff _ _).mpr hc.inv_left
  fin_cases i <;> fin_cases j
  all_goals first
    | exact triple_basic_mem _ h 0 k
    | exact triple_basic_mem _ h 1 k
    | exact triple_basic_mem _ h 2 k
    | exact inv _ _ (triple_basic_mem _ h 0 k)
    | exact inv _ _ (triple_basic_mem _ h 1 k)
    | exact inv _ _ (triple_basic_mem _ h 2 k)
    | simp [pcCommutator]

private theorem closure_eq_top_of_coe {G : Type*} [Group G] (K : Subgroup G) {I : Type*}
    (g : I → K) (h : K ≤ Subgroup.closure (Set.range fun i => (g i : G))) :
    Subgroup.closure (Set.range g) = ⊤ := by
  apply Subgroup.map_injective (f := K.subtype) Subtype.val_injective
  apply le_antisymm
  · exact Subgroup.map_mono le_top
  · rintro x ⟨y, _, rfl⟩
    rw [K.subtype.map_closure, ← Set.range_comp]
    exact h y.property

private theorem normal_of_central {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≤ Subgroup.center G) : H.Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_center_iff.mp (h hx) g, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

theorem kernel21_generators_closure : Subgroup.closure (Set.range kernel21Generator) = ⊤ := by
  apply closure_eq_top_of_coe
  let H := Subgroup.closure (Set.range fun i => (kernel21Generator i : FreeNilpotent 3 2))
  have hK : H ≤ kernel21 := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (kernel21Generator i).property
  let : H.Normal := normal_of_central (hK.trans (freeNilpotentProjection_ker_central 3 1))
  change (freeNilpotentProjection 3 (Nat.le_succ 1)).ker ≤ H
  rw [freeNilpotentProjection_ker, Subgroup.top_lowerCentralSeries_one]
  apply commutator_le_of_generators _ (freeNilpotent_generators_closure 3 2) H
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  apply pcCommutator_basic_mem H _ i j
  intro l
  exact Subgroup.subset_closure ⟨l, kernel21Generator_coe l⟩

theorem kernel32_generators_closure : Subgroup.closure (Set.range kernel32Generator) = ⊤ := by
  apply closure_eq_top_of_coe
  let H := Subgroup.closure (Set.range fun i => (kernel32Generator i : FreeNilpotent 3 3))
  have hK : H ≤ kernel32 := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (kernel32Generator i).property
  let : H.Normal := normal_of_central (hK.trans (freeNilpotentProjection_ker_central 3 2))
  change (freeNilpotentProjection 3 (Nat.le_succ 2)).ker ≤ H
  rw [freeNilpotentProjection_ker]
  apply lowerCentralSeries_two_le_of_generators _ (freeNilpotent_generators_closure 3 3) H
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  apply pcTriple_basic_mem H _ i j k
  intro l
  exact Subgroup.subset_closure ⟨l, kernel32Generator_coe l⟩
end OMA.Mo288986

namespace OMA.Mo288986

def pcTableLiteral (i : Fin 14) : UnitTable :=
  ![
    ⟨[1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]⟩,
    ⟨[1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0],
     [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]⟩,
    ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, -1, 0],
     [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 1, 0]⟩
  ] i

private theorem unitTable_ext {s t : UnitTable} (hv : s.val = t.val) (hi : s.inv = t.inv) :
    s = t := by cases s; cases t; congr

set_option maxHeartbeats 8000000 in
theorem pcTable_eq_literal (i : Fin 14) : pcTable i = pcTableLiteral i := by
  apply unitTable_ext <;> fin_cases i <;> decide +kernel
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4

private theorem kernel_magnus_top (r k : ℕ) (g : (freeNilpotentProjection r (Nat.le_succ k)).ker) :
    TruncAlg.InIdealPow (k + 1) ((freeNilpotentMagnus r (k + 1) g.val : TruncAlg r (k + 1)) - 1) := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk'_surjective _ g.val
  rw [← hf, freeNilpotentMagnus_mk]
  have hg := g.property
  change freeNilpotentProjection r (Nat.le_succ k) g.val = 1 at hg
  rw [← hf, freeNilpotentProjection_mk] at hg
  exact magnus_gamma_inIdealPow r (k + 1) (k + 1) (by omega) f
    ((QuotientGroup.eq_one_iff f).mp hg)

private def kernelCoefficient (r k : ℕ) (w : {w : List (Fin r) // w.length ≤ k + 1})
    (hw : w.val.length = k + 1) :
    (freeNilpotentProjection r (Nat.le_succ k)).ker →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd
    (((freeNilpotentMagnus r (k + 1) g.val : TruncAlg r (k + 1)) - 1) w)
  map_one' := by
    change Multiplicative.ofAdd (((freeNilpotentMagnus r (k + 1) 1 : TruncAlg r (k + 1)) - 1) w) = _
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change ((freeNilpotentMagnus r (k + 1) (x.val * y.val) : TruncAlg r (k + 1)) - 1) w = _
    rw [map_mul]
    exact (TruncAlg.mul_sub_one_lead (by omega) (kernel_magnus_top r k x)
      (kernel_magnus_top r k y)).2 _ hw

private def word21 (i : Fin 3) : {w : List (Fin 3) // w.length = 2} :=
  ![⟨[0, 1], rfl⟩, ⟨[0, 2], rfl⟩, ⟨[1, 2], rfl⟩] i

private def word32 (i : Fin 8) : {w : List (Fin 3) // w.length = 3} :=
  ![⟨[0, 0, 1], rfl⟩, ⟨[0, 1, 1], rfl⟩, ⟨[0, 0, 2], rfl⟩, ⟨[0, 2, 1], rfl⟩,
    ⟨[0, 2, 2], rfl⟩, ⟨[0, 1, 2], rfl⟩, ⟨[1, 1, 2], rfl⟩, ⟨[1, 2, 2], rfl⟩] i

private def coefficients (k : ℕ) {n : ℕ} (words : Fin n → {w : List (Fin 3) // w.length = k + 1}) :
    (freeNilpotentProjection 3 (Nat.le_succ k)).ker →* Multiplicative (Fin n → ℤ) where
  toFun g := Multiplicative.ofAdd fun i =>
    (kernelCoefficient 3 k ⟨(words i).val, (words i).property.le⟩ (words i).property g).toAdd
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg Multiplicative.toAdd (map_one (kernelCoefficient 3 k _ (words i).property))
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg Multiplicative.toAdd (map_mul (kernelCoefficient 3 k _ (words i).property) g h)

private theorem coefficients_apply (k : ℕ) {n : ℕ}
    (words : Fin n → {w : List (Fin 3) // w.length = k + 1})
    (g : (freeNilpotentProjection 3 (Nat.le_succ k)).ker) (i : Fin n) :
    (coefficients k words g).toAdd i =
      (freeNilpotentMagnus 3 (k + 1) g.val : TruncAlg 3 (k + 1))
        ⟨(words i).val, (words i).property.le⟩ := by
  have hn : (words i).val ≠ [] := by
    intro h
    have := (words i).property
    rw [h] at this
    simp at this
  change (_ - (1 : TruncAlg 3 (k + 1))) _ = _
  rw [TruncAlg.sub_apply, TruncAlg.one_apply, if_neg hn, sub_zero]

private def adjusted32 : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) where
  toFun v := ![v 0, -v 1, v 2, -v 3 - v 5, -v 4, v 5, v 6, -v 7]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> abel

private def coordinate21 : kernel21 →* Multiplicative (Fin 3 → ℤ) :=
  ((- AddMonoidHom.id (Fin 3 → ℤ)).toMultiplicative).comp (coefficients 1 word21)

private def coordinate32 : kernel32 →* Multiplicative (Fin 8 → ℤ) :=
  adjusted32.toMultiplicative.comp (coefficients 2 word32)

private theorem coefficient_table32 (i j : Fin 8) :
    (coefficients 2 word32 (kernel32Generator j)).toAdd i =
      tableAt (pcTableLiteral (⟨j.val + 6, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word32 i).val, (word32 i).property.le⟩) := by
  rw [coefficients_apply, ← tableAt_truncCoeffs]
  have h := congrArg UnitTable.val (unitTable_n3Generator (⟨j.val + 6, by omega⟩ : Fin 14))
  rw [pcTable_eq_literal] at h
  exact congrArg (fun t => tableAt t _) h

private theorem coefficient_table21 (i j : Fin 3) :
    (coefficients 1 word21 (kernel21Generator j)).toAdd i =
      tableAt (pcTableLiteral (⟨j.val + 3, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word21 i).val, by rw [(word21 i).property]; decide⟩) := by
  rw [coefficients_apply]
  have hk : (kernel21Generator j).val =
      freeNilpotentProjection 3 (show 2 ≤ 3 by decide)
        (freeNilpotentN3Generator 3 ⟨j.val + 3, by omega⟩) := rfl
  rw [hk, freeNilpotentMagnus_projection]
  change ((freeNilpotentMagnus 3 3 (freeNilpotentN3Generator 3 ⟨j.val + 3, by omega⟩)) : Trunc3) _ = _
  rw [← tableAt_truncCoeffs]
  have h := congrArg UnitTable.val (unitTable_n3Generator (⟨j.val + 3, by omega⟩ : Fin 14))
  rw [pcTable_eq_literal] at h
  exact congrArg (fun t => tableAt t _) h

private theorem coordinate21_generator (j : Fin 3) :
    coordinate21 (kernel21Generator j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ)) := by
  apply Multiplicative.toAdd.injective
  funext i
  change -(coefficients 1 word21 (kernel21Generator j)).toAdd i = _
  rw [coefficient_table21]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem coordinate32_generator (j : Fin 8) :
    coordinate32 (kernel32Generator j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ)) := by
  apply Multiplicative.toAdd.injective
  funext i
  change adjusted32 ((coefficients 2 word32 (kernel32Generator j)).toAdd) i = _
  have heq : (coefficients 2 word32 (kernel32Generator j)).toAdd =
      fun k => tableAt (pcTableLiteral (⟨j.val + 6, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word32 k).val, (word32 k).property.le⟩) :=
    funext fun k => coefficient_table32 k j
  rw [heq]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem basisEquiv_exists {G : Type*} [CommGroup G] {n : ℕ} (g : Fin n → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (c : G →* Multiplicative (Fin n → ℤ))
    (hc : ∀ i, c (g i) = Multiplicative.ofAdd (Pi.single i (1 : ℤ))) :
    ∃ e : Multiplicative (Fin n → ℤ) ≃* G, ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = g i := by
  let ab : FreeAbelianGroup (Fin n) ≃+ (Fin n → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin n)).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
  have hab (i : Fin n) : ab (FreeAbelianGroup.of i) = Pi.single i (1 : ℤ) := by
    change Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
      (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) = _
    rw [FreeAbelianGroup.toFinsupp_of, Finsupp.linearEquivFunOnFinite_single]
  let f : FreeAbelianGroup (Fin n) →+ Additive G := FreeAbelianGroup.lift fun i => Additive.ofMul (g i)
  let fm : Multiplicative (FreeAbelianGroup (Fin n)) →* G := f.toMultiplicativeLeft
  have hfm (i : Fin n) : fm (Multiplicative.ofAdd (FreeAbelianGroup.of i)) = g i := by
    change (f (FreeAbelianGroup.of i)).toMul = g i
    rw [show f (FreeAbelianGroup.of i) = Additive.ofMul (g i) from
      FreeAbelianGroup.lift_apply_of (fun i => Additive.ofMul (g i)) i]
    rfl
  have hs : Function.Surjective fm := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hfm i⟩
  have hl : (c.comp fm).toAdditive = ab.toAddMonoidHom := by
    apply FreeAbelianGroup.lift_ext
    intro i
    change (c (fm (Multiplicative.ofAdd (FreeAbelianGroup.of i)))).toAdd = ab (FreeAbelianGroup.of i)
    rw [hfm, hc, hab]
    rfl
  have hi : Function.Injective fm := by
    intro x y h
    apply ab.injective
    have hh := congrArg (fun g : G => (c g).toAdd) h
    change (c.comp fm).toAdditive x.toAdd = (c.comp fm).toAdditive y.toAdd at hh
    rw [hl] at hh
    exact hh
  let em : Multiplicative (Fin n → ℤ) ≃* Multiplicative (FreeAbelianGroup (Fin n)) :=
    { toEquiv := ab.symm.toEquiv, map_mul' := ab.symm.map_add }
  refine ⟨em.trans (MulEquiv.ofBijective fm ⟨hi, hs⟩), fun i => ?_⟩
  change fm (Multiplicative.ofAdd (ab.symm (Pi.single i (1 : ℤ)))) = g i
  rw [← hab, AddEquiv.symm_apply_apply, hfm]

private abbrev centralCommGroup {G : Type*} [Group G] (K : Subgroup G) (h : K ≤ Subgroup.center G) :
    CommGroup K :=
  { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (h b.property) a.val) }

private theorem kernel21Lattice_exists :
    ∃ e : Multiplicative (Fin 3 → ℤ) ≃* kernel21,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel21Generator i := by
  let : CommGroup kernel21 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 1)
  exact basisEquiv_exists kernel21Generator kernel21_generators_closure coordinate21 coordinate21_generator

private theorem kernel32Lattice_exists :
    ∃ e : Multiplicative (Fin 8 → ℤ) ≃* kernel32,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel32Generator i := by
  let : CommGroup kernel32 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 2)
  exact basisEquiv_exists kernel32Generator kernel32_generators_closure coordinate32 coordinate32_generator

noncomputable def kernel21Lattice : Multiplicative (Fin 3 → ℤ) ≃* kernel21 :=
  Classical.choose kernel21Lattice_exists

noncomputable def kernel32Lattice : Multiplicative (Fin 8 → ℤ) ≃* kernel32 :=
  Classical.choose kernel32Lattice_exists

@[simp] theorem kernel21Lattice_generator (i : Fin 3) :
    kernel21Lattice (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel21Generator i :=
  Classical.choose_spec kernel21Lattice_exists i

@[simp] theorem kernel32Lattice_generator (i : Fin 8) :
    kernel32Lattice (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel32Generator i :=
  Classical.choose_spec kernel32Lattice_exists i
end OMA.Mo288986

namespace OMA.Mo288986

section GradedRows

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {I : Type*}

abbrev RowBlock (p : I → ℕ) (j : ℕ) := {i : I // p i = j}

noncomputable def rowRestrict (p : I → ℕ) (j : ℕ) : (I →₀ A) →ₗ[R] RowBlock p j →₀ A :=
  Finsupp.lsubtypeDomain (R := R) {i | p i = j}

noncomputable def rowInclude (p : I → ℕ) (j : ℕ) : (RowBlock p j →₀ A) →ₗ[R] I →₀ A :=
  Finsupp.lmapDomain A R Subtype.val

@[simp] theorem rowRestrict_apply (p : I → ℕ) (j : ℕ) (x : I →₀ A) (i : RowBlock p j) :
    rowRestrict (R := R) p j x i = x i.val := rfl

theorem rowInclude_apply (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) (i : I) :
    rowInclude (R := R) p j x i = if h : p i = j then x ⟨i, h⟩ else 0 := by
  classical
  change Finsupp.mapDomain Subtype.val x i = _
  by_cases h : p i = j
  · rw [dif_pos h]
    exact Finsupp.mapDomain_apply Subtype.val_injective x ⟨i, h⟩
  · rw [dif_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, rfl⟩
    exact h a.property

@[simp] theorem rowRestrict_rowInclude (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) :
    rowRestrict (R := R) p j (rowInclude (R := R) p j x) = x := by
  ext i
  rw [rowRestrict_apply, rowInclude_apply, dif_pos i.property]

def rowFiltration (p : I → ℕ) (j : ℕ) : Submodule R (I →₀ A) :=
  Finsupp.supported A R {i | p i < j}

theorem mem_rowFiltration_iff (p : I → ℕ) (j : ℕ) (x : I →₀ A) :
    x ∈ rowFiltration (R := R) p j ↔ ∀ i, j ≤ p i → x i = 0 := by
  rw [rowFiltration, Finsupp.mem_supported']
  simp

theorem rowFiltration_zero (p : I → ℕ) : rowFiltration (A := A) (R := R) p 0 = ⊥ := by
  rw [rowFiltration, show {i | p i < 0} = ∅ by simp, Finsupp.supported_empty]

theorem rowFiltration_eq_top (p : I → ℕ) (j : ℕ) (h : ∀ i, p i < j) :
    rowFiltration (A := A) (R := R) p j = ⊤ := by
  rw [rowFiltration, show {i | p i < j} = Set.univ by simpa [Set.eq_univ_iff_forall], Finsupp.supported_univ]

theorem rowInclude_mem_filtration (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) :
    rowInclude (R := R) p j x ∈ rowFiltration (R := R) p (j + 1) := by
  rw [mem_rowFiltration_iff]
  intro i hi
  rw [rowInclude_apply, dif_neg (by omega)]

theorem sub_rowInclude_rowRestrict_mem (p : I → ℕ) (j : ℕ) {x : I →₀ A}
    (hx : x ∈ rowFiltration (R := R) p (j + 1)) :
    x - rowInclude (R := R) p j (rowRestrict (R := R) p j x) ∈ rowFiltration (R := R) p j := by
  rw [mem_rowFiltration_iff] at hx ⊢
  intro i hi
  by_cases hij : p i = j
  · simp [rowInclude_apply, hij]
  · simp [rowInclude_apply, hij, hx i (by omega)]

theorem rowRestrict_eq_zero_of_mem (p : I → ℕ) (j : ℕ) {x : I →₀ A}
    (hx : x ∈ rowFiltration (R := R) p j) : rowRestrict (R := R) p j x = 0 := by
  rw [mem_rowFiltration_iff] at hx
  ext i
  exact hx _ i.property.ge

variable {J : Type*}

theorem map_rowFiltration_of_columns (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A)
    (h : ∀ i a, d (Finsupp.single i a) ∈ rowFiltration (R := R) q (p i + 1))
    (j : ℕ) {x : I →₀ A} (hx : x ∈ rowFiltration (R := R) p j) :
    d x ∈ rowFiltration (R := R) q j := by
  have hm := (Finsupp.mem_supported R x).mp hx
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro i hi
  have hp : p i < j := hm hi
  exact Finsupp.supported_mono (fun _ hw => Nat.lt_of_lt_of_le hw hp) (h i (x i))

noncomputable def rowBlockMap (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A) (j : ℕ) : (RowBlock p j →₀ A) →ₗ[R] RowBlock q j →₀ A :=
  (rowRestrict q j).comp (d.comp (rowInclude p j))

theorem rowRestrict_eq_block (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A)
    (h : ∀ j, ∀ x ∈ rowFiltration (R := R) p j, d x ∈ rowFiltration (R := R) q j)
    (j : ℕ) {x : I →₀ A} (hx : x ∈ rowFiltration (R := R) p (j + 1)) :
    rowRestrict (R := R) q j (d x) = rowBlockMap p q d j (rowRestrict (R := R) p j x) := by
  have hz := rowRestrict_eq_zero_of_mem (R := R) q j
    (h j _ (sub_rowInclude_rowRestrict_mem p j hx))
  simp only [map_sub, sub_eq_zero] at hz
  exact hz

end GradedRows

section ExactGradedRows

variable {A : Type*} [AddCommGroup A]
variable {I J K : Type*}
variable {QL QM QN : Type*} [AddCommGroup QL] [AddCommGroup QM] [AddCommGroup QN]

theorem exact_of_row_blocks
    (pL : I → ℕ) (pM : J → ℕ) (pN : K → ℕ) (m : ℕ) (hM : ∀ i, pM i ≤ m)
    (d : (I →₀ A) →ₗ[ℤ] J →₀ A) (e : (J →₀ A) →ₗ[ℤ] K →₀ A) (he : e.comp d = 0)
    (qd : QL →ₗ[ℤ] QM) (qe : QM →ₗ[ℤ] QN) (hq : Function.Exact qd qe)
    (πL : (I →₀ A) →ₗ[ℤ] QL) (πM : (J →₀ A) →ₗ[ℤ] QM) (πN : (K →₀ A) →ₗ[ℤ] QN)
    (hsurj : Function.Surjective πL) (hd : πM.comp d = qd.comp πL) (he' : πN.comp e = qe.comp πM)
    (hL : ∀ x ∈ rowFiltration (R := ℤ) pL (m + 1), πL x = 0)
    (hP : ∀ x, πM (rowInclude (R := ℤ) pM m (rowRestrict (R := ℤ) pM m x)) = πM x)
    (hdf : ∀ j, ∀ x ∈ rowFiltration (R := ℤ) pL j, d x ∈ rowFiltration (R := ℤ) pM j)
    (hef : ∀ j, ∀ x ∈ rowFiltration (R := ℤ) pM j, e x ∈ rowFiltration (R := ℤ) pN j)
    (hblocks : ∀ j < m, Function.Exact (rowBlockMap pL pM d j) (rowBlockMap pM pN e j))
    (htop : Function.Exact (rowBlockMap pL pM d m) (πM.comp (rowInclude pM m))) :
    Function.Exact d e := by
  refine exact_of_quotient_and_filtered_kernel d e he qd qe hq πL πM πN hsurj hd he'
    (rowFiltration (R := ℤ) pM) (m + 1) (rowFiltration_zero pM) ?_ ?_
  · rw [rowFiltration_eq_top _ _ (fun i => Nat.lt_succ_of_le (hM i))]
    exact le_top
  · intro j hj x hx hex hπx
    have hjm : j ≤ m := Nat.le_of_lt_succ hj
    have hp : ∃ a, rowBlockMap pL pM d j a = rowRestrict (R := ℤ) pM j x := by
      rcases lt_or_eq_of_le hjm with hj' | rfl
      · apply (hblocks j hj' _).mp
        rw [← rowRestrict_eq_block pM pN e hef j hx, hex, map_zero]
      · apply (htop _).mp
        exact (hP x).trans hπx
    obtain ⟨a, ha⟩ := hp
    let y := rowInclude (R := ℤ) pL j a
    have hy : y ∈ rowFiltration (R := ℤ) pL (j + 1) := rowInclude_mem_filtration _ _ _
    have hyq := hL y (Finsupp.supported_mono (fun _ h => Nat.lt_of_lt_of_le h (Nat.succ_le_succ hjm)) hy)
    refine ⟨y, hyq, ?_⟩
    have hxy := (rowFiltration (R := ℤ) pM (j + 1)).sub_mem hx (hdf _ _ hy)
    have hz : rowRestrict (R := ℤ) pM j (x - d y) = 0 := by
      rw [map_sub, rowRestrict_eq_block pL pM d hdf j hy, show rowRestrict (R := ℤ) pL j y = a
        from rowRestrict_rowInclude _ _ _, ha, sub_self]
    simpa only [hz, map_zero, sub_zero] using sub_rowInclude_rowRestrict_mem pM j hxy

end ExactGradedRows
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open Finsupp
open CategoryTheory

abbrev SparseTerm := ℕ × ℕ × ℤ

private noncomputable def decodeTerm {G I : Type*} [Group G]
    (row : ℕ → I) (word : ℕ → G) (t : SparseTerm) : I →₀ MonoidAlgebra ℤ G :=
  Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2)

noncomputable def decodeColumn {G I : Type*} [Group G]
    (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) : I →₀ MonoidAlgebra ℤ G :=
  (terms.map (decodeTerm row word)).sum

private theorem map_listSum_map {R A B I : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (f : A →ₗ[R] B) (g : I → A) (xs : List I) :
    f ((xs.map g).sum) = (xs.map fun i => f (g i)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

theorem augmentRows_decodeColumn {G I : Type} [Group G] [DecidableEq I]
    (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) :
    augmentRows (decodeColumn row word terms) =
      (terms.map fun t => Finsupp.single (row t.1) t.2.2).sum := by
  unfold decodeColumn
  rw [map_listSum_map]
  congr 1
  apply congrArg (fun f : SparseTerm → I →₀ ℤ => terms.map f)
  funext t
  change (Finsupp.mapRange.linearMap sumGroupRing)
      (Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2)) = _
  exact (Finsupp.mapRange_single (hf := sumGroupRing.map_zero)).trans
    (congrArg (Finsupp.single (row t.1)) (sumGroupRing_single (word t.2.1) t.2.2))

theorem freeLift_decodeColumn {G I J : Type} [Group G]
    (v : I → J →₀ MonoidAlgebra ℤ G) (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) v).hom (decodeColumn row word terms) =
      (terms.map fun t => t.2.2 • ((Representation.free ℤ G J) (word t.2.1) (v (row t.1)))).sum := by
  unfold decodeColumn
  change ((Rep.freeLift ℤ G (Rep.free ℤ G J) v).hom.toLinearMap) (_ : I →₀ MonoidAlgebra ℤ G) = _
  rw [map_listSum_map]
  congr 1
  apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G => terms.map f)
  funext t
  exact Representation.freeLift_single_single (σ := Representation.free ℤ G J)
    (row t.1) (word t.2.1) t.2.2 v

theorem free_action_single {G I : Type} [Group G] (g h : G) (i : I) (a : ℤ) :
    Representation.free ℤ G I g (Finsupp.single i (MonoidAlgebra.single h a)) =
      Finsupp.single i (MonoidAlgebra.single (g * h) a) := by
  exact Representation.free_single_single _ _ _ _

theorem freeLift_decodeColumn_comp {G I J : Type} [Group G]
    (lower : I → List SparseTerm) (row₁ : ℕ → I) (row₂ : ℕ → J)
    (word : ℕ → G) (upper : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom
        (decodeColumn row₁ word upper) =
      ((upper.flatMap fun t => (lower (row₁ t.1)).map fun s =>
        Finsupp.single (row₂ s.1) (MonoidAlgebra.single (word t.2.1 * word s.2.1) (t.2.2 * s.2.2)))).sum := by
  rw [freeLift_decodeColumn]
  induction upper with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    unfold decodeColumn
    rw [map_listSum_map, List.smul_sum]
    rw [List.map_map]
    congr 1
    apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G =>
      (lower (row₁ head.1)).map f)
    funext t
    simp only [Function.comp_apply, decodeTerm, free_action_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single, smul_eq_mul]
end OMA.Mo288986

namespace OMA.Mo288986

def combineSparse [DecidableEq I] : List (I × ℤ) → List (I × ℤ)
  | [] => []
  | t :: ts => go t ts
where
  go (a : I × ℤ) : List (I × ℤ) → List (I × ℤ)
    | [] => if a.2 = 0 then [] else [a]
    | t :: ts =>
      if a.1 = t.1 then go (a.1, a.2 + t.2) ts
      else if a.2 = 0 then go t ts else a :: go t ts

theorem sum_combineSparse {I A : Type*} [DecidableEq I] [AddCommGroup A] (v : I → A)
    (ts : List (I × ℤ)) :
    ((combineSparse ts).map fun t => t.2 • v t.1).sum = (ts.map fun t => t.2 • v t.1).sum := by
  have h (a : I × ℤ) (ts : List (I × ℤ)) :
      ((combineSparse.go a ts).map fun t => t.2 • v t.1).sum =
        a.2 • v a.1 + (ts.map fun t => t.2 • v t.1).sum := by
    induction ts generalizing a with
    | nil =>
      by_cases ha : a.2 = 0 <;> simp [combineSparse.go, ha]
    | cons t ts ih =>
      by_cases hat : a.1 = t.1
      · rw [combineSparse.go, if_pos hat, ih]
        simp only [List.map_cons, List.sum_cons, add_zsmul]
        rw [← hat, add_assoc]
      · rw [combineSparse.go, if_neg hat]
        by_cases ha : a.2 = 0
        · rw [if_pos ha, ih]
          simp [ha]
        · rw [if_neg ha]
          simp only [List.map_cons, List.sum_cons, ih]
  cases ts with
  | nil => rfl
  | cons a ts => exact h a ts
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open CategoryTheory

private def smallPcPower (i : Fin 14) (z : ℤ) : UnitTable :=
  if z = 1 then pcTableLiteral i
  else if z = -1 then unitTableInv (pcTableLiteral i)
  else tableZPow (pcTableLiteral i) z

private theorem smallPcPower_eq (i : Fin 14) (z : ℤ) :
    smallPcPower i z = tableZPow (pcTableLiteral i) z := by
  unfold smallPcPower
  split
  · rename_i h
    rw [h, ← pcTable_eq_literal, ← unitTable_n3Generator, ← unitTable_zpow, zpow_one]
  · split
    · rename_i h
      rw [h, ← pcTable_eq_literal, ← unitTable_n3Generator, ← unitTable_zpow,
        zpow_neg_one, unitTable_inv]
    · rfl

def evalPcTableFast : PcWord → UnitTable
  | [] => unitTableOne
  | (i, z) :: w => unitTableMul (smallPcPower i z) (evalPcTableFast w)

theorem evalPcTable_eq_fast (w : PcWord) : evalPcTable w = evalPcTableFast w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, z⟩ := t
    rw [evalPcTable, evalPcTableFast, smallPcPower_eq, pcTable_eq_literal, ih]

theorem evalPcWord_product_eq_of_table {u v u' v' : PcWord} {a b a' b' : CoeffTable}
    (ha : (evalPcTable u).val = a) (hb : (evalPcTable v).val = b)
    (ha' : (evalPcTable u').val = a') (hb' : (evalPcTable v').val = b')
    (h : tableMul a b = tableMul a' b') :
    evalPcWord 3 u * evalPcWord 3 v = evalPcWord 3 u' * evalPcWord 3 v' := by
  apply eq_of_unitTable_eq
  simp only [map_mul, unitTable_mul, unitTable_evalPcWord, unitTableMul, ha, hb, ha', hb', h]

abbrev ProductTerm := (ℕ × ℕ × ℕ) × ℤ

def expandSparseColumn {I : Type*} (lower : I → List SparseTerm) (row₁ : ℕ → I)
    (upper : List SparseTerm) : List ProductTerm :=
  upper.flatMap fun t => (lower (row₁ t.1)).map fun s =>
    ((s.1, t.2.1, s.2.1), t.2.2 * s.2.2)

private noncomputable def productTermValue {G J : Type*} [Group G] (row : ℕ → J)
    (word : ℕ → G) (p : ℕ × ℕ × ℕ) : J →₀ MonoidAlgebra ℤ G :=
  Finsupp.single (row p.1) (MonoidAlgebra.single (word p.2.1 * word p.2.2) 1)

theorem freeLift_eq_product_sum {G I J : Type} [Group G] (lower : I → List SparseTerm)
    (row₁ : ℕ → I) (row₂ : ℕ → J) (word : ℕ → G) (upper : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom
        (decodeColumn row₁ word upper) =
      ((expandSparseColumn lower row₁ upper).map fun t => t.2 • productTermValue row₂ word t.1).sum := by
  rw [freeLift_decodeColumn_comp]
  unfold expandSparseColumn
  rw [List.map_flatMap]
  congr 1
  apply congrArg (fun f : SparseTerm → List (J →₀ MonoidAlgebra ℤ G) => upper.flatMap f)
  funext t
  rw [List.map_map]
  apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G => (lower (row₁ t.1)).map f)
  funext s
  simp [productTermValue, Finsupp.smul_single, MonoidAlgebra.smul_single]
end OMA.Mo288986

namespace OMA.Mo288986

def CubeShape : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _ + 1 => Fin 0
  | k + 1, 0 => CubeShape k 0
  | k + 1, n + 1 => CubeShape k n ⊕ CubeShape k (n + 1)

instance cubeShapeFintype : ∀ k n, Fintype (CubeShape k n)
  | 0, 0 => inferInstanceAs (Fintype PUnit)
  | 0, _ + 1 => inferInstanceAs (Fintype (Fin 0))
  | k + 1, 0 => cubeShapeFintype k 0
  | k + 1, n + 1 =>
    letI := cubeShapeFintype k n
    letI := cubeShapeFintype k (n + 1)
    inferInstanceAs (Fintype (CubeShape k n ⊕ CubeShape k (n + 1)))

instance cubeShapeDecEq : ∀ k n, DecidableEq (CubeShape k n)
  | 0, 0 => inferInstanceAs (DecidableEq PUnit)
  | 0, _ + 1 => inferInstanceAs (DecidableEq (Fin 0))
  | k + 1, 0 => cubeShapeDecEq k 0
  | k + 1, n + 1 =>
    letI := cubeShapeDecEq k n
    letI := cubeShapeDecEq k (n + 1)
    inferInstanceAs (DecidableEq (CubeShape k n ⊕ CubeShape k (n + 1)))

def cubeShapeOrder : ∀ k n, List (CubeShape k n)
  | 0, 0 => [PUnit.unit]
  | 0, _ + 1 => []
  | k + 1, 0 => cubeShapeOrder k 0
  | k + 1, n + 1 => (cubeShapeOrder k n).map Sum.inl ++ (cubeShapeOrder k (n + 1)).map Sum.inr

theorem mem_cubeShapeOrder : ∀ k n (c : CubeShape k n), c ∈ cubeShapeOrder k n
  | 0, 0, ⟨⟩ => List.Mem.head _
  | 0, _ + 1, c => Fin.elim0 c
  | k + 1, 0, c => mem_cubeShapeOrder k 0 c
  | k + 1, n + 1, .inl c => List.mem_append_left _ (List.mem_map_of_mem (mem_cubeShapeOrder k n c))
  | k + 1, n + 1, .inr c => List.mem_append_right _ (List.mem_map_of_mem (mem_cubeShapeOrder k (n + 1) c))

theorem nodup_cubeShapeOrder : ∀ k n, (cubeShapeOrder k n).Nodup
  | 0, 0 => List.nodup_singleton _
  | 0, _ + 1 => by simp [cubeShapeOrder]
  | k + 1, 0 => nodup_cubeShapeOrder k 0
  | k + 1, n + 1 => by
    change ((cubeShapeOrder k n).map (Sum.inl : CubeShape k n → CubeShape k n ⊕ CubeShape k (n + 1)) ++
      (cubeShapeOrder k (n + 1)).map Sum.inr).Nodup
    rw [List.nodup_append]
    refine ⟨(nodup_cubeShapeOrder k n).map Sum.inl_injective,
      (nodup_cubeShapeOrder k (n + 1)).map Sum.inr_injective, ?_⟩
    intro a h₁ b h₂
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b, _, hab⟩ := List.mem_map.mp h₂
    subst_vars
    exact Sum.inl_ne_inr

abbrev cubeShapeRank (k n : ℕ) := (cubeShapeOrder k n).length

noncomputable def cubeShapeFinEquiv (k n : ℕ) : Fin (cubeShapeRank k n) ≃ CubeShape k n :=
  Equiv.ofBijective (fun i => (cubeShapeOrder k n)[i.val]'i.isLt) ⟨by
    intro a b h
    apply Fin.ext
    have hh := congrArg (fun c => (cubeShapeOrder k n).idxOf c) h
    change (cubeShapeOrder k n).idxOf ((cubeShapeOrder k n)[a.val]'a.isLt) =
      (cubeShapeOrder k n).idxOf ((cubeShapeOrder k n)[b.val]'b.isLt) at hh
    rw [(nodup_cubeShapeOrder k n).idxOf_getElem, (nodup_cubeShapeOrder k n).idxOf_getElem] at hh
    exact hh,
    by
      intro c
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_cubeShapeOrder k n c)
      exact ⟨⟨i, hi⟩, he⟩⟩

def cubicalIndexEquiv : ∀ k n, ((Fin k → ℤ) × CubeShape k n) ≃ CubicalIndex k n
  | 0, 0 =>
    { toFun := fun x => x.2
      invFun := fun u => (Fin.elim0, u)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  | 0, _ + 1 =>
    { toFun := fun x => x.2
      invFun := fun u => (Fin.elim0, u)
      left_inv := fun x => Fin.elim0 x.2
      right_inv := fun _ => rfl }
  | k + 1, 0 =>
    { toFun := fun x => (x.1 0, cubicalIndexEquiv k 0 (Fin.tail x.1, x.2))
      invFun := fun x =>
        let y := (cubicalIndexEquiv k 0).symm x.2
        (Fin.cons x.1 y.1, y.2)
      left_inv := by
        rintro ⟨v, c⟩
        simp
      right_inv := by
        rintro ⟨z, i⟩
        simp
        rfl }
  | k + 1, n + 1 =>
    { toFun := fun x => match x.2 with
        | .inl c => .inr (x.1 0, cubicalIndexEquiv k n (Fin.tail x.1, c))
        | .inr c => .inl (x.1 0, cubicalIndexEquiv k (n + 1) (Fin.tail x.1, c))
      invFun := fun x => match x with
        | .inr (j, c) =>
          let y := (cubicalIndexEquiv k n).symm c
          (Fin.cons j y.1, .inl y.2)
        | .inl (j, c) =>
          let y := (cubicalIndexEquiv k (n + 1)).symm c
          (Fin.cons j y.1, .inr y.2)
      left_inv := by
        rintro ⟨v, c | c⟩ <;> simp
      right_inv := by
        rintro (⟨j, c⟩ | ⟨j, c⟩) <;> simp <;> rfl }

noncomputable def latticeCellEquiv (k n : ℕ) {H : Type*} [Group H]
    (e : Multiplicative (Fin k → ℤ) ≃* H) :
    (CubeShape k n →₀ MonoidAlgebra ℤ H) ≃ₗ[ℤ] (cubicalResolution k).term n :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)).trans
    ((Finsupp.curryLinearEquiv ℤ).symm.trans
      ((Finsupp.domLCongr ((Equiv.prodComm _ _).trans ((e.symm.toEquiv).prodCongr (Equiv.refl _)) |>.trans
        (cubicalIndexEquiv k n))).trans (cubicalBasisEquiv k n)))

theorem latticeCellEquiv_single (k n : ℕ) {H : Type*} [Group H]
    (e : Multiplicative (Fin k → ℤ) ≃* H) (c : CubeShape k n) (g : H) (a : ℤ) :
    latticeCellEquiv k n e (Finsupp.single c (MonoidAlgebra.single g a)) =
      cubicalBasisEquiv k n (Finsupp.single (cubicalIndexEquiv k n ((e.symm g).toAdd, c)) a) := by
  rw [latticeCellEquiv, LinearEquiv.trans_apply]
  have hm : Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)
      (Finsupp.single c (MonoidAlgebra.single g a)) = Finsupp.single c (Finsupp.single g a) := by
    exact (Finsupp.mapRange_single (hf := (MonoidAlgebra.coeffLinearEquiv ℤ).map_zero)).trans
      (congrArg (Finsupp.single c) (MonoidAlgebra.coeff_single _ _))
  simp only [hm, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_symm_apply,
    Finsupp.uncurry_single, Finsupp.domLCongr_single]
  rfl
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

variable {G Q I : Type*} [Group G] [Group Q]

private def blockIndexEquiv (B : Type*) : (I × B) × Q ≃ (I × Q) × B where
  toFun := fun ((i, b), q) => ((i, q), b)
  invFun := fun ((i, q), b) => ((i, b), q)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

noncomputable def cosetBlockEquiv (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    (I × CubeShape k n →₀ MonoidAlgebra ℤ G) ≃ₗ[ℤ] (I × Q) →₀ (cubicalResolution k).term n :=
  (Finsupp.mapRange.linearEquiv (groupRingCosetEquiv π s hs)).trans
    ((Finsupp.curryLinearEquiv ℤ).symm.trans
      ((Finsupp.domLCongr (blockIndexEquiv _)).trans
        ((Finsupp.curryLinearEquiv ℤ).trans
          (Finsupp.mapRange.linearEquiv (latticeCellEquiv k n e)))))

theorem cosetBlockEquiv_single (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (i : I) (b : CubeShape k n) (g : G) (a : ℤ) :
    cosetBlockEquiv π s hs k n e (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, π g) (latticeCellEquiv k n e
        (Finsupp.single b (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a))) := by
  let f := groupRingCosetEquiv π s hs
  let t := latticeCellEquiv k n e
  have hf := Finsupp.mapRange_single (a := (i, b)) (b := MonoidAlgebra.single g a) (hf := f.map_zero)
  have ht := Finsupp.mapRange_single (a := (i, π g))
    (b := Finsupp.single b (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a)) (hf := t.map_zero)
  simp only [cosetBlockEquiv, LinearEquiv.trans_apply]
  change ((Finsupp.mapRange.linearEquiv t).trans (LinearEquiv.refl ℤ
    ((I × Q) →₀ (cubicalResolution k).term n))) _ = _
  rw [LinearEquiv.trans_apply, LinearEquiv.refl_apply]
  have hs₁ : Finsupp.mapRange.linearEquiv f (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, b) (Finsupp.single (π g) (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a)) :=
    hf.trans (congrArg (Finsupp.single (i, b)) (groupRingCosetEquiv_single π s hs g a))
  rw [hs₁]
  simp only [Finsupp.curryLinearEquiv_symm_apply, Finsupp.uncurry_single, Finsupp.domLCongr_single,
    Finsupp.curryLinearEquiv_apply, Finsupp.curry_single]
  exact ht
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

variable {G Q I : Type*} [Group G] [Group Q]

noncomputable def cosetBlockProjection (π : G →* Q) (k : ℕ) :
    (I × CubeShape k 0 →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I × Q) →₀ ℤ :=
  Finsupp.lsum ℤ fun i => (Finsupp.lmapDomain ℤ ℤ (fun q : Q => (i.1, q))).comp
    ((MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap ℤ ℤ π))

theorem cosetBlockProjection_single (π : G →* Q) (k : ℕ)
    (i : I) (b : CubeShape k 0) (g : G) (a : ℤ) :
    cosetBlockProjection π k (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, π g) a := by
  rw [cosetBlockProjection, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
    MonoidAlgebra.mapDomainLinearMap_single, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cosetBlockProjection_eq_aug (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    (cosetBlockProjection π k : (I × CubeShape k 0 →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I × Q) →₀ ℤ) =
      (Finsupp.mapRange.linearMap (cubicalResolution k).augmentation).comp
        (cosetBlockEquiv π s hs k 0 e).toLinearMap := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro a
  obtain ⟨i, b⟩ := i
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    LinearEquiv.coe_coe, cosetBlockProjection_single, cosetBlockEquiv_single]
  rw [latticeCellEquiv_single]
  have hx : (cubicalBasisEquiv k 0) (Finsupp.single
      (cubicalIndexEquiv k 0 ((e.symm (cosetCoordinates π s hs g).2).toAdd, b)) a) =
      a • cubicalCell k 0 (cubicalIndexEquiv k 0 ((e.symm (cosetCoordinates π s hs g).2).toAdd, b)) := by
    rw [cubicalCell, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hx]
  symm
  refine (Finsupp.mapRange_single (hf := (cubicalResolution k).augmentation.map_zero)).trans ?_
  rw [map_smul, cubicalAugmentation_cell, smul_eq_mul, mul_one]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

private def shapeZero (k : ℕ) (c : CubeShape k 0) : CubeShape (k + 1) 0 := c
private def shapeAxis (k n : ℕ) (c : CubeShape k n) : CubeShape (k + 1) (n + 1) := Sum.inl c
private def shapeSlice (k n : ℕ) (c : CubeShape k (n + 1)) : CubeShape (k + 1) (n + 1) := Sum.inr c

def cubeFaces : ∀ k n, CubeShape k (n + 1) → List (CubeShape k n × Fin k × ℤ)
  | 0, _, c => Fin.elim0 c
  | _k + 1, 0, .inl c => [(c, 0, 1)]
  | k + 1, 0, .inr c => (cubeFaces k 0 c).map fun (b, i, u) => (b, i.succ, u)
  | k + 1, n + 1, .inl c => (Sum.inr c, 0, 1) ::
      (cubeFaces k n c).map (fun (b, i, u) => (Sum.inl b, i.succ, -u))
  | k + 1, n + 1, .inr c =>
      (cubeFaces k (n + 1) c).map fun (b, i, u) => (Sum.inr b, i.succ, u)

private noncomputable def latticeCell (k n : ℕ) (v : Fin k → ℤ) (c : CubeShape k n) :
    (cubicalResolution k).term n :=
  cubicalCell k n (cubicalIndexEquiv k n (v, c))

private theorem fst_add_single_succ {k : ℕ} (v : Fin (k + 1) → ℤ) (i : Fin k) :
    (v + (Pi.single i.succ 1 : Fin (k + 1) → ℤ)) 0 = v 0 := by simp

private theorem tail_add_single_succ {k : ℕ} (v : Fin (k + 1) → ℤ) (i : Fin k) :
    Fin.tail (v + Pi.single i.succ 1) = Fin.tail v + Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [Fin.tail, h]

private theorem tail_add_single_zero {k : ℕ} (v : Fin (k + 1) → ℤ) :
    Fin.tail (v + Pi.single 0 1) = Fin.tail v := by
  funext j
  simp [Fin.tail]

private theorem latticeCell_zero_cons (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    (show ℤ →₀ (cubicalResolution k).term 0 from latticeCell (k + 1) 0 v c) =
      single (v 0) (latticeCell k 0 (Fin.tail v) c) :=
  cubicalCell_slice_zero k (v 0) (cubicalIndexEquiv k 0 (Fin.tail v, c))

private theorem latticeCell_cons_axis (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k n) :
    (show (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
      from latticeCell (k + 1) (n + 1) v (Sum.inl c)) =
      (0, single (v 0) (latticeCell k n (Fin.tail v) c)) :=
  cubicalCell_axis k n (v 0) (cubicalIndexEquiv k n (Fin.tail v, c))

private theorem latticeCell_cons_slice (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k (n + 1)) :
    (show (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
      from latticeCell (k + 1) (n + 1) v (Sum.inr c)) =
      (single (v 0) (latticeCell k (n + 1) (Fin.tail v) c), 0) :=
  cubicalCell_slice_succ k n (v 0) (cubicalIndexEquiv k (n + 1) (Fin.tail v, c))

private noncomputable def latticeFace (k n : ℕ) (v : Fin k → ℤ) (f : CubeShape k n × Fin k × ℤ) :
    (cubicalResolution k).term n :=
  f.2.2 • (latticeCell k n (v + Pi.single f.2.1 1) f.1 - latticeCell k n v f.1)

private noncomputable def sliceZeroMap (k : ℕ) (j : ℤ) :
    (cubicalResolution k).term 0 →ₗ[ℤ] (cubicalResolution (k + 1)).term 0 :=
  Finsupp.lsingle j

private noncomputable def sliceMap (k n : ℕ) (j : ℤ) :
    (cubicalResolution k).term (n + 1) →ₗ[ℤ] (cubicalResolution (k + 1)).term (n + 1) :=
  (LinearMap.inl ℤ _ _).comp (Finsupp.lsingle j)

private noncomputable def axisMap (k n : ℕ) (j : ℤ) :
    (cubicalResolution k).term n →ₗ[ℤ] (cubicalResolution (k + 1)).term (n + 1) :=
  (LinearMap.inr ℤ _ _).comp (Finsupp.lsingle j)

private theorem sliceZeroMap_cell (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    sliceZeroMap k (v 0) (latticeCell k 0 (Fin.tail v) c) = latticeCell (k + 1) 0 v c :=
  (latticeCell_zero_cons k v c).symm

private theorem sliceMap_cell (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k (n + 1)) :
    sliceMap k n (v 0) (latticeCell k (n + 1) (Fin.tail v) c) =
      latticeCell (k + 1) (n + 1) v (Sum.inr c) :=
  (latticeCell_cons_slice k n v c).symm

private theorem axisMap_cell (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k n) :
    axisMap k n (v 0) (latticeCell k n (Fin.tail v) c) =
      latticeCell (k + 1) (n + 1) v (Sum.inl c) :=
  (latticeCell_cons_axis k n v c).symm

private theorem sliceZeroMap_face (k : ℕ) (v : Fin (k + 1) → ℤ) (f : CubeShape k 0 × Fin k × ℤ) :
    sliceZeroMap k (v 0) (latticeFace k 0 (Fin.tail v) f) =
      latticeFace (k + 1) 0 v (f.1, f.2.1.succ, f.2.2) := by
  simp only [latticeFace, map_smul, map_sub]
  have h := sliceZeroMap_cell k (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, sliceZeroMap_cell]

private theorem sliceMap_face (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (f : CubeShape k (n + 1) × Fin k × ℤ) :
    sliceMap k n (v 0) (latticeFace k (n + 1) (Fin.tail v) f) =
      latticeFace (k + 1) (n + 1) v (Sum.inr f.1, f.2.1.succ, f.2.2) := by
  simp only [latticeFace, map_smul, map_sub]
  have h := sliceMap_cell k n (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, sliceMap_cell]

private theorem axisMap_face (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (f : CubeShape k n × Fin k × ℤ) :
    -axisMap k n (v 0) (latticeFace k n (Fin.tail v) f) =
      latticeFace (k + 1) (n + 1) v (Sum.inl f.1, f.2.1.succ, -f.2.2) := by
  simp only [latticeFace, map_smul, map_sub, neg_smul]
  have h := axisMap_cell k n (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, axisMap_cell]

private theorem latticeCell_boundary_axis_zero (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    (cubicalResolution (k + 1)).differential 0 (latticeCell (k + 1) 1 v (Sum.inl c)) =
      latticeFace (k + 1) 0 v (c, 0, 1) := by
  refine (cubicalDifferential_axis_zero k (v 0) (cubicalIndexEquiv k 0 (Fin.tail v, c))).trans ?_
  simp only [latticeFace, one_smul]
  let u := v + (Pi.single (0 : Fin (k + 1)) 1 : Fin (k + 1) → ℤ)
  have hu₀ : u 0 = v 0 + 1 := by simp [u]
  have hu₁ : Fin.tail u = Fin.tail v := tail_add_single_zero _
  have he : (v 0 + 1, cubicalIndexEquiv k 0 (Fin.tail v, c)) =
      (u 0, cubicalIndexEquiv k 0 (Fin.tail u, c)) :=
    Prod.ext hu₀.symm (congrArg (fun z => cubicalIndexEquiv k 0 (z, c)) hu₁.symm)
  exact congrArg (fun i => cubicalCell (k + 1) 0 i - latticeCell (k + 1) 0 v c) he

private theorem latticeCell_boundary_axis_succ (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (c : CubeShape k (n + 1)) :
    (cubicalResolution (k + 1)).differential (n + 1) (latticeCell (k + 1) (n + 2) v (Sum.inl c)) =
      latticeFace (k + 1) (n + 1) v (Sum.inr c, 0, 1) -
        axisMap k n (v 0) ((cubicalResolution k).differential n (latticeCell k (n + 1) (Fin.tail v) c)) := by
  refine (cubicalDifferential_axis_succ k n (v 0) (cubicalIndexEquiv k (n + 1) (Fin.tail v, c))).trans ?_
  let u := v + (Pi.single (0 : Fin (k + 1)) 1 : Fin (k + 1) → ℤ)
  have hu₀ : u 0 = v 0 + 1 := by simp [u]
  have hu₁ : Fin.tail u = Fin.tail v := tail_add_single_zero _
  have hu := latticeCell_cons_slice k n u c
  rw [hu₀, hu₁] at hu
  have hv := latticeCell_cons_slice k n v c
  simp only [latticeFace, one_smul]
  let T := (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
  let w := single (v 0) ((cubicalResolution k).differential n
    (latticeCell k (n + 1) (Fin.tail v) c))
  let sub (x y : T) := x - y - (0, w)
  refine Eq.trans ?_ (congrArg₂ sub hu hv).symm
  apply Prod.ext
  · change _ = _ - (0 : ℤ →₀ (cubicalResolution k).term (n + 1))
    exact (sub_zero _).symm
  · change -w = 0 - 0 - w
    simp

theorem latticeCell_boundary : ∀ k n (v : Fin k → ℤ) (c : CubeShape k (n + 1)),
    (cubicalResolution k).differential n (latticeCell k (n + 1) v c) =
      ((cubeFaces k n c).map (latticeFace k n v)).sum
  | 0, _, _, c => Fin.elim0 c
  | k + 1, 0, v, .inl c => by
    exact (latticeCell_boundary_axis_zero k v c).trans (add_zero _).symm
  | k + 1, 0, v, .inr c => by
    refine (cubicalDifferential_slice_zero k (v 0) (cubicalIndexEquiv k 1 (Fin.tail v, c))).trans ?_
    change sliceZeroMap k (v 0) ((cubicalResolution k).differential 0 (latticeCell k 1 (Fin.tail v) c)) =
      (((cubeFaces k 0 c).map fun f => (shapeZero k f.1, f.2.1.succ, f.2.2)).map
        (latticeFace (k + 1) 0 v)).sum
    rw [latticeCell_boundary, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum
      (congrArg (fun f => (cubeFaces k 0 c).map f) (funext (sliceZeroMap_face k v)))
  | k + 1, n + 1, v, .inl c => by
    rw [latticeCell_boundary_axis_succ, latticeCell_boundary]
    change _ = (((shapeSlice k n c, 0, 1) ::
      (cubeFaces k n c).map (fun f => (shapeAxis k n f.1, f.2.1.succ, -f.2.2))).map
        (latticeFace (k + 1) (n + 1) v)).sum
    rw [sub_eq_add_neg, ← LinearMap.neg_apply, map_list_sum, List.map_cons, List.sum_cons,
      List.map_map, List.map_map]
    exact congrArg₂ (· + ·) rfl (congrArg List.sum
      (congrArg (fun f => (cubeFaces k n c).map f) (funext (axisMap_face k n v))))
  | k + 1, n + 1, v, .inr c => by
    refine (cubicalDifferential_slice_succ k n (v 0) (cubicalIndexEquiv k (n + 2) (Fin.tail v, c))).trans ?_
    change sliceMap k n (v 0) ((cubicalResolution k).differential (n + 1)
      (latticeCell k (n + 2) (Fin.tail v) c)) =
      (((cubeFaces k (n + 1) c).map fun f => (shapeSlice k n f.1, f.2.1.succ, f.2.2)).map
        (latticeFace (k + 1) (n + 1) v)).sum
    rw [latticeCell_boundary, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum
      (congrArg (fun f => (cubeFaces k (n + 1) c).map f) (funext (sliceMap_face k n v)))
end OMA.Mo288986

namespace OMA.Mo288986

open CategoryTheory Finsupp

noncomputable def cubicalGroupColumn {G I : Type} [Group G]
    (k n : ℕ) (axes : Fin k → G) (i : I) (c : CubeShape k (n + 1)) :
    I × CubeShape k n →₀ MonoidAlgebra ℤ G :=
  ((cubeFaces k n c).map fun (b, a, z) =>
    Finsupp.single (i, b) (MonoidAlgebra.single (axes a) z) -
      Finsupp.single (i, b) (MonoidAlgebra.single 1 z)).sum

noncomputable def cubicalGroupDifferential {G I : Type} [Group G]
    (k n : ℕ) (axes : Fin k → G) :
    (I × CubeShape k (n + 1) →₀ MonoidAlgebra ℤ G) →ₗ[ℤ]
      I × CubeShape k n →₀ MonoidAlgebra ℤ G :=
  (Rep.freeLift ℤ G (Rep.free ℤ G (I × CubeShape k n))
    (fun (i, c) => cubicalGroupColumn k n axes i c)).hom.toLinearMap

private theorem coeff_single_zsmul {G I : Type} [Group G]
    (i : I) (g : G) (z : ℤ) :
    Finsupp.single i (MonoidAlgebra.single g z) =
      z • Finsupp.single i (MonoidAlgebra.single g (1 : ℤ)) := by
  simp only [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem cosetBlockEquiv_mul_axis {G Q I : Type} [Group G] [Group Q]
    (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (i : I) (b : CubeShape k n) (g : G) (v : Fin k → ℤ) (z : ℤ) :
    cosetBlockEquiv π s hs k n e (Finsupp.single (i, b)
      (MonoidAlgebra.single (g * (e (Multiplicative.ofAdd v) : G)) z)) =
    Finsupp.single (i, π g) (z • cubicalCell k n
      (cubicalIndexEquiv k n ((e.symm (cosetCoordinates π s hs g).2).toAdd + v, b))) := by
  let a := e (Multiplicative.ofAdd v)
  have ha : π (a : G) = 1 := a.property
  rw [coeff_single_zsmul, map_smul, cosetBlockEquiv_single, latticeCellEquiv_single]
  rw [cosetCoordinates_mul_kernel π s hs g a]
  have hp : π (g * (a : G)) = π g := by simp [ha]
  rw [hp, map_mul, e.symm_apply_apply, Finsupp.smul_single]
  rfl

set_option maxHeartbeats 600000 in
theorem cosetBlockEquiv_cubicalGroupDifferential {G Q I : Type} [Group G] [Group Q]
    (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    (cosetBlockEquiv (I := I) π s hs k n e).toLinearMap.comp (cubicalGroupDifferential k n axes) =
      (Finsupp.mapRange.linearMap ((cubicalResolution k).differential n)).comp
        (cosetBlockEquiv π s hs k (n + 1) e).toLinearMap := by
  dsimp only
  apply Finsupp.lhom_ext'
  rintro ⟨i, c⟩
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    LinearEquiv.coe_coe]
  rw [coeff_single_zsmul]
  simp only [map_smul]
  congr 1
  rw [cosetBlockEquiv_single, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single (hf := (cubicalResolution k).differential n |>.map_zero), latticeCellEquiv_single]
  rw [show (cubicalResolution k).differential n
      (cubicalBasisEquiv k (n + 1) (Finsupp.single
        (cubicalIndexEquiv k (n + 1) ((e.symm (cosetCoordinates π s hs g).2).toAdd, c)) 1)) =
      _ from latticeCell_boundary k n _ c]
  change cosetBlockEquiv π s hs k n e
    (Representation.freeLift (Representation.free ℤ G (I × CubeShape k n))
      (fun (i, c) => cubicalGroupColumn k n (fun a =>
        (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) i c)
      (Finsupp.single (i, c) (MonoidAlgebra.single g 1))) = _
  rw [Representation.freeLift_single_single, one_smul]
  unfold cubicalGroupColumn
  let v := (e.symm (cosetCoordinates π s hs g).2).toAdd
  have hzero (b : CubeShape k n) (u : ℤ) :
      cosetBlockEquiv π s hs k n e (Finsupp.single (i, b) (MonoidAlgebra.single g u)) =
        Finsupp.single (i, π g) (u • cubicalCell k n (cubicalIndexEquiv k n (v, b))) := by
    simpa only [v, add_zero, ofAdd_zero, map_one, Subgroup.coe_one, mul_one]
      using cosetBlockEquiv_mul_axis π s hs k n e i b g 0 u
  let S : (cubicalResolution k).term n →ₗ[ℤ] (I × Q) →₀ (cubicalResolution k).term n :=
    Finsupp.lsingle (i, π g)
  refine Eq.trans ?_ (Finsupp.lsingle_apply (R := ℤ) _ _)
  change _ = S _
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces k n c).map f)
  funext f
  obtain ⟨b, a, u⟩ := f
  simp only [Function.comp_apply, map_sub, free_action_single, mul_one, cosetBlockEquiv_mul_axis,
    hzero, S, Finsupp.lsingle_apply]
  rw [← Finsupp.single_sub, ← smul_sub]
  rfl
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

private def shapeIndexEquiv (k n : ℕ) : Fin (cubeShapeRank k n) ≃ CubeShape k n where
  toFun i := (cubeShapeOrder k n)[i.val]'i.isLt
  invFun c := ⟨(cubeShapeOrder k n).idxOf c, List.idxOf_lt_length_iff.mpr (mem_cubeShapeOrder k n c)⟩
  left_inv i := Fin.ext ((nodup_cubeShapeOrder k n).idxOf_getElem i.val i.isLt)
  right_inv _ := List.getElem_idxOf _

abbrev ExtensionRank (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  ∑ q : Fin (n + 1), r (n - q.val) * cubeShapeRank k q.val

abbrev ExtensionIndex (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Σ q : Fin (n + 1), Fin (r (n - q.val)) × CubeShape k q.val

def extensionIndexEquiv (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :
    Fin (ExtensionRank k r n) ≃ ExtensionIndex k r n :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun q => finProdFinEquiv.symm.trans
    ((Equiv.refl _).prodCongr (shapeIndexEquiv k q.val)))

def quotientDegree (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (i : Fin (ExtensionRank k r n)) : ℕ :=
  n - (extensionIndexEquiv k r n i).1.val

theorem quotientDegree_le (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (i : Fin (ExtensionRank k r n)) :
    quotientDegree k r n i ≤ n := Nat.sub_le _ _

private theorem extensionIndex_q_eq (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (i : Fin (ExtensionRank k r (p + q))) (hi : quotientDegree k r (p + q) i = p) :
    (extensionIndexEquiv k r (p + q) i).1 = (⟨q, by omega⟩ : Fin (p + q + 1)) := by
  have hit := (extensionIndexEquiv k r (p + q) i).1.isLt
  unfold quotientDegree at hi
  apply Fin.ext
  change (extensionIndexEquiv k r (p + q) i).1.val = q
  omega

def extensionBlockEquiv (k : ℕ) (r : ℕ → ℕ) (p q : ℕ) :
    RowBlock (quotientDegree k r (p + q)) p ≃ Fin (r p) × CubeShape k q := by
  let e := extensionIndexEquiv k r (p + q)
  let d : Fin (p + q + 1) := ⟨q, by omega⟩
  let R (t : Fin (p + q + 1)) := Fin (r (p + q - t.val)) × CubeShape k t.val
  let e₀ : RowBlock (quotientDegree k r (p + q)) p ≃ {j : Σ t, R t // j.1 = d} :=
    { toFun := fun i => ⟨e i.val, extensionIndex_q_eq k r p q i.val i.property⟩
      invFun := fun j => ⟨e.symm j.val, by
        change p + q - (e (e.symm j.val)).1.val = p
        rw [e.apply_symm_apply, j.property]
        exact Nat.add_sub_cancel p q⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.val) }
  let e₁ : {j : Σ t, R t // j.1 = d} ≃ R d :=
    { toFun := fun j => j.property ▸ j.val.2
      invFun := fun j => ⟨⟨d, j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨t, x⟩, ht⟩
        dsimp only at ht
        subst t
        rfl
      right_inv := fun _ => rfl }
  let e₂ : R d ≃ Fin (r p) × CubeShape k q :=
    (finCongr (congrArg r (Nat.add_sub_cancel p q))).prodCongr (Equiv.refl _)
  exact e₀.trans (e₁.trans e₂)

theorem extensionBlockEquiv_symm_val (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (a : Fin (r p)) (b : CubeShape k q) :
    ((extensionBlockEquiv k r p q).symm (a, b)).val =
      (extensionIndexEquiv k r (p + q)).symm
        ⟨⟨q, by omega⟩, (a.cast (congrArg r (Nat.add_sub_cancel p q)).symm, b)⟩ := rfl

theorem rowInclude_single {I A : Type*} [AddCommGroup A] (p : I → ℕ) (j : ℕ)
    (i : RowBlock p j) (a : A) :
    rowInclude (R := ℤ) p j (Finsupp.single i a) = Finsupp.single i.val a :=
  Finsupp.mapDomain_single

theorem rowRestrict_single {I A : Type*} [AddCommGroup A] (p : I → ℕ) (j : ℕ) (i : I) (a : A) :
    rowRestrict (R := ℤ) p j (Finsupp.single i a) =
      if h : p i = j then Finsupp.single ⟨i, h⟩ a else 0 := by
  classical
  by_cases h : p i = j
  · rw [dif_pos h]
    ext t
    simp only [rowRestrict_apply]
    by_cases he : t.val = i
    · have hte : t = ⟨i, h⟩ := Subtype.ext he
      simp [hte]
    · rw [Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne (fun he' => he (congrArg Subtype.val he'))]
  · rw [dif_neg h]
    ext t
    rw [rowRestrict_apply, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
    exact fun ht => h (ht ▸ t.property)
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

private theorem exact_of_linear_ladder {A B C A' B' C' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (eC : C ≃ₗ[ℤ] C')
    (d : A →ₗ[ℤ] B) (f : B →ₗ[ℤ] C) (d' : A' →ₗ[ℤ] B') (f' : B' →ₗ[ℤ] C')
    (hd : eB.toLinearMap.comp d = d'.comp eA.toLinearMap)
    (hf : eC.toLinearMap.comp f = f'.comp eB.toLinearMap)
    (h : Function.Exact d' f') : Function.Exact d f := by
  intro x
  have hd' (y : A) : eB (d y) = d' (eA y) := LinearMap.congr_fun hd y
  have hf' (y : B) : eC (f y) = f' (eB y) := LinearMap.congr_fun hf y
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (eB x)).mp (by rw [← hf' x, hx, map_zero])
    refine ⟨eA.symm y, eB.injective ?_⟩
    rw [hd', eA.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    apply eC.injective
    have hxy := (h (d' (eA y))).mpr ⟨eA y, rfl⟩
    rw [hf', hd', hxy, map_zero]

section Extension

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)

abbrev ExtensionTerm (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Fin (ExtensionRank k r n) →₀ MonoidAlgebra ℤ G

abbrev ExtensionBlock (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) (p q : ℕ) :=
  RowBlock (quotientDegree k r (p + q)) p →₀ MonoidAlgebra ℤ G

noncomputable def blockLattice (s : Q → G) (hs : Function.RightInverse s π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    ExtensionBlock G k r p q ≃ₗ[ℤ] (Fin (r p) × Q) →₀ (cubicalResolution k).term q :=
  (Finsupp.domLCongr (extensionBlockEquiv k r p q)).trans (cosetBlockEquiv π s hs k q e)

noncomputable def extensionBlockDifferential (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) : ExtensionBlock G k r p (q + 1) →ₗ[ℤ] ExtensionBlock G k r p q :=
  let E₀ : ExtensionBlock G k r p q ≃ₗ[ℤ] _ := Finsupp.domLCongr (extensionBlockEquiv k r p q)
  let E₁ : ExtensionBlock G k r p (q + 1) ≃ₗ[ℤ] _ := Finsupp.domLCongr (extensionBlockEquiv k r p (q + 1))
  E₀.symm.toLinearMap.comp ((cubicalGroupDifferential k q (fun a =>
    (e (Multiplicative.ofAdd (Pi.single a 1)) : G))).comp E₁.toLinearMap)

theorem blockLattice_differential (s : Q → G) (hs : Function.RightInverse s π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    (blockLattice π k r s hs e p q).toLinearMap.comp (extensionBlockDifferential π k r e p q) =
      (Finsupp.mapRange.linearMap ((cubicalResolution k).differential q)).comp
        (blockLattice π k r s hs e p (q + 1)).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [blockLattice, extensionBlockDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (cosetBlockEquiv_cubicalGroupDifferential π s hs k q e)
    (Finsupp.domLCongr (extensionBlockEquiv k r p (q + 1)) x)

theorem exact_extensionBlock (hπ : Function.Surjective π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    Function.Exact (extensionBlockDifferential π k r e p (q + 1))
      (extensionBlockDifferential π k r e p q) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  exact exact_of_linear_ladder (blockLattice π k r s hs e p (q + 2))
    (blockLattice π k r s hs e p (q + 1)) (blockLattice π k r s hs e p q) _ _ _ _
    (blockLattice_differential π k r s hs e p (q + 1))
    (blockLattice_differential π k r s hs e p q)
    (exact_finsupp_mapRange _ _ ((cubicalResolution k).exact_differential q))

noncomputable def quotientRingRows (I : Type) (Q : Type) [Group Q] :
    (I × Q →₀ ℤ) ≃ₗ[ℤ] I →₀ MonoidAlgebra ℤ Q :=
  (Finsupp.curryLinearEquiv ℤ).trans
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm)

theorem quotientRingRows_single (I : Type) (Q : Type) [Group Q] (i : I) (q : Q) (a : ℤ) :
    quotientRingRows I Q (Finsupp.single (i, q) a) = Finsupp.single i (MonoidAlgebra.single q a) := by
  rw [quotientRingRows, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_apply, Finsupp.curry_single]
  exact (Finsupp.mapRange_single (hf := (MonoidAlgebra.coeffLinearEquiv ℤ).symm.map_zero)).trans
    (congrArg (Finsupp.single i) ((MonoidAlgebra.coeffLinearEquiv ℤ).symm_apply_eq.mpr
      (MonoidAlgebra.coeff_single q a).symm))

noncomputable def extensionBlockProjection (p : ℕ) :
    ExtensionBlock G k r p 0 →ₗ[ℤ] Fin (r p) →₀ MonoidAlgebra ℤ Q :=
  (quotientRingRows _ _).toLinearMap.comp
    ((cosetBlockProjection π k).comp (Finsupp.domLCongr (extensionBlockEquiv k r p 0)).toLinearMap)

theorem exact_extensionBlockProjection (hπ : Function.Surjective π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p : ℕ) :
    Function.Exact (extensionBlockDifferential π k r e p 0) (extensionBlockProjection π k r p) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  refine exact_of_linear_ladder (blockLattice π k r s hs e p 1) (blockLattice π k r s hs e p 0)
    (quotientRingRows _ _).symm _ _ _ _
    (blockLattice_differential π k r s hs e p 0) ?_
    (exact_finsupp_mapRange _ _ (cubicalResolution k).exact_augmentation)
  apply LinearMap.ext
  intro x
  simp only [extensionBlockProjection, blockLattice, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [cosetBlockProjection_eq_aug π s hs k e, LinearMap.comp_apply, LinearEquiv.coe_coe]

noncomputable def extensionProjection (n : ℕ) :
    ExtensionTerm G k r n →ₗ[ℤ] Fin (r n) →₀ MonoidAlgebra ℤ Q :=
  (extensionBlockProjection π k r n).comp (rowRestrict (quotientDegree k r n) n)

theorem extensionProjection_single (n : ℕ) (i : Fin (ExtensionRank k r n)) (g : G) (a : ℤ) :
    extensionProjection π k r n (Finsupp.single i (MonoidAlgebra.single g a)) =
      if h : quotientDegree k r n i = n then
        Finsupp.single (extensionBlockEquiv k r n 0 ⟨i, h⟩).1 (MonoidAlgebra.single (π g) a)
      else 0 := by
  rw [extensionProjection, LinearMap.comp_apply, rowRestrict_single]
  split
  · simp only [extensionBlockProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
    obtain ⟨i', c⟩ := extensionBlockEquiv k r n 0 ⟨i, ‹_›⟩
    rw [cosetBlockProjection_single, quotientRingRows_single]
  · exact map_zero _

private def emptyShape (k : ℕ) : CubeShape k 0 :=
  match k with
  | 0 => PUnit.unit
  | k + 1 => emptyShape k

theorem extensionProjection_surjective (hπ : Function.Surjective π) (n : ℕ) :
    Function.Surjective (extensionProjection π k r n) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  let E := extensionBlockEquiv k r n 0
  let S : (Fin (r n) →₀ MonoidAlgebra ℤ Q) →ₗ[ℤ] ExtensionTerm G k r n :=
    Finsupp.lsum ℤ fun i => (Finsupp.lsingle (E.symm (i, emptyShape k)).val).comp
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ s)
  have h : (extensionProjection π k r n).comp S = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro q
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      MonoidAlgebra.lsingle_apply, S]
    have hp : quotientDegree k r n (E.symm (i, emptyShape k)).val = n :=
      (E.symm (i, emptyShape k)).property
    rw [Finsupp.lsum_single, LinearMap.comp_apply, MonoidAlgebra.mapDomainLinearMap_single,
      Finsupp.lsingle_apply, extensionProjection_single, dif_pos hp, hs q]
    have hE : E ⟨(E.symm (i, emptyShape k)).val, hp⟩ = (i, emptyShape k) :=
      E.apply_symm_apply (i, emptyShape k)
    rw [show extensionBlockEquiv k r n 0 = E from rfl, hE]
  intro x
  exact ⟨S x, LinearMap.congr_fun h x⟩

end Extension
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp CategoryTheory

def cubeFaceTerms (k n : ℕ) (c : CubeShape k (n + 1)) :
    List (CubeShape k n × Option (Fin k) × ℤ) :=
  (cubeFaces k n c).flatMap fun (b, a, z) => [(b, some a, z), (b, none, -z)]

private def verticalRowsFromIndex (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : ExtensionIndex k r (n + 1)) :
    List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) :=
  match h : i.1.val with
  | 0 => []
  | q + 1 =>
    let a : Fin (r (n - q)) := i.2.1.cast (congrArg r (by rw [h]; omega))
    let c : CubeShape k (q + 1) := cast (congrArg (CubeShape k) h) i.2.2
    (cubeFaceTerms k q c).map fun (b, a', z) =>
      let j : Fin (n + 1) := ⟨q, by have := i.1.isLt; omega⟩
      ((extensionIndexEquiv k r n).symm ⟨j, a, b⟩, a', z)

def extensionVerticalRows (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r (n + 1))) :
    List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) :=
  verticalRowsFromIndex k r n (extensionIndexEquiv k r (n + 1) i)

theorem extensionVerticalRows_at_block (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (a : Fin (r p)) (c : CubeShape k (q + 1)) :
    extensionVerticalRows k r (p + q) ((extensionBlockEquiv k r p (q + 1)).symm (a, c)).val =
      (cubeFaceTerms k q c).map fun (b, ax, z) =>
        (((extensionBlockEquiv k r p q).symm (a, b)).val, ax, z) := by
  rw [extensionVerticalRows, extensionBlockEquiv_symm_val]
  change verticalRowsFromIndex k r (p + q)
    ((extensionIndexEquiv k r (p + (q + 1))) ((extensionIndexEquiv k r (p + (q + 1))).symm
      ⟨⟨q + 1, by omega⟩, (a.cast (congrArg r (Nat.add_sub_cancel p (q + 1))).symm, c)⟩)) = _
  rw [Equiv.apply_symm_apply]
  simp only [verticalRowsFromIndex, Fin.val_mk, Fin.cast_cast, cast_eq]
  apply congrArg (fun f => (cubeFaceTerms k q c).map f)
  funext t
  obtain ⟨b, ax, z⟩ := t
  rw [extensionBlockEquiv_symm_val]

theorem extensionVerticalRows_preserve_degree (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r (n + 1))) {t : Fin (ExtensionRank k r n) × Option (Fin k) × ℤ}
    (ht : t ∈ extensionVerticalRows k r n i) :
    quotientDegree k r n t.1 = quotientDegree k r (n + 1) i := by
  unfold extensionVerticalRows at ht
  unfold quotientDegree
  generalize he : extensionIndexEquiv k r (n + 1) i = j at ht ⊢
  unfold verticalRowsFromIndex at ht
  split at ht
  · contradiction
  · rename_i q hq
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp ht
    simp only [Equiv.apply_symm_apply, Fin.val_mk, hq, Nat.succ_sub_succ_eq_sub]

noncomputable def extensionVerticalColumn {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) : ExtensionTerm G k r n :=
  ((extensionVerticalRows k r n i).map fun (j, a, z) =>
    Finsupp.single j (MonoidAlgebra.single (a.elim 1 axes) z)).sum

private theorem sum_over_flatMap {I A : Type*} [AddMonoid A] (l : List I) (f : I → List A) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem extensionVerticalColumn_at_block {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (axes : Fin k → G) (a : Fin (r p)) (c : CubeShape k (q + 1)) :
    let E := extensionBlockEquiv k r p q
    extensionVerticalColumn k r (p + q) axes ((extensionBlockEquiv k r p (q + 1)).symm (a, c)).val =
      rowInclude (R := ℤ) (quotientDegree k r (p + q)) p
        ((Finsupp.domLCongr (R := ℤ) E).symm (cubicalGroupColumn k q axes a c)) := by
  dsimp only
  rw [extensionVerticalColumn, extensionVerticalRows_at_block]
  unfold cubeFaceTerms cubicalGroupColumn
  rw [List.map_map, List.map_flatMap, sum_over_flatMap]
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces k q c).map f)
  funext t
  obtain ⟨b, i, z⟩ := t
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Option.elim, sub_eq_add_neg, map_add, map_neg, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, rowInclude_single, MonoidAlgebra.single_neg, Finsupp.single_neg]

theorem extensionVerticalColumn_mem_filtration {G : Type} [Group G]
    (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) :
    extensionVerticalColumn k r n axes i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i + 1) := by
  unfold extensionVerticalColumn
  let t := extensionVerticalRows k r n i
  let D (t : Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) : ExtensionTerm G k r n :=
    Finsupp.single t.1 (MonoidAlgebra.single (t.2.1.elim 1 axes) t.2.2)
  change (t.map D).sum ∈ _
  have h (u) (hu : u ∈ t) : D u ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i + 1) :=
    Finsupp.single_mem_supported ℤ _
      (show quotientDegree k r n u.1 < _ from (extensionVerticalRows_preserve_degree k r n i hu) ▸
        Nat.lt_succ_self _)
  have hs (ts : List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ))
      (hm : ∀ u ∈ ts, D u ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
        (quotientDegree k r (n + 1) i + 1)) :
      (ts.map D).sum ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
        (quotientDegree k r (n + 1) i + 1) := by
    induction ts with
    | nil => exact Submodule.zero_mem _
    | cons u us ih =>
      exact Submodule.add_mem _ (hm u List.mem_cons_self)
        (ih fun v hv => hm v (List.mem_cons_of_mem _ hv))
  exact hs t h

private theorem list_sum_eq_zero_of_mem {A : Type*} [AddMonoid A] (l : List A)
    (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem extensionProjection_verticalColumn {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (axes : Fin k → G)
    (ha : ∀ ax, π (axes ax) = 1) (i : Fin (ExtensionRank k r (n + 1))) :
    extensionProjection π k r n (extensionVerticalColumn k r n axes i) = 0 := by
  unfold extensionVerticalColumn extensionVerticalRows verticalRowsFromIndex
  split
  · exact map_zero _
  · simp only [cubeFaceTerms, List.map_map, List.map_flatMap, sum_over_flatMap]
    simp only [map_list_sum, List.map_map]
    apply list_sum_eq_zero_of_mem
    intro x hx
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.elim, map_add, extensionProjection_single, ha, map_one]
    split
    · rw [MonoidAlgebra.single_neg, Finsupp.single_neg, add_neg_cancel]
    · exact zero_add _

theorem augmentRows_extensionVerticalColumn {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ)
    (n : ℕ) (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) :
    augmentRows (extensionVerticalColumn k r n axes i) = 0 := by
  have hs (j : Fin (ExtensionRank k r n)) (g : G) (a : ℤ) :
      augmentRows (Finsupp.single j (MonoidAlgebra.single g a)) = Finsupp.single j a :=
    (Finsupp.mapRange_single (hf := sumGroupRing.map_zero)).trans
      (congrArg (Finsupp.single j) (sumGroupRing_single g a))
  unfold extensionVerticalColumn extensionVerticalRows verticalRowsFromIndex
  split
  · exact map_zero _
  · simp only [cubeFaceTerms, List.map_map, List.map_flatMap, sum_over_flatMap]
    simp only [map_list_sum, List.map_map]
    apply list_sum_eq_zero_of_mem
    intro x hx
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.elim, map_add, hs, Finsupp.single_neg, add_neg_cancel]

theorem augmentRows_domLCongr {G I J : Type} [Group G] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (x : I →₀ MonoidAlgebra ℤ G) :
    augmentRows (Finsupp.domLCongr (R := ℤ) e x) =
      Finsupp.domLCongr (R := ℤ) e (augmentRows x) := by
  have h : (augmentRows (G := G) (I := J)).comp (Finsupp.domLCongr (R := ℤ) e).toLinearMap =
      (Finsupp.domLCongr (R := ℤ) e).toLinearMap.comp (augmentRows (G := G) (I := I)) := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
    change (Finsupp.mapRange.linearMap sumGroupRing) (Finsupp.single (e i) a) =
      Finsupp.domLCongr (R := ℤ) e ((Finsupp.mapRange.linearMap sumGroupRing) (Finsupp.single i a))
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.domLCongr_single]
  exact LinearMap.congr_fun h x
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

section ExtensionAssembly

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)
variable (e : Multiplicative (Fin k → ℤ) ≃* π.ker)

abbrev QuotientTerm (Q : Type) [Group Q] (r : ℕ → ℕ) (n : ℕ) :=
  Fin (r n) →₀ MonoidAlgebra ℤ Q

private theorem extensionProjection_comp_rowInclude (n : ℕ) :
    (extensionProjection π k r n).comp (rowInclude (quotientDegree k r n) n) =
      extensionBlockProjection π k r n := by
  apply LinearMap.ext
  intro x
  exact congrArg (extensionBlockProjection π k r n) (rowRestrict_rowInclude (quotientDegree k r n) n x)

theorem exact_at_succ_of_extension (hπ : Function.Surjective π)
    (d : ∀ n : ℕ, ExtensionTerm G k r (n + 1) →ₗ[ℤ] ExtensionTerm G k r n)
    (qd : ∀ n : ℕ, QuotientTerm Q r (n + 1) →ₗ[ℤ] QuotientTerm Q r n)
    (n : ℕ)
    (hsq : (d n).comp (d (n + 1)) = 0)
    (hq : Function.Exact (qd (n + 1)) (qd n))
    (hcomm : ∀ j ≤ n + 1, (extensionProjection π k r j).comp (d j) =
      (qd j).comp (extensionProjection π k r (j + 1)))
    (hfil : ∀ j ≤ n + 1, ∀ b, ∀ x ∈ rowFiltration (R := ℤ) (quotientDegree k r (j + 1)) b,
      d j x ∈ rowFiltration (R := ℤ) (quotientDegree k r j) b)
    (hblock : ∀ p q, p + q ≤ n + 1 →
      rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q)) (d (p + q)) p =
        extensionBlockDifferential π k r e p q) :
    Function.Exact (d (n + 1)) (d n) := by
  refine exact_of_row_blocks (quotientDegree k r (n + 2)) (quotientDegree k r (n + 1))
    (quotientDegree k r n) (n + 1) (quotientDegree_le k r (n + 1))
    (d (n + 1)) (d n) hsq (qd (n + 1)) (qd n) hq
    (extensionProjection π k r (n + 2)) (extensionProjection π k r (n + 1))
    (extensionProjection π k r n) (extensionProjection_surjective π k r hπ (n + 2))
    (hcomm (n + 1) le_rfl) (hcomm n (Nat.le_succ n)) ?_ ?_ (hfil _ le_rfl)
    (hfil _ (Nat.le_succ n)) ?_ ?_
  · intro x hx
    simp only [extensionProjection, LinearMap.comp_apply, rowRestrict_eq_zero_of_mem _ _ hx, map_zero]
  · intro x
    simp only [extensionProjection, LinearMap.comp_apply, rowRestrict_rowInclude]
  · intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hp)
    change Function.Exact (rowBlockMap (quotientDegree k r (p + (q + 2)))
      (quotientDegree k r (p + (q + 1))) (d (p + (q + 1))) p)
      (rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q)) (d (p + q)) p)
    rw [hblock p (q + 1) le_rfl, hblock p q (Nat.le_succ _)]
    exact exact_extensionBlock π k r hπ e p q
  · rw [extensionProjection_comp_rowInclude]
    rw [show rowBlockMap (quotientDegree k r (n + 2)) (quotientDegree k r (n + 1)) (d (n + 1)) (n + 1) =
      extensionBlockDifferential π k r e (n + 1) 0 from hblock (n + 1) 0 le_rfl]
    exact exact_extensionBlockProjection π k r hπ e (n + 1)

theorem exact_at_zero_of_extension (hπ : Function.Surjective π)
    (d : ExtensionTerm G k r 1 →ₗ[ℤ] ExtensionTerm G k r 0)
    (qd : QuotientTerm Q r 1 →ₗ[ℤ] QuotientTerm Q r 0)
    (qε : QuotientTerm Q r 0 →ₗ[ℤ] ℤ)
    (hq : Function.Exact qd qε)
    (hcomm : (extensionProjection π k r 0).comp d = qd.comp (extensionProjection π k r 1))
    (hblock : rowBlockMap (quotientDegree k r 1) (quotientDegree k r 0) d 0 =
      extensionBlockDifferential π k r e 0 0) :
    Function.Exact d (qε.comp (extensionProjection π k r 0)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := (hq (extensionProjection π k r 0 x)).mp hx
    obtain ⟨y, hy⟩ := extensionProjection_surjective π k r hπ 1 v
    let t := x - d y
    have ht : extensionProjection π k r 0 t = 0 := by
      change extensionProjection π k r 0 (x - d y) = 0
      rw [map_sub]
      have hh := LinearMap.congr_fun hcomm y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy, hv] at hh
      rw [hh, sub_self]
    have ht' : extensionBlockProjection π k r 0 (rowRestrict (R := ℤ) (quotientDegree k r 0) 0 t) = 0 := ht
    obtain ⟨w, hw⟩ := (exact_extensionBlockProjection π k r hπ e 0
      (rowRestrict (quotientDegree k r 0) 0 t)).mp ht'
    rw [← hblock, rowBlockMap, LinearMap.comp_apply, LinearMap.comp_apply] at hw
    refine ⟨y + rowInclude (R := ℤ) (quotientDegree k r 1) 0 w, ?_⟩
    rw [map_add]
    have hw' : d (rowInclude (R := ℤ) (quotientDegree k r 1) 0 w) = t := by
      apply Finsupp.ext
      intro i
      have hi : quotientDegree k r 0 i = 0 := Nat.eq_zero_of_le_zero (quotientDegree_le k r 0 i)
      exact congrArg (fun z : ExtensionBlock G k r 0 0 => z ⟨i, hi⟩) hw
    rw [hw']
    dsimp only [t]
    abel
  · rintro ⟨y, rfl⟩
    have hh := LinearMap.congr_fun hcomm y
    change qε ((extensionProjection π k r 0).comp d y) = 0
    rw [hh, LinearMap.comp_apply]
    exact (hq _).mpr ⟨_, rfl⟩

end ExtensionAssembly
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4

private def packedDigit (width : ℕ) (data i : ℕ) : ℕ :=
  (data >>> (width * i)) &&& ((1 <<< width) - 1)

private def pairEntry (data i : ℕ) : ℕ × ℕ × ℕ :=
  let w := packedDigit 27 (data >>> 9) i
  (w &&& 511, (w >>> 9) &&& 511, w >>> 18)

private def pairCount (data : ℕ) : ℕ := data &&& 511

private def pairSearch (data key : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let t := pairEntry data mid
      if key = t.1 then some t.2
      else if key < t.1 then pairSearch data key fuel lo mid
      else pairSearch data key fuel (mid + 1) hi
    else none

private theorem pairSearch_sound (data key fuel lo hi : ℕ) (value : ℕ × ℕ)
    (h : pairSearch data key fuel lo hi = some value) :
    ∃ i, lo ≤ i ∧ i < hi ∧ pairEntry data i = (key, value) := by
  induction fuel generalizing lo hi with
  | zero => simp [pairSearch] at h
  | succ fuel ih =>
    unfold pairSearch at h
    split at h
    next hlt =>
      let mid := (lo + hi) / 2
      let t := pairEntry data mid
      change (if key = t.1 then some t.2 else if key < t.1 then
        pairSearch data key fuel lo mid else pairSearch data key fuel (mid + 1) hi) = _ at h
      have hmid : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
      split at h
      next heq =>
        exact ⟨mid, hmid.1, hmid.2, Prod.ext heq.symm (Option.some.inj h)⟩
      next _ =>
        split at h
        · obtain ⟨i, hi₀, hi₁, ht⟩ := ih lo mid h
          exact ⟨i, hi₀, hi₁.trans hmid.2, ht⟩
        · obtain ⟨i, hi₀, hi₁, ht⟩ := ih (mid + 1) hi h
          exact ⟨i, by omega, hi₁, ht⟩
    next _ => cases h

private def tableBlock (d : ℕ) (bs : List (List ℕ)) (i : ℕ) : ℕ :=
  (((bs[i / 16]?).getD [])[i % 16]?).getD d

private theorem tableBlock_default (d : ℕ) (bs : List (List ℕ)) (i : ℕ)
    (h : 16 * bs.length ≤ i) : tableBlock d bs i = d := by
  have hi : bs.length ≤ i / 16 := by omega
  simp [tableBlock, List.getElem?_eq_none hi]

def packedPairRep (rows : List (List ℕ)) (pair : ℕ × ℕ) : ℕ × ℕ :=
  let data := tableBlock 0 rows pair.1
  (pairSearch data pair.2 10 0 (pairCount data)).getD pair

def checkPairRepRow (test : ℕ → ℕ → ℕ → ℕ → Bool) (rows : List (List ℕ)) (i : ℕ) : Bool :=
  let data := tableBlock 0 rows i
  (List.range (pairCount data)).all fun j =>
    let (b, a', b') := pairEntry data j
    test i b a' b'

theorem packedPairRep_sound {G : Type} [Group G] (word : ℕ → G) (rows : List (List ℕ))
    (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (ht : ∀ i j a b, test i j a b = true → word i * word j = word a * word b)
    (h : ∀ i < 16 * rows.length, checkPairRepRow test rows i = true) (i j : ℕ) :
    word i * word j = word (packedPairRep rows (i, j)).1 * word (packedPairRep rows (i, j)).2 := by
  unfold packedPairRep
  let data := tableBlock 0 rows i
  change _ = word ((pairSearch data j 10 0 (pairCount data)).getD (i, j)).1 *
    word ((pairSearch data j 10 0 (pairCount data)).getD (i, j)).2
  cases he : pairSearch data j 10 0 (pairCount data) with
  | none => rfl
  | some value =>
    obtain ⟨t, _, ht₁, ht₂⟩ := pairSearch_sound data j 10 0 (pairCount data) value he
    have hi : i < 16 * rows.length := by
      by_contra hn
      have hz : data = 0 := by exact tableBlock_default 0 rows i (by omega)
      rw [hz] at ht₁
      exact Nat.not_lt_zero _ ht₁
    have hr := List.all_eq_true.mp (h i hi) t (List.mem_range.mpr ht₁)
    change (let (b, a', b') := pairEntry data t; test i b a' b') = true at hr
    rw [ht₂] at hr
    exact ht i j value.1 value.2 hr

def unpackCoeffTable (data : ℕ) : CoeffTable :=
  let width := (data &&& 7) + 1
  (List.range 40).map fun i =>
    let x := packedDigit width (data >>> 3) i
    if x % 2 = 0 then (x / 2 : ℕ) else -(Int.ofNat (x / 2 + 1))

private def packedCoeffAt (bits : List (List ℕ)) (i : ℕ) : CoeffTable :=
  unpackCoeffTable (tableBlock 17 bits i)

private def pcWordAt (words : Array PcWord) (i : ℕ) : PcWord := words[i]?.getD []

def checkWordCoefficients (words : Array PcWord) (bits : List (List ℕ)) (i : ℕ) : Bool :=
  (evalPcTableFast (pcWordAt words i)).val == packedCoeffAt bits i

private theorem packedOne : unpackCoeffTable 17 = tableOne := by decide +kernel

theorem checkedWordCoefficients (words : Array PcWord) (bits : List (List ℕ))
    (he : words.size ≤ 16 * bits.length)
    (hword : ∀ i < 16 * bits.length, checkWordCoefficients words bits i = true) (i : ℕ) :
    (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i := by
  by_cases hi : i < 16 * bits.length
  · rw [evalPcTable_eq_fast]
    exact beq_iff_eq.mp (hword i hi)
  · have hi' : words.size ≤ i := by omega
    rw [pcWordAt, packedCoeffAt, Array.getElem?_eq_none hi', tableBlock_default 17 bits i (by omega), packedOne]
    rfl

def checkWordProduct (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  ((tableMul (packedCoeffAt bits i) (packedCoeffAt bits j)).take n) ==
    ((tableMul (packedCoeffAt bits a) (packedCoeffAt bits b)).take n)

private def packedSignedDigit (data i : ℕ) : ℤ :=
  let width := (data &&& 7) + 1
  let x := ((data >>> 3) >>> (width * i)) &&& ((1 <<< width) - 1)
  if x % 2 = 0 then (x / 2 : ℕ) else -(Int.ofNat (x / 2 + 1))

private theorem tableAt_unpackCoeffTable (data i : ℕ) :
    tableAt (unpackCoeffTable data) i = if i < 40 then packedSignedDigit data i else 0 := by
  change (((List.range 40).map (packedSignedDigit data))[i]?).getD 0 = _
  by_cases h : i < 40
  · rw [if_pos h, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
    simp only [List.getElem_range, Option.map_some, Option.getD_some]
  · rw [if_neg h, List.getElem?_map, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    rfl

private def packedTableAt (data i : ℕ) : ℤ :=
  if i < 40 then packedSignedDigit data i else 0

private theorem packedTableAt_eq (bits : List (List ℕ)) (i j : ℕ) :
    packedTableAt (tableBlock 17 bits i) j = tableAt (packedCoeffAt bits i) j := by
  rw [packedCoeffAt, tableAt_unpackCoeffTable]
  rfl

def checkWordProductFast (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  let coeff (i j : ℕ) (s : List (ℕ × ℕ)) :=
    (s.map fun (p, q) => packedTableAt (tableBlock 17 bits i) p *
      packedTableAt (tableBlock 17 bits j) q).sum
  ((wordSplitTable.take n).map (coeff i j)) == ((wordSplitTable.take n).map (coeff a b))

theorem checkWordProductFast_eq (bits : List (List ℕ)) (n i j a b : ℕ) :
    checkWordProductFast bits n i j a b = checkWordProduct bits n i j a b := by
  simp only [checkWordProductFast, checkWordProduct, tableMul, List.map_take, packedTableAt_eq]

private theorem truncCoeff_prefix_ext {u v : Trunc3}
    (h : (truncCoeffs u).take 13 = (truncCoeffs v).take 13) :
    TruncAlg.restrict (show 2 ≤ 3 by decide) u =
      TruncAlg.restrict (show 2 ≤ 3 by decide) v := by
  apply TruncAlg.ext
  intro w
  let w' : {w : List (Fin 3) // w.length ≤ 3} := ⟨w.val, w.property.trans (by decide)⟩
  have hw : w' ∈ boundedWords.take 13 := by
    obtain ⟨l, hl⟩ := w
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · change (⟨[], by decide⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      decide +kernel
    · change (⟨[a], by simp⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      fin_cases a <;> decide +kernel
    · change (⟨[a, b], by simp⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      fin_cases a <;> fin_cases b <;> decide +kernel
    · simp at hl
  simp only [truncCoeffs, ← List.map_take] at h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hw
  have hd := congrArg (fun l : List ℤ => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some,
    Option.some.injEq] at hd
  exact hd

theorem evalPcWord_product_eq_of_prefix {u v u' v' : PcWord} {a b a' b' : CoeffTable}
    (ha : (evalPcTable u).val = a) (hb : (evalPcTable v).val = b)
    (ha' : (evalPcTable u').val = a') (hb' : (evalPcTable v').val = b')
    (h : (tableMul a b).take 13 = (tableMul a' b').take 13) :
    evalPcWord 2 u * evalPcWord 2 v = evalPcWord 2 u' * evalPcWord 2 v' := by
  have he := truncCoeff_prefix_ext (u := (freeNilpotentMagnus 3 3 (evalPcWord 3 u * evalPcWord 3 v)).val)
    (v := (freeNilpotentMagnus 3 3 (evalPcWord 3 u' * evalPcWord 3 v')).val) (by
      change (unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 u * evalPcWord 3 v))).val.take 13 =
        (unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 u' * evalPcWord 3 v'))).val.take 13
      simp only [map_mul, unitTable_mul, unitTable_evalPcWord, unitTableMul,
        ha, hb, ha', hb', h])
  let π := freeNilpotentProjection 3 (show 2 ≤ 3 by decide)
  have he' : freeNilpotentMagnus 3 2 (π (evalPcWord 3 u * evalPcWord 3 v)) =
      freeNilpotentMagnus 3 2 (π (evalPcWord 3 u' * evalPcWord 3 v')) := by
    apply Units.ext
    simp only [π, freeNilpotentMagnus_projection, Units.coe_map]
    exact he
  exact (by simpa only [π, map_mul, evalPcWord_project] using freeNilpotentMagnus_injective 3 2 he')

theorem checkWordProduct_sound₂ (words : Array PcWord) (bits : List (List ℕ))
    (hw : ∀ i, (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i)
    (i j a b : ℕ) (h : checkWordProduct bits 13 i j a b = true) :
    evalPcWord 2 (pcWordAt words i) * evalPcWord 2 (pcWordAt words j) =
      evalPcWord 2 (pcWordAt words a) * evalPcWord 2 (pcWordAt words b) :=
  evalPcWord_product_eq_of_prefix (hw i) (hw j) (hw a) (hw b) (beq_iff_eq.mp h)

private theorem tableMul_length (a b : CoeffTable) : (tableMul a b).length = 40 := by
  unfold tableMul
  rw [List.length_map]
  rfl

theorem checkWordProduct_sound₃ (words : Array PcWord) (bits : List (List ℕ))
    (hw : ∀ i, (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i)
    (i j a b : ℕ) (h : checkWordProduct bits 40 i j a b = true) :
    evalPcWord 3 (pcWordAt words i) * evalPcWord 3 (pcWordAt words j) =
      evalPcWord 3 (pcWordAt words a) * evalPcWord 3 (pcWordAt words b) := by
  apply evalPcWord_product_eq_of_table (hw i) (hw j) (hw a) (hw b)
  have ht := beq_iff_eq.mp h
  change ((tableMul (packedCoeffAt bits i) (packedCoeffAt bits j)).take 40) =
    ((tableMul (packedCoeffAt bits a) (packedCoeffAt bits b)).take 40) at ht
  simpa only [List.take_of_length_le (tableMul_length _ _).le] using ht
end OMA.Mo288986

namespace OMA.Mo288986

open CategoryTheory

private def radixPartition {I : Type*} (key : I → ℕ) : ℕ → List I → List I
  | 0, terms => terms
  | _, [] => []
  | _, [t] => [t]
  | bits + 1, a :: b :: terms =>
    let (left, right) := (a :: b :: terms).partition (fun t => (key t).testBit bits)
    radixPartition key bits left ++ radixPartition key bits right

private theorem radixPartition_perm {I : Type*} (key : I → ℕ) (bits : ℕ) (terms : List I) :
    (radixPartition key bits terms).Perm terms := by
  induction bits generalizing terms with
  | zero => exact List.Perm.refl _
  | succ bits ih =>
    rcases terms with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · exact List.Perm.nil
    · exact List.Perm.refl _
    · simp only [radixPartition, List.partition_eq_filter_filter]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def radixConsolidate {I : Type*} [DecidableEq I] (key : I → ℕ) (ts : List (I × ℤ)) :
    List (I × ℤ) :=
  combineSparse (radixPartition (key ∘ Prod.fst) 30 ts)

theorem sum_radixConsolidate {I A : Type*} [DecidableEq I] [AddCommGroup A] (key : I → ℕ)
    (v : I → A) (ts : List (I × ℤ)) :
    ((radixConsolidate key ts).map fun t => t.2 • v t.1).sum =
      (ts.map fun t => t.2 • v t.1).sum := by
  rw [radixConsolidate, sum_combineSparse]
  exact ((radixPartition_perm _ _ _).map _).sum_eq
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp CategoryTheory

noncomputable def liftColumns {G I J : Type} [Group G]
    (c : I → J →₀ MonoidAlgebra ℤ G) :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] J →₀ MonoidAlgebra ℤ G :=
  (Rep.freeLift ℤ G (Rep.free ℤ G J) c).hom.toLinearMap

theorem liftColumns_single {G I J : Type} [Group G] (c : I → J →₀ MonoidAlgebra ℤ G)
    (i : I) (g : G) (a : ℤ) :
    liftColumns c (Finsupp.single i (MonoidAlgebra.single g a)) =
      a • Representation.free ℤ G J g (c i) :=
  Representation.freeLift_single_single (σ := Representation.free ℤ G J) i g a c

private theorem free_apply_at {G J : Type} [Group G] (g : G) (x : J →₀ MonoidAlgebra ℤ G) (j : J) :
    (Representation.free ℤ G J g x) j = Representation.leftRegular ℤ G g (x j) := by
  have h : Representation.free ℤ G J g =
      Finsupp.mapRange.linearMap (α := J) (Representation.leftRegular ℤ G g) := by
    apply Finsupp.lhom_ext
    intro i a
    rw [Representation.finsupp_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rw [h, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

theorem free_mem_rowFiltration {G J : Type} [Group G] (q : J → ℕ) (b : ℕ)
    (g : G) (x : J →₀ MonoidAlgebra ℤ G) (hx : x ∈ rowFiltration (R := ℤ) q b) :
    Representation.free ℤ G J g x ∈ rowFiltration (R := ℤ) q b := by
  rw [mem_rowFiltration_iff] at hx ⊢
  intro j hj
  rw [free_apply_at, hx j hj, map_zero]

theorem rowRestrict_free_action {G J : Type} [Group G] (q : J → ℕ) (b : ℕ)
    (g : G) (x : J →₀ MonoidAlgebra ℤ G) :
    rowRestrict (R := ℤ) q b (Representation.free ℤ G J g x) =
      Representation.free ℤ G (RowBlock q b) g (rowRestrict (R := ℤ) q b x) := by
  apply Finsupp.ext
  intro j
  rw [rowRestrict_apply, free_apply_at, free_apply_at, rowRestrict_apply]

theorem liftColumns_preserve_rowFiltration {G I J : Type} [Group G]
    (p : I → ℕ) (q : J → ℕ) (c : I → J →₀ MonoidAlgebra ℤ G)
    (h : ∀ i, c i ∈ rowFiltration (R := ℤ) q (p i + 1))
    (b : ℕ) (x : I →₀ MonoidAlgebra ℤ G) (hx : x ∈ rowFiltration (R := ℤ) p b) :
    liftColumns c x ∈ rowFiltration (R := ℤ) q b := by
  refine map_rowFiltration_of_columns p q (liftColumns c) ?_ b hx
  intro i a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change liftColumns c (Finsupp.single i (MonoidAlgebra.single g 1)) ∈ _
    rw [liftColumns_single, one_smul]
    exact free_mem_rowFiltration q _ g _ (h i)
  | add a₁ a₂ h₁ h₂ =>
    rw [Finsupp.single_add, map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul a a' ha =>
    rw [← Finsupp.smul_single, map_smul]
    exact Submodule.smul_mem _ a ha

theorem decodeColumn_mem_rowFiltration {G J : Type} [Group G]
    (q : J → ℕ) (b : ℕ) (row : ℕ → J) (word : ℕ → G) (terms : List SparseTerm)
    (h : ∀ t ∈ terms, q (row t.1) < b) :
    decodeColumn row word terms ∈ rowFiltration (R := ℤ) q b := by
  induction terms with
  | nil => exact Submodule.zero_mem _
  | cons t ts ih =>
    change Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2) +
      decodeColumn row word ts ∈ _
    exact Submodule.add_mem _ (Finsupp.single_mem_supported ℤ _ (h t (List.mem_cons_self)))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem liftColumns_comp_eq_zero {G I J K : Type} [Group G]
    (c : I → J →₀ MonoidAlgebra ℤ G) (a : J → K →₀ MonoidAlgebra ℤ G)
    (h : ∀ i, liftColumns a (c i) = 0) : (liftColumns a).comp (liftColumns c) = 0 := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, LinearMap.zero_apply, map_smul]
  have he : liftColumns a (Representation.free ℤ G J g (c i)) =
      Representation.free ℤ G K g (liftColumns a (c i)) :=
    LinearMap.congr_fun ((Rep.freeLift ℤ G (Rep.free ℤ G K) a).hom.isIntertwining' g) (c i)
  rw [he, h, map_zero, smul_zero]

private theorem extensionProjection_free_action {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (g : G) (x : ExtensionTerm G k r n) :
    extensionProjection π k r n (Representation.free ℤ G _ g x) =
      Representation.free ℤ Q _ (π g) (extensionProjection π k r n x) := by
  let a := extensionProjection π k r n
  have he : a.comp (Representation.free ℤ G _ g) =
      (Representation.free ℤ Q _ (π g)).comp a := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro t
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
      free_action_single, a, extensionProjection_single, map_mul]
    split
    · rw [free_action_single]
    · rw [map_zero]
  exact LinearMap.congr_fun he x

theorem extensionProjection_liftColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (c : Fin (ExtensionRank k r (n + 1)) → ExtensionTerm G k r n)
    (cq : Fin (r (n + 1)) → Fin (r n) →₀ MonoidAlgebra ℤ Q)
    (h : ∀ i, extensionProjection π k r n (c i) =
      if h : quotientDegree k r (n + 1) i = n + 1 then
        cq (extensionBlockEquiv k r (n + 1) 0 ⟨i, h⟩).1
      else 0) :
    (extensionProjection π k r n).comp (liftColumns c) =
      (liftColumns cq).comp (extensionProjection π k r (n + 1)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, map_smul, extensionProjection_free_action, extensionProjection_single, h]
  split
  · rw [liftColumns_single]
  · rw [map_zero, smul_zero, map_zero]

theorem rowBlockMap_liftColumns {G I J : Type} [Group G]
    (p : I → ℕ) (q : J → ℕ) (c : I → J →₀ MonoidAlgebra ℤ G) (b : ℕ) :
    rowBlockMap p q (liftColumns c) b =
      liftColumns (fun i : RowBlock p b => rowRestrict (R := ℤ) q b (c i.val)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [rowBlockMap, LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, rowInclude_single, map_smul, rowRestrict_free_action]

private theorem domLCongr_free_action {G I J : Type} [Group G] (e : I ≃ J) (g : G)
    (x : I →₀ MonoidAlgebra ℤ G) :
    Finsupp.domLCongr (R := ℤ) e (Representation.free ℤ G I g x) =
      Representation.free ℤ G J g (Finsupp.domLCongr (R := ℤ) e x) := by
  have h : (Finsupp.domLCongr (R := ℤ) e).toLinearMap.comp (Representation.free ℤ G I g) =
      (Representation.free ℤ G J g).comp (Finsupp.domLCongr (R := ℤ) e).toLinearMap := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.finsupp_single,
      Finsupp.domLCongr_single]
  exact LinearMap.congr_fun h x

private theorem reindex_liftColumns {G I J I' J' : Type} [Group G]
    (eI : I ≃ I') (eJ : J ≃ J') (c : I' → J' →₀ MonoidAlgebra ℤ G) :
    (Finsupp.domLCongr (R := ℤ) eJ.symm).toLinearMap.comp
      ((liftColumns c).comp (Finsupp.domLCongr (R := ℤ) eI).toLinearMap) =
        liftColumns (fun i => Finsupp.domLCongr (R := ℤ) eJ.symm (c (eI i))) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, LinearEquiv.coe_coe, Finsupp.domLCongr_single, map_smul,
    domLCongr_free_action]

theorem extensionBlockDifferential_liftColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    let E₀ := extensionBlockEquiv k r p q
    let E₁ := extensionBlockEquiv k r p (q + 1)
    extensionBlockDifferential π k r e p q =
      liftColumns (fun i => (Finsupp.domLCongr (R := ℤ) E₀).symm
        (cubicalGroupColumn k q axes (E₁ i).1 (E₁ i).2)) := by
  dsimp only
  exact reindex_liftColumns (extensionBlockEquiv k r p (q + 1)) (extensionBlockEquiv k r p q)
    (fun t => cubicalGroupColumn k q (fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) t.1 t.2)

theorem rowBlockMap_of_verticalColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) (correction : Fin (ExtensionRank k r (p + (q + 1))) → ExtensionTerm G k r (p + q))
    (hc : ∀ i, correction i ∈ rowFiltration (R := ℤ) (quotientDegree k r (p + q))
      (quotientDegree k r (p + (q + 1)) i)) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q))
      (liftColumns (fun i => extensionVerticalColumn k r (p + q) axes i + correction i)) p =
        extensionBlockDifferential π k r e p q := by
  dsimp only
  rw [rowBlockMap_liftColumns, extensionBlockDifferential_liftColumns]
  apply congrArg liftColumns
  funext i
  have hi := hc i.val
  rw [i.property] at hi
  rw [map_add, rowRestrict_eq_zero_of_mem _ _ hi, add_zero]
  obtain ⟨⟨a, c⟩, rfl⟩ := (extensionBlockEquiv k r p (q + 1)).symm.surjective i
  rw [(extensionBlockEquiv k r p (q + 1)).apply_symm_apply, extensionVerticalColumn_at_block,
    rowRestrict_rowInclude]
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986

theorem kernel21Generator_val_index (j : Fin 3) :
    (kernel21Generator j : FreeNilpotent 3 2) =
      freeNilpotentN3Generator 2 ⟨j.val + 3, by omega⟩ := by
  fin_cases j <;> rfl

theorem kernel32Generator_val_index (j : Fin 8) :
    (kernel32Generator j : FreeNilpotent 3 3) =
      freeNilpotentN3Generator 3 ⟨j.val + 6, by omega⟩ := by
  fin_cases j <;> rfl

theorem n3Generator_eq_one_class_two (i : Fin 14) (h : 6 ≤ i.val) :
    freeNilpotentN3Generator 2 i = 1 := by
  let j : Fin 8 := ⟨i.val - 6, by omega⟩
  have he : (⟨j.val + 6, by omega⟩ : Fin 14) = i := Fin.ext (by dsimp [j]; omega)
  have hh := (kernel32Generator j).property
  change freeNilpotentProjection 3 (Nat.le_succ 2) (kernel32Generator j : FreeNilpotent 3 3) = 1 at hh
  rw [kernel32Generator_val_index, he, freeNilpotentProjection_n3Generator] at hh
  exact hh

theorem n3Generator_eq_one_class_one (i : Fin 14) (h : 3 ≤ i.val) :
    freeNilpotentN3Generator 1 i = 1 := by
  by_cases hl : i.val < 6
  · let j : Fin 3 := ⟨i.val - 3, by omega⟩
    have he : (⟨j.val + 3, by omega⟩ : Fin 14) = i := Fin.ext (by dsimp [j]; omega)
    have hh := (kernel21Generator j).property
    change freeNilpotentProjection 3 (Nat.le_succ 1) (kernel21Generator j : FreeNilpotent 3 2) = 1 at hh
    rw [kernel21Generator_val_index, he, freeNilpotentProjection_n3Generator] at hh
    exact hh
  · have hh := congrArg (freeNilpotentProjection 3 (Nat.le_succ 1))
      (n3Generator_eq_one_class_two i (Nat.le_of_not_gt hl))
    simpa only [freeNilpotentProjection_n3Generator, map_one] using hh

def cutPcWord (limit : ℕ) (w : PcWord) : PcWord :=
  w.filter fun t => t.1.val < limit

private theorem evalPcWord_cut (n limit : ℕ)
    (h : ∀ i : Fin 14, limit ≤ i.val → freeNilpotentN3Generator n i = 1) (w : PcWord) :
    evalPcWord n (cutPcWord limit w) = evalPcWord n w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, z⟩ := t
    by_cases hi : i.val < limit
    · have hcons : cutPcWord limit ((i, z) :: w) = (i, z) :: cutPcWord limit w := by
        simp [cutPcWord, hi]
      rw [hcons]
      simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
    · have hcons : cutPcWord limit ((i, z) :: w) = cutPcWord limit w := by
        simp [cutPcWord, hi]
      rw [hcons, ih]
      simp [evalPcWord, h i (Nat.le_of_not_gt hi)]

theorem evalPcWord_cut_to_two (w : PcWord) :
    evalPcWord 2 (cutPcWord 6 w) = freeNilpotentProjection 3 (Nat.le_succ 2) (evalPcWord 3 w) :=
  (evalPcWord_cut 2 6 n3Generator_eq_one_class_two w).trans
    (evalPcWord_project (Nat.le_succ 2) w).symm

theorem evalPcWord_cut_to_one (w : PcWord) :
    evalPcWord 1 (cutPcWord 3 w) = freeNilpotentProjection 3 (Nat.le_succ 1) (evalPcWord 2 w) :=
  (evalPcWord_cut 1 3 n3Generator_eq_one_class_one w).trans
    (evalPcWord_project (Nat.le_succ 1) w).symm
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

def quotientColumnTerms (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (row : ℕ → Fin (ExtensionRank k r n)) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (terms : List SparseTerm) : List ((Fin (r n) × PcWord) × ℤ) :=
  terms.filterMap fun (i, j, z) =>
    if h : quotientDegree k r n (row i) = n then
      some (((extensionBlockEquiv k r n 0 ⟨row i, h⟩).1, cut (word j)), z)
    else none

noncomputable def decodeWordTerms {Q I : Type} [Group Q] (eval : PcWord → Q)
    (terms : List ((I × PcWord) × ℤ)) : I →₀ MonoidAlgebra ℤ Q :=
  (terms.map fun t => t.2 • Finsupp.single t.1.1 (MonoidAlgebra.single (eval t.1.2) 1)).sum

theorem extensionProjection_decodeColumn {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (row : ℕ → Fin (ExtensionRank k r n))
    (word : ℕ → PcWord) (eval : PcWord → G) (evalQ : PcWord → Q) (cut : PcWord → PcWord)
    (hcut : ∀ w, π (eval w) = evalQ (cut w)) (terms : List SparseTerm) :
    extensionProjection π k r n (decodeColumn row (eval ∘ word) terms) =
      decodeWordTerms evalQ (quotientColumnTerms k r n row word cut terms) := by
  induction terms with
  | nil => exact map_zero _
  | cons t ts ih =>
    obtain ⟨i, j, z⟩ := t
    change extensionProjection π k r n (Finsupp.single (row i) (MonoidAlgebra.single (eval (word j)) z) +
      decodeColumn row (eval ∘ word) ts) = _
    rw [map_add, ih, extensionProjection_single, hcut]
    simp only [quotientColumnTerms, List.filterMap_cons]
    split
    · simp [decodeWordTerms, Finsupp.smul_single, MonoidAlgebra.smul_single]
    · exact zero_add _

theorem decodeWordTerms_add_eq_zero {Q I : Type} [Group Q] [DecidableEq I]
    (eval : PcWord → Q) (ts us : List ((I × PcWord) × ℤ)) (key : I × PcWord → ℕ)
    (h : radixConsolidate key (ts ++ us) = []) :
    decodeWordTerms eval ts = -decodeWordTerms eval us := by
  have hsum := sum_radixConsolidate key (fun (i, w) =>
    (Finsupp.single i (MonoidAlgebra.single (eval w) 1) : I →₀ MonoidAlgebra ℤ Q)) (ts ++ us)
  rw [h, List.map_nil, List.sum_nil, List.map_append, List.sum_append] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm

theorem extensionProjection_eq_zero_of_mem_filtration {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n b : ℕ) (x : ExtensionTerm G k r n)
    (h : x ∈ rowFiltration (R := ℤ) (quotientDegree k r n) b) (hb : b ≤ n) :
    extensionProjection π k r n x = 0 := by
  have h' : x ∈ rowFiltration (R := ℤ) (quotientDegree k r n) n :=
    Finsupp.supported_mono (fun _ hx => Nat.lt_of_lt_of_le hx hb) h
  rw [extensionProjection, LinearMap.comp_apply, rowRestrict_eq_zero_of_mem _ _ h', map_zero]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

private abbrev N31 := FreeNilpotent 3 1
private abbrev baseπ : N31 →* PUnit.{1} := 1
private def baseSection (_ : PUnit.{1}) : N31 := 1
private def unitPair : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)

private theorem baseSection_right : Function.RightInverse baseSection baseπ := fun _ => rfl

private def baseKernel : N31 ≃* baseπ.ker where
  toFun g := ⟨g, rfl⟩
  invFun g := g.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private noncomputable def baseLattice : Multiplicative (Fin 3 → ℤ) ≃* baseπ.ker :=
  (freeNilpotentOneEquiv 3).symm.trans baseKernel

noncomputable def baseAxes (i : Fin 3) : N31 :=
  baseLattice (Multiplicative.ofAdd (Pi.single i 1))

theorem baseAxes_generator (i : Fin 3) :
    baseAxes i = freeNilpotentN3Generator 1 (i.castLE (by decide)) := by
  have h : baseAxes i = freeNilpotentMk 3 1 (FreeGroup.of i) :=
    (freeNilpotentOneEquiv 3).symm_apply_eq.mpr (freeNilpotentOneEquiv_generator 3 i).symm
  exact h.trans (by fin_cases i <;> rfl)

abbrev BaseTerm (n : ℕ) := PUnit.{1} × CubeShape 3 n →₀ MonoidAlgebra ℤ N31

noncomputable def baseDifferential (n : ℕ) : BaseTerm (n + 1) →ₗ[ℤ] BaseTerm n :=
  cubicalGroupDifferential 3 n baseAxes

private noncomputable def baseCosets (n : ℕ) :
    BaseTerm n ≃ₗ[ℤ] (PUnit.{1} × PUnit.{1}) →₀ (cubicalResolution 3).term n :=
  cosetBlockEquiv baseπ baseSection baseSection_right 3 n baseLattice

noncomputable def baseAugmentation : BaseTerm 0 →ₗ[ℤ] ℤ :=
  (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp (cosetBlockProjection baseπ 3)

private theorem baseCosets_differential (n : ℕ) :
    (baseCosets n).toLinearMap.comp (baseDifferential n) =
      (Finsupp.mapRange.linearMap ((cubicalResolution 3).differential n)).comp (baseCosets (n + 1)).toLinearMap :=
  cosetBlockEquiv_cubicalGroupDifferential baseπ baseSection baseSection_right 3 n baseLattice

private theorem baseCosets_augmentation :
    baseAugmentation =
      (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp
        ((Finsupp.mapRange.linearMap (cubicalResolution 3).augmentation).comp (baseCosets 0).toLinearMap) :=
  congrArg ((Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp)
    (cosetBlockProjection_eq_aug baseπ baseSection baseSection_right 3 baseLattice)

theorem exact_baseDifferential (n : ℕ) :
    Function.Exact (baseDifferential (n + 1)) (baseDifferential n) := by
  have hd := congrArg LinearMap.toAddMonoidHom (baseCosets_differential (n + 1)).symm
  have hf := congrArg LinearMap.toAddMonoidHom (baseCosets_differential n).symm
  let d := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential (n + 1))
  let f := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential n)
  exact (Function.Exact.iff_of_ladder_addEquiv (baseCosets (n + 2)).toAddEquiv
    (baseCosets (n + 1)).toAddEquiv (baseCosets n).toAddEquiv
    (f₁₂ := (baseDifferential (n + 1)).toAddMonoidHom) (f₂₃ := (baseDifferential n).toAddMonoidHom)
    (g₁₂ := d.toAddMonoidHom) (g₂₃ := f.toAddMonoidHom) hd hf).mp
    (exact_finsupp_mapRange _ _ ((cubicalResolution 3).exact_differential n))

theorem exact_baseAugmentation : Function.Exact (baseDifferential 0) baseAugmentation := by
  let e := (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).symm
  have h : e.toLinearMap.comp baseAugmentation =
      (Finsupp.mapRange.linearMap (cubicalResolution 3).augmentation).comp (baseCosets 0).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [baseCosets_augmentation]
    exact e.apply_symm_apply _
  let d := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential 0)
  let f := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) (cubicalResolution 3).augmentation
  exact (Function.Exact.iff_of_ladder_addEquiv (baseCosets 1).toAddEquiv
    (baseCosets 0).toAddEquiv e.toAddEquiv
    (f₁₂ := (baseDifferential 0).toAddMonoidHom) (f₂₃ := baseAugmentation.toAddMonoidHom)
    (g₁₂ := d.toAddMonoidHom) (g₂₃ := f.toAddMonoidHom)
    (congrArg LinearMap.toAddMonoidHom (baseCosets_differential 0).symm)
    (congrArg LinearMap.toAddMonoidHom h.symm)).mp
    (exact_finsupp_mapRange _ _ (cubicalResolution 3).exact_augmentation)

noncomputable def baseNumbering (n : ℕ) : Fin (cubeShapeRank 3 n) ≃ PUnit.{1} × CubeShape 3 n where
  toFun i := (PUnit.unit, cubeShapeFinEquiv 3 n i)
  invFun x := (cubeShapeFinEquiv 3 n).symm x.2
  left_inv := (cubeShapeFinEquiv 3 n).symm_apply_apply
  right_inv x := Prod.ext (Subsingleton.elim _ _) ((cubeShapeFinEquiv 3 n).apply_symm_apply x.2)

private noncomputable def numberBaseRows (n : ℕ) :
    (Fin (cubeShapeRank 3 n) →₀ MonoidAlgebra ℤ N31) ≃ₗ[ℤ] BaseTerm n :=
  Finsupp.domLCongr (baseNumbering n)

noncomputable def numberedBaseDifferential (n : ℕ) :
    (Fin (cubeShapeRank 3 (n + 1)) →₀ MonoidAlgebra ℤ N31) →ₗ[ℤ]
      Fin (cubeShapeRank 3 n) →₀ MonoidAlgebra ℤ N31 :=
  (numberBaseRows n).symm.toLinearMap.comp ((baseDifferential n).comp (numberBaseRows (n + 1)).toLinearMap)

noncomputable def numberedBaseAugmentation :
    (Fin (cubeShapeRank 3 0) →₀ MonoidAlgebra ℤ N31) →ₗ[ℤ] ℤ :=
  baseAugmentation.comp (numberBaseRows 0).toLinearMap

theorem exact_numberedBaseDifferential (n : ℕ) :
    Function.Exact (numberedBaseDifferential (n + 1)) (numberedBaseDifferential n) := by
  intro x
  let e (i : ℕ) := numberBaseRows i
  change (e n).symm (baseDifferential n (e (n + 1) x)) = 0 ↔
    ∃ y, (e (n + 1)).symm (baseDifferential (n + 1) (e (n + 2) y)) = x
  constructor
  · intro hx
    have hz := (e n).symm.injective (hx.trans (e n).symm.map_zero.symm)
    obtain ⟨y, hy⟩ := (exact_baseDifferential n _).mp hz
    exact ⟨(e (n + 2)).symm y, by rw [LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨y, rfl⟩
    rw [LinearEquiv.apply_symm_apply, (exact_baseDifferential n _).mpr ⟨_, rfl⟩, map_zero]

theorem exact_numberedBaseAugmentation :
    Function.Exact (numberedBaseDifferential 0) numberedBaseAugmentation := by
  intro x
  let e (i : ℕ) := numberBaseRows i
  change baseAugmentation (e 0 x) = 0 ↔ ∃ y, (e 0).symm (baseDifferential 0 (e 1 y)) = x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (exact_baseAugmentation _).mp hx
    exact ⟨(e 1).symm y, by rw [LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨y, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (exact_baseAugmentation _).mpr ⟨_, rfl⟩
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

private theorem cubeShapeRank_zero (k : ℕ) : cubeShapeRank k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem extensionBlockEquiv_top_val (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (a : Fin (r n)) (c : CubeShape k 0) :
    (((extensionBlockEquiv k r n 0).symm (a, c)).val).val = a.val := by
  rw [extensionBlockEquiv_symm_val]
  rw [extensionIndexEquiv, Equiv.symm_trans, Equiv.trans_apply, Equiv.symm_symm, finSigmaFinEquiv_apply]
  have aux (b : Fin (cubeShapeRank k 0)) : b.val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.isLt.trans_eq (cubeShapeRank_zero k)))
  change (∑ i : Fin 0, _) + (_ + cubeShapeRank k 0 * a.val) = a.val
  rw [aux]
  simp [cubeShapeRank_zero]

theorem quotientDegree_eq_top_iff (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r n)) :
    quotientDegree k r n i = n ↔ i.val < r n := by
  constructor
  · intro h
    let j := extensionBlockEquiv k r n 0 ⟨i, h⟩
    have hj : (extensionBlockEquiv k r n 0).symm j = ⟨i, h⟩ :=
      (extensionBlockEquiv k r n 0).symm_apply_apply _
    have hv := extensionBlockEquiv_top_val k r n j.1 j.2
    rw [Prod.mk.eta, hj] at hv
    exact hv ▸ j.1.isLt
  · intro hi
    let e := extensionBlockEquiv k r n 0
    let j := e.symm (⟨i.val, hi⟩, emptyShape k)
    have hji : j.val = i := Fin.ext (extensionBlockEquiv_top_val k r n ⟨i.val, hi⟩ _)
    exact hji ▸ j.property

theorem extensionBlockEquiv_top_fst (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r n)) (h : quotientDegree k r n i = n) :
    (extensionBlockEquiv k r n 0 ⟨i, h⟩).1.val = i.val := by
  let e := extensionBlockEquiv k r n 0
  let j := e ⟨i, h⟩
  have hv := extensionBlockEquiv_top_val k r n j.1 j.2
  rw [Prod.mk.eta, show (extensionBlockEquiv k r n 0).symm j = ⟨i, h⟩ from e.symm_apply_apply _] at hv
  exact hv.symm

theorem lmapDomain_decodeWordTerms {G I J : Type} [Group G] (f : I → J)
    (eval : PcWord → G) (ts : List ((I × PcWord) × ℤ)) :
    Finsupp.lmapDomain (MonoidAlgebra ℤ G) ℤ f (decodeWordTerms eval ts) =
      decodeWordTerms eval (ts.map fun ((i, w), z) => ((f i, w), z)) := by
  simp only [decodeWordTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => ts.map g)
  funext t
  rcases t with ⟨⟨i, w⟩, z⟩
  simp [Finsupp.lmapDomain_apply]

theorem decodeWordTerms_column {G I : Type} [Group G] (row : ℕ → I)
    (words : ℕ → PcWord) (eval : PcWord → G) (ts : List SparseTerm) :
    decodeColumn row (eval ∘ words) ts =
      decodeWordTerms eval (ts.map fun (i, w, z) => ((row i, words w), z)) := by
  unfold decodeColumn decodeWordTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => ts.map g)
  funext t
  rcases t with ⟨i, w, z⟩
  simp [Function.comp_def, Finsupp.smul_single, MonoidAlgebra.smul_single]
  rfl

def projectRawTerms (r : ℕ) (row : ℕ → ℕ) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (ts : List SparseTerm) : List ((ℕ × PcWord) × ℤ) :=
  ts.filterMap fun (i, w, z) => if row i < r then some ((row i, cut (word w)), z) else none

theorem projectRawTerms_eq (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (row : ℕ → Fin (ExtensionRank k r n)) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (ts : List SparseTerm) :
    (quotientColumnTerms k r n row word cut ts).map (fun ((i, w), z) => ((i.val, w), z)) =
      projectRawTerms (r n) (fun i => (row i).val) word cut ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i, j, z⟩ := t
    simp only [quotientColumnTerms, projectRawTerms, List.filterMap_cons]
    by_cases h : quotientDegree k r n (row i) = n
    · rw [dif_pos h, if_pos ((quotientDegree_eq_top_iff k r n _).mp h), List.map_cons,
        extensionBlockEquiv_top_fst]
      exact congrArg (List.cons ((row i |>.val, cut (word j)), z)) ih
    · rw [dif_neg h, if_neg (fun h' => h ((quotientDegree_eq_top_iff k r n _).mpr h'))]
      exact ih

theorem extensionProjection_decode_eq_neg_of_raw {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (row : ℕ → Fin (ExtensionRank k r n))
    (words : ℕ → PcWord) (eval : PcWord → G) (evalQ : PcWord → Q) (cut : PcWord → PcWord)
    (hcut : ∀ w, π (eval w) = evalQ (cut w)) (ts : List SparseTerm)
    (qs : List ((Fin (r n) × PcWord) × ℤ)) (key : ℕ × PcWord → ℕ)
    (h : radixConsolidate key (projectRawTerms (r n) (fun i => (row i).val) words cut ts ++
      qs.map (fun ((i, w), z) => ((i.val, w), z))) = []) :
    extensionProjection π k r n (decodeColumn row (eval ∘ words) ts) =
      -decodeWordTerms evalQ qs := by
  rw [extensionProjection_decodeColumn π k r n row words eval evalQ cut hcut]
  apply Finsupp.mapDomain_injective Fin.val_injective
  change Finsupp.lmapDomain (MonoidAlgebra ℤ Q) ℤ Fin.val _ =
    Finsupp.lmapDomain (MonoidAlgebra ℤ Q) ℤ Fin.val _
  rw [map_neg, lmapDomain_decodeWordTerms, lmapDomain_decodeWordTerms, projectRawTerms_eq]
  exact decodeWordTerms_add_eq_zero evalQ _ _ key h
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

noncomputable def ringRowsAugmentation {G I : Type} [Group G] :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => sumGroupRing

theorem ringRowsAugmentation_single {G I : Type} [Group G] (i : I) (g : G) (z : ℤ) :
    ringRowsAugmentation (Finsupp.single i (MonoidAlgebra.single g z)) = z := by
  rw [ringRowsAugmentation, Finsupp.lsum_single, sumGroupRing_single]

theorem extensionProjection_aug {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) :
    ringRowsAugmentation.comp (extensionProjection π k r 0) = ringRowsAugmentation := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  have hi : quotientDegree k r 0 i = 0 :=
    Nat.eq_zero_of_le_zero (quotientDegree_le k r 0 i)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    extensionProjection_single, dif_pos hi, ringRowsAugmentation_single]

private theorem exact_neg_left {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (h : Function.Exact d e) :
    Function.Exact (-d) e := by
  intro b
  rw [h b]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨-a, by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using ha⟩

theorem exact_neg_both {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (h : Function.Exact d e) :
    Function.Exact (-d) (-e) := by
  intro b
  rw [LinearMap.neg_apply, neg_eq_zero]
  exact exact_neg_left d e h b

section Extension

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)
variable (e : Multiplicative (Fin k → ℤ) ≃* π.ker)

abbrev CorrectionColumns (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) :=
  ∀ n, Fin (ExtensionRank k r (n + 1)) → ExtensionTerm G k r n

noncomputable def verticalCorrectionColumns (c : CorrectionColumns G k r)
    (n : ℕ) (i : Fin (ExtensionRank k r (n + 1))) : ExtensionTerm G k r n :=
  extensionVerticalColumn k r n (fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) i + c n i

noncomputable def verticalCorrectionDifferential (c : CorrectionColumns G k r) (n : ℕ) :
    ExtensionTerm G k r (n + 1) →ₗ[ℤ] ExtensionTerm G k r n :=
  liftColumns (verticalCorrectionColumns π k r e c n)

variable (c : CorrectionColumns G k r)
variable (cq : ∀ n, Fin (r (n + 1)) → QuotientTerm Q r n)

theorem verticalCorrection_comm (n : ℕ)
    (hc : ∀ i, c n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i))
    (hp : ∀ i (h : quotientDegree k r (n + 1) i = n + 1),
      extensionProjection π k r n (c n i) =
        -cq n (extensionBlockEquiv k r (n + 1) 0 ⟨i, h⟩).1) :
    (extensionProjection π k r n).comp (verticalCorrectionDifferential π k r e c n) =
      (-liftColumns (cq n)).comp (extensionProjection π k r (n + 1)) := by
  have eqNeg : liftColumns (fun i => -cq n i) = -liftColumns (cq n) := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply, LinearMap.neg_apply,
      liftColumns_single, map_neg, smul_neg]
  rw [← eqNeg]
  apply extensionProjection_liftColumns π k r n
  intro i
  rw [verticalCorrectionColumns, map_add, extensionProjection_verticalColumn _ _ _ _ _ (fun a => (e _).property),
    zero_add]
  split
  · exact hp _ _
  · exact extensionProjection_eq_zero_of_mem_filtration π k r n _ _ (hc i)
      (Nat.le_of_lt_succ (lt_of_le_of_ne (quotientDegree_le k r _ _) (by assumption)))

theorem verticalCorrection_fil (n b : ℕ)
    (hc : ∀ i, c n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i)) :
    ∀ x ∈ rowFiltration (R := ℤ) (quotientDegree k r (n + 1)) b,
      verticalCorrectionDifferential π k r e c n x ∈
        rowFiltration (R := ℤ) (quotientDegree k r n) b := by
  apply liftColumns_preserve_rowFiltration
  intro i
  apply Submodule.add_mem
  · exact extensionVerticalColumn_mem_filtration k r n _ i
  · exact Finsupp.supported_mono (fun _ hj => Nat.lt_succ_of_lt hj) (hc i)

theorem exact_verticalCorrection_zero (hπ : Function.Surjective π)
    (hq : Function.Exact (liftColumns (cq 0)) ringRowsAugmentation)
    (hc : ∀ i, c 0 i ∈ rowFiltration (R := ℤ) (quotientDegree k r 0)
      (quotientDegree k r 1 i))
    (hp : ∀ i (h : quotientDegree k r 1 i = 1),
      extensionProjection π k r 0 (c 0 i) =
        -cq 0 (extensionBlockEquiv k r 1 0 ⟨i, h⟩).1) :
    Function.Exact (verticalCorrectionDifferential π k r e c 0) ringRowsAugmentation := by
  rw [← extensionProjection_aug π k r]
  exact exact_at_zero_of_extension π k r e hπ _ _ ringRowsAugmentation
    (exact_neg_left _ _ hq) (verticalCorrection_comm π k r e c cq 0 hc hp)
    (rowBlockMap_of_verticalColumns π k r e 0 0 (c 0) hc)

theorem exact_verticalCorrection_succ (hπ : Function.Surjective π) (n : ℕ)
    (hsq : (verticalCorrectionDifferential π k r e c n).comp
      (verticalCorrectionDifferential π k r e c (n + 1)) = 0)
    (hq : Function.Exact (liftColumns (cq (n + 1))) (liftColumns (cq n)))
    (hc : ∀ m ≤ n + 1, ∀ i, c m i ∈ rowFiltration (R := ℤ) (quotientDegree k r m)
      (quotientDegree k r (m + 1) i))
    (hp : ∀ m ≤ n + 1, ∀ i (h : quotientDegree k r (m + 1) i = m + 1),
      extensionProjection π k r m (c m i) =
        -cq m (extensionBlockEquiv k r (m + 1) 0 ⟨i, h⟩).1) :
    Function.Exact (verticalCorrectionDifferential π k r e c (n + 1))
      (verticalCorrectionDifferential π k r e c n) :=
  exact_at_succ_of_extension π k r e hπ _ (fun m => -liftColumns (cq m)) n hsq
    (exact_neg_both _ _ hq)
    (fun m hm => verticalCorrection_comm π k r e c cq m (hc m hm) (hp m hm))
    (fun m hm b => verticalCorrection_fil π k r e c m b (hc m hm))
    (fun p q hm => rowBlockMap_of_verticalColumns π k r e p q (c (p + q)) (hc _ hm))

end Extension
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

private def baseShapeRow (n : ℕ) (b : CubeShape 3 n) : Fin (cubeShapeRank 3 n) :=
  ⟨(cubeShapeOrder 3 n).idxOf b, List.idxOf_lt_length_iff.mpr (mem_cubeShapeOrder 3 n b)⟩

private theorem baseShapeRow_eq (n : ℕ) (b : CubeShape 3 n) :
    baseShapeRow n b = (baseNumbering n).symm (PUnit.unit, b) := by
  apply (cubeShapeFinEquiv 3 n).injective
  change (cubeShapeOrder 3 n)[(cubeShapeOrder 3 n).idxOf b]'_ =
    cubeShapeFinEquiv 3 n ((cubeShapeFinEquiv 3 n).symm b)
  rw [Equiv.apply_symm_apply]
  exact List.getElem_idxOf _

def numberedBaseWordTerms (n : ℕ) (i : Fin (cubeShapeRank 3 (n + 1))) :
    List ((Fin (cubeShapeRank 3 n) × PcWord) × ℤ) :=
  let shape := (cubeShapeOrder 3 (n + 1))[i.val]'i.isLt
  (cubeFaceTerms 3 n shape).map fun (b, a, z) =>
    ((baseShapeRow n b, a.elim [] (fun t => [(t.castLE (by decide), 1)])), z)

private theorem eval_base_axis (a : Fin 3) :
    evalPcWord 1 [(a.castLE (by decide), 1)] = baseAxes a := by
  rw [baseAxes_generator]
  simp [evalPcWord]

theorem numberedBaseDifferential_eq_liftColumns (n : ℕ) :
    numberedBaseDifferential n =
      liftColumns (fun i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms n i)) := by
  have hd : numberedBaseDifferential n =
      liftColumns (fun i => (numberBaseRows n).symm
        (cubicalGroupColumn 3 n baseAxes PUnit.unit ((baseNumbering (n + 1) i).2))) := by
    exact reindex_liftColumns
      (baseNumbering (n + 1)) (baseNumbering n)
      (fun t => cubicalGroupColumn 3 n baseAxes t.1 t.2)
  rw [hd]
  apply congrArg liftColumns
  funext i
  unfold cubicalGroupColumn numberedBaseWordTerms decodeWordTerms cubeFaceTerms
  simp only [map_list_sum, List.map_map, List.map_flatMap]
  rw [sum_over_flatMap]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces 3 n ((baseNumbering (n + 1) i).2)).map f)
  funext t
  rcases t with ⟨b, a, z⟩
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Option.elim, eval_base_axis, show evalPcWord 1 [] = 1 from rfl,
    Finsupp.domLCongr_symm, baseShapeRow_eq,
    Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    sub_eq_add_neg, MonoidAlgebra.single_neg, Finsupp.single_neg, numberBaseRows, map_add,
    map_neg, Finsupp.domLCongr_single]

theorem numberedBaseAugmentation_eq : numberedBaseAugmentation =
    (ringRowsAugmentation : (Fin (cubeShapeRank 3 0) →₀ MonoidAlgebra ℤ (FreeNilpotent 3 1)) →ₗ[ℤ] ℤ) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change numberedBaseAugmentation (Finsupp.single i (MonoidAlgebra.single g z)) =
    ringRowsAugmentation (Finsupp.single i (MonoidAlgebra.single g z))
  rw [ringRowsAugmentation_single]
  unfold numberedBaseAugmentation baseAugmentation
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, numberBaseRows, Finsupp.domLCongr_single]
  rcases baseNumbering 0 i with ⟨a, b⟩
  rw [cosetBlockProjection_single]
  change (Finsupp.single (a, baseπ g) z) unitPair = z
  rw [Subsingleton.elim (a, baseπ g) unitPair, Finsupp.single_eq_same]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

def numberedRow {m : ℕ} (h : 0 < m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ h⟩

theorem numberedRow_val {m : ℕ} (h : 0 < m) (i : Fin m) : numberedRow h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem decodeColumn_append {G I : Type} [Group G] (row : ℕ → I) (word : ℕ → G)
    (ts us : List SparseTerm) :
    decodeColumn row word (ts ++ us) = decodeColumn row word ts + decodeColumn row word us := by
  rw [decodeColumn, List.map_append, List.sum_append]
  rfl

def sparseVerticalData (k : ℕ) (r : ℕ → ℕ) (axes : Fin k → ℕ) (n i : ℕ) : List SparseTerm :=
  if h : i < ExtensionRank k r (n + 1) then
    (extensionVerticalRows k r n ⟨i, h⟩).map fun (j, ax, z) => (j.val, ax.elim 0 axes, z)
  else []

theorem decode_sparseVerticalData {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (axisCodes : Fin k → ℕ) (word : ℕ → G) (h0 : word 0 = 1)
    (h : 0 < ExtensionRank k r n) (i : Fin (ExtensionRank k r (n + 1))) :
    decodeColumn (numberedRow h) word (sparseVerticalData k r axisCodes n i.val) =
      extensionVerticalColumn k r n (word ∘ axisCodes) i := by
  rw [sparseVerticalData, dif_pos i.isLt]
  unfold decodeColumn extensionVerticalColumn
  rw [List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (extensionVerticalRows k r n i).map f)
  funext t
  rcases t with ⟨j, a, z⟩
  change Finsupp.single (numberedRow h j.val) (MonoidAlgebra.single (word (a.elim 0 axisCodes)) z) =
    Finsupp.single j (MonoidAlgebra.single (a.elim 1 (word ∘ axisCodes)) z)
  rw [numberedRow_val]
  cases a with
  | none => exact congrArg (fun g => Finsupp.single j (MonoidAlgebra.single g z)) h0
  | some _ => rfl

noncomputable def decodeCorrectionData {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ)
    (word : ℕ → G) (data : ℕ → ℕ → List SparseTerm) : CorrectionColumns G k r :=
  fun n i => if h : 0 < ExtensionRank k r n then
    decodeColumn (numberedRow h) word (data n i.val)
  else 0

def checkCorrectionSupport (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (data : ℕ → ℕ → List SparseTerm) (j : ℕ) : Bool :=
  if hi : j < ExtensionRank k r (n + 1) then
    if hr : 0 < ExtensionRank k r n then
      (data n j).all fun t =>
        decide (quotientDegree k r n (numberedRow hr t.1) < quotientDegree k r (n + 1) ⟨j, hi⟩)
    else true
  else true

theorem checkedCorrectionSupport {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (word : ℕ → G) (data : ℕ → ℕ → List SparseTerm)
    (h : ∀ i : Fin (ExtensionRank k r (n + 1)), checkCorrectionSupport k r n data i.val = true)
    (i : Fin (ExtensionRank k r (n + 1))) :
    decodeCorrectionData k r word data n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i) := by
  unfold decodeCorrectionData
  split
  · rename_i hr
    apply decodeColumn_mem_rowFiltration
    have hi := h i
    rw [checkCorrectionSupport, dif_pos i.isLt, dif_pos hr] at hi
    intro t ht
    exact of_decide_eq_true (List.all_eq_true.mp hi t ht)
  · exact Submodule.zero_mem _

theorem verticalCorrectionColumns_eq_decode {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (axes : Fin k → ℕ) (word : ℕ → G) (h0 : word 0 = 1)
    (ha : ∀ a, word (axes a) = (e (Multiplicative.ofAdd (Pi.single a 1)) : G))
    (data : ℕ → ℕ → List SparseTerm) (n : ℕ) (hr : 0 < ExtensionRank k r n)
    (i : Fin (ExtensionRank k r (n + 1))) :
    verticalCorrectionColumns π k r e (decodeCorrectionData k r word data) n i =
      decodeColumn (numberedRow hr) word (sparseVerticalData k r axes n i.val ++ data n i.val) := by
  rw [verticalCorrectionColumns, decodeCorrectionData, dif_pos hr, decodeColumn_append,
    decode_sparseVerticalData k r n axes word h0 hr i]
  have he : word ∘ axes = fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G) := funext ha
  rw [he]
end OMA.Mo288986

namespace OMA.Mo288986

private def mergeCancel : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, (a, u) :: xs, (b, v) :: ys =>
    if a < b then (a, u) :: mergeCancel fuel xs ((b, v) :: ys)
    else if b < a then (b, v) :: mergeCancel fuel ((a, u) :: xs) ys
    else
      let z := u + v
      if z == 0 then mergeCancel fuel xs ys
      else (a, z) :: mergeCancel fuel xs ys

private theorem sum_mergeCancel {A : Type*} [AddCommGroup A] (w : ℕ → A)
    (fuel : ℕ) (xs ys : List (ℕ × ℤ)) :
    ((mergeCancel fuel xs ys).map fun t => t.2 • w t.1).sum =
      (xs.map fun t => t.2 • w t.1).sum + (ys.map fun t => t.2 • w t.1).sum := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeCancel]
  | succ n ih =>
    rcases xs with _ | ⟨⟨a, u⟩, xs⟩ <;> rcases ys with _ | ⟨⟨b, v⟩, ys⟩
    · simp [mergeCancel]
    · simp [mergeCancel]
    · simp [mergeCancel]
    · simp only [mergeCancel]
      split
      · simp only [List.map_cons, List.sum_cons, ih, add_assoc]
      · split
        · simp only [List.map_cons, List.sum_cons, ih]
          ac_rfl
        · rename_i hab hba
          have h : b = a := by omega
          subst b
          split
          · rename_i h
            have hz : (u + v) • w a = 0 := by rw [beq_iff_eq.mp h, zero_smul]
            rw [add_smul] at hz
            simp only [List.map_cons, List.sum_cons, ih]
            rw [show u • w a + (xs.map fun t => t.2 • w t.1).sum +
              (v • w a + (ys.map fun t => t.2 • w t.1).sum) =
              (u • w a + v • w a) + ((xs.map fun t => t.2 • w t.1).sum +
                (ys.map fun t => t.2 • w t.1).sum) from by ac_rfl, hz, zero_add]
          · simp only [List.map_cons, List.sum_cons, ih, add_smul]
            ac_rfl

private def cancelPass : List (ℕ × List (ℕ × ℤ)) → List (ℕ × List (ℕ × ℤ))
  | (m, xs) :: (n, ys) :: runs =>
    (m + n, mergeCancel (m + n) xs ys) :: cancelPass runs
  | runs => runs

private theorem sum_cancelPass {A : Type*} [AddCommGroup A] (w : ℕ → A) :
    ∀ runs : List (ℕ × List (ℕ × ℤ)),
      (((cancelPass runs).flatMap Prod.snd).map fun t => t.2 • w t.1).sum =
        ((runs.flatMap Prod.snd).map fun t => t.2 • w t.1).sum
  | [] => rfl
  | [_] => rfl
  | (m, xs) :: (n, ys) :: runs => by
    simp only [cancelPass, List.flatMap_cons, List.map_append, List.sum_append,
      sum_mergeCancel, sum_cancelPass, add_assoc]

private def cancelRuns : ℕ → List (ℕ × List (ℕ × ℤ)) → List (ℕ × ℤ)
  | 0, runs => runs.flatMap Prod.snd
  | _ + 1, [] => []
  | _ + 1, [r] => r.2
  | fuel + 1, a :: b :: rs => cancelRuns fuel (cancelPass (a :: b :: rs))

private theorem sum_cancelRuns {A : Type*} [AddCommGroup A] (w : ℕ → A)
    (fuel : ℕ) (runs : List (ℕ × List (ℕ × ℤ))) :
    ((cancelRuns fuel runs).map fun t => t.2 • w t.1).sum =
      ((runs.flatMap Prod.snd).map fun t => t.2 • w t.1).sum := by
  induction fuel generalizing runs with
  | zero => rfl
  | succ n ih =>
    rcases runs with _ | ⟨a, _ | ⟨b, rs⟩⟩
    · rfl
    · simp [cancelRuns]
    · rw [cancelRuns, ih, sum_cancelPass]

def cancelConsolidate (ts : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  cancelRuns 16 (ts.map fun t => (1, [t]))

theorem sum_cancelConsolidate {A : Type*} [AddCommGroup A] (w : ℕ → A)
    (ts : List (ℕ × ℤ)) :
    ((cancelConsolidate ts).map fun t => t.2 • w t.1).sum =
      (ts.map fun t => t.2 • w t.1).sum := by
  rw [cancelConsolidate, sum_cancelRuns]
  rw [List.flatMap_map]
  change ((ts.flatMap fun t => [t]).map fun t => t.2 • w t.1).sum = _
  suffices (ts.flatMap fun t => [t]) = ts by rw [this]
  induction ts <;> simp [*]

open Finsupp
open CategoryTheory

private def normalizedPair (m a b : ℕ) : ℕ × ℕ :=
  let i := a % 512
  let j := b % 512
  if j < i && (j ≤ m || i ≤ m) then (j, i) else (i, j)

private theorem normalizedPair_value {G : Type} [Group G] (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i) (m : ℕ)
    (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i) (a b : ℕ) :
    word (normalizedPair m a b).1 * word (normalizedPair m a b).2 = word a * word b := by
  dsimp only [normalizedPair]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with hj | hi
    · rw [hm _ hj, hword, hword]
    · rw [← hm _ hi, hword, hword]
  · simp only [hword]

private def codeProduct (r : ℕ) (p : ℕ × ℕ) : ℕ :=
  (r * 512 + p.1 % 512) * 512 + p.2 % 512

private def uncodeProduct (p : ℕ) : ℕ × ℕ × ℕ :=
  (p / 262144, p / 512 % 512, p % 512)

private theorem uncodeProduct_codeProduct (r : ℕ) (p : ℕ × ℕ) :
    uncodeProduct (codeProduct r p) = (r, p.1 % 512, p.2 % 512) := by
  apply Prod.ext
  · change (((r * 512 + p.1 % 512) * 512 + p.2 % 512) / 262144) = r
    omega
  · apply Prod.ext
    · change (((r * 512 + p.1 % 512) * 512 + p.2 % 512) / 512) % 512 = p.1 % 512
      omega
    · change ((r * 512 + p.1 % 512) * 512 + p.2 % 512) % 512 = p.2 % 512
      omega

private def encodedRuns {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) : List (ℕ × List (ℕ × ℤ)) :=
  upper.map fun u =>
    (260, (lower (row u.1)).map fun s =>
      (codeProduct s.1 (normalizedPair m u.2.1 s.2.1), u.2.2 * s.2.2))

private theorem encodedRuns_flatten {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) :
    (encodedRuns lower row upper m).flatMap Prod.snd =
      (expandSparseColumn lower row upper).map (fun (t, z) =>
        (codeProduct t.1 (normalizedPair m t.2.1 t.2.2), z)) := by
  simp [encodedRuns, expandSparseColumn, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

private def encodedRepresentative (reps : ℕ × ℕ → ℕ × ℕ) (p : ℕ) : ℕ :=
  let t := uncodeProduct p
  codeProduct t.1 (reps t.2)

def compactProductRemainder {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) (reps : ℕ × ℕ → ℕ × ℕ) : List (ℕ × ℤ) :=
  let raw := cancelRuns 16 (encodedRuns lower row upper m)
  cancelConsolidate (raw.map fun (p, z) => (encodedRepresentative reps p, z))

private noncomputable def compactProductValue {G J : Type} [Group G] (row : ℕ → J)
    (word : ℕ → G) (p : ℕ) : J →₀ MonoidAlgebra ℤ G :=
  let (r, a, b) := uncodeProduct p
  Finsupp.single (row r) (MonoidAlgebra.single (word a * word b) 1)

theorem freeLift_eq_zero_of_compactRemainder {G I J : Type} [Group G]
    (lower : I → List SparseTerm) (row₁ : ℕ → I) (row₂ : ℕ → J) (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i)
    (upper : List SparseTerm) (m : ℕ) (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a, b)).1 * word (reps (a, b)).2)
    (hcheck : compactProductRemainder lower row₁ upper m reps = []) :
    liftColumns (fun i => decodeColumn row₂ word (lower i)) (decodeColumn row₁ word upper) = 0 := by
  change (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom _ = _
  rw [freeLift_eq_product_sum]
  let value := compactProductValue row₂ word
  have hv (r : ℕ) (a b : ℕ) :
      value (codeProduct r (normalizedPair m a b)) =
        Finsupp.single (row₂ r) (MonoidAlgebra.single (word a * word b) 1) := by
    simp only [value, compactProductValue, uncodeProduct_codeProduct, hword,
      normalizedPair_value word hword m hm]
  have hc (p : ℕ) : value (encodedRepresentative reps p) = value p := by
    simp only [value, compactProductValue, encodedRepresentative, uncodeProduct_codeProduct, hword]
    obtain ⟨r, a, b⟩ := uncodeProduct p
    simp only [hprod a b]
  let raw := cancelRuns 16 (encodedRuns lower row₁ upper m)
  have hsum := sum_cancelConsolidate value (raw.map fun (p, z) => (encodedRepresentative reps p, z))
  change cancelConsolidate (raw.map fun (p, z) => (encodedRepresentative reps p, z)) = [] at hcheck
  rw [hcheck] at hsum
  have hz : ((raw.map fun t => t.2 • value t.1).sum) = 0 := by
    simpa only [List.map_nil, List.sum_nil, List.map_map, Function.comp_def, hc] using hsum.symm
  have hr := sum_cancelRuns value 16 (encodedRuns lower row₁ upper m)
  change (raw.map fun t => t.2 • value t.1).sum = _ at hr
  rw [hz] at hr
  rw [encodedRuns_flatten, List.map_map] at hr
  exact (by simpa only [Function.comp_def, hv] using hr.symm :
    ((expandSparseColumn lower row₁ upper).map fun t => t.2 •
      Finsupp.single (row₂ t.1.1) (MonoidAlgebra.single (word t.1.2.1 * word t.1.2.2) (1 : ℤ))).sum = 0)
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

def checkSparseSquare (rank : ℕ → ℕ) (complete : ℕ → ℕ → List SparseTerm) (m : ℕ)
    (reps : ℕ × ℕ → ℕ × ℕ) (n j : ℕ) : Bool :=
  (compactProductRemainder (complete n) (fun i => i % rank (n + 1))
    (complete (n + 1) j) m reps).isEmpty

theorem checkedSparseSquare {G : Type} [Group G] (rank : ℕ → ℕ)
    (complete : ℕ → ℕ → List SparseTerm) (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i) (m : ℕ)
    (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a, b)).1 * word (reps (a, b)).2)
    (n : ℕ) (hr : 0 < rank n) (hr' : 0 < rank (n + 1))
    (lo : Fin (rank (n + 1)) → Fin (rank n) →₀ MonoidAlgebra ℤ G)
    (hi : Fin (rank (n + 2)) → Fin (rank (n + 1)) →₀ MonoidAlgebra ℤ G)
    (hlo : ∀ i, lo i = decodeColumn (numberedRow hr) word (complete n i.val))
    (hhi : ∀ i, hi i = decodeColumn (numberedRow hr') word (complete (n + 1) i.val))
    (hcheck : ∀ j < rank (n + 2), checkSparseSquare rank complete m reps n j = true) :
    (liftColumns lo).comp (liftColumns hi) = 0 := by
  apply liftColumns_comp_eq_zero
  intro i
  rw [hhi i, show lo = _ from funext hlo]
  apply freeLift_eq_zero_of_compactRemainder _ _ _ _ hword _ m hm reps hprod
  exact List.isEmpty_iff.mp (hcheck i.val i.isLt)
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986 Finsupp

private def takePacked (width : ℕ) (mask : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, packed => (0, packed)
  | fuel + 1, packed =>
    let digit := packed &&& mask
    let rest := packed >>> (width + 1)
    if packed &&& (mask + 1) = 0 then (digit, rest)
    else
      let (value, next) := takePacked width mask fuel rest
      (digit + (value <<< width), next)

private def unpackColumnAux : ℕ → ℕ → ℕ → List SparseTerm
  | 0, _, _ => []
  | count + 1, row, packed =>
    if packed ≤ 1 then [] else
      let (delta, rest) := takePacked 3 7 4 packed
      let (word, next) := takePacked 4 15 3 rest
      let nextRow := row + delta
      (nextRow, word / 2, if word % 2 = 0 then 1 else -1) ::
        unpackColumnAux count nextRow next

private def unpackColumn (data : ℕ) : List SparseTerm :=
  unpackColumnAux 250 0 data

private abbrev rank31 (n : ℕ) : ℕ := cubeShapeRank 3 n
private abbrev rank32 (n : ℕ) : ℕ := ExtensionRank 3 rank31 n
private abbrev rank33 (n : ℕ) : ℕ := ExtensionRank 8 rank32 n

private def packedColumnAt (blocks : List (List ℕ)) (j : ℕ) : ℕ :=
  (((blocks[j / 16]?).getD [])[j % 16]?).getD 0

private def sparseColumnAt (blocks : List (List ℕ)) (j : ℕ) : List SparseTerm :=
  unpackColumn (packedColumnAt blocks j)

private def readPcWord : ℕ → ℕ → PcWord
  | 0, _ => []
  | fuel + 1, bits =>
    if bits ≤ 1 then [] else
      let i := Fin.ofNat 14 (bits &&& 15)
      let mag : ℤ := Int.ofNat (((bits >>> 5) &&& 1) + 1)
      let z := bif (bits &&& 16) == 0 then mag else -mag
      (i, z) :: readPcWord fuel (bits >>> 6)

set_option maxHeartbeats 0 in
private def wordsN32 : Array PcWord :=
  (([
  1,69,68,67,66,65,4225,64,4224,4160,270400,17834048,
  ] : List ℕ).map (readPcWord 15)).toArray
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms1Blocks : List (List ℕ) := [
[
385024,352256,335872,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms2Blocks : List (List ℕ) := [
[
0x4322780054010,0x4302780090010,0x2c3580050011,376851,376852,376853,344083,344084,344085,327699,327700,327701,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms3Blocks : List (List ℕ) := [
[
0x21a886e21a9864418930de001500452000,98789318659,0x43257004d6004,0x43257004d6005,0x4313700592003,98790088708,0x4303700592005,0x2d45004d2006,0x2d45004d2007,0x15004d20018,6160412,6160413,6160414,5636124,5636125,5636126,],
[
5373980,5373981,5373982,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms4Blocks : List (List ℕ) := [
[
0x868c181351c0135800d0011,0x86e6192351c0135800d0012,0x10d083220c59c0135800d0013,0x17800d4011a,0x17800d4011b,0x43247800d4011c,0x1780190011a,0x4312780190011b,0x1780190011c,0x2c35800d0011d,0x15800d0011e,0x15800d0011f,6029611,5505323,5243179,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms5Blocks : List (List ℕ) := [
[
0xb0de0035004d2003,0x10c0de0035004d2004,0x10c8de0035004d2005,0x1700456001c,0x1700492001c,0x1500452001d,]
]

set_option maxHeartbeats 0 in
private def wordsN33 : Array PcWord :=
  (([
  1,77,76,75,74,73,72,71,70,69,68,67,
  66,4418,4354,282882,4290,23892162,282818,0x5b2450c2,278722,0x5b2440c2,18104514,97862828226,
  65,4417,4353,282881,4289,282817,278721,18104513,4225,282753,19943553,278657,
  19153025,18104449,0x4c144081,0x4a144081,0x49144081,81756700801,274561,0x5b243081,18624641,97863348353,18100353,0x4c143081,
  97862824065,0x4c6c9143081,0x47143081,81723142273,0x5b247143081,0x131b247143081,17838209,97862561921,0x49103081,0x5b289103081,0x5b247103081,78501654657,
  0x5ba47103081,0x45103081,81689325697,0x5b245103081,0x131b245103081,78468100225,0x4c245103081,0x16ca245103081,0x4c6ca245103081,0x16c91c5103081,0x4c6c91c5103081,0x491c5103081,
  0x13091c5103081,0x16e91c5103081,0x4c6e91c5103081,64,4416,4352,282880,4288,282816,278720,18104512,4224,
  282752,19681408,278656,18890880,18104448,0x4b144080,0x4a144080,0x48144080,80666181760,274560,0x5b243080,18362496,
  97863086208,18100352,0x4b143080,97862824064,0x49143080,0x46143080,80632623232,78485139584,17838208,97862561920,0x49103080,0x5b289103080,
  0x48103080,0x46103080,0x5b246103080,77411135616,0x16c9206103080,0x45103080,80615583872,79541842048,0x5b245103080,78468100224,0x4b245103080,0x16ca245103080,
  0x4a245103080,77394358400,0x4b205103080,75246874752,0x4b185103080,0x49185103080,0x48185103080,0x12c8185103080,0x1248185103080,4160,282688,19681344,
  278592,18890816,18104384,0x4b144040,0x49144040,0x48144040,80666181696,274496,18362432,18100288,0x4b143040,0x47143040,
  0x46143040,80632623168,17838144,0x48103040,0x47103040,0x46103040,77411135552,0x45103040,80615583808,78468100160,77394358336,0x4b205103040,
  76320616512,0x4b1c5103040,0x491c5103040,75246874688,0x4b185103040,0x48185103040,0x12c8185103040,270400,18096192,0x4c142040,0x4b142040,81790246976,
  26484800,17834048,0x49102040,0x48102040,78518427712,0x45102040,81689321536,80615579712,0x4c2c5102040,79541837888,0x4b285102040,78468096064,
  0x4c245102040,0x4b245102040,0x130b245102040,0x4a245102040,0x130a245102040,77394354240,0x4b205102040,0x130b205102040,0x4a205102040,0x12ca205102040,0x49205102040,0x12c9205102040,
  0x4c2c9205102040,0x65102040,81152450624,0x4c2e5102040,79004966976,0x49225102040,26222656,0x48902040,78526816320,0x45902040,80623968320,0x4c2c5902040,
  77402742848,0x4b205902040,0x130b205902040,0x49205902040,0x12c9205902040,0x4c2c9205902040,0x65902040,81160839232,0x4c2e5902040,79013355584,0x49225902040,0x12c9225902040,
  0x4c2c9225902040,17571904,97862295616,0x470c2040,0x5b2470c2040,0x460c2040,0x5b2460c2040,76337127488,0x16c91c60c2040,0x450c2040,81689059392,80615317568,
  0x4c2c50c2040,0x5b2450c2040,78467833920,0x4c2450c2040,76320350272,0x4c1c50c2040,0x4b1c50c2040,0x130b1c50c2040,0x16c91c50c2040,0x4c6c91c50c2040,0x491c50c2040,0x13091c50c2040,
  75246608448,0x4b1850c2040,0x130b1850c2040,0x16c91850c2040,0x491850c2040,0x13091850c2040,0x471850c2040,0x12c71850c2040,0x4c2c71850c2040,0x12471850c2040,0x4c2471850c2040,0x650c2040,
  81152188480,0x4c2e50c2040,76857221184,0x471a50c2040,0x440c2040,0x5b2440c2040,78451056704,0x16ca2440c2040,77377314880,0x16c92040c2040,0x492040c2040,0x5b2892040c2040,
  76303573056,0x16c91c40c2040,0x491c40c2040,0x5b2891c40c2040,0x16e91c40c2040,0x691c40c2040,0x5b2a91c40c2040,0x12481c40c2040,75229831232,0x16c91840c2040,0x491840c2040,0x5b2891840c2040,
  0x481840c2040,0x12481840c2040,0x16ca2481840c2040,0x471840c2040,0x5b2471840c2040,0x5ba471840c2040,0x16c92071840c2040,0x492071840c2040,0x16e92071840c2040,74156089408,0x4b1440c2040,0x130b1440c2040,
  0x4a1440c2040,0x12ca1440c2040,0x491440c2040,0x13091440c2040,0x12891440c2040,0x481440c2040,0x12481440c2040,0x4c2481440c2040,0x4a2481440c2040,0x130a2481440c2040,0x471440c2040,0x461440c2040,
  0x12c61440c2040,0x4c2c61440c2040,0x11c61440c2040,0x4b1c61440c2040,0x130b1c61440c2040,0x16c91c61440c2040,0x491c61440c2040,0x13091c61440c2040,0x19440c2040,0x4b9440c2040,0x130b9440c2040,0x479440c2040,
  0x469440c2040,0x12c69440c2040,0x4c2c69440c2040,0x491c69440c2040,0x13091c69440c2040,0x640c2040,0x5b2640c2040,77914185792,0x16c92240c2040,0x492240c2040,0x16e92240c2040,75766702144,
  0x481a40c2040,0x12481a40c2040,0x471a40c2040,0x5b2471a40c2040,0x16c92071a40c2040,0x492071a40c2040,0x16e92071a40c2040,74692960320,0x4b1640c2040,0x130b1640c2040,0x491640c2040,0x13091640c2040,
  0x12481640c2040,0x4c2481640c2040,0x4b2481640c2040,0x130b2481640c2040,0x1a481640c2040,0x4ca481640c2040,0x461640c2040,0x492061640c2040,0x16c91c61640c2040,0x5ba481c61640c2040,25960512,97870684224,
  0x468c2040,0x5b2468c2040,78492999744,0x7ba468c2040,0x5ba468c2040,0x16c91c68c2040,0x458c2040,80623706176,0x4c2c58c2040,0x5b2458c2040,78476222528,0x4c2458c2040,
  75254997056,0x4b1858c2040,0x130b1858c2040,0x16c91858c2040,0x491858c2040,0x13091858c2040,0x12c91858c2040,0x4c2c91858c2040,0x16e91858c2040,0x4c6e91858c2040,0x691858c2040,0x13291858c2040,
  0x12471858c2040,0x4c2471858c2040,0x448c2040,0x5b2448c2040,78459445312,0x16ca2448c2040,0x5ba448c2040,0x16c92048c2040,0x5b2892048c2040,75238219840,0x16c91848c2040,0x491848c2040,
  0x5b2891848c2040,0x1ee91848c2040,0x16e91848c2040,0x5b2481848c2040,0x12481848c2040,0x7ba481848c2040,0x5ba481848c2040,0x1ecaa481848c2040,0x16caa481848c2040,0x5b2471848c2040,74164478016,0x4b1448c2040,
  0x130b1448c2040,0x491448c2040,0x13091448c2040,0x461448c2040,0x12c61448c2040,0x4c2c61448c2040,0x12461448c2040,0x4c2461448c2040,0x648c2040,0x5b2648c2040,0x16c92248c2040,0x492248c2040,
  0x16e92248c2040,75775090752,0x16c91a48c2040,0x5b2481a48c2040,0x12481a48c2040,0x5ba481a48c2040,
  ] : List ℕ).map (readPcWord 15)).toArray
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n33Terms1Blocks : List (List ℕ) := [
[
0xa6c010,9306128,8847376,8839168,8822784,8806400,1,1,1,1,1,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n33Terms2Blocks : List (List ℕ) := [
[
0x2184c9360088e2000,0x155c936009072000,0x1244c70008872001,0x14f8d3700186e000,0x14e913700206a000,0x14e1937002866000,0x11e107100106e001,0x11d147100186a001,0x11c9c71002066001,0x453214183900086e002,0x10f183900106a002,0x10e86039001866002,0x437000868013,0x437001064013,0x435000864014,0xa6e006,],
[
0xa6e007,0xa6e0018,0xa6e0019,0xa6e001a,0xa6e001b,0xa6e001c,0xa6e001d,9314310,9314311,0x8e20018,0x8e20019,0x8e2001a,0x8e2001b,0x8e2001c,0x8e2001d,8855558,],
[
8855559,0x8720018,0x8720019,0x872001a,0x872001b,0x872001c,0x872001d,8830998,8830999,0x86c0118,0x86c0119,0x86c011a,0x86c011b,0x86c011c,0x86c011d,8814614,],
[
8814615,0x8680118,0x8680119,0x868011a,0x868011b,0x868011c,0x868011d,8798230,8798231,0x8640118,0x8640119,0x864011a,0x864011b,0x864011c,0x864011d,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n33Terms3Blocks : List (List ℕ) := [
[
0x114244284583ba10773180d74781a5843590869630c264ab112269b004471000870010,0x431b97863910c6e509f38f2349b800c7000986e000,0x218652830d88619284e9c7560c26a9b800c7000a06a000,0x218556c30b88615284e1c73180c26a9b800c7000a866000,0xaf84bd8eb204bf9af6509f0d8a4428b2ac69b80183800906e001,0xaba74af92ba509d0f07a329b80183800986a001,0x2aca5ab64ac942703c1d8c2ae69b80183800a066001,0x96c45a8d97445c916a703c20a44288e920838800c3800a06e002,0x24b9713224b9c0e8e1e8e920838800c3800a86a002,0x926784a8926703938765638800c3800b066002,0xaa4529fb2747a9b0046037000868013,0xaa0389f8da707e9b0046037001064013,0xa785a9daa709c9b0046435000864014,0x8f85e3cb0e87c38005437000868016,0x8f4543c8d8e49038005437001064016,0x8ec723aa8e49e38005835000864017,],
[
0x8b482c1e8a4428b8787e1c0048370008680119,0x8aea2a1c0a44288e074921c0048370010640119,0x87c781ea874b01c004c35000864011a,0x21b800434008866001c,0x21848a137000c0e0011f,0x21848a137000c0e00128,0x21848a137000c0e00129,0x21848a137000c0e0012a,0x21848a137000c0e0012b,0x21848a137000c0e0012c,0x21848a137000c0e0012d,0x21848a137000c0e0012e,0x1558a1370014070011f,0x1558a13700140700128,0x1558a13700140700129,0x1558a1370014070012a,],
[
0x1558a1370014070012b,0x1558a1370014070012c,0x1558a1370014070012d,0x1558a1370014070012e,0x1240e071000c070012f,0x1240e071000c0700138,0x1240e071000c0700139,0x1240e071000c070013a,0x1240e071000c070013b,0x1240e071000c070013c,0x1240e071000c070013d,0x1240e071000c070013e,0x536009c06c011f,0x14f8bd36009c06c0128,0x14f8bd36009c06c0129,0x14f8bd36009c06c012a,],
[
0x14f8bd36009c06c012b,0x14f8bd36009c06c012c,0x14f8bd36009c06c012d,0x14f8bd36009c06c012e,0x14eca53600a4068011f,0x14ecb93600a40680128,0x53600a40680129,0x14e8e93600a4068012a,0x14e8e93600a4068012b,0x14e8e93600a4068012c,0x14e8e93600a4068012d,0x14e8e93600a4068012e,0x14e4713600ac064011f,0x14e4a53600ac0640128,0x14e4b53600ac0640129,0x14e4e13600ac064012a,],
[
0x14e4e93600ac064012b,0x53600ac064012c,0x14e0ed3600ac064012d,0x14e0ed3600ac064012e,0x11e4e070009406c012f,0x470009406c0138,0x11e0f470009406c0139,0x11e0f470009406c013a,0x11e0f470009406c013b,0x11e0f470009406c013c,0x11e0f470009406c013d,0x11e0f470009406c013e,0x11d4a870009c068012f,0x11d4bc70009c0680138,0x11d4ec70009c0680139,0x470009c068013a,],
[
0x11d0f870009c068013b,0x11d0f870009c068013c,0x11d0f870009c068013d,0x11d0f870009c068013e,0x11cc747000a4064012f,0x11cca87000a40640138,0x11ccb87000a40640139,0x11cce47000a4064013a,0x11ccec7000a4064013b,0x11ccf07000a4064013c,0x47000a4064013d,0x11c8f07000a4064013e,0x4522144e838008c06c013f,0x4522144fc38008c06c0148,0x45221452c38008c06c0149,0x11496038008c06c014a,],
[
0x45241413838008c06c014b,0x11413838008c06c014c,0x45351413838008c06c014d,0x45351413838008c06c014e,0x10f4ac380094068013f,0x10f4e03800940680148,0x10f4f03800940680149,0x10f4fc380094068014a,0x4380094068014b,0x10f124380094068014c,0x10f124380094068014d,0x10f124380094068014e,0x10ec7838009c064013f,0x10ecac38009c0640148,0x10ecbc38009c0640149,0x10ece838009c064014a,],
[
0x10ecf038009c064014b,0x10ecf438009c064014c,0x10ecf438009c064014d,0x438009c064014e,0x436008c06a004f,0x436008c06a0058,0x436008c06a0059,0x436008c06a005a,0x436008c06a005b,0x436008c06a005c,0x436008c06a005d,0x436008c06a005e,0x4360094066004f,0x43600940660058,0x43600940660059,0x4360094066005a,],
[
0x4360094066005b,0x4360094066005c,0x4360094066005d,0x4360094066005e,0x434008c066005f,0x434008c0660068,0x434008c0660069,0x434008c066006a,0x434008c066006b,0x434008c066006c,0x434008c066006d,0x434008c066006e,0xa6c017f,0xa6c01188,0xa6c01189,0xa6c0118a,],
[
0xa6c0118b,0xa6c0118c,0xa6c0118d,0xa6c0118e,0xa6c0118f,0xa6c01198,0xa6c01199,0xa6c0119a,0xa6c0119b,0xa6c0119c,0xa6c0119d,0xa6c0119e,0xa6c0119f,0xa6c011a8,0xa6c011a9,0xa6c011aa,],
[
0xa6c011ab,0xa6c011ac,0xa6c011ad,0xa6c011ae,0xa6c011af,0xa6c011b8,0xa6c011b9,0xa6c011ba,0x8e0017f,0x8e001188,0x8e001189,0x8e00118a,0x8e00118b,0x8e00118c,0x8e00118d,0x8e00118e,],
[
0x8e00118f,0x8e001198,0x8e001199,0x8e00119a,0x8e00119b,0x8e00119c,0x8e00119d,0x8e00119e,0x8e00119f,0x8e0011a8,0x8e0011a9,0x8e0011aa,0x8e0011ab,0x8e0011ac,0x8e0011ad,0x8e0011ae,],
[
0x8e0011af,0x8e0011b8,0x8e0011b9,0x8e0011ba,0x870017f,0x87001188,0x87001189,0x8700118a,0x8700118b,0x8700118c,0x8700118d,0x8700118e,0x8700118f,0x87001198,0x87001199,0x8700119a,],
[
0x8700119b,0x8700119c,0x8700119d,0x8700119e,0x8700119f,0x870011a8,0x870011a9,0x870011aa,0x870011ab,0x870011ac,0x870011ad,0x870011ae,0x870011af,0x870011b8,0x870011b9,0x870011ba,],
[
0x86e007f,0x86e00188,0x86e00189,0x86e0018a,0x86e0018b,0x86e0018c,0x86e0018d,0x86e0018e,0x86e0018f,0x86e00198,0x86e00199,0x86e0019a,0x86e0019b,0x86e0019c,0x86e0019d,0x86e0019e,],
[
0x86e0019f,0x86e001a8,0x86e001a9,0x86e001aa,0x86e001ab,0x86e001ac,0x86e001ad,0x86e001ae,0x86e001af,0x86e001b8,0x86e001b9,0x86e001ba,0x86a007f,0x86a00188,0x86a00189,0x86a0018a,],
[
0x86a0018b,0x86a0018c,0x86a0018d,0x86a0018e,0x86a0018f,0x86a00198,0x86a00199,0x86a0019a,0x86a0019b,0x86a0019c,0x86a0019d,0x86a0019e,0x86a0019f,0x86a001a8,0x86a001a9,0x86a001aa,],
[
0x86a001ab,0x86a001ac,0x86a001ad,0x86a001ae,0x86a001af,0x86a001b8,0x86a001b9,0x86a001ba,0x866007f,0x86600188,0x86600189,0x8660018a,0x8660018b,0x8660018c,0x8660018d,0x8660018e,],
[
0x8660018f,0x86600198,0x86600199,0x8660019a,0x8660019b,0x8660019c,0x8660019d,0x8660019e,0x8660019f,0x866001a8,0x866001a9,0x866001aa,0x866001ab,0x866001ac,0x866001ad,0x866001ae,],
[
0x866001af,0x866001b8,0x866001b9,0x866001ba,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n33Terms4Blocks : List (List ℕ) := [
[
0x117fa02de8e03ba90a7b00ee4562ff085fda0bde00ef242f7403bb1077219172602de8645c800b7e216fa02de505bb10b7520f24322b48643be10ab600ef681dd0853d007733e0c6e70be92f4585b116a361e4483bf1077a10ee4629c4050910a5e014224294045081879100ee841df803b99077a10ee45e18e4431b8db224bf1af4365d117245a9ca7ce3ca0a642820697655c89044dc00638004c3900086e000,0x8b11614268284403592d0b143162022c48c57e086b4115f601ac8ac50d18a1e4142442844035d17873f00d6e81acc43991e06193b570e0972d142421ae04508806b610d64c1cc0438f0871c60d7021aec035b086b22f0c3621864795e25707899125ce53a71d5c3c50d646184d09044dc00638004c3900106a000,0x879d00d3081e5843c9087136b152e01a68454a80698414fc229f0453d16079d10f3e21e7403582079810f2c21e48b034e8869950e2e21c5443899706153b560ec933c0d3c21a7043ba8069820ee481b40435f086ba20d7681a78434e086982f0c2e21854795a25607895124ce53871cdc3a180d2e4184c95664dc00638004c39001866000,0x10caa3e1965432b08654780c6e3e1861432e8865b50cae21955e1522d1f4fc31c88637584fd93a291e18754a4d8026388006037000868011,0x10c763e18fc7831e0863a3f0c6e7e1850783298865150c7a218ede1502d1ece831c88637584fc6d381c1e06c734c4d8026388006037001064011,0x218758318a861e10c38d81864a030a24863510c666187c430ebc2785e3ba4861b10c3281858430a25a76a9c150e8a39a7861344d8026388006435000864012,0x16f11b02d6c91b836d85b516c561d146fcdbd26e8657c16e457b16c47d5c595492c5b4165395f2574a93f64e934532141c3d484d802c1c801437000868014,0x5933f66419756509924c5f097b467959d266c7595264d9586a54128565154e19025fcd7b1956c9591d4fc6d384814c8501c0ed215624d802c1c801437001064014,0x15c4657525c89706e574a15825e497755cc971784f17c3f3c57c95d384ed538590f143b594d802c1c801835000864015,0x4f428378cf2493e4cf513dc64f11374e8b622d4a8964e1f0785b4165a4bb22e08b452644973a1e58741e14c85070f5b49131c00261c801437000868017,0x13410bd283444d313450be12f0f8da13610d7135460bf12f44b622d534925c1e874565155e895124cb4791b1c864532140703b7a1c00261c801437001064017,0x126cc9f327049a6b2cc4b1227449b225cac927f1d8e03f6d2544933b1d54722a0f143b1891c00261c8018350008640118,0x5544b54ce550294f476d3e64ed5381ce4dc00e1b800434008866001a,0x47e681f4e47a2b1dc77c7861d54721cf1c40081b800434008866001d,0x45e5171b85b4164b0575150e43f1df14c85070f543a1d80e40021b8004340088660028,0x1142642840e83ba907723c0d7637c1a5c603598c0697380c2450ab94120709b8006070008c072002c,],
[
0x1142642840e83ba907723c0d763961a5c603598c0697380c2450ab94120709b8006070008c072002d,0x1142642840e83ba907723c0d7639e1a5c603598c0697380c2450ab94120709b8006070008c072002e,0x8a133c0eea5301a5c603598c0697380c2450ab94120709b8006070008c072002f,0x1142682844e03baa07733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c0720038,0x45089e07733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c0720039,0x11424a2844bc3ba287733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c072003a,0x11424a2844bc3ba287733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c072003b,0x431c0d60f03309b004e071001c06c012c,0x431bbc27c3969b004e071001c06c012d,0x431b0ce863960c6ef09f170f233a9b004e071001c06c012e,0x431b0ce863960c6ef09f170f233a9b004e071001c06c012f,0x431b0ce863960c6ef09f170f233a9b004e071001c06c0138,0x431b0ce863960c6ef09f170f233a9b004e071001c06c0139,0x431b0ce863960c6ef09f170f233a9b004e071001c06c013a,0x431b0ce863960c6ef09f170f233a9b004e071001c06c013b,0x218606e030d08618784ecec743a0c24b09b004e0710024068012c,],
[
0x2186072430d08618784ecec743f0c24b09b004e0710024068012d,0x218686b0744b0c24b09b004e0710024068012e,0x21865e13a7e0c24b09b004e0710024068012f,0x2186073830da0619784e8e0754e0c24b09b004e07100240680138,0x2186073830da0619784e8e0754e0c24b09b004e07100240680139,0x2186073830da0619784e8e0754e0c24b09b004e0710024068013a,0x2186073830da0619784e8e0754e0c24b09b004e0710024068013b,0x2185072430b08614784e4ec722d0c24b09b004e071002c064012c,0x2185076830b08614784e4ec723a0c24b09b004e071002c064012d,0x2185077c30b08614784e4ec723e0c24b09b004e071002c064012e,0x218507a430b08614784e4ec72490c24b09b004e071002c064012f,0x218507a430b08614784e4ec724b0c24b09b004e071002c0640138,0x218586b0724c0c24b09b004e071002c0640139,0x21855e1387f0c24b09b004e071002c064013a,0x218507a030b88615784e0ec734c0c24b09b004e071002c064013b,0xb224bf0ef0a64281d2ae709b005a039001406c013c,],
[
0xaf84bdafb224bf0c2f6f09f2f0a64281faae709b005a039001406c013d,0xaf84bdafb224bf0e2f6f09f2d0a642825aae709b005a039001406c013e,0x2be34b2252bdbc27c9e29ac2ae709b005a039001406c013f,0xaf88bd2eb228bf8faf6f09f268a6828a72ae709b005a039001406c0148,0x2bd34afe3ebdbc27cb228a72ae709b005a039001406c0149,0xafaabd2e320abf8faf6f09f260a4a28a72ae709b005a039001406c014a,0xafaabd2e320abf8faf6f09f260a4a28a72ae709b005a039001406c014b,0xab8f8af12b8f09db7078b69b005a039001c068013c,0xab831aaf12b8f09db7078d09b005a039001c068013d,0x2af0f4078d89b005a039001c068013e,0xaba334af2abaf09d35878de9b005a039001c068013f,0x2aebc2743b49b005a039001c0680148,0xab8334afbabaf09d3487af29b005a039001c0680149,0xab8334afbabaf09d3487af29b005a039001c068014a,0xab8334afbabaf09d3487af29b005a039001c068014b,0x2ac0c6ab44ac3c272dc1d0f2ac709b005a0390024064013c,],
[
0x2ac0cf2b44ac3c272dc1d15aac709b005a0390024064013d,0x2ac0d5ab44ac3c272dc1d17aac709b005a0390024064013e,0x2ac0d6ab44ac3c272dc1d1d2ac709b005a0390024064013f,0x2ac0d6ab44ac3c272dc1d1e2ac709b005a03900240640148,0xab43d01d1eaac709b005a03900240640149,0x2ac8d62b44acbc270dc1d1eaac709b005a0390024064014a,0xab2f09c0d5aac709b005a0390024064014b,0x96e45a1c97645c11683583c9c0a64282f1229038004e039002406c014c,0x97645c0ef0a6428359229038004e039002406c014d,0x96c45aa517645c316a3583c160a6428379229038004e039002406c014e,0x25b26176365a8d60f05229be1229038004e039002406c014f,0x96c85a2417685c8c96a3583c0f8a6828bd1229038004e039002406c0158,0x25a26172325a8d60f05628bd1229038004e039002406c0159,0x96ea5a1f974a5c8c96a3583c0f0a4a28bd1229038004e039002406c015a,0x96ea5a1f974a5c8c96a3583c0f0a4a28bd1229038004e039002406c015b,0x24b2613024b0d60ea761e279229038004e039002c068014c,],
[
0x24b2e93024b0d60ea761e2e1229038004e039002c068014d,0x24b3513024b0d60ea761e341229038004e039002c068014e,0x9303d01e359229038004e039002c068014f,0x92e3583a0cf1229038004e039002c0680158,0x24b3613264b8d60e8721eb69229038004e039002c0680159,0x24b3613264b8d60e8721eb69229038004e039002c068015a,0x24b3613264b8d60e8721eb69229038004e039002c068015b,0x924b44a0924358399d87431438004e0390034064014c,0x924d64a0924358399d87431e38004e0390034064014d,0x924f04a0924358399d87433638004e0390034064014e,0x924f44a0924358399d87433c38004e0390034064014f,0x924f44a0924358399d87435038004e03900340640158,0x924f24a0924358399d87435238004e03900340640159,0x24a0f407435238004e0390034064015a,0x2498d60e43b838004e0390034064015b,0xa763ba9b80062036008c06a005c,],
[
0xaa4f09f96a763d49b80062036008c06a005d,0xa7e51e9b80062036008c06a005e,0xaa6f89f94a743dc9b80062036008c06a005f,0xaa6f89f94a743dc9b80062036008c06a0068,0xaa6f89f94a743dc9b80062036008c06a0069,0xaa6f89f94a743dc9b80062036008c06a006a,0xaa6f89f94a743dc9b80062036008c06a006b,0xa723b09b800620360094066005c,0xaa07e9faf2723ba9b800620360094066005d,0xaa0969fad2723d29b800620360094066005e,0xaa09c9fa7a723d89b800620360094066005f,0xaa0b09fa6a723dc9b8006203600940660068,0xa7e5769b8006203600940660069,0xaa2b29fa62703de9b800620360094066006a,0xaa2b29fa62703de9b800620360094066006b,0xa7a969d1ca723f89b80066034008c066006c,],
[
0xa7ab89d1ca725129b80066034008c066006d,0xa7251a9b80066034008c066006e,0xa78d89d972725309b80066034008c066006f,0xa78dc9d962725349b80066034008c0660078,0xa7657c9b80066034008c0660079,0xa7ade9d95a705369b80066034008c066007a,0xa7ade9d95a705369b80066034008c066007b,0x8faf23c1d0ea3bc388016036008c06a0018c,0x8ea3d6388016036008c06a0018d,0x8f831c3c970ea3de388016036008c06a0018e,0x8f253a388016036008c06a0018f,0x8fa3323c958e83f4388016036008c06a00198,0x8fa3323c958e83f4388016036008c06a00199,0x8fa3323c958e83f4388016036008c06a0019a,0x8fa3323c958e83f4388016036008c06a0019b,0x8f6903c358e63b238801603600940660018c,],
[
0x8e63bc38801603600940660018d,0x8f4ba3caf8e63d438801603600940660018e,0x8f4d03cae0e63da38801603600940660018f,0x8f4d43cad0e63de388016036009406600198,0x8f4d63cac8e63f0388016036009406600199,0x8f259238801603600940660019a,0x8f6d63cac8e43f038801603600940660019b,0x8ee9e3a1c8e63fa38801a034008c0660019c,0x8eed03a1c8e651438801a034008c0660019d,0x8eeda3a1c8e651c38801a034008c0660019e,0x8e653238801a034008c0660019f,0x8ecf23a978e653638801a034008c066001a8,0x8ecf43a970e653838801a034008c066001a9,0x8ea59438801a034008c066001aa,0x8eef43a970e453838801a034008c066001ab,0x8b682cbf8a64281d87a3be1c800a036008c06a001bc,],
[
0x8b682c8cc0a64281d87a3d81c800a036008c06a001bd,0x8b682c8ce8a64281d87a3f01c800a036008c06a001be,0x8b6356299e87a3f61c800a036008c06a001bf,0x229a0a255c1c800a036008c06a001c8,0x8b2356289c8783fa1c800a036008c06a001c9,0x8b6a2c8cf0a4a289c8783fa1c800a036008c06a001ca,0x8b6a2c8cf0a4a289c8783fa1c800a036008c06a001cb,0x8aca2aa70a6428360763b41c800a0360094066001bc,0x8aca2aaf8a6428360763be1c800a0360094066001bd,0x8aca2ab60a6428360763d61c800a0360094066001be,0x8acf629b70763dc1c800a0360094066001bf,0x8aca2a370a6828b50763f01c800a0360094066001c8,0x8a8f628b48763f21c800a0360094066001c9,0x8ae82a370a4a28b48763f21c800a0360094066001ca,0x22928a25b41c800a0360094066001cb,0x87eb41e1c8763fc1c800e034008c066001cc,],
[
0x87ed61e1c8765161c800e034008c066001cd,0x87ef01e1c87651e1c800e034008c066001ce,0x87ef41e1c8765341c800e034008c066001cf,0x8765381c800e034008c066001d8,0x87cf61e9c07653a1c800e034008c066001d9,0x87cf61e9c07653a1c800e034008c066001da,0x87a59a1c800e034008c066001db,0x21b0046035000c064011ec,0x21b0046035000c064011ed,0x21b0046035000c064011ee,0x21b0046035000c064011ef,0x21b0046035000c064011f8,0x21b0046035000c064011f9,0x21b0046035000c064011fa,0x21b0046035000c064011fb,0x2184de136009e0e20029c,],
[
0x2184de136009e0e20029d,0x2184de136009e0e20029e,0x2184de136009e0e20029f,0x2184de136009e0e2002a8,0x2184de136009e0e2002a9,0x2184de136009e0e2002aa,0x2184de136009e0e2002ab,0x2184de136009e0e2002ac,0x2184de136009e0e2002ad,0x2184de136009e0e2002ae,0x2184de136009e0e2002af,0x2184de136009e0e2002b8,0x2184de136009e0e2002b9,0x2184de136009e0e2002ba,0x2184de136009e0e2002bb,0x2184de136009e0e2002bc,],
[
0x2184de136009e0e2002bd,0x2184de136009e0e2002be,0x2184de136009e0e2002bf,0x2184de136009e0e2002c8,0x2184de136009e0e2002c9,0x2184de136009e0e2002ca,0x2184de136009e0e2002cb,0x2184de136009e0e2002cc,0x2184de136009e0e2002cd,0x2184de136009e0e2002ce,0x2184de136009e0e2002cf,0x155de13600bc0720029c,0x155de13600bc0720029d,0x155de13600bc0720029e,0x155de13600bc0720029f,0x155de13600bc072002a8,],
[
0x155de13600bc072002a9,0x155de13600bc072002aa,0x155de13600bc072002ab,0x155de13600bc072002ac,0x155de13600bc072002ad,0x155de13600bc072002ae,0x155de13600bc072002af,0x155de13600bc072002b8,0x155de13600bc072002b9,0x155de13600bc072002ba,0x155de13600bc072002bb,0x155de13600bc072002bc,0x155de13600bc072002bd,0x155de13600bc072002be,0x155de13600bc072002bf,0x155de13600bc072002c8,],
[
0x155de13600bc072002c9,0x155de13600bc072002ca,0x155de13600bc072002cb,0x155de13600bc072002cc,0x155de13600bc072002cd,0x155de13600bc072002ce,0x155de13600bc072002cf,0x12446b070009e072002d8,0x12446b070009e072002d9,0x12446b070009e072002da,0x12446b070009e072002db,0x12446b070009e072002dc,0x12446b070009e072002dd,0x12446b070009e072002de,0x12446b070009e072002df,0x12446b070009e072002e8,],
[
0x12446b070009e072002e9,0x12446b070009e072002ea,0x12446b070009e072002eb,0x12446b070009e072002ec,0x12446b070009e072002ed,0x12446b070009e072002ee,0x12446b070009e072002ef,0x12446b070009e072002f8,0x12446b070009e072002f9,0x12446b070009e072002fa,0x12446b070009e072002fb,0x12446b070009e072002fc,0x12446b070009e072002fd,0x12446b070009e072002fe,0x12446b070009e072002ff,0x12446b070009e07200388,],
[
0x12446b070009e07200389,0x12446b070009e0720038a,0x12446b070009e0720038b,0x537000d606e0029c,0x537000d606e0029d,0x537000d606e0029e,0x537000d606e0029f,0x537000d606e002a8,0x537000d606e002a9,0x537000d606e002aa,0x14f867537000d606e002ab,0x14f867537000d606e002ac,0x14f867537000d606e002ad,0x14f867537000d606e002ae,0x14f867537000d606e002af,0x14f867537000d606e002b8,],
[
0x14f867537000d606e002b9,0x14f867537000d606e002ba,0x14f867537000d606e002bb,0x14f867537000d606e002bc,0x14f867537000d606e002bd,0x14f867537000d606e002be,0x14f867537000d606e002bf,0x14f867537000d606e002c8,0x14f867537000d606e002c9,0x14f867537000d606e002ca,0x14f867537000d606e002cb,0x14f867537000d606e002cc,0x14f867537000d606e002cd,0x14f867537000d606e002ce,0x14f867537000d606e002cf,0x14e9e137000f406a0029c,],
[
0x537000f406a0029d,0x14edf137000f406a0029e,0x14edf137000f406a0029f,0x14edf137000f406a002a8,0x14edf137000f406a002a9,0x14edf137000f406a002aa,0x537000f406a002ab,0x14ec63537000f406a002ac,0x14ec63537000f406a002ad,0x14ec63537000f406a002ae,0x14ec63537000f406a002af,0x14ec63537000f406a002b8,0x537000f406a002b9,0x537000f406a002ba,0x537000f406a002bb,0x537000f406a002bc,],
[
0x537000f406a002bd,0x14e866937000f406a002be,0x14e866937000f406a002bf,0x14e866937000f406a002c8,0x14e866937000f406a002c9,0x14e866937000f406a002ca,0x14e866937000f406a002cb,0x14e866937000f406a002cc,0x14e866937000f406a002cd,0x14e866937000f406a002ce,0x14e866937000f406a002cf,0x14e0fd370014e0660029c,0x14e12d370014e0660029d,0x14e139370014e0660029e,0x14e161370014e0660029f,0x5370014e066002a8,],
[
0x14e565370014e066002a9,0x14e565370014e066002aa,0x14e171370014e066002ab,0x14e17d370014e066002ac,0x14e1a5370014e066002ad,0x5370014e066002ae,0x14e5a9370014e066002af,0x14e5a9370014e066002b8,0x14e1b1370014e066002b9,0x14e1b9370014e066002ba,0x5370014e066002bb,0x14e5bd370014e066002bc,0x14e5bd370014e066002bd,0x14e1e1370014e066002be,0x5370014e066002bf,0x14e5e5370014e066002c8,],
[
0x14e5e5370014e066002c9,0x5370014e066002ca,0x14e5e5370014e066002cb,0x14e5e5370014e066002cc,0x5370014e066002cd,0x5370014e066002ce,0x14e1e1370014e066002cf,0x471003c06e002d8,0x11e46ac71003c06e002d9,0x11e46ac71003c06e002da,0x11e46ac71003c06e002db,0x11e46ac71003c06e002dc,0x11e46ac71003c06e002dd,0x11e46ac71003c06e002de,0x471003c06e002df,0x471003c06e002e8,],
[
0x471003c06e002e9,0x471003c06e002ea,0x471003c06e002eb,0x471003c06e002ec,0x11e06f071003c06e002ed,0x11e06f071003c06e002ee,0x11e06f071003c06e002ef,0x11e06f071003c06e002f8,0x11e06f071003c06e002f9,0x11e06f071003c06e002fa,0x11e06f071003c06e002fb,0x11e06f071003c06e002fc,0x11e06f071003c06e002fd,0x11e06f071003c06e002fe,0x11e06f071003c06e002ff,0x11e06f071003c06e00388,],
[
0x11e06f071003c06e00389,0x11e06f071003c06e0038a,0x11e06f071003c06e0038b,0x11d1e471000d606a002d8,0x11d1f471000d606a002d9,0x471000d606a002da,0x11d462071000d606a002db,0x11d462071000d606a002dc,0x11d462071000d606a002dd,0x11d462071000d606a002de,0x11d063871000d606a002df,0x471000d606a002e8,0x11d466471000d606a002e9,0x11d466471000d606a002ea,0x11d466471000d606a002eb,0x11d466471000d606a002ec,],
[
0x471000d606a002ed,0x11d467871000d606a002ee,0x11d467871000d606a002ef,0x11d467871000d606a002f8,0x11d467871000d606a002f9,0x471000d606a002fa,0x471000d606a002fb,0x471000d606a002fc,0x471000d606a002fd,0x11d06a071000d606a002fe,0x11d06a071000d606a002ff,0x11d06a071000d606a00388,0x11d06a071000d606a00389,0x11d06a071000d606a0038a,0x11d06a071000d606a0038b,0x11c92071000f4066002d8,],
[
0x11c93071000f4066002d9,0x11c93c71000f4066002da,0x11c96471000f4066002db,0x11c96871000f4066002dc,0x471000f4066002dd,0x11cd6871000f4066002de,0x11c97471000f4066002df,0x11c9a071000f4066002e8,0x11c9a871000f4066002e9,0x11c9ac71000f4066002ea,0x471000f4066002eb,0x11cdac71000f4066002ec,0x11c9b471000f4066002ed,0x11c9bc71000f4066002ee,0x11c9e071000f4066002ef,0x471000f4066002f8,],
[
0x11cde071000f4066002f9,0x11c9e471000f4066002fa,0x11c9e871000f4066002fb,0x471000f4066002fc,0x11cde871000f4066002fd,0x11c9e871000f4066002fe,0x471000f4066002ff,0x11cde871000f406600388,0x471000f406600389,0x11cde471000f40660038a,0x471000f40660038b,0x45321406b439001e06e0038c,0x45321406e439001e06e0038d,0x114c6f839001e06e0038e,0x45341446f039001e06e0038f,0x11446f039001e06e00398,],
[
0x45251446f039001e06e00399,0x45251446f039001e06e0039a,0x453214072839001e06e0039b,0x114c73c39001e06e0039c,0x453414473439001e06e0039d,0x114473439001e06e0039e,0x452514473439001e06e0039f,0x452514473439001e06e003a8,0x114c77039001e06e003a9,0x453414476839001e06e003aa,0x114476839001e06e003ab,0x452514476839001e06e003ac,0x452514476839001e06e003ad,0x114c7a039001e06e003ae,0x439001e06e003af,0x11487a439001e06e003b8,],
[
0x11487a439001e06e003b9,0x114077039001e06e003ba,0x452514077039001e06e003bb,0x452514077039001e06e003bc,0x114077039001e06e003bd,0x114077039001e06e003be,0x453414077039001e06e003bf,0x10f1e839003c06a0038c,0x10f1f839003c06a0038d,0x10f062439003c06a0038e,0x439003c06a0038f,0x10f462c39003c06a00398,0x10f462c39003c06a00399,0x10f462c39003c06a0039a,0x10f063c39003c06a0039b,0x10f066839003c06a0039c,],
[
0x439003c06a0039d,0x10f467039003c06a0039e,0x10f467039003c06a0039f,0x10f467039003c06a003a8,0x10f067c39003c06a003a9,0x439003c06a003aa,0x10f46a439003c06a003ab,0x10f46a439003c06a003ac,0x10f46a439003c06a003ad,0x439003c06a003ae,0x10f46ac39003c06a003af,0x10f46ac39003c06a003b8,0x10f46ac39003c06a003b9,0x439003c06a003ba,0x439003c06a003bb,0x439003c06a003bc,],
[
0x10f06ac39003c06a003bd,0x10f06ac39003c06a003be,0x10f06ac39003c06a003bf,0x10e92439000d60660038c,0x10e93439000d60660038d,0x10e96039000d60660038e,0x10e96839000d60660038f,0x10e96c39000d606600398,0x10e96c39000d606600399,0x439000d60660039a,0x10e97839000d60660039b,0x10e9a439000d60660039c,0x10e9ac39000d60660039d,0x10e9b039000d60660039e,0x10e9b039000d60660039f,0x439000d6066003a8,],
[
0x10e9b839000d6066003a9,0x10e9e039000d6066003aa,0x10e9e439000d6066003ab,0x10e9e439000d6066003ac,0x439000d6066003ad,0x10e9e839000d6066003ae,0x10e9ec39000d6066003af,0x10e9ec39000d6066003b8,0x439000d6066003b9,0x10e9ec39000d6066003ba,0x10e9ec39000d6066003bb,0x439000d6066003bc,0x10e9e839000d6066003bd,0x439000d6066003be,0x439000d6066003bf,0x437001e068013c8,],
[
0x437001e068013c9,0x437001e068013ca,0x437001e068013cb,0x437001e068013cc,0x437001e068013cd,0x437001e068013ce,0x437001e068013cf,0x437001e068013d8,0x437001e068013d9,0x437001e068013da,0x437001e068013db,0x437001e068013dc,0x437001e068013dd,0x437001e068013de,0x437001e068013df,0x437001e068013e8,],
[
0x437001e068013e9,0x437001e068013ea,0x437001e068013eb,0x437001e068013ec,0x437001e068013ed,0x437001e068013ee,0x437001e068013ef,0x437001e068013f8,0x437001e068013f9,0x437001e068013fa,0x437001e068013fb,0x437003c064013c8,0x437003c064013c9,0x437003c064013ca,0x437003c064013cb,0x437003c064013cc,],
[
0x437003c064013cd,0x437003c064013ce,0x437003c064013cf,0x437003c064013d8,0x437003c064013d9,0x437003c064013da,0x437003c064013db,0x437003c064013dc,0x437003c064013dd,0x437003c064013de,0x437003c064013df,0x437003c064013e8,0x437003c064013e9,0x437003c064013ea,0x437003c064013eb,0x437003c064013ec,],
[
0x437003c064013ed,0x437003c064013ee,0x437003c064013ef,0x437003c064013f8,0x437003c064013f9,0x437003c064013fa,0x437003c064013fb,0x435001e064013fc,0x435001e064013fd,0x435001e064013fe,0x435001e064013ff,0x435001e06401488,0x435001e06401489,0x435001e0640148a,0x435001e0640148b,0x435001e0640148c,],
[
0x435001e0640148d,0x435001e0640148e,0x435001e0640148f,0x435001e06401498,0x435001e06401499,0x435001e0640149a,0x435001e0640149b,0x435001e0640149c,0x435001e0640149d,0x435001e0640149e,0x435001e0640149f,0x435001e064014a8,0x435001e064014a9,0x435001e064014aa,0x435001e064014ab,0x435001e064014ac,],
[
0x435001e064014ad,0x435001e064014ae,0x435001e064014af,0xa6e004ec,0xa6e004ed,0xa6e004ee,0xa6e004ef,0xa6e004f8,0xa6e004f9,0xa6e004fa,0xa6e004fb,0xa6e004fc,0xa6e004fd,0xa6e004fe,0xa6e004ff,0xa6e00588,],
[
0xa6e00589,0xa6e0058a,0xa6e0058b,0xa6e0058c,0xa6e0058d,0xa6e0058e,0xa6e0058f,0xa6e00598,0xa6e00599,0xa6e0059a,0xa6e0059b,0xa6e0059c,0xa6e0059d,0xa6e0059e,0xa6e0059f,0xa6e005a8,],
[
0xa6e005a9,0xa6e005aa,0xa6e005ab,0xa6e005ac,0xa6e005ad,0xa6e005ae,0xa6e005af,0xa6e005b8,0xa6e005b9,0xa6e005ba,0xa6e005bb,0xa6e005bc,0xa6e005bd,0xa6e005be,0xa6e005bf,0xa6e005c8,],
[
0xa6e005c9,0xa6e005ca,0xa6e005cb,0xa6e005cc,0xa6e005cd,0xa6e005ce,0xa6e005cf,0xa6e005d8,0xa6e005d9,0xa6e005da,0xa6e005db,0x8e2004ec,0x8e2004ed,0x8e2004ee,0x8e2004ef,0x8e2004f8,],
[
0x8e2004f9,0x8e2004fa,0x8e2004fb,0x8e2004fc,0x8e2004fd,0x8e2004fe,0x8e2004ff,0x8e200588,0x8e200589,0x8e20058a,0x8e20058b,0x8e20058c,0x8e20058d,0x8e20058e,0x8e20058f,0x8e200598,],
[
0x8e200599,0x8e20059a,0x8e20059b,0x8e20059c,0x8e20059d,0x8e20059e,0x8e20059f,0x8e2005a8,0x8e2005a9,0x8e2005aa,0x8e2005ab,0x8e2005ac,0x8e2005ad,0x8e2005ae,0x8e2005af,0x8e2005b8,],
[
0x8e2005b9,0x8e2005ba,0x8e2005bb,0x8e2005bc,0x8e2005bd,0x8e2005be,0x8e2005bf,0x8e2005c8,0x8e2005c9,0x8e2005ca,0x8e2005cb,0x8e2005cc,0x8e2005cd,0x8e2005ce,0x8e2005cf,0x8e2005d8,],
[
0x8e2005d9,0x8e2005da,0x8e2005db,0x872004ec,0x872004ed,0x872004ee,0x872004ef,0x872004f8,0x872004f9,0x872004fa,0x872004fb,0x872004fc,0x872004fd,0x872004fe,0x872004ff,0x87200588,],
[
0x87200589,0x8720058a,0x8720058b,0x8720058c,0x8720058d,0x8720058e,0x8720058f,0x87200598,0x87200599,0x8720059a,0x8720059b,0x8720059c,0x8720059d,0x8720059e,0x8720059f,0x872005a8,],
[
0x872005a9,0x872005aa,0x872005ab,0x872005ac,0x872005ad,0x872005ae,0x872005af,0x872005b8,0x872005b9,0x872005ba,0x872005bb,0x872005bc,0x872005bd,0x872005be,0x872005bf,0x872005c8,],
[
0x872005c9,0x872005ca,0x872005cb,0x872005cc,0x872005cd,0x872005ce,0x872005cf,0x872005d8,0x872005d9,0x872005da,0x872005db,0x86c014ec,0x86c014ed,0x86c014ee,0x86c014ef,0x86c014f8,],
[
0x86c014f9,0x86c014fa,0x86c014fb,0x86c014fc,0x86c014fd,0x86c014fe,0x86c014ff,0x86c01588,0x86c01589,0x86c0158a,0x86c0158b,0x86c0158c,0x86c0158d,0x86c0158e,0x86c0158f,0x86c01598,],
[
0x86c01599,0x86c0159a,0x86c0159b,0x86c0159c,0x86c0159d,0x86c0159e,0x86c0159f,0x86c015a8,0x86c015a9,0x86c015aa,0x86c015ab,0x86c015ac,0x86c015ad,0x86c015ae,0x86c015af,0x86c015b8,],
[
0x86c015b9,0x86c015ba,0x86c015bb,0x86c015bc,0x86c015bd,0x86c015be,0x86c015bf,0x86c015c8,0x86c015c9,0x86c015ca,0x86c015cb,0x86c015cc,0x86c015cd,0x86c015ce,0x86c015cf,0x86c015d8,],
[
0x86c015d9,0x86c015da,0x86c015db,0x868014ec,0x868014ed,0x868014ee,0x868014ef,0x868014f8,0x868014f9,0x868014fa,0x868014fb,0x868014fc,0x868014fd,0x868014fe,0x868014ff,0x86801588,],
[
0x86801589,0x8680158a,0x8680158b,0x8680158c,0x8680158d,0x8680158e,0x8680158f,0x86801598,0x86801599,0x8680159a,0x8680159b,0x8680159c,0x8680159d,0x8680159e,0x8680159f,0x868015a8,],
[
0x868015a9,0x868015aa,0x868015ab,0x868015ac,0x868015ad,0x868015ae,0x868015af,0x868015b8,0x868015b9,0x868015ba,0x868015bb,0x868015bc,0x868015bd,0x868015be,0x868015bf,0x868015c8,],
[
0x868015c9,0x868015ca,0x868015cb,0x868015cc,0x868015cd,0x868015ce,0x868015cf,0x868015d8,0x868015d9,0x868015da,0x868015db,0x864014ec,0x864014ed,0x864014ee,0x864014ef,0x864014f8,],
[
0x864014f9,0x864014fa,0x864014fb,0x864014fc,0x864014fd,0x864014fe,0x864014ff,0x86401588,0x86401589,0x8640158a,0x8640158b,0x8640158c,0x8640158d,0x8640158e,0x8640158f,0x86401598,],
[
0x86401599,0x8640159a,0x8640159b,0x8640159c,0x8640159d,0x8640159e,0x8640159f,0x864015a8,0x864015a9,0x864015aa,0x864015ab,0x864015ac,0x864015ad,0x864015ae,0x864015af,0x864015b8,],
[
0x864015b9,0x864015ba,0x864015bb,0x864015bc,0x864015bd,0x864015be,0x864015bf,0x864015c8,0x864015c9,0x864015ca,0x864015cb,0x864015cc,0x864015cd,0x864015ce,0x864015cf,0x864015d8,],
[
0x864015d9,0x864015da,0x864015db,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n33Terms5Blocks : List (List ℕ) := [
[
0x8e33017bc029c0685feb0e1501c26639d4070800a17117fe34397405fb00bdf01464c2fd4c5f900bdf0146e22fc4051a30a123143c22d44c50b08a151166c02844a053998a711146ac39e8c73b08e7831ce822850473980a1061ce0028e4c72e00a3311cbc028fcc72d00a3d1147423964051a00a304143a2286445088d0e16191c6402ff40569b8e1c01c34638c0070f00bfc016f623860c70a00e12217fe02fec053d30bf6317f082f7885ee80ab430ee822a74454d80a7a00ee6229ec685b900b11014e8c29c0050998b7110d64c2948c52e08b5f314ac2295445ae00a51614246287845a898a161142a22cd80508ac86551f0cb2a1958432a1437a8d896b668dc9b6e2da0b60507a141bc679248a78314e8229d8c53810a5f317f82296845fd80a58114a062f7803bc88a1c117ba0286003bb08a1010ee4c2cd0058a98b300162222cc8058998b1e015fa21ad4458e80afa00d6682c68458c08b164162422bf8457d38a780143662b4c053a00a1f114ec629c0050990a5f0142001aecc3be88a5a1156e0296003bd08a5030eea22870453d80a1800ee422841e431b8f861850cba2196d432b886554b7411be36f09bb195f45b815e85b01f574b0f933d44f7193c44dd3a2d88b52a25975522d1f4785a4160b453880a1210d70229780508806b610d6422940450817863910c6e58af12b8a5d917045a293224b9da7ec9d148f0c3a8f0a4428b8783e489a6c0131c40061c004837000868010,0x87921e17a201e6905dc08e570177402ed803ca08e550177002b6403c90f07b85173422b7c03fe0f079d10f3e01e6c43cea0add00f3022b6c03cb08ad900f24381ec843d80f8e5700f282395403c920e5211ca0238f805fe00b7b181c7a01ef803dd08e3b00f7801ee1071c007b711c6c01ed4471a007b170f3221e5c43c980774214f401dcc85e820bb9117b402eec45ec00bb900ffc3c2f4445eb80bd3117aa02f4403fb20bbe0176822ef005d908bb801760e2e7445cf88b9d00ff882e6045cb08b9470ff621fe443fba0698515f222bdc03898f07d910fb601f5c43eca0af500fa822bcc03e908af100fa0e1e7443cf8079b10f3a82b7403cc08adb00f2c22b6403c925863b1f0c7e3c18f0431d0cb247ecc032caca93263a68217a506889a6268a17c25e1f07f510fe681fc043ef08b92016f601f71c3ea087d21172202dfc03e810b7c016f041e6043cb08b7700f2442dd083c990ad70152c01a6c456a80a9400d3282b40053f88abe014fa22b4c055e00a7b7157422ae0455b0077d2156e01de8853f08a7c114f401dd4853d8077230f3821fd403cf087f300f3801ac503f80079910fbc01e5c43ee0079370fa821f4843e82079810f2c21e492031b9f86141e0ca621945431e8863b3c5f497a467d59c2668759426499593c3684d8435c4d5182fc4bd12d88b54d249ad502d1ec74575150b834f0869c10f2001dd4034c1077f00ee441dec43b98f863910c6e36c892fc6bd0cab44ac0f12a2499727e369c0e0f036398c8a44288e07452ab9a6c0131c40061c004837001064010,0x1152a01ae84558806d2114fa22d4c053d806bc116a201d70035d08a9900dbc22a54454b88a9500e3022a48036a88a9000da621d6c453f806d0114fa01af8453d806ba7a16b601b6045ac806d6216a601af045a8806ba116ae22d5445a880b102167e01bc0459e806de10dba21b6c4509006d71167401b44459c006bf1166c01aec4508006b34d0f3a01a60454e88a9f1153a01c684558807961156601e484558a0a951152e22a54038c20a7e00e2e229f0038a88a7a00e269e1afc435d906fb10df241dc0037b0875e00de821d700379086d510da641b40435f086ba10eb221d5c43aaae061d60c62a1878430e2c2e032ba12e64b8ad13664f993824d348a9600d3622a50034c8871010dfc2286c037e08a7f00dec229f4037a08a7b0143e01bc88368086be1142601ae88508006bb290ea421d40439f0873c10e7421ce0439f006b610e6c21cd04399086b210e663c1a74434c9071010dfc21bf0438b806f610e2a01bd04389806f220da021af8435d1f0619280c289218d443199861f10c3a7aae142b24bc12ecab912e0be59896244e893644b959243189e178ee701f1c86d110d7e21aec435c886ba00d6e21acc7c30d8861940c2c21850655e2570ac95124cf13b54e0a87451cca83d50e8e03099a6c0131c40061c004c35000864011,0x432fb067350ce0219786033cb067d50cf4219e06433b8867530ce22197d3432a8f865950cac21950bc31d0f863e1e0c7a218ec6830eb063150c3c218706434a8869330d22219fc6833b8867530ce22197c7a1544c1fde031b8f861850cba2196d432b8865540c2a3c194843282863c10c743d6a99caa0529ea58f8723d958ec3be18e4431ba427cc9daa70383cb0e8a398dc26e0011c002e1b800434008866003,0x5d347ecdd627549d32f76c1d957d49f327c41df27709da17509d2486f11b02d6c91b836d85b516c4643089b244ff93fa4fdabf04fb153300cb13ea4f98b2a4c993aa4e98dae232ba92e44b80dc2a83162fa8badce8a37e6de937432be0b722bd8b623eae142b24bc12ecab912e0b4a99caa0529e8ec8b482c160aca2a9c87c3d0af92ba349f3276a9c240a4428b878a1d8dc26e0020e00281b800434008866006,0x27f8a2e27d8a3a28d8e1fe28889fe28b8a3228bb5a6a299923a28d8a6228f89e83c8a8a2626f09fa27d89e47868a178506809a4268217e25e9f13664f993824d0cd8fc7e2fa8ba3b46d09b086b89aa305f897a25b116a3859096044e093444b15926be3e9c8f4563b9d0b482c160aca2a9c87c7124a89263a3c30eaa390c8a4428b878a1d8f40e20010e00241b8004340088660019,0x8bfc016f6f62ff485fd2e8b92016f6322e4405bf90b7c016f0ba2b4c643be90ab700ef459c5b9168721e4083bf9077b3814e00284c852f80a10214a2701e4003ba9077f00ee441dec6b031c363204bfb717645c11683d03c1c0a44288d069668558a091484d8027038800e038008c06c011f,0x22f7803bc90bdd00eec7c2e4805bd9c0b76216ea7c2b4ce03ba10a7a00ee63bcbe92f43361e4083bf8c07722a14e00284c852f80a10181420541e4003ba9077f00ee4301dc86b031baf3204bf8c2f4bc5d91703789f2f0a44288f869668558a091484d8027038800e038008c06c0128,0x117fa02de9283ba10a7a00ee6922ff085fd8e8bde00ef242f7403bb307732b172402dec785c800b7e216fa02de4745bb10b7560f26562b4c783be10ab600ef63a1dd0853d007737e0c6cd0be92f49e5b116a941e4083bfb077a60ee43c29c0050990a5f01420c294185080f079000eea41dfc03b93077a60ee433c18e5831bad3204bf8e2f4b45d9170c5a8dd27c5c3c960a442895869668558a091484d8027038800e038008c06c0129,0x10ee8962ff07c5ef007791b0ee67c2e4005bf0f8b761b0f267c1df07c3ba0c586365d5f564b64c0f20361de983b90d8a700142636294185080d879000eea361de983b90cf063960c6e9ec814af49e5d8d96a3749f170f252291c069668558a091484d8027038800e038008c06c012a,0x117f802ded303ba20a7b00ee47e2ff105fd0d8bde00ef282f7003bb8c87731c172602de8a05c800b7e416f802de06c5bb20b74190f26382b48a03be20ab700ef4361dd1053d807721890c6cb6bea2f69a5b2168901e4103bf0c877a60ee43229c00509a0a5e0142232294185080c879000eea81df803b98c877a60ee433c18e5831ba6b208bf0faf49a5da172325a8dd27c5c3c8f8a482817069668558a091484d8027038800e038008c06c012b,0x229ec03b9258bfa1f17b801ddc643b9a40b7c016f03e2dd0643c9a40ab700ef43e29ec03b90c486365f5ed64b44c0efc321de983b90e8a5e0142232294185080e877e00ee6321de983b90cf063960c6eb2bf0faf4b25c8c96a3749f170f2562817069668558a091484d8027038800e038008c06c012c,0x117fa02de9303baa8a7b00ee47c2ff545fd0d0bdf00ef0a2f7003bb8c87731b172402deca05c880b7f516f802de0685bba8b74190f26362b4ca03bea8ab700ef4341dd5453d807721890c6cb4be2af6985ba9687e1e4543bf0c877a60ee43029c4050928a5e0142232294185080c079100ee8a1df803b98c877a60ee433c18e5831ba6322abf0faf4985d2972325a8dd27c5c3c8f0a6a2817069668558a091484d8027038800e038008c06c012d,0x117fa02de9303baa8a7b00ee47c2ff545fd0d0bdf00ef0a2f7003bb8c87731b172402deca05c880b7f516f802de0685bba8b74190f26362b4ca03bea8ab700ef4341dd5453d807721890c6cb4be2af6985ba9687e1e4543bf0c877a60ee43029c4050928a5e0142232294185080c079100ee8a1df803b98c877a60ee433c18e5831ba6322abf0faf4985d2972325a8dd27c5c3c8f0a6a2817069668558a091484d8027038800e038008c06c012e,0x8b1061424828400359bc0b153162222c4cc57e886b5115f401acd7c50d98a1f4142642840035db5873e00d6c81ac84399bc06186f575b0964b142621ae44508006b710d66741cc4438f8871d3a0d7221ae8035b886b31ab0c3421861b95f2575b89812586b53b3b1d0ec3d1b0d667018492091484d8027038800e0380094068011f,0x8b1061424828400359be8b153162222c4cc57e886b5115f401acd7c50d98a1f4142642840035db5873e00d6c81ac84399bc06186f575b0965c142621ae44508006b710d66741cc4438f8871d3a0d7221ae8035b886b31ab0c3421861b95f2575b89812586b53b3b1d0ec3d280d667018492091484d8027038800e03800940680128,],
[
0x45880c78b153162222c4db050d98a1f790e7c01ad8b609669142621ae44508006b73b0e6221c7cec35c886ba00d6e3581869bd5f782604961e81d0ec3d2c0d667018492091484d8027038800e03800940680129,0x2284c62458a8c8afc10d68bc286c645093c86b31e8570734509886b950d645e1cc5438e1786b950d643581865ad5f5571ac981b94e9ac3d2f0d667018492091484d8027038800e0380094068012a,0x8b10615f882be80359af0a1e6142482840035dbc0733780c30574284d0508806b640d64701c79038e1c06bb00d6c81ac86a030da061978571b0971b84e8e0756a0d667018492091484d8027038800e0380094068012b,0x1142201ac8624589b06b5315f401acde0508006bb5f0e7c01ad9835918733780c30daaeb512cd81ae0c508806b640d645a1cc0c38f2071c2d0d7061aec035b206b21a80c3681865a55e7571a499325c6e13a381d4e43c390d667018492091484d8027038800e0380094068012c,0x8b1141426a284403593e0b153162242c4d057e906b5315f401acd6850d98a1f61426a2840035daf873e00d6cc1ac8c399bc06186d575a8966a142441ae0c508806b640d645a1cc0c38f2071c2d0d7061aec035b206b21a80c3681865a55e7571a499325c6e13a381d4e43c390d667018492091484d8027038800e0380094068012d,0x8b1141426a284403593e0b153162242c4d057e906b5315f401acd6850d98a1f61426a2840035daf873e00d6cc1ac8c399bc06186d575a8966a142441ae0c508806b640d645a1cc0c38f2071c2d0d7061aec035b206b21a80c3681865a55e7571a499325c6e13a381d4e43c390d667018492091484d8027038800e0380094068012e,0x879c00d3281e5c43c988712189152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc925a0d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b1e0d2c501848a157684d8027038800e038009c064011f,0x879c00d3281e5c43c98871218e152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc926b0d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b2b0d2c501848a157684d8027038800e038009c0640128,0x879c00d3281e5c43c98871218e152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc92780d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b2f0d2c501848a157684d8027038800e038009c0640129,0x21e70034c8cd0a9600d3622a50034cb7079c10f3c21e700358b7069c10d30f21851bd596f249e834f8869d10ee801a64e8368886bf10d76741a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b3a0d2c501848a157684d8027038800e038009c064012a,0x879c00d3241e5843c90871318c152c01a6c454a00699414fc229f0453d34079c10f3c21e700358a079810f2c21e49a034e0869850e2e21c544389b506146f565bc927a0d3e21a7443ba0069940ee45c1b44435f886bb40d765c1a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b3c0d2c501848a157684d8027038800e038009c064012b,0x43cb0cd0a7e114f8d41e7143cc087966a0d38a1c5c438a965124f21a7c434eb07722d0da221afd835d96869f10d3a3581859bd5b782504921e81c8ec3b3d0d2c501848a157684d8027038800e038009c064012c,0x879318d152e01a69053f10a7b6a0f3e81e6083c9b5069940e2e41c48769581e80d3e41dd4034c287722d0da241ae9435d96869f20d303581855b95b2561b8941ae4e1b83b3d0d2c501848a157684d8027038800e038009c064012d,0x21c4c63454a00699414fa229edac3ce006b140f2e21e4dbc38a087126b0c285b01a7043ba8069850ee45c1af8435d286bb2e0d3821a606ac30b8861578561bc931ad4e0ec73780d2c501848a157684d8027038800e038009c064012e,0x86542ca0c32a1970432d1678f835a18e0b3d3b791e4e87429e4dc00703800462036008c06a002f,0x86592ab0c3258195c432a8f42a453818dca713f2d4ec6ac742ab4dc00703800462036008c06a0038,],
[
0x432b8f406364b0cba3e195cae47d1ca0c72c18dca713f19e1e0b8742af4dc00703800462036008c06a0039,0x432a0ef86364c0cb43e19507a15329a0c72c18dca713f294e9f4782dd4dc00703800462036008c06a003a,0x10caa5819646832b206541df0c6c5c18646832e2065a1b0cac819507a1534d1f073431cb063729c4fca53a7d1e0ac752ba4dc00703800462036008c06a003b,0x10caa5819646832b206541df0c6c5c18646832e2065a1b0cac819507a1534d1f073431cb063729c4fca53a7d1e0ac752ba4dc00703800462036008c06a003c,0x10caa5819646832b206541df0c6c5c18646832e2065a1b0cac819507a1534d1f073431cb063729c4fca53a7d1e0ac752ba4dc00703800462036008c06a003d,0x10caa5819646832b206541df0c6c5c18646832e2065a1b0cac819507a1534d1f073431cb063729c4fca53a7d1e0ac752ba4dc00703800462036008c06a003e,0x863a2ca0c2a3c194843281678f4f818e0e2139481e5ac722994dc007038004620360094066002f,0x863f2ab0c2a7a18f4431d8f42a03d618dca713f5e4e46ac7229e4dc0070380046203600940660038,0x10c765818fcac31e8863b7a0c6c31a1854ac329886511e0c7a218ec7a150581ec66431cb063729c4fd69394c1e17c722aa4dc0070380046203600940660039,0x10c765818fcb431e8863b7d0c6c3101854b4329886511e0c7a218ec7a150581ec67031cb063729c4fd3d394f1e170722ad4dc007038004620360094066003a,0x10c765818fcb431e8863b7f0c6cfc1854b4329886511e0c7a218ec7a150581ec67831cb063729c4fd3539591e168722af4dc007038004620360094066003b,0x431e8c486361aa0ca63e18f4ae47b19f0c72c18dca713f19e1e164722b84dc007038004620360094066003c,0x431d0c406361ab0ca03e18e87a1511ef0c72c18dca713f4c4e168783894dc007038004620360094066003d,0x10c765818fcb031e0863a1880c6cfc1854b0329086501e0c78218e87a151581e867c31cb063729c4fd31385a1e164732b84dc007038004620360094066003e,0x2187183182861f10c3a31418617030abe863410c6461878430e0f427ad63b0c5861a10c3070185c430a8f5a74729cbd0ea72390fe8612484dc00703800466034008c066003f,0x2187183182861f10c3a31e18617030abe863410c6461878430e0f427ad63b0ce061a10c3070185c430a8f5a74729cbd0ea72391450612484dc00703800466034008c0660048,],
[
0x10c383fe1855f431a086322cf1d86a430d1c861710c2a5389cbd0ea72391470612484dc00703800466034008c0660049,0x10c623f2185462c30f8861d1e84f0a6030c96861710c2a3dc9d972723563914c8612484dc00703800466034008c066004a,0x218750318a861f10c3a33618616030abe863510c66a187c430e8f4278d23b8d6861b40c3256185c430a8fc276589cbe0e85e3914d8612484dc00703800466034008c066004b,0x10c3e33a186073031ab061f2ca1dc6b830da06192a0c2e3f49d8d40e85c3914e0612484dc00703800466034008c066004c,0x10c3833818607343193061c1e84f4a3c30da06192b0c283f29d95a70fa3a1650612484dc00703800466034008c066004d,0x218750318a061e10c3833818616030abe063410c64a1878430e0f427ad23b0d7061b40c32541858430a0fca76569c3e8e85c3994e0612484dc00703800466034008c066004e,0x5bd46c47a1d046f8dbc26edbd5d2c81690581bc57895c1ac4eca64522144ec3c1ef4dc00d01c0056036008c06a005f,0x16f51b13a6c91b836d85b516c46a9d046f8dbc26eca97c16e457b16c5295d19e5486a85a41607355e2571fd3f2d4eca64522144ec3c1fc4dc00d01c0056036008c06a0068,0x16c91b81af7411be3c5f05b915ecbf85a41607695e18d4fcae8522144ec3c2884dc00d01c0056036008c06a0069,0x16f0f9b2196dc5b41a974065bd395f05b956c0e95c1ae54c6605a1e857955d18b4fca53a28e148f43c28b4dc00d01c0056036008c06a006a,0x5b746c46bdbd46ecb57c45e91b01e854cbf55d18b4fca53a28c1490502be4dc00d01c0056036008c06a006b,0x16c0f9b866d4db11aa6f865bb2e6e0d7a46c0e15d1b854c668581dc57dd5d18b4fca53a298140e43d28d4dc00d01c0056036008c06a006c,0x16f15b0396c95b846d89b536c4675d056f91bc56ecb17d26e0d7a46c0e15d1b854c6345a51607715f757462d3f294e8a2c535140e43d28d4dc00d01c0056036008c06a006d,0x16f15b0396c95b846d89b536c4675d056f91bc56ecb17d26e0d7a46c0e15d1b854c6345a51607715f757462d3f294e8a2c535140e43d28d4dc00d01c0056036008c06a006e,0x16487e99f567099a69564b60575151399125f9b15a25606b1391e81488516c0e872957284dc00d01c00560360094066005f,0x5924c66419756509927b5f097b2f67d59c2668b995264ce5591af5406a45751517d9125f8617b5c5689584e4fd79391e81488516c0e873d57284dc00d01c005603600940660068,],
[
0x5924c66419756509921885f097b2a67d59c2668ed95264cb1591bc540670575151b19125f8717b585689585a4fd69391e81488516c0e876d57284dc00d01c005603600940660069,0x16641971995f0a99f4c6549932a5646f95019a15ded91295ed355a2561753f4f4e47a0526e0e877957284dc00d01c00560360094066006a,0x5934a664197565499318a5f117a1e67d59d266cf595264ca9591be540668575155b99145fc7d7b4b5689585f4fd35391e81490506a0e87a157284dc00d01c00560360094066006b,0x16546657a2a674fd95389155ed7f1f5ed295a6a4fcae450690e87a557284dc00d01c00560360094066006c,0x5924a660196465499218a5f557a1e67919d2668f5952648ad581bd54466c564155b99055fc7d7b4a568959684fd31381e814d450690e87a557284dc00d01c00560360094066006d,0x59218a5f557a2c668fd921e8544a359055fc7d7b4c565a13f4c4e07a0535140b2957284dc00d01c00560360094066006e,0x15c0657425cc97118c571715925e097655c89701e84f473c3e5a57895c1ac4e8e53929d0f4e43a28e4dc00d01c005a034008c066006f,0x15c0657425cc971199571715925e097655c89701e84f473c3e6b57895c1ac4e8e53929d0f4e43a29b4dc00d01c005a034008c0660078,0x57028a56497825d8ef83e7857877d3929d0f4e43a29f4dc00d01c005a034008c0660079,0x15c1d7525c897019b575695925e097675cc9711e84f07343e7a57955d1ac4ecb93929d0f4e43a2aa4dc00d01c005a034008c066007a,0x5751f95646d7325c47a13c2ce5746b13b2c4e4b383a2ac4dc00d01c005a034008c066007b,0x15cc6795c5b5e465733af0fded5f75746b13b2c90f0e03a2ad4dc00d01c005a034008c066007c,0x15c157415cc97019c571695815e497675cc9701e84f47343f7b57dd5d1ac4ecad3829e0f0e03a2ad4dc00d01c005a034008c066007d,0x15c06715c5d5d865701e84f4b215f75746b13b2b4e0a783c2dd4dc00d01c005a034008c066007e,0x4f52837ccf35f3e0cf413d864f01371b8b722d1789718a1f5685a41606ecba22e48b5392604961ae1e0e8756e1488513b0f0bac90381c400701c0056036008c06a0018f,0x13d463cf833d04f61e825c7705a4160730ba22e4ec9812587a0756e1488513b0f0be090381c400701c0056036008c06a00198,],
[
0x4f528378cf26c3e0cf413d878f11375b8b622d5649718f1f1345a4160764ba22e58b42d2604961ba1e4b8756e1488513b0f0bf090381c400701c0056036008c06a00199,0x1379bcf82c3c5bcb62ad16877cba1b2d0a8981be1e4664523d0f0bfc90381c400701c0056036008c06a0019a,0x4f36f3d4b0dc6c2d90b41e81f4aa0ba42e064b42b25c6f4792b1d1b0524140ee890381c400701c0056036008c06a0019b,0x13d8a0f03371e0b44d25c66c7d4d16077cb8192d0a099325c6f4792b1d1e050390f4e2490381c400701c0056036008c06a0019c,0x4f41e378cf26c3e0cf423d8a0f03371acb752d1349719b1f5205a5160768bb52e064b428264c971bd1e4ac746b14d450390f4e2490381c400701c0056036008c06a0019d,0x4f41e378cf26c3e0cf423d8a0f03371acb752d1349719b1f5205a5160768bb52e064b428264c971bd1e4ac746b14d450390f4e2490381c400701c0056036008c06a0019e,0x13450bc283404d213410bf12f570db13650d6135060be12f04b722d06f4931981ed645751507e0941249f4786b1ccf4522145b03a38e1c400701c005603600940660018f,0x4d142f0660db13650d61350764931e915d4542892504921e81ccf4522145b03a39b1c400701c0056036009406600198,0x13450bc283444d313450be12f1a4db13650d6135074bf12f44b622d46e09319d1e930575150a38941248624795f1ccf4522145b03a39f1c400701c0056036009406600199,0x1344a8d1134c4d16e36c4d92c2fc4bd12d86e09319f1e9285729d25049218c1e570733d149b83a3aa1c400701c005603600940660019a,0x13448bd1e3444d313450bf12f5a4db13650d713547cbf12f44b642d06b09319f1e928575154a60941248638795a1ccf4524141a83a3ac1c400701c005603600940660019b,0x12f478d152fc4bd6e35c4d51f2fc4bd62d06b09319e1e93c5529825049218f1e564734a141a43a3ad1c400701c005603600940660019c,0x13490bf6b3690d7282fc8b752d0e34564154a60941981e4638535141a43a3ad1c400701c005603600940660019d,0x4d142f1acd94350a0bc12dd4b42ca1ecba09318f1e564723d14d45048e1c400701c005603600940660019e,0x1268c9e327449b1892c84b0227049a22597c931ef1ddb03e1bf2504921af1d0e4737a0f4e43a3ba1c400701c005a034008c0660019f,0x1268c9e327449b18e2c84b0227049a22597c931ef1ddb03e1d82504921af1d0e4737a0f4e43a3bf1c400701c005a034008c066001a8,],
[
0x1268c9e327449b18e2c84b0227049a22597c931ef1ddb03e1dd2504921af1d0e4737a0f4e43a3cb1c400701c005a034008c066001a9,0x126866cb212c1b0932db0f877c9412487a0737a0f4e43a3ce1c400701c005a034008c066001aa,0x127c66c9d126da4931ef1d8b2c9412486e4752f1cc6ac3a3d81c400701c005a034008c066001ab,0x126c49f227449b18c2cc4b1227449b32597c931ee1d9b03f1df2504921ba1d4b8737b0f0e03a3d91c400701c005a034008c066001ac,0x49d18d2ccc9d4258ee43f1df2506ec751a90f0e03a3d91c400701c005a034008c066001ad,0x49a18d2c0c9a3258b34772cc24c6e8752e1c9ec3c4891c400701c005a034008c066001ae,0x53c3cf4e8e5395bc4d802f01b0046035000c064011bf,0x5547a54db5504c4f0eed3e2d4e8e5395c94d802f01b0046035000c064011c8,0x55048b4f969395cd4d802f01b0046035000c064011c9,0x55518a549a9503f4f4f3d3e294ecb9395d84d802f01b0046035000c064011ca,0x55518c549a1503f4f4f653e294ecb1395da4d802f01b0046035000c064011cb,0x5524f84f8a53b5fe4d802f01b0046035000c064011cc,0x55418d5497d513f4f0f693e294ecad385db4d802f01b0046035000c064011cd,0x55418d5497d513f4f0f693e294ecad385db4d802f01b0046035000c064011ce,0x47f7e1f1b47b5f1d8ea4793a1d0e4735bd1c002901b0046035000c064011ef,0x4763ec1d0e4735ca1c002901b0046035000c064011f8,],
[
0x47e1981f5b47a5a1d8f2c782e1d0e4735ce1c002901b0046035000c064011f9,0x47a4a81e170735d91c002901b0046035000c064011fa,0x47f19c1f1ac7a581dcf68782b1d4bc735db1c002901b0046035000c064011fb,0x47f19d1f1a87a581dcf6c782b1d4b8735dc1c002901b0046035000c064011fc,0x47c58d1e0ac7568a1c002901b0046035000c064011fd,0x47e19d1f1a87b581d8f6c782b1d4b8725dc1c002901b0046035000c064011fe,0x45f51746305a4161a0565155b43e3a91488513b0f0e43b5be0e002301b0046035000c0640129f,0x45f51746645a4161a0565155b43e3ba1488513b0f0e43b5cb0e002301b0046035000c064012a8,0x45f51746645a4161a0565155b43e3bf1488513b0f0e43b5cf0e002301b0046035000c064012a9,0x45f19c169b0567a0f8f24523d0f0e43b5da0e002301b0046035000c064012aa,0x45651512b8524141a83b5dc0e002301b0046035000c064012ab,0x45d19c161b0546d0fcf3850390f4e03b5dd0e002301b0046035000c064012ac,0x45f217463c5a5161a0574151b43f3c914d450390f4e03b5dd0e002301b0046035000c064012ad,0x45a5161668535140e43d68d0e002301b0046035000c064012ae,0x1142442845b83ba10773780d7471a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012df,0x1142442845b83ba10773780d747321a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012e8,],
[
0x8a12780ee891c1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012e9,0x1142482841b03ba20772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ea,0x45083c0772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012eb,0x11426a2841ac3baa8772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ec,0x11426a2841ac3baa8772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ed,0x1142442845b83ba10773780d747541a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ee,0x8a12780ee893e1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ef,0x1142482841b03ba20772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012f8,0x45083c0772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012f9,0x11426a2841ac3baa8772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012fa,0x11426a2841ac3baa8772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012fb,0x8a12780ee89581a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012fc,0x1142482841b03ba20772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012fd,0x45083c0772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012fe,0x11426a2841ac3baa8772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070012ff,0x11426a2841ac3baa8772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e07001388,],
[
0x8a12780ee89701a58f03591e06961ac0c26f0ab3c1223589b004f071001e07001389,0x21a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138a,0x8a13780eea9721a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138b,0x8a13780eea9721a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138c,0x4508bc0773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138d,0x11426a2845ac3baa8773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138e,0x11426a2845ac3baa8773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700138f,0x4508bc0773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e07001398,0x4508bc0773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e07001399,0x1142482845b03ba20773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e0700139a,0x29b8006b070008d606e002df,0x431c16c0f07f69b8006b070008d606e002e8,0x431c16c0f07f69b8006b070008d606e002e9,0x431c16c0f07f69b8006b070008d606e002ea,0x431c16c0f07f69b8006b070008d606e002eb,0x431c16c0f07f69b8006b070008d606e002ec,],
[
0x431c16c0f07f69b8006b070008d606e002ed,0x431b8f427c9ba9b8006b070008d606e002ee,0x431b8f427c9ba9b8006b070008d606e002ef,0x431b8f427c9ba9b8006b070008d606e002f8,0x431b8f427c9ba9b8006b070008d606e002f9,0x431b8f427c9ba9b8006b070008d606e002fa,0x431b8f427c9ba9b8006b070008d606e002fb,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e002fc,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e002fd,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e002fe,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e002ff,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e00388,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e00389,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038a,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038b,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038c,],
[
0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038d,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038e,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0038f,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e00398,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e00399,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e0039a,0x21864b3c30d886191e84e9bc751ad0c265389b8006b070008f406a002df,0x2186cb60751b90c265389b8006b070008f406a002e8,0x218607a13b2a80c265389b8006b070008f406a002e9,0x21864b7030d206181e84edb0741bc0c265389b8006b070008f406a002ea,0x21864b7030d206181e84edb0741bc0c265389b8006b070008f406a002eb,0x21864b7030d206181e84edb0741bc0c265389b8006b070008f406a002ec,0x21864b7030d206181e84edb0741bc0c265389b8006b070008f406a002ed,0x2186cb60751ca0c265389b8006b070008f406a002ee,0x218607a13b2b90c265389b8006b070008f406a002ef,0x21864ba430d206181e84edb0741cd0c265389b8006b070008f406a002f8,],
[
0x21864ba430d206181e84edb0741cd0c265389b8006b070008f406a002f9,0x21864ba430d206181e84edb0741cd0c265389b8006b070008f406a002fa,0x21864ba430d206181e84edb0741cd0c265389b8006b070008f406a002fb,0x10c265389b8006b070008f406a002fc,0x21868b60741da0c265389b8006b070008f406a002fd,0x21868b60741da0c265389b8006b070008f406a002fe,0x21868b60741da0c265389b8006b070008f406a002ff,0x21868b60741da0c265389b8006b070008f406a00388,0x218647a13a2be0c265389b8006b070008f406a00389,0x218647a13a2be0c265389b8006b070008f406a0038a,0x218647a13a2be0c265389b8006b070008f406a0038b,0x218647a13a2be0c265389b8006b070008f406a0038c,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a0038d,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a0038e,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a0038f,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a00398,],
[
0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a00399,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a0039a,0x21854ba030b886151e84e1bc737c0c265389b8006b0700094e066002df,0x21854bb430b886151e84e1bc731880c265389b8006b0700094e066002e8,0x21854bbc30b886151e84e1bc7318b0c265389b8006b0700094e066002e9,0x21854bbc30b886151e84e1bc7318d0c265389b8006b0700094e066002ea,0x2185cb607318e0c265389b8006b0700094e066002eb,0x218507a1391fd0c265389b8006b0700094e066002ec,0x21854bb830b086141e84e5bc7218e0c265389b8006b0700094e066002ed,0x21854be830b886151e84e1bc731990c265389b8006b0700094e066002ee,0x21854bf030b886151e84e1bc7319c0c265389b8006b0700094e066002ef,0x21854bf030b886151e84e1bc7319e0c265389b8006b0700094e066002f8,0x2185cb607319f0c265389b8006b0700094e066002f9,0x218507a13928e0c265389b8006b0700094e066002fa,0x21854bec30b086141e84e5bc7219f0c265389b8006b0700094e066002fb,0x21854bf030b886151e84e1bc731a90c265389b8006b0700094e066002fc,],
[
0x21854bf030b886151e84e1bc731ab0c265389b8006b0700094e066002fd,0x2185cb60731ac0c265389b8006b0700094e066002fe,0x218507a13929b0c265389b8006b0700094e066002ff,0x21854bec30b086141e84e5bc721ac0c265389b8006b0700094e06600388,0x21854be830b886151e84e1bc731ad0c265389b8006b0700094e06600389,0x2185cb60731ae0c265389b8006b0700094e0660038a,0x218507a13929d0c265389b8006b0700094e0660038b,0x21854be430b086141e84e5bc721ae0c265389b8006b0700094e0660038c,0x2185cb60731ae0c265389b8006b0700094e0660038d,0x218507a13929d0c265389b8006b0700094e0660038e,0x21854bbc30b086141e84e5bc721ae0c265389b8006b0700094e0660038f,0x10c265389b8006b0700094e06600398,0x21858b60721ad0c265389b8006b0700094e06600399,0x218547a13829c0c265389b8006b0700094e0660039a,0xb204bf9df0a44288d6aac3589b800b603800bc06e0039b,0xb204bf9df0a44288dcaac3589b800b603800bc06e0039c,],
[
0xb20790290df2ac3589b800b603800bc06e0039d,0xb208bf1de0a48280de2ac3589b800b603800bc06e0039e,0xafc790280de2ac3589b800b603800bc06e0039f,0xb22abf1dd8a6a280de2ac3589b800b603800bc06e003a8,0xb22abf1dd8a6a280de2ac3589b800b603800bc06e003a9,0xaf84bd8dcb204bf96af63d09f0dc8a44288e52ac3589b800b603800bc06e003aa,0x2be0ddb2074bd8f427c35c290e7aac3589b800b603800bc06e003ab,0xaf88bd0d7b208bf1c2f63d09f0d60a48280e6aac3589b800b603800bc06e003ac,0x2bd0ddafc70bd8f427c370280e6aac3589b800b603800bc06e003ad,0xafaabd0d7322abf1c2f63d09f0d58a6a280e6aac3589b800b603800bc06e003ae,0xafaabd0d7322abf1c2f63d09f0d58a6a280e6aac3589b800b603800bc06e003af,0x2be0ddb207ebd8f427c352290ee2ac3589b800b603800bc06e003b8,0xaf88bd0d7b208bf1eaf63d09f0cf8a48280ed2ac3589b800b603800bc06e003b9,0x2bd0ddafc7abd8f427c356280ed2ac3589b800b603800bc06e003ba,0xafaabd0d7322abf1eaf63d09f0cf0a6a280ed2ac3589b800b603800bc06e003bb,0xafaabd0d7322abf1eaf63d09f0cf0a6a280ed2ac3589b800b603800bc06e003bc,],
[
0x2be0ddb2096bd8f427c33a290f42ac3589b800b603800bc06e003bd,0xaf63d09f17eaac3589b800b603800bc06e003be,0x2be8ddb2298bd8f427c338298f4aac3589b800b603800bc06e003bf,0x2be8ddb2298bd8f427c338298f4aac3589b800b603800bc06e003c8,0x2bd8ddafe7ebd8f427c352288ee2ac3589b800b603800bc06e003c9,0xafaabd8d7322abf9faf63d09f0ce0a6a288ee2ac3589b800b603800bc06e003ca,0xafaabd8d7322abf9faf63d09f0ce0a6a288ee2ac3589b800b603800bc06e003cb,0x2bd8ddafe7ebd8f427c352288ee2ac3589b800b603800bc06e003cc,0x2bd8ddafe7ebd8f427c352288ee2ac3589b800b603800bc06e003cd,0xaf88bd8d7b208bf9faf63d09f0ce8a48288ee2ac3589b800b603800bc06e003ce,0xaba3beaf92ba3d09d0ef07a53c9b800b6038008d606a0039b,0x2af9e407a5549b800b6038008d606a0039c,0xab83d8afaab83d09d8ed87a55a9b800b6038008d606a0039d,0x2ae0f42769109b800b6038008d606a0039e,0xaba3d8af3ab83d09d8ec87855e9b800b6038008d606a0039f,0xaba3d8af3ab83d09d8ec87855e9b800b6038008d606a003a8,],
[
0xaba3d8af3ab83d09d8ec87855e9b800b6038008d606a003a9,0x2af9e407a5769b800b6038008d606a003aa,0xab83f2afaab83d09d8ed87a57c9b800b6038008d606a003ab,0x2ae0f42769329b800b6038008d606a003ac,0xaba3f2af3ab83d09d8ec8785909b800b6038008d606a003ad,0xaba3f2af3ab83d09d8ec8785909b800b6038008d606a003ae,0xaba3f2af3ab83d09d8ec8785909b800b6038008d606a003af,0x2af9e407a5969b800b6038008d606a003b8,0x29b800b6038008d606a003b9,0x2af1e407859a9b800b6038008d606a003ba,0x2af1e407859a9b800b6038008d606a003bb,0x2af1e407859a9b800b6038008d606a003bc,0x2ae8f427493c9b800b6038008d606a003bd,0xab83f2af0caba3d09d0e787859e9b800b6038008d606a003be,0xab83f2af0caba3d09d0e787859e9b800b6038008d606a003bf,0xab83f2af0caba3d09d0e787859e9b800b6038008d606a003c8,],
[
0x2ae8f427493c9b800b6038008d606a003c9,0x2ae8f427493c9b800b6038008d606a003ca,0x2ae8f427493c9b800b6038008d606a003cb,0xaba3f2af8caba3d09d0e787a59e9b800b6038008d606a003cc,0xaba3f2af8caba3d09d0e787a59e9b800b6038008d606a003cd,0xaba3f2af8caba3d09d0e787a59e9b800b6038008d606a003ce,0x2ac8fc2b64ac8f42703bc1da4aae3589b800b6038008f40660039b,0x2ac8feab64ac8f42703bc1da6aae3589b800b6038008f40660039c,0x2ac8ffab64ac8f42703bc1dac2ae3589b800b6038008f40660039d,0x2ac8ffab64ac8f42703bc1dad2ae3589b800b6038008f40660039e,0xab67901dadaae3589b800b6038008f40660039f,0x2ac0ff2b64ac0f42723bc1dadaae3589b800b6038008f4066003a8,0xab03d09c95caae3589b800b6038008f4066003a9,0x2ac9452b64ac8f42703bc1daf2ae3589b800b6038008f4066003aa,0x2ac9462b64ac8f42703bc1db4aae3589b800b6038008f4066003ab,0x2ac9462b64ac8f42703bc1db5aae3589b800b6038008f4066003ac,],
[
0xab67901db62ae3589b800b6038008f4066003ad,0x2ac145ab64ac0f42723bc1db62ae3589b800b6038008f4066003ae,0xab03d09c9652ae3589b800b6038008f4066003af,0x2ac9462b64ac8f42703bc1db72ae3589b800b6038008f4066003b8,0x2ac9462b64ac8f42703bc1dbc2ae3589b800b6038008f4066003b9,0xab67901dbcaae3589b800b6038008f4066003ba,0x2ac145ab64ac0f42723bc1dbcaae3589b800b6038008f4066003bb,0xab03d09c967aae3589b800b6038008f4066003bc,0x2ac9452b64ac8f42703bc1dbd2ae3589b800b6038008f4066003bd,0xab67901dbdaae3589b800b6038008f4066003be,0x2ac144ab64ac0f42723bc1dbdaae3589b800b6038008f4066003bf,0xab03d09c96caae3589b800b6038008f4066003c8,0xab67901dbdaae3589b800b6038008f4066003c9,0x2ac0ffab64ac0f42723bc1dbdaae3589b800b6038008f4066003ca,0xab03d09c96caae3589b800b6038008f4066003cb,0xab67901dbd2ae3589b800b6038008f4066003cc,],
[
0xaae3589b800b6038008f4066003cd,0xab23d09c16c2ae3589b800b6038008f4066003ce,0x97445c9df0a44288f49203d0388006b038008f406e003cf,0x96e45a3417445cb1685b03cb40a44288f69203d0388006b038008f406e003d8,0x25bb5174365a16c0f2ba290fd1203d0388006b038008f406e003d9,0x96e85aaf17485c0c9685b03cad8a48280fc1203d0388006b038008f406e003da,0x25ab5170325a16c0f2be280fc1203d0388006b038008f406e003db,0x96ca5aae976a5c0c9685b03cad0a6a280fc1203d0388006b038008f406e003dc,0x96ca5aae976a5c0c9685b03cad0a6a280fc1203d0388006b038008f406e003dd,0x97445c9df0a44288ff1203d0388006b038008f406e003de,0x974790291459203d0388006b038008f406e003df,0x97485c1de0a48281449203d0388006b038008f406e003e8,0x970790281449203d0388006b038008f406e003e9,0x976a5c1dd8a6a281449203d0388006b038008f406e003ea,0x976a5c1dd8a6a281449203d0388006b038008f406e003eb,0x25b37974505a96c0f0b02914c1203d0388006b038008f406e003ec,],
[
0x96c85a3597485c0f16a5b03c270a48281471203d0388006b038008f406e003ed,0x25a379703c5a96c0f0b4281471203d0388006b038008f406e003ee,0x96ea5a35176a5c0f16a5b03c268a6a281471203d0388006b038008f406e003ef,0x96ea5a35176a5c0f16a5b03c268a6a281471203d0388006b038008f406e003f8,0x25b37974585a96c0f0982914e1203d0388006b038008f406e003f9,0x96a5b03c1741203d0388006b038008f406e003fa,0x25bb79765a5a96c0f0962994e9203d0388006b038008f406e003fb,0x25bb79765a5a96c0f0962994e9203d0388006b038008f406e003fc,0x25ab7972505a96c0f0b02894c1203d0388006b038008f406e003fd,0x96ea5ab5176a5c9416a5b03c258a6a2894c1203d0388006b038008f406e003fe,0x96ea5ab5176a5c9416a5b03c258a6a2894c1203d0388006b038008f406e003ff,0x25ab7972505a96c0f0b02894c1203d0388006b038008f406e00488,0x25ab7972505a96c0f0b02894c1203d0388006b038008f406e00489,0x96c85ab597485c9416a5b03c260a482894c1203d0388006b038008f406e0048a,0x24bbd93224b96c0e8de1e8d71203d0388006b0380094e06a003cf,0x24b8c413224b96c0e8de1e8dd1203d0388006b0380094e06a003d8,],
[
0x9327901e8de9203d0388006b0380094e06a003d9,0x92c5b03a9561203d0388006b0380094e06a003da,0x24b8c513064b16c0eada1e0df9203d0388006b0380094e06a003db,0x24b8c513064b16c0eada1e0df9203d0388006b0380094e06a003dc,0x24b8c513064b16c0eada1e0df9203d0388006b0380094e06a003dd,0x24b8c693224b96c0e8de1e8e59203d0388006b0380094e06a003de,0x9327901e8e71203d0388006b0380094e06a003df,0x92c5b03a95e9203d0388006b0380094e06a003e8,0x24b8c793064b16c0eada1e0ec1203d0388006b0380094e06a003e9,0x24b8c793064b16c0eada1e0ec1203d0388006b0380094e06a003ea,0x24b8c793064b16c0eada1e0ec1203d0388006b0380094e06a003eb,0x9327901e8ed9203d0388006b0380094e06a003ec,0x92c5b03a9651203d0388006b0380094e06a003ed,0x24b8c793064b16c0eada1e0ee9203d0388006b0380094e06a003ee,0x24b8c793064b16c0eada1e0ee9203d0388006b0380094e06a003ef,0x24b8c793064b16c0eada1e0ee9203d0388006b0380094e06a003f8,],
[
0x9203d0388006b0380094e06a003f9,0x9307901e0ef9203d0388006b0380094e06a003fa,0x9307901e0ef9203d0388006b0380094e06a003fb,0x9307901e0ef9203d0388006b0380094e06a003fc,0x92e5b03a1661203d0388006b0380094e06a003fd,0x92e5b03a1661203d0388006b0380094e06a003fe,0x92e5b03a1661203d0388006b0380094e06a003ff,0x24b8c693264b96c0e8da1e8ef9203d0388006b0380094e06a00488,0x24b8c693264b96c0e8da1e8ef9203d0388006b0380094e06a00489,0x24b8c693264b96c0e8da1e8ef9203d0388006b0380094e06a0048a,0x9263124a89265b039378765ba388006b0380096c066003cf,0x92631c4a89265b039378765d2388006b0380096c066003d8,0x9263304a89265b039378765d8388006b0380096c066003d9,0x9263304a89265b039378765dc388006b0380096c066003da,0x92631e4a89265b039378765de388006b0380096c066003db,0x24a9e40765de388006b0380096c066003dc,],
[
0x24916c0e67bc388006b0380096c066003dd,0x9263364a89265b039378765f4388006b0380096c066003de,0x92633a4a89265b039378765fa388006b0380096c066003df,0x92633a4a89265b039378765fe388006b0380096c066003e8,0x9263384a89265b03937876710388006b0380096c066003e9,0x24a9e4076710388006b0380096c066003ea,0x24916c0e67de388006b0380096c066003eb,0x92633a4a89265b03937876714388006b0380096c066003ec,0x92633a4a89265b03937876718388006b0380096c066003ed,0x9263384a89265b0393787671a388006b0380096c066003ee,0x24a9e407671a388006b0380096c066003ef,0x24916c0e67f8388006b0380096c066003f8,0x9263364a89265b0393787671c388006b0380096c066003f9,0x9263344a89265b0393787671e388006b0380096c066003fa,0x24a9e407671e388006b0380096c066003fb,0x24916c0e67fc388006b0380096c066003fc,],
[
0x9263304a89265b0393787671e388006b0380096c066003fd,0x24a9e407671e388006b0380096c066003fe,0x24916c0e67fc388006b0380096c066003ff,0x24a9e407671c388006b0380096c06600488,0x24916c0e67fa388006b0380096c06600489,0x2388006b0380096c0660048a,0xa747f89b004f2037001e0680148b,0x29b004f2037001e0680148c,0xa769109b004f2037001e0680148d,0xa769109b004f2037001e0680148e,0xa769109b004f2037001e0680148f,0xa769109b004f2037001e06801498,0xa769109b004f2037001e06801499,0xa7e9ba9b004f2037001e0680149a,0xaa63be9fa62769329b004f2037001e0680149b,0xaa63be9fa62769329b004f2037001e0680149c,],
[
0xaa63be9fa62769329b004f2037001e0680149d,0xaa63be9fa62769329b004f2037001e0680149e,0xaa63be9fa62769329b004f2037001e0680149f,0xa7e9ba9b004f2037001e068014a8,0xa7e9ba9b004f2037001e068014a9,0xa7e9ba9b004f2037001e068014aa,0xa7e9ba9b004f2037001e068014ab,0xa7e9ba9b004f2037001e068014ac,0xaa43d89f9fa7493c9b004f2037001e068014ad,0xaa43d89f9fa7493c9b004f2037001e068014ae,0xaa43d89f9fa7493c9b004f2037001e068014af,0xaa43d89f9fa7493c9b004f2037001e068014b8,0xaa43d89f9fa7493c9b004f2037001e068014b9,0xaa43d89f9fa7493c9b004f2037001e068014ba,0xaa43d89f9fa7493c9b004f2037001e068014bb,0xaa43d89f9fa7493c9b004f2037001e068014bc,],
[
0xaa43d89f9fa7493c9b004f2037001e068014bd,0xaa43d89f9fa7493c9b004f2037001e068014be,0xa707969b004f2037003c0640148b,0xa7079e9b004f2037003c0640148c,0xa707b49b004f2037003c0640148d,0xa707b89b004f2037003c0640148e,0x29b004f2037003c0640148f,0xa727ba9b004f2037003c06401498,0xa727ba9b004f2037003c06401499,0xaa0f49f8dca707d09b004f2037003c0640149a,0xaa0fa9f8d72707d69b004f2037003c0640149b,0xaa0fe9f8d62707da9b004f2037003c0640149c,0xa7eb329b004f2037003c0640149d,0xaa23109f8d5a727dc9b004f2037003c0640149e,0xaa23109f8d5a727dc9b004f2037003c0640149f,0xaa03149f8d4a707f09b004f2037003c064014a8,],
[
0xaa03189f8cfa707f49b004f2037003c064014a9,0xa7eb329b004f2037003c064014aa,0xaa231a9f8cf2727f69b004f2037003c064014ab,0xaa231a9f8cf2727f69b004f2037003c064014ac,0xaa031c9f8cea707f89b004f2037003c064014ad,0xa7eb329b004f2037003c064014ae,0xaa231e9f8ce2727fa9b004f2037003c064014af,0xaa231e9f8ce2727fa9b004f2037003c064014b8,0xa7eb329b004f2037003c064014b9,0xaa231e9f8ce2727fa9b004f2037003c064014ba,0xaa231e9f8ce2727fa9b004f2037003c064014bb,0xa7eb329b004f2037003c064014bc,0xa7eb329b004f2037003c064014bd,0xaa031c9f8cea707f89b004f2037003c064014be,0xa78f49db6a707fe9b004ff035001e064014bf,0xa709169b004ff035001e064014c8,],
[
0xa7a3149d3527091c9b004ff035001e064014c9,0xa7a3189d342709309b004ff035001e064014ca,0xa749f09b004ff035001e064014cb,0xa7831a9d2fa729329b004ff035001e064014cc,0xa7831a9d2fa729329b004ff035001e064014cd,0xa709389b004ff035001e064014ce,0xa7a31e9d3527093e9b004ff035001e064014cf,0xa7a3329d342709529b004ff035001e064014d8,0xa74b129b004ff035001e064014d9,0xa783349d2fa729549b004ff035001e064014da,0xa783349d2fa729549b004ff035001e064014db,0xa709589b004ff035001e064014dc,0xa7095c9b004ff035001e064014dd,0x29b004ff035001e064014de,0xa7295e9b004ff035001e064014df,0xa7295e9b004ff035001e064014e8,],
[
0xa783369daf2709709b004ff035001e064014e9,0xa76b1c9b004ff035001e064014ea,0xa7a3389daea729729b004ff035001e064014eb,0xa7a3389daea729729b004ff035001e064014ec,0xa76b1c9b004ff035001e064014ed,0xa7a3389daea729729b004ff035001e064014ee,0xa7a3389daea729729b004ff035001e064014ef,0xa76b1c9b004ff035001e064014f8,0xa76b1c9b004ff035001e064014f9,0xa783369daf2709709b004ff035001e064014fa,0x8e87fa38004a7037001e068015af,0x8fa3d03c350e891238004a7037001e068015b8,0x8f09d638004a7037001e068015b9,0x8f83d63c2f8ea91838004a7037001e068015ba,0x8f83d63c2f8ea91838004a7037001e068015bb,0x8f83d63c2f8ea91838004a7037001e068015bc,],
[
0x8f83d63c2f8ea91838004a7037001e068015bd,0x8e893438004a7037001e068015be,0x238004a7037001e068015bf,0x8ea93a38004a7037001e068015c8,0x8ea93a38004a7037001e068015c9,0x8ea93a38004a7037001e068015ca,0x8ea93a38004a7037001e068015cb,0x8f29f838004a7037001e068015cc,0x8fa3fa3cad0ea95438004a7037001e068015cd,0x8fa3fa3cad0ea95438004a7037001e068015ce,0x8fa3fa3cad0ea95438004a7037001e068015cf,0x8fa3fa3cad0ea95438004a7037001e068015d8,0x8f29f838004a7037001e068015d9,0x8f29f838004a7037001e068015da,0x8f29f838004a7037001e068015db,0x8f29f838004a7037001e068015dc,],
[
0x8f83fe3cac0e895838004a7037001e068015dd,0x8f83fe3cac0e895838004a7037001e068015de,0x8f83fe3cac0e895838004a7037001e068015df,0x8f83fe3cac0e895838004a7037001e068015e8,0x8f83fe3cac0e895838004a7037001e068015e9,0x8f83fe3cac0e895838004a7037001e068015ea,0x8e479838004a7037003c064015af,0x8f6f63c0e78e47b038004a7037003c064015b8,0x8f6fc3c0e60e47b638004a7037003c064015b9,0x8f63103c0e50e47ba38004a7037003c064015ba,0x8f63123c0e48e47bc38004a7037003c064015bb,0x8f0b3e38004a7037003c064015bc,0x8f43123c0e48e67bc38004a7037003c064015bd,0x8e47d238004a7037003c064015be,0x8e47d838004a7037003c064015bf,0x8e47dc38004a7037003c064015c8,],
[
0x8e47de38004a7037003c064015c9,0x238004a7037003c064015ca,0x8e67de38004a7037003c064015cb,0x8f43303c8df8e47f238004a7037003c064015cc,0x8f43343c8de8e47f638004a7037003c064015cd,0x8f43363c8de0e47f838004a7037003c064015ce,0x8f2b7038004a7037003c064015cf,0x8f63363c8de0e67f838004a7037003c064015d8,0x8f43383c8dd8e47fa38004a7037003c064015d9,0x8f433a3c8dd0e47fc38004a7037003c064015da,0x8f2b7038004a7037003c064015db,0x8f633a3c8dd0e67fc38004a7037003c064015dc,0x8f433a3c8dd0e47fc38004a7037003c064015dd,0x8f2b7038004a7037003c064015de,0x8f633a3c8dd0e67fc38004a7037003c064015df,0x8f2b7038004a7037003c064015e8,],
[
0x8f63383c8dd8e67fa38004a7037003c064015e9,0x8f2b7038004a7037003c064015ea,0x8ecfc3ab68e491038004b6035001e064015eb,0x8ec3163ab68e491838004b6035001e064015ec,0x8e491e38004b6035001e064015ed,0x8ee31e3a358e493238004b6035001e064015ee,0x8ee3303a350e493438004b6035001e064015ef,0x8e89f838004b6035001e064015f8,0x8ec3303a350e693438004b6035001e064015f9,0x8ec3303ab68e493a38004b6035001e064015fa,0x8e495038004b6035001e064015fb,0x8ee3383a358e495438004b6035001e064015fc,0x8ee33a3a350e495638004b6035001e064015fd,0x8e8b1a38004b6035001e064015fe,0x8ec33a3a350e695638004b6035001e064015ff,0x8e495a38004b6035001e06401688,],
[
0x8ee3383a358e495e38004b6035001e06401689,0x8ee33a3a350e497038004b6035001e0640168a,0x8e8b3438004b6035001e0640168b,0x8ec33a3a350e697038004b6035001e0640168c,0x8e497238004b6035001e0640168d,0x8e497438004b6035001e0640168e,0x238004b6035001e0640168f,0x8e697438004b6035001e06401698,0x8ec3363ab50e497438004b6035001e06401699,0x8eab3838004b6035001e0640169a,0x8ee3363ab50e697438004b6035001e0640169b,0x8eab3838004b6035001e0640169c,0x8ee3343ab58e697238004b6035001e0640169d,0x8eab3838004b6035001e0640169e,0x8b482c0f50a4428b78787fc1c005e037001e068016db,0x8b482c0f78a4428b78789141c005e037001e068016dc,],
[
0x8b43fa293c87891a1c005e037001e068016dd,0x22920a09f81c005e037001e068016de,0x8b03fa283687a91e1c005e037001e068016df,0x8b4a2c0fc0a6a283687a91e1c005e037001e068016e8,0x8b4a2c0fc0a6a283687a91e1c005e037001e068016e9,0x8b482c0fe0a4428b78789361c005e037001e068016ea,0x8b4514293c87893c1c005e037001e068016eb,0x22920a0b1a1c005e037001e068016ec,0x8b0514283687a9501c005e037001e068016ed,0x8b4a2c0fe8a6a283687a9501c005e037001e068016ee,0x8b4a2c0fe8a6a283687a9501c005e037001e068016ef,0x8b4514293c8789561c005e037001e068016f8,0x22920a0b341c005e037001e068016f9,0x8b0514283687a95a1c005e037001e068016fa,0x8b4a2c0fe8a6a283687a95a1c005e037001e068016fb,0x8b4a2c0fe8a6a283687a95a1c005e037001e068016fc,],
[
0x8a4b501c005e037001e068016fd,0x87a95e1c005e037001e068016fe,0x8b451029bd07a95e1c005e037001e068016ff,0x8b451029bd07a95e1c005e037001e06801788,0x8a2b381c005e037001e06801789,0x229a8a2b381c005e037001e0680178a,0x229a8a2b381c005e037001e0680178b,0x8b051028b687895e1c005e037001e0680178c,0x8b051028b687895e1c005e037001e0680178d,0x8b442c0fe0a4828b687895e1c005e037001e0680178e,0x8aea2a3e8a44288ee07479a1c005e037003c064016db,0x8aea2a0c50a44288ee0747b21c005e037003c064016dc,0x8ae332290ef0747b81c005e037003c064016dd,0x8aea2a8c60a48280ed0747bc1c005e037003c064016de,0x8aa332280ec8747be1c005e037003c064016df,0x8ac82a8c60a6a280ec8747be1c005e037003c064016e8,],
[
0x229a8a0b701c005e037003c064016e9,0x8aea2a0c78a44288ee0747d41c005e037003c064016ea,0x8ae33c290ef0747da1c005e037003c064016eb,0x8aea2a8cc8a48280ed0747de1c005e037003c064016ec,0x8aa33c280ec8747f01c005e037003c064016ed,0x8ac82a8cc8a6a280ec8747f01c005e037003c064016ee,0x229a8a0b921c005e037003c064016ef,0x8ae33c290ef0747f41c005e037003c064016f8,0x8aea2a8cc8a48280ed0747f81c005e037003c064016f9,0x8aa33c280ec8747fa1c005e037003c064016fa,0x8ac82a8cc8a6a280ec8747fa1c005e037003c064016fb,0x229a8a0b9c1c005e037003c064016fc,0x8ae338290ef0747fc1c005e037003c064016fd,0x8747fe1c005e037003c064016fe,0x8ac336298ef0747fe1c005e037003c064016ff,0x8a6bba1c005e037003c06401788,],
[
0x8a8338288ec8747fe1c005e037003c06401789,0x8ac42a0c78a6a288ec8747fe1c005e037003c0640178a,0x229a8a2bb01c005e037003c0640178b,0x8a8336288ed0747fc1c005e037003c0640178c,0x8a2bb01c005e037003c0640178d,0x22920a2bb01c005e037003c0640178e,0x87c3121eb68749121c0046b035001e0640178f,0x87c31c1eb687491a1c0046b035001e06401798,0x87c3301eb68749301c0046b035001e06401799,0x8749341c0046b035001e0640179a,0x87e3321e360749361c0046b035001e0640179b,0x87e3321e360749361c0046b035001e0640179c,0x8789fe1c0046b035001e0640179d,0x87c3361eb687493c1c0046b035001e0640179e,0x87c33a1eb68749521c0046b035001e0640179f,0x8749561c0046b035001e064017a8,],
[
0x87e33c1e360749581c0046b035001e064017a9,0x87e33c1e360749581c0046b035001e064017aa,0x878b301c0046b035001e064017ab,0x87c33a1eb687495c1c0046b035001e064017ac,0x8749701c0046b035001e064017ad,0x87e33c1e360749721c0046b035001e064017ae,0x87e33c1e360749721c0046b035001e064017af,0x878b3a1c0046b035001e064017b8,0x8749741c0046b035001e064017b9,0x87e3381e360749761c0046b035001e064017ba,0x87e3381e360749761c0046b035001e064017bb,0x878b3e1c0046b035001e064017bc,0x8749761c0046b035001e064017bd,0x8749761c0046b035001e064017be,0x21c0046b035001e064017bf,0x87c3321eb68749741c0046b035001e064017c8,],
[
0x87ab3e1c0046b035001e064017c9,0x87ab3e1c0046b035001e064017ca,0x21b800f034009e066007ff,0x21b800f034009e066001888,0x21b800f034009e066001889,0x21b800f034009e06600188a,0x21b800f034009e06600188b,0x21b800f034009e06600188c,0x21b800f034009e06600188d,0x21b800f034009e06600188e,0x21b800f034009e06600188f,0x21b800f034009e066001898,0x21b800f034009e066001899,0x21b800f034009e06600189a,0x21b800f034009e06600189b,0x21b800f034009e06600189c,],
[
0x21b800f034009e06600189d,0x21b800f034009e06600189e,0x21b800f034009e06600189f,0x21b800f034009e0660018a8,0x21b800f034009e0660018a9,0x21b800f034009e0660018aa,0x21b800f034009e0660018ab,0x21b800f034009e0660018ac,0x21b800f034009e0660018ad,0x21b800f034009e0660018ae,0x21b800f034009e0660018af,0x21b800f034009e0660018b8,0x21b800f034009e0660018b9,0x21b800f034009e0660018ba,0x218487a137003c0e00119ab,0x218487a137003c0e00119ac,],
[
0x218487a137003c0e00119ad,0x218487a137003c0e00119ae,0x218487a137003c0e00119af,0x218487a137003c0e00119b8,0x218487a137003c0e00119b9,0x218487a137003c0e00119ba,0x218487a137003c0e00119bb,0x218487a137003c0e00119bc,0x218487a137003c0e00119bd,0x218487a137003c0e00119be,0x218487a137003c0e00119bf,0x218487a137003c0e00119c8,0x218487a137003c0e00119c9,0x218487a137003c0e00119ca,0x218487a137003c0e00119cb,0x218487a137003c0e00119cc,],
[
0x218487a137003c0e00119cd,0x218487a137003c0e00119ce,0x218487a137003c0e00119cf,0x218487a137003c0e00119d8,0x218487a137003c0e00119d9,0x218487a137003c0e00119da,0x218487a137003c0e00119db,0x218487a137003c0e00119dc,0x218487a137003c0e00119dd,0x218487a137003c0e00119de,0x218487a137003c0e00119df,0x218487a137003c0e00119e8,0x218487a137003c0e00119e9,0x218487a137003c0e00119ea,0x218487a137003c0e00119eb,0x218487a137003c0e00119ec,],
[
0x218487a137003c0e00119ed,0x218487a137003c0e00119ee,0x218487a137003c0e00119ef,0x218487a137003c0e00119f8,0x218487a137003c0e00119f9,0x218487a137003c0e00119fa,0x218487a137003c0e00119fb,0x218487a137003c0e00119fc,0x218487a137003c0e00119fd,0x218487a137003c0e00119fe,0x218487a137003c0e00119ff,0x218487a137003c0e0011a88,0x218487a137003c0e0011a89,0x218487a137003c0e0011a8a,0x218487a137003c0e0011a8b,0x218487a137003c0e0011a8c,],
[
0x218487a137003c0e0011a8d,0x218487a137003c0e0011a8e,0x218487a137003c0e0011a8f,0x218487a137003c0e0011a98,0x218487a137003c0e0011a99,0x218487a137003c0e0011a9a,0x15587a137000f40700119ab,0x15587a137000f40700119ac,0x15587a137000f40700119ad,0x15587a137000f40700119ae,0x15587a137000f40700119af,0x15587a137000f40700119b8,0x15587a137000f40700119b9,0x15587a137000f40700119ba,0x15587a137000f40700119bb,0x15587a137000f40700119bc,],
[
0x15587a137000f40700119bd,0x15587a137000f40700119be,0x15587a137000f40700119bf,0x15587a137000f40700119c8,0x15587a137000f40700119c9,0x15587a137000f40700119ca,0x15587a137000f40700119cb,0x15587a137000f40700119cc,0x15587a137000f40700119cd,0x15587a137000f40700119ce,0x15587a137000f40700119cf,0x15587a137000f40700119d8,0x15587a137000f40700119d9,0x15587a137000f40700119da,0x15587a137000f40700119db,0x15587a137000f40700119dc,],
[
0x15587a137000f40700119dd,0x15587a137000f40700119de,0x15587a137000f40700119df,0x15587a137000f40700119e8,0x15587a137000f40700119e9,0x15587a137000f40700119ea,0x15587a137000f40700119eb,0x15587a137000f40700119ec,0x15587a137000f40700119ed,0x15587a137000f40700119ee,0x15587a137000f40700119ef,0x15587a137000f40700119f8,0x15587a137000f40700119f9,0x15587a137000f40700119fa,0x15587a137000f40700119fb,0x15587a137000f40700119fc,],
[
0x15587a137000f40700119fd,0x15587a137000f40700119fe,0x15587a137000f40700119ff,0x15587a137000f4070011a88,0x15587a137000f4070011a89,0x15587a137000f4070011a8a,0x15587a137000f4070011a8b,0x15587a137000f4070011a8c,0x15587a137000f4070011a8d,0x15587a137000f4070011a8e,0x15587a137000f4070011a8f,0x15587a137000f4070011a98,0x15587a137000f4070011a99,0x15587a137000f4070011a9a,0x1240b6071003c070011a9b,0x1240b6071003c070011a9c,],
[
0x1240b6071003c070011a9d,0x1240b6071003c070011a9e,0x1240b6071003c070011a9f,0x1240b6071003c070011aa8,0x1240b6071003c070011aa9,0x1240b6071003c070011aaa,0x1240b6071003c070011aab,0x1240b6071003c070011aac,0x1240b6071003c070011aad,0x1240b6071003c070011aae,0x1240b6071003c070011aaf,0x1240b6071003c070011ab8,0x1240b6071003c070011ab9,0x1240b6071003c070011aba,0x1240b6071003c070011abb,0x1240b6071003c070011abc,],
[
0x1240b6071003c070011abd,0x1240b6071003c070011abe,0x1240b6071003c070011abf,0x1240b6071003c070011ac8,0x1240b6071003c070011ac9,0x1240b6071003c070011aca,0x1240b6071003c070011acb,0x1240b6071003c070011acc,0x1240b6071003c070011acd,0x1240b6071003c070011ace,0x1240b6071003c070011acf,0x1240b6071003c070011ad8,0x1240b6071003c070011ad9,0x1240b6071003c070011ada,0x1240b6071003c070011adb,0x1240b6071003c070011adc,],
[
0x1240b6071003c070011add,0x1240b6071003c070011ade,0x1240b6071003c070011adf,0x1240b6071003c070011ae8,0x1240b6071003c070011ae9,0x1240b6071003c070011aea,0x1240b6071003c070011aeb,0x1240b6071003c070011aec,0x1240b6071003c070011aed,0x1240b6071003c070011aee,0x1240b6071003c070011aef,0x1240b6071003c070011af8,0x1240b6071003c070011af9,0x1240b6071003c070011afa,0x1240b6071003c070011afb,0x1240b6071003c070011afc,],
[
0x1240b6071003c070011afd,0x1240b6071003c070011afe,0x1240b6071003c070011aff,0x1240b6071003c070011b88,0x1240b6071003c070011b89,0x1240b6071003c070011b8a,0x5360096c06c0119ab,0x5360096c06c0119ac,0x5360096c06c0119ad,0x5360096c06c0119ae,0x5360096c06c0119af,0x5360096c06c0119b8,0x5360096c06c0119b9,0x5360096c06c0119ba,0x5360096c06c0119bb,0x5360096c06c0119bc,],
[
0x5360096c06c0119bd,0x5360096c06c0119be,0x5360096c06c0119bf,0x5360096c06c0119c8,0x5360096c06c0119c9,0x5360096c06c0119ca,0x5360096c06c0119cb,0x5360096c06c0119cc,0x5360096c06c0119cd,0x5360096c06c0119ce,0x5360096c06c0119cf,0x14f8aad360096c06c0119d8,0x14f8aad360096c06c0119d9,0x14f8aad360096c06c0119da,0x14f8aad360096c06c0119db,0x14f8aad360096c06c0119dc,],
[
0x14f8aad360096c06c0119dd,0x14f8aad360096c06c0119de,0x14f8aad360096c06c0119df,0x14f8aad360096c06c0119e8,0x14f8aad360096c06c0119e9,0x14f8aad360096c06c0119ea,0x14f8aad360096c06c0119eb,0x14f8aad360096c06c0119ec,0x14f8aad360096c06c0119ed,0x14f8aad360096c06c0119ee,0x14f8aad360096c06c0119ef,0x14f8aad360096c06c0119f8,0x14f8aad360096c06c0119f9,0x14f8aad360096c06c0119fa,0x14f8aad360096c06c0119fb,0x14f8aad360096c06c0119fc,],
[
0x14f8aad360096c06c0119fd,0x14f8aad360096c06c0119fe,0x14f8aad360096c06c0119ff,0x14f8aad360096c06c011a88,0x14f8aad360096c06c011a89,0x14f8aad360096c06c011a8a,0x14f8aad360096c06c011a8b,0x14f8aad360096c06c011a8c,0x14f8aad360096c06c011a8d,0x14f8aad360096c06c011a8e,0x14f8aad360096c06c011a8f,0x14f8aad360096c06c011a98,0x14f8aad360096c06c011a99,0x14f8aad360096c06c011a9a,0x536009e40680119ab,0x14e877d36009e40680119ac,],
[
0x14e877d36009e40680119ad,0x14e877d36009e40680119ae,0x14e877d36009e40680119af,0x14e877d36009e40680119b8,0x536009e40680119b9,0x536009e40680119ba,0x536009e40680119bb,0x536009e40680119bc,0x536009e40680119bd,0x14ec7b136009e40680119be,0x14ec7b136009e40680119bf,0x14ec7b136009e40680119c8,0x14ec7b136009e40680119c9,0x14ec7b136009e40680119ca,0x14ec7b136009e40680119cb,0x14ec7b136009e40680119cc,],
[
0x14ec7b136009e40680119cd,0x14ec7b136009e40680119ce,0x14ec7b136009e40680119cf,0x536009e40680119d8,0x536009e40680119d9,0x536009e40680119da,0x536009e40680119db,0x536009e40680119dc,0x14ec7e536009e40680119dd,0x14ec7e536009e40680119de,0x14ec7e536009e40680119df,0x14ec7e536009e40680119e8,0x14ec7e536009e40680119e9,0x14ec7e536009e40680119ea,0x14ec7e536009e40680119eb,0x14ec7e536009e40680119ec,],
[
0x14ec7e536009e40680119ed,0x14ec7e536009e40680119ee,0x536009e40680119ef,0x536009e40680119f8,0x536009e40680119f9,0x536009e40680119fa,0x536009e40680119fb,0x536009e40680119fc,0x536009e40680119fd,0x536009e40680119fe,0x536009e40680119ff,0x536009e4068011a88,0x14e87e536009e4068011a89,0x14e87e536009e4068011a8a,0x14e87e536009e4068011a8b,0x14e87e536009e4068011a8c,],
[
0x14e87e536009e4068011a8d,0x14e87e536009e4068011a8e,0x14e87e536009e4068011a8f,0x14e87e536009e4068011a98,0x14e87e536009e4068011a99,0x14e87e536009e4068011a9a,0x14e5e93600a5c0640119ab,0x14e5f53600a5c0640119ac,0x14e5fd3600a5c0640119ad,0x53600a5c0640119ae,0x14e06213600a5c0640119af,0x14e06213600a5c0640119b8,0x14e46293600a5c0640119b9,0x14e46313600a5c0640119ba,0x53600a5c0640119bb,0x14e06353600a5c0640119bc,],
[
0x14e06353600a5c0640119bd,0x14e46393600a5c0640119be,0x53600a5c0640119bf,0x14e063d3600a5c0640119c8,0x14e063d3600a5c0640119c9,0x53600a5c0640119ca,0x14e063d3600a5c0640119cb,0x14e063d3600a5c0640119cc,0x53600a5c0640119cd,0x53600a5c0640119ce,0x14e46393600a5c0640119cf,0x14e463d3600a5c0640119d8,0x14e46653600a5c0640119d9,0x53600a5c0640119da,0x14e06693600a5c0640119db,0x14e06693600a5c0640119dc,],
[
0x14e466d3600a5c0640119dd,0x53600a5c0640119de,0x14e06713600a5c0640119df,0x14e06713600a5c0640119e8,0x53600a5c0640119e9,0x14e06713600a5c0640119ea,0x14e06713600a5c0640119eb,0x53600a5c0640119ec,0x53600a5c0640119ed,0x14e466d3600a5c0640119ee,0x14e466d3600a5c0640119ef,0x53600a5c0640119f8,0x14e06713600a5c0640119f9,0x14e06713600a5c0640119fa,0x53600a5c0640119fb,0x14e06713600a5c0640119fc,],
[
0x14e06713600a5c0640119fd,0x53600a5c0640119fe,0x53600a5c0640119ff,0x14e466d3600a5c064011a88,0x53600a5c064011a89,0x14e06693600a5c064011a8a,0x14e06693600a5c064011a8b,0x53600a5c064011a8c,0x53600a5c064011a8d,0x14e46653600a5c064011a8e,0x53600a5c064011a8f,0x53600a5c064011a98,0x14e463d3600a5c064011a99,0x53600a5c064011a9a,0x470008f406c011a9b,0x470008f406c011a9c,],
[
0x470008f406c011a9d,0x470008f406c011a9e,0x470008f406c011a9f,0x470008f406c011aa8,0x11e4b2870008f406c011aa9,0x11e4b2870008f406c011aaa,0x11e4b2870008f406c011aab,0x11e4b2870008f406c011aac,0x11e4b2870008f406c011aad,0x11e4b2870008f406c011aae,0x11e4b2870008f406c011aaf,0x11e4b2870008f406c011ab8,0x11e4b2870008f406c011ab9,0x11e4b2870008f406c011aba,0x11e4b2870008f406c011abb,0x11e4b2870008f406c011abc,],
[
0x11e4b2870008f406c011abd,0x11e4b2870008f406c011abe,0x11e4b2870008f406c011abf,0x470008f406c011ac8,0x470008f406c011ac9,0x470008f406c011aca,0x470008f406c011acb,0x470008f406c011acc,0x470008f406c011acd,0x470008f406c011ace,0x470008f406c011acf,0x470008f406c011ad8,0x470008f406c011ad9,0x470008f406c011ada,0x470008f406c011adb,0x470008f406c011adc,],
[
0x470008f406c011add,0x470008f406c011ade,0x11e0b3c70008f406c011adf,0x11e0b3c70008f406c011ae8,0x11e0b3c70008f406c011ae9,0x11e0b3c70008f406c011aea,0x11e0b3c70008f406c011aeb,0x11e0b3c70008f406c011aec,0x11e0b3c70008f406c011aed,0x11e0b3c70008f406c011aee,0x11e0b3c70008f406c011aef,0x11e0b3c70008f406c011af8,0x11e0b3c70008f406c011af9,0x11e0b3c70008f406c011afa,0x11e0b3c70008f406c011afb,0x11e0b3c70008f406c011afc,],
[
0x11e0b3c70008f406c011afd,0x11e0b3c70008f406c011afe,0x11e0b3c70008f406c011aff,0x11e0b3c70008f406c011b88,0x11e0b3c70008f406c011b89,0x11e0b3c70008f406c011b8a,0x11d47a0700096c068011a9b,0x4700096c068011a9c,0x11d07ac700096c068011a9d,0x11d07ac700096c068011a9e,0x11d07ac700096c068011a9f,0x11d07ac700096c068011aa8,0x4700096c068011aa9,0x11d07e0700096c068011aaa,0x11d07e0700096c068011aab,0x11d07e0700096c068011aac,],
[
0x11d07e0700096c068011aad,0x4700096c068011aae,0x4700096c068011aaf,0x4700096c068011ab8,0x4700096c068011ab9,0x11d47e8700096c068011aba,0x11d47e8700096c068011abb,0x11d47e8700096c068011abc,0x11d47e8700096c068011abd,0x11d47e8700096c068011abe,0x11d47e8700096c068011abf,0x4700096c068011ac8,0x11d07f4700096c068011ac9,0x11d07f4700096c068011aca,0x11d07f4700096c068011acb,0x11d07f4700096c068011acc,],
[
0x4700096c068011acd,0x4700096c068011ace,0x4700096c068011acf,0x4700096c068011ad8,0x11d47fc700096c068011ad9,0x11d47fc700096c068011ada,0x11d47fc700096c068011adb,0x11d47fc700096c068011adc,0x11d47fc700096c068011add,0x11d47fc700096c068011ade,0x4700096c068011adf,0x4700096c068011ae8,0x4700096c068011ae9,0x4700096c068011aea,0x11d47fc700096c068011aeb,0x11d47fc700096c068011aec,],
[
0x11d47fc700096c068011aed,0x11d47fc700096c068011aee,0x11d47fc700096c068011aef,0x11d47fc700096c068011af8,0x4700096c068011af9,0x4700096c068011afa,0x4700096c068011afb,0x4700096c068011afc,0x4700096c068011afd,0x4700096c068011afe,0x11d07f4700096c068011aff,0x11d07f4700096c068011b88,0x11d07f4700096c068011b89,0x11d07f4700096c068011b8a,0x11cdec70009e4064011a9b,0x11cdf870009e4064011a9c,],
[
0x11cc62070009e4064011a9d,0x11cc62470009e4064011a9e,0x470009e4064011a9f,0x11c862470009e4064011aa8,0x11cc62c70009e4064011aa9,0x11cc63470009e4064011aaa,0x11cc63870009e4064011aab,0x470009e4064011aac,0x11c863870009e4064011aad,0x11cc63c70009e4064011aae,0x11cc66070009e4064011aaf,0x470009e4064011ab8,0x11c866070009e4064011ab9,0x11cc66070009e4064011aba,0x470009e4064011abb,0x11c866070009e4064011abc,],
[
0x470009e4064011abd,0x11c863c70009e4064011abe,0x470009e4064011abf,0x11cc66070009e4064011ac8,0x11cc66870009e4064011ac9,0x11cc66c70009e4064011aca,0x470009e4064011acb,0x11c866c70009e4064011acc,0x11cc67070009e4064011acd,0x11cc67470009e4064011ace,0x470009e4064011acf,0x11c867470009e4064011ad8,0x11cc67470009e4064011ad9,0x470009e4064011ada,0x11c867470009e4064011adb,0x470009e4064011adc,],
[
0x11c867070009e4064011add,0x470009e4064011ade,0x11cc67070009e4064011adf,0x11cc67470009e4064011ae8,0x470009e4064011ae9,0x11c867470009e4064011aea,0x11cc67470009e4064011aeb,0x470009e4064011aec,0x11c867470009e4064011aed,0x470009e4064011aee,0x11c867070009e4064011aef,0x470009e4064011af8,0x11cc66c70009e4064011af9,0x470009e4064011afa,0x11c866c70009e4064011afb,0x470009e4064011afc,],
[
0x11c866870009e4064011afd,0x470009e4064011afe,0x470009e4064011aff,0x11c866070009e4064011b88,0x470009e4064011b89,0x470009e4064011b8a,0x4522144b603800bc06c011b8b,0x1148b743800bc06c011b8c,0x4524140b6c3800bc06c011b8d,0x1140b6c3800bc06c011b8e,0x4535140b6c3800bc06c011b8f,0x4535140b6c3800bc06c011b98,0x1148ba83800bc06c011b99,0x4524140ba03800bc06c011b9a,0x1140ba03800bc06c011b9b,0x4535140ba03800bc06c011b9c,],
[
0x4535140ba03800bc06c011b9d,0x1148bb83800bc06c011b9e,0x43800bc06c011b9f,0x114cbbc3800bc06c011ba8,0x114cbbc3800bc06c011ba9,0x1144ba83800bc06c011baa,0x4535144ba83800bc06c011bab,0x4535144ba83800bc06c011bac,0x1144ba83800bc06c011bad,0x1144ba83800bc06c011bae,0x4524144ba83800bc06c011baf,0x1148bbc3800bc06c011bb8,0x4524140bb43800bc06c011bb9,0x1140bb43800bc06c011bba,0x4535140bb43800bc06c011bbb,0x4535140bb43800bc06c011bbc,],
[
0x1148bec3800bc06c011bbd,0x43800bc06c011bbe,0x114cbf03800bc06c011bbf,0x114cbf03800bc06c011bc8,0x1144bbc3800bc06c011bc9,0x4535144bbc3800bc06c011bca,0x4535144bbc3800bc06c011bcb,0x1144bbc3800bc06c011bcc,0x1144bbc3800bc06c011bcd,0x4524144bbc3800bc06c011bce,0x1148bec3800bc06c011bcf,0x43800bc06c011bd8,0x114cbf03800bc06c011bd9,0x114cbf03800bc06c011bda,0x1144bbc3800bc06c011bdb,0x4535144bbc3800bc06c011bdc,],
[
0x4535144bbc3800bc06c011bdd,0x1144bbc3800bc06c011bde,0x1144bbc3800bc06c011bdf,0x4524144bbc3800bc06c011be8,0x43800bc06c011be9,0x114cbe83800bc06c011bea,0x114cbe83800bc06c011beb,0x43800bc06c011bec,0x43800bc06c011bed,0x1148be43800bc06c011bee,0x1140bb43800bc06c011bef,0x1140bb43800bc06c011bf8,0x4522140bb43800bc06c011bf9,0x1140bb43800bc06c011bfa,0x10f47a438008f4068011b8b,0x10f47b038008f4068011b8c,],
[
0x438008f4068011b8d,0x10f07b838008f4068011b8e,0x10f07b838008f4068011b8f,0x10f07b838008f4068011b98,0x10f47e438008f4068011b99,0x438008f4068011b9a,0x10f07ec38008f4068011b9b,0x10f07ec38008f4068011b9c,0x10f07ec38008f4068011b9d,0x438008f4068011b9e,0x10f07f438008f4068011b9f,0x10f07f438008f4068011ba8,0x10f07f438008f4068011ba9,0x438008f4068011baa,0x438008f4068011bab,0x438008f4068011bac,],
[
0x10f47f438008f4068011bad,0x10f47f438008f4068011bae,0x10f47f438008f4068011baf,0x10f47f838008f4068011bb8,0x438008f4068011bb9,0x10f0a2038008f4068011bba,0x10f0a2038008f4068011bbb,0x10f0a2038008f4068011bbc,0x438008f4068011bbd,0x10f0a2838008f4068011bbe,0x10f0a2838008f4068011bbf,0x10f0a2838008f4068011bc8,0x438008f4068011bc9,0x438008f4068011bca,0x438008f4068011bcb,0x10f4a2838008f4068011bcc,],
[
0x10f4a2838008f4068011bcd,0x10f4a2838008f4068011bce,0x438008f4068011bcf,0x10f0a2838008f4068011bd8,0x10f0a2838008f4068011bd9,0x10f0a2838008f4068011bda,0x438008f4068011bdb,0x438008f4068011bdc,0x438008f4068011bdd,0x10f4a2838008f4068011bde,0x10f4a2838008f4068011bdf,0x10f4a2838008f4068011be8,0x438008f4068011be9,0x438008f4068011bea,0x438008f4068011beb,0x10f4a2038008f4068011bec,],
[
0x10f4a2038008f4068011bed,0x10f4a2038008f4068011bee,0x438008f4068011bef,0x438008f4068011bf8,0x438008f4068011bf9,0x10f07f838008f4068011bfa,0x10edf0380096c064011b8b,0x10edfc380096c064011b8c,0x10ec624380096c064011b8d,0x10ec628380096c064011b8e,0x10ec628380096c064011b8f,0x4380096c064011b98,0x10ec630380096c064011b99,0x10ec638380096c064011b9a,0x10ec63c380096c064011b9b,0x10ec63c380096c064011b9c,],
[
0x4380096c064011b9d,0x10ec660380096c064011b9e,0x10ec664380096c064011b9f,0x10ec664380096c064011ba8,0x4380096c064011ba9,0x10ec664380096c064011baa,0x10ec664380096c064011bab,0x4380096c064011bac,0x10ec660380096c064011bad,0x4380096c064011bae,0x4380096c064011baf,0x10ec664380096c064011bb8,0x10ec66c380096c064011bb9,0x10ec670380096c064011bba,0x10ec670380096c064011bbb,0x4380096c064011bbc,],
[
0x10ec674380096c064011bbd,0x10ec678380096c064011bbe,0x10ec678380096c064011bbf,0x4380096c064011bc8,0x10ec678380096c064011bc9,0x10ec678380096c064011bca,0x4380096c064011bcb,0x10ec674380096c064011bcc,0x4380096c064011bcd,0x4380096c064011bce,0x10ec674380096c064011bcf,0x10ec678380096c064011bd8,0x10ec678380096c064011bd9,0x4380096c064011bda,0x10ec678380096c064011bdb,0x10ec678380096c064011bdc,],
[
0x4380096c064011bdd,0x10ec674380096c064011bde,0x4380096c064011bdf,0x4380096c064011be8,0x10ec670380096c064011be9,0x10ec670380096c064011bea,0x4380096c064011beb,0x10ec66c380096c064011bec,0x4380096c064011bed,0x4380096c064011bee,0x10ec664380096c064011bef,0x4380096c064011bf8,0x4380096c064011bf9,0x4380096c064011bfa,0x43600bc06a001bfb,0x43600bc06a001bfc,],
[
0x43600bc06a001bfd,0x43600bc06a001bfe,0x43600bc06a001bff,0x43600bc06a001c88,0x43600bc06a001c89,0x43600bc06a001c8a,0x43600bc06a001c8b,0x43600bc06a001c8c,0x43600bc06a001c8d,0x43600bc06a001c8e,0x43600bc06a001c8f,0x43600bc06a001c98,0x43600bc06a001c99,0x43600bc06a001c9a,0x43600bc06a001c9b,0x43600bc06a001c9c,],
[
0x43600bc06a001c9d,0x43600bc06a001c9e,0x43600bc06a001c9f,0x43600bc06a001ca8,0x43600bc06a001ca9,0x43600bc06a001caa,0x43600bc06a001cab,0x43600bc06a001cac,0x43600bc06a001cad,0x43600bc06a001cae,0x43600bc06a001caf,0x43600bc06a001cb8,0x43600bc06a001cb9,0x43600bc06a001cba,0x43600bc06a001cbb,0x43600bc06a001cbc,],
[
0x43600bc06a001cbd,0x43600bc06a001cbe,0x43600bc06a001cbf,0x43600bc06a001cc8,0x43600bc06a001cc9,0x43600bc06a001cca,0x43600bc06a001ccb,0x43600bc06a001ccc,0x43600bc06a001ccd,0x43600bc06a001cce,0x43600bc06a001ccf,0x43600bc06a001cd8,0x43600bc06a001cd9,0x43600bc06a001cda,0x43600bc06a001cdb,0x43600bc06a001cdc,],
[
0x43600bc06a001cdd,0x43600bc06a001cde,0x43600bc06a001cdf,0x43600bc06a001ce8,0x43600bc06a001ce9,0x43600bc06a001cea,0x436008f4066001bfb,0x436008f4066001bfc,0x436008f4066001bfd,0x436008f4066001bfe,0x436008f4066001bff,0x436008f4066001c88,0x436008f4066001c89,0x436008f4066001c8a,0x436008f4066001c8b,0x436008f4066001c8c,],
[
0x436008f4066001c8d,0x436008f4066001c8e,0x436008f4066001c8f,0x436008f4066001c98,0x436008f4066001c99,0x436008f4066001c9a,0x436008f4066001c9b,0x436008f4066001c9c,0x436008f4066001c9d,0x436008f4066001c9e,0x436008f4066001c9f,0x436008f4066001ca8,0x436008f4066001ca9,0x436008f4066001caa,0x436008f4066001cab,0x436008f4066001cac,],
[
0x436008f4066001cad,0x436008f4066001cae,0x436008f4066001caf,0x436008f4066001cb8,0x436008f4066001cb9,0x436008f4066001cba,0x436008f4066001cbb,0x436008f4066001cbc,0x436008f4066001cbd,0x436008f4066001cbe,0x436008f4066001cbf,0x436008f4066001cc8,0x436008f4066001cc9,0x436008f4066001cca,0x436008f4066001ccb,0x436008f4066001ccc,],
[
0x436008f4066001ccd,0x436008f4066001cce,0x436008f4066001ccf,0x436008f4066001cd8,0x436008f4066001cd9,0x436008f4066001cda,0x436008f4066001cdb,0x436008f4066001cdc,0x436008f4066001cdd,0x436008f4066001cde,0x436008f4066001cdf,0x436008f4066001ce8,0x436008f4066001ce9,0x436008f4066001cea,0x43400bc066001ceb,0x43400bc066001cec,],
[
0x43400bc066001ced,0x43400bc066001cee,0x43400bc066001cef,0x43400bc066001cf8,0x43400bc066001cf9,0x43400bc066001cfa,0x43400bc066001cfb,0x43400bc066001cfc,0x43400bc066001cfd,0x43400bc066001cfe,0x43400bc066001cff,0x43400bc066001d88,0x43400bc066001d89,0x43400bc066001d8a,0x43400bc066001d8b,0x43400bc066001d8c,],
[
0x43400bc066001d8d,0x43400bc066001d8e,0x43400bc066001d8f,0x43400bc066001d98,0x43400bc066001d99,0x43400bc066001d9a,0x43400bc066001d9b,0x43400bc066001d9c,0x43400bc066001d9d,0x43400bc066001d9e,0x43400bc066001d9f,0x43400bc066001da8,0x43400bc066001da9,0x43400bc066001daa,0x43400bc066001dab,0x43400bc066001dac,],
[
0x43400bc066001dad,0x43400bc066001dae,0x43400bc066001daf,0x43400bc066001db8,0x43400bc066001db9,0x43400bc066001dba,0x43400bc066001dbb,0x43400bc066001dbc,0x43400bc066001dbd,0x43400bc066001dbe,0x43400bc066001dbf,0x43400bc066001dc8,0x43400bc066001dc9,0x43400bc066001dca,0x43400bc066001dcb,0x43400bc066001dcc,],
[
0x43400bc066001dcd,0x43400bc066001dce,0x43400bc066001dcf,0x43400bc066001dd8,0x43400bc066001dd9,0x43400bc066001dda,0xa6c011ecb,0xa6c011ecc,0xa6c011ecd,0xa6c011ece,0xa6c011ecf,0xa6c011ed8,0xa6c011ed9,0xa6c011eda,0xa6c011edb,0xa6c011edc,],
[
0xa6c011edd,0xa6c011ede,0xa6c011edf,0xa6c011ee8,0xa6c011ee9,0xa6c011eea,0xa6c011eeb,0xa6c011eec,0xa6c011eed,0xa6c011eee,0xa6c011eef,0xa6c011ef8,0xa6c011ef9,0xa6c011efa,0xa6c011efb,0xa6c011efc,],
[
0xa6c011efd,0xa6c011efe,0xa6c011eff,0xa6c011f88,0xa6c011f89,0xa6c011f8a,0xa6c011f8b,0xa6c011f8c,0xa6c011f8d,0xa6c011f8e,0xa6c011f8f,0xa6c011f98,0xa6c011f99,0xa6c011f9a,0xa6c011f9b,0xa6c011f9c,],
[
0xa6c011f9d,0xa6c011f9e,0xa6c011f9f,0xa6c011fa8,0xa6c011fa9,0xa6c011faa,0xa6c011fab,0xa6c011fac,0xa6c011fad,0xa6c011fae,0xa6c011faf,0xa6c011fb8,0xa6c011fb9,0xa6c011fba,0xa6c011fbb,0xa6c011fbc,],
[
0xa6c011fbd,0xa6c011fbe,0xa6c011fbf,0xa6c011fc8,0xa6c011fc9,0xa6c011fca,0xa6c011fcb,0xa6c011fcc,0xa6c011fcd,0xa6c011fce,0xa6c011fcf,0xa6c011fd8,0x8e0011ecb,0x8e0011ecc,0x8e0011ecd,0x8e0011ece,],
[
0x8e0011ecf,0x8e0011ed8,0x8e0011ed9,0x8e0011eda,0x8e0011edb,0x8e0011edc,0x8e0011edd,0x8e0011ede,0x8e0011edf,0x8e0011ee8,0x8e0011ee9,0x8e0011eea,0x8e0011eeb,0x8e0011eec,0x8e0011eed,0x8e0011eee,],
[
0x8e0011eef,0x8e0011ef8,0x8e0011ef9,0x8e0011efa,0x8e0011efb,0x8e0011efc,0x8e0011efd,0x8e0011efe,0x8e0011eff,0x8e0011f88,0x8e0011f89,0x8e0011f8a,0x8e0011f8b,0x8e0011f8c,0x8e0011f8d,0x8e0011f8e,],
[
0x8e0011f8f,0x8e0011f98,0x8e0011f99,0x8e0011f9a,0x8e0011f9b,0x8e0011f9c,0x8e0011f9d,0x8e0011f9e,0x8e0011f9f,0x8e0011fa8,0x8e0011fa9,0x8e0011faa,0x8e0011fab,0x8e0011fac,0x8e0011fad,0x8e0011fae,],
[
0x8e0011faf,0x8e0011fb8,0x8e0011fb9,0x8e0011fba,0x8e0011fbb,0x8e0011fbc,0x8e0011fbd,0x8e0011fbe,0x8e0011fbf,0x8e0011fc8,0x8e0011fc9,0x8e0011fca,0x8e0011fcb,0x8e0011fcc,0x8e0011fcd,0x8e0011fce,],
[
0x8e0011fcf,0x8e0011fd8,0x870011ecb,0x870011ecc,0x870011ecd,0x870011ece,0x870011ecf,0x870011ed8,0x870011ed9,0x870011eda,0x870011edb,0x870011edc,0x870011edd,0x870011ede,0x870011edf,0x870011ee8,],
[
0x870011ee9,0x870011eea,0x870011eeb,0x870011eec,0x870011eed,0x870011eee,0x870011eef,0x870011ef8,0x870011ef9,0x870011efa,0x870011efb,0x870011efc,0x870011efd,0x870011efe,0x870011eff,0x870011f88,],
[
0x870011f89,0x870011f8a,0x870011f8b,0x870011f8c,0x870011f8d,0x870011f8e,0x870011f8f,0x870011f98,0x870011f99,0x870011f9a,0x870011f9b,0x870011f9c,0x870011f9d,0x870011f9e,0x870011f9f,0x870011fa8,],
[
0x870011fa9,0x870011faa,0x870011fab,0x870011fac,0x870011fad,0x870011fae,0x870011faf,0x870011fb8,0x870011fb9,0x870011fba,0x870011fbb,0x870011fbc,0x870011fbd,0x870011fbe,0x870011fbf,0x870011fc8,],
[
0x870011fc9,0x870011fca,0x870011fcb,0x870011fcc,0x870011fcd,0x870011fce,0x870011fcf,0x870011fd8,0x86e001ecb,0x86e001ecc,0x86e001ecd,0x86e001ece,0x86e001ecf,0x86e001ed8,0x86e001ed9,0x86e001eda,],
[
0x86e001edb,0x86e001edc,0x86e001edd,0x86e001ede,0x86e001edf,0x86e001ee8,0x86e001ee9,0x86e001eea,0x86e001eeb,0x86e001eec,0x86e001eed,0x86e001eee,0x86e001eef,0x86e001ef8,0x86e001ef9,0x86e001efa,],
[
0x86e001efb,0x86e001efc,0x86e001efd,0x86e001efe,0x86e001eff,0x86e001f88,0x86e001f89,0x86e001f8a,0x86e001f8b,0x86e001f8c,0x86e001f8d,0x86e001f8e,0x86e001f8f,0x86e001f98,0x86e001f99,0x86e001f9a,],
[
0x86e001f9b,0x86e001f9c,0x86e001f9d,0x86e001f9e,0x86e001f9f,0x86e001fa8,0x86e001fa9,0x86e001faa,0x86e001fab,0x86e001fac,0x86e001fad,0x86e001fae,0x86e001faf,0x86e001fb8,0x86e001fb9,0x86e001fba,],
[
0x86e001fbb,0x86e001fbc,0x86e001fbd,0x86e001fbe,0x86e001fbf,0x86e001fc8,0x86e001fc9,0x86e001fca,0x86e001fcb,0x86e001fcc,0x86e001fcd,0x86e001fce,0x86e001fcf,0x86e001fd8,0x86a001ecb,0x86a001ecc,],
[
0x86a001ecd,0x86a001ece,0x86a001ecf,0x86a001ed8,0x86a001ed9,0x86a001eda,0x86a001edb,0x86a001edc,0x86a001edd,0x86a001ede,0x86a001edf,0x86a001ee8,0x86a001ee9,0x86a001eea,0x86a001eeb,0x86a001eec,],
[
0x86a001eed,0x86a001eee,0x86a001eef,0x86a001ef8,0x86a001ef9,0x86a001efa,0x86a001efb,0x86a001efc,0x86a001efd,0x86a001efe,0x86a001eff,0x86a001f88,0x86a001f89,0x86a001f8a,0x86a001f8b,0x86a001f8c,],
[
0x86a001f8d,0x86a001f8e,0x86a001f8f,0x86a001f98,0x86a001f99,0x86a001f9a,0x86a001f9b,0x86a001f9c,0x86a001f9d,0x86a001f9e,0x86a001f9f,0x86a001fa8,0x86a001fa9,0x86a001faa,0x86a001fab,0x86a001fac,],
[
0x86a001fad,0x86a001fae,0x86a001faf,0x86a001fb8,0x86a001fb9,0x86a001fba,0x86a001fbb,0x86a001fbc,0x86a001fbd,0x86a001fbe,0x86a001fbf,0x86a001fc8,0x86a001fc9,0x86a001fca,0x86a001fcb,0x86a001fcc,],
[
0x86a001fcd,0x86a001fce,0x86a001fcf,0x86a001fd8,0x866001ecb,0x866001ecc,0x866001ecd,0x866001ece,0x866001ecf,0x866001ed8,0x866001ed9,0x866001eda,0x866001edb,0x866001edc,0x866001edd,0x866001ede,],
[
0x866001edf,0x866001ee8,0x866001ee9,0x866001eea,0x866001eeb,0x866001eec,0x866001eed,0x866001eee,0x866001eef,0x866001ef8,0x866001ef9,0x866001efa,0x866001efb,0x866001efc,0x866001efd,0x866001efe,],
[
0x866001eff,0x866001f88,0x866001f89,0x866001f8a,0x866001f8b,0x866001f8c,0x866001f8d,0x866001f8e,0x866001f8f,0x866001f98,0x866001f99,0x866001f9a,0x866001f9b,0x866001f9c,0x866001f9d,0x866001f9e,],
[
0x866001f9f,0x866001fa8,0x866001fa9,0x866001faa,0x866001fab,0x866001fac,0x866001fad,0x866001fae,0x866001faf,0x866001fb8,0x866001fb9,0x866001fba,0x866001fbb,0x866001fbc,0x866001fbd,0x866001fbe,],
[
0x866001fbf,0x866001fc8,0x866001fc9,0x866001fca,0x866001fcb,0x866001fcc,0x866001fcd,0x866001fce,0x866001fcf,0x866001fd8,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,],
[
1,1,]
]

private def n32Coefficients : List (List ℕ) := [
[17,0x90002400000004200011,0x20400000020401008011,0x24000900042011,1041,273,4195601,81,66641,16721,0x10000414551,0x1008010001404551]
]

private def n32PairRows : List (List ℕ) := [
[0,0,0x58001401,0,0x1601048200407030040a03,0x1403040240607030000803,0x580c0e01,0x1400030240005040000803,0x50040a01,0x50000801,0,0]
]

private def n33Coefficients : List (List ℕ) := [
[17,0x220000200000000000000000000012,0x4006400000000000011,0x1000800090000000011,0x40100000000040000000000000012,0x100810080000000011,0x40000060400000011,0x44000040000000000012,0x1001900000011,0x90002400000004200011,0x20400000020401008011,0x24000900042011,1041,0x2400000004200411,0x20401008411,0x2400020405208411],
[0x1080024000900042411,0x34008900042411,0x1082424000904242411,0x2434008904242411,0x1080024020d0104a411,0x34028d0104a411,0x1082424020d0524a411,0x2434028d0524a411,273,0x90000000000004200111,0x20401008020401008111,0xb0401008020405208111,0x900042111,0x90000000000904242111,0x20401008020d0104a111,0xb0401008020d0524a111],
[4195601,67110161,0x4006400000004000511,0x1008020401408511,0x1000000a0401408511,0x1008020405008511,0x4007408020405008511,0x40100010008041002002400202412,0x1000000a0405008511,0x41064000a0405008511,0x1080000000900442511,0x10008900442511,0x408000044000048400082042412,0x54000248400082042412,0x1080000000904042511,0x5086400000904042511],
[0x10008904042511,0x4006410008904042511,0x408000044000048402002042412,0x24080c2044000048402002042412,0x54000248402002042412,0x20000c2054000248402002042412,0x1081008020d0144a511,0x1000028d0144a511,0x10000000a0d0144a511,0x4010001000004120a400482242412,0x1004400124a400482242412,0x40000004400904a400482242412,0x1000005400924a400482242412,0x1081008020d0504a511,0x5087408020d0504a511,0x1000028d0504a511],
[0x4007400028d0504a511,0x10000000a0d0504a511,0x50064000a0d0504a511,0x4010001000004120a402402242412,0x421000d200004120a402402242412,0x1004400124a402402242412,0x20000d204400124a402402242412,0x40000004400904a402402242412,0x24000c204400904a402402242412,0x1000005400924a402402242412,0x20100c205400924a402402242412,81,0x90002400108004200051,0x20400000000001008051,0xb0402400108005208051,0x24000000042051],
[0x90002424108004242051,0x2040002400000104a051,0xb040242410800524a051,66641,0x2400108004210451,0x1002c00000004210451,16778321,0x40000060401000451,0x2400108005200451,0x1002c00000005200451,0x40100042000050200002440002092,0x42400168405200451,0x1042c00060405200451,0x1080024000000052451,0x34008000052451,0x1080025001900052451],
[0x35009900052451,0x1082424108004252451,0x80804a042000000002042442092,0x2434118004252451,0x1002c34008004252451,0x1082425109904252451,0x80804a042400018402042442092,0x1002c35009904252451,0x1080024000001042451,0x34008001042451,0x1000834080001042451,0x40100000052040200000402042092,0x10c0024060401042451,0x1080025001901042451,0x35009901042451,0x10c0025061d01042451],
[0x40035069d01042451,0x1082424108005242451,0x80804a042000000002442042092,0x40508042042050200002442042092,0x2434118005242451,0x1002c34008005242451,0x80005a052008000002442042092,0x40100042052050600002442042092,0x4050004a052040200002442042092,0x10c2424168405242451,0x80a04a042003002002442042092,0x1082425109905242451,0x80804a042400018402442042092,0x1002c35009905242451,0x10c2425169d05242451,0x80a04a04240301a402442042092],
[0x1042c35069d05242451,16721,0x90000000108004204151,0x91000800000004204151,0x2040100800000100c151,0x2044100806040100c151,0xb040100810800520c151,0xb140000800000520c151,0xb050000000800520c151,0xb044100816840520c151,0xb144000806040520c151,262481,0x1001900040151,0x90000000108004240151,0x91000800000004240151,0x210000000044010240002042000492],
[0x90000001109904240151,0x91000801001904240151,0x20401008000001048151,0x20441008060401048151,0x4008001004c000040000402200492,0x20401009001901048151,0x20441009061d01048151,0xb0401008108005248151,0xb1400008000005248151,0xb0500000008005248151,0xb0441008168405248151,0xb1440008060405248151,0x25008001004c010240002442200492,0x25048000004c000040002442200492,0x250090000044000240002442200492,0xb0401009109905248151],
[0xb1400009001905248151,0xb0441009169d05248151,0xb1440009061d05248151,0x10000414551,0x100004014551,0x4006400100004014551,0x1000800010004014551,0x5006c00010004014551,0x20200004040482492,0x1008010001404551,0x100000090001404551,0x41008070401404551,0x1400000f0401404551,0x1008100005004551,0x4007408100005004551,0x1000008010005004551],
[0x5006408010005004551,0x40100010008050000002400082492,0x40500000008040400002400082492,0x100000000005004551,0x4106400000005004551,0x1100800090005004551,0x5106c00090005004551,0x40110000000040000002400082492,0x421100c2000040000002400082492,0x41008160405004551,0x1040008070405004551,0x5046408070405004551,0x40102010008053002002400082492,0x40502000008043402002400082492,0x140000060405004551,0x11408000f0405004551],
[0x5146c000f0405004551,0x10008020200004440082492,0x400000008010000004440082492,0x24000c2008010000004440082492,0x10000000010200004440082492,0x12000000013202004440082492,0x20018000400000880282492,0x2020018003402000880282492,0x1201000800b402000880282492,0x20018010000002800282492,0x400010018000400002800282492,0x24000d2018000400002800282492,0x2020018013002002800282492,0x402010018003402002800282492,0x24020d2018003402002800282492,0x12010008003002002800282492],
[0x41200000800b402002800282492,0x24120c200800b402002800282492,0x20018020200004840282492,0x400010018010000004840282492,0x24000d2018010000004840282492,0x10010008010200004840282492,0x12010008013202004840282492,0x412000008003002004840282492,0x24120c2008003002004840282492,0x1080000010000450551,0x10000000450551,0x408000044000440000082402492,0x54000040000082402492,0x1080001011900450551,0x11001900450551,0x408000044400458400082402492],
[0x54400058400082402492,0x1080000100004050551,0x5086400100004050551,0x808008000000400002002402492,0x28080ca000000400002002402492,0x10108004050551,0x1000810000004050551,0x5006c10000004050551,0x408000044010040002002402492,0x24080c2044010040002002402492,0x808008044000440002002402492,0x28080ca044000440002002402492,0x54010240002002402492,0x20000c2054010240002002402492,0x400008054000040002002402492,0x24000ca054000040002002402492],
[0x1080001101904050551,0x808008000400418402002402492,0x28080ca000400418402002402492,0x11109904050551,0x1000811001904050551,0x5006c11001904050551,0x408000044410058402002402492,0x808008044400458402002402492,0x28080ca044400458402002402492,0x400008054400058402002402492,0x24000ca054400058402002402492,0x408000000020200004042402492,0x808008000010000004042402492,0x28080ca000010000004042402492,0x408000044020240004042402492,0x408000044420258404042402492],
[0x1081008010001440551,0x1000000001440551,0x1000000090001440551,0x40100010000040000000482002492,0x10c1008070401440551,0x41000060401440551,0x10400000f0401440551,0x40102010000043002000482002492,0x40801004c000440000482002492,0x10044000040000482002492,0x400000044008440000482002492,0x40100010044040040000482002492,0x10000054008040000482002492,0x410008054018440000482002492,0x40110000054048040000482002492,0x40200004400b442000482002492],
[0x1081009011901440551,0x1001001901440551,0x1000001091901440551,0x40100010000440018400482002492,0x10c1009071d01440551,0x10400010f1d01440551,0x4010201000044301a400482002492,0x40801004c400458400482002492,0x10044400058400482002492,0x10000054408058400482002492,0x201004440305a400482002492,0x40200004440b45a400482002492,0x1200005440b05a400482002492,0x1081008100005040551,0x808000008000400002402002492,0x28080c2008000400002402002492],
[0x40508010008050000002402002492,0x40908000008040400002402002492,0x1000000000005040551,0x5006400000005040551,0x40500000000040000002402002492,0x10c1008160405040551,0x1040000060405040551,0x5046400060405040551,0x40502000000043002002402002492,0x425020c2000043002002402002492,0x40801004c010040002402002492,0x1081009101905040551,0x808000008400418402402002492,0x28080c2008400418402402002492,0x40801004c410058402402002492,0x80800004c400458402402002492],
[0x28080c204c400458402402002492,0x10044410258402402002492,0x400000044400058402402002492,0x24000c2044400058402402002492,0x408010008020200004442002492,0x808000008010000004442002492,0x28080c2008010000004442002492,0x40801004c020240004442002492,0x408010008420218404442002492,0x808000008410018404442002492,0x28080c2008410018404442002492,0x400000044410258404442002492,0x24000c2044410258404442002492,0x408020018000400000882202492,0x20008000000000882202492,0x40a020018003402000882202492],
[0x2020008003002000882202492,0x40201000800b402000882202492,0x1201000000b002000882202492,0x408020018400418400882202492,0x40a02001840341a400882202492,0x40201000840b41a400882202492,0x40802005c400458400882202492,0x2004c400058400882202492,0x202004c40305a400882202492,0x40201004c40b45a400882202492,0x1201004440b05a400882202492,0x408020018010000002802202492,0x808010018000400002802202492,0x28080d2018000400002802202492,0x400010008000000002802202492,0x24000d2008000000002802202492],
[0x402010008003002002802202492,0x24020d2008003002002802202492,0x80200000800b402002802202492,0x28020c200800b402002802202492,0x41200000000b002002802202492,0x24120c200000b002002802202492,0x408020018410018402802202492,0x40201000840301a402802202492,0x2004c410258402802202492,0x1201004440325a402802202492,0x818000000000400000084442492,0x408000010000000000084442492,0x818000000400418400084442492,0x408000010400018400084442492,0x808008010408418400084442492,0x20400218400084442492],
[0x400008020408018400084442492,0x408000054400058400084442492,0x818000000010000002004442492,0xc18008000000400002004442492,0x2c180ca000000400002004442492,0x408000010010200002004442492,0x808008010000000002004442492,0x28080ca010000000002004442492,0x818000000410018402004442492,0xc18008000400418402004442492,0x2c180ca000400418402004442492,0x408000010410218402004442492,0x808008010400018402004442492,0x28080ca010400018402004442492,0xc08018010408418402004442492,0x2c080da010408418402004442492],
[0x400008020400218402004442492,0x24000ca020400218402004442492,0x800018020408018402004442492,0x28000da020408018402004442492,0x808008054400058402004442492,0x28080ca054400058402004442492,0x818010008000400000484042492,0x408010000000000000484042492,0x808000000008400000484042492,0x40508010000040000000484042492,0x400000010008000000484042492,0x40a010000003002000484042492,0x4050a010000043002000484042492,0x818010008400418400484042492,0x408010000400018400484042492,0x808000000408418400484042492],
[0x40508010000440018400484042492,0x10010400218400484042492,0x400000010408018400484042492,0x40a01000040301a400484042492,0x80a00000040b41a400484042492,0x201001040321a400484042492,0x40200001040b01a400484042492,0x4010201001044321a400484042492,0x4050200001044b01a400484042492,0x408010044400058400484042492,0x818010008010000002404042492,0xc18000008000400002404042492,0x2c180c2008000400002404042492,0x808000000000000002404042492,0x28080c2000000000002404042492,0x818010008410018402404042492],
[0xc18000008400418402404042492,0x2c180c2008400418402404042492,0x808000000400018402404042492,0x28080c2000400018402404042492,0x818020018000400000884242492,0x408020008000000000884242492,0x40a020008003002000884242492,0x80a01000800b402000884242492,0x40201000000b002000884242492,0x818020018400418400884242492,0x408020008400018400884242492,0x40a02000840301a400884242492,0x80a01000840b41a400884242492,0x40201000040b01a400884242492]
]

private def n33PairRows : List (List ℕ) := [
[0,0,0x1930064b2200c8638018dc60031775005d2e600b95c40170b7802dd6d005b2d400b4d9c0166b2002c75500552a600a95440150a78029d4d0053278009dce801399b0026b33004ca600097cb4012c9480251270049a46009147c011e7e801f8fa003e5f0007bbd400f479001e2ef003b9da00763ac00ea74801d0e700399c80071b8800e16c001aed40034da2006833800cd6580194c30030980005faec00ba5c0016eb6002d5680059ac000af570015aa7002994a00521280049240008e46001148800219080041200007e3e000f46a001a0cc003218800602f000b85200140980025110004244,0x33800cde5c0196c80031f8b0062b1000c3e180185c2003078200606fe00bf5e00177b9802e372005c2de00b6db8016cb6002d769005a2cc00b2d8c0162b0002bf5e00576a600a8d480150a60029749005228200a04e401389a8026932004c65e00974b0012b90802411e0047636008d448011186802190a004260c0082c0801017e001f6f7003d9e80079bc400f077801daee003b1d60074ba800e873001cae400389c60070b5c00d669801a4d00033d9a006632800c96100182bf002f97a005e2e800b95b00168b5002cd640058ac000ae578015aa7002954c005228800a1500013e9d0027136004d260009748801208e00235140044a1c008641801047f001f8f8003d9e800793c000ee76001d4ea003a1c8007135000d26600194c8003198800612e000b65900160aa002a1200046238008a420010082001f8ec003a1c0006e5f,0xc40030d87006170003bfe00017ebe002f77901de2f200bbca40127940024d240148e480091484051f908023d20004762c038ac4c071289802230e01c361c008642c070a85802130701c1a0e0082c0c07028180202bd012ed7a005d2f000b95c00d6cb701ad570005a2dc00b35900960b2002bd6202572c400ad3c00cec78001d4ee003a1cc067239800e26b019a8d6003496806592d000b044019088603209100040218007e39018e072001b89c0426138004a35,0xce80f399d0066f3403cce600797cc0032d9501e532603c8e480790c90031f8e01e331a03c5e34018ac300f09860060f0404c0608077fc1002fd7f005f6f404bcde80778bd002ef78005dae603b7dc8076eb9802db72005b2e000b5dbc016ab7002d36c005a2ce03b25980763b3002c56001d7ac000aed78015cad80eb55501d4ea803a95540151aa002a14f01d369c03a6538014ba500e934a005228e03a35140144a100e83420050282009fcf8073d9980e613201cbe64009749801259200e43240048246038fc88071e910023b1c01c6e38008d46401188c00e2f1500452240088438010b86802150c0042614008441801048100200fa01be1f2037bbe400f67a80de4f401bc5e800783bc06eb7700dd4ef003a5dc007439c06e47300dc6e700389cc0070b8006df6f00dbadc01b6db4036cb5406d36a801a4d100339a00066b3c00cc640018ec401b09880060afc08bd5f01178c0002ed7e005d2f800b95b80d64b7002c56c00582d400af5a0015cb3002b5580055aa800a94f00d3a9e0027132034c26400974400d0e880021900033fa00007e3e80cf87d001ecf000399d800723a800e270019bcdc03369a800683380ccc6700194c8033119000613000cbe5e019749403241240647250008c490011484001f104003d1e00c763c000e870001b0d406331a00c6431018bc6003170b4062c1580c54280209c5200130a00025120004617018582a030a04c06120880c209d,0x19b0066b2c00cae180182c28030383026030800bfe0c017ebd816f57c005e6f603bc5ec0177a88029f500053a9000a3d100143a00027d3f004f650009249c01239300245250047638008cc6801188b00227150044a28008843c0b0d8780215070040e0c008141401018200200d6003559c0065b3400ca6600192c7003198a00622f808b7600016cbf002d57c0059af400b25e00162bb002c1740057ae400ad5600154ab002a5440050284009f4d015329b0026134004ba58009549801248902a21140043a240086428010880001f4fe003e1f8007b3d014ec79029d4f204399e800723c800e270001b8de00369b00a6a36000d05b02168b8002c96c00582b800ac4c,0x31205c16240980c480eff89005faea05b9dd00b72ba80edf7401dbaea00b6dd0016cb0816c16101d7ac200aed240145a301a89460050e6e039acdc0134980025b2f004b25c0095ca80d25950023b1a0245a36008ac5c0d148c012271801c4a300088c5c01108581a0f0f0041a10068242c0103850020509004061000803f806fc7f001f6fa003d5f2007a3e000f27b801e2f6003c1de0073bb800e676001caeb00391d40071ba400e274001c2e000379be006eb7000da6d801b29d0326d38064d27800994e801309c0025d280649a5000924780d1c8f002348c04221140843240008447001048c0020114003f1d010723b000e074001b8d400311a0006033000bc6400170b4002b16000544f,0x19d006633800cbe6c0196cd0032b99006532600c7648018dc880319900062f1e00c560c097cc1802f782005eb0000bcdfc0178bf002ef7d005dada00b3db00166b5802cb6a00592d200b1da00162ae802b75c0056aae00a8558014ba28028344004fe86009ece00f379d0026d39004d670009a4b8012a968023f2c0047a56008ec6c010f8c8121d1901c36320086460090b8c00e1518004262e008445801078a8020d1400412260081c48010288802031000401fe007f3e800ef7c801dcf303bb1f00075bdc00ea7b001d0f50039de800733cc00e579001c8f10038de00070b8000dc6f801b6de00369ba006ca800e9d4f81d38a20026d42004d28000984f8012e9503a512c0049a5400924801d1e9100239200046a30008b3f800f47e001e4fa043c1f406763e800ea7c001c8f600389bc006c37010d66e019a8dc00349b4006833800c86600188ca0030980005e2f800ba64,0xc9806fd9100df71c01bbe300376ba806c37300d82e201afdbc035eb6806bb6a00d72ce01add90035aaa806855300d06a201a053c033ea68067b3c00cc6740195cd8031d99806313000c5e5a01884a40307938060b2300c063e01803f402e17d005c0f800b7dea016f3c802dd77805b8eb00b6dce016d39002d96c0059ed400b25a2016433802c7658058cc300ab58001562ec02ab5b00554b000aa54e0151a880496500092a9d01251360249a60049248809188e0122d140242a1c0484418090280009c0fe01379f4026e3e004da7a009b0f001359d8026a3a804d272009a0ce0130198025f32004bc6200974b8012b96402562a804a65201944a00327938064d2600c964a008f090011d918023a220047242008e080011b8f802361a8045a33008b06201158bc022a1480448260088c44011007c041e0e808381b0106832020c05c02150b00428130084424010803c020e068041865,0x19d025fb3804bee600977cb812ed8803d871005b061c0b5fc400ebd88005770804ae5f00b5bbe00eb559024c6ae0495d540923aa01245530247ea4048f540091da501231490245e8a04885080901a0812012902b9e5005734a406e49400dc7280038638047046c08df8b015bd1601b761c066e43c08db83815b50701b65b00461b5c08c26b01182d1022c1a00457b3c08ad6401152c5022a1800453afc08a65c0194abe02291580451a880a9150815209e0323d3605472680a8d4b015189302a2d140541a240a824281502800219cfe04331f808653c018c8770318cf404311e4086138010c06f0217cd6062f1b0085d2e010aa5b02150ae04299480c50288189e4e031309a06259280835248106848020cc8e04191100a31218146044018bc8603170f0082d1d8105839028ac7203150a40822140104224020803e050e8780a1c0d814321a028602e040985808120a8102214020401e0406838080c050241268,0xce81e839a03cf726078fe480f1ec381e0f8503c17020780e240100b881dcf7003b9aea00725d000e3b581dc35f03b6ac2006cd6400cfac001934a00322900063d1c00c69e001873b0030a6600584c800af988015b1c002b2340055c6400aa8c00152fa0029df200533b410a57981d48e00028d4407452840e894f02110a003a1d3e07432580e854a81d089103a0d2007412300e8140000b87704168fa002c9d0105838000ae6e00158ce002a98c105430000a65204138a20826940104c27820964a000a49200141140827230004c45000947800120e800231a8004434000845a001007c0e1b0f01c341d0386438070c05c000f0a8001c130003422000602c140a05824124d,0x1570025aac054ad400093a7001253902a467005484dc0a8f9a8151d3402a36560546488008b6b80114d600225aa054435406876a8010ccf0021592054231006836200104b300204e200281a0004f2c00098560012c7a000f0b8001c12800342100060200005838000a068001220,0x9d015193602a2db00042b500a846181502720013cb20025848000b078001409,0xab81519540022dae0541b580a826781502410007050000c050000b078001209,0x3600a810b0001602],
[0xac00d093b01a0e7600414c800813d800986d0012c64000c050000a090001209,0xac8010b5802a12760541cc40a813700096450006868000c054000a098001209,0x27803409f0004b0b0001403,0x27805409f4004b0b8001403,0x2b2034091c00180b0001203,0x2b2054092400180b8001203,0,0,0x6140070c1800df81001bafc0036dec006cbd000d577001a2e00033db00066b5800cb6502992cc00315940061af800c15d0017eb6002ec98005c91000b3050015e02002b398005572800a8da0014d2e0027248004d46800988b0012c7e000b8f400161b8002a36000506000098b8001215800222a000404a000788c000e108001a2000030380005868000a0c800122a,0x17000982d8012fd98025d93004af2200959cc0129a60004d47000963f008547a010a0c0021117004202500838420106074000b0d8001410,0x18700182f8002eca0005583800a69a0013126002590c00131c800222700034460406078000b0d800120c,0x94004a69b0012c86010889c020c0f8001605,0x6140057c0800ad7000156be00298fc000f1b8001c3000034560006078000a0e800120a,0x1700094c7e01070c0020c0f8001404,0x1870014c8600068e4000c0f8001204,8992856065],
[0x19500146ee0027cf8004d2c06099010012c54000588c000a108001208,0x31a0027d38004d9a01499220012c5c0005894000a0c8301207,0x638004fa78009b230012c5e0005898000a0c0341206,0x1960013e8000258d8000b128001204,0x1980013e8400258e0000b140001204,0x2a000258f4000b0d8301203,0x2a200258f8000b0d0341203,0x540084b1e8101602,0x2a80025904000b0c8381203,0x2aa0025908000b0c03c1203,0x19a00136fc00258d8000a170001204,0x30200258dc000a180001203,0xcd01c9b1d059331200258d80e0a190001205,0x13e059370207258e8000a1a0001204,0x32400258f4000a0e8301203,0x32600258f8000a0e0341203],
[8455721985,8589939713,0x32407258f40e0a0c8401203,0x32607258f80e0a0c0481203,0x2440b25914000a0c8441203,0x2460b25918000a0c04c1203,0x66c004b1e8001202,8455721473,0x674004b208001202,8992592385,0x500164b228001202,0x6740e4b238001202,0x508164b248001202,0xf8301201,0xf0341201,0],
[0,0xe8381201,0xe03c1201,0,0,0xd8441201,0xd04c1201,0xc8501201,0xc0581201,0xc8541201,0xc05c1201,0x10c000f214001dc24003a818007302000e202001bc000036768006aec000d1d20019ba000327280862e5000c1c40017b84002e6e0005adb000b1b40015b64002a5a00052b3000a1620013ab80026568004aaa00091520011a9400225200042a3000812e000fa48001e468003a8b000710c000da10001a41000328100060e8000b9c40016348002a6800050c6000998400122f000225d00040b00007958000e2a0001a53000309e0005934000a260001234,0x1d20116388022a5a00448ae0088d4a011025c041e4680838860106904020c1c4021430804205800838a80106140000b27000140f,0x21c0016c2c062c818145703018a97000112dc00215501040990007524050e22000194201430770004ce600091ac001134010205a00034ac0406144000b270001213,0x2e002204c808388801060e60108168020c290001606,0x218001242400237680044ec00085b80010270001b4a000348f0006516070c1d0000f348001c6300034bc0006144000a28000120f],
[0x3b402204e008348f01060e8010718c020c290001406,0x43800204f000329402860ee00069ac000c290001206,0x27804183b8041802,0x268000fc74001e7d8003ae10007182000dab4001a5400032a400060ba0005958000a2a000120b,0x4d0041e7d80838c10106950020c184000b2c0001406,0x9b0003cfd0007186000d188000b2c8001405,0xa70003d2200071aa000db240a1a6200032b300060d00005934180a2c0001209,0xa80003d2600071ac000db3c001a6280032be00060d8000592c1c0a2d8001209,0xd50106988020c1c4000b270301404,0xd40286986050c1c8000b268341404,0x398001601,0xd6010698a020c1e4000b260381404,0x1b0000d1e8000b2583c1403,0x4dc001b9500034fe00065d0000c1a0000a308001206,0x1d8000c1a4000a318001203,0xff00065ec000c1b4000a328001204],
[0x304161b9880034a805865e6070c1b8000a318201206,0x26e020d3f80418388001403,0x26c070d3f40e18390001403,0x3a0001401,0x3a8001401,0x3fc04183d8001402,0x3e0001401,0x4f0001a3e8001402,0x940606a54050c144180a388001204,0x3a0001201,0x3a8001201,0x3b8001201,0x1500386a4c070c13c1c0a3c8001204,0x264000c134200a3d8001203,0x1580286a62050c134220a3a0201204,0x12c280a3f0001202],
[0x2b2000d12c2a0a2d82c1203,0x290301401,0x288341401,0,0,0,0,0,0,0x280381401,0x2783c1401,0x270401401,0x268481401,0x2684c1401,0x260501401,0x258581401],
[0x2585c1401,0xb0180bc740016808002b0000051ca0009b8400126d00022d9000415a0007aa4000e520001aa300031160005a10000a41000120f,0x47402147080420ad00839480106234000b430001406,0x122008563c010a39802117180420af008394c0106238000b438001408,0x5a0c04e40000940c00118001020b100035520406248000b430001208,0x15034138380022bc0003556040624c000b448001206,0x24001082c4020c4b8001603,0x124008464201082c8020c4c0001604,0x2dc020c4c8001602,0x2f0020c4d0001602,0x2500108af4020c4d8001603,0x690c056ee000a18c3013b2800245e0c046b60008404000e728001ada000309e1805a48000a46800120c,0x18100056fc000a1503813b5800255f00046ba0008444000e798001ade00030961c05a54000a48000120c,0x16500841ca0106140300b4b8001404,0x2f064236600841cc010613c320b4c0001405,0x3b0020c4e0001402],
[0x16b00841e60106130380b4f8001404,0xb8004236c00841e8010612c3a0b500001405,0x35860237900042060006144300b4b8001205,0x5e0d0460e000613c340b4d0001204,0x42c000c4e0001202,0xc0810238000042260006134380b4f8001205,0x187000462c000612c3c0b508001204,0x290601601,0x288641601,0,0x280681601,0x2786c1601,0,0,0,0x270701601],
[0x268741601,0x260781601,0x2587c1601,0x1b20005aa4000a520001203,0x1c20005ab4000a540001203,0x1c40005ab8000a540081203,0x1c60005abc000a5400c1203,0x1c80005ac0000a0c1541203,0x3ec000b608001402,0x2000005b18000a568001203,0x408000b598001202,0x2080005b1c000a5c8001203,0x20c0005b20000a5f0001203,0x23a0005b24000a608001203,0x608081201,0x23c0005b28000a610001203],
[0x23e0005b2c000a618001203,0x900001601,0x908001601,0x620001201,0x620081201,0x6200c1201,0x618141201,0x620101201,0xc1681201,0x24a0005b30000a608181203,0x23c0605b34000a610181203,0x23e0605b38000a618181203,0x900181601,0x908181601,0x24c0005b3c000a628001203,0x24c0305b40000a6280c1203],
[0x24e0305b44000a0c1701203,0x4d0000b690001402,0x4d4000b698001402,0x4d8000b6a0001402,0x6a8001401,0x6b0001401,0x4f4000b648001202,0x4fc000b660001202,0x504000b678001202,0x52c000b690001202,0x530000b698001202,0x534000b6a0001202,0x52c0c0b690181202,0x5300c0b698181202,0x5340c0b6a0181202,0x540000b6b0001202],
[0x548000b6b8001202,0x54c000b6c0001202,0,0,0,0,0x260941601,0,0,0x2b40005c00000a708001203,0x2b60005c04000a728001203,0x420000a740001202,0x424000a760001202,0x2b80005c40000a780001203,0x2ba0005c44000a798001203,0x2b80705c5c000a7b0001203],
[0x2c20005c60000a7981c1203,0x2c40005c74000a7d8001203,0x7d8081201,0x2c60005c78000a7e0001203,0x2c80005c7c000a7e8001203,0xb28001601,0x598000b910001402,0x59c000b918001402,0x7f0001201,0x7f0081201,0x7f00c1201,0x7e81c1201,0xc9781201,0xc18c1201,0x7f0141201,0xc1901201],
[0x2d00005cac000a7d8201203,0x2d20005cb0000a7e0201203,0x2d40005cb4000a7e8201203,0xb58001601,0xb60001601,0xb68001601,0x2d00705cb8000a7f8001203,0x2d20705cbc000a7f80c1203,0x2d40705cc0000a0c1981203,0x2e80005cc8000a7f8141203,0x2ea0005ccc000a0c19c1203,0x9a0001401,0x9a8001401,0x9b0001401,0x9b8001401,0x9c01c1401],
[0x2ec0005cf4000a8e8001203,0x2ee0005cf8000a2c0601203,0x5e0000b910001202,0xbc8001601,0x2ec0605cfc000a928001203,0x2f60005d00000a2d8601203,0x2f60305d04000a930001203,0x2f80005d00080a2a0681203,0x950001201,0xd1781201,0x950141201,0,0xc1a41201,0xc1a81201,0xc1ac1201,0x9301c1201],
[0x2fa0005d0c000a958001203,0xbf0001601,0xbf8001601,0xc00001601,0x2fa0605d10000a928201203,0x3080005d14000a930201203,0xc18101601,0x2fa0705d18000a970001203,0x3120005d1c000a988001203,0x988141201,0x3120605d20000a988181203,0x3080705d24000a0c1bc1203,0x30c0705d28000a0c1c01203,0x3140005d2c000a9a0001203,0x3160005d30000a9a8001203,0x3180005d34000a9b0001203],
[0,0,0x31a0005d38000a9a0141203,0x31c0005d3c000a260881203,0,0xa58181401,0xa80001401,0xa88001401,0xa80101401,0xa88101401,0xa581c1401,0x31e0005d58000a9c0001203,0x640000b9c8001202,0x644000b9d0001202,0x63c0e0b9c01c1202,0x6400e0b9c81c1202],
[0x6440e0b9d01c1202,0x23a0b05d60000a6082c1203,0x6480e0b9d8001202,0x64c0e0b9e0001202,0,0,0,0,0,0,0,0x260c81601,0x260cc1601,0x650000ba58001202,0x654000b270801202,0x6500c0ba58181202],
[0x658000b2608c1202,0x65c000ba80001202,0x660000b260901202,0x664000bab0001202,0x6640c0bab0181202,0x670000bab8001202,0x6640e0bab01c1202,0x6680e0bac0001202,0x66c0e0bac0181202,0x6700e0bab81c1202,0x6740e0bac8001202,0x5b481201,0x5b4c1201,0x5b501201,0x270841201,0x270881201],
[0x260941201,0x260981201,0x5b5c1201,0x5b601201,0x260a01201,0x260a41201,0,0,0x270b01601,0x260ec1601,0x5d8000ab10001202,0x5dc000ab28001202,0x5f4000ab40001202,0x5f8000ab58001202,0x5fc000ab60001202,0x604000a2a0701202],
[0x608000ab80001202,0x624000ab581c1202,0xc50001401,0xc58001401,0xc60001401,0,0xc68001401,0xc70001401,0xc78001401,0xc80001401,0xc88001401,0,0xc90001401,0xc98001401,0xc900c1401,0xc980c1401],
[0x258c01401,0x258c41401,0xc90141401,0xc98141401,0xc901c1401,0xc981c1401,0x650000ac50001202,0x654000a280801202,0,0,0,0xcb0001401,0xcb0101401,0x664000ac78001202,0x668000a260a81202,0xcd00c1401],
[0,0x268ac1401,0xcd0141401,0xcd8001401,0xce0001401,0x258dc1401,0xce8001401,0x258e41401,0xce8101401,0xcd01c1401,0x5cd01201,0x5cd41201,0x5cd81201,0x280841201,0x280881201,0x5ce01201],
[0x5ce41201,0x5ce81201,0x260b81201,0x260bc1201,0x5d2c1201,0x290801201,0x2808c1201,0x5d401201,0x280901201,0x5d581201,0x270a81201,0x260d81201,0x5d5c1201,0x260e01201]
]

private def boundedPcWord (words : Array PcWord) (i : ℕ) : PcWord :=
  words[i % 512]?.getD []

private def boundedWord (d : ℕ) (words : Array PcWord) (i : ℕ) : FreeNilpotent 3 d :=
  evalPcWord d (boundedPcWord words i)

private theorem boundedWord_mod (d : ℕ) (words : Array PcWord) (i : ℕ) :
    boundedWord d words (i % 512) = boundedWord d words i := by
  rw [boundedWord, boundedPcWord, Nat.mod_mod]
  rfl

private abbrev pi32 := freeNilpotentProjection 3 (Nat.le_succ 1)
private abbrev pi33 := freeNilpotentProjection 3 (Nat.le_succ 2)

private def rawCorrection32 (n j : ℕ) : List SparseTerm :=
  sparseColumnAt ([n32Terms1Blocks, n32Terms2Blocks, n32Terms3Blocks,
    n32Terms4Blocks, n32Terms5Blocks][n]?.getD []) j

private def rawCorrection33 (n j : ℕ) : List SparseTerm :=
  sparseColumnAt ([n33Terms1Blocks, n33Terms2Blocks, n33Terms3Blocks,
    n33Terms4Blocks, n33Terms5Blocks][n]?.getD []) j

private def axes32 (i : Fin 3) : ℕ := 3 - i.val
private def axes33 (i : Fin 8) : ℕ := 8 - i.val

private theorem word32_zero : boundedWord 2 wordsN32 0 = 1 := rfl
set_option maxRecDepth 12000 in
private theorem word33_zero : boundedWord 3 wordsN33 0 = 1 := rfl

private theorem word32_axis (a : Fin 3) :
    boundedWord 2 wordsN32 (axes32 a) = (kernel21Lattice (Multiplicative.ofAdd (Pi.single a 1)) :
      FreeNilpotent 3 2) := by
  rw [kernel21Lattice_generator, kernel21Generator_val_index]
  have ha : boundedPcWord wordsN32 (axes32 a) = [(⟨a.val + 3, by omega⟩, 1)] := by
    fin_cases a <;> decide +kernel
  simp only [boundedWord, ha, evalPcWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_one]

private theorem word33_axis (a : Fin 8) :
    boundedWord 3 wordsN33 (axes33 a) = (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) :
      FreeNilpotent 3 3) := by
  rw [kernel32Lattice_generator, kernel32Generator_val_index]
  have ha : boundedPcWord wordsN33 (axes33 a) = [(⟨a.val + 6, by omega⟩, 1)] := by
    fin_cases a <;> decide +kernel
  simp only [boundedWord, ha, evalPcWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_one]

private theorem word32_central (i : ℕ) (hi : i ≤ 3) (g : FreeNilpotent 3 2) :
    boundedWord 2 wordsN32 i * g = g * boundedWord 2 wordsN32 i := by
  by_cases h : i = 0
  · simp [h, word32_zero]
  · let a : Fin 3 := ⟨3 - i, by omega⟩
    have ha : axes32 a = i := by dsimp [a, axes32]; omega
    rw [← ha, word32_axis]
    exact (Subgroup.mem_center_iff.mp
      (freeNilpotentProjection_ker_central 3 1 (kernel21Lattice _).property) g).symm

private theorem word33_central (i : ℕ) (hi : i ≤ 8) (g : FreeNilpotent 3 3) :
    boundedWord 3 wordsN33 i * g = g * boundedWord 3 wordsN33 i := by
  by_cases h : i = 0
  · simp [h, word33_zero]
  · let a : Fin 8 := ⟨8 - i, by omega⟩
    have ha : axes33 a = i := by dsimp [a, axes33]; omega
    rw [← ha, word33_axis]
    exact (Subgroup.mem_center_iff.mp
      (freeNilpotentProjection_ker_central 3 2 (kernel32Lattice _).property) g).symm

private theorem rank32_pos (n : ℕ) (h : n ≤ 4) : 0 < rank32 n := by
  interval_cases n <;> decide +kernel

private theorem rank33_pos (n : ℕ) (h : n ≤ 4) : 0 < rank33 n := by
  interval_cases n <;> decide +kernel

private def checkBatch (f : ℕ → Bool) (j : ℕ) : Bool :=
  (List.range' (16 * j) 16).all f

private theorem checkedRangeFromBatches (n : ℕ) (f : ℕ → Bool)
    (h : (List.range ((n + 15) / 16)).all (checkBatch f) = true) :
    ∀ i < n, f i = true := by
  intro i hi
  have hb : i / 16 < (n + 15) / 16 := by omega
  have hcheck := List.all_eq_true.mp h (i / 16) (List.mem_range.mpr hb)
  exact List.all_eq_true.mp hcheck i (List.mem_range'_1.mpr (by omega))

private def fastFaces (shift : ℕ) : ℕ → ℕ → List SparseTerm
  | 0, _ => []
  | n + 1, code =>
    if code == 0 then [] else
      let face := code &&& 4095
      let row := shift + (face >>> 5)
      let z : ℤ := if (face &&& 1) == 0 then 1 else -1
      (row, (face >>> 1) &&& 15, z) :: (row, 0, -z) ::
        fastFaces shift n (code >>> 12)

private def fastVerticalAux (faces : List (List ℕ)) (j : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → List SparseTerm
  | [] => []
  | (endCol, startRow, width, rowWidth) :: blocks =>
    if j < endCol then
      fastFaces (startRow + j / width * rowWidth) 5
        ((faces.headD [])[j % width]?.getD 0)
    else fastVerticalAux faces.tail (j - endCol) blocks

private def faceTable33 : List (List ℕ) := [[16,14,12,10,8,6,4,2],
[61488,53328,45168,37008,28848,20688,12528,184398,176238,168078,159918,151758,143598,307308,299148,290988,282828,274668,430218,422058,413898,405738,553128,544968,536808,676038,667878,798948],
[0xc02f0f0,0xa04f110,0x806f130,0x608f150,67826032,34402704,704958896,671535568,638112240,604688912,571265584,0x4806b250,0x4608b270,0x440ab290,0x420cb2b0,0x660892d0,0x640a92f0,0x620c9310,0x840a7330,0x820c7350,0xa20c5370,0xea10d1ae,0xe812d1ce,0xe614d1ee,0xe416d20e,0xe218d22e,4430410318,4396986990,4363563662,4330140334,4933849806,4900426478,4867003150,5437289262,5403865934,5940728686,7115420236,7081996908,7048573580,7015150252,7618859724,7585436396,7552013068,8122299180,8088875852,8625738604,9766867658,9733444330,9700021002,0x26428732a,0x2622a734a,0x2822a536a,0x2c42e7328,0x2c2307348,0x2e2305368,0x322345366],
[0xb02c0cf2b0,0x904c0ef2d0,0x706c10f2f0,0x508c12f310,0x30ac14f330,0x2904a16f350,0x2706a18f370,0x2508a1af390,0x230aa1cf3b0,0x470681ef3d0,0x4508820f3f0,0x430a822f410,0x6508624f430,0x630a626f450,0x830a428f470,0xc90ea16d490,0xc710a18d4b0,0xc512a1ad4d0,0xc314a1cd4f0,0xe71081ed510,0xe512820d530,0xe314822d550,0x10512624d570,0x10314626d590,0x12314428d5b0,0x1671881eb5d0,0x1651a820b5f0,0x1631c822b610,0x1851a624b630,0x1831c626b650,0x1a31c428b670,0x1e5206249690,0x1e32262696b0,0x2032242896d0,0x2432642876f0,0x2a92ca34d48e,0x2a72ea36d4ae,0x2a530a38d4ce,0x2a332a3ad4ee,0x2c72e83cd50e,0x2c53083ed52e,0x2c332840d54e,0x2e530642d56e,0x2e332644d58e,0x30332446d5ae,0x3473683cb5ce,0x3453883eb5ee,0x3433a840b60e,0x36538642b62e,0x3633a644b64e,0x3833a446b66e,0x3c53e642968e,0x3c34064496ae,0x3e34044696ce,0x4234444676ee,0x4874a850b5cc,0x4854c852b5ec,0x4834e854b60c,0x4a54c656b62c,0x4a34e658b64c,0x4c34e45ab66c,0x50552656968c,0x5035465896ac,0x5235445a96cc,0x5635845a76ec,0x5c55e662968a,0x5c36066496aa,0x5e36046696ca,0x6236446676ea,0x6836a46c76e8],
[0x802b0ac1ef470,0x604b0cc20f490,0x406b0ec22f4b0,0x208b10c24f4d0,0x2604912c26f4f0,0x2406914c28f510,0x2208916c2af530,0x4406718c2cf550,0x420871ac2ef570,0x620851cc30f590,0xa60c912a32f5b0,0xa40e914a34f5d0,0xa210916a36f5f0,0xc40e718a38f610,0xc21071aa3af630,0xe21051ca3cf650,0x1241471883ef670,0x1221671a840f690,0x1421651c842f6b0,0x1821a51c644f6d0,0x1e620926a32d6f0,0x1e422928a34d710,0x1e22492aa36d730,0x2042272ca38d750,0x2022472ea3ad770,0x22224530a3cd790,0x2642872c83ed7b0,0x2622a72e840d7d0,0x2822a530842d7f0,0x2c22e530644d810,0x3243473883eb830,0x3223673a840b850,0x3423653c842b870,0x3823a53c644b890,0x3e24054264498b0,0x4664894ea5ad6ee,0x4644a950a5cd70e,0x4624c952a5ed72e,0x4844a754a60d74e,0x4824c756a62d76e,0x4a24c558a64d78e,0x4e450754866d7ae,0x4e252756868d7ce,0x5025255886ad7ee,0x5425655866cd80e,0x5a45c760866b82e,0x5a25e762868b84e,0x5c25e56486ab86e,0x6026256466cb88e,0x6626856a66c98ae,0x6e47077487ab82c,0x6e27277687cb84c,0x7027257887eb86c,0x74276578680b88c,0x7a27c57e68098ac,0x8228458668898aa]]
private def blockTable33 : List (List (ℕ × ℕ × ℕ × ℕ)) := [
[(8, 0, 8, 1)],
[(48, 0, 8, 1), (28, 6, 28, 8)],
[(120, 0, 8, 1), (168, 15, 28, 8), (56, 63, 56, 28)],
[(160, 0, 8, 1), (420, 20, 28, 8), (336, 140, 56, 28), (70, 308, 70, 56)],
[(120, 0, 8, 1), (560, 15, 28, 8), (840, 175, 56, 28), (420, 595, 70, 56), (56, 931, 56, 70)]
]

private def fastVertical33 (n j : ℕ) : List SparseTerm :=
  fastVerticalAux faceTable33 (j - ([6,15,20,15,6][n]?.getD 0))
    (if j < ([6,15,20,15,6][n]?.getD 0) then [] else blockTable33[n]?.getD [])

private def rank33Fast (n : ℕ) : ℕ := [1,14,91,364,1001,2002][n]?.getD 1

private def checkFaces33 (n j : ℕ) : Bool :=
  fastVertical33 n j == sparseVerticalData 8 rank32 axes33 n j

private theorem decodeColumn_reverse_append {G I : Type} [Group G] (row : ℕ → I)
    (word : ℕ → G) (vs cs : List SparseTerm) :
    decodeColumn row word (vs ++ cs) = decodeColumn row word (vs.reverse ++ cs) :=
  (((List.reverse_perm vs).append_right cs).symm.map _).sum_eq

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem checkedFaces33
    (n : ℕ) (hn : n ≤ 4) : ∀ j < rank33 (n + 1), checkFaces33 n j = true := by
  interval_cases n
  · apply checkedRangeFromBatches
    change (List.range 1).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 6).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 23).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 63).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 126).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel

private theorem fastVertical33_eq (n : ℕ) (hn : n ≤ 4) (j : ℕ) (hj : j < rank33 (n + 1)) :
    fastVertical33 n j = sparseVerticalData 8 rank32 axes33 n j :=
  beq_iff_eq.mp (checkedFaces33 n hn j hj)

private def complete32 (n j : ℕ) : List SparseTerm :=
  (sparseVerticalData 3 rank31 axes32 n j).reverse ++ rawCorrection32 n j

private def complete33 (n j : ℕ) : List SparseTerm :=
  (fastVertical33 n j).reverse ++ rawCorrection33 n j

private noncomputable def correction32 :=
  decodeCorrectionData 3 rank31 (boundedWord 2 wordsN32) rawCorrection32

private noncomputable def correction33 :=
  decodeCorrectionData 8 rank32 (boundedWord 3 wordsN33) rawCorrection33

private noncomputable def col32 :=
  verticalCorrectionColumns pi32 3 rank31 kernel21Lattice correction32

private noncomputable def col33 :=
  verticalCorrectionColumns pi33 8 rank32 kernel32Lattice correction33

private noncomputable def diff32 (n : ℕ) := liftColumns (col32 n)
private noncomputable def diff33 (n : ℕ) := liftColumns (col33 n)

private theorem col32_eq (n : ℕ) (h : n ≤ 4) (i : Fin (rank32 (n + 1))) :
    col32 n i =
      decodeColumn (numberedRow (rank32_pos n h)) (boundedWord 2 wordsN32) (complete32 n i.val) :=
  (verticalCorrectionColumns_eq_decode pi32 3 rank31 kernel21Lattice axes32
    (boundedWord 2 wordsN32) word32_zero word32_axis _ n (rank32_pos n h) i).trans
    (decodeColumn_reverse_append _ _ _ _)

private theorem col33_eq (n : ℕ) (h : n ≤ 4) (i : Fin (rank33 (n + 1))) :
    col33 n i =
      decodeColumn (numberedRow (rank33_pos n h)) (boundedWord 3 wordsN33) (complete33 n i.val) := by
  rw [complete33, fastVertical33_eq n h _ i.isLt]
  exact (verticalCorrectionColumns_eq_decode pi33 8 rank32 kernel32Lattice axes33
    (boundedWord 3 wordsN33) word33_zero word33_axis _ n (rank33_pos n h) i).trans
    (decodeColumn_reverse_append _ _ _ _)

private def quotientKey (x : ℕ × PcWord) : ℕ :=
  x.2.foldl (fun h (i, z) => (h * 41 + i.val) * 47 + (z + 16).toNat) x.1

private def eraseFinRow {m : ℕ} (ts : List ((Fin m × PcWord) × ℤ)) :
    List ((ℕ × PcWord) × ℤ) :=
  ts.map (fun ((i, w), z) => ((i.val, w), z))

private def quotientWords32 (n : ℕ) (h : 0 < rank32 n) (j : Fin (rank32 (n + 1))) :
    List ((Fin (rank32 n) × PcWord) × ℤ) :=
  (complete32 n j.val).map fun (i, w, z) => ((numberedRow h i, boundedPcWord wordsN32 w), z)

private def compareQuotient32 (n j : ℕ) : Bool :=
  if h : j < rank31 (n + 1) then
    (radixConsolidate quotientKey
      (projectRawTerms (rank31 n) (fun i => i % rank32 n) (boundedPcWord wordsN32)
        (cutPcWord 3) (rawCorrection32 n j) ++
      eraseFinRow (numberedBaseWordTerms n ⟨j, h⟩))).isEmpty
  else true

private def compareQuotient33 (n j : ℕ) : Bool :=
  if h : j < rank32 (n + 1) then
    if hr : 0 < rank32 n then
      (radixConsolidate quotientKey
        (projectRawTerms (rank32 n) (fun i => i % rank33 n) (boundedPcWord wordsN33)
          (cutPcWord 6) (rawCorrection33 n j) ++
        eraseFinRow (quotientWords32 n hr ⟨j, h⟩))).isEmpty
    else true
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction32_projection (n : ℕ) (hn : n ≤ 4)
    (hcheck : ∀ j < rank31 (n + 1), compareQuotient32 n j = true)
    (i : Fin (rank32 (n + 1))) (h : quotientDegree 3 rank31 (n + 1) i = n + 1) :
    extensionProjection pi32 3 rank31 n (correction32 n i) =
      -decodeWordTerms (evalPcWord 1)
        (numberedBaseWordTerms n (extensionBlockEquiv 3 rank31 (n + 1) 0 ⟨i, h⟩).1) := by
  let j := (extensionBlockEquiv 3 rank31 (n + 1) 0 ⟨i, h⟩).1
  have hv : j.val = i.val := extensionBlockEquiv_top_fst 3 rank31 (n + 1) i h
  have hc := hcheck j.val j.isLt
  have hd : correction32 n i =
      decodeColumn (numberedRow (rank32_pos n hn)) (boundedWord 2 wordsN32)
        (rawCorrection32 n i.val) := dif_pos (rank32_pos n hn)
  rw [hd, ← hv]
  exact extensionProjection_decode_eq_neg_of_raw pi32 3 rank31 n
    (numberedRow (rank32_pos n hn)) (boundedPcWord wordsN32) (evalPcWord 2) (evalPcWord 1)
    (cutPcWord 3) (fun w => (evalPcWord_cut_to_one w).symm) _ _ quotientKey
    (List.isEmpty_iff.mp (by simpa only [compareQuotient32, dif_pos j.isLt, eraseFinRow, numberedRow, Fin.val_mk] using hc))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction33_projection (n : ℕ) (hn : n ≤ 4)
    (hcheck : ∀ j < rank32 (n + 1), compareQuotient33 n j = true)
    (i : Fin (rank33 (n + 1))) (h : quotientDegree 8 rank32 (n + 1) i = n + 1) :
    extensionProjection pi33 8 rank32 n (correction33 n i) =
      -col32 n (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1 := by
  let j := (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1
  have hv : j.val = i.val := extensionBlockEquiv_top_fst 8 rank32 (n + 1) i h
  have hc := hcheck j.val j.isLt
  have hd : correction33 n i =
      decodeColumn (numberedRow (rank33_pos n hn)) (boundedWord 3 wordsN33)
        (rawCorrection33 n i.val) := dif_pos (rank33_pos n hn)
  have he : col32 n j = decodeWordTerms (evalPcWord 2) (quotientWords32 n (rank32_pos n hn) j) :=
    (col32_eq n hn j).trans (decodeWordTerms_column _ _ _ _)
  rw [hd, show col32 n (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1 =
      decodeWordTerms (evalPcWord 2) (quotientWords32 n (rank32_pos n hn) j) from he, ← hv]
  exact extensionProjection_decode_eq_neg_of_raw pi33 8 rank32 n
    (numberedRow (rank33_pos n hn)) (boundedPcWord wordsN33) (evalPcWord 3) (evalPcWord 2)
    (cutPcWord 6) (fun w => (evalPcWord_cut_to_two w).symm) _ _ quotientKey
    (List.isEmpty_iff.mp (by simpa only [compareQuotient33, dif_pos j.isLt, dif_pos (rank32_pos n hn), eraseFinRow, numberedRow, Fin.val_mk] using hc))

private abbrev support32 (n : ℕ) :=
  ∀ j < rank32 (n + 1), checkCorrectionSupport 3 rank31 n rawCorrection32 j = true

private abbrev support33 (n : ℕ) :=
  ∀ j < rank33 (n + 1), checkCorrectionSupport 8 rank32 n rawCorrection33 j = true

private theorem concrete_exact_zero
    (h32 : support32 0) (h33 : support33 0)
    (hq32 : ∀ j < rank31 1, compareQuotient32 0 j = true)
    (hq33 : ∀ j < rank32 1, compareQuotient33 0 j = true) :
    Function.Exact (diff33 0) ringRowsAugmentation := by
  have hb := exact_numberedBaseAugmentation
  rw [numberedBaseDifferential_eq_liftColumns, numberedBaseAugmentation_eq] at hb
  have he : Function.Exact (diff32 0) ringRowsAugmentation :=
    exact_verticalCorrection_zero pi32 3 rank31 kernel21Lattice correction32
      (fun n i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms n i))
      (freeNilpotentProjection_surjective 3 _) hb
      (checkedCorrectionSupport 3 rank31 0 _ _ (fun i => h32 i.val i.isLt))
      (correction32_projection 0 (by omega) hq32)
  exact exact_verticalCorrection_zero pi33 8 rank32 kernel32Lattice correction33 col32
    (freeNilpotentProjection_surjective 3 _) he
    (checkedCorrectionSupport 8 rank32 0 _ _ (fun i => h33 i.val i.isLt))
    (correction33_projection 0 (by omega) hq33)

private theorem concrete_exact_succ (n : ℕ) (hn : n ≤ 3)
    (hs32 : ∀ m ≤ n + 1, support32 m) (hs33 : ∀ m ≤ n + 1, support33 m)
    (hq32 : ∀ m ≤ n + 1, ∀ j < rank31 (m + 1), compareQuotient32 m j = true)
    (hq33 : ∀ m ≤ n + 1, ∀ j < rank32 (m + 1), compareQuotient33 m j = true)
    (hsq32 : (diff32 n).comp (diff32 (n + 1)) = 0)
    (hsq33 : (diff33 n).comp (diff33 (n + 1)) = 0) :
    Function.Exact (diff33 (n + 1)) (diff33 n) := by
  have hb := exact_numberedBaseDifferential n
  rw [numberedBaseDifferential_eq_liftColumns n, numberedBaseDifferential_eq_liftColumns (n + 1)] at hb
  have he : Function.Exact (diff32 (n + 1)) (diff32 n) :=
    exact_verticalCorrection_succ pi32 3 rank31 kernel21Lattice correction32
      (fun m i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms m i))
      (freeNilpotentProjection_surjective 3 _) n hsq32 hb
      (fun m hm => checkedCorrectionSupport 3 rank31 m _ _ (fun i => hs32 m hm i.val i.isLt))
      (fun m hm => correction32_projection m (by omega) (hq32 m hm))
  exact exact_verticalCorrection_succ pi33 8 rank32 kernel32Lattice correction33 col32
    (freeNilpotentProjection_surjective 3 _) n hsq33 he
    (fun m hm => checkedCorrectionSupport 8 rank32 m _ _ (fun i => hs33 m hm i.val i.isLt))
    (fun m hm => correction33_projection m (by omega) (hq33 m hm))

private def checkAugmentedParity (terms : List SparseTerm) : Bool :=
  ((terms.map fun t => t.2.2 * rawWeight t.1).sum % 2) == 0

private theorem sparseColumnAt_predicate (blocks : List (List ℕ)) (j : ℕ)
    (test : List SparseTerm → Bool) (hnil : test [] = true)
    (h : blocks.all (fun block => block.all (test ∘ unpackColumn)) = true) :
    test (sparseColumnAt blocks j) = true := by
  unfold sparseColumnAt packedColumnAt
  cases hblock : blocks[j / 16]? with
  | none => exact hnil
  | some block =>
    have hb := List.all_eq_true.mp h block (List.mem_of_getElem? hblock)
    rw [Option.getD_some]
    cases hcol : block[j % 16]? with
    | none => exact hnil
    | some col =>
      rw [Option.getD_some]
      exact List.all_eq_true.mp hb col (List.mem_of_getElem? hcol)

private def n33SparseColumns : ∀ i : Fin 5, Fin (n33Rank i.succ) → List SparseTerm :=
  fun i j => sparseColumnAt (([n33Terms1Blocks, n33Terms2Blocks, n33Terms3Blocks,
    n33Terms4Blocks, n33Terms5Blocks][i.val]?.getD [])) j.val

private theorem n33Rank_eq_extensionRank (i : Fin 6) : n33Rank i = rank33 i.val := by
  fin_cases i <;> decide +kernel

private noncomputable def n33VerticalColumn (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    Fin (n33Rank i.castSucc) →₀ MonoidAlgebra ℤ N33 :=
  let src : Fin (n33Rank i.succ) ≃ Fin (ExtensionRank 8 rank32 (i.val + 1)) :=
    finCongr (n33Rank_eq_extensionRank i.succ)
  let dst : Fin (n33Rank i.castSucc) ≃ Fin (ExtensionRank 8 rank32 i.val) :=
    finCongr (n33Rank_eq_extensionRank i.castSucc)
  let axes (a : Fin 8) :=
    (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) : N33)
  Finsupp.domLCongr (R := ℤ) dst.symm (extensionVerticalColumn 8 rank32 i.val axes (src j))

private theorem n33VerticalColumn_aug (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    augmentRows (n33VerticalColumn i j) = 0 := by
  have hv := augmentRows_extensionVerticalColumn 8 rank32 i.val
    (fun a => (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) : N33))
    (finCongr (n33Rank_eq_extensionRank i.succ) j)
  exact (augmentRows_domLCongr _ _).trans ((congrArg (Finsupp.domLCongr (R := ℤ)
    (finCongr (n33Rank_eq_extensionRank i.castSucc)).symm) hv).trans (map_zero _))

noncomputable def exportedN33Columns : N33Columns :=
  fun i j =>
    letI : NeZero (n33Rank i.castSucc) := ⟨by fin_cases i <;> decide⟩
    n33VerticalColumn i j +
      decodeColumn (Fin.ofNat _) (boundedWord 3 wordsN33) (n33SparseColumns i j)

private theorem augmentRows_exportedN33Columns (j : Fin 2002) :
    augmentRows (exportedN33Columns 4 j) =
      vec (indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))) := by
  rw [exportedN33Columns, map_add, n33VerticalColumn_aug, zero_add, augmentRows_decodeColumn]
  simp only [vec, indexColumn, List.map_map]
  rfl

private theorem rawPairing_terms (l : List SparseTerm) :
    rawPairing (l.map fun t => (t.1, t.2.2)) = (l.map fun t => t.2.2 * rawWeight t.1).sum := by
  simp [rawPairing, List.map_map, Function.comp_def]

private def checkAugmentedWitness (j : Fin 2002) : Bool :=
  let v := indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))
  let w := column j
  ((v ++ w).map Prod.fst).all fun i => sumAt v i == sumAt w i

private theorem eq_of_checkAugmentedWitness (j : Fin 2002) (h : checkAugmentedWitness j = true) :
    augmentRows (exportedN33Columns 4 j) = certificateBoundary (Finsupp.single j 1) := by
  rw [augmentRows_exportedN33Columns, certificateBoundary, Finsupp.linearCombination_single, one_smul]
  let v := indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))
  let w := column j
  change ((v ++ w).map Prod.fst).all (fun i => sumAt v i == sumAt w i) = true at h
  change vec v = vec w
  ext i
  rw [vec_apply, vec_apply]
  by_cases hi : i ∈ (v ++ w).map Prod.fst
  · exact beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  · simp only [List.map_append, List.mem_append, not_or] at hi
    rw [sumAt_eq_zero_of_not_mem _ _ hi.1, sumAt_eq_zero_of_not_mem _ _ hi.2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem exportedN33_witness_checked : rawW.all checkAugmentedWitness = true := by
  decide +kernel

theorem exportedN33_witness (j : Fin 2002) (hj : j ∈ rawW) :
    augmentRows (exportedN33Columns 4 j) = certificateBoundary (Finsupp.single j 1) :=
  eq_of_checkAugmentedWitness j (List.all_eq_true.mp exportedN33_witness_checked j hj)

private def checkParityBlock (block : List ℕ) : Bool :=
  block.all (checkAugmentedParity ∘ unpackColumn)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem n33Terms5Blocks_checked :
    n33Terms5Blocks.all checkParityBlock = true := by
  simp only [n33Terms5Blocks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem exportedN33_detector (j : Fin 2002) :
    detectingCochain (augmentRows (exportedN33Columns 4 j)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1)) := by
  rw [detectingCochain_certificateBoundary, augmentRows_exportedN33Columns,
    detectingCochain_vec, pairing_indexColumn, rawPairing_terms, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_of_emod_eq_zero
  have h := sparseColumnAt_predicate n33Terms5Blocks j.val checkAugmentedParity (by decide)
    n33Terms5Blocks_checked
  change checkAugmentedParity (n33SparseColumns 4 j) = true at h
  exact beq_iff_eq.mp h

private noncomputable def n33Rows (i : Fin 6) :
    (Fin (n33Rank i) →₀ MonoidAlgebra ℤ N33) ≃ₗ[ℤ] ExtensionTerm N33 8 rank32 i.val :=
  Finsupp.domLCongr (finCongr (n33Rank_eq_extensionRank i))

private theorem n33Sparse_eq (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    n33SparseColumns i j = rawCorrection33 i.val j.val := by
  fin_cases i <;> rfl

private theorem exportedN33Columns_transport (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    exportedN33Columns i j =
      (n33Rows i.castSucc).symm (col33 i.val (finCongr (n33Rank_eq_extensionRank i.succ) j)) := by
  have hr := rank33_pos i.val (by have := i.isLt; omega)
  unfold exportedN33Columns n33VerticalColumn n33Rows col33 verticalCorrectionColumns correction33
  simp only [decodeCorrectionData, dif_pos hr, map_add]
  congr 1
  rw [n33Sparse_eq, decodeColumn]
  conv_rhs => unfold decodeColumn
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (rawCorrection33 i.val j.val).map f)
  funext t
  rcases t with ⟨a, b, z⟩
  simp only [Function.comp_def, decodeTerm, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]
  congr 1
  apply Fin.ext
  change a % n33Rank i.castSucc = a % rank33 i.val
  rw [n33Rank_eq_extensionRank i.castSucc]
  rfl

private theorem n33Differential_transport (i : Fin 5) :
    (n33Rows i.castSucc).toLinearMap.comp (n33Differential exportedN33Columns i).hom.toLinearMap =
      (diff33 i.val).comp (n33Rows i.succ).toLinearMap := by
  have hd := reindex_liftColumns (finCongr (n33Rank_eq_extensionRank i.succ))
    (finCongr (n33Rank_eq_extensionRank i.castSucc)) (col33 i.val)
  have he : (n33Differential exportedN33Columns i).hom.toLinearMap =
      (n33Rows i.castSucc).symm.toLinearMap.comp ((diff33 i.val).comp (n33Rows i.succ).toLinearMap) := by
    rw [show (n33Differential exportedN33Columns i).hom.toLinearMap =
      liftColumns (exportedN33Columns i) from rfl, show exportedN33Columns i = _ from
      funext (exportedN33Columns_transport i)]
    exact hd.symm
  rw [he]
  apply LinearMap.ext
  intro x
  exact (n33Rows i.castSucc).apply_symm_apply _

private theorem n33Augmentation_transport :
    n33Augmentation.hom.toLinearMap = ringRowsAugmentation.comp (n33Rows 0).toLinearMap := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  change n33Augmentation.hom (Finsupp.single i (MonoidAlgebra.single g z)) = _
  change (Representation.freeLift (A N33).ρ (fun _ : Fin 1 => 1))
    (Finsupp.single i (MonoidAlgebra.single g z)) = _
  simp only [Representation.freeLift_single_single, Representation.trivial_apply, smul_eq_mul, mul_one,
    LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply, LinearEquiv.coe_coe, n33Rows,
    Finsupp.domLCongr_single, ringRowsAugmentation_single]

private theorem solution_of_checked_differentials
    (h0 : Function.Exact (diff33 0) ringRowsAugmentation)
    (hs : ∀ n ≤ 3, Function.Exact (diff33 (n + 1)) (diff33 n)) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_N33_columns exportedN33Columns ?_ ?_ exportedN33_witness exportedN33_detector
  · exact exact_of_linear_ladder (n33Rows 1) (n33Rows 0) (LinearEquiv.refl ℤ ℤ)
      (n33Differential exportedN33Columns 0).hom.toLinearMap n33Augmentation.hom.toLinearMap
      (diff33 0) ringRowsAugmentation (n33Differential_transport 0) n33Augmentation_transport h0
  · intro i
    exact exact_of_linear_ladder (n33Rows i.succ.succ) (n33Rows i.succ.castSucc)
      (n33Rows i.castSucc.castSucc) (n33Differential exportedN33Columns i.succ).hom.toLinearMap
      (n33Differential exportedN33Columns i.castSucc).hom.toLinearMap
      (diff33 (i.val + 1)) (diff33 i.val) (n33Differential_transport i.succ)
      (n33Differential_transport i.castSucc) (hs i.val (by have := i.isLt; omega))

private def checkBoundedProduct (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  checkWordProductFast bits n (i % 512) (j % 512) (a % 512) (b % 512)

private theorem checkedReps32
    (hword : ∀ i < 16 * n32Coefficients.length, checkWordCoefficients wordsN32 n32Coefficients i = true)
    (hrows : ∀ i < 16 * n32PairRows.length, checkPairRepRow (checkBoundedProduct n32Coefficients 13) n32PairRows i = true) :
    ∀ a b, boundedWord 2 wordsN32 a * boundedWord 2 wordsN32 b =
      boundedWord 2 wordsN32 (packedPairRep n32PairRows (a, b)).1 *
        boundedWord 2 wordsN32 (packedPairRep n32PairRows (a, b)).2 := by
  apply packedPairRep_sound _ _ _ ?_ hrows
  intro i j a b h
  unfold checkBoundedProduct at h
  rw [checkWordProductFast_eq] at h
  exact checkWordProduct_sound₂ wordsN32 n32Coefficients
    (checkedWordCoefficients wordsN32 n32Coefficients (by decide +kernel) hword) _ _ _ _ h

set_option maxRecDepth 12000 in
private theorem checkedReps33
    (hword : ∀ i < 16 * n33Coefficients.length, checkWordCoefficients wordsN33 n33Coefficients i = true)
    (hrows : ∀ i < 16 * n33PairRows.length, checkPairRepRow (checkBoundedProduct n33Coefficients 40) n33PairRows i = true) :
    ∀ a b, boundedWord 3 wordsN33 a * boundedWord 3 wordsN33 b =
      boundedWord 3 wordsN33 (packedPairRep n33PairRows (a, b)).1 *
        boundedWord 3 wordsN33 (packedPairRep n33PairRows (a, b)).2 := by
  apply packedPairRep_sound _ _ _ ?_ hrows
  intro i j a b h
  unfold checkBoundedProduct at h
  rw [checkWordProductFast_eq] at h
  exact checkWordProduct_sound₃ wordsN33 n33Coefficients
    (checkedWordCoefficients wordsN33 n33Coefficients (by decide +kernel) hword) _ _ _ _ h

private def checkSquare32 :=
  checkSparseSquare rank32 complete32 3 (packedPairRep n32PairRows)

private def checkSquare33 :=
  checkSparseSquare rank33Fast complete33 8 (packedPairRep n33PairRows)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem solution_of_numeric_checks
    (hW32 : ∀ i < 16 * n32Coefficients.length, checkWordCoefficients wordsN32 n32Coefficients i = true)
    (hW33 : ∀ i < 16 * n33Coefficients.length, checkWordCoefficients wordsN33 n33Coefficients i = true)
    (hR32 : ∀ i < 16 * n32PairRows.length, checkPairRepRow (checkBoundedProduct n32Coefficients 13) n32PairRows i = true)
    (hR33 : ∀ i < 16 * n33PairRows.length, checkPairRepRow (checkBoundedProduct n33Coefficients 40) n33PairRows i = true)
    (hS32 : ∀ n ≤ 4, support32 n) (hS33 : ∀ n ≤ 4, support33 n)
    (hQ32 : ∀ n ≤ 4, ∀ j < rank31 (n + 1), compareQuotient32 n j = true)
    (hQ33 : ∀ n ≤ 4, ∀ j < rank32 (n + 1), compareQuotient33 n j = true)
    (hD32 : ∀ n ≤ 3, ∀ j < rank32 (n + 2), checkSquare32 n j = true)
    (hD33 : ∀ n ≤ 3, ∀ j < rank33 (n + 2), checkSquare33 n j = true) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_checked_differentials (concrete_exact_zero
    (hS32 0 (by omega)) (hS33 0 (by omega)) (hQ32 0 (by omega)) (hQ33 0 (by omega))) ?_
  intro n hn
  apply concrete_exact_succ n hn
    (fun m hm => hS32 m (by omega)) (fun m hm => hS33 m (by omega))
    (fun m hm => hQ32 m (by omega)) (fun m hm => hQ33 m (by omega))
  · exact checkedSparseSquare rank32 complete32 _ (boundedWord_mod 2 wordsN32) 3 word32_central
      _ (checkedReps32 hW32 hR32) n (rank32_pos n (by omega)) (rank32_pos (n + 1) (by omega))
      _ _ (col32_eq n (by omega)) (col32_eq (n + 1) (by omega)) (hD32 n hn)
  · exact checkedSparseSquare rank33 complete33 _ (boundedWord_mod 3 wordsN33) 8 word33_central
      _ (checkedReps33 hW33 hR33) n (rank33_pos n (by omega)) (rank33_pos (n + 1) (by omega))
      _ _ (col33_eq n (by omega)) (col33_eq (n + 1) (by omega)) (by interval_cases n <;> exact hD33 _ (by decide))

private theorem checkedRange (m : ℕ) (f : ℕ → Bool) (h : (List.range m).all f = true) :
    ∀ j < m, f j = true :=
  fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)


set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem support33_checked (n : ℕ) (hn : n ≤ 4) : support33 n := by
  interval_cases n
  · apply checkedRangeFromBatches
    change (List.range 1).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 6).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 23).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 63).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 126).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem solution_after_class_three_checks
    (hW : ∀ i < 16 * n33Coefficients.length, checkWordCoefficients wordsN33 n33Coefficients i = true)
    (hR : ∀ i < 16 * n33PairRows.length, checkPairRepRow (checkBoundedProduct n33Coefficients 40) n33PairRows i = true)
    (hD : ∀ n ≤ 3, ∀ j < rank33 (n + 2), checkSquare33 n j = true) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_numeric_checks ?_ hW ?_ hR ?_ support33_checked ?_ ?_ ?_ hD
  · exact checkedRange _ _ (by decide +kernel)
  · exact checkedRange _ _ (by decide +kernel)
  all_goals
    intro n hn
    interval_cases n <;> exact checkedRange _ _ (by decide +kernel)
end OMA.Mo288986

open OMA.Mo288986

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_288986.main := by
  refine solution_after_class_three_checks ?_ ?_ ?_
  · apply checkedRangeFromBatches
    change (List.range 26).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · apply checkedRangeFromBatches
    change (List.range 26).all (checkBatch _) = true
    simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · intro n hn
    interval_cases n
    · apply checkedRangeFromBatches
      change (List.range 6).all (checkBatch _) = true
      simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · apply checkedRangeFromBatches
      change (List.range 23).all (checkBatch _) = true
      simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · apply checkedRangeFromBatches
      change (List.range 63).all (checkBatch _) = true
      simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
      repeat' apply And.intro
      · unfold checkBatch
        change (List.range 16).all (checkSquare33 2) = true
        simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
          Bool.true_and, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      all_goals decide +kernel
    · apply checkedRangeFromBatches
      change (List.range 126).all (checkBatch _) = true
      simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
      Bool.true_and, Bool.and_true, Bool.and_eq_true]
      repeat' apply And.intro
      · unfold checkBatch
        change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      · unfold checkBatch
        change ([112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127] : List ℕ).all (checkSquare33 3) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        repeat' apply And.intro
        all_goals decide +kernel
      all_goals decide +kernel
