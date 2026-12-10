import OMAStatements.S_mo_314352
import Mathlib

/-!
# Proof of MathOverflow 314352: Artin algebras with `Ω²(S) ≅ τ(S)` for all simple `S` are quasi-Frobenius

Let `A` be an Artin algebra over a commutative Artinian ring `R`, with `E` an injective envelope
of `R / J(R)` and `D = Hom_R(-, E)` the standard duality. Assuming `Ω²(S) ≅ τ(S)` for every
simple left `A`-module `S`, we prove that `A` is weakly symmetric (`soc(P(i)) ≅ S(i)` and
`P(i) ≅ I(i)` for every indecomposable projective `P(i)`), hence left self-injective
(`Module.Injective A A`), i.e., quasi-Frobenius.
-/

namespace OMA_Proof_mo_314352

open OMA.S_mo_314352

universe u

section Helpers

variable {R : Type u} [CommRing R]

lemma length_eq_one_of_isSimpleModule {M : Type u} [AddCommGroup M] [Module R M]
    [IsSimpleModule R M] : Module.length R M = 1 := by
  let s : CompositionSeries (Submodule R M) :=
    { length := 1
      toFun := fun i => if i = 0 then ⊥ else ⊤
      step := fun i => by
        fin_cases i
        have hat : IsAtom (⊤ : Submodule R M) :=
          isSimpleOrder_iff_isAtom_top.mp ((isSimpleModule_iff R M).mp inferInstance)
        change CovBy (⊥ : Submodule R M) ⊤
        exact bot_covBy_iff.mpr hat }
  have h : (1 : ℕ∞) = Module.length R M := by
    simpa [s] using Module.length_compositionSeries s rfl rfl
  exact h.symm

lemma isArtinianRing_of_module_finite [IsArtinianRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] : IsArtinianRing A := by
  have hfin : Module.Finite R A := inferInstance
  have hR : IsArtinian R A := ((IsArtinianRing.tfae (R := R) (M := A)).out 0 2).mp hfin
  rw [IsArtinianRing, isArtinian_iff A A]
  exact Subrelation.wf (fun {I J} (h : I < J) =>
    (Submodule.restrictScalarsEmbedding R A A).strictMono h)
    (InvImage.wf (Submodule.restrictScalars R) ((isArtinian_iff R A).mp hR))

lemma isFiniteLength_R_of_module_finite_A [IsArtinianRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] {M : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [Module.Finite A M] : IsFiniteLength R M := by
  have hfin : Module.Finite R M := Module.Finite.trans A M
  exact ((IsArtinianRing.tfae (R := R) (M := M)).out 0 3).mp hfin

lemma isArtinian_of_isFiniteLength {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : IsArtinian R M :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp h).2

lemma isNoetherian_of_isFiniteLength {M : Type u} [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : IsNoetherian R M :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1

lemma isArtinian_A_of_isArtinian_R {A : Type u} [Ring A] [Algebra R A]
    {M : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (hR : IsArtinian R M) : IsArtinian A M := by
  rw [isArtinian_iff A M]
  exact Subrelation.wf (fun {I J} (h : I < J) =>
    (Submodule.restrictScalarsEmbedding R A M).strictMono h)
    (InvImage.wf (Submodule.restrictScalars R) ((isArtinian_iff R M).mp hR))

lemma isFiniteLength_R_of_module_finite_Aop [IsArtinianRing R] {A : Type u} [Ring A] [Algebra R A]
    [Module.Finite R A] {X : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] : IsFiniteLength R X := by
  have : Module.Finite R Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have : Module.Finite R X := Module.Finite.trans Aᵐᵒᵖ X
  exact ((IsArtinianRing.tfae (R := R) (M := X)).out 0 3).mp this

lemma length_exact_four {M₀ M₁ K Q : Type u} [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup K] [Module R K] [AddCommGroup Q] [Module R Q]
    (i : K →ₗ[R] M₁) (f : M₁ →ₗ[R] M₀) (p : M₀ →ₗ[R] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (h1 : Function.Exact i f) (h2 : Function.Exact f p)
    (hM₀ : Module.length R M₀ ≠ ⊤) (hM₁ : Module.length R M₁ ≠ ⊤)
    (hK : Module.length R K ≠ ⊤) (hQ : Module.length R Q ≠ ⊤) :
    (Module.length R K).toNat + (Module.length R M₀).toNat =
      (Module.length R M₁).toNat + (Module.length R Q).toNat := by
  have heq1 : Module.length R M₁ = Module.length R K + Module.length R (LinearMap.range f) := by
    refine Module.length_eq_add_of_exact i f.rangeRestrict hi f.surjective_rangeRestrict ?_
    rw [LinearMap.exact_iff] at h1 ⊢
    rw [LinearMap.ker_rangeRestrict, h1]
  have heq2 : Module.length R M₀ = Module.length R (LinearMap.range f) + Module.length R Q := by
    refine Module.length_eq_add_of_exact (LinearMap.range f).subtype p
      (Submodule.subtype_injective _) hp ?_
    rw [LinearMap.exact_iff] at h2 ⊢
    rw [Submodule.range_subtype, h2]
  have hrf : Module.length R (LinearMap.range f) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at heq1
    exact hM₁ heq1
  have hsum : Module.length R K + Module.length R M₀ = Module.length R M₁ + Module.length R Q := by
    calc Module.length R K + Module.length R M₀
        = Module.length R K + (Module.length R (LinearMap.range f) + Module.length R Q) := by
            rw [heq2]
      _ = (Module.length R K + Module.length R (LinearMap.range f)) + Module.length R Q := by
            rw [add_assoc]
      _ = Module.length R M₁ + Module.length R Q := by rw [← heq1]
  have h1' : (Module.length R K + Module.length R M₀).toNat =
      (Module.length R K).toNat + (Module.length R M₀).toNat :=
    ENat.toNat_add hK hM₀
  have h2' : (Module.length R M₁ + Module.length R Q).toNat =
      (Module.length R M₁).toNat + (Module.length R Q).toNat :=
    ENat.toNat_add hM₁ hQ
  rw [← h1', ← h2', hsum]

lemma isFiniteLength_pi_of_fintype [IsArtinianRing R] {ι : Type*} [Fintype ι]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, IsFiniteLength R (M i)) : IsFiniteLength R (∀ i, M i) := by
  rw [← Module.length_ne_top_iff, Module.length_pi_of_fintype]
  have hne : ∀ s : Finset ι, ∑ i ∈ s, Module.length R (M i) ≠ ⊤ := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr (hM a), ih⟩
  exact hne Finset.univ

lemma pi_single_mul_same {ι : Type*} [DecidableEq ι] {β : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (β i)]
    (i : ι) (x y : β i) : Pi.single i x * Pi.single i y = Pi.single i (x * y) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma pi_single_mul_of_ne {ι : Type*} [DecidableEq ι] {β : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (β i)]
    {i j : ι} (h : i ≠ j) (x : β i) (y : β j) : Pi.single i x * Pi.single j y = 0 := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [h]
  · simp [hki]

end Helpers

/-! ## Section 1: Standard duality preserves R-length -/

section DualityLength

variable {R E : Type u} [CommRing R] [IsArtinianRing R] [AddCommGroup E] [Module R E]

lemma hom_quot_max_subsingleton_of_ne (m n : Ideal R) [m.IsMaximal] [n.IsMaximal] (hne : m ≠ n) :
    Subsingleton ((R ⧸ m) →ₗ[R] (R ⧸ n)) := by
  refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
  have hcop : IsCoprime m n := Ideal.isCoprime_of_isMaximal hne
  have htop : m ⊔ n = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have h1 : (1 : R) ∈ m ⊔ n := htop.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hkill : ∀ h : (R ⧸ m) →ₗ[R] (R ⧸ n), h x = 0 := fun h => by
    have h1x : (1 : R) • h x = h x := one_smul R (h x)
    rw [← h1x, ← hab, add_smul]
    have ha0 : a • h x = 0 := by
      rw [← map_smul]
      have : a • x = 0 := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk m (a * r) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (m.mul_mem_right r ha)
      rw [this, map_zero]
    have hb0 : b • h x = 0 := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (h x)
      rw [← hr]
      change Ideal.Quotient.mk n (b * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (n.mul_mem_right r hb)
    rw [ha0, hb0, add_zero]
  rw [hkill f, hkill g]

def homQuotMaxSelfEquiv (m : Ideal R) [m.IsMaximal] :
    ((R ⧸ m) →ₗ[R] (R ⧸ m)) ≃ₗ[R] (R ⧸ m) where
  toFun f := f (Ideal.Quotient.mk m 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    { toFun := fun x => x * y
      map_add' := fun x₁ x₂ => add_mul x₁ x₂ y
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk m (r * a) * Ideal.Quotient.mk m b =
          r • (Ideal.Quotient.mk m a * Ideal.Quotient.mk m b)
        rw [Algebra.smul_def, map_mul, mul_assoc]
        rfl }
  left_inv f := LinearMap.ext fun x => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk m r * f (Ideal.Quotient.mk m 1) = f (Ideal.Quotient.mk m r)
    have hr : Ideal.Quotient.mk m r = r • Ideal.Quotient.mk m 1 := by
      change Ideal.Quotient.mk m r = Ideal.Quotient.mk m (r * 1)
      rw [mul_one]
    conv_rhs => rw [hr, map_smul]
    rfl
  right_inv y := by
    change Ideal.Quotient.mk m 1 * y = y
    rw [map_one, one_mul]

lemma length_hom_simple_eq_one (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    {X : Type u} [AddCommGroup X] [Module R X] [IsSimpleModule R X] :
    Module.length R (X →ₗ[R] E) = 1 := by
  obtain ⟨m, hm, ⟨eX⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule R X)
  have e1 : (X →ₗ[R] E) ≃ₗ[R] ((R ⧸ m) →ₗ[R] E) := LinearEquiv.arrowCongr eX (LinearEquiv.refl R E)
  rw [e1.length_eq]
  obtain ⟨_, ι, hι_inj, hι_ess⟩ := hE
  let postι : ((R ⧸ m) →ₗ[R] (R ⧸ Ring.jacobson R)) →ₗ[R] ((R ⧸ m) →ₗ[R] E) :=
    { toFun := fun g => ι.comp g
      map_add' := fun _ _ => LinearMap.ext fun _ => map_add ι _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => map_smul ι _ _ }
  have hpost_inj : Function.Injective postι := fun f g hfg =>
    LinearMap.ext fun x => hι_inj (LinearMap.congr_fun hfg x)
  have hpost_surj : Function.Surjective postι := fun f => by
    have hle : LinearMap.range f ≤ LinearMap.range ι := by
      by_cases hbot : LinearMap.range f = ⊥
      · rw [hbot]; exact bot_le
      · have hker : LinearMap.ker f = ⊥ := by
          have : IsSimpleModule R (R ⧸ m) := by
            rw [isSimpleModule_iff_isCoatom]; exact Ideal.isMaximal_def.mp hm
          rcases (isSimpleModule_iff R (R ⧸ m) |>.mp this).eq_bot_or_eq_top
            (LinearMap.ker f) with hk | hk
          · exact hk
          · exfalso; apply hbot
            rw [Submodule.eq_bot_iff]
            rintro _ ⟨x, rfl⟩
            have : x ∈ LinearMap.ker f := hk.symm ▸ Submodule.mem_top
            exact this
        have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
        have : IsSimpleModule R (R ⧸ m) := by
          rw [isSimpleModule_iff_isCoatom]; exact Ideal.isMaximal_def.mp hm
        have : IsSimpleModule R (LinearMap.range f) :=
          IsSimpleModule.congr (LinearEquiv.ofInjective f hfinj).symm
        have hatom : IsAtom (LinearMap.range f) := isSimpleModule_iff_isAtom.mp this
        have hne : LinearMap.range f ⊓ LinearMap.range ι ≠ ⊥ := hι_ess (LinearMap.range f) hbot
        have heq : LinearMap.range f ⊓ LinearMap.range ι = LinearMap.range f :=
          (hatom.le_iff.mp inf_le_left).resolve_left hne
        exact heq ▸ inf_le_right
    let eι : (R ⧸ Ring.jacobson R) ≃ₗ[R] LinearMap.range ι := LinearEquiv.ofInjective ι hι_inj
    refine ⟨eι.symm.toLinearMap ∘ₗ f.codRestrict (LinearMap.range ι) (fun x => hle ⟨x, rfl⟩),
      LinearMap.ext fun x => ?_⟩
    change ι (eι.symm ⟨f x, hle ⟨x, rfl⟩⟩) = f x
    exact congrArg Subtype.val (eι.apply_symm_apply ⟨f x, hle ⟨x, rfl⟩⟩)
  have e2 : ((R ⧸ m) →ₗ[R] (R ⧸ Ring.jacobson R)) ≃ₗ[R] ((R ⧸ m) →ₗ[R] E) :=
    LinearEquiv.ofBijective postι ⟨hpost_inj, hpost_surj⟩
  rw [← e2.length_eq]
  have hjac : Ring.jacobson R = nilradical R := by
    rw [← Ideal.jacobson_bot, IsArtinianRing.jacobson_eq_radical]; rfl
  let eJ : (R ⧸ Ring.jacobson R) ≃ₗ[R] (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal) :=
    (Ideal.quotientEquivAlgOfEq R hjac).toLinearEquiv.trans
      (IsArtinianRing.quotNilradicalEquivPi R).toLinearEquiv
  let ePi : ((R ⧸ m) →ₗ[R] (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal)) ≃ₗ[R]
      (∀ I : MaximalSpectrum R, (R ⧸ m) →ₗ[R] (R ⧸ I.asIdeal)) :=
    { toFun := fun f I => (LinearMap.proj I).comp f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => LinearMap.pi g
      left_inv := fun f => LinearMap.ext fun x => funext fun _ => rfl
      right_inv := fun g => funext fun I => LinearMap.ext fun x => rfl }
  let e3 : ((R ⧸ m) →ₗ[R] (R ⧸ Ring.jacobson R)) ≃ₗ[R]
      (∀ I : MaximalSpectrum R, (R ⧸ m) →ₗ[R] (R ⧸ I.asIdeal)) :=
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (R ⧸ m)) eJ).trans ePi
  rw [e3.length_eq]
  haveI : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  rw [Module.length_pi_of_fintype]
  let m0 : MaximalSpectrum R := ⟨m, hm⟩
  rw [Finset.sum_eq_single m0]
  · have : IsSimpleModule R (R ⧸ m) := by
      rw [isSimpleModule_iff_isCoatom]; exact Ideal.isMaximal_def.mp hm
    rw [(homQuotMaxSelfEquiv m).length_eq]
    exact length_eq_one_of_isSimpleModule
  · intro I _ hne
    have : I.asIdeal.IsMaximal := I.isMaximal
    have : Subsingleton ((R ⧸ m) →ₗ[R] (R ⧸ I.asIdeal)) :=
      hom_quot_max_subsingleton_of_ne m I.asIdeal (fun h => hne (MaximalSpectrum.ext h.symm))
    exact Module.length_eq_zero
  · intro h; exact (h (Finset.mem_univ m0)).elim

lemma length_hom_eq_length (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    {X : Type u} [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    Module.length R (X →ₗ[R] E) = Module.length R X := by
  have : Module.Injective R E := hE.1
  induction hX with
  | @of_subsingleton M _ _ _ =>
    have : Subsingleton (M →ₗ[R] E) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N _ hN ih =>
    let f : ((M ⧸ N) →ₗ[R] E) →ₗ[R] (M →ₗ[R] E) :=
      { toFun := fun g => g.comp N.mkQ
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    let g : (M →ₗ[R] E) →ₗ[R] (N →ₗ[R] E) :=
      { toFun := fun h => h.comp N.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
    have hf : Function.Injective f := fun a b hab => LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N x
      exact LinearMap.congr_fun hab y
    have hg : Function.Surjective g := fun h => by
      obtain ⟨h', hh'⟩ := Module.Injective.extension_property R E N M N.subtype
        (Submodule.subtype_injective N) h
      exact ⟨h', hh'⟩
    have hex : Function.Exact f g := by
      rw [LinearMap.exact_iff]
      ext h
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have hle : N ≤ LinearMap.ker h := fun x hx => LinearMap.congr_fun h0 ⟨x, hx⟩
        exact ⟨N.liftQ h hle, LinearMap.ext fun _ => rfl⟩
      · rintro ⟨a, rfl⟩
        refine LinearMap.ext fun ⟨x, hx⟩ => ?_
        change a (Submodule.Quotient.mk x) = 0
        rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
    have hlen1 : Module.length R (M →ₗ[R] E) =
        Module.length R ((M ⧸ N) →ₗ[R] E) + Module.length R (N →ₗ[R] E) :=
      Module.length_eq_add_of_exact f g hf hg hex
    have hlen2 : Module.length R M = Module.length R N + Module.length R (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ (Submodule.subtype_injective N)
        (Submodule.mkQ_surjective N)
        (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
    rw [hlen1, hlen2, ih, length_hom_simple_eq_one hE,
      length_eq_one_of_isSimpleModule (M := M ⧸ N), add_comm]

end DualityLength

/-! ## Section 2: Nilpotent idempotent lifting -/

section IdempotentLifting

variable {A : Type u} [Ring A]

private def idemStep (x : A) : A := 3 * x ^ 2 - 2 * x ^ 3

private lemma idemStep_sub (x : A) : idemStep x - x = (1 - 2 * x) * (x ^ 2 - x) := by
  dsimp [idemStep]
  noncomm_ring

private lemma idemStep_sq_sub (x : A) :
    (idemStep x) ^ 2 - idemStep x = (4 * x ^ 2 - 4 * x - 3) * (x ^ 2 - x) * (x ^ 2 - x) := by
  dsimp [idemStep]
  noncomm_ring

private lemma idemStep_preserve_left {u x : A} (h : u * x = x) : u * idemStep x = idemStep x := by
  dsimp [idemStep]
  rw [mul_sub]
  congr 1
  · calc u * (3 * x ^ 2) = 3 * ((u * x) * x) := by noncomm_ring
      _ = 3 * x ^ 2 := by rw [h]; noncomm_ring
  · calc u * (2 * x ^ 3) = 2 * ((u * x) * x ^ 2) := by noncomm_ring
      _ = 2 * x ^ 3 := by rw [h]; noncomm_ring

private lemma idemStep_preserve_right {u x : A} (h : x * u = x) : idemStep x * u = idemStep x := by
  dsimp [idemStep]
  rw [sub_mul, mul_assoc, mul_assoc]
  have h2 : x ^ 2 * u = x ^ 2 := by rw [sq, mul_assoc, h]
  have h3 : x ^ 3 * u = x ^ 3 := by rw [pow_succ, mul_assoc, h]
  rw [h2, h3]

lemma lift_idempotent_with_unit {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : J ^ N = ⊥)
    {u x : A} (hux : u * x = x) (hxu : x * u = x) (hx : x ^ 2 - x ∈ J) :
    ∃ e : A, e * e = e ∧ e - x ∈ J ∧ u * e = e ∧ e * u = e := by
  have hiter : ∀ t : ℕ, (idemStep^[t] x) - x ∈ J ∧ (idemStep^[t] x) ^ 2 - idemStep^[t] x ∈ J ^ (2 ^ t) ∧
      u * (idemStep^[t] x) = idemStep^[t] x ∧ (idemStep^[t] x) * u = idemStep^[t] x := by
    intro t
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, sub_self, pow_zero]
      rw [J.pow_one]
      exact ⟨J.zero_mem, hx, hux, hxu⟩
    | succ t ih =>
      rcases ih with ⟨hsub, hsq, hl, hr⟩
      rw [Function.iterate_succ_apply']
      set y := idemStep^[t] x
      refine ⟨?_, ?_, idemStep_preserve_left hl, idemStep_preserve_right hr⟩
      · have h1 : idemStep y - y ∈ J := by
          rw [idemStep_sub]
          exact J.mul_mem_left _ (Ideal.pow_le_self (by positivity) hsq)
        have h2 : idemStep y - x = (idemStep y - y) + (y - x) := by abel
        rw [h2]
        exact J.add_mem h1 hsub
      · have hpow_add : ∀ a b : ℕ, J ^ (a + b) = J ^ a * J ^ b := fun a b => by
          induction b with
          | zero => rw [add_zero, J.pow_zero, Ideal.one_eq_top, Ideal.mul_top]
          | succ b ih => rw [← add_assoc, J.pow_succ, J.pow_succ, ih, mul_assoc]
        have hpow : J ^ (2 ^ (t + 1)) = J ^ (2 ^ t) * J ^ (2 ^ t) := by
          rw [Nat.pow_succ, Nat.mul_two, hpow_add]
        rw [idemStep_sq_sub, hpow]
        have hmul : ((4 * y ^ 2 - 4 * y - 3) * (y ^ 2 - y)) ∈ J ^ (2 ^ t) :=
          Ideal.mul_mem_left _ _ hsq
        exact Ideal.mul_mem_mul hmul hsq
  refine ⟨idemStep^[N] x, ?_, (hiter N).1, (hiter N).2.2.1, (hiter N).2.2.2⟩
  have hsq : (idemStep^[N] x) ^ 2 - idemStep^[N] x ∈ J ^ (2 ^ N) := (hiter N).2.1
  have hle : J ^ (2 ^ N) ≤ J ^ N := Ideal.pow_le_pow_right (Nat.le_of_lt Nat.lt_two_pow_self)
  have h0 : (idemStep^[N] x) ^ 2 - idemStep^[N] x = 0 := by
    have : (idemStep^[N] x) ^ 2 - idemStep^[N] x ∈ (⊥ : Ideal A) := hN ▸ hle hsq
    exact Ideal.mem_bot.mp this
  rw [sq] at h0
  exact sub_eq_zero.mp h0

lemma lift_orthogonal_idempotents_fin {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : J ^ N = ⊥)
    {M : ℕ} (c : Fin M → A ⧸ J) (hidem : ∀ r, c r * c r = c r)
    (horth : ∀ r s, r ≠ s → c r * c s = 0) (hsum : ∑ r, c r = 1) :
    ∃ e : Fin M → A, (∀ r, e r * e r = e r) ∧ (∀ r s, r ≠ s → e r * e s = 0) ∧
      (∑ r, e r = 1) ∧ (∀ r, Ideal.Quotient.mk J (e r) = c r) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ M),
      ∃ e : Fin k → A, (∀ r, e r * e r = e r) ∧ (∀ r s, r ≠ s → e r * e s = 0) ∧
        (∀ r, Ideal.Quotient.mk J (e r) = c (Fin.castLE hk r)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨e, he_idem, he_orth, he_mk⟩ := ih (Nat.le_of_succ_le hk)
      let u : A := 1 - ∑ r : Fin k, e r
      have hu_orth_r : ∀ r : Fin k, u * e r = 0 := fun r => by
        dsimp [u]
        rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single r]
        · rw [he_idem r, sub_self]
        · intro s _ hne; exact he_orth s r hne
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hu_orth_l : ∀ r : Fin k, e r * u = 0 := fun r => by
        dsimp [u]
        rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_single r]
        · rw [he_idem r, sub_self]
        · intro s _ hne; exact he_orth r s hne.symm
        · intro h; exact (h (Finset.mem_univ r)).elim
      have hu_idem : u * u = u := by
        calc u * u = u * (1 - ∑ r, e r) := rfl
          _ = u - ∑ r, u * e r := by rw [mul_sub, mul_one, Finset.mul_sum]
          _ = u := by simp [hu_orth_r]
      let ck : A ⧸ J := c ⟨k, hk⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ck
      let x : A := u * a * u
      have hux : u * x = x := by dsimp [x]; rw [← mul_assoc, ← mul_assoc, hu_idem]
      have hxu : x * u = x := by dsimp [x]; rw [mul_assoc, hu_idem]
      have hmk_u : Ideal.Quotient.mk J u = 1 - ∑ r : Fin k, c (Fin.castLE (Nat.le_of_succ_le hk) r) := by
        simp [u, map_sub, map_one, map_sum, he_mk]
      have hmk_x : Ideal.Quotient.mk J x = ck := by
        dsimp [x]
        rw [map_mul, map_mul, ha, hmk_u]
        have h1 : (1 - ∑ r : Fin k, c (Fin.castLE (Nat.le_of_succ_le hk) r)) * ck = ck := by
          rw [sub_mul, one_mul, Finset.sum_mul]
          have h0 : ∑ r : Fin k, c (Fin.castLE (Nat.le_of_succ_le hk) r) * ck = 0 :=
            Finset.sum_eq_zero fun r _ => horth _ _ (by
              intro h; exact Nat.ne_of_lt r.isLt (congrArg Fin.val h))
          rw [h0, sub_zero]
        have h2 : ck * (1 - ∑ r : Fin k, c (Fin.castLE (Nat.le_of_succ_le hk) r)) = ck := by
          rw [mul_sub, mul_one, Finset.mul_sum]
          have h0 : ∑ r : Fin k, ck * c (Fin.castLE (Nat.le_of_succ_le hk) r) = 0 :=
            Finset.sum_eq_zero fun r _ => horth _ _ (by
              intro h; exact Nat.ne_of_gt r.isLt (congrArg Fin.val h))
          rw [h0, sub_zero]
        rw [h1, h2]
      have hx_mem : x ^ 2 - x ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sq, map_mul, hmk_x, hidem, sub_self]
      obtain ⟨ek, hek_idem, hek_sub, hek_ul, hek_ur⟩ :=
        lift_idempotent_with_unit hN hux hxu hx_mem
      have hmk_ek : Ideal.Quotient.mk J ek = ck := by
        have : Ideal.Quotient.mk J (ek - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hek_sub
        rw [map_sub, sub_eq_zero] at this
        rw [this, hmk_x]
      let e' : Fin (k + 1) → A := fun r =>
        if hr : r.val < k then e ⟨r.val, hr⟩ else ek
      refine ⟨e', ?_, ?_, ?_⟩
      · intro r
        dsimp [e']
        split_ifs with hr
        · exact he_idem ⟨r.val, hr⟩
        · exact hek_idem
      · intro r s hne
        dsimp [e']
        by_cases hr : r.val < k <;> by_cases hs : s.val < k <;> simp only [hr, hs, ↓reduceDIte]
        · exact he_orth ⟨r.val, hr⟩ ⟨s.val, hs⟩ (fun h => hne (Fin.ext (@congrArg (Fin k) ℕ _ _ Fin.val h)))
        · calc e ⟨r.val, hr⟩ * ek = e ⟨r.val, hr⟩ * (u * ek) := by rw [hek_ul]
            _ = (e ⟨r.val, hr⟩ * u) * ek := by rw [mul_assoc]
            _ = 0 := by rw [hu_orth_l, zero_mul]
        · calc ek * e ⟨s.val, hs⟩ = (ek * u) * e ⟨s.val, hs⟩ := by rw [hek_ur]
            _ = ek * (u * e ⟨s.val, hs⟩) := by rw [mul_assoc]
            _ = 0 := by rw [hu_orth_r, mul_zero]
        · exfalso
          have hrk : r.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp r.isLt) (Nat.not_lt.mp hr)
          have hsk : s.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp s.isLt) (Nat.not_lt.mp hs)
          exact hne (Fin.ext (hrk.trans hsk.symm))
      · intro r
        dsimp [e']
        split_ifs with hr
        · rw [he_mk ⟨r.val, hr⟩]; rfl
        · have hrk : r.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp r.isLt) (Nat.not_lt.mp hr)
          have hfin : Fin.castLE hk r = ⟨k, hk⟩ := Fin.ext hrk
          rw [hfin]; exact hmk_ek
  obtain ⟨e, he_idem, he_orth, he_mk⟩ := hstep M le_rfl
  refine ⟨e, he_idem, he_orth, ?_, fun r => by simpa using he_mk r⟩
  let w : A := 1 - ∑ r, e r
  have hw_orth : ∀ r, w * e r = 0 := fun r => by
    dsimp [w]
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single r]
    · rw [he_idem r, sub_self]
    · intro s _ hne; exact he_orth s r hne
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hw_idem : w * w = w := by
    calc w * w = w * (1 - ∑ r, e r) := rfl
      _ = w - ∑ r, w * e r := by rw [mul_sub, mul_one, Finset.mul_sum]
      _ = w := by simp [hw_orth]
  have hw_pow : ∀ k : ℕ, w ^ (k + 1) = w := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hw_idem]
  have hw_mem : w ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [w, map_sub, map_one, map_sum, he_mk, hsum]
  have hw_zero : w = 0 := by
    have hmem : w ^ (N + 1) ∈ J ^ (N + 1) := Ideal.pow_mem_pow hw_mem (N + 1)
    have hle : J ^ (N + 1) ≤ J ^ N := Ideal.pow_le_pow_right (Nat.le_succ N)
    rw [hw_pow N] at hmem
    exact Ideal.mem_bot.mp (hN ▸ hle hmem)
  exact (sub_eq_zero.mp hw_zero).symm

lemma lift_orthogonal_idempotents {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : J ^ N = ⊥)
    {ι : Type*} [Fintype ι] (c : ι → A ⧸ J) (hidem : ∀ r, c r * c r = c r)
    (horth : ∀ r s, r ≠ s → c r * c s = 0) (hsum : ∑ r, c r = 1) :
    ∃ e : ι → A, (∀ r, e r * e r = e r) ∧ (∀ r s, r ≠ s → e r * e s = 0) ∧
      (∑ r, e r = 1) ∧ (∀ r, Ideal.Quotient.mk J (e r) = c r) := by
  let eqv := Fintype.equivFin ι
  obtain ⟨e0, h1, h2, h3, h4⟩ := lift_orthogonal_idempotents_fin hN
    (fun k => c (eqv.symm k)) (fun k => hidem _)
    (fun r s hne => horth _ _ (fun h => hne (eqv.symm.injective h)))
    (by rw [← hsum]; exact Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl))
  refine ⟨fun r => e0 (eqv r), fun r => h1 _, fun r s hne => h2 _ _ (fun h => hne (eqv.injective h)),
    ?_, fun r => by simpa using h4 (eqv r)⟩
  rw [← h3]
  exact Fintype.sum_equiv eqv _ _ (fun _ => rfl)

lemma exists_idem_iso_elements {J : Ideal A} [J.IsTwoSided] {N : ℕ} (hN : J ^ N = ⊥)
    {e₁ e₂ : A} (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    {u v : A} (huv : Ideal.Quotient.mk J u * Ideal.Quotient.mk J v = Ideal.Quotient.mk J e₁)
    (hvu : Ideal.Quotient.mk J v * Ideal.Quotient.mk J u = Ideal.Quotient.mk J e₂) :
    ∃ x y : A, e₁ * x = x ∧ x * e₂ = x ∧ e₂ * y = y ∧ y * e₁ = y ∧ x * y = e₁ ∧ y * x = e₂ := by
  let x : A := e₁ * u * e₂
  let y₀ : A := e₂ * v * e₁
  have hx1 : e₁ * x = x := by dsimp [x]; rw [← mul_assoc, ← mul_assoc, he₁]
  have hx2 : x * e₂ = x := by dsimp [x]; rw [mul_assoc, he₂]
  have hy1 : e₂ * y₀ = y₀ := by dsimp [y₀]; rw [← mul_assoc, ← mul_assoc, he₂]
  have hy2 : y₀ * e₁ = y₀ := by dsimp [y₀]; rw [mul_assoc, he₁]
  let z : A := e₁ - x * y₀
  have hmk_e1 : Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J e₁ = Ideal.Quotient.mk J e₁ := by
    rw [← map_mul, he₁]
  have hmk_e2 : Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J e₂ = Ideal.Quotient.mk J e₂ := by
    rw [← map_mul, he₂]
  have hmk_xy : Ideal.Quotient.mk J (x * y₀) = Ideal.Quotient.mk J e₁ := by
    dsimp [x, y₀]
    simp only [map_mul]
    calc Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J u * Ideal.Quotient.mk J e₂ *
          (Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J v * Ideal.Quotient.mk J e₁)
        = Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J u *
            ((Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J e₂) * Ideal.Quotient.mk J v) *
            Ideal.Quotient.mk J e₁ := by simp only [mul_assoc]
      _ = Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J u *
            (Ideal.Quotient.mk J v * Ideal.Quotient.mk J u * Ideal.Quotient.mk J v) *
            Ideal.Quotient.mk J e₁ := by rw [hmk_e2, ← hvu]
      _ = Ideal.Quotient.mk J e₁ * (Ideal.Quotient.mk J u * Ideal.Quotient.mk J v) *
            (Ideal.Quotient.mk J u * Ideal.Quotient.mk J v) * Ideal.Quotient.mk J e₁ := by
            simp only [mul_assoc]
      _ = Ideal.Quotient.mk J e₁ := by
            rw [huv, hmk_e1, hmk_e1, hmk_e1]
  have hz_mem : z ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_xy, sub_self]
  have hz_pow : z ^ N = 0 :=
    Ideal.mem_bot.mp (hN ▸ Ideal.pow_mem_pow hz_mem N)
  let w : A := ∑ r ∈ Finset.range N, z ^ r
  have h1zw : (1 - z) * w = 1 := by
    dsimp [w]
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ r ∈ Finset.range N, z * z ^ r = ∑ r ∈ Finset.range N, z ^ (r + 1) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ']
    rw [hshift]
    have htel' : ∀ k : ℕ, (∑ r ∈ Finset.range k, z ^ r) - (∑ r ∈ Finset.range k, z ^ (r + 1)) =
        1 - z ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc (∑ r ∈ Finset.range k, z ^ r + z ^ k) - (∑ r ∈ Finset.range k, z ^ (r + 1) + z ^ (k + 1))
            = ((∑ r ∈ Finset.range k, z ^ r) - (∑ r ∈ Finset.range k, z ^ (r + 1))) +
                z ^ k - z ^ (k + 1) := by abel
          _ = (1 - z ^ k) + z ^ k - z ^ (k + 1) := by rw [ih]
          _ = 1 - z ^ (k + 1) := by abel
    rw [htel' N, hz_pow, sub_zero]
  let y : A := y₀ * w * e₁
  have hxy : x * y = e₁ := by
    have hxy0 : x * y₀ = e₁ * (1 - z) := by
      calc x * y₀ = (e₁ * x) * y₀ := by rw [hx1]
        _ = e₁ * (x * y₀) := by rw [mul_assoc]
        _ = e₁ * (1 - z) := by dsimp [z]; rw [mul_sub, mul_one, mul_sub, he₁]; abel
    calc x * y = (x * y₀) * w * e₁ := by dsimp [y]; simp only [mul_assoc]
      _ = (e₁ * (1 - z)) * w * e₁ := by rw [hxy0]
      _ = e₁ * ((1 - z) * w) * e₁ := by simp only [mul_assoc]
      _ = e₁ := by rw [h1zw, mul_one, he₁]
  have hy_1 : e₂ * y = y := by dsimp [y]; rw [← mul_assoc, ← mul_assoc, hy1]
  have hy_2 : y * e₁ = y := by dsimp [y]; rw [mul_assoc, he₁]
  have hyx_idem : (y * x) * (y * x) = y * x := by
    calc (y * x) * (y * x) = y * (x * y) * x := by simp only [mul_assoc]
      _ = y * e₁ * x := by rw [hxy]
      _ = y * x := by rw [hy_2]
  have hmk_w : Ideal.Quotient.mk J w = 1 := by
    have h1 : Ideal.Quotient.mk J ((1 - z) * w) = 1 := by rw [h1zw, map_one]
    rw [map_mul, map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hz_mem, sub_zero, one_mul] at h1
    exact h1
  have hmk_yx : Ideal.Quotient.mk J (y * x) = Ideal.Quotient.mk J e₂ := by
    dsimp [y, y₀, x]
    simp only [map_mul, hmk_w, mul_one]
    calc Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J v * Ideal.Quotient.mk J e₁ *
          Ideal.Quotient.mk J e₁ * (Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J u * Ideal.Quotient.mk J e₂)
        = Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J v *
            ((Ideal.Quotient.mk J e₁ * Ideal.Quotient.mk J e₁) * Ideal.Quotient.mk J e₁) *
            Ideal.Quotient.mk J u * Ideal.Quotient.mk J e₂ := by simp only [mul_assoc]
      _ = Ideal.Quotient.mk J e₂ * Ideal.Quotient.mk J v *
            (Ideal.Quotient.mk J u * Ideal.Quotient.mk J v) *
            Ideal.Quotient.mk J u * Ideal.Quotient.mk J e₂ := by
            rw [hmk_e1, hmk_e1, ← huv]
      _ = Ideal.Quotient.mk J e₂ * (Ideal.Quotient.mk J v * Ideal.Quotient.mk J u) *
            (Ideal.Quotient.mk J v * Ideal.Quotient.mk J u) * Ideal.Quotient.mk J e₂ := by
            simp only [mul_assoc]
      _ = Ideal.Quotient.mk J e₂ := by
            rw [hvu, hmk_e2, hmk_e2, hmk_e2]
  let d : A := e₂ - y * x
  have hd_idem : d * d = d := by
    dsimp [d]
    have h1 : e₂ * (y * x) = y * x := by rw [← mul_assoc, hy_1]
    have h2 : (y * x) * e₂ = y * x := by rw [mul_assoc, hx2]
    rw [mul_sub, sub_mul, sub_mul, he₂, h1, h2, hyx_idem]
    abel
  have hd_pow : ∀ k : ℕ, d ^ (k + 1) = d := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hd_idem]
  have hd_mem : d ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_yx, sub_self]
  have hd_zero : d = 0 := by
    have hmem : d ^ (N + 1) ∈ J ^ (N + 1) := Ideal.pow_mem_pow hd_mem (N + 1)
    have hle : J ^ (N + 1) ≤ J ^ N := Ideal.pow_le_pow_right (Nat.le_succ N)
    rw [hd_pow N] at hmem
    exact Ideal.mem_bot.mp (hN ▸ hle hmem)
  exact ⟨x, y, hx1, hx2, hy_1, hy_2, hxy, (sub_eq_zero.mp hd_zero).symm⟩

end IdempotentLifting

/-! ## Section 3: Projective covers, Nakayama, and presentation invariance -/

section ProjectiveCovers

lemma isSuperfluous_of_le_jacobson_smul {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]
    {N : ℕ} (hN : (Ring.jacobson A) ^ N = ⊥) {K : Submodule A M}
    (hK : K ≤ Ring.jacobson A • (⊤ : Submodule A M)) : IsSuperfluous K := by
  intro L hLK
  have h1 : (⊤ : Submodule A M) ≤ L ⊔ Ring.jacobson A • (⊤ : Submodule A M) :=
    hLK ▸ sup_le_sup_left hK L
  have hstep : ∀ r : ℕ, (⊤ : Submodule A M) ≤ L ⊔ ((Ring.jacobson A) ^ r) • (⊤ : Submodule A M) := by
    intro r
    induction r with
    | zero =>
      rw [(Ring.jacobson A).pow_zero]
      intro x _
      refine Submodule.mem_sup_right ?_
      rw [← one_smul A x]
      exact Submodule.smul_mem_smul ((Ideal.one_eq_top (R := A)).symm ▸ Submodule.mem_top) Submodule.mem_top
    | succ r ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      calc ((Ring.jacobson A) ^ r) • (⊤ : Submodule A M)
          ≤ ((Ring.jacobson A) ^ r) • (L ⊔ Ring.jacobson A • (⊤ : Submodule A M)) :=
            Submodule.smul_mono le_rfl h1
        _ = ((Ring.jacobson A) ^ r) • L ⊔
            ((Ring.jacobson A) ^ r) • (Ring.jacobson A • (⊤ : Submodule A M)) :=
            Submodule.smul_sup _ _ _
        _ ≤ L ⊔ ((Ring.jacobson A) ^ (r + 1)) • (⊤ : Submodule A M) := by
            refine sup_le_sup Submodule.smul_le_right ?_
            rw [← Submodule.mul_smul, ← (Ring.jacobson A).pow_succ]
  have hfin := hstep N
  rw [hN, Submodule.bot_smul, sup_bot_eq] at hfin
  exact top_unique hfin

lemma projectiveCover_unique {A P P' M : Type u} [Ring A]
    [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] [AddCommGroup M] [Module A M]
    {p : P →ₗ[A] M} {p' : P' →ₗ[A] M} (hp : IsProjectiveCover p) (hp' : IsProjectiveCover p') :
    ∃ g : P ≃ₗ[A] P', p'.comp g.toLinearMap = p := by
  have : Module.Projective A P := hp.1
  have : Module.Projective A P' := hp'.1
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p' p hp'.2.2.1
  have hgsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    apply hp'.2.2.2
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hp.2.2.1 (p' y)
    have hker : y - g x ∈ LinearMap.ker p' := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hg, hx, sub_self]
    have hy : y = g x + (y - g x) := by abel
    rw [hy]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hker
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hgsurj
  have hssurj : Function.Surjective s := by
    rw [← LinearMap.range_eq_top]
    apply hp.2.2.2
    rw [eq_top_iff]
    intro x _
    have hker : x - s (g x) ∈ LinearMap.ker p := by
      have hsg : g (s (g x)) = g x := LinearMap.congr_fun hs (g x)
      rw [LinearMap.mem_ker, ← hg, LinearMap.comp_apply, map_sub, hsg, sub_self, map_zero]
    have hx : x = s (g x) + (x - s (g x)) := by abel
    rw [hx]
    exact Submodule.add_mem_sup ⟨g x, rfl⟩ hker
  have hginj : Function.Injective g := by
    intro x₁ x₂ h
    have h0 : g (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨y, hy⟩ := hssurj (x₁ - x₂)
    have hy0 : y = 0 := by
      have := LinearMap.congr_fun hs y
      rw [LinearMap.comp_apply, LinearMap.id_apply, hy, h0] at this
      exact this.symm
    rw [hy0, map_zero] at hy
    exact sub_eq_zero.mp hy.symm
  exact ⟨LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩, hg⟩

lemma arTranslate_congr_of_square {R A E P₀ P₁ P₀' P₁' : Type u}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup E] [Module R E]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup P₀'] [Module A P₀'] [AddCommGroup P₁'] [Module A P₁']
    (f : P₁ →ₗ[A] P₀) (f' : P₁' →ₗ[A] P₀')
    (g₀ : P₀ ≃ₗ[A] P₀') (g₁ : P₁ ≃ₗ[A] P₁') (hcomm : f'.comp g₁.toLinearMap = g₀.toLinearMap.comp f) :
    Nonempty (LinearMap.ker f ≃ₗ[A] LinearMap.ker f') ∧
    Nonempty (ARTranslate R A E f ≃ₗ[A] ARTranslate R A E f') := by
  have hker : LinearMap.ker f ≃ₗ[A] LinearMap.ker f' :=
    { toFun := fun ⟨x, hx⟩ => ⟨g₁ x, by
        rw [LinearMap.mem_ker] at hx ⊢
        have := LinearMap.congr_fun hcomm x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_zero] at this
        exact this⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      invFun := fun ⟨y, hy⟩ => ⟨g₁.symm y, by
        rw [LinearMap.mem_ker] at hy ⊢
        apply g₀.injective
        have := LinearMap.congr_fun hcomm (g₁.symm y)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
        rw [← this, hy, map_zero]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp }
  let d₁ : LinearDual A P₁' ≃ₗ[Aᵐᵒᵖ] LinearDual A P₁ :=
    { toFun := fun φ => ⟨φ.toLinearMap.comp g₁.toLinearMap⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ψ => ⟨ψ.toLinearMap.comp g₁.symm.toLinearMap⟩
      left_inv := fun ⟨φ⟩ => congrArg LinearDual.mk (by ext y; simp)
      right_inv := fun ⟨ψ⟩ => congrArg LinearDual.mk (by ext x; simp) }
  have hrange : Submodule.map d₁.toLinearMap (LinearMap.range (dualMap f')) =
      LinearMap.range (dualMap f) := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨φ', rfl⟩, rfl⟩
      refine ⟨⟨φ'.toLinearMap.comp g₀.toLinearMap⟩, ?_⟩
      apply congrArg LinearDual.mk
      ext x
      change φ'.toLinearMap (g₀ (f x)) = φ'.toLinearMap (f' (g₁ x))
      have := LinearMap.congr_fun hcomm x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [this]
    · rintro ⟨φ, rfl⟩
      refine ⟨dualMap f' ⟨φ.toLinearMap.comp g₀.symm.toLinearMap⟩, ⟨_, rfl⟩, ?_⟩
      apply congrArg LinearDual.mk
      ext x
      change φ.toLinearMap (g₀.symm (f' (g₁ x))) = φ.toLinearMap (f x)
      have := LinearMap.congr_fun hcomm x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [this, g₀.symm_apply_apply]
  let eTr : Transpose f' ≃ₗ[Aᵐᵒᵖ] Transpose f :=
    Submodule.Quotient.equiv (LinearMap.range (dualMap f')) (LinearMap.range (dualMap f)) d₁ hrange
  have heTr_R : ∀ (r : R) (x : Transpose f'), eTr (r • x) = r • eTr x := fun r x =>
    calc eTr (r • x) = eTr ((r • (1 : Aᵐᵒᵖ)) • x) := by rw [smul_assoc, one_smul]
      _ = (r • (1 : Aᵐᵒᵖ)) • eTr x := eTr.map_smul _ _
      _ = r • eTr x := by rw [smul_assoc, one_smul]
  have heTr_symm_R : ∀ (r : R) (y : Transpose f), eTr.symm (r • y) = r • eTr.symm y := fun r y =>
    calc eTr.symm (r • y) = eTr.symm ((r • (1 : Aᵐᵒᵖ)) • y) := by rw [smul_assoc, one_smul]
      _ = (r • (1 : Aᵐᵒᵖ)) • eTr.symm y := eTr.symm.map_smul _ _
      _ = r • eTr.symm y := by rw [smul_assoc, one_smul]
  let eAR : ARTranslate R A E f ≃ₗ[A] ARTranslate R A E f' :=
    { toFun := fun ψ =>
        ⟨{ toFun := fun x => ψ.toLinearMap (eTr x)
           map_add' := fun x₁ x₂ => by rw [map_add, map_add]
           map_smul' := fun r x => by rw [heTr_R, map_smul]; rfl }⟩
      map_add' := fun _ _ => congrArg MatlisDual.mk (LinearMap.ext fun _ => rfl)
      map_smul' := fun a ψ => congrArg MatlisDual.mk (LinearMap.ext fun x => by
        show ψ.toLinearMap (MulOpposite.op a • eTr x) =
          ψ.toLinearMap (eTr (MulOpposite.op a • x))
        rw [eTr.map_smul])
      invFun := fun ψ' =>
        ⟨{ toFun := fun y => ψ'.toLinearMap (eTr.symm y)
           map_add' := fun y₁ y₂ => by rw [map_add, map_add]
           map_smul' := fun r y => by rw [heTr_symm_R, map_smul]; rfl }⟩
      left_inv := fun ⟨ψ⟩ => congrArg MatlisDual.mk (LinearMap.ext fun y => by
        change ψ (eTr (eTr.symm y)) = ψ y
        rw [eTr.apply_symm_apply])
      right_inv := fun ⟨ψ'⟩ => congrArg MatlisDual.mk (LinearMap.ext fun x => by
        change ψ' (eTr.symm (eTr x)) = ψ' x
        rw [eTr.symm_apply_apply]) }
  exact ⟨⟨hker⟩, ⟨eAR⟩⟩

lemma minimalPresentation_iso_ker_arTranslate {R A E M P₀ P₁ P₀' P₁' : Type u}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup E] [Module R E]
    [AddCommGroup M] [Module A M]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup P₀'] [Module A P₀'] [AddCommGroup P₁'] [Module A P₁']
    {f : P₁ →ₗ[A] P₀} {p : P₀ →ₗ[A] M} {f' : P₁' →ₗ[A] P₀'} {p' : P₀' →ₗ[A] M}
    (h1 : IsMinimalProjectivePresentation f p) (h2 : IsMinimalProjectivePresentation f' p')
    (hiso : Nonempty (LinearMap.ker f' ≃ₗ[A] ARTranslate R A E f')) :
    Nonempty (LinearMap.ker f ≃ₗ[A] ARTranslate R A E f) := by
  obtain ⟨g₀, hg₀⟩ := projectiveCover_unique h1.1 h2.1
  let ftilde : P₁ →ₗ[A] LinearMap.ker p' :=
    (g₀.toLinearMap.comp f).codRestrict (LinearMap.ker p') (fun x => by
      rw [LinearMap.mem_ker]
      have hpg : p' (g₀ (f x)) = p (f x) := LinearMap.congr_fun hg₀ (f x)
      change p' (g₀ (f x)) = 0
      rw [hpg]
      have hx : f x ∈ LinearMap.ker p := h1.2.2.2.1 ▸ ⟨x, rfl⟩
      exact hx)
  let f'tilde : P₁' →ₗ[A] LinearMap.ker p' :=
    f'.codRestrict (LinearMap.ker p') (fun y => h2.2.2.2.1 ▸ ⟨y, rfl⟩)
  have hcov1 : IsProjectiveCover ftilde := by
    refine ⟨h1.2.1, h1.2.2.1, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      have hz' : g₀.symm z ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, ← hg₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
          g₀.apply_symm_apply]
        exact hz
      rw [← h1.2.2.2.1] at hz'
      obtain ⟨x, hx⟩ := hz'
      refine ⟨x, Subtype.ext ?_⟩
      change g₀ (f x) = z
      rw [hx, g₀.apply_symm_apply]
    · have hker : LinearMap.ker ftilde = LinearMap.ker f := by
        ext x
        simp only [LinearMap.mem_ker, ftilde, LinearMap.codRestrict_apply, Subtype.ext_iff,
          Submodule.coe_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff g₀ g₀.injective]
      rw [hker]
      exact h1.2.2.2.2
  have hcov2 : IsProjectiveCover f'tilde := by
    refine ⟨h2.2.1, h2.2.2.1, ?_, ?_⟩
    · rintro ⟨z, hz⟩
      rw [← h2.2.2.2.1] at hz
      obtain ⟨y, hy⟩ := hz
      exact ⟨y, Subtype.ext hy⟩
    · have hker : LinearMap.ker f'tilde = LinearMap.ker f' := by
        ext y
        simp [f'tilde]
      rw [hker]
      exact h2.2.2.2.2
  obtain ⟨g₁, hg₁⟩ := projectiveCover_unique hcov1 hcov2
  have hcomm : f'.comp g₁.toLinearMap = g₀.toLinearMap.comp f := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hg₁ x)
  obtain ⟨⟨ek⟩, ⟨ea⟩⟩ := arTranslate_congr_of_square (R := R) (E := E) f f' g₀ g₁ hcomm
  exact ⟨ek.trans (hiso.some.trans ea.symm)⟩

end ProjectiveCovers

/-! ## Section 4: Idempotent corner functors, socle, duality, and Baer injectivity -/

section CornerFunctors

variable (R : Type u) {A : Type u} [CommRing R] [Ring A] [Algebra R A]

def eSub (e : A) (M : Type u) [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] : Submodule R M where
  carrier := { m : M | e • m = m }
  add_mem' {x y} hx hy := by dsimp at hx hy ⊢; rw [smul_add, hx, hy]
  zero_mem' := smul_zero e
  smul_mem' r {x} hx := by
    dsimp at hx ⊢
    calc e • (r • x) = e • ((algebraMap R A r) • x) := by rw [algebraMap_smul]
      _ = (e * algebraMap R A r) • x := by rw [smul_smul]
      _ = (algebraMap R A r * e) • x := by rw [Algebra.commutes]
      _ = (algebraMap R A r) • (e • x) := by rw [mul_smul]
      _ = r • x := by rw [hx, algebraMap_smul]

def eSubOp (e : A) (X : Type u) [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] : Submodule R X where
  carrier := { x : X | MulOpposite.op e • x = x }
  add_mem' {x y} hx hy := by dsimp at hx hy ⊢; rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  smul_mem' r {x} hx := by
    dsimp at hx ⊢
    calc MulOpposite.op e • (r • x)
        = MulOpposite.op e • ((r • (1 : Aᵐᵒᵖ)) • x) := by rw [smul_assoc, one_smul]
      _ = (MulOpposite.op e * (r • (1 : Aᵐᵒᵖ))) • x := by rw [mul_smul]
      _ = (r • MulOpposite.op e) • x := by
          congr 1; apply MulOpposite.unop_injective; simp [Algebra.smul_def, Algebra.commutes]
      _ = r • (MulOpposite.op e • x) := by rw [smul_assoc]
      _ = r • x := by rw [hx]

def socA (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module A M] : Submodule A M where
  carrier := { m : M | ∀ j ∈ Ring.jacobson A, j • m = 0 }
  add_mem' {x y} hx hy j hj := by rw [smul_add, hx j hj, hy j hj, add_zero]
  zero_mem' j _ := smul_zero j
  smul_mem' a {x} hx j hj := by
    rw [smul_smul]
    exact hx (j * a) (Ideal.IsTwoSided.mul_mem_of_left a hj)

def eSubMap {e : A} {M N : Type u} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (f : M →ₗ[A] N) : eSub R e M →ₗ[R] eSub R e N where
  toFun x := ⟨f x.1, by change e • f x.1 = f x.1; rw [← map_smul, x.2]⟩
  map_add' _ _ := by ext; simp
  map_smul' r x := by
    ext
    change f (r • x.1) = r • f x.1
    rw [← algebraMap_smul A r x.1, map_smul, algebraMap_smul]

lemma eSubMap_injective {e : A} {M N : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {f : M →ₗ[A] N} (hf : Function.Injective f) : Function.Injective (eSubMap R (e := e) f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma eSubMap_surjective {e : A} (he : e * e = e) {M N : Type u} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] {f : M →ₗ[A] N} (hf : Function.Surjective f) :
    Function.Surjective (eSubMap R (e := e) f) := fun ⟨y, hy⟩ => by
  obtain ⟨x, hx⟩ := hf y
  refine ⟨⟨e • x, by change e • (e • x) = e • x; rw [smul_smul, he]⟩, Subtype.ext ?_⟩
  change f (e • x) = y
  rw [map_smul, hx, hy]

lemma eSubMap_exact {e : A} (he : e * e = e) {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module A M₁] [Module R M₁] [IsScalarTower R A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module R M₂] [IsScalarTower R A M₂]
    [AddCommGroup M₃] [Module A M₃] [Module R M₃] [IsScalarTower R A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hex : Function.Exact f g) :
    Function.Exact (eSubMap R (e := e) f) (eSubMap R (e := e) g) := by
  intro ⟨y, hy⟩
  constructor
  · intro h0
    have hgy : g y = 0 := congrArg Subtype.val h0
    obtain ⟨x, hx⟩ := (hex y).mp hgy
    refine ⟨⟨e • x, by change e • (e • x) = e • x; rw [smul_smul, he]⟩, Subtype.ext ?_⟩
    change f (e • x) = y
    rw [map_smul, hx, hy]
  · rintro ⟨⟨x, _⟩, hfx⟩
    apply Subtype.ext
    change g y = 0
    have : f x = y := congrArg Subtype.val hfx
    rw [← this]
    exact (hex (f x)).mpr ⟨x, rfl⟩

def eSubCongr {e : A} {M N : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (eqv : M ≃ₗ[A] N) : eSub R e M ≃ₗ[R] eSub R e N where
  toLinearMap := eSubMap R (e := e) eqv.toLinearMap
  invFun y := ⟨eqv.symm y.1, by change e • eqv.symm y.1 = eqv.symm y.1; rw [← map_smul, y.2]⟩
  left_inv x := Subtype.ext (eqv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (eqv.apply_symm_apply y.1)

lemma eSubCongr_length_eq {e : A} {M N : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (eqv : M ≃ₗ[A] N) :
    Module.length R (eSub R e M) = Module.length R (eSub R e N) :=
  (eSubCongr R (e := e) eqv).length_eq

lemma eSubSocCongr_length_eq {e : A} {M N : Type u} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (eqv : M ≃ₗ[A] N) :
    Module.length R (eSub R e (socA A M)) = Module.length R (eSub R e (socA A N)) := by
  let eSoc : eSub R e (socA A M) ≃ₗ[R] eSub R e (socA A N) :=
    { toFun := fun ⟨⟨x, hx⟩, hxe⟩ =>
        ⟨⟨eqv x, fun j hj => by rw [← map_smul, hx j hj, map_zero]⟩,
         Subtype.ext (by
           show e • eqv x = eqv x
           rw [← map_smul]
           exact congrArg eqv (congrArg Subtype.val hxe))⟩
      map_add' := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext (map_add eqv _ _))
      map_smul' := fun r ⟨⟨x, _⟩, _⟩ => Subtype.ext (Subtype.ext (by
        show eqv (r • x) = r • eqv x
        rw [← algebraMap_smul A r x, ← algebraMap_smul A r (eqv x), map_smul]))
      invFun := fun ⟨⟨y, hy⟩, hye⟩ =>
        ⟨⟨eqv.symm y, fun j hj => by rw [← map_smul, hy j hj, map_zero]⟩,
         Subtype.ext (by
           show e • eqv.symm y = eqv.symm y
           rw [← map_smul]
           exact congrArg eqv.symm (congrArg Subtype.val hye))⟩
      left_inv := fun ⟨⟨x, _⟩, _⟩ => Subtype.ext (Subtype.ext (eqv.symm_apply_apply x))
      right_inv := fun ⟨⟨y, _⟩, _⟩ => Subtype.ext (Subtype.ext (eqv.apply_symm_apply y)) }
  exact eSoc.length_eq

def eSocFlat (e : A) (M : Type u) [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] : Submodule R M where
  carrier := { m : M | (∀ j ∈ Ring.jacobson A, j • m = 0) ∧ e • m = m }
  add_mem' {x y} hx hy := ⟨fun j hj => by rw [smul_add, hx.1 j hj, hy.1 j hj, add_zero],
    by rw [smul_add, hx.2, hy.2]⟩
  zero_mem' := ⟨fun j _ => smul_zero j, smul_zero e⟩
  smul_mem' r {x} hx := by
    refine ⟨fun j hj => ?_, ?_⟩
    · calc j • (r • x) = j • ((algebraMap R A r) • x) := by rw [algebraMap_smul]
        _ = (j * algebraMap R A r) • x := by rw [smul_smul]
        _ = (algebraMap R A r * j) • x := by rw [Algebra.commutes]
        _ = (algebraMap R A r) • (j • x) := by rw [← smul_smul]
        _ = 0 := by rw [hx.1 j hj, smul_zero]
    · calc e • (r • x) = e • ((algebraMap R A r) • x) := by rw [algebraMap_smul]
        _ = (e * algebraMap R A r) • x := by rw [smul_smul]
        _ = (algebraMap R A r * e) • x := by rw [Algebra.commutes]
        _ = (algebraMap R A r) • (e • x) := by rw [← smul_smul]
        _ = r • x := by rw [hx.2, algebraMap_smul]

def eSocFlatEquiv (e : A) (M : Type u) [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] : eSocFlat R e M ≃ₗ[R] eSub R e (socA A M) where
  toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun y => ⟨y.1.1, y.1.2, congrArg Subtype.val y.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

lemma submodule_linearEquiv_length_eq {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : Submodule R M} {q : Submodule R N}
    (e : p ≃ₗ[R] q) :
    Module.length R p = Module.length R q :=
  e.length_eq

lemma length_le_of_linearMap_ker_range {M N K : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]
    (f : M →ₗ[R] N) (eK : LinearMap.ker f ≃ₗ[R] K) :
    Module.length R K ≤ Module.length R M ∧
      Module.length R M ≤ Module.length R K + Module.length R N := by
  have hex : Module.length R M =
      Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _) f.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  rw [eK.length_eq] at hex
  have hr : Module.length R (LinearMap.range f) ≤ Module.length R N :=
    Module.length_le_of_injective (LinearMap.range f).subtype (Submodule.subtype_injective _)
  exact ⟨hex ▸ le_self_add, hex ▸ add_le_add le_rfl hr⟩

def eSubOpMap {e : A} {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module R Y]
    [IsScalarTower R Aᵐᵒᵖ Y] (f : X →ₗ[Aᵐᵒᵖ] Y) : eSubOp R e X →ₗ[R] eSubOp R e Y where
  toFun x := ⟨f x.1, by change MulOpposite.op e • f x.1 = f x.1; rw [← map_smul, x.2]⟩
  map_add' _ _ := by ext; simp
  map_smul' r x := Subtype.ext <|
    calc f (r • x.1) = f ((r • (1 : Aᵐᵒᵖ)) • x.1) := by rw [smul_assoc, one_smul]
      _ = (r • (1 : Aᵐᵒᵖ)) • f x.1 := f.map_smul _ _
      _ = r • f x.1 := by rw [smul_assoc, one_smul]

lemma eSubOpMap_injective {e : A} {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X]
    [IsScalarTower R Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module R Y]
    [IsScalarTower R Aᵐᵒᵖ Y] {f : X →ₗ[Aᵐᵒᵖ] Y} (hf : Function.Injective f) :
    Function.Injective (eSubOpMap R (e := e) f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

lemma eSubOpMap_surjective {e : A} (he : e * e = e) {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X]
    [Module R X] [IsScalarTower R Aᵐᵒᵖ X] [AddCommGroup Y] [Module Aᵐᵒᵖ Y] [Module R Y]
    [IsScalarTower R Aᵐᵒᵖ Y] {f : X →ₗ[Aᵐᵒᵖ] Y} (hf : Function.Surjective f) :
    Function.Surjective (eSubOpMap R (e := e) f) := fun ⟨y, hy⟩ => by
  obtain ⟨x, hx⟩ := hf y
  refine ⟨⟨MulOpposite.op e • x, by
    change MulOpposite.op e • (MulOpposite.op e • x) = MulOpposite.op e • x
    rw [smul_smul, ← MulOpposite.op_mul, he]⟩, Subtype.ext ?_⟩
  change f (MulOpposite.op e • x) = y
  rw [map_smul, hx, hy]

lemma eSubOpMap_exact {e : A} (he : e * e = e) {X₁ X₂ X₃ : Type u}
    [AddCommGroup X₁] [Module Aᵐᵒᵖ X₁] [Module R X₁] [IsScalarTower R Aᵐᵒᵖ X₁]
    [AddCommGroup X₂] [Module Aᵐᵒᵖ X₂] [Module R X₂] [IsScalarTower R Aᵐᵒᵖ X₂]
    [AddCommGroup X₃] [Module Aᵐᵒᵖ X₃] [Module R X₃] [IsScalarTower R Aᵐᵒᵖ X₃]
    {f : X₁ →ₗ[Aᵐᵒᵖ] X₂} {g : X₂ →ₗ[Aᵐᵒᵖ] X₃} (hex : Function.Exact f g) :
    Function.Exact (eSubOpMap R (e := e) f) (eSubOpMap R (e := e) g) := by
  intro ⟨y, hy⟩
  constructor
  · intro h0
    have hgy : g y = 0 := congrArg Subtype.val h0
    obtain ⟨x, hx⟩ := (hex y).mp hgy
    refine ⟨⟨MulOpposite.op e • x, by
      change MulOpposite.op e • (MulOpposite.op e • x) = MulOpposite.op e • x
      rw [smul_smul, ← MulOpposite.op_mul, he]⟩, Subtype.ext ?_⟩
    change f (MulOpposite.op e • x) = y
    rw [map_smul, hx, hy]
  · rintro ⟨⟨x, _⟩, hfx⟩
    apply Subtype.ext
    change g y = 0
    have : f x = y := congrArg Subtype.val hfx
    rw [← this]
    exact (hex (f x)).mpr ⟨x, rfl⟩

def instModuleRMatlisDual {E X : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X] [IsScalarTower R Aᵐᵒᵖ X] :
    Module R (MatlisDual R A E X) :=
  Module.compHom (MatlisDual R A E X) (algebraMap R A)

lemma instIsScalarTowerRMatlisDual {E X : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X] [IsScalarTower R Aᵐᵒᵖ X] :
    @IsScalarTower R A (MatlisDual R A E X) _ _ (instModuleRMatlisDual R).toSMul := by
  let _ : Module R (MatlisDual R A E X) := instModuleRMatlisDual R
  exact ⟨fun r a ψ => by
    show (r • a) • ψ = (algebraMap R A r) • (a • ψ)
    rw [Algebra.smul_def, mul_smul]⟩

lemma matlisDual_rsmul_apply {E X : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X] [IsScalarTower R Aᵐᵒᵖ X]
    (r : R) (ψ : MatlisDual R A E X) (x : X) :
    (@HSMul.hSMul R (MatlisDual R A E X) (MatlisDual R A E X)
      (@instHSMul R (MatlisDual R A E X) (instModuleRMatlisDual R).toSMul) r ψ).toLinearMap x =
      r • ψ.toLinearMap x := by
  change ψ.toLinearMap (MulOpposite.op (algebraMap R A r) • x) = r • ψ.toLinearMap x
  have h : MulOpposite.op (algebraMap R A r) • x = r • x := by
    calc MulOpposite.op (algebraMap R A r) • x
        = (r • (1 : Aᵐᵒᵖ)) • x := by
          congr 1; apply MulOpposite.unop_injective; simp [Algebra.smul_def]
      _ = r • x := by rw [smul_assoc, one_smul]
  rw [h, map_smul]

def eSubMatlisDualEquiv {E X : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X] [IsScalarTower R Aᵐᵒᵖ X]
    {e : A} (he : e * e = e) :
    letI : Module R (MatlisDual R A E X) := instModuleRMatlisDual R
    letI : IsScalarTower R A (MatlisDual R A E X) := instIsScalarTowerRMatlisDual R
    eSub R e (MatlisDual R A E X) ≃ₗ[R] (eSubOp R e X →ₗ[R] E) := by
  letI : Module R (MatlisDual R A E X) := instModuleRMatlisDual R
  letI : IsScalarTower R A (MatlisDual R A E X) := instIsScalarTowerRMatlisDual R
  refine
    { toFun := fun ψ => ψ.1.toLinearMap.comp (eSubOp R e X).subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun r ψ => by
        ext x
        exact matlisDual_rsmul_apply R r ψ.1 x.1
      invFun := fun φ =>
        ⟨⟨{ toFun := fun x => φ ⟨MulOpposite.op e • x, by
              change MulOpposite.op e • (MulOpposite.op e • x) = MulOpposite.op e • x
              rw [smul_smul, ← MulOpposite.op_mul, he]⟩
            map_add' := fun x y => by
              rw [← map_add]; congr 1; apply Subtype.ext; exact smul_add _ x y
            map_smul' := fun r x => by
              change φ ⟨MulOpposite.op e • (r • x), _⟩ = r • φ ⟨MulOpposite.op e • x, _⟩
              rw [← map_smul]; congr 1; apply Subtype.ext
              change MulOpposite.op e • (r • x) = r • (MulOpposite.op e • x)
              calc MulOpposite.op e • (r • x)
                  = MulOpposite.op e • ((r • (1 : Aᵐᵒᵖ)) • x) := by rw [smul_assoc, one_smul]
                _ = (MulOpposite.op e * (r • (1 : Aᵐᵒᵖ))) • x := by rw [mul_smul]
                _ = (r • MulOpposite.op e) • x := by
                    congr 1; apply MulOpposite.unop_injective; simp [Algebra.smul_def, Algebra.commutes]
                _ = r • (MulOpposite.op e • x) := by rw [smul_assoc] }⟩,
         by
          apply congrArg MatlisDual.mk
          ext x
          change φ ⟨MulOpposite.op e • (MulOpposite.op e • x), _⟩ = φ ⟨MulOpposite.op e • x, _⟩
          congr 1; apply Subtype.ext
          change MulOpposite.op e • (MulOpposite.op e • x) = MulOpposite.op e • x
          rw [smul_smul, ← MulOpposite.op_mul, he]⟩
      left_inv := fun ⟨ψ, hψ⟩ => by
        apply Subtype.ext
        apply congrArg MatlisDual.mk
        ext x
        change ψ.toLinearMap (MulOpposite.op e • x) = ψ.toLinearMap x
        have h := congrArg (fun ξ : MatlisDual R A E X => ξ.toLinearMap x) hψ
        exact h
      right_inv := fun φ => by
        ext ⟨x, hx⟩
        change φ ⟨MulOpposite.op e • x, _⟩ = φ ⟨x, hx⟩
        congr 1; exact Subtype.ext hx }

def matlisDualToHomEquiv {E X : Type u} [AddCommGroup E] [Module R E]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module R X] [IsScalarTower R Aᵐᵒᵖ X] :
    letI : Module R (MatlisDual R A E X) := instModuleRMatlisDual R
    MatlisDual R A E X ≃ₗ[R] (X →ₗ[R] E) := by
  letI : Module R (MatlisDual R A E X) := instModuleRMatlisDual R
  exact
    { toFun := fun ψ => ψ.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun r ψ => LinearMap.ext fun x => matlisDual_rsmul_apply R r ψ x
      invFun := fun f => ⟨f⟩
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }

lemma injective_matlisDual_linearDual_self {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] : Module.Injective A (MatlisDual R A E (LinearDual A A)) := by
  apply Module.Baer.injective
  intro I g
  let idA : LinearDual A A := ⟨LinearMap.id⟩
  let g₀ : I →ₗ[R] E :=
    { toFun := fun x => (g x).toLinearMap idA
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by
        have h1 : g (r • x) = (algebraMap R A r) • g x := by
          rw [← algebraMap_smul A r x, map_smul]
        rw [h1]
        change (g x).toLinearMap (MulOpposite.op (algebraMap R A r) • idA) =
          r • (g x).toLinearMap idA
        have h2 : MulOpposite.op (algebraMap R A r) • idA = r • idA :=
          congrArg LinearDual.mk (LinearMap.ext fun a => by
            change a * algebraMap R A r = algebraMap R A r * a
            exact (Algebra.commutes r a).symm)
        rw [h2, map_smul] }
  obtain ⟨h₀, hh₀⟩ := Module.Injective.extension_property R E I A
    (I.restrictScalars R).subtype (Submodule.subtype_injective _) g₀
  let g' : A →ₗ[A] MatlisDual R A E (LinearDual A A) :=
    { toFun := fun a =>
        ⟨{ toFun := fun φ => h₀ (φ.toLinearMap 1 * a)
           map_add' := fun φ₁ φ₂ => by
             change h₀ ((φ₁.toLinearMap 1 + φ₂.toLinearMap 1) * a) = _
             rw [add_mul, map_add]
           map_smul' := fun r φ => by
             change h₀ ((algebraMap R A r * φ.toLinearMap 1) * a) = r • h₀ (φ.toLinearMap 1 * a)
             rw [mul_assoc, ← Algebra.smul_def, map_smul] }⟩
      map_add' := fun a b => congrArg MatlisDual.mk (LinearMap.ext fun φ => by
        change h₀ (φ.toLinearMap 1 * (a + b)) = h₀ (φ.toLinearMap 1 * a) + h₀ (φ.toLinearMap 1 * b)
        rw [mul_add, map_add])
      map_smul' := fun b a => congrArg MatlisDual.mk (LinearMap.ext fun φ => by
        change h₀ (φ.toLinearMap 1 * (b * a)) = h₀ ((φ.toLinearMap 1 * b) * a)
        rw [mul_assoc]) }
  refine ⟨g', fun x hx => ?_⟩
  apply congrArg MatlisDual.mk
  ext φ
  have hφ : φ = MulOpposite.op (φ.toLinearMap 1) • idA := by
    cases φ with
    | mk f =>
      refine congrArg LinearDual.mk (LinearMap.ext fun a => ?_)
      change f a = a * f 1
      have : f a = f (a • 1) := by rw [smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
  calc (g' x).toLinearMap φ
      = h₀ (φ.toLinearMap 1 * x) := rfl
    _ = g₀ ⟨φ.toLinearMap 1 * x, I.mul_mem_left (φ.toLinearMap 1) hx⟩ :=
        LinearMap.congr_fun hh₀ ⟨φ.toLinearMap 1 * x, I.mul_mem_left (φ.toLinearMap 1) hx⟩
    _ = (g ((φ.toLinearMap 1) • ⟨x, hx⟩)).toLinearMap idA := rfl
    _ = ((φ.toLinearMap 1) • g ⟨x, hx⟩).toLinearMap idA := by rw [map_smul]
    _ = (g ⟨x, hx⟩).toLinearMap (MulOpposite.op (φ.toLinearMap 1) • idA) := rfl
    _ = (g ⟨x, hx⟩).toLinearMap φ := by rw [← hφ]

lemma injective_of_retract {A M N : Type u} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Injective A M] (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : r.comp i = LinearMap.id) :
    Module.Injective A N := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := Module.Injective.extension_property A M X Y f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  calc r (h (f x)) = r ((h.comp f) x) := rfl
    _ = r (i (g x)) := by rw [hh]; rfl
    _ = (r.comp i) (g x) := rfl
    _ = g x := by rw [hri]; rfl

end CornerFunctors

/-! ## Section 5: Pure integer matrix proof that `R = I` -/

section MatrixCombinatorics

lemma matrix_R_eq_id {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (Ctilde Q Rmat : Fin n → Fin n → ℕ)
    (heq : ∀ k i, ∑ j : Fin n, ((Ctilde k j : ℤ) - Ctilde j k) *
        ((Q j i : ℤ) - if j = i then 1 else 0) =
      ((Rmat i k : ℤ) - if i = k then 1 else 0) * (d i : ℤ))
    (hineq1 : ∀ k i, Q k i ≤ ∑ j : Fin n, Rmat k j * Q j i)
    (hineq2 : ∀ k i, ∑ j : Fin n, Rmat k j * Q j i ≤ Q k i + Rmat k i)
    (hQpos : ∀ k i, 0 < Q k i → 0 < Ctilde k i)
    (hreach : ∀ S : Finset (Fin n), (∀ k ∉ S, ∀ j ∈ S, Q k j = 0) →
      ∀ k ∉ S, ∀ j ∈ S, Ctilde k j = 0 ∧ Rmat k j = 0) :
    ∀ k i, Rmat k i = if k = i then 1 else 0 := by
  let N : Fin n → Fin n → ℤ := fun k i => (Rmat k i : ℤ) - if k = i then 1 else 0
  let Smat : Fin n → Fin n → ℤ := fun k i => (Ctilde k i : ℤ) - Ctilde i k
  let Qi : Fin n → Fin n → ℤ := fun j i => (Q j i : ℤ) - if j = i then 1 else 0
  have hSskew : ∀ a b, Smat a b = -Smat b a := fun a b => by dsimp [Smat]; ring
  let M : Fin n → Fin n → ℤ := fun k i => (d k : ℤ) * ∑ j : Fin n, N k j * Qi j i
  have hMform : ∀ k i, M k i = -∑ j : Fin n, ∑ a : Fin n, Qi a k * Smat a j * Qi j i := fun k i => by
    dsimp [M]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (d k : ℤ) * N k j = ∑ a : Fin n, Smat j a * Qi a k := by
      rw [mul_comm]; exact (heq j k).symm
    calc (d k : ℤ) * (N k j * Qi j i) = ((d k : ℤ) * N k j) * Qi j i := by ring
      _ = (∑ a : Fin n, Smat j a * Qi a k) * Qi j i := by rw [h1]
      _ = ∑ a : Fin n, Smat j a * Qi a k * Qi j i := Finset.sum_mul _ _ _
      _ = -∑ a : Fin n, Qi a k * Smat a j * Qi j i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hSskew j a]; ring
  have hMskew : ∀ k i, M k i + M i k = 0 := fun k i => by
    rw [hMform k i, hMform i k]
    rw [Finset.sum_comm (f := fun j a => Qi a i * Smat a j * Qi j k)]
    rw [← neg_add, neg_eq_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hSskew j a]; ring
  have hexpand : ∀ k i, ∑ j : Fin n, N k j * Qi j i =
      (∑ j : Fin n, (Rmat k j : ℤ) * (Q j i : ℤ)) - (Q k i : ℤ) - (Rmat k i : ℤ) +
        if k = i then 1 else 0 := fun k i => by
    have hterm : ∀ j : Fin n, N k j * Qi j i =
        (Rmat k j : ℤ) * (Q j i : ℤ) - (if k = j then (Q j i : ℤ) else 0) -
          (if j = i then (Rmat k j : ℤ) else 0) + (if k = j ∧ j = i then 1 else 0) := fun j => by
      dsimp [N, Qi]
      by_cases h1 : k = j <;> by_cases h2 : j = i
      · subst h1; subst h2; simp; ring
      · subst h1; simp [h2]; ring
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ j : Fin n, (if k = j then (Q j i : ℤ) else 0) = Q k i := by simp
    have s2 : ∑ j : Fin n, (if j = i then (Rmat k j : ℤ) else 0) = Rmat k i := by simp
    have s3 : ∑ j : Fin n, (if k = j ∧ j = i then (1 : ℤ) else 0) = if k = i then 1 else 0 := by
      by_cases hki : k = i
      · subst hki
        have : ∀ j : Fin n, (if k = j ∧ j = k then (1 : ℤ) else 0) = if k = j then 1 else 0 :=
          fun j => by by_cases h : k = j <;> simp [h, eq_comm]
        simp [this]
      · simp only [hki, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exact (hki (h.1.trans h.2)).elim
        · rfl
    rw [s1, s2, s3]
  have hMii : ∀ i, M i i = 0 := fun i => by
    have h := hMskew i i
    linarith
  have hNdiag : ∀ i, 0 ≤ N i i := fun i => by
    have h0 : ∑ j : Fin n, N i j * Qi j i = 0 := by
      have hm := hMii i
      dsimp [M] at hm
      have hdi : (d i : ℤ) ≠ 0 := by exact_mod_cast (hd i).ne'
      exact (mul_eq_zero.mp hm).resolve_left hdi
    rw [hexpand i i, if_pos rfl] at h0
    have h1 : (Q i i : ℤ) ≤ ∑ j : Fin n, (Rmat i j : ℤ) * (Q j i : ℤ) := by
      exact_mod_cast hineq1 i i
    dsimp [N]
    rw [if_pos rfl]
    linarith
  have hNnonneg : ∀ k i, 0 ≤ N k i := fun k i => by
    by_cases hki : k = i
    · subst hki; exact hNdiag k
    · dsimp [N]; rw [if_neg hki, sub_zero]; exact Nat.cast_nonneg _
  have hMne_le : ∀ k i, k ≠ i → M k i ≤ 0 := fun k i hne => by
    dsimp [M]
    rw [hexpand k i, if_neg hne, add_zero]
    have h2 : ∑ j : Fin n, (Rmat k j : ℤ) * (Q j i : ℤ) ≤ (Q k i : ℤ) + (Rmat k i : ℤ) := by
      exact_mod_cast hineq2 k i
    have hdk : (0 : ℤ) ≤ d k := Nat.cast_nonneg _
    exact mul_nonpos_of_nonneg_of_nonpos hdk (by linarith)
  have hMzero : ∀ k i, M k i = 0 := fun k i => by
    by_cases hki : k = i
    · subst hki; exact hMii k
    · have h1 := hMne_le k i hki
      have h2 := hMne_le i k (Ne.symm hki)
      have h3 := hMskew k i
      linarith
  have hNQ : ∀ k i, ∑ j : Fin n, N k j * (Q j i : ℤ) = N k i := fun k i => by
    have hm := hMzero k i
    dsimp [M] at hm
    have hdk : (d k : ℤ) ≠ 0 := by exact_mod_cast (hd k).ne'
    have h0 : ∑ j : Fin n, N k j * Qi j i = 0 := (mul_eq_zero.mp hm).resolve_left hdk
    have hsplit : ∑ j : Fin n, N k j * Qi j i =
        (∑ j : Fin n, N k j * (Q j i : ℤ)) - N k i := by
      dsimp [Qi]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      have : ∀ j : Fin n, N k j * (if j = i then (1 : ℤ) else 0) = if j = i then N k j else 0 :=
        fun j => by split_ifs <;> simp
      simp [this]
    rw [hsplit] at h0
    linarith
  suffices hNzero : ∀ k i, N k i = 0 by
    intro k i
    have h := hNzero k i
    dsimp [N] at h
    by_cases hki : k = i
    · rw [if_pos hki] at h ⊢; omega
    · rw [if_neg hki] at h ⊢; omega
  by_contra hnot
  push_neg at hnot
  obtain ⟨k₀, i₀, hNne⟩ := hnot
  let u : Fin n → ℤ := fun i => ∑ k : Fin n, N k i
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i => Finset.sum_nonneg fun k _ => hNnonneg k i
  have huQ : ∀ i, ∑ j : Fin n, u j * (Q j i : ℤ) = u i := fun i => by
    calc ∑ j : Fin n, u j * (Q j i : ℤ)
        = ∑ j : Fin n, ∑ k : Fin n, N k j * (Q j i : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ k : Fin n, ∑ j : Fin n, N k j * (Q j i : ℤ) := Finset.sum_comm
      _ = ∑ k : Fin n, N k i := Finset.sum_congr rfl fun k _ => hNQ k i
      _ = u i := rfl
  let Jset : Finset (Fin n) := Finset.univ.filter fun i => 0 < u i
  have hJne : Jset.Nonempty := by
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hpos : 0 < N k₀ i₀ := lt_of_le_of_ne (hNnonneg k₀ i₀) (Ne.symm hNne)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ => hNnonneg k i₀) (Finset.mem_univ k₀))
  have hu_zero_of_not_mem : ∀ i ∉ Jset, u i = 0 := fun i hi => by
    have hle : ¬ 0 < u i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    linarith [hu_nonneg i]
  have hQ_out : ∀ k ∈ Jset, ∀ i ∉ Jset, Q k i = 0 := fun k hk i hi => by
    have h0 : ∑ j : Fin n, u j * (Q j i : ℤ) = 0 := by
      rw [huQ i, hu_zero_of_not_mem i hi]
    have hterm : u k * (Q k i : ℤ) = 0 := by
      have hge : ∀ j ∈ Finset.univ, 0 ≤ u j * (Q j i : ℤ) := fun j _ =>
        mul_nonneg (hu_nonneg j) (Nat.cast_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp h0 k (Finset.mem_univ k)
    have huk : u k ≠ 0 := ne_of_gt (Finset.mem_filter.mp hk).2
    have hq0 : (Q k i : ℤ) = 0 := (mul_eq_zero.mp hterm).resolve_left huk
    exact_mod_cast hq0
  have hC_out : ∀ k ∈ Jset, ∀ i ∉ Jset, Ctilde k i = 0 := by
    have h := hreach Jsetᶜ (fun k hk j hj => hQ_out k (by simpa using hk) j (by simpa using hj))
    intro k hk i hi
    exact (h k (by simpa using hk) i (by simpa using hi)).1
  obtain ⟨imin, himin_mem, himin_le⟩ := Jset.exists_min_image u hJne
  let m₀ : ℤ := u imin
  have hm₀_pos : 0 < m₀ := (Finset.mem_filter.mp himin_mem).2
  let Jmin : Finset (Fin n) := Jset.filter fun j => u j = m₀
  have hJmin_ne : Jmin.Nonempty := ⟨imin, Finset.mem_filter.mpr ⟨himin_mem, rfl⟩⟩
  have huniq_pred : ∀ i ∈ Jmin, ∃ j ∈ Jmin, Q j i = 1 ∧ ∀ k ∈ Jset, k ≠ j → Q k i = 0 := by
    intro i hi
    have hi_J : i ∈ Jset := (Finset.mem_filter.mp hi).1
    have hui : u i = m₀ := (Finset.mem_filter.mp hi).2
    have hsumJ : ∑ j ∈ Jset, u j * (Q j i : ℤ) = m₀ := by
      rw [← hui, ← huQ i]
      refine Finset.sum_subset (Finset.subset_univ Jset) fun j _ hj => ?_
      rw [hu_zero_of_not_mem j hj, zero_mul]
    have hge : m₀ * (∑ j ∈ Jset, (Q j i : ℤ)) ≤ m₀ := by
      calc m₀ * (∑ j ∈ Jset, (Q j i : ℤ))
          = ∑ j ∈ Jset, m₀ * (Q j i : ℤ) := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Jset, u j * (Q j i : ℤ) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (himin_le j hj) (Nat.cast_nonneg _)
        _ = m₀ := hsumJ
    have hsumQ_le : ∑ j ∈ Jset, (Q j i : ℤ) ≤ 1 := by nlinarith
    have hsumQ_ne0 : ∑ j ∈ Jset, (Q j i : ℤ) ≠ 0 := by
      intro hz
      have hQ0 : ∀ j ∈ Jset, (Q j i : ℤ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Nat.cast_nonneg _).mp hz
      have : m₀ = 0 := by
        rw [← hsumJ]
        exact Finset.sum_eq_zero fun j hj => by rw [hQ0 j hj, mul_zero]
      linarith
    have hsumQ_eq1 : ∑ j ∈ Jset, (Q j i : ℤ) = 1 := by
      have hnonneg : 0 ≤ ∑ j ∈ Jset, (Q j i : ℤ) :=
        Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
      omega
    have hexj : ∃ j ∈ Jset, Q j i ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ j ∈ Jset, (Q j i : ℤ) = 0 := Finset.sum_eq_zero fun j hj => by simp [hall j hj]
      omega
    obtain ⟨j, hj_J, hj_ne0⟩ := hexj
    have hQji_ge1 : (1 : ℤ) ≤ Q j i := by omega
    have hQji_le1 : (Q j i : ℤ) ≤ 1 := by
      rw [← hsumQ_eq1]
      exact Finset.single_le_sum (f := fun k => (Q k i : ℤ)) (fun k _ => Nat.cast_nonneg _) hj_J
    have hQji_eq1 : Q j i = 1 := by omega
    have hothers : ∀ k ∈ Jset, k ≠ j → Q k i = 0 := fun k hk hne => by
      have hsum_rest : ∑ r ∈ Jset.erase j, (Q r i : ℤ) = 0 := by
        have hadd := Finset.add_sum_erase Jset (fun r => (Q r i : ℤ)) hj_J
        rw [hsumQ_eq1, hQji_eq1] at hadd
        omega
      have hk_er : k ∈ Jset.erase j := Finset.mem_erase.mpr ⟨hne, hk⟩
      have h0 : (Q k i : ℤ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Nat.cast_nonneg _).mp hsum_rest k hk_er
      exact_mod_cast h0
    have huj : u j = m₀ := by
      rw [← hsumJ, Finset.sum_eq_single j]
      · rw [hQji_eq1]; simp
      · intro k hk hne; rw [hothers k hk hne]; simp
      · intro h; exact (h hj_J).elim
    exact ⟨j, Finset.mem_filter.mpr ⟨hj_J, huj⟩, hQji_eq1, hothers⟩
  classical
  let σ : Fin n → Fin n := fun i =>
    if hi : i ∈ Jmin then (huniq_pred i hi).choose else i
  have hσ_mem : ∀ i ∈ Jmin, σ i ∈ Jmin := fun i hi => by
    dsimp [σ]; rw [dif_pos hi]; exact (huniq_pred i hi).choose_spec.1
  have hσ_one : ∀ i ∈ Jmin, Q (σ i) i = 1 := fun i hi => by
    dsimp [σ]; rw [dif_pos hi]; exact (huniq_pred i hi).choose_spec.2.1
  have hσ_zero : ∀ i ∈ Jmin, ∀ k ∈ Jset, k ≠ σ i → Q k i = 0 := fun i hi => by
    dsimp [σ]; rw [dif_pos hi]; exact (huniq_pred i hi).choose_spec.2.2
  obtain ⟨a, b, hne_ab, hab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => σ^[t] imin)
  have hab_lt : ∃ a' b' : ℕ, a' < b' ∧ σ^[a'] imin = σ^[b'] imin := by
    rcases lt_or_gt_of_ne hne_ab with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  obtain ⟨a', b', hlt, heq_ab⟩ := hab_lt
  let p : ℕ := b' - a'
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hlt
  let x₀ : Fin n := σ^[a'] imin
  have hiter_Jmin : ∀ t : ℕ, σ^[t] imin ∈ Jmin := fun t => by
    induction t with
    | zero => exact Finset.mem_filter.mpr ⟨himin_mem, rfl⟩
    | succ t ih => rw [Function.iterate_succ_apply']; exact hσ_mem _ ih
  have hx₀_mem : x₀ ∈ Jmin := hiter_Jmin a'
  have hσ_per : σ^[p] x₀ = x₀ := by
    dsimp [x₀, p]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact heq_ab.symm
  let C₀ : Finset (Fin n) := (Finset.range p).image fun r => σ^[r] x₀
  have hC₀_ne : C₀.Nonempty := ⟨x₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp_pos, rfl⟩⟩
  have hC₀_sub_Jmin : C₀ ⊆ Jmin := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    dsimp [x₀]
    rw [← Function.iterate_add_apply]
    exact hiter_Jmin (r + a')
  have hC₀_sub_Jset : C₀ ⊆ Jset := fun y hy => (Finset.mem_filter.mp (hC₀_sub_Jmin hy)).1
  have hσ_img : C₀.image σ = C₀ := by
    ext y
    simp only [Finset.mem_image, C₀]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [Finset.mem_range] at hr
      by_cases hr1 : r + 1 < p
      · exact ⟨r + 1, Finset.mem_range.mpr hr1, Function.iterate_succ_apply' σ r x₀⟩
      · have hrp : r + 1 = p := Nat.le_antisymm hr (Nat.not_lt.mp hr1)
        refine ⟨0, Finset.mem_range.mpr hp_pos, ?_⟩
        calc σ^[0] x₀ = x₀ := rfl
          _ = σ^[p] x₀ := hσ_per.symm
          _ = σ^[r + 1] x₀ := by rw [hrp]
          _ = σ (σ^[r] x₀) := Function.iterate_succ_apply' σ r x₀
    · rintro ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      cases r with
      | zero =>
        refine ⟨σ^[p - 1] x₀, ⟨p - 1, Finset.mem_range.mpr (Nat.sub_lt hp_pos Nat.one_pos), rfl⟩, ?_⟩
        show σ (σ^[p - 1] x₀) = σ^[0] x₀
        rw [← Function.iterate_succ_apply' σ (p - 1) x₀, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hp_pos, hσ_per, Function.iterate_zero_apply]
      | succ r =>
        exact ⟨σ^[r] x₀, ⟨r, Finset.mem_range.mpr (Nat.lt_of_succ_lt hr), rfl⟩,
          (Function.iterate_succ_apply' σ r x₀).symm⟩
  have hσ_inj_C₀ : Set.InjOn σ (C₀ : Set (Fin n)) := by
    have hcard : (C₀.image σ).card = C₀.card := congrArg Finset.card hσ_img
    exact Finset.injOn_of_card_image_eq hcard
  have hsum_Qi_J : ∀ j ∈ Jset, ∑ s ∈ C₀, Qi j s = 0 := fun j hj => by
    dsimp [Qi]
    rw [Finset.sum_sub_distrib]
    by_cases hjC : j ∈ C₀
    · have hex : ∃ s₀ ∈ C₀, σ s₀ = j := by
        rw [← hσ_img] at hjC
        exact Finset.mem_image.mp hjC
      obtain ⟨s₀, hs₀_C, hs₀_eq⟩ := hex
      have h1 : ∑ s ∈ C₀, (Q j s : ℤ) = 1 := by
        rw [Finset.sum_eq_single s₀]
        · rw [← hs₀_eq, hσ_one s₀ (hC₀_sub_Jmin hs₀_C)]; norm_num
        · intro s hs hne
          have hne' : j ≠ σ s := fun h => hne (hσ_inj_C₀ hs hs₀_C (h.symm.trans hs₀_eq.symm))
          rw [hσ_zero s (hC₀_sub_Jmin hs) j hj hne']; norm_num
        · intro h; exact (h hs₀_C).elim
      have h2 : ∑ s ∈ C₀, (if j = s then (1 : ℤ) else 0) = 1 := by simp [hjC]
      rw [h1, h2, sub_self]
    · have h1 : ∑ s ∈ C₀, (Q j s : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne' : j ≠ σ s := by
          intro h
          have : σ s ∈ C₀ := by rw [← hσ_img]; exact Finset.mem_image_of_mem σ hs
          exact hjC (h ▸ this)
        rw [hσ_zero s (hC₀_sub_Jmin hs) j hj hne']; norm_num
      have h2 : ∑ s ∈ C₀, (if j = s then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : j ≠ s := fun h => hjC (h ▸ hs)
        rw [if_neg hne]
      rw [h1, h2, sub_self]
  have hsum_Qi_out : ∀ j ∉ Jset, ∑ s ∈ C₀, Qi j s = ∑ s ∈ C₀, (Q j s : ℤ) := fun j hj => by
    refine Finset.sum_congr rfl fun s hs => ?_
    dsimp [Qi]
    have hne : j ≠ s := fun h => hj (h ▸ hC₀_sub_Jset hs)
    rw [if_neg hne, sub_zero]
  have hmain_eq : ∀ i ∈ Jset,
      ∑ s ∈ C₀, N s i * (d s : ℤ) =
        -∑ j ∈ Jsetᶜ, (Ctilde j i : ℤ) * (∑ s ∈ C₀, (Q j s : ℤ)) := fun i hi => by
    have h1 : ∑ s ∈ C₀, N s i * (d s : ℤ) = ∑ j : Fin n, Smat i j * (∑ s ∈ C₀, Qi j s) := by
      calc ∑ s ∈ C₀, N s i * (d s : ℤ)
          = ∑ s ∈ C₀, ∑ j : Fin n, Smat i j * Qi j s :=
            Finset.sum_congr rfl fun s _ => (heq i s).symm
        _ = ∑ j : Fin n, ∑ s ∈ C₀, Smat i j * Qi j s := Finset.sum_comm
        _ = ∑ j : Fin n, Smat i j * (∑ s ∈ C₀, Qi j s) :=
            Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [h1, ← Finset.sum_add_sum_compl Jset]
    have hJ0 : ∑ j ∈ Jset, Smat i j * (∑ s ∈ C₀, Qi j s) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hsum_Qi_J j hj, mul_zero]
    rw [hJ0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_not : j ∉ Jset := Finset.mem_compl.mp hj
    rw [hsum_Qi_out j hj_not]
    dsimp [Smat]
    rw [hC_out i hi j hj_not]
    ring
  have hN_C₀_zero : ∀ s ∈ C₀, ∀ i ∈ Jset, N s i = 0 := fun s hs i hi => by
    have heqi := hmain_eq i hi
    have hlhs : 0 ≤ ∑ r ∈ C₀, N r i * (d r : ℤ) :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hNnonneg r i) (Nat.cast_nonneg _)
    have hrhs : 0 ≤ ∑ j ∈ Jsetᶜ, (Ctilde j i : ℤ) * (∑ r ∈ C₀, (Q j r : ℤ)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _)
    have hsum0 : ∑ r ∈ C₀, N r i * (d r : ℤ) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      mul_nonneg (hNnonneg r i) (Nat.cast_nonneg _)).mp hsum0 s hs
    have hds : (d s : ℤ) ≠ 0 := by exact_mod_cast (hd s).ne'
    exact (mul_eq_zero.mp hterm).resolve_right hds
  have hQ_C₀_zero : ∀ j ∉ C₀, ∀ i ∈ C₀, Q j i = 0 := fun j hj i hi => by
    by_cases hjJ : j ∈ Jset
    · have hne : j ≠ σ i := by
        intro h
        have : σ i ∈ C₀ := by rw [← hσ_img]; exact Finset.mem_image_of_mem σ hi
        exact hj (h ▸ this)
      exact hσ_zero i (hC₀_sub_Jmin hi) j hjJ hne
    · have hiJ : i ∈ Jset := hC₀_sub_Jset hi
      have heqi := hmain_eq i hiJ
      have hlhs : 0 ≤ ∑ r ∈ C₀, N r i * (d r : ℤ) :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hNnonneg r i) (Nat.cast_nonneg _)
      have hrhs : 0 ≤ ∑ k ∈ Jsetᶜ, (Ctilde k i : ℤ) * (∑ r ∈ C₀, (Q k r : ℤ)) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _)
      have hsum0 : ∑ k ∈ Jsetᶜ, (Ctilde k i : ℤ) * (∑ r ∈ C₀, (Q k r : ℤ)) = 0 := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun r _ => Nat.cast_nonneg _)).mp hsum0 j (Finset.mem_compl.mpr hjJ)
      by_contra hQne
      have hQgt : 0 < Q j i := Nat.pos_of_ne_zero hQne
      have hCgt : (0 : ℤ) < Ctilde j i := by exact_mod_cast hQpos j i hQgt
      have hSge : (Q j i : ℤ) ≤ ∑ r ∈ C₀, (Q j r : ℤ) :=
        Finset.single_le_sum (fun r _ => Nat.cast_nonneg _) hi
      have hSgt : (0 : ℤ) < ∑ r ∈ C₀, (Q j r : ℤ) := lt_of_lt_of_le (by exact_mod_cast hQgt) hSge
      have hprod : (0 : ℤ) < (Ctilde j i : ℤ) * ∑ r ∈ C₀, (Q j r : ℤ) := mul_pos hCgt hSgt
      linarith
  have hR_out_C₀ : ∀ j ∉ C₀, ∀ i ∈ C₀, Rmat j i = 0 := fun j hj i hi =>
    (hreach C₀ hQ_C₀_zero j hj i hi).2
  obtain ⟨y, hyC⟩ := hC₀_ne
  have hyJ : y ∈ Jset := hC₀_sub_Jset hyC
  have huy0 : u y = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjC : j ∈ C₀
    · exact hN_C₀_zero j hjC y hyJ
    · have hne : j ≠ y := fun h => hjC (h ▸ hyC)
      dsimp [N]
      rw [if_neg hne, sub_zero, hR_out_C₀ j hjC y hyC]
      rfl
  have huy_pos : 0 < u y := (Finset.mem_filter.mp hyJ).2
  linarith

end MatrixCombinatorics

/-! ## Section 6: Modular Artin algebra setup, presentations, and self-injectivity -/

section ArtinSetupSection

structure ArtinSetup (R A : Type u) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] where
  N : ℕ
  hJN : (Ring.jacobson A) ^ N = ⊥
  n : ℕ
  D : Fin n → Type u
  hDiv : ∀ i, DivisionRing (D i)
  m : Fin n → ℕ
  hm_pos : ∀ i, 0 < m i
  eWA : (A ⧸ Ring.jacobson A) ≃+* (∀ i : Fin n, Matrix (Fin (m i)) (Fin (m i)) (D i))
  eLift : (Σ i : Fin n, Fin (m i)) → A
  heLift_idem : ∀ p, eLift p * eLift p = eLift p
  heLift_orth : ∀ p q, p ≠ q → eLift p * eLift q = 0
  heLift_sum : ∑ p, eLift p = 1
  heLift_mk : ∀ p, Ideal.Quotient.mk (Ring.jacobson A) (eLift p) =
    eWA.symm (Pi.single p.1 (Matrix.single p.2 p.2 1))
  isoX : ∀ i : Fin n, Fin (m i) → A
  isoY : ∀ i : Fin n, Fin (m i) → A
  hiso_1 : ∀ i t, eLift ⟨i, ⟨0, hm_pos i⟩⟩ * isoX i t = isoX i t
  hiso_2 : ∀ i t, isoX i t * eLift ⟨i, t⟩ = isoX i t
  hiso_3 : ∀ i t, eLift ⟨i, t⟩ * isoY i t = isoY i t
  hiso_4 : ∀ i t, isoY i t * eLift ⟨i, ⟨0, hm_pos i⟩⟩ = isoY i t
  hiso_5 : ∀ i t, isoX i t * isoY i t = eLift ⟨i, ⟨0, hm_pos i⟩⟩
  hiso_6 : ∀ i t, isoY i t * isoX i t = eLift ⟨i, t⟩

namespace ArtinSetup

variable {R A : Type u} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A]

noncomputable def build (R A : Type u) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] : Nonempty (ArtinSetup R A) := by
  haveI : IsArtinianRing A := isArtinianRing_of_module_finite (R := R) (A := A)
  haveI : IsSemiprimaryRing A := inferInstance
  set J : Ideal A := Ring.jacobson A
  obtain ⟨N, hJN⟩ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, D, m, hDiv, hm, ⟨eWA⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (A ⧸ J)
  letI : ∀ i, DivisionRing (D i) := hDiv
  have hm_pos : ∀ i : Fin n, 0 < m i := fun i => Nat.pos_of_ne_zero (hm i).out
  let c : (Σ i : Fin n, Fin (m i)) → A ⧸ J :=
    fun p => eWA.symm (Pi.single p.1 (Matrix.single p.2 p.2 1))
  have hc_idem : ∀ p, c p * c p = c p := fun p => by
    dsimp [c]
    rw [← map_mul, pi_single_mul_same, Matrix.single_mul_single_same, mul_one]
  have hc_orth : ∀ p q, p ≠ q → c p * c q = 0 := fun p q hne => by
    dsimp [c]
    rw [← map_mul]
    by_cases h1 : p.1 = q.1
    · cases p with
      | mk i t =>
        cases q with
        | mk i' s =>
          dsimp at h1; subst h1
          have h2 : t ≠ s := fun h => hne (by subst h; rfl)
          rw [pi_single_mul_same]
          have hzero : Matrix.single t t (1 : D i) * Matrix.single s s 1 = 0 := by
            ext a b
            simp only [Matrix.mul_apply, Matrix.single, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases htj : t = j
            · have hsj : s ≠ j := fun h => h2 (htj.trans h.symm)
              simp [hsj]
            · simp [htj]
          dsimp
          rw [hzero, Pi.single_zero, map_zero]
    · rw [pi_single_mul_of_ne h1, map_zero]
  have hc_sum : ∑ p : (Σ i : Fin n, Fin (m i)), c p = 1 := by
    apply eWA.injective
    rw [map_sum, map_one]
    ext i r s
    simp only [c, eWA.apply_symm_apply, Finset.sum_apply, Pi.one_apply, Matrix.sum_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs; simp [Matrix.single]
        · simp [Matrix.single, hrs]
      · intro t _ hne; simp [Matrix.single, hne]
      · intro h; exact (h (Finset.mem_univ r)).elim
    · intro j _ hne
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ i)).elim
  obtain ⟨eLift, heLift_idem, heLift_orth, heLift_sum, heLift_mk⟩ :=
    lift_orthogonal_idempotents hJN c hc_idem hc_orth hc_sum
  have hIsoElem : ∀ (i : Fin n) (t : Fin (m i)),
      ∃ x y : A, eLift ⟨i, ⟨0, hm_pos i⟩⟩ * x = x ∧ x * eLift ⟨i, t⟩ = x ∧
        eLift ⟨i, t⟩ * y = y ∧ y * eLift ⟨i, ⟨0, hm_pos i⟩⟩ = y ∧
        x * y = eLift ⟨i, ⟨0, hm_pos i⟩⟩ ∧ y * x = eLift ⟨i, t⟩ := fun i t => by
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
      (eWA.symm (Pi.single i (Matrix.single ⟨0, hm_pos i⟩ t 1)))
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective
      (eWA.symm (Pi.single i (Matrix.single t ⟨0, hm_pos i⟩ 1)))
    refine exists_idem_iso_elements hJN (heLift_idem ⟨i, ⟨0, hm_pos i⟩⟩)
      (heLift_idem ⟨i, t⟩) (u := u) (v := v) ?_ ?_
    · rw [hu, hv, heLift_mk ⟨i, ⟨0, hm_pos i⟩⟩, ← map_mul, pi_single_mul_same,
        Matrix.single_mul_single_same, mul_one]
    · rw [hu, hv, heLift_mk ⟨i, t⟩, ← map_mul, pi_single_mul_same,
        Matrix.single_mul_single_same, mul_one]
  exact ⟨{
    N := N, hJN := hJN, n := n, D := D, hDiv := hDiv, m := m, hm_pos := hm_pos, eWA := eWA,
    eLift := eLift, heLift_idem := heLift_idem, heLift_orth := heLift_orth,
    heLift_sum := heLift_sum, heLift_mk := heLift_mk,
    isoX := fun i t => (hIsoElem i t).choose,
    isoY := fun i t => (hIsoElem i t).choose_spec.choose,
    hiso_1 := fun i t => (hIsoElem i t).choose_spec.choose_spec.1,
    hiso_2 := fun i t => (hIsoElem i t).choose_spec.choose_spec.2.1,
    hiso_3 := fun i t => (hIsoElem i t).choose_spec.choose_spec.2.2.1,
    hiso_4 := fun i t => (hIsoElem i t).choose_spec.choose_spec.2.2.2.1,
    hiso_5 := fun i t => (hIsoElem i t).choose_spec.choose_spec.2.2.2.2.1,
    hiso_6 := fun i t => (hIsoElem i t).choose_spec.choose_spec.2.2.2.2.2 }⟩

variable (s : ArtinSetup R A)

def idx0 (i : Fin s.n) : Fin (s.m i) := ⟨0, s.hm_pos i⟩

def c (p : Σ i : Fin s.n, Fin (s.m i)) : A ⧸ Ring.jacobson A :=
  letI := s.hDiv
  s.eWA.symm (Pi.single p.1 (Matrix.single p.2 p.2 1))

def e (i : Fin s.n) : A := s.eLift ⟨i, s.idx0 i⟩

lemma c_idem (p : Σ i : Fin s.n, Fin (s.m i)) : s.c p * s.c p = s.c p := by
  letI := s.hDiv
  dsimp [c]
  rw [← map_mul, pi_single_mul_same, Matrix.single_mul_single_same, mul_one]

lemma e_idem (i : Fin s.n) : s.e i * s.e i = s.e i := s.heLift_idem ⟨i, s.idx0 i⟩

lemma e_mk (i : Fin s.n) : Ideal.Quotient.mk (Ring.jacobson A) (s.e i) = s.c ⟨i, s.idx0 i⟩ :=
  s.heLift_mk ⟨i, s.idx0 i⟩

def P (i : Fin s.n) : Submodule A A where
  carrier := { a : A | a * s.e i = a }
  add_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [add_mul, ha, hb]
  zero_mem' := zero_mul (s.e i)
  smul_mem' a {b} hb := by change a * b * s.e i = a * b; rw [mul_assoc, hb]

lemma P_proj (i : Fin s.n) : Module.Projective A (s.P i) := by
  let r : A →ₗ[A] s.P i :=
    { toFun := fun a => ⟨a * s.e i, by change a * s.e i * s.e i = a * s.e i; rw [mul_assoc, s.e_idem i]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b (s.e i))
      map_smul' := fun a b => Subtype.ext (mul_assoc a b (s.e i)) }
  have hri : r.comp (s.P i).subtype = LinearMap.id :=
    LinearMap.ext fun ⟨a, ha⟩ => Subtype.ext ha
  exact Module.Projective.of_split (s.P i).subtype r hri

lemma P_fin (i : Fin s.n) : Module.Finite A (s.P i) := by
  let r : A →ₗ[A] s.P i :=
    { toFun := fun a => ⟨a * s.e i, by change a * s.e i * s.e i = a * s.e i; rw [mul_assoc, s.e_idem i]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b (s.e i))
      map_smul' := fun a b => Subtype.ext (mul_assoc a b (s.e i)) }
  exact Module.Finite.of_surjective r (fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩)

def eDecomp : A ≃ₗ[A] (∀ i : Fin s.n, Fin (s.m i) → s.P i) where
  toFun a i t := ⟨a * s.isoY i t, by
    change a * s.isoY i t * s.e i = a * s.isoY i t
    rw [mul_assoc]; exact congrArg (a * ·) (s.hiso_4 i t)⟩
  map_add' a b := by ext i t; exact add_mul a b _
  map_smul' a b := by ext i t; exact mul_assoc a b _
  invFun f := ∑ i : Fin s.n, ∑ t : Fin (s.m i), (f i t : A) * s.isoX i t
  left_inv a := by
    dsimp
    calc ∑ i : Fin s.n, ∑ t : Fin (s.m i), (a * s.isoY i t) * s.isoX i t
        = ∑ i : Fin s.n, ∑ t : Fin (s.m i), a * s.eLift ⟨i, t⟩ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
          rw [mul_assoc, s.hiso_6 i t]
      _ = a * ∑ p : (Σ i : Fin s.n, Fin (s.m i)), s.eLift p := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = a := by rw [s.heLift_sum, mul_one]
  right_inv f := by
    ext i t
    dsimp
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Finset.sum_mul, Finset.sum_eq_single t]
      · rw [mul_assoc, s.hiso_5 i t]; exact (f i t).2
      · intro r _ hne
        calc (f i r : A) * s.isoX i r * s.isoY i t
            = (f i r : A) * (s.isoX i r * s.eLift ⟨i, r⟩) * (s.eLift ⟨i, t⟩ * s.isoY i t) := by
              rw [s.hiso_2 i r, s.hiso_3 i t]
          _ = (f i r : A) * s.isoX i r * (s.eLift ⟨i, r⟩ * s.eLift ⟨i, t⟩) * s.isoY i t := by
              simp only [mul_assoc]
          _ = 0 := by rw [s.heLift_orth ⟨i, r⟩ ⟨i, t⟩ (fun h => hne (by cases h; rfl)), mul_zero, zero_mul]
      · intro h; exact (h (Finset.mem_univ t)).elim
    · intro j _ hne
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      calc (f j r : A) * s.isoX j r * s.isoY i t
          = (f j r : A) * (s.isoX j r * s.eLift ⟨j, r⟩) * (s.eLift ⟨i, t⟩ * s.isoY i t) := by
            rw [s.hiso_2 j r, s.hiso_3 i t]
        _ = (f j r : A) * s.isoX j r * (s.eLift ⟨j, r⟩ * s.eLift ⟨i, t⟩) * s.isoY i t := by
            simp only [mul_assoc]
        _ = 0 := by rw [s.heLift_orth ⟨j, r⟩ ⟨i, t⟩ (fun h => hne (congrArg Sigma.fst h)), mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ i)).elim

def JP (i : Fin s.n) : Submodule A (s.P i) where
  carrier := { x : s.P i | (x : A) ∈ Ring.jacobson A }
  add_mem' {x y} hx hy := (Ring.jacobson A).add_mem hx hy
  zero_mem' := (Ring.jacobson A).zero_mem
  smul_mem' a {x} hx := (Ring.jacobson A).mul_mem_left a hx

lemma JP_eq_Jtop (i : Fin s.n) : s.JP i = Ring.jacobson A • (⊤ : Submodule A (s.P i)) := by
  apply le_antisymm
  · intro ⟨a, ha⟩ hmem
    have h1 : (⟨a, ha⟩ : s.P i) = a • ⟨s.e i, s.e_idem i⟩ := Subtype.ext ha.symm
    rw [h1]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  · rw [Submodule.smul_le]
    intro j hj ⟨a, _⟩ _
    exact (Ring.jacobson A).mul_mem_right a hj

abbrev S (i : Fin s.n) : Type u := s.P i ⧸ s.JP i

lemma S_simple (i : Fin s.n) : IsSimpleModule A (s.S i) := by
  letI := s.hDiv
  set J := Ring.jacobson A
  let π : A →+* A ⧸ J := Ideal.Quotient.mk J
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  have hne0 : (Submodule.Quotient.mk ⟨s.e i, s.e_idem i⟩ : s.S i) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    have h1 : π (s.e i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h0
    rw [s.e_mk i] at h1
    have h2 := congrFun (congrFun (congrFun (congrArg s.eWA h1) i) (s.idx0 i)) (s.idx0 i)
    simp [c, Matrix.single] at h2
  refine ⟨⟨⟨Submodule.Quotient.mk ⟨s.e i, s.e_idem i⟩, 0, hne0⟩⟩, fun x hx y => ?_⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective (s.JP i) x
  obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective (s.JP i) y
  have ha_notJ : a ∉ J := fun h => hx ((Submodule.Quotient.mk_eq_zero (s.JP i)).mpr h)
  have hπa : π a ≠ 0 := fun h => ha_notJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hπa_blk : ∀ (j : Fin s.n) (r k : Fin (s.m j)), s.eWA (π a) j r k ≠ 0 → j = i := fun j r k hne => by
    by_contra hj
    have hmul : π a = π a * s.c ⟨i, s.idx0 i⟩ := by rw [← s.e_mk i, ← map_mul, ha]
    have hval := congrFun (congrFun (congrFun (congrArg s.eWA hmul) j) r) k
    simp only [map_mul, c, s.eWA.apply_symm_apply, Pi.mul_apply, Pi.single_eq_of_ne hj,
      Matrix.mul_zero, Matrix.zero_apply] at hval
    exact hne hval
  have hπa_col : ∀ (r k : Fin (s.m i)), s.eWA (π a) i r k ≠ 0 → k = s.idx0 i := fun r k hne => by
    by_contra hk
    have hmul : π a = π a * s.c ⟨i, s.idx0 i⟩ := by rw [← s.e_mk i, ← map_mul, ha]
    have hval := congrFun (congrFun (congrFun (congrArg s.eWA hmul) i) r) k
    simp only [map_mul, c, s.eWA.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same,
      Matrix.mul_apply] at hval
    apply hne
    rw [hval]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hk' : s.idx0 i ≠ k := Ne.symm hk
    simp [Matrix.single, hk']
  have hex_r : ∃ r : Fin (s.m i), s.eWA (π a) i r (s.idx0 i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hπa
    apply s.eWA.injective
    rw [map_zero]
    ext j r k
    by_contra hne
    have hj : j = i := hπa_blk j r k hne
    subst hj
    have hk : k = s.idx0 j := hπa_col r k hne
    subst hk
    exact hne (hall r)
  obtain ⟨r₀, hr₀⟩ := hex_r
  let Mmat : ∀ j : Fin s.n, Matrix (Fin (s.m j)) (Fin (s.m j)) (s.D j) :=
    Pi.single i (Matrix.of fun r k =>
      if k = r₀ then s.eWA (π b) i r (s.idx0 i) * (s.eWA (π a) i r₀ (s.idx0 i))⁻¹ else 0)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (s.eWA.symm Mmat)
  refine ⟨w, ?_⟩
  change (Submodule.Quotient.mk ⟨w * a, _⟩ : s.S i) = Submodule.Quotient.mk ⟨b, hb⟩
  rw [Submodule.Quotient.eq]
  change w * a - b ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw, sub_eq_zero]
  apply s.eWA.injective
  rw [map_mul, s.eWA.apply_symm_apply]
  ext j r k
  simp only [Pi.mul_apply, Mmat]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Matrix.mul_apply, Finset.sum_eq_single r₀]
    · simp only [Matrix.of_apply, ↓reduceIte]
      by_cases hk : k = s.idx0 j
      · subst hk; rw [mul_assoc, inv_mul_cancel₀ hr₀, mul_one]
      · have hb0 : s.eWA (π b) j r k = 0 := by
          by_contra hne
          have hmul : π b = π b * s.c ⟨j, s.idx0 j⟩ := by rw [← s.e_mk j, ← map_mul, hb]
          have hval := congrFun (congrFun (congrFun (congrArg s.eWA hmul) j) r) k
          simp only [map_mul, c, s.eWA.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same,
            Matrix.mul_apply] at hval
          apply hne
          rw [hval]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hk' : s.idx0 j ≠ k := Ne.symm hk
          simp [Matrix.single, hk']
        have ha0 : s.eWA (π a) j r₀ k = 0 := by
          by_contra hne; exact hk (hπa_col r₀ k hne)
        rw [ha0, mul_zero, hb0]
    · intro t _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ r₀)).elim
  · rw [Pi.single_eq_of_ne hj, Matrix.zero_mul, Matrix.zero_apply]
    symm
    by_contra hne
    have hmul : π b = π b * s.c ⟨i, s.idx0 i⟩ := by rw [← s.e_mk i, ← map_mul, hb]
    have hval := congrFun (congrFun (congrFun (congrArg s.eWA hmul) j) r) k
    simp only [map_mul, c, s.eWA.apply_symm_apply, Pi.mul_apply, Pi.single_eq_of_ne hj,
      Matrix.mul_zero, Matrix.zero_apply] at hval
    exact hne hval

lemma simple_class (M : Type u) [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    ∃ i : Fin s.n, Nonempty (s.S i ≃ₗ[A] M) := by
  have := IsSimpleModule.nontrivial A M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hsum_m : ∑ p : (Σ i : Fin s.n, Fin (s.m i)), s.eLift p • m₀ = m₀ := by
    rw [← Finset.sum_smul, s.heLift_sum, one_smul]
  have hex_p : ∃ p : (Σ i : Fin s.n, Fin (s.m i)), s.eLift p • m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun p _ => hall p] at hsum_m
    exact hm₀ hsum_m.symm
  obtain ⟨⟨i, t⟩, hp_ne⟩ := hex_p
  have hxm₀ : s.isoX i t • m₀ ≠ 0 := by
    intro h0; apply hp_ne
    rw [← s.hiso_6 i t, mul_smul, h0, smul_zero]
  let φ : s.P i →ₗ[A] M :=
    { toFun := fun a => (a : A) • (s.isoX i t • m₀)
      map_add' := fun a b => add_smul (a : A) (b : A) _
      map_smul' := fun a b => mul_smul a (b : A) _ }
  have hJ_le : s.JP i ≤ LinearMap.ker φ := by
    intro ⟨a, _⟩ ha
    rw [LinearMap.mem_ker]
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator A M ha) _
  let φbar : s.S i →ₗ[A] M := (s.JP i).liftQ φ hJ_le
  have hφbar_ne : φbar ≠ 0 := by
    intro h0
    have h1 : φbar (Submodule.Quotient.mk ⟨s.e i, s.e_idem i⟩) = 0 := by rw [h0]; rfl
    change s.e i • (s.isoX i t • m₀) = 0 at h1
    rw [smul_smul] at h1
    change (s.eLift ⟨i, ⟨0, s.hm_pos i⟩⟩ * s.isoX i t) • m₀ = 0 at h1
    rw [s.hiso_1 i t] at h1
    exact hxm₀ h1
  have : IsSimpleModule A (s.S i) := s.S_simple i
  have hker : LinearMap.ker φbar = ⊥ := by
    rcases ((isSimpleModule_iff A (s.S i)).mp this).eq_bot_or_eq_top (LinearMap.ker φbar) with hk | hk
    · exact hk
    · exfalso; apply hφbar_ne
      exact LinearMap.ext fun z => LinearMap.mem_ker.mp (hk.symm ▸ Submodule.mem_top)
  have hrange : LinearMap.range φbar = ⊤ := by
    rcases ((isSimpleModule_iff A M).mp inferInstance).eq_bot_or_eq_top (LinearMap.range φbar) with hr | hr
    · exfalso; apply hφbar_ne
      exact LinearMap.ext fun z => (Submodule.mem_bot A).mp (hr ▸ ⟨z, rfl⟩)
    · exact hr
  exact ⟨i, ⟨LinearEquiv.ofBijective φbar ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩⟩

lemma semisimple_decomp (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hJkill : ∀ j ∈ Ring.jacobson A, ∀ x : M, j • x = 0) :
    ∃ q : Fin s.n → ℕ, Nonempty (M ≃ₗ[A] (∀ i : Fin s.n, Fin (q i) → s.S i)) := by
  haveI : IsArtinianRing A := isArtinianRing_of_module_finite (R := R) (A := A)
  haveI : IsSemiprimaryRing A := inferInstance
  have htor : Module.IsTorsionBySet A M (Ring.jacobson A) := by
    rw [Module.isTorsionBySet_iff_subset_annihilator]
    intro j hj
    exact Module.mem_annihilator.mpr (hJkill j hj)
  letI : Module (A ⧸ Ring.jacobson A) M := htor.module
  have : IsSemisimpleModule A M :=
    (htor.semilinearMap.isSemisimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  obtain ⟨L, sub, eL, hsub_simple⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  have hclass : ∀ r : Fin L, ∃ i : Fin s.n, Nonempty (s.S i ≃ₗ[A] sub r) := fun r => by
    have : IsSimpleModule A (sub r) := hsub_simple r
    exact s.simple_class (sub r)
  let idx : Fin L → Fin s.n := fun r => (hclass r).choose
  let e_r : ∀ r : Fin L, sub r ≃ₗ[A] s.S (idx r) := fun r => (hclass r).choose_spec.some.symm
  let e1 : M ≃ₗ[A] (∀ r : Fin L, s.S (idx r)) :=
    (eL.trans (DFinsupp.linearEquivFunOnFintype (R := A) (M := fun r : Fin L => ↥(sub r)))).trans
      (LinearEquiv.piCongrRight e_r)
  classical
  let q : Fin s.n → ℕ := fun i => (Finset.univ.filter fun r : Fin L => idx r = i).card
  let fibEquiv : ∀ i : Fin s.n, { r : Fin L // idx r = i } ≃ Fin (q i) := fun i =>
    (Equiv.subtypeEquivRight (fun r => by simp)).trans
      (Finset.equivFin (Finset.univ.filter fun r : Fin L => idx r = i))
  let e2 : (∀ r : Fin L, s.S (idx r)) ≃ₗ[A] (∀ i : Fin s.n, Fin (q i) → s.S i) :=
    { toFun := fun f i t =>
        let r := (fibEquiv i).symm t
        cast (congrArg s.S r.2) (f r.1)
      map_add' := fun f g => by
        ext i t; dsimp
        generalize ((fibEquiv i).symm t) = q
        rcases q with ⟨r₀, hr₀⟩; subst hr₀; rfl
      map_smul' := fun a f => by
        ext i t; dsimp
        generalize ((fibEquiv i).symm t) = q
        rcases q with ⟨r₀, hr₀⟩; subst hr₀; rfl
      invFun := fun g r => g (idx r) (fibEquiv (idx r) ⟨r, rfl⟩)
      left_inv := fun f => by
        ext r; dsimp
        set t := fibEquiv (idx r) ⟨r, rfl⟩
        have hsym : (fibEquiv (idx r)).symm t = ⟨r, rfl⟩ := (fibEquiv (idx r)).symm_apply_apply _
        generalize (fibEquiv (idx r)).symm t = q at hsym ⊢
        subst hsym; rfl
      right_inv := fun g => by
        ext i t; dsimp
        set r := (fibEquiv i).symm t
        cases hr_eq : r with
        | mk r₀ hr₀ =>
          subst hr₀
          change g (idx r₀) (fibEquiv (idx r₀) ⟨r₀, rfl⟩) = g (idx r₀) t
          congr 1
          rw [← hr_eq]
          exact (fibEquiv (idx r₀)).apply_symm_apply t }
  exact ⟨q, ⟨e1.trans e2⟩⟩

def cornerA (k i : Fin s.n) : Submodule R A where
  carrier := { a : A | s.e k * a = a ∧ a * s.e i = a }
  add_mem' {a b} ha hb := ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  smul_mem' r {a} ha :=
    ⟨calc s.e k * (r • a) = s.e k * (algebraMap R A r * a) := by rw [Algebra.smul_def]
        _ = algebraMap R A r * (s.e k * a) := by rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
        _ = algebraMap R A r * a := by rw [ha.1]
        _ = r • a := (Algebra.smul_def r a).symm,
     calc (r • a) * s.e i = algebraMap R A r * (a * s.e i) := by rw [Algebra.smul_def, mul_assoc]
        _ = algebraMap R A r * a := by rw [ha.2]
        _ = r • a := (Algebra.smul_def r a).symm⟩

def cornerBar (k i : Fin s.n) : Submodule R (A ⧸ Ring.jacobson A) where
  carrier := { x : A ⧸ Ring.jacobson A | s.c ⟨k, s.idx0 k⟩ * x = x ∧ x * s.c ⟨i, s.idx0 i⟩ = x }
  add_mem' {x y} hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  smul_mem' r {x} hx := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) (r • a) =
        Ideal.Quotient.mk (Ring.jacobson A) (r • a) ∧
      Ideal.Quotient.mk (Ring.jacobson A) (r • a) * s.c ⟨i, s.idx0 i⟩ =
        Ideal.Quotient.mk (Ring.jacobson A) (r • a)
    have hmk : Ideal.Quotient.mk (Ring.jacobson A) (r • a) =
        Ideal.Quotient.mk (Ring.jacobson A) (algebraMap R A r) *
          Ideal.Quotient.mk (Ring.jacobson A) a := by
      rw [Algebra.smul_def, map_mul]
    have hcomm : ∀ z : A ⧸ Ring.jacobson A,
        z * Ideal.Quotient.mk (Ring.jacobson A) (algebraMap R A r) =
          Ideal.Quotient.mk (Ring.jacobson A) (algebraMap R A r) * z := fun z => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, ← map_mul, Algebra.commutes]
    rw [hmk]
    exact ⟨by rw [← mul_assoc, hcomm, mul_assoc, hx.1], by rw [mul_assoc, hx.2]⟩

lemma cornerBar_subsingleton_of_ne (k i : Fin s.n) (hne : k ≠ i) : Subsingleton (s.cornerBar k i) := by
  letI := s.hDiv
  refine ⟨fun ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ => Subtype.ext ?_⟩
  change x = y
  have hkill : ∀ z : A ⧸ Ring.jacobson A,
      s.c ⟨k, s.idx0 k⟩ * z = z → z * s.c ⟨i, s.idx0 i⟩ = z → z = 0 := fun z h1 h2 => by
    apply s.eWA.injective
    rw [map_zero]
    ext j r t
    have h1' := congrFun (congrFun (congrFun (congrArg s.eWA h1) j) r) t
    have h2' := congrFun (congrFun (congrFun (congrArg s.eWA h2) j) r) t
    simp only [map_mul, c, s.eWA.apply_symm_apply, Pi.mul_apply] at h1' h2'
    by_cases hjk : j = k
    · subst hjk
      rw [Pi.single_eq_of_ne hne, Matrix.mul_zero, Matrix.zero_apply] at h2'
      exact h2'.symm
    · rw [Pi.single_eq_of_ne hjk, Matrix.zero_mul, Matrix.zero_apply] at h1'
      exact h1'.symm
  rw [hkill x hx1 hx2, hkill y hy1 hy2]

noncomputable def eSubSEquivCornerBar (k i : Fin s.n) :
    eSub R (s.e k) (s.S i) ≃ₗ[R] s.cornerBar k i where
  toFun x :=
    ⟨Quotient.liftOn' x.1 (fun a => s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) (a : A))
      (fun a b hab => by
        have hmem : (a : A) - (b : A) ∈ Ring.jacobson A := by
          have : a - b ∈ s.JP i := (Submodule.quotientRel_def (s.JP i)).mp hab
          exact this
        have h0 : Ideal.Quotient.mk (Ring.jacobson A) ((a : A) - (b : A)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_sub, sub_eq_zero] at h0
        rw [h0]),
     by
      obtain ⟨⟨a, ha⟩, hx⟩ := Submodule.Quotient.mk_surjective (s.JP i) x.1
      rw [← hx]
      refine ⟨?_, ?_⟩
      · change s.c ⟨k, s.idx0 k⟩ * (s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a) =
          s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a
        rw [← mul_assoc, s.c_idem]
      · change (s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a) * s.c ⟨i, s.idx0 i⟩ =
          s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a
        rw [mul_assoc, ← s.e_mk i, ← map_mul, ha]⟩
  map_add' x y := by
    obtain ⟨⟨a, _⟩, hx⟩ := Submodule.Quotient.mk_surjective (s.JP i) x.1
    obtain ⟨⟨b, _⟩, hy⟩ := Submodule.Quotient.mk_surjective (s.JP i) y.1
    apply Subtype.ext
    change Quotient.liftOn' (x.1 + y.1) _ _ =
      Quotient.liftOn' x.1 _ _ + Quotient.liftOn' y.1 _ _
    rw [← hx, ← hy]
    change s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) (a + b) =
      s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a +
      s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) b
    rw [map_add, mul_add]
  map_smul' r x := by
    obtain ⟨⟨a, _⟩, hx⟩ := Submodule.Quotient.mk_surjective (s.JP i) x.1
    apply Subtype.ext
    change Quotient.liftOn' (r • x.1) _ _ = r • Quotient.liftOn' x.1 _ _
    rw [← hx]
    change s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) (r • a) =
      r • (s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a)
    obtain ⟨c0, hc0⟩ := Ideal.Quotient.mk_surjective (s.c ⟨k, s.idx0 k⟩)
    rw [← hc0]
    have h1 : r • (Ideal.Quotient.mk (Ring.jacobson A) c0 * Ideal.Quotient.mk (Ring.jacobson A) a) =
        Ideal.Quotient.mk (Ring.jacobson A) (r • (c0 * a)) := by
      rw [← map_mul]; rfl
    rw [h1, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← mul_assoc, ← Algebra.commutes, mul_assoc]
  invFun y :=
    let a := (Ideal.Quotient.mk_surjective y.1).choose
    ⟨Submodule.Quotient.mk (⟨s.e k * a * s.e i, by
        change s.e k * a * s.e i * s.e i = s.e k * a * s.e i; rw [mul_assoc, s.e_idem i]⟩ : s.P i),
     by
      change Submodule.Quotient.mk (⟨s.e k * (s.e k * a * s.e i), _⟩ : s.P i) =
        Submodule.Quotient.mk (⟨s.e k * a * s.e i, _⟩ : s.P i)
      congr 1; apply Subtype.ext
      change s.e k * (s.e k * a * s.e i) = s.e k * a * s.e i
      rw [← mul_assoc, ← mul_assoc, s.e_idem k]⟩
  left_inv := fun ⟨x, hx⟩ => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective (s.JP i) x
    apply Subtype.ext; dsimp
    set b := (Ideal.Quotient.mk_surjective
      (s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a)).choose
    have hb : Ideal.Quotient.mk (Ring.jacobson A) b =
        s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) a :=
      (Ideal.Quotient.mk_surjective _).choose_spec
    change (Submodule.Quotient.mk ⟨s.e k * b * s.e i, _⟩ : s.S i) =
      Submodule.Quotient.mk ⟨a, ha⟩
    rw [Submodule.Quotient.eq]
    change s.e k * b * s.e i - a ∈ Ring.jacobson A
    have hxa : s.e k * a - a ∈ Ring.jacobson A := by
      have hx' : (Submodule.Quotient.mk ⟨s.e k * a, _⟩ : s.S i) =
          Submodule.Quotient.mk ⟨a, ha⟩ := hx
      exact (Submodule.Quotient.eq (s.JP i)).mp hx'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, hb, s.e_mk k, s.e_mk i,
      ← mul_assoc, s.c_idem, mul_assoc, ← s.e_mk i, ← map_mul, ha, ← s.e_mk k, ← map_mul,
      ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxa
  right_inv := fun ⟨y, hy1, hy2⟩ => by
    apply Subtype.ext; dsimp
    set b := (Ideal.Quotient.mk_surjective y).choose
    have hb : Ideal.Quotient.mk (Ring.jacobson A) b = y :=
      (Ideal.Quotient.mk_surjective y).choose_spec
    change s.c ⟨k, s.idx0 k⟩ * Ideal.Quotient.mk (Ring.jacobson A) (s.e k * b * s.e i) = y
    rw [map_mul, map_mul, hb, s.e_mk k, s.e_mk i, hy1, hy2, hy1]

lemma fin_A : IsFiniteLength R A := by
  have hfin : Module.Finite R A := inferInstance
  exact ((IsArtinianRing.tfae (R := R) (M := A)).out 0 3).mp hfin

lemma fin_cornerA (k i : Fin s.n) : IsFiniteLength R (s.cornerA k i) :=
  (fin_A (R := R) (A := A)).of_injective (Submodule.subtype_injective (s.cornerA k i))

lemma fin_bar : IsFiniteLength R (A ⧸ Ring.jacobson A) :=
  (fin_A (R := R) (A := A)).of_surjective (Submodule.mkQ_surjective ((Ring.jacobson A).restrictScalars R))

lemma fin_cornerBar (k i : Fin s.n) : IsFiniteLength R (s.cornerBar k i) :=
  (fin_bar (R := R) (A := A)).of_injective (Submodule.subtype_injective (s.cornerBar k i))

noncomputable def d (i : Fin s.n) : ℕ := (Module.length R (s.cornerBar i i)).toNat

noncomputable def Ctilde (k i : Fin s.n) : ℕ := (Module.length R (s.cornerA k i)).toNat

lemma d_pos (i : Fin s.n) : 0 < s.d i := by
  letI := s.hDiv
  have hne0 : (⟨s.c ⟨i, s.idx0 i⟩, s.c_idem _, s.c_idem _⟩ : s.cornerBar i i) ≠ 0 := by
    intro h0
    have h1 : s.c ⟨i, s.idx0 i⟩ = 0 := congrArg Subtype.val h0
    have h2 := congrFun (congrFun (congrFun (congrArg s.eWA h1) i) (s.idx0 i)) (s.idx0 i)
    simp [c, Matrix.single] at h2
  have : Nontrivial (s.cornerBar i i) := ⟨⟨_, 0, hne0⟩⟩
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h := ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_cornerBar i i))
  change (s.d i : ℕ∞) = Module.length R (s.cornerBar i i) at h
  rw [h0, Nat.cast_zero] at h
  exact Module.length_pos.ne' h.symm

lemma Ctilde_eq (k i : Fin s.n) : Module.length R (s.cornerA k i) = (s.Ctilde k i : ℕ∞) :=
  (ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_cornerA k i))).symm

lemma len_eSub_S (k i : Fin s.n) :
    Module.length R (eSub R (s.e k) (s.S i)) = if k = i then (s.d k : ℕ∞) else 0 := by
  rw [(s.eSubSEquivCornerBar k i).length_eq]
  by_cases hki : k = i
  · subst hki; rw [if_pos rfl]
    exact (ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_cornerBar k k))).symm
  · rw [if_neg hki]
    have := s.cornerBar_subsingleton_of_ne k i hki
    exact Module.length_eq_zero

def eSubPEquiv (k i : Fin s.n) : eSub R (s.e k) (s.P i) ≃ₗ[R] s.cornerA k i where
  toFun := fun ⟨⟨a, ha⟩, hka⟩ => ⟨a, congrArg Subtype.val hka, ha⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := fun ⟨a, hka, hai⟩ => ⟨⟨a, hai⟩, Subtype.ext hka⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

lemma len_eSub_pi_S (q : Fin s.n → ℕ) (k : Fin s.n) :
    Module.length R (eSub R (s.e k) (∀ j : Fin s.n, Fin (q j) → s.S j)) = ((q k * s.d k : ℕ) : ℕ∞) := by
  let eqv : eSub R (s.e k) (∀ j : Fin s.n, Fin (q j) → s.S j) ≃ₗ[R]
      (∀ j : Fin s.n, Fin (q j) → eSub R (s.e k) (s.S j)) :=
    { toFun := fun ⟨f, hf⟩ j t => ⟨f j t, congrFun (congrFun hf j) t⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun j t => (g j t).1, by ext j t; exact (g j t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eqv.length_eq, Module.length_pi_of_fintype, Finset.sum_eq_single k]
  · rw [Module.length_pi_of_fintype]; simp [s.len_eSub_S k k, Nat.cast_mul]
  · intro j _ hne; rw [Module.length_pi_of_fintype]; simp [s.len_eSub_S k j, hne.symm]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma fin_P (i : Fin s.n) : IsFiniteLength R (s.P i) :=
  (fin_A (R := R) (A := A)).of_injective (Submodule.subtype_injective ((s.P i).restrictScalars R))

lemma fin_S (i : Fin s.n) : IsFiniteLength R (s.S i) :=
  (s.fin_P i).of_surjective (Submodule.mkQ_surjective ((s.JP i).restrictScalars R))

lemma fin_dualP (i : Fin s.n) : IsFiniteLength R (LinearDual A (s.P i)) := by
  let subA : Submodule R A :=
    { carrier := { a : A | s.e i * a = a }
      add_mem' := fun {a b} ha hb => by dsimp at ha hb ⊢; rw [mul_add, ha, hb]
      zero_mem' := mul_zero _
      smul_mem' := fun r {a} ha =>
        calc s.e i * (r • a) = s.e i * (algebraMap R A r * a) := by rw [Algebra.smul_def]
          _ = algebraMap R A r * (s.e i * a) := by rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
          _ = algebraMap R A r * a := by rw [ha]
          _ = r • a := (Algebra.smul_def r a).symm }
  let eR : LinearDual A (s.P i) ≃ₗ[R] subA :=
    { toFun := fun φ => ⟨φ.toLinearMap ⟨s.e i, s.e_idem i⟩, by
        have h1 := φ.toLinearMap.map_smul (s.e i) ⟨s.e i, s.e_idem i⟩
        have h2 : s.e i • (⟨s.e i, s.e_idem i⟩ : s.P i) = ⟨s.e i, s.e_idem i⟩ := Subtype.ext (s.e_idem i)
        rw [h2] at h1; exact h1.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r φ => Subtype.ext (Algebra.smul_def r _).symm
      invFun := fun ⟨a, _⟩ => ⟨{ toFun := fun x => (x : A) * a
                                 map_add' := fun x y => add_mul (x : A) (y : A) a
                                 map_smul' := fun b x => mul_assoc b (x : A) a }⟩
      left_inv := fun ⟨φ⟩ => congrArg LinearDual.mk (LinearMap.ext fun ⟨x, hx⟩ => by
        change x * φ ⟨s.e i, s.e_idem i⟩ = φ ⟨x, hx⟩
        have h1 : (⟨x, hx⟩ : s.P i) = x • ⟨s.e i, s.e_idem i⟩ := Subtype.ext hx.symm
        conv_rhs => rw [h1, map_smul, smul_eq_mul])
      right_inv := fun ⟨a, ha⟩ => Subtype.ext ha }
  exact LinearEquiv.isFiniteLength eR.symm ((fin_A (R := R) (A := A)).of_injective (Submodule.subtype_injective subA))

def evalDualP (i k : Fin s.n) :
    eSubOp R (s.e k) (LinearDual A (s.P i)) ≃ₗ[R] s.cornerA i k where
  toFun := fun ⟨φ, hφ⟩ =>
    ⟨φ.toLinearMap ⟨s.e i, s.e_idem i⟩,
     by
      have h1 := φ.toLinearMap.map_smul (s.e i) ⟨s.e i, s.e_idem i⟩
      have h2 : s.e i • (⟨s.e i, s.e_idem i⟩ : s.P i) = ⟨s.e i, s.e_idem i⟩ := Subtype.ext (s.e_idem i)
      rw [h2] at h1; exact h1.symm,
     congrArg (fun ψ : LinearDual A (s.P i) => ψ.toLinearMap ⟨s.e i, s.e_idem i⟩) hφ⟩
  map_add' _ _ := rfl
  map_smul' r _ := Subtype.ext (Algebra.smul_def r _).symm
  invFun := fun ⟨a, _, ha2⟩ =>
    ⟨⟨{ toFun := fun x => (x : A) * a
        map_add' := fun x y => add_mul (x : A) (y : A) a
        map_smul' := fun b x => mul_assoc b (x : A) a }⟩,
     congrArg LinearDual.mk (LinearMap.ext fun x => by
       change ((x : A) * a) * s.e k = (x : A) * a; rw [mul_assoc, ha2])⟩
  left_inv := fun ⟨⟨φ⟩, _⟩ => by
    apply Subtype.ext; apply congrArg LinearDual.mk
    refine LinearMap.ext fun ⟨x, hx⟩ => ?_
    change x * φ ⟨s.e i, s.e_idem i⟩ = φ ⟨x, hx⟩
    have h1 : (⟨x, hx⟩ : s.P i) = x • ⟨s.e i, s.e_idem i⟩ := Subtype.ext hx.symm
    conv_rhs => rw [h1, map_smul, smul_eq_mul]
  right_inv := fun ⟨a, ha1, _⟩ => Subtype.ext ha1

end ArtinSetup

structure ArtinPres {R A : Type u} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] (s : ArtinSetup R A) where
  Q : Fin s.n → Fin s.n → ℕ
  eJPq : ∀ i : Fin s.n, (s.JP i ⧸ (Ring.jacobson A • (⊤ : Submodule A (s.JP i)))) ≃ₗ[A]
    (∀ j : Fin s.n, Fin (Q j i) → s.S j)
  f_i : ∀ i : Fin s.n, (∀ j : Fin s.n, Fin (Q j i) → s.P j) →ₗ[A] s.P i
  hf_min : ∀ i : Fin s.n, IsMinimalProjectivePresentation (f_i i) (s.JP i).mkQ
  Rmat : Fin s.n → Fin s.n → ℕ
  eSocP : ∀ k : Fin s.n, socA A (s.P k) ≃ₗ[A] (∀ i : Fin s.n, Fin (Rmat i k) → s.S i)

namespace ArtinPres

variable {R A : Type u} [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A]

noncomputable def build (s : ArtinSetup R A) : Nonempty (ArtinPres s) := by
  haveI : IsArtinianRing A := isArtinianRing_of_module_finite (R := R) (A := A)
  have hJP_fin : ∀ i, Module.Finite A (s.JP i) := fun i => by
    haveI : Module.Finite A (s.P i) := s.P_fin i
    haveI : IsNoetherian A (s.P i) := inferInstance
    exact Module.Finite.of_fg (IsNoetherian.noetherian (s.JP i))
  have hJP_quot_decomp : ∀ i : Fin s.n,
      ∃ q : Fin s.n → ℕ, Nonempty ((s.JP i ⧸ (Ring.jacobson A • (⊤ : Submodule A (s.JP i)))) ≃ₗ[A]
        (∀ j : Fin s.n, Fin (q j) → s.S j)) := fun i => by
    haveI : Module.Finite A (s.JP i) := hJP_fin i
    refine s.semisimple_decomp _ ?_
    intro j hj x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (j • y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hj Submodule.mem_top
  let Q : Fin s.n → Fin s.n → ℕ := fun j i => (hJP_quot_decomp i).choose j
  let eJPq : ∀ i : Fin s.n, (s.JP i ⧸ (Ring.jacobson A • (⊤ : Submodule A (s.JP i)))) ≃ₗ[A]
      (∀ j : Fin s.n, Fin (Q j i) → s.S j) := fun i => (hJP_quot_decomp i).choose_spec.some
  let P₁ : Fin s.n → Type u := fun i => ∀ j : Fin s.n, Fin (Q j i) → s.P j
  have hP₁_proj : ∀ i, Module.Projective A (P₁ i) := fun i => by
    let inc : P₁ i →ₗ[A] (∀ j : Fin s.n, Fin (Q j i) → A) :=
      { toFun := fun f j t => (f j t : A), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ret : (∀ j : Fin s.n, Fin (Q j i) → A) →ₗ[A] P₁ i :=
      { toFun := fun f j t => ⟨f j t * s.e j, by change f j t * s.e j * s.e j = f j t * s.e j; rw [mul_assoc, s.e_idem j]⟩
        map_add' := fun _ _ => by ext j t; exact add_mul _ _ _
        map_smul' := fun _ _ => by ext j t; exact mul_assoc _ _ _ }
    have hri : ret.comp inc = LinearMap.id := LinearMap.ext fun f => by ext j t; exact (f j t).2
    let ecurry : (∀ j : Fin s.n, Fin (Q j i) → A) ≃ₗ[A] ((Σ j : Fin s.n, Fin (Q j i)) → A) :=
      { toFun := fun f p => f p.1 p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g j t => g ⟨j, t⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let efree : (∀ j : Fin s.n, Fin (Q j i) → A) ≃ₗ[A] ((Σ j : Fin s.n, Fin (Q j i)) →₀ A) :=
      ecurry.trans (Finsupp.linearEquivFunOnFinite A A (Σ j : Fin s.n, Fin (Q j i))).symm
    have : Module.Projective A (∀ j : Fin s.n, Fin (Q j i) → A) := Module.Projective.of_equiv efree.symm
    exact Module.Projective.of_split inc ret hri
  have hP₁_fin : ∀ i, Module.Finite A (P₁ i) := fun i => by
    haveI : ∀ j, Module.Finite A (s.P j) := s.P_fin
    infer_instance
  have hBuild_f : ∀ i : Fin s.n, ∃ f : P₁ i →ₗ[A] s.P i, IsMinimalProjectivePresentation f (s.JP i).mkQ := fun i => by
    have : Module.Projective A (P₁ i) := hP₁_proj i
    let toQ : P₁ i →ₗ[A] (∀ j : Fin s.n, Fin (Q j i) → s.S j) :=
      { toFun := fun x j t => (s.JP j).mkQ (x j t)
        map_add' := fun _ _ => by ext j t; exact map_add (s.JP j).mkQ _ _
        map_smul' := fun a x => by
          ext j t
          change (s.JP j).mkQ (a • x j t) = a • (s.JP j).mkQ (x j t)
          exact map_smul (s.JP j).mkQ a (x j t) }
    let q_i : P₁ i →ₗ[A] (s.JP i ⧸ (Ring.jacobson A • (⊤ : Submodule A (s.JP i)))) :=
      (eJPq i).symm.toLinearMap.comp toQ
    have hq_surj : Function.Surjective q_i := fun z => by
      obtain ⟨w, hw⟩ := (eJPq i).symm.surjective z
      choose a ha using fun j t => Submodule.Quotient.mk_surjective (s.JP j) (w j t)
      refine ⟨a, ?_⟩
      change (eJPq i).symm (fun j t => Submodule.Quotient.mk (a j t)) = z
      rw [← hw]; congr 1; ext j t; exact ha j t
    obtain ⟨ftilde, hftilde⟩ :=
      Module.projective_lifting_property (Ring.jacobson A • (⊤ : Submodule A (s.JP i))).mkQ q_i
        (Submodule.mkQ_surjective _)
    have hftilde_surj : Function.Surjective ftilde := by
      rw [← LinearMap.range_eq_top]
      apply isSuperfluous_of_le_jacobson_smul s.hJN le_rfl
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, hx⟩ := hq_surj (Submodule.Quotient.mk y)
      have hdiff : y - ftilde x ∈ Ring.jacobson A • (⊤ : Submodule A (s.JP i)) := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        have h1 := LinearMap.congr_fun hftilde x
        simp only [LinearMap.comp_apply] at h1
        change (Ring.jacobson A • (⊤ : Submodule A (s.JP i))).mkQ y =
          (Ring.jacobson A • (⊤ : Submodule A (s.JP i))).mkQ (ftilde x)
        rw [h1, hx]; rfl
      have hy : y = ftilde x + (y - ftilde x) := by abel
      rw [hy]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ hdiff
    let f : P₁ i →ₗ[A] s.P i := (s.JP i).subtype.comp ftilde
    refine ⟨f, ?_, hP₁_proj i, hP₁_fin i, ?_, ?_⟩
    · refine ⟨s.P_proj i, s.P_fin i, Submodule.mkQ_surjective _, ?_⟩
      rw [Submodule.ker_mkQ, s.JP_eq_Jtop i]
      exact isSuperfluous_of_le_jacobson_smul s.hJN le_rfl
    · rw [Submodule.ker_mkQ]
      ext z
      simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨x, rfl⟩; exact (ftilde x).2
      · intro hz; obtain ⟨x, hx⟩ := hftilde_surj ⟨z, hz⟩; exact ⟨x, congrArg Subtype.val hx⟩
    · have hker_le : LinearMap.ker f ≤ Ring.jacobson A • (⊤ : Submodule A (P₁ i)) := by
        intro x hx
        have hfx : ftilde x = 0 := Subtype.ext hx
        have hqx : q_i x = 0 := by
          have := LinearMap.congr_fun hftilde x
          simp only [LinearMap.comp_apply, hfx, map_zero] at this
          exact this.symm
        have hcomp : ∀ j t, (x j t : A) ∈ Ring.jacobson A := fun j t => by
          have h0 : toQ x = 0 := (eJPq i).symm.injective (by simpa [q_i] using hqx)
          have hj : (s.JP j).mkQ (x j t) = 0 := congrFun (congrFun h0 j) t
          exact (Submodule.Quotient.mk_eq_zero (s.JP j)).mp hj
        have hx_sum : x = ∑ j : Fin s.n, ∑ t : Fin (Q j i),
            (x j t : A) • Pi.single j (Pi.single t (⟨s.e j, s.e_idem j⟩ : s.P j)) := by
          ext j t
          simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single t]
            · simp only [Pi.single_eq_same, smul_eq_mul]; exact (x j t).2.symm
            · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
            · intro h; exact (h (Finset.mem_univ t)).elim
          · intro j' _ hne
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hx_sum]
        refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun t _ => ?_
        exact Submodule.smul_mem_smul (hcomp j t) Submodule.mem_top
      exact isSuperfluous_of_le_jacobson_smul s.hJN hker_le
  have hsoc_decomp : ∀ k : Fin s.n,
      ∃ r : Fin s.n → ℕ, Nonempty (socA A (s.P k) ≃ₗ[A] (∀ i : Fin s.n, Fin (r i) → s.S i)) := fun k => by
    haveI : Module.Finite A (s.P k) := s.P_fin k
    haveI : IsNoetherian A (s.P k) := inferInstance
    haveI : Module.Finite A (socA A (s.P k)) := Module.Finite.of_fg (IsNoetherian.noetherian _)
    exact s.semisimple_decomp (socA A (s.P k)) (fun j hj ⟨x, hx⟩ => Subtype.ext (hx j hj))
  exact ⟨{
    Q := Q, eJPq := eJPq,
    f_i := fun i => (hBuild_f i).choose,
    hf_min := fun i => (hBuild_f i).choose_spec,
    Rmat := fun i k => (hsoc_decomp k).choose i,
    eSocP := fun k => (hsoc_decomp k).choose_spec.some }⟩

variable {s : ArtinSetup R A} (pr : ArtinPres s)

abbrev P₁ (i : Fin s.n) : Type u := ∀ j : Fin s.n, Fin (pr.Q j i) → s.P j

lemma len_eSub_socP (i k : Fin s.n) :
    Module.length R (eSub R (s.e i) (socA A (s.P k))) = ((pr.Rmat i k * s.d i : ℕ) : ℕ∞) := by
  rw [eSubCongr_length_eq R (e := s.e i) (pr.eSocP k)]
  exact s.len_eSub_pi_S (fun j => pr.Rmat j k) i

def eDualPi (i : Fin s.n) :
    LinearDual A (pr.P₁ i) ≃ₗ[Aᵐᵒᵖ] (∀ j : Fin s.n, Fin (pr.Q j i) → LinearDual A (s.P j)) where
  toFun φ j t :=
    ⟨{ toFun := fun x => φ.toLinearMap (Pi.single j (Pi.single t x))
       map_add' := fun x y => by rw [Pi.single_add, Pi.single_add, map_add]
       map_smul' := fun a x => by rw [Pi.single_smul, Pi.single_smul, map_smul]; rfl }⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ :=
    ⟨{ toFun := fun x => ∑ j : Fin s.n, ∑ t : Fin (pr.Q j i), (ψ j t).toLinearMap (x j t)
       map_add' := fun x y => by simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
       map_smul' := fun a x => by simp_rw [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]; rfl }⟩
  left_inv := fun ⟨φ⟩ => by
    apply congrArg LinearDual.mk
    refine LinearMap.ext fun x => ?_
    change ∑ j : Fin s.n, ∑ t : Fin (pr.Q j i), φ (Pi.single j (Pi.single t (x j t))) = φ x
    simp_rw [← map_sum]
    congr 1
    ext j t
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact (h (Finset.mem_univ t)).elim
    · intro j' _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  right_inv ψ := by
    ext j t
    apply congrArg LinearDual.mk
    refine LinearMap.ext fun x => ?_
    change ∑ j' : Fin s.n, ∑ t' : Fin (pr.Q j' i),
        (ψ j' t').toLinearMap ((Pi.single j (Pi.single t x) : pr.P₁ i) j' t') = (ψ j t).toLinearMap x
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ t)).elim
    · intro j' _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ j)).elim

def eSubOpDualP₁ (i k : Fin s.n) :
    eSubOp R (s.e k) (LinearDual A (pr.P₁ i)) ≃ₗ[R] (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerA j k) where
  toFun := fun ⟨φ, hφ⟩ j t =>
    s.evalDualP j k ⟨pr.eDualPi i φ j t, by
      have h := congrFun (congrFun (congrArg (pr.eDualPi i) hφ) j) t
      rw [map_smul] at h; exact h⟩
  map_add' _ _ := rfl
  map_smul' r _ := by ext j t; exact (Algebra.smul_def r _).symm
  invFun g :=
    ⟨(pr.eDualPi i).symm (fun j t => ((s.evalDualP j k).symm (g j t)).1), by
      change MulOpposite.op (s.e k) • (pr.eDualPi i).symm _ = (pr.eDualPi i).symm _
      rw [← (pr.eDualPi i).symm.map_smul]; congr 1; ext j t; exact ((s.evalDualP j k).symm (g j t)).2⟩
  left_inv := fun ⟨φ, hφ⟩ => by
    apply Subtype.ext; dsimp
    apply (pr.eDualPi i).injective
    rw [(pr.eDualPi i).apply_symm_apply]
    ext j t
    exact congrArg Subtype.val ((s.evalDualP j k).symm_apply_apply _)
  right_inv g := by
    ext j t; dsimp
    have h1 := (pr.eDualPi i).apply_symm_apply (fun j' t' => ((s.evalDualP j' k).symm (g j' t')).1)
    have h2 : (⟨pr.eDualPi i ((pr.eDualPi i).symm fun j' t' => ((s.evalDualP j' k).symm (g j' t')).1) j t,
        by
          have h := congrFun (congrFun (congrArg (pr.eDualPi i)
            (show MulOpposite.op (s.e k) • (pr.eDualPi i).symm (fun j' t' => ((s.evalDualP j' k).symm (g j' t')).1) =
              (pr.eDualPi i).symm (fun j' t' => ((s.evalDualP j' k).symm (g j' t')).1) by
                rw [← (pr.eDualPi i).symm.map_smul]; congr 1; ext j' t'; exact ((s.evalDualP j' k).symm (g j' t')).2)) j) t
          rw [map_smul] at h; exact h⟩ : eSubOp R (s.e k) (LinearDual A (s.P j))) =
        (s.evalDualP j k).symm (g j t) := by
      apply Subtype.ext; exact congrFun (congrFun h1 j) t
    exact congrArg Subtype.val (by rw [h2, (s.evalDualP j k).apply_symm_apply])

def eKerDualEquivSoc (i k : Fin s.n) :
    eSubOp R (s.e k) (LinearMap.ker (dualMap (pr.f_i i))) ≃ₗ[R] eSub R (s.e i) (socA A (s.P k)) where
  toFun := fun ⟨⟨φ, hker⟩, hφk⟩ =>
    let a : A := φ.toLinearMap ⟨s.e i, s.e_idem i⟩
    have ha_l : s.e i * a = a := by
      have h1 := φ.toLinearMap.map_smul (s.e i) ⟨s.e i, s.e_idem i⟩
      have h2 : s.e i • (⟨s.e i, s.e_idem i⟩ : s.P i) = ⟨s.e i, s.e_idem i⟩ := Subtype.ext (s.e_idem i)
      rw [h2] at h1; exact h1.symm
    have ha_r : a * s.e k = a :=
      congrArg (fun ξ : LinearMap.ker (dualMap (pr.f_i i)) => ξ.1.toLinearMap ⟨s.e i, s.e_idem i⟩) hφk
    have ha_soc : ∀ j ∈ Ring.jacobson A, j * a = 0 := fun j hj => by
      have hje : (⟨j * s.e i, by change j * s.e i * s.e i = j * s.e i; rw [mul_assoc, s.e_idem i]⟩ : s.P i) ∈
          LinearMap.range (pr.f_i i) := by
        rw [(pr.hf_min i).2.2.2.1, Submodule.ker_mkQ]
        exact (Ring.jacobson A).mul_mem_right (s.e i) hj
      obtain ⟨y, hy⟩ := hje
      have h0 : φ.toLinearMap (pr.f_i i y) = 0 :=
        LinearMap.congr_fun (congrArg LinearDual.toLinearMap (LinearMap.mem_ker.mp hker)) y
      rw [hy] at h0
      have h1 : (⟨j * s.e i, _⟩ : s.P i) = j • ⟨s.e i, s.e_idem i⟩ := Subtype.ext rfl
      rw [h1, map_smul, smul_eq_mul] at h0
      exact h0
    ⟨⟨⟨a, ha_r⟩, fun j hj => Subtype.ext (ha_soc j hj)⟩, Subtype.ext (Subtype.ext ha_l)⟩
  map_add' _ _ := rfl
  map_smul' r _ := Subtype.ext (Subtype.ext (Subtype.ext (Algebra.smul_def r _).symm))
  invFun := fun ⟨⟨⟨a, ha_r⟩, ha_soc⟩, ha_l⟩ =>
    ⟨⟨⟨{ toFun := fun x => (x : A) * a
         map_add' := fun x y => add_mul (x : A) (y : A) a
         map_smul' := fun b x => mul_assoc b (x : A) a }⟩,
      by
        rw [LinearMap.mem_ker]
        apply congrArg LinearDual.mk
        refine LinearMap.ext fun y => ?_
        change (pr.f_i i y : A) * a = 0
        have hmem : (pr.f_i i y : A) ∈ Ring.jacobson A := by
          have h1 : pr.f_i i y ∈ LinearMap.ker (s.JP i).mkQ := (pr.hf_min i).2.2.2.1 ▸ ⟨y, rfl⟩
          rw [Submodule.ker_mkQ] at h1; exact h1
        exact congrArg Subtype.val (ha_soc (pr.f_i i y : A) hmem)⟩,
     Subtype.ext (congrArg LinearDual.mk (LinearMap.ext fun x => by
       change ((x : A) * a) * s.e k = (x : A) * a; rw [mul_assoc, ha_r]))⟩
  left_inv := fun ⟨⟨⟨φ⟩, _⟩, _⟩ => by
    apply Subtype.ext; apply Subtype.ext; apply congrArg LinearDual.mk
    refine LinearMap.ext fun ⟨x, hx⟩ => ?_
    change x * φ ⟨s.e i, s.e_idem i⟩ = φ ⟨x, hx⟩
    have h1 : (⟨x, hx⟩ : s.P i) = x • ⟨s.e i, s.e_idem i⟩ := Subtype.ext hx.symm
    conv_rhs => rw [h1, map_smul, smul_eq_mul]
  right_inv := fun ⟨⟨⟨a, _⟩, _⟩, ha_l⟩ => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : socA A (s.P k) => (x.1 : A)) ha_l

lemma fin_P₁ (i : Fin s.n) : IsFiniteLength R (pr.P₁ i) := by
  haveI : Module.Finite A (pr.P₁ i) := (pr.hf_min i).2.2.1
  exact isFiniteLength_R_of_module_finite_A (R := R) (A := A)

lemma fin_dualP₁ (i : Fin s.n) : IsFiniteLength R (LinearDual A (pr.P₁ i)) := by
  let eR : LinearDual A (pr.P₁ i) ≃ₗ[R] (∀ j : Fin s.n, Fin (pr.Q j i) → LinearDual A (s.P j)) :=
    { toFun := fun φ => pr.eDualPi i φ
      map_add' := fun _ _ => rfl
      map_smul' := fun r φ => by ext j t; apply congrArg LinearDual.mk; exact LinearMap.ext fun _ => rfl
      invFun := fun ψ => (pr.eDualPi i).symm ψ
      left_inv := (pr.eDualPi i).left_inv
      right_inv := (pr.eDualPi i).right_inv }
  have hpi : IsFiniteLength R (∀ j : Fin s.n, Fin (pr.Q j i) → LinearDual A (s.P j)) :=
    isFiniteLength_pi_of_fintype _ fun j => isFiniteLength_pi_of_fintype _ fun _ => s.fin_dualP j
  exact LinearEquiv.isFiniteLength eR.symm hpi

lemma eq1 {E : Type u} [AddCommGroup E] [Module R E]
    (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    (homega : ∀ i : Fin s.n, Nonempty (LinearMap.ker (pr.f_i i) ≃ₗ[A] ARTranslate R A E (pr.f_i i))) :
    ∀ k i : Fin s.n,
      ∑ j : Fin s.n, ((s.Ctilde k j : ℤ) - s.Ctilde j k) * ((pr.Q j i : ℤ) - if j = i then 1 else 0) =
        ((pr.Rmat i k : ℤ) - if i = k then 1 else 0) * (s.d i : ℤ) := fun k i => by
  have hfin_kerf : IsFiniteLength R (LinearMap.ker (pr.f_i i)) :=
    (pr.fin_P₁ i).of_injective (Submodule.subtype_injective ((LinearMap.ker (pr.f_i i)).restrictScalars R))
  have hfin_Tr : IsFiniteLength R (Transpose (pr.f_i i)) :=
    (pr.fin_dualP₁ i).of_surjective (Submodule.mkQ_surjective ((LinearMap.range (dualMap (pr.f_i i))).restrictScalars R))
  have hseq1 : (Module.length R (eSub R (s.e k) (LinearMap.ker (pr.f_i i)))).toNat + s.Ctilde k i =
      (∑ j : Fin s.n, pr.Q j i * s.Ctilde k j) + (if k = i then s.d k else 0) := by
    have hlen := length_exact_four (R := R)
      (eSubMap R (e := s.e k) (LinearMap.ker (pr.f_i i)).subtype)
      (eSubMap R (e := s.e k) (pr.f_i i))
      (eSubMap R (e := s.e k) (s.JP i).mkQ)
      (eSubMap_injective R (Submodule.subtype_injective _))
      (eSubMap_surjective R (s.e_idem k) (Submodule.mkQ_surjective _))
      (eSubMap_exact R (s.e_idem k) (LinearMap.exact_subtype_ker_map (pr.f_i i)))
      (eSubMap_exact R (s.e_idem k) (by rw [LinearMap.exact_iff, (pr.hf_min i).2.2.2.1]))
      (Module.length_ne_top_iff.mpr ((s.fin_P i).of_injective (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr ((pr.fin_P₁ i).of_injective (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr (hfin_kerf.of_injective (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr ((s.fin_S i).of_injective (Submodule.subtype_injective _)))
    have hP_len : (Module.length R (eSub R (s.e k) (s.P i))).toNat = s.Ctilde k i := by
      rw [(s.eSubPEquiv k i).length_eq, s.Ctilde_eq k i, ENat.toNat_coe]
    have hP₁_len : (Module.length R (eSub R (s.e k) (pr.P₁ i))).toNat = ∑ j : Fin s.n, pr.Q j i * s.Ctilde k j := by
      let eqv : eSub R (s.e k) (pr.P₁ i) ≃ₗ[R] (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerA k j) :=
        { toFun := fun ⟨f, hf⟩ j t => s.eSubPEquiv k j ⟨f j t, congrFun (congrFun hf j) t⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun g => ⟨fun j t => ((s.eSubPEquiv k j).symm (g j t)).1,
            by ext j t; exact congrArg Subtype.val ((s.eSubPEquiv k j).symm (g j t)).2⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (by
            ext j t
            exact congrArg Subtype.val (congrArg Subtype.val ((s.eSubPEquiv k j).symm_apply_apply ⟨f j t, _⟩)))
          right_inv := fun g => by
            ext j t
            exact congrArg Subtype.val ((s.eSubPEquiv k j).apply_symm_apply (g j t)) }
      rw [eqv.length_eq, Module.length_pi_of_fintype]
      simp_rw [Module.length_pi_of_fintype, s.Ctilde_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum, ENat.toNat_coe]
    have hS_len : (Module.length R (eSub R (s.e k) (s.S i))).toNat = if k = i then s.d k else 0 := by
      rw [s.len_eSub_S k i]; split_ifs <;> simp
    rw [hP_len, hP₁_len, hS_len] at hlen
    exact hlen
  have hseq2 : pr.Rmat i k * s.d i + (∑ j : Fin s.n, pr.Q j i * s.Ctilde j k) =
      s.Ctilde i k + (Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)))).toNat := by
    have hlen := length_exact_four (R := R)
      (eSubOpMap R (e := s.e k) (LinearMap.ker (dualMap (pr.f_i i))).subtype)
      (eSubOpMap R (e := s.e k) (dualMap (pr.f_i i)))
      (eSubOpMap R (e := s.e k) (LinearMap.range (dualMap (pr.f_i i))).mkQ)
      (eSubOpMap_injective R (Submodule.subtype_injective _))
      (eSubOpMap_surjective R (s.e_idem k) (Submodule.mkQ_surjective _))
      (eSubOpMap_exact R (s.e_idem k) (LinearMap.exact_subtype_ker_map (dualMap (pr.f_i i))))
      (eSubOpMap_exact R (s.e_idem k) (LinearMap.exact_map_mkQ_range (dualMap (pr.f_i i))))
      (Module.length_ne_top_iff.mpr ((pr.fin_dualP₁ i).of_injective (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr ((s.fin_dualP i).of_injective (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr (((s.fin_dualP i).of_injective
        (Submodule.subtype_injective ((LinearMap.ker (dualMap (pr.f_i i))).restrictScalars R))).of_injective
        (Submodule.subtype_injective _)))
      (Module.length_ne_top_iff.mpr (hfin_Tr.of_injective (Submodule.subtype_injective _)))
    have hKer_len : (Module.length R (eSubOp R (s.e k) (LinearMap.ker (dualMap (pr.f_i i))))).toNat =
        pr.Rmat i k * s.d i := by
      rw [submodule_linearEquiv_length_eq R (pr.eKerDualEquivSoc i k), pr.len_eSub_socP i k, ENat.toNat_natCast]
    have hDualP_len : (Module.length R (eSubOp R (s.e k) (LinearDual A (s.P i)))).toNat = s.Ctilde i k := by
      rw [(s.evalDualP i k).length_eq, s.Ctilde_eq i k, ENat.toNat_coe]
    have hDualP₁_len : (Module.length R (eSubOp R (s.e k) (LinearDual A (pr.P₁ i)))).toNat =
        ∑ j : Fin s.n, pr.Q j i * s.Ctilde j k := by
      rw [(pr.eSubOpDualP₁ i k).length_eq, Module.length_pi_of_fintype]
      simp_rw [Module.length_pi_of_fintype, s.Ctilde_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum, ENat.toNat_coe]
    rw [hKer_len, hDualP_len, hDualP₁_len] at hlen
    exact hlen
  have hlink : (Module.length R (eSub R (s.e k) (LinearMap.ker (pr.f_i i)))).toNat =
      (Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)))).toNat := by
    letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
    have : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
    have h1 : Module.length R (eSub R (s.e k) (LinearMap.ker (pr.f_i i))) =
        Module.length R (eSub R (s.e k) (ARTranslate R A E (pr.f_i i))) :=
      (eSubCongr R (homega i).some).length_eq
    have h2 : Module.length R (eSub R (s.e k) (ARTranslate R A E (pr.f_i i))) =
        Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)) →ₗ[R] E) :=
      (eSubMatlisDualEquiv R (s.e_idem k)).length_eq
    have h3 : Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)) →ₗ[R] E) =
        Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i))) :=
      length_hom_eq_length hE (hfin_Tr.of_injective (Submodule.subtype_injective _))
    rw [h1, h2, h3]
  rw [hlink] at hseq1
  have h1z : ((Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)))).toNat : ℤ) + (s.Ctilde k i : ℤ) =
      (∑ j : Fin s.n, (pr.Q j i : ℤ) * (s.Ctilde k j : ℤ)) + (if k = i then (s.d k : ℤ) else 0) := by
    have := congrArg (Nat.cast (R := ℤ)) hseq1
    push_cast at this
    by_cases hki : k = i <;> simp [hki] at this ⊢ <;> linarith
  have h2z : (pr.Rmat i k : ℤ) * (s.d i : ℤ) + (∑ j : Fin s.n, (pr.Q j i : ℤ) * (s.Ctilde j k : ℤ)) =
      (s.Ctilde i k : ℤ) + ((Module.length R (eSubOp R (s.e k) (Transpose (pr.f_i i)))).toNat : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hseq2
    push_cast at this
    exact this
  have hsub : ∑ j : Fin s.n, ((s.Ctilde k j : ℤ) - s.Ctilde j k) * ((pr.Q j i : ℤ) - if j = i then 1 else 0) =
      (∑ j : Fin s.n, (pr.Q j i : ℤ) * (s.Ctilde k j : ℤ)) -
        (∑ j : Fin s.n, (pr.Q j i : ℤ) * (s.Ctilde j k : ℤ)) -
        ((s.Ctilde k i : ℤ) - (s.Ctilde i k : ℤ)) := by
    have hterm : ∀ j : Fin s.n, ((s.Ctilde k j : ℤ) - s.Ctilde j k) * ((pr.Q j i : ℤ) - if j = i then 1 else 0) =
        (pr.Q j i : ℤ) * (s.Ctilde k j : ℤ) - (pr.Q j i : ℤ) * (s.Ctilde j k : ℤ) -
          (if j = i then ((s.Ctilde k j : ℤ) - s.Ctilde j k) else 0) := fun j => by
      by_cases hji : j = i <;> simp [hji] <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    simp
  rw [hsub]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte] at h1z ⊢; linarith
  · have hik : i ≠ k := Ne.symm hki
    simp only [hki, hik, ↓reduceIte] at h1z ⊢; linarith

lemma P₁_sum_basis (i : Fin s.n) (x : pr.P₁ i) :
    x = ∑ j : Fin s.n, ∑ t : Fin (pr.Q j i),
      (x j t : A) • Pi.single j (Pi.single t (⟨s.e j, s.e_idem j⟩ : s.P j)) := by
  ext j t
  simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single t]
    · simp only [Pi.single_eq_same, smul_eq_mul]; exact (x j t).2.symm
    · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ t)).elim
  · intro j' _ hne
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact (h (Finset.mem_univ j)).elim

def evalBar (i : Fin s.n) : LinearDual A (pr.P₁ i) →ₗ[R] (∀ j : Fin s.n, Fin (pr.Q j i) → A ⧸ Ring.jacobson A) where
  toFun φ j t := Ideal.Quotient.mk (Ring.jacobson A)
    (φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩)))
  map_add' _ _ := by ext j t; exact map_add (Ideal.Quotient.mk (Ring.jacobson A)) _ _
  map_smul' r φ := by
    ext j t
    change Ideal.Quotient.mk (Ring.jacobson A) (algebraMap R A r * φ.toLinearMap _) =
      r • Ideal.Quotient.mk (Ring.jacobson A) (φ.toLinearMap _)
    rw [← Algebra.smul_def]; rfl

lemma evalBar_eq_zero_iff (i : Fin s.n) (φ : LinearDual A (pr.P₁ i)) :
    pr.evalBar i φ = 0 ↔ ∀ x : pr.P₁ i, φ.toLinearMap x ∈ Ring.jacobson A := by
  constructor
  · intro h0 x
    rw [pr.P₁_sum_basis i x, map_sum]
    refine Submodule.sum_mem (Ring.jacobson A) fun j _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem (Ring.jacobson A) fun t _ => ?_
    rw [map_smul, smul_eq_mul]
    exact (Ring.jacobson A).mul_mem_left _
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrFun h0 j) t))
  · intro hall; ext j t; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hall _)

lemma evalBar_dualMap_eq_zero (i : Fin s.n) (φ : LinearDual A (s.P i)) :
    pr.evalBar i (dualMap (pr.f_i i) φ) = 0 := by
  rw [pr.evalBar_eq_zero_iff]
  intro x
  change φ.toLinearMap (pr.f_i i x) ∈ Ring.jacobson A
  have hmem : pr.f_i i x ∈ Ring.jacobson A • (⊤ : Submodule A (s.P i)) := by
    rw [← s.JP_eq_Jtop i]
    have h1 : pr.f_i i x ∈ LinearMap.ker (s.JP i).mkQ := (pr.hf_min i).2.2.2.1 ▸ ⟨x, rfl⟩
    rw [Submodule.ker_mkQ] at h1; exact h1
  refine Submodule.smul_induction_on hmem ?_ ?_
  · intro j hj z _; rw [map_smul, smul_eq_mul]; exact (Ring.jacobson A).mul_mem_right _ hj
  · intro u v hu hv; rw [map_add]; exact (Ring.jacobson A).add_mem hu hv

lemma evalBar_eq_zero_span (i : Fin s.n) (φ : LinearDual A (pr.P₁ i)) (h0 : pr.evalBar i φ = 0) :
    ∃ (g : ∀ j : Fin s.n, Fin (pr.Q j i) → A)
      (ψ : ∀ j : Fin s.n, Fin (pr.Q j i) → LinearDual A (pr.P₁ i)),
      (∀ j t, g j t ∈ Ring.jacobson A) ∧
      φ = ∑ j : Fin s.n, ∑ t : Fin (pr.Q j i), MulOpposite.op (g j t) • ψ j t := by
  let g : ∀ j : Fin s.n, Fin (pr.Q j i) → A := fun j t =>
    φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩))
  let proj : ∀ j : Fin s.n, Fin (pr.Q j i) → LinearDual A (pr.P₁ i) := fun j t =>
    ⟨{ toFun := fun x => (x j t : A), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }⟩
  refine ⟨g, proj, fun j t => (pr.evalBar_eq_zero_iff i φ).mp h0 _, ?_⟩
  apply congrArg LinearDual.mk
  refine LinearMap.ext fun x => ?_
  have hsum_apply : ∀ {ι : Type} (u : Finset ι) (F : ι → LinearDual A (pr.P₁ i)),
      (∑ r ∈ u, F r).toLinearMap x = ∑ r ∈ u, (F r).toLinearMap x := fun u F => by
    induction u using Finset.cons_induction with
    | empty => rfl
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (F a).toLinearMap x + (∑ r ∈ u, F r).toLinearMap x = _
      rw [ih]
  change φ.toLinearMap x = (∑ j : Fin s.n, ∑ t : Fin (pr.Q j i), MulOpposite.op (g j t) • proj j t).toLinearMap x
  rw [hsum_apply]
  conv_lhs => rw [pr.P₁_sum_basis i x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsum_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

noncomputable def liftCorner (k i : Fin s.n)
    (v : ∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) : LinearDual A (pr.P₁ i) :=
  (pr.eDualPi i).symm fun j t =>
    let a := (Ideal.Quotient.mk_surjective (v j t).1).choose
    ⟨{ toFun := fun x => (x : A) * (s.e j * a * s.e k)
       map_add' := fun x y => add_mul (x : A) (y : A) _
       map_smul' := fun b x => mul_assoc b (x : A) _ }⟩

lemma evalBar_liftCorner (k i : Fin s.n)
    (v : ∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) (j : Fin s.n) (t : Fin (pr.Q j i)) :
    pr.evalBar i (pr.liftCorner k i v) j t = (v j t).1 := by
  let π : A →+* A ⧸ Ring.jacobson A := Ideal.Quotient.mk (Ring.jacobson A)
  let fn : ∀ j' : Fin s.n, Fin (pr.Q j' i) → LinearDual A (s.P j') := fun j' t' =>
    let a := (Ideal.Quotient.mk_surjective (v j' t').1).choose
    ⟨{ toFun := fun x => (x : A) * (s.e j' * a * s.e k)
       map_add' := fun x y => add_mul (x : A) (y : A) _
       map_smul' := fun b x => mul_assoc b (x : A) _ }⟩
  have hcomp : pr.eDualPi i (pr.liftCorner k i v) = fn := (pr.eDualPi i).apply_symm_apply fn
  have hjt : (pr.eDualPi i (pr.liftCorner k i v) j t).toLinearMap ⟨s.e j, s.e_idem j⟩ =
      (fn j t).toLinearMap ⟨s.e j, s.e_idem j⟩ :=
    LinearMap.congr_fun (congrArg LinearDual.toLinearMap (congrFun (congrFun hcomp j) t))
      ⟨s.e j, s.e_idem j⟩
  change π ((pr.eDualPi i (pr.liftCorner k i v) j t).toLinearMap ⟨s.e j, s.e_idem j⟩) = (v j t).1
  rw [hjt]
  change π (s.e j * (s.e j * (Ideal.Quotient.mk_surjective (v j t).1).choose * s.e k)) = (v j t).1
  rw [map_mul, map_mul, map_mul, (Ideal.Quotient.mk_surjective (v j t).1).choose_spec,
    s.e_mk j, s.e_mk k, ← mul_assoc (s.c ⟨j, s.idx0 j⟩), ← mul_assoc (s.c ⟨j, s.idx0 j⟩),
    s.c_idem, (v j t).2.1, (v j t).2.2]

lemma soc_kill_of_evalBar_eq_zero {E : Type u} [AddCommGroup E] [Module R E] (i : Fin s.n)
    (ψ : ARTranslate R A E (pr.f_i i)) (hsoc : ∀ j ∈ Ring.jacobson A, j • ψ = 0)
    (φ : LinearDual A (pr.P₁ i)) (h0 : pr.evalBar i φ = 0) :
    ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ) = 0 := by
  obtain ⟨g, ξ, hgJ, heq⟩ := pr.evalBar_eq_zero_span i φ h0
  rw [heq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h1 := congrArg (fun η : ARTranslate R A E (pr.f_i i) =>
    η.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ (ξ j t))) (hsoc (g j t) (hgJ j t))
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  exact h1

def toBar (k i : Fin s.n) :
    LinearDual A (pr.P₁ i) →ₗ[R] (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) where
  toFun φ j t :=
    ⟨s.c ⟨j, s.idx0 j⟩ * pr.evalBar i φ j t * s.c ⟨k, s.idx0 k⟩,
     by rw [← mul_assoc, ← mul_assoc, s.c_idem],
     by rw [mul_assoc, s.c_idem]⟩
  map_add' φ₁ φ₂ := by
    ext j t
    change s.c ⟨j, s.idx0 j⟩ * (pr.evalBar i φ₁ j t + pr.evalBar i φ₂ j t) * s.c ⟨k, s.idx0 k⟩ =
      s.c ⟨j, s.idx0 j⟩ * pr.evalBar i φ₁ j t * s.c ⟨k, s.idx0 k⟩ +
      s.c ⟨j, s.idx0 j⟩ * pr.evalBar i φ₂ j t * s.c ⟨k, s.idx0 k⟩
    noncomm_ring
  map_smul' r φ := by
    ext j t
    change s.c ⟨j, s.idx0 j⟩ * pr.evalBar i (r • φ) j t * s.c ⟨k, s.idx0 k⟩ =
      r • (s.c ⟨j, s.idx0 j⟩ * pr.evalBar i φ j t * s.c ⟨k, s.idx0 k⟩)
    rw [map_smul, Pi.smul_apply, Pi.smul_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (pr.evalBar i φ j t)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s.c ⟨j, s.idx0 j⟩)
    obtain ⟨c1, hc1⟩ := Ideal.Quotient.mk_surjective (s.c ⟨k, s.idx0 k⟩)
    rw [← ha, ← hb, ← hc1]
    have hmul : b * (algebraMap R A r * a) * c1 = algebraMap R A r * (b * a * c1) := by
      calc b * (algebraMap R A r * a) * c1
          = (b * algebraMap R A r) * a * c1 := by rw [← mul_assoc b]
        _ = (algebraMap R A r * b) * a * c1 := by rw [Algebra.commutes]
        _ = algebraMap R A r * (b * a * c1) := by simp only [mul_assoc]
    have h1 : r • (Ideal.Quotient.mk (Ring.jacobson A) b * Ideal.Quotient.mk (Ring.jacobson A) a *
        Ideal.Quotient.mk (Ring.jacobson A) c1) =
        Ideal.Quotient.mk (Ring.jacobson A) (r • (b * a * c1)) := by
      rw [← map_mul, ← map_mul]; rfl
    have h2 : r • Ideal.Quotient.mk (Ring.jacobson A) a =
        Ideal.Quotient.mk (Ring.jacobson A) (r • a) := rfl
    rw [h1, h2, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, hmul]

lemma eqvSocTauInv_ker_le {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :
    (LinearMap.range (dualMap (pr.f_i i))).restrictScalars R ≤ LinearMap.ker (α.comp (pr.toBar k i)) := by
  rintro _ ⟨φ, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  have h0 : pr.toBar k i (dualMap (pr.f_i i) φ) = 0 := by
    ext j t
    change s.c ⟨j, s.idx0 j⟩ * pr.evalBar i (dualMap (pr.f_i i) φ) j t * s.c ⟨k, s.idx0 k⟩ = 0
    rw [pr.evalBar_dualMap_eq_zero i φ]; simp
  rw [h0, map_zero]

noncomputable def eqvSocTauInvMatlis {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :
    ARTranslate R A E (pr.f_i i) :=
  ⟨((LinearMap.range (dualMap (pr.f_i i))).restrictScalars R).liftQ
    (α.comp (pr.toBar k i)) (pr.eqvSocTauInv_ker_le k i α)⟩

lemma eqvSocTauInvMatlis_apply {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E)
    (φ : LinearDual A (pr.P₁ i)) :
    (pr.eqvSocTauInvMatlis k i α).toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ) =
      α (pr.toBar k i φ) := rfl

lemma eqvSocTauInvMatlis_soc {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :
    ∀ j ∈ Ring.jacobson A, j • pr.eqvSocTauInvMatlis k i α = 0 := fun j hj => by
  let π : A →+* A ⧸ Ring.jacobson A := Ideal.Quotient.mk (Ring.jacobson A)
  apply congrArg MatlisDual.mk
  refine LinearMap.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (pr.eqvSocTauInvMatlis k i α).toLinearMap
    ((LinearMap.range (dualMap (pr.f_i i))).mkQ (MulOpposite.op j • φ)) = 0
  rw [pr.eqvSocTauInvMatlis_apply]
  have h0 : pr.toBar k i (MulOpposite.op j • φ) = 0 := by
    ext r t
    change s.c ⟨r, s.idx0 r⟩ * π (φ.toLinearMap _ * j) * s.c ⟨k, s.idx0 k⟩ = 0
    have hj0 : π j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
    rw [map_mul, hj0, mul_zero, mul_zero, zero_mul]
  rw [h0, map_zero]

lemma eqvSocTauInvMatlis_ek {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :
    s.e k • pr.eqvSocTauInvMatlis k i α = pr.eqvSocTauInvMatlis k i α := by
  let π : A →+* A ⧸ Ring.jacobson A := Ideal.Quotient.mk (Ring.jacobson A)
  apply congrArg MatlisDual.mk
  refine LinearMap.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (pr.eqvSocTauInvMatlis k i α).toLinearMap
    ((LinearMap.range (dualMap (pr.f_i i))).mkQ (MulOpposite.op (s.e k) • φ)) =
    (pr.eqvSocTauInvMatlis k i α).toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ)
  rw [pr.eqvSocTauInvMatlis_apply, pr.eqvSocTauInvMatlis_apply]
  congr 1; ext r t
  change s.c ⟨r, s.idx0 r⟩ * π (φ.toLinearMap _ * s.e k) * s.c ⟨k, s.idx0 k⟩ =
    s.c ⟨r, s.idx0 r⟩ * π (φ.toLinearMap _) * s.c ⟨k, s.idx0 k⟩
  rw [map_mul, s.e_mk k, mul_assoc, mul_assoc, s.c_idem, ← mul_assoc]

noncomputable def eqvSocTauToMap {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (ψ : ARTranslate R A E (pr.f_i i)) (hsoc : ∀ j ∈ Ring.jacobson A, j • ψ = 0) :
    (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E where
  toFun v := ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i v))
  map_add' v w := by
    have hdiff : pr.evalBar i (pr.liftCorner k i (v + w) - (pr.liftCorner k i v + pr.liftCorner k i w)) = 0 := by
      ext j t
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, pr.evalBar_liftCorner,
        Submodule.coe_add, sub_self, Pi.zero_apply]
    have h0 := pr.soc_kill_of_evalBar_eq_zero i ψ hsoc _ hdiff
    rw [map_sub, map_add, ψ.toLinearMap.map_sub, ψ.toLinearMap.map_add, sub_eq_zero] at h0
    exact h0
  map_smul' r v := by
    have hdiff : pr.evalBar i (pr.liftCorner k i (r • v) - r • pr.liftCorner k i v) = 0 := by
      ext j t
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, pr.evalBar_liftCorner,
        Submodule.coe_smul, sub_self, Pi.zero_apply]
    have h0 := pr.soc_kill_of_evalBar_eq_zero i ψ hsoc _ hdiff
    have hmk : (LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i (r • v) - r • pr.liftCorner k i v) =
        (LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i (r • v)) -
        r • (LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i v) := by
      rw [map_sub]; rfl
    rw [hmk, ψ.toLinearMap.map_sub, ψ.toLinearMap.map_smul, sub_eq_zero] at h0
    exact h0

lemma eqvSocTau_left_inv_raw {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (ψ : ARTranslate R A E (pr.f_i i))
    (hsoc : ∀ j ∈ Ring.jacobson A, j • ψ = 0) (hψk : s.e k • ψ = ψ) :
    pr.eqvSocTauInvMatlis k i (pr.eqvSocTauToMap k i ψ hsoc) = ψ := by
  let π : A →+* A ⧸ Ring.jacobson A := Ideal.Quotient.mk (Ring.jacobson A)
  have hmk_eq : ∀ (a b : ARTranslate R A E (pr.f_i i)), a.toLinearMap = b.toLinearMap → a = b := by
    rintro ⟨_⟩ ⟨_⟩ h; exact congrArg MatlisDual.mk h
  refine hmk_eq _ _ (LinearMap.ext fun x => ?_)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (pr.eqvSocTauInvMatlis k i (pr.eqvSocTauToMap k i ψ hsoc)).toLinearMap
      ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ) =
    ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ)
  rw [pr.eqvSocTauInvMatlis_apply]
  change ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i (pr.toBar k i φ))) =
    ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ)
  have hψk' : ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ (MulOpposite.op (s.e k) • φ)) =
      ψ.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ) :=
    congrArg (fun η : ARTranslate R A E (pr.f_i i) =>
      η.toLinearMap ((LinearMap.range (dualMap (pr.f_i i))).mkQ φ)) hψk
  rw [← hψk']
  have hdiff : pr.evalBar i (pr.liftCorner k i (pr.toBar k i φ) - MulOpposite.op (s.e k) • φ) = 0 := by
    ext j t
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, pr.evalBar_liftCorner k i (pr.toBar k i φ) j t]
    change s.c ⟨j, s.idx0 j⟩ * π (φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩))) *
        s.c ⟨k, s.idx0 k⟩ -
      π (φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩)) * s.e k) = 0
    have hje : s.e j * φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩)) =
        φ.toLinearMap (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩)) := by
      have h1 := φ.toLinearMap.map_smul (s.e j) (Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩))
      have h2 : s.e j • (Pi.single j (Pi.single t (⟨s.e j, s.e_idem j⟩ : s.P j)) : pr.P₁ i) =
          Pi.single j (Pi.single t ⟨s.e j, s.e_idem j⟩) := by
        rw [← Pi.single_smul, ← Pi.single_smul]; congr 1; congr 1; exact Subtype.ext (s.e_idem j)
      rw [h2] at h1; exact h1.symm
    rw [map_mul, s.e_mk k, ← s.e_mk j, ← map_mul, hje, sub_self]
  have h0 := pr.soc_kill_of_evalBar_eq_zero i ψ hsoc _ hdiff
  rw [map_sub, ψ.toLinearMap.map_sub, sub_eq_zero] at h0; exact h0

lemma eqvSocTau_right_inv_raw {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n)
    (α : (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :
    pr.eqvSocTauToMap k i (pr.eqvSocTauInvMatlis k i α) (pr.eqvSocTauInvMatlis_soc k i α) = α := by
  refine LinearMap.ext fun v => ?_
  change (pr.eqvSocTauInvMatlis k i α).toLinearMap
    ((LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i v)) = α v
  rw [pr.eqvSocTauInvMatlis_apply]
  congr 1; ext j t
  change s.c ⟨j, s.idx0 j⟩ * pr.evalBar i (pr.liftCorner k i v) j t * s.c ⟨k, s.idx0 k⟩ = (v j t).1
  rw [pr.evalBar_liftCorner k i v j t, (v j t).2.1, (v j t).2.2]

noncomputable def eqvSocTauFlat {E : Type u} [AddCommGroup E] [Module R E] (k i : Fin s.n) :
    letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
    letI : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
    eSocFlat R (s.e k) (ARTranslate R A E (pr.f_i i)) ≃ₗ[R]
      ((∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) →ₗ[R] E) :=
  letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
  letI : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
  { toFun := fun x => pr.eqvSocTauToMap k i x.1 x.2.1
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => LinearMap.ext fun v =>
      matlisDual_rsmul_apply R r x.1 ((LinearMap.range (dualMap (pr.f_i i))).mkQ (pr.liftCorner k i v))
    invFun := fun α => ⟨pr.eqvSocTauInvMatlis k i α, pr.eqvSocTauInvMatlis_soc k i α,
      pr.eqvSocTauInvMatlis_ek k i α⟩
    left_inv := fun x => Subtype.ext (pr.eqvSocTau_left_inv_raw k i x.1 x.2.1 x.2.2)
    right_inv := fun α => pr.eqvSocTau_right_inv_raw k i α }

lemma soc_tau_flat_len {E : Type u} [AddCommGroup E] [Module R E]
    (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E) (k i : Fin s.n) :
    letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
    letI : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
    Module.length R (eSocFlat R (s.e k) (ARTranslate R A E (pr.f_i i))) =
      ((pr.Q k i * s.d k : ℕ) : ℕ∞) := by
  letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
  letI : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
  rw [(pr.eqvSocTauFlat (E := E) k i).length_eq]
  have hfin_V : IsFiniteLength R (∀ j : Fin s.n, Fin (pr.Q j i) → s.cornerBar j k) :=
    isFiniteLength_pi_of_fintype _ fun j => isFiniteLength_pi_of_fintype _ fun _ => s.fin_cornerBar j k
  rw [length_hom_eq_length hE hfin_V, Module.length_pi_of_fintype, Finset.sum_eq_single k]
  · rw [Module.length_pi_of_fintype]
    have hd : Module.length R (s.cornerBar k k) = (s.d k : ℕ∞) :=
      (ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_cornerBar k k))).symm
    simp [hd, Nat.cast_mul]
  · intro j _ hne
    rw [Module.length_pi_of_fintype]
    have := s.cornerBar_subsingleton_of_ne j k hne
    simp [Module.length_eq_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma len_eSocFlat_P (k j : Fin s.n) :
    Module.length R (eSocFlat R (s.e k) (s.P j)) = ((pr.Rmat k j * s.d k : ℕ) : ℕ∞) := by
  let eqv : eSocFlat R (s.e k) (s.P j) ≃ₗ[R] eSub R (s.e k) (∀ r : Fin s.n, Fin (pr.Rmat r j) → s.S r) :=
    { toFun := fun x =>
        ⟨pr.eSocP j ⟨x.1, x.2.1⟩, by
          show s.e k • pr.eSocP j ⟨x.1, x.2.1⟩ = pr.eSocP j ⟨x.1, x.2.1⟩
          rw [← map_smul]
          exact congrArg (pr.eSocP j) (Subtype.ext x.2.2)⟩
      map_add' := fun x y => Subtype.ext (map_add (pr.eSocP j) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩)
      map_smul' := fun r x => Subtype.ext (by
        have hx : x.1 ∈ socA A (s.P j) := x.2.1
        change pr.eSocP j ⟨r • x.1, (r • x).2.1⟩ = r • pr.eSocP j ⟨x.1, hx⟩
        have hsub : (⟨r • x.1, (r • x).2.1⟩ : socA A (s.P j)) = algebraMap R A r • ⟨x.1, hx⟩ :=
          Subtype.ext (algebraMap_smul A r x.1).symm
        rw [hsub, map_smul]
        funext r_idx t
        exact algebraMap_smul A r ((pr.eSocP j ⟨x.1, hx⟩) r_idx t))
      invFun := fun y =>
        ⟨((pr.eSocP j).symm y.1).1, ((pr.eSocP j).symm y.1).2,
         congrArg Subtype.val (by
           show s.e k • (pr.eSocP j).symm y.1 = (pr.eSocP j).symm y.1
           rw [← map_smul, y.2])⟩
      left_inv := fun x => Subtype.ext (by
        show ((pr.eSocP j).symm (pr.eSocP j ⟨x.1, x.2.1⟩)).1 = x.1
        rw [(pr.eSocP j).symm_apply_apply])
      right_inv := fun y => Subtype.ext ((pr.eSocP j).apply_symm_apply y.1) }
  rw [submodule_linearEquiv_length_eq R eqv]
  exact s.len_eSub_pi_S (fun r => pr.Rmat r j) k

lemma len_eSocFlat_P₁ (k i : Fin s.n) :
    Module.length R (eSocFlat R (s.e k) (pr.P₁ i)) =
      (((∑ j : Fin s.n, pr.Rmat k j * pr.Q j i) * s.d k : ℕ) : ℕ∞) := by
  let eqv : eSocFlat R (s.e k) (pr.P₁ i) ≃ₗ[R]
      (∀ j : Fin s.n, Fin (pr.Q j i) → eSocFlat R (s.e k) (s.P j)) :=
    { toFun := fun x j t =>
        ⟨x.1 j t, fun a ha => congrFun (congrFun (x.2.1 a ha) j) t,
         congrFun (congrFun x.2.2 j) t⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g =>
        ⟨fun j t => (g j t).1,
         fun a ha => funext fun j => funext fun t => (g j t).2.1 a ha,
         funext fun j => funext fun t => (g j t).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eqv.length_eq, Module.length_pi_of_fintype]
  simp_rw [Module.length_pi_of_fintype, pr.len_eSocFlat_P k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring

lemma eq2 {E : Type u} [AddCommGroup E] [Module R E]
    (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    (homega : ∀ i : Fin s.n, Nonempty (LinearMap.ker (pr.f_i i) ≃ₗ[A] ARTranslate R A E (pr.f_i i))) :
    ∀ k i : Fin s.n, pr.Q k i ≤ ∑ j : Fin s.n, pr.Rmat k j * pr.Q j i ∧
      ∑ j : Fin s.n, pr.Rmat k j * pr.Q j i ≤ pr.Q k i + pr.Rmat k i := fun k i => by
  letI : Module R (ARTranslate R A E (pr.f_i i)) := instModuleRMatlisDual R
  letI : IsScalarTower R A (ARTranslate R A E (pr.f_i i)) := instIsScalarTowerRMatlisDual R
  let fsoc_k : eSocFlat R (s.e k) (pr.P₁ i) →ₗ[R] eSocFlat R (s.e k) (s.P i) :=
    { toFun := fun x =>
        ⟨pr.f_i i x.1, fun j hj => by rw [← map_smul, x.2.1 j hj, map_zero],
         by rw [← map_smul, x.2.2]⟩
      map_add' := fun x y => Subtype.ext (map_add (pr.f_i i) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        show pr.f_i i (r • x.1) = r • pr.f_i i x.1
        rw [← algebraMap_smul A r x.1, ← algebraMap_smul A r (pr.f_i i x.1), map_smul]) }
  let eIso := (homega i).some
  let hker_eqv : LinearMap.ker fsoc_k ≃ₗ[R] eSocFlat R (s.e k) (ARTranslate R A E (pr.f_i i)) :=
    { toFun := fun x =>
        ⟨eIso ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩,
         fun j hj => by
           rw [← map_smul]
           have h0 : j • (⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩ : LinearMap.ker (pr.f_i i)) = 0 :=
             Subtype.ext (x.1.2.1 j hj)
           rw [h0, map_zero],
         by
           rw [← map_smul]
           have h1 : s.e k • (⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩ : LinearMap.ker (pr.f_i i)) =
               ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩ := Subtype.ext x.1.2.2
           rw [h1]⟩
      map_add' := fun x y => Subtype.ext (map_add eIso
        ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
        ⟨y.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp y.2)⟩)
      map_smul' := fun r x => Subtype.ext (by
        show eIso (r • (⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩ : LinearMap.ker (pr.f_i i))) =
          r • eIso ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
        rw [← algebraMap_smul A r, ← algebraMap_smul A r, map_smul])
      invFun := fun y =>
        ⟨⟨(eIso.symm y.1).1,
          fun j hj => congrArg Subtype.val (by
            show j • eIso.symm y.1 = 0
            rw [← map_smul, y.2.1 j hj, map_zero]),
          congrArg Subtype.val (by
            show s.e k • eIso.symm y.1 = eIso.symm y.1
            rw [← map_smul, y.2.2])⟩,
         LinearMap.mem_ker.mpr (Subtype.ext (eIso.symm y.1).2)⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        show (eIso.symm (eIso ⟨x.1.1, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩)).1 = x.1.1
        rw [eIso.symm_apply_apply]))
      right_inv := fun y => Subtype.ext (eIso.apply_symm_apply y.1) }
  obtain ⟨h1, h2⟩ := length_le_of_linearMap_ker_range R fsoc_k hker_eqv
  rw [pr.len_eSocFlat_P₁ k i, pr.soc_tau_flat_len hE k i] at h1
  rw [pr.len_eSocFlat_P₁ k i, pr.soc_tau_flat_len hE k i, pr.len_eSocFlat_P k i] at h2
  rw [← Nat.cast_add] at h2
  have h1' : pr.Q k i * s.d k ≤ (∑ j : Fin s.n, pr.Rmat k j * pr.Q j i) * s.d k := Nat.cast_le.mp h1
  have h2' : (∑ j : Fin s.n, pr.Rmat k j * pr.Q j i) * s.d k ≤ pr.Q k i * s.d k + pr.Rmat k i * s.d k :=
    Nat.cast_le.mp h2
  rw [← add_mul] at h2'
  exact ⟨Nat.le_of_mul_le_mul_right h1' (s.d_pos k), Nat.le_of_mul_le_mul_right h2' (s.d_pos k)⟩

lemma Q_pos_imp_Ctilde_pos (k i : Fin s.n) (hQgt : 0 < pr.Q k i) : 0 < s.Ctilde k i := by
  have hlen_gt : 0 < Module.length R (eSub R (s.e k) (∀ j : Fin s.n, Fin (pr.Q j i) → s.S j)) := by
    rw [s.len_eSub_pi_S (fun j => pr.Q j i) k]
    exact Nat.cast_pos.mpr (Nat.mul_pos hQgt (s.d_pos k))
  have hle1 : Module.length R (eSub R (s.e k) (s.JP i ⧸ (Ring.jacobson A • (⊤ : Submodule A (s.JP i))))) ≤
      Module.length R (eSub R (s.e k) (s.JP i)) :=
    Module.length_le_of_surjective
      (eSubMap R (e := s.e k) (Ring.jacobson A • (⊤ : Submodule A (s.JP i))).mkQ)
      (eSubMap_surjective R (s.e_idem k) (Submodule.mkQ_surjective _))
  have hle2 : Module.length R (eSub R (s.e k) (s.JP i)) ≤ Module.length R (eSub R (s.e k) (s.P i)) :=
    Module.length_le_of_injective
      (eSubMap R (e := s.e k) (s.JP i).subtype)
      (eSubMap_injective R (Submodule.subtype_injective _))
  have hpos : 0 < Module.length R (eSub R (s.e k) (s.P i)) := by
    rw [← (eSubCongr R (pr.eJPq i)).length_eq] at hlen_gt
    exact lt_of_lt_of_le hlen_gt (hle1.trans hle2)
  rw [(s.eSubPEquiv k i).length_eq, s.Ctilde_eq k i] at hpos
  exact Nat.cast_pos.mp hpos

lemma reach (Sset : Finset (Fin s.n)) (hQ0 : ∀ k ∉ Sset, ∀ j ∈ Sset, pr.Q k j = 0) :
    ∀ k ∉ Sset, ∀ j ∈ Sset, s.Ctilde k j = 0 ∧ pr.Rmat k j = 0 := by
  set J := Ring.jacobson A
  let π : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hpow : ∀ r : ℕ, ∀ k ∉ Sset, ∀ j ∈ Sset, ∀ a : A, s.e k * a = a → a * s.e j = a → a ∈ J ^ r := by
    intro r
    induction r with
    | zero => intro _ _ _ _ _ _ _; rw [J.pow_zero, Ideal.one_eq_top]; trivial
    | succ r ih =>
      intro k hk j hj a hka haj
      have hne : k ≠ j := fun h => hk (h ▸ hj)
      have haJ : a ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : π a = s.c ⟨k, s.idx0 k⟩ * π a * s.c ⟨j, s.idx0 j⟩ := by
          rw [← s.e_mk k, ← s.e_mk j, ← map_mul, ← map_mul, hka, haj]
        let v : s.cornerBar k j := ⟨s.c ⟨k, s.idx0 k⟩ * π a * s.c ⟨j, s.idx0 j⟩,
          by rw [← mul_assoc, ← mul_assoc, s.c_idem], by rw [mul_assoc, s.c_idem]⟩
        have := s.cornerBar_subsingleton_of_ne k j hne
        rw [h1]; exact congrArg Subtype.val (Subsingleton.elim v 0)
      have ha_range : (⟨a, haj⟩ : s.P j) ∈ LinearMap.range (pr.f_i j) := by
        rw [(pr.hf_min j).2.2.2.1, Submodule.ker_mkQ]; exact haJ
      obtain ⟨y, hy⟩ := ha_range
      have ha_eq : a = ∑ m' : Fin s.n, ∑ t : Fin (pr.Q m' j),
          (s.e k * (y m' t : A)) * (pr.f_i j (Pi.single m' (Pi.single t ⟨s.e m', s.e_idem m'⟩)) : A) := by
        have h1 : a = s.e k * (pr.f_i j y : A) := by rw [hy]; exact hka.symm
        conv_lhs => rw [h1, pr.P₁_sum_basis j y]
        rw [map_sum, Submodule.coe_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [map_sum, Submodule.coe_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]; simp only [Submodule.coe_smul, smul_eq_mul, mul_assoc]
      rw [ha_eq, J.pow_succ]
      refine Submodule.sum_mem _ fun m' _ => Submodule.sum_mem _ fun t _ => ?_
      have hm'_in : m' ∈ Sset := by
        by_contra hm'_out
        have h0 : pr.Q m' j = 0 := hQ0 m' hm'_out j hj
        exact absurd t.isLt (by omega)
      have hb_mem : s.e k * (y m' t : A) ∈ J ^ r :=
        ih k hk m' hm'_in (s.e k * (y m' t : A)) (by rw [← mul_assoc, s.e_idem k]) (by rw [mul_assoc, (y m' t).2])
      have hw_mem : (pr.f_i j (Pi.single m' (Pi.single t ⟨s.e m', s.e_idem m'⟩)) : A) ∈ J := by
        have h1 : pr.f_i j (Pi.single m' (Pi.single t ⟨s.e m', s.e_idem m'⟩)) ∈ LinearMap.ker (s.JP j).mkQ :=
          (pr.hf_min j).2.2.2.1 ▸ ⟨_, rfl⟩
        rw [Submodule.ker_mkQ] at h1; exact h1
      exact Ideal.mul_mem_mul hb_mem hw_mem
  intro k hk j hj
  have hC0 : s.Ctilde k j = 0 := by
    have : Subsingleton (s.cornerA k j) := ⟨fun ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩ => Subtype.ext (by
      change a = b
      have ha0 : a = 0 := Ideal.mem_bot.mp (s.hJN ▸ hpow s.N k hk j hj a ha1 ha2)
      have hb0 : b = 0 := Ideal.mem_bot.mp (s.hJN ▸ hpow s.N k hk j hj b hb1 hb2)
      rw [ha0, hb0])⟩
    have hlen : Module.length R (s.cornerA k j) = 0 := Module.length_eq_zero
    rw [s.Ctilde_eq k j] at hlen
    exact Nat.cast_eq_zero.mp hlen
  have hR0 : pr.Rmat k j = 0 := by
    have hle : Module.length R (eSub R (s.e k) (socA A (s.P j))) ≤
        Module.length R (eSub R (s.e k) (s.P j)) :=
      Module.length_le_of_injective
        (eSubMap R (e := s.e k) (socA A (s.P j)).subtype)
        (eSubMap_injective R (Submodule.subtype_injective _))
    rw [pr.len_eSub_socP k j, (s.eSubPEquiv k j).length_eq, s.Ctilde_eq k j, hC0, Nat.cast_zero] at hle
    have h0 : pr.Rmat k j * s.d k = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle)
    exact (Nat.mul_eq_zero.mp h0).resolve_right (s.d_pos k).ne'
  exact ⟨hC0, hR0⟩

lemma self_injective_of_R_eq_id {E : Type u} [AddCommGroup E] [Module R E]
    (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    (hR_id : ∀ k i : Fin s.n, pr.Rmat k i = if k = i then 1 else 0) :
    Module.Injective A A := by
  have : Module.Injective R E := hE.1
  let I_mod : Fin s.n → Type u := fun i => MatlisDual R A E (LinearDual A (s.P i))
  have : Module.Injective A (MatlisDual R A E (LinearDual A A)) :=
    injective_matlisDual_linearDual_self R
  let eDualA : LinearDual A A ≃ₗ[Aᵐᵒᵖ] (∀ i : Fin s.n, Fin (s.m i) → LinearDual A (s.P i)) :=
    { toFun := fun φ i t =>
        ⟨{ toFun := fun x => φ.toLinearMap (s.eDecomp.symm (Pi.single i (Pi.single t x)))
           map_add' := fun x y => by rw [Pi.single_add, Pi.single_add, map_add, map_add]
           map_smul' := fun a x => by rw [Pi.single_smul, Pi.single_smul, map_smul, map_smul]; rfl }⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ψ =>
        ⟨{ toFun := fun a => ∑ i : Fin s.n, ∑ t : Fin (s.m i), (ψ i t).toLinearMap (s.eDecomp a i t)
           map_add' := fun a b => by
             simp_rw [map_add]; simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
           map_smul' := fun b a => by
             simp_rw [map_smul]
             change ∑ i : Fin s.n, ∑ t : Fin (s.m i), (ψ i t).toLinearMap (b • s.eDecomp a i t) =
               b * ∑ i : Fin s.n, ∑ t : Fin (s.m i), (ψ i t).toLinearMap (s.eDecomp a i t)
             simp_rw [map_smul, smul_eq_mul, Finset.mul_sum] }⟩
      left_inv := fun ⟨φ⟩ => by
        apply congrArg LinearDual.mk
        refine LinearMap.ext fun a => ?_
        change ∑ i : Fin s.n, ∑ t : Fin (s.m i), φ (s.eDecomp.symm (Pi.single i (Pi.single t (s.eDecomp a i t)))) = φ a
        simp_rw [← map_sum]
        congr 1
        apply s.eDecomp.injective; rw [s.eDecomp.apply_symm_apply]
        ext i t; simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact (h (Finset.mem_univ t)).elim
        · intro j _ hne; refine Finset.sum_eq_zero fun r _ => ?_; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      right_inv := fun ψ => by
        ext i t; apply congrArg LinearDual.mk; refine LinearMap.ext fun x => ?_
        change ∑ j : Fin s.n, ∑ r : Fin (s.m j),
            (ψ j r).toLinearMap (s.eDecomp (s.eDecomp.symm (Pi.single i (Pi.single t x))) j r) =
          (ψ i t).toLinearMap x
        simp only [s.eDecomp.apply_symm_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ t)).elim
        · intro j _ hne; refine Finset.sum_eq_zero fun r _ => ?_; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ i)).elim }
  have heDualA_R : ∀ (r : R) (φ : LinearDual A A), eDualA (r • φ) = r • eDualA φ := fun r φ =>
    calc eDualA (r • φ) = eDualA ((r • (1 : Aᵐᵒᵖ)) • φ) := by rw [smul_assoc, one_smul]
      _ = (r • (1 : Aᵐᵒᵖ)) • eDualA φ := eDualA.map_smul _ _
      _ = r • eDualA φ := by rw [smul_assoc, one_smul]
  have heDualA_symm_R : ∀ (r : R) (ψ : ∀ i : Fin s.n, Fin (s.m i) → LinearDual A (s.P i)),
      eDualA.symm (r • ψ) = r • eDualA.symm ψ := fun r ψ =>
    calc eDualA.symm (r • ψ) = eDualA.symm ((r • (1 : Aᵐᵒᵖ)) • ψ) := by rw [smul_assoc, one_smul]
      _ = (r • (1 : Aᵐᵒᵖ)) • eDualA.symm ψ := eDualA.symm.map_smul _ _
      _ = r • eDualA.symm ψ := by rw [smul_assoc, one_smul]
  let eMatlisDecomp : MatlisDual R A E (LinearDual A A) ≃ₗ[A] (∀ i : Fin s.n, Fin (s.m i) → I_mod i) :=
    { toFun := fun ψ i t =>
        ⟨{ toFun := fun φ => ψ.toLinearMap (eDualA.symm (Pi.single i (Pi.single t φ)))
           map_add' := fun _ _ => by rw [Pi.single_add, Pi.single_add, map_add, map_add]
           map_smul' := fun r φ => by
             change ψ.toLinearMap (eDualA.symm (Pi.single i (Pi.single t (r • φ)))) = _
             rw [Pi.single_smul, Pi.single_smul, heDualA_symm_R, map_smul]; rfl }⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a ψ => by
        ext i t; apply congrArg MatlisDual.mk; refine LinearMap.ext fun φ => ?_
        change ψ.toLinearMap (MulOpposite.op a • eDualA.symm (Pi.single i (Pi.single t φ))) =
          ψ.toLinearMap (eDualA.symm (Pi.single i (Pi.single t (MulOpposite.op a • φ))))
        rw [Pi.single_smul, Pi.single_smul, eDualA.symm.map_smul]
      invFun := fun ξ =>
        ⟨{ toFun := fun φ => ∑ i : Fin s.n, ∑ t : Fin (s.m i), (ξ i t).toLinearMap (eDualA φ i t)
           map_add' := fun φ₁ φ₂ => by
             simp_rw [map_add]; simp_rw [Pi.add_apply, map_add, Finset.sum_add_distrib]
           map_smul' := fun r φ => by
             simp_rw [heDualA_R, Pi.smul_apply, map_smul, Finset.smul_sum]; rfl }⟩
      left_inv := fun ⟨ψ⟩ => by
        apply congrArg MatlisDual.mk; refine LinearMap.ext fun φ => ?_
        change ∑ i : Fin s.n, ∑ t : Fin (s.m i),
            ψ (eDualA.symm (Pi.single i (Pi.single t (eDualA φ i t)))) = ψ φ
        simp_rw [← map_sum]
        congr 1
        apply eDualA.injective; rw [eDualA.apply_symm_apply]
        ext i t; simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact (h (Finset.mem_univ t)).elim
        · intro j _ hne; refine Finset.sum_eq_zero fun r _ => ?_; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      right_inv := fun ξ => by
        ext i t; apply congrArg MatlisDual.mk; refine LinearMap.ext fun φ => ?_
        change ∑ j : Fin s.n, ∑ r : Fin (s.m j),
            (ξ j r).toLinearMap (eDualA (eDualA.symm (Pi.single i (Pi.single t φ))) j r) =
          (ξ i t).toLinearMap φ
        simp only [eDualA.apply_symm_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single t]
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ t)).elim
        · intro j _ hne; refine Finset.sum_eq_zero fun r _ => ?_; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ i)).elim }
  have hI_inj : ∀ i : Fin s.n, Module.Injective A (I_mod i) := fun i => by
    let inc0 : I_mod i →ₗ[A] (∀ j : Fin s.n, Fin (s.m j) → I_mod j) :=
      { toFun := fun ξ => Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) ξ)
        map_add' := fun ξ₁ ξ₂ => by
          show Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) (ξ₁ + ξ₂)) =
            Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) ξ₁) +
            Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) ξ₂)
          rw [Pi.single_add, Pi.single_add]
        map_smul' := fun a ξ => by
          show Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) (a • ξ)) =
            a • Pi.single (M := fun j => Fin (s.m j) → I_mod j) i (Pi.single (s.idx0 i) ξ)
          rw [Pi.single_smul, Pi.single_smul] }
    let inc : I_mod i →ₗ[A] MatlisDual R A E (LinearDual A A) :=
      eMatlisDecomp.symm.toLinearMap.comp inc0
    let ret : MatlisDual R A E (LinearDual A A) →ₗ[A] I_mod i :=
      { toFun := fun ψ => eMatlisDecomp ψ i (s.idx0 i)
        map_add' := fun _ _ => rfl
        map_smul' := fun a ψ => by
          change eMatlisDecomp (a • ψ) i (s.idx0 i) = a • eMatlisDecomp ψ i (s.idx0 i)
          rw [map_smul]; rfl }
    have hri : ret.comp inc = LinearMap.id := LinearMap.ext fun ξ => by
      change eMatlisDecomp (eMatlisDecomp.symm (Pi.single i (Pi.single (s.idx0 i) ξ))) i (s.idx0 i) = ξ
      rw [eMatlisDecomp.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_same]
    exact injective_of_retract inc ret hri
  have hExists_inj : ∀ i : Fin s.n, ∃ φ : s.P i →ₗ[A] I_mod i, Function.Injective φ := fun i => by
    have hne_bar : Nontrivial (s.cornerBar i i) := by
      have hlen : 0 < Module.length R (s.cornerBar i i) := by
        have : Module.length R (s.cornerBar i i) = (s.d i : ℕ∞) :=
          (ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_cornerBar i i))).symm
        rw [this]; exact Nat.cast_pos.mpr (s.d_pos i)
      exact Module.length_pos_iff.mp hlen
    have hne_hom : Nontrivial (s.cornerBar i i →ₗ[R] E) := by
      rw [← Module.length_pos_iff (R := R), length_hom_eq_length hE (s.fin_cornerBar i i)]
      exact Module.length_pos
    obtain ⟨α, hα_ne⟩ := exists_ne (0 : s.cornerBar i i →ₗ[R] E)
    have hα_val : ∃ v : s.cornerBar i i, α v ≠ 0 := by
      by_contra hall; push Not at hall; exact hα_ne (LinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hα_val
    set J := Ring.jacobson A
    let π : A →+* A ⧸ J := Ideal.Quotient.mk J
    let toBarI : LinearDual A (s.P i) →ₗ[R] s.cornerBar i i :=
      { toFun := fun φ =>
          ⟨s.c ⟨i, s.idx0 i⟩ * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩,
           by rw [← mul_assoc, ← mul_assoc, s.c_idem], by rw [mul_assoc, s.c_idem]⟩
        map_add' := fun φ₁ φ₂ => by
          apply Subtype.ext
          change s.c ⟨i, s.idx0 i⟩ * π (φ₁.toLinearMap ⟨s.e i, s.e_idem i⟩ +
              φ₂.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩ =
            s.c ⟨i, s.idx0 i⟩ * π (φ₁.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩ +
            s.c ⟨i, s.idx0 i⟩ * π (φ₂.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩
          rw [map_add]; noncomm_ring
        map_smul' := fun r φ => by
          apply Subtype.ext
          change s.c ⟨i, s.idx0 i⟩ * π (algebraMap R A r * φ.toLinearMap ⟨s.e i, s.e_idem i⟩) *
              s.c ⟨i, s.idx0 i⟩ =
            r • (s.c ⟨i, s.idx0 i⟩ * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩)
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s.c ⟨i, s.idx0 i⟩)
          rw [← hb]
          have hmul : b * (algebraMap R A r * φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * b =
              algebraMap R A r * (b * φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * b) := by
            calc b * (algebraMap R A r * φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * b
                = (b * algebraMap R A r) * φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * b := by rw [← mul_assoc b]
              _ = (algebraMap R A r * b) * φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * b := by rw [Algebra.commutes]
              _ = algebraMap R A r * (b * φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * b) := by simp only [mul_assoc]
          have h1 : r • (π b * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * π b) =
              π (r • (b * φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * b)) := by
            rw [← map_mul, ← map_mul]; rfl
          rw [h1, Algebra.smul_def, ← map_mul, ← map_mul, hmul] }
    let ψ₀ : I_mod i := ⟨α.comp toBarI⟩
    have hψ₀_soc : ∀ j ∈ J, j • ψ₀ = 0 := fun j hj => by
      apply congrArg MatlisDual.mk; refine LinearMap.ext fun φ => ?_
      change α (toBarI (MulOpposite.op j • φ)) = 0
      have h0 : toBarI (MulOpposite.op j • φ) = 0 := by
        apply Subtype.ext
        change s.c ⟨i, s.idx0 i⟩ * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * j) * s.c ⟨i, s.idx0 i⟩ = 0
        have hj0 : π j = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
        rw [map_mul, hj0, mul_zero, mul_zero, zero_mul]
      rw [h0, map_zero]
    have hψ₀_ei : s.e i • ψ₀ = ψ₀ := by
      apply congrArg MatlisDual.mk; refine LinearMap.ext fun φ => ?_
      change α (toBarI (MulOpposite.op (s.e i) • φ)) = α (toBarI φ)
      congr 1; apply Subtype.ext
      change s.c ⟨i, s.idx0 i⟩ * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩ * s.e i) * s.c ⟨i, s.idx0 i⟩ =
        s.c ⟨i, s.idx0 i⟩ * π (φ.toLinearMap ⟨s.e i, s.e_idem i⟩) * s.c ⟨i, s.idx0 i⟩
      rw [map_mul, s.e_mk i, mul_assoc, mul_assoc, s.c_idem, ← mul_assoc]
    have hψ₀_ne : ψ₀ ≠ 0 := fun h0 => by
      obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective v₀.1
      let φ₀ : LinearDual A (s.P i) :=
        ⟨{ toFun := fun x => (x : A) * (s.e i * a₀ * s.e i)
           map_add' := fun x y => add_mul (x : A) (y : A) _
           map_smul' := fun b x => mul_assoc b (x : A) _ }⟩
      have htoBar : toBarI φ₀ = v₀ := by
        apply Subtype.ext
        change s.c ⟨i, s.idx0 i⟩ * π (s.e i * (s.e i * a₀ * s.e i)) * s.c ⟨i, s.idx0 i⟩ = v₀.1
        rw [map_mul, map_mul, map_mul, ha₀, s.e_mk i, v₀.2.1, v₀.2.2, v₀.2.1, v₀.2.1, v₀.2.2]
      have h1 : ψ₀.toLinearMap φ₀ = 0 := by rw [h0]; rfl
      change α (toBarI φ₀) = 0 at h1
      rw [htoBar] at h1; exact hv₀ h1
    let mP : s.P i →ₗ[A] I_mod i :=
      { toFun := fun x => (x : A) • ψ₀
        map_add' := fun x y => add_smul (x : A) (y : A) ψ₀
        map_smul' := fun a x => mul_smul a (x : A) ψ₀ }
    have hmP_ker : s.JP i ≤ LinearMap.ker mP := fun ⟨a, _⟩ ha => by
      rw [LinearMap.mem_ker]; exact hψ₀_soc a ha
    let mS : s.S i →ₗ[A] I_mod i := (s.JP i).liftQ mP hmP_ker
    have hmS_ne : mS ≠ 0 := fun h0 => by
      have h1 : mS (Submodule.Quotient.mk ⟨s.e i, s.e_idem i⟩) = 0 := by rw [h0]; rfl
      change s.e i • ψ₀ = 0 at h1
      rw [hψ₀_ei] at h1; exact hψ₀_ne h1
    have : IsSimpleModule A (s.S i) := s.S_simple i
    have hmS_inj : Function.Injective mS := by
      rw [← LinearMap.ker_eq_bot]
      rcases ((isSimpleModule_iff A (s.S i)).mp this).eq_bot_or_eq_top (LinearMap.ker mS) with hk | hk
      · exact hk
      · exfalso; apply hmS_ne
        exact LinearMap.ext fun z => LinearMap.mem_ker.mp (hk.symm ▸ Submodule.mem_top)
    let eSocS : socA A (s.P i) ≃ₗ[A] s.S i :=
      (pr.eSocP i).trans
        { toFun := fun g => g i ⟨0, by rw [hR_id i i, if_pos rfl]; omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x j t => by
            by_cases hji : j = i
            · subst hji; exact x
            · exfalso; have h0 : pr.Rmat j i = 0 := by rw [hR_id j i, if_neg hji]
              exact absurd t.isLt (by omega)
          left_inv := fun g => by
            ext j t
            by_cases hji : j = i
            · subst hji; simp only [↓reduceDIte]; congr 1
              have h1 : pr.Rmat j j = 1 := by rw [hR_id j j, if_pos rfl]
              apply Fin.ext; dsimp; omega
            · exfalso; have h0 : pr.Rmat j i = 0 := by rw [hR_id j i, if_neg hji]
              exact absurd t.isLt (by omega)
          right_inv := fun _ => by simp }
    have : Module.Injective A (I_mod i) := hI_inj i
    let ι_soc : socA A (s.P i) →ₗ[A] I_mod i := mS.comp eSocS.toLinearMap
    have hι_soc_inj : Function.Injective ι_soc := hmS_inj.comp eSocS.injective
    obtain ⟨φ, hφ⟩ := Module.Injective.extension_property A (I_mod i) (socA A (s.P i)) (s.P i)
      (socA A (s.P i)).subtype (Submodule.subtype_injective _) ι_soc
    refine ⟨φ, ?_⟩
    rw [← LinearMap.ker_eq_bot]
    by_contra hker_ne
    have hArtP : IsArtinian A (s.P i) :=
      isArtinian_A_of_isArtinian_R (isArtinian_of_isFiniteLength (s.fin_P i))
    have hwf : WellFounded ((· < ·) : Submodule A (s.P i) → Submodule A (s.P i) → Prop) :=
      (isArtinian_iff A (s.P i)).mp hArtP
    let Snonempty : Set (Submodule A (s.P i)) := { K | K ≤ LinearMap.ker φ ∧ K ≠ ⊥ }
    have hSn : Snonempty.Nonempty := ⟨LinearMap.ker φ, le_rfl, hker_ne⟩
    let M₀ := hwf.min Snonempty hSn
    have hM₀_mem : M₀ ∈ Snonempty := hwf.min_mem Snonempty hSn
    have hM₀_atom : IsAtom M₀ := by
      refine ⟨hM₀_mem.2, fun K hK => ?_⟩
      by_contra hK_ne
      exact hwf.not_lt_min Snonempty ⟨(le_of_lt hK).trans hM₀_mem.1, hK_ne⟩ hK
    have : IsSimpleModule A M₀ := isSimpleModule_iff_isAtom.mpr hM₀_atom
    have hM₀_le_soc : M₀ ≤ socA A (s.P i) := fun x hx j hj => by
      have h1 := Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator A M₀ hj) ⟨x, hx⟩
      exact congrArg Subtype.val h1
    have hex_nz : ∃ x ∈ M₀, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hM₀_mem.2
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨x, hxM₀, hx_ne0⟩ := hex_nz
    have hxsoc : x ∈ socA A (s.P i) := hM₀_le_soc hxM₀
    have hφx : φ x = 0 := LinearMap.mem_ker.mp (hM₀_mem.1 hxM₀)
    have hιx : ι_soc ⟨x, hxsoc⟩ = 0 := by
      have := LinearMap.congr_fun hφ ⟨x, hxsoc⟩
      simpa [LinearMap.comp_apply] using this.symm.trans hφx
    exact hx_ne0 (congrArg Subtype.val (hι_soc_inj (hιx.trans (map_zero ι_soc).symm)))
  -- Compare weighted R-lengths
  letI : ∀ i : Fin s.n, Module R (I_mod i) := fun i => instModuleRMatlisDual R
  have : ∀ i : Fin s.n, IsScalarTower R A (I_mod i) := fun i => instIsScalarTowerRMatlisDual R
  letI : Module R (MatlisDual R A E (LinearDual A A)) := instModuleRMatlisDual R
  have : IsScalarTower R A (MatlisDual R A E (LinearDual A A)) := instIsScalarTowerRMatlisDual R
  have hlen_I_eq : ∀ i, Module.length R (I_mod i) = Module.length R (LinearDual A (s.P i)) := fun i => by
    rw [(matlisDualToHomEquiv R).length_eq]
    exact length_hom_eq_length hE (s.fin_dualP i)
  have hfin_I : ∀ i, IsFiniteLength R (I_mod i) := fun i => by
    rw [← Module.length_ne_top_iff, hlen_I_eq i, Module.length_ne_top_iff]
    exact s.fin_dualP i
  have hle_len : ∀ i, (Module.length R (s.P i)).toNat ≤ (Module.length R (I_mod i)).toNat := fun i => by
    obtain ⟨φ, hφ_inj⟩ := hExists_inj i
    let φR : s.P i →ₗ[R] I_mod i :=
      { toFun := φ, map_add' := φ.map_add, map_smul' := fun r x => by
          change φ (r • x) = r • φ x; rw [← algebraMap_smul A r x, map_smul, algebraMap_smul] }
    have hle := Module.length_le_of_injective φR hφ_inj
    rw [← ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_P i)),
      ← ENat.natCast_toNat (Module.length_ne_top_iff.mpr (hfin_I i))] at hle
    exact Nat.cast_le.mp hle
  have hsum_eq : ∑ i : Fin s.n, s.m i * (Module.length R (s.P i)).toNat =
      ∑ i : Fin s.n, s.m i * (Module.length R (I_mod i)).toNat := by
    let eDecompR : A ≃ₗ[R] (∀ i : Fin s.n, Fin (s.m i) → s.P i) :=
      { toFun := s.eDecomp, map_add' := s.eDecomp.map_add,
        map_smul' := fun r a => by
          rw [← algebraMap_smul A r a, s.eDecomp.map_smul]
          ext i t; exact (Algebra.smul_def r _).symm
        invFun := s.eDecomp.symm, left_inv := s.eDecomp.left_inv, right_inv := s.eDecomp.right_inv }
    let eMatlisDecompR : MatlisDual R A E (LinearDual A A) ≃ₗ[R] (∀ i : Fin s.n, Fin (s.m i) → I_mod i) :=
      { toFun := eMatlisDecomp, map_add' := eMatlisDecomp.map_add,
        map_smul' := fun r ψ => by
          ext i t; change eMatlisDecomp ((algebraMap R A r) • ψ) i t = (algebraMap R A r) • eMatlisDecomp ψ i t
          rw [map_smul]; rfl
        invFun := eMatlisDecomp.symm, left_inv := eMatlisDecomp.left_inv, right_inv := eMatlisDecomp.right_inv }
    let eDualSelfR : LinearDual A A ≃ₗ[R] A :=
      { toFun := fun φ => φ.toLinearMap 1, map_add' := fun _ _ => rfl,
        map_smul' := fun r φ => by change algebraMap R A r * φ.toLinearMap 1 = r • φ.toLinearMap 1; rw [Algebra.smul_def]
        invFun := fun a => ⟨{ toFun := fun x => x * a, map_add' := fun x y => add_mul x y a,
                              map_smul' := fun b x => mul_assoc b x a }⟩
        left_inv := fun ⟨φ⟩ => congrArg LinearDual.mk (LinearMap.ext fun x => by
          change x * φ 1 = φ x; conv_rhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul])
        right_inv := fun a => one_mul a }
    have hfin_dualA : IsFiniteLength R (LinearDual A A) :=
      LinearEquiv.isFiniteLength eDualSelfR.symm (ArtinSetup.fin_A (R := R) (A := A))
    have hlen_top_eq : Module.length R A = Module.length R (MatlisDual R A E (LinearDual A A)) := by
      rw [(matlisDualToHomEquiv R).length_eq, length_hom_eq_length hE hfin_dualA, eDualSelfR.length_eq]
    rw [eDecompR.length_eq, eMatlisDecompR.length_eq, Module.length_pi_of_fintype,
      Module.length_pi_of_fintype] at hlen_top_eq
    have hL : (∑ i : Fin s.n, Module.length R (Fin (s.m i) → s.P i)) =
        ((∑ i : Fin s.n, s.m i * (Module.length R (s.P i)).toNat : ℕ) : ℕ∞) := by
      simp_rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_P i))]
    have hR' : (∑ i : Fin s.n, Module.length R (Fin (s.m i) → I_mod i)) =
        ((∑ i : Fin s.n, s.m i * (Module.length R (I_mod i)).toNat : ℕ) : ℕ∞) := by
      simp_rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, ENat.natCast_toNat (Module.length_ne_top_iff.mpr (hfin_I i))]
    rw [hL, hR'] at hlen_top_eq
    exact Nat.cast_inj.mp hlen_top_eq
  have hlen_eq : ∀ i : Fin s.n, Module.length R (s.P i) = Module.length R (I_mod i) := fun i => by
    have hnat_eq : (Module.length R (s.P i)).toNat = (Module.length R (I_mod i)).toNat := by
      by_contra hne
      have hlt : (Module.length R (s.P i)).toNat < (Module.length R (I_mod i)).toNat :=
        lt_of_le_of_ne (hle_len i) hne
      have hsum_lt : ∑ j : Fin s.n, s.m j * (Module.length R (s.P j)).toNat <
          ∑ j : Fin s.n, s.m j * (Module.length R (I_mod j)).toNat :=
        Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left (s.m j) (hle_len j))
          ⟨i, Finset.mem_univ i, Nat.mul_lt_mul_of_pos_left hlt (s.hm_pos i)⟩
      omega
    rw [← ENat.natCast_toNat (Module.length_ne_top_iff.mpr (s.fin_P i)),
      ← ENat.natCast_toNat (Module.length_ne_top_iff.mpr (hfin_I i)), hnat_eq]
  have hP_inj : ∀ i : Fin s.n, Module.Injective A (s.P i) := fun i => by
    obtain ⟨φ, hφ_inj⟩ := hExists_inj i
    let φR : s.P i →ₗ[R] I_mod i :=
      { toFun := φ, map_add' := φ.map_add, map_smul' := fun r x => by
          change φ (r • x) = r • φ x; rw [← algebraMap_smul A r x, map_smul, algebraMap_smul] }
    have hφ_surj : Function.Surjective φ := by
      have : IsArtinian R (I_mod i) := isArtinian_of_isFiniteLength (hfin_I i)
      have : IsNoetherian R (I_mod i) := isNoetherian_of_isFiniteLength (hfin_I i)
      have htop : LinearMap.range φR = ⊤ := by
        by_contra hne_top
        have hlt : Module.length R (LinearMap.range φR) < Module.length R (I_mod i) := Submodule.length_lt hne_top
        have heq : Module.length R (LinearMap.range φR) = Module.length R (s.P i) :=
          (LinearEquiv.ofInjective φR hφ_inj).symm.length_eq
        rw [heq, hlen_eq i] at hlt
        exact lt_irrefl _ hlt
      intro y
      have hy : y ∈ LinearMap.range φR := htop.symm ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, hx⟩
    let ePI : s.P i ≃ₗ[A] I_mod i := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have : Module.Injective A (I_mod i) := hI_inj i
    exact Module.Injective.of_ringEquiv (RingEquiv.refl A) ePI.symm
  haveI : ∀ i : Fin s.n, Module.Injective A (s.P i) := hP_inj
  haveI : ∀ i : Fin s.n, Module.Injective A (Fin (s.m i) → s.P i) := fun i => Module.Injective.pi A _
  haveI : Module.Injective A (∀ i : Fin s.n, Fin (s.m i) → s.P i) := Module.Injective.pi A _
  exact Module.Injective.of_ringEquiv (RingEquiv.refl A) s.eDecomp.symm

end ArtinPres

lemma artin_self_injective_of_omega2_iso_tau
    (R A : Type u) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A]
    (E : Type u) [AddCommGroup E] [Module R E]
    (hE : IsInjectiveEnvelope R (R ⧸ Ring.jacobson R) E)
    (hHyp : ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
      ∃ (P₀ P₁ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀)
        (_ : AddCommGroup P₁) (_ : Module A P₁)
        (f : P₁ →ₗ[A] P₀) (p : P₀ →ₗ[A] S),
        IsMinimalProjectivePresentation f p ∧
        Nonempty (LinearMap.ker f ≃ₗ[A] ARTranslate R A E f)) :
    Module.Injective A A := by
  by_cases hsub : Subsingleton A
  · exact ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨s⟩ := ArtinSetup.build R A
  obtain ⟨pr⟩ := ArtinPres.build s
  have homega : ∀ i : Fin s.n, Nonempty (LinearMap.ker (pr.f_i i) ≃ₗ[A] ARTranslate R A E (pr.f_i i)) := fun i => by
    have : IsSimpleModule A (s.S i) := s.S_simple i
    obtain ⟨P₀', P₁', _, _, _, _, f', p', hmin', hiso'⟩ := hHyp (s.S i)
    exact minimalPresentation_iso_ker_arTranslate (pr.hf_min i) hmin' hiso'
  have hR_id : ∀ k i : Fin s.n, pr.Rmat k i = if k = i then 1 else 0 :=
    matrix_R_eq_id s.d s.d_pos s.Ctilde pr.Q pr.Rmat
      (pr.eq1 hE homega)
      (fun k i => (pr.eq2 hE homega k i).1)
      (fun k i => (pr.eq2 hE homega k i).2)
      pr.Q_pos_imp_Ctilde_pos
      pr.reach
  exact pr.self_injective_of_R_eq_id hE hR_id

end ArtinSetupSection

end OMA_Proof_mo_314352

theorem OMA.solution : type_of% @OMA.S_mo_314352.main :=
  OMA_Proof_mo_314352.artin_self_injective_of_omega2_iso_tau
