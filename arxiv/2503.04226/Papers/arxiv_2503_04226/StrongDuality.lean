module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.ConstrainedMinimization

/-!
# Strong Duality and Stable Strong Duality Characterizations for `(P)`

This module establishes the weak$^\star$-closure inclusion, the strong duality
characterization, and the stable strong duality characterization from Section 6.1 of Nguyen
Dinh, Miguel A. Goberna, and Michel Volle, *Primal
and Dual Characterizations for Farkas type Lemmas in Terms of Closedness Criteria*
(`arXiv:2503.04226v1`, `DGV_25_3_3.tex:2548–2710`), stated on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04226.closure_epigraph_fenchelConjugate_add_dualConeK_subset`,
  `Papers.arxiv_2503_04226.closure_epigraph_fenchelConjugate_add_dualConeK_subset_inter_preimage`:
  weak$^\star$-closure inclusion
  $\overline{\mathrm{epi}\,f^\star + K} \subseteq
  \mathrm{epi}\,(f + \delta_{\mathbb{A}^{-1}(D) \cap C})^\star$.
- `Papers.arxiv_2503_04226.strongDuality_imp_isClosedRegarding_vertical`,
  `Papers.arxiv_2503_04226.isClosedRegarding_vertical_imp_strongDuality`,
  `Papers.arxiv_2503_04226.strongDuality_iff_isClosedRegarding_vertical`: characterization of
  strong duality $\inf (P) = \max (P')$ via weak$^\star$-closedness of $\mathrm{epi}\,f^\star + K$
  regarding $\{0_{X'}\} \times \mathbb{R}$.
- `Papers.arxiv_2503_04226.StableStrongDuality`,
  `Papers.arxiv_2503_04226.stableStrongDuality_def`,
  `Papers.arxiv_2503_04226.stableStrongDuality_imp_isClosed`,
  `Papers.arxiv_2503_04226.isClosed_imp_stableStrongDuality`,
  `Papers.arxiv_2503_04226.stableStrongDuality_iff_isClosed`: characterization of stable strong
  duality across all continuous linear perturbations $x' \in \mathrm{WeakDual}\,\mathbb{R}\,X$ via
  weak$^\star$-closedness of $\mathrm{epi}\,f^\star + K$.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Weak$^\star$-closure inclusion and forward strong/stable-strong duality -/

section ClosureInclusionAndForwardDuality

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Unconditional weak$^\star$-closure inclusion
$\overline{\mathrm{epi}\,f^\star + K} \subseteq
\mathrm{epi}\,(f + \delta_{\mathbb{A}^{-1}(D) \cap C})^\star$. -/
theorem closure_epigraph_fenchelConjugate_add_dualConeK_subset
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    closure (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D) ⊆
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
        charIndicator (A ⁻¹' D ∩ C))) := by
  have hcl_epi : IsClosed
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
        charIndicator (A ⁻¹' D ∩ C)))) :=
    TauCeti.isClosed_epigraph_fenchelConjugate_weakDual _
  rw [hcl_epi.closure_subset_iff, dualConeK_def]
  rintro _ ⟨⟨u', s⟩, hu's, _, ⟨⟨w', ry⟩, hw'ry, ⟨v', t⟩, hv't, rfl⟩, rfl⟩
  rw [mem_epigraph_iff] at hu's hv't
  rw [mem_dualSetLambda_iff] at hw'ry
  rcases hw'ry with ⟨y', rfl : w' = A.weakDualMap y', hry⟩
  have hf_bot : ∀ x, f x ≠ ⊥ := by
    intro x hbot
    have htop := TauCeti.fenchelConjugate_eq_top_of_eq_bot
      ((TauCeti.weakDualPairing ℝ X).flip) hbot u'
    rw [htop] at hu's
    exact not_lt_of_ge hu's (EReal.coe_lt_top s)
  change (u' + (A.weakDualMap y' + v'), s + (ry + t)) ∈
    epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
      charIndicator (A ⁻¹' D ∩ C)))
  rw [mem_epigraph_iff, TauCeti.fenchelConjugate_le_iff]
  intro x
  rw [Pi.add_apply, TauCeti.weakDualPairing_flip_apply]
  by_cases hx : x ∈ A ⁻¹' D ∩ C
  · rw [charIndicator_of_mem hx, add_zero]
    have hus : ((u' x : ℝ) : EReal) - f x ≤ (s : EReal) := by
      have h :=
        (TauCeti.sub_le_fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f x u').trans hu's
      rwa [TauCeti.weakDualPairing_flip_apply] at h
    have hvt : v' x ≤ t := by
      have h := (le_supportFun ((TauCeti.weakDualPairing ℝ X).flip) hx.2 v').trans hv't
      rw [TauCeti.weakDualPairing_flip_apply] at h
      exact EReal.coe_le_coe_iff.mp h
    have hyry : y' (A x) ≤ ry := by
      have h := le_supportFun ((TauCeti.weakDualPairing ℝ Y).flip) hx.1 y'
      rw [TauCeti.weakDualPairing_flip_apply, hry] at h
      exact EReal.coe_le_coe_iff.mp h
    have hadd_x : (u' + (A.weakDualMap y' + v')) x = u' x + (y' (A x) + v' x) := by
      have h1 : (u' + (A.weakDualMap y' + v')) x = u' x + (A.weakDualMap y' x + v' x) := rfl
      rw [h1, A.weakDualMap_apply]
    rw [hadd_x]
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => simp
    | coe rf =>
      rw [hfx, ← EReal.coe_sub] at hus
      rw [← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hus])
  · rw [charIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top]
    exact bot_le

/-- Symmetric-intersection form of `closure_epigraph_fenchelConjugate_add_dualConeK_subset` for
$C \cap \mathbb{A}^{-1}(D)$. -/
theorem closure_epigraph_fenchelConjugate_add_dualConeK_subset_inter_preimage
    (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    closure (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D) ⊆
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
        charIndicator (C ∩ A ⁻¹' D))) := by
  rw [Set.inter_comm C (A ⁻¹' D)]
  exact closure_epigraph_fenchelConjugate_add_dualConeK_subset A C D f

/-- Forward implication $\mathrm{(i)} \Longrightarrow \mathrm{(ii)}$ of the strong duality
characterization: for $f \in \Gamma(X)$ and nonempty $C \subseteq X$, $D \subseteq Y$, strong
duality implies that $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed regarding
$\{0_{X'}\} \times \mathbb{R}$. -/
theorem strongDuality_imp_isClosedRegarding_vertical
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hsd : StrongDuality A C D f) :
    (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.univ) := by
  rw [strongDuality_def] at hsd
  rcases hsd with ⟨u', v', y', huv, hopt_eq⟩
  rw [Set.isClosedRegarding_iff]
  rintro ⟨w', s⟩ ⟨hw', -⟩ hz_cl
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have hz_epi :=
    closure_epigraph_fenchelConjugate_add_dualConeK_subset_inter_preimage A C D f hz_cl
  rw [mem_epigraph_iff, fenchelConjugate_add_charIndicator_eq_neg_biInf hf.ne_bot] at hz_epi
  have hbiInf :
      (⨅ x ∈ C ∩ A ⁻¹' D, (f x - (((0 : WeakDual ℝ X) x : ℝ) : EReal))) =
        primalOptVal A C D f := by
    rw [primalOptVal_def]
    refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
    have h0 : (0 : WeakDual ℝ X) x = 0 := rfl
    simp [h0]
  rw [hbiInf, hopt_eq, neg_neg] at hz_epi
  exact mem_epigraph_fenchelConjugate_add_dualConeK_of_le hf.nonempty_effectiveDomain hCne hDne
    huv (by simpa [add_zero] using hz_epi)

/-- **Stable strong duality** for $(P)$: for every continuous linear perturbation
$x' \in \mathrm{WeakDual}\,\mathbb{R}\,X$, strong duality holds for the linearly perturbed
problem $\inf_{x \in C \cap \mathbb{A}^{-1}(D)} [f(x) - \langle x', x \rangle]$. -/
def StableStrongDuality (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) : Prop :=
  ∀ x' : WeakDual ℝ X,
    ∃ (u' v' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
      u' + v' = -A.weakDualMap y' ∧
      (⨅ x ∈ C ∩ A ⁻¹' D, (f x - ((x' x : ℝ) : EReal))) =
        -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')

/-- Definitional unfolding of `StableStrongDuality`. -/
theorem stableStrongDuality_def (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    StableStrongDuality A C D f =
      (∀ x' : WeakDual ℝ X,
        ∃ (u' v' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
          u' + v' = -A.weakDualMap y' ∧
          (⨅ x ∈ C ∩ A ⁻¹' D, (f x - ((x' x : ℝ) : EReal))) =
            -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f (u' + x') +
              supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
              supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y')) := by rfl

/-- Forward implication $\mathrm{(i)} \Longrightarrow \mathrm{(ii)}$ of the stable strong duality
characterization: for $f \in \Gamma(X)$ and nonempty $C \subseteq X$, $D \subseteq Y$, stable
strong duality implies that $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed. -/
theorem stableStrongDuality_imp_isClosed
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hssd : StableStrongDuality A C D f) :
    IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D) := by
  rw [stableStrongDuality_def] at hssd
  have heq :
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A C D =
        epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) (f +
          charIndicator (C ∩ A ⁻¹' D))) := by
    refine Set.Subset.antisymm
      (subset_closure.trans
        (closure_epigraph_fenchelConjugate_add_dualConeK_subset_inter_preimage A C D f)) ?_
    rintro ⟨x', s⟩ hxs
    rw [mem_epigraph_iff, fenchelConjugate_add_charIndicator_eq_neg_biInf hf.ne_bot] at hxs
    obtain ⟨u', v', y', huv, hval⟩ := hssd x'
    rw [hval, neg_neg] at hxs
    exact mem_epigraph_fenchelConjugate_add_dualConeK_of_le hf.nonempty_effectiveDomain hCne hDne
      huv hxs
  rw [heq]
  exact TauCeti.isClosed_epigraph_fenchelConjugate_weakDual _

end ClosureInclusionAndForwardDuality

/-! ### Complete strong duality and stable strong duality characterizations -/

section StrongAndStableDualityCharacterizations

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]

/-- Converse implication $\mathrm{(ii)} \Longrightarrow \mathrm{(i)}$ of the strong duality
characterization: if $f \in \Gamma(X)$, $C \subseteq X$ and $D \subseteq Y$ are closed convex sets,
$\inf (P) \neq +\infty$, and $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed regarding
$\{0_{X'}\} \times \mathbb{R}$, then strong duality holds between $(P)$ and $(P')$. -/
theorem isClosedRegarding_vertical_imp_strongDuality
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hopt : primalOptVal A C D f ≠ ⊤)
    (hcl : (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D).IsClosedRegarding
      (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.univ)) :
    StrongDuality A C D f := by
  by_cases hbot : primalOptVal A C D f = ⊥
  · exact strongDuality_of_primalOptVal_eq_bot hbot
  · have hfeas := nonempty_feas_of_primalOptVal_ne_top hopt
    let α : ℝ := (primalOptVal A C D f).toReal
    have hα_eq : primalOptVal A C D f = (α : EReal) := (EReal.coe_toReal hopt hbot).symm
    obtain ⟨u', _, v', _, y', _, hsum_le, huv⟩ :=
      exists_dual_certificate_of_forall_coe_le hf hCconv hCcl hDconv hDcl hfeas α
        (fun _ hx ↦ hα_eq ▸ primalOptVal_le_of_mem hx)
        (hcl.mono_right (Set.singleton_subset_iff.mpr ⟨rfl, trivial⟩))
    have hge : primalOptVal A C D f ≤
        -(fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f u' +
          supportFun ((TauCeti.weakDualPairing ℝ X).flip) C v' +
          supportFun ((TauCeti.weakDualPairing ℝ Y).flip) D y') := by
      have hneg := EReal.neg_le_neg_iff.mpr hsum_le
      rw [← EReal.coe_neg, neg_neg] at hneg
      exact hα_eq ▸ hneg
    rw [strongDuality_def]
    exact ⟨u', v', y', huv,
      le_antisymm hge (neg_fenchelConjugate_add_supportFun_le_primalOptVal huv)⟩

/-- **Strong duality characterization for $(P)$.** When $f \in \Gamma(X)$, $C \subseteq X$ and
$D \subseteq Y$ are closed convex sets, and $\inf (P) \neq +\infty$, strong duality holds if and
only if $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed regarding
$\{0_{X'}\} \times \mathbb{R}$. -/
theorem strongDuality_iff_isClosedRegarding_vertical
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hopt : primalOptVal A C D f ≠ ⊤) :
    StrongDuality A C D f ↔
      (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A C D).IsClosedRegarding
        (({(0 : WeakDual ℝ X)} : Set (WeakDual ℝ X)) ×ˢ Set.univ) := by
  obtain ⟨x₀, ⟨hx₀C, hx₀D⟩, _⟩ := nonempty_feas_of_primalOptVal_ne_top hopt
  exact ⟨strongDuality_imp_isClosedRegarding_vertical hf ⟨x₀, hx₀C⟩ ⟨A x₀, hx₀D⟩,
    isClosedRegarding_vertical_imp_strongDuality hf hCconv hCcl hDconv hDcl hopt⟩

/-- Converse implication $\mathrm{(ii)} \Longrightarrow \mathrm{(i)}$ of the stable strong duality
characterization: if $f \in \Gamma(X)$, $C \subseteq X$ and $D \subseteq Y$ are closed convex sets,
$\inf (P) \neq +\infty$, and $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed, then stable strong
duality holds for $(P)$. -/
theorem isClosed_imp_stableStrongDuality
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hopt : primalOptVal A C D f ≠ ⊤)
    (hcl : IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
      dualConeK A C D)) :
    StableStrongDuality A C D f := by
  obtain ⟨x₀, hx₀CB, hx₀Dom⟩ := nonempty_feas_of_primalOptVal_ne_top hopt
  rw [stableStrongDuality_def]
  intro x'
  let fx' : X → EReal := fun x ↦ f x - ((x' x : ℝ) : EReal)
  have hfx'_gamma : InGamma fx' := by
    have h0 := hf.sub_affine x' 0
    have heq : (fun x : X ↦ f x + (((-x' x - 0 : ℝ)) : EReal)) = fx' := by
      ext x; dsimp [fx']; rw [sub_zero, ← sub_eq_add_neg]
    rwa [heq] at h0
  have hopt_x' : primalOptVal A C D fx' ≠ ⊤ := by
    have hx₀_top : f x₀ ≠ ⊤ := mem_effectiveDomain_iff.mp hx₀Dom
    have hfx'₀_lt : fx' x₀ < ⊤ := by
      dsimp [fx']; rw [← EReal.coe_toReal hx₀_top (hf.ne_bot x₀), ← EReal.coe_sub]
      exact EReal.coe_lt_top _
    exact ne_of_lt ((primalOptVal_le_of_mem hx₀CB).trans_lt hfx'₀_lt)
  have hepi_preimage :
      epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) fx') +
        dualConeK A C D =
        (fun p : WeakDual ℝ X × ℝ ↦ (p.1 + x', p.2)) ⁻¹'
          (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
            dualConeK A C D) := by
    ext ⟨z', s⟩
    rw [Set.mem_preimage]
    constructor
    · rintro ⟨⟨u', r⟩, hu'r, k, hk, hsum⟩
      rw [mem_epigraph_iff, fenchelConjugate_sub_linear] at hu'r
      refine ⟨(u' + x', r), mem_epigraph_iff.mpr hu'r, k, hk, ?_⟩
      ext
      · have hfst : u' + k.1 = z' := congr_arg Prod.fst hsum
        dsimp; rw [← hfst]; abel
      · change r + k.2 = s
        exact congr_arg Prod.snd hsum
    · rintro ⟨⟨w', r⟩, hw'r, k, hk, hsum⟩
      rw [mem_epigraph_iff] at hw'r
      refine ⟨(w' - x', r), ?_, k, hk, ?_⟩
      · rw [mem_epigraph_iff, fenchelConjugate_sub_linear, sub_add_cancel]
        exact hw'r
      · ext
        · have hfst : w' + k.1 = z' + x' := congr_arg Prod.fst hsum
          dsimp
          calc
            w' - x' + k.1 = (w' + k.1) - x' := by abel
            _ = (z' + x') - x' := by rw [hfst]
            _ = z' := by abel
        · change r + k.2 = s
          exact congr_arg Prod.snd hsum
  have hcl_x' :
      IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) fx') +
        dualConeK A C D) := by
    rw [hepi_preimage]
    exact hcl.preimage ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hsd_x' :=
    isClosedRegarding_vertical_imp_strongDuality hfx'_gamma hCconv hCcl hDconv hDcl hopt_x'
      (hcl_x'.isClosedRegarding _)
  rw [strongDuality_def] at hsd_x'
  rcases hsd_x' with ⟨u', v', y', huv, hval⟩
  rw [primalOptVal_def, fenchelConjugate_sub_linear] at hval
  exact ⟨u', v', y', huv, hval⟩

/-- **Stable strong duality characterization for $(P)$.** When $f \in \Gamma(X)$, $C \subseteq X$
and $D \subseteq Y$ are closed convex sets, and $\inf (P) \neq +\infty$, stable strong duality
holds if and only if $\mathrm{epi}\,f^\star + K$ is weak$^\star$-closed. -/
theorem stableStrongDuality_iff_isClosed
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : InGamma f) (hCconv : Convex ℝ C) (hCcl : IsClosed C)
    (hDconv : Convex ℝ D) (hDcl : IsClosed D)
    (hopt : primalOptVal A C D f ≠ ⊤) :
    StableStrongDuality A C D f ↔
      IsClosed (epigraph (fenchelConjugate ((TauCeti.weakDualPairing ℝ X).flip) f) +
        dualConeK A C D) := by
  obtain ⟨x₀, ⟨hx₀C, hx₀D⟩, _⟩ := nonempty_feas_of_primalOptVal_ne_top hopt
  exact ⟨stableStrongDuality_imp_isClosed hf ⟨x₀, hx₀C⟩ ⟨A x₀, hx₀D⟩,
    isClosed_imp_stableStrongDuality hf hCconv hCcl hDconv hDcl hopt⟩

end StrongAndStableDualityCharacterizations

end Papers.arxiv_2503_04226
