module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Koch, Paul J. Truman, "Constructing
   skew bracoids via abelian maps, and solutions to the {Y}ang-{B}axter equation",
   arXiv:2501.17624, https://arxiv.org/abs/2501.17624. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17624.Section2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Strong Left Ideals of $(G, \cdot, \circ)$ (`arXiv:2501.17624`, Section 4)

This module formalizes Section 4 of Alan Koch and Paul J. Truman, *Constructing skew bracoids via
abelian maps, and solutions to the Yang--Baxter equation* (`arXiv:2501.17624`):

- **Proposition `bigDot`**: for $\psi \in \mathrm{Ab}(G)$ and $H \trianglelefteq (G, \cdot)$, $H$
  is a strong left ideal of both $(G, \cdot, \circ)$ (`BiSkew ψ`) and $(G, \cdot', \circ)$
  (`SkewLeftBrace.Opposite (BiSkew ψ)`). Moreover, $H$ is a two-sided ideal of $(G, \cdot, \circ)$
  (equivalently of $(G, \cdot', \circ)$) if and only if $[G, \phi(H)] \le H$.
- **Corollary `bigDotcor`**: for $H \trianglelefteq (G, \cdot)$, $(G, \circ, G/H, \cdot, \odot)$
  and $(G, \circ, G/H, \cdot', \odot)$ are skew bracoids; if $[G, \phi(H)] \not\le H$, then $H$ is
  not an ideal (hence $H$ does not act trivially on $G/H$ and neither quotient bracoid reduces via
  $H$ to a quotient brace on $G/H$).
- **Example `gencase`**: for groups $G_1, G_2$ and abelian maps $\alpha \in \mathrm{Ab}(G_1, G_2)$
  and $\beta \in \mathrm{Ab}(G_2, G_1)$, the map $\psi(g_1, g_2) = (\beta(g_2), \alpha(g_1))$ lies
  in $\mathrm{Ab}(G_1 \times G_2)$, induces the skew bracoid
  $(G_1 \times G_2, \circ, G_2, \cdot, \odot)$ with
  $(g_1, g_2) \odot x_2 = g_2 \alpha(g_1^{-1}) x_2 \alpha(g_1)$ (`prodBracoid`, intertwined with
  the quotient modulo $G_1 \times \{1\}$ via `prodQuotientAddEquiv_smul`), and
  $G_1 \times \{1\}$ is an ideal of $(G_1 \times G_2, \cdot, \circ)$ iff $\alpha(G_1) \le Z(G_2)$.
  Symmetrically, $\{1\} \times G_2 \trianglelefteq G_1 \times G_2$ (`sndSubgroup`) yields the skew
  bracoid $(G_1 \times G_2, \circ, G_1, \cdot, \odot)$ (`prodSndBracoid`) with
  $(g_1, g_2) \odot x_1 = g_1 \beta(g_2^{-1}) x_1 \beta(g_2)$, and $\{1\} \times G_2$ is an ideal
  iff $\beta(G_2) \le Z(G_1)$ (`prod_isIdeal_snd_iff`).
- **Remark 4.4**: when $\beta = 1$, $\mathrm{fix}(\psi) = \{(1, 1)\}$, so $\psi$ is fixed-point
  free and $\phi : (G_1 \times G_2, \circ) \xrightarrow{\sim} (G_1 \times G_2, \cdot)$ is a group
  isomorphism (`prodPhiMulEquivOfTrivBeta`).
- **Proposition 4.5**: for any $\alpha \in \mathrm{Ab}(G_1, G_2)$ and
  $\beta \in \mathrm{Ab}(G_2, G_1)$, $\mathrm{fix}(\psi) \subseteq Z(G_1 \times G_2, \circ)$
  (`prod_fixedSubgroup_le_center_circle`).
- **Examples `permy` and `rep`**: instantiations for an abelian group $G$ acting on
  $\mathrm{Perm}(G)$ via the left regular representation (showing
  $\alpha(G) \not\le Z(\mathrm{Perm}(G))$ when $|G| \ge 3$, and verifying the $|G| \le 2$ boundary
  case) and for a linear representation $\varrho : G \to \mathrm{GL}_n(F)$.
- **Example `possiblyabridgetoofar`**: cyclic product family $G = \prod_{i \in \mathbb{Z}_n} G_i$
  with $\alpha_i \in \mathrm{Ab}(G_i, G_{i+1})$ and $\psi((g_i))_i = \alpha_{i-1}(g_{i-1})$,
  showing that for $n \ge 2$, $[G, \phi(G_0)] \le G_0 \iff \alpha_0(G_0) \le Z(G_1)$.

## Main declarations

- `Papers.arxiv_2501_17624.isStrongLeftIdeal_dot_of_normal`,
  `Papers.arxiv_2501_17624.isStrongLeftIdeal_opp_dot_of_normal`,
  `Papers.arxiv_2501_17624.isStrongLeftIdeal_dot_iff_normal`,
  `Papers.arxiv_2501_17624.isStrongLeftIdeal_opp_dot_iff_normal`,
  `Papers.arxiv_2501_17624.isIdeal_dot_iff_commutatorPhiLe`,
  `Papers.arxiv_2501_17624.isIdeal_opp_dot_iff_commutatorPhiLe`: Proposition 4.1.
- `Papers.arxiv_2501_17624.bigDotBracoid`, `Papers.arxiv_2501_17624.bigDotOppBracoid`,
  `Papers.arxiv_2501_17624.quotientDotBrace`, `Papers.arxiv_2501_17624.quotientOppDotBrace`:
  Corollary 4.2 and quotient braces.
- `Papers.arxiv_2501_17624.prodAbelianMap`, `Papers.arxiv_2501_17624.fstSubgroup`,
  `Papers.arxiv_2501_17624.prodQuotientAddEquiv`,
  `Papers.arxiv_2501_17624.prodQuotientAddEquiv_smul`,
  `Papers.arxiv_2501_17624.prodBracoid`, `Papers.arxiv_2501_17624.prod_isIdeal_fst_iff`,
  `Papers.arxiv_2501_17624.sndSubgroup`, `Papers.arxiv_2501_17624.instNormalSndSubgroup`,
  `Papers.arxiv_2501_17624.prodSndBracoid`, `Papers.arxiv_2501_17624.prodSndBracoid_smul`,
  `Papers.arxiv_2501_17624.prod_isIdeal_snd_iff`,
  `Papers.arxiv_2501_17624.prodPhiMulEquivOfTrivBeta`,
  `Papers.arxiv_2501_17624.prod_fixedSubgroup_le_center_circle`: Example 4.3, Remark 4.4,
  and Proposition 4.5.
- `Papers.arxiv_2501_17624.leftRegAbelianMap`, `Papers.arxiv_2501_17624.leftRegBracoid`,
  `Papers.arxiv_2501_17624.leftReg_not_le_center`, `Papers.arxiv_2501_17624.repBracoid`,
  `Papers.arxiv_2501_17624.cyclicProdAbelianMap`,
  `Papers.arxiv_2501_17624.cyclicProd_commutatorPhiLe_zero_iff`: Examples 4.6, 4.7, and 4.8
  (see `README.md#formalization-notes` for boundary conditions $|G| \ge 3$ and $n \ge 2$).

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` Section 4 (Proposition 4.1, Corollary 4.2, Example 4.3,
  Remark 4.4, Proposition 4.5, Examples 4.6–4.8).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

section BigDot

variable {G : Type*} [Group G] (ψ : AbelianMap G G)

/-- If $H \trianglelefteq (G, \cdot)$, then $H$ is a strong left ideal of $(G, \cdot, \circ)$
(`BiSkew ψ`). -/
theorem isStrongLeftIdeal_dot_of_normal (H : Subgroup G) (hN : H.Normal) :
    (subbraceDotOfNormal ψ H hN).IsStrongLeftIdeal := by
  rw [SkewLeftBrace.Subbrace.isStrongLeftIdeal_iff, SkewLeftBrace.Subbrace.isLeftIdeal_iff]
  refine ⟨fun g h hh ↦ ?_, ⟨fun h hh g ↦ ?_⟩⟩
  · rw [mem_subbraceDotOfNormal, lambdaFun_val]
    have hconj := hN.conj_mem h.val hh (ψ g.val⁻¹)
    rw [map_inv, inv_inv] at hconj
    rw [map_inv]
    exact hconj
  · rw [SkewLeftBrace.Subbrace.mem_toAddSubgroup, mem_subbraceDotOfNormal] at hh ⊢
    exact hN.conj_mem h.val hh g.val

/-- If $H \trianglelefteq (G, \cdot)$, then $H$ is a strong left ideal of $(G, \cdot', \circ)$
(`SkewLeftBrace.Opposite (BiSkew ψ)`). -/
theorem isStrongLeftIdeal_opp_dot_of_normal (H : Subgroup G) (hN : H.Normal) :
    (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN)).IsStrongLeftIdeal :=
  (SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff _).mpr
    (isStrongLeftIdeal_dot_of_normal ψ H hN)

/-- A subgroup $H \le (G, \cdot)$ is a strong left ideal of $(G, \cdot, \circ)$ if and only if
$H \trianglelefteq (G, \cdot)$. -/
theorem isStrongLeftIdeal_dot_iff_normal (H : Subgroup G) :
    (∃ S : SkewLeftBrace.Subbrace (BiSkew ψ),
        (∀ x, x ∈ S ↔ x.val ∈ H) ∧ S.IsStrongLeftIdeal) ↔
      H.Normal := by
  constructor
  · rintro ⟨S, hS, hStrong⟩
    refine ⟨fun h hh g ↦ ?_⟩
    have h1 := hStrong.addNormal.conj_mem (BiSkew.of h) ((hS _).mpr hh) (BiSkew.of g)
    rw [SkewLeftBrace.Subbrace.mem_toAddSubgroup, hS] at h1
    exact h1
  · intro hN
    exact ⟨subbraceDotOfNormal ψ H hN, fun _ ↦ Iff.rfl, isStrongLeftIdeal_dot_of_normal ψ H hN⟩

/-- A subgroup $H \le (G, \cdot)$ is a strong left ideal of $(G, \cdot', \circ)$ if and only if
$H \trianglelefteq (G, \cdot)$. -/
theorem isStrongLeftIdeal_opp_dot_iff_normal (H : Subgroup G) :
    (∃ T : SkewLeftBrace.Subbrace (SkewLeftBrace.Opposite (BiSkew ψ)),
        (∀ y, y ∈ T ↔ y.unop.val ∈ H) ∧ T.IsStrongLeftIdeal) ↔
      H.Normal := by
  rw [← isStrongLeftIdeal_dot_iff_normal ψ H]
  constructor
  · rintro ⟨T, hT, hStrong⟩
    refine ⟨SkewLeftBrace.Opposite.subbraceEquiv.symm T, fun x ↦ ?_, ?_⟩
    · have h1 := SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply T
      have hmem := SkewLeftBrace.Opposite.mem_subbraceEquiv
        (SkewLeftBrace.Opposite.subbraceEquiv.symm T) (SkewLeftBrace.Opposite.op x)
      rw [h1] at hmem
      rw [← hmem, hT]
    · rw [← SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff,
        SkewLeftBrace.Opposite.subbraceEquiv.apply_symm_apply]
      exact hStrong
  · rintro ⟨S, hS, hStrong⟩
    refine ⟨SkewLeftBrace.Opposite.subbraceEquiv S, fun y ↦ ?_,
      (SkewLeftBrace.Opposite.isStrongLeftIdeal_subbraceEquiv_iff S).mpr hStrong⟩
    rw [SkewLeftBrace.Opposite.mem_subbraceEquiv, hS]

/-- For a normal subgroup $H \trianglelefteq (G, \cdot)$, $H$ is a two-sided ideal of
$(G, \cdot, \circ)$ if and only if $[G, \phi(H)] \le H$. -/
theorem isIdeal_dot_iff_commutatorPhiLe (H : Subgroup G) (hN : H.Normal) :
    (subbraceDotOfNormal ψ H hN).IsIdeal ↔ commutatorPhiLe ψ H := by
  rw [SkewLeftBrace.Subbrace.isIdeal_iff]
  constructor
  · rintro ⟨_, hNormMul⟩ g h hh
    have hconj_phi : ∀ x : G, ψ.phi x * ψ.phi h * (ψ.phi x)⁻¹ * (ψ.phi h)⁻¹ ∈ H := by
      intro x
      have hc := hNormMul.conj_mem (BiSkew.of h) hh (BiSkew.of x)
      rw [SkewLeftBrace.Subbrace.mem_toSubgroup, mem_subbraceDotOfNormal, mul_conj_val] at hc
      have h2 := H.mul_mem hc (H.inv_mem hh)
      simpa only [mul_inv_cancel_right] using h2
    have hphi_g : ψ.phi g * ψ.phi h * (ψ.phi g)⁻¹ * (ψ.phi h)⁻¹ ∈ H := hconj_phi g
    have hpsi_comm : ψ g⁻¹ * ψ.phi h * (ψ g⁻¹)⁻¹ * (ψ.phi h)⁻¹ ∈ H := by
      have h1 : ψ g⁻¹ * h * (ψ g⁻¹)⁻¹ ∈ H := hN.conj_mem h hh (ψ g⁻¹)
      have h2 := H.mul_mem h1 (H.inv_mem hh)
      have heq : ψ g⁻¹ * h * (ψ g⁻¹)⁻¹ * h⁻¹ =
          ψ g⁻¹ * ψ.phi h * (ψ g⁻¹)⁻¹ * (ψ.phi h)⁻¹ := by
        rw [ψ.phi_apply, map_inv, map_inv, mul_inv_rev, inv_inv, inv_inv]
        calc
          (ψ g)⁻¹ * h * ψ g * h⁻¹
              = (ψ g)⁻¹ * h * ((ψ h)⁻¹ * ψ h) * ψ g * h⁻¹ := by rw [inv_mul_cancel, mul_one]
          _ = (ψ g)⁻¹ * h * (ψ h)⁻¹ * (ψ h * ψ g) * h⁻¹ := by group
          _ = (ψ g)⁻¹ * h * (ψ h)⁻¹ * (ψ g * ψ h) * h⁻¹ := by rw [ψ.comm h g]
          _ = (ψ g)⁻¹ * (h * (ψ h)⁻¹) * ψ g * (ψ h * h⁻¹) := by group
      exact heq ▸ h2
    have hconj1 : g⁻¹ * (ψ.phi g * ψ.phi h * (ψ.phi g)⁻¹ * (ψ.phi h)⁻¹) * g ∈ H := by
      simpa only [inv_inv] using hN.conj_mem _ hphi_g g⁻¹
    have hdecomp : g⁻¹ * (ψ.phi g * ψ.phi h * (ψ.phi g)⁻¹ * (ψ.phi h)⁻¹) * g =
        (ψ g⁻¹ * ψ.phi h * (ψ g⁻¹)⁻¹ * (ψ.phi h)⁻¹) *
          (ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ * g) := by
      rw [ψ.phi_apply, map_inv]
      group
    rw [hdecomp] at hconj1
    have hinv_comm : ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ * g ∈ H := by
      have hprod := H.mul_mem (H.inv_mem hpsi_comm) hconj1
      simpa only [inv_mul_cancel_left] using hprod
    have hfinal : g * (ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ * g) * g⁻¹ ∈ H :=
      hN.conj_mem _ hinv_comm g
    have heq : g * (ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ * g) * g⁻¹ =
        g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ := by group
    exact heq ▸ hfinal
  · intro hC
    refine ⟨isStrongLeftIdeal_dot_of_normal ψ H hN, ⟨fun h hh g ↦ ?_⟩⟩
    rw [SkewLeftBrace.Subbrace.mem_toSubgroup, mem_subbraceDotOfNormal] at hh ⊢
    rw [mul_conj_val]
    exact H.mul_mem (hC (ψ.phi g.val) h.val hh) hh

/-- For a normal subgroup $H \trianglelefteq (G, \cdot)$, $H$ is a two-sided ideal of
$(G, \cdot', \circ)$ if and only if $[G, \phi(H)] \le H$. -/
theorem isIdeal_opp_dot_iff_commutatorPhiLe (H : Subgroup G) (hN : H.Normal) :
    (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN)).IsIdeal ↔
      commutatorPhiLe ψ H := by
  rw [SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff]
  exact isIdeal_dot_iff_commutatorPhiLe ψ H hN

/-- For $H \trianglelefteq (G, \cdot)$, $(G, \circ, G/H, \cdot, \odot)$ is a skew bracoid via
$g \odot xH = (g \circ x)H$. -/
@[instance_reducible] def bigDotBracoid (H : Subgroup G) (hN : H.Normal) :
    SkewBracoid (BiSkew ψ)
      (SkewBracoid.StrongLeftIdealQuotient (subbraceDotOfNormal ψ H hN)
        (isStrongLeftIdeal_dot_of_normal ψ H hN)) :=
  inferInstance

/-- For $H \trianglelefteq (G, \cdot)$, $(G, \circ, G/H, \cdot', \odot)$ is a skew bracoid via
$g \odot xH = (g \circ x)H$. -/
@[instance_reducible] def bigDotOppBracoid (H : Subgroup G) (hN : H.Normal) :
    SkewBracoid (SkewLeftBrace.Opposite (BiSkew ψ))
      (SkewBracoid.StrongLeftIdealQuotient
        (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN))
        (isStrongLeftIdeal_opp_dot_of_normal ψ H hN)) :=
  inferInstance

/-- If $H \trianglelefteq (G, \cdot)$ fails $[G, \phi(H)] \le H$, then $H$ is not contained in
the action kernel of either quotient bracoid $(G, \circ, G/H, \cdot, \odot)$ or
$(G, \circ, G/H, \cdot', \odot)$ (equivalently, $H$ is not an ideal and neither bracoid reduces
via $H$ to a quotient brace on $G/H$). -/
theorem not_toSubgroup_le_actionKer_bigDotBracoid_of_not_commutatorPhiLe
    (H : Subgroup G) (hN : H.Normal) (hnot : ¬ commutatorPhiLe ψ H) :
    ¬ (subbraceDotOfNormal ψ H hN).toSubgroup ≤
        SkewBracoid.actionKer (BiSkew ψ)
          (SkewBracoid.StrongLeftIdealQuotient (subbraceDotOfNormal ψ H hN)
            (isStrongLeftIdeal_dot_of_normal ψ H hN)) ∧
      ¬ (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN)).toSubgroup ≤
        SkewBracoid.actionKer (SkewLeftBrace.Opposite (BiSkew ψ))
          (SkewBracoid.StrongLeftIdealQuotient
            (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN))
            (isStrongLeftIdeal_opp_dot_of_normal ψ H hN)) := by
  constructor
  · rw [← SkewBracoid.StrongLeftIdealQuotient.isIdeal_iff_toSubgroup_le_actionKer,
      isIdeal_dot_iff_commutatorPhiLe]
    exact hnot
  · rw [← SkewBracoid.StrongLeftIdealQuotient.isIdeal_iff_toSubgroup_le_actionKer,
      isIdeal_opp_dot_iff_commutatorPhiLe]
    exact hnot

/-- Under $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the quotient
$(G/H, \cdot, \circ)$ is a skew left brace. -/
@[instance_reducible] def quotientDotBrace (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    SkewLeftBrace ((BiSkew ψ) ⧸
      (SkewLeftBrace.Ideal.ofSubbrace (subbraceDotOfNormal ψ H hN)
        ((isIdeal_dot_iff_commutatorPhiLe ψ H hN).mpr hC)).toAddSubgroup) :=
  inferInstance

/-- Under $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the quotient
$(G/H, \cdot', \circ)$ is a skew left brace. -/
@[instance_reducible] def quotientOppDotBrace (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    SkewLeftBrace ((SkewLeftBrace.Opposite (BiSkew ψ)) ⧸
      (SkewLeftBrace.Ideal.ofSubbrace
        (SkewLeftBrace.Opposite.subbraceEquiv (subbraceDotOfNormal ψ H hN))
        ((isIdeal_opp_dot_iff_commutatorPhiLe ψ H hN).mpr hC)).toAddSubgroup) :=
  inferInstance

/-- Under $[G, \phi(H)] \le H$ and $H \trianglelefteq (G, \cdot)$, the quotient
$(G/H, \circ', \cdot)$ is a skew left brace. -/
@[instance_reducible] def quotientOppSwapBrace (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (hN : H.Normal) :
    SkewLeftBrace ((SkewLeftBrace.Opposite (BiSkewBrace.Swap (BiSkew ψ))) ⧸
      (SkewLeftBrace.Ideal.ofSubbrace
        (SkewLeftBrace.Opposite.subbraceEquiv (subbraceSwapOfCommutatorPhiLe ψ H hC))
        ((SkewLeftBrace.Opposite.isIdeal_subbraceEquiv_iff _).mpr
          (isIdeal_swap_of_commutatorPhiLe_of_normal ψ H hC hN))).toAddSubgroup) :=
  inferInstance

end BigDot

section GenCase

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

private theorem mul_comm_of_conj_inv_mul_eq_one {M : Type*} [Group M] {g a : M}
    (h : g * a⁻¹ * g⁻¹ * a = 1) : g * a = a * g := by
  calc
    g * a = a * (g * a⁻¹ * g⁻¹ * a)⁻¹ * g := by group
    _ = a * g := by rw [h, inv_one, mul_one]

/-- For groups $G_1, G_2$ and abelian maps $\alpha \in \mathrm{Ab}(G_1, G_2)$ and
$\beta \in \mathrm{Ab}(G_2, G_1)$, the map $\psi(g_1, g_2) = (\beta(g_2), \alpha(g_1))$ is an
abelian endomorphism of $G_1 \times G_2$. -/
def prodAbelianMap (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    AbelianMap (G₁ × G₂) (G₁ × G₂) where
  toFun p := (β p.2, α p.1)
  map_one' := by ext <;> simp only [Prod.fst_one, Prod.snd_one, map_one]
  map_mul' p q := by ext <;> simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
  comm' p q := by
    ext
    · exact β.comm p.2 q.2
    · exact α.comm p.1 q.1

@[simp, grind =]
theorem prodAbelianMap_apply (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) (g₁ : G₁) (g₂ : G₂) :
    prodAbelianMap α β (g₁, g₂) = (β g₂, α g₁) := rfl

/-- Explicit circle operation on $G_1 \times G_2$ for `prodAbelianMap α β`:
$(g_1, g_2) \circ (h_1, h_2) = (g_1 \beta(g_2^{-1}) h_1 \beta(g_2),\;
g_2 \alpha(g_1^{-1}) h_2 \alpha(g_1))$. -/
theorem prodAbelianMap_circleMul (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g₁ h₁ : G₁) (g₂ h₂ : G₂) :
    (prodAbelianMap α β).circleMul (g₁, g₂) (h₁, h₂) =
      (g₁ * β g₂⁻¹ * h₁ * β g₂, g₂ * α g₁⁻¹ * h₂ * α g₁) := rfl

/-- Explicit circle inverse on $G_1 \times G_2$ for `prodAbelianMap α β`. -/
theorem prodAbelianMap_circleInv (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g₁ : G₁) (g₂ : G₂) :
    (prodAbelianMap α β).circleInv (g₁, g₂) =
      (β g₂ * g₁⁻¹ * β g₂⁻¹, α g₁ * g₂⁻¹ * α g₁⁻¹) := rfl

variable (G₁ G₂) in
/-- The normal subgroup $G_1 \times \{1\} \trianglelefteq G_1 \times G_2$. -/
def fstSubgroup : Subgroup (G₁ × G₂) :=
  (MonoidHom.snd G₁ G₂).ker

variable (G₁ G₂) in
/-- Normality of the first-factor subgroup $G_1 \times \{1\}$ in $G_1 \times G_2$. -/
instance instNormalFstSubgroup : (fstSubgroup G₁ G₂).Normal :=
  MonoidHom.normal_ker _

@[simp, grind =]
theorem mem_fstSubgroup (p : G₁ × G₂) : p ∈ fstSubgroup G₁ G₂ ↔ p.2 = 1 := Iff.rfl

/-- Additive group isomorphism $(G_1 \times G_2) / (G_1 \times \{1\}) \simeq_+ G_2$ identifying
the strong-left-ideal quotient modulo `fstSubgroup G₁ G₂` with `Additive G₂`. -/
def prodQuotientAddEquiv (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    SkewBracoid.StrongLeftIdealQuotient
        (subbraceDotOfNormal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
          (instNormalFstSubgroup G₁ G₂))
        (isStrongLeftIdeal_dot_of_normal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
          (instNormalFstSubgroup G₁ G₂)) ≃+
      Additive G₂ where
  toFun q := Quotient.liftOn q.toQuot (fun x ↦ Additive.ofMul x.val.2) fun x y hrel ↦ by
    have hxy : -x + y ∈ subbraceDotOfNormal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
        (instNormalFstSubgroup G₁ G₂) := QuotientAddGroup.leftRel_apply.mp hrel
    rw [mem_subbraceDotOfNormal, mem_fstSubgroup] at hxy
    change x.val.2⁻¹ * y.val.2 = 1 at hxy
    exact congrArg Additive.ofMul (inv_mul_eq_one.mp hxy)
  invFun y := SkewBracoid.StrongLeftIdealQuotient.mk _ _ (BiSkew.of (1, Additive.toMul y))
  left_inv q := by
    obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
    rw [SkewBracoid.StrongLeftIdealQuotient.mk_eq_iff, mem_subbraceDotOfNormal, mem_fstSubgroup]
    change x.val.2⁻¹ * x.val.2 = 1
    exact inv_mul_cancel _
  right_inv _ := rfl
  map_add' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₁
    obtain ⟨y, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₂
    rfl

/-- The skew bracoid $(G_1 \times G_2, \circ, G_2, \cdot, \odot)$ induced by
$\alpha \in \mathrm{Ab}(G_1, G_2)$ and $\beta \in \mathrm{Ab}(G_2, G_1)$, with action
$(g_1, g_2) \odot x_2 = g_2 \alpha(g_1^{-1}) x_2 \alpha(g_1)$. -/
@[instance_reducible] def prodBracoid (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    SkewBracoid (BiSkew (prodAbelianMap α β)) (Additive G₂) where
  smul g x := Additive.ofMul (g.val.2 * α g.val.1⁻¹ * Additive.toMul x * α g.val.1)
  one_smul x := by
    apply Additive.toMul.injective
    change 1 * α 1⁻¹ * Additive.toMul x * α 1 = Additive.toMul x
    simp only [inv_one, map_one, one_mul, mul_one]
  mul_smul g h x := by
    apply Additive.toMul.injective
    change (g.val.2 * α g.val.1⁻¹ * h.val.2 * α g.val.1) *
        α (g.val.1 * β g.val.2⁻¹ * h.val.1 * β g.val.2)⁻¹ * Additive.toMul x *
        α (g.val.1 * β g.val.2⁻¹ * h.val.1 * β g.val.2) =
      g.val.2 * α g.val.1⁻¹ * (h.val.2 * α h.val.1⁻¹ * Additive.toMul x * α h.val.1) * α g.val.1
    have hα : α (g.val.1 * β g.val.2⁻¹ * h.val.1 * β g.val.2) = α g.val.1 * α h.val.1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hc : (α (β g.val.2))⁻¹ * α h.val.1 = α h.val.1 * (α (β g.val.2))⁻¹ := by
        rw [← map_inv, α.comm, map_inv]
      calc
        α g.val.1 * (α (β g.val.2))⁻¹ * α h.val.1 * α (β g.val.2)
            = α g.val.1 * ((α (β g.val.2))⁻¹ * α h.val.1) * α (β g.val.2) := by group
        _ = α g.val.1 * (α h.val.1 * (α (β g.val.2))⁻¹) * α (β g.val.2) := by rw [hc]
        _ = α g.val.1 * α h.val.1 := by group
    rw [map_inv α (g.val.1 * β g.val.2⁻¹ * h.val.1 * β g.val.2), hα, mul_inv_rev, map_inv, map_inv]
    have hc2 : α g.val.1 * (α h.val.1)⁻¹ = (α h.val.1)⁻¹ * α g.val.1 := by
      rw [← map_inv, α.comm, map_inv]
    calc
      g.val.2 * (α g.val.1)⁻¹ * h.val.2 * α g.val.1 * ((α h.val.1)⁻¹ * (α g.val.1)⁻¹) *
          Additive.toMul x * (α g.val.1 * α h.val.1)
          = g.val.2 * (α g.val.1)⁻¹ * h.val.2 * (α g.val.1 * (α h.val.1)⁻¹) * (α g.val.1)⁻¹ *
              Additive.toMul x * (α h.val.1 * α g.val.1) := by rw [α.comm g.val.1 h.val.1]; group
      _ = g.val.2 * (α g.val.1)⁻¹ * h.val.2 * ((α h.val.1)⁻¹ * α g.val.1) * (α g.val.1)⁻¹ *
            Additive.toMul x * (α h.val.1 * α g.val.1) := by rw [hc2]
      _ = g.val.2 * (α g.val.1)⁻¹ * (h.val.2 * (α h.val.1)⁻¹ * Additive.toMul x * α h.val.1) *
            α g.val.1 := by group
  isPretransitive := @MulAction.IsPretransitive.mk (BiSkew (prodAbelianMap α β)) (Additive G₂)
    ⟨fun g x ↦ Additive.ofMul (g.val.2 * α g.val.1⁻¹ * Additive.toMul x * α g.val.1)⟩
    fun x y ↦ by
      refine ⟨BiSkew.of (1, Additive.toMul y * (Additive.toMul x)⁻¹), ?_⟩
      apply Additive.toMul.injective
      change (Additive.toMul y * (Additive.toMul x)⁻¹) * α 1⁻¹ * Additive.toMul x * α 1 =
        Additive.toMul y
      simp only [inv_one, map_one, mul_one, inv_mul_cancel_right]
  smul_add g η μ := by
    apply Additive.toMul.injective
    change g.val.2 * α g.val.1⁻¹ * (Additive.toMul η * Additive.toMul μ) * α g.val.1 =
      (g.val.2 * α g.val.1⁻¹ * Additive.toMul η * α g.val.1) /
        (g.val.2 * α g.val.1⁻¹ * 1 * α g.val.1) *
      (g.val.2 * α g.val.1⁻¹ * Additive.toMul μ * α g.val.1)
    rw [div_eq_mul_inv, mul_one, mul_inv_rev, mul_inv_rev, map_inv]
    group

/-- Action formula on `prodBracoid`:
$(g_1, g_2) \odot x_2 = g_2 \alpha(g_1^{-1}) x_2 \alpha(g_1)$. -/
theorem prodBracoid_smul (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g₁ : G₁) (g₂ x₂ : G₂) :
    let _ := prodBracoid α β
    (BiSkew.of (g₁, g₂) : BiSkew (prodAbelianMap α β)) • Additive.ofMul x₂ =
      Additive.ofMul (g₂ * α g₁⁻¹ * x₂ * α g₁) := rfl

/-- The additive equivalence `prodQuotientAddEquiv α β` intertwines the quotient bracoid action on
$(G_1 \times G_2) / (G_1 \times \{1\})$ with the `prodBracoid α β` action on `Additive G₂`. -/
theorem prodQuotientAddEquiv_smul (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g : BiSkew (prodAbelianMap α β))
    (q : SkewBracoid.StrongLeftIdealQuotient
      (subbraceDotOfNormal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
        (instNormalFstSubgroup G₁ G₂))
      (isStrongLeftIdeal_dot_of_normal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
        (instNormalFstSubgroup G₁ G₂))) :
    let _ := prodBracoid α β
    prodQuotientAddEquiv α β (g • q) = g • prodQuotientAddEquiv α β q := by
  obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
  rfl

/-- The subgroup $G_1 \times \{1\}$ is a two-sided ideal of $(G_1 \times G_2, \cdot, \circ)$
if and only if $\alpha(G_1) \le Z(G_2)$. -/
theorem prod_isIdeal_fst_iff (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    (subbraceDotOfNormal (prodAbelianMap α β) (fstSubgroup G₁ G₂)
      (instNormalFstSubgroup G₁ G₂)).IsIdeal ↔
      ∀ h₁ : G₁, α h₁ ∈ Subgroup.center G₂ := by
  rw [isIdeal_dot_iff_commutatorPhiLe]
  constructor
  · intro hC h₁
    rw [Subgroup.mem_center_iff]
    intro g₂
    have hc := hC (1, g₂) (h₁, 1) rfl
    rw [mem_fstSubgroup] at hc
    change g₂ * (1 * α h₁⁻¹) * g₂⁻¹ * (1 * α h₁⁻¹)⁻¹ = 1 at hc
    rw [one_mul, map_inv, inv_inv] at hc
    exact mul_comm_of_conj_inv_mul_eq_one hc
  · intro hZ ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ hh
    rw [mem_fstSubgroup] at hh ⊢
    dsimp only at hh
    subst hh
    change g₂ * (1 * α h₁⁻¹) * g₂⁻¹ * (1 * α h₁⁻¹)⁻¹ = 1
    have hcomm := Subgroup.mem_center_iff.mp ((Subgroup.center G₂).inv_mem (hZ h₁)) g₂
    rw [one_mul, map_inv, inv_inv, hcomm]
    group

variable (G₁ G₂) in
/-- The normal subgroup $\{1\} \times G_2 \trianglelefteq G_1 \times G_2$. -/
def sndSubgroup : Subgroup (G₁ × G₂) :=
  (MonoidHom.fst G₁ G₂).ker

variable (G₁ G₂) in
/-- Normality of the second-factor subgroup $\{1\} \times G_2$ in $G_1 \times G_2$. -/
instance instNormalSndSubgroup : (sndSubgroup G₁ G₂).Normal :=
  MonoidHom.normal_ker _

@[simp, grind =]
theorem mem_sndSubgroup (p : G₁ × G₂) : p ∈ sndSubgroup G₁ G₂ ↔ p.1 = 1 := Iff.rfl

/-- Multiplicative group isomorphism $(G_1 \times G_2, \circ_{\alpha,\beta}) \simeq_*
(G_2 \times G_1, \circ_{\beta,\alpha})$ swapping the two factors. -/
def prodSwapMulEquiv (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    BiSkew (prodAbelianMap α β) ≃* BiSkew (prodAbelianMap β α) where
  toFun g := BiSkew.of g.val.swap
  invFun g := BiSkew.of g.val.swap
  left_inv g := by
    apply BiSkew.ext
    exact Prod.swap_swap g.val
  right_inv g := by
    apply BiSkew.ext
    exact Prod.swap_swap g.val
  map_mul' _ _ := rfl

/-- Additive group isomorphism $(G_1 \times G_2) / (\{1\} \times G_2) \simeq_+ G_1$ identifying
the strong-left-ideal quotient modulo `sndSubgroup G₁ G₂` with `Additive G₁`. -/
def prodSndQuotientAddEquiv (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    SkewBracoid.StrongLeftIdealQuotient
        (subbraceDotOfNormal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
          (instNormalSndSubgroup G₁ G₂))
        (isStrongLeftIdeal_dot_of_normal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
          (instNormalSndSubgroup G₁ G₂)) ≃+
      Additive G₁ where
  toFun q := Quotient.liftOn q.toQuot (fun x ↦ Additive.ofMul x.val.1) fun x y hrel ↦ by
    have hxy : -x + y ∈ subbraceDotOfNormal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
        (instNormalSndSubgroup G₁ G₂) := QuotientAddGroup.leftRel_apply.mp hrel
    rw [mem_subbraceDotOfNormal, mem_sndSubgroup] at hxy
    change x.val.1⁻¹ * y.val.1 = 1 at hxy
    exact congrArg Additive.ofMul (inv_mul_eq_one.mp hxy)
  invFun y := SkewBracoid.StrongLeftIdealQuotient.mk _ _ (BiSkew.of (Additive.toMul y, 1))
  left_inv q := by
    obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
    rw [SkewBracoid.StrongLeftIdealQuotient.mk_eq_iff, mem_subbraceDotOfNormal, mem_sndSubgroup]
    change x.val.1⁻¹ * x.val.1 = 1
    exact inv_mul_cancel _
  right_inv _ := rfl
  map_add' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₁
    obtain ⟨y, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q₂
    rfl

/-- The skew bracoid $(G_1 \times G_2, \circ, G_1, \cdot, \odot)$ obtained from the normal
subgroup $\{1\} \times G_2 \trianglelefteq G_1 \times G_2$, with action
$(g_1, g_2) \odot x_1 = g_1 \beta(g_2^{-1}) x_1 \beta(g_2)$. -/
@[instance_reducible] def prodSndBracoid (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    SkewBracoid (BiSkew (prodAbelianMap α β)) (Additive G₁) where
  smul g x := Additive.ofMul (g.val.1 * β g.val.2⁻¹ * Additive.toMul x * β g.val.2)
  one_smul x := (prodBracoid β α).one_smul x
  mul_smul g h x :=
    (prodBracoid β α).mul_smul (prodSwapMulEquiv α β g) (prodSwapMulEquiv α β h) x
  isPretransitive := @MulAction.IsPretransitive.mk (BiSkew (prodAbelianMap α β)) (Additive G₁)
    ⟨fun g x ↦ Additive.ofMul (g.val.1 * β g.val.2⁻¹ * Additive.toMul x * β g.val.2)⟩
    fun x y ↦ by
      refine ⟨BiSkew.of (Additive.toMul y * (Additive.toMul x)⁻¹, 1), ?_⟩
      apply Additive.toMul.injective
      change (Additive.toMul y * (Additive.toMul x)⁻¹) * β 1⁻¹ * Additive.toMul x * β 1 =
        Additive.toMul y
      simp only [inv_one, map_one, mul_one, inv_mul_cancel_right]
  smul_add g η μ := (prodBracoid β α).smul_add (prodSwapMulEquiv α β g) η μ

/-- Action formula on `prodSndBracoid`:
$(g_1, g_2) \odot x_1 = g_1 \beta(g_2^{-1}) x_1 \beta(g_2)$. -/
theorem prodSndBracoid_smul (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g₁ : G₁) (g₂ : G₂) (x₁ : G₁) :
    let _ := prodSndBracoid α β
    (BiSkew.of (g₁, g₂) : BiSkew (prodAbelianMap α β)) • Additive.ofMul x₁ =
      Additive.ofMul (g₁ * β g₂⁻¹ * x₁ * β g₂) := rfl

/-- The additive equivalence `prodSndQuotientAddEquiv α β` intertwines the quotient bracoid
action on $(G_1 \times G_2) / (\{1\} \times G_2)$ with the `prodSndBracoid α β` action on
`Additive G₁`. -/
theorem prodSndQuotientAddEquiv_smul (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (g : BiSkew (prodAbelianMap α β))
    (q : SkewBracoid.StrongLeftIdealQuotient
      (subbraceDotOfNormal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
        (instNormalSndSubgroup G₁ G₂))
      (isStrongLeftIdeal_dot_of_normal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
        (instNormalSndSubgroup G₁ G₂))) :
    let _ := prodSndBracoid α β
    prodSndQuotientAddEquiv α β (g • q) = g • prodSndQuotientAddEquiv α β q := by
  obtain ⟨x, rfl⟩ := SkewBracoid.StrongLeftIdealQuotient.mk_surjective q
  rfl

/-- The subgroup $\{1\} \times G_2$ is a two-sided ideal of $(G_1 \times G_2, \cdot, \circ)$
if and only if $\beta(G_2) \le Z(G_1)$. -/
theorem prod_isIdeal_snd_iff (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    (subbraceDotOfNormal (prodAbelianMap α β) (sndSubgroup G₁ G₂)
      (instNormalSndSubgroup G₁ G₂)).IsIdeal ↔
      ∀ h₂ : G₂, β h₂ ∈ Subgroup.center G₁ := by
  rw [isIdeal_dot_iff_commutatorPhiLe, ← prod_isIdeal_fst_iff β α,
    isIdeal_dot_iff_commutatorPhiLe]
  exact ⟨fun hC g h hh ↦ hC g.swap h.swap hh, fun hC g h hh ↦ hC g.swap h.swap hh⟩

/-- When $\beta : G_2 \to G_1$ is the trivial abelian map, $\psi(g_1, g_2) = (1, \alpha(g_1))$
has $\mathrm{fix}(\psi) = \{(1, 1)\}$ and is therefore fixed-point free. -/
theorem prodAbelianMap_isFixedPointFree_of_trivBeta (α : AbelianMap G₁ G₂) :
    (prodAbelianMap α (AbelianMap.triv G₂ G₁)).IsFixedPointFree := by
  rintro ⟨g₁, g₂⟩ h
  have h1 : (1 : G₁) = g₁ := congrArg Prod.fst h
  have h2 : α g₁ = g₂ := congrArg Prod.snd h
  apply Prod.ext
  · exact h1.symm
  · change g₂ = 1
    rw [← h2, ← h1, map_one]

/-- Group isomorphism $\phi : (G_1 \times G_2, \circ) \simeq_* G_1 \times G_2$ when $\beta = 1$:
the map $\phi(g_1, g_2) = (g_1, g_2 \alpha(g_1^{-1}))$ has explicit two-sided inverse
$(a, b) \mapsto (a, b \alpha(a))$ for arbitrary groups $G_1, G_2$. -/
def prodPhiMulEquivOfTrivBeta (α : AbelianMap G₁ G₂) :
    BiSkew (prodAbelianMap α (AbelianMap.triv G₂ G₁)) ≃* G₁ × G₂ where
  toFun x := phiHom (prodAbelianMap α (AbelianMap.triv G₂ G₁)) x
  invFun p := BiSkew.of (p.1, p.2 * α p.1)
  left_inv x := by
    apply BiSkew.ext
    ext
    · change x.val.1 * 1 = x.val.1
      rw [mul_one]
    · change x.val.2 * α x.val.1⁻¹ * α (x.val.1 * 1) = x.val.2
      rw [mul_one, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  right_inv p := by
    ext
    · change p.1 * 1 = p.1
      rw [mul_one]
    · change p.2 * α p.1 * α p.1⁻¹ = p.2
      rw [map_inv, mul_assoc, mul_inv_cancel, mul_one]
  map_mul' x y := (phiHom (prodAbelianMap α (AbelianMap.triv G₂ G₁))).map_mul x y

/-- For any $\alpha \in \mathrm{Ab}(G_1, G_2)$ and $\beta \in \mathrm{Ab}(G_2, G_1)$, every
fixed point of $\psi(g_1, g_2) = (\beta(g_2), \alpha(g_1))$ lies in the center of
$(G_1 \times G_2, \circ)$. -/
theorem prod_fixedSubgroup_le_center_circle (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    {g : G₁ × G₂} (hg : g ∈ (prodAbelianMap α β).fixedSubgroup) :
    BiSkew.of g ∈ Subgroup.center (BiSkew (prodAbelianMap α β)) := by
  rw [mem_fixedSubgroup] at hg
  have hg1 : β g.2 = g.1 := congrArg Prod.fst hg
  have hg2 : α g.1 = g.2 := congrArg Prod.snd hg
  rw [Subgroup.mem_center_iff]
  intro h
  apply BiSkew.ext
  change (prodAbelianMap α β).circleMul h.val g = (prodAbelianMap α β).circleMul g h.val
  rw [prodAbelianMap_circleMul, prodAbelianMap_circleMul]
  ext
  · change h.val.1 * β h.val.2⁻¹ * g.1 * β h.val.2 = g.1 * β g.2⁻¹ * h.val.1 * β g.2
    rw [map_inv, map_inv, hg1, mul_inv_cancel, one_mul]
    rw [← hg1]
    have hc : (β h.val.2)⁻¹ * β g.2 = β g.2 * (β h.val.2)⁻¹ := by
      rw [← map_inv, β.comm, map_inv]
    calc
      h.val.1 * (β h.val.2)⁻¹ * β g.2 * β h.val.2
          = h.val.1 * ((β h.val.2)⁻¹ * β g.2) * β h.val.2 := by group
      _ = h.val.1 * (β g.2 * (β h.val.2)⁻¹) * β h.val.2 := by rw [hc]
      _ = h.val.1 * β g.2 := by group
  · change h.val.2 * α h.val.1⁻¹ * g.2 * α h.val.1 = g.2 * α g.1⁻¹ * h.val.2 * α g.1
    rw [map_inv, map_inv, hg2, mul_inv_cancel, one_mul]
    rw [← hg2]
    have hc : (α h.val.1)⁻¹ * α g.1 = α g.1 * (α h.val.1)⁻¹ := by
      rw [← map_inv, α.comm, map_inv]
    calc
      h.val.2 * (α h.val.1)⁻¹ * α g.1 * α h.val.1
          = h.val.2 * ((α h.val.1)⁻¹ * α g.1) * α h.val.1 := by group
      _ = h.val.2 * (α g.1 * (α h.val.1)⁻¹) * α h.val.1 := by rw [hc]
      _ = h.val.2 * α g.1 := by group

end GenCase

section PermRepCyclicExamples

/-- For any commutative group $G$, the left regular representation
$\lambda : G \to \mathrm{Perm}(G)$ is an abelian map. -/
def leftRegAbelianMap (G : Type*) [CommGroup G] : AbelianMap G (Equiv.Perm G) :=
  AbelianMap.ofDomainCommGroup (MulAction.toPermHom G G)

@[simp, grind =]
theorem leftRegAbelianMap_apply {G : Type*} [CommGroup G] (g x : G) :
    leftRegAbelianMap G g x = g * x := rfl

/-- For a commutative group $G$, the skew bracoid
$(G \times \mathrm{Perm}(G), \circ, \mathrm{Perm}(G), \cdot, \odot)$ with action
$(g, \sigma) \odot \tau = \sigma \lambda(g^{-1}) \tau \lambda(g)$. -/
@[instance_reducible] def leftRegBracoid (G : Type*) [CommGroup G] :
    SkewBracoid
      (BiSkew (prodAbelianMap (leftRegAbelianMap G) (AbelianMap.triv (Equiv.Perm G) G)))
      (Additive (Equiv.Perm G)) :=
  prodBracoid (leftRegAbelianMap G) (AbelianMap.triv (Equiv.Perm G) G)

/-- When a commutative group $G$ contains two distinct non-identity elements (i.e., $|G| \ge 3$),
the image of the left regular representation $\lambda(G)$ is not contained in
$Z(\mathrm{Perm}(G))$, so $G \times \{1\}$ is not an ideal of
$(G \times \mathrm{Perm}(G), \cdot, \circ)$. -/
theorem leftReg_not_le_center {G : Type*} [CommGroup G]
    (h3 : ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b) :
    ¬ ∀ g : G, leftRegAbelianMap G g ∈ Subgroup.center (Equiv.Perm G) := by
  classical
  intro hZ
  obtain ⟨a, b, ha1, hb1, hab⟩ := h3
  have hc := Subgroup.mem_center_iff.mp (hZ a) (Equiv.swap (1 : G) b)
  have heval := congrArg (fun σ : Equiv.Perm G ↦ σ 1) hc
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, leftRegAbelianMap_apply,
    Equiv.swap_apply_left, mul_one] at heval
  have hswap1 : Equiv.swap (1 : G) b a = a :=
    Equiv.swap_apply_of_ne_of_ne ha1 hab
  rw [hswap1] at heval
  have hmul : a * b = a := heval.symm
  have : b = 1 := mul_left_cancel (by simpa only [mul_one] using hmul)
  exact hb1 this

/-- Boundary case for $|G| = 2$: for $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$,
$\mathrm{Perm}(G)$ is abelian of order $2$, so $\lambda(G) \le Z(\mathrm{Perm}(G))$ and
$G \times \{1\}$ is a two-sided ideal of $(G \times \mathrm{Perm}(G), \cdot, \circ)$. -/
theorem leftReg_le_center_zmod2 :
    ∀ g : Multiplicative (ZMod 2),
      leftRegAbelianMap (Multiplicative (ZMod 2)) g ∈
        Subgroup.center (Equiv.Perm (Multiplicative (ZMod 2))) := by
  intro g
  rw [Subgroup.mem_center_iff]
  intro σ
  ext x
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hz : ∀ y : Multiplicative (ZMod 2),
      y = Multiplicative.ofAdd 0 ∨ y = Multiplicative.ofAdd 1 := by
    intro y
    rcases hz2 (Multiplicative.toAdd y) with h | h
    · left; exact (Equiv.apply_symm_apply _ _).symm.trans (congrArg Multiplicative.ofAdd h)
    · right; exact (Equiv.apply_symm_apply _ _).symm.trans (congrArg Multiplicative.ofAdd h)
  have h01 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ Multiplicative.ofAdd (0 : ZMod 2) := by decide
  have hσ_cases : σ = 1 ∨ σ = Equiv.swap (Multiplicative.ofAdd (0 : ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2)) := by
    rcases hz (σ (Multiplicative.ofAdd 0)) with h0 | h0
    · left
      ext t
      rcases hz t with rfl | rfl
      · exact h0
      · rcases hz (σ (Multiplicative.ofAdd 1)) with h1 | h1
        · exact absurd (σ.injective (h1.trans h0.symm)) h01
        · exact h1
    · right
      ext t
      rcases hz t with rfl | rfl
      · rw [Equiv.swap_apply_left]; exact h0
      · rcases hz (σ (Multiplicative.ofAdd 1)) with h1 | h1
        · rw [Equiv.swap_apply_right]; exact h1
        · exact absurd (σ.injective (h1.trans h0.symm)) h01
  rcases hσ_cases with rfl | rfl
  · simp
  · rcases hz g with rfl | rfl <;> rcases hz x with rfl | rfl <;> decide

/-- For a commutative group $G$, a commutative ring $F$, and a group homomorphism
$\varrho : G \to \mathrm{GL}_n(F)$, $\varrho$ viewed as an abelian map $G \to \mathrm{GL}_n(F)$. -/
def repAbelianMap {G F : Type*} [CommGroup G] [CommRing F] {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix.GeneralLinearGroup n F) :
    AbelianMap G (Matrix.GeneralLinearGroup n F) :=
  AbelianMap.ofDomainCommGroup ρ

@[simp, grind =]
theorem repAbelianMap_apply {G F : Type*} [CommGroup G] [CommRing F] {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n F) (g : G) :
    repAbelianMap ρ g = ρ g := rfl

/-- For a commutative group $G$, a commutative ring $F$, and a linear representation
$\varrho : G \to \mathrm{GL}_n(F)$, the skew bracoid
$(G \times \mathrm{GL}_n(F), \circ, \mathrm{GL}_n(F), \cdot, \odot)$ with action
$(g, A) \odot B = A \varrho(g^{-1}) B \varrho(g)$. -/
@[instance_reducible] def repBracoid {G F : Type*} [CommGroup G] [CommRing F] {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n F) :
    SkewBracoid
      (BiSkew (prodAbelianMap (repAbelianMap ρ)
        (AbelianMap.triv (Matrix.GeneralLinearGroup n F) G)))
      (Additive (Matrix.GeneralLinearGroup n F)) :=
  prodBracoid (repAbelianMap ρ) (AbelianMap.triv (Matrix.GeneralLinearGroup n F) G)

/-- Explicit action formula $(g, A) \odot B = A \varrho(g^{-1}) B \varrho(g)$ on `repBracoid ρ`. -/
theorem repBracoid_smul {G F : Type*} [CommGroup G] [CommRing F] {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n F)
    (g : G) (A B : Matrix.GeneralLinearGroup n F) :
    let _ := repBracoid ρ
    (BiSkew.of (g, A) :
        BiSkew (prodAbelianMap (repAbelianMap ρ)
          (AbelianMap.triv (Matrix.GeneralLinearGroup n F) G))) • Additive.ofMul B =
      Additive.ofMul (A * ρ g⁻¹ * B * ρ g) := rfl

private theorem cast_one_eq_one {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {a b : ι} (h : a = b) : cast (congrArg G h) (1 : G a) = (1 : G b) := by
  subst h; rfl

private theorem cast_mul_eq_mul {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {a b : ι} (h : a = b) (x y : G a) :
    cast (congrArg G h) (x * y) = cast (congrArg G h) x * cast (congrArg G h) y := by
  subst h; rfl

/-- For $n : \mathbb{N}$, a family of groups $\{G_i : i \in \mathbb{Z}/n\mathbb{Z}\}$, and abelian
maps $\alpha_i \in \mathrm{Ab}(G_i, G_{i+1})$, the cyclic shift map
$\psi((g_i))_i = \alpha_{i-1}(g_{i-1})$ is an abelian endomorphism of
$\prod_{i \in \mathbb{Z}/n\mathbb{Z}} G_i$. -/
def cyclicProdAbelianMap {n : ℕ} (G : ZMod n → Type*) [∀ i, Group (G i)]
    (α : ∀ i : ZMod n, AbelianMap (G i) (G (i + 1))) :
    AbelianMap (∀ i : ZMod n, G i) (∀ i : ZMod n, G i) where
  toFun g i := cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1)))
  map_one' := by
    ext i
    change cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) 1) = 1
    rw [map_one, cast_one_eq_one G (sub_add_cancel i 1)]
  map_mul' g h := by
    ext i
    change cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1) * h (i - 1))) =
      cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1))) *
        cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (h (i - 1)))
    rw [map_mul, cast_mul_eq_mul G (sub_add_cancel i 1)]
  comm' g h := by
    ext i
    change cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1))) *
        cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (h (i - 1))) =
      cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (h (i - 1))) *
        cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1)))
    rw [← cast_mul_eq_mul G (sub_add_cancel i 1), (α (i - 1)).comm,
      cast_mul_eq_mul G (sub_add_cancel i 1)]

@[simp, grind =]
theorem cyclicProdAbelianMap_apply {n : ℕ} {G : ZMod n → Type*} [∀ i, Group (G i)]
    (α : ∀ i : ZMod n, AbelianMap (G i) (G (i + 1))) (g : ∀ i : ZMod n, G i) (i : ZMod n) :
    cyclicProdAbelianMap G α g i =
      cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (g (i - 1))) := rfl

/-- The coordinate-$0$ subgroup $G_0 \hookrightarrow \prod_{i \in \mathbb{Z}/n\mathbb{Z}} G_i$
consisting of tuples supported at $i = 0$. -/
def cyclicZeroSubgroup {n : ℕ} (G : ZMod n → Type*) [∀ i, Group (G i)] :
    Subgroup (∀ i : ZMod n, G i) where
  carrier := {g | ∀ i : ZMod n, i ≠ 0 → g i = 1}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb i hi := by
    change a i * b i = 1
    rw [ha i hi, hb i hi, mul_one]
  inv_mem' {a} ha i hi := by
    change (a i)⁻¹ = 1
    rw [ha i hi, inv_one]

@[simp, grind =]
theorem mem_cyclicZeroSubgroup {n : ℕ} {G : ZMod n → Type*} [∀ i, Group (G i)]
    (g : ∀ i : ZMod n, G i) :
    g ∈ cyclicZeroSubgroup G ↔ ∀ i : ZMod n, i ≠ 0 → g i = 1 := Iff.rfl

/-- Normality of the coordinate-$0$ subgroup `cyclicZeroSubgroup G` in
$\prod_{i \in \mathbb{Z}/n\mathbb{Z}} G_i$. -/
instance instNormalCyclicZeroSubgroup {n : ℕ} (G : ZMod n → Type*) [∀ i, Group (G i)] :
    (cyclicZeroSubgroup G).Normal where
  conj_mem h hh g i hi := by
    change g i * h i * (g i)⁻¹ = 1
    rw [hh i hi, mul_one, mul_inv_cancel]

private theorem cast_inv_eq_inv {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {a b : ι} (h : a = b) (x : G a) :
    (cast (congrArg G h) x)⁻¹ = cast (congrArg G h) x⁻¹ := by
  subst h; rfl

/-- For $n \ge 2$, a family of groups $\{G_i : i \in \mathbb{Z}/n\mathbb{Z}\}$, and abelian maps
$\alpha_i \in \mathrm{Ab}(G_i, G_{i+1})$, the coordinate-$0$ subgroup $G_0$ satisfies
$[G, \phi(G_0)] \le G_0$ if and only if $\alpha_0(G_0) \le Z(G_{0+1})$. -/
theorem cyclicProd_commutatorPhiLe_zero_iff {n : ℕ} (hn : 2 ≤ n)
    (G : ZMod n → Type*) [∀ i, Group (G i)]
    (α : ∀ i : ZMod n, AbelianMap (G i) (G (i + 1))) :
    commutatorPhiLe (cyclicProdAbelianMap G α) (cyclicZeroSubgroup G) ↔
      ∀ h₀ : G 0, α 0 h₀ ∈ Subgroup.center (G (0 + 1)) := by
  have _ : NeZero n := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hval
    exact one_ne_zero hval
  constructor
  · intro hC h₀
    rw [Subgroup.mem_center_iff]
    intro g₁
    classical
    let h : ∀ i : ZMod n, G i := fun i ↦ if hi : i = 0 then cast (congrArg G hi.symm) h₀ else 1
    have hh : h ∈ cyclicZeroSubgroup G := fun i hi ↦ dite_eq_right_iff.mpr fun hc ↦ absurd hc hi
    let g : ∀ i : ZMod n, G i := fun i ↦ if hi : i = 0 + 1 then cast (congrArg G hi.symm) g₁ else 1
    have hc := hC g h hh (0 + 1) (by rwa [zero_add])
    have hgi : g (0 + 1) = g₁ := by simp [g]
    have hhi : h (0 + 1) = 1 := by
      have hne : (0 : ZMod n) + 1 ≠ 0 := by rwa [zero_add]
      exact dite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne
    have hψ_at : cyclicProdAbelianMap G α h⁻¹ (0 + 1) = (α 0 h₀)⁻¹ := by
      change cast (congrArg G (sub_add_cancel ((0 : ZMod n) + 1) 1))
        (α (((0 : ZMod n) + 1) - 1) (h⁻¹ (((0 : ZMod n) + 1) - 1))) = (α 0 h₀)⁻¹
      have hsub : ((0 : ZMod n) + 1) - 1 = 0 := add_sub_cancel_right 0 1
      have hval : h⁻¹ (((0 : ZMod n) + 1) - 1) = cast (congrArg G hsub.symm) h₀⁻¹ := by
        change (h (((0 : ZMod n) + 1) - 1))⁻¹ = _
        have hd : h (((0 : ZMod n) + 1) - 1) = cast (congrArg G hsub.symm) h₀ := by
          change (if hi : ((0 : ZMod n) + 1) - 1 = 0 then cast (congrArg G hi.symm) h₀ else 1) = _
          split_ifs
          rfl
        rw [hd, cast_inv_eq_inv G hsub.symm h₀]
      rw [hval]
      have hcast : ∀ (i : ZMod n) (e : i = 0) (e' : i + 1 = 0 + 1),
          cast (congrArg G e') (α i (cast (congrArg G e.symm) h₀⁻¹)) = α 0 h₀⁻¹ := by
        intro i e e'
        subst e
        rfl
      rw [hcast (((0 : ZMod n) + 1) - 1) hsub (sub_add_cancel ((0 : ZMod n) + 1) 1), map_inv]
    change g (0 + 1) * (h (0 + 1) * cyclicProdAbelianMap G α h⁻¹ (0 + 1)) * (g (0 + 1))⁻¹ *
      (h (0 + 1) * cyclicProdAbelianMap G α h⁻¹ (0 + 1))⁻¹ = 1 at hc
    rw [hgi, hhi, one_mul, hψ_at, inv_inv] at hc
    have h2 : g₁ * (α 0 h₀)⁻¹ * g₁⁻¹ = (α 0 h₀)⁻¹ := eq_inv_of_mul_eq_one_left hc
    have h3 : (g₁ * (α 0 h₀)⁻¹ * g₁⁻¹)⁻¹ = ((α 0 h₀)⁻¹)⁻¹ := congrArg Inv.inv h2
    simp only [mul_inv_rev, inv_inv] at h3
    have h4 := congrArg (· * g₁) h3
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h4
    exact h4
  · intro hZ g h hh i hi
    have hhi : h i = 1 := hh i hi
    change g i * (h i * cyclicProdAbelianMap G α h⁻¹ i) * (g i)⁻¹ *
      (h i * cyclicProdAbelianMap G α h⁻¹ i)⁻¹ = 1
    rw [hhi, one_mul]
    by_cases hi1 : i - 1 = 0
    · have hψ : cyclicProdAbelianMap G α h⁻¹ i =
          cast (congrArg G (by rw [← hi1, sub_add_cancel])) (α 0 (h 0)⁻¹) := by
        change cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (h (i - 1))⁻¹) = _
        generalize_proofs hp1 hp2
        revert hp1 hp2
        generalize hsub : i - 1 = j at hi1 ⊢
        subst hi1
        intro hp1 hp2
        rfl
      have hZ_i : cyclicProdAbelianMap G α h⁻¹ i ∈ Subgroup.center (G i) := by
        rw [hψ]
        have hmem := (Subgroup.center (G (0 + 1))).inv_mem (hZ (h 0))
        rw [← map_inv] at hmem
        have heq : (0 : ZMod n) + 1 = i := by rw [← hi1, sub_add_cancel]
        cases heq
        exact hmem
      have hc := Subgroup.mem_center_iff.mp hZ_i (g i)
      rw [hc]
      group
    · have hh_prev : h (i - 1) = 1 := hh (i - 1) hi1
      have hψ1 : cyclicProdAbelianMap G α h⁻¹ i = 1 := by
        change cast (congrArg G (sub_add_cancel i 1)) (α (i - 1) (h (i - 1))⁻¹) = 1
        rw [hh_prev, inv_one, map_one, cast_one_eq_one G (sub_add_cancel i 1)]
      rw [hψ1]
      group

/-- Boundary counterexample at $n = 1$: when $n = 1$, `cyclicZeroSubgroup G` is the whole
product group $\prod_{i \in \mathbb{Z}/1\mathbb{Z}} G_i$, so $[G, \phi(G_0)] \le G_0$ holds
trivially even when $\alpha_0(G_0) \not\le Z(G_{0+1})$ (witnessed on $D_4$ with `d4AbelianMap`). -/
theorem cyclicProd_counterexample_one :
    let G : ZMod 1 → Type := fun _ ↦ DihedralGroup 4
    let α : ∀ i : ZMod 1, AbelianMap (G i) (G (i + 1)) := fun _ ↦ d4AbelianMap
    commutatorPhiLe (cyclicProdAbelianMap G α) (cyclicZeroSubgroup G) ∧
      ¬ ∀ h₀ : G 0, α 0 h₀ ∈ Subgroup.center (G (0 + 1)) := by
  refine ⟨fun g h _ i hi ↦ ?_, fun hZ ↦ ?_⟩
  · exact absurd (Subsingleton.elim i 0) hi
  · have hc := Subgroup.mem_center_iff.mp (hZ (DihedralGroup.r 1)) (DihedralGroup.sr 0)
    revert hc
    decide

end PermRepCyclicExamples

end Papers.arxiv_2501_17624
