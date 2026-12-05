module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Papers.arxiv_2503_19291.Section2Basis

import Mathlib.LinearAlgebra.Span.Basic

/-!
# Section 2: Skew-Symmetric Elements of `CohnPathAlgebra` and `LeavittPathAlgebra`

This module formalizes Section 2 of *Lie Algebras of Skew-Symmetric Elements in Simple Leavitt
path algebras* (`arXiv:2503.19291`), together with the repaired characterization of
`I ∩ S_C` and `I ∩ K_C` and counterexamples witnessing the discrepancy in `arXiv:2503.19291v1`:

1. **Proposition 2.1**: `skewSubmodule_cohn_eq_span_ne_two` and
   `skewSubmodule_cohn_eq_span_two` describe $\mathbf{K}_{C_K(E)}$ in terms of the basis
   $\mathscr{B}$.
2. **Lemma 2.2**: `ckElement_mul_path_eq_zero` and
   `ghostPath_mul_ckElement_eq_zero` show that the `(CK2)` generator
   $y_v = v - \sum_{e \in s^{-1}(v)} e e^*$ kills positive-length paths on the right and their
   ghosts on the left.
3. **Normal form in the Cuntz–Krieger ideal $I$ and repaired Lemma 2.3**:
   `ckDouble` ($\gamma y_v \rho^*$ with $r(\gamma) = r(\rho) = v \in \mathrm{Reg}(E)$) forms a
   `K`-basis of `ckIdeal K E`. Using this basis:
   - `ckIdeal_inter_symm_eq_span` gives the sharp equality for $I \cap \mathbf{S}_{C_K(E)}$,
   - `ckIdeal_inter_skew_eq_span_ne_two` and `ckIdeal_inter_skew_eq_inter_symm` characterize
     $I \cap \mathbf{K}_{C_K(E)}$,
   - `ckIdeal_inter_symm_eq_span_diag_iff` and `ckIdeal_inter_skew_eq_bot_iff` show that the
     diagonal-only span and $I \cap \mathbf{K}_{C_K(E)} = 0$ (for $\mathrm{char}(K) \neq 2$) hold
     if and only if no regular vertex has an incoming edge,
   - `ckIdeal_inter_symm_ne_span_diag_threePath` and `ckIdeal_inter_skew_ne_bot_threePath` refute
     the narrower statements printed in `arXiv:2503.19291v1` on the 3-vertex acyclic path
     `a ⟶ v ⟶ b`.
4. **Proposition 2.4**: `skewSubmodule_leavitt_eq_span_ne_two` and
   `skewSubmodule_leavitt_eq_span_two` establish the exact spanning characterization of
   $\mathbf{K}_{L_K(E)}$ directly.

## Main declarations

* `Papers.arxiv_2503_19291.skewSubmodule_cohn_eq_span_ne_two`,
  `Papers.arxiv_2503_19291.skewSubmodule_cohn_eq_span_two`.
* `Papers.arxiv_2503_19291.ckElement_mul_path_eq_zero`,
  `Papers.arxiv_2503_19291.ghostPath_mul_ckElement_eq_zero`.
* `Papers.arxiv_2503_19291.ckDouble`,
  `Papers.arxiv_2503_19291.mem_ckIdeal_iff_mem_span_ckDouble`.
* `Papers.arxiv_2503_19291.ckIdeal_inter_symm_eq_span`,
  `Papers.arxiv_2503_19291.ckIdeal_inter_symm_eq_span_diag_iff`,
  `Papers.arxiv_2503_19291.ckIdeal_inter_skew_eq_span_ne_two`,
  `Papers.arxiv_2503_19291.ckIdeal_inter_skew_eq_inter_symm`,
  `Papers.arxiv_2503_19291.ckIdeal_inter_skew_eq_bot_iff`.
* `Papers.arxiv_2503_19291.skewSubmodule_leavitt_eq_span_ne_two`,
  `Papers.arxiv_2503_19291.skewSubmodule_leavitt_eq_span_two`.

## Source correspondence

* `\label{proposition_2.1}`: `skewSubmodule_cohn_eq_span_ne_two`, `skewSubmodule_cohn_eq_span_two`.
* `\label{lemma_2.2}`: `ckElement_mul_path_eq_zero`, `ghostPath_mul_ckElement_eq_zero`.
* `\label{lemma_2.3}` (repaired): `ckIdeal_inter_symm_eq_span`,
  `ckIdeal_inter_symm_eq_span_diag_iff`, `ckIdeal_inter_skew_eq_span_ne_two`,
  `ckIdeal_inter_skew_eq_inter_symm`, `ckIdeal_inter_skew_eq_bot_iff`,
  `ckIdeal_inter_symm_ne_span_diag_threePath`, `ckIdeal_inter_skew_ne_bot_threePath`.
* `\label{propostion_2.4}`: `skewSubmodule_leavitt_eq_span_ne_two`,
  `skewSubmodule_leavitt_eq_span_two`.

## Formalization Notes

In `arXiv:2503.19291v1`, Lemma 2.3 omits the symmetric off-diagonal
ideal pairs $\gamma y_v \rho^* + \rho y_v \gamma^*$ from $I \cap \mathbf{S}_{\mathcal{C}}$
and states $I \cap \mathbf{K}_{\mathcal{C}} = 0$ for $\mathrm{char}(K) \neq 2$ by assuming
the regular vertices $v_i$ in an arbitrary element of $I$ are pairwise distinct. Both claims
fail whenever a regular vertex has an incoming edge (for instance on $a \xrightarrow{e} v
\xrightarrow{f} b$ and on $R_2$): see `ckIdeal_inter_symm_ne_span_diag_threePath` and
`ckIdeal_inter_skew_ne_bot_threePath`, alongside the sharp repaired statements above.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver

universe u v w

/-! ### 1. Skew-symmetric elements of `CohnPathAlgebra` -/

section Proposition21

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

/-- Generating set `{γ * μ* - μ * γ* | γ ≠ μ, r(γ) = r(μ)}` of `skewSubmodule K` when
`char(K) ≠ 2`. -/
def cohnSkewDiffSet : Set (CohnPathAlgebra K E) :=
  {y | ∃ (w : E) (γ μ : TotalPathTo w), γ ≠ μ ∧
    y = cohnPath K γ.2 * cohnGhostPath K μ.2 - cohnPath K μ.2 * cohnGhostPath K γ.2}

/-- Generating set `{p * p*, γ * μ* + μ * γ* | γ ≠ μ, r(γ) = r(μ)}` of `skewSubmodule K` when
`char(K) = 2`. -/
def cohnSkewCharTwoSet : Set (CohnPathAlgebra K E) :=
  {y | (∃ (w : E) (p : TotalPathTo w), y = cohnPath K p.2 * cohnGhostPath K p.2) ∨
    (∃ (w : E) (γ μ : TotalPathTo w), γ ≠ μ ∧
      y = cohnPath K γ.2 * cohnGhostPath K μ.2 + cohnPath K μ.2 * cohnGhostPath K γ.2)}

private theorem cohnSkewDiffSet_le_skew :
    Submodule.span K (cohnSkewDiffSet K (E := E)) ≤
      skewSubmodule K (A := CohnPathAlgebra K E) := by
  rw [Submodule.span_le]
  rintro y ⟨w, γ, μ, -, rfl⟩
  rw [SetLike.mem_coe, mem_skewSubmodule_iff, star_sub, star_cohnPath_mul_cohnGhostPath,
    star_cohnPath_mul_cohnGhostPath, neg_sub]

private theorem cohnSkewCharTwoSet_le_skew (h2 : (2 : K) = 0) :
    Submodule.span K (cohnSkewCharTwoSet K (E := E)) ≤
      skewSubmodule K (A := CohnPathAlgebra K E) := by
  rw [skewSubmodule_eq_symmSubmodule_of_two_eq_zero K h2, Submodule.span_le]
  rintro y (⟨w, p, rfl⟩ | ⟨w, γ, μ, -, rfl⟩)
  · rw [SetLike.mem_coe, mem_symmSubmodule_iff, star_cohnPath_mul_cohnGhostPath]
  · rw [SetLike.mem_coe, mem_symmSubmodule_iff, star_add, star_cohnPath_mul_cohnGhostPath,
      star_cohnPath_mul_cohnGhostPath, add_comm]

private theorem cohn_skew_decomposition_of_two_ne_zero (h2 : (2 : K) ≠ 0)
    (x : CohnPathAlgebra K E) (hx : x ∈ skewSubmodule K (A := CohnPathAlgebra K E)) :
    x ∈ Submodule.span K (cohnSkewDiffSet K (E := E)) := by
  classical
  have hsx : star x = -x := (mem_skewSubmodule_iff K).mp hx
  let S := ((cohnBasis K).repr x).support
  have h2x : (2 : K) • x =
      ∑ idx ∈ S, ((cohnBasis K).repr x idx) • (cohnBasis K idx - cohnBasis K idx.swap) := by
    have hx_sum : x = ∑ idx ∈ S, ((cohnBasis K).repr x idx) • cohnBasis K idx := by
      conv_lhs => rw [← (cohnBasis K).linearCombination_repr x]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hneg_sum : -x = ∑ idx ∈ S, ((cohnBasis K).repr x idx) • cohnBasis K idx.swap := by
      rw [← hsx]
      conv_lhs => rw [hx_sum, star_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [CohnPathAlgebra.star_smul_ring, cohnBasis_swap]
    have hsub : x - (-x) = (2 : K) • x := by rw [sub_neg_eq_add, two_smul]
    rw [← hsub, hneg_sum]
    conv_lhs => arg 1; rw [hx_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [smul_sub]
  have hmem2 : (2 : K) • x ∈ Submodule.span K (cohnSkewDiffSet K (E := E)) := by
    rw [h2x]
    refine Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ ?_
    rcases idx with ⟨w, γ, μ⟩
    by_cases hgl : γ = μ
    · subst hgl
      have hswap : GhostMonomialIndex.swap (⟨w, γ, γ⟩ : GhostMonomialIndex E) = ⟨w, γ, γ⟩ := rfl
      rw [hswap, sub_self]
      exact Submodule.zero_mem _
    · rw [cohnBasis_apply, cohnBasis_apply]
      exact Submodule.subset_span ⟨w, γ, μ, hgl, rfl⟩
  have hxinv : x = (2 : K)⁻¹ • ((2 : K) • x) := by
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hxinv]
  exact Submodule.smul_mem _ _ hmem2

private theorem cohn_skew_decomposition_of_two_eq_zero (h2 : (2 : K) = 0)
    (x : CohnPathAlgebra K E) (hx : x ∈ skewSubmodule K (A := CohnPathAlgebra K E)) :
    x ∈ Submodule.span K (cohnSkewCharTwoSet K (E := E)) := by
  classical
  have hsx : star x = x := by
    rw [skewSubmodule_eq_symmSubmodule_of_two_eq_zero K h2] at hx
    exact (mem_symmSubmodule_iff K).mp hx
  have hcoeff : ∀ idx : GhostMonomialIndex E,
      (cohnBasis K).repr x idx.swap = (cohnBasis K).repr x idx := by
    intro idx
    have h := congrArg (fun z ↦ (cohnBasis K).repr z idx) hsx
    rwa [cohnBasis_repr_star] at h
  let S := ((cohnBasis K).repr x).support
  have hxs : x = ∑ idx ∈ S, ((cohnBasis K).repr x idx) • cohnBasis K idx := by
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hmem : ∀ s : Finset (GhostMonomialIndex E),
      (∀ idx ∈ s, idx.swap ∈ s ∧ (cohnBasis K).repr x idx.swap = (cohnBasis K).repr x idx) →
      ∑ idx ∈ s, ((cohnBasis K).repr x idx) • cohnBasis K idx ∈
        Submodule.span K (cohnSkewCharTwoSet K (E := E)) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases hemp : s = ∅
      · subst hemp; simp
      · obtain ⟨idx, hidx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        rcases idx with ⟨w, γ, μ⟩
        by_cases hgl : γ = μ
        · subst hgl
          let d : GhostMonomialIndex E := ⟨w, γ, γ⟩
          have hd_swap : d.swap = d := rfl
          have hs' : ∀ j ∈ s.erase d,
              j.swap ∈ s.erase d ∧
                (cohnBasis K).repr x j.swap = (cohnBasis K).repr x j := by
            intro j hj
            rw [Finset.mem_erase] at hj ⊢
            refine ⟨⟨fun hsw ↦ hj.1 (GhostMonomialIndex.swap_injective (hsw.trans hd_swap.symm)),
              (hs j hj.2).1⟩, (hs j hj.2).2⟩
          have hrest := ih (s.erase d) (Finset.erase_ssubset hidx) hs'
          rw [← Finset.add_sum_erase s _ hidx]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hrest
          rw [cohnBasis_apply]
          exact Submodule.subset_span (Or.inl ⟨w, γ, rfl⟩)
        · let idx' : GhostMonomialIndex E := ⟨w, γ, μ⟩
          have hne : idx'.swap ≠ idx' := by
            intro heq; apply hgl
            have hp := Sigma.mk.inj heq
            exact (Prod.ext_iff.mp (eq_of_heq hp.2)).1.symm
          have hidx_sw : idx'.swap ∈ s.erase idx' :=
            Finset.mem_erase.mpr ⟨hne, (hs idx' hidx).1⟩
          let t := (s.erase idx').erase idx'.swap
          have ht_ssub : t ⊂ s :=
            (Finset.erase_ssubset hidx_sw).trans (Finset.erase_ssubset hidx)
          have hts : ∀ j ∈ t, j.swap ∈ t ∧
              (cohnBasis K).repr x j.swap = (cohnBasis K).repr x j := by
            intro j hj
            rw [Finset.mem_erase, Finset.mem_erase] at hj ⊢
            refine ⟨⟨fun hsw ↦ hj.2.1 (GhostMonomialIndex.swap_injective hsw),
              fun hsw ↦ hj.1 (by
                simpa only [GhostMonomialIndex.swap_swap] using
                  congrArg GhostMonomialIndex.swap hsw),
              (hs j hj.2.2).1⟩, (hs j hj.2.2).2⟩
          have hrest := ih t ht_ssub hts
          rw [← Finset.add_sum_erase s _ hidx, ← Finset.add_sum_erase (s.erase idx') _ hidx_sw]
          have hpair : ((cohnBasis K).repr x idx') • cohnBasis K idx' +
              ((cohnBasis K).repr x idx'.swap) • cohnBasis K idx'.swap =
              ((cohnBasis K).repr x idx') • (cohnBasis K idx' + cohnBasis K idx'.swap) := by
            rw [(hs idx' hidx).2, smul_add]
          rw [← add_assoc, hpair]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hrest
          rw [cohnBasis_apply, cohnBasis_apply]
          exact Submodule.subset_span (Or.inr ⟨w, γ, μ, hgl, rfl⟩)
  rw [hxs]
  refine hmem S fun idx hidx ↦ ⟨?_, hcoeff idx⟩
  rw [Finsupp.mem_support_iff, hcoeff idx, ← Finsupp.mem_support_iff]
  exact hidx

/-- When `(2 : K) ≠ 0`, the skew-symmetric elements $\mathbf{K}_{C_K(E)}$ are spanned over $K$ by
$\{\gamma\lambda^* - \lambda\gamma^* \mid \gamma \neq \lambda, r(\gamma) = r(\lambda)\}$. -/
theorem skewSubmodule_cohn_eq_span_ne_two (h2 : (2 : K) ≠ 0) :
    skewSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (cohnSkewDiffSet K (E := E)) :=
  le_antisymm (fun x hx ↦ cohn_skew_decomposition_of_two_ne_zero K h2 x hx)
    (cohnSkewDiffSet_le_skew K)

/-- When `ringChar K ≠ 2`, the skew-symmetric elements $\mathbf{K}_{C_K(E)}$ are spanned over $K$
by $\{\gamma\lambda^* - \lambda\gamma^* \mid \gamma \neq \lambda, r(\gamma) = r(\lambda)\}$. -/
theorem skewSubmodule_cohn_eq_span_of_ringChar_ne_two (hchar : ringChar K ≠ 2) :
    skewSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (cohnSkewDiffSet K (E := E)) :=
  skewSubmodule_cohn_eq_span_ne_two K fun h2 ↦
    hchar (ringChar.eq_iff.mpr (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2))

/-- When `(2 : K) = 0`, the skew-symmetric elements $\mathbf{K}_{C_K(E)}$ are spanned over $K$ by
$\{pp^*, \gamma\lambda^* + \lambda\gamma^* \mid \gamma \neq \lambda, r(\gamma) = r(\lambda)\}$. -/
theorem skewSubmodule_cohn_eq_span_two (h2 : (2 : K) = 0) :
    skewSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (cohnSkewCharTwoSet K (E := E)) :=
  le_antisymm (fun x hx ↦ cohn_skew_decomposition_of_two_eq_zero K h2 x hx)
    (cohnSkewCharTwoSet_le_skew K h2)

/-- When `ringChar K = 2`, the skew-symmetric elements $\mathbf{K}_{C_K(E)}$ are spanned over $K$ by
$\{pp^*, \gamma\lambda^* + \lambda\gamma^* \mid \gamma \neq \lambda, r(\gamma) = r(\lambda)\}$. -/
theorem skewSubmodule_cohn_eq_span_of_ringChar_eq_two (hchar : ringChar K = 2) :
    skewSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (cohnSkewCharTwoSet K (E := E)) :=
  skewSubmodule_cohn_eq_span_two K (@CharTwo.two_eq_zero K _ (ringChar.of_eq hchar))

end Proposition21

/-! ### 2. Annihilation of paths by `(CK2)` elements and normal form in `ckIdeal` -/

section Lemma22And23

section CommRing

variable (K : Type w) {E : Type u} [CommRing K] [Quiver.{v} E]

/-- Multiplication on the right of a `(CK2)` relator `ckElement K v hv` by any edge `e` vanishes
in `CohnPathAlgebra K E`. -/
theorem ckElement_mul_cohnEdge_eq_zero (v : E) (hv : IsRegularVertex v) {a b : E} (e : a ⟶ b) :
    ckElement K v hv * cohnEdge K e = 0 := by
  classical
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  rw [ckElement_eq_sub_sum, sub_mul, Finset.sum_mul]
  by_cases hva : v = a
  · subst hva
    rw [cohnVertex_mul_cohnEdge]
    have hterm : ∀ s : Star v,
        cohnEdge K s.2 * cohnGhostEdge K s.2 * cohnEdge K e =
          if s = ⟨b, e⟩ then cohnEdge K e else 0 := by
      intro s
      rw [mul_assoc]
      by_cases hs : s = ⟨b, e⟩
      · subst hs
        rw [cohnGhostEdge_mul_cohnEdge_self, cohnEdge_mul_cohnVertex,
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · rw [cohnGhostEdge_mul_cohnEdge_of_ne K s.2 e hs, mul_zero,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs)]
    rw [Finset.sum_congr rfl (fun s _ ↦ hterm s), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ _) hn), sub_self]
  · rw [← cohnPath_toPath K e, cohnVertex_mul_cohnPath_of_ne K e.toPath hva, cohnPath_toPath,
      Finset.sum_eq_zero, sub_self]
    intro s _
    rw [mul_assoc, cohnGhostEdge_mul_cohnEdge_of_source_ne K s.2 e hva, mul_zero]

/-- Multiplication on the left of a `(CK2)` relator `ckElement K v hv` by any ghost edge `e*`
vanishes in `CohnPathAlgebra K E`. -/
theorem cohnGhostEdge_mul_ckElement_eq_zero (v : E) (hv : IsRegularVertex v) {a b : E}
    (e : a ⟶ b) : cohnGhostEdge K e * ckElement K v hv = 0 := by
  have h := congrArg Star.star (ckElement_mul_cohnEdge_eq_zero K v hv e)
  simpa only [star_mul, star_ckElement, star_cohnEdge, star_zero] using h

/-- For any regular vertex `v` and path `p` of positive length,
`(v - ∑_{s ∈ s⁻¹(v)} e e*) * p = 0` in `CohnPathAlgebra K E`. -/
theorem ckElement_mul_path_eq_zero (v : E) (hv : IsRegularVertex v) {a b : E} (p : Path a b)
    (hp : 0 < p.length) : ckElement K v hv * cohnPath K p = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, p = (TauCeti.pathFirstArrowEquiv a b).symm s :=
    ⟨TauCeti.pathFirstArrowEquiv a b p, (Equiv.symm_apply_apply _ _).symm⟩
  rcases s with ⟨⟨rfl⟩⟩ | ⟨c, e, q⟩
  · simp [hs] at hp
  · rw [hs, TauCeti.pathFirstArrowEquiv_symm_inr, cohnPath_comp, cohnPath_toPath, ← mul_assoc,
      ckElement_mul_cohnEdge_eq_zero, zero_mul]

/-- For any regular vertex `v` and path `q` of positive length,
`q* * (v - ∑_{s ∈ s⁻¹(v)} e e*) = 0` in `CohnPathAlgebra K E`. -/
theorem ghostPath_mul_ckElement_eq_zero (v : E) (hv : IsRegularVertex v) {a b : E} (q : Path a b)
    (hq : 0 < q.length) : cohnGhostPath K q * ckElement K v hv = 0 := by
  have h := congrArg Star.star (ckElement_mul_path_eq_zero K v hv q hq)
  simpa only [star_mul, star_ckElement, star_cohnPath, star_zero] using h

private theorem cohnVertex_mul_ckElement (v : E) (hv : IsRegularVertex v) :
    cohnVertex K v * ckElement K v hv = ckElement K v hv := by
  classical
  let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
  rw [ckElement_eq_sub_sum, mul_sub, cohnVertex_mul_self, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, cohnVertex_mul_cohnEdge]

private theorem ckElement_mul_cohnVertex (v : E) (hv : IsRegularVertex v) :
    ckElement K v hv * cohnVertex K v = ckElement K v hv := by
  have h := congrArg Star.star (cohnVertex_mul_ckElement K v hv)
  simpa only [star_mul, star_ckElement, star_cohnVertex] using h

/-- Normal-form generator `γ * y_v * ρ*` of `ckIdeal K E`, where `r(γ) = r(ρ) = v ∈ Reg(E)`
and `y_v = ckElement K v hv`. -/
noncomputable def ckDouble (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v) :
    CohnPathAlgebra K E :=
  cohnPath K γ.2 * ckElement K v hv * cohnGhostPath K ρ.2

theorem ckDouble_def (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v) :
    ckDouble K v hv γ ρ = cohnPath K γ.2 * ckElement K v hv * cohnGhostPath K ρ.2 := rfl

@[simp, grind =] theorem star_ckDouble (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v) :
    star (ckDouble K v hv γ ρ) = ckDouble K v hv ρ γ := by
  rw [ckDouble_def, ckDouble_def, star_mul, star_mul, star_cohnGhostPath, star_ckElement,
    star_cohnPath, mul_assoc]

theorem ckDouble_mem_ckIdeal (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v) :
    ckDouble K v hv γ ρ ∈ ckIdeal K E :=
  TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (ckElement_mem_ckIdeal K E hv))

/-- Generating set `{γ * y_v * ρ* | v ∈ Reg(E), γ, ρ ∈ PathTo v}` of `ckIdeal K E`. -/
def ckDoubleMonomialSet : Set (CohnPathAlgebra K E) :=
  {y | ∃ (u : E) (hu : IsRegularVertex u) (γ ρ : TotalPathTo u), y = ckDouble K u hu γ ρ}

private theorem cohnMonomial_mul_ckDouble_mem_span {w u : E} (α β : TotalPathTo w)
    (hu : IsRegularVertex u) (γ ρ : TotalPathTo u) :
    cohnMonomial K ⟨w, α, β⟩ * ckDouble K u hu γ ρ ∈
      Submodule.span K (ckDoubleMonomialSet K (E := E)) := by
  rcases β with ⟨b, β⟩; rcases γ with ⟨c, γ⟩
  rw [cohnMonomial_def, ckDouble_def]
  have hassoc : (cohnPath K α.2 * cohnGhostPath K β) *
      (cohnPath K γ * ckElement K u hu * cohnGhostPath K ρ.2) =
      cohnPath K α.2 * ((cohnGhostPath K β * cohnPath K γ) * ckElement K u hu) *
        cohnGhostPath K ρ.2 := by
    simp only [mul_assoc]
  rw [hassoc]
  by_cases hpre₁ : TauCeti.Quiver.TotalPath.IsPrefix ⟨b, w, β⟩ ⟨c, u, γ⟩
  · obtain ⟨h, r, -, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix K β γ hpre₁
    subst h
    rw [hmul, ← mul_assoc (cohnPath K α.2), ← cohnPath_comp]
    exact Submodule.subset_span ⟨u, hu, ⟨α.1, α.2.comp r⟩, ρ, rfl⟩
  · by_cases hpre₂ : TauCeti.Quiver.TotalPath.IsPrefix ⟨c, u, γ⟩ ⟨b, w, β⟩
    · obtain ⟨h, q, -, hmul⟩ := cohnGhostPath_mul_cohnPath_prefix K γ β hpre₂
      subst h
      have hstar : cohnGhostPath K β * cohnPath K γ = cohnGhostPath K q := by
        have hs := congrArg Star.star hmul
        simpa only [star_mul, star_cohnPath, star_cohnGhostPath] using hs
      rw [hstar]
      by_cases hqlen : q.length = 0
      · obtain rfl := q.eq_of_length_zero hqlen
        obtain rfl := q.eq_nil_of_length_zero hqlen
        rw [cohnGhostPath_nil, cohnVertex_mul_ckElement]
        exact Submodule.subset_span ⟨u, hu, α, ρ, rfl⟩
      · rw [ghostPath_mul_ckElement_eq_zero K u hu q (Nat.pos_of_ne_zero hqlen),
          mul_zero, zero_mul]
        exact Submodule.zero_mem _
    · rw [cohnGhostPath_mul_cohnPath_incomparable K β γ hpre₁ hpre₂,
        zero_mul, mul_zero, zero_mul]
      exact Submodule.zero_mem _

private theorem mul_mem_span_ckDoubleMonomial_left {x y : CohnPathAlgebra K E}
    (hy : y ∈ Submodule.span K (ckDoubleMonomialSet K (E := E))) :
    x * y ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) := by
  have hx : x ∈ Submodule.span K (Set.range (cohnMonomial K (E := E))) := by
    rw [span_cohnMonomial_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨w, α, β⟩, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, hu, γ, ρ, rfl⟩
      exact cohnMonomial_mul_ckDouble_mem_span K α β hu γ ρ
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private theorem star_mem_span_ckDoubleMonomial {y : CohnPathAlgebra K E}
    (hy : y ∈ Submodule.span K (ckDoubleMonomialSet K (E := E))) :
    star y ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨u, hu, γ, ρ, rfl⟩
    rw [star_ckDouble]
    exact Submodule.subset_span ⟨u, hu, ρ, γ, rfl⟩
  · rw [star_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [star_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [CohnPathAlgebra.star_smul_ring]; exact Submodule.smul_mem _ r ha

private theorem mul_mem_span_ckDoubleMonomial_right {x y : CohnPathAlgebra K E}
    (hx : x ∈ Submodule.span K (ckDoubleMonomialSet K (E := E))) :
    x * y ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) := by
  have hstar : star y * star x ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) :=
    mul_mem_span_ckDoubleMonomial_left K (star_mem_span_ckDoubleMonomial K hx)
  have hs := star_mem_span_ckDoubleMonomial K hstar
  simpa only [star_mul, star_star] using hs

/-- Characterization of the Cuntz–Krieger ideal $I \triangleleft C_K(E)$:
$I = \mathrm{span}_K \{\gamma (v - \sum_{e \in s^{-1}(v)} e e^*) \rho^* \mid
v \in \mathrm{Reg}(E), r(\gamma) = r(\rho) = v\}$. -/
theorem mem_ckIdeal_iff_mem_span_ckDouble {x : CohnPathAlgebra K E} :
    x ∈ ckIdeal K E ↔ x ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) := by
  constructor
  · intro hx
    rw [ckIdeal_def] at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy =>
      rcases hy with ⟨v, hv, rfl⟩
      refine Submodule.subset_span ⟨v, hv, ⟨v, Path.nil⟩, ⟨v, Path.nil⟩, ?_⟩
      rw [ckDouble_def, cohnPath_nil, cohnGhostPath_nil, cohnVertex_mul_ckElement,
        ckElement_mul_cohnVertex]
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | neg a _ ha => exact Submodule.neg_mem _ ha
    | left_absorb a b _ hb => exact mul_mem_span_ckDoubleMonomial_left K hb
    | right_absorb b a _ ha => exact mul_mem_span_ckDoubleMonomial_right K ha
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, γ, ρ, rfl⟩
      exact ckDouble_mem_ckIdeal K u hu γ ρ
    · exact TwoSidedIdeal.zero_mem _
    · intro a b _ _ ha hb; exact TwoSidedIdeal.add_mem _ ha hb
    · intro r a _ ha; exact CohnPathAlgebra.smul_mem_twoSidedIdeal K E (ckIdeal K E) r ha

theorem ckDouble_eq_sub_sum (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v)
    [Fintype (Star v)] :
    ckDouble K v hv γ ρ = cohnMonomial K ⟨v, γ, ρ⟩ -
      ∑ s : Star v, cohnMonomial K ⟨s.1, ⟨γ.1, γ.2.cons s.2⟩, ⟨ρ.1, ρ.2.cons s.2⟩⟩ := by
  rw [ckDouble_def, ckElement_eq_sub_sum, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, cohnVertex_mul_cohnGhostPath]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [cohnMonomial_def, cohnPath_cons, cohnGhostPath_cons, mul_assoc]

/-- Index type `(v, γ, ρ)` with `v ∈ Reg(E)` and `r(γ) = r(ρ) = v` for `ckDouble`. -/
abbrev CKDoubleIndex (E : Type u) [Quiver.{v} E] : Type (max u v) :=
  Σ v : {v : E // IsRegularVertex v}, TotalPathTo v.1 × TotalPathTo v.1

/-- Evaluation of `ckDouble` on `CKDoubleIndex E`. -/
noncomputable def ckDoubleOf (idx : CKDoubleIndex E) : CohnPathAlgebra K E :=
  ckDouble K idx.1.1 idx.1.2 idx.2.1 idx.2.2

theorem ckDoubleOf_def (idx : CKDoubleIndex E) :
    ckDoubleOf K idx = ckDouble K idx.1.1 idx.1.2 idx.2.1 idx.2.2 := rfl

private theorem ckDoubleOf_mem_span_iff {x : CohnPathAlgebra K E} :
    x ∈ Submodule.span K (ckDoubleMonomialSet K (E := E)) ↔
      x ∈ Submodule.span K (Set.range (ckDoubleOf K (E := E))) := by
  have hr : Set.range (ckDoubleOf K (E := E)) = ckDoubleMonomialSet K (E := E) := by
    ext y
    constructor
    · rintro ⟨⟨⟨u, hu⟩, γ, ρ⟩, rfl⟩; exact ⟨u, hu, γ, ρ, rfl⟩
    · rintro ⟨u, hu, γ, ρ, rfl⟩; exact ⟨⟨⟨u, hu⟩, γ, ρ⟩, rfl⟩
  rw [hr]

private theorem repr_ckDoubleOf_eq_one_of_eq (idx : CKDoubleIndex E) :
    (cohnBasis K).repr (ckDoubleOf K idx) ⟨idx.1.1, idx.2.1, idx.2.2⟩ = 1 := by
  classical
  let _ : Fintype (Star idx.1.1) := @Fintype.ofFinite (Star idx.1.1) idx.1.2.2
  rw [ckDoubleOf_def, ckDouble_eq_sub_sum, map_sub, Finsupp.sub_apply, map_sum,
    finset_sum_finsupp_apply, ← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ s : Star idx.1.1,
      (cohnBasis K).repr (cohnMonomial K
        ⟨s.1, ⟨idx.2.1.1, idx.2.1.2.cons s.2⟩, ⟨idx.2.2.1, idx.2.2.2.cons s.2⟩⟩)
        ⟨idx.1.1, idx.2.1, idx.2.2⟩ = 0 := by
    intro s
    rw [← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    have := congrArg (fun z : GhostMonomialIndex E ↦ z.2.1.2.length) heq
    simp only [Path.length_cons] at this
    omega
  rw [Finset.sum_eq_zero (fun s _ ↦ h2 s), sub_zero]

private theorem repr_ckDoubleOf_eq_zero_of_lt_sum (idx : CKDoubleIndex E)
    (g : GhostMonomialIndex E)
    (hlt : g.2.1.2.length + g.2.2.2.length ≤ idx.2.1.2.length + idx.2.2.2.length)
    (hne : g ≠ ⟨idx.1.1, idx.2.1, idx.2.2⟩) :
    (cohnBasis K).repr (ckDoubleOf K idx) g = 0 := by
  classical
  let _ : Fintype (Star idx.1.1) := @Fintype.ofFinite (Star idx.1.1) idx.1.2.2
  rw [ckDoubleOf_def, ckDouble_eq_sub_sum, map_sub, Finsupp.sub_apply, map_sum,
    finset_sum_finsupp_apply]
  have h1 : (cohnBasis K).repr (cohnMonomial K ⟨idx.1.1, idx.2.1, idx.2.2⟩) g = 0 := by
    rw [← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
    intro heq; exact absurd heq.symm hne
  have h2 : ∀ s : Star idx.1.1,
      (cohnBasis K).repr (cohnMonomial K
        ⟨s.1, ⟨idx.2.1.1, idx.2.1.2.cons s.2⟩, ⟨idx.2.2.1, idx.2.2.2.cons s.2⟩⟩) g = 0 := by
    intro s
    rw [← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    have := congrArg (fun z : GhostMonomialIndex E ↦ z.2.1.2.length + z.2.2.2.length) heq
    simp only [Path.length_cons] at this
    omega
  rw [h1, Finset.sum_eq_zero (fun s _ ↦ h2 s), sub_zero]

/-- The family `ckDoubleOf K` is `K`-linearly independent in `CohnPathAlgebra K E` over any
commutative ring `K` with `[Nontrivial K]` (or trivially over any `CommRing K`). -/
theorem linearIndependent_ckDoubleOf :
    LinearIndependent K (ckDoubleOf K (E := E)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  by_contra hgj
  let s' := s.filter (fun z ↦ g z ≠ 0)
  have hj' : j ∈ s' := Finset.mem_filter.mpr ⟨hj, hgj⟩
  obtain ⟨m, hm, hmin⟩ := s'.exists_min_image
    (fun z : CKDoubleIndex E ↦ z.2.1.2.length + z.2.2.2.length) ⟨j, hj'⟩
  have hmg : g m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hzero : (cohnBasis K).repr (∑ z ∈ s, g z • ckDoubleOf K z) ⟨m.1.1, m.2.1, m.2.2⟩ = 0 := by
    rw [hg, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [map_sum, finset_sum_finsupp_apply] at hzero
  have hterm : ∀ z ∈ s,
      (cohnBasis K).repr (g z • ckDoubleOf K z) ⟨m.1.1, m.2.1, m.2.2⟩ =
        if z = m then g m else 0 := by
    intro z hz
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hzm : z = m
    · subst hzm
      rw [repr_ckDoubleOf_eq_one_of_eq, mul_one, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    · by_cases hgz : g z = 0
      · rw [hgz, zero_mul, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hzm)]
      · have hz' : z ∈ s' := Finset.mem_filter.mpr ⟨hz, hgz⟩
        have hle := hmin z hz'
        have hne : (⟨m.1.1, m.2.1, m.2.2⟩ : GhostMonomialIndex E) ≠ ⟨z.1.1, z.2.1, z.2.2⟩ := by
          intro heq; apply hzm
          rcases m with ⟨⟨v₁, hv₁⟩, γ₁, ρ₁⟩; rcases z with ⟨⟨v₂, hv₂⟩, γ₂, ρ₂⟩
          dsimp only at heq
          obtain ⟨rfl, hp⟩ := Sigma.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (eq_of_heq hp)
          rfl
        rw [repr_ckDoubleOf_eq_zero_of_lt_sum K z _ hle hne, mul_zero,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq hzm)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_filter.mp hm).1 hn)] at hzero
  exact hmg hzero

/-- Involution-induced swap `(v, γ, ρ) ↦ (v, ρ, γ)` on `CKDoubleIndex E`. -/
def CKDoubleIndex.swap (idx : CKDoubleIndex E) : CKDoubleIndex E :=
  ⟨idx.1, idx.2.2, idx.2.1⟩

@[simp, grind =] theorem CKDoubleIndex.swap_swap (idx : CKDoubleIndex E) :
    idx.swap.swap = idx := by
  rcases idx with ⟨_, _, _⟩; rfl

theorem CKDoubleIndex.swap_injective :
    Function.Injective (CKDoubleIndex.swap (E := E)) := by
  intro a b h
  have := congrArg CKDoubleIndex.swap h
  simpa only [swap_swap] using this

@[simp, grind =] theorem ckDoubleOf_swap (idx : CKDoubleIndex E) :
    ckDoubleOf K idx.swap = star (ckDoubleOf K idx) := by
  rcases idx with ⟨⟨v, hv⟩, γ, ρ⟩
  rw [CKDoubleIndex.swap, ckDoubleOf_def, ckDoubleOf_def, star_ckDouble]

/-- The Cuntz–Krieger ideal `ckIdeal K E` viewed as a `K`-submodule of `CohnPathAlgebra K E`. -/
noncomputable def ckIdealSubmodule : Submodule K (CohnPathAlgebra K E) where
  carrier := ckIdeal K E
  zero_mem' := TwoSidedIdeal.zero_mem _
  add_mem' := TwoSidedIdeal.add_mem _
  smul_mem' := CohnPathAlgebra.smul_mem_twoSidedIdeal K E (ckIdeal K E)

@[simp, grind =] theorem mem_ckIdealSubmodule_iff {x : CohnPathAlgebra K E} :
    x ∈ ckIdealSubmodule K (E := E) ↔ x ∈ ckIdeal K E := Iff.rfl

end CommRing

section FieldLemma23

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

private theorem ckDoubleOf_star_eq {x : CohnPathAlgebra K E}
    (s : Finset (CKDoubleIndex E)) (g : CKDoubleIndex E → K)
    (hx : x = ∑ idx ∈ s, g idx • ckDoubleOf K idx)
    (hs_nz : ∀ idx ∈ s, g idx ≠ 0) :
    ∀ {eps : K}, (eps = 1 ∨ eps = -1) → star x = eps • x →
      ∀ idx ∈ s, idx.swap ∈ s ∧ g idx.swap = eps * g idx := by
  classical
  intro eps heps hsx
  have hsx' : ∑ idx ∈ s, g idx • ckDoubleOf K idx.swap =
      ∑ idx ∈ s, (eps * g idx) • ckDoubleOf K idx := by
    have hL : star x = ∑ idx ∈ s, g idx • ckDoubleOf K idx.swap := by
      rw [hx, star_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [CohnPathAlgebra.star_smul_ring, ckDoubleOf_swap]
    have hR : eps • x = ∑ idx ∈ s, (eps * g idx) • ckDoubleOf K idx := by
      rw [hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [smul_smul]
    rw [← hL, ← hR, hsx]
  let φ : CKDoubleIndex E → CKDoubleIndex E := CKDoubleIndex.swap
  have hsumL : ∑ idx ∈ s, g idx • ckDoubleOf K (φ idx) =
      ∑ idx ∈ s.image φ, g (φ idx) • ckDoubleOf K idx := by
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ CKDoubleIndex.swap_injective hab)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [φ]; rw [CKDoubleIndex.swap_swap]
  rw [hsumL] at hsx'
  let t := s ∪ s.image φ
  have hdiff : ∑ idx ∈ t, ((if idx ∈ s.image φ then g (φ idx) else 0) -
      (if idx ∈ s then eps * g idx else 0)) • ckDoubleOf K idx = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero, ite_smul, zero_smul]
    have hf1 : (∑ idx ∈ t, if idx ∈ s.image φ then g (φ idx) • ckDoubleOf K idx else 0) =
        ∑ idx ∈ s.image φ, g (φ idx) • ckDoubleOf K idx := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hidx hn)]
      · intro idx _ hnot
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hf2 : (∑ idx ∈ t, if idx ∈ s then (eps * g idx) • ckDoubleOf K idx else 0) =
        ∑ idx ∈ s, (eps * g idx) • ckDoubleOf K idx := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hidx hn)]
      · intro idx _ hnot
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    rw [hf1, hf2, hsx']
  have hlin := (linearIndependent_iff'.mp (linearIndependent_ckDoubleOf K (E := E))) t _ hdiff
  intro idx hidx
  have hmem_im : φ idx ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem φ hidx)
  have h0 := sub_eq_zero.mp (hlin (φ idx) hmem_im)
  have him_l : φ idx ∈ s.image φ := Finset.mem_image_of_mem φ hidx
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd him_l hn)] at h0
  have hφ_inv : φ (φ idx) = idx := CKDoubleIndex.swap_swap idx
  rw [hφ_inv] at h0
  by_cases hmem_s : φ idx ∈ s
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmem_s hn)] at h0
    refine ⟨hmem_s, ?_⟩
    rcases heps with rfl | rfl
    · simpa [φ] using h0.symm
    · rw [neg_one_mul] at h0 ⊢
      exact neg_eq_iff_eq_neg.mp h0.symm
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hmem_s)] at h0
    exact absurd h0 (hs_nz idx hidx)

/-- Diagonal ideal-symmetric generators
$\{\gamma y_v \gamma^* \mid r(\gamma) = v \in \mathrm{Reg}(E)\}$. -/
def ckSymmDiagSet : Set (CohnPathAlgebra K E) :=
  {y | ∃ (v : E) (hv : IsRegularVertex v) (γ : TotalPathTo v), y = ckDouble K v hv γ γ}

/-- Paired off-diagonal ideal-symmetric generators
$\{\gamma y_v \rho^* + \rho y_v \gamma^* \mid \gamma \neq \rho, r(\gamma) = r(\rho) = v \in
\mathrm{Reg}(E)\}$. -/
def ckSymmPairSet : Set (CohnPathAlgebra K E) :=
  {y | ∃ (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v),
    γ ≠ ρ ∧ y = ckDouble K v hv γ ρ + ckDouble K v hv ρ γ}

/-- Paired off-diagonal ideal-skew generators
$\{\gamma y_v \rho^* - \rho y_v \gamma^* \mid \gamma \neq \rho, r(\gamma) = r(\rho) = v \in
\mathrm{Reg}(E)\}$. -/
def ckSkewPairSet : Set (CohnPathAlgebra K E) :=
  {y | ∃ (v : E) (hv : IsRegularVertex v) (γ ρ : TotalPathTo v),
    γ ≠ ρ ∧ y = ckDouble K v hv γ ρ - ckDouble K v hv ρ γ}

/-- Repaired characterization of $I \cap \mathbf{S}_{C_K(E)}$: over any field $K$ and directed
graph $E$, $I \cap \mathbf{S}_{C_K(E)}$ is spanned by the diagonal terms $\gamma y_v \gamma^*$
together with the symmetric pairs $\gamma y_v \rho^* + \rho y_v \gamma^*$ ($\gamma \neq \rho$). -/
theorem ckIdeal_inter_symm_eq_span :
    ckIdealSubmodule K (E := E) ⊓ symmSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (ckSymmDiagSet K (E := E) ∪ ckSymmPairSet K (E := E)) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf, mem_ckIdealSubmodule_iff, mem_ckIdeal_iff_mem_span_ckDouble,
      ckDoubleOf_mem_span_iff, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨⟨c, hcx⟩, hxsymm⟩
    have hsx : star x = (1 : K) • x := by
      rw [one_smul]; exact (mem_symmSubmodule_iff K).mp hxsymm
    have hcoeff := ckDoubleOf_star_eq K c.support c (by rw [← hcx, Finsupp.sum])
      (fun idx hidx ↦ Finsupp.mem_support_iff.mp hidx) (Or.inl rfl) hsx
    have hx_sum : x = ∑ idx ∈ c.support, c idx • ckDoubleOf K idx := by
      rw [← hcx, Finsupp.sum]
    have hmem : ∀ s : Finset (CKDoubleIndex E),
        (∀ idx ∈ s, idx.swap ∈ s ∧ c idx.swap = 1 * c idx) →
        ∑ idx ∈ s, c idx • ckDoubleOf K idx ∈
          Submodule.span K (ckSymmDiagSet K (E := E) ∪ ckSymmPairSet K (E := E)) := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hs
        by_cases hemp : s = ∅
        · subst hemp; simp
        · obtain ⟨idx, hidx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          rcases idx with ⟨⟨v, hv⟩, γ, ρ⟩
          by_cases hgr : γ = ρ
          · subst hgr
            let d : CKDoubleIndex E := ⟨⟨v, hv⟩, γ, γ⟩
            have hd_swap : d.swap = d := rfl
            have hs' : ∀ j ∈ s.erase d, j.swap ∈ s.erase d ∧ c j.swap = 1 * c j := by
              intro j hj
              rw [Finset.mem_erase] at hj ⊢
              refine ⟨⟨fun heq ↦ hj.1 (CKDoubleIndex.swap_injective (heq.trans hd_swap.symm)),
                (hs j hj.2).1⟩, (hs j hj.2).2⟩
            have hrest := ih (s.erase d) (Finset.erase_ssubset hidx) hs'
            rw [← Finset.add_sum_erase s _ hidx]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hrest
            exact Submodule.subset_span (Or.inl ⟨v, hv, γ, rfl⟩)
          · let i₁ : CKDoubleIndex E := ⟨⟨v, hv⟩, γ, ρ⟩
            have hne : i₁.swap ≠ i₁ := by
              intro heq; apply hgr
              have hp := Sigma.mk.inj heq
              exact (Prod.ext_iff.mp (eq_of_heq hp.2)).1.symm
            have hi2_e : i₁.swap ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne, (hs i₁ hidx).1⟩
            let t := (s.erase i₁).erase i₁.swap
            have ht_sub : t ⊂ s := (Finset.erase_ssubset hi2_e).trans (Finset.erase_ssubset hidx)
            have hts : ∀ j ∈ t, j.swap ∈ t ∧ c j.swap = 1 * c j := by
              intro j hj
              rw [Finset.mem_erase, Finset.mem_erase] at hj ⊢
              refine ⟨⟨fun heq ↦ hj.2.1 (CKDoubleIndex.swap_injective heq),
                fun heq ↦ hj.1 (by
                  simpa only [CKDoubleIndex.swap_swap] using congrArg CKDoubleIndex.swap heq),
                (hs j hj.2.2).1⟩, (hs j hj.2.2).2⟩
            have hrest := ih t ht_sub hts
            rw [← Finset.add_sum_erase s _ hidx, ← Finset.add_sum_erase (s.erase i₁) _ hi2_e,
              ← add_assoc]
            have hpair : c i₁ • ckDoubleOf K i₁ + c i₁.swap • ckDoubleOf K i₁.swap =
                c i₁ • (ckDoubleOf K i₁ + ckDoubleOf K i₁.swap) := by
              rw [(hs i₁ hidx).2, one_mul, smul_add]
            rw [hpair]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hrest
            exact Submodule.subset_span (Or.inr ⟨v, hv, γ, ρ, hgr, rfl⟩)
    rw [hx_sum]
    exact hmem c.support hcoeff
  · rw [Submodule.span_le]
    rintro y (⟨v, hv, γ, rfl⟩ | ⟨v, hv, γ, ρ, -, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_inf, mem_ckIdealSubmodule_iff, mem_symmSubmodule_iff,
        star_ckDouble]
      exact ⟨ckDouble_mem_ckIdeal K v hv γ γ, rfl⟩
    · rw [SetLike.mem_coe, Submodule.mem_inf, mem_ckIdealSubmodule_iff]
      refine ⟨TwoSidedIdeal.add_mem _ (ckDouble_mem_ckIdeal K v hv γ ρ)
        (ckDouble_mem_ckIdeal K v hv ρ γ), ?_⟩
      rw [mem_symmSubmodule_iff, star_add, star_ckDouble, star_ckDouble, add_comm]

/-- When `char(K) = 2`, $I \cap \mathbf{K}_{C_K(E)} = I \cap \mathbf{S}_{C_K(E)}$. -/
theorem ckIdeal_inter_skew_eq_inter_symm (h2 : (2 : K) = 0) :
    ckIdealSubmodule K (E := E) ⊓ skewSubmodule K (A := CohnPathAlgebra K E) =
      ckIdealSubmodule K (E := E) ⊓ symmSubmodule K (A := CohnPathAlgebra K E) := by
  rw [skewSubmodule_eq_symmSubmodule_of_two_eq_zero K h2]

/-- Repaired characterization of $I \cap \mathbf{K}_{C_K(E)}$ when `char(K) ≠ 2`:
$I \cap \mathbf{K}_{C_K(E)}$ is spanned by the skew-symmetric ideal pairs
$\gamma y_v \rho^* - \rho y_v \gamma^*$ ($\gamma \neq \rho$, $r(\gamma) = r(\rho) = v \in
\mathrm{Reg}(E)$). -/
theorem ckIdeal_inter_skew_eq_span_ne_two (h2 : (2 : K) ≠ 0) :
    ckIdealSubmodule K (E := E) ⊓ skewSubmodule K (A := CohnPathAlgebra K E) =
      Submodule.span K (ckSkewPairSet K (E := E)) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf, mem_ckIdealSubmodule_iff, mem_ckIdeal_iff_mem_span_ckDouble,
      ckDoubleOf_mem_span_iff, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨⟨c, hcx⟩, hxskew⟩
    have hsx : star x = (-1 : K) • x := by
      rw [neg_one_smul]; exact (mem_skewSubmodule_iff K).mp hxskew
    have hcoeff := ckDoubleOf_star_eq K c.support c (by rw [← hcx, Finsupp.sum])
      (fun idx hidx ↦ Finsupp.mem_support_iff.mp hidx) (Or.inr rfl) hsx
    have hx_sum : x = ∑ idx ∈ c.support, c idx • ckDoubleOf K idx := by
      rw [← hcx, Finsupp.sum]
    have hmem : ∀ s : Finset (CKDoubleIndex E),
        (∀ idx ∈ s, c idx ≠ 0 ∧ idx.swap ∈ s ∧ c idx.swap = -1 * c idx) →
        ∑ idx ∈ s, c idx • ckDoubleOf K idx ∈
          Submodule.span K (ckSkewPairSet K (E := E)) := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hs
        by_cases hemp : s = ∅
        · subst hemp; simp
        · obtain ⟨idx, hidx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          rcases idx with ⟨⟨v, hv⟩, γ, ρ⟩
          by_cases hgr : γ = ρ
          · subst hgr
            let d : CKDoubleIndex E := ⟨⟨v, hv⟩, γ, γ⟩
            have h0 : c d = -1 * c d := (hs d hidx).2.2
            rw [neg_one_mul] at h0
            have h2c : (2 : K) * c d = 0 := by
              rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h0
            exact absurd ((mul_eq_zero.mp h2c).resolve_left h2) (hs d hidx).1
          · let i₁ : CKDoubleIndex E := ⟨⟨v, hv⟩, γ, ρ⟩
            have hne : i₁.swap ≠ i₁ := by
              intro heq; apply hgr
              have hp := Sigma.mk.inj heq
              exact (Prod.ext_iff.mp (eq_of_heq hp.2)).1.symm
            have hi2_e : i₁.swap ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne, (hs i₁ hidx).2.1⟩
            let t := (s.erase i₁).erase i₁.swap
            have ht_sub : t ⊂ s := (Finset.erase_ssubset hi2_e).trans (Finset.erase_ssubset hidx)
            have hts : ∀ j ∈ t, c j ≠ 0 ∧ j.swap ∈ t ∧ c j.swap = -1 * c j := by
              intro j hj
              rw [Finset.mem_erase, Finset.mem_erase] at hj ⊢
              refine ⟨(hs j hj.2.2).1, ⟨fun heq ↦ hj.2.1 (CKDoubleIndex.swap_injective heq),
                fun heq ↦ hj.1 (by
                  simpa only [CKDoubleIndex.swap_swap] using congrArg CKDoubleIndex.swap heq),
                (hs j hj.2.2).2.1⟩, (hs j hj.2.2).2.2⟩
            have hrest := ih t ht_sub hts
            rw [← Finset.add_sum_erase s _ hidx, ← Finset.add_sum_erase (s.erase i₁) _ hi2_e,
              ← add_assoc]
            have hpair : c i₁ • ckDoubleOf K i₁ + c i₁.swap • ckDoubleOf K i₁.swap =
                c i₁ • (ckDoubleOf K i₁ - ckDoubleOf K i₁.swap) := by
              rw [(hs i₁ hidx).2.2, neg_one_mul, neg_smul, ← sub_eq_add_neg, smul_sub]
            rw [hpair]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hrest
            exact Submodule.subset_span ⟨v, hv, γ, ρ, hgr, rfl⟩
    rw [hx_sum]
    exact hmem c.support fun idx hidx ↦
      ⟨Finsupp.mem_support_iff.mp hidx, hcoeff idx hidx⟩
  · rw [Submodule.span_le]
    rintro y ⟨v, hv, γ, ρ, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_inf, mem_ckIdealSubmodule_iff]
    refine ⟨TwoSidedIdeal.sub_mem _ (ckDouble_mem_ckIdeal K v hv γ ρ)
      (ckDouble_mem_ckIdeal K v hv ρ γ), ?_⟩
    rw [mem_skewSubmodule_iff, star_sub, star_ckDouble, star_ckDouble, neg_sub]

/-- Exact condition for $I \cap \mathbf{K}_{C_K(E)} = 0$ when `char(K) ≠ 2`:
$I \cap \mathbf{K}_{C_K(E)} = \bot$ holds if and only if no regular vertex of `E` is the range of
any edge. -/
theorem ckIdeal_inter_skew_eq_bot_iff (h2 : (2 : K) ≠ 0) :
    ckIdealSubmodule K (E := E) ⊓ skewSubmodule K (A := CohnPathAlgebra K E) = ⊥ ↔
      ∀ (v : E), IsRegularVertex v → ∀ {u : E}, IsEmpty (u ⟶ v) := by
  classical
  rw [ckIdeal_inter_skew_eq_span_ne_two K h2, Submodule.span_eq_bot]
  constructor
  · intro h v hv u
    refine ⟨fun e ↦ ?_⟩
    let γ : TotalPathTo v := ⟨v, Path.nil⟩
    let ρ : TotalPathTo v := ⟨u, e.toPath⟩
    have hgr : γ ≠ ρ := by
      intro heq
      have hlen := congrArg (fun z : TotalPathTo v ↦ z.2.length) heq
      simp [γ, ρ] at hlen
    have hz : ckDouble K v hv γ ρ - ckDouble K v hv ρ γ = 0 :=
      h _ ⟨v, hv, γ, ρ, hgr, rfl⟩
    let i₁ : CKDoubleIndex E := ⟨⟨v, hv⟩, γ, ρ⟩
    let i₂ : CKDoubleIndex E := ⟨⟨v, hv⟩, ρ, γ⟩
    have hi : i₁ ≠ i₂ := by
      intro heq; apply hgr
      exact (Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj heq).2)).1
    have hsum : ∑ idx ∈ ({i₁, i₂} : Finset (CKDoubleIndex E)),
        (if idx = i₁ then (1 : K) else -1) • ckDoubleOf K idx = 0 := by
      rw [Finset.sum_pair hi, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn.symm hi), one_smul, neg_one_smul,
        ← sub_eq_add_neg]
      exact hz
    have h1 := (linearIndependent_iff'.mp (linearIndependent_ckDoubleOf K (E := E)))
      {i₁, i₂} _ hsum i₁ (Finset.mem_insert_self _ _)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at h1
    exact one_ne_zero h1
  · intro hempty y ⟨v, hv, γ, ρ, hgr, _⟩
    have hnil : ∀ p : TotalPathTo v, p = ⟨v, Path.nil⟩ := by
      rintro ⟨a, p⟩
      cases p with
      | nil => rfl
      | cons _ f => exact False.elim ((hempty v hv).false f)
    exact absurd ((hnil γ).trans (hnil ρ).symm) hgr

private theorem repr_eq_zero_of_mem_span_ckSymmDiagSet
    {y : CohnPathAlgebra K E} (hy : y ∈ Submodule.span K (ckSymmDiagSet K (E := E)))
    (idx : GhostMonomialIndex E) (hne : idx.2.1 ≠ idx.2.2) :
    (cohnBasis K).repr y idx = 0 := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v, hv, γ, rfl⟩
    let _ : Fintype (Star v) := @Fintype.ofFinite (Star v) hv.2
    rw [ckDouble_eq_sub_sum, map_sub, Finsupp.sub_apply, map_sum, finset_sum_finsupp_apply]
    have h1 : (cohnBasis K).repr (cohnMonomial K ⟨v, γ, γ⟩) idx = 0 := by
      rw [← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; subst heq; exact absurd rfl hne
    have h2 : ∀ s : Star v,
        (cohnBasis K).repr (cohnMonomial K
          ⟨s.1, ⟨γ.1, γ.2.cons s.2⟩, ⟨γ.1, γ.2.cons s.2⟩⟩) idx = 0 := by
      intro s
      rw [← cohnBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
      intro heq; subst heq; exact absurd rfl hne
    rw [h1, Finset.sum_eq_zero (fun s _ ↦ h2 s), sub_zero]
  · rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · intro a b _ _ ha hb
    rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]

/-- Exact condition for $I \cap \mathbf{S}_{C_K(E)}$ to equal the diagonal span
$\mathrm{span}_K \{\gamma y_v \gamma^* \mid r(\gamma) = v \in \mathrm{Reg}(E)\}$ over any field `K`:
this equality holds if and only if no regular vertex of `E` is the range of any edge. -/
theorem ckIdeal_inter_symm_eq_span_diag_iff :
    ckIdealSubmodule K (E := E) ⊓ symmSubmodule K (A := CohnPathAlgebra K E) =
        Submodule.span K (ckSymmDiagSet K (E := E)) ↔
      ∀ (v : E), IsRegularVertex v → ∀ {u : E}, IsEmpty (u ⟶ v) := by
  constructor
  · intro heq v hv u
    refine ⟨fun e₀ ↦ ?_⟩
    let γ : TotalPathTo v := ⟨v, Path.nil⟩
    let ρ : TotalPathTo v := ⟨u, e₀.toPath⟩
    have hgr : γ ≠ ρ := by
      intro h
      have hlen := congrArg (fun z : TotalPathTo v ↦ z.2.length) h
      simp [γ, ρ] at hlen
    let z := ckDouble K v hv γ ρ + ckDouble K v hv ρ γ
    have hz_mem : z ∈ ckIdealSubmodule K (E := E) ⊓
        symmSubmodule K (A := CohnPathAlgebra K E) := by
      rw [ckIdeal_inter_symm_eq_span]
      exact Submodule.subset_span (Or.inr ⟨v, hv, γ, ρ, hgr, rfl⟩)
    rw [heq] at hz_mem
    have hzero := repr_eq_zero_of_mem_span_ckSymmDiagSet K hz_mem ⟨v, γ, ρ⟩ hgr
    have h1 : (cohnBasis K).repr (ckDouble K v hv γ ρ) ⟨v, γ, ρ⟩ = 1 :=
      repr_ckDoubleOf_eq_one_of_eq K ⟨⟨v, hv⟩, γ, ρ⟩
    have h2 : (cohnBasis K).repr (ckDouble K v hv ρ γ) ⟨v, γ, ρ⟩ = 0 := by
      refine repr_ckDoubleOf_eq_zero_of_lt_sum K ⟨⟨v, hv⟩, ρ, γ⟩ ⟨v, γ, ρ⟩ (by simp [γ, ρ]) ?_
      intro h
      exact hgr (Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj h).2)).1
    rw [show z = ckDouble K v hv γ ρ + ckDouble K v hv ρ γ from rfl,
      map_add, Finsupp.add_apply, h1, h2, add_zero] at hzero
    exact one_ne_zero hzero
  · intro hempty
    rw [ckIdeal_inter_symm_eq_span]
    have hpair_empty : ckSymmPairSet K (E := E) = ∅ := by
      ext y
      constructor
      · rintro ⟨v, hv, γ, ρ, hgr, -⟩
        have hnil : ∀ p : TotalPathTo v, p = ⟨v, Path.nil⟩ := by
          rintro ⟨a, p⟩
          cases p with
          | nil => rfl
          | cons _ f => exact False.elim ((hempty v hv).false f)
        exact absurd ((hnil γ).trans (hnil ρ).symm) hgr
      · rintro ⟨⟩
    rw [hpair_empty, Set.union_empty]

end FieldLemma23

/-! ### 3. Counterexamples to the un-repaired ideal-intersection claims on $a \to v \to b$ -/

section Counterexamples

/-- Vertices of the 3-vertex acyclic directed path $a \xrightarrow{e} v \xrightarrow{f} b$. -/
inductive ThreePathVertex : Type
  | a | v | b
  deriving DecidableEq

/-- Edges of $a \xrightarrow{e} v \xrightarrow{f} b$. -/
inductive ThreePathEdge : ThreePathVertex → ThreePathVertex → Type
  | e : ThreePathEdge .a .v
  | f : ThreePathEdge .v .b
  deriving DecidableEq

/-- Quiver structure on `ThreePathVertex` with edges `a ⟶ v ⟶ b`. -/
instance instQuiverThreePathVertex : Quiver ThreePathVertex where
  Hom := ThreePathEdge

private instance instSubsingletonStarThreePathV :
    Subsingleton (Star ThreePathVertex.v) where
  allEq := by
    rintro ⟨u₁, g₁⟩ ⟨u₂, g₂⟩
    cases g₁; cases g₂; rfl

/-- The middle vertex `ThreePathVertex.v` of $a \to v \to b$ is regular (`|s⁻¹(v)| = 1`). -/
theorem isRegularVertex_threePath_v : IsRegularVertex ThreePathVertex.v :=
  ⟨⟨⟨.b, .f⟩⟩, Finite.of_subsingleton⟩

/-- On the finite acyclic graph $a \to v \to b$ over any field $K$, the diagonal span
$\mathrm{span}_K\{\gamma y_w \gamma^*\}$ is strictly smaller than
$I \cap \mathbf{S}_{C_K(E)}$. -/
theorem ckIdeal_inter_symm_ne_span_diag_threePath (K : Type w) [Field K] :
    ckIdealSubmodule K (E := ThreePathVertex) ⊓
        symmSubmodule K (A := CohnPathAlgebra K ThreePathVertex) ≠
      Submodule.span K (ckSymmDiagSet K (E := ThreePathVertex)) := by
  intro heq
  rw [ckIdeal_inter_symm_eq_span_diag_iff K] at heq
  exact (heq ThreePathVertex.v isRegularVertex_threePath_v).false ThreePathEdge.e

/-- On the finite acyclic graph $a \to v \to b$ over any field $K$ with `char(K) ≠ 2`,
$I \cap \mathbf{K}_{C_K(E)} \neq 0$. -/
theorem ckIdeal_inter_skew_ne_bot_threePath (K : Type w) [Field K] (h2 : (2 : K) ≠ 0) :
    ckIdealSubmodule K (E := ThreePathVertex) ⊓
        skewSubmodule K (A := CohnPathAlgebra K ThreePathVertex) ≠ ⊥ := by
  intro hbot
  rw [ckIdeal_inter_skew_eq_bot_iff K h2] at hbot
  exact (hbot ThreePathVertex.v isRegularVertex_threePath_v).false ThreePathEdge.e

end Counterexamples

end Lemma22And23

/-! ### 4. Skew-symmetric elements of `LeavittPathAlgebra` -/

section Proposition24

variable (K : Type w) {E : Type u} [Field K] [Quiver.{v} E]

/-- `cohnToLeavitt K E` bundled as a `K`-linear map `CohnPathAlgebra K E →ₗ[K]
LeavittPathAlgebra K E`. -/
noncomputable def cohnToLeavittLinear :
    CohnPathAlgebra K E →ₗ[K] LeavittPathAlgebra K E where
  toFun := cohnToLeavitt K E
  map_add' := map_add (cohnToLeavitt K E)
  map_smul' := map_smul (cohnToLeavitt K E)

@[simp, grind =] theorem cohnToLeavittLinear_apply (x : CohnPathAlgebra K E) :
    cohnToLeavittLinear K (E := E) x = cohnToLeavitt K E x := rfl

/-- Generating set `{γ * μ* - μ * γ* | γ ≠ μ, r(γ) = r(μ)}` of
$\mathbf{K}_{L_K(E)}$ when `char(K) ≠ 2`. -/
def leavittSkewDiffSet : Set (LeavittPathAlgebra K E) :=
  {y | ∃ (w : E) (γ μ : TotalPathTo w), γ ≠ μ ∧
    y = leavittPath K γ.2 * leavittGhostPath K μ.2 - leavittPath K μ.2 * leavittGhostPath K γ.2}

/-- Generating set `{p * p*, γ * μ* + μ * γ* | γ ≠ μ, r(γ) = r(μ)}` of
$\mathbf{K}_{L_K(E)}$ when `char(K) = 2`. -/
def leavittSkewCharTwoSet : Set (LeavittPathAlgebra K E) :=
  {y | (∃ (w : E) (p : TotalPathTo w), y = leavittPath K p.2 * leavittGhostPath K p.2) ∨
    (∃ (w : E) (γ μ : TotalPathTo w), γ ≠ μ ∧
      y = leavittPath K γ.2 * leavittGhostPath K μ.2 +
        leavittPath K μ.2 * leavittGhostPath K γ.2)}

private theorem exists_diag_add_self_star_of_mem_inter_symm
    {y : CohnPathAlgebra K E}
    (hy : y ∈ ckIdealSubmodule K (E := E) ⊓ symmSubmodule K (A := CohnPathAlgebra K E)) :
    ∃ d ∈ Submodule.span K (ckSymmDiagSet K (E := E)),
      ∃ u ∈ ckIdeal K E, y = d + (u + star u) := by
  rw [ckIdeal_inter_symm_eq_span] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ (hdiag | ⟨v, hv, γ, ρ, -, rfl⟩)
    · exact ⟨_, Submodule.subset_span hdiag, 0, TwoSidedIdeal.zero_mem _, by simp⟩
    · refine ⟨0, Submodule.zero_mem _, ckDouble K v hv γ ρ, ckDouble_mem_ckIdeal K v hv γ ρ, ?_⟩
      rw [zero_add, star_ckDouble]
  · exact ⟨0, Submodule.zero_mem _, 0, TwoSidedIdeal.zero_mem _, by simp⟩
  · rintro a b _ _ ⟨d₁, hd₁, u₁, hu₁, rfl⟩ ⟨d₂, hd₂, u₂, hu₂, rfl⟩
    refine ⟨d₁ + d₂, Submodule.add_mem _ hd₁ hd₂, u₁ + u₂, TwoSidedIdeal.add_mem _ hu₁ hu₂, ?_⟩
    rw [star_add]; abel
  · rintro r a _ ⟨d, hd, u, hu, rfl⟩
    refine ⟨r • d, Submodule.smul_mem _ r hd, r • u,
      CohnPathAlgebra.smul_mem_twoSidedIdeal K E (ckIdeal K E) r hu, ?_⟩
    rw [CohnPathAlgebra.star_smul_ring, smul_add, smul_add]

/-- Surjectivity of `cohnToLeavitt` on skew-symmetric subspaces: over any field `K` and directed
graph `E`, $\mathbf{K}_{L_K(E)}$ is the image of $\mathbf{K}_{C_K(E)}$ under `cohnToLeavitt`. -/
theorem skewSubmodule_leavitt_eq_map_cohn :
    skewSubmodule K (A := LeavittPathAlgebra K E) =
      (skewSubmodule K (A := CohnPathAlgebra K E)).map (cohnToLeavittLinear K (E := E)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := cohnToLeavitt_surjective K E z
    have hsz : star (cohnToLeavitt K E x) = -cohnToLeavitt K E x :=
      (mem_skewSubmodule_iff K).mp hz
    have hsum_zero : cohnToLeavitt K E (x + star x) = 0 := by
      rw [map_add, map_star, hsz, add_neg_cancel]
    have hx_mem : x + star x ∈ ckIdeal K E :=
      (cohnToLeavitt_eq_zero_iff K E).mp hsum_zero
    by_cases h2 : (2 : K) = 0
    · have hxsymm : x + star x ∈ ckIdealSubmodule K (E := E) ⊓
          symmSubmodule K (A := CohnPathAlgebra K E) := by
        rw [Submodule.mem_inf, mem_ckIdealSubmodule_iff]
        refine ⟨hx_mem, ?_⟩
        rw [mem_symmSubmodule_iff, star_add, star_star, add_comm]
      obtain ⟨d, hd, u, hu, hdu⟩ := exists_diag_add_self_star_of_mem_inter_symm K hxsymm
      let x' := x - u
      have hx'_skew : x' ∈ skewSubmodule K (A := CohnPathAlgebra K E) := by
        have hdiff : x' + star x' = d := by
          dsimp only [x']
          rw [star_sub, show x - u + (star x - star u) = (x + star x) - (u + star u) by abel,
            hdu, add_sub_cancel_right]
        have hrepr0 : (cohnBasis K).repr (x' + star x') = 0 := by
          ext idx
          rw [Finsupp.coe_zero, Pi.zero_apply]
          by_cases hdiag : idx.2.1 = idx.2.2
          · rcases idx with ⟨w, γ, μ⟩
            dsimp only at hdiag
            subst hdiag
            rw [map_add, Finsupp.add_apply, cohnBasis_repr_star]
            have hsw : GhostMonomialIndex.swap (⟨w, γ, γ⟩ : GhostMonomialIndex E) = ⟨w, γ, γ⟩ := rfl
            rw [hsw, ← two_mul, h2, zero_mul]
          · rw [hdiff]
            exact repr_eq_zero_of_mem_span_ckSymmDiagSet K hd idx hdiag
        have hzero : x' + star x' = 0 :=
          (cohnBasis K).repr.injective (by rw [hrepr0, map_zero])
        rw [mem_skewSubmodule_iff]
        exact eq_neg_of_add_eq_zero_right hzero
      refine ⟨x', hx'_skew, ?_⟩
      rw [cohnToLeavittLinear_apply, map_sub, (cohnToLeavitt_eq_zero_iff K E).mpr hu, sub_zero]
    · let x' := (2 : K)⁻¹ • (x - star x)
      have hx'_skew : x' ∈ skewSubmodule K (A := CohnPathAlgebra K E) := by
        rw [mem_skewSubmodule_iff]
        dsimp only [x']
        rw [CohnPathAlgebra.star_smul_ring, star_sub, star_star, ← smul_neg, neg_sub]
      have hdiff_mem : x - x' ∈ ckIdeal K E := by
        have hdiff_eq : x - x' = (2 : K)⁻¹ • (x + star x) := by
          dsimp only [x']
          have htwo : x = (2 : K)⁻¹ • ((2 : K) • x) := by
            rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
          conv_lhs => arg 1; rw [htwo]
          rw [← smul_sub, two_smul, show x + x - (x - star x) = x + star x by abel]
        rw [hdiff_eq]
        exact CohnPathAlgebra.smul_mem_twoSidedIdeal K E (ckIdeal K E) _ hx_mem
      refine ⟨x', hx'_skew, ?_⟩
      rw [cohnToLeavittLinear_apply]
      have hsub0 : cohnToLeavitt K E (x - x') = 0 :=
        (cohnToLeavitt_eq_zero_iff K E).mpr hdiff_mem
      rw [map_sub, sub_eq_zero] at hsub0
      exact hsub0.symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [cohnToLeavittLinear_apply, mem_skewSubmodule_iff, ← map_star,
      (mem_skewSubmodule_iff K).mp hx, map_neg]

/-- When `(2 : K) ≠ 0`, the skew-symmetric elements $\mathbf{K}_{L_K(E)}$ are spanned over $K$
by $\{\gamma\mu^* - \mu\gamma^* \mid \gamma \neq \mu, r(\gamma) = r(\mu)\}$. -/
theorem skewSubmodule_leavitt_eq_span_ne_two (h2 : (2 : K) ≠ 0) :
    skewSubmodule K (A := LeavittPathAlgebra K E) =
      Submodule.span K (leavittSkewDiffSet K (E := E)) := by
  rw [skewSubmodule_leavitt_eq_map_cohn, skewSubmodule_cohn_eq_span_ne_two K h2, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨w, γ, μ, hgm, rfl⟩, rfl⟩
    refine ⟨w, γ, μ, hgm, ?_⟩
    rw [cohnToLeavittLinear_apply, map_sub, map_mul, map_mul, cohnToLeavitt_cohnPath,
      cohnToLeavitt_cohnGhostPath, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]
  · rintro ⟨w, γ, μ, hgm, rfl⟩
    refine ⟨cohnPath K γ.2 * cohnGhostPath K μ.2 - cohnPath K μ.2 * cohnGhostPath K γ.2,
      ⟨w, γ, μ, hgm, rfl⟩, ?_⟩
    rw [cohnToLeavittLinear_apply, map_sub, map_mul, map_mul, cohnToLeavitt_cohnPath,
      cohnToLeavitt_cohnGhostPath, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]

/-- When `ringChar K ≠ 2`, the skew-symmetric elements $\mathbf{K}_{L_K(E)}$ are spanned over $K$
by $\{\gamma\mu^* - \mu\gamma^* \mid \gamma \neq \mu, r(\gamma) = r(\mu)\}$. -/
theorem skewSubmodule_leavitt_eq_span_of_ringChar_ne_two (hchar : ringChar K ≠ 2) :
    skewSubmodule K (A := LeavittPathAlgebra K E) =
      Submodule.span K (leavittSkewDiffSet K (E := E)) :=
  skewSubmodule_leavitt_eq_span_ne_two K fun h2 ↦
    hchar (ringChar.eq_iff.mpr (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2))

/-- When `(2 : K) = 0`, the skew-symmetric elements $\mathbf{K}_{L_K(E)}$ are spanned over $K$
by $\{pp^*, \gamma\mu^* + \mu\gamma^* \mid \gamma \neq \mu, r(\gamma) = r(\mu)\}$. -/
theorem skewSubmodule_leavitt_eq_span_two (h2 : (2 : K) = 0) :
    skewSubmodule K (A := LeavittPathAlgebra K E) =
      Submodule.span K (leavittSkewCharTwoSet K (E := E)) := by
  rw [skewSubmodule_leavitt_eq_map_cohn, skewSubmodule_cohn_eq_span_two K h2, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, (⟨w, p, rfl⟩ | ⟨w, γ, μ, hgm, rfl⟩), rfl⟩
    · refine Or.inl ⟨w, p, ?_⟩
      rw [cohnToLeavittLinear_apply, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]
    · refine Or.inr ⟨w, γ, μ, hgm, ?_⟩
      rw [cohnToLeavittLinear_apply, map_add, map_mul, map_mul, cohnToLeavitt_cohnPath,
        cohnToLeavitt_cohnGhostPath, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]
  · rintro (⟨w, p, rfl⟩ | ⟨w, γ, μ, hgm, rfl⟩)
    · refine ⟨cohnPath K p.2 * cohnGhostPath K p.2, Or.inl ⟨w, p, rfl⟩, ?_⟩
      rw [cohnToLeavittLinear_apply, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]
    · refine ⟨cohnPath K γ.2 * cohnGhostPath K μ.2 + cohnPath K μ.2 * cohnGhostPath K γ.2,
        Or.inr ⟨w, γ, μ, hgm, rfl⟩, ?_⟩
      rw [cohnToLeavittLinear_apply, map_add, map_mul, map_mul, cohnToLeavitt_cohnPath,
        cohnToLeavitt_cohnGhostPath, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath]

/-- When `ringChar K = 2`, the skew-symmetric elements $\mathbf{K}_{L_K(E)}$ are spanned over $K$
by $\{pp^*, \gamma\mu^* + \mu\gamma^* \mid \gamma \neq \mu, r(\gamma) = r(\mu)\}$. -/
theorem skewSubmodule_leavitt_eq_span_of_ringChar_eq_two (hchar : ringChar K = 2) :
    skewSubmodule K (A := LeavittPathAlgebra K E) =
      Submodule.span K (leavittSkewCharTwoSet K (E := E)) :=
  skewSubmodule_leavitt_eq_span_two K (@CharTwo.two_eq_zero K _ (ringChar.of_eq hchar))

end Proposition24

end Papers.arxiv_2503_19291
