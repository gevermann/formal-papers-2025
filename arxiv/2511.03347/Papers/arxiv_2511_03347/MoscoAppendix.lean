module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.VaryingMosco

import PaperLib.Analysis.Variational.VaryingFormSemigroup

/-!
# Appendix B: Kuwae–Shioya Mosco Convergence and Kolesnikov Criterion

This module formalizes Appendix B of Ayala, Dirr, Pavliotis, and
Zimmer (`arXiv:2511.03347v1`) on Kuwae–Shioya convergence of varying Hilbert spaces, Mosco
convergence of quadratic forms, the Mosco–Kuwae–Shioya semigroup/resolvent equivalence, the
repaired Kolesnikov criterion, and explicit $\ell^2(\mathbb{N})$ counterexamples under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03347.appendix_hilbertConvergence_iff`,
  `Papers.arxiv_2511_03347.appendix_tendstoStrong_iff`,
  `Papers.arxiv_2511_03347.appendix_tendstoWeak_iff`,
  `Papers.arxiv_2511_03347.appendix_tendstoStrong_implies_tendstoWeak`,
  `Papers.arxiv_2511_03347.appendix_tendstoStrong_embed`: Kuwae–Shioya varying Hilbert-space
  convergence, strong and weak vector convergence, and core embedding remarks.
* `Papers.arxiv_2511_03347.appendix_tendstoMoscoForm_iff`,
  `Papers.arxiv_2511_03347.appendix_tendstoMoscoForm_iff_semigroup`,
  `Papers.arxiv_2511_03347.appendix_tendstoMoscoForm_iff_resolvent`: Mosco convergence of closed
  quadratic forms and equivalence with strong semigroup and resolvent convergence.
* `Papers.arxiv_2511_03347.appendix_kolesnikovConvergence_iff`,
  `Papers.arxiv_2511_03347.appendix_kolesnikovThm`,
  `Papers.arxiv_2511_03347.appendix_tendstoStrong_H1_implies_H`: Kolesnikov convergence, the
  repaired Kolesnikov theorem with subsequential $\mathcal{H}^1$-weak precompactness, and
  $\mathcal{H}^1$-strong implies $\mathcal{H}$-strong convergence.
* `Papers.arxiv_2511_03347.appendix_not_fullSeq_kolesnikovThm`,
  `Papers.arxiv_2511_03347.appendix_remark_H_eq_H1_counterexample`,
  `Papers.arxiv_2511_03347.appendix_exists_H1_tendstoWeak_not_H_tendstoWeak`: Case-1 disproofs
  and explicit $\ell^2(\mathbb{N})$ counterexamples for the un-subsequenced Kolesnikov theorem,
  the $\mathcal{H} = \mathcal{H}^1$ remark, and $\mathcal{H}^1$-weak versus $\mathcal{H}$-weak
  convergence.

## Source correspondence

Corresponds to `main.tex` lines `1069-1161` (Appendix B).

## Formalization Notes

Two Case-1 statements in Appendix B of `arXiv:2511.03347v1` are refuted as literally stated and
repaired via explicit $\ell^2(\mathbb{N})$ counterexamples:
* `main.tex:1155-1157`: assuming $\mathcal{H}^1$-weak convergence only
  for full sequences (rather than along arbitrary strictly increasing subsequences) is
  insufficient for Mosco convergence (`appendix_not_fullSeq_kolesnikovThm`). Passing to strictly
  increasing subsequences yields the repaired theorem (`appendix_kolesnikovThm`).
* `main.tex:1159-1161` (Remark on $\mathcal{H} = \mathcal{H}^1$): equality of domains
  $D(\xi_n) = D(\xi) = H$ with uniformly equivalent norms does not make $\mathcal{H}$-weak
  imply $\mathcal{H}^1$-weak convergence and does not ensure Mosco convergence
  (`appendix_remark_H_eq_H1_counterexample`).
-/

public section

namespace Papers.arxiv_2511_03347

open Filter Set Topology Variational
open scoped InnerProductSpace

universe u v

/-! ### Section B.1–B.2: Kuwae–Shioya Hilbert-Space, Strong, Weak, and Mosco Convergence -/

section KuwaeShioya

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

/-- Bridge for Definition `HilConv` (`main.tex:1076-1081`): existence of Kuwae–Shioya Hilbert-space
convergence `Variational.HilbertConvergence H Hseq` unfolded into a dense linear core, linear
embeddings preserving norms asymptotically, and asymptotic inner-product preservation. -/
theorem appendix_hilbertConvergence_iff :
    Nonempty (Variational.HilbertConvergence H Hseq) ↔
      ∃ (core : Submodule ℝ H) (embed : ∀ n : ℕ, core →ₗ[ℝ] Hseq n),
        Dense (core : Set H) ∧
        (∀ f : core, Tendsto (fun n ↦ ‖embed n f‖) atTop (𝓝 ‖(f : H)‖)) ∧
        (∀ u v : core,
          Tendsto (fun n ↦ ⟪embed n u, embed n v⟫_ℝ) atTop (𝓝 ⟪(u : H), (v : H)⟫_ℝ)) := by
  refine ⟨fun ⟨C⟩ ↦ ⟨C.core, C.embed, C.dense_core, C.tendsto_norm_embed,
    C.tendsto_inner_embed⟩, ?_⟩
  rintro ⟨core, embed, hdense, hnorm, -⟩
  exact ⟨⟨core, hdense, embed, hnorm⟩⟩

/-- Bridge for Definition `strongcon` (`main.tex:1085-1094`): Kuwae–Shioya strong convergence
`C.TendstoStrong u u₀` characterized via approximating core sequences. -/
theorem appendix_tendstoStrong_iff (C : Variational.HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoStrong u u₀ ↔
      ∃ v : ℕ → C.core,
        Tendsto (fun M ↦ (v M : H)) atTop (𝓝 u₀) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ n in atTop,
          ‖C.embed n (v M) - u n‖ < ε :=
  C.tendstoStrong_iff_eventually u u₀

/-- Bridge for Definition `weakcon` (`main.tex:1095-1101`): Kuwae–Shioya weak convergence
`C.TendstoWeak u u₀` against all strongly convergent test sequences. -/
theorem appendix_tendstoWeak_iff (C : Variational.HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoWeak u u₀ ↔
      ∀ (w : ∀ n, Hseq n) (w₀ : H), C.TendstoStrong w w₀ →
        Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ) :=
  C.tendstoWeak_def u u₀

/-- Bridge for the first claim of Remark `StrongConvPhin` (`main.tex:1102-1104`): strong
convergence along `C` implies weak convergence along `C`. -/
theorem appendix_tendstoStrong_implies_tendstoWeak
    {C : Variational.HilbertConvergence H Hseq} {u : ∀ n, Hseq n} {u₀ : H}
    (hu : C.TendstoStrong u u₀) :
    C.TendstoWeak u u₀ :=
  hu.tendstoWeak

/-- Bridge for the second claim of Remark `StrongConvPhin` (`main.tex:1102-1104`): every
embedded core vector `n ↦ C.embed n f` converges strongly to `(f : H)`. -/
theorem appendix_tendstoStrong_embed
    (C : Variational.HilbertConvergence H Hseq) (f : C.core) :
    C.TendstoStrong (fun n ↦ C.embed n f) (f : H) :=
  C.tendstoStrong_embed f

/-- Bridge for Definition `MoscoDef` (`main.tex:1109-1121`): Mosco I (`liminf` lower bound on
weakly convergent sequences) and Mosco II (existence of a strongly convergent recovery sequence). -/
theorem appendix_tendstoMoscoForm_iff
    (C : Variational.HilbertConvergence H Hseq)
    (Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n))
    (Q : Variational.ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      (∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
        Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
      ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
        C.TendstoStrong u u₀ ∧
          Tendsto (fun n ↦ (Qseq n).eval (u n)) atTop (𝓝 (Q.eval u₀)) :=
  Variational.HilbertConvergence.tendstoMoscoForm_iff

/-- Bridge for Theorem `MKS` (`main.tex:1125-1131`, semigroup form): under separability of `H` and
density of the form domains, Mosco convergence of closed quadratic forms is equivalent to strong
convergence of the associated symmetric contraction semigroups for every `t > 0`. -/
theorem appendix_tendstoMoscoForm_iff_semigroup
    [TopologicalSpace.SeparableSpace H]
    (C : Variational.HilbertConvergence H Hseq)
    (Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n))
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    (Q : Variational.ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    C.TendstoMoscoForm Qseq Q ↔
      ∀ (t : ℝ), 0 < t →
        C.TendstoOpStrong
          (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
          ((Q.semigroup hdense).op t) :=
  Variational.tendstoMoscoForm_iff_tendstoSemigroupStrong C Qseq hdense_seq Q hdense

/-- Bridge for Theorem `MKS` (`main.tex:1123-1131`, resolvent form): under separability of `H`,
Mosco convergence of closed quadratic forms is equivalent to strong convergence of the associated
resolvents for every `α > 0`. -/
theorem appendix_tendstoMoscoForm_iff_resolvent
    [TopologicalSpace.SeparableSpace H]
    (C : Variational.HilbertConvergence H Hseq)
    (Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n))
    (Q : Variational.ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      ∀ (α : ℝ) (hα : 0 < α),
        C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα) :=
  Variational.tendstoMoscoForm_iff_tendstoResolventStrong C Qseq Q

end KuwaeShioya

/-! ### Section B.3: Kolesnikov Convergence and Repaired Theorem -/

section Kolesnikov

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

/-- Bridge for Definition `KolesnikovConv` (`main.tex:1138-1148`): existence of Kolesnikov
convergence data `Variational.KolesnikovConvergence C Qseq Q` unfolded into a dense form core
in `C.core` mapped into `(Qseq n).domain` with converging form values. -/
theorem appendix_kolesnikovConvergence_iff
    (C : Variational.HilbertConvergence H Hseq)
    (Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n))
    (Q : Variational.ClosedQuadraticForm H) :
    Nonempty (Variational.KolesnikovConvergence C Qseq Q) ↔
      ∃ (formCore : Submodule ℝ Q.FormSpace),
        Dense (formCore : Set Q.FormSpace) ∧
        (∀ v : formCore, ((v : Q.FormSpace) : H) ∈ C.core) ∧
        (∀ (n : ℕ) (v : Q.FormSpace), v ∈ formCore →
          ∀ hv : (v : H) ∈ C.core, C.embed n ⟨(v : H), hv⟩ ∈ (Qseq n).domain) ∧
        (∀ (v : Q.FormSpace), v ∈ formCore →
          ∀ hv : (v : H) ∈ C.core,
            Tendsto (fun n ↦ (Qseq n).eval (C.embed n ⟨(v : H), hv⟩))
              atTop (𝓝 (Q.eval (v : H)))) := by
  refine ⟨fun ⟨K⟩ ↦ ⟨K.formCore, K.dense_formCore, K.core_mem,
    fun n v hv _ ↦ K.embed_mem_domain n ⟨v, hv⟩,
    fun v hv _ ↦ K.tendsto_eval ⟨v, hv⟩⟩, ?_⟩
  rintro ⟨formCore, hdense, hcore, hdom, htend⟩
  exact ⟨⟨formCore, hdense, hcore, fun n v ↦ hdom n v.1 v.2 (hcore v),
    fun v ↦ htend v.1 v.2 (hcore v)⟩⟩

/-- **Repaired Theorem `KolesnikovThm`** (`main.tex:1155-1157`): Kolesnikov convergence together
with `H¹`-weak convergence along **every strictly increasing subsequence** of `H`-weakly
convergent sequences with uniformly bounded form energies implies Mosco convergence. -/
theorem appendix_kolesnikovThm
    {C : Variational.HilbertConvergence H Hseq}
    {Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n)}
    {Q : Variational.ClosedQuadraticForm H}
    (K : Variational.KolesnikovConvergence C Qseq Q)
    (hweak : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (f : ∀ k, Hseq (φ k)) (f₀ : H),
      (C.subseq hφ).TendstoWeak f f₀ →
      ∀ (B : ℝ) (hf : ∀ k, (Qseq (φ k)).eval (f k) ≤ (B : EReal)),
        ∃ hf₀ : f₀ ∈ Q.domain,
          (K.formSpaceHilbertConvergence.subseq hφ).TendstoWeak
            (fun k ↦ ⟨⟨f k, ((Qseq (φ k)).eval_ne_top_iff (f k)).mp
              ((hf k).trans_lt (EReal.coe_lt_top B)).ne⟩⟩)
            ⟨⟨f₀, hf₀⟩⟩) :
    C.TendstoMoscoForm Qseq Q :=
  Variational.mosco_of_kolesnikov K hweak

/-- Positive part of Remark (`main.tex:1151-1153`): strong convergence in the form spaces
`H¹` implies strong convergence in the ambient Hilbert spaces `H`. -/
theorem appendix_tendstoStrong_H1_implies_H
    {C : Variational.HilbertConvergence H Hseq}
    {Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n)}
    {Q : Variational.ClosedQuadraticForm H}
    (K : Variational.KolesnikovConvergence C Qseq Q)
    {u : ∀ n, (Qseq n).FormSpace} {u₀ : Q.FormSpace}
    (hu : K.formSpaceHilbertConvergence.TendstoStrong u u₀) :
    C.TendstoStrong (fun n ↦ (u n : Hseq n)) (u₀ : H) :=
  K.TendstoStrong_formSpace_implies_H hu

end Kolesnikov

/-! ### Case-1 Disproofs and Explicit `ℓ²(ℕ)` Counterexamples -/

section Counterexamples

/-- **Case-1 disproof of full-sequence `KolesnikovThm`** (`main.tex:1155-1157`): checking the
`H¹`-weak precompactness condition only for full sequences (`n : ℕ`) rather than along arbitrary
strictly increasing subsequences does not imply Mosco convergence. -/
theorem appendix_not_fullSeq_kolesnikovThm :
    ¬ (∀ {H : Type} {Hseq : ℕ → Type}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
      [∀ n, CompleteSpace (Hseq n)]
      {C : Variational.HilbertConvergence H Hseq}
      {Qseq : ∀ n, Variational.ClosedQuadraticForm (Hseq n)}
      {Q : Variational.ClosedQuadraticForm H}
      (K : Variational.KolesnikovConvergence C Qseq Q),
      (∀ (f : ∀ n, Hseq n) (f₀ : H), C.TendstoWeak f f₀ →
        ∀ (B : ℝ) (hf : ∀ n, (Qseq n).eval (f n) ≤ (B : EReal)),
          ∃ hf₀ : f₀ ∈ Q.domain,
            K.formSpaceHilbertConvergence.TendstoWeak
              (fun n ↦ ⟨⟨f n, ((Qseq n).eval_ne_top_iff (f n)).mp
                ((hf n).trans_lt (EReal.coe_lt_top B)).ne⟩⟩)
              ⟨⟨f₀, hf₀⟩⟩) →
      C.TendstoMoscoForm Qseq Q) := by
  intro h
  obtain ⟨C, Qseq, Q, K, hweak, hnot⟩ := Variational.exists_fullSeq_kolesnikov_not_mosco
  exact hnot (h K hweak)

/-- **Case-1 disproof of the `H = H¹` Remark** (`main.tex:1159-1161`): even when
`D(ξ_n) = D(ξ) = ℓ²(ℕ)` with uniformly equivalent norms `‖u‖² ≤ ‖u‖_{H¹_n}² ≤ 5 ‖u‖²`,
`H`-weak convergence of bounded-energy sequences fails to imply `H¹`-weak convergence, and Mosco
convergence fails. -/
theorem appendix_remark_H_eq_H1_counterexample :
    ∃ (C : Variational.HilbertConvergence (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 2))
      (Qseq : ∀ _ : ℕ, Variational.ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (Q : Variational.ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (K : Variational.KolesnikovConvergence C Qseq Q),
      (∀ n, (Qseq n).domain = ⊤) ∧ Q.domain = ⊤ ∧
      (∀ (n : ℕ) (u : (Qseq n).FormSpace),
        ‖(u : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
        ‖u‖ ^ 2 ≤ 5 * ‖(u : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) ∧
      (∃ (f : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℝ) 2) (f₀ : lp (fun _ : ℕ ↦ ℝ) 2)
        (hf : ∀ n, f n ∈ (Qseq n).domain) (hf₀ : f₀ ∈ Q.domain),
        C.TendstoWeak f f₀ ∧
        (∀ n, (Qseq n).eval (f n) ≤ (0 : EReal)) ∧
        ¬ K.formSpaceHilbertConvergence.TendstoWeak
          (fun n ↦ ⟨⟨f n, hf n⟩⟩) ⟨⟨f₀, hf₀⟩⟩) ∧
      ¬ C.TendstoMoscoForm Qseq Q :=
  Variational.exists_kolesnikov_H_eq_H1_remark_counterexample

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def eVec (m : ℕ) : L2Seq := lp.single 2 m (1 : ℝ)

private theorem eVec_apply_self (m : ℕ) : eVec m m = 1 := by
  simp [eVec]

private theorem eVec_apply_ne {m j : ℕ} (h : m ≠ j) : eVec m j = 0 := by
  rw [eVec, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) h.symm]

private theorem inner_eVec_left (m : ℕ) (u : L2Seq) : ⟪eVec m, u⟫_ℝ = u m := by
  simp [eVec, lp.inner_single_left]

private theorem inner_eVec_right (u : L2Seq) (m : ℕ) : ⟪u, eVec m⟫_ℝ = u m := by
  simp [eVec, lp.inner_single_right]

private theorem norm_eVec (m : ℕ) : ‖eVec m‖ = 1 := by
  have hsq : ‖eVec m‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eVec_right, eVec_apply_self]
  nlinarith [norm_nonneg (eVec m)]

private theorem abs_apply_le_norm (u : L2Seq) (m : ℕ) : |u m| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 2) two_ne_zero u m

private theorem coord_sq_le_norm_sq (u : L2Seq) (m : ℕ) : u m ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [← sq_abs (u m)]
  exact sq_le_sq' (by linarith [norm_nonneg u, abs_nonneg (u m)]) (abs_apply_le_norm u m)

private theorem l2_coord_tendsto_zero (u : L2Seq) :
    Tendsto (fun n : ℕ ↦ u (n + 1)) atTop (𝓝 0) := by
  have hs : Summable fun m : ℕ ↦ u m ^ 2 :=
    (lp.summable_inner (𝕜 := ℝ) u u).congr fun m ↦ by simp [sq]
  have hsq : Tendsto (fun n : ℕ ↦ u (n + 1) ^ 2) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero.comp
      (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsq.eventually (Metric.ball_mem_nhds 0 (pow_pos hε 2))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hn

private noncomputable def rankOneBilin (φ : L2Seq →ₗ[ℝ] ℝ) :
    (⊤ : Submodule ℝ L2Seq) →ₗ[ℝ] (⊤ : Submodule ℝ L2Seq) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ φ (u : L2Seq) * φ (v : L2Seq)
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, map_add, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      map_add, add_mul]
  map_smul' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply]; ring

private theorem rankOneBilin_complete (φ : L2Seq →ₗ[ℝ] ℝ) (C : ℝ)
    (hle : ∀ w : L2Seq, φ w ^ 2 ≤ C * ‖w‖ ^ 2) (u : ℕ → (⊤ : Submodule ℝ L2Seq))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖((u m : (⊤ : Submodule ℝ L2Seq)) : L2Seq) - (u n : L2Seq)‖ ^ 2 +
        rankOneBilin φ (u m - u n) (u m - u n) < ε) :
    ∃ u₀ : (⊤ : Submodule ℝ L2Seq),
      Tendsto (fun n ↦ (u n : L2Seq)) atTop (𝓝 (u₀ : L2Seq)) ∧
      Tendsto (fun n ↦ rankOneBilin φ (u n - u₀) (u n - u₀)) atTop (𝓝 0) := by
  have hnn : ∀ w : (⊤ : Submodule ℝ L2Seq), 0 ≤ rankOneBilin φ w w := fun _ ↦ mul_self_nonneg _
  have hL2 : CauchySeq (fun n ↦ (u n : L2Seq)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hlt := lt_of_le_of_lt (le_add_of_nonneg_right (hnn (u p - u q))) (hN p hp q hq)
    rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hlt
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hL2
  have hzero : Tendsto (fun n ↦ C * ‖((u n - ⟨u₀, trivial⟩ : (⊤ : Submodule ℝ L2Seq)) :
      L2Seq)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Submodule.coe_sub, zero_pow (two_ne_zero (α := ℕ)), mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu₀).pow 2).const_mul C
  refine ⟨⟨u₀, trivial⟩, hu₀, squeeze_zero (fun _ ↦ hnn _) (fun n ↦ ?_) hzero⟩
  change φ _ * φ _ ≤ _; rw [← sq]; exact hle _

private noncomputable def rankOneForm (φ : L2Seq →ₗ[ℝ] ℝ) (C : ℝ)
    (hle : ∀ w : L2Seq, φ w ^ 2 ≤ C * ‖w‖ ^ 2) : ClosedQuadraticForm L2Seq where
  domain := ⊤; bilinear := rankOneBilin φ
  symm _ _ := by dsimp [rankOneBilin]; exact mul_comm _ _
  nonneg _ := by dsimp [rankOneBilin]; exact mul_self_nonneg _
  complete := rankOneBilin_complete φ C hle

private noncomputable def cexCoord0 : L2Seq →ₗ[ℝ] ℝ where
  toFun w := w 0
  map_add' _ _ := by simp only [lp.coeFn_add, Pi.add_apply]
  map_smul' _ _ := by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private noncomputable def cexCoordPair (n : ℕ) : L2Seq →ₗ[ℝ] ℝ where
  toFun w := w 0 + w (n + 1)
  map_add' _ _ := by simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def cexQ : ClosedQuadraticForm L2Seq :=
  rankOneForm cexCoord0 1 fun w ↦ by
    change w 0 ^ 2 ≤ 1 * ‖w‖ ^ 2
    simpa only [one_mul] using coord_sq_le_norm_sq w 0

private noncomputable def cexQseq (n : ℕ) : ClosedQuadraticForm L2Seq :=
  rankOneForm (cexCoordPair n) 4 fun w ↦ by
    change (w 0 + w (n + 1)) ^ 2 ≤ 4 * ‖w‖ ^ 2
    nlinarith [coord_sq_le_norm_sq w 0, coord_sq_le_norm_sq w (n + 1),
      sq_nonneg (w 0 - w (n + 1))]

/-- Negative part of Remark (`main.tex:1151-1153`): weak convergence in `H¹` does **not** imply
weak convergence in `H` to the same limit. On `ℓ²(ℕ)` with `Q(u) = u(0)^2`,
`Q_n(u) = (u(0) + u(n+1))^2`, and `Φ_n = id`, the sequence `f_n = e_0 - e_{n+1}` converges
weakly in `H¹` to `f₀ = (1/2) • e_0` while failing to converge weakly in `H` to `f₀`. -/
theorem appendix_exists_H1_tendstoWeak_not_H_tendstoWeak :
    ∃ (C : Variational.HilbertConvergence (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 2))
      (Qseq : ∀ _ : ℕ, Variational.ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (Q : Variational.ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (K : Variational.KolesnikovConvergence C Qseq Q)
      (f : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℝ) 2) (f₀ : lp (fun _ : ℕ ↦ ℝ) 2)
      (hf : ∀ n, f n ∈ (Qseq n).domain) (hf₀ : f₀ ∈ Q.domain),
      K.formSpaceHilbertConvergence.TendstoWeak (fun n ↦ ⟨⟨f n, hf n⟩⟩) ⟨⟨f₀, hf₀⟩⟩ ∧
      ¬ C.TendstoWeak f f₀ := by
  let C : HilbertConvergence L2Seq (fun _ ↦ L2Seq) :=
    HilbertConvergence.ofLinearIsometry (fun _ ↦ LinearIsometry.id)
  let K : KolesnikovConvergence C cexQseq cexQ :=
    { formCore := ⊤
      dense_formCore := dense_univ
      core_mem := fun _ ↦ trivial
      embed_mem_domain := fun _ _ ↦ trivial
      tendsto_eval := fun v ↦ by
        let w : L2Seq := ((v : cexQ.FormSpace) : L2Seq)
        have h1 : ∀ n, (cexQseq n).eval (C.embed n ⟨w, trivial⟩) =
            (((w 0 + w (n + 1)) ^ 2 : ℝ) : EReal) := fun n ↦ by
          rw [(cexQseq n).eval_of_mem trivial]; congr 1
          change (w 0 + w (n + 1)) * (w 0 + w (n + 1)) = _; rw [sq]
        have h2 : cexQ.eval w = ((w 0 ^ 2 : ℝ) : EReal) := by
          rw [cexQ.eval_of_mem trivial]; congr 1; change w 0 * w 0 = _; rw [sq]
        change Tendsto (fun n ↦ (cexQseq n).eval (C.embed n ⟨w, trivial⟩)) atTop (𝓝 (cexQ.eval w))
        simp_rw [h1, h2]
        exact EReal.tendsto_coe.mpr <| by
          simpa only [add_zero] using
            (tendsto_const_nhds.add (l2_coord_tendsto_zero w)).pow 2 }
  let f : ℕ → L2Seq := fun n ↦ eVec 0 - eVec (n + 1)
  let f₀ : L2Seq := (1 / 2 : ℝ) • eVec 0
  have hf_coord0 : ∀ n, f n 0 = 1 := fun n ↦ by
    change (eVec 0 - eVec (n + 1)) 0 = 1
    rw [lp.coeFn_sub, Pi.sub_apply, eVec_apply_self, eVec_apply_ne (Nat.succ_ne_zero n), sub_zero]
  have hf_coord1 : ∀ n, f n (n + 1) = -1 := fun n ↦ by
    change (eVec 0 - eVec (n + 1)) (n + 1) = -1
    rw [lp.coeFn_sub, Pi.sub_apply, eVec_apply_ne (Nat.succ_ne_zero n).symm, eVec_apply_self,
      zero_sub]
  have hf₀_coord0 : f₀ 0 = 1 / 2 := by
    change ((1 / 2 : ℝ) • eVec 0) 0 = 1 / 2
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eVec_apply_self, mul_one]
  refine ⟨C, cexQseq, cexQ, K, f, f₀, fun _ ↦ trivial, trivial, ?_, fun hH ↦ ?_⟩
  · rw [HilbertConvergence.tendstoWeak_iff_bounded_and_embed]
    refine ⟨⟨2, fun n ↦ ?_⟩, fun v ↦ ?_⟩
    · refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]
      have hbil : (cexQseq n).bilinear ⟨f n, trivial⟩ ⟨f n, trivial⟩ = 0 := by
        change (f n 0 + f n (n + 1)) * (f n 0 + f n (n + 1)) = 0
        rw [hf_coord0 n, hf_coord1 n]; ring
      have hfn : ‖f n‖ ≤ 2 :=
        (norm_sub_le (eVec 0) (eVec (n + 1))).trans_eq
          (by rw [norm_eVec, norm_eVec]; norm_num)
      change ‖f n‖ ^ 2 + (cexQseq n).bilinear ⟨f n, trivial⟩ ⟨f n, trivial⟩ ≤ 2 ^ 2
      rw [hbil, add_zero]
      exact sq_le_sq' (by linarith [norm_nonneg (f n)]) hfn
    · let w : L2Seq := ((v : cexQ.FormSpace) : L2Seq)
      have hlhs : ∀ n, ⟪(⟨⟨f n, trivial⟩⟩ : (cexQseq n).FormSpace),
          K.formSpaceHilbertConvergence.embed n v⟫_ℝ = w 0 - w (n + 1) := fun n ↦ by
        rw [ClosedQuadraticForm.FormSpace.inner_def]
        change ⟪f n, w⟫_ℝ + (f n 0 + f n (n + 1)) * (w 0 + w (n + 1)) = w 0 - w (n + 1)
        have hH : ⟪f n, w⟫_ℝ = w 0 - w (n + 1) := by
          simp only [f, inner_sub_left, inner_eVec_left]
        rw [hH, hf_coord0 n, hf_coord1 n]; ring
      have hrhs : ⟪(⟨⟨f₀, trivial⟩⟩ : cexQ.FormSpace), (v : cexQ.FormSpace)⟫_ℝ = w 0 := by
        rw [ClosedQuadraticForm.FormSpace.inner_def]
        change ⟪f₀, w⟫_ℝ + f₀ 0 * w 0 = w 0
        have hH : ⟪f₀, w⟫_ℝ = (1 / 2 : ℝ) * w 0 := by
          simp only [f₀, inner_smul_left, inner_eVec_left, starRingEnd_apply, star_trivial]
        rw [hH, hf₀_coord0]; ring
      simp_rw [hlhs, hrhs]
      simpa only [sub_zero] using tendsto_const_nhds.sub (l2_coord_tendsto_zero w)
  · have htest := hH.tendsto_inner_embed ⟨eVec 0, trivial⟩
    have hlhs : ∀ n, ⟪f n, C.embed n ⟨eVec 0, trivial⟩⟫_ℝ = 1 := fun n ↦ by
      change ⟪eVec 0 - eVec (n + 1), eVec 0⟫_ℝ = 1
      rw [inner_sub_left, inner_eVec_right, inner_eVec_right, eVec_apply_self,
        eVec_apply_ne (Nat.succ_ne_zero n), sub_zero]
    have hrhs : ⟪f₀, eVec 0⟫_ℝ = 1 / 2 := by
      rw [inner_eVec_right, hf₀_coord0]
    simp_rw [hlhs, hrhs] at htest
    have h12 : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds htest
    norm_num at h12

end Counterexamples

end Papers.arxiv_2511_03347
end
