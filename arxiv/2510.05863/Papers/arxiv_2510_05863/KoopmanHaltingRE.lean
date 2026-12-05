module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.BanachSpace.Defs
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Mathlib.Computability.RE
public import Papers.arxiv_2510_05863.KoopmanBasics

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Data.List.GetD

/-!
# Computable Observables, Pour-El–Richards Operators, and the Koopman Halting Problem

This module formalizes Section 3 (Definitions 1–2 and Theorem 1) of Caravelli–Delvenne
(`arXiv:2510.05863v1`), together with equivalence bridges to the canonical represented Banach-space
framework (`Computability.IsEffectiveGeneratingSeq`, `Computability.banachCauchyRep`):

1. **Effective algebra of observables in $C(X, \mathbb{C})$**:
   A countable family `obs : ℕ → C(X, ℂ)` dense in `C(X, ℂ)` with computable norms
   $k \mapsto \|g_k\|$ into `Computability.cauchyRepReal`, computable rational-linear combinations,
   and computable pointwise products on indices (`EffectiveObservableAlgebra`), inducing a
   canonical `Computability.IsEffectiveGeneratingSeq` structure on $C(X, \mathbb{C})$
   (`EffectiveObservableAlgebra.isEffectiveGeneratingSeq`).
2. **Pour-El–Richards computable operators (`IsFastCauchyFor`, `IsComputableOperator`)**:
   A continuous linear operator $\mathcal{P} : C(X, \mathbb{C}) \to_L C(X, \mathbb{C})$ is
   computable with respect to `(g_k)` if a Type-2 computable functional maps every fast Cauchy
   index sequence for $h \in C(X, \mathbb{C})$ ($\|g_{k_n} - h\| \le 2^{-n}$) to a fast Cauchy
   index sequence for $\mathcal{P} h$. We prove closure under iteration
   (`EffectiveObservableAlgebra.exists_computable_iter_approx`) and equivalence with Type-2
   computability `Computability.IsComputableMap` under `Computability.banachCauchyRep`
   (`EffectiveObservableAlgebra.isComputableOperator_iff_isComputableMap`).
3. **Koopman Halting Problem (`KoopmanHaltingProblem`)**:
   For $a, b \in \mathbb{N}$ and $\mu \in \mathbb{Q}$ with $1 < |\mu|$, the decision predicate
   asks whether $g_a \cdot (\mu I - \mathcal{K})^{-1} g_b \neq 0$ in $C(X, \mathbb{C})$.
4. **Recursive enumerability (`rePred_koopmanHaltingProblem`)**:
   Under `EffectiveObservableAlgebra X` and `IsComputableOperator E.obs (koopmanCLM F)`, the
   Koopman Halting Problem is recursively enumerable (`REPred`), proved via computable rational
   approximations of the Neumann partial sums
   $\mu^{-1} \sum_{n=0}^{N-1} \mu^{-n} \mathcal{K}^n g_b$, explicit geometric tail bounds
   (`norm_koopmanResolvent_sub_partialSum_le`), and computable norm certification of
   $\|g_a \cdot (\mu I - \mathcal{K})^{-1} g_b\| > 0$ in finite time.

## Main declarations

- `Papers.arxiv_2510_05863.IsFastCauchyFor`,
  `Papers.arxiv_2510_05863.IsComputableOperator`,
  `Papers.arxiv_2510_05863.EffectiveObservableAlgebra`: Pour-El–Richards computable structure on
  $C(X, \mathbb{C})$ with dense countable algebra $(g_k)_{k \in \mathbb{N}}$.
- `Papers.arxiv_2510_05863.EffectiveObservableAlgebra.exists_computable_iter_approx`,
  `Papers.arxiv_2510_05863.EffectiveObservableAlgebra.isEffectiveGeneratingSeq`,
  `Papers.arxiv_2510_05863.EffectiveObservableAlgebra.isComputableOperator_iff_isComputableMap`:
  uniform computable operator iteration and equivalence with canonical `PaperLib` Banach-space
  representations.
- `Papers.arxiv_2510_05863.KoopmanHaltingProblem`,
  `Papers.arxiv_2510_05863.koopmanHaltingProblem_iff`: the Koopman Halting Problem.
- `Papers.arxiv_2510_05863.rePred_koopmanHaltingProblem`: Theorem 1 (recursive enumerability of
  the Koopman Halting Problem).

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 3 (Definition 1
  `Computable operator`, Definition 2 `Koopman Halting Problem`, and Theorem 1).

## Formalization Notes

See `README.md#formalization-notes` for the Neumann series prefactor typo $\lambda$ vs.
$\lambda^{-1}$ inside the proof of Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Computability Weihrauch Filter Set

/-! ### 1. Computable observables and the Koopman Halting Problem -/

section ComputableObservables

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A sequence of indices `k : ℕ → ℕ` is a fast Cauchy approximation to $h \in C(X, \mathbb{C})$
with respect to a family `g : ℕ → C(X, ℂ)` if $\|g_{k_n} - h\| \le 2^{-n}$ for all
$n \in \mathbb{N}$. -/
def IsFastCauchyFor (g : ℕ → C(X, ℂ)) (k : ℕ → ℕ) (h : C(X, ℂ)) : Prop :=
  ∀ n : ℕ, ‖g (k n) - h‖ ≤ (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional equality for `IsFastCauchyFor`. -/
theorem isFastCauchyFor_def (g : ℕ → C(X, ℂ)) (k : ℕ → ℕ) (h : C(X, ℂ)) :
    IsFastCauchyFor g k h = ∀ n : ℕ, ‖g (k n) - h‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := rfl

/-- Unfolded characterization of `IsFastCauchyFor`. -/
@[simp, grind =]
theorem isFastCauchyFor_iff {g : ℕ → C(X, ℂ)} {k : ℕ → ℕ} {h : C(X, ℂ)} :
    IsFastCauchyFor g k h ↔ ∀ n : ℕ, ‖g (k n) - h‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := Iff.rfl

/-- A continuous linear operator
$\mathcal{P} : C(X, \mathbb{C}) \to_L[\mathbb{C}] C(X, \mathbb{C})$ is *computable* with respect to
`(g_k)` in the sense of Pour-El–Richards if there exists a Type-2 computable functional
`Φ : (ℕ → ℕ) →. (ℕ → ℕ)` (`IsType2Computable Φ`) mapping every fast Cauchy index sequence `k` for
any $h \in C(X, \mathbb{C})$ to a fast Cauchy index sequence `k'` for $\mathcal{P} h$. -/
def IsComputableOperator (g : ℕ → C(X, ℂ)) (P : C(X, ℂ) →L[ℂ] C(X, ℂ)) : Prop :=
  ∃ Φ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧
    ∀ (k : ℕ → ℕ) (h : C(X, ℂ)), IsFastCauchyFor g k h →
      ∃ k' ∈ Φ k, IsFastCauchyFor g k' (P h)

/-- Definitional equality for `IsComputableOperator`. -/
theorem isComputableOperator_def (g : ℕ → C(X, ℂ)) (P : C(X, ℂ) →L[ℂ] C(X, ℂ)) :
    IsComputableOperator g P =
      ∃ Φ : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable Φ ∧
        ∀ (k : ℕ → ℕ) (h : C(X, ℂ)), IsFastCauchyFor g k h →
          ∃ k' ∈ Φ k, IsFastCauchyFor g k' (P h) := rfl

end ComputableObservables

/-- An effective algebra of continuous observables in $C(X, \mathbb{C})$: a countable family
`obs : ℕ → C(X, ℂ)` that is dense in `C(X, ℂ)`, has computable norms $k \mapsto \|g_k\|$, and has
computable operations on indices for zero, addition, rational scalar multiplication, and pointwise
multiplication. -/
structure EffectiveObservableAlgebra (X : Type*) [TopologicalSpace X] [CompactSpace X] where
  /-- Enumerated countable family of observables in $C(X, \mathbb{C})$. -/
  obs : ℕ → C(X, ℂ)
  /-- Density of the family `(obs k)` in $C(X, \mathbb{C})$. -/
  dense_range : Dense (Set.range obs)
  /-- Computability of the norm sequence $k \mapsto \|g_k\|$ into `cauchyRepReal`. -/
  computable_norm :
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun k : ℕ ↦ ‖obs k‖) : ℕ →. ℝ)
  /-- Computable index for the zero observable $0 \in C(X, \mathbb{C})$. -/
  zeroCode : ℕ
  /-- `obs zeroCode = 0`. -/
  obs_zeroCode : obs zeroCode = 0
  /-- Computable binary index operation for addition $g_i + g_j$. -/
  addCode : ℕ → ℕ → ℕ
  /-- `addCode` is computable. -/
  computable_addCode : Computable₂ addCode
  /-- `obs (addCode i j) = obs i + obs j`. -/
  obs_addCode : ∀ i j : ℕ, obs (addCode i j) = obs i + obs j
  /-- Computable index operation for rational scalar multiplication $(q : \mathbb{C}) \cdot g_k$. -/
  ratSmulCode : ℚ → ℕ → ℕ
  /-- `ratSmulCode` is computable. -/
  computable_ratSmulCode : Computable₂ ratSmulCode
  /-- `obs (ratSmulCode q k) = ((q : ℝ) : ℂ) • obs k`. -/
  obs_ratSmulCode : ∀ (q : ℚ) (k : ℕ), obs (ratSmulCode q k) = ((q : ℝ) : ℂ) • obs k
  /-- Computable binary index operation for pointwise multiplication $g_i \cdot g_j$. -/
  mulCode : ℕ → ℕ → ℕ
  /-- `mulCode` is computable. -/
  computable_mulCode : Computable₂ mulCode
  /-- `obs (mulCode i j) = obs i * obs j`. -/
  obs_mulCode : ∀ i j : ℕ, obs (mulCode i j) = obs i * obs j

section ComputableObservables

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- For a continuous map $F : C(X, X)$ on a compact space $X$ with observable family
$g : \mathbb{N} \to C(X, \mathbb{C})$, the Koopman Halting Problem on triples
$(a, b, \mu) \in \mathbb{N} \times \mathbb{N} \times \mathbb{Q}$ asks whether $1 < |\mu|$ and
$g_a \cdot (\mu I - \mathcal{K})^{-1} g_b \neq 0$ in $C(X, \mathbb{C})$. -/
def KoopmanHaltingProblem (F : C(X, X)) (g : ℕ → C(X, ℂ)) (p : (ℕ × ℕ) × ℚ) : Prop :=
  1 < |(p.2 : ℝ)| ∧ g p.1.1 * koopmanResolvent F ((p.2 : ℝ) : ℂ) (g p.1.2) ≠ 0

/-- Definitional equality for `KoopmanHaltingProblem`. -/
theorem koopmanHaltingProblem_def (F : C(X, X)) (g : ℕ → C(X, ℂ)) (p : (ℕ × ℕ) × ℚ) :
    KoopmanHaltingProblem F g p =
      (1 < |(p.2 : ℝ)| ∧ g p.1.1 * koopmanResolvent F ((p.2 : ℝ) : ℂ) (g p.1.2) ≠ 0) := rfl

/-- Unfolded characterization of `KoopmanHaltingProblem`. -/
@[simp, grind =]
theorem koopmanHaltingProblem_iff {F : C(X, X)} {g : ℕ → C(X, ℂ)} {a b : ℕ} {μ : ℚ} :
    KoopmanHaltingProblem F g ((a, b), μ) ↔
      1 < |(μ : ℝ)| ∧ g a * koopmanResolvent F ((μ : ℝ) : ℂ) (g b) ≠ 0 := Iff.rfl

/-! ### 2. Computable iteration of a Type-2 computable operator -/

/-- Partial-recursive list fold over `0, ..., n - 1` (helper for computable partial sums). -/
private lemma computable_foldl_range {α σ : Type*} [Primcodable α] [Primcodable σ]
    {len : α → ℕ} {init : α → σ} {step : α → σ → ℕ → σ}
    (hlen : Computable len) (hinit : Computable init)
    (hstep : Computable fun p : α × (ℕ × σ) ↦ step p.1 p.2.2 p.2.1) :
    Computable fun a ↦ (List.range (len a)).foldl (step a) (init a) := by
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) (len a) :=
    Computable.nat_rec hlen hinit hstep.to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) n =
      (List.range n).foldl (step a) (init a) from this (len a)
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- Applying `M` `n` times to a list `w` is a computable function of `(n, w)`. -/
private lemma computable_iterate_wordMachine {M : List ℕ → List ℕ} (hM : Computable M) :
    Computable₂ fun (n : ℕ) (w : List ℕ) ↦ M^[n] w := by
  have hrec : Computable fun p : ℕ × List ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) p.2 (fun _ acc ↦ M acc) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hM.comp (Computable.snd.comp Computable.snd)).to₂
  refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
  suffices ∀ n : ℕ, Nat.rec (motive := fun _ ↦ List ℕ) p.2 (fun _ acc ↦ M acc) n = M^[n] p.2
    from this p.1
  intro n; induction n with
  | zero => rfl
  | succ n ih => dsimp only; rw [ih, Function.iterate_succ_apply']

/-- Key Type-2 composition lemma: if `S (n + 1) ∈ evalWordMachine M (S n)` for all `n`, then for
every `n` and `m`, `M^[n]` on sufficiently long prefixes of `S 0` outputs at least `m + 1`
symbols, agreeing with `S n m`. -/
private lemma evalWordMachine_iterate_spec {M : List ℕ → List ℕ} (hM : IsPrefixMonotone M)
    {S : ℕ → ℕ → ℕ} (hstep : ∀ n : ℕ, S (n + 1) ∈ evalWordMachine M (S n)) :
    ∀ n m : ℕ,
      (∃ L : ℕ, m < (M^[n] (prefixWord (S 0) L)).length) ∧
      (∀ (L : ℕ) (hL : m < (M^[n] (prefixWord (S 0) L)).length),
        (M^[n] (prefixWord (S 0) L))[m]'hL = S n m) := by
  intro n
  induction n with
  | zero =>
    intro m
    refine ⟨⟨m + 1, by simp⟩, fun L hL ↦ ?_⟩
    exact getElem_prefixWord (S 0) L m hL
  | succ n ih =>
    intro m
    obtain ⟨hlen_n, hcyl_n⟩ := hM.mem_evalWordMachine_iff.mp (hstep n)
    obtain ⟨r, hr⟩ := hlen_n m
    have hex_len : ∀ k : ℕ, ∃ L : ℕ, k ≤ (M^[n] (prefixWord (S 0) L)).length := by
      intro k
      cases k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k' =>
        obtain ⟨L, hL⟩ := (ih k').1
        exact ⟨L, hL⟩
    obtain ⟨L₀, hL₀⟩ := hex_len r
    have hpref_eq : ∀ L : ℕ,
        M^[n] (prefixWord (S 0) L) = prefixWord (S n) (M^[n] (prefixWord (S 0) L)).length := by
      intro L
      refine List.ext_getElem (by simp) fun i hi hi' ↦ ?_
      rw [getElem_prefixWord (S n) (M^[n] (prefixWord (S 0) L)).length i hi']
      exact (ih i).2 L hi
    refine ⟨⟨L₀, ?_⟩, fun L hL ↦ ?_⟩
    · rw [Function.iterate_succ_apply', hpref_eq L₀]
      have hsub : prefixWord (S n) r <+:
          prefixWord (S n) (M^[n] (prefixWord (S 0) L₀)).length :=
        prefixWord_isPrefix_iff.mpr hL₀
      exact lt_of_lt_of_le hr (isPrefixMonotone_iff.mp hM hsub).length_le
    · set lenL := (M^[n] (prefixWord (S 0) L)).length
      have heq_list : M^[n + 1] (prefixWord (S 0) L) = M (prefixWord (S n) lenL) := by
        rw [Function.iterate_succ_apply', hpref_eq L]
      have hL' : m < (M (prefixWord (S n) lenL)).length := heq_list ▸ hL
      have hcyl_val := PiNat.mem_wordCylinder_iff.mp (hcyl_n lenL) m hL'
      have hget : (M^[n + 1] (prefixWord (S 0) L))[m]'hL = (M (prefixWord (S n) lenL))[m]'hL' :=
        List.getElem_of_eq heq_list hL
      rw [hget]
      exact hcyl_val.symm

/-- For any effective observable algebra `E : EffectiveObservableAlgebra X` and any continuous
linear operator $K : C(X, \mathbb{C}) \to_L[\mathbb{C}] C(X, \mathbb{C})$ computable with respect
to `E.obs`, there exists a total computable map `iterApprox : ℕ → ℕ → ℕ → ℕ` (computable on
`((b, n), m)`) such that `iterApprox b n` is a fast Cauchy index sequence for $K^n (g_b)$ for
every $b, n \in \mathbb{N}$. -/
theorem EffectiveObservableAlgebra.exists_computable_iter_approx (E : EffectiveObservableAlgebra X)
    {K : C(X, ℂ) →L[ℂ] C(X, ℂ)} (hK : IsComputableOperator E.obs K) :
    ∃ iterApprox : ℕ → ℕ → ℕ → ℕ,
      Computable (fun p : (ℕ × ℕ) × ℕ ↦ iterApprox p.1.1 p.1.2 p.2) ∧
      ∀ (b n : ℕ), IsFastCauchyFor E.obs (iterApprox b n) ((K ^ n) (E.obs b)) := by
  obtain ⟨Φ, hΦ_comp, hΦ_spec⟩ := hK
  obtain ⟨M, hM_comp, hM_mono, hM_eq⟩ := isType2Computable_iff.mp hΦ_comp
  have htower : ∀ b : ℕ, ∃ S : ℕ → ℕ → ℕ,
      S 0 = (fun _ ↦ b) ∧
      (∀ n : ℕ, S (n + 1) ∈ evalWordMachine M (S n)) ∧
      (∀ n : ℕ, IsFastCauchyFor E.obs (S n) ((K ^ n) (E.obs b))) := by
    intro b
    have h0 : IsFastCauchyFor E.obs (fun _ ↦ b) ((K ^ 0) (E.obs b)) := fun m ↦ by
      simp only [pow_zero, one_apply_eq_self, sub_self, norm_zero]
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
    let stepPair : (n : ℕ) → {k : ℕ → ℕ // IsFastCauchyFor E.obs k ((K ^ n) (E.obs b))} →
        {k : ℕ → ℕ // IsFastCauchyFor E.obs k ((K ^ (n + 1)) (E.obs b))} := fun n p ↦ by
      have hex := hΦ_spec p.1 ((K ^ n) (E.obs b)) p.2
      refine ⟨Classical.choose hex, ?_⟩
      have hspec := (Classical.choose_spec hex).2
      rw [pow_succ', mul_apply_eq_comp]
      exact hspec
    let seq : (n : ℕ) → {k : ℕ → ℕ // IsFastCauchyFor E.obs k ((K ^ n) (E.obs b))} := fun n ↦
      Nat.rec ⟨fun _ ↦ b, h0⟩ stepPair n
    refine ⟨fun n ↦ (seq n).1, rfl, fun n ↦ ?_, fun n ↦ (seq n).2⟩
    have hmem : (seq (n + 1)).1 ∈ Φ (seq n).1 :=
      (Classical.choose_spec (hΦ_spec (seq n).1 ((K ^ n) (E.obs b)) (seq n).2)).1
    rwa [hM_eq] at hmem
  let runM : (ℕ × ℕ) × ℕ → List ℕ := fun p ↦ M^[p.1.2] (List.replicate p.2 p.1.1)
  have hrep_comp : Computable₂ (fun (L b : ℕ) ↦ List.replicate L b) := by
    have hrec : Computable fun p : ℕ × ℕ ↦
        Nat.rec (motive := fun _ ↦ List ℕ) [] (fun _ acc ↦ p.2 :: acc) p.1 :=
      Computable.nat_rec Computable.fst (Computable.const [])
        (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
          (Computable.snd.comp Computable.snd)).to₂
    refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
    suffices ∀ L : ℕ, Nat.rec (motive := fun _ ↦ List ℕ) [] (fun _ acc ↦ p.2 :: acc) L =
        List.replicate L p.2 from this p.1
    intro L; induction L with
    | zero => rfl
    | succ L ih => dsimp only; rw [ih, List.replicate_succ]
  have hrunM_comp : Computable runM :=
    (computable_iterate_wordMachine hM_comp).comp
      (Computable.snd.comp Computable.fst)
      (hrep_comp.comp Computable.snd (Computable.fst.comp Computable.fst))
  let optOut : ((ℕ × ℕ) × ℕ) → ℕ → Option ℕ := fun p L ↦ (runM (p.1, L))[p.2]?
  have hoptOut_comp : Computable₂ optOut :=
    Computable₂.mk (Computable.list_getElem?.comp
      (hrunM_comp.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.snd.comp Computable.fst))
  let findOut : ((ℕ × ℕ) × ℕ) →. ℕ := fun p ↦ Nat.rfindOpt (optOut p)
  have hfindOut_partrec : Partrec findOut := Partrec.rfindOpt hoptOut_comp
  have hprefix_const : ∀ (b L : ℕ), prefixWord (fun _ : ℕ ↦ b) L = List.replicate L b := by
    intro b L
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [getElem_prefixWord (fun _ ↦ b) L i hi, List.getElem_replicate]
  have hfindOut_spec : ∀ (b n m : ℕ), ∃ S : ℕ → ℕ → ℕ,
      S 0 = (fun _ ↦ b) ∧
      (∀ k, S (k + 1) ∈ evalWordMachine M (S k)) ∧
      (∀ k, IsFastCauchyFor E.obs (S k) ((K ^ k) (E.obs b))) ∧
      S n m ∈ findOut ((b, n), m) := by
    intro b n m
    obtain ⟨S, hS0, hSstep, hSfast⟩ := htower b
    refine ⟨S, hS0, hSstep, hSfast, ?_⟩
    obtain ⟨⟨L₀, hL₀⟩, hagree⟩ := evalWordMachine_iterate_spec hM_mono hSstep n m
    have hdom : (findOut ((b, n), m)).Dom := by
      rw [Nat.rfindOpt_dom]
      refine ⟨L₀, S n m, ?_⟩
      dsimp only [optOut, runM]
      rw [← hprefix_const, ← hS0, List.getElem?_eq_getElem hL₀, hagree L₀ hL₀]
      rfl
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨L, hL⟩ := Nat.rfindOpt_spec hv
    dsimp only [optOut, runM] at hL
    rw [← hprefix_const, ← hS0] at hL
    have hlt : m < (M^[n] (prefixWord (S 0) L)).length := by
      rcases List.getElem?_eq_some_iff.mp hL with ⟨hlt, _⟩
      exact hlt
    have hv_eq : v = S n m := by
      have h1 : (M^[n] (prefixWord (S 0) L))[m]'hlt = v := by
        rcases List.getElem?_eq_some_iff.mp hL with ⟨_, hval⟩
        exact hval
      rw [← h1, hagree L hlt]
    rwa [← hv_eq]
  have hdom_all : ∀ p : (ℕ × ℕ) × ℕ, (findOut p).Dom := fun ⟨⟨b, n⟩, m⟩ ↦ by
    obtain ⟨S, _, _, _, hmem⟩ := hfindOut_spec b n m
    exact Part.dom_iff_mem.mpr ⟨S n m, hmem⟩
  let iterApprox : ℕ → ℕ → ℕ → ℕ := fun b n m ↦ (findOut ((b, n), m)).get (hdom_all ((b, n), m))
  have hcomp : Computable (fun p : (ℕ × ℕ) × ℕ ↦ iterApprox p.1.1 p.1.2 p.2) :=
    hfindOut_partrec.of_eq_tot fun p ↦ Part.get_mem (hdom_all p)
  refine ⟨iterApprox, hcomp, fun b n m ↦ ?_⟩
  obtain ⟨S, _, _, hSfast, hmem⟩ := hfindOut_spec b n m
  have heq : iterApprox b n m = S n m :=
    Part.mem_unique (Part.get_mem (hdom_all ((b, n), m))) hmem
  rw [heq]
  exact hSfast n m

/-! ### 3. Equivalence with canonical represented Banach spaces -/

/-- Folds a formal rational-linear combination `c : List ℚ` into an observable index in `E`. -/
private def codeOfRatComb (E : EffectiveObservableAlgebra X) (c : List ℚ) : ℕ :=
  (List.range c.length).foldl
    (fun acc k ↦ E.addCode acc (E.ratSmulCode (c.getD k 0) k))
    E.zeroCode

private lemma obs_codeOfRatComb (E : EffectiveObservableAlgebra X) (c : List ℚ) :
    E.obs (codeOfRatComb E c) = evalRatComb E.obs c := by
  have hsmul : ∀ (q : ℚ) (g : C(X, ℂ)), (((q : ℝ) : ℂ) • g) = (q : ℝ) • g := fun q g ↦ by
    ext x; simp [Complex.real_smul]
  have haux : ∀ (cs : List ℚ) (g : ℕ → ℕ) (acc : ℕ),
      E.obs ((List.range cs.length).foldl
        (fun a k ↦ E.addCode a (E.ratSmulCode (cs.getD k 0) (g k))) acc) =
        E.obs acc + evalRatComb (fun k ↦ E.obs (g k)) cs := by
    intro cs
    induction cs with
    | nil => intro g acc; simp
    | cons q cs ih =>
      intro g acc
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have h0 : (q :: cs).getD 0 0 = q := rfl
      have hsucc : ∀ k : ℕ, (q :: cs).getD (k + 1) 0 = cs.getD k 0 := fun _ ↦ rfl
      simp only [h0, hsucc]
      rw [ih (fun k ↦ g (k + 1)) (E.addCode acc (E.ratSmulCode q (g 0))), E.obs_addCode,
        E.obs_ratSmulCode, hsmul, evalRatComb_cons, add_assoc]
  simpa [codeOfRatComb, E.obs_zeroCode] using haux c id E.zeroCode

private lemma computable_codeOfRatComb (E : EffectiveObservableAlgebra X) :
    Computable (codeOfRatComb E) := by
  have hstep : Computable fun p : List ℚ × (ℕ × ℕ) ↦
      E.addCode p.2.2 (E.ratSmulCode (p.1.getD p.2.1 0) p.2.1) := by
    have hq : Computable fun p : List ℚ × (ℕ × ℕ) ↦ p.1.getD p.2.1 0 :=
      (Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)
    exact E.computable_addCode.comp (Computable.snd.comp Computable.snd)
      (E.computable_ratSmulCode.comp hq (Computable.fst.comp Computable.snd))
  exact computable_foldl_range Computable.list_length (Computable.const E.zeroCode) hstep

/-- Every effective observable algebra `E : EffectiveObservableAlgebra X` induces a canonical
effective generating sequence (`Computability.IsEffectiveGeneratingSeq E.obs`) on the real Banach
space $C(X, \mathbb{C})$. -/
theorem EffectiveObservableAlgebra.isEffectiveGeneratingSeq (E : EffectiveObservableAlgebra X) :
    Computability.IsEffectiveGeneratingSeq E.obs := by
  refine isEffectiveGeneratingSeq_iff.mpr ⟨?_, ?_⟩
  · exact E.dense_range.mono (Set.range_subset_iff.mpr (apply_mem_ratLinearSpan E.obs))
  · obtain ⟨μNorm, hμNorm_comp, hμNorm_err⟩ :=
      isComputableMap_nat_cauchyRepReal_iff.mp E.computable_norm
    let decodeComb : ℕ → ℕ := fun m ↦ codeOfRatComb E (Denumerable.ofNat (List ℚ) m)
    have hdec_comp : Computable decodeComb :=
      (computable_codeOfRatComb E).comp (Computable.ofNat (List ℚ))
    refine isComputableMap_nat_cauchyRepReal_iff.mpr
      ⟨fun m ℓ ↦ μNorm (decodeComb m) ℓ,
        (hμNorm_comp.comp (hdec_comp.comp Computable.fst) Computable.snd).to₂, fun m ℓ ↦ ?_⟩
    rw [ratCombSeq_def, ← obs_codeOfRatComb E]
    exact hμNorm_err (decodeComb m) ℓ

private lemma isType2Computable_map_index {f idx : ℕ → ℕ} (hf : Computable f)
    (hidx : Computable idx) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (fun m ↦ f (p (idx m)))) :=
  IsType2Computable.of_req_out
    (req := fun _ m ↦ idx m + 1)
    (out := fun w m ↦ f (w.getD (idx m) 0))
    (F := fun p m ↦ f (p (idx m)))
    (Computable.succ.comp (hidx.comp Computable.snd)).to₂
    (hf.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (hidx.comp Computable.snd))).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv _ ↦ by
      rcases huv with ⟨_, rfl⟩
      rw [List.getD_append _ _ _ _ (by omega)])
    (fun p m ↦ ⟨idx m + 1, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)

/-- Operator computability `IsComputableOperator E.obs P` in the sense of Pour-El–Richards with
respect to an effective observable algebra `E : EffectiveObservableAlgebra X` is equivalent to
Type-2 computability `Computability.IsComputableMap` of $P$ with respect to the canonical Cauchy
representation `Computability.banachCauchyRep E.isEffectiveGeneratingSeq.dense` of
$C(X, \mathbb{C})$. -/
theorem EffectiveObservableAlgebra.isComputableOperator_iff_isComputableMap
    (E : EffectiveObservableAlgebra X) (P : C(X, ℂ) →L[ℂ] C(X, ℂ)) :
    IsComputableOperator E.obs P ↔
      Computability.IsComputableMap
        (Computability.banachCauchyRep E.isEffectiveGeneratingSeq.dense)
        (Computability.banachCauchyRep E.isEffectiveGeneratingSeq.dense)
        (P : C(X, ℂ) →. C(X, ℂ)) := by
  set hdense := E.isEffectiveGeneratingSeq.dense
  let decodeComb : ℕ → ℕ := fun u ↦ codeOfRatComb E (Denumerable.ofNat (List ℚ) u)
  have hdec_comp : Computable decodeComb :=
    (computable_codeOfRatComb E).comp (Computable.ofNat (List ℚ))
  have hdec_obs : ∀ u : ℕ, E.obs (decodeComb u) = ratCombSeq E.obs u := fun u ↦ by
    rw [ratCombSeq_def, obs_codeOfRatComb]
  let toFast : (ℕ → ℕ) → ℕ → ℕ := fun p n ↦ decodeComb (p n)
  let ofFast : (ℕ → ℕ) → ℕ → ℕ := fun k m ↦ codeBasis (k (m + 1))
  let Fto : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some (toFast p)
  let Fof : (ℕ → ℕ) →. (ℕ → ℕ) := fun k ↦ Part.some (ofFast k)
  have hFto : IsType2Computable Fto := isType2Computable_map_index hdec_comp Computable.id
  have hFof : IsType2Computable Fof :=
    isType2Computable_map_index computable_codeBasis Computable.succ
  have htoFast_spec : ∀ {p : ℕ → ℕ} {h : C(X, ℂ)},
      h ∈ banachCauchyRep hdense p → IsFastCauchyFor E.obs (toFast p) h := by
    intro p h hhp n
    have hb := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hhp n
    dsimp only [toFast]
    rwa [hdec_obs, norm_sub_rev]
  have hofFast_spec : ∀ {k : ℕ → ℕ} {g : C(X, ℂ)},
      IsFastCauchyFor E.obs k g → g ∈ banachCauchyRep hdense (ofFast k) := by
    intro k g hkg
    refine mem_banachCauchyRep_of_norm_sub_le fun m ↦ ?_
    dsimp only [ofFast]
    rw [ratCombSeq_codeBasis, norm_sub_rev]
    simpa [Nat.cast_add, Nat.cast_one] using hkg (m + 1)
  constructor
  · rintro ⟨Φ, hΦ_comp, hΦ_spec⟩
    refine isComputableMap_iff.mpr
      ⟨fun p ↦ ((Fto p).bind Φ).bind Fof, hFof.comp (hΦ_comp.comp hFto),
        isRealizer_lift_iff.mpr fun p h hhp ↦ ?_⟩
    obtain ⟨k', hk'_mem, hk'_fast⟩ := hΦ_spec (toFast p) h (htoFast_spec hhp)
    refine ⟨ofFast k', ?_, hofFast_spec hk'_fast⟩
    exact Part.mem_bind_iff.mpr
      ⟨k', Part.mem_bind_iff.mpr ⟨toFast p, Part.mem_some _, hk'_mem⟩, Part.mem_some _⟩
  · intro hP
    obtain ⟨Ψ, hΨ_comp, hΨ_real⟩ := isComputableMap_iff.mp hP
    refine ⟨fun k ↦ ((Fof k).bind Ψ).bind Fto, hFto.comp (hΨ_comp.comp hFof),
      fun k h hkh ↦ ?_⟩
    obtain ⟨q, hq_mem, hq_rep⟩ := isRealizer_lift_iff.mp hΨ_real (hofFast_spec hkh)
    refine ⟨toFast q, ?_, htoFast_spec hq_rep⟩
    exact Part.mem_bind_iff.mpr
      ⟨q, Part.mem_bind_iff.mpr ⟨ofFast k, Part.mem_some _, hq_mem⟩, Part.mem_some _⟩

/-! ### 4. Recursive enumerability of the Koopman Halting Problem -/

/-- Exact evaluation helper for the folded rational-linear partial sum code. -/
private lemma obs_foldl_partialSum (E : EffectiveObservableAlgebra X)
    (iterApprox : ℕ → ℕ → ℕ → ℕ) (b : ℕ) (μ : ℚ) (N m : ℕ) :
    E.obs ((List.range N).foldl
      (fun acc n ↦ E.addCode acc (E.ratSmulCode (μ⁻¹ ^ n) (iterApprox b n m))) E.zeroCode) =
      ∑ n ∈ Finset.range N, ((((μ⁻¹ ^ n : ℚ) : ℝ) : ℂ) • E.obs (iterApprox b n m)) := by
  induction N with
  | zero => simp [E.obs_zeroCode]
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      E.obs_addCode, E.obs_ratSmulCode, ih, Finset.sum_range_succ]

/-- Quantitative bound on the distance between the exact resolvent product
`g_a * (μ I - K)⁻¹ g_b` and the rational norm estimate of the approximated `N`-th Neumann
partial sum at precision `m`. -/
private lemma abs_norm_koopmanResolvent_sub_approx_le (F : C(X, X))
    (E : EffectiveObservableAlgebra X)
    {μNorm : ℕ → ℕ → ℚ}
    (hμNorm_err : ∀ k m : ℕ, |‖E.obs k‖ - (μNorm k m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)))
    {iterApprox : ℕ → ℕ → ℕ → ℕ}
    (hiter_fast : ∀ (b n : ℕ), IsFastCauchyFor E.obs (iterApprox b n)
      (((koopmanCLM F) ^ n) (E.obs b)))
    (a b : ℕ) {μ : ℚ} (hμ : 1 < |(μ : ℝ)|) (N m : ℕ) :
    let Ba : ℚ := μNorm a 0 + 1
    let Bb : ℚ := μNorm b 0 + 1
    let code : ℕ := E.mulCode a (E.ratSmulCode μ⁻¹ ((List.range N).foldl
      (fun acc n ↦ E.addCode acc (E.ratSmulCode (μ⁻¹ ^ n) (iterApprox b n m))) E.zeroCode))
    |‖E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)‖ - (μNorm code m : ℝ)| ≤
      (Ba : ℝ) * (Bb : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) +
      (Ba : ℝ) * (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ (-(m : ℤ)) := by
  intro Ba Bb code
  have hnormBound_le : ∀ k : ℕ, ‖E.obs k‖ ≤ ((μNorm k 0 + 1 : ℚ) : ℝ) := fun k ↦ by
    have h0 := hμNorm_err k 0
    rw [Nat.cast_zero, neg_zero, zpow_zero] at h0
    have hle := (abs_le.mp h0).2
    push_cast
    linarith
  have hBa_le : ‖E.obs a‖ ≤ (Ba : ℝ) := hnormBound_le a
  have hBb_le : ‖E.obs b‖ ≤ (Bb : ℝ) := hnormBound_le b
  have hBa_nonneg : (0 : ℝ) ≤ (Ba : ℝ) := (norm_nonneg _).trans hBa_le
  have hμnorm : 1 < ‖((μ : ℝ) : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  set z : C(X, ℂ) := E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)
  set S_N : C(X, ℂ) := (((μ : ℝ) : ℂ)⁻¹) •
    ∑ n ∈ Finset.range N, ((((μ : ℝ) : ℂ)⁻¹) ^ n • ((koopmanCLM F) ^ n) (E.obs b))
  set S_approx : C(X, ℂ) := ((((μ⁻¹ : ℚ) : ℝ) : ℂ)) •
    ∑ n ∈ Finset.range N, ((((μ⁻¹ ^ n : ℚ) : ℝ) : ℂ) • E.obs (iterApprox b n m))
  have hc_eq : E.obs code = E.obs a * S_approx := by
    dsimp only [code, S_approx]
    rw [E.obs_mulCode, E.obs_ratSmulCode, obs_foldl_partialSum]
  have h1 : |‖z‖ - ‖E.obs code‖| ≤ ‖z - E.obs code‖ := abs_norm_sub_norm_le z (E.obs code)
  have h2 : |‖E.obs code‖ - (μNorm code m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := hμNorm_err code m
  have htail : ‖koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b) - S_N‖ ≤
      ‖E.obs b‖ * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) := by
    have h := norm_koopmanResolvent_sub_partialSum_le F hμnorm (E.obs b) N
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have happrox_sum : ‖S_N - S_approx‖ ≤ (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    have hinv_eq : ((((μ⁻¹ : ℚ) : ℝ) : ℂ)) = ((μ : ℝ) : ℂ)⁻¹ := by push_cast; rfl
    have hpow_eq : ∀ n : ℕ, ((((μ⁻¹ ^ n : ℚ) : ℝ) : ℂ)) = (((μ : ℝ) : ℂ)⁻¹) ^ n := fun n ↦ by
      push_cast; rfl
    have hdiff : S_N - S_approx = (((μ : ℝ) : ℂ)⁻¹) •
        ∑ n ∈ Finset.range N,
          ((((μ : ℝ) : ℂ)⁻¹) ^ n •
            (((koopmanCLM F) ^ n) (E.obs b) - E.obs (iterApprox b n m))) := by
      dsimp only [S_N, S_approx]
      simp_rw [hinv_eq, hpow_eq]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← smul_sub]
    rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le1 : |(μ : ℝ)|⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hμ).le
    have hsum_le : ‖∑ n ∈ Finset.range N,
          ((((μ : ℝ) : ℂ)⁻¹) ^ n •
            (((koopmanCLM F) ^ n) (E.obs b) - E.obs (iterApprox b n m)))‖ ≤
        (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      calc ‖∑ n ∈ Finset.range N,
            ((((μ : ℝ) : ℂ)⁻¹) ^ n •
              (((koopmanCLM F) ^ n) (E.obs b) - E.obs (iterApprox b n m)))‖
          ≤ ∑ n ∈ Finset.range N,
              ‖((((μ : ℝ) : ℂ)⁻¹) ^ n •
                (((koopmanCLM F) ^ n) (E.obs b) - E.obs (iterApprox b n m)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, (2 : ℝ) ^ (-(m : ℤ)) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              norm_sub_rev]
            have hp1 : (|(μ : ℝ)|⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
            calc (|(μ : ℝ)|⁻¹) ^ n *
                  ‖E.obs (iterApprox b n m) - ((koopmanCLM F) ^ n) (E.obs b)‖
                ≤ 1 * (2 : ℝ) ^ (-(m : ℤ)) :=
                  mul_le_mul hp1 (hiter_fast b n m) (norm_nonneg _) zero_le_one
              _ = (2 : ℝ) ^ (-(m : ℤ)) := one_mul _
        _ = (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by simp
    calc |(μ : ℝ)|⁻¹ * ‖∑ n ∈ Finset.range N,
            ((((μ : ℝ) : ℂ)⁻¹) ^ n •
              (((koopmanCLM F) ^ n) (E.obs b) - E.obs (iterApprox b n m)))‖
        ≤ 1 * ((N : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) :=
          mul_le_mul hinv_le1 hsum_le (norm_nonneg _) zero_le_one
      _ = (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := one_mul _
  have hzc : ‖z - E.obs code‖ ≤
      (Ba : ℝ) * (Bb : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) +
      (Ba : ℝ) * (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    have hsplit : z - E.obs code =
        E.obs a * (koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b) - S_N) +
        E.obs a * (S_N - S_approx) := by
      rw [hc_eq]; ring
    rw [hsplit]
    have hterm1 : ‖E.obs a * (koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b) - S_N)‖ ≤
        (Ba : ℝ) * (Bb : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) := by
      calc ‖E.obs a * (koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b) - S_N)‖
          ≤ ‖E.obs a‖ * ‖koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b) - S_N‖ := norm_mul_le _ _
        _ ≤ (Ba : ℝ) * (‖E.obs b‖ * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1)) :=
            mul_le_mul hBa_le htail (norm_nonneg _) hBa_nonneg
        _ ≤ (Ba : ℝ) * ((Bb : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hBa_nonneg
            refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hμ).le
            exact mul_le_mul_of_nonneg_right hBb_le (by positivity)
        _ = (Ba : ℝ) * (Bb : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) := by ring
    have hterm2 : ‖E.obs a * (S_N - S_approx)‖ ≤
        (Ba : ℝ) * (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      calc ‖E.obs a * (S_N - S_approx)‖
          ≤ ‖E.obs a‖ * ‖S_N - S_approx‖ := norm_mul_le _ _
        _ ≤ (Ba : ℝ) * ((N : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) :=
            mul_le_mul hBa_le happrox_sum (norm_nonneg _) hBa_nonneg
        _ = (Ba : ℝ) * (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by ring
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have htri : |‖z‖ - (μNorm code m : ℝ)| ≤
      |‖z‖ - ‖E.obs code‖| + |‖E.obs code‖ - (μNorm code m : ℝ)| := by
    have heq : ‖z‖ - (μNorm code m : ℝ) =
        (‖z‖ - ‖E.obs code‖) + (‖E.obs code‖ - (μNorm code m : ℝ)) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith [htri, h1, h2, hzc]

end ComputableObservables

private lemma computable_natPair : Computable₂ Nat.pair := by
  have h : Computable (fun p : ℕ × ℕ ↦ @Encodable.encode (ℕ × ℕ) Primcodable.toEncodable p) :=
    Computable.encode
  exact Computable₂.mk (h.of_eq fun _ ↦ rfl)

/-- Computability of the folded partial-sum observable code on `ℕ`-encoded parameters
`(code = Nat.pair (Nat.pair b m) (Encodable.encode μ), N)`. -/
private lemma computable_partialSumFold (zeroCode : ℕ)
    {addCode : ℕ → ℕ → ℕ} {ratSmulCode : ℚ → ℕ → ℕ}
    {iterApprox : ℕ → ℕ → ℕ → ℕ}
    (hadd : Computable₂ addCode) (hsmul : Computable₂ ratSmulCode)
    (hiter : Computable (fun p : (ℕ × ℕ) × ℕ ↦ iterApprox p.1.1 p.1.2 p.2)) :
    Computable (fun s : ℕ × ℕ ↦
      let bm := Nat.unpair (Nat.unpair s.1).1
      let μ := Denumerable.ofNat ℚ (Nat.unpair s.1).2
      (List.range s.2).foldl
        (fun acc n ↦ addCode acc (ratSmulCode (μ⁻¹ ^ n) (iterApprox bm.1 n bm.2)))
        zeroCode) := by
  have hiter_nat : Computable (fun c : ℕ ↦
      iterApprox (Nat.unpair (Nat.unpair c).1).1 (Nat.unpair (Nat.unpair c).1).2
        (Nat.unpair c).2) := by
    have hdec : Computable (fun c : ℕ ↦
        ((Nat.unpair (Nat.unpair c).1), (Nat.unpair c).2)) :=
      Computable.pair (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
        (Computable.snd.comp Computable.unpair)
    exact hiter.comp hdec
  have hstep_nat : Computable (fun code : ℕ ↦
      let s1 := (Nat.unpair code).1
      let n_acc := Nat.unpair (Nat.unpair code).2
      let bm := Nat.unpair (Nat.unpair s1).1
      let μ := Denumerable.ofNat ℚ (Nat.unpair s1).2
      addCode n_acc.2 (ratSmulCode (μ⁻¹ ^ n_acc.1) (iterApprox bm.1 n_acc.1 bm.2))) := by
    have hs1 : Computable (fun c : ℕ ↦ (Nat.unpair c).1) :=
      Computable.fst.comp Computable.unpair
    have hn_acc : Computable (fun c : ℕ ↦ Nat.unpair (Nat.unpair c).2) :=
      Computable.unpair.comp (Computable.snd.comp Computable.unpair)
    have hn : Computable (fun c : ℕ ↦ (Nat.unpair (Nat.unpair c).2).1) :=
      Computable.fst.comp hn_acc
    have hacc : Computable (fun c : ℕ ↦ (Nat.unpair (Nat.unpair c).2).2) :=
      Computable.snd.comp hn_acc
    have hu1 : Computable (fun c : ℕ ↦ Nat.unpair (Nat.unpair c).1) :=
      Computable.unpair.comp hs1
    have hbm : Computable (fun c : ℕ ↦ Nat.unpair (Nat.unpair (Nat.unpair c).1).1) :=
      Computable.unpair.comp (Computable.fst.comp hu1)
    have hMu : Computable (fun c : ℕ ↦ Denumerable.ofNat ℚ (Nat.unpair (Nat.unpair c).1).2) :=
      (Computable.ofNat ℚ).comp (Computable.snd.comp hu1)
    have hCoeff : Computable (fun c : ℕ ↦
        (Denumerable.ofNat ℚ (Nat.unpair (Nat.unpair c).1).2)⁻¹ ^
          (Nat.unpair (Nat.unpair c).2).1) :=
      computable_rat_pow.comp (computable_rat_inv.comp hMu) hn
    have hPackIter : Computable (fun c : ℕ ↦
        Nat.pair (Nat.pair (Nat.unpair (Nat.unpair (Nat.unpair c).1).1).1
          (Nat.unpair (Nat.unpair c).2).1)
          (Nat.unpair (Nat.unpair (Nat.unpair c).1).1).2) :=
      computable_natPair.comp (computable_natPair.comp (Computable.fst.comp hbm) hn)
        (Computable.snd.comp hbm)
    have hIter : Computable (fun c : ℕ ↦
        iterApprox (Nat.unpair (Nat.unpair (Nat.unpair c).1).1).1
          (Nat.unpair (Nat.unpair c).2).1
          (Nat.unpair (Nat.unpair (Nat.unpair c).1).1).2) :=
      (hiter_nat.comp hPackIter).of_eq fun c ↦ by
        simp only [Nat.unpair_pair]
    exact hadd.comp hacc (hsmul.comp hCoeff hIter)
  have hpack_step : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
      Nat.pair r.1.1 (Nat.pair r.2.1 r.2.2)) :=
    computable_natPair.comp (Computable.fst.comp Computable.fst)
      (computable_natPair.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
  have hstep : Computable (fun r : (ℕ × ℕ) × (ℕ × ℕ) ↦
      let bm := Nat.unpair (Nat.unpair r.1.1).1
      let μ := Denumerable.ofNat ℚ (Nat.unpair r.1.1).2
      addCode r.2.2 (ratSmulCode (μ⁻¹ ^ r.2.1) (iterApprox bm.1 r.2.1 bm.2))) :=
    (hstep_nat.comp hpack_step).of_eq fun r ↦ by
      simp only [Nat.unpair_pair]
  exact computable_foldl_range Computable.snd (Computable.const zeroCode) hstep

/-- Computability of the rational error bound on flat `ℕ × ℕ` arguments. -/
private lemma computable_errBound_flat {normBound : ℕ → ℚ} (hnb : Computable normBound) :
    Computable (fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦
      let N := (Nat.unpair q.2).1
      let m := (Nat.unpair q.2).2
      normBound q.1.1.1 * normBound q.1.1.2 * (|q.1.2|⁻¹ ^ N) / (|q.1.2| - 1) +
      normBound q.1.1.1 * (N : ℚ) * ((2 : ℚ) ^ (-(m : ℤ))) + ((2 : ℚ) ^ (-(m : ℤ)))) := by
  have hBa : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ normBound q.1.1.1 :=
    hnb.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hBb : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ normBound q.1.1.2 :=
    hnb.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hμabs : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ |q.1.2| :=
    computable_rat_abs.comp (Computable.snd.comp Computable.fst)
  have hN : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ (Nat.unpair q.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hm : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ (Nat.unpair q.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hNrat : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ ((Nat.unpair q.2).1 : ℚ) :=
    computable_rat_ofNat.comp hN
  have hnegm : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ -(((Nat.unpair q.2).2 : ℤ)) :=
    primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hm)
  have h2pow : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦ (2 : ℚ) ^ (-(((Nat.unpair q.2).2 : ℤ))) :=
    computable_rat_zpow.comp (Computable.const (2 : ℚ)) hnegm
  have hterm1 : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦
      normBound q.1.1.1 * normBound q.1.1.2 * (|q.1.2|⁻¹ ^ (Nat.unpair q.2).1) / (|q.1.2| - 1) :=
    computable_rat_div.comp
      (computable_rat_mul.comp (computable_rat_mul.comp hBa hBb)
        (computable_rat_pow.comp (computable_rat_inv.comp hμabs) hN))
      (computable_rat_sub.comp hμabs (Computable.const (1 : ℚ)))
  have hterm2 : Computable fun q : ((ℕ × ℕ) × ℚ) × ℕ ↦
      normBound q.1.1.1 * ((Nat.unpair q.2).1 : ℚ) * ((2 : ℚ) ^ (-(((Nat.unpair q.2).2 : ℤ)))) :=
    computable_rat_mul.comp (computable_rat_mul.comp hBa hNrat) h2pow
  exact computable_rat_add.comp (computable_rat_add.comp hterm1 hterm2) h2pow

/-- General projection lemma: if `P : α → Prop` satisfies `P a ↔ ∃ s : ℕ, f (a, s) = true` for a
computable boolean tester `f : α × ℕ → Bool`, then `REPred P`. -/
private lemma rePred_of_exists_computableBool {α : Type*} [Primcodable α]
    {P : α → Prop} {f : α × ℕ → Bool} (hf : Computable f)
    (hiff : ∀ a : α, P a ↔ ∃ s : ℕ, f (a, s) = true) : REPred P := by
  let opt : α → ℕ → Option Unit := fun a s ↦ bif f (a, s) then some () else none
  have hopt : Computable₂ opt :=
    Computable₂.mk (Computable.cond hf (Computable.const (some ())) (Computable.const none))
  have hpart : Partrec fun a : α ↦ Nat.rfindOpt (opt a) := Partrec.rfindOpt hopt
  refine hpart.dom_re.of_eq fun a ↦ ?_
  rw [Nat.rfindOpt_dom, hiff a]
  constructor
  · rintro ⟨s, _, hmem⟩
    dsimp only [opt] at hmem
    cases h : f (a, s)
    · simp [h] at hmem
    · exact ⟨s, h⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (), by simp [opt, hs]⟩

section MainRETheorem

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- For any continuous dynamical system $F : C(X, X)$ on a compact space $X$ equipped with an
effective algebra of continuous observables `E : EffectiveObservableAlgebra X` (dense countable
family $(g_k)$ with computable norms, computable rational linear combinations, and computable
pointwise products) such that the Koopman operator `koopmanCLM F` is computable in the sense of
Pour-El–Richards, the Koopman Halting Problem `KoopmanHaltingProblem F E.obs` is recursively
enumerable (`REPred`). -/
theorem rePred_koopmanHaltingProblem (F : C(X, X)) (E : EffectiveObservableAlgebra X)
    (hK : IsComputableOperator E.obs (koopmanCLM F)) :
    REPred (KoopmanHaltingProblem F E.obs) := by
  obtain ⟨μNorm, hμNorm_comp, hμNorm_err⟩ :=
    isComputableMap_nat_cauchyRepReal_iff.mp E.computable_norm
  obtain ⟨iterApprox, hiter_comp, hiter_fast⟩ := E.exists_computable_iter_approx hK
  let normBound : ℕ → ℚ := fun k ↦ μNorm k 0 + 1
  have hnormBound_comp : Computable normBound :=
    computable_rat_add.comp (hμNorm_comp.comp Computable.id (Computable.const 0))
      (Computable.const 1)
  let approxPartialCode : (ℕ × ℕ) × ℚ → ℕ → ℕ → ℕ := fun p N m ↦
    E.mulCode p.1.1 (E.ratSmulCode p.2⁻¹ ((List.range N).foldl
      (fun acc n ↦ E.addCode acc (E.ratSmulCode (p.2⁻¹ ^ n) (iterApprox p.1.2 n m)))
      E.zeroCode))
  have happroxPartial_flat : Computable (fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
      approxPartialCode ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2) := by
    have hfold_nat := computable_partialSumFold E.zeroCode E.computable_addCode
      E.computable_ratSmulCode hiter_comp
    have hpack : Computable fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
        (Nat.pair (Nat.pair ps.1.1.2 (Nat.unpair ps.2).2)
          (@Encodable.encode ℚ Primcodable.toEncodable ps.1.2), (Nat.unpair ps.2).1) :=
      Computable.pair
        (computable_natPair.comp
          (computable_natPair.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
          (Computable.encode.comp (Computable.snd.comp Computable.fst)))
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have hfold_ps : Computable fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
        (List.range (Nat.unpair ps.2).1).foldl
          (fun acc n ↦ E.addCode acc (E.ratSmulCode (ps.1.2⁻¹ ^ n)
            (iterApprox ps.1.1.2 n (Nat.unpair ps.2).2)))
          E.zeroCode :=
      (hfold_nat.comp hpack).of_eq fun ps ↦ by
        simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    exact E.computable_mulCode.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (E.computable_ratSmulCode.comp
        (computable_rat_inv.comp (Computable.snd.comp Computable.fst))
        hfold_ps)
  let errBound : ((ℕ × ℕ) × ℚ) → ℕ → ℕ → ℚ := fun p N m ↦
    normBound p.1.1 * normBound p.1.2 * (|p.2|⁻¹ ^ N) / (|p.2| - 1) +
    normBound p.1.1 * (N : ℚ) * ((2 : ℚ) ^ (-(m : ℤ))) + ((2 : ℚ) ^ (-(m : ℤ)))
  have herrBound_flat : Computable (fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
      errBound ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2) :=
    computable_errBound_flat hnormBound_comp
  have hcert_sound : ∀ (a b : ℕ) (μ : ℚ) (N m : ℕ), 1 < |(μ : ℝ)| →
      |‖E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)‖ -
        (μNorm (approxPartialCode ((a, b), μ) N m) m : ℝ)| ≤
        (errBound ((a, b), μ) N m : ℝ) := fun a b μ N m hμ ↦ by
    have h := abs_norm_koopmanResolvent_sub_approx_le F E hμNorm_err hiter_fast a b hμ N m
    have hcast_err : (errBound ((a, b), μ) N m : ℝ) =
        ((μNorm a 0 + 1 : ℚ) : ℝ) * ((μNorm b 0 + 1 : ℚ) : ℝ) * (|(μ : ℝ)|⁻¹) ^ N /
          (|(μ : ℝ)| - 1) +
        ((μNorm a 0 + 1 : ℚ) : ℝ) * (N : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ (-(m : ℤ)) := by
      dsimp only [errBound, normBound]; push_cast; rfl
    rw [hcast_err]
    exact h
  have hnorm_ps : Computable fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
      μNorm (approxPartialCode ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2)
        (Nat.unpair ps.2).2 :=
    hμNorm_comp.comp happroxPartial_flat
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  obtain ⟨ltBool, hltBool_comp, hltBool_spec⟩ :=
    ComputablePred.computable_iff.mp computablePred_rat_lt
  let certBool : ((ℕ × ℕ) × ℚ) × ℕ → Bool := fun ps ↦
    ltBool ((1 : ℚ), |ps.1.2|) &&
      ltBool (errBound ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2,
        μNorm (approxPartialCode ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2)
          (Nat.unpair ps.2).2)
  have hcert_comp : Computable certBool := by
    have h1 : Computable fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦ ltBool ((1 : ℚ), |ps.1.2|) :=
      hltBool_comp.comp (Computable.pair (Computable.const (1 : ℚ))
        (computable_rat_abs.comp (Computable.snd.comp Computable.fst)))
    have h2 : Computable fun ps : ((ℕ × ℕ) × ℚ) × ℕ ↦
        ltBool (errBound ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2,
          μNorm (approxPartialCode ps.1 (Nat.unpair ps.2).1 (Nat.unpair ps.2).2)
            (Nat.unpair ps.2).2) :=
      hltBool_comp.comp (Computable.pair herrBound_flat hnorm_ps)
    exact Primrec.and.to_comp.comp h1 h2
  have hltBool_iff : ∀ p : ℚ × ℚ, ltBool p = true ↔ p.1 < p.2 := fun p ↦ by
    have hp := congrFun hltBool_spec p
    exact ⟨fun h ↦ hp ▸ h, fun h ↦ hp.symm ▸ h⟩
  refine rePred_of_exists_computableBool hcert_comp fun ⟨⟨a, b⟩, μ⟩ ↦ ?_
  rw [koopmanHaltingProblem_iff]
  have hcb_iff : ∀ s : ℕ, certBool (((a, b), μ), s) = true ↔
      (1 : ℚ) < |μ| ∧
        errBound ((a, b), μ) (Nat.unpair s).1 (Nat.unpair s).2 <
          μNorm (approxPartialCode ((a, b), μ) (Nat.unpair s).1 (Nat.unpair s).2)
            (Nat.unpair s).2 := fun s ↦ by
    simp [certBool, Bool.and_eq_true, hltBool_iff]
  simp_rw [hcb_iff]
  constructor
  · rintro ⟨hμ, hne⟩
    have hpos : 0 < ‖E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)‖ :=
      norm_pos_iff.mpr hne
    set δ : ℝ := ‖E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)‖
    have htail_tend : Tendsto
        (fun N : ℕ ↦ (normBound a : ℝ) * (normBound b : ℝ) * (|(μ : ℝ)|⁻¹) ^ N /
          (|(μ : ℝ)| - 1)) atTop (𝓝 0) := by
      have hlt : |(μ : ℝ)|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
      have hpow : Tendsto (fun N : ℕ ↦ (|(μ : ℝ)|⁻¹) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
      simpa using (hpow.const_mul ((normBound a : ℝ) * (normBound b : ℝ))).div_const
        (|(μ : ℝ)| - 1)
    obtain ⟨N, hN⟩ := (htail_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 4))).exists
    have h2_tend : Tendsto
        (fun m : ℕ ↦ ((normBound a : ℝ) * (N : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
        simpa only [zpow_neg, zpow_natCast, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
      simpa using hpow.const_mul ((normBound a : ℝ) * (N : ℝ) + 1)
    obtain ⟨m, hm⟩ := (h2_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 4))).exists
    refine ⟨Nat.pair N m, ?_, ?_⟩
    · exact_mod_cast hμ
    · rw [Nat.unpair_pair]
      have herr_lt : (errBound ((a, b), μ) N m : ℝ) < δ / 2 := by
        have hcast_err : (errBound ((a, b), μ) N m : ℝ) =
            (normBound a : ℝ) * (normBound b : ℝ) * (|(μ : ℝ)|⁻¹) ^ N / (|(μ : ℝ)| - 1) +
            ((normBound a : ℝ) * (N : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ)) := by
          dsimp only [errBound]; push_cast; ring
        rw [hcast_err]
        linarith
      have hsound := hcert_sound a b μ N m hμ
      have hlo : δ - (errBound ((a, b), μ) N m : ℝ) ≤
          (μNorm (approxPartialCode ((a, b), μ) N m) m : ℝ) := by
        linarith [(abs_le.mp hsound).2]
      have hlt_real : (errBound ((a, b), μ) N m : ℝ) <
          (μNorm (approxPartialCode ((a, b), μ) N m) m : ℝ) := by linarith
      exact_mod_cast hlt_real
  · rintro ⟨s, hμq, hltq⟩
    have hμ : 1 < |(μ : ℝ)| := by exact_mod_cast hμq
    refine ⟨hμ, ?_⟩
    set N := (Nat.unpair s).1
    set m := (Nat.unpair s).2
    have hlt_real : (errBound ((a, b), μ) N m : ℝ) <
        (μNorm (approxPartialCode ((a, b), μ) N m) m : ℝ) := by exact_mod_cast hltq
    have hsound := hcert_sound a b μ N m hμ
    have hpos : 0 < ‖E.obs a * koopmanResolvent F ((μ : ℝ) : ℂ) (E.obs b)‖ := by
      linarith [(abs_le.mp hsound).1]
    exact norm_pos_iff.mp hpos

end MainRETheorem

end Papers.arxiv_2510_05863

