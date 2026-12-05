module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05863.SymbolicKoopman
public import Papers.arxiv_2510_05863.EquicontinuousDecidable

import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Papers.arxiv_2510_05863.GaussianRationalRank

/-!
# Decidability of the Koopman Halting Problem for Equicontinuous Symbolic Systems

This module completes the formalization of Section 4 of Caravelli–Delvenne (`arXiv:2510.05863v1`),
proving that equicontinuous computable symbolic dynamical systems on binary Cantor space
$X = (\mathbb{N} \to \mathrm{Bool})$ have computable Koopman cyclic-subspace dimensions and a
decidable Koopman Halting Problem:

1. **Algorithmic periodicity detection (`isPiecewiseConstant_cantorObs`,
   `exists_computable_koopman_period`)**:
   Every Gaussian-rational Cantor observable `cantorObs k` is piecewise constant, and for any
   equicontinuous computable symbolic map $F \in C(\mathbb{N} \to \mathrm{Bool},
   \mathbb{N} \to \mathrm{Bool})$, an unbounded search over exact Koopman observable codes computes
   for every $k \in \mathbb{N}$ a period pair $(n_0, m_0)$ with $n_0 < m_0$ and
   $\mathcal{K}^{n_0} g_k = \mathcal{K}^{m_0} g_k$.
2. **Decidability of the Koopman Halting Problem
   (`computablePred_koopmanHaltingProblem_of_isEquicontinuous`,
   `computablePred_koopmanHalting_of_isComputableOperator`)**:
   Folding the Neumann series over $(n_0, m_0)$ via `koopmanResolvent_eq_periodic_sum` expresses
   $g_a \cdot (\mu I - \mathcal{K})^{-1} g_b$ for rational $|\mu| > 1$ as an exact finite rational
   combination of `cantorObs` codes, whose vanishing is decided by `cantorObsIsZeroBool`. Hence
   `KoopmanHaltingProblem F cantorObs` is decidable (`ComputablePred`) under either
   `IsComputableSymbolicMap F` or `IsComputableOperator cantorObs (koopmanCLM F)`.
3. **Computability of cyclic subspace dimension (`computable_finrank_koopmanCyclicSpan`,
   `computable_finrank_cyclicSpan_of_isComputableOperator`,
   `computable_finrank_koopmanCyclicSpan_wordCylinder`,
   `computable_finrank_cyclicSpan_wordCylinder_of_isComputableOperator`)**:
   Evaluating the generating iterates $\{ \mathcal{K}^i g_k \mid i < m_0 \}$ at their joint prefix
   depth $\ell$ embeds `koopmanCyclicSpan F (cantorObs k)` injectively into $\mathbb{C}^{2^\ell}$,
   where `computable_finrank_span_toComplexVec_indexed` computes
   `Module.finrank ℂ (koopmanCyclicSpan F (cantorObs k))` as a total computable function of $k$.
4. **Intended-domain non-degenerate witnesses and sharpness benchmarks**:
   - `addOneModFourCantorMap`: reversible period-$4$ binary $2$-bit cyclic increment on
     `ℕ → Bool`, proved equicontinuous and computable, with computable cyclic dimensions, decidable
     Koopman Halting Problem, and an explicit cylinder indicator observable whose Koopman cyclic
     subspace has complex dimension $4$ (`finrank_koopmanCyclicSpan_addOneModFour_eq_four`).
   - `flipAtCantorMap k`: coordinate-flip systems enjoy computable cyclic dimensions and decidable
     Koopman Halting Problem.
   - `shiftCantorMap`: computable with recursively enumerable Koopman Halting Problem, yet neither
     equicontinuous nor generating finite-dimensional cyclic subspaces on cylinder indicators
     (`not_finiteDimensional_koopmanCyclicSpan_shiftCantorMap`), demonstrating sharpness of the
     equicontinuity hypothesis.

## Main declarations

- `Papers.arxiv_2510_05863.isPiecewiseConstant_cantorObs`,
  `Papers.arxiv_2510_05863.exists_computable_koopman_period`.
- `Papers.arxiv_2510_05863.computablePred_koopmanHaltingProblem_of_isEquicontinuous`,
  `Papers.arxiv_2510_05863.computablePred_koopmanHalting_of_isComputableOperator`.
- `Papers.arxiv_2510_05863.computable_finrank_koopmanCyclicSpan`,
  `Papers.arxiv_2510_05863.computable_finrank_cyclicSpan_of_isComputableOperator`,
  `Papers.arxiv_2510_05863.computable_finrank_koopmanCyclicSpan_wordCylinder`,
  `Papers.arxiv_2510_05863.computable_finrank_cyclicSpan_wordCylinder_of_isComputableOperator`.
- `Papers.arxiv_2510_05863.addOneModFourCantorMap`,
  `Papers.arxiv_2510_05863.bijective_addOneModFourCantorMap`,
  `Papers.arxiv_2510_05863.isEquicontinuousDyn_addOneModFourCantorMap`,
  `Papers.arxiv_2510_05863.isComputableSymbolicMap_addOneModFourCantorMap`,
  `Papers.arxiv_2510_05863.computable_finrank_koopmanCyclicSpan_addOneModFour`,
  `Papers.arxiv_2510_05863.computablePred_koopmanHaltingProblem_addOneModFour`,
  `Papers.arxiv_2510_05863.zeroZeroCantorObsCode`,
  `Papers.arxiv_2510_05863.finrank_koopmanCyclicSpan_addOneModFour_eq_four`.
- `Papers.arxiv_2510_05863.isEquicontinuousDyn_flipAtCantorMap`,
  `Papers.arxiv_2510_05863.computable_finrank_koopmanCyclicSpan_flipAt`,
  `Papers.arxiv_2510_05863.computablePred_koopmanHaltingProblem_flipAt`,
  `Papers.arxiv_2510_05863.not_isEquicontinuousDyn_shiftCantorMap`,
  `Papers.arxiv_2510_05863.not_finiteDimensional_koopmanCyclicSpan_shiftCantorMap`,
  `Papers.arxiv_2510_05863.rePred_and_not_isEquicontinuousDyn_shiftCantorMap`.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 4 (Theorem 2 Part 2 on
  computability of the Koopman cyclic span dimension and the Section 4 decidability consequence for
  the Koopman Halting Problem).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05863

open scoped Topology BigOperators
open Computability Weihrauch Filter Set Function

/-! ### 1. Piecewise constancy and computable Koopman periodicity detection -/

/-- Every Gaussian-rational Cantor observable `cantorObs k` is piecewise constant, depending only
on coordinates strictly below `cantorObsDepth k`. -/
theorem isPiecewiseConstant_cantorObs (k : ℕ) : IsPiecewiseConstant (cantorObs k) :=
  isPiecewiseConstant_iff.mpr ⟨cantorObsDepth k, fun _ _ h ↦ cantorObs_congr_of_lt_depth k h⟩

private def encNat {α : Type*} [Primcodable α] (a : α) : ℕ :=
  @Encodable.encode α Primcodable.toEncodable a

private def decNat (α : Type*) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (@Encodable.decode α Primcodable.toEncodable n).getD default

private lemma computable_encNat {α : Type*} [Primcodable α] : Computable (@encNat α _) :=
  Computable.encode

private lemma computable_decNat (α : Type*) [Primcodable α] [Inhabited α] :
    Computable (decNat α) :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const default)).to_comp

@[simp] private lemma decNat_encNat {α : Type*} [Primcodable α] [Inhabited α] (a : α) :
    decNat α (encNat a) = a := by
  simp [decNat, encNat]

attribute [irreducible] encNat decNat

private lemma computable_natPair : Computable₂ Nat.pair :=
  Primrec₂.natPair.to_comp

private def iterKoopCode (koopCode : ℕ → ℕ) (k n : ℕ) : ℕ :=
  koopCode^[n] k

private lemma computable_iterKoopCode {koopCode : ℕ → ℕ} (hcomp : Computable koopCode) :
    Computable₂ (iterKoopCode koopCode) := by
  have hrec : Computable fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) p.1 (fun _ acc ↦ koopCode acc) p.2 :=
    Computable.nat_rec Computable.snd Computable.fst
      (hcomp.comp (Computable.snd.comp Computable.snd)).to₂
  refine Computable₂.mk (hrec.of_eq fun p ↦ ?_)
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ) p.1 (fun _ acc ↦ koopCode acc) n = koopCode^[n] p.1 from
    this p.2
  intro n
  induction n with
  | zero => rfl
  | succ n ih => dsimp only; rw [ih, Function.iterate_succ_apply']

private lemma cantorObs_iterKoopCode {F : C(ℕ → Bool, ℕ → Bool)} {koopCode : ℕ → ℕ}
    (hspec : ∀ k : ℕ, cantorObs (koopCode k) = koopmanCLM F (cantorObs k)) (k n : ℕ) :
    cantorObs (iterKoopCode koopCode k n) = ((koopmanCLM F) ^ n) (cantorObs k) := by
  induction n with
  | zero => ext x; simp [iterKoopCode]
  | succ n ih =>
    dsimp only [iterKoopCode] at ih ⊢
    rw [Function.iterate_succ_apply', hspec, ih]
    ext x
    rw [koopmanCLM_apply, koopmanCLM_pow_apply, koopmanCLM_pow_apply, Function.iterate_succ_apply]

private lemma computable_nat_foldl_range {σ : Type*} [Primcodable σ]
    {len : ℕ → ℕ} {init : ℕ → σ} {step : ℕ → σ → ℕ → σ}
    (hlen : Computable len) (hinit : Computable init)
    (hstep : Computable fun p : ℕ × (ℕ × σ) ↦ step p.1 p.2.2 p.2.1) :
    Computable fun a : ℕ ↦ (List.range (len a)).foldl (step a) (init a) := by
  have hrec : Computable fun a : ℕ ↦
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) (len a) :=
    Computable.nat_rec hlen hinit hstep.to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) n =
        (List.range n).foldl (step a) (init a) from this (len a)
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]


section EquicontinuousPeriod

attribute [local instance] PiNat.metricSpace

/-- For any equicontinuous Type-2 computable symbolic map $F$ on Cantor space `ℕ → Bool`, there
exists a total computable function `period : ℕ → ℕ × ℕ` assigning to every observable index $k$ a
pair $(n_0, m_0)$ with $n_0 < m_0$ and $\mathcal{K}^{n_0} g_k = \mathcal{K}^{m_0} g_k$. -/
theorem exists_computable_koopman_period {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hF_comp : IsComputableSymbolicMap F) :
    ∃ period : ℕ → ℕ × ℕ, Computable period ∧
      ∀ k : ℕ, (period k).1 < (period k).2 ∧
        ((koopmanCLM F) ^ (period k).1) (cantorObs k) =
          ((koopmanCLM F) ^ (period k).2) (cantorObs k) := by
  obtain ⟨koopCode, hkoop_comp, hkoop_spec⟩ :=
    exists_computable_koopman_code_of_isComputableSymbolicMap hF_comp
  have hiter_comp := computable_iterKoopCode hkoop_comp
  let testBool : ℕ × ℕ → Bool := fun p ↦
    let nm := Nat.unpair p.2
    decide (nm.1 < nm.2) &&
      cantorObsEqBool (iterKoopCode koopCode p.1 nm.1) (iterKoopCode koopCode p.1 nm.2)
  have htest_comp : Computable testBool := by
    have hn : Computable fun p : ℕ × ℕ ↦ (Nat.unpair p.2).1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hm : Computable fun p : ℕ × ℕ ↦ (Nat.unpair p.2).2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    exact Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp hn hm)
      (computable_cantorObsEqBool.comp (hiter_comp.comp Computable.fst hn)
        (hiter_comp.comp Computable.fst hm))
  let optPair : ℕ → ℕ → Option (ℕ × ℕ) := fun k s ↦
    bif testBool (k, s) then some (Nat.unpair s) else none
  have hopt_comp : Computable₂ optPair :=
    Computable₂.mk (Computable.cond htest_comp
      (Computable.option_some.comp (Computable.unpair.comp Computable.snd))
      (Computable.const none))
  have hdom : ∀ k : ℕ, (Nat.rfindOpt (optPair k)).Dom := fun k ↦ by
    obtain ⟨n, m, hlt, heq⟩ :=
      exists_koopmanCLM_pow_eq_of_isEquicontinuous F hF_eq (cantorObs k)
        (isPiecewiseConstant_cantorObs k)
    have htb : testBool (k, Nat.pair n m) = true := by
      simp only [testBool, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq,
        cantorObsEqBool_eq_true_iff, cantorObs_iterKoopCode hkoop_spec]
      exact ⟨hlt, heq⟩
    exact Nat.rfindOpt_dom.mpr ⟨Nat.pair n m, (n, m), by simp [optPair, htb]⟩
  let period : ℕ → ℕ × ℕ := fun k ↦ (Nat.rfindOpt (optPair k)).get (hdom k)
  have hper_comp : Computable period :=
    (Partrec.rfindOpt hopt_comp).of_eq_tot fun k ↦ Part.get_mem (hdom k)
  refine ⟨period, hper_comp, fun k ↦ ?_⟩
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom k))
  have hper_eq : period k = (Nat.rfindOpt (optPair k)).get (hdom k) := rfl
  dsimp only [optPair] at hs hper_eq
  cases htb : testBool (k, s)
  · simp [htb] at hs
  · rw [htb, Bool.cond_true, Option.mem_some_iff] at hs
    rw [hper_eq, ← hs]
    simpa only [testBool, Bool.and_eq_true, decide_eq_true_eq, cantorObsEqBool_eq_true_iff,
      cantorObs_iterKoopCode hkoop_spec] using htb

/-! ### 2. Decidability of the Koopman Halting Problem -/

private def geomBlockCode (koopCode : ℕ → ℕ) (b start len : ℕ) (μ : ℚ) : ℕ :=
  (List.range len).foldl
    (fun acc r ↦ cantorAddCode acc
      (cantorRatSmulCode (μ⁻¹ ^ (start + r)) (iterKoopCode koopCode b (start + r))))
    cantorZeroCode

private lemma computable_geomBlockCodeNat {koopCode : ℕ → ℕ} (hkoop_comp : Computable koopCode) :
    Computable fun c : ℕ ↦
      geomBlockCode koopCode c.unpair.1.unpair.1 c.unpair.1.unpair.2
        c.unpair.2.unpair.1 (decNat ℚ c.unpair.2.unpair.2) := by
  have hiter_comp := computable_iterKoopCode hkoop_comp
  have hc1 : Computable fun r : ℕ × (ℕ × ℕ) ↦ r.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hc2 : Computable fun r : ℕ × (ℕ × ℕ) ↦ r.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.fst)
  have hb : Computable fun r : ℕ × (ℕ × ℕ) ↦ r.1.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hc1)
  have hidx : Computable fun r : ℕ × (ℕ × ℕ) ↦ r.1.unpair.1.unpair.2 + r.2.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp (Computable.unpair.comp hc1))
      (Computable.fst.comp Computable.snd)
  have hμinv : Computable fun r : ℕ × (ℕ × ℕ) ↦ (decNat ℚ r.1.unpair.2.unpair.2)⁻¹ :=
    computable_rat_inv.comp
      ((computable_decNat ℚ).comp (Computable.snd.comp (Computable.unpair.comp hc2)))
  have hstep : Computable fun r : ℕ × (ℕ × ℕ) ↦
      cantorAddCode r.2.2
        (cantorRatSmulCode ((decNat ℚ r.1.unpair.2.unpair.2)⁻¹ ^
          (r.1.unpair.1.unpair.2 + r.2.1))
          (iterKoopCode koopCode r.1.unpair.1.unpair.1 (r.1.unpair.1.unpair.2 + r.2.1))) :=
    computable_cantorAddCode.comp (Computable.snd.comp Computable.snd)
      (computable_cantorRatSmulCode.comp (computable_rat_pow.comp hμinv hidx)
        (hiter_comp.comp hb hidx))
  exact computable_nat_foldl_range
    (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
    (Computable.const cantorZeroCode) hstep

private lemma cantorObs_geomBlockCode {F : C(ℕ → Bool, ℕ → Bool)} {koopCode : ℕ → ℕ}
    (hkoop_spec : ∀ k : ℕ, cantorObs (koopCode k) = koopmanCLM F (cantorObs k))
    (b start len : ℕ) (μ : ℚ) :
    cantorObs (geomBlockCode koopCode b start len μ) =
      ∑ r ∈ Finset.range len,
        (((μ : ℝ) : ℂ)⁻¹) ^ (start + r) • ((koopmanCLM F) ^ (start + r)) (cantorObs b) := by
  dsimp only [geomBlockCode]
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      cantorObs_cantorAddCode, cantorObs_cantorRatSmulCode, ih,
      cantorObs_iterKoopCode hkoop_spec, Finset.sum_range_succ]
    push_cast; rfl

/-- For any equicontinuous Type-2 computable symbolic dynamical system $F$ on Cantor space
`ℕ → Bool`, the Koopman Halting Problem `KoopmanHaltingProblem F cantorObs` is decidable
(`ComputablePred`). -/
theorem computablePred_koopmanHaltingProblem_of_isEquicontinuous {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hF_comp : IsComputableSymbolicMap F) :
    ComputablePred (KoopmanHaltingProblem F cantorObs) := by
  obtain ⟨koopCode, hkoop_comp, hkoop_spec⟩ :=
    exists_computable_koopman_code_of_isComputableSymbolicMap hF_comp
  obtain ⟨period, hper_comp, hper_spec⟩ := exists_computable_koopman_period hF_eq hF_comp
  obtain ⟨ltBool, hltBool_comp, hltBool_spec⟩ :=
    ComputablePred.computable_iff.mp computablePred_rat_lt
  have hltBool_iff : ∀ p : ℚ × ℚ, ltBool p = true ↔ p.1 < p.2 := fun p ↦ by
    have hp := congrFun hltBool_spec p; exact ⟨fun h ↦ hp ▸ h, fun h ↦ hp.symm ▸ h⟩
  have hblock_comp := computable_geomBlockCodeNat hkoop_comp
  let prodFromNat : ℕ → ℕ := fun c ↦
    let a := c.unpair.1.unpair.1
    let b := c.unpair.1.unpair.2
    let μ := decNat ℚ c.unpair.2
    let nm := period b
    let p := nm.2 - nm.1
    let s1 := geomBlockCode koopCode b 0 nm.1 μ
    let s2 := geomBlockCode koopCode b nm.1 p μ
    cantorMulCode a
      (cantorRatSmulCode μ⁻¹ (cantorAddCode s1 (cantorRatSmulCode (1 - μ⁻¹ ^ p)⁻¹ s2)))
  have hprod_nat_comp : Computable prodFromNat := by
    have ha : Computable fun c : ℕ ↦ c.unpair.1.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
    have hb : Computable fun c : ℕ ↦ c.unpair.1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))
    have hμc : Computable fun c : ℕ ↦ c.unpair.2 := Computable.snd.comp Computable.unpair
    have hμ : Computable fun c : ℕ ↦ decNat ℚ c.unpair.2 := (computable_decNat ℚ).comp hμc
    have hnm := hper_comp.comp hb
    have hn0 : Computable fun c : ℕ ↦ (period c.unpair.1.unpair.2).1 := Computable.fst.comp hnm
    have hp : Computable fun c : ℕ ↦
        (period c.unpair.1.unpair.2).2 - (period c.unpair.1.unpair.2).1 :=
      Primrec.nat_sub.to_comp.comp (Computable.snd.comp hnm) hn0
    have hs1 : Computable fun c : ℕ ↦
        geomBlockCode koopCode c.unpair.1.unpair.2 0
          (period c.unpair.1.unpair.2).1 (decNat ℚ c.unpair.2) :=
      (hblock_comp.comp (computable_natPair.comp
        (computable_natPair.comp hb (Computable.const (0 : ℕ)))
        (computable_natPair.comp hn0 hμc))).of_eq fun _ ↦ by
          simp only [Nat.unpair_pair]
    have hs2 : Computable fun c : ℕ ↦
        geomBlockCode koopCode c.unpair.1.unpair.2 (period c.unpair.1.unpair.2).1
          ((period c.unpair.1.unpair.2).2 - (period c.unpair.1.unpair.2).1)
          (decNat ℚ c.unpair.2) :=
      (hblock_comp.comp (computable_natPair.comp (computable_natPair.comp hb hn0)
        (computable_natPair.comp hp hμc))).of_eq fun _ ↦ by
          simp only [Nat.unpair_pair]
    have hμinv := computable_rat_inv.comp hμ
    have hfac := computable_rat_inv.comp (computable_rat_sub.comp (Computable.const (1 : ℚ))
      (computable_rat_pow.comp hμinv hp))
    exact (computable_cantorMulCode.comp ha (computable_cantorRatSmulCode.comp hμinv
      (computable_cantorAddCode.comp hs1 (computable_cantorRatSmulCode.comp hfac hs2)))).of_eq
      fun _ ↦ rfl
  let packInput : (ℕ × ℕ) × ℚ → ℕ := fun q ↦
    Nat.pair (Nat.pair q.1.1 q.1.2) (encNat q.2)
  have hpack_comp : Computable packInput :=
    computable_natPair.comp
      (computable_natPair.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
      (computable_encNat.comp Computable.snd)
  let decider : (ℕ × ℕ) × ℚ → Bool := fun q ↦
    ltBool (1, |q.2|) && !cantorObsIsZeroBool (prodFromNat (packInput q))
  have hdec_comp : Computable decider :=
    Primrec.and.to_comp.comp
      (hltBool_comp.comp (Computable.pair (Computable.const (1 : ℚ))
        (computable_rat_abs.comp Computable.snd)))
      (Primrec.not.to_comp.comp (computable_cantorObsIsZeroBool.comp
        (hprod_nat_comp.comp hpack_comp)))
  refine ComputablePred.computable_iff.mpr ⟨decider, hdec_comp, funext fun ⟨⟨a, b⟩, μ⟩ ↦ propext ?_⟩
  rw [koopmanHaltingProblem_iff]
  have hdec_iff : decider ((a, b), μ) = true ↔
      (1 : ℚ) < |μ| ∧ cantorObs (prodFromNat (packInput ((a, b), μ))) ≠ 0 := by
    simp [decider, Bool.and_eq_true, ← Bool.not_eq_true, hltBool_iff]
  rw [hdec_iff, show ((1 : ℚ) < |μ|) ↔ (1 : ℝ) < |(μ : ℝ)| by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_one, Rat.cast_abs]]
  refine and_congr_right fun hμ ↦ ?_
  have hμ_norm : 1 < ‖((μ : ℝ) : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hlt, heq⟩ := hper_spec b
  have hprod_eq : cantorObs (prodFromNat (packInput ((a, b), μ))) =
      cantorObs a * koopmanResolvent F ((μ : ℝ) : ℂ) (cantorObs b) := by
    dsimp only [prodFromNat, packInput]
    simp only [Nat.unpair_pair, decNat_encNat]
    rw [cantorObs_cantorMulCode, cantorObs_cantorRatSmulCode, cantorObs_cantorAddCode,
      cantorObs_cantorRatSmulCode, cantorObs_geomBlockCode hkoop_spec,
      cantorObs_geomBlockCode hkoop_spec,
      koopmanResolvent_eq_periodic_sum F hμ_norm (cantorObs b) hlt heq]
    simp only [zero_add]; push_cast; rfl
  rw [hprod_eq]


/-- For any equicontinuous continuous map $F$ on Cantor space `ℕ → Bool` whose Koopman operator is
computable (`IsComputableOperator cantorObs (koopmanCLM F)`), the Koopman Halting Problem
`KoopmanHaltingProblem F cantorObs` is decidable (`ComputablePred`). -/
theorem computablePred_koopmanHalting_of_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hK : IsComputableOperator cantorObs (koopmanCLM F)) :
    ComputablePred (KoopmanHaltingProblem F cantorObs) :=
  computablePred_koopmanHaltingProblem_of_isEquicontinuous hF_eq
    (isComputableSymbolicMap_of_isComputableOperator hK)

end EquicontinuousPeriod

/-! ### 3. Computability of the Koopman cyclic-subspace dimension -/

section CyclicDimension

private noncomputable def evalPrefixLM (ℓ : ℕ) : C(ℕ → Bool, ℂ) →ₗ[ℂ] (Fin (2 ^ ℓ) → ℂ) where
  toFun f j := f (streamOfPrefixIndex ℓ j.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def depthSubmodule (ℓ : ℕ) : Submodule ℂ C(ℕ → Bool, ℂ) where
  carrier := {f | ∀ x y : ℕ → Bool, prefixIndex ℓ x = prefixIndex ℓ y → f x = f y}
  add_mem' hf hg x y hxy := by simp [hf x y hxy, hg x y hxy]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hf x y hxy := by simp [hf x y hxy]

private lemma cantorObs_mem_depthSubmodule {c ℓ : ℕ} (hd : cantorObsDepth c ≤ ℓ) :
    cantorObs c ∈ depthSubmodule ℓ := fun x y hxy ↦ by
  rw [cantorObs_eq_evalAtLevel hd x, cantorObs_eq_evalAtLevel hd y, hxy]

private def obsRowVec (c ℓ : ℕ) : List (ℚ × ℚ) :=
  (List.range (2 ^ ℓ)).map (cantorObsEvalAtLevel c ℓ)

private lemma evalPrefixLM_cantorObs {c ℓ : ℕ} (hd : cantorObsDepth c ≤ ℓ) :
    evalPrefixLM ℓ (cantorObs c) = toComplexVec (2 ^ ℓ) (obsRowVec c ℓ) := by
  funext j
  dsimp only [evalPrefixLM, LinearMap.coe_mk, AddHom.coe_mk, obsRowVec]
  rw [toComplexVec_apply, cantorObs_streamOfPrefixIndex hd j.isLt,
    List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]

private lemma computable_obsRowVec : Computable₂ obsRowVec := by
  have hpow : Primrec fun p : ℕ × ℕ ↦ 2 ^ p.2 :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.snd
  have hrange := (Primrec.list_range.comp hpow).to_comp
  exact Computable₂.mk (Computable.list_map hrange computable_cantorObsEvalAtLevel.to₂)

private lemma le_foldl_max_nat {l : List ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i ∈ l) (init : ℕ) :
    f i ≤ l.foldl (fun acc j ↦ max acc (f j)) init := by
  have hinit_le : ∀ (m : List ℕ) (z : ℕ), z ≤ m.foldl (fun acc j ↦ max acc (f j)) z := by
    intro m
    induction m with
    | nil => intro z; exact le_rfl
    | cons a m ih => intro z; exact (le_max_left z (f a)).trans (ih _)
  induction l generalizing init with
  | nil => cases hi
  | cons a l ih =>
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact (le_max_right init (f i)).trans (hinit_le l _)
    · exact ih hmem _

attribute [local instance] PiNat.metricSpace

/-- For any equicontinuous Type-2 computable symbolic dynamical system $F$ on Cantor space
`ℕ → Bool`, the dimension sequence `k ↦ Module.finrank ℂ (koopmanCyclicSpan F (cantorObs k))` is
computable. -/
theorem computable_finrank_koopmanCyclicSpan {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hF_comp : IsComputableSymbolicMap F) :
    Computable fun k : ℕ ↦ Module.finrank ℂ (koopmanCyclicSpan F (cantorObs k)) := by
  obtain ⟨koopCode, hkoop_comp, hkoop_spec⟩ :=
    exists_computable_koopman_code_of_isComputableSymbolicMap hF_comp
  obtain ⟨period, hper_comp, hper_spec⟩ := exists_computable_koopman_period hF_eq hF_comp
  have hiter_comp := computable_iterKoopCode hkoop_comp
  let jointDepth : ℕ → ℕ := fun k ↦
    (List.range (period k).2).foldl
      (fun acc i ↦ max acc (cantorObsDepth (iterKoopCode koopCode k i))) 0
  have hdepth_comp : Computable jointDepth := by
    have hm0 : Computable fun k : ℕ ↦ (period k).2 := Computable.snd.comp hper_comp
    have hstep : Computable fun r : ℕ × (ℕ × ℕ) ↦
        max r.2.2 (cantorObsDepth (iterKoopCode koopCode r.1 r.2.1)) :=
      Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (computable_cantorObsDepth.comp
          (hiter_comp.comp Computable.fst (Computable.fst.comp Computable.snd)))
    exact computable_nat_foldl_range hm0 (Computable.const (0 : ℕ)) hstep
  let vecFn : ℕ → ℕ → List (ℚ × ℚ) := fun k i ↦
    obsRowVec (iterKoopCode koopCode k i) (jointDepth k)
  have hvecFn : Computable₂ vecFn :=
    Computable₂.mk (computable_obsRowVec.comp
      (hiter_comp.comp Computable.fst Computable.snd)
      (hdepth_comp.comp Computable.fst))
  have hpow : Computable fun k : ℕ ↦ 2 ^ jointDepth k :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp.comp (Computable.const (2 : ℕ)) hdepth_comp
  have hdim_comp := computable_finrank_span_toComplexVec_indexed
    hpow (Computable.snd.comp hper_comp) hvecFn
  refine hdim_comp.of_eq fun k ↦ ?_
  obtain ⟨hlt, heq⟩ := hper_spec k
  set m₀ := (period k).2
  set ℓ := jointDepth k
  have hd_le : ∀ i < m₀, cantorObsDepth (iterKoopCode koopCode k i) ≤ ℓ := fun i hi ↦ by
    dsimp only [ℓ, jointDepth]
    exact le_foldl_max_nat (f := fun j ↦ cantorObsDepth (iterKoopCode koopCode k j))
      (List.mem_range.mpr hi) 0
  have hspan_eq : koopmanCyclicSpan F (cantorObs k) =
      Submodule.span ℂ
        ((fun i : Fin m₀ ↦ cantorObs (iterKoopCode koopCode k i.val)) '' Set.univ) := by
    rw [koopmanCyclicSpan_eq_span_range_of_pow_eq F (cantorObs k) hlt heq]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_univ, true_and, cantorObs_iterKoopCode hkoop_spec]
  have hsub_depth : koopmanCyclicSpan F (cantorObs k) ≤ depthSubmodule ℓ := by
    rw [hspan_eq]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, _, rfl⟩; exact cantorObs_mem_depthSubmodule (hd_le i.val i.isLt)
  let S := koopmanCyclicSpan F (cantorObs k)
  let resLM : S →ₗ[ℂ] (Fin (2 ^ ℓ) → ℂ) := (evalPrefixLM ℓ).domRestrict S
  have hinj : Injective resLM := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf; rw [LinearMap.mem_ker] at hf
    apply Subtype.ext; ext x
    let j : Fin (2 ^ ℓ) := ⟨prefixIndex ℓ x, prefixIndex_lt_two_pow ℓ x⟩
    rw [hsub_depth f.2 x (streamOfPrefixIndex ℓ j.val)
      (prefixIndex_streamOfPrefixIndex j.isLt).symm]
    exact congrFun hf j
  have hrange_res : LinearMap.range resLM = S.map (evalPrefixLM ℓ) := by ext w; simp [resLM]
  have hmap_eq : S.map (evalPrefixLM ℓ) =
      Submodule.span ℂ ((toComplexVec (2 ^ ℓ)) '' {v | v ∈ (List.range m₀).map (vecFn k)}) := by
    change (koopmanCyclicSpan F (cantorObs k)).map (evalPrefixLM ℓ) = _
    rw [hspan_eq, Submodule.map_span]; congr 1; ext w
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, vecFn, List.mem_map,
      List.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [evalPrefixLM_cantorObs (hd_le i.val i.isLt)]
      exact ⟨obsRowVec (iterKoopCode koopCode k i.val) ℓ, ⟨i.val, i.isLt, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨cantorObs (iterKoopCode koopCode k i), ⟨⟨i, hi⟩, rfl⟩,
        evalPrefixLM_cantorObs (hd_le i hi)⟩
  rw [← hmap_eq, ← hrange_res, ← (LinearEquiv.ofInjective resLM hinj).finrank_eq]

/-- For any equicontinuous continuous map $F$ on Cantor space `ℕ → Bool` whose Koopman operator is
computable (`IsComputableOperator cantorObs (koopmanCLM F)`), the cyclic-subspace dimension
sequence `k ↦ Module.finrank ℂ (koopmanCyclicSpan F (cantorObs k))` is computable. -/
theorem computable_finrank_cyclicSpan_of_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hK : IsComputableOperator cantorObs (koopmanCLM F)) :
    Computable fun k : ℕ ↦ Module.finrank ℂ (koopmanCyclicSpan F (cantorObs k)) :=
  computable_finrank_koopmanCyclicSpan hF_eq (isComputableSymbolicMap_of_isComputableOperator hK)

private def wordCylinderObsCode (w : List Bool) : ℕ :=
  encodeCantorObs w.length
    ((List.range (2 ^ w.length)).map fun j ↦
      bif decide (j = wordPrefixIndex w) then (1, 0) else 0)

private lemma primrec_wordCylinderObsCode : Primrec wordCylinderObsCode := by
  have hpow : Primrec fun w : List Bool ↦ 2 ^ w.length :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.list_length
  have hcell : Primrec fun p : List Bool × ℕ ↦
      bif decide (p.2 = wordPrefixIndex p.1) then ((1, 0) : ℚ × ℚ) else 0 :=
    Primrec.cond
      (Primrec.eq.decide.comp Primrec.snd (primrec_wordPrefixIndex.comp Primrec.fst))
      (Primrec.const ((1, 0) : ℚ × ℚ)) (Primrec.const (0 : ℚ × ℚ))
  exact (primrec_encodeCantorObs.comp Primrec.list_length
    (Primrec.list_map (Primrec.list_range.comp hpow) hcell.to₂)).of_eq fun _ ↦ rfl

private lemma cantorObs_wordCylinderObsCode (w : List Bool) :
    cantorObs (wordCylinderObsCode w) = clopenIndicator (PiNat.isClopen_wordCylinder w) := by
  ext y
  have hj : prefixIndex w.length y < 2 ^ w.length := prefixIndex_lt_two_pow w.length y
  dsimp only [wordCylinderObsCode]
  rw [cantorObs_encodeCantorObs_apply, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_map, List.getElem_range]
  by_cases hy : y ∈ PiNat.wordCylinder w
  · simp [mem_wordCylinder_iff_prefixIndex_eq.mp hy, clopenIndicator_of_mem _ hy]
  · simp [mt mem_wordCylinder_iff_prefixIndex_eq.mpr hy, clopenIndicator_of_notMem _ hy]

/-- For any equicontinuous Type-2 computable symbolic dynamical system $F$ on Cantor space
`ℕ → Bool`, the map sending a finite binary word $w$ to the complex dimension of the Koopman cyclic
subspace generated by the cylinder indicator $\chi_{\mathrm{wordCylinder}\,w}$ is computable. -/
theorem computable_finrank_koopmanCyclicSpan_wordCylinder {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hF_comp : IsComputableSymbolicMap F) :
    Computable fun w : List Bool ↦
      Module.finrank ℂ (koopmanCyclicSpan F (clopenIndicator (PiNat.isClopen_wordCylinder w))) :=
  ((computable_finrank_koopmanCyclicSpan hF_eq hF_comp).comp
    primrec_wordCylinderObsCode.to_comp).of_eq fun w ↦ by rw [cantorObs_wordCylinderObsCode]


/-- For any equicontinuous continuous map $F$ on Cantor space `ℕ → Bool` whose Koopman operator is
computable (`IsComputableOperator cantorObs (koopmanCLM F)`), the map sending a finite binary word
$w$ to `Module.finrank ℂ (koopmanCyclicSpan F (clopenIndicator (PiNat.isClopen_wordCylinder w)))`
is computable. -/
theorem computable_finrank_cyclicSpan_wordCylinder_of_isComputableOperator
    {F : C(ℕ → Bool, ℕ → Bool)}
    (hF_eq : IsEquicontinuousDyn (F : (ℕ → Bool) → (ℕ → Bool)))
    (hK : IsComputableOperator cantorObs (koopmanCLM F)) :
    Computable fun w : List Bool ↦
      Module.finrank ℂ (koopmanCyclicSpan F (clopenIndicator (PiNat.isClopen_wordCylinder w))) :=
  computable_finrank_koopmanCyclicSpan_wordCylinder hF_eq
    (isComputableSymbolicMap_of_isComputableOperator hK)

end CyclicDimension

/-! ### 4. Intended-domain witnesses and non-equicontinuous contrast benchmarks -/

section ConcreteWitnesses

/-- Explicit reversible period-$4$ continuous map on Cantor space `ℕ → Bool` incrementing the
initial $2$-bit binary integer $(x_0, x_1)$ modulo $4$ while leaving coordinates $\ge 2$
unchanged: $(0, 0) \mapsto (1, 0) \mapsto (0, 1) \mapsto (1, 1) \mapsto (0, 0)$. -/
def addOneModFourCantorMap : C(ℕ → Bool, ℕ → Bool) where
  toFun x n :=
    match n with
    | 0 => !(x 0)
    | 1 => bne (x 0) (x 1)
    | m + 2 => x (m + 2)
  continuous_toFun := by
    refine continuous_pi fun n ↦ ?_
    match n with
    | 0 => exact continuous_of_discreteTopology.comp (continuous_apply 0)
    | 1 =>
      refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ Bool) x 2).mem_nhds
        (PiNat.self_mem_cylinder x 2)] with y hy
      have h0 := PiNat.mem_cylinder_iff.mp hy 0 (by omega)
      have h1 := PiNat.mem_cylinder_iff.mp hy 1 (by omega)
      simp [h0, h1]
    | m + 2 => exact continuous_apply (m + 2)

/-- Definitional formula for `addOneModFourCantorMap`. -/
theorem addOneModFourCantorMap_def (x : ℕ → Bool) (n : ℕ) :
    addOneModFourCantorMap x n =
      match n with
      | 0 => !(x 0)
      | 1 => bne (x 0) (x 1)
      | m + 2 => x (m + 2) := by rfl

/-- Coordinate $0$ of `addOneModFourCantorMap x` negates $x_0$. -/
@[simp, grind =] theorem addOneModFourCantorMap_apply_zero (x : ℕ → Bool) :
    addOneModFourCantorMap x 0 = !(x 0) := by rfl

/-- Coordinate $1$ of `addOneModFourCantorMap x` is the exclusive-or `bne (x 0) (x 1)`. -/
@[simp, grind =] theorem addOneModFourCantorMap_apply_one (x : ℕ → Bool) :
    addOneModFourCantorMap x 1 = bne (x 0) (x 1) := by rfl

/-- Coordinates $\ge 2$ are left unchanged by `addOneModFourCantorMap`. -/
@[simp, grind =] theorem addOneModFourCantorMap_apply_add_two (x : ℕ → Bool) (m : ℕ) :
    addOneModFourCantorMap x (m + 2) = x (m + 2) := by rfl

/-- Fourfold iteration of `addOneModFourCantorMap` equals the identity on `ℕ → Bool`. -/
@[simp, grind =] theorem addOneModFourCantorMap_iterate_four (x : ℕ → Bool) :
    (addOneModFourCantorMap : (ℕ → Bool) → (ℕ → Bool))^[4] x = x := by
  ext n
  match n with
  | 0 => simp [Function.iterate_succ_apply']
  | 1 =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      addOneModFourCantorMap_apply_zero, addOneModFourCantorMap_apply_one]
    cases x 0 <;> cases x 1 <;> rfl
  | m + 2 => rfl

/-- `addOneModFourCantorMap` is a reversible (bijective) symbolic dynamical system on `ℕ → Bool`. -/
theorem bijective_addOneModFourCantorMap :
    Bijective (addOneModFourCantorMap : (ℕ → Bool) → (ℕ → Bool)) := by
  let F : (ℕ → Bool) → (ℕ → Bool) := addOneModFourCantorMap
  have hleft : LeftInverse (F^[3]) F := fun x ↦ by
    simpa [F, Function.iterate_succ_apply] using addOneModFourCantorMap_iterate_four x
  have hright : RightInverse (F^[3]) F := fun x ↦ by
    simpa [F, Function.iterate_succ_apply'] using addOneModFourCantorMap_iterate_four x
  exact ⟨hleft.injective, hright.surjective⟩

attribute [local instance] PiNat.metricSpace

/-- `addOneModFourCantorMap` is an equicontinuous dynamical system on Cantor space `ℕ → Bool`. -/
theorem isEquicontinuousDyn_addOneModFourCantorMap :
    IsEquicontinuousDyn (addOneModFourCantorMap : (ℕ → Bool) → (ℕ → Bool)) := by
  rw [isEquicontinuousDyn_cantor_iff]
  intro ℓ
  refine ⟨max ℓ 2, fun x y hxy n ↦ ?_⟩
  suffices ∀ j < max ℓ 2,
      ((addOneModFourCantorMap : (ℕ → Bool) → (ℕ → Bool))^[n] x) j =
        ((addOneModFourCantorMap : (ℕ → Bool) → (ℕ → Bool))^[n] y) j from
    fun i hi ↦ this i (lt_of_lt_of_le hi (le_max_left ℓ 2))
  induction n with
  | zero => exact fun j hj ↦ hxy j hj
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    match j with
    | 0 =>
      rw [addOneModFourCantorMap_apply_zero, addOneModFourCantorMap_apply_zero,
        ih 0 (lt_of_lt_of_le (by omega) (le_max_right ℓ 2))]
    | 1 =>
      rw [addOneModFourCantorMap_apply_one, addOneModFourCantorMap_apply_one,
        ih 0 (lt_of_lt_of_le (by omega) (le_max_right ℓ 2)),
        ih 1 (lt_of_lt_of_le (by omega) (le_max_right ℓ 2))]
    | m + 2 =>
      rw [addOneModFourCantorMap_apply_add_two, addOneModFourCantorMap_apply_add_two, ih (m + 2) hj]

/-- `addOneModFourCantorMap` is Type-2 computable (`IsComputableSymbolicMap`). -/
theorem isComputableSymbolicMap_addOneModFourCantorMap :
    IsComputableSymbolicMap addOneModFourCantorMap := by
  let M : List Bool → List Bool := fun w ↦
    if w.length < 2 then []
    else (!(w.getD 0 false)) :: bne (w.getD 0 false) (w.getD 1 false) :: w.tail.tail
  have hprim : Primrec M := by
    have h0 : Primrec fun w : List Bool ↦ w.getD 0 false :=
      (Primrec.list_getD false).comp Primrec.id (Primrec.const 0)
    have h1 : Primrec fun w : List Bool ↦ w.getD 1 false :=
      (Primrec.list_getD false).comp Primrec.id (Primrec.const 1)
    have hbne : Primrec fun w : List Bool ↦ bne (w.getD 0 false) (w.getD 1 false) :=
      (Primrec.not.comp (Primrec.beq.comp h0 h1)).of_eq fun w ↦ by
        cases w.getD 0 false <;> cases w.getD 1 false <;> rfl
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const []) (Primrec.list_cons.comp (Primrec.not.comp h0)
        (Primrec.list_cons.comp hbne (Primrec.list_tail.comp Primrec.list_tail)))
  have hM_cons₂ : ∀ b₀ b₁ : Bool, ∀ rest : List Bool,
      M (b₀ :: b₁ :: rest) = (!b₀) :: bne b₀ b₁ :: rest := fun _ _ _ ↦ by simp [M]
  have hmono : IsPrefixMonotone M := by
    rw [isPrefixMonotone_iff]
    intro u v huv
    rcases u with _ | ⟨b₀, _ | ⟨b₁, u'⟩⟩
    · simp [M]
    · simp [M]
    · rcases v with _ | ⟨c₀, _ | ⟨c₁, v'⟩⟩
      · cases List.eq_nil_of_prefix_nil huv
      · have hlen := huv.length_le; simp at hlen
      · obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp huv
        obtain ⟨rfl, hrest⟩ := List.cons_prefix_cons.mp htail
        rw [hM_cons₂, hM_cons₂]
        exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hrest⟩⟩
  have hM_pfx : ∀ (x : ℕ → Bool) (m : ℕ),
      M (prefixWord x (m + 2)) =
        (!(x 0)) :: bne (x 0) (x 1) :: (prefixWord x (m + 2)).tail.tail := fun x m ↦ by
    have hnot : ¬ ((prefixWord x (m + 2)).length < 2) := by rw [length_prefixWord]; omega
    have hg0 : (prefixWord x (m + 2)).getD 0 false = x 0 := by
      rw [List.getD_eq_getElem _ _ (by simp), getElem_prefixWord]
    have hg1 : (prefixWord x (m + 2)).getD 1 false = x 1 := by
      rw [List.getD_eq_getElem _ _ (by simp), getElem_prefixWord]
    dsimp only [M]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hg0, hg1]
  rw [isComputableSymbolicMap_iff]
  refine ⟨M, hprim.to_comp, hmono, fun x ↦ hmono.mem_evalWordMachine_iff.mpr ⟨?_, ?_⟩⟩
  · intro m
    refine ⟨m + 2, ?_⟩
    rw [hM_pfx, List.length_cons, List.length_cons, List.length_tail, List.length_tail,
      length_prefixWord]
    omega
  · intro d
    rcases d with _ | _ | m
    · simp [M]
    · simp [M]
    · refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
      rw [List.getElem_of_eq (hM_pfx x m) hi]
      match i with
      | 0 => rfl
      | 1 => rfl
      | r + 2 =>
        rw [addOneModFourCantorMap_apply_add_two, List.getElem_cons_succ, List.getElem_cons_succ,
          List.getElem_tail, List.getElem_tail, getElem_prefixWord]

/-- The cyclic Koopman subspace dimension sequence of `addOneModFourCantorMap` is computable. -/
theorem computable_finrank_koopmanCyclicSpan_addOneModFour :
    Computable fun k : ℕ ↦
      Module.finrank ℂ (koopmanCyclicSpan addOneModFourCantorMap (cantorObs k)) :=
  computable_finrank_koopmanCyclicSpan isEquicontinuousDyn_addOneModFourCantorMap
    isComputableSymbolicMap_addOneModFourCantorMap

/-- The Koopman Halting Problem of `addOneModFourCantorMap` with respect to `cantorObs` is
decidable (`ComputablePred`). -/
theorem computablePred_koopmanHaltingProblem_addOneModFour :
    ComputablePred (KoopmanHaltingProblem addOneModFourCantorMap cantorObs) :=
  computablePred_koopmanHaltingProblem_of_isEquicontinuous
    isEquicontinuousDyn_addOneModFourCantorMap isComputableSymbolicMap_addOneModFourCantorMap

/-- Observable code in `cantorObs` for the indicator of the $2$-bit cylinder `[false, false]`. -/
def zeroZeroCantorObsCode : ℕ :=
  encodeCantorObs 2 [(1, 0), 0, 0, 0]

/-- Definitional formula for `zeroZeroCantorObsCode`. -/
theorem zeroZeroCantorObsCode_def :
    zeroZeroCantorObsCode = encodeCantorObs 2 [(1, 0), 0, 0, 0] := by rfl

private lemma cantorObs_zeroZeroCantorObsCode_apply (x : ℕ → Bool) :
    cantorObs zeroZeroCantorObsCode x =
      if x 0 = false ∧ x 1 = false then 1 else 0 := by
  rw [zeroZeroCantorObsCode_def, cantorObs_encodeCantorObs_apply,
    show (2 : ℕ) = 0 + 1 + 1 from rfl, prefixIndex_succ, prefixIndex_succ, prefixIndex_zero]
  cases x 0 <;> cases x 1 <;> simp

/-- Under `addOneModFourCantorMap`, the observable `cantorObs zeroZeroCantorObsCode` generates a
genuine $4$-dimensional Koopman cyclic subspace (`Module.finrank ℂ = 4`). -/
theorem finrank_koopmanCyclicSpan_addOneModFour_eq_four :
    Module.finrank ℂ
      (koopmanCyclicSpan addOneModFourCantorMap (cantorObs zeroZeroCantorObsCode)) = 4 := by
  let F := addOneModFourCantorMap
  let g := cantorObs zeroZeroCantorObsCode
  have hpow4 : ((koopmanCLM F) ^ 4) g = ((koopmanCLM F) ^ 0) g := by
    ext x
    rw [koopmanCLM_pow_apply, koopmanCLM_pow_apply, addOneModFourCantorMap_iterate_four,
      Function.iterate_zero_apply]
  rw [koopmanCyclicSpan_eq_span_range_of_pow_eq F g (by decide : 0 < 4) hpow4.symm, Set.image_univ]
  let pt : Fin 4 → (ℕ → Bool)
    | ⟨0, _⟩ => streamOfPrefixIndex 2 0
    | ⟨1, _⟩ => streamOfPrefixIndex 2 3
    | ⟨2, _⟩ => streamOfPrefixIndex 2 1
    | ⟨3, _⟩ => streamOfPrefixIndex 2 2
  have heval : ∀ i j : Fin 4,
      (((koopmanCLM F) ^ j.val) g) (pt i) = if j = i then 1 else 0 := by
    intro i j
    rw [koopmanCLM_pow_apply]
    fin_cases i <;> fin_cases j <;>
      simp [F, g, pt, Function.iterate_succ_apply', cantorObs_zeroZeroCantorObsCode_apply,
        streamOfPrefixIndex_def]
  have hli : LinearIndependent ℂ (fun k : Fin 4 ↦ ((koopmanCLM F) ^ k.val) g) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    have hpt := congrArg (fun f : C(ℕ → Bool, ℂ) ↦ f (pt i)) hsum
    simp only [ContinuousMap.coe_sum, ContinuousMap.zero_apply, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, heval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpt
    exact hpt
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Every coordinate-flip map `flipAtCantorMap k` on Cantor space `ℕ → Bool` is equicontinuous. -/
theorem isEquicontinuousDyn_flipAtCantorMap (k : ℕ) :
    IsEquicontinuousDyn (flipAtCantorMap k : (ℕ → Bool) → (ℕ → Bool)) :=
  funext (flipAtCantorMap_def k) ▸ isEquicontinuousDyn_flipAt k

/-- For every coordinate-flip map `flipAtCantorMap k`, the Koopman cyclic-subspace dimension
sequence on `cantorObs` is computable. -/
theorem computable_finrank_koopmanCyclicSpan_flipAt (k : ℕ) :
    Computable fun j : ℕ ↦ Module.finrank ℂ (koopmanCyclicSpan (flipAtCantorMap k) (cantorObs j)) :=
  computable_finrank_koopmanCyclicSpan (isEquicontinuousDyn_flipAtCantorMap k)
    (isComputableSymbolicMap_flipAtCantorMap k)

/-- For every coordinate-flip map `flipAtCantorMap k`, `KoopmanHaltingProblem (flipAtCantorMap k)
cantorObs` is decidable (`ComputablePred`). -/
theorem computablePred_koopmanHaltingProblem_flipAt (k : ℕ) :
    ComputablePred (KoopmanHaltingProblem (flipAtCantorMap k) cantorObs) :=
  computablePred_koopmanHaltingProblem_of_isEquicontinuous (isEquicontinuousDyn_flipAtCantorMap k)
    (isComputableSymbolicMap_flipAtCantorMap k)

/-- The continuous one-sided shift `shiftCantorMap` on `ℕ → Bool` is not equicontinuous. -/
theorem not_isEquicontinuousDyn_shiftCantorMap :
    ¬ IsEquicontinuousDyn (shiftCantorMap : (ℕ → Bool) → (ℕ → Bool)) :=
  funext shiftCantorMap_def ▸ not_isEquicontinuousDyn_shift

/-- Sharpness of the equicontinuity hypothesis: although `shiftCantorMap` is Type-2 computable on
`ℕ → Bool`, there exists an index $k \in \mathbb{N}$ such that `koopmanCyclicSpan shiftCantorMap
(cantorObs k)` is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_koopmanCyclicSpan_shiftCantorMap :
    ∃ k : ℕ, ¬ FiniteDimensional ℂ (koopmanCyclicSpan shiftCantorMap (cantorObs k)) := by
  let k₀ : ℕ := encodeCantorObs 1 [(1, 0), 0]
  refine ⟨k₀, ?_⟩
  have hk₀_apply : ∀ x : ℕ → Bool, cantorObs k₀ x = if x 0 = false then 1 else 0 := fun x ↦ by
    dsimp only [k₀]
    rw [cantorObs_encodeCantorObs_apply, show (1 : ℕ) = 0 + 1 from rfl, prefixIndex_succ,
      prefixIndex_zero]
    cases x 0 <;> simp
  have hshift_iter : ∀ (n : ℕ) (x : ℕ → Bool),
      ((shiftCantorMap : (ℕ → Bool) → (ℕ → Bool))^[n] x) 0 = x n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply, ih (shiftCantorMap x), shiftCantorMap_apply]
  have hli_C : LinearIndependent ℂ
      (fun n : ℕ ↦ ((koopmanCLM shiftCantorMap) ^ n) (cantorObs k₀)) := by
    rw [linearIndependent_iff']
    intro s c hsum m hm
    let xm : ℕ → Bool := fun j ↦ decide (j ≠ m)
    have hpt := congrArg (fun f : C(ℕ → Bool, ℂ) ↦ f xm) hsum
    have hev : ∀ n : ℕ,
        (((koopmanCLM shiftCantorMap) ^ n) (cantorObs k₀)) xm = if n = m then 1 else 0 := fun n ↦ by
      rw [koopmanCLM_pow_apply, hk₀_apply, hshift_iter]
      by_cases hnm : n = m <;> simp [xm, hnm]
    simp only [ContinuousMap.coe_sum, ContinuousMap.zero_apply, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hev, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', hm, ↓reduceIte] at hpt
    exact hpt
  let v : ℕ → koopmanCyclicSpan shiftCantorMap (cantorObs k₀) := fun n ↦
    ⟨((koopmanCLM shiftCantorMap) ^ n) (cantorObs k₀),
      by rw [koopmanCyclicSpan_def]; exact Submodule.subset_span ⟨n, rfl⟩⟩
  have hli : LinearIndependent ℂ v :=
    hli_C.of_comp (koopmanCyclicSpan shiftCantorMap (cantorObs k₀)).subtype
  exact fun _ ↦ Infinite.not_finite hli.finite

/-- On Cantor space, `shiftCantorMap` admits a recursively enumerable Koopman Halting Problem
while failing equicontinuity. -/
theorem rePred_and_not_isEquicontinuousDyn_shiftCantorMap :
    REPred (KoopmanHaltingProblem shiftCantorMap cantorObs) ∧
      ¬ IsEquicontinuousDyn (shiftCantorMap : (ℕ → Bool) → (ℕ → Bool)) :=
  ⟨isComputableSymbolicMap_shiftCantorMap.rePred_koopmanHaltingProblem_cantorObs,
    not_isEquicontinuousDyn_shiftCantorMap⟩

end ConcreteWitnesses

end Papers.arxiv_2510_05863
