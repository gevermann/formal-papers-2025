module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Papers.arxiv_2507_22265.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# XOR Reduction and Decision-Tree Fourier Weight Bounds

Formalizes:
- **Section 2 (`lemma: XOR reduction`, `main.tex:312-319`)**: transformation of any multi-output
  `t`-query adaptive decision-tree circuit `C : Σ^n → {0,1}^m` (`|Σ| = 2^w`) into a
  layer-respecting circuit `C̃ : {0,1}^{t * n * w} → {0,1}^m` and an ensemble of `4^{tw}`
  signed `t`-XOR schemes over `Fin (t * n * w)` preserving the range and reducing correlation
  bounds to `t`-XOR values.
- **Section 5.2 (`lemma: DT_Fourier_weight`, `main.tex:752-758`)**: any Boolean function computed
  by a `t`-query adaptive decision tree has Fourier degree at most `t`, at most `4^t` nonzero
  Fourier coefficients, and level-`t` `ℓ_1`-Fourier weight `L_{1,t}(g) ≤ 1`.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Section 2: Layer-Respecting Circuits and the XOR Reduction -/

/-- Padded query coordinate at layer `s : Fin d` along answer path `path : Fin d → α` for a
`WordDecisionTree`. Leaves are padded with dummy coordinate `j₀`. -/
def paddedCoord {n : ℕ} {α β : Type*} (j₀ : Fin n) :
    (d : ℕ) → WordDecisionTree n α β → (Fin d → α) → Fin d → Fin n
  | 0, _, _, s => Fin.elim0 s
  | _ + 1, .leaf _, _, _ => j₀
  | d + 1, .node j br, path, s =>
    Fin.cases j (fun s' ↦ paddedCoord j₀ d (br (path 0)) (fun r ↦ path r.succ) s') s

/-- Leaf output reached after following answer path `path : Fin d → α` in a Boolean
`WordDecisionTree` of depth at most `d`. -/
def paddedLeaf {n : ℕ} {α : Type*} :
    (d : ℕ) → WordDecisionTree n α Bool → (Fin d → α) → Bool
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => false
  | _ + 1, .leaf v, _ => v
  | d + 1, .node _ br, path => paddedLeaf d (br (path 0)) (fun r ↦ path r.succ)

/-- Evaluate a `WordDecisionTree` as a layer-respecting circuit on layered Boolean inputs
`y : Fin d → Fin n → Fin w → Bool` (`main.tex:327`). -/
def evalLayered {n w : ℕ} :
    (d : ℕ) → WordDecisionTree n (Fin w → Bool) Bool →
      (Fin d → Fin n → Fin w → Bool) → Bool
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => false
  | _ + 1, .leaf v, _ => v
  | d + 1, .node j br, y => evalLayered d (br (y 0 j)) (fun r ↦ y r.succ)

/-- On replicated layered inputs `fun _ ↦ x`, `evalLayered` reproduces `WordDecisionTree.eval`. -/
theorem evalLayered_const {n w : ℕ} :
    ∀ {d : ℕ} (T : WordDecisionTree n (Fin w → Bool) Bool), T.HasDepthLe d →
      ∀ (x : Fin n → Fin w → Bool), evalLayered d T (fun _ ↦ x) = T.eval x
  | 0, .leaf _, _, _ => by simp [evalLayered]
  | 0, .node j br, h, _ => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | _ + 1, .leaf _, _, _ => by simp [evalLayered]
  | d + 1, .node j br, h, x => by
    simp only [evalLayered, WordDecisionTree.eval_node]
    exact evalLayered_const (br (x j)) ((WordDecisionTree.hasDepthLe_node_succ d j br).mp h (x j)) x

/-- Exact indicator expansion of `signVal (evalLayered d T y)` over all `2^{dw}` root-to-leaf
paths (`main.tex:350`). -/
theorem signVal_evalLayered_eq_sum_paths {n w : ℕ} (j₀ : Fin n) :
    ∀ {d : ℕ} (T : WordDecisionTree n (Fin w → Bool) Bool), T.HasDepthLe d →
      ∀ (y : Fin d → Fin n → Fin w → Bool),
        signVal (evalLayered d T y) =
          ∑ path : Fin d → Fin w → Bool,
            signVal (paddedLeaf d T path) *
              ∏ s : Fin d, if y s (paddedCoord j₀ d T path s) = path s then (1 : ℝ) else 0
  | 0, .leaf v, _, y => by
    simp [evalLayered, paddedLeaf]
  | 0, .node j br, h, _ => False.elim (WordDecisionTree.hasDepthLe_node_zero j br h)
  | d + 1, .leaf v, _, y => by
    have hpath : ∀ path : Fin (d + 1) → Fin w → Bool,
        paddedLeaf (d + 1) (.leaf v : WordDecisionTree n (Fin w → Bool) Bool) path = v :=
      fun _ ↦ rfl
    have hcoord : ∀ (path : Fin (d + 1) → Fin w → Bool) (s : Fin (d + 1)),
        paddedCoord j₀ (d + 1) (.leaf v : WordDecisionTree n (Fin w → Bool) Bool) path s = j₀ :=
      fun _ _ ↦ rfl
    simp_rw [hpath, hcoord, ← mul_sum]
    have hprod :
        (∑ path : Fin (d + 1) → Fin w → Bool,
          ∏ s : Fin (d + 1), if y s j₀ = path s then (1 : ℝ) else 0) = 1 := by
      rw [← Fintype.prod_sum
        (fun (s : Fin (d + 1)) (a : Fin w → Bool) ↦ if y s j₀ = a then (1 : ℝ) else 0)]
      refine prod_eq_one fun s _ ↦ ?_
      simp
    rw [hprod, mul_one]
    rfl
  | d + 1, .node j br, h, y => by
    let ePath : (Fin (d + 1) → Fin w → Bool) ≃ (Fin w → Bool) × (Fin d → Fin w → Bool) :=
      Fin.consEquiv (fun _ ↦ Fin w → Bool) |>.symm
    rw [← ePath.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin w → Bool) (rest : Fin d → Fin w → Bool),
        let path := ePath.symm (a, rest)
        signVal (paddedLeaf (d + 1) (.node j br) path) *
            ∏ s : Fin (d + 1),
              (if y s (paddedCoord j₀ (d + 1) (.node j br) path s) = path s then (1 : ℝ) else 0) =
          (if y 0 j = a then (1 : ℝ) else 0) *
            (signVal (paddedLeaf d (br a) rest) *
              ∏ s : Fin d,
                if y s.succ (paddedCoord j₀ d (br a) rest s) = rest s then (1 : ℝ) else 0) := by
      intro a rest
      dsimp only [ePath]
      rw [Fin.prod_univ_succ]
      simp only [Equiv.symm_symm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, paddedLeaf,
        paddedCoord, Fin.cases_zero, Fin.cases_succ]
      ring
    simp_rw [hterm, ← mul_sum]
    rw [sum_eq_single (y 0 j)]
    · simp only [↓reduceIte, one_mul]
      exact signVal_evalLayered_eq_sum_paths j₀ (br (y 0 j))
        ((WordDecisionTree.hasDepthLe_node_succ d j br).mp h (y 0 j)) (fun r ↦ y r.succ)
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hmem
      exact absurd (mem_univ _) hmem

/-- Point indicator on `Fin w → Bool` as the scaled sum of all `2^w` Fourier characters. -/
private theorem ite_eq_sum_chi {w : ℕ} (u a : Fin w → Bool) :
    (if u = a then (1 : ℝ) else 0) =
      ((2 ^ w : ℝ))⁻¹ * ∑ β : Finset (Fin w), chi ℝ β a * chi ℝ β u := by
  have h := sum_chi_mul_chi (ι := Fin w) a u
  have hcard : (2 : ℝ) ^ Fintype.card (Fin w) = 2 ^ w := by simp
  rw [hcard] at h
  rw [h]
  by_cases hua : u = a
  · subst hua
    simp
  · have hau : a ≠ u := Ne.symm hua
    simp [hua, hau]

/-- Product of `t` point indicators expanded over `β : Fin t → Finset (Fin w)`. -/
private theorem prod_ite_eq_sum_chi {t w : ℕ} (u a : Fin t → Fin w → Bool) :
    (∏ s : Fin t, if u s = a s then (1 : ℝ) else 0) =
      ((2 ^ (t * w) : ℝ))⁻¹ *
        ∑ β : Fin t → Finset (Fin w),
          (∏ s : Fin t, chi ℝ (β s) (a s)) * ∏ s : Fin t, chi ℝ (β s) (u s) := by
  simp_rw [ite_eq_sum_chi]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, inv_pow, ← pow_mul, mul_comm w t,
    Fintype.prod_sum]
  refine congrArg (fun z : ℝ ↦ ((2 ^ (t * w) : ℝ))⁻¹ * z) (sum_congr rfl fun β _ ↦ ?_)
  rw [prod_mul_distrib]

/-- Canonical flattening equivalence `Fin t × Fin n × Fin w ≃ Fin (t * n * w)`. -/
def layeredVarEquiv (t n w : ℕ) : Fin t × Fin n × Fin w ≃ Fin (t * n * w) :=
  ((Equiv.prodAssoc (Fin t) (Fin n) (Fin w)).symm.trans
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin w)))).trans finProdFinEquiv

/-- Canonical embedding of `(layer, cell) : Fin t × Fin n` into `Fin (t * n * w)` using bit
index `0 : Fin w` (requires `0 < w`). -/
def layerCellEmbed {t n w : ℕ} (hw : 0 < w) : Fin t × Fin n ↪ Fin (t * n * w) where
  toFun p := layeredVarEquiv t n w (p.1, p.2, ⟨0, hw⟩)
  inj' p q h := by
    have h' := (layeredVarEquiv t n w).injective h
    exact Prod.ext (congrArg (fun z : Fin t × Fin n × Fin w ↦ z.1) h')
      (congrArg (fun z : Fin t × Fin n × Fin w ↦ z.2.1) h')

/-- Application formula for `layerCellEmbed`. -/
@[simp]
theorem layerCellEmbed_apply {t n w : ℕ} (hw : 0 < w) (p : Fin t × Fin n) :
    layerCellEmbed hw p = layeredVarEquiv t n w (p.1, p.2, ⟨0, hw⟩) := by
  rfl

/-- Canonical index equivalence between `(β, path)` pairs and `Fin (4 ^ (t * w))`. -/
noncomputable def xorSchemeIndexEquiv (t w : ℕ) :
    (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool) ≃ Fin (4 ^ (t * w)) :=
  Fintype.equivFinOfCardEq <| by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_bool, prod_const, card_univ]
    rw [← mul_pow, show (2 : ℕ) ^ w * 2 ^ w = (2 * 2) ^ w by rw [mul_pow],
      show (2 * 2 : ℕ) = 4 by norm_num, ← pow_mul, mul_comm w t]

/-- **Lemma 2.1 (The Main XOR Reduction, `lemma: XOR reduction`, `main.tex:312-319`)**.
Given `w, t, n, m ≥ 1`, an alphabet `Σ` of cardinality `2^w`, and a multi-output `t`-query
adaptive decision-tree circuit `C : Σ^n → {0,1}^m`, there exist a layer-respecting circuit
`C̃ : {0,1}^{t*n*w} → {0,1}^m` and an ensemble of `4^{tw}` signed `t`-XOR schemes
`ψ_1, ..., ψ_{4^{tw}}` over `Fin (t * n * w)` such that:
1. `Set.range C.eval ⊆ Set.range C̃`.
2. For every `b : Fin m → Bool`, `y : Fin (t * n * w) → Bool`, and `ε : ℝ`, whenever
   `|signCorr (C̃ y) b| ≥ 2 * ε` (which holds both when `relHammingDist (C̃ y) b ≤ 1/2 - ε` and
   when `relHammingDist (C̃ y) b ≥ 1/2 + ε`), there exists `ℓ : Fin (4 ^ (t * w))` such that
   `(schemes ℓ).val b ≥ ε / 4 ^ (t * w)` (in fact `≥ 2 * ε / 2 ^ (t * w)`).
3. Every constraint weight of every `schemes ℓ` lies in `{-1, 1}`. -/
theorem lemma_xor_reduction {w t n m : ℕ} {α : Type*} [Fintype α]
    (hw : 0 < w) (hn : 0 < n) (hm : 0 < m) (hα : Fintype.card α = 2 ^ w)
    (C : AdaptiveDTCircuit t n m α) :
    ∃ (Ctilde : (Fin (t * n * w) → Bool) → Fin m → Bool)
      (schemes : Fin (4 ^ (t * w)) → WeightedKXORScheme t (t * n * w) m),
      (∀ ℓ c, (schemes ℓ).weights c = 1 ∨ (schemes ℓ).weights c = -1) ∧
      Set.range C.eval ⊆ Set.range Ctilde ∧
      ∀ (b : Fin m → Bool) (y : Fin (t * n * w) → Bool) (ε : ℝ),
        0 ≤ ε → 2 * ε ≤ |signCorr (Ctilde y) b| →
          ∃ ℓ : Fin (4 ^ (t * w)), ε / (4 : ℝ) ^ (t * w) ≤ (schemes ℓ).val b := by
  classical
  let eα : (Fin w → Bool) ≃ α := Fintype.equivOfCardEq (by simp [hα])
  let j₀ : Fin n := ⟨0, hn⟩
  let T : Fin m → WordDecisionTree n (Fin w → Bool) Bool :=
    fun i ↦ (C.tree i).comapAlphabet eα
  have hTdepth : ∀ i, (T i).HasDepthLe t :=
    fun i ↦ WordDecisionTree.hasDepthLe_comapAlphabet eα (C.depth_le i)
  let unflat (y : Fin (t * n * w) → Bool) : Fin t → Fin n → Fin w → Bool :=
    fun s j k ↦ y (layeredVarEquiv t n w (s, j, k))
  let Ctilde : (Fin (t * n * w) → Bool) → Fin m → Bool :=
    fun y i ↦ evalLayered t (T i) (unflat y)
  let mkScheme (p : (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool)) :
      WeightedKXORScheme t (t * n * w) m :=
    { hypergraph :=
        { edges := fun i ↦
            univ.image (fun s : Fin t ↦ layerCellEmbed hw (s, paddedCoord j₀ t (T i) p.2 s))
          card_eq := fun i ↦ by
            rw [card_image_of_injective _ (fun s₁ s₂ h ↦ by
              have h' := (layerCellEmbed hw).injective h
              exact congrArg Prod.fst h')]
            simp }
      weights := fun i ↦
        signVal (paddedLeaf t (T i) p.2) * ∏ s : Fin t, chi ℝ (p.1 s) (p.2 s)
      abs_weight_le_one := fun i ↦ by
        rw [abs_mul, abs_signVal, one_mul, abs_prod]
        simp [abs_chi] }
  let eIdx := xorSchemeIndexEquiv t w
  let schemes : Fin (4 ^ (t * w)) → WeightedKXORScheme t (t * n * w) m :=
    fun ℓ ↦ mkScheme (eIdx.symm ℓ)
  refine ⟨Ctilde, schemes, ?_, ?_, ?_⟩
  · intro ℓ c
    have hprod_pm : ∀ (β : Fin t → Finset (Fin w)) (path : Fin t → Fin w → Bool),
        (∏ s : Fin t, chi ℝ (β s) (path s)) = 1 ∨
          (∏ s : Fin t, chi ℝ (β s) (path s)) = -1 := by
      intro β path
      have habs : |∏ s : Fin t, chi ℝ (β s) (path s)| = 1 := by
        rw [abs_prod]
        simp [abs_chi]
      exact eq_or_eq_neg_of_abs_eq habs
    have hleaf : signVal (paddedLeaf t (T c) (eIdx.symm ℓ).2) = 1 ∨
        signVal (paddedLeaf t (T c) (eIdx.symm ℓ).2) = -1 :=
      eq_or_eq_neg_of_abs_eq (abs_signVal _)
    rcases hleaf with hl | hl <;> rcases hprod_pm (eIdx.symm ℓ).1 (eIdx.symm ℓ).2 with hp | hp
    · left; change _ * _ = 1; rw [hl, hp]; norm_num
    · right; change _ * _ = -1; rw [hl, hp]; norm_num
    · right; change _ * _ = -1; rw [hl, hp]; norm_num
    · left; change _ * _ = 1; rw [hl, hp]; norm_num
  · rintro _ ⟨x, rfl⟩
    let y : Fin (t * n * w) → Bool :=
      fun idx ↦
        let p := (layeredVarEquiv t n w).symm idx
        eα.symm (x p.2.1) p.2.2
    refine ⟨y, ?_⟩
    funext i
    have hunflat : unflat y = fun _ j ↦ eα.symm (x j) := by
      funext s j k
      simp [unflat, y]
    rw [AdaptiveDTCircuit.eval_apply]
    change evalLayered t (T i) (unflat y) = (C.tree i).eval x
    rw [hunflat, evalLayered_const (T i) (hTdepth i)]
    simp [T]
  · intro b y ε hε hcorr
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    let zOf (β : Fin t → Finset (Fin w)) : Fin (t * n * w) → Bool :=
      fun idx ↦
        let p := (layeredVarEquiv t n w).symm idx
        parityOn (β p.1) (unflat y p.1 p.2.1)
    have hchi_edge : ∀ (p : (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool)) (i : Fin m),
        chi ℝ ((mkScheme p).hypergraph.edges i) (zOf p.1) =
          ∏ s : Fin t, chi ℝ (p.1 s) (unflat y s (paddedCoord j₀ t (T i) p.2 s)) := by
      intro p i
      rw [chi_eq_prod_signVal]
      have hinj : Function.Injective
          (fun s : Fin t ↦ layerCellEmbed hw (s, paddedCoord j₀ t (T i) p.2 s)) := by
        intro s₁ s₂ h
        exact congrArg Prod.fst ((layerCellEmbed hw).injective h)
      change (∏ idx ∈ univ.image (fun s : Fin t ↦
          layerCellEmbed hw (s, paddedCoord j₀ t (T i) p.2 s)), signVal (zOf p.1 idx)) = _
      rw [prod_image (fun s₁ _ s₂ _ h ↦ hinj h)]
      refine prod_congr rfl fun s _ ↦ ?_
      rw [chi_eq_signVal_parityOn]
      dsimp only [zOf]
      rw [layerCellEmbed_apply, Equiv.symm_apply_apply]
    have hbit : ∀ i : Fin m,
        signVal (Ctilde y i) =
          ((2 ^ (t * w) : ℝ))⁻¹ *
            ∑ p : (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool),
              (mkScheme p).weights i * chi ℝ ((mkScheme p).hypergraph.edges i) (zOf p.1) := by
      intro i
      change signVal (evalLayered t (T i) (unflat y)) = _
      rw [signVal_evalLayered_eq_sum_paths j₀ (T i) (hTdepth i) (unflat y)]
      have hinner : ∀ path : Fin t → Fin w → Bool,
          signVal (paddedLeaf t (T i) path) *
              (∏ s : Fin t,
                if unflat y s (paddedCoord j₀ t (T i) path s) = path s then (1 : ℝ) else 0) =
            ((2 ^ (t * w) : ℝ))⁻¹ *
              ∑ β : Fin t → Finset (Fin w),
                (mkScheme (β, path)).weights i *
                  chi ℝ ((mkScheme (β, path)).hypergraph.edges i) (zOf β) := by
        intro path
        rw [prod_ite_eq_sum_chi (fun s ↦ unflat y s (paddedCoord j₀ t (T i) path s)) path]
        rw [mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun β _ ↦ ?_
        rw [hchi_edge (β, path) i]
        change _ = (signVal _ * _) * _
        ring
      simp_rw [hinner, ← mul_sum]
      congr 1
      rw [Fintype.sum_prod_type, sum_comm]
    have hcorr_eq :
        signCorr (Ctilde y) b =
          ((2 ^ (t * w) : ℝ))⁻¹ *
            ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).eval b (zOf (eIdx.symm ℓ).1) := by
      rw [signCorr_eq_sum_div]
      simp_rw [hbit]
      have hswap :
          (∑ i : Fin m,
            (((2 ^ (t * w) : ℝ))⁻¹ *
              ∑ p : (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool),
                (mkScheme p).weights i * chi ℝ ((mkScheme p).hypergraph.edges i) (zOf p.1)) *
              signVal (b i)) =
          ((2 ^ (t * w) : ℝ))⁻¹ *
            ∑ p : (Fin t → Finset (Fin w)) × (Fin t → Fin w → Bool),
              ∑ i : Fin m,
                (mkScheme p).weights i * signVal (b i) *
                  chi ℝ ((mkScheme p).hypergraph.edges i) (zOf p.1) := by
        simp_rw [mul_assoc, ← mul_sum, sum_mul]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by ring
      rw [hswap, mul_div_assoc, sum_div]
      congr 1
      rw [← eIdx.symm.sum_comp]
      refine sum_congr rfl fun ℓ _ ↦ ?_
      rw [WeightedKXORScheme.eval_eq_sum_div]
    have hsum_le :
        2 * ε ≤ ((2 ^ (t * w) : ℝ))⁻¹ * ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).val b := by
      calc 2 * ε ≤ |signCorr (Ctilde y) b| := hcorr
        _ = ((2 ^ (t * w) : ℝ))⁻¹ *
              |∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).eval b (zOf (eIdx.symm ℓ).1)| := by
            rw [hcorr_eq, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ ((2 ^ (t * w) : ℝ))⁻¹ *
              ∑ ℓ : Fin (4 ^ (t * w)), |(schemes ℓ).eval b (zOf (eIdx.symm ℓ).1)| := by
            gcongr
            exact abs_sum_le_sum_abs _ _
        _ ≤ ((2 ^ (t * w) : ℝ))⁻¹ * ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).val b := by
            gcongr with ℓ
            exact (schemes ℓ).abs_eval_le_val b _
    by_contra hall
    push Not at hall
    have hlt : ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).val b <
        ∑ _ℓ : Fin (4 ^ (t * w)), (ε / (4 : ℝ) ^ (t * w)) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun ℓ _ ↦ hall ℓ)
    have hcard4 : (∑ _ℓ : Fin (4 ^ (t * w)), (ε / (4 : ℝ) ^ (t * w))) = ε := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4pos : (4 : ℝ) ^ (t * w) ≠ 0 := by positivity
      field_simp
    rw [hcard4] at hlt
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t * w) := one_le_pow₀ (by norm_num)
    have hinv_le : ((2 : ℝ) ^ (t * w))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2ge1
    have hε' : ((2 : ℝ) ^ (t * w))⁻¹ * ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).val b < ε := by
      calc ((2 : ℝ) ^ (t * w))⁻¹ * ∑ ℓ : Fin (4 ^ (t * w)), (schemes ℓ).val b
          < ((2 : ℝ) ^ (t * w))⁻¹ * ε := mul_lt_mul_of_pos_left hlt (by positivity)
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hinv_le hε
        _ = ε := one_mul ε
    linarith

/-- Corollary of `lemma_xor_reduction` stated directly in terms of relative Hamming distance
`Δ(C̃(y), b) ≤ 1/2 - ε` (`main.tex:337-339`, `650`). -/
theorem lemma_xor_reduction_of_hamming {w t n m : ℕ} {α : Type*} [Fintype α]
    (hw : 0 < w) (hn : 0 < n) (hm : 0 < m) (hα : Fintype.card α = 2 ^ w)
    (C : AdaptiveDTCircuit t n m α) :
    ∃ (Ctilde : (Fin (t * n * w) → Bool) → Fin m → Bool)
      (schemes : Fin (4 ^ (t * w)) → WeightedKXORScheme t (t * n * w) m),
      (∀ ℓ c, (schemes ℓ).weights c = 1 ∨ (schemes ℓ).weights c = -1) ∧
      Set.range C.eval ⊆ Set.range Ctilde ∧
      ∀ (b : Fin m → Bool) (y : Fin (t * n * w) → Bool) (ε : ℝ),
        0 ≤ ε → relHammingDist (Ctilde y) b ≤ 1 / 2 - ε →
          ∃ ℓ : Fin (4 ^ (t * w)), ε / (4 : ℝ) ^ (t * w) ≤ (schemes ℓ).val b := by
  obtain ⟨Ctilde, schemes, hpm, hrange, hred⟩ := lemma_xor_reduction hw hn hm hα C
  refine ⟨Ctilde, schemes, hpm, hrange, fun b y ε hε hdist ↦ ?_⟩
  exact hred b y ε hε
    ((two_mul_le_signCorr_of_relHammingDist_le hm hdist).trans (le_abs_self _))

/-! ### Section 5.2: Decision-Tree Fourier Degree and Level-`t` `ℓ_1` Weight -/

/-- Restrict a Boolean `DecisionTree` by fixing coordinate `j` to constant `v : Bool`, pruning
all queries to `j` without increasing depth. -/
def restrictDecisionTree {ι β : Type*} [DecidableEq ι] (j : ι) (v : Bool) :
    DecisionTree ι β → DecisionTree ι β
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
    if i = j then
      if v then restrictDecisionTree j v t₁ else restrictDecisionTree j v t₀
    else
      .node i (restrictDecisionTree j v t₀) (restrictDecisionTree j v t₁)

/-- Restricting a decision tree agrees with evaluating on `Function.update x j v`. -/
theorem eval_restrictDecisionTree {ι β : Type*} [DecidableEq ι] (j : ι) (v : Bool)
    (T : DecisionTree ι β) (x : ι → Bool) :
    (restrictDecisionTree j v T).eval x = T.eval (Function.update x j v) := by
  induction T with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hij : i = j
    · subst hij
      cases v <;> simp [restrictDecisionTree, ih₀, ih₁]
    · simp [restrictDecisionTree, hij, ih₀, ih₁]

/-- Restricting a decision tree does not increase its depth. -/
theorem depth_restrictDecisionTree_le {ι β : Type*} [DecidableEq ι] (j : ι) (v : Bool)
    (T : DecisionTree ι β) : (restrictDecisionTree j v T).depth ≤ T.depth := by
  induction T with
  | leaf b => simp [restrictDecisionTree]
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hij : i = j
    · subst hij
      cases v <;> simp only [restrictDecisionTree, ↓reduceIte, Bool.false_eq_true,
        DecisionTree.depth_node]
      · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))
      · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · simp only [restrictDecisionTree, hij, ↓reduceIte, DecisionTree.depth_node]
      exact Nat.succ_le_succ (max_le (ih₀.trans (le_max_left _ _)) (ih₁.trans (le_max_right _ _)))

/-- A function independent of coordinate `j` has zero Fourier coefficient on any set containing
`j`. -/
theorem fourierCoeff_eq_zero_of_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {j : ι} (hind : ∀ x b, f (Function.update x j b) = f x)
    {S : Finset ι} (hj : j ∈ S) : fourierCoeff f S = 0 := by
  rw [fourierCoeff_eq_sum]
  have hzero : ∑ x : ι → Bool, f x * chi ℝ S x = 0 := by
    refine sum_involution (fun x _ ↦ Function.update x j (!x j))
      (fun x _ ↦ ?_) (fun x _ _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun x _ ↦ ?_)
    · rw [hind x (!x j), chi_update_of_mem hj]
      have h1 : chi ℝ S x = (-1 : ℝ) ^ (x j).toNat * chi ℝ (S.erase j) x := by
        have h := chi_update_of_mem (R := ℝ) hj x (x j)
        rwa [Function.update_eq_self] at h
      rw [h1]
      cases x j <;> simp
    · intro heq
      have hxj := congrFun heq j
      simp at hxj
    · simp
  rw [hzero, zero_div]

/-- Left restricted branch of a depth-`≤ d + 1` decision-tree node has depth `≤ d`. -/
private theorem depth_restrictDecisionTree_left_le {ι : Type*} [DecidableEq ι]
    {d : ℕ} {j : ι} {t₀ t₁ : DecisionTree ι Bool}
    (hdepth : (DecisionTree.node j t₀ t₁).depth ≤ d + 1) :
    (restrictDecisionTree j false t₀).depth ≤ d :=
  (depth_restrictDecisionTree_le j false t₀).trans (by
    simp only [DecisionTree.depth_node] at hdepth
    exact le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ hdepth))

/-- Right restricted branch of a depth-`≤ d + 1` decision-tree node has depth `≤ d`. -/
private theorem depth_restrictDecisionTree_right_le {ι : Type*} [DecidableEq ι]
    {d : ℕ} {j : ι} {t₀ t₁ : DecisionTree ι Bool}
    (hdepth : (DecisionTree.node j t₀ t₁).depth ≤ d + 1) :
    (restrictDecisionTree j true t₁).depth ≤ d :=
  (depth_restrictDecisionTree_le j true t₁).trans (by
    simp only [DecisionTree.depth_node] at hdepth
    exact le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ hdepth))

/-- Fourier coefficient recurrence for a decision-tree node via its two restricted branches. -/
private theorem fourierCoeff_node_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (t₀ t₁ : DecisionTree ι Bool) (S : Finset ι) :
    fourierCoeff (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) S =
      (1 / 2 : ℝ) * (fourierCoeff (fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x)) S +
        fourierCoeff (fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x)) S) +
      (1 / 2 : ℝ) * (fourierCoeff (fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x))
          (symmDiff {j} S) -
        fourierCoeff (fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x))
          (symmDiff {j} S)) := by
  let g₀ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x)
  let g₁ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x)
  have hdecomp : (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) =
      fun x ↦ (1 / 2 : ℝ) * (g₀ x + g₁ x) +
        (1 / 2 : ℝ) * (chi ℝ {j} x * (g₀ x - g₁ x)) := by
    funext x
    simp only [g₀, g₁, eval_restrictDecisionTree, DecisionTree.eval_node, chi_singleton]
    cases hx : x j
    · have hupd : Function.update x j false = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd, signVal_false]
      simp only [Bool.cond_false]
      ring
    · have hupd : Function.update x j true = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd, signVal_true]
      simp only [Bool.cond_true]
      ring
  rw [hdecomp, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_add,
    fourierCoeff_const_mul, fourierCoeff_chi_mul, fourierCoeff_sub]

/-- A Boolean function computed by a decision tree of depth `≤ t` has zero Fourier coefficients
above degree `t`. -/
theorem fourierCoeff_decisionTree_eq_zero_of_gt {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {t : ℕ} (T : DecisionTree ι Bool), T.depth ≤ t →
      ∀ (S : Finset ι), t < #S → fourierCoeff (fun x ↦ signVal (T.eval x)) S = 0
  | t, .leaf b, _, S, hS => by
    have hne : S ≠ ∅ := by
      intro h0
      rw [h0, card_empty] at hS
      omega
    simp [fourierCoeff_const, hne]
  | 0, .node _ _ _, hdepth, _, _ => by
    simp at hdepth
  | d + 1, .node j t₀ t₁, hdepth, S, hS => by
    have ht₀ := depth_restrictDecisionTree_left_le hdepth
    have ht₁ := depth_restrictDecisionTree_right_le hdepth
    let g₀ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x)
    let g₁ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x)
    rw [fourierCoeff_node_restrict]
    have h0S : fourierCoeff g₀ S = 0 :=
      fourierCoeff_decisionTree_eq_zero_of_gt _ ht₀ S (by omega)
    have h1S : fourierCoeff g₁ S = 0 :=
      fourierCoeff_decisionTree_eq_zero_of_gt _ ht₁ S (by omega)
    have hcard_symm : d < #(symmDiff {j} S) := by
      by_cases hj : j ∈ S
      · have hsd : symmDiff {j} S = S.erase j := by
          ext u
          by_cases hu : u = j
          · subst hu; simp [Finset.mem_symmDiff, hj]
          · simp [Finset.mem_symmDiff, hu]
        rw [hsd, card_erase_of_mem hj]
        omega
      · have hsd : symmDiff {j} S = insert j S := by
          ext u
          by_cases hu : u = j
          · subst hu; simp [Finset.mem_symmDiff, hj]
          · simp [Finset.mem_symmDiff, hu]
        rw [hsd, card_insert_of_notMem hj]
        omega
    have h0' : fourierCoeff g₀ (symmDiff {j} S) = 0 :=
      fourierCoeff_decisionTree_eq_zero_of_gt _ ht₀ _ hcard_symm
    have h1' : fourierCoeff g₁ (symmDiff {j} S) = 0 :=
      fourierCoeff_decisionTree_eq_zero_of_gt _ ht₁ _ hcard_symm
    rw [h0S, h1S, h0', h1']
    ring

/-- **Lemma 5.1 (`lemma: DT_Fourier_weight`, `main.tex:752-758`)**: If a Boolean function `g` is
computed by a `t`-query adaptive decision tree, then its level-`t` `ℓ_1`-Fourier weight
satisfies `L_{1,t}(g) := ∑_{|α| = t} |ĝ_α| ≤ 1`. -/
theorem lemma_dt_fourier_weight {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {t : ℕ} (T : DecisionTree ι Bool), T.depth ≤ t →
      (∑ S : Finset ι with #S = t, |fourierCoeff (fun x ↦ signVal (T.eval x)) S|) ≤ 1
  | t, .leaf b, _ => by
    simp only [DecisionTree.eval_leaf]
    by_cases ht : t = 0
    · subst ht
      have hfilt : (univ.filter (fun S : Finset ι ↦ #S = 0)) = {∅} := by
        ext S
        simp [card_eq_zero]
      rw [hfilt, sum_singleton, fourierCoeff_const, ite_eq_left rfl, abs_signVal]
    · have hzero : ∀ S ∈ univ.filter (fun S : Finset ι ↦ #S = t),
          |fourierCoeff (fun _ : ι → Bool ↦ signVal b) S| = 0 := by
        intro S hS
        have hne : S ≠ ∅ := by
          intro h0
          have hc := (mem_filter.mp hS).2
          rw [h0, card_empty] at hc
          exact ht hc.symm
        simp [fourierCoeff_const, hne]
      rw [sum_eq_zero hzero]
      norm_num
  | 0, .node _ _ _, hdepth => by
    simp at hdepth
  | d + 1, .node j t₀ t₁, hdepth => by
    have ht₀ := depth_restrictDecisionTree_left_le hdepth
    have ht₁ := depth_restrictDecisionTree_right_le hdepth
    let g₀ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x)
    let g₁ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x)
    have hcoeff : ∀ S : Finset ι, #S = d + 1 →
        |fourierCoeff (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) S| ≤
          if j ∈ S then
            (1 / 2 : ℝ) * (|fourierCoeff g₀ (S.erase j)| + |fourierCoeff g₁ (S.erase j)|)
          else 0 := by
      intro S hScard
      rw [fourierCoeff_node_restrict]
      have h0S : fourierCoeff g₀ S = 0 :=
        fourierCoeff_decisionTree_eq_zero_of_gt _ ht₀ S (by omega)
      have h1S : fourierCoeff g₁ S = 0 :=
        fourierCoeff_decisionTree_eq_zero_of_gt _ ht₁ S (by omega)
      rw [h0S, h1S, add_zero, mul_zero, zero_add]
      by_cases hj : j ∈ S
      · have hsd : symmDiff {j} S = S.erase j := by
          ext u
          by_cases hu : u = j
          · subst hu; simp [Finset.mem_symmDiff, hj]
          · simp [Finset.mem_symmDiff, hu]
        rw [ite_eq_left hj, hsd, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        gcongr
        exact abs_sub _ _
      · have hsd : symmDiff {j} S = insert j S := by
          ext u
          by_cases hu : u = j
          · subst hu; simp [Finset.mem_symmDiff, hj]
          · simp [Finset.mem_symmDiff, hu]
        have hgt : d < #(insert j S) := by
          rw [card_insert_of_notMem hj]
          omega
        rw [ite_eq_right hj, hsd,
          fourierCoeff_decisionTree_eq_zero_of_gt _ ht₀ _ hgt,
          fourierCoeff_decisionTree_eq_zero_of_gt _ ht₁ _ hgt]
        simp
    have hsum_le :
        (∑ S : Finset ι with #S = d + 1,
          |fourierCoeff (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) S|) ≤
        (1 / 2 : ℝ) * ((∑ U : Finset ι with #U = d, |fourierCoeff g₀ U|) +
          (∑ U : Finset ι with #U = d, |fourierCoeff g₁ U|)) := by
      let dom := (univ.filter (fun S : Finset ι ↦ #S = d + 1)).filter (fun S ↦ j ∈ S)
      have hinj : Set.InjOn (fun S : Finset ι ↦ S.erase j) (dom : Set (Finset ι)) := by
        intro S₁ hS₁ S₂ hS₂ hEq
        dsimp only at hEq
        have hj₁ := (mem_filter.mp hS₁).2
        have hj₂ := (mem_filter.mp hS₂).2
        rw [← insert_erase hj₁, ← insert_erase hj₂, hEq]
      have hsub : dom.image (fun S ↦ S.erase j) ⊆ univ.filter (fun U : Finset ι ↦ #U = d) := by
        intro U hU
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
        have hS' := mem_filter.mp hS
        have hcard := (mem_filter.mp hS'.1).2
        exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem hS'.2]; omega⟩
      calc (∑ S : Finset ι with #S = d + 1,
            |fourierCoeff (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) S|)
          ≤ ∑ S : Finset ι with #S = d + 1,
              if j ∈ S then
                (1 / 2 : ℝ) * (|fourierCoeff g₀ (S.erase j)| + |fourierCoeff g₁ (S.erase j)|)
              else 0 := sum_le_sum fun S hS ↦ hcoeff S (mem_filter.mp hS).2
        _ = ∑ S ∈ dom,
              (1 / 2 : ℝ) * (|fourierCoeff g₀ (S.erase j)| + |fourierCoeff g₁ (S.erase j)|) := by
            rw [← sum_filter]
        _ = ∑ U ∈ dom.image (fun S ↦ S.erase j),
              (1 / 2 : ℝ) * (|fourierCoeff g₀ U| + |fourierCoeff g₁ U|) :=
            (sum_image (f := fun U ↦ (1 / 2 : ℝ) * (|fourierCoeff g₀ U| + |fourierCoeff g₁ U|))
              hinj).symm
        _ ≤ ∑ U : Finset ι with #U = d,
              (1 / 2 : ℝ) * (|fourierCoeff g₀ U| + |fourierCoeff g₁ U|) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (1 / 2 : ℝ) * ((∑ U : Finset ι with #U = d, |fourierCoeff g₀ U|) +
              (∑ U : Finset ι with #U = d, |fourierCoeff g₁ U|)) := by
            rw [← mul_sum, sum_add_distrib]
    have ih₀ := lemma_dt_fourier_weight (restrictDecisionTree j false t₀) ht₀
    have ih₁ := lemma_dt_fourier_weight (restrictDecisionTree j true t₁) ht₁
    linarith

/-- Total Fourier sparsity bound for a depth-`≤ t` decision tree (`main.tex:792`):
every Boolean function computed by a depth-`≤ t` decision tree has at most `4^t` nonzero Fourier
coefficients. -/
theorem card_fourierSupport_decisionTree_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {t : ℕ} (T : DecisionTree ι Bool), T.depth ≤ t →
      #({S : Finset ι | fourierCoeff (fun x ↦ signVal (T.eval x)) S ≠ 0} :
        Finset (Finset ι)) ≤ 4 ^ t
  | t, .leaf b, _ => by
    have hsub : ({S : Finset ι | fourierCoeff (fun _ : ι → Bool ↦ signVal b) S ≠ 0} :
        Finset (Finset ι)) ⊆ {∅} := by
      intro S hS
      have hne := (mem_filter.mp hS).2
      rw [fourierCoeff_const] at hne
      by_contra h0
      rw [mem_singleton] at h0
      exact hne (ite_eq_right h0)
    calc _ ≤ #({∅} : Finset (Finset ι)) := card_le_card hsub
      _ = 1 := card_singleton _
      _ ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
  | 0, .node _ _ _, hdepth => by simp at hdepth
  | d + 1, .node j t₀ t₁, hdepth => by
    have ht₀ := depth_restrictDecisionTree_left_le hdepth
    have ht₁ := depth_restrictDecisionTree_right_le hdepth
    let g₀ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j false t₀).eval x)
    let g₁ : (ι → Bool) → ℝ := fun x ↦ signVal ((restrictDecisionTree j true t₁).eval x)
    let supp₀ : Finset (Finset ι) := univ.filter (fun S ↦ fourierCoeff g₀ S ≠ 0)
    let supp₁ : Finset (Finset ι) := univ.filter (fun S ↦ fourierCoeff g₁ S ≠ 0)
    have hsub :
        ({S : Finset ι |
          fourierCoeff (fun x ↦ signVal ((DecisionTree.node j t₀ t₁).eval x)) S ≠ 0} :
            Finset (Finset ι)) ⊆
        (supp₀ ∪ supp₁) ∪ (supp₀.image (symmDiff {j}) ∪ supp₁.image (symmDiff {j})) := by
      intro S hS
      have hne := (mem_filter.mp hS).2
      rw [fourierCoeff_node_restrict] at hne
      by_contra hnot
      simp only [mem_union, mem_image, supp₀, supp₁, mem_filter, mem_univ, true_and, not_or,
        not_exists, not_and, not_not] at hnot
      have h1 : fourierCoeff g₀ S = 0 := hnot.1.1
      have h2 : fourierCoeff g₁ S = 0 := hnot.1.2
      have h3 : fourierCoeff g₀ (symmDiff {j} S) = 0 := by
        by_contra hnz
        exact hnot.2.1 (symmDiff {j} S) hnz (symmDiff_symmDiff_cancel_left {j} S)
      have h4 : fourierCoeff g₁ (symmDiff {j} S) = 0 := by
        by_contra hnz
        exact hnot.2.2 (symmDiff {j} S) hnz (symmDiff_symmDiff_cancel_left {j} S)
      rw [h1, h2, h3, h4] at hne
      norm_num at hne
    have ih₀ : #supp₀ ≤ 4 ^ d :=
      card_fourierSupport_decisionTree_le (restrictDecisionTree j false t₀) ht₀
    have ih₁ : #supp₁ ≤ 4 ^ d :=
      card_fourierSupport_decisionTree_le (restrictDecisionTree j true t₁) ht₁
    calc _ ≤ #((supp₀ ∪ supp₁) ∪ (supp₀.image (symmDiff {j}) ∪ supp₁.image (symmDiff {j}))) :=
          card_le_card hsub
      _ ≤ #(supp₀ ∪ supp₁) + #(supp₀.image (symmDiff {j}) ∪ supp₁.image (symmDiff {j})) :=
          card_union_le _ _
      _ ≤ (#supp₀ + #supp₁) + (#(supp₀.image (symmDiff {j})) + #(supp₁.image (symmDiff {j}))) :=
          add_le_add (card_union_le _ _) (card_union_le _ _)
      _ ≤ (#supp₀ + #supp₁) + (#supp₀ + #supp₁) :=
          add_le_add le_rfl (add_le_add card_image_le card_image_le)
      _ ≤ (4 ^ d + 4 ^ d) + (4 ^ d + 4 ^ d) := by omega
      _ = 4 ^ (d + 1) := by ring

end Papers.arxiv_2507_22265
