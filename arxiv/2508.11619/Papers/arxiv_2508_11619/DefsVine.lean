module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Reflection
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# S-Vine, R-Vine, and M-Vine Structural Definitions (`arxiv-2508.11619`)

This module defines the hierarchical tree-edge vertex types, complete unions, conditioning and
conditioned sets, translation equivalence classes, finite-horizon S-vine specifications,
regular conditional vine copula realizations, Markovian S-vine factor models (`Definition 1` /
`\label{as1}`), and the spherical rotation matrix parametrization (`eq. (C.2)` / `\label{eq.rep}`)
for Jialing Han and Yu-Ning Li, *Approximate Factor Model with S-vine Copula Structure*
(`arXiv:2508.11619v1`).
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Hierarchical Vine Nodes, Complete Unions, Conditioning & Conditioned Sets -/

/-- Type of level-`k` vine vertices: level `0` is the base variable set `V`, and level `k + 1`
consists of unordered pairs (`Sym2`) of level-`k` vertices. -/
abbrev VNode (V : Type*) : ℕ → Type _
  | 0 => V
  | k + 1 => Sym2 (VNode V k)

/-- Decidable equality on `VNode V k` induced from `DecidableEq V`. -/
scoped instance instDecidableEqVNode {V : Type*} [DecidableEq V] :
    (k : ℕ) → DecidableEq (VNode V k)
  | 0 => (inferInstance : DecidableEq V)
  | k + 1 =>
    let _ := instDecidableEqVNode (V := V) k
    let _ := Sym2.Rel.setoid (VNode V k)
    have : DecidableRel (Sym2.Rel (VNode V k)) := fun p q ↦
      decidable_of_iff (p = q ∨ p = q.swap) Sym2.rel_iff'.symm
    @Quotient.decidableEq (VNode V k × VNode V k) (Sym2.Rel.setoid (VNode V k)) _

/-- Complete union $\mathcal{U}_e$ (`MainScript-July.tex` L273–277): base vertices reachable from
a level-`k` node `e : VNode V k` (singleton `{v}` at `k = 0`). -/
def completeUnion {V : Type*} [DecidableEq V] : (k : ℕ) → VNode V k → Finset V
  | 0, v => {v}
  | k + 1, e =>
    Sym2.lift ⟨fun a b ↦ completeUnion k a ∪ completeUnion k b,
      fun _ _ ↦ Finset.union_comm _ _⟩ e

@[simp]
lemma completeUnion_zero {V : Type*} [DecidableEq V] (v : V) :
    completeUnion 0 v = {v} := (rfl)

@[simp]
lemma completeUnion_succ {V : Type*} [DecidableEq V] (k : ℕ) (a b : VNode V k) :
    completeUnion (k + 1) s(a, b) = completeUnion k a ∪ completeUnion k b := (rfl)

/-- Conditioning set $\mathcal{D}_e := \mathcal{U}_{v_1} \cap \mathcal{U}_{v_2}$ for a level-`k`
edge `e = s(v₁, v₂) : VNode V (k + 1)` (`MainScript-July.tex` L277). -/
def conditioningSet {V : Type*} [DecidableEq V] (k : ℕ) (e : VNode V (k + 1)) : Finset V :=
  Sym2.lift ⟨fun a b ↦ completeUnion k a ∩ completeUnion k b,
    fun _ _ ↦ Finset.inter_comm _ _⟩ e

@[simp]
lemma conditioningSet_mk {V : Type*} [DecidableEq V] (k : ℕ) (a b : VNode V k) :
    conditioningSet k s(a, b) = completeUnion k a ∩ completeUnion k b := (rfl)

/-- Unordered pair of conditioned singletons/sets
`{U_{v₁} \ D_e, U_{v₂} \ D_e}` for `e = s(v₁, v₂)` (`MainScript-July.tex` L277). -/
def conditionedPairSets {V : Type*} [DecidableEq V] (k : ℕ) (e : VNode V (k + 1)) :
    Sym2 (Finset V) :=
  Sym2.map (fun v ↦ completeUnion k v \ conditioningSet k e) e

@[simp]
lemma conditionedPairSets_mk {V : Type*} [DecidableEq V] (k : ℕ) (a b : VNode V k) :
    conditionedPairSets k s(a, b) =
      s(completeUnion k a \ (completeUnion k a ∩ completeUnion k b),
        completeUnion k b \ (completeUnion k a ∩ completeUnion k b)) := (rfl)

/-- Union of the two conditioned variables of edge `e`:
`completeUnion (k + 1) e \ conditioningSet k e`. For a valid R-vine edge this has cardinality `2`.
-/
def conditionedVerts {V : Type*} [DecidableEq V] (k : ℕ) (e : VNode V (k + 1)) : Finset V :=
  completeUnion (k + 1) e \ conditioningSet k e

theorem conditionedVerts_def {V : Type*} [DecidableEq V] (k : ℕ) (e : VNode V (k + 1)) :
    conditionedVerts k e = completeUnion (k + 1) e \ conditioningSet k e := (rfl)

/-! ### 2. Finite R-Vine Data (`PreVine`, `IsRVine`) -/

/-- Raw hierarchical edge-set data for `m` trees over base finite vertex set `verts0`. -/
structure PreVine (V : Type*) [DecidableEq V] (m : ℕ) where
  /-- Base finite vertex finset `V₁` at tree level `0`. -/
  verts0 : Finset V
  /-- Hierarchical edge finsets `E_{k+1}` at tree level `k : Fin m`. -/
  edges : (k : Fin m) → Finset (VNode V (k.1 + 1))

/-- Level-`k` vertex finset of a `PreVine`: `verts0` at `k = 0`, `edges ⟨k - 1, _⟩` at `k > 0`.
-/
def PreVine.verts {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m) :
    (k : ℕ) → Finset (VNode V k)
  | 0 => P.verts0
  | k + 1 => if hk : k < m then P.edges ⟨k, hk⟩ else ∅

@[simp]
lemma PreVine.verts_zero {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m) :
    P.verts 0 = P.verts0 := (rfl)

@[simp]
lemma PreVine.verts_succ_of_lt {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m)
    {k : ℕ} (hk : k < m) : P.verts (k + 1) = P.edges ⟨k, hk⟩ := by
  simp [PreVine.verts, hk]

/-- Simple graph on `↥(P.verts k.1)` formed by `P.edges k`. -/
def PreVine.levelGraph {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m)
    (k : Fin m) : SimpleGraph (P.verts k.1) where
  Adj u v := u.1 ≠ v.1 ∧ s(u.1, v.1) ∈ P.edges k
  symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, by simpa [Sym2.eq_swap] using huv.2⟩⟩
  loopless := ⟨fun _ hu ↦ hu.1 rfl⟩

@[simp]
lemma PreVine.levelGraph_adj {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m)
    (k : Fin m) (u v : P.verts k.1) :
    (P.levelGraph k).Adj u v ↔ u.1 ≠ v.1 ∧ s(u.1, v.1) ∈ P.edges k := Iff.rfl

/-- Regular vine (`R-vine`) axioms on `P : PreVine V m`: base cardinality `m + 1`, non-diagonal
edges inside `verts k`, each `levelGraph k` is a tree, and the proximity condition for `k ≥ 1`. -/
structure IsRVine {V : Type*} [DecidableEq V] {m : ℕ} (P : PreVine V m) : Prop where
  verts0_card : P.verts0.card = m + 1
  edge_nondiag : ∀ (k : Fin m), ∀ e ∈ P.edges k, ¬ e.IsDiag
  edge_verts : ∀ (k : Fin m), ∀ e ∈ P.edges k, ∀ u ∈ e, u ∈ P.verts k.1
  isTree : ∀ k : Fin m, (P.levelGraph k).IsTree
  proximity : ∀ (k : Fin m) (hk : 1 ≤ k.1), ∀ e ∈ P.edges k,
    let j := k.1 - 1
    have hj : k.1 = j + 1 := (Nat.sub_add_cancel hk).symm
    ∀ a b : VNode V (j + 1), e = hj ▸ s(a, b) → ∃ w : VNode V j, w ∈ a ∧ w ∈ b

/-! ### 3. Time-Shift Translation Equivalence & S-Vine (`Definition 1`) -/

/-- Time shift `(t, j) ↦ (t + τ, j)` on `ℤ × Fin K` (`MainScript-July.tex` L378; cf. L269
typo `(0, τ)`). -/
def shiftVertex {K : ℕ} (τ : ℤ) (v : ℤ × Fin K) : ℤ × Fin K :=
  (v.1 + τ, v.2)

@[simp]
lemma shiftVertex_apply {K : ℕ} (τ : ℤ) (t : ℤ) (j : Fin K) :
    shiftVertex τ (t, j) = (t + τ, j) := (rfl)

/-- Additive integer shift `(t, j) ↦ (t + τ, j)` lifted to level-`k` vine nodes. -/
def timeShiftNode {K : ℕ} (τ : ℤ) : {k : ℕ} → VNode (ℤ × Fin K) k → VNode (ℤ × Fin K) k
  | 0, v => shiftVertex τ v
  | _ + 1, e => Sym2.map (timeShiftNode τ) e

@[simp]
lemma timeShiftNode_zero {K : ℕ} (τ : ℤ) (v : ℤ × Fin K) :
    timeShiftNode τ (k := 0) v = shiftVertex τ v := (rfl)

@[simp]
lemma timeShiftNode_succ {K : ℕ} (τ : ℤ) {k : ℕ} (a b : VNode (ℤ × Fin K) k) :
    timeShiftNode τ (k := k + 1) s(a, b) = s(timeShiftNode τ a, timeShiftNode τ b) :=
  (rfl)

/-- Translation equivalence `e ~ e'` (`MainScript-July.tex` L378–383): `e'` is obtained from `e`
by shifting all time indices by an integer lag `τ : ℤ`. -/
def translationEquiv {K k : ℕ} (e e' : VNode (ℤ × Fin K) (k + 1)) : Prop :=
  ∃ τ : ℤ, timeShiftNode τ e = e'

theorem translationEquiv_def {K k : ℕ} (e e' : VNode (ℤ × Fin K) (k + 1)) :
    translationEquiv e e' ↔ ∃ τ : ℤ, timeShiftNode τ e = e' := Iff.rfl

/-- Translation equivalence class `[e] := {e' | e ~ e'}` (`MainScript-July.tex` L382). -/
def translationEquivClass {K k : ℕ} (e : VNode (ℤ × Fin K) (k + 1)) :
    Set (VNode (ℤ × Fin K) (k + 1)) :=
  {e' | translationEquiv e e'}

theorem translationEquivClass_def {K k : ℕ} (e : VNode (ℤ × Fin K) (k + 1)) :
    translationEquivClass e = {e' | translationEquiv e e'} := (rfl)

/-- Finite horizon vertex window `[0, p] × Fin K` of `(p + 1) * K` factor coordinates. -/
def windowVerts (K p : ℕ) : Finset (ℤ × Fin K) :=
  (Finset.Icc (0 : ℤ) p) ×ˢ (Finset.univ : Finset (Fin K))

theorem windowVerts_def (K p : ℕ) :
    windowVerts K p = (Finset.Icc (0 : ℤ) p) ×ˢ (Finset.univ : Finset (Fin K)) := (rfl)

theorem card_windowVerts (K p : ℕ) : (windowVerts K p).card = (p + 1) * K := by
  rw [windowVerts, Finset.card_product, Int.card_Icc, Finset.card_fin]
  have h1 : (p : ℤ) + 1 - 0 = ((p + 1 : ℕ) : ℤ) := by omega
  rw [h1, Int.toNat_natCast]

/-- Stationarity (translation invariance) of a finite-horizon `PreVine` on `ℤ × Fin K`: whenever
an edge `e ∈ P.edges k` shifts by `τ` with complete union inside `P.verts0`, the shifted edge
belongs to `P.edges k`. -/
def IsWindowTranslationInvariant {K m : ℕ} (P : PreVine (ℤ × Fin K) m) : Prop :=
  ∀ (k : Fin m), ∀ e ∈ P.edges k, ∀ (τ : ℤ),
    (∀ v ∈ completeUnion (k.1 + 1) (timeShiftNode τ e), v ∈ P.verts0) →
    timeShiftNode τ e ∈ P.edges k

theorem isWindowTranslationInvariant_def {K m : ℕ} (P : PreVine (ℤ × Fin K) m) :
    IsWindowTranslationInvariant P ↔
      ∀ (k : Fin m), ∀ e ∈ P.edges k, ∀ (τ : ℤ),
        (∀ v ∈ completeUnion (k.1 + 1) (timeShiftNode τ e), v ∈ P.verts0) →
        timeShiftNode τ e ∈ P.edges k := Iff.rfl

/-- Finite-horizon S-vine of dimension `K` and Markov order `p`: an R-vine on `windowVerts K p`
with `(p + 1) * K - 1` trees (`Def 1`, `\label{as1}` repaired from `Kp - 1`) that is window
translation-invariant. -/
structure SVine (K p : ℕ) where
  /-- Underlying `((p + 1) * K - 1)`-tree pre-vine over `(ℤ × Fin K)`. -/
  vine : PreVine (ℤ × Fin K) ((p + 1) * K - 1)
  verts0_eq : vine.verts0 = windowVerts K p
  isRVine : IsRVine vine
  transInv : IsWindowTranslationInvariant vine

/-! ### 4. Copula Assignment & Realization (`Definition 1`, `Proposition C.1`) -/

/-- Oriented pair-copula assignment on `PreVine V m`, assigning a `Copula` to ordered
conditioned endpoints `(u, v)` at level `k` and respecting `c(v, u) = (c(u, v)).swap`. -/
structure VineCopulaFamily (V : Type*) [DecidableEq V] {m : ℕ} (P : PreVine V m) where
  /-- Oriented bivariate copula assigned to `(u, v)` at tree level `k`. -/
  copula : Fin m → V → V → ProbabilityTheory.Copula
  symm : ∀ k u v, copula k v u = (copula k u v).swap

/-- Translation invariance of pair copulas (`Def 1(iv)`, `MainScript-July.tex` L269, L376–379):
for translation-equivalent edges `e, e' ∈ P.edges k` whose conditioned pair and conditioning set
translate together by `τ` (`conditionedVerts k.1 e = {u, v}`,
`conditionedVerts k.1 e' = {shiftVertex τ u, shiftVertex τ v}`, and
`conditioningSet k.1 e' = (conditioningSet k.1 e).image (shiftVertex τ)`), the corresponding pair
copulas coincide: `C.copula k (shiftVertex τ u) (shiftVertex τ v) = C.copula k u v`. -/
def VineCopulaFamily.IsTranslationInvariant {K m : ℕ} {P : PreVine (ℤ × Fin K) m}
    (C : VineCopulaFamily (ℤ × Fin K) P) : Prop :=
  ∀ (k : Fin m), ∀ e ∈ P.edges k, ∀ e' ∈ P.edges k, ∀ (u v : ℤ × Fin K) (τ : ℤ),
    conditionedVerts k.1 e = {u, v} → u ≠ v →
    conditionedVerts k.1 e' = {shiftVertex τ u, shiftVertex τ v} →
    conditioningSet k.1 e' = (conditioningSet k.1 e).image (shiftVertex τ) →
    C.copula k (shiftVertex τ u) (shiftVertex τ v) = C.copula k u v

theorem vineCopulaFamily_isTranslationInvariant_def {K m : ℕ} {P : PreVine (ℤ × Fin K) m}
    (C : VineCopulaFamily (ℤ × Fin K) P) :
    C.IsTranslationInvariant ↔
      ∀ (k : Fin m), ∀ e ∈ P.edges k, ∀ e' ∈ P.edges k, ∀ (u v : ℤ × Fin K) (τ : ℤ),
        conditionedVerts k.1 e = {u, v} → u ≠ v →
        conditionedVerts k.1 e' = {shiftVertex τ u, shiftVertex τ v} →
        conditioningSet k.1 e' = (conditioningSet k.1 e).image (shiftVertex τ) →
        C.copula k (shiftVertex τ u) (shiftVertex τ v) = C.copula k u v := Iff.rfl

/-- A random vector `X : Ω → V → ℝ` under probability measure `μ` realizes `(P, C)` via Sklar's
representation: at tree `0`, each edge `{u, v}` has pair copula `C.copula 0 u v`; at tree `k ≥ 1`,
for `(μ.map X_D)`-a.e. conditioning realization `x_D`, the regular conditional distribution
`condDistrib (X_u, X_v) X_D μ x_D` has atomless marginals and pair copula `C.copula k u v`. -/
structure IsVineCopulaRealization {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → V → ℝ) (P : PreVine V m) (C : VineCopulaFamily V P) : Prop where
  measurable_coord : ∀ v ∈ P.verts0, Measurable (fun ω ↦ X ω v)
  atomless_marginal : ∀ v ∈ P.verts0, NullSingletonClass (μ.map (fun ω ↦ X ω v))
  tree0_copula : ∀ h0 : 0 < m, ∀ e ∈ P.edges ⟨0, h0⟩, ∀ u v : V,
    u ∈ P.verts0 → v ∈ P.verts0 →
    conditionedVerts 0 e = {u, v} → u ≠ v →
    ∀ x y : ℝ,
      jointCdf (μ.map (fun ω ↦ (X ω u, X ω v))) x y =
        (C.copula ⟨0, h0⟩ u v)
          (cdfUnit (μ.map (fun ω ↦ X ω u)) x)
          (cdfUnit (μ.map (fun ω ↦ X ω v)) y)
  tree_cond_copula : ∀ k : Fin m, 1 ≤ k.1 → ∀ e ∈ P.edges k, ∀ u v : V,
    conditionedVerts k.1 e = {u, v} → u ≠ v →
    let D := conditioningSet k.1 e
    let ZD : Ω → (↥D → ℝ) := fun ω d ↦ X ω d.1
    let κ := ProbabilityTheory.condDistrib (fun ω ↦ (X ω u, X ω v)) ZD μ
    ∀ᵐ xD ∂(μ.map ZD),
      NullSingletonClass (κ xD).fst ∧ NullSingletonClass (κ xD).snd ∧
        ∀ x y : ℝ,
          jointCdf (κ xD) x y =
            (C.copula k u v) (cdfUnit (κ xD).fst x) (cdfUnit (κ xD).snd y)

/-- Factor process `(F_t)_{t}` on `(Ω, μ)` follows a Markovian S-vine copula model of order `p`
(`Def 1`): on every consecutive `(p + 1)`-step window `[0, p]`, the stacked vector
`(F_{t+s, j})_{(s, j) ∈ windowVerts K p}` realizes `(S.vine, C)` with translation-invariant
pair copulas `C` and the `p`-th-order Markov conditional independence property. -/
structure IsMarkovianSVineModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K p : ℕ) (F : ℤ → Ω → Fin K → ℝ)
    (S : SVine K p) (C : VineCopulaFamily (ℤ × Fin K) S.vine) : Prop where
  transInv_copula : C.IsTranslationInvariant
  realization : ∀ t₀ : ℤ,
    IsVineCopulaRealization μ (fun ω v ↦ F (t₀ + v.1) ω v.2) S.vine C
  markov_order : ∀ t : ℤ,
    let past : Ω → ({s : ℤ // s < t} → Fin K → ℝ) := fun ω s ↦ F s.1 ω
    let recent : Ω → (Fin p → Fin K → ℝ) := fun ω j ↦ F (t - ((j.1 : ℤ) + 1)) ω
    ∀ᵐ x ∂(μ.map past),
      ProbabilityTheory.condDistrib (fun ω ↦ F t ω) past μ x =
        ProbabilityTheory.condDistrib (fun ω ↦ F t ω) recent μ
          (fun j ↦ x ⟨t - ((j.1 : ℤ) + 1), by omega⟩)

/-! ### 5. Spherical Rotation Matrix Parametrization (`eq. (C.2)`) -/

/-- Unit vector in `ℝ^K` parameterized by `K - 1` spherical angles (`MainScript-July.tex`
L1845–1850). For `K = 1`, yields the scalar `1`. -/
def sphericalUnitVec (K : ℕ) (θ : Fin (K - 1) → ℝ) (r : Fin K) : ℝ :=
  if hr : r.1 < K - 1 then
    (∏ s : Fin r.1, Real.cos (θ ⟨s.1, lt_trans s.2 hr⟩)) * Real.sin (θ ⟨r.1, hr⟩)
  else
    ∏ s : Fin (K - 1), Real.cos (θ s)

theorem sphericalUnitVec_def (K : ℕ) (θ : Fin (K - 1) → ℝ) (r : Fin K) :
    sphericalUnitVec K θ r =
      if hr : r.1 < K - 1 then
        (∏ s : Fin r.1, Real.cos (θ ⟨s.1, lt_trans s.2 hr⟩)) * Real.sin (θ ⟨r.1, hr⟩)
      else
        ∏ s : Fin (K - 1), Real.cos (θ s) := (rfl)

/-- Spherical rotation matrix `H(θ_H) : Matrix (Fin K) (Fin K) ℝ` whose `i`-th column is
`sphericalUnitVec K (θ i)` (`eq. (C.2)` / `\label{eq.rep}`, L1845–1850). -/
def sphericalRotMatrix (K : ℕ) (θ : Fin K → Fin (K - 1) → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun r i ↦ sphericalUnitVec K (θ i) r

theorem sphericalRotMatrix_def (K : ℕ) (θ : Fin K → Fin (K - 1) → ℝ) :
    sphericalRotMatrix K θ = Matrix.of fun r i ↦ sphericalUnitVec K (θ i) r := (rfl)

@[simp]
lemma sphericalRotMatrix_apply (K : ℕ) (θ : Fin K → Fin (K - 1) → ℝ) (r i : Fin K) :
    sphericalRotMatrix K θ r i = sphericalUnitVec K (θ i) r := (rfl)

end Papers.arxiv_2508_11619
