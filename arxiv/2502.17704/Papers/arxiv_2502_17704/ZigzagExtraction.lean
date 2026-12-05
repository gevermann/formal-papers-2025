module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17704.Lifting
public import Papers.arxiv_2502_17704.ApexCharacterization

/-!
# Zigzag Representatives via Subdivision Extraction

Formalization of Section 7 (`Zigzag Representatives`) of Tamal K. Dey, Tao Hou, and Dmitriy
Morozov, *Apex Representatives* (`arXiv:2502.17704v1`): subdivided prism complex
`splitPrismChainComplex K R i` at `x = i + ε ∈ (i, i + 1)`, subdivision chain map
`subdivideChainMap`, lattice subcomplexes (`splitLeI`, `splitGeX`, `splitLeX`, `splitSliceX`),
three-map extraction composite (`subdivideHomologyMap*`, `splitConnectingToSlice`,
`splitSliceToAtTimeLeft/Right`), explicit zigzag representatives `zigzagSliceRight`/`Left`, and
zigzag compatibility at all odd and even vertices, under standard Lean axioms. -/

public section
noncomputable section
namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open SemiSimplicialSet (boundary face chainComplex boundary_single_one chainComplex_d)
open SemiSimplicialSet.Subcomplex (chainSubcomplex_level chainSubcomplex_mono)
open ZigzagDeltaComplex (mem_atTime_iff atTime_even_le_succ)
open ChainSubcomplex (IsRelCycle relChainComplex relHomology relHomologyClass relHomologyMap
  isRelCycle_iff isRelCycle_iff_succ level_top level_bot level_sup level_inf relHomologyClass_def
  relHomologyClass_eq_iff relHomologyMap_def relHomologyMap_relHomologyClass
  tripleConnecting tripleConnecting_relHomologyClass toChainComplex_X toChainComplex_d
  relChainMap relChainMap_f_mk)
universe v u

/-! ### 1. Subdivided Prism `SplitPrismCell` at `x ∈ (i, i + 1)` and Chain Map -/
/-- `p`-cell of the prism complex subdivided at `x = i + ε ∈ (i, i + 1)` (`Section 7`):
vertical `σ × t`/`σ × x` and horizontal `[k, k + 1]` (`k ≠ i`), `[i, x]`, `[x, i + 1]`. -/
inductive SplitPrismCell (K : ZigzagDeltaComplex.{u}) (i : ℤ) : ℕ → Type u where
  /-- Vertical `p`-cell `σ × t` at integer time `t ∈ T(σ)`. -/
  | vert {p : ℕ} (σ : K.Simplex p) (t : ℤ) (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
      SplitPrismCell K i p
  /-- Vertical `p`-cell `σ × x` at the subdivision point `x ∈ (i, i + 1)`. -/
  | vertMid {p : ℕ} (σ : K.Simplex p) (hmin : K.minTime σ ≤ i) (hmax : i + 1 ≤ K.maxTime σ) :
      SplitPrismCell K i p
  /-- Horizontal `(q + 1)`-cell `σ × [k, k + 1]` with `k ≠ i`. -/
  | horizOther {q : ℕ} (σ : K.Simplex q) (k : ℤ) (hne : k ≠ i)
      (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) : SplitPrismCell K i (q + 1)
  /-- Left subdivided horizontal `(q + 1)`-cell `σ × [i, x]`. -/
  | horizLeft {q : ℕ} (σ : K.Simplex q) (hmin : K.minTime σ ≤ i) (hmax : i + 1 ≤ K.maxTime σ) :
      SplitPrismCell K i (q + 1)
  /-- Right subdivided horizontal `(q + 1)`-cell `σ × [x, i + 1]`. -/
  | horizRight {q : ℕ} (σ : K.Simplex q) (hmin : K.minTime σ ≤ i) (hmax : i + 1 ≤ K.maxTime σ) :
      SplitPrismCell K i (q + 1)
/-- Degree-`p` `R`-chains of the subdivided prism complex at `x ∈ (i, i + 1)`. -/
abbrev SplitPrismChain (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (i : ℤ) (p : ℕ) :
    Type (max u v) := SplitPrismCell K i p →₀ R
private theorem linear_mem_on_supported {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M]
    [Module R M] {s : Set α} {T : Submodule R M} (f : (α →₀ R) →ₗ[R] M)
    (h : ∀ c ∈ s, f (Finsupp.single c 1) ∈ T) {x : α →₀ R} (hx : x ∈ Finsupp.supported R R s) :
    f x ∈ T := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun c hc ↦ ?_
  rw [← mul_one (x c), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact Submodule.smul_mem _ _ (h c (hx hc))
private theorem linear_mem_univ {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M] [Module R M]
    {T : Submodule R M} (f : (α →₀ R) →ₗ[R] M) (h : ∀ c, f (Finsupp.single c 1) ∈ T) (x) :
    f x ∈ T := linear_mem_on_supported f (fun c _ ↦ h c) (s := Set.univ) (by simp)
private theorem linear_eq_on_supported {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M]
    [Module R M] {s : Set α} {f g : (α →₀ R) →ₗ[R] M}
    (h : ∀ c ∈ s, f (Finsupp.single c 1) = g (Finsupp.single c 1))
    {x : α →₀ R} (hx : x ∈ Finsupp.supported R R s) : f x = g x :=
  sub_eq_zero.1 <| (Submodule.mem_bot R).1 <| linear_mem_on_supported (f - g)
    (fun c hc ↦ (Submodule.mem_bot R).2 <| sub_eq_zero.2 (h c hc)) hx
private theorem linear_eq_univ {α M : Type*} {R : Type v} [Ring R] [AddCommGroup M] [Module R M]
    (f g : (α →₀ R) →ₗ[R] M) (h : ∀ c, f (Finsupp.single c 1) = g (Finsupp.single c 1)) (x) :
    f x = g x := linear_eq_on_supported (fun c _ ↦ h c) (s := Set.univ) (by simp)
section SplitPrismComplex
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (i : ℤ)
/-- Cellular boundary of a `(p + 1)`-cell of the subdivided prism complex. -/
def splitPrismBoundaryCell : (p : ℕ) → SplitPrismCell K i (p + 1) → SplitPrismChain K R i p
  | p, .vert σ t h1 h2 => ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
      (.vert (face K.complex r σ) t ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1
  | p, .vertMid σ h1 h2 => ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single
      (.vertMid (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1
  | 0, .horizOther σ k _ h1 h2 => Finsupp.single (.vert σ (k + 1) (by omega) h2) 1 -
      Finsupp.single (.vert σ k h1 (by omega)) 1
  | q + 1, .horizOther σ k hne h1 h2 => Finsupp.single (.vert σ (k + 1) (by omega) h2) 1 -
      Finsupp.single (.vert σ k h1 (by omega)) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) •
        Finsupp.single (.horizOther (face K.complex r σ) k hne
          ((K.face_minTime_le r σ).trans h1) (h2.trans (K.face_maxTime_ge r σ))) 1
  | 0, .horizLeft σ h1 h2 =>
      Finsupp.single (.vertMid σ h1 h2) 1 - Finsupp.single (.vert σ i h1 (by omega)) 1
  | q + 1, .horizLeft σ h1 h2 => Finsupp.single (.vertMid σ h1 h2) 1 -
      Finsupp.single (.vert σ i h1 (by omega)) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) •
        Finsupp.single (.horizLeft (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
          (h2.trans (K.face_maxTime_ge r σ))) 1
  | 0, .horizRight σ h1 h2 =>
      Finsupp.single (.vert σ (i + 1) (by omega) h2) 1 - Finsupp.single (.vertMid σ h1 h2) 1
  | q + 1, .horizRight σ h1 h2 => Finsupp.single (.vert σ (i + 1) (by omega) h2) 1 -
      Finsupp.single (.vertMid σ h1 h2) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) •
        Finsupp.single (.horizRight (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
          (h2.trans (K.face_maxTime_ge r σ))) 1
/-- Evaluation of `splitPrismBoundaryCell` on `vert`. -/
@[simp] theorem splitPrismBoundaryCell_vert (p : ℕ) (σ : K.Simplex (p + 1)) (t : ℤ)
    (h1 : K.minTime σ ≤ t) (h2 : t ≤ K.maxTime σ) : splitPrismBoundaryCell K R i p
      (.vert σ t h1 h2) = ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (.vert
        (face K.complex r σ) t ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on `vertMid`. -/
@[simp] theorem splitPrismBoundaryCell_vertMid (p : ℕ) (σ : K.Simplex (p + 1))
    (h1 : K.minTime σ ≤ i) (h2 : i + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i p
      (.vertMid σ h1 h2) = ∑ r : Fin (p + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (.vertMid
        (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `1`-dimensional `horizOther` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizOther_zero (σ : K.Simplex 0) (k : ℤ) (hne : k ≠ i)
    (h1 : K.minTime σ ≤ k) (h2 : k + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i 0
      (.horizOther σ k hne h1 h2) = Finsupp.single (.vert σ (k + 1) (by omega) h2) 1 -
        Finsupp.single (.vert σ k h1 (by omega)) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `(q + 2)`-dimensional `horizOther` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizOther_succ (q : ℕ) (σ : K.Simplex (q + 1)) (k : ℤ)
    (hne : k ≠ i) (h1 : K.minTime σ ≤ k) (h2 : k + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i
      (q + 1) (.horizOther σ k hne h1 h2) = Finsupp.single (.vert σ (k + 1) (by omega) h2) 1 -
        Finsupp.single (.vert σ k h1 (by omega)) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) •
        Finsupp.single (.horizOther (face K.complex r σ) k hne ((K.face_minTime_le r σ).trans h1)
          (h2.trans (K.face_maxTime_ge r σ))) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `1`-dimensional `horizLeft` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizLeft_zero (σ : K.Simplex 0)
    (h1 : K.minTime σ ≤ i) (h2 : i + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i 0
      (.horizLeft σ h1 h2) = Finsupp.single (.vertMid σ h1 h2) 1 -
        Finsupp.single (.vert σ i h1 (by omega)) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `(q + 2)`-dimensional `horizLeft` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizLeft_succ (q : ℕ) (σ : K.Simplex (q + 1))
    (h1 : K.minTime σ ≤ i) (h2 : i + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i (q + 1)
      (.horizLeft σ h1 h2) = Finsupp.single (.vertMid σ h1 h2) 1 - Finsupp.single (.vert σ i h1
        (by omega)) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (.horizLeft
        (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `1`-dimensional `horizRight` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizRight_zero (σ : K.Simplex 0)
    (h1 : K.minTime σ ≤ i) (h2 : i + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i 0
      (.horizRight σ h1 h2) = Finsupp.single (.vert σ (i + 1) (by omega) h2) 1 -
        Finsupp.single (.vertMid σ h1 h2) 1 := by rw [splitPrismBoundaryCell]
/-- Evaluation of `splitPrismBoundaryCell` on a `(q + 2)`-dimensional `horizRight` cell. -/
@[simp] theorem splitPrismBoundaryCell_horizRight_succ (q : ℕ) (σ : K.Simplex (q + 1))
    (h1 : K.minTime σ ≤ i) (h2 : i + 1 ≤ K.maxTime σ) : splitPrismBoundaryCell K R i (q + 1)
      (.horizRight σ h1 h2) = Finsupp.single (.vert σ (i + 1) (by omega) h2) 1 - Finsupp.single
        (.vertMid σ h1 h2) 1 - ∑ r : Fin (q + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (.horizRight
        (face K.complex r σ) ((K.face_minTime_le r σ).trans h1)
        (h2.trans (K.face_maxTime_ge r σ))) 1 := by rw [splitPrismBoundaryCell]
/-- Linear boundary operator on subdivided prism chains. -/
def splitPrismBoundary (p : ℕ) : SplitPrismChain K R i (p + 1) →ₗ[R] SplitPrismChain K R i p :=
  Finsupp.linearCombination R (splitPrismBoundaryCell K R i p)
/-- Definitional unfolding of `splitPrismBoundary`. -/
theorem splitPrismBoundary_def (p : ℕ) : splitPrismBoundary K R i p =
    Finsupp.linearCombination R (splitPrismBoundaryCell K R i p) := by rw [splitPrismBoundary]
/-- Action of `splitPrismBoundary` on a basis cell `Finsupp.single c r`. -/
@[simp] theorem splitPrismBoundary_single (p : ℕ) (c : SplitPrismCell K i (p + 1)) (r : R) :
    splitPrismBoundary K R i p (Finsupp.single c r) = r • splitPrismBoundaryCell K R i p c := by
  rw [splitPrismBoundary_def, Finsupp.linearCombination_single]
/-- Action of `splitPrismBoundary` on a unit basis cell. -/
theorem splitPrismBoundary_single_one (p : ℕ) (c : SplitPrismCell K i (p + 1)) :
    splitPrismBoundary K R i p (Finsupp.single c 1) = splitPrismBoundaryCell K R i p c := by simp
private theorem sum_face_face_eq_zero {d q : ℕ} (σ : K.Simplex (q + 2)) {a b : ℤ}
    (ha : K.minTime σ ≤ a) (hb : b ≤ K.maxTime σ)
    (g : ∀ τ : K.Simplex q, K.minTime τ ≤ a ∧ b ≤ K.maxTime τ → SplitPrismCell K i d) :
    (∑ r : Fin (q + 3), (-1 : R) ^ (r : ℕ) • ∑ s : Fin (q + 2),
      Finsupp.single (g _ ⟨(K.face_minTime_le s _).trans ((K.face_minTime_le r _).trans ha),
        (hb.trans (K.face_maxTime_ge r _)).trans (K.face_maxTime_ge s _)⟩)
        ((-1 : R) ^ (s : ℕ))) = 0 := by
  classical
  let f : K.Chain R q →ₗ[R] SplitPrismChain K R i d := Finsupp.linearCombination R fun τ ↦
    if h : K.minTime τ ≤ a ∧ b ≤ K.maxTime τ then Finsupp.single (g τ h) (1 : R) else 0
  have hL := congrArg f
    (SemiSimplicialSet.boundary_boundary_apply K.complex R q (Finsupp.single σ (1 : R)))
  simp only [f, boundary_single_one, map_sum, map_smul, map_zero,
    Finsupp.linearCombination_single, one_smul] at hL
  refine (Finset.sum_congr rfl fun r _ ↦ congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)).trans hL
  conv_lhs => rw [← mul_one ((-1 : R) ^ (s : ℕ)), ← smul_eq_mul, ← Finsupp.smul_single]
  congr 1; exact (dite_eq_left_iff.mpr fun h ↦ absurd ⟨(K.face_minTime_le s _).trans
    ((K.face_minTime_le r _).trans ha), (hb.trans (K.face_maxTime_ge r _)).trans
    (K.face_maxTime_ge s _)⟩ h).symm
/-- Vanishing of consecutive subdivided prism boundaries: `∂_p ∘ ∂_{p+1} = 0`. -/
@[simp] theorem splitPrismBoundary_comp_splitPrismBoundary (p : ℕ) :
    (splitPrismBoundary K R i p).comp (splitPrismBoundary K R i (p + 1)) = 0 := by
  refine LinearMap.ext fun x ↦ linear_eq_univ _ 0 (fun c ↦ ?_) x
  rw [LinearMap.comp_apply, splitPrismBoundary_single_one, LinearMap.zero_apply]; cases c with
  | vert σ t h1 h2 => simp [sum_face_face_eq_zero K R i σ h1 h2 fun τ hτ ↦ .vert τ t hτ.1 hτ.2]
  | vertMid σ h1 h2 => simp [sum_face_face_eq_zero K R i σ h1 h2 fun τ hτ ↦ .vertMid τ hτ.1 hτ.2]
  | horizOther σ k hne h1 h2 =>
      rw [splitPrismBoundaryCell_horizOther_succ]; cases p <;> [(simp [smul_sub]; abel);
        simp [smul_sub, sum_face_face_eq_zero K R i σ h1 h2
          fun τ hτ ↦ .horizOther τ k hne hτ.1 hτ.2]]
  | horizLeft σ h1 h2 =>
      rw [splitPrismBoundaryCell_horizLeft_succ]; cases p <;> [(simp [smul_sub]; abel);
        simp [smul_sub, sum_face_face_eq_zero K R i σ h1 h2 fun τ hτ ↦ .horizLeft τ hτ.1 hτ.2]]
  | horizRight σ h1 h2 =>
      rw [splitPrismBoundaryCell_horizRight_succ]; cases p <;> [(simp [smul_sub]; abel);
        simp [smul_sub, sum_face_face_eq_zero K R i σ h1 h2 fun τ hτ ↦ .horizRight τ hτ.1 hτ.2]]
/-- Elementwise vanishing of consecutive subdivided prism boundaries. -/
@[simp] theorem splitPrismBoundary_splitPrismBoundary_apply (p : ℕ)
    (c : SplitPrismChain K R i (p + 2)) :
    splitPrismBoundary K R i p (splitPrismBoundary K R i (p + 1) c) = 0 :=
  LinearMap.congr_fun (splitPrismBoundary_comp_splitPrismBoundary K R i p) c
/-- Cellular chain complex `C_•(K̄_sub(i, x); R)` of the subdivided prism complex. -/
@[reducible, expose] def splitPrismChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of R (SplitPrismChain K R i p))
    (fun p ↦ ModuleCat.ofHom (splitPrismBoundary K R i p))
    (fun p ↦ ModuleCat.hom_ext (splitPrismBoundary_comp_splitPrismBoundary K R i p))
/-- Degree-`p` module of `splitPrismChainComplex K R i`. -/
theorem splitPrismChainComplex_X (p : ℕ) :
    (splitPrismChainComplex K R i).X p = ModuleCat.of R (SplitPrismChain K R i p) := rfl
/-- Outgoing differential `(p + 1) ⟶ p` of `splitPrismChainComplex K R i`. -/
theorem splitPrismChainComplex_d (p : ℕ) :
    (splitPrismChainComplex K R i).d (p + 1) p = ModuleCat.ofHom (splitPrismBoundary K R i p) :=
  ChainComplex.of_d (fun k ↦ ModuleCat.of R (SplitPrismChain K R i k))
    (fun k ↦ ModuleCat.ofHom (splitPrismBoundary K R i k)) p
/-- Subdivision map on basis cells, splitting `horiz σ i` into `horizLeft σ + horizRight σ`. -/
def subdivideCell : {p : ℕ} → PrismCell K p → SplitPrismChain K R i p
  | _, .vert σ t hmin hmax => Finsupp.single (.vert σ t hmin hmax) 1
  | _, .horiz σ k hmin hmax =>
      if h : k = i then Finsupp.single (.horizLeft σ (h ▸ hmin) (h ▸ hmax)) 1 +
          Finsupp.single (.horizRight σ (h ▸ hmin) (h ▸ hmax)) 1
      else Finsupp.single (.horizOther σ k h hmin hmax) 1
/-- Value of `subdivideCell` on a vertical cell. -/
@[simp] theorem subdivideCell_vert {p : ℕ} (σ : K.Simplex p) (t : ℤ) (hmin : K.minTime σ ≤ t)
    (hmax : t ≤ K.maxTime σ) : subdivideCell K R i (.vert σ t hmin hmax) =
      Finsupp.single (.vert σ t hmin hmax) 1 := by rw [subdivideCell]
/-- Value of `subdivideCell` on a horizontal cell at step `i`. -/
@[simp] theorem subdivideCell_horiz_eq {q : ℕ} (σ : K.Simplex q) (hmin : K.minTime σ ≤ i)
    (hmax : i + 1 ≤ K.maxTime σ) : subdivideCell K R i (.horiz σ i hmin hmax) =
      Finsupp.single (.horizLeft σ hmin hmax) 1 + Finsupp.single (.horizRight σ hmin hmax) 1 := by
  rw [subdivideCell]; split_ifs with h <;> first | rfl | exact False.elim (h rfl)
/-- Value of `subdivideCell` on a horizontal cell at step `k ≠ i`. -/
@[simp] theorem subdivideCell_horiz_ne {q : ℕ} (σ : K.Simplex q) (k : ℤ) (hne : k ≠ i)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) : subdivideCell K R i
      (.horiz σ k hmin hmax) = Finsupp.single (.horizOther σ k hne hmin hmax) 1 := by
  rw [subdivideCell]; split_ifs with h <;> first | exact False.elim (hne h) | rfl
/-- Linear subdivision map `C_p(K̄; R) →ₗ[R] C_p(K̄_sub(i, x); R)`. -/
def subdivideLinear (p : ℕ) : PrismChain K R p →ₗ[R] SplitPrismChain K R i p :=
  Finsupp.linearCombination R (subdivideCell K R i)
/-- Definitional unfolding of `subdivideLinear`. -/
theorem subdivideLinear_def (p : ℕ) : subdivideLinear K R i p =
    Finsupp.linearCombination R (subdivideCell K R i) := by rw [subdivideLinear]
/-- Action of `subdivideLinear` on a basis cell `Finsupp.single c r`. -/
@[simp] theorem subdivideLinear_single (p : ℕ) (c : PrismCell K p) (r : R) :
    subdivideLinear K R i p (Finsupp.single c r) = r • subdivideCell K R i c := by
  rw [subdivideLinear_def, Finsupp.linearCombination_single]
/-- Commutation of `subdivideLinear` with the prism and subdivided prism boundary operators. -/
theorem subdivideLinear_prismBoundary (p : ℕ) (x : PrismChain K R (p + 1)) :
    subdivideLinear K R i p (prismBoundary K R p x) =
      splitPrismBoundary K R i p (subdivideLinear K R i (p + 1) x) := by
  refine linear_eq_univ ((subdivideLinear K R i p).comp (prismBoundary K R p))
    ((splitPrismBoundary K R i p).comp (subdivideLinear K R i (p + 1))) (fun c ↦ ?_) x
  simp only [LinearMap.comp_apply, prismBoundary_single_one, subdivideLinear_single, one_smul]
  cases c with
  | vert σ t _ _ => simp
  | horiz σ k _ _ =>
      by_cases hki : k = i
      · subst k; cases p <;> [simp; (simp only [subdivideCell_horiz_eq, map_add,
          splitPrismBoundary_single_one, prismBoundaryCell_horiz_succ, map_sub, map_sum, map_smul,
          smul_add, subdivideLinear_single, one_smul, subdivideCell_vert, Finset.sum_add_distrib,
          splitPrismBoundaryCell_horizLeft_succ, splitPrismBoundaryCell_horizRight_succ]; abel)]
      · cases p <;> simp [hki]
/-- Subdivision chain map `C_•(K̄; R) ⟶ C_•(K̄_sub(i, x); R)`. -/
def subdivideChainMap : prismChainComplex K R ⟶ splitPrismChainComplex K R i where
  f p := ModuleCat.ofHom (subdivideLinear K R i p)
  comm' _ q hpq := by
    cases hpq; rw [prismChainComplex_d, splitPrismChainComplex_d]
    exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (subdivideLinear_prismBoundary K R i q x).symm
/-- Degree-`p` component of `subdivideChainMap K R i`. -/
@[simp] theorem subdivideChainMap_f (p : ℕ) : (subdivideChainMap K R i).f p =
    ModuleCat.ofHom (subdivideLinear K R i p) := by rw [subdivideChainMap]
end SplitPrismComplex

/-! ### 2. Subcomplexes of the Subdivided Prism and Lattice Identities -/
namespace SplitPrismCell
/-- Cell lies in time region `≤ i` (`splitLeI`). -/
def isLeI {K : ZigzagDeltaComplex.{u}} {i : ℤ} : {p : ℕ} → SplitPrismCell K i p → Prop
  | _, .vert _ t _ _ => t ≤ i | _, .horizOther _ k _ _ _ => k + 1 ≤ i | _, _ => False
/-- Cell lies in time region `≥ x` (`splitGeX`). -/
def isGeX {K : ZigzagDeltaComplex.{u}} {i : ℤ} : {p : ℕ} → SplitPrismCell K i p → Prop
  | _, .vert _ t _ _ => i + 1 ≤ t | _, .vertMid _ _ _ | _, .horizRight _ _ _ => True
  | _, .horizOther _ k _ _ _ => i + 1 ≤ k | _, .horizLeft _ _ _ => False
/-- Cell lies in time region `≤ x` (`splitLeX`). -/
def isLeX {K : ZigzagDeltaComplex.{u}} {i : ℤ} : {p : ℕ} → SplitPrismCell K i p → Prop
  | _, .vert _ t _ _ => t ≤ i | _, .vertMid _ _ _ | _, .horizLeft _ _ _ => True
  | _, .horizOther _ k _ _ _ => k + 1 ≤ i | _, .horizRight _ _ _ => False
/-- Cell lies at the subdivision slice `x` (`splitSliceX`). -/
def isSliceX {K : ZigzagDeltaComplex.{u}} {i : ℤ} : {p : ℕ} → SplitPrismCell K i p → Prop
  | _, .vertMid _ _ _ => True | _, _ => False
end SplitPrismCell
section SplitSubcomplexes
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (i : ℤ)
open SplitPrismCell (isLeI isGeX isLeX isSliceX)
private def splitCellPred (pV pO : ℤ → Prop) (pM pL pR : Prop) :
    {p : ℕ} → SplitPrismCell K i p → Prop
  | _, .vert _ t _ _ => pV t | _, .vertMid _ _ _ => pM
  | _, .horizOther _ k _ _ _ => pO k | _, .horizLeft _ _ _ => pL | _, .horizRight _ _ _ => pR
private theorem splitSubcomplex_d_mem (P : ∀ {p : ℕ}, SplitPrismCell K i p → Prop)
    (pV pO : ℤ → Prop) (pM pL pR : Prop)
    (hP : ∀ {p} (c : SplitPrismCell K i p), P c ↔ splitCellPred K i pV pO pM pL pR c)
    (ho : ∀ k, pO k → pV (k + 1) ∧ pV k) (hl : pL → pM ∧ pV i) (hr : pR → pV (i + 1) ∧ pM)
    (p : ℕ) {x : SplitPrismChain K R i (p + 1)}
    (hx : x ∈ Finsupp.supported R R {c : SplitPrismCell K i (p + 1) | P c}) :
    ((splitPrismChainComplex K R i).d (p + 1) p).hom x ∈
      Finsupp.supported R R {c : SplitPrismCell K i p | P c} := by
  rw [splitPrismChainComplex_d]
  refine linear_mem_on_supported (splitPrismBoundary K R i p) (fun c hc' ↦ ?_) hx
  rw [splitPrismBoundary_single_one]; simp only [hP] at hc'
  have hs {d : SplitPrismCell K i p} (hd : splitCellPred K i pV pO pM pL pR d) :
      Finsupp.single d (1 : R) ∈ Finsupp.supported R R {c : SplitPrismCell K i p | P c} :=
    Finsupp.single_mem_supported R (1 : R) ((hP d).2 hd)
  have hsum {m : ℕ} (f : Fin (m + 2) → SplitPrismCell K i p)
      (hf : ∀ r, splitCellPred K i pV pO pM pL pR (f r)) :
      (∑ r : Fin (m + 2), (-1 : R) ^ (r : ℕ) • Finsupp.single (f r) 1) ∈
        Finsupp.supported R R {d : SplitPrismCell K i p | P d} :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hs (hf r))
  cases c <;> cases p <;> first
    | exact hsum _ fun _ ↦ hc'
    | exact sub_mem (hs (ho _ hc').1) (hs (ho _ hc').2)
    | exact sub_mem (sub_mem (hs (ho _ hc').1) (hs (ho _ hc').2)) (hsum _ fun _ ↦ hc')
    | exact sub_mem (hs (hl hc').1) (hs (hl hc').2)
    | exact sub_mem (sub_mem (hs (hl hc').1) (hs (hl hc').2)) (hsum _ fun _ ↦ hc')
    | exact sub_mem (hs (hr hc').1) (hs (hr hc').2)
    | exact sub_mem (sub_mem (hs (hr hc').1) (hs (hr hc').2)) (hsum _ fun _ ↦ hc')
/-- Subcomplex `K̄_{-1}^i` of the subdivided prism complex. -/
def splitLeI : ChainSubcomplex (splitPrismChainComplex K R i) where
  level p := Finsupp.supported R R {c : SplitPrismCell K i p | c.isLeI}
  d_mem p {_} hx := splitSubcomplex_d_mem K R i (·.isLeI) (· ≤ i) (· + 1 ≤ i) False False False
    (fun c ↦ by cases c <;> rfl) (fun _ hk ↦ ⟨by omega, by omega⟩) False.elim False.elim p hx
/-- Degree-`p` level of `splitLeI K R i`. -/
@[simp] theorem splitLeI_level (p : ℕ) : (splitLeI K R i).level p =
    Finsupp.supported R R {c : SplitPrismCell K i p | c.isLeI} := by rw [splitLeI]
/-- Subcomplex `K̄_x^{n+1}` of the subdivided prism complex (`t ≥ x`). -/
def splitGeX : ChainSubcomplex (splitPrismChainComplex K R i) where
  level p := Finsupp.supported R R {c : SplitPrismCell K i p | c.isGeX}
  d_mem p {_} hx := splitSubcomplex_d_mem K R i (·.isGeX) (i + 1 ≤ ·) (i + 1 ≤ ·) True False True
    (fun c ↦ by cases c <;> rfl) (fun _ hk ↦ ⟨by omega, by omega⟩) False.elim
    (fun _ ↦ ⟨le_rfl, trivial⟩) p hx
/-- Degree-`p` level of `splitGeX K R i`. -/
@[simp] theorem splitGeX_level (p : ℕ) : (splitGeX K R i).level p =
    Finsupp.supported R R {c : SplitPrismCell K i p | c.isGeX} := by rw [splitGeX]
/-- Subcomplex `K̄_{-1}^x` of the subdivided prism complex (`t ≤ x`). -/
def splitLeX : ChainSubcomplex (splitPrismChainComplex K R i) where
  level p := Finsupp.supported R R {c : SplitPrismCell K i p | c.isLeX}
  d_mem p {_} hx := splitSubcomplex_d_mem K R i (·.isLeX) (· ≤ i) (· + 1 ≤ i) True True False
    (fun c ↦ by cases c <;> rfl) (fun _ hk ↦ ⟨by omega, by omega⟩)
    (fun _ ↦ ⟨trivial, le_rfl⟩) False.elim p hx
/-- Degree-`p` level of `splitLeX K R i`. -/
@[simp] theorem splitLeX_level (p : ℕ) : (splitLeX K R i).level p =
    Finsupp.supported R R {c : SplitPrismCell K i p | c.isLeX} := by rw [splitLeX]
/-- Slice subcomplex `K̄_sub[x, x]` of the subdivided prism complex (`vertMid` cells only). -/
def splitSliceX : ChainSubcomplex (splitPrismChainComplex K R i) where
  level p := Finsupp.supported R R {c : SplitPrismCell K i p | c.isSliceX}
  d_mem p {_} hx := splitSubcomplex_d_mem K R i (·.isSliceX) (fun _ ↦ False) (fun _ ↦ False)
    True False False (fun c ↦ by cases c <;> rfl) (fun _ h ↦ h.elim) False.elim False.elim p hx
/-- Degree-`p` level of `splitSliceX K R i`. -/
@[simp] theorem splitSliceX_level (p : ℕ) : (splitSliceX K R i).level p =
    Finsupp.supported R R {c : SplitPrismCell K i p | c.isSliceX} := by rw [splitSliceX]
/-- Relative boundary subcomplex `K̄_{-1}^i ⊔ K̄_x^{n+1}` of `K̄_sub(i, x)`. -/
def splitPairSub : ChainSubcomplex (splitPrismChainComplex K R i) :=
  splitLeI K R i ⊔ splitGeX K R i
/-- Definitional unfolding of `splitPairSub`. -/
theorem splitPairSub_def :
    splitPairSub K R i = splitLeI K R i ⊔ splitGeX K R i := by rw [splitPairSub]
/-- Inclusion `splitLeI ≤ splitLeX`. -/
theorem splitLeI_le_splitLeX : splitLeI K R i ≤ splitLeX K R i := fun _ ↦
  Finsupp.supported_mono fun c _ ↦ by cases c <;> simp_all [isLeI, isLeX]
/-- Inclusion `splitSliceX ≤ splitLeX`. -/
theorem splitSliceX_le_splitLeX : splitSliceX K R i ≤ splitLeX K R i := fun _ ↦
  Finsupp.supported_mono fun c _ ↦ by cases c <;> simp_all [isSliceX, isLeX]
/-- Inclusion `splitSliceX ≤ splitGeX`. -/
theorem splitSliceX_le_splitGeX : splitSliceX K R i ≤ splitGeX K R i := fun _ ↦
  Finsupp.supported_mono fun c _ ↦ by cases c <;> simp_all [isSliceX, isGeX]
/-- Supremum identity `splitLeI ⊔ splitLeX = splitLeX`. -/
theorem splitLeI_sup_splitLeX : splitLeI K R i ⊔ splitLeX K R i = splitLeX K R i :=
  sup_of_le_right (splitLeI_le_splitLeX K R i)
/-- Excision covering identity `splitLeX ⊔ splitGeX = ⊤`. -/
theorem splitLeX_sup_splitGeX : splitLeX K R i ⊔ splitGeX K R i = ⊤ := by
  ext p x; rw [level_sup, level_top, splitLeX_level, splitGeX_level, ← Finsupp.supported_union]
  exact iff_true_intro <| (Finsupp.mem_supported R x).2 fun c _ ↦ by
    cases c <;> simp [isLeX, isGeX] <;> omega
/-- Intersection identity `splitLeX ⊓ splitGeX = splitSliceX`. -/
theorem splitLeX_inf_splitGeX : splitLeX K R i ⊓ splitGeX K R i = splitSliceX K R i := by
  refine ChainSubcomplex.ext fun _ ↦ ?_
  rw [level_inf, splitLeX_level, splitGeX_level, splitSliceX_level, ← Finsupp.supported_inter]
  congr 1; ext c; cases c <;> simp [isLeX, isGeX, isSliceX] <;> omega
/-- Disjointness identity `splitLeI ⊓ splitSliceX = ⊥`. -/
theorem splitLeI_inf_splitSliceX : splitLeI K R i ⊓ splitSliceX K R i = ⊥ := by
  refine ChainSubcomplex.ext fun p ↦ ?_
  rw [level_inf, level_bot, splitLeI_level, splitSliceX_level, ← Finsupp.supported_inter,
    show {c : SplitPrismCell K i p | c.isLeI} ∩ {c : SplitPrismCell K i p | c.isSliceX} = ∅ from
      by ext c; cases c <;> simp [isLeI, isSliceX], Finsupp.supported_empty]
/-- Covering identity `splitLeX ⊔ splitPairSub = ⊤`. -/
theorem splitLeX_sup_splitPairSub : splitLeX K R i ⊔ splitPairSub K R i = ⊤ := by
  rw [splitPairSub_def, ← sup_assoc, sup_comm (splitLeX K R i) (splitLeI K R i),
    splitLeI_sup_splitLeX, splitLeX_sup_splitGeX]
/-- Intersection identity `splitLeX ⊓ splitPairSub = splitLeI ⊔ splitSliceX`. -/
theorem splitLeX_inf_splitPairSub :
    splitLeX K R i ⊓ splitPairSub K R i = splitLeI K R i ⊔ splitSliceX K R i := by
  refine ChainSubcomplex.ext fun _ ↦ ?_
  rw [splitPairSub_def, level_inf, level_sup, level_sup, splitLeX_level, splitLeI_level,
    splitGeX_level, splitSliceX_level, ← Finsupp.supported_union, ← Finsupp.supported_inter,
    ← Finsupp.supported_union]
  congr 1; ext c; cases c <;> simp [isLeX, isLeI, isGeX, isSliceX] <;> omega
private theorem subdivideLinear_mem_split_of_bounds (P : ∀ {p : ℕ}, SplitPrismCell K i p → Prop)
    (b d : ℤ) (hv : ∀ {p} (σ : K.Simplex p) t h1 h2, b ≤ t → t ≤ d → P (.vert σ t h1 h2))
    (ho : ∀ {q} (σ : K.Simplex q) k h1 h2, b ≤ k → k + 1 ≤ d →
      ∃ hne : k ≠ i, P (.horizOther σ k hne h1 h2))
    (p : ℕ) {x : PrismChain K R p} (hx : x ∈ (prismInterlevel K R b d).level p) :
    subdivideLinear K R i p x ∈ Finsupp.supported R R {c : SplitPrismCell K i p | P c} := by
  refine linear_mem_on_supported (subdivideLinear K R i p) (fun c hc ↦ ?_)
    (prismInterlevel_level K R b d p ▸ hx)
  rw [subdivideLinear_single, one_smul]; obtain ⟨hmin, hmax⟩ := hc; cases c with
  | vert σ t _ _ =>
      simp only [PrismCell.timeMin_vert, PrismCell.timeMax_vert] at hmin hmax
      rw [subdivideCell_vert]; exact Finsupp.single_mem_supported R 1 (hv σ t _ _ hmin hmax)
  | horiz σ k _ _ =>
      simp only [PrismCell.timeMin_horiz, PrismCell.timeMax_horiz] at hmin hmax
      obtain ⟨hne, hP⟩ := ho σ k _ _ hmin hmax
      rw [subdivideCell_horiz_ne K R i σ k hne]; exact Finsupp.single_mem_supported R 1 hP
/-- Under `subdivideLinear`, `prismInterlevel K R (-1) b` maps into `splitLeI` when `b ≤ i`. -/
theorem subdivideLinear_mem_splitLeI_of_mem_sublevel {b : ℤ} (hbi : b ≤ i) (p : ℕ)
    {x : PrismChain K R p} (hx : x ∈ (prismInterlevel K R (-1) b).level p) :
    subdivideLinear K R i p x ∈ (splitLeI K R i).level p :=
  subdivideLinear_mem_split_of_bounds K R i (·.isLeI) (-1) b
    (fun _ _ _ _ _ ht ↦ by simp [isLeI]; omega)
    (fun _ k _ _ _ hk ↦ ⟨by omega, by simp [isLeI]; omega⟩) p hx
/-- Under `subdivideLinear`, `prismInterlevel K R d (n + 1)` lands in `splitGeX` (`i + 1 ≤ d`). -/
theorem subdivideLinear_mem_splitGeX_of_mem_superlevel {d : ℤ} (hid : i + 1 ≤ d) (p : ℕ)
    {x : PrismChain K R p} (hx : x ∈ (prismInterlevel K R d ((K.length : ℤ) + 1)).level p) :
    subdivideLinear K R i p x ∈ (splitGeX K R i).level p :=
  subdivideLinear_mem_split_of_bounds K R i (·.isGeX) d ((K.length : ℤ) + 1)
    (fun _ _ _ _ ht _ ↦ by simp [isGeX]; omega)
    (fun _ k _ _ hk _ ↦ ⟨by omega, by simp [isGeX]; omega⟩) p hx
end SplitSubcomplexes

/-! ### 3. Three-Map Composite: Subdivision, Excision + Connecting, and Slice Projection -/
section
variable {R : Type v} [Ring R]
private def relChainMapIsoOfSupInf {C : ChainComplex (ModuleCat.{max u v} R) ℕ}
    {U B X₀ Y₀ : ChainSubcomplex C} (hY : Y₀ ≤ U) (hB : B ≤ X₀) (hU : U ≤ X₀) (hYB : Y₀ ≤ B)
    (hsup : U ⊔ B = X₀) (hinf : U ⊓ B = Y₀) :
    relChainComplex U Y₀ hY ≅ relChainComplex X₀ B hB :=
  have : ∀ n : ℕ, IsIso ((relChainMap hY hB hU hYB).f n) := fun _ ↦
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z₁ z₂ hz ↦ by
      obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
      simp only [relChainMap_f_mk] at hz
      have hq := Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hz)
      exact (Submodule.Quotient.eq _).2 <| Submodule.mem_comap.2
        (by rw [← hinf, level_inf]; exact ⟨sub_mem hx₁ hx₂, hq⟩), fun w ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hsup, level_sup] at hz; rcases Submodule.mem_sup.1 hz with ⟨u, hu, b, hb, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨u, hu⟩, by rw [relChainMap_f_mk]; exact
        (Submodule.Quotient.eq _).2 <| Submodule.mem_comap.2 (by simpa using neg_mem hb)⟩⟩
  have _ := HomologicalComplex.Hom.isIso_of_components (relChainMap hY hB hU hYB)
  asIso (relChainMap hY hB hU hYB)
private theorem relChainMapIsoOfSupInf_inv_relHomologyClass
    {C : ChainComplex (ModuleCat.{max u v} R) ℕ} {U B X₀ Y₀ : ChainSubcomplex C}
    {hY : Y₀ ≤ U} {hB : B ≤ X₀} {hU : U ≤ X₀} {hYB : Y₀ ≤ B} {hsup : U ⊔ B = X₀}
    {hinf : U ⊓ B = Y₀} {n : ℕ} {x : C.X n} (hx : IsRelCycle U Y₀ n x) {y : C.X n}
    (hy : IsRelCycle X₀ B n y) (hxy : x - y ∈ B.level n) :
    (HomologicalComplex.homologyMapIso (relChainMapIsoOfSupInf hY hB hU hYB hsup hinf)
      n).inv.hom (relHomologyClass hB hy) = relHomologyClass hY hx := by
  have h : (HomologicalComplex.homologyMapIso (relChainMapIsoOfSupInf hY hB hU hYB hsup hinf)
      n).hom.hom (relHomologyClass hY hx) = relHomologyClass hB hy := by
    rw [show (HomologicalComplex.homologyMapIso (relChainMapIsoOfSupInf hY hB hU hYB hsup hinf)
        n).hom = relHomologyMap hY hB hU hYB n from by rw [relHomologyMap_def]; rfl,
      relHomologyMap_relHomologyClass, relHomologyClass_eq_iff]
    exact ⟨0, zero_mem _, by simpa using hxy⟩
  rw [← h, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id]; rfl
end
section ThreeMapComposite
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R] (i : ℤ)
private theorem splitPrismChainComplex_d_subdivideLinear (p q : ℕ) (z : PrismChain K R p) :
    ((splitPrismChainComplex K R i).d p q).hom (subdivideLinear K R i p z) =
      subdivideLinear K R i q (((prismChainComplex K R).d p q).hom z) :=
  HomologicalComplex.Hom.comm_apply (subdivideChainMap K R i) p q z
/-- Chain map `(A, B) ⟶ (⊤, splitPairSub)` induced by `subdivideChainMap K R i`. -/
def subdivideToSplitPairChainMap {A B : ChainSubcomplex (prismChainComplex K R)} (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p) :
    relChainComplex A B hBA ⟶ relChainComplex ⊤ (splitPairSub K R i) le_top where
  f p := ModuleCat.ofHom <| Submodule.mapQ _ _
    (((subdivideLinear K R i p).comp (A.level p).subtype).codRestrict ⊤ fun _ ↦ Submodule.mem_top)
    fun x hx ↦ hsub p x.1 ((Submodule.mem_comap).1 hx)
  comm' p q _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)
    change ((splitPrismChainComplex K R i).d p q).hom (subdivideLinear K R i p x) -
      subdivideLinear K R i q (((prismChainComplex K R).d p q).hom x) ∈ _
    rw [splitPrismChainComplex_d_subdivideLinear, sub_self]; exact zero_mem _
/-- Homology map `H_p(A, B) ⟶ H_p(⊤, splitPairSub)` induced by `subdivideChainMap`. -/
def subdivideToSplitPairHomologyMap {A B : ChainSubcomplex (prismChainComplex K R)} (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    (p : ℕ) : relHomology A B hBA p ⟶ relHomology ⊤ (splitPairSub K R i) le_top p :=
  HomologicalComplex.homologyMap (subdivideToSplitPairChainMap K R i hBA hsub) p
/-- Definitional unfolding of `subdivideToSplitPairHomologyMap`. -/
theorem subdivideToSplitPairHomologyMap_def {A B : ChainSubcomplex (prismChainComplex K R)}
    (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    (p : ℕ) : subdivideToSplitPairHomologyMap K R i hBA hsub p = HomologicalComplex.homologyMap
      (subdivideToSplitPairChainMap K R i hBA hsub) p := by rw [subdivideToSplitPairHomologyMap]
/-- Relative cycle image of `subdivideLinear` when `B` maps into `splitPairSub`. -/
theorem isRelCycle_subdivideLinear {A B : ChainSubcomplex (prismChainComplex K R)}
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    {p : ℕ} {z : PrismChain K R p} (hz : IsRelCycle A B p z) :
    IsRelCycle ⊤ (splitPairSub K R i) p (subdivideLinear K R i p z) :=
  (isRelCycle_iff _ _ _ _).2 ⟨Submodule.mem_top, fun q ↦ by
    rw [splitPrismChainComplex_d_subdivideLinear]; exact hsub q _ (hz.d_mem q)⟩
/-- Action of `subdivideToSplitPairHomologyMap` on a relative homology class. -/
@[simp] theorem subdivideToSplitPairHomologyMap_relHomologyClass
    {A B : ChainSubcomplex (prismChainComplex K R)} (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    {p : ℕ} {z : PrismChain K R p} (hz : IsRelCycle A B p z) :
    (subdivideToSplitPairHomologyMap K R i hBA hsub p).hom (relHomologyClass hBA hz) =
      relHomologyClass le_top (isRelCycle_subdivideLinear K R i hsub hz) := by
  rw [subdivideToSplitPairHomologyMap_def, relHomologyClass_def, relHomologyClass_def]
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (subdivideToSplitPairChainMap K R i hBA hsub) (Submodule.Quotient.mk ⟨z, hz.mem⟩) _ rfl _
/-- `subdivideLinear` sends `prismInterlevel K R (-1) b` into `splitPairSub` when `b ≤ i`. -/
theorem subdivideLinear_mem_splitPair_of_sublevel {b : ℤ} (hbi : b ≤ i) (q : ℕ)
    {x : PrismChain K R q} (hx : x ∈ (prismInterlevel K R (-1) b).level q) :
    subdivideLinear K R i q x ∈ (splitPairSub K R i).level q := by
  rw [splitPairSub_def, level_sup]; exact Submodule.mem_sup_left
    (subdivideLinear_mem_splitLeI_of_mem_sublevel K R i hbi q hx)
/-- `subdivideLinear` sends `prismInterlevel K R d (n + 1)` into `splitPairSub` (`i + 1 ≤ d`). -/
theorem subdivideLinear_mem_splitPair_of_superlevel {d : ℤ} (hid : i + 1 ≤ d) (q : ℕ)
    {x : PrismChain K R q} (hx : x ∈ (prismInterlevel K R d ((K.length : ℤ) + 1)).level q) :
    subdivideLinear K R i q x ∈ (splitPairSub K R i).level q := by
  rw [splitPairSub_def, level_sup]; exact Submodule.mem_sup_right
    (subdivideLinear_mem_splitGeX_of_mem_superlevel K R i hid q hx)
/-- `subdivideLinear` sends `⊥` into `splitPairSub`. -/
theorem subdivideLinear_mem_splitPair_of_bot (q : ℕ) {x : PrismChain K R q}
    (hx : x ∈ (⊥ : ChainSubcomplex (prismChainComplex K R)).level q) :
    subdivideLinear K R i q x ∈ (splitPairSub K R i).level q := by
  rw [level_bot, Submodule.mem_bot] at hx; subst hx; simp
/-- `subdivideLinear` sends `K̄_{-1}^b ⊔ K̄_d^{n+1}` into `splitPairSub` (`b ≤ i`, `i+1 ≤ d`). -/
theorem subdivideLinear_mem_splitPair_of_sup {b d : ℤ} (hbi : b ≤ i) (hid : i + 1 ≤ d) (q : ℕ)
    {x : PrismChain K R q} (hx : x ∈ (prismInterlevel K R (-1) b ⊔
      prismInterlevel K R d ((K.length : ℤ) + 1)).level q) :
    subdivideLinear K R i q x ∈ (splitPairSub K R i).level q := by
  rw [level_sup] at hx; rcases Submodule.mem_sup.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩; rw [map_add]
  exact add_mem (subdivideLinear_mem_splitPair_of_sublevel K R i hbi q hx₁)
    (subdivideLinear_mem_splitPair_of_superlevel K R i hid q hx₂)
/-- Map 1 for the open-closed quadrant `K̄(b, d]` (`b ≤ i`): inclusion into `K̄_sub(i, x)`. -/
def subdivideHomologyMapOC (b d : ℤ) (hbd : b ≤ d) (hbi : b ≤ i) (p : ℕ) :
    prismHomologyOC K R b d hbd p ⟶ relHomology ⊤ (splitPairSub K R i) le_top p :=
  subdivideToSplitPairHomologyMap K R i (prismInterlevel_mono K R le_rfl hbd)
    (subdivideLinear_mem_splitPair_of_sublevel K R i hbi) p
/-- Definitional unfolding of `subdivideHomologyMapOC`. -/
theorem subdivideHomologyMapOC_def (b d : ℤ) (hbd : b ≤ d) (hbi : b ≤ i) (p : ℕ) :
    subdivideHomologyMapOC K R i b d hbd hbi p = subdivideToSplitPairHomologyMap K R i
      (prismInterlevel_mono K R le_rfl hbd)
      (subdivideLinear_mem_splitPair_of_sublevel K R i hbi) p := by rw [subdivideHomologyMapOC]
/-- Map 1 for the closed-open quadrant `K̄[b, d)` (`i + 1 ≤ d`): inclusion into `K̄_sub(i, x)`. -/
def subdivideHomologyMapCO (b d : ℤ) (hbd : b ≤ d) (hid : i + 1 ≤ d) (p : ℕ) :
    prismHomologyCO K R b d hbd p ⟶ relHomology ⊤ (splitPairSub K R i) le_top p :=
  subdivideToSplitPairHomologyMap K R i (prismInterlevel_mono K R hbd le_rfl)
    (subdivideLinear_mem_splitPair_of_superlevel K R i hid) p
/-- Definitional unfolding of `subdivideHomologyMapCO`. -/
theorem subdivideHomologyMapCO_def (b d : ℤ) (hbd : b ≤ d) (hid : i + 1 ≤ d) (p : ℕ) :
    subdivideHomologyMapCO K R i b d hbd hid p = subdivideToSplitPairHomologyMap K R i
      (prismInterlevel_mono K R hbd le_rfl)
      (subdivideLinear_mem_splitPair_of_superlevel K R i hid) p := by rw [subdivideHomologyMapCO]
/-- Map 1 for the closed-closed quadrant `K̄[b, d]`: inclusion into `K̄_sub(i, x)`. -/
def subdivideHomologyMapCC (b d : ℤ) (p : ℕ) :
    prismHomologyCC K R b d p ⟶ relHomology ⊤ (splitPairSub K R i) le_top p :=
  subdivideToSplitPairHomologyMap K R i bot_le (subdivideLinear_mem_splitPair_of_bot K R i) p
/-- Definitional unfolding of `subdivideHomologyMapCC`. -/
theorem subdivideHomologyMapCC_def (b d : ℤ) (p : ℕ) : subdivideHomologyMapCC K R i b d p =
    subdivideToSplitPairHomologyMap K R i bot_le
      (subdivideLinear_mem_splitPair_of_bot K R i) p := by rw [subdivideHomologyMapCC]
/-- Map 1 for the open-open quadrant `K̄(b, d)` (`b ≤ i`, `i + 1 ≤ d`). -/
def subdivideHomologyMapOO (b d : ℤ) (hbi : b ≤ i) (hid : i + 1 ≤ d) (p : ℕ) :
    prismHomologyOO K R b d p ⟶ relHomology ⊤ (splitPairSub K R i) le_top p :=
  subdivideToSplitPairHomologyMap K R i le_top
    (subdivideLinear_mem_splitPair_of_sup K R i hbi hid) p
/-- Definitional unfolding of `subdivideHomologyMapOO`. -/
theorem subdivideHomologyMapOO_def (b d : ℤ) (hbi : b ≤ i) (hid : i + 1 ≤ d) (p : ℕ) :
    subdivideHomologyMapOO K R i b d hbi hid p = subdivideToSplitPairHomologyMap K R i le_top
      (subdivideLinear_mem_splitPair_of_sup K R i hbi hid) p := by rw [subdivideHomologyMapOO]
/-- Excision isomorphism `H_p(splitLeX, splitLeI ⊔ splitSliceX) ≅ H_p(⊤, splitPairSub)`. -/
def splitExcisionIso (p : ℕ) : relHomology (splitLeX K R i) (splitLeI K R i ⊔ splitSliceX K R i)
      (sup_le (splitLeI_le_splitLeX K R i) (splitSliceX_le_splitLeX K R i)) p ≅
    relHomology ⊤ (splitPairSub K R i) le_top p :=
  HomologicalComplex.homologyMapIso (relChainMapIsoOfSupInf
    (sup_le (splitLeI_le_splitLeX K R i) (splitSliceX_le_splitLeX K R i)) le_top le_top
    (sup_le (le_sup_left.trans_eq (splitPairSub_def K R i).symm) ((splitSliceX_le_splitGeX K R
      i).trans (le_sup_right.trans_eq (splitPairSub_def K R i).symm)))
    (splitLeX_sup_splitPairSub K R i) (splitLeX_inf_splitPairSub K R i)) p
/-- Excision isomorphism `H_q(splitSliceX, ⊥) ≅ H_q(splitLeI ⊔ splitSliceX, splitLeI)`. -/
def splitSliceExcisionIso (q : ℕ) : relHomology (splitSliceX K R i) ⊥ bot_le q ≅
    relHomology (splitLeI K R i ⊔ splitSliceX K R i) (splitLeI K R i) le_sup_left q :=
  HomologicalComplex.homologyMapIso (relChainMapIsoOfSupInf bot_le le_sup_left le_sup_right bot_le
    (sup_comm _ _) ((inf_comm _ _).trans (splitLeI_inf_splitSliceX K R i))) q
/-- Map 2: `H_{q+1}(⊤, splitPairSub) ⟶ H_q(splitSliceX, ⊥)` via excision and `∂*`. -/
def splitConnectingToSlice (q : ℕ) : relHomology ⊤ (splitPairSub K R i) le_top (q + 1) ⟶
    relHomology (splitSliceX K R i) ⊥ bot_le q :=
  (splitExcisionIso K R i (q + 1)).inv ≫ tripleConnecting le_sup_left
    (sup_le (splitLeI_le_splitLeX K R i) (splitSliceX_le_splitLeX K R i)) q ≫
    (splitSliceExcisionIso K R i q).inv
/-- Definitional unfolding of `splitConnectingToSlice`. -/
theorem splitConnectingToSlice_def (q : ℕ) : splitConnectingToSlice K R i q =
    (splitExcisionIso K R i (q + 1)).inv ≫ tripleConnecting le_sup_left
      (sup_le (splitLeI_le_splitLeX K R i) (splitSliceX_le_splitLeX K R i)) q ≫
      (splitSliceExcisionIso K R i q).inv := by rw [splitConnectingToSlice]
/-- Whenever `s ∈ splitSliceX` and `∂u - s ∈ splitLeI`, `s` is a cycle in `splitSliceX`. -/
theorem isRelCycle_splitSliceX_of_boundary_sub {q : ℕ} {u : SplitPrismChain K R i (q + 1)}
    {s : SplitPrismChain K R i q} (hsS : s ∈ (splitSliceX K R i).level q)
    (hdu : splitPrismBoundary K R i q u - s ∈ (splitLeI K R i).level q) :
    IsRelCycle (splitSliceX K R i) ⊥ q s := by
  refine (isRelCycle_iff _ _ _ _).2 ⟨hsS, fun m ↦ ?_⟩
  by_cases hm : (ComplexShape.down ℕ).Rel q m
  · obtain rfl : m + 1 = q := hm
    have hdsub := (splitLeI K R i).d_mem m hdu; rw [map_sub] at hdsub
    rw [show ((splitPrismChainComplex K R i).d (m + 1) m).hom
        (splitPrismBoundary K R i (m + 1) u) = 0 by simp, zero_sub, neg_mem_iff] at hdsub
    rw [← splitLeI_inf_splitSliceX K R i, level_inf]
    exact ⟨hdsub, (splitSliceX K R i).d_mem m hsS⟩
  · rw [(splitPrismChainComplex K R i).shape q m hm]; exact zero_mem _
/-- Explicit chain-level evaluation of `splitConnectingToSlice` via `z = u + b`, `∂u = s + a`. -/
theorem splitConnectingToSlice_relHomologyClass_eq {q : ℕ} {z u : SplitPrismChain K R i (q + 1)}
    {s : SplitPrismChain K R i q} (hz : IsRelCycle ⊤ (splitPairSub K R i) (q + 1) z)
    (huX : u ∈ (splitLeX K R i).level (q + 1))
    (hzSub : z - u ∈ (splitPairSub K R i).level (q + 1))
    (hdu : splitPrismBoundary K R i q u - s ∈ (splitLeI K R i).level q)
    (hsCycle : IsRelCycle (splitSliceX K R i) ⊥ q s) :
    (splitConnectingToSlice K R i q).hom (relHomologyClass le_top hz) =
      relHomologyClass bot_le hsCycle := by
  have hu : IsRelCycle (splitLeX K R i) (splitLeI K R i ⊔ splitSliceX K R i) (q + 1) u := by
    rw [isRelCycle_iff_succ, ← splitLeX_inf_splitPairSub K R i, level_inf]
    exact ⟨huX, (splitLeX K R i).d_mem q huX, by
      simpa [map_sub] using sub_mem (hz.d_mem q) ((splitPairSub K R i).d_mem q hzSub)⟩
  simp only [splitConnectingToSlice_def, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [splitExcisionIso, relChainMapIsoOfSupInf_inv_relHomologyClass (hx := hu) (hy := hz)
      (by simpa [neg_sub] using neg_mem hzSub), tripleConnecting_relHomologyClass,
    splitSliceExcisionIso]
  exact relChainMapIsoOfSupInf_inv_relHomologyClass (hx := hsCycle) (hy := _)
    (by simpa [map_zero, splitPrismChainComplex_d, neg_sub] using neg_mem hdu)
/-- Canonical homology class of a cycle in `((K.atTime t).chainSubcomplex R).toChainComplex`. -/
def atTimeHomologyClass (t : ℤ) {q : ℕ} {z : K.Chain R q}
    (hz : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z) :
    ((K.atTime t).chainSubcomplex R).toChainComplex.homology q :=
  ((K.atTime t).chainSubcomplex R).toChainComplex.homologyπ q
    (((K.atTime t).chainSubcomplex R).toChainComplex.moduleCatCyclesMk
      (⟨z, hz.mem⟩ : ((K.atTime t).chainSubcomplex R).toChainComplex.X q)
      ((ComplexShape.down ℕ).next q) rfl (Subtype.ext <| by
        change ((chainComplex K.complex R).d q _).hom z = 0; simpa [level_bot] using hz.d_mem _))
/-- Definitional unfolding of `atTimeHomologyClass`. -/
theorem atTimeHomologyClass_def (t : ℤ) {q : ℕ} {z : K.Chain R q}
    (hz : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z) :
    atTimeHomologyClass K R t hz = ((K.atTime t).chainSubcomplex R).toChainComplex.homologyπ q
      (((K.atTime t).chainSubcomplex R).toChainComplex.moduleCatCyclesMk (⟨z, hz.mem⟩ :
          ((K.atTime t).chainSubcomplex R).toChainComplex.X q) ((ComplexShape.down ℕ).next q) rfl
        (Subtype.ext <| by
          change ((chainComplex K.complex R).d q _).hom z = 0
          simpa [level_bot] using hz.d_mem _)) := by rw [atTimeHomologyClass]
/-- Congruence of `atTimeHomologyClass` under equal underlying chains. -/
theorem atTimeHomologyClass_congr {t : ℤ} {q : ℕ} {z₁ z₂ : K.Chain R q} (hz : z₁ = z₂)
    (h₁ : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z₁)
    (h₂ : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z₂) :
    atTimeHomologyClass K R t h₁ = atTimeHomologyClass K R t h₂ := by subst hz; rfl
/-- Two cycles in `K_t` are homologous iff their difference is a boundary in `K_t`. -/
theorem atTimeHomologyClass_eq_iff (t : ℤ) {q : ℕ} {z₁ z₂ : K.Chain R q}
    (h₁ : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z₁)
    (h₂ : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z₂) :
    atTimeHomologyClass K R t h₁ = atTimeHomologyClass K R t h₂ ↔ ∃ β ∈
      ((K.atTime t).chainSubcomplex R).level (q + 1), z₁ - z₂ = boundary K.complex R q β := by
  let C := ((K.atTime t).chainSubcomplex R).toChainComplex
  have hd {z : K.Chain R q} (hz : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q z) :
      (C.d q ((ComplexShape.down ℕ).next q)).hom (⟨z, hz.mem⟩ : C.X q) = 0 := Subtype.ext <| by
    change ((chainComplex K.complex R).d q _).hom _ = 0; simpa [level_bot] using hz.d_mem _
  rw [atTimeHomologyClass_def, atTimeHomologyClass_def,
    C.moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ q),
    C.iCycles_moduleCatCyclesMk q _ _ rfl (hd h₁), C.iCycles_moduleCatCyclesMk q _ _ rfl (hd h₂)]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨β.1, β.2, ?_⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, Subtype.ext ?_⟩⟩
  · have h : ((chainComplex K.complex R).d (q + 1) q).hom β.1 = z₁ - z₂ := congrArg Subtype.val hβ
    rw [chainComplex_d, ModuleCat.hom_ofHom] at h; exact h.symm
  · change ((chainComplex K.complex R).d (q + 1) q).hom β = z₁ - z₂
    rw [chainComplex_d, ModuleCat.hom_ofHom]; exact h.symm
private def atTimeChainMap {t₁ t₂ : ℤ} (ht : K.atTime t₁ ≤ K.atTime t₂) :
    ((K.atTime t₁).chainSubcomplex R).toChainComplex ⟶
      ((K.atTime t₂).chainSubcomplex R).toChainComplex where
  f p := ModuleCat.ofHom (Submodule.inclusion (chainSubcomplex_mono ht R p))
  comm' _ _ _ := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext rfl
/-- Inclusion-induced homology map `H_q(K_{t₁}) ⟶ H_q(K_{t₂})` when `K_{t₁} ≤ K_{t₂}`. -/
def atTimeHomologyMap {t₁ t₂ : ℤ} (ht : K.atTime t₁ ≤ K.atTime t₂) (q : ℕ) :
    ((K.atTime t₁).chainSubcomplex R).toChainComplex.homology q ⟶
      ((K.atTime t₂).chainSubcomplex R).toChainComplex.homology q :=
  HomologicalComplex.homologyMap (atTimeChainMap K R ht) q
/-- Action of `atTimeHomologyMap` on `atTimeHomologyClass`. -/
@[simp] theorem atTimeHomologyMap_atTimeHomologyClass {t₁ t₂ : ℤ}
    (ht : K.atTime t₁ ≤ K.atTime t₂) {q : ℕ} {z : K.Chain R q}
    (hz : IsRelCycle ((K.atTime t₁).chainSubcomplex R) ⊥ q z) :
    (atTimeHomologyMap K R ht q).hom (atTimeHomologyClass K R t₁ hz) =
      atTimeHomologyClass K R t₂ ((isRelCycle_iff _ _ _ _).2
        ⟨chainSubcomplex_mono ht R q hz.mem, fun m ↦ hz.d_mem m⟩) := by
  rw [atTimeHomologyClass_def, atTimeHomologyClass_def, atTimeHomologyMap]
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (atTimeChainMap K R ht)
    (⟨z, hz.mem⟩ : ((K.atTime t₁).chainSubcomplex R).toChainComplex.X q) _ rfl _
/-- Cell-level slice projection dropping `x` on `vertMid σ` cells. -/
def splitSliceProjCell : {p : ℕ} → SplitPrismCell K i p → K.Chain R p
  | _, .vertMid σ _ _ => Finsupp.single σ 1 | _, _ => 0
/-- Linear slice projection `C_p(K̄_sub(i, x); R) →ₗ[R] C_p(K; R)`. -/
def splitSliceProj (p : ℕ) : SplitPrismChain K R i p →ₗ[R] K.Chain R p :=
  Finsupp.linearCombination R (splitSliceProjCell K R i)
/-- Definitional unfolding of `splitSliceProj`. -/
theorem splitSliceProj_def (p : ℕ) : splitSliceProj K R i p =
    Finsupp.linearCombination R (splitSliceProjCell K R i) := by rw [splitSliceProj]
/-- Action of `splitSliceProj` on a unit basis cell `Finsupp.single c 1`. -/
@[simp] theorem splitSliceProj_single_one {p : ℕ} (c : SplitPrismCell K i p) :
    splitSliceProj K R i p (Finsupp.single c 1) = splitSliceProjCell K R i c := by
  rw [splitSliceProj_def, Finsupp.linearCombination_single, one_smul]
private theorem splitSliceProj_mem_atTime_of_bounds (t : ℤ)
    (ht : ∀ {p : ℕ} (σ : K.Simplex p), K.minTime σ ≤ i → i + 1 ≤ K.maxTime σ →
      K.minTime σ ≤ t ∧ t ≤ K.maxTime σ) (p : ℕ) {x : SplitPrismChain K R i p}
    (hx : x ∈ (splitSliceX K R i).level p) :
    splitSliceProj K R i p x ∈ ((K.atTime t).chainSubcomplex R).level p := by
  rw [chainSubcomplex_level]; refine linear_mem_on_supported (splitSliceProj K R i p)
    (fun c hc ↦ ?_) (splitSliceX_level K R i p ▸ hx)
  rw [splitSliceProj_single_one]; cases c with
  | vertMid σ h1 h2 =>
      exact Finsupp.single_mem_supported R 1 ((mem_atTime_iff K t σ).2 (ht σ h1 h2))
  | vert _ _ _ _ | horizOther _ _ _ _ _ | horizLeft _ _ _ | horizRight _ _ _ => exact hc.elim
/-- `splitSliceProj` lands in `K.atTime i` on chains in `splitSliceX`. -/
theorem splitSliceProj_mem_atTime (p : ℕ) {x : SplitPrismChain K R i p}
    (hx : x ∈ (splitSliceX K R i).level p) :
    splitSliceProj K R i p x ∈ ((K.atTime i).chainSubcomplex R).level p :=
  splitSliceProj_mem_atTime_of_bounds K R i i (fun _ h1 h2 ↦ ⟨h1, by omega⟩) p hx
/-- `splitSliceProj` lands in `K.atTime (i + 1)` on chains in `splitSliceX`. -/
theorem splitSliceProj_mem_atTime_succ (p : ℕ) {x : SplitPrismChain K R i p}
    (hx : x ∈ (splitSliceX K R i).level p) :
    splitSliceProj K R i p x ∈ ((K.atTime (i + 1)).chainSubcomplex R).level p :=
  splitSliceProj_mem_atTime_of_bounds K R i (i + 1) (fun _ h1 h2 ↦ ⟨by omega, h2⟩) p hx
/-- Commutation of `splitSliceProj` with the boundary operators on `splitSliceX`. -/
theorem boundary_splitSliceProj_of_mem (p : ℕ) {x : SplitPrismChain K R i (p + 1)}
    (hx : x ∈ (splitSliceX K R i).level (p + 1)) :
    boundary K.complex R p (splitSliceProj K R i (p + 1) x) =
      splitSliceProj K R i p (splitPrismBoundary K R i p x) := by
  refine linear_eq_on_supported (f := (boundary K.complex R p).comp (splitSliceProj K R i _))
    (g := (splitSliceProj K R i p).comp (splitPrismBoundary K R i p)) (fun c hc ↦ ?_)
    (splitSliceX_level K R i (p + 1) ▸ hx)
  simp only [LinearMap.comp_apply, splitSliceProj_single_one, splitPrismBoundary_single_one]
  cases c with
  | vertMid σ _ _ =>
      rw [splitSliceProjCell, splitPrismBoundaryCell_vertMid, boundary_single_one, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, splitSliceProj_single_one]; rfl
  | vert _ _ _ _ | horizOther _ _ _ _ _ | horizLeft _ _ _ | horizRight _ _ _ => exact hc.elim
/-- Transfer of the cycle condition along `splitSliceProj`. -/
theorem isRelCycle_splitSliceProj (t : ℤ)
    (ht : ∀ p {x : SplitPrismChain K R i p}, x ∈ (splitSliceX K R i).level p →
      splitSliceProj K R i p x ∈ ((K.atTime t).chainSubcomplex R).level p)
    {q : ℕ} {s : SplitPrismChain K R i q} (hs : IsRelCycle (splitSliceX K R i) ⊥ q s) :
    IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q (splitSliceProj K R i q s) := by
  refine (isRelCycle_iff _ _ _ _).2 ⟨ht q hs.mem, fun m ↦ ?_⟩
  by_cases hm : (ComplexShape.down ℕ).Rel q m
  · obtain rfl : m + 1 = q := hm; have hd := hs.d_mem m
    rw [level_bot, Submodule.mem_bot, splitPrismChainComplex_d] at hd
    simpa [level_bot, chainComplex_d, boundary_splitSliceProj_of_mem K R i m hs.mem] using
      congrArg (splitSliceProj K R i m) hd
  · rw [(chainComplex K.complex R).shape q m hm]; exact zero_mem _
private def splitSliceRelToAtTimeChainMap (t : ℤ)
    (ht : ∀ p {x : SplitPrismChain K R i p}, x ∈ (splitSliceX K R i).level p →
      splitSliceProj K R i p x ∈ ((K.atTime t).chainSubcomplex R).level p) :
    relChainComplex (splitSliceX K R i) ⊥ bot_le ⟶
      ((K.atTime t).chainSubcomplex R).toChainComplex where
  f p := ModuleCat.ofHom <| Submodule.liftQ _ (((splitSliceProj K R i p).comp
      ((splitSliceX K R i).level p).subtype).codRestrict _ fun x ↦ ht p x.2) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.subtype_apply, level_bot, Submodule.mem_bot] at hx
    simp [LinearMap.mem_ker, hx]
  comm' _ m hpm := by
    cases hpm; refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z; refine Subtype.ext ?_
    change ((chainComplex K.complex R).d (m + 1) m).hom (splitSliceProj K R i (m + 1) x) =
      splitSliceProj K R i m (((splitPrismChainComplex K R i).d (m + 1) m).hom x)
    rw [chainComplex_d, splitPrismChainComplex_d, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact boundary_splitSliceProj_of_mem K R i m hx
/-- Map 3 (left endpoint `K_i`): slice projection `H_q(splitSliceX) ⟶ H_q(K_i)`. -/
def splitSliceToAtTimeLeft (q : ℕ) : relHomology (splitSliceX K R i) ⊥ bot_le q ⟶
    ((K.atTime i).chainSubcomplex R).toChainComplex.homology q := HomologicalComplex.homologyMap
  (splitSliceRelToAtTimeChainMap K R i i (fun p _ hx ↦ splitSliceProj_mem_atTime K R i p hx)) q
/-- Map 3 (right endpoint `K_{i+1}`): slice projection `H_q(splitSliceX) ⟶ H_q(K_{i+1})`. -/
def splitSliceToAtTimeRight (q : ℕ) : relHomology (splitSliceX K R i) ⊥ bot_le q ⟶
    ((K.atTime (i + 1)).chainSubcomplex R).toChainComplex.homology q :=
  HomologicalComplex.homologyMap (splitSliceRelToAtTimeChainMap K R i (i + 1)
    (fun p _ hx ↦ splitSliceProj_mem_atTime_succ K R i p hx)) q
private theorem splitSliceRelToAtTime_relHomologyClass (t : ℤ)
    (ht : ∀ p {x : SplitPrismChain K R i p}, x ∈ (splitSliceX K R i).level p →
      splitSliceProj K R i p x ∈ ((K.atTime t).chainSubcomplex R).level p)
    {q : ℕ} {s : SplitPrismChain K R i q} (hs : IsRelCycle (splitSliceX K R i) ⊥ q s) :
    (HomologicalComplex.homologyMap (splitSliceRelToAtTimeChainMap K R i t ht) q).hom
        (relHomologyClass bot_le hs) =
      atTimeHomologyClass K R t (isRelCycle_splitSliceProj K R i t ht hs) := by
  rw [atTimeHomologyClass_def, relHomologyClass_def]
  exact HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    (splitSliceRelToAtTimeChainMap K R i t ht) (Submodule.Quotient.mk ⟨s, hs.mem⟩) _ rfl _
/-- Action of `splitSliceToAtTimeLeft` on a relative homology class in `splitSliceX`. -/
@[simp] theorem splitSliceToAtTimeLeft_relHomologyClass {q : ℕ} {s : SplitPrismChain K R i q}
    (hs : IsRelCycle (splitSliceX K R i) ⊥ q s) :
    (splitSliceToAtTimeLeft K R i q).hom (relHomologyClass bot_le hs) =
      atTimeHomologyClass K R i (isRelCycle_splitSliceProj K R i i
        (fun p _ hx ↦ splitSliceProj_mem_atTime K R i p hx) hs) :=
  splitSliceRelToAtTime_relHomologyClass K R i i _ hs
/-- Action of `splitSliceToAtTimeRight` on a relative homology class in `splitSliceX`. -/
@[simp] theorem splitSliceToAtTimeRight_relHomologyClass {q : ℕ} {s : SplitPrismChain K R i q}
    (hs : IsRelCycle (splitSliceX K R i) ⊥ q s) :
    (splitSliceToAtTimeRight K R i q).hom (relHomologyClass bot_le hs) =
      atTimeHomologyClass K R (i + 1) (isRelCycle_splitSliceProj K R i (i + 1)
        (fun p _ hx ↦ splitSliceProj_mem_atTime_succ K R i p hx) hs) :=
  splitSliceRelToAtTime_relHomologyClass K R i (i + 1) _ hs
/-- Three-map composite `H_{q+1}(K̄(b, d]) ⟶ H_q(K_i)` (`b ≤ i`). -/
def zigzagExtractionMapOC (b d : ℤ) (hbd : b ≤ d) (hbi : b ≤ i) (q : ℕ) : prismHomologyOC K R b d
    hbd (q + 1) ⟶ ((K.atTime i).chainSubcomplex R).toChainComplex.homology q :=
  subdivideHomologyMapOC K R i b d hbd hbi (q + 1) ≫ splitConnectingToSlice K R i q ≫
    splitSliceToAtTimeLeft K R i q
/-- Three-map composite `H_{q+1}(K̄[b, d)) ⟶ H_q(K_i)` (`i + 1 ≤ d`). -/
def zigzagExtractionMapCO (b d : ℤ) (hbd : b ≤ d) (hid : i + 1 ≤ d) (q : ℕ) :
    prismHomologyCO K R b d hbd (q + 1) ⟶
      ((K.atTime i).chainSubcomplex R).toChainComplex.homology q :=
  subdivideHomologyMapCO K R i b d hbd hid (q + 1) ≫ splitConnectingToSlice K R i q ≫
    splitSliceToAtTimeLeft K R i q
/-- Three-map composite `H_{q+1}(K̄[b, d]) ⟶ H_q(K_i)`. -/
def zigzagExtractionMapCC (b d : ℤ) (q : ℕ) : prismHomologyCC K R b d (q + 1) ⟶
    ((K.atTime i).chainSubcomplex R).toChainComplex.homology q :=
  subdivideHomologyMapCC K R i b d (q + 1) ≫ splitConnectingToSlice K R i q ≫
    splitSliceToAtTimeLeft K R i q
/-- Three-map composite `H_{q+1}(K̄(b, d)) ⟶ H_q(K_i)` (`b ≤ i`, `i + 1 ≤ d`). -/
def zigzagExtractionMapOO (b d : ℤ) (hbi : b ≤ i) (hid : i + 1 ≤ d) (q : ℕ) :
    prismHomologyOO K R b d (q + 1) ⟶
      ((K.atTime i).chainSubcomplex R).toChainComplex.homology q :=
  subdivideHomologyMapOO K R i b d hbi hid (q + 1) ≫ splitConnectingToSlice K R i q ≫
    splitSliceToAtTimeLeft K R i q
end ThreeMapComposite

/-! ### 4. Explicit Zigzag Slice Representative Formula `z(i)` and Compatibility -/
section ZigzagRepresentatives
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]
/-- Cell-level slice map selecting horizontal cells at step `i`. -/
def zigzagSliceRightCell (q : ℕ) (i : ℤ) : PrismCell K (q + 1) → K.Chain R q
  | .horiz σ k _ _ => if k = i then Finsupp.single σ 1 else 0 | .vert _ _ _ _ => 0
/-- Representative `z(i) ∈ C_q(K_i; R)` at `x = i + ε`: sum of `pz(σ × [i, i+1]) • σ`. -/
def zigzagSliceRight (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) : K.Chain R q :=
  Finsupp.linearCombination R (zigzagSliceRightCell K R q i) pz
/-- Definitional unfolding of `zigzagSliceRight`. -/
theorem zigzagSliceRight_def (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceRight K R q pz i =
      Finsupp.linearCombination R (zigzagSliceRightCell K R q i) pz := by rw [zigzagSliceRight]
/-- Action of `zigzagSliceRight` on a horizontal cell at step `i`. -/
@[simp] theorem zigzagSliceRight_single_horiz_eq (q : ℕ) (σ : K.Simplex q) (i : ℤ)
    (hmin : K.minTime σ ≤ i) (hmax : i + 1 ≤ K.maxTime σ) (r : R) :
    zigzagSliceRight K R q (Finsupp.single (.horiz σ i hmin hmax) r) i = Finsupp.single σ r := by
  simp [zigzagSliceRight_def, zigzagSliceRightCell]
/-- Action of `zigzagSliceRight` on a horizontal cell at step `k ≠ i`. -/
@[simp] theorem zigzagSliceRight_single_horiz_ne (q : ℕ) (σ : K.Simplex q) (k i : ℤ)
    (hne : k ≠ i) (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) (r : R) :
    zigzagSliceRight K R q (Finsupp.single (.horiz σ k hmin hmax) r) i = 0 := by
  simp [zigzagSliceRight_def, zigzagSliceRightCell, hne]
/-- Action of `zigzagSliceRight` on a vertical cell vanishes. -/
@[simp] theorem zigzagSliceRight_single_vert (q : ℕ) (σ : K.Simplex (q + 1)) (t i : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) (r : R) :
    zigzagSliceRight K R q (Finsupp.single (.vert σ t hmin hmax) r) i = 0 := by
  simp [zigzagSliceRight_def, zigzagSliceRightCell]
/-- Coefficient of `zigzagSliceRight` on a `q`-simplex `σ`. -/
@[simp] theorem zigzagSliceRight_apply (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ)
    (σ : K.Simplex q) : zigzagSliceRight K R q pz i σ =
      if h : K.minTime σ ≤ i ∧ i + 1 ≤ K.maxTime σ then pz (.horiz σ i h.1 h.2) else 0 := by
  classical
  induction pz using Finsupp.induction_linear with
  | zero => simp [zigzagSliceRight_def]
  | add x y hx hy =>
      simp only [zigzagSliceRight_def, map_add, Finsupp.add_apply] at hx hy ⊢
      rw [hx, hy]; split_ifs <;> simp
  | single c r => cases c with
    | vert _ _ _ _ => simp
    | horiz τ k h1 h2 =>
        simp only [zigzagSliceRight_def, Finsupp.linearCombination_single, zigzagSliceRightCell]
        split_ifs with hk <;> simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
          mul_zero, Finsupp.zero_apply, PrismCell.horiz.injEq] <;> split_ifs <;> simp_all
/-- Symmetric extracted zigzag representative `z(i)` at `x = i - ε ∈ (i - 1, i)`. -/
def zigzagSliceLeft (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) : K.Chain R q :=
  zigzagSliceRight K R q pz (i - 1)
/-- Definitional unfolding of `zigzagSliceLeft`. -/
theorem zigzagSliceLeft_def (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceLeft K R q pz i = zigzagSliceRight K R q pz (i - 1) := by rw [zigzagSliceLeft]
/-- Coefficient of `zigzagSliceLeft` on a `q`-simplex `σ`. -/
@[simp] theorem zigzagSliceLeft_apply (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ)
    (σ : K.Simplex q) : zigzagSliceLeft K R q pz i σ = if h : K.minTime σ ≤ i - 1 ∧
      i ≤ K.maxTime σ then pz (.horiz σ (i - 1) h.1 (by omega)) else 0 := by
  rw [zigzagSliceLeft_def, zigzagSliceRight_apply]; split_ifs with h1 h2 <;> first | rfl | omega
/-- Cell-level slice map selecting vertical cells at time `t`. -/
def prismVertSliceCell (p : ℕ) (t : ℤ) : PrismCell K p → K.Chain R p
  | .vert σ t' _ _ => if t' = t then Finsupp.single σ 1 else 0 | .horiz _ _ _ _ => 0
/-- Vertical time-`t` slice `pz_vert(t) ∈ C_p(K_t; R)` extracting `σ × t` cells of `pz`. -/
def prismVertSlice (p : ℕ) (pz : PrismChain K R p) (t : ℤ) : K.Chain R p :=
  Finsupp.linearCombination R (prismVertSliceCell K R p t) pz
/-- Definitional unfolding of `prismVertSlice`. -/
theorem prismVertSlice_def (p : ℕ) (pz : PrismChain K R p) (t : ℤ) : prismVertSlice K R p pz t =
    Finsupp.linearCombination R (prismVertSliceCell K R p t) pz := by rw [prismVertSlice]
/-- Action of `prismVertSlice` on a vertical cell at time `t`. -/
@[simp] theorem prismVertSlice_single_vert_eq (p : ℕ) (σ : K.Simplex p) (t : ℤ)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) (r : R) :
    prismVertSlice K R p (Finsupp.single (.vert σ t hmin hmax) r) t = Finsupp.single σ r := by
  simp [prismVertSlice_def, prismVertSliceCell]
/-- Action of `prismVertSlice` on a vertical cell at time `t' ≠ t`. -/
@[simp] theorem prismVertSlice_single_vert_ne (p : ℕ) (σ : K.Simplex p) (t' t : ℤ)
    (hne : t' ≠ t) (hmin : K.minTime σ ≤ t') (hmax : t' ≤ K.maxTime σ) (r : R) :
    prismVertSlice K R p (Finsupp.single (.vert σ t' hmin hmax) r) t = 0 := by
  simp [prismVertSlice_def, prismVertSliceCell, hne]
/-- Action of `prismVertSlice` on a horizontal cell vanishes. -/
@[simp] theorem prismVertSlice_single_horiz (q : ℕ) (σ : K.Simplex q) (k t : ℤ)
    (hmin : K.minTime σ ≤ k) (hmax : k + 1 ≤ K.maxTime σ) (r : R) :
    prismVertSlice K R (q + 1) (Finsupp.single (.horiz σ k hmin hmax) r) t = 0 := by
  simp [prismVertSlice_def, prismVertSliceCell]
private theorem zigzagSliceRight_mem_atTime_of_bounds (q : ℕ) (pz : PrismChain K R (q + 1))
    {i t : ℤ} (ht : ∀ σ : K.Simplex q, K.minTime σ ≤ i → i + 1 ≤ K.maxTime σ →
      K.minTime σ ≤ t ∧ t ≤ K.maxTime σ) :
    zigzagSliceRight K R q pz i ∈ ((K.atTime t).chainSubcomplex R).level q := by
  rw [chainSubcomplex_level, Finsupp.mem_supported]; intro σ hσ
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, zigzagSliceRight_apply] at hσ
  split_ifs at hσ with h; exacts [(mem_atTime_iff K t σ).2 (ht σ h.1 h.2), absurd rfl hσ]
/-- `zigzagSliceRight K R q pz i` lies in `((K.atTime i).chainSubcomplex R).level q`. -/
theorem zigzagSliceRight_mem_atTime (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceRight K R q pz i ∈ ((K.atTime i).chainSubcomplex R).level q :=
  zigzagSliceRight_mem_atTime_of_bounds K R q pz fun _ h1 h2 ↦ ⟨h1, by omega⟩
/-- `zigzagSliceRight K R q pz i` lies in `((K.atTime (i + 1)).chainSubcomplex R).level q`. -/
theorem zigzagSliceRight_mem_atTime_succ (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceRight K R q pz i ∈ ((K.atTime (i + 1)).chainSubcomplex R).level q :=
  zigzagSliceRight_mem_atTime_of_bounds K R q pz fun _ h1 h2 ↦ ⟨by omega, h2⟩
/-- `zigzagSliceLeft K R q pz i` lies in `((K.atTime i).chainSubcomplex R).level q`. -/
theorem zigzagSliceLeft_mem_atTime (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceLeft K R q pz i ∈ ((K.atTime i).chainSubcomplex R).level q := by
  simpa [zigzagSliceLeft_def] using zigzagSliceRight_mem_atTime_succ K R q pz (i - 1)
/-- `zigzagSliceLeft K R q pz i` lies in `((K.atTime (i - 1)).chainSubcomplex R).level q`. -/
theorem zigzagSliceLeft_mem_atTime_pred (q : ℕ) (pz : PrismChain K R (q + 1)) (i : ℤ) :
    zigzagSliceLeft K R q pz i ∈ ((K.atTime (i - 1)).chainSubcomplex R).level q := by
  simpa [zigzagSliceLeft_def] using zigzagSliceRight_mem_atTime K R q pz (i - 1)
/-- `prismVertSlice K R p pz t` lies in `((K.atTime t).chainSubcomplex R).level p`. -/
theorem prismVertSlice_mem_atTime (p : ℕ) (pz : PrismChain K R p) (t : ℤ) :
    prismVertSlice K R p pz t ∈ ((K.atTime t).chainSubcomplex R).level p := by
  rw [chainSubcomplex_level, prismVertSlice_def]
  refine linear_mem_univ _ (fun c ↦ ?_) pz; rw [Finsupp.linearCombination_single, one_smul]
  cases c with
  | horiz _ _ _ _ => simp [prismVertSliceCell]
  | vert σ t' h1 h2 => rw [prismVertSliceCell]; split_ifs with h; exacts [h ▸
      Finsupp.single_mem_supported R 1 ((mem_atTime_iff K _ σ).2 ⟨h1, h2⟩), zero_mem _]
section SplitRestrict
open SplitPrismCell (isLeX isGeX isSliceX)
private def splitRestrict (i : ℤ) (p : ℕ) (P : SplitPrismCell K i p → Prop) :
    SplitPrismChain K R i p →ₗ[R] SplitPrismChain K R i p :=
  let _ := Classical.propDecidable
  Finsupp.linearCombination R fun c ↦ if P c then Finsupp.single c 1 else 0
private theorem splitRestrict_single_one (i : ℤ) {p : ℕ} (P : SplitPrismCell K i p → Prop)
    (c : SplitPrismCell K i p) : splitRestrict K R i p P (Finsupp.single c 1) =
      @ite _ (P c) (Classical.propDecidable _) (Finsupp.single c 1) 0 := by
  classical
  simp [splitRestrict]
private theorem splitRestrict_mem_supported (i : ℤ) (p : ℕ) (P : SplitPrismCell K i p → Prop)
    (x : SplitPrismChain K R i p) : splitRestrict K R i p P x ∈
      Finsupp.supported R R {c : SplitPrismCell K i p | P c} := by
  classical
  refine linear_mem_univ _ (fun c ↦ ?_) x
  rw [splitRestrict_single_one]; split_ifs with h
  exacts [Finsupp.single_mem_supported R 1 h, zero_mem _]
private theorem splitRestrict_apply (i : ℤ) {p : ℕ} (P : SplitPrismCell K i p → Prop)
    (x : SplitPrismChain K R i p) (c : SplitPrismCell K i p) :
    splitRestrict K R i p P x c = @ite _ (P c) (Classical.propDecidable _) (x c) 0 := by
  classical
  have h := linear_eq_univ ((Finsupp.lapply (R := R) c).comp (splitRestrict K R i p P))
    (if P c then Finsupp.lapply c else 0) (fun d ↦ by
      simp only [LinearMap.comp_apply, Finsupp.lapply_apply, splitRestrict_single_one]
      by_cases hdc : c = d <;> [rw [hdc]; skip] <;> split_ifs <;> first | rfl | simp [hdc]) x
  split_ifs at h ⊢ <;> exact h
private theorem sub_splitRestrict_isLeX_mem_splitGeX (i : ℤ) (p : ℕ)
    (z : SplitPrismChain K R i p) :
    z - splitRestrict K R i p (·.isLeX) z ∈ (splitGeX K R i).level p := by
  classical
  rw [splitGeX_level, Finsupp.mem_supported']; intro c hc
  rw [Finsupp.sub_apply, splitRestrict_apply, ite_eq_left_iff.mpr fun h ↦
    False.elim <| by cases c <;> simp_all [isLeX, isGeX] <;> omega, sub_self]
private theorem splitPrismBoundary_splitRestrict_isLeX_sub_mem_splitLeI (i : ℤ) (q : ℕ)
    {z : SplitPrismChain K R i (q + 1)} (hz : IsRelCycle ⊤ (splitPairSub K R i) (q + 1) z) :
    let u := splitRestrict K R i (q + 1) (·.isLeX) z
    splitPrismBoundary K R i q u - splitRestrict K R i q (·.isSliceX)
      (splitPrismBoundary K R i q u) ∈ (splitLeI K R i).level q := by
  classical
  intro u
  have hdu : splitPrismBoundary K R i q u ∈ (splitLeI K R i ⊔ splitSliceX K R i).level q := by
    rw [← splitLeX_inf_splitPairSub K R i, level_inf]; refine ⟨?_, ?_⟩
    · simpa [splitPrismChainComplex_d] using (splitLeX K R i).d_mem q
        ((splitLeX_level K R i (q + 1)).symm ▸ splitRestrict_mem_supported K R i (q + 1) _ z)
    · rw [← sub_sub_cancel z u, map_sub]
      refine sub_mem (by simpa [splitPrismChainComplex_d] using hz.d_mem q) ?_
      rw [splitPairSub_def, level_sup]; exact Submodule.mem_sup_right <| by
        simpa [splitPrismChainComplex_d] using
          (splitGeX K R i).d_mem q (sub_splitRestrict_isLeX_mem_splitGeX K R i (q + 1) z)
  rw [level_sup, splitLeI_level, splitSliceX_level, ← Finsupp.supported_union,
    Finsupp.mem_supported'] at hdu
  rw [splitLeI_level, Finsupp.mem_supported']; intro c hc
  rw [Finsupp.sub_apply, splitRestrict_apply]; split_ifs with hsl
  · exact sub_self _
  · exact (sub_zero _).trans (hdu c fun h ↦ h.elim hc hsl)
private theorem splitSliceProj_splitRestrict_boundary_subdivide (q : ℕ) (i : ℤ)
    (pz : PrismChain K R (q + 1)) : splitSliceProj K R i q (splitRestrict K R i q (·.isSliceX)
      (splitPrismBoundary K R i q (splitRestrict K R i (q + 1) (·.isLeX)
        (subdivideLinear K R i (q + 1) pz)))) = zigzagSliceRight K R q pz i := by
  classical
  rw [show ∀ y, splitSliceProj K R i q (splitRestrict K R i q (·.isSliceX) y) =
      splitSliceProj K R i q y from fun y ↦ linear_eq_univ
    ((splitSliceProj K R i q).comp (splitRestrict K R i q (·.isSliceX))) _ (fun c ↦ by
      cases c <;> simp [splitRestrict_single_one, isSliceX, splitSliceProjCell]) y]
  refine linear_eq_univ ((splitSliceProj K R i q).comp ((splitPrismBoundary K R i q).comp
      ((splitRestrict K R i (q + 1) (·.isLeX)).comp (subdivideLinear K R i (q + 1)))))
    (Finsupp.linearCombination R (zigzagSliceRightCell K R q i)) (fun c ↦ ?_) pz
  simp only [LinearMap.comp_apply, subdivideLinear_single, one_smul,
    Finsupp.linearCombination_single]; cases c with
  | vert σ t _ _ =>
      rw [subdivideCell_vert, splitRestrict_single_one, zigzagSliceRightCell]
      split_ifs <;> simp [splitSliceProj_def, splitSliceProjCell]
  | horiz σ k _ _ =>
      rw [zigzagSliceRightCell]; by_cases hki : k = i
      · subst k; simp only [subdivideCell_horiz_eq, map_add, splitRestrict_single_one, isLeX,
          ite_true, ite_false, add_zero, splitPrismBoundary_single_one]
        cases q <;> simp [splitSliceProj_def, splitSliceProjCell]
      · rw [subdivideCell_horiz_ne K R i σ k hki, splitRestrict_single_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h hki]
        cases q <;> (split_ifs <;> simp [splitSliceProj_def, splitSliceProjCell])
private theorem splitConnectingToSlice_subdivideLinear_eq {q : ℕ} {i : ℤ}
    {pz : PrismChain K R (q + 1)} (hz : IsRelCycle ⊤ (splitPairSub K R i) (q + 1)
      (subdivideLinear K R i (q + 1) pz)) :
    let u := splitRestrict K R i (q + 1) (·.isLeX) (subdivideLinear K R i (q + 1) pz)
    let s := splitRestrict K R i q (·.isSliceX) (splitPrismBoundary K R i q u)
    ∃ hsCycle : IsRelCycle (splitSliceX K R i) ⊥ q s,
      (splitConnectingToSlice K R i q).hom (relHomologyClass le_top hz) =
        relHomologyClass bot_le hsCycle := by
  classical
  intro u s; have hdu := splitPrismBoundary_splitRestrict_isLeX_sub_mem_splitLeI K R i q hz
  have hsS : s ∈ (splitSliceX K R i).level q :=
    (splitSliceX_level K R i q).symm ▸ splitRestrict_mem_supported K R i q _ _
  have hsCycle : IsRelCycle (splitSliceX K R i) ⊥ q s :=
    isRelCycle_splitSliceX_of_boundary_sub K R i hsS hdu
  exact ⟨hsCycle,
    splitConnectingToSlice_relHomologyClass_eq K R i hz
      ((splitLeX_level K R i (q + 1)).symm ▸ splitRestrict_mem_supported K R i (q + 1) _ _)
      (by rw [splitPairSub_def, level_sup]; exact Submodule.mem_sup_right <|
        sub_splitRestrict_isLeX_mem_splitGeX K R i (q + 1) _) hdu hsCycle⟩
end SplitRestrict
/-- Cycle property of `zigzagSliceRight` for a relative `(⊤, splitPairSub)` cycle. -/
theorem isRelCycle_zigzagSliceRight_of_split {q : ℕ} {i : ℤ} {pz : PrismChain K R (q + 1)}
    (hz : IsRelCycle ⊤ (splitPairSub K R i) (q + 1) (subdivideLinear K R i (q + 1) pz)) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) := by
  obtain ⟨hs, _⟩ := splitConnectingToSlice_subdivideLinear_eq K R hz
  simpa [splitSliceProj_splitRestrict_boundary_subdivide] using isRelCycle_splitSliceProj K R i i
    (fun _ _ hx ↦ splitSliceProj_mem_atTime K R i _ hx) hs
/-- Right-endpoint cycle property of `zigzagSliceRight` in `K.atTime (i + 1)`. -/
theorem isRelCycle_zigzagSliceRight_succ_of_split {q : ℕ} {i : ℤ} {pz : PrismChain K R (q + 1)}
    (hz : IsRelCycle ⊤ (splitPairSub K R i) (q + 1) (subdivideLinear K R i (q + 1) pz)) :
    IsRelCycle ((K.atTime (i + 1)).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) := by
  obtain ⟨hs, _⟩ := splitConnectingToSlice_subdivideLinear_eq K R hz
  simpa [splitSliceProj_splitRestrict_boundary_subdivide] using isRelCycle_splitSliceProj K R i
    (i + 1) (fun _ _ hx ↦ splitSliceProj_mem_atTime_succ K R i _ hx) hs
private theorem boundary_eq_zero_of_atTime_isRelCycle {t : ℤ} {r : ℕ} {z : K.Chain R (r + 1)}
    (hz : IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ (r + 1) z) :
    boundary K.complex R r z = 0 := by simpa [level_bot, chainComplex_d] using hz.d_mem r
/-- Vanishing of `∂(zigzagSliceRight ...)` in degree `r + 1` for a relative cycle. -/
theorem boundary_zigzagSliceRight_eq_zero_of_split {r : ℕ} {i : ℤ} {pz : PrismChain K R (r + 2)}
    (hz : IsRelCycle ⊤ (splitPairSub K R i) (r + 2) (subdivideLinear K R i (r + 2) pz)) :
    boundary K.complex R r (zigzagSliceRight K R (r + 1) pz i) = 0 :=
  boundary_eq_zero_of_atTime_isRelCycle K R (isRelCycle_zigzagSliceRight_of_split K R hz)
private theorem isRelCycle_zigzagSliceRight_of_rel {i : ℤ}
    {A B : ChainSubcomplex (prismChainComplex K R)}
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle A B (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  isRelCycle_zigzagSliceRight_of_split K R (isRelCycle_subdivideLinear K R i hsub hpz)
/-- Cycle property of `zigzagSliceRight` in `K_i` for `K̄(b, d]` (`b ≤ i`). -/
theorem isRelCycle_zigzagSliceRight_OC {b d i : ℤ} (hbi : b ≤ i) {q : ℕ}
    {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  isRelCycle_zigzagSliceRight_of_rel K R (subdivideLinear_mem_splitPair_of_sublevel K R i hbi) hpz
/-- Cycle property of `zigzagSliceRight` in `K_i` for `K̄[b, d)` (`i + 1 ≤ d`). -/
theorem isRelCycle_zigzagSliceRight_CO {b d i : ℤ} (hid : i + 1 ≤ d) {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  isRelCycle_zigzagSliceRight_of_rel K R
    (subdivideLinear_mem_splitPair_of_superlevel K R i hid) hpz
/-- Cycle property of `zigzagSliceRight` in `K_i` for a closed-closed cycle `K̄[b, d]`. -/
theorem isRelCycle_zigzagSliceRight_CC {b d i : ℤ} {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  isRelCycle_zigzagSliceRight_of_rel K R (subdivideLinear_mem_splitPair_of_bot K R i) hpz
/-- Cycle property of `zigzagSliceRight` in `K_i` for an open-open cycle `K̄(b, d)`. -/
theorem isRelCycle_zigzagSliceRight_OO {b d i : ℤ} (hbi : b ≤ i) (hid : i + 1 ≤ d) {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  isRelCycle_zigzagSliceRight_of_rel K R (subdivideLinear_mem_splitPair_of_sup K R i hbi hid) hpz
/-- Vanishing of `∂(zigzagSliceRight ...)` in degree `r + 1` for `K̄(b, d]` (`b ≤ i`). -/
theorem boundary_zigzagSliceRight_eq_zero_OC {b d i : ℤ} (hbi : b ≤ i) {r : ℕ}
    {pz : PrismChain K R (r + 2)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (r + 2) pz) :
    boundary K.complex R r (zigzagSliceRight K R (r + 1) pz i) = 0 :=
  boundary_eq_zero_of_atTime_isRelCycle K R (isRelCycle_zigzagSliceRight_OC K R hbi hpz)
/-- Vanishing of `∂(zigzagSliceRight ...)` in degree `r + 1` for `K̄[b, d)` (`i + 1 ≤ d`). -/
theorem boundary_zigzagSliceRight_eq_zero_CO {b d i : ℤ} (hid : i + 1 ≤ d) {r : ℕ}
    {pz : PrismChain K R (r + 2)} (hpz : IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (r + 2) pz) :
    boundary K.complex R r (zigzagSliceRight K R (r + 1) pz i) = 0 :=
  boundary_eq_zero_of_atTime_isRelCycle K R (isRelCycle_zigzagSliceRight_CO K R hid hpz)
/-- Vanishing of `∂(zigzagSliceRight ...)` in degree `r + 1` for `K̄[b, d]`. -/
theorem boundary_zigzagSliceRight_eq_zero_CC {b d i : ℤ} {r : ℕ} {pz : PrismChain K R (r + 2)}
    (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (r + 2) pz) :
    boundary K.complex R r (zigzagSliceRight K R (r + 1) pz i) = 0 :=
  boundary_eq_zero_of_atTime_isRelCycle K R (isRelCycle_zigzagSliceRight_CC K R hpz)
/-- Vanishing of `∂(zigzagSliceRight ...)` in degree `r + 1` for `K̄(b, d)`. -/
theorem boundary_zigzagSliceRight_eq_zero_OO {b d i : ℤ} (hbi : b ≤ i) (hid : i + 1 ≤ d) {r : ℕ}
    {pz : PrismChain K R (r + 2)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (r + 2) pz) :
    boundary K.complex R r (zigzagSliceRight K R (r + 1) pz i) = 0 :=
  boundary_eq_zero_of_atTime_isRelCycle K R (isRelCycle_zigzagSliceRight_OO K R hbi hid hpz)
private theorem threeMapComposite_apply_eq_zigzagSliceRight_aux (i : ℤ)
    {A B : ChainSubcomplex (prismChainComplex K R)} (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle A B (q + 1) pz)
    (hcyc : IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i)) :
    (subdivideToSplitPairHomologyMap K R i hBA hsub (q + 1) ≫ splitConnectingToSlice K R i q ≫
        splitSliceToAtTimeLeft K R i q).hom (relHomologyClass hBA hpz) =
      atTimeHomologyClass K R i hcyc := by
  obtain ⟨_, hconn⟩ := splitConnectingToSlice_subdivideLinear_eq K R
    (isRelCycle_subdivideLinear K R i hsub hpz)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    subdivideToSplitPairHomologyMap_relHomologyClass, hconn,
    splitSliceToAtTimeLeft_relHomologyClass]
  exact atTimeHomologyClass_congr K R
    (splitSliceProj_splitRestrict_boundary_subdivide K R q i pz) _ _
/-- Three-map composite `H_{q+1}(K̄(b, d]) ⟶ H_q(K_i)` agrees with `zigzagSliceRight`. -/
theorem threeMapComposite_apply_eq_zigzagSliceRight_OC {b d i : ℤ} (hbd : b ≤ d) (hbi : b ≤ i)
    {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1) pz) :
    (zigzagExtractionMapOC K R i b d hbd hbi q).hom
        (relHomologyClass (prismInterlevel_mono K R le_rfl hbd) hpz) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceRight_OC K R hbi hpz) :=
  threeMapComposite_apply_eq_zigzagSliceRight_aux K R i _ _ hpz _
/-- Three-map composite `H_{q+1}(K̄[b, d)) ⟶ H_q(K_i)` agrees with `zigzagSliceRight`. -/
theorem threeMapComposite_apply_eq_zigzagSliceRight_CO {b d i : ℤ} (hbd : b ≤ d) (hid : i + 1 ≤ d)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle
      (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (zigzagExtractionMapCO K R i b d hbd hid q).hom
        (relHomologyClass (prismInterlevel_mono K R hbd le_rfl) hpz) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceRight_CO K R hid hpz) :=
  threeMapComposite_apply_eq_zigzagSliceRight_aux K R i _ _ hpz _
/-- Three-map composite `H_{q+1}(K̄[b, d]) ⟶ H_q(K_i)` agrees with `zigzagSliceRight`. -/
theorem threeMapComposite_apply_eq_zigzagSliceRight_CC {b d i : ℤ} {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1) pz) :
    (zigzagExtractionMapCC K R i b d q).hom (relHomologyClass bot_le hpz) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceRight_CC K R hpz) :=
  threeMapComposite_apply_eq_zigzagSliceRight_aux K R i _ _ hpz _
/-- Three-map composite `H_{q+1}(K̄(b, d)) ⟶ H_q(K_i)` agrees with `zigzagSliceRight`. -/
theorem threeMapComposite_apply_eq_zigzagSliceRight_OO {b d i : ℤ} (hbi : b ≤ i) (hid : i + 1 ≤ d)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (zigzagExtractionMapOO K R i b d hbi hid q).hom (relHomologyClass le_top hpz) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceRight_OO K R hbi hid hpz) :=
  threeMapComposite_apply_eq_zigzagSliceRight_aux K R i _ _ hpz _
/-- Helper cycle lemma for `zigzagSliceRight` shifted to time `t = i + 1`. -/
theorem isRelCycle_zigzagSliceRight_of_succ_eq {i t : ℤ} (hit : i + 1 = t)
    {A B : ChainSubcomplex (prismChainComplex K R)}
    (hsub : ∀ p x, x ∈ B.level p → subdivideLinear K R i p x ∈ (splitPairSub K R i).level p)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle A B (q + 1) pz) :
    IsRelCycle ((K.atTime t).chainSubcomplex R) ⊥ q (zigzagSliceRight K R q pz i) :=
  hit ▸ isRelCycle_zigzagSliceRight_succ_of_split K R (isRelCycle_subdivideLinear K R i hsub hpz)
/-- Helper cycle lemma for `zigzagSliceLeft` in `K.atTime i`. -/
theorem isRelCycle_zigzagSliceLeft_of_rel {i : ℤ} {A B : ChainSubcomplex (prismChainComplex K R)}
    (hsub : ∀ p x, x ∈ B.level p →
      subdivideLinear K R (i - 1) p x ∈ (splitPairSub K R (i - 1)).level p)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle A B (q + 1) pz) :
    IsRelCycle ((K.atTime i).chainSubcomplex R) ⊥ q (zigzagSliceLeft K R q pz i) := by
  rw [zigzagSliceLeft_def]; exact isRelCycle_zigzagSliceRight_of_succ_eq K R (by omega) hsub hpz
private theorem threeMapComposite_right_apply_eq_zigzagSliceLeft_aux {i : ℤ}
    {A B : ChainSubcomplex (prismChainComplex K R)} (hBA : B ≤ A)
    (hsub : ∀ p x, x ∈ B.level p →
      subdivideLinear K R (i - 1) p x ∈ (splitPairSub K R (i - 1)).level p)
    {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle A B (q + 1) pz) :
    (atTimeHomologyMap K R (by rw [show i - 1 + 1 = i by omega]) q).hom
        ((subdivideToSplitPairHomologyMap K R (i - 1) hBA hsub (q + 1) ≫
            splitConnectingToSlice K R (i - 1) q ≫ splitSliceToAtTimeRight K R (i - 1) q).hom
          (relHomologyClass hBA hpz)) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceLeft_of_rel K R hsub hpz) := by
  obtain ⟨_, hconn⟩ := splitConnectingToSlice_subdivideLinear_eq K R
    (isRelCycle_subdivideLinear K R (i - 1) hsub hpz)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    subdivideToSplitPairHomologyMap_relHomologyClass, hconn,
    splitSliceToAtTimeRight_relHomologyClass, atTimeHomologyMap_atTimeHomologyClass]
  exact atTimeHomologyClass_congr K R (by simpa [zigzagSliceLeft_def] using
    splitSliceProj_splitRestrict_boundary_subdivide K R q (i - 1) pz) _ _
/-- Three-map composite into `H_q(K_i)` via `(i - 1) + ε` equals `zigzagSliceLeft` (`OC`). -/
theorem threeMapComposite_right_apply_eq_zigzagSliceLeft_OC {b d i : ℤ} (hbd : b ≤ d)
    (hbi : b ≤ i - 1) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1) pz) :
    (atTimeHomologyMap K R (by rw [show i - 1 + 1 = i by omega]) q).hom
        ((subdivideHomologyMapOC K R (i - 1) b d hbd hbi (q + 1) ≫
            splitConnectingToSlice K R (i - 1) q ≫ splitSliceToAtTimeRight K R (i - 1) q).hom
          (relHomologyClass (prismInterlevel_mono K R le_rfl hbd) hpz)) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_sublevel K R (i - 1) hbi) hpz) :=
  threeMapComposite_right_apply_eq_zigzagSliceLeft_aux K R _ _ hpz
/-- Three-map composite into `H_q(K_i)` via `(i - 1) + ε` equals `zigzagSliceLeft` (`CO`). -/
theorem threeMapComposite_right_apply_eq_zigzagSliceLeft_CO {b d i : ℤ} (hbd : b ≤ d)
    (hid : i ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle
      (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (atTimeHomologyMap K R (by rw [show i - 1 + 1 = i by omega]) q).hom
        ((subdivideHomologyMapCO K R (i - 1) b d hbd (by omega) (q + 1) ≫
            splitConnectingToSlice K R (i - 1) q ≫ splitSliceToAtTimeRight K R (i - 1) q).hom
          (relHomologyClass (prismInterlevel_mono K R hbd le_rfl) hpz)) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_superlevel K R (i - 1) (by omega)) hpz) :=
  threeMapComposite_right_apply_eq_zigzagSliceLeft_aux K R _ _ hpz
/-- Three-map composite into `H_q(K_i)` via `(i - 1) + ε` equals `zigzagSliceLeft` (`CC`). -/
theorem threeMapComposite_right_apply_eq_zigzagSliceLeft_CC {b d i : ℤ} {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1) pz) :
    (atTimeHomologyMap K R (by rw [show i - 1 + 1 = i by omega]) q).hom
        ((subdivideHomologyMapCC K R (i - 1) b d (q + 1) ≫
            splitConnectingToSlice K R (i - 1) q ≫ splitSliceToAtTimeRight K R (i - 1) q).hom
          (relHomologyClass bot_le hpz)) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_bot K R (i - 1)) hpz) :=
  threeMapComposite_right_apply_eq_zigzagSliceLeft_aux K R _ _ hpz
/-- Symmetric three-map composite into `H_q(K_i)` via `(i - 1) + ε` equals `zigzagSliceLeft`. -/
theorem threeMapComposite_right_apply_eq_zigzagSliceLeft_OO {b d i : ℤ} (hbi : b ≤ i - 1)
    (hid : i ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (atTimeHomologyMap K R (by rw [show i - 1 + 1 = i by omega]) q).hom
        ((subdivideHomologyMapOO K R (i - 1) b d hbi (by omega) (q + 1) ≫
            splitConnectingToSlice K R (i - 1) q ≫ splitSliceToAtTimeRight K R (i - 1) q).hom
          (relHomologyClass le_top hpz)) =
      atTimeHomologyClass K R i (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_sup K R (i - 1) hbi (by omega)) hpz) :=
  threeMapComposite_right_apply_eq_zigzagSliceLeft_aux K R _ _ hpz
/-- Coefficient of `∂pz` on `σ × t` is `∂(pz_vert t) σ + z(t - 1) σ - z(t) σ`. -/
theorem prismBoundary_apply_vert (q : ℕ) (pz : PrismChain K R (q + 1)) (t : ℤ)
    (σ : K.Simplex q) (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) :
    prismBoundary K R q pz (.vert σ t hmin hmax) =
      boundary K.complex R q (prismVertSlice K R (q + 1) pz t) σ +
        zigzagSliceRight K R q pz (t - 1) σ - zigzagSliceRight K R q pz t σ := by
  classical
  refine linear_eq_univ ((Finsupp.lapply (R := R) (.vert σ t hmin hmax)).comp
      (prismBoundary K R q))
    ((Finsupp.lapply (R := R) σ).comp ((boundary K.complex R q).comp (Finsupp.linearCombination R
      (prismVertSliceCell K R (q + 1) t)) + Finsupp.linearCombination R
      (zigzagSliceRightCell K R q (t - 1)) - Finsupp.linearCombination R
      (zigzagSliceRightCell K R q t))) (fun c ↦ ?_) pz
  simp only [LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    Finsupp.lapply_apply, prismBoundary_single_one, ← prismVertSlice_def, ← zigzagSliceRight_def]
  cases c with
  | vert τ t' _ _ =>
      rw [prismBoundaryCell_vert, Finset.sum_apply', zigzagSliceRight_single_vert,
        zigzagSliceRight_single_vert, Finsupp.zero_apply, add_zero, sub_zero]
      by_cases htt : t' = t
      · subst htt; simp [prismVertSlice_single_vert_eq, Finset.sum_apply', smul_eq_mul,
          Finsupp.single_apply, PrismCell.vert.injEq]
      · rw [prismVertSlice_single_vert_ne K R (q + 1) τ t' t htt, map_zero, Finsupp.zero_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [smul_eq_mul, htt]
  | horiz τ k h1 h2 =>
      rw [prismVertSlice_single_horiz, map_zero, Finsupp.zero_apply, zero_add]
      have hsv (s : ℤ) (hs1 : K.minTime τ ≤ s) (hs2 : s ≤ K.maxTime τ) (u : ℤ)
          (hsu : s = t ↔ k = u) :
          (Finsupp.single (PrismCell.vert τ s hs1 hs2) (1 : R)) (.vert σ t hmin hmax) =
            zigzagSliceRight K R q (Finsupp.single (.horiz τ k h1 h2) 1) u σ := by
        by_cases hku : k = u
        · subst hku; simp [Finsupp.single_apply, hsu]
        · simp [hku, show s ≠ t from fun h ↦ hku (hsu.1 h)]
      cases q <;> simp [hsv (k + 1) (by omega) h2 (t - 1) (by omega),
        hsv k h1 (by omega) t (by omega)]
/-- Single-step compatibility: if `∂pz` vanishes on `σ × t`, `z(t) - z(t - 1) = ∂(pz_vert t)`. -/
theorem zigzagSliceRight_sub_prev_eq_boundary_prismVertSlice {q : ℕ}
    {pz : PrismChain K R (q + 1)} (t : ℤ)
    (ht : ∀ (σ : K.Simplex q) (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ),
      prismBoundary K R q pz (.vert σ t hmin hmax) = 0) :
    zigzagSliceRight K R q pz t - zigzagSliceRight K R q pz (t - 1) =
      boundary K.complex R q (prismVertSlice K R (q + 1) pz t) := by
  ext σ; rw [Finsupp.sub_apply]; by_cases h : K.minTime σ ≤ t ∧ t ≤ K.maxTime σ
  · have hv := prismBoundary_apply_vert K R q pz t σ h.1 h.2; rw [ht σ h.1 h.2] at hv
    have h1 := sub_eq_zero.1 hv.symm; rw [add_comm] at h1; exact (eq_sub_of_add_eq' h1).symm
  · have hzero {z : K.Chain R q} (hz : z ∈ ((K.atTime t).chainSubcomplex R).level q) :
        z σ = 0 := Finsupp.notMem_support_iff.1 fun hs ↦
      h ((mem_atTime_iff K t σ).1 ((chainSubcomplex_level (K.atTime t) R q ▸ hz) hs))
    rw [hzero (zigzagSliceRight_mem_atTime K R q pz t),
      hzero (by simpa [sub_add_cancel] using zigzagSliceRight_mem_atTime_succ K R q pz (t - 1)),
      hzero (by simpa [chainComplex_d] using
        ((K.atTime t).chainSubcomplex R).d_mem q (prismVertSlice_mem_atTime K R (q + 1) pz t)),
      sub_zero]
private theorem apply_vert_eq_zero_of_interlevel {a b t : ℤ} (ht : ¬(a ≤ t ∧ t ≤ b)) {q : ℕ}
    {γ : PrismChain K R q} (hd : γ ∈ (prismInterlevel K R a b).level q) (σ : K.Simplex q)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) : γ (.vert σ t hmin hmax) = 0 := by
  rw [prismInterlevel_level, Finsupp.mem_supported] at hd
  exact Finsupp.notMem_support_iff.1 fun hs ↦
    ht (by simpa [PrismCell.timeMin_vert, PrismCell.timeMax_vert] using hd hs)
private theorem apply_vert_eq_zero_of_sup {b d t : ℤ} (hbt : b ≤ t - 1) (htd : t + 1 ≤ d) {q : ℕ}
    {γ : PrismChain K R q} (hd : γ ∈ (prismInterlevel K R (-1) b ⊔
      prismInterlevel K R d ((K.length : ℤ) + 1)).level q) (σ : K.Simplex q)
    (hmin : K.minTime σ ≤ t) (hmax : t ≤ K.maxTime σ) : γ (.vert σ t hmin hmax) = 0 := by
  rw [level_sup] at hd; rcases Submodule.mem_sup.1 hd with ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
  rw [Finsupp.add_apply, apply_vert_eq_zero_of_interlevel K R (by omega) hγ₁,
    apply_vert_eq_zero_of_interlevel K R (by omega) hγ₂, add_zero]
/-- Single-step zigzag slice compatibility for an open-open cycle (`b ≤ t - 1`, `t + 1 ≤ d`). -/
theorem zigzagSliceRight_sub_prev_eq_boundary_prismVertSlice_OO {b d t : ℤ} (hbt : b ≤ t - 1)
    (htd : t + 1 ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    zigzagSliceRight K R q pz t - zigzagSliceRight K R q pz (t - 1) =
      boundary K.complex R q (prismVertSlice K R (q + 1) pz t) :=
  zigzagSliceRight_sub_prev_eq_boundary_prismVertSlice K R t <|
    apply_vert_eq_zero_of_sup K R hbt htd (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Shifted backward zigzag inclusion `K_{2k + 2} ≤ K_{2k + 1}`. -/
theorem atTime_even_add_two_le_succ (k : ℤ) (hk0 : 0 ≤ 2 * k)
    (hklen : 2 * k + 2 ≤ (K.length : ℤ)) : K.atTime (2 * k + 2) ≤ K.atTime (2 * k + 1) := by
  simpa [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega] using
    K.atTime_even_le_pred (k + 1) (by omega) (by omega)
/-- Odd-vertex compatibility (`2k + 1`): `z(2k)` and `z(2k + 1)` agree in `H_q(K_{2k + 1})`. -/
theorem zigzagSlice_compatible_odd (k : ℤ) (hk0 : 0 ≤ 2 * k) (hklen : 2 * k + 2 ≤ (K.length : ℤ))
    {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hleft : IsRelCycle ((K.atTime (2 * k)).chainSubcomplex R) ⊥ q
      (zigzagSliceRight K R q pz (2 * k)))
    (hright : IsRelCycle ((K.atTime (2 * k + 2)).chainSubcomplex R) ⊥ q
      (zigzagSliceRight K R q pz (2 * k + 1)))
    (ht : ∀ (σ : K.Simplex q) (hmin : K.minTime σ ≤ 2 * k + 1) (hmax : 2 * k + 1 ≤ K.maxTime σ),
      prismBoundary K R q pz (.vert σ (2 * k + 1) hmin hmax) = 0) :
    (atTimeHomologyMap K R (K.atTime_even_le_succ k hk0 (by omega)) q).hom
        (atTimeHomologyClass K R (2 * k) hleft) =
      (atTimeHomologyMap K R (atTime_even_add_two_le_succ K k hk0 hklen) q).hom
        (atTimeHomologyClass K R (2 * k + 2) hright) := by
  rw [atTimeHomologyMap_atTimeHomologyClass, atTimeHomologyMap_atTimeHomologyClass,
    atTimeHomologyClass_eq_iff]; refine ⟨-prismVertSlice K R (q + 1) pz (2 * k + 1),
    neg_mem (prismVertSlice_mem_atTime K R (q + 1) pz (2 * k + 1)), ?_⟩
  have hsub := zigzagSliceRight_sub_prev_eq_boundary_prismVertSlice K R (2 * k + 1) ht
  rw [show (2 * k + 1 : ℤ) - 1 = 2 * k by omega] at hsub; rw [map_neg, ← neg_sub, hsub]
/-- Zigzag compatibility at an odd vertex `2k + 1` for an open-open cycle `K̄(b, d)`. -/
theorem zigzagSlice_compatible_odd_OO {b d : ℤ} (k : ℤ) (hk0 : 0 ≤ 2 * k)
    (hklen : 2 * k + 2 ≤ (K.length : ℤ)) (hb : b ≤ 2 * k) (hd : 2 * k + 2 ≤ d) {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (atTimeHomologyMap K R (K.atTime_even_le_succ k hk0 (by omega)) q).hom
        (atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_OO K R hb (by omega) hpz)) =
      (atTimeHomologyMap K R (atTime_even_add_two_le_succ K k hk0 hklen) q).hom
        (atTimeHomologyClass K R (2 * k + 2) <| isRelCycle_zigzagSliceRight_of_succ_eq K R
          (by omega) (subdivideLinear_mem_splitPair_of_sup K R (2 * k + 1)
            (by omega) (by omega)) hpz) :=
  zigzagSlice_compatible_odd K R k hk0 hklen _ _ <| apply_vert_eq_zero_of_sup K R (b := b)
    (d := d) (t := 2 * k + 1) (by omega) (by omega)
    (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an odd vertex `2k + 1` for an open-closed cycle `K̄(b, d]`. -/
theorem zigzagSlice_compatible_odd_OC {b d : ℤ} (k : ℤ) (hk0 : 0 ≤ 2 * k)
    (hklen : 2 * k + 2 ≤ (K.length : ℤ)) (hb : b ≤ 2 * k) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1) pz) :
    (atTimeHomologyMap K R (K.atTime_even_le_succ k hk0 (by omega)) q).hom
        (atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_OC K R hb hpz)) =
      (atTimeHomologyMap K R (atTime_even_add_two_le_succ K k hk0 hklen) q).hom
        (atTimeHomologyClass K R (2 * k + 2) <| isRelCycle_zigzagSliceRight_of_succ_eq K R
          (by omega) (subdivideLinear_mem_splitPair_of_sublevel K R (2 * k + 1)
            (by omega)) hpz) :=
  zigzagSlice_compatible_odd K R k hk0 hklen _ _ <| apply_vert_eq_zero_of_interlevel K R (a := -1)
    (b := b) (t := 2 * k + 1) (by omega) (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an odd vertex `2k + 1` for a closed-open cycle `K̄[b, d)`. -/
theorem zigzagSlice_compatible_odd_CO {b d : ℤ} (k : ℤ) (hk0 : 0 ≤ 2 * k)
    (hklen : 2 * k + 2 ≤ (K.length : ℤ)) (hd : 2 * k + 2 ≤ d) {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    (atTimeHomologyMap K R (K.atTime_even_le_succ k hk0 (by omega)) q).hom
        (atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_CO K R (by omega) hpz)) =
      (atTimeHomologyMap K R (atTime_even_add_two_le_succ K k hk0 hklen) q).hom
        (atTimeHomologyClass K R (2 * k + 2) <| isRelCycle_zigzagSliceRight_of_succ_eq K R
          (by omega) (subdivideLinear_mem_splitPair_of_superlevel K R (2 * k + 1)
            (by omega)) hpz) :=
  zigzagSlice_compatible_odd K R k hk0 hklen _ _ <| apply_vert_eq_zero_of_interlevel K R
    (a := d) (b := (K.length : ℤ) + 1) (t := 2 * k + 1) (by omega)
    (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an odd vertex `2k + 1` for a closed-closed cycle `K̄[b, d]`. -/
theorem zigzagSlice_compatible_odd_CC {b d : ℤ} (k : ℤ) (hk0 : 0 ≤ 2 * k)
    (hklen : 2 * k + 2 ≤ (K.length : ℤ)) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1) pz) :
    (atTimeHomologyMap K R (K.atTime_even_le_succ k hk0 (by omega)) q).hom
        (atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_CC K R hpz)) =
      (atTimeHomologyMap K R (atTime_even_add_two_le_succ K k hk0 hklen) q).hom
        (atTimeHomologyClass K R (2 * k + 2) <| isRelCycle_zigzagSliceRight_of_succ_eq K R
          (by omega) (subdivideLinear_mem_splitPair_of_bot K R (2 * k + 1)) hpz) :=
  zigzagSlice_compatible_odd K R k hk0 hklen _ _ fun σ _ _ ↦ by
    simp [show prismBoundary K R q pz = 0 by simpa [prismChainComplex_d] using hpz.d_mem q]
/-- Even-vertex compatibility (`2k`): `z_left` and `z_right` agree in `H_q(K_{2k})`. -/
theorem zigzagSlice_compatible_even (k : ℤ) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hleft : IsRelCycle ((K.atTime (2 * k)).chainSubcomplex R) ⊥ q
      (zigzagSliceLeft K R q pz (2 * k)))
    (hright : IsRelCycle ((K.atTime (2 * k)).chainSubcomplex R) ⊥ q
      (zigzagSliceRight K R q pz (2 * k)))
    (ht : ∀ (σ : K.Simplex q) (hmin : K.minTime σ ≤ 2 * k) (hmax : 2 * k ≤ K.maxTime σ),
      prismBoundary K R q pz (.vert σ (2 * k) hmin hmax) = 0) :
    atTimeHomologyClass K R (2 * k) hright = atTimeHomologyClass K R (2 * k) hleft := by
  rw [atTimeHomologyClass_eq_iff]; exact ⟨prismVertSlice K R (q + 1) pz (2 * k),
    prismVertSlice_mem_atTime K R (q + 1) pz (2 * k), by simpa [zigzagSliceLeft_def] using
      zigzagSliceRight_sub_prev_eq_boundary_prismVertSlice K R (2 * k) ht⟩
/-- Zigzag compatibility at an even vertex `2k` for an open-open cycle `K̄(b, d)`. -/
theorem zigzagSlice_compatible_even_OO {b d : ℤ} (k : ℤ) (hb : b ≤ 2 * k - 1)
    (hd : 2 * k + 1 ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_OO K R (by omega) hd hpz) =
      atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_sup K R (2 * k - 1) hb (by omega)) hpz) :=
  zigzagSlice_compatible_even K R k _ _ <| apply_vert_eq_zero_of_sup K R (b := b) (d := d)
    (t := 2 * k) (by omega) (by omega) (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an even vertex `2k` for an open-closed cycle `K̄(b, d]`. -/
theorem zigzagSlice_compatible_even_OC {b d : ℤ} (k : ℤ) (hb : b ≤ 2 * k - 1) {q : ℕ}
    {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1) pz) :
    atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_OC K R (by omega) hpz) =
      atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_sublevel K R (2 * k - 1) hb) hpz) :=
  zigzagSlice_compatible_even K R k _ _ <| apply_vert_eq_zero_of_interlevel K R (a := -1)
    (b := b) (t := 2 * k) (by omega) (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an even vertex `2k` for a closed-open cycle `K̄[b, d)`. -/
theorem zigzagSlice_compatible_even_CO {b d : ℤ} (k : ℤ) (hd : 2 * k + 1 ≤ d) {q : ℕ}
    {pz : PrismChain K R (q + 1)} (hpz : IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz) :
    atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_CO K R hd hpz) =
      atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_superlevel K R (2 * k - 1) (by omega)) hpz) :=
  zigzagSlice_compatible_even K R k _ _ <| apply_vert_eq_zero_of_interlevel K R (a := d)
    (b := (K.length : ℤ) + 1) (t := 2 * k) (by omega)
    (by simpa [prismChainComplex_d] using hpz.d_mem q)
/-- Zigzag compatibility at an even vertex `2k` for a closed-closed cycle `K̄[b, d]`. -/
theorem zigzagSlice_compatible_even_CC {b d : ℤ} (k : ℤ) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1) pz) :
    atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceRight_CC K R hpz) =
      atTimeHomologyClass K R (2 * k) (isRelCycle_zigzagSliceLeft_of_rel K R
        (subdivideLinear_mem_splitPair_of_bot K R (2 * k - 1)) hpz) :=
  zigzagSlice_compatible_even K R k _ _ fun σ _ _ ↦ by
    simp [show prismBoundary K R q pz = 0 by simpa [prismChainComplex_d] using hpz.d_mem q]
end ZigzagRepresentatives
end Papers.arxiv_2502_17704
end
