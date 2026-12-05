module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18360.GraphWalks
public import PaperLib.Combinatorics.Grid.BoundaryConnectivity

/-!
# From $\mathbb{Z}^2$-Walks to $\mathbb{G}$-Walks, Elementary Squares, Lemma 3.2, and Corollary 3.3

This module formalizes Section III.D (`\label{sec: from Z^2 walks to G walks}`, `main.tex` lines
488–595) of François Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization of
Kitaev Codes as Generalized Bicycle Codes* (`arXiv:2504.18360v1`):

1. **From $\mathbb{Z}^2$-walks to $\mathbb{G}$-walks and Elementary Squares** (`main.tex`
   lines 488–577): lifting a $\mathbb{Z}^2$-walk $\gamma$ to the family of $\mathbb{G}$-walks
   $\{(C_\gamma)_{t_0} \mid t_0 \in \mathbb{Z}/n\mathbb{Z}\}$, the round-trip identity
   $(\gamma_{\mathcal{C}})_{C_0} = \mathcal{C}$, the four origin-anchored elementary squares
   `(DL)`, `(DR)`, `(UL)`, `(UR)` and shifted grid squares $S_{u,v}$, and their projection to
   elementary faces of $\mathbb{G}$ in $\mathrm{rs}(\mathbf{H}_Z)$.
2. **Lemma 3.2** (`\label{lemma: Z^2 cycles are sum of faces}`, `\label{lemma:key_lemma}`,
   `main.tex` lines 517–577): every closed $\mathbb{Z}^2$-walk (and in particular every simple
   $\mathbb{Z}^2$-cycle starting at the origin) projects to a sum of faces in
   $\mathrm{rs}(\mathbf{H}_Z)$.
3. **Corollary 3.3** (`\label{corollary:corolloraly_of_key_lemma}`, `main.tex` lines 581–595):
   if a closed walk $\mathcal{C}$ in $\mathbb{G}$ is not a sum of faces of $\mathbb{G}$, then its
   lifted endpoint
   $P_r = (n_1(\mathcal{C}) - n_{-1}(\mathcal{C}),
   n_\alpha(\mathcal{C}) - n_{-\alpha}(\mathcal{C}))$
   is a non-zero element of the lattice $\mathbb{L}$.

## Source correspondence

* Section III.D (`main.tex` lines 488–513) ↔ `Z2Walk`, `Z2Walk.toGWalk`, `GWalk.toZ2Walk`,
  `GWalk.toZ2Walk_toGWalk`.
* Section III.D (`main.tex` lines 517–577, `\label{lemma: Z^2 cycles are sum of faces}`,
  `\label{lemma:key_lemma}`) ↔ `elementarySquareDL`, `elementarySquareDR`, `elementarySquareUL`,
  `elementarySquareUR`, `shiftedSquareZ2Walk`, `Z2Walk.toGWalk_edgeVec_mem_zStabilizer_of_isClosed`,
  `Z2Walk.toGWalk_edgeVec_mem_zStabilizer_of_isSimpleCycle`.
* Section III.D (`main.tex` lines 585–595, `\label{corollary:corolloraly_of_key_lemma}`) ↔
  `GWalk.z2Endpoint_ne_zero_of_edgeVec_notMem_zStabilizer`,
  `GWalk.stepCount_sub_ne_zero_of_edgeVec_notMem_zStabilizer`,
  `GWalk.z2Endpoint_mem_gbLattice_and_ne_zero_of_isClosed`.
-/

public section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial SimpleGraph Combinatorics.Grid

/-! ### Section 1: From `ℤ²`-Walks to `𝔾`-Walks and Elementary Grid Squares -/

/-- An oriented unit-step walk `γ : γ_0 → ... → γ_r` in the integer lattice `ℤ²`, specified by
its starting point `start : ℤ × ℤ` and list of step directions `steps : List StepDir`
(`main.tex` Section III.D, lines 494–509). -/
structure Z2Walk where
  /-- The starting lattice point `γ_0 ∈ ℤ²`. -/
  start : ℤ × ℤ
  /-- The sequence of unit steps in `{(±1, 0), (0, ±1)}`. -/
  steps : List StepDir

namespace Z2Walk

/-- The number of steps `r` of a `ℤ²`-walk `γ`. -/
def length (γ : Z2Walk) : ℕ := γ.steps.length

/-- The ending point `γ_r ∈ ℤ²` of a `ℤ²`-walk `γ`. -/
def endPoint (γ : Z2Walk) : ℤ × ℤ := γ.start + (γ.steps.map stepZ2).sum

/-- A `ℤ²`-walk `γ` is closed (a loop) if its ending point equals its starting point
(`main.tex` line 519). -/
def IsClosed (γ : Z2Walk) : Prop := γ.endPoint = γ.start

/-- The sequence of `r + 1` visited lattice vertices `γ_0, γ_1, ..., γ_r` of a `ℤ²`-walk `γ`. -/
def vertices (γ : Z2Walk) : List (ℤ × ℤ) :=
  γ.steps.scanl (fun p d ↦ p + stepZ2 d) γ.start

/-- A `ℤ²`-walk `γ` is a simple cycle if it is closed and visits no vertex twice before returning
to its starting point (`main.tex` Lemma 3.2, line 519). -/
def IsSimpleCycle (γ : Z2Walk) : Prop :=
  γ.IsClosed ∧ γ.vertices.dropLast.Nodup

/-- The associated `𝔾`-walk `(C_γ)_{t_0}` starting at `t_0 + Φ(γ_0) ∈ ℤ/nℤ` (which equals `t_0`
when `γ_0 = (0, 0)`) and replicating the step sequence of `γ`
(`main.tex` Section III.D, lines 494–509, 558). -/
def toGWalk (n α : ℕ) (γ : Z2Walk) (t₀ : ZMod n) : GWalk n α :=
  ⟨t₀ + phiMap n 1 (α : ℤ) γ.start, γ.steps⟩

/-- When `γ` starts at the origin `(0, 0)`, the associated `𝔾`-walk `(C_γ)_{t_0}` starts at `t_0`
(`main.tex` lines 494, 519). -/
@[simp]
theorem toGWalk_start_of_origin (n α : ℕ) {γ : Z2Walk} (h0 : γ.start = (0, 0)) (t₀ : ZMod n) :
    (γ.toGWalk n α t₀).start = t₀ := by
  simp [toGWalk, h0]

end Z2Walk

namespace GWalk

variable {n α : ℕ}

/-- The lifted `ℤ²`-walk `γ_𝒞` starting at `(0, 0)` associated to a `𝔾`-walk `𝒞`
(`main.tex` Section III.C–III.D, lines 452, 491). -/
def toZ2Walk (C : GWalk n α) : Z2Walk :=
  ⟨(0, 0), C.steps⟩

@[simp]
theorem toZ2Walk_start (C : GWalk n α) : C.toZ2Walk.start = (0, 0) := by rfl

@[simp]
theorem toZ2Walk_steps (C : GWalk n α) : C.toZ2Walk.steps = C.steps := by rfl

/-- The ending point of the lifted `ℤ²`-walk `γ_𝒞` equals `C.z2Endpoint`. -/
@[simp]
theorem toZ2Walk_endPoint (C : GWalk n α) : C.toZ2Walk.endPoint = C.z2Endpoint := by
  simp [toZ2Walk, Z2Walk.endPoint, z2Endpoint_def]

/-- The lifted `ℤ²`-walk `γ_𝒞` is closed if and only if `C.z2Endpoint = (0, 0)`
(`main.tex` lines 484, 593). -/
theorem toZ2Walk_isClosed_iff (C : GWalk n α) :
    C.toZ2Walk.IsClosed ↔ C.z2Endpoint = (0, 0) := by
  rw [Z2Walk.IsClosed, C.toZ2Walk_endPoint, C.toZ2Walk_start]

/-- Every `𝔾`-walk `𝒞` is recovered from its lifted `ℤ²`-walk `γ_𝒞` as `(γ_𝒞)_{C_0}`
(`main.tex` Section III.D, line 512). -/
@[simp]
theorem toZ2Walk_toGWalk (C : GWalk n α) :
    C.toZ2Walk.toGWalk n α C.start = C := by
  cases C
  simp [toZ2Walk, Z2Walk.toGWalk]

end GWalk

/-- The elementary `ℤ²`-square cycle `(DL)` starting at `(0, 0)` with steps
`(+1, 0), (0, +1), (-1, 0), (0, -1)` (`main.tex` line 531). -/
def elementarySquareDL : Z2Walk :=
  ⟨(0, 0), [.posOne, .posAlpha, .negOne, .negAlpha]⟩

/-- The elementary `ℤ²`-square cycle `(DR)` starting at `(0, 0)` with steps
`(0, +1), (-1, 0), (0, -1), (+1, 0)` (`main.tex` line 534). -/
def elementarySquareDR : Z2Walk :=
  ⟨(0, 0), [.posAlpha, .negOne, .negAlpha, .posOne]⟩

/-- The elementary `ℤ²`-square cycle `(UL)` starting at `(0, 0)` with steps
`(0, -1), (+1, 0), (0, +1), (-1, 0)` (`main.tex` line 537). -/
def elementarySquareUL : Z2Walk :=
  ⟨(0, 0), [.negAlpha, .posOne, .posAlpha, .negOne]⟩

/-- The elementary `ℤ²`-square cycle `(UR)` starting at `(0, 0)` with steps
`(-1, 0), (0, -1), (+1, 0), (0, +1)` (`main.tex` line 540). -/
def elementarySquareUR : Z2Walk :=
  ⟨(0, 0), [.negOne, .negAlpha, .posOne, .posAlpha]⟩

/-- The shifted elementary `ℤ²`-square cycle `S_{u,v}` anchored at lower-left corner
`(u, v) ∈ ℤ²` (`main.tex` lines 556–562). -/
def shiftedSquareZ2Walk (u v : ℤ) : Z2Walk :=
  ⟨(u, v), [.posOne, .posAlpha, .negOne, .negAlpha]⟩

private theorem faceVec_eq_sum_indicatorVec (n : ℕ) [NeZero n] (α : ℕ) (p : ZMod n) :
    faceVec n α p =
      indicatorVec {Sum.inl p} + indicatorVec {Sum.inl (p + (α : ZMod n))} +
        indicatorVec {Sum.inr p} + indicatorVec {Sum.inr (p + 1)} := by
  ext (k | k)
  · rw [faceVec_def, stdGBCode_def, gbCode_hZ, gbHZ_inl, transpose_apply, circulantMatrix_apply]
    rw [circulantVec_one_add_X_pow n α (k - p)]
    simp only [Pi.add_apply, indicatorVec_apply, Finset.mem_singleton, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, add_zero]
    have h0 : ((0 : ZMod n) = k - p) ↔ k = p := by rw [eq_comm, sub_eq_zero]
    have hα : ((α : ZMod n) = k - p) ↔ k = p + (α : ZMod n) := by
      rw [eq_sub_iff_add_eq, eq_comm, add_comm]
    simp only [h0, hα]
  · rw [faceVec_def, stdGBCode_def, gbCode_hZ, gbHZ_inr, transpose_apply, circulantMatrix_apply]
    have hX := circulantVec_one_add_X_pow n 1 (k - p)
    rw [pow_one, Nat.cast_one] at hX
    rw [hX]
    simp only [Pi.add_apply, indicatorVec_apply, Finset.mem_singleton, reduceCtorEq,
      Sum.inr.injEq, ↓reduceIte, zero_add]
    have h0 : ((0 : ZMod n) = k - p) ↔ k = p := by rw [eq_comm, sub_eq_zero]
    have h1 : ((1 : ZMod n) = k - p) ↔ k = p + 1 := by
      rw [eq_sub_iff_add_eq, eq_comm, add_comm]
    simp only [h0, h1]

private theorem edgeVec_four_steps (n α : ℕ) (x : ZMod n) (d₁ d₂ d₃ d₄ : StepDir) :
    (GWalk.mk x [d₁, d₂, d₃, d₄] : GWalk n α).edgeVec =
      indicatorVec {stepEdge n α x d₁} +
        indicatorVec {stepEdge n α (x + stepZMod n α d₁) d₂} +
        indicatorVec {stepEdge n α (x + stepZMod n α d₁ + stepZMod n α d₂) d₃} +
        indicatorVec
          {stepEdge n α (x + stepZMod n α d₁ + stepZMod n α d₂ + stepZMod n α d₃) d₄} := by
  simp only [GWalk.edgeVec_def, GWalk.edgeXor_def, GWalk.edges_mk, GWalk.edgesAux_cons,
    GWalk.edgesAux_nil, List.foldr_cons, List.foldr_nil, indicatorVec_symmDiff,
    indicatorVec_empty, add_zero]
  abel

/-- The `𝔾`-walk associated to the shifted elementary square `S_{u,v}` at `t` has edge vector
equal to `faceVec n α (t + Φ(u, v))` (`main.tex` lines 558–562). -/
theorem shiftedSquareZ2Walk_toGWalk_edgeVec (n : ℕ) [NeZero n] (α : ℕ) (u v : ℤ) (t : ZMod n) :
    ((shiftedSquareZ2Walk u v).toGWalk n α t).edgeVec =
      faceVec n α (t + phiMap n 1 (α : ℤ) (u, v)) := by
  set p := t + phiMap n 1 (α : ℤ) (u, v)
  change (GWalk.mk p [.posOne, .posAlpha, .negOne, .negAlpha] : GWalk n α).edgeVec =
    faceVec n α p
  rw [edgeVec_four_steps, faceVec_eq_sum_indicatorVec]
  simp only [stepEdge_posOne, stepEdge_negOne, stepEdge_posAlpha, stepEdge_negAlpha,
    stepZMod_posOne, stepZMod_negOne, stepZMod_posAlpha]
  have h1 : p + 1 + (α : ZMod n) - 1 = p + (α : ZMod n) := by ring
  have h2 : p + 1 + (α : ZMod n) + -1 - (α : ZMod n) = p := by ring
  rw [h1, h2]
  abel

/-- The edge vector of `((shiftedSquareZ2Walk u v).toGWalk n α t)` belongs to `zStabilizer`. -/
theorem shiftedSquareZ2Walk_toGWalk_edgeVec_mem_zStabilizer (n : ℕ) [NeZero n] (α : ℕ)
    (u v : ℤ) (t : ZMod n) :
    ((shiftedSquareZ2Walk u v).toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer := by
  rw [shiftedSquareZ2Walk_toGWalk_edgeVec]
  exact faceVec_mem_zStabilizer n α _

/-- The `𝔾`-walk of the elementary square `(DL)` at `t` has edge vector `faceVec n α t`
(`main.tex` line 531). -/
theorem elementarySquareDL_toGWalk_edgeVec (n : ℕ) [NeZero n] (α : ℕ) (t : ZMod n) :
    (elementarySquareDL.toGWalk n α t).edgeVec = faceVec n α t := by
  simpa [elementarySquareDL, shiftedSquareZ2Walk] using
    shiftedSquareZ2Walk_toGWalk_edgeVec n α 0 0 t

/-- The `𝔾`-walk of the elementary square `(DR)` at `t` has edge vector `faceVec n α (t - 1)`
(`main.tex` line 534). -/
theorem elementarySquareDR_toGWalk_edgeVec (n : ℕ) [NeZero n] (α : ℕ) (t : ZMod n) :
    (elementarySquareDR.toGWalk n α t).edgeVec = faceVec n α (t - 1) := by
  have h0 : t + phiMap n 1 (α : ℤ) (0, 0) = t := by simp
  change (GWalk.mk (t + phiMap n 1 (α : ℤ) (0, 0))
    [.posAlpha, .negOne, .negAlpha, .posOne] : GWalk n α).edgeVec = faceVec n α (t - 1)
  rw [h0, edgeVec_four_steps, faceVec_eq_sum_indicatorVec]
  simp only [stepEdge_posOne, stepEdge_negOne, stepEdge_posAlpha, stepEdge_negAlpha,
    stepZMod_negOne, stepZMod_posAlpha, stepZMod_negAlpha]
  have h1 : t + (α : ZMod n) - 1 = t - 1 + (α : ZMod n) := by ring
  have h2 : t + (α : ZMod n) + -1 - (α : ZMod n) = t - 1 := by ring
  have h3 : t + (α : ZMod n) + -1 + -(α : ZMod n) = t - 1 := by ring
  have h4 : t - 1 + 1 = t := by ring
  rw [h1, h2, h3, h4]
  abel

/-- The `𝔾`-walk of the elementary square `(UL)` at `t` has edge vector `faceVec n α (t - α)`
(`main.tex` line 537). -/
theorem elementarySquareUL_toGWalk_edgeVec (n : ℕ) [NeZero n] (α : ℕ) (t : ZMod n) :
    (elementarySquareUL.toGWalk n α t).edgeVec = faceVec n α (t - (α : ZMod n)) := by
  have h0 : t + phiMap n 1 (α : ℤ) (0, 0) = t := by simp
  change (GWalk.mk (t + phiMap n 1 (α : ℤ) (0, 0))
    [.negAlpha, .posOne, .posAlpha, .negOne] : GWalk n α).edgeVec = faceVec n α (t - (α : ZMod n))
  rw [h0, edgeVec_four_steps, faceVec_eq_sum_indicatorVec]
  simp only [stepEdge_posOne, stepEdge_negOne, stepEdge_posAlpha, stepEdge_negAlpha,
    stepZMod_posOne, stepZMod_posAlpha, stepZMod_negAlpha]
  have h1 : t + -(α : ZMod n) = t - (α : ZMod n) := by ring
  have h2 : t - (α : ZMod n) + 1 + (α : ZMod n) - 1 = t - (α : ZMod n) + (α : ZMod n) := by ring
  rw [h1, h2]
  abel

/-- The `𝔾`-walk of the elementary square `(UR)` at `t` has edge vector `faceVec n α (t - 1 - α)`
(`main.tex` line 540). -/
theorem elementarySquareUR_toGWalk_edgeVec (n : ℕ) [NeZero n] (α : ℕ) (t : ZMod n) :
    (elementarySquareUR.toGWalk n α t).edgeVec = faceVec n α (t - 1 - (α : ZMod n)) := by
  have h0 : t + phiMap n 1 (α : ℤ) (0, 0) = t := by simp
  change (GWalk.mk (t + phiMap n 1 (α : ℤ) (0, 0))
    [.negOne, .negAlpha, .posOne, .posAlpha] : GWalk n α).edgeVec =
      faceVec n α (t - 1 - (α : ZMod n))
  rw [h0, edgeVec_four_steps, faceVec_eq_sum_indicatorVec]
  simp only [stepEdge_posOne, stepEdge_negOne, stepEdge_posAlpha, stepEdge_negAlpha,
    stepZMod_posOne, stepZMod_negOne, stepZMod_negAlpha]
  have h1 : t + -1 - (α : ZMod n) = t - 1 - (α : ZMod n) := by ring
  have h2 : t + -1 + -(α : ZMod n) = t - 1 - (α : ZMod n) := by ring
  have h3 : t - 1 - (α : ZMod n) + 1 = t - (α : ZMod n) := by ring
  have h4 : t - 1 - (α : ZMod n) + (α : ZMod n) = t - 1 := by ring
  rw [h1, h2, h3, h4]
  abel

/-- The edge vectors of the four origin-anchored elementary squares `(DL)`, `(DR)`, `(UL)`, `(UR)`
belong to `zStabilizer` (`main.tex` lines 529–541). -/
theorem elementarySquare_toGWalk_edgeVec_mem_zStabilizer (n : ℕ) [NeZero n] (α : ℕ) (t : ZMod n) :
    (elementarySquareDL.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer ∧
      (elementarySquareDR.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer ∧
      (elementarySquareUL.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer ∧
      (elementarySquareUR.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer := by
  rw [elementarySquareDL_toGWalk_edgeVec, elementarySquareDR_toGWalk_edgeVec,
    elementarySquareUL_toGWalk_edgeVec, elementarySquareUR_toGWalk_edgeVec]
  exact ⟨faceVec_mem_zStabilizer n α _, faceVec_mem_zStabilizer n α _,
    faceVec_mem_zStabilizer n α _, faceVec_mem_zStabilizer n α _⟩

/-! ### Section 2: Grid Cycle Space Homomorphism, Lemma 3.2, and Corollary 3.3 -/

private def z2ToFin2 (p : ℤ × ℤ) : Fin 2 → ℤ :=
  ![p.1, p.2]

@[simp]
private theorem z2ToFin2_zero (p : ℤ × ℤ) : z2ToFin2 p 0 = p.1 := rfl

@[simp]
private theorem z2ToFin2_one (p : ℤ × ℤ) : z2ToFin2 p 1 = p.2 := rfl

@[simp]
private theorem z2ToFin2_eq_iff {p q : ℤ × ℤ} : z2ToFin2 p = z2ToFin2 q ↔ p = q := by
  refine ⟨fun h ↦ Prod.ext (congrFun h 0) (congrFun h 1), fun h ↦ h ▸ rfl⟩

private theorem z2ToFin2_adj_stepZ2 (p : ℤ × ℤ) (d : StepDir) :
    (intLatticeGraph 2).Adj (z2ToFin2 p) (z2ToFin2 (p + stepZ2 d)) := by
  cases d <;> simp [intLatticeGraph_adj, Fin.sum_univ_two, z2ToFin2]

private def z2StepsEdgeXor : ℤ × ℤ → List StepDir → Finset (Sym2 (Fin 2 → ℤ))
  | _, [] => ∅
  | p, d :: ds =>
    symmDiff {s(z2ToFin2 p, z2ToFin2 (p + stepZ2 d))} (z2StepsEdgeXor (p + stepZ2 d) ds)

private theorem z2StepsEdgeXor_subset_edgeSet (p : ℤ × ℤ) (ds : List StepDir) :
    ∀ e ∈ z2StepsEdgeXor p ds, e ∈ (intLatticeGraph 2).edgeSet := by
  induction ds generalizing p with
  | nil => intro e he; simp [z2StepsEdgeXor] at he
  | cons d ds ih =>
    intro e he
    simp only [z2StepsEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton] at he
    rcases he with ⟨rfl, _⟩ | ⟨he', _⟩
    · exact z2ToFin2_adj_stepZ2 p d
    · exact ih (p + stepZ2 d) e he'

private theorem even_card_filter_symmDiff {β : Type*} [DecidableEq β] (A B : Finset β)
    (P : β → Prop) [DecidablePred P] :
    Even ((symmDiff A B).filter P).card ↔
      (Even (A.filter P).card ↔ Even (B.filter P).card) := by
  have hfilt : (symmDiff A B).filter P = symmDiff (A.filter P) (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hfilt]; set X := A.filter P; set Y := B.filter P
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    rw [show symmDiff X Y = (X \ Y) ∪ (Y \ X) from rfl, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2; omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private theorem even_card_filter_z2StepsEdgeXor_iff (p : ℤ × ℤ) (ds : List StepDir)
    (v : Fin 2 → ℤ) :
    Even ((z2StepsEdgeXor p ds).filter (v ∈ ·)).card ↔
      (v = z2ToFin2 p ↔ v = z2ToFin2 (p + (ds.map stepZ2).sum)) := by
  induction ds generalizing p with
  | nil => simp [z2StepsEdgeXor]
  | cons d ds ih =>
    set a := z2ToFin2 p
    set b := z2ToFin2 (p + stepZ2 d)
    have hab : a ≠ b := (z2ToFin2_adj_stepZ2 p d).ne
    rw [z2StepsEdgeXor, even_card_filter_symmDiff, ih (p + stepZ2 d)]
    have hsum : p + ((d :: ds).map stepZ2).sum = p + stepZ2 d + (ds.map stepZ2).sum := by
      simp [add_assoc]
    rw [hsum]
    set c := z2ToFin2 (p + stepZ2 d + (ds.map stepZ2).sum)
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin 2 → ℤ))).filter (v ∈ ·)).card ↔
        (v ≠ a ∧ v ≠ b) := by
      by_cases hv : v ∈ s(a, b)
      · simp only [Finset.filter_singleton, hv, ↓reduceIte, Finset.card_singleton]
        rw [Sym2.mem_iff] at hv
        exact ⟨fun h ↦ absurd h (by decide),
          fun ⟨_, _⟩ ↦ by rcases hv with rfl | rfl <;> contradiction⟩
      · simp only [Finset.filter_singleton, hv, ↓reduceIte, Finset.card_empty]
        rw [Sym2.mem_iff, not_or] at hv
        exact ⟨fun _ ↦ hv, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]
    have hnotab : ¬(v = a ∧ v = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
    tauto

private def gridPairProjVec (n α : ℕ) (t₀ : ZMod n) (x y : Fin 2 → ℤ) : GBEdge n → ZMod 2 :=
  if x 1 = y 1 ∧ (x 0 - y 0).natAbs = 1 then
    indicatorVec {Sum.inl (t₀ + phiMap n 1 (α : ℤ) (min (x 0) (y 0), x 1))}
  else if x 0 = y 0 ∧ (x 1 - y 1).natAbs = 1 then
    indicatorVec {Sum.inr (t₀ + phiMap n 1 (α : ℤ) (x 0, min (x 1) (y 1)))}
  else 0

private theorem gridPairProjVec_comm (n α : ℕ) (t₀ : ZMod n) (x y : Fin 2 → ℤ) :
    gridPairProjVec n α t₀ x y = gridPairProjVec n α t₀ y x := by
  dsimp only [gridPairProjVec]
  have h0 : (x 0 - y 0).natAbs = (y 0 - x 0).natAbs := by
    rw [← neg_sub (y 0) (x 0), Int.natAbs_neg]
  have h1 : (x 1 - y 1).natAbs = (y 1 - x 1).natAbs := by
    rw [← neg_sub (y 1) (x 1), Int.natAbs_neg]
  rw [h0, h1, min_comm (x 0) (y 0), min_comm (x 1) (y 1)]
  by_cases hx1 : x 1 = y 1
  · simp [hx1]
  · have hy1 : y 1 ≠ x 1 := Ne.symm hx1
    by_cases hx0 : x 0 = y 0
    · simp [hx1, hy1, hx0]
    · have hy0 : y 0 ≠ x 0 := Ne.symm hx0
      simp [hx1, hy1, hx0, hy0]

private def gridEdgeProjVec (n α : ℕ) (t₀ : ZMod n) :
    Sym2 (Fin 2 → ℤ) → (GBEdge n → ZMod 2) :=
  Sym2.lift ⟨gridPairProjVec n α t₀, gridPairProjVec_comm n α t₀⟩

private def gridEdgeSetProjVec (n α : ℕ) (t₀ : ZMod n)
    (S : Finset (Sym2 (Fin 2 → ℤ))) : GBEdge n → ZMod 2 :=
  ∑ e ∈ S, gridEdgeProjVec n α t₀ e

private theorem gridEdgeSetProjVec_symmDiff (n α : ℕ) (t₀ : ZMod n)
    (A B : Finset (Sym2 (Fin 2 → ℤ))) :
    gridEdgeSetProjVec n α t₀ (symmDiff A B) =
      gridEdgeSetProjVec n α t₀ A + gridEdgeSetProjVec n α t₀ B := by
  dsimp only [gridEdgeSetProjVec]
  have hA : ∑ e ∈ A, gridEdgeProjVec n α t₀ e =
      (∑ e ∈ A \ B, gridEdgeProjVec n α t₀ e) + ∑ e ∈ A ∩ B, gridEdgeProjVec n α t₀ e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ e ∈ B, gridEdgeProjVec n α t₀ e =
      (∑ e ∈ B \ A, gridEdgeProjVec n α t₀ e) + ∑ e ∈ A ∩ B, gridEdgeProjVec n α t₀ e := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hsd : ∑ e ∈ symmDiff A B, gridEdgeProjVec n α t₀ e =
      (∑ e ∈ A \ B, gridEdgeProjVec n α t₀ e) + ∑ e ∈ B \ A, gridEdgeProjVec n α t₀ e :=
    Finset.sum_union disjoint_sdiff_sdiff
  rw [hsd, hA, hB]
  ext idx
  simp only [Pi.add_apply]
  generalize (∑ e ∈ A \ B, gridEdgeProjVec n α t₀ e) idx = a
  generalize (∑ e ∈ B \ A, gridEdgeProjVec n α t₀ e) idx = b
  generalize (∑ e ∈ A ∩ B, gridEdgeProjVec n α t₀ e) idx = c
  revert a b c; decide

private theorem gridEdgeProjVec_stepZ2 (n α : ℕ) (t₀ : ZMod n) (p : ℤ × ℤ) (d : StepDir) :
    gridEdgeProjVec n α t₀ s(z2ToFin2 p, z2ToFin2 (p + stepZ2 d)) =
      indicatorVec {stepEdge n α (t₀ + phiMap n 1 (α : ℤ) p) d} := by
  rcases p with ⟨u, v⟩
  cases d with
  | posOne =>
    have hp : (u, v) + stepZ2 .posOne = (u + 1, v) := by ext <;> simp
    rw [hp]
    change gridPairProjVec n α t₀ (z2ToFin2 (u, v)) (z2ToFin2 (u + 1, v)) = _
    have hsub : (u - (u + 1)).natAbs = 1 := by omega
    have hmin : min u (u + 1) = u := min_eq_left (by omega)
    simp only [gridPairProjVec, z2ToFin2_zero, z2ToFin2_one, hsub, hmin, stepEdge_posOne,
      and_self, ↓reduceIte]
  | negOne =>
    have hp : (u, v) + stepZ2 .negOne = (u - 1, v) := by ext <;> simp; ring
    rw [hp]
    change gridPairProjVec n α t₀ (z2ToFin2 (u, v)) (z2ToFin2 (u - 1, v)) = _
    have hsub : (u - (u - 1)).natAbs = 1 := by omega
    have hmin : min u (u - 1) = u - 1 := by omega
    have hphi : t₀ + phiMap n 1 (α : ℤ) (u - 1, v) =
        t₀ + phiMap n 1 (α : ℤ) (u, v) - 1 := by
      simp only [phiMap_apply]; push_cast; ring
    simp only [gridPairProjVec, z2ToFin2_zero, z2ToFin2_one, hsub, hmin, hphi, stepEdge_negOne,
      and_self, ↓reduceIte]
  | posAlpha =>
    have hp : (u, v) + stepZ2 .posAlpha = (u, v + 1) := by ext <;> simp
    rw [hp]
    change gridPairProjVec n α t₀ (z2ToFin2 (u, v)) (z2ToFin2 (u, v + 1)) = _
    have hne : v ≠ v + 1 := by omega
    have hsub : (v - (v + 1)).natAbs = 1 := by omega
    have hmin : min v (v + 1) = v := min_eq_left (by omega)
    simp only [gridPairProjVec, z2ToFin2_zero, z2ToFin2_one, hne, hsub, hmin, stepEdge_posAlpha,
      false_and, and_self, ↓reduceIte]
  | negAlpha =>
    have hp : (u, v) + stepZ2 .negAlpha = (u, v - 1) := by ext <;> simp; ring
    rw [hp]
    change gridPairProjVec n α t₀ (z2ToFin2 (u, v)) (z2ToFin2 (u, v - 1)) = _
    have hne : v ≠ v - 1 := by omega
    have hsub : (v - (v - 1)).natAbs = 1 := by omega
    have hmin : min v (v - 1) = v - 1 := by omega
    have hphi : t₀ + phiMap n 1 (α : ℤ) (u, v - 1) =
        t₀ + phiMap n 1 (α : ℤ) (u, v) - (α : ZMod n) := by
      simp only [phiMap_apply]; push_cast; ring
    simp only [gridPairProjVec, z2ToFin2_zero, z2ToFin2_one, hne, hsub, hmin, hphi,
      stepEdge_negAlpha, false_and, and_self, ↓reduceIte]

private theorem gridEdgeSetProjVec_z2StepsEdgeXor (n α : ℕ) (t₀ : ZMod n)
    (p : ℤ × ℤ) (ds : List StepDir) :
    gridEdgeSetProjVec n α t₀ (z2StepsEdgeXor p ds) =
      (GWalk.mk (t₀ + phiMap n 1 (α : ℤ) p) ds : GWalk n α).edgeVec := by
  induction ds generalizing p with
  | nil =>
    simp [z2StepsEdgeXor, gridEdgeSetProjVec, GWalk.edgeVec_def, GWalk.edgeXor_def]
  | cons d ds ih =>
    rw [z2StepsEdgeXor, gridEdgeSetProjVec_symmDiff]
    have hsing : gridEdgeSetProjVec n α t₀ {s(z2ToFin2 p, z2ToFin2 (p + stepZ2 d))} =
        indicatorVec {stepEdge n α (t₀ + phiMap n 1 (α : ℤ) p) d} := by
      simp [gridEdgeSetProjVec, gridEdgeProjVec_stepZ2]
    have hnext : t₀ + phiMap n 1 (α : ℤ) (p + stepZ2 d) =
        t₀ + phiMap n 1 (α : ℤ) p + stepZMod n α d := by
      rw [map_add, phiMap_stepZ2, add_assoc]
    rw [hsing, ih (p + stepZ2 d), hnext]
    simp [GWalk.edgeVec_def, GWalk.edgeXor_def, indicatorVec_symmDiff]

private theorem symmDiff_singleton_eq_insert {β : Type*} [DecidableEq β]
    (a : β) (S : Finset β) (ha : a ∉ S) :
    symmDiff {a} S = insert a S := by
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1),
    fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ ha⟩)
      (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ ha (h1 ▸ h2)⟩)⟩

private theorem unitSquareEdges_zero_one_eq_z2StepsEdgeXor (x : Fin 2 → ℤ) :
    unitSquareEdges x 0 1 (by decide) =
      z2StepsEdgeXor (x 0, x 1) [.posOne, .posAlpha, .negOne, .negAlpha] := by
  set u := x 0
  set v := x 1
  have hx0 : x = z2ToFin2 (u, v) := by ext k; fin_cases k <;> rfl
  have hx1 : x + intAxisPoint 2 0 1 = z2ToFin2 (u + 1, v) := by
    ext k; fin_cases k <;> simp [z2ToFin2, u, v]
  have hx12 : x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1 = z2ToFin2 (u + 1, v + 1) := by
    ext k; fin_cases k <;> simp [z2ToFin2, u, v]
  have hx2 : x + intAxisPoint 2 1 1 = z2ToFin2 (u, v + 1) := by
    ext k; fin_cases k <;> simp [z2ToFin2, u, v]
  have hp1 : (u, v) + stepZ2 .posOne = (u + 1, v) := by ext <;> simp
  have hp2 : (u + 1, v) + stepZ2 .posAlpha = (u + 1, v + 1) := by ext <;> simp
  have hp3 : (u + 1, v + 1) + stepZ2 .negOne = (u, v + 1) := by ext <;> simp
  have hp4 : (u, v + 1) + stepZ2 .negAlpha = (u, v) := by ext <;> simp
  have hbot : symmDiff ({s(z2ToFin2 (u, v + 1), z2ToFin2 (u, v))} :
      Finset (Sym2 (Fin 2 → ℤ))) ∅ = {s(z2ToFin2 (u, v + 1), z2ToFin2 (u, v))} := by
    ext z; simp [Finset.mem_symmDiff]
  rw [unitSquareEdges_def, hx12, hx1, hx2, hx0]
  simp only [z2StepsEdgeXor, hp1, hp2, hp3, hp4, hbot]
  have hmem3 : s(z2ToFin2 (u + 1, v + 1), z2ToFin2 (u, v + 1)) ∉
      ({s(z2ToFin2 (u, v + 1), z2ToFin2 (u, v))} : Finset (Sym2 (Fin 2 → ℤ))) := by
    simp only [Finset.mem_singleton, Sym2.eq_iff, z2ToFin2_eq_iff, Prod.mk.injEq]
    omega
  rw [symmDiff_singleton_eq_insert _ _ hmem3]
  have hmem2 : s(z2ToFin2 (u + 1, v), z2ToFin2 (u + 1, v + 1)) ∉
      ({s(z2ToFin2 (u + 1, v + 1), z2ToFin2 (u, v + 1)),
        s(z2ToFin2 (u, v + 1), z2ToFin2 (u, v))} : Finset (Sym2 (Fin 2 → ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, z2ToFin2_eq_iff,
      Prod.mk.injEq]
    omega
  rw [symmDiff_singleton_eq_insert _ _ hmem2]
  have hmem1 : s(z2ToFin2 (u, v), z2ToFin2 (u + 1, v)) ∉
      ({s(z2ToFin2 (u + 1, v), z2ToFin2 (u + 1, v + 1)),
        s(z2ToFin2 (u + 1, v + 1), z2ToFin2 (u, v + 1)),
        s(z2ToFin2 (u, v + 1), z2ToFin2 (u, v))} : Finset (Sym2 (Fin 2 → ℤ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, z2ToFin2_eq_iff,
      Prod.mk.injEq]
    omega
  rw [symmDiff_singleton_eq_insert _ _ hmem1]

private theorem unitSquareEdges_one_zero_eq_zero_one (x : Fin 2 → ℤ) :
    unitSquareEdges x 1 0 (by decide) = unitSquareEdges x 0 1 (by decide) := by
  rw [unitSquareEdges_def, unitSquareEdges_def]
  have h12 : x + intAxisPoint 2 1 1 + intAxisPoint 2 0 1 =
      x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1 := by abel
  rw [h12]
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := x) (b := x + intAxisPoint 2 1 1),
    Sym2.eq_swap (a := x + intAxisPoint 2 1 1)
      (b := x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1),
    Sym2.eq_swap (a := x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1)
      (b := x + intAxisPoint 2 0 1),
    Sym2.eq_swap (a := x + intAxisPoint 2 0 1) (b := x)]
  tauto

private theorem gridEdgeSetProjVec_unitSquareEdges (n : ℕ) [NeZero n] (α : ℕ) (t₀ : ZMod n)
    (x : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j) :
    gridEdgeSetProjVec n α t₀ (unitSquareEdges x i j hij) =
      faceVec n α (t₀ + phiMap n 1 (α : ℤ) (x 0, x 1)) := by
  have heq : unitSquareEdges x i j hij = unitSquareEdges x 0 1 (by decide) := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · rfl
    · exact unitSquareEdges_one_zero_eq_zero_one x
    · exact False.elim (hij rfl)
  rw [heq, unitSquareEdges_zero_one_eq_z2StepsEdgeXor, gridEdgeSetProjVec_z2StepsEdgeXor]
  exact shiftedSquareZ2Walk_toGWalk_edgeVec n α (x 0) (x 1) t₀

private theorem gridEdgeSetProjVec_foldr_symmDiff_mem_zStabilizer (n : ℕ) [NeZero n] (α : ℕ)
    (t₀ : ZMod n) (L : List (Finset (Sym2 (Fin 2 → ℤ))))
    (hL : ∀ S ∈ L, ∃ (x : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j),
      S = unitSquareEdges x i j hij) :
    gridEdgeSetProjVec n α t₀ (L.foldr symmDiff ∅) ∈ (stdGBCode n α).zStabilizer := by
  induction L with
  | nil =>
    simp only [List.foldr_nil, gridEdgeSetProjVec, Finset.sum_empty]
    exact (stdGBCode n α).zStabilizer.zero_mem
  | cons S L ih =>
    rw [List.foldr_cons, gridEdgeSetProjVec_symmDiff]
    obtain ⟨x, i, j, hij, rfl⟩ := hL S List.mem_cons_self
    rw [gridEdgeSetProjVec_unitSquareEdges]
    exact (stdGBCode n α).zStabilizer.add_mem (faceVec_mem_zStabilizer n α _)
      (ih fun T hT ↦ hL T (List.mem_cons_of_mem _ hT))

/-- For any closed `ℤ²`-walk `γ` (`γ.IsClosed`), the edge vector of the associated `𝔾`-walk
`(γ.toGWalk n α t)` belongs to the face space `(stdGBCode n α).zStabilizer`
(`main.tex` Section III.D, lines 484, 517–521). -/
theorem Z2Walk.toGWalk_edgeVec_mem_zStabilizer_of_isClosed (n : ℕ) [NeZero n] (α : ℕ)
    {γ : Z2Walk} (hγ : γ.IsClosed) (t : ZMod n) :
    (γ.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer := by
  rw [Z2Walk.toGWalk, ← gridEdgeSetProjVec_z2StepsEdgeXor n α t γ.start γ.steps]
  have heven : ∀ v : Fin 2 → ℤ, Even ((z2StepsEdgeXor γ.start γ.steps).filter (v ∈ ·)).card := by
    intro v
    rw [even_card_filter_z2StepsEdgeXor_iff]
    change v = z2ToFin2 γ.start ↔ v = z2ToFin2 γ.endPoint
    rw [hγ]
  obtain ⟨L, hLsq, hEq⟩ := exists_unitSquare_symmDiff_of_even_edges
    (z2StepsEdgeXor γ.start γ.steps) (z2StepsEdgeXor_subset_edgeSet γ.start γ.steps) heven
  rw [hEq]
  exact gridEdgeSetProjVec_foldr_symmDiff_mem_zStabilizer n α t L hLsq

/-- **Lemma 3.2** (`\label{lemma: Z^2 cycles are sum of faces}` / `\label{lemma:key_lemma}`,
`main.tex` lines 517–521):
If `γ : γ_0 = (0, 0) → ... → γ_r = (0, 0)` is a simple `ℤ²`-cycle starting at the origin, then
for all `t ∈ ℤ/nℤ`, the associated walk `(C_γ)_t` in `𝔾` starts at `t` and its edge vector is a
sum of faces of `𝔾`. -/
theorem Z2Walk.toGWalk_edgeVec_mem_zStabilizer_of_isSimpleCycle (n : ℕ) [NeZero n] (α : ℕ)
    {γ : Z2Walk} (h0 : γ.start = (0, 0)) (hγ : γ.IsSimpleCycle) (t : ZMod n) :
    (γ.toGWalk n α t).start = t ∧ (γ.toGWalk n α t).edgeVec ∈ (stdGBCode n α).zStabilizer :=
  ⟨γ.toGWalk_start_of_origin n α h0 t, γ.toGWalk_edgeVec_mem_zStabilizer_of_isClosed n α hγ.1 t⟩

/-- **Corollary 3.3 (endpoint form)** (`\label{corollary:corolloraly_of_key_lemma}`,
`main.tex` lines 581–595):
If `𝒞` is a walk in `𝔾` whose edge vector is not a sum of faces of `𝔾`
(`C.edgeVec ∉ (stdGBCode n α).zStabilizer`), then its lifted endpoint `P_r = C.z2Endpoint` is
non-zero. -/
theorem GWalk.z2Endpoint_ne_zero_of_edgeVec_notMem_zStabilizer {n α : ℕ} [NeZero n]
    {C : GWalk n α} (hnot : C.edgeVec ∉ (stdGBCode n α).zStabilizer) :
    C.z2Endpoint ≠ (0, 0) := by
  intro h0
  have hclosed : C.toZ2Walk.IsClosed := C.toZ2Walk_isClosed_iff.mpr h0
  have hmem := C.toZ2Walk.toGWalk_edgeVec_mem_zStabilizer_of_isClosed n α hclosed C.start
  rw [C.toZ2Walk_toGWalk] at hmem
  exact hnot hmem

/-- **Corollary 3.3 (step-count form)** (`\label{corollary:corolloraly_of_key_lemma}`,
`main.tex` lines 585–595):
If `𝒞` is a walk in `𝔾` whose edge vector is not a sum of faces of `𝔾`, then
`n_1(𝒞) - n_{-1}(𝒞) ≠ 0` or `n_α(𝒞) - n_{-α}(𝒞) ≠ 0`. -/
theorem GWalk.stepCount_sub_ne_zero_of_edgeVec_notMem_zStabilizer {n α : ℕ} [NeZero n]
    {C : GWalk n α} (hnot : C.edgeVec ∉ (stdGBCode n α).zStabilizer) :
    (C.stepCount .posOne : ℤ) - (C.stepCount .negOne : ℤ) ≠ 0 ∨
      (C.stepCount .posAlpha : ℤ) - (C.stepCount .negAlpha : ℤ) ≠ 0 := by
  have hne := C.z2Endpoint_ne_zero_of_edgeVec_notMem_zStabilizer hnot
  rw [C.z2Endpoint_eq_stepCount_sub, ne_eq, Prod.mk.injEq, not_and_or] at hne
  exact hne

/-- Combined Proposition 3.1 and Corollary 3.3 (`main.tex` line 619): for any closed walk `𝒞` in
`𝔾` whose edge vector is not a sum of faces, the lifted endpoint `P_r = C.z2Endpoint` belongs to
`𝕃 \ {(0, 0)}`. -/
theorem GWalk.z2Endpoint_mem_gbLattice_and_ne_zero_of_isClosed {n α : ℕ} [NeZero n]
    {C : GWalk n α} (hC : C.IsClosed) (hnot : C.edgeVec ∉ (stdGBCode n α).zStabilizer) :
    C.z2Endpoint ∈ gbLattice n (α : ℤ) ∧ C.z2Endpoint ≠ (0, 0) :=
  ⟨C.z2Endpoint_mem_gbLattice_of_isClosed hC,
    C.z2Endpoint_ne_zero_of_edgeVec_notMem_zStabilizer hnot⟩

end Papers.arxiv_2504_18360
