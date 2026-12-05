module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío
   Leonel, "Generalized cell maps", arXiv:2501.14126, https://arxiv.org/abs/2501.14126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CellStructure.Quotient

/-!
# Weak g-Cell Maps (`arXiv:2501.14126`, Section 2)

This module formalizes Section 2 ("Weak g-cell maps") of Carlos Islas, Benjamín A. Itzá-Ortiz,
and Rocío Leonel, *Generalized cell maps* (`main.tex`,
`arXiv:2501.14126`):

- `IsWeakGCellMap`: a function `f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq`
  carrying `G.limitRel`-related threads to `H.limitRel`-related threads (Section 2 Definition).
- `inducedWeakGCellMap`, `isWeakGCellMap_of_convergesToThread`,
  `isWeakGCellMap_inducedWeakGCellMap`, and `inducedWeakGCellMap_quotMap_eq`: induced weak g-cell
  map from a Debski–Tymchatyn cell map into a complete cell structure (`\label{inducedgcellmap}`)
  and equality of its induced quotient map with any converging thread limit class.
- `WeakGCellMap.quotMap` and `WeakGCellMap.continuous_quotMap`: the induced map
  $\widehat{f} : G^\ast \to H^\ast$ on quotient spaces (`\label{theoweakgcell}`) and continuity
  when `f` is continuous.
- `exists_weakGCellMap_quotMap_eq`: existence of a weak g-cell lift `f` with $\widehat{f} = F$
  for every map $F : G^\ast \to H^\ast$ (`\label{liftF}` base statement).
- `continuous_weakGCellMap_of_isOpenMap_quotProj` and
  `continuous_weakGCellMap_of_saturated_nhds_basis`: sharp verified repairs of `\label{liftF}` part
  (1) (correcting `V ⊂ H^*` to `V ⊆ H_∞`, equivalently openness + fiberwise saturation of open
  neighborhoods, and formulating the local saturated-neighborhood criterion).
- `exists_continuous_weakGCellMap_of_hasSection`: sharp repaired continuous-lift condition
  replacing `\label{liftF}` part (2) (whose literal statement swaps `G_n` for `H_n` and admits
  counterexamples even when both spaces satisfy `HasNeighborhoodSep`, proved in
  `Papers.«arxiv-2501.14126».Examples`).

## Main declarations

* `Papers.«arxiv-2501.14126».IsWeakGCellMap`, `isWeakGCellMap_def`, `isWeakGCellMap_iff`.
* `Papers.«arxiv-2501.14126».inducedWeakGCellMap`, `convergesToThread_inducedWeakGCellMap`,
  `isWeakGCellMap_of_convergesToThread`, `isWeakGCellMap_inducedWeakGCellMap`,
  `inducedWeakGCellMap_quotMap_eq`.
* `Papers.«arxiv-2501.14126».WeakGCellMap.quotMap`, `WeakGCellMap.quotMap_proj`,
  `WeakGCellMap.continuous_quotMap`.
* `Papers.«arxiv-2501.14126».exists_weakGCellMap_quotMap_eq`,
  `continuous_weakGCellMap_of_isOpenMap_quotProj`,
  `continuous_weakGCellMap_of_saturated_nhds_basis`,
  `exists_continuous_weakGCellMap_of_hasSection`.

## Source correspondence

* `main.tex` (`arXiv:2501.14126`):
  - Section 2 Definition (lines 347–355): `IsWeakGCellMap`.
  - Section 2 Proposition (`\label{inducedgcellmap}`, lines 362–392) and lines 411–421:
    `inducedWeakGCellMap`, `isWeakGCellMap_of_convergesToThread`,
    `isWeakGCellMap_inducedWeakGCellMap`, `inducedWeakGCellMap_quotMap_eq`.
  - Section 2 Theorem (`\label{theoweakgcell}`, lines 398–408):
    `WeakGCellMap.quotMap`, `WeakGCellMap.continuous_quotMap`.
  - Section 2 Theorem (`\label{liftF}`, lines 453–506):
    `exists_weakGCellMap_quotMap_eq`, `continuous_weakGCellMap_of_isOpenMap_quotProj`,
    `continuous_weakGCellMap_of_saturated_nhds_basis`,
    `exists_continuous_weakGCellMap_of_hasSection`.
-/

@[expose] public section

namespace Papers.arxiv_2501_14126

open Topology

universe u v w

section WeakGCellMapDef

/-- A weak g-cell map between inverse sequences of cellular graphs `G` and `H`: a function
`f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq` carrying `G.limitRel`-related
threads to `H.limitRel`-related threads. -/
def IsWeakGCellMap (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq) : Prop :=
  ∀ ⦃x y : InverseLimit G.toInverseSeq⦄, G.limitRel x y → H.limitRel (f x) (f y)

/-- Definitional unfolding of `IsWeakGCellMap`. -/
lemma isWeakGCellMap_def (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq) :
    IsWeakGCellMap G H f =
      (∀ ⦃x y : InverseLimit G.toInverseSeq⦄, G.limitRel x y → H.limitRel (f x) (f y)) :=
  rfl

/-- Characterization of `IsWeakGCellMap`. -/
@[simp, grind =]
lemma isWeakGCellMap_iff (G : CellularInverseSeq.{u}) (H : CellularInverseSeq.{v})
    (f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq) :
    IsWeakGCellMap G H f ↔
      ∀ ⦃x y : InverseLimit G.toInverseSeq⦄, G.limitRel x y → H.limitRel (f x) (f y) :=
  Iff.rfl

/-- The identity map on `InverseLimit G.toInverseSeq` is a weak g-cell map. -/
lemma isWeakGCellMap_id (G : CellularInverseSeq.{u}) :
    IsWeakGCellMap G G id :=
  fun _ _ h ↦ h

/-- Composition of weak g-cell maps is a weak g-cell map. -/
lemma IsWeakGCellMap.comp {G₁ : CellularInverseSeq.{u}} {G₂ : CellularInverseSeq.{v}}
    {G₃ : CellularInverseSeq.{w}} {f₁ : InverseLimit G₁.toInverseSeq → InverseLimit G₂.toInverseSeq}
    {f₂ : InverseLimit G₂.toInverseSeq → InverseLimit G₃.toInverseSeq}
    (hf₂ : IsWeakGCellMap G₂ G₃ f₂) (hf₁ : IsWeakGCellMap G₁ G₂ f₁) :
    IsWeakGCellMap G₁ G₃ (f₂ ∘ f₁) :=
  fun _ _ hxy ↦ hf₂ (hf₁ hxy)

end WeakGCellMapDef

section InducedFromCellMap

open Filter

/-- Weak g-cell map $\overline{f} : G_\infty \to H_\infty$ induced by a Debski–Tymchatyn cell map
`f` into a complete cell structure `H`: for each thread `x ∈ G_∞`, $\overline{f}(x)$ is chosen as
a limit thread in `H_∞` of the Cauchy cell sequence `n ↦ f ⟨n, x n⟩`. -/
noncomputable def inducedWeakGCellMap {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
    (hcomp : H.IsCompleteCellSeq)
    {f : (Σ n, G.graph n) → (Σ k, H.graph k)} (hf : IsDTCellMap G H f)
    (x : InverseLimit G.toInverseSeq) : InverseLimit H.toInverseSeq :=
  (hcomp _ (hf.2 (fun n ↦ ⟨n, x n⟩) (G.isCauchyCellSeq_thread x))).choose

/-- Definitional unfolding of `inducedWeakGCellMap`. -/
lemma inducedWeakGCellMap_def {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
    (hcomp : H.IsCompleteCellSeq)
    {f : (Σ n, G.graph n) → (Σ k, H.graph k)} (hf : IsDTCellMap G H f)
    (x : InverseLimit G.toInverseSeq) :
    inducedWeakGCellMap hcomp hf x =
      (hcomp _ (hf.2 (fun n ↦ ⟨n, x n⟩) (G.isCauchyCellSeq_thread x))).choose :=
  rfl

/-- For every thread `x ∈ G_∞`, the cell sequence `n ↦ f ⟨n, x n⟩` converges to
`inducedWeakGCellMap hcomp hf x`. -/
lemma convergesToThread_inducedWeakGCellMap {G : CellularInverseSeq.{u}}
    {H : CellularInverseSeq.{v}} (hcomp : H.IsCompleteCellSeq)
    {f : (Σ n, G.graph n) → (Σ k, H.graph k)} (hf : IsDTCellMap G H f)
    (x : InverseLimit G.toInverseSeq) :
    H.ConvergesToThread (f ∘ fun n ↦ ⟨n, x n⟩) (inducedWeakGCellMap hcomp hf x) :=
  (hcomp _ (hf.2 (fun n ↦ ⟨n, x n⟩) (G.isCauchyCellSeq_thread x))).choose_spec

/-- Any two threads in a cell structure `H` that share a converging cell sequence `u` are
`H.limitRel`-equivalent. -/
theorem limitRel_of_convergesToThread {H : CellularInverseSeq.{v}} [IsCellStructure H]
    {u : ℕ → Σ n, H.graph n} {w z : InverseLimit H.toInverseSeq}
    (hw : H.ConvergesToThread u w) (hz : H.ConvergesToThread u z) :
    H.limitRel w z := by
  intro i
  obtain ⟨m, him, hm⟩ := IsCellStructure.ballThree_refine w i
  rcases hw.2 with ⟨Nw, hNw⟩
  rcases hz.2 with ⟨Nz, hNz⟩
  let M : ℕ := max m (max Nw Nz) + 1
  have hMw : Nw < M := by omega
  have hMz : Nz < M := by omega
  have hmM : m ≤ M := by omega
  have hdeg : ∀ᶠ j in atTop, M ≤ (u j).1 := hw.1.eventually (eventually_ge_atTop M)
  have hgt_w : ∀ᶠ j in atTop, Nw < j := eventually_gt_atTop Nw
  have hgt_z : ∀ᶠ j in atTop, Nz < j := eventually_gt_atTop Nz
  obtain ⟨j, hjdeg, hjw, hjz⟩ := (hdeg.and (hgt_w.and hgt_z)).exists
  have hwM : H.CloseCells (w M) (u j).2 := hNw M j hMw hjw
  have hzM : H.CloseCells (z M) (u j).2 := hNz M j hMz hjz
  have hwM' : (H.graph M).rel (w M) (H.bondingMap M (u j).1 hjdeg (u j).2) :=
    (H.closeCells_iff_of_le hjdeg (w M) (u j).2).mp hwM
  have hzM' : (H.graph M).rel (z M) (H.bondingMap M (u j).1 hjdeg (u j).2) :=
    (H.closeCells_iff_of_le hjdeg (z M) (u j).2).mp hzM
  have hwz_M : z M ∈ (H.graph M).ballTwo (w M) :=
    (CellularGraph.mem_ballTwo_iff).mpr ⟨_, hwM', (H.graph M).symm hzM'⟩
  have hz_m : H.bondingMap m M hmM (z M) ∈ (H.graph m).ballThree (w m) := by
    have hz_ballTwo_m : H.bondingMap m M hmM (z M) ∈ (H.graph m).ballTwo (w m) := by
      rcases (CellularGraph.mem_ballTwo_iff).mp hwz_M with ⟨b, hwb, hbz⟩
      refine (CellularGraph.mem_ballTwo_iff).mpr ⟨H.bondingMap m M hmM b, ?_, ?_⟩
      · have h1 := H.map_rel_bondingMap hmM hwb
        rwa [H.bondingMap_def, InverseLimit.bondingMap_proj w hmM] at h1
      · exact H.map_rel_bondingMap hmM hbz
    exact (H.graph m).ballTwo_subset_ballThree (w m) hz_ballTwo_m
  have hzi : z i ∈ (H.graph i).ball (w i) := by
    have him' := hm ⟨_, hz_m, rfl⟩
    rw [H.bondingMap_comp him hmM (z M), H.bondingMap_def,
      InverseLimit.bondingMap_proj z (le_trans him hmM)] at him'
    exact him'
  exact (CellularGraph.mem_ball_iff).mp hzi

/-- Any map `fbar : G_∞ → H_∞` sending each thread `x` to a limit of the image cell sequence
`n ↦ f ⟨n, x n⟩` under a Debski–Tymchatyn cell map `f` is a weak g-cell map. -/
theorem isWeakGCellMap_of_convergesToThread {G : CellularInverseSeq.{u}}
    {H : CellularInverseSeq.{v}} [IsCellStructure H]
    {f : (Σ n, G.graph n) → (Σ k, H.graph k)} (hf : IsDTCellMap G H f)
    {fbar : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hconv : ∀ x : InverseLimit G.toInverseSeq,
      H.ConvergesToThread (f ∘ fun n ↦ ⟨n, x n⟩) (fbar x)) :
    IsWeakGCellMap G H fbar := by
  intro u v huv i
  let w := fbar u
  let z := fbar v
  have hcw : H.ConvergesToThread (f ∘ fun n ↦ ⟨n, u n⟩) w := hconv u
  have hcz : H.ConvergesToThread (f ∘ fun n ↦ ⟨n, v n⟩) z := hconv v
  obtain ⟨m, him, hm⟩ := IsCellStructure.ballThree_refine w i
  rcases hcw.2 with ⟨Nw, hNw⟩
  rcases hcz.2 with ⟨Nz, hNz⟩
  let M : ℕ := max m (max Nw Nz) + 1
  have hMw : Nw < M := by omega
  have hMz : Nz < M := by omega
  have hmM : m ≤ M := by omega
  have hdeg_u : ∀ᶠ j in atTop, M ≤ (f ⟨j, u j⟩).1 :=
    hcw.1.eventually (eventually_ge_atTop M)
  have hdeg_v : ∀ᶠ j in atTop, M ≤ (f ⟨j, v j⟩).1 :=
    hcz.1.eventually (eventually_ge_atTop M)
  have hgt_w : ∀ᶠ j in atTop, Nw < j := eventually_gt_atTop Nw
  have hgt_z : ∀ᶠ j in atTop, Nz < j := eventually_gt_atTop Nz
  obtain ⟨j, hjdeg_u, hjdeg_v, hjw, hjz⟩ :=
    (hdeg_u.and (hdeg_v.and (hgt_w.and hgt_z))).exists
  have hclose_wu : H.CloseCells (w M) (f ⟨j, u j⟩).2 := hNw M j hMw hjw
  have hclose_zv : H.CloseCells (z M) (f ⟨j, v j⟩).2 := hNz M j hMz hjz
  have hclose_uv : H.CloseCells (f ⟨j, u j⟩).2 (f ⟨j, v j⟩).2 := by
    apply hf.1
    exact (G.closeCells_same_iff (u j) (v j)).mpr (huv j)
  have hwu_M : (H.graph M).rel (w M) (H.bondingMap M (f ⟨j, u j⟩).1 hjdeg_u (f ⟨j, u j⟩).2) :=
    (H.closeCells_iff_of_le hjdeg_u (w M) _).mp hclose_wu
  have hzv_M : (H.graph M).rel (z M) (H.bondingMap M (f ⟨j, v j⟩).1 hjdeg_v (f ⟨j, v j⟩).2) :=
    (H.closeCells_iff_of_le hjdeg_v (z M) _).mp hclose_zv
  have huv_M : (H.graph M).rel (H.bondingMap M (f ⟨j, u j⟩).1 hjdeg_u (f ⟨j, u j⟩).2)
      (H.bondingMap M (f ⟨j, v j⟩).1 hjdeg_v (f ⟨j, v j⟩).2) := by
    let k := min (f ⟨j, u j⟩).1 (f ⟨j, v j⟩).1
    have hMk : M ≤ k := le_min hjdeg_u hjdeg_v
    have h1 := H.map_rel_bondingMap hMk hclose_uv
    rw [H.bondingMap_comp hMk (min_le_left _ _), H.bondingMap_comp hMk (min_le_right _ _)] at h1
    exact h1
  have hwz_three : z M ∈ (H.graph M).ballThree (w M) :=
    (CellularGraph.mem_ballThree_iff).mpr
      ⟨H.bondingMap M (f ⟨j, v j⟩).1 hjdeg_v (f ⟨j, v j⟩).2,
        (CellularGraph.mem_ball_iff).mpr ((H.graph M).symm hzv_M),
        (CellularGraph.mem_ballTwo_iff).mpr
          ⟨H.bondingMap M (f ⟨j, u j⟩).1 hjdeg_u (f ⟨j, u j⟩).2, hwu_M, huv_M⟩⟩
  have hwz_m : H.bondingMap m M hmM (z M) ∈ (H.graph m).ballThree (w m) := by
    rcases (CellularGraph.mem_ballThree_iff).mp hwz_three with ⟨b, hbz, hwb⟩
    rcases (CellularGraph.mem_ballTwo_iff).mp hwb with ⟨a, hwa, hab⟩
    refine (CellularGraph.mem_ballThree_iff).mpr ⟨H.bondingMap m M hmM b, ?_, ?_⟩
    · exact (CellularGraph.mem_ball_iff).mpr (H.map_rel_bondingMap hmM hbz)
    · refine (CellularGraph.mem_ballTwo_iff).mpr ⟨H.bondingMap m M hmM a, ?_, ?_⟩
      · have h := H.map_rel_bondingMap hmM hwa
        rwa [H.bondingMap_def, InverseLimit.bondingMap_proj w hmM] at h
      · exact H.map_rel_bondingMap hmM hab
  have hzi : z i ∈ (H.graph i).ball (w i) := by
    have him' := hm ⟨_, hwz_m, rfl⟩
    rw [H.bondingMap_comp him hmM (z M), H.bondingMap_def,
      InverseLimit.bondingMap_proj z (le_trans him hmM)] at him'
    exact him'
  exact (CellularGraph.mem_ball_iff).mp hzi

/-- A Debski–Tymchatyn cell map `f` into a complete cell structure `H` induces a weak g-cell map
`inducedWeakGCellMap hcomp hf`. -/
theorem isWeakGCellMap_inducedWeakGCellMap {G : CellularInverseSeq.{u}}
    {H : CellularInverseSeq.{v}} [IsCellStructure H]
    (hcomp : H.IsCompleteCellSeq) {f : (Σ n, G.graph n) → (Σ k, H.graph k)}
    (hf : IsDTCellMap G H f) :
    IsWeakGCellMap G H (inducedWeakGCellMap hcomp hf) :=
  isWeakGCellMap_of_convergesToThread hf (convergesToThread_inducedWeakGCellMap hcomp hf)

end InducedFromCellMap

section InducedQuotientMap

namespace WeakGCellMap

variable {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
variable [IsGCellStructure G] [IsGCellStructure H]

/-- The map $\widehat{f} : G^\ast \to H^\ast$ induced on quotient spaces by a weak g-cell map
`f : G_∞ → H_∞`, defined by $\widehat{f}([\bar x]) = [f(\bar x)]$. -/
def quotMap {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) : GCellQuotient G → GCellQuotient H :=
  Quotient.lift (fun x ↦ H.gcellQuotProj (f x))
    fun _ _ hxy ↦ (H.gcellQuotProj_eq_iff).mpr (hf hxy)

/-- Definitional unfolding of `WeakGCellMap.quotMap`. -/
lemma quotMap_def {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) :
    quotMap hf = Quotient.lift (fun x ↦ H.gcellQuotProj (f x))
      fun _ _ hxy ↦ (H.gcellQuotProj_eq_iff).mpr (hf hxy) := rfl

/-- Evaluation of `WeakGCellMap.quotMap` on quotient classes `G.gcellQuotProj x`. -/
@[simp, grind =]
lemma quotMap_proj {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) (x : InverseLimit G.toInverseSeq) :
    quotMap hf (G.gcellQuotProj x) = H.gcellQuotProj (f x) := rfl

/-- Commutativity `quotMap hf ∘ G.gcellQuotProj = H.gcellQuotProj ∘ f`. -/
lemma quotMap_comp_proj {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) :
    quotMap hf ∘ G.gcellQuotProj = H.gcellQuotProj ∘ f := rfl

/-- If a weak g-cell map `f : G_∞ → H_∞` is continuous, then the induced quotient map
`WeakGCellMap.quotMap hf : G^* → H^*` is continuous. -/
theorem continuous_quotMap {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f)
    (hcont :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      Continuous f) :
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
    Continuous (quotMap hf) := by
  intro _ _
  exact Continuous.quotient_lift
    (Continuous.comp (CellularInverseSeq.continuous_gcellQuotProj H) hcont)
    fun _ _ hxy ↦ (H.gcellQuotProj_eq_iff).mpr (hf hxy)

end WeakGCellMap

section InducedCompatibility

/-- For a Debski–Tymchatyn cell map `f` into a complete cell structure `H`, the quotient map
induced by `inducedWeakGCellMap` agrees with any thread `y ∈ H_∞` to which `n ↦ f ⟨n, x n⟩`
converges. -/
theorem inducedWeakGCellMap_quotMap_eq {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
    [IsCellStructure G] [IsCellStructure H]
    (hcomp : H.IsCompleteCellSeq) {f : (Σ n, G.graph n) → (Σ k, H.graph k)}
    (hf : IsDTCellMap G H f) (x : InverseLimit G.toInverseSeq)
    {y : InverseLimit H.toInverseSeq}
    (hy : H.ConvergesToThread (f ∘ fun n ↦ ⟨n, x n⟩) y) :
    let _ : IsGCellStructure G := IsCellStructure.toIsGCellStructure
    let _ : IsGCellStructure H := IsCellStructure.toIsGCellStructure
    WeakGCellMap.quotMap (isWeakGCellMap_inducedWeakGCellMap hcomp hf) (G.gcellQuotProj x) =
      H.gcellQuotProj y := by
  intro _ _
  rw [WeakGCellMap.quotMap_proj, H.gcellQuotProj_eq_iff]
  exact limitRel_of_convergesToThread (convergesToThread_inducedWeakGCellMap hcomp hf x) hy

end InducedCompatibility

section LiftingTheorem

variable {G : CellularInverseSeq.{u}} {H : CellularInverseSeq.{v}}
variable [IsGCellStructure G] [IsGCellStructure H]

/-- Base lifting existence: for every function `F : G^* → H^*` between the quotient spaces of
g-cell structures, there exists a weak g-cell map `f : G_∞ → H_∞` inducing `F`, i.e.,
`WeakGCellMap.quotMap hf = F`. -/
theorem exists_weakGCellMap_quotMap_eq (F : GCellQuotient G → GCellQuotient H) :
    ∃ (f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq)
      (hf : IsWeakGCellMap G H f), WeakGCellMap.quotMap hf = F := by
  classical
  let pick : GCellQuotient H → InverseLimit H.toInverseSeq :=
    fun q ↦ (Quotient.exists_rep q).choose
  let f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq :=
    fun x ↦ pick (F (G.gcellQuotProj x))
  have hf_proj : ∀ x : InverseLimit G.toInverseSeq,
      H.gcellQuotProj (f x) = F (G.gcellQuotProj x) :=
    fun x ↦ (Quotient.exists_rep (F (G.gcellQuotProj x))).choose_spec
  have hf : IsWeakGCellMap G H f := by
    intro x y hxy
    have hqx : G.gcellQuotProj x = G.gcellQuotProj y := (G.gcellQuotProj_eq_iff).mpr hxy
    rw [← H.gcellQuotProj_eq_iff, hf_proj x, hf_proj y, hqx]
  refine ⟨f, hf, ?_⟩
  ext q
  induction q using Quotient.ind with
  | _ x => exact hf_proj x

/-- Any weak g-cell map `f` lifting a continuous map `F : G^* → H^*` (`quotMap hf = F`) is
continuous when `H.gcellQuotProj` is an open map and every open subset `V ⊆ H_∞` is
`H.limitSetoid`-saturated (`(π')⁻¹(π'(V)) ⊆ V`). -/
theorem continuous_weakGCellMap_of_isOpenMap_quotProj
    {F : GCellQuotient G → GCellQuotient H}
    (hF :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      Continuous F)
    (hopen :
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      IsOpenMap H.gcellQuotProj)
    (hsat :
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      ∀ V : Set (InverseLimit H.toInverseSeq), IsOpen V →
        H.gcellQuotProj ⁻¹' (H.gcellQuotProj '' V) ⊆ V)
    {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) (hquot : WeakGCellMap.quotMap hf = F) :
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
    Continuous f := by
  intro _ _
  rw [continuous_def]
  intro V hV
  have hpre : f ⁻¹' V = G.gcellQuotProj ⁻¹' (F ⁻¹' (H.gcellQuotProj '' V)) := by
    ext x
    constructor
    · intro hx
      have h1 : H.gcellQuotProj (f x) ∈ H.gcellQuotProj '' V := ⟨f x, hx, rfl⟩
      simpa [← hquot] using h1
    · intro hx
      have h1 : H.gcellQuotProj (f x) ∈ H.gcellQuotProj '' V := by
        simpa [← hquot] using hx
      exact hsat V hV h1
  rw [hpre]
  exact ((hopen V hV).preimage hF).preimage (CellularInverseSeq.continuous_gcellQuotProj G)

/-- Local saturated-open-neighborhood criterion: if `F` is continuous and every open neighborhood
`V ⊆ H_∞` of `y` contains the preimage of an open neighborhood `W ⊆ H^*` of `[y]`, then any weak
g-cell lift `f` of `F` is continuous. -/
theorem continuous_weakGCellMap_of_saturated_nhds_basis
    {F : GCellQuotient G → GCellQuotient H}
    (hF :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      Continuous F)
    (hbasis :
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      ∀ (y : InverseLimit H.toInverseSeq) (V : Set (InverseLimit H.toInverseSeq)),
        IsOpen V → y ∈ V →
          ∃ W : Set (GCellQuotient H), IsOpen W ∧ H.gcellQuotProj y ∈ W ∧
            H.gcellQuotProj ⁻¹' W ⊆ V)
    {f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq}
    (hf : IsWeakGCellMap G H f) (hquot : WeakGCellMap.quotMap hf = F) :
    let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
    let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
    Continuous f := by
  intro _ _
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hbasis (f x) V hV hx with ⟨W, hW_open, hyW, hWV⟩
  have hFx : F (G.gcellQuotProj x) ∈ W := by simpa [← hquot] using hyW
  have hU_open : IsOpen (G.gcellQuotProj ⁻¹' (F ⁻¹' W)) :=
    (hW_open.preimage hF).preimage (CellularInverseSeq.continuous_gcellQuotProj G)
  refine Filter.mem_of_superset (hU_open.mem_nhds hFx) ?_
  intro z hz
  have hfz : H.gcellQuotProj (f z) ∈ W := by simpa [← hquot] using hz
  exact hWV hfz

/-- Continuous-lift existence via continuous section: if `F : G^* → H^*` is continuous and
`H.gcellQuotProj : H_∞ → H^*` admits a continuous section `s : H^* → H_∞`, then
`f = s ∘ F ∘ G.gcellQuotProj` is a continuous weak g-cell map with `WeakGCellMap.quotMap hf = F`. -/
theorem exists_continuous_weakGCellMap_of_hasSection
    {F : GCellQuotient G → GCellQuotient H}
    (hF :
      let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      Continuous F)
    (s : GCellQuotient H → InverseLimit H.toInverseSeq)
    (hs_cont :
      let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
      Continuous s)
    (hs_sec : Function.RightInverse s H.gcellQuotProj) :
    ∃ (f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq)
      (hf : IsWeakGCellMap G H f),
      WeakGCellMap.quotMap hf = F ∧
      (let _ : ∀ n, TopologicalSpace (G.toInverseSeq.obj n) := fun n ↦ (G.graph n).topology
       let _ : ∀ n, TopologicalSpace (H.toInverseSeq.obj n) := fun n ↦ (H.graph n).topology
       Continuous f) := by
  let f : InverseLimit G.toInverseSeq → InverseLimit H.toInverseSeq :=
    fun x ↦ s (F (G.gcellQuotProj x))
  have hf : IsWeakGCellMap G H f := by
    intro x y hxy
    have hqx : G.gcellQuotProj x = G.gcellQuotProj y := (G.gcellQuotProj_eq_iff).mpr hxy
    rw [← H.gcellQuotProj_eq_iff]
    change H.gcellQuotProj (s (F (G.gcellQuotProj x))) = H.gcellQuotProj (s (F (G.gcellQuotProj y)))
    rw [hs_sec _, hs_sec _, hqx]
  refine ⟨f, hf, ?_, ?_⟩
  · ext q
    induction q using Quotient.ind with
    | _ x => exact hs_sec (F (G.gcellQuotProj x))
  · intro _ _
    exact hs_cont.comp (hF.comp (CellularInverseSeq.continuous_gcellQuotProj G))

end LiftingTheorem

end InducedQuotientMap

end Papers.arxiv_2501_14126
