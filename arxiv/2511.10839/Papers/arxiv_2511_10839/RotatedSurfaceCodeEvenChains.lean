module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even-L Rotated Surface Code Ising-Chain Reduction and Gibbs Sampling (Section 3, Theorem 1)

This module completes the even `L = 2 * m` (`m ≥ 1`) reduction to `2 * m` disjoint 1D Ising chains
and exact local hybrid Gibbs sampling (`main.tex:66-68, 196-210`):
1. Middle-row `CX` reduction `rscEvenMidCircuit m` (depth `≤ m + 1`, `rscDist ≤ 1`) producing
   `2 * m` pairwise vertex-disjoint `(m + 1)`-qubit Ising chains `isingChainOneEnd (m + 1)`
   (`rscEvenMidCX_conj_decoupled_zHam`).
2. Parallel `seqXor` across all `2 * m` chains (`rscEvenChainsCircuit m`, depth `≤ m`,
   `rscDist ≤ 2`), giving the pure-`CX` reduction `rscEvenPureCXCircuit m` (`depth ≤ 5 * m + 4`,
   `rscDist ≤ 2`) and exact per-stabilizer `X`/`Z` actions (`rscEvenPureCX_xAction_left`,
   `rscEvenPureCX_zAction_bot`, `rscEvenPureCX_conj_xHam`, `rscEvenPureCX_conj_zHam`).
3. Full reduction `rscEvenFullCircuit m` (`depth ≤ 5 * m + 5`, `rscDist ≤ 2`) conjugating
   `rscHamiltonian (2 * m)` to `uniformMagneticField (Finset.univ.erase (rscEvenCenter m))`
   (`rscEvenFullCircuit_conj_hamiltonian`) and exact local hybrid Gibbs sampling
   (`rscEven_gibbs_sampling`) for all `m ≥ 1`, `β : ℝ`.

## Main definitions

* `Papers.arxiv_2511_10839.rscEvenMidCircuit`, `rscEvenChainEmbed`, `rscEvenChainsCircuit`,
  `rscEvenPureCXCircuit`, `rscEvenFullCircuit`: even-`L` Ising-chain and magnetic-field circuits.

## Main results

* `Papers.arxiv_2511_10839.rscEvenMidCX_conj_decoupled_zHam`: reduction to `2 * m` disjoint
  `(m + 1)`-qubit Ising chains.
* `Papers.arxiv_2511_10839.rscEvenFullCircuit_conj_hamiltonian`: full reduction to
  `uniformMagneticField (Finset.univ.erase (rscEvenCenter m))`.
* `Papers.arxiv_2511_10839.rscEven_gibbs_sampling`: exact local hybrid Gibbs sampling for all
  even `L = 2 * m` (`m ≥ 1`) and `β : ℝ`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section EvenIsingReduction

/-- Middle-row `CXLayer` (`y = m`) reducing the `2 * m` horizontal row-`m` `Z`-pairs to
single-qubit row-`m` endpoints (`main.tex:196-206`). -/
def rscEvenMidCX (m : ℕ) : CXLayer (RscQubit (2 * m)) :=
  (List.ofFn fun j : Fin m ↦
    ((⟨j.1 + 1, by omega⟩, ⟨m, by omega⟩), (⟨j.1, by omega⟩, ⟨m, by omega⟩))) ++
  (List.ofFn fun j : Fin m ↦
    ((⟨2 * m - 1 - j.1, by omega⟩, ⟨m, by omega⟩), (⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩)))

/-- Strict disjoint-qubit Manhattan-distance-1 compilation of `rscEvenMidCX m`
(`depth ≤ m + 1`). -/
noncomputable def rscEvenMidCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  if hm : 1 ≤ m then
    zipLayers
      (List.ofFn fun j : Fin (m - 1) ↦
        [cxGate (⟨j.1 + 1, by omega⟩, ⟨m, by omega⟩) (⟨j.1, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)])
      (List.ofFn fun j : Fin (m - 1) ↦
        [cxGate (⟨2 * m - 1 - j.1, by omega⟩, ⟨m, by omega⟩)
          (⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]) ++
    [[cxGate (⟨m, by omega⟩, ⟨m, by omega⟩) (⟨m - 1, by omega⟩, ⟨m, by omega⟩)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)],
     [cxGate (⟨m, by omega⟩, ⟨m, by omega⟩) (⟨m + 1, by omega⟩, ⟨m, by omega⟩)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]]
  else []

theorem rscEvenMidCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscEvenMidCircuit m) ∧
    (rscEvenMidCircuit m).depth ≤ m + 1 ∧
    IsLocalLayeredCircuit rscDist 1 (rscEvenMidCircuit m) ∧
    (rscEvenMidCircuit m).matrix = cxLayerMatrix (rscEvenMidCX m) := by
  unfold rscEvenMidCircuit
  split_ifs with hm
  · let leftHead : LayeredCircuit (RscQubit (2 * m)) :=
      List.ofFn fun j : Fin (m - 1) ↦
        [cxGate (⟨j.1 + 1, by omega⟩, ⟨m, by omega⟩) (⟨j.1, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]
    let rightHead : LayeredCircuit (RscQubit (2 * m)) :=
      List.ofFn fun j : Fin (m - 1) ↦
        [cxGate (⟨2 * m - 1 - j.1, by omega⟩, ⟨m, by omega⟩)
          (⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by
            have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]
    let tailL : LocalGate (RscQubit (2 * m)) :=
      cxGate (⟨m, by omega⟩, ⟨m, by omega⟩) (⟨m - 1, by omega⟩, ⟨m, by omega⟩)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
    let tailR : LocalGate (RscQubit (2 * m)) :=
      cxGate (⟨m, by omega⟩, ⟨m, by omega⟩) (⟨m + 1, by omega⟩, ⟨m, by omega⟩)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)
    have hLsupp : ∀ L ∈ leftHead, ∀ g ∈ L, ∀ q ∈ g.support, q.1.1 < m := by
      intro L hL g hg q hq
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
      rw [List.mem_singleton] at hg; subst hg
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (dsimp; omega)
    have hRsupp : ∀ L ∈ rightHead, ∀ g ∈ L, ∀ q ∈ g.support, m < q.1.1 := by
      intro L hL g hg q hq
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
      rw [List.mem_singleton] at hg; subst hg
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (dsimp; omega)
    have hdisj : ∀ L₁ ∈ leftHead, ∀ L₂ ∈ rightHead, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂,
        Disjoint g₁.support g₂.support := by
      intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
      rw [Finset.disjoint_left]; intro q h1 h2
      have := hLsupp L₁ hL₁ g₁ hg₁ q h1; have := hRsupp L₂ hL₂ g₂ hg₂ q h2; omega
    have hvL : IsValidLayeredCircuit leftHead := by
      rw [isValidLayeredCircuit_iff]; intro L hL
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL; simp [isDisjointLayer_iff]
    have hvR : IsValidLayeredCircuit rightHead := by
      rw [isValidLayeredCircuit_iff]; intro L hL
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL; simp [isDisjointLayer_iff]
    have hvT : IsValidLayeredCircuit [[tailL], [tailR]] := by
      rw [isValidLayeredCircuit_iff]; intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;> simp [isDisjointLayer_iff]
    have hlL : IsLocalLayeredCircuit rscDist 1 leftHead := by
      rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
      rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
      rw [rscDist_eq]; dsimp; omega
    have hlR : IsLocalLayeredCircuit rscDist 1 rightHead := by
      rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
      rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
      rw [rscDist_eq]; dsimp; omega
    have hlT : IsLocalLayeredCircuit rscDist 1 [[tailL], [tailR]] := by
      rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;>
      · rw [List.mem_singleton] at hg; subst hg
        simp only [tailL, tailR, cxGate_eq] at hEq; cases hEq
        rw [rscDist_eq]; dsimp; omega
    have hdepth_eq : ∀ C : LayeredCircuit (RscQubit (2 * m)), C.depth = C.length := fun C ↦ by
      induction C with
      | nil => simp
      | cons _ _ ih => simp [ih]
    refine ⟨IsValidLayeredCircuit.append (isValidLayeredCircuit_zipLayers hvL hvR hdisj) hvT, ?_,
      IsLocalLayeredCircuit.append (isLocalLayeredCircuit_zipLayers hlL hlR) hlT, ?_⟩
    · rw [LayeredCircuit.depth_append, depth_zipLayers, hdepth_eq, hdepth_eq, hdepth_eq]
      simp only [List.length_ofFn, List.length_cons, List.length_nil]; omega
    · let gateL (j : ℕ) (hj : j < m) : GateLayer (RscQubit (2 * m)) :=
        [cxGate (⟨j + 1, by omega⟩, ⟨m, by omega⟩) (⟨j, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]
      let pairL (j : ℕ) (hj : j < m) : RscQubit (2 * m) × RscQubit (2 * m) :=
        ((⟨j + 1, by omega⟩, ⟨m, by omega⟩), (⟨j, by omega⟩, ⟨m, by omega⟩))
      let gateR (j : ℕ) (hj : j < m) : GateLayer (RscQubit (2 * m)) :=
        [cxGate (⟨2 * m - 1 - j, by omega⟩, ⟨m, by omega⟩) (⟨2 * m - j, by omega⟩, ⟨m, by omega⟩)
          (fun h ↦ by have := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) h; dsimp at this; omega)]
      let pairR (j : ℕ) (hj : j < m) : RscQubit (2 * m) × RscQubit (2 * m) :=
        ((⟨2 * m - 1 - j, by omega⟩, ⟨m, by omega⟩), (⟨2 * m - j, by omega⟩, ⟨m, by omega⟩))
      have hLmat : leftHead.matrix =
          cxLayerMatrix (List.ofFn fun j : Fin (m - 1) ↦ pairL j.1 (by omega)) := by
        have hgen : ∀ n : ℕ, (hn : n ≤ m - 1) →
            LayeredCircuit.matrix (List.ofFn fun j : Fin n ↦ gateL j.1 (by omega)) =
            cxLayerMatrix (List.ofFn fun j : Fin n ↦ pairL j.1 (by omega)) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, LayeredCircuit.matrix_append,
              List.ofFn_succ', List.concat_eq_append, cxLayerMatrix_append]
            have h1 : (List.ofFn fun j : Fin n ↦ gateL (Fin.castSucc j).1 (by omega)) =
                List.ofFn fun j : Fin n ↦ gateL j.1 (by omega) := rfl
            have h2 : (List.ofFn fun j : Fin n ↦ pairL (Fin.castSucc j).1 (by omega)) =
                List.ofFn fun j : Fin n ↦ pairL j.1 (by omega) := rfl
            rw [h1, h2, ihn (by omega)]
            congr 1; simp [gateL, pairL, cxLayerMatrix_cons]
        exact hgen (m - 1) le_rfl
      have hRmat : rightHead.matrix =
          cxLayerMatrix (List.ofFn fun j : Fin (m - 1) ↦ pairR j.1 (by omega)) := by
        have hgen : ∀ n : ℕ, (hn : n ≤ m - 1) →
            LayeredCircuit.matrix (List.ofFn fun j : Fin n ↦ gateR j.1 (by omega)) =
            cxLayerMatrix (List.ofFn fun j : Fin n ↦ pairR j.1 (by omega)) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, LayeredCircuit.matrix_append,
              List.ofFn_succ', List.concat_eq_append, cxLayerMatrix_append]
            have h1 : (List.ofFn fun j : Fin n ↦ gateR (Fin.castSucc j).1 (by omega)) =
                List.ofFn fun j : Fin n ↦ gateR j.1 (by omega) := rfl
            have h2 : (List.ofFn fun j : Fin n ↦ pairR (Fin.castSucc j).1 (by omega)) =
                List.ofFn fun j : Fin n ↦ pairR j.1 (by omega) := rfl
            rw [h1, h2, ihn (by omega)]
            congr 1
            have hne : (⟨2 * m - 1 - n, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m - n, by omega⟩ :=
              fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
            simp [gateR, pairR, cxLayerMatrix_cons, hne]
        exact hgen (m - 1) le_rfl
      have hcommTR : Commute tailL.matrix rightHead.matrix := by
        have hdisjTR : ∀ L₁ ∈ [[tailL]], ∀ L₂ ∈ rightHead, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂,
            Disjoint g₁.support g₂.support := by
          intro L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
          rw [List.mem_singleton] at hL₁; subst hL₁; rw [List.mem_singleton] at hg₁; subst hg₁
          rw [Finset.disjoint_left]; intro q h1 h2
          have hgt := hRsupp L₂ hL₂ g₂ hg₂ q h2
          simp only [tailL, cxGate_eq, LocalGate.support_two, Finset.mem_insert,
            Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl <;> (dsimp at hgt; omega)
        have h := commute_layeredCircuit_of_disjoint hdisjTR
        simpa using h
      have hsplitL : (List.ofFn fun j : Fin m ↦ pairL j.1 j.2) =
          (List.ofFn fun j : Fin (m - 1) ↦ pairL j.1 (by omega)) ++
          [pairL (m - 1) (by omega)] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          by_cases hi : i < m - 1
          · simp [hi]
          · have hieq : i = m - 1 := by simp at h1; omega
            have hge : (List.ofFn fun j : Fin (m - 1) ↦ pairL j.1 (by omega)).length ≤ i := by
              simp; omega
            rw [List.getElem_ofFn, List.getElem_append_right hge]
            simp only [List.length_ofFn, show i - (m - 1) = 0 by omega, List.getElem_singleton]
            ext <;> dsimp [pairL] <;> omega
      have hsplitR : (List.ofFn fun j : Fin m ↦ pairR j.1 j.2) =
          (List.ofFn fun j : Fin (m - 1) ↦ pairR j.1 (by omega)) ++
          [pairR (m - 1) (by omega)] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          by_cases hi : i < m - 1
          · simp [hi]
          · have hieq : i = m - 1 := by simp at h1; omega
            have hge : (List.ofFn fun j : Fin (m - 1) ↦ pairR j.1 (by omega)).length ≤ i := by
              simp; omega
            rw [List.getElem_ofFn, List.getElem_append_right hge]
            simp only [List.length_ofFn, show i - (m - 1) = 0 by omega, List.getElem_singleton]
            ext <;> dsimp [pairR] <;> omega
      rw [LayeredCircuit.matrix_append, matrix_zipLayers_of_disjoint hdisj, rscEvenMidCX]
      change LayeredCircuit.matrix [[tailL], [tailR]] * (rightHead.matrix * leftHead.matrix) =
        cxLayerMatrix ((List.ofFn fun j : Fin m ↦ pairL j.1 j.2) ++
          (List.ofFn fun j : Fin m ↦ pairR j.1 j.2))
      rw [hsplitL, hsplitR, cxLayerMatrix_append, cxLayerMatrix_append, cxLayerMatrix_append,
        ← hLmat, ← hRmat]
      have htL : cxLayerMatrix [pairL (m - 1) (by omega)] = tailL.matrix := by
        have hp : pairL (m - 1) (by omega) =
            ((⟨m, by omega⟩, ⟨m, by omega⟩), (⟨m - 1, by omega⟩, ⟨m, by omega⟩)) := by
          ext <;> dsimp [pairL]; omega
        have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨m - 1, by omega⟩ :=
          fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
        rw [hp]; simp [tailL, cxLayerMatrix_cons, hne]
      have htR : cxLayerMatrix [pairR (m - 1) (by omega)] = tailR.matrix := by
        have hp : pairR (m - 1) (by omega) =
            ((⟨m, by omega⟩, ⟨m, by omega⟩), (⟨m + 1, by omega⟩, ⟨m, by omega⟩)) := by
          ext <;> dsimp [pairR] <;> omega
        have hne : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨m + 1, by omega⟩ :=
          fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
        rw [hp]; simp [tailR, cxLayerMatrix_cons, hne]
      have hTmat : LayeredCircuit.matrix [[tailL], [tailR]] = tailR.matrix * tailL.matrix := by
        simp
      rw [htL, htR, hTmat]
      calc tailR.matrix * tailL.matrix * (rightHead.matrix * leftHead.matrix)
          = tailR.matrix * (tailL.matrix * rightHead.matrix) * leftHead.matrix := by
            simp [Matrix.mul_assoc]
        _ = tailR.matrix * (rightHead.matrix * tailL.matrix) * leftHead.matrix := by
            rw [hcommTR.eq]
        _ = tailR.matrix * rightHead.matrix * (tailL.matrix * leftHead.matrix) := by
            simp [Matrix.mul_assoc]
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨(by rw [isValidLayeredCircuit_iff]; intro _ h; cases h), (by simp),
      (by rw [isLocalLayeredCircuit_iff]; intro _ h; cases h), (by simp [rscEvenMidCX])⟩

/-- Row-`m` horizontal index associated to chain `(isTop, r)` (`0 ≤ r < m`). -/
def rscEvenChainRowIdx (m : ℕ) (isTop : Bool) (r : Fin m) : ℕ :=
  if isTop then (if m % 2 = 0 then 2 * r.1 + 1 else 2 * r.1)
  else (if m % 2 = 0 then 2 * r.1 else 2 * r.1 + 1)

theorem rscEvenChainRowIdx_lt (m : ℕ) (isTop : Bool) (r : Fin m) :
    rscEvenChainRowIdx m isTop r < 2 * m := by
  dsimp [rscEvenChainRowIdx]; split_ifs <;> omega

/-- Embedding of the `(m + 1)`-qubit Ising chain `(isTop, r)` (`isTop = false`: bottom,
`isTop = true`: top, `r : Fin m`) into `RscQubit (2 * m)` (`main.tex:202-206`). Index `0` lies on
row `m`, indices `1..m` run vertically along column `2 * r + 1` to the magnetic-field end at
`y = 0` (bottom) or `y = 2 * m` (top). -/
def rscEvenChainEmbed (m : ℕ) (isTop : Bool) (r : Fin m) : Fin (m + 1) ↪ RscQubit (2 * m) where
  toFun t :=
    if t.1 = 0 then
      let j := rscEvenChainRowIdx m isTop r
      (if j < m then ⟨j, by have := rscEvenChainRowIdx_lt m isTop r; omega⟩
       else ⟨j + 1, by have := rscEvenChainRowIdx_lt m isTop r; omega⟩, ⟨m, by omega⟩)
    else
      (⟨2 * r.1 + 1, by omega⟩, if isTop then ⟨m + t.1, by omega⟩ else ⟨m - t.1, by omega⟩)
  inj' t₁ t₂ h := by
    dsimp at h
    have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) h
    split_ifs at h hy <;> (dsimp at hy; ext; omega)

/-- Adjacent qubits along every chain `rscEvenChainEmbed m isTop r` have `rscDist ≤ 2`. -/
theorem rscEvenChainEmbed_adj_dist (m : ℕ) (isTop : Bool) (r : Fin m) (j : Fin m) :
    rscDist (rscEvenChainEmbed m isTop r ⟨j.1 + 1, by omega⟩)
      (rscEvenChainEmbed m isTop r ⟨j.1, by omega⟩) ≤ 2 := by
  rw [rscDist_eq]
  simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, rscEvenChainRowIdx,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceIte]
    cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> dsimp <;> omega
  · simp only [hj, ↓reduceIte]
    cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp <;> omega

/-- All `2 * m` chains are pairwise vertex-disjoint and disjoint from `rscEvenXSites m ∪ {(m, m)}`.
-/
theorem rscEvenChainEmbed_disjoint (m : ℕ) :
    (∀ (b₁ b₂ : Bool) (r₁ r₂ : Fin m), (b₁, r₁) ≠ (b₂, r₂) →
      ∀ t₁ t₂ : Fin (m + 1), rscEvenChainEmbed m b₁ r₁ t₁ ≠ rscEvenChainEmbed m b₂ r₂ t₂) ∧
    (∀ (b : Bool) (r : Fin m) (t : Fin (m + 1)),
      rscEvenChainEmbed m b r t ∉ rscEvenXSites m ∧
      rscEvenChainEmbed m b r t ≠ rscEvenCenter m) := by
  constructor
  · intro b₁ b₂ r₁ r₂ hne t₁ t₂ heq
    have hx := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) heq
    have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) heq
    simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk] at hx hy
    by_cases ht1 : t₁.1 = 0 <;> by_cases ht2 : t₂.1 = 0
    · simp only [ht1, ht2, ↓reduceIte] at hx
      have hskip : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < 2 * m) (h2 : j₂ < 2 * m),
          ((if j₁ < m then (⟨j₁, by omega⟩ : Fin (2 * m + 1)) else ⟨j₁ + 1, by omega⟩).1 =
           (if j₂ < m then (⟨j₂, by omega⟩ : Fin (2 * m + 1)) else ⟨j₂ + 1, by omega⟩).1) →
          j₁ = j₂ := fun j₁ j₂ _ _ h ↦ by split_ifs at h <;> (dsimp at h; omega)
      have hjeq := hskip _ _ (rscEvenChainRowIdx_lt m b₁ r₁) (rscEvenChainRowIdx_lt m b₂ r₂) hx
      simp only [rscEvenChainRowIdx] at hjeq
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hjeq <;>
        split_ifs at hjeq
      all_goals try omega
      all_goals exact hne (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    · simp only [ht1, ht2, ↓reduceIte] at hy
      cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · simp only [ht1, ht2, ↓reduceIte] at hy
      cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · simp only [ht1, ht2, ↓reduceIte] at hx hy
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy
      · exact hne (Prod.ext rfl (Fin.ext (by dsimp; omega)))
      · omega
      · omega
      · exact hne (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  · intro b r t
    simp only [mem_rscEvenXSites, rscEvenCenter_eq, rscEvenChainEmbed, Function.Embedding.coeFn_mk]
    constructor
    · by_cases ht : t.1 = 0
      · simp only [ht, ↓reduceIte]; omega
      · simp only [ht, ↓reduceIte]; omega
    · intro heq
      have hx := congr_arg (fun q : RscQubit (2 * m) ↦ q.1.1) heq
      have hy := congr_arg (fun q : RscQubit (2 * m) ↦ q.2.1) heq
      by_cases ht : t.1 = 0
      · simp only [ht, ↓reduceIte] at hx; split_ifs at hx <;> (dsimp at hx; omega)
      · simp only [ht, ↓reduceIte] at hy
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega

/-- Every qubit outside `rscEvenXSites m ∪ {rscEvenCenter m}` belongs to a unique chain
`rscEvenChainEmbed m b r t`. -/
theorem exists_rscEvenChainEmbed (m : ℕ) {q : RscQubit (2 * m)}
    (hqX : q ∉ rscEvenXSites m) (hqC : q ≠ rscEvenCenter m) :
    ∃ (b : Bool) (r : Fin m) (t : Fin (m + 1)), rscEvenChainEmbed m b r t = q := by
  rw [mem_rscEvenXSites, not_and_or, not_not] at hqX
  rw [rscEvenCenter_eq] at hqC
  by_cases hym : q.2.1 = m
  · have hxm : q.1.1 ≠ m := fun hx ↦ hqC (Prod.ext (Fin.ext hx) (Fin.ext hym))
    let j : ℕ := if q.1.1 < m then q.1.1 else q.1.1 - 1
    have hjlt : j < 2 * m := by dsimp [j]; split_ifs <;> omega
    let r : Fin m := ⟨j / 2, by omega⟩
    let isTop : Bool := decide ((m + j) % 2 = 1)
    refine ⟨isTop, r, ⟨0, by omega⟩, ?_⟩
    ext
    · simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, ↓reduceIte]
      have hrow : rscEvenChainRowIdx m isTop r = j := by
        simp only [rscEvenChainRowIdx, isTop, r, decide_eq_true_eq]; split_ifs <;> omega
      simp only [hrow, apply_ite Fin.val]; dsimp [j]; split_ifs <;> omega
    · simp [rscEvenChainEmbed, hym]
  · have hxodd : q.1.1 % 2 = 1 := by rcases hqX with h | h <;> omega
    let r : Fin m := ⟨q.1.1 / 2, by omega⟩
    by_cases hlt : q.2.1 < m
    · refine ⟨false, r, ⟨m - q.2.1, by omega⟩, ?_⟩
      have hne0 : m - q.2.1 ≠ 0 := by omega
      ext <;> simp [rscEvenChainEmbed, r, hne0] <;> omega
    · refine ⟨true, r, ⟨q.2.1 - m, by omega⟩, ?_⟩
      have hne0 : q.2.1 - m ≠ 0 := by omega
      ext <;> simp [rscEvenChainEmbed, r, hne0] <;> omega

/-- Exact action of `rscEvenMidCX m` on the decoupled `Z`-stabilizers: maps `rscZHam (2 * m)`
(after `rscEvenDecoupleCX m`) to the sum of `2 * m` disjoint `(m + 1)`-qubit Ising chains
`isingChainOneEnd (m + 1)` (`main.tex:202-206`). -/
theorem rscEvenMidCX_conj_decoupled_zHam (m : ℕ) (hm : 1 ≤ m) :
    cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) * rscZHam (2 * m) *
      (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ =
      ∑ b : Bool, ∑ r : Fin m,
        (-(∑ j : Fin m,
            pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) *
            pauliZAt (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) -
          pauliZAt (rscEvenChainEmbed m b r ⟨m, by omega⟩)) := by
  have hcomm := rsc_stabilizers_commute (2 * m)
  have hmid_fix_offrow : ∀ b : RscQubit (2 * m) → Bool,
      (∀ q : RscQubit (2 * m), q.2.1 = m → b q = false) →
      cxLayerZAction (rscEvenMidCX m) b = b := fun b hb ↦
    cxLayerZAction_of_tgt_false fun p hp ↦ by
      rw [rscEvenMidCX, List.mem_append] at hp
      rcases hp with h | h <;>
      · rw [List.mem_ofFn] at h; obtain ⟨j, rfl⟩ := h; exact hb _ rfl
  have hmid_pair : ∀ (k : Fin (2 * m)) (qext : RscQubit (2 * m)) (hqext : qext.2.1 ≠ m),
      cxLayerZAction (rscEvenMidCX m)
        (fun q ↦ decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
          q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext)) =
      (fun q ↦ decide (q = (if k.1 < m then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩,
          ⟨m, by omega⟩) ∨ q = qext)) := by
    intro k qext hqext
    rw [rscEvenMidCX, cxLayerZAction_append]
    let fL : Fin (m + 1) ↪ RscQubit (2 * m) :=
      ⟨fun i ↦ (⟨i.1, by omega⟩, ⟨m, by omega⟩), fun i j h ↦
        Fin.ext (congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h)⟩
    let fR : Fin (m + 1) ↪ RscQubit (2 * m) :=
      ⟨fun i ↦ (⟨2 * m - i.1, by omega⟩, ⟨m, by omega⟩), fun i j h ↦
        Fin.ext (by have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega)⟩
    have hfL : ∀ i : Fin (m + 1), fL i = (⟨i.1, by omega⟩, ⟨m, by omega⟩) := fun _ ↦ rfl
    have hfR_apply : ∀ i : Fin (m + 1), fR i = (⟨2 * m - i.1, by omega⟩, ⟨m, by omega⟩) :=
      fun _ ↦ rfl
    by_cases hlt : k.1 < m
    · have hL := cxLayerZAction_seqXor_pair fL ⟨k.1, hlt⟩
        (fun q ↦ decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
          q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext))
        (fun i ↦ by
          have hne : fL i ≠ qext := fun h ↦ hqext (by rw [← h]; rfl)
          simp only [hne, or_false]
          simp only [hfL, Prod.mk.injEq, Fin.ext_iff, and_true])
      have hlistL : (List.ofFn fun j : Fin m ↦
            ((⟨j.1 + 1, by omega⟩, ⟨m, by omega⟩), (⟨j.1, by omega⟩, ⟨m, by omega⟩))) =
          List.ofFn fun j : Fin m ↦ (fL ⟨j.1 + 1, by omega⟩, fL ⟨j.1, by omega⟩) := rfl
      rw [hlistL, hL]
      have hR : cxLayerZAction (List.ofFn fun j : Fin m ↦
            ((⟨2 * m - 1 - j.1, by omega⟩, ⟨m, by omega⟩),
             (⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩)))
          (fun q ↦ if q = fL ⟨k.1 + 1, by omega⟩ then false else
            decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
              q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext)) =
          (fun q ↦ if q = fL ⟨k.1 + 1, by omega⟩ then false else
            decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
              q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext)) := by
        refine cxLayerZAction_of_tgt_false fun p hp ↦ ?_
        rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
        have hne1 : ((⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne2 : ((⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne3 : ((⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠ qext :=
          fun h ↦ hqext (by rw [← h])
        simp [hne1, hne2, hne3]
      rw [hR]; funext q
      simp only [hlt, ↓reduceIte, hfL]
      by_cases hq2 : q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩)
      · rw [hq2, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hne1 : ((⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne3 : ((⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠ qext :=
          fun h ↦ hqext (by rw [← h])
        simp [hne1, hne3]
      · simp [hq2]
    · have hL : cxLayerZAction (List.ofFn fun j : Fin m ↦
            ((⟨j.1 + 1, by omega⟩, ⟨m, by omega⟩), (⟨j.1, by omega⟩, ⟨m, by omega⟩)))
          (fun q ↦ decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
            q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext)) =
          (fun q ↦ decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
            q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext)) := by
        refine cxLayerZAction_of_tgt_false fun p hp ↦ ?_
        rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
        have hne1 : ((⟨j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne2 : ((⟨j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne3 : ((⟨j.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠ qext :=
          fun h ↦ hqext (by rw [← h])
        simp [hne1, hne2, hne3]
      rw [hL]
      let kR : Fin m := ⟨2 * m - 1 - k.1, by omega⟩
      have hR := cxLayerZAction_seqXor_pair fR kR
        (fun q ↦ decide (q = (⟨k.1, by omega⟩, ⟨m, by omega⟩) ∨
          q = (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨ q = qext))
        (fun i ↦ by
          have hne : fR i ≠ qext := fun h ↦ hqext (by rw [← h]; rfl)
          simp only [hne, or_false]
          simp only [hfR_apply, kR, Prod.mk.injEq, Fin.ext_iff, and_true]
          have hi := i.2; have hk2 := k.2
          exact decide_eq_decide.mpr (by omega))
      have hlistR : (List.ofFn fun j : Fin m ↦
            ((⟨2 * m - 1 - j.1, by omega⟩, ⟨m, by omega⟩),
             (⟨2 * m - j.1, by omega⟩, ⟨m, by omega⟩))) =
          List.ofFn fun j : Fin m ↦ (fR ⟨j.1 + 1, by omega⟩, fR ⟨j.1, by omega⟩) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, hfR_apply]
          ext <;> dsimp; omega
      rw [hlistR, hR]; funext q
      have hfR : fR ⟨kR.1 + 1, by omega⟩ = (⟨k.1, by omega⟩, ⟨m, by omega⟩) := by
        rw [hfR_apply]; ext <;> dsimp [kR]; omega
      rw [hfR]; simp only [hlt, ↓reduceIte]
      by_cases hq1 : q = (⟨k.1, by omega⟩, ⟨m, by omega⟩)
      · rw [hq1, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hne2 : ((⟨k.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠
            (⟨k.1 + 1, by omega⟩, ⟨m, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        have hne3 : ((⟨k.1, by omega⟩, ⟨m, by omega⟩) : RscQubit (2 * m)) ≠ qext :=
          fun h ↦ hqext (by rw [← h])
        simp [hne2, hne3]
      · simp [hq1]
  have hZpair : ∀ q₁ q₂ : RscQubit (2 * m), q₁ ≠ q₂ →
      pauliZPow (fun q ↦ decide (q = q₁ ∨ q = q₂)) = pauliZAt q₁ * pauliZAt q₂ := by
    intro q₁ q₂ hne
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul]
    congr 1; funext q
    by_cases h1 : q = q₁
    · rw [h1]; simp [hne]
    · by_cases h2 : q = q₂
      · rw [h2]; simp [hne.symm]
      · simp [h1, h2]; rfl
  rw [rscZHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  have hBot : ∑ x ∈ rscBotZIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) * pauliZPow (hEdgeMask x 0) *
        (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ =
      ∑ r : Fin m, pauliZAt (rscEvenChainEmbed m false r ⟨m, by omega⟩) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.1 / 2, by have := x.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 := mem_rscBotZIdx.mp hx₁; have h2 := mem_rscBotZIdx.mp hx₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun r _ ↦ ⟨⟨2 * r.1, by omega⟩, mem_rscBotZIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun x hx ↦ ?_)
    have hxev := mem_rscBotZIdx.mp hx
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      rscEvenDecoupleCX_zAction_of_commute m _
        (fun p₁ hp₁ ↦ hcomm.2.1 p₁ hp₁ x hx)
        (fun y hy ↦ hcomm.2.2.2.2.2.1 y hy x hx)
        (fun y hy ↦ hcomm.2.2.2.2.2.2.2.1 y hy x hx)]
    have hdec : (fun q : RscQubit (2 * m) ↦
          if q ∈ rscEvenXSites m then false else hEdgeMask x 0 q) =
        Pi.single (rscEvenChainEmbed m false ⟨x.1 / 2, by have := x.2; omega⟩ ⟨m, by omega⟩)
          true := by
      funext q
      have hsite : rscEvenChainEmbed m false ⟨x.1 / 2, by have := x.2; omega⟩ ⟨m, by omega⟩ =
          (⟨x.1 + 1, by omega⟩, 0) := by
        have hm0 : m ≠ 0 := by omega
        ext <;> simp [rscEvenChainEmbed, hm0]; omega
      rw [hsite]
      by_cases hq : q = (⟨x.1 + 1, by omega⟩, 0)
      · rw [hq, Pi.single_eq_same]
        have hnotX : ((⟨x.1 + 1, by omega⟩, 0) : RscQubit (2 * m)) ∉ rscEvenXSites m := by
          rw [mem_rscEvenXSites]; dsimp; omega
        simp [hnotX, hEdgeMask_apply]
      · rw [bool_single_eq_false hq]
        by_cases hqX : q ∈ rscEvenXSites m
        · simp [hqX]
        · simp only [hqX, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]
          rintro ⟨hxa, hy0⟩; apply hq; ext
          · rcases hxa with hxa | hxa
            · exfalso; apply hqX; rw [mem_rscEvenXSites]
              exact ⟨by omega, by have := congr_arg Fin.val hy0; dsimp at this; omega⟩
            · exact hxa
          · exact congr_arg Fin.val hy0
    rw [hdec, hmid_fix_offrow _ (fun q hqm ↦ bool_single_eq_false fun h ↦ by
      have hm0 : m ≠ 0 := by omega
      have := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h
      simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hm0, Bool.false_eq_true,
        ↓reduceIte] at this
      omega), pauliZAt_eq_pauliZPow]
  have hTop : ∑ x ∈ rscTopZIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) *
        pauliZPow (hEdgeMask x (Fin.last (2 * m))) *
        (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ =
      ∑ r : Fin m, pauliZAt (rscEvenChainEmbed m true r ⟨m, by omega⟩) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.1 / 2, by have := x.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 := mem_rscTopZIdx.mp hx₁; have h2 := mem_rscTopZIdx.mp hx₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun r _ ↦ ⟨⟨2 * r.1 + 1, by omega⟩, mem_rscTopZIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun x hx ↦ ?_)
    have hxodd : x.1 % 2 = 1 := by have := mem_rscTopZIdx.mp hx; omega
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      rscEvenDecoupleCX_zAction_of_commute m _
        (fun p₁ hp₁ ↦ hcomm.2.2.1 p₁ hp₁ x hx)
        (fun y hy ↦ hcomm.2.2.2.2.2.2.1 y hy x hx)
        (fun y hy ↦ hcomm.2.2.2.2.2.2.2.2 y hy x hx)]
    have hdec : (fun q : RscQubit (2 * m) ↦
          if q ∈ rscEvenXSites m then false else hEdgeMask x (Fin.last (2 * m)) q) =
        Pi.single (rscEvenChainEmbed m true ⟨x.1 / 2, by have := x.2; omega⟩ ⟨m, by omega⟩)
          true := by
      funext q
      have hsite : rscEvenChainEmbed m true ⟨x.1 / 2, by have := x.2; omega⟩ ⟨m, by omega⟩ =
          (⟨x.1, by omega⟩, Fin.last (2 * m)) := by
        have hm0 : m ≠ 0 := by omega
        ext <;> simp [rscEvenChainEmbed, hm0] <;> omega
      rw [hsite]
      by_cases hq : q = (⟨x.1, by omega⟩, Fin.last (2 * m))
      · rw [hq, Pi.single_eq_same]
        have hnotX : ((⟨x.1, by omega⟩, Fin.last (2 * m)) : RscQubit (2 * m)) ∉
            rscEvenXSites m := by
          rw [mem_rscEvenXSites]; dsimp; omega
        simp [hnotX, hEdgeMask_apply]
      · rw [bool_single_eq_false hq]
        by_cases hqX : q ∈ rscEvenXSites m
        · simp [hqX]
        · simp only [hqX, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]
          rintro ⟨hxa, hyL⟩; apply hq; ext
          · rcases hxa with hxa | hxa
            · exact hxa
            · exfalso; apply hqX; rw [mem_rscEvenXSites]
              exact ⟨by omega, by have := congr_arg Fin.val hyL; dsimp at this; omega⟩
          · exact congr_arg Fin.val hyL
    rw [hdec, hmid_fix_offrow _ (fun q hqm ↦ bool_single_eq_false fun h ↦ by
      have hm0 : m ≠ 0 := by omega
      have := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h
      simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hm0, ↓reduceIte] at this
      omega), pauliZAt_eq_pauliZPow]
  have hBulk : ∑ p ∈ rscBulkZIdx (2 * m),
      cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) * pauliZPow (sqMask p.1 p.2) *
        (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ =
      ∑ b : Bool, ∑ r : Fin m, ∑ j : Fin m,
        pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) *
        pauliZAt (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_bij
      (fun p _ ↦
        ((decide (m ≤ p.2.1), ⟨p.1.1 / 2, by have := p.1.2; omega⟩),
         if p.2.1 < m then ⟨m - 1 - p.2.1, by omega⟩ else ⟨p.2.1 - m, by omega⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := mem_rscBulkZIdx.mp hp₁; have h2 := mem_rscBulkZIdx.mp hp₂
        have hb := congr_arg (fun z ↦ z.1.1) h
        have hr := congr_arg (fun z ↦ z.1.2.1) h
        have hj := congr_arg (fun z ↦ z.2.1) h
        dsimp at hb hr hj
        have hy : p₁.2.1 = p₂.2.1 := by
          by_cases hlt1 : p₁.2.1 < m <;> by_cases hlt2 : p₂.2.1 < m
          · simp only [hlt1, hlt2, ↓reduceIte] at hj; omega
          · have : decide (m ≤ p₁.2.1) = false := by simp; omega
            have : decide (m ≤ p₂.2.1) = true := by simp; omega
            simp_all
          · have : decide (m ≤ p₁.2.1) = true := by simp; omega
            have : decide (m ≤ p₂.2.1) = false := by simp; omega
            simp_all
          · simp only [hlt1, hlt2, ↓reduceIte] at hj; omega
        ext <;> omega)
      (fun ⟨⟨b, r⟩, j⟩ _ ↦ by
        let yv : ℕ := if b then m + j.1 else m - 1 - j.1
        let xv : ℕ := if yv % 2 = 0 then 2 * r.1 + 1 else 2 * r.1
        refine ⟨(⟨xv, by dsimp [xv]; split_ifs <;> omega⟩,
          ⟨yv, by dsimp [yv]; split_ifs <;> omega⟩),
          mem_rscBulkZIdx.mpr (by dsimp [xv, yv]; split_ifs <;> omega), ?_⟩
        apply Prod.ext
        · apply Prod.ext
          · cases b <;> simp [yv]; omega
          · ext; dsimp [xv]; split_ifs <;> omega
        · ext; cases b <;> (dsimp [yv]; split_ifs <;> dsimp <;> omega))
      (fun p hp ↦ ?_)
    have hpar := mem_rscBulkZIdx.mp hp
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      rscEvenDecoupleCX_zAction_of_commute m _
        (fun p₁ hp₁ ↦ hcomm.1 p₁ hp₁ p hp)
        (fun y hy ↦ hcomm.2.2.2.1 y hy p hp)
        (fun y hy ↦ hcomm.2.2.2.2.1 y hy p hp)]
    let b : Bool := decide (m ≤ p.2.1)
    let r : Fin m := ⟨p.1.1 / 2, by have := p.1.2; omega⟩
    let j : Fin m := if p.2.1 < m then ⟨m - 1 - p.2.1, by omega⟩ else ⟨p.2.1 - m, by omega⟩
    change pauliZPow (cxLayerZAction (rscEvenMidCX m)
        (fun q ↦ if q ∈ rscEvenXSites m then false else sqMask p.1 p.2 q)) =
      pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) *
      pauliZAt (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)
    have hne_end : rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ≠
        rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega
    rw [← hZpair _ _ hne_end]; congr 1
    by_cases hj0 : j.1 = 0
    · have hrow : p.2.1 = m - 1 ∨ p.2.1 = m := by
        dsimp [j] at hj0; split_ifs at hj0 <;> (dsimp at hj0; omega)
      have hqext_eq : rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩ =
          (⟨2 * r.1 + 1, by omega⟩,
            if p.2.1 = m - 1 then ⟨m - 1, by omega⟩ else ⟨m + 1, by omega⟩) := by
        ext <;> simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, b, j, decide_eq_true_eq]
        simp only [apply_ite Fin.val]; split_ifs <;> omega
      have hq0_eq : rscEvenChainEmbed m b r ⟨j.1, by omega⟩ =
          (if p.1.1 < m then ⟨p.1.1, by omega⟩ else ⟨p.1.1 + 1, by omega⟩, ⟨m, by omega⟩) := by
        have hidx : rscEvenChainRowIdx m b r = p.1.1 := by
          simp only [rscEvenChainRowIdx, b, r, decide_eq_true_eq]; split_ifs <;> omega
        ext
        · simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hj0, ↓reduceIte, hidx]
        · simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hj0, ↓reduceIte]
      have hdec : (fun q : RscQubit (2 * m) ↦
            if q ∈ rscEvenXSites m then false else sqMask p.1 p.2 q) =
          (fun q ↦ decide (q = (⟨p.1.1, by omega⟩, ⟨m, by omega⟩) ∨
            q = (⟨p.1.1 + 1, by omega⟩, ⟨m, by omega⟩) ∨
            q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) := by
        funext q; rw [hqext_eq]
        by_cases hqX : q ∈ rscEvenXSites m
        · simp only [hqX, ↓reduceIte]; symm; rw [decide_eq_false_iff_not]
          have ⟨hqx, hqy⟩ := mem_rscEvenXSites.mp hqX
          rintro (h | h | h)
          · exact hqy (congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h)
          · exact hqy (congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h)
          · have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        · simp only [hqX, ↓reduceIte, sqMask_apply]
          rw [mem_rscEvenXSites, not_and_or, not_not] at hqX
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨hx, hy⟩
            by_cases hym : q.2.1 = m
            · rcases hx with hx | hx
              · exact Or.inl (Prod.ext (Fin.ext hx) (Fin.ext hym))
              · exact Or.inr (Or.inl (Prod.ext (Fin.ext hx) (Fin.ext hym)))
            · have hxodd : q.1.1 % 2 = 1 := by rcases hqX with h | h <;> omega
              refine Or.inr (Or.inr (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
              · dsimp [r]; omega
              · split_ifs <;> dsimp <;> omega
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, by dsimp; omega⟩
            · exact ⟨Or.inr rfl, by dsimp; omega⟩
            · exact ⟨by dsimp [r]; omega, by split_ifs <;> dsimp <;> omega⟩
      rw [hdec, hmid_pair p.1 _ (by rw [hqext_eq]; dsimp; split_ifs <;> dsimp <;> omega), hq0_eq]
    · have hnom : p.2.1 ≠ m ∧ p.2.1 + 1 ≠ m := by
        dsimp [j] at hj0; split_ifs at hj0 <;> (dsimp at hj0; omega)
      have hdec : (fun q : RscQubit (2 * m) ↦
            if q ∈ rscEvenXSites m then false else sqMask p.1 p.2 q) =
          (fun q ↦ decide (q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ∨
            q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) := by
        funext q
        have h1eq : rscEvenChainEmbed m b r ⟨j.1, by omega⟩ =
            (⟨2 * r.1 + 1, by omega⟩,
              if p.2.1 < m then ⟨p.2.1 + 1, by omega⟩ else ⟨p.2.1, by omega⟩) := by
          ext <;> simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hj0, ↓reduceIte, b, j,
            decide_eq_true_eq]
          split_ifs <;> dsimp <;> omega
        have h2eq : rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩ =
            (⟨2 * r.1 + 1, by omega⟩,
              if p.2.1 < m then ⟨p.2.1, by omega⟩ else ⟨p.2.1 + 1, by omega⟩) := by
          ext <;> simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, b, j, decide_eq_true_eq]
          split_ifs <;> dsimp <;> omega
        rw [h1eq, h2eq]
        by_cases hqX : q ∈ rscEvenXSites m
        · simp only [hqX, ↓reduceIte]; symm; rw [decide_eq_false_iff_not]
          have ⟨hqx, _⟩ := mem_rscEvenXSites.mp hqX
          rintro (h | h) <;>
          · have := congr_arg (fun z : RscQubit (2 * m) ↦ z.1.1) h; dsimp at this; omega
        · simp only [hqX, ↓reduceIte, sqMask_apply]
          rw [mem_rscEvenXSites, not_and_or, not_not] at hqX
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨hx, hy⟩
            have hqm : q.2.1 ≠ m := by omega
            have hxodd : q.1.1 % 2 = 1 := by rcases hqX with h | h <;> omega
            have hxq : q.1.1 = 2 * r.1 + 1 := by dsimp [r]; omega
            by_cases hlt : p.2.1 < m
            · simp only [hlt, ↓reduceIte]
              rcases hy with hy | hy
              · exact Or.inr (Prod.ext (Fin.ext hxq) (Fin.ext hy))
              · exact Or.inl (Prod.ext (Fin.ext hxq) (Fin.ext hy))
            · simp only [hlt, ↓reduceIte]
              rcases hy with hy | hy
              · exact Or.inl (Prod.ext (Fin.ext hxq) (Fin.ext hy))
              · exact Or.inr (Prod.ext (Fin.ext hxq) (Fin.ext hy))
          · rintro (rfl | rfl) <;>
              exact ⟨by dsimp [r]; omega, by split_ifs <;> dsimp <;> omega⟩
      rw [hdec, hmid_fix_offrow]
      intro q hqm
      rw [decide_eq_false_iff_not]
      rintro (rfl | rfl) <;>
      · simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk, hj0,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, b, j, decide_eq_true_eq] at hqm
        split_ifs at hqm <;> (dsimp at hqm; omega)
  rw [hBulk, hBot, hTop]
  simp only [Fintype.sum_bool, neg_add, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  abel

/-- Parallel `seqXor` circuit across all `2 * m` disjoint Ising chains (`depth ≤ m`,
`rscDist ≤ 2`), transforming the `2 * m` chains into uniform magnetic fields. -/
noncomputable def rscEvenChainsCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  zipAllLayers
    ((List.ofFn fun r : Fin m ↦
        List.ofFn fun j : Fin m ↦
          [cxGate (rscEvenChainEmbed m false r ⟨j.1 + 1, by omega⟩)
            (rscEvenChainEmbed m false r ⟨j.1, by omega⟩)
            (fun h ↦ by
              have := congr_arg Fin.val ((rscEvenChainEmbed m false r).injective h)
              dsimp at this; omega)]) ++
     (List.ofFn fun r : Fin m ↦
        List.ofFn fun j : Fin m ↦
          [cxGate (rscEvenChainEmbed m true r ⟨j.1 + 1, by omega⟩)
            (rscEvenChainEmbed m true r ⟨j.1, by omega⟩)
            (fun h ↦ by
              have := congr_arg Fin.val ((rscEvenChainEmbed m true r).injective h)
              dsimp at this; omega)]))

/-- Corresponding `CXLayer` for `rscEvenChainsCircuit m`. -/
def rscEvenChainsCX (m : ℕ) : CXLayer (RscQubit (2 * m)) :=
  (List.ofFn fun r : Fin m ↦
      List.ofFn fun j : Fin m ↦
        (rscEvenChainEmbed m false r ⟨j.1 + 1, by omega⟩,
         rscEvenChainEmbed m false r ⟨j.1, by omega⟩)).flatten ++
  (List.ofFn fun r : Fin m ↦
      List.ofFn fun j : Fin m ↦
        (rscEvenChainEmbed m true r ⟨j.1 + 1, by omega⟩,
         rscEvenChainEmbed m true r ⟨j.1, by omega⟩)).flatten

theorem rscEvenChainsCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscEvenChainsCircuit m) ∧
    (rscEvenChainsCircuit m).depth ≤ m ∧
    IsLocalLayeredCircuit rscDist 2 (rscEvenChainsCircuit m) ∧
    (rscEvenChainsCircuit m).matrix = cxLayerMatrix (rscEvenChainsCX m) := by
  let chainCirc : Bool → Fin m → LayeredCircuit (RscQubit (2 * m)) := fun b r ↦
    List.ofFn fun j : Fin m ↦
      [cxGate (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)
        (rscEvenChainEmbed m b r ⟨j.1, by omega⟩)
        (fun h ↦ by
          have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega)]
  let chainCX : Bool → Fin m → CXLayer (RscQubit (2 * m)) := fun b r ↦
    List.ofFn fun j : Fin m ↦
      (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩,
       rscEvenChainEmbed m b r ⟨j.1, by omega⟩)
  have hsupp : ∀ b r L, L ∈ chainCirc b r → ∀ g ∈ L, ∀ q ∈ g.support,
      ∃ t : Fin (m + 1), rscEvenChainEmbed m b r t = q := by
    intro b r L hL g hg q hq
    rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
    rw [List.mem_singleton] at hg; subst hg
    simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨⟨j.1 + 1, by omega⟩, rfl⟩
    · exact ⟨⟨j.1, by omega⟩, rfl⟩
  have hchain_disj : ∀ b₁ b₂ r₁ r₂, (b₁, r₁) ≠ (b₂, r₂) →
      ∀ L₁ ∈ chainCirc b₁ r₁, ∀ L₂ ∈ chainCirc b₂ r₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂,
        Disjoint g₁.support g₂.support := by
    intro b₁ b₂ r₁ r₂ hne L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
    rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨t₁, ht₁⟩ := hsupp b₁ r₁ L₁ hL₁ g₁ hg₁ q h1
    obtain ⟨t₂, ht₂⟩ := hsupp b₂ r₂ L₂ hL₂ g₂ hg₂ q h2
    exact (rscEvenChainEmbed_disjoint m).1 b₁ b₂ r₁ r₂ hne t₁ t₂ (ht₁.trans ht₂.symm)
  have hdisj : (List.ofFn (chainCirc false) ++ List.ofFn (chainCirc true)).Pairwise
      fun C₁ C₂ ↦ ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂,
        Disjoint g₁.support g₂.support := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_ofFn]; intro r₁ r₂ hlt
      exact hchain_disj false false r₁ r₂ (by simp [hlt.ne])
    · rw [List.pairwise_ofFn]; intro r₁ r₂ hlt
      exact hchain_disj true true r₁ r₂ (by simp [hlt.ne])
    · intro C₁ hC₁ C₂ hC₂
      rw [List.mem_ofFn] at hC₁ hC₂
      obtain ⟨r₁, rfl⟩ := hC₁; obtain ⟨r₂, rfl⟩ := hC₂
      exact hchain_disj false true r₁ r₂ (by simp)
  have hvalid : ∀ C ∈ List.ofFn (chainCirc false) ++ List.ofFn (chainCirc true),
      IsValidLayeredCircuit C := by
    intro C hC; rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hC
    rcases hC with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    · rw [isValidLayeredCircuit_iff]; intro L hL
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL; simp [isDisjointLayer_iff]
  have hlocal : ∀ C ∈ List.ofFn (chainCirc false) ++ List.ofFn (chainCirc true),
      IsLocalLayeredCircuit rscDist 2 C := by
    intro C hC; rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hC
    rcases hC with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    · rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
      rw [List.mem_ofFn] at hL; obtain ⟨j, rfl⟩ := hL
      rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
      exact rscEvenChainEmbed_adj_dist m _ r j
  have hmat_one : ∀ b r, (chainCirc b r).matrix = cxLayerMatrix (chainCX b r) := by
    intro b r
    let stepG (j : ℕ) (hj : j < m) : GateLayer (RscQubit (2 * m)) :=
      [cxGate (rscEvenChainEmbed m b r ⟨j + 1, by omega⟩)
        (rscEvenChainEmbed m b r ⟨j, by omega⟩)
        (fun h ↦ by
          have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega)]
    let stepP (j : ℕ) (hj : j < m) : RscQubit (2 * m) × RscQubit (2 * m) :=
      (rscEvenChainEmbed m b r ⟨j + 1, by omega⟩, rscEvenChainEmbed m b r ⟨j, by omega⟩)
    have hgen : ∀ n : ℕ, (hn : n ≤ m) →
        LayeredCircuit.matrix (List.ofFn fun j : Fin n ↦ stepG j.1 (by omega)) =
        cxLayerMatrix (List.ofFn fun j : Fin n ↦ stepP j.1 (by omega)) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [List.ofFn_succ', List.concat_eq_append, LayeredCircuit.matrix_append,
          List.ofFn_succ', List.concat_eq_append, cxLayerMatrix_append]
        have h1 : (List.ofFn fun j : Fin n ↦ stepG (Fin.castSucc j).1 (by omega)) =
            List.ofFn fun j : Fin n ↦ stepG j.1 (by omega) := rfl
        have h2 : (List.ofFn fun j : Fin n ↦ stepP (Fin.castSucc j).1 (by omega)) =
            List.ofFn fun j : Fin n ↦ stepP j.1 (by omega) := rfl
        rw [h1, h2, ihn (by omega)]
        congr 1
        have hne : rscEvenChainEmbed m b r ⟨n + 1, by omega⟩ ≠
            rscEvenChainEmbed m b r ⟨n, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega
        simp [stepG, stepP, cxLayerMatrix_cons, hne]
    exact hgen m le_rfl
  refine ⟨isValidLayeredCircuit_zipAllLayers _ hvalid hdisj, ?_,
    isLocalLayeredCircuit_zipAllLayers _ hlocal, ?_⟩
  · have hdepth_eq : ∀ C : LayeredCircuit (RscQubit (2 * m)), C.depth = C.length := fun C ↦ by
      induction C with
      | nil => simp
      | cons _ _ ih => simp [ih]
    refine depth_zipAllLayers_le _ _ fun C hC ↦ ?_
    rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hC
    rcases hC with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> simp [hdepth_eq]
  · change (zipAllLayers (List.ofFn (chainCirc false) ++ List.ofFn (chainCirc true))).matrix = _
    rw [matrix_zipAllLayers_of_disjoint _ hdisj, List.reverse_append, List.map_append,
      List.prod_append, rscEvenChainsCX, cxLayerMatrix_append]
    have hprod : ∀ b : Bool,
        ((List.ofFn (chainCirc b)).reverse.map LayeredCircuit.matrix).prod =
          cxLayerMatrix (List.ofFn (chainCX b)).flatten := by
      intro b
      have hgen : ∀ n : ℕ, (hn : n ≤ m) →
          ((List.ofFn fun r : Fin n ↦ chainCirc b ⟨r.1, by omega⟩).reverse.map
              LayeredCircuit.matrix).prod =
            cxLayerMatrix (List.ofFn fun r : Fin n ↦ chainCX b ⟨r.1, by omega⟩).flatten := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hn
          rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
            cxLayerMatrix_append]
          have h1 : (List.ofFn fun r : Fin n ↦ chainCirc b ⟨(Fin.castSucc r).1, by omega⟩) =
              List.ofFn fun r : Fin n ↦ chainCirc b ⟨r.1, by omega⟩ := rfl
          have h2 : (List.ofFn fun r : Fin n ↦ chainCX b ⟨(Fin.castSucc r).1, by omega⟩) =
              List.ofFn fun r : Fin n ↦ chainCX b ⟨r.1, by omega⟩ := rfl
          rw [h1, h2, ihn (by omega), hmat_one]
      exact hgen m le_rfl
    rw [hprod true, hprod false]

/-- Pure-`CX` reduction circuit for even `L = 2 * m` (`depth ≤ 5 * m + 4`, `rscDist ≤ 2`) before
the final depth-1 Hadamard layer on `rscEvenXSites m`. -/
noncomputable def rscEvenPureCXCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  rscEvenDecoupleCircuit m ++ rscEvenMidCircuit m ++ rscEvenChainsCircuit m

/-- Full `CX` list implemented by `rscEvenPureCXCircuit m`. -/
def rscEvenPureCX (m : ℕ) : CXLayer (RscQubit (2 * m)) :=
  rscEvenDecoupleCX m ++ rscEvenMidCX m ++ rscEvenChainsCX m

theorem rscEvenPureCXCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscEvenPureCXCircuit m) ∧
    (rscEvenPureCXCircuit m).depth ≤ 5 * m + 4 ∧
    IsLocalLayeredCircuit rscDist 2 (rscEvenPureCXCircuit m) ∧
    (rscEvenPureCXCircuit m).matrix = cxLayerMatrix (rscEvenPureCX m) := by
  obtain ⟨hv1, hd1, hl1, hm1⟩ := rscEvenDecoupleCircuit_props m
  obtain ⟨hv2, hd2, hl2, hm2⟩ := rscEvenMidCircuit_props m
  obtain ⟨hv3, hd3, hl3, hm3⟩ := rscEvenChainsCircuit_props m
  have hmono : ∀ {C : LayeredCircuit (RscQubit (2 * m))},
      IsLocalLayeredCircuit rscDist 1 C → IsLocalLayeredCircuit rscDist 2 C := fun h ↦ by
    rw [isLocalLayeredCircuit_iff] at h ⊢; intro L hL g hg q₁ q₂ hne U hEq
    exact le_trans (h L hL g hg q₁ q₂ hne U hEq) (by decide)
  have hl1' : IsLocalLayeredCircuit rscDist 2 (rscEvenDecoupleCircuit m) := hmono hl1
  have hl2' : IsLocalLayeredCircuit rscDist 2 (rscEvenMidCircuit m) := hmono hl2
  refine ⟨(hv1.append hv2).append hv3, ?_, (hl1'.append hl2').append hl3, ?_⟩
  · simp only [rscEvenPureCXCircuit, LayeredCircuit.depth_append]; omega
  · simp only [rscEvenPureCXCircuit, rscEvenPureCX, LayeredCircuit.matrix_append,
      cxLayerMatrix_append, hm1, hm2, hm3]

private theorem rscEvenMidCX_ctrl_not_X (m : ℕ) {p : RscQubit (2 * m) × RscQubit (2 * m)}
    (hp : p ∈ rscEvenMidCX m) : p.1 ∉ rscEvenXSites m := by
  rw [rscEvenMidCX, List.mem_append] at hp
  rcases hp with h | h <;>
  · rw [List.mem_ofFn] at h; obtain ⟨j, rfl⟩ := h; simp [mem_rscEvenXSites]

private theorem rscEvenChainsCX_ctrl_not_X (m : ℕ) {p : RscQubit (2 * m) × RscQubit (2 * m)}
    (hp : p ∈ rscEvenChainsCX m) : p.1 ∉ rscEvenXSites m := by
  rw [rscEvenChainsCX, List.mem_append] at hp
  rcases hp with h | h <;>
  · rw [List.mem_flatten] at h; obtain ⟨seg, hseg, hp⟩ := h
    rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
    rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
    exact ((rscEvenChainEmbed_disjoint m).2 _ r _).1

/-- Per-stabilizer action of `rscEvenPureCX m` on left-boundary `X`-edges (reused by odd `L`). -/
theorem rscEvenPureCX_xAction_left (m : ℕ) {y : Fin (2 * m)} (hy : y ∈ rscLeftXIdx (2 * m)) :
    cxLayerXAction (rscEvenPureCX m) (vEdgeMask 0 y) =
      Pi.single (rscEvenLeftXSite m y) true := by
  have hmem : rscEvenLeftXSite m y ∈ rscEvenXSites m := by
    rw [mem_rscEvenXSites, rscEvenLeftXSite_eq]; split_ifs <;> (dsimp; omega)
  rw [rscEvenPureCX, cxLayerXAction_append, cxLayerXAction_append,
    rscEvenDecoupleCX_xAction_left m hy,
    cxLayerXAction_of_ctrl_false (fun p hp ↦ bool_single_eq_false fun h ↦
      rscEvenMidCX_ctrl_not_X m hp (h ▸ hmem)),
    cxLayerXAction_of_ctrl_false (fun p hp ↦ bool_single_eq_false fun h ↦
      rscEvenChainsCX_ctrl_not_X m hp (h ▸ hmem))]

/-- Per-stabilizer action of `rscEvenPureCX m` on bottom-boundary `Z`-edges (reused by odd `L`). -/
theorem rscEvenPureCX_zAction_bot (m : ℕ) (hm : 1 ≤ m) {x : Fin (2 * m)}
    (hx : x ∈ rscBotZIdx (2 * m)) :
    cxLayerZAction (rscEvenPureCX m) (hEdgeMask x 0) =
      Pi.single (⟨x.1 + 1, by omega⟩, 0) true := by
  have hxev := mem_rscBotZIdx.mp hx
  have hcomm := rsc_stabilizers_commute (2 * m)
  rw [rscEvenPureCX, cxLayerZAction_append, cxLayerZAction_append,
    rscEvenDecoupleCX_zAction_of_commute m _
      (fun p₁ hp₁ ↦ hcomm.2.1 p₁ hp₁ x hx)
      (fun y hy ↦ hcomm.2.2.2.2.2.1 y hy x hx)
      (fun y hy ↦ hcomm.2.2.2.2.2.2.2.1 y hy x hx)]
  have hdec : (fun q : RscQubit (2 * m) ↦
        if q ∈ rscEvenXSites m then false else hEdgeMask x 0 q) =
      Pi.single (⟨x.1 + 1, by omega⟩, 0) true := by
    funext q
    by_cases hq : q = (⟨x.1 + 1, by omega⟩, 0)
    · rw [hq, Pi.single_eq_same]
      have hnotX : ((⟨x.1 + 1, by omega⟩, 0) : RscQubit (2 * m)) ∉ rscEvenXSites m := by
        rw [mem_rscEvenXSites]; dsimp; omega
      simp [hnotX, hEdgeMask_apply]
    · rw [bool_single_eq_false hq]
      by_cases hqX : q ∈ rscEvenXSites m
      · simp [hqX]
      · simp only [hqX, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]
        rintro ⟨hxa, hy0⟩; apply hq; ext
        · rcases hxa with hxa | hxa
          · exfalso; apply hqX; rw [mem_rscEvenXSites]
            exact ⟨by omega, by have := congr_arg Fin.val hy0; dsimp at this; omega⟩
          · exact hxa
        · exact congr_arg Fin.val hy0
  rw [hdec]
  have hmid : cxLayerZAction (rscEvenMidCX m) (Pi.single (⟨x.1 + 1, by omega⟩, 0) true) =
      Pi.single (⟨x.1 + 1, by omega⟩, 0) true :=
    cxLayerZAction_of_tgt_false fun p hp ↦ bool_single_eq_false fun h ↦ by
      rw [rscEvenMidCX, List.mem_append] at hp
      rcases hp with h' | h' <;>
      · rw [List.mem_ofFn] at h'; obtain ⟨j, rfl⟩ := h'
        have := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h; dsimp at this; omega
  rw [hmid]
  refine cxLayerZAction_of_tgt_false fun p hp ↦ bool_single_eq_false fun h ↦ ?_
  rw [rscEvenChainsCX, List.mem_append] at hp
  rcases hp with h' | h' <;>
  · rw [List.mem_flatten] at h'; obtain ⟨seg, hseg, hp'⟩ := h'
    rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
    rw [List.mem_ofFn] at hp'; obtain ⟨j, rfl⟩ := hp'
    have hy := congr_arg (fun z : RscQubit (2 * m) ↦ z.2.1) h
    simp only [rscEvenChainEmbed, Function.Embedding.coeFn_mk] at hy
    split_ifs at hy <;> dsimp at hy <;> omega

/-- `rscEvenPureCX m` decouples `rscXHam (2 * m)` to `- ∑ q ∈ rscEvenXSites m, X_q`. -/
theorem rscEvenPureCX_conj_xHam (m : ℕ) :
    cxLayerMatrix (rscEvenPureCX m) * rscXHam (2 * m) *
      (cxLayerMatrix (rscEvenPureCX m))ᴴ =
      - ∑ q ∈ rscEvenXSites m, pauliXAt q := by
  rw [rscEvenPureCX, cxLayerMatrix_append, cxLayerMatrix_append, conjTranspose_mul,
    conjTranspose_mul]
  have hassoc : ∀ M : Matrix (RscQubit (2 * m) → Bool) (RscQubit (2 * m) → Bool) ℂ,
      cxLayerMatrix (rscEvenChainsCX m) * (cxLayerMatrix (rscEvenMidCX m) *
        cxLayerMatrix (rscEvenDecoupleCX m)) * M *
        ((cxLayerMatrix (rscEvenDecoupleCX m))ᴴ * (cxLayerMatrix (rscEvenMidCX m))ᴴ *
          (cxLayerMatrix (rscEvenChainsCX m))ᴴ) =
      cxLayerMatrix (rscEvenChainsCX m) *
        (cxLayerMatrix (rscEvenMidCX m) *
          (cxLayerMatrix (rscEvenDecoupleCX m) * M * (cxLayerMatrix (rscEvenDecoupleCX m))ᴴ) *
          (cxLayerMatrix (rscEvenMidCX m))ᴴ) *
        (cxLayerMatrix (rscEvenChainsCX m))ᴴ := fun _ ↦ by simp [Matrix.mul_assoc]
  rw [hassoc, rscEvenDecouple_conj_xHam, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_neg,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [pauliXAt_eq_pauliXPow, cxLayerMatrix_conj_pauliXPow,
    cxLayerXAction_of_ctrl_false (fun p hp ↦ bool_single_eq_false fun h ↦
      rscEvenMidCX_ctrl_not_X m hp (h ▸ hq)),
    cxLayerMatrix_conj_pauliXPow,
    cxLayerXAction_of_ctrl_false (fun p hp ↦ bool_single_eq_false fun h ↦
      rscEvenChainsCX_ctrl_not_X m hp (h ▸ hq))]

/-- `rscEvenPureCX m` decouples `rscZHam (2 * m)` to single-qubit `Z` terms on every qubit
outside `rscEvenXSites m ∪ {rscEvenCenter m}`. -/
theorem rscEvenPureCX_conj_zHam (m : ℕ) (hm : 1 ≤ m) :
    cxLayerMatrix (rscEvenPureCX m) * rscZHam (2 * m) *
      (cxLayerMatrix (rscEvenPureCX m))ᴴ =
      - ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt q := by
  rw [rscEvenPureCX, cxLayerMatrix_append, conjTranspose_mul]
  have hassoc : ∀ M : Matrix (RscQubit (2 * m) → Bool) (RscQubit (2 * m) → Bool) ℂ,
      cxLayerMatrix (rscEvenChainsCX m) * cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) *
        M * ((cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ *
          (cxLayerMatrix (rscEvenChainsCX m))ᴴ) =
      cxLayerMatrix (rscEvenChainsCX m) *
        (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m) * M *
          (cxLayerMatrix (rscEvenDecoupleCX m ++ rscEvenMidCX m))ᴴ) *
        (cxLayerMatrix (rscEvenChainsCX m))ᴴ := fun _ ↦ by simp [Matrix.mul_assoc]
  rw [hassoc, rscEvenMidCX_conj_decoupled_zHam m hm, cxLayerMatrix_conj_sum]
  have hZpair : ∀ q₁ q₂ : RscQubit (2 * m), q₁ ≠ q₂ →
      pauliZAt q₁ * pauliZAt q₂ = pauliZPow (fun q ↦ decide (q = q₁ ∨ q = q₂)) := by
    intro q₁ q₂ hne
    rw [pauliZAt_eq_pauliZPow, pauliZAt_eq_pauliZPow, pauliZPow_mul]
    congr 1; funext q
    by_cases h1 : q = q₁
    · rw [h1]; simp [hne]
    · by_cases h2 : q = q₂
      · rw [h2]; simp [hne.symm]
      · simp [h1, h2]; rfl
  have hch_action_pair : ∀ (b : Bool) (r : Fin m) (j : Fin m),
      cxLayerZAction (rscEvenChainsCX m)
        (fun q ↦ decide (q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ∨
          q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) =
        Pi.single (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) true := by
    intro b r j
    let chainCX : Bool → Fin m → CXLayer (RscQubit (2 * m)) := fun b' r' ↦
      List.ofFn fun i : Fin m ↦
        (rscEvenChainEmbed m b' r' ⟨i.1 + 1, by omega⟩,
         rscEvenChainEmbed m b' r' ⟨i.1, by omega⟩)
    have hother : ∀ b' r', (b', r') ≠ (b, r) →
        ∀ a : RscQubit (2 * m) → Bool,
          (∀ q, a q = true → ∃ t : Fin (m + 1), rscEvenChainEmbed m b r t = q) →
          cxLayerZAction (chainCX b' r') a = a := fun b' r' hne a ha ↦
      cxLayerZAction_of_tgt_false fun p hp ↦ by
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        cases hval : a (rscEvenChainEmbed m b' r' ⟨i.1, by omega⟩)
        · rfl
        · obtain ⟨t, ht⟩ := ha _ hval
          exact absurd ht.symm ((rscEvenChainEmbed_disjoint m).1 b' b r' r hne _ t)
    have hself : cxLayerZAction (chainCX b r)
        (fun q ↦ decide (q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ∨
          q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) =
        Pi.single (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) true := by
      have h1 := cxLayerZAction_seqXor_pair (rscEvenChainEmbed m b r) j
        (fun q ↦ decide (q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ∨
          q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩))
        (fun i ↦ by
          apply decide_eq_decide.mpr
          constructor
          · rintro (h | h)
            · exact Or.inl (congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h))
            · exact Or.inr (congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h))
          · rintro (h | h)
            · exact Or.inl (by congr 1; ext; exact h)
            · exact Or.inr (by congr 1; ext; exact h))
      rw [show chainCX b r = List.ofFn fun i : Fin m ↦
          (rscEvenChainEmbed m b r ⟨i.1 + 1, by omega⟩,
           rscEvenChainEmbed m b r ⟨i.1, by omega⟩) from rfl, h1]
      funext q
      by_cases hq : q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩
      · rw [hq, Pi.single_eq_same]
        have hne : rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ≠
            rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega
        simp [hne]
      · rw [bool_single_eq_false hq]
        by_cases hq2 : q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩
        · simp [hq2]
        · simp [hq, hq2]
    have hflat : ∀ (b' : Bool) (a : RscQubit (2 * m) → Bool),
        (∀ q, a q = true → ∃ t : Fin (m + 1), rscEvenChainEmbed m b r t = q) →
        cxLayerZAction (List.ofFn (chainCX b')).flatten a =
          if b' = b then cxLayerZAction (chainCX b r) a else a := by
      intro b' a ha
      by_cases hbb : b' = b
      · subst hbb; simp only [↓reduceIte]
        have hgen : ∀ n : ℕ, (hn : n ≤ m) →
            cxLayerZAction (List.ofFn fun i : Fin n ↦ chainCX b' ⟨i.1, by omega⟩).flatten a =
              if n ≤ r.1 then a else cxLayerZAction (chainCX b' r) a := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
              List.flatten_singleton, cxLayerZAction_append]
            have hc : (List.ofFn fun i : Fin n ↦ chainCX b' ⟨(Fin.castSucc i).1, by omega⟩) =
                List.ofFn fun i : Fin n ↦ chainCX b' ⟨i.1, by omega⟩ := rfl
            rw [hc, ihn (by omega)]; simp only [Fin.val_last]
            by_cases hlt : n < r.1
            · have h1 : n ≤ r.1 := by omega
              have h2 : n + 1 ≤ r.1 := by omega
              simp only [h1, h2, ↓reduceIte]
              exact hother b' ⟨n, by omega⟩ (by simp [Fin.ext_iff]; omega) a ha
            · by_cases heq : n = r.1
              · have h1 : n ≤ r.1 := by omega
                have h2 : ¬ (n + 1 ≤ r.1) := by omega
                simp only [h1, h2, ↓reduceIte]
                have hf : (⟨n, by omega⟩ : Fin m) = r := Fin.ext heq
                rw [hf]
              · have h1 : ¬ (n ≤ r.1) := by omega
                have h2 : ¬ (n + 1 ≤ r.1) := by omega
                simp only [h1, h2, ↓reduceIte]
                refine hother b' ⟨n, by omega⟩ (by simp [Fin.ext_iff]; omega) _ fun q hq ↦ ?_
                by_contra hnot
                have hq0 : cxLayerZAction (chainCX b' r) a q = a q :=
                  cxLayerZAction_apply_of_not_ctrl (fun p hp heq' ↦ hnot (by
                    rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
                    exact ⟨(⟨i.1 + 1, by omega⟩ : Fin (m + 1)), heq'⟩)) a
                rw [hq0] at hq; exact hnot (ha q hq)
        have h := hgen m le_rfl; have hnot : ¬ (m ≤ r.1) := by omega
        simpa [hnot] using h
      · simp only [hbb, ↓reduceIte]
        have hgen : ∀ n : ℕ, (hn : n ≤ m) →
            cxLayerZAction
              (List.ofFn fun i : Fin n ↦ chainCX b' ⟨i.1, by omega⟩).flatten a = a := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
              List.flatten_singleton, cxLayerZAction_append]
            have hc : (List.ofFn fun i : Fin n ↦ chainCX b' ⟨(Fin.castSucc i).1, by omega⟩) =
                List.ofFn fun i : Fin n ↦ chainCX b' ⟨i.1, by omega⟩ := rfl
            rw [hc, ihn (by omega)]; simp only [Fin.val_last]
            exact hother b' ⟨n, by omega⟩ (by simp [hbb]) a ha
        exact hgen m le_rfl
    have hsupp : ∀ q, decide (q = rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ∨
        q = rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩) = true →
        ∃ t : Fin (m + 1), rscEvenChainEmbed m b r t = q := by
      intro q hq; rw [decide_eq_true_eq] at hq
      rcases hq with rfl | rfl
      · exact ⟨⟨j.1, by omega⟩, rfl⟩
      · exact ⟨⟨j.1 + 1, by omega⟩, rfl⟩
    rw [rscEvenChainsCX, cxLayerZAction_append]
    change cxLayerZAction (List.ofFn (chainCX true)).flatten
      (cxLayerZAction (List.ofFn (chainCX false)).flatten _) = _
    cases b
    · rw [hflat false _ hsupp, ite_eq_left_of_eq_true _ _ (eq_true rfl), hself]
      exact (hflat true _ fun q hq ↦ by
        by_cases hqe : q = rscEvenChainEmbed m false r ⟨j.1, by omega⟩
        · exact ⟨⟨j.1, by omega⟩, hqe.symm⟩
        · rw [bool_single_eq_false hqe] at hq; cases hq).trans (by simp)
    · rw [hflat false _ hsupp, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        hflat true _ hsupp, ite_eq_left_of_eq_true _ _ (eq_true rfl), hself]
  have hch_action_last : ∀ (b : Bool) (r : Fin m),
      cxLayerZAction (rscEvenChainsCX m)
        (Pi.single (rscEvenChainEmbed m b r ⟨m, by omega⟩) true) =
        Pi.single (rscEvenChainEmbed m b r ⟨m, by omega⟩) true := by
    intro b r
    refine cxLayerZAction_of_tgt_false fun p hp ↦ ?_
    rw [rscEvenChainsCX, List.mem_append] at hp
    rcases hp with h | h
    · rw [List.mem_flatten] at h; obtain ⟨seg, hseg, hp⟩ := h
      rw [List.mem_ofFn] at hseg; obtain ⟨r', rfl⟩ := hseg
      rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
      refine bool_single_eq_false fun heq ↦ ?_
      by_cases hbr : (false, r') = (b, r)
      · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
        have := congr_arg Fin.val ((rscEvenChainEmbed m false r').injective heq)
        dsimp at this; omega
      · exact (rscEvenChainEmbed_disjoint m).1 false b r' r hbr _ _ heq
    · rw [List.mem_flatten] at h; obtain ⟨seg, hseg, hp⟩ := h
      rw [List.mem_ofFn] at hseg; obtain ⟨r', rfl⟩ := hseg
      rw [List.mem_ofFn] at hp; obtain ⟨j, rfl⟩ := hp
      refine bool_single_eq_false fun heq ↦ ?_
      by_cases hbr : (true, r') = (b, r)
      · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
        have := congr_arg Fin.val ((rscEvenChainEmbed m true r').injective heq)
        dsimp at this; omega
      · exact (rscEvenChainEmbed_disjoint m).1 true b r' r hbr _ _ heq
  have hinner : ∀ b : Bool,
      cxLayerMatrix (rscEvenChainsCX m) *
        (∑ r : Fin m,
          (-(∑ j : Fin m,
              pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) *
              pauliZAt (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) -
            pauliZAt (rscEvenChainEmbed m b r ⟨m, by omega⟩))) *
        (cxLayerMatrix (rscEvenChainsCX m))ᴴ =
      - ∑ r : Fin m, ∑ t : Fin (m + 1), pauliZAt (rscEvenChainEmbed m b r t) := by
    intro b
    rw [cxLayerMatrix_conj_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [cxLayerMatrix_conj_sub, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum]
    have hsumj : ∑ j : Fin m,
        cxLayerMatrix (rscEvenChainsCX m) *
          (pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) *
            pauliZAt (rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩)) *
          (cxLayerMatrix (rscEvenChainsCX m))ᴴ =
        ∑ j : Fin m, pauliZAt (rscEvenChainEmbed m b r ⟨j.1, by omega⟩) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hne : rscEvenChainEmbed m b r ⟨j.1, by omega⟩ ≠
            rscEvenChainEmbed m b r ⟨j.1 + 1, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val ((rscEvenChainEmbed m b r).injective h); dsimp at this; omega
        rw [hZpair _ _ hne, cxLayerMatrix_conj_pauliZPow, hch_action_pair b r j,
          pauliZAt_eq_pauliZPow]
    have hlast : cxLayerMatrix (rscEvenChainsCX m) *
        pauliZAt (rscEvenChainEmbed m b r ⟨m, by omega⟩) *
        (cxLayerMatrix (rscEvenChainsCX m))ᴴ =
        pauliZAt (rscEvenChainEmbed m b r ⟨m, by omega⟩) := by
      rw [pauliZAt_eq_pauliZPow, cxLayerMatrix_conj_pauliZPow, hch_action_last b r]
    have hcast : ∀ i : Fin m, (⟨i.1, by omega⟩ : Fin (m + 1)) = i.castSucc := fun _ ↦ rfl
    rw [hsumj, hlast, Fin.sum_univ_castSucc]
    simp only [Fin.last]; simp_rw [hcast]; abel
  simp_rw [hinner]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun x _ ↦ rscEvenChainEmbed m x.1.1 x.1.2 x.2)
    (fun ⟨⟨b, r⟩, t⟩ _ ↦ Finset.mem_erase.mpr
      ⟨((rscEvenChainEmbed_disjoint m).2 b r t).2,
       Finset.mem_compl.mpr ((rscEvenChainEmbed_disjoint m).2 b r t).1⟩)
    (fun ⟨⟨b₁, r₁⟩, t₁⟩ _ ⟨⟨b₂, r₂⟩, t₂⟩ _ h ↦ by
      by_cases hbr : (b₁, r₁) = (b₂, r₂)
      · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩
        exact Prod.ext rfl ((rscEvenChainEmbed m b₁ r₁).injective h)
      · exact absurd h ((rscEvenChainEmbed_disjoint m).1 b₁ b₂ r₁ r₂ hbr t₁ t₂))
    (fun q hq ↦ by
      have ⟨hqC, hqX⟩ := Finset.mem_erase.mp hq
      obtain ⟨b, r, t, ht⟩ := exists_rscEvenChainEmbed m (Finset.mem_compl.mp hqX) hqC
      exact ⟨((b, r), t), Finset.mem_univ _, ht⟩)
    (fun _ _ ↦ rfl)

/-- Full decoupling-to-magnetic-field circuit for even `L = 2 * m` (`depth ≤ 5 * m + 5`,
`rscDist ≤ 2`): `rscEvenPureCXCircuit m` followed by a depth-1 Hadamard layer on
`rscEvenXSites m` (`main.tex:196-210`). -/
noncomputable def rscEvenFullCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m)) :=
  rscEvenPureCXCircuit m ++ [hadamardLayerOfList (rscEvenXSites m).toList]

/-- Theorem 1 (Even `L = 2 * m`, `m ≥ 1`, `main.tex:66-68, 196-210`): `rscEvenFullCircuit m` is a
strict disjoint-qubit circuit of depth `≤ 5 * m + 5` and Manhattan locality `rscDist ≤ 2` that
conjugates `rscHamiltonian (2 * m)` to `uniformMagneticField (Finset.univ.erase (rscEvenCenter m))`.
-/
theorem rscEvenFullCircuit_conj_hamiltonian (m : ℕ) (hm : 1 ≤ m) :
    IsValidLayeredCircuit (rscEvenFullCircuit m) ∧
    (rscEvenFullCircuit m).depth ≤ 5 * m + 5 ∧
    IsLocalLayeredCircuit rscDist 2 (rscEvenFullCircuit m) ∧
    (rscEvenFullCircuit m).matrix * rscHamiltonian (2 * m) * (rscEvenFullCircuit m).matrixᴴ =
      uniformMagneticField (Finset.univ.erase (rscEvenCenter m)) := by
  obtain ⟨hvP, hdP, hlP, hmP⟩ := rscEvenPureCXCircuit_props m
  have hvH : IsValidLayeredCircuit [hadamardLayerOfList (rscEvenXSites m).toList] := by
    rw [isValidLayeredCircuit_iff]; intro L hL
    rw [List.mem_singleton] at hL; subst hL
    exact isDisjointLayer_hadamardLayerOfList (Finset.nodup_toList _)
  have hlH : IsLocalLayeredCircuit rscDist 2 [hadamardLayerOfList (rscEvenXSites m).toList] :=
    isLocalLayeredCircuit_hadamardLayerOfList _
  refine ⟨hvP.append hvH, ?_, hlP.append hlH, ?_⟩
  · rw [rscEvenFullCircuit, LayeredCircuit.depth_append]
    simp only [LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]; omega
  · have hMat : (rscEvenFullCircuit m).matrix =
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
          cxLayerMatrix (rscEvenPureCX m) := by
      rw [rscEvenFullCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_cons,
        LayeredCircuit.matrix_nil, Matrix.one_mul, hmP]
    rw [hMat, conjTranspose_mul, rscHamiltonian_eq]
    have hassoc : ∀ M : Matrix (RscQubit (2 * m) → Bool) (RscQubit (2 * m) → Bool) ℂ,
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix * cxLayerMatrix (rscEvenPureCX m) *
          M * ((cxLayerMatrix (rscEvenPureCX m))ᴴ *
            (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ) =
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix *
          (cxLayerMatrix (rscEvenPureCX m) * M * (cxLayerMatrix (rscEvenPureCX m))ᴴ) *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ := fun _ ↦ by
      simp [Matrix.mul_assoc]
    rw [hassoc, cxLayerMatrix_conj_add, rscEvenPureCX_conj_xHam, rscEvenPureCX_conj_zHam m hm,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hX : ∑ q ∈ rscEvenXSites m,
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliXAt q *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ =
        ∑ q ∈ rscEvenXSites m, pauliZAt q :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [pauliXAt_eq_pauliXPow, pauliZAt_eq_pauliZPow]
        refine hadamardLayerOfList_conj_pauliXPow (Finset.nodup_toList _) fun r hr ↦ ?_
        by_cases hrq : r = q
        · exact hrq ▸ Finset.mem_toList.mpr hq
        · rw [bool_single_eq_false hrq] at hr; cases hr
    have hZ : ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m),
        (hadamardLayerOfList (rscEvenXSites m).toList).matrix * pauliZAt q *
          (hadamardLayerOfList (rscEvenXSites m).toList).matrixᴴ =
        ∑ q ∈ (rscEvenXSites m)ᶜ.erase (rscEvenCenter m), pauliZAt q :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [pauliZAt_eq_pauliZPow]
        refine hadamardLayerOfList_conj_pauliZPow_of_disjoint fun r hr ↦ ?_
        have hqX : q ∉ rscEvenXSites m := Finset.mem_compl.mp (Finset.mem_of_mem_erase hq)
        have hrX : r ∈ rscEvenXSites m := Finset.mem_toList.mp hr
        exact bool_single_eq_false fun h ↦ hqX (h ▸ hrX)
    rw [hX, hZ, ← neg_add]
    have hdisj : Disjoint (rscEvenXSites m) ((rscEvenXSites m)ᶜ.erase (rscEvenCenter m)) :=
      Finset.disjoint_left.mpr fun q h1 h2 ↦ Finset.mem_compl.mp (Finset.mem_of_mem_erase h2) h1
    rw [← Finset.sum_union hdisj, uniformMagneticField_eq]
    congr 1; congr 1; ext q
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    have hCnot : rscEvenCenter m ∉ rscEvenXSites m := by
      rw [mem_rscEvenXSites, rscEvenCenter_eq]; simp
    by_cases hqC : q = rscEvenCenter m
    · subst hqC; simp [hCnot]
    · simp [hqC, em]

/-- Exact local hybrid Gibbs sampling of the even `2m × 2m` rotated surface code (`m ≥ 1`,
`main.tex:66-68, 210`): depth-1 single-qubit `R_Y` pre-processing, simultaneous measurement, and
strict disjoint-qubit Manhattan-distance-`≤ 2` post-processing `(rscEvenFullCircuit m).adjoint`
(depth `≤ 5 * m + 5`) prepares the exact Gibbs state `gibbsDensity (rscHamiltonian (2 * m)) β`. -/
theorem rscEven_gibbs_sampling (m : ℕ) (hm : 1 ≤ m) (β : ℝ) :
    gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscEvenCenter m)) β]
        (rscEvenFullCircuit m).adjoint =
      gibbsDensity (rscHamiltonian (2 * m)) β := by
  obtain ⟨_, _, _, hconj⟩ := rscEvenFullCircuit_conj_hamiltonian m hm
  have hU := (rscEvenFullCircuit m).matrix_mem_unitaryGroup
  have hUHU : (rscEvenFullCircuit m).matrixᴴ * (rscEvenFullCircuit m).matrix = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hHerm : (rscHamiltonian (2 * m)).IsHermitian := by
    have hUMF := uniformMagneticField_isHermitian (Finset.univ.erase (rscEvenCenter m))
    have hH : rscHamiltonian (2 * m) =
        (rscEvenFullCircuit m).matrixᴴ *
          uniformMagneticField (Finset.univ.erase (rscEvenCenter m)) *
          (rscEvenFullCircuit m).matrix := by
      rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU, Matrix.one_mul,
        Matrix.mul_assoc, hUHU, Matrix.mul_one]
    rw [hH, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hUMF.eq, Matrix.mul_assoc]
  have hAdj : gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscEvenCenter m)) β]
        (rscEvenFullCircuit m).adjoint =
      (rscEvenFullCircuit m).matrixᴴ *
        gibbsSampleState [ryMagneticFieldLayer (Finset.univ.erase (rscEvenCenter m)) β] [] *
        (rscEvenFullCircuit m).matrix := by
    rw [gibbsSampleState_eq, gibbsSampleState_eq, LayeredCircuit.matrix_adjoint,
      LayeredCircuit.matrix_nil, conjTranspose_one, conjTranspose_conjTranspose, Matrix.one_mul,
      Matrix.mul_one]
  rw [hAdj, gibbsSampleState_uniformMagneticField, ← hconj,
    ← gibbsDensity_conj_unitary hHerm β hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUHU,
    Matrix.one_mul, Matrix.mul_assoc, hUHU, Matrix.mul_one]

end EvenIsingReduction

end Papers.arxiv_2511_10839
