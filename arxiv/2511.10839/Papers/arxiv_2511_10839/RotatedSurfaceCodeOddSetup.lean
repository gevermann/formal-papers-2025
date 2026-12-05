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

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeEvenChains
public import Papers.arxiv_2511_10839.EmbedMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-L Rotated Surface Code Boundary Reduction Setup (Section 3)

This module defines the odd-`L` (`L = 2 * m + 1`) Stage 1+2 boundary reduction circuits
(`rscOddBotCircuit`, `rscOddLeftCircuit`), the shift embedding
`rscOddShift m : RscQubit (2 * m) ↪ RscQubit (2 * m + 1)`, and proves the exact Stage 1+2
conjugation of `rscXHam (2 * m + 1)` and `rscZHam (2 * m + 1)` (`main.tex:211-236`).

## Main definitions

* `Papers.arxiv_2511_10839.rscOddShift`, `rscOddCenter`, `rscOddXSites`: odd-lattice geometry.
* `Papers.arxiv_2511_10839.rscOddBotCircuit`, `rscOddLeftCircuit`: Stage 1+2 boundary-reduction
  circuits for odd `L = 2 * m + 1`.

## Main results

* `Papers.arxiv_2511_10839.rscOddBotCircuit_props`, `rscOddLeftCircuit_props`: validity, depth,
  Manhattan locality, and `CXLayer` equivalence.
* `Papers.arxiv_2511_10839.rscOddStage12_conj`: exact Stage 1+2 conjugation of the odd
  rotated surface code Hamiltonian onto the shifted even `2m × 2m` lattice plus boundary terms.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section OddRotatedSurfaceCode

/-- Shift embedding `(x, y) ↦ (x + 1, y + 1)` of the even `2m × 2m` lattice into the odd
`(2m + 1) × (2m + 1)` lattice (`main.tex:211-236`). -/
def rscOddShift (m : ℕ) : RscQubit (2 * m) ↪ RscQubit (2 * m + 1) where
  toFun q := (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩)
  inj' q₁ q₂ h := by
    have h1 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
    have h2 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
    dsimp at h1 h2; ext <;> omega

theorem rscOddShift_apply (m : ℕ) (q : RscQubit (2 * m)) :
    rscOddShift m q = (⟨q.1.1 + 1, by omega⟩, ⟨q.2.1 + 1, by omega⟩) := by rfl

theorem rscOddShift_dist (m : ℕ) (a b : RscQubit (2 * m)) :
    rscDist (rscOddShift m a) (rscOddShift m b) = rscDist a b := by
  simp only [rscDist_eq, rscOddShift_apply]; omega

/-- Center logical qubit `(m + 1, m + 1)` of the odd `(2m + 1) × (2m + 1)` rotated surface code.
-/
def rscOddCenter (m : ℕ) : RscQubit (2 * m + 1) := (⟨m + 1, by omega⟩, ⟨m + 1, by omega⟩)

theorem rscOddCenter_eq (m : ℕ) :
    rscOddCenter m = (⟨m + 1, by omega⟩, ⟨m + 1, by omega⟩) := by rfl

/-- `X`-site set of the odd `(2m + 1) × (2m + 1)` decoupling circuit. -/
def rscOddXSites (m : ℕ) : Finset (RscQubit (2 * m + 1)) :=
  Finset.univ.filter fun q ↦
    (q.2.1 = 0 ∧ q.1.1 % 2 = 0) ∨
    (q.1.1 = 0 ∧ q.2.1 % 2 = 0 ∧ 2 ≤ q.2.1) ∨
    (1 ≤ q.1.1 ∧ 1 ≤ q.2.1 ∧ (q.1.1 - 1) % 2 = 0 ∧ q.2.1 - 1 ≠ m)

theorem mem_rscOddXSites {m : ℕ} {q : RscQubit (2 * m + 1)} :
    q ∈ rscOddXSites m ↔
      (q.2.1 = 0 ∧ q.1.1 % 2 = 0) ∨
      (q.1.1 = 0 ∧ q.2.1 % 2 = 0 ∧ 2 ≤ q.2.1) ∨
      (1 ≤ q.1.1 ∧ 1 ≤ q.2.1 ∧ (q.1.1 - 1) % 2 = 0 ∧ q.2.1 - 1 ≠ m) := by
  simp [rscOddXSites]

/-- Stage 1 commuting `CXLayer` for odd `L = 2 * m + 1`: bottom row `y = 0` stars reducing
bulk `X(2r, 0)` to `(2r, 0)` (`0 ≤ r ≤ m`, `main.tex:215-220`). -/
def rscOddBotCX (m : ℕ) : CXLayer (RscQubit (2 * m + 1)) :=
  (List.ofFn fun r : Fin (m + 1) ↦
    [((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
      (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))),
     ((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
      (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))),
     ((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
      (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))]).flatten

/-- Stage 1 depth-3 Manhattan-distance-1 compilation of `rscOddBotCX m`. -/
noncomputable def rscOddBotCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m + 1)) :=
  zipAllLayers (List.ofFn fun r : Fin (m + 1) ↦
    starOutCircuit
      (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h; dsimp at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega))

theorem rscOddBotCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscOddBotCircuit m) ∧
    (rscOddBotCircuit m).depth ≤ 3 ∧
    IsLocalLayeredCircuit rscDist 1 (rscOddBotCircuit m) ∧
    (rscOddBotCircuit m).matrix = cxLayerMatrix (rscOddBotCX m) := by
  let star : Fin (m + 1) → LayeredCircuit (RscQubit (2 * m + 1)) := fun r ↦
    starOutCircuit
      (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h; dsimp at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h
        simp only [Fin.val_zero] at this; omega)
  have hdisj : (List.ofFn star).Pairwise fun C₁ C₂ ↦
      ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
    rw [List.pairwise_ofFn]; intro r₁ r₂ hlt L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
    rw [Finset.disjoint_left]; intro q h1 h2
    have s1 := mem_starOutCircuit_support hL₁ hg₁ h1
    have s2 := mem_starOutCircuit_support hL₂ hg₂ h2
    rcases s1 with rfl | rfl | rfl | rfl <;> rcases s2 with h | h | h | h <;>
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega
  have hval : ∀ C ∈ List.ofFn star, IsValidLayeredCircuit C := by
    intro C hC; rw [List.mem_ofFn] at hC; obtain ⟨r, rfl⟩ := hC
    exact isValidLayeredCircuit_starOutCircuit
      (fun h ↦ by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)
      (fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)
  have hloc : ∀ C ∈ List.ofFn star, IsLocalLayeredCircuit rscDist 1 C := by
    intro C hC; rw [List.mem_ofFn] at hC; obtain ⟨r, rfl⟩ := hC
    exact isLocalLayeredCircuit_starOutCircuit _ _ _
      (by rw [rscDist_eq]; simp only [Fin.val_zero]; omega)
      (by rw [rscDist_eq]; simp only [Fin.val_zero]; omega)
      (by rw [rscDist_eq]; simp only [Fin.val_zero]; omega)
  refine ⟨isValidLayeredCircuit_zipAllLayers _ hval hdisj,
    depth_zipAllLayers_le _ 3 fun C hC ↦ by
      rw [List.mem_ofFn] at hC; obtain ⟨r, rfl⟩ := hC
      simp only [depth_starOutCircuit, le_rfl],
    isLocalLayeredCircuit_zipAllLayers _ hloc, ?_⟩
  change (zipAllLayers (List.ofFn star)).matrix = _
  rw [matrix_zipAllLayers_of_disjoint _ hdisj, rscOddBotCX]
  have hgen : ∀ n : ℕ, (hn : n ≤ m + 1) →
      ((List.ofFn fun r : Fin n ↦ star ⟨r.1, by omega⟩).reverse.map LayeredCircuit.matrix).prod =
        cxLayerMatrix (List.ofFn fun r : Fin n ↦
          [((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
            (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))),
           ((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
            (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))),
           ((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))),
            (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))]).flatten := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ihn =>
      intro hn
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        cxLayerMatrix_append]
      have h1 : (List.ofFn fun r : Fin n ↦ star ⟨(Fin.castSucc r).1, by omega⟩) =
          List.ofFn fun r : Fin n ↦ star ⟨r.1, by omega⟩ := rfl
      rw [h1, ihn (by omega)]; congr 1
      exact starOutCircuit_matrix
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega)
  exact hgen (m + 1) le_rfl

/-- Stage 2 commuting `CXLayer` for odd `L = 2 * m + 1`: left column `x = 0, y ≥ 1` star-in gates
reducing bulk `Z(0, 2s + 1)` (`0 ≤ s < m`) and top `ZT(0)` (`main.tex:215-225`). -/
def rscOddLeftCX (m : ℕ) : CXLayer (RscQubit (2 * m + 1)) :=
  (((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1)),
   ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1))) ::
  (List.ofFn fun s : Fin m ↦
    [(((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩),
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)),
     (((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩),
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)),
     (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩),
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩))]).flatten

/-- Stage 2 depth-3 Manhattan-distance-1 compilation of `rscOddLeftCX m`. -/
noncomputable def rscOddLeftCircuit (m : ℕ) : LayeredCircuit (RscQubit (2 * m + 1)) :=
  zipAllLayers
    ([[cxGate ((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1))
        ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1))
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
          simp only [Fin.val_zero] at this; omega)]] ::
     List.ofFn fun s : Fin m ↦
      starInCircuit
        ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
        ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
        ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
        ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h; dsimp at this; omega))

theorem rscOddLeftCircuit_props (m : ℕ) :
    IsValidLayeredCircuit (rscOddLeftCircuit m) ∧
    (rscOddLeftCircuit m).depth ≤ 3 ∧
    IsLocalLayeredCircuit rscDist 1 (rscOddLeftCircuit m) ∧
    (rscOddLeftCircuit m).matrix = cxLayerMatrix (rscOddLeftCX m) := by
  let bdy : LayeredCircuit (RscQubit (2 * m + 1)) :=
    [[cxGate ((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1))
      ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1))
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
        simp only [Fin.val_zero] at this; omega)]]
  let star : Fin m → LayeredCircuit (RscQubit (2 * m + 1)) := fun s ↦
    starInCircuit
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
      ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
      ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
      ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
        simp only [Fin.val_zero] at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h; dsimp at this; omega)
      (fun h ↦ by
        have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.2.1) h; dsimp at this; omega)
  have hdisj : (bdy :: List.ofFn star).Pairwise fun C₁ C₂ ↦
      ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
    rw [List.pairwise_cons]
    refine ⟨fun C hC L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ ↦ ?_, ?_⟩
    · rw [List.mem_ofFn] at hC; obtain ⟨s, rfl⟩ := hC
      rw [List.mem_singleton] at hL₁; subst hL₁; rw [List.mem_singleton] at hg₁; subst hg₁
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at h1
      have s2 := mem_starInCircuit_support hL₂ hg₂ h2
      rcases h1 with rfl | rfl <;> rcases s2 with h | h | h | h <;>
      · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
    · rw [List.pairwise_ofFn]; intro s₁ s₂ hlt L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂
      rw [Finset.disjoint_left]; intro q h1 h2
      have t1 := mem_starInCircuit_support hL₁ hg₁ h1
      have t2 := mem_starInCircuit_support hL₂ hg₂ h2
      rcases t1 with rfl | rfl | rfl | rfl <;> rcases t2 with h | h | h | h <;>
      · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
  have hval : ∀ C ∈ bdy :: List.ofFn star, IsValidLayeredCircuit C := by
    intro C hC; rcases List.mem_cons.mp hC with rfl | hC
    · rw [isValidLayeredCircuit_iff]; intro L hL
      rw [List.mem_singleton] at hL; subst hL; simp [isDisjointLayer_iff]
    · rw [List.mem_ofFn] at hC; obtain ⟨s, rfl⟩ := hC
      exact isValidLayeredCircuit_starInCircuit
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
          simp only [Fin.val_zero] at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
        (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
          simp only [Fin.val_zero] at this; omega)
  have hloc : ∀ C ∈ bdy :: List.ofFn star, IsLocalLayeredCircuit rscDist 1 C := by
    intro C hC; rcases List.mem_cons.mp hC with rfl | hC
    · rw [isLocalLayeredCircuit_iff]; intro L hL g hg q₁ q₂ _ U hEq
      rw [List.mem_singleton] at hL; subst hL; rw [List.mem_singleton] at hg; subst hg
      rw [cxGate_eq] at hEq; cases hEq; rw [rscDist_eq]; simp only [Fin.val_zero]; omega
    · rw [List.mem_ofFn] at hC; obtain ⟨s, rfl⟩ := hC
      exact isLocalLayeredCircuit_starInCircuit _ _ _
        (by rw [rscDist_eq]; simp only [Fin.val_zero]; omega)
        (by rw [rscDist_eq]; simp only [Fin.val_zero]; omega)
        (by rw [rscDist_eq]; dsimp only; omega)
  refine ⟨isValidLayeredCircuit_zipAllLayers _ hval hdisj,
    depth_zipAllLayers_le _ 3 fun C hC ↦ by
      rcases List.mem_cons.mp hC with rfl | hC
      · simp only [LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]; decide
      · rw [List.mem_ofFn] at hC; obtain ⟨s, rfl⟩ := hC
        simp only [depth_starInCircuit, le_rfl],
    isLocalLayeredCircuit_zipAllLayers _ hloc, ?_⟩
  change (zipAllLayers (bdy :: List.ofFn star)).matrix = _
  rw [matrix_zipAllLayers_of_disjoint _ hdisj, List.reverse_cons, List.map_append,
    List.map_singleton, List.prod_append, List.prod_singleton, rscOddLeftCX, cxLayerMatrix_cons,
    dite_eq_left (fun h ↦ by
      have := congr_arg (fun q : RscQubit (2 * m + 1) ↦ q.1.1) h
      simp only [Fin.val_zero] at this; omega)]
  congr 1
  · have hgen : ∀ n : ℕ, (hn : n ≤ m) →
        ((List.ofFn fun s : Fin n ↦ star ⟨s.1, by omega⟩).reverse.map LayeredCircuit.matrix).prod =
          cxLayerMatrix (List.ofFn fun s : Fin n ↦
            [(((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩),
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)),
             (((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩),
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)),
             (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩),
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩))]).flatten := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ihn =>
        intro hn
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
          cxLayerMatrix_append]
        have h1 : (List.ofFn fun s : Fin n ↦ star ⟨(Fin.castSucc s).1, by omega⟩) =
            List.ofFn fun s : Fin n ↦ star ⟨s.1, by omega⟩ := rfl
        rw [h1, ihn (by omega)]; congr 1
        exact starInCircuit_matrix
          (fun h ↦ by
            have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
            simp only [Fin.val_zero] at this; omega)
          (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
          (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
          (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
          (fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega)
    exact hgen m le_rfl
  · simp [bdy]

private theorem foldr_xor_eq_false {α : Type*} (pred val : α → Bool) (l : List α)
    (hl : ∀ p ∈ l, pred p = false ∨ val p = false) :
    (l.filter pred).foldr (fun p acc ↦ val p + acc) false = false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have htail := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons]
    cases hp : pred p
    · simp only [Bool.false_eq_true, ↓reduceIte, htail]
    · simp only [↓reduceIte, List.foldr_cons, htail]
      rcases hl p (List.mem_cons_self ..) with h | h
      · rw [hp] at h; cases h
      · rw [h]; rfl

private theorem foldr_xor_append {α : Type*} (pred val : α → Bool) (l₁ l₂ : List α) :
    ((l₁ ++ l₂).filter pred).foldr (fun p acc ↦ val p + acc) false =
      (l₁.filter pred).foldr (fun p acc ↦ val p + acc) false +
      (l₂.filter pred).foldr (fun p acc ↦ val p + acc) false := by
  rw [List.filter_append, List.foldr_append]
  generalize l₁.filter pred = u; generalize (l₂.filter pred).foldr _ false = v
  induction u with
  | nil => simp only [List.foldr_nil]; cases v <;> decide
  | cons x xs ih => simp only [List.foldr_cons, ih, add_assoc]

private theorem rscOddBot_actions (m : ℕ) :
    (∀ r : Fin (m + 1),
      cxLayerXAction (rscOddBotCX m) (sqMask ⟨2 * r.1, by omega⟩ 0) =
        Pi.single (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) true) ∧
    (∀ b : RscQubit (2 * m + 1) → Bool,
      (∀ r : Fin (m + 1), Commute (pauliXPow (sqMask ⟨2 * r.1, by omega⟩ 0)) (pauliZPow b)) →
      cxLayerZAction (rscOddBotCX m) b =
        fun q ↦ if q.2.1 = 0 ∧ q.1.1 % 2 = 0 then false else b q) := by
  have hBotComm : IsCommutingCXLayer (rscOddBotCX m) := by
    have hct : ∀ p ∈ rscOddBotCX m, (p.1.2.1 = 0 ∧ p.1.1.1 % 2 = 0) ∧
        (p.2.2.1 = 1 ∨ (p.2.2.1 = 0 ∧ p.2.1.1 % 2 = 1)) := by
      intro p hp; rw [rscOddBotCX, List.mem_flatten] at hp
      obtain ⟨seg, hseg, hp⟩ := hp; rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inr ⟨rfl, by dsimp only; omega⟩⟩
      · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
      · exact ⟨⟨rfl, by dsimp only; omega⟩, Or.inl rfl⟩
    exact ⟨fun p hp h ↦ by have := hct p hp; rw [h] at this; omega,
      fun p hp q hq h ↦ by have h1 := hct p hp; have h2 := hct q hq; rw [h] at h1; omega⟩
  have hBotX_row0 : ∀ r : Fin (m + 1),
      cxLayerXAction (rscOddBotCX m) (sqMask ⟨2 * r.1, by omega⟩ 0) =
        Pi.single (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) true := by
    intro r; funext q
    rw [cxLayerXAction_commuting_apply hBotComm]
    have hfold_filter : ∀ l : CXLayer (RscQubit (2 * m + 1)),
        (∀ p ∈ l, p.2 ≠ q ∨ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 = false) →
        (l.filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false = false := fun l hl ↦
      foldr_xor_eq_false _ _ l fun p hp ↦
        (hl p hp).imp decide_eq_false id
    have hadd_false : ∀ b : Bool, b + false = b := fun b ↦ by cases b <;> decide
    have hfalse_add : ∀ b : Bool, false + b = b := fun b ↦ by cases b <;> decide
    have hfold_app : ∀ l₁ l₂ : CXLayer (RscQubit (2 * m + 1)),
        ((l₁ ++ l₂).filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false =
        (l₁.filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false +
        (l₂.filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false :=
      foldr_xor_append _ _
    let f : Fin (m + 1) → CXLayer (RscQubit (2 * m + 1)) := fun r' ↦
      [((⟨2 * r'.1, by omega⟩, (0 : Fin (2 * m + 2))),
        (⟨2 * r'.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))),
       ((⟨2 * r'.1, by omega⟩, (0 : Fin (2 * m + 2))),
        (⟨2 * r'.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))),
       ((⟨2 * r'.1, by omega⟩, (0 : Fin (2 * m + 2))),
        (⟨2 * r'.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))))]
    have hflat_single : ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false =
        ((f r).filter fun p ↦ decide (p.2 = q)).foldr
          (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false := by
      have hgen : ∀ l : List (Fin (m + 1)), r ∈ l → l.Nodup →
          ((l.map f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
            (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false =
          ((f r).filter fun p ↦ decide (p.2 = q)).foldr
            (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons r' rs ih =>
          intro hmem hnd; rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.flatten_cons, hfold_app]
          have hother : ∀ r'' : Fin (m + 1), r'' ≠ r → ∀ p ∈ f r'',
              p.2 ≠ q ∨ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 = false := by
            intro r'' hr'' p hp; right
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
            · rw [sqMask_apply, decide_eq_false_iff_not]; dsimp
              have : r''.1 ≠ r.1 := fun h ↦ hr'' (Fin.ext h); omega
          rcases List.mem_cons.mp hmem with rfl | htail
          · have hrest0 : ((rs.map f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
                (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false = false :=
              hfold_filter _ fun p hp ↦ by
                rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
                rw [List.mem_map] at hseg; obtain ⟨r'', hr'', rfl⟩ := hseg
                exact hother r'' (fun h ↦ hnd.1 (h ▸ hr'')) p hp
            rw [hrest0, hadd_false]
          · rw [hfold_filter _ (hother r' (fun h ↦ hnd.1 (h ▸ htail))), hfalse_add,
              ih htail hnd.2]
      rw [List.ofFn_eq_map]
      exact hgen _ (List.mem_finRange r) (List.nodup_finRange _)
    change sqMask ⟨2 * r.1, by omega⟩ 0 q +
      ((List.ofFn f).flatten.filter fun p ↦ decide (p.2 = q)).foldr
        (fun p acc ↦ sqMask ⟨2 * r.1, by omega⟩ 0 p.1 + acc) false = _
    rw [hflat_single]
    by_cases hq0 : q = (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2)))
    · subst hq0; rw [Pi.single_eq_same]
      have h0 := hfold_filter (f r) fun p hp ↦ Or.inl (by
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> intro h <;>
        · have h1 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
          have h2 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at h1 h2; omega)
      rw [h0, hadd_false, sqMask_apply]; simp
    · rw [bool_single_eq_false hq0]
      have ht1 : sqMask ⟨2 * r.1, by omega⟩ 0 (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) =
          true := by
        rw [sqMask_apply]; simp
      by_cases hq1 : q = (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      · rw [hq1]
        have hm1 : ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) : RscQubit (2 * m + 1)) =
            (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) := rfl
        have hm2 : ((⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
              RscQubit (2 * m + 1)) ≠
            (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega
        have hm3 : ((⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
              RscQubit (2 * m + 1)) ≠
            (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at this; omega
        simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false, ht1]
        rw [sqMask_apply]; simp [bool_add_self]
      · by_cases hq2 : q = (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
        · rw [hq2]
          have hm1 : ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) : RscQubit (2 * m + 1)) ≠
              (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := fun h ↦ by
            have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
            simp only [Fin.val_zero] at this; omega
          have hm2 : ((⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                RscQubit (2 * m + 1)) =
              (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := rfl
          have hm3 : ((⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                RscQubit (2 * m + 1)) ≠
              (⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := fun h ↦ by
            have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega
          simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false, ht1]
          rw [sqMask_apply]; simp [bool_add_self]
        · by_cases hq3 : q = (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2)))
          · rw [hq3]
            have hm1 : ((⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) : RscQubit (2 * m + 1)) ≠
                (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := fun h ↦ by
              have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
              simp only [Fin.val_zero] at this; omega
            have hm2 : ((⟨2 * r.1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                  RscQubit (2 * m + 1)) ≠
                (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := fun h ↦ by
              have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h; dsimp at this; omega
            have hm3 : ((⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) :
                  RscQubit (2 * m + 1)) =
                (⟨2 * r.1 + 1, by omega⟩, (⟨1, by omega⟩ : Fin (2 * m + 2))) := rfl
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false, ht1]
            rw [sqMask_apply]; simp [bool_add_self]
          · have hf0 := hfold_filter (f r) fun p hp ↦ Or.inl (by
              simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact fun h ↦ hq1 h.symm
              · exact fun h ↦ hq2 h.symm
              · exact fun h ↦ hq3 h.symm)
            rw [hf0, hadd_false, sqMask_apply, decide_eq_false_iff_not]
            rintro ⟨hx, hy⟩
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact hq0 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq2 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq1 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq3 (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have hBotZ_of_comm : ∀ b : RscQubit (2 * m + 1) → Bool,
      (∀ r : Fin (m + 1), Commute (pauliXPow (sqMask ⟨2 * r.1, by omega⟩ 0)) (pauliZPow b)) →
      cxLayerZAction (rscOddBotCX m) b =
        fun q ↦ if q.2.1 = 0 ∧ q.1.1 % 2 = 0 then false else b q := by
    intro b hcb; funext q
    by_cases hq : q.2.1 = 0 ∧ q.1.1 % 2 = 0
    · simp only [hq, and_self, ↓reduceIte]
      let r : Fin (m + 1) := ⟨q.1.1 / 2, by omega⟩
      have hqeq : ((⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) : RscQubit (2 * m + 1)) = q :=
        Prod.ext (Fin.ext (by dsimp [r]; omega)) (Fin.ext (by dsimp; omega))
      have hcomm_q : Commute (pauliXAt q) (pauliZPow (cxLayerZAction (rscOddBotCX m) b)) := by
        rw [← cxLayerMatrix_conj_pauliZPow (rscOddBotCX m) b]
        have hX : cxLayerMatrix (rscOddBotCX m) * pauliXPow (sqMask ⟨2 * r.1, by omega⟩ 0) *
            (cxLayerMatrix (rscOddBotCX m))ᴴ = pauliXAt q := by
          rw [cxLayerMatrix_conj_pauliXPow, hBotX_row0 r, hqeq, pauliXAt_eq_pauliXPow]
        rw [← hX]
        exact conj_commute (cxLayerMatrix_mem_unitaryGroup _) (hcb r)
      exact (commute_pauliXAt_pauliZPow_iff q _).mp hcomm_q
    · simp only [hq, ↓reduceIte]
      exact cxLayerZAction_apply_of_not_ctrl (fun p hp heq ↦ hq (by
        rw [rscOddBotCX, List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
        rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> (rw [← heq]; exact ⟨rfl, by dsimp; omega⟩))) b
  exact ⟨hBotX_row0, hBotZ_of_comm⟩

private theorem rscOddBot_X_fix (m : ℕ) (a : RscQubit (2 * m + 1) → Bool)
    (ha : ∀ r : Fin (m + 1), a (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) = false) :
    cxLayerXAction (rscOddBotCX m) a = a :=
  cxLayerXAction_of_ctrl_false fun p hp ↦ by
    rw [rscOddBotCX, List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
    rw [List.mem_ofFn] at hseg; obtain ⟨r, rfl⟩ := hseg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ha r

private theorem rscOddLeft_actions (m : ℕ) :
    (∀ s : Fin m,
      cxLayerZAction (rscOddLeftCX m) (sqMask 0 ⟨2 * s.1 + 1, by omega⟩) =
        Pi.single ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) true) ∧
    (cxLayerZAction (rscOddLeftCX m) (hEdgeMask 0 (Fin.last (2 * m + 1))) =
      Pi.single ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) true) ∧
    (∀ a : RscQubit (2 * m + 1) → Bool,
      (∀ s : Fin m, Commute (pauliXPow a) (pauliZPow (sqMask 0 ⟨2 * s.1 + 1, by omega⟩))) →
      Commute (pauliXPow a) (pauliZPow (hEdgeMask 0 (Fin.last (2 * m + 1)))) →
      cxLayerXAction (rscOddLeftCX m) a =
        fun q ↦ if q.1.1 = 0 ∧ q.2.1 % 2 = 1 then false else a q) := by
  have hLeftComm : IsCommutingCXLayer (rscOddLeftCX m) := by
    have hct : ∀ p ∈ rscOddLeftCX m,
        ((p.1.1.1 = 1 ∧ 1 ≤ p.1.2.1) ∨ (p.1.1.1 = 0 ∧ p.1.2.1 % 2 = 0 ∧ 2 ≤ p.1.2.1)) ∧
        (p.2.1.1 = 0 ∧ p.2.2.1 % 2 = 1) := by
      intro p hp; rw [rscOddLeftCX, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨Or.inl ⟨rfl, by dsimp; omega⟩, ⟨rfl, by dsimp; omega⟩⟩
      · rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
        rw [List.mem_ofFn] at hseg; obtain ⟨s, rfl⟩ := hseg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> refine ⟨?_, ⟨rfl, by dsimp; omega⟩⟩
        · exact Or.inl ⟨rfl, by dsimp; omega⟩
        · exact Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        · exact Or.inl ⟨rfl, by dsimp; omega⟩
    exact ⟨fun p hp h ↦ by have := hct p hp; rw [h] at this; omega,
      fun p hp q hq h ↦ by have h1 := hct p hp; have h2 := hct q hq; rw [h] at h1; omega⟩
  have hLeftZ_bulk : ∀ s : Fin m,
      cxLayerZAction (rscOddLeftCX m) (sqMask 0 ⟨2 * s.1 + 1, by omega⟩) =
        Pi.single ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) true := by
    intro s; funext q
    rw [cxLayerZAction_commuting_apply hLeftComm]
    have hfold_filter : ∀ l : CXLayer (RscQubit (2 * m + 1)),
        (∀ p ∈ l, p.1 ≠ q ∨ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 = false) →
        (l.filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false = false := fun l hl ↦
      foldr_xor_eq_false _ _ l fun p hp ↦
        (hl p hp).imp decide_eq_false id
    have hadd_false : ∀ b : Bool, b + false = b := fun b ↦ by cases b <;> decide
    have hfalse_add : ∀ b : Bool, false + b = b := fun b ↦ by cases b <;> decide
    have hfold_app : ∀ l₁ l₂ : CXLayer (RscQubit (2 * m + 1)),
        ((l₁ ++ l₂).filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false =
        (l₁.filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false +
        (l₂.filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false :=
      foldr_xor_append _ _
    let f : Fin m → CXLayer (RscQubit (2 * m + 1)) := fun s' ↦
      [(((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s'.1 + 1, by omega⟩),
        ((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 1, by omega⟩)),
       (((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 2, by omega⟩),
        ((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 1, by omega⟩)),
       (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s'.1 + 2, by omega⟩),
        ((0 : Fin (2 * m + 2)), ⟨2 * s'.1 + 1, by omega⟩))]
    have hhd0 : ([((⟨1, by omega⟩, Fin.last (2 * m + 1)),
          (0, Fin.last (2 * m + 1)))].filter fun p ↦
          decide (p.1 = q)).foldr
        (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false = false :=
      hfold_filter _ fun p hp ↦ Or.inr (by
        rw [List.mem_singleton] at hp; subst hp
        rw [sqMask_apply, decide_eq_false_iff_not]; dsimp; omega)
    have hflat_single : ((List.ofFn f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false =
        ((f s).filter fun p ↦ decide (p.1 = q)).foldr
          (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false := by
      have hgen : ∀ l : List (Fin m), s ∈ l → l.Nodup →
          ((l.map f).flatten.filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false =
          ((f s).filter fun p ↦ decide (p.1 = q)).foldr
            (fun p acc ↦ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 + acc) false := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons s' rs ih =>
          intro hmem hnd; rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.flatten_cons, hfold_app]
          have hother : ∀ s'' : Fin m, s'' ≠ s → ∀ p ∈ f s'',
              p.1 ≠ q ∨ sqMask 0 ⟨2 * s.1 + 1, by omega⟩ p.2 = false := by
            intro s'' hs'' p hp; right
            simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;>
            · rw [sqMask_apply, decide_eq_false_iff_not]; dsimp
              have : s''.1 ≠ s.1 := fun h ↦ hs'' (Fin.ext h); omega
          rcases List.mem_cons.mp hmem with rfl | htail
          · have hrest0 := hfold_filter (rs.map f).flatten fun p hp ↦ by
              rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
              rw [List.mem_map] at hseg; obtain ⟨s'', hs'', rfl⟩ := hseg
              exact hother s'' (fun h ↦ hnd.1 (h ▸ hs'')) p hp
            rw [hrest0, hadd_false]
          · rw [hfold_filter _ (hother s' (fun h ↦ hnd.1 (h ▸ htail))), hfalse_add,
              ih htail hnd.2]
      rw [List.ofFn_eq_map]
      exact hgen _ (List.mem_finRange s) (List.nodup_finRange _)
    have hsplit : rscOddLeftCX m =
        [((⟨1, by omega⟩, Fin.last (2 * m + 1)), (0, Fin.last (2 * m + 1)))] ++
          (List.ofFn f).flatten := rfl
    rw [hsplit, hfold_app, hhd0, hfalse_add, hflat_single]
    by_cases hq0 : q = ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
    · subst hq0; rw [Pi.single_eq_same]
      have h0 := hfold_filter (f s) fun p hp ↦ Or.inl (by
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> intro h <;>
        · have h1 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
          have h2 := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
          simp only [Fin.val_zero] at h1 h2; omega)
      rw [h0, hadd_false, sqMask_apply]; simp
    · rw [bool_single_eq_false hq0]
      have ht1 : sqMask 0 ⟨2 * s.1 + 1, by omega⟩
          ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) = true := by
        rw [sqMask_apply]; simp
      by_cases hq1 : q = ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩)
      · rw [hq1]
        have hm1 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) :
              RscQubit (2 * m + 1)) =
            (⟨1, by omega⟩, ⟨2 * s.1 + 1, by omega⟩) := rfl
        have hm2 : (((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) : RscQubit (2 * m + 1)) ≠
            (⟨1, by omega⟩, ⟨2 * s.1 + 1, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
          simp only [Fin.val_zero] at this; omega
        have hm3 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) :
              RscQubit (2 * m + 1)) ≠
            (⟨1, by omega⟩, ⟨2 * s.1 + 1, by omega⟩) := fun h ↦ by
          have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
        simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false, ht1]
        rw [sqMask_apply]; simp [bool_add_self]
      · by_cases hq2 : q = ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
        · rw [hq2]
          have hm1 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) :
                RscQubit (2 * m + 1)) ≠
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) := fun h ↦ by
            have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
            simp only [Fin.val_zero] at this; omega
          have hm2 : (((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) : RscQubit (2 * m + 1)) =
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) := rfl
          have hm3 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) :
                RscQubit (2 * m + 1)) ≠
              ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) := fun h ↦ by
            have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
            simp only [Fin.val_zero] at this; omega
          simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil, hadd_false, ht1]
          rw [sqMask_apply]; simp [bool_add_self]
        · by_cases hq3 : q = ((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩)
          · rw [hq3]
            have hm1 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) :
                  RscQubit (2 * m + 1)) ≠
                (⟨1, by omega⟩, ⟨2 * s.1 + 2, by omega⟩) := fun h ↦ by
              have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
            have hm2 : (((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) : RscQubit (2 * m + 1)) ≠
                (⟨1, by omega⟩, ⟨2 * s.1 + 2, by omega⟩) := fun h ↦ by
              have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
              simp only [Fin.val_zero] at this; omega
            have hm3 : (((⟨1, by omega⟩ : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) :
                  RscQubit (2 * m + 1)) =
                (⟨1, by omega⟩, ⟨2 * s.1 + 2, by omega⟩) := rfl
            simp only [f, List.filter_cons, List.filter_nil, hm1, hm2, hm3, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.foldr_cons, List.foldr_nil,
              hadd_false, ht1]
            rw [sqMask_apply]; simp [bool_add_self]
          · have hf0 := hfold_filter (f s) fun p hp ↦ Or.inl (by
              simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl
              · exact fun h ↦ hq1 h.symm
              · exact fun h ↦ hq2 h.symm
              · exact fun h ↦ hq3 h.symm)
            rw [hf0, hadd_false, sqMask_apply, decide_eq_false_iff_not]
            rintro ⟨hx, hy⟩
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact hq0 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq2 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq1 (Prod.ext (Fin.ext hx) (Fin.ext hy))
            · exact hq3 (Prod.ext (Fin.ext hx) (Fin.ext hy))
  have hLeftZ_top :
      cxLayerZAction (rscOddLeftCX m) (hEdgeMask 0 (Fin.last (2 * m + 1))) =
        Pi.single ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) true := by
    have hne10 : ((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1)) ≠
        ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) := fun h ↦ by
      have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
      simp only [Fin.val_zero] at this; omega
    rw [rscOddLeftCX, cxLayerZAction_cons, dite_eq_left hne10]
    have hstep : cxPerm ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1))
        ((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1)) hne10.symm
        (hEdgeMask 0 (Fin.last (2 * m + 1))) =
        Pi.single ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) true := by
      funext q; rw [cxPerm_apply]
      by_cases hq1 : q = ((⟨1, by omega⟩ : Fin (2 * m + 2)), Fin.last (2 * m + 1))
      · rw [hq1, Function.update_self, bool_single_eq_false hne10]
        rw [hEdgeMask_apply, hEdgeMask_apply]; simp
      · rw [Function.update_of_ne hq1]
        by_cases hq0 : q = ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1))
        · rw [hq0, Pi.single_eq_same, hEdgeMask_apply]; simp
        · rw [bool_single_eq_false hq0, hEdgeMask_apply, decide_eq_false_iff_not]
          rintro ⟨hx, hy⟩; rcases hx with hx | hx
          · exact hq0 (Prod.ext (Fin.ext hx) hy)
          · exact hq1 (Prod.ext (Fin.ext hx) hy)
    rw [hstep]
    refine cxLayerZAction_of_tgt_false fun p hp ↦ bool_single_eq_false fun heq ↦ ?_
    rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
    rw [List.mem_ofFn] at hseg; obtain ⟨s, rfl⟩ := hseg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
    · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) heq; dsimp at this; omega
  have hLeftX_of_comm : ∀ a : RscQubit (2 * m + 1) → Bool,
      (∀ s : Fin m, Commute (pauliXPow a) (pauliZPow (sqMask 0 ⟨2 * s.1 + 1, by omega⟩))) →
      Commute (pauliXPow a) (pauliZPow (hEdgeMask 0 (Fin.last (2 * m + 1)))) →
      cxLayerXAction (rscOddLeftCX m) a =
        fun q ↦ if q.1.1 = 0 ∧ q.2.1 % 2 = 1 then false else a q := by
    intro a hcs hct; funext q
    by_cases hq : q.1.1 = 0 ∧ q.2.1 % 2 = 1
    · simp only [hq, and_self, ↓reduceIte]
      have hcomm_q : Commute (pauliXPow (cxLayerXAction (rscOddLeftCX m) a)) (pauliZAt q) := by
        rw [← cxLayerMatrix_conj_pauliXPow (rscOddLeftCX m) a]
        by_cases htop : q.2.1 = 2 * m + 1
        · have hqeq : ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) = q :=
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          have hZ : cxLayerMatrix (rscOddLeftCX m) *
              pauliZPow (hEdgeMask 0 (Fin.last (2 * m + 1))) *
              (cxLayerMatrix (rscOddLeftCX m))ᴴ = pauliZAt q := by
            rw [cxLayerMatrix_conj_pauliZPow, hLeftZ_top, hqeq, pauliZAt_eq_pauliZPow]
          rw [← hZ]; exact conj_commute (cxLayerMatrix_mem_unitaryGroup _) hct
        · let s : Fin m := ⟨(q.2.1 - 1) / 2, by omega⟩
          have hqeq : ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) = q :=
            Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp [s]; omega))
          have hZ : cxLayerMatrix (rscOddLeftCX m) * pauliZPow (sqMask 0 ⟨2 * s.1 + 1, by omega⟩) *
              (cxLayerMatrix (rscOddLeftCX m))ᴴ = pauliZAt q := by
            rw [cxLayerMatrix_conj_pauliZPow, hLeftZ_bulk s, hqeq, pauliZAt_eq_pauliZPow]
          rw [← hZ]; exact conj_commute (cxLayerMatrix_mem_unitaryGroup _) (hcs s)
      exact (commute_pauliXPow_pauliZAt_iff _ q).mp hcomm_q
    · simp only [hq, ↓reduceIte]
      exact cxLayerXAction_apply_of_not_tgt (fun p hp heq ↦ hq (by
        rw [rscOddLeftCX, List.mem_cons] at hp
        rcases hp with rfl | hp
        · rw [← heq]; exact ⟨rfl, by dsimp; omega⟩
        · rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
          rw [List.mem_ofFn] at hseg; obtain ⟨s, rfl⟩ := hseg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> (rw [← heq]; exact ⟨rfl, by dsimp; omega⟩))) a
  exact ⟨hLeftZ_bulk, hLeftZ_top, hLeftX_of_comm⟩

private theorem rscOddLeft_Z_fix (m : ℕ) (b : RscQubit (2 * m + 1) → Bool)
    (hb : ∀ q : RscQubit (2 * m + 1), q.1.1 = 0 → q.2.1 % 2 = 1 → b q = false) :
    cxLayerZAction (rscOddLeftCX m) b = b :=
  cxLayerZAction_of_tgt_false fun p hp ↦ by
    rw [rscOddLeftCX, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hb _ rfl (by dsimp; omega)
    · rw [List.mem_flatten] at hp; obtain ⟨seg, hseg, hp⟩ := hp
      rw [List.mem_ofFn] at hseg; obtain ⟨s, rfl⟩ := hseg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact hb _ rfl (by dsimp; omega)

private theorem rscOddStage12_X (m : ℕ) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    U12 * rscXHam (2 * m + 1) * U12ᴴ =
      -(∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) +
        ∑ s : Fin m,
          pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) *
            embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 ⟨2 * s.1 + 1, by omega⟩)) +
        (embedMatrix (rscOddShift m) (-rscXHam (2 * m)) -
          ∑ y ∈ rscLeftXIdx (2 * m),
            embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 y)))) := by
  intro U12
  obtain ⟨hBotX_row0, _⟩ := rscOddBot_actions m
  obtain ⟨_, _, hLeftX_of_comm⟩ := rscOddLeft_actions m
  have hcomm := rsc_stabilizers_commute (2 * m + 1)
  rw [rscXHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  congr 1
  have hBulkSplit : rscBulkXIdx (2 * m + 1) =
      ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ p.2.1 = 0) ∪
      (((rscBulkXIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1) ∪
       ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases hy : p.2.1 = 0
      · exact Or.inl ⟨h, hy⟩
      · by_cases hx : p.1.1 = 0
        · exact Or.inr (Or.inl ⟨h, hx, by omega⟩)
        · exact Or.inr (Or.inr ⟨h, by omega, by omega⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ p.2.1 = 0)
      (((rscBulkXIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1) ∪
       ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1)
      ((rscBulkXIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hBulkSplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have hB_row0 : ∑ p ∈ (rscBulkXIdx (2 * m + 1)).filter (fun p ↦ p.2.1 = 0),
      U12 * pauliXPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) := by
    refine Finset.sum_bij (fun p _ ↦ (⟨p.1.1 / 2, by have := p.1.2; omega⟩ : Fin (m + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨h1, hy1⟩ := Finset.mem_filter.mp hp₁; have ⟨h2, hy2⟩ := Finset.mem_filter.mp hp₂
        have hp1 := mem_rscBulkXIdx.mp h1; have hp2 := mem_rscBulkXIdx.mp h2
        have hv := congr_arg Fin.val h; dsimp at hv; ext <;> omega)
      (fun r _ ↦ ⟨(⟨2 * r.1, by omega⟩, 0),
        Finset.mem_filter.mpr ⟨mem_rscBulkXIdx.mpr (by dsimp; omega), rfl⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hy1⟩ := Finset.mem_filter.mp hp; have hp1 := mem_rscBulkXIdx.mp h1
    have hpeq : p = (⟨2 * (p.1.1 / 2), by omega⟩, 0) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hy1)
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append]
    conv_lhs => rw [hpeq]
    rw [hBotX_row0 ⟨p.1.1 / 2, by have := p.1.2; omega⟩,
      cxLayerXAction_of_ctrl_false fun q hq ↦ bool_single_eq_false fun h ↦ by
        rw [rscOddLeftCX, List.mem_cons] at hq
        rcases hq with rfl | hq
        · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega
        · rw [List.mem_flatten] at hq; obtain ⟨seg, hseg, hq⟩ := hq
          rw [List.mem_ofFn] at hseg; obtain ⟨s, rfl⟩ := hseg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;>
          · have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h; dsimp at this; omega,
      pauliXAt_eq_pauliXPow]
  have hL_edge : ∑ y ∈ rscLeftXIdx (2 * m + 1),
      U12 * pauliXPow (vEdgeMask 0 y) * U12ᴴ =
      ∑ s : Fin m, pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) := by
    refine Finset.sum_bij
      (fun y hy ↦ (⟨y.1 / 2, by have := mem_rscLeftXIdx.mp hy; have := y.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ h ↦ by
        have h1 := mem_rscLeftXIdx.mp hy₁; have h2 := mem_rscLeftXIdx.mp hy₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun s _ ↦ ⟨⟨2 * s.1 + 1, by omega⟩, mem_rscLeftXIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun y hy ↦ ?_)
    have hodd := mem_rscLeftXIdx.mp hy
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append,
      rscOddBot_X_fix m _ (fun r ↦ by
        rw [vEdgeMask_apply, decide_eq_false_iff_not]; dsimp; omega),
      hLeftX_of_comm _
        (fun s ↦ hcomm.2.2.2.1 y hy (0, ⟨2 * s.1 + 1, by omega⟩)
          (mem_rscBulkZIdx.mpr (by dsimp; omega)))
        (hcomm.2.2.2.2.2.2.1 y hy 0 (mem_rscTopZIdx.mpr (by dsimp; omega))),
      pauliXAt_eq_pauliXPow]
    congr 1; funext q
    by_cases hq : q = ((0 : Fin (2 * m + 2)), ⟨2 * (y.1 / 2) + 2, by omega⟩)
    · rw [hq, Pi.single_eq_same]
      have hnot : ¬ ((0 : Fin (2 * m + 2)).1 = 0 ∧ (2 * (y.1 / 2) + 2) % 2 = 1) := by dsimp; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), vEdgeMask_apply]; simp; omega
    · rw [bool_single_eq_false hq]
      by_cases hc : q.1.1 = 0 ∧ q.2.1 % 2 = 1
      · simp [hc]
      · simp only [hc, ↓reduceIte, vEdgeMask_apply, decide_eq_false_iff_not]
        rintro ⟨hx0, hy2⟩; apply hq; ext
        · exact congr_arg Fin.val hx0
        · have : q.1.1 = 0 := congr_arg Fin.val hx0; dsimp; omega
  have hB_col0 : ∑ p ∈ (rscBulkXIdx (2 * m + 1)).filter (fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1),
      U12 * pauliXPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ s : Fin m,
        pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) *
          embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 ⟨2 * s.1 + 1, by omega⟩)) := by
    refine Finset.sum_bij (fun p hp ↦ (⟨(p.2.1 - 2) / 2, by
        have ⟨h1, hx0, hy1⟩ := Finset.mem_filter.mp hp; have := mem_rscBulkXIdx.mp h1
        have := p.2.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨h1, hx1, hy1⟩ := Finset.mem_filter.mp hp₁
        have ⟨h2, hx2, hy2⟩ := Finset.mem_filter.mp hp₂
        have hp1 := mem_rscBulkXIdx.mp h1; have hp2 := mem_rscBulkXIdx.mp h2
        have hv := congr_arg Fin.val h; dsimp at hv; ext <;> omega)
      (fun s _ ↦ ⟨(0, ⟨2 * s.1 + 2, by omega⟩),
        Finset.mem_filter.mpr ⟨mem_rscBulkXIdx.mpr (by dsimp; omega), rfl, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hx0, hy1⟩ := Finset.mem_filter.mp hp; have hp1 := mem_rscBulkXIdx.mp h1
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append,
      rscOddBot_X_fix m _ (fun r ↦ by
        rw [sqMask_apply, decide_eq_false_iff_not]; dsimp; omega),
      hLeftX_of_comm _
        (fun s ↦ hcomm.1 p h1 (0, ⟨2 * s.1 + 1, by omega⟩)
          (mem_rscBulkZIdx.mpr (by dsimp; omega)))
        (hcomm.2.2.1 p h1 0 (mem_rscTopZIdx.mpr (by dsimp; omega))),
      pauliXAt_eq_pauliXPow, embedMatrix_pauliXPow, pauliXPow_mul]
    congr 1; funext q
    let s0 : Fin m := ⟨(p.2.1 - 2) / 2, by have := p.2.2; omega⟩
    have hp2eq : 2 * s0.1 + 2 = p.2.1 := by dsimp [s0]; omega
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [Pi.add_apply, liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').1.1 = 0 ∧ (rscOddShift m q').2.1 % 2 = 1) := by
        simp only [rscOddShift_apply]; omega
      have hne0 : rscOddShift m q' ≠ ((0 : Fin (2 * m + 2)), ⟨2 * s0.1 + 2, by omega⟩) :=
        fun h ↦ by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.1.1) h
                   simp only [rscOddShift_apply, Fin.val_zero] at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), bool_single_eq_false hne0]
      change sqMask p.1 p.2 (rscOddShift m q') =
        (false ^^ vEdgeMask 0 ⟨2 * s0.1 + 1, by omega⟩ q')
      rw [Bool.false_xor, sqMask_apply, vEdgeMask_apply]
      simp only [rscOddShift_apply, Fin.ext_iff, Fin.val_zero]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [Pi.add_apply, liftMask_apply_not_range _ _ hex]
      change (if q.1.1 = 0 ∧ q.2.1 % 2 = 1 then false else sqMask p.1 p.2 q) =
        ((Pi.single ((0 : Fin (2 * m + 2)), ⟨2 * s0.1 + 2, by omega⟩) true :
          RscQubit (2 * m + 1) → Bool) q ^^ false)
      rw [Bool.xor_false]
      by_cases hq0 : q = ((0 : Fin (2 * m + 2)), ⟨2 * s0.1 + 2, by omega⟩)
      · rw [hq0, Pi.single_eq_same]
        have hnot1 : ¬ ((0 : Fin (2 * m + 2)).1 = 0 ∧ (2 * s0.1 + 2) % 2 = 1) := by dsimp; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), sqMask_apply]
        simp [hx0, hp2eq]
      · rw [bool_single_eq_false hq0]
        by_cases hc : q.1.1 = 0 ∧ q.2.1 % 2 = 1
        · simp [hc]
        · simp only [hc, ↓reduceIte, sqMask_apply, decide_eq_false_iff_not]
          rintro ⟨hx, hy⟩
          have hq10 : q.1.1 = 0 := by
            by_contra hne
            have hq2pos : 1 ≤ q.2.1 := by omega
            exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
              (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
                (Fin.ext (by simp only [rscOddShift_apply]; omega)))
          exact hq0 (Prod.ext (Fin.ext hq10) (Fin.ext (by dsimp; omega)))
  have hB_inner : ∑ p ∈ (rscBulkXIdx (2 * m + 1)).filter (fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1),
      U12 * pauliXPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ p ∈ rscBulkXIdx (2 * m), embedMatrix (rscOddShift m) (pauliXPow (sqMask p.1 p.2)) := by
    refine Finset.sum_bij
      (fun p hp ↦ (⟨p.1.1 - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
        ⟨p.2.1 - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩))
      (fun p hp ↦ mem_rscBulkXIdx.mpr (by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hp; have := mem_rscBulkXIdx.mp h1; dsimp; omega))
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨_, hx1, hy1⟩ := Finset.mem_filter.mp hp₁
        have ⟨_, hx2, hy2⟩ := Finset.mem_filter.mp hp₂
        have h1 := congr_arg (fun z : Fin (2 * m) × Fin (2 * m) ↦ z.1.1) h
        have h2 := congr_arg (fun z : Fin (2 * m) × Fin (2 * m) ↦ z.2.1) h
        dsimp at h1 h2; ext <;> omega)
      (fun p hp ↦ ⟨(⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩),
        Finset.mem_filter.mpr
          ⟨mem_rscBulkXIdx.mpr (by have := mem_rscBulkXIdx.mp hp; dsimp; omega),
          by dsimp; omega, by dsimp; omega⟩,
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hx1, hy1⟩ := Finset.mem_filter.mp hp
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append,
      rscOddBot_X_fix m _ (fun r ↦ by
        rw [sqMask_apply, decide_eq_false_iff_not]; dsimp; omega),
      hLeftX_of_comm _
        (fun s ↦ hcomm.1 p h1 (0, ⟨2 * s.1 + 1, by omega⟩)
          (mem_rscBulkZIdx.mpr (by dsimp; omega)))
        (hcomm.2.2.1 p h1 0 (mem_rscTopZIdx.mpr (by dsimp; omega))),
      embedMatrix_pauliXPow]
    congr 1; funext q
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').1.1 = 0 ∧ (rscOddShift m q').2.1 % 2 = 1) := by
        simp only [rscOddShift_apply]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), sqMask_apply, sqMask_apply]
      simp only [rscOddShift_apply]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [liftMask_apply_not_range _ _ hex]
      split_ifs with hc
      · rfl
      · rw [sqMask_apply, decide_eq_false_iff_not]; rintro ⟨hx, hy⟩
        exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
          (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
            (Fin.ext (by simp only [rscOddShift_apply]; omega)))
  have hR_inner : ∑ y ∈ rscRightXIdx (2 * m + 1),
      U12 * pauliXPow (vEdgeMask (Fin.last (2 * m + 1)) y) * U12ᴴ =
      ∑ y ∈ rscRightXIdx (2 * m),
        embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask (Fin.last (2 * m)) y)) := by
    refine Finset.sum_bij
      (fun y hy ↦
        (⟨y.1 - 1, by have := mem_rscRightXIdx.mp hy; have := y.2; omega⟩ : Fin (2 * m)))
      (fun y hy ↦ mem_rscRightXIdx.mpr (by have := mem_rscRightXIdx.mp hy; dsimp; omega))
      (fun y₁ hy₁ y₂ hy₂ h ↦ by
        have h1 := mem_rscRightXIdx.mp hy₁; have h2 := mem_rscRightXIdx.mp hy₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun y hy ↦ ⟨⟨y.1 + 1, by omega⟩,
        mem_rscRightXIdx.mpr (by have := mem_rscRightXIdx.mp hy; dsimp; omega),
        Fin.ext (by dsimp only; omega)⟩)
      (fun y hy ↦ ?_)
    have hodd : y.1 % 2 = 1 := by have := mem_rscRightXIdx.mp hy; omega
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append,
      rscOddBot_X_fix m _ (fun r ↦ by
        rw [vEdgeMask_apply, decide_eq_false_iff_not]; dsimp; omega),
      hLeftX_of_comm _
        (fun s ↦ hcomm.2.2.2.2.1 y hy (0, ⟨2 * s.1 + 1, by omega⟩)
          (mem_rscBulkZIdx.mpr (by dsimp; omega)))
        (hcomm.2.2.2.2.2.2.2.2 y hy 0 (mem_rscTopZIdx.mpr (by dsimp; omega))),
      embedMatrix_pauliXPow]
    congr 1; funext q
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').1.1 = 0 ∧ (rscOddShift m q').2.1 % 2 = 1) := by
        simp only [rscOddShift_apply]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), vEdgeMask_apply, vEdgeMask_apply]
      simp only [rscOddShift_apply, Fin.ext_iff, Fin.val_last]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [liftMask_apply_not_range _ _ hex]
      split_ifs with hc
      · rfl
      · rw [vEdgeMask_apply, decide_eq_false_iff_not]; rintro ⟨hx, hy'⟩
        have hqx : q.1.1 = 2 * m + 1 := congr_arg Fin.val hx
        exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
          (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
            (Fin.ext (by simp only [rscOddShift_apply]; omega)))
  have hinnerX_id :
      ∑ p ∈ rscBulkXIdx (2 * m), embedMatrix (rscOddShift m) (pauliXPow (sqMask p.1 p.2)) +
      ∑ y ∈ rscRightXIdx (2 * m),
        embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask (Fin.last (2 * m)) y)) =
      embedMatrix (rscOddShift m) (-rscXHam (2 * m)) -
        ∑ y ∈ rscLeftXIdx (2 * m), embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 y)) := by
    rw [rscXHam_eq, neg_neg, embedMatrix_add, embedMatrix_add, embedMatrix_sum, embedMatrix_sum,
      embedMatrix_sum]
    have hsub : ∀ {G : Type} [AddCommGroup G] (a b c : G), a + c = a + b + c - b := by
      intros; abel
    exact hsub _ _ _
  rw [hB_row0, hL_edge, hB_col0, hB_inner, hR_inner, ← hinnerX_id]
  have hrearr : ∀ {G : Type} [AddCommGroup G] (a b c d e : G),
      a + (c + d) + b + e = a + b + c + (d + e) := by intros; abel
  exact hrearr _ _ _ _ _

private theorem rscOddStage12_Z (m : ℕ) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    U12 * rscZHam (2 * m + 1) * U12ᴴ =
      -(∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) +
        pauliZAt ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) +
        ∑ r : Fin m,
          pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) *
            embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask ⟨2 * r.1, by omega⟩ 0)) +
        (embedMatrix (rscOddShift m) (-rscZHam (2 * m)) -
          ∑ x ∈ rscBotZIdx (2 * m),
            embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x 0)))) := by
  intro U12
  obtain ⟨_, hBotZ_of_comm⟩ := rscOddBot_actions m
  obtain ⟨hLeftZ_bulk, hLeftZ_top, _⟩ := rscOddLeft_actions m
  have hcomm := rsc_stabilizers_commute (2 * m + 1)
  rw [rscZHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_add, cxLayerMatrix_conj_add,
    cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum, cxLayerMatrix_conj_sum]
  congr 1
  have hBulkSplit : rscBulkZIdx (2 * m + 1) =
      ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ p.2.1 = 0) ∪
      (((rscBulkZIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1) ∪
       ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases hy : p.2.1 = 0
      · exact Or.inl ⟨h, hy⟩
      · by_cases hx : p.1.1 = 0
        · exact Or.inr (Or.inl ⟨h, hx, by omega⟩)
        · exact Or.inr (Or.inr ⟨h, by omega, by omega⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ p.2.1 = 0)
      (((rscBulkZIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1) ∪
       ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1)
      ((rscBulkZIdx (2 * m + 1)).filter fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hTopSplit : rscTopZIdx (2 * m + 1) = {0} ∪ (rscTopZIdx (2 * m + 1)).erase 0 := by
    rw [Finset.singleton_union,
      Finset.insert_erase (mem_rscTopZIdx.mpr (by simp only [Fin.val_zero]; omega))]
  rw [hBulkSplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hTopSplit,
    Finset.sum_union (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)),
    Finset.sum_singleton]
  have hBot_edge : ∑ x ∈ rscBotZIdx (2 * m + 1),
      U12 * pauliZPow (hEdgeMask x 0) * U12ᴴ =
      ∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.1 / 2, by have := x.2; omega⟩ : Fin (m + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 := mem_rscBotZIdx.mp hx₁; have h2 := mem_rscBotZIdx.mp hx₂
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun r _ ↦ ⟨⟨2 * r.1, by omega⟩, mem_rscBotZIdx.mpr (by dsimp; omega),
        Fin.ext (by dsimp; omega)⟩)
      (fun x hx ↦ ?_)
    have hxev := mem_rscBotZIdx.mp hx
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      hBotZ_of_comm _ (fun r ↦ hcomm.2.1 (⟨2 * r.1, by omega⟩, 0)
        (mem_rscBulkXIdx.mpr (by dsimp; omega)) x hx),
      rscOddLeft_Z_fix m _ (fun q hq1 hq2 ↦ by
        have hnot : ¬ (q.2.1 = 0 ∧ q.1.1 % 2 = 0) := by omega
        simp only [hnot, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]
        rintro ⟨_, hy0⟩; have := congr_arg Fin.val hy0; dsimp at this; omega),
      pauliZAt_eq_pauliZPow]
    congr 1; funext q
    by_cases hq : q = (⟨2 * (x.1 / 2) + 1, by omega⟩, (0 : Fin (2 * m + 2)))
    · rw [hq, Pi.single_eq_same]
      have hnot : ¬ ((0 : Fin (2 * m + 2)).1 = 0 ∧ (2 * (x.1 / 2) + 1) % 2 = 0) := by dsimp; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hEdgeMask_apply]; simp; omega
    · rw [bool_single_eq_false hq]
      by_cases hc : q.2.1 = 0 ∧ q.1.1 % 2 = 0
      · simp [hc]
      · simp only [hc, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]
        rintro ⟨hx', hy0⟩; apply hq; ext
        · have : q.2.1 = 0 := congr_arg Fin.val hy0; dsimp; omega
        · exact congr_arg Fin.val hy0
  have hB_row0 : ∑ p ∈ (rscBulkZIdx (2 * m + 1)).filter (fun p ↦ p.2.1 = 0),
      U12 * pauliZPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ r : Fin m,
        pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) *
          embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask ⟨2 * r.1, by omega⟩ 0)) := by
    refine Finset.sum_bij (fun p hp ↦ (⟨p.1.1 / 2, by
        have ⟨h1, hy0⟩ := Finset.mem_filter.mp hp; have := mem_rscBulkZIdx.mp h1
        have := p.1.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨h1, hy1⟩ := Finset.mem_filter.mp hp₁; have ⟨h2, hy2⟩ := Finset.mem_filter.mp hp₂
        have hp1 := mem_rscBulkZIdx.mp h1; have hp2 := mem_rscBulkZIdx.mp h2
        have hv := congr_arg Fin.val h; dsimp at hv; ext <;> omega)
      (fun r _ ↦ ⟨(⟨2 * r.1 + 1, by omega⟩, 0),
        Finset.mem_filter.mpr ⟨mem_rscBulkZIdx.mpr (by dsimp; omega), rfl⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hy0⟩ := Finset.mem_filter.mp hp; have hp1 := mem_rscBulkZIdx.mp h1
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      hBotZ_of_comm _ (fun r ↦ hcomm.1 (⟨2 * r.1, by omega⟩, 0)
        (mem_rscBulkXIdx.mpr (by dsimp; omega)) p h1),
      rscOddLeft_Z_fix m _ (fun q hq1 hq2 ↦ by
        have hnot : ¬ (q.2.1 = 0 ∧ q.1.1 % 2 = 0) := by omega
        simp only [hnot, ↓reduceIte, sqMask_apply, decide_eq_false_iff_not]; omega),
      pauliZAt_eq_pauliZPow, embedMatrix_pauliZPow, pauliZPow_mul]
    congr 1; funext q
    let r0 : Fin m := ⟨p.1.1 / 2, by have := p.1.2; omega⟩
    have hp1eq : 2 * r0.1 + 1 = p.1.1 := by dsimp [r0]; omega
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [Pi.add_apply, liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').2.1 = 0 ∧ (rscOddShift m q').1.1 % 2 = 0) := by
        simp only [rscOddShift_apply]; omega
      have hne0 : rscOddShift m q' ≠ (⟨2 * r0.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) :=
        fun h ↦ by have := congr_arg (fun z : RscQubit (2 * m + 1) ↦ z.2.1) h
                   simp only [rscOddShift_apply, Fin.val_zero] at this; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), bool_single_eq_false hne0]
      change sqMask p.1 p.2 (rscOddShift m q') = (false ^^ hEdgeMask ⟨2 * r0.1, by omega⟩ 0 q')
      rw [Bool.false_xor, sqMask_apply, hEdgeMask_apply]
      simp only [rscOddShift_apply, Fin.ext_iff, Fin.val_zero]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [Pi.add_apply, liftMask_apply_not_range _ _ hex]
      change (if q.2.1 = 0 ∧ q.1.1 % 2 = 0 then false else sqMask p.1 p.2 q) =
        ((Pi.single (⟨2 * r0.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) true :
          RscQubit (2 * m + 1) → Bool) q ^^ false)
      rw [Bool.xor_false]
      by_cases hq0 : q = (⟨2 * r0.1 + 1, by omega⟩, (0 : Fin (2 * m + 2)))
      · rw [hq0, Pi.single_eq_same]
        have hnot1 : ¬ ((0 : Fin (2 * m + 2)).1 = 0 ∧ (2 * r0.1 + 1) % 2 = 0) := by dsimp; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), sqMask_apply]
        simp [hy0, hp1eq]
      · rw [bool_single_eq_false hq0]
        by_cases hc : q.2.1 = 0 ∧ q.1.1 % 2 = 0
        · simp [hc]
        · simp only [hc, ↓reduceIte, sqMask_apply, decide_eq_false_iff_not]
          rintro ⟨hx, hy⟩
          have hq20 : q.2.1 = 0 := by
            by_contra hne
            have hq1pos : 1 ≤ q.1.1 := by omega
            exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
              (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
                (Fin.ext (by simp only [rscOddShift_apply]; omega)))
          exact hq0 (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hq20))
  have hB_col0 : ∑ p ∈ (rscBulkZIdx (2 * m + 1)).filter (fun p ↦ p.1.1 = 0 ∧ 1 ≤ p.2.1),
      U12 * pauliZPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ s : Fin m, pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) := by
    refine Finset.sum_bij (fun p hp ↦ (⟨p.2.1 / 2, by
        have ⟨h1, hx0, hy1⟩ := Finset.mem_filter.mp hp; have := mem_rscBulkZIdx.mp h1
        have := p.2.2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨h1, hx1, hy1⟩ := Finset.mem_filter.mp hp₁
        have ⟨h2, hx2, hy2⟩ := Finset.mem_filter.mp hp₂
        have hp1 := mem_rscBulkZIdx.mp h1; have hp2 := mem_rscBulkZIdx.mp h2
        have hv := congr_arg Fin.val h; dsimp at hv; ext <;> omega)
      (fun s _ ↦ ⟨(0, ⟨2 * s.1 + 1, by omega⟩),
        Finset.mem_filter.mpr ⟨mem_rscBulkZIdx.mpr (by dsimp; omega), rfl, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hx0, hy1⟩ := Finset.mem_filter.mp hp; have hp1 := mem_rscBulkZIdx.mp h1
    have hpeq : p = (0, ⟨2 * (p.2.1 / 2) + 1, by omega⟩) :=
      Prod.ext (Fin.ext hx0) (Fin.ext (by dsimp; omega))
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append]
    conv_lhs => rw [hpeq]
    have h1fix : cxLayerZAction (rscOddBotCX m) (sqMask 0 ⟨2 * (p.2.1 / 2) + 1, by omega⟩) =
        sqMask 0 ⟨2 * (p.2.1 / 2) + 1, by omega⟩ := by
      rw [hBotZ_of_comm (sqMask 0 ⟨2 * (p.2.1 / 2) + 1, by omega⟩)
        (fun r ↦ hcomm.1 (⟨2 * r.1, by omega⟩, 0) (mem_rscBulkXIdx.mpr (by dsimp; omega))
          (0, ⟨2 * (p.2.1 / 2) + 1, by omega⟩)
          (mem_rscBulkZIdx.mpr (by simp only [Fin.val_zero]; omega)))]
      funext q; split_ifs with hc
      · rw [sqMask_apply]; symm; rw [decide_eq_false_iff_not]; dsimp only; omega
      · rfl
    rw [h1fix, hLeftZ_bulk ⟨p.2.1 / 2, by have := p.2.2; omega⟩, pauliZAt_eq_pauliZPow]
  have hTop0 : U12 * pauliZPow (hEdgeMask 0 (Fin.last (2 * m + 1))) * U12ᴴ =
      pauliZAt ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) := by
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append]
    have h1fix : cxLayerZAction (rscOddBotCX m) (hEdgeMask 0 (Fin.last (2 * m + 1))) =
        hEdgeMask 0 (Fin.last (2 * m + 1)) := by
      rw [hBotZ_of_comm (hEdgeMask 0 (Fin.last (2 * m + 1))) (fun r ↦ hcomm.2.2.1
        (⟨2 * r.1, by omega⟩, 0) (mem_rscBulkXIdx.mpr (by dsimp; omega)) 0
        (mem_rscTopZIdx.mpr (by simp only [Fin.val_zero]; omega)))]
      funext q; split_ifs with hc
      · rw [hEdgeMask_apply]; symm; rw [decide_eq_false_iff_not]; rintro ⟨_, hy⟩
        have := congr_arg Fin.val hy; simp only [Fin.val_last] at this; omega
      · rfl
    rw [h1fix, hLeftZ_top, pauliZAt_eq_pauliZPow]
  have hB_inner : ∑ p ∈ (rscBulkZIdx (2 * m + 1)).filter (fun p ↦ 1 ≤ p.1.1 ∧ 1 ≤ p.2.1),
      U12 * pauliZPow (sqMask p.1 p.2) * U12ᴴ =
      ∑ p ∈ rscBulkZIdx (2 * m), embedMatrix (rscOddShift m) (pauliZPow (sqMask p.1 p.2)) := by
    refine Finset.sum_bij
      (fun p hp ↦ (⟨p.1.1 - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
        ⟨p.2.1 - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩))
      (fun p hp ↦ mem_rscBulkZIdx.mpr (by
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hp; have := mem_rscBulkZIdx.mp h1; dsimp; omega))
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have ⟨_, hx1, hy1⟩ := Finset.mem_filter.mp hp₁
        have ⟨_, hx2, hy2⟩ := Finset.mem_filter.mp hp₂
        have h1 := congr_arg (fun z : Fin (2 * m) × Fin (2 * m) ↦ z.1.1) h
        have h2 := congr_arg (fun z : Fin (2 * m) × Fin (2 * m) ↦ z.2.1) h
        dsimp at h1 h2; ext <;> omega)
      (fun p hp ↦ ⟨(⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩),
        Finset.mem_filter.mpr
          ⟨mem_rscBulkZIdx.mpr (by have := mem_rscBulkZIdx.mp hp; dsimp; omega),
          by dsimp; omega, by dsimp; omega⟩,
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))⟩)
      (fun p hp ↦ ?_)
    have ⟨h1, hx1, hy1⟩ := Finset.mem_filter.mp hp
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      hBotZ_of_comm _ (fun r ↦ hcomm.1 (⟨2 * r.1, by omega⟩, 0)
        (mem_rscBulkXIdx.mpr (by dsimp; omega)) p h1),
      rscOddLeft_Z_fix m _ (fun q hq1 hq2 ↦ by
        have hnot : ¬ (q.2.1 = 0 ∧ q.1.1 % 2 = 0) := by omega
        simp only [hnot, ↓reduceIte, sqMask_apply, decide_eq_false_iff_not]; omega),
      embedMatrix_pauliZPow]
    congr 1; funext q
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').2.1 = 0 ∧ (rscOddShift m q').1.1 % 2 = 0) := by
        simp only [rscOddShift_apply]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), sqMask_apply, sqMask_apply]
      simp only [rscOddShift_apply]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [liftMask_apply_not_range _ _ hex]
      split_ifs with hc
      · rfl
      · rw [sqMask_apply, decide_eq_false_iff_not]; rintro ⟨hx, hy⟩
        exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
          (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
            (Fin.ext (by simp only [rscOddShift_apply]; omega)))
  have hT_inner : ∑ x ∈ (rscTopZIdx (2 * m + 1)).erase 0,
      U12 * pauliZPow (hEdgeMask x (Fin.last (2 * m + 1))) * U12ᴴ =
      ∑ x ∈ rscTopZIdx (2 * m),
        embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x (Fin.last (2 * m)))) := by
    refine Finset.sum_bij
      (fun x hx ↦ (⟨x.1 - 1, by
        have ⟨hne, hmem⟩ := Finset.mem_erase.mp hx; have := x.2
        have : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega⟩ : Fin (2 * m)))
      (fun x hx ↦ mem_rscTopZIdx.mpr (by
        have ⟨hne, hmem⟩ := Finset.mem_erase.mp hx; have := mem_rscTopZIdx.mp hmem
        have : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h); dsimp; omega))
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        have h1 : x₁.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx₁).1 (Fin.ext h0)
        have h2 : x₂.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx₂).1 (Fin.ext h0)
        have hv := congr_arg Fin.val h; dsimp at hv; ext; omega)
      (fun x hx ↦ ⟨⟨x.1 + 1, by omega⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
          mem_rscTopZIdx.mpr (by have := mem_rscTopZIdx.mp hx; dsimp; omega)⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun x hx ↦ ?_)
    have ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    have hxpos : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
    rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
      hBotZ_of_comm _ (fun r ↦ hcomm.2.2.1 (⟨2 * r.1, by omega⟩, 0)
        (mem_rscBulkXIdx.mpr (by dsimp; omega)) x hmem),
      rscOddLeft_Z_fix m _ (fun q hq1 hq2 ↦ by
        have hnot : ¬ (q.2.1 = 0 ∧ q.1.1 % 2 = 0) := by omega
        simp only [hnot, ↓reduceIte, hEdgeMask_apply, decide_eq_false_iff_not]; omega),
      embedMatrix_pauliZPow]
    congr 1; funext q
    by_cases hex : ∃ q' : RscQubit (2 * m), rscOddShift m q' = q
    · obtain ⟨q', rfl⟩ := hex
      rw [liftMask_apply_range]
      have hnot1 : ¬ ((rscOddShift m q').2.1 = 0 ∧ (rscOddShift m q').1.1 % 2 = 0) := by
        simp only [rscOddShift_apply]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), hEdgeMask_apply, hEdgeMask_apply]
      simp only [rscOddShift_apply, Fin.ext_iff, Fin.val_last]
      apply decide_eq_decide.mpr; omega
    · push Not at hex
      rw [liftMask_apply_not_range _ _ hex]
      split_ifs with hc
      · rfl
      · rw [hEdgeMask_apply, decide_eq_false_iff_not]; rintro ⟨hx', hy'⟩
        have hqy : q.2.1 = 2 * m + 1 := congr_arg Fin.val hy'
        exact hex (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
          (Prod.ext (Fin.ext (by simp only [rscOddShift_apply]; omega))
            (Fin.ext (by simp only [rscOddShift_apply]; omega)))
  have hinnerZ_id :
      ∑ p ∈ rscBulkZIdx (2 * m), embedMatrix (rscOddShift m) (pauliZPow (sqMask p.1 p.2)) +
      ∑ x ∈ rscTopZIdx (2 * m),
        embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x (Fin.last (2 * m)))) =
      embedMatrix (rscOddShift m) (-rscZHam (2 * m)) -
        ∑ x ∈ rscBotZIdx (2 * m), embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x 0)) := by
    rw [rscZHam_eq, neg_neg, embedMatrix_add, embedMatrix_add, embedMatrix_sum, embedMatrix_sum,
      embedMatrix_sum]
    have hsub : ∀ {G : Type} [AddCommGroup G] (a b c : G), a + c = a + b + c - b := by
      intros; abel
    exact hsub _ _ _
  rw [hBot_edge, hB_row0, hB_col0, hTop0, hB_inner, hT_inner, ← hinnerZ_id]
  have hrearr : ∀ {G : Type} [AddCommGroup G] (a b c d e f : G),
      (d + (b + e)) + a + (c + f) = a + b + c + d + (e + f) := by intros; abel
  exact hrearr _ _ _ _ _ _

/-- Exact Stage 1+2 conjugation of `rscXHam (2 * m + 1)` and `rscZHam (2 * m + 1)` by
`rscOddBotCX m ++ rscOddLeftCX m` (`main.tex:215-225`). -/
theorem rscOddStage12_conj (m : ℕ) :
    let U12 := cxLayerMatrix (rscOddBotCX m ++ rscOddLeftCX m)
    U12 * rscXHam (2 * m + 1) * U12ᴴ =
      -(∑ r : Fin (m + 1), pauliXAt (⟨2 * r.1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) +
        ∑ s : Fin m,
          pauliXAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 2, by omega⟩) *
            embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 ⟨2 * s.1 + 1, by omega⟩)) +
        (embedMatrix (rscOddShift m) (-rscXHam (2 * m)) -
          ∑ y ∈ rscLeftXIdx (2 * m),
            embedMatrix (rscOddShift m) (pauliXPow (vEdgeMask 0 y)))) ∧
    U12 * rscZHam (2 * m + 1) * U12ᴴ =
      -(∑ r : Fin (m + 1), pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) +
        ∑ s : Fin m, pauliZAt ((0 : Fin (2 * m + 2)), ⟨2 * s.1 + 1, by omega⟩) +
        pauliZAt ((0 : Fin (2 * m + 2)), Fin.last (2 * m + 1)) +
        ∑ r : Fin m,
          pauliZAt (⟨2 * r.1 + 1, by omega⟩, (0 : Fin (2 * m + 2))) *
            embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask ⟨2 * r.1, by omega⟩ 0)) +
        (embedMatrix (rscOddShift m) (-rscZHam (2 * m)) -
          ∑ x ∈ rscBotZIdx (2 * m),
            embedMatrix (rscOddShift m) (pauliZPow (hEdgeMask x 0)))) :=
  ⟨rscOddStage12_X m, rscOddStage12_Z m⟩

end OddRotatedSurfaceCode

end Papers.arxiv_2511_10839
