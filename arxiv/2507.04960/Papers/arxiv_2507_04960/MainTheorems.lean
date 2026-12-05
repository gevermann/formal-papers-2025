module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.PlanarEleven
import Mathlib.Tactic

/-!
# Main Theorems and Conjecture of arXiv:2507.04960

This module combines the local-to-global error reduction (`LocalToGlobal.lean`), Euler genus
additivity (`EulerGenus.lean`), asymptotic dimension `≤ 2` of bounded Euler genus graphs
(`AsdimGenus.lean`), and the `7`-uniform `(11 + ε)`-approximation on planar graphs
(`PlanarEleven.lean`) to prove the two main theorems of the paper and state its open conjecture:

- `th_bounded_genus` (**Theorem 1**, `main.tex:395-397`): for any `ε > 0` and `g : ℕ`, there is a
  constant-round `7`-uniform `(34 + ε)`-approximation `LOCAL` algorithm for minimum dominating set
  in Euler genus-`g` graphs.
- `th_locally_bounded_genus` (**Theorem 2**, `main.tex:402-404`): for any `g d : ℕ` and graph class
  `D` with `HasAsdimLe D d`, there exists `r₀` such that whenever `D` is `r`-locally of Euler genus
  `≤ g` for some `r ≥ r₀`, there is a constant-round `35 * (d + 1)`-approximation `LOCAL` algorithm
  for minimum dominating set in `D`.
- `conj_planar` (**Conjecture 1**, `main.tex:580-582`): open conjecture stated strictly as a `Prop`.
- Unconditional non-degenerate joint-hypothesis witnesses for the headline theorems.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph

public section

/-- **Theorem 1 (`th:bounded_genus`, `main.tex:395-397`)**: for any `ε > 0` and any `g : ℕ`, there
is a constant-round `7`-uniform `(34 + ε)`-approximation `LOCAL` algorithm for minimum dominating
set in Euler genus-`g` graphs. -/
theorem th_bounded_genus (ε : ℝ) (hε : 0 < ε) (g : ℕ) :
    ∃ A : LocalMDSAlg, IsUniformApprox A (eulerGenusClass g) 7 (34 + ε) := by
  by_cases hg : g = 0
  · subst hg
    obtain ⟨A, hA⟩ := obs_localplanar ε hε
    have hA34 : IsUniformApprox A planarClass 7 (34 + ε) := hA.mono_alpha (by linarith)
    refine ⟨A, isUniformApprox_iff.mpr fun G hG id hid => ?_⟩
    have hGp : planarClass.mem _ G :=
      (planarClass.contains_fin_iff G).mp ((planarClass_contains_iff G).mpr
        ((eulerGenusClass_contains_iff G 0).mp (((eulerGenusClass 0).contains_fin_iff G).mpr hG)))
    exact isUniformApprox_iff.mp hA34 G hGp id hid
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
    obtain ⟨A, hA⟩ := obs_localplanar (ε / 3) (by linarith)
    let T := eulerGenusControlFn g (2 * 7 + 2) + max (7 + 1) A.rounds
    obtain ⟨B, _, hB, _⟩ := prop_local_approx_w_errors A isHereditary_planarClass
      (k := 7) (d := 2) (δ := g * (2 * T + 5) - 1) (α := 11 + ε / 3)
      (by omega) (by linarith) hA (isControlFunction_eulerGenusClass g)
      (fun G hG c => claim_genus_additivity (T := T) hg1
        ((eulerGenusClass_contains_iff G g).mp (((eulerGenusClass g).contains_fin_iff G).mpr hG)) c)
    refine ⟨B, ?_⟩
    have hratio : (11 + ε / 3) * (2 + 1 : ℝ) + 1 = 34 + ε := by ring
    exact hratio ▸ hB

/-- Uniform strengthening of **Theorem 2 (`th:locally_bounded_genus`, `main.tex:402-404`)**:
yields a `7`-uniform `35 * (d + 1)`-approximation on `D`. -/
theorem th_locally_bounded_genus_uniform (g d : ℕ) (D : GraphClass) (hD : HasAsdimLe D d) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → IsLocallyIn D (eulerGenusClass g) r →
      ∃ A : LocalMDSAlg, IsUniformApprox A D 7 (35 * (d + 1 : ℝ)) := by
  obtain ⟨f, hf⟩ := (prop_asdim_def D d).mp hD
  obtain ⟨A, hA⟩ := th_bounded_genus 1 (by norm_num) g
  have hA35 : IsUniformApprox A (eulerGenusClass g) 7 35 := by
    have h35 : (34 : ℝ) + 1 = 35 := by norm_num
    exact h35 ▸ hA
  refine ⟨max (f (2 * 7 + 2) + max (7 + 1) A.rounds) (A.rounds + 1), fun r hr hloc => ?_⟩
  have hloc₀ : IsLocallyIn D (eulerGenusClass g)
      (max (f (2 * 7 + 2) + max (7 + 1) A.rounds) (A.rounds + 1)) :=
    hloc.anti (isHereditary_eulerGenusClass g) hr
  exact ⟨A, prop_local_approx A (by norm_num) hA35 hf hloc₀⟩

/-- **Theorem 2 (`th:locally_bounded_genus`, `main.tex:402-404`)**: let `C = eulerGenusClass g` and
let `D` be a graph class of asymptotic dimension at most `d`. There exists `r₀ : ℕ` such that for
every `r ≥ r₀`, if `D` is `r`-locally-`C`, then there is a constant-round
`35 * (d + 1)`-approximation `LOCAL` algorithm for minimum dominating set in `D`. -/
theorem th_locally_bounded_genus (g d : ℕ) (D : GraphClass) (hD : HasAsdimLe D d) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → IsLocallyIn D (eulerGenusClass g) r →
      ∃ A : LocalMDSAlg, IsApprox A D (35 * (d + 1 : ℝ)) := by
  obtain ⟨r₀, hr₀⟩ := th_locally_bounded_genus_uniform g d D hD
  exact ⟨r₀, fun r hr hloc => let ⟨A, hA⟩ := hr₀ r hr hloc; ⟨A, hA.isApprox⟩⟩

/-- **Conjecture 1 (`conj:planar`, `main.tex:580-582`)**: for every `g : ℕ`, there is a
constant-round `7`-approximation `LOCAL` algorithm for minimum dominating set in Euler genus-`g`
graphs. Stated strictly as a `Prop` (open conjecture, never axiomatized). -/
def conj_planar : Prop :=
  ∀ g : ℕ, ∃ A : LocalMDSAlg, IsApprox A (eulerGenusClass g) 7

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate witness that `planarClass` and `eulerGenusClass 1` contain non-trivial graphs
(`K_4` and `K_{3,3}`) and that `eulerGenusClass 1` strictly extends `planarClass`. -/
theorem witness_eulerGenus_nondegenerate :
    planarClass.Contains (⊤ : SimpleGraph (Fin 4)) ∧
      (eulerGenusClass 1).Contains completeBipartite33 ∧
      ¬ planarClass.Contains completeBipartite33 := by
  refine ⟨(planarClass_contains_iff _).mpr hasEulerGenusLe_K4_zero,
    (eulerGenusClass_contains_iff _ 1).mpr hasEulerGenusLe_K33_one, fun h => ?_⟩
  exact not_planar_K33 ((planarClass_contains_iff _).mp h)

/-- Non-degenerate joint-hypothesis witness for `th_locally_bounded_genus`: for every `g r : ℕ`,
`D = eulerGenusClass (g + 1)` satisfies `HasAsdimLe D 2`,
`IsLocallyIn D (eulerGenusClass (g + 1)) r`, and contains the non-planar graph `K_{3,3}`. -/
theorem witness_locally_bounded_genus_hypotheses (g r : ℕ) :
    HasAsdimLe (eulerGenusClass (g + 1)) 2 ∧
      IsLocallyIn (eulerGenusClass (g + 1)) (eulerGenusClass (g + 1)) r ∧
      (eulerGenusClass (g + 1)).Contains completeBipartite33 := by
  refine ⟨hasAsdimLe_eulerGenusClass (g + 1), ?_, ?_⟩
  · rw [isLocallyIn_iff]
    intro n G hG u
    exact (isHereditary_eulerGenusClass (g + 1)).induce
      (((eulerGenusClass (g + 1)).contains_fin_iff G).mpr hG) (closedBall G r u)
  · exact (eulerGenusClass_contains_iff _ (g + 1)).mpr
      (hasEulerGenusLe_K33_one.mono_genus (by omega))

end

end Papers.arxiv_2507_04960
