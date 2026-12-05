module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.AIPSuperGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6.2.2: 2-Ary AIP Grid Interpretation and Theorem `th:AIP_main`

This module formalizes Section 6.2.2 of Larrauri (`arXiv:2504.04639`, `main.tex:1541-1698`) and
assembles the full **Theorem `th:AIP_main`** (`main.tex:468-478`):

- `aipGridInterp`: 2-ary grid interpretation `I` over `M_AIP` encoding `(m, n)` via `2^m 3^n`.
- `aipGridDesc`: finite binary description `D = {U^I, O^I}` (`aipGridInterp_isDescStable`,
  `aipGridInterp_isInternal`, **Claims 1–7**, `main.tex:1587-1670`).
- `aipGridEmbed`, `aipGridProj`, `computable_aipGridEmbed`: computable embedding `Γ → S_I` and
  retraction `S_I → Γ`.
- `aipGridBlockSpec`, `aipGridPatternInst`, `aipGridPattern`: 5-ary polynomial-time pattern
  for `aipGridInterp` over `K_2^5`.
- `th_AIP_main` (**Theorem `th:AIP_main`**): parts (1)–(4) combining `tfnpHard_sPCSP_aip` on
  `K_4^5` with `TFNP₁`-hardness, undecidability of `S^AIP_2`, and non-computability of
  `M_AIP → Pol(K_2^5, B)` on left-Boolean templates.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section AIPGrid

/-- Construct `(m, m, 1 - m, -m) ∈ M_AIP(4)` witnessing an `E_1` edge in `aipGridInterp`. -/
@[expose] def aipGridE1Elem (m : ℤ) : AIPElem 4 where
  val := ![m, m, 1 - m, -m]
  sum_eq := by
    change ∑ i : Fin 4, ![m, m, 1 - m, -m] i = 1
    rw [Fin.sum_univ_four]; dsimp; ring

/-- Construct `(m, m, m, 1 - m, -2 * m) ∈ M_AIP(5)` witnessing an `E_2` edge in `aipGridInterp`. -/
@[expose] def aipGridE2Elem (m : ℤ) : AIPElem 5 where
  val := ![m, m, m, 1 - m, -2 * m]
  sum_eq := by
    change ∑ i : Fin 5, ![m, m, m, 1 - m, -2 * m] i = 1
    rw [Fin.sum_univ_five]; dsimp; ring

/-- 2-ary grid interpretation `I` over `M_AIP` (`main.tex:1549-1566`). -/
@[expose] def aipGridInterp : Interpretation gridSig aipMinion where
  dom := ⟨2, {f | ∃ m n : ℕ, f.val 0 = ((2 ^ m * 3 ^ n : ℕ) : ℤ)}⟩
  rel
    | .O => ⟨2, {f | f.val 0 = 1}⟩
    | .E1 => ⟨4, {g | g.val 0 = g.val 1 ∧ g.val 0 + g.val 2 = 1}⟩
    | .E2 => ⟨5, {g | g.val 0 = g.val 1 ∧ g.val 0 = g.val 2 ∧ g.val 0 + g.val 3 = 1}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then ![0, 1, 1, 1] else ![0, 0, 1, 1]
    | .E2, i => if i.val = 0 then ![0, 1, 1, 1, 1] else ![0, 0, 0, 1, 1]

/-- Finite binary description `D = {U^I, O^I}` over `M_AIP` (`main.tex:1581-1582`). -/
@[expose] def aipGridDesc : Description aipMinion where
  Idx := Fin 2
  prop
    | ⟨0, _⟩ => aipGridInterp.dom
    | ⟨1, _⟩ => aipGridInterp.rel .O

/-- `aipGridDesc` is finite. -/
theorem aipGridDesc_isFinite : aipGridDesc.IsFinite := inferInstanceAs (Finite (Fin 2))

private def agMapE1c0 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 0, 1]
private def agMapE1c1 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![1, 0, 0, 1]
private def agMapE1p0 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 1]
private def agMapE1p1 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 1, 1]
private def agMapE2c0 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 0, 1]
private def agMapE2c1 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![1, 0, 1, 0, 1]
private def agMapE2c2 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![1, 1, 0, 0, 1]
private def agMapE2p0 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 1, 1]
private def agMapE2p1 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 0, 1, 1]

private theorem aipGrid_minor_E1_check0 (g : AIPElem 4) :
    (aipMinion.minor g agMapE1c0).val 0 = g.val 0 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => agMapE1c0 j = 0) = {0, 2} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E1_check1 (g : AIPElem 4) :
    (aipMinion.minor g agMapE1c1).val 0 = g.val 1 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => agMapE1c1 j = 0) = {1, 2} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E2_check0 (g : AIPElem 5) :
    (aipMinion.minor g agMapE2c0).val 0 = g.val 0 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => agMapE2c0 j = 0) = {0, 3} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E2_check1 (g : AIPElem 5) :
    (aipMinion.minor g agMapE2c1).val 0 = g.val 1 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => agMapE2c1 j = 0) = {1, 3} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E2_check2 (g : AIPElem 5) :
    (aipMinion.minor g agMapE2c2).val 0 = g.val 2 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => agMapE2c2 j = 0) = {2, 3} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E1_p0 (g : AIPElem 4) :
    (aipMinion.minor g agMapE1p0).val 0 = g.val 0 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => agMapE1p0 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_singleton]

private theorem aipGrid_minor_E1_p1 (g : AIPElem 4) :
    (aipMinion.minor g agMapE1p1).val 0 = g.val 0 + g.val 1 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => agMapE1p1 j = 0) = {0, 1} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

private theorem aipGrid_minor_E2_p0 (g : AIPElem 5) :
    (aipMinion.minor g agMapE2p0).val 0 = g.val 0 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => agMapE2p0 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_singleton]

private theorem aipGrid_minor_E2_p1 (g : AIPElem 5) :
    (aipMinion.minor g agMapE2p1).val 0 = g.val 0 + g.val 1 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => agMapE2p1 j = 0) = {0, 1, 2} := by
    ext j; fin_cases j <;> decide
  rw [aipMinion_minor_val]
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

/-- **Claim 1 (`main.tex:1587`)**: `aipGridInterp` is `aipGridDesc`-stable. -/
theorem aipGridInterp_isDescStable : aipGridInterp.IsDescStable aipGridDesc := by
  refine ⟨isDescStable_of_mem_desc aipGridDesc ⟨0, by decide⟩, fun R f g hfg hf => ?_⟩
  cases R with
  | O => exact isDescStable_of_mem_desc aipGridDesc ⟨1, by decide⟩ hfg hf
  | E1 =>
    let f' : AIPElem 4 := f; let g' : AIPElem 4 := g
    have h0 := hfg ⟨1, by decide⟩ agMapE1c0
    have h1 := hfg ⟨1, by decide⟩ agMapE1c1
    change (aipMinion.minor f' agMapE1c0).val 0 = 1 ↔ (aipMinion.minor g' agMapE1c0).val 0 = 1 at h0
    change (aipMinion.minor f' agMapE1c1).val 0 = 1 ↔ (aipMinion.minor g' agMapE1c1).val 0 = 1 at h1
    rw [aipGrid_minor_E1_check0, aipGrid_minor_E1_check0] at h0
    rw [aipGrid_minor_E1_check1, aipGrid_minor_E1_check1] at h1
    have hf0 : f'.val 0 = f'.val 1 := hf.1; have hf2 : f'.val 0 + f'.val 2 = 1 := hf.2
    have hg0 := h0.mp hf2; have hg1 := h1.mp (by omega)
    change g'.val 0 = g'.val 1 ∧ g'.val 0 + g'.val 2 = 1
    exact ⟨by omega, hg0⟩
  | E2 =>
    let f' : AIPElem 5 := f; let g' : AIPElem 5 := g
    have h0 := hfg ⟨1, by decide⟩ agMapE2c0
    have h1 := hfg ⟨1, by decide⟩ agMapE2c1
    have h2 := hfg ⟨1, by decide⟩ agMapE2c2
    change (aipMinion.minor f' agMapE2c0).val 0 = 1 ↔ (aipMinion.minor g' agMapE2c0).val 0 = 1 at h0
    change (aipMinion.minor f' agMapE2c1).val 0 = 1 ↔ (aipMinion.minor g' agMapE2c1).val 0 = 1 at h1
    change (aipMinion.minor f' agMapE2c2).val 0 = 1 ↔ (aipMinion.minor g' agMapE2c2).val 0 = 1 at h2
    rw [aipGrid_minor_E2_check0, aipGrid_minor_E2_check0] at h0
    rw [aipGrid_minor_E2_check1, aipGrid_minor_E2_check1] at h1
    rw [aipGrid_minor_E2_check2, aipGrid_minor_E2_check2] at h2
    have hf1 : f'.val 0 = f'.val 1 := hf.1; have hf2 : f'.val 0 = f'.val 2 := hf.2.1
    have hf3 : f'.val 0 + f'.val 3 = 1 := hf.2.2
    have hg0 := h0.mp hf3; have hg1 := h1.mp (by omega); have hg2 := h2.mp (by omega)
    change g'.val 0 = g'.val 1 ∧ g'.val 0 = g'.val 2 ∧ g'.val 0 + g'.val 3 = 1
    exact ⟨by omega, by omega, hg0⟩

/-- Explicit computable embedding `Γ → S_I` via `(m, n) ↦ (2^{m-1} 3^{n-1}, 1 - 2^{m-1} 3^{n-1})`
(`main.tex:1573`). -/
def aipGridEmbed : RelHom gridStruct (globalStruct aipGridInterp) where
  toFun p := ⟨aipElem2 ((2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1) : ℕ) : ℤ),
    ⟨p.fst.val - 1, p.snd.val - 1, rfl⟩⟩
  map_rel R t ht := by
    cases R with
    | O =>
      have h0 : t 0 = ⟨1, 1⟩ := ht
      refine ⟨aipOne2, rfl, fun i => ?_⟩
      fin_cases i
      change aipElem2 _ = aipMinion.minor aipOne2 id
      erw [aipMinion.minor_id]
      exact aipElem2_eq_of_val0 (by
        change ((2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1) : ℕ) : ℤ) = 1
        rw [h0]; rfl)
    | E1 =>
      have ht1 : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht
      set k : ℕ := 2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1)
      refine ⟨aipGridE1Elem (k : ℤ), ⟨rfl, by simp [aipGridE1Elem]⟩, fun i => ?_⟩
      fin_cases i
      · exact aipElem2_eq_of_val0 (by
          change ((2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1) : ℕ) : ℤ) =
            (aipMinion.minor (aipGridE1Elem (k : ℤ)) agMapE1p0).val 0
          rw [aipGrid_minor_E1_p0]; rfl)
      · exact aipElem2_eq_of_val0 (by
          change ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℤ) =
            (aipMinion.minor (aipGridE1Elem (k : ℤ)) agMapE1p1).val 0
          rw [aipGrid_minor_E1_p1]
          change ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ)
          rw [ht1]
          have hp := (t 0).fst.pos
          have hsub : ((t 0).fst + 1 : ℕ+).val - 1 = ((t 0).fst.val - 1) + 1 := by
            rw [PNat.add_coe, PNat.val_ofNat]; omega
          rw [hsub, pow_succ]; dsimp only [k]; push_cast; ring)
    | E2 =>
      have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht
      set k : ℕ := 2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1)
      refine ⟨aipGridE2Elem (k : ℤ), ⟨rfl, rfl, by simp [aipGridE2Elem]⟩, fun i => ?_⟩
      fin_cases i
      · exact aipElem2_eq_of_val0 (by
          change ((2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1) : ℕ) : ℤ) =
            (aipMinion.minor (aipGridE2Elem (k : ℤ)) agMapE2p0).val 0
          rw [aipGrid_minor_E2_p0]; rfl)
      · exact aipElem2_eq_of_val0 (by
          change ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℤ) =
            (aipMinion.minor (aipGridE2Elem (k : ℤ)) agMapE2p1).val 0
          rw [aipGrid_minor_E2_p1]
          change ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℤ) =
            (k : ℤ) + (k : ℤ) + (k : ℤ)
          rw [ht1]
          have hp := (t 0).snd.pos
          have hsub : ((t 0).snd + 1 : ℕ+).val - 1 = ((t 0).snd.val - 1) + 1 := by
            rw [PNat.add_coe, PNat.val_ofNat]; omega
          rw [hsub, pow_succ]; dsimp only [k]; push_cast; ring)

/-- Backwards homomorphism `S_I → Γ` (so `S_I` is finitely equivalent to `Γ`). -/
noncomputable def aipGridProj : RelHom (globalStruct aipGridInterp) gridStruct where
  toFun x :=
    let m := x.2.choose
    let n := x.2.choose_spec.choose
    ⟨⟨m + 1, Nat.succ_pos _⟩, ⟨n + 1, Nat.succ_pos _⟩⟩
  map_rel R t ht := by
    have hspec : ∀ x : (globalStruct aipGridInterp).Dom,
        x.val.val 0 = ((2 ^ x.2.choose * 3 ^ x.2.choose_spec.choose : ℕ) : ℤ) :=
      fun x => x.2.choose_spec.choose_spec
    cases R with
    | O =>
      obtain ⟨g, hg, hgt⟩ := ht
      let g' : AIPElem 2 := g
      have h0 := congrArg (fun x : AIPElem 2 => x.val 0) (hgt 0)
      change (t 0).val.val 0 = (aipMinion.minor g' id).val 0 at h0
      erw [aipMinion.minor_id] at h0
      have hg0 : g'.val 0 = 1 := hg
      have heq : 2 ^ (t 0).2.choose * 3 ^ (t 0).2.choose_spec.choose = 2 ^ 0 * 3 ^ 0 := by
        have := hspec (t 0); omega
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      exact GridPt.ext (PNat.eq (by change (t 0).2.choose + 1 = 1; omega))
        (PNat.eq (by change (t 0).2.choose_spec.choose + 1 = 1; omega))
    | E1 =>
      obtain ⟨g, hg, hgt⟩ := ht
      let g' : AIPElem 4 := g
      have h0 := congrArg (fun x : AIPElem 2 => x.val 0) (hgt 0)
      have h1 := congrArg (fun x : AIPElem 2 => x.val 0) (hgt 1)
      change (t 0).val.val 0 = (aipMinion.minor g' agMapE1p0).val 0 at h0
      change (t 1).val.val 0 = (aipMinion.minor g' agMapE1p1).val 0 at h1
      rw [aipGrid_minor_E1_p0] at h0; rw [aipGrid_minor_E1_p1] at h1
      have hspec0 := hspec (t 0); have hspec1 := hspec (t 1)
      have heq : 2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose =
          2 ^ ((t 0).2.choose + 1) * 3 ^ (t 0).2.choose_spec.choose := by
        have hg01 : g'.val 0 = g'.val 1 := hg.1
        have hz : ((2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose : ℕ) : ℤ) =
            ((2 ^ ((t 0).2.choose + 1) * 3 ^ (t 0).2.choose_spec.choose : ℕ) : ℤ) := by
          rw [pow_succ]; push_cast at hspec0 hspec1 ⊢; linarith
        exact_mod_cast hz
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
      · rw [PNat.add_coe]; change (t 1).2.choose + 1 = ((t 0).2.choose + 1) + 1; omega
      · change (t 1).2.choose_spec.choose + 1 = (t 0).2.choose_spec.choose + 1; omega
    | E2 =>
      obtain ⟨g, hg, hgt⟩ := ht
      let g' : AIPElem 5 := g
      have h0 := congrArg (fun x : AIPElem 2 => x.val 0) (hgt 0)
      have h1 := congrArg (fun x : AIPElem 2 => x.val 0) (hgt 1)
      change (t 0).val.val 0 = (aipMinion.minor g' agMapE2p0).val 0 at h0
      change (t 1).val.val 0 = (aipMinion.minor g' agMapE2p1).val 0 at h1
      rw [aipGrid_minor_E2_p0] at h0; rw [aipGrid_minor_E2_p1] at h1
      have hspec0 := hspec (t 0); have hspec1 := hspec (t 1)
      have heq : 2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose =
          2 ^ (t 0).2.choose * 3 ^ ((t 0).2.choose_spec.choose + 1) := by
        have hg01 : g'.val 0 = g'.val 1 := hg.1
        have hg02 : g'.val 0 = g'.val 2 := hg.2.1
        have hz : ((2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose : ℕ) : ℤ) =
            ((2 ^ (t 0).2.choose * 3 ^ ((t 0).2.choose_spec.choose + 1) : ℕ) : ℤ) := by
          rw [pow_succ]; push_cast at hspec0 hspec1 ⊢; linarith
        exact_mod_cast hz
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
      · change (t 1).2.choose + 1 = (t 0).2.choose + 1; omega
      · rw [PNat.add_coe]
        change (t 1).2.choose_spec.choose + 1 = ((t 0).2.choose_spec.choose + 1) + 1; omega

/-- `aipGridEmbed` is computable in the plain encoding of `M_AIP` (`main.tex:1574`). -/
theorem computable_aipGridEmbed :
    Computable (fun p : GridPt =>
      (⟨aipGridInterp.dom.ar, (aipGridEmbed p).val⟩ : aipMinion.Total)) := by
  let _ : Primcodable {l : List (Bool × ℕ) // isValidAIPRaw l = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidAIPRaw (Primrec.const true))
  have hpow : ∀ b : ℕ, Primrec (fun e : ℕ => b ^ e) := fun b => by
    have hfold : Primrec (fun e : ℕ => (List.range e).foldl (fun acc _ => acc * b) 1) :=
      Primrec.list_foldl (h := fun _ p => p.1 * b) Primrec.list_range (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const b))
    refine hfold.of_eq fun e => ?_
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]
  have hp : Primrec (fun p : GridPt => GridPt.equivProd p) :=
    Primrec.of_equiv (e := GridPt.equivProd)
  have hk : Primrec (fun p : GridPt => 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)) :=
    (Primrec.nat_mul.comp ((hpow 2).comp (Primrec.fst.comp hp))
      ((hpow 3).comp (Primrec.snd.comp hp))).of_eq fun _ => rfl
  have hraw : Primrec (fun p : GridPt =>
      let k := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
      [(false, k), if k = 1 then (false, 0) else (true, k - 2)]) :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const false) hk)
      (Primrec.list_cons.comp
        (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
          (Primrec.const (false, 0))
          (Primrec.pair (Primrec.const true) (Primrec.nat_sub.comp hk (Primrec.const 2))))
        (Primrec.const []))
  have heq : ∀ p : GridPt,
      (aipTotalEquivValidRaw ⟨aipGridInterp.dom.ar, (aipGridEmbed p).val⟩).val =
        let k := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
        [(false, k), if k = 1 then (false, 0) else (true, k - 2)] := by
    intro p
    set k := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
    have hkPos : 1 ≤ k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    rw [aipTotalEquivValidRaw_val]
    change [intEquivSignMag (k : ℤ), intEquivSignMag (1 - (k : ℤ))] = _
    by_cases hk1 : k = 1
    · rw [hk1]; rfl
    · have hneg : (1 - (k : ℤ)) = Int.negSucc (k - 2) := by omega
      simp only [hk1, ↓reduceIte, hneg]; rfl
  have hsub : Primrec (fun p : GridPt =>
      aipTotalEquivValidRaw ⟨aipGridInterp.dom.ar, (aipGridEmbed p).val⟩) :=
    Primrec.subtype_mk (hraw.of_eq fun p => (heq p).symm)
  exact ((Primrec.of_equiv_symm (e := aipTotalEquivValidRaw)).comp hsub).of_eq (fun p =>
    aipTotalEquivValidRaw.symm_apply_apply _) |>.to_comp

private theorem aipGrid_quot_O_of_fix {q : (quotMinion aipGridDesc).Elem 2}
    (hq : q = (quotMinion aipGridDesc).minor q (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : AIPElem 2, (quotMk aipGridDesc).toFun f = q → f.val 0 = 1 := by
  intro f hf; subst hf
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have heq : descEquiv aipGridDesc f (aipMinion.minor f π00) := (quotMk_eq_iff aipGridDesc).mp hq
  have h1 : (aipMinion.minor f π00).val 0 = 1 := by
    rw [aipMinion_minor_val]
    have hfilt : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
      ext j; fin_cases j <;> decide
    change ∑ j ∈ Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0), f.val j = 1
    rw [hfilt]; exact f.sum_eq
  exact isDescStable_of_mem_desc aipGridDesc ⟨1, by decide⟩ (descEquiv_symm _ heq) h1

/-- **Claims 2–7 (`main.tex:1589-1670`)**: `aipGridInterp` is internal at arity `5` w.r.t.
`aipGridDesc`. -/
theorem aipGridInterp_isInternal : aipGridInterp.IsInternal aipGridDesc 5 := by
  have hstab := aipGridInterp_isDescStable
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have hFO : ∀ (F : PartialMinionHom aipMinion (quotMinion aipGridDesc) 5),
      ∀ r : AIPElem 2, (quotMk aipGridDesc).toFun r = F.toFun (by decide) aipOne2 →
        r.val 0 = 1 := by
    intro F r hr
    have hfix : aipOne2 = aipMinion.minor aipOne2 π00 := by
      apply aipElem2_eq_of_val0
      rw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hf]; exact aipOne2.sum_eq.symm
    have hFq : F.toFun (by decide) aipOne2 =
        (quotMinion aipGridDesc).minor (F.toFun (by decide) aipOne2) π00 := by
      rw [← F.map_minor (by decide) (by decide) aipOne2 π00, ← hfix]
    exact aipGrid_quot_O_of_fix hFq r hr
  have hFE1 : ∀ (F : PartialMinionHom aipMinion (quotMinion aipGridDesc) 5) (g : AIPElem 4),
      g ∈ (aipGridInterp.rel .E1).pred →
      ∀ r : AIPElem 4, (quotMk aipGridDesc).toFun r = F.toFun (by decide) g →
        r ∈ (aipGridInterp.rel .E1).pred := by
    intro F g hg r hr
    have hg0 : g.val 0 = g.val 1 := hg.1; have hg2 : g.val 0 + g.val 2 = 1 := hg.2
    have hEq0 : aipMinion.minor g agMapE1c0 = aipOne2 :=
      aipElem2_eq_of_val0 ((aipGrid_minor_E1_check0 g).trans hg2)
    have hEq1 : aipMinion.minor g agMapE1c1 = aipOne2 :=
      aipElem2_eq_of_val0 ((aipGrid_minor_E1_check1 g).trans (by change _ = 1; omega))
    have hr0 := hFO F (aipMinion.minor r agMapE1c0) (by
      change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun r) agMapE1c0 = _
      rw [hr]; erw [← F.map_minor (by decide) (by decide) g agMapE1c0, hEq0])
    have hr1 := hFO F (aipMinion.minor r agMapE1c1) (by
      change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun r) agMapE1c1 = _
      rw [hr]; erw [← F.map_minor (by decide) (by decide) g agMapE1c1, hEq1])
    rw [aipGrid_minor_E1_check0] at hr0; rw [aipGrid_minor_E1_check1] at hr1
    exact ⟨by omega, hr0⟩
  have hFE2 : ∀ (F : PartialMinionHom aipMinion (quotMinion aipGridDesc) 5) (g : AIPElem 5),
      g ∈ (aipGridInterp.rel .E2).pred →
      ∀ r : AIPElem 5, (quotMk aipGridDesc).toFun r = F.toFun (by decide) g →
        r ∈ (aipGridInterp.rel .E2).pred := by
    intro F g hg r hr
    have hg1 : g.val 0 = g.val 1 := hg.1; have hg2 : g.val 0 = g.val 2 := hg.2.1
    have hg3 : g.val 0 + g.val 3 = 1 := hg.2.2
    have hEq0 : aipMinion.minor g agMapE2c0 = aipOne2 :=
      aipElem2_eq_of_val0 ((aipGrid_minor_E2_check0 g).trans hg3)
    have hEq1 : aipMinion.minor g agMapE2c1 = aipOne2 :=
      aipElem2_eq_of_val0 ((aipGrid_minor_E2_check1 g).trans (by change _ = 1; omega))
    have hEq2 : aipMinion.minor g agMapE2c2 = aipOne2 :=
      aipElem2_eq_of_val0 ((aipGrid_minor_E2_check2 g).trans (by change _ = 1; omega))
    have hr0 := hFO F (aipMinion.minor r agMapE2c0) (by
      change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun r) agMapE2c0 = _
      rw [hr]; erw [← F.map_minor (by decide) (by decide) g agMapE2c0, hEq0])
    have hr1 := hFO F (aipMinion.minor r agMapE2c1) (by
      change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun r) agMapE2c1 = _
      rw [hr]; erw [← F.map_minor (by decide) (by decide) g agMapE2c1, hEq1])
    have hr2 := hFO F (aipMinion.minor r agMapE2c2) (by
      change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun r) agMapE2c2 = _
      rw [hr]; erw [← F.map_minor (by decide) (by decide) g agMapE2c2, hEq2])
    rw [aipGrid_minor_E2_check0] at hr0; rw [aipGrid_minor_E2_check1] at hr1
    rw [aipGrid_minor_E2_check2] at hr2
    exact ⟨by omega, by omega, hr0⟩
  refine ⟨⟨by decide, hstab.1, fun F f _ ⟨m, n, hf⟩ => ?_⟩, fun R => ?_⟩
  · have hfeq : f = aipElem2 ((2 ^ m * 3 ^ n : ℕ) : ℤ) := aipElem2_eq_of_val0 hf
    rw [hfeq]
    suffices hInd : ∀ n m : ℕ,
        F.toFun (by decide) (aipElem2 ((2 ^ m * 3 ^ n : ℕ) : ℤ)) ∈
          (aipGridInterp.dom.quot aipGridDesc).pred from hInd n m
    intro n m
    induction n generalizing m with
    | zero =>
      induction m with
      | zero =>
        obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) aipOne2)
        have hr0 : r.val 0 = 1 := hFO F r hr
        have h1eq : aipElem2 ((2 ^ 0 * 3 ^ 0 : ℕ) : ℤ) = aipOne2 := aipElem2_eq_of_val0 rfl
        rw [h1eq]; exact ⟨r, ⟨0, 0, hr0⟩, hr⟩
      | succ m ihm =>
        obtain ⟨ry, hryU, hryEq⟩ := ihm
        set k : ℕ := 2 ^ m * 3 ^ 0
        let g := aipGridE1Elem (k : ℤ)
        obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
        change (quotMk aipGridDesc).toFun rz = _ at hrzEq
        have hrzE := hFE1 F g ⟨rfl, by simp [g, aipGridE1Elem]⟩ rz hrzEq
        have hrz01 : rz.val 0 = rz.val 1 := hrzE.1
        have hg0 : aipMinion.minor g agMapE1p0 = aipElem2 (k : ℤ) :=
          aipElem2_eq_of_val0 (aipGrid_minor_E1_p0 g)
        have hg1 : aipMinion.minor g agMapE1p1 = aipElem2 ((2 ^ (m + 1) * 3 ^ 0 : ℕ) : ℤ) :=
          aipElem2_eq_of_val0 (by
            rw [aipGrid_minor_E1_p1]; simp only [g, aipGridE1Elem, aipElem2_val_zero, k]; dsimp
            rw [pow_succ]; ring)
        have heqY : descEquiv aipGridDesc ry (aipMinion.minor rz agMapE1p0) := by
          apply (quotMk_eq_iff aipGridDesc).mp
          change (quotMk aipGridDesc).toFun ry =
            (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) agMapE1p0
          rw [hryEq, hrzEq]; erw [← F.map_minor (by decide) (by decide) g agMapE1p0, hg0]
        obtain ⟨a, b, hab⟩ := hstab.1 heqY hryU
        erw [aipGrid_minor_E1_p0] at hab
        refine ⟨aipMinion.minor rz agMapE1p1, ⟨a + 1, b, ?_⟩, ?_⟩
        · erw [aipGrid_minor_E1_p1]; rw [← hrz01, hab, pow_succ]; push_cast; ring
        · change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) agMapE1p1 = _
          rw [hrzEq]; erw [← F.map_minor (by decide) (by decide) g agMapE1p1, hg1]
    | succ n ihn =>
      obtain ⟨ry, hryU, hryEq⟩ := ihn m
      set k : ℕ := 2 ^ m * 3 ^ n
      let g := aipGridE2Elem (k : ℤ)
      obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      change (quotMk aipGridDesc).toFun rz = _ at hrzEq
      have hrzE := hFE2 F g ⟨rfl, rfl, by simp [g, aipGridE2Elem]⟩ rz hrzEq
      have hrz01 : rz.val 0 = rz.val 1 := hrzE.1; have hrz02 : rz.val 0 = rz.val 2 := hrzE.2.1
      have hg0 : aipMinion.minor g agMapE2p0 = aipElem2 (k : ℤ) :=
        aipElem2_eq_of_val0 (aipGrid_minor_E2_p0 g)
      have hg1 : aipMinion.minor g agMapE2p1 = aipElem2 ((2 ^ m * 3 ^ (n + 1) : ℕ) : ℤ) :=
        aipElem2_eq_of_val0 (by
          rw [aipGrid_minor_E2_p1]; simp only [g, aipGridE2Elem, aipElem2_val_zero, k]; dsimp
          rw [pow_succ]; ring)
      have heqY : descEquiv aipGridDesc ry (aipMinion.minor rz agMapE2p0) := by
        apply (quotMk_eq_iff aipGridDesc).mp
        change (quotMk aipGridDesc).toFun ry =
          (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) agMapE2p0
        rw [hryEq, hrzEq]; erw [← F.map_minor (by decide) (by decide) g agMapE2p0, hg0]
      obtain ⟨a, b, hab⟩ := hstab.1 heqY hryU
      erw [aipGrid_minor_E2_p0] at hab
      refine ⟨aipMinion.minor rz agMapE2p1, ⟨a, b + 1, ?_⟩, ?_⟩
      · erw [aipGrid_minor_E2_p1]; rw [← hrz01, ← hrz02, hab, pow_succ]; push_cast; ring
      · change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) agMapE2p1 = _
        rw [hrzEq]; erw [← F.map_minor (by decide) (by decide) g agMapE2p1, hg1]
  · cases R with
    | O =>
      refine ⟨by decide, hstab.2 .O, fun F f _ hf => ?_⟩
      have hfeq : f = aipOne2 := aipElem2_eq_of_val0 hf
      subst hfeq
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) aipOne2)
      exact ⟨r, hFO F r hr, hr⟩
    | E1 =>
      refine ⟨by decide, hstab.2 .E1, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE1 F g hg r hr, hr⟩
    | E2 =>
      refine ⟨by decide, hstab.2 .E2, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE2 F g hg r hr, hr⟩

/-- 5-ary `PatternBlockSpec` for the 2-ary AIP grid interpretation (`main.tex:1678-1697`). -/
@[expose] def aipGridBlockSpec : PatternBlockSpec gridSig 5 where
  domAr := 2
  domAr_le := by decide
  relAr
    | .O => 2
    | .E1 => 4
    | .E2 => 5
  relAr_le R := by cases R <;> decide
  projMap
    | .O, _ => [0, 1]
    | .E1, i => if i.val = 0 then [0, 1, 1, 1] else [0, 0, 1, 1]
    | .E2, i => if i.val = 0 then [0, 1, 1, 1, 1] else [0, 0, 0, 1, 1]
  projMap_len R i := by cases R <;> fin_cases i <;> decide
  projMap_lt R i y hy := by cases R <;> fin_cases i <;> (change y < 2; simp at hy; omega)
  globArs _ := [2]
  globEqs _ := [((0, 0), [0, 0])]
  refIdx _ := 0
  refIdx_lt _ := by decide
  refAr := 2
  refAr_eq _ := rfl
  globValid _ := by
    refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he
    exact ⟨by decide, by decide, by decide, fun y hy => by change y < 2; simp at hy; omega⟩
  relGadget
    | .O => ⟨[], [⟨.prev, .prev, [0, 0]⟩]⟩
    | .E1 => ⟨[], [⟨.ref, .prev, [0, 1, 0, 1]⟩, ⟨.ref, .prev, [1, 0, 0, 1]⟩]⟩
    | .E2 => ⟨[], [⟨.ref, .prev, [0, 1, 1, 0, 1]⟩, ⟨.ref, .prev, [1, 0, 1, 0, 1]⟩,
                   ⟨.ref, .prev, [1, 1, 0, 0, 1]⟩]⟩
  relGadget_valid _ R := by
    cases R <;> refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · subst he; exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl <;>
        exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl <;>
        exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  originGadget := ⟨[], [⟨.prev, .prev, [0, 0]⟩]⟩
  originGadget_valid _ := by
    refine ⟨(fun a ha => by cases ha), fun e he => ?_⟩
    simp only [List.mem_singleton] at he; subst he
    exact ⟨trivial, trivial, rfl, fun y hy => by simp at hy ⊢; omega⟩
  stepGadgets :=
    [ ⟨[4], [⟨.ref, .aux 0, [0, 1, 0, 1]⟩, ⟨.ref, .aux 0, [1, 0, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 1, 1, 1]⟩, ⟨.next, .aux 0, [0, 0, 1, 1]⟩]⟩,
      ⟨[5], [⟨.ref, .aux 0, [0, 1, 1, 0, 1]⟩, ⟨.ref, .aux 0, [1, 0, 1, 0, 1]⟩,
             ⟨.ref, .aux 0, [1, 1, 0, 0, 1]⟩,
             ⟨.prev, .aux 0, [0, 1, 1, 1, 1]⟩, ⟨.next, .aux 0, [0, 0, 0, 1, 1]⟩]⟩ ]
  defaultStep :=
    ⟨[4], [⟨.ref, .aux 0, [0, 1, 0, 1]⟩, ⟨.ref, .aux 0, [1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 1, 1, 1]⟩, ⟨.next, .aux 0, [0, 0, 1, 1]⟩]⟩
  stepAuxLen := 1
  stepAuxLen_eq g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  stepGadget_valid _ g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      refine ⟨fun a ha => by change 1 ≤ a ∧ a ≤ 5; simp at ha; omega, fun e he => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
    · rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, by simp, rfl, fun y hy => by simp at hy ⊢; omega⟩
  steps := aipWarmupBlockSpec.steps
  globArs_poly := ComputableInPolyTime.const [2]
  globEqs_poly := ComputableInPolyTime.const [((0, 0), [0, 0])]
  refIdx_poly := ComputableInPolyTime.const 0
  steps_poly := aipWarmupBlockSpec.steps_poly

private theorem aipGridBlockSpec_stepAt_0 : aipGridBlockSpec.stepAt 0 =
    ⟨[4], [⟨.ref, .aux 0, [0, 1, 0, 1]⟩, ⟨.ref, .aux 0, [1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 1, 1, 1]⟩, ⟨.next, .aux 0, [0, 0, 1, 1]⟩]⟩ := rfl
private theorem aipGridBlockSpec_stepAt_1 : aipGridBlockSpec.stepAt 1 =
    ⟨[5], [⟨.ref, .aux 0, [0, 1, 1, 0, 1]⟩, ⟨.ref, .aux 0, [1, 0, 1, 0, 1]⟩,
           ⟨.ref, .aux 0, [1, 1, 0, 0, 1]⟩,
           ⟨.prev, .aux 0, [0, 1, 1, 1, 1]⟩, ⟨.next, .aux 0, [0, 0, 0, 1, 1]⟩]⟩ := rfl
private theorem aipGridBlockSpec_stepAt_add2 (k : ℕ) : aipGridBlockSpec.stepAt (k + 2) =
    aipGridBlockSpec.defaultStep :=
  aipGridBlockSpec.stepAt_of_ge (by change 2 ≤ k + 2; omega)

/-- Extract `PatternInstance` for the 2-ary AIP grid pattern. -/
@[expose] def aipGridPatternInst (J : FinRelStruct gridSig) :
    PatternInstance aipGridInterp aipGridDesc 5 J where
  cond := aipGridBlockSpec.blockCond J
  varV := aipGridBlockSpec.blockVarV J
  varV_ar := aipGridBlockSpec.blockVarV_ar J
  varR := aipGridBlockSpec.blockVarR J
  varR_ar R r := (aipGridBlockSpec.blockVarR_ar J R r).trans (by cases R <;> rfl)
  refV a v := by
    suffices h : aipGridBlockSpec.valAt J a ((aipGridBlockSpec.globArs J.size).length + v.val)
        (aipGridBlockSpec.vert_lt J v.isLt) (aipGridBlockSpec.blockArs_getD_vert J v.isLt) ∈
        (aipGridInterp.dom.quot aipGridDesc).pred by exact h
    have hO : ∀ r : AIPElem 2,
        (quotMk aipGridDesc).toFun r =
          aipGridBlockSpec.valAt J a 0
            (aipGridBlockSpec.glob_lt J (by simp [aipGridBlockSpec])) rfl →
        r.val 0 = 1 := by
      intro r hr
      have hEq := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (aipGridBlockSpec.mem_blockEqs_glob J List.mem_cons_self) (n₁ := 2) (n₂ := 2) rfl rfl
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq
      exact aipGrid_quot_O_of_fix hEq r hr
    let L := ((aipGridBlockSpec.steps J).getD v.val []).length
    have hstepU : ∀ s (hs : s ≤ L),
        aipGridBlockSpec.valAt J a (aipGridBlockSpec.nodeIdx J v.val s)
          (aipGridBlockSpec.nodeIdx_lt J v.isLt hs)
          (aipGridBlockSpec.blockArs_getD_node J v.isLt hs) ∈
          (aipGridInterp.dom.quot aipGridDesc).pred := by
      intro s
      induction s with
      | zero =>
        intro hs0
        set x0 := aipGridBlockSpec.valAt J a (aipGridBlockSpec.nodeIdx J v.val 0)
          (aipGridBlockSpec.nodeIdx_lt J v.isLt hs0)
          (aipGridBlockSpec.blockArs_getD_node J v.isLt hs0)
        obtain ⟨r, hr⟩ := Quotient.exists_rep x0
        change (quotMk aipGridDesc).toFun r = x0 at hr
        have hEq := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
          (e := ((aipGridBlockSpec.nodeIdx J v.val 0, aipGridBlockSpec.nodeIdx J v.val 0), [0, 0]))
          (aipGridBlockSpec.mem_blockEqs_origin J v (by simp [aipGridBlockSpec]))
          (n₁ := 2) (n₂ := 2)
          (aipGridBlockSpec.blockArs_getD_node J v.isLt hs0)
          (aipGridBlockSpec.blockArs_getD_node J v.isLt hs0)
        have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
            (fun y hy => by change y < 2; simp at hy; omega) =
            (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
        dsimp only at hEq; rw [hm] at hEq
        exact ⟨r, ⟨0, 0, aipGrid_quot_O_of_fix hEq r hr⟩, hr⟩
      | succ s ih =>
        intro hs1
        have hs : s < L := by omega
        obtain ⟨ry, hryU, hryEq⟩ := ih (le_of_lt hs)
        set t := ((aipGridBlockSpec.steps J).getD v.val []).getD s 0
        have hMemG : ∀ e ∈ (aipGridBlockSpec.stepAt t).eqs,
            ((e.lhs.resolve (aipGridBlockSpec.nodeIdx J v.val s)
                (aipGridBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipGridBlockSpec.stepAuxBase J v.val s),
              e.rhs.resolve (aipGridBlockSpec.nodeIdx J v.val s)
                (aipGridBlockSpec.nodeIdx J v.val (s + 1)) 0
                (aipGridBlockSpec.stepAuxBase J v.val s)), e.map) ∈
            aipGridBlockSpec.blockEqs J := fun e he =>
          aipGridBlockSpec.mem_blockEqs_step J v hs (List.mem_map.mpr ⟨e, he, rfl⟩)
        by_cases ht1 : t = 1
        · have harAux : (aipGridBlockSpec.blockArs J).getD
              (aipGridBlockSpec.stepAuxBase J v.val s) 0 = (5 : ℕ+).val :=
            (aipGridBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)).trans
              (by change (aipGridBlockSpec.stepAt t).auxArs.getD 0 0 = 5; rw [ht1]; rfl)
          set z := aipGridBlockSpec.valAt J a (aipGridBlockSpec.stepAuxBase J v.val s)
            (by simpa using aipGridBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide)) harAux
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
          change (quotMk aipGridDesc).toFun rz = z at hrzEq
          have hE0 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.ref, .aux 0, [0, 1, 1, 0, 1]⟩
              (by rw [ht1, aipGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hE1 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.ref, .aux 0, [1, 0, 1, 0, 1]⟩
              (by rw [ht1, aipGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hE2 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.ref, .aux 0, [1, 1, 0, 0, 1]⟩
              (by rw [ht1, aipGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            rfl harAux
          have hEprev := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.prev, .aux 0, [0, 1, 1, 1, 1]⟩
              (by rw [ht1, aipGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            (aipGridBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs)) harAux
          have hEnext := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 0, 0, 1, 1]⟩
              (by rw [ht1, aipGridBlockSpec_stepAt_1]; simp)) (n₁ := 2) (n₂ := 5)
            (aipGridBlockSpec.blockArs_getD_node J v.isLt hs1) harAux
          have hm0 : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE2c0 := by funext k; fin_cases k <;> rfl
          have hm1 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE2c1 := by funext k; fin_cases k <;> rfl
          have hm2 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE2c2 := by funext k; fin_cases k <;> rfl
          have hmP : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE2p0 := by funext k; fin_cases k <;> rfl
          have hmN : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE2p1 := by funext k; fin_cases k <;> rfl
          have hr0 := hO (aipMinion.minor rz agMapE2c0) (by
            change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm0]; exact hE0.symm)
          have hr1 := hO (aipMinion.minor rz agMapE2c1) (by
            change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm1]; exact hE1.symm)
          have hr2 := hO (aipMinion.minor rz agMapE2c2) (by
            change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm2]; exact hE2.symm)
          erw [aipGrid_minor_E2_check0] at hr0; erw [aipGrid_minor_E2_check1] at hr1
          erw [aipGrid_minor_E2_check2] at hr2
          have heqY : descEquiv aipGridDesc ry (aipMinion.minor rz agMapE2p0) := by
            apply (quotMk_eq_iff aipGridDesc).mp
            dsimp only at hEprev
            exact hryEq.trans (hEprev.trans
              ((congrArg (fun u => (quotMinion aipGridDesc).minor u _) hrzEq.symm).trans
                (congrArg ((quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz)) hmP)))
          obtain ⟨m', n', hmn⟩ := aipGridInterp_isDescStable.1 heqY hryU
          erw [aipGrid_minor_E2_p0] at hmn
          refine ⟨aipMinion.minor rz agMapE2p1, ⟨m', n' + 1, ?_⟩, ?_⟩
          · erw [aipGrid_minor_E2_p1]; rw [pow_succ]; push_cast at hmn ⊢; linarith
          · change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hmN]; exact hEnext.symm
        · have hstep0 : aipGridBlockSpec.stepAt t = aipGridBlockSpec.defaultStep := by
            match ht : t with
            | 0 => exact aipGridBlockSpec_stepAt_0
            | 1 => exact (ht1 rfl).elim
            | k + 2 => exact aipGridBlockSpec_stepAt_add2 k
          have harAux : (aipGridBlockSpec.blockArs J).getD
              (aipGridBlockSpec.stepAuxBase J v.val s) 0 = (4 : ℕ+).val :=
            (aipGridBlockSpec.blockArs_getD_stepAux J v.isLt hs (k := 0) (by decide)).trans
              (by rw [hstep0]; rfl)
          set z := aipGridBlockSpec.valAt J a (aipGridBlockSpec.stepAuxBase J v.val s)
            (by simpa using aipGridBlockSpec.stepAux_lt J v.isLt hs (k := 0) (by decide)) harAux
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep z
          change (quotMk aipGridDesc).toFun rz = z at hrzEq
          have hE0 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.ref, .aux 0, [0, 1, 0, 1]⟩ (by rw [hstep0]; simp [aipGridBlockSpec]))
            (n₁ := 2) (n₂ := 4) rfl harAux
          have hE1 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.ref, .aux 0, [1, 0, 0, 1]⟩ (by rw [hstep0]; simp [aipGridBlockSpec]))
            (n₁ := 2) (n₂ := 4) rfl harAux
          have hEprev := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.prev, .aux 0, [0, 1, 1, 1]⟩ (by rw [hstep0]; simp [aipGridBlockSpec]))
            (n₁ := 2) (n₂ := 4)
            (aipGridBlockSpec.blockArs_getD_node J v.isLt (le_of_lt hs)) harAux
          have hEnext := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
            (hMemG ⟨.next, .aux 0, [0, 0, 1, 1]⟩ (by rw [hstep0]; simp [aipGridBlockSpec]))
            (n₁ := 2) (n₂ := 4)
            (aipGridBlockSpec.blockArs_getD_node J v.isLt hs1) harAux
          have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE1c0 := by funext k; fin_cases k <;> rfl
          have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE1c1 := by funext k; fin_cases k <;> rfl
          have hmP : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE1p0 := by funext k; fin_cases k <;> rfl
          have hmN : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
              (fun y hy => by change y < 2; simp at hy; omega) =
              agMapE1p1 := by funext k; fin_cases k <;> rfl
          have hr0 := hO (aipMinion.minor rz agMapE1c0) (by
            change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm0]; exact hE0.symm)
          have hr1 := hO (aipMinion.minor rz agMapE1c1) (by
            change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hm1]; exact hE1.symm)
          erw [aipGrid_minor_E1_check0] at hr0; erw [aipGrid_minor_E1_check1] at hr1
          have heqY : descEquiv aipGridDesc ry (aipMinion.minor rz agMapE1p0) := by
            apply (quotMk_eq_iff aipGridDesc).mp
            dsimp only at hEprev
            exact hryEq.trans (hEprev.trans
              ((congrArg (fun u => (quotMinion aipGridDesc).minor u _) hrzEq.symm).trans
                (congrArg ((quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz)) hmP)))
          obtain ⟨m', n', hmn⟩ := aipGridInterp_isDescStable.1 heqY hryU
          erw [aipGrid_minor_E1_p0] at hmn
          refine ⟨aipMinion.minor rz agMapE1p1, ⟨m' + 1, n', ?_⟩, ?_⟩
          · erw [aipGrid_minor_E1_p1]; rw [pow_succ]; push_cast at hmn ⊢; linarith
          · change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun rz) _ = _
            rw [hrzEq, ← hmN]; exact hEnext.symm
    have hL := hstepU L le_rfl
    have hnodeL : aipGridBlockSpec.nodeIdx J v.val L =
        (aipGridBlockSpec.globArs J.size).length + v.val :=
      aipGridBlockSpec.nodeIdx_length J v.val
    have hvalEq : ∀ {i₁ i₂} (hi₁ : i₁ < (aipGridBlockSpec.blockArs J).length)
        (hi₂ : i₂ < (aipGridBlockSpec.blockArs J).length)
        (ha₁ : (aipGridBlockSpec.blockArs J).getD i₁ 0 = aipGridBlockSpec.domAr.val)
        (ha₂ : (aipGridBlockSpec.blockArs J).getD i₂ 0 = aipGridBlockSpec.domAr.val),
        i₁ = i₂ →
        aipGridBlockSpec.valAt J a i₁ hi₁ (n := aipGridBlockSpec.domAr) ha₁ =
        aipGridBlockSpec.valAt J a i₂ hi₂ (n := aipGridBlockSpec.domAr) ha₂ := by
      intro _ _ _ _ _ _ he; subst he; rfl
    exact hvalEq _ _ _ _ hnodeL ▸ hL
  refR a R r := by
    have hO : ∀ x : AIPElem 2,
        (quotMk aipGridDesc).toFun x =
          aipGridBlockSpec.valAt J a 0
            (aipGridBlockSpec.glob_lt J (by simp [aipGridBlockSpec])) rfl →
        x.val 0 = 1 := by
      intro x hx
      have hEq := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (aipGridBlockSpec.mem_blockEqs_glob J List.mem_cons_self) (n₁ := 2) (n₂ := 2) rfl rfl
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq
      exact aipGrid_quot_O_of_fix hEq x hx
    cases R with
    | O =>
      have h0O : 0 < aipGridBlockSpec.relStride .O := aipGridBlockSpec.relStride_pos .O
      have harO : (aipGridBlockSpec.blockArs J).getD
          (aipGridBlockSpec.relBase J .O r.val) 0 = (2 : ℕ+).val := by
        simpa [aipGridBlockSpec] using aipGridBlockSpec.blockArs_getD_rel J .O r.isLt (j := 0) h0O
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipGridBlockSpec.valAt J a
        (aipGridBlockSpec.relBase J .O r.val)
        (by simpa using aipGridBlockSpec.rel_lt J .O r.isLt (j := 0) h0O) (n := 2) harO)
      change (quotMk aipGridDesc).toFun x = _ at hx
      have hEq := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((aipGridBlockSpec.relBase J .O r.val, aipGridBlockSpec.relBase J .O r.val), [0, 0]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .O r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 2)
        harO harO
      have hm : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) := by funext k; fin_cases k <;> rfl
      dsimp only at hEq; rw [hm] at hEq
      exact ⟨x, aipGrid_quot_O_of_fix hEq x hx, hx⟩
    | E1 =>
      have h0E1 : 0 < aipGridBlockSpec.relStride .E1 := aipGridBlockSpec.relStride_pos .E1
      have harE1 : (aipGridBlockSpec.blockArs J).getD
          (aipGridBlockSpec.relBase J .E1 r.val) 0 = (4 : ℕ+).val := by
        simpa [aipGridBlockSpec] using aipGridBlockSpec.blockArs_getD_rel J .E1 r.isLt (j := 0) h0E1
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipGridBlockSpec.valAt J a
        (aipGridBlockSpec.relBase J .E1 r.val)
        (by simpa using aipGridBlockSpec.rel_lt J .E1 r.isLt (j := 0) h0E1) (n := 4) harE1)
      change (quotMk aipGridDesc).toFun x = _ at hx
      have hEq0 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipGridBlockSpec.relBase J .E1 r.val), [0, 1, 0, 1]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE1
      have hEq1 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipGridBlockSpec.relBase J .E1 r.val), [1, 0, 0, 1]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .E1 r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 4)
        rfl harE1
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = agMapE1c0 := by
        funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = agMapE1c1 := by
        funext k; fin_cases k <;> rfl
      have hx0 := hO (aipMinion.minor x agMapE1c0) (by
        change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun x) _ = _
        erw [hx, ← hm0]; exact hEq0.symm)
      have hx1 := hO (aipMinion.minor x agMapE1c1) (by
        change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun x) _ = _
        erw [hx, ← hm1]; exact hEq1.symm)
      erw [aipGrid_minor_E1_check0] at hx0; erw [aipGrid_minor_E1_check1] at hx1
      exact ⟨x, ⟨by omega, hx0⟩, hx⟩
    | E2 =>
      have h0E2 : 0 < aipGridBlockSpec.relStride .E2 := aipGridBlockSpec.relStride_pos .E2
      have harE2 : (aipGridBlockSpec.blockArs J).getD
          (aipGridBlockSpec.relBase J .E2 r.val) 0 = (5 : ℕ+).val := by
        simpa [aipGridBlockSpec] using aipGridBlockSpec.blockArs_getD_rel J .E2 r.isLt (j := 0) h0E2
      obtain ⟨x, hx⟩ := Quotient.exists_rep (aipGridBlockSpec.valAt J a
        (aipGridBlockSpec.relBase J .E2 r.val)
        (by simpa using aipGridBlockSpec.rel_lt J .E2 r.isLt (j := 0) h0E2) (n := 5) harE2)
      change (quotMk aipGridDesc).toFun x = _ at hx
      have hEq0 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipGridBlockSpec.relBase J .E2 r.val), [0, 1, 1, 0, 1]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hEq1 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipGridBlockSpec.relBase J .E2 r.val), [1, 0, 1, 0, 1]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hEq2 := aipGridBlockSpec.valAt_eq_of_mem_blockEqs J a
        (e := ((0, aipGridBlockSpec.relBase J .E2 r.val), [1, 1, 0, 0, 1]))
        (aipGridBlockSpec.mem_blockEqs_relGadget J .E2 r (by simp [aipGridBlockSpec]))
        (n₁ := 2) (n₂ := 5)
        rfl harE2
      have hm0 : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = agMapE2c0 := by
        funext k; fin_cases k <;> rfl
      have hm1 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = agMapE2c1 := by
        funext k; fin_cases k <;> rfl
      have hm2 : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) = agMapE2c2 := by
        funext k; fin_cases k <;> rfl
      have hx0 := hO (aipMinion.minor x agMapE2c0) (by
        change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun x) _ = _
        erw [hx, ← hm0]; exact hEq0.symm)
      have hx1 := hO (aipMinion.minor x agMapE2c1) (by
        change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun x) _ = _
        erw [hx, ← hm1]; exact hEq1.symm)
      have hx2 := hO (aipMinion.minor x agMapE2c2) (by
        change (quotMinion aipGridDesc).minor ((quotMk aipGridDesc).toFun x) _ = _
        erw [hx, ← hm2]; exact hEq2.symm)
      erw [aipGrid_minor_E2_check0] at hx0; erw [aipGrid_minor_E2_check1] at hx1
      erw [aipGrid_minor_E2_check2] at hx2
      exact ⟨x, ⟨by omega, by omega, hx0⟩, hx⟩
  has_compat := aipGridBlockSpec.has_compat_of_proj aipGridInterp
    (fun R => by cases R <;> rfl)
    (fun R i k => by cases R <;> fin_cases i <;> fin_cases k <;> rfl) J

private theorem aipGrid_origSat (x : AIPElem 2) (hx : x = aipOne2)
    (refEl : Σ n : ℕ+, aipMinion.Elem n) (globVals : List (Σ n : ℕ+, aipMinion.Elem n))
    (hOneFix : aipOne2 = aipMinion.minor aipOne2
      (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    aipGridBlockSpec.originGadget.Sat ⟨2, x⟩ ⟨2, x⟩ refEl globVals [] := by
  subst hx
  intro e he
  simp only [aipGridBlockSpec, List.mem_singleton] at he; subst he
  exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩

private theorem aipGrid_stepSat0 (m : ℤ) (t : ℕ) (ht : t = 0)
    (nextEl : AIPElem 2) (hnext : nextEl = aipElem2 (2 * m))
    (refEl : Σ n : ℕ+, aipMinion.Elem n) (href : refEl = ⟨2, aipOne2⟩)
    (aux : List (Σ n : ℕ+, aipMinion.Elem n)) (haux : aux = [⟨4, aipGridE1Elem m⟩])
    (hE1c0 : aipOne2 = aipMinion.minor (aipGridE1Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1c1 : aipOne2 = aipMinion.minor (aipGridE1Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1p0 : aipElem2 m = aipMinion.minor (aipGridE1Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE1p1 : aipElem2 (2 * m) = aipMinion.minor (aipGridE1Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    (aipGridBlockSpec.stepAt t).Sat ⟨2, aipElem2 m⟩ ⟨2, nextEl⟩ refEl [⟨2, aipOne2⟩] aux := by
  subst ht; subst hnext; subst href; subst haux
  intro e he
  rw [aipGridBlockSpec_stepAt_0] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c1⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1p0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1p1⟩

private theorem aipGrid_stepSat1 (m : ℤ) (t : ℕ) (ht : t = 1)
    (nextEl : AIPElem 2) (hnext : nextEl = aipElem2 (3 * m))
    (refEl : Σ n : ℕ+, aipMinion.Elem n) (href : refEl = ⟨2, aipOne2⟩)
    (aux : List (Σ n : ℕ+, aipMinion.Elem n)) (haux : aux = [⟨5, aipGridE2Elem m⟩])
    (hE2c0 : aipOne2 = aipMinion.minor (aipGridE2Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2c1 : aipOne2 = aipMinion.minor (aipGridE2Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2c2 : aipOne2 = aipMinion.minor (aipGridE2Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2p0 : aipElem2 m = aipMinion.minor (aipGridE2Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega)))
    (hE2p1 : aipElem2 (3 * m) = aipMinion.minor (aipGridE2Elem m)
      (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
        (fun y hy => by change y < 2; simp at hy; omega))) :
    (aipGridBlockSpec.stepAt t).Sat ⟨2, aipElem2 m⟩ ⟨2, nextEl⟩ refEl [⟨2, aipOne2⟩] aux := by
  subst ht; subst hnext; subst href; subst haux
  intro e he
  rw [aipGridBlockSpec_stepAt_1] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c1⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c2⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2p0⟩
  · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2p1⟩

/-- 5-ary `Σ_Γ`-pattern over `M_AIP` for the 2-ary grid interpretation (`main.tex:1678-1697`). -/
def aipGridPattern : Pattern gridSig aipMinion aipGridInterp aipGridDesc 5 where
  stable := aipGridInterp_isDescStable
  inst := aipGridPatternInst
  cond_poly := aipGridBlockSpec.computableInPolyTime_blockCond
  varV_poly := aipGridBlockSpec.computableInPolyTime_blockVarV
  sat_of_hasHom J hHom := by
    have hGrid : HasHom J.toRelStruct gridStruct := ⟨aipGridProj.comp hHom.some⟩
    obtain ⟨hLen, hBnd, F, hF⟩ := gridCoordsPoly_spec J hGrid
    let coord (v : Fin J.size) : ℕ × ℕ := (gridCoordsPoly J).getD v.val (1, 1)
    have hPos : ∀ v : Fin J.size, 1 ≤ (coord v).1 ∧ 1 ≤ (coord v).2 := fun v =>
      ⟨(hBnd v.val v.isLt).1, (hBnd v.val v.isLt).2.2.1⟩
    have hStepsEq : ∀ v : Fin J.size, (aipGridBlockSpec.steps J).getD v.val [] =
        (List.range ((coord v).1 - 1)).map (fun _ => 0) ++
        (List.range ((coord v).2 - 1)).map (fun _ => 1) := by
      intro v; simp only [aipGridBlockSpec, aipWarmupBlockSpec_steps, coord]
      rw [List.getD_eq_getElem _ _ (by simp [hLen, v.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ (by rw [hLen]; exact v.isLt)]
    have hStepLen : ∀ v : Fin J.size, ((aipGridBlockSpec.steps J).getD v.val []).length =
        ((coord v).1 - 1) + ((coord v).2 - 1) := by intro v; rw [hStepsEq v]; simp
    let nodeCoord (v : Fin J.size) (s : ℕ) : ℕ × ℕ :=
      if s ≤ (coord v).1 - 1 then (1 + s, 1) else ((coord v).1, 1 + (s - ((coord v).1 - 1)))
    have hNode0 : ∀ v : Fin J.size, nodeCoord v 0 = (1, 1) := fun v => by simp [nodeCoord]
    have hNodeEnd : ∀ v : Fin J.size,
        nodeCoord v ((aipGridBlockSpec.steps J).getD v.val []).length = coord v := by
      intro v; rw [hStepLen v]; have hp := hPos v; dsimp only [nodeCoord]
      split_ifs with h
      · have h2 : (coord v).2 - 1 = 0 := by omega
        ext <;> omega
      · ext <;> omega
    let ptVal (p : ℕ × ℕ) : ℤ := ((2 ^ (p.1 - 1) * 3 ^ (p.2 - 1) : ℕ) : ℤ)
    let vertVal (v : Fin J.size) : AIPElem 2 := aipElem2 (ptVal (coord v))
    let relVal : (R : gridSig.Sym) → Fin (J.rels R).length → AIPElem (aipGridBlockSpec.relAr R)
      | .O, _ => aipOne2
      | .E1, r => aipGridE1Elem (ptVal (coord ((J.rels .E1)[r.val] 0)))
      | .E2, r => aipGridE2Elem (ptVal (coord ((J.rels .E2)[r.val] 0)))
    have hOneFix : aipOne2 = aipMinion.minor aipOne2
        (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := by
      apply aipElem2_eq_of_val0; rw [aipMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) =>
          rawMinorMap (n₁ := 2) (n₂ := 2) [0, 0] rfl
            (fun y hy => by change y < 2; simp at hy; omega) j = 0) =
          Finset.univ := Finset.filter_true_of_mem (fun j _ => by fin_cases j <;> rfl)
      rw [hf]; exact aipOne2.sum_eq.symm
    have hE1c0 : ∀ m : ℤ, aipOne2 = aipMinion.minor (aipGridE1Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE1c0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E1_check0]; simp [aipGridE1Elem])
    have hE1c1 : ∀ m : ℤ, aipOne2 = aipMinion.minor (aipGridE1Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE1c1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E1_check1]; simp [aipGridE1Elem])
    have hE1p0 : ∀ m : ℤ, aipElem2 m = aipMinion.minor (aipGridE1Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE1p0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by rw [aipGrid_minor_E1_p0]; rfl)
    have hE1p1 : ∀ m : ℤ, aipElem2 (2 * m) = aipMinion.minor (aipGridE1Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE1p1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E1_p1]; simp [aipGridE1Elem]; ring)
    have hE2c0 : ∀ m : ℤ, aipOne2 = aipMinion.minor (aipGridE2Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE2c0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E2_check0]; simp [aipGridE2Elem])
    have hE2c1 : ∀ m : ℤ, aipOne2 = aipMinion.minor (aipGridE2Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 0, 1, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE2c1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E2_check1]; simp [aipGridE2Elem])
    have hE2c2 : ∀ m : ℤ, aipOne2 = aipMinion.minor (aipGridE2Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [1, 1, 0, 0, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE2c2 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E2_check2]; simp [aipGridE2Elem])
    have hE2p0 : ∀ m : ℤ, aipElem2 m = aipMinion.minor (aipGridE2Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 1, 1, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE2p0 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by rw [aipGrid_minor_E2_p0]; rfl)
    have hE2p1 : ∀ m : ℤ, aipElem2 (3 * m) = aipMinion.minor (aipGridE2Elem m)
        (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega)) := fun m => by
      have hm : rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] rfl
          (fun y hy => by change y < 2; simp at hy; omega) =
          agMapE2p1 := by funext k; fin_cases k <;> rfl
      rw [hm]; exact aipElem2_eq_of_val0 (by
        rw [aipGrid_minor_E2_p1]; simp [aipGridE2Elem]; ring)
    have hTagEq : ∀ v : Fin J.size, ∀ s : Fin ((aipGridBlockSpec.steps J).getD v.val []).length,
        ((aipGridBlockSpec.steps J).getD v.val []).getD s.val 0 =
          if s.val < (coord v).1 - 1 then 0 else 1 := by
      intro v s
      rw [List.getD_eq_getElem _ _ s.isLt]
      have hse := hStepsEq v
      have hlt : s.val < ((List.range ((coord v).1 - 1)).map (fun _ => 0) ++
          (List.range ((coord v).2 - 1)).map (fun _ => 1)).length := by rw [← hse]; exact s.isLt
      have hcongr : ∀ {l₁ l₂ : List ℕ} (he : l₁ = l₂) {i} (h1 : i < l₁.length)
          (h2 : i < l₂.length), l₁[i]'h1 = l₂[i]'h2 := by
        intro _ _ he _ _ _; subst he; rfl
      rw [hcongr hse s.isLt hlt]
      split_ifs with hs1
      · rw [List.getElem_append_left (by simp [hs1])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp
    refine ⟨aipGridBlockSpec.blockAssign_of_sections J
      [⟨2, aipOne2⟩] rfl vertVal relVal
      (fun _ _ => []) (fun R _ => by cases R <;> rfl)
      (fun _ => []) (fun _ => rfl)
      (fun v s => aipElem2 (ptVal (nodeCoord v s.val)))
      (fun v s => if s.val < (coord v).1 - 1 then [⟨4, aipGridE1Elem (ptVal (nodeCoord v s.val))⟩]
                  else [⟨5, aipGridE2Elem (ptVal (nodeCoord v s.val))⟩])
      (fun v s => by
        rw [hTagEq v s]
        split_ifs <;> rfl)
      ?_ ?_ ?_ ?_ ?_⟩
    · intro e he
      simp only [aipGridBlockSpec, List.mem_singleton] at he; subst he
      exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩
    · intro R r i
      cases R with
      | O =>
        fin_cases i
        have hFO : F.toFun ((J.rels .O)[r.val] 0) = ⟨1, 1⟩ :=
          F.map_rel .O (J.rels .O)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .O)[r.val] 0)
        have h1 : (coord ((J.rels .O)[r.val] 0)).1 = 1 := by rw [← hF0.1, hFO]; rfl
        have h2 : (coord ((J.rels .O)[r.val] 0)).2 = 1 := by rw [← hF0.2, hFO]; rfl
        have hmid : rawMinorMap (n₁ := 2) (n₂ := 2) [0, 1] rfl
            (fun y hy => by change y < 2; simp at hy; omega) = id := by
          funext k; fin_cases k <;> rfl
        change aipElem2 (ptVal (coord ((J.rels .O)[r.val] 0))) =
          aipMinion.minor aipOne2 (rawMinorMap (n₁ := 2) (n₂ := 2) [0, 1] _ _)
        dsimp only [ptVal]; rw [h1, h2, hmid]; erw [aipMinion.minor_id]
        exact aipElem2_eq_of_val0 rfl
      | E1 =>
        have hFE : F.toFun ((J.rels .E1)[r.val] 1) =
            ⟨(F.toFun ((J.rels .E1)[r.val] 0)).fst + 1, (F.toFun ((J.rels .E1)[r.val] 0)).snd⟩ :=
          F.map_rel .E1 (J.rels .E1)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E1)[r.val] 0); have hF1 := hF ((J.rels .E1)[r.val] 1)
        fin_cases i
        · exact hE1p0 _
        · have hx : (coord ((J.rels .E1)[r.val] 1)).1 - 1 =
              ((coord ((J.rels .E1)[r.val] 0)).1 - 1) + 1 := by
            rw [← hF0.1, ← hF1.1, hFE]; dsimp only
            rw [PNat.add_coe, PNat.val_ofNat]
            have := (F.toFun ((J.rels .E1)[r.val] 0)).fst.pos; omega
          have hy : (coord ((J.rels .E1)[r.val] 1)).2 = (coord ((J.rels .E1)[r.val] 0)).2 := by
            rw [← hF0.2, ← hF1.2, hFE]
          have hpt : ptVal (coord ((J.rels .E1)[r.val] 1)) =
              2 * ptVal (coord ((J.rels .E1)[r.val] 0)) := by
            dsimp only [ptVal]; rw [hx, hy, pow_succ]; push_cast; ring
          change aipElem2 (ptVal (coord ((J.rels .E1)[r.val] 1))) =
            aipMinion.minor (aipGridE1Elem (ptVal (coord ((J.rels .E1)[r.val] 0))))
              (rawMinorMap (n₁ := 2) (n₂ := 4) [0, 0, 1, 1] _ _)
          rw [hpt]; exact hE1p1 _
      | E2 =>
        have hFE : F.toFun ((J.rels .E2)[r.val] 1) =
            ⟨(F.toFun ((J.rels .E2)[r.val] 0)).fst, (F.toFun ((J.rels .E2)[r.val] 0)).snd + 1⟩ :=
          F.map_rel .E2 (J.rels .E2)[r.val] (List.getElem_mem r.isLt)
        have hF0 := hF ((J.rels .E2)[r.val] 0); have hF1 := hF ((J.rels .E2)[r.val] 1)
        fin_cases i
        · exact hE2p0 _
        · have hx : (coord ((J.rels .E2)[r.val] 1)).1 = (coord ((J.rels .E2)[r.val] 0)).1 := by
            rw [← hF0.1, ← hF1.1, hFE]
          have hy : (coord ((J.rels .E2)[r.val] 1)).2 - 1 =
              ((coord ((J.rels .E2)[r.val] 0)).2 - 1) + 1 := by
            rw [← hF0.2, ← hF1.2, hFE]; dsimp only
            rw [PNat.add_coe, PNat.val_ofNat]
            have := (F.toFun ((J.rels .E2)[r.val] 0)).snd.pos; omega
          have hpt : ptVal (coord ((J.rels .E2)[r.val] 1)) =
              3 * ptVal (coord ((J.rels .E2)[r.val] 0)) := by
            dsimp only [ptVal]; rw [hx, hy, pow_succ]; push_cast; ring
          change aipElem2 (ptVal (coord ((J.rels .E2)[r.val] 1))) =
            aipMinion.minor (aipGridE2Elem (ptVal (coord ((J.rels .E2)[r.val] 0))))
              (rawMinorMap (n₁ := 2) (n₂ := 5) [0, 0, 0, 1, 1] _ _)
          rw [hpt]; exact hE2p1 _
    · intro R r; dsimp only
      cases R with
      | O =>
        intro e he; simp only [aipGridBlockSpec, List.mem_singleton] at he; subst he
        exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hOneFix⟩
      | E1 =>
        intro e he
        simp only [aipGridBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c0 _⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE1c1 _⟩
      | E2 =>
        intro e he
        simp only [aipGridBlockSpec, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c0 _⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c1 _⟩
        · exact ⟨rfl, fun y hy => by change y < 2; simp at hy; omega, hE2c2 _⟩
    · intro v; dsimp only
      have hn0 : (if h0 : 0 < ((aipGridBlockSpec.steps J).getD v.val []).length then
          aipElem2 (ptVal (nodeCoord v 0)) else vertVal v) = aipOne2 := by
        by_cases h0 : 0 < ((aipGridBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left h0, hNode0]; exact aipElem2_eq_of_val0 rfl
        · rw [dite_eq_right h0]
          have hL0 : ((aipGridBlockSpec.steps J).getD v.val []).length = 0 := by omega
          have heq := hNodeEnd v; rw [hL0, hNode0] at heq
          dsimp only [vertVal]; rw [← heq]; exact aipElem2_eq_of_val0 rfl
      exact aipGrid_origSat _ hn0 _ _ hOneFix
    · intro v s; dsimp only
      have hnextEq : (if hs1 : s.val + 1 < ((aipGridBlockSpec.steps J).getD v.val []).length then
          aipElem2 (ptVal (nodeCoord v (s.val + 1))) else vertVal v) =
          aipElem2 (ptVal (nodeCoord v (s.val + 1))) := by
        by_cases hs1 : s.val + 1 < ((aipGridBlockSpec.steps J).getD v.val []).length
        · rw [dite_eq_left hs1]
        · rw [dite_eq_right hs1]
          have hEqL : s.val + 1 = ((aipGridBlockSpec.steps J).getD v.val []).length := by
            have := s.isLt; omega
          dsimp only [vertVal]; rw [hEqL, hNodeEnd]
      by_cases hs1 : s.val < (coord v).1 - 1
      · have ht0 : ((aipGridBlockSpec.steps J).getD v.val []).getD s.val 0 = 0 := by
          rw [hTagEq v s, ite_eq_left hs1]
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1 + 1, (nodeCoord v s.val).2) := by
          simp only [nodeCoord, show s.val ≤ (coord v).1 - 1 by omega,
            show s.val + 1 ≤ (coord v).1 - 1 by omega, ↓reduceIte]
          ext <;> omega
        have hncPos : 1 ≤ (nodeCoord v s.val).1 := by
          dsimp only [nodeCoord]; split_ifs <;> [omega; exact (hPos v).1]
        have hpt : ptVal (nodeCoord v (s.val + 1)) = 2 * ptVal (nodeCoord v s.val) := by
          rw [hnc1]; dsimp only [ptVal]
          have hsub : (nodeCoord v s.val).1 + 1 - 1 = ((nodeCoord v s.val).1 - 1) + 1 := by omega
          rw [hsub, pow_succ]; push_cast; ring
        have haux : (if s.val < (coord v).1 - 1 then
            ([⟨4, aipGridE1Elem (ptVal (nodeCoord v s.val))⟩] :
              List (Σ n : ℕ+, aipMinion.Elem n))
            else [⟨5, aipGridE2Elem (ptVal (nodeCoord v s.val))⟩]) =
            [⟨4, aipGridE1Elem (ptVal (nodeCoord v s.val))⟩] := by rw [ite_eq_left hs1]
        exact aipGrid_stepSat0 _ _ ht0 _ (hnextEq.trans (congrArg aipElem2 hpt)) _ rfl _ haux
          (hE1c0 _) (hE1c1 _) (hE1p0 _) (hE1p1 _)
      · have ht1 : ((aipGridBlockSpec.steps J).getD v.val []).getD s.val 0 = 1 := by
          rw [hTagEq v s, ite_eq_right hs1]
        have hnc1 : nodeCoord v (s.val + 1) =
            ((nodeCoord v s.val).1, (nodeCoord v s.val).2 + 1) := by
          by_cases heq : s.val = (coord v).1 - 1
          · have hp := hPos v
            simp only [nodeCoord, heq, le_refl, ↓reduceIte,
              show ¬ ((coord v).1 - 1 + 1 ≤ (coord v).1 - 1) by omega]
            ext <;> omega
          · simp only [nodeCoord, show ¬ (s.val ≤ (coord v).1 - 1) by omega,
              show ¬ (s.val + 1 ≤ (coord v).1 - 1) by omega, ↓reduceIte]
            ext <;> omega
        have hncPos : 1 ≤ (nodeCoord v s.val).2 := by
          dsimp only [nodeCoord]; split_ifs <;> omega
        have hpt : ptVal (nodeCoord v (s.val + 1)) = 3 * ptVal (nodeCoord v s.val) := by
          rw [hnc1]; dsimp only [ptVal]
          have hsub : (nodeCoord v s.val).2 + 1 - 1 = ((nodeCoord v s.val).2 - 1) + 1 := by omega
          rw [hsub, pow_succ]; push_cast; ring
        have haux : (if s.val < (coord v).1 - 1 then
            ([⟨4, aipGridE1Elem (ptVal (nodeCoord v s.val))⟩] :
              List (Σ n : ℕ+, aipMinion.Elem n))
            else [⟨5, aipGridE2Elem (ptVal (nodeCoord v s.val))⟩]) =
            [⟨5, aipGridE2Elem (ptVal (nodeCoord v s.val))⟩] := by rw [ite_eq_right hs1]
        exact aipGrid_stepSat1 _ _ ht1 _ (hnextEq.trans (congrArg aipElem2 hpt)) _ rfl _ haux
          (hE2c0 _) (hE2c1 _) (hE2c2 _) (hE2p0 _) (hE2p1 _)

/-- **Theorem `th:AIP_main`** (`main.tex:468-478, 1362-1698`):
1. The family `sPCSP_AIP(K_4^5, B)` over templates in `S^AIP_4` is `TFNP`-hard;
2. The family `sPCSP_AIP(K_2^5, B)` over templates in `S^AIP_2` is `TFNP₁`-hard;
3. `S^AIP_2` (`RelaxTemplateSet .aip 2`) is undecidable; and
4. There exists a left-Boolean template `(K_2^5, B)` solved by `AIP` for which there is no
   computable minion homomorphism `M_AIP → Pol(K_2^5, B)`. -/
theorem th_AIP_main :
    TFNPHardFamily
      (ι := { B : FinRelStruct (completeSig 4 5) //
        HasMinionHom aipMinion (polMinion (completeStruct 4 5).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 4 5))
      (fun _ => encFinRelStruct (completeSig 4 5))
      (fun B => sPCSPRelax .aip (completeStruct 4 5) B.val) ∧
    TFNP1HardFamily
      (ι := { B : FinRelStruct (completeSig 2 5) //
        HasMinionHom aipMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct) })
      (fun _ => FinRelStruct (completeSig 2 5))
      (fun _ => encFinRelStruct (completeSig 2 5))
      (fun B => sPCSPRelax .aip (completeStruct 2 5) B.val) ∧
    ¬ ComputablePred (RelaxTemplateSet .aip 2) ∧
    ∃ B : FinRelStruct (completeSig 2 5),
      HasMinionHom aipMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct) ∧
      ¬ ∃ H : MinionHom aipMinion (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct),
        Computable (fun p : aipMinion.Total =>
          (⟨p.1, H.toFun p.2⟩ :
            (polMinion (completeStruct 2 5).toRelStruct B.toRelStruct).Total)) := by
  have hfe : FinitelyEquivalent (globalStruct aipGridInterp) gridStruct := fun J =>
    ⟨fun ⟨F⟩ => ⟨aipGridProj.comp F⟩, fun ⟨F⟩ => ⟨aipGridEmbed.comp F⟩⟩
  have har : ∀ k : aipGridDesc.Idx, (aipGridDesc.prop k).ar ≤ 2 := fun k =>
    match k with
    | ⟨0, _⟩ => by change (2 : ℕ+) ≤ 2; decide
    | ⟨1, _⟩ => by change (2 : ℕ+) ≤ 2; decide
  refine ⟨tfnpHard_sPCSP_aip, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨T, hGT⟩, hredG⟩ := tfnp1Hard_sPCSP_grid R hR
    obtain ⟨B, hMPol, hredB⟩ := polyRed_sPCSP_freeStruct_of_pattern aipGridDesc_isFinite
      aipGridPattern (by decide : (2 : ℕ+) ≤ 5) hfe har (by decide) T hGT
    refine ⟨⟨B, hMPol⟩, ?_⟩
    dsimp only
    rw [sPCSPRelax_eq_sPCSP_freeStruct .aip]
    exact hredG.trans hredB
  · exact undecidable_relaxTemplateSet_of_complete (r := 2) (h := 5) aipMinion_elem1_nonempty
      (undecidable_minionHom_of_interpretation aipGridDesc_isFinite
        not_computablePred_homSet_grid aipGridInterp_isInternal hfe (by decide) har (by decide))
  · let _ : Primcodable gridStruct.Dom := inferInstanceAs (Primcodable GridPt)
    obtain ⟨T, hGT, hNoComp⟩ := exists_noncomputable_hom_grid
    exact exists_noncomputable_minionHom_of_interpretation aipGridDesc_isFinite hGT hNoComp
      aipGridInterp_isInternal hfe ⟨aipGridEmbed, computable_aipGridEmbed⟩
      (by decide) har (by decide)

end AIPGrid

end Papers.arxiv_2504_04639
