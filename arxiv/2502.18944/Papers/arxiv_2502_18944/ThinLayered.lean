module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.Basic

/-!
# General `s`-Layer Construction of Thin Proper 2-qBMGs (`Theorem 5.8`)

This module formalizes the general `s`-layer construction (`Example ex:general_case`, `L458-587`)
and `Theorem 5.8` (`the2410204`, `L589-590`) of Annachiara Korchmaros, "Automorphisms and
quotients of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), placed in
`namespace Papers.arxiv_2502_18944` (concrete instantiations for `s = 2, 3` and Figures 6–8
appear in `ThinConstructions.lean`):

1. **Composite bijections (`fBlock`, `gBlock`, `fBlock_comp`, `gBlock_comp`)**: defines the layer
   bijections `f_{i,k} : U_i ≃ W_k` (`i ≤ k`) and `g_{j,d} : W_j ≃ U_d` (`j < d`) from diagonal
   and step bijections, proving composition laws `(eq24102024)` and `(eq24102024A)`.
2. **2-qBMG, properness, and thinness (`layeredTwoQBMG`, `isTwoQBMG_layeredTwoQBMG`,
   `isProperTwoQBMG_layeredTwoQBMG`, `isTwinFree_layeredTwoQBMG`)**: proves that the `s`-layer
   digraph on `2 * m * s` vertices is a thin proper 2-qBMG (`s ≥ 2, m ≥ 1`).
3. **Full color-preserving automorphism group and orbits (`layeredTwoQBMGPermHom`,
   `surjective_layeredTwoQBMGPermHom`, `colorPreservingAutLayeredEquiv`,
   `layeredTwoQBMG_orbitRel_iff`)**: proves via out-neighborhood cardinalities `s - i` and
   `s - 1 - j` that `Equiv.Perm (Fin m) ≃* Aut_I(D)` for `1 ≤ s` and that the `Aut_I`-orbits are
   precisely the `2 * s` layers `U_i` and `W_j`.
4. **Main realization theorem (`exists_proper_thin_twoQBMG_perm_subgroup`)**: formalizes
   `Theorem 5.8` (`the2410204`, `L589-590`).

## Main declarations

- `Papers.arxiv_2502_18944.fBlock`, `Papers.arxiv_2502_18944.gBlock`,
  `Papers.arxiv_2502_18944.fBlock_comp`, `Papers.arxiv_2502_18944.gBlock_comp`
- `Papers.arxiv_2502_18944.layeredTwoQBMG`,
  `Papers.arxiv_2502_18944.isTwoQBMG_layeredTwoQBMG`,
  `Papers.arxiv_2502_18944.isProperTwoQBMG_layeredTwoQBMG`,
  `Papers.arxiv_2502_18944.isTwinFree_layeredTwoQBMG`
- `Papers.arxiv_2502_18944.layeredTwoQBMGPermHom`,
  `Papers.arxiv_2502_18944.injective_layeredTwoQBMGPermHom`,
  `Papers.arxiv_2502_18944.surjective_layeredTwoQBMGPermHom`,
  `Papers.arxiv_2502_18944.colorPreservingAutLayeredEquiv`,
  `Papers.arxiv_2502_18944.layeredTwoQBMGPermHom_range_transitive_blocks`,
  `Papers.arxiv_2502_18944.layeredTwoQBMG_orbitRel_iff`,
  `Papers.arxiv_2502_18944.exists_proper_thin_twoQBMG_perm_subgroup`

## Source correspondence (`main_arxiv.tex`)

- `L458-587` (`Example ex:general_case`, `(eq24102024)`, `(eq24102024A)`): `fBlock`, `gBlock`,
  `fBlock_comp`, `gBlock_comp`, `layeredTwoQBMG`, `isTwoQBMG_layeredTwoQBMG`,
  `isProperTwoQBMG_layeredTwoQBMG`, `isTwinFree_layeredTwoQBMG`, `layeredTwoQBMGPermHom`,
  `colorPreservingAutLayeredEquiv`, `layeredTwoQBMG_orbitRel_iff`.
- `L589-590` (`Theorem the2410204`): `exists_proper_thin_twoQBMG_perm_subgroup`.

## Formalization Notes

None (see `ThinConstructions.lean` for the Figure 8 caption erratum `L571`).
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Composite Block Bijections and `s`-Layer Construction (`Example ex:general_case`) -/

section LayeredConstruction

/-- Auxiliary step-indexed composite bijection `f_{i, i + d} : U_i ≃ W_{i + d}` (`L479-480`). -/
def fStep {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (i : ℕ) : (d : ℕ) → i + d < s → Equiv.Perm (Fin m)
  | 0, hid => fDiag ⟨i, hid⟩
  | d + 1, hid =>
    (fStep fDiag gStep i d (by omega)).trans
      ((gStep ⟨i + d, by omega⟩ (by omega)).trans (fDiag ⟨i + d + 1, hid⟩))

/-- Auxiliary step-indexed composite bijection `g_{j, j + d + 1} : W_j ≃ U_{j + d + 1}`
(`L481-482`). -/
def gStepChain {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (j : ℕ) : (d : ℕ) → j + d + 1 < s → Equiv.Perm (Fin m)
  | 0, hjd => gStep ⟨j, by omega⟩ hjd
  | d + 1, hjd =>
    (gStepChain fDiag gStep j d (by omega)).trans
      ((fDiag ⟨j + d + 1, by omega⟩).trans (gStep ⟨j + d + 1, by omega⟩ hjd))

@[simp] theorem fStep_zero {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (i : ℕ) (hi : i + 0 < s) :
    fStep fDiag gStep i 0 hi = fDiag ⟨i, hi⟩ := rfl

@[simp] theorem fStep_succ {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (i d : ℕ) (hid : i + (d + 1) < s) :
    fStep fDiag gStep i (d + 1) hid =
      (fStep fDiag gStep i d (by omega)).trans
        ((gStep ⟨i + d, by omega⟩ (by omega)).trans (fDiag ⟨i + d + 1, hid⟩)) := rfl

@[simp] theorem gStepChain_zero {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (j : ℕ) (hj : j + 0 + 1 < s) :
    gStepChain fDiag gStep j 0 hj = gStep ⟨j, by omega⟩ hj := rfl

@[simp] theorem gStepChain_succ {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (j d : ℕ) (hjd : j + (d + 1) + 1 < s) :
    gStepChain fDiag gStep j (d + 1) hjd =
      (gStepChain fDiag gStep j d (by omega)).trans
        ((fDiag ⟨j + d + 1, by omega⟩).trans (gStep ⟨j + d + 1, by omega⟩ hjd)) := rfl

private lemma fDiag_congr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    {i i' : ℕ} (hi : i = i') (h : i < s) :
    fDiag ⟨i, h⟩ = fDiag ⟨i', hi ▸ h⟩ := by
  subst hi; rfl

private lemma gStep_congr {s m : ℕ} (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {j j' : ℕ} (hj : j = j') (h : j + 1 < s) :
    gStep ⟨j, by omega⟩ h = gStep ⟨j', hj ▸ by omega⟩ (hj ▸ h) := by
  subst hj; rfl

private lemma fStep_congr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {i i' d d' : ℕ} (hi : i = i') (hd : d = d') (h : i + d < s) :
    fStep fDiag gStep i d h = fStep fDiag gStep i' d' (by omega) := by
  subst hi hd; rfl

private lemma gStepChain_congr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {j j' d d' : ℕ} (hj : j = j') (hd : d = d') (h : j + d + 1 < s) :
    gStepChain fDiag gStep j d h = gStepChain fDiag gStep j' d' (by omega) := by
  subst hj hd; rfl

private lemma fStep_comp_aux {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (i d₁ d₂ d₃ : ℕ) (h : i + (d₁ + d₂ + 1 + d₃) < s) :
    fStep fDiag gStep i (d₁ + d₂ + 1 + d₃) h =
      (fStep fDiag gStep i d₁ (by omega)).trans
        ((gStepChain fDiag gStep (i + d₁) d₂ (by omega)).trans
          (fStep fDiag gStep (i + d₁ + d₂ + 1) d₃ (by omega))) := by
  induction d₃ with
  | zero =>
    simp only [Nat.add_zero, fStep_zero]
    induction d₂ with
    | zero =>
      simp only [Nat.add_zero, gStepChain_zero]
      rfl
    | succ d₂ ih =>
      have h_ih := ih (by omega)
      calc
        fStep fDiag gStep i (d₁ + (d₂ + 1) + 1) h
          = fStep fDiag gStep i ((d₁ + d₂ + 1) + 1) (by omega) :=
            fStep_congr fDiag gStep rfl (by omega) h
        _ = (fStep fDiag gStep i (d₁ + d₂ + 1) (by omega)).trans
              ((gStep ⟨i + (d₁ + d₂ + 1), by omega⟩ (by omega)).trans
                (fDiag ⟨i + (d₁ + d₂ + 1) + 1, by omega⟩)) := rfl
        _ = ((fStep fDiag gStep i d₁ (by omega)).trans
              ((gStepChain fDiag gStep (i + d₁) d₂ (by omega)).trans
                (fDiag ⟨i + d₁ + d₂ + 1, by omega⟩))).trans
              ((gStep ⟨i + (d₁ + d₂ + 1), by omega⟩ (by omega)).trans
                (fDiag ⟨i + (d₁ + d₂ + 1) + 1, by omega⟩)) := by rw [h_ih]
        _ = (fStep fDiag gStep i d₁ (by omega)).trans
              ((gStepChain fDiag gStep (i + d₁) (d₂ + 1) (by omega)).trans
                (fDiag ⟨i + d₁ + (d₂ + 1) + 1, by omega⟩)) := by
          ext x
          simp only [gStepChain_succ, Equiv.trans_apply]
          rw [gStep_congr gStep (by omega : i + (d₁ + d₂ + 1) = (i + d₁) + d₂ + 1),
            fDiag_congr fDiag (by omega : i + (d₁ + d₂ + 1) + 1 = i + d₁ + (d₂ + 1) + 1)]
  | succ d₃ ih =>
    have h_ih := ih (by omega)
    calc
      fStep fDiag gStep i (d₁ + d₂ + 1 + (d₃ + 1)) h
        = fStep fDiag gStep i ((d₁ + d₂ + 1 + d₃) + 1) (by omega) :=
          fStep_congr fDiag gStep rfl (by omega) h
      _ = (fStep fDiag gStep i (d₁ + d₂ + 1 + d₃) (by omega)).trans
            ((gStep ⟨i + (d₁ + d₂ + 1 + d₃), by omega⟩ (by omega)).trans
              (fDiag ⟨i + (d₁ + d₂ + 1 + d₃) + 1, by omega⟩)) := rfl
      _ = ((fStep fDiag gStep i d₁ (by omega)).trans
            ((gStepChain fDiag gStep (i + d₁) d₂ (by omega)).trans
              (fStep fDiag gStep (i + d₁ + d₂ + 1) d₃ (by omega)))).trans
            ((gStep ⟨i + (d₁ + d₂ + 1 + d₃), by omega⟩ (by omega)).trans
              (fDiag ⟨i + (d₁ + d₂ + 1 + d₃) + 1, by omega⟩)) := by rw [h_ih]
      _ = (fStep fDiag gStep i d₁ (by omega)).trans
            ((gStepChain fDiag gStep (i + d₁) d₂ (by omega)).trans
              (fStep fDiag gStep (i + d₁ + d₂ + 1) (d₃ + 1) (by omega))) := by
        ext x
        simp only [fStep_succ, Equiv.trans_apply]
        rw [gStep_congr gStep (by omega : i + (d₁ + d₂ + 1 + d₃) = (i + d₁ + d₂ + 1) + d₃),
          fDiag_congr fDiag
            (by omega : i + (d₁ + d₂ + 1 + d₃) + 1 = (i + d₁ + d₂ + 1) + d₃ + 1)]

private lemma gStepChain_comp_aux {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (j d₁ d₂ d₃ : ℕ) (h : j + (d₁ + 1 + d₂ + d₃) + 1 < s) :
    gStepChain fDiag gStep j (d₁ + 1 + d₂ + d₃) h =
      (gStepChain fDiag gStep j d₁ (by omega)).trans
        ((fStep fDiag gStep (j + d₁ + 1) d₂ (by omega)).trans
          (gStepChain fDiag gStep (j + d₁ + 1 + d₂) d₃ (by omega))) := by
  induction d₃ with
  | zero =>
    simp only [Nat.add_zero, gStepChain_zero]
    induction d₂ with
    | zero =>
      simp only [Nat.add_zero, fStep_zero]
      rfl
    | succ d₂ ih =>
      have h_ih := ih (by omega)
      calc
        gStepChain fDiag gStep j (d₁ + 1 + (d₂ + 1)) h
          = gStepChain fDiag gStep j ((d₁ + 1 + d₂) + 1) (by omega) :=
            gStepChain_congr fDiag gStep rfl (by omega) h
        _ = (gStepChain fDiag gStep j (d₁ + 1 + d₂) (by omega)).trans
              ((fDiag ⟨j + (d₁ + 1 + d₂) + 1, by omega⟩).trans
                (gStep ⟨j + (d₁ + 1 + d₂) + 1, by omega⟩ (by omega))) := rfl
        _ = ((gStepChain fDiag gStep j d₁ (by omega)).trans
              ((fStep fDiag gStep (j + d₁ + 1) d₂ (by omega)).trans
                (gStep ⟨j + d₁ + 1 + d₂, by omega⟩ (by omega : j + d₁ + 1 + d₂ + 1 < s)))).trans
              ((fDiag ⟨j + (d₁ + 1 + d₂) + 1, by omega⟩).trans
                (gStep ⟨j + (d₁ + 1 + d₂) + 1, by omega⟩ (by omega))) := by rw [h_ih]
        _ = (gStepChain fDiag gStep j d₁ (by omega)).trans
              ((fStep fDiag gStep (j + d₁ + 1) (d₂ + 1) (by omega)).trans
                (gStep ⟨j + d₁ + 1 + (d₂ + 1), by omega⟩
                  (by omega : j + d₁ + 1 + (d₂ + 1) + 1 < s))) := by
          ext x
          simp only [fStep_succ, Equiv.trans_apply]
          rw [fDiag_congr fDiag
              (by omega : j + (d₁ + 1 + d₂) + 1 = (j + d₁ + 1) + d₂ + 1),
            gStep_congr gStep
              (by omega : j + (d₁ + 1 + d₂) + 1 = j + d₁ + 1 + (d₂ + 1))]
  | succ d₃ ih =>
    have h_ih := ih (by omega)
    calc
      gStepChain fDiag gStep j (d₁ + 1 + d₂ + (d₃ + 1)) h
        = gStepChain fDiag gStep j ((d₁ + 1 + d₂ + d₃) + 1) (by omega) :=
          gStepChain_congr fDiag gStep rfl (by omega) h
      _ = (gStepChain fDiag gStep j (d₁ + 1 + d₂ + d₃) (by omega)).trans
            ((fDiag ⟨j + (d₁ + 1 + d₂ + d₃) + 1, by omega⟩).trans
              (gStep ⟨j + (d₁ + 1 + d₂ + d₃) + 1, by omega⟩ (by omega))) := rfl
      _ = ((gStepChain fDiag gStep j d₁ (by omega)).trans
            ((fStep fDiag gStep (j + d₁ + 1) d₂ (by omega)).trans
              (gStepChain fDiag gStep (j + d₁ + 1 + d₂) d₃ (by omega)))).trans
            ((fDiag ⟨j + (d₁ + 1 + d₂ + d₃) + 1, by omega⟩).trans
              (gStep ⟨j + (d₁ + 1 + d₂ + d₃) + 1, by omega⟩ (by omega))) := by rw [h_ih]
      _ = (gStepChain fDiag gStep j d₁ (by omega)).trans
            ((fStep fDiag gStep (j + d₁ + 1) d₂ (by omega)).trans
              (gStepChain fDiag gStep (j + d₁ + 1 + d₂) (d₃ + 1) (by omega))) := by
        ext x
        simp only [gStepChain_succ, Equiv.trans_apply]
        rw [fDiag_congr fDiag
            (by omega : j + (d₁ + 1 + d₂ + d₃) + 1 = (j + d₁ + 1 + d₂) + d₃ + 1),
          gStep_congr gStep
            (by omega : j + (d₁ + 1 + d₂ + d₃) + 1 = (j + d₁ + 1 + d₂) + d₃ + 1)]

/-- Composite bijection `f_{i, k} : U_i ≃ W_k` for `0 ≤ i ≤ k < s` (`L479-480`). -/
def fBlock {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (i k : ℕ) (hik : i ≤ k) (hk : k < s) : Equiv.Perm (Fin m) :=
  fStep fDiag gStep i (k - i) (by omega)

/-- Composite bijection `g_{j, d} : W_j ≃ U_d` for `0 ≤ j < d < s` (`L481-482`). -/
def gBlock {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (j d : ℕ) (hjd : j < d) (hd : d < s) : Equiv.Perm (Fin m) :=
  gStepChain fDiag gStep j (d - j - 1) (by omega)

@[simp] theorem fBlock_self {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (i : ℕ) (hi : i < s) :
    fBlock fDiag gStep i i (le_refl i) hi = fDiag ⟨i, hi⟩ := by
  simp [fBlock]

@[simp] theorem gBlock_succ {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (j : ℕ) (hj : j + 1 < s) :
    gBlock fDiag gStep j (j + 1) (by omega) hj = gStep ⟨j, by omega⟩ hj := by
  simp [gBlock]

/-- **Composition identity `(eq24102024)` (`L559`)**:
`f_{i, k} = f_{d, k} ∘ g_{j, d} ∘ f_{i, j}` for all `0 ≤ i ≤ j < d ≤ k < s`. -/
theorem fBlock_comp {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {i j d k : ℕ} (hij : i ≤ j) (hjd : j < d) (hdk : d ≤ k) (hk : k < s) :
    fBlock fDiag gStep i k (by omega) hk =
      (fBlock fDiag gStep i j hij (by omega)).trans
        ((gBlock fDiag gStep j d hjd (by omega)).trans
          (fBlock fDiag gStep d k hdk hk)) := by
  unfold fBlock gBlock
  have haux := fStep_comp_aux fDiag gStep i (j - i) (d - j - 1) (k - d) (by omega)
  calc
    fStep fDiag gStep i (k - i) (by omega)
      = fStep fDiag gStep i ((j - i) + (d - j - 1) + 1 + (k - d)) (by omega) :=
        fStep_congr fDiag gStep rfl (by omega) (by omega)
    _ = (fStep fDiag gStep i (j - i) (by omega)).trans
          ((gStepChain fDiag gStep (i + (j - i)) (d - j - 1) (by omega)).trans
            (fStep fDiag gStep (i + (j - i) + (d - j - 1) + 1) (k - d) (by omega))) := haux
    _ = (fStep fDiag gStep i (j - i) (by omega)).trans
          ((gStepChain fDiag gStep j (d - j - 1) (by omega)).trans
            (fStep fDiag gStep d (k - d) (by omega))) := by
        rw [gStepChain_congr fDiag gStep (by omega : i + (j - i) = j) rfl,
          fStep_congr fDiag gStep (by omega : i + (j - i) + (d - j - 1) + 1 = d) rfl]

/-- **Composition identity `(eq24102024A)` (`L564`)**:
`g_{j, d} = g_{t, d} ∘ f_{l, t} ∘ g_{j, l}` for all `0 ≤ j < l ≤ t < d < s`. -/
theorem gBlock_comp {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {j l t d : ℕ} (hjl : j < l) (hlt : l ≤ t) (htd : t < d) (hd : d < s) :
    gBlock fDiag gStep j d (by omega) hd =
      (gBlock fDiag gStep j l hjl (by omega)).trans
        ((fBlock fDiag gStep l t hlt (by omega)).trans
          (gBlock fDiag gStep t d htd hd)) := by
  unfold fBlock gBlock
  have haux := gStepChain_comp_aux fDiag gStep j (l - j - 1) (t - l) (d - t - 1) (by omega)
  calc
    gStepChain fDiag gStep j (d - j - 1) (by omega)
      = gStepChain fDiag gStep j ((l - j - 1) + 1 + (t - l) + (d - t - 1)) (by omega) :=
        gStepChain_congr fDiag gStep rfl (by omega) (by omega)
    _ = (gStepChain fDiag gStep j (l - j - 1) (by omega)).trans
          ((fStep fDiag gStep (j + (l - j - 1) + 1) (t - l) (by omega)).trans
            (gStepChain fDiag gStep
              (j + (l - j - 1) + 1 + (t - l)) (d - t - 1) (by omega))) := haux
    _ = (gStepChain fDiag gStep j (l - j - 1) (by omega)).trans
          ((fStep fDiag gStep l (t - l) (by omega)).trans
            (gStepChain fDiag gStep t (d - t - 1) (by omega))) := by
        rw [fStep_congr fDiag gStep (by omega : j + (l - j - 1) + 1 = l) rfl,
          gStepChain_congr fDiag gStep (by omega : j + (l - j - 1) + 1 + (t - l) = t) rfl]

/-- The `s`-layer bipartite digraph on `2 * m * s` vertices `(Fin s × Fin m) ⊕ (Fin s × Fin m)`
(`Example ex:general_case`, `L464-486`): `Sum.inl (i, x) → Sum.inr (j, y)` iff `i ≤ j` and
`f_{i,j}(x) = y`, and `Sum.inr (j, y) → Sum.inl (i, x)` iff `j < i` and `g_{j,i}(y) = x`. -/
def layeredTwoQBMG {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    Digraph ((Fin s × Fin m) ⊕ (Fin s × Fin m)) where
  Adj
    | .inl (i, x), .inr (j, y) =>
        ∃ hij : i.val ≤ j.val, fBlock fDiag gStep i.val j.val hij j.2 x = y
    | .inr (j, y), .inl (i, x) =>
        ∃ hji : j.val < i.val, gBlock fDiag gStep j.val i.val hji i.2 y = x
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False

@[simp] theorem layeredTwoQBMG_adj_inl_inr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (i : Fin s) (x : Fin m) (j : Fin s) (y : Fin m) :
    (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (i, x)) (Sum.inr (j, y)) ↔
      ∃ hij : i.val ≤ j.val, fBlock fDiag gStep i.val j.val hij j.2 x = y := .rfl

@[simp] theorem layeredTwoQBMG_adj_inr_inl {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (j : Fin s) (y : Fin m) (i : Fin s) (x : Fin m) :
    (layeredTwoQBMG fDiag gStep).Adj (Sum.inr (j, y)) (Sum.inl (i, x)) ↔
      ∃ hji : j.val < i.val, gBlock fDiag gStep j.val i.val hji i.2 y = x := .rfl

@[simp] theorem layeredTwoQBMG_adj_inl_inl {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (a b : Fin s × Fin m) :
    ¬ (layeredTwoQBMG fDiag gStep).Adj (Sum.inl a) (Sum.inl b) := False.elim

@[simp] theorem layeredTwoQBMG_adj_inr_inr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (a b : Fin s × Fin m) :
    ¬ (layeredTwoQBMG fDiag gStep).Adj (Sum.inr a) (Sum.inr b) := False.elim

/-- `layeredTwoQBMG` is a 2-qBMG with color classes `Set.range Sum.inl` and `Set.range Sum.inr`
(`L566`). -/
theorem isTwoQBMG_layeredTwoQBMG {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    IsTwoQBMG (layeredTwoQBMG fDiag gStep) (Set.range Sum.inl) (Set.range Sum.inr) := by
  let D := layeredTwoQBMG fDiag gStep
  let U : Set ((Fin s × Fin m) ⊕ (Fin s × Fin m)) := Set.range Sum.inl
  let W : Set ((Fin s × Fin m) ⊕ (Fin s × Fin m)) := Set.range Sum.inr
  have hbip : D.IsBipartiteWith U W := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, h⟩; exact nomatch h
    · ext v; rcases v with a | b <;> simp [U, W]
    · intro u v hadj
      rcases u with a | a <;> rcases v with b | b
      · exact False.elim hadj
      · exact .inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact .inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact False.elim hadj
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases t with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩ <;>
      rcases w with ⟨i₃, x₃⟩ | ⟨j₃, y₃⟩ <;> rcases v with ⟨i₄, x₄⟩ | ⟨j₄, y₄⟩ <;>
      simp only [layeredTwoQBMG_adj_inl_inl, layeredTwoQBMG_adj_inr_inr,
        layeredTwoQBMG_adj_inl_inr, layeredTwoQBMG_adj_inr_inl] at hut hvw htw ⊢
    · obtain ⟨hi₁j₂, h1⟩ := hut
      obtain ⟨hj₄i₃, h2⟩ := hvw
      obtain ⟨hj₂i₃, h3⟩ := htw
      by_cases hi₁j₄ : i₁.val ≤ j₄.val
      · left; refine ⟨hi₁j₄, ?_⟩
        have hc := congrFun (congrArg DFunLike.coe
          (fBlock_comp fDiag gStep hi₁j₄ hj₄i₃ (le_refl _) i₃.2)) x₁
        have hc0 := congrFun (congrArg DFunLike.coe
          (fBlock_comp fDiag gStep hi₁j₂ hj₂i₃ (le_refl _) i₃.2)) x₁
        simp only [Equiv.trans_apply, fBlock_self] at hc hc0
        rw [h1, h3] at hc0
        exact (gBlock fDiag gStep j₄.val i₃.val hj₄i₃ i₃.2).injective
          ((fDiag ⟨i₃.val, i₃.2⟩).injective
            (hc.symm.trans (hc0.trans (congrArg (fDiag ⟨i₃.val, i₃.2⟩) h2.symm))))
      · right; refine ⟨by omega, ?_⟩
        have hc := congrFun (congrArg DFunLike.coe
          (gBlock_comp fDiag gStep (show j₄.val < i₁.val by omega) hi₁j₂ hj₂i₃ i₃.2)) y₄
        simp only [Equiv.trans_apply] at hc
        rw [h2, ← h3, ← h1] at hc
        exact (fBlock fDiag gStep i₁.val j₂.val hi₁j₂ j₂.2).injective
          ((gBlock fDiag gStep j₂.val i₃.val hj₂i₃ i₃.2).injective hc.symm)
    · obtain ⟨hj₁i₂, h1⟩ := hut
      obtain ⟨hi₄j₃, h2⟩ := hvw
      obtain ⟨hi₂j₃, h3⟩ := htw
      by_cases hj₁i₄ : j₁.val < i₄.val
      · left; refine ⟨hj₁i₄, ?_⟩
        have h13 : fBlock fDiag gStep i₂.val j₃.val hi₂j₃ j₃.2
            (gBlock fDiag gStep j₁.val i₂.val hj₁i₂ i₂.2 y₁) = y₃ := by rw [h1, h3]
        have hbridge : ∀ (a d : ℕ) (hj₁a : j₁.val < a) (had : a + d ≤ j₃.val),
            fBlock fDiag gStep a j₃.val (by omega) j₃.2
              (gBlock fDiag gStep j₁.val a hj₁a (by omega) y₁) =
            fBlock fDiag gStep (a + d) j₃.val had j₃.2
              (gBlock fDiag gStep j₁.val (a + d) (by omega) (by omega) y₁) := by
          intro a d
          induction d with
          | zero =>
            intro hj₁a had
            simp only [Nat.add_zero]
          | succ d ih =>
            intro hj₁a had
            have hk : a + d < s := by omega
            have hk1 : a + (d + 1) < s := by omega
            have hstep_f := congrFun (congrArg DFunLike.coe
              (fBlock_comp fDiag gStep (le_refl (a + d))
                (Nat.lt_succ_self (a + d)) had j₃.2))
              (gBlock fDiag gStep j₁.val (a + d) (by omega) hk y₁)
            simp only [Equiv.trans_apply, fBlock_self, gBlock_succ] at hstep_f
            have hstep_g : gBlock fDiag gStep j₁.val (a + (d + 1)) (by omega) hk1 =
                (gBlock fDiag gStep j₁.val (a + d) (by omega) hk).trans
                  ((fDiag ⟨a + d, hk⟩).trans (gStep ⟨a + d, hk⟩ (by omega))) := by
              unfold gBlock
              calc
                gStepChain fDiag gStep j₁.val (a + (d + 1) - j₁.val - 1) (by omega)
                  = gStepChain fDiag gStep j₁.val ((a + d - j₁.val - 1) + 1) (by omega) :=
                    gStepChain_congr fDiag gStep rfl (by omega) (by omega)
                _ = (gStepChain fDiag gStep j₁.val (a + d - j₁.val - 1) (by omega)).trans
                      ((fDiag ⟨a + d, hk⟩).trans (gStep ⟨a + d, hk⟩ (by omega))) := by
                    rw [gStepChain_succ]
                    congr 1
                    ext x
                    simp only [Equiv.trans_apply]
                    rw [fDiag_congr fDiag (by omega : j₁.val + (a + d - j₁.val - 1) + 1 = a + d),
                      gStep_congr gStep (by omega : j₁.val + (a + d - j₁.val - 1) + 1 = a + d)]
            rw [ih hj₁a (by omega), hstep_f, hstep_g]
            simp only [Equiv.trans_apply]
            rfl
        have heq_y3 : fBlock fDiag gStep i₄.val j₃.val hi₄j₃ j₃.2
            (gBlock fDiag gStep j₁.val i₄.val hj₁i₄ i₄.2 y₁) = y₃ := by
          rcases Nat.le_total i₂.val i₄.val with h24 | h42
          · have hb := hbridge i₂.val (i₄.val - i₂.val) hj₁i₂ (by omega)
            have heq_val : i₂.val + (i₄.val - i₂.val) = i₄.val := by omega
            simp only [heq_val] at hb
            rw [← hb, h13]
          · have hb := hbridge i₄.val (i₂.val - i₄.val) hj₁i₄ (by omega)
            have heq_val : i₄.val + (i₂.val - i₄.val) = i₂.val := by omega
            simp only [heq_val] at hb
            rw [hb, h13]
        exact (fBlock fDiag gStep i₄.val j₃.val hi₄j₃ j₃.2).injective (heq_y3.trans h2.symm)
      · right; refine ⟨by omega, ?_⟩
        have hc := congrFun (congrArg DFunLike.coe
          (fBlock_comp fDiag gStep (show i₄.val ≤ j₁.val by omega) hj₁i₂ hi₂j₃ j₃.2)) x₄
        simp only [Equiv.trans_apply] at hc
        rw [h2, ← h3, ← h1] at hc
        exact (gBlock fDiag gStep j₁.val i₂.val hj₁i₂ i₂.2).injective
          ((fBlock fDiag gStep i₂.val j₃.val hi₂j₃ j₃.2).injective hc.symm)
  · intro u v w t huv hvw hwt
    rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩ <;>
      rcases w with ⟨i₃, x₃⟩ | ⟨j₃, y₃⟩ <;> rcases t with ⟨i₄, x₄⟩ | ⟨j₄, y₄⟩ <;>
      simp only [layeredTwoQBMG_adj_inl_inl, layeredTwoQBMG_adj_inr_inr,
        layeredTwoQBMG_adj_inl_inr, layeredTwoQBMG_adj_inr_inl] at huv hvw hwt ⊢
    · obtain ⟨hi₁j₂, h1⟩ := huv
      obtain ⟨hj₂i₃, h2⟩ := hvw
      obtain ⟨hi₃j₄, h3⟩ := hwt
      refine ⟨by omega, ?_⟩
      have hc := congrFun (congrArg DFunLike.coe
        (fBlock_comp fDiag gStep hi₁j₂ hj₂i₃ hi₃j₄ j₄.2)) x₁
      simp only [Equiv.trans_apply] at hc
      rw [hc, h1, h2, h3]
    · obtain ⟨hj₁i₂, h1⟩ := huv
      obtain ⟨hi₂j₃, h2⟩ := hvw
      obtain ⟨hj₃i₄, h3⟩ := hwt
      refine ⟨by omega, ?_⟩
      have hc := congrFun (congrArg DFunLike.coe
        (gBlock_comp fDiag gStep hj₁i₂ hi₂j₃ hj₃i₄ i₄.2)) y₁
      simp only [Equiv.trans_apply] at hc
      rw [hc, h1, h2, h3]
  · intro u v w huw hvw
    rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩ <;>
      rcases w with ⟨i, x⟩ | ⟨j, y⟩ <;>
      simp only [layeredTwoQBMG_adj_inl_inl, layeredTwoQBMG_adj_inr_inr,
        layeredTwoQBMG_adj_inl_inr, layeredTwoQBMG_adj_inr_inl] at huw hvw
    · obtain ⟨hi₁j, h1⟩ := huw
      obtain ⟨hi₂j, h2⟩ := hvw
      have hle_case : ∀ {a b : Fin s} {xa xb : Fin m},
          (ha : a.val ≤ j.val) → (hb : b.val ≤ j.val) → a.val ≤ b.val →
          fBlock fDiag gStep a.val j.val ha j.2 xa = y →
          fBlock fDiag gStep b.val j.val hb j.2 xb = y →
          ∀ z, D.Adj (Sum.inl (b, xb)) z → D.Adj (Sum.inl (a, xa)) z := by
        intro a b xa xb ha hb hab hya hyb z hbz
        rcases z with c | ⟨k, zk⟩
        · exact False.elim hbz
        · obtain ⟨hbk, hzk⟩ := hbz
          by_cases hab_eq : a.val = b.val
          · have hab' : a = b := Fin.ext hab_eq
            subst hab'
            have hxa_eq : xa = xb :=
              (fBlock fDiag gStep a.val j.val ha j.2).injective (hya.trans hyb.symm)
            subst hxa_eq
            exact ⟨hbk, hzk⟩
          · have hab_lt : a.val < b.val := by omega
            have hc1 := congrFun (congrArg DFunLike.coe
              (fBlock_comp fDiag gStep (le_refl a.val) hab_lt hb j.2)) xa
            simp only [Equiv.trans_apply] at hc1
            rw [hya, ← hyb] at hc1
            have hxb_eq : xb = gBlock fDiag gStep a.val b.val hab_lt b.2
                (fBlock fDiag gStep a.val a.val (le_refl _) a.2 xa) :=
              (fBlock fDiag gStep b.val j.val hb j.2).injective hc1
            refine ⟨by omega, ?_⟩
            have hc2 := congrFun (congrArg DFunLike.coe
              (fBlock_comp fDiag gStep (le_refl a.val) hab_lt hbk k.2)) xa
            simp only [Equiv.trans_apply] at hc2
            rw [hc2, ← hxb_eq, hzk]
      rcases Nat.le_total i₁.val i₂.val with h12 | h21
      · exact .inr (hle_case hi₁j hi₂j h12 h1 h2)
      · exact .inl (hle_case hi₂j hi₁j h21 h2 h1)
    · obtain ⟨hj₁i, h1⟩ := huw
      obtain ⟨hj₂i, h2⟩ := hvw
      have hle_case : ∀ {a b : Fin s} {ya yb : Fin m},
          (ha : a.val < i.val) → (hb : b.val < i.val) → a.val ≤ b.val →
          gBlock fDiag gStep a.val i.val ha i.2 ya = x →
          gBlock fDiag gStep b.val i.val hb i.2 yb = x →
          ∀ z, D.Adj (Sum.inr (b, yb)) z → D.Adj (Sum.inr (a, ya)) z := by
        intro a b ya yb ha hb hab hxa hxb z hbz
        rcases z with ⟨k, zk⟩ | c
        · obtain ⟨hbk, hzk⟩ := hbz
          by_cases hab_eq : a.val = b.val
          · have hab' : a = b := Fin.ext hab_eq
            subst hab'
            have hya_eq : ya = yb :=
              (gBlock fDiag gStep a.val i.val ha i.2).injective (hxa.trans hxb.symm)
            subst hya_eq
            exact ⟨hbk, hzk⟩
          · have hab_lt : a.val < b.val := by omega
            have hc1 := congrFun (congrArg DFunLike.coe
              (gBlock_comp fDiag gStep hab_lt (le_refl b.val) hb i.2)) ya
            simp only [Equiv.trans_apply] at hc1
            rw [hxa, ← hxb] at hc1
            have hyb_eq : yb = fBlock fDiag gStep b.val b.val (le_refl _) b.2
                (gBlock fDiag gStep a.val b.val hab_lt b.2 ya) :=
              (gBlock fDiag gStep b.val i.val hb i.2).injective hc1
            refine ⟨by omega, ?_⟩
            have hc2 := congrFun (congrArg DFunLike.coe
              (gBlock_comp fDiag gStep hab_lt (le_refl b.val) hbk k.2)) ya
            simp only [Equiv.trans_apply] at hc2
            rw [hc2, ← hyb_eq, hzk]
        · exact False.elim hbz
      rcases Nat.le_total j₁.val j₂.val with h12 | h21
      · exact .inr (hle_case hj₁i hj₂i h12 h1 h2)
      · exact .inl (hle_case hj₂i hj₁i h21 h2 h1)

/-- For all `s ≥ 2` and `m ≥ 1`, `layeredTwoQBMG` is a proper 2-qBMG (neither `(N1)`-, `(N2)`-,
nor `(N3)`-trivial, `L566`). -/
theorem isProperTwoQBMG_layeredTwoQBMG {s m : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    IsProperTwoQBMG (layeredTwoQBMG fDiag gStep) (Set.range Sum.inl) (Set.range Sum.inr) := by
  let D := layeredTwoQBMG fDiag gStep
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀ : i₀.val = 0 := rfl
  have hi₁ : i₁.val = 1 := rfl
  let x₀ : Fin m := ⟨0, by omega⟩
  let y₀ : Fin m := fDiag i₀ x₀
  let x₁ : Fin m := gStep i₀ (by omega) y₀
  let y₁ : Fin m := fDiag i₁ x₁
  have h00 : D.Adj (Sum.inl (i₀, x₀)) (Sum.inr (i₀, y₀)) := ⟨le_refl _, rfl⟩
  have h01 : D.Adj (Sum.inr (i₀, y₀)) (Sum.inl (i₁, x₁)) := by
    refine ⟨by omega, ?_⟩
    simp [gBlock, x₁, hi₀, hi₁]
    rfl
  have h11 : D.Adj (Sum.inl (i₁, x₁)) (Sum.inr (i₁, y₁)) := ⟨le_refl _, rfl⟩
  have h01' : D.Adj (Sum.inl (i₀, x₀)) (Sum.inr (i₁, y₁)) := ⟨by omega, rfl⟩
  refine ⟨isTwoQBMG_layeredTwoQBMG fDiag gStep, ?_, ?_, ?_⟩
  · intro hn1
    exact hn1 ⟨Sum.inl (i₀, x₀), Sum.inr (i₀, y₀), Sum.inl (i₁, x₁), Sum.inr (i₀, y₀),
      h00, h01, h01⟩
  · intro hn2
    exact hn2 ⟨Sum.inl (i₀, x₀), Sum.inr (i₀, y₀), Sum.inl (i₁, x₁),
      Sum.inr (i₁, y₁), h00, h01, h11⟩
  · intro hn3
    refine hn3 ⟨Sum.inl (i₀, x₀), Sum.inl (i₁, x₁), Sum.inr (i₁, y₁), ?_, h01', h11⟩
    intro h
    have h01_eq := congrArg Prod.fst (Sum.inl.inj h)
    have hval := congrArg Fin.val h01_eq
    simp at hval

/-- `layeredTwoQBMG` is thin (`IsTwinFree`) for all `s, m` (`L566`). -/
theorem isTwinFree_layeredTwoQBMG {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    (layeredTwoQBMG fDiag gStep).IsTwinFree := by
  rw [isTwinFree_iff_sameNeighbor_eq]
  intro u v hsame
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff] at hsame
  obtain ⟨hout, hin⟩ := hsame
  rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩
  · have h1 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (i₂, x₂))
        (Sum.inr (i₁, fDiag i₁ x₁)) :=
      (hout _).mp ⟨le_refl _, fBlock_self fDiag gStep i₁.val i₁.2 ▸ rfl⟩
    have h2 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (i₁, x₁))
        (Sum.inr (i₂, fDiag i₂ x₂)) :=
      (hout _).mpr ⟨le_refl _, fBlock_self fDiag gStep i₂.val i₂.2 ▸ rfl⟩
    obtain ⟨hi₂₁, _⟩ := h1
    obtain ⟨hi₁₂, hfx⟩ := h2
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    rw [fBlock_self] at hfx
    exact congrArg (fun x ↦ Sum.inl (i₁, x)) ((fDiag i₁).injective hfx)
  · have hadj : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (i₁, x₁))
        (Sum.inr (i₁, fDiag i₁ x₁)) := ⟨le_refl _, by rw [fBlock_self]⟩
    have h1 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inr (j₂, y₂))
        (Sum.inr (i₁, fDiag i₁ x₁)) := (hout _).mp hadj
    exact False.elim h1
  · have hadj : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (i₂, x₂))
        (Sum.inr (i₂, fDiag i₂ x₂)) := ⟨le_refl _, by rw [fBlock_self]⟩
    have h1 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inr (j₁, y₁))
        (Sum.inr (i₂, fDiag i₂ x₂)) := (hout _).mpr hadj
    exact False.elim h1
  · have h1 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (j₁, (fDiag j₁).symm y₁))
        (Sum.inr (j₂, y₂)) :=
      (hin _).mp ⟨le_refl _, by rw [fBlock_self]; exact (fDiag j₁).apply_symm_apply y₁⟩
    have h2 : (layeredTwoQBMG fDiag gStep).Adj (Sum.inl (j₂, (fDiag j₂).symm y₂))
        (Sum.inr (j₁, y₁)) :=
      (hin _).mpr ⟨le_refl _, by rw [fBlock_self]; exact (fDiag j₂).apply_symm_apply y₂⟩
    obtain ⟨hj₁₂, _⟩ := h1
    obtain ⟨hj₂₁, hfy⟩ := h2
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    rw [fBlock_self, (fDiag j₁).apply_symm_apply] at hfy
    exact congrArg (fun y ↦ Sum.inr (j₁, y)) hfy.symm

/-- Canonical conjugating bijection from `U₀` to `U_i` (`1` for `i = 0`, `g_{0,i} ∘ f_{0,0}` for
`i > 0`, `L582`). -/
def layeredUConj {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (i : Fin s) : Equiv.Perm (Fin m) :=
  if hi : 0 < i.val then
    (fDiag ⟨0, by omega⟩).trans (gBlock fDiag gStep 0 i.val hi i.2)
  else
    1

/-- Canonical conjugating bijection `f_{0,j} : U₀ ≃ W_j` (`L581`). -/
def layeredWConj {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (j : Fin s) : Equiv.Perm (Fin m) :=
  fBlock fDiag gStep 0 j.val (Nat.zero_le _) j.2

private lemma layeredUConj_trans_fBlock {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {i j : Fin s} (hij : i.val ≤ j.val) :
    (layeredUConj fDiag gStep i).trans (fBlock fDiag gStep i.val j.val hij j.2) =
      layeredWConj fDiag gStep j := by
  dsimp only [layeredUConj, layeredWConj]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    have hc := fBlock_comp fDiag gStep (le_refl 0) hi hij j.2
    rw [fBlock_self] at hc
    exact hc.symm
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    have hi0 : i.val = 0 := by omega
    ext x; simp [hi0]

private lemma layeredWConj_trans_gBlock {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    {j i : Fin s} (hji : j.val < i.val) :
    (layeredWConj fDiag gStep j).trans (gBlock fDiag gStep j.val i.val hji i.2) =
      layeredUConj fDiag gStep i := by
  dsimp only [layeredWConj, layeredUConj]
  rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 < i.val))]
  by_cases hj : 0 < j.val
  · have hc := gBlock_comp fDiag gStep hj (le_refl j.val) hji i.2
    rw [fBlock_self] at hc
    simp only [Fin.eta] at hc
    calc
      (fBlock fDiag gStep 0 j.val (Nat.zero_le _) j.2).trans
          (gBlock fDiag gStep j.val i.val hji i.2)
        = (fDiag ⟨0, by omega⟩).trans
            ((gBlock fDiag gStep 0 j.val hj j.2).trans
              ((fDiag j).trans (gBlock fDiag gStep j.val i.val hji i.2))) := by
          have hc0 := fBlock_comp fDiag gStep (le_refl 0) hj (le_refl j.val) j.2
          rw [fBlock_self, fBlock_self] at hc0
          simp only [Fin.eta] at hc0
          rw [hc0]
          ext x; simp only [Equiv.trans_apply]
      _ = (fDiag ⟨0, by omega⟩).trans (gBlock fDiag gStep 0 i.val (by omega) i.2) := by
          rw [← hc]
  · have hj0 : j.val = 0 := by omega
    simp [hj0, fBlock_self]

/-- Embedding `Equiv.Perm (Fin m) →* (layeredTwoQBMG fDiag gStep).colorPreservingAut U`
(`L578-586`). -/
def layeredTwoQBMGPermHom {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) →*
      (layeredTwoQBMG fDiag gStep).colorPreservingAut (Set.range Sum.inl) where
  toFun π :=
    ⟨{ toEquiv :=
          Equiv.sumCongr
            (Equiv.prodCongrRight fun i : Fin s ↦
              (layeredUConj fDiag gStep i).symm.trans (π.trans (layeredUConj fDiag gStep i)))
            (Equiv.prodCongrRight fun j : Fin s ↦
              (layeredWConj fDiag gStep j).symm.trans (π.trans (layeredWConj fDiag gStep j)))
       map_rel_iff' := fun {u v} ↦ by
         rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rcases v with ⟨i', x'⟩ | ⟨j', y'⟩
         · simp
         · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
             Equiv.prodCongrRight_apply, layeredTwoQBMG_adj_inl_inr]
           refine ⟨fun ⟨hij, h⟩ ↦ ⟨hij, ?_⟩, fun ⟨hij, h⟩ ↦ ⟨hij, ?_⟩⟩
           · have hrel :=
               congrFun (congrArg DFunLike.coe (layeredUConj_trans_fBlock fDiag gStep hij))
             simp only [Equiv.trans_apply] at h hrel
             rw [hrel] at h
             have heq : (layeredUConj fDiag gStep i).symm x =
                 (layeredWConj fDiag gStep j').symm y' :=
               π.injective ((layeredWConj fDiag gStep j').injective h)
             calc fBlock fDiag gStep i.val j'.val hij j'.2 x
               _ = fBlock fDiag gStep i.val j'.val hij j'.2
                     (layeredUConj fDiag gStep i ((layeredUConj fDiag gStep i).symm x)) := by
                   rw [Equiv.apply_symm_apply]
               _ = layeredWConj fDiag gStep j' ((layeredUConj fDiag gStep i).symm x) := hrel _
               _ = layeredWConj fDiag gStep j' ((layeredWConj fDiag gStep j').symm y') := by
                   rw [heq]
               _ = y' := Equiv.apply_symm_apply _ _
           · have hrel :=
               congrFun (congrArg DFunLike.coe (layeredUConj_trans_fBlock fDiag gStep hij))
             simp only [Equiv.trans_apply] at hrel ⊢
             rw [hrel]
             congr 2
             apply (layeredWConj fDiag gStep j').injective
             rw [Equiv.apply_symm_apply, ← hrel, Equiv.apply_symm_apply, h]
         · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
             Equiv.prodCongrRight_apply, layeredTwoQBMG_adj_inr_inl]
           refine ⟨fun ⟨hji, h⟩ ↦ ⟨hji, ?_⟩, fun ⟨hji, h⟩ ↦ ⟨hji, ?_⟩⟩
           · have hrel :=
               congrFun (congrArg DFunLike.coe (layeredWConj_trans_gBlock fDiag gStep hji))
             simp only [Equiv.trans_apply] at h hrel
             rw [hrel] at h
             have heq : (layeredWConj fDiag gStep j).symm y =
                 (layeredUConj fDiag gStep i').symm x' :=
               π.injective ((layeredUConj fDiag gStep i').injective h)
             calc gBlock fDiag gStep j.val i'.val hji i'.2 y
               _ = gBlock fDiag gStep j.val i'.val hji i'.2
                     (layeredWConj fDiag gStep j ((layeredWConj fDiag gStep j).symm y)) := by
                   rw [Equiv.apply_symm_apply]
               _ = layeredUConj fDiag gStep i' ((layeredWConj fDiag gStep j).symm y) := hrel _
               _ = layeredUConj fDiag gStep i' ((layeredUConj fDiag gStep i').symm x') := by
                   rw [heq]
               _ = x' := Equiv.apply_symm_apply _ _
           · have hrel :=
               congrFun (congrArg DFunLike.coe (layeredWConj_trans_gBlock fDiag gStep hji))
             simp only [Equiv.trans_apply] at hrel ⊢
             rw [hrel]
             congr 2
             apply (layeredUConj fDiag gStep i').injective
             rw [Equiv.apply_symm_apply, ← hrel, Equiv.apply_symm_apply, h]
         · simp },
     fun v ↦ by rcases v with a | b <;> simp⟩
  map_one' := Subtype.ext (RelIso.ext fun v ↦ by rcases v with ⟨i, x⟩ | ⟨j, y⟩ <;> simp)
  map_mul' π₁ π₂ := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with ⟨i, x⟩ | ⟨j, y⟩ <;>
      simp [Equiv.Perm.mul_apply])

@[simp] theorem layeredTwoQBMGPermHom_apply_inl {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin m)) (i : Fin s) (x : Fin m) :
    (layeredTwoQBMGPermHom fDiag gStep π).1 (Sum.inl (i, x)) =
      Sum.inl (i, layeredUConj fDiag gStep i (π ((layeredUConj fDiag gStep i).symm x))) := rfl

@[simp] theorem layeredTwoQBMGPermHom_apply_inr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin m)) (j : Fin s) (y : Fin m) :
    (layeredTwoQBMGPermHom fDiag gStep π).1 (Sum.inr (j, y)) =
      Sum.inr (j, layeredWConj fDiag gStep j (π ((layeredWConj fDiag gStep j).symm y))) := rfl

theorem injective_layeredTwoQBMGPermHom {s m : ℕ} (hs : 1 ≤ s)
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    Injective (layeredTwoQBMGPermHom fDiag gStep) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro x
  have h0 := RelIso.ext_iff.mp (congrArg Subtype.val h) (Sum.inl (⟨0, by omega⟩, x))
  simp only [layeredTwoQBMGPermHom_apply_inl, layeredUConj,
    lt_self_iff_false, ↓reduceDIte, Equiv.Perm.one_def, Equiv.refl_symm,
    Equiv.refl_apply, Prod.mk.injEq, true_and, Sum.inl.injEq] at h0
  exact h0

private lemma outNeighborSet_ncard_inl {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (i : Fin s) (x : Fin m) :
    ((layeredTwoQBMG fDiag gStep).outNeighborSet (Sum.inl (i, x))).ncard = s - i.val := by
  let D := layeredTwoQBMG fDiag gStep
  let e : Fin (s - i.val) ≃ D.outNeighborSet (Sum.inl (i, x)) :=
    { toFun := fun k ↦
        ⟨Sum.inr (⟨i.val + k.val, by omega⟩,
            fBlock fDiag gStep i.val (i.val + k.val) (by omega) (by omega) x),
          ⟨Nat.le_add_right _ _, rfl⟩⟩
      invFun := fun ⟨z, hz⟩ ↦ Sum.casesOn z
        (fun _ hz' ↦ False.elim hz')
        (fun ⟨j, _⟩ _ ↦ ⟨j.val - i.val, by omega⟩) hz
      left_inv := fun k ↦ Fin.ext (by simp)
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with a | ⟨j, y⟩
        · exact False.elim hz
        · obtain ⟨hij, hy⟩ := hz
          refine Subtype.ext (congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) ?_))
          change fBlock fDiag gStep i.val (i.val + (j.val - i.val)) _ _ x = y
          have hj : i.val + (j.val - i.val) = j.val := by omega
          unfold fBlock at hy ⊢
          rw [fStep_congr fDiag gStep rfl
            (by omega : i.val + (j.val - i.val) - i.val = j.val - i.val)]
          exact hy }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma outNeighborSet_ncard_inr {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) (j : Fin s) (y : Fin m) :
    ((layeredTwoQBMG fDiag gStep).outNeighborSet (Sum.inr (j, y))).ncard = s - 1 - j.val := by
  let D := layeredTwoQBMG fDiag gStep
  let e : Fin (s - 1 - j.val) ≃ D.outNeighborSet (Sum.inr (j, y)) :=
    { toFun := fun k ↦
        ⟨Sum.inl (⟨j.val + 1 + k.val, by omega⟩,
            gBlock fDiag gStep j.val (j.val + 1 + k.val) (by omega) (by omega) y),
          ⟨by dsimp; omega, rfl⟩⟩
      invFun := fun ⟨z, hz⟩ ↦ Sum.casesOn z
        (fun ⟨i, _⟩ hz' ↦ ⟨i.val - j.val - 1, by obtain ⟨hji, _⟩ := hz'; omega⟩)
        (fun _ hz' ↦ False.elim hz') hz
      left_inv := fun k ↦ Fin.ext (by simp; omega)
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with ⟨i, x⟩ | b
        · obtain ⟨hji, hx⟩ := hz
          refine Subtype.ext (congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) ?_))
          change gBlock fDiag gStep j.val (j.val + 1 + (i.val - j.val - 1)) _ _ y = x
          unfold gBlock at hx ⊢
          rw [gStepChain_congr fDiag gStep rfl
            (by omega : j.val + 1 + (i.val - j.val - 1) - j.val - 1 = i.val - j.val - 1)]
          exact hx
        · exact False.elim hz }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma colorPreservingAut_layered_preserves_layer {s m : ℕ}
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (g : (layeredTwoQBMG fDiag gStep).colorPreservingAut (Set.range Sum.inl)) :
    (∀ (i : Fin s) (x : Fin m), ∃ x' : Fin m, g.1 (Sum.inl (i, x)) = Sum.inl (i, x')) ∧
    (∀ (j : Fin s) (y : Fin m), ∃ y' : Fin m, g.1 (Sum.inr (j, y)) = Sum.inr (j, y')) := by
  let D := layeredTwoQBMG fDiag gStep
  have hbip := (isTwoQBMG_layeredTwoQBMG fDiag gStep).isBipartiteWith
  refine ⟨fun i x ↦ ?_, fun j y ↦ ?_⟩
  · obtain ⟨⟨i', x'⟩, hx'⟩ := (g.2 (Sum.inl (i, x))).mpr ⟨(i, x), rfl⟩
    have hcard := congrArg Set.ncard (g.1.image_outNeighborSet (Sum.inl (i, x)))
    rw [Set.ncard_image_of_injective _ g.1.injective, ← hx',
      outNeighborSet_ncard_inl, outNeighborSet_ncard_inl] at hcard
    have hi : i' = i := Fin.ext (by omega)
    exact ⟨x', by rw [← hx', hi]⟩
  · obtain ⟨⟨j', y'⟩, hy'⟩ := (hbip.mem_colorPreservingAut_iff_right.mp g.2
      (Sum.inr (j, y))).mpr ⟨(j, y), rfl⟩
    have hcard := congrArg Set.ncard (g.1.image_outNeighborSet (Sum.inr (j, y)))
    rw [Set.ncard_image_of_injective _ g.1.injective, ← hy',
      outNeighborSet_ncard_inr, outNeighborSet_ncard_inr] at hcard
    have hj : j' = j := Fin.ext (by omega)
    exact ⟨y', by rw [← hy', hj]⟩

/-- For `1 ≤ s`, `layeredTwoQBMGPermHom` is surjective onto `D.colorPreservingAut U` (`L578-586`).
-/
theorem surjective_layeredTwoQBMGPermHom {s m : ℕ} (hs : 1 ≤ s)
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    Surjective (layeredTwoQBMGPermHom fDiag gStep) := by
  let D := layeredTwoQBMG fDiag gStep
  intro g
  obtain ⟨hgL, _⟩ := colorPreservingAut_layered_preserves_layer fDiag gStep g
  let i₀ : Fin s := ⟨0, hs⟩
  let fn : Fin m → Fin m := fun x ↦ Classical.choose (hgL i₀ x)
  have hfn : ∀ x : Fin m, g.1 (Sum.inl (i₀, x)) = Sum.inl (i₀, fn x) :=
    fun x ↦ Classical.choose_spec (hgL i₀ x)
  have hfn_inj : Injective fn := fun x₁ x₂ h ↦ by
    have heq : g.1 (Sum.inl (i₀, x₁)) = g.1 (Sum.inl (i₀, x₂)) := by
      rw [hfn x₁, hfn x₂, h]
    exact (Prod.mk.inj (Sum.inl.inj (g.1.injective heq))).2
  let π : Equiv.Perm (Fin m) :=
    Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
  let h : D.colorPreservingAut (Set.range Sum.inl) :=
    (layeredTwoQBMGPermHom fDiag gStep π)⁻¹ * g
  obtain ⟨hhL, hhR⟩ := colorPreservingAut_layered_preserves_layer fDiag gStep h
  have hh0 : ∀ x : Fin m, h.1 (Sum.inl (i₀, x)) = Sum.inl (i₀, x) := fun x ↦ by
    change ((layeredTwoQBMGPermHom fDiag gStep π)⁻¹).1 (g.1 (Sum.inl (i₀, x))) = Sum.inl (i₀, x)
    rw [hfn x]
    apply (layeredTwoQBMGPermHom fDiag gStep π).1.injective
    change (layeredTwoQBMGPermHom fDiag gStep π).1
      (((layeredTwoQBMGPermHom fDiag gStep π)⁻¹).1 _) = _
    rw [← RelIso.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, RelIso.one_apply,
      layeredTwoQBMGPermHom_apply_inl]
    have hπ : π x = fn x := rfl
    simp only [layeredUConj, i₀, lt_self_iff_false, ↓reduceDIte, Equiv.Perm.one_def,
      Equiv.refl_symm, Equiv.refl_apply, hπ]
  have hfix : ∀ k : ℕ, (hk : k < s) →
      (∀ x : Fin m, h.1 (Sum.inl (⟨k, hk⟩, x)) = Sum.inl (⟨k, hk⟩, x)) ∧
      (∀ y : Fin m, h.1 (Sum.inr (⟨k, hk⟩, y)) = Sum.inr (⟨k, hk⟩, y)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hU : ∀ x : Fin m, h.1 (Sum.inl (⟨0, hk⟩, x)) = Sum.inl (⟨0, hk⟩, x) := hh0
      refine ⟨hU, fun y ↦ ?_⟩
      obtain ⟨y', hy'⟩ := hhR ⟨0, hk⟩ y
      let x := (fDiag ⟨0, hk⟩).symm y
      have hadj : D.Adj (Sum.inl (⟨0, hk⟩, x)) (Sum.inr (⟨0, hk⟩, y)) :=
        ⟨le_refl 0, by rw [fBlock_self]; exact (fDiag ⟨0, hk⟩).apply_symm_apply y⟩
      have hadj' := h.1.map_rel_iff.mpr hadj
      rw [hU x, hy'] at hadj'
      obtain ⟨_, hfx⟩ := hadj'
      rw [fBlock_self, (fDiag ⟨0, hk⟩).apply_symm_apply] at hfx
      rw [hy', hfx]
    | succ k ih =>
      intro hk
      obtain ⟨_, hWk⟩ := ih (by omega)
      have hU : ∀ x : Fin m, h.1 (Sum.inl (⟨k + 1, hk⟩, x)) = Sum.inl (⟨k + 1, hk⟩, x) := by
        intro x
        obtain ⟨x', hx'⟩ := hhL ⟨k + 1, hk⟩ x
        let y := (gStep ⟨k, by omega⟩ hk).symm x
        have hadj : D.Adj (Sum.inr (⟨k, by omega⟩, y)) (Sum.inl (⟨k + 1, hk⟩, x)) :=
          ⟨by simp, by rw [gBlock_succ]; exact (gStep ⟨k, by omega⟩ hk).apply_symm_apply x⟩
        have hadj' := h.1.map_rel_iff.mpr hadj
        rw [hWk y, hx'] at hadj'
        obtain ⟨_, hgy⟩ := hadj'
        rw [gBlock_succ, (gStep ⟨k, by omega⟩ hk).apply_symm_apply] at hgy
        rw [hx', hgy]
      refine ⟨hU, fun y ↦ ?_⟩
      obtain ⟨y', hy'⟩ := hhR ⟨k + 1, hk⟩ y
      let x := (fDiag ⟨k + 1, hk⟩).symm y
      have hadj : D.Adj (Sum.inl (⟨k + 1, hk⟩, x)) (Sum.inr (⟨k + 1, hk⟩, y)) :=
        ⟨le_refl _, by rw [fBlock_self]; exact (fDiag ⟨k + 1, hk⟩).apply_symm_apply y⟩
      have hadj' := h.1.map_rel_iff.mpr hadj
      rw [hU x, hy'] at hadj'
      obtain ⟨_, hfx⟩ := hadj'
      rw [fBlock_self, (fDiag ⟨k + 1, hk⟩).apply_symm_apply] at hfx
      rw [hy', hfx]
  have hh1 : h = 1 := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with ⟨i, x⟩ | ⟨j, y⟩
    · exact (hfix i.val i.2).1 x
    · exact (hfix j.val j.2).2 y)
  exact ⟨π, inv_mul_eq_one.mp hh1⟩

/-- Full group isomorphism `Equiv.Perm (Fin m) ≃* (layeredTwoQBMG fDiag gStep).colorPreservingAut
U` for `1 ≤ s` (`L578-586`). -/
noncomputable def colorPreservingAutLayeredEquiv {s m : ℕ} (hs : 1 ≤ s)
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) ≃*
      (layeredTwoQBMG fDiag gStep).colorPreservingAut (Set.range Sum.inl) :=
  MulEquiv.ofBijective (layeredTwoQBMGPermHom fDiag gStep)
    ⟨injective_layeredTwoQBMGPermHom hs fDiag gStep,
      surjective_layeredTwoQBMGPermHom hs fDiag gStep⟩

/-- The image subgroup `(layeredTwoQBMGPermHom fDiag gStep).range` acts transitively on every
block `U_i` and `W_j` (`L586`). -/
theorem layeredTwoQBMGPermHom_range_transitive_blocks {s m : ℕ}
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    (∀ (i : Fin s) (x y : Fin m),
      ∃ g ∈ (layeredTwoQBMGPermHom fDiag gStep).range,
        g.1 (Sum.inl (i, x)) = Sum.inl (i, y)) ∧
    (∀ (j : Fin s) (x y : Fin m),
      ∃ g ∈ (layeredTwoQBMGPermHom fDiag gStep).range,
        g.1 (Sum.inr (j, x)) = Sum.inr (j, y)) := by
  refine ⟨fun i x y ↦ ?_, fun j x y ↦ ?_⟩
  · let ci := layeredUConj fDiag gStep i
    refine ⟨layeredTwoQBMGPermHom fDiag gStep (Equiv.swap (ci.symm x) (ci.symm y)), ⟨_, rfl⟩, ?_⟩
    simp [ci]
  · let cj := layeredWConj fDiag gStep j
    refine ⟨layeredTwoQBMGPermHom fDiag gStep (Equiv.swap (cj.symm x) (cj.symm y)), ⟨_, rfl⟩, ?_⟩
    simp [cj]

/-- Exact `Aut_I`-orbit characterization for `layeredTwoQBMG`: the `Aut_I`-orbits partition the
vertices precisely into the `2 * s` blocks `U_i` and `W_j` (`L586`). -/
theorem layeredTwoQBMG_orbitRel_iff {s m : ℕ} (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m))
    (u v : (Fin s × Fin m) ⊕ (Fin s × Fin m)) :
    MulAction.orbitRel
        ((layeredTwoQBMG fDiag gStep).colorPreservingAut (Set.range Sum.inl)) _ u v ↔
      (∃ i x₁ x₂, u = Sum.inl (i, x₁) ∧ v = Sum.inl (i, x₂)) ∨
      (∃ j y₁ y₂, u = Sum.inr (j, y₁) ∧ v = Sum.inr (j, y₂)) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hgL, hgR⟩ := colorPreservingAut_layered_preserves_layer fDiag gStep g
    rcases v with ⟨i, x⟩ | ⟨j, y⟩
    · obtain ⟨x', hx'⟩ := hgL i x
      exact .inl ⟨i, x', x, hg ▸ hx', rfl⟩
    · obtain ⟨y', hy'⟩ := hgR j y
      exact .inr ⟨j, y', y, hg ▸ hy', rfl⟩
  · obtain ⟨hU, hW⟩ := layeredTwoQBMGPermHom_range_transitive_blocks fDiag gStep
    rintro (⟨i, x₁, x₂, rfl, rfl⟩ | ⟨j, y₁, y₂, rfl, rfl⟩)
    · obtain ⟨g, _, hg⟩ := hU i x₂ x₁
      exact ⟨g, hg⟩
    · obtain ⟨g, _, hg⟩ := hW j y₂ y₁
      exact ⟨g, hg⟩

end LayeredConstruction

/-! ### 2. Main Realization Theorem for Thin Proper 2-qBMGs (`Theorem 5.8`, `the2410204`) -/

section Theorem58

/-- **Theorem 5.8 (`the2410204`, `L589-590`)**: for any integers `m, s ≥ 2`, there exists a
proper, thin 2-qBMG `(D, U, W)` on `2 * m * s` vertices whose color-preserving automorphism group
`D.colorPreservingAut U` contains a subgroup `Γ` (in fact `Γ = D.colorPreservingAut U`)
isomorphic to `Equiv.Perm (Fin m)`. -/
theorem exists_proper_thin_twoQBMG_perm_subgroup (m s : ℕ) (hm : 2 ≤ m) (hs : 2 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (U W : Set V) (Γ : Subgroup (D.Iso D)),
      Fintype.card V = 2 * m * s ∧
      Γ ≤ D.colorPreservingAut U ∧
      IsProperTwoQBMG D U W ∧
      D.IsTwinFree ∧
      Nonempty (Equiv.Perm (Fin m) ≃* Γ) := by
  let V := (Fin s × Fin m) ⊕ (Fin s × Fin m)
  let fDiag : Fin s → Equiv.Perm (Fin m) := fun _ ↦ 1
  let gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m) := fun _ _ ↦ 1
  let D := layeredTwoQBMG fDiag gStep
  let U : Set V := Set.range Sum.inl
  let W : Set V := Set.range Sum.inr
  let hom := layeredTwoQBMGPermHom fDiag gStep
  let Γ : Subgroup (D.Iso D) := (hom.range).map (D.colorPreservingAut U).subtype
  have hΓ : Γ ≤ D.colorPreservingAut U := by
    rintro _ ⟨g, _, rfl⟩; exact g.2
  have hinj : Injective hom := injective_layeredTwoQBMGPermHom (by omega) fDiag gStep
  let eqv1 : Equiv.Perm (Fin m) ≃* hom.range := MonoidHom.ofInjective hinj
  let eqv2 : hom.range ≃* Γ := Subgroup.equivMapOfInjective _ _ (Subtype.val_injective)
  have hcard : Fintype.card V = 2 * m * s := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨V, inferInstance, D, U, W, Γ, hcard, hΓ,
    isProperTwoQBMG_layeredTwoQBMG hs (by omega) fDiag gStep,
    isTwinFree_layeredTwoQBMG fDiag gStep,
    ⟨eqv1.trans eqv2⟩⟩

end Theorem58

end Papers.arxiv_2502_18944
