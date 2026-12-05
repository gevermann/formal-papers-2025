module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2509_08296.LabeledMultigraphs

/-!
# Unitary `S_N`-Representations, Edge-Inversion Parity, and Quantum Automorphisms

Formalizes Section 2.2–2.3 of Kassahun Betre and Nathan Lewis, *Dynamical Quantum Multigraphs*
(`arXiv:2509.08296v1`):

1. Edge-inversion count `edgeInversionCount` and its parity relation
   `(-1) ^ edgeInversionCount N π = Equiv.Perm.sign π` under vertex transpositions.
2. Unitary representations `dirPermOp`, `symPermOp`, `antisymPermOp` of `Equiv.Perm (Fin N)` on
   `ℋ_tot`, `ℋ^S_MG`, and `ℋ^A_MG`, together with quantum automorphism groups `Γ(|G⟩)`.

## Main declarations

* `edgeInversionCount`, `neg_one_pow_edgeInversionCount`: number of unordered vertex pairs inverted
  by a permutation and its sign parity identity.
* `dirPermOp`, `symPermOp`, `antisymPermOp`: unitary representations of `Equiv.Perm (Fin N)` on
  directed, symmetric undirected, and antisymmetric undirected quantum multigraph spaces.
* `dirQuantumAut`, `symQuantumAut`, `antisymQuantumAut`, `antisymQuantumAut_eq_sym`: quantum
  automorphism subgroups.
* `fig2LeftConfig`, `fig2RightConfig`, `fig2_dirPerm_benchmark`, `fig3LeftConfig`,
  `fig3_left_antisymPerm_benchmark`: Fig. 2 and Fig. 3 (Left) action benchmarks.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 2.2–2.3
  (lines 185–234, 317–320, Eqs. 189, 196–200, 229–232; `\label{fig:quantumGraphs}`,
  `\label{fig:quantumUndirectedGraphs}`).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-! ### 1. Edge-Inversion Count and Permutation Sign Parity -/

/-- Number of unordered pairs `i < j` in `Fin N` inverted by a permutation `π : Equiv.Perm (Fin N)`.
Every inverted pair flips `[π(i) π(j)] = -[π(j) π(i)]` in the antisymmetric Hilbert space
`ℋ^A_MG`. -/
def edgeInversionCount (N : ℕ) (π : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ π p.2 < π p.1)).card

private def invPairs (N : ℕ) (π : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ π p.2 < π p.1)

private theorem mem_invPairs_iff {N : ℕ} {π : Equiv.Perm (Fin N)} {p : Fin N × Fin N} :
    p ∈ invPairs N π ↔ p.1 < p.2 ∧ π p.2 < π p.1 := by
  simp [invPairs]

private theorem adj_swap_lt_iff {N : ℕ} {x y w : Fin N} (hadj : x.1 + 1 = y.1)
    (hwx : w ≠ x) (hwy : w ≠ y) :
    (Equiv.swap x y w < Equiv.swap x y x ↔ w < x) ∧
    (Equiv.swap x y x < Equiv.swap x y w ↔ x < w) ∧
    (Equiv.swap x y w < Equiv.swap x y y ↔ w < y) ∧
    (Equiv.swap x y y < Equiv.swap x y w ↔ y < w) := by
  rw [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hwx' : w.1 ≠ x.1 := Fin.val_ne_of_ne hwx
  have hwy' : w.1 ≠ y.1 := Fin.val_ne_of_ne hwy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.lt_def] <;> omega

private theorem edgeInversionCount_adj_swap_mul {N : ℕ} (f : Equiv.Perm (Fin N))
    {x y : Fin N} (hadj : x.1 + 1 = y.1) :
    (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) % 2 = 1 := by
  have hxy : x ≠ y := Fin.ne_of_val_ne (by omega)
  have hlt : x < y := Fin.lt_def.mpr (by omega)
  have hfa : f (f⁻¹ x) = x := f.apply_symm_apply x
  have hfb : f (f⁻¹ y) = y := f.apply_symm_apply y
  have hab : f⁻¹ x ≠ f⁻¹ y := f.symm.injective.ne hxy
  generalize ha0 : f⁻¹ x = a0 at hfa hab ⊢
  generalize hb0 : f⁻¹ y = b0 at hfb hab ⊢
  let p0 : Fin N × Fin N := (min a0 b0, max a0 b0)
  have hsd_eq : symmDiff (invPairs N (Equiv.swap x y * f)) (invPairs N f) = {p0} := by
    ext p
    rw [Finset.mem_symmDiff, Finset.mem_singleton, mem_invPairs_iff, mem_invPairs_iff]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hp : p = p0
    · rw [hp]
      rcases lt_or_gt_of_ne hab with ha | hb
      · simp only [p0, min_eq_left (le_of_lt ha), max_eq_right (le_of_lt ha), ha, hfa, hfb,
          Equiv.swap_apply_left, Equiv.swap_apply_right, true_and, iff_true]
        exact Or.inl ⟨hlt, not_lt_of_gt hlt⟩
      · simp only [p0, min_eq_right (le_of_lt hb), max_eq_left (le_of_lt hb), hb, hfa, hfb,
          Equiv.swap_apply_left, Equiv.swap_apply_right, true_and, iff_true]
        exact Or.inr ⟨hlt, not_lt_of_gt hlt⟩
    · simp only [hp, iff_false]
      by_cases h12 : p.1 < p.2
      · simp only [h12, true_and]
        have hne_pair : ¬((p.1 = a0 ∧ p.2 = b0) ∨ (p.1 = b0 ∧ p.2 = a0)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hle : a0 ≤ b0 := by rw [← h1, ← h2]; exact le_of_lt h12
            apply hp; ext
            · simp [p0, min_eq_left hle, h1]
            · simp [p0, max_eq_right hle, h2]
          · have hle : b0 ≤ a0 := by rw [← h1, ← h2]; exact le_of_lt h12
            apply hp; ext
            · simp [p0, min_eq_right hle, h1]
            · simp [p0, max_eq_left hle, h2]
        have hp12 : p.1 ≠ p.2 := ne_of_lt h12
        by_cases h1a : p.1 = a0
        · have h2b : p.2 ≠ b0 := fun h2 ↦ hne_pair (Or.inl ⟨h1a, h2⟩)
          have h2a : p.2 ≠ a0 := fun h2 ↦ hp12 (h1a.trans h2.symm)
          have hsw := adj_swap_lt_iff hadj
            (fun h ↦ h2a (f.injective (h.trans hfa.symm)))
            (fun h ↦ h2b (f.injective (h.trans hfb.symm)))
          rw [h1a, hfa, hsw.1]
          tauto
        · by_cases h1b : p.1 = b0
          · have h2a : p.2 ≠ a0 := fun h2 ↦ hne_pair (Or.inr ⟨h1b, h2⟩)
            have h2b : p.2 ≠ b0 := fun h2 ↦ hp12 (h1b.trans h2.symm)
            have hsw := adj_swap_lt_iff hadj
              (fun h ↦ h2a (f.injective (h.trans hfa.symm)))
              (fun h ↦ h2b (f.injective (h.trans hfb.symm)))
            rw [h1b, hfb, hsw.2.2.1]
            tauto
          · by_cases h2a : p.2 = a0
            · have hsw := adj_swap_lt_iff hadj
                (fun h ↦ h1a (f.injective (h.trans hfa.symm)))
                (fun h ↦ h1b (f.injective (h.trans hfb.symm)))
              rw [h2a, hfa, hsw.2.1]
              tauto
            · by_cases h2b : p.2 = b0
              · have hsw := adj_swap_lt_iff hadj
                  (fun h ↦ h1a (f.injective (h.trans hfa.symm)))
                  (fun h ↦ h1b (f.injective (h.trans hfb.symm)))
                rw [h2b, hfb, hsw.2.2.2]
                tauto
              · rw [Equiv.swap_apply_of_ne_of_ne
                    (fun h ↦ h2a (f.injective (h.trans hfa.symm)))
                    (fun h ↦ h2b (f.injective (h.trans hfb.symm))),
                  Equiv.swap_apply_of_ne_of_ne
                    (fun h ↦ h1a (f.injective (h.trans hfa.symm)))
                    (fun h ↦ h1b (f.injective (h.trans hfb.symm)))]
                tauto
      · simp [h12]
  let S₁ := invPairs N (Equiv.swap x y * f)
  let S₂ := invPairs N f
  have hcard_sd : (symmDiff S₁ S₂).card + 2 * (S₁ ∩ S₂).card = S₁.card + S₂.card := by
    rw [symmDiff_def]
    rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
    have h2 := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at h2
    omega
  have hsd1 : (symmDiff S₁ S₂).card = 1 := by
    change (symmDiff (invPairs N (Equiv.swap x y * f)) (invPairs N f)).card = 1
    rw [hsd_eq, Finset.card_singleton]
  change (S₁.card + S₂.card) % 2 = 1
  omega

private theorem swap_eq_conj_adj {N : ℕ} {x z y : Fin N}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Equiv.swap x y = Equiv.swap x z * Equiv.swap z y * Equiv.swap x z := by
  ext w
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private theorem edgeInversionCount_swap_mul_parity {N : ℕ} (f : Equiv.Perm (Fin N))
    {x y : Fin N} (hlt : x < y) :
    (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) % 2 = 1 := by
  obtain ⟨d, hd⟩ : ∃ d, y.1 - x.1 = d := ⟨y.1 - x.1, rfl⟩
  induction d using Nat.strong_induction_on generalizing x y f with
  | ind d ih =>
    by_cases hadj : x.1 + 1 = y.1
    · exact edgeInversionCount_adj_swap_mul f hadj
    · have hlt_val : x.1 < y.1 := hlt
      have hz_lt : x.1 + 1 < N := by omega
      let z : Fin N := ⟨x.1 + 1, hz_lt⟩
      have hxy : x ≠ y := ne_of_lt hlt
      have hxz : x ≠ z := Fin.ne_of_val_ne (by dsimp [z]; omega)
      have hyz : y ≠ z := Fin.ne_of_val_ne (by dsimp [z]; omega)
      have hzy : z < y := Fin.lt_def.mpr (by dsimp [z]; omega)
      have hadj_xz : x.1 + 1 = z.1 := rfl
      rw [swap_eq_conj_adj hxy hxz hyz, mul_assoc, mul_assoc]
      have h1 := edgeInversionCount_adj_swap_mul
        (Equiv.swap z y * (Equiv.swap x z * f)) hadj_xz
      have h2 := ih (y.1 - z.1) (by dsimp [z]; omega) (Equiv.swap x z * f) hzy rfl
      have h3 := edgeInversionCount_adj_swap_mul f hadj_xz
      omega

/-- Parity of `edgeInversionCount N π` equals `Equiv.Perm.sign π`. -/
theorem neg_one_pow_edgeInversionCount (N : ℕ) (π : Equiv.Perm (Fin N)) :
    ((-1 : ℤ) ^ edgeInversionCount N π) = (Equiv.Perm.sign π : ℤ) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have hempty : edgeInversionCount N 1 = 0 := by
      rw [edgeInversionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ h
      exact not_lt_of_ge (le_of_lt h.1) h.2
    simp [hempty]
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, ← ih]
    have hparity :
        (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) % 2 = 1 := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact edgeInversionCount_swap_mul_parity f hlt
      · rw [Equiv.swap_comm]
        exact edgeInversionCount_swap_mul_parity f hgt
    have hpow : (-1 : ℤ) ^ (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) =
        -1 := by
      rw [← Nat.div_add_mod (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) 2,
        hparity, pow_add, pow_mul]
      norm_num
    have hsq : (-1 : ℤ) ^ (edgeInversionCount N f + edgeInversionCount N f) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ edgeInversionCount N (Equiv.swap x y * f)
          = (-1 : ℤ) ^ (edgeInversionCount N (Equiv.swap x y * f) + edgeInversionCount N f) *
              (-1 : ℤ) ^ edgeInversionCount N f := by
            rw [← pow_add, add_assoc, pow_add, hsq, mul_one]
      _ = -((-1 : ℤ) ^ edgeInversionCount N f) := by rw [hpow, neg_one_mul]

/-! ### 2. Unitary `S_N`-Representations and Quantum Automorphisms -/

/-- Extensionality for linear operators on `DirQuantumSpace N D` on computational basis kets. -/
theorem dirQuantumSpace_ext_ket {N D : ℕ}
    (T₁ T₂ : Module.End ℂ (DirQuantumSpace N D))
    (hket : ∀ b : DirMultigraphConfig N D, T₁ (dirKet b) = T₂ (dirKet b)) :
    T₁ = T₂ := by
  ext ψ c
  classical
  have hψ : ψ = ∑ b : DirMultigraphConfig N D, ψ.ofLp b • dirKet b := by
    ext x
    simp
  have hlin : T₁ ψ = T₂ ψ := by
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul, hket]
  exact congrArg (fun v : DirQuantumSpace N D ↦ v.ofLp c) hlin

/-- Extensionality for linear operators on `UndirQuantumSpace N D` on computational basis kets. -/
theorem undirQuantumSpace_ext_ket {N D : ℕ}
    (T₁ T₂ : Module.End ℂ (UndirQuantumSpace N D))
    (hket : ∀ b : UndirMultigraphConfig N D, T₁ (undirKet b) = T₂ (undirKet b)) :
    T₁ = T₂ := by
  ext ψ c
  classical
  have hψ : ψ = ∑ b : UndirMultigraphConfig N D, ψ.ofLp b • undirKet b := by
    ext x
    simp
  have hlin : T₁ ψ = T₂ ψ := by
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul, hket]
  exact congrArg (fun v : UndirQuantumSpace N D ↦ v.ofLp c) hlin

/-- Unitary permutation representation of `Equiv.Perm (Fin N)` on `DirQuantumSpace N D`. -/
noncomputable def dirPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    Module.End ℂ (DirQuantumSpace N D) where
  toFun ψ := ∑ c : DirMultigraphConfig N D, ψ.ofLp c • dirKet (permDirConfig π c)
  map_add' ψ₁ ψ₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem dirPermOp_dirKet {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : DirMultigraphConfig N D) :
    dirPermOp π (dirKet c) = dirKet (permDirConfig π c) := by
  classical
  simp only [dirPermOp, LinearMap.coe_mk, AddHom.coe_mk, dirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

@[simp]
theorem dirPermOp_one {N D : ℕ} :
    dirPermOp (1 : Equiv.Perm (Fin N)) = (1 : Module.End ℂ (DirQuantumSpace N D)) := by
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp

/-- Multiplicativity of the directed permutation representation `dirPermOp`. -/
theorem dirPermOp_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) :
    (dirPermOp (π₁ * π₂) : Module.End ℂ (DirQuantumSpace N D)) =
      dirPermOp π₁ * dirPermOp π₂ := by
  refine dirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp [mul_apply_eq_comp, permDirConfig_mul]

/-- Unitarity of `dirPermOp π` on `DirQuantumSpace N D`. -/
theorem inner_dirPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) (ψ₁ ψ₂ : DirQuantumSpace N D) :
    inner ℂ (dirPermOp π ψ₁) (dirPermOp π ψ₂) = inner ℂ ψ₁ ψ₂ := by
  classical
  have h₁ : ψ₁ = ∑ b : DirMultigraphConfig N D, ψ₁.ofLp b • dirKet b := by
    ext x; simp
  have h₂ : ψ₂ = ∑ b : DirMultigraphConfig N D, ψ₂.ofLp b • dirKet b := by
    ext x; simp
  have hinj : Function.Injective (permDirConfig π : DirMultigraphConfig N D → _) := by
    intro c₁ c₂ h
    calc
      c₁ = permDirConfig π⁻¹ (permDirConfig π c₁) := by
            rw [← permDirConfig_mul, inv_mul_cancel, permDirConfig_one]
      _ = permDirConfig π⁻¹ (permDirConfig π c₂) := by rw [h]
      _ = c₂ := by
            rw [← permDirConfig_mul, inv_mul_cancel, permDirConfig_one]
  conv_lhs => rw [h₁, h₂]
  conv_rhs => rw [h₁, h₂]
  simp only [map_sum, map_smul, dirPermOp_dirKet, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, inner_dirKet, hinj.eq_iff]

/-- Quantum automorphism group `Γ(|G⟩) = {π ∈ S_N | π |G⟩ = |G⟩}` on `DirQuantumSpace N D`. -/
def dirQuantumAut {N D : ℕ} (ψ : DirQuantumSpace N D) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | dirPermOp π ψ = ψ}
  mul_mem' {π₁ π₂} h₁ h₂ := by
    have hmul := LinearMap.congr_fun (dirPermOp_mul π₁ π₂) ψ
    rw [mul_apply_eq_comp, h₂, h₁] at hmul
    exact hmul
  one_mem' := by simp
  inv_mem' {π} h := by
    have hmul := LinearMap.congr_fun (dirPermOp_mul π⁻¹ π) ψ
    rw [inv_mul_cancel, dirPermOp_one, mul_apply_eq_comp, h] at hmul
    exact hmul.symm

@[simp]
theorem mem_dirQuantumAut {N D : ℕ} (ψ : DirQuantumSpace N D) (π : Equiv.Perm (Fin N)) :
    π ∈ dirQuantumAut ψ ↔ dirPermOp π ψ = ψ := Iff.rfl

/-- Symmetric unitary representation of `Equiv.Perm (Fin N)` on `UndirQuantumSpace N D`
(`ℋ^S_MG`). -/
noncomputable def symPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    Module.End ℂ (UndirQuantumSpace N D) where
  toFun ψ := ∑ c : UndirMultigraphConfig N D, ψ.ofLp c • undirKet (permUndirConfig π c)
  map_add' ψ₁ ψ₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a ψ := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem symPermOp_undirKet {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : UndirMultigraphConfig N D) :
    symPermOp π (undirKet c) = undirKet (permUndirConfig π c) := by
  classical
  simp only [symPermOp, LinearMap.coe_mk, AddHom.coe_mk, undirKet_ofLp]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ c)).elim

@[simp]
theorem symPermOp_one {N D : ℕ} :
    symPermOp (1 : Equiv.Perm (Fin N)) = (1 : Module.End ℂ (UndirQuantumSpace N D)) := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp

/-- Multiplicativity of the symmetric undirected permutation representation `symPermOp`. -/
theorem symPermOp_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) :
    (symPermOp (π₁ * π₂) : Module.End ℂ (UndirQuantumSpace N D)) =
      symPermOp π₁ * symPermOp π₂ := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp [mul_apply_eq_comp, permUndirConfig_mul]

/-- Antisymmetric unitary representation of `Equiv.Perm (Fin N)` on `UndirQuantumSpace N D`
(`ℋ^A_MG`), multiplying by the edge-inversion sign `Equiv.Perm.sign π`. -/
noncomputable def antisymPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  ((Equiv.Perm.sign π : ℤ) : ℂ) • symPermOp π

/-- Explicit relation `antisymPermOp π = sgn(π) • symPermOp π`. -/
theorem antisymPermOp_eq_smul_symPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • symPermOp π := by
  dsimp [antisymPermOp]

@[simp]
theorem antisymPermOp_undirKet {N D : ℕ} (π : Equiv.Perm (Fin N)) (c : UndirMultigraphConfig N D) :
    antisymPermOp π (undirKet c) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • undirKet (permUndirConfig π c) := by
  simp [antisymPermOp]

/-- The antisymmetric action on any basis ket `|c⟩` multiplies the relabeled ket `|π • c⟩` by
`(-1) ^ edgeInversionCount N π`, counting inverted unordered vertex pairs. -/
theorem antisymPermOp_undirKet_eq_pow_edgeInversionCount {N D : ℕ} (π : Equiv.Perm (Fin N))
    (c : UndirMultigraphConfig N D) :
    antisymPermOp π (undirKet c) =
      ((-1 : ℂ) ^ edgeInversionCount N π) • undirKet (permUndirConfig π c) := by
  rw [antisymPermOp_undirKet]
  have h := congrArg (Int.cast (R := ℂ)) (neg_one_pow_edgeInversionCount N π)
  simpa using congrArg (· • undirKet (permUndirConfig π c)) h.symm

@[simp]
theorem antisymPermOp_one {N D : ℕ} :
    antisymPermOp (1 : Equiv.Perm (Fin N)) = (1 : Module.End ℂ (UndirQuantumSpace N D)) := by
  simp [antisymPermOp]

/-- Multiplicativity of the antisymmetric undirected permutation representation `antisymPermOp`. -/
theorem antisymPermOp_mul {N D : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) :
    (antisymPermOp (π₁ * π₂) : Module.End ℂ (UndirQuantumSpace N D)) =
      antisymPermOp π₁ * antisymPermOp π₂ := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  simp [mul_apply_eq_comp, Equiv.Perm.sign_mul, permUndirConfig_mul, smul_smul, mul_comm]

/-- Unitarity of `symPermOp π` on `UndirQuantumSpace N D`. -/
theorem inner_symPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) (ψ₁ ψ₂ : UndirQuantumSpace N D) :
    inner ℂ (symPermOp π ψ₁) (symPermOp π ψ₂) = inner ℂ ψ₁ ψ₂ := by
  classical
  have hψ₁ : ψ₁ = ∑ b : UndirMultigraphConfig N D, ψ₁.ofLp b • undirKet b := by
    ext x; simp
  have hψ₂ : ψ₂ = ∑ b : UndirMultigraphConfig N D, ψ₂.ofLp b • undirKet b := by
    ext x; simp
  have hinj : Function.Injective (permUndirConfig π : UndirMultigraphConfig N D → _) := by
    intro c₁ c₂ h
    calc
      c₁ = permUndirConfig π⁻¹ (permUndirConfig π c₁) := by
            rw [← permUndirConfig_mul, inv_mul_cancel, permUndirConfig_one]
      _ = permUndirConfig π⁻¹ (permUndirConfig π c₂) := by rw [h]
      _ = c₂ := by
            rw [← permUndirConfig_mul, inv_mul_cancel, permUndirConfig_one]
  conv_lhs => rw [hψ₁, hψ₂]
  conv_rhs => rw [hψ₁, hψ₂]
  simp only [map_sum, map_smul, symPermOp_undirKet, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, inner_undirKet, hinj.eq_iff]

/-- Unitarity of `antisymPermOp π` on `UndirQuantumSpace N D`. -/
theorem inner_antisymPermOp {N D : ℕ} (π : Equiv.Perm (Fin N)) (ψ₁ ψ₂ : UndirQuantumSpace N D) :
    inner ℂ (antisymPermOp π ψ₁) (antisymPermOp π ψ₂) = inner ℂ ψ₁ ψ₂ := by
  simp only [antisymPermOp, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    inner_symPermOp]
  have hsgn : ((Equiv.Perm.sign π : ℤ) : ℂ) *
      (starRingEnd ℂ ((Equiv.Perm.sign π : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [← mul_assoc, hsgn, one_mul]

/-- Quantum automorphism group `Γ(|G⟩^S) = {π ∈ S_N | π |G⟩^S = |G⟩^S}`. -/
def symQuantumAut {N D : ℕ} (ψ : UndirQuantumSpace N D) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | symPermOp π ψ = ψ}
  mul_mem' {π₁ π₂} h₁ h₂ := by
    have hmul := LinearMap.congr_fun (symPermOp_mul π₁ π₂) ψ
    rw [mul_apply_eq_comp, h₂, h₁] at hmul
    exact hmul
  one_mem' := by simp
  inv_mem' {π} h := by
    have hmul := LinearMap.congr_fun (symPermOp_mul π⁻¹ π) ψ
    rw [inv_mul_cancel, symPermOp_one, mul_apply_eq_comp, h] at hmul
    exact hmul.symm

/-- Quantum automorphism group `Γ(|G⟩^A) = {π ∈ S_N | π |G⟩^A = sgn(π) |G⟩^A}`. -/
def antisymQuantumAut {N D : ℕ} (ψ : UndirQuantumSpace N D) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | antisymPermOp π ψ = ((Equiv.Perm.sign π : ℤ) : ℂ) • ψ}
  mul_mem' {π₁ π₂} h₁ h₂ := by
    have hmul := LinearMap.congr_fun (antisymPermOp_mul π₁ π₂) ψ
    rw [mul_apply_eq_comp, h₂, map_smul, h₁, smul_smul,
      mul_comm (((Equiv.Perm.sign π₂ : ℤ) : ℂ)), ← Int.cast_mul,
      ← Units.val_mul, ← Equiv.Perm.sign_mul] at hmul
    exact hmul
  one_mem' := by simp
  inv_mem' {π} h := by
    have hmul := LinearMap.congr_fun (antisymPermOp_mul π⁻¹ π) ψ
    rw [inv_mul_cancel, antisymPermOp_one, mul_apply_eq_comp, h, map_smul] at hmul
    have hsgn : (((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
    have hone : ((1 : Module.End ℂ (UndirQuantumSpace N D)) ψ) = ψ := rfl
    rw [hone] at hmul
    calc
      antisymPermOp π⁻¹ ψ =
          (((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ)) •
            antisymPermOp π⁻¹ ψ := by
        rw [hsgn, one_smul]
      _ = ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) •
          (((Equiv.Perm.sign π : ℤ) : ℂ) • antisymPermOp π⁻¹ ψ) := by
        rw [smul_smul]
      _ = ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ) • ψ := by conv_rhs => rw [hmul]

@[simp]
theorem mem_symQuantumAut {N D : ℕ} (ψ : UndirQuantumSpace N D) (π : Equiv.Perm (Fin N)) :
    π ∈ symQuantumAut ψ ↔ symPermOp π ψ = ψ := Iff.rfl

@[simp]
theorem mem_antisymQuantumAut {N D : ℕ} (ψ : UndirQuantumSpace N D) (π : Equiv.Perm (Fin N)) :
    π ∈ antisymQuantumAut ψ ↔ antisymPermOp π ψ = ((Equiv.Perm.sign π : ℤ) : ℂ) • ψ := Iff.rfl

/-- On any vector `ψ : UndirQuantumSpace N D`, `antisymQuantumAut ψ` coincides with
`symQuantumAut ψ`. -/
theorem antisymQuantumAut_eq_sym {N D : ℕ} (ψ : UndirQuantumSpace N D) :
    antisymQuantumAut ψ = symQuantumAut ψ := by
  ext π
  simp only [antisymQuantumAut, symQuantumAut, Subgroup.mem_mk, antisymPermOp_eq_smul_symPermOp,
    LinearMap.smul_apply]
  change ((Equiv.Perm.sign π : ℤ) : ℂ) • symPermOp π ψ =
      ((Equiv.Perm.sign π : ℤ) : ℂ) • ψ ↔
    symPermOp π ψ = ψ
  constructor
  · intro h
    have hsgn : (((Equiv.Perm.sign π : ℤ) : ℂ)) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;> simp [h1]
    exact smul_right_injective _ hsgn h
  · intro h; rw [h]

/-- On any computational basis state `|c⟩`, `antisymQuantumAut (undirKet c)` coincides with
`symQuantumAut (undirKet c)`. -/
theorem antisymQuantumAut_undirKet_eq_sym {N D : ℕ} (c : UndirMultigraphConfig N D) :
    antisymQuantumAut (undirKet c) = symQuantumAut (undirKet c) :=
  antisymQuantumAut_eq_sym (undirKet c)

/-- Directed `N = 3, D = 2` state `|0⟩_{00}...|0⟩_{12}|1⟩_{20}|1⟩_{21}|1⟩_{22}` from Fig. 2
(Left, line 193, `quantumDigraphMultigraphs.pdf`). -/
def fig2LeftConfig : DirMultigraphConfig 3 2 :=
  fun e ↦ if e.1 = 2 then 1 else 0

/-- Image of `fig2LeftConfig` under transposition `(1 2)` (`2 ↔ 3` in 1-based indexing,
Eq. 198). -/
def fig2LeftPrimeConfig : DirMultigraphConfig 3 2 :=
  fun e ↦ if e.1 = 1 then 1 else 0

private def fig2RightRow : Fin 3 → Fin 3 → Fin 3
  | 0 => ![1, 2, 0]
  | 1 => ![1, 2, 0]
  | 2 => ![2, 1, 0]

/-- Directed `N = 3, D = 3` multigraph configuration from Fig. 2 (Right, line 179 and line 391). -/
def fig2RightConfig : DirMultigraphConfig 3 3 :=
  fun e ↦ fig2RightRow e.1 e.2

/-- Explicit coordinate values of `fig2RightConfig`. -/
theorem fig2RightConfig_eq :
    fig2RightConfig (0, 0) = 1 ∧ fig2RightConfig (0, 1) = 2 ∧ fig2RightConfig (0, 2) = 0 ∧
    fig2RightConfig (1, 0) = 1 ∧ fig2RightConfig (1, 1) = 2 ∧ fig2RightConfig (1, 2) = 0 ∧
    fig2RightConfig (2, 0) = 2 ∧ fig2RightConfig (2, 1) = 1 ∧ fig2RightConfig (2, 2) = 0 := by
  dsimp [fig2RightConfig, fig2RightRow]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def symSingleEdgeGraph {N : ℕ} (s : Sym2 (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ s(u, v) = s
  symm := ⟨fun _ _ ⟨hne, hs⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private theorem sym_permUndirEdge_val {N : ℕ} (π : Equiv.Perm (Fin N)) (e : UndirEdge N) :
    (permUndirEdge π e).1 = Sym2.map π e.1 := by
  have hadj : permSimpleGraph π (symSingleEdgeGraph e.1) =
      symSingleEdgeGraph (Sym2.map π e.1) := by
    ext u v; simp only [permSimpleGraph_adj, symSingleEdgeGraph]
    exact ⟨fun ⟨hne, hs⟩ ↦ ⟨fun h ↦ hne (by simp [h]), by rw [← hs]; simp⟩,
      fun ⟨hne, hs⟩ ↦ ⟨fun h ↦ hne (by simpa using h),
        by simpa [Sym2.map_map] using congrArg (Sym2.map (π⁻¹ : Equiv.Perm (Fin N))) hs⟩⟩
  have heval := congrFun (simpleGraphEquivConfig_perm π (symSingleEdgeGraph e.1))
    (permUndirEdge π e)
  rw [permUndirConfig_apply, permUndirEdge_inv_mul] at heval
  have he0 : simpleGraphEquivConfig N (symSingleEdgeGraph e.1) e = 0 := by
    rw [simpleGraphEquivConfig_apply_eq_zero_iff]; rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs; exact ⟨hs, rfl⟩
  rw [he0, hadj] at heval
  have hmem := (simpleGraphEquivConfig_apply_eq_zero_iff
    (symSingleEdgeGraph (Sym2.map π e.1)) (permUndirEdge π e)).mp heval
  rcases h : permUndirEdge π e with ⟨s', _⟩
  rw [h] at hmem; induction s' using Sym2.ind with | _ _ _ => exact hmem.2

/-- Fig. 2 (Left) directed permutation action benchmark (`quantumDigraphMultigraphs.pdf`,
Eqs. 196–200): `(0 1)` stabilizes `|fig2LeftConfig⟩`, `(1 2)` sends it to the distinct ket
`|fig2LeftPrimeConfig⟩`, and `|Γ(|fig2LeftConfig⟩)| = 2`. -/
theorem fig2_dirPerm_benchmark :
    dirPermOp (Equiv.swap 0 1) (dirKet fig2LeftConfig) = dirKet fig2LeftConfig ∧
    dirPermOp (Equiv.swap 1 2) (dirKet fig2LeftConfig) = dirKet fig2LeftPrimeConfig ∧
    dirKet fig2LeftPrimeConfig ≠ dirKet fig2LeftConfig ∧
    Equiv.swap 0 1 ∈ dirQuantumAut (dirKet fig2LeftConfig) ∧
    Equiv.swap 1 2 ∉ dirQuantumAut (dirKet fig2LeftConfig) ∧
    Nat.card (dirQuantumAut (dirKet fig2LeftConfig)) = 2 := by
  have hperm_iff : ∀ π : Equiv.Perm (Fin 3),
      permDirConfig π fig2LeftConfig = fig2LeftConfig ↔ π 2 = 2 := fun π ↦ by
    refine ⟨fun h ↦ ?_, fun h2 ↦ ?_⟩
    · have hv := congrFun h (π 2, 0)
      simp only [permDirConfig_apply, permDirEdge_def, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, fig2LeftConfig, ↓reduceIte] at hv
      by_contra hne; simp [hne] at hv
    · ext ⟨i, j⟩
      simp only [permDirConfig_apply, permDirEdge_def, fig2LeftConfig, Equiv.Perm.inv_def]
      have hiff : π.symm i = 2 ↔ i = 2 := by rw [Equiv.symm_apply_eq, h2]
      simp [hiff]
  have h01_cfg : permDirConfig (Equiv.swap 0 1) fig2LeftConfig = fig2LeftConfig :=
    (hperm_iff (Equiv.swap 0 1)).mpr (by decide)
  have h12_cfg : permDirConfig (Equiv.swap 1 2) fig2LeftConfig = fig2LeftPrimeConfig := by
    have hsw : ∀ i : Fin 3, (Equiv.swap (1 : Fin 3) 2)⁻¹ i = 2 ↔ i = 1 := by decide
    ext ⟨i, j⟩
    simp only [permDirConfig_apply, permDirEdge_def, fig2LeftConfig, fig2LeftPrimeConfig, hsw]
  have h01 : dirPermOp (Equiv.swap 0 1) (dirKet fig2LeftConfig) = dirKet fig2LeftConfig := by
    rw [dirPermOp_dirKet, h01_cfg]
  have h12 : dirPermOp (Equiv.swap 1 2) (dirKet fig2LeftConfig) = dirKet fig2LeftPrimeConfig := by
    rw [dirPermOp_dirKet, h12_cfg]
  have hne : dirKet fig2LeftPrimeConfig ≠ dirKet fig2LeftConfig := fun h ↦ by
    have heval := congrArg (fun v : DirQuantumSpace 3 2 ↦ v.ofLp fig2LeftConfig) h
    have hc : fig2LeftConfig ≠ fig2LeftPrimeConfig := fun heq ↦ by
      have hv := congrFun heq (2, 0); simp [fig2LeftConfig, fig2LeftPrimeConfig] at hv
    simp [dirKet_ofLp, hc] at heval
  have hcard : Nat.card (dirQuantumAut (dirKet fig2LeftConfig)) = 2 := by
    have hdec : Fintype.card {π : Equiv.Perm (Fin 3) // π 2 = 2} = 2 := by decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hdec)
    refine
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, (hperm_iff π).mp ?_⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rw [mem_dirQuantumAut, dirPermOp_dirKet] at hπ
      by_contra hne_cfg
      have heval := congrArg (fun v : DirQuantumSpace 3 2 ↦ v.ofLp fig2LeftConfig) hπ
      simp only [dirKet_ofLp, ↓reduceIte, Ne.symm hne_cfg] at heval
      norm_num at heval
    · rw [mem_dirQuantumAut, dirPermOp_dirKet, (hperm_iff π).mpr hπ]
  exact ⟨h01, h12, hne, h01, fun h ↦ hne (h12.symm.trans h), hcard⟩

/-- Undirected `N = 3, D = 2` antisymmetric state `|1⟩_{[01]}|1⟩_{[02]}|0⟩_{[12]}` from
Fig. 3 (Left, line 228, `quantumUdirectedGraphs.pdf`). -/
def fig3LeftConfig : UndirMultigraphConfig 3 2 :=
  fun e ↦ if e.1 = s(1, 2) then 0 else 1

/-- Image of `fig3LeftConfig` under transposition `(0 1)` (`|1⟩_{[01]}|0⟩_{[02]}|1⟩_{[12]}`,
Eq. 231). -/
def fig3LeftSwappedConfig : UndirMultigraphConfig 3 2 :=
  fun e ↦ if e.1 = s(0, 2) then 0 else 1

/-- Fig. 3 (Left) antisymmetric permutation action benchmark (`quantumUdirectedGraphs.pdf`,
Eqs. 230–232): `(0 1) |G⟩^A = -|1⟩_{[01]}|0⟩_{[02]}|1⟩_{[12]}`, `(1 2) |G⟩^A = -|G⟩^A`
(so `(1 2) ∈ Γ(|G⟩^A)`), and `|Γ(|G⟩^A)| = 2`. -/
theorem fig3_left_antisymPerm_benchmark :
    antisymPermOp (Equiv.swap 0 1) (undirKet fig3LeftConfig) = -undirKet fig3LeftSwappedConfig ∧
    antisymPermOp (Equiv.swap 1 2) (undirKet fig3LeftConfig) = -undirKet fig3LeftConfig ∧
    Equiv.swap 1 2 ∈ antisymQuantumAut (undirKet fig3LeftConfig) ∧
    Equiv.swap 0 1 ∉ antisymQuantumAut (undirKet fig3LeftConfig) ∧
    Nat.card (antisymQuantumAut (undirKet fig3LeftConfig)) = 2 := by
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hperm_val : ∀ (π : Equiv.Perm (Fin 3)) (e : UndirEdge 3),
      (permUndirEdge π⁻¹ e).1 = s(1, 2) ↔ e.1 = s(π 1, π 2) := fun π e ↦ by
    rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ a b =>
      rw [sym_permUndirEdge_val]
      simp [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have hperm_iff : ∀ π : Equiv.Perm (Fin 3),
      permUndirConfig π fig3LeftConfig = fig3LeftConfig ↔ s(π 1, π 2) = s(1, 2) := fun π ↦ by
    refine ⟨fun h ↦ ?_, fun h12 ↦ ?_⟩
    · have hne : π 1 ≠ π 2 := π.injective.ne (by decide)
      have hv := congrFun h ⟨s(π 1, π 2), by simp [hne]⟩
      simp only [permUndirConfig_apply, hperm_val, ↓reduceIte, fig3LeftConfig] at hv
      by_contra hns; simp [hns] at hv
    · ext e; simp only [permUndirConfig_apply, fig3LeftConfig, hperm_val, h12]
  have h01_cfg : permUndirConfig (Equiv.swap 0 1) fig3LeftConfig = fig3LeftSwappedConfig := by
    ext e; simp only [permUndirConfig_apply, fig3LeftConfig, fig3LeftSwappedConfig, hperm_val]
    have hsw : s(Equiv.swap (0 : Fin 3) 1 1, Equiv.swap (0 : Fin 3) 1 2) = s(0, 2) := by
      decide
    rw [hsw]
  have h12_cfg : permUndirConfig (Equiv.swap 1 2) fig3LeftConfig = fig3LeftConfig :=
    (hperm_iff (Equiv.swap 1 2)).mpr (by decide)
  have h01 : antisymPermOp (Equiv.swap 0 1) (undirKet fig3LeftConfig) =
      -undirKet fig3LeftSwappedConfig := by
    rw [antisymPermOp_undirKet, hs01, h01_cfg]; simp
  have h12 : antisymPermOp (Equiv.swap 1 2) (undirKet fig3LeftConfig) =
      -undirKet fig3LeftConfig := by
    rw [antisymPermOp_undirKet, hs12, h12_cfg]; simp
  have hmem12 : Equiv.swap 1 2 ∈ antisymQuantumAut (undirKet fig3LeftConfig) := by
    rw [mem_antisymQuantumAut, h12, hs12]; simp
  have hnot01 : Equiv.swap 0 1 ∉ antisymQuantumAut (undirKet fig3LeftConfig) := by
    rw [mem_antisymQuantumAut, h01, hs01]; intro h
    have hsw : undirKet fig3LeftSwappedConfig = undirKet fig3LeftConfig := by
      simpa using congrArg Neg.neg h
    have heval := congrArg (fun v : UndirQuantumSpace 3 2 ↦ v.ofLp fig3LeftConfig) hsw
    have hne : fig3LeftConfig ≠ fig3LeftSwappedConfig := fun heq ↦ by
      have hv := congrFun heq ⟨s(0, 2), by decide⟩
      simp [fig3LeftConfig, fig3LeftSwappedConfig] at hv
    simp [undirKet_ofLp, hne] at heval
  have hcard : Nat.card (antisymQuantumAut (undirKet fig3LeftConfig)) = 2 := by
    rw [antisymQuantumAut_undirKet_eq_sym]
    have hdec : Fintype.card {π : Equiv.Perm (Fin 3) // s(π 1, π 2) = s(1, 2)} = 2 := by
      decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hdec)
    refine
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π, (hperm_iff π).mp ?_⟩
        invFun := fun ⟨π, hπ⟩ ↦ ⟨π, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rw [mem_symQuantumAut, symPermOp_undirKet] at hπ
      by_contra hne_cfg
      have heval := congrArg (fun v : UndirQuantumSpace 3 2 ↦ v.ofLp fig3LeftConfig) hπ
      simp only [undirKet_ofLp, ↓reduceIte, Ne.symm hne_cfg] at heval
      norm_num at heval
    · rw [mem_symQuantumAut, symPermOp_undirKet, (hperm_iff π).mpr hπ]
  exact ⟨h01, h12, hmem12, hnot01, hcard⟩

end Papers.arxiv_2509_08296
