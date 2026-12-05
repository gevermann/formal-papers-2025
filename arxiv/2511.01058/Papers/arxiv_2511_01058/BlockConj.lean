module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01058.SylowSubgroup

/-!
# Block Conjugation Set, Stabilizer Sampling, and Double-Coset Log Sizes

This module characterizes the block conjugation set
$A(\sigma) = \{j \in [1 : k] \mid \sigma \eta_j \sigma^{-1} \in H\}$ and the double-coset
log-size $T(\sigma) = 2k - |A(\sigma)|$, formalizes the stabilizer sampling bijection from
Algorithm 1, proves $|H \sigma H| = p^{T(\sigma)}$ for both
`sylowBlockSubgroup p k` and arbitrary Sylow $p$-subgroups `P : Sylow p (Perm (Fin (p * k)))`,
and constructs elements realizing every coset log-size $a \in [k, 2k]$ for $p \ge 5$.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `blockConjSet`, `doubleCosetSizeLog`, `doubleCosetSizeLog_mem_Icc`,
  `blockCycle_conj_of_mul_blockShiftHom`, `blockCycle_mem_of_conj_blockShiftHom`,
  `blockCycle_conj_iff`.
* `blockShiftHomOn`, `blockShiftHomOn_injective`, `inter_conj_eq_range_blockShiftHomOn`,
  `card_inter_conj_sylowBlockSubgroup`.
* `stabilizerSamplePerm`, `stabilizerEquivBlockConjFun`, `card_stabilizer_sylowBlockSubgroup`.
* `card_doubleCoset_sylowBlockSubgroup`, `doubleCosetSizeLog_eq_of_mem_doubleCoset`,
  `sylowCosetLog`, `sylowCosetLog_sylowBlockSubgroup`, `card_doubleCoset_sylow_eq_pow`,
  `exists_doubleCosetSizeLog_eq`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{eq:T}`: `doubleCosetSizeLog`, `sylowCosetLog`, `card_doubleCoset_sylowBlockSubgroup`,
  `card_doubleCoset_sylow_eq_pow`.
* `\label{alg:stablizer}`: `stabilizerSamplePerm`, `stabilizerEquivBlockConjFun`,
  `card_stabilizer_sylowBlockSubgroup`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 3. Block conjugation set `A(σ)` and double-coset log size `T(σ)` -/

section BlockConj

variable (p k : ℕ)

/-- Set of block indices `j : Fin k` whose cyclic generator conjugates into `sylowBlockSubgroup p k`
under `σ`: `A(σ) = {j | σ * η_j * σ⁻¹ ∈ H}`. -/
noncomputable def blockConjSet (σ : Equiv.Perm (Fin (p * k))) : Finset (Fin k) :=
  @Finset.filter (Fin k) (fun j ↦ σ * blockCycle p k j * σ⁻¹ ∈ sylowBlockSubgroup p k)
    (Classical.decPred _) Finset.univ

theorem blockConjSet_def (σ : Equiv.Perm (Fin (p * k))) :
    blockConjSet p k σ =
      @Finset.filter (Fin k) (fun j ↦ σ * blockCycle p k j * σ⁻¹ ∈ sylowBlockSubgroup p k)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_blockConjSet_iff (σ : Equiv.Perm (Fin (p * k))) (j : Fin k) :
    j ∈ blockConjSet p k σ ↔ σ * blockCycle p k j * σ⁻¹ ∈ sylowBlockSubgroup p k := by
  classical
  simp only [blockConjSet_def]
  rw [Finset.mem_filter]
  convert (and_iff_right (Finset.mem_univ j))

/-- Double-coset log-size `T(σ) = 2 * k - |A(σ)|` for `sylowBlockSubgroup p k`. -/
noncomputable def doubleCosetSizeLog (σ : Equiv.Perm (Fin (p * k))) : ℕ :=
  2 * k - (blockConjSet p k σ).card

theorem doubleCosetSizeLog_def (σ : Equiv.Perm (Fin (p * k))) :
    doubleCosetSizeLog p k σ = 2 * k - (blockConjSet p k σ).card := rfl

/-- `doubleCosetSizeLog p k σ` always lies in `[k, 2 * k]`. -/
theorem doubleCosetSizeLog_mem_Icc (σ : Equiv.Perm (Fin (p * k))) :
    k ≤ doubleCosetSizeLog p k σ ∧ doubleCosetSizeLog p k σ ≤ 2 * k := by
  have hle : (blockConjSet p k σ).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  rw [doubleCosetSizeLog_def]
  omega

/-- Prime-field block-conjugation theorem: if `p` is prime and `σ` conjugates
`g = blockShiftHom p k v` into `h = blockShiftHom p k w`, then for every block `j` on which `v` acts
nontrivially (`v j ≠ 1`), there is a target block `j'` on which `w` acts nontrivially (`w j' ≠ 1`)
and an offset `r₀ : ZMod p` such that `σ` maps block `j` onto block `j'` affinely by
`i ↦ r₀ + (w j').toAdd * (v j).toAdd⁻¹ * i`. Consequently `j ∈ blockConjSet p k σ`. -/
theorem blockCycle_conj_of_mul_blockShiftHom [hp : Fact p.Prime]
    {σ : Equiv.Perm (Fin (p * k))} {v w : Fin k → Multiplicative (ZMod p)}
    (hconj : σ * blockShiftHom p k v * σ⁻¹ = blockShiftHom p k w) {j : Fin k}
    (hvj : v j ≠ 1) :
    ∃ (j' : Fin k) (r₀ : ZMod p),
      w j' ≠ 1 ∧
      (∀ i : Fin p,
        σ (blockEquiv p k (j, i)) =
          blockEquiv p k (j', (finZModEquiv p).symm
            (r₀ + (w j').toAdd * (v j).toAdd⁻¹ * finZModEquiv p i))) ∧
      j ∈ blockConjSet p k σ := by
  let g := blockShiftHom p k v
  let h := blockShiftHom p k w
  have hc0 : (v j).toAdd ≠ 0 := fun h0 ↦ hvj (Multiplicative.toAdd.injective h0)
  let x₀ := blockEquiv p k (j, (0 : Fin p))
  let pr := (blockEquiv p k).symm (σ x₀)
  let j' := pr.1
  let r₀ : ZMod p := finZModEquiv p pr.2
  have hσx₀ : σ x₀ = blockEquiv p k (j', (finZModEquiv p).symm r₀) := by
    have h1 : (finZModEquiv p).symm r₀ = pr.2 := (finZModEquiv p).symm_apply_apply pr.2
    rw [h1]
    exact ((blockEquiv p k).apply_symm_apply (σ x₀)).symm
  have hpow (n : ℕ) : (h ^ n) (σ x₀) = σ ((g ^ n) x₀) := by
    have hp' : h ^ n = σ * g ^ n * σ⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc h ^ (n + 1) = h ^ n * h := pow_succ _ _
          _ = σ * g ^ n * σ⁻¹ * (σ * g * σ⁻¹) := by rw [ih, hconj]
          _ = σ * (g ^ n * g) * σ⁻¹ := by group
          _ = σ * g ^ (n + 1) * σ⁻¹ := by rw [← pow_succ]
    rw [hp']
    simp [Equiv.Perm.mul_apply]
  have hpow_g (n : ℕ) : (g ^ n) x₀ =
      blockEquiv p k (j, (finZModEquiv p).symm ((n : ZMod p) * (v j).toAdd)) := by
    have hgn : g ^ n = blockShiftHom p k (v ^ n) := (map_pow (blockShiftHom p k) v n).symm
    rw [hgn]
    simp only [x₀, blockShiftHom_apply_blockEquiv, finZModEquiv_zero, zero_add, Pi.pow_apply,
      toAdd_pow, nsmul_eq_mul]
  have hpow_h (n : ℕ) : (h ^ n) (σ x₀) =
      blockEquiv p k (j', (finZModEquiv p).symm (r₀ + (n : ZMod p) * (w j').toAdd)) := by
    have hhn : h ^ n = blockShiftHom p k (w ^ n) := (map_pow (blockShiftHom p k) w n).symm
    rw [hσx₀, hhn]
    simp only [blockShiftHom_apply_blockEquiv, (finZModEquiv p).apply_symm_apply, Pi.pow_apply,
      toAdd_pow, nsmul_eq_mul]
  have hstep1 : σ (g x₀) = h (σ x₀) := by simpa using (hpow 1).symm
  have hne_g : g x₀ ≠ x₀ := by
    intro hfix
    have hfx : blockShiftHom p k v (blockEquiv p k (j, (0 : Fin p))) =
        blockEquiv p k (j, (0 : Fin p)) := hfix
    rw [blockShiftHom_apply_blockEquiv] at hfx
    have h2 : (finZModEquiv p).symm (finZModEquiv p 0 + (v j).toAdd) = (0 : Fin p) :=
      (Prod.ext_iff.mp ((blockEquiv p k).injective hfx)).2
    have h3 : finZModEquiv p 0 + (v j).toAdd = finZModEquiv p 0 := by
      rw [← (finZModEquiv p).apply_symm_apply (finZModEquiv p 0 + (v j).toAdd), h2]
    rw [finZModEquiv_zero, zero_add] at h3
    exact hc0 h3
  have hc'0 : (w j').toAdd ≠ 0 := by
    intro h0
    apply hne_g
    apply σ.injective
    rw [hstep1, hσx₀]
    dsimp only [h]
    rw [blockShiftHom_apply_blockEquiv, (finZModEquiv p).apply_symm_apply, h0, add_zero]
  have hwj' : w j' ≠ 1 := fun h1 ↦ hc'0 (congrArg Multiplicative.toAdd h1)
  have hmap (i : Fin p) :
      σ (blockEquiv p k (j, i)) =
        blockEquiv p k (j', (finZModEquiv p).symm
          (r₀ + (w j').toAdd * (v j).toAdd⁻¹ * finZModEquiv p i)) := by
    let z : ZMod p := finZModEquiv p i * (v j).toAdd⁻¹
    let n : ℕ := z.val
    have hn : (n : ZMod p) = z := ZMod.natCast_zmod_val z
    have hgn : (g ^ n) x₀ = blockEquiv p k (j, i) := by
      rw [hpow_g n, hn]
      congr 1; ext1
      · rfl
      · apply (finZModEquiv p).injective
        simp only [z, (finZModEquiv p).apply_symm_apply, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [← hgn, ← hpow n, hpow_h n, hn]
    congr 1; ext1
    · rfl
    · simp only [z]
      ring_nf
  refine ⟨j', r₀, hwj', hmap, (mem_blockConjSet_iff p k σ j).mpr ?_⟩
  rw [sylowBlockSubgroup_eq_range]
  refine ⟨Pi.mulSingle j' (Multiplicative.ofAdd ((w j').toAdd * (v j).toAdd⁻¹)), ?_⟩
  ext x
  obtain ⟨⟨b, r⟩, hx⟩ := (blockEquiv p k).surjective (σ⁻¹ x)
  have hx' : x = σ (blockEquiv p k (b, r)) := by
    calc x = σ (σ⁻¹ x) := (Equiv.apply_symm_apply σ x).symm
      _ = σ (blockEquiv p k (b, r)) := by rw [← hx]
  rw [hx']
  simp only [Equiv.Perm.mul_apply]
  have hinv : σ⁻¹ (σ (blockEquiv p k (b, r))) = blockEquiv p k (b, r) :=
    Equiv.symm_apply_apply σ _
  rw [hinv]
  by_cases hbj : b = j
  · subst hbj
    rw [blockCycle_apply_same, hmap r, hmap (finRotate p r), blockShiftHom_apply_blockEquiv,
      Pi.mulSingle_eq_same, toAdd_ofAdd, (finZModEquiv p).apply_symm_apply,
      finZModEquiv_finRotate]
    refine congrArg (fun z ↦ (blockEquiv p k (j', z) : ℕ)) (congrArg (finZModEquiv p).symm ?_)
    ring
  · rw [blockCycle_apply_ne p k hbj r]
    let pr' := (blockEquiv p k).symm (σ (blockEquiv p k (b, r)))
    let b' := pr'.1
    let sFin := pr'.2
    have hσb : σ (blockEquiv p k (b, r)) = blockEquiv p k (b', sFin) :=
      ((blockEquiv p k).apply_symm_apply (σ (blockEquiv p k (b, r)))).symm
    have hbb' : b' ≠ j' := by
      intro hb'
      rw [hb'] at hσb
      let t : ZMod p := (finZModEquiv p sFin - r₀) * (w j').toAdd⁻¹ * (v j).toAdd
      have ht : r₀ + (w j').toAdd * (v j).toAdd⁻¹ * t = finZModEquiv p sFin := by
        simp only [t]
        field_simp [hc'0, hc0]
        ring
      have heq := hmap ((finZModEquiv p).symm t)
      rw [(finZModEquiv p).apply_symm_apply, ht, (finZModEquiv p).symm_apply_apply] at heq
      have hsame := σ.injective (hσb.trans heq.symm)
      exact hbj (congrArg Prod.fst ((blockEquiv p k).injective hsame))
    rw [hσb, blockShiftHom_apply_blockEquiv, Pi.mulSingle_eq_of_ne hbb', toAdd_one, add_zero,
      (finZModEquiv p).symm_apply_apply]

/-- Corollary: if `p` is prime and `σ * g * σ⁻¹ = h` for `g, h ∈ H`, then every `j` in the cycle
support of `g` belongs to `blockConjSet p k σ`. -/
theorem blockCycle_mem_of_conj_blockShiftHom [hp : Fact p.Prime]
    {σ : Equiv.Perm (Fin (p * k))} {v w : Fin k → Multiplicative (ZMod p)}
    (hconj : σ * blockShiftHom p k v * σ⁻¹ = blockShiftHom p k w) {j : Fin k}
    (hvj : v j ≠ 1) : j ∈ blockConjSet p k σ := by
  obtain ⟨_, _, _, _, hmem⟩ := blockCycle_conj_of_mul_blockShiftHom p k hconj hvj
  exact hmem

/-- Characterization of `j ∈ blockConjSet p k σ` for prime `p`: `σ` maps block `j` onto some
block `j'` affinely by `i ↦ s + c * i` with `c ≠ 0` in `ZMod p`. -/
theorem blockCycle_conj_iff [hp : Fact p.Prime] (σ : Equiv.Perm (Fin (p * k)))
    (j : Fin k) :
    j ∈ blockConjSet p k σ ↔
      ∃ (j' : Fin k) (c s : ZMod p), c ≠ 0 ∧
        ∀ i : Fin p,
          σ (blockEquiv p k (j, i)) =
            blockEquiv p k (j', (finZModEquiv p).symm (s + c * finZModEquiv p i)) := by
  constructor
  · intro hj
    rw [mem_blockConjSet_iff, sylowBlockSubgroup_eq_range] at hj
    obtain ⟨w, hw⟩ := hj
    have hconj : σ * blockShiftHom p k (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p))) *
        σ⁻¹ = blockShiftHom p k w := by
      simpa [blockShiftHom_mulSingle_one] using hw.symm
    have h1ne : (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p)) :
        Fin k → Multiplicative (ZMod p)) j ≠ 1 := by
      simp [Pi.mulSingle_eq_same]
    obtain ⟨j', r₀, hwj', hmap, _⟩ := blockCycle_conj_of_mul_blockShiftHom p k hconj h1ne
    refine ⟨j', (w j').toAdd, r₀, fun h0 ↦ hwj' (Multiplicative.toAdd.injective h0), ?_⟩
    intro i
    simpa using hmap i
  · rintro ⟨j', c, s, hc, hmap⟩
    rw [mem_blockConjSet_iff, sylowBlockSubgroup_eq_range]
    refine ⟨Pi.mulSingle j' (Multiplicative.ofAdd c), ?_⟩
    ext x
    obtain ⟨⟨b, r⟩, hx⟩ := (blockEquiv p k).surjective (σ⁻¹ x)
    have hx' : x = σ (blockEquiv p k (b, r)) := by
      calc x = σ (σ⁻¹ x) := (Equiv.apply_symm_apply σ x).symm
        _ = σ (blockEquiv p k (b, r)) := by rw [← hx]
    rw [hx']
    simp only [Equiv.Perm.mul_apply]
    have hinv : σ⁻¹ (σ (blockEquiv p k (b, r))) = blockEquiv p k (b, r) :=
      Equiv.symm_apply_apply σ _
    rw [hinv]
    by_cases hbj : b = j
    · subst hbj
      rw [blockCycle_apply_same, hmap r, hmap (finRotate p r), blockShiftHom_apply_blockEquiv,
        Pi.mulSingle_eq_same, toAdd_ofAdd, (finZModEquiv p).apply_symm_apply,
        finZModEquiv_finRotate]
      refine congrArg (fun z ↦ (blockEquiv p k (j', z) : ℕ)) (congrArg (finZModEquiv p).symm ?_)
      ring
    · rw [blockCycle_apply_ne p k hbj r]
      let pr' := (blockEquiv p k).symm (σ (blockEquiv p k (b, r)))
      let b' := pr'.1
      let sFin := pr'.2
      have hσb : σ (blockEquiv p k (b, r)) = blockEquiv p k (b', sFin) :=
        ((blockEquiv p k).apply_symm_apply (σ (blockEquiv p k (b, r)))).symm
      have hbb' : b' ≠ j' := by
        intro hb'
        rw [hb'] at hσb
        let t : ZMod p := (finZModEquiv p sFin - s) * c⁻¹
        have ht : s + c * t = finZModEquiv p sFin := by
          simp only [t]; field_simp [hc]; ring
        have heq := hmap ((finZModEquiv p).symm t)
        rw [(finZModEquiv p).apply_symm_apply, ht, (finZModEquiv p).symm_apply_apply] at heq
        have hsame := σ.injective (hσb.trans heq.symm)
        exact hbj (congrArg Prod.fst ((blockEquiv p k).injective hsame))
      rw [hσb, blockShiftHom_apply_blockEquiv, Pi.mulSingle_eq_of_ne hbb', toAdd_one, add_zero,
        (finZModEquiv p).symm_apply_apply]

/-- Restriction of `blockShiftHom p k` to shifts supported on a subset `S ⊆ Fin k`. -/
def blockShiftHomOn [NeZero p] (S : Finset (Fin k)) :
    (↥S → Multiplicative (ZMod p)) →* Equiv.Perm (Fin (p * k)) :=
  (blockShiftHom p k).comp
    { toFun := fun v j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 1
      map_one' := by
        ext j
        by_cases hj : j ∈ S <;> simp [hj]
      map_mul' := fun a b ↦ by
        ext j
        by_cases hj : j ∈ S <;> simp [hj] }

theorem blockShiftHomOn_def [NeZero p] (S : Finset (Fin k)) :
    blockShiftHomOn p k S =
      (blockShiftHom p k).comp
        { toFun := fun v j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 1
          map_one' := by ext j; by_cases hj : j ∈ S <;> simp [hj]
          map_mul' := fun a b ↦ by ext j; by_cases hj : j ∈ S <;> simp [hj] } := rfl

/-- `blockShiftHomOn p k S` is injective. -/
theorem blockShiftHomOn_injective [NeZero p] (S : Finset (Fin k)) :
    Function.Injective (blockShiftHomOn p k S) := by
  intro v w hvw
  have h : (fun j ↦ if hj : j ∈ S then v ⟨j, hj⟩ else 1) =
      (fun j ↦ if hj : j ∈ S then w ⟨j, hj⟩ else 1) :=
    blockShiftHom_injective p k (by simpa [blockShiftHomOn_def] using hvw)
  ext ⟨j, hj⟩
  have h' := congr_fun h j
  simp only [hj, ↓reduceDIte] at h'
  exact h'

private lemma conj_blockShiftHom_subset_mem [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (S : Finset (Fin k)) (hS : S ⊆ blockConjSet p k σ)
    (v : Fin k → Multiplicative (ZMod p)) :
    σ * blockShiftHom p k (fun j ↦ if j ∈ S then v j else 1) * σ⁻¹ ∈ sylowBlockSubgroup p k := by
  induction S using Finset.induction_on with
  | empty =>
    have hone : (fun _ : Fin k ↦ (1 : Multiplicative (ZMod p))) = 1 := rfl
    simp [hone]
  | @insert j s hj ih =>
    have hs : s ⊆ blockConjSet p k σ := (Finset.subset_insert j s).trans hS
    have hmul : (fun b ↦ if b ∈ insert j s then v b else 1) =
        (Pi.mulSingle j (v j) : Fin k → Multiplicative (ZMod p)) *
          (fun b ↦ if b ∈ s then v b else 1) := by
      ext b
      by_cases hbj : b = j
      · subst hbj; simp [hj]
      · simp [hbj]
    simp_rw [hmul, map_mul]
    have hgrp : σ * (blockShiftHom p k (Pi.mulSingle j (v j)) *
        blockShiftHom p k (fun b ↦ if b ∈ s then v b else 1)) * σ⁻¹ =
        (σ * blockShiftHom p k (Pi.mulSingle j (v j)) * σ⁻¹) *
        (σ * blockShiftHom p k (fun b ↦ if b ∈ s then v b else 1) * σ⁻¹) := by group
    rw [hgrp]
    refine Subgroup.mul_mem _ ?_ (ih hs)
    have hpow : (Pi.mulSingle j (v j) : Fin k → Multiplicative (ZMod p)) =
        (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p)) :
          Fin k → Multiplicative (ZMod p)) ^ (v j).toAdd.val := by
      ext b
      by_cases hb : b = j
      · subst hb
        simp [← ofAdd_nsmul]
      · simp [hb]
    rw [hpow, map_pow, blockShiftHom_mulSingle_one, ← conj_pow]
    exact (sylowBlockSubgroup p k).pow_mem
      ((mem_blockConjSet_iff p k σ j).mp (hS (Finset.mem_insert_self j s))) _

/-- Exact identification `H ∩ σ⁻¹ H σ = (blockShiftHomOn p k (blockConjSet p k σ)).range`. -/
theorem inter_conj_eq_range_blockShiftHomOn [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k) =
      (blockShiftHomOn p k (blockConjSet p k σ)).range := by
  refine le_antisymm ?_ ?_
  · rintro g ⟨hgH, hgC⟩
    rw [sylowBlockSubgroup_eq_range] at hgH
    obtain ⟨v, rfl⟩ := hgH
    have hgC' : blockShiftHom p k v ∈ MulAut.conj σ⁻¹ • sylowBlockSubgroup p k := hgC
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
      MulAut.conj_apply, sylowBlockSubgroup_eq_range] at hgC'
    obtain ⟨w, hw⟩ := hgC'
    refine ⟨fun j ↦ v j.1, ?_⟩
    change blockShiftHom p k (fun j ↦ if hj : j ∈ blockConjSet p k σ then v j else 1) =
      blockShiftHom p k v
    refine congrArg (blockShiftHom p k) (funext fun j ↦ ?_)
    split_ifs with hj
    · rfl
    · by_contra hv1
      exact hj (blockCycle_mem_of_conj_blockShiftHom p k hw.symm (Ne.symm hv1))
  · rintro _ ⟨v, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [sylowBlockSubgroup_eq_range]
      exact ⟨_, rfl⟩
    · change blockShiftHomOn p k (blockConjSet p k σ) v ∈ MulAut.conj σ⁻¹ • sylowBlockSubgroup p k
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
        MulAut.conj_apply]
      have hv : (fun j ↦ if hj : j ∈ blockConjSet p k σ then v ⟨j, hj⟩ else 1) =
          (fun j ↦ if hj : j ∈ blockConjSet p k σ then
            (if hj' : j ∈ blockConjSet p k σ then v ⟨j, hj'⟩ else 1) else 1) := by
        ext j; by_cases hj : j ∈ blockConjSet p k σ <;> simp [hj]
      change σ * blockShiftHom p k (fun j ↦ if hj : j ∈ blockConjSet p k σ then v ⟨j, hj⟩ else 1) *
        σ⁻¹ ∈ sylowBlockSubgroup p k
      rw [hv]
      exact conj_blockShiftHom_subset_mem p k σ (blockConjSet p k σ) Finset.Subset.rfl _

/-- `|H ∩ σ⁻¹ H σ| = p ^ |A(σ)|`. -/
theorem card_inter_conj_sylowBlockSubgroup [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    Nat.card ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) =
      p ^ (blockConjSet p k σ).card := by
  rw [inter_conj_eq_range_blockShiftHomOn,
    ← Nat.card_congr
      (MonoidHom.ofInjective (blockShiftHomOn_injective p k (blockConjSet p k σ))).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Algorithm 1 permutation generator: given exponents
`c : ↥(blockConjSet p k σ) → Fin p`, form `g = ∏ j ∈ [0, k), (if j ∈ A(σ) then η_j ^ (c j) else 1)`.
-/
noncomputable def stabilizerSamplePerm (σ : Equiv.Perm (Fin (p * k)))
    (c : ↥(blockConjSet p k σ) → Fin p) : Equiv.Perm (Fin (p * k)) :=
  ((List.finRange k).map fun j ↦
    if hj : j ∈ blockConjSet p k σ then blockCycle p k j ^ (c ⟨j, hj⟩).val else 1).prod

theorem stabilizerSamplePerm_def (σ : Equiv.Perm (Fin (p * k)))
    (c : ↥(blockConjSet p k σ) → Fin p) :
    stabilizerSamplePerm p k σ c =
      ((List.finRange k).map fun j ↦
        if hj : j ∈ blockConjSet p k σ then blockCycle p k j ^ (c ⟨j, hj⟩).val else 1).prod :=
  rfl

private lemma stabilizerSamplePerm_eq_blockShiftHomOn [NeZero p] (σ : Equiv.Perm (Fin (p * k)))
    (c : ↥(blockConjSet p k σ) → Fin p) :
    stabilizerSamplePerm p k σ c =
      blockShiftHomOn p k (blockConjSet p k σ)
        (fun j ↦ Multiplicative.ofAdd (finZModEquiv p (c j))) := by
  classical
  let g : Fin k → Fin k → Multiplicative (ZMod p) := fun j ↦
    if hj : j ∈ blockConjSet p k σ then
      Pi.mulSingle j (Multiplicative.ofAdd (finZModEquiv p (c ⟨j, hj⟩)))
    else 1
  have hterm (j : Fin k) :
      (if hj : j ∈ blockConjSet p k σ then blockCycle p k j ^ (c ⟨j, hj⟩).val else 1) =
        blockShiftHom p k (g j) := by
    by_cases hj : j ∈ blockConjSet p k σ
    · dsimp only [g]
      rw [dite_eq_left hj, dite_eq_left hj, ← blockShiftHom_mulSingle_one p k j, ← map_pow]
      refine congrArg (blockShiftHom p k) ?_
      ext b
      by_cases hbj : b = j
      · subst hbj
        simp only [Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        rfl
      · simp [hbj]
    · dsimp only [g]
      rw [dite_eq_right hj, dite_eq_right hj, map_one]
  rw [stabilizerSamplePerm_def]
  have hmap : ((List.finRange k).map fun j ↦
      if hj : j ∈ blockConjSet p k σ then blockCycle p k j ^ (c ⟨j, hj⟩).val else 1) =
      ((List.finRange k).map g).map (blockShiftHom p k) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ ↦ hterm j
  rw [hmap, ← map_list_prod, blockShiftHomOn_def]
  refine congrArg (blockShiftHom p k) ?_
  have hlist_prod : ((List.finRange k).map g).prod = ∏ j : Fin k, g j := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe]
    rfl
  rw [hlist_prod]
  ext b
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Finset.prod_apply]
  rw [Finset.prod_eq_single b]
  · by_cases hb : b ∈ blockConjSet p k σ
    · dsimp only [g]
      rw [dite_eq_left hb, dite_eq_left hb, Pi.mulSingle_eq_same]
    · dsimp only [g]
      rw [dite_eq_right hb, dite_eq_right hb, Pi.one_apply]
  · intro j _ hjb
    by_cases hj : j ∈ blockConjSet p k σ
    · dsimp only [g]
      rw [dite_eq_left hj]
      exact Pi.mulSingle_eq_of_ne hjb.symm _
    · dsimp only [g]
      rw [dite_eq_right hj]
      rfl
  · intro hmem
    exact absurd (Finset.mem_univ b) hmem

/-- Algorithm 1 explicit uniform bijection:
`(↥(blockConjSet p k σ) → Fin p) ≃ MulAction.stabilizer (↥H × ↥H) σ` sending `c` to
`(σ * g * σ⁻¹, g)` with `g = ∏ j ∈ [0, k), (if j ∈ A(σ) then η_j ^ (c j) else 1)`. -/
noncomputable def stabilizerEquivBlockConjFun [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    (↥(blockConjSet p k σ) → Fin p) ≃
      MulAction.stabilizer (↥(sylowBlockSubgroup p k) × ↥(sylowBlockSubgroup p k)) σ :=
  let e1 : (↥(blockConjSet p k σ) → Fin p) ≃ (↥(blockConjSet p k σ) → Multiplicative (ZMod p)) :=
    Equiv.piCongrRight fun _ ↦ (finZModEquiv p).trans Multiplicative.ofAdd
  let f : (↥(blockConjSet p k σ) → Multiplicative (ZMod p)) →
      ↥(sylowBlockSubgroup p k ⊓ (MulAut.conj σ⁻¹ • sylowBlockSubgroup p k)) :=
    fun v ↦ ⟨blockShiftHomOn p k (blockConjSet p k σ) v,
      (inter_conj_eq_range_blockShiftHomOn p k σ).symm ▸ ⟨v, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ blockShiftHomOn_injective p k _ (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
      obtain ⟨v, hv⟩ := (inter_conj_eq_range_blockShiftHomOn p k σ) ▸ hg
      exact ⟨v, Subtype.ext hv⟩⟩
  let e2 := Equiv.ofBijective f hf
  e1.trans (e2.trans (stabilizerEquivInterConj (sylowBlockSubgroup p k) σ).symm.toEquiv)

@[simp, grind =]
theorem coe_stabilizerEquivBlockConjFun_snd [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (c : ↥(blockConjSet p k σ) → Fin p) :
    ((stabilizerEquivBlockConjFun p k σ c).1.2 : Equiv.Perm (Fin (p * k))) =
      stabilizerSamplePerm p k σ c := by
  exact (stabilizerSamplePerm_eq_blockShiftHomOn p k σ c).symm

@[simp, grind =]
theorem coe_stabilizerEquivBlockConjFun_fst [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) (c : ↥(blockConjSet p k σ) → Fin p) :
    ((stabilizerEquivBlockConjFun p k σ c).1.1 : Equiv.Perm (Fin (p * k))) =
      σ * stabilizerSamplePerm p k σ c * σ⁻¹ := by
  rw [← coe_stabilizerEquivBlockConjFun_snd]
  exact (stabilizer_doubleCosetAction_iff (sylowBlockSubgroup p k) σ _).mp
    (stabilizerEquivBlockConjFun p k σ c).2

/-- Stabilizer cardinality formula `|(H × H)_σ| = p ^ |A(σ)| = p ^ (2k - T(σ))`. -/
theorem card_stabilizer_sylowBlockSubgroup [Fact p.Prime]
    (σ : Equiv.Perm (Fin (p * k))) :
    Nat.card (MulAction.stabilizer (↥(sylowBlockSubgroup p k) × ↥(sylowBlockSubgroup p k)) σ) =
      p ^ (2 * k - doubleCosetSizeLog p k σ) := by
  have hle : (blockConjSet p k σ).card ≤ k :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  rw [← Nat.card_congr (stabilizerEquivBlockConjFun p k σ), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, doubleCosetSizeLog_def]
  congr 1; omega

/-- Exact double-coset cardinality formula: `|H σ H| = p ^ doubleCosetSizeLog p k σ`. -/
theorem card_doubleCoset_sylowBlockSubgroup [hp : Fact p.Prime] (σ : Equiv.Perm (Fin (p * k))) :
    Nat.card (DoubleCoset.doubleCoset σ (sylowBlockSubgroup p k : Set _) (sylowBlockSubgroup p k)) =
      p ^ doubleCosetSizeLog p k σ := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have hmul := card_doubleCoset_mul_card_inter_conj (sylowBlockSubgroup p k) σ
  rw [card_inter_conj_sylowBlockSubgroup, card_sylowBlockSubgroup, ← pow_mul,
    mul_comm k 2] at hmul
  have hpow : p ^ doubleCosetSizeLog p k σ * p ^ (blockConjSet p k σ).card = p ^ (2 * k) := by
    rw [← pow_add, doubleCosetSizeLog_def, Nat.sub_add_cancel
      (((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)).trans (by omega))]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) (hmul.trans hpow.symm)

/-- Invariance of `doubleCosetSizeLog` on double cosets. -/
theorem doubleCosetSizeLog_eq_of_mem_doubleCoset [hp : Fact p.Prime]
    {σ τ : Equiv.Perm (Fin (p * k))}
    (h : τ ∈ DoubleCoset.doubleCoset σ (sylowBlockSubgroup p k : Set _) (sylowBlockSubgroup p k)) :
    doubleCosetSizeLog p k τ = doubleCosetSizeLog p k σ := by
  have heq : DoubleCoset.doubleCoset τ (sylowBlockSubgroup p k : Set _) (sylowBlockSubgroup p k) =
      DoubleCoset.doubleCoset σ (sylowBlockSubgroup p k : Set _) (sylowBlockSubgroup p k) :=
    DoubleCoset.doubleCoset_eq_of_mem h
  have hpow : p ^ doubleCosetSizeLog p k τ = p ^ doubleCosetSizeLog p k σ := by
    rw [← card_doubleCoset_sylowBlockSubgroup, ← card_doubleCoset_sylowBlockSubgroup, heq]
  exact Nat.pow_right_injective hp.out.two_le hpow

/-- Double-coset log-size `T(σ) = log_p |H σ H|` for an arbitrary subgroup `H ≤ S_{pk}`. -/
noncomputable def sylowCosetLog (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (σ : Equiv.Perm (Fin (p * k))) : ℕ :=
  Nat.log p (Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H))

theorem sylowCosetLog_def (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLog p k H σ = Nat.log p (Nat.card (DoubleCoset.doubleCoset σ (H : Set _) H)) := rfl

/-- On `sylowBlockSubgroup p k` with `p` prime, `sylowCosetLog` agrees with `doubleCosetSizeLog`. -/
@[simp, grind =]
theorem sylowCosetLog_sylowBlockSubgroup [hp : Fact p.Prime] (σ : Equiv.Perm (Fin (p * k))) :
    sylowCosetLog p k (sylowBlockSubgroup p k) σ = doubleCosetSizeLog p k σ := by
  rw [sylowCosetLog_def, card_doubleCoset_sylowBlockSubgroup, Nat.log_pow hp.out.one_lt]

/-- Any Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * k))` (`p` prime, `k < p`) is conjugate to
`sylowBlock p k hk`, so every double coset `P σ P` has cardinality `p ^ sylowCosetLog p k P σ`
with `sylowCosetLog p k P σ ∈ [k, 2 * k]`. -/
theorem card_doubleCoset_sylow_eq_pow [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) :
    Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ sylowCosetLog p k P σ ∧
      k ≤ sylowCosetLog p k P σ ∧ sylowCosetLog p k P σ ≤ 2 * k := by
  obtain ⟨g, rfl⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq (sylowBlock p k hk) P
  let P' : Subgroup (Equiv.Perm (Fin (p * k))) := ↑(g • sylowBlock p k hk)
  have hset : (P' : Set (Equiv.Perm (Fin (p * k)))) = ↑(MulAut.conj g • sylowBlockSubgroup p k) :=
    rfl
  let σ₀ := g⁻¹ * σ * g
  have hcard : Nat.card (DoubleCoset.doubleCoset σ (P' : Set _) P') =
      p ^ doubleCosetSizeLog p k σ₀ := by
    have hσ : σ = g * σ₀ * g⁻¹ := by simp [σ₀, mul_assoc]
    rw [hset, hσ, card_doubleCoset_conj (sylowBlockSubgroup p k) g σ₀,
      card_doubleCoset_sylowBlockSubgroup]
  have hlog : sylowCosetLog p k P' σ = doubleCosetSizeLog p k σ₀ := by
    rw [sylowCosetLog_def, hcard, Nat.log_pow hp.out.one_lt]
  change Nat.card (DoubleCoset.doubleCoset σ (P' : Set _) P') = p ^ sylowCosetLog p k P' σ ∧
    k ≤ sylowCosetLog p k P' σ ∧ sylowCosetLog p k P' σ ≤ 2 * k
  rw [hlog, hcard]
  exact ⟨rfl, doubleCosetSizeLog_mem_Icc p k σ₀⟩

/-- For prime `p ≥ 5` and any `a ∈ [k, 2 * k]`, there exists a permutation `σ` with
`doubleCosetSizeLog p k σ = a`. -/
theorem exists_doubleCosetSizeLog_eq [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℕ} (ha1 : k ≤ a) (ha2 : a ≤ 2 * k) :
    ∃ σ : Equiv.Perm (Fin (p * k)), doubleCosetSizeLog p k σ = a := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  set m := a - k
  have hm_le : m ≤ k := by omega
  let i0 : Fin p := ⟨0, by omega⟩
  let i1 : Fin p := ⟨1, by omega⟩
  let i2 : Fin p := ⟨2, by omega⟩
  let τ0 : Equiv.Perm (Fin p) := Equiv.swap i0 i1
  let σ := blockPermHom p k (fun j ↦ if j.val < m then τ0 else 1)
  have hmem (j : Fin k) : j ∈ blockConjSet p k σ ↔ m ≤ j.val := by
    rw [blockCycle_conj_iff]
    constructor
    · rintro ⟨j', c, s, _, hmap⟩
      by_contra hlt
      have hjm : j.val < m := by omega
      have hmap' (i : Fin p) :
          τ0 i = (finZModEquiv p).symm (s + c * finZModEquiv p i) := by
        have hi := hmap i
        simp only [σ, blockPermHom_apply_blockEquiv, hjm, ↓reduceIte] at hi
        exact congrArg Prod.snd ((blockEquiv p k).injective hi)
      have h0 : s + c * finZModEquiv p i0 = finZModEquiv p (τ0 i0) :=
        ((finZModEquiv p).eq_symm_apply.mp (hmap' i0)).symm
      have h1 : s + c * finZModEquiv p i1 = finZModEquiv p (τ0 i1) :=
        ((finZModEquiv p).eq_symm_apply.mp (hmap' i1)).symm
      have h2 : s + c * finZModEquiv p i2 = finZModEquiv p (τ0 i2) :=
        ((finZModEquiv p).eq_symm_apply.mp (hmap' i2)).symm
      have hτ0 : τ0 i0 = i1 := Equiv.swap_apply_left i0 i1
      have hτ1 : τ0 i1 = i0 := Equiv.swap_apply_right i0 i1
      have hτ2 : τ0 i2 = i2 := Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp [i2, i0] at this)
        (by intro h; have := congrArg Fin.val h; simp [i2, i1] at this)
      rw [hτ0] at h0
      rw [hτ1] at h1
      rw [hτ2] at h2
      have h0' : s = (1 : ZMod p) := by
        simpa [i0, i1, finZModEquiv_apply] using h0
      have h1' : s + c = (0 : ZMod p) := by
        simpa [i0, i1, finZModEquiv_apply] using h1
      have h2' : s + c * 2 = (2 : ZMod p) := by
        simpa [i2, finZModEquiv_apply] using h2
      have hc' : c = -1 := by
        rw [h0'] at h1'
        exact eq_neg_of_add_eq_zero_right h1'
      have h3 : (3 : ZMod p) = 0 := by
        have h2'' : (1 : ZMod p) + (-1) * 2 = 2 := by
          calc (1 : ZMod p) + (-1) * 2 = s + c * 2 := by rw [h0', hc']
            _ = 2 := h2'
        calc (3 : ZMod p) = (2 - ((1 : ZMod p) + (-1) * 2)) := by ring
          _ = 2 - 2 := by rw [h2'']
          _ = 0 := sub_self 2
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    · intro hmj
      have hnot : ¬ j.val < m := by omega
      refine ⟨j, 1, 0, one_ne_zero, fun i ↦ ?_⟩
      simp [σ, hnot]
  have hcard : (blockConjSet p k σ).card = k - m := by
    classical
    have hbij : ↥(blockConjSet p k σ) ≃ Fin (k - m) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val - m, by have := (hmem j).mp hj; omega⟩
        invFun := fun r ↦ ⟨⟨m + r.val, by omega⟩, (hmem _).mpr (by simp)⟩
        left_inv := fun ⟨j, hj⟩ ↦ by ext; have := (hmem j).mp hj; simp; omega
        right_inv := fun r ↦ by ext; simp }
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_fin]
  refine ⟨σ, ?_⟩
  rw [doubleCosetSizeLog_def, hcard]
  omega

end BlockConj

end Papers.arxiv_2511_01058
