module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.CycleCounting
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Single-Orbit Cycle Enumeration and Formal EGF Differential Equation

This module computes the single-orbit cycle generating weight `cycleWeight y r` by bijecting
single-orbit permutations on `Fin (k + 1)` with `Equiv.Perm (Fin k)` (`permEquivSingleOrbit`)
and counting permutations with `m ≤ ilisPerm ρ` (`card_filter_le_ilisPerm`), proving:

- `cycleWeight_succ`:
  `cycleWeight y (k + 1) / (k ! : ℂ) = 1 + (y - 1) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)`
- `one_sub_X_mul_derivative_egf_cycleWeight`:
  `(1 - X) * d⁄dX (egf (cycleWeight y)) = 1 - C (1 - y) * (exp ℂ).subst (C y * X)`
- `onOpenDisc_egf_cycleWeight`: `(PowerSeries.egf (cycleWeight y)).OnOpenDisc 1`.

## Main declarations

- `Papers.arxiv_2509_26129.permEquivSingleOrbit`
- `Papers.arxiv_2509_26129.card_filter_le_ilisPerm`
- `Papers.arxiv_2509_26129.cycleWeight_succ_div_factorial`
- `Papers.arxiv_2509_26129.one_sub_X_mul_derivative_egf_cycleWeight`
- `Papers.arxiv_2509_26129.onOpenDisc_egf_cycleWeight`

## Source correspondence

Section 2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Combinatorial cycle-ILIS count leading to Mansour's identity `\label{id}` in Lemma 1.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2509_26129

section SingleOrbitBijection

private def cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) : List (Fin (k + 1)) :=
  0 :: List.ofFn fun i : Fin k ↦ (ρ i).succ

private theorem length_cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    (cycleListOfPerm ρ).length = k + 1 := by
  simp [cycleListOfPerm]

private theorem nodup_cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    (cycleListOfPerm ρ).Nodup := by
  rw [cycleListOfPerm, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_ofFn, not_exists]
    intro i hi
    exact Fin.succ_ne_zero (ρ i) hi
  · rw [List.nodup_ofFn]
    intro i j hij
    exact ρ.injective (Fin.succ_inj.mp hij)

private theorem formPerm_cycleListOfPerm_pow_zero {k : ℕ} (ρ : Equiv.Perm (Fin k))
    {i : ℕ} (hi : i < k + 1) :
    ((cycleListOfPerm ρ).formPerm ^ i) 0 = (cycleListOfPerm ρ)[i]'(by
      rw [length_cycleListOfPerm]; exact hi) := by
  have hhead := List.formPerm_pow_apply_head (0 : Fin (k + 1))
    (List.ofFn fun j : Fin k ↦ (ρ j).succ) (nodup_cycleListOfPerm ρ) i
  have hlen : ((0 : Fin (k + 1)) :: List.ofFn fun j : Fin k ↦ (ρ j).succ).length = k + 1 := by
    simp
  have hmod : i % ((0 : Fin (k + 1)) :: List.ofFn fun j : Fin k ↦ (ρ j).succ).length = i := by
    rw [hlen]; exact Nat.mod_eq_of_lt hi
  refine hhead.trans ?_
  change ((0 : Fin (k + 1)) :: List.ofFn fun j : Fin k ↦ (ρ j).succ)[i % _]'_ =
    ((0 : Fin (k + 1)) :: List.ofFn fun j : Fin k ↦ (ρ j).succ)[i]'_
  simp only [hmod]
  rfl

private theorem isSingleOrbit_formPerm_cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    IsSingleOrbit (cycleListOfPerm ρ).formPerm := by
  rw [isSingleOrbit_iff]
  refine ⟨Nat.succ_pos k, fun x y ↦ ?_⟩
  have h0 : ∀ z : Fin (k + 1), (cycleListOfPerm ρ).formPerm.SameCycle 0 z := fun z ↦ by
    refine Fin.cases ⟨0, by simp⟩ (fun j ↦ ?_) z
    let i : Fin k := ρ⁻¹ j
    refine ⟨((i.1 + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, formPerm_cycleListOfPerm_pow_zero ρ (Nat.succ_lt_succ i.2)]
    simp [cycleListOfPerm, i]
  exact (h0 x).symm.trans (h0 y)

private theorem cycleWord_formPerm_cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    cycleWord (cycleListOfPerm ρ).formPerm Finset.univ = cycleListOfPerm ρ := by
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hmin : cycleMin (Finset.univ : Finset (Fin (k + 1))) hne = 0 := by
    apply le_antisymm
    · exact cycleMin_le_of_mem hne (Finset.mem_univ 0)
    · rw [le_cycleMin_iff]
      intro x _
      exact Fin.zero_le x
  rw [cycleWord_of_nonempty _ hne, hmin, Finset.card_univ, Fintype.card_fin]
  refine List.ext_getElem (by simp [length_cycleListOfPerm]) fun i hi1 hi2 ↦ ?_
  have hik : i < k + 1 := by simpa using hi1
  simp only [List.getElem_ofFn]
  exact formPerm_cycleListOfPerm_pow_zero ρ hik

private theorem cycleIlis_formPerm_cycleListOfPerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    cycleIlis (cycleListOfPerm ρ).formPerm Finset.univ = 1 + ilisPerm ρ := by
  rw [cycleIlis_def, cycleWord_formPerm_cycleListOfPerm]
  cases k with
  | zero =>
    simp [cycleListOfPerm]
  | succ m =>
    have hcons : cycleListOfPerm ρ =
        0 :: (ρ ⟨0, Nat.succ_pos m⟩).succ ::
          List.ofFn (fun i : Fin m ↦ (ρ i.succ).succ) := by
      simp [cycleListOfPerm, List.ofFn_succ]
    have htail : (ρ ⟨0, Nat.succ_pos m⟩).succ ::
        List.ofFn (fun i : Fin m ↦ (ρ i.succ).succ) =
        (List.ofFn ρ).map Fin.succ := by
      rw [List.ofFn_succ, List.map_cons, List.map_ofFn]
      rfl
    rw [hcons, ilisList_cons_cons, ite_eq_left (Fin.succ_pos _), htail,
      ilisList_map_strictMono Fin.strictMono_succ, ilisPerm_def]

private theorem perm_singleOrbit_minimalPeriod {k : ℕ}
    {τ : Equiv.Perm (Fin (k + 1))} (hτ : IsSingleOrbit τ) :
    Function.minimalPeriod τ 0 = k + 1 := by
  have huniv : Finset.univ ∈ cycleFinsets τ := by
    rw [cycleFinsets_eq_singleton_of_isSingleOrbit hτ, Finset.mem_singleton]
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hmin : cycleMin (Finset.univ : Finset (Fin (k + 1))) hne = 0 := by
    apply le_antisymm
    · exact cycleMin_le_of_mem hne (Finset.mem_univ 0)
    · rw [le_cycleMin_iff]; intro x _; exact Fin.zero_le x
  have hper := card_cycleFinset_eq_minimalPeriod τ huniv
  simpa [hmin] using hper.symm

private theorem singleOrbit_pow_injective {k : ℕ}
    (τ : {τ : Equiv.Perm (Fin (k + 1)) // IsSingleOrbit τ}) :
    Function.Injective fun i : Fin (k + 1) ↦ (τ.1 ^ i.1) 0 := by
  have huniv : Finset.univ ∈ cycleFinsets τ.1 := by
    rw [cycleFinsets_eq_singleton_of_isSingleOrbit τ.2, Finset.mem_singleton]
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hmin : cycleMin (Finset.univ : Finset (Fin (k + 1))) hne = 0 := by
    apply le_antisymm
    · exact cycleMin_le_of_mem hne (Finset.mem_univ 0)
    · rw [le_cycleMin_iff]; intro x _; exact Fin.zero_le x
  have hnodup := nodup_cycleWord τ.1 huniv
  have hlist : cycleWord τ.1 Finset.univ = List.ofFn fun i : Fin (k + 1) ↦ (τ.1 ^ i.1) 0 := by
    rw [cycleWord_of_nonempty _ hne, hmin]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]
  rw [hlist, List.nodup_ofFn] at hnodup
  exact hnodup

private theorem singleOrbit_pow_succ_ne_zero {k : ℕ}
    (τ : {τ : Equiv.Perm (Fin (k + 1)) // IsSingleOrbit τ}) (i : Fin k) :
    (τ.1 ^ (i.1 + 1)) 0 ≠ 0 := by
  intro heq
  have h0 : (τ.1 ^ (0 : Fin (k + 1)).1) 0 = 0 := by simp
  have hinj := singleOrbit_pow_injective τ (a₁ := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (a₂ := 0)
    (heq.trans h0.symm)
  simp only [Fin.ext_iff, Fin.val_zero] at hinj
  omega

private noncomputable def permOfSingleOrbit {k : ℕ}
    (τ : {τ : Equiv.Perm (Fin (k + 1)) // IsSingleOrbit τ}) : Equiv.Perm (Fin k) :=
  let f : Fin k → Fin k := fun i ↦ ((τ.1 ^ (i.1 + 1)) 0).pred (singleOrbit_pow_succ_ne_zero τ i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval : (τ.1 ^ (i.1 + 1)) 0 = (τ.1 ^ (j.1 + 1)) 0 := by
      have hsucc := congrArg Fin.succ hij
      simpa [f] using hsucc
    have hij' := singleOrbit_pow_injective τ (a₁ := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (a₂ := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) hval
    exact Fin.ext (by simpa [Fin.ext_iff] using hij')
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private theorem permOfSingleOrbit_succ {k : ℕ}
    (τ : {τ : Equiv.Perm (Fin (k + 1)) // IsSingleOrbit τ}) (i : Fin k) :
    (permOfSingleOrbit τ i).succ = (τ.1 ^ (i.1 + 1)) 0 := by
  simp [permOfSingleOrbit]

/-- Canonical bijection between permutations on `Fin k` and single-orbit permutations on
`Fin (k + 1)`, sending $\rho \in S_k$ to the $(k+1)$-cycle $(0, \rho(0)+1, \dots, \rho(k-1)+1)$. -/
noncomputable def permEquivSingleOrbit (k : ℕ) :
    Equiv.Perm (Fin k) ≃ {τ : Equiv.Perm (Fin (k + 1)) // IsSingleOrbit τ} where
  toFun ρ := ⟨(cycleListOfPerm ρ).formPerm, isSingleOrbit_formPerm_cycleListOfPerm ρ⟩
  invFun τ := permOfSingleOrbit τ
  left_inv ρ := by
    refine Equiv.Perm.ext fun i ↦ Fin.succ_inj.mp ?_
    dsimp only
    rw [permOfSingleOrbit_succ]
    simpa [cycleListOfPerm] using formPerm_cycleListOfPerm_pow_zero ρ (Nat.succ_lt_succ i.2)
  right_inv τ := by
    apply Subtype.ext
    have huniv : Finset.univ ∈ cycleFinsets τ.1 := by
      rw [cycleFinsets_eq_singleton_of_isSingleOrbit τ.2, Finset.mem_singleton]
    have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hmin : cycleMin (Finset.univ : Finset (Fin (k + 1))) hne = 0 := by
      apply le_antisymm
      · exact cycleMin_le_of_mem hne (Finset.mem_univ 0)
      · rw [le_cycleMin_iff]; intro x _; exact Fin.zero_le x
    have hlist : cycleListOfPerm (permOfSingleOrbit τ) = cycleWord τ.1 Finset.univ := by
      rw [cycleWord_of_nonempty _ hne, hmin, Finset.card_univ, Fintype.card_fin]
      refine List.ext_getElem (by simp [length_cycleListOfPerm]) fun i hi1 hi2 ↦ ?_
      have hik : i < k + 1 := by simpa [length_cycleListOfPerm] using hi1
      cases i with
      | zero => simp [cycleListOfPerm]
      | succ j =>
        simp only [cycleListOfPerm, List.getElem_cons_succ, List.getElem_ofFn]
        exact permOfSingleOrbit_succ τ ⟨j, Nat.lt_of_succ_lt_succ hik⟩
    dsimp only
    rw [hlist]
    ext x
    have hx_mem : x ∈ cycleWord τ.1 Finset.univ := (mem_cycleWord_iff τ.1 huniv x).mpr
      (Finset.mem_univ x)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem
    have hnodup := nodup_cycleWord τ.1 huniv
    rw [List.formPerm_apply_getElem _ hnodup j hj]
    have hlen : (cycleWord τ.1 Finset.univ).length = k + 1 := by simp
    have hmod_lt : (j + 1) % (cycleWord τ.1 Finset.univ).length < k + 1 := by
      rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos k)
    have hjk : j < k + 1 := by simpa [hlen] using hj
    have hget : ∀ m (hm : m < k + 1),
        (cycleWord τ.1 Finset.univ)[m]'(by rw [hlen]; exact hm) = (τ.1 ^ m) 0 := by
      intro m hm
      simp only [cycleWord_of_nonempty _ hne, hmin]
      cases m with
      | zero => simp
      | succ r => simp
    rw [hget _ hmod_lt, hget j hjk]
    by_cases hlast : j + 1 = k + 1
    · have hmod0 : (j + 1) % (cycleWord τ.1 Finset.univ).length = 0 := by
        rw [hlen, hlast, Nat.mod_self]
      rw [hmod0, pow_zero, Equiv.Perm.one_apply]
      have hper_eq : Function.minimalPeriod τ.1 0 = k + 1 := perm_singleOrbit_minimalPeriod τ.2
      have hper' : (τ.1 ^ Function.minimalPeriod τ.1 0) 0 = 0 := by
        rw [Equiv.Perm.coe_pow]
        exact Function.iterate_minimalPeriod
      have hper : (τ.1 ^ (k + 1)) 0 = 0 :=
        (congrArg (fun m : ℕ ↦ (τ.1 ^ m) 0) hper_eq).symm.trans hper'
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hlast, hper]
    · have hj1 : j + 1 < k + 1 := by omega
      have hmod1 : (j + 1) % (cycleWord τ.1 Finset.univ).length = j + 1 := by
        rw [hlen]; exact Nat.mod_eq_of_lt hj1
      rw [hmod1, pow_succ', Equiv.Perm.mul_apply]

/-- Expresses `cycleWeight y (k + 1)` as the sum of `y ^ (1 + ilisPerm ρ)` over `ρ ∈ S_k`. -/
theorem cycleWeight_succ (y : ℂ) (k : ℕ) :
    cycleWeight y (k + 1) = ∑ ρ : Equiv.Perm (Fin k), y ^ (1 + ilisPerm ρ) := by
  classical
  rw [cycleWeight_def, ← Finset.sum_coe_sort (singleOrbitFinset (k + 1))]
  let e : Equiv.Perm (Fin k) ≃ singleOrbitFinset (k + 1) :=
    (permEquivSingleOrbit k).trans
      (Equiv.subtypeEquivRight fun τ ↦ (mem_singleOrbitFinset_iff τ).symm)
  refine (Fintype.sum_equiv e _ _ fun ρ ↦ ?_).symm
  dsimp only [e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, permEquivSingleOrbit,
    Equiv.coe_fn_mk]
  rw [cycleIlis_formPerm_cycleListOfPerm]

end SingleOrbitBijection

section IlisCounting

private def restrictExtend {m k : ℕ} (hmk : m ≤ k) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin k) :=
  Equiv.Perm.extendDomainHom (Fin.castLEEmb hmk).toEquivRange π

private theorem restrictExtend_castLE {m k : ℕ} (hmk : m ≤ k) (π : Equiv.Perm (Fin m))
    (i : Fin m) :
    restrictExtend hmk π (Fin.castLE hmk i) = Fin.castLE hmk (π i) := by
  rw [restrictExtend, Equiv.Perm.extendDomainHom_apply]
  exact Equiv.Perm.extendDomain_apply_image π (Fin.castLEEmb hmk).toEquivRange i

private theorem restrictExtend_of_ge {m k : ℕ} (hmk : m ≤ k) (π : Equiv.Perm (Fin m))
    {j : Fin k} (hj : m ≤ j.1) :
    restrictExtend hmk π j = j := by
  rw [restrictExtend, Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
  rintro ⟨i, hi⟩
  have hij : i.1 = j.1 := by simpa using congrArg Fin.val hi
  omega

private noncomputable def prefixOrderIso {m k : ℕ} (hmk : m ≤ k) (σ : Equiv.Perm (Fin k)) :
    Fin m ≃o Finset.univ.image (fun i : Fin m ↦ σ (Fin.castLE hmk i)) := by
  classical
  refine Finset.orderIsoOfFin _ ?_
  rw [Finset.card_image_of_injective _ fun a b h ↦
    Fin.castLE_injective hmk (σ.injective h), Finset.card_univ, Fintype.card_fin]

private noncomputable def prefixRelOrderPerm {m k : ℕ} (hmk : m ≤ k) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin m) :=
  let oA := prefixOrderIso hmk σ
  let g : Fin m → Fin m := fun i ↦
    oA.symm ⟨σ (Fin.castLE hmk i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hsub := congrArg (fun t ↦ (oA t).1) hab
    simp only [g, OrderIso.apply_symm_apply] at hsub
    exact Fin.castLE_injective hmk (σ.injective hsub)
  Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)

private theorem prefixRelOrderPerm_spec {m k : ℕ} (hmk : m ≤ k) (σ : Equiv.Perm (Fin k))
    (i : Fin m) :
    (prefixOrderIso hmk σ (prefixRelOrderPerm hmk σ i)).1 = σ (Fin.castLE hmk i) := by
  simp [prefixRelOrderPerm]

/-- Exact count of permutations in $S_k$ whose ILIS is at least $m$ ($1 \le m \le k$):
$|\{\rho \in S_k \mid m \le l(\rho)\}| \cdot m! = k!$. -/
theorem card_filter_le_ilisPerm {m k : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (Finset.univ.filter (fun ρ : Equiv.Perm (Fin k) ↦ m ≤ ilisPerm ρ)).card * m ! = k ! := by
  classical
  let S := Finset.univ.filter (fun ρ : Equiv.Perm (Fin k) ↦ m ≤ ilisPerm ρ)
  have hcard_mul : S.card * m ! = Fintype.card (S × Equiv.Perm (Fin m)) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin]
  have hcard_rhs : Fintype.card (Equiv.Perm (Fin k)) = k ! := by
    rw [Fintype.card_perm, Fintype.card_fin]
  suffices hcard_eq : Fintype.card (S × Equiv.Perm (Fin m)) = Fintype.card (Equiv.Perm (Fin k)) by
    exact hcard_mul.trans (hcard_eq.trans hcard_rhs)
  refine Fintype.card_congr ?_
  let toFun : S × Equiv.Perm (Fin m) → Equiv.Perm (Fin k) :=
    fun p ↦ p.1.1 * restrictExtend hmk p.2
  let invFun (σ : Equiv.Perm (Fin k)) : S × Equiv.Perm (Fin m) := by
    let π := prefixRelOrderPerm hmk σ
    let ρ := σ * (restrictExtend hmk π)⁻¹
    have hρ : ρ ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ ρ, (le_ilisPerm_iff hm1 hmk ρ).mpr ?_⟩
      let oA := prefixOrderIso hmk σ
      have hρ_eq : ∀ i : Fin m, ρ ⟨i.1, lt_of_lt_of_le i.2 hmk⟩ = (oA i).1 := fun i ↦ by
        have h1 : (⟨i.1, lt_of_lt_of_le i.2 hmk⟩ : Fin k) = Fin.castLE hmk i := rfl
        rw [h1]
        have h2 : (restrictExtend hmk π)⁻¹ (Fin.castLE hmk i) =
            Fin.castLE hmk (π⁻¹ i) := by
          apply (restrictExtend hmk π).injective
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
            restrictExtend_castLE, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        dsimp only [ρ]
        rw [Equiv.Perm.mul_apply, h2, ← prefixRelOrderPerm_spec hmk σ (π⁻¹ i)]
        change (oA (π (π⁻¹ i))).1 = (oA i).1
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      intro a b hab
      dsimp only
      rw [hρ_eq a, hρ_eq b]
      exact oA.strictMono hab
    exact ⟨⟨ρ, hρ⟩, π⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨⟨ρ, hρ⟩, π⟩
    let σ := ρ * restrictExtend hmk π
    let oA := prefixOrderIso hmk σ
    have hρ_mono : StrictMono (fun i : Fin m ↦ ρ (Fin.castLE hmk i)) :=
      (le_ilisPerm_iff hm1 hmk ρ).mp (Finset.mem_filter.mp hρ).2
    have hA_eq :
        Finset.univ.image (fun j : Fin m ↦ σ (Fin.castLE hmk j)) =
          Finset.univ.image (fun i : Fin m ↦ ρ (Fin.castLE hmk i)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, σ, Equiv.Perm.mul_apply,
        restrictExtend_castLE]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨π j, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨π⁻¹ i, by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl⟩
    let f₁ : Fin m ↪o Fin k :=
      ⟨⟨fun i ↦ (oA i).1, fun a b h ↦ oA.injective (Subtype.ext h)⟩,
        fun {a b} ↦ oA.strictMono.le_iff_le⟩
    let f₂ : Fin m ↪o Fin k := OrderEmbedding.ofStrictMono (fun i ↦ ρ (Fin.castLE hmk i)) hρ_mono
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext y
      simp only [Set.mem_range, f₁, f₂, OrderEmbedding.coe_ofStrictMono]
      constructor
      · rintro ⟨i, rfl⟩
        have hy : (oA i).1 ∈ Finset.univ.image (fun i : Fin m ↦ ρ (Fin.castLE hmk i)) :=
          hA_eq ▸ (oA i).2
        rw [Finset.mem_image] at hy
        obtain ⟨j, _, hj⟩ := hy
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        have hy : ρ (Fin.castLE hmk j) ∈
            Finset.univ.image (fun j : Fin m ↦ σ (Fin.castLE hmk j)) := by
          rw [hA_eq, Finset.mem_image]
          exact ⟨j, Finset.mem_univ j, rfl⟩
        obtain ⟨i, hi⟩ := oA.surjective ⟨_, hy⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have hf12 : ∀ i : Fin m, (oA i).1 = ρ (Fin.castLE hmk i) := fun i ↦ by
      have horder : f₁ = f₂ := OrderEmbedding.eq_of_range_eq hrange
      exact congrArg (fun e : Fin m ↪o Fin k ↦ e i) horder
    have hπ : prefixRelOrderPerm hmk σ = π := by
      refine Equiv.Perm.ext fun i ↦ ?_
      apply Fin.castLE_injective hmk
      apply ρ.injective
      rw [← hf12 (prefixRelOrderPerm hmk σ i), prefixRelOrderPerm_spec hmk σ i]
      simp [σ, Equiv.Perm.mul_apply, restrictExtend_castLE]
    refine Prod.ext (Subtype.ext (Equiv.Perm.ext fun x ↦ ?_)) (Equiv.Perm.ext fun i ↦ ?_)
    · dsimp only [toFun, invFun]
      change (σ * (restrictExtend hmk (prefixRelOrderPerm hmk σ))⁻¹) x = ρ x
      rw [hπ, mul_inv_cancel_right]
    · dsimp only [toFun, invFun]
      change prefixRelOrderPerm hmk σ i = π i
      rw [hπ]
  · intro σ
    dsimp only [toFun, invFun]
    rw [mul_assoc, inv_mul_cancel, mul_one]

end IlisCounting

section CycleWeightEGF

private theorem pow_add_one_eq_telescoping (y : ℂ) :
    ∀ l : ℕ, 1 ≤ l → y ^ (1 + l) = y + (y - 1) * ∑ m ∈ Finset.Ico 1 (l + 1), y ^ m
  | 0, hl => by omega
  | 1, _ => by simp; ring
  | k + 2, _ => by
    have ih := pow_add_one_eq_telescoping y (k + 1) (by omega)
    have hsum : ∑ m ∈ Finset.Ico 1 (k + 2 + 1), y ^ m =
        ∑ m ∈ Finset.Ico 1 (k + 1 + 1), y ^ m + y ^ (k + 2) := by
      simpa [Nat.add_assoc] using
        (Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 2) (f := fun m : ℕ ↦ y ^ m))
    calc
      y ^ (1 + (k + 2))
          = y ^ (1 + (k + 1)) * y := by
              rw [show 1 + (k + 2) = (1 + (k + 1)) + 1 by omega, pow_succ]
      _ = y ^ (1 + (k + 1)) + (y - 1) * y ^ (1 + (k + 1)) := by ring
      _ = (y + (y - 1) * ∑ m ∈ Finset.Ico 1 (k + 1 + 1), y ^ m) +
            (y - 1) * y ^ (k + 2) := by
              nth_rw 1 [ih]
              rw [show 1 + (k + 1) = k + 2 by omega]
      _ = y + (y - 1) * (∑ m ∈ Finset.Ico 1 (k + 1 + 1), y ^ m + y ^ (k + 2)) := by ring
      _ = y + (y - 1) * ∑ m ∈ Finset.Ico 1 (k + 2 + 1), y ^ m := by rw [← hsum]

/-- Closed-form sum for `cycleWeight y (k + 1) / k!` in terms of truncated exponential partial
sums. -/
theorem cycleWeight_succ_div_factorial (y : ℂ) (k : ℕ) :
    cycleWeight y (k + 1) / (k ! : ℂ) =
      1 + (y - 1) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ) := by
  rw [cycleWeight_succ]
  have htel :
      ∑ ρ : Equiv.Perm (Fin k), y ^ (1 + ilisPerm ρ) =
        ∑ ρ : Equiv.Perm (Fin k), (y + (y - 1) * ∑ m ∈ Finset.Ico 1 (k + 1),
          if m ≤ ilisPerm ρ then y ^ m else 0) := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    cases k with
    | zero =>
      simp
    | succ r =>
      have hpos : 1 ≤ ilisPerm ρ := ilisPerm_pos (Nat.succ_pos r) ρ
      have hle : ilisPerm ρ ≤ r + 1 := ilisPerm_le ρ
      rw [pow_add_one_eq_telescoping y (ilisPerm ρ) hpos]
      congr 2
      have hsub : Finset.Ico 1 (ilisPerm ρ + 1) ⊆ Finset.Ico 1 (r + 2) :=
        Finset.Ico_subset_Ico_right (Nat.succ_le_succ hle)
      rw [← Finset.sum_filter (p := fun m ↦ m ≤ ilisPerm ρ)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
  rw [htel, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
  have hswap :
      (∑ m ∈ Finset.Ico 1 (k + 1), ∑ ρ : Equiv.Perm (Fin k),
          if m ≤ ilisPerm ρ then y ^ m else 0) =
        ∑ m ∈ Finset.Ico 1 (k + 1),
          ((k ! : ℂ) / (m ! : ℂ)) * y ^ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcnt := card_filter_le_ilisPerm hm.1 (Nat.le_of_lt_succ hm.2)
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hcnt_c : ((Finset.univ.filter fun ρ : Equiv.Perm (Fin k) ↦ m ≤ ilisPerm ρ).card : ℂ) =
        (k ! : ℂ) / (m ! : ℂ) := by
      rw [eq_div_iff hm_ne, ← Nat.cast_mul, hcnt]
    rw [hcnt_c]
  rw [hswap]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [add_div, mul_div_cancel_left₀ _ hk_ne, mul_div_assoc]
  have hpull :
      (∑ m ∈ Finset.Ico 1 (k + 1), ((k ! : ℂ) / (m ! : ℂ)) * y ^ m) / (k ! : ℂ) =
        ∑ m ∈ Finset.Ico 1 (k + 1), y ^ m / (m ! : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp
  rw [hpull, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

/-- Formal differential equation satisfied by the single-orbit cycle exponential generating series:
`(1 - X) * d⁄dX (egf (cycleWeight y)) = 1 - C (1 - y) * exp(y X)`. -/
theorem one_sub_X_mul_derivative_egf_cycleWeight (y : ℂ) :
    (1 - PowerSeries.X) * d⁄dX (PowerSeries.egf (cycleWeight y)) =
      1 - PowerSeries.C (1 - y) * (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X) := by
  ext n
  have hder : PowerSeries.coeff n (d⁄dX (PowerSeries.egf (cycleWeight y))) =
      1 + (y - 1) * ∑ j ∈ Finset.range (n + 1), y ^ j / (j ! : ℂ) := by
    rw [PowerSeries.derivative_egf, PowerSeries.coeff_egf]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div_mul_eq_div]
    rw [cycleWeight_succ_div_factorial]
  have hsub_mul : (1 - PowerSeries.X) * d⁄dX (PowerSeries.egf (cycleWeight y)) =
      d⁄dX (PowerSeries.egf (cycleWeight y)) -
        PowerSeries.X * d⁄dX (PowerSeries.egf (cycleWeight y)) := by
    rw [sub_mul, one_mul]
  have hsubst : PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X)) =
      y ^ n / (n ! : ℂ) := by
    have hmap : (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.X) =
        PowerSeries.rescale y (PowerSeries.exp ℂ) := by
      ext m
      rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' (by simp))]
      rw [finsum_eq_single _ m fun d hd ↦ ?_]
      · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow,
          ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul_X_pow, ite_eq_left (rfl : m = m)]
        simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
      · rw [mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul_X_pow,
          ite_eq_right hd.symm, smul_zero]
    rw [hmap, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv, mul_comm]
  rw [hsub_mul, map_sub, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, hsubst]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, sub_zero, ↓reduceIte, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [hder]
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, ite_eq_right (Nat.succ_ne_zero m), zero_sub, hder,
      PowerSeries.derivative_egf, PowerSeries.coeff_egf]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div_mul_eq_div]
    rw [cycleWeight_succ_div_factorial, Finset.sum_range_succ]
    ring

/-- For every `y : ℂ`, the single-orbit cycle exponential generating series converges on the open
unit disc (`OnOpenDisc 1`). -/
theorem onOpenDisc_egf_cycleWeight (y : ℂ) :
    (PowerSeries.egf (cycleWeight y)).OnOpenDisc 1 := by
  refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1 + ‖y - 1‖ * Real.exp ‖y‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  cases n with
  | zero =>
    rw [PowerSeries.coeff_egf, cycleWeight_zero, mul_zero, norm_zero]
    positivity
  | succ k =>
    rw [PowerSeries.coeff_egf]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div_mul_eq_div]
    have hfac : ((k + 1)! : ℂ) = (k + 1 : ℂ) * (k ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rw [hfac, ← div_div, div_right_comm, cycleWeight_succ_div_factorial, norm_div]
    have hkn : ‖(k : ℂ) + 1‖ = ((k + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
    rw [hkn]
    have hsum_le : ‖∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)‖ ≤ Real.exp ‖y‖ := by
      calc
        ‖∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)‖
            ≤ ∑ j ∈ Finset.range (k + 1), ‖y‖ ^ j / (j ! : ℝ) := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_div, norm_pow, Complex.norm_natCast]
        _ ≤ Real.exp ‖y‖ := Real.sum_le_exp_of_nonneg (norm_nonneg y) (k + 1)
    have hnum : ‖1 + (y - 1) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)‖ ≤
        1 + ‖y - 1‖ * Real.exp ‖y‖ := by
      calc
        ‖1 + (y - 1) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖(y - 1) * ∑ j ∈ Finset.range (k + 1), y ^ j / (j ! : ℂ)‖ :=
              norm_add_le _ _
        _ ≤ 1 + ‖y - 1‖ * Real.exp ‖y‖ := by
              rw [norm_one, norm_mul]
              gcongr
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    exact (div_le_self (by positivity) hk1).trans'
      (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))

end CycleWeightEGF

end Papers.arxiv_2509_26129
