module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.Defs

/-!
# Schützenberger Lower-Cone Actions and Stabilizer Semigroup-Ring Epimorphisms

Section 3 supporting lemmas of Guoqing Wang, "Semigroup rings and algebraically independent
sequences with respect to idempotents in commutative semigroups" (`arXiv:2509.18724v1`):
subsemigroup monotonicity, quotient relative Davenport bounds, splitting-field descent to
Schützenberger groups, the action of $\Gamma(H_s)$ on the lower cone $V_s$, subset-sum inclusion
lemmas, and the stabilizer semigroup-ring epimorphism $\widetilde{\pi}_a : R[\mathrm{St}(H_a)] \to
R[\Gamma(H_a)]$.

## Main declarations

* `Papers.arxiv_2509_18724.enatAlgZeroSumConst_addSubsemigroup_le`,
  `Papers.arxiv_2509_18724.algZeroSumConst_addSubsemigroup_le`: subsemigroup monotonicity of
  $d(W, R) \le d(S, R)$.
* `Papers.arxiv_2509_18724.relDavenportConstant_greenHQuot_le_idealChainDepth_add_one`:
  quotient relative Davenport bound $D_{\bar{a}}(S/\mathcal{H}) \le \psi(a) + 1$.
* `Papers.arxiv_2509_18724.exponent_schutzenbergerGroup_dvd_exponent`,
  `Papers.arxiv_2509_18724.IsSplittingField.schutzenbergerGroup`: divisibility
  $\exp(\Gamma(H_a)) \mid \exp(S)$ and descent of splitting fields to $\Gamma(H_a)$.
* `Papers.arxiv_2509_18724.lowerCone`, `Papers.arxiv_2509_18724.lowerConeAddSubsemigroup`,
  `Papers.arxiv_2509_18724.lowerConeMulAction`,
  `Papers.arxiv_2509_18724.lowerConeMulAction_smul_of_mem_stabIn`: action of $\Gamma(H_s)$ on
  $V_s = \{x \in S \mid x \preceq_{\mathcal{H}} s\}$.
* `Papers.arxiv_2509_18724.subSum_idemp_mem_lowerCone`,
  `Papers.arxiv_2509_18724.subSum_idemp_mem_greenHClass_sum_idemp`: subset-sum inclusions into
  $V_s$ and into the subgroup $\mathcal{H}$-class $H_e$ when $\varepsilon_s = 0$.
* `Papers.arxiv_2509_18724.stabInAddMonoidAlgebraRingHom`,
  `Papers.arxiv_2509_18724.stabInAddMonoidAlgebraRingHom_surjective`,
  `Papers.arxiv_2509_18724.stabInAddMonoidAlgebraRingHom_single_sub_idemp`: ring epimorphism
  $\widetilde{\pi}_a : R[\mathrm{St}(H_a)] \to R[\Gamma(H_a)]$.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
, ,
, ,
, , , and
.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma greenJ_ofAdd_iff_greenH_local {S : Type*} [AddCommSemigroup S] {x y : S} :
    Semigroup.GreenJ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  have hJL : ∀ u v : S, Semigroup.GreenJLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenJLE_iff, Semigroup.greenLLE_iff]
    exact ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p * q, by
        rw [mul_assoc, mul_comm q ↑(Multiplicative.ofAdd v), ← mul_assoc, hpq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, 1, by rw [mul_one, hp]⟩⟩
  have hLR : ∀ u v : S, Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenRLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenLLE_iff, Semigroup.greenRLE_iff]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩⟩
  rw [Semigroup.greenJ_iff, Semigroup.greenH_iff, Semigroup.greenL_iff, Semigroup.greenR_iff,
    hJL x y, hJL y x]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨(hLR x y).mp h1, (hLR y x).mp h2⟩⟩, fun ⟨hL, _⟩ ↦ hL⟩

section SubsemigroupAndQuotient
/-- Monotonicity of `enatAlgZeroSumConst` to an additive subsemigroup. -/
theorem enatAlgZeroSumConst_addSubsemigroup_le (S : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (W : AddSubsemigroup S)
    (R : Type*) [CommRing R] :
    enatAlgZeroSumConst (↥W) R (isPeriodic_addSubsemigroup hP W) ≤ enatAlgZeroSumConst S R hP :=
  enatAlgZeroSumConst_le_of_injective R ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl })
    Subtype.val_injective

/-- Finite monotonicity of `algZeroSumConst` to an additive subsemigroup when $d(S, R) < \infty$. -/
theorem algZeroSumConst_addSubsemigroup_le {S : Type*} [AddCommSemigroup S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} (W : AddSubsemigroup S)
    {R : Type*} [CommRing R] (hfin : enatAlgZeroSumConst S R hP ≠ ⊤) :
    algZeroSumConst (↥W) R (isPeriodic_addSubsemigroup hP W) ≤ algZeroSumConst S R hP := by
  rw [algZeroSumConst_def, algZeroSumConst_def]
  exact ENat.toNat_le_of_le_natCast
    ((enatAlgZeroSumConst_addSubsemigroup_le S hP W R).trans_eq (ENat.natCast_toNat hfin).symm)

/-- Equality in the Green $\mathcal{H}$-quotient characterizes Green's $\mathcal{H}$-relation. -/
theorem greenHAddConMk_eq_iff {S : Type*} [AddCommSemigroup S] {x y : S} :
    greenHAddConMk S x = greenHAddConMk S y ↔
      Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) :=
  (AddCon.eq (greenHAddCon S)).trans greenHAddCon_rel_iff

/-- Surjectivity of the Green $\mathcal{H}$-quotient homomorphism `greenHAddConMk S`. -/
theorem greenHAddConMk_surjective (S : Type*) [AddCommSemigroup S] :
    Function.Surjective (greenHAddConMk S) :=
  Quotient.mk''_surjective

/-- Relative Davenport constant in $S / \mathcal{H}$ is bounded by `idealChainDepth S a + 1`. -/
theorem relDavenportConstant_greenHQuot_le_idealChainDepth_add_one (S : Type*)
    [AddCommSemigroup S] (a : S) :
    relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) ≤
      idealChainDepth S a + 1 := by
  classical rw [relDavenportConstant_def]; refine sSup_le ?_
  rintro n ⟨m, rfl, rfl | ⟨hm_pos, T, hT_irred, hT_sum⟩⟩
  · exact zero_le
  · by_cases hm1 : m = 1
    · subst hm1; exact le_add_self
    · have hm2 : 2 ≤ m := by omega
      choose b hb using fun i : Fin m ↦ Quotient.mk''_surjective (T i)
      have hsum_b : greenHAddConMk S (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b) =
          greenHAddConMk S a := by
        rw [AddCommSemigroup.map_finsetSum, ← hT_sum]
        exact finsetSum_congr _ _ rfl fun i _ ↦ hb i
      have hHa : Semigroup.GreenH (Multiplicative.ofAdd a)
          (Multiplicative.ofAdd (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b)) :=
        (greenHAddConMk_eq_iff.mp hsum_b).symm
      let pref : ℕ → Finset (Fin m) := fun k ↦ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k)
      have hpref_ne : ∀ k ≤ m - 1, (pref k).Nonempty := fun k hk ↦
        ⟨⟨0, hm_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < m - k; omega⟩⟩
      let g : ℕ → S := fun k ↦ if hk : k = 0 then a else
        if hkl : k ≤ m - 1 then finsetSum (pref k) (hpref_ne k hkl) b else a
      let f : Fin ((m - 1) + 1) → S := fun k ↦ g k.1
      have hg_pos : ∀ {k : ℕ}, 0 < k → (hkl : k ≤ m - 1) →
          g k = finsetSum (pref k) (hpref_ne k hkl) b := fun {k} hk0 hkl ↦ by
        dsimp only [g]; split_ifs <;> [omega; rfl]
      have hchain : ((m - 1 : ℕ) : ℕ∞) ≤ idealChainDepth S a := by
        refine le_idealChainDepth_of_chain f (by simp [f, g]) fun i ↦ ?_
        have hk_lt : i.1 < m - 1 := i.isLt
        let idx : Fin m := ⟨m - (i.1 + 1), by omega⟩
        have hidx_not : idx ∉ pref (i.1 + 1) := by
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        have hpref_eq : pref i.1 = insert idx (pref (i.1 + 1)) := by
          ext j; simp only [pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, idx]; omega
        have hstep : finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b = b idx + f i.succ := by
          change _ = b idx + g (i.1 + 1); rw [hg_pos (Nat.succ_pos i.1) hk_lt,
            finsetSum_congr _ (Finset.insert_nonempty idx (pref (i.1 + 1))) hpref_eq
              fun _ _ ↦ rfl, finsetSum_insert (hpref_ne (i.1 + 1) hk_lt) hidx_not b]
        have hJ : Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
            (Multiplicative.ofAdd (f i.succ)) := by
          by_cases hk0 : i.1 = 0
          · have hcast : f i.castSucc = a := by change g i.1 = a; simp [g, hk0]
            have hpref0 : pref 0 = Finset.univ := by ext j; simp [pref]
            have h0 : finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b =
                finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b :=
              finsetSum_congr _ _ (hk0 ▸ hpref0) fun _ _ ↦ rfl
            rw [hcast]; exact (greenJ_ofAdd_iff_greenH_local.mpr hHa).1.trans (by
              rw [← h0, hstep]; exact Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (b idx)) _)
          · rw [show f i.castSucc = finsetSum (pref i.1) (hpref_ne i.1 hk_lt.le) b from
              hg_pos (Nat.pos_of_ne_zero hk0) hk_lt.le, hstep]
            exact Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (b idx)) _
        refine ⟨hJ, fun hH ↦ ?_⟩
        have hmk_eq : greenHAddConMk S (f i.castSucc) = greenHAddConMk S (f i.succ) :=
          greenHAddConMk_eq_iff.mpr hH
        let I : Finset (Fin m) := Finset.univ.erase idx
        have hI_ne : I.Nonempty := by
          by_cases hidx0 : idx.1 = 0
          · refine ⟨⟨1, hm2⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg Fin.val h; simp [hidx0] at this, Finset.mem_univ _⟩⟩
          · refine ⟨⟨0, hm_pos⟩, Finset.mem_erase.mpr ⟨fun h ↦
              hidx0 (congrArg Fin.val h).symm, Finset.mem_univ _⟩⟩
        have hI_ne_u : I ≠ Finset.univ := fun heq ↦ by
          have hmem : idx ∈ I := heq ▸ Finset.mem_univ idx
          exact Finset.notMem_erase idx Finset.univ hmem
        apply hT_irred; refine ⟨hm_pos, Or.inl ⟨I, hI_ne, hI_ne_u, ?_⟩⟩
        have hLHS : finsetSum I hI_ne T = greenHAddConMk S (finsetSum I hI_ne b) := by
          rw [AddCommSemigroup.map_finsetSum]
          exact finsetSum_congr _ _ rfl fun j _ ↦ (hb j).symm
        rw [hLHS, hT_sum]
        by_cases hk0 : i.1 = 0
        · have hI_eq : I = pref (i.1 + 1) := by
            ext j; dsimp only [I, pref, idx]
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
              ne_eq, Fin.ext_iff, hk0]; have hj := j.isLt; omega
          have hI_sum : finsetSum I hI_ne b = f i.succ := by
            change _ = g (i.1 + 1); rw [hg_pos (Nat.succ_pos i.1) hk_lt]
            exact finsetSum_congr _ _ hI_eq fun _ _ ↦ rfl
          have hcast : f i.castSucc = a := by change g i.1 = a; simp [g, hk0]
          rw [hI_sum, ← hmk_eq, hcast]
        · let suff : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ m - i.1 ≤ j.1)
          have hsuff_ne : suff.Nonempty :=
            ⟨⟨m - i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          have hdisj1 : Disjoint (pref i.1) suff := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
            simp only [pref, suff, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
          have hdisj2 : Disjoint (pref (i.1 + 1)) suff :=
            Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              simp only [pref, suff, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
              omega
          have hunion1 : pref i.1 ∪ suff = Finset.univ := by
            ext j; simp only [pref, suff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; omega
          have hunion2 : pref (i.1 + 1) ∪ suff = I := by
            ext j; dsimp only [pref, suff, I, idx]
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
              Finset.mem_erase, ne_eq, Fin.ext_iff]; have hj := j.isLt; omega
          have h1 : finsetSum I hI_ne b = f i.succ + finsetSum suff hsuff_ne b := by
            change _ = g (i.1 + 1) + _; rw [hg_pos (Nat.succ_pos i.1) hk_lt]
            exact (finsetSum_congr _ _ hunion2.symm fun _ _ ↦ rfl).trans
              (finsetSum_union_of_disjoint (hpref_ne (i.1 + 1) hk_lt) hsuff_ne hdisj2 b)
          have h2 : finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b =
              f i.castSucc + finsetSum suff hsuff_ne b := by
            change _ = g i.1 + _; rw [hg_pos (Nat.pos_of_ne_zero hk0) hk_lt.le]
            exact (finsetSum_congr _ _ hunion1.symm fun _ _ ↦ rfl).trans
              (finsetSum_union_of_disjoint (hpref_ne i.1 hk_lt.le) hsuff_ne hdisj1 b)
          rw [h1, ← hsum_b, h2, map_add, map_add, hmk_eq]
      calc (m : ℕ∞) = ((m - 1 + 1 : ℕ) : ℕ∞) := by congr 1; omega
        _ = ((m - 1 : ℕ) : ℕ∞) + 1 := by norm_cast
        _ ≤ idealChainDepth S a + 1 := add_le_add hchain le_rfl
end SubsemigroupAndQuotient

section SplittingFieldSchutzenberger
attribute [local instance] schutzenbergerGroupCommGroup

/-- When `St(H_a)` is nonempty, `exp(Γ(H_a)) ∣ exp(S)`. -/
theorem exponent_schutzenbergerGroup_dvd_exponent {S : Type*} [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    AddMonoid.exponent (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) ∣
      (AddSemigroup.exponent S hP : ℕ) := by
  refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g ↦ ?_
  obtain ⟨b, hb⟩ := stabInSchutzenbergerAddHom_surjective hSt g
  let eSub := AddSemigroup.idemp (isPeriodic_addSubsemigroup hP _) b
  have hnsmul_π : ∀ k : ℕ+, (k : ℕ) • stabInSchutzenbergerAddHom S a b =
      stabInSchutzenbergerAddHom S a ⟨AddSemigroup.posNsmul k b.1, by
        rw [← coe_posNsmul_addSubsemigroup (stabInAddSubsemigroup S _) k b]
        exact SetLike.coe_mem _⟩ := fun k ↦ by
    induction k using PNat.recOn with
    | one => simp
    | succ m ih =>
      rw [PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul, ih, ← map_add]
      congr 1; exact Subtype.ext (AddSemigroup.posNsmul_succ m b.1).symm
  have hpe_zero : stabInSchutzenbergerAddHom S a eSub = 0 :=
    stabInSchutzenbergerAddHom_idemp hP b
  have hperiod_zero : (AddSemigroup.monogenicPeriod hP b.1 : ℕ) • g = 0 := by
    rw [← hb, hnsmul_π (AddSemigroup.monogenicPeriod hP b.1),
      ← add_zero (stabInSchutzenbergerAddHom S a _), ← hpe_zero, ← map_add]
    have hhip := AddSemigroup.hasIndexPeriod_monogenicIndex_period hP b.1
    have heq_posNsmul : AddSemigroup.posNsmul (AddSemigroup.monogenicPeriod hP b.1) b.1 + eSub.1 =
        eSub.1 := by
      have he1 : eSub.1 = AddSemigroup.idemp hP b.1 :=
        coe_idemp_addSubsemigroup hP _ b
      rw [he1, AddSemigroup.idemp_def, ← AddSemigroup.posNsmul_add, add_comm,
        AddSemigroup.posNsmul_def, AddSemigroup.posNsmul_def]
      simpa only [one_mul] using congrArg Multiplicative.toAdd
        (Semigroup.ppow_add_mul_eq_of_le hhip.1 (AddSemigroup.monogenicIndex_le_idempExp hP b.1) 1)
    rw [show (⟨AddSemigroup.posNsmul (AddSemigroup.monogenicPeriod hP b.1) b.1, by
        rw [← coe_posNsmul_addSubsemigroup (stabInAddSubsemigroup S _) _ b]
        exact SetLike.coe_mem _⟩ : ↥(stabInAddSubsemigroup S _)) + eSub = eSub
      from Subtype.ext heq_posNsmul, hpe_zero]
  obtain ⟨q, hq⟩ := AddSemigroup.monogenicPeriod_dvd_exponent hP b.1
  rw [hq, mul_nsmul, hperiod_zero, nsmul_zero]

/-- If `K` is a splitting field of `S` and `St(H_a) ≠ ∅`, then `exp(Γ(H_a)) ∣ exp(S)` and
`K` has enough `exp(Γ(H_a))`-th roots of unity. -/
theorem IsSplittingField.schutzenbergerGroup {S K : Type*} [AddCommSemigroup S] [Fintype S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K] (hSplit : IsSplittingField S hP K)
    {a : S} (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    AddMonoid.exponent (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) ∣
        (AddSemigroup.exponent S hP : ℕ) ∧
      HasEnoughRootsOfUnity K (AddMonoid.exponent
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))) := by
  have hdvd := exponent_schutzenbergerGroup_dvd_exponent hP hSt
  have hne : NeZero (AddSemigroup.exponent S hP : ℕ) := ⟨(AddSemigroup.exponent S hP).pos.ne'⟩
  have hroots : HasEnoughRootsOfUnity K (AddSemigroup.exponent S hP : ℕ) :=
    (isSplittingField_iff_hasEnoughRootsOfUnity S hP K).mp hSplit
  exact ⟨hdvd, HasEnoughRootsOfUnity.of_dvd K hdvd⟩
end SplittingFieldSchutzenberger

section LowerConeAndGroupAction
variable {S : Type*} [AddCommSemigroup S]

/-- The lower principal-ideal cone $V_a = \{x \in S \mid x \preceq_{\mathcal{H}} a\}$. -/
def lowerCone (a : S) : Set S :=
  {x : S | Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd a)}
lemma lowerCone_def (a : S) :
    lowerCone a =
      {x : S | Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd a)} := rfl
@[simp, grind =] theorem mem_lowerCone_iff {a x : S} :
    x ∈ lowerCone a ↔ Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd a) :=
  Iff.rfl
/-- Reflexivity `a ∈ lowerCone a`. -/
theorem self_mem_lowerCone (a : S) : a ∈ lowerCone a := Semigroup.GreenJLE.refl _
/-- Nonemptiness of `lowerCone a`. -/
theorem lowerCone_nonempty (a : S) : (lowerCone a).Nonempty := ⟨a, self_mem_lowerCone a⟩
/-- Left-ideal stability of `lowerCone a` under addition. -/
theorem add_mem_lowerCone_left {a x : S} (c : S) (hx : x ∈ lowerCone a) : c + x ∈ lowerCone a :=
  (Semigroup.greenJLE_mul_left (Multiplicative.ofAdd c) (Multiplicative.ofAdd x)).trans hx
/-- Right-ideal stability of `lowerCone a` under addition. -/
theorem add_mem_lowerCone_right {a x : S} (c : S) (hx : x ∈ lowerCone a) : x + c ∈ lowerCone a :=
  add_comm c x ▸ add_mem_lowerCone_left c hx
/-- `lowerCone a` bundled as an `AddSubsemigroup S`. -/
def lowerConeAddSubsemigroup (a : S) : AddSubsemigroup S where
  carrier := lowerCone a
  add_mem' hx _ := add_mem_lowerCone_right _ hx
@[simp, grind =] theorem mem_lowerConeAddSubsemigroup_iff {a x : S} :
    x ∈ lowerConeAddSubsemigroup a ↔ x ∈ lowerCone a := Iff.rfl

private lemma greenJLE_ofAdd_iff_exists_withOne {x a : S} :
    Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd a) ↔
      ∃ v : WithOne (Multiplicative S),
        v * ↑(Multiplicative.ofAdd a) = ↑(Multiplicative.ofAdd x) := by
  simp only [Semigroup.greenJLE_iff]
  exact ⟨fun ⟨u, v, huv⟩ ↦ ⟨u * v, by
    rw [mul_assoc, mul_comm v _, ← mul_assoc, huv]⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, 1, by rw [mul_one, hv]⟩⟩
private noncomputable def stabRep (s : S)
    (g : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)) :
    WithOne (Multiplicative S) :=
  (Classical.choose (Semigroup.mem_schutzenbergerGroup_iff.mp g.2)).1
private lemma stabActionAux_spec (s : S)
    (g : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)) :
    WithOne.coe (Multiplicative.ofAdd s) * stabRep s g =
      WithOne.coe (g.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := by
  have hg := Classical.choose_spec (Semigroup.mem_schutzenbergerGroup_iff.mp g.2)
  have hperm := Semigroup.coe_schutzenbergerPerm_apply (Multiplicative.ofAdd s)
    (Classical.choose (Semigroup.mem_schutzenbergerGroup_iff.mp g.2))
    ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩
  rw [← Semigroup.coe_mulWithOneRight]; congr 1
  calc Semigroup.mulWithOneRight (Multiplicative.ofAdd s) (stabRep s g)
      = (Semigroup.schutzenbergerPerm (Multiplicative.ofAdd s)
          (Classical.choose (Semigroup.mem_schutzenbergerGroup_iff.mp g.2))
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := hperm.symm
    _ = (g.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := by
          rw [← MulOpposite.unop_op (Semigroup.schutzenbergerPerm _ _), hg]
private lemma mul_stabActionAux_eq {s : S}
    {g : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)} {u : WithOne (Multiplicative S)}
    (hu : WithOne.coe (Multiplicative.ofAdd s) * u =
      WithOne.coe (g.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1)
    {x : S} (hx : x ∈ lowerCone s) :
    u * WithOne.coe (Multiplicative.ofAdd x) =
      stabRep s g * WithOne.coe (Multiplicative.ofAdd x) := by
  obtain ⟨v, hv⟩ := greenJLE_ofAdd_iff_exists_withOne.mp hx; rw [← hv]
  calc u * (v * WithOne.coe (Multiplicative.ofAdd s))
      = v * (WithOne.coe (Multiplicative.ofAdd s) * u) := by ac_rfl
    _ = v * (WithOne.coe (Multiplicative.ofAdd s) * stabRep s g) := by rw [hu, stabActionAux_spec]
    _ = stabRep s g * (v * WithOne.coe (Multiplicative.ofAdd s)) := by ac_rfl
private lemma stabActionAux_mul (s : S)
    (g₁ g₂ : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)) :
    WithOne.coe (Multiplicative.ofAdd s) * (stabRep s g₁ * stabRep s g₂) =
      WithOne.coe ((g₁ * g₂).1.unop
        ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := by
  rw [← mul_assoc, stabActionAux_spec]
  have hg₂ := Classical.choose_spec (Semigroup.mem_schutzenbergerGroup_iff.mp g₂.2)
  have hperm := Semigroup.coe_schutzenbergerPerm_apply (Multiplicative.ofAdd s)
    (Classical.choose (Semigroup.mem_schutzenbergerGroup_iff.mp g₂.2))
    (g₁.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩)
  rw [← Semigroup.coe_mulWithOneRight]; congr 1
  calc Semigroup.mulWithOneRight
        (g₁.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 (stabRep s g₂)
      = (Semigroup.schutzenbergerPerm (Multiplicative.ofAdd s)
          (Classical.choose (Semigroup.mem_schutzenbergerGroup_iff.mp g₂.2))
          (g₁.1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩)).1 := hperm.symm
    _ = ((g₁ * g₂).1.unop ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := by
          rw [← MulOpposite.unop_op (Semigroup.schutzenbergerPerm _ _), hg₂]; rfl

/-- Action of `Γ(H_s)` on `lowerCone s`, extending `γ_c • x = c + x` for `c ∈ St(H_s)`. -/
@[no_expose] noncomputable instance lowerConeMulAction (s : S) :
    MulAction (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s))
      {x : S // x ∈ lowerCone s} where
  smul g x :=
    ⟨Multiplicative.toAdd (Semigroup.mulWithOneLeft (stabRep s g) (Multiplicative.ofAdd x.1)), by
      obtain ⟨u, v, huv⟩ := x.2; refine ⟨stabRep s g * u, v, ?_⟩
      rw [ofAdd_toAdd, Semigroup.coe_mulWithOneLeft]
      calc stabRep s g * u * ↑(Multiplicative.ofAdd s) * v
          = stabRep s g * (u * ↑(Multiplicative.ofAdd s) * v) := by ac_rfl
        _ = stabRep s g * ↑(Multiplicative.ofAdd x.1) := by rw [huv]⟩
  one_smul x := Subtype.ext (by
    apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
    have h1 : WithOne.coe (Multiplicative.ofAdd s) * (1 : WithOne (Multiplicative S)) =
        WithOne.coe ((1 : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd s)).1.unop
          ⟨Multiplicative.ofAdd s, Semigroup.mem_greenHClass_self _⟩).1 := by rw [mul_one]; rfl
    change WithOne.coe (Multiplicative.ofAdd (Multiplicative.toAdd (Semigroup.mulWithOneLeft
      (stabRep s 1) (Multiplicative.ofAdd x.1)))) = WithOne.coe (Multiplicative.ofAdd x.1)
    rw [ofAdd_toAdd, Semigroup.coe_mulWithOneLeft]
    exact (mul_stabActionAux_eq h1 x.2).symm.trans (one_mul _))
  mul_smul g₁ g₂ x := Subtype.ext (by
    apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
    change WithOne.coe (Multiplicative.ofAdd (Multiplicative.toAdd (Semigroup.mulWithOneLeft
      (stabRep s (g₁ * g₂)) (Multiplicative.ofAdd x.1)))) =
      WithOne.coe (Multiplicative.ofAdd (Multiplicative.toAdd (Semigroup.mulWithOneLeft
        (stabRep s g₁) (Multiplicative.ofAdd (Multiplicative.toAdd (Semigroup.mulWithOneLeft
          (stabRep s g₂) (Multiplicative.ofAdd x.1)))))))
    rw [ofAdd_toAdd, ofAdd_toAdd, Semigroup.coe_mulWithOneLeft, ofAdd_toAdd,
      Semigroup.coe_mulWithOneLeft, Semigroup.coe_mulWithOneLeft, ← mul_assoc]
    exact (mul_stabActionAux_eq (stabActionAux_mul s g₁ g₂) x.2).symm)

@[simp] theorem lowerConeMulAction_smul_of_mem_stabIn {s c : S}
    (hc : c ∈ stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd s)))
    (x : {x : S // x ∈ lowerCone s}) :
    ((Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd s)
      ⟨WithOne.coe (Multiplicative.ofAdd c),
        coe_ofAdd_mem_schutzenbergerStab_iff.mpr hc⟩ • x :
      {x : S // x ∈ lowerCone s}) : S) = c + x.1 := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
  let g := Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd s)
    ⟨WithOne.coe (Multiplicative.ofAdd c), coe_ofAdd_mem_schutzenbergerStab_iff.mpr hc⟩
  change WithOne.coe (Multiplicative.ofAdd (Multiplicative.toAdd (Semigroup.mulWithOneLeft
    (stabRep s g) (Multiplicative.ofAdd x.1)))) = WithOne.coe (Multiplicative.ofAdd (c + x.1))
  rw [ofAdd_toAdd, Semigroup.coe_mulWithOneLeft, ofAdd_add, WithOne.coe_mul]
  refine (mul_stabActionAux_eq ?_ x.2).symm
  rw [← WithOne.coe_mul, ← ofAdd_add]; dsimp only [g]
  rw [Semigroup.coe_schutzenbergerPermOpHom, MulOpposite.unop_op,
    Semigroup.coe_schutzenbergerPerm_apply, Semigroup.coe_mulWithOneRight]
  change WithOne.coe (Multiplicative.ofAdd (s + c)) =
    WithOne.coe (Multiplicative.ofAdd s) * WithOne.coe (Multiplicative.ofAdd c)
  rw [← WithOne.coe_mul, ← ofAdd_add]
end LowerConeAndGroupAction

section SubSumIdemp
variable {S : Type*} [AddCommSemigroup S]

/-- For any nonempty sequence `g : Fin t → S` and subset `I ⊆ Fin t`, the sum replacing
`j ∉ I` by `idemp hP (g j)` lies in `lowerCone (finsetSum Finset.univ _ g)`. -/
theorem subSum_idemp_mem_lowerCone (hP : Semigroup.IsPeriodic (Multiplicative S))
    {t : ℕ} (ht : 0 < t) (g : Fin t → S) (I : Finset (Fin t)) :
    finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩)
        (fun i ↦ if i ∈ I then g i else AddSemigroup.idemp hP (g i)) ∈
      lowerCone (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) g) := by
  classical
  let r : Fin t → ℕ+ := fun j ↦
    ⟨2 * (AddSemigroup.idempExp hP (g j) : ℕ) - 1,
      by have := (AddSemigroup.idempExp hP (g j)).pos; omega⟩
  have hid_eq : ∀ j : Fin t,
      AddSemigroup.idemp hP (g j) = g j + AddSemigroup.posNsmul (r j) (g j) := fun j ↦ by
    have h1r : (1 : ℕ+) + r j = AddSemigroup.idempExp hP (g j) +
        AddSemigroup.idempExp hP (g j) := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]
      change 1 + (2 * (AddSemigroup.idempExp hP (g j) : ℕ) - 1) = _
      have := (AddSemigroup.idempExp hP (g j)).pos; omega)
    calc AddSemigroup.idemp hP (g j)
        = AddSemigroup.idemp hP (g j) + AddSemigroup.idemp hP (g j) :=
          (AddSemigroup.idemp_add_self hP (g j)).symm
      _ = AddSemigroup.posNsmul (AddSemigroup.idempExp hP (g j) +
            AddSemigroup.idempExp hP (g j)) (g j) := by
          rw [AddSemigroup.posNsmul_add, ← AddSemigroup.idemp_def]
      _ = g j + AddSemigroup.posNsmul (r j) (g j) := by
          rw [← h1r, AddSemigroup.posNsmul_add, AddSemigroup.posNsmul_one]
  refine ⟨1, ∏ i : Fin t, (if i ∈ I then 1 else
      WithOne.coe (Multiplicative.ofAdd (AddSemigroup.posNsmul (r i) (g i)))), ?_⟩
  rw [one_mul, coe_finsetSum, coe_finsetSum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I
  · simp [hi]
  · simp [hi, hid_eq i, ofAdd_add, WithOne.coe_mul]

private lemma isIdempotentElem_finsetSum_idemp_aux (hP : Semigroup.IsPeriodic (Multiplicative S))
    {t : ℕ} (ht : 0 < t) (g : Fin t → S) :
    IsIdempotentElem (Multiplicative.ofAdd
      (finsetSum Finset.univ (univ_nonempty_of_pos ht) (fun i ↦ AddSemigroup.idemp hP (g i)))) := by
  rw [← idemp_finsetSum hP]; exact AddSemigroup.isIdempotentElem_idemp hP _

/-- When `epsilon hP (∑ g_i) = 0`, `∑ g_i` and `∑ e(g_i)` are Green $\mathcal{H}$-equivalent. -/
theorem greenH_finsetSum_sum_idemp_of_epsilon_eq_zero
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {t : ℕ} (ht : 0 < t) (g : Fin t → S)
    (heps : epsilon hP (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) g) = 0) :
    Semigroup.GreenH
      (Multiplicative.ofAdd (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) g))
      (Multiplicative.ofAdd (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩)
        (fun i ↦ AddSemigroup.idemp hP (g i)))) := by
  let s := finsetSum Finset.univ (univ_nonempty_of_pos ht) g
  let e := finsetSum Finset.univ (univ_nonempty_of_pos ht) (fun i ↦ AddSemigroup.idemp hP (g i))
  have he_eq : e = AddSemigroup.idemp hP s := (idemp_finsetSum hP _ _ g).symm
  obtain ⟨e₀, he₀_mem, he₀_idem, hid, _, hinv⟩ := (epsilon_eq_zero_iff hP).mp heps
  have he₀_eq : e₀ = Multiplicative.ofAdd e :=
    Semigroup.isIdempotentElem_eq_of_mem_closure_singleton he₀_mem he₀_idem
      (he_eq ▸ AddSemigroup.ofAdd_idemp_mem_closure hP s)
      (isIdempotentElem_finsetSum_idemp_aux hP ht g)
  have hsub_H : (Subsemigroup.closure ({Multiplicative.ofAdd s} : Set (Multiplicative S)) :
      Set (Multiplicative S)) ⊆ Semigroup.greenHClass (Multiplicative.ofAdd e) :=
    he₀_eq ▸ Semigroup.subset_greenHClass_of_isSubgroupSet hid hinv
  exact hsub_H (Subsemigroup.subset_closure rfl)

/-- If `⟨∑ g_i⟩` is a group (`epsilon hP (∑ g_i) = 0`), then `H_e` is a subgroup with identity
`e = ∑ idemp hP (g i)` and every `I`-subset sum replacing `j ∉ I` with `idemp hP (g j)`
lies in `H_e`. -/
theorem subSum_idemp_mem_greenHClass_sum_idemp (hP : Semigroup.IsPeriodic (Multiplicative S))
    {t : ℕ} (ht : 0 < t) (g : Fin t → S)
    (heps : epsilon hP (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩) g) = 0)
    (I : Finset (Fin t)) :
    let e := finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩)
      (fun i ↦ AddSemigroup.idemp hP (g i))
    Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd e)) ∧
      Multiplicative.ofAdd (finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩)
        (fun i ↦ if i ∈ I then g i else AddSemigroup.idemp hP (g i))) ∈
        Semigroup.greenHClass (Multiplicative.ofAdd e) := by
  let e := finsetSum Finset.univ (univ_nonempty_of_pos ht) (fun i ↦ AddSemigroup.idemp hP (g i))
  refine ⟨Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem
    (isIdempotentElem_finsetSum_idemp_aux hP ht g), ?_⟩
  let x := finsetSum Finset.univ (univ_nonempty_of_pos ht)
    (fun i ↦ if i ∈ I then g i else AddSemigroup.idemp hP (g i))
  have hxe : Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd e) :=
    (subSum_idemp_mem_lowerCone hP ht g I).trans
      (greenJ_ofAdd_iff_greenH_local.mpr
        (greenH_finsetSum_sum_idemp_of_epsilon_eq_zero hP ht g heps)).1
  have hex_id : AddSemigroup.idemp hP x = e := by
    change AddSemigroup.idemp hP (finsetSum Finset.univ (univ_nonempty_of_pos ht) _) = e
    rw [idemp_finsetSum]; refine finsetSum_congr _ _ rfl fun i _ ↦ ?_
    split_ifs <;> [rfl; exact AddSemigroup.idemp_idemp hP (g i)]
  have hex : Semigroup.GreenJLE (Multiplicative.ofAdd e) (Multiplicative.ofAdd x) := by
    rw [← hex_id, AddSemigroup.idemp_def]
    induction AddSemigroup.idempExp hP x using PNat.recOn with
    | one => rw [AddSemigroup.posNsmul_one]
    | succ k _ =>
      rw [AddSemigroup.posNsmul_succ]
      exact Semigroup.greenJLE_mul_left (Multiplicative.ofAdd (AddSemigroup.posNsmul k x))
        (Multiplicative.ofAdd x)
  exact greenJ_ofAdd_iff_greenH_local.mp ⟨hxe, hex⟩
end SubSumIdemp

section RingHomomorphism
attribute [local instance] schutzenbergerGroupCommGroup

/-- Canonical non-unital ring homomorphism `R[St(H_a)] →ₙ+* R[Γ(H_a)]` extending `π_a`. -/
noncomputable def stabInAddMonoidAlgebraRingHom (S R : Type*) [AddCommSemigroup S] [CommRing R]
    (a : S) :
    AddMonoidAlgebra R ↥(stabInAddSubsemigroup S
        (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a))) →ₙ+*
      AddMonoidAlgebra R (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
  AddMonoidAlgebra.mapDomainNonUnitalRingHom R (stabInSchutzenbergerAddHom S a)

@[simp] theorem stabInAddMonoidAlgebraRingHom_single (S R : Type*) [AddCommSemigroup S]
    [CommRing R] (a : S)
    (g : ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)))) (r : R) :
    stabInAddMonoidAlgebraRingHom S R a (AddMonoidAlgebra.single g r) =
      AddMonoidAlgebra.single (stabInSchutzenbergerAddHom S a g) r := by
  simp [stabInAddMonoidAlgebraRingHom]

/-- Surjectivity of `stabInAddMonoidAlgebraRingHom` when `St(H_a)` is nonempty. -/
theorem stabInAddMonoidAlgebraRingHom_surjective (S R : Type*) [AddCommSemigroup S]
    [CommRing R] {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    Function.Surjective (stabInAddMonoidAlgebraRingHom S R a) := fun y ↦ by
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (stabInSchutzenbergerAddHom_surjective hSt) y.coeff
  exact ⟨AddMonoidAlgebra.ofCoeff x,
    AddMonoidAlgebra.coeff_injective (by simpa [stabInAddMonoidAlgebraRingHom] using hx)⟩

/-- Image of a binomial factor $X^g - c X^{e(g)}$ under `stabInAddMonoidAlgebraRingHom`. -/
theorem stabInAddMonoidAlgebraRingHom_single_sub_idemp {S : Type*} (R : Type*)
    [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (g : ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)))) (c : R) :
    stabInAddMonoidAlgebraRingHom S R a
        (AddMonoidAlgebra.single g (1 : R) -
          AddMonoidAlgebra.single (AddSemigroup.idemp (isPeriodic_addSubsemigroup hP _) g) c) =
      AddMonoidAlgebra.single (stabInSchutzenbergerAddHom S a g) (1 : R) -
        AddMonoidAlgebra.single (0 : Additive (Semigroup.SchutzenbergerGroup
          (Multiplicative.ofAdd a))) c := by
  rw [map_sub, stabInAddMonoidAlgebraRingHom_single, stabInAddMonoidAlgebraRingHom_single,
    stabInSchutzenbergerAddHom_idemp hP g]
end RingHomomorphism

end Papers.arxiv_2509_18724

end
