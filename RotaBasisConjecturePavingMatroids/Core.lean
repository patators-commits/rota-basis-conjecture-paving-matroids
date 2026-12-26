module

public import RotaBasisConjecturePavingMatroids.Defs
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic

@[expose] public section

open Function Set

open scoped BigOperators

namespace PavingRota

variable {I α : Type*} [Fintype I] [DecidableEq I]

variable {M : Matroid α} {B : I → Set α}

variable {X : I → I → α} {a b c i j k : I}

lemma distinct (L : Legal M B X) {a b i j : I}
    (h : X a i = X b j) : a = b ∧ i = j := by
  have q : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (L.sep ne) (L.loc a i)
      (h.symm ▸ L.loc b j)
  subst j
  exact ⟨L.one i h, rfl⟩

lemma colinj (L : Legal M B X) (a : I) : Injective (X a) :=
  fun _ _ h => (distinct L h).2

lemma ground (L : Legal M B X) (a i : I) : X a i ∈ M.E :=
  (L.base i).subset_ground (L.loc a i)

lemma restore (x : I → α) (i : I) :
    update x i (x i) = x := by
  funext k
  by_cases h : k = i <;> simp [h]

lemma overwrite (x : I → α) (i : I) (e f : α) :
    update (update x i e) i f = update x i f := by
  funext k
  by_cases h : k = i <;> simp [h]

lemma sl (X : I → I → α) (a b i : I) :
    sw X a b i a = update (X a) i (X b i) := by
  simp [sw]

lemma sr (X : I → I → α) (a b i : I) :
    sw X a b i b = update (X b) i (X a i) := by
  simp [sw]

lemma other (X : I → I → α) (i : I)
    (ha : c ≠ a) (hb : c ≠ b) : sw X a b i c = X c := by
  unfold sw
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, restore]

lemma off (X : I → I → α) (a b c : I) (h : k ≠ i) :
    sw X a b i c k = X c k := by
  simp [sw, h]

lemma legal_sw (L : Legal M B X) (a b i : I) :
    Legal M B (sw X a b i) := by
  refine ⟨L.base, L.sep, ?_, ?_, ?_⟩
  · intro c k
    by_cases h : k = i
    · subst k
      simpa [sw] using L.loc (Equiv.swap a b c) i
    · rw [off X a b c h]
      exact L.loc c k
  · intro k d e h
    by_cases q : k = i
    · subst k
      apply (Equiv.swap a b).injective
      apply L.one i
      simpa [sw] using h
    · apply L.one k
      simpa [sw, q] using h
  · intro k e he
    obtain ⟨d, hd⟩ := L.onto k e he
    by_cases q : k = i
    · subst k
      obtain ⟨c, hc⟩ := (Equiv.swap a b).surjective d
      exact ⟨c, by simp [sw, hc, hd]⟩
    · exact ⟨d, by rw [off X a b d q, hd]⟩

lemma gain (O : Best M B X) (ha : ¬ Good M (X a))
    (ab : a ≠ b) (h : Good M (update (X a) i (X b i))) :
    Good M (X b) ∧ ¬ Good M (sw X a b i b) ∧
      Best M B (sw X a b i) := by
  classical
  let Y := sw X a b i
  let S := (Finset.univ.erase a).erase b
  have cut (Z : I → I → α) :
      cost M Z = loss M (Z a) +
        (loss M (Z b) + ∑ c ∈ S, loss M (Z c)) := by
    unfold cost
    rw [← Finset.add_sum_erase Finset.univ
      (fun c => loss M (Z c)) (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase (Finset.univ.erase a)
      (fun c => loss M (Z c)) (by simp [ab.symm] : b ∈ Finset.univ.erase a)]
  have tail : (∑ c ∈ S, loss M (X c)) =
      ∑ c ∈ S, loss M (Y c) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hc' := Finset.mem_erase.mp hc
    have hc'' := Finset.mem_erase.mp hc'.2
    rw [show Y c = X c from other X i hc''.1 hc'.1]
  have eq : cost M X + (loss M (Y a) + loss M (Y b)) =
      cost M Y + (loss M (X a) + loss M (X b)) := by
    rw [cut X, cut Y, tail]
    omega
  have ly : Legal M B Y := legal_sw O.toLegal a b i
  have le := O.opt Y ly
  have gy : Good M (Y a) := by
    change Good M (sw X a b i a)
    rwa [sl]
  have aux : Good M (X b) ∧ ¬ Good M (Y b) ∧ cost M Y = cost M X := by
    by_cases u : Good M (X b) <;> by_cases v : Good M (Y b) <;>
      simp [loss, ha, gy, u, v] at eq ⊢ <;> omega
  refine ⟨aux.1, aux.2.1, ly, ?_⟩
  intro Z lz
  exact aux.2.2.le.trans (O.opt Z lz)

lemma shift (P : Paving M I) (L : Legal M B X)
    (ha : ¬ Good M (X a)) {e : α}
    (h : Good M (update (X a) i e)) (j : I) :
    Good M (update (X a) j e) := by
  obtain ⟨z, ⟨r, rfl⟩, hn, hz⟩ :=
    P (X a) (colinj L a) (ground L a) j
      (Set.range (update (X a) i e)) h
  by_cases ri : r = i
  · simpa [ri] using hz
  rw [update_of_ne ri] at hn hz
  have rj : r = j := by
    by_contra q
    exact hn r q rfl
  subst r
  rw [restore] at hz
  exact (ha hz).elim

lemma cross (P : Paving M I) (L : Legal M B X)
    (gb : Good M (X b)) (bc : b ≠ c)
    (ij : i ≠ j) (k : I) :
    Good M (update (X b) i (X c k)) ∨
    Good M (update (X b) j (X c k)) := by
  let z := update (X b) i (X c k)
  have fresh (r : I) : X b r ≠ X c k :=
    fun h => bc (distinct L h).1
  have iz : Injective z := by
    intro r s h
    by_cases hr : r = i
    · subst r
      by_cases hs : s = i
      · exact hs.symm
      · exact (fresh s (by simpa [z, hs] using h.symm)).elim
    · by_cases hs : s = i
      · subst s
        exact (fresh r (by simpa [z, hr] using h)).elim
      · apply colinj L b
        simpa [z, hr, hs] using h
  have gz (r : I) : z r ∈ M.E := by
    by_cases h : r = i
    · simpa [z, h] using ground L c k
    · simpa [z, h] using ground L b r
  obtain ⟨e, ⟨r, rfl⟩, hn, he⟩ :=
    P z iz gz j (Set.range (X b)) gb
  by_cases rj : r = j
  · subst r
    left
    have q : z j = X b j := by simp [z, ij.symm]
    rw [← q, restore] at he
    exact he
  have ri : r = i := by
    by_contra h
    exact hn r rj (by simp [z, h])
  subst r
  right
  have q : update z j (X b i) =
      (update (X b) j (X c k)) ∘ Equiv.swap i j := by
    funext r
    by_cases hi : r = i
    · subst r
      simp [z, ij]
    by_cases hj : r = j
    · subst r
      simp [z, ij]
    simp [z, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  unfold Good at he ⊢
  rw [q, Set.range_comp, (Equiv.swap i j).surjective.range_eq,
    Set.image_univ] at he
  exact he

lemma repair (P : Paving M I) (O : Best M B X)
    (ha : ¬ Good M (X a)) (ab : a ≠ b)
    (ij : i ≠ j)
    (hi : Good M (update (X a) i (X b i)))
    (hj : Good M (update (X a) j (X b j)))
    (bc : b ≠ c) (k : I) :
    ∃ r, (r = i ∨ r = j) ∧
      Best M B (sw X a b r) ∧
      ¬ Good M (sw X a b r b) ∧
      Good M (sw X a b r a) ∧
      Good M (update (sw X a b r b) k (X c k)) := by
  have gb := (gain O ha ab hi).1
  have aux (r : I)
      (hr : Good M (update (X a) r (X b r)))
      (hc : Good M (update (X b) r (X c k))) :
      Best M B (sw X a b r) ∧
      ¬ Good M (sw X a b r b) ∧
      Good M (sw X a b r a) ∧
      Good M (update (sw X a b r b) k (X c k)) := by
    obtain ⟨_, bad, opt⟩ := gain O ha ab hr
    refine ⟨opt, bad, by rwa [sl], ?_⟩
    apply shift P opt.toLegal bad (i := r)
    rwa [sr, overwrite]
  rcases cross P O.toLegal gb bc ij k with h | h
  · exact ⟨i, Or.inl rfl, aux i hi h⟩
  · exact ⟨j, Or.inr rfl, aux j hj h⟩

lemma allmarks (P : Paving M I) (O : Best M B X)
    (ha : ¬ Good M (X a)) (ab : a ≠ b)
    (ij : i ≠ j)
    (hi : Good M (update (X a) i (X b i)))
    (hj : Good M (update (X a) j (X b j))) (k : I) :
    Good M (update (X a) k (X b k)) := by
  by_cases ki : k = i
  · exact ki.symm ▸ hi
  by_cases kj : k = j
  · exact kj.symm ▸ hj
  obtain ⟨r, hr, opt, bad, ga, h⟩ :=
    repair P O ha ab ij hi hj ab.symm k
  have kr : k ≠ r := by
    rcases hr with rfl | rfl
    · exact ki
    · exact kj
  have h' : Good M
      (update (sw X a b r b) k (sw X a b r a k)) := by
    rwa [off X a b a kr]
  have q := (gain opt bad ab.symm h').2.1
  rw [sr] at q
  have g := (cross P opt.toLegal ga ab kr.symm k).resolve_right q
  rw [off X a b b kr, sl, overwrite] at g
  exact shift P O.toLegal ha g k

lemma no_defect (P : Paving M I) (O : Best M B X) (a : I) :
    Good M (X a) := by
  classical
  by_contra ha
  have pick (i : I) :
      ∃ b, Good M (update (X a) i (X b i)) := by
    obtain ⟨e, he, _, h⟩ :=
      P (X a) (colinj O.toLegal a) (ground O.toLegal a)
        i (B i) (O.base i)
    obtain ⟨b, rfl⟩ := O.onto i e he
    exact ⟨b, h⟩
  choose f hf using pick
  have fn : ¬ Injective f := by
    intro h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective h a
    have q := hf i
    rw [hi, restore] at q
    exact ha q
  have pair : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    apply fn
    intro i j e
    by_contra ne
    exact h ⟨i, j, e, ne⟩
  obtain ⟨i, j, eq, ij⟩ := pair
  let b := f i
  have hi : Good M (update (X a) i (X b i)) := hf i
  have hj : Good M (update (X a) j (X b j)) := by
    unfold b
    rw [eq]
    exact hf j
  have ab : a ≠ b := by
    intro e
    rw [← e, restore] at hi
    exact ha hi
  have marks := allmarks P O ha ab ij hi hj
  have third : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra h
    have cover (t : I) : t = i ∨ t = j := by
      by_cases ti : t = i
      · exact Or.inl ti
      right
      by_contra tj
      exact h ⟨t, ti, tj⟩
    obtain ⟨gb, bad, opt⟩ := gain O ha ab hi
    have bj := (gain O ha ab hj).2.1
    rw [sr] at bj
    have g := (cross P O.toLegal gb ab.symm ij j).resolve_right bj
    have g' : Good M (update (sw X a b i b) i (X a j)) := by
      rwa [sr, overwrite]
    have q := shift P opt.toLegal bad g' j
    have z : update (sw X a b i b) j (X a j) = X a := by
      funext t
      rcases cover t with rfl | rfl
      · simp [sr, ij]
      · simp
    rw [z] at q
    exact ha q
  obtain ⟨k, ki, kj⟩ := third
  have avoid (t : I) : ∃ u v, u ≠ t ∧ v ≠ t ∧ u ≠ v := by
    by_cases ti : t = i
    · subst t
      exact ⟨j, k, ij.symm, ki, kj.symm⟩
    by_cases tj : t = j
    · subst t
      exact ⟨i, k, ij, kj, ki.symm⟩
    exact ⟨i, j, Ne.symm ti, Ne.symm tj, ij⟩
  obtain ⟨u, v, ua, va, uv⟩ := avoid a
  have ec : ∃ c, c ≠ a ∧ c ≠ b := by
    by_cases ub : u = b
    · exact ⟨v, va, fun e => uv (ub.trans e.symm)⟩
    · exact ⟨u, ua, ub⟩
  obtain ⟨c, ca, cb⟩ := ec
  have block (t : I) : ¬ Good M (update (X c) t (X b t)) := by
    obtain ⟨s, d, st, dt, sd⟩ := avoid t
    obtain ⟨r, hr, opt, bad, _, g⟩ :=
      repair P O ha ab sd (marks s) (marks d) cb.symm t
    have tr : t ≠ r := by
      rcases hr with rfl | rfl
      · exact st.symm
      · exact dt.symm
    have g' : Good M
        (update (sw X a b r b) t (sw X a b r c t)) := by
      rwa [off X a b c tr]
    have q := (gain opt bad cb.symm g').2.1
    rw [sr, other X r ca cb, off X a b b tr] at q
    exact q
  have gc : Good M (X c) := by
    by_contra bad
    have gb := (gain O ha ab hi).1
    obtain ⟨e, ⟨t, rfl⟩, _, g⟩ :=
      P (X c) (colinj O.toLegal c) (ground O.toLegal c)
        i (Set.range (X b)) gb
    exact block t (shift P O.toLegal bad g t)
  obtain ⟨e, ⟨t, rfl⟩, _, g⟩ :=
    P (X a) (colinj O.toLegal a) (ground O.toLegal a)
      i (Set.range (X c)) gc
  have gt := shift P O.toLegal ha g t
  obtain ⟨_, bad, opt⟩ := gain O ha ca.symm gt
  obtain ⟨s, d, st, dt, sd⟩ := avoid t
  have next (r : I) (rt : r ≠ t) :
      Good M (update (sw X a c t c) r (sw X a c t b r)) := by
    apply shift P opt.toLegal bad (i := t)
    rw [off X a c b rt, sr, overwrite]
    exact (cross P O.toLegal gc cb rt.symm r).resolve_right (block r)
  have final := allmarks P opt bad cb sd (next s st) (next d dt) t
  rw [other X t ab.symm cb.symm, sr, overwrite] at final
  exact block t final

theorem rota_basis_paving
    (M : Matroid α) (P : Paving M I)
    (B : I → Set α) (hB : ∀ i, M.IsBase (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (enum : ∀ i, I ≃ ↥(B i)) :
    ∃ C : I → Set α, (∀ i, M.IsBase (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  classical
  let X₀ : I → I → α := fun c i => (enum i c).val
  have L₀ : Legal M B X₀ := by
    refine ⟨hB, hd, fun c i => (enum i c).property, ?_, ?_⟩
    · intro i c d h
      exact (enum i).injective (Subtype.ext h)
    · intro i e he
      obtain ⟨c, hc⟩ := (enum i).surjective ⟨e, he⟩
      exact ⟨c, congrArg Subtype.val hc⟩
  let Q : ℕ → Prop := fun n => ∃ X, Legal M B X ∧ cost M X = n
  have ex : ∃ n, Q n := ⟨_, X₀, L₀, rfl⟩
  obtain ⟨X, L, hx⟩ := Nat.find_spec ex
  have O : Best M B X := by
    refine ⟨L, ?_⟩
    intro Y ly
    rw [hx]
    exact Nat.find_min' ex (show Q (cost M Y) from ⟨Y, ly, rfl⟩)
  refine ⟨fun i => Set.range (X i), no_defect P O, ?_, ?_⟩
  · intro i j ij
    apply Set.disjoint_left.mpr
    rintro e ⟨r, rfl⟩ ⟨s, h⟩
    exact ij (distinct L h.symm).1
  · intro i j
    have q : Set.range (X i) ∩ B j = {X i j} := by
      ext e
      constructor
      · rintro ⟨⟨r, rfl⟩, he⟩
        have rj : r = j := by
          by_contra ne
          exact Set.disjoint_left.mp (L.sep ne) (L.loc i r) he
        subst r
        exact Set.mem_singleton _
      · intro h
        rw [Set.mem_singleton_iff] at h
        subst e
        exact ⟨⟨j, rfl⟩, L.loc i j⟩
    rw [q, Set.ncard_singleton]

end PavingRota

open PavingRota
