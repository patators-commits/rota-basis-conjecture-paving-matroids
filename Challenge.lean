module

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

def Good (M : Matroid α) (x : I → α) : Prop :=
  M.IsBase (Set.range x)

/-- The basis-extension characterization of paving, indexed by I.
    The omitted coordinate represents a partial transversal of size |I|-1. -/
def Paving (M : Matroid α) (ι : Type*) [DecidableEq ι] : Prop :=
  ∀ (x : ι → α), Injective x → (∀ i, x i ∈ M.E) →
    ∀ (i : ι) (Y : Set α), M.IsBase Y →
      ∃ e ∈ Y, (∀ k, k ≠ i → x k ≠ e) ∧
        Good M (update x i e)

structure Legal (M : Matroid α) (B : I → Set α)
    (X : I → I → α) : Prop where
  base : ∀ i, M.IsBase (B i)
  sep : ∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)
  loc : ∀ c i, X c i ∈ B i
  one : ∀ i, Injective (fun c => X c i)
  onto : ∀ i e, e ∈ B i → ∃ c, X c i = e

noncomputable def loss (M : Matroid α) (x : I → α) : ℕ := by
  classical
  exact if Good M x then 0 else 1

noncomputable def cost (M : Matroid α) (X : I → I → α) : ℕ :=
  ∑ c, loss M (X c)

structure Best (M : Matroid α) (B : I → Set α)
    (X : I → I → α) extends Legal M B X : Prop where
  opt : ∀ Y, Legal M B Y → cost M X ≤ cost M Y

variable {M : Matroid α} {B : I → Set α}

variable {X : I → I → α} {a b c i j k : I}

def sw (X : I → I → α) (a b i : I) (c : I) : I → α :=
  update (X c) i (X (Equiv.swap a b c) i)

theorem rota_basis_paving
    (M : Matroid α) (P : Paving M I)
    (B : I → Set α) (hB : ∀ i, M.IsBase (B i))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (enum : ∀ i, I ≃ ↥(B i)) :
    ∃ C : I → Set α, (∀ i, M.IsBase (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

end PavingRota

open PavingRota
