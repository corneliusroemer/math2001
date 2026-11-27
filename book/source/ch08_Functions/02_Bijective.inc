.. _bij:

Bijectivity
-----------

Definition
~~~~~~~~~~

.. admonition:: Definition

   A function is *bijective*, if it is both injective and surjective.

.. code-block:: lean

   def Bijective (f : X → Y) : Prop := Injective f ∧ Surjective f

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`p:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`p(x)=2x-5`.
   Show that :math:`p` is bijective.

.. admonition:: Solution

   We must show that :math:`p` is injective and surjective.

   For the injectivity, let :math:`x_1` and :math:`x_2` be real numbers and suppose that
   :math:`p(x_1)=p(x_2)`.  This means that :math:`2x_1-5=2x_2-5`.  So

   .. math::

      x_1&= \frac{(2x_1-5)+5}{2}\\
      &= \frac{(2x_2-5)+5}{2}\\
      &=x_2.

   For the surjectivity, let :math:`y` be a real number.  Then

   .. math::

      p \left(\frac{y+5}{2}\right)&=2\left(\frac{y+5}{2}\right)-5\\
      &=y.

.. code-block:: lean

   def p (x : ℝ) : ℝ := 2 * x - 5

   example : Bijective p := by
     dsimp [Bijective]
     constructor
     · dsimp [Injective]
       intro x1 x2 hx
       dsimp [p] at hx
       calc x1 = ((2 * x1 - 5) + 5) / 2 := by ring
         _ = ((2 * x2 - 5) + 5) / 2 := by rw [hx]
         _ = x2 := by ring
     · dsimp [Surjective]
       intro y
       use (y + 5) / 2
       calc p ((y + 5) / 2) = 2 * ((y + 5) / 2) - 5 := by rfl
         _ = y := by ring

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a:\mathbb{R}\to\mathbb{R}` be the function defined by, :math:`a(t)=t^3-t`.
   Show that :math:`a` is not bijective.

.. admonition:: Solution

   We will show that :math:`a` is not injective.  Indeed, note that :math:`0\ne 1` but

   .. math::

      a(0)&=0^3-0\\
        &=1^3-1\\
        &=a(1).

.. code-block:: lean

   def a (t : ℝ) : ℝ := t ^ 3 - t

   example : ¬ Bijective a := by
     dsimp [Bijective]
     push_neg
     left
     dsimp [Injective]
     push_neg
     use 0, 1
     constructor
     · calc a 0 = 0 ^ 3 - 0 := by rfl
         _ = 1 ^ 3 - 1 := by numbers
         _ = a 1 := by rfl
     · numbers

.. _celestial_subatomic:

Example
~~~~~~~

Consider the following finite inductive types Celestial and Subatomic:

.. code-block:: lean

   inductive Celestial
     | sun
     | moon
     deriving DecidableEq

   inductive Subatomic
     | proton
     | neutron
     | electron
     deriving DecidableEq

Consider the following function :math:`f` from the Celestial type to the Subatomic type.

.. code-block:: lean

   def f : Celestial → Subatomic
     | sun => proton
     | moon => electron

.. admonition:: Problem

   Prove that the function :math:`f` is not bijective.

.. figure:: /_static/celestial_subatomic.png

.. code-block:: lean

   example : ¬ Bijective f := by
     dsimp [Bijective]
     push_neg
     right
     dsimp [Surjective]
     push_neg
     use neutron
     intro x
     cases x <;> exhaust

Example
~~~~~~~

.. admonition:: Theorem

   A function :math:`f:X\to Y` is bijective, if and only if for all :math:`y` of type :math:`Y`,
   there exists a unique :math:`x` of type :math:`X`, such that :math:`f(x)=y`.

.. admonition:: Proof

   First, suppose that :math:`f` is bijective. Let :math:`y` be of type :math:`Y`.  Since :math:`f`
   is surjective, there exists :math:`x` of type :math:`X`, such that :math:`f(x)=y`. We will show
   that this :math:`x` is unique.  Indeed, for any other :math:`x'` with :math:`f(x')=y`, we have
   that

   .. math::

      f(x')&=y\\
      &=f(x),

   and so by the injectivity of :math:`f`, :math:`x'=x`.

   Conversely, suppose that  for all :math:`y` of type :math:`Y`, there exists a unique :math:`x` of
   type :math:`X`, such that :math:`f(x)=y`.  (:math:`\star`) We must show that :math:`f` is
   injective and surjective.

   For the injectivity, let :math:`x_1` and :math:`x_2` be of type :math:`X`, and suppose that
   :math:`f(x_1)=f(x_2)`.   By  (:math:`\star`) applied with :math:`y=f(x_1)`, there exists a unique
   :math:`x` of type :math:`X` for which :math:`f(x)=f(x_1)`.  So, by the uniqueness, :math:`x_1=x`,
   and also, since :math:`f(x_2)=f(x_1)=f(x)`, :math:`x_2=x`.  Combining these, :math:`x_1=x_2`.

   For the surjectivity, let :math:`y` be of type :math:`Y`.  By  (:math:`\star`), there exists (a
   unique) :math:`x` of type :math:`X` for which :math:`f(x)=y`.

.. code-block:: lean

   example {f : X → Y} : Bijective f ↔ ∀ y, ∃! x, f x = y := by
     constructor
     · -- if `f` is bijective then `∀ y, ∃! x, f x = y`
       intro h y
       obtain ⟨h_inj, h_surj⟩ := h
       obtain ⟨x, hx⟩ := h_surj y
       use x
       dsimp
       constructor
       · apply hx
       · intro x' hx'
         apply h_inj
         calc f x' = y := by rw [hx']
           _ = f x := by rw [hx]
     · -- if `∀ y, ∃! x, f x = y` then `f` is bijective
       intro h
       constructor
       · -- `f` is injective
         intro x1 x2 hx1x2
         obtain ⟨x, hx, hx'⟩ := h (f x1)
         have hxx1 : x1 = x
         · apply hx'
           rfl
         have hxx2 : x2 = x
         · apply hx'
           rw [hx1x2]
         calc x1 = x := by rw [hxx1]
           _ = x2 := by rw [hxx2]
       · -- `f` is surjective
         intro y
         obtain ⟨x, hx, hx'⟩ := h y
         use x
         apply hx

.. _bij_card2:

Example
~~~~~~~

.. admonition:: Problem

   Show that for all functions :math:`f` from the Celestial type
   (:numref:`Example %s <celestial_subatomic>`) to itself, if :math:`f` is injective then it is
   bijective.

We prove this by an exhaustive analysis of all functions :math:`f` from the Celestial type to
itself.  There are four such functions.  I dealt with the first two cases below; fill in the second
two cases yourself.

.. code-block:: lean

   example : ∀ f : Celestial → Celestial, Injective f → Bijective f := by
     intro f hf
     constructor
     · -- `f` is injective by assumption
       apply hf
     -- show that `f` is surjective
     match h_sun : f sun, h_moon : f moon with
     | sun, sun =>
       have : sun = moon
       · apply hf
         rw [h_sun, h_moon]
       contradiction
     | sun, moon =>
       intro y
       cases y
       · use sun
         apply h_sun
       · use moon
         apply h_moon
     | moon, sun => sorry
     | moon, moon => sorry

Example
~~~~~~~

.. admonition:: Problem

   Show that it is not true that for all functions :math:`f:\mathbb{N}\to \mathbb{N}`, if :math:`f`
   is injective then it is bijective.

.. admonition:: Solution

   We must show that there exists a function :math:`f:\mathbb{N}\to \mathbb{N}`, which is injective
   but not bijective.

   Indeed, consider the function :math:`f(n)=n+1`.  This function is injective, since for all
   natural numbers :math:`n_1` and :math:`n_2`, if :math:`n_1+1=n_2+1` then :math:`n_1=n_2`.

   However, this function is not surjective, and therefore not bijective.  To see this, observe that
   for all natural numbers :math:`n`, we have :math:`f(n)=n+1>0` and therefore :math:`f(n)\ne 0`.

.. code-block:: lean

   example : ¬ ∀ f : ℕ → ℕ, Injective f → Bijective f := by
     push_neg
     use fun n ↦ n + 1
     constructor
     · -- the function is injective
       intro n1 n2 hn
       addarith [hn]
     · -- the function is not bijective
       dsimp [Bijective]
       push_neg
       right
       -- specifically, it's not surjective
       dsimp [Surjective]
       push_neg
       use 0
       intro n
       apply ne_of_gt
       extra

Exercises
~~~~~~~~~

1. Prove or disprove that the function :math:`x \mapsto 4-3x` from :math:`\mathbb{R}` to
   :math:`\mathbb{R}` is bijective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Bijective (fun (x : ℝ) ↦ 4 - 3 * x) := by
        sorry

      example : ¬ Bijective (fun (x : ℝ) ↦ 4 - 3 * x) := by
        sorry

2. Prove or disprove that the function :math:`x \mapsto x^2+2x` from :math:`\mathbb{R}` to
   :math:`\mathbb{R}` is bijective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      example : Bijective (fun (x : ℝ) ↦ x ^ 2 + 2 * x) := by
        sorry

      example : ¬ Bijective (fun (x : ℝ) ↦ x ^ 2 + 2 * x) := by
        sorry

3. Consider the following finite inductive type Element, and the following function :math:`e` from
   the Element type to itself. Prove or disprove that the function :math:`e` is bijective.

   (If you think it's true, prove it, by solving the first version below.  If you think it's false,
   solve the second version.)

   .. code-block:: lean

      inductive Element
        | fire
        | water
        | earth
        | air
        deriving DecidableEq

      open Element

      def e : Element → Element
        | fire => earth
        | water => air
        | earth => fire
        | air => water

      example : Bijective e := by
        sorry

      example : ¬ Bijective e := by
        sorry

4. Show that for all functions :math:`f` from the Subatomic type
   (:numref:`Example %s <celestial_subatomic>`) to itself, if :math:`f` is injective then it is
   bijective.

   This is like :numref:`Example %s <bij_card2>`, but with more cases to check.

   .. code-block:: lean

      example : ∀ f : Subatomic → Subatomic, Injective f → Bijective f := by
        sorry

5. Consider the finite inductive type Element from a previous exercise.  Show that for all
   functions :math:`f` from the Element type to itself, if :math:`f` is injective then it is
   bijective.

   This is like :numref:`Example %s <bij_card2>` and the previous exercise, but with even more
   (frankly, way too many ....) cases to check.

   .. code-block:: lean

      example : ∀ f : Element → Element, Injective f → Bijective f := by
        sorry
