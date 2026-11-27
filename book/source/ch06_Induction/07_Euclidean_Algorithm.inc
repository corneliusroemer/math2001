.. _euclidean_algorithm:

The Euclidean algorithm
-----------------------

.. _euclidean_algorithm_def:

Definition
~~~~~~~~~~

.. admonition:: Definition

   The function :math:`\operatorname{gcd}`  of two integers is defined recursively as follows:

      .. math::

         \operatorname{gcd}(a,b)=
         \begin{cases}
           \operatorname{gcd}(b,\operatorname{mod}(a,b)) & 0< b\\
           \operatorname{gcd}(b,\operatorname{mod}(a,-b)) & b< 0\\
           a & b=0\text{ and }0\le a\\
           -a & b=0\text{ and }a<0.
         \end{cases}

Let's practice evaluating the :math:`\operatorname{gcd}` function.  We calculate
:math:`\operatorname{gcd}(-21,15)`:

.. math::

   \operatorname{mod}(-21,15)&=9
   &
   &\qquad
   &
   \operatorname{gcd}(-21,15)&=\operatorname{gcd}(15,9)

   \operatorname{mod}(15,9)&=6
   &
   &\qquad
   &
   &=\operatorname{gcd}(9,6)

   \operatorname{mod}(9,6)&=3
   &
   &\qquad
   &
   &=\operatorname{gcd}(6,3)

   \operatorname{mod}(6,3)&=0
   &
   &\qquad
   &
   &=\operatorname{gcd}(3,0)

   &
   &
   &\qquad
   &
   &=3.

(Remember that :math:`\operatorname{mod}(a,b)` is the "remainder" function, defined in
:numref:`Definition %s <constructive_division_algorithm_def>`.)

As in :numref:`Definition %s <pascal_def>` and
:numref:`Definition %s <constructive_division_algorithm_def>`, we
need to justify that this recursive definition is *well-founded*, that is that the process always
terminates.  And as in those sections, we do this by providing an expression which becomes strictly
smaller in absolute value as the process goes on.  Here that expression is :math:`b`, the second of
the two numbers (note that in the example we have :math:`b` being successively 15, 9, 6, 3, 0, which
indeed is decreasing.)

This leads to the following attempt at a Lean definition for  :math:`\operatorname{gcd}`, with the
clause ``termination_by _ a b => b`` indicating that :math:`b` is the size expression for the
well-foundedness.

.. code-block:: lean

   def gcd (a b : ℤ) : ℤ :=
     if 0 < b then
       gcd b (fmod a b)
     else if b < 0 then
       gcd b (fmod a (-b))
     else if 0 ≤ a then
       a
     else
       -a
   termination_by _ a b => b

But unlike in :numref:`Section %s <pascal>` and
:numref:`Section %s <constructive_division_algorithm>`, the definition is not yet complete: the fact
that :math:`b` is decreasing along the recursion is "non-obvious enough" that it requires an
explicit proof.

.. admonition:: Proposition

   The recursive definition :math:`\operatorname{gcd}` is well-founded.

.. admonition:: Proof

   There are two things to check:

   1. :math:`\underline{\text{If }0<b\text{ then }-b<\operatorname{mod}(a,b)<b}`:
      By :numref:`Example %s <mod_nonneg>` and :numref:`Example %s <mod_lt>`,
      :math:`0\le \operatorname{mod}(a,b)<b`, which establishes the upper bound immediately and the
      lower bound since

         .. math::

            -b&<0\\
            &\le \operatorname{mod}(a,b).

   2. :math:`\underline{\text{If }b<0\text{ then }b<\operatorname{mod}(a,-b)<-b}`:
      We have that :math:`0<-b`,
      so by :numref:`Example %s <mod_nonneg>` and :numref:`Example %s <mod_lt>`,
      :math:`0\le \operatorname{mod}(a,-b)<-b`, which establishes the upper bound immediately and
      the lower bound since

         .. math::

            b&<0\\
            &\le \operatorname{mod}(a,-b).

In Lean, we state and prove these facts separately, tagging them with the attribute
``@[decreasing]``, which lets the subsequent definition ``gcd`` call on them for the
well-foundedness.  Check that if they are omitted then the definition gives an error.

.. code-block:: lean

   @[decreasing] theorem lower_bound_fmod1 (a b : ℤ) (h1 : 0 < b) : -b < fmod a b := by
     have H : 0 ≤ fmod a b
     · apply fmod_nonneg_of_pos
       apply h1
     calc -b < 0 := by addarith [h1]
       _ ≤ _ := H

   @[decreasing] theorem lower_bound_fmod2 (a b : ℤ) (h1 : b < 0) : b < fmod a (-b) := by
     have H : 0 ≤ fmod a (-b)
     · apply fmod_nonneg_of_pos
       addarith [h1]
     have h2 : 0 < -b := by addarith [h1]
     calc b < 0 := h1
       _ ≤ fmod a (-b) := H

   @[decreasing] theorem upper_bound_fmod2 (a b : ℤ) (h1 : b < 0) : fmod a (-b) < -b := by
     apply fmod_lt_of_pos
     addarith [h1]

   @[decreasing] theorem upper_bound_fmod1 (a b : ℤ) (h1 : 0 < b) : fmod a b < b := by
     apply fmod_lt_of_pos
     apply h1

After this the Lean definition ``gcd`` goes through successfully. Sanity check:  does the Lean
definition agree with our calculation above for :math:`\operatorname{gcd}(-21,15)`?

.. code-block:: lean

   #eval gcd (-21) 15 -- infoview displays `3`

.. _gcd_nonneg:

Example
~~~~~~~

Every fact about :math:`\operatorname{gcd}` will be proved by strong induction, using the same
well-foundedness justification.

.. admonition:: Proposition

   For all integers :math:`a` and :math:`b`, the integer :math:`\operatorname{gcd}(a,b)` is
   nonnegative.

.. admonition:: Proof

   We prove this by strong induction on :math:`b`.   Suppose that for all
   integers :math:`x` and :math:`y` with :math:`|y|<|b|`, it is true that
   :math:`0 \le  \operatorname{gcd}(x, y)`.

   **Case 1** (:math:`0<b`): Then :math:`\operatorname{gcd}(a,b)` is equal to
   :math:`\operatorname{gcd}(b,\operatorname{mod}(a,b))` which by the inductive hypothesis is
   nonnegative.

   **Case 2** (:math:`b<0`): Then :math:`\operatorname{gcd}(a,b)` is equal to
   :math:`\operatorname{gcd}(b,\operatorname{mod}(a,-b))` which by the inductive hypothesis is
   nonnegative.

   **Case 3** (:math:`b=0`, :math:`0\le a`): Then we have that
   :math:`\operatorname{gcd}(a,b)=a\geq 0`.

   **Case 4** (:math:`b=0`, :math:`a<0`): Then we have that :math:`\operatorname{gcd}(a,b)=-a\geq 0`.

.. code-block:: lean

   theorem gcd_nonneg (a b : ℤ) : 0 ≤ gcd a b := by
     rw [gcd]
     split_ifs with h1 h2 ha <;> push_neg at *
     · -- case `0 < b`
       have IH := gcd_nonneg b (fmod a b) -- inductive hypothesis
       apply IH
     · -- case `b < 0`
       have IH := gcd_nonneg b (fmod a (-b)) -- inductive hypothesis
       apply IH
     · -- case `b = 0`, `0 ≤ a`
       apply ha
     · -- case `b = 0`, `a < 0`
       addarith [ha]
   termination_by _ a b => b

.. _common_divisor:

Example
~~~~~~~

.. admonition:: Proposition

   For all integers :math:`a` and :math:`b`, the integer :math:`\operatorname{gcd}(a,b)` is a factor
   of both :math:`a` and :math:`b`.

That is, :math:`\operatorname{gcd}(a,b)` is a *common divisor* of :math:`a` and :math:`b`.  We will
prove later (see the exercises) that in fact it is the *greatest common divisor* of :math:`a` and
:math:`b`, hence the acronym GCD.

.. admonition:: Proof

   We prove this by strong induction on :math:`b`.   Suppose that for all
   integers :math:`x` and :math:`y` with :math:`|y|<|b|`, it is true that
   :math:`\operatorname{gcd}(x, y)` is a factor of both :math:`x` and :math:`y`.

   **Case 1** (:math:`0<b`): Let :math:`q=\operatorname{div}(a,b)` and let
   :math:`r=\operatorname{mod}(a,b)`, so that :math:`a=r+bq` (by :numref:`Example %s <mod_add_div>`).

   Then by the recursive definition :math:`\operatorname{gcd}(a,b)` is equal to
   :math:`\operatorname{gcd}(b,r)`, and by the inductive hypothesis this
   divides both :math:`b` and :math:`r`.  We need to show it divides :math:`b`
   (which is immediate) and :math:`a`, which we now turn to.

   Since :math:`\operatorname{gcd}(a,b)\mid b`, there exists an integer :math:`k` such that
   :math:`b = \operatorname{gcd}(a,b)k`, and since :math:`\operatorname{gcd}(a,b)\mid r`,
   there exists an integer :math:`l` such that :math:`r = \operatorname{gcd}(a,b)l`.  We now have

   .. math::

      a&=r+bq\\
      &=\operatorname{gcd}(a,b)l+(\operatorname{gcd}(a,b)k)q\\
      &=\operatorname{gcd}(a,b)\cdot (l+kq),

   so :math:`\operatorname{gcd}(a,b)\mid a`.

   **Case 2** (:math:`b<0`): Let :math:`q=\operatorname{div}(a,-b)` and let
   :math:`r=\operatorname{mod}(a,-b)`, so that :math:`a=r+(-b)q` (by
   :numref:`Example %s <mod_add_div>`).

   Then by the recursive definition :math:`\operatorname{gcd}(a,b)` is equal to
   :math:`\operatorname{gcd}(b,r)`, and by the inductive hypothesis this
   divides both :math:`b` and :math:`r`.  We need to show it divides :math:`b`
   (which is immediate) and :math:`a`, which we now turn to.

   Since :math:`\operatorname{gcd}(a,b)\mid b`, there exists an integer :math:`k` such that
   :math:`b = \operatorname{gcd}(a,b)k`, and since :math:`\operatorname{gcd}(a,b)\mid r`,
   there exists an integer :math:`l` such that :math:`r = \operatorname{gcd}(a,b)l`.  We now have

   .. math::

      a&=r+(-b)q\\
      &=\operatorname{gcd}(a,b)l+(-\operatorname{gcd}(a,b)k)q\\
      &=\operatorname{gcd}(a,b)\cdot (l-kq),

   so :math:`\operatorname{gcd}(a,b)\mid a`.

   **Case 3** (:math:`b=0`, :math:`0\le a`): Then we have that
   :math:`\operatorname{gcd}(a,b)=a`, which is a factor of :math:`a` since :math:`a\cdot 1=a` and
   :math:`b` since

   .. math::

      b &= 0\\
      &=0\cdot a.

   **Case 4** (:math:`b=0`, :math:`a<0`): Then we have that :math:`\operatorname{gcd}(a,b)=-a`, which
   is a factor of :math:`a` since :math:`-a\cdot -1=a` and :math:`b` since

   .. math::

      b &= 0\\
      &=0\cdot -a.

It would be possible to set up this proof in Lean with the structure of an "and" goal, like this:
(The ``_`` are placeholders just to show the basic structure.)

.. code-block:: lean

   theorem gcd_dvd (a b : ℤ) : gcd a b ∣ b ∧ gcd a b ∣ a := by
     rw [gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       have IH : _ ∧ _ := gcd_dvd b (fmod a b) -- inductive hypothesis
       obtain ⟨IH_right, IH_left⟩ := IH
       constructor
       · -- prove that `gcd a b ∣ b`
         sorry
       · -- prove that `gcd a b ∣ a`
         sorry
     · -- case `b < 0`
       have IH : _ ∧ _ := gcd_dvd b (fmod a (-b)) -- inductive hypothesis
       obtain ⟨IH_right, IH_left⟩ := IH
       constructor
       · -- prove that `gcd a b ∣ b`
         sorry
       · -- prove that `gcd a b ∣ a`
         sorry
     · -- case `b = 0`, `0 ≤ a`
       constructor
       · -- prove that `gcd a b ∣ b`
         sorry
       · -- prove that `gcd a b ∣ a`
         sorry
     · -- case `b = 0`, `a < 0`
       constructor
       · -- prove that `gcd a b ∣ b`
         sorry
       · -- prove that `gcd a b ∣ a`
         sorry
   termination_by gcd_dvd a b => b

But the constant switching between the :math:`\operatorname{gcd}(a,b)\mid b` task and the
:math:`\operatorname{gcd}(a,b)\mid a` task is a little hard to keep track of.  A more elegant setup
features two separate lemmas, one to show :math:`\operatorname{gcd}(a,b)\mid b` and one to show
:math:`\operatorname{gcd}(a,b)\mid a`, with the following structure:

.. code-block:: lean

   theorem gcd_dvd_right (a b : ℤ) : gcd a b ∣ b := by
     rw [gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       have IH := gcd_dvd_left b (fmod a b) -- inductive hypothesis
     · -- case `b < 0`
       have IH := gcd_dvd_left b (fmod a (-b)) -- inductive hypothesis
     · -- case `b = 0`, `0 ≤ a`
       sorry
     · -- case `b = 0`, `a < 0`
       sorry

   theorem gcd_dvd_left (a b : ℤ) : gcd a b ∣ a := by
     rw [gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       have IH1 := gcd_dvd_left b (fmod a b) -- inductive hypothesis
       have IH2 := gcd_dvd_right b (fmod a b) -- inductive hypothesis
       sorry
     · -- case `b < 0`
       have IH1 := gcd_dvd_left b (fmod a (-b)) -- inductive hypothesis
       have IH2 := gcd_dvd_right b (fmod a (-b)) -- inductive hypothesis
       sorry
     · -- case `b = 0`, `0 ≤ a`
       sorry
     · -- case `b = 0`, `a < 0`
       sorry

But now the strong induction structure is complicated: the proof of ``gcd_dvd_right`` depends on
``gcd_dvd_left`` for smaller values of ``a``, ``b``, and the proof of ``gcd_dvd_left`` depends on
``gcd_dvd_right`` for smaller values of ``a``, ``b``.  This is called a *mutual induction* and it
has a special syntax in Lean: the two theorems are enclosed in a ``mutual`` block, with a joint
termination explanation at the end, like this:

.. code-block:: lean

   mutual

   theorem gcd_dvd_right (a b : ℤ) : gcd a b ∣ b := by
     ...

   theorem gcd_dvd_left (a b : ℤ) : gcd a b ∣ a := by
     ...

   end
   termination_by gcd_dvd_right a b => b ; gcd_dvd_left a b => b

Here is the full proof in Lean.

.. code-block:: lean

   mutual
   theorem gcd_dvd_right (a b : ℤ) : gcd a b ∣ b := by
     rw [gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       apply gcd_dvd_left b (fmod a b) -- inductive hypothesis
     · -- case `b < 0`
       apply gcd_dvd_left b (fmod a (-b)) -- inductive hypothesis
     · -- case `b = 0`, `0 ≤ a`
       have hb : b = 0 := le_antisymm h1 h2
       use 0
       calc b = 0 := hb
         _ = a * 0 := by ring
     · -- case `b = 0`, `a < 0`
       have hb : b = 0 := le_antisymm h1 h2
       use 0
       calc b = 0 := hb
         _ = -a * 0 := by ring

   theorem gcd_dvd_left (a b : ℤ) : gcd a b ∣ a := by
     rw [gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       have IH1 := gcd_dvd_left b (fmod a b) -- inductive hypothesis
       have IH2 := gcd_dvd_right b (fmod a b) -- inductive hypothesis
       obtain ⟨k, hk⟩ := IH1
       obtain ⟨l, hl⟩ := IH2
       have H : fmod a b + b * fdiv a b = a := fmod_add_fdiv a b
       set q := fdiv a b
       set r := fmod a b
       use l + k * q
       calc a = r + b * q := by rw [H]
         _ = gcd b r * l + (gcd b r * k) * q := by rw [← hk, ← hl]
         _ = gcd b r * (l + k * q) := by ring
     · -- case `b < 0`
       have IH1 := gcd_dvd_left b (fmod a (-b)) -- inductive hypothesis
       have IH2 := gcd_dvd_right b (fmod a (-b)) -- inductive hypothesis
       obtain ⟨k, hk⟩ := IH1
       obtain ⟨l, hl⟩ := IH2
       have H := fmod_add_fdiv a (-b)
       set q := fdiv a (-b)
       set r := fmod a (-b)
       use l - k * q
       calc a = r + (-b) * q := by rw [H]
         _ = gcd b r * l + (- (gcd b r * k)) * q := by rw [← hk, ← hl]
         _ = gcd b r * (l - k * q) := by ring
     · -- case `b = 0`, `0 ≤ a`
       use 1
       ring
     · -- case `b = 0`, `a < 0`
       use -1
       ring

   end
   termination_by gcd_dvd_right a b => b ; gcd_dvd_left a b => b

There is a new tactic in the above proof: ``set``, which introduces a short name for a long
expression (typically one which occurs frequently and you are tired of typing out in full).  Notice
how the goal state changes before and after its use.

.. _bezout_def:

Definition
~~~~~~~~~~

The process described in :numref:`Definition %s <euclidean_algorithm_def>` is generally called the
*Euclidean algorithm*.  A process called the *extended Euclidean algorithm* is used to compute two
other functions, which we will call :math:`L(a,b)` and :math:`R(a,b)`, at the same time as
:math:`\operatorname{gcd}(a,b)`.

.. admonition:: Definition

   The functions :math:`L` and :math:`R` of two integers are defined mutually recursively as follows:

      .. math::

         L(a,b)&=
         \begin{cases}
           R(b,\operatorname{mod}(a,b)) & 0< b\\
           R(b,\operatorname{mod}(a,-b)) & b<0\\
           1 & b=0\text{ and }0\le a\\
           -1 & b=0\text{ and }a <0.
         \end{cases}  \\
         R(a,b)&=
         \begin{cases}
           L(b,\operatorname{mod}(a,b))-\operatorname{div}(a,b)R(b,\operatorname{mod}(a,b)) & 0< b\\
           L(b,\operatorname{mod}(a,-b))+\operatorname{div}(a,-b)R(b,\operatorname{mod}(a,-b)) & b<0\\
           0 & b=0.
         \end{cases}  \\

Let's practice evaluating the :math:`\operatorname{gcd}(a,b)`, :math:`L(a,b)` and :math:`R(a,b)`
functions jointly, on the same example (:math:`a=-21`, :math:`b=15`) as
in :numref:`Definition %s <euclidean_algorithm_def>`.

Since we will need both :math:`\operatorname{div}` and :math:`\operatorname{mod}` down the
recursion, it is convenient to calculate them jointly in advance:

.. math::

   -21&=9+15\cdot -2\\
   15&=6+9\cdot 1\\
   9&=3+6\cdot 1\\
   6&=0+3\cdot 2.

(This table is a shorthand record that :math:`\operatorname{div}(-21,15)=-2` and
:math:`\operatorname{mod}(-21,15)=9`, and so on.)  We conclude immediately that

.. math::

   \operatorname{gcd}(-21,15)&=\operatorname{gcd}(15,9)\\
   &=\operatorname{gcd}(9,6)\\
   &=\operatorname{gcd}(6,3)\\
   &=\operatorname{gcd}(3,0)\\
   &=3,

as before.  To calculate :math:`L(a,b)` and :math:`R(a,b)`, it is convenient to work backwards:

.. math::

   L(3,0)&=1
   &
   \qquad R(3,0)&=0

   L(6,3)&=R(3,0)
   &
   \qquad R(6,3)&=L(3,0)-\operatorname{div}(6,3)R(3,0)

   &=0
   &
   \qquad&=1-2\cdot 0

   &
   &
   \qquad&=1

   L(9,6)&=R(6,3)
   &
   \qquad R(9,6)&=L(6,3)-\operatorname{div}(9,6)R(6,3)

   &=1
   &
   \qquad&=0-1\cdot 1

   &
   &
   \qquad&=-1

   L(15,9)&=R(9,6)
   &
   \qquad R(15,9)&=L(9,6)-\operatorname{div}(15,9)R(9,6)

   &=-1
   &
   \qquad&=1-1\cdot -1

   &
   &
   \qquad&=2

   L(-21,15)&=R(15,9)
   &
   \qquad R(-21,15)&=L(15,9)-\operatorname{div}(-21,15)R(15,9)

   &=2
   &
   \qquad&=-1-(-2)\cdot 2

   &
   &
   \qquad&=3

In Lean this mutual-recursion definition looks similar to the mutual-induction proof in
:numref:`Example %s <common_divisor>`; like that example it is enclosed in a block marked
``mutual``.

.. code-block:: lean

   mutual

   def L (a b : ℤ) : ℤ :=
     if 0 < b then
       R b (fmod a b)
     else if b < 0 then
       R b (fmod a (-b))
     else if 0 ≤ a then
       1
     else
       -1

   def R (a b : ℤ) : ℤ :=
     if 0 < b then
       L b (fmod a b) - (fdiv a b) * R b (fmod a b)
     else if b < 0 then
       L b (fmod a (-b)) + (fdiv a (-b)) * R b (fmod a (-b))
     else
       0

   end
   termination_by L a b => b ; R a b => b

Sanity check: does the Lean definition agree with our computation by hand of :math:`L(-21,15)` and
:math:`R(-21,15)`?

.. code-block:: lean

   #eval L (-21) 15 -- infoview displays `2`
   #eval R (-21) 15 -- infoview displays `3`

.. _bezout_gcd_recursive:

Example
~~~~~~~

The reason for making the definitions :math:`L(a,b)` and :math:`R(a,b)` is that they satisfy the
following identity.

.. admonition:: Theorem

   For all integers :math:`a` and :math:`b`,

   .. math::

      L(a,b)a+R(a,b)b=\operatorname{gcd}(a,b).

.. admonition:: Proof

   We prove this by strong induction on :math:`b`.   Suppose that for all
   integers :math:`x` and :math:`y` with :math:`|y|<|b|`, it is true that

   .. math::

      L(x,y)x+R(x,y)y=\operatorname{gcd}(x,y).

   **Case 1** (:math:`0<b`): Let :math:`q=\operatorname{div}(a,b)` and let
   :math:`r=\operatorname{mod}(a,b)`, so that :math:`a=r+bq` (by :numref:`Example %s <mod_add_div>`).

   Then by the recurrence definitions,

   .. math::

      \operatorname{gcd}(a,b)&=\operatorname{gcd}(b,r)\\
      L(a,b)&=R(b,r)\\
      R(a,b)&=L(b,r)-qR(b,r)

   and by the inductive hypothesis :math:`L(b,r)b+R(b,r)r=\operatorname{gcd}(b,r)`.  So

   .. math::

      L(a,b)a+R(a,b)b
      &=R(b,r)a+\left(L(b,r)-qR(b,r)\right)b\\
      &=R(b,r)(r+bq)+\left(L(b,r)-qR(b,r)\right)b\\
      &=R(b,r)r+L(b,r)b\\
      &=\operatorname{gcd}(b,r)\\
      &=\operatorname{gcd}(a,b).

   **Case 2** (:math:`b<0`): Let :math:`q=\operatorname{div}(a,-b)` and let
   :math:`r=\operatorname{mod}(a,-b)`, so that :math:`a=r+(-b)q` (by
   :numref:`Example %s <mod_add_div>`).

   Then by the recurrence definitions,

   .. math::

      \operatorname{gcd}(a,b)&=\operatorname{gcd}(b,r)\\
      L(a,b)&=R(b,r)\\
      R(a,b)&=L(b,r)+qR(b,r)

   and by the inductive hypothesis :math:`L(b,r)b+R(b,r)r=\operatorname{gcd}(b,r)`.  So

   .. math::

      L(a,b)a+R(a,b)b
      &=R(b,r)a+\left(L(b,r)+qR(b,r)\right)b\\
      &=R(b,r)(r+(-b)q)+\left(L(b,r)+qR(b,r)\right)b\\
      &=R(b,r)r+L(b,r)b\\
      &=\operatorname{gcd}(b,r)\\
      &=\operatorname{gcd}(a,b).

   **Case 3** (:math:`b=0`, :math:`0\le a`): Then by the recurrence definitions,
   :math:`\operatorname{gcd}(a,b)=a`, :math:`L(a,b)=1` and :math:`R(a,b)=0`, so

   .. math::

      L(a,b)a+R(a,b)b
      &=1\cdot a+0\cdot b\\
      &=a\\
      &=\operatorname{gcd}(a,b).

   **Case 4** (:math:`b=0`, :math:`a<0`): Then by the recurrence definitions,
   :math:`\operatorname{gcd}(a,b)=-a`, :math:`L(a,b)=-1` and :math:`R(a,b)=0`, so

   .. math::

      L(a,b)a+R(a,b)b
      &=-1\cdot a+0\cdot b\\
      &=-a\\
      &=\operatorname{gcd}(a,b).

Here is the same proof in Lean.

.. code-block:: lean

   theorem L_mul_add_R_mul (a b : ℤ) : L a b * a + R a b * b = gcd a b := by
     rw [R, L, gcd]
     split_ifs with h1 h2 <;> push_neg at *
     · -- case `0 < b`
       have IH := L_mul_add_R_mul b (fmod a b) -- inductive hypothesis
       have H : fmod a b + b * fdiv a b = a := fmod_add_fdiv a b
       set q := fdiv a b
       set r := fmod a b
       calc R b r * a + (L b r - q * R b r) * b
           = R b r * (r + b * q) + (L b r - q * R b r) * b:= by rw [H]
         _ = L b r * b + R b r * r := by ring
         _ = gcd b r := IH
     · -- case `b < 0`
       have IH := L_mul_add_R_mul b (fmod a (-b)) -- inductive hypothesis
       have H : fmod a (-b) + (-b) * fdiv a (-b) = a := fmod_add_fdiv a (-b)
       set q := fdiv a (-b)
       set r := fmod a (-b)
       calc  R b r * a + (L b r + q * R b r) * b
           =  R b r * (r + -b * q) + (L b r + q * R b r) * b := by rw [H]
         _ = L b r * b + R b r * r := by ring
         _ = gcd b r := IH
     · -- case `b = 0`, `0 ≤ a`
       ring
     · -- case `b = 0`, `a < 0`
       ring
   termination_by L_mul_add_R_mul a b => b

.. _bezout_gcd:

Example
~~~~~~~

We proved in :numref:`Example %s <bezout_gcd_recursive>` that for any integers :math:`a` and
:math:`b`, the integers :math:`L(a,b)` and  :math:`R(a,b)` satisfy

.. math::

   L(a,b)a+R(a,b)b=\operatorname{gcd}(a,b).

For example, :math:`L(7,5)=-2` and :math:`R(7,5)=3` and :math:`\operatorname{gcd}(7,5)=1`

.. code-block:: lean

   #eval L 7 5 -- infoview displays `-2`
   #eval R 7 5 -- infoview displays `3`
   #eval gcd 7 5 -- infoview displays `1`

and :math:`(-2) \cdot 7 + 3 \cdot 5 = 1`.

But it is interesting to note that these are generally not the only pair of integers with that
property.  For example,

.. math::

   3 \cdot 7 + (-4) \cdot 5 &= 1\\
   (-7) \cdot 7 + 10 \cdot 5 &= 1\\
   8 \cdot 7 + (-11) \cdot 5 &= 1\\
   \ldots

In applications, it is common to need only the property, not the particular construction via
:math:`L(a,b)` and  :math:`R(a,b)`.  So we record this separately.  This fact is known as
*Bézout's identity*.

.. admonition:: Corollary (Bézout's identity)
   :class: admonition-corollary-bezout-s-identity

   Let :math:`a` and :math:`b` be integers.  Then there exist integers :math:`x` and :math:`y`, such
   that :math:`xa+yb=\operatorname{gcd}(a,b)`.

.. admonition:: Proof

   By  :numref:`Example %s <bezout_gcd_recursive>`, the integers  :math:`L(a,b)` and  :math:`R(a,b)`
   have this property.

.. code-block:: lean

   theorem bezout (a b : ℤ) : ∃ x y : ℤ, x * a + y * b = gcd a b := by
     use L a b, R a b
     apply L_mul_add_R_mul

Exercises
~~~~~~~~~

1. Show that :math:`\operatorname{gcd}(a,b)` is not just a *common divisor* of :math:`a` and
   :math:`b` (see :numref:`Example %s <common_divisor>`), but their *greatest common divisor*: if
   :math:`d` is an integer which divides both :math:`a` and :math:`b`, then it divides
   :math:`\operatorname{gcd}(a,b)`.

   This problem does not need an induction; it is a direct corollary of Bézout's identity
   (:numref:`Example %s <bezout_gcd>`).

   .. code-block:: lean

      theorem gcd_maximal {d a b : ℤ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ gcd a b := by
        sorry
