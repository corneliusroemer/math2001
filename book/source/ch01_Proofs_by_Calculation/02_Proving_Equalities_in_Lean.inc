.. _proving_equalities_in_lean:

Proving equalities in Lean
--------------------------

In this book, we will learn to write every proof in two ways: in words, as humans have
done for thousands of years, and in a computer system called a *proof assistant*, an approach which
was `first experimented with in the 1960s <https://en.wikipedia.org/wiki/Automath>`_ and is still
quite unusual.  We will be using the proof assistant
`Lean 4 <https://leanprover.github.io/>`_, developed since 2014 at Microsoft Research and elsewhere
by a team led by Leonardo de Moura, and its standard mathematical library
`Mathlib <https://github.com/leanprover-community/mathlib4>`_.

In this and all following sections of the book, there is an associated Lean file, which you
should have open to experiment with at the same time as you are reading.  Head over now to the
GitHub repository, https://github.com/hrmacbeth/math2001, to get instructions for downloading this
code to your own computer or opening it in the cloud on Gitpod.  The Gitpod option is recommended
for beginners -- just make an account and you will be ready to start work, no Lean installation
necessary.

Lean code is designed to be written in an *interactive development environment* (IDE) so that you
get live feedback as you work.  In this book I assume that you are running the IDE *Visual Studio
Code* -- this will open automatically when you start Gitpod.

To get started, navigate in Visual Studio Code to the file which corresponds to this section,
``Math2001/01_Proofs_by_Calculation/02_Proving_Equalities_in_Lean``.  When you open this file, you may
see a second panel pop up called the "Lean Infoview".  You can ignore this for now, or even close
it.  We will start using the Lean Infoview in :numref:`Chapter %s <proofs_with_structure>`.

Example
~~~~~~~

The first two important lines in the file look like this:

.. code-block:: lean

   example {a b : ℚ} (h1 : a - b = 4) (h2 : a * b = 1) : (a + b) ^ 2 = 20 :=

This is a Lean representation of :numref:`Example %s <1_1_1>`:

.. admonition:: Problem

   Let :math:`a` and :math:`b` be rational numbers and suppose that
   :math:`a - b = 4` and :math:`ab=1`.  Show that :math:`(a+b)^2=20`.

The code ``{a b : ℚ}`` sets up two variables ``a`` and ``b`` whose type is ``ℚ``, which is the
standard mathematical notation for the rational numbers (mnemonic: "quotients").

The code ``(h1 : a - b = 4) (h2 : a * b = 1)`` sets up two *hypotheses*, for the two facts given
to us in the problem statement, :math:`a - b = 4` and :math:`ab=1`.  Hypotheses in Lean have names,
here ``h1`` and ``h2``, so that we can refer back to them later.  Notice that multiplication must
be written explicitly, using the symbol ``*``, whereas on paper multiplication is inferred by
writing two variables next to each other like :math:`ab`.

After the colon, ``:``, comes the *goal*, the statement we have been asked to prove:
``(a + b) ^ 2 = 20``, i.e.  :math:`(a+b)^2=20`.  The symbol ``^`` is used in Lean for raising to a
power.

Lean's key feature is that it checks your proofs as you write them, giving you instant feedback
about whether they are correct.  The solution to this problem, as we wrote it in the previous
section, was a single calculation:

.. math::

   (a+b)^2
   &=(a-b)^2+4ab\\
   &=4^2+4\cdot 1\\
   &=20.

This can be expressed in Lean as a "calculation block" using the keyword ``calc``.  The steps of
the calculation are typed out, similarly to how they were written on paper.  At the end of each
line comes a justification for why the deduction in that line is valid.  We discussed in the
previous section why each of the three deductions was valid:

1.
:math:`\underline{\text{Proof that }(a+b)^2=(a-b)^2+4ab}`: algebraic rearrangement

2.
:math:`\underline{\text{Proof that }(a-b)^2+4ab=4^2+4\cdot 1}`: substitution, using the known facts that :math:`a-b=4` and :math:`ab=1`.

3.
:math:`\underline{\text{Proof that }4^2+4\cdot 1=20}`: algebraic rearrangement

In Lean, an algebraic rearrangement is indicated by the *tactic* ``ring``, and a substitution by the
tactic ``rw`` (stands for "rewrite").  When making a substitution, you must indicate by name the
hypotheses which you are substituting.

.. code-block:: lean

   example {a b : ℚ} (h1 : a - b = 4) (h2 : a * b = 1) : (a + b) ^ 2 = 20 :=
     calc
       (a + b) ^ 2 = (a - b) ^ 2 + 4 * (a * b) := by ring
       _ = 4 ^ 2 + 4 * 1 := by rw [h1, h2]
       _ = 20 := by ring

Example
~~~~~~~

Here is a Lean representation of :numref:`Example %s <1_1_2>`, and its proof,
which on paper looked like this:

.. math::

   r
   &= (r + 2s) - 2s \\
   &= -1 - 2s\\
   &= -1 - 2 \cdot 3 \\
   &= - 7.

In each of the four places marked with  Lean's standard placeholder ``sorry``, [#]_ fill in the appropriate Lean
justification (either ``ring`` or ``rw`` with some hypotheses).

.. code-block:: lean

   example {r s : ℝ} (h1 : s = 3) (h2 : r + 2 * s = -1) : r = -7 :=
     calc
       r = r + 2 * s - 2 * s := by sorry
       _ = -1 - 2 * s := by sorry
       _ = -1 - 2 * 3 := by sorry
       _ = -7 := by sorry

While filling in the justifications here, you probably discovered what happens in Lean when you
make a mistake: a red underline appears somewhere.  For example, all of the following will cause
a red underline to appear somewhere.  Try them!

* misspellings, like ``rin`` instead of ``ring``
* punctuation errors, like ``rw [h2`` instead of ``rw [h2]``
* erroneous tactic for the justification, like putting ``ring`` where the justification should have been a ``rw``
* erroneous information provided to the tactic for the justification, like putting ``rw [h2]`` when in fact what's being substituted is ``h1``
* erroneous mathematics in the calculation, like ``1 - 2 * s`` instead of ``-1 - 2 * s``

If there are no red underlines anywhere then your proof is correct.  Sometimes the red underlines
are very small, so look closely. You can double check by consulting the horizontal blue status line
at the bottom of the screen in VS Code.  Next to the symbol "⊗" is a number indicating how many
mistakes are in the file, and if there are no mistakes, there will also be a check mark.

Example
~~~~~~~

Here is a Lean representation of :numref:`Example %s <1_1_3>`, and its proof,
which on paper looked like this:

.. math::

   (2an + bm) ^ 2
   &= 2(am + bn) ^ 2 + (m ^ 2 - 2n ^ 2) (b ^ 2 - 2 a ^ 2) \\
   &= 2 \cdot 1 ^ 2 + (m ^ 2 - 2n ^ 2) (2a ^ 2 - 2a ^ 2) \\
   & = 2.

As before, in each of the three places marked with the placeholder ``sorry``, fill in the
appropriate Lean justification.

.. code-block:: lean

   example {a b m n : ℤ} (h1 : a * m + b * n = 1) (h2 : b ^ 2 = 2 * a ^ 2) :
       (2 * a * n + b * m) ^ 2 = 2 :=
     calc
       (2 * a * n + b * m) ^ 2
         = 2 * (a * m + b * n) ^ 2 + (m ^ 2 - 2 * n ^ 2) * (b ^ 2 - 2 * a ^ 2) := by sorry
       _ = 2 * 1 ^ 2 + (m ^ 2 - 2 * n ^ 2) * (2 * a ^ 2 - 2 * a ^ 2) := by sorry
       _ = 2 := by sorry

Example
~~~~~~~

Finally, here is a Lean representation of :numref:`Example %s <1_1_4>`.  On
paper its proof looked like this:

.. math::

   d(af - be)
   &= (ad)  f - dbe \\
   &= (bc)  f - dbe \\
   &= b (cf) - dbe \\
   &= b (d e) - dbe \\
   &= 0.

Type out the whole proof in Lean and fill out the justification of each step.  Be warned that Lean
is very sensitive about order of operations.  For example, ``(x * y) * z``, ``x * (y * z)``, and
``(y * x) * z`` all mean different things in Lean. [#]_  So look closely at each step in the paper proof
and make sure, when you are rewriting, that the parentheses exactly surround the small part of the
expression in which you want to make the substitution.

.. code-block:: lean

   example {a b c d e f : ℤ} (h1 : a * d = b * c) (h2 : c * f = d * e) :
       d * (a * f - b * e) = 0 :=
     sorry

Exercises
~~~~~~~~~

The next section, :numref:`Section %s <tips_and_tricks>`, contains many examples of calculational proofs.  Without yet reading the
mathematics of the section closely, type up in Lean some of the examples from that section,
following the paper proofs given. The Lean file for the next section is
``Math2001/01_Proofs_by_Calculation/03_Tips_and_Tricks``.

.. rubric:: Footnotes

.. [#] You are apologizing to Lean for not having provided a proof of this assertion yet!

.. [#] If there are no parentheses, like ``x * y * z``, then Lean interprets the expression as
   being parenthesized greedily towards the front: ``(x * y) * z``.
